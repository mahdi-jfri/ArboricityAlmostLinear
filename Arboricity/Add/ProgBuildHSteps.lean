module

public import Arboricity.Add.ProgBuildHDefs
public import Arboricity.Add.ProgBlocks
public import Arboricity.Add.ProgEdges
public import WordRAM.Std.Stack

/-!
# Step 2 builder sub-procedures (`hBufEmit`, `buildHNew`, `buildHOld`)

This file implements the helper procedures of Step 2 (Sections 4.1 and 4.4),
which scan the call's new and old edge lists non-destructively into the
output buffers `hBuffers` (using `WordRAM.Std.edgeCells` for `H`'s edge array):

* `hBufEmit`: emit one edge `(u, v)` with color `c` and `G`-edge index `e` in `O(1)`.
* `buildHNewStep` / `buildHNew`: scan `newEdges` non-destructively in `O(|newE| + 1)`.
* `buildHOldStep` / `buildHOld`: scan `oldEdges` non-destructively in `O(|oldE| + 1)`.

The top-level procedure `buildH` and its `Step2Graph`-based specification live in
`Arboricity/Add/ProgBuildH.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-! ### Output buffer assertion (`hBuffers`) and `O(1)` emit (`hBufEmit`) -/

/-- The three output buffers of capacity `cap` for `H` (`hEdges` of size `2 * cap`, `hCol` of
size `cap`, `hEdgeMap` of size `cap`) holding the prefix accumulated in `st`. -/
def hBuffers (hEdges hCol hEdgeMap cap : ℕ) (st : BuildHState) : Assn :=
  ⌜st.hEdges.length ≤ cap ∧ st.hCol.length = st.hEdges.length ∧
    st.edgeMap.length = st.hEdges.length⌝ *
  Assn.list hEdges (edgeCells st.hEdges) *
  Assn.block (hEdges + 2 * st.hEdges.length) (2 * (cap - st.hEdges.length)) *
  Assn.list hCol st.hCol *
  Assn.block (hCol + st.hEdges.length) (cap - st.hEdges.length) *
  Assn.list hEdgeMap st.edgeMap *
  Assn.block (hEdgeMap + st.hEdges.length) (cap - st.hEdges.length)

theorem hBuffers_eq (hEdges hCol hEdgeMap cap : ℕ) (st : BuildHState) :
    hBuffers hEdges hCol hEdgeMap cap st =
      ⌜st.hEdges.length ≤ cap ∧ st.hCol.length = st.hEdges.length ∧
        st.edgeMap.length = st.hEdges.length⌝ *
      Assn.list hEdges (edgeCells st.hEdges) *
      Assn.block (hEdges + 2 * st.hEdges.length) (2 * (cap - st.hEdges.length)) *
      Assn.list hCol st.hCol *
      Assn.block (hCol + st.hEdges.length) (cap - st.hEdges.length) *
      Assn.list hEdgeMap st.edgeMap *
      Assn.block (hEdgeMap + st.hEdges.length) (cap - st.hEdges.length) := rfl

theorem noDebt_hBuffers (hEdges hCol hEdgeMap cap : ℕ) (st : BuildHState) :
    Assn.NoDebt (hBuffers hEdges hCol hEdgeMap cap st) :=
  ((((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_block _ _)

instance Affine.hBuffers {hEdges hCol hEdgeMap cap : ℕ} {st : BuildHState} :
    Affine (hBuffers hEdges hCol hEdgeMap cap st) :=
  ⟨noDebt_hBuffers hEdges hCol hEdgeMap cap st⟩

/-- Three fresh blocks of sizes `2 * cap`, `cap`, `cap` form an empty `hBuffers`. -/
theorem blocks_le_hBuffers_empty (hEdges hCol hEdgeMap cap : ℕ) :
    Assn.block hEdges (2 * cap) * Assn.block hCol cap * Assn.block hEdgeMap cap ≤
      hBuffers hEdges hCol hEdgeMap cap BuildHState.empty := by
  rw [hBuffers_eq]
  simp only [BuildHState.empty, edgeCells, List.length_nil, Nat.zero_le, and_self, Assn.pure_of_holds,
    one_mul, List.flatMap_nil, Assn.list_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, mul_assoc]
  exact le_rfl

/-- `st.hCol` equals `(List.range st.toMultigraph.m).map st.colFn` whenever `st.hCol.length = st.hEdges.length`. -/
theorem BuildHState.hCol_eq_map_colFn {st : BuildHState}
    (hlen : st.hCol.length = st.hEdges.length) :
    st.hCol = (List.range st.toMultigraph.m).map st.colFn := by
  refine List.ext_getElem (by simp [BuildHState.toMultigraph, Multigraph.m, hlen]) fun j h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, BuildHState.colFn]
  exact (List.getD_eq_getElem _ 0 h₁).symm

/-- `hBuffers` depends only on `hEdges`, `hCol`, and `edgeMap` (not `touched` or `aside`). -/
theorem hBuffers_congr {hEdges hCol hEdgeMap cap : ℕ} {s₁ s₂ : BuildHState}
    (he : s₁.hEdges = s₂.hEdges) (hc : s₁.hCol = s₂.hCol) (hm : s₁.edgeMap = s₂.edgeMap) :
    hBuffers hEdges hCol hEdgeMap cap s₁ = hBuffers hEdges hCol hEdgeMap cap s₂ := by
  simp only [hBuffers, he, hc, hm]

private theorem block_pop_two {a k : ℕ} (hk : 0 < k) :
    Assn.block a (2 * k) =
      ⨆ (x : ℕ) (y : ℕ), (a ↦ x) * (a + 1 ↦ y) * Assn.block (a + 2) (2 * (k - 1)) := by
  conv_lhs => rw [show 2 * k = 2 + 2 * (k - 1) by omega, Assn.block_add]
  have h2 : Assn.block a 2 = ⨆ (x : ℕ) (y : ℕ), (a ↦ x) * (a + 1 ↦ y) := by
    simp only [Assn.block]
    apply le_antisymm
    · refine iSup_le fun l => Assn.pure_mul_le.mpr fun hl => ?_
      match l, hl with
      | [x, y], _ => exact Assn.le_iSup_of x (Assn.le_iSup_of y (by simp [Assn.list]))
    · refine iSup_le fun x => iSup_le fun y =>
        Assn.le_iSup_of [x, y] (by
          rw [Assn.pure_of_holds (show [x, y].length = 2 from rfl), one_mul]; simp [Assn.list])
  rw [h2]
  simp only [Assn.iSup_mul]

private theorem block_pop_one {a k : ℕ} (hk : 0 < k) :
    Assn.block a k = ⨆ (x : ℕ), (a ↦ x) * Assn.block (a + 1) (k - 1) := by
  conv_lhs => rw [show k = 1 + (k - 1) by omega, Assn.block_add]
  have h1 : Assn.block a 1 = ⨆ (x : ℕ), (a ↦ x) := by
    simp only [Assn.block]
    apply le_antisymm
    · refine iSup_le fun l => Assn.pure_mul_le.mpr fun hl => ?_
      match l, hl with
      | [x], _ => exact Assn.le_iSup_of x (by simp [Assn.list])
    · refine iSup_le fun x =>
        Assn.le_iSup_of [x] (by
          rw [Assn.pure_of_holds (show [x].length = 1 from rfl), one_mul]; simp [Assn.list])
  rw [h1]
  simp only [Assn.iSup_mul]

wram_def hBufEmit (hEdges, hCol, hEdgeMap, idx, u, v, c, e) {
  k := idx + idx
  mem[hEdges + k] := u
  mem[hEdges + (k + 1)] := v
  mem[hCol + idx] := c
  mem[hEdgeMap + idx] := e
  return idx + 1
}

/-- Emit one edge `(u, v)` with color `c` and `G`-edge index `e` into `hBuffers` in `O(1)`. -/
def hBufEmitSpec (w : ℕ) : Spec (ℕ × BuildHState) where
  pre := fun (cap, st) args =>
    ⨆ (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (u : ℕ) (v : ℕ) (c : ℕ) (e : ℕ),
      ⌜args = [hEdges, hCol, hEdgeMap, st.hEdges.length, u, v, c, e] ∧
        st.hEdges.length < cap ∧ 1 < 2 ^ w⌝ *
      hBuffers hEdges hCol hEdgeMap cap st
  post := fun (cap, st) args r =>
    ⨆ (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (u : ℕ) (v : ℕ) (c : ℕ) (e : ℕ),
      ⌜args = [hEdges, hCol, hEdgeMap, st.hEdges.length, u, v, c, e] ∧
        r = st.hEdges.length + 1⌝ *
      hBuffers hEdges hCol hEdgeMap cap
        { st with
          hEdges := st.hEdges ++ [(u, v)]
          hCol := st.hCol ++ [c]
          edgeMap := st.edgeMap ++ [e] }

theorem hBufEmit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hBufEmit) :
    Meets w p f ((hBufEmitSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨cap, st⟩ with hlt h1
  sep_apply hBuffers_eq hEdges hCol hEdgeMap cap st
  have hk_pos : 0 < cap - st.hEdges.length := by omega
  sep_apply block_pop_two hk_pos
  sep_apply block_pop_one hk_pos
  sep_apply block_pop_one hk_pos
  sep_words
  have h2idx_lt : st.hEdges.length + st.hEdges.length < 2 ^ w := by omega
  have h2idx1_lt : st.hEdges.length + st.hEdges.length + 1 < 2 ^ w := by omega
  have hidx1_lt : st.hEdges.length + 1 < 2 ^ w := by omega
  sep_run
  rw [hBuffers_eq]
  have hf_snoc : edgeCells (st.hEdges ++ [(u, v)]) = edgeCells st.hEdges ++ [u, v] := by
    simp [edgeCells, List.flatMap_append]
  have hlenE : (edgeCells st.hEdges).length = 2 * st.hEdges.length := by
    rw [length_edgeCells]; omega
  rw [hf_snoc, Assn.list_append, hlenE, Assn.list_cons, Assn.list_singleton,
    Assn.list_concat, Assn.list_concat, h_1, h_2]
  simp only [List.length_append, List.length_singleton]
  have hsub : cap - (st.hEdges.length + 1) = cap - st.hEdges.length - 1 := by omega
  have ha1 : hEdges + 2 * (st.hEdges.length + 1) = hEdges + 2 * st.hEdges.length + 2 := by omega
  have ha2 : hCol + (st.hEdges.length + 1) = hCol + st.hEdges.length + 1 := by omega
  have ha3 : hEdgeMap + (st.hEdges.length + 1) = hEdgeMap + st.hEdges.length + 1 := by omega
  rw [hsub, ha1, ha2, ha3]
  sep_entail

/-! ### Processing one new edge (`buildHNewStep`) and scanning `newEdges` (`buildHNew`) -/

wram_def buildHNewStep (pEdgeU pEdgeV pBlockOf pFlagsTest pLocalAdd pEmit pPush : ℕ)
    (ep, m, aBlk, aU, aLocal, aTouched, hEdges, hCol, hEdgeMap, hAside, idx, e) {
  u := pEdgeU(ep, e)
  v := pEdgeV(ep, m, e)
  bu := pBlockOf(aBlk, u)
  bv := pBlockOf(aBlk, v)
  uIn := pFlagsTest(aU, bu)
  vIn := pFlagsTest(aU, bv)
  if uIn == 1 {
    if vIn == 1 {
      t := pPush(hAside, e)
    } else {
      lv := pLocalAdd(aLocal, aTouched, bv)
      idx := pEmit(hEdges, hCol, hEdgeMap, idx, 0, lv, 0, e)
    }
  } else {
    lu := pLocalAdd(aLocal, aTouched, bu)
    idx := pEmit(hEdges, hCol, hEdgeMap, idx, lu, 0, 0, e)
  }
  return idx
}

/-- Context for Step 2 edge-scanning procedures (immutable graph, coloring, blocks, `U`, capacity). -/
structure BuildHCtx where
  G : Multigraph
  col : ℕ → ℕ
  B : ℕ → ℕ
  U : Finset ℕ
  cap : ℕ

/-- Spec for processing one new edge `e` in Step 2, advancing `st` to `stepNewEdge`. -/
def buildHNewStepSpec (w : ℕ) : Spec (BuildHCtx × BuildHState) where
  pre := fun (ctx, st) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aU : ℕ) (aLocal : ℕ) (aTouched : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ) (e : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aU, aLocal, aTouched, hEdges, hCol, hEdgeMap, hAside,
          st.hEdges.length, e] ∧
        ctx.G.IsValid ∧ IsStep2NewEdge ctx.G ctx.B ctx.U e ∧
        st.hEdges.length < ctx.cap ∧ st.aside.length < ctx.cap ∧
        ctx.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aU ctx.G.n ctx.U *
      localNum aLocal aTouched ctx.G.n st.touched *
      hBuffers hEdges hCol hEdgeMap ctx.cap st *
      Assn.vec hAside ctx.cap st.aside
  post := fun (ctx, st) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aU : ℕ) (aLocal : ℕ) (aTouched : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ) (e : ℕ),
      let st' := stepNewEdge ctx.G ctx.B ctx.U st e
      ⌜args = [ep, ctx.G.m, aBlk, aU, aLocal, aTouched, hEdges, hCol, hEdgeMap, hAside,
          st.hEdges.length, e] ∧
        r = st'.hEdges.length⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aU ctx.G.n ctx.U *
      localNum aLocal aTouched ctx.G.n st'.touched *
      hBuffers hEdges hCol hEdgeMap ctx.cap st' *
      Assn.vec hAside ctx.cap st'.aside

theorem buildHNewStep_meets {w : ℕ} {p : Program}
    {f pEdgeU pEdgeV pBlockOf pFlagsTest pLocalAdd pEmit pPush : ℕ}
    {K1 K2 K3 K4 K5 K6 K7 : ℕ}
    (hp : p.procs[f]? = some (buildHNewStep pEdgeU pEdgeV pBlockOf pFlagsTest pLocalAdd pEmit pPush))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => K1 * 1))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => K2 * 1))
    (hBlk : Meets w p pBlockOf (blockOfSpec.withCost fun _ _ => K3 * 1))
    (hFl : Meets w p pFlagsTest (flagsTestSpec.withCost fun _ _ => K4 * 1))
    (hLoc : Meets w p pLocalAdd ((localGetOrAddSpec w).withCost fun _ _ => K5 * 1))
    (hEm : Meets w p pEmit ((hBufEmitSpec w).withCost fun _ _ => K6 * 1))
    (hPs : Meets w p pPush (WordRAM.Std.stackPushSpec.withCost fun _ _ => K7 * 1)) :
    Meets w p f ((buildHNewStepSpec w).withCost fun _ _ =>
      K1 + K2 + 2 * K3 + 2 * K4 + K5 + K6 + K7 + 120) := by
  sep_enter ⟨ctx, st⟩ with hGvalid heNew hltE hltA hn h1
  obtain ⟨he_lt, hbu_lt, hbv_lt, _⟩ := heNew
  have hmemE : ctx.G.edges.getD e (0, 0) ∈ ctx.G.edges := by
    rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt
  have hu_lt : (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n := (hGvalid _ hmemE).1
  have hv_lt : (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n := (hGvalid _ hmemE).2.1
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G, ctx.col)
  subst hu hv
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.B)
  subst hbu hbv
  sep_step from (ctx.G.n, ctx.U)
  sep_step from (ctx.G.n, ctx.U)
  sep_step
  · -- `uIn = 1`, i.e. `bu ∈ U`
    have hbu_in : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.U := by
      by_contra hnot; rw [huIn] at hcond; simp only [hnot, ↓reduceIte] at hcond; omega
    sep_step
    · -- `vIn = 1`, i.e. `bv ∈ U`: push `e` onto `hAside`
      have hbv_in : ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.U := by
        by_contra hnot; rw [hvIn] at hcond_1; simp only [hnot, ↓reduceIte] at hcond_1; omega
      have hst' : stepNewEdge ctx.G ctx.B ctx.U st e = { st with aside := st.aside ++ [e] } := by
        unfold stepNewEdge; dsimp only; simp only [hbu_in, hbv_in, ↓reduceIte]
      sep_step from (ctx.cap, st.aside)
      sep_apply (hBuffers_congr (s₁ := stepNewEdge ctx.G ctx.B ctx.U st e) (s₂ := st)
        (by rw [hst']) (by rw [hst']) (by rw [hst'])).symm
      rw [show st.touched = (stepNewEdge ctx.G ctx.B ctx.U st e).touched by rw [hst'],
        show st.aside ++ [e] = (stepNewEdge ctx.G ctx.B ctx.U st e).aside by rw [hst'],
        show st.hEdges.length = (stepNewEdge ctx.G ctx.B ctx.U st e).hEdges.length by rw [hst']]
      sep_step
    · -- `vIn ≠ 1`, i.e. `bv ∉ U`: add `bv` to local numbering and emit `(0, lv)`
      have hbv_not : ctx.B (ctx.G.edges.getD e (0, 0)).2 ∉ ctx.U := by
        intro hin; rw [hvIn] at hcond_1; simp only [hin, ↓reduceIte] at hcond_1; exact hcond_1 rfl
      have hst' : stepNewEdge ctx.G ctx.B ctx.U st e =
          { st with
            touched := localAdd st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).2)
            hEdges := st.hEdges ++ [(0, localIdOf st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).2))]
            hCol := st.hCol ++ [0]
            edgeMap := st.edgeMap ++ [e] } := by
        unfold stepNewEdge; dsimp only; simp only [hbu_in, hbv_not, ↓reduceIte]
      sep_step
      sep_step from (ctx.G.n, st.touched)
      subst hlv
      sep_step from (ctx.cap, st)
      sep_apply hBuffers_congr (s₂ := stepNewEdge ctx.G ctx.B ctx.U st e)
        (by rw [hst']) (by rw [hst']) (by rw [hst'])
      rw [show localAdd st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).2) =
            (stepNewEdge ctx.G ctx.B ctx.U st e).touched by rw [hst'],
        show st.aside = (stepNewEdge ctx.G ctx.B ctx.U st e).aside by rw [hst']]
      sep_step
  · -- `uIn ≠ 1`, i.e. `bu ∉ U`: add `bu` to local numbering and emit `(lu, 0)`
    have hbu_not : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∉ ctx.U := by
      intro hin; rw [huIn] at hcond; simp only [hin, ↓reduceIte] at hcond; exact hcond rfl
    have hst' : stepNewEdge ctx.G ctx.B ctx.U st e =
        { st with
          touched := localAdd st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).1)
          hEdges := st.hEdges ++ [(localIdOf st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).1), 0)]
          hCol := st.hCol ++ [0]
          edgeMap := st.edgeMap ++ [e] } := by
      unfold stepNewEdge; dsimp only; simp only [hbu_not, ↓reduceIte]
    sep_step
    sep_step from (ctx.G.n, st.touched)
    subst hlu
    sep_step from (ctx.cap, st)
    sep_apply hBuffers_congr (s₂ := stepNewEdge ctx.G ctx.B ctx.U st e)
      (by rw [hst']) (by rw [hst']) (by rw [hst'])
    rw [show localAdd st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).1) =
          (stepNewEdge ctx.G ctx.B ctx.U st e).touched by rw [hst'],
      show st.aside = (stepNewEdge ctx.G ctx.B ctx.U st e).aside by rw [hst']]
    sep_step

wram_def buildHNew (pNewStep : ℕ)
    (ep, m, aBlk, aU, aLocal, aTouched, aNext, hNew, hEdges, hCol, hEdgeMap, hAside) {
  idx := 0
  cur := mem[hNew]
  while cur < m {
    idx := pNewStep(ep, m, aBlk, aU, aLocal, aTouched, hEdges, hCol, hEdgeMap, hAside, idx, cur)
    cur := mem[aNext + cur]
  }
  return idx
}

/-- Scan `newEdges` non-destructively to populate `H`'s star edges and `hAside`, returning the
number of remaining star new edges `stN.hEdges.length`. -/
def buildHNewSpec (w : ℕ) : Spec (BuildHCtx × List ℕ) where
  pre := fun (ctx, newE) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aU : ℕ) (aLocal : ℕ) (aTouched : ℕ) (aNext : ℕ) (hNew : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aU, aLocal, aTouched, aNext, hNew,
          hEdges, hCol, hEdgeMap, hAside] ∧
        ctx.G.IsValid ∧ (∀ e ∈ newE, IsStep2NewEdge ctx.G ctx.B ctx.U e) ∧
        newE.length ≤ ctx.cap ∧ ctx.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aU ctx.G.n ctx.U *
      localNum aLocal aTouched ctx.G.n [] *
      edgeList aNext ctx.G.m hNew newE *
      hBuffers hEdges hCol hEdgeMap ctx.cap BuildHState.empty *
      Assn.vec hAside ctx.cap []
  post := fun (ctx, newE) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aU : ℕ) (aLocal : ℕ) (aTouched : ℕ) (aNext : ℕ) (hNew : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ),
      let stN := buildHNewState ctx.G ctx.B ctx.U newE
      ⌜args = [ep, ctx.G.m, aBlk, aU, aLocal, aTouched, aNext, hNew,
          hEdges, hCol, hEdgeMap, hAside] ∧
        r = stN.hEdges.length⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aU ctx.G.n ctx.U *
      localNum aLocal aTouched ctx.G.n stN.touched *
      edgeList aNext ctx.G.m hNew newE *
      hBuffers hEdges hCol hEdgeMap ctx.cap stN *
      Assn.vec hAside ctx.cap stN.aside

theorem buildHNew_meets {w : ℕ} {p : Program} {f pNewStep K : ℕ}
    (hp : p.procs[f]? = some (buildHNew pNewStep))
    (hstep : Meets w p pNewStep ((buildHNewStepSpec w).withCost fun _ _ => K * 1)) :
    Meets w p f ((buildHNewSpec w).withCost fun x _ => (K + 45) * x.2.length + 30) := by
  sep_enter ⟨ctx, newE⟩ with hGvalid hnewAll hcap hn h1
  sep_apply edgeList_eq aNext ctx.G.m hNew newE
  sep_step
  sep_step
  sep_while (fun (st : List ℕ × List ℕ) =>
    let curSt := st.1.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty
    (⟨[ep, ctx.G.m, aBlk, aU, aLocal, aTouched, aNext, hNew, hEdges, hCol, hEdgeMap, hAside,
       curSt.hEdges.length, st.2.headD ctx.G.m],
      st.1 ++ st.2 = newE ∧ curSt.hEdges.length + curSt.aside.length = st.1.length,
      ((K + 45) * st.2.length : ℕ) + 10,
      [edgeStore ep ctx.G ctx.col,
       blocksAssn aBlk ctx.G.n ctx.B,
       flagArray aU ctx.G.n ctx.U,
       localNum aLocal aTouched ctx.G.n curSt.touched,
       hNew ↦ newE.headD ctx.G.m,
       hNew + 1 ↦ newE.getLastD ctx.G.m,
       edgeSeg aNext ctx.G.m st.1 (st.2.headD ctx.G.m),
       edgeSeg aNext ctx.G.m st.2 ctx.G.m,
       hBuffers hEdges hCol hEdgeMap ctx.cap curSt,
       Assn.vec hAside ctx.cap curSt.aside]⟩ : SInv))
    (fun st => st.2.length) from ([], newE) with ⟨pref, suff⟩
  · cases suff with
    | nil => simp at hcond
    | cons e rest =>
      simp only [List.headD_cons] at hcond ⊢
      have he_mem : e ∈ newE := by rw [← hinv]; simp
      have he_new : IsStep2NewEdge ctx.G ctx.B ctx.U e := hnewAll e he_mem
      have hlen_sum : pref.length + (rest.length + 1) = newE.length := by
        have := congrArg List.length hinv; simp at this; omega
      have hltE : (pref.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty).hEdges.length <
          ctx.cap := by omega
      have hltA : (pref.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty).aside.length <
          ctx.cap := by omega
      sep_apply edgeSeg_cons aNext ctx.G.m e rest ctx.G.m
      sep_step from (ctx, pref.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty)
      sep_step
      have hfold : (pref ++ [e]).foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty =
          stepNewEdge ctx.G ctx.B ctx.U
            (pref.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty) e := by
        simp [List.foldl_append]
      have hcnt' : (stepNewEdge ctx.G ctx.B ctx.U
            (pref.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty) e).hEdges.length +
          (stepNewEdge ctx.G ctx.B ctx.U
            (pref.foldl (stepNewEdge ctx.G ctx.B ctx.U) BuildHState.empty) e).aside.length =
          pref.length + 1 := by
        rw [stepNewEdge_count]; omega
      have hseg_join : edgeSeg aNext ctx.G.m pref e * (aNext + e ↦ rest.headD ctx.G.m) =
          edgeSeg aNext ctx.G.m (pref ++ [e]) (rest.headD ctx.G.m) := by
        rw [edgeSeg_snoc, Assn.pure_of_holds h, one_mul]
      sep_exists (pref ++ [e], rest)
      · rw [hseg_join]; sep_entail
  · have hsuff_nil : suff = [] := by
      cases suff with
      | nil => rfl
      | cons e rest =>
        simp only [List.headD_cons] at hcond
        have he_mem : e ∈ newE := by rw [← hinv]; simp
        have := (hnewAll e he_mem).1; omega
    subst hsuff_nil
    have hpref_eq : pref = newE := by simpa using hinv
    subst hpref_eq
    sep_step
    rw [edgeList_eq]
    simp only [List.headD_nil, edgeSeg_nil]
    sep_entail
  · rw [edgeSeg_nil]; sep_entail

/-! ### Processing one old edge (`buildHOldStep`) and scanning `oldEdges` (`buildHOld`) -/

wram_def buildHOldStep (pEdgeU pEdgeV pEdgeCol pBlockOf pLocalAdd pEmit : ℕ)
    (ep, m, aBlk, aLocal, aTouched, hEdges, hCol, hEdgeMap, idx, e) {
  u := pEdgeU(ep, e)
  v := pEdgeV(ep, m, e)
  c := pEdgeCol(ep, m, e)
  bu := pBlockOf(aBlk, u)
  bv := pBlockOf(aBlk, v)
  lu := pLocalAdd(aLocal, aTouched, bu)
  lv := pLocalAdd(aLocal, aTouched, bv)
  idx := pEmit(hEdges, hCol, hEdgeMap, idx, lu, lv, c, e)
  return idx
}

/-- Spec for processing one old edge `e` in Step 2, advancing `st` to `stepOldEdge`. -/
def buildHOldStepSpec (w : ℕ) : Spec (BuildHCtx × BuildHState) where
  pre := fun (ctx, st) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aLocal : ℕ) (aTouched : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (e : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aLocal, aTouched, hEdges, hCol, hEdgeMap,
          st.hEdges.length, e] ∧
        ctx.G.IsValid ∧ IsStep2OldEdge ctx.G ctx.B ctx.U e ∧
        st.hEdges.length < ctx.cap ∧ ctx.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      localNum aLocal aTouched ctx.G.n st.touched *
      hBuffers hEdges hCol hEdgeMap ctx.cap st
  post := fun (ctx, st) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aLocal : ℕ) (aTouched : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (e : ℕ),
      let st' := stepOldEdge ctx.G ctx.col ctx.B st e
      ⌜args = [ep, ctx.G.m, aBlk, aLocal, aTouched, hEdges, hCol, hEdgeMap,
          st.hEdges.length, e] ∧
        r = st'.hEdges.length⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      localNum aLocal aTouched ctx.G.n st'.touched *
      hBuffers hEdges hCol hEdgeMap ctx.cap st'

theorem buildHOldStep_meets {w : ℕ} {p : Program}
    {f pEdgeU pEdgeV pEdgeCol pBlockOf pLocalAdd pEmit : ℕ}
    {K1 K2 K3 K4 K5 K6 : ℕ}
    (hp : p.procs[f]? = some (buildHOldStep pEdgeU pEdgeV pEdgeCol pBlockOf pLocalAdd pEmit))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => K1 * 1))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => K2 * 1))
    (hC : Meets w p pEdgeCol (edgeGetColSpec.withCost fun _ _ => K3 * 1))
    (hBlk : Meets w p pBlockOf (blockOfSpec.withCost fun _ _ => K4 * 1))
    (hLoc : Meets w p pLocalAdd ((localGetOrAddSpec w).withCost fun _ _ => K5 * 1))
    (hEm : Meets w p pEmit ((hBufEmitSpec w).withCost fun _ _ => K6 * 1)) :
    Meets w p f ((buildHOldStepSpec w).withCost fun _ _ =>
      K1 + K2 + K3 + 2 * K4 + 2 * K5 + K6 + 100) := by
  sep_enter ⟨ctx, st⟩ with hGvalid heOld hltE hn h1
  obtain ⟨he_lt, hbu_lt, hbv_lt, _, _, _⟩ := heOld
  have hmemE : ctx.G.edges.getD e (0, 0) ∈ ctx.G.edges := by
    rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt
  have hu_lt : (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n := (hGvalid _ hmemE).1
  have hv_lt : (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n := (hGvalid _ hmemE).2.1
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G, ctx.col)
  subst hu hv
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.B)
  subst hbu hbv
  sep_step from (ctx.G.n, st.touched)
  subst hlu
  sep_step from (ctx.G.n, localAdd st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).1))
  subst hlv
  sep_step from (ctx.cap, st)
  sep_apply hBuffers_congr
    (s₁ := { st with
      hEdges := st.hEdges ++ [(localIdOf st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).1),
        localIdOf (localAdd st.touched (ctx.B (ctx.G.edges.getD e (0, 0)).1))
          (ctx.B (ctx.G.edges.getD e (0, 0)).2))]
      hCol := st.hCol ++ [ctx.col e]
      edgeMap := st.edgeMap ++ [e] })
    (s₂ := stepOldEdge ctx.G ctx.col ctx.B st e) rfl rfl rfl
  sep_step
  simp [stepOldEdge, hidx]

wram_def buildHOld (pOldStep : ℕ)
    (ep, m, aBlk, aLocal, aTouched, aNext, hOld, hEdges, hCol, hEdgeMap, idx) {
  cur := mem[hOld]
  while cur < m {
    idx := pOldStep(ep, m, aBlk, aLocal, aTouched, hEdges, hCol, hEdgeMap, idx, cur)
    cur := mem[aNext + cur]
  }
  return idx
}

/-- Scan `oldEdges` non-destructively to append all old edges to `H`, returning the new edge
count `H.m`. -/
def buildHOldSpec (w : ℕ) : Spec (BuildHCtx × BuildHState × List ℕ) where
  pre := fun (ctx, st0, oldE) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aLocal : ℕ) (aTouched : ℕ) (aNext : ℕ) (hOld : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aLocal, aTouched, aNext, hOld,
          hEdges, hCol, hEdgeMap, st0.hEdges.length] ∧
        ctx.G.IsValid ∧ (∀ e ∈ oldE, IsStep2OldEdge ctx.G ctx.B ctx.U e) ∧
        st0.hEdges.length + oldE.length ≤ ctx.cap ∧ ctx.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      localNum aLocal aTouched ctx.G.n st0.touched *
      edgeList aNext ctx.G.m hOld oldE *
      hBuffers hEdges hCol hEdgeMap ctx.cap st0
  post := fun (ctx, st0, oldE) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aLocal : ℕ) (aTouched : ℕ) (aNext : ℕ) (hOld : ℕ)
      (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ),
      let st1 := oldE.foldl (stepOldEdge ctx.G ctx.col ctx.B) st0
      ⌜args = [ep, ctx.G.m, aBlk, aLocal, aTouched, aNext, hOld,
          hEdges, hCol, hEdgeMap, st0.hEdges.length] ∧
        r = st1.hEdges.length⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      localNum aLocal aTouched ctx.G.n st1.touched *
      edgeList aNext ctx.G.m hOld oldE *
      hBuffers hEdges hCol hEdgeMap ctx.cap st1

theorem buildHOld_meets {w : ℕ} {p : Program} {f pOldStep K : ℕ}
    (hp : p.procs[f]? = some (buildHOld pOldStep))
    (hstep : Meets w p pOldStep ((buildHOldStepSpec w).withCost fun _ _ => K * 1)) :
    Meets w p f ((buildHOldSpec w).withCost fun x _ => (K + 45) * x.2.2.length + 30) := by
  sep_enter ⟨ctx, st0, oldE⟩ with hGvalid holdAll hcap hn h1
  sep_apply edgeList_eq aNext ctx.G.m hOld oldE
  sep_step
  sep_while (fun (st : List ℕ × List ℕ) =>
    let curSt := st.1.foldl (stepOldEdge ctx.G ctx.col ctx.B) st0
    (⟨[ep, ctx.G.m, aBlk, aLocal, aTouched, aNext, hOld, hEdges, hCol, hEdgeMap,
       curSt.hEdges.length, st.2.headD ctx.G.m],
      st.1 ++ st.2 = oldE ∧ curSt.hEdges.length = st0.hEdges.length + st.1.length,
      ((K + 45) * st.2.length : ℕ) + 10,
      [edgeStore ep ctx.G ctx.col,
       blocksAssn aBlk ctx.G.n ctx.B,
       localNum aLocal aTouched ctx.G.n curSt.touched,
       hOld ↦ oldE.headD ctx.G.m,
       hOld + 1 ↦ oldE.getLastD ctx.G.m,
       edgeSeg aNext ctx.G.m st.1 (st.2.headD ctx.G.m),
       edgeSeg aNext ctx.G.m st.2 ctx.G.m,
       hBuffers hEdges hCol hEdgeMap ctx.cap curSt]⟩ : SInv))
    (fun st => st.2.length) from ([], oldE) with ⟨pref, suff⟩
  · cases suff with
    | nil => simp at hcond
    | cons e rest =>
      simp only [List.headD_cons] at hcond ⊢
      have he_mem : e ∈ oldE := by rw [← hinv]; simp
      have he_old : IsStep2OldEdge ctx.G ctx.B ctx.U e := holdAll e he_mem
      have hlen_sum : pref.length + (rest.length + 1) = oldE.length := by
        have := congrArg List.length hinv; simp at this; omega
      have hltE : (pref.foldl (stepOldEdge ctx.G ctx.col ctx.B) st0).hEdges.length <
          ctx.cap := by omega
      sep_apply edgeSeg_cons aNext ctx.G.m e rest ctx.G.m
      sep_step from (ctx, pref.foldl (stepOldEdge ctx.G ctx.col ctx.B) st0)
      sep_step
      have hfold : (pref ++ [e]).foldl (stepOldEdge ctx.G ctx.col ctx.B) st0 =
          stepOldEdge ctx.G ctx.col ctx.B
            (pref.foldl (stepOldEdge ctx.G ctx.col ctx.B) st0) e := by
        simp [List.foldl_append]
      have hcnt' : (stepOldEdge ctx.G ctx.col ctx.B
            (pref.foldl (stepOldEdge ctx.G ctx.col ctx.B) st0) e).hEdges.length =
          st0.hEdges.length + (pref.length + 1) := by
        rw [(stepOldEdge_count ..).1]; omega
      have hseg_join : edgeSeg aNext ctx.G.m pref e * (aNext + e ↦ rest.headD ctx.G.m) =
          edgeSeg aNext ctx.G.m (pref ++ [e]) (rest.headD ctx.G.m) := by
        rw [edgeSeg_snoc, Assn.pure_of_holds h, one_mul]
      sep_exists (pref ++ [e], rest)
      · rw [hseg_join]; sep_entail
  · have hsuff_nil : suff = [] := by
      cases suff with
      | nil => rfl
      | cons e rest =>
        simp only [List.headD_cons] at hcond
        have he_mem : e ∈ oldE := by rw [← hinv]; simp
        have := (holdAll e he_mem).1; omega
    subst hsuff_nil
    have hpref_eq : pref = oldE := by simpa using hinv
    subst hpref_eq
    sep_step
    rw [edgeList_eq]
    simp only [List.headD_nil, edgeSeg_nil]
    sep_entail
  · rw [edgeSeg_nil]; sep_entail

end Arboricity.Add
