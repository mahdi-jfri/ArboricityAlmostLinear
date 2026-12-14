module

public import Arboricity.Add.ProgReverseHDefs
public import Arboricity.Add.ProgBlocks
public import Arboricity.Add.ProgEdges
public import WordRAM.Std.Stack

/-!
# Reverse Step 2 and Steps 3–6 helpers: proposed colors and mapping `S` to `X`

This file implements the reverse steps after Theorem 3 returns a proposed coloring `c'` and tight
set `S ⊆ V(H)` (Sections 4.1 and 4.4),
specified directly in terms
of `Arboricity.Add.liftColor`, `edgeInsideBlocks`, `step4State`/`step5State`/`step6PreState`, and
`Step2Outcome.X`:

> Proposed colors from Theorem 3 live in a local array of length `|E(H)|` discarded before
> recursing. Steps 4–6 copy only accepted colors into the edges' color fields, keeping restored
> old colors intact and stored edges unchanged.

Procedures:
* `copyProposedColors (src, dst, hM)`: copies proposed colors from Theorem 3's output into a local
  array of length `|E(H)|`. Cost `O(|E(H)| + 1)`.
* `applyProposedAll (pEdgeSetCol) (ep, m, hEdgeMap, propCol, hM)`: updates `G`'s edge store to
  `liftColor edgeMap c' col` (Steps 4 and 5). Cost `O(|E(H)| + 1)`.
* `applyOutsideStep` / `applyProposedOutside`: updates `G`'s edge store to
  `fun j => if edgeInsideBlocks G blk X j then col j else liftColor edgeMap c' col j` (Step 6,
  matching `(step6PreState out).col`). Cost `O(|E(H)| + 1)`.
* `mapTightSetToX (pMapBack, pFlagSetOne, pPush) (aTouched, aX, sArr, sLen, uArr, uLen, xOut)`:
  maps `S \ {r}` back to old block names through `aTouched`, combines with `U` to form
  `X = (S \ {r}) ∪ U` (`Step2Outcome.X`) in `xOut`, and sets the `inX` flag array (Step 3).
  Cost `O(|S| + |U| + 1)`.
* `reverseHMod`: the `WordRAM.Module` bundling all reverse-step procedures, with
  `reverseHMod_meets` and `reverseHMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### `copyProposedColors`: copy proposed colors into a local array of length `|E(H)|` -/

wram_def copyProposedColors (src, dst, hM) {
  for i in 0 .. hM {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- Copy the proposed colors array `pCol` (of length `|E(H)|`) from `src` into a fresh local
buffer of length `|E(H)|` at `dst` in `O(|E(H)| + 1)`. -/
def copyProposedColorsSpec (w : ℕ) : Spec (List ℕ) where
  pre pCol args := ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, pCol.length] ∧ 1 < 2 ^ w⌝ *
    Assn.list src pCol * Assn.block dst pCol.length
  post pCol args r := ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, pCol.length] ∧ r = 0⌝ *
    Assn.list src pCol * Assn.list dst pCol

theorem copyProposedColors_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyProposedColors) :
    Meets w p f ((copyProposedColorsSpec w).withCost fun pCol _ => 25 * pCol.length + 20) := by
  sep_enter pCol with h1
  have hblk : Assn.block dst pCol.length =
      ⨆ ys : List ℕ, ⌜ys.length = pCol.length⌝ * Assn.list dst ys := rfl
  sep_apply hblk
  sep_for fun i =>
    ⟨[src, dst, pCol.length, i], i ≤ pCol.length, 15 * (pCol.length - i) + 5,
     [Assn.list src pCol, Assn.list dst (pCol.take i ++ ys.drop i)]⟩
  · sep_run
    exact WordRAM.Std.set_take_append_drop hhi h.ge rfl
  · have hdone : pCol.take pCol.length ++ ys.drop pCol.length = pCol := by
      rw [List.take_length, ← h, List.drop_length, List.append_nil]
    rw [hdone]
    sep_run

/-! ### `applyProposedAll`: accept all proposed colors into `G`'s edge store (Steps 4 & 5) -/

wram_def applyProposedAll (pEdgeSetCol : ℕ) (ep, m, hEdgeMap, propCol, hM) {
  for i in 0 .. hM {
    e := mem[hEdgeMap + i]
    c := mem[propCol + i]
    t := pEdgeSetCol(ep, m, e, c)
    t := 0
  }
  return 0
}

/-- Copy every proposed color `c' i` into `G`'s edge store at `edgeMap[i]` in `O(|E(H)| + 1)`,
producing `liftColor edgeMap c' col` (`(step4State out).col` and `(step5State out rep).col`). -/
def applyProposedAllSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ) × List ℕ × (ℕ → ℕ)) where
  pre := fun (G, col, edgeMap, c') args =>
    ⨆ (ep : ℕ) (hEdgeMap : ℕ) (propCol : ℕ),
      ⌜args = [ep, G.m, hEdgeMap, propCol, edgeMap.length] ∧
        edgeMap.Nodup ∧ (∀ e ∈ edgeMap, e < G.m) ∧ 1 < 2 ^ w⌝ *
      edgeStore ep G col * Assn.list hEdgeMap edgeMap *
      Assn.list propCol ((List.range edgeMap.length).map c')
  post := fun (G, col, edgeMap, c') args r =>
    ⨆ (ep : ℕ) (hEdgeMap : ℕ) (propCol : ℕ),
      ⌜args = [ep, G.m, hEdgeMap, propCol, edgeMap.length] ∧ r = 0⌝ *
      edgeStore ep G (liftColor edgeMap c' col) *
      Assn.list hEdgeMap edgeMap *
      Assn.list propCol ((List.range edgeMap.length).map c')

theorem applyProposedAll_meets {w : ℕ} {p : Program} {f pEdgeSetCol K : ℕ}
    (hp : p.procs[f]? = some (applyProposedAll pEdgeSetCol))
    (hset : Meets w p pEdgeSetCol (edgeSetColSpec.withCost fun _ _ => K * 1)) :
    Meets w p f ((applyProposedAllSpec w).withCost fun x _ =>
      (K + 45) * x.2.2.1.length + 25) := by
  sep_enter ⟨G, col, edgeMap, c'⟩ with hnd hall h1
  let pCol := (List.range edgeMap.length).map c'
  have hpCol_len : pCol.length = edgeMap.length := by simp [pCol]
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[ep, G.m, hEdgeMap, propCol, edgeMap.length, i, st.1, st.2, 0],
     i ≤ edgeMap.length,
     ((K + 35) * (edgeMap.length - i) : ℕ) + 10,
     [edgeStore ep G (applyColorsAll col (edgeMap.take i) (pCol.take i)),
      Assn.list hEdgeMap edgeMap, Assn.list propCol pCol]⟩)
    with ⟨te, tc⟩
  · have he_lt : edgeMap[i] < G.m := hall edgeMap[i] (List.getElem_mem hhi)
    have hstep : Function.update (applyColorsAll col (edgeMap.take i) (pCol.take i))
        edgeMap[i] (pCol[i]'(by omega)) =
        applyColorsAll col (edgeMap.take (i + 1)) (pCol.take (i + 1)) := by
      unfold applyColorsAll
      rw [zip_take_succ edgeMap pCol hhi (by omega), List.foldl_append]
      rfl
    sep_step
    sep_step
    sep_step from (G, applyColorsAll col (edgeMap.take i) (pCol.take i))
    rw [hstep]
    sep_step
  · have hdone : applyColorsAll col (edgeMap.take edgeMap.length) (pCol.take edgeMap.length) =
        liftColor edgeMap c' col := by
      rw [List.take_length, ← hpCol_len, List.take_length]
      exact applyColorsAll_eq_liftColor hnd
    rw [hdone]
    sep_run

/-! ### `applyProposedOutside`: accept proposed colors only outside `X` (Step 6) -/

wram_def applyOutsideStep (pEdgeU pEdgeV pBlockOf pFlagsTest pEdgeSetCol : ℕ)
    (ep, m, aBlk, aX, e, c) {
  u := pEdgeU(ep, e)
  v := pEdgeV(ep, m, e)
  bu := pBlockOf(aBlk, u)
  bv := pBlockOf(aBlk, v)
  uIn := pFlagsTest(aX, bu)
  vIn := pFlagsTest(aX, bv)
  if uIn == 1 {
    if vIn == 1 {
      t := 0
    } else {
      t := pEdgeSetCol(ep, m, e, c)
    }
  } else {
    t := pEdgeSetCol(ep, m, e, c)
  }
  return 0
}

/-- Context for Step 6 outside-color acceptance. -/
structure ApplyOutCtx where
  G : Multigraph
  B : ℕ → ℕ
  X : Finset ℕ

/-- Update `e`'s color to `c` iff `e` has an endpoint block outside `X`. -/
def applyOutsideStepSpec (w : ℕ) : Spec (ApplyOutCtx × (ℕ → ℕ)) where
  pre := fun (ctx, col) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (e : ℕ) (c : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, e, c] ∧ ctx.G.IsValid ∧ e < ctx.G.m ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G col * blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X
  post := fun (ctx, col) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (e : ℕ) (c : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, e, c] ∧ r = 0⌝ *
      edgeStore ep ctx.G
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e then col else Function.update col e c) *
      blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X

theorem applyOutsideStep_meets {w : ℕ} {p : Program}
    {f pEdgeU pEdgeV pBlockOf pFlagsTest pEdgeSetCol : ℕ}
    {K1 K2 K3 K4 K5 : ℕ}
    (hp : p.procs[f]? = some (applyOutsideStep pEdgeU pEdgeV pBlockOf pFlagsTest pEdgeSetCol))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => K1 * 1))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => K2 * 1))
    (hBlk : Meets w p pBlockOf (blockOfSpec.withCost fun _ _ => K3 * 1))
    (hFl : Meets w p pFlagsTest (flagsTestSpec.withCost fun _ _ => K4 * 1))
    (hSet : Meets w p pEdgeSetCol (edgeSetColSpec.withCost fun _ _ => K5 * 1)) :
    Meets w p f ((applyOutsideStepSpec w).withCost fun _ _ =>
      K1 + K2 + 2 * K3 + 2 * K4 + K5 + 100) := by
  sep_enter ⟨ctx, col⟩ with hGvalid he hbu_lt hbv_lt h1
  have hmemE : ctx.G.edges.getD e (0, 0) ∈ ctx.G.edges := by
    rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
  have hu_lt : (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n := (hGvalid _ hmemE).1
  have hv_lt : (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n := (hGvalid _ hmemE).2.1
  have hins := edgeInsideBlocks_iff_getD (G := ctx.G) (blk := ctx.B) (B := ctx.X) he
  sep_step from (ctx.G, col)
  sep_step from (ctx.G, col)
  subst hu hv
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.B)
  subst hbu hbv
  sep_step from (ctx.G.n, ctx.X)
  sep_step from (ctx.G.n, ctx.X)
  sep_step
  · have hbu_in : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X := by
      by_contra hnot; rw [huIn] at hcond; simp only [hnot, ↓reduceIte] at hcond; omega
    sep_step
    · have hbv_in : ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X := by
        by_contra hnot; rw [hvIn] at hcond_1; simp only [hnot, ↓reduceIte] at hcond_1; omega
      have hsame : (if edgeInsideBlocks ctx.G ctx.B ctx.X e then col else Function.update col e c) =
          col := by simp only [hins.2 ⟨hbu_in, hbv_in⟩, ↓reduceIte]
      sep_run
      exact hsame.symm
    · have hbv_not : ctx.B (ctx.G.edges.getD e (0, 0)).2 ∉ ctx.X := by
        intro hin; rw [hvIn] at hcond_1; simp only [hin, ↓reduceIte] at hcond_1; exact hcond_1 rfl
      have hnot : ¬ edgeInsideBlocks ctx.G ctx.B ctx.X e := fun h => hbv_not (hins.1 h).2
      have hupd : (if edgeInsideBlocks ctx.G ctx.B ctx.X e then col else Function.update col e c) =
          Function.update col e c := by simp only [hnot, ↓reduceIte]
      sep_step from (ctx.G, col)
      sep_step
      exact hupd.symm
  · have hbu_not : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∉ ctx.X := by
      intro hin; rw [huIn] at hcond; simp only [hin, ↓reduceIte] at hcond; exact hcond rfl
    have hnot : ¬ edgeInsideBlocks ctx.G ctx.B ctx.X e := fun h => hbu_not (hins.1 h).1
    have hupd : (if edgeInsideBlocks ctx.G ctx.B ctx.X e then col else Function.update col e c) =
        Function.update col e c := by simp only [hnot, ↓reduceIte]
    sep_step from (ctx.G, col)
    sep_step
    exact hupd.symm

wram_def applyProposedOutside (pStep : ℕ) (ep, m, aBlk, aX, hEdgeMap, propCol, hM) {
  for i in 0 .. hM {
    e := mem[hEdgeMap + i]
    c := mem[propCol + i]
    t := pStep(ep, m, aBlk, aX, e, c)
    t := 0
  }
  return 0
}

/-- Copy proposed colors into `G`'s edge store only for edges with an endpoint outside `X`
(Step 6), leaving colors inside `X` intact and producing `(step6PreState out).col` (see
`step6PreState_col_eq`). Cost `O(|E(H)| + 1)`. -/
def applyProposedOutsideSpec (w : ℕ) : Spec (ApplyOutCtx × (ℕ → ℕ) × List ℕ × (ℕ → ℕ)) where
  pre := fun (ctx, col, edgeMap, c') args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (hEdgeMap : ℕ) (propCol : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, hEdgeMap, propCol, edgeMap.length] ∧
        ctx.G.IsValid ∧ edgeMap.Nodup ∧ (∀ e ∈ edgeMap, e < ctx.G.m) ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G col * blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X *
      Assn.list hEdgeMap edgeMap * Assn.list propCol ((List.range edgeMap.length).map c')
  post := fun (ctx, col, edgeMap, c') args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (hEdgeMap : ℕ) (propCol : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, hEdgeMap, propCol, edgeMap.length] ∧ r = 0⌝ *
      edgeStore ep ctx.G
        (fun j => if edgeInsideBlocks ctx.G ctx.B ctx.X j then col j
                  else liftColor edgeMap c' col j) *
      blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X *
      Assn.list hEdgeMap edgeMap * Assn.list propCol ((List.range edgeMap.length).map c')

theorem applyProposedOutside_meets {w : ℕ} {p : Program} {f pStep K : ℕ}
    (hp : p.procs[f]? = some (applyProposedOutside pStep))
    (hstep : Meets w p pStep ((applyOutsideStepSpec w).withCost fun _ _ => K * 1)) :
    Meets w p f ((applyProposedOutsideSpec w).withCost fun x _ =>
      (K + 45) * x.2.2.1.length + 25) := by
  sep_enter ⟨ctx, col, edgeMap, c'⟩ with hGvalid hnd hall h1
  sep_apply blocksAssn_isBlockPart (a := aBlk) (n := ctx.G.n) (blk := ctx.B)
  let pCol := (List.range edgeMap.length).map c'
  have hpCol_len : pCol.length = edgeMap.length := by simp [pCol]
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[ep, ctx.G.m, aBlk, aX, hEdgeMap, propCol, edgeMap.length, i, st.1, st.2, 0],
     i ≤ edgeMap.length,
     ((K + 35) * (edgeMap.length - i) : ℕ) + 10,
     [edgeStore ep ctx.G
        (applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take i) (pCol.take i)),
      blocksAssn aBlk ctx.G.n ctx.B,
      flagArray aX ctx.G.n ctx.X,
      Assn.list hEdgeMap edgeMap, Assn.list propCol pCol]⟩)
    with ⟨te, tc⟩
  · have he_lt : edgeMap[i] < ctx.G.m := hall edgeMap[i] (List.getElem_mem hhi)
    have hmemE : ctx.G.edges.getD edgeMap[i] (0, 0) ∈ ctx.G.edges := by
      rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt
    have hbu_lt : ctx.B (ctx.G.edges.getD edgeMap[i] (0, 0)).1 < ctx.G.n :=
      h.1 _ (hGvalid _ hmemE).1
    have hbv_lt : ctx.B (ctx.G.edges.getD edgeMap[i] (0, 0)).2 < ctx.G.n :=
      h.1 _ (hGvalid _ hmemE).2.1
    have hins := edgeInsideBlocks_iff_getD (G := ctx.G) (blk := ctx.B) (B := ctx.X) he_lt
    have hupd : (if edgeInsideBlocks ctx.G ctx.B ctx.X edgeMap[i] then
          applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take i) (pCol.take i)
        else Function.update
          (applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take i) (pCol.take i))
          edgeMap[i] (pCol[i]'(by omega))) =
        applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take (i + 1)) (pCol.take (i + 1)) := by
      have hfold : applyColorIfOutside ctx.G ctx.B ctx.X
          (applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take i) (pCol.take i))
          (edgeMap[i], pCol[i]'(by omega)) =
          applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take (i + 1)) (pCol.take (i + 1)) := by
        unfold applyColorsOutside
        rw [zip_take_succ edgeMap pCol hhi (by omega), List.foldl_append]
        rfl
      rw [← hfold]; unfold applyColorIfOutside; dsimp only
      by_cases h' : edgeInsideBlocks ctx.G ctx.B ctx.X edgeMap[i]
      · simp only [h', hins.1 h', and_self, ↓reduceIte]
      · have hnot : ¬ (ctx.B (ctx.G.edges.getD edgeMap[i] (0, 0)).1 ∈ ctx.X ∧
            ctx.B (ctx.G.edges.getD edgeMap[i] (0, 0)).2 ∈ ctx.X) := fun hk => h' (hins.2 hk)
        simp only [h', hnot, ↓reduceIte]
    sep_step
    sep_step
    sep_step from (ctx, applyColorsOutside ctx.G ctx.B ctx.X col (edgeMap.take i) (pCol.take i))
    rw [hupd]
    sep_step
  · have hdone : applyColorsOutside ctx.G ctx.B ctx.X col
        (edgeMap.take edgeMap.length) (pCol.take edgeMap.length) =
        fun j => if edgeInsideBlocks ctx.G ctx.B ctx.X j then col j
                 else liftColor edgeMap c' col j := by
      rw [List.take_length, ← hpCol_len, List.take_length]
      exact applyColorsOutside_eq hnd hall
    rw [hdone]
    sep_run

/-! ### `mapTightSetToX`: map tight set `S ⊆ V(H)` back to `X = (S \ {r}) ∪ U` (Step 3) -/

wram_def mapTightSetToX (pMapBack pFlagSetOne pPush : ℕ)
    (aTouched, aX, sArr, sLen, uArr, uLen, xOut) {
  for i in 0 .. sLen {
    v := mem[sArr + i]
    if 0 < v {
      b := pMapBack(aTouched, v)
      t := pFlagSetOne(aX, b)
      t := pPush(xOut, b)
    }
    t := 0
  }
  for j in 0 .. uLen {
    u := mem[uArr + j]
    t := pFlagSetOne(aX, u)
    t := pPush(xOut, u)
    t := 0
  }
  return 0
}

/-- Map tight set `sVerts ⊆ {0, …, touched.length}` back through `aTouched` (dropping `r = 0`)
and combine with `uVerts` to populate `xOut` with a list `xList` representing
`X = (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ uVerts.toFinset`
(`Step2Outcome.X`) and set `flagArray aX n X`. When `touched`, `sVerts`, `uVerts` are duplicate-free
and `touched` is disjoint from `uVerts`, `xList` is `Nodup` (so `xList.length = X.card`).
Cost `O(|S| + |U| + 1)`. -/
def mapTightSetToXSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, touched, sVerts, uVerts, cap) args =>
    ⨆ (aLocal : ℕ) (aTouched : ℕ) (aX : ℕ) (sArr : ℕ) (uArr : ℕ) (xOut : ℕ),
      ⌜args = [aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut] ∧
        (∀ b ∈ touched, b < n) ∧
        (∀ v ∈ sVerts, v ≤ touched.length) ∧
        (∀ u ∈ uVerts, u < n) ∧
        sVerts.length + uVerts.length ≤ cap ∧ 1 < 2 ^ w⌝ *
      localNum aLocal aTouched n touched *
      flagArray aX n ∅ *
      Assn.list sArr sVerts *
      Assn.list uArr uVerts *
      Assn.vec xOut cap []
  post := fun (n, touched, sVerts, uVerts, cap) args r =>
    ⨆ (aLocal : ℕ) (aTouched : ℕ) (aX : ℕ) (sArr : ℕ) (uArr : ℕ) (xOut : ℕ) (xList : List ℕ),
      let X := (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ uVerts.toFinset
      ⌜args = [aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut] ∧ r = 0 ∧
        xList.toFinset = X ∧
        (touched.Nodup → sVerts.Nodup → uVerts.Nodup → (∀ b ∈ touched, b ∉ uVerts) → xList.Nodup)⌝ *
      localNum aLocal aTouched n touched *
      flagArray aX n X *
      Assn.list sArr sVerts *
      Assn.list uArr uVerts *
      Assn.vec xOut cap xList

theorem mapTightSetToX_meets {w : ℕ} {p : Program}
    {f pMapBack pFlagSetOne pPush K1 K2 K3 : ℕ}
    (hp : p.procs[f]? = some (mapTightSetToX pMapBack pFlagSetOne pPush))
    (hMap : Meets w p pMapBack (localMapBackSpec.withCost fun _ _ => K1 * 1))
    (hSet : Meets w p pFlagSetOne ((flagsSetOneSpec w).withCost fun _ _ => K2 * 1))
    (hPush : Meets w p pPush (WordRAM.Std.stackPushSpec.withCost fun _ _ => K3 * 1)) :
    Meets w p f ((mapTightSetToXSpec w).withCost fun x _ =>
      (K1 + K2 + K3 + 60) * (x.2.2.1.length + x.2.2.2.1.length) + 40) := by
  sep_enter ⟨n, touched, sVerts, uVerts, cap⟩ with hTlt hSle hUlt hcap h1
  let sPref (i : ℕ) : List ℕ :=
    ((sVerts.take i).filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0)
  have hsPref_len : ∀ i, (sPref i).length ≤ i := fun i => by
    dsimp only [sPref]
    calc (((sVerts.take i).filter _).map _).length
        = ((sVerts.take i).filter _).length := List.length_map ..
      _ ≤ (sVerts.take i).length := List.length_filter_le ..
      _ ≤ i := List.length_take_le ..
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut, i, st.1, st.2, 0, 0, 0],
     i ≤ sVerts.length,
     ((K1 + K2 + K3 + 45) * (sVerts.length - i + uVerts.length) : ℕ) + 20,
     [localNum aLocal aTouched n touched,
      flagArray aX n (sPref i).toFinset,
      Assn.list sArr sVerts,
      Assn.list uArr uVerts,
      Assn.vec xOut cap (sPref i)]⟩)
    with ⟨tv, tb⟩
  · have hv_le : sVerts[i] ≤ touched.length := hSle sVerts[i] (List.getElem_mem hhi)
    sep_step
    sep_step
    · -- `0 < sVerts[i]`
      have hv_pos : 1 ≤ sVerts[i] := by omega
      have hb_lt : touched.getD (sVerts[i] - 1) 0 < n := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact hTlt _ (List.getElem_mem (by omega))
      have hlen_lt : (sPref i).length < cap := by have := hsPref_len i; omega
      have hnext : sPref (i + 1) = sPref i ++ [touched.getD (sVerts[i] - 1) 0] := by
        dsimp only [sPref]
        rw [List.take_add_one, List.getElem?_eq_getElem hhi]
        simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
          decide_eq_true_eq.mpr hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
      have hfin : (sPref (i + 1)).toFinset =
          insert (touched.getD (sVerts[i] - 1) 0) (sPref i).toFinset := by
        rw [hnext]; ext x; simp [Or.comm]
      sep_step
      sep_step from (aLocal, n, touched)
      subst hb
      sep_step
      sep_step from (n, (sPref i).toFinset)
      sep_step from (cap, sPref i)
      rw [← hnext, ← hfin]
      sep_step
    · -- `sVerts[i] = 0`
      have hnext : sPref (i + 1) = sPref i := by
        dsimp only [sPref]
        rw [List.take_add_one, List.getElem?_eq_getElem hhi]
        have hnot : ¬ (0 < sVerts[i]) := Nat.not_lt.mpr hcond
        simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
          decide_eq_false_iff_not.mpr hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [← hnext]
      sep_run
  · have hsAll : sPref sVerts.length =
        (sVerts.filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0) := by
      dsimp only [sPref]; rw [List.take_length]
    sep_for (fun j (tu : ℕ) =>
      ⟨[aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut, sVerts.length, tv, tb, 0,
        j, tu],
       j ≤ uVerts.length,
       ((K2 + K3 + 35) * (uVerts.length - j) : ℕ) + 10,
       [localNum aLocal aTouched n touched,
        flagArray aX n (sPref sVerts.length ++ uVerts.take j).toFinset,
        Assn.list sArr sVerts,
        Assn.list uArr uVerts,
        Assn.vec xOut cap (sPref sVerts.length ++ uVerts.take j)]⟩)
      with tu
    · have hu_lt : uVerts[j] < n := hUlt uVerts[j] (List.getElem_mem hhi)
      have hlen_lt : (sPref sVerts.length ++ uVerts.take j).length < cap := by
        have := hsPref_len sVerts.length
        simp only [List.length_append, List.length_take]
        omega
      have hnext : sPref sVerts.length ++ uVerts.take (j + 1) =
          (sPref sVerts.length ++ uVerts.take j) ++ [uVerts[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hhi]
        simp [List.append_assoc]
      have hfin : (sPref sVerts.length ++ uVerts.take (j + 1)).toFinset =
          insert uVerts[j] (sPref sVerts.length ++ uVerts.take j).toFinset := by
        rw [hnext]; ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
        tauto
      sep_step
      sep_step from (n, (sPref sVerts.length ++ uVerts.take j).toFinset)
      sep_step from (cap, sPref sVerts.length ++ uVerts.take j)
      rw [← hnext, ← hfin]
      sep_step
    · rw [List.take_length, hsAll]
      have hfin_eq : ((sVerts.filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0) ++
            uVerts).toFinset =
          (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ uVerts.toFinset :=
        tightSetBlocks_toFinset touched sVerts uVerts
      have hnd_imp : touched.Nodup → sVerts.Nodup → uVerts.Nodup →
          (∀ b ∈ touched, b ∉ uVerts) → (tightSetBlocks touched sVerts uVerts).Nodup :=
        fun ht hs hu hd => tightSetBlocks_nodup ht hs hu hSle hd
      sep_apply (congrArg (flagArray aX n) hfin_eq)
      sep_step

/-! ### Module bundling all Reverse-Step procedures -/

/-- Explicit cost constant for `applyProposedAll` as a function of `edgeSetCol`'s cost bound. -/
def applyProposedAllCostConst (Kset : ℕ) : ℕ :=
  Kset + 45

/-- Explicit cost constant for `applyProposedOutside` as a function of its callees' constant-time
cost bounds. -/
def applyProposedOutsideCostConst (Ku Kv Kblk Kfl Kset : ℕ) : ℕ :=
  Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 145

/-- Explicit cost constant for `mapTightSetToX` as a function of its callees' constant-time cost
bounds. -/
def mapTightSetToXCostConst (Kmap Kfset Kps : ℕ) : ℕ :=
  Kmap + Kfset + Kps + 60

/-- The `WordRAM.Module` holding the reverse Step 2 and Steps 3–6 helper procedures. -/
def reverseHMod : Module String :=
  ⟨[("copyProposedColors", fun _ => copyProposedColors),
    ("applyProposedAll", fun idx => applyProposedAll (idx "edgeSetCol")),
    ("applyOutsideStep", fun idx =>
      applyOutsideStep (idx "edgeU") (idx "edgeV") (idx "blockOf") (idx "flagsTest")
        (idx "edgeSetCol")),
    ("applyProposedOutside", fun idx => applyProposedOutside (idx "applyOutsideStep")),
    ("mapTightSetToX", fun idx =>
      mapTightSetToX (idx "localMapBack") (idx "flagsSetOne") (idx "stackPush"))]⟩

theorem reverseHMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {Ku Kv Kblk Kfl Kset Kmap Kfset Kps : ℕ}
    (hp : reverseHMod.Placed p idx)
    (hU : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => Ku))
    (hV : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => Kv))
    (hBlk : Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => Kblk))
    (hFl : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => Kfl))
    (hSet : Meets w p (idx "edgeSetCol") (edgeSetColSpec.withCost fun _ _ => Kset))
    (hMap : Meets w p (idx "localMapBack") (localMapBackSpec.withCost fun _ _ => Kmap))
    (hFSet : Meets w p (idx "flagsSetOne") ((flagsSetOneSpec w).withCost fun _ _ => Kfset))
    (hPs : Meets w p (idx "stackPush") (WordRAM.Std.stackPushSpec.withCost fun _ _ => Kps)) :
    Meets w p (idx "copyProposedColors")
      ((copyProposedColorsSpec w).withCost fun pCol _ => 25 * (pCol.length + 1)) ∧
    Meets w p (idx "applyProposedAll")
      ((applyProposedAllSpec w).withCost fun x _ =>
        applyProposedAllCostConst Kset * (x.2.2.1.length + 1)) ∧
    Meets w p (idx "applyProposedOutside")
      ((applyProposedOutsideSpec w).withCost fun x _ =>
        applyProposedOutsideCostConst Ku Kv Kblk Kfl Kset * (x.2.2.1.length + 1)) ∧
    Meets w p (idx "mapTightSetToX")
      ((mapTightSetToXSpec w).withCost fun x _ =>
        mapTightSetToXCostConst Kmap Kfset Kps * (x.2.2.1.length + x.2.2.2.1.length + 1)) := by
  have hCp : Meets w p (idx "copyProposedColors")
      ((copyProposedColorsSpec w).withCost fun pCol _ => 25 * (pCol.length + 1)) :=
    (copyProposedColors_meets
      (hp.get (n := "copyProposedColors") (b := fun _ => copyProposedColors)
        (by simp [reverseHMod]))).withCost_mono fun _ _ => by omega
  have hU1 := hU.withCost_mono (T' := fun _ _ => Ku * 1) fun _ _ => by simp
  have hV1 := hV.withCost_mono (T' := fun _ _ => Kv * 1) fun _ _ => by simp
  have hBlk1 := hBlk.withCost_mono (T' := fun _ _ => Kblk * 1) fun _ _ => by simp
  have hFl1 := hFl.withCost_mono (T' := fun _ _ => Kfl * 1) fun _ _ => by simp
  have hSet1 := hSet.withCost_mono (T' := fun _ _ => Kset * 1) fun _ _ => by simp
  have hMap1 := hMap.withCost_mono (T' := fun _ _ => Kmap * 1) fun _ _ => by simp
  have hFSet1 := hFSet.withCost_mono (T' := fun _ _ => Kfset * 1) fun _ _ => by simp
  have hPs1 := hPs.withCost_mono (T' := fun _ _ => Kps * 1) fun _ _ => by simp
  have hAll : Meets w p (idx "applyProposedAll")
      ((applyProposedAllSpec w).withCost fun x _ =>
        applyProposedAllCostConst Kset * (x.2.2.1.length + 1)) :=
    (applyProposedAll_meets
      (hp.get (n := "applyProposedAll") (b := fun idx => applyProposedAll (idx "edgeSetCol"))
        (by simp [reverseHMod]))
      hSet1).withCost_mono fun x _ => by
        unfold applyProposedAllCostConst
        have h1 : (Kset + 45) * (x.2.2.1.length + 1) =
            (Kset + 45) * x.2.2.1.length + (Kset + 45) := by ring
        omega
  have hOS := applyOutsideStep_meets
    (hp.get (n := "applyOutsideStep")
      (b := fun idx => applyOutsideStep (idx "edgeU") (idx "edgeV") (idx "blockOf")
        (idx "flagsTest") (idx "edgeSetCol"))
      (by simp [reverseHMod]))
    hU1 hV1 hBlk1 hFl1 hSet1
  have hOut : Meets w p (idx "applyProposedOutside")
      ((applyProposedOutsideSpec w).withCost fun x _ =>
        applyProposedOutsideCostConst Ku Kv Kblk Kfl Kset * (x.2.2.1.length + 1)) :=
    (applyProposedOutside_meets (K := Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 100)
      (hp.get (n := "applyProposedOutside")
        (b := fun idx => applyProposedOutside (idx "applyOutsideStep"))
        (by simp [reverseHMod]))
      (hOS.withCost_mono fun _ _ => by simp)).withCost_mono fun x _ => by
        unfold applyProposedOutsideCostConst
        have h1 : (Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 100 + 45) * x.2.2.1.length + 25 =
            (Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 145) * x.2.2.1.length + 25 := by ring
        have h2 : (Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 145) * (x.2.2.1.length + 1) =
            (Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 145) * x.2.2.1.length +
            (Ku + Kv + 2 * Kblk + 2 * Kfl + Kset + 145) := by ring
        omega
  have hMapX : Meets w p (idx "mapTightSetToX")
      ((mapTightSetToXSpec w).withCost fun x _ =>
        mapTightSetToXCostConst Kmap Kfset Kps * (x.2.2.1.length + x.2.2.2.1.length + 1)) :=
    (mapTightSetToX_meets
      (hp.get (n := "mapTightSetToX")
        (b := fun idx => mapTightSetToX (idx "localMapBack") (idx "flagsSetOne") (idx "stackPush"))
        (by simp [reverseHMod]))
      hMap1 hFSet1 hPs1).withCost_mono fun x _ => by
        unfold mapTightSetToXCostConst
        have h1 : (Kmap + Kfset + Kps + 60) * (x.2.2.1.length + x.2.2.2.1.length + 1) =
            (Kmap + Kfset + Kps + 60) * (x.2.2.1.length + x.2.2.2.1.length) +
            (Kmap + Kfset + Kps + 60) := by ring
        omega
  exact ⟨hCp, hAll, hOut, hMapX⟩

theorem reverseHMod_noRand : reverseHMod.NoRand := by wram_no_rand

end Arboricity.Add
