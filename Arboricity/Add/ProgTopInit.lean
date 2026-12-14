module

public import Arboricity.Add.ProgRecBridge
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Top-level initialization and color-copy procedures for Theorem 4 (`ProgTopInit`)

This file implements and verifies the non-recursive setup and cleanup procedures called by
Theorem 4's top-level driver (`Arboricity/Add/ProgTop.lean`, Section 4.4 of
Section 4), all with explicit word-size-independent cost bounds:

* `initEdgeLists`: scans edges `0 .. m - 1` of `G` and populates `hNew` with all edges meeting `D`
  and `hOld` with all edges avoiding `D` (matching `topCallInput G D U`). Cost `O(m + 1)`.
* `copyColorsOut`: copies the final coloring from `edgeStore ep G col` back into `cAddr` in place.
  Cost `O(m + 1)`.
* `addInitStruct`: initializes `blocksAssn`, `edgeStore`, the three `flagArray`s (`aU`, `aX`,
  `aU2`), and `localNum`, producing `recGlobals env (initState col)`. Cost `O(n log n + m + 1)`.
* `addInitLists`: creates the three empty edge-list headers (`hOld`, `hNew`, `hRet`), sets `aU` to
  `D`, runs `initEdgeLists`, and clears `aU` back to `∅`. Cost `O(m + |D| + 1)`.
* `topInitMod`: `WordRAM.Module String` bundling these four procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-! ### Prefix helpers for `initEdgeLists` -/

/-- Edges `e < i` of `G` not meeting `D`. -/
def topOldPrefix (G : Multigraph) (D : Finset ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun e => decide (¬ G.IsMeeting D e)

/-- Edges `e < i` of `G` meeting `D`. -/
def topNewPrefix (G : Multigraph) (D : Finset ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun e => decide (G.IsMeeting D e)

theorem topOldPrefix_zero (G : Multigraph) (D : Finset ℕ) : topOldPrefix G D 0 = [] := rfl
theorem topNewPrefix_zero (G : Multigraph) (D : Finset ℕ) : topNewPrefix G D 0 = [] := rfl

theorem topOldPrefix_succ (G : Multigraph) (D : Finset ℕ) (e : ℕ) :
    topOldPrefix G D (e + 1) =
      if G.IsMeeting D e then topOldPrefix G D e else topOldPrefix G D e ++ [e] := by
  unfold topOldPrefix
  rw [List.range_succ, List.filter_append]
  by_cases h : G.IsMeeting D e <;> simp [h]

theorem topNewPrefix_succ (G : Multigraph) (D : Finset ℕ) (e : ℕ) :
    topNewPrefix G D (e + 1) =
      if G.IsMeeting D e then topNewPrefix G D e ++ [e] else topNewPrefix G D e := by
  unfold topNewPrefix
  rw [List.range_succ, List.filter_append]
  by_cases h : G.IsMeeting D e <;> simp [h]

theorem topOldPrefix_toFinset (G : Multigraph) (D : Finset ℕ) (U : List ℕ) :
    (topOldPrefix G D G.m).toFinset = (topCallInput G D U).oldEdges := by
  ext e; simp [topOldPrefix, topCallInput]

theorem topNewPrefix_toFinset (G : Multigraph) (D : Finset ℕ) (U : List ℕ) :
    (topNewPrefix G D G.m).toFinset = (topCallInput G D U).newEdges := by
  ext e; simp [topNewPrefix, topCallInput]

private theorem isMeeting_iff_getD {G : Multigraph} {D : Finset ℕ} {e : ℕ} (he : e < G.m) :
    G.IsMeeting D e ↔ (G.edges.getD e (0, 0)).1 ∈ D ∨ (G.edges.getD e (0, 0)).2 ∈ D := by
  have hm : e < G.edges.length := he
  have hget : G.edges[e]? = some (G.edges.getD e (0, 0)) := by
    rw [List.getElem?_eq_getElem hm, List.getD_eq_getElem _ _ hm]
  rw [Multigraph.isMeeting_iff]
  constructor
  · rintro ⟨ep, hep, hor⟩; rw [hget] at hep; cases hep; exact hor
  · intro hor; exact ⟨_, hget, hor⟩

/-! ### Part 1: `initEdgeLists` -/

wram_def initEdgeLists (pEdgeU pEdgeV pFlagsTest pAppend : ℕ)
    (ep, m, aU, aNext, hOld, hNew) {
  for e in 0 .. m {
    u := pEdgeU(ep, e)
    v := pEdgeV(ep, m, e)
    fu := pFlagsTest(aU, u)
    fv := pFlagsTest(aU, v)
    if 0 < fu + fv {
      z := pAppend(aNext, m, hNew, e)
    } else {
      z := pAppend(aNext, m, hOld, e)
    }
    z := 0
  }
  return 0
}

/-- Specification of `initEdgeLists`: partitions `0 .. G.m - 1` into `topOldPrefix G D G.m` at
`hOld` and `topNewPrefix G D G.m` at `hNew`, consuming `Assn.free aNext G.m`. -/
def initEdgeListsSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ) × Finset ℕ) where
  pre := fun (G, col, D) args =>
    ⨆ (ep : ℕ) (aU : ℕ) (aNext : ℕ) (hOld : ℕ) (hNew : ℕ),
      ⌜args = [ep, G.m, aU, aNext, hOld, hNew] ∧ G.IsValid ∧ 2 < 2 ^ w ∧ G.m < 2 ^ w⌝ *
      edgeStore ep G col *
      flagArray aU G.n D *
      Assn.free aNext G.m *
      edgeList aNext G.m hOld [] *
      edgeList aNext G.m hNew []
  post := fun (G, col, D) args r =>
    ⨆ (ep : ℕ) (aU : ℕ) (aNext : ℕ) (hOld : ℕ) (hNew : ℕ),
      ⌜args = [ep, G.m, aU, aNext, hOld, hNew] ∧ r = 0⌝ *
      edgeStore ep G col *
      flagArray aU G.n D *
      edgeList aNext G.m hOld (topOldPrefix G D G.m) *
      edgeList aNext G.m hNew (topNewPrefix G D G.m)

/-- Uniform per-edge cost constant for `initEdgeLists`. -/
def initEdgeListsUnitCost (KU KV KFl KApp : ℕ) : ℕ :=
  KU + KV + 2 * KFl + KApp + 90

theorem initEdgeLists_meets {w : ℕ} {p : Program}
    {f pEdgeU pEdgeV pFlagsTest pAppend KU KV KFl KApp : ℕ}
    (hp : p.procs[f]? = some (initEdgeLists pEdgeU pEdgeV pFlagsTest pAppend))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => KU))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => KV))
    (hFl : Meets w p pFlagsTest (flagsTestSpec.withCost fun _ _ => KFl))
    (hApp : Meets w p pAppend (edgeListAppendSpec.withCost fun _ _ => KApp)) :
    Meets w p f ((initEdgeListsSpec w).withCost fun x _ =>
      initEdgeListsUnitCost KU KV KFl KApp * (x.1.m + 1)) := by
  have hraw : Meets w p f ((initEdgeListsSpec w).withCost fun x _ =>
      (KU + KV + 2 * KFl + KApp + 70) * x.1.m + 30) := by
    sep_enter ⟨G, col, D⟩ with hGvalid h2 hm
    sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[ep, G.m, aU, aNext, hOld, hNew, e, st.1, st.2.1, st.2.2.1, st.2.2.2, 0],
       e ≤ G.m,
       ((KU + KV + 2 * KFl + KApp + 60) * (G.m - e) : ℕ) + 10,
       [edgeStore ep G col,
        flagArray aU G.n D,
        Assn.free (aNext + e) (G.m - e),
        edgeList aNext G.m hOld (topOldPrefix G D e),
        edgeList aNext G.m hNew (topNewPrefix G D e)]⟩)
      with ⟨tu, tv, tfu, tfv⟩
    · have hmem : G.edges.getD e (0, 0) ∈ G.edges := by
        rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
      have hu_lt : (G.edges.getD e (0, 0)).1 < G.n := (hGvalid _ hmem).1
      have hv_lt : (G.edges.getD e (0, 0)).2 < G.n := (hGvalid _ hmem).2.1
      have hfree_step : Assn.free (aNext + e) (G.m - e) =
          (aNext + e ↦ 0) * Assn.free (aNext + (e + 1)) (G.m - (e + 1)) := by
        have hsub : G.m - e = (G.m - (e + 1)) + 1 := by omega
        rw [hsub, Assn.free_succ, show aNext + e + 1 = aNext + (e + 1) by omega]
      sep_apply hfree_step
      sep_step from (G, col)
      sep_step from (G, col)
      sep_step from (G.n, D)
      sep_step from (G.n, D)
      have hsum_lt : (if (G.edges.getD e (0, 0)).1 ∈ D then 1 else 0) +
          (if (G.edges.getD e (0, 0)).2 ∈ D then 1 else 0) < 2 ^ w := by
        split_ifs <;> omega
      sep_step
      · have hmeet_ep : (G.edges.getD e (0, 0)).1 ∈ D ∨ (G.edges.getD e (0, 0)).2 ∈ D := by
          rw [hfu, hfv, hu, hv] at hcond
          split_ifs at hcond with h1d h2d <;> simp_all
        have hmeet : G.IsMeeting D e := (isMeeting_iff_getD hhi).mpr hmeet_ep
        have hold_next : topOldPrefix G D (e + 1) = topOldPrefix G D e := by
          rw [topOldPrefix_succ]; simp only [hmeet, ↓reduceIte]
        have hnew_next : topNewPrefix G D (e + 1) = topNewPrefix G D e ++ [e] := by
          rw [topNewPrefix_succ]; simp only [hmeet, ↓reduceIte]
        sep_step from (G.m, topNewPrefix G D e, 0)
        rw [← hold_next, ← hnew_next]
        sep_run
      · have hnmeet_ep : ¬ ((G.edges.getD e (0, 0)).1 ∈ D ∨ (G.edges.getD e (0, 0)).2 ∈ D) := by
          rw [hfu, hfv, hu, hv] at hcond
          rintro (h1d | h2d)
          · simp only [h1d, ↓reduceIte] at hcond; omega
          · simp only [h2d, ↓reduceIte] at hcond; omega
        have hnmeet : ¬ G.IsMeeting D e := fun h => hnmeet_ep ((isMeeting_iff_getD hhi).mp h)
        have hold_next : topOldPrefix G D (e + 1) = topOldPrefix G D e ++ [e] := by
          rw [topOldPrefix_succ]; simp only [hnmeet, ↓reduceIte]
        have hnew_next : topNewPrefix G D (e + 1) = topNewPrefix G D e := by
          rw [topNewPrefix_succ]; simp only [hnmeet, ↓reduceIte]
        sep_step from (G.m, topOldPrefix G D e, 0)
        rw [← hold_next, ← hnew_next]
        sep_run
    · simp only [Nat.sub_self, Assn.free_zero]
      sep_run
  exact hraw.withCost_mono fun x _ => by unfold initEdgeListsUnitCost; nlinarith

/-! ### Part 2: `copyColorsOut` -/

wram_def copyColorsOut (ep, m, cAddr) {
  base := ep + 2 * m
  for i in 0 .. m {
    mem[cAddr + i] := mem[base + i]
  }
  return 0
}

/-- Copy the coloring from `edgeStore ep G col` back into `cAddr` in `O(m + 1)`. -/
def copyColorsOutSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ) × List ℕ) where
  pre := fun (G, col, oldCol) args =>
    ⨆ (ep : ℕ) (cAddr : ℕ),
      ⌜args = [ep, G.m, cAddr] ∧ oldCol.length = G.m ∧
        2 * G.m < 2 ^ w ∧ ep + 2 * G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      edgeStore ep G col * Assn.list cAddr oldCol
  post := fun (G, col, _) args r =>
    ⨆ (ep : ℕ) (cAddr : ℕ),
      ⌜args = [ep, G.m, cAddr] ∧ r = 0⌝ *
      edgeStore ep G col * Assn.list cAddr ((List.range G.m).map col)

theorem copyColorsOut_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyColorsOut) :
    Meets w p f ((copyColorsOutSpec w).withCost fun x _ => 25 * x.1.m + 30) := by
  sep_enter ⟨G, col, oldCol⟩ with hlen h2m hbase h1
  sep_apply edgeStore_eq ep G col
  let dst := (List.range G.m).map col
  have hdst_len : dst.length = G.m := by simp [dst]
  sep_step
  sep_for fun i =>
    ⟨[ep, G.m, cAddr, ep + 2 * G.m, i],
     i ≤ G.m, 15 * (G.m - i) + 10,
     [Assn.list ep (G.edges.map Prod.fst),
      Assn.list (ep + G.m) (G.edges.map Prod.snd),
      Assn.list (ep + 2 * G.m) dst,
      Assn.list cAddr (dst.take i ++ oldCol.drop i)]⟩
  · sep_run
    exact WordRAM.Std.set_take_append_drop (by omega) (by omega) rfl
  · have hdone : dst.take G.m ++ oldCol.drop G.m = dst := by
      rw [← hdst_len, List.take_length, hdst_len, ← hlen, List.drop_length, List.append_nil]
    rw [hdone]
    sep_apply (edgeStore_eq ep G col).symm
    sep_run

/-! ### Part 3: `addInitStruct` (blocks, edge store, 3 flag arrays, local numbering) -/

wram_def addInitStruct (pBlkInit pEdgeInit pFlagsInit pLocalInit : ℕ)
    (e, cAddr, n, m, aBlk, ep, aU, aX, aU2, aLocal, aTouched) {
  z := pBlkInit(aBlk, n)
  z := pEdgeInit(e, cAddr, m, ep)
  z := pFlagsInit(aU, n)
  z := pFlagsInit(aX, n)
  z := pFlagsInit(aU2, n)
  z := pLocalInit(aLocal, aTouched, n)
  return 0
}

/-- Specification of `addInitStruct`: initializes all six global mutable structures of Section 4.4
into `recGlobals env (initState col)`. -/
def addInitStructSpec (w : ℕ) : Spec (RecEnv × (ℕ → ℕ)) where
  pre := fun (env, col) args =>
    ⨆ (e : ℕ) (cAddr : ℕ),
      ⌜args = [e, cAddr, env.G.n, env.G.m, env.aBlk, env.ep, env.aU, env.aX, env.aU2,
          env.aLocal, env.aTouched] ∧
        1 < 2 ^ w ∧ env.G.n < 2 ^ w ∧
        env.aBlk + 5 * env.G.n < 2 ^ w ∧ env.ep + 3 * env.G.m < 2 ^ w⌝ *
      Assn.list e (edgeCells env.G.edges) *
      Assn.list cAddr ((List.range env.G.m).map col) *
      Assn.block env.aBlk (5 * env.G.n) *
      Assn.block env.ep (3 * env.G.m) *
      Assn.block env.aU env.G.n *
      Assn.block env.aX env.G.n *
      Assn.block env.aU2 env.G.n *
      Assn.block env.aLocal env.G.n *
      Assn.block env.aTouched (env.G.n + 1)
  post := fun (env, col) args r =>
    ⨆ (e : ℕ) (cAddr : ℕ),
      ⌜args = [e, cAddr, env.G.n, env.G.m, env.aBlk, env.ep, env.aU, env.aX, env.aU2,
          env.aLocal, env.aTouched] ∧ r = 0⌝ *
      Assn.list e (edgeCells env.G.edges) *
      Assn.list cAddr ((List.range env.G.m).map col) *
      recGlobals env (initState col)

/-- Explicit word-size-independent cost of `addInitStruct`. -/
def addInitStructCost (n m : ℕ) : ℕ :=
  80 * (n * Nat.log 2 n) + 200 * n + 60 * m + 320

theorem addInitStruct_meets {w : ℕ} {p : Program}
    {f pBlkInit pEdgeInit pFlagsInit pLocalInit : ℕ}
    (hp : p.procs[f]? = some (addInitStruct pBlkInit pEdgeInit pFlagsInit pLocalInit))
    (hBlk : Meets w p pBlkInit ((blocksInitSpec w).withCost fun n _ =>
      80 * (n * (Nat.log 2 n + 1) + 1)))
    (hEdge : Meets w p pEdgeInit ((edgeStoreInitSpec w).withCost fun x _ => 55 * (x.1.m + 1)))
    (hFl : Meets w p pFlagsInit ((flagsInitSpec w).withCost fun n _ => 25 * (n + 1)))
    (hLoc : Meets w p pLocalInit ((localInitSpec w).withCost fun n _ => 30 * (n + 1))) :
    Meets w p f ((addInitStructSpec w).withCost fun x _ => addInitStructCost x.1.G.n x.1.G.m) := by
  sep_enter ⟨env, col⟩ with h1 hn haBlk hep3
  sep_step from env.G.n
  sep_step from (env.G, col)
  sep_step from env.G.n
  sep_step from env.G.n
  sep_step from env.G.n
  sep_step from env.G.n
  have hblk_init : blocksAssn env.aBlk env.G.n id = blocksAssn env.aBlk env.G.n (initState col).blk := rfl
  have hcol_init : edgeStore env.ep env.G col = edgeStore env.ep env.G (initState col).col := rfl
  rw [hblk_init, hcol_init]
  sep_apply (recGlobals_eq env (initState col)).symm
  have hcost : addInitStructCost env.G.n env.G.m =
      80 * (env.G.n * Nat.log 2 env.G.n) + 200 * env.G.n + 60 * env.G.m + 320 := rfl
  have hmul : 80 * (env.G.n * (Nat.log 2 env.G.n + 1) + 1) =
      80 * (env.G.n * Nat.log 2 env.G.n) + 80 * env.G.n + 80 := by
    simp [Nat.mul_add, Nat.add_assoc]
  sep_run

/-! ### Part 4: `addInitLists` (create 3 headers, mark `D`, partition edges, clear `D`) -/

wram_def addInitLists (pListNew pFlagsSet pInitEdges pFlagsClear : ℕ)
    (ep, n, m, aU, aNext, dList, dLen, hOld, hNew, hRet) {
  z := pListNew(hOld, m)
  z := pListNew(hNew, m)
  z := pListNew(hRet, m)
  z := pFlagsSet(aU, dList, dLen)
  z := pInitEdges(ep, m, aU, aNext, hOld, hNew)
  z := pFlagsClear(aU, dList, dLen)
  return 0
}

/-- Specification of `addInitLists`: creates the three initial edge lists for `topCallInput G D.toFinset D`. -/
def addInitListsSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ) × List ℕ) where
  pre := fun (G, col, D) args =>
    ⨆ (ep : ℕ) (aU : ℕ) (aNext : ℕ) (dList : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ),
      ⌜args = [ep, G.n, G.m, aU, aNext, dList, D.length, hOld, hNew, hRet] ∧
        G.IsValid ∧ (∀ v ∈ D, v < G.n) ∧ 2 < 2 ^ w ∧ G.m < 2 ^ w⌝ *
      edgeStore ep G col *
      flagArray aU G.n ∅ *
      Assn.list dList D *
      Assn.free aNext G.m *
      Assn.block hOld 2 *
      Assn.block hNew 2 *
      Assn.block hRet 2
  post := fun (G, col, D) args r =>
    ⨆ (ep : ℕ) (aU : ℕ) (aNext : ℕ) (dList : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ),
      ⌜args = [ep, G.n, G.m, aU, aNext, dList, D.length, hOld, hNew, hRet] ∧ r = 0⌝ *
      edgeStore ep G col *
      flagArray aU G.n ∅ *
      Assn.list dList D *
      edgeList aNext G.m hOld (topOldPrefix G D.toFinset G.m) *
      edgeList aNext G.m hNew (topNewPrefix G D.toFinset G.m) *
      edgeList aNext G.m hRet []

/-- Explicit word-size-independent cost of `addInitLists`. -/
def addInitListsCost (KInitE m d : ℕ) : ℕ :=
  KInitE * (m + 1) + 80 * d + 260

theorem addInitLists_meets {w : ℕ} {p : Program}
    {f pListNew pFlagsSet pInitEdges pFlagsClear KInitE : ℕ}
    (hp : p.procs[f]? = some (addInitLists pListNew pFlagsSet pInitEdges pFlagsClear))
    (hNew : Meets w p pListNew ((edgeListNewSpec w).withCost fun _ _ => 25))
    (hSet : Meets w p pFlagsSet ((flagsSetSpec w).withCost fun x _ => 35 * (x.2.2.length + 1)))
    (hIE : Meets w p pInitEdges ((initEdgeListsSpec w).withCost fun x _ => KInitE * (x.1.m + 1)))
    (hClr : Meets w p pFlagsClear ((flagsClearSpec w).withCost fun x _ => 35 * (x.2.2.length + 1))) :
    Meets w p f ((addInitListsSpec w).withCost fun x _ =>
      addInitListsCost KInitE x.1.m x.2.2.length) := by
  sep_enter ⟨G, col, D⟩ with hGvalid hDlt h2 hm
  have h1 : 1 < 2 ^ w := by omega
  sep_step from (aNext, G.m)
  sep_step from (aNext, G.m)
  sep_step from (aNext, G.m)
  sep_step from (G.n, (∅ : Finset ℕ), D)
  simp only [Finset.empty_union]
  sep_step from (G, col, D.toFinset)
  sep_step from (G.n, D.toFinset, D)
  simp only [sdiff_self]
  have hcost : addInitListsCost KInitE G.m D.length =
      KInitE * (G.m + 1) + 80 * D.length + 260 := rfl
  sep_run

/-! ### Module bundling top-level initialization and color copy -/

def topInitMod : Module String :=
  ⟨[("add_initEdgeLists", fun idx =>
      initEdgeLists (idx "edgeU") (idx "edgeV") (idx "flagsTest") (idx "edgeListAppend")),
    ("add_copyColorsOut", fun _ => copyColorsOut),
    ("add_initStruct", fun idx =>
      addInitStruct (idx "blocksInit") (idx "edgeStoreInit") (idx "flagsInit") (idx "localInit")),
    ("add_initLists", fun idx =>
      addInitLists (idx "edgeListNew") (idx "flagsSet") (idx "add_initEdgeLists")
        (idx "flagsClear"))]⟩

theorem topInitMod_noRand : topInitMod.NoRand := by wram_no_rand

/-- Uniform per-edge cost constant for `add_initEdgeLists` using the explicit constants of the
procedures of Section 4.4. -/
def initEdgeListsConcreteUnit : ℕ :=
  initEdgeListsUnitCost 10 15 10 50

theorem topInitMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : topInitMod.Placed p idx)
    (hBlkInit : Meets w p (idx "blocksInit") ((blocksInitSpec w).withCost fun n _ =>
      80 * (n * (Nat.log 2 n + 1) + 1)))
    (hEdgeInit : Meets w p (idx "edgeStoreInit") ((edgeStoreInitSpec w).withCost fun x _ =>
      55 * (x.1.m + 1)))
    (hFlagsInit : Meets w p (idx "flagsInit") ((flagsInitSpec w).withCost fun n _ => 25 * (n + 1)))
    (hLocalInit : Meets w p (idx "localInit") ((localInitSpec w).withCost fun n _ => 30 * (n + 1)))
    (hListNew : Meets w p (idx "edgeListNew") ((edgeListNewSpec w).withCost fun _ _ => 25))
    (hFlagsSet : Meets w p (idx "flagsSet") ((flagsSetSpec w).withCost fun x _ =>
      35 * (x.2.2.length + 1)))
    (hFlagsClr : Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ =>
      35 * (x.2.2.length + 1)))
    (hU : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => 10))
    (hV : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => 15))
    (hFl : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => 10))
    (hApp : Meets w p (idx "edgeListAppend") (edgeListAppendSpec.withCost fun _ _ => 50)) :
    Meets w p (idx "add_initStruct") ((addInitStructSpec w).withCost fun x _ =>
      addInitStructCost x.1.G.n x.1.G.m) ∧
    Meets w p (idx "add_initLists") ((addInitListsSpec w).withCost fun x _ =>
      addInitListsCost initEdgeListsConcreteUnit x.1.m x.2.2.length) ∧
    Meets w p (idx "add_copyColorsOut") ((copyColorsOutSpec w).withCost fun x _ =>
      25 * x.1.m + 30) := by
  have hIE := initEdgeLists_meets
    (hp.get (n := "add_initEdgeLists")
      (b := fun idx => initEdgeLists (idx "edgeU") (idx "edgeV") (idx "flagsTest")
        (idx "edgeListAppend")) (by simp [topInitMod])) hU hV hFl hApp
  exact
    ⟨addInitStruct_meets
      (hp.get (n := "add_initStruct")
        (b := fun idx => addInitStruct (idx "blocksInit") (idx "edgeStoreInit")
          (idx "flagsInit") (idx "localInit")) (by simp [topInitMod]))
      hBlkInit hEdgeInit hFlagsInit hLocalInit,
     addInitLists_meets
      (hp.get (n := "add_initLists")
        (b := fun idx => addInitLists (idx "edgeListNew") (idx "flagsSet")
          (idx "add_initEdgeLists") (idx "flagsClear")) (by simp [topInitMod]))
      hListNew hFlagsSet hIE hFlagsClr,
     copyColorsOut_meets
      (hp.get (n := "add_copyColorsOut") (b := fun _ => copyColorsOut) (by simp [topInitMod]))⟩

end Arboricity.Add
