module

public import Arboricity.Add.ProgStep3
public import Arboricity.Add.ProgStep5Filter
public import Arboricity.Add.ProgBlocksMerge
public import Arboricity.Add.CallSize

/-!
# Step 5 of Theorem 4: merging `X` into a largest block and returning outside edges

This file implements Step 5 ("Merge") of the recursive procedure in Section 4.1:

> **Merge.** Otherwise, if `|U| = 1` or `|X| > t|U|`, accept the proposed colors from Step 2 and
> permanently merge `X` into one block `b`. Put into `I(b)` the sets `I(b')` for all `b' ∈ X` and
> all colored edges from Step 2 inside `X`. Leave the missing edges uncolored inside `b`. Return
> the colored edges from Step 2 with an endpoint outside `X`.

* `step5` (`step5Spec`): accepts all proposed colors (`applyProposedAll`), collects the edges of
  `oldE` and `newE` with an endpoint outside `X` into `hRet` (`filterOutsideList`, dropping edges
  inside `X` while keeping their accepted colors in `edgeStore`), merges `X` into a largest block
  `rep ∈ X` via `blocksMerge` (paying block-name updates through `blocksAssn`'s potential), clears
  `flagArray aX`, and returns `rep`.
  Result: `edgeStore ep G (step5State out rep).col`, `blocksAssn aBlk G.n (step5State out rep).blk`,
  `IsLargestBlock G st out.X rep`, and `retE.toFinset = step5Ret out`.
  Total amortized cost: `O(|U| + |oldEdges| + |newEdges| + 1)` with uniform `w`-independent
  constant `step5Const`.
* `step5Mod`: `WordRAM.Module String` bundling `testShouldMerge`, `filterOutsideStep`,
  `filterOutsideList`, and `step5`, with `step5Mod_meets` and `step5Mod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-- Input data for the Step 5 procedure (`step5`). -/
structure Step5Input where
  G : Multigraph
  k : ℕ
  st : State
  inp : CallInput
  out : Step2Outcome G k st inp
  edgeMap : List ℕ
  c' : ℕ → ℕ
  oldE : List ℕ
  newE : List ℕ
  xList : List ℕ

wram_def step5 (pApplyAll pFilterList pBlocksMerge pFlagsClear : ℕ)
    (ep, n, m, aBlk, aX, aNext, hEdgeMap, propCol, hM, hOld, hNew, hRet, xArr, xLen) {
  t := pApplyAll(ep, m, hEdgeMap, propCol, hM)
  t := pFilterList(ep, m, aBlk, aX, aNext, hOld, hRet)
  t := pFilterList(ep, m, aBlk, aX, aNext, hNew, hRet)
  rep := pBlocksMerge(aBlk, n, xArr, xLen)
  t := pFlagsClear(aX, xArr, xLen)
  return rep
}

/-- **Step 5 (Merge)** (Section 4.1): accept proposed colors,
collect outside edges (`step5Ret out`) into `hRet`, merge `X` into a largest block `rep ∈ X`
(`step5State out rep`), clear `flagArray aX`, and return `rep`.
Amortized cost `O(|U| + |oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant
`step5Const` (block-name updates are paid by `blocksAssn`'s potential). -/
def step5Spec (w : ℕ) : Spec Step5Input where
  pre x args :=
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (xArr : ℕ),
      ⌜args = [ep, x.G.n, x.G.m, aBlk, aX, aNext, hEdgeMap, propCol, x.edgeMap.length,
          hOld, hNew, hRet, xArr, x.xList.length] ∧
        x.G.IsValid ∧ CallPre x.G x.k x.st x.inp ∧
        PropColData x.out x.edgeMap x.c' ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.xList.Nodup ∧ x.xList.toFinset = x.out.X ∧ 1 < 2 ^ w⌝ *
      edgeStore ep x.G x.st.col *
      blocksAssn aBlk x.G.n x.st.blk *
      flagArray aX x.G.n x.out.X *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.c') *
      edgeList aNext x.G.m hOld x.oldE *
      edgeList aNext x.G.m hNew x.newE *
      edgeList aNext x.G.m hRet [] *
      Assn.list xArr x.xList
  post x args rep :=
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (xArr : ℕ) (retE : List ℕ),
      ⌜args = [ep, x.G.n, x.G.m, aBlk, aX, aNext, hEdgeMap, propCol, x.edgeMap.length,
          hOld, hNew, hRet, xArr, x.xList.length] ∧
        rep ∈ x.out.X ∧ IsLargestBlock x.G x.st x.out.X rep ∧
        retE.toFinset = step5Ret x.out⌝ *
      edgeStore ep x.G (step5State x.out rep).col *
      blocksAssn aBlk x.G.n (step5State x.out rep).blk *
      flagArray aX x.G.n ∅ *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.c') *
      edgeList aNext x.G.m hOld [] *
      edgeList aNext x.G.m hNew [] *
      edgeList aNext x.G.m hRet retE *
      Assn.list xArr x.xList

private theorem step5_ret_toFinset {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) {oldE newE : List ℕ}
    (hold : oldE.toFinset = inp.oldEdges) (hnew : newE.toFinset = inp.newEdges) :
    (([] ++ oldE.filter fun e => decide (¬ edgeInsideBlocks G st.blk out.X e)) ++
      newE.filter fun e => decide (¬ edgeInsideBlocks G st.blk out.X e)).toFinset =
      step5Ret out := by
  ext e
  simp only [List.nil_append, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq, step5Ret, outsideEdges, Finset.mem_filter, ← hold, ← hnew]
  tauto

private theorem step5Spec_pre_facts (w : ℕ) (x : Step5Input) (args : List ℕ) :
    (step5Spec w).pre x args ≤
      ⌜CallPre x.G x.k x.st x.inp ∧ PropColData x.out x.edgeMap x.c' ∧
        x.oldE.Nodup ∧ x.oldE.toFinset = x.inp.oldEdges ∧
        x.newE.Nodup ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.xList.Nodup ∧ x.xList.toFinset = x.out.X⌝ * ⊤ := by
  simp only [step5Spec]
  refine iSup_le fun ep => iSup_le fun aBlk => iSup_le fun aX => iSup_le fun aNext =>
    iSup_le fun hEdgeMap => iSup_le fun propCol => iSup_le fun hOld => iSup_le fun hNew =>
    iSup_le fun hRet => iSup_le fun xArr => ?_
  intro g c hx
  obtain ⟨g1, g2, c1, c2, _, rfl, rfl, hrest1, _⟩ := hx
  obtain ⟨g3, g4, c3, c4, _, rfl, rfl, hrest2, _⟩ := hrest1
  obtain ⟨g5, g6, c5, c6, _, rfl, rfl, hrest3, hnewL⟩ := hrest2
  obtain ⟨g7, g8, c7, c8, _, rfl, rfl, hrest4, holdL⟩ := hrest3
  obtain ⟨g9, g10, c9, c10, _, rfl, rfl, hrest5, _⟩ := hrest4
  obtain ⟨g11, g12, c11, c12, _, rfl, rfl, hrest6, _⟩ := hrest5
  obtain ⟨g13, g14, c13, c14, _, rfl, rfl, hrest7, _⟩ := hrest6
  obtain ⟨g15, g16, c15, c16, _, rfl, rfl, hrest8, _⟩ := hrest7
  obtain ⟨g17, g18, c17, c18, _, rfl, rfl, hpure, _⟩ := hrest8
  obtain ⟨hφ, _, _⟩ := hpure
  have holdNd : x.oldE.Nodup :=
    (Assn.pure_mul_apply.mp (edgeList_nodup aNext x.G.m hOld x.oldE _ _ holdL)).1
  have hnewNd : x.newE.Nodup :=
    (Assn.pure_mul_apply.mp (edgeList_nodup aNext x.G.m hNew x.newE _ _ hnewL)).1
  exact Assn.pure_mul_apply.mpr
    ⟨⟨hφ.2.2.1, hφ.2.2.2.1, holdNd, hφ.2.2.2.2.1, hnewNd, hφ.2.2.2.2.2.1,
      hφ.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1⟩, trivial⟩

/-- Uniform `w`-independent cost constant for `step5`. -/
def step5Const (KApply KFilt KMerge KClr : ℕ) : ℕ :=
  KApply + 2 * KFilt + 2 * (KMerge + KClr) + 60

/-- Explicit `w`-independent cost function for `step5`. -/
def step5Cost (KApply KFilt KMerge KClr : ℕ) (x : Step5Input) (_ : List ℕ) : ℕ :=
  step5Const KApply KFilt KMerge KClr *
    (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)

theorem step5_meets {w : ℕ} {p : Program}
    {f pApplyAll pFilterList pBlocksMerge pFlagsClear KApply KFilt KMerge KClr : ℕ}
    (hp : p.procs[f]? = some (step5 pApplyAll pFilterList pBlocksMerge pFlagsClear))
    (hApply : Meets w p pApplyAll ((applyProposedAllSpec w).withCost fun x _ =>
      KApply * (x.2.2.1.length + 1)))
    (hFilt : Meets w p pFilterList ((filterOutsideListSpec w).withCost fun x _ =>
      KFilt * (x.2.2.1.length + 1)))
    (hMerge : Meets w p pBlocksMerge ((blocksMergeSpec w).withCost fun x _ =>
      KMerge * (x.2.2.length + 1)))
    (hClr : Meets w p pFlagsClear ((flagsClearSpec w).withCost fun x _ =>
      KClr * (x.2.2.length + 1))) :
    Meets w p f ((step5Spec w).withCost (step5Cost KApply KFilt KMerge KClr)) := by
  have hraw : Meets w p f ((step5Spec w).withCost fun x _ =>
      KApply * (x.edgeMap.length + 1) +
      KFilt * (x.oldE.length + 1) + KFilt * (x.newE.length + 1) +
      (KMerge + KClr) * (x.xList.length + 1) + 60) := by
    sep_enter x with hGvalid hpre hprop holdFin hnewFin hxNd hxFin h1
    sep_apply blocksAssn_isBlockPart (a := aBlk) (n := x.G.n) (blk := x.st.blk)
    have hP : IsBlockPart x.G.n x.st.blk := h
    have hnd : x.edgeMap.Nodup := hprop.nodup
    have hlt : ∀ e ∈ x.edgeMap, e < x.G.m := hprop.all_lt_m hpre
    have hcolEq : liftColor x.edgeMap x.c' x.st.col = x.out.propCol := hprop.liftColor_eq_propCol
    have hxNe : x.xList ≠ [] := by
      intro hnil
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil x.inp.U hpre.U_nonempty
      have huX : u ∈ x.out.X := x.out.U_sub_X (List.mem_toFinset.mpr hu)
      rw [← hxFin, hnil] at huX
      exact Finset.notMem_empty u huX
    have hxReps : ∀ b ∈ x.xList, b < x.G.n ∧ x.st.blk b = b := by
      intro b hb
      have hbX : b ∈ x.out.X := hxFin ▸ List.mem_toFinset.mpr hb
      have hbBlks : b ∈ x.st.blocks x.G := hpre.activeBlocks_sub_blocks (x.out.X_sub_active hbX)
      exact (mem_blocks_iff_rep hP).mp hbBlks
    have hxLt : ∀ b ∈ x.xList, b < x.G.n := fun b hb => (hxReps b hb).1
    sep_step from (x.G, x.st.col, x.edgeMap, x.c')
    sep_apply congrArg (edgeStore ep x.G) hcolEq
    let ctx : ApplyOutCtx := ⟨x.G, x.st.blk, x.out.X⟩
    sep_step from (ctx, x.out.propCol, x.oldE, ([] : List ℕ))
    let retOld : List ℕ := [] ++ x.oldE.filter fun e =>
      decide (¬ edgeInsideBlocks x.G x.st.blk x.out.X e)
    sep_step from (ctx, x.out.propCol, x.newE, retOld)
    sep_step from (x.G.n, x.st.blk, x.xList) with hrepMem hrepMax
    sep_step from (x.G.n, x.out.X, x.xList)
    have hrepX : rep ∈ x.out.X := hxFin ▸ List.mem_toFinset.mpr hrepMem
    have hlarg : IsLargestBlock x.G x.st x.out.X rep := by
      refine ⟨hrepX, fun b hb => ?_⟩
      rw [← blockSize_eq_card_blockVerts, ← blockSize_eq_card_blockVerts]
      exact hrepMax b (List.mem_toFinset.mp (hxFin.symm ▸ hb))
    have hblkEq : (fun v => if x.st.blk v ∈ x.xList.toFinset then rep else x.st.blk v) =
        (step5State x.out rep).blk := by
      funext v; simp [step5State, hxFin]
    have hsdiffEq : x.out.X \ x.xList.toFinset = ∅ := by rw [hxFin, Finset.sdiff_self]
    have hretFin : (retOld ++ x.newE.filter fun e =>
        decide (¬ edgeInsideBlocks x.G x.st.blk x.out.X e)).toFinset = step5Ret x.out :=
      step5_ret_toFinset x.out holdFin hnewFin
    sep_apply congrArg (blocksAssn aBlk x.G.n) hblkEq
    sep_apply congrArg (flagArray aX x.G.n) hsdiffEq
    sep_step
  refine hraw.withCost_mono_on (step5Spec_pre_facts w) fun x _ hf => ?_
  unfold step5Cost step5Const
  obtain ⟨hpre, hprop, holdNd, holdFin, hnewNd, hnewFin, hxNd, hxFin⟩ := hf
  have hmap_le : x.edgeMap.length ≤ x.inp.oldEdges.card + x.inp.newEdges.card := hprop.length_le
  have hold_eq : x.oldE.length = x.inp.oldEdges.card := by
    rw [← List.toFinset_card_of_nodup holdNd, holdFin]
  have hnew_eq : x.newE.length = x.inp.newEdges.card := by
    rw [← List.toFinset_card_of_nodup hnewNd, hnewFin]
  have hx_le : x.xList.length ≤
      1 + 2 * (x.inp.oldEdges.card + x.inp.newEdges.card) + x.inp.U.length := by
    rw [← List.toFinset_card_of_nodup hxNd, hxFin]
    exact step3_X_card_le_linear hpre x.out
  set s := x.inp.oldEdges.card + x.inp.newEdges.card
  set u := x.inp.U.length
  have h1 : KApply * (x.edgeMap.length + 1) ≤ KApply * (s + 1) := Nat.mul_le_mul_left KApply (by omega)
  have h2 : KFilt * (x.oldE.length + 1) + KFilt * (x.newE.length + 1) = KFilt * (s + 2) := by
    rw [hold_eq, hnew_eq]; ring
  have h3 : (KMerge + KClr) * (x.xList.length + 1) ≤ (KMerge + KClr) * (2 * s + u + 2) :=
    Nat.mul_le_mul_left (KMerge + KClr) (by omega)
  have h4 : (KApply + 2 * KFilt + 2 * (KMerge + KClr) + 60) *
        (u + x.inp.oldEdges.card + x.inp.newEdges.card + 1) =
      KApply * (s + 1) + KApply * u +
      KFilt * (s + 2) + KFilt * (s + 2 * u) +
      (KMerge + KClr) * (2 * s + u + 2) + (KMerge + KClr) * u +
      60 * (u + s) + 60 := by ring
  omega

/-! ### Module bundling Step 5 procedures -/

/-- The `WordRAM.Module` holding the Step 5 procedures. Expects `edgesMod`, `blocksMod`,
`flagsMod`, and `reverseHMod` to be linked alongside it. -/
def step5Mod : Module String :=
  ⟨[("testShouldMerge", fun _ => testShouldMerge),
    ("filterOutsideStep", fun idx =>
      filterOutsideStep (idx "edgeU") (idx "edgeV") (idx "blockOf") (idx "flagsTest")
        (idx "edgeListAppend")),
    ("filterOutsideList", fun idx =>
      filterOutsideList (idx "edgeListIsEmpty") (idx "edgeListPop") (idx "filterOutsideStep")),
    ("step5", fun idx =>
      step5 (idx "applyProposedAll") (idx "filterOutsideList") (idx "blocksMerge")
        (idx "flagsClear"))]⟩

theorem step5Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {KU KV KBlk KFl KApp KEmp KPop KApply KMerge KClr : ℕ}
    (hp : step5Mod.Placed p idx)
    (hU : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => KU * 1))
    (hV : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => KV * 1))
    (hBlk : Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => KBlk * 1))
    (hFl : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => KFl * 1))
    (hApp : Meets w p (idx "edgeListAppend") (edgeListAppendSpec.withCost fun _ _ => KApp * 1))
    (hEmp : Meets w p (idx "edgeListIsEmpty") ((edgeListIsEmptySpec w).withCost fun _ _ => KEmp * 1))
    (hPop : Meets w p (idx "edgeListPop") (edgeListPopSpec.withCost fun _ _ => KPop * 1))
    (hApply : Meets w p (idx "applyProposedAll") ((applyProposedAllSpec w).withCost fun x _ =>
      KApply * (x.2.2.1.length + 1)))
    (hMerge : Meets w p (idx "blocksMerge") ((blocksMergeSpec w).withCost fun x _ =>
      KMerge * (x.2.2.length + 1)))
    (hClr : Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ =>
      KClr * (x.2.2.length + 1))) :
    let KStep := filterOutsideStepConst KU KV KBlk KFl KApp
    let KFilt := filterOutsideListConst KEmp KPop KStep
    Meets w p (idx "testShouldMerge")
      ((testShouldMergeSpec w).withCost fun _ _ => testShouldMergeConst * 1) ∧
    Meets w p (idx "filterOutsideList")
      ((filterOutsideListSpec w).withCost (filterOutsideListCost KEmp KPop KStep)) ∧
    Meets w p (idx "step5")
      ((step5Spec w).withCost (step5Cost KApply KFilt KMerge KClr)) := by
  have hTest := testShouldMerge_meets (w := w)
    (hp.get (n := "testShouldMerge") (b := fun _ => testShouldMerge) (by simp [step5Mod]))
  have hFStep := filterOutsideStep_meets
    (hp.get (n := "filterOutsideStep")
      (b := fun idx => filterOutsideStep (idx "edgeU") (idx "edgeV") (idx "blockOf")
        (idx "flagsTest") (idx "edgeListAppend"))
      (by simp [step5Mod])) hU hV hBlk hFl hApp
  have hFList := filterOutsideList_meets
    (hp.get (n := "filterOutsideList")
      (b := fun idx => filterOutsideList (idx "edgeListIsEmpty") (idx "edgeListPop")
        (idx "filterOutsideStep"))
      (by simp [step5Mod])) hEmp hPop hFStep
  have hS5 := step5_meets
    (hp.get (n := "step5")
      (b := fun idx => step5 (idx "applyProposedAll") (idx "filterOutsideList")
        (idx "blocksMerge") (idx "flagsClear"))
      (by simp [step5Mod])) hApply hFList hMerge hClr
  exact ⟨hTest, hFList, hS5⟩

theorem step5Mod_noRand : step5Mod.NoRand := by wram_no_rand

end Arboricity.Add
