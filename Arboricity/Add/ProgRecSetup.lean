module

public import Arboricity.Add.ProgRecStep2
public import Arboricity.Add.ProgStep4

/-!
# Setup (Steps 2–3) and Step 4 cleanup wrapper for `addRec`

This file factors two 2-call non-recursive phases out of the recursive driver `addRec`
(Sections 4.1 and 4.4), keeping each proof small and giving
explicit word-size-independent cost bounds:

* `addRecSetup` (`addRecSetupSpec`, `addRecSetup_meets`): runs `addStep2` and `step3`
  (`Arboricity/Add/ProgStep3.lean`, which maps `S \ {r}` to `X`, clears `localNum`, and tests
  `missingEdges = ∅`), writing `hasMiss` into `mem[hp + 1]` and returning `hp2` (where
  `xList.length` and `xList` sit). Leaves `localNum` empty, `flagArray aX G.n out.X` populated,
  `PropColData` ready for Steps 4–6, and all dead Step 2/3 buffers discarded.
* `addRecDone` (`addRecDoneSpec`, `addRecDone_meets`): runs `step4`
  (`Arboricity/Add/ProgStep4.lean`, which accepts proposed colors and moves `hOld` and `hNew` into
  `hRet`) and clears `flagArray aX` back to `∅` via `flagsClear`.
* `recSetupMod`: `WordRAM.Module String` bundling `addRecSetup` and `addRecDone`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Add

/-! ### Helper lemmas for `Step3Data` bounds and `Assn.vec` splitting -/

private theorem step3Data_sVerts_add_U_le {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {out : Step2Outcome G k st inp}
    {touched sVerts aside propCol : List ℕ}
    (hS3 : Step3Data out touched sVerts aside propCol) :
    sVerts.length + inp.U.length ≤ 2 * G.n + 1 := by
  have ht_le : touched.length ≤ G.n := by
    rw [← List.toFinset_card_of_nodup hS3.2.1]
    have hsub : touched.toFinset ⊆ Finset.range G.n := fun b hb =>
      Finset.mem_range.mpr (hS3.2.2.1 b (List.mem_toFinset.mp hb))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hs_le : sVerts.length ≤ touched.length + 1 := by
    rw [← List.toFinset_card_of_nodup hS3.2.2.2.2.1]
    have hsub : sVerts.toFinset ⊆ Finset.range (touched.length + 1) := fun v hv =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hS3.2.2.2.2.2.1 v (List.mem_toFinset.mp hv)))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hu_le : inp.U.length ≤ G.n := by
    rw [← List.toFinset_card_of_nodup hpre.U_nodup]
    have hsub : inp.U.toFinset ⊆ Finset.range G.n := fun u hu =>
      Finset.mem_range.mpr (hpre.U_lt_n u (List.mem_toFinset.mp hu))
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

private theorem free_split_vec_nil {a cap rem : ℕ} (h : cap + 1 ≤ rem) :
    Assn.free a rem ≤ Assn.vec a cap [] * Assn.free (a + (cap + 1)) (rem - (cap + 1)) := by
  have h1 : rem = (cap + 1) + (rem - (cap + 1)) := by omega
  conv_lhs => rw [h1]
  rw [Assn.free_add']
  exact Assn.mul_le_mul_of_le (Assn.free_le_vec_nil a cap) le_rfl

private theorem vec_unpack_gc (a cap : ℕ) (xs : List ℕ) :
    Assn.vec a cap xs ≤ (a ↦ xs.length) * Assn.list (a + 1) xs * Assn.gc := by
  unfold Assn.vec Assn.seq
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun _ => ?_
  exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_block _ _))

/-! ### Part 1: `addRecSetup` (Step 2 + Step 3) -/

/-- Heap space (in words) consumed by `addRecSetup`: `step2Space` plus `2 * n + 2` words for `xOut`. -/
def recSetupSpace (c' n m : ℕ) : ℕ :=
  step2Space c' m + (2 * n + 2)

wram_def addRecSetup (pStep2 pStep3 : ℕ)
    (ep, n, m, k, aBlk, aNext, aU, aX, aLocal, aTouched, uArr, uLen, hOld, hNew, hp) {
  hp2 := pStep2(ep, n, m, k, aBlk, aNext, aU, aLocal, aTouched, uArr, uLen, hOld, hNew, hp)
  hM := mem[hp]
  sArr := mem[hp + 1]
  sLen := mem[hp + 2]
  propCol := hp + 3 + 4 * m
  hAside := propCol + m
  hasMiss := pStep3(aLocal, aTouched, aX, sArr, sLen, uArr, uLen, hp2, hAside, propCol, hM)
  mem[hp + 1] := hasMiss
  return hp2
}

/-- Specification of `addRecSetup`: executes Step 2 and Step 3 (which also clears `localNum`),
writing `hasMiss = if missingEdges out = ∅ then 0 else 1` into `mem[hp + 1]` and returning `hp2`
(where `xList.length` and `xList` sit). -/
def addRecSetupSpec (w c' : ℕ) (T : Network → ℕ) (Df : ℕ) : Spec AddStep2Input where
  pre x args :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hp : ℕ),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.k, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aX, x.env.aLocal, x.env.aTouched, uArr, x.inp.U.length,
          hOld, hNew, hp] ∧
        x.env.G.IsValid ∧ 1 ≤ x.env.G.n ∧ 1 ≤ x.env.k ∧
        CallPre x.env.G x.env.k x.st x.inp ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        hp + recSetupSpace c' x.env.G.n x.env.G.m ≤ 2 ^ w ∧
        (x.env.G.n + x.env.G.m + 2) ^ 2 < 2 ^ w⌝ *
      edgeStore x.env.ep x.env.G x.st.col *
      blocksAssn x.env.aBlk x.env.G.n x.st.blk *
      flagArray x.env.aU x.env.G.n ∅ *
      flagArray x.env.aX x.env.G.n ∅ *
      localNum x.env.aLocal x.env.aTouched x.env.G.n [] *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      Assn.free hp (2 ^ w - hp)
  post x args hp2 :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hp : ℕ)
      (edgeMap : List ℕ) (col' : ℕ → ℕ) (xList : List ℕ)
      (out : Step2Outcome x.env.G x.env.k x.st x.inp) (L : List Network),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.k, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aX, x.env.aLocal, x.env.aTouched, uArr, x.inp.U.length,
          hOld, hNew, hp] ∧
        hp + 4 + 6 * x.env.G.m ≤ hp2 ∧ hp2 ≤ hp + step2Space c' x.env.G.m ∧
        PropColData out edgeMap col' ∧
        xList.Nodup ∧ xList.toFinset = out.X ∧ xList ≠ [] ∧
        (∀ b ∈ xList, b < x.env.G.n ∧ b ∈ x.st.blocks x.env.G) ∧
        (∀ N ∈ L, N.IsAdmissible) ∧ L.length ≤ 1 ∧
        arcTotal L ≤ 8 * (x.oldE.length + x.newE.length)⌝ *
      edgeStore x.env.ep x.env.G x.st.col *
      blocksAssn x.env.aBlk x.env.G.n x.st.blk *
      flagArray x.env.aU x.env.G.n ∅ *
      flagArray x.env.aX x.env.G.n out.X *
      localNum x.env.aLocal x.env.aTouched x.env.G.n [] *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      (hp ↦ edgeMap.length) *
      ((hp + 1) ↦ (if missingEdges out = ∅ then 0 else 1)) *
      Assn.list (hp + 3 + 3 * x.env.G.m) edgeMap *
      Assn.list (hp + 3 + 4 * x.env.G.m) ((List.range edgeMap.length).map col') *
      (hp2 ↦ xList.length) *
      Assn.list (hp2 + 1) xList *
      Assn.free (hp2 + (2 * x.env.G.n + 2)) (2 ^ w - (hp2 + (2 * x.env.G.n + 2))) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

/-- Uniform per-unit cost constant for `addRecSetup`. -/
def recSetupUnitCost (KStep2 KStep3 : ℕ) : ℕ :=
  KStep2 + KStep3 + 120

private theorem recSetup_arith_bounds {w c' hp n m : ℕ}
    (hsp : hp + recSetupSpace c' n m ≤ 2 ^ w) (hsq : (n + m + 2) ^ 2 < 2 ^ w) :
    1 < 2 ^ w ∧ 4 * m < 2 ^ w ∧ hp + step2Space c' m ≤ 2 ^ w := by
  have hsq' : (n + m + 2) * (n + m + 2) < 2 ^ w := by simpa [sq] using hsq
  have hsp' : hp + (step2Space c' m + (2 * n + 2)) ≤ 2 ^ w := hsp
  refine ⟨by nlinarith, by nlinarith, by omega⟩

private theorem recSetup_post_arith {w c' hp hp2 n m : ℕ}
    (hsp : hp + recSetupSpace c' n m ≤ 2 ^ w)
    (hhi : hp2 ≤ hp + step2Space c' m) :
    (2 * n + 1) + 1 ≤ 2 ^ w - hp2 ∧
    2 ^ w - hp2 - ((2 * n + 1) + 1) = 2 ^ w - (hp2 + (2 * n + 2)) ∧
    hp + 3 + 4 * m + m < 2 ^ w := by
  have hsp' : hp + (step2Space c' m + (2 * n + 2)) ≤ 2 ^ w := hsp
  have hs2 : 4 + 6 * m ≤ step2Space c' m := by unfold step2Space; omega
  omega

private theorem recSetup_cost_le {KStep2 KStep3 u old new : ℕ} :
    KStep2 * (u + old + new + 1) + KStep3 * (u + old + new + 1) + 120 ≤
      recSetupUnitCost KStep2 KStep3 * (u + old + new + 1) := by
  unfold recSetupUnitCost
  nlinarith

section SetupProof

attribute [local irreducible] edgeStore blocksAssn flagArray localNum edgeList
  Star.starSpace step2Space recSetupSpace

theorem addRecSetup_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program}
    {f pStep2 pStep3 KStep2 KStep3 : ℕ}
    (hp_proc : p.procs[f]? = some (addRecSetup pStep2 pStep3))
    (hS2 : Meets w p pStep2 ((addStep2Spec w c' T Df).withCost fun x _ =>
      KStep2 * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hS3 : Meets w p pStep3 ((step3Spec w).withCost fun x _ =>
      KStep3 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1))) :
    Meets w p f ((addRecSetupSpec w c' T Df).withCost fun x _ =>
      recSetupUnitCost KStep2 KStep3 * (x.inp.U.length + x.oldE.length + x.newE.length + 1)) := by
  sep_enter x with hGvalid hn1 hk1 hpre holdFin hnewFin hsp hsq
  obtain ⟨h1, h4m_lt, hsp2⟩ := recSetup_arith_bounds hsp hsq
  sep_apply edgeList_nodup x.env.aNext x.env.G.m hOld x.oldE
  sep_apply edgeList_nodup x.env.aNext x.env.G.m hNew x.newE
  have hOldNd : x.oldE.Nodup := by assumption
  have hNewNd : x.newE.Nodup := by assumption
  have holdCard : x.inp.oldEdges.card = x.oldE.length := by
    rw [← holdFin, List.toFinset_card_of_nodup hOldNd]
  have hnewCard : x.inp.newEdges.card = x.newE.length := by
    rw [← hnewFin, List.toFinset_card_of_nodup hNewNd]
  sep_step from x
  have hhp2_lo : hp + 4 + 6 * x.env.G.m ≤ hp2 := by assumption
  have hhp2_hi : hp2 ≤ hp + step2Space c' x.env.G.m := by assumption
  have hProp : PropColData out edgeMap col' := by assumption
  have hS3D : Step3Data out touched sVerts aside ((List.range edgeMap.length).map col') := by assumption
  have hLadm : ∀ N ∈ L, N.IsAdmissible := by assumption
  have hLlen : L.length ≤ 1 := by assumption
  have hLarc : arcTotal L ≤ 8 * (x.oldE.length + x.newE.length) := by assumption
  obtain ⟨hfree_le, hrem_eq, hAside_lt⟩ := recSetup_post_arith hsp hhp2_hi
  sep_apply free_split_vec_nil (a := hp2) (cap := 2 * x.env.G.n + 1) (rem := 2 ^ w - hp2) hfree_le
  rw [show (2 * x.env.G.n + 1) + 1 = 2 * x.env.G.n + 2 by omega] at hrem_eq ⊢
  rw [hrem_eq]
  sep_step -- hM := mem[hp]
  sep_step -- sArr := mem[hp + 1]
  sep_step -- sLen := mem[hp + 2]
  sep_step -- propCol := hp + 3 + 4 * m
  sep_step -- hAside := propCol + m
  have hhAside_eq : hAside = hp + 3 + 5 * x.env.G.m := by omega
  subst hhAside_eq
  have hcap : sVerts.length + x.inp.U.length ≤ 2 * x.env.G.n + 1 :=
    step3Data_sVerts_add_U_le hpre hS3D
  have hpropCol_len : ((List.range edgeMap.length).map col').length = edgeMap.length := by simp
  sep_step from (⟨x.env.G, x.env.k, x.st, x.inp, out, touched, sVerts, aside,
    (List.range edgeMap.length).map col', 2 * x.env.G.n + 1, x.env.G.m⟩ : Step3Input)
  have hxNd : xList.Nodup := by assumption
  have hxFin : xList.toFinset = out.X := by assumption
  have hxNe : xList ≠ [] := by assumption
  have hxMemFull : ∀ b ∈ xList, b < x.env.G.n ∧ b ∈ x.st.blocks x.env.G ∧
      (IsBlockPart x.env.G.n x.st.blk → x.st.blk b = b) := by assumption
  have hxMem : ∀ b ∈ xList, b < x.env.G.n ∧ b ∈ x.st.blocks x.env.G :=
    fun b hb => ⟨(hxMemFull b hb).1, (hxMemFull b hb).2.1⟩
  sep_step -- mem[hp + 1] := hasMiss
  sep_apply vec_unpack_gc hp2 (2 * x.env.G.n + 1) xList
  have hcre :
      KStep2 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
      KStep3 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1) + 120 ≤
      recSetupUnitCost KStep2 KStep3 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) := by
    rw [holdCard, hnewCard]
    exact recSetup_cost_le
  sep_step -- return hp2
  sep_exists uArr, hOld, hNew, hp, edgeMap, col', xList, out, L

end SetupProof

/-! ### Part 2: `addRecDone` (Step 4 + clear `aX`) -/

/-- Logical input to `addRecDone`. -/
structure AddRecDoneInput where
  G : Multigraph
  k : ℕ
  st : State
  inp : CallInput
  out : Step2Outcome G k st inp
  edgeMap : List ℕ
  col' : ℕ → ℕ
  oldE : List ℕ
  newE : List ℕ
  xList : List ℕ

wram_def addRecDone (pStep4 pFlagsClear : ℕ)
    (ep, m, aX, aNext, hEdgeMap, propCol, hM, hOld, hNew, hRet, xArr, xLen) {
  z := pStep4(ep, m, aNext, hEdgeMap, propCol, hM, hOld, hNew, hRet)
  z := pFlagsClear(aX, xArr, xLen)
  return 0
}

/-- Specification of `addRecDone`: executes Step 4 (`step4`, which accepts proposed colors and
drains `hOld` and `hNew` into `hRet`) and clears `flagArray aX` back to `∅`. -/
def addRecDoneSpec (w : ℕ) : Spec AddRecDoneInput where
  pre x args :=
    ⨆ (ep : ℕ) (aX : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (xArr : ℕ),
      ⌜args = [ep, x.G.m, aX, aNext, hEdgeMap, propCol, x.edgeMap.length,
          hOld, hNew, hRet, xArr, x.xList.length] ∧
        CallPre x.G x.k x.st x.inp ∧
        PropColData x.out x.edgeMap x.col' ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.xList.Nodup ∧ x.xList.toFinset = x.out.X ∧
        (∀ b ∈ x.xList, b < x.G.n) ∧ 1 < 2 ^ w⌝ *
      edgeStore ep x.G x.st.col *
      flagArray aX x.G.n x.out.X *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.col') *
      edgeList aNext x.G.m hOld x.oldE *
      edgeList aNext x.G.m hNew x.newE *
      edgeList aNext x.G.m hRet [] *
      Assn.list xArr x.xList
  post x args r :=
    ⨆ (ep : ℕ) (aX : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (xArr : ℕ) (retE : List ℕ),
      ⌜args = [ep, x.G.m, aX, aNext, hEdgeMap, propCol, x.edgeMap.length,
          hOld, hNew, hRet, xArr, x.xList.length] ∧
        r = 0 ∧ retE.toFinset = x.inp.oldEdges ∪ x.inp.newEdges⌝ *
      edgeStore ep x.G (step4State x.out).col *
      flagArray aX x.G.n ∅ *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.col') *
      edgeList aNext x.G.m hOld [] *
      edgeList aNext x.G.m hNew [] *
      edgeList aNext x.G.m hRet retE *
      Assn.list xArr x.xList

/-- Uniform per-unit cost constant for `addRecDone`. -/
def recDoneUnitCost (KStep4 KFClr : ℕ) : ℕ :=
  KStep4 + 3 * KFClr + 80

private theorem recDone_cost_le {KStep4 KFClr u old new xLen : ℕ}
    (hx : xLen ≤ 1 + 2 * (old + new) + u) :
    KStep4 * (old + new + 1) + KFClr * (xLen + 1) + 50 ≤
      recDoneUnitCost KStep4 KFClr * (u + old + new + 1) := by
  unfold recDoneUnitCost
  have h1 : KStep4 * (old + new + 1) ≤ KStep4 * (u + old + new + 1) :=
    Nat.mul_le_mul_left KStep4 (by omega)
  have h2 : KFClr * (xLen + 1) ≤ KFClr * (3 * (u + old + new + 1)) :=
    Nat.mul_le_mul_left KFClr (by omega)
  nlinarith

section DoneProof

attribute [local irreducible] edgeStore flagArray edgeList

theorem addRecDone_meets {w : ℕ} {p : Program}
    {f pStep4 pFlagsClear KStep4 KFClr : ℕ}
    (hp_proc : p.procs[f]? = some (addRecDone pStep4 pFlagsClear))
    (hS4 : Meets w p pStep4 ((step4Spec w).withCost fun x _ =>
      KStep4 * (x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hFClr : Meets w p pFlagsClear ((flagsClearSpec w).withCost fun x _ =>
      KFClr * (x.2.2.length + 1))) :
    Meets w p f ((addRecDoneSpec w).withCost fun x _ =>
      recDoneUnitCost KStep4 KFClr * (x.inp.U.length + x.oldE.length + x.newE.length + 1)) := by
  sep_enter x with hpre hprop holdFin hnewFin hxNd hxFin hxLt h1
  sep_apply edgeList_nodup aNext x.G.m hOld x.oldE
  sep_apply edgeList_nodup aNext x.G.m hNew x.newE
  have hOldNd : x.oldE.Nodup := by assumption
  have hNewNd : x.newE.Nodup := by assumption
  have holdCard : x.inp.oldEdges.card = x.oldE.length := by
    rw [← holdFin, List.toFinset_card_of_nodup hOldNd]
  have hnewCard : x.inp.newEdges.card = x.newE.length := by
    rw [← hnewFin, List.toFinset_card_of_nodup hNewNd]
  have hx_le : x.xList.length ≤ 1 + 2 * (x.oldE.length + x.newE.length) + x.inp.U.length := by
    rw [← List.toFinset_card_of_nodup hxNd, hxFin]
    have := step3_X_card_le_linear hpre x.out; omega
  sep_step from (⟨x.G, x.k, x.st, x.inp, x.out, x.edgeMap, x.col', x.oldE, x.newE⟩ : Step4Input)
  sep_step from (x.G.n, x.out.X, x.xList)
  rw [hxFin, sdiff_self]
  have hcre :
      KStep4 * (x.inp.oldEdges.card + x.inp.newEdges.card + 1) + KFClr * (x.xList.length + 1) + 50 ≤
      recDoneUnitCost KStep4 KFClr * (x.inp.U.length + x.oldE.length + x.newE.length + 1) := by
    rw [holdCard, hnewCard]
    exact recDone_cost_le hx_le
  sep_step

end DoneProof

/-! ### Module bundling `addRecSetup` and `addRecDone` -/

def recSetupMod : Module String :=
  ⟨[("add_recSetup", fun idx =>
      addRecSetup (idx "add_step2") (idx "step3")),
    ("add_recDone", fun idx =>
      addRecDone (idx "step4") (idx "flagsClear"))]⟩

theorem recSetupMod_noRand : recSetupMod.NoRand := by wram_no_rand

theorem recSetupMod_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program} {idx : String → ℕ}
    {KStep2 KStep3 KStep4 KFClr : ℕ}
    (hp : recSetupMod.Placed p idx)
    (hS2 : Meets w p (idx "add_step2") ((addStep2Spec w c' T Df).withCost fun x _ =>
      KStep2 * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hS3 : Meets w p (idx "step3") ((step3Spec w).withCost fun x _ =>
      KStep3 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hS4 : Meets w p (idx "step4") ((step4Spec w).withCost fun x _ =>
      KStep4 * (x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hFClr : Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ =>
      KFClr * (x.2.2.length + 1))) :
    Meets w p (idx "add_recSetup") ((addRecSetupSpec w c' T Df).withCost fun x _ =>
      recSetupUnitCost KStep2 KStep3 *
        (x.inp.U.length + x.oldE.length + x.newE.length + 1)) ∧
    Meets w p (idx "add_recDone") ((addRecDoneSpec w).withCost fun x _ =>
      recDoneUnitCost KStep4 KFClr *
        (x.inp.U.length + x.oldE.length + x.newE.length + 1)) :=
  ⟨addRecSetup_meets
      (hp.get (n := "add_recSetup")
        (b := fun idx => addRecSetup (idx "add_step2") (idx "step3"))
        (by simp [recSetupMod])) hS2 hS3,
   addRecDone_meets
      (hp.get (n := "add_recDone")
        (b := fun idx => addRecDone (idx "step4") (idx "flagsClear"))
        (by simp [recSetupMod])) hS4 hFClr⟩

end Arboricity.Add
