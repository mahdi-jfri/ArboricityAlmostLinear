module

public import Arboricity.Add.ProgRecSetup
public import Arboricity.Add.ProgStep5
public import Arboricity.Add.ProgStep6
public import Arboricity.Add.DivideStep

/-!
# Recursive procedure of Theorem 4 (`addRec`, `addRecSpec`, `addRec_meets`, `recMod`)

This file implements and verifies the recursive procedure of Section 4.1
(Sections 4.1 and 4.4), wiring together:

* Step 1: `edgeListIsEmpty` + `edgeListConcat` (`Arboricity/Add/ProgEdges.lean`),
* Steps 2–3 + local cleanup: `addRecSetup` (`Arboricity/Add/ProgRecSetup.lean`),
* Step 4: `addRecDone` (`Arboricity/Add/ProgRecSetup.lean`),
* Step 5: `testShouldMerge` + `step5` (`Arboricity/Add/ProgStep5Filter.lean`, `ProgStep5.lean`),
* Step 6: `step6Pre`, two recursive calls to `addRec` on `firstHalf U` and `secondHalf U`,
  and `step6Post` (`Arboricity/Add/ProgStep6.lean`).

`addRec_meets` proves `addRecSpec` by well-founded induction over `inp.U.length` via
`meets_of_below`:
* Correctness: ends in a state related by `CallExec G k t st inp st' retList.toFinset unfilled`,
  so `lemma_4_3` gives `CallPost` (used in Step 6 to establish Child 2's `CallPre` via
  `step6_child2_pre`).
* Credits: bounded by `callPotential cWork (3 * cWork) k t |U| |oldEdges| |newEdges|` for an
  explicit word-size-independent constant `cWork`, using `callPotential_leaf` and
  `callPotential_step6` (`Arboricity/Add/Count.lean`).
* Flow networks: every network is admissible, total arcs are bounded by
  `callPotential 8 24 k t |U| |oldEdges| |newEdges|`, and flow time is tracked as debt
  `$ (-(Df * flowCost T L))`.
* Heap space: uses at most `(2 * |U| - 1) * recCallSpace c' n m` words (by
  `recCallSpace_divide_sum`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Add

/-! ### Input and specification of `addRec` -/

/-- Logical input to one recursive call of `addRec`. -/
structure AddRecInput where
  env : RecEnv
  st : State
  inp : CallInput
  oldE : List ℕ
  newE : List ℕ

/-- **Specification of one recursive call (`addRec`)** (without cost):
* Arguments:
  `[ep, n, m, k, t, aBlk, aNext, aU, aX, aU2, aLocal, aTouched, uArr, uLen, hOld, hNew, hRet, hp]`.
* From `CallPre` with `recGlobals env st`, `inp.U` at `uArr`, `oldE` at `hOld`, `newE` at `hNew`,
  empty `hRet`, and `(2 * |U| - 1) * recCallSpace c' n m` words of free heap at `hp`, produces
  `st'`, `retList`, `unfilled`, and admissible flow networks `L` satisfying `CallExec`,
  `arcTotal L ≤ callPotential 8 24 k t |U| |oldEdges| |newEdges|`, debt
  `$ (-(Df * flowCost T L))`, and heap advance `≤ (2 * |U| - 1) * recCallSpace c' n m`. -/
def addRecSpec (w c' : ℕ) (T : Network → ℕ) (Df : ℕ) : Spec AddRecInput where
  pre x args :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (hp : ℕ),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.k, x.env.t, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aX, x.env.aU2, x.env.aLocal, x.env.aTouched,
          uArr, x.inp.U.length, hOld, hNew, hRet, hp] ∧
        x.env.G.IsValid ∧ 1 ≤ x.env.G.n ∧ 1 ≤ x.env.k ∧ 1 ≤ x.env.t ∧
        CallPre x.env.G x.env.k x.st x.inp ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        hp + (2 * x.inp.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m ≤ 2 ^ w ∧
        (x.env.G.n + x.env.G.m + x.env.k * x.env.t + 2) ^ 2 < 2 ^ w⌝ *
      recGlobals x.env x.st *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      edgeList x.env.aNext x.env.G.m hRet [] *
      Assn.free hp (2 ^ w - hp)
  post x args hpEnd :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (hp : ℕ)
      (st' : State) (retList : List ℕ) (unfilled : ℕ) (L : List Network),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.k, x.env.t, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aX, x.env.aU2, x.env.aLocal, x.env.aTouched,
          uArr, x.inp.U.length, hOld, hNew, hRet, hp] ∧
        hp ≤ hpEnd ∧ hpEnd ≤ hp + (2 * x.inp.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m ∧
        CallExec x.env.G x.env.k x.env.t x.st x.inp st' retList.toFinset unfilled ∧
        (∀ N ∈ L, N.IsAdmissible) ∧
        arcTotal L ≤ callPotential 8 24 x.env.k x.env.t
          x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card⌝ *
      recGlobals x.env st' *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld [] *
      edgeList x.env.aNext x.env.G.m hNew [] *
      edgeList x.env.aNext x.env.G.m hRet retList *
      Assn.free hpEnd (2 ^ w - hpEnd) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

/-! ### The recursive procedure `addRec` -/

wram_def addRec
    (self pIsEmpty pConcat pSetup pDone pShouldMerge pStep5 pStep6Prep pStep6Post : ℕ)
    (ep, n, m, k, t, aBlk, aNext, aU, aX, aU2, aLocal, aTouched,
      uArr, uLen, hOld, hNew, hRet, hp) {
  emp := pIsEmpty(hNew, m)
  if emp == 1 {
    z := pConcat(aNext, m, hRet, hOld)
    return hp
  }
  hp2 := pSetup(ep, n, m, k, aBlk, aNext, aU, aX, aLocal, aTouched, uArr, uLen, hOld, hNew, hp)
  hM := mem[hp]
  hasMiss := mem[hp + 1]
  xLen := mem[hp2]
  xArr := hp2 + 1
  hEdgeMap := hp + 3 + 3 * m
  propCol := hEdgeMap + m
  hHdrs := hp2 + (2 * n + 2)
  hpWork := hHdrs + 10
  if hasMiss == 0 {
    z := pDone(ep, m, aX, aNext, hEdgeMap, propCol, hM, hOld, hNew, hRet, xArr, xLen)
    return hpWork
  }
  mrg := pShouldMerge(t, uLen, xLen)
  if mrg == 1 {
    rep := pStep5(ep, n, m, aBlk, aX, aNext, hEdgeMap, propCol, hM, hOld, hNew, hRet, xArr, xLen)
    return hpWork
  }
  mid := pStep6Prep(ep, m, aBlk, aX, aU2, aNext, hEdgeMap, propCol, hM,
    uArr, uLen, xArr, xLen, hOld, hNew, hRet, hHdrs)
  hpC1 := self(ep, n, m, k, t, aBlk, aNext, aU, aX, aU2, aLocal, aTouched,
    uArr, mid, hHdrs, hHdrs + 2, hHdrs + 6, hpWork)
  hpC2 := self(ep, n, m, k, t, aBlk, aNext, aU, aX, aU2, aLocal, aTouched,
    uArr + mid, uLen - mid, hHdrs + 6, hHdrs + 4, hHdrs + 8, hpC1)
  z := pStep6Post(aNext, m, hRet, hHdrs + 8)
  return hpC2
}

/-! ### Helper lemmas for heap, arithmetic, halves, and flow-list composition -/

private theorem free_split_block10 {a rem : ℕ} (h : 10 ≤ rem) :
    Assn.free a rem ≤ Assn.block a 10 * Assn.free (a + 10) (rem - 10) := by
  have h1 : rem = 10 + (rem - 10) := by omega
  conv_lhs => rw [h1]
  rw [Assn.free_add']
  exact Assn.mul_le_mul_of_le (Assn.free_le_block a 10) le_rfl

private theorem list_join_halves {a : ℕ} {U : List ℕ} (hU : 2 ≤ U.length) :
    Assn.list a (firstHalf U) * Assn.list (a + (U.length + 1) / 2) (secondHalf U) =
      Assn.list a U := by
  have hlen : (firstHalf U).length = (U.length + 1) / 2 := by
    unfold firstHalf; rw [List.length_take]; omega
  have happ : firstHalf U ++ secondHalf U = U := List.take_append_drop _ U
  rw [← hlen, ← Assn.list_append, happ]

private theorem addRec_entry_arith {w c' hp n m k t u : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) (hu1 : 1 ≤ u) (hu_le : u ≤ n)
    (hsp : hp + (2 * u - 1) * recCallSpace c' n m ≤ 2 ^ w)
    (hsq : (n + m + k * t + 2) ^ 2 < 2 ^ w) :
    1 < 2 ^ w ∧ 2 < 2 ^ w ∧ (n + m + 2) ^ 2 < 2 ^ w ∧
    u + 1 < 2 ^ w ∧ t * u < 2 ^ w ∧ 3 * m < 2 ^ w ∧ 2 * n + 2 < 2 ^ w ∧
    hp + recCallSpace c' n m ≤ 2 ^ w ∧
    hp + recSetupSpace c' n m ≤ 2 ^ w := by
  have hsq' : (n + m + k * t + 2) * (n + m + k * t + 2) < 2 ^ w := by simpa [sq] using hsq
  have h2u : 1 ≤ 2 * u - 1 := by omega
  have h1rc : recCallSpace c' n m ≤ (2 * u - 1) * recCallSpace c' n m :=
    Nat.le_mul_of_pos_left _ h2u
  have hsetup_le : recSetupSpace c' n m + 10 ≤ recCallSpace c' n m := by
    unfold recSetupSpace step2Space recCallSpace; omega
  have hkt : 1 ≤ k * t := Nat.mul_le_mul hk ht
  have htu : t * u ≤ n * (k * t) := by
    calc t * u ≤ t * n := Nat.mul_le_mul_left t hu_le
      _ = n * (1 * t) := by ring
      _ ≤ n * (k * t) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hk)
  have hS : n + m + k * t + 2 ≤ (n + m + k * t + 2) * (n + m + k * t + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hsq2_le : (n + m + 2) * (n + m + 2) ≤ (n + m + k * t + 2) * (n + m + k * t + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hnk_le : n * (k * t) ≤ (n + m + k * t + 2) * (n + m + k * t + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3m_le : 3 * m ≤ (n + m + k * t + 2) * (n + m + k * t + 2) :=
    calc 3 * m ≤ 3 * (n + m + k * t + 2) := by omega
      _ ≤ (n + m + k * t + 2) * (n + m + k * t + 2) := Nat.mul_le_mul_right _ (by omega)
  have h2n_le : 2 * n + 2 ≤ (n + m + k * t + 2) * (n + m + k * t + 2) :=
    calc 2 * n + 2 ≤ 2 * (n + m + k * t + 2) := by omega
      _ ≤ (n + m + k * t + 2) * (n + m + k * t + 2) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, by omega, by rw [sq]; omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem addRec_after_setup_arith {w c' hp hp2 n m u : ℕ}
    (hu1 : 1 ≤ u) (hhp2_lo : hp + 4 + 6 * m ≤ hp2) (hhp2_hi : hp2 ≤ hp + step2Space c' m)
    (hsp : hp + (2 * u - 1) * recCallSpace c' n m ≤ 2 ^ w) :
    10 ≤ 2 ^ w - (hp2 + (2 * n + 2)) ∧
    2 ^ w - (hp2 + (2 * n + 2)) - 10 = 2 ^ w - (hp2 + (2 * n + 2) + 10) ∧
    hp ≤ hp2 + (2 * n + 2) + 10 ∧
    hp2 + (2 * n + 2) + 10 ≤ hp + recCallSpace c' n m ∧
    hp2 + (2 * n + 2) + 10 ≤ hp + (2 * u - 1) * recCallSpace c' n m ∧
    hp2 + (2 * n + 2) + 10 < 2 ^ w ∧
    hp + 3 + 3 * m + m < 2 ^ w := by
  have h2u : 1 ≤ 2 * u - 1 := by omega
  have h1rc : recCallSpace c' n m ≤ (2 * u - 1) * recCallSpace c' n m :=
    Nat.le_mul_of_pos_left _ h2u
  have hgap : step2Space c' m + (2 * n + 2) + 10 + 1 ≤ recCallSpace c' n m := by
    unfold step2Space recCallSpace; omega
  omega

private theorem addRec_child1_space {w c' hp hpWork n m u : ℕ}
    (hu2 : 2 ≤ u) (hwork : hpWork ≤ hp + recCallSpace c' n m)
    (hsp : hp + (2 * u - 1) * recCallSpace c' n m ≤ 2 ^ w) :
    hpWork + (2 * ((u + 1) / 2) - 1) * recCallSpace c' n m ≤ 2 ^ w ∧
    hpWork + (2 * ((u + 1) / 2) - 1) * recCallSpace c' n m +
      (2 * (u / 2) - 1) * recCallSpace c' n m ≤ hp + (2 * u - 1) * recCallSpace c' n m := by
  have hsum := recCallSpace_divide_sum hu2
  set S := recCallSpace c' n m
  have hmul : (1 + (2 * ((u + 1) / 2) - 1) + (2 * (u / 2) - 1)) * S = (2 * u - 1) * S := by
    rw [hsum]
  have hexp : (1 + (2 * ((u + 1) / 2) - 1) + (2 * (u / 2) - 1)) * S =
      S + (2 * ((u + 1) / 2) - 1) * S + (2 * (u / 2) - 1) * S := by ring
  omega

private theorem flowCost_append3 (T : Network → ℕ) (L0 L1 L2 : List Network) :
    flowCost T (L0 ++ L1 ++ L2) = flowCost T L0 + flowCost T L1 + flowCost T L2 := by
  rw [flowCost_append, flowCost_append]

private theorem arcTotal_append3 (L0 L1 L2 : List Network) :
    arcTotal (L0 ++ L1 ++ L2) = arcTotal L0 + arcTotal L1 + arcTotal L2 := by
  rw [arcTotal_append, arcTotal_append]

private theorem callPre_U_length_le_n {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : inp.U.length ≤ G.n := by
  rw [← List.toFinset_card_of_nodup hpre.U_nodup]
  have hsub : inp.U.toFinset ⊆ Finset.range G.n := fun u hu =>
    Finset.mem_range.mpr (hpre.U_lt_n u (List.mem_toFinset.mp hu))
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Uniform per-call work unit constant for `addRec`, independent of `w`, `c'`, `Q`, `T`, `Df`. -/
def recWorkUnitCost (KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post : ℕ) : ℕ :=
  2 * (KEmp + KCat + KSetup + KDone + KMrg + KStep5 + KStep6Prep + KStep6Post + 260)

private theorem rec_step4_own_le {KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post u old new : ℕ}
    (hu : 1 ≤ u) :
    KEmp + KSetup * (u + old + new + 1) + KDone * (u + old + new + 1) + 140 ≤
      recWorkUnitCost KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post * (u + old + new) := by
  unfold recWorkUnitCost
  have h1 : u + old + new + 1 ≤ 2 * (u + old + new) := by omega
  have h2 : KSetup * (u + old + new + 1) ≤ KSetup * (2 * (u + old + new)) := Nat.mul_le_mul_left _ h1
  have h3 : KDone * (u + old + new + 1) ≤ KDone * (2 * (u + old + new)) := Nat.mul_le_mul_left _ h1
  nlinarith

private theorem rec_step5_own_le {KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post u old new : ℕ}
    (hu : 1 ≤ u) :
    KEmp + KSetup * (u + old + new + 1) + KMrg + KStep5 * (u + old + new + 1) + 180 ≤
      recWorkUnitCost KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post * (u + old + new) := by
  unfold recWorkUnitCost
  have h1 : u + old + new + 1 ≤ 2 * (u + old + new) := by omega
  have h2 : KSetup * (u + old + new + 1) ≤ KSetup * (2 * (u + old + new)) := Nat.mul_le_mul_left _ h1
  have h3 : KStep5 * (u + old + new + 1) ≤ KStep5 * (2 * (u + old + new)) := Nat.mul_le_mul_left _ h1
  nlinarith

private theorem rec_step6_own_le {KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post u old new : ℕ}
    (hu : 1 ≤ u) :
    KEmp + KSetup * (u + old + new + 1) + KMrg + KStep6Prep * (u + old + new + 1) + KStep6Post + 250 ≤
      recWorkUnitCost KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post * (u + old + new) := by
  unfold recWorkUnitCost
  have h1 : u + old + new + 1 ≤ 2 * (u + old + new) := by omega
  have h2 : KSetup * (u + old + new + 1) ≤ KSetup * (2 * (u + old + new)) := Nat.mul_le_mul_left _ h1
  have h3 : KStep6Prep * (u + old + new + 1) ≤ KStep6Prep * (2 * (u + old + new)) := Nat.mul_le_mul_left _ h1
  nlinarith

section RecProof

attribute [local irreducible] recGlobals edgeStore blocksAssn flagArray localNum edgeList
  recCallSpace recSetupSpace step2Space Star.starSpace callPotential

/-- **Recursive procedure theorem (`addRec_meets`)**: proves `addRecSpec` by well-founded
induction on `inp.U.length` (`meets_of_below`), with explicit word-size-independent potential
credits `callPotential cWork (3 * cWork) k t |U| |oldEdges| |newEdges|`, flow arcs bounded by
`callPotential 8 24 ...`, `CallExec` postcondition, and `(2 * |U| - 1) * recCallSpace` space. -/
theorem addRec_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program}
    {f pIsEmpty pConcat pSetup pDone pShouldMerge pStep5 pStep6Prep pStep6Post : ℕ}
    {KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post : ℕ}
    (hp_proc : p.procs[f]? = some (addRec f pIsEmpty pConcat pSetup pDone pShouldMerge
      pStep5 pStep6Prep pStep6Post))
    (hEmp : Meets w p pIsEmpty ((edgeListIsEmptySpec w).withCost fun _ _ => KEmp))
    (hCat : Meets w p pConcat (edgeListConcatSpec.withCost fun _ _ => KCat))
    (hSetup : Meets w p pSetup ((addRecSetupSpec w c' T Df).withCost fun x _ =>
      KSetup * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hDone : Meets w p pDone ((addRecDoneSpec w).withCost fun x _ =>
      KDone * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hMrg : Meets w p pShouldMerge ((testShouldMergeSpec w).withCost fun _ _ => KMrg))
    (hStep5 : Meets w p pStep5 ((step5Spec w).withCost fun x _ =>
      KStep5 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hStep6Prep : Meets w p pStep6Prep ((step6PreSpec w).withCost fun x _ =>
      KStep6Prep * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hStep6Post : Meets w p pStep6Post (step6PostSpec.withCost fun _ _ => KStep6Post)) :
    let cWork := recWorkUnitCost KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post
    Meets w p f ((addRecSpec w c' T Df).withCost fun x _ =>
      callPotential cWork (3 * cWork) x.env.k x.env.t
        x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card) := by
  intro cWork
  refine meets_of_below (fun x _ => x.inp.U.length) hp_proc fun N hN => ?_
  sep_enter x with hmeas hGvalid hn1 hk1 ht1 hpre holdFin hnewFin hsp hsq
  have hu1 : 1 ≤ x.inp.U.length := hpre.U_length_pos
  have hu_le : x.inp.U.length ≤ x.env.G.n := callPre_U_length_le_n hpre
  obtain ⟨h1, h2, hsq2, hu1_lt, htu_lt, h3m_lt, h2n2_lt, hsp1, hspSetup⟩ :=
    addRec_entry_arith hn1 hk1 ht1 hu1 hu_le hsp hsq
  sep_apply edgeList_nodup x.env.aNext x.env.G.m hOld x.oldE
  sep_apply edgeList_nodup x.env.aNext x.env.G.m hNew x.newE
  have hOldNd : x.oldE.Nodup := by assumption
  have hNewNd : x.newE.Nodup := by assumption
  have holdCard : x.inp.oldEdges.card = x.oldE.length := by
    rw [← holdFin, List.toFinset_card_of_nodup hOldNd]
  have hnewCard : x.inp.newEdges.card = x.newE.length := by
    rw [← hnewFin, List.toFinset_card_of_nodup hNewNd]
  have hleaf_work : cWork * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card) ≤
      callPotential cWork (3 * cWork) x.env.k x.env.t
        x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card :=
    callPotential_leaf le_rfl (by omega) hk1 ht1
  have hleaf_arc : 8 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card) ≤
      callPotential 8 24 x.env.k x.env.t
        x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card :=
    callPotential_leaf le_rfl (by omega) hk1 ht1
  sep_step from (x.env.aNext, x.env.G.m, x.newE)
  subst hemp
  sep_step
  · -- **Step 1 (`newE = []`)**: concatenate `hOld` into `hRet` and return `hp`.
    have hnewNil : x.newE = [] := by
      by_contra hne; simp [hne] at hcond
    have hnewEmpty : x.inp.newEdges = ∅ := by rw [← hnewFin, hnewNil]; simp
    sep_step -- peel seq_assoc
    sep_step from (x.env.G.m, ([] : List ℕ), x.oldE)
    have hexec1 : CallExec x.env.G x.env.k x.env.t x.st x.inp x.st x.oldE.toFinset 0 := by
      rw [holdFin]; exact .step1 hnewEmpty
    have hcre1 : KEmp + KCat + 60 ≤
        callPotential cWork (3 * cWork) x.env.k x.env.t
          x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card := by
      have hcw : KEmp + KCat + 60 ≤ cWork := by dsimp only [cWork]; unfold recWorkUnitCost; omega
      have hmul : cWork ≤ cWork * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card) :=
        Nat.le_mul_of_pos_right cWork (by omega)
      omega
    sep_step -- return hp
    rw [hnewNil]
    sep_exists uArr, hOld, hNew, hRet, hp, x.st, x.oldE, 0, ([] : List Network)
    · simp
    · simp [arcTotal]
  · -- **`newE ≠ []`**: run Steps 2–3 (`addRecSetup`), then branch to Step 4, Step 5, or Step 6.
    have hnewNe : x.newE ≠ [] := by
      intro hnil; simp [hnil] at hcond
    have hnewNonempty : x.inp.newEdges.Nonempty := by
      rcases List.exists_mem_of_ne_nil x.newE hnewNe with ⟨e, he⟩
      exact ⟨e, hnewFin ▸ List.mem_toFinset.mpr he⟩
    sep_step -- peel nop
    sep_apply recGlobals_eq x.env x.st
    sep_step from (⟨x.env, x.st, x.inp, x.oldE, x.newE⟩ : AddStep2Input)
    have hhp2_lo : hp + 4 + 6 * x.env.G.m ≤ hp2 := by assumption
    have hhp2_hi : hp2 ≤ hp + step2Space c' x.env.G.m := by assumption
    have hProp : PropColData out edgeMap col' := by assumption
    have hxNd : xList.Nodup := by assumption
    have hxFin : xList.toFinset = out.X := by assumption
    have hxNe : xList ≠ [] := by assumption
    have hxMem : ∀ b ∈ xList, b < x.env.G.n ∧ b ∈ x.st.blocks x.env.G := by assumption
    have hL0adm : ∀ N ∈ L, N.IsAdmissible := by assumption
    have hL0len : L.length ≤ 1 := by assumption
    have hL0arc : arcTotal L ≤ 8 * (x.oldE.length + x.newE.length) := by assumption
    rename' L => L0
    obtain ⟨h10_le, hrem10, hhp_le_work, hwork_le_rc, hwork_le_sp, hwork_lt, hpropCol_lt⟩ :=
      addRec_after_setup_arith hu1 hhp2_lo hhp2_hi hsp
    sep_apply free_split_block10 (a := hp2 + (2 * x.env.G.n + 2)) (rem := 2 ^ w - (hp2 + (2 * x.env.G.n + 2))) h10_le
    rw [hrem10]
    sep_step -- hM := mem[hp]
    sep_step -- hasMiss := mem[hp + 1]
    subst hhasMiss
    sep_step -- xLen := mem[hp2]
    sep_step -- xArr := hp2 + 1
    sep_step -- hEdgeMap := hp + 3 + 3 * m
    sep_step -- propCol := hEdgeMap + m
    sep_step -- hHdrs := hp2 + (2 * n + 2)
    sep_step -- hpWork := hHdrs + 10
    have hxCard : xList.length = out.X.card := by
      rw [← List.toFinset_card_of_nodup hxNd, hxFin]
    have hxLt : ∀ b ∈ xList, b < x.env.G.n := fun b hb => (hxMem b hb).1
    sep_step
    · -- **Step 4 (`hasMiss = 0`, so `missingEdges out = ∅`)**
      have hnoMiss : missingEdges out = ∅ := by
        by_contra hne; simp [hne] at hcond_1
      sep_step -- peel seq_assoc
      sep_step from (⟨x.env.G, x.env.k, x.st, x.inp, out, edgeMap, col', x.oldE, x.newE, xList⟩ :
        AddRecDoneInput)
      have hretFin : retE.toFinset = x.inp.oldEdges ∪ x.inp.newEdges := by assumption
      have hblk4 : (step4State out).blk = x.st.blk := rfl
      rw [← hblk4]
      sep_apply (recGlobals_eq x.env (step4State out)).symm
      have hexec4 : CallExec x.env.G x.env.k x.env.t x.st x.inp (step4State out) retE.toFinset 0 := by
        rw [hretFin]; exact .step4 hnewNonempty out hnoMiss
      have hL0arc_pot : arcTotal L0 ≤ callPotential 8 24 x.env.k x.env.t
          x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card := by omega
      have hcre4 : KEmp + KSetup * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
          KDone * (x.inp.U.length + x.oldE.length + x.newE.length + 1) + 140 ≤
          callPotential cWork (3 * cWork) x.env.k x.env.t
            x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card := by
        have h1' := rec_step4_own_le (KEmp := KEmp) (KCat := KCat) (KSetup := KSetup)
          (KDone := KDone) (KMrg := KMrg) (KStep5 := KStep5) (KStep6Prep := KStep6Prep)
          (KStep6Post := KStep6Post) (old := x.oldE.length) (new := x.newE.length) hu1
        calc _ ≤ cWork * (x.inp.U.length + x.oldE.length + x.newE.length) := h1'
          _ = cWork * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card) := by
                rw [holdCard, hnewCard]
          _ ≤ _ := hleaf_work
      sep_step -- return hpWork
      sep_exists uArr, hOld, hNew, hRet, hp, (step4State out), retE, 0, L0
      refine Assn.NoDebt.mul (Assn.noDebt_credits ?_) ?_
      · omega
      · exact (Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
          ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
            ((Assn.noDebt_list _ _).mul ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _))))))
    · -- **`hasMiss = 1` (`(missingEdges out).Nonempty`)**: test `shouldMerge`.
      have hMiss : (missingEdges out).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; simp [hemp] at hcond_1
      have hS5_args : xList.length = out.X.card := hxCard
      sep_step -- peel nop
      sep_step from (x.env.t, x.inp, out.X)
      subst hmrg
      sep_step
      · -- **Step 5 (`mrg = 1`, so `shouldMerge t inp out.X`)**
        have hMrgTrue : shouldMerge x.env.t x.inp out.X := by
          by_contra hnot; simp [hnot] at hcond_2
        sep_step -- peel seq_assoc
        sep_step from (⟨x.env.G, x.env.k, x.st, x.inp, out, edgeMap, col', x.oldE, x.newE, xList⟩ :
          Step5Input)
        have hrepX : rep ∈ out.X := by assumption
        have hretFin : retE.toFinset = step5Ret out := by assumption
        sep_apply (recGlobals_eq x.env (step5State out rep)).symm
        have hexec5 : CallExec x.env.G x.env.k x.env.t x.st x.inp (step5State out rep)
            retE.toFinset (step5Unfilled x.env.k x.inp) := by
          rw [hretFin]; exact .step5 hnewNonempty out hMiss hMrgTrue rep hrepX
        have hL0arc_pot : arcTotal L0 ≤ callPotential 8 24 x.env.k x.env.t
            x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card := by omega
        have hcre5 : KEmp + KSetup * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
            KMrg + KStep5 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1) + 180 ≤
            callPotential cWork (3 * cWork) x.env.k x.env.t
              x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card := by
          have h1' := rec_step5_own_le (KEmp := KEmp) (KCat := KCat) (KSetup := KSetup)
            (KDone := KDone) (KMrg := KMrg) (KStep5 := KStep5) (KStep6Prep := KStep6Prep)
            (KStep6Post := KStep6Post) (old := x.oldE.length) (new := x.newE.length) hu1
          rw [holdCard, hnewCard] at hleaf_work ⊢
          exact le_trans h1' hleaf_work
        sep_step -- return hpWork
        sep_exists uArr, hOld, hNew, hRet, hp, (step5State out rep), retE,
          (step5Unfilled x.env.k x.inp), L0
        refine Assn.NoDebt.mul (Assn.noDebt_credits ?_) ?_
        · omega
        · exact (Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
            ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
              ((Assn.noDebt_list _ _).mul ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _))))))
      · -- **Step 6 (`mrg = 0`, so `¬ shouldMerge t inp out.X`)**: divide and make two recursive calls.
        have hDiv : ¬ shouldMerge x.env.t x.inp out.X := by
          intro hm; simp [hm] at hcond_2
        have hU2 : 2 ≤ x.inp.U.length := by
          have hne1 : x.inp.U.length ≠ 1 := fun h => hDiv (Or.inl h); omega
        have hX_le : out.X.card ≤ x.env.t * x.inp.U.length := by
          have hnot : ¬ x.env.t * x.inp.U.length < out.X.card := fun h => hDiv (Or.inr h); omega
        sep_step -- peel nop
        sep_step from (⟨x.env.G, x.env.k, x.st, x.inp, out, edgeMap, col', x.oldE, x.newE, xList⟩ :
          Step6PreInput)
        have hmid_eq : mid = (x.inp.U.length + 1) / 2 := by assumption
        have hold1Fin : old1.toFinset = (step6Child1Input x.env.G x.st x.inp out.X).oldEdges := by assumption
        have hnew1Fin : new1.toFinset = (step6Child1Input x.env.G x.st x.inp out.X).newEdges := by assumption
        have hnew2Fin : new2.toFinset = x.inp.newEdges.filter (fun j =>
            edgeInsideBlocks x.env.G x.st.blk out.X j ∧
            edgeMeetsBlocks x.env.G x.st.blk (secondHalf x.inp.U).toFinset j) := by assumption
        have houtFin : outList.toFinset = outsideEdges x.env.G x.st x.inp out.X := by assumption
        sep_apply (recGlobals_eq x.env (step6PreState out)).symm
        -- Prepare Child 1 call (`step6Child1Input`)
        let c1 := step6Child1Input x.env.G x.st x.inp out.X
        have hpre1 : CallPre x.env.G x.env.k (step6PreState out) c1 :=
          step6_child1_pre hGvalid hpre out hU2
        have hc1_len : c1.U.length = (x.inp.U.length + 1) / 2 := by
          dsimp only [c1, step6Child1Input, firstHalf]; rw [List.length_take]; omega
        have hc1_lt_N : c1.U.length < N := by omega
        obtain ⟨hc1_fit, hc12_fit⟩ := addRec_child1_space hU2 hwork_le_rc hsp
        have hc1_sp : hp2 + (2 * x.env.G.n + 2) + 10 +
            (2 * c1.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m ≤ 2 ^ w := by
          rw [hc1_len]; exact hc1_fit
        have hHdrs2_lt : hp2 + (2 * x.env.G.n + 2) + 2 < 2 ^ w := by omega
        have hHdrs6_lt : hp2 + (2 * x.env.G.n + 2) + 6 < 2 ^ w := by omega
        sep_step from (⟨x.env, step6PreState out, c1, old1, new1⟩ : AddRecInput)
        have hhpC1_lo : hp2 + (2 * x.env.G.n + 2) + 10 ≤ hpC1 := by omega
        have hhpC1_hi : hpC1 ≤ hp2 + (2 * x.env.G.n + 2) + 10 +
            (2 * c1.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m := by omega
        have hexec1 : CallExec x.env.G x.env.k x.env.t (step6PreState out) c1 st' retList.toFinset unfilled := by
          assumption
        have hL1adm : ∀ N ∈ L, N.IsAdmissible := by assumption
        have hL1arc : arcTotal L ≤ callPotential 8 24 x.env.k x.env.t
            c1.U.length c1.oldEdges.card c1.newEdges.card := by assumption
        rename' st' => st1
        rename' retList => ret1
        rename' unfilled => unfilled1
        rename' L => L1
        -- Apply `lemma_4_3` to Child 1 and prepare Child 2 call (`step6Child2Input`)
        have hpost1 : CallPost x.env.G x.env.k x.env.t (step6PreState out) c1 st1 ret1.toFinset unfilled1 :=
          lemma_4_3 hGvalid hk1 ht1 hpre1 hexec1
        let c2 := step6Child2Input x.env.G x.st st1 x.inp out.X ret1.toFinset
        have hpre2 : CallPre x.env.G x.env.k st1 c2 :=
          step6_child2_pre hGvalid hpre out hU2 hpost1
        have hc2_len : c2.U.length = x.inp.U.length - mid := by
          dsimp only [c2, step6Child2Input, secondHalf]; rw [List.length_drop, hmid_eq]
        have hc2_len2 : c2.U.length = x.inp.U.length / 2 := by omega
        have hc2_lt_N : c2.U.length < N := by omega
        have hc2_sp : hpC1 + (2 * c2.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m ≤ 2 ^ w := by
          rw [hc2_len2]; rw [hc1_len] at hhpC1_hi; omega
        have h2nd_pos : 0 < (secondHalf x.inp.U).length := by
          unfold secondHalf; rw [List.length_drop]; omega
        have hHdrs4_lt : hp2 + (2 * x.env.G.n + 2) + 4 < 2 ^ w := by omega
        have hHdrs8_lt : hp2 + (2 * x.env.G.n + 2) + 8 < 2 ^ w := by omega
        sep_step from (⟨x.env, st1, c2, ret1, new2⟩ : AddRecInput)
        have hhpC2_lo : hpC1 ≤ hpC2 := by assumption
        have hhpC2_hi : hpC2 ≤ hpC1 + (2 * c2.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m := by
          assumption
        have hexec2 : CallExec x.env.G x.env.k x.env.t st1 c2 st' retList.toFinset unfilled := by
          assumption
        have hL2adm : ∀ N ∈ L, N.IsAdmissible := by assumption
        have hL2arc : arcTotal L ≤ callPotential 8 24 x.env.k x.env.t
            c2.U.length c2.oldEdges.card c2.newEdges.card := by assumption
        rename' st' => st2
        rename' retList => ret2
        rename' unfilled => unfilled2
        rename' L => L2
        -- Step 6 post: concatenate `ret2` onto `outList` at `hRet`
        sep_step from (⟨x.env.G, x.st, x.inp, out.X, outList, ret2⟩ : Step6PostInput)
        have hretFinal : retList.toFinset = step6Ret x.env.G x.st x.inp out.X ret2.toFinset := by
          assumption
        sep_apply list_join_halves (a := uArr) hU2
        -- Combine CallExec, space, flow networks, arcs, and potential credits!
        have hexec6 : CallExec x.env.G x.env.k x.env.t x.st x.inp st2 retList.toFinset
            (unfilled1 + unfilled2) := by
          rw [hretFinal]
          exact .step6 hnewNonempty out hMiss hDiv hexec1 hexec2
        have hhpC2_le_top : hpC2 ≤ hp + (2 * x.inp.U.length - 1) * recCallSpace c' x.env.G.n x.env.G.m := by
          rw [hc1_len] at hhpC1_hi; rw [hc2_len2] at hhpC2_hi; omega
        have hhp_le_C2 : hp ≤ hpC2 := by omega
        have hLadm_all : ∀ N ∈ L0 ++ L1 ++ L2, N.IsAdmissible := by
          intro N hN
          simp only [List.mem_append] at hN
          rcases hN with (h | h) | h
          · exact hL0adm N h
          · exact hL1adm N h
          · exact hL2adm N h
        have harc_pot := callPotential_step6 hGvalid hpre out (a := 8) (b := 24) (c := 8)
          le_rfl (by omega) hk1 ht1 hU2 hX_le hpost1.refines
          hpost1.ret_lt_m hpost1.ret_colored hpost1.ret_inside hpost1.ret_between hpost1.ret_forest
        have hLarc_all : arcTotal (L0 ++ L1 ++ L2) ≤ callPotential 8 24 x.env.k x.env.t
            x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card := by
          rw [arcTotal_append3]
          dsimp only [c1, c2] at hL1arc hL2arc harc_pot
          have hown_arc : arcTotal L0 ≤ 8 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card) := by
            omega
          omega
        have hwork_pot := callPotential_step6 hGvalid hpre out (a := cWork) (b := 3 * cWork) (c := cWork)
          le_rfl (by omega) hk1 ht1 hU2 hX_le hpost1.refines
          hpost1.ret_lt_m hpost1.ret_colored hpost1.ret_inside hpost1.ret_between hpost1.ret_forest
        have hown_work :
            KEmp + KSetup * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
            KMrg + KStep6Prep * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1) +
            KStep6Post + 250 ≤
            cWork * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card) := by
          have h1' := rec_step6_own_le (KEmp := KEmp) (KCat := KCat) (KSetup := KSetup)
            (KDone := KDone) (KMrg := KMrg) (KStep5 := KStep5) (KStep6Prep := KStep6Prep)
            (KStep6Post := KStep6Post) (old := x.oldE.length) (new := x.newE.length) hu1
          rw [holdCard, hnewCard]
          exact h1'
        have hflow_all : Df * flowCost T (L0 ++ L1 ++ L2) =
            Df * flowCost T L0 + Df * flowCost T L1 + Df * flowCost T L2 := by
          rw [flowCost_append3]; ring
        sep_step -- return hpC2
        sep_exists uArr, hOld, hNew, hRet, hp, st2, retList, (unfilled1 + unfilled2), (L0 ++ L1 ++ L2)
        dsimp only [c1, c2] at hwork_pot ⊢
        omega

end RecProof

/-! ### Module bundling `addRec` -/

def recMod : Module String :=
  ⟨[("add_rec", fun idx =>
      addRec (idx "add_rec") (idx "edgeListIsEmpty") (idx "edgeListConcat")
        (idx "add_recSetup") (idx "add_recDone") (idx "testShouldMerge")
        (idx "step5") (idx "step6Pre") (idx "step6Post"))]⟩

theorem recMod_noRand : recMod.NoRand := by wram_no_rand

theorem recMod_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program} {idx : String → ℕ}
    {KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post : ℕ}
    (hp : recMod.Placed p idx)
    (hEmp : Meets w p (idx "edgeListIsEmpty") ((edgeListIsEmptySpec w).withCost fun _ _ => KEmp))
    (hCat : Meets w p (idx "edgeListConcat") (edgeListConcatSpec.withCost fun _ _ => KCat))
    (hSetup : Meets w p (idx "add_recSetup") ((addRecSetupSpec w c' T Df).withCost fun x _ =>
      KSetup * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hDone : Meets w p (idx "add_recDone") ((addRecDoneSpec w).withCost fun x _ =>
      KDone * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hMrg : Meets w p (idx "testShouldMerge") ((testShouldMergeSpec w).withCost fun _ _ => KMrg))
    (hStep5 : Meets w p (idx "step5") ((step5Spec w).withCost fun x _ =>
      KStep5 * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hStep6Prep : Meets w p (idx "step6Pre") ((step6PreSpec w).withCost fun x _ =>
      KStep6Prep * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)))
    (hStep6Post : Meets w p (idx "step6Post") (step6PostSpec.withCost fun _ _ => KStep6Post)) :
    let cWork := recWorkUnitCost KEmp KCat KSetup KDone KMrg KStep5 KStep6Prep KStep6Post
    Meets w p (idx "add_rec") ((addRecSpec w c' T Df).withCost fun x _ =>
      callPotential cWork (3 * cWork) x.env.k x.env.t
        x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card) :=
  addRec_meets
    (hp.get (n := "add_rec")
      (b := fun idx => addRec (idx "add_rec") (idx "edgeListIsEmpty") (idx "edgeListConcat")
        (idx "add_recSetup") (idx "add_recDone") (idx "testShouldMerge")
        (idx "step5") (idx "step6Pre") (idx "step6Post"))
      (by simp [recMod]))
    hEmp hCat hSetup hDone hMrg hStep5 hStep6Prep hStep6Post

end Arboricity.Add
