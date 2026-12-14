module

public import Arboricity.Choose.ProgAdjustLoopInit
public import Arboricity.Choose.ProgAdjustLoopStep
public import Arboricity.Choose.ProgAdjustLoopRecon
public import Arboricity.Choose.ProgReduceFormH
public import WordRAM.Link

/-!
# Algorithm 3 (`AdjustWeights`): full `O(m + n k)` WordRAM procedure and module

This file composes the initialization (`ProgAdjustLoopInit`), main while loop
(`ProgAdjustLoopStep`), and reconnection/unbiasing (`ProgAdjustLoopRecon`) into the complete
WordRAM procedure `adjustWeights` implementing Algorithm 3 (Section 5.3, Lemma 5.11)
against the shared specification `adjustWeightsSpec` (`Arboricity/Choose/ProgReduceFormH.lean`):

* **Input**: `(par, chCnt, degH)` satisfying `ProgColorRooting G c k par chCnt degH`, biased
  initial weights `progEncodeWeights (2 * k * t) (progInitWeightsZ G.n k t degH)`, output buffers
  `jEdgesAddr` (`2 * k * n` words) and `jColorsAddr` (`k * n` words), and scratch space
  `scratchAddr` (`adjustScratchSpace G.n k = k * G.n + 3 * G.n` words).
* **Output**: a terminal execution `AdjustSteps G k c (adjustInitState G k c t) steps s` with
  `IsTerminal G s` (so `lemma_5_11` and `isReduceAnswer_of_progAdjustChooseOutput` apply),
  reconnected parents `par'` satisfying `ProgReconnectedPar G k c s par'`, reconnected graph
  `(jEdgesAddr, jColorsAddr)` matching `progReconnectedGraph G.n k par'` and
  `progReconnectedColor G.n`, and unbiased nonnegative weights `W_out` at `wAddr` with
  `∀ v < G.n + 1, s.w v = W_out[v] / (k * t)`.
* **Running time**: `adjustWeightsCost G.n k ≤ 650 * (G.m + k * G.n + 1)` with numeral constant
  independent of word size `w` (`adjustWeights_meets`, `adjustWeights_meets_linear`).
* **Module**: `adjustWeightsMod : Module String` with `adjustWeightsMod_meets` and
  `adjustWeightsMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-- Complete Algorithm 3 (`AdjustWeights`): initializes leaf and negative-weight stacks, runs the
weight-adjustment loop, reconnects isolated vertices to `r = n` emitting `(eJ, cJ)`, and unbiases
the final weights `W_out` in place. -/
wram_def adjustWeights (buildLeafP buildNegP whileP reconP unbiasP : ℕ)
    (parA, chA, wA, eJA, cJA, scratchA, n, k, t) {
  kn := k * n
  lsA := scratchA
  llA := scratchA + kn
  nsA := llA + n
  bias := (k + k) * t
  z := buildLeafP(chA, lsA, llA, n, k)
  negTop := buildNegP(wA, nsA, n, bias)
  z := whileP(wA, parA, chA, lsA, llA, nsA, negTop, n, k, t, bias)
  z := reconP(parA, eJA, cJA, n, k)
  z := unbiasP(wA, n, bias)
  return 0
}

/-- Explicit cost of `adjustWeights` on `(n, k)`: `O(k n + 1)`. -/
def adjustWeightsCost (n k : ℕ) : ℕ :=
  adjustBuildLeafCost n k + adjustBuildNegCost n + adjustWhileLoopCost n k +
    adjustReconnectAllCost n k + adjustUnbiasWeightsCost n + 80

private lemma split_scratch_free (a n k : ℕ) :
    Assn.free a (adjustScratchSpace n k) =
      Assn.free a (k * n) * Assn.free (a + k * n) n *
        Assn.free (a + k * n + n) n * Assn.free (a + k * n + n + n) n := by
  unfold adjustScratchSpace
  have h3 : k * n + 3 * n = (k * n) + (n + (n + n)) := by omega
  rw [h3, Assn.free_add' a (k * n), Assn.free_add' (a + k * n) n,
    Assn.free_add' (a + k * n + n) n, mul_assoc, mul_assoc]

private lemma adjust_all_word_bounds {n m k t w : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hbig : 3 * t * (m + k * n + 2 * k) + 10 < 2 ^ w) :
    2 * (k * n) + 2 < 2 ^ w ∧
    k * n + 2 < 2 ^ w ∧
    n + 2 < 2 ^ w ∧
    k + k < 2 ^ w ∧
    2 * k * t < 2 ^ w ∧
    t < 2 ^ w := by
  have hkn : k * n ≤ t * (m + k * n + 2 * k) :=
    (show k * n ≤ m + k * n + 2 * k by omega).trans (Nat.le_mul_of_pos_left _ ht)
  have h2kn : 2 * (k * n) ≤ 2 * (t * (m + k * n + 2 * k)) := Nat.mul_le_mul_left 2 hkn
  have h3kn : 3 * t * (m + k * n + 2 * k) = 3 * (t * (m + k * n + 2 * k)) := by ring
  have hn_le : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have hk_le : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  have h2kt : 2 * k * t ≤ t * (m + k * n + 2 * k) := by
    have : t * (m + k * n + 2 * k) = t * (m + k * n) + 2 * k * t := by ring
    omega
  have ht_le : t ≤ 2 * k * t := by
    have : 1 ≤ 2 * k := by omega
    simpa using Nat.mul_le_mul_right t this
  omega

/-- **Algorithm 3 (`AdjustWeights`, Lemma 5.11)**: `adjustWeights` meets `adjustWeightsSpec` with
explicit `O(k n + 1)` cost `adjustWeightsCost`. -/
theorem adjustWeights_meets {w : ℕ} {p : Program}
    {f buildLeafP buildNegP whileP reconP unbiasP : ℕ}
    (hproc : p.procs[f]? = some (adjustWeights buildLeafP buildNegP whileP reconP unbiasP))
    (hleaf : Meets w p buildLeafP ((adjustBuildLeafSpec w).withCost fun x _ => adjustBuildLeafCost x.n x.k))
    (hneg : Meets w p buildNegP ((adjustBuildNegSpec w).withCost fun x _ => adjustBuildNegCost x.n))
    (hwhile : Meets w p whileP ((adjustWhileLoopSpec w).withCost fun x _ => adjustWhileLoopCost x.G.n x.k))
    (hrecon : Meets w p reconP ((adjustReconnectAllSpec w).withCost fun x _ => adjustReconnectAllCost x.n x.k))
    (hunbias : Meets w p unbiasP ((adjustUnbiasWeightsSpec w).withCost fun x _ => adjustUnbiasWeightsCost x.1)) :
    Meets w p f ((adjustWeightsSpec w).withCost fun x _ => adjustWeightsCost x.G.n x.k) := by
  sep_enter x with hG hk ht htn hpart hR hscr hbig
  have hn : 1 ≤ x.G.n := by omega
  have ⟨h2kn_w, hkn_w, hn_w, h2k_w, hbias_w, ht_w⟩ := adjust_all_word_bounds hk ht hn hbig
  have hleafLen_w : scratchAddr + x.k * x.G.n < 2 ^ w := by
    unfold adjustScratchSpace at hscr; omega
  have hnegStk_w : scratchAddr + x.k * x.G.n + x.G.n < 2 ^ w := by
    unfold adjustScratchSpace at hscr; omega
  have hbias_eq : (x.k + x.k) * x.t = 2 * x.k * x.t := by ring
  have hm0 := adjustArraysMatch_init hG hk ht hpart hR
  sep_apply split_scratch_free scratchAddr x.G.n x.k
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hbias_eq] at hbias
  subst hbias
  -- Step 1: build leaf stacks
  have hch0_len : x.chCnt.length = x.k * x.G.n := hR.chCnt_len
  have hpar0_le : ∀ ci < x.k, ∀ u < x.G.n, x.par.getD (ci * x.G.n + u) (x.G.n + 1) ≤ x.G.n :=
    hR.par_le
  sep_step from (⟨x.G.n, x.k, x.par, x.chCnt⟩ : LeafAllArgs) with hL0
  -- Step 2: build negative-weight stack
  have hW0_len : (progEncodeWeights (2 * x.k * x.t) (progInitWeightsZ x.G.n x.k x.t x.degH)).length = x.G.n + 1 :=
    hm0.W_len
  sep_step from (⟨x.G.n, 2 * x.k * x.t, progEncodeWeights (2 * x.k * x.t) (progInitWeightsZ x.G.n x.k x.t x.degH)⟩ : NegBuildArgs)
    with hN0
  -- Step 3: run the while loop
  have hloop0 : AdjustLoopInv x.G x.k x.t x.c 0 (adjustInitState x.G x.k x.c x.t)
      x.par x.chCnt (progEncodeWeights (2 * x.k * x.t) (progInitWeightsZ x.G.n x.k x.t x.degH))
      leafStk leafLen negStk negTop :=
    ⟨.refl, hm0, hL0, hN0⟩
  sep_step from (⟨x.G, x.k, x.t, x.c, 0, adjustInitState x.G x.k x.c x.t,
      x.par, x.chCnt, progEncodeWeights (2 * x.k * x.t) (progInitWeightsZ x.G.n x.k x.t x.degH),
      leafStk, leafLen, negStk, negTop⟩ : AdjustStepArgs)
    with _ hsteps_end hterm hm_end
  -- Step 4: reconnect isolated vertices to `r = G.n` and emit `(eJ, cJ)`
  have hpar_end_len : par'.length = x.k * x.G.n := hm_end.par_len
  have hpar_end_le : ∀ ci < x.k, ∀ u < x.G.n, par'.getD (ci * x.G.n + u) (x.G.n + 1) ≤ x.G.n + 1 := by
    intro ci hci u hu
    rw [hm_end.par_eq ci hci u hu]
    split_ifs
    · have := parentH_lt hG hpart (i := ci + 1) (by omega) (by omega) hu; omega
    · omega
  sep_step from (⟨x.G.n, x.k, par'⟩ : ReconAllArgs)
  -- Step 5: unbias final weights `W_enc' - 2 * k * t`
  have hW_end_len : W_enc'.length = x.G.n + 1 := hm_end.W_len
  sep_step from (x.G.n, 2 * x.k * x.t, W_enc')
  -- Verify postcondition properties of `progReconnectPar` and `W_out`
  set par_rec := progReconnectPar x.G.n par'
  set W_out := W_enc'.map (· - 2 * x.k * x.t)
  have hpar_rec : ProgReconnectedPar x.G x.k x.c s' par_rec := by
    refine ⟨by simp [par_rec, progReconnectPar, hpar_end_len], ?_⟩
    intro ci hci v hv
    have hslot : ci * x.G.n + v < par'.length := by rw [hpar_end_len]; exact slot_lt_mul hci hv
    dsimp only [par_rec]
    rw [List.getD_eq_getElem _ _ (by simp [progReconnectPar, hslot])]
    simp only [progReconnectPar, List.getElem_map]
    have hget : par'[ci * x.G.n + v]'hslot = par'.getD (ci * x.G.n + v) (x.G.n + 1) :=
      (List.getD_eq_getElem par' (x.G.n + 1) hslot).symm
    rw [hget, hm_end.par_eq ci hci v hv]
    split_ifs with hact hp
    · have := parentH_lt hG hpart (i := ci + 1) (by omega) (by omega) hv; omega
    · rfl
    · rfl
    · omega
  have hW_out_len : W_out.length = x.G.n + 1 := by simp [W_out, hW_end_len]
  have hW_out_eq : ∀ v < x.G.n + 1, s'.w v = (W_out.getD v 0 : ℚ) / ((x.k * x.t : ℕ) : ℚ) := by
    intro v hv
    have hge : 2 * x.k * x.t ≤ W_enc'.getD v 0 := by
      have hw := hm_end.W_eq v hv
      have h0 : 0 ≤ s'.w v := hterm v (by omega)
      have hkt : (0 : ℚ) ≤ (x.k : ℚ) * x.t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnonneg : (0 : ℚ) ≤ (W_enc'.getD v 0 : ℤ) - ((2 * x.k * x.t : ℕ) : ℤ) := by
        rw [hw]; exact mul_nonneg hkt h0
      have h_int : (0 : ℤ) ≤ (W_enc'.getD v 0 : ℤ) - ((2 * x.k * x.t : ℕ) : ℤ) := by exact_mod_cast hnonneg
      omega
    have hget : W_out.getD v 0 = W_enc'.getD v 0 - 2 * x.k * x.t := by
      dsimp only [W_out]
      rw [List.getD_eq_getElem _ _ (by simp [hW_end_len]; omega),
          List.getElem_map, ← List.getD_eq_getElem W_enc' 0 (by omega)]
    rw [hget]
    have hw := hm_end.W_eq v hv
    have hkt_ne : ((x.k * x.t : ℕ) : ℚ) ≠ 0 := by
      have : 0 < x.k * x.t := Nat.mul_pos hk ht
      exact_mod_cast (by omega : x.k * x.t ≠ 0)
    rw [eq_div_iff hkt_ne, Nat.cast_sub hge]
    push_cast at hw ⊢
    linarith
  sep_step
  sep_exists parAddr, chCntAddr, wAddr, jEdgesAddr, jColorsAddr, scratchAddr,
    steps', s', par_rec, W_out
  unfold adjustWeightsCost
  omega

private theorem adjustWeightsSpec_pre_pos (w : ℕ) (x : ProgAdjustArgs) (args : List ℕ) :
    (adjustWeightsSpec w).pre x args ≤ ⌜1 ≤ x.k ∧ 1 ≤ x.G.n⌝ * ⊤ := by
  simp only [adjustWeightsSpec]
  refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun _ => iSup_le fun _ => ?_
  simp only [mul_assoc, Assn.pure_mul_le]
  intro h
  exact Assn.le_pure_mul ⟨h.2.2.1, by omega⟩ le_top

/-- Uniform (word-size-independent) linear upper bound on `adjustWeightsCost`:
`adjustWeightsCost x.G.n x.k ≤ 650 * (x.G.m + x.k * x.G.n + 1)` whenever `1 ≤ x.k` and `1 ≤ x.G.n`. -/
theorem adjustWeightsCost_le_linear (x : ProgAdjustArgs) (hk : 1 ≤ x.k) (hn : 1 ≤ x.G.n) :
    adjustWeightsCost x.G.n x.k ≤ 650 * (x.G.m + x.k * x.G.n + 1) := by
  have hk_le : x.k ≤ x.k * x.G.n := Nat.le_mul_of_pos_right x.k hn
  have hn_le : x.G.n ≤ x.k * x.G.n := Nat.le_mul_of_pos_left x.G.n hk
  simp only [adjustWeightsCost, adjustBuildLeafCost, adjustBuildNegCost,
    adjustWhileLoopCost, adjustReconnectAllCost, adjustUnbiasWeightsCost]
  have h1 : (50 * x.k + 65) * x.G.n = 50 * (x.k * x.G.n) + 65 * x.G.n := by ring
  have h2 : (75 * x.G.n + 55) * x.k = 75 * (x.k * x.G.n) + 55 * x.k := by ring
  omega

/-- **Algorithm 3 (`AdjustWeights`, Lemma 5.11)**: `adjustWeights` meets `adjustWeightsSpec` in
`650 * (m + k * n + 1)` time, with constant independent of word size `w`. -/
theorem adjustWeights_meets_linear {w : ℕ} {p : Program}
    {f buildLeafP buildNegP whileP reconP unbiasP : ℕ}
    (hproc : p.procs[f]? = some (adjustWeights buildLeafP buildNegP whileP reconP unbiasP))
    (hleaf : Meets w p buildLeafP ((adjustBuildLeafSpec w).withCost fun x _ => adjustBuildLeafCost x.n x.k))
    (hneg : Meets w p buildNegP ((adjustBuildNegSpec w).withCost fun x _ => adjustBuildNegCost x.n))
    (hwhile : Meets w p whileP ((adjustWhileLoopSpec w).withCost fun x _ => adjustWhileLoopCost x.G.n x.k))
    (hrecon : Meets w p reconP ((adjustReconnectAllSpec w).withCost fun x _ => adjustReconnectAllCost x.n x.k))
    (hunbias : Meets w p unbiasP ((adjustUnbiasWeightsSpec w).withCost fun x _ => adjustUnbiasWeightsCost x.1)) :
    Meets w p f ((adjustWeightsSpec w).withCost fun x _ => 650 * (x.G.m + x.k * x.G.n + 1)) :=
  (adjustWeights_meets hproc hleaf hneg hwhile hrecon hunbias).withCost_mono_on
    (adjustWeightsSpec_pre_pos w) fun x _ hx => adjustWeightsCost_le_linear x hx.1 hx.2

/-! ### Self-contained `Module` for Algorithm 3 (`AdjustWeights`) -/

/-- Module containing all procedures of Algorithm 3 (`AdjustWeights`), exposing `"adjustWeights"`. -/
def adjustWeightsMod : Module String :=
  ⟨[("adjustBuildLeafOne", fun _ => adjustBuildLeafOne),
    ("adjustBuildLeaf", fun idx => adjustBuildLeaf (idx "adjustBuildLeafOne")),
    ("adjustBuildNeg", fun _ => adjustBuildNeg),
    ("adjustUpdateParentNeg", fun _ => adjustUpdateParentNeg),
    ("adjustUpdateParentLeaf", fun _ => adjustUpdateParentLeaf),
    ("adjustOneStep", fun idx => adjustOneStep (idx "adjustUpdateParentNeg") (idx "adjustUpdateParentLeaf")),
    ("adjustWhileLoop", fun idx => adjustWhileLoop (idx "adjustOneStep")),
    ("adjustReconnectOne", fun _ => adjustReconnectOne),
    ("adjustReconnectAll", fun idx => adjustReconnectAll (idx "adjustReconnectOne")),
    ("adjustUnbiasWeights", fun _ => adjustUnbiasWeights),
    ("adjustWeights", fun idx => adjustWeights
      (idx "adjustBuildLeaf") (idx "adjustBuildNeg") (idx "adjustWhileLoop")
      (idx "adjustReconnectAll") (idx "adjustUnbiasWeights"))]⟩

/-- Placing `adjustWeightsMod` provides `"adjustWeights"` meeting `adjustWeightsSpec` in both
`adjustWeightsCost` and the uniform `650 * (m + k * n + 1)` time bound. -/
theorem adjustWeightsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : adjustWeightsMod.Placed p idx) :
    Meets w p (idx "adjustWeights")
      ((adjustWeightsSpec w).withCost fun x _ => adjustWeightsCost x.G.n x.k) ∧
    Meets w p (idx "adjustWeights")
      ((adjustWeightsSpec w).withCost fun x _ => 650 * (x.G.m + x.k * x.G.n + 1)) := by
  have h1 := hm.get (n := "adjustBuildLeafOne") (b := fun _ => adjustBuildLeafOne) (by simp [adjustWeightsMod])
  have h2 := hm.get (n := "adjustBuildLeaf") (b := fun idx => adjustBuildLeaf (idx "adjustBuildLeafOne")) (by simp [adjustWeightsMod])
  have h3 := hm.get (n := "adjustBuildNeg") (b := fun _ => adjustBuildNeg) (by simp [adjustWeightsMod])
  have h4 := hm.get (n := "adjustUpdateParentNeg") (b := fun _ => adjustUpdateParentNeg) (by simp [adjustWeightsMod])
  have h5 := hm.get (n := "adjustUpdateParentLeaf") (b := fun _ => adjustUpdateParentLeaf) (by simp [adjustWeightsMod])
  have h6 := hm.get (n := "adjustOneStep") (b := fun idx => adjustOneStep (idx "adjustUpdateParentNeg") (idx "adjustUpdateParentLeaf")) (by simp [adjustWeightsMod])
  have h7 := hm.get (n := "adjustWhileLoop") (b := fun idx => adjustWhileLoop (idx "adjustOneStep")) (by simp [adjustWeightsMod])
  have h8 := hm.get (n := "adjustReconnectOne") (b := fun _ => adjustReconnectOne) (by simp [adjustWeightsMod])
  have h9 := hm.get (n := "adjustReconnectAll") (b := fun idx => adjustReconnectAll (idx "adjustReconnectOne")) (by simp [adjustWeightsMod])
  have h10 := hm.get (n := "adjustUnbiasWeights") (b := fun _ => adjustUnbiasWeights) (by simp [adjustWeightsMod])
  have h11 := hm.get (n := "adjustWeights") (b := fun idx => adjustWeights
      (idx "adjustBuildLeaf") (idx "adjustBuildNeg") (idx "adjustWhileLoop")
      (idx "adjustReconnectAll") (idx "adjustUnbiasWeights")) (by simp [adjustWeightsMod])
  have m1 := adjustBuildLeafOne_meets (w := w) h1
  have m2 := adjustBuildLeaf_meets h2 m1
  have m3 := adjustBuildNeg_meets (w := w) h3
  have m4 := adjustUpdateParentNeg_meets (w := w) h4
  have m5 := adjustUpdateParentLeaf_meets (w := w) h5
  have m6 := adjustOneStep_meets h6 m4 m5
  have m7 := adjustWhileLoop_meets h7 m6
  have m8 := adjustReconnectOne_meets (w := w) h8
  have m9 := adjustReconnectAll_meets h9 m8
  have m10 := adjustUnbiasWeights_meets (w := w) h10
  exact ⟨adjustWeights_meets h11 m2 m3 m7 m9 m10,
    adjustWeights_meets_linear h11 m2 m3 m7 m9 m10⟩

/-- Every procedure in `adjustWeightsMod` is deterministic (`NoRand`). -/
theorem adjustWeightsMod_noRand : adjustWeightsMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [adjustWeightsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;>
    simp [adjustBuildLeafOne, adjustBuildLeaf, adjustBuildNeg, adjustUpdateParentNeg,
      adjustUpdateParentLeaf, adjustOneStep, adjustWhileLoop, adjustReconnectOne,
      adjustReconnectAll, adjustUnbiasWeights, adjustWeights, forRange, forUp, Stmt.NoRand]

end Arboricity.Choose
