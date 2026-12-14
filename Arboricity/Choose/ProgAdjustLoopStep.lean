module

public import Arboricity.Choose.ProgAdjustLoopStepMath
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec

/-!
# The `AdjustWeights` while loop in `O(n k)` time (Algorithm 3, lines 3–9)

This file implements and verifies the constant-time iteration and `O(n k)` main loop of Algorithm 3
(`AdjustWeights`, Section 5.3, proof of Lemma 5.11):

* `adjustUpdateParentNeg`: subtracts `delta` from `W_enc[y]` and, if `y < n` crosses from
  nonnegative (`≥ bias`) to negative (`< bias`), pushes `y` onto `negStk`. Constant time.
* `adjustUpdateParentLeaf`: if `y < n`, decrements `chCnt[ci * n + y]` and, if it reaches `0`,
  pushes `ci` onto `leafStk[y]`. Constant time.
* `adjustOneStep`: straight-line (branchless) single iteration of the loop that peeks `v` from
  `negStk`, pops a leaf color `ci` from `leafStk[v]`, removes parent edge `vy`, transfers
  `delta = min(t, bias - W_enc[v])` from `y` to `v`, pops `v` if its weight reaches `0`, and calls
  `adjustUpdateParentNeg` and `adjustUpdateParentLeaf`. Advances `AdjustSteps` by one `AdjustStep`
  in constant time.
* `adjustWhileLoop`: repeats `adjustOneStep` while `0 < negTop`, terminating in at most `k * n`
  iterations (`lemma_5_8`) at a state satisfying `IsTerminal G s` (`isTerminal_of_negTop_zero`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Choose

/-! ### `adjustUpdateParentNeg` -/

/-- Subtract `delta` from `W_enc[y]`, and if `y < n` transitions from `≥ bias` to `< bias`,
push `y` onto `negStk` and return the updated `negTop`. -/
wram_def adjustUpdateParentNeg (wAddr, negStk, negTop, y, delta, n, bias) {
  wy := mem[wAddr + y]
  wyNew := wy - delta
  mem[wAddr + y] := wyNew
  if y < n {
    if wy < bias {
      skip
    } else {
      if wyNew < bias {
        mem[negStk + negTop] := y
        negTop := negTop + 1
      }
    }
  }
  return negTop
}

/-- Named argument bundle for `adjustUpdateParentNegSpec`. -/
structure UpdParNegArgs where
  n : ℕ
  bias : ℕ
  y : ℕ
  delta : ℕ
  negTop : ℕ
  W_enc : List ℕ
  negStk : List ℕ

/-- Constant cost of `adjustUpdateParentNeg`. -/
def adjustUpdateParentNegCost : ℕ := 45

/-- Specification of `adjustUpdateParentNeg` without cost. -/
def adjustUpdateParentNegSpec (w : ℕ) : Spec UpdParNegArgs where
  pre := fun x args =>
    ⨆ (wA : ℕ) (nsA : ℕ),
      ⌜args = [wA, nsA, x.negTop, x.y, x.delta, x.n, x.bias] ∧
        x.y ≤ x.n ∧
        x.W_enc.length = x.n + 1 ∧
        x.negStk.length = x.n ∧
        ((x.y < x.n ∧ x.bias ≤ x.W_enc.getD x.y 0 ∧ x.W_enc.getD x.y 0 - x.delta < x.bias) →
          x.negTop < x.n) ∧
        x.n + 2 < 2 ^ w ∧
        x.bias < 2 ^ w ∧
        x.delta < 2 ^ w⌝ *
      Assn.list wA x.W_enc *
      Assn.list nsA x.negStk
  post := fun x args negTop' =>
    ⨆ (wA : ℕ) (nsA : ℕ),
      let pushY := x.y < x.n ∧ x.bias ≤ x.W_enc.getD x.y 0 ∧ x.W_enc.getD x.y 0 - x.delta < x.bias
      ⌜args = [wA, nsA, x.negTop, x.y, x.delta, x.n, x.bias] ∧
        negTop' = if pushY then x.negTop + 1 else x.negTop⌝ *
      Assn.list wA (x.W_enc.set x.y (x.W_enc.getD x.y 0 - x.delta)) *
      Assn.list nsA (if pushY then x.negStk.set x.negTop x.y else x.negStk)

theorem adjustUpdateParentNeg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some adjustUpdateParentNeg) :
    Meets w p f ((adjustUpdateParentNegSpec w).withCost fun _ _ => adjustUpdateParentNegCost) := by
  sep_enter x with hy_le hW_len hns_len htop_lt hn_w hbias_w hdelta_w
  have hwy_eq : x.W_enc[x.y]'(by omega) = x.W_enc.getD x.y 0 :=
    (List.getD_eq_getElem _ 0 (by omega)).symm
  unfold adjustUpdateParentNegCost
  sep_step; sep_step; sep_step
  rw [hwy_eq] at hwy
  sep_step
  · -- `y < n`
    sep_step
    · -- `wy < bias`: do not push
      have hnp : ¬ (x.y < x.n ∧ x.bias ≤ x.W_enc.getD x.y 0 ∧ x.W_enc.getD x.y 0 - x.delta < x.bias) := by
        omega
      sep_run
      all_goals simp only [hnp, ↓reduceIte]
    · -- `bias ≤ wy`
      sep_step
      · -- `wy - delta < bias`: push `y`
        have hp : x.y < x.n ∧ x.bias ≤ x.W_enc.getD x.y 0 ∧ x.W_enc.getD x.y 0 - x.delta < x.bias :=
          ⟨hcond, by omega, by omega⟩
        have htop_lt_n : x.negTop < x.n := htop_lt hp
        sep_run
        all_goals simp only [hp, and_self, ↓reduceIte, hnegTop]
      · -- `bias ≤ wy - delta`: do not push
        have hnp : ¬ (x.y < x.n ∧ x.bias ≤ x.W_enc.getD x.y 0 ∧ x.W_enc.getD x.y 0 - x.delta < x.bias) := by
          omega
        sep_run
        all_goals simp only [hnp, ↓reduceIte]
  · -- `¬ y < n`
    have hnp : ¬ (x.y < x.n ∧ x.bias ≤ x.W_enc.getD x.y 0 ∧ x.W_enc.getD x.y 0 - x.delta < x.bias) := by
      omega
    sep_run
    all_goals simp only [hnp, ↓reduceIte]

/-! ### `adjustUpdateParentLeaf` -/

/-- If `y < n`, decrement `chCnt[ci * n + y]` and if it hits `0`, push `ci` onto `leafStk[y]`. -/
wram_def adjustUpdateParentLeaf (chCnt, leafStk, leafLen, y, ci, n, k) {
  if y < n {
    slot := ci * n + y
    c := mem[chCnt + slot] - 1
    mem[chCnt + slot] := c
    if c == 0 {
      ly := mem[leafLen + y]
      mem[leafStk + (y * k + ly)] := ci
      mem[leafLen + y] := ly + 1
    }
  }
  return 0
}

/-- Named argument bundle for `adjustUpdateParentLeafSpec`. -/
structure UpdParLeafArgs where
  n : ℕ
  k : ℕ
  y : ℕ
  ci : ℕ
  chCnt : List ℕ
  leafStk : List ℕ
  leafLen : List ℕ

/-- Constant cost of `adjustUpdateParentLeaf`. -/
def adjustUpdateParentLeafCost : ℕ := 65

/-- Specification of `adjustUpdateParentLeaf` without cost. -/
def adjustUpdateParentLeafSpec (w : ℕ) : Spec UpdParLeafArgs where
  pre := fun x args =>
    ⨆ (chA : ℕ) (lsA : ℕ) (llA : ℕ),
      ⌜args = [chA, lsA, llA, x.y, x.ci, x.n, x.k] ∧
        x.y ≤ x.n ∧ x.ci < x.k ∧ 1 ≤ x.n ∧
        x.chCnt.length = x.k * x.n ∧
        x.leafStk.length = x.k * x.n ∧
        x.leafLen.length = x.n ∧
        (x.y < x.n → 1 ≤ x.chCnt.getD (x.ci * x.n + x.y) 0) ∧
        ((x.y < x.n ∧ x.chCnt.getD (x.ci * x.n + x.y) 0 = 1) → x.leafLen.getD x.y 0 < x.k) ∧
        x.k * x.n + 2 < 2 ^ w⌝ *
      Assn.list chA x.chCnt *
      Assn.list lsA x.leafStk *
      Assn.list llA x.leafLen
  post := fun x args res =>
    ⨆ (chA : ℕ) (lsA : ℕ) (llA : ℕ),
      let pushY := x.y < x.n ∧ x.chCnt.getD (x.ci * x.n + x.y) 0 = 1
      let ly := x.leafLen.getD x.y 0
      ⌜args = [chA, lsA, llA, x.y, x.ci, x.n, x.k] ∧ res = 0⌝ *
      Assn.list chA (if x.y < x.n then x.chCnt.set (x.ci * x.n + x.y) (x.chCnt.getD (x.ci * x.n + x.y) 0 - 1) else x.chCnt) *
      Assn.list lsA (if pushY then x.leafStk.set (x.y * x.k + ly) x.ci else x.leafStk) *
      Assn.list llA (if pushY then x.leafLen.set x.y (ly + 1) else x.leafLen)

theorem adjustUpdateParentLeaf_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some adjustUpdateParentLeaf) :
    Meets w p f ((adjustUpdateParentLeafSpec w).withCost fun _ _ => adjustUpdateParentLeafCost) := by
  sep_enter x with hy_le hci hn hch_len hls_len hll_len hch_pos hly_lt hkn
  have hk_lt : x.k + 2 < 2 ^ w := by
    have : x.k ≤ x.k * x.n := Nat.le_mul_of_pos_right x.k hn
    omega
  unfold adjustUpdateParentLeafCost
  sep_step
  · -- `y < n`
    have hslot_lt : x.ci * x.n + x.y < x.k * x.n := slot_lt_mul hci hcond
    have hch_eq : x.chCnt[x.ci * x.n + x.y]'(by omega) = x.chCnt.getD (x.ci * x.n + x.y) 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    have hpos := hch_pos hcond
    sep_step; sep_step
    subst hslot
    sep_step; sep_step; sep_step; sep_step; sep_step
    · -- `c == 0`, so `chCnt[slot] = 1`
      have hch1 : x.chCnt.getD (x.ci * x.n + x.y) 0 = 1 := by rw [← hch_eq]; omega
      have hp : x.y < x.n ∧ x.chCnt.getD (x.ci * x.n + x.y) 0 = 1 := ⟨hcond, hch1⟩
      have hly_k : x.leafLen.getD x.y 0 < x.k := hly_lt hp
      have hly_eq : x.leafLen[x.y]'(by omega) = x.leafLen.getD x.y 0 :=
        (List.getD_eq_getElem _ 0 (by omega)).symm
      have hvslot : x.y * x.k + x.leafLen.getD x.y 0 < x.k * x.n := vslot_lt_mul hcond hly_k
      sep_step; sep_step
      rw [hly_eq] at hly
      subst hly
      sep_run
      · simp only [hcond, ↓reduceIte, hc, hch_eq]
      · simp only [hp, and_self, ↓reduceIte]
      · simp only [hp, and_self, ↓reduceIte]
    · -- `c ≠ 0`
      have hch_ne1 : x.chCnt.getD (x.ci * x.n + x.y) 0 ≠ 1 := by rw [← hch_eq]; omega
      sep_run
      all_goals simp only [hcond, hch_ne1, and_false, ↓reduceIte, hc, hch_eq]
  · -- `¬ y < n`
    have hnp : ¬ (x.y < x.n ∧ x.chCnt.getD (x.ci * x.n + x.y) 0 = 1) := by omega
    sep_run

/-! ### `adjustOneStep` -/

/-- Branchless single iteration of the `AdjustWeights` `while` loop. -/
wram_def adjustOneStep (updNegP updLeafP : ℕ)
    (wAddr, par, chCnt, leafStk, leafLen, negStk, negTop, n, k, t, bias) {
  v := mem[negStk + (negTop - 1)]
  lv := mem[leafLen + v] - 1
  mem[leafLen + v] := lv
  ci := mem[leafStk + (v * k + lv)]
  slot := ci * n + v
  y := mem[par + slot]
  mem[par + slot] := n + 1
  wv := mem[wAddr + v]
  need := bias - wv
  delta := t - (t - need)
  wvNew := wv + delta
  mem[wAddr + v] := wvNew
  isZero := wvNew == bias
  negTop := negTop - isZero
  negTop := updNegP(wAddr, negStk, negTop, y, delta, n, bias)
  z := updLeafP(chCnt, leafStk, leafLen, y, ci, n, k)
  return negTop
}

/-- Named argument bundle capturing the full state of the `AdjustWeights` loop. -/
structure AdjustStepArgs where
  G : Multigraph
  k : ℕ
  t : ℕ
  c : ℕ → ℕ
  steps : ℕ
  s : AdjustState
  par : List ℕ
  chCnt : List ℕ
  W_enc : List ℕ
  leafStk : List ℕ
  leafLen : List ℕ
  negStk : List ℕ
  negTop : ℕ

/-- Bundled invariant of the `AdjustWeights` loop at step `steps`. -/
def AdjustLoopInv (G : Multigraph) (k t : ℕ) (c : ℕ → ℕ) (steps : ℕ) (s : AdjustState)
    (par chCnt W_enc leafStk leafLen negStk : List ℕ) (negTop : ℕ) : Prop :=
  AdjustSteps G k c (adjustInitState G k c t) steps s ∧
  AdjustArraysMatch G k t c s par chCnt W_enc ∧
  LeafListInv G.n k par chCnt leafStk leafLen ∧
  NegListInv G.n (2 * k * t) W_enc negStk negTop

/-- Constant cost of one iteration `adjustOneStep`. -/
def adjustOneStepCost : ℕ := 260

/-- Specification of `adjustOneStep` without cost. -/
def adjustOneStepSpec (w : ℕ) : Spec AdjustStepArgs where
  pre := fun x args =>
    ⨆ (wA : ℕ) (parA : ℕ) (chA : ℕ) (lsA : ℕ) (llA : ℕ) (nsA : ℕ),
      ⌜args = [wA, parA, chA, lsA, llA, nsA, x.negTop, x.G.n, x.k, x.t, 2 * x.k * x.t] ∧
        x.G.IsValid ∧ 1 ≤ x.k ∧ 1 ≤ x.t ∧ 1 ≤ x.G.n ∧
        x.G.IsPartialColoring x.k x.c ∧
        0 < x.negTop ∧
        AdjustLoopInv x.G x.k x.t x.c x.steps x.s x.par x.chCnt x.W_enc x.leafStk x.leafLen x.negStk x.negTop ∧
        3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list wA x.W_enc *
      Assn.list parA x.par *
      Assn.list chA x.chCnt *
      Assn.list lsA x.leafStk *
      Assn.list llA x.leafLen *
      Assn.list nsA x.negStk
  post := fun x args negTop' =>
    ⨆ (wA : ℕ) (parA : ℕ) (chA : ℕ) (lsA : ℕ) (llA : ℕ) (nsA : ℕ)
      (s' : AdjustState) (par' : List ℕ) (chCnt' : List ℕ) (W_enc' : List ℕ)
      (leafStk' : List ℕ) (leafLen' : List ℕ) (negStk' : List ℕ),
      ⌜args = [wA, parA, chA, lsA, llA, nsA, x.negTop, x.G.n, x.k, x.t, 2 * x.k * x.t] ∧
        AdjustStep x.G x.k x.c x.s s' ∧
        AdjustLoopInv x.G x.k x.t x.c (x.steps + 1) s' par' chCnt' W_enc' leafStk' leafLen' negStk' negTop'⌝ *
      Assn.list wA W_enc' *
      Assn.list parA par' *
      Assn.list chA chCnt' *
      Assn.list lsA leafStk' *
      Assn.list llA leafLen' *
      Assn.list nsA negStk'

private lemma min_eq_sub_sub (a b : ℕ) : a - (a - b) = min a b := by omega

private lemma adjust_word_bounds {n m k t w : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hbig : 3 * t * (m + k * n + 2 * k) + 10 < 2 ^ w) :
    k * n + 2 < 2 ^ w ∧
    n + 2 < 2 ^ w ∧
    2 * k * t < 2 ^ w ∧
    t < 2 ^ w := by
  have h1 : k * n ≤ t * (m + k * n + 2 * k) := by
    have : k * n ≤ m + k * n + 2 * k := by omega
    exact this.trans (Nat.le_mul_of_pos_left _ ht)
  have h2 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have h3 : 2 * k * t ≤ t * (m + k * n + 2 * k) := by
    have : t * (m + k * n + 2 * k) = t * (m + k * n) + 2 * k * t := by ring
    omega
  have h3a : 3 * t * (m + k * n + 2 * k) = 3 * (t * (m + k * n + 2 * k)) := by ring
  have h4 : t ≤ 2 * k * t := by
    have : 1 ≤ 2 * k := by omega
    simpa using Nat.mul_le_mul_right t this
  omega

theorem adjustOneStep_meets {w : ℕ} {p : Program} {f updNegP updLeafP : ℕ}
    (hproc : p.procs[f]? = some (adjustOneStep updNegP updLeafP))
    (hupdN : Meets w p updNegP ((adjustUpdateParentNegSpec w).withCost fun _ _ => adjustUpdateParentNegCost))
    (hupdL : Meets w p updLeafP ((adjustUpdateParentLeafSpec w).withCost fun _ _ => adjustUpdateParentLeafCost)) :
    Meets w p f ((adjustOneStepSpec w).withCost fun _ _ => adjustOneStepCost) := by
  sep_enter x with hG hk ht hn hpart htop_pos hloop hbig
  rcases hloop with ⟨hsteps, hm, hL, hN⟩
  have ⟨hkn_w, hn_w, hbias_w, ht_w⟩ := adjust_word_bounds hk ht hn hbig
  have hW_len := hm.W_len
  have hpar_len := hm.par_len
  have hch_len := hm.chCnt_len
  have hls_len := hL.stk_len
  have hll_len := hL.len_len
  have hns_len := hN.stk_len
  have htop_le := hN.top_le
  -- Pure math setup for the popped vertex `v₀` and leaf color `ci₀`
  set v₀ := x.negStk.getD (x.negTop - 1) x.G.n
  have hv_lt : v₀ < x.G.n := hN.vals_lt (x.negTop - 1) (by omega)
  have hv_neg : x.W_enc.getD v₀ 0 < 2 * x.k * x.t :=
    (hN.mem_iff v₀ hv_lt).mp ⟨x.negTop - 1, by omega, rfl⟩
  have hv_sw_neg : x.s.w v₀ < 0 := by
    have hw := hm.W_eq v₀ (by omega)
    have hktpos : (0 : ℚ) < (x.k : ℚ) * x.t := mul_pos (by exact_mod_cast hk) (by exact_mod_cast ht)
    have hlt_z : (x.W_enc.getD v₀ 0 : ℤ) - ((2 * x.k * x.t : ℕ) : ℤ) < 0 := by omega
    have hlt : (((x.W_enc.getD v₀ 0 : ℤ) - ((2 * x.k * x.t : ℕ) : ℤ)) : ℚ) < 0 := by exact_mod_cast hlt_z
    nlinarith
  have hlv_pos : 0 < x.leafLen.getD v₀ 0 := by
    obtain ⟨ci₁, hci₁, hpar₀, hnoch₀⟩ := exists_leafColor_of_neg hG hk hpart hsteps hv_lt hv_sw_neg
    have hpar_le₀ : x.par.getD (ci₁ * x.G.n + v₀) (x.G.n + 1) ≤ x.G.n := by
      rw [hm.par_eq ci₁ hci₁ v₀ hv_lt]
      simp only [hpar₀.2, ↓reduceIte]
      have := parentH_lt hG hpart (i := ci₁ + 1) (by omega) (by omega) hv_lt
      omega
    have hch_zero₀ : x.chCnt.getD (ci₁ * x.G.n + v₀) 0 = 0 := by
      rw [hm.chCnt_eq ci₁ hci₁ v₀ hv_lt, hnoch₀]; simp
    obtain ⟨j, hj, _⟩ := (hL.mem_iff v₀ hv_lt ci₁ hci₁).mpr ⟨hpar_le₀, hch_zero₀⟩
    omega
  set lv₀ := x.leafLen.getD v₀ 0 - 1
  set ci₀ := x.leafStk.getD (v₀ * x.k + lv₀) x.k
  have hlv_k : lv₀ < x.k := by have := hL.len_le v₀ hv_lt; omega
  have hci_lt : ci₀ < x.k := hL.vals_lt v₀ hv_lt lv₀ (by omega)
  have hleaf_v : x.par.getD (ci₀ * x.G.n + v₀) (x.G.n + 1) ≤ x.G.n ∧
      x.chCnt.getD (ci₀ * x.G.n + v₀) 0 = 0 :=
    (hL.mem_iff v₀ hv_lt ci₀ hci_lt).mp ⟨lv₀, by omega, rfl⟩
  set y₀ := x.par.getD (ci₀ * x.G.n + v₀) (x.G.n + 1)
  set δ := min x.t (2 * x.k * x.t - x.W_enc.getD v₀ 0)
  have hstep_math := adjustArraysMatch_step hG hk ht hpart hsteps hm hv_lt hci_lt hv_neg hleaf_v.1 hleaf_v.2
  rcases hstep_math with ⟨hy_eq, hy_ne, hδ_le_wy, hy_props, s', hstep_s, hm'⟩
  have hleaf_math := leafListInv_step hL hv_lt hy_ne hlv_pos hy_props hpar_len hch_len
  rcases hleaf_math with ⟨_, _, _, hly_lt, hL'⟩
  have hneg_math := negListInv_step (δ := δ) hN hW_len htop_pos hleaf_v.1 hy_ne (min_le_right _ _)
  rcases hneg_math with ⟨_, _, htop₁_lt, hN'⟩
  -- Execute the straight-line statements before the two calls
  have hv_get : x.negStk[x.negTop - 1]'(by omega) = v₀ := (List.getD_eq_getElem _ _ (by omega)).symm
  have hll_get : x.leafLen[v₀]'(by omega) = x.leafLen.getD v₀ 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
  have hls_slot : v₀ * x.k + lv₀ < x.k * x.G.n := vslot_lt_mul hv_lt hlv_k
  have hls_get : x.leafStk[v₀ * x.k + lv₀]'(by omega) = ci₀ := (List.getD_eq_getElem _ _ (by omega)).symm
  have hpar_slot : ci₀ * x.G.n + v₀ < x.k * x.G.n := slot_lt_mul hci_lt hv_lt
  have hpar_get : x.par[ci₀ * x.G.n + v₀]'(by omega) = y₀ := (List.getD_eq_getElem _ _ (by omega)).symm
  have hwv_get : x.W_enc[v₀]'(by omega) = x.W_enc.getD v₀ 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
  unfold adjustOneStepCost
  sep_step
  have hv_eq : v = v₀ := hv.trans hv_get
  subst hv_eq
  sep_step
  have hlv_eq : lv = lv₀ := by rw [hlv, hll_get]
  subst hlv_eq
  sep_step
  sep_step
  have hci_eq : ci = ci₀ := by rw [hci, hls_get]
  subst hci_eq
  sep_step
  subst hslot
  sep_step
  have hy_get_eq : y = y₀ := by rw [hy, hpar_get]
  subst hy_get_eq
  sep_step
  sep_step
  have hwv_eq : wv = x.W_enc.getD v₀ 0 := hwv.trans hwv_get
  subst hwv_eq
  sep_step
  sep_step
  have hdelta_eq : delta = δ := by rw [hdelta, hneed, min_eq_sub_sub]
  subst hdelta_eq
  sep_step
  sep_step
  sep_step
  sep_step
  -- Align `top₁` and `W₁` for calling `updNegP`
  subst hwvNew
  set W₁ := x.W_enc.set v₀ (x.W_enc.getD v₀ 0 + δ)
  have hW₁_len : W₁.length = x.G.n + 1 := by simp [W₁, hW_len]
  have hW₁_y : W₁.getD y₀ 0 = x.W_enc.getD y₀ 0 :=
    getD_set_ne_of_lt (by omega) hy_ne.symm
  set top₁ := if x.W_enc.getD v₀ 0 + δ = 2 * x.k * x.t then x.negTop - 1 else x.negTop
  have hnt_eq : negTop = top₁ := by
    rw [hnegTop, hisZero]
    dsimp only [top₁]
    split_ifs <;> omega
  subst hnt_eq
  have htop₁_lt' : (y₀ < x.G.n ∧ 2 * x.k * x.t ≤ W₁.getD y₀ 0 ∧ W₁.getD y₀ 0 - δ < 2 * x.k * x.t) →
      top₁ < x.G.n := by
    rw [hW₁_y]; exact htop₁_lt
  have hδ_lt_w : δ < 2 ^ w := by dsimp only [δ]; omega
  sep_step from (⟨x.G.n, 2 * x.k * x.t, y₀, δ, top₁, W₁, x.negStk⟩ : UpdParNegArgs)
    with hnegTop'_eq
  -- Call `updLeafP`
  set leafLen₁ := x.leafLen.set v₀ lv₀
  have hll₁_len : leafLen₁.length = x.G.n := by simp [leafLen₁, hll_len]
  have hy_ch_pos : y₀ < x.G.n → 1 ≤ x.chCnt.getD (ci₀ * x.G.n + y₀) 0 := fun h => (hy_props h).1
  sep_step from (⟨x.G.n, x.k, y₀, ci₀, x.chCnt, x.leafStk, leafLen₁⟩ : UpdParLeafArgs)
  -- Close return goal by aligning `W₁.getD y₀ 0 = x.W_enc.getD y₀ 0`
  have hW'_eq : W₁.set y₀ (W₁.getD y₀ 0 - δ) =
      (x.W_enc.set v₀ (x.W_enc.getD v₀ 0 + δ)).set y₀ (x.W_enc.getD y₀ 0 - δ) := by
    rw [hW₁_y]
  rw [hW₁_y] at hnegTop'_eq
  rw [hW'_eq, hW₁_y]
  have hloop' : AdjustLoopInv x.G x.k x.t x.c (x.steps + 1) s'
      (x.par.set (ci₀ * x.G.n + v₀) (x.G.n + 1))
      (if y₀ < x.G.n then x.chCnt.set (ci₀ * x.G.n + y₀) (x.chCnt.getD (ci₀ * x.G.n + y₀) 0 - 1) else x.chCnt)
      ((x.W_enc.set v₀ (x.W_enc.getD v₀ 0 + δ)).set y₀ (x.W_enc.getD y₀ 0 - δ))
      (if y₀ < x.G.n ∧ x.chCnt.getD (ci₀ * x.G.n + y₀) 0 = 1 then x.leafStk.set (y₀ * x.k + leafLen₁.getD y₀ 0) ci₀ else x.leafStk)
      (if y₀ < x.G.n ∧ x.chCnt.getD (ci₀ * x.G.n + y₀) 0 = 1 then leafLen₁.set y₀ (leafLen₁.getD y₀ 0 + 1) else leafLen₁)
      (if y₀ < x.G.n ∧ 2 * x.k * x.t ≤ x.W_enc.getD y₀ 0 ∧ x.W_enc.getD y₀ 0 - δ < 2 * x.k * x.t then x.negStk.set top₁ y₀ else x.negStk)
      (if y₀ < x.G.n ∧ 2 * x.k * x.t ≤ x.W_enc.getD y₀ 0 ∧ x.W_enc.getD y₀ 0 - δ < 2 * x.k * x.t then top₁ + 1 else top₁) :=
    ⟨.step hsteps hstep_s, hm', hL', hN'⟩
  sep_step
  sep_exists wA, parA, chA, lsA, llA, nsA, s',
    (x.par.set (ci₀ * x.G.n + v₀) (x.G.n + 1)),
    (if y₀ < x.G.n then x.chCnt.set (ci₀ * x.G.n + y₀) (x.chCnt.getD (ci₀ * x.G.n + y₀) 0 - 1) else x.chCnt),
    ((x.W_enc.set v₀ (x.W_enc.getD v₀ 0 + δ)).set y₀ (x.W_enc.getD y₀ 0 - δ)),
    (if y₀ < x.G.n ∧ x.chCnt.getD (ci₀ * x.G.n + y₀) 0 = 1 then x.leafStk.set (y₀ * x.k + leafLen₁.getD y₀ 0) ci₀ else x.leafStk),
    (if y₀ < x.G.n ∧ x.chCnt.getD (ci₀ * x.G.n + y₀) 0 = 1 then leafLen₁.set y₀ (leafLen₁.getD y₀ 0 + 1) else leafLen₁),
    (if y₀ < x.G.n ∧ 2 * x.k * x.t ≤ x.W_enc.getD y₀ 0 ∧ x.W_enc.getD y₀ 0 - δ < 2 * x.k * x.t then x.negStk.set top₁ y₀ else x.negStk)
  unfold adjustUpdateParentNegCost adjustUpdateParentLeafCost
  omega

/-! ### `adjustWhileLoop` -/

/-- The `while` loop of Algorithm 3 (`AdjustWeights`, lines 3–9): repeats `adjustOneStep` while
any vertex has negative weight (`0 < negTop`), taking at most `k * n` iterations. -/
wram_def adjustWhileLoop (stepP : ℕ)
    (wAddr, par, chCnt, leafStk, leafLen, negStk, negTop, n, k, t, bias) {
  while 0 < negTop {
    negTop := stepP(wAddr, par, chCnt, leafStk, leafLen, negStk, negTop, n, k, t, bias)
    tmp := 0
  }
  return 0
}

/-- Cost of `adjustWhileLoop` on `(n, k)`. -/
def adjustWhileLoopCost (n k : ℕ) : ℕ := 300 * (k * n) + 30

/-- Specification of `adjustWhileLoop` without cost. -/
def adjustWhileLoopSpec (w : ℕ) : Spec AdjustStepArgs where
  pre := fun x args =>
    ⨆ (wA : ℕ) (parA : ℕ) (chA : ℕ) (lsA : ℕ) (llA : ℕ) (nsA : ℕ),
      ⌜args = [wA, parA, chA, lsA, llA, nsA, x.negTop, x.G.n, x.k, x.t, 2 * x.k * x.t] ∧
        x.G.IsValid ∧ 1 ≤ x.k ∧ 1 ≤ x.t ∧ 1 ≤ x.G.n ∧
        x.G.IsPartialColoring x.k x.c ∧
        AdjustLoopInv x.G x.k x.t x.c x.steps x.s x.par x.chCnt x.W_enc x.leafStk x.leafLen x.negStk x.negTop ∧
        3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list wA x.W_enc *
      Assn.list parA x.par *
      Assn.list chA x.chCnt *
      Assn.list lsA x.leafStk *
      Assn.list llA x.leafLen *
      Assn.list nsA x.negStk
  post := fun x args res =>
    ⨆ (wA : ℕ) (parA : ℕ) (chA : ℕ) (lsA : ℕ) (llA : ℕ) (nsA : ℕ)
      (steps' : ℕ) (s' : AdjustState) (par' : List ℕ) (chCnt' : List ℕ) (W_enc' : List ℕ),
      ⌜args = [wA, parA, chA, lsA, llA, nsA, x.negTop, x.G.n, x.k, x.t, 2 * x.k * x.t] ∧
        res = 0 ∧
        steps' ≤ x.k * x.G.n ∧
        AdjustSteps x.G x.k x.c (adjustInitState x.G x.k x.c x.t) steps' s' ∧
        IsTerminal x.G s' ∧
        AdjustArraysMatch x.G x.k x.t x.c s' par' chCnt' W_enc'⌝ *
      Assn.list wA W_enc' *
      Assn.list parA par' *
      Assn.list chA chCnt'

private structure WhileLoopSt where
  steps : ℕ
  s : AdjustState
  par : List ℕ
  chCnt : List ℕ
  W_enc : List ℕ
  leafStk : List ℕ
  leafLen : List ℕ
  negStk : List ℕ
  negTop : ℕ
  tmp : ℕ

theorem adjustWhileLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hproc : p.procs[f]? = some (adjustWhileLoop stepP))
    (hstep : Meets w p stepP ((adjustOneStepSpec w).withCost fun _ _ => adjustOneStepCost)) :
    Meets w p f ((adjustWhileLoopSpec w).withCost fun x _ => adjustWhileLoopCost x.G.n x.k) := by
  sep_enter x with hG hk ht hn hpart hloop hbig
  have hsteps_le0 : x.steps ≤ x.k * x.G.n :=
    (lemma_5_8 hG hk hpart x.t (fun _ hu => adjustInitState_weight_nonroot x.G x.k x.c x.t hu) hloop.1).1
  sep_while
    (fun (st : WhileLoopSt) =>
      ⟨[wA, parA, chA, lsA, llA, nsA, st.negTop, x.G.n, x.k, x.t, 2 * x.k * x.t, st.tmp],
       st.steps ≤ x.k * x.G.n ∧
         AdjustLoopInv x.G x.k x.t x.c st.steps st.s st.par st.chCnt st.W_enc st.leafStk st.leafLen st.negStk st.negTop,
       285 * (x.k * x.G.n - st.steps : ℤ) + 15,
       [Assn.list wA st.W_enc,
        Assn.list parA st.par,
        Assn.list chA st.chCnt,
        Assn.list lsA st.leafStk,
        Assn.list llA st.leafLen,
        Assn.list nsA st.negStk]⟩)
    (fun st => x.k * x.G.n - st.steps)
    from ⟨x.steps, x.s, x.par, x.chCnt, x.W_enc, x.leafStk, x.leafLen, x.negStk, x.negTop, 0⟩
    with ⟨steps₁, s₁, par₁, ch₁, W₁, ls₁, ll₁, ns₁, nt₁, tmp₁⟩
  · have hsteps₁_le : steps₁ ≤ x.k * x.G.n := hinv
    have hloop₁ : AdjustLoopInv x.G x.k x.t x.c steps₁ s₁ par₁ ch₁ W₁ ls₁ ll₁ ns₁ nt₁ := hinv_1
    have hnt_pos : 0 < nt₁ := hcond
    sep_step from (⟨x.G, x.k, x.t, x.c, steps₁, s₁, par₁, ch₁, W₁, ls₁, ll₁, ns₁, nt₁⟩ : AdjustStepArgs)
      with hstep_s hloop₂
    have hsteps₂_le : steps₁ + 1 ≤ x.k * x.G.n :=
      (lemma_5_8 hG hk hpart x.t (fun _ hu => adjustInitState_weight_nonroot x.G x.k x.c x.t hu) hloop₂.1).1
    sep_step
    sep_exists (⟨steps₁ + 1, s', par', chCnt', W_enc', leafStk', leafLen', negStk', negTop, 0⟩ : WhileLoopSt)
    unfold adjustOneStepCost; omega
  · have hsteps₁_le : steps₁ ≤ x.k * x.G.n := hinv
    have hloop₁ : AdjustLoopInv x.G x.k x.t x.c steps₁ s₁ par₁ ch₁ W₁ ls₁ ll₁ ns₁ nt₁ := hinv_1
    have hnt0 : nt₁ = 0 := by omega
    have hN0 : NegListInv x.G.n (2 * x.k * x.t) W₁ ns₁ 0 := hnt0 ▸ hloop₁.2.2.2
    have hterm : IsTerminal x.G s₁ := isTerminal_of_negTop_zero hG hk ht hpart hloop₁.1 hloop₁.2.1 hN0
    have hsteps_ok := hloop₁.1
    have hm_ok := hloop₁.2.1
    sep_step
    sep_exists wA, parA, chA, lsA, llA, nsA, steps₁, s₁, par₁, ch₁, W₁
  · unfold adjustWhileLoopCost
    omega

end Arboricity.Choose
