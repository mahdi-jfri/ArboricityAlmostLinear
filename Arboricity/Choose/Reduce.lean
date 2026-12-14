module

public import Arboricity.Choose.Reconnect
public import Arboricity.Choose.Theorem6
public import Arboricity.Graph.Answers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for `AdjustWeights` and correctness of Theorem 5 (`ReduceDensity`)

This file completes Sections 5.1 and 5.3 of *Constructive Arboricity in Almost-Linear Time*:

* **Exact arithmetic** (Lemma 5.11): `adjust_scaled_int_and_bound`
  proves that throughout `AdjustWeights`, every scaled weight `k · t · w(v)` is an integer that
  changes by at most `t` per iteration, and `adjust_scaled_poly_bound` shows that for `1 ≤ t ≤ n`
  its magnitude is at most `4 (m + k n)²`, fitting in `O(log(m + nk))` bits.
* **Interface to Theorem 6 (`Choose`)**: `adjustChooseInput` packages the output `(J, F'_1, …, F'_k, w', r)`
  of any terminal `AdjustWeights` execution as a `ChooseInput` (`Arboricity/Choose/Defs.lean`).
* **Correctness of Theorem 5** (`theorem_5_correct`, `theorem_5_exists`, Section 5.4):
  combining Lemma 5.11 with Theorem 6 (`theorem_6_correct`), for every
  terminal execution of `AdjustWeights` and every valid output `A` of `Choose`
  (`IsChooseOutput (adjustChooseInput ...) A`), the set `A \ {r}` (`A.erase G.n`) returned by
  Algorithm 1 (`ReduceDensity`) satisfies `G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n)`.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Exact arithmetic in `AdjustWeights` (Lemma 5.11, Section 5.3) -/

/-- Throughout `AdjustWeights`, every scaled weight `k · t · w(v)` is an integer and each
repetition changes at most two values by at most `t` (the proof of Lemma 5.11). -/
theorem adjust_scaled_int_and_bound {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t : ℕ} (ht : 1 ≤ t)
    {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s) :
    ∀ v < G.n + 1, ∃ z : ℤ,
      (k : ℚ) * t * s.w v = z ∧
      |z| ≤ (t : ℤ) * ((graphH G k c).m + 2 * k + steps) := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have htpos : (0 : ℚ) < t := by exact_mod_cast ht
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  have htne : (t : ℚ) ≠ 0 := ne_of_gt htpos
  induction hsteps with
  | refl =>
    intro v _
    have hdeg_le : ((graphH G k c).degree v : ℤ) ≤ ((graphH G k c).m : ℤ) := by
      exact_mod_cast degree_le_m (graphH G k c) v
    by_cases hvr : v = G.n
    · refine ⟨(t : ℤ) * ((graphH G k c).degree v : ℤ), ?_, ?_⟩
      · unfold adjustInitState
        simp only [hvr, ↓reduceIte]
        push_cast
        field_simp
      · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg _))]
        nlinarith
    · refine ⟨(t : ℤ) * ((graphH G k c).degree v : ℤ) - 2 * (k : ℤ) * ((t : ℤ) - 1), ?_, ?_⟩
      · unfold adjustInitState initWeight
        simp only [hvr, ↓reduceIte]
        push_cast
        field_simp
      · rw [abs_le]
        constructor <;> nlinarith
  | @step m s₁ s₂ _ hstep ih =>
    intro u hu
    rcases hstep with ⟨v, hv, i, hi, hwv, _, _, _, hw'⟩
    have hy_lt : parentH G k c i v < G.n + 1 :=
      parentH_lt hG hc (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hv
    obtain ⟨zv, hzv, hzv_b⟩ := ih v (by omega)
    obtain ⟨zy, hzy, hzy_b⟩ := ih (parentH G k c i v) hy_lt
    obtain ⟨zu, hzu, hzu_b⟩ := ih u hu
    let d : ℤ := min (t : ℤ) (- zv)
    have hd_eq : (k : ℚ) * t * min (1 / (k : ℚ)) (- s₁.w v) = (d : ℚ) := by
      have hktpos : (0 : ℚ) < (k : ℚ) * t := mul_pos hkpos htpos
      rw [mul_min_of_nonneg _ _ (le_of_lt hktpos)]
      have h1 : (k : ℚ) * t * (1 / (k : ℚ)) = (t : ℚ) := by field_simp
      have h2 : (k : ℚ) * t * (- s₁.w v) = (- zv : ℤ) := by
        push_cast; linarith
      rw [h1, h2]
      simp [d]
    have hd_nonneg : 0 ≤ d := by
      have hzv_neg : zv < 0 := by
        have : (k : ℚ) * t * s₁.w v < 0 := mul_neg_of_pos_of_neg (mul_pos hkpos htpos) hwv
        rw [hzv] at this
        exact_mod_cast this
      exact le_min (by omega) (by omega)
    have hd_le_t : d ≤ t := min_le_left _ _
    rw [hw']; unfold updateWeight
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine ⟨zv + d, ?_, ?_⟩
      · push_cast; linarith
      · have habs : |zv + d| ≤ |zv| + |d| := abs_add_le zv d
        rw [abs_of_nonneg hd_nonneg] at habs
        push_cast
        linarith
    · by_cases huy : u = parentH G k c i v
      · have hvy : v ≠ parentH G k c i v :=
          (parentH_ne hG hc (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hv).symm
        simp only [huy, hvy.symm, ↓reduceIte]
        refine ⟨zy - d, ?_, ?_⟩
        · push_cast; linarith
        · have habs : |zy - d| ≤ |zy| + |d| := abs_sub zy d
          rw [abs_of_nonneg hd_nonneg] at habs
          push_cast
          linarith
      · simp only [huv, huy, ↓reduceIte]
        refine ⟨zu, hzu, ?_⟩
        push_cast
        nlinarith

/-- Polynomial magnitude bound for exact arithmetic in `AdjustWeights` (Lemma 5.11,
Section 5.3): when `1 ≤ t ≤ n`, every scaled weight `k · t · w(v)` is an integer
bounded in absolute value by `4 (m + k n)²`, so it fits in `O(log(m + nk))` bits. -/
theorem adjust_scaled_poly_bound {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ G.n)
    {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s) :
    ∀ v < G.n + 1, ∃ z : ℤ,
      (k : ℚ) * t * s.w v = z ∧
      |z| ≤ 4 * ((G.m : ℤ) + (k : ℤ) * (G.n : ℤ)) ^ 2 := by
  intro v hv
  obtain ⟨z, hz, hb⟩ := adjust_scaled_int_and_bound hG hk hc ht hsteps v hv
  have hsteps_le : steps ≤ k * G.n :=
    (lemma_5_8 hG hk hc t (fun _ hu => adjustInitState_weight_nonroot G k c t hu) hsteps).1
  have hm_le : (graphH G k c).m ≤ G.m + k * G.n := by
    rw [graphH_m hG hc]
    have hu_le : G.uncolored c ≤ G.m := by
      unfold Multigraph.uncolored
      calc ((Finset.range G.m).filter fun j => c j = 0).card
          ≤ (Finset.range G.m).card := Finset.card_filter_le _ _
        _ = G.m := Finset.card_range G.m
    omega
  refine ⟨z, hz, ?_⟩
  have h1 : (t : ℤ) ≤ (G.n : ℤ) := by exact_mod_cast htn
  have h2 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have h3 : (1 : ℤ) ≤ (G.n : ℤ) := by omega
  have h4 : ((graphH G k c).m : ℤ) ≤ (G.m : ℤ) + (k : ℤ) * (G.n : ℤ) := by exact_mod_cast hm_le
  have h5 : (steps : ℤ) ≤ (k : ℤ) * (G.n : ℤ) := by exact_mod_cast hsteps_le
  have h6 : (k : ℤ) ≤ (k : ℤ) * (G.n : ℤ) := by nlinarith
  have h7 : ((graphH G k c).m : ℤ) + 2 * (k : ℤ) + (steps : ℤ) ≤
      (G.m : ℤ) + 4 * ((k : ℤ) * (G.n : ℤ)) := by linarith
  have h8 : (t : ℤ) * ((graphH G k c).m + 2 * k + steps) ≤
      (G.n : ℤ) * ((G.m : ℤ) + 4 * ((k : ℤ) * (G.n : ℤ))) := by nlinarith
  have h9 : (G.n : ℤ) * ((G.m : ℤ) + 4 * ((k : ℤ) * (G.n : ℤ))) ≤
      4 * ((G.m : ℤ) + (k : ℤ) * (G.n : ℤ)) ^ 2 := by nlinarith
  linarith

/-! ### Input to `Choose` and correctness of Theorem 5 (`ReduceDensity`) -/

/-- Package the output `(J, F'_1, …, F'_k, w', r)` of any terminal `AdjustWeights` execution as a
`ChooseInput` (`Arboricity/Choose/Defs.lean`) ready for Algorithm 2 (`Choose`). -/
noncomputable def adjustChooseInput {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) : ChooseInput where
  G := reconnectGraph G k c s.active
  k := k
  F := colorEdgeSet (reconnectGraph G k c s.active) (reconnectColor G k c s.active)
  r := G.n
  w := s.w
  valid := (lemma_5_11 hG hk hc t hsteps hterm).1.1
  root_lt := by simp [reconnectGraph_n]
  is_tree := fun i hi1 hik =>
    (lemma_5_11 hG hk hc t hsteps hterm).1.2.2.2 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
  weight_nonneg := (lemma_5_11 hG hk hc t hsteps hterm).2.1.1

lemma adjustChooseInput_totalWeight {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) :
    (adjustChooseInput hG hk hc t hsteps hterm).totalWeight =
      2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k) :=
  (lemma_5_11 hG hk hc t hsteps hterm).2.1.2

/-- **Theorem 5** (Correctness and size of `ReduceDensity`, Section 5.4):
for every terminal state `s` of `AdjustWeights` and every valid output `A` of
Algorithm 2 (`Choose`) on `adjustChooseInput` (`IsChooseOutput`), removing the root `r = G.n`
yields a set `A.erase G.n` satisfying `G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n)`. -/
theorem theorem_5_correct {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) {A : Finset ℕ}
    (hA : IsChooseOutput (adjustChooseInput hG hk hc t hsteps hterm) A) :
    G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n) := by
  have h511 := lemma_5_11 hG hk hc t hsteps hterm
  obtain ⟨hA_sub, _, hA_cut, hA_card⟩ :=
    theorem_6_correct (adjustChooseInput hG hk hc t hsteps hterm) hA
  refine ⟨?_, ?_, ?_⟩
  · -- `A \ {r} ⊆ V`
    intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hne, hvA⟩
    have hvlt : v < G.n + 1 := Finset.mem_range.mp (hA_sub hvA)
    exact Finset.mem_range.mpr (by omega)
  · -- No `S ⊆ V \ (A \ {r})` is dense in `G`
    intro S hS
    by_contra hlt
    push Not at hlt
    have hS_sub : S ⊆ Finset.range G.n := fun v hv => (Finset.mem_sdiff.mp (hS hv)).1
    obtain ⟨T, hTS, i, hi, hT_lt⟩ := h511.2.2 S hS_sub hlt
    have hT_off : T ⊆ Finset.range (adjustChooseInput hG hk hc t hsteps hterm).G.n \ A := by
      intro v hvT
      have hvS := hS (hTS hvT)
      rcases Finset.mem_sdiff.mp hvS with ⟨hvV, hvNotA'⟩
      have hv_lt : v < G.n := Finset.mem_range.mp hvV
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (by simp [adjustChooseInput, reconnectGraph_n]; omega), ?_⟩
      intro hvA
      exact hvNotA' (Finset.mem_erase.mpr ⟨by omega, hvA⟩)
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hT_le := hA_cut T hT_off i hi1 hik
    dsimp only [adjustChooseInput] at hT_le
    linarith
  · -- Size bound: `|A \ {r}| ≤ 3 · 2(n/t + u/k) · H_k`
    have hharm : harmonic k = ∑ j ∈ Finset.range k, (1 : ℚ) / (j + 1) := by
      rw [harmonic]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [one_div]
    rw [adjustChooseInput_totalWeight hG hk hc t hsteps hterm] at hA_card
    rw [Finset.sdiff_singleton_eq_erase] at hA_card
    simpa [adjustChooseInput, hharm] using hA_card

/-- Existential form of Theorem 5 correctness (Section 5): for every valid multigraph
`G`, positive integer `k`, partial coloring `c` with `k` colors, and `t : ℕ`, Algorithm 1
(`ReduceDensity`) admits a terminal execution returning a set `A' ⊆ V` satisfying
`G.IsReduceAnswer k t (G.uncolored c) A'`. -/
theorem theorem_5_exists {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) :
    ∃ A' : Finset ℕ, G.IsReduceAnswer k t (G.uncolored c) A' := by
  obtain ⟨steps, _, s, hsteps, hterm⟩ := exists_terminal_adjustInit hG hk hc t
  obtain ⟨A, hA⟩ := exists_isChooseOutput (adjustChooseInput hG hk hc t hsteps hterm)
  exact ⟨A.erase G.n, theorem_5_correct hG hk hc t hsteps hterm hA⟩

end Arboricity.Choose
