module

public import Arboricity.Full.Subgraph
public import Arboricity.Graph.Answers
public import Arboricity.Statement.Main
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 6.2: The round-based algorithm (`PartitionRounds`, Algorithm 4)

This file formalizes Algorithm 4 (`PartitionRounds`) and Lemma 6.2 of *Constructive Arboricity in
Almost-Linear Time* (Section 6.2):

> **Lemma 6.2.** Let `G = (V, E)` be a multigraph with `n ≥ 2` vertices and `m` edges, and let
> `k ≥ 1` be an integer. Algorithm 4 runs for at most `⌈log₂ n⌉` rounds and returns either a
> complete coloring of `G` with `k` colors or a violating set of `G`. At the start of every round,
> `t |D| = O(n log k)`.

We model each round as a relation `RoundStep` accepting any valid answer of Theorem 4
(`IsAddAnswer`) and Theorem 5 (`IsReduceAnswer`), prove the harmonic-sum bound
`∑_{j=1}^k 1/j ≤ 2 lg k`, prove the explicit bound `t |D| ≤ 48 n lg k`, prove the round invariant
(`RoundInv`), and prove the `⌈log₂ n⌉` (`Nat.clog 2 G.n`) bound on rounds (`lemma_6_2`).
-/

@[expose] public section

namespace Arboricity.Full

open Multigraph

/-! ## Logarithm and harmonic-sum inequalities -/

lemma lg_pos (x : ℕ) : 1 ≤ lg x := le_max_left 1 _

lemma lg_mono {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b :=
  max_le_max_left 1 (Nat.log_mono_right h)

lemma clog_le_two_mul_lg {n : ℕ} (hn : 1 ≤ n) : Nat.clog 2 n ≤ 2 * lg n := by
  by_cases h1 : n = 1
  · subst h1; simp [lg]
  · have h2 : 2 ≤ n := by omega
    have hlog_pos : 1 ≤ Nat.log 2 n := by
      have h1 : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right h2
      have h2' : Nat.log 2 2 = 1 := by decide
      omega
    have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
      refine Nat.clog_le_iff_le_pow (by norm_num) |>.mpr ?_
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
    have hlg : lg n = Nat.log 2 n := max_eq_right hlog_pos
    omega

private lemma harmonic_pow_sub_one (L : ℕ) :
    ∑ j ∈ Finset.range (2 ^ (L + 1) - 1), (1 : ℚ) / ((j : ℚ) + 1) ≤ (L : ℚ) + 1 := by
  induction L with
  | zero =>
    norm_num
  | succ L ih =>
    have hpow_pos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hsplit : 2 ^ (L + 2) - 1 = (2 ^ (L + 1) - 1) + 2 ^ (L + 1) := by
      have : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
      omega
    rw [hsplit, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range (2 ^ (L + 1)),
        (1 : ℚ) / ((((2 ^ (L + 1) - 1 + x : ℕ) : ℚ) + 1)) ≤ 1 := by
      have hterm : ∀ x ∈ Finset.range (2 ^ (L + 1)),
          (1 : ℚ) / ((((2 ^ (L + 1) - 1 + x : ℕ) : ℚ) + 1)) ≤ 1 / ((2 ^ (L + 1) : ℕ) : ℚ) := by
        intro x _
        have hden : ((2 ^ (L + 1) : ℕ) : ℚ) ≤ (((2 ^ (L + 1) - 1 + x : ℕ) : ℚ) + 1) := by
          norm_cast; omega
        have hpos : (0 : ℚ) < ((2 ^ (L + 1) : ℕ) : ℚ) := by positivity
        exact one_div_le_one_div_of_le hpos hden
      calc ∑ x ∈ Finset.range (2 ^ (L + 1)),
            (1 : ℚ) / ((((2 ^ (L + 1) - 1 + x : ℕ) : ℚ) + 1))
          ≤ ∑ _x ∈ Finset.range (2 ^ (L + 1)), (1 : ℚ) / ((2 ^ (L + 1) : ℕ) : ℚ) :=
            Finset.sum_le_sum hterm
        _ = ((2 ^ (L + 1) : ℕ) : ℚ) * (1 / ((2 ^ (L + 1) : ℕ) : ℚ)) := by simp
        _ = 1 := by
            have hne : ((2 ^ (L + 1) : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp [hne]
    push_cast at htail ⊢
    linarith

/-- Harmonic-sum bound in terms of `lg k`: for all `k : ℕ`, `∑_{j=1}^k 1/j ≤ 2 lg k`. -/
lemma harmonic_le_two_lg (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 : ℚ) / ((j : ℚ) + 1)) ≤ 2 * (lg k : ℚ) := by
  have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hk_le : k ≤ 2 ^ (Nat.log 2 k + 1) - 1 := by omega
  have hmono : ∑ j ∈ Finset.range k, (1 : ℚ) / ((j : ℚ) + 1) ≤
      ∑ j ∈ Finset.range (2 ^ (Nat.log 2 k + 1) - 1), (1 : ℚ) / ((j : ℚ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) (fun _ _ _ => by positivity)
  have hpow := harmonic_pow_sub_one (Nat.log 2 k)
  have hlg : (Nat.log 2 k : ℚ) + 1 ≤ 2 * (lg k : ℚ) := by
    have hnat : Nat.log 2 k + 1 ≤ 2 * lg k := by
      unfold lg
      by_cases h0 : Nat.log 2 k = 0
      · simp [h0]
      · have : max 1 (Nat.log 2 k) = Nat.log 2 k := max_eq_right (by omega)
        omega
    exact_mod_cast hnat
  linarith

/-! ## Single-step lemmas for Algorithm 4 -/

/-- If `c` is a partial coloring with `0` uncolored edges, then `c` is a complete coloring. -/
lemma isColoring_of_uncolored_eq_zero {G : Multigraph} {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) (hu : G.uncolored c = 0) : G.IsColoring k c := by
  refine ⟨hc, fun j hj h0 => ?_⟩
  unfold uncolored at hu
  have hmem : j ∈ (Finset.range G.m).filter (fun j => c j = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h0⟩
  have hpos : 0 < ((Finset.range G.m).filter (fun j => c j = 0)).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  omega

/-- If Step 1 leaves at least one edge uncolored, then `2t < n`. -/
lemma step1_two_mul_t_lt {G : Multigraph} {k : ℕ} {D : Finset ℕ} {t : ℕ} {c₁ : ℕ → ℕ}
    (hans : G.IsAddAnswer k D t (.inr c₁)) (hu : 0 < G.uncolored c₁) : 2 * t < G.n := by
  by_contra hge
  have hzero := hans.2.2 (Or.inl (Nat.le_of_not_lt hge))
  omega

/-- From Step 1 (`u ≤ k(n - 1)/t`) and Step 2 (`IsReduceAnswer`), `2t |A| ≤ 48 n lg k`. -/
lemma step2_two_mul_t_card_le {G : Multigraph} {k t : ℕ} {D A : Finset ℕ} {c₁ : ℕ → ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hans : G.IsAddAnswer k D t (.inr c₁))
    (hred : G.IsReduceAnswer k t (G.uncolored c₁) A) :
    2 * t * A.card ≤ 48 * G.n * lg k := by
  have hk_pos : (0 : ℚ) < k := by positivity
  have ht_pos : (0 : ℚ) < t := by positivity
  have hu_le : (G.uncolored c₁ : ℚ) ≤ (k : ℚ) * ((G.n : ℚ) - 1) / (t : ℚ) := hans.2.1
  have hu_div : (G.uncolored c₁ : ℚ) / (k : ℚ) ≤ (G.n : ℚ) / (t : ℚ) := by
    rw [div_le_iff₀ hk_pos]
    calc (G.uncolored c₁ : ℚ)
        ≤ (k : ℚ) * ((G.n : ℚ) - 1) / (t : ℚ) := hu_le
      _ ≤ (k : ℚ) * (G.n : ℚ) / (t : ℚ) := by
          gcongr
          linarith
      _ = (G.n : ℚ) / (t : ℚ) * (k : ℚ) := by ring
  have hharm : (∑ j ∈ Finset.range k, (1 : ℚ) / ((j : ℚ) + 1)) ≤ 2 * (lg k : ℚ) :=
    harmonic_le_two_lg k
  have hharm_nn : (0 : ℚ) ≤ ∑ j ∈ Finset.range k, (1 : ℚ) / ((j : ℚ) + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hA_le : (A.card : ℚ) ≤ 24 * ((G.n : ℚ) / (t : ℚ)) * (lg k : ℚ) := by
    have hW : (G.n : ℚ) / (t : ℚ) + (G.uncolored c₁ : ℚ) / (k : ℚ) ≤ 2 * ((G.n : ℚ) / (t : ℚ)) := by
      linarith
    have hW_nn : (0 : ℚ) ≤ (G.n : ℚ) / (t : ℚ) + (G.uncolored c₁ : ℚ) / (k : ℚ) := by positivity
    calc (A.card : ℚ)
        ≤ 3 * (2 * ((G.n : ℚ) / (t : ℚ) + (G.uncolored c₁ : ℚ) / (k : ℚ))) *
            ∑ j ∈ Finset.range k, (1 : ℚ) / ((j : ℚ) + 1) := hred.2.2
      _ ≤ 3 * (2 * (2 * ((G.n : ℚ) / (t : ℚ)))) * (2 * (lg k : ℚ)) := by
            have h1 : 3 * (2 * ((G.n : ℚ) / (t : ℚ) + (G.uncolored c₁ : ℚ) / (k : ℚ))) ≤
                3 * (2 * (2 * ((G.n : ℚ) / (t : ℚ)))) := by linarith
            exact mul_le_mul h1 hharm hharm_nn (by positivity)
      _ = 24 * ((G.n : ℚ) / (t : ℚ)) * (lg k : ℚ) := by ring
  have hmul : ((2 * t * A.card : ℕ) : ℚ) ≤ ((48 * G.n * lg k : ℕ) : ℚ) := by
    push_cast
    have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
    calc 2 * (t : ℚ) * (A.card : ℚ)
        ≤ 2 * (t : ℚ) * (24 * ((G.n : ℚ) / (t : ℚ)) * (lg k : ℚ)) := by
          exact mul_le_mul_of_nonneg_left hA_le (by positivity)
      _ = 48 * (G.n : ℚ) * (lg k : ℚ) := by field_simp [ht_ne]; ring
  exact_mod_cast hmul

/-- After Step 2 returns `A`, the graph `H = inducedSubgraph G (Finset.range G.n \ A)` has no dense
set for `k` and `t`. -/
lemma step3_no_dense {G : Multigraph} {k t u : ℕ} {A : Finset ℕ}
    (ht : 1 ≤ t) (hred : G.IsReduceAnswer k t u A) :
    let H := inducedSubgraph G (Finset.range G.n \ A)
    ∀ S ⊆ Finset.range H.n, ¬ H.IsDense k t S := by
  intro H S hS hdense
  unfold IsDense at hdense
  have hsub : S ∩ (Finset.range G.n \ A) ⊆ Finset.range G.n \ A := Finset.inter_subset_right
  have hbound := hred.2.1 (S ∩ (Finset.range G.n \ A)) hsub
  have hcard : ((S ∩ (Finset.range G.n \ A)).card : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hfac : (0 : ℚ) ≤ (k : ℚ) * (1 - 1 / (t : ℚ)) := by
    have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hdiv : (1 : ℚ) / (t : ℚ) ≤ 1 := div_le_one_of_le₀ ht1 (by positivity)
    exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hdiv)
  have heq : (H.inducedEdges S : ℚ) = (G.inducedEdges (S ∩ (Finset.range G.n \ A)) : ℚ) := by
    exact_mod_cast inducedSubgraph_inducedEdges G (Finset.range G.n \ A) S
  have hle : (H.inducedEdges S : ℚ) ≤ (k : ℚ) * (1 - 1 / (t : ℚ)) * (S.card : ℚ) := by
    rw [heq]
    exact le_trans hbound (mul_le_mul_of_nonneg_left hcard hfac)
  linarith

/-- In Step 3, restricting `c₁` to `G - (D ∪ A)` gives a valid `IsColoringOff` for `H = G - A`
off `D \ A`. -/
lemma step3_restricted_coloringOff {G : Multigraph} (hG : G.IsValid) {k : ℕ} {D A : Finset ℕ}
    {c₁ : ℕ → ℕ} (hc₁ : G.ColorsOff k c₁ D) :
    let H := inducedSubgraph G (Finset.range G.n \ A)
    let c₀ : ℕ → ℕ := fun j => if G.IsMeeting (D \ A) j then 0 else c₁ j
    H.IsColoringOff k (restrictColoring G (Finset.range G.n \ A) c₀) (D \ A) := by
  intro H c₀
  have hc₀_part : G.IsPartialColoring k c₀ := by
    refine ⟨fun j hj => ?_, fun col h1 hk => ?_⟩
    · dsimp only [c₀]; split_ifs
      · exact Nat.zero_le k
      · exact hc₁.1.1 j hj
    · refine (hc₁.1.2 col h1 hk).mono fun j hj => ?_
      dsimp only [Set.mem_ofPred_eq, c₀] at hj ⊢
      split_ifs at hj
      · omega
      · exact hj
  refine ⟨isPartialColoring_restrict hc₀_part, fun i hi => ?_⟩
  have hi' : i < (keptEdgeIndices G (Finset.range G.n \ A)).length := by
    rwa [← inducedSubgraph_m_eq_kept_length]
  let j := (keptEdgeIndices G (Finset.range G.n \ A))[i]'hi'
  have hj_mem := (mem_keptEdgeIndices_iff G (Finset.range G.n \ A) j).mp (List.getElem_mem hi')
  have hj_lt : j < G.m := hj_mem.1
  have hj_in : G.IsInside (Finset.range G.n \ A) j := hj_mem.2
  have hj_notA : ¬ G.IsMeeting A j := (isInside_sdiff_iff_not_isMeeting hG A hj_lt).mp hj_in
  have hmeet_iff : H.IsMeeting (D \ A) i ↔ G.IsMeeting (D \ A) j := by
    unfold IsMeeting
    rw [inducedSubgraph_getElem? G (Finset.range G.n \ A) hi']
  unfold restrictColoring
  rw [List.getElem?_eq_getElem hi', Option.getD_some]
  change c₀ j ≠ 0 ↔ ¬ H.IsMeeting (D \ A) i
  rw [hmeet_iff]
  dsimp only [c₀]
  by_cases hDA : G.IsMeeting (D \ A) j
  · simp [hDA]
  · simp only [hDA, ↓reduceIte, not_false_eq_true, iff_true]
    refine hc₁.2 j hj_lt ?_
    intro hD
    obtain ⟨e, he, h1 | h2⟩ := Multigraph.isMeeting_iff.mp hD
    · have hnotA1 : e.1 ∉ A := fun h =>
        hj_notA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl h⟩)
      exact hDA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl (Finset.mem_sdiff.mpr ⟨h1, hnotA1⟩)⟩)
    · have hnotA2 : e.2 ∉ A := fun h =>
        hj_notA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr h⟩)
      exact hDA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr (Finset.mem_sdiff.mpr ⟨h2, hnotA2⟩)⟩)

/-- In Step 3, when no edge of `G - A` meets `D \ A`, restricting `c₁` to `G - A` already gives
`G.IsColoringOff k c_next A`. -/
lemma step3_no_meeting_coloringOff {G : Multigraph} {k : ℕ} {D A : Finset ℕ}
    {c₁ : ℕ → ℕ} (hc₁ : G.ColorsOff k c₁ D)
    (hno : ∀ j < G.m, ¬ G.IsMeeting A j → ¬ G.IsMeeting (D \ A) j) :
    G.IsColoringOff k (fun j => if G.IsMeeting A j then 0 else c₁ j) A := by
  refine ⟨⟨fun j hj => ?_, fun col h1 hk => ?_⟩, fun j hj => ?_⟩
  · dsimp only; split_ifs
    · exact Nat.zero_le k
    · exact hc₁.1.1 j hj
  · refine (hc₁.1.2 col h1 hk).mono fun j hj => ?_
    dsimp only [Set.mem_ofPred_eq] at hj ⊢
    split_ifs at hj
    · omega
    · exact hj
  · dsimp only; split_ifs with hA
    · simp [hA]
    · simp only [hA, not_false_eq_true, iff_true]
      refine hc₁.2 j hj ?_
      intro hD
      obtain ⟨e, he, h1 | h2⟩ := Multigraph.isMeeting_iff.mp hD
      · have hnotA1 : e.1 ∉ A := fun h =>
          hA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl h⟩)
        exact hno j hj hA (Multigraph.isMeeting_iff.mpr
          ⟨e, he, Or.inl (Finset.mem_sdiff.mpr ⟨h1, hnotA1⟩)⟩)
      · have hnotA2 : e.2 ∉ A := fun h =>
          hA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr h⟩)
        exact hno j hj hA (Multigraph.isMeeting_iff.mpr
          ⟨e, he, Or.inr (Finset.mem_sdiff.mpr ⟨h2, hnotA2⟩)⟩)

/-! ## Algorithm 4 (`PartitionRounds`) as a relation -/

/-- State at the start of a round of Algorithm 4 (`PartitionRounds`). -/
structure RoundState where
  D : Finset ℕ
  t : ℕ
  c : ℕ → ℕ

/-- Initial state of Algorithm 4: `D = V`, `t = 1`, empty coloring of `G - V`. -/
def roundInit (G : Multigraph) : RoundState :=
  { D := Finset.range G.n, t := 1, c := fun _ => 0 }

/-- Final outcome of Algorithm 4: either a violating set (`.inl S`) or a complete coloring
(`.inr c`). -/
abbrev RoundOutcome := Finset ℕ ⊕ (ℕ → ℕ)

/-- A `RoundOutcome` is valid for `G` and `k` if it is either a violating set of `G` for `k` or a
complete coloring of `G` with `k` colors. -/
def IsValidOutcome (G : Multigraph) (k : ℕ) : RoundOutcome → Prop
  | .inl S => G.IsViolatingSet k S
  | .inr c => G.IsColoring k c

/-- Result of one round: either stop with a `RoundOutcome`, or continue to the next `RoundState`. -/
abbrev RoundResult := RoundOutcome ⊕ RoundState

/-- One round of Algorithm 4 (Section 6.2), using any valid answers of
Theorem 4 (`IsAddAnswer`) and Theorem 5 (`IsReduceAnswer`).

The graph `H = G - A` of Step 3 is `inducedSubgraph G (Finset.range G.n \ A)`: it keeps the vertex
numbers `0, …, n - 1` of `G`, and the vertices of `A` stay as isolated vertices, where the paper
deletes them (`V(H) = V \ A`). The answers are the same. An isolated vertex adds no edge to a set,
so `H` still has no dense set (`step3_no_dense`), a violating set of `H` is a violating set of `G`,
and the bounds of Section 6.3 use only `|V(H)| ≤ n`. Keeping the numbers saves renumbering the
vertices in each round; the program does the same. -/
inductive RoundStep (G : Multigraph) (k : ℕ) (st : RoundState) : RoundResult → Prop
  /-- Step 1 returns a violating set `S`. -/
  | stop_violating {S : Finset ℕ} :
      G.IsAddAnswer k st.D st.t (.inl S) →
      RoundStep G k st (.inl (.inl S))
  /-- Step 1 returns a complete coloring `c₁` (`uncolored c₁ = 0`). -/
  | stop_coloring {c₁ : ℕ → ℕ} :
      G.IsAddAnswer k st.D st.t (.inr c₁) →
      G.uncolored c₁ = 0 →
      RoundStep G k st (.inl (.inr c₁))
  /-- Step 1 leaves uncolored edges, Step 2 returns `A`, and no edge of `G - A` meets `D \ A`. -/
  | cont_no_meeting {c₁ : ℕ → ℕ} {A : Finset ℕ} :
      G.IsAddAnswer k st.D st.t (.inr c₁) →
      0 < G.uncolored c₁ →
      G.IsReduceAnswer k st.t (G.uncolored c₁) A →
      (∀ j < G.m, ¬ G.IsMeeting A j → ¬ G.IsMeeting (st.D \ A) j) →
      RoundStep G k st (.inr
        { D := A, t := 2 * st.t, c := fun j => if G.IsMeeting A j then 0 else c₁ j })
  /-- Step 1 leaves uncolored edges, Step 2 returns `A`, some edge of `G - A` meets `D \ A`,
  and Step 3 returns a violating set `S` of `H = G - A`. -/
  | stop_step3_violating {c₁ : ℕ → ℕ} {A S : Finset ℕ} :
      G.IsAddAnswer k st.D st.t (.inr c₁) →
      0 < G.uncolored c₁ →
      G.IsReduceAnswer k st.t (G.uncolored c₁) A →
      (∃ j < G.m, ¬ G.IsMeeting A j ∧ G.IsMeeting (st.D \ A) j) →
      (inducedSubgraph G (Finset.range G.n \ A)).IsAddAnswer k (st.D \ A) st.t (.inl S) →
      RoundStep G k st (.inl (.inl S))
  /-- Step 1 leaves uncolored edges, Step 2 returns `A`, some edge of `G - A` meets `D \ A`,
  and Step 3 returns a coloring `c₂` of `H = G - A`. -/
  | cont_step3_coloring {c₁ c₂ : ℕ → ℕ} {A : Finset ℕ} :
      G.IsAddAnswer k st.D st.t (.inr c₁) →
      0 < G.uncolored c₁ →
      G.IsReduceAnswer k st.t (G.uncolored c₁) A →
      (∃ j < G.m, ¬ G.IsMeeting A j ∧ G.IsMeeting (st.D \ A) j) →
      (inducedSubgraph G (Finset.range G.n \ A)).IsAddAnswer k (st.D \ A) st.t (.inr c₂) →
      RoundStep G k st (.inr
        { D := A, t := 2 * st.t, c := liftColoring G (Finset.range G.n \ A) c₂ })

/-- States reached at the start of 0-indexed round `j` (after `j` completed continuing rounds). -/
inductive RoundReach (G : Multigraph) (k : ℕ) : ℕ → RoundState → Prop
  | init : RoundReach G k 0 (roundInit G)
  | step {j : ℕ} {st st' : RoundState} :
      RoundReach G k j st → RoundStep G k st (.inr st') → RoundReach G k (j + 1) st'

/-- Complete execution of Algorithm 4 starting from `st`, taking `rounds` rounds (counting the
stopping round) and returning `out`. -/
inductive RoundRun (G : Multigraph) (k : ℕ) : RoundState → ℕ → RoundOutcome → Prop
  | stop {st : RoundState} {out : RoundOutcome} :
      RoundStep G k st (.inl out) → RoundRun G k st 1 out
  | step {st st' : RoundState} {r : ℕ} {out : RoundOutcome} :
      RoundStep G k st (.inr st') → RoundRun G k st' r out → RoundRun G k st (r + 1) out

/-- The round invariant of Lemma 6.2 at the start of 0-indexed round `j`:
`D ⊆ V`, `t = 2^j`, `c` is a complete coloring of `G - D`, and `t |D| ≤ 48 n lg k`. -/
structure RoundInv (G : Multigraph) (k j : ℕ) (st : RoundState) : Prop where
  D_sub : st.D ⊆ Finset.range G.n
  t_eq : st.t = 2 ^ j
  coloring_off : G.IsColoringOff k st.c st.D
  t_mul_D_le : st.t * st.D.card ≤ 48 * G.n * lg k

/-! ## Proof of Lemma 6.2 -/

lemma roundInit_inv {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    RoundInv G k 0 (roundInit G) := by
  refine ⟨Finset.Subset.rfl, rfl, ⟨⟨fun _ _ => Nat.zero_le k, fun col h1 _ => ?_⟩, fun j hj => ?_⟩, ?_⟩
  · have hset : {j : ℕ | 0 = col} = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    dsimp only [roundInit]
    rw [hset]; exact isForest_empty G
  · have hmeet : G.IsMeeting (Finset.range G.n) j := by
      rw [Multigraph.isMeeting_iff]
      exact ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj,
        Or.inl (Finset.mem_range.mpr (hG _ (List.getElem_mem hj)).1)⟩
    simp [roundInit, hmeet]
  · dsimp only [roundInit]
    rw [Finset.card_range, one_mul]
    have hlg := lg_pos k
    calc G.n = 1 * G.n * 1 := by ring
      _ ≤ 48 * G.n * lg k := by
          have h1 : 1 * G.n ≤ 48 * G.n := Nat.mul_le_mul_right G.n (by omega)
          exact Nat.mul_le_mul h1 hlg

lemma roundStep_cont_inv {G : Multigraph} (hG : G.IsValid) {k j : ℕ} {st st' : RoundState}
    (hk : 1 ≤ k) (hinv : RoundInv G k j st) (hstep : RoundStep G k st (.inr st')) :
    RoundInv G k (j + 1) st' ∧ 2 * st.t < G.n := by
  have ht_pos : 1 ≤ st.t := by rw [hinv.t_eq]; exact Nat.one_le_pow j 2 (by norm_num)
  cases hstep with
  | cont_no_meeting hans hu hred hno =>
    refine ⟨⟨hred.1, by rw [hinv.t_eq, pow_succ'],
      step3_no_meeting_coloringOff hans.1 hno,
      step2_two_mul_t_card_le hk ht_pos hans hred⟩, step1_two_mul_t_lt hans hu⟩
  | cont_step3_coloring hans hu hred _ hansH =>
    have hnodense := step3_no_dense ht_pos hred
    have huH : (inducedSubgraph G (Finset.range G.n \ _)).uncolored _ = 0 :=
      hansH.2.2 (Or.inr hnodense)
    have hc₂ : (inducedSubgraph G (Finset.range G.n \ _)).IsColoring k _ :=
      isColoring_of_uncolored_eq_zero hansH.1.1 huH
    refine ⟨⟨hred.1, by rw [hinv.t_eq, pow_succ'],
      isColoringOff_lift hG hc₂,
      step2_two_mul_t_card_le hk ht_pos hans hred⟩, step1_two_mul_t_lt hans hu⟩

lemma roundStep_stop_correct {G : Multigraph} {k : ℕ} {st : RoundState} {out : RoundOutcome}
    (hstep : RoundStep G k st (.inl out)) : IsValidOutcome G k out := by
  cases hstep with
  | stop_violating hans => exact hans
  | stop_coloring hans hu => exact isColoring_of_uncolored_eq_zero hans.1.1 hu
  | stop_step3_violating _ _ _ _ hansH => exact inducedSubgraph_isViolatingSet hansH

lemma roundStep_must_stop_of_two_mul_t_ge {G : Multigraph} {k : ℕ} {st st' : RoundState}
    (hge : G.n ≤ 2 * st.t) (hstep : RoundStep G k st (.inr st')) : False := by
  cases hstep with
  | cont_no_meeting hans hu _ _ => exact absurd (step1_two_mul_t_lt hans hu) (not_lt.mpr hge)
  | cont_step3_coloring hans hu _ _ _ => exact absurd (step1_two_mul_t_lt hans hu) (not_lt.mpr hge)

/-- Every state reached at the start of 0-indexed round `j` satisfies `RoundInv` and
`j < Nat.clog 2 G.n`. -/
lemma roundReach_inv {G : Multigraph} (hG : G.IsValid) (hn : 2 ≤ G.n) {k : ℕ} (hk : 1 ≤ k)
    {j : ℕ} {st : RoundState} (hr : RoundReach G k j st) :
    RoundInv G k j st ∧ j < Nat.clog 2 G.n := by
  induction hr with
  | init =>
    have hclog_pos : 0 < Nat.clog 2 G.n := by
      by_contra h0
      have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) G.n
      have hc0 : Nat.clog 2 G.n = 0 := by omega
      rw [hc0] at hpow
      omega
    exact ⟨roundInit_inv hG k, hclog_pos⟩
  | @step j st st' _ hstep ih =>
    have ⟨hinv', h2t⟩ := roundStep_cont_inv hG hk ih.1 hstep
    have hpow_lt : 2 ^ (j + 1) < G.n := by
      rw [pow_succ', ← ih.1.t_eq]; exact h2t
    have hle_pow : G.n ≤ 2 ^ Nat.clog 2 G.n := Nat.le_pow_clog (by norm_num) G.n
    have hlt_pow : 2 ^ (j + 1) < 2 ^ Nat.clog 2 G.n := lt_of_lt_of_le hpow_lt hle_pow
    have hlt : j + 1 < Nat.clog 2 G.n :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
    exact ⟨hinv', hlt⟩

private lemma roundRun_correct_and_bound {G : Multigraph} (hG : G.IsValid) (hn : 2 ≤ G.n)
    {k : ℕ} (hk : 1 ≤ k) {j : ℕ} {st : RoundState} {rounds : ℕ} {out : RoundOutcome}
    (hreach : RoundReach G k j st) (hrun : RoundRun G k st rounds out) :
    j + rounds ≤ Nat.clog 2 G.n ∧ IsValidOutcome G k out := by
  induction hrun generalizing j with
  | stop hstep =>
    have ⟨_, hlt⟩ := roundReach_inv hG hn hk hreach
    exact ⟨by omega, roundStep_stop_correct hstep⟩
  | step hstep _ ih =>
    have ⟨hbound, hcorr⟩ := ih (RoundReach.step hreach hstep)
    exact ⟨by omega, hcorr⟩

/-- **Lemma 6.2** (Round invariant and termination of Algorithm 4, Section 6.2). For a valid
multigraph `G` with `n ≥ 2` vertices and `k ≥ 1`:
1. At the start of every reached round `j`, `D ⊆ V`, `t = 2^j`, `c` is a complete coloring of
   `G - D`, `t |D| ≤ 48 n lg k`, and `j < ⌈log₂ n⌉`.
2. Any run of Algorithm 4 from `roundInit G` takes at most `⌈log₂ n⌉` rounds and returns either a
   violating set of `G` or a complete coloring of `G` with `k` colors. -/
theorem lemma_6_2 {G : Multigraph} (hG : G.IsValid) (hn : 2 ≤ G.n) {k : ℕ} (hk : 1 ≤ k) :
    (∀ j st, RoundReach G k j st → RoundInv G k j st ∧ j < Nat.clog 2 G.n) ∧
    (∀ rounds out, RoundRun G k (roundInit G) rounds out →
      rounds ≤ Nat.clog 2 G.n ∧ IsValidOutcome G k out) := by
  refine ⟨fun _ _ hr => roundReach_inv hG hn hk hr, fun rounds out hrun => ?_⟩
  have h := roundRun_correct_and_bound hG hn hk RoundReach.init hrun
  simpa using h

end Arboricity.Full
