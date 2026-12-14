module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Young's bound for greedy set cover

This file formalizes N. E. Young's harmonic-number approximation bound for the greedy set-cover
algorithm against any fractional set cover, used in Lemma 5.6 (Section 5).

Given a finite universe of items `U`, a finite index set `I` of sets `sets i` with nonnegative
rational costs `cost i`, and a bound `k` such that every set `sets i` contains at most `k` items
of `U`:

* A *fractional cover* (`IsFractionalCover`) assigns a nonnegative rational weight `x i` to each
  set `i ∈ I` so that for every item `u ∈ U`, the weights of the sets containing `u` sum to at
  least `1`.
* A *greedy run* (`IsGreedyRun`) repeatedly selects a set `c ∈ I` that covers at least one
  uncovered item and minimizes the cost per newly covered item `cost c / |(sets c) ∩ U|`, removing
  its items from `U`, until no set in `I` covers any remaining item. Any tie-breaking rule is
  allowed.
* A *unit-cost greedy run* (`IsUnitGreedyRun`) specializes this to unit costs: at each step it
  selects a set `c ∈ I` covering the maximum positive number of remaining items.

We prove via the charging argument (`setCharge`) that:

* `greedy_cost_le`: the total cost of any greedy run is at most
  `harmonic k * ∑ i ∈ I, cost i * x i` for every fractional cover `x`.
* `unit_greedy_card_le`: in the unit-cost case, the number of chosen sets is at most
  `harmonic k * ∑ i ∈ I, x i` for every fractional cover `x`.

We also prove that every greedy run has no duplicate choices (`IsGreedyRun.nodup`), covers every
item in `U` whenever a fractional cover exists (`IsGreedyRun.covers_of_fractionalCover`), and
that at least one greedy run always exists (`exists_greedyRun`, `exists_unitGreedyRun`).

## References

* Neal E. Young, *Greedy Set-Cover Algorithms*,
  <https://www.cs.ucr.edu/~neal/publication/Young16SetCover.pdf>,
  Theorem 1 (p. 1) and the remark on fractional covers after the proof of Theorem 2 (p. 2).
-/

namespace Arboricity.SetCover

section HarmonicHelpers

/-- Harmonic numbers are nonnegative. -/
public lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    have hpos : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith

/-- Harmonic numbers are monotone. -/
public lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [harmonic_succ]
    have hpos : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith

/-- `harmonic k = ∑ j ∈ Finset.Icc 1 k, (1 : ℚ) / j`. -/
public lemma harmonic_eq_sum_Icc (k : ℕ) :
    harmonic k = ∑ j ∈ Finset.Icc 1 k, (1 : ℚ) / (j : ℚ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, ih, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), one_div, add_comm]

private lemma add_div_le_harmonic_sub (r₁ d : ℕ) :
    (d : ℚ) / ((r₁ + d : ℕ) : ℚ) + harmonic r₁ ≤ harmonic (r₁ + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsucc : r₁ + (d + 1) = (r₁ + d) + 1 := by omega
    rw [hsucc, harmonic_succ]
    have hsplit : ((d + 1 : ℕ) : ℚ) / (((r₁ + d) + 1 : ℕ) : ℚ) =
        (d : ℚ) / (((r₁ + d) + 1 : ℕ) : ℚ) + (((r₁ + d) + 1 : ℕ) : ℚ)⁻¹ := by
      push_cast
      rw [add_div, one_div]
    rw [hsplit]
    suffices h : (d : ℚ) / (((r₁ + d) + 1 : ℕ) : ℚ) + harmonic r₁ ≤ harmonic (r₁ + d) by linarith
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hpos : (0 : ℚ) < ((r₁ + d : ℕ) : ℚ) := by exact_mod_cast (show 0 < r₁ + d by omega)
      have hle : ((r₁ + d : ℕ) : ℚ) ≤ (((r₁ + d) + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show r₁ + d ≤ (r₁ + d) + 1 by omega)
      have hdiv : (d : ℚ) / (((r₁ + d) + 1 : ℕ) : ℚ) ≤ (d : ℚ) / ((r₁ + d : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) hpos hle
      linarith

end HarmonicHelpers

@[expose] public section

variable {α ι : Type*} [DecidableEq α]

/-- The items of `U` still uncovered after selecting the sequence of sets `chosen`. -/
def uncovered (U : Finset α) (sets : ι → Finset α) (chosen : List ι) : Finset α :=
  chosen.foldl (fun R i => R \ sets i) U

/-- A *fractional cover* of `U` by the sets `{sets i | i ∈ I}`: nonnegative rational weights on
`I` such that for every item `u ∈ U`, the weights of the sets containing `u` sum to at least `1`.
-/
def IsFractionalCover (U : Finset α) (I : Finset ι) (sets : ι → Finset α)
    (x : ι → ℚ) : Prop :=
  (∀ i ∈ I, 0 ≤ x i) ∧ ∀ u ∈ U, 1 ≤ ∑ i ∈ I.filter (fun i => u ∈ sets i), x i

/-- A *greedy run* of the set-cover algorithm on remaining universe `U` with index set `I`, sets
`sets`, and costs `cost`: at each step, a set `c ∈ I` covering at least one remaining item with
minimum cost per newly covered item is selected, until no set in `I` covers any remaining item.
Any tie-breaking rule is allowed. -/
inductive IsGreedyRun (I : Finset ι) (sets : ι → Finset α) (cost : ι → ℚ) :
    Finset α → List ι → Prop
  | nil {U : Finset α} :
      (∀ j ∈ I, sets j ∩ U = ∅) →
      IsGreedyRun I sets cost U []
  | cons {U : Finset α} {c : ι} {rest : List ι} :
      c ∈ I →
      (sets c ∩ U).Nonempty →
      (∀ j ∈ I, (sets j ∩ U).Nonempty →
        cost c / ((sets c ∩ U).card : ℚ) ≤ cost j / ((sets j ∩ U).card : ℚ)) →
      IsGreedyRun I sets cost (U \ sets c) rest →
      IsGreedyRun I sets cost U (c :: rest)

/-- A *unit-cost greedy run* on remaining universe `U` with index set `I` and sets `sets`: at each
step, a set `c ∈ I` covering the maximum (positive) number of remaining items is selected, until
no set in `I` covers any remaining item. Any tie-breaking rule is allowed. -/
inductive IsUnitGreedyRun (I : Finset ι) (sets : ι → Finset α) :
    Finset α → List ι → Prop
  | nil {U : Finset α} :
      (∀ j ∈ I, sets j ∩ U = ∅) →
      IsUnitGreedyRun I sets U []
  | cons {U : Finset α} {c : ι} {rest : List ι} :
      c ∈ I →
      (sets c ∩ U).Nonempty →
      (∀ j ∈ I, (sets j ∩ U).card ≤ (sets c ∩ U).card) →
      IsUnitGreedyRun I sets (U \ sets c) rest →
      IsUnitGreedyRun I sets U (c :: rest)

end

section UncoveredLemmas

variable {α ι : Type*} [DecidableEq α]

@[simp] public lemma uncovered_nil (U : Finset α) (sets : ι → Finset α) :
    uncovered U sets [] = U := rfl

@[simp] public lemma uncovered_cons (U : Finset α) (sets : ι → Finset α) (c : ι) (rest : List ι) :
    uncovered U sets (c :: rest) = uncovered (U \ sets c) sets rest := rfl

public lemma uncovered_append_singleton (U : Finset α) (sets : ι → Finset α)
    (xs : List ι) (c : ι) :
    uncovered U sets (xs ++ [c]) = uncovered U sets xs \ sets c := by
  simp [uncovered]

public lemma mem_uncovered {U : Finset α} {sets : ι → Finset α} {chosen : List ι} {u : α} :
    u ∈ uncovered U sets chosen ↔ u ∈ U ∧ ∀ i ∈ chosen, u ∉ sets i := by
  induction chosen generalizing U with
  | nil => simp [uncovered]
  | cons c rest ih =>
    simp only [uncovered_cons, ih, Finset.mem_sdiff, List.mem_cons, forall_eq_or_imp]
    tauto

public lemma uncovered_subset (U : Finset α) (sets : ι → Finset α) (chosen : List ι) :
    uncovered U sets chosen ⊆ U := fun _ hu => (mem_uncovered.mp hu).1

end UncoveredLemmas

section CharacterizationAndProperties

variable {α ι : Type*} [DecidableEq α]

/-- Step-by-step characterization of `IsGreedyRun`. -/
public lemma isGreedyRun_iff {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {chosen : List ι} :
    IsGreedyRun I sets cost U chosen ↔
      (∀ (t : ℕ) (ht : t < chosen.length),
        let R := uncovered U sets (chosen.take t)
        let c := chosen[t]
        c ∈ I ∧
        (sets c ∩ R).Nonempty ∧
        ∀ j ∈ I, (sets j ∩ R).Nonempty →
          cost c / ((sets c ∩ R).card : ℚ) ≤ cost j / ((sets j ∩ R).card : ℚ)) ∧
      (∀ j ∈ I, sets j ∩ uncovered U sets chosen = ∅) := by
  induction chosen generalizing U with
  | nil =>
    constructor
    · intro h
      cases h with
      | nil hterm => exact ⟨fun t ht => by simp at ht, hterm⟩
    · rintro ⟨_, hterm⟩
      exact IsGreedyRun.nil hterm
  | cons c rest ih =>
    constructor
    · intro h
      cases h with
      | cons hc hN hmin hrest =>
        obtain ⟨hsteps, hterm⟩ := ih.mp hrest
        refine ⟨fun t ht => ?_, ?_⟩
        · cases t with
          | zero => exact ⟨hc, hN, hmin⟩
          | succ t => exact hsteps t (Nat.lt_of_succ_lt_succ ht)
        · simpa [uncovered_cons] using hterm
    · rintro ⟨hsteps, hterm⟩
      have h0 := hsteps 0 (by simp)
      refine IsGreedyRun.cons h0.1 h0.2.1 h0.2.2 ?_
      refine ih.mpr ⟨fun t ht => ?_, ?_⟩
      · exact hsteps (t + 1) (Nat.succ_lt_succ ht)
      · simpa [uncovered_cons] using hterm

/-- A unit-cost greedy run is equivalent to a general greedy run with constant cost `1`. -/
public lemma isUnitGreedyRun_iff {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {chosen : List ι} :
    IsUnitGreedyRun I sets U chosen ↔ IsGreedyRun I sets (fun _ => 1) U chosen := by
  induction chosen generalizing U with
  | nil =>
    constructor
    · rintro ⟨hterm⟩; exact IsGreedyRun.nil hterm
    · rintro ⟨hterm⟩; exact IsUnitGreedyRun.nil hterm
  | cons c rest ih =>
    constructor
    · intro h
      cases h with
      | cons hc hN hmax hrest =>
        refine IsGreedyRun.cons hc hN (fun j hj hjN => ?_) (ih.mp hrest)
        have hpos : (0 : ℚ) < ((sets j ∩ U).card : ℚ) := by
          exact_mod_cast Finset.card_pos.mpr hjN
        have hle : ((sets j ∩ U).card : ℚ) ≤ ((sets c ∩ U).card : ℚ) := by
          exact_mod_cast hmax j hj
        exact div_le_div_of_nonneg_left zero_le_one hpos hle
    · intro h
      cases h with
      | cons hc hN hmin hrest =>
        refine IsUnitGreedyRun.cons hc hN (fun j hj => ?_) (ih.mpr hrest)
        by_cases hjN : (sets j ∩ U).Nonempty
        · have hdiv := hmin j hj hjN
          have hcpos : (0 : ℚ) < ((sets c ∩ U).card : ℚ) := by
            exact_mod_cast Finset.card_pos.mpr hN
          have hjpos : (0 : ℚ) < ((sets j ∩ U).card : ℚ) := by
            exact_mod_cast Finset.card_pos.mpr hjN
          have hle : ((sets j ∩ U).card : ℚ) ≤ ((sets c ∩ U).card : ℚ) := by
            have h1 := (div_le_div_iff₀ hcpos hjpos).mp hdiv
            linarith
          exact_mod_cast hle
        · rw [Finset.not_nonempty_iff_eq_empty.mp hjN, Finset.card_empty]
          exact Nat.zero_le _

/-- Step-by-step characterization of `IsUnitGreedyRun`. -/
public lemma isUnitGreedyRun_iff_steps {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {chosen : List ι} :
    IsUnitGreedyRun I sets U chosen ↔
      (∀ (t : ℕ) (ht : t < chosen.length),
        let R := uncovered U sets (chosen.take t)
        let c := chosen[t]
        c ∈ I ∧
        (sets c ∩ R).Nonempty ∧
        ∀ j ∈ I, (sets j ∩ R).card ≤ (sets c ∩ R).card) ∧
      (∀ j ∈ I, sets j ∩ uncovered U sets chosen = ∅) := by
  induction chosen generalizing U with
  | nil =>
    constructor
    · rintro ⟨hterm⟩; exact ⟨fun t ht => by simp at ht, hterm⟩
    · rintro ⟨_, hterm⟩; exact IsUnitGreedyRun.nil hterm
  | cons c rest ih =>
    constructor
    · intro h
      cases h with
      | cons hc hN hmax hrest =>
        obtain ⟨hsteps, hterm⟩ := ih.mp hrest
        refine ⟨fun t ht => ?_, ?_⟩
        · cases t with
          | zero => exact ⟨hc, hN, hmax⟩
          | succ t => exact hsteps t (Nat.lt_of_succ_lt_succ ht)
        · simpa [uncovered_cons] using hterm
    · rintro ⟨hsteps, hterm⟩
      have h0 := hsteps 0 (by simp)
      refine IsUnitGreedyRun.cons h0.1 h0.2.1 h0.2.2 ?_
      refine ih.mpr ⟨fun t ht => ?_, ?_⟩
      · exact hsteps (t + 1) (Nat.succ_lt_succ ht)
      · simpa [uncovered_cons] using hterm

/-- Every set selected in a greedy run belongs to `I`. -/
public lemma IsGreedyRun.subset_indices {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {chosen : List ι}
    (h : IsGreedyRun I sets cost U chosen) : ∀ i ∈ chosen, i ∈ I := by
  induction h with
  | nil => simp
  | cons hc _ _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact hc
    · exact ih i hi'

private lemma IsGreedyRun.not_mem_of_disjoint {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {chosen : List ι} {x : ι}
    (h : IsGreedyRun I sets cost U chosen) (hdisj : sets x ∩ U = ∅) : x ∉ chosen := by
  induction h with
  | nil => simp
  | @cons U c rest _ hN _ _ ih =>
    intro hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hN.ne_empty hdisj
    · apply ih _ hx'
      ext u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      rintro ⟨hux, huU, _⟩
      have : u ∈ sets x ∩ U := Finset.mem_inter.mpr ⟨hux, huU⟩
      rw [hdisj] at this
      exact Finset.notMem_empty u this

/-- No set is selected twice during a greedy run. -/
public lemma IsGreedyRun.nodup {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {chosen : List ι}
    (h : IsGreedyRun I sets cost U chosen) : chosen.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons U c rest _ _ _ hrest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    refine hrest.not_mem_of_disjoint ?_
    ext u
    simp

/-- A greedy run covers every coverable item of `U`. -/
public lemma IsGreedyRun.covers_coverable {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {chosen : List ι}
    (h : IsGreedyRun I sets cost U chosen) {u : α} (hu : u ∈ U)
    (hcov : ∃ i ∈ I, u ∈ sets i) : ∃ i ∈ chosen, u ∈ sets i := by
  by_contra hnot
  push Not at hnot
  have hunc : u ∈ uncovered U sets chosen := mem_uncovered.mpr ⟨hu, hnot⟩
  obtain ⟨j, hjI, huj⟩ := hcov
  have hterm := (isGreedyRun_iff.mp h).2 j hjI
  have : u ∈ sets j ∩ uncovered U sets chosen := Finset.mem_inter.mpr ⟨huj, hunc⟩
  rw [hterm] at this
  exact Finset.notMem_empty u this

/-- If `U` admits a fractional cover, then every greedy run covers all of `U`. -/
public lemma IsGreedyRun.covers_of_fractionalCover {U : Finset α} {I : Finset ι}
    {sets : ι → Finset α} {cost : ι → ℚ} {chosen : List ι} {x : ι → ℚ}
    (h : IsGreedyRun I sets cost U chosen) (hfc : IsFractionalCover U I sets x) :
    ∀ u ∈ U, ∃ i ∈ chosen, u ∈ sets i := by
  intro u hu
  apply h.covers_coverable hu
  by_contra hnone
  push Not at hnone
  have hfilt : I.filter (fun i => u ∈ sets i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact hnone i
  have h1 := hfc.2 u hu
  rw [hfilt, Finset.sum_empty] at h1
  linarith

/-- For every set-cover instance, at least one greedy run exists. -/
public theorem exists_greedyRun (U : Finset α) (I : Finset ι) (sets : ι → Finset α)
    (cost : ι → ℚ) : ∃ chosen : List ι, IsGreedyRun I sets cost U chosen := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    let active := I.filter (fun i => (sets i ∩ U).Nonempty)
    by_cases hact : active.Nonempty
    · obtain ⟨c, hc_mem, hc_min⟩ :=
        Finset.exists_min_image active (fun i => cost i / ((sets i ∩ U).card : ℚ)) hact
      have hcI : c ∈ I := (Finset.mem_filter.mp hc_mem).1
      have hcN : (sets c ∩ U).Nonempty := (Finset.mem_filter.mp hc_mem).2
      have hcard : (U \ sets c).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
        obtain ⟨u, hu⟩ := hcN
        have huU : u ∈ U := (Finset.mem_inter.mp hu).2
        rw [← heq] at huU
        exact (Finset.mem_sdiff.mp huU).2 (Finset.mem_inter.mp hu).1
      obtain ⟨rest, hrest⟩ := ih (U \ sets c).card hcard (U \ sets c) rfl
      refine ⟨c :: rest, IsGreedyRun.cons hcI hcN ?_ hrest⟩
      intro j hj hjN
      exact hc_min j (Finset.mem_filter.mpr ⟨hj, hjN⟩)
    · refine ⟨[], IsGreedyRun.nil ?_⟩
      intro j hj
      by_contra hne
      have hjN : (sets j ∩ U).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hact ⟨j, Finset.mem_filter.mpr ⟨hj, hjN⟩⟩

/-- For every unit-cost set-cover instance, at least one unit-cost greedy run exists. -/
public theorem exists_unitGreedyRun (U : Finset α) (I : Finset ι) (sets : ι → Finset α) :
    ∃ chosen : List ι, IsUnitGreedyRun I sets U chosen := by
  obtain ⟨chosen, h⟩ := exists_greedyRun U I sets (fun _ => 1)
  exact ⟨chosen, isUnitGreedyRun_iff.mpr h⟩

/-- Every set selected in a unit-cost greedy run belongs to `I`. -/
public lemma IsUnitGreedyRun.subset_indices {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {chosen : List ι} (h : IsUnitGreedyRun I sets U chosen) : ∀ i ∈ chosen, i ∈ I :=
  (isUnitGreedyRun_iff.mp h).subset_indices

/-- No set is selected twice during a unit-cost greedy run. -/
public lemma IsUnitGreedyRun.nodup {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {chosen : List ι} (h : IsUnitGreedyRun I sets U chosen) : chosen.Nodup :=
  (isUnitGreedyRun_iff.mp h).nodup

/-- A unit-cost greedy run covers every coverable item of `U`. -/
public lemma IsUnitGreedyRun.covers_coverable {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {chosen : List ι} (h : IsUnitGreedyRun I sets U chosen) {u : α} (hu : u ∈ U)
    (hcov : ∃ i ∈ I, u ∈ sets i) : ∃ i ∈ chosen, u ∈ sets i :=
  (isUnitGreedyRun_iff.mp h).covers_coverable hu hcov

/-- If `U` admits a fractional cover, then every unit-cost greedy run covers all of `U`. -/
public lemma IsUnitGreedyRun.covers_of_fractionalCover {U : Finset α} {I : Finset ι}
    {sets : ι → Finset α} {chosen : List ι} {x : ι → ℚ}
    (h : IsUnitGreedyRun I sets U chosen) (hfc : IsFractionalCover U I sets x) :
    ∀ u ∈ U, ∃ i ∈ chosen, u ∈ sets i :=
  (isUnitGreedyRun_iff.mp h).covers_of_fractionalCover hfc

end CharacterizationAndProperties

section ChargingProof

variable {α ι : Type*} [DecidableEq α]

/-- Total price charged to the items of `sets s` during the greedy run `chosen` starting from
remaining universe `U`. At each step choosing `c`, every newly covered item `u ∈ sets c ∩ U` is
charged `cost c / |(sets c) ∩ U|`. -/
private def setCharge (U : Finset α) (sets : ι → Finset α) (cost : ι → ℚ) : List ι → ι → ℚ
  | [], _ => 0
  | c :: rest, s =>
      ((sets s ∩ (sets c ∩ U)).card : ℚ) * (cost c / ((sets c ∩ U).card : ℚ)) +
        setCharge (U \ sets c) sets cost rest s

private lemma isFractionalCover_subset {U V : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {x : ι → ℚ} (hsub : V ⊆ U) (h : IsFractionalCover U I sets x) :
    IsFractionalCover V I sets x :=
  ⟨h.1, fun u hu => h.2 u (hsub hu)⟩

private lemma step_cost_le_sum_charge {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {x : ι → ℚ} {c : ι}
    (hfc : IsFractionalCover U I sets x) (hcost : 0 ≤ cost c) (hN : (sets c ∩ U).Nonempty) :
    cost c ≤ ∑ s ∈ I, x s *
      (((sets s ∩ (sets c ∩ U)).card : ℚ) * (cost c / ((sets c ∩ U).card : ℚ))) := by
  set N := sets c ∩ U
  set p : ℚ := cost c / (N.card : ℚ)
  have hNpos : (0 : ℚ) < (N.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hN
  have hp_nonneg : 0 ≤ p := div_nonneg hcost hNpos.le
  have hcost_eq : cost c = ∑ _u ∈ N, p := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
  have hle : ∑ _u ∈ N, p ≤
      ∑ u ∈ N, (∑ s ∈ I.filter (fun s => u ∈ sets s), x s) * p := by
    refine Finset.sum_le_sum fun u hu => ?_
    have huU : u ∈ U := (Finset.mem_inter.mp hu).2
    have h1 : 1 ≤ ∑ s ∈ I.filter (fun s => u ∈ sets s), x s := hfc.2 u huU
    nlinarith
  have hswap :
      ∑ u ∈ N, (∑ s ∈ I.filter (fun s => u ∈ sets s), x s) * p =
        ∑ s ∈ I, x s * (((sets s ∩ N).card : ℚ) * p) := by
    calc ∑ u ∈ N, (∑ s ∈ I.filter (fun s => u ∈ sets s), x s) * p
        = ∑ u ∈ N, ∑ s ∈ I, (if u ∈ sets s then x s * p else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ s ∈ I, ∑ u ∈ N, (if u ∈ sets s then x s * p else 0) := Finset.sum_comm
      _ = ∑ s ∈ I, x s * (((sets s ∩ N).card : ℚ) * p) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : N.filter (fun u => u ∈ sets s) = sets s ∩ N := by
              ext u; simp [and_comm]
            rw [hfilt]; ring
  linarith

/-- The total cost of a greedy run is bounded by the fractional-cover weighted sum of set charges.
-/
private lemma sum_cost_le_sum_setCharge {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {x : ι → ℚ} {chosen : List ι}
    (hcost : ∀ i ∈ I, 0 ≤ cost i)
    (hfc : IsFractionalCover U I sets x)
    (hrun : IsGreedyRun I sets cost U chosen) :
    (chosen.map cost).sum ≤ ∑ s ∈ I, x s * setCharge U sets cost chosen s := by
  induction hrun with
  | nil => simp [setCharge]
  | @cons U c rest hc hN _ hrest ih =>
    simp only [List.map_cons, List.sum_cons, setCharge]
    have hstep := step_cost_le_sum_charge hfc (hcost c hc) hN
    have hih := ih (isFractionalCover_subset Finset.sdiff_subset hfc)
    have hsplit :
        ∑ s ∈ I, x s *
          (((sets s ∩ (sets c ∩ U)).card : ℚ) * (cost c / ((sets c ∩ U).card : ℚ)) +
            setCharge (U \ sets c) sets cost rest s) =
        ∑ s ∈ I, x s *
          (((sets s ∩ (sets c ∩ U)).card : ℚ) * (cost c / ((sets c ∩ U).card : ℚ))) +
        ∑ s ∈ I, x s * setCharge (U \ sets c) sets cost rest s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => mul_add _ _ _
    linarith

private lemma card_inter_split (A B U : Finset α) :
    (A ∩ U).card = (A ∩ (B ∩ U)).card + (A ∩ (U \ B)).card := by
  have hunion : A ∩ (B ∩ U) ∪ A ∩ (U \ B) = A ∩ U := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (A ∩ (B ∩ U)) (A ∩ (U \ B)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).2
      (Finset.mem_inter.mp (Finset.mem_inter.mp hu1).2).1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The total price charged to the items of any set `s ∈ I` is at most
`harmonic |(sets s) ∩ U| * cost s`. -/
private lemma setCharge_le_harmonic_mul_cost {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {cost : ι → ℚ} {chosen : List ι}
    (hrun : IsGreedyRun I sets cost U chosen) {s : ι} (hs : s ∈ I) (hcost : 0 ≤ cost s) :
    setCharge U sets cost chosen s ≤ harmonic (sets s ∩ U).card * cost s := by
  induction hrun with
  | nil =>
    simp only [setCharge]
    exact mul_nonneg (harmonic_nonneg _) hcost
  | @cons U c rest _ _ hmin _ ih =>
    simp only [setCharge]
    set r₀ := (sets s ∩ U).card
    set d := (sets s ∩ (sets c ∩ U)).card
    set r₁ := (sets s ∩ (U \ sets c)).card
    have hsplit : r₀ = d + r₁ := card_inter_split (sets s) (sets c) U
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have hr : r₀ = r₁ := by omega
      rw [hd, hr]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ih
    · have hr₀_pos : 0 < r₀ := by omega
      have hsN : (sets s ∩ U).Nonempty := Finset.card_pos.mp hr₀_pos
      have hgreedy : cost c / ((sets c ∩ U).card : ℚ) ≤ cost s / (r₀ : ℚ) := hmin s hs hsN
      have hterm : (d : ℚ) * (cost c / ((sets c ∩ U).card : ℚ)) ≤
          ((d : ℚ) / (r₀ : ℚ)) * cost s := by
        calc (d : ℚ) * (cost c / ((sets c ∩ U).card : ℚ))
            ≤ (d : ℚ) * (cost s / (r₀ : ℚ)) :=
              mul_le_mul_of_nonneg_left hgreedy (Nat.cast_nonneg d)
          _ = ((d : ℚ) / (r₀ : ℚ)) * cost s := by ring
      have hharm : (d : ℚ) / (r₀ : ℚ) + harmonic r₁ ≤ harmonic r₀ := by
        have h := add_div_le_harmonic_sub r₁ d
        have hcomm : r₁ + d = r₀ := by omega
        rwa [hcomm] at h
      have hmul : ((d : ℚ) / (r₀ : ℚ) + harmonic r₁) * cost s ≤ harmonic r₀ * cost s :=
        mul_le_mul_of_nonneg_right hharm hcost
      linarith

/-- **Young's bound for greedy set cover against any fractional cover**
(N. E. Young, *Greedy Set-Cover Algorithms*, Theorem 1, p. 1, and remark on fractional covers
after the proof of Theorem 2, p. 2).

If every set `sets i` (`i ∈ I`) has nonnegative cost `cost i` and contains at most `k` items of
`U`, `x` is a fractional cover of `U`, and `chosen` is any greedy run (with arbitrary
tie-breaking), then the total cost of the chosen sets is at most
`harmonic k * ∑ i ∈ I, cost i * x i`. -/
public theorem greedy_cost_le
    {U : Finset α} {I : Finset ι} {sets : ι → Finset α} {cost : ι → ℚ}
    {x : ι → ℚ} {chosen : List ι} {k : ℕ}
    (hcost : ∀ i ∈ I, 0 ≤ cost i)
    (hsize : ∀ i ∈ I, (sets i ∩ U).card ≤ k)
    (hcover : IsFractionalCover U I sets x)
    (hrun : IsGreedyRun I sets cost U chosen) :
    (chosen.map cost).sum ≤ harmonic k * ∑ i ∈ I, cost i * x i := by
  calc (chosen.map cost).sum
      ≤ ∑ s ∈ I, x s * setCharge U sets cost chosen s :=
        sum_cost_le_sum_setCharge hcost hcover hrun
    _ ≤ ∑ s ∈ I, x s * (harmonic k * cost s) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hchg := setCharge_le_harmonic_mul_cost hrun hs (hcost s hs)
        have hmono : harmonic (sets s ∩ U).card * cost s ≤ harmonic k * cost s :=
          mul_le_mul_of_nonneg_right (harmonic_mono (hsize s hs)) (hcost s hs)
        exact mul_le_mul_of_nonneg_left (hchg.trans hmono) (hcover.1 s hs)
    _ = harmonic k * ∑ i ∈ I, cost i * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring

/-- **Unit-cost greedy set cover bound (for Lemma 5.6).**

If every set `sets i` (`i ∈ I`) contains at most `k` items of `U`, `x` is a fractional cover of
`U`, and `chosen` is any unit-cost greedy run (picking at each step a set covering the most
remaining items, with arbitrary tie-breaking), then the number of chosen sets is at most
`harmonic k * ∑ i ∈ I, x i`. -/
public theorem unit_greedy_card_le
    {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {x : ι → ℚ} {chosen : List ι} {k : ℕ}
    (hsize : ∀ i ∈ I, (sets i ∩ U).card ≤ k)
    (hcover : IsFractionalCover U I sets x)
    (hrun : IsUnitGreedyRun I sets U chosen) :
    (chosen.length : ℚ) ≤ harmonic k * ∑ i ∈ I, x i := by
  have h := greedy_cost_le (cost := fun _ => (1 : ℚ))
    (fun _ _ => zero_le_one) hsize hcover (isUnitGreedyRun_iff.mp hrun)
  simpa using h

/-- Variant of `unit_greedy_card_le` stated for `chosen.toFinset.card`. -/
public theorem unit_greedy_toFinset_card_le [DecidableEq ι]
    {U : Finset α} {I : Finset ι} {sets : ι → Finset α}
    {x : ι → ℚ} {chosen : List ι} {k : ℕ}
    (hsize : ∀ i ∈ I, (sets i ∩ U).card ≤ k)
    (hcover : IsFractionalCover U I sets x)
    (hrun : IsUnitGreedyRun I sets U chosen) :
    (chosen.toFinset.card : ℚ) ≤ harmonic k * ∑ i ∈ I, x i := by
  rw [List.toFinset_card_of_nodup hrun.nodup]
  exact unit_greedy_card_le hsize hcover hrun

end ChargingProof

end Arboricity.SetCover
