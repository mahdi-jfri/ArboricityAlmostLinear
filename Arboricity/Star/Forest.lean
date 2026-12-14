module

public import Arboricity.Star.Cycle
import Mathlib.Tactic.Linarith

/-!
# Lemma 3.4: Each new color forms a forest

This file proves **Lemma 3.4** (Section 3.3): when the color recovery rule of
Section 3.2 is applied to the choice of tails from an integral minimum-cost flow, the edges of
each new color `i ∈ {1, …, k}` form a forest in `H`.

Using `DirectedCycle` from `Arboricity/Star/Cycle.lean`, the proof reverses the cycle:
1. `revTail` keeps `IsTailChoice` and `rejectedCount` unchanged.
2. For old color `i`, the repeated-color cost does not increase at any vertex (Lemma 3.3(3)).
3. Over old colors `j ≠ i`, the two-stage removal and addition lowers the repeated-color cost by
   at least `1` per changed edge (Lemma 3.3(2) and `colorCost_parent_eq_child_add_one`),
   contradicting Lemma 3.2(2).
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Reversing the cycle -/

/-- The choice of tails obtained by reversing every edge of `C`: each `C.e a` moves its tail
from `C.v a` to `C.v ((a + 1) % C.p)`, while all other edges keep their tails (Lemma 3.4). -/
private noncomputable def DirectedCycle.revTail {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i) (e' : ℕ) : Option ℕ :=
  letI := Classical.decPred fun x => ∃ a < C.p, C.e a = x
  if h : ∃ a < C.p, C.e a = e' then
    some (C.v ((Classical.choose h + 1) % C.p))
  else
    t e'

private lemma DirectedCycle.revTail_cycle {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i) {a : ℕ} (ha : a < C.p) :
    C.revTail (C.e a) = some (C.v ((a + 1) % C.p)) := by
  unfold DirectedCycle.revTail
  have hex : ∃ b < C.p, C.e b = C.e a := ⟨a, ha, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = a := C.e_inj _ hspec.1 a ha hspec.2
  rw [heq]

private lemma DirectedCycle.revTail_other {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i) {e' : ℕ}
    (hnot : ∀ a < C.p, C.e a ≠ e') :
    C.revTail e' = t e' := by
  unfold DirectedCycle.revTail
  have hno : ¬ ∃ a < C.p, C.e a = e' := fun ⟨a, ha, h⟩ => hnot a ha h
  rw [dite_eq_right_of_eq_false (eq_false hno)]

private lemma DirectedCycle.revTail_isTailChoice {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) (C : DirectedCycle H k r c t i) :
    IsTailChoice H k r C.revTail := by
  have hC := C.hp
  refine ⟨?_, ?_, ?_⟩
  · intro e' he' hn
    by_cases hex : ∃ a < C.p, C.e a = e'
    · rcases hex with ⟨a, ha, rfl⟩
      rw [C.revTail_cycle ha]; rfl
    · push Not at hex
      rw [C.revTail_other hex]
      exact ht.1 e' he' hn
  · intro e' he' w hw
    by_cases hex : ∃ a < C.p, C.e a = e'
    · rcases hex with ⟨a, ha, rfl⟩
      rw [C.revTail_cycle ha, Option.some.injEq] at hw
      subst hw
      exact ⟨joins_isMeeting_right (C.e_joins a ha),
        C.v_ne_root ht (Nat.mod_lt _ (by omega))⟩
    · push Not at hex
      rw [C.revTail_other hex] at hw
      exact ht.2.1 e' he' w hw
  · intro w
    have hcard_eq : ((Finset.range H.m).filter fun e' => C.revTail e' = some w).card =
        ((Finset.range H.m).filter fun e' => t e' = some w).card := by
      by_cases hw : ∃ a < C.p, C.v a = w
      · rcases hw with ⟨a, ha, rfl⟩
        let a' := (a + C.p - 1) % C.p
        have ha' : a' < C.p := Nat.mod_lt _ (by omega)
        have hnext_a' : (a' + 1) % C.p = a := mod_next_prev C.hp ha
        have ha_ne_a' : a ≠ a' := by
          intro heq
          have h1 : (a + 1) % C.p = a := by
            conv_lhs => rw [heq]
            exact hnext_a'
          by_cases hlast : a + 1 = C.p
          · rw [hlast, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have he_in_old : C.e a ∈ (Finset.range H.m).filter fun e' => t e' = some (C.v a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (C.e_lt a ha), C.e_tail a ha⟩
        have he'_not_old : C.e a' ∉ (Finset.range H.m).filter fun e' => t e' = some (C.v a) := by
          intro hm
          have ht' := (Finset.mem_filter.mp hm).2
          rw [C.e_tail a' ha', Option.some.injEq] at ht'
          exact ha_ne_a' (C.v_inj a' ha' a ha ht').symm
        have hset : ((Finset.range H.m).filter fun e' => C.revTail e' = some (C.v a)) =
            insert (C.e a') (((Finset.range H.m).filter fun e' => t e' = some (C.v a)).erase (C.e a)) := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
          by_cases hex : ∃ b < C.p, C.e b = e'
          · rcases hex with ⟨b, hb, rfl⟩
            rw [C.revTail_cycle hb, C.e_tail b hb, Option.some.injEq, Option.some.injEq]
            constructor
            · rintro ⟨_, hvb⟩
              have hb1 : (b + 1) % C.p = a := C.v_inj _ (Nat.mod_lt _ (by omega)) a ha hvb
              have hba' : b = a' := by
                have := congrArg (fun x => (x + C.p - 1) % C.p) hb1
                rwa [mod_prev_next C.hp hb] at this
              exact Or.inl (by rw [hba'])
            · rintro (heq | ⟨hne, _, hvb⟩)
              · have hba' : b = a' := C.e_inj b hb a' ha' heq
                exact ⟨C.e_lt b hb, by rw [hba', hnext_a']⟩
              · exfalso
                exact hne (by rw [C.v_inj b hb a ha hvb])
          · push Not at hex
            rw [C.revTail_other hex]
            have hne_a' : e' ≠ C.e a' := fun h => hex a' ha' h.symm
            have hne_a : e' ≠ C.e a := fun h => hex a ha h.symm
            simp [hne_a', hne_a]
        rw [hset, Finset.card_insert_of_notMem (fun h => he'_not_old (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem he_in_old]
        have hpos : 1 ≤ ((Finset.range H.m).filter fun e' => t e' = some (C.v a)).card :=
          Finset.card_pos.mpr ⟨C.e a, he_in_old⟩
        omega
      · push Not at hw
        congr 1
        ext e'
        simp only [Finset.mem_filter, Finset.mem_range]
        by_cases hex : ∃ a < C.p, C.e a = e'
        · rcases hex with ⟨a, ha, rfl⟩
          rw [C.revTail_cycle ha, C.e_tail a ha]
          simp [hw a ha, hw ((a + 1) % C.p) (Nat.mod_lt _ (by omega))]
        · push Not at hex
          rw [C.revTail_other hex]
    rw [hcard_eq]
    exact ht.2.2 w

private lemma DirectedCycle.revTail_rejectedCount {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i) :
    rejectedCount H C.revTail = rejectedCount H t := by
  unfold rejectedCount rejectedEdges
  congr 1
  ext e'
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hex : ∃ a < C.p, C.e a = e'
  · rcases hex with ⟨a, ha, rfl⟩
    rw [C.revTail_cycle ha, C.e_tail a ha]
    simp
  · push Not at hex
    rw [C.revTail_other hex]

/-! ### Exact per-`(w, j)` count change under cycle reversal -/

private lemma DirectedCycle.oldTailCount_rev_eq_of_not_mem {H : Multigraph} {k r i : ℕ}
    {c : ℕ → ℕ} {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i)
    {w j : ℕ} (hnot : ∀ a < C.p, C.v a ≠ w) :
    oldTailCount H r c C.revTail w j = oldTailCount H r c t w j := by
  have hC := C.hp
  unfold oldTailCount
  congr 1
  ext e'
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hex : ∃ a < C.p, C.e a = e'
  · rcases hex with ⟨a, ha, rfl⟩
    rw [C.revTail_cycle ha, C.e_tail a ha]
    simp [hnot a ha, hnot ((a + 1) % C.p) (Nat.mod_lt _ (by omega))]
  · push Not at hex
    rw [C.revTail_other hex]

/-- At a cycle vertex `C.v a` and old color `j`, `oldTailCount` under `C.revTail` loses `1` if
`c (C.e a) = j` and gains `1` if `c (C.e ((a + p - 1) % p)) = j`. -/
private lemma DirectedCycle.oldTailCount_rev_at_cycle {H : Multigraph} {k r i : ℕ}
    {c : ℕ → ℕ} {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    (C : DirectedCycle H k r c t i) {a : ℕ} (ha : a < C.p) (j : ℕ) :
    oldTailCount H r c C.revTail (C.v a) j + (if c (C.e a) = j then 1 else 0) =
      oldTailCount H r c t (C.v a) j + (if c (C.e ((a + C.p - 1) % C.p)) = j then 1 else 0) := by
  have hC := C.hp
  let a' := (a + C.p - 1) % C.p
  have ha' : a' < C.p := Nat.mod_lt _ (by omega)
  have hnext_a' : (a' + 1) % C.p = a := mod_next_prev C.hp ha
  have ha_ne_a' : a ≠ a' := by
    intro heq
    have h1 : (a + 1) % C.p = a := by
      conv_lhs => rw [heq]
      exact hnext_a'
    by_cases hlast : a + 1 = C.p
    · rw [hlast, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  let S_old := (Finset.range H.m).filter fun e' => ¬ H.IsMeeting {r} e' ∧ c e' = j ∧ t e' = some (C.v a)
  let S_new := (Finset.range H.m).filter fun e' => ¬ H.IsMeeting {r} e' ∧ c e' = j ∧ C.revTail e' = some (C.v a)
  let S_base := S_old.erase (C.e a)
  have he_old_mem : c (C.e a) = j → C.e a ∈ S_old := fun h =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (C.e_lt a ha), (C.e_isOld ht ha).2, h, C.e_tail a ha⟩
  have he_old_not : c (C.e a) ≠ j → C.e a ∉ S_old := fun h hm => h (Finset.mem_filter.mp hm).2.2.1
  have he'_not_base : C.e a' ∉ S_base := by
    intro hm
    have ht' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2.2.2
    rw [C.e_tail a' ha', Option.some.injEq] at ht'
    exact ha_ne_a' (C.v_inj a' ha' a ha ht').symm
  have hSold_card : S_old.card = S_base.card + (if c (C.e a) = j then 1 else 0) := by
    split_ifs with h
    · rw [Finset.card_erase_of_mem (he_old_mem h)]
      have hpos : 1 ≤ S_old.card := Finset.card_pos.mpr ⟨C.e a, he_old_mem h⟩
      omega
    · dsimp only [S_base]
      rw [Finset.erase_eq_of_notMem (he_old_not h), add_zero]
  have hSnew_card : S_new.card = S_base.card + (if c (C.e a') = j then 1 else 0) := by
    have hset : S_new = if c (C.e a') = j then insert (C.e a') S_base else S_base := by
      ext e'
      by_cases hex : ∃ b < C.p, C.e b = e'
      · rcases hex with ⟨b, hb, rfl⟩
        simp only [S_new, S_base, S_old]
        split_ifs with hc'
        · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
          rw [C.revTail_cycle hb, C.e_tail b hb, Option.some.injEq, Option.some.injEq]
          constructor
          · rintro ⟨_, _, _, hvb⟩
            have hb1 : (b + 1) % C.p = a := C.v_inj _ (Nat.mod_lt _ (by omega)) a ha hvb
            have hba' : b = a' := by
              have := congrArg (fun x => (x + C.p - 1) % C.p) hb1
              rwa [mod_prev_next C.hp hb] at this
            exact Or.inl (by rw [hba'])
          · rintro (heq | ⟨hne, _, _, _, hvb⟩)
            · have hba' : b = a' := C.e_inj b hb a' ha' heq
              exact ⟨C.e_lt b hb, (C.e_isOld ht hb).2, hba' ▸ hc', by rw [hba', hnext_a']⟩
            · exfalso; exact hne (by rw [C.v_inj b hb a ha hvb])
        · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
          rw [C.revTail_cycle hb, C.e_tail b hb, Option.some.injEq, Option.some.injEq]
          constructor
          · rintro ⟨_, _, hcb, hvb⟩
            have hb1 : (b + 1) % C.p = a := C.v_inj _ (Nat.mod_lt _ (by omega)) a ha hvb
            have hba' : b = a' := by
              have := congrArg (fun x => (x + C.p - 1) % C.p) hb1
              rwa [mod_prev_next C.hp hb] at this
            exact absurd (hba' ▸ hcb) hc'
          · rintro ⟨hne, _, _, _, hvb⟩
            exact absurd (by rw [C.v_inj b hb a ha hvb]) hne
      · push Not at hex
        have hne_a : e' ≠ C.e a := fun h => hex a ha h.symm
        have hne_a' : e' ≠ C.e a' := fun h => hex a' ha' h.symm
        split_ifs <;>
          simp [S_new, S_base, S_old, C.revTail_other hex, hne_a, hne_a']
    rw [hset]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem he'_not_base]
    · rfl
  change S_new.card + (if c (C.e a) = j then 1 else 0) =
    S_old.card + (if c (C.e a') = j then 1 else 0)
  omega

/-- For old color `i`, reversing `C` does not increase the cost at any vertex `w` (Lemma 3.4). -/
private lemma DirectedCycle.cost_color_i_le {H : Multigraph} (hH : H.IsValid) {k r i : ℕ}
    {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    (C : DirectedCycle H k r c t i) (w : ℕ) :
    (oldTailCount H r c C.revTail w i - 1) * colorCost H r c i w ≤
      (oldTailCount H r c t w i - 1) * colorCost H r c i w := by
  by_cases hw : ∃ a < C.p, C.v a = w
  · rcases hw with ⟨a, ha, rfl⟩
    have hcnt := C.oldTailCount_rev_at_cycle ht ha i
    by_cases h1 : c (C.e ((a + C.p - 1) % C.p)) = i ∧ c (C.e a) ≠ i
    · have h33 := lemma_3_3 hH hc ht
      have h0 : oldTailCount H r c t (C.v a) i = 0 := by
        unfold oldTailCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e' he' ⟨hn', hc', ht'⟩
        exact h33.2.2.2.2.2.2 (C.e a) (C.e_lt a ha) (C.v a) i (C.e_tail a ha) (C.e_color a ha)
          (Or.inr h1.2) e' (Finset.mem_range.mp he') hn' hc' ht'
      simp only [h1.1, h1.2, ↓reduceIte, h0] at hcnt
      have hnew1 : oldTailCount H r c C.revTail (C.v a) i = 1 := by omega
      simp [hnew1, h0]
    · have hle : oldTailCount H r c C.revTail (C.v a) i ≤ oldTailCount H r c t (C.v a) i := by
        split_ifs at hcnt <;> omega
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hle 1)
  · push Not at hw
    rw [C.oldTailCount_rev_eq_of_not_mem hw]

/-! ### Lemma 3.4: Each new color forms a forest -/

public section

/-- **Lemma 3.4** (Each new color forms a forest, Section 3.3).
Assume `1 ≤ k < m`, `H.IsValid`, and `H.IsColoringOff k c {r}`. Apply the color recovery rule of
Section 3.2 to `t = tailChoiceOfFlow S f` for an integral minimum-cost flow `f` of `S`. Then for
every color `i ∈ {1, …, k}`, the edges of new color `i` form a forest in `H`. -/
theorem lemma_3_4 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {f : ℕ → ℕ} (hf : S.net.IsMinCostFlow f)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    H.IsForest {e | recoverColor H k r c (tailChoiceOfFlow S f) e = i} := by
  set t := tailChoiceOfFlow S f
  have ht : IsTailChoice H k r t := (lemma_3_1_part1 hH hc S hf.1).1
  have h33 := lemma_3_3 hH hc ht
  intro u steps hcyc
  obtain ⟨C⟩ := exists_directedCycle_of_isCycle hH hc ht hi1 hcyc
  have hC := C.hp
  let changed : Finset ℕ := (Finset.range C.p).filter fun a => c (C.e a) ≠ i
  have hchanged_pos : 1 ≤ changed.card := by
    obtain ⟨a₀, ha₀, hne⟩ := C.exists_changed hc hi1 hik
    exact Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha₀, hne⟩⟩
  have hchanged_props : ∀ a ∈ changed,
      2 ≤ oldTailCount H r c t (C.v a) (c (C.e a)) ∧
      colorCost H r c (c (C.e a)) (C.v a) =
        colorCost H r c (c (C.e a)) (C.v ((a + 1) % C.p)) + 1 := by
    intro a ha
    have ⟨ha_lt, hcne⟩ := Finset.mem_filter.mp ha
    have ha' := Finset.mem_range.mp ha_lt
    have hrec_ne : recoverColor H k r c t (C.e a) ≠ c (C.e a) := by
      rw [C.e_color a ha']; exact hcne.symm
    have ⟨horig_ne, e', he'_lt, he'_ne, he'_notr, he'_col, he'_tail⟩ :=
      h33.2.2.2.2.2.1 (C.e a) (C.e_lt a ha') (C.v a) (C.e_isOld ht ha').2 (C.e_tail a ha') hrec_ne
    constructor
    · have hsub : ({C.e a, e'} : Finset ℕ) ⊆
          (Finset.range H.m).filter
            (fun e => ¬ H.IsMeeting {r} e ∧ c e = c (C.e a) ∧ t e = some (C.v a)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (C.e_lt a ha'), (C.e_isOld ht ha').2, rfl, C.e_tail a ha'⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr he'_lt, he'_notr, he'_col, he'_tail⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair he'_ne.symm] at hcard
      exact hcard
    · have horig_eq : origTail H r c (C.e a) = C.v ((a + 1) % C.p) := by
        rcases origTail_eq_fst_or_snd H r c (C.e a) with h1 | h2 <;>
          rcases joins_iff_endpoints.mp (C.e_joins a ha') with ⟨_, ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩⟩
        · exact absurd (h1.trans hfst.symm) horig_ne
        · exact h1.trans hsnd.symm
        · exact h2.trans hsnd.symm
        · exact absurd (h2.trans hfst.symm) horig_ne
      exact colorCost_parent_eq_child_add_one hH hc (C.e_isOld ht ha')
        (joins_symm (C.e_joins a ha')) horig_eq
  -- Two-stage comparison over pairs `(w, j)` with `j ≠ i`
  let rem : ℕ → ℕ → ℕ := fun w j =>
    letI := Classical.decPred fun a => a < C.p ∧ C.v a = w ∧ c (C.e a) = j
    if ∃ a < C.p, C.v a = w ∧ c (C.e a) = j then 1 else 0
  let add : ℕ → ℕ → ℕ := fun w j =>
    letI := Classical.decPred fun a => a < C.p ∧ C.v ((a + 1) % C.p) = w ∧ c (C.e a) = j
    if ∃ a < C.p, C.v ((a + 1) % C.p) = w ∧ c (C.e a) = j then 1 else 0
  have hpointwise : ∀ w ∈ Finset.range H.n, ∀ j ∈ (Finset.Icc 1 k).erase i,
      (oldTailCount H r c C.revTail w j - 1) * colorCost H r c j w +
        rem w j * colorCost H r c j w ≤
      (oldTailCount H r c t w j - 1) * colorCost H r c j w +
        add w j * colorCost H r c j w := by
    intro w _ j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hw : ∃ a < C.p, C.v a = w
    · rcases hw with ⟨a, ha, rfl⟩
      let a' := (a + C.p - 1) % C.p
      have ha' : a' < C.p := Nat.mod_lt _ (by omega)
      have hnext_a' : (a' + 1) % C.p = a := mod_next_prev C.hp ha
      have hrem_eq : rem (C.v a) j = if c (C.e a) = j then 1 else 0 := by
        unfold rem
        split_ifs with h1 h2 h2
        · rfl
        · rcases h1 with ⟨b, hb, hvb, hcb⟩
          have hba := C.v_inj b hb a ha hvb
          exact absurd (hba ▸ hcb) h2
        · exact absurd ⟨a, ha, rfl, h2⟩ h1
        · rfl
      have hadd_eq : add (C.v a) j = if c (C.e a') = j then 1 else 0 := by
        unfold add
        split_ifs with h1 h2 h2
        · rfl
        · rcases h1 with ⟨b, hb, hvb, hcb⟩
          have hb1 : (b + 1) % C.p = a := C.v_inj _ (Nat.mod_lt _ (by omega)) a ha hvb
          have hba' : b = a' := by
            have := congrArg (fun x => (x + C.p - 1) % C.p) hb1
            rwa [mod_prev_next C.hp hb] at this
          exact absurd (hba' ▸ hcb) h2
        · exact absurd ⟨a', ha', by rw [hnext_a'], h2⟩ h1
        · rfl
      have hcnt := C.oldTailCount_rev_at_cycle ht ha j
      have hrem_ge2 : rem (C.v a) j = 1 → 2 ≤ oldTailCount H r c t (C.v a) j := by
        intro hr1
        rw [hrem_eq] at hr1
        split_ifs at hr1 with hcj
        have ha_ch : a ∈ changed :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcj.symm ▸ hji⟩
        rw [← hcj]
        exact (hchanged_props a ha_ch).1
      have hstage : (oldTailCount H r c C.revTail (C.v a) j - 1) + rem (C.v a) j ≤
          (oldTailCount H r c t (C.v a) j - 1) + add (C.v a) j := by
        rw [hrem_eq] at hrem_ge2
        rw [hrem_eq, hadd_eq]
        split_ifs at hcnt hrem_ge2 ⊢ with h1 h2
        · omega
        · have hge2 := hrem_ge2 rfl; omega
        · omega
        · omega
      have hmul := Nat.mul_le_mul_right (colorCost H r c j (C.v a)) hstage
      simpa [Nat.add_mul] using hmul
    · push Not at hw
      have hrem0 : rem w j = 0 := by
        unfold rem
        split_ifs with h
        · rcases h with ⟨a, ha, hv, _⟩; exact absurd hv (hw a ha)
        · rfl
      have hadd0 : add w j = 0 := by
        unfold add; split_ifs with h
        · rcases h with ⟨a, ha, hv, _⟩; exact absurd hv (hw ((a + 1) % C.p) (Nat.mod_lt _ (by omega)))
        · rfl
      rw [C.oldTailCount_rev_eq_of_not_mem hw, hrem0, hadd0]
  let P := Finset.range H.n ×ˢ (Finset.Icc 1 k).erase i
  have hsum_rem : ∑ p ∈ P, rem p.1 p.2 * colorCost H r c p.2 p.1 =
      ∑ a ∈ changed, colorCost H r c (c (C.e a)) (C.v a) := by
    let img := changed.image fun a => (C.v a, c (C.e a))
    have hsub : img ⊆ P := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have ⟨ha_lt, hcne⟩ := Finset.mem_filter.mp ha
      have ha' := Finset.mem_range.mp ha_lt
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (C.v_lt hH ha'),
        Finset.mem_erase.mpr ⟨hcne, Finset.mem_Icc.mpr
          ⟨color_pos_of_isOldEdge hc (C.e_isOld ht ha'),
           color_le_of_isOldEdge hc (C.e_isOld ht ha')⟩⟩⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hr1 : rem (C.v a) (c (C.e a)) = 1 := by
          unfold rem; exact ite_eq_left_iff.mpr fun hn => absurd ⟨a, ha', rfl, rfl⟩ hn
        rw [hr1, one_mul]
      · intro a ha b hb heq
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        exact C.v_inj a ha' b hb' (Prod.mk.inj heq).1
    · intro p hp hnot
      have hji : p.2 ≠ i := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      have hr0 : rem p.1 p.2 = 0 := by
        unfold rem
        split_ifs with hex
        · rcases hex with ⟨a, ha, hv, hcol⟩
          exfalso
          refine hnot (Finset.mem_image.mpr ⟨a, ?_, Prod.ext hv hcol⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcol.symm ▸ hji⟩
        · rfl
      rw [hr0, zero_mul]
  have hsum_add : ∑ p ∈ P, add p.1 p.2 * colorCost H r c p.2 p.1 =
      ∑ a ∈ changed, colorCost H r c (c (C.e a)) (C.v ((a + 1) % C.p)) := by
    let img := changed.image fun a => (C.v ((a + 1) % C.p), c (C.e a))
    have hsub : img ⊆ P := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have ⟨ha_lt, hcne⟩ := Finset.mem_filter.mp ha
      have ha' := Finset.mem_range.mp ha_lt
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (C.v_lt hH (Nat.mod_lt _ (by omega))),
        Finset.mem_erase.mpr ⟨hcne, Finset.mem_Icc.mpr
          ⟨color_pos_of_isOldEdge hc (C.e_isOld ht ha'),
           color_le_of_isOldEdge hc (C.e_isOld ht ha')⟩⟩⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha1 : add (C.v ((a + 1) % C.p)) (c (C.e a)) = 1 := by
          unfold add; exact ite_eq_left_iff.mpr fun hn => absurd ⟨a, ha', rfl, rfl⟩ hn
        rw [ha1, one_mul]
      · intro a ha b hb heq
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hm := C.v_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) (Prod.mk.inj heq).1
        have := congrArg (fun x => (x + C.p - 1) % C.p) hm
        rwa [mod_prev_next C.hp ha', mod_prev_next C.hp hb'] at this
    · intro p hp hnot
      have hji : p.2 ≠ i := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      have ha0 : add p.1 p.2 = 0 := by
        unfold add
        split_ifs with hex
        · rcases hex with ⟨a, ha, hv, hcol⟩
          exfalso
          refine hnot (Finset.mem_image.mpr ⟨a, ?_, Prod.ext hv hcol⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcol.symm ▸ hji⟩
        · rfl
      rw [ha0, zero_mul]
  have hsave : ∑ a ∈ changed, colorCost H r c (c (C.e a)) (C.v a) =
      (∑ a ∈ changed, colorCost H r c (c (C.e a)) (C.v ((a + 1) % C.p))) + changed.card := by
    calc ∑ a ∈ changed, colorCost H r c (c (C.e a)) (C.v a)
        = ∑ a ∈ changed, (colorCost H r c (c (C.e a)) (C.v ((a + 1) % C.p)) + 1) :=
          Finset.sum_congr rfl fun a ha => (hchanged_props a ha).2
      _ = (∑ a ∈ changed, colorCost H r c (c (C.e a)) (C.v ((a + 1) % C.p))) + changed.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_ne_i :
      (∑ p ∈ P, (oldTailCount H r c C.revTail p.1 p.2 - 1) * colorCost H r c p.2 p.1) +
        changed.card ≤
      ∑ p ∈ P, (oldTailCount H r c t p.1 p.2 - 1) * colorCost H r c p.2 p.1 := by
    have hle := Finset.sum_le_sum (s := P) fun p hp =>
      hpointwise p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_rem, hsum_add, hsave] at hle
    omega
  have hi_mem : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi1, hik⟩
  have hsplit_cost : ∀ t' : ℕ → Option ℕ,
      repeatedColorCost H k r c t' =
        (∑ w ∈ Finset.range H.n, (oldTailCount H r c t' w i - 1) * colorCost H r c i w) +
        (∑ p ∈ P, (oldTailCount H r c t' p.1 p.2 - 1) * colorCost H r c p.2 p.1) := by
    intro t'
    unfold repeatedColorCost
    have h1 : ∀ w ∈ Finset.range H.n,
        ∑ j ∈ Finset.Icc 1 k, (oldTailCount H r c t' w j - 1) * colorCost H r c j w =
          (oldTailCount H r c t' w i - 1) * colorCost H r c i w +
          ∑ j ∈ (Finset.Icc 1 k).erase i, (oldTailCount H r c t' w j - 1) * colorCost H r c j w :=
      fun w _ => (Finset.add_sum_erase _ _ hi_mem).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_product']
  have hsum_i :
      ∑ w ∈ Finset.range H.n, (oldTailCount H r c C.revTail w i - 1) * colorCost H r c i w ≤
      ∑ w ∈ Finset.range H.n, (oldTailCount H r c t w i - 1) * colorCost H r c i w :=
    Finset.sum_le_sum fun w _ => C.cost_color_i_le hH hc ht w
  have hdrop : repeatedColorCost H k r c C.revTail + 1 ≤ repeatedColorCost H k r c t := by
    rw [hsplit_cost C.revTail, hsplit_cost t]
    omega
  have hopt : repeatedColorCost H k r c t ≤ repeatedColorCost H k r c C.revTail :=
    (lemma_3_2 hH hc S hf (C.revTail_isTailChoice ht)).2 C.revTail_rejectedCount.symm
  omega

end

end Star

end Arboricity
