module

public import Arboricity.Choose.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
import Arboricity.Choose.Groups
import Arboricity.SetCover.Greedy
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Lemma 5.6 and Theorem 6 (correctness and size of algorithm `Choose`)

This file proves **Lemma 5.6** (Section 5.2) and the correctness and size
parts of **Theorem 6** (Section 5.2):

* **Lemma 5.6** (`lemma_5_6`): Every greedy run `chosen` on `allGroups I` meets every group,
  selects duplicate-free vertices `< I.G.n` distinct from `I.r`, and chooses at most
  `3 * I.totalWeight * harmonic I.k` vertices. The proof constructs the fractional set cover
  `x v = 3 * I.w v` and applies Young's bound (`Arboricity.SetCover.unit_greedy_card_le`).
* **Theorem 6** (`theorem_6_correct`): Every output `A` of algorithm `Choose` (`IsChooseOutput I A`)
  satisfies `A ⊆ Finset.range I.G.n`, `I.r ∈ A`, `weightSum I.w S ≤ cut I.G (I.F i) S` for every
  `S ⊆ Finset.range I.G.n \ A` and every color `1 ≤ i ≤ I.k`, and
  `((A \ {I.r}).card : ℚ) ≤ 3 * I.totalWeight * harmonic I.k`.
* **Existence** (`exists_isGreedyRun`, `exists_isChooseOutput`, `theorem_6_exists`): Every
  `ChooseInput` admits at least one greedy run and valid `Choose` output.

## References

* Neal E. Young, *Greedy Set-Cover Algorithms*,
  <https://www.cs.ucr.edu/~neal/publication/Young16SetCover.pdf>,
  Theorem 1 (p. 1) and the remark on fractional covers after the proof of Theorem 2 (p. 2).
-/

namespace Arboricity.Choose

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Relating `IsGreedyRun` on a list of groups to `SetCover.IsUnitGreedyRun` -/

/-- The sublist of `gs` at index positions belonging to `U`, in order. -/
private def sliceGroups (gs : List (List ℕ)) (U : Finset ℕ) : List (List ℕ) :=
  ((List.range gs.length).filter fun idx => decide (idx ∈ U)).map fun idx => gs.getD idx []

private lemma sliceGroups_range (gs : List (List ℕ)) :
    sliceGroups gs (Finset.range gs.length) = gs := by
  unfold sliceGroups
  have hfilt : ((List.range gs.length).filter fun idx => decide (idx ∈ Finset.range gs.length)) =
      List.range gs.length := by
    rw [List.filter_eq_self]
    intro idx hidx
    simp [List.mem_range.mp hidx]
  rw [hfilt]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact getD_eq_getElem gs [] h2

private lemma sliceGroups_eq_nil_iff {gs : List (List ℕ)} {U : Finset ℕ}
    (hU : U ⊆ Finset.range gs.length) :
    sliceGroups gs U = [] ↔ U = ∅ := by
  unfold sliceGroups
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro h
    ext idx
    simp only [Finset.notMem_empty, iff_false]
    intro hidx
    have hlt := Finset.mem_range.mp (hU hidx)
    exact h idx (List.mem_range.mpr hlt) (decide_eq_true hidx)
  · intro h idx _
    simp [h]

private lemma sliceGroups_filter_not_mem (gs : List (List ℕ)) (U : Finset ℕ) (v : ℕ) :
    (sliceGroups gs U).filter (fun C => decide (v ∉ C)) =
      sliceGroups gs (U \ (Finset.range gs.length).filter fun idx => v ∈ gs.getD idx []) := by
  unfold sliceGroups
  rw [List.filter_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun idx hidx => ?_
  have hlt : idx ∈ Finset.range gs.length := Finset.mem_range.mpr (List.mem_range.mp hidx)
  by_cases h1 : idx ∈ U <;> by_cases h2 : v ∈ gs.getD idx [] <;> simp [hlt, h1]

private lemma groupCount_sliceGroups (gs : List (List ℕ)) (U : Finset ℕ) (v : ℕ) :
    groupCount (sliceGroups gs U) v =
      (((Finset.range gs.length).filter fun idx => v ∈ gs.getD idx []) ∩ U).card := by
  unfold groupCount sliceGroups
  rw [List.countP_map, List.countP_eq_length_filter, List.filter_filter]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext idx
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Function.comp_apply, decide_eq_true_eq, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, h2, h1⟩
    exact ⟨⟨hlt, h2⟩, h1⟩
  · rintro ⟨⟨hlt, h2⟩, h1⟩
    exact ⟨hlt, h2, h1⟩

private lemma isGreedyRun_to_unitGreedyRun {gs : List (List ℕ)} {V : Finset ℕ}
    (hverts : ∀ C ∈ gs, ∀ v ∈ C, v ∈ V) :
    ∀ {U : Finset ℕ} {chosen : List ℕ},
      U ⊆ Finset.range gs.length →
      IsGreedyRun (sliceGroups gs U) chosen →
      Arboricity.SetCover.IsUnitGreedyRun V
        (fun v => (Finset.range gs.length).filter fun idx => v ∈ gs.getD idx [])
        U chosen := by
  intro U chosen hU hrun
  generalize hrem : sliceGroups gs U = rem at hrun
  induction hrun generalizing U with
  | nil =>
      have hU0 : U = ∅ := (sliceGroups_eq_nil_iff hU).mp hrem
      subst hU0
      exact .nil (by simp)
  | @cons rem v vs hne hpos hmax hrest ih =>
      subst hrem
      have hpos' : 0 < (((Finset.range gs.length).filter fun idx => v ∈ gs.getD idx []) ∩ U).card := by
        rwa [← groupCount_sliceGroups gs U v]
      have hvV : v ∈ V := by
        obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos'
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_range] at hidx
        have hmemC : gs[idx]'(hidx.1.1) ∈ gs := List.getElem_mem hidx.1.1
        have hvC : v ∈ gs[idx]'(hidx.1.1) := by
          rw [getD_eq_getElem gs [] hidx.1.1] at hidx
          exact hidx.1.2
        exact hverts _ hmemC v hvC
      have hmax' : ∀ u ∈ V,
          (((Finset.range gs.length).filter fun idx => u ∈ gs.getD idx []) ∩ U).card ≤
          (((Finset.range gs.length).filter fun idx => v ∈ gs.getD idx []) ∩ U).card := by
        intro u _
        rw [← groupCount_sliceGroups gs U u, ← groupCount_sliceGroups gs U v]
        exact hmax u
      have hsub' : U \ ((Finset.range gs.length).filter fun idx => v ∈ gs.getD idx []) ⊆
          Finset.range gs.length := Finset.sdiff_subset.trans hU
      have htail := ih hsub' (sliceGroups_filter_not_mem gs U v).symm
      exact .cons hvV (Finset.card_pos.mp hpos') hmax' htail

/-! ### Basic properties of `IsGreedyRun` -/

/-- Every greedy run meets every group in `rem`. -/
public lemma isGreedyRun_meets_all {rem : List (List ℕ)} {chosen : List ℕ}
    (hrun : IsGreedyRun rem chosen) :
    ∀ C ∈ rem, ∃ v ∈ chosen, v ∈ C := by
  induction hrun with
  | nil => intro C hC; simp at hC
  | @cons rem v vs _ _ _ _ ih =>
      intro C hC
      by_cases hv : v ∈ C
      · exact ⟨v, List.mem_cons_self .., hv⟩
      · have hC' : C ∈ rem.filter (fun C => decide (v ∉ C)) :=
          List.mem_filter.mpr ⟨hC, decide_eq_true hv⟩
        obtain ⟨u, hu, huC⟩ := ih C hC'
        exact ⟨u, List.mem_cons_of_mem _ hu, huC⟩

/-- Every vertex picked in a greedy run belongs to some group of `rem`. -/
public lemma isGreedyRun_mem_exists_group {rem : List (List ℕ)} {chosen : List ℕ}
    (hrun : IsGreedyRun rem chosen) :
    ∀ v ∈ chosen, ∃ C ∈ rem, v ∈ C := by
  induction hrun with
  | nil => intro v hv; simp at hv
  | @cons rem v vs _ hpos _ _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · unfold groupCount at hpos
        rw [List.countP_pos_iff] at hpos
        obtain ⟨C, hC, hvC⟩ := hpos
        exact ⟨C, hC, of_decide_eq_true hvC⟩
      · obtain ⟨C, hC, huC⟩ := ih u hu'
        exact ⟨C, (List.mem_filter.mp hC).1, huC⟩

/-- No vertex is picked twice in a greedy run. -/
public lemma isGreedyRun_nodup {rem : List (List ℕ)} {chosen : List ℕ}
    (hrun : IsGreedyRun rem chosen) : chosen.Nodup := by
  induction hrun with
  | nil => exact List.nodup_nil
  | @cons rem v vs _ _ _ hrest ih =>
      rw [List.nodup_cons]
      refine ⟨fun hv => ?_, ih⟩
      obtain ⟨C, hC, hvC⟩ := isGreedyRun_mem_exists_group hrest v hv
      exact (of_decide_eq_true (List.mem_filter.mp hC).2) hvC

/-- Existence of a greedy run for any list of nonempty groups. -/
public theorem exists_isGreedyRun {rem : List (List ℕ)} (hne : ∀ C ∈ rem, C ≠ []) :
    ∃ chosen : List ℕ, IsGreedyRun rem chosen := by
  generalize hn : rem.length = n
  induction n using Nat.strong_induction_on generalizing rem with
  | ind n ih =>
      subst hn
      cases rem with
      | nil => exact ⟨[], .nil⟩
      | cons C₀ rest =>
          have hC₀ : C₀ ≠ [] := hne C₀ (List.mem_cons_self ..)
          obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil C₀ hC₀
          let verts : Finset ℕ := (C₀ :: rest).flatten.toFinset
          have hu₀_mem : u₀ ∈ verts :=
            List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨C₀, List.mem_cons_self .., hu₀⟩)
          obtain ⟨v, _, hv_max⟩ :=
            Finset.exists_max_image verts (groupCount (C₀ :: rest)) ⟨u₀, hu₀_mem⟩
          have hmax : ∀ u, groupCount (C₀ :: rest) u ≤ groupCount (C₀ :: rest) v := by
            intro u
            by_cases hu : u ∈ verts
            · exact hv_max u hu
            · have h0 : groupCount (C₀ :: rest) u = 0 := by
                unfold groupCount
                rw [List.countP_eq_zero]
                intro C hC
                simp only [decide_eq_true_eq]
                intro huC
                exact hu (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨C, hC, huC⟩))
              rw [h0]
              exact Nat.zero_le _
          have hpos : 0 < groupCount (C₀ :: rest) v := by
            have hu₀_pos : 0 < groupCount (C₀ :: rest) u₀ := by
              unfold groupCount
              rw [List.countP_pos_iff]
              exact ⟨C₀, List.mem_cons_self .., decide_eq_true hu₀⟩
            exact lt_of_lt_of_le hu₀_pos (hmax u₀)
          set rem' := (C₀ :: rest).filter fun C => decide (v ∉ C)
          have hlen_lt : rem'.length < (C₀ :: rest).length := by
            have hadd := List.length_eq_length_filter_add (l := C₀ :: rest) (fun C => decide (v ∉ C))
            have hfilt_pos : 0 < ((C₀ :: rest).filter fun C => !decide (v ∉ C)).length := by
              have heq : (fun C : List ℕ => !decide (v ∉ C)) = (fun C => decide (v ∈ C)) := by
                funext C; by_cases h : v ∈ C <;> simp [h]
              rw [heq, ← List.countP_eq_length_filter]
              exact hpos
            dsimp only [rem']
            omega
          have hne' : ∀ C ∈ rem', C ≠ [] := fun C hC => hne C (List.mem_filter.mp hC).1
          obtain ⟨vs, hvs⟩ := ih rem'.length hlen_lt hne' rfl
          exact ⟨v :: vs, .cons (List.cons_ne_nil _ _) hpos hmax hvs⟩

/-- Every `ChooseInput` admits at least one valid `Choose` output. -/
public theorem exists_isChooseOutput (I : ChooseInput) :
    ∃ A : Finset ℕ, IsChooseOutput I A := by
  obtain ⟨chosen, hrun⟩ := exists_isGreedyRun fun C hC => (allGroups_props I hC).1
  exact ⟨insert I.r chosen.toFinset, chosen, hrun, rfl⟩

/-! ### Lemma 5.6 (Greedy set cover with Young's bound) -/

/-- **Lemma 5.6** (Section 5.2):
Every greedy run `chosen` on `allGroups I`:
1. meets every group in `allGroups I`,
2. picks duplicate-free vertices `< I.G.n` distinct from `I.r`, and
3. chooses at most `3 * I.totalWeight * harmonic I.k` vertices. -/
public theorem lemma_5_6 (I : ChooseInput) {chosen : List ℕ}
    (hrun : IsGreedyRun (allGroups I) chosen) :
    (∀ C ∈ allGroups I, ∃ v ∈ chosen, v ∈ C) ∧
    chosen.Nodup ∧
    (∀ v ∈ chosen, v < I.G.n ∧ v ≠ I.r) ∧
    (chosen.length : ℚ) ≤ 3 * I.totalWeight * harmonic I.k := by
  refine ⟨isGreedyRun_meets_all hrun, isGreedyRun_nodup hrun, ?_, ?_⟩
  · intro v hv
    obtain ⟨C, hC, hvC⟩ := isGreedyRun_mem_exists_group hrun v hv
    exact (allGroups_props I hC).2.2.2 v hvC
  · set gs := allGroups I
    set U := Finset.range gs.length
    set V := Finset.range I.G.n
    let cover (v : ℕ) : Finset ℕ := U.filter fun idx => v ∈ gs.getD idx []
    have hverts : ∀ C ∈ gs, ∀ v ∈ C, v ∈ V := fun C hC v hv =>
      Finset.mem_range.mpr ((allGroups_props I hC).2.2.2 v hv).1
    have hunit : Arboricity.SetCover.IsUnitGreedyRun V cover U chosen := by
      refine isGreedyRun_to_unitGreedyRun hverts Finset.Subset.rfl ?_
      rwa [sliceGroups_range]
    have hsize : ∀ v ∈ V, (cover v ∩ U).card ≤ I.k := by
      intro v _
      have hcard : (cover v ∩ U).card = groupCount gs v := by
        have h := groupCount_sliceGroups gs U v
        rw [sliceGroups_range] at h
        exact h.symm
      rw [hcard]
      exact lemma_5_5_vertex_count I v
    let x (v : ℕ) : ℚ := 3 * I.w v
    have hx_nonneg : ∀ v ∈ V, 0 ≤ x v := fun v hv => by
      dsimp only [x]
      linarith [I.weight_nonneg v (Finset.mem_range.mp hv)]
    have hfc : ∀ idx ∈ U, 1 ≤ ∑ v ∈ V.filter (fun v => idx ∈ cover v), x v := by
      intro idx hidx
      have hlt : idx < gs.length := Finset.mem_range.mp hidx
      set C := gs[idx]'hlt
      have hC_mem : C ∈ gs := List.getElem_mem hlt
      have hfilt : V.filter (fun v => idx ∈ cover v) = C.toFinset := by
        ext v
        simp only [Finset.mem_filter, List.mem_toFinset, cover]
        constructor
        · rintro ⟨_, _, hv⟩
          rwa [getD_eq_getElem gs [] hlt] at hv
        · intro hv
          refine ⟨Finset.mem_range.mpr ((allGroups_props I hC_mem).2.2.2 v hv).1, hidx, ?_⟩
          rwa [getD_eq_getElem gs [] hlt]
      rw [hfilt]
      have hsum : ∑ v ∈ C.toFinset, x v = 3 * weightSum I.w C.toFinset := by
        unfold weightSum
        rw [Finset.mul_sum]
      rw [hsum]
      have hwt := (allGroups_props I hC_mem).2.2.1
      linarith
    have hbound := Arboricity.SetCover.unit_greedy_card_le hsize ⟨hx_nonneg, hfc⟩ hunit
    have htotal : ∑ v ∈ V, x v = 3 * I.totalWeight := by
      unfold ChooseInput.totalWeight weightSum
      rw [Finset.mul_sum]
    rw [htotal, mul_comm] at hbound
    exact hbound

/-! ### Theorem 6 (Correctness and size of algorithm `Choose`) -/

/-- **Theorem 6** (Section 5.2), correctness and size:
For every `I : ChooseInput` and every valid output `A` of algorithm `Choose` (`IsChooseOutput I A`):
1. `A ⊆ Finset.range I.G.n` and `I.r ∈ A`,
2. for every `S ⊆ Finset.range I.G.n \ A` and every color `i` with `1 ≤ i ≤ I.k`,
   `weightSum I.w S ≤ cut I.G (I.F i) S`,
3. `((A \ {I.r}).card : ℚ) ≤ 3 * I.totalWeight * harmonic I.k`. -/
public theorem theorem_6_correct (I : ChooseInput) {A : Finset ℕ} (hA : IsChooseOutput I A) :
    A ⊆ Finset.range I.G.n ∧
    I.r ∈ A ∧
    (∀ S ⊆ Finset.range I.G.n \ A, ∀ i, 1 ≤ i → i ≤ I.k →
      weightSum I.w S ≤ (cut I.G (I.F i) S : ℚ)) ∧
    ((A \ {I.r}).card : ℚ) ≤ 3 * I.totalWeight * harmonic I.k := by
  obtain ⟨chosen, hrun, rfl⟩ := hA
  obtain ⟨hmeets, hnd, hverts, hlen⟩ := lemma_5_6 I hrun
  refine ⟨?_, Finset.mem_insert_self I.r _, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv'
    · exact Finset.mem_range.mpr I.root_lt
    · exact Finset.mem_range.mpr (hverts v (List.mem_toFinset.mp hv')).1
  · intro S hS i hi1 hik
    by_contra hlt
    push Not at hlt
    have hS_sub : S ⊆ Finset.range I.G.n := hS.trans Finset.sdiff_subset
    have hr_not_S : I.r ∉ S := fun hrS =>
      (Finset.mem_sdiff.mp (hS hrS)).2 (Finset.mem_insert_self I.r _)
    rcases lemma_5_5_cover I hi1 hik hS_sub hlt with hrS | ⟨C, hC_col, hC_sub⟩
    · exact hr_not_S hrS
    · have hC_all : C ∈ allGroups I := by
        unfold allGroups
        rw [List.mem_flatMap]
        refine ⟨i, ?_, hC_col⟩
        rw [List.mem_map]
        exact ⟨i - 1, List.mem_range.mpr (by omega), by omega⟩
      obtain ⟨v, hv_ch, hvC⟩ := hmeets C hC_all
      have hvS : v ∈ S := hC_sub (List.mem_toFinset.mpr hvC)
      have hvA : v ∈ insert I.r chosen.toFinset :=
        Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv_ch)
      exact (Finset.mem_sdiff.mp (hS hvS)).2 hvA
  · have hsdiff : insert I.r chosen.toFinset \ {I.r} = chosen.toFinset := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hv, hne⟩
        · exact absurd rfl hne
        · exact hv
      · intro hv
        exact ⟨Or.inr hv, (hverts v (List.mem_toFinset.mp hv)).2⟩
    rw [hsdiff, List.toFinset_card_of_nodup hnd]
    exact hlen

/-- Existential form of Theorem 6 (Section 5.2), combining `exists_isChooseOutput`
and `theorem_6_correct`. -/
public theorem theorem_6_exists (I : ChooseInput) :
    ∃ A : Finset ℕ, IsChooseOutput I A ∧
      A ⊆ Finset.range I.G.n ∧
      I.r ∈ A ∧
      (∀ S ⊆ Finset.range I.G.n \ A, ∀ i, 1 ≤ i → i ≤ I.k →
        weightSum I.w S ≤ (cut I.G (I.F i) S : ℚ)) ∧
      ((A \ {I.r}).card : ℚ) ≤ 3 * I.totalWeight * harmonic I.k := by
  obtain ⟨A, hA⟩ := exists_isChooseOutput I
  exact ⟨A, hA, theorem_6_correct I hA⟩

/-- Witness that `ChooseInput` is non-vacuous: the 1-vertex edgeless multigraph with root `0`,
one color, and weight `0`. -/
example : Nonempty ChooseInput :=
  ⟨{ G := ⟨1, []⟩
     k := 1
     F := fun _ => ∅
     r := 0
     w := fun _ => 0
     valid := by intro e he; cases he
     root_lt := Nat.zero_lt_one
     is_tree := fun _ _ _ =>
       ⟨Finset.empty_subset _,
        fun u steps ⟨hw, hcard, _⟩ => by
          cases steps with
          | nil => simp at hcard
          | cons p _ => cases hw with | cons he _ _ => simp at he,
        fun u hu v hv => by
          dsimp only at hu hv
          have hu0 : u = 0 := by omega
          have hv0 : v = 0 := by omega
          subst hu0; subst hv0
          exact ⟨[], .nil 0⟩⟩
     weight_nonneg := fun _ _ => le_rfl }⟩

end Arboricity.Choose
