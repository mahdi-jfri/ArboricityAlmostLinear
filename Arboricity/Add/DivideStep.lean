module

public import Arboricity.Add.MergeStep
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Dividing step (Step 6) of Lemma 4.3 and recursive call execution

This file proves the dividing case (Step 6) of **Lemma 4.3** (Section 4.2)
and defines the inductive execution relation `CallExec` for the recursive procedure of Section 4.1:

* Halving lemmas for `firstHalf U` and `secondHalf U` when `2 ≤ U.length`.
* `step6_child1_pre`: the state `step6PreState out` and input `step6Child1Input` satisfy `CallPre`.
* `step6_child2_pre`: after the first recursive call returns `(st₁, ret₁, unfilled₁)` satisfying
  `CallPost`, the state `st₁` and input `step6Child2Input` satisfy `CallPre`.
* `lemma_4_3_step6`: combining the two recursive calls satisfies `CallPost` with
  `unfilled₁ + unfilled₂`.
* `CallExec`: inductive execution relation over the four exit cases (Steps 1, 4, 5, 6), and
  **Lemma 4.3** (`lemma_4_3`) proved by structural induction on `CallExec`.
-/

@[expose] public section

namespace Arboricity.Add

open Multigraph

/-! ### Properties of `firstHalf` and `secondHalf` -/

theorem firstHalf_length (U : List ℕ) : (firstHalf U).length = (U.length + 1) / 2 := by
  unfold firstHalf
  rw [List.length_take]
  omega

theorem secondHalf_length (U : List ℕ) : (secondHalf U).length = U.length / 2 := by
  unfold secondHalf
  rw [List.length_drop]
  omega

theorem firstHalf_append_secondHalf (U : List ℕ) : firstHalf U ++ secondHalf U = U :=
  List.take_append_drop _ _

theorem firstHalf_ne_nil {U : List ℕ} (hU : 2 ≤ U.length) : firstHalf U ≠ [] := by
  intro h
  have := firstHalf_length U
  rw [h] at this
  simp at this
  omega

theorem secondHalf_ne_nil {U : List ℕ} (hU : 2 ≤ U.length) : secondHalf U ≠ [] := by
  intro h
  have := secondHalf_length U
  rw [h] at this
  simp at this
  omega

theorem firstHalf_length_lt {U : List ℕ} (hU : 2 ≤ U.length) : (firstHalf U).length < U.length := by
  rw [firstHalf_length]; omega

theorem secondHalf_length_lt {U : List ℕ} (hU : 2 ≤ U.length) : (secondHalf U).length < U.length := by
  rw [secondHalf_length]; omega

theorem firstHalf_subset {U : List ℕ} {u : ℕ} (hu : u ∈ firstHalf U) : u ∈ U :=
  List.mem_of_mem_take hu

theorem secondHalf_subset {U : List ℕ} {u : ℕ} (hu : u ∈ secondHalf U) : u ∈ U :=
  List.mem_of_mem_drop hu

theorem firstHalf_nodup {U : List ℕ} (h : U.Nodup) : (firstHalf U).Nodup := by
  rw [← firstHalf_append_secondHalf U, List.nodup_append] at h
  exact h.1

theorem secondHalf_nodup {U : List ℕ} (h : U.Nodup) : (secondHalf U).Nodup := by
  rw [← firstHalf_append_secondHalf U, List.nodup_append] at h
  exact h.2.1

theorem firstHalf_disj_secondHalf {U : List ℕ} (h : U.Nodup) :
    Disjoint (firstHalf U).toFinset (secondHalf U).toFinset := by
  rw [← firstHalf_append_secondHalf U, List.nodup_append] at h
  rw [Finset.disjoint_left]
  intro u h1 h2
  exact h.2.2 u (List.mem_toFinset.mp h1) u (List.mem_toFinset.mp h2) rfl

theorem firstHalf_union_secondHalf (U : List ℕ) :
    (firstHalf U).toFinset ∪ (secondHalf U).toFinset = U.toFinset := by
  ext u
  simp only [Finset.mem_union, List.mem_toFinset]
  rw [← List.mem_append, firstHalf_append_secondHalf]

/-! ### Step 6(a): Precondition for the first recursive call -/

private theorem step6Child1_activeBlocks {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) :
    (step6Child1Input G st inp out.X).activeBlocks = out.X \ (secondHalf inp.U).toFinset := by
  ext b
  simp only [CallInput.activeBlocks, step6Child1Input, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hbX, hbnotU⟩ | hb1)
    · exact ⟨hbX, fun hb2 => hbnotU (List.mem_toFinset.mpr (secondHalf_subset (List.mem_toFinset.mp hb2)))⟩
    · have hbU : b ∈ inp.U.toFinset := List.mem_toFinset.mpr (firstHalf_subset (List.mem_toFinset.mp hb1))
      exact ⟨out.U_sub_X hbU, Finset.disjoint_left.mp (firstHalf_disj_secondHalf hpre.U_nodup) hb1⟩
  · rintro ⟨hbX, hbnot2⟩
    by_cases hbU : b ∈ inp.U.toFinset
    · rw [← firstHalf_union_secondHalf inp.U, Finset.mem_union] at hbU
      exact Or.inr (hbU.resolve_right hbnot2)
    · exact Or.inl ⟨hbX, hbU⟩

/-- **Step 6(a) precondition**: after saving outside edges' proposed colors in `step6PreState out`,
the first recursive call on `X \ U` and `firstHalf U` satisfies `CallPre`. -/
theorem step6_child1_pre {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) (hU2 : 2 ≤ inp.U.length) :
    CallPre G k (step6PreState out) (step6Child1Input G st inp out.X) := by
  have hact1 := step6Child1_activeBlocks hpre out
  have hcol_stored : ∀ b ∈ st.blocks G, ∀ j ∈ st.stored b,
      (step6PreState out).col j = st.col j := by
    intro b hb j hj
    have hnot : j ∉ outsideEdges G st inp out.X := fun hout =>
      Finset.disjoint_left.mp (hpre.disj_edges_allStored hG)
        (Finset.mem_filter.mp hout).1 (Finset.mem_biUnion.mpr ⟨b, hb, hj⟩)
    simp [step6PreState, hnot]
  have hvalid : ValidState G k (step6PreState out) :=
    { blk_lt := hpre.valid_state.blk_lt
      stored_empty_of_not_block := hpre.valid_state.stored_empty_of_not_block
      stored_lt_m := hpre.valid_state.stored_lt_m
      stored_colored := fun b hb j hj => by
        rw [hcol_stored b hb j hj]
        exact hpre.valid_state.stored_colored b hb j hj
      stored_inside := hpre.valid_state.stored_inside
      stored_forest := fun b hb i hi1 hik => by
        have hset : {j | j ∈ (step6PreState out).stored b ∧ (step6PreState out).col j = i} =
            {j | j ∈ st.stored b ∧ st.col j = i} := by
          ext j
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨hj, hc⟩ => ⟨hj, (hcol_stored b hb j hj).symm.trans hc⟩,
            fun ⟨hj, hc⟩ => ⟨hj, (hcol_stored b hb j hj).trans hc⟩⟩
        rw [hset]
        exact hpre.valid_state.stored_forest b hb i hi1 hik }
  have hcol_inX : ∀ j, edgeInsideBlocks G st.blk out.X j → (step6PreState out).col j = st.col j := by
    intro j hinX
    have hnot : j ∉ outsideEdges G st inp out.X := fun hout => (Finset.mem_filter.mp hout).2 hinX
    simp [step6PreState, hnot]
  refine
    { valid_state := hvalid
      oldBlocks_sub := out.X_sdiff_U_sub_old.trans hpre.oldBlocks_sub
      U_nonempty := firstHalf_ne_nil hU2
      U_nodup := firstHalf_nodup hpre.U_nodup
      U_lt_n := fun u hu => hpre.U_lt_n u (firstHalf_subset hu)
      U_singleton := fun u hu => hpre.U_singleton u (firstHalf_subset hu)
      U_disj_oldBlocks := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        exact (Finset.mem_sdiff.mp hb1).2 (List.mem_toFinset.mpr (firstHalf_subset (List.mem_toFinset.mp hb2)))
      oldEdges_lt_m := fun j hj => hpre.oldEdges_lt_m j (Finset.mem_filter.mp hj).1
      oldEdges_colored := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        rw [hcol_inX j (edgeInsideBlocks_mono Finset.sdiff_subset hf.2)]
        exact hpre.oldEdges_colored j hf.1
      oldEdges_inside := fun j hj => (Finset.mem_filter.mp hj).2
      oldEdges_between := fun j hj => hpre.oldEdges_between j (Finset.mem_filter.mp hj).1
      oldEdges_forest := fun i hi1 hik => by
        refine (hpre.oldEdges_forest i hi1 hik).mono ?_
        intro j ⟨hj, hcol⟩
        have hf := Finset.mem_filter.mp hj
        rw [hcol_inX j (edgeInsideBlocks_mono Finset.sdiff_subset hf.2)] at hcol
        exact ⟨hf.1, hcol⟩
      newEdges_lt_m := fun j hj => hpre.newEdges_lt_m j (Finset.mem_filter.mp hj).1
      newEdges_uncolored := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        rw [hcol_inX j hf.2.1]
        exact hpre.newEdges_uncolored j hf.1
      newEdges_inside := fun j hj => by
        rw [hact1]
        have hf := Finset.mem_filter.mp hj
        rcases edgeInsideBlocks_iff.mp hf.2.1 with ⟨e, he, h1, h2⟩
        have hnot2 := hf.2.2
        exact edgeInsideBlocks_iff.mpr ⟨e, he,
          Finset.mem_sdiff.mpr ⟨h1, fun h => hnot2 (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl h⟩)⟩,
          Finset.mem_sdiff.mpr ⟨h2, fun h => hnot2 (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inr h⟩)⟩⟩
      newEdges_meets_U := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        rcases edgeMeetsBlocks_iff.mp (hpre.newEdges_meets_U j hf.1) with ⟨e, he, hU⟩
        have hnot2 := hf.2.2
        rw [edgeMeetsBlocks_iff]
        refine ⟨e, he, ?_⟩
        rcases hU with h1 | h2
        · rw [← firstHalf_union_secondHalf inp.U, Finset.mem_union] at h1
          exact Or.inl (h1.resolve_right fun h => hnot2 (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl h⟩))
        · rw [← firstHalf_union_secondHalf inp.U, Finset.mem_union] at h2
          exact Or.inr (h2.resolve_right fun h => hnot2 (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inr h⟩)) }

/-! ### Step 6(b): Precondition for the second recursive call -/

/-- **Step 6(b) precondition**: after the first recursive call completes with `CallPost`, the
second recursive call adding `secondHalf U` to the first call's resulting blocks satisfies
`CallPre`. -/
theorem step6_child2_pre {G : Multigraph} (hG : G.IsValid) {k t : ℕ} {st st₁ : State}
    {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hU2 : 2 ≤ inp.U.length) {ret₁ : Finset ℕ} {unfilled₁ : ℕ}
    (hpost₁ : CallPost G k t (step6PreState out) (step6Child1Input G st inp out.X) st₁ ret₁ unfilled₁) :
    CallPre G k st₁ (step6Child2Input G st st₁ inp out.X ret₁) := by
  let inp₁ := step6Child1Input G st inp out.X
  let inp₂ := step6Child2Input G st st₁ inp out.X ret₁
  have hact1 : inp₁.activeBlocks = out.X \ (secondHalf inp.U).toFinset :=
    step6Child1_activeBlocks hpre out
  have hres1_eq : resultingBlocks G (step6PreState out) st₁ inp₁ = resultingBlocks G st st₁ inp₁ := rfl
  have hdisj_U2 : ∀ u ∈ secondHalf inp.U, u ∉ inp₁.activeBlocks := by
    intro u hu
    rw [hact1, Finset.mem_sdiff]
    exact fun h => h.2 (List.mem_toFinset.mpr hu)
  have hnew2_not_in1 : ∀ j ∈ inp₂.newEdges, j ∉ inp₁.oldEdges ∪ inp₁.newEdges := by
    intro j hj hmem
    have hf := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp hmem with hold1 | hnew1
    · exact Finset.disjoint_left.mp hpre.disj_oldEdges_newEdges (Finset.mem_filter.mp hold1).1 hf.1
    · exact (Finset.mem_filter.mp hnew1).2.2 hf.2.2
  refine
    { valid_state := hpost₁.valid_state
      oldBlocks_sub := CallPost.resultingBlocks_sub_blocks
      U_nonempty := secondHalf_ne_nil hU2
      U_nodup := secondHalf_nodup hpre.U_nodup
      U_lt_n := fun u hu => hpre.U_lt_n u (secondHalf_subset hu)
      U_singleton := fun u hu => by
        rw [hpost₁.untouched_blockVerts (hdisj_U2 u hu)]
        exact hpre.U_singleton u (secondHalf_subset hu)
      U_disj_oldBlocks := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        have hb_act1 : b ∈ inp₁.activeBlocks := hpost₁.resultingBlocks_sub_active (hres1_eq.symm ▸ hb1)
        exact hdisj_U2 b (List.mem_toFinset.mp hb2) hb_act1
      oldEdges_lt_m := hpost₁.ret_lt_m
      oldEdges_colored := hpost₁.ret_colored
      oldEdges_inside := hpost₁.ret_inside
      oldEdges_between := hpost₁.ret_between
      oldEdges_forest := hpost₁.ret_forest
      newEdges_lt_m := fun j hj => hpre.newEdges_lt_m j (Finset.mem_filter.mp hj).1
      newEdges_uncolored := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        rw [hpost₁.untouched_col j (hpre.newEdges_lt_m j hf.1) (hnew2_not_in1 j hj)]
        have hnotout : j ∉ outsideEdges G st inp out.X := fun h => (Finset.mem_filter.mp h).2 hf.2.1
        simp only [step6PreState, hnotout, ↓reduceIte]
        exact hpre.newEdges_uncolored j hf.1
      newEdges_inside := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        rcases edgeInsideBlocks_iff.mp hf.2.1 with ⟨e, he, h1, h2⟩
        have hval := hG e (List.mem_of_getElem? he)
        have hpt : ∀ v, st.blk v ∈ out.X → v < G.n → st₁.blk v ∈ inp₂.activeBlocks := by
          intro v hvX hvlt
          by_cases hv2 : st.blk v ∈ (secondHalf inp.U).toFinset
          · have hnot1 : st.blk v ∉ inp₁.activeBlocks := by
              rw [hact1, Finset.mem_sdiff]; exact fun h => h.2 hv2
            have heq := hpost₁.untouched_blk v hvlt hnot1
            exact Finset.mem_union_right _ (heq.symm ▸ hv2)
          · have hv1 : st.blk v ∈ inp₁.activeBlocks := by
              rw [hact1]; exact Finset.mem_sdiff.mpr ⟨hvX, hv2⟩
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨v, State.mem_regionVerts_iff.mpr ⟨hvlt, hv1⟩, rfl⟩)
        exact edgeInsideBlocks_iff.mpr ⟨e, he, hpt e.1 h1 hval.1, hpt e.2 h2 hval.2.1⟩
      newEdges_meets_U := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        rcases edgeMeetsBlocks_iff.mp hf.2.2 with ⟨e, he, huv⟩
        have hval := hG e (List.mem_of_getElem? he)
        rw [edgeMeetsBlocks_iff]
        refine ⟨e, he, ?_⟩
        rcases huv with h1 | h2
        · have hnot1 : st.blk e.1 ∉ inp₁.activeBlocks := by
            rw [hact1, Finset.mem_sdiff]; exact fun h => h.2 h1
          exact Or.inl ((hpost₁.untouched_blk e.1 hval.1 hnot1).symm ▸ h1)
        · have hnot1 : st.blk e.2 ∉ inp₁.activeBlocks := by
            rw [hact1, Finset.mem_sdiff]; exact fun h => h.2 h2
          exact Or.inr ((hpost₁.untouched_blk e.2 hval.2.1 hnot1).symm ▸ h2) }

/-! ### Lemma 4.3, Case 4: Step 6 (divide) -/

/-- **Lemma 4.3, Step 6 (Divide)** (Section 4.2): combining the two recursive
calls in Step 6 satisfies `CallPost` with `unfilled₁ + unfilled₂`. -/
theorem lemma_4_3_step6 {G : Multigraph} (hG : G.IsValid) {k t : ℕ} {st st₁ st₂ : State}
    {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (_hU2 : 2 ≤ inp.U.length) {ret₁ ret₂ : Finset ℕ} {unfilled₁ unfilled₂ : ℕ}
    (hpost₁ : CallPost G k t (step6PreState out) (step6Child1Input G st inp out.X) st₁ ret₁ unfilled₁)
    (hpost₂ : CallPost G k t st₁ (step6Child2Input G st st₁ inp out.X ret₁) st₂ ret₂ unfilled₂) :
    CallPost G k t st inp st₂ (step6Ret G st inp out.X ret₂) (unfilled₁ + unfilled₂) := by
  let st0 := step6PreState out
  let inp₁ := step6Child1Input G st inp out.X
  let inp₂ := step6Child2Input G st st₁ inp out.X ret₁
  have hact1 : inp₁.activeBlocks = out.X \ (secondHalf inp.U).toFinset :=
    step6Child1_activeBlocks hpre out
  have hX_sub_act : out.X ⊆ inp.activeBlocks := out.X_sub_active
  have hact1_sub_X : inp₁.activeBlocks ⊆ out.X := hact1 ▸ Finset.sdiff_subset
  have hres1_sub_X : resultingBlocks G st0 st₁ inp₁ ⊆ out.X :=
    hpost₁.resultingBlocks_sub_active.trans hact1_sub_X
  have hU2_sub_X : (secondHalf inp.U).toFinset ⊆ out.X := by
    intro b hb
    exact out.U_sub_X (List.mem_toFinset.mpr (secondHalf_subset (List.mem_toFinset.mp hb)))
  have hact2_sub_X : inp₂.activeBlocks ⊆ out.X :=
    Finset.union_subset hres1_sub_X hU2_sub_X
  -- Region of inp₂ under st₁ equals region of out.X under st
  have hreg2_eq_X : st₁.regionVerts G inp₂.activeBlocks = st.regionVerts G out.X := by
    ext v
    simp only [State.mem_regionVerts_iff]
    constructor
    · rintro ⟨hv, hact2⟩
      refine ⟨hv, ?_⟩
      by_contra hnotX
      have hnot1 : st.blk v ∉ inp₁.activeBlocks := fun h => hnotX (hact1_sub_X h)
      have hb1 : st₁.blk v = st.blk v := hpost₁.untouched_blk v hv hnot1
      exact hnotX (hact2_sub_X (hb1 ▸ hact2))
    · rintro ⟨hv, hvX⟩
      refine ⟨hv, ?_⟩
      by_cases hv2 : st.blk v ∈ (secondHalf inp.U).toFinset
      · have hnot1 : st.blk v ∉ inp₁.activeBlocks := by
          rw [hact1, Finset.mem_sdiff]; exact fun h => h.2 hv2
        have hb1 : st₁.blk v = st.blk v := hpost₁.untouched_blk v hv hnot1
        exact Finset.mem_union_right _ (hb1.symm ▸ hv2)
      · have hv1 : st.blk v ∈ inp₁.activeBlocks := by
          rw [hact1]; exact Finset.mem_sdiff.mpr ⟨hvX, hv2⟩
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨v, State.mem_regionVerts_iff.mpr ⟨hv, hv1⟩, rfl⟩)
  -- Vertices outside out.X are untouched by both calls
  have hunt_blk_X : ∀ v < G.n, st.blk v ∉ out.X → st₂.blk v = st.blk v := by
    intro v hv hnotX
    have hnot1 : st.blk v ∉ inp₁.activeBlocks := fun h => hnotX (hact1_sub_X h)
    have hb1 : st₁.blk v = st.blk v := hpost₁.untouched_blk v hv hnot1
    have hnot2 : st₁.blk v ∉ inp₂.activeBlocks := fun h => hnotX (hact2_sub_X (hb1 ▸ h))
    exact (hpost₂.untouched_blk v hv hnot2).trans hb1
  -- Vertices inside out.X stay inside out.X
  have hX_maps_X : ∀ v < G.n, st.blk v ∈ out.X → st₂.blk v ∈ out.X := by
    intro v hv hvX
    have hv2 : st₁.blk v ∈ inp₂.activeBlocks :=
      (State.mem_regionVerts_iff.mp (hreg2_eq_X.symm ▸ State.mem_regionVerts_iff.mpr ⟨hv, hvX⟩)).2
    exact hact2_sub_X (hpost₂.active_maps_into_active v hv hv2)
  -- Block sets X₂ = resultingBlocks of inp₂ = image of regionVerts out.X under st₂.blk
  let X₂ := resultingBlocks G st₁ st₂ inp₂
  have hX2_sub_X : X₂ ⊆ out.X := hpost₂.resultingBlocks_sub_active.trans hact2_sub_X
  have hX2_sub_res : X₂ ⊆ resultingBlocks G st st₂ inp := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rw [hreg2_eq_X] at hv
    have hv' := State.mem_regionVerts_iff.mp hv
    exact Finset.mem_image.mpr ⟨v, State.mem_regionVerts_iff.mpr ⟨hv'.1, hX_sub_act hv'.2⟩, rfl⟩
  have hX2_mem_iff : ∀ v < G.n, st₂.blk v ∈ X₂ ↔ st.blk v ∈ out.X := by
    intro v hv
    constructor
    · intro hmem
      by_contra hnotX
      rw [hunt_blk_X v hv hnotX] at hmem
      exact hnotX (hX2_sub_X hmem)
    · intro hvX
      exact Finset.mem_image.mpr ⟨v, hreg2_eq_X.symm ▸ State.mem_regionVerts_iff.mpr ⟨hv, hvX⟩, rfl⟩
  -- Disjointness of outsideEdges from child 1 and child 2 edges
  have hE1_inX : ∀ j ∈ inp₁.oldEdges ∪ inp₁.newEdges, edgeInsideBlocks G st.blk out.X j := by
    intro j hj
    rcases Finset.mem_union.mp hj with hold | hnew
    · exact edgeInsideBlocks_mono Finset.sdiff_subset (Finset.mem_filter.mp hold).2
    · exact (Finset.mem_filter.mp hnew).2.1
  have hE1_sub : inp₁.oldEdges ∪ inp₁.newEdges ⊆ inp.oldEdges ∪ inp.newEdges :=
    Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hret1_sub : ret₁ ⊆ inp₁.oldEdges ∪ inp₁.newEdges :=
    Finset.subset_union_left.trans hpost₁.ret_newlyStored_sub
  have hE2_inX : ∀ j ∈ inp₂.oldEdges ∪ inp₂.newEdges, edgeInsideBlocks G st.blk out.X j := by
    intro j hj
    rcases Finset.mem_union.mp hj with hold2 | hnew2
    · exact hE1_inX j (hret1_sub hold2)
    · exact (Finset.mem_filter.mp hnew2).2.1
  have hE2_sub : inp₂.oldEdges ∪ inp₂.newEdges ⊆ inp.oldEdges ∪ inp.newEdges :=
    Finset.union_subset (hret1_sub.trans hE1_sub)
      ((Finset.filter_subset _ _).trans Finset.subset_union_right)
  have hout_disj1 : Disjoint (outsideEdges G st inp out.X) (inp₁.oldEdges ∪ inp₁.newEdges) := by
    rw [Finset.disjoint_left]
    intro j hjout hj1
    exact (Finset.mem_filter.mp hjout).2 (hE1_inX j hj1)
  have hout_disj2 : Disjoint (outsideEdges G st inp out.X) (inp₂.oldEdges ∪ inp₂.newEdges) := by
    rw [Finset.disjoint_left]
    intro j hjout hj2
    exact (Finset.mem_filter.mp hjout).2 (hE2_inX j hj2)
  have hout_lt_m : ∀ j ∈ outsideEdges G st inp out.X, j < G.m := by
    intro j hj
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hj).1 with hold | hnew
    · exact hpre.oldEdges_lt_m j hold
    · exact hpre.newEdges_lt_m j hnew
  have hout_col : ∀ j ∈ outsideEdges G st inp out.X, st₂.col j = out.propCol j := by
    intro j hj
    have hjm := hout_lt_m j hj
    rw [hpost₂.untouched_col j hjm (Finset.disjoint_left.mp hout_disj2 hj),
      hpost₁.untouched_col j hjm (Finset.disjoint_left.mp hout_disj1 hj)]
    simp [step6PreState, hj]
  -- Newly stored edges split as (st₁ \ st) ∪ (st₂ \ st₁)
  have hstored0 : st0.allStored G = st.allStored G := rfl
  have hnewly_eq : st₂.allStored G \ st.allStored G =
      (st₁.allStored G \ st0.allStored G) ∪ (st₂.allStored G \ st₁.allStored G) := by
    rw [hstored0]
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have h01 := hpost₁.stored_mono
    have h12 := hpost₂.stored_mono
    rw [hstored0] at h01
    constructor
    · rintro ⟨h2, hnot0⟩
      by_cases h1 : j ∈ st₁.allStored G
      · exact Or.inl ⟨h1, hnot0⟩
      · exact Or.inr ⟨h2, h1⟩
    · rintro (⟨h1, hnot0⟩ | ⟨h2, hnot1⟩)
      · exact ⟨h12 h1, hnot0⟩
      · exact ⟨h2, fun h0 => hnot1 (h01 h0)⟩
  have hdef0 : st0.deficit G k = st.deficit G k := rfl
  have hblocks0 : st0.blocks G = st.blocks G := rfl
  have hnewly1_sub_E1 : st₁.allStored G \ st0.allStored G ⊆ inp₁.oldEdges ∪ inp₁.newEdges :=
    Finset.subset_union_right.trans hpost₁.ret_newlyStored_sub
  have hnewly2_sub_E2 : st₂.allStored G \ st₁.allStored G ⊆ inp₂.oldEdges ∪ inp₂.newEdges :=
    Finset.subset_union_right.trans hpost₂.ret_newlyStored_sub
  have hret2_sub_E2 : ret₂ ⊆ inp₂.oldEdges ∪ inp₂.newEdges :=
    Finset.subset_union_left.trans hpost₂.ret_newlyStored_sub
  -- Disjointness between (st₁ \ st) and (inp₂.oldEdges ∪ inp₂.newEdges)
  have hdisj_ns1_E2 : Disjoint (st₁.allStored G \ st0.allStored G) (inp₂.oldEdges ∪ inp₂.newEdges) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_union.mp hj2 with hret1 | hnew2
    · exact Finset.disjoint_left.mp hpost₁.disj_ret_newlyStored hret1 hj1
    · have hjE1 := hnewly1_sub_E1 hj1
      have hf2 := Finset.mem_filter.mp hnew2
      rcases Finset.mem_union.mp hjE1 with hold1 | hnew1
      · exact Finset.disjoint_left.mp hpre.disj_oldEdges_newEdges (Finset.mem_filter.mp hold1).1 hf2.1
      · exact (Finset.mem_filter.mp hnew1).2.2 hf2.2.2
  refine
    { valid_state := hpost₂.valid_state
      refines := hpost₁.refines.trans hpost₂.refines
      untouched_blk := fun v hv hnot => hunt_blk_X v hv (fun hX => hnot (hX_sub_act hX))
      active_maps_into_active := fun v hv hact => by
        by_cases hvX : st.blk v ∈ out.X
        · exact hX_sub_act (hX_maps_X v hv hvX)
        · rw [hunt_blk_X v hv hvX]; exact hact
      untouched_stored := fun b hb hnot => by
        have hnotX : b ∉ out.X := fun h => hnot (hX_sub_act h)
        have hnot1 : b ∉ inp₁.activeBlocks := fun h => hnotX (hact1_sub_X h)
        have hnot2 : b ∉ inp₂.activeBlocks := fun h => hnotX (hact2_sub_X h)
        have hb1 : b ∈ st₁.blocks G := by
          rw [hpost₁.blocks_eq]
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hnot1⟩)
        exact (hpost₂.untouched_stored b hb1 hnot2).trans (hpost₁.untouched_stored b hb hnot1)
      untouched_col := fun j hjm hnot => by
        have hnot1 : j ∉ inp₁.oldEdges ∪ inp₁.newEdges := fun h => hnot (hE1_sub h)
        have hnot2 : j ∉ inp₂.oldEdges ∪ inp₂.newEdges := fun h => hnot (hE2_sub h)
        have hnotout : j ∉ outsideEdges G st inp out.X := fun h => hnot (Finset.mem_filter.mp h).1
        rw [hpost₂.untouched_col j hjm hnot2, hpost₁.untouched_col j hjm hnot1]
        simp [step6PreState, hnotout]
      stored_mono := (hstored0 ▸ hpost₁.stored_mono).trans hpost₂.stored_mono
      ret_lt_m := fun j hj => by
        rcases Finset.mem_union.mp hj with hout | hret2
        · exact hout_lt_m j hout
        · exact hpost₂.ret_lt_m j hret2
      ret_colored := fun j hj => by
        rcases Finset.mem_union.mp hj with hout | hret2
        · rw [hout_col j hout]
          exact (lemma_4_1_1 hpre out).2 j hout
        · exact hpost₂.ret_colored j hret2
      ret_inside := fun j hj => by
        rcases Finset.mem_union.mp hj with hout | hret2
        · have hin : edgeInsideBlocks G st.blk inp.activeBlocks j := by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hout).1 with hold | hnew
            · exact edgeInsideBlocks_mono Finset.subset_union_left (hpre.oldEdges_inside j hold)
            · exact hpre.newEdges_inside j hnew
          rcases edgeInsideBlocks_iff.mp hin with ⟨e, he, h1, h2⟩
          have hval := hG e (List.mem_of_getElem? he)
          exact edgeInsideBlocks_iff.mpr ⟨e, he,
            Finset.mem_image.mpr ⟨e.1, State.mem_regionVerts_iff.mpr ⟨hval.1, h1⟩, rfl⟩,
            Finset.mem_image.mpr ⟨e.2, State.mem_regionVerts_iff.mpr ⟨hval.2.1, h2⟩, rfl⟩⟩
        · exact edgeInsideBlocks_mono hX2_sub_res (hpost₂.ret_inside j hret2)
      ret_between := fun j hj => by
        rcases Finset.mem_union.mp hj with hout | hret2
        · have hf := Finset.mem_filter.mp hout
          have hbet : edgeBetweenBlocks G st.blk j := by
            rcases Finset.mem_union.mp hf.1 with hold | hnew
            · exact hpre.oldEdges_between j hold
            · exact hpre.newEdges_between hG hnew
          rcases edgeBetweenBlocks_iff.mp hbet with ⟨e, he, hne⟩
          have hval := hG e (List.mem_of_getElem? he)
          rw [edgeBetweenBlocks_iff]
          refine ⟨e, he, ?_⟩
          by_cases h1 : st.blk e.1 ∈ out.X <;> by_cases h2 : st.blk e.2 ∈ out.X
          · exact absurd (edgeInsideBlocks_iff.mpr ⟨e, he, h1, h2⟩) hf.2
          · rw [hunt_blk_X e.2 hval.2.1 h2]
            exact fun heq => h2 (heq ▸ hX_maps_X e.1 hval.1 h1)
          · rw [hunt_blk_X e.1 hval.1 h1]
            exact fun heq => h1 (heq.symm ▸ hX_maps_X e.2 hval.2.1 h2)
          · rw [hunt_blk_X e.1 hval.1 h1, hunt_blk_X e.2 hval.2.1 h2]
            exact hne
        · exact hpost₂.ret_between j hret2
      ret_forest := fun i hi1 hik => by
        -- Apply Lemma 2.4 (`lemma_2_4_of_no_loop`) on G.mapVerts st₂.blk, contracting X₂ to G.n
        let Ein : Set ℕ := {j | j ∈ ret₂ ∧ st₂.col j = i}
        let Eout : Set ℕ := {j | j ∈ outsideEdges G st inp out.X ∧ st₂.col j = i}
        have hset : {j | j ∈ step6Ret G st inp out.X ret₂ ∧ st₂.col j = i} = Ein ∪ Eout := by
          ext j
          simp only [step6Ret, Finset.mem_union, Ein, Eout, Set.mem_union, Set.mem_ofPred_eq]
          tauto
        rw [hset]
        have hcomp : ((G.mapVerts st₂.blk).mapVerts (contractMap X₂ G.n)).edges =
            (G.mapVerts (contractMap out.X G.n ∘ st.blk)).edges := by
          rw [mapVerts_edges_comp]
          simp only [mapVerts]
          apply List.map_congr_left
          intro e he
          have hval := hG e he
          have hpt : ∀ v < G.n,
              contractMap X₂ G.n (st₂.blk v) = contractMap out.X G.n (st.blk v) := by
            intro v hv
            unfold contractMap
            by_cases hvX : st.blk v ∈ out.X
            · have hvX2 : st₂.blk v ∈ X₂ := (hX2_mem_iff v hv).mpr hvX
              simp [hvX, hvX2]
            · have hvnotX2 : st₂.blk v ∉ X₂ := fun h => hvX ((hX2_mem_iff v hv).mp h)
              simp only [hvX, hvnotX2, ↓reduceIte]
              exact hunt_blk_X v hv hvX
          exact Prod.ext (hpt e.1 hval.1) (hpt e.2 hval.2.1)
        have hno_loop : ∀ j ∈ Eout, ∀ w,
            ¬ ((G.mapVerts st₂.blk).mapVerts (contractMap X₂ G.n)).Joins j w w := by
          intro j ⟨hjout, _⟩ w hjoin
          rw [joins_of_edges_eq hcomp] at hjoin
          rcases mapVerts_joins_iff.mp hjoin with ⟨a, b, hab, ha, hb⟩
          have hval := hab.endpoints_lt hG
          have hf := Finset.mem_filter.mp hjout
          have hbet : edgeBetweenBlocks G st.blk j := by
            rcases Finset.mem_union.mp hf.1 with hold | hnew
            · exact hpre.oldEdges_between j hold
            · exact hpre.newEdges_between hG hnew
          have hne_blk : st.blk a ≠ st.blk b := fun heq =>
            hbet.2 ((inFibre_of_joins hab).mpr heq)
          have hlt1 := hpre.valid_state.blk_lt a hval.1
          have hlt2 := hpre.valid_state.blk_lt b hval.2.1
          have hceq : contractMap out.X G.n (st.blk a) = contractMap out.X G.n (st.blk b) :=
            ha.trans hb.symm
          unfold contractMap at hceq
          split_ifs at hceq with h1 h2 h2
          · exact hf.2 ((isInside_of_joins (mapVerts_joins_of_joins hab)).mpr ⟨h1, h2⟩)
          · omega
          · omega
          · exact hne_blk hceq
        have hvGn : ∀ b ∈ st.blocks G, b ∉ out.X → b ≠ G.n := by
          intro b hb _
          rcases State.mem_blocks_iff.mp hb with ⟨v, hv, rfl⟩
          have := hpre.valid_state.blk_lt v hv
          omega
        have hF_out : ((G.mapVerts st₂.blk).mapVerts (contractMap X₂ G.n)).IsForest Eout := by
          rw [isForest_of_edges_eq hcomp]
          have h413 := lemma_4_1_3 hG hpre out hvGn hi1 hik
          refine h413.mono ?_
          intro j ⟨hjout, hcol⟩
          exact ⟨hjout, (hout_col j hjout) ▸ hcol⟩
        exact lemma_2_4_of_no_loop hno_loop
          (fun j hj => hpost₂.ret_inside j hj.1)
          (hpost₂.ret_forest i hi1 hik)
          hF_out
      disj_ret_newlyStored := by
        rw [hnewly_eq, step6Ret, Finset.disjoint_union_left, Finset.disjoint_union_right,
          Finset.disjoint_union_right]
        refine ⟨⟨Finset.disjoint_of_subset_right hnewly1_sub_E1 hout_disj1,
          Finset.disjoint_of_subset_right hnewly2_sub_E2 hout_disj2⟩,
          ⟨Finset.disjoint_of_subset_left hret2_sub_E2 hdisj_ns1_E2.symm,
          hpost₂.disj_ret_newlyStored⟩⟩
      ret_newlyStored_sub := by
        rw [hnewly_eq, step6Ret]
        refine Finset.union_subset ?_ (Finset.union_subset (hnewly1_sub_E1.trans hE1_sub)
          (hnewly2_sub_E2.trans hE2_sub))
        exact Finset.union_subset (Finset.filter_subset _ _) (hret2_sub_E2.trans hE2_sub)
      oldEdges_covered := fun j hj => by
        rw [hnewly_eq, step6Ret]
        by_cases hinX : edgeInsideBlocks G st.blk out.X j
        · -- Old edges avoid U, so inside X means inside X \ U = inp₁.oldBlocks
          have hin1 : edgeInsideBlocks G st.blk (out.X \ inp.U.toFinset) j := by
            rcases edgeInsideBlocks_iff.mp hinX with ⟨e, he, h1, h2⟩
            have hnotU := hpre.oldEdges_not_meets_U hj
            exact edgeInsideBlocks_iff.mpr ⟨e, he,
              Finset.mem_sdiff.mpr ⟨h1, fun h => hnotU (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl h⟩)⟩,
              Finset.mem_sdiff.mpr ⟨h2, fun h => hnotU (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inr h⟩)⟩⟩
          have hj1 : j ∈ inp₁.oldEdges := Finset.mem_filter.mpr ⟨hj, hin1⟩
          rcases Finset.mem_union.mp (hpost₁.oldEdges_covered hj1) with hret1 | hns1
          · rcases Finset.mem_union.mp (hpost₂.oldEdges_covered hret1) with hret2 | hns2
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hret2)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ hns2)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hns1)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hj, hinX⟩))
      uncolored_new_inside_block := fun j hj hnot => by
        rw [hnewly_eq, step6Ret] at hnot
        have hinX : edgeInsideBlocks G st.blk out.X j := by
          by_contra hnotX
          apply hnot
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hj, hnotX⟩))
        by_cases hmeet2 : edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j
        · have hj2 : j ∈ inp₂.newEdges := Finset.mem_filter.mpr ⟨hj, hinX, hmeet2⟩
          have hnot2 : j ∉ ret₂ ∪ (st₂.allStored G \ st₁.allStored G) := by
            intro h
            apply hnot
            rcases Finset.mem_union.mp h with hr2 | hns2
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr2)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ hns2)
          rcases hpost₂.uncolored_new_inside_block j hj2 hnot2 with ⟨hcol0, b, hbX2, hinb⟩
          exact ⟨hcol0, b, hX2_sub_res hbX2, hinb⟩
        · have hj1 : j ∈ inp₁.newEdges := Finset.mem_filter.mpr ⟨hj, hinX, hmeet2⟩
          by_cases hcov1 : j ∈ ret₁ ∪ (st₁.allStored G \ st0.allStored G)
          · rcases Finset.mem_union.mp hcov1 with hret1 | hns1
            · exfalso
              apply hnot
              rcases Finset.mem_union.mp (hpost₂.oldEdges_covered hret1) with hr2 | hns2
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr2)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hns2)
            · exact absurd (Finset.mem_union_right _ (Finset.mem_union_left _ hns1)) hnot
          · rcases hpost₁.uncolored_new_inside_block j hj1 hcov1 with ⟨hcol0, b₁, hb1, hinb1⟩
            have hnot_in2 : j ∉ inp₂.oldEdges ∪ inp₂.newEdges := by
              intro h2
              rcases Finset.mem_union.mp h2 with hr1 | hn2
              · exact hcov1 (Finset.mem_union_left _ hr1)
              · exact hmeet2 (Finset.mem_filter.mp hn2).2.2
            have hcol2 : st₂.col j = 0 := by
              rw [hpost₂.untouched_col j (hpre.newEdges_lt_m j hj) hnot_in2, hcol0]
            rcases edgeInsideBlock_iff.mp hinb1 with ⟨e, he, h1, h2⟩
            have hval := hG e (List.mem_of_getElem? he)
            have hsame : st₂.blk e.1 = st₂.blk e.2 :=
              hpost₂.refines e.1 hval.1 e.2 hval.2.1 (h1.trans h2.symm)
            have he1_X : st.blk e.1 ∈ out.X := by
              rcases edgeInsideBlocks_iff.mp hinX with ⟨e', he', hx1, _⟩
              rw [he] at he'; cases he'; exact hx1
            refine ⟨hcol2, st₂.blk e.1, hX2_sub_res ((hX2_mem_iff e.1 hval.1).mpr he1_X), ?_⟩
            exact edgeInsideBlock_iff.mpr ⟨e, he, rfl, hsame.symm⟩
      deficit_eq := by
        rw [hpost₂.deficit_eq, hpost₁.deficit_eq, hdef0]
        omega
      blocks_card_le := hpost₂.blocks_card_le.trans (hblocks0 ▸ hpost₁.blocks_card_le)
      unfilled_le := by
        have h1 := hpost₁.unfilled_le
        have h2 := hpost₂.unfilled_le
        have hle1 := hpost₁.blocks_card_le
        have hle2 := hpost₂.blocks_card_le
        rw [hblocks0] at h1 hle1
        have hsum : t * (unfilled₁ + unfilled₂) ≤
            k * ((st.blocks G).card - (st₁.blocks G).card) +
            k * ((st₁.blocks G).card - (st₂.blocks G).card) := by
          rw [Nat.mul_add]
          exact Nat.add_le_add h1 h2
        rw [← Nat.mul_add] at hsum
        have hdiff : ((st.blocks G).card - (st₁.blocks G).card) +
            ((st₁.blocks G).card - (st₂.blocks G).card) =
            (st.blocks G).card - (st₂.blocks G).card := by omega
        rwa [hdiff] at hsum
      exact_zero := fun hexact hdef => by
        have hu1 : unfilled₁ = 0 := hpost₁.exact_zero hexact (hdef0.trans hdef)
        have hdef1 : st₁.deficit G k = 0 := by rw [hpost₁.deficit_eq, hdef0, hdef, hu1]
        have hu2 : unfilled₂ = 0 := hpost₂.exact_zero hexact hdef1
        omega }

/-! ### Inductive execution of the recursive procedure and Lemma 4.3 -/

/-- An execution of one recursive call of Section 4.1
transforming state `st` on input `inp` to state `st'`, returning `retEdges`, and incurring
`unfilled` unfilled places. Each constructor corresponds to one of the four exit cases
(Steps 1, 4, 5, 6). -/
inductive CallExec (G : Multigraph) (k t : ℕ) :
    State → CallInput → State → Finset ℕ → ℕ → Prop
  | step1 {st inp} (hno : inp.newEdges = ∅) :
      CallExec G k t st inp st inp.oldEdges 0
  | step4 {st inp} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hnomiss : missingEdges out = ∅) :
      CallExec G k t st inp (step4State out) (inp.oldEdges ∪ inp.newEdges) 0
  | step5 {st inp} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hmiss : (missingEdges out).Nonempty) (hmerge : shouldMerge t inp out.X)
      (rep : ℕ) (hrep : rep ∈ out.X) :
      CallExec G k t st inp (step5State out rep) (step5Ret out) (step5Unfilled k inp)
  | step6 {st inp} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hmiss : (missingEdges out).Nonempty) (hdiv : ¬ shouldMerge t inp out.X)
      {st₁ st₂ ret₁ ret₂ unfilled₁ unfilled₂}
      (hc₁ : CallExec G k t (step6PreState out) (step6Child1Input G st inp out.X)
        st₁ ret₁ unfilled₁)
      (hc₂ : CallExec G k t st₁ (step6Child2Input G st st₁ inp out.X ret₁)
        st₂ ret₂ unfilled₂) :
      CallExec G k t st inp st₂ (step6Ret G st inp out.X ret₂) (unfilled₁ + unfilled₂)

/-- **Lemma 4.3** (Forest invariants and edge accounting, Section 4.2):
every execution `CallExec` starting from a state and input satisfying `CallPre` ends in a state
satisfying `CallPost`. -/
theorem lemma_4_3 {G : Multigraph} (hG : G.IsValid) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {st st' : State} {inp : CallInput} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpre : CallPre G k st inp)
    (hexec : CallExec G k t st inp st' retEdges unfilled) :
    CallPost G k t st inp st' retEdges unfilled := by
  induction hexec with
  | step1 hno => exact lemma_4_3_step1 hpre hno
  | step4 hne out hnomiss => exact lemma_4_3_step4 hG hpre hne out hnomiss
  | step5 _ out _ hmerge rep hrep => exact lemma_4_3_step5 hG hk ht hpre out hmerge hrep
  | @step6 _ inp' _ out _ hdiv _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hU2 : 2 ≤ inp'.U.length := by
      have hpos := hpre.U_length_pos
      have hne1 : inp'.U.length ≠ 1 := fun h => hdiv (Or.inl h)
      omega
    have hpre₁ := step6_child1_pre hG hpre out hU2
    have hpost₁ := ih₁ hpre₁
    have hpre₂ := step6_child2_pre hG hpre out hU2 hpost₁
    have hpost₂ := ih₂ hpre₂
    exact lemma_4_3_step6 hG hpre out hU2 hpost₁ hpost₂

end Arboricity.Add

