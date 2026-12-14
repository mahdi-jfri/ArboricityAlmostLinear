module

public import Arboricity.Star.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeDrop

/-!
# Walks, cycles, and simple-path uniqueness in forests

This file proves the basic edge, endpoint, and walk lemmas used throughout `Arboricity.Star`:

* endpoint and incidence lemmas (`edges_getElem?_eq_some`, `joins_iff_endpoints`,
  `isMeeting_singleton_iff`, `isInside_iff`, `newEdgeOther_*`);
* walk reversal, splitting, and Lemma 2.1 (`exists_cycle_of_closed_walk`,
  `not_closed_walk_of_isForest`: a forest has no nonempty closed walk with distinct edges);
* `simple_walk_unique`: in a forest of a valid multigraph, two walks with the same endpoints
  and no repeated vertices are equal.
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Basic edge and endpoint lemmas -/

public section

lemma edges_getElem?_eq_some {H : Multigraph} {e : ℕ} (he : e < H.m) :
    H.edges[e]? = some (edgeFst H e, edgeSnd H e) := by
  have h : e < H.edges.length := he
  simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

lemma edgeFst_lt {H : Multigraph} (hH : H.IsValid) {e : ℕ} (he : e < H.m) :
    edgeFst H e < H.n := by
  have hmem : (edgeFst H e, edgeSnd H e) ∈ H.edges :=
    List.mem_of_getElem? (edges_getElem?_eq_some he)
  exact (hH _ hmem).1

lemma edgeSnd_lt {H : Multigraph} (hH : H.IsValid) {e : ℕ} (he : e < H.m) :
    edgeSnd H e < H.n := by
  have hmem : (edgeFst H e, edgeSnd H e) ∈ H.edges :=
    List.mem_of_getElem? (edges_getElem?_eq_some he)
  exact (hH _ hmem).2.1

lemma edgeFst_ne_edgeSnd {H : Multigraph} (hH : H.IsValid) {e : ℕ} (he : e < H.m) :
    edgeFst H e ≠ edgeSnd H e := by
  have hmem : (edgeFst H e, edgeSnd H e) ∈ H.edges :=
    List.mem_of_getElem? (edges_getElem?_eq_some he)
  exact (hH _ hmem).2.2

lemma joins_iff_endpoints {H : Multigraph} {e u v : ℕ} :
    H.Joins e u v ↔
      e < H.m ∧ ((u = edgeFst H e ∧ v = edgeSnd H e) ∨ (u = edgeSnd H e ∧ v = edgeFst H e)) := by
  unfold Multigraph.Joins
  by_cases he : e < H.m
  · rw [edges_getElem?_eq_some he]
    simp only [he, true_and, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
  · have hnone : H.edges[e]? = none := List.getElem?_eq_none (Nat.le_of_not_lt he)
    simp [hnone, he]

lemma joins_lt {H : Multigraph} {e u v : ℕ} (h : H.Joins e u v) : e < H.m :=
  (joins_iff_endpoints.mp h).1

lemma joins_symm {H : Multigraph} {e u v : ℕ} (h : H.Joins e u v) : H.Joins e v u := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma joins_ne {H : Multigraph} (hH : H.IsValid) {e u v : ℕ} (h : H.Joins e u v) : u ≠ v := by
  rcases joins_iff_endpoints.mp h with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact edgeFst_ne_edgeSnd hH he
  · exact (edgeFst_ne_edgeSnd hH he).symm

lemma joins_left_lt {H : Multigraph} (hH : H.IsValid) {e u v : ℕ} (h : H.Joins e u v) :
    u < H.n := by
  rcases joins_iff_endpoints.mp h with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact edgeFst_lt hH he
  · exact edgeSnd_lt hH he

lemma joins_right_lt {H : Multigraph} (hH : H.IsValid) {e u v : ℕ} (h : H.Joins e u v) :
    v < H.n :=
  joins_left_lt hH (joins_symm h)

lemma joins_eq_or_eq {H : Multigraph} {e u v u' v' : ℕ}
    (h1 : H.Joins e u v) (h2 : H.Joins e u' v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h1] at h2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h2
  · exact Or.inl h2
  · exact Or.inr h2
  · exact Or.inr ⟨h2.2, h2.1⟩
  · exact Or.inl ⟨h2.2, h2.1⟩

lemma isMeeting_iff {H : Multigraph} {S : Finset ℕ} {e : ℕ} :
    H.IsMeeting S e ↔ e < H.m ∧ (edgeFst H e ∈ S ∨ edgeSnd H e ∈ S) := by
  unfold Multigraph.IsMeeting
  by_cases he : e < H.m
  · rw [edges_getElem?_eq_some he]
    simp [he]
  · have hnone : H.edges[e]? = none := List.getElem?_eq_none (Nat.le_of_not_lt he)
    simp [hnone, he]

lemma isMeeting_singleton_iff {H : Multigraph} {v e : ℕ} :
    H.IsMeeting {v} e ↔ e < H.m ∧ (edgeFst H e = v ∨ edgeSnd H e = v) := by
  simp [isMeeting_iff]

lemma isInside_iff {H : Multigraph} {S : Finset ℕ} {e : ℕ} :
    H.IsInside S e ↔ e < H.m ∧ edgeFst H e ∈ S ∧ edgeSnd H e ∈ S := by
  unfold Multigraph.IsInside
  by_cases he : e < H.m
  · rw [edges_getElem?_eq_some he]
    simp [he]
  · have hnone : H.edges[e]? = none := List.getElem?_eq_none (Nat.le_of_not_lt he)
    simp [hnone, he]

lemma joins_isMeeting_left {H : Multigraph} {e u v : ℕ} (h : H.Joins e u v) :
    H.IsMeeting {u} e := by
  rcases joins_iff_endpoints.mp h with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp [isMeeting_singleton_iff, he]

lemma joins_isMeeting_right {H : Multigraph} {e u v : ℕ} (h : H.Joins e u v) :
    H.IsMeeting {v} e :=
  joins_isMeeting_left (joins_symm h)

lemma exists_joins_of_isMeeting {H : Multigraph} {v e : ℕ} (h : H.IsMeeting {v} e) :
    ∃ w, H.Joins e v w := by
  rcases isMeeting_singleton_iff.mp h with ⟨he, h1 | h2⟩
  · exact ⟨edgeSnd H e, joins_iff_endpoints.mpr ⟨he, Or.inl ⟨h1.symm, rfl⟩⟩⟩
  · exact ⟨edgeFst H e, joins_iff_endpoints.mpr ⟨he, Or.inr ⟨h2.symm, rfl⟩⟩⟩

lemma isOldEdge_fst_ne_root {H : Multigraph} {r e : ℕ} (h : IsOldEdge H r e) :
    edgeFst H e ≠ r := by
  intro heq
  exact h.2 (isMeeting_singleton_iff.mpr ⟨h.1, Or.inl heq⟩)

lemma isOldEdge_snd_ne_root {H : Multigraph} {r e : ℕ} (h : IsOldEdge H r e) :
    edgeSnd H e ≠ r := by
  intro heq
  exact h.2 (isMeeting_singleton_iff.mpr ⟨h.1, Or.inr heq⟩)

lemma newEdgeOther_joins {H : Multigraph} {r e : ℕ} (h : IsNewEdge H r e) :
    H.Joins e r (newEdgeOther H r e) := by
  rcases isMeeting_singleton_iff.mp h.2 with ⟨he, h1 | h2⟩
  · unfold newEdgeOther
    simp only [h1, ↓reduceIte]
    exact joins_iff_endpoints.mpr ⟨he, Or.inl ⟨h1.symm, rfl⟩⟩
  · unfold newEdgeOther
    split_ifs with h1
    · exact joins_iff_endpoints.mpr ⟨he, Or.inl ⟨h1.symm, rfl⟩⟩
    · exact joins_iff_endpoints.mpr ⟨he, Or.inr ⟨h2.symm, rfl⟩⟩

lemma newEdgeOther_ne_root {H : Multigraph} (hH : H.IsValid) {r e : ℕ} (h : IsNewEdge H r e) :
    newEdgeOther H r e ≠ r :=
  (joins_ne hH (newEdgeOther_joins h)).symm

lemma newEdgeOther_lt {H : Multigraph} (hH : H.IsValid) {r e : ℕ} (h : IsNewEdge H r e) :
    newEdgeOther H r e < H.n :=
  joins_right_lt hH (newEdgeOther_joins h)

lemma newEdgeOther_isMeeting {H : Multigraph} {r e : ℕ} (h : IsNewEdge H r e) :
    H.IsMeeting {newEdgeOther H r e} e :=
  joins_isMeeting_right (newEdgeOther_joins h)

lemma eq_newEdgeOther_of_isMeeting {H : Multigraph} {r e v : ℕ}
    (hnew : IsNewEdge H r e) (hmeet : H.IsMeeting {v} e) (hvr : v ≠ r) :
    v = newEdgeOther H r e := by
  have hj := newEdgeOther_joins hnew
  rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩ <;>
    rcases joins_iff_endpoints.mp hj with ⟨_, ⟨hr, ho⟩ | ⟨hr, ho⟩⟩ <;>
    omega

lemma oldColorEdges_subset_color (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j : ℕ) :
    oldColorEdges H r c j ⊆ {e | c e = j} :=
  fun _ h => h.2

lemma color_pos_of_isOldEdge {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {e : ℕ} (he : IsOldEdge H r e) : 1 ≤ c e := by
  have hne : c e ≠ 0 := (hc.2 e he.1).mpr he.2
  omega

lemma color_le_of_isOldEdge {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {e : ℕ} (he : IsOldEdge H r e) : c e ≤ k :=
  hc.1.1 e he.1

/-! ### Walk operations and Lemma 2.1 (cycles from closed walks) -/

/-- Reverse a walk's step list starting at `u`. -/
@[expose] def reverseWalk : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | u, (e, v) :: rest => reverseWalk v rest ++ [(e, u)]

/-- The `i`-th vertex along a walk starting at `u` (`i = 0` gives `u`). -/
@[expose] def walkVert (u : ℕ) (steps : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (u :: steps.map Prod.snd).getD i 0

lemma isWalk_mono {H : Multigraph} {F₁ F₂ : Set ℕ} (hsub : F₁ ⊆ F₂)
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : H.IsWalk F₁ u steps v) :
    H.IsWalk F₂ u steps v := by
  induction hw with
  | nil u => exact .nil u
  | cons he hj _ ih => exact .cons (hsub he) hj ih

lemma oldColorEdges_isForest {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    H.IsForest (oldColorEdges H r c j) := by
  intro u steps hcyc
  exact hc.1.2 j hj1 hjk u steps
    ⟨isWalk_mono (oldColorEdges_subset_color H r c j) hcyc.1, hcyc.2.1, hcyc.2.2⟩

lemma isWalk_append {H : Multigraph} {F : Set ℕ} {u v w : ℕ} {s₁ s₂ : List (ℕ × ℕ)}
    (h1 : H.IsWalk F u s₁ v) (h2 : H.IsWalk F v s₂ w) :
    H.IsWalk F u (s₁ ++ s₂) w := by
  induction h1 with
  | nil _ => exact h2
  | cons he hj _ ih => exact .cons he hj (ih h2)

lemma isWalk_reverse {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) :
    H.IsWalk F v (reverseWalk u steps) u := by
  induction hw with
  | nil u => exact .nil u
  | cons he hj _ ih =>
    exact isWalk_append ih (.cons he (joins_symm hj) (.nil _))

lemma length_reverseWalk (u : ℕ) (steps : List (ℕ × ℕ)) :
    (reverseWalk u steps).length = steps.length := by
  induction steps generalizing u with
  | nil => rfl
  | cons p rest ih =>
    simp [reverseWalk, ih]

lemma edges_reverseWalk (u : ℕ) (steps : List (ℕ × ℕ)) :
    (reverseWalk u steps).map Prod.fst = (steps.map Prod.fst).reverse := by
  induction steps generalizing u with
  | nil => rfl
  | cons p rest ih =>
    simp [reverseWalk, ih]

lemma verts_reverseWalk {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) :
    v :: (reverseWalk u steps).map Prod.snd = (u :: steps.map Prod.snd).reverse := by
  induction hw with
  | nil u => rfl
  | cons _ _ _ ih =>
    simp [reverseWalk, List.map_append, ← List.cons_append, ih]

lemma isWalk_edge_mem {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) {p : ℕ × ℕ} (hp : p ∈ steps) :
    p.1 ∈ F ∧ p.1 < H.m := by
  induction hw with
  | nil _ => cases hp
  | cons he hj _ ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨he, joins_lt hj⟩
    · exact ih hmem

lemma isWalk_getLast_snd {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) (hne : steps ≠ []) :
    (steps.getLast hne).2 = v := by
  induction hw with
  | nil _ => exact absurd rfl hne
  | cons _ _ rest ih =>
    cases rest with
    | nil => rfl
    | cons _ _ _ =>
      simp only [List.getLast_cons (List.cons_ne_nil _ _)]
      exact ih (List.cons_ne_nil _ _)

lemma walkVert_zero (u : ℕ) (steps : List (ℕ × ℕ)) :
    walkVert u steps 0 = u := rfl

lemma walkVert_succ (u : ℕ) (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (i : ℕ) :
    walkVert u (p :: rest) (i + 1) = walkVert p.2 rest i := rfl

lemma walkVert_length {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) :
    walkVert u steps steps.length = v := by
  induction hw with
  | nil _ => rfl
  | cons _ _ _ ih => exact ih

lemma isWalk_take {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) {i : ℕ} (hi : i ≤ steps.length) :
    H.IsWalk F u (steps.take i) (walkVert u steps i) := by
  induction hw generalizing i with
  | nil u =>
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    exact .nil u
  | cons he hj _ ih =>
    cases i with
    | zero => exact .nil _
    | succ i' =>
      exact .cons he hj (ih (Nat.le_of_succ_le_succ hi))

lemma isWalk_drop {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) {i : ℕ} (hi : i ≤ steps.length) :
    H.IsWalk F (walkVert u steps i) (steps.drop i) v := by
  induction hw generalizing i with
  | nil u =>
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    exact .nil u
  | cons _ _ _ ih =>
    cases i with
    | zero => exact .cons ‹_› ‹_› ‹_›
    | succ i' => exact ih (Nat.le_of_succ_le_succ hi)

lemma isWalk_step_joins {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v) {i : ℕ} (hi : i < steps.length) :
    H.Joins (steps[i]'hi).1 (walkVert u steps i) (walkVert u steps (i + 1)) := by
  induction hw generalizing i with
  | nil _ => exact absurd hi (Nat.not_lt_zero _)
  | cons _ hj _ ih =>
    cases i with
    | zero => exact hj
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

lemma walkVert_eq_getElem (u : ℕ) (steps : List (ℕ × ℕ)) {i : ℕ} (hi : i ≤ steps.length) :
    walkVert u steps i = (u :: steps.map Prod.snd)[i]'(by simp; omega) := by
  unfold walkVert
  exact List.getD_eq_getElem _ _ _

lemma walkVert_succ_eq_snd (u : ℕ) (steps : List (ℕ × ℕ)) {i : ℕ} (hi : i < steps.length) :
    walkVert u steps (i + 1) = (steps[i]'hi).2 := by
  rw [walkVert_eq_getElem u steps (Nat.succ_le_of_lt hi)]
  simp

/-- A closed walk with at least one edge and no repeated edges contains a cycle (Lemma 2.1). -/
lemma exists_cycle_of_closed_walk {H : Multigraph} (hH : H.IsValid) {F : Set ℕ}
    {u : ℕ} {steps : List (ℕ × ℕ)} (hw : H.IsWalk F u steps u)
    (hlen : 1 ≤ steps.length) (hnodup : (steps.map Prod.fst).Nodup) :
    ∃ w cs, H.IsCycle F w cs := by
  induction hn : steps.length using Nat.strong_induction_on generalizing u steps with
  | ind n ih =>
    by_cases hvn : (steps.map Prod.snd).Nodup
    · refine ⟨u, steps, hw, ?_, hvn⟩
      have hcard : (steps.map Prod.fst).toFinset.card = steps.length := by
        rw [List.toFinset_card_of_nodup hnodup, List.length_map]
      rw [hcard]
      by_contra hlt
      have h1 : steps.length = 1 := by omega
      cases steps with
      | nil => simp at h1
      | cons p rest =>
        cases rest with
        | nil =>
          cases hw with
          | cons _ hj restw =>
            cases restw with
            | nil => exact joins_ne hH hj rfl
        | cons _ _ => simp at h1
    · rw [List.nodup_iff_injective_getElem] at hvn
      simp only [Function.Injective] at hvn
      push Not at hvn
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hvn
      have hne' : i ≠ j := fun h => hne (Fin.ext h)
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at heq
      have aux : ∀ a b (ha : a < steps.length) (hb : b < steps.length),
          (steps[a]'ha).2 = (steps[b]'hb).2 → a < b → ∃ w cs, H.IsCycle F w cs := by
        intro a b ha hb hab hlt
        have hw_drop := isWalk_drop hw (Nat.succ_le_of_lt ha)
        have hdrop_len : (steps.drop (a + 1)).length = steps.length - (a + 1) := List.length_drop
        have hle_sub : b - a ≤ (steps.drop (a + 1)).length := by omega
        have hw_sub := isWalk_take hw_drop hle_sub
        have hstart : walkVert u steps (a + 1) = (steps[a]'ha).2 := walkVert_succ_eq_snd u steps ha
        have hend : walkVert (walkVert u steps (a + 1)) (steps.drop (a + 1)) (b - a) =
            (steps[b]'hb).2 := by
          have hpos : 1 ≤ b - a := by omega
          have hlt_drop : b - a - 1 < (steps.drop (a + 1)).length := by omega
          have h1 : walkVert (walkVert u steps (a + 1)) (steps.drop (a + 1)) (b - a) =
              ((steps.drop (a + 1))[b - a - 1]'hlt_drop).2 := by
            have := walkVert_succ_eq_snd (walkVert u steps (a + 1)) (steps.drop (a + 1)) hlt_drop
            rwa [Nat.sub_add_cancel hpos] at this
          rw [h1, List.getElem_drop]
          congr 2
          omega
        rw [hend, hstart, ← hab] at hw_sub
        have hsub_len : ((steps.drop (a + 1)).take (b - a)).length = b - a := by
          rw [List.length_take]; omega
        have hsub_lt : ((steps.drop (a + 1)).take (b - a)).length < n := by omega
        have hsub_pos : 1 ≤ ((steps.drop (a + 1)).take (b - a)).length := by omega
        have hsub_nodup : (((steps.drop (a + 1)).take (b - a)).map Prod.fst).Nodup := by
          have h1 : ((steps.drop (a + 1)).take (b - a)).Sublist steps :=
            (List.take_sublist _ _).trans (List.drop_sublist _ _)
          exact hnodup.sublist (h1.map Prod.fst)
        exact ih _ hsub_lt hw_sub hsub_pos hsub_nodup rfl
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact aux i j hi hj heq hlt
      · exact aux j i hj hi heq.symm hlt

/-- In a forest of a valid multigraph, no nonempty closed walk uses distinct edges. -/
lemma not_closed_walk_of_isForest {H : Multigraph} (hH : H.IsValid) {F : Set ℕ}
    (hF : H.IsForest F) {u : ℕ} {steps : List (ℕ × ℕ)} (hw : H.IsWalk F u steps u)
    (hlen : 1 ≤ steps.length) (hnodup : (steps.map Prod.fst).Nodup) : False := by
  obtain ⟨w, cs, hcyc⟩ := exists_cycle_of_closed_walk hH hw hlen hnodup
  exact hF w cs hcyc

/-- Every walk with no repeated vertices has no repeated edges. -/
lemma edges_nodup_of_verts_nodup {H : Multigraph} {F : Set ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : H.IsWalk F u steps v)
    (hvn : (u :: steps.map Prod.snd).Nodup) : (steps.map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem] at hvn ⊢
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  apply Fin.ext
  by_contra hne
  have aux : ∀ a b (ha : a < steps.length) (hb : b < steps.length),
      (steps[a]'ha).1 = (steps[b]'hb).1 → a < b → False := by
    intro a b ha hb hab hlt
    have h1 := isWalk_step_joins hw ha
    have h2 := isWalk_step_joins hw hb
    rw [hab] at h1
    rcases joins_eq_or_eq h1 h2 with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [walkVert_eq_getElem u steps (Nat.le_of_lt ha),
          walkVert_eq_getElem u steps (Nat.le_of_lt hb)] at hEq
      have := @hvn ⟨a, by simp; omega⟩ ⟨b, by simp; omega⟩ hEq
      simp only [Fin.mk.injEq] at this
      omega
    · rw [walkVert_eq_getElem u steps (Nat.le_of_lt ha),
          walkVert_eq_getElem u steps (Nat.succ_le_of_lt hb)] at hEq
      have := @hvn ⟨a, by simp; omega⟩ ⟨b + 1, by simp; omega⟩ hEq
      simp only [Fin.mk.injEq] at this
      omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux i j hi hj heq hlt
  · exact aux j i hj hi heq.symm hlt

/-- A shortest walk from `u` to `v` in `F` has no repeated vertices. -/
lemma shortest_walk_verts_nodup {H : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F u steps v)
    (hmin : ∀ steps', H.IsWalk F u steps' v → steps.length ≤ steps'.length) :
    (u :: steps.map Prod.snd).Nodup := by
  by_contra hdup
  rw [List.nodup_iff_injective_getElem] at hdup
  simp only [Function.Injective] at hdup
  push Not at hdup
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hdup
  have hne' : i ≠ j := fun h => hne (Fin.ext h)
  simp only [List.length_cons, List.length_map] at hi hj
  have aux : ∀ a b (ha : a ≤ steps.length) (hb : b ≤ steps.length),
      (u :: steps.map Prod.snd)[a]'(by simp; omega) =
        (u :: steps.map Prod.snd)[b]'(by simp; omega) → a < b → False := by
    intro a b ha hb hab hlt
    have h1 := isWalk_take hw ha
    have h2 := isWalk_drop hw hb
    have hveq : walkVert u steps a = walkVert u steps b := by
      rw [walkVert_eq_getElem u steps ha, walkVert_eq_getElem u steps hb]
      exact hab
    rw [← hveq] at h2
    have hw' := isWalk_append h1 h2
    have hle := hmin _ hw'
    simp only [List.length_append, List.length_take, List.length_drop] at hle
    omega
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact aux i j (by omega) (by omega) heq hlt
  · exact aux j i (by omega) (by omega) heq.symm hlt

/-- Every walk from `u` to `v` contains a simple walk (no repeated vertices) of no larger length. -/
lemma exists_simple_walk {H : Multigraph} {F : Set ℕ} {u v : ℕ}
    (hreach : ReachableIn H F u v) :
    ∃ steps, H.IsWalk F u steps v ∧ (u :: steps.map Prod.snd).Nodup ∧
      ∀ steps', H.IsWalk F u steps' v → steps.length ≤ steps'.length := by
  have hne : ({d : ℕ | ∃ steps, H.IsWalk F u steps v ∧ steps.length = d}).Nonempty := by
    obtain ⟨steps, hw⟩ := hreach
    exact ⟨steps.length, steps, hw, rfl⟩
  obtain ⟨steps, hw, hlen⟩ := Nat.sInf_mem hne
  have hmin : ∀ steps', H.IsWalk F u steps' v → steps.length ≤ steps'.length := fun s hs => by
    rw [hlen]
    exact Nat.sInf_le ⟨s, hs, rfl⟩
  exact ⟨steps, hw, shortest_walk_verts_nodup hw hmin, hmin⟩

end

/-! ### Uniqueness of simple walks in a forest -/

private lemma no_two_edge_disjoint_simple_walks {H : Multigraph} (hH : H.IsValid) {F : Set ℕ}
    (hF : H.IsForest F) {u v : ℕ} {s₁ s₂ : List (ℕ × ℕ)}
    (h1 : H.IsWalk F u s₁ v) (h2 : H.IsWalk F u s₂ v)
    (hn1 : (u :: s₁.map Prod.snd).Nodup) (hn2 : (u :: s₂.map Prod.snd).Nodup)
    (hdisj : ∀ x, x ∈ s₁.map Prod.fst → x ∉ s₂.map Prod.fst)
    (hlen : 1 ≤ s₁.length + s₂.length) : False := by
  have he1 := edges_nodup_of_verts_nodup h1 hn1
  have he2 := edges_nodup_of_verts_nodup h2 hn2
  have hclosed := isWalk_append h1 (isWalk_reverse h2)
  have hclen : 1 ≤ (s₁ ++ reverseWalk u s₂).length := by
    rw [List.length_append, length_reverseWalk]; omega
  have hcnodup : ((s₁ ++ reverseWalk u s₂).map Prod.fst).Nodup := by
    rw [List.map_append, edges_reverseWalk, List.nodup_append]
    refine ⟨he1, List.nodup_reverse.mpr he2, ?_⟩
    intro a ha b hb hab
    subst hab
    exact hdisj a ha (List.mem_reverse.mp hb)
  exact not_closed_walk_of_isForest hH hF hclosed hclen hcnodup

public section

/-- In a forest, two walks with the same endpoints and no repeated vertices are equal. -/
lemma simple_walk_unique {H : Multigraph} (hH : H.IsValid) {F : Set ℕ}
    (hF : H.IsForest F) {u v : ℕ} {P Q : List (ℕ × ℕ)}
    (hP : H.IsWalk F u P v) (hQ : H.IsWalk F u Q v)
    (hnP : (u :: P.map Prod.snd).Nodup) (hnQ : (u :: Q.map Prod.snd).Nodup) :
    P = Q := by
  induction hn : P.length + Q.length using Nat.strong_induction_on generalizing u v P Q with
  | ind n ih =>
    cases P with
    | nil =>
      cases hP with
      | nil =>
        cases Q with
        | nil => rfl
        | cons q Qrest =>
          exfalso
          exact not_closed_walk_of_isForest hH hF hQ (by simp)
            (edges_nodup_of_verts_nodup hQ hnQ)
    | cons p Prest =>
      cases Q with
      | nil =>
        cases hQ with
        | nil =>
          exfalso
          exact not_closed_walk_of_isForest hH hF hP (by simp)
            (edges_nodup_of_verts_nodup hP hnP)
      | cons q Qrest =>
        rcases p with ⟨ep, vp⟩
        rcases q with ⟨eq, vq⟩
        cases hP with
        | cons heP hjP hPrest =>
          cases hQ with
          | cons heQ hjQ hQrest =>
            by_cases heq : ep = eq
            · have hv_eq : vp = vq := by
                rw [heq] at hjP
                rcases joins_eq_or_eq hjP hjQ with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact h2
                · exact absurd h1 (joins_ne hH hjQ)
              subst heq hv_eq
              have hnPr : (vp :: Prest.map Prod.snd).Nodup := (List.nodup_cons.mp hnP).2
              have hnQr : (vp :: Qrest.map Prod.snd).Nodup := (List.nodup_cons.mp hnQ).2
              have hrest : Prest = Qrest :=
                ih (Prest.length + Qrest.length) (by simp at hn; omega) hPrest hQrest hnPr hnQr rfl
              rw [hrest]
            · exfalso
              let T : Finset ℕ := (Finset.range (Prest.length + 1)).filter fun i =>
                walkVert vp Prest i ∈ vq :: Qrest.map Prod.snd
              have hv_in : Prest.length ∈ T := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
                rw [walkVert_length hPrest, ← walkVert_length hQrest,
                    walkVert_eq_getElem vq Qrest le_rfl]
                exact List.getElem_mem _
              let i := T.min' ⟨Prest.length, hv_in⟩
              have hi_mem : i ∈ T := Finset.min'_mem T ⟨Prest.length, hv_in⟩
              have hi_le : i ≤ Prest.length := by
                have := (Finset.mem_filter.mp hi_mem).1
                rw [Finset.mem_range] at this; omega
              have hwi_in : walkVert vp Prest i ∈ vq :: Qrest.map Prod.snd :=
                (Finset.mem_filter.mp hi_mem).2
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hwi_in
              have hj_le : j ≤ Qrest.length := by simp at hj_lt; omega
              have hveq : walkVert vq Qrest j = walkVert vp Prest i := by
                rw [walkVert_eq_getElem vq Qrest hj_le]
                exact hj_eq
              let w := walkVert vp Prest i
              let A := (ep, vp) :: Prest.take i
              let B := (eq, vq) :: Qrest.take j
              have hA : H.IsWalk F u A w := .cons heP hjP (isWalk_take hPrest hi_le)
              have hB : H.IsWalk F u B w := by
                have h := isWalk_take hQrest hj_le
                rw [hveq] at h
                exact .cons heQ hjQ h
              have hnA : (u :: A.map Prod.snd).Nodup := by
                have hsub : (u :: A.map Prod.snd).Sublist (u :: ((ep, vp) :: Prest).map Prod.snd) := by
                  simp only [A, List.map_cons, List.map_take]
                  exact .cons_cons _ (.cons_cons _ (List.take_sublist _ _))
                exact hnP.sublist hsub
              have hnB : (u :: B.map Prod.snd).Nodup := by
                have hsub : (u :: B.map Prod.snd).Sublist (u :: ((eq, vq) :: Qrest).map Prod.snd) := by
                  simp only [B, List.map_cons, List.map_take]
                  exact .cons_cons _ (.cons_cons _ (List.take_sublist _ _))
                exact hnQ.sublist hsub
              have hdisjAB : ∀ e, e ∈ A.map Prod.fst → e ∉ B.map Prod.fst := by
                intro e heA heB
                obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp heA
                obtain ⟨b, hb_lt, hb_eq⟩ := List.mem_iff_getElem.mp heB
                simp only [List.length_map] at ha_lt hb_lt
                simp only [List.getElem_map] at ha_eq hb_eq
                have hja := isWalk_step_joins hA ha_lt
                have hjb := isWalk_step_joins hB hb_lt
                rw [ha_eq] at hja
                rw [hb_eq] at hjb
                have hAlen : A.length = i + 1 := by simp [A, List.length_take, hi_le]
                have hBlen : B.length = j + 1 := by simp [B, List.length_take, hj_le]
                by_cases ha0 : a = 0
                · by_cases hb0 : b = 0
                  · subst ha0 hb0
                    simp only [A, B, List.getElem_cons_zero] at ha_eq hb_eq
                    exact heq (ha_eq.trans hb_eq.symm)
                  · have hu_not_Q : u ∉ vq :: Qrest.map Prod.snd := (List.nodup_cons.mp hnQ).1
                    have hb1_in : walkVert u B b ∈ vq :: Qrest.map Prod.snd := by
                      have : b = (b - 1) + 1 := by omega
                      rw [this, walkVert_succ_eq_snd u B (by omega)]
                      have hmem : B[b - 1]'(by omega) ∈ B := List.getElem_mem _
                      have hsub : B.Sublist ((eq, vq) :: Qrest) :=
                        .cons_cons _ (List.take_sublist _ _)
                      exact List.mem_map.mpr ⟨_, hsub.mem hmem, rfl⟩
                    have hb2_in : walkVert u B (b + 1) ∈ vq :: Qrest.map Prod.snd := by
                      rw [walkVert_succ_eq_snd u B hb_lt]
                      have hmem : B[b]'hb_lt ∈ B := List.getElem_mem _
                      have hsub : B.Sublist ((eq, vq) :: Qrest) :=
                        .cons_cons _ (List.take_sublist _ _)
                      exact List.mem_map.mpr ⟨_, hsub.mem hmem, rfl⟩
                    subst ha0
                    rw [walkVert_zero] at hja
                    rcases joins_eq_or_eq hja hjb with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hu_not_Q (h1 ▸ hb1_in)
                    · exact hu_not_Q (h1 ▸ hb2_in)
                · have ha_vert : walkVert u A a = walkVert vp Prest (a - 1) := by
                    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
                    simp only [A, walkVert_succ, Nat.add_sub_cancel]
                    rw [walkVert_eq_getElem vp (Prest.take i) (by rw [List.length_take]; omega),
                        walkVert_eq_getElem vp Prest (by omega)]
                    cases m with
                    | zero => rfl
                    | succ m' =>
                      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_take]
                  have hnotQ : walkVert u A a ∉ vq :: Qrest.map Prod.snd := by
                    intro hmem
                    rw [ha_vert] at hmem
                    have hmemT : a - 1 ∈ T :=
                      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
                    have hle : i ≤ a - 1 := Finset.min'_le T _ hmemT
                    omega
                  have hnotu : walkVert u A a ≠ u := by
                    intro hEq
                    rw [walkVert_eq_getElem u A (Nat.le_of_lt ha_lt)] at hEq
                    have hEq' : (u :: A.map Prod.snd)[a]'(by simp; omega) =
                        (u :: A.map Prod.snd)[0]'(by simp) := hEq
                    have hinj := List.nodup_iff_injective_getElem.mp hnA
                    have := @hinj ⟨a, by simp; omega⟩ ⟨0, by simp⟩ hEq'
                    simp only [Fin.mk.injEq] at this
                    omega
                  have hb_in : ∀ k, k ≤ B.length →
                      walkVert u B k = u ∨ walkVert u B k ∈ vq :: Qrest.map Prod.snd := by
                    intro k hk
                    cases k with
                    | zero => exact Or.inl rfl
                    | succ k' =>
                      right
                      rw [walkVert_succ_eq_snd u B (by omega)]
                      have hsub : B.Sublist ((eq, vq) :: Qrest) :=
                        .cons_cons _ (List.take_sublist _ _)
                      exact List.mem_map.mpr ⟨_, hsub.mem (List.getElem_mem _), rfl⟩
                  rcases joins_eq_or_eq hja hjb with ⟨h1, _⟩ | ⟨h1, _⟩
                  · rcases hb_in b (Nat.le_of_lt hb_lt) with hu | hq
                    · exact hnotu (h1.trans hu)
                    · exact hnotQ (h1 ▸ hq)
                  · rcases hb_in (b + 1) (Nat.succ_le_of_lt hb_lt) with hu | hq
                    · exact hnotu (h1.trans hu)
                    · exact hnotQ (h1 ▸ hq)
              exact no_two_edge_disjoint_simple_walks hH hF hA hB hnA hnB hdisjAB (by simp [A]; omega)

end

end Star

end Arboricity
