module

public import Arboricity.Star.Walks
import Mathlib.Data.List.TakeDrop

/-!
# Rooted old trees, original directions, costs, and forest edge bounds

This file builds on `Arboricity.Star.Walks` to prove the properties of rooted old trees
(Section 3.1) and the forest edge-count bound (Section 2, used in Lemma 3.5(3)):

* `ReachableIn` is an equivalence relation, and `rootOf` is constant on connected components;
* `length_eq_depthIn_of_simple`: in a forest, any simple walk from `rootOf H F v` to `v` has
  length `depthIn H F v`;
* `depthIn_le_m`, `colorCost_pos`, `colorCost_le`: `depth ≤ m` and `1 ≤ c_j(v) ≤ m + 1`;
* `depthIn_adj_cases`, `origTail_iff_depth`, `colorCost_parent_eq_child_add_one`: along an old
  edge directed from child `x` to parent `y`, `depth(x) = depth(y) + 1` and
  `c_j(y) = c_j(x) + 1`;
* `origTail_unique`: at most one old edge of old color `j` originally has tail `v`;
* `forest_edges_inside_le`: a forest has at most `|S| - 1` edges inside any nonempty `S`.
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Properties of `ReachableIn`, `rootOf`, `depthIn`, `origTail` and `colorCost` -/

public section

lemma reachableIn_refl (H : Multigraph) (F : Set ℕ) (u : ℕ) : ReachableIn H F u u :=
  ⟨[], .nil u⟩

lemma reachableIn_symm {H : Multigraph} {F : Set ℕ} {u v : ℕ} (h : ReachableIn H F u v) :
    ReachableIn H F v u := by
  obtain ⟨steps, hw⟩ := h
  exact ⟨reverseWalk u steps, isWalk_reverse hw⟩

lemma reachableIn_trans {H : Multigraph} {F : Set ℕ} {u v w : ℕ}
    (h1 : ReachableIn H F u v) (h2 : ReachableIn H F v w) : ReachableIn H F u w := by
  obtain ⟨s1, hw1⟩ := h1
  obtain ⟨s2, hw2⟩ := h2
  exact ⟨s1 ++ s2, isWalk_append hw1 hw2⟩

lemma reachableIn_of_joins {H : Multigraph} {F : Set ℕ} {e u v : ℕ}
    (he : e ∈ F) (hj : H.Joins e u v) : ReachableIn H F u v :=
  ⟨[(e, v)], .cons he hj (.nil v)⟩

lemma rootOf_reachable (H : Multigraph) (F : Set ℕ) (v : ℕ) :
    ReachableIn H F (rootOf H F v) v :=
  Nat.sInf_mem (s := {u | ReachableIn H F u v}) ⟨v, reachableIn_refl H F v⟩

lemma rootOf_le {H : Multigraph} {F : Set ℕ} {u v : ℕ} (h : ReachableIn H F u v) :
    rootOf H F v ≤ u :=
  Nat.sInf_le h

lemma rootOf_eq_of_reachable {H : Multigraph} {F : Set ℕ} {u v : ℕ}
    (h : ReachableIn H F u v) : rootOf H F u = rootOf H F v := by
  apply le_antisymm
  · exact rootOf_le (reachableIn_trans (rootOf_reachable H F v) (reachableIn_symm h))
  · exact rootOf_le (reachableIn_trans (rootOf_reachable H F u) h)

lemma rootOf_eq_of_joins {H : Multigraph} {F : Set ℕ} {e u v : ℕ}
    (he : e ∈ F) (hj : H.Joins e u v) : rootOf H F u = rootOf H F v :=
  rootOf_eq_of_reachable (reachableIn_of_joins he hj)

lemma exists_walk_depthIn (H : Multigraph) (F : Set ℕ) (v : ℕ) :
    ∃ steps, H.IsWalk F (rootOf H F v) steps v ∧ steps.length = depthIn H F v := by
  have hne : ({d | ∃ steps, H.IsWalk F (rootOf H F v) steps v ∧ steps.length = d}).Nonempty := by
    obtain ⟨steps, hw⟩ := rootOf_reachable H F v
    exact ⟨steps.length, steps, hw, rfl⟩
  exact Nat.sInf_mem hne

lemma depthIn_le_length {H : Multigraph} {F : Set ℕ} {v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F (rootOf H F v) steps v) : depthIn H F v ≤ steps.length :=
  Nat.sInf_le ⟨steps, hw, rfl⟩

lemma exists_simple_walk_depthIn (H : Multigraph) (F : Set ℕ) (v : ℕ) :
    ∃ steps, H.IsWalk F (rootOf H F v) steps v ∧ steps.length = depthIn H F v ∧
      (rootOf H F v :: steps.map Prod.snd).Nodup := by
  obtain ⟨steps, hw, hlen⟩ := exists_walk_depthIn H F v
  refine ⟨steps, hw, hlen, shortest_walk_verts_nodup hw ?_⟩
  intro steps' hw'
  rw [hlen]
  exact depthIn_le_length hw'

/-- In a forest, every simple walk from `rootOf H F v` to `v` has length `depthIn H F v`. -/
lemma length_eq_depthIn_of_simple {H : Multigraph} (hH : H.IsValid) {F : Set ℕ}
    (hF : H.IsForest F) {v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : H.IsWalk F (rootOf H F v) steps v) (hn : (rootOf H F v :: steps.map Prod.snd).Nodup) :
    steps.length = depthIn H F v := by
  obtain ⟨s0, hw0, hlen0, hn0⟩ := exists_simple_walk_depthIn H F v
  rw [simple_walk_unique hH hF hw hw0 hn hn0, hlen0]

/-- Depth in any tree of `H` is at most `H.m`. -/
lemma depthIn_le_m (H : Multigraph) (F : Set ℕ) (v : ℕ) :
    depthIn H F v ≤ H.m := by
  obtain ⟨steps, hw, hlen, hn⟩ := exists_simple_walk_depthIn H F v
  have hed : (steps.map Prod.fst).Nodup := edges_nodup_of_verts_nodup hw hn
  have hsub : (steps.map Prod.fst).toFinset ⊆ Finset.range H.m := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact Finset.mem_range.mpr (isWalk_edge_mem hw hp).2
  calc depthIn H F v
      = steps.length := hlen.symm
    _ = (steps.map Prod.fst).length := (List.length_map _).symm
    _ = (steps.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hed).symm
    _ ≤ (Finset.range H.m).card := Finset.card_le_card hsub
    _ = H.m := Finset.card_range H.m

lemma colorCost_pos (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j v : ℕ) :
    1 ≤ colorCost H r c j v := by
  unfold colorCost
  have := depthIn_le_m H (oldColorEdges H r c j) v
  omega

lemma colorCost_le (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j v : ℕ) :
    colorCost H r c j v ≤ H.m + 1 := by
  unfold colorCost
  omega

/-- Along any edge `e ∈ F` joining `x` and `y` in a forest `F`, one endpoint has depth exactly
`1` greater than the other. -/
lemma depthIn_adj_cases {H : Multigraph} (hH : H.IsValid) {F : Set ℕ} (hF : H.IsForest F)
    {e x y : ℕ} (he : e ∈ F) (hj : H.Joins e x y) :
    depthIn H F x = depthIn H F y + 1 ∨ depthIn H F y = depthIn H F x + 1 := by
  have hr : rootOf H F x = rootOf H F y := rootOf_eq_of_joins he hj
  obtain ⟨Px, hPx, hlenx, hnx⟩ := exists_simple_walk_depthIn H F x
  obtain ⟨Py, hPy, hleny, hny⟩ := exists_simple_walk_depthIn H F y
  rw [← hr] at hPy hny
  by_cases hmem : y ∈ rootOf H F x :: Px.map Prod.snd
  · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    have hi_le : i ≤ Px.length := by simp at hi_lt; omega
    have hveq : walkVert (rootOf H F x) Px i = y := by
      rw [walkVert_eq_getElem _ _ hi_le]; exact hi_eq
    have hPpre := isWalk_take hPx hi_le
    rw [hveq] at hPpre
    have hPpre_nd : (rootOf H F x :: (Px.take i).map Prod.snd).Nodup := by
      have hsub : (rootOf H F x :: (Px.take i).map Prod.snd).Sublist
          (rootOf H F x :: Px.map Prod.snd) :=
        .cons_cons _ (by rw [List.map_take]; exact List.take_sublist _ _)
      exact hnx.sublist hsub
    have hEqPre : Px.take i = Py := simple_walk_unique hH hF hPpre hPy hPpre_nd hny
    have hx_not_Py : x ∉ rootOf H F x :: Py.map Prod.snd := by
      intro hx
      rw [← hEqPre] at hx
      obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_cons, List.length_map, List.length_take] at ht_lt
      have ht_le : t ≤ i := by omega
      have htx : walkVert (rootOf H F x) Px t = x := by
        rw [walkVert_eq_getElem _ _ (le_trans ht_le hi_le)]
        cases t with
        | zero => exact ht_eq
        | succ t' =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_take] at ht_eq ⊢
          exact ht_eq
      have hlast : walkVert (rootOf H F x) Px Px.length = x := walkVert_length hPx
      rw [walkVert_eq_getElem _ _ (le_trans ht_le hi_le)] at htx
      rw [walkVert_eq_getElem _ _ le_rfl] at hlast
      have hti : t = Px.length := by
        have hinj := List.nodup_iff_injective_getElem.mp hnx
        have := @hinj ⟨t, by simp; omega⟩ ⟨Px.length, by simp⟩ (htx.trans hlast.symm)
        simp only [Fin.mk.injEq] at this
        exact this
      have : i = Px.length := by omega
      rw [this, walkVert_length hPx] at hveq
      exact joins_ne hH hj hveq
    have hwalk : H.IsWalk F (rootOf H F x) (Py ++ [(e, x)]) x :=
      isWalk_append hPy (.cons he (joins_symm hj) (.nil x))
    have hnd : (rootOf H F x :: (Py ++ [(e, x)]).map Prod.snd).Nodup := by
      rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
      exact ⟨hny, List.nodup_singleton x, fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        intro hab
        exact hx_not_Py (hab ▸ ha)⟩
    have hEq := simple_walk_unique hH hF hPx hwalk hnx hnd
    left
    rw [← hlenx, hEq, List.length_append, List.length_singleton, hleny]
  · have hwalk : H.IsWalk F (rootOf H F x) (Px ++ [(e, y)]) y :=
      isWalk_append hPx (.cons he hj (.nil y))
    have hnd : (rootOf H F x :: (Px ++ [(e, y)]).map Prod.snd).Nodup := by
      rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
      exact ⟨hnx, List.nodup_singleton y, fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        intro hab
        exact hmem (hab ▸ ha)⟩
    have hEq := simple_walk_unique hH hF hPy hwalk hny hnd
    right
    rw [← hleny, hEq, List.length_append, List.length_singleton, hlenx]

lemma origTail_eq_fst_or_snd (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (e : ℕ) :
    origTail H r c e = edgeFst H e ∨ origTail H r c e = edgeSnd H e := by
  unfold origTail
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma origTail_isMeeting {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {e : ℕ} (he : e < H.m) :
    H.IsMeeting {origTail H r c e} e := by
  rw [isMeeting_singleton_iff]
  exact ⟨he, (origTail_eq_fst_or_snd H r c e).imp Eq.symm Eq.symm⟩

lemma origTail_iff_depth {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {e x y : ℕ}
    (he : IsOldEdge H r e) (hj : H.Joins e x y) :
    origTail H r c e = x ↔
      depthIn H (oldColorEdges H r c (c e)) x =
        depthIn H (oldColorEdges H r c (c e)) y + 1 := by
  have hF := oldColorEdges_isForest hc (color_pos_of_isOldEdge hc he) (color_le_of_isOldEdge hc he)
  have hmem : e ∈ oldColorEdges H r c (c e) := ⟨he, rfl⟩
  have hcases := depthIn_adj_cases hH hF hmem hj
  have hne := joins_ne hH hj
  rcases joins_iff_endpoints.mp hj with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · unfold origTail
    split_ifs with hlt
    · constructor
      · intro h; exact absurd h hne.symm
      · omega
    · constructor
      · intro _; omega
      · intro _; rfl
  · unfold origTail
    split_ifs with hlt
    · constructor
      · intro _; omega
      · intro _; rfl
    · constructor
      · intro h; exact absurd h hne.symm
      · omega

/-- Along an old edge `e` joining `x` and `y` with original tail `x` (child `x`, parent `y`),
`c_j(y) = c_j(x) + 1` (Section 3.1). -/
lemma colorCost_parent_eq_child_add_one {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {e x y : ℕ}
    (he : IsOldEdge H r e) (hj : H.Joins e x y) (ht : origTail H r c e = x) :
    colorCost H r c (c e) y = colorCost H r c (c e) x + 1 := by
  have hdep := (origTail_iff_depth hH hc he hj).mp ht
  have hle := depthIn_le_m H (oldColorEdges H r c (c e)) x
  unfold colorCost
  omega

/-- At most one old edge of old color `j` originally has tail `v` (Section 3.1 & Lemma 3.3). -/
lemma origTail_unique {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {e₁ e₂ v : ℕ}
    (he₁ : IsOldEdge H r e₁) (he₂ : IsOldEdge H r e₂)
    (hcol : c e₁ = c e₂) (ht₁ : origTail H r c e₁ = v) (ht₂ : origTail H r c e₂ = v) :
    e₁ = e₂ := by
  have hF := oldColorEdges_isForest hc (color_pos_of_isOldEdge hc he₁) (color_le_of_isOldEdge hc he₁)
  obtain ⟨p₁, hj₁⟩ := exists_joins_of_isMeeting (ht₁ ▸ origTail_isMeeting he₁.1)
  obtain ⟨p₂, hj₂⟩ := exists_joins_of_isMeeting (ht₂ ▸ origTail_isMeeting he₂.1)
  have hdep₁ := (origTail_iff_depth hH hc he₁ hj₁).mp ht₁
  have hdep₂ := (origTail_iff_depth hH hc he₂ hj₂).mp ht₂
  rw [← hcol] at hdep₂
  let F := oldColorEdges H r c (c e₁)
  change depthIn H F v = depthIn H F p₁ + 1 at hdep₁
  change depthIn H F v = depthIn H F p₂ + 1 at hdep₂
  have hr₁ : rootOf H F p₁ = rootOf H F v := rootOf_eq_of_joins ⟨he₁, rfl⟩ (joins_symm hj₁)
  have hr₂ : rootOf H F p₂ = rootOf H F v := rootOf_eq_of_joins ⟨he₂, hcol.symm⟩ (joins_symm hj₂)
  obtain ⟨P₁, hP₁, hlen₁, hn₁⟩ := exists_simple_walk_depthIn H F p₁
  obtain ⟨P₂, hP₂, hlen₂, hn₂⟩ := exists_simple_walk_depthIn H F p₂
  rw [hr₁] at hP₁ hn₁
  rw [hr₂] at hP₂ hn₂
  have hv_not_P₁ : v ∉ rootOf H F v :: P₁.map Prod.snd := by
    intro hmem
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    have hi_le : i ≤ P₁.length := by simp at hi_lt; omega
    have hveq : walkVert (rootOf H F v) P₁ i = v := by
      rw [walkVert_eq_getElem _ _ hi_le]; exact hi_eq
    have hle := depthIn_le_length (hveq ▸ isWalk_take hP₁ hi_le)
    rw [List.length_take] at hle
    omega
  have hv_not_P₂ : v ∉ rootOf H F v :: P₂.map Prod.snd := by
    intro hmem
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    have hi_le : i ≤ P₂.length := by simp at hi_lt; omega
    have hveq : walkVert (rootOf H F v) P₂ i = v := by
      rw [walkVert_eq_getElem _ _ hi_le]; exact hi_eq
    have hle := depthIn_le_length (hveq ▸ isWalk_take hP₂ hi_le)
    rw [List.length_take] at hle
    omega
  have hw₁ : H.IsWalk F (rootOf H F v) (P₁ ++ [(e₁, v)]) v :=
    isWalk_append hP₁ (.cons ⟨he₁, rfl⟩ (joins_symm hj₁) (.nil v))
  have hw₂ : H.IsWalk F (rootOf H F v) (P₂ ++ [(e₂, v)]) v :=
    isWalk_append hP₂ (.cons ⟨he₂, hcol.symm⟩ (joins_symm hj₂) (.nil v))
  have hnd₁ : (rootOf H F v :: (P₁ ++ [(e₁, v)]).map Prod.snd).Nodup := by
    rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
    exact ⟨hn₁, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro hab; exact hv_not_P₁ (hab ▸ ha)⟩
  have hnd₂ : (rootOf H F v :: (P₂ ++ [(e₂, v)]).map Prod.snd).Nodup := by
    rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
    exact ⟨hn₂, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro hab; exact hv_not_P₂ (hab ▸ ha)⟩
  have hEq := simple_walk_unique hH hF hw₁ hw₂ hnd₁ hnd₂
  have hlast := congrArg (fun l => l.getLast?) hEq
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    Option.some.injEq, Prod.mk.injEq] at hlast
  exact hlast.1

end

/-! ### Forest edge-count bound (used in Lemma 3.5(3)) -/

/-- The minimum vertex in `S` reachable from `u` using edges in `A`. -/
private noncomputable def compRep (H : Multigraph) (S A : Finset ℕ) (u : ℕ) : ℕ :=
  sInf {v | v ∈ S ∧ ReachableIn H (A : Set ℕ) u v}

private lemma compRep_spec (H : Multigraph) {S A : Finset ℕ} {u : ℕ} (hu : u ∈ S) :
    compRep H S A u ∈ S ∧ ReachableIn H (A : Set ℕ) u (compRep H S A u) :=
  Nat.sInf_mem (s := {v | v ∈ S ∧ ReachableIn H (A : Set ℕ) u v})
    ⟨u, hu, reachableIn_refl _ _ _⟩

private lemma compRep_le {H : Multigraph} {S A : Finset ℕ} {u v : ℕ}
    (hv : v ∈ S) (hr : ReachableIn H (A : Set ℕ) u v) :
    compRep H S A u ≤ v :=
  Nat.sInf_le ⟨hv, hr⟩

private lemma compRep_eq_of_reachable {H : Multigraph} {S A : Finset ℕ} {u v : ℕ}
    (hu : u ∈ S) (hv : v ∈ S) (hr : ReachableIn H (A : Set ℕ) u v) :
    compRep H S A u = compRep H S A v := by
  have h1 := compRep_spec H (A := A) hu
  have h2 := compRep_spec H (A := A) hv
  apply le_antisymm
  · exact compRep_le h2.1 (reachableIn_trans hr h2.2)
  · exact compRep_le h1.1 (reachableIn_trans (reachableIn_symm hr) h1.2)

private lemma compRep_empty {H : Multigraph} {S : Finset ℕ} {u : ℕ} (hu : u ∈ S) :
    compRep H S ∅ u = u := by
  have hspec := compRep_spec H (A := ∅) hu
  obtain ⟨steps, hw⟩ := hspec.2
  generalize hv : compRep H S ∅ u = v at hw
  cases hw with
  | nil => rfl
  | cons he _ _ => simp at he

private lemma isWalk_of_forall_mem {H : Multigraph} {F₁ F₂ : Set ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : H.IsWalk F₁ u steps v)
    (hmem : ∀ p ∈ steps, p.1 ∈ F₂) : H.IsWalk F₂ u steps v := by
  induction hw with
  | nil a => exact .nil a
  | cons _ hj _ ih =>
    exact .cons (hmem _ (List.mem_cons_self ..)) hj
      (ih fun q hq => hmem q (List.mem_cons_of_mem _ hq))

private lemma reachableIn_insert_iff {H : Multigraph} {A : Finset ℕ} {e x y u v : ℕ}
    (hj : H.Joins e x y) :
    ReachableIn H ((insert e A : Finset ℕ) : Set ℕ) u v ↔
      ReachableIn H (A : Set ℕ) u v ∨
      (ReachableIn H (A : Set ℕ) u x ∧ ReachableIn H (A : Set ℕ) y v) ∨
      (ReachableIn H (A : Set ℕ) u y ∧ ReachableIn H (A : Set ℕ) x v) := by
  constructor
  · intro hr
    obtain ⟨steps, hw, hn, _⟩ := exists_simple_walk hr
    have hed := edges_nodup_of_verts_nodup hw hn
    by_cases he : e ∈ steps.map Prod.fst
    · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp he
      simp only [List.length_map] at hi_lt
      simp only [List.getElem_map] at hi_eq
      have h1 := isWalk_take hw (Nat.le_of_lt hi_lt)
      have h2 := isWalk_drop hw (Nat.succ_le_of_lt hi_lt)
      have hstep := isWalk_step_joins hw hi_lt
      rw [hi_eq] at hstep
      have htakeA : H.IsWalk (A : Set ℕ) u (steps.take i) (walkVert u steps i) := by
        refine isWalk_of_forall_mem h1 fun p hp => ?_
        obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_take] at ht_lt
        rw [List.getElem_take] at ht_eq
        have hmem : p.1 ∈ ((insert e A : Finset ℕ) : Set ℕ) :=
          (isWalk_edge_mem hw ((List.take_sublist i steps).mem hp)).1
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
        rcases hmem with hpe | hA
        · exfalso
          have hinj := List.nodup_iff_injective_getElem.mp hed
          have hti : (⟨t, by simp; omega⟩ : Fin (steps.map Prod.fst).length) =
              ⟨i, by simp; omega⟩ := by
            apply hinj
            simp only [List.getElem_map]
            rw [ht_eq, hpe, ← hi_eq]
          simp only [Fin.mk.injEq] at hti
          omega
        · exact hA
      have hdropA : H.IsWalk (A : Set ℕ) (walkVert u steps (i + 1)) (steps.drop (i + 1)) v := by
        refine isWalk_of_forall_mem h2 fun p hp => ?_
        obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_drop] at ht_lt
        rw [List.getElem_drop] at ht_eq
        have hmem : p.1 ∈ ((insert e A : Finset ℕ) : Set ℕ) :=
          (isWalk_edge_mem hw ((List.drop_sublist (i + 1) steps).mem hp)).1
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
        rcases hmem with hpe | hA
        · exfalso
          have hinj := List.nodup_iff_injective_getElem.mp hed
          have hti : (⟨i + 1 + t, by simp; omega⟩ : Fin (steps.map Prod.fst).length) =
              ⟨i, by simp; omega⟩ := by
            apply hinj
            simp only [List.getElem_map]
            rw [ht_eq, hpe, ← hi_eq]
          simp only [Fin.mk.injEq] at hti
          omega
        · exact hA
      rcases joins_eq_or_eq hstep hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha] at htakeA; rw [hb] at hdropA
        exact Or.inr (Or.inl ⟨⟨_, htakeA⟩, ⟨_, hdropA⟩⟩)
      · rw [ha] at htakeA; rw [hb] at hdropA
        exact Or.inr (Or.inr ⟨⟨_, htakeA⟩, ⟨_, hdropA⟩⟩)
    · left
      refine ⟨steps, isWalk_of_forall_mem hw fun p hp => ?_⟩
      have hmem := (isWalk_edge_mem hw hp).1
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
      rcases hmem with hpe | hA
      · exact absurd (List.mem_map.mpr ⟨p, hp, hpe⟩) he
      · exact hA
  · have hsub : (A : Set ℕ) ⊆ ((insert e A : Finset ℕ) : Set ℕ) := by
      simp [Set.subset_insert]
    have he_mem : e ∈ ((insert e A : Finset ℕ) : Set ℕ) := by simp
    rintro (⟨s, hw⟩ | ⟨⟨s1, hw1⟩, ⟨s2, hw2⟩⟩ | ⟨⟨s1, hw1⟩, ⟨s2, hw2⟩⟩)
    · exact ⟨s, isWalk_mono hsub hw⟩
    · exact ⟨_, isWalk_append (isWalk_mono hsub hw1) (.cons he_mem hj (isWalk_mono hsub hw2))⟩
    · exact ⟨_, isWalk_append (isWalk_mono hsub hw1)
        (.cons he_mem (joins_symm hj) (isWalk_mono hsub hw2))⟩

private lemma comp_card_insert {H : Multigraph} (hH : H.IsValid) {F : Set ℕ} (hF : H.IsForest F)
    {S A : Finset ℕ} {e : ℕ} (heA : e ∉ A) (hAF : ∀ a ∈ A, a ∈ F)
    (heF : e ∈ F) (heIn : H.IsInside S e) :
    (S.image (compRep H S (insert e A))).card + 1 = (S.image (compRep H S A)).card := by
  rcases isInside_iff.mp heIn with ⟨helt, hxS, hyS⟩
  set x := edgeFst H e
  set y := edgeSnd H e
  have hj : H.Joins e x y := joins_iff_endpoints.mpr ⟨helt, Or.inl ⟨rfl, rfl⟩⟩
  have hnotreach : ¬ ReachableIn H (A : Set ℕ) x y := by
    intro hr
    obtain ⟨steps, hw, hn, _⟩ := exists_simple_walk hr
    have hed := edges_nodup_of_verts_nodup hw hn
    have hsubF : (A : Set ℕ) ⊆ F := fun a ha => hAF a ha
    have hwF : H.IsWalk F x (steps ++ [(e, x)]) x :=
      isWalk_append (isWalk_mono hsubF hw) (.cons heF (joins_symm hj) (.nil x))
    have hnotmem : e ∉ steps.map Prod.fst := by
      intro hm
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      have hpA := (isWalk_edge_mem hw hp).1
      exact heA (hpe ▸ hpA)
    have hnd : ((steps ++ [(e, x)]).map Prod.fst).Nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append]
      exact ⟨hed, List.nodup_singleton e, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; intro hab; exact hnotmem (hab ▸ ha)⟩
    exact not_closed_walk_of_isForest hH hF hwF (by simp) hnd
  set rx := compRep H S A x
  set ry := compRep H S A y
  have hrx_ne_ry : rx ≠ ry := by
    intro heq
    have h1 : ReachableIn H (A : Set ℕ) x rx := (compRep_spec H (A := A) hxS).2
    have h2 : ReachableIn H (A : Set ℕ) y ry := (compRep_spec H (A := A) hyS).2
    rw [← heq] at h2
    exact hnotreach (reachableIn_trans h1 (reachableIn_symm h2))
  have hmax_mem : max rx ry ∈ S.image (compRep H S A) := by
    rcases le_total rx ry with hle | hle
    · rw [max_eq_right hle]; exact Finset.mem_image.mpr ⟨y, hyS, rfl⟩
    · rw [max_eq_left hle]; exact Finset.mem_image.mpr ⟨x, hxS, rfl⟩
  have hmin_lt_max : min rx ry < max rx ry := by
    rcases lt_or_gt_of_ne hrx_ne_ry with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
  have hcomp_eq : ∀ u ∈ S,
      compRep H S (insert e A) u =
        if compRep H S A u = rx ∨ compRep H S A u = ry then min rx ry else compRep H S A u := by
    intro u huS
    have hru := compRep_spec H (A := A) huS
    have hrx := compRep_spec H (A := A) hxS
    have hry := compRep_spec H (A := A) hyS
    have hsub : (A : Set ℕ) ⊆ ((insert e A : Finset ℕ) : Set ℕ) := by simp [Set.subset_insert]
    have hrx_in : ReachableIn H ((insert e A : Finset ℕ) : Set ℕ) x y :=
      (reachableIn_insert_iff hj).mpr
        (Or.inr (Or.inl ⟨reachableIn_refl _ _ _, reachableIn_refl _ _ _⟩))
    split_ifs with hxy
    · have hux_or_uy : ReachableIn H (A : Set ℕ) u x ∨ ReachableIn H (A : Set ℕ) u y := by
        rcases hxy with h | h
        · left; exact reachableIn_trans hru.2 (h ▸ reachableIn_symm hrx.2)
        · right; exact reachableIn_trans hru.2 (h ▸ reachableIn_symm hry.2)
      have hreach_rx : ReachableIn H ((insert e A : Finset ℕ) : Set ℕ) u rx := by
        rcases hux_or_uy with hux | huy
        · exact reachableIn_trans (by obtain ⟨s, hs⟩ := hux; exact ⟨s, isWalk_mono hsub hs⟩)
            (by obtain ⟨s, hs⟩ := hrx.2; exact ⟨s, isWalk_mono hsub hs⟩)
        · exact reachableIn_trans (by obtain ⟨s, hs⟩ := huy; exact ⟨s, isWalk_mono hsub hs⟩)
            (reachableIn_trans (reachableIn_symm hrx_in)
              (by obtain ⟨s, hs⟩ := hrx.2; exact ⟨s, isWalk_mono hsub hs⟩))
      have hreach_ry : ReachableIn H ((insert e A : Finset ℕ) : Set ℕ) u ry := by
        rcases hux_or_uy with hux | huy
        · exact reachableIn_trans (by obtain ⟨s, hs⟩ := hux; exact ⟨s, isWalk_mono hsub hs⟩)
            (reachableIn_trans hrx_in (by obtain ⟨s, hs⟩ := hry.2; exact ⟨s, isWalk_mono hsub hs⟩))
        · exact reachableIn_trans (by obtain ⟨s, hs⟩ := huy; exact ⟨s, isWalk_mono hsub hs⟩)
            (by obtain ⟨s, hs⟩ := hry.2; exact ⟨s, isWalk_mono hsub hs⟩)
      apply le_antisymm
      · rcases le_total rx ry with hle | hle
        · rw [min_eq_left hle]; exact compRep_le hrx.1 hreach_rx
        · rw [min_eq_right hle]; exact compRep_le hry.1 hreach_ry
      · have hspec := compRep_spec H (A := insert e A) huS
        have hv_reach := (reachableIn_insert_iff hj).mp hspec.2
        have hv_xy : ReachableIn H (A : Set ℕ) x (compRep H S (insert e A) u) ∨
            ReachableIn H (A : Set ℕ) y (compRep H S (insert e A) u) := by
          rcases hv_reach with hA | ⟨_, hyv⟩ | ⟨_, hxv⟩
          · rcases hux_or_uy with hux | huy
            · exact Or.inl (reachableIn_trans (reachableIn_symm hux) hA)
            · exact Or.inr (reachableIn_trans (reachableIn_symm huy) hA)
          · exact Or.inr hyv
          · exact Or.inl hxv
        rcases hv_xy with hxv | hyv
        · exact le_trans (min_le_left rx ry) (compRep_le hspec.1 hxv)
        · exact le_trans (min_le_right rx ry) (compRep_le hspec.1 hyv)
    · push Not at hxy
      have hnot_ux : ¬ ReachableIn H (A : Set ℕ) u x := fun hr =>
        hxy.1 (compRep_eq_of_reachable huS hxS hr)
      have hnot_uy : ¬ ReachableIn H (A : Set ℕ) u y := fun hr =>
        hxy.2 (compRep_eq_of_reachable huS hyS hr)
      apply le_antisymm
      · exact compRep_le hru.1 (by obtain ⟨s, hs⟩ := hru.2; exact ⟨s, isWalk_mono hsub hs⟩)
      · have hspec := compRep_spec H (A := insert e A) huS
        rcases (reachableIn_insert_iff hj).mp hspec.2 with hA | ⟨hux, _⟩ | ⟨huy, _⟩
        · exact compRep_le hspec.1 hA
        · exact absurd hux hnot_ux
        · exact absurd huy hnot_uy
  have himg_eq :
      S.image (compRep H S (insert e A)) = (S.image (compRep H S A)).erase (max rx ry) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨u, huS, rfl⟩
      rw [hcomp_eq u huS]
      split_ifs with hxy
      · refine ⟨ne_of_lt hmin_lt_max, ?_⟩
        rcases le_total rx ry with hle | hle
        · rw [min_eq_left hle]; exact ⟨x, hxS, rfl⟩
        · rw [min_eq_right hle]; exact ⟨y, hyS, rfl⟩
      · push Not at hxy
        refine ⟨?_, u, huS, rfl⟩
        rcases le_total rx ry with hle | hle
        · rw [max_eq_right hle]; exact hxy.2
        · rw [max_eq_left hle]; exact hxy.1
    · rintro ⟨hzne, u, huS, rfl⟩
      refine ⟨u, huS, ?_⟩
      rw [hcomp_eq u huS]
      split_ifs with hxy
      · rcases hxy with h | h
        · rw [h]
          rcases lt_or_gt_of_ne hrx_ne_ry with hlt | hlt
          · exact min_eq_left (le_of_lt hlt)
          · exfalso; rw [h, max_eq_left (le_of_lt hlt)] at hzne; exact hzne rfl
        · rw [h]
          rcases lt_or_gt_of_ne hrx_ne_ry with hlt | hlt
          · exfalso; rw [h, max_eq_right (le_of_lt hlt)] at hzne; exact hzne rfl
          · exact min_eq_right (le_of_lt hlt)
      · rfl
  rw [himg_eq, Finset.card_erase_of_mem hmax_mem]
  have hpos : 1 ≤ (S.image (compRep H S A)).card :=
    Finset.card_pos.mpr ⟨max rx ry, hmax_mem⟩
  omega

public section

/-- Every forest `F` of a valid multigraph `H` has at most `|S| - 1` edges with both endpoints in
any nonempty vertex set `S` (Section 2, used in Lemma 3.5(3)). -/
lemma forest_edges_inside_le {H : Multigraph} (hH : H.IsValid) {F : Set ℕ} (hF : H.IsForest F)
    {S : Finset ℕ} (hS : S.Nonempty) {A : Finset ℕ}
    (hAF : ∀ e ∈ A, e ∈ F) (hAin : ∀ e ∈ A, H.IsInside S e) :
    A.card ≤ S.card - 1 := by
  have hsum : (S.image (compRep H S A)).card + A.card = S.card := by
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, add_zero]
      have hid : S.image (compRep H S ∅) = S := by
        ext u
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩; rwa [compRep_empty hv]
        · intro hu; exact ⟨u, hu, compRep_empty hu⟩
      rw [hid]
    | @insert e A' heA' ih =>
      have hAF' : ∀ a ∈ A', a ∈ F := fun a ha => hAF a (Finset.mem_insert_of_mem ha)
      have hAin' : ∀ a ∈ A', H.IsInside S a := fun a ha => hAin a (Finset.mem_insert_of_mem ha)
      have hstep := comp_card_insert hH hF heA' hAF'
        (hAF e (Finset.mem_insert_self e A')) (hAin e (Finset.mem_insert_self e A'))
      have hih := ih hAF' hAin'
      rw [Finset.card_insert_of_notMem heA']
      omega
  have hpos : 1 ≤ (S.image (compRep H S A)).card := by
    obtain ⟨u, hu⟩ := hS
    exact Finset.card_pos.mpr ⟨compRep H S A u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  omega

end

end Star

end Arboricity
