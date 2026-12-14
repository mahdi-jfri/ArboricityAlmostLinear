module

public import Arboricity.Star.ProgDefs
public import Arboricity.Star.OldTrees
public import Arboricity.Graph.Walks
import Mathlib.Order.Lattice.Nat

/-!
# Forest tree-BFS lemmas for Step 2b

This file proves the pure graph-theoretic properties of rooted old-color trees (`rootOf`, `depthIn`,
`origTail`, `colorCost` from `Arboricity/Star/Defs.lean`) needed to verify Step 2b's two-pass
component BFS (`ProgRootPass1.lean`, `ProgRootPass2.lean`, `ProgRootColor.lean`):

* `isPath_unique`: in a forest `F`, there is at most one path between any two vertices.
* `rootOf_eq_of_reachable` / `rootOf_eq_of_isMin`: `rootOf H F v` is the minimum vertex of `v`'s
  connected component in `F`, and every vertex in the component shares the same root.
* `depthIn_eq_of_isPath`, `depthIn_le_m_of_forest`: `depthIn H F v` equals the length of the unique path
  from `rootOf H F v` to `v`, and is at most `H.m`.
* `depthIn_adj_cases_root`: along any edge `e ∈ F` joining `x` and `y`, one endpoint has depth
  `d` and the other has depth `d + 1`, and the path from the root to the deeper endpoint ends
  with `(e, deeper)`.
* `origTail_eq_of_depth_lt`: if `e ∈ oldColorEdges H r c j` joins `x` and `y` with
  `depthIn x < depthIn y`, then `origTail H r c e = y`.
-/

@[expose] public section

open Arboricity.Multigraph

namespace Arboricity.Star

/-! ### Basic reachability and `rootOf` lemmas -/




theorem reachableIn_step {H : Multigraph} {F : Set ℕ} {e u v : ℕ} (he : e ∈ F)
    (hj : H.Joins e u v) : ReachableIn H F u v :=
  ⟨[(e, v)], .cons he hj (.nil v)⟩


theorem rootOf_le_of_reachable {H : Multigraph} {F : Set ℕ} {u v : ℕ}
    (h : ReachableIn H F u v) : rootOf H F v ≤ u :=
  Nat.sInf_le h


theorem rootOf_eq_of_isMin {H : Multigraph} {F : Set ℕ} {s r : ℕ}
    (hr : ReachableIn H F r s) (hmin : ∀ u, ReachableIn H F s u → r ≤ u) :
    rootOf H F s = r :=
  le_antisymm (rootOf_le_of_reachable hr) (hmin _ (reachableIn_symm (rootOf_reachable H F s)))

theorem rootOf_idem (H : Multigraph) (F : Set ℕ) (v : ℕ) :
    rootOf H F (rootOf H F v) = rootOf H F v :=
  rootOf_eq_of_reachable (rootOf_reachable H F v)

/-! ### Uniqueness of paths in a forest -/

private theorem not_mem_edges_of_ne_first {G : Multigraph} {F : Set ℕ}
    {u w₁ w₂ v e₁ e₂ : ℕ} {r₂ : List (ℕ × ℕ)}
    (hj₁ : G.Joins e₁ u w₁)
    (hp₂ : G.IsPath F u ((e₂, w₂) :: r₂) v)
    (hne : e₁ ≠ e₂) :
    e₁ ∉ (((e₂, w₂) :: r₂).map Prod.fst) := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨p, hp, rfl⟩ := hmem
  obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
  have hji := hp₂.1.joins_at hi
  rw [hp_eq] at hji
  have hend := hji.eq_endpoints hj₁
  have hva : ∀ k (hk : k ≤ ((e₂, w₂) :: r₂).length),
      vertAt u ((e₂, w₂) :: r₂) k = (u :: ((e₂, w₂) :: r₂).map Prod.snd)[k]'(by simp; omega) :=
    fun k hk => vertAt_eq_getElem u _ hk
  have hu0 : (u :: ((e₂, w₂) :: r₂).map Prod.snd)[0]'(by simp) = u := rfl
  have hidx0 : ∀ k (hk : k ≤ ((e₂, w₂) :: r₂).length),
      vertAt u ((e₂, w₂) :: r₂) k = u → k = 0 := by
    intro k hk hku
    rw [hva k hk, ← hu0] at hku
    exact (hp₂.2.getElem_inj_iff).mp hku
  rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
  · have hi0 := hidx0 i (by omega) h1
    subst hi0
    simp only [List.getElem_cons_zero] at hp_eq
    exact hne (congrArg Prod.fst hp_eq).symm
  · have := hidx0 (i + 1) (by omega) h2
    omega

/-- In a forest `F`, there is at most one path between any two vertices `u` and `v`. -/
theorem isPath_unique {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} (hF : G.IsForest F)
    {u v : ℕ} {s₁ s₂ : List (ℕ × ℕ)} (hp₁ : G.IsPath F u s₁ v) (hp₂ : G.IsPath F u s₂ v) :
    s₁ = s₂ := by
  induction s₁ generalizing u s₂ with
  | nil =>
    cases hp₁.1
    exact (hp₂.eq_nil_of_eq).symm
  | cons p₁ r₁ ih =>
    obtain ⟨e₁, w₁⟩ := p₁
    cases s₂ with
    | nil =>
      cases hp₂.1
      exact hp₁.eq_nil_of_eq
    | cons p₂ r₂ =>
      obtain ⟨e₂, w₂⟩ := p₂
      cases hp₁.1 with
      | cons he₁ hj₁ hr₁ =>
        cases hp₂.1 with
        | cons he₂ hj₂ hr₂ =>
          by_cases heq : e₁ = e₂
          · subst heq
            have hw : w₁ = w₂ := by
              rcases hj₁.eq_endpoints hj₂ with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd (h ▸ hj₂) (hG.not_joins_self)
            subst hw
            have hr₁p : G.IsPath F w₁ r₁ v :=
              ⟨hr₁, (List.nodup_cons.mp hp₁.2).2⟩
            have hr₂p : G.IsPath F w₁ r₂ v :=
              ⟨hr₂, (List.nodup_cons.mp hp₂.2).2⟩
            rw [ih hr₁p hr₂p]
          · have hnot₂ : e₁ ∉ (((e₂, w₂) :: r₂).map Prod.fst) :=
              not_mem_edges_of_ne_first hj₁ hp₂ heq
            have hnot₁ : e₁ ∉ r₁.map Prod.fst :=
              (List.nodup_cons.mp hp₁.edges_nodup).1
            have hwalk : G.IsWalk F w₁ (r₁ ++ reverseSteps u ((e₂, w₂) :: r₂)) u :=
              hr₁.append hp₂.1.reverse
            obtain ⟨q, hqp, hqsub⟩ := hwalk.exists_isPath
            have hnotq : e₁ ∉ q.map Prod.fst := by
              intro hmem
              have hmem' := hqsub hmem
              rw [List.map_append, List.mem_append, reverseSteps_map_fst, List.mem_reverse] at hmem'
              rcases hmem' with h1 | h2
              · exact hnot₁ h1
              · exact hnot₂ h2
            have hclosed : G.IsWalk F u ((e₁, w₁) :: q) u := .cons he₁ hj₁ hqp.1
            have hnd : (((e₁, w₁) :: q).map Prod.fst).Nodup := by
              simp only [List.map_cons, List.nodup_cons]
              exact ⟨hnotq, hqp.edges_nodup⟩
            obtain ⟨x, csteps, hcyc, _⟩ := lemma_2_1 hG hclosed (by simp) hnd
            exact absurd hcyc (hF x csteps)

/-! ### `depthIn`, `origTail`, and tree parent/child structure -/

theorem depthIn_eq_of_isPath {H : Multigraph} (hV : H.IsValid) {F : Set ℕ} (hF : H.IsForest F)
    {v : ℕ} {steps : List (ℕ × ℕ)} (hp : H.IsPath F (rootOf H F v) steps v) :
    depthIn H F v = steps.length := by
  unfold depthIn
  apply le_antisymm
  · exact Nat.sInf_le (show steps.length ∈ {d | ∃ s, H.IsWalk F (rootOf H F v) s v ∧ s.length = d}
      from ⟨steps, hp.1, rfl⟩)
  · apply le_csInf (show {d | ∃ s, H.IsWalk F (rootOf H F v) s v ∧ s.length = d}.Nonempty from
      ⟨steps.length, steps, hp.1, rfl⟩)
    rintro d ⟨w, hw, rfl⟩
    obtain ⟨p, hp', hsub⟩ := hw.exists_isPath
    have hpeq : p = steps := isPath_unique hV hF hp' hp
    subst hpeq
    have hcard : (p.map Prod.fst).length ≤ (w.map Prod.fst).length := by
      have hsub' : (p.map Prod.fst).toFinset ⊆ (w.map Prod.fst).toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact hsub hx
      calc (p.map Prod.fst).length
          = (p.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hp'.edges_nodup).symm
        _ ≤ (w.map Prod.fst).toFinset.card := Finset.card_le_card hsub'
        _ ≤ (w.map Prod.fst).length := List.toFinset_card_le _
    simpa using hcard

theorem depthIn_root {H : Multigraph} (hV : H.IsValid) {F : Set ℕ} (hF : H.IsForest F) (v : ℕ) :
    depthIn H F (rootOf H F v) = 0 := by
  have hp : H.IsPath F (rootOf H F (rootOf H F v)) [] (rootOf H F v) := by
    rw [rootOf_idem]; exact IsPath.nil H F _
  exact depthIn_eq_of_isPath hV hF hp

theorem depthIn_le_m_of_forest {H : Multigraph} (hV : H.IsValid) {F : Set ℕ} (hF : H.IsForest F) (v : ℕ) :
    depthIn H F v ≤ H.m := by
  obtain ⟨steps, hw⟩ := rootOf_reachable H F v
  obtain ⟨p, hp, _⟩ := hw.exists_isPath
  rw [depthIn_eq_of_isPath hV hF hp]
  have hsub : (p.map Prod.fst).toFinset ⊆ Finset.range H.m := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨pair, hmem, rfl⟩ := he
    exact Finset.mem_range.mpr (hp.1.fst_lt_m _ (List.mem_map.mpr ⟨pair, hmem, rfl⟩))
  calc p.length
      = (p.map Prod.fst).length := by simp
    _ = (p.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hp.edges_nodup).symm
    _ ≤ (Finset.range H.m).card := Finset.card_le_card hsub
    _ = H.m := Finset.card_range H.m

/-- Appending a single edge `(e, y)` to a path from `u` to `x` gives a path when `y` is not on the
path. -/
theorem isPath_append_edge {H : Multigraph} {F : Set ℕ} {u x y e : ℕ} {steps : List (ℕ × ℕ)}
    (hp : H.IsPath F u steps x) (he : e ∈ F) (hj : H.Joins e x y)
    (hnot : y ∉ u :: steps.map Prod.snd) :
    H.IsPath F u (steps ++ [(e, y)]) y := by
  refine ⟨hp.1.append (.cons he hj (.nil y)), ?_⟩
  rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
  refine ⟨hp.2, List.nodup_singleton y, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  intro h; subst h; exact hnot ha

/-- **Tree edge depth relation**: along any edge `e ∈ F` joining `x` and `y` in a forest `F`,
`x` and `y` have the same root, and either `y` is a child of `x` (`depth y = depth x + 1` and
the path to `y` extends the path to `x` by `(e, y)`), or `x` is a child of `y` (`depth x = depth y + 1`
and `y` lies on the path from `root` to `x`). -/
theorem depthIn_adj_cases_root {H : Multigraph} (hV : H.IsValid) {F : Set ℕ} (hF : H.IsForest F)
    {e x y : ℕ} (he : e ∈ F) (hj : H.Joins e x y) :
    rootOf H F x = rootOf H F y ∧
    ∀ {px : List (ℕ × ℕ)}, H.IsPath F (rootOf H F x) px x →
      (H.IsPath F (rootOf H F y) (px ++ [(e, y)]) y ∧ depthIn H F y = depthIn H F x + 1) ∨
      (y ∈ rootOf H F x :: px.map Prod.snd ∧ depthIn H F x = depthIn H F y + 1) := by
  have hroot : rootOf H F x = rootOf H F y :=
    rootOf_eq_of_reachable (reachableIn_step he hj)
  refine ⟨hroot, fun {px} hpx => ?_⟩
  by_cases hy : y ∈ rootOf H F x :: px.map Prod.snd
  · right
    refine ⟨hy, ?_⟩
    -- Find the index `k` of `y` in `rootOf H F x :: px.map Prod.snd`.
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hy
    simp only [List.length_cons, List.length_map] at hk
    have hk_le : k ≤ px.length := by omega
    have hvk : vertAt (rootOf H F x) px k = y := by
      rw [vertAt_eq_getElem _ _ hk_le]; exact hget
    have hpy_walk : H.IsWalk F (rootOf H F x) (px.take k) y := by
      rw [← hvk]; exact hpx.1.take hk_le
    have hpy_nodup : (rootOf H F x :: (px.take k).map Prod.snd).Nodup := by
      have hsub : (rootOf H F x :: (px.take k).map Prod.snd).Sublist
          (rootOf H F x :: px.map Prod.snd) :=
        List.cons_sublist_cons.mpr ((List.take_sublist k px).map Prod.snd)
      exact hpx.2.sublist hsub
    have hpy : H.IsPath F (rootOf H F y) (px.take k) y := by
      rw [← hroot]; exact ⟨hpy_walk, hpy_nodup⟩
    have hkn : k < px.length := by
      by_contra hge
      have hkeq : k = px.length := by omega
      subst hkeq
      have : y = x := by rw [← hvk, hpx.1.vertAt_length]
      exact hV.not_joins_self (this ▸ hj)
    have hxnot : x ∉ rootOf H F x :: (px.take k).map Prod.snd := by
      intro hxmem
      obtain ⟨j, hjlt, hjget⟩ := List.mem_iff_getElem.mp hxmem
      simp only [List.length_cons, List.length_map, List.length_take, Nat.min_eq_left hk_le] at hjlt
      have hpx_len : px.length < (rootOf H F x :: px.map Prod.snd).length := by simp
      have hj_eq : (rootOf H F x :: px.map Prod.snd)[j]'(by simp; omega) = x := by
        cases j with
        | zero => simpa using hjget
        | succ j' =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_take] at hjget ⊢
          exact hjget
      have hlast : (rootOf H F x :: px.map Prod.snd)[px.length]'hpx_len = x := by
        rw [← vertAt_eq_getElem _ _ le_rfl, hpx.1.vertAt_length]
      have := (hpx.2.getElem_inj_iff).mp (hj_eq.trans hlast.symm)
      omega
    have hpx' : H.IsPath F (rootOf H F x) (px.take k ++ [(e, x)]) x :=
      isPath_append_edge (hroot ▸ hpy) he hj.symm hxnot
    have hpeq := isPath_unique hV hF hpx hpx'
    have hlen_eq : px.length = (px.take k).length + 1 := by
      have := congrArg List.length hpeq
      simpa using this
    rw [depthIn_eq_of_isPath hV hF hpx, depthIn_eq_of_isPath hV hF hpy, hlen_eq]
  · left
    have hpy : H.IsPath F (rootOf H F y) (px ++ [(e, y)]) y := by
      rw [← hroot]
      exact isPath_append_edge hpx he hj hy
    refine ⟨hpy, ?_⟩
    rw [depthIn_eq_of_isPath hV hF hpy, depthIn_eq_of_isPath hV hF hpx]
    simp

/-- If `e ∈ oldColorEdges H r c j` joins `x` and `y` with `depthIn x < depthIn y`, then
`origTail H r c e = y`. -/
theorem origTail_eq_of_depth_lt {H : Multigraph} (hV : H.IsValid) {r : ℕ} {c : ℕ → ℕ}
    {j e x y : ℕ} (he : e ∈ oldColorEdges H r c j) (hj : H.Joins e x y)
    (hlt : depthIn H (oldColorEdges H r c j) x < depthIn H (oldColorEdges H r c j) y) :
    origTail H r c e = y := by
  have hem : e < H.m := he.1.1
  have hce : c e = j := he.2
  have hne := edgeFst_ne_edgeSnd hV hem
  have hje : H.Joins e (edgeFst H e) (edgeSnd H e) := by
    have hm : e < H.edges.length := hem
    left
    simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some,
      Prod.mk.eta]
  unfold origTail
  rw [hce]
  rcases hj.eq_endpoints hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hlt]
  · have hnot : ¬ depthIn H (oldColorEdges H r c j) (edgeFst H e) <
        depthIn H (oldColorEdges H r c j) (edgeSnd H e) := by omega
    simp [hnot]

end Arboricity.Star
