module

public import Arboricity.Choose.Defs
public import Arboricity.Graph.Forest
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Rooted spanning trees for Section 5

Building on `Arboricity.Graph.Forest` and `Arboricity.Choose.Defs`, this file proves uniqueness
of simple paths in a forest and defines the rooted-tree operations (`treePath`, `treeDepth`,
`treeParent`, `treeParentEdge`) for a spanning tree `Choose.IsSpanningTree G F` rooted at
`r < G.n`.

Main results:
* `isPath_unique_of_isForest`: in a valid multigraph, any two simple paths in a forest with the
  same endpoints are equal.
* `treePath_eq_append_parent`, `treeParent_lt`, `treeParent_ne`, `treeParentEdge_mem`,
  `treeParentEdge_joins`, `treeDepth_parent`: basic properties of parents and parent edges.
* `treeParentEdge_inj` and `exists_treeParentEdge_of_mem`: `v ↦ treeParentEdge v` is a bijection
  between `{v < G.n | v ≠ r}` and `F`.
* `spanningTree_card`: a spanning tree `F` of a valid multigraph `G` with `G.n ≥ 1` has
  `F.card + 1 = G.n`.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Path uniqueness in a forest -/

/-- Endpoint uniqueness: if `G` is valid and edge `j` joins `u` to both `v₁` and `v₂`, then
`v₁ = v₂`. -/
lemma joins_eq_of_eq_left {G : Multigraph} (hG : G.IsValid) {j u v₁ v₂ : ℕ}
    (h1 : G.Joins j u v₁) (h2 : G.Joins j u v₂) : v₁ = v₂ := by
  have hne₂ : u ≠ v₂ := (h2.endpoints_lt hG).2.2
  rcases h1.eq_endpoints h2 with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h hne₂

private lemma isPath_take {G : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hp : G.IsPath F u steps v) {k : ℕ} (hk : k ≤ steps.length) :
    G.IsPath F u (steps.take k) (Multigraph.vertAt u steps k) := by
  refine ⟨hp.1.take hk, ?_⟩
  have hsub : List.Sublist (u :: (steps.take k).map Prod.snd) (u :: steps.map Prod.snd) := by
    rw [List.map_take]
    exact List.Sublist.cons_cons u (List.take_sublist _ _)
  exact hp.2.sublist hsub

private lemma isPath_drop {G : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hp : G.IsPath F u steps v) {k : ℕ} (hk : k ≤ steps.length) :
    G.IsPath F (Multigraph.vertAt u steps k) (steps.drop k) v := by
  refine ⟨hp.1.drop hk, ?_⟩
  have hdrop : (u :: steps.map Prod.snd).drop k =
      Multigraph.vertAt u steps k :: (steps.drop k).map Prod.snd := by
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < steps.length := by omega
      rw [List.drop_succ_cons, ← List.map_drop, Multigraph.vertAt_succ_eq_snd u steps hk']
      have hne : steps.drop k' ≠ [] := by simp; omega
      have hcons : steps.drop k' = steps[k'] :: steps.drop (k' + 1) :=
        List.drop_eq_getElem_cons hk'
      rw [hcons, List.map_cons]
  rw [← hdrop]
  exact hp.2.sublist (List.drop_sublist k _)

/-- In a valid multigraph, two simple paths in a forest with the same endpoints are equal. -/
theorem isPath_unique_of_isForest {G : Multigraph} (hG : G.IsValid) {F : Set ℕ}
    (hF : G.IsForest F) {u v : ℕ} {p₁ p₂ : List (ℕ × ℕ)}
    (hp₁ : G.IsPath F u p₁ v) (hp₂ : G.IsPath F u p₂ v) : p₁ = p₂ := by
  suffices ∀ n, ∀ (u v : ℕ) (p₁ p₂ : List (ℕ × ℕ)), p₁.length + p₂.length ≤ n →
      G.IsPath F u p₁ v → G.IsPath F u p₂ v → p₁ = p₂ from
    this (p₁.length + p₂.length) u v p₁ p₂ le_rfl hp₁ hp₂
  intro n
  induction n with
  | zero =>
    intro u v p₁ p₂ hlen _ _
    have h1 : p₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : p₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  | succ n ih =>
    intro u v p₁ p₂ hlen hp₁ hp₂
    cases p₁ with
    | nil =>
      cases hp₁.1
      exact hp₂.eq_nil_of_eq.symm
    | cons q₁ r₁ =>
      cases p₂ with
      | nil =>
        cases hp₂.1
        exact hp₁.eq_nil_of_eq
      | cons q₂ r₂ =>
        rcases q₁ with ⟨e₁, w₁⟩
        rcases q₂ with ⟨e₂, w₂⟩
        cases hp₁.1 with
        | cons he₁ hj₁ hr₁ =>
          cases hp₂.1 with
          | cons he₂ hj₂ hr₂ =>
            by_cases hstep : e₁ = e₂ ∧ w₁ = w₂
            · rcases hstep with ⟨rfl, rfl⟩
              congr 1
              exact ih w₁ v r₁ r₂ (by simp at hlen; omega)
                ⟨hr₁, (List.nodup_cons.mp hp₁.2).2⟩
                ⟨hr₂, (List.nodup_cons.mp hp₂.2).2⟩
            · exfalso
              by_cases hw_eq : w₁ = w₂
              · subst hw_eq
                have he_ne : e₁ ≠ e₂ := fun h => hstep ⟨h, rfl⟩
                have hne_uw : u ≠ w₁ := (hj₁.endpoints_lt hG).2.2
                exact hF u [(e₁, w₁), (e₂, u)]
                  ⟨.cons he₁ hj₁ (.cons he₂ hj₂.symm (.nil u)),
                    by simp [Finset.card_pair he_ne], by simp [hne_uw.symm]⟩
              · -- Find the first index `m` in `p₁ = (e₁, w₁) :: r₁` whose vertex lies in `L₂`
                let p₁' := (e₁, w₁) :: r₁
                let p₂' := (e₂, w₂) :: r₂
                have hp₁' : G.IsPath F u p₁' v := ⟨.cons he₁ hj₁ hr₁, hp₁.2⟩
                have hp₂' : G.IsPath F u p₂' v := ⟨.cons he₂ hj₂ hr₂, hp₂.2⟩
                have hv_in₁ : v ∈ p₁'.map Prod.snd := hp₁'.1.end_mem_snd (by simp [p₁'])
                have hv_in₂ : v ∈ p₂'.map Prod.snd := hp₂'.1.end_mem_snd (by simp [p₂'])
                let P : ℕ → Prop := fun idx =>
                  ∃ h : idx < p₁'.length, (p₁'[idx]'h).2 ∈ p₂'.map Prod.snd
                have hPex : ∃ idx, P idx := by
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_in₁
                  have hidx' : idx < p₁'.length := by simpa using hidx
                  refine ⟨idx, hidx', ?_⟩
                  rw [List.getElem_map] at hget
                  rwa [hget]
                classical
                let m := Nat.find hPex
                obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hPex
                let z := (p₁'[m]'hm_lt).2
                have hm_min : ∀ s < m, ∀ (hs : s < p₁'.length),
                    (p₁'[s]'hs).2 ∉ p₂'.map Prod.snd := fun s hs hs_lt hmem =>
                  Nat.find_min hPex hs ⟨hs_lt, hmem⟩
                obtain ⟨idx₂, hidx₂, hget₂⟩ := List.getElem_of_mem hm_mem
                have hidx₂' : idx₂ < p₂'.length := by simpa using hidx₂
                rw [List.getElem_map] at hget₂
                let a₁ := p₁'.take (m + 1)
                let a₂ := p₂'.take (idx₂ + 1)
                have ha₁_path : G.IsPath F u a₁ z := by
                  have h := isPath_take hp₁' (k := m + 1) (by omega)
                  rwa [Multigraph.vertAt_succ_eq_snd u p₁' hm_lt] at h
                have ha₂_path : G.IsPath F u a₂ z := by
                  have h := isPath_take hp₂' (k := idx₂ + 1) (by omega)
                  rwa [Multigraph.vertAt_succ_eq_snd u p₂' hidx₂', hget₂] at h
                have hlen₁ : a₁.length = m + 1 := by simp [a₁]; omega
                have hlen₂ : a₂.length = idx₂ + 1 := by simp [a₂]; omega
                -- Closed walk `a₁ ++ reverseSteps u a₂` is nonempty and has no repeated edges
                have hcomb : G.IsWalk F u (a₁ ++ Multigraph.reverseSteps u a₂) u :=
                  ha₁_path.1.append ha₂_path.1.reverse
                have hdisj : ∀ e ∈ a₁.map Prod.fst, e ∉ (Multigraph.reverseSteps u a₂).map Prod.fst := by
                  intro e he₁_m he₂_m
                  rw [Multigraph.reverseSteps_map_fst, List.mem_reverse] at he₂_m
                  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he₁_m
                  obtain ⟨j, hj, hej⟩ := List.getElem_of_mem he₂_m
                  simp only [List.length_map] at hi hj
                  simp only [List.getElem_map] at hei hej
                  have hj_a₁ := ha₁_path.1.joins_at hi
                  have hj_a₂ := ha₂_path.1.joins_at hj
                  rw [hei] at hj_a₁; rw [hej] at hj_a₂
                  have hend := hj_a₁.eq_endpoints hj_a₂
                  -- Every vertex of `a₂` belongs to `u :: p₂'.map Prod.snd`
                  have hvert_a₂ : ∀ t (ht : t ≤ a₂.length),
                      Multigraph.vertAt u a₂ t ∈ u :: p₂'.map Prod.snd := by
                    intro t ht
                    rw [Multigraph.vertAt_eq_getElem u a₂ ht]
                    have hmem := List.getElem_mem (l := u :: a₂.map Prod.snd) (n := t) (by simp; omega)
                    rcases List.mem_cons.mp hmem with h | hmem'
                    · rw [h]; exact List.mem_cons_self
                    · apply List.mem_cons_of_mem u
                      rw [List.mem_map] at hmem' ⊢
                      obtain ⟨q, hq, hqeq⟩ := hmem'
                      exact ⟨q, List.mem_of_mem_take hq, hqeq⟩
                  -- Every interior vertex `0 < s < m + 1` of `a₁` is NOT in `u :: p₂'.map Prod.snd`
                  have hint_a₁ : ∀ s, 0 < s → s < a₁.length →
                      Multigraph.vertAt u a₁ s ∉ u :: p₂'.map Prod.snd := by
                    intro s hs0 hslt hmem
                    have hs1 : s - 1 < a₁.length := by omega
                    have hvs : Multigraph.vertAt u a₁ s = (p₁'[s - 1]'(by omega)).2 := by
                      have h1 := Multigraph.vertAt_succ_eq_snd u a₁ hs1
                      have hseq : s - 1 + 1 = s := by omega
                      rw [hseq] at h1
                      rw [h1]
                      exact congrArg Prod.snd (List.getElem_take (xs := p₁') (j := m + 1) (i := s - 1) (h := hs1))
                    rw [hvs] at hmem
                    rcases List.mem_cons.mp hmem with hu_eq | hmem₂
                    · have hmem₁ : u ∈ p₁'.map Prod.snd := by
                        rw [← hu_eq]
                        exact List.mem_map.mpr ⟨p₁'[s - 1]'(by omega), List.getElem_mem (by omega), rfl⟩
                      exact (List.nodup_cons.mp hp₁'.2).1 hmem₁
                    · exact hm_min (s - 1) (by omega) (by omega) hmem₂
                  -- Both endpoints of `a₁[i]` are in `u :: p₂'.map Prod.snd`, forcing `i = 0` and `m = 0`
                  have h0_in : Multigraph.vertAt u a₁ i ∈ u :: p₂'.map Prod.snd := by
                    rcases hend with ⟨h, _⟩ | ⟨h, _⟩
                    · rw [h]; exact hvert_a₂ j (by omega)
                    · rw [h]; exact hvert_a₂ (j + 1) (by omega)
                  have h1_in : Multigraph.vertAt u a₁ (i + 1) ∈ u :: p₂'.map Prod.snd := by
                    rcases hend with ⟨_, h⟩ | ⟨_, h⟩
                    · rw [h]; exact hvert_a₂ (j + 1) (by omega)
                    · rw [h]; exact hvert_a₂ j (by omega)
                  have hi0 : i = 0 := by
                    by_contra hne; exact hint_a₁ i (by omega) hi h0_in
                  have hm0 : m = 0 := by
                    by_contra hne; exact hint_a₁ (i + 1) (by omega) (by omega) h1_in
                  -- Now `a₁` has length 1: edge `e₁` joining `u` and `w₁`
                  have hv0 : Multigraph.vertAt u a₁ i = u := by subst hi0; rfl
                  have hv1 : Multigraph.vertAt u a₁ (i + 1) = w₁ := by
                    subst hi0
                    rw [Multigraph.vertAt_succ_eq_snd u a₁ hi]
                    change (List.take (m + 1) p₁')[0].2 = w₁
                    rw [List.getElem_take]
                    rfl
                  rw [hv0, hv1] at hend
                  -- `u` only appears at index `0` of `a₂` (since `a₂` is a path starting at `u`)
                  have hu_unique : ∀ t (ht : t ≤ a₂.length), Multigraph.vertAt u a₂ t = u → t = 0 := by
                    intro t ht htu
                    rw [Multigraph.vertAt_eq_getElem u a₂ ht] at htu
                    have h0 : (u :: a₂.map Prod.snd)[0]'(by simp) = u := rfl
                    have := (ha₂_path.2.getElem_inj_iff).mp (htu.trans h0.symm)
                    exact this
                  rcases hend with ⟨huj, hwj⟩ | ⟨huj1, _⟩
                  · have hj0 : j = 0 := hu_unique j (by omega) huj.symm
                    subst hj0
                    rw [Multigraph.vertAt_succ_eq_snd u a₂ hj] at hwj
                    change w₁ = (List.take (idx₂ + 1) p₂')[0].2 at hwj
                    rw [List.getElem_take] at hwj
                    exact hw_eq hwj
                  · have := hu_unique (j + 1) (by omega) huj1.symm
                    omega
                have hnd_comb : ((a₁ ++ Multigraph.reverseSteps u a₂).map Prod.fst).Nodup := by
                  rw [List.map_append, List.nodup_append]
                  refine ⟨ha₁_path.edges_nodup, ?_, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
                  rw [Multigraph.reverseSteps_map_fst, List.nodup_reverse]
                  exact ha₂_path.edges_nodup
                have hne_comb : a₁ ++ Multigraph.reverseSteps u a₂ ≠ [] := by
                  intro h; have := congrArg List.length h; simp [hlen₁] at this
                obtain ⟨c, csteps, hc, _⟩ := Multigraph.lemma_2_1 hG hcomb hne_comb hnd_comb
                exact hF c csteps hc

/-! ### Spanning tree cardinality and rooted tree operations -/

/-- For a valid multigraph `G` with `0 < G.n`, `Choose.IsSpanningTree G F` is equivalent to
`F ⊆ Finset.range G.m ∧ G.IsSpanningTree (F : Set ℕ) (Finset.range G.n)`. -/
theorem isSpanningTree_iff_multigraph {G : Multigraph} (hG : G.IsValid) (hn : 0 < G.n)
    {F : Finset ℕ} :
    IsSpanningTree G F ↔
      F ⊆ Finset.range G.m ∧ G.IsSpanningTree (F : Set ℕ) (Finset.range G.n) := by
  have hS : (Finset.range G.n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  have hinter : F ⊆ Finset.range G.m →
      (F : Set ℕ) ∩ G.edgesInside (Finset.range G.n) = (F : Set ℕ) := by
    intro hFsub
    ext j
    simp only [Set.mem_inter_iff, Finset.mem_coe, Multigraph.mem_edgesInside, and_iff_left_iff_imp]
    intro hj
    have hjm : j < G.edges.length := Finset.mem_range.mp (hFsub hj)
    have hv := hG (G.edges[j]'hjm) (List.getElem_mem hjm)
    exact Multigraph.isInside_iff.mpr ⟨G.edges[j]'hjm, List.getElem?_eq_getElem hjm,
      Finset.mem_range.mpr hv.1, Finset.mem_range.mpr hv.2.1⟩
  constructor
  · rintro ⟨hsub, hfor, hconn⟩
    refine ⟨hsub, by rw [hinter hsub]; exact hfor, hS, fun u hu v hv => ?_⟩
    rw [hinter hsub]
    exact hconn u (Finset.mem_range.mp hu) v (Finset.mem_range.mp hv)
  · rintro ⟨hsub, hfor, _, hconn⟩
    rw [hinter hsub] at hfor hconn
    exact ⟨hsub, hfor, fun u hu v hv => hconn u (Finset.mem_range.mpr hu) v (Finset.mem_range.mpr hv)⟩

/-- A spanning tree `F` (`Choose.IsSpanningTree G F`) of a valid multigraph `G` with `G.n ≥ 1`
has `F.card + 1 = G.n`. -/
theorem spanningTree_card {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) (hn : 1 ≤ G.n) : F.card + 1 = G.n := by
  have hMT : G.IsSpanningTree (F : Set ℕ) (Finset.range G.n) :=
    ((isSpanningTree_iff_multigraph hG hn).mp hT).2
  have hedgesIn : G.edgesIn (F : Set ℕ) (Finset.range G.n) = F := by
    ext j
    simp only [Multigraph.mem_edgesIn, Finset.mem_coe, and_iff_left_iff_imp]
    intro hj
    have hjm : j < G.edges.length := Finset.mem_range.mp (hT.1 hj)
    have hv := hG (G.edges[j]'hjm) (List.getElem_mem hjm)
    exact Multigraph.isInside_iff.mpr ⟨G.edges[j]'hjm, List.getElem?_eq_getElem hjm,
      Finset.mem_range.mpr hv.1, Finset.mem_range.mpr hv.2.1⟩
  have hcard := hMT.card_edgesIn hG
  rw [hedgesIn, Finset.card_range] at hcard
  omega

/-- The unique simple path in a spanning tree `(G, F)` from root `r < G.n` to `v < G.n`
(and `[]` if `v ≥ G.n`). -/
noncomputable def treePath (G : Multigraph) (F : Finset ℕ) (hT : IsSpanningTree G F)
    (r : ℕ) (hr : r < G.n) (v : ℕ) : List (ℕ × ℕ) :=
  if hv : v < G.n then
    Classical.choose (Multigraph.ReachableIn.exists_isPath (hT.2.2 r hr v hv))
  else []

lemma treePath_isPath {G : Multigraph} {F : Finset ℕ} (hT : IsSpanningTree G F)
    {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) :
    G.IsPath (F : Set ℕ) r (treePath G F hT r hr v) v := by
  unfold treePath
  simp only [hv, ↓reduceDIte]
  exact Classical.choose_spec (Multigraph.ReachableIn.exists_isPath (hT.2.2 r hr v hv))

lemma treePath_eq_of_isPath {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n)
    {p : List (ℕ × ℕ)} (hp : G.IsPath (F : Set ℕ) r p v) :
    p = treePath G F hT r hr v :=
  isPath_unique_of_isForest hG hT.2.1 hp (treePath_isPath hT hr hv)

lemma treePath_root {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    treePath G F hT r hr r = [] :=
  (treePath_eq_of_isPath hG hT hr hr (Multigraph.IsPath.nil G (F : Set ℕ) r)).symm

lemma treePath_ne_nil {G : Multigraph} {F : Finset ℕ} (hT : IsSpanningTree G F)
    {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    treePath G F hT r hr v ≠ [] := by
  intro hnil
  have hw := (treePath_isPath hT hr hv).1
  rw [hnil] at hw
  cases hw
  exact hne rfl

/-- Depth of vertex `v` in the spanning tree `(G, F)` rooted at `r`. -/
noncomputable def treeDepth (G : Multigraph) (F : Finset ℕ) (hT : IsSpanningTree G F)
    (r : ℕ) (hr : r < G.n) (v : ℕ) : ℕ :=
  (treePath G F hT r hr v).length

/-- Parent of `v` in the spanning tree `(G, F)` rooted at `r` (the neighbor of `v` on the unique
path from `r` to `v`; returns `r` for `v = r` or `v ≥ G.n`). -/
noncomputable def treeParent (G : Multigraph) (F : Finset ℕ) (hT : IsSpanningTree G F)
    (r : ℕ) (hr : r < G.n) (v : ℕ) : ℕ :=
  let p := treePath G F hT r hr v
  Multigraph.vertAt r p (p.length - 1)

/-- Edge joining `v` to its parent in the spanning tree `(G, F)` rooted at `r` (returns `0` for
`v = r` or `v ≥ G.n`). -/
noncomputable def treeParentEdge (G : Multigraph) (F : Finset ℕ) (hT : IsSpanningTree G F)
    (r : ℕ) (hr : r < G.n) (v : ℕ) : ℕ :=
  ((treePath G F hT r hr v).getLastD (0, 0)).1

lemma treePath_eq_append_parent {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    treePath G F hT r hr v =
      treePath G F hT r hr (treeParent G F hT r hr v) ++
        [(treeParentEdge G F hT r hr v, v)] ∧
      treeParent G F hT r hr v < G.n ∧
      treeParentEdge G F hT r hr v ∈ F ∧
      G.Joins (treeParentEdge G F hT r hr v) (treeParent G F hT r hr v) v := by
  set p := treePath G F hT r hr v
  have hp : G.IsPath (F : Set ℕ) r p v := treePath_isPath hT hr hv
  have hne_nil : p ≠ [] := treePath_ne_nil hT hr hv hne
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne_nil
  have hlast_idx : p.length - 1 < p.length := by omega
  let y := treeParent G F hT r hr v
  let e := treeParentEdge G F hT r hr v
  have hy_def : y = Multigraph.vertAt r p (p.length - 1) := rfl
  have he_def : e = (p[p.length - 1]'hlast_idx).1 := by
    dsimp only [e, treeParentEdge]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne_nil, Option.getD_some,
      List.getLast_eq_getElem]
  have hv_end : Multigraph.vertAt r p p.length = v := hp.1.vertAt_length
  have hv_last : (p[p.length - 1]'hlast_idx).2 = v := by
    have h := Multigraph.vertAt_succ_eq_snd r p hlast_idx
    have hadd : p.length - 1 + 1 = p.length := by omega
    rw [hadd, hv_end] at h
    exact h.symm
  have hj : G.Joins e y v := by
    have h := hp.1.joins_at hlast_idx
    have hadd : p.length - 1 + 1 = p.length := by omega
    rw [hadd, hv_end] at h
    rwa [he_def, hy_def]
  have he_mem : e ∈ F := by
    have hmem : e ∈ p.map Prod.fst := by
      rw [he_def]
      exact List.mem_map.mpr ⟨p[p.length - 1]'hlast_idx, List.getElem_mem hlast_idx, rfl⟩
    exact Finset.mem_coe.mp (hp.1.fst_mem e hmem)
  have hy_lt : y < G.n := (hj.endpoints_lt hG).1
  have hinit_path : G.IsPath (F : Set ℕ) r (p.take (p.length - 1)) y := by
    rw [hy_def]
    exact isPath_take hp (by omega)
  have hinit_eq : p.take (p.length - 1) = treePath G F hT r hr y :=
    treePath_eq_of_isPath hG hT hr hy_lt hinit_path
  have hsplit : p = p.take (p.length - 1) ++ [(e, v)] := by
    have hdrop : p.drop (p.length - 1) = [(e, v)] := by
      rw [List.drop_eq_getElem_cons hlast_idx]
      have hnil : p.drop (p.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil]
      congr 1
      exact Prod.ext he_def.symm hv_last
    rw [← hdrop, List.take_append_drop]
  exact ⟨by rw [← hinit_eq]; exact hsplit, hy_lt, he_mem, hj⟩

lemma treeParent_lt {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    treeParent G F hT r hr v < G.n :=
  (treePath_eq_append_parent hG hT hr hv hne).2.1

lemma treeParentEdge_mem {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    treeParentEdge G F hT r hr v ∈ F :=
  (treePath_eq_append_parent hG hT hr hv hne).2.2.1

lemma treeParentEdge_joins {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    G.Joins (treeParentEdge G F hT r hr v) (treeParent G F hT r hr v) v :=
  (treePath_eq_append_parent hG hT hr hv hne).2.2.2

lemma treeParent_ne {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    treeParent G F hT r hr v ≠ v :=
  ((treeParentEdge_joins hG hT hr hv hne).endpoints_lt hG).2.2

lemma treeDepth_parent {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v : ℕ} (hv : v < G.n) (hne : v ≠ r) :
    treeDepth G F hT r hr (treeParent G F hT r hr v) + 1 = treeDepth G F hT r hr v := by
  unfold treeDepth
  have h := (treePath_eq_append_parent hG hT hr hv hne).1
  rw [h, List.length_append, List.length_singleton]

/-- `treeParentEdge` is injective on non-root vertices. -/
lemma treeParentEdge_inj {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {v₁ v₂ : ℕ}
    (hv₁ : v₁ < G.n) (hne₁ : v₁ ≠ r) (hv₂ : v₂ < G.n) (hne₂ : v₂ ≠ r)
    (heq : treeParentEdge G F hT r hr v₁ = treeParentEdge G F hT r hr v₂) :
    v₁ = v₂ := by
  by_contra hvne
  have hj₁ := treeParentEdge_joins hG hT hr hv₁ hne₁
  have hj₂ := treeParentEdge_joins hG hT hr hv₂ hne₂
  rw [heq] at hj₁
  rcases hj₁.eq_endpoints hj₂ with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact hvne h
  · have hd₁ := treeDepth_parent hG hT hr hv₁ hne₁
    have hd₂ := treeDepth_parent hG hT hr hv₂ hne₂
    rw [h1] at hd₁
    rw [← h2] at hd₂
    omega

/-- Every edge `e ∈ F` is the parent edge of one of its endpoints (and the other endpoint is that
vertex's parent). -/
lemma exists_treeParentEdge_of_mem {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hT : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {e : ℕ} (he : e ∈ F) :
    ∃ v < G.n, v ≠ r ∧ treeParentEdge G F hT r hr v = e := by
  have he_lt : e < G.edges.length := Finset.mem_range.mp (hT.1 he)
  obtain ⟨a, b, hget_e, ha, hb, hab⟩ :
      ∃ a b, G.edges[e]? = some (a, b) ∧ a < G.n ∧ b < G.n ∧ a ≠ b := by
    have hv := hG (G.edges[e]'he_lt) (List.getElem_mem he_lt)
    exact ⟨(G.edges[e]'he_lt).1, (G.edges[e]'he_lt).2, List.getElem?_eq_getElem he_lt,
      hv.1, hv.2.1, hv.2.2⟩
  have hj : G.Joins e a b := Or.inl hget_e
  have hpa := treePath_isPath hT hr ha
  by_cases hb_in : b ∈ r :: (treePath G F hT r hr a).map Prod.snd
  · rcases List.mem_cons.mp hb_in with hbr | hb_mem
    · rw [hbr] at hj hab
      have hpa_eq : [(e, a)] = treePath G F hT r hr a :=
        treePath_eq_of_isPath hG hT hr ha ⟨.cons he hj.symm (.nil a), by simp [hab.symm]⟩
      refine ⟨a, ha, hab, ?_⟩
      unfold treeParentEdge
      rw [← hpa_eq]; simp
    · obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hb_mem
      have hk' : k < (treePath G F hT r hr a).length := by simpa using hk
      rw [List.getElem_map] at hgetk
      let s₂ := (treePath G F hT r hr a).drop (k + 1)
      have hs₂ : G.IsPath (F : Set ℕ) b s₂ a := by
        have h := isPath_drop hpa (k := k + 1) (by omega)
        rwa [Multigraph.vertAt_succ_eq_snd r _ hk', hgetk] at h
      have hs₂_ne : s₂ ≠ [] := by
        intro hnil
        have hw := hs₂.1
        rw [hnil] at hw
        cases hw
        exact hab rfl
      by_cases he_in : e ∈ s₂.map Prod.fst
      · obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he_in
        simp only [List.length_map] at hi
        simp only [List.getElem_map] at hei
        have hji := hs₂.1.joins_at hi
        rw [hei] at hji
        have ha_end : Multigraph.vertAt b s₂ s₂.length = a := hs₂.1.vertAt_length
        have hvert_inj : ∀ t₁ t₂ (h1 : t₁ ≤ s₂.length) (h2 : t₂ ≤ s₂.length),
            Multigraph.vertAt b s₂ t₁ = Multigraph.vertAt b s₂ t₂ → t₁ = t₂ := by
          intro t₁ t₂ h1 h2 heq
          rw [Multigraph.vertAt_eq_getElem b s₂ h1, Multigraph.vertAt_eq_getElem b s₂ h2] at heq
          exact (hs₂.2.getElem_inj_iff).mp heq
        rcases hji.eq_endpoints hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi0 := hvert_inj i s₂.length (by omega) le_rfl (h1.trans ha_end.symm)
          omega
        · have hi0 := hvert_inj i 0 (by omega) (Nat.zero_le _) h1
          have hi1 := hvert_inj (i + 1) s₂.length (by omega) le_rfl (h2.trans ha_end.symm)
          have hlen1 : s₂.length = 1 := by omega
          have hlast_eq : (treePath G F hT r hr a).length = k + 2 := by
            simp only [s₂, List.length_drop] at hlen1; omega
          have ha_ne : a ≠ r := by
            intro har; subst har
            rw [treePath_root hG hT hr] at hlast_eq
            simp at hlast_eq
          refine ⟨a, ha, ha_ne, ?_⟩
          unfold treeParentEdge
          have hne_pa := treePath_ne_nil hT hr ha ha_ne
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne_pa, Option.getD_some,
            List.getLast_eq_getElem]
          have hget_last : (treePath G F hT r hr a)[(treePath G F hT r hr a).length - 1]'(by omega) =
              s₂[0]'(by omega) := by
            have h := List.getElem_drop (xs := treePath G F hT r hr a) (i := k + 1) (j := 0)
              (h := by change 0 < s₂.length; omega)
            simp [s₂, hlast_eq]
          rw [hget_last]
          simpa [hi0] using hei
      · exfalso
        have hcomb : G.IsWalk (F : Set ℕ) b (s₂ ++ [(e, b)]) b :=
          hs₂.1.append (.cons he hj (.nil b))
        have hnd : ((s₂ ++ [(e, b)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hs₂.edges_nodup, List.nodup_singleton e, ?_⟩
          intro x hx y hy hxy
          subst hxy
          rw [List.mem_singleton.mp hy] at hx
          exact he_in hx
        obtain ⟨c, csteps, hc, _⟩ := Multigraph.lemma_2_1 hG hcomb (by simp) hnd
        exact hT.2.1 c csteps hc
  · have hpb_eq : treePath G F hT r hr a ++ [(e, b)] = treePath G F hT r hr b := by
      refine treePath_eq_of_isPath hG hT hr hb
        ⟨hpa.1.append (.cons he hj (.nil b)), ?_⟩
      rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
      refine ⟨hpa.2, List.nodup_singleton b, ?_⟩
      intro x hx₁ y hy₂ hxy
      subst hxy
      rw [List.mem_singleton.mp hy₂] at hx₁
      exact hb_in hx₁
    have hb_ne : b ≠ r := fun h => hb_in (by simp [h])
    refine ⟨b, hb, hb_ne, ?_⟩
    unfold treeParentEdge
    rw [← hpb_eq, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp)]
    simp

end Arboricity.Choose
