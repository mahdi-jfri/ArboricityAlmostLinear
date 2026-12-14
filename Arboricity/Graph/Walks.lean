module

public import Arboricity.Graph.Relabel

/-!
# Walks, paths, cycles, and Lemma 2.1

This file develops the basic theory of walks, paths, and cycles in a multigraph (Section 2 of the
paper) and proves **Lemma 2.1** (Cycles from closed walks):

* operations on walks: monotonicity in the edge set, concatenation, reversal, taking prefixes,
  suffixes, and subwalks via `vertAt`;
* paths (`IsPath`): every path uses each edge at most once, and every walk contains a path between
  the same endpoints using a subset of its edges;
* cycles (`IsCycle`): every cycle has distinct edges (`IsCycle.edges_nodup`), can be rotated to
  start at any of its vertices (`IsCycle.rotate`), and every vertex on a cycle meets at least two
  distinct edges of the cycle (`two_edges_at_vertex_of_isCycle`);
* **Lemma 2.1** (`lemma_2_1`, and `lemma_2_1_of_no_loop` when only edges of `F` are loopless):
  every closed walk with at least one edge and no repeated edge contains a cycle, proved by taking
  a shortest nonempty closed subwalk as in the paper.
-/

@[expose] public section

namespace Arboricity

namespace Multigraph

/-- A path in `F` from `u` to `v`: a walk with no repeated vertices (Section 2). -/
def IsPath (G : Multigraph) (F : Set ℕ) (u : ℕ) (steps : List (ℕ × ℕ)) (v : ℕ) : Prop :=
  G.IsWalk F u steps v ∧ (u :: steps.map Prod.snd).Nodup

/-- The `k`-th vertex along the walk starting at `u` with steps `steps` (`k = 0` gives `u`,
and `k = i + 1` gives `steps[i].2`). -/
def vertAt (u : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | _, 0 => u
  | [], _ + 1 => u
  | (_, w) :: rest, k + 1 => vertAt w rest k

/-- Reverse the steps of a walk starting at `u`. -/
def reverseSteps (u : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (e, w) :: rest => reverseSteps w rest ++ [(e, u)]

end Multigraph

end Arboricity

public section

namespace Arboricity

namespace Multigraph

/-! ### Endpoint uniqueness for `Joins` -/

theorem Joins.eq_endpoints {G : Multigraph} {j a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : G.Joins j a₁ b₁) (h₂ : G.Joins j a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁] at h₂ <;> cases h₂ <;> simp

/-! ### Basic operations on walks -/

theorem IsWalk.mono {G : Multigraph} {F₁ F₂ : Set ℕ} (h : F₁ ⊆ F₂) {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F₁ u steps v) : G.IsWalk F₂ u steps v := by
  induction hw with
  | nil u => exact .nil u
  | cons he hj _ ih => exact .cons (h he) hj ih

theorem IsWalk.append {G : Multigraph} {F : Set ℕ} {u v w : ℕ}
    {s₁ s₂ : List (ℕ × ℕ)} (h₁ : G.IsWalk F u s₁ v) (h₂ : G.IsWalk F v s₂ w) :
    G.IsWalk F u (s₁ ++ s₂) w := by
  induction h₁ with
  | nil _ => exact h₂
  | cons he hj _ ih => exact .cons he hj (ih h₂)

theorem IsWalk.fst_mem {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    ∀ e ∈ steps.map Prod.fst, e ∈ F := by
  induction hw with
  | nil _ => simp
  | cons he _ _ ih =>
    intro e' he'
    simp only [List.map_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact he
    · exact ih e' he'

theorem IsWalk.fst_lt_m {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    ∀ e ∈ steps.map Prod.fst, e < G.m := by
  induction hw with
  | nil _ => simp
  | cons _ hj _ ih =>
    intro e' he'
    simp only [List.map_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact hj.lt_m
    · exact ih e' he'

theorem IsWalk.snd_lt_n {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    ∀ x ∈ steps.map Prod.snd, x < G.n := by
  induction hw with
  | nil _ => simp
  | cons _ hj _ ih =>
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hj.endpoints_lt hG).2.1
    · exact ih x hx

theorem IsWalk.reverse {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    G.IsWalk F v (reverseSteps u steps) u := by
  induction hw with
  | nil u => exact .nil u
  | cons he hj _ ih =>
    exact ih.append (.cons he hj.symm (.nil _))

theorem reverseSteps_map_fst (u : ℕ) (steps : List (ℕ × ℕ)) :
    (reverseSteps u steps).map Prod.fst = (steps.map Prod.fst).reverse := by
  induction steps generalizing u with
  | nil => simp [reverseSteps]
  | cons p rest ih =>
    simp [reverseSteps, ih p.2]

/-! ### Vertices and subwalks via `vertAt` -/

theorem vertAt_zero (u : ℕ) (steps : List (ℕ × ℕ)) : vertAt u steps 0 = u :=
  rfl

theorem vertAt_eq_getElem (u : ℕ) (steps : List (ℕ × ℕ)) {k : ℕ} (hk : k ≤ steps.length) :
    vertAt u steps k = (u :: steps.map Prod.snd)[k]'(by simp; omega) := by
  induction steps generalizing u k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; rfl
  | cons p rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [vertAt, List.map_cons, List.getElem_cons_succ]
      exact ih p.2 (by simpa using hk)

theorem vertAt_succ_eq_snd (u : ℕ) (steps : List (ℕ × ℕ)) {i : ℕ} (hi : i < steps.length) :
    vertAt u steps (i + 1) = steps[i].2 := by
  rw [vertAt_eq_getElem u steps (by omega)]
  simp

theorem IsWalk.vertAt_length {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    vertAt u steps steps.length = v := by
  induction hw with
  | nil u => rfl
  | cons _ _ _ ih => exact ih

theorem IsWalk.end_mem_snd {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) (hne : steps ≠ []) :
    v ∈ steps.map Prod.snd := by
  have hpos : 0 < steps.length := List.length_pos_of_ne_nil hne
  have hlt : steps.length - 1 < steps.length := by omega
  have hv : v = steps[steps.length - 1].2 := by
    have h1 := hw.vertAt_length
    have h2 := vertAt_succ_eq_snd u steps hlt
    have heq : steps.length - 1 + 1 = steps.length := by omega
    rw [heq] at h2
    exact h1.symm.trans h2
  rw [hv]
  exact List.mem_map.mpr ⟨steps[steps.length - 1], List.getElem_mem hlt, rfl⟩

theorem IsWalk.joins_at {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) {i : ℕ} (hi : i < steps.length) :
    G.Joins steps[i].1 (vertAt u steps i) (vertAt u steps (i + 1)) := by
  induction hw generalizing i with
  | nil _ => simp at hi
  | cons _ hj _ ih =>
    cases i with
    | zero => simpa [vertAt] using hj
    | succ i' => exact ih (by simpa using hi)

theorem IsWalk.take {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) {k : ℕ} (hk : k ≤ steps.length) :
    G.IsWalk F u (steps.take k) (vertAt u steps k) := by
  induction hw generalizing k with
  | nil u =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; exact .nil u
  | cons he hj _ ih =>
    cases k with
    | zero => exact .nil _
    | succ k' => exact .cons he hj (ih (by simpa using hk))

theorem IsWalk.drop {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) {k : ℕ} (hk : k ≤ steps.length) :
    G.IsWalk F (vertAt u steps k) (steps.drop k) v := by
  induction hw generalizing k with
  | nil u =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; exact .nil u
  | cons _ _ hrest ih =>
    cases k with
    | zero => exact .cons ‹_› ‹_› hrest
    | succ k' => exact ih (by simpa using hk)

theorem vertAt_drop (u : ℕ) (steps : List (ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ steps.length) :
    vertAt (vertAt u steps i) (steps.drop i) (j - i) = vertAt u steps j := by
  induction i generalizing u steps j with
  | zero => simp [vertAt]
  | succ i ih =>
    cases steps with
    | nil => simp at hj; omega
    | cons p rest =>
      cases j with
      | zero => omega
      | succ j =>
        simpa [vertAt] using ih p.2 rest (by omega) (by simpa using hj)

theorem IsWalk.subwalk {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ steps.length) :
    G.IsWalk F (vertAt u steps i) ((steps.drop i).take (j - i)) (vertAt u steps j) := by
  have hdrop := hw.drop (k := i) (by omega)
  have htake := hdrop.take (k := j - i) (by simp; omega)
  rwa [vertAt_drop u steps hij hj] at htake

/-! ### Paths -/

theorem IsPath.nil (G : Multigraph) (F : Set ℕ) (u : ℕ) : G.IsPath F u [] u :=
  ⟨.nil u, List.nodup_singleton u⟩

theorem IsPath.eq_nil_of_eq {G : Multigraph} {F : Set ℕ} {u : ℕ} {steps : List (ℕ × ℕ)}
    (hp : G.IsPath F u steps u) : steps = [] := by
  by_contra hne
  have hmem : u ∈ steps.map Prod.snd := hp.1.end_mem_snd hne
  exact (List.nodup_cons.mp hp.2).1 hmem

/-- Every path uses each edge at most once (Section 2). -/
theorem IsPath.edges_nodup {G : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hp : G.IsPath F u steps v) : (steps.map Prod.fst).Nodup := by
  suffices aux : ∀ i j (hi : i < steps.length) (hj : j < steps.length),
      i < j → steps[i].1 ≠ steps[j].1 by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    apply Fin.ext
    dsimp only
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux i j hi hj hlt heq
    · exact aux j i hj hi hlt heq.symm
  intro i j hi hj hlt heq
  have hji := hp.1.joins_at hi
  have hjj := hp.1.joins_at hj
  rw [heq] at hji
  have hend := hji.eq_endpoints hjj
  have hva : ∀ k (hk : k ≤ steps.length),
      vertAt u steps k = (u :: steps.map Prod.snd)[k]'(by simp; omega) :=
    fun k hk => vertAt_eq_getElem u steps hk
  rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [hva (i + 1) (by omega), hva (j + 1) (by omega)] at h2
    have := (hp.2.getElem_inj_iff).mp h2
    omega
  · rw [hva i (by omega), hva (j + 1) (by omega)] at h1
    have := (hp.2.getElem_inj_iff).mp h1
    omega

/-- Every walk from `u` to `v` contains a path from `u` to `v` using a subset of its edges. -/
theorem IsWalk.exists_isPath {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    ∃ psteps, G.IsPath F u psteps v ∧ psteps.map Prod.fst ⊆ steps.map Prod.fst := by
  suffices ∀ n, ∀ steps : List (ℕ × ℕ), steps.length = n → G.IsWalk F u steps v →
      ∃ psteps, G.IsPath F u psteps v ∧ psteps.map Prod.fst ⊆ steps.map Prod.fst by
    exact this steps.length steps rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro steps hlen hw
    by_cases hnd : (u :: steps.map Prod.snd).Nodup
    · exact ⟨steps, ⟨hw, hnd⟩, List.Subset.refl _⟩
    · have hdup : ∃ (i j : ℕ), i < j ∧ j ≤ steps.length ∧
          vertAt u steps i = vertAt u steps j := by
        by_contra hall
        push Not at hall
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        simp only [List.length_cons, List.length_map] at hi hj
        apply Fin.ext
        dsimp only
        by_contra hne
        by_cases hlt : i < j
        · exact hall i j hlt (by omega)
            ((vertAt_eq_getElem u steps (by omega)).trans
              (heq.trans (vertAt_eq_getElem u steps (by omega)).symm))
        · exact hall j i (by omega) (by omega)
            ((vertAt_eq_getElem u steps (by omega)).trans
              (heq.symm.trans (vertAt_eq_getElem u steps (by omega)).symm))
      obtain ⟨i, j, hij, hj, hveq⟩ := hdup
      let steps' := steps.take i ++ steps.drop j
      have hw1 : G.IsWalk F u (steps.take i) (vertAt u steps i) := hw.take (by omega)
      have hw2 : G.IsWalk F (vertAt u steps j) (steps.drop j) v := hw.drop hj
      rw [hveq] at hw1
      have hw' : G.IsWalk F u steps' v := hw1.append hw2
      have hlen' : steps'.length < n := by
        have : steps'.length = i + (steps.length - j) := by
          simp [steps', List.length_take, List.length_drop]; omega
        omega
      obtain ⟨psteps, hp, hsub⟩ := ih steps'.length hlen' steps' rfl hw'
      refine ⟨psteps, hp, fun e he => ?_⟩
      have he' := hsub he
      simp only [steps', List.map_append, List.mem_append] at he'
      rcases he' with h1 | h2
      · exact List.mem_map.mpr <| by
          obtain ⟨p, hp1, rfl⟩ := List.mem_map.mp h1
          exact ⟨p, List.mem_of_mem_take hp1, rfl⟩
      · exact List.mem_map.mpr <| by
          obtain ⟨p, hp2, rfl⟩ := List.mem_map.mp h2
          exact ⟨p, List.mem_of_mem_drop hp2, rfl⟩

/-! ### Properties of cycles -/

theorem IsCycle.ne_nil {G : Multigraph} {F : Set ℕ} {u : ℕ} {steps : List (ℕ × ℕ)}
    (hc : G.IsCycle F u steps) : steps ≠ [] := by
  intro hnil
  have h2 := hc.2.1
  simp [hnil] at h2

theorem IsCycle.length_ge_two {G : Multigraph} {F : Set ℕ} {u : ℕ} {steps : List (ℕ × ℕ)}
    (hc : G.IsCycle F u steps) : 2 ≤ steps.length := by
  have h1 := hc.2.1
  have h2 : (steps.map Prod.fst).toFinset.card ≤ (steps.map Prod.fst).length :=
    List.toFinset_card_le _
  simp only [List.length_map] at h2
  omega

theorem IsCycle.start_mem_snd {G : Multigraph} {F : Set ℕ} {u : ℕ} {steps : List (ℕ × ℕ)}
    (hc : G.IsCycle F u steps) : u ∈ steps.map Prod.snd :=
  hc.1.end_mem_snd hc.ne_nil

/-- Every cycle uses each edge at most once. -/
theorem IsCycle.edges_nodup {G : Multigraph} {F : Set ℕ} {u : ℕ} {steps : List (ℕ × ℕ)}
    (hc : G.IsCycle F u steps) : (steps.map Prod.fst).Nodup := by
  suffices aux : ∀ i j (hi : i < steps.length) (hj : j < steps.length),
      i < j → steps[i].1 ≠ steps[j].1 by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    apply Fin.ext
    dsimp only
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux i j hi hj hlt heq
    · exact aux j i hj hi hlt heq.symm
  intro i j hi hj hlt heq
  have hlen : 2 ≤ steps.length := hc.length_ge_two
  have hji := hc.1.joins_at hi
  have hjj := hc.1.joins_at hj
  rw [heq] at hji
  have hend := hji.eq_endpoints hjj
  -- Map `k ∈ {0, ..., steps.length - 1}` into indices of `steps.map Prod.snd`
  have hvert_inj : ∀ a b, a < steps.length → b < steps.length →
      vertAt u steps a = vertAt u steps b → a = b := by
    intro a b ha hb hab
    have hpos : ∀ k (hk : k < steps.length),
        vertAt u steps k =
          (steps.map Prod.snd)[if k = 0 then steps.length - 1 else k - 1]'(by
            simp only [List.length_map]; split_ifs <;> omega) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, List.getElem_map]
        have hlast := hc.1.vertAt_length
        have hsnd := vertAt_succ_eq_snd u steps (i := steps.length - 1) (by omega)
        have heq' : steps.length - 1 + 1 = steps.length := by omega
        rw [heq'] at hsnd
        exact hlast.symm.trans hsnd
      · simp only [hk0, ↓reduceIte, List.getElem_map]
        have hsnd := vertAt_succ_eq_snd u steps (i := k - 1) (by omega)
        have heq' : k - 1 + 1 = k := by omega
        rw [heq'] at hsnd
        exact hsnd
    rw [hpos a ha, hpos b hb] at hab
    have := (hc.2.2.getElem_inj_iff).mp hab
    split_ifs at this <;> omega
  by_cases hjlast : j + 1 < steps.length
  · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := hvert_inj (i + 1) (j + 1) (by omega) hjlast h2; omega
    · have := hvert_inj i (j + 1) hi hjlast h1; omega
  · have hjeq : j + 1 = steps.length := by omega
    have hvj1 : vertAt u steps (j + 1) = vertAt u steps 0 := by
      rw [hjeq, hc.1.vertAt_length]; rfl
    rw [hvj1] at hend
    rcases hend with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have := hvert_inj (i + 1) 0 (by omega) (by omega) h2; omega
    · have hi0 := hvert_inj i 0 hi (by omega) h1
      have hi1 := hvert_inj (i + 1) j (by omega) hj h2
      -- Now `i = 0`, `j = 1`, and `steps.length = 2`, so both edges are equal
      have hlen2 : steps.length = 2 := by omega
      have hfst : steps.map Prod.fst = [steps[0].1, steps[1].1] := by
        cases steps with
        | nil => simp at hlen2
        | cons a l =>
          cases l with
          | nil => simp at hlen2
          | cons b l' =>
            cases l' with
            | nil => simp
            | cons c l'' => simp at hlen2
      have h01 : steps[0].1 = steps[1].1 := by simpa [hi0, show j = 1 by omega] using heq
      have hcard := hc.2.1
      rw [hfst, h01] at hcard
      simp at hcard

/-- Rotate a cycle to start and end at any vertex `v` appearing on it. -/
theorem IsCycle.rotate {G : Multigraph} {F : Set ℕ} {u v : ℕ} {steps : List (ℕ × ℕ)}
    (hc : G.IsCycle F u steps) (hv : v ∈ steps.map Prod.snd) :
    ∃ steps', G.IsCycle F v steps' ∧
      (steps'.map Prod.fst).Perm (steps.map Prod.fst) ∧
      (steps'.map Prod.snd).Perm (steps.map Prod.snd) := by
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  simp only [List.length_map] at hi
  simp only [List.getElem_map] at hiv
  have hv_at : vertAt u steps (i + 1) = v := by
    rw [vertAt_succ_eq_snd u steps hi]; exact hiv
  let s₁ := steps.take (i + 1)
  let s₂ := steps.drop (i + 1)
  have hw1 : G.IsWalk F u s₁ v := hv_at ▸ hc.1.take (by omega)
  have hw2 : G.IsWalk F v s₂ u := hv_at ▸ hc.1.drop (by omega)
  have hperm : (s₂ ++ s₁).Perm steps := by
    have : s₁ ++ s₂ = steps := List.take_append_drop (i + 1) steps
    exact List.perm_append_comm.trans (this ▸ List.Perm.refl _)
  refine ⟨s₂ ++ s₁, ⟨hw2.append hw1, ?_, ?_⟩, hperm.map Prod.fst, hperm.map Prod.snd⟩
  · have hfs : ((s₂ ++ s₁).map Prod.fst).toFinset = (steps.map Prod.fst).toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact (hperm.map Prod.fst).mem_iff
    rw [hfs]; exact hc.2.1
  · exact ((hperm.map Prod.snd).nodup_iff).mpr hc.2.2

/-- Every vertex on a cycle meets at least two distinct edges of that cycle (used in Lemma 6.1). -/
theorem two_edges_at_vertex_of_isCycle {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hc : G.IsCycle F u steps) (hv : v ∈ steps.map Prod.snd) :
    ∃ e₁ ∈ steps.map Prod.fst, ∃ e₂ ∈ steps.map Prod.fst,
      e₁ ≠ e₂ ∧ G.IsMeeting {v} e₁ ∧ G.IsMeeting {v} e₂ := by
  obtain ⟨steps', hc', hpf, _⟩ := hc.rotate hv
  have hlen : 2 ≤ steps'.length := hc'.length_ge_two
  have hnd : (steps'.map Prod.fst).Nodup := hc'.edges_nodup
  have h0lt : 0 < steps'.length := by omega
  have hlastlt : steps'.length - 1 < steps'.length := by omega
  let e₁ := steps'[0].1
  let e₂ := steps'[steps'.length - 1].1
  have he₁_mem' : e₁ ∈ steps'.map Prod.fst :=
    List.mem_map.mpr ⟨steps'[0], List.getElem_mem h0lt, rfl⟩
  have he₂_mem' : e₂ ∈ steps'.map Prod.fst :=
    List.mem_map.mpr ⟨steps'[steps'.length - 1], List.getElem_mem hlastlt, rfl⟩
  have hne : e₁ ≠ e₂ := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨0, by simp; omega⟩ : Fin (steps'.map Prod.fst).length) =
        ⟨steps'.length - 1, by simp; omega⟩ :=
      hinj (by simpa [e₁, e₂] using heq)
    have := congrArg Fin.val hfin
    dsimp only at this
    omega
  have hj₁ : G.Joins e₁ v (vertAt v steps' 1) := hc'.1.joins_at h0lt
  have hj₂ : G.Joins e₂ (vertAt v steps' (steps'.length - 1)) v := by
    have h := hc'.1.joins_at hlastlt
    have heq : steps'.length - 1 + 1 = steps'.length := by omega
    rw [heq, hc'.1.vertAt_length] at h
    exact h
  refine ⟨e₁, hpf.subset he₁_mem', e₂, hpf.subset he₂_mem', hne, ?_, ?_⟩
  · exact (isMeeting_of_joins hj₁).mpr (Or.inl (Finset.mem_singleton_self v))
  · exact (isMeeting_of_joins hj₂).mpr (Or.inr (Finset.mem_singleton_self v))

/-! ### Lemma 2.1: Cycles from closed walks -/

/-- **Lemma 2.1** (edge-loopless form): if no edge of `F` is a loop in `G`, then every closed walk
in `F` with at least one edge and no repeated edge contains a cycle in `F`. -/
theorem lemma_2_1_of_no_loop {G : Multigraph} {F : Set ℕ}
    (hloop : ∀ j ∈ F, ∀ v, ¬ G.Joins j v v)
    {u : ℕ} {steps : List (ℕ × ℕ)}
    (hw : G.IsWalk F u steps u) (hne : steps ≠ []) (hnodup : (steps.map Prod.fst).Nodup) :
    ∃ v csteps, G.IsCycle F v csteps ∧ csteps.map Prod.fst ⊆ steps.map Prod.fst := by
  classical
  let P (ℓ : ℕ) : Prop :=
    ∃ v csteps, csteps.length = ℓ ∧ 0 < ℓ ∧ G.IsWalk F v csteps v ∧ csteps <:+: steps
  have hex : ∃ ℓ, P ℓ :=
    ⟨steps.length, u, steps, rfl, List.length_pos_of_ne_nil hne, hw, List.infix_refl steps⟩
  let ℓ := Nat.find hex
  obtain ⟨v, csteps, hlen, hpos, hcw, hinf⟩ := Nat.find_spec hex
  have hmin : ∀ m < ℓ, ¬ P m := fun m hm => Nat.find_min hex hm
  -- `csteps` has no repeated edges because it is a subwalk of `steps`.
  have hsublist : csteps.Sublist steps := hinf.sublist
  have hcnodup : (csteps.map Prod.fst).Nodup := hnodup.sublist (hsublist.map Prod.fst)
  -- Because no edge of `F` is a loop, `csteps` has at least two edges.
  have hge2 : 2 ≤ csteps.length := by
    by_contra hlt
    have h1 : csteps.length = 1 := by omega
    cases csteps with
    | nil => simp at h1
    | cons p rest =>
      cases rest with
      | nil =>
        cases hcw with
        | cons he hj hnil =>
          cases hnil
          exact hloop _ he v hj
      | cons _ _ => simp at h1
  have hcard : 2 ≤ (csteps.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hcnodup, List.length_map]
    exact hge2
  -- By minimality of `ℓ`, `csteps` repeats no vertex except its start and end.
  have hvnd : (csteps.map Prod.snd).Nodup := by
    by_contra hrep
    have hdup : ∃ (i j : ℕ) (hi : i < csteps.length) (hj : j < csteps.length),
        i < j ∧ csteps[i].2 = csteps[j].2 := by
      by_contra hall
      push Not at hall
      apply hrep
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at heq
      apply Fin.ext
      dsimp only
      by_contra hne'
      by_cases hlt' : i < j
      · exact hall i j hi hj hlt' heq
      · exact hall j i hj hi (by omega) heq.symm
    obtain ⟨i, j, hi, hj, hij, hveq⟩ := hdup
    let sub := (csteps.drop (i + 1)).take (j - i)
    have hvi : vertAt v csteps (i + 1) = csteps[i].2 := vertAt_succ_eq_snd v csteps hi
    have hvj : vertAt v csteps (j + 1) = csteps[j].2 := vertAt_succ_eq_snd v csteps hj
    have hsw : G.IsWalk F (csteps[i].2) sub (csteps[i].2) := by
      have h := hcw.subwalk (i := i + 1) (j := j + 1) (by omega) (by omega)
      have hsubeq : j + 1 - (i + 1) = j - i := by omega
      rw [hsubeq, hvi, hvj, ← hveq] at h
      exact h
    have hslen : sub.length = j - i := by
      simp [sub, List.length_take, List.length_drop]; omega
    have hsinf : sub <:+: steps := by
      have h1 : sub <:+: csteps := by
        refine ⟨csteps.take (i + 1), (csteps.drop (i + 1)).drop (j - i), ?_⟩
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      exact h1.trans hinf
    exact hmin (j - i) (by omega) ⟨csteps[i].2, sub, hslen, by omega, hsw, hsinf⟩
  exact ⟨v, csteps, ⟨hcw, hcard, hvnd⟩, (hsublist.map Prod.fst).subset⟩

/-- **Lemma 2.1** (Cycles from closed walks, Section 2).
In a loopless multigraph, every closed walk with at least one edge that uses each edge at most
once contains a cycle whose edges are among the walk's edges. -/
theorem lemma_2_1 {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {u : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps u) (hne : steps ≠ [])
    (hnodup : (steps.map Prod.fst).Nodup) :
    ∃ v csteps, G.IsCycle F v csteps ∧ csteps.map Prod.fst ⊆ steps.map Prod.fst :=
  lemma_2_1_of_no_loop (fun _ _ _ => hG.not_joins_self) hw hne hnodup

end Multigraph

end Arboricity
