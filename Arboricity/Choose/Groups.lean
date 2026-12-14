module

public import Arboricity.Choose.Defs
import Arboricity.Choose.TreeWalk
import Arboricity.Choose.DFS
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Lemmas 5.4 and 5.5 (groups of weight at least `1/3` and tree cover)

This file proves **Lemma 5.4** (Section 5.2) and **Lemma 5.5**
(Section 5.2):

* **Lemma 5.4**: For a duplicate-free vertex list `vs` with nonnegative weights `w`, the groups
  `formGroups w vs` are pairwise disjoint, each has weight at least `1/3`, and every interval
  `I <:+: vs` with `w(I) > 1` contains a whole group.
* **Lemma 5.5**: For `I : ChooseInput`, if `w(S) > cut_{F_i}(S)` then `S` contains `r` or a whole
  group of color `i`; each vertex belongs to at most `k` groups; there are at most `3W` groups per
  color and at most `3kW` groups in all, where `W = ∑_{v ∈ V} w(v)`.
-/

namespace Arboricity.Choose

/-! ### Helper lemmas on `formGroupsAux` and `formGroups` -/

/-- Final `(cur, s)` state after scanning a list `vs` in `formGroupsAux`. -/
private def formGroupsState (w : ℕ → ℚ) : List ℕ → List ℕ → ℚ → List ℕ × ℚ
  | [], cur, s => (cur, s)
  | v :: vs, cur, s =>
      let cur₁ := if w v ≥ 1 / 3 then [] else cur
      let s₁ := if w v ≥ 1 / 3 then 0 else s
      let cur₂ := cur₁ ++ [v]
      let s₂ := s₁ + w v
      if s₂ ≥ 1 / 3 then
        formGroupsState w vs [] 0
      else
        formGroupsState w vs cur₂ s₂

private lemma formGroupsAux_append (w : ℕ → ℚ) (l₁ l₂ : List ℕ) :
    ∀ cur s, formGroupsAux w (l₁ ++ l₂) cur s =
      formGroupsAux w l₁ cur s ++
        formGroupsAux w l₂ (formGroupsState w l₁ cur s).1 (formGroupsState w l₁ cur s).2 := by
  induction l₁ with
  | nil => intro cur s; rfl
  | cons v l₁ ih =>
      intro cur s
      simp only [List.cons_append, formGroupsAux, formGroupsState]
      split_ifs <;> simp [ih]

private lemma formGroupsState_inv (w : ℕ → ℚ) (l : List ℕ) (hl : ∀ v ∈ l, 0 ≤ w v) :
    ∀ cur s, s = (cur.map w).sum → 0 ≤ s → s < 1 / 3 →
      let st := formGroupsState w l cur s
      st.2 = (st.1.map w).sum ∧ 0 ≤ st.2 ∧ st.2 < 1 / 3 := by
  induction l with
  | nil =>
      intro cur s hs h0 hlt
      exact ⟨hs, h0, hlt⟩
  | cons v l ih =>
      intro cur s hs h0 hlt
      have hv0 : 0 ≤ w v := hl v (List.mem_cons_self ..)
      have hl' : ∀ u ∈ l, 0 ≤ w u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
      simp only [formGroupsState]
      by_cases hwv : w v ≥ 1 / 3
      · simp only [hwv, ↓reduceIte, zero_add]
        exact ih hl' [] 0 (by simp) le_rfl (by norm_num)
      · simp only [hwv, ↓reduceIte]
        by_cases hs2 : s + w v ≥ 1 / 3
        · simp only [hs2, ↓reduceIte]
          exact ih hl' [] 0 (by simp) le_rfl (by norm_num)
        · simp only [hs2, ↓reduceIte]
          refine ih hl' (cur ++ [v]) (s + w v) ?_ (by linarith) (by linarith)
          simp [hs]

private lemma formGroupsAux_flatten_sublist (w : ℕ → ℚ) (vs : List ℕ) :
    ∀ cur s, List.Sublist (formGroupsAux w vs cur s).flatten (cur ++ vs) := by
  induction vs with
  | nil => intro cur s; simp [formGroupsAux]
  | cons v vs ih =>
      intro cur s
      simp only [formGroupsAux]
      by_cases hwv : w v ≥ 1 / 3
      · simp only [hwv, ↓reduceIte, zero_add, List.nil_append, List.flatten_cons, List.cons_append]
        have h1 : List.Sublist (v :: (formGroupsAux w vs [] 0).flatten) (v :: vs) :=
          List.Sublist.cons_cons v (by simpa using ih [] 0)
        have h2 : List.Sublist (v :: vs) (cur ++ v :: vs) := List.sublist_append_right cur (v :: vs)
        exact h1.trans h2
      · simp only [hwv, ↓reduceIte]
        by_cases hs2 : s + w v ≥ 1 / 3
        · simp only [hs2, ↓reduceIte, List.flatten_cons]
          have h1 : List.Sublist (formGroupsAux w vs [] 0).flatten vs := by simpa using ih [] 0
          have h2 : List.Sublist ((cur ++ [v]) ++ (formGroupsAux w vs [] 0).flatten)
              ((cur ++ [v]) ++ vs) := List.Sublist.append (List.Sublist.refl _) h1
          simpa [List.append_assoc] using h2
        · simp only [hs2, ↓reduceIte]
          simpa [List.append_assoc] using ih (cur ++ [v]) (s + w v)

private lemma formGroupsAux_nonempty_and_weight (w : ℕ → ℚ) (vs : List ℕ) :
    ∀ cur s, s = (cur.map w).sum →
      ∀ C ∈ formGroupsAux w vs cur s, C ≠ [] ∧ 1 / 3 ≤ (C.map w).sum := by
  induction vs with
  | nil => intro cur s _ C hC; simp [formGroupsAux] at hC
  | cons v vs ih =>
      intro cur s hs C hC
      simp only [formGroupsAux] at hC
      by_cases hwv : w v ≥ 1 / 3
      · simp only [hwv, ↓reduceIte, zero_add, List.nil_append, List.mem_cons] at hC
        rcases hC with rfl | hC'
        · exact ⟨List.cons_ne_nil _ _, by simpa using hwv⟩
        · exact ih [] 0 (by simp) C hC'
      · simp only [hwv, ↓reduceIte] at hC
        by_cases hs2 : s + w v ≥ 1 / 3
        · simp only [hs2, ↓reduceIte, List.mem_cons] at hC
          rcases hC with rfl | hC'
          · exact ⟨by simp, by simpa [hs] using hs2⟩
          · exact ih [] 0 (by simp) C hC'
        · simp only [hs2, ↓reduceIte] at hC
          exact ih (cur ++ [v]) (s + w v) (by simp [hs]) C hC

/-- When every vertex in `J` has weight `< 1/3` and `s₀ + w(J) ≥ 1/3`, the first group finishing
in `J` uses a nonempty prefix `J₁` of `J` with `s₀ + w(J₁) < 2/3` (the proof of Lemma 5.4). -/
private lemma formGroupsAux_first_finish (w : ℕ → ℚ) (J l₂ : List ℕ) :
    ∀ cur₀ s₀,
      (∀ v ∈ J, w v < 1 / 3) →
      s₀ = (cur₀.map w).sum →
      s₀ < 1 / 3 →
      1 / 3 ≤ s₀ + (J.map w).sum →
      ∃ J₁ J₂, J = J₁ ++ J₂ ∧ J₁ ≠ [] ∧
        formGroupsAux w (J ++ l₂) cur₀ s₀ = (cur₀ ++ J₁) :: formGroupsAux w (J₂ ++ l₂) [] 0 ∧
        s₀ + (J₁.map w).sum < 2 / 3 := by
  induction J with
  | nil =>
      intro cur₀ s₀ _ _ hlt hge
      simp at hge
      linarith
  | cons v J ih =>
      intro cur₀ s₀ hsmall hs₀ hlt hge
      have hv_lt : w v < 1 / 3 := hsmall v (List.mem_cons_self ..)
      have hnot_ge : ¬ (w v ≥ 1 / 3) := by linarith
      simp only [List.cons_append, formGroupsAux, hnot_ge, ↓reduceIte]
      by_cases hs2 : s₀ + w v ≥ 1 / 3
      · simp only [hs2, ↓reduceIte]
        refine ⟨[v], J, rfl, List.cons_ne_nil _ _, rfl, ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
      · simp only [hs2, ↓reduceIte]
        have hge' : 1 / 3 ≤ (s₀ + w v) + (J.map w).sum := by
          simp only [List.map_cons, List.sum_cons] at hge
          linarith
        obtain ⟨J₁', J₂, hJeq, _, hform, hlt'⟩ :=
          ih (cur₀ ++ [v]) (s₀ + w v) (fun u hu => hsmall u (List.mem_cons_of_mem _ hu))
            (by simp [hs₀]) (by linarith) hge'
        refine ⟨v :: J₁', J₂, by simp [hJeq], List.cons_ne_nil _ _, ?_, ?_⟩
        · simpa [List.append_assoc] using hform
        · simp only [List.map_cons, List.sum_cons]
          linarith

private lemma formGroupsAux_exists_in_interval (w : ℕ → ℚ) (I l₂ : List ℕ)
    (cur₀ : List ℕ) (s₀ : ℚ)
    (hI_nonneg : ∀ v ∈ I, 0 ≤ w v) (hs₀_nonneg : 0 ≤ s₀) (hs₀_lt : s₀ < 1 / 3)
    (hs₀_eq : s₀ = (cur₀.map w).sum) (hI_gt : 1 < (I.map w).sum) :
    ∃ C ∈ formGroupsAux w (I ++ l₂) cur₀ s₀, C <:+: I := by
  by_cases hbig : ∃ v ∈ I, 1 / 3 ≤ w v
  · obtain ⟨v, hvI, hwv⟩ := hbig
    obtain ⟨I₁, I₂, rfl⟩ := List.append_of_mem hvI
    rw [List.append_assoc, formGroupsAux_append]
    have hstep : formGroupsAux w ((v :: I₂) ++ l₂)
        (formGroupsState w I₁ cur₀ s₀).1 (formGroupsState w I₁ cur₀ s₀).2 =
        [v] :: formGroupsAux w (I₂ ++ l₂) [] 0 := by
      simp only [List.cons_append, formGroupsAux, show w v ≥ 1 / 3 from hwv, ↓reduceIte,
        zero_add, List.nil_append]
    rw [hstep]
    refine ⟨[v], List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
    exact ⟨I₁, I₂, by simp⟩
  · push Not at hbig
    have hge1 : 1 / 3 ≤ s₀ + (I.map w).sum := by linarith
    obtain ⟨I₁, I₂, hIeq, _, hform1, hlt1⟩ :=
      formGroupsAux_first_finish w I l₂ cur₀ s₀ hbig hs₀_eq hs₀_lt hge1
    have hI1_lt : (I₁.map w).sum < 2 / 3 := by linarith
    have hI_sum : (I.map w).sum = (I₁.map w).sum + (I₂.map w).sum := by
      rw [hIeq, List.map_append, List.sum_append]
    have hI2_ge : 1 / 3 ≤ (0 : ℚ) + (I₂.map w).sum := by linarith
    have hI2_small : ∀ v ∈ I₂, w v < 1 / 3 := fun v hv =>
      hbig v (hIeq ▸ List.mem_append_right I₁ hv)
    obtain ⟨I₂₁, I₂₂, hI2eq, _, hform2, _⟩ :=
      formGroupsAux_first_finish w I₂ l₂ [] 0 hI2_small (by simp) (by norm_num) hI2_ge
    rw [hform1, hform2]
    refine ⟨I₂₁, List.mem_cons_of_mem _ (by simp), ?_⟩
    exact ⟨I₁, I₂₂, by rw [hIeq, hI2eq, List.append_assoc]⟩

private lemma nodup_flatten_pairwise_disjoint {gs : List (List ℕ)} (h : gs.flatten.Nodup) :
    gs.Pairwise fun C₁ C₂ => Disjoint C₁.toFinset C₂.toFinset := by
  induction gs with
  | nil => simp
  | cons C gs ih =>
      rw [List.flatten_cons, List.nodup_append] at h
      rw [List.pairwise_cons]
      refine ⟨fun C' hC' => ?_, ih h.2.1⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact h.2.2 x (List.mem_toFinset.mp hx1) x
        (List.mem_flatten.mpr ⟨C', hC', List.mem_toFinset.mp hx2⟩) rfl

private lemma list_sum_sublist_le {w : ℕ → ℚ} {l₁ l₂ : List ℕ}
    (hsub : List.Sublist l₁ l₂) (hnn : ∀ v ∈ l₂, 0 ≤ w v) :
    (l₁.map w).sum ≤ (l₂.map w).sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : 0 ≤ w a := hnn a (List.mem_cons_self ..)
      have hrest := ih (fun v hv => hnn v (List.mem_cons_of_mem _ hv))
      linarith
  | cons_cons a _ ih =>
      simp only [List.map_cons, List.sum_cons]
      have hrest := ih (fun v hv => hnn v (List.mem_cons_of_mem _ hv))
      linarith

/-! ### Lemma 5.4 (Groups of weight at least `1/3`) -/

/-- **Lemma 5.4** (Section 5.2):
For any duplicate-free list of vertices `vs` with nonnegative weights `w`:
1. The groups `formGroups w vs` are pairwise disjoint, and each is duplicate-free and nonempty.
2. Each group weighs at least `1/3`.
3. Every interval `I <:+: vs` with `w(I) > 1` contains a whole group `C ∈ formGroups w vs`
   (with `C <:+: I`, hence `C.toFinset ⊆ I.toFinset`). -/
public theorem lemma_5_4 (w : ℕ → ℚ) {vs : List ℕ} (hnd : vs.Nodup)
    (hnn : ∀ v ∈ vs, 0 ≤ w v) :
    ((formGroups w vs).Pairwise fun C₁ C₂ => Disjoint C₁.toFinset C₂.toFinset) ∧
    (∀ C ∈ formGroups w vs, C ≠ [] ∧ C.Nodup ∧ 1 / 3 ≤ weightSum w C.toFinset) ∧
    (∀ I : List ℕ, I <:+: vs → 1 < weightSum w I.toFinset →
      ∃ C ∈ formGroups w vs, C <:+: I ∧ C.toFinset ⊆ I.toFinset) := by
  have hsub : List.Sublist (formGroups w vs).flatten vs := by
    simpa [formGroups] using formGroupsAux_flatten_sublist w vs [] 0
  have hflat_nd : (formGroups w vs).flatten.Nodup := hnd.sublist hsub
  refine ⟨nodup_flatten_pairwise_disjoint hflat_nd, ?_, ?_⟩
  · intro C hC
    obtain ⟨hne, hge⟩ := formGroupsAux_nonempty_and_weight w vs [] 0 (by simp) C hC
    have hC_nd : C.Nodup := by
      have hsubC : List.Sublist C (formGroups w vs).flatten := by
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hC
        rw [hl, List.flatten_append, List.flatten_cons]
        exact (List.sublist_append_left C _).trans (List.sublist_append_right _ _)
      exact hflat_nd.sublist hsubC
    refine ⟨hne, hC_nd, ?_⟩
    unfold weightSum
    rwa [List.sum_toFinset _ hC_nd]
  · intro I hI hIwt
    obtain ⟨l₁, l₂, hl⟩ := hI
    have hI_nd : I.Nodup := hnd.sublist (by rw [← hl]; exact ⟨l₁, l₂, rfl⟩ : I <:+: vs).sublist
    have hI_sum : 1 < (I.map w).sum := by
      unfold weightSum at hIwt
      rwa [List.sum_toFinset _ hI_nd] at hIwt
    have hl1_nn : ∀ v ∈ l₁, 0 ≤ w v := fun v hv => hnn v (hl ▸ List.mem_append_left l₂ (List.mem_append_left I hv))
    have hI_nn : ∀ v ∈ I, 0 ≤ w v := fun v hv => hnn v (hl ▸ List.mem_append_left l₂ (List.mem_append_right l₁ hv))
    obtain ⟨hs_eq, hs_nn, hs_lt⟩ := formGroupsState_inv w l₁ hl1_nn [] 0 (by simp) le_rfl (by norm_num)
    obtain ⟨C, hC_mem, hC_inf⟩ :=
      formGroupsAux_exists_in_interval w I l₂
        (formGroupsState w l₁ [] 0).1 (formGroupsState w l₁ [] 0).2
        hI_nn hs_nn hs_lt hs_eq hI_sum
    have hC_in_all : C ∈ formGroups w vs := by
      unfold formGroups
      rw [← hl, List.append_assoc, formGroupsAux_append]
      exact List.mem_append_right _ hC_mem
    refine ⟨C, hC_in_all, hC_inf, fun x hx => ?_⟩
    exact List.mem_toFinset.mpr (hC_inf.subset (List.mem_toFinset.mp hx))

/-! ### Helper lemmas for Lemma 5.5 and Lemma 5.6 -/

private lemma groupCount_le_one_of_pairwise_disjoint {gs : List (List ℕ)}
    (hpair : gs.Pairwise fun C₁ C₂ => Disjoint C₁.toFinset C₂.toFinset) (v : ℕ) :
    groupCount gs v ≤ 1 := by
  induction gs with
  | nil => simp [groupCount]
  | cons C gs ih =>
      rw [List.pairwise_cons] at hpair
      simp only [groupCount, List.countP_cons]
      by_cases hv : v ∈ C
      · have hnone : ∀ C' ∈ gs, v ∉ C' := fun C' hC' hv' =>
          Finset.disjoint_left.mp (hpair.1 C' hC') (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hv')
        have hzero : gs.countP (fun C' => decide (v ∈ C')) = 0 := by
          rw [List.countP_eq_zero]
          intro C' hC'
          simp [hnone C' hC']
        simp [hv, hzero]
      · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hpair.2

private lemma countP_flatMap {α β : Type*} (l : List α) (f : α → List β) (P : β → Bool) :
    (l.flatMap f).countP P = (l.map fun a => (f a).countP P).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.countP_append, ih]

public lemma allGroups_props (I : ChooseInput) {C : List ℕ} (hC : C ∈ allGroups I) :
    C ≠ [] ∧ C.Nodup ∧ 1 / 3 ≤ weightSum I.w C.toFinset ∧ ∀ v ∈ C, v < I.G.n ∧ v ≠ I.r := by
  unfold allGroups at hC
  rw [List.mem_flatMap] at hC
  obtain ⟨i, hi_mem, hC_col⟩ := hC
  rw [List.mem_map] at hi_mem
  obtain ⟨idx, hidx, rfl⟩ := hi_mem
  rw [List.mem_range] at hidx
  have htree := I.is_tree (idx + 1) (by omega) (by omega)
  have hnd := dfsOrder_tail_nodup I.valid htree I.root_lt
  have hnn : ∀ v ∈ (dfsOrder I.G (I.F (idx + 1)) I.r).tail, 0 ≤ I.w v := fun v hv =>
    I.weight_nonneg v ((mem_dfsOrder_tail_iff I.valid htree I.root_lt v).mp hv).1
  have h54 := lemma_5_4 I.w hnd hnn
  obtain ⟨hne, hC_nd, hwt⟩ := h54.2.1 C hC_col
  have hsub : List.Sublist (colorGroups I (idx + 1)).flatten (dfsOrder I.G (I.F (idx + 1)) I.r).tail := by
    simpa [colorGroups, formGroups] using formGroupsAux_flatten_sublist I.w _ [] 0
  refine ⟨hne, hC_nd, hwt, fun v hv => ?_⟩
  have hv_flat : v ∈ (colorGroups I (idx + 1)).flatten := List.mem_flatten.mpr ⟨C, hC_col, hv⟩
  exact (mem_dfsOrder_tail_iff I.valid htree I.root_lt v).mp (hsub.subset hv_flat)

/-! ### Lemma 5.5 (Tree cover) -/

/-- **Lemma 5.5, part 1** (Section 5.2):
If `w(S) > cut_{F_i}(S)` for a color `1 ≤ i ≤ k`, then `S` contains `r` or a whole group of color
`i`. -/
public theorem lemma_5_5_cover (I : ChooseInput) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ I.k)
    {S : Finset ℕ} (hS : S ⊆ Finset.range I.G.n)
    (hcut : (cut I.G (I.F i) S : ℚ) < weightSum I.w S) :
    I.r ∈ S ∨ ∃ C ∈ colorGroups I i, C.toFinset ⊆ S := by
  by_cases hrS : I.r ∈ S
  · exact Or.inl hrS
  · right
    have htree := I.is_tree i hi1 hik
    obtain ⟨J, hJ_inf, hJ_sub, hJ_wt⟩ := lemma_5_3 I.valid htree I.root_lt I.w hS hrS hcut
    have hnd := dfsOrder_tail_nodup I.valid htree I.root_lt
    have hnn : ∀ v ∈ (dfsOrder I.G (I.F i) I.r).tail, 0 ≤ I.w v := fun v hv =>
      I.weight_nonneg v ((mem_dfsOrder_tail_iff I.valid htree I.root_lt v).mp hv).1
    obtain ⟨C, hC_mem, _, hC_sub⟩ := (lemma_5_4 I.w hnd hnn).2.2 J hJ_inf hJ_wt
    exact ⟨C, hC_mem, hC_sub.trans hJ_sub⟩

/-- **Lemma 5.5, part 2** (Section 5.2):
Each vertex belongs to at most `k` groups in `allGroups I`. -/
public theorem lemma_5_5_vertex_count (I : ChooseInput) (v : ℕ) :
    groupCount (allGroups I) v ≤ I.k := by
  unfold groupCount allGroups
  rw [countP_flatMap]
  have hle : (((List.range I.k).map (· + 1)).map fun i => groupCount (colorGroups I i) v).sum ≤
      ((List.range I.k).map (· + 1)).length := by
    have hgen : ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ I.k) →
        (l.map fun i => groupCount (colorGroups I i) v).sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons i l ih =>
          obtain ⟨hi1, hik⟩ := hl i (List.mem_cons_self ..)
          have htree := I.is_tree i hi1 hik
          have hnd := dfsOrder_tail_nodup I.valid htree I.root_lt
          have hnn : ∀ u ∈ (dfsOrder I.G (I.F i) I.r).tail, 0 ≤ I.w u := fun u hu =>
            I.weight_nonneg u ((mem_dfsOrder_tail_iff I.valid htree I.root_lt u).mp hu).1
          have h1 : groupCount (colorGroups I i) v ≤ 1 :=
            groupCount_le_one_of_pairwise_disjoint (lemma_5_4 I.w hnd hnn).1 v
          have h2 := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    refine hgen _ fun i hi => ?_
    rw [List.mem_map] at hi
    obtain ⟨idx, hidx, rfl⟩ := hi
    rw [List.mem_range] at hidx
    omega
  simpa [groupCount] using hle

/-- **Lemma 5.5, part 3** (Section 5.2):
There are at most `3W` groups in each color `1 ≤ i ≤ k`, where `W = ∑_{v ∈ V} w(v)`. -/
public theorem lemma_5_5_color_card (I : ChooseInput) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ I.k) :
    ((colorGroups I i).length : ℚ) ≤ 3 * I.totalWeight := by
  have htree := I.is_tree i hi1 hik
  have hnd := dfsOrder_tail_nodup I.valid htree I.root_lt
  have hnn_tail : ∀ v ∈ (dfsOrder I.G (I.F i) I.r).tail, 0 ≤ I.w v := fun v hv =>
    I.weight_nonneg v ((mem_dfsOrder_tail_iff I.valid htree I.root_lt v).mp hv).1
  have hsub : List.Sublist (colorGroups I i).flatten (dfsOrder I.G (I.F i) I.r).tail := by
    simpa [colorGroups, formGroups] using formGroupsAux_flatten_sublist I.w _ [] 0
  have hwt_each : ∀ C ∈ colorGroups I i, (1 / 3 : ℚ) ≤ (C.map I.w).sum := fun C hC =>
    (formGroupsAux_nonempty_and_weight I.w _ [] 0 (by simp) C hC).2
  have hsum_lower : ((colorGroups I i).length : ℚ) * (1 / 3) ≤
      ((colorGroups I i).flatten.map I.w).sum := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    clear hsub hnd hnn_tail htree hi1 hik
    generalize colorGroups I i = gs at hwt_each ⊢
    induction gs with
    | nil => simp
    | cons C gs ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
          Function.comp_apply]
        have h1 : (1 / 3 : ℚ) ≤ (C.map I.w).sum := hwt_each C (List.mem_cons_self ..)
        have h2 := ih (fun C' hC' => hwt_each C' (List.mem_cons_of_mem _ hC'))
        linarith
  have hsum_upper : ((colorGroups I i).flatten.map I.w).sum ≤ I.totalWeight := by
    have h1 := list_sum_sublist_le hsub hnn_tail
    have h2 : ((dfsOrder I.G (I.F i) I.r).tail.map I.w).sum ≤ I.totalWeight := by
      rw [← List.sum_toFinset _ hnd]
      unfold ChooseInput.totalWeight weightSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v hv _ => I.weight_nonneg v (Finset.mem_range.mp hv))
      intro v hv
      rw [Finset.mem_range]
      exact ((mem_dfsOrder_tail_iff I.valid htree I.root_lt v).mp (List.mem_toFinset.mp hv)).1
    linarith
  linarith

/-- **Lemma 5.5, part 4** (Section 5.2):
There are at most `3kW` groups in all across all `k` colors. -/
public theorem lemma_5_5_all_card (I : ChooseInput) :
    ((allGroups I).length : ℚ) ≤ 3 * (I.k : ℚ) * I.totalWeight := by
  unfold allGroups
  rw [List.length_flatMap]
  have hgen : ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ I.k) →
      (((l.map fun i => (colorGroups I i).length).sum : ℕ) : ℚ) ≤
        (l.length : ℚ) * (3 * I.totalWeight) := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
        obtain ⟨hi1, hik⟩ := hl i (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := lemma_5_5_color_card I hi1 hik
        have h2 := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
        linarith
  have h := hgen ((List.range I.k).map (· + 1)) fun i hi => by
    rw [List.mem_map] at hi
    obtain ⟨idx, hidx, rfl⟩ := hi
    rw [List.mem_range] at hidx
    omega
  simp only [List.length_map, List.length_range] at h
  linarith

/-- **Lemma 5.5** (Section 5.2), combined statement. -/
public theorem lemma_5_5 (I : ChooseInput) :
    (∀ i, 1 ≤ i → i ≤ I.k → ∀ S ⊆ Finset.range I.G.n,
      (cut I.G (I.F i) S : ℚ) < weightSum I.w S →
      I.r ∈ S ∨ ∃ C ∈ colorGroups I i, C.toFinset ⊆ S) ∧
    (∀ v, groupCount (allGroups I) v ≤ I.k) ∧
    (∀ i, 1 ≤ i → i ≤ I.k → ((colorGroups I i).length : ℚ) ≤ 3 * I.totalWeight) ∧
    (((allGroups I).length : ℚ) ≤ 3 * (I.k : ℚ) * I.totalWeight) :=
  ⟨fun _ hi1 hik _ hS hcut => lemma_5_5_cover I hi1 hik hS hcut,
   lemma_5_5_vertex_count I,
   fun _ hi1 hik => lemma_5_5_color_card I hi1 hik,
   lemma_5_5_all_card I⟩

end Arboricity.Choose
