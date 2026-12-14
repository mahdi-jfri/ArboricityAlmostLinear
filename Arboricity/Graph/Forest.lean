module

public import Arboricity.Graph.Walks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Forests, connectivity, edge counts, and Lemma 2.2

This file proves the basic facts on forests from Section 2 of the paper and **Lemma 2.2** (Spanning
trees in a tight set):

* subsets of forests are forests (`IsForest.mono`); edge sets with at most one edge in `G` are
  forests (`isForest_of_subsingleton`, `isForest_of_m_le_one`);
* a vertex meeting at most one edge of `F` lies on no cycle in `F`
  (`not_mem_cycle_of_at_most_one_meeting`, `isForest_insert_of_not_meeting`, used in Lemma 6.1);
* reachability (`ReachableIn`), connectivity on a vertex set (`IsConnectedOn`), spanning trees
  (`IsSpanningTree`), and connected components (`compOf`, `components`);
* edge count of a forest inside a vertex set `S`: `|E(F[S])| + c(F[S]) = |S|`
  (`card_edgesIn_add_card_components`), hence `|E(F[S])| ≤ |S| - 1` for nonempty `S` with equality
  exactly when `F` connects `S` (`card_edgesIn_le`, `card_edgesIn_eq_iff_isConnectedOn`);
* a partial coloring with `k` colors has at most `k(|S| - 1)` colored edges inside any nonempty `S`
  (`coloredInside_le`);
* **Lemma 2.2** (`lemma_2_2`): in a tight set `S`, each color `1, …, k` forms a spanning tree of
  `S` with `|S| - 1` edges.
-/

@[expose] public section

namespace Arboricity

namespace Multigraph

/-- `u` and `v` are joined by a walk in `G` using only edges of `F`. -/
def ReachableIn (G : Multigraph) (F : Set ℕ) (u v : ℕ) : Prop :=
  ∃ steps, G.IsWalk F u steps v

/-- The edges of `F` with both endpoints in `S` connect the nonempty vertex set `S` (i.e. `F[S]`
is connected). -/
def IsConnectedOn (G : Multigraph) (F : Set ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, G.ReachableIn (F ∩ G.edgesInside S) u v

/-- The edges of `F` with both endpoints in `S` form a spanning tree of `S`: a connected forest
on `S` (Section 2). -/
def IsSpanningTree (G : Multigraph) (F : Set ℕ) (S : Finset ℕ) : Prop :=
  G.IsForest (F ∩ G.edgesInside S) ∧ G.IsConnectedOn F S

/-- The finite set of edge numbers of `G` in `F` with both endpoints in `S`. -/
noncomputable def edgesIn (G : Multigraph) (F : Set ℕ) (S : Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun j => j ∈ F ∧ G.IsInside S j) (Classical.decPred _) (Finset.range G.m)

/-- The connected component of `u` inside `S` using edges of `F` inside `S`. -/
noncomputable def compOf (G : Multigraph) (F : Set ℕ) (S : Finset ℕ) (u : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun v => G.ReachableIn (F ∩ G.edgesInside S) u v) (Classical.decPred _) S

/-- The set of connected components of `F[S]`. -/
noncomputable def components (G : Multigraph) (F : Set ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.image (G.compOf F S)

end Multigraph

end Arboricity

public section

namespace Arboricity

namespace Multigraph

/-! ### Basic properties of forests -/

/-- Every subset of a forest is a forest. -/
theorem IsForest.mono {G : Multigraph} {F₁ F₂ : Set ℕ} (h : F₁ ⊆ F₂) (hF : G.IsForest F₂) :
    G.IsForest F₁ :=
  fun u steps hc => hF u steps ⟨hc.1.mono h, hc.2⟩

/-- An edge set with at most one edge is a forest. -/
theorem isForest_of_subsingleton {G : Multigraph} {F : Set ℕ} (hF : F.Subsingleton) :
    G.IsForest F := by
  intro u steps hc
  have hsub : ∀ e ∈ (steps.map Prod.fst).toFinset, e ∈ F := fun e he =>
    hc.1.fst_mem e (List.mem_toFinset.mp he)
  have hcard : (steps.map Prod.fst).toFinset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hF (hsub a ha) (hsub b hb)
  have h2 := hc.2.1
  omega

/-- The empty edge set is a forest. -/
theorem isForest_empty (G : Multigraph) : G.IsForest ∅ :=
  isForest_of_subsingleton Set.subsingleton_empty

/-- A single edge is a forest. -/
theorem isForest_singleton (G : Multigraph) (e : ℕ) : G.IsForest {e} :=
  isForest_of_subsingleton Set.subsingleton_singleton

/-- Any multigraph with at most one edge is a forest. -/
theorem isForest_of_m_le_one {G : Multigraph} (hm : G.m ≤ 1) (F : Set ℕ) : G.IsForest F := by
  intro u steps hc
  have hcard : (steps.map Prod.fst).toFinset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := hc.1.fst_lt_m a (List.mem_toFinset.mp ha)
    have hb' := hc.1.fst_lt_m b (List.mem_toFinset.mp hb)
    omega
  have h2 := hc.2.1
  omega

/-- If `F` has at most one edge in `G` (with index `< G.m`), then `F` is a forest. -/
theorem isForest_of_at_most_one_edge {G : Multigraph} {F : Set ℕ}
    (hF : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ < G.m → e₂ < G.m → e₁ = e₂) : G.IsForest F := by
  intro u steps hc
  have hcard : (steps.map Prod.fst).toFinset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hF a (hc.1.fst_mem a (List.mem_toFinset.mp ha))
      b (hc.1.fst_mem b (List.mem_toFinset.mp hb))
      (hc.1.fst_lt_m a (List.mem_toFinset.mp ha))
      (hc.1.fst_lt_m b (List.mem_toFinset.mp hb))
  have h2 := hc.2.1
  omega

/-- A vertex meeting at most one edge of `F` lies on no cycle in `F` (used in Lemma 6.1). -/
theorem not_mem_cycle_of_at_most_one_meeting {G : Multigraph} {F : Set ℕ} {v : ℕ}
    (hv : ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.IsMeeting {v} e₁ → G.IsMeeting {v} e₂ → e₁ = e₂)
    {u : ℕ} {steps : List (ℕ × ℕ)} (hc : G.IsCycle F u steps) :
    v ∉ steps.map Prod.snd := by
  intro hmem
  obtain ⟨e₁, he₁, e₂, he₂, hne, hm₁, hm₂⟩ := two_edges_at_vertex_of_isCycle hc hmem
  exact hne (hv e₁ (hc.1.fst_mem e₁ he₁) e₂ (hc.1.fst_mem e₂ he₂) hm₁ hm₂)

/-- Adding an edge at a vertex `v` that meets no edge of a forest `F` keeps `F` a forest
(used in Lemma 6.1). -/
theorem isForest_insert_of_not_meeting {G : Multigraph} {F : Set ℕ} {v e : ℕ}
    (hF : G.IsForest F) (he : G.IsMeeting {v} e) (hnone : ∀ j ∈ F, ¬ G.IsMeeting {v} j) :
    G.IsForest (insert e F) := by
  intro u steps hc
  have hatmost : ∀ e₁ ∈ insert e F, ∀ e₂ ∈ insert e F,
      G.IsMeeting {v} e₁ → G.IsMeeting {v} e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hm₁ hm₂
    rcases he₁ with rfl | he₁
    · rcases he₂ with rfl | he₂
      · rfl
      · exact absurd hm₂ (hnone e₂ he₂)
    · exact absurd hm₁ (hnone e₁ he₁)
  have hvnot : v ∉ steps.map Prod.snd := not_mem_cycle_of_at_most_one_meeting hatmost hc
  have henot : e ∉ steps.map Prod.fst := by
    intro hemem
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hemem
    simp only [List.length_map] at hi
    simp only [List.getElem_map] at hei
    have hj := hc.1.joins_at hi
    rw [hei] at hj
    have hv_or := (isMeeting_of_joins hj).mp he
    simp only [Finset.mem_singleton] at hv_or
    rcases hv_or with h1 | h2
    · by_cases hi0 : i = 0
      · subst hi0
        have hu : u = v := h1
        exact hvnot (hu ▸ hc.start_mem_snd)
      · have hprev : vertAt u steps i = steps[i - 1].2 := by
          have := vertAt_succ_eq_snd u steps (i := i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          rwa [heq] at this
        have hvm : v ∈ steps.map Prod.snd := by
          rw [← h1, hprev]
          exact List.mem_map.mpr ⟨steps[i - 1], List.getElem_mem (by omega), rfl⟩
        exact hvnot hvm
    · have hnext : vertAt u steps (i + 1) = steps[i].2 := vertAt_succ_eq_snd u steps hi
      have hvm : v ∈ steps.map Prod.snd := by
        rw [← h2, hnext]
        exact List.mem_map.mpr ⟨steps[i], List.getElem_mem hi, rfl⟩
      exact hvnot hvm
  have hwalkF : G.IsWalk F u steps u := by
    have aux : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
        G.IsWalk (insert e F) a st b → e ∉ st.map Prod.fst → G.IsWalk F a st b := by
      intro a b st hw hnot
      induction hw with
      | nil a => exact .nil a
      | cons hmem hj _ ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnot
        rcases hmem with rfl | hmemF
        · exact absurd rfl hnot.1
        · exact .cons hmemF hj (ih hnot.2)
    exact aux hc.1 henot
  exact hF u steps ⟨hwalkF, hc.2⟩

/-! ### Reachability and connected components -/

theorem ReachableIn.refl {G : Multigraph} {F : Set ℕ} (u : ℕ) : G.ReachableIn F u u :=
  ⟨[], .nil u⟩

theorem ReachableIn.symm {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    (h : G.ReachableIn F u v) : G.ReachableIn F v u := by
  obtain ⟨steps, hw⟩ := h
  exact ⟨reverseSteps u steps, hw.reverse⟩

theorem ReachableIn.trans {G : Multigraph} {F : Set ℕ} {u v w : ℕ}
    (h₁ : G.ReachableIn F u v) (h₂ : G.ReachableIn F v w) : G.ReachableIn F u w := by
  obtain ⟨s₁, hw₁⟩ := h₁
  obtain ⟨s₂, hw₂⟩ := h₂
  exact ⟨s₁ ++ s₂, hw₁.append hw₂⟩

theorem ReachableIn.mono {G : Multigraph} {F₁ F₂ : Set ℕ} (h : F₁ ⊆ F₂) {u v : ℕ}
    (hr : G.ReachableIn F₁ u v) : G.ReachableIn F₂ u v := by
  obtain ⟨steps, hw⟩ := hr
  exact ⟨steps, hw.mono h⟩

theorem ReachableIn.single {G : Multigraph} {F : Set ℕ} {e u v : ℕ}
    (he : e ∈ F) (hj : G.Joins e u v) : G.ReachableIn F u v :=
  ⟨[(e, v)], .cons he hj (.nil v)⟩

theorem ReachableIn.exists_isPath {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    (h : G.ReachableIn F u v) : ∃ steps, G.IsPath F u steps v := by
  obtain ⟨s, hw⟩ := h
  obtain ⟨p, hp, _⟩ := hw.exists_isPath
  exact ⟨p, hp⟩

@[simp]
theorem mem_edgesIn {G : Multigraph} {F : Set ℕ} {S : Finset ℕ} {j : ℕ} :
    j ∈ G.edgesIn F S ↔ j ∈ F ∧ G.IsInside S j := by
  unfold edgesIn
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => h.2.lt_m

theorem coe_edgesIn (G : Multigraph) (F : Set ℕ) (S : Finset ℕ) :
    ((G.edgesIn F S : Finset ℕ) : Set ℕ) = F ∩ G.edgesInside S := by
  ext j
  simp [mem_edgesIn]

@[simp]
theorem mem_compOf {G : Multigraph} {F : Set ℕ} {S : Finset ℕ} {u v : ℕ} :
    v ∈ G.compOf F S u ↔ v ∈ S ∧ G.ReachableIn (F ∩ G.edgesInside S) u v := by
  unfold compOf
  simp

private theorem compOf_eq_of_mem {G : Multigraph} {F : Set ℕ} {S : Finset ℕ} {u v : ℕ}
    (hv : v ∈ G.compOf F S u) : G.compOf F S v = G.compOf F S u := by
  have huv := (mem_compOf.mp hv).2
  ext w
  simp only [mem_compOf]
  exact ⟨fun ⟨hw, hvw⟩ => ⟨hw, huv.trans hvw⟩, fun ⟨hw, huw⟩ => ⟨hw, huv.symm.trans huw⟩⟩

private theorem reachable_insert_iff {G : Multigraph} {E : Set ℕ} {e a b u v : ℕ}
    (hj : G.Joins e a b) :
    G.ReachableIn (insert e E) u v ↔
      G.ReachableIn E u v ∨
        (G.ReachableIn E u a ∧ G.ReachableIn E b v) ∨
        (G.ReachableIn E u b ∧ G.ReachableIn E a v) := by
  constructor
  · rintro ⟨steps, hw⟩
    induction hw with
    | nil x => exact Or.inl (.refl x)
    | @cons x y z e' _ he' hj' _ ih =>
      rcases he' with rfl | heE
      · have hend := hj'.eq_endpoints hj
        rcases hend with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · subst hxa hyb
          rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨.refl x, h⟩)
          · exact Or.inr (Or.inl ⟨.refl x, h2⟩)
          · exact Or.inl h2
        · subst hxb hya
          rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨.refl x, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨.refl x, h2⟩)
      · have hxy : G.ReachableIn E x y := .single heE hj'
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hxy.trans h)
        · exact Or.inr (Or.inl ⟨hxy.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hxy.trans h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono (Set.subset_insert e E)
    · exact (h1.mono (Set.subset_insert e E)).trans
        ((ReachableIn.single (Set.mem_insert e E) hj).trans (h2.mono (Set.subset_insert e E)))
    · exact (h1.mono (Set.subset_insert e E)).trans
        ((ReachableIn.single (Set.mem_insert e E) hj.symm).trans (h2.mono (Set.subset_insert e E)))

private theorem not_reachable_of_forest_insert {G : Multigraph} (hG : G.IsValid)
    {E : Set ℕ} {e a b : ℕ} (hF : G.IsForest (insert e E)) (he : e ∉ E) (hj : G.Joins e a b) :
    ¬ G.ReachableIn E a b := by
  intro hr
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hp_sub : ∀ x ∈ p.map Prod.fst, x ∈ E := hp.1.fst_mem
  have he_not : e ∉ p.map Prod.fst := fun h => he (hp_sub e h)
  have hwalk : G.IsWalk (insert e E) b ((e, a) :: p) b :=
    .cons (Set.mem_insert e E) hj.symm (hp.1.mono (Set.subset_insert e E))
  have hnd : (((e, a) :: p).map Prod.fst).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    exact ⟨he_not, hp.edges_nodup⟩
  obtain ⟨v, csteps, hc, _⟩ := lemma_2_1 hG hwalk (List.cons_ne_nil _ _) hnd
  exact hF v csteps hc

private theorem components_insert_card {G : Multigraph} {S : Finset ℕ} {E' : Finset ℕ}
    {e a b : ℕ} (haS : a ∈ S) (hbS : b ∈ S) (hjab : G.Joins e a b)
    (hE'_inter : ((E' : Finset ℕ) : Set ℕ) ∩ G.edgesInside S = (E' : Set ℕ))
    (hE_inter : ((insert e E' : Finset ℕ) : Set ℕ) ∩ G.edgesInside S = insert e (E' : Set ℕ))
    (hab_not : ¬ G.ReachableIn (E' : Set ℕ) a b) :
    (G.components ((insert e E' : Finset ℕ) : Set ℕ) S).card + 1 =
      (G.components (E' : Set ℕ) S).card := by
  classical
  let Ca := G.compOf (E' : Set ℕ) S a
  let Cb := G.compOf (E' : Set ℕ) S b
  have hcomp_in : ∀ x ∈ S, x ∈ Ca ∨ x ∈ Cb →
      G.compOf ((insert e E' : Finset ℕ) : Set ℕ) S x = Ca ∪ Cb := by
    intro x _ hx
    ext v
    simp only [mem_compOf, hE_inter, hE'_inter, Finset.mem_union, reachable_insert_iff hjab,
      Ca, Cb]
    rcases hx with hx | hx
    · have hxa := (mem_compOf.mp hx).2.symm
      rw [hE'_inter] at hxa
      constructor
      · rintro ⟨hv, h | ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact Or.inl ⟨hv, hxa.symm.trans h⟩
        · exact Or.inr ⟨hv, h2⟩
        · exact absurd (hxa.symm.trans h1) hab_not
      · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
        · exact ⟨hv, Or.inl (hxa.trans h)⟩
        · exact ⟨hv, Or.inr (Or.inl ⟨hxa, h⟩)⟩
    · have hxb := (mem_compOf.mp hx).2.symm
      rw [hE'_inter] at hxb
      constructor
      · rintro ⟨hv, h | ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact Or.inr ⟨hv, hxb.symm.trans h⟩
        · exact absurd (h1.symm.trans hxb) hab_not
        · exact Or.inl ⟨hv, h2⟩
      · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
        · exact ⟨hv, Or.inr (Or.inr ⟨hxb, h⟩)⟩
        · exact ⟨hv, Or.inl (hxb.trans h)⟩
  have hcomp_out : ∀ x ∈ S, x ∉ Ca → x ∉ Cb →
      G.compOf ((insert e E' : Finset ℕ) : Set ℕ) S x = G.compOf (E' : Set ℕ) S x := by
    intro x hxS hxa hxb
    have hxna : ¬ G.ReachableIn (E' : Set ℕ) x a := fun h =>
      hxa (mem_compOf.mpr ⟨hxS, hE'_inter.symm ▸ h.symm⟩)
    have hxnb : ¬ G.ReachableIn (E' : Set ℕ) x b := fun h =>
      hxb (mem_compOf.mpr ⟨hxS, hE'_inter.symm ▸ h.symm⟩)
    ext v
    simp only [mem_compOf, hE_inter, hE'_inter, reachable_insert_iff hjab]
    constructor
    · rintro ⟨hv, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · exact ⟨hv, h⟩
      · exact absurd h1 hxna
      · exact absurd h1 hxnb
    · rintro ⟨hv, h⟩
      exact ⟨hv, Or.inl h⟩
  have hcomps : G.components ((insert e E' : Finset ℕ) : Set ℕ) S =
      insert (Ca ∪ Cb) (((G.components (E' : Set ℕ) S).erase Ca).erase Cb) := by
    ext C
    simp only [components, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      by_cases hx : x ∈ Ca ∨ x ∈ Cb
      · exact Or.inl (hcomp_in x hxS hx)
      · push Not at hx
        rw [hcomp_out x hxS hx.1 hx.2]
        refine Or.inr ⟨?_, ?_, x, hxS, rfl⟩
        · intro hEq; exact hx.2 (hEq ▸ mem_compOf.mpr ⟨hxS, .refl x⟩)
        · intro hEq; exact hx.1 (hEq ▸ mem_compOf.mpr ⟨hxS, .refl x⟩)
    · rintro (rfl | ⟨hCneB, hCneA, x, hxS, rfl⟩)
      · exact ⟨a, haS, hcomp_in a haS (Or.inl (mem_compOf.mpr ⟨haS, .refl a⟩))⟩
      · exact ⟨x, hxS, hcomp_out x hxS
          (fun hx => hCneA (compOf_eq_of_mem hx)) (fun hx => hCneB (compOf_eq_of_mem hx))⟩
  have hCa_mem : Ca ∈ G.components (E' : Set ℕ) S := Finset.mem_image_of_mem _ haS
  have hCb_ne_Ca : Cb ≠ Ca := by
    intro hEq
    have hbin : b ∈ Ca := hEq ▸ mem_compOf.mpr ⟨hbS, .refl b⟩
    exact hab_not (hE'_inter ▸ (mem_compOf.mp hbin).2)
  have hCb_mem : Cb ∈ (G.components (E' : Set ℕ) S).erase Ca :=
    Finset.mem_erase.mpr ⟨hCb_ne_Ca, Finset.mem_image_of_mem _ hbS⟩
  have hunion_not : Ca ∪ Cb ∉ ((G.components (E' : Set ℕ) S).erase Ca).erase Cb := by
    intro hmem
    obtain ⟨x, _, hxeq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
    have hxa := (mem_compOf.mp (hxeq.symm ▸ Finset.mem_union_left Cb
      (mem_compOf.mpr ⟨haS, .refl a⟩))).2
    have hxb := (mem_compOf.mp (hxeq.symm ▸ Finset.mem_union_right Ca
      (mem_compOf.mpr ⟨hbS, .refl b⟩))).2
    exact hab_not (hE'_inter ▸ hxa.symm.trans hxb)
  rw [hcomps, Finset.card_insert_of_notMem hunion_not,
    Finset.card_erase_of_mem hCb_mem, Finset.card_erase_of_mem hCa_mem]
  have h2 : 2 ≤ (G.components (E' : Set ℕ) S).card := by
    have h1 : 1 ≤ ((G.components (E' : Set ℕ) S).erase Ca).card :=
      Finset.Nonempty.card_pos ⟨Cb, hCb_mem⟩
    have := Finset.card_erase_of_mem hCa_mem
    omega
  omega

private theorem card_finset_add_card_components {G : Multigraph} (hG : G.IsValid)
    {S : Finset ℕ} {E : Finset ℕ}
    (hEin : ∀ j ∈ E, G.IsInside S j) (hF : G.IsForest (E : Set ℕ)) :
    E.card + (G.components (E : Set ℕ) S).card = S.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Finset.coe_empty, zero_add]
    have hcomp : G.components ∅ S = S.image (fun u => ({u} : Finset ℕ)) := by
      unfold components
      apply Finset.image_congr
      intro u hu
      ext v
      simp only [mem_compOf, Set.empty_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, steps, hw⟩
        cases hw with
        | nil _ => rfl
        | cons h _ _ => exact absurd h (Set.notMem_empty _)
      · rintro rfl
        exact ⟨hu, .refl v⟩
    rw [hcomp, Finset.card_image_of_injective S Finset.singleton_injective]
  | @insert e E' henot ih =>
    have hEin' : ∀ j ∈ E', G.IsInside S j := fun j hj => hEin j (Finset.mem_insert_of_mem hj)
    have hF' : G.IsForest (E' : Set ℕ) :=
      hF.mono (by intro j hj; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj))
    have hih := ih hEin' hF'
    have he_in : G.IsInside S e := hEin e (Finset.mem_insert_self e E')
    obtain ⟨⟨a, b⟩, hab_eq, haS, hbS⟩ := isInside_iff.mp he_in
    have hjab : G.Joins e a b := Or.inl hab_eq
    have hE'_inter : ((E' : Finset ℕ) : Set ℕ) ∩ G.edgesInside S = (E' : Set ℕ) := by
      ext j; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_edgesInside, and_iff_left_iff_imp]
      exact hEin' j
    have hE_inter : ((insert e E' : Finset ℕ) : Set ℕ) ∩ G.edgesInside S =
        insert e (E' : Set ℕ) := by
      ext j
      simp only [Set.mem_inter_iff, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        mem_edgesInside, and_iff_left_iff_imp]
      rintro (rfl | hj)
      · exact he_in
      · exact hEin' j hj
    have hab_not : ¬ G.ReachableIn (E' : Set ℕ) a b :=
      not_reachable_of_forest_insert hG (by simpa [Finset.coe_insert] using hF)
        (by simpa using henot) hjab
    have hcard_comp := components_insert_card haS hbS hjab hE'_inter hE_inter hab_not
    rw [Finset.card_insert_of_notMem henot]
    omega

/-! ### Forest edge count and connectivity on a vertex set -/

/-- For a forest `F` on `S`, the number of edges of `F` inside `S` plus the number of connected
components of `F[S]` equals `|S|` (Section 2). -/
theorem card_edgesIn_add_card_components {G : Multigraph} (hG : G.IsValid)
    {F : Set ℕ} {S : Finset ℕ} (hF : G.IsForest (F ∩ G.edgesInside S)) :
    (G.edgesIn F S).card + (G.components F S).card = S.card := by
  have hE : ((G.edgesIn F S : Finset ℕ) : Set ℕ) = F ∩ G.edgesInside S := G.coe_edgesIn F S
  have hcomp : G.components ((G.edgesIn F S : Finset ℕ) : Set ℕ) S = G.components F S := by
    unfold components
    apply Finset.image_congr
    intro u _
    ext v
    simp [mem_compOf, hE]
  rw [← hcomp]
  exact card_finset_add_card_components hG (fun j hj => (mem_edgesIn.mp hj).2) (hE ▸ hF)

/-- A forest has at most `|S| - 1` edges inside any nonempty vertex set `S` (Section 2). -/
theorem card_edgesIn_le {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {S : Finset ℕ}
    (hF : G.IsForest (F ∩ G.edgesInside S)) (hS : S.Nonempty) :
    (G.edgesIn F S).card ≤ S.card - 1 := by
  have hsum := card_edgesIn_add_card_components hG hF
  have hpos : 1 ≤ (G.components F S).card := Finset.Nonempty.card_pos (hS.image _)
  omega

/-- A forest on a nonempty set `S` has `|S| - 1` edges inside `S` if and only if those edges
connect `S` (Section 2). -/
theorem card_edgesIn_eq_iff_isConnectedOn {G : Multigraph} (hG : G.IsValid)
    {F : Set ℕ} {S : Finset ℕ} (hF : G.IsForest (F ∩ G.edgesInside S)) (hS : S.Nonempty) :
    (G.edgesIn F S).card = S.card - 1 ↔ G.IsConnectedOn F S := by
  have hsum := card_edgesIn_add_card_components hG hF
  have hpos : 1 ≤ (G.components F S).card := Finset.Nonempty.card_pos (hS.image _)
  have hScard : 1 ≤ S.card := hS.card_pos
  have hiff : (G.edgesIn F S).card = S.card - 1 ↔ (G.components F S).card = 1 := by omega
  rw [hiff]
  constructor
  · intro h1
    refine ⟨hS, fun u hu v hv => ?_⟩
    have heq : G.compOf F S u = G.compOf F S v :=
      Finset.card_le_one.mp (le_of_eq h1) (G.compOf F S u)
        (Finset.mem_image_of_mem _ hu) (G.compOf F S v) (Finset.mem_image_of_mem _ hv)
    have hvin : v ∈ G.compOf F S u := by
      rw [heq]
      exact mem_compOf.mpr ⟨hv, .refl v⟩
    exact (mem_compOf.mp hvin).2
  · rintro ⟨_, hconn⟩
    have hcomp : G.components F S = {S} := by
      ext C
      simp only [components, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, rfl⟩
        ext v
        simp only [mem_compOf, and_iff_left_iff_imp]
        exact fun hv => hconn u hu v hv
      · rintro rfl
        obtain ⟨u, hu⟩ := hS
        refine ⟨u, hu, ?_⟩
        ext v
        simp only [mem_compOf, and_iff_left_iff_imp]
        exact fun hv => hconn u hu v hv
    rw [hcomp, Finset.card_singleton]

theorem IsSpanningTree.card_edgesIn {G : Multigraph} (hG : G.IsValid)
    {F : Set ℕ} {S : Finset ℕ} (ht : G.IsSpanningTree F S) :
    (G.edgesIn F S).card = S.card - 1 :=
  (card_edgesIn_eq_iff_isConnectedOn hG ht.1 ht.2.1).mpr ht.2

/-! ### Partial colorings and Lemma 2.2 -/

/-- The colored edges inside `S` split disjointly across colors `1, …, k`. -/
theorem coloredInside_eq_sum {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {S : Finset ℕ}
    (hc : G.IsPartialColoring k c) :
    G.coloredInside c S = ∑ i ∈ Finset.Icc 1 k, (G.edgesIn {j | c j = i} S).card := by
  classical
  unfold coloredInside
  have hpart : (Finset.range G.m).filter (fun j => c j ≠ 0 ∧ G.IsInside S j) =
      (Finset.Icc 1 k).biUnion (fun i => G.edgesIn {j | c j = i} S) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc,
      mem_edgesIn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hne, hin⟩
      have hle := hc.1 j hj
      exact ⟨c j, ⟨by omega, hle⟩, rfl, hin⟩
    · rintro ⟨i, ⟨hi1, _⟩, hcj, hin⟩
      exact ⟨hin.lt_m, by omega, hin⟩
  rw [hpart, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have h1 : c j = i₁ := (mem_edgesIn.mp hj₁).1
  have h2 : c j = i₂ := (mem_edgesIn.mp hj₂).1
  exact hne (h1.symm.trans h2)

/-- A partial coloring with `k` colors has at most `k(|S| - 1)` colored edges inside any nonempty
vertex set `S` (Section 2). -/
theorem coloredInside_le {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ} {S : Finset ℕ}
    (hc : G.IsPartialColoring k c) (hS : S.Nonempty) :
    G.coloredInside c S ≤ k * (S.card - 1) := by
  rw [coloredInside_eq_sum hc]
  calc
    ∑ i ∈ Finset.Icc 1 k, (G.edgesIn {j | c j = i} S).card
      ≤ ∑ _i ∈ Finset.Icc 1 k, (S.card - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact card_edgesIn_le hG ((hc.2 i hi.1 hi.2).mono Set.inter_subset_left) hS
    _ = k * (S.card - 1) := by simp

/-- **Lemma 2.2** (Spanning trees in a tight set, Section 2).
Let `S` be a tight set for a partial coloring `c` of a loopless multigraph `G` with `k` colors.
Then in each color `i ∈ {1, …, k}`, the colored edges with both endpoints in `S` form a spanning
tree of `S` and there are `|S| - 1` such edges. -/
theorem lemma_2_2 {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ} {S : Finset ℕ}
    (hc : G.IsPartialColoring k c) (ht : G.IsTight k c S) :
    ∀ i, 1 ≤ i → i ≤ k →
      G.IsSpanningTree {j | c j = i} S ∧ (G.edgesIn {j | c j = i} S).card = S.card - 1 := by
  have hle : ∀ i ∈ Finset.Icc 1 k, (G.edgesIn {j | c j = i} S).card ≤ S.card - 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact card_edgesIn_le hG ((hc.2 i hi.1 hi.2).mono Set.inter_subset_left) ht.1
  have hsum : ∑ i ∈ Finset.Icc 1 k, (G.edgesIn {j | c j = i} S).card =
      ∑ _i ∈ Finset.Icc 1 k, (S.card - 1) := by
    rw [← coloredInside_eq_sum hc, ht.2]
    simp
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  intro i hi1 hik
  have hcard : (G.edgesIn {j | c j = i} S).card = S.card - 1 :=
    heq i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
  have hF : G.IsForest ({j | c j = i} ∩ G.edgesInside S) :=
    (hc.2 i hi1 hik).mono Set.inter_subset_left
  exact ⟨⟨hF, (card_edgesIn_eq_iff_isConnectedOn hG hF ht.1).mp hcard⟩, hcard⟩

end Multigraph

end Arboricity
