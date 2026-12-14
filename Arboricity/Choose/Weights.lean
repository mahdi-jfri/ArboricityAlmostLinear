module

public import Arboricity.Choose.RootedTree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The auxiliary graph `H`, degree-cut identities, initial weights, and Lemma 5.2

This file formalizes Section 5.1 of *Constructive Arboricity in Almost-Linear Time*:

* **Degree and cut identities** (Equation (1), Section 5.1): using `IsCutEdge` and `cut` from
  `Arboricity.Choose.Defs`, we define `cutAll G S := cut G (Finset.range G.m) S` (i.e. `cut_G(S)`)
  and `colorEdgeSet G c i`, and prove `∑_{v ∈ S} deg_G(v) = 2 e_G(S) + cut_G(S)`
  (`degree_sum_eq_two_mul_induced_add_cut`), the handshaking identity `∑_{v < G.n} deg_G(v) = 2 m`
  (`degree_sum_eq_two_mul_m`), and `∑_{i=1}^k cut_{F_i}(S) ≤ cut_G(S)` (`sum_color_cut_le_cut`).
* **The graph `H`** (Algorithm 1, lines 1–4): `graphH G k c` adds a new root vertex `r = G.n`
  and, for each color `i = 1, …, k`, joins `r` to the first vertex (in input order) of each
  connected component of color `i` in `G`. Each color forms a spanning tree of `H` on `V ∪ {r}`
  with `G.n` edges (`graphH_color_isSpanningTree`, `graphH_color_card`), and `H` has
  `k · G.n + G.uncolored c` edges (`graphH_m`). Every `S ⊆ V` has the same inside edges in `G`
  and `H` (`graphH_inducedEdges_eq`, `graphH_isDense_iff`).
* **Definition 5.1** (`initWeight`): `w(v) = deg_H(v) / k - 2(1 - 1/t)`. Using the degree
  identity, `S` is dense in `H` iff `cut_H(S) / k < w(S)` (`isDense_iff_cutAll_div_lt_weightSum`),
  which implies `cut_{F_i}(S) < w(S)` for some color `i` (`exists_color_cut_lt_weightSum`).
* **Lemma 5.2** (`lemma_5_2`): `∑_{v ∈ V ∪ {r}} w(v) ≤ 2(n/t + u/k)` (via the exact identity
  `initWeight_sum_eq`, which Lemma 5.10 also uses).
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Degree and cut identities (Equation (1), Section 5.1) -/

/-- `cut_G(S)`: the number of edges of `G` with exactly one endpoint in `S` (Section 2). -/
def cutAll (G : Multigraph) (S : Finset ℕ) : ℕ :=
  cut G (Finset.range G.m) S

/-- The set of edge indices of `G` assigned color `i` by `c`. -/
def colorEdgeSet (G : Multigraph) (c : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.range G.m).filter fun j => c j = i

lemma isCutEdge_iff {G : Multigraph} {S : Finset ℕ} {j : ℕ} :
    IsCutEdge G S j ↔
      ∃ u v, G.edges[j]? = some (u, v) ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) := by
  unfold IsCutEdge
  cases h : G.edges[j]? with
  | none => simp
  | some e =>
    rcases e with ⟨u, v⟩
    simp

lemma joins_isCutEdge_iff {G : Multigraph} {j u v : ℕ} (h : G.Joins j u v) (S : Finset ℕ) :
    IsCutEdge G S j ↔ (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := by
  rw [isCutEdge_iff]
  rcases h with h | h
  · constructor
    · rintro ⟨a, b, hab, hor⟩
      rw [h, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      exact hor
    · intro hor
      exact ⟨u, v, h, hor⟩
  · constructor
    · rintro ⟨a, b, hab, hor⟩
      rw [h, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      tauto
    · intro hor
      exact ⟨v, u, h, by tauto⟩

private lemma countP_eq_card_filter_range {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = ((Finset.range l.length).filter fun j => (l[j]?.any p) = true).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.length_cons, ih]
    let f : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.succ.inj h⟩
    have hsplit : Finset.range (t.length + 1) = insert 0 ((Finset.range t.length).map f) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map]
      constructor
      · intro hx
        cases x with
        | zero => exact Or.inl rfl
        | succ y => exact Or.inr ⟨y, by omega, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · omega
        · change y + 1 < t.length + 1; omega
    rw [hsplit, Finset.filter_insert]
    have h0 : 0 ∉ (Finset.range t.length).map f := by simp [f]
    have hmap : (((Finset.range t.length).map f).filter
        fun j => ((a :: t)[j]?.any p) = true).card =
        ((Finset.range t.length).filter fun j => (t[j]?.any p) = true).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    cases hpa : p a with
    | false =>
      simp only [List.getElem?_cons_zero, Option.any_some, hpa, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      exact hmap.symm
    | true =>
      have h0' : 0 ∉ ((Finset.range t.length).map f).filter
          (fun j => ((a :: t)[j]?.any p) = true) := fun h => h0 (Finset.mem_filter.mp h).1
      simp only [List.getElem?_cons_zero, Option.any_some, hpa, ↓reduceIte,
        Finset.card_insert_of_notMem h0']
      rw [hmap]

lemma inducedEdges_eq_card_filter (G : Multigraph) (S : Finset ℕ) :
    G.inducedEdges S = ((Finset.range G.m).filter (G.IsInside S)).card := by
  unfold Multigraph.inducedEdges Multigraph.IsInside Multigraph.m
  simpa using countP_eq_card_filter_range G.edges (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))

lemma degree_eq_card_filter (G : Multigraph) (v : ℕ) :
    G.degree v = ((Finset.range G.m).filter (G.IsMeeting {v})).card := by
  unfold Multigraph.degree Multigraph.IsMeeting Multigraph.m
  simpa using countP_eq_card_filter_range G.edges (fun e => decide (e.1 = v ∨ e.2 = v))

lemma degree_le_m (G : Multigraph) (v : ℕ) : G.degree v ≤ G.m := by
  rw [degree_eq_card_filter]
  calc ((Finset.range G.m).filter (G.IsMeeting {v})).card
      ≤ (Finset.range G.m).card := Finset.card_filter_le _ _
    _ = G.m := Finset.card_range G.m

/-- **Degree identity** (Equation (1), Section 5.1): in any loopless multigraph `G`,
`∑_{v ∈ S} deg_G(v) = 2 e_G(S) + cut_G(S)`. -/
theorem degree_sum_eq_two_mul_induced_add_cut {G : Multigraph} (hG : G.IsValid) (S : Finset ℕ) :
    ∑ v ∈ S, G.degree v = 2 * G.inducedEdges S + cutAll G S := by
  have hdeg : ∀ v, G.degree v = ∑ j ∈ Finset.range G.m, if G.IsMeeting {v} j then 1 else 0 := by
    intro v
    rw [degree_eq_card_filter, Finset.card_filter]
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  have hind : 2 * G.inducedEdges S =
      ∑ j ∈ Finset.range G.m, if G.IsInside S j then 2 else 0 := by
    rw [inducedEdges_eq_card_filter, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  have hcut : cutAll G S = ∑ j ∈ Finset.range G.m, if IsCutEdge G S j then 1 else 0 := by
    unfold cutAll cut
    rw [Finset.card_filter]
  rw [hind, hcut, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < G.edges.length := Finset.mem_range.mp hj
  set e := G.edges[j]'hjm
  have heq : G.edges[j]? = some e := List.getElem?_eq_getElem hjm
  have hne : e.1 ≠ e.2 := (hG e (List.getElem_mem hjm)).2.2
  have hmeet : ∀ v, G.IsMeeting {v} j ↔ v = e.1 ∨ v = e.2 := by
    intro v
    rw [Multigraph.isMeeting_iff]
    constructor
    · rintro ⟨e', h, hab⟩
      rw [heq, Option.some.injEq] at h
      subst h
      simpa [eq_comm] using hab
    · intro h
      refine ⟨e, heq, ?_⟩
      simpa [eq_comm] using h
  have hlhs : (∑ v ∈ S, if G.IsMeeting {v} j then 1 else 0) =
      (if e.1 ∈ S then 1 else 0) + (if e.2 ∈ S then 1 else 0) := by
    have h1 : (∑ v ∈ S, if G.IsMeeting {v} j then 1 else 0) =
        ∑ v ∈ S, ((if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hmeet v]
      by_cases h1 : v = e.1 <;> by_cases h2 : v = e.2 <;> simp_all
    rw [h1, Finset.sum_add_distrib]
    simp
  rw [hlhs]
  have hins : G.IsInside S j ↔ e.1 ∈ S ∧ e.2 ∈ S := by
    rw [Multigraph.isInside_iff]
    constructor
    · rintro ⟨e', h, ha, hb⟩
      rw [heq, Option.some.injEq] at h
      subst h
      exact ⟨ha, hb⟩
    · intro ⟨h1, h2⟩
      exact ⟨e, heq, h1, h2⟩
  have hcr : IsCutEdge G S j ↔ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
    rw [isCutEdge_iff]
    constructor
    · rintro ⟨a, b, h, hab⟩
      rw [heq, Option.some.injEq] at h
      rcases e with ⟨u, w⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hab
    · intro h
      exact ⟨e.1, e.2, heq, h⟩
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
    simp [hins, hcr, h1, h2]

/-- Handshaking lemma: in a valid multigraph `G`, `∑_{v < G.n} deg_G(v) = 2 m`. -/
theorem degree_sum_eq_two_mul_m {G : Multigraph} (hG : G.IsValid) :
    ∑ v ∈ Finset.range G.n, G.degree v = 2 * G.m := by
  rw [degree_sum_eq_two_mul_induced_add_cut hG (Finset.range G.n)]
  have hind : G.inducedEdges (Finset.range G.n) = G.m := by
    rw [inducedEdges_eq_card_filter]
    have hfilt : (Finset.range G.m).filter (G.IsInside (Finset.range G.n)) = Finset.range G.m := by
      rw [Finset.filter_eq_self]
      intro j hj
      have hjm : j < G.edges.length := Finset.mem_range.mp hj
      have hv := hG (G.edges[j]'hjm) (List.getElem_mem hjm)
      exact Multigraph.isInside_iff.mpr ⟨_, List.getElem?_eq_getElem hjm,
        Finset.mem_range.mpr hv.1, Finset.mem_range.mpr hv.2.1⟩
    rw [hfilt, Finset.card_range]
  have hcut : cutAll G (Finset.range G.n) = 0 := by
    unfold cutAll cut
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hcr
    obtain ⟨u, v, he, hor⟩ := isCutEdge_iff.mp hcr
    have hv := hG (u, v) (List.mem_of_getElem? he)
    simp only [Finset.mem_range] at hor
    omega
  rw [hind, hcut, Nat.add_zero]

/-- Since each edge has at most one color, the sum of cuts across colors `1, …, k` inside `active`
is at most the total cut of `active`. -/
theorem sum_color_cut_le_cut (G : Multigraph) (c : ℕ → ℕ) (k : ℕ)
    (active S : Finset ℕ) :
    ∑ i ∈ Finset.Icc 1 k, cut G (active.filter fun j => c j = i) S ≤ cut G active S := by
  unfold cut
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
      (fun i => (active.filter fun j => c j = i).filter (IsCutEdge G S)) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro j hj
  rcases Finset.mem_biUnion.mp hj with ⟨i, _, hji⟩
  rcases Finset.mem_filter.mp hji with ⟨hj1, hcr⟩
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj1).1, hcr⟩

/-- Since each edge of `G` has at most one color, `∑_{i=1}^k cut_{F_i}(S) ≤ cut_G(S)`. -/
theorem sum_color_cut_le_cutAll (G : Multigraph) (c : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) :
    ∑ i ∈ Finset.Icc 1 k, cut G (colorEdgeSet G c i) S ≤ cutAll G S :=
  sum_color_cut_le_cut G c k (Finset.range G.m) S

/-! ### Component representatives and the graph `H` (Algorithm 1, lines 1–4) -/

/-- `v` is the first vertex (in input order `0, …, G.n - 1`) of its connected component in
`(G, F)`. -/
def IsCompMin (G : Multigraph) (F : Set ℕ) (v : ℕ) : Prop :=
  v < G.n ∧ ∀ u < v, ¬ G.ReachableIn F u v

/-- The component representatives of `(G, F)`, listed in increasing input order. -/
noncomputable def compReps (G : Multigraph) (F : Set ℕ) : List ℕ :=
  (List.range G.n).filter fun v => @decide (IsCompMin G F v) (Classical.propDecidable _)

lemma mem_compReps {G : Multigraph} {F : Set ℕ} {v : ℕ} :
    v ∈ compReps G F ↔ IsCompMin G F v := by
  unfold compReps
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma compReps_nodup (G : Multigraph) (F : Set ℕ) : (compReps G F).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma exists_compMin_reachable {G : Multigraph} {F : Set ℕ} {v : ℕ} (hv : v < G.n) :
    ∃ u, IsCompMin G F u ∧ G.ReachableIn F u v := by
  classical
  have hex : ∃ u, G.ReachableIn F u v := ⟨v, .refl v⟩
  let u := Nat.find hex
  have hu_reach : G.ReachableIn F u v := Nat.find_spec hex
  have hu_le : u ≤ v := Nat.find_min' hex (.refl v)
  refine ⟨u, ⟨by omega, ?_⟩, hu_reach⟩
  intro w hw hwu
  exact Nat.find_min hex hw (hwu.trans hu_reach)

lemma eq_of_isCompMin_of_reachable {G : Multigraph} {F : Set ℕ} {u₁ u₂ : ℕ}
    (h₁ : IsCompMin G F u₁) (h₂ : IsCompMin G F u₂) (hreach : G.ReachableIn F u₁ u₂) :
    u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact absurd hreach (h₂.2 u₁ hlt)
  · rfl
  · exact absurd hreach.symm (h₁.2 u₂ hgt)

/-- The new colored edges added in lines 2–4 of Algorithm 1: for each color `i = 1, …, k` and
each component representative `v` of color `i` in input order, add edge `(G.n, v)` of color `i`. -/
noncomputable def newColoredEdges (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) :
    List ((ℕ × ℕ) × ℕ) :=
  (List.range k).flatMap fun i0 =>
    (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).map fun v => ((G.n, v), i0 + 1)

/-- The graph `H` of Algorithm 1 (lines 1–4): `G` with a new vertex `r = G.n` joined to the first
vertex of each component of each color `i = 1, …, k`. -/
noncomputable def graphH (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) : Multigraph :=
  ⟨G.n + 1, G.edges ++ (newColoredEdges G k c).map Prod.fst⟩

/-- The partial coloring of `graphH G k c` extending `c` to the new edges (and `0` outside
`H.m`). -/
noncomputable def colorH (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < G.m then c j
  else ((newColoredEdges G k c)[j - G.m]?.map Prod.snd).getD 0

lemma graphH_n (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) :
    (graphH G k c).n = G.n + 1 := rfl

lemma graphH_m_eq (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) :
    (graphH G k c).m = G.m + (newColoredEdges G k c).length := by
  simp [graphH, Multigraph.m]

lemma mem_newColoredEdges {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {e : ℕ × ℕ} {i : ℕ} :
    (e, i) ∈ newColoredEdges G k c ↔
      1 ≤ i ∧ i ≤ k ∧ ∃ v, IsCompMin G (colorEdgeSet G c i : Set ℕ) v ∧ e = (G.n, v) := by
  unfold newColoredEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i0, hi0, v, hv, he, rfl⟩
    refine ⟨by omega, by omega, v, mem_compReps.mp hv, he.symm⟩
  · rintro ⟨hi1, hik, v, hv, rfl⟩
    refine ⟨i - 1, by omega, v, ?_, rfl, by omega⟩
    rw [Nat.sub_add_cancel hi1]
    exact mem_compReps.mpr hv

lemma newColoredEdges_nodup (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) :
    (newColoredEdges G k c).Nodup := by
  unfold newColoredEdges
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i0 _
    refine (compReps_nodup G _).map ?_
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1.2
  · refine List.nodup_range.pairwise_of_forall_ne ?_
    intro a _ b _ hne
    simp only [Function.onFun, List.disjoint_left]
    intro x ha hb
    rcases List.mem_map.mp ha with ⟨v₁, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨v₂, _, h2⟩
    simp only [Prod.mk.injEq] at h2
    omega

lemma graphH_edges_lt {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j : ℕ} (hj : j < G.m) :
    (graphH G k c).edges[j]? = G.edges[j]? := by
  unfold graphH
  rw [List.getElem?_append_left hj]

lemma graphH_edges_ge {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j : ℕ} (hj : G.m ≤ j) :
    (graphH G k c).edges[j]? = ((newColoredEdges G k c)[j - G.m]?).map Prod.fst := by
  unfold graphH Multigraph.m at *
  rw [List.getElem?_append_right hj, List.getElem?_map]

lemma colorH_lt {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j : ℕ} (hj : j < G.m) :
    colorH G k c j = c j := by
  unfold colorH
  simp only [hj, ↓reduceIte]

lemma colorH_ge {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j : ℕ} (hj : G.m ≤ j) :
    colorH G k c j = ((newColoredEdges G k c)[j - G.m]?.map Prod.snd).getD 0 := by
  unfold colorH
  have hnot : ¬ j < G.m := by omega
  simp only [hnot, ↓reduceIte]

lemma colorH_eq_zero_of_ge_m {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j : ℕ}
    (hj : (graphH G k c).m ≤ j) : colorH G k c j = 0 := by
  rw [graphH_m_eq] at hj
  rw [colorH_ge (by omega)]
  have hnone : (newColoredEdges G k c)[j - G.m]? = none := List.getElem?_eq_none (by omega)
  simp [hnone]

lemma graphH_newEdge_props {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j : ℕ}
    (hge : G.m ≤ j) (hlt : j < (graphH G k c).m) :
    ∃ v, IsCompMin G (colorEdgeSet G c (colorH G k c j) : Set ℕ) v ∧
      1 ≤ colorH G k c j ∧ colorH G k c j ≤ k ∧
      (graphH G k c).edges[j]? = some (G.n, v) := by
  rw [graphH_m_eq] at hlt
  have hidx : j - G.m < (newColoredEdges G k c).length := by omega
  have hget : (newColoredEdges G k c)[j - G.m]? = some ((newColoredEdges G k c)[j - G.m]'hidx) :=
    List.getElem?_eq_getElem hidx
  have hmem := List.getElem_mem hidx
  cases hp : (newColoredEdges G k c)[j - G.m]'hidx with
  | mk e i =>
    rw [hp] at hget hmem
    obtain ⟨hi1, hik, v, hv, rfl⟩ := mem_newColoredEdges.mp hmem
    have hcol : colorH G k c j = i := by rw [colorH_ge hge, hget]; simp
    have hedg : (graphH G k c).edges[j]? = some (G.n, v) := by rw [graphH_edges_ge hge, hget]; simp
    rw [hcol]
    exact ⟨v, hv, hi1, hik, hedg⟩

lemma graphH_isValid {G : Multigraph} (hG : G.IsValid) (k : ℕ) (c : ℕ → ℕ) :
    (graphH G k c).IsValid := by
  intro e he
  rw [graphH_n]
  unfold graphH at he
  rcases List.mem_append.mp he with heG | heNew
  · have hv := hG e heG
    exact ⟨by omega, by omega, hv.2.2⟩
  · rcases List.mem_map.mp heNew with ⟨⟨e', i⟩, hmem, rfl⟩
    obtain ⟨_, _, v, hv, rfl⟩ := mem_newColoredEdges.mp hmem
    have hvlt := hv.1
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

lemma graphH_joins_of_lt {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j u v : ℕ} (hj : j < G.m) :
    (graphH G k c).Joins j u v ↔ G.Joins j u v := by
  unfold Multigraph.Joins
  rw [graphH_edges_lt hj]

lemma graphH_newEdge_unique {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {j₁ j₂ v : ℕ}
    (hge₁ : G.m ≤ j₁) (hlt₁ : j₁ < (graphH G k c).m)
    (hge₂ : G.m ≤ j₂) (hlt₂ : j₂ < (graphH G k c).m)
    (hcol : colorH G k c j₁ = colorH G k c j₂)
    (hj₁ : (graphH G k c).Joins j₁ G.n v) (hj₂ : (graphH G k c).Joins j₂ G.n v) :
    j₁ = j₂ := by
  rw [graphH_m_eq] at hlt₁ hlt₂
  have hi₁ : j₁ - G.m < (newColoredEdges G k c).length := by omega
  have hi₂ : j₂ - G.m < (newColoredEdges G k c).length := by omega
  obtain ⟨v₁, hv₁, _, _, he₁⟩ := graphH_newEdge_props hge₁ (by rw [graphH_m_eq]; exact hlt₁)
  obtain ⟨v₂, hv₂, _, _, he₂⟩ := graphH_newEdge_props hge₂ (by rw [graphH_m_eq]; exact hlt₂)
  have hvv₁ : v₁ = v := by
    have hne : G.n ≠ v₁ := by have := hv₁.1; omega
    rcases hj₁ with h | h <;> rw [he₁, Option.some.injEq, Prod.mk.injEq] at h
    · exact h.2
    · exact absurd h.2.symm hne
  have hvv₂ : v₂ = v := by
    have hne : G.n ≠ v₂ := by have := hv₂.1; omega
    rcases hj₂ with h | h <;> rw [he₂, Option.some.injEq, Prod.mk.injEq] at h
    · exact h.2
    · exact absurd h.2.symm hne
  subst hvv₁
  have hget₁ : (newColoredEdges G k c)[j₁ - G.m]'hi₁ = ((G.n, v₁), colorH G k c j₁) := by
    have h1 := graphH_edges_ge (G := G) (k := k) (c := c) hge₁
    rw [he₁, List.getElem?_eq_getElem hi₁, Option.map_some, Option.some.injEq] at h1
    have h2 := colorH_ge (G := G) (k := k) (c := c) hge₁
    rw [List.getElem?_eq_getElem hi₁, Option.map_some, Option.getD_some] at h2
    exact Prod.ext h1.symm h2.symm
  have hget₂ : (newColoredEdges G k c)[j₂ - G.m]'hi₂ = ((G.n, v₁), colorH G k c j₁) := by
    have h1 := graphH_edges_ge (G := G) (k := k) (c := c) hge₂
    rw [he₂, hvv₂, List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at h1
    have h2 := colorH_ge (G := G) (k := k) (c := c) hge₂
    rw [List.getElem?_eq_getElem hi₂, Option.map_some, Option.getD_some] at h2
    exact Prod.ext h1.symm (h2.symm.trans hcol.symm)
  have hidx_eq : j₁ - G.m = j₂ - G.m :=
    (List.Nodup.getElem_inj_iff (newColoredEdges_nodup G k c)).mp (hget₁.trans hget₂.symm)
  omega

private lemma walk_graphH_to_G {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {i a b : ℕ}
    {ms : List (ℕ × ℕ)}
    (hw : (graphH G k c).IsWalk (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) a ms b)
    (hno : G.n ∉ a :: ms.map Prod.snd) :
    G.IsWalk (colorEdgeSet G c i : Set ℕ) a ms b := by
  induction hw with
  | nil a => exact .nil a
  | @cons a b d e r' he' hj' _ ih =>
    have ha_ne : a ≠ G.n := fun h => hno (by simp [h])
    have hb_ne : b ≠ G.n := fun h => hno (by simp [h])
    have hcol_e : colorH G k c e = i ∧ e < (graphH G k c).m := by
      have hm := Finset.mem_filter.mp (Finset.mem_coe.mp he')
      exact ⟨hm.2, Finset.mem_range.mp hm.1⟩
    have he_lt : e < G.m := by
      by_contra hge
      obtain ⟨w', _, _, _, heqw⟩ := graphH_newEdge_props (by omega) hcol_e.2
      rcases hj' with h | h <;> rw [heqw, Option.some.injEq, Prod.mk.injEq] at h
      · exact ha_ne h.1.symm
      · exact hb_ne h.1.symm
    have he_G : e ∈ (colorEdgeSet G c i : Set ℕ) := by
      rw [Finset.mem_coe, colorEdgeSet, Finset.mem_filter, Finset.mem_range]
      have h1 := hcol_e.1
      rw [colorH_lt he_lt] at h1
      exact ⟨he_lt, h1⟩
    exact .cons he_G ((graphH_joins_of_lt he_lt).mp hj') (ih fun h => hno (List.mem_cons_of_mem a h))

/-- Each color `i ∈ {1, …, k}` forms a forest in `H`. -/
theorem graphH_color_isForest {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (graphH G k c).IsForest (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) := by
  have hH_valid : (graphH G k c).IsValid := graphH_isValid hG k c
  intro u steps hcyc
  by_cases hr : G.n ∈ steps.map Prod.snd
  · obtain ⟨s, hc', _, _⟩ := hcyc.rotate hr
    have hlen : 2 ≤ s.length := hc'.length_ge_two
    rcases hc' with ⟨hw, hcard, hnodup⟩
    cases s with
    | nil => simp at hlen
    | cons p₁ rest =>
      rcases p₁ with ⟨e₁, v₁⟩
      cases hw with
      | cons he₁ hj₁ hrest =>
        have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hlen
        have hlast_idx : rest.length - 1 < rest.length := by
          have := List.length_pos_of_ne_nil hrest_ne; omega
        let mid := rest.take (rest.length - 1)
        let e₂ := (rest[rest.length - 1]'hlast_idx).1
        let v₂ := Multigraph.vertAt v₁ rest (rest.length - 1)
        have hmid : (graphH G k c).IsWalk (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ)
            v₁ mid v₂ := hrest.take (by omega)
        have hv_end : Multigraph.vertAt v₁ rest rest.length = G.n := hrest.vertAt_length
        have hj₂ : (graphH G k c).Joins e₂ v₂ G.n := by
          have h := hrest.joins_at hlast_idx
          have hadd : rest.length - 1 + 1 = rest.length := by omega
          rw [hadd, hv_end] at h
          exact h
        have he₂ : e₂ ∈ (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) := by
          apply hrest.fst_mem
          exact List.mem_map.mpr ⟨rest[rest.length - 1]'hlast_idx, List.getElem_mem hlast_idx, rfl⟩
        have hcol₁ : colorH G k c e₁ = i ∧ e₁ < (graphH G k c).m := by
          have hm := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
          exact ⟨hm.2, Finset.mem_range.mp hm.1⟩
        have hcol₂ : colorH G k c e₂ = i ∧ e₂ < (graphH G k c).m := by
          have hm := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
          exact ⟨hm.2, Finset.mem_range.mp hm.1⟩
        have hge₁ : G.m ≤ e₁ := by
          by_contra hlt
          have := ((graphH_joins_of_lt (by omega)).mp hj₁ |>.endpoints_lt hG).1
          omega
        have hge₂ : G.m ≤ e₂ := by
          by_contra hlt
          have := ((graphH_joins_of_lt (by omega)).mp hj₂ |>.endpoints_lt hG).2.1
          omega
        obtain ⟨v₁', hv₁', _, _, heq₁⟩ := graphH_newEdge_props hge₁ hcol₁.2
        obtain ⟨v₂', hv₂', _, _, heq₂⟩ := graphH_newEdge_props hge₂ hcol₂.2
        rw [hcol₁.1] at hv₁'; rw [hcol₂.1] at hv₂'
        have hv₁_eq : v₁ = v₁' := joins_eq_of_eq_left hH_valid hj₁ (Or.inl heq₁)
        have hv₂_eq : v₂ = v₂' := joins_eq_of_eq_left hH_valid hj₂.symm (Or.inl heq₂)
        subst hv₁_eq; subst hv₂_eq
        have hsplit : rest = mid ++ [(e₂, G.n)] := by
          have hdrop : rest.drop (rest.length - 1) = [(e₂, G.n)] := by
            rw [List.drop_eq_getElem_cons hlast_idx, List.drop_eq_nil_of_le (by omega)]
            congr 1
            have hsnd := Multigraph.vertAt_succ_eq_snd v₁ rest hlast_idx
            have hadd : rest.length - 1 + 1 = rest.length := by omega
            rw [hadd, hv_end] at hsnd
            exact Prod.ext rfl hsnd.symm
          rw [← hdrop, List.take_append_drop]
        have hmid_no_r : G.n ∉ v₁ :: mid.map Prod.snd := by
          have hnod_all : (v₁ :: mid.map Prod.snd ++ [G.n]).Nodup := by
            rw [hsplit] at hnodup; simpa [List.map_append] using hnodup
          intro hmem
          rw [List.nodup_append] at hnod_all
          exact hnod_all.2.2 G.n hmem G.n (List.mem_singleton_self _) rfl
        have hmid_G := walk_graphH_to_G hmid hmid_no_r
        have hv_eq : v₁ = v₂ := eq_of_isCompMin_of_reachable hv₁' hv₂' ⟨mid, hmid_G⟩
        rw [← hv_eq] at hj₂ hmid
        by_cases hmid_nil : mid = []
        · have he_eq : e₁ = e₂ :=
            graphH_newEdge_unique hge₁ hcol₁.2 hge₂ hcol₂.2 (hcol₁.1.trans hcol₂.1.symm)
              hj₁ hj₂.symm
          rw [hsplit, hmid_nil, he_eq] at hcard
          simp at hcard
        · rw [hsplit] at hnodup
          have hmem_v₁ : v₁ ∈ mid.map Prod.snd := hmid.end_mem_snd hmid_nil
          have hnod₁ : v₁ ∉ (mid ++ [(e₂, G.n)]).map Prod.snd :=
            (List.nodup_cons.mp hnodup).1
          exact hnod₁ (by rw [List.map_append]; exact List.mem_append_left _ hmem_v₁)
  · have hu_ne : u ≠ G.n := fun h => hr (h ▸ hcyc.start_mem_snd)
    have hwG := walk_graphH_to_G hcyc.1 (by simp [hu_ne.symm, hr])
    have hwG' : G.IsWalk {j | c j = i} u steps u :=
      hwG.mono fun j hj => (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact hc.2 i hi1 hik u steps ⟨hwG', hcyc.2⟩

/-- `colorH` is a partial coloring of `graphH` with `k` colors. -/
theorem colorH_isPartialColoring {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) :
    (graphH G k c).IsPartialColoring k (colorH G k c) := by
  constructor
  · intro j hj
    by_cases hlt : j < G.m
    · rw [colorH_lt hlt]; exact hc.1 j hlt
    · obtain ⟨_, _, _, hik, _⟩ := graphH_newEdge_props (by omega) hj
      exact hik
  · intro i hi1 hik
    have hset : {j | colorH G k c j = i} =
        (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) := by
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, colorEdgeSet, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro h
        refine ⟨?_, h⟩
        by_contra hge
        have hz := colorH_eq_zero_of_ge_m (G := G) (k := k) (c := c) (j := j) (by omega)
        omega
      · exact fun h => h.2
    rw [hset]
    exact graphH_color_isForest hG hc hi1 hik

private lemma walk_G_to_graphH {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {i u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk (colorEdgeSet G c i : Set ℕ) u steps v) :
    (graphH G k c).IsWalk (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) u steps v := by
  induction hw with
  | nil a => exact .nil a
  | @cons a b d e rest he hj _ ih =>
    have hmf := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    have he_lt : e < G.m := Finset.mem_range.mp hmf.1
    have he_H : e ∈ (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) := by
      rw [Finset.mem_coe, colorEdgeSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨by rw [graphH_m_eq]; omega, by rw [colorH_lt he_lt]; exact hmf.2⟩
    exact .cons he_H ((graphH_joins_of_lt he_lt).mpr hj) ih

/-- **Item 1 (Section 5.1)**: each color `i ∈ {1, …, k}` of `H` forms a spanning tree
(`Choose.IsSpanningTree`) on `V ∪ {r}` (`0, …, G.n`). -/
theorem graphH_color_isSpanningTree {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    IsSpanningTree (graphH G k c) (colorEdgeSet (graphH G k c) (colorH G k c) i) := by
  refine ⟨Finset.filter_subset _ _, graphH_color_isForest hG hc hi1 hik, ?_⟩
  have hreach_r : ∀ v < G.n + 1,
      (graphH G k c).ReachableIn (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) G.n v := by
    intro v hv
    by_cases hvr : v = G.n
    · subst hvr; exact .refl G.n
    · obtain ⟨u, hu_min, steps, hwalk⟩ :=
        exists_compMin_reachable (G := G) (F := (colorEdgeSet G c i : Set ℕ)) (v := v) (by omega)
      have hlift : (graphH G k c).ReachableIn
          (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) u v :=
        ⟨steps, walk_G_to_graphH hwalk⟩
      have hmem_new : ((G.n, u), i) ∈ newColoredEdges G k c :=
        mem_newColoredEdges.mpr ⟨hi1, hik, u, hu_min, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_new
      let j := G.m + idx
      have hj_lt : j < (graphH G k c).m := by rw [graphH_m_eq]; omega
      have hsub : j - G.m = idx := by omega
      have hj_col : colorH G k c j = i := by
        rw [colorH_ge (by omega), hsub, List.getElem?_eq_getElem hidx, hget]; simp
      have hj_edg : (graphH G k c).edges[j]? = some (G.n, u) := by
        rw [graphH_edges_ge (by omega), hsub, List.getElem?_eq_getElem hidx, hget]; simp
      have hj_mem : j ∈ (colorEdgeSet (graphH G k c) (colorH G k c) i : Set ℕ) := by
        rw [Finset.mem_coe, colorEdgeSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj_lt, hj_col⟩
      exact (Multigraph.ReachableIn.single hj_mem (Or.inl hj_edg)).trans hlift
  intro u hu v hv
  exact (hreach_r u hu).symm.trans (hreach_r v hv)

/-- Each tree `F_i` in `H` has `G.n` edges (Lemma 5.2 proof). -/
theorem graphH_color_card {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (colorEdgeSet (graphH G k c) (colorH G k c) i).card = G.n := by
  have hT := graphH_color_isSpanningTree hG hc hi1 hik
  have hcard := spanningTree_card (graphH_isValid hG k c) hT (by simp [graphH])
  rw [graphH_n] at hcard
  omega

/-- `H` has the same number of uncolored edges as `G`. -/
theorem graphH_uncolored (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) :
    (graphH G k c).uncolored (colorH G k c) = G.uncolored c := by
  unfold Multigraph.uncolored
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hjH, hcol⟩
    by_cases hjG : j < G.m
    · exact ⟨hjG, by rwa [colorH_lt hjG] at hcol⟩
    · exfalso
      obtain ⟨_, _, hi1, _, _⟩ := graphH_newEdge_props (by omega) hjH
      omega
  · rintro ⟨hjG, hcol⟩
    exact ⟨by rw [graphH_m_eq]; omega, by rw [colorH_lt hjG]; exact hcol⟩

/-- `H` has `k · G.n` colored edges and `G.uncolored c` uncolored edges, so `H.m = k · G.n + u`
(Lemma 5.2 proof). -/
theorem graphH_m {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) :
    (graphH G k c).m = k * G.n + G.uncolored c := by
  let H := graphH G k c
  let cH := colorH G k c
  have hcH := colorH_isPartialColoring hG hc
  have hpart : Finset.range H.m =
      (Finset.Icc 1 k).biUnion (fun i => colorEdgeSet H cH i) ∪
        ((Finset.range H.m).filter fun j => cH j = 0) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      colorEdgeSet, Finset.mem_filter]
    constructor
    · intro hj
      by_cases hz : cH j = 0
      · exact Or.inr ⟨hj, hz⟩
      · exact Or.inl ⟨cH j, ⟨by omega, hcH.1 j hj⟩, hj, rfl⟩
    · rintro (⟨i, _, hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj_u : Disjoint ((Finset.Icc 1 k).biUnion (fun i => colorEdgeSet H cH i))
      ((Finset.range H.m).filter fun j => cH j = 0) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases Finset.mem_biUnion.mp hj₁ with ⟨i, hi, hji⟩
    have h1 := (Finset.mem_Icc.mp hi).1
    have h2 := (Finset.mem_filter.mp hji).2
    have h3 := (Finset.mem_filter.mp hj₂).2
    omega
  have hdisj_c : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
      (fun i => colorEdgeSet H cH i) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_range, Finset.card_union_of_disjoint hdisj_u,
    Finset.card_biUnion hdisj_c] at hcard
  have hsum : ∑ i ∈ Finset.Icc 1 k, (colorEdgeSet H cH i).card = k * G.n := by
    have hcongr : ∑ i ∈ Finset.Icc 1 k, (colorEdgeSet H cH i).card =
        ∑ _i ∈ Finset.Icc 1 k, G.n := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      exact graphH_color_card hG hc hi1 hik
    rw [hcongr, Finset.sum_const, Nat.card_Icc]
    simp
  have hu : ((Finset.range H.m).filter fun j => cH j = 0).card = G.uncolored c := by
    simpa [Multigraph.uncolored] using graphH_uncolored G k c
  rw [hcard, hsum, hu]

/-- Every `S ⊆ V` has the same inside edges in `G` and `H` (Section 5.1). -/
theorem graphH_inducedEdges_eq (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    {S : Finset ℕ} (hS : S ⊆ Finset.range G.n) :
    (graphH G k c).inducedEdges S = G.inducedEdges S := by
  unfold Multigraph.inducedEdges graphH
  rw [List.countP_append]
  have hzero : ((newColoredEdges G k c).map Prod.fst).countP
      (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    rcases List.mem_map.mp he with ⟨⟨e', i⟩, hmem, rfl⟩
    obtain ⟨_, _, v, _, rfl⟩ := mem_newColoredEdges.mp hmem
    simp only [decide_eq_true_eq, not_and]
    intro hGn
    have := Finset.mem_range.mp (hS hGn)
    omega
  omega

/-- Every `S ⊆ V` is dense in `H` if and only if it is dense in `G` (Section 5.1). -/
theorem graphH_isDense_iff (G : Multigraph) (k t : ℕ) (c : ℕ → ℕ)
    {S : Finset ℕ} (hS : S ⊆ Finset.range G.n) :
    (graphH G k c).IsDense k t S ↔ G.IsDense k t S := by
  unfold Multigraph.IsDense
  rw [graphH_inducedEdges_eq G k c hS]

/-! ### Definition 5.1, Section 5.1 rewriting, and Lemma 5.2 -/

/-- **Definition 5.1** (Section 5.1): initial vertex weight
`w(v) = deg_H(v) / k - 2 (1 - 1 / t)`. -/
def initWeight (H : Multigraph) (k t : ℕ) (v : ℕ) : ℚ :=
  (H.degree v : ℚ) / k - 2 * (1 - 1 / (t : ℚ))

/-- **Section 5.1 rewriting**: with the weights of Definition 5.1, a set `S` is
dense in `H` if and only if `cut_H(S) / k < w(S)`. -/
theorem isDense_iff_cutAll_div_lt_weightSum {H : Multigraph} (hH : H.IsValid)
    {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (S : Finset ℕ) :
    H.IsDense k t S ↔ (cutAll H S : ℚ) / k < weightSum (initWeight H k t) S := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  have hdeg_nat := degree_sum_eq_two_mul_induced_add_cut hH S
  have hdeg : (∑ v ∈ S, (H.degree v : ℚ)) = 2 * (H.inducedEdges S : ℚ) + (cutAll H S : ℚ) := by
    exact_mod_cast hdeg_nat
  have hw : weightSum (initWeight H k t) S =
      (∑ v ∈ S, (H.degree v : ℚ)) / k - 2 * (1 - 1 / (t : ℚ)) * (S.card : ℚ) := by
    unfold weightSum initWeight
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hw, hdeg]
  unfold Multigraph.IsDense
  constructor
  · intro h
    have hmul : (k : ℚ) * (1 - 1 / (t : ℚ)) * S.card * (2 / k) <
        (H.inducedEdges S : ℚ) * (2 / k) :=
      mul_lt_mul_of_pos_right h (div_pos (by norm_num) hkpos)
    have h1 : (k : ℚ) * (1 - 1 / (t : ℚ)) * S.card * (2 / k) =
        2 * (1 - 1 / (t : ℚ)) * S.card := by field_simp
    have h2 : (2 * (H.inducedEdges S : ℚ) + (cutAll H S : ℚ)) / k =
        (H.inducedEdges S : ℚ) * (2 / k) + (cutAll H S : ℚ) / k := by ring
    linarith
  · intro h
    have h2 : (2 * (H.inducedEdges S : ℚ) + (cutAll H S : ℚ)) / k =
        (H.inducedEdges S : ℚ) * (2 / k) + (cutAll H S : ℚ) / k := by ring
    have hlt : 2 * (1 - 1 / (t : ℚ)) * S.card < (H.inducedEdges S : ℚ) * (2 / k) := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt (div_pos hkpos (by norm_num : (0 : ℚ) < 2))
    have h1 : 2 * (1 - 1 / (t : ℚ)) * S.card * (k / 2) =
        (k : ℚ) * (1 - 1 / (t : ℚ)) * S.card := by ring
    have h3 : (H.inducedEdges S : ℚ) * (2 / k) * (k / 2) = (H.inducedEdges S : ℚ) := by
      field_simp
    linarith

/-- Averaging argument (Section 5.1 and Lemma 5.9): if `cut_{active}(S) / k < w(S)`, then there
is a color `i ∈ {1, …, k}` with `cut_{active_i}(S) < w(S)`. -/
theorem exists_color_cut_lt_weightSum (H : Multigraph) (c : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (active S : Finset ℕ) (w : ℕ → ℚ)
    (h : (cut H active S : ℚ) / k < weightSum w S) :
    ∃ i ∈ Finset.Icc 1 k, (cut H (active.filter fun j => c j = i) S : ℚ) < weightSum w S := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hsum_le : (∑ i ∈ Finset.Icc 1 k, (cut H (active.filter fun j => c j = i) S : ℚ)) ≤
      (cut H active S : ℚ) := by
    exact_mod_cast sum_color_cut_le_cut H c k active S
  have hlt_mul : (cut H active S : ℚ) < (k : ℚ) * weightSum w S := by
    have := mul_lt_mul_of_pos_left h hkpos
    have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
    rwa [mul_div_cancel₀ _ hkne] at this
  have hsum_lt : (∑ i ∈ Finset.Icc 1 k, (cut H (active.filter fun j => c j = i) S : ℚ)) <
      ∑ _i ∈ Finset.Icc 1 k, weightSum w S := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : k + 1 - 1 = k := by omega
    rw [hcard, nsmul_eq_mul]
    linarith
  by_contra hall
  push Not at hall
  have hge := Finset.sum_le_sum hall
  linarith

/-- Section 5.1 color averaging on all edges of `H`: if `cut_H(S) / k < w(S)`, then
`cut_{F_i}(S) < w(S)` for some color `i ∈ {1, …, k}`. -/
theorem exists_color_cutAll_lt_weightSum (H : Multigraph) (c : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (S : Finset ℕ) (w : ℕ → ℚ)
    (h : (cutAll H S : ℚ) / k < weightSum w S) :
    ∃ i ∈ Finset.Icc 1 k, (cut H (colorEdgeSet H c i) S : ℚ) < weightSum w S :=
  exists_color_cut_lt_weightSum H c hk (Finset.range H.m) S w h

/-- Exact total initial weight identity (from the proof of Lemma 5.2, also used in Lemma 5.10):
`∑_{v ∈ V ∪ {r}} w(v) = 2(n/t + u/k) - 2(1 - 1/t)`. -/
theorem initWeight_sum_eq {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) :
    weightSum (initWeight (graphH G k c) k t) (Finset.range (G.n + 1)) =
      2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k) - 2 * (1 - 1 / (t : ℚ)) := by
  let H := graphH G k c
  have hH_valid : H.IsValid := graphH_isValid hG k c
  have hkne : (k : ℚ) ≠ 0 := by positivity
  have hdeg_nat : ∑ v ∈ Finset.range (G.n + 1), H.degree v = 2 * H.m := by
    simpa [H, graphH_n] using degree_sum_eq_two_mul_m hH_valid
  have hdeg : (∑ v ∈ Finset.range (G.n + 1), (H.degree v : ℚ)) =
      2 * ((k : ℚ) * (G.n : ℚ) + (G.uncolored c : ℚ)) := by
    have hm : H.m = k * G.n + G.uncolored c := graphH_m hG hc
    have hnat : ∑ v ∈ Finset.range (G.n + 1), H.degree v = 2 * (k * G.n + G.uncolored c) := by
      rw [hdeg_nat, hm]
    exact_mod_cast hnat
  unfold weightSum initWeight
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hdeg]
  push_cast
  field_simp
  ring

/-- **Lemma 5.2** (Total weight, Section 5.1):
`∑_{v ∈ V ∪ {r}} w(v) ≤ 2(n/t + u/k)`. -/
theorem lemma_5_2 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t : ℕ} (ht : 1 ≤ t) :
    weightSum (initWeight (graphH G k c) k t) (Finset.range (G.n + 1)) ≤
      2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k) := by
  rw [initWeight_sum_eq hG hk hc t]
  have htpos : (0 : ℚ) < t := by exact_mod_cast ht
  have h1 : (1 : ℚ) / (t : ℚ) ≤ 1 := by
    rw [div_le_iff₀ htpos]
    have : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    linarith
  linarith

end Arboricity.Choose
