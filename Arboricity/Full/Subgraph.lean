module

public import Arboricity.Full.ForestBounds
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists

/-!
# Induced-subgraph helpers and vertex compaction

This file builds on `Multigraph.inducedSubgraph` (`Arboricity/Graph/Relabel.lean`), providing:

* Coloring restriction (`restrictColoring`) and lifting (`liftColoring`) between `G` and
  `G.inducedSubgraph V'`, plus degree and sublist lemmas.
* Vertex compaction (`compactSubgraph G V'`), which renumbers `V'` to `0, …, |V'| - 1` in
  increasing order while keeping the exact edge order of `G.inducedSubgraph V'`, together with
  transport of degrees, forests, colorings, and violating sets.
-/

@[expose] public section

namespace Arboricity.Full

open Multigraph

/-! ## Helpers for `Multigraph.inducedSubgraph` -/

/-- The sorted list of edge indices of `G` with both endpoints in `V'`.
Note that `G.inducedSubgraph V' = G.keepEdges (keptEdgeIndices G V')` by definition. -/
def keptEdgeIndices (G : Multigraph) (V' : Finset ℕ) : List ℕ :=
  (List.range G.m).filter fun j => decide (G.IsInside V' j)

/-- Restrict a coloring `c` of `G` to `G.inducedSubgraph V'` along `keptEdgeIndices`. -/
def restrictColoring (G : Multigraph) (V' : Finset ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  c ((keptEdgeIndices G V')[i]?.getD G.m)

/-- Lift a coloring `c'` of `G.inducedSubgraph V'` back to `G`, leaving edges outside
`G.inducedSubgraph V'` uncolored (`0`). -/
def liftColoring (G : Multigraph) (V' : Finset ℕ) (c' : ℕ → ℕ) (j : ℕ) : ℕ :=
  if G.IsInside V' j then c' ((keptEdgeIndices G V').idxOf j) else 0

lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

lemma keptEdgeIndices_nodup (G : Multigraph) (V' : Finset ℕ) :
    (keptEdgeIndices G V').Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma mem_keptEdgeIndices_iff (G : Multigraph) (V' : Finset ℕ) (j : ℕ) :
    j ∈ keptEdgeIndices G V' ↔ j < G.m ∧ G.IsInside V' j := by
  simp [keptEdgeIndices]

lemma keptEdgeIndices_lt_m (G : Multigraph) (V' : Finset ℕ) :
    ∀ j ∈ keptEdgeIndices G V', j < G.m := fun j hj =>
  ((mem_keptEdgeIndices_iff G V' j).mp hj).1

lemma inducedSubgraph_edges_sublist (G : Multigraph) (V' : Finset ℕ) :
    (G.inducedSubgraph V').edges.Sublist G.edges := by
  rw [Multigraph.inducedSubgraph_edges]
  exact List.filter_sublist

lemma inducedSubgraph_m_le (G : Multigraph) (V' : Finset ℕ) :
    (G.inducedSubgraph V').m ≤ G.m :=
  (inducedSubgraph_edges_sublist G V').length_le

lemma inducedSubgraph_m_eq_kept_length (G : Multigraph) (V' : Finset ℕ) :
    (G.inducedSubgraph V').m = (keptEdgeIndices G V').length :=
  Multigraph.keepEdges_m (keptEdgeIndices_lt_m G V')

lemma inducedSubgraph_getElem? (G : Multigraph) (V' : Finset ℕ) {i : ℕ}
    (hi : i < (keptEdgeIndices G V').length) :
    (G.inducedSubgraph V').edges[i]? = G.edges[(keptEdgeIndices G V')[i]'hi]? :=
  Multigraph.keepEdges_getElem? (keptEdgeIndices_lt_m G V') hi

lemma inducedSubgraph_inducedEdges (G : Multigraph) (V' S : Finset ℕ) :
    (G.inducedSubgraph V').inducedEdges S = G.inducedEdges (S ∩ V') := by
  unfold inducedEdges
  rw [Multigraph.inducedSubgraph_edges, List.countP_filter]
  congr 1; ext e
  simp only [Finset.mem_inter]
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
    by_cases h3 : e.1 ∈ V' <;> by_cases h4 : e.2 ∈ V' <;> simp [h1, h2, h3, h4]

lemma inducedSubgraph_inducedEdges_le (G : Multigraph) (V' S : Finset ℕ) :
    (G.inducedSubgraph V').inducedEdges S ≤ G.inducedEdges S := by
  rw [inducedSubgraph_inducedEdges, inducedEdges_eq_card_filter, inducedEdges_eq_card_filter]
  refine Finset.card_le_card fun j hj => ?_
  have ⟨hm, hin⟩ := Finset.mem_filter.mp hj
  rw [Finset.mem_filter]
  refine ⟨hm, ?_⟩
  obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
  exact Multigraph.isInside_iff.mpr ⟨e, he, (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩

/-- Every violating set of `G.inducedSubgraph V'` is a violating set of `G` (without needing
`S ⊆ V'`). -/
lemma inducedSubgraph_isViolatingSet {G : Multigraph} {V' S : Finset ℕ} {k : ℕ}
    (hS : (G.inducedSubgraph V').IsViolatingSet k S) : G.IsViolatingSet k S :=
  ⟨hS.1, hS.2.1, lt_of_lt_of_le hS.2.2 (inducedSubgraph_inducedEdges_le G V' S)⟩

lemma inducedSubgraph_degree_eq (G : Multigraph) (V' : Finset ℕ) (v : ℕ) :
    (G.inducedSubgraph V').degree v =
      ((Finset.range G.m).filter fun j => G.IsMeeting {v} j ∧ G.IsInside V' j).card := by
  unfold degree Multigraph.m
  rw [Multigraph.inducedSubgraph_edges, List.countP_filter, countP_eq_card_filter_range]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range, IsMeeting, IsInside, Finset.mem_singleton]
  cases G.edges[j]? with
  | none => simp
  | some e => simp [Bool.and_eq_true]

lemma isPartialColoring_restrict {G : Multigraph} {V' : Finset ℕ} {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) :
    (G.inducedSubgraph V').IsPartialColoring k (restrictColoring G V' c) :=
  Multigraph.isPartialColoring_keepEdges (keptEdgeIndices_lt_m G V')
    (keptEdgeIndices_nodup G V') hc

lemma isColoring_restrict {G : Multigraph} {V' : Finset ℕ} {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsColoring k c) :
    (G.inducedSubgraph V').IsColoring k (restrictColoring G V' c) :=
  Multigraph.isColoring_keepEdges (keptEdgeIndices_lt_m G V')
    (keptEdgeIndices_nodup G V') hc

lemma isPartialColoring_lift {G : Multigraph} {V' : Finset ℕ} {k : ℕ} {c' : ℕ → ℕ}
    (hc' : (G.inducedSubgraph V').IsPartialColoring k c') :
    G.IsPartialColoring k (liftColoring G V' c') := by
  refine ⟨fun j hj => ?_, fun col h1 hk => ?_⟩
  · unfold liftColoring
    split_ifs with hin
    · have hmem : j ∈ keptEdgeIndices G V' := (mem_keptEdgeIndices_iff G V' j).mpr ⟨hj, hin⟩
      have hlt : (keptEdgeIndices G V').idxOf j < (G.inducedSubgraph V').m := by
        rw [inducedSubgraph_m_eq_kept_length]
        exact List.idxOf_lt_length_of_mem hmem
      exact hc'.1 _ hlt
    · exact Nat.zero_le k
  · have hF := (Multigraph.isForest_keepEdges_iff (keptEdgeIndices_lt_m G V')
      (keptEdgeIndices_nodup G V')).mp (hc'.2 col h1 hk)
    refine hF.mono fun j hj => ?_
    dsimp only [Set.mem_ofPred_eq, liftColoring] at hj ⊢
    split_ifs at hj with hin
    · have hmem : j ∈ keptEdgeIndices G V' :=
        (mem_keptEdgeIndices_iff G V' j).mpr ⟨hin.lt_m, hin⟩
      have hlt := List.idxOf_lt_length_of_mem hmem
      exact ⟨(keptEdgeIndices G V').idxOf j, hlt, hj, List.getElem_idxOf hlt⟩
    · omega

lemma liftColoring_ne_zero_iff {G : Multigraph} {V' : Finset ℕ} {k : ℕ} {c' : ℕ → ℕ}
    (hc' : (G.inducedSubgraph V').IsColoring k c') {j : ℕ} (hj : j < G.m) :
    liftColoring G V' c' j ≠ 0 ↔ G.IsInside V' j := by
  unfold liftColoring
  split_ifs with hin
  · simp only [hin, iff_true]
    have hmem : j ∈ keptEdgeIndices G V' := (mem_keptEdgeIndices_iff G V' j).mpr ⟨hj, hin⟩
    have hlt : (keptEdgeIndices G V').idxOf j < (G.inducedSubgraph V').m := by
      rw [inducedSubgraph_m_eq_kept_length]
      exact List.idxOf_lt_length_of_mem hmem
    exact hc'.2 _ hlt
  · exact ⟨fun h => absurd rfl h, fun h => absurd h hin⟩

/-- Lifting a complete coloring of `G[V \ A]` gives a coloring of `G` off `A`. -/
lemma isColoringOff_lift {G : Multigraph} (hG : G.IsValid) {A : Finset ℕ} {k : ℕ} {c' : ℕ → ℕ}
    (hc' : (G.inducedSubgraph (Finset.range G.n \ A)).IsColoring k c') :
    G.IsColoringOff k (liftColoring G (Finset.range G.n \ A) c') A := by
  refine ⟨isPartialColoring_lift hc'.1, fun j hj => ?_⟩
  rw [liftColoring_ne_zero_iff hc' hj, isInside_sdiff_iff_not_isMeeting hG A hj]

/-! ## Compacted subgraph renumbering `V'` to `0, …, |V'| - 1` -/

/-- The sorted list of vertices of `V'`, giving the bijection `0, …, |V'| - 1 ↔ V'`. -/
def compactVerts (V' : Finset ℕ) : List ℕ :=
  V'.sort (· ≤ ·)

/-- `G[V']` with vertices renumbered to `0, …, |V'| - 1` in increasing order, keeping the edge
order of `G.inducedSubgraph V'`. -/
def compactSubgraph (G : Multigraph) (V' : Finset ℕ) : Multigraph :=
  ⟨V'.card, (G.inducedSubgraph V').edges.map fun e =>
    ((compactVerts V').idxOf e.1, (compactVerts V').idxOf e.2)⟩

lemma compactVerts_length (V' : Finset ℕ) : (compactVerts V').length = V'.card :=
  Finset.length_sort _

lemma compactVerts_nodup (V' : Finset ℕ) : (compactVerts V').Nodup :=
  Finset.sort_nodup _ _

lemma mem_compactVerts_iff (V' : Finset ℕ) (v : ℕ) : v ∈ compactVerts V' ↔ v ∈ V' :=
  Finset.mem_sort _

lemma compactSubgraph_n (G : Multigraph) (V' : Finset ℕ) :
    (compactSubgraph G V').n = V'.card := rfl

lemma compactSubgraph_m (G : Multigraph) (V' : Finset ℕ) :
    (compactSubgraph G V').m = (G.inducedSubgraph V').m := by
  simp [compactSubgraph, Multigraph.m]

lemma compactSubgraph_isValid {G : Multigraph} (hG : G.IsValid) (V' : Finset ℕ) :
    (compactSubgraph G V').IsValid := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  rw [Multigraph.inducedSubgraph_edges] at he₀
  have ⟨he₀_mem, hdec⟩ := List.mem_filter.mp he₀
  have ⟨h1, h2⟩ := of_decide_eq_true hdec
  have hv := hG e₀ he₀_mem
  have hm1 : e₀.1 ∈ compactVerts V' := (mem_compactVerts_iff V' _).mpr h1
  have hm2 : e₀.2 ∈ compactVerts V' := (mem_compactVerts_iff V' _).mpr h2
  have hlt1 : (compactVerts V').idxOf e₀.1 < V'.card := by
    rw [← compactVerts_length]; exact List.idxOf_lt_length_of_mem hm1
  have hlt2 : (compactVerts V').idxOf e₀.2 < V'.card := by
    rw [← compactVerts_length]; exact List.idxOf_lt_length_of_mem hm2
  refine ⟨hlt1, hlt2, fun heq => hv.2.2 ?_⟩
  dsimp only at heq
  have h1' : (compactVerts V').idxOf e₀.1 < (compactVerts V').length := by
    rwa [compactVerts_length]
  have h2' : (compactVerts V').idxOf e₀.2 < (compactVerts V').length := by
    rwa [compactVerts_length]
  calc e₀.1 = (compactVerts V')[(compactVerts V').idxOf e₀.1]'h1' := (List.getElem_idxOf h1').symm
    _ = (compactVerts V')[(compactVerts V').idxOf e₀.2]'h2' := by simp only [heq]
    _ = e₀.2 := List.getElem_idxOf h2'

lemma compactSubgraph_degree (G : Multigraph) (V' : Finset ℕ) {i : ℕ} (hi : i < V'.card) :
    (compactSubgraph G V').degree i =
      (G.inducedSubgraph V').degree ((compactVerts V')[i]'(by rwa [compactVerts_length])) := by
  have hi' : i < (compactVerts V').length := by rwa [compactVerts_length]
  unfold degree compactSubgraph
  rw [List.countP_map]
  refine List.countP_congr fun e he => ?_
  rw [Multigraph.inducedSubgraph_edges] at he
  have ⟨_, hdec⟩ := List.mem_filter.mp he
  have ⟨h1, h2⟩ := of_decide_eq_true hdec
  have hm1 : e.1 ∈ compactVerts V' := (mem_compactVerts_iff V' _).mpr h1
  have hm2 : e.2 ∈ compactVerts V' := (mem_compactVerts_iff V' _).mpr h2
  have hiff1 : (compactVerts V').idxOf e.1 = i ↔ e.1 = (compactVerts V')[i]'hi' := by
    constructor
    · intro h
      have hlt := List.idxOf_lt_length_of_mem hm1
      calc e.1 = (compactVerts V')[(compactVerts V').idxOf e.1]'hlt := (List.getElem_idxOf hlt).symm
        _ = (compactVerts V')[i]'hi' := by simp [h]
    · intro h; rw [h]; exact (compactVerts_nodup V').idxOf_getElem i hi'
  have hiff2 : (compactVerts V').idxOf e.2 = i ↔ e.2 = (compactVerts V')[i]'hi' := by
    constructor
    · intro h
      have hlt := List.idxOf_lt_length_of_mem hm2
      calc e.2 = (compactVerts V')[(compactVerts V').idxOf e.2]'hlt := (List.getElem_idxOf hlt).symm
        _ = (compactVerts V')[i]'hi' := by simp [h]
    · intro h; rw [h]; exact (compactVerts_nodup V').idxOf_getElem i hi'
  simp [hiff1, hiff2]

lemma compactSubgraph_isForest_iff {G : Multigraph} (hG : G.IsValid) (V' : Finset ℕ) (F : Set ℕ) :
    (compactSubgraph G V').IsForest F ↔ (G.inducedSubgraph V').IsForest F := by
  -- Use `Multigraph.mapVerts` with an injection on `{v | v < G.n}` that agrees with `idxOf` on `V'`.
  let φ : ℕ → ℕ := fun v => if v ∈ V' then (compactVerts V').idxOf v else V'.card + v
  have hedges : (compactSubgraph G V').edges = ((G.inducedSubgraph V').mapVerts φ).edges := by
    unfold compactSubgraph Multigraph.mapVerts
    dsimp only
    refine List.map_congr_left fun e he => ?_
    rw [Multigraph.inducedSubgraph_edges] at he
    have ⟨h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    simp [φ, h1, h2]
  have hinj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    by_cases ha : a ∈ V' <;> by_cases hb : b ∈ V'
    · simp only [ha, hb, ↓reduceIte] at hab
      have hma : a ∈ compactVerts V' := (mem_compactVerts_iff V' a).mpr ha
      have hmb : b ∈ compactVerts V' := (mem_compactVerts_iff V' b).mpr hb
      have hla := List.idxOf_lt_length_of_mem hma
      have hlb := List.idxOf_lt_length_of_mem hmb
      calc a = (compactVerts V')[(compactVerts V').idxOf a]'hla := (List.getElem_idxOf hla).symm
        _ = (compactVerts V')[(compactVerts V').idxOf b]'hlb := by simp only [hab]
        _ = b := List.getElem_idxOf hlb
    · simp only [ha, hb, ↓reduceIte] at hab
      have hlt : (compactVerts V').idxOf a < V'.card := by
        rw [← compactVerts_length]
        exact List.idxOf_lt_length_of_mem ((mem_compactVerts_iff V' a).mpr ha)
      omega
    · simp only [ha, hb, ↓reduceIte] at hab
      have hlt : (compactVerts V').idxOf b < V'.card := by
        rw [← compactVerts_length]
        exact List.idxOf_lt_length_of_mem ((mem_compactVerts_iff V' b).mpr hb)
      omega
    · simp only [ha, hb, ↓reduceIte] at hab
      omega
  rw [Multigraph.isForest_of_edges_eq hedges,
    Multigraph.isForest_mapVerts_iff_of_inj (Multigraph.inducedSubgraph_isValid hG V') hinj]

lemma compactSubgraph_isPartialColoring_iff {G : Multigraph} (hG : G.IsValid)
    (V' : Finset ℕ) (k : ℕ) (c : ℕ → ℕ) :
    (compactSubgraph G V').IsPartialColoring k c ↔ (G.inducedSubgraph V').IsPartialColoring k c := by
  unfold IsPartialColoring
  simp only [compactSubgraph_m, compactSubgraph_isForest_iff hG]

lemma compactSubgraph_isColoring_iff {G : Multigraph} (hG : G.IsValid)
    (V' : Finset ℕ) (k : ℕ) (c : ℕ → ℕ) :
    (compactSubgraph G V').IsColoring k c ↔ (G.inducedSubgraph V').IsColoring k c := by
  unfold IsColoring
  simp only [compactSubgraph_isPartialColoring_iff hG, compactSubgraph_m]

lemma compactSubgraph_inducedEdges (G : Multigraph) (V' : Finset ℕ) {S : Finset ℕ}
    (hS : S ⊆ Finset.range V'.card) :
    (compactSubgraph G V').inducedEdges S =
      G.inducedEdges (S.image fun i => (compactVerts V').getD i 0) := by
  have hsub : S.image (fun i => (compactVerts V').getD i 0) ⊆ V' := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hilt : i < (compactVerts V').length := by
      rw [compactVerts_length]; exact Finset.mem_range.mp (hS hi)
    rw [list_getD_eq_getElem _ _ hilt]
    exact (mem_compactVerts_iff V' _).mp (List.getElem_mem hilt)
  rw [← Multigraph.inducedEdges_inducedSubgraph hsub]
  unfold inducedEdges compactSubgraph
  rw [List.countP_map]
  refine List.countP_congr fun e he => ?_
  rw [Multigraph.inducedSubgraph_edges] at he
  have ⟨_, hdec⟩ := List.mem_filter.mp he
  have ⟨h1, h2⟩ := of_decide_eq_true hdec
  have hm1 : e.1 ∈ compactVerts V' := (mem_compactVerts_iff V' _).mpr h1
  have hm2 : e.2 ∈ compactVerts V' := (mem_compactVerts_iff V' _).mpr h2
  have hmem_iff : ∀ v, v ∈ compactVerts V' →
      ((compactVerts V').idxOf v ∈ S ↔ v ∈ S.image fun i => (compactVerts V').getD i 0) := by
    intro v hv
    have hlt := List.idxOf_lt_length_of_mem hv
    constructor
    · intro h
      refine Finset.mem_image.mpr ⟨(compactVerts V').idxOf v, h, ?_⟩
      rw [list_getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    · intro h
      obtain ⟨i, hi, hget⟩ := Finset.mem_image.mp h
      have hi' : i < (compactVerts V').length := by
        rw [compactVerts_length]; exact Finset.mem_range.mp (hS hi)
      rw [list_getD_eq_getElem _ _ hi'] at hget
      rw [← hget, (compactVerts_nodup V').idxOf_getElem i hi']
      exact hi
  simp [hmem_iff e.1 hm1, hmem_iff e.2 hm2]

/-- Every violating set of `compactSubgraph G V'` maps to a violating set of `G`. -/
lemma compactSubgraph_isViolatingSet {G : Multigraph} {V' S : Finset ℕ} {k : ℕ}
    (hV' : V' ⊆ Finset.range G.n) (hS : (compactSubgraph G V').IsViolatingSet k S) :
    G.IsViolatingSet k (S.image fun i => (compactVerts V').getD i 0) := by
  have hSsub : S ⊆ Finset.range V'.card := hS.1
  have hinj : Set.InjOn (fun i => (compactVerts V').getD i 0) (S : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a < (compactVerts V').length := by
      rw [compactVerts_length]; exact Finset.mem_range.mp (hSsub ha)
    have hb' : b < (compactVerts V').length := by
      rw [compactVerts_length]; exact Finset.mem_range.mp (hSsub hb)
    dsimp only at heq
    rw [list_getD_eq_getElem _ _ ha', list_getD_eq_getElem _ _ hb'] at heq
    have hfin : (⟨a, ha'⟩ : Fin (compactVerts V').length) = ⟨b, hb'⟩ :=
      (List.nodup_iff_injective_getElem.mp (compactVerts_nodup V')) heq
    exact congrArg Fin.val hfin
  have hcard : (S.image fun i => (compactVerts V').getD i 0).card = S.card :=
    Finset.card_image_of_injOn hinj
  refine ⟨?_, by rw [hcard]; exact hS.2.1, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi' : i < (compactVerts V').length := by
      rw [compactVerts_length]; exact Finset.mem_range.mp (hSsub hi)
    rw [list_getD_eq_getElem _ _ hi']
    exact hV' ((mem_compactVerts_iff V' _).mp (List.getElem_mem hi'))
  · rw [hcard, ← compactSubgraph_inducedEdges G V' hSsub]
    exact hS.2.2

end Arboricity.Full
