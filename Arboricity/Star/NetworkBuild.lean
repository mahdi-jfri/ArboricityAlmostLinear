module

public import Arboricity.Star.OldTrees
import Mathlib.Data.Finset.Prod

/-!
# Active nodes, arcs, size bounds, and canonical construction of the Table 1 network

This file establishes the structural properties and existence of the flow network of Table 1
(Section 3.1):

* `activeVerts` and `activeColorPairs`: finite sets of active vertex nodes and active color
  nodes, each of cardinality at most `2m`;
* `activeTableArcs`: the finite set of all active Table 1 arcs, in bijection with
  `0, …, S.net.arcs.length - 1` for every `S : StarNetwork H k r c`;
* `starNetwork_arcs_ge`, `starNetwork_arcs_le`: between `2m` and `8m` arcs;
* `starNetwork_isFlowNetwork`, `starNetwork_maxAbs_le`: no isolated nodes, and all supplies,
  capacities and costs have absolute value at most `(m + 1)^2 ≤ (a + 1)^2`;
* `StarNetwork.ofLists` and `canonicalStarNetwork`: constructing a concrete `StarNetwork` from
  any nodup lists of active vertices and active color pairs, showing `StarNetwork` is nonempty.
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Active vertex sets, color-pair sets, and Table 1 arc sets -/

@[expose] public section

/-- Vertices `v ≠ r` of `H` meeting at least one edge of `H`. -/
def activeVerts (H : Multigraph) (r : ℕ) : Finset ℕ :=
  (Finset.range H.n).filter fun v => v ≠ r ∧ HasIncidentEdge H v

/-- Pairs `(v, j)` with `v < H.n`, `1 ≤ j ≤ k`, and an old edge of old color `j` at `v`. -/
def activeColorPairs (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range H.n ×ˢ Finset.Icc 1 k).filter fun p => HasOldColorAt H r c p.1 p.2

/-- The set of all active abstract Table 1 arcs for `(H, k, r, c)`. -/
def activeTableArcs (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) : Finset TableArc :=
  ((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e).image TableArc.oldFst ∪
  ((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e).image TableArc.oldSnd ∪
  ((Finset.range H.m).filter fun e => H.IsMeeting {r} e).image TableArc.newAccept ∪
  ((Finset.range H.m).filter fun e => H.IsMeeting {r} e).image TableArc.newReject ∪
  (activeColorPairs H k r c).image (fun p => TableArc.colorFree p.1 p.2) ∪
  (activeColorPairs H k r c).image (fun p => TableArc.colorPaid p.1 p.2) ∪
  (activeVerts H r).image TableArc.vertexSink

end

public section

lemma mem_activeVerts_iff {H : Multigraph} (hH : H.IsValid) {r v : ℕ} :
    v ∈ activeVerts H r ↔ v ≠ r ∧ HasIncidentEdge H v := by
  simp only [activeVerts, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, e, he, hmeet⟩
  rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩
  · exact h1 ▸ edgeFst_lt hH he
  · exact h2 ▸ edgeSnd_lt hH he

lemma mem_activeColorPairs_iff {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {v j : ℕ} :
    (v, j) ∈ activeColorPairs H k r c ↔ HasOldColorAt H r c v j := by
  simp only [activeColorPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨e, he, hnotr, rfl, hmeet⟩
  refine ⟨?_, color_pos_of_isOldEdge hc ⟨he, hnotr⟩, color_le_of_isOldEdge hc ⟨he, hnotr⟩⟩
  rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩
  · exact h1 ▸ edgeFst_lt hH he
  · exact h2 ▸ edgeSnd_lt hH he

lemma hasOldColorAt_ne_root {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {v j : ℕ}
    (h : HasOldColorAt H r c v j) : v ≠ r := by
  rcases h with ⟨e, he, hnotr, _, hmeet⟩
  intro hvr
  exact hnotr (hvr ▸ hmeet)

lemma hasOldColorAt_hasIncidentEdge {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {v j : ℕ}
    (h : HasOldColorAt H r c v j) : HasIncidentEdge H v := by
  rcases h with ⟨e, he, _, _, hmeet⟩
  exact ⟨e, he, hmeet⟩

lemma mem_activeTableArcs_iff {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {a : TableArc} :
    a ∈ activeTableArcs H k r c ↔ a.Active H r c := by
  unfold activeTableArcs
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  cases a with
  | oldFst e =>
    simp [TableArc.Active, IsOldEdge]
  | oldSnd e =>
    simp [TableArc.Active, IsOldEdge]
  | newAccept e =>
    simp [TableArc.Active, IsNewEdge]
  | newReject e =>
    simp [TableArc.Active, IsNewEdge]
  | colorFree v j =>
    simp [TableArc.Active, mem_activeColorPairs_iff hH hc]
  | colorPaid v j =>
    simp [TableArc.Active, mem_activeColorPairs_iff hH hc]
  | vertexSink v =>
    simp [TableArc.Active, mem_activeVerts_iff hH]

lemma activeVerts_card_le {H : Multigraph} (r : ℕ) :
    (activeVerts H r).card ≤ 2 * H.m := by
  have hsub : activeVerts H r ⊆
      (Finset.range H.m).image (edgeFst H) ∪ (Finset.range H.m).image (edgeSnd H) := by
    intro v hv
    have ⟨_, e, he, hmeet⟩ := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩
    · exact Or.inl ⟨e, Finset.mem_range.mpr he, h1⟩
    · exact Or.inr ⟨e, Finset.mem_range.mpr he, h2⟩
  calc (activeVerts H r).card
      ≤ ((Finset.range H.m).image (edgeFst H) ∪ (Finset.range H.m).image (edgeSnd H)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range H.m).image (edgeFst H)).card +
        ((Finset.range H.m).image (edgeSnd H)).card := Finset.card_union_le _ _
    _ ≤ (Finset.range H.m).card + (Finset.range H.m).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * H.m := by rw [Finset.card_range]; omega

lemma activeColorPairs_card_le {H : Multigraph} (k r : ℕ) (c : ℕ → ℕ) :
    (activeColorPairs H k r c).card ≤ 2 * H.m := by
  have hsub : activeColorPairs H k r c ⊆
      (Finset.range H.m).image (fun e => (edgeFst H e, c e)) ∪
      (Finset.range H.m).image (fun e => (edgeSnd H e, c e)) := by
    rintro ⟨v, j⟩ hp
    have ⟨e, he, _, hce, hmeet⟩ := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩
    · exact Or.inl ⟨e, Finset.mem_range.mpr he, Prod.ext h1 hce⟩
    · exact Or.inr ⟨e, Finset.mem_range.mpr he, Prod.ext h2 hce⟩
  calc (activeColorPairs H k r c).card
      ≤ ((Finset.range H.m).image (fun e => (edgeFst H e, c e)) ∪
          (Finset.range H.m).image (fun e => (edgeSnd H e, c e))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range H.m).image (fun e => (edgeFst H e, c e))).card +
        ((Finset.range H.m).image (fun e => (edgeSnd H e, c e))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.range H.m).card + (Finset.range H.m).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * H.m := by rw [Finset.card_range]; omega

lemma activeTableArcs_card (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) :
    (activeTableArcs H k r c).card =
      2 * H.m + 2 * (activeColorPairs H k r c).card + (activeVerts H r).card := by
  unfold activeTableArcs
  set Eold := (Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e
  set Enew := (Finset.range H.m).filter fun e => H.IsMeeting {r} e
  have hdisj : ∀ (A B : Finset TableArc),
      (∀ x ∈ A, ∀ y ∈ B, x ≠ y) → (A ∪ B).card = A.card + B.card :=
    fun A B h => Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a ha hb => h a ha a hb rfl)
  rw [hdisj _ _ (by
        intro x hx y hy; simp only [Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
          exact TableArc.noConfusion),
      hdisj _ _ (by
        intro x hx y hy; simp only [Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
          exact TableArc.noConfusion),
      hdisj _ _ (by
        intro x hx y hy; simp only [Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
          exact TableArc.noConfusion),
      hdisj _ _ (by
        intro x hx y hy; simp only [Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
          exact TableArc.noConfusion),
      hdisj _ _ (by
        intro x hx y hy; simp only [Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;>
          exact TableArc.noConfusion),
      hdisj _ _ (by
        intro x hx y hy; simp only [Finset.mem_image] at hx hy
        rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩
        exact TableArc.noConfusion)]
  rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl),
      Finset.card_image_of_injective _ (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hpart : Enew.card + Eold.card = H.m := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range H.m)
      (p := fun e => H.IsMeeting {r} e)
    rw [Finset.card_range] at h
    exact h
  omega

lemma starNetwork_arcs_length_eq {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c) :
    S.net.arcs.length = (activeTableArcs H k r c).card := by
  have hbij : (Finset.range S.net.arcs.length).card = (activeTableArcs H k r c).card := by
    refine Finset.card_bij (fun i _ => S.arcOf i) ?_ ?_ ?_
    · intro i hi
      exact (mem_activeTableArcs_iff hH hc).mpr (S.arcOf_active i (Finset.mem_range.mp hi))
    · intro i hi j hj heq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rw [← S.arcId_arcOf i hi', ← S.arcId_arcOf j hj', heq]
    · intro a ha
      have hact := (mem_activeTableArcs_iff hH hc).mp ha
      exact ⟨S.arcId a, Finset.mem_range.mpr (S.arcId_lt a hact), S.arcOf_arcId a hact⟩
  simpa [Finset.card_range] using hbij

/-- Arc count lower bound of Lemma 3.1: `2m ≤ |arcs|`. -/
lemma starNetwork_arcs_ge {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c) :
    2 * H.m ≤ S.net.arcs.length := by
  rw [starNetwork_arcs_length_eq hH hc S, activeTableArcs_card]
  omega

/-- Arc count upper bound of Lemma 3.1: `|arcs| ≤ 8m`. -/
lemma starNetwork_arcs_le {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c) :
    S.net.arcs.length ≤ 8 * H.m := by
  rw [starNetwork_arcs_length_eq hH hc S, activeTableArcs_card]
  have h1 := activeColorPairs_card_le (H := H) k r c
  have h2 := activeVerts_card_le (H := H) r
  omega

/-! ### `IsFlowNetwork` and `maxAbs` bounds -/

lemma tableArc_tailNode_active {H : Multigraph} {r : ℕ} {c : ℕ → ℕ}
    {a : TableArc} (ha : a.Active H r c) : a.tailNode.Active H r c := by
  cases a with
  | oldFst e | oldSnd e | newAccept e | newReject e => exact ha.1
  | colorFree v j | colorPaid v j => exact ha
  | vertexSink v => exact ha

lemma tableArc_headNode_active {H : Multigraph} (hH : H.IsValid) {r : ℕ} {c : ℕ → ℕ}
    {a : TableArc} (ha : a.Active H r c) : (a.headNode H r c).Active H r c := by
  cases a with
  | oldFst e =>
    exact ⟨e, ha.1, ha.2, rfl, isMeeting_singleton_iff.mpr ⟨ha.1, Or.inl rfl⟩⟩
  | oldSnd e =>
    exact ⟨e, ha.1, ha.2, rfl, isMeeting_singleton_iff.mpr ⟨ha.1, Or.inr rfl⟩⟩
  | newAccept e =>
    exact ⟨newEdgeOther_ne_root hH ha, e, ha.1, newEdgeOther_isMeeting ha⟩
  | newReject _ => trivial
  | colorFree v j | colorPaid v j =>
    exact ⟨hasOldColorAt_ne_root ha, hasOldColorAt_hasIncidentEdge ha⟩
  | vertexSink _ => trivial

/-- Every `StarNetwork` for `H` with `H.m ≥ 1` is a valid `IsFlowNetwork` (every arc endpoint
is a node, and every node meets at least one arc). -/
lemma starNetwork_isFlowNetwork {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hm : 1 ≤ H.m) (S : StarNetwork H k r c) : S.net.IsFlowNetwork := by
  constructor
  · intro arc harc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp harc
    rw [S.arc_eq i hi]
    have hact := S.arcOf_active i hi
    exact ⟨S.nodeId_lt _ (tableArc_tailNode_active hact),
      S.nodeId_lt _ (tableArc_headNode_active hH hact)⟩
  · intro u hu
    have hact := S.nodeOf_active u hu
    cases hx : S.nodeOf u with
    | edge e =>
      rw [hx] at hact
      by_cases hnew : H.IsMeeting {r} e
      · have ha : (TableArc.newAccept e).Active H r c := ⟨hact, hnew⟩
        refine ⟨S.net.arcs[S.arcId (.newAccept e)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
        rw [S.arc_eq _ (S.arcId_lt _ ha), S.arcOf_arcId _ ha]
        simp only [TableArc.toArc, TableArc.tailNode, ← hx, S.nodeId_nodeOf u hu]
      · have ha : (TableArc.oldFst e).Active H r c := ⟨hact, hnew⟩
        refine ⟨S.net.arcs[S.arcId (.oldFst e)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
        rw [S.arc_eq _ (S.arcId_lt _ ha), S.arcOf_arcId _ ha]
        simp only [TableArc.toArc, TableArc.tailNode, ← hx, S.nodeId_nodeOf u hu]
    | sink =>
      have h0 : 0 < H.m := by omega
      have hne : edgeFst H 0 ≠ edgeSnd H 0 := edgeFst_ne_edgeSnd hH h0
      have hv_ex : ∃ v, v ≠ r ∧ HasIncidentEdge H v := by
        by_cases h1 : edgeFst H 0 = r
        · exact ⟨edgeSnd H 0, fun h => hne (h1.trans h.symm),
            0, h0, isMeeting_singleton_iff.mpr ⟨h0, Or.inr rfl⟩⟩
        · exact ⟨edgeFst H 0, h1, 0, h0, isMeeting_singleton_iff.mpr ⟨h0, Or.inl rfl⟩⟩
      obtain ⟨v, hvr, hvinc⟩ := hv_ex
      have ha : (TableArc.vertexSink v).Active H r c := ⟨hvr, hvinc⟩
      refine ⟨S.net.arcs[S.arcId (.vertexSink v)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inr ?_⟩
      rw [S.arc_eq _ (S.arcId_lt _ ha), S.arcOf_arcId _ ha]
      simp only [TableArc.toArc, TableArc.headNode, ← hx, S.nodeId_nodeOf u hu]
    | vertex v =>
      rw [hx] at hact
      have ha : (TableArc.vertexSink v).Active H r c := hact
      refine ⟨S.net.arcs[S.arcId (.vertexSink v)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
      rw [S.arc_eq _ (S.arcId_lt _ ha), S.arcOf_arcId _ ha]
      simp only [TableArc.toArc, TableArc.tailNode, ← hx, S.nodeId_nodeOf u hu]
    | color v j =>
      rw [hx] at hact
      have ha : (TableArc.colorFree v j).Active H r c := hact
      refine ⟨S.net.arcs[S.arcId (.colorFree v j)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
      rw [S.arc_eq _ (S.arcId_lt _ ha), S.arcOf_arcId _ ha]
      simp only [TableArc.toArc, TableArc.tailNode, ← hx, S.nodeId_nodeOf u hu]

private lemma foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Parameter magnitude bound of Lemma 3.1: every supply, capacity, and cost has absolute value
at most `(m + 1)^2` when `k < m`. -/
lemma starNetwork_maxAbs_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hkm : k < H.m) (S : StarNetwork H k r c) :
    S.net.maxAbs ≤ (H.m + 1) ^ 2 := by
  unfold Network.maxAbs
  apply foldr_max_le
  intro x hx
  rw [List.mem_append, List.mem_map, List.mem_map] at hx
  rcases hx with ⟨arc, harc, rfl⟩ | ⟨sup, hsup, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp harc
    rw [S.arc_eq i hi]
    apply max_le
    · cases S.arcOf i with
      | oldFst _ | oldSnd _ | newAccept _ | newReject _ | colorFree _ _ =>
        simp only [TableArc.toArc, TableArc.capacity]; nlinarith
      | colorPaid _ _ =>
        simp only [TableArc.toArc, TableArc.capacity]; nlinarith
      | vertexSink _ =>
        simp only [TableArc.toArc, TableArc.capacity]; nlinarith
    · cases S.arcOf i with
      | oldFst _ | oldSnd _ | newAccept _ | colorFree _ _ | vertexSink _ =>
        simp [TableArc.toArc, TableArc.cost]
      | newReject _ =>
        simp only [TableArc.toArc, TableArc.cost]
        have : ((H.m + 1) ^ 2 : ℤ).natAbs = (H.m + 1) ^ 2 := by
          norm_cast
        rw [this]
      | colorPaid v j =>
        simp only [TableArc.toArc, TableArc.cost, Int.natAbs_natCast]
        have hle := colorCost_le H r c j v
        nlinarith
  · obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hsup
    rw [S.supply_eq u hu]
    cases S.nodeOf u with
    | edge _ => simp only [Node.supply, Int.natAbs_one]; nlinarith
    | sink =>
      simp only [Node.supply, Int.natAbs_neg, Int.natAbs_natCast]
      nlinarith
    | vertex _ | color _ _ => simp [Node.supply]

/-! ### Constructing a concrete `StarNetwork` from nodup active lists -/

/-- Build a `StarNetwork` from any nodup list `verts` of active vertices and any nodup list
`colors` of active `(v, j)` color pairs. Edge nodes are `0, …, m - 1`, sink is `m`, followed by
vertex nodes and color nodes; edge `e`'s two arcs sit at `2 * e` and `2 * e + 1`. -/
noncomputable def StarNetwork.ofLists {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (verts : List ℕ) (hverts_nd : verts.Nodup)
    (hverts_mem : ∀ v, v ∈ verts ↔ v ≠ r ∧ HasIncidentEdge H v)
    (colors : List (ℕ × ℕ)) (hcolors_nd : colors.Nodup)
    (hcolors_mem : ∀ p, p ∈ colors ↔ HasOldColorAt H r c p.1 p.2) :
    StarNetwork H k r c :=
  let nodesList : List Node :=
    (List.range H.m).map Node.edge ++ [Node.sink] ++
      verts.map Node.vertex ++ colors.map (fun p => Node.color p.1 p.2)
  let nodeId : Node → ℕ := fun x => nodesList.idxOf x
  let nodeOf : ℕ → Node := fun u => nodesList.getD u .sink
  let arcsList : List TableArc :=
    (List.range H.m).flatMap (fun e =>
      if ¬ H.IsMeeting {r} e then [.oldFst e, .oldSnd e] else [.newAccept e, .newReject e]) ++
    colors.flatMap (fun p => [.colorFree p.1 p.2, .colorPaid p.1 p.2]) ++
    verts.map TableArc.vertexSink
  let arcId : TableArc → ℕ := fun a => arcsList.idxOf a
  let arcOf : ℕ → TableArc := fun i => arcsList.getD i (.oldFst 0)
  have hnodes_nd : nodesList.Nodup := by
    have h1 : ((List.range H.m).map Node.edge).Nodup :=
      List.nodup_range.map (fun _ _ h => by cases h; rfl)
    have h2 : (verts.map Node.vertex).Nodup :=
      hverts_nd.map (fun _ _ h => by cases h; rfl)
    have h3 : (colors.map (fun p => Node.color p.1 p.2)).Nodup :=
      hcolors_nd.map (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
    simp only [nodesList, List.nodup_append]
    refine ⟨⟨⟨h1, List.nodup_singleton _, by simp⟩, h2, ?_⟩, h3, ?_⟩
    · intro x hx y hy
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, rfl⟩ | rfl <;> exact Node.noConfusion
    · intro x hx y hy
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ((⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩) <;> exact Node.noConfusion
  have hnodes_mem : ∀ x : Node, x ∈ nodesList ↔ x.Active H r c := by
    intro x
    simp only [nodesList, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    cases x with
    | edge e => simp [Node.Active]
    | sink => simp [Node.Active]
    | vertex v => simp [Node.Active, hverts_mem]
    | color v j =>
      simpa [Node.Active] using hcolors_mem (v, j)
  have harcs_nd : arcsList.Nodup := by
    have h1 : ((List.range H.m).flatMap (fun e =>
        if ¬ H.IsMeeting {r} e then [TableArc.oldFst e, TableArc.oldSnd e]
        else [TableArc.newAccept e, TableArc.newReject e])).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun e _ => by split_ifs <;> simp, ?_⟩
      refine List.nodup_range.imp fun {a b} hne x hx1 hx2 => ?_
      dsimp only at hx1 hx2
      split_ifs at hx1 hx2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2 <;>
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h <;> exact hne rfl
    have h2 : (colors.flatMap (fun p => [TableArc.colorFree p.1 p.2, TableArc.colorPaid p.1 p.2])).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun p _ => by simp, ?_⟩
      refine hcolors_nd.imp fun {p q} hne x hx1 hx2 => ?_
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h <;> exact hne rfl
    have h3 : (verts.map TableArc.vertexSink).Nodup :=
      hverts_nd.map (fun _ _ h => by cases h; rfl)
    simp only [arcsList, List.nodup_append]
    refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
    · intro x hx1 y hy2
      simp only [List.mem_flatMap] at hx1 hy2
      rcases hx1 with ⟨e, _, he⟩
      rcases hy2 with ⟨p, _, hp⟩
      intro hxy; subst hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      split_ifs at he <;> rcases hp with rfl | rfl <;> simp at he
    · intro x hx1 y hy2
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hx1 hy2
      rcases hy2 with ⟨v, _, rfl⟩
      intro hxy; subst hxy
      rcases hx1 with ⟨e, _, he⟩ | ⟨p, _, hp⟩
      · split_ifs at he <;> simp at he
      · simp at hp
  have harcs_mem : ∀ a : TableArc, a ∈ arcsList ↔ a.Active H r c := by
    intro a
    simp only [arcsList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    cases a with
    | oldFst e =>
      constructor
      · rintro ((⟨e', he', h⟩ | ⟨p, _, h⟩) | ⟨v, _, h⟩)
        · by_cases hmeet : H.IsMeeting {r} e'
          · simp [hmeet] at h
          · simp only [hmeet, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, TableArc.oldFst.injEq, reduceCtorEq] at h
            subst h; exact ⟨he', hmeet⟩
        · simp at h
        · cases h
      · intro ⟨he, hn⟩
        exact Or.inl (Or.inl ⟨e, he, by simp [hn]⟩)
    | oldSnd e =>
      constructor
      · rintro ((⟨e', he', h⟩ | ⟨p, _, h⟩) | ⟨v, _, h⟩)
        · by_cases hmeet : H.IsMeeting {r} e'
          · simp [hmeet] at h
          · simp only [hmeet, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, TableArc.oldSnd.injEq, reduceCtorEq, false_or] at h
            subst h; exact ⟨he', hmeet⟩
        · simp at h
        · cases h
      · intro ⟨he, hn⟩
        exact Or.inl (Or.inl ⟨e, he, by simp [hn]⟩)
    | newAccept e =>
      constructor
      · rintro ((⟨e', he', h⟩ | ⟨p, _, h⟩) | ⟨v, _, h⟩)
        · by_cases hmeet : H.IsMeeting {r} e'
          · simp only [hmeet, not_true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, TableArc.newAccept.injEq, reduceCtorEq] at h
            subst h; exact ⟨he', hmeet⟩
          · simp [hmeet] at h
        · simp at h
        · cases h
      · intro ⟨he, hm⟩
        exact Or.inl (Or.inl ⟨e, he, by simp [hm]⟩)
    | newReject e =>
      constructor
      · rintro ((⟨e', he', h⟩ | ⟨p, _, h⟩) | ⟨v, _, h⟩)
        · by_cases hmeet : H.IsMeeting {r} e'
          · simp only [hmeet, not_true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, TableArc.newReject.injEq, reduceCtorEq, false_or] at h
            subst h; exact ⟨he', hmeet⟩
          · simp [hmeet] at h
        · simp at h
        · cases h
      · intro ⟨he, hm⟩
        exact Or.inl (Or.inl ⟨e, he, by simp [hm]⟩)
    | colorFree v j =>
      constructor
      · rintro ((⟨e', _, h⟩ | ⟨p, hp, h⟩) | ⟨v', _, h⟩)
        · split_ifs at h <;> simp at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
          exact (hcolors_mem _).mp hp
        · cases h
      · intro h
        exact Or.inl (Or.inr ⟨(v, j), (hcolors_mem _).mpr h, by simp⟩)
    | colorPaid v j =>
      constructor
      · rintro ((⟨e', _, h⟩ | ⟨p, hp, h⟩) | ⟨v', _, h⟩)
        · split_ifs at h <;> simp at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
          exact (hcolors_mem _).mp hp
        · cases h
      · intro h
        exact Or.inl (Or.inr ⟨(v, j), (hcolors_mem _).mpr h, by simp⟩)
    | vertexSink v =>
      constructor
      · rintro ((⟨e', _, h⟩ | ⟨p, _, h⟩) | ⟨v', hv', h⟩)
        · split_ifs at h <;> simp at h
        · simp at h
        · cases h; exact (hverts_mem _).mp hv'
      · intro h
        exact Or.inr ⟨v, (hverts_mem _).mpr h, rfl⟩
  { net := {
      supply := nodesList.map (Node.supply H)
      arcs := arcsList.map (TableArc.toArc H k r c nodeId)
    }
    nodeId := nodeId
    nodeOf := nodeOf
    nodeId_lt := fun x hx => by
      simp only [Network.nodes, List.length_map, nodeId]
      exact List.idxOf_lt_length_of_mem ((hnodes_mem x).mpr hx)
    nodeOf_nodeId := fun x hx => by
      have hmem := (hnodes_mem x).mpr hx
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp only [nodeOf, nodeId, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    nodeOf_active := fun u hu => by
      simp only [Network.nodes, List.length_map] at hu
      simp only [nodeOf, List.getD_eq_getElem _ _ hu]
      exact (hnodes_mem _).mp (List.getElem_mem hu)
    nodeId_nodeOf := fun u hu => by
      simp only [Network.nodes, List.length_map] at hu
      simp only [nodeOf, nodeId, List.getD_eq_getElem _ _ hu]
      exact hnodes_nd.idxOf_getElem u hu
    supply_eq := fun u hu => by
      have hu' : u < nodesList.length := by simpa [Network.nodes] using hu
      simp only [nodeOf, List.getD_eq_getElem _ _ hu']
      exact List.getElem_map (f := Node.supply H)
    arcId := arcId
    arcOf := arcOf
    arcId_lt := fun a ha => by
      simp only [List.length_map, arcId]
      exact List.idxOf_lt_length_of_mem ((harcs_mem a).mpr ha)
    arcOf_arcId := fun a ha => by
      have hmem := (harcs_mem a).mpr ha
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp only [arcOf, arcId, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    arcOf_active := fun i hi => by
      simp only [List.length_map] at hi
      simp only [arcOf, List.getD_eq_getElem _ _ hi]
      exact (harcs_mem _).mp (List.getElem_mem hi)
    arcId_arcOf := fun i hi => by
      simp only [List.length_map] at hi
      simp only [arcOf, arcId, List.getD_eq_getElem _ _ hi]
      exact harcs_nd.idxOf_getElem i hi
    arc_eq := fun i hi => by
      have hi' : i < arcsList.length := by simpa using hi
      simp only [arcOf, List.getD_eq_getElem _ _ hi']
      exact List.getElem_map (f := TableArc.toArc H k r c nodeId) }

/-- A canonical `StarNetwork` always exists for any valid `H` with `H.IsColoringOff k c {r}`,
witnessing that the class `StarNetwork H k r c` is nonempty. -/
noncomputable def canonicalStarNetwork {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) : StarNetwork H k r c :=
  StarNetwork.ofLists
    (activeVerts H r).toList
    (Finset.nodup_toList _)
    (fun v => by rw [Finset.mem_toList, mem_activeVerts_iff hH])
    (activeColorPairs H k r c).toList
    (Finset.nodup_toList _)
    (fun p => by rw [Finset.mem_toList, mem_activeColorPairs_iff hH hc])

end

end Star

end Arboricity
