module

public import Arboricity.Star.NetworkBuild
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Net-outflow, cost, and counting identities for the Table 1 flow network

This file proves the sum-decomposition identities over `activeTableArcs` used to prove Lemma 3.1
(`Arboricity/Star/Network.lean`):

* `cost_eq_sum_active`, `netOutflow_edge_old`, `netOutflow_edge_new`, `netOutflow_color`,
  `netOutflow_vertex`, `netOutflow_sink`: explicit formulas for the cost and net outflow at each
  of the four kinds of nodes of any `S : StarNetwork H k r c`;
* `repeatedColorCost_eq_sum_active`, `oldTailCount_split`, `sum_oldTailCount_at_vertex`,
  `outdeg_split_old_new`, `rejected_add_sum_outdeg`: counting identities for a choice of tails.
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Sum decompositions over `activeTableArcs` -/

private lemma sum_activeTableArcs (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (F : TableArc → ℝ) :
    ∑ a ∈ activeTableArcs H k r c, F a =
      (∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e), F (.oldFst e)) +
      (∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e), F (.oldSnd e)) +
      (∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e), F (.newAccept e)) +
      (∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e), F (.newReject e)) +
      (∑ p ∈ activeColorPairs H k r c, F (.colorFree p.1 p.2)) +
      (∑ p ∈ activeColorPairs H k r c, F (.colorPaid p.1 p.2)) +
      (∑ v ∈ activeVerts H r, F (.vertexSink v)) := by
  unfold activeTableArcs
  have hdisj : ∀ (A B : Finset TableArc),
      (∀ x ∈ A, ∀ y ∈ B, x ≠ y) → ∑ a ∈ A ∪ B, F a = (∑ a ∈ A, F a) + ∑ a ∈ B, F a :=
    fun A B h => Finset.sum_union (Finset.disjoint_left.mpr fun a ha hb => h a ha a hb rfl)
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
  rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_image (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl),
      Finset.sum_image (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]

private lemma sum_arcs_eq_sum_activeTableArcs {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (F : TableArc → ℝ) :
    ∑ i ∈ Finset.range S.net.arcs.length, F (S.arcOf i) =
      ∑ a ∈ activeTableArcs H k r c, F a := by
  refine Finset.sum_nbij S.arcOf ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact (mem_activeTableArcs_iff hH hc).mpr (S.arcOf_active i (Finset.mem_range.mp hi))
  · intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [← S.arcId_arcOf i hi', ← S.arcId_arcOf j hj', heq]
  · intro a ha
    have hact := (mem_activeTableArcs_iff hH hc).mp ha
    exact ⟨S.arcId a, Finset.mem_range.mpr (S.arcId_lt a hact), S.arcOf_arcId a hact⟩

private lemma nodeId_eq_iff {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (S : StarNetwork H k r c) {x y : Node} (hx : x.Active H r c) (hy : y.Active H r c) :
    S.nodeId x = S.nodeId y ↔ x = y := by
  constructor
  · intro h
    rw [← S.nodeOf_nodeId x hx, ← S.nodeOf_nodeId y hy, h]
  · intro h; rw [h]

private lemma netOutflow_eq_sum_active {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) {x : Node} (hx : x.Active H r c) :
    S.net.netOutflow g (S.nodeId x) =
      ∑ a ∈ activeTableArcs H k r c,
        ((if a.tailNode = x then g (S.arcId a) else 0) -
          (if a.headNode H r c = x then g (S.arcId a) else 0)) := by
  unfold Network.netOutflow
  rw [← sum_arcs_eq_sum_activeTableArcs hH hc S]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hact := S.arcOf_active i hi'
  have harc : S.net.arcs[i]? = some ((S.arcOf i).toArc H k r c S.nodeId) := by
    rw [List.getElem?_eq_getElem hi', S.arc_eq i hi']
  rw [harc, S.arcId_arcOf i hi']
  simp only [Option.map_some, Option.some.injEq, TableArc.toArc,
    nodeId_eq_iff S (tableArc_tailNode_active hact) hx,
    nodeId_eq_iff S (tableArc_headNode_active hH hact) hx]

public section

lemma cost_eq_sum_active {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) :
    S.net.cost g =
      (∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e),
        g (S.arcId (.newReject e)) * (((H.m + 1) ^ 2 : ℕ) : ℝ)) +
      (∑ p ∈ activeColorPairs H k r c,
        g (S.arcId (.colorPaid p.1 p.2)) * (colorCost H r c p.2 p.1 : ℝ)) := by
  have hrew : S.net.cost g = ∑ a ∈ activeTableArcs H k r c,
      g (S.arcId a) * ((a.cost H r c : ℤ) : ℝ) := by
    unfold Network.cost
    rw [← sum_arcs_eq_sum_activeTableArcs hH hc S]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have harc : S.net.arcs[i]? = some ((S.arcOf i).toArc H k r c S.nodeId) := by
      rw [List.getElem?_eq_getElem hi', S.arc_eq i hi']
    rw [harc, S.arcId_arcOf i hi']
    simp [TableArc.toArc]
  rw [hrew, sum_activeTableArcs]
  simp only [TableArc.cost, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Int.cast_natCast, Int.cast_pow, Int.cast_add, Int.cast_one, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]

lemma netOutflow_edge_old {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) {e : ℕ} (he : IsOldEdge H r e) :
    S.net.netOutflow g (S.nodeId (.edge e)) =
      g (S.arcId (.oldFst e)) + g (S.arcId (.oldSnd e)) := by
  rw [netOutflow_eq_sum_active hH hc S g (x := .edge e) he.1, sum_activeTableArcs]
  have hmem : e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he.1, he.2⟩
  have hnot : e ∉ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e) := by
    simp [he.2]
  simp only [TableArc.tailNode, TableArc.headNode, Node.edge.injEq, reduceCtorEq, ↓reduceIte,
    sub_zero, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', hmem, hnot]

lemma netOutflow_edge_new {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) {e : ℕ} (he : IsNewEdge H r e) :
    S.net.netOutflow g (S.nodeId (.edge e)) =
      g (S.arcId (.newAccept e)) + g (S.arcId (.newReject e)) := by
  rw [netOutflow_eq_sum_active hH hc S g (x := .edge e) he.1, sum_activeTableArcs]
  have hmem : e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he.1, he.2⟩
  have hnot : e ∉ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e) := by
    simp [he.2]
  simp only [TableArc.tailNode, TableArc.headNode, Node.edge.injEq, reduceCtorEq, ↓reduceIte,
    sub_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq', hmem, hnot]

lemma netOutflow_color {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) {v j : ℕ} (hvj : HasOldColorAt H r c v j) :
    S.net.netOutflow g (S.nodeId (.color v j)) =
      (g (S.arcId (.colorFree v j)) + g (S.arcId (.colorPaid v j))) -
      ((∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j),
          g (S.arcId (.oldFst e))) +
       (∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j),
          g (S.arcId (.oldSnd e)))) := by
  rw [netOutflow_eq_sum_active hH hc S g (x := .color v j) hvj, sum_activeTableArcs]
  have hmem : (v, j) ∈ activeColorPairs H k r c := (mem_activeColorPairs_iff hH hc).mpr hvj
  simp only [TableArc.tailNode, TableArc.headNode, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub,
    Finset.sum_const_zero, add_zero, Node.color.injEq]
  have hfree : ∑ p ∈ activeColorPairs H k r c,
      (if p.1 = v ∧ p.2 = j then g (S.arcId (.colorFree p.1 p.2)) else 0) =
      g (S.arcId (.colorFree v j)) := by
    rw [Finset.sum_eq_single (v, j)]
    · simp
    · rintro ⟨a, b⟩ _ hne; simp only [ne_eq, Prod.mk.injEq] at hne; dsimp only; split_ifs; rfl
    · intro h; exact absurd hmem h
  have hpaid : ∑ p ∈ activeColorPairs H k r c,
      (if p.1 = v ∧ p.2 = j then g (S.arcId (.colorPaid p.1 p.2)) else 0) =
      g (S.arcId (.colorPaid v j)) := by
    rw [Finset.sum_eq_single (v, j)]
    · simp
    · rintro ⟨a, b⟩ _ hne; simp only [ne_eq, Prod.mk.injEq] at hne; dsimp only; split_ifs; rfl
    · intro h; exact absurd hmem h
  have hfst : ∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e),
      -(if edgeFst H e = v ∧ c e = j then g (S.arcId (.oldFst e)) else 0) =
      -(∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j),
          g (S.arcId (.oldFst e))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.filter_filter]
  have hsnd : ∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e),
      -(if edgeSnd H e = v ∧ c e = j then g (S.arcId (.oldSnd e)) else 0) =
      -(∑ e ∈ (Finset.range H.m).filter (fun e => ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j),
          g (S.arcId (.oldSnd e))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.filter_filter]
  rw [hfree, hpaid, hfst, hsnd]
  ring

lemma netOutflow_vertex {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) {v : ℕ} (hv : v ≠ r ∧ HasIncidentEdge H v) :
    S.net.netOutflow g (S.nodeId (.vertex v)) =
      g (S.arcId (.vertexSink v)) -
      ((∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
          (g (S.arcId (.colorFree p.1 p.2)) + g (S.arcId (.colorPaid p.1 p.2)))) +
       (∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e ∧ newEdgeOther H r e = v),
          g (S.arcId (.newAccept e)))) := by
  rw [netOutflow_eq_sum_active hH hc S g (x := .vertex v) hv, sum_activeTableArcs]
  have hmem : v ∈ activeVerts H r := (mem_activeVerts_iff hH).mpr hv
  simp only [TableArc.tailNode, TableArc.headNode, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub,
    Finset.sum_const_zero, add_zero, zero_add, Node.vertex.injEq, Finset.sum_ite_eq', hmem]
  have hnew : ∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e),
      -(if newEdgeOther H r e = v then g (S.arcId (.newAccept e)) else 0) =
      -(∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e ∧ newEdgeOther H r e = v),
          g (S.arcId (.newAccept e))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.filter_filter]
  have hfree : ∑ p ∈ activeColorPairs H k r c,
      -(if p.1 = v then g (S.arcId (.colorFree p.1 p.2)) else 0) =
      -(∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
          g (S.arcId (.colorFree p.1 p.2))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter]
  have hpaid : ∑ p ∈ activeColorPairs H k r c,
      -(if p.1 = v then g (S.arcId (.colorPaid p.1 p.2)) else 0) =
      -(∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
          g (S.arcId (.colorPaid p.1 p.2))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter]
  rw [hnew, hfree, hpaid, Finset.sum_add_distrib]
  ring

lemma netOutflow_sink {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    (S : StarNetwork H k r c) (g : ℕ → ℝ) :
    S.net.netOutflow g (S.nodeId .sink) =
      -((∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e),
          g (S.arcId (.newReject e))) +
        (∑ v ∈ activeVerts H r, g (S.arcId (.vertexSink v)))) := by
  rw [netOutflow_eq_sum_active hH hc S g (x := .sink) trivial, sum_activeTableArcs]
  simp only [TableArc.tailNode, TableArc.headNode, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_neg_distrib]
  ring

/-! ### Counting identities for choices of tails -/

lemma repeatedColorCost_eq_sum_active {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) :
    repeatedColorCost H k r c t =
      ∑ p ∈ activeColorPairs H k r c,
        (oldTailCount H r c t p.1 p.2 - 1) * colorCost H r c p.2 p.1 := by
  unfold repeatedColorCost activeColorPairs
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
  simp only [Finset.mem_filter, hp, true_and] at hnot
  have h0 : oldTailCount H r c t p.1 p.2 = 0 := by
    unfold oldTailCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he ⟨hnotr, hce, hte⟩
    have he' := Finset.mem_range.mp he
    exact hnot ⟨e, he', hnotr, hce, (ht.2.1 e he' p.1 hte).1⟩
  simp [h0]

lemma oldTailCount_split {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) (v j : ℕ) :
    ((Finset.range H.m).filter fun e =>
        ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card +
      ((Finset.range H.m).filter fun e =>
        ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card =
      oldTailCount H r c t v j := by
  unfold oldTailCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨he, hn, _, hc, ht⟩ | ⟨he, hn, _, hc, ht⟩) <;> exact ⟨he, hn, hc, ht⟩
    · rintro ⟨he, hn, hc, hte⟩
      rcases isMeeting_singleton_iff.mp (ht.2.1 e he v hte).1 with ⟨_, h1 | h2⟩
      · exact Or.inl ⟨he, hn, h1, hc, hte⟩
      · exact Or.inr ⟨he, hn, h2, hc, hte⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
    exact edgeFst_ne_edgeSnd hH h1.1 (h1.2.2.1.trans h2.2.2.1.symm)

lemma sum_oldTailCount_at_vertex {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) (v : ℕ) :
    ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v), oldTailCount H r c t p.1 p.2 =
      ((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v).card := by
  symm
  let S := (Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v
  have hmaps : ∀ e ∈ S, (v, c e) ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v) := by
    intro e he
    simp only [S, Finset.mem_filter, Finset.mem_range] at he
    refine Finset.mem_filter.mpr ⟨(mem_activeColorPairs_iff hH hc).mpr ?_, rfl⟩
    exact ⟨e, he.1, he.2.1, rfl, (ht.2.1 e he.1 v he.2.2).1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨v', j⟩
  have hp1 : v' = v := (Finset.mem_filter.mp hp).2
  subst hp1
  unfold oldTailCount
  congr 1
  ext e
  simp only [S, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq, true_and]
  tauto

lemma outdeg_split_old_new {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ} (v : ℕ) :
    ((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v).card +
      ((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v).card =
      ((Finset.range H.m).filter fun e => t e = some v).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2.1 h2.2.1

lemma rejected_add_sum_outdeg {H : Multigraph} (hH : H.IsValid) {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) :
    rejectedCount H t +
      ∑ v ∈ activeVerts H r, ((Finset.range H.m).filter fun e => t e = some v).card = H.m := by
  have hacc : ∑ v ∈ activeVerts H r, ((Finset.range H.m).filter fun e => t e = some v).card =
      ((Finset.range H.m).filter fun e => (t e).isSome).card := by
    symm
    let A := (Finset.range H.m).filter fun e => (t e).isSome
    have hmaps : ∀ e ∈ A, (t e).getD 0 ∈ activeVerts H r := by
      intro e he
      simp only [A, Finset.mem_filter, Finset.mem_range] at he
      rcases Option.isSome_iff_exists.mp he.2 with ⟨v, hv⟩
      rw [hv, Option.getD_some, mem_activeVerts_iff hH]
      have ⟨hmeet, hne⟩ := ht.2.1 e he.1 v hv
      exact ⟨hne, e, he.1, hmeet⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    ext e
    simp only [A, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨he, hsome⟩, hget⟩
      rcases Option.isSome_iff_exists.mp hsome with ⟨w, hw⟩
      rw [hw, Option.getD_some] at hget
      exact ⟨he, hget ▸ hw⟩
    · rintro ⟨he, hte⟩
      exact ⟨⟨he, by simp [hte]⟩, by simp [hte]⟩
  rw [hacc]
  unfold rejectedCount rejectedEdges
  rw [← Finset.card_union_of_disjoint]
  · have hunion : ((Finset.range H.m).filter fun e => t e = none) ∪
        ((Finset.range H.m).filter fun e => (t e).isSome) = Finset.range H.m := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      cases t e <;> simp
    rw [hunion, Finset.card_range]
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    simp at h2

end

end Star

end Arboricity
