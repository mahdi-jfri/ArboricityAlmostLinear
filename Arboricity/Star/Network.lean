module

public import Arboricity.Star.NetworkSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Lemma 3.1: Flow network properties and correspondence with choices of tails

This file proves Lemma 3.1 (Section 3.1) for every concrete
`S : StarNetwork H k r c` realizing Table 1:

* `lemma_3_1_part1`: every integral flow gives a choice of tails (`tailChoiceOfFlow S f`) whose
  total cost is at most the flow's cost;
* `lemma_3_1_part2`: every choice of tails `t` gives an integral flow (`flowOfTailChoice S t`)
  whose cost equals `totalCost H k r c t`;
* `lemma_3_1_feasible`: the network is feasible (via original tails rejecting all new edges);
* `lemma_3_1`: combined statement of Lemma 3.1 and all hypotheses of `SolvesMinCostFlow`
  (`IsFlowNetwork`, `1 ≤ arcs.length`, `IsFeasible`, `maxAbs ≤ (arcs.length + 1)^2`).
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Lemma 3.1(1): From an integral flow to a choice of tails -/

public section

/-- Lemma 3.1(1) (Section 3.1): every integral flow of `S` gives a choice of
tails `tailChoiceOfFlow S f` whose total cost is at most the flow's cost. -/
theorem lemma_3_1_part1 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {f : ℕ → ℕ} (hf : S.net.IsFlow (fun i => (f i : ℝ))) :
    IsTailChoice H k r (tailChoiceOfFlow S f) ∧
      (totalCost H k r c (tailChoiceOfFlow S f) : ℝ) ≤ S.net.cost (fun i => (f i : ℝ)) := by
  let t := tailChoiceOfFlow S f
  -- Capacity helper for any active TableArc
  have hcap : ∀ a, a.Active H r c → f (S.arcId a) ≤ a.capacity H k := by
    intro a ha
    have hlt := S.arcId_lt a ha
    have hle := (hf.1 (S.arcId a) hlt).2
    rw [S.arc_eq _ hlt, S.arcOf_arcId a ha] at hle
    dsimp only [TableArc.toArc] at hle
    exact_mod_cast hle
  -- Conservation helper for any active Node
  have hcons : ∀ x, x.Active H r c →
      S.net.netOutflow (fun i => (f i : ℝ)) (S.nodeId x) = ((x.supply H : ℤ) : ℝ) := by
    intro x hx
    have hlt := S.nodeId_lt x hx
    have h := hf.2 (S.nodeId x) hlt
    rw [S.supply_eq _ hlt, S.nodeOf_nodeId x hx] at h
    exact h
  -- Old edge flow conservation: f(oldFst e) + f(oldSnd e) = 1
  have hold_sum : ∀ e, IsOldEdge H r e →
      f (S.arcId (.oldFst e)) + f (S.arcId (.oldSnd e)) = 1 := by
    intro e he
    have h := hcons (.edge e) he.1
    rw [netOutflow_edge_old hH hc S _ he] at h
    simp only [Node.supply, Int.cast_one] at h
    exact_mod_cast h
  -- New edge flow conservation: f(newAccept e) + f(newReject e) = 1
  have hnew_sum : ∀ e, IsNewEdge H r e →
      f (S.arcId (.newAccept e)) + f (S.arcId (.newReject e)) = 1 := by
    intro e he
    have h := hcons (.edge e) he.1
    rw [netOutflow_edge_new hH hc S _ he] at h
    simp only [Node.supply, Int.cast_one] at h
    exact_mod_cast h
  -- Characterize `t` on old and new edges
  have ht_old_fst : ∀ e, IsOldEdge H r e →
      (f (S.arcId (.oldFst e)) : ℝ) = if t e = some (edgeFst H e) then 1 else 0 := by
    intro e he
    have hs := hold_sum e he
    have hne := edgeFst_ne_edgeSnd hH he.1
    simp only [t, tailChoiceOfFlow, he.1, he.2, not_false_eq_true, ↓reduceIte]
    split_ifs with h1 h2 h2
    · norm_cast
    · exact absurd rfl h2
    · exact absurd (Option.some.inj h2) hne.symm
    · have : f (S.arcId (.oldFst e)) = 0 := by omega
      simp [this]
  have ht_old_snd : ∀ e, IsOldEdge H r e →
      (f (S.arcId (.oldSnd e)) : ℝ) = if t e = some (edgeSnd H e) then 1 else 0 := by
    intro e he
    have hs := hold_sum e he
    have hne := edgeFst_ne_edgeSnd hH he.1
    simp only [t, tailChoiceOfFlow, he.1, he.2, not_false_eq_true, ↓reduceIte]
    split_ifs with h1 h2 h2
    · exact absurd (Option.some.inj h2) hne
    · have : f (S.arcId (.oldSnd e)) = 0 := by omega
      simp [this]
    · have : f (S.arcId (.oldSnd e)) = 1 := by omega
      simp [this]
    · exact absurd rfl h2
  have ht_new_acc : ∀ e, IsNewEdge H r e →
      (f (S.arcId (.newAccept e)) : ℝ) = if t e = some (newEdgeOther H r e) then 1 else 0 := by
    intro e he
    have hs := hnew_sum e he
    simp only [t, tailChoiceOfFlow, he.1, he.2, not_true_eq_false, ↓reduceIte]
    split_ifs with h1 h2 h2
    · norm_cast
    · exact absurd rfl h2
    · cases h2
    · have : f (S.arcId (.newAccept e)) = 0 := by omega
      simp [this]
  have ht_new_rej : ∀ e, IsNewEdge H r e →
      (f (S.arcId (.newReject e)) : ℝ) = if t e = none then 1 else 0 := by
    intro e he
    have hs := hnew_sum e he
    simp only [t, tailChoiceOfFlow, he.1, he.2, not_true_eq_false, ↓reduceIte]
    split_ifs with h1 h2 h2
    · cases h2
    · have : f (S.arcId (.newReject e)) = 0 := by omega
      simp [this]
    · have : f (S.arcId (.newReject e)) = 1 := by omega
      simp [this]
    · exact absurd rfl h2
  -- First two parts of `IsTailChoice H k r t`
  have ht1 : ∀ e < H.m, ¬ H.IsMeeting {r} e → (t e).isSome := by
    intro e he hn
    simp only [t, tailChoiceOfFlow, he, hn, not_false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  have ht2 : ∀ e < H.m, ∀ v, t e = some v → H.IsMeeting {v} e ∧ v ≠ r := by
    intro e he v hte
    simp only [t, tailChoiceOfFlow, he, ↓reduceIte] at hte
    by_cases hmeet : H.IsMeeting {r} e
    · simp only [hmeet, not_true_eq_false, ↓reduceIte] at hte
      split_ifs at hte with hacc
      cases hte
      exact ⟨newEdgeOther_isMeeting ⟨he, hmeet⟩, newEdgeOther_ne_root hH ⟨he, hmeet⟩⟩
    · simp only [hmeet, not_false_eq_true, ↓reduceIte] at hte
      split_ifs at hte with hfst
      · cases hte
        exact ⟨isMeeting_singleton_iff.mpr ⟨he, Or.inl rfl⟩, isOldEdge_fst_ne_root ⟨he, hmeet⟩⟩
      · cases hte
        exact ⟨isMeeting_singleton_iff.mpr ⟨he, Or.inr rfl⟩, isOldEdge_snd_ne_root ⟨he, hmeet⟩⟩
  -- Conservation at color node (v, j): f(free) + f(paid) = oldTailCount t v j
  have hcolor_sum : ∀ v j, HasOldColorAt H r c v j →
      f (S.arcId (.colorFree v j)) + f (S.arcId (.colorPaid v j)) = oldTailCount H r c t v j := by
    intro v j hvj
    have h := hcons (.color v j) hvj
    rw [netOutflow_color hH hc S _ hvj] at h
    simp only [Node.supply, Int.cast_zero] at h
    have hfst : ∑ e ∈ (Finset.range H.m).filter
        (fun e => ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j),
        (f (S.arcId (.oldFst e)) : ℝ) =
        (((Finset.range H.m).filter fun e =>
          ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card : ℝ) := by
      have hf' : ((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v) =
          ((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j).filter (fun e => t e = some v) := by
        ext e; simp only [Finset.mem_filter]; tauto
      rw [hf', Finset.card_eq_sum_ones, Nat.cast_sum]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at he
      rw [ht_old_fst e ⟨he.1, he.2.1⟩, he.2.2.1]
      simp
    have hsnd : ∑ e ∈ (Finset.range H.m).filter
        (fun e => ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j),
        (f (S.arcId (.oldSnd e)) : ℝ) =
        (((Finset.range H.m).filter fun e =>
          ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card : ℝ) := by
      have hs' : ((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v) =
          ((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j).filter (fun e => t e = some v) := by
        ext e; simp only [Finset.mem_filter]; tauto
      rw [hs', Finset.card_eq_sum_ones, Nat.cast_sum]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at he
      rw [ht_old_snd e ⟨he.1, he.2.1⟩, he.2.2.1]
      simp
    rw [hfst, hsnd] at h
    have hsplit : ((Finset.range H.m).filter fun e =>
        ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card +
      ((Finset.range H.m).filter fun e =>
        ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card =
      oldTailCount H r c t v j := by
      -- Prove directly using ht2 (no need for ht3 yet!)
      unfold oldTailCount
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨he, hn, _, hce, hte⟩ | ⟨he, hn, _, hce, hte⟩) <;> exact ⟨he, hn, hce, hte⟩
        · rintro ⟨he, hn, hce, hte⟩
          rcases isMeeting_singleton_iff.mp (ht2 e he v hte).1 with ⟨_, h1 | h2⟩
          · exact Or.inl ⟨he, hn, h1, hce, hte⟩
          · exact Or.inr ⟨he, hn, h2, hce, hte⟩
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
        exact edgeFst_ne_edgeSnd hH h1.1 (h1.2.2.1.trans h2.2.2.1.symm)
    have hnat : f (S.arcId (.colorFree v j)) + f (S.arcId (.colorPaid v j)) =
        ((Finset.range H.m).filter fun e =>
          ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card +
        ((Finset.range H.m).filter fun e =>
          ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card := by
      have h' : ((f (S.arcId (.colorFree v j)) + f (S.arcId (.colorPaid v j)) : ℕ) : ℝ) =
          ((((Finset.range H.m).filter fun e =>
              ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card +
            ((Finset.range H.m).filter fun e =>
              ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h'
    rw [hnat, hsplit]
  -- Outdegree bound at every vertex `v`
  have ht3 : ∀ v, ((Finset.range H.m).filter fun e => t e = some v).card ≤ k := by
    intro v
    by_cases hv : v ≠ r ∧ HasIncidentEdge H v
    · have h := hcons (.vertex v) hv
      rw [netOutflow_vertex hH hc S _ hv] at h
      simp only [Node.supply, Int.cast_zero] at h
      have hcol : ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
          ((f (S.arcId (.colorFree p.1 p.2)) : ℝ) + (f (S.arcId (.colorPaid p.1 p.2)) : ℝ)) =
          (((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v).card : ℝ) := by
        have hsum_eq : ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
            ((f (S.arcId (.colorFree p.1 p.2)) : ℝ) + (f (S.arcId (.colorPaid p.1 p.2)) : ℝ)) =
            ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
              (oldTailCount H r c t p.1 p.2 : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hact := (mem_activeColorPairs_iff hH hc).mp (Finset.mem_filter.mp hp).1
          exact_mod_cast hcolor_sum p.1 p.2 hact
        rw [hsum_eq, ← Nat.cast_sum]
        congr 1
        symm
        let A := (Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v
        have hmaps : ∀ e ∈ A, (v, c e) ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v) := by
          intro e he
          simp only [A, Finset.mem_filter, Finset.mem_range] at he
          refine Finset.mem_filter.mpr ⟨(mem_activeColorPairs_iff hH hc).mpr ?_, rfl⟩
          exact ⟨e, he.1, he.2.1, rfl, (ht2 e he.1 v he.2.2).1⟩
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases p with ⟨v', j⟩
        have hp1 : v' = v := (Finset.mem_filter.mp hp).2
        subst hp1
        unfold oldTailCount
        congr 1
        ext e
        simp only [A, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq, true_and]
        tauto
      have hnew : ∑ e ∈ (Finset.range H.m).filter
          (fun e => H.IsMeeting {r} e ∧ newEdgeOther H r e = v),
          (f (S.arcId (.newAccept e)) : ℝ) =
          (((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v).card : ℝ) := by
        have hfilt : ((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v) =
            ((Finset.range H.m).filter fun e =>
              H.IsMeeting {r} e ∧ newEdgeOther H r e = v).filter (fun e => t e = some v) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨he, hm, hte⟩
            have ⟨hmeet, hne⟩ := ht2 e he v hte
            exact ⟨⟨he, hm, (eq_newEdgeOther_of_isMeeting ⟨he, hm⟩ hmeet hne).symm⟩, hte⟩
          · rintro ⟨⟨he, hm, _⟩, hte⟩; exact ⟨he, hm, hte⟩
        rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [ht_new_acc e ⟨he.1, he.2.1⟩, he.2.2]
        simp
      rw [hcol, hnew] at h
      have heq_nat : f (S.arcId (.vertexSink v)) =
          ((Finset.range H.m).filter fun e => t e = some v).card := by
        rw [← outdeg_split_old_new (r := r)]
        have h' : (f (S.arcId (.vertexSink v)) : ℝ) =
            ((((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v).card +
              ((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v).card : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h'
      rw [← heq_nat]
      exact hcap (.vertexSink v) hv
    · have hempty : ((Finset.range H.m).filter fun e => t e = some v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hte
        have he' := Finset.mem_range.mp he
        have ⟨hmeet, hne⟩ := ht2 e he' v hte
        exact hv ⟨hne, e, he', hmeet⟩
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le k
  have ht_choice : IsTailChoice H k r t := ⟨ht1, ht2, ht3⟩
  refine ⟨ht_choice, ?_⟩
  -- Cost bound: totalCost t ≤ S.net.cost f
  rw [cost_eq_sum_active hH hc S]
  unfold totalCost
  rw [repeatedColorCost_eq_sum_active ht_choice]
  push_cast
  have hrej_eq : ∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e),
      (f (S.arcId (.newReject e)) : ℝ) * (((H.m + 1) ^ 2 : ℕ) : ℝ) =
      (((H.m + 1) ^ 2 : ℕ) : ℝ) * (rejectedCount H t : ℝ) := by
    have hrej_filt : rejectedEdges H t =
        ((Finset.range H.m).filter (fun e => H.IsMeeting {r} e)).filter (fun e => t e = none) := by
      ext e
      simp only [rejectedEdges, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨he, hnone⟩
        refine ⟨⟨he, ?_⟩, hnone⟩
        by_contra hnot
        have hsome := ht1 e he hnot
        rw [hnone] at hsome
        simp at hsome
      · rintro ⟨⟨he, _⟩, hnone⟩; exact ⟨he, hnone⟩
    unfold rejectedCount
    rw [hrej_filt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at he
    rw [ht_new_rej e ⟨he.1, he.2⟩]
    split_ifs <;> simp
  have hpaid_le : ∑ p ∈ activeColorPairs H k r c,
      (((oldTailCount H r c t p.1 p.2 - 1 : ℕ) : ℝ) * (colorCost H r c p.2 p.1 : ℝ)) ≤
      ∑ p ∈ activeColorPairs H k r c,
        (f (S.arcId (.colorPaid p.1 p.2)) : ℝ) * (colorCost H r c p.2 p.1 : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hact := (mem_activeColorPairs_iff hH hc).mp hp
    have hsum := hcolor_sum p.1 p.2 hact
    have hfree_le : f (S.arcId (.colorFree p.1 p.2)) ≤ 1 := hcap (.colorFree p.1 p.2) hact
    have hpaid_ge : oldTailCount H r c t p.1 p.2 - 1 ≤ f (S.arcId (.colorPaid p.1 p.2)) := by omega
    have hpaid_ge' : ((oldTailCount H r c t p.1 p.2 - 1 : ℕ) : ℝ) ≤
        (f (S.arcId (.colorPaid p.1 p.2)) : ℝ) := by exact_mod_cast hpaid_ge
    exact mul_le_mul_of_nonneg_right hpaid_ge' (Nat.cast_nonneg _)
  push_cast at hrej_eq
  linarith

/-! ### Lemma 3.1(2): From a choice of tails to an integral flow -/

/-- Lemma 3.1(2) (Section 3.1): every choice of tails `t` gives an integral flow
`flowOfTailChoice S t` whose cost equals `totalCost H k r c t`. -/
theorem lemma_3_1_part2 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) :
    S.net.IsFlow (fun i => (flowOfTailChoice S t i : ℝ)) ∧
      S.net.cost (fun i => (flowOfTailChoice S t i : ℝ)) = (totalCost H k r c t : ℝ) := by
  let f := flowOfTailChoice S t
  have hf_arc : ∀ a, a.Active H r c →
      f (S.arcId a) =
        match a with
        | .oldFst e => if t e = some (edgeFst H e) then 1 else 0
        | .oldSnd e => if t e = some (edgeSnd H e) then 1 else 0
        | .newAccept e => if (t e).isSome then 1 else 0
        | .newReject e => if t e = none then 1 else 0
        | .colorFree v j => min 1 (oldTailCount H r c t v j)
        | .colorPaid v j => oldTailCount H r c t v j - 1
        | .vertexSink v => ((Finset.range H.m).filter fun e => t e = some v).card := by
    intro a ha
    have hlt := S.arcId_lt a ha
    simp only [f, flowOfTailChoice, hlt, ↓reduceIte, S.arcOf_arcId a ha]
    rfl
  -- 1. Flow capacity bounds
  have hcap : ∀ i (hi : i < S.net.arcs.length),
      0 ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ (S.net.arcs[i].capacity : ℝ) := by
    intro i hi
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [S.arc_eq i hi]
    have hle : f i ≤ (S.arcOf i).capacity H k := by
      simp only [f, flowOfTailChoice, hi, ↓reduceIte]
      cases S.arcOf i with
      | oldFst e | oldSnd e | newAccept e | newReject e =>
        simp only [TableArc.capacity]; split_ifs <;> omega
      | colorFree v j =>
        simp only [TableArc.capacity]; exact min_le_left _ _
      | colorPaid v j =>
        simp only [TableArc.capacity]
        have hle' : oldTailCount H r c t v j ≤ H.m := by
          unfold oldTailCount
          calc ((Finset.range H.m).filter _).card ≤ (Finset.range H.m).card := Finset.card_filter_le _ _
            _ = H.m := Finset.card_range H.m
        omega
      | vertexSink v =>
        simp only [TableArc.capacity]; exact ht.2.2 v
    exact_mod_cast hle
  -- 2. Flow conservation at every node `u < S.net.nodes`
  have hcons : ∀ u (hu : u < S.net.nodes),
      S.net.netOutflow (fun i => (f i : ℝ)) u = ((S.net.supply[u]'hu : ℤ) : ℝ) := by
    intro u hu
    rw [S.supply_eq u hu]
    have hact := S.nodeOf_active u hu
    have hid := S.nodeId_nodeOf u hu
    conv_lhs => rw [← hid]
    generalize hx : S.nodeOf u = x at hact ⊢
    cases x with
    | edge e =>
      by_cases hnew : H.IsMeeting {r} e
      · have he : IsNewEdge H r e := ⟨hact, hnew⟩
        rw [netOutflow_edge_new hH hc S _ he, hf_arc (.newAccept e) he, hf_arc (.newReject e) he]
        simp only [Node.supply, Int.cast_one]
        cases t e <;> simp
      · have he : IsOldEdge H r e := ⟨hact, hnew⟩
        rw [netOutflow_edge_old hH hc S _ he, hf_arc (.oldFst e) he, hf_arc (.oldSnd e) he]
        simp only [Node.supply, Int.cast_one]
        rcases Option.isSome_iff_exists.mp (ht.1 e he.1 he.2) with ⟨v, hv⟩
        have hne := edgeFst_ne_edgeSnd hH he.1
        rcases isMeeting_singleton_iff.mp (ht.2.1 e he.1 v hv).1 with ⟨_, h1 | h2⟩
        · rw [hv, ← h1]; simp [hne]
        · rw [hv, ← h2]; simp [hne.symm]
    | color v j =>
      rw [netOutflow_color hH hc S _ hact, hf_arc (.colorFree v j) hact, hf_arc (.colorPaid v j) hact]
      simp only [Node.supply, Int.cast_zero]
      have hmin : min 1 (oldTailCount H r c t v j) + (oldTailCount H r c t v j - 1) =
          oldTailCount H r c t v j := by omega
      have hfst : ∑ e ∈ (Finset.range H.m).filter
          (fun e => ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j),
          (f (S.arcId (.oldFst e)) : ℝ) =
          (((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card : ℝ) := by
        have hf' : ((Finset.range H.m).filter fun e =>
              ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v) =
            ((Finset.range H.m).filter fun e =>
              ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j).filter (fun e => t e = some v) := by
          ext e; simp only [Finset.mem_filter]; tauto
        rw [hf', Finset.card_eq_sum_ones, Nat.cast_sum]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [hf_arc (.oldFst e) ⟨he.1, he.2.1⟩]; dsimp only
        rw [he.2.2.1]
        by_cases hte : t e = some v <;> simp [hte]
      have hsnd : ∑ e ∈ (Finset.range H.m).filter
          (fun e => ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j),
          (f (S.arcId (.oldSnd e)) : ℝ) =
          (((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card : ℝ) := by
        have hs' : ((Finset.range H.m).filter fun e =>
              ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v) =
            ((Finset.range H.m).filter fun e =>
              ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j).filter (fun e => t e = some v) := by
          ext e; simp only [Finset.mem_filter]; tauto
        rw [hs', Finset.card_eq_sum_ones, Nat.cast_sum]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [hf_arc (.oldSnd e) ⟨he.1, he.2.1⟩]; dsimp only
        rw [he.2.2.1]
        by_cases hte : t e = some v <;> simp [hte]
      rw [hfst, hsnd]
      have hsplit := oldTailCount_split hH (c := c) ht v j
      have hmin' : ((min 1 (oldTailCount H r c t v j) : ℕ) : ℝ) + ((oldTailCount H r c t v j - 1 : ℕ) : ℝ) =
          (oldTailCount H r c t v j : ℝ) := by exact_mod_cast hmin
      have hsplit' : (((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeFst H e = v ∧ c e = j ∧ t e = some v).card : ℝ) +
          (((Finset.range H.m).filter fun e =>
            ¬ H.IsMeeting {r} e ∧ edgeSnd H e = v ∧ c e = j ∧ t e = some v).card : ℝ) =
          (oldTailCount H r c t v j : ℝ) := by exact_mod_cast hsplit
      linarith
    | vertex v =>
      rw [netOutflow_vertex hH hc S _ hact, hf_arc (.vertexSink v) hact]
      simp only [Node.supply, Int.cast_zero]
      have hcol : ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
          ((f (S.arcId (.colorFree p.1 p.2)) : ℝ) + (f (S.arcId (.colorPaid p.1 p.2)) : ℝ)) =
          (((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v).card : ℝ) := by
        have h1 : ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
            ((f (S.arcId (.colorFree p.1 p.2)) : ℝ) + (f (S.arcId (.colorPaid p.1 p.2)) : ℝ)) =
            ∑ p ∈ (activeColorPairs H k r c).filter (fun p => p.1 = v),
              (oldTailCount H r c t p.1 p.2 : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpact := (mem_activeColorPairs_iff hH hc).mp (Finset.mem_filter.mp hp).1
          rw [hf_arc (.colorFree p.1 p.2) hpact, hf_arc (.colorPaid p.1 p.2) hpact]
          have : min 1 (oldTailCount H r c t p.1 p.2) + (oldTailCount H r c t p.1 p.2 - 1) =
              oldTailCount H r c t p.1 p.2 := by omega
          exact_mod_cast this
        rw [h1, ← Nat.cast_sum, sum_oldTailCount_at_vertex hH hc ht v]
      have hnew : ∑ e ∈ (Finset.range H.m).filter
          (fun e => H.IsMeeting {r} e ∧ newEdgeOther H r e = v),
          (f (S.arcId (.newAccept e)) : ℝ) =
          (((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v).card : ℝ) := by
        have hfilt : ((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v) =
            ((Finset.range H.m).filter fun e =>
              H.IsMeeting {r} e ∧ newEdgeOther H r e = v).filter (fun e => (t e).isSome) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨he, hm, hte⟩
            have ⟨hmeet, hne⟩ := ht.2.1 e he v hte
            exact ⟨⟨he, hm, (eq_newEdgeOther_of_isMeeting ⟨he, hm⟩ hmeet hne).symm⟩, by simp [hte]⟩
          · rintro ⟨⟨he, hm, hoth⟩, hsome⟩
            rcases Option.isSome_iff_exists.mp hsome with ⟨w, hw⟩
            have ⟨hmeet, hne⟩ := ht.2.1 e he w hw
            have hweq : w = v := (eq_newEdgeOther_of_isMeeting ⟨he, hm⟩ hmeet hne).trans hoth
            exact ⟨he, hm, hweq ▸ hw⟩
        rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [hf_arc (.newAccept e) ⟨he.1, he.2.1⟩]; dsimp only
        by_cases hte : (t e).isSome <;> simp [hte]
      rw [hcol, hnew]
      have hsplit : (((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ t e = some v).card : ℝ) +
          (((Finset.range H.m).filter fun e => H.IsMeeting {r} e ∧ t e = some v).card : ℝ) =
          (((Finset.range H.m).filter fun e => t e = some v).card : ℝ) := by
        exact_mod_cast outdeg_split_old_new (H := H) (r := r) (t := t) v
      linarith
    | sink =>
      rw [netOutflow_sink hH hc S]
      simp only [Node.supply, Int.cast_neg, Int.cast_natCast]
      have hrej : ∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e),
          (f (S.arcId (.newReject e)) : ℝ) = (rejectedCount H t : ℝ) := by
        have hfilt : rejectedEdges H t =
            ((Finset.range H.m).filter (fun e => H.IsMeeting {r} e)).filter (fun e => t e = none) := by
          ext e
          simp only [rejectedEdges, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨he, hnone⟩
            refine ⟨⟨he, ?_⟩, hnone⟩
            by_contra hn
            have hs := ht.1 e he hn
            rw [hnone] at hs; simp at hs
          · rintro ⟨⟨he, _⟩, hnone⟩; exact ⟨he, hnone⟩
        unfold rejectedCount
        rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [hf_arc (.newReject e) ⟨he.1, he.2⟩]; dsimp only
        by_cases hte : t e = none <;> simp [hte]
      have hverts : ∑ v ∈ activeVerts H r, (f (S.arcId (.vertexSink v)) : ℝ) =
          ((∑ v ∈ activeVerts H r, ((Finset.range H.m).filter fun e => t e = some v).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hf_arc (.vertexSink v) ((mem_activeVerts_iff hH).mp hv)]
      rw [hrej, hverts]
      have htot : (rejectedCount H t : ℝ) +
          ((∑ v ∈ activeVerts H r, ((Finset.range H.m).filter fun e => t e = some v).card : ℕ) : ℝ) =
          (H.m : ℝ) := by exact_mod_cast rejected_add_sum_outdeg hH ht
      linarith
  refine ⟨⟨hcap, hcons⟩, ?_⟩
  -- 3. Cost equality
  rw [cost_eq_sum_active hH hc S]
  unfold totalCost
  rw [repeatedColorCost_eq_sum_active ht]
  push_cast
  have hrej_cost : ∑ e ∈ (Finset.range H.m).filter (fun e => H.IsMeeting {r} e),
      (f (S.arcId (.newReject e)) : ℝ) * (((H.m + 1) ^ 2 : ℕ) : ℝ) =
      (((H.m + 1) ^ 2 : ℕ) : ℝ) * (rejectedCount H t : ℝ) := by
    have hfilt : rejectedEdges H t =
        ((Finset.range H.m).filter (fun e => H.IsMeeting {r} e)).filter (fun e => t e = none) := by
      ext e
      simp only [rejectedEdges, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨he, hnone⟩
        refine ⟨⟨he, ?_⟩, hnone⟩
        by_contra hn
        have hs := ht.1 e he hn
        rw [hnone] at hs; simp at hs
      · rintro ⟨⟨he, _⟩, hnone⟩; exact ⟨he, hnone⟩
    unfold rejectedCount
    rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at he
    rw [hf_arc (.newReject e) ⟨he.1, he.2⟩]; dsimp only
    by_cases hte : t e = none <;> simp [hte]
  have hpaid_cost : ∑ p ∈ activeColorPairs H k r c,
      (f (S.arcId (.colorPaid p.1 p.2)) : ℝ) * (colorCost H r c p.2 p.1 : ℝ) =
      ∑ p ∈ activeColorPairs H k r c,
        (((oldTailCount H r c t p.1 p.2 - 1 : ℕ) : ℝ) * (colorCost H r c p.2 p.1 : ℝ)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hf_arc (.colorPaid p.1 p.2) ((mem_activeColorPairs_iff hH hc).mp hp)]
  push_cast at hrej_cost
  rw [hrej_cost, hpaid_cost]

/-! ### Feasibility and combined Lemma 3.1 -/

/-- The choice of tails that rejects every new edge and keeps every old edge's original tail
(proof of Lemma 3.1). -/
noncomputable def origTailChoice (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (e : ℕ) : Option ℕ :=
  if ¬ H.IsMeeting {r} e then some (origTail H r c e) else none

lemma isTailChoice_origTailChoice {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) :
    IsTailChoice H k r (origTailChoice H r c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e _ hn; simp [origTailChoice, hn]
  · intro e he v hv
    unfold origTailChoice at hv
    by_cases hmeet : H.IsMeeting {r} e
    · simp [hmeet] at hv
    · simp only [hmeet, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      refine ⟨origTail_isMeeting he, ?_⟩
      rcases origTail_eq_fst_or_snd H r c e with h1 | h2
      · rw [h1]; exact isOldEdge_fst_ne_root ⟨he, hmeet⟩
      · rw [h2]; exact isOldEdge_snd_ne_root ⟨he, hmeet⟩
  · intro v
    let A := (Finset.range H.m).filter fun e => origTailChoice H r c e = some v
    have hmaps : ∀ e ∈ A, c e ∈ Finset.Icc 1 k := by
      intro e he
      have ⟨he1, he2⟩ := Finset.mem_filter.mp he
      have helt := Finset.mem_range.mp he1
      unfold origTailChoice at he2
      by_cases hmeet : H.IsMeeting {r} e
      · simp [hmeet] at he2
      · exact Finset.mem_Icc.mpr ⟨color_pos_of_isOldEdge hc ⟨helt, hmeet⟩,
          color_le_of_isOldEdge hc ⟨helt, hmeet⟩⟩
    have hinj : Set.InjOn c A := by
      intro e₁ he₁ e₂ he₂ hcol
      have ⟨he₁1, he₁2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      have ⟨he₂1, he₂2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      have helt₁ := Finset.mem_range.mp he₁1
      have helt₂ := Finset.mem_range.mp he₂1
      unfold origTailChoice at he₁2 he₂2
      by_cases hmeet₁ : H.IsMeeting {r} e₁
      · simp [hmeet₁] at he₁2
      · by_cases hmeet₂ : H.IsMeeting {r} e₂
        · simp [hmeet₂] at he₂2
        · simp only [hmeet₁, not_false_eq_true, ↓reduceIte, Option.some.injEq] at he₁2
          simp only [hmeet₂, not_false_eq_true, ↓reduceIte, Option.some.injEq] at he₂2
          exact origTail_unique hH hc ⟨helt₁, hmeet₁⟩ ⟨helt₂, hmeet₂⟩ hcol he₁2 he₂2
    calc A.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card_of_injOn c hmaps hinj
      _ = k := by simp

/-- Lemma 3.1 feasibility: the flow network of Table 1 is feasible. -/
theorem lemma_3_1_feasible {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c) :
    S.net.IsFeasible :=
  ⟨_, (lemma_3_1_part2 hH hc S (isTailChoice_origTailChoice hH hc)).1⟩

/-- The flow network of Table 1 meets all hypotheses of `SolvesMinCostFlow` (Lemma 2.5):
`IsFlowNetwork`, `1 ≤ arcs.length`, `IsFeasible`, and `maxAbs ≤ (arcs.length + 1)^2`. -/
theorem lemma_3_1_solvesMinCostFlow_hyps {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hk : 1 ≤ k) (hkm : k < H.m) (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c) :
    S.net.IsFlowNetwork ∧ 1 ≤ S.net.arcs.length ∧ S.net.IsFeasible ∧
      S.net.maxAbs ≤ (S.net.arcs.length + 1) ^ 2 := by
  have hm : 1 ≤ H.m := by omega
  have hge := starNetwork_arcs_ge hH hc S
  have hmax := starNetwork_maxAbs_le hkm S
  refine ⟨starNetwork_isFlowNetwork hH hm S, by omega, lemma_3_1_feasible hH hc S, ?_⟩
  have hle : H.m + 1 ≤ S.net.arcs.length + 1 := by omega
  exact le_trans hmax (Nat.pow_le_pow_left hle 2)

/-- **Lemma 3.1** (Network properties and choices of tails, Section 3.1).
Assume `1 ≤ k < m`. Every `StarNetwork` realizing Table 1 is a feasible flow network with
between `2m` and `8m` arcs (hence at least `1` arc) whose supplies, capacities and costs have
absolute value at most `(m + 1)^2 ≤ (a + 1)^2`, and satisfies parts (1) and (2). -/
theorem lemma_3_1 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hk : 1 ≤ k) (hkm : k < H.m) (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c) :
    S.net.IsFlowNetwork ∧
    S.net.IsFeasible ∧
    (2 * H.m ≤ S.net.arcs.length ∧ S.net.arcs.length ≤ 8 * H.m) ∧
    1 ≤ S.net.arcs.length ∧
    S.net.maxAbs ≤ (H.m + 1) ^ 2 ∧
    S.net.maxAbs ≤ (S.net.arcs.length + 1) ^ 2 ∧
    (∀ f : ℕ → ℕ, S.net.IsFlow (fun i => (f i : ℝ)) →
      IsTailChoice H k r (tailChoiceOfFlow S f) ∧
        (totalCost H k r c (tailChoiceOfFlow S f) : ℝ) ≤ S.net.cost (fun i => (f i : ℝ))) ∧
    (∀ t : ℕ → Option ℕ, IsTailChoice H k r t →
      ∃ f : ℕ → ℕ, S.net.IsFlow (fun i => (f i : ℝ)) ∧
        S.net.cost (fun i => (f i : ℝ)) = (totalCost H k r c t : ℝ)) := by
  have hyps := lemma_3_1_solvesMinCostFlow_hyps hH hk hkm hc S
  exact ⟨hyps.1, hyps.2.2.1,
    ⟨starNetwork_arcs_ge hH hc S, starNetwork_arcs_le hH hc S⟩,
    hyps.2.1, starNetwork_maxAbs_le hkm S, hyps.2.2.2,
    fun f hf => lemma_3_1_part1 hH hc S hf,
    fun t ht => ⟨flowOfTailChoice S t, lemma_3_1_part2 hH hc S ht⟩⟩

end

end Star

end Arboricity
