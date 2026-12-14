module

public import Arboricity.Full.Subgraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 6.1: Removing vertices of small degree

This file formalizes Lemma 6.1 of *Constructive Arboricity in Almost-Linear Time*
(Section 6.1):

> **Lemma 6.1.** Let `G = (V, E)` be a multigraph with `n` vertices and `m` edges, and let `k ≥ 1`
> be an integer.
> 1. If `k ≥ m`, a complete coloring of `G` with `k` colors exists (assigning each edge a distinct
>    color from `{1, …, m}`).
> 2. If `k < m`, the queue-based peeling process produces a subset `V' ⊆ V` and a removal record.
>    Let `G' = G[V']` be the remaining graph (keeping original vertex names, with `n' = |V'|`
>    remaining vertices and `m' = |E(G')|` edges). Then:
>    - (a) Every vertex of `V'` has degree at least `k + 1` in `G'`. If `V'` is nonempty, then
>      `n' ≥ 2`, `k n' ≤ 2 m'`, and `n' ≤ m'`.
>    - (b) Any complete coloring of `G'` with `k` colors extends to a complete coloring of `G` with
>      `k` colors by restoring removed vertices in reverse order and giving each vertex's at most
>      `k` saved edges distinct colors. If `V'` is empty, the empty coloring extends in the same
>      way.
>    - (c) Every violating set of `G'` is a violating set of `G`. If `G` has a complete coloring
>      with `k` colors, then so does `G'`.

We also state the corresponding properties for the vertex-compacted graph `peeledCompact G k =
compactSubgraph G (peeledVerts G k)`, whose vertex count is `n' = |V'|`.
-/

@[expose] public section

namespace Arboricity.Full

open Multigraph

/-! ## The queue-based removal process -/

/-- One entry of the removal record: the removed vertex `vertex` together with the indices of its
`savedEdges` to vertices still remaining when `vertex` was removed. -/
structure RemovalEntry where
  vertex : ℕ
  savedEdges : List ℕ

/-- The state of the queue-based peeling process of Lemma 6.1. -/
structure PeelState where
  remaining : Finset ℕ
  queue : List ℕ
  curDeg : ℕ → ℕ
  record : List RemovalEntry

/-- The endpoint of edge `j` in `G` opposite to `v` (or `0` if `j ≥ G.m`). -/
def otherEndpoint (G : Multigraph) (v j : ℕ) : ℕ :=
  match G.edges[j]? with
  | some (a, b) => if a = v then b else a
  | none => 0

/-- Initial state of the peeling process: all vertices `0, …, n - 1` remain, vertices of degree at
most `k` are queued in input order, current degrees equal `G.degree`, and the record is empty. -/
def peelInit (G : Multigraph) (k : ℕ) : PeelState :=
  { remaining := Finset.range G.n
    queue := (List.range G.n).filter fun v => decide (G.degree v ≤ k)
    curDeg := G.degree
    record := [] }

/-- Process one saved edge `j` incident to the popped vertex `v`: decrement the current degree of
its other endpoint `u`, and enqueue `u` if its current degree drops to `k`. -/
def peelProcessEdge (G : Multigraph) (k v : ℕ) (acc : (ℕ → ℕ) × List ℕ) (j : ℕ) :
    (ℕ → ℕ) × List ℕ :=
  let u := otherEndpoint G v j
  let d := acc.1 u - 1
  let deg' := Function.update acc.1 u d
  let q' := if d = k then acc.2 ++ [u] else acc.2
  (deg', q')

/-- One iteration of the peeling loop: pop the head vertex `v` from the queue, mark `v` removed,
save all edges between `v` and remaining vertices, decrement their other endpoints' degrees, and
append `⟨v, saved⟩` to the removal record. -/
def peelStep (G : Multigraph) (k : ℕ) (st : PeelState) : PeelState :=
  match st.queue with
  | [] => st
  | v :: rest =>
    let rem' := st.remaining.erase v
    let saved := (List.range G.m).filter fun j =>
      decide (G.IsMeeting {v} j ∧ G.IsInside st.remaining j)
    let (deg', q') := saved.foldl (peelProcessEdge G k v) (st.curDeg, rest)
    { remaining := rem'
      queue := q'
      curDeg := deg'
      record := st.record ++ [⟨v, saved⟩] }

/-- Run the peeling process to completion (at most `G.n` steps, since each step removes one
vertex). -/
def peelRun (G : Multigraph) (k : ℕ) : PeelState :=
  (peelStep G k)^[G.n] (peelInit G k)

/-- The remaining vertex set `V'` after peeling. -/
def peeledVerts (G : Multigraph) (k : ℕ) : Finset ℕ :=
  (peelRun G k).remaining

/-- The removal record produced by peeling. -/
def peelRecord (G : Multigraph) (k : ℕ) : List RemovalEntry :=
  (peelRun G k).record

/-- The remaining graph `G' = G[V']`, keeping the original vertex names (its edges are a sublist of
`G.edges`). -/
def peeledGraph (G : Multigraph) (k : ℕ) : Multigraph :=
  inducedSubgraph G (peeledVerts G k)

/-- The remaining graph `G[V']` with vertices compacted to `0, …, |V'| - 1`. -/
def peeledCompact (G : Multigraph) (k : ℕ) : Multigraph :=
  compactSubgraph G (peeledVerts G k)

/-- Direct coloring for part (1) (`k ≥ m`): edge `j` gets color `j + 1` (or `0` when `m = 0`). -/
def directColoring (G : Multigraph) (j : ℕ) : ℕ :=
  if G.m = 0 then 0 else j + 1

/-- Restore one removed vertex: assign its saved edges distinct colors `1, 2, …` in order. -/
def extendStep (c : ℕ → ℕ) (entry : RemovalEntry) : ℕ → ℕ :=
  entry.savedEdges.zipIdx.foldl (fun acc p => Function.update acc p.1 (p.2 + 1)) c

/-- Extend a coloring `c'` of `G[V']` to a coloring of `G` by lifting `c'` to `G` and restoring the
removal record in reverse order. -/
def extendColoring (G : Multigraph) (V' : Finset ℕ) (record : List RemovalEntry) (c' : ℕ → ℕ) :
    ℕ → ℕ :=
  record.reverse.foldl extendStep (liftColoring G V' c')

/-! ## Invariants of the peeling loop -/

/-- Reverse-order record invariant: starting from `present`, restoring the entries of `L` in order
adds each removed vertex along with all edges between it and the already-present vertices, at most
`k` of them. -/
def ExtendRecordInv (G : Multigraph) (k : ℕ) : Finset ℕ → List RemovalEntry → Prop
  | _, [] => True
  | present, entry :: rest =>
    entry.vertex ∉ present ∧
    entry.savedEdges.Nodup ∧
    entry.savedEdges.length ≤ k ∧
    (∀ j, j ∈ entry.savedEdges ↔
      j < G.m ∧ G.IsMeeting {entry.vertex} j ∧ G.IsInside (insert entry.vertex present) j) ∧
    ExtendRecordInv G k (insert entry.vertex present) rest

/-- Loop invariant for `PeelState`. -/
structure PeelInv (G : Multigraph) (k : ℕ) (st : PeelState) : Prop where
  rem_sub : st.remaining ⊆ Finset.range G.n
  queue_nodup : st.queue.Nodup
  queue_mem_rem : ∀ v ∈ st.queue, v ∈ st.remaining
  curDeg_eq : ∀ v ∈ st.remaining, st.curDeg v = (inducedSubgraph G st.remaining).degree v
  queue_iff : ∀ v ∈ st.remaining, v ∈ st.queue ↔ st.curDeg v ≤ k
  record_inv : ExtendRecordInv G k st.remaining st.record.reverse
  union_eq : st.remaining ∪ (st.record.map RemovalEntry.vertex).toFinset = Finset.range G.n

private lemma otherEndpoint_spec {G : Multigraph} (hG : G.IsValid) {v j : ℕ}
    (hm : G.IsMeeting {v} j) :
    otherEndpoint G v j ≠ v ∧
    G.IsMeeting {otherEndpoint G v j} j ∧
    ∀ u, u ≠ v → (otherEndpoint G v j = u ↔ G.IsMeeting {u} j) := by
  obtain ⟨e, he, hend⟩ := Multigraph.isMeeting_iff.mp hm
  have hv := hG e (List.mem_of_getElem? he)
  simp only [Finset.mem_singleton] at hend
  unfold otherEndpoint
  rw [he]
  rcases hend with h1 | h2
  · simp only [h1, ↓reduceIte]
    refine ⟨by rw [← h1]; exact hv.2.2.symm,
      Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr (Finset.mem_singleton_self _)⟩, fun u huv => ?_⟩
    rw [Multigraph.isMeeting_iff]
    constructor
    · intro h; exact ⟨e, he, Or.inr (Finset.mem_singleton.mpr h)⟩
    · rintro ⟨e', he', hu1 | hu2⟩
      · rw [he] at he'; cases he'
        exact absurd ((Finset.mem_singleton.mp hu1).symm.trans h1) huv
      · rw [he] at he'; cases he'
        exact Finset.mem_singleton.mp hu2
  · have hne : e.1 ≠ v := by rw [← h2]; exact hv.2.2
    simp only [hne, ↓reduceIte]
    refine ⟨hne, Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl (Finset.mem_singleton_self _)⟩,
      fun u huv => ?_⟩
    rw [Multigraph.isMeeting_iff]
    constructor
    · intro h; exact ⟨e, he, Or.inl (Finset.mem_singleton.mpr h)⟩
    · rintro ⟨e', he', hu1 | hu2⟩
      · rw [he] at he'; cases he'
        exact Finset.mem_singleton.mp hu1
      · rw [he] at he'; cases he'
        exact absurd ((Finset.mem_singleton.mp hu2).symm.trans h2) huv

private lemma otherEndpoint_mem_of_isInside {G : Multigraph} (hG : G.IsValid)
    {S : Finset ℕ} {v j : ℕ} (hm : G.IsMeeting {v} j) (hin : G.IsInside S j) :
    otherEndpoint G v j ∈ S.erase v := by
  have ⟨hne, hm', _⟩ := otherEndpoint_spec hG hm
  obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
  obtain ⟨e', he', hu1 | hu2⟩ := Multigraph.isMeeting_iff.mp hm'
  · rw [he] at he'; cases he'
    rw [Finset.mem_singleton] at hu1
    exact Finset.mem_erase.mpr ⟨hne, hu1 ▸ h1⟩
  · rw [he] at he'; cases he'
    rw [Finset.mem_singleton] at hu2
    exact Finset.mem_erase.mpr ⟨hne, hu2 ▸ h2⟩

private lemma peelProcessEdge_foldl_inv {G : Multigraph} {k v : ℕ} {rem' : Finset ℕ}
    (L : List ℕ) (hL : ∀ j ∈ L, otherEndpoint G v j ∈ rem')
    (deg₀ : ℕ → ℕ) (q₀ : List ℕ)
    (hnd : q₀.Nodup) (hsub : ∀ u ∈ q₀, u ∈ rem')
    (hiff : ∀ u ∈ rem', u ∈ q₀ ↔ deg₀ u ≤ k)
    (hge : ∀ u ∈ rem', L.countP (fun j => decide (otherEndpoint G v j = u)) ≤ deg₀ u) :
    let res := L.foldl (peelProcessEdge G k v) (deg₀, q₀)
    res.2.Nodup ∧
    (∀ u ∈ res.2, u ∈ rem') ∧
    (∀ u ∈ rem', res.1 u = deg₀ u - L.countP (fun j => decide (otherEndpoint G v j = u))) ∧
    (∀ u ∈ rem', u ∈ res.2 ↔ res.1 u ≤ k) := by
  induction L generalizing deg₀ q₀ with
  | nil =>
    exact ⟨hnd, hsub, fun u _ => by simp, hiff⟩
  | cons j t ih =>
    dsimp only [List.foldl_cons, peelProcessEdge]
    set u₀ := otherEndpoint G v j
    have hu₀_rem : u₀ ∈ rem' := hL j (by simp)
    have hge_u₀ : 1 + t.countP (fun e => decide (otherEndpoint G v e = u₀)) ≤ deg₀ u₀ := by
      have h := hge u₀ hu₀_rem
      simp only [List.countP_cons, u₀, decide_true, ↓reduceIte] at h
      dsimp only [u₀]
      omega
    have hdeg_pos : 1 ≤ deg₀ u₀ := by omega
    let deg' := Function.update deg₀ u₀ (deg₀ u₀ - 1)
    let q' := if deg₀ u₀ - 1 = k then q₀ ++ [u₀] else q₀
    have hnd' : q'.Nodup := by
      dsimp only [q']
      split_ifs with hdrop
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton u₀, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hxu
        rw [hxu] at hx
        have hle := (hiff u₀ hu₀_rem).mp hx
        omega
      · exact hnd
    have hsub' : ∀ u ∈ q', u ∈ rem' := by
      intro u hu
      dsimp only [q'] at hu
      split_ifs at hu with hdrop
      · rcases List.mem_append.mp hu with h | h
        · exact hsub u h
        · rw [List.mem_singleton.mp h]; exact hu₀_rem
      · exact hsub u hu
    have hiff' : ∀ u ∈ rem', u ∈ q' ↔ deg' u ≤ k := by
      intro u hu
      dsimp only [q', deg']
      by_cases hu_eq : u = u₀
      · rw [hu_eq]
        simp only [Function.update_self]
        split_ifs with hdrop
        · simp [hdrop]
        · rw [hiff u₀ hu₀_rem]; omega
      · simp only [Function.update_of_ne hu_eq]
        split_ifs with hdrop
        · rw [List.mem_append, List.mem_singleton, or_iff_left hu_eq, hiff u hu]
        · exact hiff u hu
    have hge' : ∀ u ∈ rem', t.countP (fun e => decide (otherEndpoint G v e = u)) ≤ deg' u := by
      intro u hu
      have h := hge u hu
      simp only [List.countP_cons] at h
      dsimp only [deg']
      by_cases hu_eq : u = u₀
      · subst hu_eq; simp only [Function.update_self]; omega
      · have hne : u₀ ≠ u := Ne.symm hu_eq
        simp only [Function.update_of_ne hu_eq, u₀, hne, decide_false, Bool.false_eq_true,
          ↓reduceIte, add_zero] at h ⊢
        exact h
    have hih := ih (fun e he => hL e (by simp [he])) deg' q' hnd' hsub' hiff' hge'
    refine ⟨hih.1, hih.2.1, fun u hu => ?_, hih.2.2.2⟩
    rw [hih.2.2.1 u hu]
    dsimp only [deg']
    simp only [List.countP_cons]
    by_cases hu_eq : u = u₀
    · subst hu_eq
      simp only [Function.update_self, u₀, decide_true, ↓reduceIte]
      omega
    · have hne : u₀ ≠ u := Ne.symm hu_eq
      simp only [Function.update_of_ne hu_eq, u₀, hne, decide_false, Bool.false_eq_true,
        ↓reduceIte, add_zero]

private lemma degree_erase_add_saved {G : Multigraph} (hG : G.IsValid) {rem : Finset ℕ}
    {v u : ℕ} (hu : u ∈ rem.erase v) :
    (inducedSubgraph G (rem.erase v)).degree u +
      ((List.range G.m).filter fun j =>
        decide (G.IsMeeting {v} j ∧ G.IsInside rem j)).countP
          (fun j => decide (otherEndpoint G v j = u)) =
    (inducedSubgraph G rem).degree u := by
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  rw [inducedSubgraph_degree_eq, inducedSubgraph_degree_eq]
  have hcount : ((List.range G.m).filter fun j =>
      decide (G.IsMeeting {v} j ∧ G.IsInside rem j)).countP
        (fun j => decide (otherEndpoint G v j = u)) =
      ((Finset.range G.m).filter fun j =>
        G.IsMeeting {u} j ∧ G.IsInside rem j ∧ G.IsMeeting {v} j).card := by
    rw [List.countP_eq_length_filter, List.filter_filter]
    have hnd : ((List.range G.m).filter fun j =>
        (decide (otherEndpoint G v j = u) &&
          decide (G.IsMeeting {v} j ∧ G.IsInside rem j))).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hoe, hmv, hin⟩
      exact ⟨hlt, ((otherEndpoint_spec hG hmv).2.2 u huv).mp hoe, hin, hmv⟩
    · rintro ⟨hlt, hmu, hin, hmv⟩
      exact ⟨hlt, ((otherEndpoint_spec hG hmv).2.2 u huv).mpr hmu, hmv, hin⟩
  rw [hcount]
  have hunion :
      (Finset.range G.m).filter (fun j => G.IsMeeting {u} j ∧ G.IsInside rem j) =
      (Finset.range G.m).filter (fun j => G.IsMeeting {u} j ∧ G.IsInside (rem.erase v) j) ∪
      (Finset.range G.m).filter (fun j => G.IsMeeting {u} j ∧ G.IsInside rem j ∧ G.IsMeeting {v} j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hlt, hmu, hin⟩
      by_cases hmv : G.IsMeeting {v} j
      · exact Or.inr ⟨hlt, hmu, hin, hmv⟩
      · refine Or.inl ⟨hlt, hmu, ?_⟩
        obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
        rw [Multigraph.isInside_iff]
        refine ⟨e, he, Finset.mem_erase.mpr ⟨?_, h1⟩, Finset.mem_erase.mpr ⟨?_, h2⟩⟩
        · intro heq; exact hmv (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl (Finset.mem_singleton.mpr heq)⟩)
        · intro heq; exact hmv (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr (Finset.mem_singleton.mpr heq)⟩)
    · rintro (⟨hlt, hmu, hin⟩ | ⟨hlt, hmu, hin, _⟩)
      · refine ⟨hlt, hmu, ?_⟩
        obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
        exact Multigraph.isInside_iff.mpr ⟨e, he, Finset.erase_subset v rem h1, Finset.erase_subset v rem h2⟩
      · exact ⟨hlt, hmu, hin⟩
  have hdisj : Disjoint
      ((Finset.range G.m).filter fun j => G.IsMeeting {u} j ∧ G.IsInside (rem.erase v) j)
      ((Finset.range G.m).filter fun j => G.IsMeeting {u} j ∧ G.IsInside rem j ∧ G.IsMeeting {v} j) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hin := (Finset.mem_filter.mp hj1).2.2
    have hmv := (Finset.mem_filter.mp hj2).2.2.2
    obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
    obtain ⟨e', he', hv1 | hv2⟩ := Multigraph.isMeeting_iff.mp hmv
    · rw [he] at he'; cases he'; exact (Finset.mem_erase.mp h1).1 (Finset.mem_singleton.mp hv1)
    · rw [he] at he'; cases he'; exact (Finset.mem_erase.mp h2).1 (Finset.mem_singleton.mp hv2)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma peelInit_inv {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    PeelInv G k (peelInit G k) := by
  refine ⟨Finset.Subset.rfl, List.Nodup.filter _ List.nodup_range, ?_, ?_, ?_, trivial, by simp [peelInit]⟩
  · intro v hv
    simp only [peelInit, List.mem_filter, List.mem_range] at hv
    exact Finset.mem_range.mpr hv.1
  · intro v _
    dsimp only [peelInit]
    rw [degree_eq_card_filter, inducedSubgraph_degree_eq]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hlt, hm⟩ => ⟨hlt, hm, isInside_range_of_isValid hG hlt⟩, fun ⟨hlt, hm, _⟩ => ⟨hlt, hm⟩⟩
  · intro v hv
    simp only [peelInit, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp hv, h⟩⟩

lemma peelStep_inv {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : PeelState}
    (hinv : PeelInv G k st) : PeelInv G k (peelStep G k st) := by
  cases hq : st.queue with
  | nil => simpa [peelStep, hq] using hinv
  | cons v rest =>
    dsimp only [peelStep]
    rw [hq]
    dsimp only
    have hv_rem : v ∈ st.remaining := hinv.queue_mem_rem v (by rw [hq]; simp)
    have hnd_cons : (v :: rest).Nodup := hq ▸ hinv.queue_nodup
    have ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd_cons
    let rem' := st.remaining.erase v
    let saved := (List.range G.m).filter fun j =>
      decide (G.IsMeeting {v} j ∧ G.IsInside st.remaining j)
    have hrest_sub : ∀ u ∈ rest, u ∈ rem' := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hv_not_rest (h ▸ hu),
        hinv.queue_mem_rem u (by rw [hq]; simp [hu])⟩
    have hrest_iff : ∀ u ∈ rem', u ∈ rest ↔ st.curDeg u ≤ k := by
      intro u hu
      have ⟨huv, hu_rem⟩ := Finset.mem_erase.mp hu
      have h := hinv.queue_iff u hu_rem
      rw [hq, List.mem_cons, or_iff_right huv] at h
      exact h
    have hsaved_sub : ∀ j ∈ saved, otherEndpoint G v j ∈ rem' := by
      intro j hj
      simp only [saved, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      exact otherEndpoint_mem_of_isInside hG hj.2.1 hj.2.2
    have hge : ∀ u ∈ rem',
        saved.countP (fun j => decide (otherEndpoint G v j = u)) ≤ st.curDeg u := by
      intro u hu
      have hu_rem := Finset.erase_subset v st.remaining hu
      rw [hinv.curDeg_eq u hu_rem, ← degree_erase_add_saved hG hu]
      exact Nat.le_add_left _ _
    have hfold := peelProcessEdge_foldl_inv saved hsaved_sub st.curDeg rest
      hrest_nd hrest_sub hrest_iff hge
    have hsaved_len : saved.length ≤ k := by
      have hnd_s : saved.Nodup := List.Nodup.filter _ List.nodup_range
      have hcard_s : saved.length = (inducedSubgraph G st.remaining).degree v := by
        rw [← List.toFinset_card_of_nodup hnd_s, inducedSubgraph_degree_eq]
        congr 1; ext j
        simp [saved]
      rw [hcard_s, ← hinv.curDeg_eq v hv_rem]
      exact (hinv.queue_iff v hv_rem).mp (by rw [hq]; simp)
    have hins : insert v rem' = st.remaining := Finset.insert_erase hv_rem
    refine ⟨(Finset.erase_subset v st.remaining).trans hinv.rem_sub, hfold.1, hfold.2.1,
      fun u hu => ?_, hfold.2.2.2, ?_, ?_⟩
    · dsimp only at hu ⊢
      change (saved.foldl (peelProcessEdge G k v) (st.curDeg, rest)).1 u =
        (inducedSubgraph G rem').degree u
      rw [hfold.2.2.1 u hu, hinv.curDeg_eq u (Finset.erase_subset v st.remaining hu),
        ← degree_erase_add_saved hG hu]
      exact Nat.add_sub_cancel _ _
    · rw [List.reverse_append]
      dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        ExtendRecordInv]
      refine ⟨Finset.notMem_erase v st.remaining, List.Nodup.filter _ List.nodup_range,
        hsaved_len, fun j => ?_, by rw [hins]; exact hinv.record_inv⟩
      rw [hins]
      simp
    · dsimp only
      simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton]
      rw [← hinv.union_eq]
      simp only [Finset.mem_union, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hv_rem]
      · simp [hxv]

lemma peelStep_card_lt {G : Multigraph} {k : ℕ} {st : PeelState}
    (hinv : PeelInv G k st) (hne : st.queue ≠ []) :
    (peelStep G k st).remaining.card + 1 = st.remaining.card := by
  cases hq : st.queue with
  | nil => exact (hne hq).elim
  | cons v rest =>
    dsimp only [peelStep]
    rw [hq]
    dsimp only
    exact Finset.card_erase_add_one (hinv.queue_mem_rem v (by rw [hq]; simp))

lemma peelStep_iterate_inv {G : Multigraph} (hG : G.IsValid) (k n : ℕ) :
    PeelInv G k ((peelStep G k)^[n] (peelInit G k)) := by
  induction n with
  | zero => exact peelInit_inv hG k
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact peelStep_inv hG ih

lemma peelStep_iterate_empty {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    ∀ n st, PeelInv G k st → st.remaining.card ≤ n →
      ((peelStep G k)^[n] st).queue = [] := by
  intro n
  induction n with
  | zero =>
    intro st hinv hle
    have hempty : st.remaining = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
    cases hq : st.queue with
    | nil => exact hq
    | cons v rest =>
      have hv := hinv.queue_mem_rem v (by rw [hq]; simp)
      rw [hempty] at hv
      exact absurd hv (Finset.notMem_empty v)
  | succ m ih =>
    intro st hinv hle
    rw [Function.iterate_succ_apply]
    by_cases hq : st.queue = []
    · have hfix : peelStep G k st = st := by simp [peelStep, hq]
      have hconst : ∀ r, (peelStep G k)^[r] st = st := by
        intro r; induction r with
        | zero => rfl
        | succ r' ihr => rw [Function.iterate_succ_apply', ihr, hfix]
      rw [hfix, hconst m, hq]
    · have hcard := peelStep_card_lt hinv hq
      exact ih (peelStep G k st) (peelStep_inv hG hinv) (by omega)

lemma peelRun_inv {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    PeelInv G k (peelRun G k) :=
  peelStep_iterate_inv hG k G.n

lemma peelRun_queue_empty {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    (peelRun G k).queue = [] :=
  peelStep_iterate_empty hG k G.n (peelInit G k) (peelInit_inv hG k) (by simp [peelInit])

/-! ## Extending a coloring from `G[V']` back to `G` (part 2b) -/

/-- One reverse-order restoration step preserves a valid partial `k`-coloring whose colored edges
are precisely the edges inside the currently restored vertex set `present`. -/
lemma extendStep_prop {G : Multigraph} {k : ℕ}
    {present : Finset ℕ} {c : ℕ → ℕ} {entry : RemovalEntry}
    (hc_part : G.IsPartialColoring k c)
    (hc_dom : ∀ j < G.m, c j ≠ 0 ↔ G.IsInside present j)
    (hv_not : entry.vertex ∉ present)
    (hnd : entry.savedEdges.Nodup)
    (hlen : entry.savedEdges.length ≤ k)
    (hsaved : ∀ j, j ∈ entry.savedEdges ↔
      j < G.m ∧ G.IsMeeting {entry.vertex} j ∧ G.IsInside (insert entry.vertex present) j) :
    G.IsPartialColoring k (extendStep c entry) ∧
    (∀ j < G.m, extendStep c entry j ≠ 0 ↔ G.IsInside (insert entry.vertex present) j) := by
  -- Characterize the values of `extendStep c entry` by induction on `savedEdges.zipIdx`.
  have hfold_val : ∀ (L : List ℕ) (offset : ℕ) (acc : ℕ → ℕ), L.Nodup →
      (∀ j, (L.zipIdx offset).foldl (fun f p => Function.update f p.1 (p.2 + 1)) acc j =
        if j ∈ L then offset + L.idxOf j + 1 else acc j) := by
    intro L
    induction L with
    | nil => intro offset acc _ j; simp
    | cons a t ih =>
      intro offset acc hnd_L j
      have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd_L
      simp only [List.zipIdx_cons, List.foldl_cons]
      rw [ih (offset + 1) (Function.update acc a (offset + 1)) ht_nd j]
      by_cases hjt : j ∈ t
      · have hja : j ≠ a := fun h => ha_not (h ▸ hjt)
        simp only [hjt, ↓reduceIte, List.mem_cons, hja, false_or, List.idxOf_cons_ne _ hja.symm]
        omega
      · simp only [hjt, ↓reduceIte, List.mem_cons, or_false]
        by_cases hja : j = a
        · subst hja; simp [Function.update_self, List.idxOf_cons_self]
        · simp [hja]
  have hval : ∀ j, extendStep c entry j =
      if j ∈ entry.savedEdges then entry.savedEdges.idxOf j + 1 else c j := by
    intro j
    simpa [extendStep] using hfold_val entry.savedEdges 0 c hnd j
  -- Every saved edge is not inside `present`.
  have hsaved_not_in : ∀ j ∈ entry.savedEdges, ¬ G.IsInside present j := by
    intro j hj hin
    have hmv := ((hsaved j).mp hj).2.1
    obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
    obtain ⟨e', he', hv1 | hv2⟩ := Multigraph.isMeeting_iff.mp hmv
    · rw [he] at he'; cases he'; exact hv_not (Finset.mem_singleton.mp hv1 ▸ h1)
    · rw [he] at he'; cases he'; exact hv_not (Finset.mem_singleton.mp hv2 ▸ h2)
  refine ⟨⟨fun j hj => ?_, fun col h1 hk => ?_⟩, fun j hj => ?_⟩
  · rw [hval j]
    split_ifs with hmem
    · have hlt := List.idxOf_lt_length_of_mem hmem
      omega
    · exact hc_part.1 j hj
  · -- Each color `col ∈ {1, …, k}` gains at most one edge (at index `col - 1` of `savedEdges`).
    have hno_old : ∀ j ∈ {j | c j = col}, ¬ G.IsMeeting {entry.vertex} j := by
      intro j hj hmv
      have hlt : j < G.m := hmv.lt_m
      have hne0 : c j ≠ 0 := by
        have : c j = col := hj
        omega
      have hin := (hc_dom j hlt).mp hne0
      obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
      obtain ⟨e', he', hv1 | hv2⟩ := Multigraph.isMeeting_iff.mp hmv
      · rw [he] at he'; cases he'; exact hv_not (Finset.mem_singleton.mp hv1 ▸ h1)
      · rw [he] at he'; cases he'; exact hv_not (Finset.mem_singleton.mp hv2 ▸ h2)
    by_cases hcol_lt : col - 1 < entry.savedEdges.length
    · let e_new := entry.savedEdges[col - 1]'hcol_lt
      have he_mem : e_new ∈ entry.savedEdges := List.getElem_mem hcol_lt
      have he_mv : G.IsMeeting {entry.vertex} e_new := ((hsaved e_new).mp he_mem).2.1
      refine (Multigraph.isForest_insert_of_not_meeting (hc_part.2 col h1 hk) he_mv hno_old).mono ?_
      intro j hj
      dsimp only [Set.mem_ofPred_eq] at hj
      rw [hval j] at hj
      split_ifs at hj with hmem
      · left
        have hidx_eq : entry.savedEdges.idxOf j = col - 1 := by omega
        have hidx_lt := List.idxOf_lt_length_of_mem hmem
        calc j = entry.savedEdges[entry.savedEdges.idxOf j]'hidx_lt := (List.getElem_idxOf hidx_lt).symm
          _ = e_new := by simp only [e_new, hidx_eq]
      · right; exact hj
    · refine (hc_part.2 col h1 hk).mono ?_
      intro j hj
      dsimp only [Set.mem_ofPred_eq] at hj ⊢
      rw [hval j] at hj
      split_ifs at hj with hmem
      · have hidx_lt := List.idxOf_lt_length_of_mem hmem
        omega
      · exact hj
  · rw [hval j]
    split_ifs with hmem
    · simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_iff]
      exact ((hsaved j).mp hmem).2.2
    · rw [hc_dom j hj]
      constructor
      · intro hin
        obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
        exact Multigraph.isInside_iff.mpr
          ⟨e, he, Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
      · intro hin
        have hnot_mv : ¬ G.IsMeeting {entry.vertex} j := fun hmv =>
          hmem ((hsaved j).mpr ⟨hj, hmv, hin⟩)
        obtain ⟨e, he, h1, h2⟩ := Multigraph.isInside_iff.mp hin
        rw [Multigraph.isInside_iff]
        refine ⟨e, he, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h1 with h | h
          · exact absurd (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl (Finset.mem_singleton.mpr h)⟩) hnot_mv
          · exact h
        · rcases Finset.mem_insert.mp h2 with h | h
          · exact absurd (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr (Finset.mem_singleton.mpr h)⟩) hnot_mv
          · exact h

/-- Folding `extendStep` over any valid removal record (`ExtendRecordInv`) extends a partial
`k`-coloring on `present` to a partial `k`-coloring on `present` together with all restored
vertices, valid for any removal order. -/
lemma extendColoring_foldl {G : Multigraph} {k : ℕ}
    (L : List RemovalEntry) (present : Finset ℕ) (c : ℕ → ℕ)
    (hrec : ExtendRecordInv G k present L)
    (hc_part : G.IsPartialColoring k c)
    (hc_dom : ∀ j < G.m, c j ≠ 0 ↔ G.IsInside present j) :
    G.IsPartialColoring k (L.foldl extendStep c) ∧
    ∀ j < G.m, L.foldl extendStep c j ≠ 0 ↔
      G.IsInside (present ∪ (L.map RemovalEntry.vertex).toFinset) j := by
  induction L generalizing present c with
  | nil =>
    simpa using ⟨hc_part, hc_dom⟩
  | cons entry rest ih =>
    obtain ⟨hv_not, hnd, hlen, hsaved, hrest⟩ := hrec
    have ⟨hc_part', hc_dom'⟩ := extendStep_prop hc_part hc_dom hv_not hnd hlen hsaved
    have hih := ih (insert entry.vertex present) (extendStep c entry) hrest hc_part' hc_dom'
    refine ⟨hih.1, fun j hj => ?_⟩
    dsimp only [List.foldl_cons]
    rw [hih.2 j hj]
    have hset : insert entry.vertex present ∪ (rest.map RemovalEntry.vertex).toFinset =
        present ∪ ((entry :: rest).map RemovalEntry.vertex).toFinset := by
      ext x; simp
    rw [hset]

/-! ## Lemma 6.1 -/

/-- **Lemma 6.1(1)** (Section 6.1): if `k ≥ m`, `directColoring G` is a
complete coloring of `G` with `k` colors. -/
lemma lemma_6_1_part1 {G : Multigraph} {k : ℕ} (hk : G.m ≤ k) :
    G.IsColoring k (directColoring G) := by
  unfold directColoring
  by_cases hm : G.m = 0
  · simp only [hm, ↓reduceIte]
    refine ⟨⟨fun j hj => by omega, fun i _ _ => ?_⟩, fun j hj => by omega⟩
    have hset : {j : ℕ | 0 = i} = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [hset]; exact isForest_empty G
  · simp only [hm, ↓reduceIte]
    exact isColoring_of_m_le G hk

/-- **Lemma 6.1(2a)** (Section 6.1): every remaining vertex has degree at
least `k + 1` in `G' = peeledGraph G k`; if `V'` is nonempty, then `|V'| ≥ 2`, `k|V'| ≤ 2m'`, and
`|V'| ≤ m'`. -/
lemma lemma_6_1_part2a {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k) :
    let V' := peeledVerts G k
    let G' := peeledGraph G k
    V' ⊆ Finset.range G.n ∧
    G'.edges.Sublist G.edges ∧
    (∀ v ∈ V', k + 1 ≤ G'.degree v) ∧
    (V'.Nonempty → 2 ≤ V'.card ∧ k * V'.card ≤ 2 * G'.m ∧ V'.card ≤ G'.m) := by
  have hinv := peelRun_inv hG k
  have hq := peelRun_queue_empty hG k
  dsimp only [peeledVerts, peeledGraph]
  have hdeg : ∀ v ∈ (peelRun G k).remaining,
      k + 1 ≤ (inducedSubgraph G (peelRun G k).remaining).degree v := by
    intro v hv
    have hnot_q : v ∉ (peelRun G k).queue := by rw [hq]; simp
    have hgt : ¬ (peelRun G k).curDeg v ≤ k := fun h => hnot_q ((hinv.queue_iff v hv).mpr h)
    rw [← hinv.curDeg_eq v hv]
    omega
  refine ⟨hinv.rem_sub, inducedSubgraph_edges_sublist G _, hdeg, fun ⟨v₀, hv₀⟩ => ?_⟩
  have hhand : ∑ v ∈ (peelRun G k).remaining,
      (inducedSubgraph G (peelRun G k).remaining).degree v =
      2 * (inducedSubgraph G (peelRun G k).remaining).m := by
    refine sum_degree_eq_two_mul_m_of_inside fun e he => ?_
    rw [Multigraph.inducedSubgraph_edges] at he
    have ⟨heG, hdec⟩ := List.mem_filter.mp he
    have ⟨h1, h2⟩ := of_decide_eq_true hdec
    exact ⟨h1, h2, (hG e heG).2.2⟩
  have hsum_ge : (k + 1) * (peelRun G k).remaining.card ≤
      2 * (inducedSubgraph G (peelRun G k).remaining).m := by
    rw [← hhand]
    calc (k + 1) * (peelRun G k).remaining.card
        = ∑ _v ∈ (peelRun G k).remaining, (k + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ (peelRun G k).remaining,
            (inducedSubgraph G (peelRun G k).remaining).degree v :=
          Finset.sum_le_sum fun v hv => hdeg v hv
  have hcard2 : 2 ≤ (peelRun G k).remaining.card := by
    have hpos : 0 < (inducedSubgraph G (peelRun G k).remaining).degree v₀ := by
      have := hdeg v₀ hv₀; omega
    rw [degree_eq_card_filter, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    have ⟨hjm, hmv⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_range.mp hjm
    set e := (inducedSubgraph G (peelRun G k).remaining).edges[j]'hlt
    have he_mem : e ∈ G.edges.filter fun e =>
        decide (e.1 ∈ (peelRun G k).remaining ∧ e.2 ∈ (peelRun G k).remaining) := by
      rw [← Multigraph.inducedSubgraph_edges]
      exact List.getElem_mem hlt
    have ⟨heG, hdec⟩ := List.mem_filter.mp he_mem
    have ⟨h1, h2⟩ := of_decide_eq_true hdec
    have hne := (hG e heG).2.2
    have hpair_sub : ({e.1, e.2} : Finset ℕ) ⊆ (peelRun G k).remaining := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · rw [Finset.mem_singleton.mp hx2]; exact h2
    calc 2 = ({e.1, e.2} : Finset ℕ).card := (Finset.card_pair hne).symm
      _ ≤ (peelRun G k).remaining.card := Finset.card_le_card hpair_sub
  refine ⟨hcard2, ?_, ?_⟩
  · have : k * (peelRun G k).remaining.card ≤ (k + 1) * (peelRun G k).remaining.card :=
      Nat.mul_le_mul_right _ (Nat.le_succ k)
    omega
  · have : 2 * (peelRun G k).remaining.card ≤ (k + 1) * (peelRun G k).remaining.card :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Lemma 6.1(2b)** (Section 6.1): any complete coloring of
`G' = peeledGraph G k` with `k` colors extends via `extendColoring` to a complete coloring of `G`
with `k` colors. (When `V' = ∅`, `fun _ => 0` is already a complete coloring of `G'`.) -/
lemma lemma_6_1_part2b {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c' : ℕ → ℕ}
    (hc' : (peeledGraph G k).IsColoring k c') :
    G.IsColoring k (extendColoring G (peeledVerts G k) (peelRecord G k) c') := by
  have hinv := peelRun_inv hG k
  have ⟨hpart, hdom⟩ := extendColoring_foldl (peelRecord G k).reverse (peeledVerts G k)
    (liftColoring G (peeledVerts G k) c') hinv.record_inv (isPartialColoring_lift hc'.1)
    (fun j hj => liftColoring_ne_zero_iff hc' hj)
  refine ⟨hpart, fun j hj => ?_⟩
  dsimp only [extendColoring]
  rw [hdom j hj]
  have hunion : peeledVerts G k ∪ ((peelRecord G k).reverse.map RemovalEntry.vertex).toFinset =
      Finset.range G.n := by
    rw [List.map_reverse, List.toFinset_reverse]
    exact hinv.union_eq
  rw [hunion]
  exact isInside_range_of_isValid hG hj

/-- When `V' = ∅`, the empty coloring `fun _ => 0` is a complete coloring of `peeledGraph G k` and
thus extends to a complete coloring of `G`. -/
lemma lemma_6_1_part2b_empty {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    (hempty : peeledVerts G k = ∅) :
    G.IsColoring k (extendColoring G (peeledVerts G k) (peelRecord G k) (fun _ => 0)) := by
  refine lemma_6_1_part2b hG ?_
  have hm0 : (peeledGraph G k).m = 0 := by
    unfold peeledGraph Multigraph.m
    rw [Multigraph.inducedSubgraph_edges]
    simp [hempty]
  refine ⟨⟨fun j hj => by omega, fun i h1 _ => ?_⟩, fun j hj => by omega⟩
  have hset : {j : ℕ | 0 = i} = ∅ := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
  rw [hset]; exact isForest_empty _

/-- **Lemma 6.1(2c)** (Section 6.1): every violating set of `G'` is a
violating set of `G`, and any complete coloring of `G` restricts to a complete coloring of `G'`. -/
lemma lemma_6_1_part2c {G : Multigraph} (k : ℕ) :
    (∀ S, (peeledGraph G k).IsViolatingSet k S → G.IsViolatingSet k S) ∧
    (∀ c, G.IsColoring k c → (peeledGraph G k).IsColoring k (restrictColoring G (peeledVerts G k) c)) :=
  ⟨fun _ hS => inducedSubgraph_isViolatingSet hS, fun _ hc => isColoring_restrict hc⟩

/-- **Lemma 6.1** (Removing vertices of small degree, Section 6.1). -/
theorem lemma_6_1 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k) :
    (G.m ≤ k → G.IsColoring k (directColoring G)) ∧
    let V' := peeledVerts G k
    let G' := peeledGraph G k
    V' ⊆ Finset.range G.n ∧
    G'.edges.Sublist G.edges ∧
    (∀ v ∈ V', k + 1 ≤ G'.degree v) ∧
    (V'.Nonempty → 2 ≤ V'.card ∧ k * V'.card ≤ 2 * G'.m ∧ V'.card ≤ G'.m) ∧
    (∀ c', G'.IsColoring k c' → G.IsColoring k (extendColoring G V' (peelRecord G k) c')) ∧
    (V' = ∅ → G.IsColoring k (extendColoring G V' (peelRecord G k) (fun _ => 0))) ∧
    (∀ S, G'.IsViolatingSet k S → G.IsViolatingSet k S) ∧
    (∀ c, G.IsColoring k c → G'.IsColoring k (restrictColoring G V' c)) := by
  have h2a := lemma_6_1_part2a hG hk
  have h2c := lemma_6_1_part2c (G := G) k
  exact ⟨lemma_6_1_part1, h2a.1, h2a.2.1, h2a.2.2.1, h2a.2.2.2,
    fun _ hc' => lemma_6_1_part2b hG hc',
    fun hempty => lemma_6_1_part2b_empty hG hempty, h2c.1, h2c.2⟩

/-- Compacted form of Lemma 6.1 for `G_c = peeledCompact G k` (whose vertex count is `n' = |V'|`,
ready to pass to Algorithm 4). -/
theorem lemma_6_1_compact {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k) :
    let Gc := peeledCompact G k
    Gc.IsValid ∧
    Gc.n = (peeledVerts G k).card ∧
    Gc.n ≤ G.n ∧
    Gc.m ≤ G.m ∧
    (∀ v < Gc.n, k + 1 ≤ Gc.degree v) ∧
    (0 < Gc.n → 2 ≤ Gc.n ∧ k * Gc.n ≤ 2 * Gc.m ∧ Gc.n ≤ Gc.m) ∧
    (∀ c', Gc.IsColoring k c' →
      G.IsColoring k (extendColoring G (peeledVerts G k) (peelRecord G k) c')) ∧
    (Gc.n = 0 →
      G.IsColoring k (extendColoring G (peeledVerts G k) (peelRecord G k) (fun _ => 0))) ∧
    (∀ S, Gc.IsViolatingSet k S →
      G.IsViolatingSet k (S.image fun i => (compactVerts (peeledVerts G k)).getD i 0)) ∧
    (∀ c, G.IsColoring k c →
      Gc.IsColoring k (restrictColoring G (peeledVerts G k) c)) := by
  have h2a := lemma_6_1_part2a hG hk
  refine ⟨compactSubgraph_isValid hG _, rfl, ?_, ?_, fun v hv => ?_, fun hpos => ?_,
    fun c' hc' => lemma_6_1_part2b hG ((compactSubgraph_isColoring_iff hG _ k c').mp hc'),
    fun hzero => lemma_6_1_part2b_empty hG (Finset.card_eq_zero.mp hzero),
    fun S hS => compactSubgraph_isViolatingSet h2a.1 hS,
    fun c hc => (compactSubgraph_isColoring_iff hG _ k _).mpr (isColoring_restrict hc)⟩
  · calc (peeledCompact G k).n = (peeledVerts G k).card := rfl
      _ ≤ (Finset.range G.n).card := Finset.card_le_card h2a.1
      _ = G.n := Finset.card_range G.n
  · rw [peeledCompact, compactSubgraph_m]; exact inducedSubgraph_m_le G _
  · rw [peeledCompact, compactSubgraph_degree G _ hv]
    have hv' : v < (compactVerts (peeledVerts G k)).length := by
      rwa [compactVerts_length]
    exact h2a.2.2.1 _ ((mem_compactVerts_iff _ _).mp (List.getElem_mem hv'))
  · have hne : (peeledVerts G k).Nonempty := Finset.card_pos.mp hpos
    have h := h2a.2.2.2 hne
    simpa [peeledCompact, peeledGraph, compactSubgraph_n, compactSubgraph_m] using h

end Arboricity.Full
