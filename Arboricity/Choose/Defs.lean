module

public import Arboricity.Statement.Multigraph
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definitions for Section 5.2 (algorithm `Choose`)

This file gives the mathematical definitions of Section 5.2 (*Choosing vertices with nonnegative
weights*) of *Constructive Arboricity in Almost-Linear Time*:

* `IsCutEdge` and `cut`: for an edge set `F`, `cut G F S` is `cut_F(S)`, "the number of edges of
  `F` with exactly one endpoint in `S`" (Section 2, "Graphs, degrees, and cuts").
* `weightSum`: `w(S) = ∑_{v ∈ S} w(v)` (Definition 5.1, Section 5.1).
* `IsSpanningTree`: an edge set `F ⊆ {0, …, G.m - 1}` that forms a connected forest on
  `V = {0, …, G.n - 1}` (Section 2, "Walks, forests, colorings, and arboricity").
* `ChooseInput`: the input of Theorem 6 (Section 5.2) and Algorithm 2 — a valid
  multigraph `G`, `k` color classes each a spanning tree `F i` on `V`, a root `r ∈ V`, and
  nonnegative rational weights `w : ℕ → ℚ`.
* `dfsOrder` and `dfsWalk`: the preorder DFS list of vertices of a tree `F` from `r` ("When we
  first visit a vertex, we add it to the end of the list", Section 5.2), visiting
  children in input order of the edges (Section 2, "We break ties by input order for vertices and
  edges"), and the corresponding Euler-tour DFS walk that traverses each edge once in each
  direction (the proof of Lemma 5.3).
* `formGroups`, `colorGroups`, `allGroups`: the groups of weight at least `1/3` formed in one
  color and collected across all `k` colors (Algorithm 2, lines 4–15, Section 5.2).
* `IsGreedyRun` and `IsChooseOutput`: the greedy choice of Algorithm 2 (lines 16–19,
  Section 5.2), stated for every run that picks a vertex in the most remaining
  groups so that any tie-breaking is allowed.
-/

@[expose] public section

namespace Arboricity.Choose

/-- Edge `j` of `G` has exactly one endpoint in `S`. -/
def IsCutEdge (G : Multigraph) (S : Finset ℕ) (j : ℕ) : Prop :=
  (G.edges[j]?.any fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))) = true

instance (G : Multigraph) (S : Finset ℕ) : DecidablePred (IsCutEdge G S) := fun _ => by
  unfold IsCutEdge; infer_instance

/-- `cut_F(S)` (Section 2, "Graphs, degrees, and cuts"): the number of edges in `F` with
exactly one endpoint in `S`. -/
def cut (G : Multigraph) (F : Finset ℕ) (S : Finset ℕ) : ℕ :=
  (F.filter (IsCutEdge G S)).card

/-- `w(S) = ∑_{v ∈ S} w(v)` (Definition 5.1, Section 5.1). -/
def weightSum (w : ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  ∑ v ∈ S, w v

/-- `F` is a spanning tree of `G` on `V = {0, …, G.n - 1}` (Section 2): `F` is a set of edges
of `G` that forms a forest and connects every pair of vertices of `G`.
For a valid multigraph with `0 < G.n`, this coincides with
`F ⊆ Finset.range G.m ∧ G.IsSpanningTree (F : Set ℕ) (Finset.range G.n)`
(`Arboricity.Choose.isSpanningTree_iff_multigraph`). -/
def IsSpanningTree (G : Multigraph) (F : Finset ℕ) : Prop :=
  F ⊆ Finset.range G.m ∧
  G.IsForest (F : Set ℕ) ∧
  ∀ u < G.n, ∀ v < G.n, ∃ steps, G.IsWalk (F : Set ℕ) u steps v

/-- The input of algorithm `Choose` (Theorem 6, Section 5.2; Algorithm 2):
a valid multigraph `G`, `k` color classes `F 1, …, F k` each a spanning tree of `G` on `V`,
a root vertex `r ∈ V`, and nonnegative vertex weights `w : ℕ → ℚ`. -/
structure ChooseInput where
  /-- The multigraph `G = (V, E)`. -/
  G : Multigraph
  /-- The number of colors `k`. -/
  k : ℕ
  /-- The edge set `F i` of color `i` (for `1 ≤ i ≤ k`). -/
  F : ℕ → Finset ℕ
  /-- The starting vertex (root) `r ∈ V` for DFS in all colors. -/
  r : ℕ
  /-- The vertex weight function `w : ℕ → ℚ`. -/
  w : ℕ → ℚ
  /-- `G` is a valid loopless multigraph. -/
  valid : G.IsValid
  /-- The root `r` is a vertex of `G`. -/
  root_lt : r < G.n
  /-- Each color `i ∈ {1, …, k}` forms a spanning tree `F i` on `V`. -/
  is_tree : ∀ i, 1 ≤ i → i ≤ k → IsSpanningTree G (F i)
  /-- Every vertex weight is nonnegative. -/
  weight_nonneg : ∀ v < G.n, 0 ≤ w v

/-- Total weight `W = ∑_{v ∈ V} w(v)` of the vertices of `G`. -/
def ChooseInput.totalWeight (I : ChooseInput) : ℚ :=
  weightSum I.w (Finset.range I.G.n)

/-- The edges of `F` incident to `u`, in input order of edge indices, paired with the other
endpoint. -/
def incidentEdges (G : Multigraph) (F : Finset ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  (List.range G.m).filterMap fun j =>
    if j ∈ F then
      match G.edges[j]? with
      | some (a, b) =>
          if a = u then some (j, b)
          else if b = u then some (j, a)
          else none
      | none => none
    else none

/-- Recursive preorder DFS traversal of a tree `F` from `u`, avoiding the edge `parentEdge?`
used to enter `u`, visiting children in input order of edges. -/
def dfsOrderAux (G : Multigraph) (F : Finset ℕ) : ℕ → ℕ → Option ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, u, parentEdge? =>
      u :: ((incidentEdges G F u).filter fun p => some p.1 ≠ parentEdge?).flatMap fun p =>
        dfsOrderAux G F fuel p.2 (some p.1)

/-- The DFS order of the tree `F` starting from `r`: "When we first visit a vertex, we add it
to the end of the list" (Section 5.2), with children visited in input order of
the edges (Section 2). -/
def dfsOrder (G : Multigraph) (F : Finset ℕ) (r : ℕ) : List ℕ :=
  dfsOrderAux G F G.n r none

/-- Recursive Euler-tour DFS walk of a tree `F` starting and ending at `u`, avoiding
`parentEdge?`, visiting children in input order of edges. Each step `(j, v)` crosses edge `j`
to vertex `v`. -/
def dfsWalkAux (G : Multigraph) (F : Finset ℕ) : ℕ → ℕ → Option ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, u, parentEdge? =>
      ((incidentEdges G F u).filter fun p => some p.1 ≠ parentEdge?).flatMap fun p =>
        (p.1, p.2) :: dfsWalkAux G F fuel p.2 (some p.1) ++ [(p.1, u)]

/-- The DFS walk of the tree `F` starting and ending at `r`. It traverses each edge of `F`
once in each direction (the proof of Lemma 5.3). -/
def dfsWalk (G : Multigraph) (F : Finset ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  dfsWalkAux G F G.n r none

/-- Auxiliary loop for forming groups from a vertex list `vs` with weights `w`
(Algorithm 2, lines 6–15, Section 5.2). `cur` is the list of vertices currently
being collected and `s` is their total weight. -/
def formGroupsAux (w : ℕ → ℚ) : List ℕ → List ℕ → ℚ → List (List ℕ)
  | [], _, _ => []
  | v :: vs, cur, s =>
      let cur₁ := if w v ≥ 1 / 3 then [] else cur
      let s₁ := if w v ≥ 1 / 3 then 0 else s
      let cur₂ := cur₁ ++ [v]
      let s₂ := s₁ + w v
      if s₂ ≥ 1 / 3 then
        cur₂ :: formGroupsAux w vs [] 0
      else
        formGroupsAux w vs cur₂ s₂

/-- The groups formed from a vertex list `vs` with weights `w` (Algorithm 2, lines 6–15). -/
def formGroups (w : ℕ → ℚ) (vs : List ℕ) : List (List ℕ) :=
  formGroupsAux w vs [] 0

/-- The groups of color `i` formed from the DFS order of `F i` excluding `r`
(Algorithm 2, lines 6–15). -/
def colorGroups (I : ChooseInput) (i : ℕ) : List (List ℕ) :=
  formGroups I.w (dfsOrder I.G (I.F i) I.r).tail

/-- The list `𝒞` of all groups across colors `1, …, k` (Algorithm 2, lines 4–15). -/
def allGroups (I : ChooseInput) : List (List ℕ) :=
  ((List.range I.k).map (· + 1)).flatMap (colorGroups I)

/-- The number of groups in `rem` that contain vertex `v`. -/
def groupCount (rem : List (List ℕ)) (v : ℕ) : ℕ :=
  rem.countP fun C => decide (v ∈ C)

/-- `IsGreedyRun rem chosen` says that `chosen` is the sequence of vertices picked by the
greedy loop of Algorithm 2 (lines 16–19, Section 5.2) starting from the list of
groups `rem`: while `rem` is nonempty, pick a vertex `v` belonging to the most groups in `rem`
(at least one), remove every group containing `v`, and repeat. Any tie-breaking is allowed. -/
inductive IsGreedyRun : List (List ℕ) → List ℕ → Prop
  | nil : IsGreedyRun [] []
  | cons {rem : List (List ℕ)} {v : ℕ} {vs : List ℕ} :
      rem ≠ [] →
      0 < groupCount rem v →
      (∀ u, groupCount rem u ≤ groupCount rem v) →
      IsGreedyRun (rem.filter fun C => decide (v ∉ C)) vs →
      IsGreedyRun rem (v :: vs)

/-- `IsChooseOutput I A` says that `A` is a valid output of Algorithm 2 (`Choose`) on input `I`:
`A = {r} ∪ chosen` for some greedy run `chosen` on `allGroups I`. -/
def IsChooseOutput (I : ChooseInput) (A : Finset ℕ) : Prop :=
  ∃ chosen : List ℕ, IsGreedyRun (allGroups I) chosen ∧ A = insert I.r chosen.toFinset

end Arboricity.Choose
