module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Multigraphs, forests, colorings and arboricity

This file gives the definitions of Section 2 of *Constructive Arboricity in Almost-Linear Time*
(I. Gholami, M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani and
A. Shahrezaei) that the main theorems use, and how their inputs and outputs are written as
words.

**Graphs** (Section 2, "Graphs, degrees, and cuts"):

> Throughout the paper, `G=(V,E)` is an undirected multigraph with `n=|V|` vertices and `m=|E|`
> edges. Every edge joins two distinct vertices, so `G` has no loops. Several parallel edges may
> join the same pair of vertices. We count each copy separately.
>
> For `S ⊆ V`, the induced subgraph `G[S]` has vertex set `S` and every edge of `G` with both
> endpoints in `S`. We write `e_G(S)`, or `e(S)`, for the number of these edges.

A multigraph here has the vertices `0, …, n - 1` and a list of edges. Edge number `j` is
`edges[j] = (u, v)`: it joins `u` and `v`, and the order of the pair carries no meaning. The edge
numbers are the identities of the edges, so two edges may join the same two vertices.
`IsValid` says that every edge joins two distinct vertices of the graph.

**Walks, cycles and forests** (Section 2, "Walks, forests, colorings, and arboricity"):

> A walk is an alternating sequence of vertices and edges. Each edge joins the vertex before it
> to the vertex after it. A walk is closed if it starts and ends at the same vertex. […] A cycle
> is a closed walk of at least two distinct edges that repeats no vertex except its start and
> end. Two parallel edges between the same two vertices form a cycle of length `2`. […]
> A forest is a graph with no cycle.

A walk from `v₀` is written as its start `v₀` and its steps `(e₁, v₁), …, (e_ℓ, v_ℓ)`: edge
`eᵢ` joins `vᵢ₋₁` and `vᵢ`. A walk "in" a set `F` of edge numbers uses only edges of `F`. The
graph `(V, F)` is a forest when no cycle uses only edges of `F`. The vertices of a closed walk
are `v₀, v₁, …, v_ℓ` with `v_ℓ = v₀`, so it repeats no vertex except its start and end exactly
when `v₁, …, v_ℓ` are distinct.

**Colorings and arboricity** (same paragraph):

> The arboricity of `G` is the minimum number of forests that partition `E`, or `0` when
> `E = ∅`. Fix a positive integer `k` and call `1, …, k` colors. A partial coloring of `G` with
> `k` colors assigns a color in `{1, …, k}` to some edges. The edges of each color `i` must form
> a forest `F_i` on `V`. […] Remaining edges are uncolored. A complete coloring, or simply a
> coloring, colors every edge and partitions `E` into `k` forests.

A partial coloring is a function `c` from edge numbers to `{0, 1, …, k}`, where `c j = 0` means
that edge `j` is uncolored. The introduction says "We view a partition into `k` forests as an
edge coloring with colors `1, …, k` where each color forms a forest", so the arboricity is the
least `k` for which a complete coloring with `k` colors exists. When `E = ∅` the empty coloring
with `0` colors is complete, so this least `k` is `0`, as the paper says.

**Violating sets** (same section):

> A violating set for `k` is a set `S ⊆ V` with `|S| ≥ 2` and `e_G(S) > k(|S|-1)`.
-/

@[expose] public section

namespace Arboricity

/-- A multigraph with the vertices `0, …, n - 1`. Edge number `j` is `edges[j] = (u, v)`; it
joins `u` and `v`. Several edges may join the same two vertices. -/
structure Multigraph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges, numbered by their place in the list. -/
  edges : List (ℕ × ℕ)

namespace Multigraph

/-- The number of edges, counting each parallel copy. -/
def m (G : Multigraph) : ℕ :=
  G.edges.length

/-- Every edge joins two distinct vertices of `G`: `G` is a loopless multigraph on the vertices
`0, …, n - 1`. -/
def IsValid (G : Multigraph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2

/-- Edge number `j` joins `u` and `v` (in either order). -/
def Joins (G : Multigraph) (j u v : ℕ) : Prop :=
  G.edges[j]? = some (u, v) ∨ G.edges[j]? = some (v, u)

/-- `IsWalk G F u steps v`: a walk in `G` from `u` to `v` that uses only edges of `F`. The walk
`u, e₁, v₁, …, e_ℓ, v_ℓ` has `steps = [(e₁, v₁), …, (e_ℓ, v_ℓ)]` and `v = v_ℓ` (or `v = u` when
`ℓ = 0`); each edge `eᵢ` joins the vertex before it to the vertex after it. -/
inductive IsWalk (G : Multigraph) (F : Set ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Prop
  /-- The walk with no edge. -/
  | nil (u : ℕ) : IsWalk G F u [] u
  /-- An edge `e` of `F` joining `u` and `v`, then a walk from `v`. -/
  | cons {u v w e : ℕ} {steps : List (ℕ × ℕ)} :
      e ∈ F → G.Joins e u v → IsWalk G F v steps w → IsWalk G F u ((e, v) :: steps) w

/-- A cycle that uses only edges of `F`: a closed walk from `u` back to `u` with at least two
distinct edges that repeats no vertex except its start and end. The vertices after each step are
distinct, so the walk repeats no edge: a walk of two steps has two distinct edges, and in a longer
one the pairs of ends of the steps are distinct. -/
def IsCycle (G : Multigraph) (F : Set ℕ) (u : ℕ) (steps : List (ℕ × ℕ)) : Prop :=
  G.IsWalk F u steps u ∧ 2 ≤ (steps.map Prod.fst).toFinset.card ∧ (steps.map Prod.snd).Nodup

/-- The edges of `F` form a forest: no cycle uses only edges of `F`. -/
def IsForest (G : Multigraph) (F : Set ℕ) : Prop :=
  ∀ u steps, ¬ G.IsCycle F u steps

/-- `c` is a partial coloring of `G` with `k` colors. Edge `j` has color `c j` when
`1 ≤ c j ≤ k`, and is uncolored when `c j = 0`. The edges of each color form a forest. -/
def IsPartialColoring (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ j < G.m, c j ≤ k) ∧ ∀ i, 1 ≤ i → i ≤ k → G.IsForest {j | c j = i}

/-- `c` is a complete coloring of `G` with `k` colors: a partial coloring that colors every
edge. Its color classes partition the edges into `k` forests. -/
def IsColoring (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) : Prop :=
  G.IsPartialColoring k c ∧ ∀ j < G.m, c j ≠ 0

/-- The arboricity of `G`: the least number of forests that partition the edges, that is, the
least `k` with a complete coloring with `k` colors. It is `0` when `G` has no edge. -/
noncomputable def arboricity (G : Multigraph) : ℕ :=
  sInf {k | ∃ c, G.IsColoring k c}

/-- `e_G(S)`: the number of edges with both endpoints in `S`, counting each parallel copy. -/
def inducedEdges (G : Multigraph) (S : Finset ℕ) : ℕ :=
  G.edges.countP fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- `S` is a violating set for `k`: a set of vertices of `G` with `|S| ≥ 2` and
`e_G(S) > k(|S| - 1)`. -/
def IsViolatingSet (G : Multigraph) (k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range G.n ∧ 2 ≤ S.card ∧ k * (S.card - 1) < G.inducedEdges S

/-- `G` written as a list of words: `n`, `m`, then the two endpoints of each edge in order. -/
def encode (G : Multigraph) : List ℕ :=
  G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2]

/-- `out` is a correct answer of Theorem 1 for `G`: the arboricity `a` of `G`, followed by the
colors `c 0, …, c (m - 1)` of a complete coloring `c` of `G` with `a` colors. -/
def IsArboricityAnswer (G : Multigraph) (out : List ℕ) : Prop :=
  ∃ c, G.IsColoring G.arboricity c ∧ out = G.arboricity :: (List.range G.m).map c

/-- `out` is a correct answer of Theorem 2 for `G` and `k`. Either `out` is `1` followed by the
colors `c 0, …, c (m - 1)` of a complete coloring `c` of `G` with `k` colors, or `out` is `0`
followed by the vertices of a violating set for `k`, each listed once. -/
def IsPartitionAnswer (G : Multigraph) (k : ℕ) (out : List ℕ) : Prop :=
  (∃ c, G.IsColoring k c ∧ out = 1 :: (List.range G.m).map c) ∨
    ∃ S : List ℕ, S.Nodup ∧ G.IsViolatingSet k S.toFinset ∧ out = 0 :: S

end Multigraph

end Arboricity
