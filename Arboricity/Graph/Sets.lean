module

public import Arboricity.Statement.Multigraph
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Edges inside a vertex set, tight sets and dense sets

These are the notions of Section 2 that several sections use. For a vertex set `S`:

* edge `j` lies *inside* `S` when both its endpoints are in `S`, and *meets* `S` when at least
  one is ("An edge lies inside a set of blocks if both endpoints lie in blocks of that set. It
  meets the set if at least one endpoint does", Section 4.1);
* `G.degree v` counts the edges at `v`, including parallel copies ("The degree `deg_G(v)` counts
  all edges at `v`, including parallel copies", Section 2);
* for a partial coloring `c` (color `0` meaning uncolored, as in `IsPartialColoring`),
  `G.coloredInside c S` counts the colored edges inside `S`, and `G.uncolored c` counts the
  uncolored edges;
* "A nonempty set `S ⊆ V` is *tight* if `k(|S|-1)` colored edges have both endpoints in `S`"
  (Section 2, "Contractions, blocks, and tight sets");
* "For positive integers `k` and `t`, a set `S ⊆ V` is *dense* in `G` if
  `e_G(S) > k(1 - 1/t)|S|`" (Section 2, "Density and dense sets");
* "the edges of `G - D` are colored with `k` colors" (Theorem 4): a partial coloring whose
  colored edges are exactly the edges that do not meet `D` (`IsColoringOff`).

Sets of vertices are `Finset ℕ`. The paper's sets are subsets of `V`; `IsTight` and `IsDense`
are defined for every finite set of numbers, and a statement about a set of vertices says
`S ⊆ Finset.range G.n` where it needs it (as `IsStarAnswer` and `IsAddAnswer` do). A tight set of
the paper is a set `S ⊆ Finset.range G.n` with `G.IsTight k c S`, and likewise for dense sets. The
edges of a subgraph such as `G - D` keep their numbers in `G`: a coloring of `G - D` is a coloring
of the edges of `G` that do not meet `D`.
-/

@[expose] public section

namespace Arboricity

namespace Multigraph

variable (G : Multigraph)

/-- Edge `j` is an edge of `G` with both endpoints in `S`. -/
def IsInside (S : Finset ℕ) (j : ℕ) : Prop :=
  (G.edges[j]?.any fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) = true

/-- Edge `j` is an edge of `G` with at least one endpoint in `S`. -/
def IsMeeting (S : Finset ℕ) (j : ℕ) : Prop :=
  (G.edges[j]?.any fun e => decide (e.1 ∈ S ∨ e.2 ∈ S)) = true

instance (S : Finset ℕ) : DecidablePred (G.IsInside S) := fun _ => by
  unfold IsInside; infer_instance

instance (S : Finset ℕ) : DecidablePred (G.IsMeeting S) := fun _ => by
  unfold IsMeeting; infer_instance

/-- The degree of `v`: the number of edges at `v`, counting parallel copies. -/
def degree (v : ℕ) : ℕ :=
  G.edges.countP fun e => e.1 = v ∨ e.2 = v

/-- The number of edges colored by `c` (that is, `c j ≠ 0`) with both endpoints in `S`. -/
def coloredInside (c : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.range G.m).filter fun j => c j ≠ 0 ∧ G.IsInside S j).card

/-- The number of edges left uncolored by `c`. -/
def uncolored (c : ℕ → ℕ) : ℕ :=
  ((Finset.range G.m).filter fun j => c j = 0).card

/-- A *tight* set for the partial coloring `c` with `k` colors: a nonempty set `S` with exactly
`k(|S| - 1)` colored edges inside it (Section 2). -/
def IsTight (k : ℕ) (c : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ G.coloredInside c S = k * (S.card - 1)

/-- A *dense* set for `k` and `t`: `e_G(S) > k(1 - 1/t)|S|` (Section 2). -/
def IsDense (k t : ℕ) (S : Finset ℕ) : Prop :=
  (k : ℚ) * (1 - 1 / (t : ℚ)) * S.card < G.inducedEdges S

/-- The edges of `G - D` are colored with `k` colors: `c` is a partial coloring of `G` that
colors exactly the edges that do not meet `D`. -/
def IsColoringOff (k : ℕ) (c : ℕ → ℕ) (D : Finset ℕ) : Prop :=
  G.IsPartialColoring k c ∧ ∀ j < G.m, (c j ≠ 0 ↔ ¬ G.IsMeeting D j)

end Multigraph

end Arboricity
