module

public import WordRAM.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Flow networks and minimum-cost flow solvers

This file gives the flow networks of Section 2 ("Running times and flow networks") of
*Constructive Arboricity in Almost-Linear Time*, and what it means for a program of the machine
of `WordRAM/Model.lean` to solve them as Lemma 2.5 says. Theorem 2 (`Arboricity/Statement/Main.lean`)
holds for every such program.

> A flow network is a directed graph of nodes and arcs with no isolated nodes. Each arc has a
> nonnegative capacity and a per-unit cost. Each node has a net supply, which is negative for
> demand. A flow assigns each arc a nonnegative amount up to its capacity. At every node, the
> outgoing flow minus the incoming flow must equal the node's supply. A network is feasible if a
> flow exists. The cost of a flow is the sum over all arcs of flow times per-unit cost. An
> integral flow sends an integer on every arc.

> **Lemma 2.5** (Minimum-cost flow [vdBCK+23, Theorem 1.1 and Lemma 4.1]). Consider a feasible
> flow network with `m ≥ 1` arcs. Suppose its integer costs, capacities, and supplies are bounded
> in magnitude by a polynomial in `m`. Then a deterministic algorithm finds an integral
> minimum-cost flow in `m^{1+o(1)}` time.

How this file reads these words:

* A network has the nodes `0, …, s - 1`, where `s` is the length of its list of supplies, and a
  list of arcs, numbered by their place in the list. An arc has a tail, a head, a capacity in
  `ℕ` and a cost in `ℤ`. `IsFlowNetwork` says that the ends of every arc are nodes and that every
  node meets an arc (no isolated nodes).
* A flow gives each arc a real amount, so "feasible" and "minimum-cost" are over real flows. An
  integral minimum-cost flow is a flow with values in `ℕ` whose cost is at most the cost of every
  flow. The paper's Lemma 2.5 rounds an optimal flow to an integral one of no larger cost, which
  is this.
* `SolvesMinCostFlow Q c T` says that the program `Q`, on words of `wordSize c` bits, solves
  every network that the paper gives to Lemma 2.5, within `T N` steps on the network `N`. These
  networks are those of Lemma 3.1: feasible flow networks with at least one arc whose supplies,
  capacities and costs have absolute value at most `(a + 1)^2`, for `a` arcs. (Lemma 3.1 bounds
  them by `(m + 1)^2` for a network with at least `2m` arcs.)
* Integers are written as two words: `1` if negative and `0` otherwise, then the absolute value.
-/

@[expose] public section

namespace Arboricity

open WordRAM

/-- An arc of a flow network: its tail, its head, its capacity and its cost per unit of flow. -/
structure Arc where
  /-- The node the arc leaves. -/
  tail : ℕ
  /-- The node the arc enters. -/
  head : ℕ
  /-- The capacity, a nonnegative integer. -/
  capacity : ℕ
  /-- The cost per unit of flow. -/
  cost : ℤ

/-- A flow network. Its nodes are `0, …, s - 1` for `s = supply.length`, and node `v` has supply
`supply[v]` (negative for demand). Its arcs are numbered by their place in `arcs`. -/
structure Network where
  /-- The supply of each node. -/
  supply : List ℤ
  /-- The arcs. -/
  arcs : List Arc

namespace Network

/-- The number of nodes. -/
def nodes (N : Network) : ℕ :=
  N.supply.length

/-- `N` is a flow network: the ends of every arc are nodes, and every node meets an arc. -/
def IsFlowNetwork (N : Network) : Prop :=
  (∀ a ∈ N.arcs, a.tail < N.nodes ∧ a.head < N.nodes) ∧
    ∀ v < N.nodes, ∃ a ∈ N.arcs, a.tail = v ∨ a.head = v

/-- The flow that `g` sends out of node `v`, minus the flow that it sends into `v`. -/
noncomputable def netOutflow (N : Network) (g : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N.arcs.length,
    ((if (N.arcs[j]?.map Arc.tail) = some v then g j else 0) -
      (if (N.arcs[j]?.map Arc.head) = some v then g j else 0))

/-- `g` is a flow of `N`: it gives arc number `j` an amount `g j` between `0` and the capacity of
the arc, and at every node the outgoing flow minus the incoming flow is the supply. -/
def IsFlow (N : Network) (g : ℕ → ℝ) : Prop :=
  (∀ j (h : j < N.arcs.length), 0 ≤ g j ∧ g j ≤ (N.arcs[j].capacity : ℝ)) ∧
    ∀ v (h : v < N.nodes), N.netOutflow g v = ((N.supply[v]'h : ℤ) : ℝ)

/-- `N` is feasible: it has a flow. -/
def IsFeasible (N : Network) : Prop :=
  ∃ g, N.IsFlow g

/-- The cost of `g`: the sum over all arcs of the flow times the cost per unit. -/
noncomputable def cost (N : Network) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N.arcs.length, g j * (((N.arcs[j]?.map Arc.cost).getD 0 : ℤ) : ℝ)

/-- `f` is an integral minimum-cost flow of `N`: a flow with values in `ℕ` whose cost is at most
the cost of every flow. -/
def IsMinCostFlow (N : Network) (f : ℕ → ℕ) : Prop :=
  N.IsFlow (fun j => f j) ∧ ∀ g, N.IsFlow g → N.cost (fun j => f j) ≤ N.cost g

/-- The largest absolute value of a supply, a capacity or a cost of `N`. -/
def maxAbs (N : Network) : ℕ :=
  ((N.arcs.map fun a => max a.capacity a.cost.natAbs) ++ N.supply.map Int.natAbs).foldr max 0

/-- An integer written as two words: `1` if it is negative and `0` otherwise, then its absolute
value. -/
def encodeInt (z : ℤ) : List ℕ :=
  [if z < 0 then 1 else 0, z.natAbs]

/-- `N` written as a list of words: the number of nodes, the number of arcs, then the tail, the
head, the capacity and the cost of each arc, then the supply of each node. -/
def encode (N : Network) : List ℕ :=
  N.nodes :: N.arcs.length ::
    (N.arcs.flatMap (fun a => a.tail :: a.head :: a.capacity :: encodeInt a.cost) ++
      N.supply.flatMap encodeInt)

end Network

/-- A network to which the algorithm of the paper applies Lemma 2.5: a feasible flow network with
at least one arc whose supplies, capacities and costs have absolute value at most `(a + 1)^2`, for
`a` arcs. "Every network is feasible with polynomially bounded integer parameters" (Section 1.1);
Lemma 3.1 checks these properties for the networks of Section 3. -/
def Network.IsAdmissible (N : Network) : Prop :=
  N.IsFlowNetwork ∧ 1 ≤ N.arcs.length ∧ N.IsFeasible ∧ N.maxAbs ≤ (N.arcs.length + 1) ^ 2

/-- `Q` solves minimum-cost flow as Lemma 2.5 does, on words of `wordSize c` bits, within `T N`
steps on the network `N`. On every network that the algorithm of the paper gives to Lemma 2.5 (the
hypotheses are those of `Network.IsAdmissible`), and for every sequence of random bits, `Q` halts within
`T N` steps with the values `f 0, …, f (a - 1)` of an integral minimum-cost flow `f`. -/
def SolvesMinCostFlow (Q : Program) (c : ℕ) (T : Network → ℕ) : Prop :=
  ∀ N : Network, N.IsFlowNetwork → 1 ≤ N.arcs.length → N.IsFeasible →
    N.maxAbs ≤ (N.arcs.length + 1) ^ 2 →
    ∀ ω, ∃ out cost, RunsTo (wordSize c N.encode) Q N.encode ω out cost ∧ cost ≤ T N ∧
      ∃ f, N.IsMinCostFlow f ∧ out = (List.range N.arcs.length).map f

end Arboricity
