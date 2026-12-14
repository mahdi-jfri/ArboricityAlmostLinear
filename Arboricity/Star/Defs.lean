module

public import Arboricity.Graph.Answers
public import Arboricity.Graph.Forest
public import Arboricity.Statement.Flow
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions for adding edges at one vertex (Section 3)

This file defines the mathematical objects of Section 3 of
*Constructive Arboricity in Almost-Linear Time*:

1. **Old and new edges, rooted old trees and costs** (Section 3 and Section 3.1):
   edges of `H - r` are *old edges* and edges at `r` are *new edges*. Each nonempty tree of old
   color `j` is rooted at its first vertex in input order (`rootOf`), its edges are directed
   from child to parent (`origTail`), and `colorCost` defines `c_j(v) = m + 1 - depth`.
2. **Choices of tails** (Section 3.1): `IsTailChoice`, the rejected count (`rejectedCount`), the
   repeated-color cost (`repeatedColorCost`) and the total cost (`totalCost`).
3. **The flow network of Table 1** (Section 3.1): abstract nodes (`Node`), abstract Table 1 arcs
   (`TableArc`), and the class `StarNetwork` of concrete `Network`s realizing Table 1 under any
   node numbering and arc ordering, together with reading a choice of tails from an integral flow
   (`tailChoiceOfFlow`, Lemma 3.1(1)) and turning a choice of tails into an integral flow
   (`flowOfTailChoice`, Lemma 3.1(2)).
4. **Color recovery** (Section 3.2): `step1Edge`, `step2Edges`, `unusedColors`, and
   `recoverColor`.
5. **The reachable set `R` and tight set `S = R ∪ {r}`** (Section 3.4): `DirectedOldStep`,
   `IsDirectedOldWalk`, `reachableSet` and `tightSet`.
6. **The case `k ≥ m`** (Section 3 and Section 3.5): `trivialColoring` and `trivialTightSet`.
-/

@[expose] public section

namespace Arboricity

namespace Star

/-! ### Old edges, new edges, endpoints and active nodes -/

/-- The first stored endpoint of edge `e`, or `0` if `e ≥ H.m`. -/
def edgeFst (H : Multigraph) (e : ℕ) : ℕ :=
  (H.edges[e]?.map Prod.fst).getD 0

/-- The second stored endpoint of edge `e`, or `0` if `e ≥ H.m`. -/
def edgeSnd (H : Multigraph) (e : ℕ) : ℕ :=
  (H.edges[e]?.map Prod.snd).getD 0

/-- For a new edge `e` meeting `r`, its endpoint other than `r`. -/
def newEdgeOther (H : Multigraph) (r e : ℕ) : ℕ :=
  if edgeFst H e = r then edgeSnd H e else edgeFst H e

/-- "Call the edges of `H - r` *old edges*" (Section 3): edge `e` of `H` does not meet `r`. -/
def IsOldEdge (H : Multigraph) (r e : ℕ) : Prop :=
  e < H.m ∧ ¬ H.IsMeeting {r} e

/-- "and the edges at `r` *new edges*" (Section 3): edge `e` of `H` meets `r`. -/
def IsNewEdge (H : Multigraph) (r e : ℕ) : Prop :=
  e < H.m ∧ H.IsMeeting {r} e

/-- Vertex `v` meets at least one edge of `H` (Table 1 caption). -/
def HasIncidentEdge (H : Multigraph) (v : ℕ) : Prop :=
  ∃ e < H.m, H.IsMeeting {v} e

/-- Vertex `v` meets at least one old edge of old color `j` (Section 3.1). -/
def HasOldColorAt (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (v j : ℕ) : Prop :=
  ∃ e < H.m, ¬ H.IsMeeting {r} e ∧ c e = j ∧ H.IsMeeting {v} e

instance (H : Multigraph) (r : ℕ) : DecidablePred (IsOldEdge H r) := fun _ => by
  unfold IsOldEdge; infer_instance

instance (H : Multigraph) (r : ℕ) : DecidablePred (IsNewEdge H r) := fun _ => by
  unfold IsNewEdge; infer_instance

instance (H : Multigraph) : DecidablePred (HasIncidentEdge H) := fun _ => by
  unfold HasIncidentEdge; infer_instance

instance (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (v : ℕ) :
    DecidablePred (HasOldColorAt H r c v) := fun _ => by
  unfold HasOldColorAt; infer_instance

/-- The set of old edges of old color `j`. -/
def oldColorEdges (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j : ℕ) : Set ℕ :=
  {e | IsOldEdge H r e ∧ c e = j}

/-! ### Rooted old trees, original directions and depth-based costs -/

/-- `u` and `v` are connected by a walk using only edges of `F`
(abbreviation for `Multigraph.ReachableIn`). -/
abbrev ReachableIn (H : Multigraph) (F : Set ℕ) (u v : ℕ) : Prop :=
  H.ReachableIn F u v

/-- "In each old color `j ∈ {1, …, k}`, root each nonempty tree of old edges at its first vertex
in input order" (Section 3.1): the minimum vertex in the connected component of `v` in `F`. -/
noncomputable def rootOf (H : Multigraph) (F : Set ℕ) (v : ℕ) : ℕ :=
  sInf {u | ReachableIn H F u v}

/-- "The *depth* of a vertex is the number of edges on the path from the root to it" (Section 2):
the minimum length of a walk in `F` from `rootOf H F v` to `v`. -/
noncomputable def depthIn (H : Multigraph) (F : Set ℕ) (v : ℕ) : ℕ :=
  sInf {d | ∃ steps, H.IsWalk F (rootOf H F v) steps v ∧ steps.length = d}

/-- "Direct its edges toward the root, from child to parent. Call these the *original
directions*" (Section 3.1): for an old edge `e`, its deeper endpoint (the child) in its tree of
old color `c e`. -/
noncomputable def origTail (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (e : ℕ) : ℕ :=
  if depthIn H (oldColorEdges H r c (c e)) (edgeFst H e) <
      depthIn H (oldColorEdges H r c (c e)) (edgeSnd H e) then
    edgeSnd H e
  else
    edgeFst H e

/-- "For each vertex `v ≠ r` and each old color `j` with an old edge at `v`, define the cost
`c_j(v) = m + 1 - (depth of v in its tree of old color j)`" (Section 3.1). -/
noncomputable def colorCost (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j v : ℕ) : ℕ :=
  H.m + 1 - depthIn H (oldColorEdges H r c j) v

/-! ### Choice of tails and its costs -/

/-- "A *choice of tails* selects a subset of the new edges to *accept* and leaves the rest
*rejected*. Call every old edge and every accepted new edge an *accepted edge*. The choice picks
one endpoint as the *tail* of each accepted edge. Each old edge picks either endpoint, and each
accepted new edge `rv` picks `v`, so `r` is never a tail. Each vertex `v ≠ r` is the tail of at
most `k` accepted edges" (Section 3.1).

Represented as `t : ℕ → Option ℕ`: `t e = some v` means `e` is accepted with tail `v`, and
`t e = none` means `e` is rejected. -/
def IsTailChoice (H : Multigraph) (k r : ℕ) (t : ℕ → Option ℕ) : Prop :=
  (∀ e < H.m, ¬ H.IsMeeting {r} e → (t e).isSome) ∧
  (∀ e < H.m, ∀ v, t e = some v → H.IsMeeting {v} e ∧ v ≠ r) ∧
  (∀ v, ((Finset.range H.m).filter fun e => t e = some v).card ≤ k)

/-- The set of rejected edges (`t e = none`) in `0, …, H.m - 1`. Under `IsTailChoice`, these are
exactly the rejected new edges. -/
def rejectedEdges (H : Multigraph) (t : ℕ → Option ℕ) : Finset ℕ :=
  (Finset.range H.m).filter fun e => t e = none

/-- The number of rejected new edges of a choice of tails `t`. -/
def rejectedCount (H : Multigraph) (t : ℕ → Option ℕ) : ℕ :=
  (rejectedEdges H t).card

/-- The number of old edges of old color `j` whose chosen tail is `v`. -/
def oldTailCount (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v j : ℕ) : ℕ :=
  ((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v).card

/-- "At each `v ≠ r` and old color `j` with an old edge at `v`, the first old edge of old color
`j` with tail `v` is free. Each extra one pays `c_j(v)`. The sum of these payments over all such
pairs `(v, j)` is the *repeated-color cost*" (Section 3.1). -/
noncomputable def repeatedColorCost
    (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) : ℕ :=
  ∑ v ∈ Finset.range H.n, ∑ j ∈ Finset.Icc 1 k,
    (oldTailCount H r c t v j - 1) * colorCost H r c j v

/-- "The *total cost* of a choice of tails is `(m + 1)^2` times its number of rejected new edges
plus its repeated-color cost" (Section 3.1). -/
noncomputable def totalCost
    (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) : ℕ :=
  (H.m + 1) ^ 2 * rejectedCount H t + repeatedColorCost H k r c t

/-! ### The flow network of Table 1 -/

/-- The four kinds of nodes of the flow network (Section 3.1): edge nodes, one sink, vertex
nodes `v ≠ r` meeting an edge of `H`, and color nodes `(v, j)` where `v` meets an old edge of
old color `j`. -/
inductive Node
  | edge (e : ℕ)
  | sink
  | vertex (v : ℕ)
  | color (v j : ℕ)
  deriving DecidableEq

/-- Whether an abstract node belongs to the Table 1 network for `(H, r, c)`. -/
def Node.Active (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) : Node → Prop
  | .edge e => e < H.m
  | .sink => True
  | .vertex v => v ≠ r ∧ HasIncidentEdge H v
  | .color v j => HasOldColorAt H r c v j

/-- The net supply of an abstract node (Section 3.1): `+1` for each edge node, `-m` for the
sink, and `0` for vertex and color nodes. -/
def Node.supply (H : Multigraph) : Node → ℤ
  | .edge _ => 1
  | .sink => -(H.m : ℤ)
  | .vertex _ => 0
  | .color _ _ => 0

/-- The arcs of Table 1 (Section 3.1): two outgoing arcs per edge node, free and paid arcs from
each color node `(v, j)` to `v`, and one capacity-`k` arc from each vertex node `v` to the
sink. -/
inductive TableArc
  | oldFst (e : ℕ)
  | oldSnd (e : ℕ)
  | newAccept (e : ℕ)
  | newReject (e : ℕ)
  | colorFree (v j : ℕ)
  | colorPaid (v j : ℕ)
  | vertexSink (v : ℕ)
  deriving DecidableEq

/-- Whether an abstract Table 1 arc is present in the network for `(H, r, c)`. -/
def TableArc.Active (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) : TableArc → Prop
  | .oldFst e => IsOldEdge H r e
  | .oldSnd e => IsOldEdge H r e
  | .newAccept e => IsNewEdge H r e
  | .newReject e => IsNewEdge H r e
  | .colorFree v j => HasOldColorAt H r c v j
  | .colorPaid v j => HasOldColorAt H r c v j
  | .vertexSink v => v ≠ r ∧ HasIncidentEdge H v

/-- The abstract tail node of a Table 1 arc. -/
def TableArc.tailNode : TableArc → Node
  | .oldFst e => .edge e
  | .oldSnd e => .edge e
  | .newAccept e => .edge e
  | .newReject e => .edge e
  | .colorFree v j => .color v j
  | .colorPaid v j => .color v j
  | .vertexSink v => .vertex v

/-- The abstract head node of a Table 1 arc. -/
def TableArc.headNode (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) : TableArc → Node
  | .oldFst e => .color (edgeFst H e) (c e)
  | .oldSnd e => .color (edgeSnd H e) (c e)
  | .newAccept e => .vertex (newEdgeOther H r e)
  | .newReject _ => .sink
  | .colorFree v _ => .vertex v
  | .colorPaid v _ => .vertex v
  | .vertexSink _ => .sink

/-- The capacity of a Table 1 arc. -/
def TableArc.capacity (H : Multigraph) (k : ℕ) : TableArc → ℕ
  | .oldFst _ => 1
  | .oldSnd _ => 1
  | .newAccept _ => 1
  | .newReject _ => 1
  | .colorFree _ _ => 1
  | .colorPaid _ _ => H.m
  | .vertexSink _ => k

/-- The per-unit cost of a Table 1 arc. -/
noncomputable def TableArc.cost (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) : TableArc → ℤ
  | .oldFst _ => 0
  | .oldSnd _ => 0
  | .newAccept _ => 0
  | .newReject _ => ((H.m + 1) ^ 2 : ℤ)
  | .colorFree _ _ => 0
  | .colorPaid v j => (colorCost H r c j v : ℤ)
  | .vertexSink _ => 0

/-- The concrete `Arc` of a Table 1 arc under node numbering `nodeId`. -/
noncomputable def TableArc.toArc
    (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (nodeId : Node → ℕ) (a : TableArc) : Arc where
  tail := nodeId a.tailNode
  head := nodeId (a.headNode H r c)
  capacity := a.capacity H k
  cost := a.cost H r c

/-- A concrete `Network` realizing Table 1 (Section 3.1) under an arbitrary bijection `nodeId` /
`nodeOf` of active nodes with `0, …, net.nodes - 1` and an arbitrary bijection `arcId` / `arcOf`
of active Table 1 arcs with `0, …, net.arcs.length - 1`. Lemma 3.1 and Theorem 3 correctness
hold for every `StarNetwork`, so a linear-time program may number vertex/color nodes and order
arcs in whatever order its scans produce. -/
structure StarNetwork (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) where
  /-- The concrete flow network. -/
  net : Network
  /-- Node number of each active abstract node. -/
  nodeId : Node → ℕ
  /-- Abstract node for each node number `0, …, net.nodes - 1`. -/
  nodeOf : ℕ → Node
  nodeId_lt : ∀ x, x.Active H r c → nodeId x < net.nodes
  nodeOf_nodeId : ∀ x, x.Active H r c → nodeOf (nodeId x) = x
  nodeOf_active : ∀ u < net.nodes, (nodeOf u).Active H r c
  nodeId_nodeOf : ∀ u < net.nodes, nodeId (nodeOf u) = u
  supply_eq : ∀ u (h : u < net.nodes), net.supply[u]'h = (nodeOf u).supply H
  /-- Arc index of each active Table 1 arc. -/
  arcId : TableArc → ℕ
  /-- Abstract Table 1 arc for each arc index `0, …, net.arcs.length - 1`. -/
  arcOf : ℕ → TableArc
  arcId_lt : ∀ a, a.Active H r c → arcId a < net.arcs.length
  arcOf_arcId : ∀ a, a.Active H r c → arcOf (arcId a) = a
  arcOf_active : ∀ i < net.arcs.length, (arcOf i).Active H r c
  arcId_arcOf : ∀ i < net.arcs.length, arcId (arcOf i) = i
  arc_eq : ∀ i (h : i < net.arcs.length),
    net.arcs[i]'h = (arcOf i).toArc H k r c nodeId

/-- The choice of tails read off an integral flow `f` (Lemma 3.1(1)): each edge node has supply
`+1` and two outgoing arcs of capacity `1`, so `f` sends `1` unit on one of them, picking a tail
for each old edge and accepting or rejecting each new edge. -/
def tailChoiceOfFlow {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (S : StarNetwork H k r c) (f : ℕ → ℕ) (e : ℕ) : Option ℕ :=
  if e < H.m then
    if ¬ H.IsMeeting {r} e then
      if f (S.arcId (.oldFst e)) = 1 then some (edgeFst H e) else some (edgeSnd H e)
    else
      if f (S.arcId (.newAccept e)) = 1 then some (newEdgeOther H r e) else none
  else none

/-- The integral flow built from a choice of tails `t` (Lemma 3.1(2)): route `1` unit from each
old edge to `(v, j)` at its tail `v`, from each new edge to `v` if accepted or to the sink if
rejected, send `min 1 d` on the free arc and `d - 1` on the paid arc at `(v, j)`, and send all
incoming flow at `v` to the sink. -/
def flowOfTailChoice {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (S : StarNetwork H k r c) (t : ℕ → Option ℕ) (i : ℕ) : ℕ :=
  if i < S.net.arcs.length then
    match S.arcOf i with
    | .oldFst e => if t e = some (edgeFst H e) then 1 else 0
    | .oldSnd e => if t e = some (edgeSnd H e) then 1 else 0
    | .newAccept e => if (t e).isSome then 1 else 0
    | .newReject e => if t e = none then 1 else 0
    | .colorFree v j => min 1 (oldTailCount H r c t v j)
    | .colorPaid v j => oldTailCount H r c t v j - 1
    | .vertexSink v => ((Finset.range H.m).filter fun e => t e = some v).card
  else 0

/-! ### Color recovery rule (Section 3.2) -/

/-- Step 1 of the color recovery rule (Section 3.2): "For each old color `j` of at least one old
edge with tail `v`, give new color `j` to one such edge. Pick the edge that originally had tail
`v` if it still does, and otherwise the first such edge in input order." -/
noncomputable def step1Edge
    (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v j : ℕ) : Option ℕ :=
  let L := (List.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v
  match L.find? fun e => origTail H r c e = v with
  | some e => some e
  | none => L.head?

/-- The old colors in `{1, …, k}` reserved at `v` in Step 1 of color recovery. -/
noncomputable def usedColorsStep1
    (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun j => (step1Edge H r c t v j).isSome

/-- The accepted edges with tail `v` left over for Step 2, in input order: "the accepted new
edges and the extra old edges of repeated old colors" (Section 3.2). -/
noncomputable def step2Edges
    (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v : ℕ) : List ℕ :=
  (List.range H.m).filter fun e =>
    t e = some v ∧ ¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)

/-- The colors in `{1, …, k}` not reserved at `v` in Step 1, in increasing order. -/
noncomputable def unusedColors
    (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v : ℕ) : List ℕ :=
  (List.range' 1 k).filter fun j => j ∉ usedColorsStep1 H k r c t v

/-- The color recovery rule (Section 3.2): leave rejected new edges uncolored (`0`), assign
Step 1 colors to the reserved old edges at each tail `v`, and pair the remaining accepted edges
with tail `v` (in input order) with unused colors from `{1, …, k}` (in increasing order). -/
noncomputable def recoverColor
    (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (e : ℕ) : ℕ :=
  if e < H.m then
    match t e with
    | none => 0
    | some v =>
      if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then
        c e
      else
        (unusedColors H k r c t v).getD ((step2Edges H r c t v).idxOf e) 0
  else 0

/-! ### Reachable set `R` and tight set `S = R ∪ {r}` (Section 3.4) -/

/-- One step along an old edge in its chosen direction `u → v` under `t`. -/
def DirectedOldStep (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (u v : ℕ) : Prop :=
  ∃ e < H.m, ¬ H.IsMeeting {r} e ∧ t e = some u ∧ H.Joins e u v

/-- A directed walk of old edges in their chosen directions under `t`, from `u` to `w` with step
list `steps = [(e₁, v₁), …, (e_ℓ, v_ℓ)]`. -/
inductive IsDirectedOldWalk (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ → Prop
  | nil (u : ℕ) : IsDirectedOldWalk H r t u [] u
  | cons {u v w e : ℕ} {steps : List (ℕ × ℕ)} :
      e < H.m → ¬ H.IsMeeting {r} e → t e = some u → H.Joins e u v →
      IsDirectedOldWalk H r t v steps w →
      IsDirectedOldWalk H r t u ((e, v) :: steps) w

/-- Vertex `w` is reached from the endpoint other than `r` of some rejected new edge along a
directed walk of old edges (including length `0`) (Section 3.4). -/
def IsReachableFromRejected (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (w : ℕ) : Prop :=
  ∃ e < H.m, H.IsMeeting {r} e ∧ t e = none ∧
    ∃ steps, IsDirectedOldWalk H r t (newEdgeOther H r e) steps w

/-- "Start at the endpoints other than `r` of the rejected new edges. Follow directed paths of old
edges in their chosen directions, including paths of length `0`. Let `R` be the set of reachable
vertices" (Section 3.4). -/
noncomputable def reachableSet (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) : Finset ℕ :=
  letI := Classical.decPred (IsReachableFromRejected H r t)
  (Finset.range H.n).filter fun w => IsReachableFromRejected H r t w

/-- "and set `S = R ∪ {r}`" (Section 3.4). -/
noncomputable def tightSet (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) : Finset ℕ :=
  insert r (reachableSet H r t)

/-! ### The case `k ≥ m` (Section 3 and Section 3.5) -/

/-- "If `k ≥ m`, give the `m` edges colors `1, …, m` in input order" (Section 3.5). -/
def trivialColoring (H : Multigraph) (e : ℕ) : ℕ :=
  if e < H.m then e + 1 else 0

/-- "and return `S = {r}`" when `k ≥ m` (Section 3.5). -/
def trivialTightSet (r : ℕ) : Finset ℕ :=
  {r}

end Star

end Arboricity
