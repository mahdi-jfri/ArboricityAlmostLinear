module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

/-!
# Constructive arboricity in almost-linear time: the statements to be proved

This file states Theorems 1 and 2 of I. Gholami, M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani,
S. Mohammadkhani and A. Shahrezaei, *Constructive Arboricity in Almost-Linear Time*, with every
definition they use. The definitions are those of `WordRAM/Model.lean` of the WordRAM package,
then `Arboricity/Statement/{Multigraph,Flow,Main}.lean`. Each part below is one of these files
without its imports, its module comments (which explain the definitions and how they read the
paper) and the definition that the statements do not use (`coins`).
`Arboricity/Comparator/Solution.lean` proves the theorems about the library's definitions, and
comparator checks that they are the ones here.
-/

-- The body of `WordRAM/Model.lean`.
@[expose] public section

namespace WordRAM

/-- Binary operations on words. Comparisons give 1 for true and 0 for false. Subtraction stops at
0, division by 0 gives 0, and the remainder of `a` by 0 is `a`, as for `ℕ` in Lean. The bitwise
operations and shifts are those of the standard word RAM. -/
inductive BinOp
  | add | sub | mul | div | mod | lt | eq | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- The value of a binary operation, before the check that it fits in a word. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b

/-- Expressions. `reg r` reads register `r` of the running procedure, and `load a` reads the
memory cell whose address is the value of `a`. -/
inductive Expr
  | const (k : ℕ)
  | reg (r : ℕ)
  | load (addr : Expr)
  | bin (op : BinOp) (a b : Expr)
  deriving Repr

/-- The number of operations in an expression. Evaluating it costs this much. -/
def Expr.size : Expr → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load a => a.size + 1
  | .bin _ a b => a.size + b.size + 1

/-- The memory and the registers of the running procedure, and the position of the next random
bit to be read. -/
structure State where
  mem : ℕ → ℕ
  regs : ℕ → ℕ
  pos : ℕ

/-- The value of an expression at word size `w`, or `none` if a constant or the result of an
operation is not less than `2 ^ w`. Registers and memory hold only words, since everything stored
there passed this check or came from the input. -/
def Expr.eval (w : ℕ) (st : State) : Expr → Option ℕ
  | .const k => if k < 2 ^ w then some k else none
  | .reg r => some (st.regs r)
  | .load a => (a.eval w st).map st.mem
  | .bin op a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none

/-- The values of a list of expressions, or `none` if one of them has no value. -/
def evalArgs (w : ℕ) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match e.eval w st, evalArgs w st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The total size of a list of expressions. -/
def argsSize : List Expr → ℕ
  | [] => 0
  | e :: es => e.size + argsSize es

/-- Statements.
* `assign r e` puts the value of `e` in register `r`.
* `store a e` puts the value of `e` in the memory cell at the value of `a`.
* `rand r` puts the next random word in register `r` (see `readWord`).
* `cond e s t` runs `s` if `e` is nonzero and `t` otherwise.
* `loop e s` runs `s` while `e` is nonzero.
* `call r f args` runs procedure `f`. Its registers start with the values of `args` in
  registers `0, 1, …` and 0 everywhere else. Its return value goes to register `r`.
* `ret e` ends the running procedure with the value of `e`. A procedure that ends without
  `ret` returns 0. -/
inductive Stmt
  | nop
  | assign (r : ℕ) (e : Expr)
  | store (addr val : Expr)
  | rand (r : ℕ)
  | seq (s t : Stmt)
  | cond (e : Expr) (s t : Stmt)
  | loop (e : Expr) (body : Stmt)
  | call (r : ℕ) (f : ℕ) (args : List Expr)
  | ret (e : Expr)
  deriving Repr

/-- A program: the bodies of its procedures. Procedure 0 is the entry point. -/
structure Program where
  procs : List Stmt
  deriving Repr

/-- `s` contains no `rand` statement. -/
def Stmt.NoRand : Stmt → Prop
  | .rand _ => False
  | .seq s t => s.NoRand ∧ t.NoRand
  | .cond _ s t => s.NoRand ∧ t.NoRand
  | .loop _ body => body.NoRand
  | _ => True

/-- `p` is deterministic: none of its procedures contains a `rand` statement, so it never reads
the random bits. `Checks/StatementExamples.lean` proves that its runs are then the same for every
sequence of random bits (`runsTo_iff_of_isDeterministic`). -/
def Program.IsDeterministic (p : Program) : Prop :=
  ∀ s ∈ p.procs, s.NoRand

/-- The word whose binary digits are the `w` bits `ω pos, …, ω (pos + w - 1)`, lowest digit
first. It is less than `2 ^ w`. -/
def readWord (ω : ℕ → Bool) (pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => (if ω pos then 1 else 0) + 2 * readWord ω (pos + 1) w

/-- How a statement ended: normally, or by `ret` with a value. -/
inductive Outcome
  | normal
  | returned (v : ℕ)
  deriving DecidableEq, Repr

/-- Run statement `s` of program `p` from state `st`, at word size `w`, with random bits `ω`. The
result is how the statement ended, the new state, and the cost. Every statement costs one plus
the sizes of the expressions it evaluates, plus the costs of the statements it runs.

The result is `none` when a value does not fit in a word, when a call names a procedure that
does not exist, or when the run needs more than `fuel` levels of evaluation. Fuel bounds only the
depth of the evaluation, so that this function terminates: more fuel never changes a result
that is not `none`. -/
def exec (w : ℕ) (p : Program) (ω : ℕ → Bool) : ℕ → Stmt → State → Option (Outcome × State × ℕ)
  | 0, _, _ => none
  | fuel + 1, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1)
    | .seq s t =>
      match exec w p ω fuel s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec w p ω fuel t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st with
      | none => none
      | some v =>
        match exec w p ω fuel (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec w p ω fuel body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec w p ω fuel (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w st args, p.procs[f]? with
      | some vs, some body =>
        match exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, { st' with regs := Function.update st.regs r u }, argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w st with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- The memory at the start of a run: the input at addresses `0, …, len - 1`, and zero
elsewhere. -/
def initMem (input : List ℕ) (a : ℕ) : ℕ :=
  input.getD a 0

/-- Run program `p` at word size `w` with random bits `ω` on `input`, by calling procedure 0 with
the length of the input as its argument. If procedure 0 returns `ℓ`, the output is the contents
of memory cells `0, …, ℓ - 1`. The result is the output and the total cost, or `none` as for
`exec`. -/
def run (w : ℕ) (p : Program) (ω : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    Option (List ℕ × ℕ) :=
  match exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

/-- `RunsTo w p input ω out cost`: at word size `w` and with random bits `ω`, program `p` halts
on `input` with output `out` after `cost` steps. -/
def RunsTo (w : ℕ) (p : Program) (input : List ℕ) (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ) :
    Prop :=
  ∃ fuel, run w p ω input fuel = some (out, cost)

/-- The word size for `input` with constant `c`: `c` times the number of bits of
`len + max + 2`, where `len` is the length of the input and `max` is its largest number. Every
number of the input, and every address of the input, is less than `2 ^ wordSize c input` when
`c ≥ 1`. -/
def wordSize (c : ℕ) (input : List ℕ) : ℕ :=
  c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1)

end WordRAM
end

-- The body of `Arboricity/Statement/Multigraph.lean`.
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
end

-- The body of `Arboricity/Statement/Flow.lean`.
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
end

-- The body of `Arboricity/Statement/Main.lean`.
@[expose] public section

namespace Arboricity

open WordRAM Filter Topology

/-- `lg x = max 1 ⌊log₂ x⌋`, the logarithm of the paper's bounds: base `2`, and at least `1`
(Section 2, "Running times and flow networks"). -/
def lg (x : ℕ) : ℕ :=
  max 1 (Nat.log 2 x)

/-- **Theorem 1** (Exact arboricity, Section 1.1). There are a deterministic program `P`, a word
size constant `c`, a constant `K` and a function `ε` tending to `0` such that on every
multigraph `G` with `n` vertices and `m` edges, `P` halts with the arboricity of `G` and a
partition of its edges into that many forests, within `K·n + (m+2)^{1+ε(m)}` steps. -/
def ArboricityStatement : Prop :=
  ∃ (P : Program) (c : ℕ) (K : ℝ) (ε : ℕ → ℝ),
    P.IsDeterministic ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ G : Multigraph, G.IsValid → ∀ ω, ∃ out cost,
      RunsTo (wordSize c G.encode) P G.encode ω out cost ∧ G.IsArboricityAnswer out ∧
      (cost : ℝ) ≤ K * G.n + ((G.m : ℝ) + 2) ^ (1 + ε G.m)

/-- **Theorem 2** (Partition into `k` forests, Section 1.1). There are a map `P` from programs
and word size constants to programs, a map `c` of word size constants and a constant `C` with the
following property. Let `Q` be a deterministic program. Then `P Q c'` is deterministic, and there is
a constant `D` such that whenever `Q` solves minimum-cost flow on words of `wordSize c'` bits within
`T N` steps on each network `N` of Lemma 2.5, the following holds. On every multigraph `G` with `n`
vertices and `m` edges and every `k ≥ 1`, `P Q c'` halts with a partition of the edges into `k`
forests or a violating set for `k`. There is a list `L` of networks of Lemma 2.5 with at most
`C·m·lg k·(lg m)²` arcs in total such that the run takes at most `C·(n + m·lg k·(lg m)² + 1)` steps
plus `D·(T N + a)` steps for each network `N` of `L` with `a` arcs. The statement does not say that
`L` is the list of networks that the run gives to `Q`. -/
def PartitionStatement : Prop :=
  ∃ (P : Program → ℕ → Program) (c : ℕ → ℕ) (C : ℕ),
    ∀ (Q : Program) (c' : ℕ), Q.IsDeterministic →
      (P Q c').IsDeterministic ∧ ∃ D : ℕ, ∀ T : Network → ℕ, SolvesMinCostFlow Q c' T →
      ∀ G : Multigraph, G.IsValid → ∀ k, 1 ≤ k → ∀ ω,
        ∃ (out : List ℕ) (cost : ℕ) (L : List Network),
        RunsTo (wordSize (c c') (k :: G.encode)) (P Q c') (k :: G.encode) ω out cost ∧
        G.IsPartitionAnswer k out ∧ (∀ N ∈ L, N.IsAdmissible) ∧
        (L.map fun N => N.arcs.length).sum ≤ C * (G.m * lg k * lg G.m ^ 2) ∧
        cost ≤ C * (G.n + G.m * lg k * lg G.m ^ 2 + 1) +
          D * (L.map fun N => T N + N.arcs.length).sum

end Arboricity
end

public section

namespace Arboricity

/-- **Theorem 1** (Exact arboricity). -/
theorem theorem_1 : ArboricityStatement := sorry

/-- **Theorem 2** (Partition into `k` forests). -/
theorem theorem_2 : PartitionStatement := sorry

end Arboricity
