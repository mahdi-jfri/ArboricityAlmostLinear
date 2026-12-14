module

public import WordRAM.Model
public import Arboricity.Statement.Multigraph
public import Arboricity.Statement.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The main theorems: statements

This file states Theorems 1 and 2 of I. Gholami, M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani,
S. Mohammadkhani and A. Shahrezaei, *Constructive Arboricity in Almost-Linear Time* (Section 1.1,
"Main results"), over the machine of `WordRAM/Model.lean`, the graphs of
`Arboricity/Statement/Multigraph.lean` and the flow networks of `Arboricity/Statement/Flow.lean`.

> **Theorem 1** (Exact arboricity). Given a multigraph with `n` vertices and `m` edges, a
> deterministic algorithm computes its arboricity and a partition of its edges into that many
> forests in `O(n) + m^{1+o(1)}` time.

> **Theorem 2** (Partition into `k` forests). Given a multigraph `G` with `n` vertices and `m`
> edges and a positive integer `k`, a deterministic algorithm finds either a partition of the
> edges of `G` into `k` forests or a violating set. Its flow networks have
> `O(m log k log² m)` arcs in total, and its other work takes `O(n + m log k log² m)` time.

The paragraph after Theorem 2 explains how flow is counted:

> Theorem 2 counts directed edges, or arcs, across all flow networks. Every network is feasible
> with polynomially bounded integer parameters. By van den Brand et al. (Lemma 2.5), an `a`-arc
> network takes `a^{1+o(1)}` time.

How the statements read the words of the paper:

* "A deterministic algorithm": a program with no `rand` statement (`Program.IsDeterministic`).
  Its run is the same for every sequence `ω` of random bits, and the statements ask for a correct
  answer within the time bound for every `ω`.
* The machine is the word RAM of `WordRAM/Model.lean`, with words of `wordSize c input` bits for
  one fixed constant `c`: `c` times the number of bits of the input length and of its largest
  number. The input is `G.encode` for Theorem 1 and `k :: G.encode` for Theorem 2.
* "A multigraph": a multigraph whose edges join two distinct vertices (`Multigraph.IsValid`);
  the paper forbids loops (Section 2).
* "Computes its arboricity and a partition of its edges into that many forests": the output is
  the arboricity `a`, then the colors of the edges under a complete coloring with `a` colors
  (`Multigraph.IsArboricityAnswer`).
* "`O(n) + m^{1+o(1)}` time": at most `K·n + (m+2)^{1+ε(m)}` steps with `ε(m) → 0`. Writing
  `m + 2` for `m` changes the bound by at most a constant factor when `m ≥ 2`, and makes it at
  least `1` for `m ≤ 1`, since every run takes a step.
* "Finds either a partition of the edges of `G` into `k` forests or a violating set": the output
  is `1` and the colors of a complete coloring with `k` colors, or `0` and the vertices of a
  violating set for `k` (`Multigraph.IsPartitionAnswer`).
* "Its flow networks have `O(m log k log² m)` arcs in total, and its other work takes
  `O(n + m log k log² m)` time": the algorithm of Theorem 2 solves flow networks with a minimum-cost
  flow algorithm, as a subroutine. The statement takes this subroutine as a parameter, and its time
  bound has a separate term for flow. For every deterministic program `Q` that runs on words of
  `wordSize c'` bits and solves minimum-cost flow within `T N` steps on every network `N` that
  Lemma 2.5 is applied to (`SolvesMinCostFlow Q c' T`), the program `P Q c'` solves the problem. The
  program depends on `c'` because it computes the word size of `Q` to run it as a subroutine. For
  each run there is a list `L` of networks, each of the kind that Lemma 2.5 is applied to
  (`Network.IsAdmissible`): "Every network is feasible with polynomially bounded integer parameters"
  (Section 1.1). Their arcs number at most `C·m·lg k·(lg m)²` in total, and the run takes at most
  `C·(n + m·lg k·(lg m)² + 1)` steps plus `D·(T N + a)` steps for each network `N` of `L` with
  `a` arcs. The statement says only that such a list exists. It does not say that `L` is the list
  of networks that the run gives to `Q`. So it bounds the total time of the run, and it does not
  bound the arcs of the actual flow calls, or the work outside them, on their own. On this point it
  is weaker than the paper's Theorem 2. In the proof, `L` collects the networks that the run gives
  to `Q`, but the statement does not record this. The term for `N` has this form because `Q`
  takes at most `T N` steps on `N`, and running it as a subroutine (copying the network in and the
  flow out, at the word size of `Q`) takes a constant factor more. This constant `D` depends only
  on `Q` and `c'`, not on `T`. The term `+ 1` keeps the bound positive when `n = m = 0`, since
  every run takes a step. The word size constant of `P Q c'` is `c c'`, a function of `c'`, because
  the words of `P Q c'` must hold the words of `Q`.
* "In asymptotic bounds, logarithms are base `2` and count as at least `1`" (Section 2): `lg x`
  is `max 1 ⌊log₂ x⌋`. For `x ≥ 2` it is between `log₂(x)/2` and `log₂ x`, so it changes the
  bounds by at most a constant factor.
* "Every network is feasible with polynomially bounded integer parameters": the hypothesis on
  `Q` asks only for such networks, those of Lemma 3.1, which are feasible, have at least one arc,
  and have supplies, capacities and costs of absolute value at most `(a + 1)^2` for `a` arcs
  (`Network.IsAdmissible`, used by `SolvesMinCostFlow`).
-/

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
