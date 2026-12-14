# Constructive arboricity in almost-linear time, in Lean

This repository contains a Lean 4 proof of Theorems 1 and 2 of I. Gholami, M. T. Hajiaghayi, M.
JafariRaviz, A. Kaviani, S. Mohammadkhani and A. Shahrezaei, *Constructive Arboricity in
Almost-Linear Time* (Section 1.1). A *violating set* for `k` is a set `S` of at least two vertices
with more than `k(|S| - 1)` edges inside `S`. It shows that `k` forests are not enough.

> **Theorem 1 (Exact arboricity).** Given a multigraph with `n` vertices and `m` edges, a
> deterministic algorithm computes its arboricity and a partition of its edges into that many
> forests in `O(n) + m^{1+o(1)}` time.

> **Theorem 2 (Partition into `k` forests).** Given a multigraph `G` with `n` vertices and `m`
> edges and a positive integer `k`, a deterministic algorithm finds either a partition of the
> edges of `G` into `k` forests or a violating set. Its flow networks have `O(m log k log² m)`
> arcs in total, and its other work takes `O(n + m log k log² m)` time.

Each algorithm is one deterministic program for a word RAM, running on words of `wordSize c input`
bits for one fixed constant `c`. The program of Theorem 2 takes a minimum-cost flow program as a
parameter, and its time bound has a separate term for flow. That term is a sum over a list of flow
networks. The Lean statement says that such a list exists, but not that it holds the networks the
program solves, so on this point it is weaker than the paper's theorem (see
[The statements](#the-statements)).

```lean
theorem Arboricity.theorem_1 : ArboricityStatement
theorem Arboricity.theorem_2 : PartitionStatement
```

The challenge is the one file
[`Arboricity/Comparator/Challenge.lean`](Arboricity/Comparator/Challenge.lean), which imports only
Mathlib. It holds every definition the two statements use and states both theorems with `sorry`. Its
definitions are, byte for byte, those of `WordRAM/Model.lean` of the pinned WordRAM package and of
the three files of [`Arboricity/Statement/`](Arboricity/Statement), which the library uses. Left out
are only the module comments `/-! ... -/` of these files, which explain the definitions and how they
read the paper, and the definition `coins`, which the statements do not use.
[`Arboricity/Comparator/Solution.lean`](Arboricity/Comparator/Solution.lean) proves the theorems.
The root file [`Arboricity.lean`](Arboricity.lean) imports every other file of the library, but not
these two, since the challenge repeats the library's definitions.

- Every declaration of the library uses only `propext`, `Classical.choice` and `Quot.sound`.
- The library has 162 files under `Arboricity/`, the two comparator files among them, and about
  77,500 lines of Lean, excluding dependencies.

## The statements

| File | Contents |
| --- | --- |
| [`Arboricity/Statement/Multigraph.lean`](Arboricity/Statement/Multigraph.lean) | multigraphs, walks, cycles, forests, partial and complete colorings, arboricity, violating sets, encodings and answers |
| [`Arboricity/Statement/Flow.lean`](Arboricity/Statement/Flow.lean) | flow networks, flows, integral minimum-cost flows, and programs that solve them (`SolvesMinCostFlow`) |
| [`Arboricity/Statement/Main.lean`](Arboricity/Statement/Main.lean) | `ArboricityStatement` (Theorem 1) and `PartitionStatement` (Theorem 2) |

The docstrings of these files quote the paper and document every reading of its words. The main
readings:

- "A deterministic algorithm" is a program of the word RAM with no `rand` statement
  (`Program.IsDeterministic`). The input is the encoding of the multigraph, with `k` in front for
  Theorem 2. A multigraph has no loops, as in Section 2 of the paper.
- `ArboricityStatement` says there are a program `P`, a word-size constant `c`, a constant `K` and a
  function `ε : ℕ → ℝ` tending to `0` such that on every multigraph `G`, `P` halts with the
  arboricity `a` of `G` followed by the colors of a partition of the edges into `a` forests, in at
  most `K·n + (m + 2)^{1 + ε(m)}` steps.
- `PartitionStatement` bounds the time with a separate term for flow. It says there are a function
  `P` from programs and word-size constants to programs, a word-size function `c`, and a constant
  `C` with the following property. Let `Q` be any deterministic program that, on words of
  `wordSize c'` bits, solves within `T N` steps every flow network `N` of the kind the paper gives
  to minimum-cost flow (feasible, with at least one arc, and with integer parameters of absolute
  value at most `(a + 1)²` for `a` arcs; `SolvesMinCostFlow Q c' T`). Then `P Q c'` is
  deterministic, and there is a constant `D`, which depends only on `Q` and `c'`, such that for
  every multigraph `G` and every `k ≥ 1`, `P Q c'` halts with a partition into `k` forests or a
  violating set. Also, there is a list `L` of such networks with at most `C·m·lg k·(lg m)²` arcs in
  total such that the cost of the run is at most `C·(n + m·lg k·(lg m)² + 1)` plus `D·(T N + a)` for
  each network `N` of `L` with `a` arcs.
- The statement does not say that `L` is the list of networks that the run gives to `Q`. So it
  bounds the total time of the run, and it does not bound the arcs of the actual flow calls, or the
  work outside them, on their own, as the paper's Theorem 2 does. In the proof, `L` collects the
  networks that the run gives to `Q`, but the statement does not record this.
- `lg x = max 1 ⌊log₂ x⌋`, since the paper's logarithms are base `2` and count as at least `1`.

Theorem 1 uses minimum-cost flow by van den Brand et al. (Lemma 2.5 of the paper). The package
[MinCostFlowAlmostLinear](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear) proves it, and
[`Arboricity/Cited/`](Arboricity/Cited) turns that proof into a deterministic program `Q` with
`SolvesMinCostFlow Q c' T` and `T N ≤ a·(a + 2)^{o(1)}` for every network `N` with `a` arcs.

## The machine model

The algorithms are deterministic programs of the word RAM of the package
[WordRAM](https://github.com/mahdi-jfri/WordRam) (`WordRAM/Model.lean`, pinned in
[`lakefile.toml`](lakefile.toml)). The statement files use `Program`, `RunsTo`, `wordSize` and
`Program.IsDeterministic` from it. Words have `wordSize c input = c · (⌊log₂(len + max + 2)⌋ + 1)`
bits for one fixed constant `c`, where `len` is the length of the input and `max` its largest
number. Every operation costs one step, and any arithmetic or address overflow stops the run with no
answer. A program is a list of procedures. Each running procedure has a fixed number of registers,
kept in a frame on a call stack outside memory, and a call costs as much as a constant-size frame.
The package also supplies the separation logic with time credits, the symbolic executor, the
standard library and the module linker used in the proofs.

## Layout

| Path | Contents |
| --- | --- |
| `Arboricity/Statement` | statements and definitions of Theorems 1 and 2 |
| `Arboricity/Graph` | walks, cycles, forests, contraction and other facts of Section 2 |
| `Arboricity/Flow` | running a minimum-cost flow program as a subroutine, and counting its cost |
| `Arboricity/Cited` | Lemma 2.5, from the package MinCostFlowAlmostLinear |
| `Arboricity/Star` | Theorem 3 (adding edges at one vertex, Section 3) and its program |
| `Arboricity/Add` | Theorem 4 (adding a set of vertices, Section 4) and its program |
| `Arboricity/Choose`, `Arboricity/SetCover` | Theorems 5 and 6 (choosing vertices to remove, Section 5) and their programs |
| `Arboricity/Full` | Algorithm 4, Theorems 1 and 2 (Section 6) and their programs; `Full/Assembly.lean` links the programs and proves both theorems |
| `Arboricity/Comparator/Challenge.lean` | the statements for comparator (module `Arboricity.Comparator.Challenge`) |
| `Arboricity/Comparator/Solution.lean` | the theorems (module `Arboricity.Comparator.Solution`) |

## Build

The build uses Lean `v4.36.0` and Mathlib `v4.36.0` (`fc4f59e`). Lake fetches Mathlib, WordRAM and
MinCostFlowAlmostLinear at the revisions pinned in [`lakefile.toml`](lakefile.toml).
`lake exe cache get` downloads Mathlib's prebuilt files. WordRAM, MinCostFlowAlmostLinear (about
5,000 files) and the library build from source. Some proofs need a large stack. From the repository
root, run:

```sh
ulimit -s 1048576
lake exe cache get
lake build
```

`lake build` builds the library and the two comparator files. It prints two expected `sorry`
warnings, from `Arboricity/Comparator/Challenge.lean`.

## Comparator

[`comparator.json`](comparator.json) sets up comparator for the modules
`Arboricity.Comparator.Challenge` and `Arboricity.Comparator.Solution` and the theorems
`Arboricity.theorem_1` and `Arboricity.theorem_2`.

```json
{
  "challenge_module": "Arboricity.Comparator.Challenge",
  "solution_module": "Arboricity.Comparator.Solution",
  "theorem_names": [
    "Arboricity.theorem_1",
    "Arboricity.theorem_2"
  ],
  "definition_names": [],
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ],
  "enable_nanoda": true
}
```

Comparator checks that every definition the statements use is the same in the challenge and in the
library, that the proofs use only the three axioms above, and that Lean's kernel and the kernel
`nanoda` accept them (`enable_nanoda` is on). Lean `v4.36.0` includes comparator as
`lake comparator`, which needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`).
`nanoda_bin` is in the `bin` directory of the Lean toolchain. After the build above, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator writes the export of the solution, about 11 GB, to the temporary directory. If `/tmp` is
small, point `TMPDIR` to a directory with enough space. We have run comparator with this
configuration and the stack limit above, and it accepts the solution: both nanoda and Lean's own
kernel accept it. The run took about four and a half hours.

Licensed under [Apache-2.0](LICENSE).
