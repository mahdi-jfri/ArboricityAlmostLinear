module

public import Arboricity.Graph.Answers
public import Arboricity.Star.ProgDefs
public import Arboricity.Statement.Main

/-!
# Theorem 4: the specification of its procedure

This file fixes the interface between the procedure of Theorem 4 (Sections 1.2
and 4; proved in `Arboricity/Add/ProgTheorem4.lean`) and its caller in Algorithm 4 (Section 6.2,
`Arboricity/Full/ProgRound*.lean`). It holds only definitions.

The procedure takes a multigraph `G`, a list `D` of distinct vertices (the paper orders `D`
arbitrarily: any order is allowed), a coloring `c` of `G - D` with `k` colors, and `t ≥ 1`. It
returns an answer of `IsAddAnswer`: a violating set, or a partial coloring that colors every edge
of `G - D`. The coloring is written in place of `c`. The flow networks it solves form a list `L`
of admissible networks with at most `C·(m + k·t·|D|)·lg n` arcs in total, and the time spent on
them is a debt in the postcondition, as in `starSpec` (`flowCost`, `Arboricity/Flow/Cost.lean`).
The cost of `addSpec` (attached with `Spec.withCost`, with constants independent of the word size)
is the other work, `O((n + m + k·t·|D|)·lg n)`.

**Memory.** Each flow call takes fresh memory (the solver needs zeroed cells, and zeroing them
again would cost more than the call), so the memory used grows with the number of calls of
Theorem 3. The recursion of Section 4.1 makes at most `2|D| - 1` calls (the groups of the calls
that do not divide partition `D`), each with at most one call of Theorem 3 on a graph with at
most `m` edges and `2m + 1` vertices (Lemma 4.6). `addSpace` bounds the memory with room to spare.
The caller relies only on `addSpace` and the word-size condition of the precondition being
polynomial in `n`, `m`, `k`, `t` and `|D|`.

**Output.** The return value is the new heap pointer `v`. The list `out` at `h`
(`Assn.seq h out`) is `[0]` when the answer is a coloring (then held at `cAddr`), and `1 :: S`
for a violating set `S` (a list without repeats; the array at `cAddr` then holds some coloring).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Add

/-- The input of Theorem 4: the multigraph `G`, the number of colors `k`, the vertex set `D` as a
list in the order the procedure adds it, the coloring `c` of `G - D`, and the parameter `t`. -/
structure AddInput where
  /-- The multigraph. -/
  G : Multigraph
  /-- The number of colors. -/
  k : ℕ
  /-- The vertex set `D`, in the order of the group `U = D` of the top-level call. -/
  D : List ℕ
  /-- The coloring of `G - D` (edges meeting `D` have color `0`). -/
  c : ℕ → ℕ
  /-- The density parameter. -/
  t : ℕ

/-- Memory (in words) that the procedure of Theorem 4 may use from its heap pointer: room for
`2|D| + 1` rounds of scratch space `O(n + m)` and one call of Theorem 3 on a graph with at most `m`
edges and `2m + 1` vertices. -/
def addSpace (c' n m d : ℕ) : ℕ :=
  (2 * d + 1) * (128 * (n + m + 1) + Star.starSpace c' (2 * m + 1) m)

/-- How the answer is written at the heap pointer: `[0]` for a coloring, `1 :: S` for a violating
set `S`. -/
def AddOut (res : Finset ℕ ⊕ (ℕ → ℕ)) (out : List ℕ) : Prop :=
  match res with
  | .inl S => ∃ l : List ℕ, l.Nodup ∧ l.toFinset = S ∧ out = 1 :: l
  | .inr _ => out = [0]

/-- **Specification of Theorem 4**, without cost (attach the cost with `Spec.withCost`, using
constants independent of the word size).
* Arguments: `[e, n, m, k, dAddr, cAddr, t, h]`.
* Pre: `G` is valid with `n ≥ 1`, `k, t ≥ 1`, `D` has no repeats and lies in `V`, `c` colors
  `G - D` with `k` colors (`IsColoringOff`), the memory from `h` fits, and words hold
  `(n + m + k·t + 2)^2`. Owns the edges at `e`, `D` at `dAddr`, the coloring at `cAddr`, and all
  free memory from `h`.
* Post: an answer `res` with `IsAddAnswer`, written as `AddOut` at `h` (and in place at `cAddr`
  for a coloring); a list `L` of admissible networks with at most `C·(m + k·t·|D|)·lg n` arcs, and
  the debt `Df·flowCost T L`. -/
def addSpec (w c' : ℕ) (T : Network → ℕ) (Df C : ℕ) : Spec AddInput where
  pre x args := ⨆ (e : ℕ) (dAddr : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [e, x.G.n, x.G.m, x.k, dAddr, cAddr, x.t, h] ∧
      x.G.IsValid ∧ 1 ≤ x.G.n ∧ 1 ≤ x.k ∧ 1 ≤ x.t ∧
      x.D.Nodup ∧ (∀ v ∈ x.D, v < x.G.n) ∧
      x.G.IsColoringOff x.k x.c x.D.toFinset ∧
      h + addSpace c' x.G.n x.G.m x.D.length ≤ 2 ^ w ∧
      (x.G.n + x.G.m + x.k * x.t + 2) ^ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells x.G.edges) *
    Assn.seq dAddr x.D *
    Assn.list cAddr ((List.range x.G.m).map x.c) *
    Assn.free h (2 ^ w - h)
  post x args v := ⨆ (e : ℕ) (dAddr : ℕ) (cAddr : ℕ) (h : ℕ) (res : Finset ℕ ⊕ (ℕ → ℕ))
      (c₁ : ℕ → ℕ) (out : List ℕ) (L : List Network),
    ⌜args = [e, x.G.n, x.G.m, x.k, dAddr, cAddr, x.t, h] ∧
      h + out.length + 1 ≤ v ∧ v ≤ h + addSpace c' x.G.n x.G.m x.D.length ∧
      x.G.IsAddAnswer x.k x.D.toFinset x.t res ∧ AddOut res out ∧
      (∀ c, res = .inr c → ∀ j < x.G.m, c₁ j = c j) ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ C * ((x.G.m + x.k * x.t * x.D.length) * lg x.G.n)⌝ *
    Assn.list e (edgeCells x.G.edges) *
    Assn.seq dAddr x.D *
    Assn.list cAddr ((List.range x.G.m).map c₁) *
    Assn.seq h out *
    Assn.free v (2 ^ w - v) *
    $ (-((Df * flowCost T L : ℕ) : ℤ))

end Arboricity.Add
