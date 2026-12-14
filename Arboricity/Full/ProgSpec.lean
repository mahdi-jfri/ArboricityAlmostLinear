module

public import Arboricity.Add.ProgSpec
public import Arboricity.Choose.ProgDefs

/-!
# Theorem 2: the specification of its procedure

This file fixes the interface between the procedure of Theorem 2 (Section 6: Lemma 6.1,
Algorithm 4; proved in `Arboricity/Full/ProgPartition.lean`) and its callers: the whole program of
Theorem 2 (`PartitionStatement`, `Arboricity/Full/ProgPartitionMain.lean`) and the binary search
of Theorem 1 (Section 6.5, `Arboricity/Full/ProgMainSearch.lean`). It holds only definitions.

The procedure takes a valid multigraph `G` (its edges at `e`) and `k ≥ 1`, and writes an answer of
`IsPartitionAnswer` at its heap pointer, in the format of the output of Theorem 2: `1` and the
colors of a complete coloring, or `0` and a violating set. The flow networks it solves form a list
`L` of admissible networks with at most `C·m·lg k·(lg m)²` arcs in total, and the time spent on
them is a debt in the postcondition (`flowCost`, `Arboricity/Flow/Cost.lean`). The cost of
`partitionSpec` (attached with `Spec.withCost`, with a constant independent of the word size) is
the other work, `O(n + m·lg k·(lg m)² + 1)`.

**Memory.** `partitionSpace` bounds the memory: at most `lg n + 1` rounds (Lemma 6.2), each with
two calls of Theorem 4 (`Add.addSpace`, with `|D| ≤ n`), one call of Theorem 5
(`Choose.reduceSpace`, with `k ≤ m` once the case `k ≥ m` of Lemma 6.1 is set apart) and scratch
space `O(n + m)`, with room to spare. Callers rely only on `partitionSpace` and the word-size
condition of the precondition being polynomial in `n` and `m`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

/-- The input of Theorem 2's procedure: the multigraph `G` and the number of colors `k`. -/
structure PartitionInput where
  /-- The multigraph. -/
  G : Multigraph
  /-- The number of colors. -/
  k : ℕ

/-- Memory (in words) that the procedure of Theorem 2 may use from its heap pointer. -/
def partitionSpace (c' n m : ℕ) : ℕ :=
  (lg n + 2) * (2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1))

/-- **Specification of Theorem 2's procedure**, without cost (attach the cost with
`Spec.withCost`).
* Arguments: `[e, n, m, k, h]`.
* Pre: `G` is valid, `k ≥ 1`, the memory from `h` fits, and words hold `(n + m + 2)^2`. Owns the
  edges at `e` and all free memory from `h`.
* Post: the answer `out` with `IsPartitionAnswer` at `h` (`Assn.seq h out`); a list `L` of
  admissible networks with at most `C·m·lg k·(lg m)²` arcs, and the debt `Df·flowCost T L`. -/
def partitionSpec (w c' : ℕ) (T : Network → ℕ) (Df C : ℕ) : Spec PartitionInput where
  pre x args := ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, x.G.n, x.G.m, x.k, h] ∧
      x.G.IsValid ∧ 1 ≤ x.k ∧
      h + partitionSpace c' x.G.n x.G.m ≤ 2 ^ w ∧
      (x.G.n + x.G.m + 2) ^ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells x.G.edges) *
    Assn.free h (2 ^ w - h)
  post x args v := ⨆ (e : ℕ) (h : ℕ) (out : List ℕ) (L : List Network),
    ⌜args = [e, x.G.n, x.G.m, x.k, h] ∧
      h + out.length + 1 ≤ v ∧ v ≤ h + partitionSpace c' x.G.n x.G.m ∧
      x.G.IsPartitionAnswer x.k out ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ C * (x.G.m * lg x.k * lg x.G.m ^ 2)⌝ *
    Assn.list e (edgeCells x.G.edges) *
    Assn.seq h out *
    Assn.free v (2 ^ w - v) *
    $ (-((Df * flowCost T L : ℕ) : ℤ))

end Arboricity.Full
