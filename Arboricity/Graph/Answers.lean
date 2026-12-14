module

public import Arboricity.Graph.Sets

/-!
# What Theorems 3, 4 and 5 return

These predicates say what the algorithms of Theorems 3, 4 and 5 return. They are the interface
between Sections 3, 4, 5 and 6: Section 4 uses Theorem 3 only through `IsStarAnswer`, and
Section 6 uses Theorems 4 and 5 only through `IsAddAnswer` and `IsReduceAnswer`. The time and
flow bounds of the theorems are part of the specifications of their programs, not of these
predicates.

* **Theorem 3** (Adding edges at one vertex). "Let `H` be a multigraph with `n` vertices and `m`
  edges, let `r` be a vertex of `H`, and suppose the edges of `H - r` are colored with `k`
  colors. An algorithm finds a partial coloring of `H` with `k` colors that colors every edge of
  `H - r` and colors as many edges at `r` as any such partial coloring can. It also finds a tight
  set `S` that contains `r` and both endpoints of every uncolored edge, with `S = {r}` if no edge
  is uncolored."
* **Theorem 4** (Adding a set of vertices). "… An algorithm finds either a violating set or a
  partial coloring of `G` with `k` colors that colors every edge of `G - D` and leaves at most
  `k(n-1)/t` edges uncolored. In the second case, no edge is left uncolored if `2t ≥ n` or if `G`
  has no dense set."
* **Theorem 5** (ReduceDensity). "… finds a set `A ⊆ V` such that for every `S ⊆ V \ A`, we have
  `e(S) ≤ k(1 - 1/t)|S|`. The size of `A` satisfies `|A| = O((n/t + u/k) log k)`." The proof
  gives `|A| ≤ 3W·∑_{j=1}^k 1/j` with `W = 2(n/t + u/k)` (Lemma 5.6 and Lemma 5.11), which is the
  bound stated here.
-/

@[expose] public section

namespace Arboricity

namespace Multigraph

variable (G : Multigraph)

/-- The number of edges at `r` that `c` colors. -/
def coloredAt (r : ℕ) (c : ℕ → ℕ) : ℕ :=
  ((Finset.range G.m).filter fun j => c j ≠ 0 ∧ G.IsMeeting {r} j).card

/-- `c` is a partial coloring of `G` with `k` colors that colors every edge of `G - D`. -/
def ColorsOff (k : ℕ) (c : ℕ → ℕ) (D : Finset ℕ) : Prop :=
  G.IsPartialColoring k c ∧ ∀ j < G.m, ¬ G.IsMeeting D j → c j ≠ 0

/-- **What Theorem 3 returns** for `H`, `k`, the vertex `r` and the coloring `c` of `H - r`: a
partial coloring `c'` of `H` with `k` colors that colors every edge of `H - r` and colors as many
edges at `r` as any such partial coloring, and a tight set `S` of vertices of `H` that contains
`r` and both endpoints of every uncolored edge, with `S = {r}` if no edge is uncolored. -/
structure IsStarAnswer (k r : ℕ) (c' : ℕ → ℕ) (S : Finset ℕ) : Prop where
  colors_off : G.ColorsOff k c' {r}
  maximal : ∀ c'', G.ColorsOff k c'' {r} → G.coloredAt r c'' ≤ G.coloredAt r c'
  subset : S ⊆ Finset.range G.n
  root_mem : r ∈ S
  tight : G.IsTight k c' S
  uncolored_inside : ∀ j < G.m, c' j = 0 → G.IsInside S j
  eq_singleton : (∀ j < G.m, c' j ≠ 0) → S = {r}

/-- **What Theorem 4 returns** for `G`, `k`, the set `D` and `t`: a violating set (`inl S`), or
(`inr c`) a partial coloring of `G` with `k` colors that colors every edge of `G - D` and leaves
at most `k(n-1)/t` edges uncolored, and none if `2t ≥ n` or if `G` has no dense set. Theorem 4
assumes `n ≥ 1` and `k, t ≥ 1`; for `n = 0` the bound `k(n-1)/t` is negative. -/
def IsAddAnswer (k : ℕ) (D : Finset ℕ) (t : ℕ) : Finset ℕ ⊕ (ℕ → ℕ) → Prop
  | .inl S => G.IsViolatingSet k S
  | .inr c => G.ColorsOff k c D ∧ (G.uncolored c : ℚ) ≤ k * (G.n - 1 : ℚ) / t ∧
      (G.n ≤ 2 * t ∨ (∀ S ⊆ Finset.range G.n, ¬ G.IsDense k t S) → G.uncolored c = 0)

/-- **What Theorem 5 returns** for `G`, `k`, `t` and a partial coloring with `u` uncolored edges:
a set `A` of vertices such that no `S ⊆ V \ A` is dense, of size at most `3W·∑_{j=1}^k 1/j` with
`W = 2(n/t + u/k)`. -/
def IsReduceAnswer (k t u : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range G.n ∧
    (∀ S ⊆ Finset.range G.n \ A, (G.inducedEdges S : ℚ) ≤ k * (1 - 1 / (t : ℚ)) * S.card) ∧
    (A.card : ℚ) ≤ 3 * (2 * ((G.n : ℚ) / t + (u : ℚ) / k)) * ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1)

end Multigraph

end Arboricity
