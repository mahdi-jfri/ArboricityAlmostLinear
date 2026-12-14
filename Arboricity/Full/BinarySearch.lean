module

public import Arboricity.Full.FlowTime
public import Arboricity.Full.Subgraph
import Mathlib.Tactic.Ring

/-!
# Section 6.5: Theorem 1's binary search and isolated-vertex reduction

This file formalizes the mathematical content of Section 6.5 of *Constructive Arboricity in
Almost-Linear Time*:

* Dropping isolated vertices produces `G' = dropIsolated G` with at most `2m` vertices, the same
  edges and forest partitions, the same arboricity `a(G') = a(G)`, and violating sets lifting to
  violating sets of `G`.
* When `m = 0`, `a(G) = 0` and `[0]` is an `IsArboricityAnswer`. When `m ≥ 1`, `1 ≤ a(G) ≤ m`,
  and a `k`-coloring exists if and only if `a(G) ≤ k`.
* Binary search over `{1, …, m}` maintains `ℓ ≤ a(G) ≤ r` and a coloring with `r` colors, shrinks
  `r - ℓ` to at most `⌊(r - ℓ)/2⌋` at each test, finishes in at most `⌈log₂ m⌉` tests, and
  produces an output satisfying `IsArboricityAnswer`.
* Summing Theorem 2's bounds over at most `⌈log₂ m⌉` tests gives `O(m lg⁴ m)` flow arcs and other
  work, which combines with `O(n + m)` setup via `theorem_1_time_bound` to yield Theorem 1's
  `K · n + (m + 2)^{1 + ε'(m)}` bound.
-/

@[expose] public section

namespace Arboricity.Full

open Multigraph Filter Topology

/-! ## Case `m = 0` and basic arboricity bounds -/

/-- When `G` has no edges, its arboricity is `0` and `[0]` is a valid `IsArboricityAnswer`. -/
lemma arboricity_eq_zero_of_m_eq_zero {G : Multigraph} (hm : G.m = 0) :
    G.arboricity = 0 ∧ G.IsArboricityAnswer [0] := by
  have hc0 : G.IsColoring 0 (fun _ => 0) := by
    refine ⟨⟨fun j hj => by omega, fun i h1 h0 => by omega⟩, fun j hj => by omega⟩
  have ha0 : G.arboricity = 0 := Nat.sInf_eq_zero.mpr (Or.inl ⟨fun _ => 0, hc0⟩)
  refine ⟨ha0, fun _ => 0, by rwa [ha0], ?_⟩
  rw [ha0, hm]
  rfl

/-- Every multigraph has `G.arboricity ≤ G.m`. -/
lemma arboricity_le_m (G : Multigraph) : G.arboricity ≤ G.m :=
  Nat.sInf_le ⟨fun j => j + 1, isColoring_of_m_le G le_rfl⟩

/-- Every multigraph with at least one edge has `1 ≤ G.arboricity`. -/
lemma arboricity_pos_of_m_pos {G : Multigraph} (hm : 1 ≤ G.m) : 1 ≤ G.arboricity := by
  by_contra h0
  have ha0 : G.arboricity = 0 := by omega
  have hne : {k | ∃ c, G.IsColoring k c}.Nonempty :=
    ⟨G.m, fun j => j + 1, isColoring_of_m_le G le_rfl⟩
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  change G.IsColoring G.arboricity c at hc
  rw [ha0] at hc
  have hle := hc.1.1 0 (by omega)
  have hne0 := hc.2 0 (by omega)
  omega

/-- A complete coloring with `k` colors exists if and only if `G.arboricity ≤ k`. -/
lemma exists_isColoring_iff_arboricity_le (G : Multigraph) (k : ℕ) :
    (∃ c, G.IsColoring k c) ↔ G.arboricity ≤ k := by
  constructor
  · exact fun h => Nat.sInf_le h
  · intro hle
    have hne : {r | ∃ c, G.IsColoring r c}.Nonempty :=
      ⟨G.m, fun j => j + 1, isColoring_of_m_le G le_rfl⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hne
    exact ⟨c, isColoring_mono hc hle⟩

/-! ## Dropping isolated vertices -/

/-- The set of non-isolated vertices of `G` (vertices of degree at least `1`). -/
def nonIsolated (G : Multigraph) : Finset ℕ :=
  (Finset.range G.n).filter fun v => 0 < G.degree v

/-- `G` with all isolated vertices dropped and the remaining vertices renumbered to
`0, …, |nonIsolated G| - 1`. -/
def dropIsolated (G : Multigraph) : Multigraph :=
  compactSubgraph G (nonIsolated G)

lemma nonIsolated_subset (G : Multigraph) : nonIsolated G ⊆ Finset.range G.n :=
  Finset.filter_subset _ _

lemma nonIsolated_card_le_two_mul_m {G : Multigraph} (hG : G.IsValid) :
    (nonIsolated G).card ≤ 2 * G.m := by
  calc (nonIsolated G).card
      = ∑ _v ∈ nonIsolated G, 1 := by simp
    _ ≤ ∑ v ∈ nonIsolated G, G.degree v :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ Finset.range G.n, G.degree v :=
        Finset.sum_le_sum_of_subset (nonIsolated_subset G)
    _ = 2 * G.m := sum_degree_eq_two_mul_m hG

lemma inducedSubgraph_nonIsolated_eq {G : Multigraph} (hG : G.IsValid) :
    G.inducedSubgraph (nonIsolated G) = G := by
  have hedges : (G.inducedSubgraph (nonIsolated G)).edges = G.edges := by
    rw [Multigraph.inducedSubgraph_edges]
    refine List.filter_eq_self.mpr fun e he => ?_
    simp only [decide_eq_true_eq]
    have hv := hG e he
    have hpos1 : 0 < G.degree e.1 := by
      unfold Multigraph.degree
      exact List.countP_pos_iff.mpr ⟨e, he, by simp⟩
    have hpos2 : 0 < G.degree e.2 := by
      unfold Multigraph.degree
      exact List.countP_pos_iff.mpr ⟨e, he, by simp⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, hpos1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.2.1, hpos2⟩⟩
  cases hG1 : G.inducedSubgraph (nonIsolated G) with
  | mk n₁ e₁ =>
    cases G with
    | mk n₂ e₂ =>
      have hn : n₁ = n₂ := by
        have := congrArg Multigraph.n hG1
        simpa [Multigraph.inducedSubgraph, Multigraph.keepEdges] using this.symm
      rw [hG1] at hedges
      dsimp only at hedges
      subst hn hedges
      rfl

lemma dropIsolated_isValid {G : Multigraph} (hG : G.IsValid) : (dropIsolated G).IsValid :=
  compactSubgraph_isValid hG (nonIsolated G)

lemma dropIsolated_n_le {G : Multigraph} (hG : G.IsValid) : (dropIsolated G).n ≤ 2 * G.m :=
  nonIsolated_card_le_two_mul_m hG

lemma dropIsolated_m {G : Multigraph} (hG : G.IsValid) : (dropIsolated G).m = G.m := by
  rw [dropIsolated, compactSubgraph_m, inducedSubgraph_nonIsolated_eq hG]

lemma dropIsolated_isColoring_iff {G : Multigraph} (hG : G.IsValid) (k : ℕ) (c : ℕ → ℕ) :
    (dropIsolated G).IsColoring k c ↔ G.IsColoring k c := by
  rw [dropIsolated, compactSubgraph_isColoring_iff hG, inducedSubgraph_nonIsolated_eq hG]

lemma dropIsolated_arboricity {G : Multigraph} (hG : G.IsValid) :
    (dropIsolated G).arboricity = G.arboricity := by
  unfold arboricity
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, dropIsolated_isColoring_iff hG]

lemma dropIsolated_isViolatingSet {G : Multigraph} {k : ℕ} {S : Finset ℕ}
    (hS : (dropIsolated G).IsViolatingSet k S) :
    G.IsViolatingSet k (S.image fun i => (compactVerts (nonIsolated G)).getD i 0) :=
  compactSubgraph_isViolatingSet (nonIsolated_subset G) hS

/-! ## Binary search over `{1, …, m}` -/

/-- State of Theorem 1's binary search: the search interval `[lo, hi]` and a saved complete
coloring with `hi` colors. -/
structure SearchState where
  lo : ℕ
  hi : ℕ
  coloring : ℕ → ℕ

/-- Initial state of the binary search (`m ≥ 1`): `lo = 1`, `hi = m`, one color per edge. -/
def searchInit (G : Multigraph) : SearchState :=
  { lo := 1, hi := G.m, coloring := fun j => j + 1 }

/-- Binary search loop invariant: `1 ≤ lo ≤ a(G) ≤ hi ≤ m` and `coloring` is a complete coloring
of `G` with `hi` colors. -/
structure SearchInv (G : Multigraph) (st : SearchState) : Prop where
  lo_pos : 1 ≤ st.lo
  lo_le_arb : st.lo ≤ G.arboricity
  arb_le_hi : G.arboricity ≤ st.hi
  hi_le_m : st.hi ≤ G.m
  is_coloring : G.IsColoring st.hi st.coloring

/-- One test step of Theorem 1's binary search on `G' = dropIsolated G` at midpoint
`k = (lo + hi) / 2`. -/
inductive SearchStep (G : Multigraph) (st : SearchState) : SearchState → Prop
  /-- Theorem 2 returns a complete `k`-coloring of `dropIsolated G`: save it and set `hi ← k`. -/
  | coloring {c : ℕ → ℕ} :
      st.lo < st.hi →
      (dropIsolated G).IsColoring ((st.lo + st.hi) / 2) c →
      SearchStep G st { lo := st.lo, hi := (st.lo + st.hi) / 2, coloring := c }
  /-- Theorem 2 returns a violating set of `dropIsolated G` for `k`: set `lo ← k + 1`. -/
  | violating {S : Finset ℕ} :
      st.lo < st.hi →
      (dropIsolated G).IsViolatingSet ((st.lo + st.hi) / 2) S →
      SearchStep G st { lo := (st.lo + st.hi) / 2 + 1, hi := st.hi, coloring := st.coloring }

/-- Any valid answer of Theorem 2 (`IsPartitionAnswer`) on `dropIsolated G` at midpoint
`k = (st.lo + st.hi) / 2` yields a `SearchStep`. -/
lemma searchStep_of_isPartitionAnswer {G : Multigraph} {st : SearchState}
    (hlt : st.lo < st.hi) {out : List ℕ}
    (hans : (dropIsolated G).IsPartitionAnswer ((st.lo + st.hi) / 2) out) :
    ∃ st', SearchStep G st st' := by
  rcases hans with ⟨c, hc, _⟩ | ⟨S, _, hS, _⟩
  · exact ⟨_, SearchStep.coloring hlt hc⟩
  · exact ⟨_, SearchStep.violating hlt hS⟩

/-- Multi-step run of the binary search taking `tests` tests until `lo = hi`. -/
inductive SearchRun (G : Multigraph) : SearchState → ℕ → SearchState → Prop
  | done {st : SearchState} : st.lo = st.hi → SearchRun G st 0 st
  | step {st st' st'' : SearchState} {r : ℕ} :
      SearchStep G st st' → SearchRun G st' r st'' → SearchRun G st (r + 1) st''

lemma searchInit_inv {G : Multigraph} (hm : 1 ≤ G.m) : SearchInv G (searchInit G) :=
  ⟨le_rfl, arboricity_pos_of_m_pos hm, arboricity_le_m G, le_rfl, isColoring_of_m_le G le_rfl⟩

/-- Every tested midpoint satisfies `1 ≤ k < G.m`. -/
lemma searchStep_midpoint_bounds {G : Multigraph} {st : SearchState}
    (hinv : SearchInv G st) (hlt : st.lo < st.hi) :
    1 ≤ (st.lo + st.hi) / 2 ∧ (st.lo + st.hi) / 2 < G.m := by
  have := hinv.lo_pos
  have := hinv.hi_le_m
  omega

/-- Each step preserves `SearchInv` and shrinks the gap `hi - lo` to at most `⌊(hi - lo)/2⌋`. -/
lemma searchStep_inv {G : Multigraph} (hG : G.IsValid) {st st' : SearchState}
    (hinv : SearchInv G st) (hstep : SearchStep G st st') :
    SearchInv G st' ∧ st'.hi - st'.lo ≤ (st.hi - st.lo) / 2 := by
  cases hstep with
  | coloring hlt hc' =>
    have hc : G.IsColoring ((st.lo + st.hi) / 2) _ := (dropIsolated_isColoring_iff hG _ _).mp hc'
    have harb : G.arboricity ≤ (st.lo + st.hi) / 2 := (exists_isColoring_iff_arboricity_le G _).mp ⟨_, hc⟩
    refine ⟨⟨hinv.lo_pos, hinv.lo_le_arb, harb, ?_, hc⟩, ?_⟩
    · dsimp only; have := hinv.hi_le_m; omega
    · dsimp only; omega
  | violating hlt hS' =>
    have hS := dropIsolated_isViolatingSet hS'
    have harb_gt : (st.lo + st.hi) / 2 < G.arboricity := arboricity_gt_of_isViolatingSet hG hS
    refine ⟨⟨?_, ?_, hinv.arb_le_hi, hinv.hi_le_m, hinv.is_coloring⟩, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

private lemma searchRun_inv_and_tests {G : Multigraph} (hG : G.IsValid) :
    ∀ {st st_end : SearchState} {tests b : ℕ},
      SearchInv G st → SearchRun G st tests st_end →
      st.hi - st.lo < 2 ^ b →
      SearchInv G st_end ∧ st_end.lo = st_end.hi ∧ tests ≤ b := by
  intro st st_end tests b hinv hrun
  induction hrun generalizing b with
  | done heq =>
    intro _
    exact ⟨hinv, heq, Nat.zero_le b⟩
  | @step st st' st'' r hstep _ ih =>
    intro hgap
    have ⟨hinv', hshrink⟩ := searchStep_inv hG hinv hstep
    have hlt : st.lo < st.hi := by cases hstep <;> assumption
    cases b with
    | zero =>
      simp only [pow_zero] at hgap
      omega
    | succ b' =>
      have hgap' : st'.hi - st'.lo < 2 ^ b' := by
        rw [pow_succ'] at hgap
        omega
      have ⟨hinv_end, heq_end, hr⟩ := ih hinv' hgap'
      exact ⟨hinv_end, heq_end, Nat.succ_le_succ hr⟩

/-- **Correctness and iteration bound of Theorem 1's binary search** (Section 6.5): starting from
`searchInit G` (with `1 ≤ G.m`), any run finishes in at most
`⌈log₂ m⌉` tests with `lo = hi = a(G)`, and outputs an `IsArboricityAnswer`. -/
theorem binary_search_correct {G : Multigraph} (hG : G.IsValid) (hm : 1 ≤ G.m)
    {tests : ℕ} {st_end : SearchState} (hrun : SearchRun G (searchInit G) tests st_end) :
    tests ≤ Nat.clog 2 G.m ∧
    st_end.hi = G.arboricity ∧
    G.IsArboricityAnswer (st_end.hi :: (List.range G.m).map st_end.coloring) := by
  have hgap : (searchInit G).hi - (searchInit G).lo < 2 ^ Nat.clog 2 G.m := by
    dsimp only [searchInit]
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) G.m
    omega
  have ⟨hinv_end, heq_end, htests⟩ :=
    searchRun_inv_and_tests hG (searchInit_inv hm) hrun hgap
  have harb : st_end.hi = G.arboricity := by
    have := hinv_end.lo_le_arb
    have := hinv_end.arb_le_hi
    omega
  refine ⟨htests, harb, st_end.coloring, ?_, by rw [harb]⟩
  rw [← harb]
  exact hinv_end.is_coloring

/-! ## Summing Theorem 2's bounds over the binary search (Section 6.5) -/

/-- One call to Theorem 2 on `G' = dropIsolated G` (`n' ≤ 2m`, `m' = m`) at a tested midpoint
`1 ≤ k < m` uses at most `C * (m * lg m ^ 3)` flow arcs and at most `4 * C * (m * lg m ^ 3)` other
work. -/
lemma search_test_bounds {C n' m k : ℕ} (hm : 1 ≤ m) (hn' : n' ≤ 2 * m) (hk : k < m) :
    C * (m * lg k * lg m ^ 2) ≤ C * (m * lg m ^ 3) ∧
    C * (n' + m * lg k * lg m ^ 2 + 1) ≤ 4 * C * (m * lg m ^ 3) := by
  have hlgk : lg k ≤ lg m := lg_mono (le_of_lt hk)
  have hlgm : 1 ≤ lg m := lg_pos m
  have hlgm3 : 1 ≤ lg m ^ 3 := Nat.one_le_pow 3 (lg m) hlgm
  have h1 : m * lg k * lg m ^ 2 ≤ m * lg m ^ 3 := by
    calc m * lg k * lg m ^ 2 ≤ m * lg m * lg m ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hlgk)
      _ = m * lg m ^ 3 := by ring
  have hm_le : m ≤ m * lg m ^ 3 := Nat.le_mul_of_pos_right m hlgm3
  have hone_le : 1 ≤ m * lg m ^ 3 := le_trans hm hm_le
  refine ⟨Nat.mul_le_mul_left C h1, ?_⟩
  calc C * (n' + m * lg k * lg m ^ 2 + 1)
      ≤ C * (2 * m + m * lg m ^ 3 + m * lg m ^ 3) :=
        Nat.mul_le_mul_left C (by omega)
    _ ≤ C * (2 * (m * lg m ^ 3) + m * lg m ^ 3 + m * lg m ^ 3) :=
        Nat.mul_le_mul_left C (by omega)
    _ = 4 * C * (m * lg m ^ 3) := by ring

/-- Summing over at most `⌈log₂ m⌉` tests gives at most `2 * C * m * lg m ^ 4` flow arcs and at
most `8 * C * m * lg m ^ 4` other work. -/
lemma search_total_bounds {C m : ℕ} (hm : 1 ≤ m) {testArcs testWork : List ℕ}
    (hlenA : testArcs.length ≤ Nat.clog 2 m)
    (hlenW : testWork.length ≤ Nat.clog 2 m)
    (hA : ∀ x ∈ testArcs, x ≤ C * (m * lg m ^ 3))
    (hW : ∀ x ∈ testWork, x ≤ 4 * C * (m * lg m ^ 3)) :
    testArcs.sum ≤ 2 * C * m * lg m ^ 4 ∧
    testWork.sum ≤ 8 * C * m * lg m ^ 4 := by
  have hsum_le : ∀ {l : List ℕ} {B : ℕ}, (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hB a (by simp)
      have ht := ih (fun x hx => hB x (by simp [hx]))
      omega
  have hclog : Nat.clog 2 m ≤ 2 * lg m := clog_le_two_mul_lg hm
  refine ⟨?_, ?_⟩
  · calc testArcs.sum
        ≤ testArcs.length * (C * (m * lg m ^ 3)) := hsum_le hA
      _ ≤ (2 * lg m) * (C * (m * lg m ^ 3)) := Nat.mul_le_mul_right _ (le_trans hlenA hclog)
      _ = 2 * C * m * lg m ^ 4 := by ring
  · calc testWork.sum
        ≤ testWork.length * (4 * C * (m * lg m ^ 3)) := hsum_le hW
      _ ≤ (2 * lg m) * (4 * C * (m * lg m ^ 3)) := Nat.mul_le_mul_right _ (le_trans hlenW hclog)
      _ = 8 * C * m * lg m ^ 4 := by ring

/-- End-to-end Theorem 1 running-time arithmetic: combining `O(n + m)` setup, `≤ 8 * C * m * lg⁴ m`
other work, and `≤ 2 * C * m * lg⁴ m` flow arcs (each solved within `scaledNetworkTime`) yields
`K · n + (m + 2)^{1 + ε'(m)}` with `ε' → 0`, matching `ArboricityStatement`. -/
theorem arboricity_time_bound {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K_flow : ℝ) {ε_flow : ℕ → ℝ} (hε : Tendsto ε_flow atTop (𝓝 0))
    (C_setup C : ℕ) :
    ∃ (K : ℝ) (ε' : ℕ → ℝ), Tendsto ε' atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (T : Network → ℝ) (L : List Network) (otherWork : ℕ),
        (∀ N ∈ L, 1 ≤ N.arcs.length ∧
          T N ≤ scaledNetworkTime C_lin C_flow K_flow ε_flow N.arcs.length) →
        (L.map fun N => N.arcs.length).sum ≤ 2 * C * m * lg m ^ 4 →
        (otherWork : ℝ) ≤ (C_setup : ℝ) * (n + m + 1) + (8 * C : ℕ) * (m * lg m ^ 4 + 1) →
        (otherWork : ℝ) + (L.map T).sum ≤ K * (n : ℝ) + ((m : ℝ) + 2) ^ (1 + ε' m) := by
  obtain ⟨K, ε', hε'_t, hε'_b⟩ :=
    theorem_1_time_bound hlin hflow K_flow hε C_setup (8 * C) (2 * C)
  refine ⟨K, ε', hε'_t, fun n m T L otherWork hL hsum hother => ?_⟩
  have h := hε'_b n m T L hL hsum
  have hcast : ((8 * C : ℕ) : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ 4 + 1) =
      ((8 * C : ℕ) * (m * lg m ^ 4 + 1) : ℝ) := by push_cast; rfl
  linarith

end Arboricity.Full
