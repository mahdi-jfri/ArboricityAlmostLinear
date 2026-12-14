module

public import Arboricity.Statement.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Arboricity.Cited.Bound
import MinCostFlow.Final.Theorem11Goals

/-!
# Lemma 2.5: Deterministic almost-linear-time minimum-cost flow

This file proves **Lemma 2.5** (`lemma_2_5`, Section 2, "Running times and flow networks") of
*Constructive Arboricity in Almost-Linear Time* from the formalized Theorem 1.1 of van den Brand
et al. in the `MinCostFlowAlmostLinear` package (`MinCostFlow.Final.DryRun.theorem_1_1_proved`).

The program `Q₀ = bridgeProgram P_mcf c_mcf` translates a network `N` in `Network.encode` format
into `MinCostFlow.Instance.encode` (computing `limbWidth` and splitting integers into base-`2^k`
limbs), runs `P_mcf` via `WordRAM.runner`, and decodes the limb-encoded integral minimum-cost flow
into `(List.range N.arcs.length).map f`. For feasible flow networks with `a ≥ 1` arcs and
parameters bounded by `(a + 1) ^ 2`, absorbing the constant and logarithmic factors into `a^{o(1)}`
yields a time bound `T₀ : Network → ℕ` with `(T₀ N : ℝ) ≤ a · (a + 2)^{ε(a)}` and `ε → 0`.

## References
* J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg, S. Sachdeva,
  A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*, FOCS 2023 /
  arXiv:2309.16629v1, Theorem 1.1 and Lemma 4.1.
-/

public section

open WordRAM Filter Topology

namespace Arboricity.Cited

/-- **Lemma 2.5** (Minimum-cost flow, Section 2, citing [vdBCK+23, Theorem 1.1 and Lemma 4.1]).
There exist a deterministic program `Q₀`, a word-size constant `c₀`, and a time bound
`T₀ : Network → ℕ` such that `SolvesMinCostFlow Q₀ c₀ T₀` holds, and there is a nonnegative
function `ε : ℕ → ℝ` tending to `0` with
`(T₀ N : ℝ) ≤ (N.arcs.length : ℝ) * ((N.arcs.length : ℝ) + 2) ^ (ε N.arcs.length)` for every
network `N` (so `T₀ N = 0` when `N` has no arcs, and `T₀ N ≤ a · (a + 2)^{o(1)}` for `a` arcs). -/
theorem lemma_2_5 :
    ∃ (Q₀ : Program) (c₀ : ℕ) (T₀ : Network → ℕ),
      Q₀.IsDeterministic ∧
      SolvesMinCostFlow Q₀ c₀ T₀ ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ a, 0 ≤ ε a) ∧
        ∀ N : Network,
          (T₀ N : ℝ) ≤ (N.arcs.length : ℝ) * ((N.arcs.length : ℝ) + 2) ^ (ε N.arcs.length) := by
  obtain ⟨P_mcf, c_mcf, K_mcf, ε_mcf, hdet, hε_tendsto, hsolves⟩ :=
    MinCostFlow.Final.DryRun.theorem_1_1_proved
  have hc : 1 ≤ c_mcf := one_le_wordConst_of_minCostFlow hsolves
  let εp : ℕ → ℝ := fun a => max 0 (ε_mcf a)
  have hεp_nn : ∀ a, 0 ≤ εp a := fun a => le_max_left 0 (ε_mcf a)
  have hεp_tendsto : Tendsto εp atTop (𝓝 0) := by
    simpa [εp] using (tendsto_const_nhds (x := (0 : ℝ))).max hε_tendsto
  let C_lin : ℝ := linConst P_mcf K_mcf
  let C_main : ℝ := mainConst P_mcf c_mcf
  have hCl : 0 ≤ C_lin := linConst_nonneg P_mcf K_mcf
  have hCm : 0 ≤ C_main := mainConst_nonneg P_mcf c_mcf
  let B : ℝ := 3 * C_lin + 3 * C_main + 2
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  let T₀ : Network → ℕ := absorbedTimeBound C_lin C_main εp
  refine ⟨bridgeProgram P_mcf c_mcf, 3 * c_mcf + 4, T₀,
    bridgeProgram_isDeterministic hdet c_mcf, ?_,
    absorbedEps B εp, tendsto_absorbedEps B hεp_tendsto, absorbedEps_nonneg hB1 hεp_nn,
    absorbedTimeBound_le hCl hCm hεp_nn⟩
  intro N hfn ha hfeas hmax ω
  have hvalid : (toInstance N).IsValid := toInstance_isValid hfn
  have hrun : ∀ ω' : ℕ → Bool, ∃ out cost,
      RunsTo (wordSize c_mcf (toInstance N).encode) P_mcf (toInstance N).encode ω' out cost ∧
      cost ≤ ⌊MinCostFlow.timeBound K_mcf ε_mcf (toInstance N)⌋₊ ∧
      (toInstance N).IsCorrectAnswer out := by
    intro ω'
    obtain ⟨out, cost, hrt, hans, hcost⟩ := hsolves (toInstance N) hvalid ω'
    exact ⟨out, cost, hrt, Nat.le_floor hcost, hans⟩
  obtain ⟨out, cost, hrt, hcost, hf⟩ := bridgeProgram_runsTo hc hfeas hrun ω
  have hexpl := bridgeCost_le_explicit P_mcf c_mcf K_mcf ε_mcf hfn ha hmax
  dsimp only at hexpl
  have hcost_le : cost ≤ T₀ N := by
    refine hcost.trans ?_
    dsimp only [T₀, absorbedTimeBound]
    have ha0 : N.arcs.length ≠ 0 := by omega
    simp only [ha0, ↓reduceIte]
    exact Nat.cast_le.mp (hexpl.trans (Nat.le_ceil _))
  exact ⟨out, cost, hrt, hcost_le, hf⟩

end Arboricity.Cited
