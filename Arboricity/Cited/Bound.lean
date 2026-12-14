module

public import Arboricity.Cited.BridgeProg
public import MinCostFlow.Statement.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Running-time bounds for the minimum-cost flow bridge

This file turns the running-time bound of `MinCostFlow.MinCostFlowStatement` into explicit and
absorbed time bounds for `bridgeProgram P_mcf c_mcf` on the networks of `SolvesMinCostFlow`
(feasible flow networks with `a ≥ 1` arcs and `N.maxAbs ≤ (a + 1) ^ 2`):

* `one_le_wordConst_of_minCostFlow`: any word-size constant `c_mcf` witnessing
  `MinCostFlow.MinCostFlowStatement` satisfies `1 ≤ c_mcf`.
* `bridgeCost_le_explicit`: for a flow network `N` with `a ≥ 1` arcs and `N.maxAbs ≤ (a + 1) ^ 2`,
  `bridgeCost P_mcf c_mcf ⌊timeBound K_mcf ε_mcf (toInstance N)⌋₊ N + 2` is at most
  `linConst * (a + 1) + mainConst * (a + 2) ^ (1 + max 0 (ε_mcf a)) * log((a + 1) ^ 2 + 2) ^ 2`.
* `absorbedEps`, `tendsto_absorbedEps`, `absorbedTimeBound_le`: absorbing the constant and
  logarithmic factors into `a ^ o(1)` (as in the proof of Lemma 2.5, Section 2) gives a
  nonnegative function `ε₀ → 0` and `T₀ : Network → ℕ` such that
  `(T₀ N : ℝ) ≤ N.arcs.length * (N.arcs.length + 2) ^ (ε₀ N.arcs.length)` for every network `N`
  (in particular `T₀ N = 0` when `N.arcs.length = 0`).
-/

@[expose] public section

open WordRAM Filter Topology

namespace Arboricity.Cited

/-! ## Word-size constant is at least `1` -/

/-- Any program and word-size constant solving every valid `MinCostFlow.Instance` has `1 ≤ c`. -/
theorem one_le_wordConst_of_minCostFlow {P : Program} {c : ℕ} {K : ℝ} {ε : ℕ → ℝ}
    (h : ∀ I : MinCostFlow.Instance, I.IsValid → ∀ ω, ∃ out cost,
      RunsTo (wordSize c I.encode) P I.encode ω out cost ∧ I.IsCorrectAnswer out ∧
        (cost : ℝ) ≤ MinCostFlow.timeBound K ε I) : 1 ≤ c := by
  by_contra hc
  have hc0 : c = 0 := by omega
  subst hc0
  let I : MinCostFlow.Instance := ⟨0, [], []⟩
  have hval : I.IsValid := ⟨fun _ he => by simp [I] at he, rfl⟩
  obtain ⟨out, cost, hrt, -, -⟩ := h I hval (fun _ => false)
  obtain ⟨o, st', hrun, -⟩ := runsTo_iff_exists_runs.mp hrt
  obtain ⟨vs, _, _, _, _, heval, -, -, -, -, -⟩ := runs_call_iff.mp hrun
  simp only [evalArgs, Expr.eval, wordSize, zero_mul, pow_zero] at heval
  have hlen : 1 ≤ I.encode.length := by simp [I, MinCostFlow.Instance.encode]
  have hnotlt : ¬ I.encode.length < 1 := by omega
  simp [hnotlt] at heval

/-! ## Elementary real logarithm bounds -/

private theorem one_lt_log_sq_add_two (a : ℕ) :
    (1 : ℝ) < Real.log (((a : ℝ) + 1) ^ 2 + 2) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h3 : (3 : ℝ) ≤ ((a : ℝ) + 1) ^ 2 + 2 := by nlinarith
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlt : Real.exp 1 < ((a : ℝ) + 1) ^ 2 + 2 := lt_of_lt_of_le hexp h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (((a : ℝ) + 1) ^ 2 + 2) := Real.log_lt_log (Real.exp_pos 1) hlt

private theorem nat_log2_le_two_mul_real_log (m : ℕ) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    have : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) + 2 := by
      have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
      have h2 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2
      linarith
    have hlog : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 2) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
    nlinarith

private theorem nat_log2_mul_16_le (x : ℕ) :
    Nat.log 2 (16 * x) ≤ Nat.log 2 x + 4 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : 16 * x = x * 2 * 2 * 2 * 2 := by ring
    rw [h1, Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega)]

/-! ## Explicit bound on `bridgeCost` -/

/-- Linear coefficient in the explicit bound on `bridgeCost + 2`. -/
noncomputable def linConst (P_mcf : Program) (K_mcf : ℝ) : ℝ :=
  2300 + (runnerScale P_mcf : ℝ) * (2 * max 0 K_mcf + 24) + 602

/-- Almost-linear coefficient in the explicit bound on `bridgeCost + 2`. -/
noncomputable def mainConst (P_mcf : Program) (c_mcf : ℕ) : ℝ :=
  3840 + (runnerScale P_mcf : ℝ) * (1 + 21 * (c_mcf : ℝ))

theorem linConst_nonneg (P_mcf : Program) (K_mcf : ℝ) : 0 ≤ linConst P_mcf K_mcf := by
  unfold linConst
  have h1 : (0 : ℝ) ≤ runnerScale P_mcf := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ max 0 K_mcf := le_max_left _ _
  nlinarith

theorem mainConst_nonneg (P_mcf : Program) (c_mcf : ℕ) : 0 ≤ mainConst P_mcf c_mcf := by
  unfold mainConst
  positivity

/-- Explicit bound on the step count of `bridgeProgram P_mcf c_mcf` on any flow network `N` with
`a ≥ 1` arcs and `N.maxAbs ≤ (a + 1) ^ 2`. -/
theorem bridgeCost_le_explicit (P_mcf : Program) (c_mcf : ℕ) (K_mcf : ℝ) (ε_mcf : ℕ → ℝ)
    {N : Network} (hfn : N.IsFlowNetwork) (ha : 1 ≤ N.arcs.length)
    (hmax : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    let a := N.arcs.length
    let T_mcf := ⌊MinCostFlow.timeBound K_mcf ε_mcf (toInstance N)⌋₊
    ((bridgeCost P_mcf c_mcf T_mcf N + 2 : ℕ) : ℝ) ≤
      linConst P_mcf K_mcf * ((a : ℝ) + 1) +
        mainConst P_mcf c_mcf * ((a : ℝ) + 2) ^ (1 + max 0 (ε_mcf a)) *
          (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 := by
  intro a T_mcf
  set L : ℝ := Real.log (((a : ℝ) + 1) ^ 2 + 2)
  set εp : ℝ := max 0 (ε_mcf a)
  set P : ℝ := ((a : ℝ) + 2) ^ (1 + εp)
  set D : ℝ := (runnerScale P_mcf : ℝ)
  have hL1 : 1 ≤ L := (one_lt_log_sq_add_two a).le
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have hεp_nonneg : 0 ≤ εp := le_max_left 0 (ε_mcf a)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha2_ge : (1 : ℝ) ≤ (a : ℝ) + 2 := by linarith
  have hP_ge_a2 : (a : ℝ) + 2 ≤ P := by
    calc (a : ℝ) + 2 = ((a : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((a : ℝ) + 2) ^ (1 + εp) := Real.rpow_le_rpow_of_exponent_le ha2_ge (by linarith)
  have hP_ge_a : (a : ℝ) ≤ P := by linarith
  have hP_ge_1 : 1 ≤ P := by linarith
  have hD_nonneg : 0 ≤ D := Nat.cast_nonneg _
  -- 1. Bound `(toInstance N).bitLength`
  have hBL_nat := toInstance_bitLength_le_arcs_log hfn ha hmax
  have hlog_sq : (Nat.log 2 ((a + 1) ^ 2) : ℝ) ≤ 2 * L := by
    have h := nat_log2_le_two_mul_real_log ((a + 1) ^ 2)
    simpa [L] using h
  have hBL : ((toInstance N).bitLength : ℝ) ≤ 64 * P * L ^ 2 := by
    have h1 : ((toInstance N).bitLength : ℝ) ≤
        16 * (a : ℝ) * ((Nat.log 2 ((a + 1) ^ 2) : ℝ) + 2) := by
      exact_mod_cast hBL_nat
    have h2 : (Nat.log 2 ((a + 1) ^ 2) : ℝ) + 2 ≤ 4 * L := by linarith
    have h3 : 16 * (a : ℝ) * ((Nat.log 2 ((a + 1) ^ 2) : ℝ) + 2) ≤ 64 * (a : ℝ) * L := by
      nlinarith
    have h4 : (a : ℝ) * L ≤ P * L ^ 2 := by nlinarith
    linarith
  -- 2. Bound `(toInstance N).encode.length`
  have henc_nat := toInstance_encode_length_le_linear hfn ha hmax
  have henc : ((toInstance N).encode.length : ℝ) ≤ 23 * (a : ℝ) := by
    exact_mod_cast henc_nat
  -- 3. Bound `wordSize c_mcf (toInstance N).encode`
  have hws : (wordSize c_mcf (toInstance N).encode : ℝ) ≤ 21 * (c_mcf : ℝ) * P * L ^ 2 := by
    have hn : N.nodes ≤ 2 * a := nodes_le_two_mul_arcs hfn
    have hlen : N.encode.length = 2 + 5 * a + 2 * N.nodes := length_encode N
    have hfold : N.encode.foldr max 0 ≤ (a + 1) ^ 2 := foldr_max_encode_le hfn ha hmax
    have hM_le : N.encode.length + N.encode.foldr max 0 + 2 ≤ 16 * (a + 1) ^ 2 := by nlinarith
    have hlogM : Nat.log 2 (N.encode.length + N.encode.foldr max 0 + 2) ≤
        Nat.log 2 ((a + 1) ^ 2) + 4 :=
      (Nat.log_mono_right hM_le).trans (nat_log2_mul_16_le ((a + 1) ^ 2))
    have hws_nat : wordSize c_mcf (toInstance N).encode ≤
        3 * c_mcf * (Nat.log 2 ((a + 1) ^ 2) + 5) :=
      (wordSize_toInstance_le c_mcf N).trans (Nat.mul_le_mul_left _ (by omega))
    have h1 : (wordSize c_mcf (toInstance N).encode : ℝ) ≤
        3 * (c_mcf : ℝ) * ((Nat.log 2 ((a + 1) ^ 2) : ℝ) + 5) := by
      exact_mod_cast hws_nat
    have h2 : (Nat.log 2 ((a + 1) ^ 2) : ℝ) + 5 ≤ 7 * L := by linarith
    have hc_nonneg : (0 : ℝ) ≤ c_mcf := Nat.cast_nonneg _
    have h3 : 3 * (c_mcf : ℝ) * ((Nat.log 2 ((a + 1) ^ 2) : ℝ) + 5) ≤ 21 * (c_mcf : ℝ) * L := by
      nlinarith
    have h4 : L ≤ P * L ^ 2 := by nlinarith
    have h5 : 21 * (c_mcf : ℝ) * L ≤ 21 * (c_mcf : ℝ) * (P * L ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  -- 4. Bound `T_mcf`
  have hTmcf : (T_mcf : ℝ) ≤ 2 * max 0 K_mcf * (a : ℝ) + P * L ^ 2 := by
    have hrhs_nonneg : 0 ≤ 2 * max 0 K_mcf * (a : ℝ) + P * L ^ 2 := by
      have : 0 ≤ max 0 K_mcf := le_max_left _ _
      positivity
    have htb_le : MinCostFlow.timeBound K_mcf ε_mcf (toInstance N) ≤
        2 * max 0 K_mcf * (a : ℝ) + P * L ^ 2 := by
      unfold MinCostFlow.timeBound
      rw [toInstance_n, toInstance_m]
      have hn : (N.nodes : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast nodes_le_two_mul_arcs hfn
      have hKn : K_mcf * (N.nodes : ℝ) ≤ 2 * max 0 K_mcf * (a : ℝ) := by
        have h1 : K_mcf ≤ max 0 K_mcf := le_max_right _ _
        have h2 : (0 : ℝ) ≤ max 0 K_mcf := le_max_left _ _
        have h3 : (0 : ℝ) ≤ N.nodes := Nat.cast_nonneg _
        nlinarith
      have hpow : ((a : ℝ) + 2) ^ (1 + ε_mcf a) ≤ P :=
        Real.rpow_le_rpow_of_exponent_le ha2_ge (by linarith [le_max_right (0 : ℝ) (ε_mcf a)])
      have hcap_le : ((toInstance N).maxCapacity : ℝ) + 2 ≤ ((a : ℝ) + 1) ^ 2 + 2 := by
        have h1 : (toInstance N).maxCapacity ≤ (a + 1) ^ 2 :=
          (toInstance_maxCapacity_le N).trans hmax
        have h2 : ((toInstance N).maxCapacity : ℝ) ≤ (((a + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
        push_cast at h2
        linarith
      have hcost_le : ((toInstance N).maxCost : ℝ) + 2 ≤ ((a : ℝ) + 1) ^ 2 + 2 := by
        have h1 : (toInstance N).maxCost ≤ (a + 1) ^ 2 :=
          (toInstance_maxCost_le N).trans hmax
        have h2 : ((toInstance N).maxCost : ℝ) ≤ (((a + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
        push_cast at h2
        linarith
      have hlog_cap : Real.log (((toInstance N).maxCapacity : ℝ) + 2) ≤ L :=
        Real.log_le_log (by positivity) hcap_le
      have hlog_cost : Real.log (((toInstance N).maxCost : ℝ) + 2) ≤ L :=
        Real.log_le_log (by positivity) hcost_le
      have hlog_cap_nn : 0 ≤ Real.log (((toInstance N).maxCapacity : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg (toInstance N).maxCapacity : (0 : ℝ) ≤ _)])
      have hlog_cost_nn : 0 ≤ Real.log (((toInstance N).maxCost : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg (toInstance N).maxCost : (0 : ℝ) ≤ _)])
      have hprod_log :
          Real.log (((toInstance N).maxCapacity : ℝ) + 2) *
            Real.log (((toInstance N).maxCost : ℝ) + 2) ≤ L ^ 2 := by
        rw [sq]
        exact mul_le_mul hlog_cap hlog_cost hlog_cost_nn (by linarith)
      have hpow_nn : 0 ≤ ((a : ℝ) + 2) ^ (1 + ε_mcf a) := by positivity
      have hprod : ((a : ℝ) + 2) ^ (1 + ε_mcf a) *
          Real.log (((toInstance N).maxCapacity : ℝ) + 2) *
          Real.log (((toInstance N).maxCost : ℝ) + 2) ≤ P * L ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul hpow hprod_log (mul_nonneg hlog_cap_nn hlog_cost_nn) (by linarith)
      linarith
    rcases le_or_gt 0 (MinCostFlow.timeBound K_mcf ε_mcf (toInstance N)) with hnn | hneg
    · exact (Nat.floor_le hnn).trans htb_le
    · dsimp only [T_mcf]
      rw [Nat.floor_of_nonpos hneg.le, Nat.cast_zero]
      exact hrhs_nonneg
  -- 5. Combine all terms
  have hbc : ((bridgeCost P_mcf c_mcf T_mcf N + 2 : ℕ) : ℝ) =
      60 * ((toInstance N).bitLength : ℝ) + 100 * ((toInstance N).encode.length : ℝ) +
        D * ((T_mcf : ℝ) + ((toInstance N).encode.length : ℝ) +
          (wordSize c_mcf (toInstance N).encode : ℝ) + 1) + 602 := by
    unfold bridgeCost
    push_cast [D]
    ring
  rw [hbc]
  unfold linConst mainConst
  have hD_part :
      D * ((T_mcf : ℝ) + ((toInstance N).encode.length : ℝ) +
        (wordSize c_mcf (toInstance N).encode : ℝ) + 1) ≤
      D * ((2 * max 0 K_mcf + 24) * ((a : ℝ) + 1) + (1 + 21 * (c_mcf : ℝ)) * (P * L ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hD_nonneg
    have hK_nn : 0 ≤ max 0 K_mcf := le_max_left _ _
    nlinarith
  nlinarith

/-! ## Absorbing constants and logarithmic factors into `a ^ o(1)` -/

/-- The exponent `ε₀(a)` obtained by absorbing a multiplicative constant `B ≥ 1` and
`log((a + 1) ^ 2 + 2) ^ 2` into `(a + 2) ^ ε₀(a)`. -/
noncomputable def absorbedEps (B : ℝ) (εp : ℕ → ℝ) (a : ℕ) : ℝ :=
  εp a + (Real.log B + 2 * Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2))) /
    Real.log ((a : ℝ) + 2)

theorem absorbedEps_nonneg {B : ℝ} (hB : 1 ≤ B) {εp : ℕ → ℝ} (hε : ∀ a, 0 ≤ εp a) (a : ℕ) :
    0 ≤ absorbedEps B εp a := by
  unfold absorbedEps
  have h1 : 0 ≤ εp a := hε a
  have h2 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h3 : 0 ≤ Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2)) :=
    Real.log_nonneg (one_lt_log_sq_add_two a).le
  have h4 : 0 < Real.log ((a : ℝ) + 2) := by
    apply Real.log_pos
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have h5 : 0 ≤ (Real.log B + 2 * Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2))) /
      Real.log ((a : ℝ) + 2) := div_nonneg (by linarith) h4.le
  linarith

/-- `absorbedEps B εp a → 0` as `a → ∞` whenever `εp a → 0`. -/
theorem tendsto_absorbedEps (B : ℝ) {εp : ℕ → ℝ} (hε : Tendsto εp atTop (𝓝 0)) :
    Tendsto (absorbedEps B εp) atTop (𝓝 0) := by
  have hlog_nat : Tendsto (fun a : ℕ => Real.log ((a : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hconst_div : Tendsto (fun a : ℕ => Real.log B / Real.log ((a : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop hlog_nat)
  have hlog_div_self : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 (by norm_num)
    simpa [one_mul, add_zero] using h
  have hloglog :
      Tendsto (fun a : ℕ => Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2)) / Real.log ((a : ℝ) + 2))
        atTop (𝓝 0) := by
    have hupper :
        Tendsto (fun a : ℕ =>
          Real.log 2 / Real.log ((a : ℝ) + 2) +
            Real.log (Real.log ((a : ℝ) + 2)) / Real.log ((a : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.log 2) |>.div_atTop hlog_nat).add
        (hlog_div_self.comp hlog_nat)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with a
      have h1 : 0 ≤ Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2)) :=
        Real.log_nonneg (one_lt_log_sq_add_two a).le
      have h2 : 0 < Real.log ((a : ℝ) + 2) :=
        Real.log_pos (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
      exact div_nonneg h1 h2.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hlog_pos : 0 < Real.log ((a : ℝ) + 2) := Real.log_pos (by linarith)
      have hsq : ((a : ℝ) + 1) ^ 2 + 2 ≤ ((a : ℝ) + 2) ^ 2 := by nlinarith
      have hlog_le : Real.log (((a : ℝ) + 1) ^ 2 + 2) ≤ 2 * Real.log ((a : ℝ) + 2) := by
        calc Real.log (((a : ℝ) + 1) ^ 2 + 2)
            ≤ Real.log (((a : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log ((a : ℝ) + 2) := by rw [Real.log_pow]; norm_num
      have hll : Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ≤
          Real.log 2 + Real.log (Real.log ((a : ℝ) + 2)) := by
        calc Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2))
            ≤ Real.log (2 * Real.log ((a : ℝ) + 2)) :=
              Real.log_le_log (by linarith [one_lt_log_sq_add_two a]) hlog_le
          _ = Real.log 2 + Real.log (Real.log ((a : ℝ) + 2)) :=
              Real.log_mul (by norm_num) hlog_pos.ne'
      rw [← add_div]
      exact div_le_div_of_nonneg_right hll hlog_pos.le
  have hsum : Tendsto (fun a : ℕ =>
      εp a + (Real.log B / Real.log ((a : ℝ) + 2) +
        2 * (Real.log (Real.log (((a : ℝ) + 1) ^ 2 + 2)) / Real.log ((a : ℝ) + 2))))
      atTop (𝓝 0) := by
    simpa using hε.add (hconst_div.add (hloglog.const_mul 2))
  refine hsum.congr fun a => ?_
  unfold absorbedEps
  ring

/-- The natural-number time bound `T₀ N` as a function of `N.arcs.length` alone (`0` when
`N.arcs.length = 0`). -/
noncomputable def absorbedTimeBound (C_lin C_main : ℝ) (εp : ℕ → ℝ) (N : Network) : ℕ :=
  if N.arcs.length = 0 then 0
  else ⌈C_lin * ((N.arcs.length : ℝ) + 1) +
    C_main * ((N.arcs.length : ℝ) + 2) ^ (1 + εp N.arcs.length) *
      (Real.log (((N.arcs.length : ℝ) + 1) ^ 2 + 2)) ^ 2⌉₊

/-- Unconditional bound on `absorbedTimeBound` for every network `N`:
`(T₀ N : ℝ) ≤ N.arcs.length * (N.arcs.length + 2) ^ (absorbedEps B εp N.arcs.length)`. -/
theorem absorbedTimeBound_le {C_lin C_main : ℝ} (hCl : 0 ≤ C_lin) (hCm : 0 ≤ C_main)
    {εp : ℕ → ℝ} (hε : ∀ a, 0 ≤ εp a) (N : Network) :
    (absorbedTimeBound C_lin C_main εp N : ℝ) ≤
      (N.arcs.length : ℝ) *
        ((N.arcs.length : ℝ) + 2) ^ (absorbedEps (3 * C_lin + 3 * C_main + 2) εp N.arcs.length) := by
  set a := N.arcs.length
  set B := 3 * C_lin + 3 * C_main + 2
  by_cases ha0 : a = 0
  · simp [absorbedTimeBound, a, ha0]
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    set L : ℝ := Real.log (((a : ℝ) + 1) ^ 2 + 2)
    have hL1 : 1 < L := one_lt_log_sq_add_two a
    have hL_pos : 0 < L := by linarith
    have hB_pos : 0 < B := by dsimp only [B]; linarith
    have ha2_pos : 0 < (a : ℝ) + 2 := by linarith
    have hlog_a2_pos : 0 < Real.log ((a : ℝ) + 2) := Real.log_pos (by linarith)
    have hceil : (absorbedTimeBound C_lin C_main εp N : ℝ) ≤
        C_lin * ((a : ℝ) + 1) + C_main * ((a : ℝ) + 2) ^ (1 + εp a) * L ^ 2 + 1 := by
      unfold absorbedTimeBound
      simp only [show N.arcs.length ≠ 0 from ha0, ↓reduceIte]
      have hnn : 0 ≤ C_lin * ((a : ℝ) + 1) + C_main * ((a : ℝ) + 2) ^ (1 + εp a) * L ^ 2 := by
        positivity
      exact (Nat.ceil_lt_add_one hnn).le
    have hpow_split : ((a : ℝ) + 2) ^ (1 + εp a) = ((a : ℝ) + 2) * ((a : ℝ) + 2) ^ (εp a) := by
      rw [Real.rpow_add ha2_pos, Real.rpow_one]
    have hpow_ge1 : 1 ≤ ((a : ℝ) + 2) ^ (εp a) :=
      Real.one_le_rpow (by linarith) (hε a)
    have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
    have ha2_le_3a : (a : ℝ) + 2 ≤ 3 * (a : ℝ) := by linarith
    have ha1_le_3a : (a : ℝ) + 1 ≤ 3 * (a : ℝ) := by linarith
    have hstep1 :
        C_lin * ((a : ℝ) + 1) + C_main * ((a : ℝ) + 2) ^ (1 + εp a) * L ^ 2 + 1 ≤
          (a : ℝ) * (B * ((a : ℝ) + 2) ^ (εp a) * L ^ 2) := by
      rw [hpow_split]
      have hPL : 1 ≤ ((a : ℝ) + 2) ^ (εp a) * L ^ 2 := by nlinarith
      have h1 : C_lin * ((a : ℝ) + 1) ≤ (3 * C_lin) * (a : ℝ) * (((a : ℝ) + 2) ^ (εp a) * L ^ 2) := by
        have h1a : C_lin * ((a : ℝ) + 1) ≤ (3 * C_lin) * (a : ℝ) := by nlinarith
        nlinarith
      have h2 : C_main * (((a : ℝ) + 2) * ((a : ℝ) + 2) ^ (εp a)) * L ^ 2 ≤
          (3 * C_main) * (a : ℝ) * (((a : ℝ) + 2) ^ (εp a) * L ^ 2) := by
        have h2a : ((a : ℝ) + 2) * ((a : ℝ) + 2) ^ (εp a) * L ^ 2 ≤
            3 * (a : ℝ) * (((a : ℝ) + 2) ^ (εp a) * L ^ 2) := by
          have : 0 ≤ ((a : ℝ) + 2) ^ (εp a) * L ^ 2 := by positivity
          nlinarith
        nlinarith
      have h3 : (1 : ℝ) ≤ 2 * (a : ℝ) * (((a : ℝ) + 2) ^ (εp a) * L ^ 2) := by nlinarith
      dsimp only [B]
      linarith
    have hstep2 :
        B * ((a : ℝ) + 2) ^ (εp a) * L ^ 2 = ((a : ℝ) + 2) ^ (absorbedEps B εp a) := by
      unfold absorbedEps
      rw [Real.rpow_add ha2_pos]
      have hexp_eq :
          ((a : ℝ) + 2) ^ ((Real.log B + 2 * Real.log L) / Real.log ((a : ℝ) + 2)) = B * L ^ 2 := by
        rw [Real.rpow_def_of_pos ha2_pos]
        have hmul : Real.log ((a : ℝ) + 2) *
            ((Real.log B + 2 * Real.log L) / Real.log ((a : ℝ) + 2)) =
            Real.log B + 2 * Real.log L :=
          mul_div_cancel₀ _ hlog_a2_pos.ne'
        rw [hmul, Real.exp_add, Real.exp_log hB_pos,
          show (2 : ℝ) * Real.log L = Real.log (L ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      rw [hexp_eq]
      ring
    calc (absorbedTimeBound C_lin C_main εp N : ℝ)
        ≤ C_lin * ((a : ℝ) + 1) + C_main * ((a : ℝ) + 2) ^ (1 + εp a) * L ^ 2 + 1 := hceil
      _ ≤ (a : ℝ) * (B * ((a : ℝ) + 2) ^ (εp a) * L ^ 2) := hstep1
      _ = (a : ℝ) * ((a : ℝ) + 2) ^ (absorbedEps B εp a) := by rw [hstep2]

end Arboricity.Cited
