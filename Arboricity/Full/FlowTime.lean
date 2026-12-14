module

public import Arboricity.Full.Rounds
public import Arboricity.Statement.Flow
public import MinCostFlow.Statement.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 6.3: From flow arcs to running time, and Theorem 1's time bound

This file formalizes Lemma 6.3 of *Constructive Arboricity in Almost-Linear Time*
(Section 6.4) and the asymptotic arithmetic of Section 6.5
turning `O(m log⁴ m)` flow arcs, `O(m log⁴ m)` other work, and `O(n)` setup into the bound
`K · n + (m + 2)^{1 + ε'(m)}` (`ε' → 0`) of `ArboricityStatement` (`Arboricity/Statement/Main.lean`).

We work directly with the time bound shape `MinCostFlow.timeBound` of the `MinCostFlowAlmostLinear`
package (`K · n + (m + 2)^{1 + ε(m)} · log(U + 2) · log(C + 2)` with `ε → 0`) applied to flow
networks with `a ≥ 1` arcs, no isolated nodes (`n ≤ 2a`), and integer parameters bounded in absolute
value by `(a + 1)^2`.
-/

@[expose] public section

namespace Arboricity.Full

open Filter Topology

/-! ## Bridging `Arboricity.Network` and `MinCostFlow.timeBound` -/

/-- A flow network has no isolated nodes, so `N.nodes ≤ 2 * N.arcs.length`. -/
lemma network_nodes_le_two_mul_arcs {N : Network} (hN : N.IsFlowNetwork) :
    N.nodes ≤ 2 * N.arcs.length := by
  have hsub : Finset.range N.nodes ⊆
      (N.arcs.map Arc.tail).toFinset ∪ (N.arcs.map Arc.head).toFinset := by
    intro v hv
    obtain ⟨a, ha, htail | hhead⟩ := hN.2 v (Finset.mem_range.mp hv)
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, htail⟩))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, hhead⟩))
  calc N.nodes = (Finset.range N.nodes).card := (Finset.card_range N.nodes).symm
    _ ≤ ((N.arcs.map Arc.tail).toFinset ∪ (N.arcs.map Arc.head).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ (N.arcs.map Arc.tail).toFinset.card + (N.arcs.map Arc.head).toFinset.card :=
        Finset.card_union_le _ _
    _ ≤ (N.arcs.map Arc.tail).length + (N.arcs.map Arc.head).length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ = 2 * N.arcs.length := by simp [two_mul]

/-- Worst-case `MinCostFlow.timeBound K ε I` on a network with `a` arcs, at most `2a` nodes, and
capacities/costs at most `(a + 1)^2`. -/
noncomputable def networkTimeBound (K : ℝ) (ε : ℕ → ℝ) (a : ℕ) : ℝ :=
  max K 0 * (2 * (a : ℝ)) +
    ((a : ℝ) + 2) ^ (1 + ε a) * (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2

/-- General per-network time bound `C_lin * a + C_flow * networkTimeBound K ε a`, accommodating
both raw `MinCostFlow.timeBound` and `D * (T N + a)` with wrapper overhead. -/
noncomputable def scaledNetworkTime (C_lin C_flow K : ℝ) (ε : ℕ → ℝ) (a : ℕ) : ℝ :=
  C_lin * (a : ℝ) + C_flow * networkTimeBound K ε a

/-- Per-arc time `scaledNetworkTime C_lin C_flow K ε a / a` (or `0` when `a = 0`). -/
noncomputable def perArcTime (C_lin C_flow K : ℝ) (ε : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 0 else scaledNetworkTime C_lin C_flow K ε a / (a : ℝ)

lemma networkTimeBound_nonneg (K : ℝ) (ε : ℕ → ℝ) (a : ℕ) :
    0 ≤ networkTimeBound K ε a := by
  unfold networkTimeBound
  have h1 : 0 ≤ max K 0 * (2 * (a : ℝ)) := by positivity
  have h2 : 0 ≤ ((a : ℝ) + 2) ^ (1 + ε a) := by positivity
  have h3 : 0 ≤ (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 := sq_nonneg _
  linarith [mul_nonneg h2 h3]

lemma scaledNetworkTime_nonneg {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K : ℝ) (ε : ℕ → ℝ) (a : ℕ) : 0 ≤ scaledNetworkTime C_lin C_flow K ε a := by
  unfold scaledNetworkTime
  exact add_nonneg (by positivity) (mul_nonneg hflow (networkTimeBound_nonneg K ε a))

lemma perArcTime_nonneg {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K : ℝ) (ε : ℕ → ℝ) (a : ℕ) : 0 ≤ perArcTime C_lin C_flow K ε a := by
  unfold perArcTime
  split_ifs
  · exact le_rfl
  · exact div_nonneg (scaledNetworkTime_nonneg hlin hflow K ε a) (Nat.cast_nonneg a)

/-- `MinCostFlow.timeBound K ε I` is bounded by `networkTimeBound K ε a` whenever `I` has `a`
edges, at most `2a` vertices, and `maxCapacity, maxCost ≤ (a + 1)^2`. -/
lemma minCostFlow_timeBound_le_networkTimeBound (K : ℝ) (ε : ℕ → ℝ) (I : MinCostFlow.Instance)
    (a : ℕ) (hn : I.n ≤ 2 * a) (hm : I.m = a)
    (hcap : I.maxCapacity ≤ (a + 1) ^ 2) (hcost : I.maxCost ≤ (a + 1) ^ 2) :
    MinCostFlow.timeBound K ε I ≤ networkTimeBound K ε a := by
  unfold MinCostFlow.timeBound networkTimeBound
  rw [hm]
  have hlin : K * (I.n : ℝ) ≤ max K 0 * (2 * (a : ℝ)) := by
    have hnR : (I.n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hn
    calc K * (I.n : ℝ) ≤ max K 0 * (I.n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left K 0) (Nat.cast_nonneg I.n)
      _ ≤ max K 0 * (2 * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left hnR (le_max_right K 0)
  have hcapR : (I.maxCapacity : ℝ) + 2 ≤ ((a : ℝ) + 1) ^ 2 + 2 := by
    have : (I.maxCapacity : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := by exact_mod_cast hcap
    linarith
  have hcostR : (I.maxCost : ℝ) + 2 ≤ ((a : ℝ) + 1) ^ 2 + 2 := by
    have : (I.maxCost : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := by exact_mod_cast hcost
    linarith
  have hlog_cap : Real.log ((I.maxCapacity : ℝ) + 2) ≤ Real.log (((a : ℝ) + 1) ^ 2 + 2) :=
    Real.log_le_log (by positivity) hcapR
  have hlog_cost : Real.log ((I.maxCost : ℝ) + 2) ≤ Real.log (((a : ℝ) + 1) ^ 2 + 2) :=
    Real.log_le_log (by positivity) hcostR
  have hlog_cap_nn : 0 ≤ Real.log ((I.maxCapacity : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) I.maxCapacity])
  have hlog_cost_nn : 0 ≤ Real.log ((I.maxCost : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) I.maxCost])
  have hlog_prod : Real.log ((I.maxCapacity : ℝ) + 2) * Real.log ((I.maxCost : ℝ) + 2) ≤
      (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 := by
    rw [sq]
    exact mul_le_mul hlog_cap hlog_cost hlog_cost_nn (le_trans hlog_cap_nn hlog_cap)
  have hpow_nn : 0 ≤ ((a : ℝ) + 2) ^ (1 + ε a) := by positivity
  have hterm2 : ((a : ℝ) + 2) ^ (1 + ε a) * Real.log ((I.maxCapacity : ℝ) + 2) *
      Real.log ((I.maxCost : ℝ) + 2) ≤
      ((a : ℝ) + 2) ^ (1 + ε a) * (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog_prod hpow_nn
  linarith

/-! ## Converting `∀ η > 0, eventually ≤ (x + 2)^{1 + η}` into an explicit `ε → 0` -/

/-- If `g x ≤ (x + 2)^{1 + η}` eventually for every `η > 0`, then there is a single function
`ε' : ℕ → ℝ` tending to `0` such that `g x ≤ (x + 2)^{1 + ε' x}` for every `x : ℕ`. -/
lemma exists_tendsto_zero_of_eventually_pow (g : ℕ → ℝ)
    (hg : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, g x ≤ ((x : ℝ) + 2) ^ (1 + η)) :
    ∃ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) ∧ ∀ x : ℕ, g x ≤ ((x : ℝ) + 2) ^ (1 + ε' x) := by
  let ε' : ℕ → ℝ := fun x => max 0 (Real.log (max 1 (g x)) / Real.log ((x : ℝ) + 2) - 1)
  refine ⟨ε', ?_, fun x => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    have hev := hg (η / 2) (by linarith)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnn : 0 ≤ ε' x := le_max_left _ _
    rw [abs_of_nonneg hnn]
    have hlog_pos : 0 < Real.log ((x : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) x])
    have hbase1 : (1 : ℝ) ≤ (x : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) x]
    have hpow1 : (1 : ℝ) ≤ ((x : ℝ) + 2) ^ (1 + η / 2) :=
      Real.one_le_rpow hbase1 (by linarith)
    have hmax_le : max 1 (g x) ≤ ((x : ℝ) + 2) ^ (1 + η / 2) := max_le hpow1 (hN x hx)
    have hlog_le : Real.log (max 1 (g x)) ≤ (1 + η / 2) * Real.log ((x : ℝ) + 2) := by
      calc Real.log (max 1 (g x))
          ≤ Real.log (((x : ℝ) + 2) ^ (1 + η / 2)) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
        _ = (1 + η / 2) * Real.log ((x : ℝ) + 2) := Real.log_rpow (by positivity) _
    have hdiv_le : Real.log (max 1 (g x)) / Real.log ((x : ℝ) + 2) - 1 ≤ η / 2 := by
      have : Real.log (max 1 (g x)) / Real.log ((x : ℝ) + 2) ≤ 1 + η / 2 :=
        (div_le_iff₀ hlog_pos).mpr hlog_le
      linarith
    have hε_le : ε' x ≤ η / 2 := max_le (by linarith) hdiv_le
    linarith
  · have hpos : (0 : ℝ) < (x : ℝ) + 2 := by positivity
    have hlog_pos : 0 < Real.log ((x : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) x])
    have h1_plus : Real.log (max 1 (g x)) / Real.log ((x : ℝ) + 2) ≤ 1 + ε' x := by
      have := le_max_right 0 (Real.log (max 1 (g x)) / Real.log ((x : ℝ) + 2) - 1)
      dsimp only [ε']
      linarith
    have hmul : Real.log (max 1 (g x)) ≤ (1 + ε' x) * Real.log ((x : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_right h1_plus (le_of_lt hlog_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hlog_pos)] at this
    calc g x ≤ max 1 (g x) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (g x))) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
      _ ≤ Real.exp ((1 + ε' x) * Real.log ((x : ℝ) + 2)) := Real.exp_le_exp.mpr hmul
      _ = Real.exp (Real.log ((x : ℝ) + 2) * (1 + ε' x)) := by ring_nf
      _ = ((x : ℝ) + 2) ^ (1 + ε' x) := (Real.rpow_def_of_pos hpos _).symm

/-! ## Elementary asymptotic lemmas on `Real.log` and `Real.rpow` -/

/-- For any `C ≥ 0`, `p ≥ 0`, and `η > 0`, eventually `C * (Real.log x)^p ≤ x^η`. -/
lemma const_mul_log_rpow_eventually_le {C p η : ℝ} (hp : 0 ≤ p) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, C * (Real.log (x : ℝ)) ^ p ≤ (x : ℝ) ^ η := by
  by_cases hp0 : p = 0
  · subst hp0
    have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ η) atTop atTop :=
      (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop C] with x hx
    simpa using hx
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have h1 : ∀ᶠ y : ℝ in atTop, Real.log y ≤ y ^ (η / (2 * p)) := by
      have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < η / (2 * p) by positivity)).bound
        zero_lt_one
      filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy1
      rw [Real.norm_of_nonneg (Real.log_nonneg hy1),
        Real.norm_of_nonneg (by positivity), one_mul] at hy
      exact hy
    have h2 : ∀ᶠ x : ℕ in atTop, C ≤ (x : ℝ) ^ (η / 2) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop C
    have h1N : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ≤ (x : ℝ) ^ (η / (2 * p)) :=
      tendsto_natCast_atTop_atTop.eventually h1
    filter_upwards [h1N, h2, Filter.eventually_ge_atTop 2] with x hx1 hx2 hxge2
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    have hpow : (Real.log (x : ℝ)) ^ p ≤ (x : ℝ) ^ (η / 2) := by
      calc (Real.log (x : ℝ)) ^ p
          ≤ ((x : ℝ) ^ (η / (2 * p))) ^ p := Real.rpow_le_rpow hlog_nn hx1 hp
        _ = (x : ℝ) ^ (η / (2 * p) * p) := (Real.rpow_mul (le_of_lt hxpos) _ _).symm
        _ = (x : ℝ) ^ (η / 2) := by congr 1; field_simp [ne_of_gt hp_pos]
    calc C * (Real.log (x : ℝ)) ^ p
        ≤ (x : ℝ) ^ (η / 2) * (x : ℝ) ^ (η / 2) :=
          mul_le_mul hx2 hpow (by positivity) (by positivity)
      _ = (x : ℝ) ^ (η / 2 + η / 2) := (Real.rpow_add hxpos _ _).symm
      _ = (x : ℝ) ^ η := by congr 1; ring

/-- The per-arc time `perArcTime C_lin C_flow K ε a` is `a^{o(1)}`: for every `η > 0`,
eventually `perArcTime C_lin C_flow K ε a ≤ a^η`. -/
lemma perArcTime_eventually_le_rpow {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℕ in atTop, perArcTime C_lin C_flow K ε a ≤ (a : ℝ) ^ η := by
  have hε_small : ∀ᶠ a : ℕ in atTop, ε a ≤ min 1 (η / 3) := by
    have hpos : 0 < min 1 (η / 3) := lt_min one_pos (by linarith)
    have hmem := (Metric.tendsto_atTop.mp hε) (min 1 (η / 3)) hpos
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hmem
    refine ⟨N, fun a ha => ?_⟩
    have h := hN a ha
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h)
  have hlog : ∀ᶠ a : ℕ in atTop,
      (C_lin + 2 * C_flow * max K 0 + 64 * C_flow) * (Real.log (a : ℝ)) ^ (2 : ℝ) ≤
        (a : ℝ) ^ (2 * η / 3) :=
    const_mul_log_rpow_eventually_le (by norm_num) (by linarith)
  have hlog1 : ∀ᶠ a : ℕ in atTop, (1 : ℝ) ≤ Real.log (a : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hε_small, hlog, hlog1, Filter.eventually_ge_atTop 4] with a hεa hloga hlog_ge1 ha4
  have ha_ne : a ≠ 0 := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hε_le1 : ε a ≤ 1 := le_trans hεa (min_le_left _ _)
  have hε_leη : ε a ≤ η / 3 := le_trans hεa (min_le_right _ _)
  -- Bound `(a + 2)^(1 + ε a) / a ≤ 4 * a^(η / 3)`.
  have hpow_div : ((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ) ≤ 4 * (a : ℝ) ^ (η / 3) := by
    have ha2 : (a : ℝ) + 2 ≤ 2 * (a : ℝ) := by
      have ha4R : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
      linarith
    by_cases h1ε : 0 ≤ 1 + ε a
    · have hstep1 : ((a : ℝ) + 2) ^ (1 + ε a) ≤ (2 * (a : ℝ)) ^ (1 + ε a) :=
        Real.rpow_le_rpow (by positivity) ha2 h1ε
      rw [Real.mul_rpow (by norm_num) (le_of_lt ha_pos)] at hstep1
      have h2pow : (2 : ℝ) ^ (1 + ε a) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + ε a) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hapow : (a : ℝ) ^ (1 + ε a) / (a : ℝ) = (a : ℝ) ^ (ε a) := by
        rw [Real.rpow_add ha_pos, Real.rpow_one, mul_div_cancel_left₀ _ (ne_of_gt ha_pos)]
      have haε : (a : ℝ) ^ (ε a) ≤ (a : ℝ) ^ (η / 3) :=
        Real.rpow_le_rpow_of_exponent_le ha1 hε_leη
      calc ((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ)
          ≤ (2 : ℝ) ^ (1 + ε a) * (a : ℝ) ^ (1 + ε a) / (a : ℝ) :=
            div_le_div_of_nonneg_right hstep1 (le_of_lt ha_pos)
        _ = (2 : ℝ) ^ (1 + ε a) * ((a : ℝ) ^ (1 + ε a) / (a : ℝ)) := by ring
        _ = (2 : ℝ) ^ (1 + ε a) * (a : ℝ) ^ (ε a) := by rw [hapow]
        _ ≤ 4 * (a : ℝ) ^ (η / 3) :=
            mul_le_mul h2pow haε (by positivity) (by norm_num)
    · push Not at h1ε
      have hle1 : ((a : ℝ) + 2) ^ (1 + ε a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (le_of_lt h1ε)
      have hdiv1 : ((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (le_trans hle1 ha1) (le_of_lt ha_pos)
      have hge1 : (1 : ℝ) ≤ 4 * (a : ℝ) ^ (η / 3) := by
        have := Real.one_le_rpow ha1 (show (0 : ℝ) ≤ η / 3 by linarith)
        linarith
      exact le_trans hdiv1 hge1
  -- Bound `(Real.log ((a + 1)^2 + 2))^2 ≤ 16 * (Real.log a)^2`.
  have hlog_sq : (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 ≤ 16 * (Real.log (a : ℝ)) ^ 2 := by
    have ha4R : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
    have hpoly : ((a : ℝ) + 1) ^ 2 + 2 ≤ (a : ℝ) ^ (4 : ℕ) := by
      have ha2 : (a : ℝ) ^ 2 ≥ 16 := by nlinarith
      nlinarith
    have hlog1 : Real.log (((a : ℝ) + 1) ^ 2 + 2) ≤ 4 * Real.log (a : ℝ) := by
      calc Real.log (((a : ℝ) + 1) ^ 2 + 2)
          ≤ Real.log ((a : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by positivity) hpoly
        _ = 4 * Real.log (a : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (((a : ℝ) + 1) ^ 2 + 2) :=
      Real.log_nonneg (by nlinarith)
    calc (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2
        ≤ (4 * Real.log (a : ℝ)) ^ 2 := sq_le_sq' (by linarith) hlog1
      _ = 16 * (Real.log (a : ℝ)) ^ 2 := by ring
  -- Combine all terms.
  unfold perArcTime scaledNetworkTime networkTimeBound
  simp only [ha_ne, ↓reduceIte]
  have hsplit : (C_lin * (a : ℝ) + C_flow * (max K 0 * (2 * (a : ℝ)) +
      ((a : ℝ) + 2) ^ (1 + ε a) * (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2)) / (a : ℝ) =
      (C_lin + 2 * C_flow * max K 0) +
        C_flow * (((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ)) * (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 := by
    field_simp [ne_of_gt ha_pos]
    ring
  rw [hsplit]
  have h1le_prod : (1 : ℝ) ≤ (a : ℝ) ^ (η / 3) * (Real.log (a : ℝ)) ^ 2 := by
    have h1 := Real.one_le_rpow ha1 (show (0 : ℝ) ≤ η / 3 by linarith)
    have h2 : (1 : ℝ) ≤ (Real.log (a : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hconst_part : C_lin + 2 * C_flow * max K 0 ≤
      (C_lin + 2 * C_flow * max K 0) * ((a : ℝ) ^ (η / 3) * (Real.log (a : ℝ)) ^ 2) := by
    have hnn : 0 ≤ C_lin + 2 * C_flow * max K 0 := by positivity
    nlinarith
  have hflow_part : C_flow * (((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ)) *
      (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 ≤
      64 * C_flow * ((a : ℝ) ^ (η / 3) * (Real.log (a : ℝ)) ^ 2) := by
    have hmul := mul_le_mul hpow_div hlog_sq (sq_nonneg _) (by positivity)
    calc C_flow * (((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ)) *
          (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2
        = C_flow * ((((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ)) *
            (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2) := by ring
      _ ≤ C_flow * (4 * (a : ℝ) ^ (η / 3) * (16 * (Real.log (a : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul hflow
      _ = 64 * C_flow * ((a : ℝ) ^ (η / 3) * (Real.log (a : ℝ)) ^ 2) := by ring
  have hlog2_eq : (Real.log (a : ℝ)) ^ (2 : ℝ) = (Real.log (a : ℝ)) ^ 2 := Real.rpow_two _
  rw [hlog2_eq] at hloga
  calc (C_lin + 2 * C_flow * max K 0) +
        C_flow * (((a : ℝ) + 2) ^ (1 + ε a) / (a : ℝ)) * (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2
      ≤ (C_lin + 2 * C_flow * max K 0 + 64 * C_flow) * (Real.log (a : ℝ)) ^ 2 * (a : ℝ) ^ (η / 3) := by
        linarith
    _ ≤ (a : ℝ) ^ (2 * η / 3) * (a : ℝ) ^ (η / 3) :=
        mul_le_mul_of_nonneg_right hloga (by positivity)
    _ = (a : ℝ) ^ (2 * η / 3 + η / 3) := (Real.rpow_add ha_pos _ _).symm
    _ = (a : ℝ) ^ η := by congr 1; ring

/-! ## Lemma 6.3: Abstract per-arc argument (following Section 6.4) -/

/-- Worst-case per-arc time `max_{1 ≤ a ≤ A} f(a)` (with `0` if `A = 0`). -/
noncomputable def maxPerArc (f : ℕ → ℝ) (A : ℕ) : ℝ :=
  (Finset.Icc 1 A).fold max 0 f

private lemma maxPerArc_nonneg (f : ℕ → ℝ) (A : ℕ) : 0 ≤ maxPerArc f A := by
  unfold maxPerArc
  induction Finset.Icc 1 A using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx]
    exact le_trans ih (le_max_right _ _)

private lemma le_maxPerArc {f : ℕ → ℝ} {a A : ℕ} (h1 : 1 ≤ a) (hA : a ≤ A) :
    f a ≤ maxPerArc f A := by
  unfold maxPerArc
  have hmem : a ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨h1, hA⟩
  generalize hs : Finset.Icc 1 A = s at hmem ⊢
  clear hs h1 hA
  induction s using Finset.induction_on with
  | empty => exact absurd hmem (Finset.notMem_empty _)
  | @insert x t hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp hmem with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma maxPerArc_le_of_forall {f : ℕ → ℝ} {A : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ Finset.Icc 1 A, f a ≤ B) : maxPerArc f A ≤ B := by
  unfold maxPerArc
  generalize hs : Finset.Icc 1 A = s at h ⊢
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert x t hx ih =>
    rw [Finset.fold_insert hx]
    exact max_le (h x (Finset.mem_insert_self x t))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

private lemma maxPerArc_mono (f : ℕ → ℝ) {A₁ A₂ : ℕ} (h : A₁ ≤ A₂) :
    maxPerArc f A₁ ≤ maxPerArc f A₂ :=
  maxPerArc_le_of_forall (maxPerArc_nonneg f A₂) fun _ ha =>
    le_maxPerArc (Finset.mem_Icc.mp ha).1 (le_trans (Finset.mem_Icc.mp ha).2 h)

private lemma list_sum_mul_le_sum_mul_maxPerArc (f : ℕ → ℝ) (L : List ℕ)
    (hpos : ∀ a ∈ L, 1 ≤ a) :
    (L.map fun a : ℕ => (a : ℝ) * f a).sum ≤ (L.sum : ℝ) * maxPerArc f L.sum := by
  have hle_all : ∀ a ∈ L, (a : ℝ) * f a ≤ (a : ℝ) * maxPerArc f L.sum := by
    intro a ha
    have ha1 := hpos a ha
    have haS : a ≤ L.sum := List.le_sum_of_mem ha
    exact mul_le_mul_of_nonneg_left (le_maxPerArc ha1 haS) (Nat.cast_nonneg a)
  have hsum_le : ∀ (M : List ℕ) (B : ℝ), (∀ a ∈ M, (a : ℝ) * f a ≤ (a : ℝ) * B) →
      (M.map fun a : ℕ => (a : ℝ) * f a).sum ≤ (M.sum : ℝ) * B := by
    intro M B hB
    induction M with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      exact add_le_add (hB x (by simp)) (ih fun a ha => hB a (by simp [ha]))
  exact hsum_le L (maxPerArc f L.sum) hle_all

/-- Core inequality of Lemma 6.3 (Section 6.4): for every `η > 0`, there is
a finite constant `C_η ≥ 0` such that `A * maxPerArc f A ≤ A * max C_η (A^η)` for all `A ≥ 1`. -/
private lemma mul_maxPerArc_le_max {f : ℕ → ℝ}
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ a : ℕ in atTop, f a ≤ (a : ℝ) ^ η) {η : ℝ} (hη : 0 < η) :
    ∃ C_η : ℝ, 0 ≤ C_η ∧ ∀ A : ℕ, 1 ≤ A →
      (A : ℝ) * maxPerArc f A ≤ (A : ℝ) * max C_η ((A : ℝ) ^ η) := by
  have hev := hf η hη
  rw [Filter.eventually_atTop] at hev
  obtain ⟨a₀, ha₀⟩ := hev
  let C_η : ℝ := (Finset.Ico 1 a₀).fold max 0 f
  have hC_nn : 0 ≤ C_η := by
    dsimp only [C_η]
    induction Finset.Ico 1 a₀ using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih => rw [Finset.fold_insert hx]; exact le_trans ih (le_max_right _ _)
  have hle_C : ∀ a, 1 ≤ a → a < a₀ → f a ≤ C_η := by
    intro a h1 hlt
    have hmem : a ∈ Finset.Ico 1 a₀ := Finset.mem_Ico.mpr ⟨h1, hlt⟩
    dsimp only [C_η]
    generalize hs : Finset.Ico 1 a₀ = s at hmem ⊢
    clear hs h1 hlt
    induction s using Finset.induction_on with
    | empty => exact absurd hmem (Finset.notMem_empty _)
    | @insert x t hx ih =>
      rw [Finset.fold_insert hx]
      rcases Finset.mem_insert.mp hmem with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih ht) (le_max_right _ _)
  refine ⟨C_η, hC_nn, fun A hA => ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg A)
  refine maxPerArc_le_of_forall (le_trans hC_nn (le_max_left _ _)) fun a ha => ?_
  have ⟨ha1, haA⟩ := Finset.mem_Icc.mp ha
  by_cases hlt : a < a₀
  · exact le_trans (hle_C a ha1 hlt) (le_max_left _ _)
  · have hge : a₀ ≤ a := Nat.le_of_not_lt hlt
    calc f a ≤ (a : ℝ) ^ η := ha₀ a hge
      _ ≤ (A : ℝ) ^ η := Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast haA) (le_of_lt hη)
      _ ≤ max C_η ((A : ℝ) ^ η) := le_max_right _ _

/-- **Lemma 6.3, Part 1** (abstract form): summing `a * f(a)` over any list of positive arc counts
with sum `A` gives at most `(A + 2)^{1 + ε₁(A)}` with `ε₁ → 0` (and `0` when the list is empty). -/
lemma lemma_6_3_part1_abstract {f : ℕ → ℝ}
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ a : ℕ in atTop, f a ≤ (a : ℝ) ^ η) :
    ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ L : List ℕ, (∀ a ∈ L, 1 ≤ a) →
        (L = [] → (L.map fun a : ℕ => (a : ℝ) * f a).sum = 0) ∧
        (L.map fun a : ℕ => (a : ℝ) * f a).sum ≤ ((L.sum : ℝ) + 2) ^ (1 + ε₁ L.sum) := by
  have hev : ∀ η : ℝ, 0 < η → ∀ᶠ A : ℕ in atTop, (A : ℝ) * maxPerArc f A ≤ ((A : ℝ) + 2) ^ (1 + η) := by
    intro η hη
    obtain ⟨C_η, _, hmax⟩ := mul_maxPerArc_le_max hf hη
    have hgrow : ∀ᶠ A : ℕ in atTop, C_η ≤ (A : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C_η
    filter_upwards [hgrow, Filter.eventually_ge_atTop 1] with A hCA hA1
    have hApos : (0 : ℝ) < (A : ℝ) := by positivity
    calc (A : ℝ) * maxPerArc f A
        ≤ (A : ℝ) * max C_η ((A : ℝ) ^ η) := hmax A hA1
      _ = (A : ℝ) * (A : ℝ) ^ η := by rw [max_eq_right hCA]
      _ = (A : ℝ) ^ (1 + η) := by rw [Real.rpow_add hApos, Real.rpow_one]
      _ ≤ ((A : ℝ) + 2) ^ (1 + η) :=
          Real.rpow_le_rpow (le_of_lt hApos) (by linarith) (by linarith)
  obtain ⟨ε₁, hε₁_tend, hε₁_le⟩ := exists_tendsto_zero_of_eventually_pow (fun A => (A : ℝ) * maxPerArc f A) hev
  exact ⟨ε₁, hε₁_tend, fun L hpos => ⟨fun hnil => by simp [hnil],
    le_trans (list_sum_mul_le_sum_mul_maxPerArc f L hpos) (hε₁_le L.sum)⟩⟩

private lemma lg_le_log_div_log2 {m : ℕ} (hm : 2 ≤ m) :
    (lg m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
  have hlog_pos : 1 ≤ Nat.log 2 m := by
    have h1 : Nat.log 2 2 ≤ Nat.log 2 m := Nat.log_mono_right hm
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  have hlg_eq : lg m = Nat.log 2 m := max_eq_right hlog_pos
  rw [hlg_eq]
  have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  calc (Nat.log 2 m : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ (Nat.log 2 m)) := (Real.log_pow 2 (Nat.log 2 m)).symm
    _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hpow

/-- **Lemma 6.3, Part 2** (abstract form): if `L.sum ≤ C_arc * m * (lg m)^c`, then the total flow
time is at most `(m + 2)^{1 + ε₂(m)}` with `ε₂ → 0`. -/
lemma lemma_6_3_part2_abstract {f : ℕ → ℝ}
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ a : ℕ in atTop, f a ≤ (a : ℝ) ^ η) (C_arc c : ℕ) :
    ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ (m : ℕ) (L : List ℕ), (∀ a ∈ L, 1 ≤ a) → L.sum ≤ C_arc * m * lg m ^ c →
        (L.map fun a : ℕ => (a : ℝ) * f a).sum ≤ ((m : ℝ) + 2) ^ (1 + ε₂ m) := by
  let g : ℕ → ℝ := fun m =>
    ((C_arc * m * lg m ^ c : ℕ) : ℝ) * maxPerArc f (C_arc * m * lg m ^ c)
  have hev : ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, g m ≤ ((m : ℝ) + 2) ^ (1 + η) := by
    intro η hη
    by_cases hC0 : C_arc = 0
    · filter_upwards [Filter.eventually_ge_atTop 1] with m _
      simp only [g, hC0, zero_mul, Nat.cast_zero]
      positivity
    · have hCpos : 1 ≤ C_arc := by omega
      obtain ⟨C_half, hChalf_nn, hmax⟩ := mul_maxPerArc_le_max hf (show (0 : ℝ) < η / 2 by linarith)
      let K_fac : ℝ := (C_half + 1) * ((C_arc : ℝ) / (Real.log 2) ^ c) ^ (1 + η / 2)
      have hlog_ev := const_mul_log_rpow_eventually_le (C := K_fac)
        (show (0 : ℝ) ≤ (c : ℝ) * (1 + η / 2) by positivity) (show (0 : ℝ) < η / 2 by linarith)
      filter_upwards [hlog_ev, Filter.eventually_ge_atTop 2] with m hm_log hm2
      set A := C_arc * m * lg m ^ c
      have hA1 : 1 ≤ A := by
        have hlg1 : 1 ≤ lg m ^ c := Nat.one_le_pow c (lg m) (lg_pos m)
        calc 1 = 1 * 1 * 1 := by ring
          _ ≤ C_arc * m * lg m ^ c :=
              Nat.mul_le_mul (Nat.mul_le_mul hCpos (by omega)) hlg1
      have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      have hA_rpow1 : (1 : ℝ) ≤ (A : ℝ) ^ (η / 2) := Real.one_le_rpow hA_ge1 (by linarith)
      have hmax_le : max C_half ((A : ℝ) ^ (η / 2)) ≤ (C_half + 1) * (A : ℝ) ^ (η / 2) := by
        refine max_le ?_ ?_
        · nlinarith
        · nlinarith
      have hstep1 : g m ≤ (C_half + 1) * (A : ℝ) ^ (1 + η / 2) := by
        calc g m = (A : ℝ) * maxPerArc f A := rfl
          _ ≤ (A : ℝ) * max C_half ((A : ℝ) ^ (η / 2)) := hmax A hA1
          _ ≤ (A : ℝ) * ((C_half + 1) * (A : ℝ) ^ (η / 2)) :=
              mul_le_mul_of_nonneg_left hmax_le (le_of_lt hA_pos)
          _ = (C_half + 1) * ((A : ℝ) * (A : ℝ) ^ (η / 2)) := by ring
          _ = (C_half + 1) * (A : ℝ) ^ (1 + η / 2) := by
              rw [Real.rpow_add hA_pos, Real.rpow_one]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hA_bound : (A : ℝ) ≤ ((C_arc : ℝ) / (Real.log 2) ^ c) * (m : ℝ) * (Real.log (m : ℝ)) ^ c := by
        have hlg_le : (lg m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := lg_le_log_div_log2 hm2
        have hlg_pow : ((lg m : ℝ)) ^ c ≤ (Real.log (m : ℝ) / Real.log 2) ^ c :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlg_le c
        rw [div_pow] at hlg_pow
        have hcast : (A : ℝ) = (C_arc : ℝ) * (m : ℝ) * (lg m : ℝ) ^ c := by
          dsimp only [A]; push_cast; ring
        rw [hcast]
        calc (C_arc : ℝ) * (m : ℝ) * (lg m : ℝ) ^ c
            ≤ (C_arc : ℝ) * (m : ℝ) * ((Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c) :=
              mul_le_mul_of_nonneg_left hlg_pow (by positivity)
          _ = ((C_arc : ℝ) / (Real.log 2) ^ c) * (m : ℝ) * (Real.log (m : ℝ)) ^ c := by ring
      have hA_rpow : (A : ℝ) ^ (1 + η / 2) ≤
          ((C_arc : ℝ) / (Real.log 2) ^ c) ^ (1 + η / 2) *
            (m : ℝ) ^ (1 + η / 2) * (Real.log (m : ℝ)) ^ ((c : ℝ) * (1 + η / 2)) := by
        calc (A : ℝ) ^ (1 + η / 2)
            ≤ (((C_arc : ℝ) / (Real.log 2) ^ c) * (m : ℝ) * (Real.log (m : ℝ)) ^ c) ^ (1 + η / 2) :=
              Real.rpow_le_rpow (le_of_lt hA_pos) hA_bound (by linarith)
          _ = (((C_arc : ℝ) / (Real.log 2) ^ c) * (m : ℝ)) ^ (1 + η / 2) *
                ((Real.log (m : ℝ)) ^ c) ^ (1 + η / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = ((C_arc : ℝ) / (Real.log 2) ^ c) ^ (1 + η / 2) * (m : ℝ) ^ (1 + η / 2) *
                ((Real.log (m : ℝ)) ^ (c : ℝ)) ^ (1 + η / 2) := by
              rw [Real.mul_rpow (by positivity) (le_of_lt hm_pos), Real.rpow_natCast]
          _ = ((C_arc : ℝ) / (Real.log 2) ^ c) ^ (1 + η / 2) * (m : ℝ) ^ (1 + η / 2) *
                (Real.log (m : ℝ)) ^ ((c : ℝ) * (1 + η / 2)) := by
              rw [← Real.rpow_mul hlogm_nn]
      calc g m ≤ (C_half + 1) * (A : ℝ) ^ (1 + η / 2) := hstep1
        _ ≤ (C_half + 1) * (((C_arc : ℝ) / (Real.log 2) ^ c) ^ (1 + η / 2) *
              (m : ℝ) ^ (1 + η / 2) * (Real.log (m : ℝ)) ^ ((c : ℝ) * (1 + η / 2))) :=
            mul_le_mul_of_nonneg_left hA_rpow (by linarith)
        _ = (K_fac * (Real.log (m : ℝ)) ^ ((c : ℝ) * (1 + η / 2))) * (m : ℝ) ^ (1 + η / 2) := by
            dsimp only [K_fac]; ring
        _ ≤ (m : ℝ) ^ (η / 2) * (m : ℝ) ^ (1 + η / 2) :=
            mul_le_mul_of_nonneg_right hm_log (by positivity)
        _ = (m : ℝ) ^ (η / 2 + (1 + η / 2)) := (Real.rpow_add hm_pos _ _).symm
        _ = (m : ℝ) ^ (1 + η) := by congr 1; ring
        _ ≤ ((m : ℝ) + 2) ^ (1 + η) :=
            Real.rpow_le_rpow (le_of_lt hm_pos) (by linarith) (by linarith)
  obtain ⟨ε₂, hε₂_tend, hε₂_le⟩ := exists_tendsto_zero_of_eventually_pow g hev
  refine ⟨ε₂, hε₂_tend, fun m L hpos hsum => ?_⟩
  have hmono : (L.sum : ℝ) * maxPerArc f L.sum ≤ g m := by
    dsimp only [g]
    exact mul_le_mul (by exact_mod_cast hsum) (maxPerArc_mono f hsum)
      (maxPerArc_nonneg f L.sum) (Nat.cast_nonneg _)
  exact le_trans (le_trans (list_sum_mul_le_sum_mul_maxPerArc f L hpos) hmono) (hε₂_le m)

/-! ## Lemma 6.3 for `MinCostFlow.timeBound`-shaped network costs -/

private lemma list_network_sum_le_perArc {C_lin C_flow K : ℝ} {ε : ℕ → ℝ}
    {T : Network → ℝ} {L : List Network}
    (hL : ∀ N ∈ L, 1 ≤ N.arcs.length ∧ T N ≤ scaledNetworkTime C_lin C_flow K ε N.arcs.length) :
    (L.map T).sum ≤ ((L.map fun N => N.arcs.length).map fun a : ℕ =>
      (a : ℝ) * perArcTime C_lin C_flow K ε a).sum := by
  induction L with
  | nil => simp
  | cons N rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ⟨ha1, hTN⟩ := hL N (by simp)
    have hrest := ih fun M hM => hL M (by simp [hM])
    have ha_ne : N.arcs.length ≠ 0 := by omega
    have ha_pos : (0 : ℝ) < (N.arcs.length : ℝ) := by positivity
    have hmul : (N.arcs.length : ℝ) * perArcTime C_lin C_flow K ε N.arcs.length =
        scaledNetworkTime C_lin C_flow K ε N.arcs.length := by
      unfold perArcTime
      simp only [ha_ne, ↓reduceIte]
      exact mul_div_cancel₀ _ (ne_of_gt ha_pos)
    linarith

/-- **Lemma 6.3** (From flow arcs to running time, Section 6.4), both
parts, for flow solvers bounded by `scaledNetworkTime` (which covers `MinCostFlow.timeBound K ε I`
on networks with `a` arcs, no isolated nodes, and numbers at most `(a + 1)^2`). -/
theorem lemma_6_3 {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (C_arc c : ℕ) :
    (∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ (T : Network → ℝ) (L : List Network),
        (∀ N ∈ L, 1 ≤ N.arcs.length ∧ T N ≤ scaledNetworkTime C_lin C_flow K ε N.arcs.length) →
        (L = [] → (L.map T).sum = 0) ∧
        (L.map T).sum ≤ ((((L.map fun N => N.arcs.length).sum : ℕ) : ℝ) + 2) ^
          (1 + ε₁ (L.map fun N => N.arcs.length).sum)) ∧
    (∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ (m : ℕ) (T : Network → ℝ) (L : List Network),
        (∀ N ∈ L, 1 ≤ N.arcs.length ∧ T N ≤ scaledNetworkTime C_lin C_flow K ε N.arcs.length) →
        (L.map fun N => N.arcs.length).sum ≤ C_arc * m * lg m ^ c →
        (L.map T).sum ≤ ((m : ℝ) + 2) ^ (1 + ε₂ m)) := by
  have hf : ∀ η : ℝ, 0 < η → ∀ᶠ a : ℕ in atTop,
      perArcTime C_lin C_flow K ε a ≤ (a : ℝ) ^ η :=
    fun _ hη => perArcTime_eventually_le_rpow hlin hflow K hε hη
  obtain ⟨ε₁, hε₁_t, hε₁_b⟩ := lemma_6_3_part1_abstract hf
  obtain ⟨ε₂, hε₂_t, hε₂_b⟩ := lemma_6_3_part2_abstract hf C_arc c
  refine ⟨⟨ε₁, hε₁_t, fun T L hL => ?_⟩, ⟨ε₂, hε₂_t, fun m T L hL hsum => ?_⟩⟩
  · have hpos : ∀ a ∈ L.map (fun N => N.arcs.length), 1 ≤ a := by
      intro a ha
      obtain ⟨N, hN, rfl⟩ := List.mem_map.mp ha
      exact (hL N hN).1
    exact ⟨fun hnil => by simp [hnil],
      le_trans (list_network_sum_le_perArc hL) (hε₁_b _ hpos).2⟩
  · have hpos : ∀ a ∈ L.map (fun N => N.arcs.length), 1 ≤ a := by
      intro a ha
      obtain ⟨N, hN, rfl⟩ := List.mem_map.mp ha
      exact (hL N hN).1
    exact le_trans (list_network_sum_le_perArc hL) (hε₂_b m _ hpos hsum)

/-! ## Combining `O(n)` setup, `O(m log^c m)` other work, and `O(m log^c m)` flow arcs -/

/-- General time bound combining `O(n + m)` setup, `O(m (lg m)^c)` other work, and `O(m (lg m)^c)`
total flow arcs into `K · n + (m + 2)^{1 + ε'(m)}` with `ε' → 0`. Taking `c = 4` gives Theorem 1's
time bound (Section 6.5), and taking `c = 3` gives the fixed-`k` bound (Section 6.4). -/
theorem total_time_bound_of_polylog_arcs {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K_flow : ℝ) {ε_flow : ℕ → ℝ} (hε : Tendsto ε_flow atTop (𝓝 0))
    (C_setup C_other C_arc c : ℕ) :
    ∃ (K : ℝ) (ε' : ℕ → ℝ), Tendsto ε' atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (T : Network → ℝ) (L : List Network),
        (∀ N ∈ L, 1 ≤ N.arcs.length ∧
          T N ≤ scaledNetworkTime C_lin C_flow K_flow ε_flow N.arcs.length) →
        (L.map fun N => N.arcs.length).sum ≤ C_arc * m * lg m ^ c →
        (C_setup : ℝ) * (n + m + 1) + (C_other : ℝ) * (m * lg m ^ c + 1) + (L.map T).sum ≤
          K * (n : ℝ) + ((m : ℝ) + 2) ^ (1 + ε' m) := by
  obtain ⟨_, ε₂, hε₂_t, hε₂_b⟩ := lemma_6_3 hlin hflow K_flow hε C_arc c
  let g : ℕ → ℝ := fun m =>
    (C_setup : ℝ) * ((m : ℝ) + 1) + (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1) +
      ((m : ℝ) + 2) ^ (1 + ε₂ m)
  have hev : ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, g m ≤ ((m : ℝ) + 2) ^ (1 + η) := by
    intro η hη
    have hε₂_small : ∀ᶠ m : ℕ in atTop, ε₂ m ≤ η / 2 := by
      have hmem := (Metric.tendsto_atTop.mp hε₂_t) (η / 2) (by linarith)
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := hmem
      refine ⟨N, fun m hm => ?_⟩
      have h := hN m hm
      rw [Real.dist_eq, sub_zero] at h
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h)
    have hconst_grow : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ ((m : ℝ) + 2) ^ (η / 2) := by
      have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 2) ^ (η / 2)) atTop atTop :=
        (tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by linarith)).comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      exact hlim.eventually_ge_atTop 2
    let C_poly : ℝ := 4 * ((C_setup : ℝ) + (C_other : ℝ) / (Real.log 2) ^ c)
    have hlog_ev := const_mul_log_rpow_eventually_le (C := C_poly) (Nat.cast_nonneg c) hη
    have hlog1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ Real.log (m : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hε₂_small, hconst_grow, hlog_ev, hlog1, Filter.eventually_ge_atTop 4] with
      m hεm h2le hmlog hlog_ge1 hm4
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
    have hpart_flow : ((m : ℝ) + 2) ^ (1 + ε₂ m) ≤ ((m : ℝ) + 2) ^ (1 + η) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc ((m : ℝ) + 2) ^ (1 + ε₂ m) * 2
          ≤ ((m : ℝ) + 2) ^ (1 + η / 2) * ((m : ℝ) + 2) ^ (η / 2) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hm2_ge1 (by linarith)) h2le
              (by norm_num) (by positivity)
        _ = ((m : ℝ) + 2) ^ ((1 + η / 2) + η / 2) := (Real.rpow_add hm2_pos _ _).symm
        _ = ((m : ℝ) + 2) ^ (1 + η) := by congr 1; ring
    have hlog_pow_ge1 : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ c := one_le_pow₀ hlog_ge1
    have hlg_pow : (lg m : ℝ) ^ c ≤ (Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (lg_le_log_div_log2 hm2) c
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
        _ = 1 := Real.log_exp 1
    have hdiv_ge1 : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c := by
      rw [one_le_div (by positivity)]
      calc (Real.log 2) ^ c ≤ 1 ^ c := pow_le_pow_left₀ (le_of_lt hlog2_pos) hlog2_le1 c
        _ = 1 := one_pow c
        _ ≤ (Real.log (m : ℝ)) ^ c := hlog_pow_ge1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hpart_other : (C_setup : ℝ) * ((m : ℝ) + 1) +
        (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1) ≤ ((m : ℝ) + 2) ^ (1 + η) / 2 := by
      have h1 : (C_setup : ℝ) * ((m : ℝ) + 1) ≤
          2 * (C_setup : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ c := by
        have : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
        calc (C_setup : ℝ) * ((m : ℝ) + 1) ≤ (C_setup : ℝ) * (2 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
          _ = 2 * (C_setup : ℝ) * (m : ℝ) * 1 := by ring
          _ ≤ 2 * (C_setup : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ c :=
              mul_le_mul_of_nonneg_left hlog_pow_ge1 (by positivity)
      have h2 : (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1) ≤
          2 * (C_other : ℝ) * (1 / (Real.log 2) ^ c) * (m : ℝ) * (Real.log (m : ℝ)) ^ c := by
        have hle : (m : ℝ) * (lg m : ℝ) ^ c + 1 ≤
            2 * ((m : ℝ) * ((Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c)) := by
          have ha : (m : ℝ) * (lg m : ℝ) ^ c ≤ (m : ℝ) * ((Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c) :=
            mul_le_mul_of_nonneg_left hlg_pow (le_of_lt hm_pos)
          have hb : (1 : ℝ) ≤ (m : ℝ) * ((Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c) := by nlinarith
          linarith
        calc (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1)
            ≤ (C_other : ℝ) * (2 * ((m : ℝ) * ((Real.log (m : ℝ)) ^ c / (Real.log 2) ^ c))) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
          _ = 2 * (C_other : ℝ) * (1 / (Real.log 2) ^ c) * (m : ℝ) * (Real.log (m : ℝ)) ^ c := by
              ring
      have hsum_le : 2 * ((C_setup : ℝ) * ((m : ℝ) + 1) +
          (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1)) ≤
          C_poly * (Real.log (m : ℝ)) ^ (c : ℝ) * (m : ℝ) := by
        rw [Real.rpow_natCast]
        dsimp only [C_poly]
        have h3 : 2 * (2 * (C_setup : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ c +
            2 * (C_other : ℝ) * (1 / (Real.log 2) ^ c) * (m : ℝ) * (Real.log (m : ℝ)) ^ c) =
            4 * ((C_setup : ℝ) + (C_other : ℝ) / (Real.log 2) ^ c) *
              (Real.log (m : ℝ)) ^ c * (m : ℝ) := by ring
        linarith
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc ((C_setup : ℝ) * ((m : ℝ) + 1) +
            (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1)) * 2
          = 2 * ((C_setup : ℝ) * ((m : ℝ) + 1) +
              (C_other : ℝ) * ((m : ℝ) * (lg m : ℝ) ^ c + 1)) := by ring
        _ ≤ (C_poly * (Real.log (m : ℝ)) ^ (c : ℝ)) * (m : ℝ) := hsum_le
        _ ≤ (m : ℝ) ^ η * (m : ℝ) := mul_le_mul_of_nonneg_right hmlog (le_of_lt hm_pos)
        _ = (m : ℝ) ^ (1 + η) := by rw [Real.rpow_add hm_pos, Real.rpow_one, mul_comm]
        _ ≤ ((m : ℝ) + 2) ^ (1 + η) :=
            Real.rpow_le_rpow (le_of_lt hm_pos) (by linarith) (by linarith)
    dsimp only [g]
    linarith
  obtain ⟨ε', hε'_t, hε'_b⟩ := exists_tendsto_zero_of_eventually_pow g hev
  refine ⟨(C_setup : ℝ), ε', hε'_t, fun n m T L hL hsum => ?_⟩
  have hflow_le := hε₂_b m T L hL hsum
  have hbound := hε'_b m
  dsimp only [g] at hbound
  linarith

/-- **Theorem 1's running-time arithmetic** (Section 6.5):
`O(n + m)` setup + `O(m lg⁴ m)` other work + `O(m lg⁴ m)` flow arcs gives
`K · n + (m + 2)^{1 + ε'(m)}` with `ε' → 0`. -/
theorem theorem_1_time_bound {C_lin C_flow : ℝ} (hlin : 0 ≤ C_lin) (hflow : 0 ≤ C_flow)
    (K_flow : ℝ) {ε_flow : ℕ → ℝ} (hε : Tendsto ε_flow atTop (𝓝 0))
    (C_setup C_other C_arc : ℕ) :
    ∃ (K : ℝ) (ε' : ℕ → ℝ), Tendsto ε' atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (T : Network → ℝ) (L : List Network),
        (∀ N ∈ L, 1 ≤ N.arcs.length ∧
          T N ≤ scaledNetworkTime C_lin C_flow K_flow ε_flow N.arcs.length) →
        (L.map fun N => N.arcs.length).sum ≤ C_arc * m * lg m ^ 4 →
        (C_setup : ℝ) * (n + m + 1) + (C_other : ℝ) * (m * lg m ^ 4 + 1) + (L.map T).sum ≤
          K * (n : ℝ) + ((m : ℝ) + 2) ^ (1 + ε' m) :=
  total_time_bound_of_polylog_arcs hlin hflow K_flow hε C_setup C_other C_arc 4

end Arboricity.Full
