module

public import Arboricity.Full.ProgMain
public import Arboricity.Flow.SolveNet
public import Arboricity.Flow.WordSize
import Arboricity.Cited.Lemma25
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Word-size bounds, Lemma 2.5 linking, and final assembly (Section 6.5)

This file completes the assembly of **Theorem 1** (`ArboricityStatement`,
`Arboricity/Statement/Main.lean`) from Section 6.5 of *Constructive Arboricity in Almost-Linear
Time*:

* `arboricityWordConst c' := 11 * c' + 19`: host word-size constant whose `2 ^ wordSize` strictly
  exceeds both `arboricityTotalSpace c' G` and `(G.n + G.m + 2) ^ 2` for every valid multigraph `G`
  (`arboricityPre_wordSize`).
* `lemma25_le_scaledNetworkTime`: bridges the `a * (a + 2)^{ε₀(a)}` time bound of **Lemma 2.5**
  (`Arboricity.Cited.lemma_2_5`) to `scaledNetworkTime` of `Arboricity/Full/FlowTime.lean`.
* `arboricityCoreMod`: self-contained deterministic module containing all seven Theorem 1 driver
  procedures (`arboricityMain`, `readArboricityInput`, `mainDropIsolated`, `trivialColorAlloc`,
  `binarySearch`, `copy`, `writeArboricityAnswer`), polymorphic in the linker's name type so it
  never collides with Theorem 2's modules.
* `arboricityStatement_of_entryDebt`: given any deterministic program `P` whose entry procedure `0`
  meets `entryDebtSpec` with `ArboricityPre`, `arboricityWorkCost Cp`, flow debt
  `Df * flowCost T₀ L`, and `ArboricityGood C` at every word size `w`, for `T₀` from `lemma_2_5`,
  proves `ArboricityStatement` via `runsTo_of_meets_entryDebt_wordSize` and `theorem_1_time_bound`.
* `arboricity_of_partitionMods`: links `arboricityCoreMod` with Theorem 2's modules and Lemma 2.5's
  deterministic minimum-cost flow program `Q₀` (`linkWithFlowSolver`), proving `ArboricityStatement`
  unconditionally once Theorem 2's modules satisfy `partitionSpec`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow Arboricity.Cited Filter Topology

namespace Arboricity.Full

/-! ### Word-size constant covering Theorem 1's memory -/

/-- Host word-size constant `c(c')` for Theorem 1 when the flow solver runs at word-size constant
`c'`. Covers `arboricityTotalSpace c' G` and `(G.n + G.m + 2) ^ 2` for every valid `G`. -/
def arboricityWordConst (c' : ℕ) : ℕ :=
  11 * c' + 19

theorem one_le_arboricityWordConst (c' : ℕ) : 1 ≤ arboricityWordConst c' := by
  unfold arboricityWordConst; omega

private theorem two_mul_pow_le {S a : ℕ} (hS : 2 ≤ S) : 2 * S ^ a ≤ S ^ (a + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right (S ^ a) hS

private theorem lg_le_self_add_one (x : ℕ) : lg x ≤ x + 1 := by
  unfold lg
  have hlog : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
  omega

private theorem clog_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hlt : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt

private theorem starSpace_le_pow {c' m S : ℕ} (hm : m ≤ S) (hS : 2 ≤ S) :
    Star.starSpace c' (2 * m + 1) m ≤ S ^ (11 * c' + 9) := by
  have hS1 : 1 ≤ S := by omega
  have hscratch : Star.starScratchSpace (2 * m + 1) m ≤ S ^ 8 := by
    unfold Star.starScratchSpace
    have h128 : 128 ≤ S ^ 7 := le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_left hS 7)
    calc 9 * (2 * m + 1) + 69 * m + 7
        = 87 * m + 16 := by ring
      _ ≤ 128 * S := by omega
      _ ≤ S ^ 7 * S := Nat.mul_le_mul_right S h128
      _ = S ^ 8 := by rw [← pow_succ]
  have hsolver : Star.starSolverSpace c' m ≤ S ^ (11 * c' + 3) := by
    unfold Star.starSolverSpace
    have hm30 : m + 30 ≤ 16 * S := by omega
    have h512 : 512 ≤ S ^ 9 := le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_left hS 9)
    have hbase : 2 * (m + 30) ^ 2 ≤ S ^ 11 := by
      calc 2 * (m + 30) ^ 2
          ≤ 2 * (16 * S) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm30 2)
        _ = 512 * S ^ 2 := by ring
        _ ≤ S ^ 9 * S ^ 2 := Nat.mul_le_mul_right (S ^ 2) h512
        _ = S ^ 11 := by rw [← pow_add]
    have hpow : (2 * (m + 30) ^ 2) ^ c' ≤ S ^ (11 * c') := by
      calc (2 * (m + 30) ^ 2) ^ c'
          ≤ (S ^ 11) ^ c' := Nat.pow_le_pow_left hbase c'
        _ = S ^ (11 * c') := (pow_mul S 11 c').symm
    have hpos : 1 ≤ S ^ (11 * c') := Nat.one_le_pow _ _ hS1
    have h8 : 8 ≤ S ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hS 3)
    calc 2 * (2 * (m + 30) ^ 2) ^ c' + 4
        ≤ 2 * S ^ (11 * c') + 4 * S ^ (11 * c') := by omega
      _ ≤ 8 * S ^ (11 * c') := by omega
      _ ≤ S ^ 3 * S ^ (11 * c') := Nat.mul_le_mul_right _ h8
      _ = S ^ (11 * c' + 3) := by rw [← pow_add, Nat.add_comm]
  have h1 : S ^ 8 ≤ S ^ (11 * c' + 8) := Nat.pow_le_pow_right hS1 (by omega)
  have h2 : S ^ (11 * c' + 3) ≤ S ^ (11 * c' + 8) := Nat.pow_le_pow_right hS1 (by omega)
  unfold Star.starSpace
  calc Star.starScratchSpace (2 * m + 1) m + Star.starSolverSpace c' m
      ≤ S ^ (11 * c' + 8) + S ^ (11 * c' + 8) := Nat.add_le_add (le_trans hscratch h1) (le_trans hsolver h2)
    _ = 2 * S ^ (11 * c' + 8) := by ring
    _ ≤ S ^ (11 * c' + 9) := two_mul_pow_le hS

private theorem addSpace_le_pow {c' n' m S : ℕ} (hnm : n' + m + 2 ≤ S) (hS : 2 ≤ S) :
    Add.addSpace c' n' m n' ≤ S ^ (11 * c' + 12) := by
  have hS1 : 1 ≤ S := by omega
  have hstar := starSpace_le_pow (c' := c') (m := m) (S := S) (by omega) hS
  have h128 : 128 * (n' + m + 1) ≤ S ^ 8 := by
    have h128p : 128 ≤ S ^ 7 := le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_left hS 7)
    calc 128 * (n' + m + 1)
        ≤ 128 * S := Nat.mul_le_mul_left 128 (by omega)
      _ ≤ S ^ 7 * S := Nat.mul_le_mul_right S h128p
      _ = S ^ 8 := by rw [← pow_succ]
  have h8le : S ^ 8 ≤ S ^ (11 * c' + 9) := Nat.pow_le_pow_right hS1 (by omega)
  have hfactor : 2 * n' + 1 ≤ S ^ 2 := by
    calc 2 * n' + 1 ≤ 2 * S := by omega
      _ ≤ S * S := Nat.mul_le_mul_right S hS
      _ = S ^ 2 := by ring
  unfold Add.addSpace
  calc (2 * n' + 1) * (128 * (n' + m + 1) + Star.starSpace c' (2 * m + 1) m)
      ≤ S ^ 2 * (S ^ (11 * c' + 9) + S ^ (11 * c' + 9)) :=
        Nat.mul_le_mul hfactor (Nat.add_le_add (le_trans h128 h8le) hstar)
    _ = S ^ 2 * (2 * S ^ (11 * c' + 9)) := by ring
    _ ≤ S ^ 2 * S ^ (11 * c' + 10) := Nat.mul_le_mul_left _ (two_mul_pow_le hS)
    _ = S ^ (11 * c' + 12) := by rw [← pow_add]; congr 1; omega

private theorem reduceSpace_le_pow {n' m S : ℕ} (hnm : n' + m + 2 ≤ S) (hS : 2 ≤ S) :
    Choose.reduceSpace n' m m ≤ S ^ 8 := by
  unfold Choose.reduceSpace Choose.chooseSpace
  have hmn : m * n' ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hmn1 : m * (n' + 1) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hSsq : S ≤ S * S := Nat.le_mul_of_pos_left S (by omega)
  have h1sq : 1 ≤ S * S := le_trans (by omega : 1 ≤ S) hSsq
  have h64 : 64 ≤ S ^ 6 := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left hS 6)
  calc 6 * m + 7 * (m * n') + 7 * n' + 4 +
        (6 * (m * n') + 5 * (m * (n' + 1)) + 9 * (n' + 1) + m + 6)
      = 13 * (m * n') + 5 * (m * (n' + 1)) + 16 * n' + 7 * m + 19 := by ring
    _ ≤ 13 * (S * S) + 5 * (S * S) + 16 * S + 7 * S + 19 * (S * S) := by omega
    _ ≤ 64 * (S * S) := by omega
    _ ≤ S ^ 6 * (S * S) := Nat.mul_le_mul_right _ h64
    _ = S ^ 8 := by ring

private theorem partitionSpace_le_pow {c' n' m S : ℕ} (hnm : n' + m + 2 ≤ S) (hS : 2 ≤ S) :
    partitionSpace c' n' m ≤ S ^ (11 * c' + 16) := by
  have hS1 : 1 ≤ S := by omega
  have hadd := addSpace_le_pow (c' := c') hnm hS
  have hred := reduceSpace_le_pow hnm hS
  have hred_le : Choose.reduceSpace n' m m ≤ S ^ (11 * c' + 12) :=
    le_trans hred (Nat.pow_le_pow_right hS1 (by omega))
  have h128 : 128 * (n' + m + 1) ≤ S ^ (11 * c' + 12) := by
    have h128p : 128 ≤ S ^ 7 := le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_left hS 7)
    have h8 : 128 * (n' + m + 1) ≤ S ^ 8 := by
      calc 128 * (n' + m + 1)
          ≤ 128 * S := Nat.mul_le_mul_left 128 (by omega)
        _ ≤ S ^ 7 * S := Nat.mul_le_mul_right S h128p
        _ = S ^ 8 := by rw [← pow_succ]
    exact le_trans h8 (Nat.pow_le_pow_right hS1 (by omega))
  have hlgn : lg n' + 2 ≤ 2 * S := by
    have := lg_le_self_add_one n'
    omega
  have h8 : 8 ≤ S ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hS 3)
  unfold partitionSpace
  calc (lg n' + 2) * (2 * Add.addSpace c' n' m n' + Choose.reduceSpace n' m m + 128 * (n' + m + 1))
      ≤ (2 * S) * (2 * S ^ (11 * c' + 12) + S ^ (11 * c' + 12) + S ^ (11 * c' + 12)) :=
        Nat.mul_le_mul hlgn (by omega)
    _ = 8 * (S * S ^ (11 * c' + 12)) := by ring
    _ ≤ S ^ 3 * (S * S ^ (11 * c' + 12)) := Nat.mul_le_mul_right _ h8
    _ = S ^ (11 * c' + 16) := by ring

/-- `arboricityTotalSpace c' G` is bounded by `(G.n + G.m + 2) ^ arboricityWordConst c'`. -/
theorem arboricityTotalSpace_le_pow (c' : ℕ) (G : Multigraph) :
    arboricityTotalSpace c' G ≤ (G.n + G.m + 2) ^ arboricityWordConst c' := by
  set S := G.n + G.m + 2
  have hS : 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hn' : (dropIsolated G).n ≤ G.n := by
    calc (dropIsolated G).n = (nonIsolated G).card := rfl
      _ ≤ (Finset.range G.n).card := Finset.card_le_card (nonIsolated_subset G)
      _ = G.n := Finset.card_range G.n
  have hpart := partitionSpace_le_pow (c' := c') (n' := (dropIsolated G).n) (m := G.m) (S := S)
    (by omega) hS
  have hclog : Nat.clog 2 G.m ≤ S := le_trans (clog_le_self G.m) (by omega)
  have hbs : binarySearchSpace c' (dropIsolated G).n G.m ≤ S ^ (11 * c' + 18) := by
    unfold binarySearchSpace
    have hprod : Nat.clog 2 G.m * partitionSpace c' (dropIsolated G).n G.m ≤ S ^ (11 * c' + 17) := by
      calc Nat.clog 2 G.m * partitionSpace c' (dropIsolated G).n G.m
          ≤ S * S ^ (11 * c' + 16) := Nat.mul_le_mul hclog hpart
        _ = S ^ (11 * c' + 17) := by rw [← pow_succ']
    have h1le : 1 ≤ S ^ (11 * c' + 17) := Nat.one_le_pow _ _ hS1
    calc Nat.clog 2 G.m * partitionSpace c' (dropIsolated G).n G.m + 1
        ≤ S ^ (11 * c' + 17) + S ^ (11 * c' + 17) := by omega
      _ = 2 * S ^ (11 * c' + 17) := by ring
      _ ≤ S ^ (11 * c' + 18) := two_mul_pow_le hS
  have hlin : 2 * G.n + 7 * G.m + 4 ≤ S ^ (11 * c' + 18) := by
    have h8 : 8 ≤ S ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hS 3)
    have h4 : 2 * G.n + 7 * G.m + 4 ≤ S ^ 4 := by
      calc 2 * G.n + 7 * G.m + 4 ≤ 8 * S := by omega
        _ ≤ S ^ 3 * S := Nat.mul_le_mul_right S h8
        _ = S ^ 4 := by rw [← pow_succ]
    exact le_trans h4 (Nat.pow_le_pow_right hS1 (by omega))
  unfold arboricityTotalSpace arboricityWordConst
  calc 2 * G.n + 7 * G.m + 4 + binarySearchSpace c' (dropIsolated G).n G.m
      ≤ S ^ (11 * c' + 18) + S ^ (11 * c' + 18) := Nat.add_le_add hlin hbs
    _ = 2 * S ^ (11 * c' + 18) := by ring
    _ ≤ S ^ (11 * c' + 19) := two_mul_pow_le hS

/-- At word size `wordSize (arboricityWordConst c') G.encode`, `ArboricityPre` holds for every
valid multigraph `G`. -/
theorem arboricityPre_wordSize (c' : ℕ) {G : Multigraph} (hG : G.IsValid) :
    ArboricityPre (wordSize (arboricityWordConst c') G.encode) c' G.encode := by
  have hc : 1 ≤ arboricityWordConst c' := one_le_arboricityWordConst c'
  have hS := multigraph_size_le_encode G
  have hpow := pow_lt_two_pow_wordSize hc G.encode
  have htot : arboricityTotalSpace c' G < 2 ^ wordSize (arboricityWordConst c') G.encode :=
    lt_of_le_of_lt
      (le_trans (arboricityTotalSpace_le_pow c' G)
        (Nat.pow_le_pow_left hS (arboricityWordConst c')))
      hpow
  have hword : (G.n + G.m + 2) ^ 2 < 2 ^ wordSize (arboricityWordConst c') G.encode := by
    have h2le : 2 ≤ arboricityWordConst c' := by unfold arboricityWordConst; omega
    have hsq : (G.n + G.m + 2) ^ 2 ≤ (G.n + G.m + 2) ^ arboricityWordConst c' :=
      Nat.pow_le_pow_right (by omega) h2le
    exact lt_of_le_of_lt (le_trans hsq (Nat.pow_le_pow_left hS (arboricityWordConst c'))) hpow
  exact ⟨G, rfl, hG, le_of_lt htot, hword⟩

/-! ### Bridging Lemma 2.5 to `scaledNetworkTime` and `theorem_1_time_bound` -/

/-- Any network bound `(T₀ N : ℝ) ≤ a · (a + 2)^{ε₀(a)}` (the output of `lemma_2_5`) satisfies
`Df · (T₀ N + a) ≤ scaledNetworkTime Df Df 0 ε₀ a` for every network with `a ≥ 1` arcs. -/
theorem lemma25_le_scaledNetworkTime {Df : ℕ} {ε₀ : ℕ → ℝ} {T₀ : Network → ℕ}
    (hT₀ : ∀ N : Network,
      (T₀ N : ℝ) ≤ (N.arcs.length : ℝ) * ((N.arcs.length : ℝ) + 2) ^ (ε₀ N.arcs.length))
    {N : Network} (ha : 1 ≤ N.arcs.length) :
    ((Df * (T₀ N + N.arcs.length) : ℕ) : ℝ) ≤
      scaledNetworkTime (Df : ℝ) (Df : ℝ) 0 ε₀ N.arcs.length := by
  set a := N.arcs.length
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha2_pos : (0 : ℝ) < (a : ℝ) + 2 := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (((a : ℝ) + 1) ^ 2 + 2) := by
    have hexp : Real.exp 1 ≤ ((a : ℝ) + 1) ^ 2 + 2 := by
      have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (((a : ℝ) + 1) ^ 2 + 2) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_sq : (1 : ℝ) ≤ (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 := by nlinarith
  have hpow_nn : (0 : ℝ) ≤ ((a : ℝ) + 2) ^ (ε₀ a) := by positivity
  have hT_le_net : (T₀ N : ℝ) ≤ networkTimeBound 0 ε₀ a := by
    unfold networkTimeBound
    simp only [max_self, zero_mul, zero_add]
    have h1 : (T₀ N : ℝ) ≤ ((a : ℝ) + 2) ^ (1 + ε₀ a) := by
      calc (T₀ N : ℝ)
          ≤ (a : ℝ) * ((a : ℝ) + 2) ^ (ε₀ a) := hT₀ N
        _ ≤ ((a : ℝ) + 2) * ((a : ℝ) + 2) ^ (ε₀ a) :=
            mul_le_mul_of_nonneg_right (by linarith) hpow_nn
        _ = ((a : ℝ) + 2) ^ (1 + ε₀ a) := by
            rw [Real.rpow_add ha2_pos, Real.rpow_one]
    have hpow1_nn : (0 : ℝ) ≤ ((a : ℝ) + 2) ^ (1 + ε₀ a) := by positivity
    calc (T₀ N : ℝ) ≤ ((a : ℝ) + 2) ^ (1 + ε₀ a) * 1 := by linarith
      _ ≤ ((a : ℝ) + 2) ^ (1 + ε₀ a) * (Real.log (((a : ℝ) + 1) ^ 2 + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq hpow1_nn
  unfold scaledNetworkTime
  have hcast : ((Df * (T₀ N + a) : ℕ) : ℝ) = (Df : ℝ) * (a : ℝ) + (Df : ℝ) * (T₀ N : ℝ) := by
    push_cast; ring
  rw [hcast]
  have hDf_nn : (0 : ℝ) ≤ (Df : ℝ) := Nat.cast_nonneg Df
  linarith [mul_le_mul_of_nonneg_left hT_le_net hDf_nn]

private theorem flowCost_cast_eq_map_sum (Df : ℕ) (T₀ : Network → ℕ) (L : List Network) :
    ((Df * flowCost T₀ L : ℕ) : ℝ) =
      (L.map fun N => ((Df * (T₀ N + N.arcs.length) : ℕ) : ℝ)).sum := by
  induction L with
  | nil => simp [flowCost]
  | cons N rest ih =>
    simp only [flowCost, List.map_cons, List.sum_cons, Nat.mul_add, Nat.cast_add] at ih ⊢
    linarith

/-! ### Self-contained Theorem 1 driver module -/

/-- Self-contained module placing all seven Theorem 1 driver procedures (`arboricityMain` first,
so it becomes procedure `0` when placed at the head of a module list), polymorphic in the linker
name type `ι` to avoid name collisions with Theorem 2's modules. -/
def arboricityCoreMod {ι : Type}
    (mainName readName dropName trivName bsName copyName writeName partName : ι) : Module ι :=
  ⟨[(mainName, fun idx =>
      arboricityMain (idx readName) (idx dropName) (idx trivName) (idx bsName) (idx writeName)),
    (readName, fun _ => readArboricityInput),
    (dropName, fun _ => mainDropIsolated),
    (trivName, fun _ => trivialColorAlloc),
    (bsName, fun idx => binarySearch (idx partName) (idx copyName)),
    (copyName, fun _ => copy),
    (writeName, fun _ => writeArboricityAnswer)]⟩

theorem arboricityCoreMod_noRand {ι : Type}
    (mainName readName dropName trivName bsName copyName writeName partName : ι) :
    (arboricityCoreMod mainName readName dropName trivName bsName copyName writeName partName).NoRand := by
  unfold arboricityCoreMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ => arboricityMain_noRand _ _ _ _ _
  · exact fun _ => readArboricityInput_noRand
  · exact fun _ => mainDropIsolated_noRand
  · exact fun _ => trivialColorAlloc_noRand
  · exact fun _ => binarySearch_noRand _ _
  · exact fun _ => by simp [copy, forRange, forUp, Stmt.NoRand]
  · exact fun _ => writeArboricityAnswer_noRand

/-! ### Final Theorem 1 assembly (parameterized by Theorem 2's `partitionSpec`) -/

/-- **Theorem 1 from any verified `arboricityMain` program**: if a deterministic program `P` has
procedure `0` meeting `entryDebtSpec` with `ArboricityPre`, `arboricityWorkCost Cp`, flow debt
`Df * flowCost T₀ L`, and `ArboricityGood C` at every word size `w`, for a time bound `T₀` from
`lemma_2_5`, then `ArboricityStatement` holds. -/
theorem arboricityStatement_of_entryDebt {P : Program} {c₀ Df C Cp : ℕ}
    {T₀ : Network → ℕ} {ε₀ : ℕ → ℝ}
    (hdet : P.IsDeterministic)
    (hε₀_tendsto : Tendsto ε₀ atTop (𝓝 0))
    (hT₀ : ∀ N : Network,
      (T₀ N : ℝ) ≤ (N.arcs.length : ℝ) * ((N.arcs.length : ℝ) + 2) ^ (ε₀ N.arcs.length))
    (hmeets : ∀ w, Meets w P 0 (entryDebtSpec w (ArboricityPre w c₀) (arboricityWorkCost Cp)
      (fun L => Df * flowCost T₀ L) (ArboricityGood C))) :
    ArboricityStatement := by
  obtain ⟨K, ε', hε'_tendsto, hε'_bound⟩ :=
    theorem_1_time_bound (C_lin := (Df : ℝ)) (C_flow := (Df : ℝ)) (Nat.cast_nonneg Df)
      (Nat.cast_nonneg Df) 0 hε₀_tendsto 302 (8 * Cp + 240) (2 * C)
  refine ⟨P, arboricityWordConst c₀, K, ε', hdet, hε'_tendsto, fun G hG ω => ?_⟩
  have hc : 1 ≤ arboricityWordConst c₀ := one_le_arboricityWordConst c₀
  have hpre := arboricityPre_wordSize c₀ hG
  obtain ⟨out, cost, L, hrun, hgood, hcost⟩ :=
    runsTo_of_meets_entryDebt_wordSize hc hpre (hmeets _) ω
  obtain ⟨hans, hL_adm, hL_arcs⟩ := hgood G rfl hG
  refine ⟨out, cost, hrun, hans, ?_⟩
  let T_debt : Network → ℝ := fun N => ((Df * (T₀ N + N.arcs.length) : ℕ) : ℝ)
  have hL_hyps : ∀ N ∈ L, 1 ≤ N.arcs.length ∧
      T_debt N ≤ scaledNetworkTime (Df : ℝ) (Df : ℝ) 0 ε₀ N.arcs.length := by
    intro N hN
    have hadm := hL_adm N hN
    exact ⟨hadm.2.1, lemma25_le_scaledNetworkTime hT₀ hadm.2.1⟩
  have hbound := hε'_bound G.n G.m T_debt L hL_hyps hL_arcs
  have hwork_eq : arboricityWorkCost Cp G.encode =
      300 * (G.n + G.m + 1) + (8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1) := rfl
  have hcost_real : (cost : ℝ) ≤
      (302 : ℝ) * ((G.n : ℝ) + (G.m : ℝ) + 1) +
        ((8 * Cp + 240 : ℕ) : ℝ) * ((G.m : ℝ) * (lg G.m : ℝ) ^ 4 + 1) +
        (L.map T_debt).sum := by
    have hcostR : (cost : ℝ) ≤ ((arboricityWorkCost Cp G.encode + Df * flowCost T₀ L + 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcost
    rw [hwork_eq] at hcostR
    have hfc := flowCost_cast_eq_map_sum Df T₀ L
    have hsplit : ((300 * (G.n + G.m + 1) + (8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1) +
        Df * flowCost T₀ L + 2 : ℕ) : ℝ) =
        (300 : ℝ) * ((G.n : ℝ) + (G.m : ℝ) + 1) + 2 +
          ((8 * Cp + 240 : ℕ) : ℝ) * ((G.m : ℝ) * (lg G.m : ℝ) ^ 4 + 1) +
          ((Df * flowCost T₀ L : ℕ) : ℝ) := by
      push_cast; ring
    rw [hsplit, hfc] at hcostR
    have hgn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg G.n
    have hgm : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg G.m
    linarith
  have h302 : ((302 : ℕ) : ℝ) = (302 : ℝ) := by norm_num
  rw [h302] at hbound
  linarith

/-- **Theorem 1 from Theorem 2's modules**: given deterministic modules `partMods` implementing
Theorem 2's procedure at name `partName` (meeting `partitionSpec` with uniform constants `C, Cp`
when linked with `arboricityCoreMod` and any deterministic flow solver `Q` via
`linkWithFlowSolver`), linking with **Lemma 2.5**'s flow solver `Q₀` yields
`ArboricityStatement`. -/
theorem arboricity_of_partitionMods {ι : Type} [DecidableEq ι]
    (mainName readName dropName trivName bsName copyName writeName partName : ι)
    (partMods : List (Module ι)) (C Cp : ℕ)
    (hnoRand : ∀ m ∈ partMods, m.NoRand)
    (hnd : (linkNames (arboricityCoreMod mainName readName dropName trivName
      bsName copyName writeName partName :: partMods)).Nodup)
    (hpart : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      ∃ Df : ℕ, ∀ w : ℕ,
        Meets w
          (linkWithFlowSolver (arboricityCoreMod mainName readName dropName trivName
            bsName copyName writeName partName :: partMods) Q)
          (linkIndex (arboricityCoreMod mainName readName dropName trivName
            bsName copyName writeName partName :: partMods) partName)
          ((partitionSpec w c' T Df C).withCost fun x _ =>
            Cp * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1))) :
    ArboricityStatement := by
  obtain ⟨Q₀, c₀, T₀, hdetQ₀, hSolvesQ₀, ε₀, hε₀_tendsto, _, hT₀⟩ := lemma_2_5
  let core := arboricityCoreMod mainName readName dropName trivName
    bsName copyName writeName partName
  let mods := core :: partMods
  let P := linkWithFlowSolver mods Q₀
  have hdetP : P.IsDeterministic := by
    apply linkWithFlowSolver_isDeterministic
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact arboricityCoreMod_noRand _ _ _ _ _ _ _ _
    · exact hnoRand m hm'
  obtain ⟨Df, hpart_meets⟩ := hpart Q₀ c₀ T₀ hdetQ₀ hSolvesQ₀
  have hplaced : core.Placed P (linkIndex mods) :=
    linkWithFlowSolver_placed hnd List.mem_cons_self Q₀
  have hproc0 : P.procs[0]? = some (arboricityMain (linkIndex mods readName)
      (linkIndex mods dropName) (linkIndex mods trivName)
      (linkIndex mods bsName) (linkIndex mods writeName)) :=
    linkWithFlowSolver_proc0 core partMods rfl Q₀
  have hproc_read : P.procs[linkIndex mods readName]? = some readArboricityInput :=
    hplaced readName (fun _ => readArboricityInput) (by simp [core, arboricityCoreMod])
  have hproc_drop : P.procs[linkIndex mods dropName]? = some mainDropIsolated :=
    hplaced dropName (fun _ => mainDropIsolated) (by simp [core, arboricityCoreMod])
  have hproc_triv : P.procs[linkIndex mods trivName]? = some trivialColorAlloc :=
    hplaced trivName (fun _ => trivialColorAlloc) (by simp [core, arboricityCoreMod])
  have hproc_bs : P.procs[linkIndex mods bsName]? =
      some (binarySearch (linkIndex mods partName) (linkIndex mods copyName)) :=
    hplaced bsName (fun idx => binarySearch (idx partName) (idx copyName))
      (by simp [core, arboricityCoreMod])
  have hproc_copy : P.procs[linkIndex mods copyName]? = some copy :=
    hplaced copyName (fun _ => copy) (by simp [core, arboricityCoreMod])
  have hproc_write : P.procs[linkIndex mods writeName]? = some writeArboricityAnswer :=
    hplaced writeName (fun _ => writeArboricityAnswer) (by simp [core, arboricityCoreMod])
  refine arboricityStatement_of_entryDebt (P := P) (c₀ := c₀) (Df := Df) (C := C) (Cp := Cp)
    (T₀ := T₀) (ε₀ := ε₀) hdetP hε₀_tendsto hT₀ fun w => ?_
  exact arboricityMain_meets hproc0
    (readArboricityInput_meets hproc_read)
    (mainDropIsolated_meets hproc_drop)
    (trivialColorAlloc_meets hproc_triv)
    (binarySearch_meets hproc_bs (hpart_meets w) (copy_meets hproc_copy))
    (writeArboricityAnswer_meets hproc_write)

end Arboricity.Full
