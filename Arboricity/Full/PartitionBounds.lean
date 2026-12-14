module

public import Arboricity.Full.Rounds
public import Arboricity.Full.Peel
public import Arboricity.Statement.Flow
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Total flow arcs and other work of Theorem 2

This file defines the explicit bound functions assumed of Theorems 4 and 5, Lemma 6.1, and the
per-round scan of Algorithm 4, and proves the arithmetic of Section 6.3 of *Constructive Arboricity
in Almost-Linear Time* (the proof of Theorem 2) turning them into the explicit
bounds of `PartitionStatement` (`Arboricity/Statement/Main.lean`):

* Total flow arcs: `≤ C * (m * lg k * lg m ^ 2)`.
* Total other work: `≤ C * (n + m * lg k * lg m ^ 2 + 1)`.
-/

@[expose] public section

namespace Arboricity.Full

open Multigraph

/-! ## Explicit bound functions assumed of the subroutines -/

/-- Assumed bound on total flow arcs of a call to Theorem 4 on a graph with `n` vertices, `m`
edges, `k` colors, parameter `t`, and vertex set of size `d`: `C * ((m + k * t * d) * lg n)`. -/
def addArcsBound (C n m k t d : ℕ) : ℕ :=
  C * ((m + k * t * d) * lg n)

/-- Assumed bound on other work of a call to Theorem 4:
`C * ((n + m + k * t * d) * lg n + 1)`. -/
def addWorkBound (C n m k t d : ℕ) : ℕ :=
  C * ((n + m + k * t * d) * lg n + 1)

/-- Assumed bound on work of a call to Theorem 5 (`ReduceDensity`, no flow calls):
`C * (m + k * n + 1)`. -/
def reduceWorkBound (C n m k : ℕ) : ℕ :=
  C * (m + k * n + 1)

/-- Assumed bound on work of Lemma 6.1 part (1) (`k ≥ m`, no flow calls): `C * (m + 1)`. -/
def peelDirectWorkBound (C m : ℕ) : ℕ :=
  C * (m + 1)

/-- Assumed bound on work of Lemma 6.1 part (2) (peeling + building `G'` + extending the coloring,
no flow calls): `C * (n + m + 1)`. -/
def peelWorkBound (C n m : ℕ) : ℕ :=
  C * (n + m + 1)

/-- Assumed bound on per-round overhead in Algorithm 4 (checking uncolored edges in Step 1 and
scanning `G'` to build `H = G' - A` and check meeting edges in Step 3): `C * (n + m + 1)`. -/
def roundOverheadBound (C n m : ℕ) : ℕ :=
  C * (n + m + 1)

/-- Explicit overall constant for `PartitionStatement` from the subroutine constants:
`C₁` (Lemma 6.1 part 1), `C₂` (Lemma 6.1 part 2), `C₀` (per-round scan), `C₄` (Theorem 4 arcs),
`C₄'` (Theorem 4 other work), and `C₅` (Theorem 5 work). -/
def partitionConst (C₁ C₂ C₀ C₄ C₄' C₅ : ℕ) : ℕ :=
  max C₁ (C₂ + 388 * C₄ + 2 * (198 * C₄' + 4 * C₅ + 3 * C₀))

/-! ## Per-call and per-round bounds -/

lemma k_mul_t_mul_d_le {n' m' k t d : ℕ}
    (hkn : k * n' ≤ 2 * m') (htd : t * d ≤ 48 * n' * lg k) :
    k * t * d ≤ 96 * m' * lg k := by
  calc k * t * d = k * (t * d) := by ring
    _ ≤ k * (48 * n' * lg k) := Nat.mul_le_mul_left k htd
    _ = 48 * (k * n') * lg k := by ring
    _ ≤ 48 * (2 * m') * lg k := Nat.mul_le_mul_right (lg k) (Nat.mul_le_mul_left 48 hkn)
    _ = 96 * m' * lg k := by ring

lemma addArcsBound_le {C₄ n' m' k t d nH mH dH : ℕ}
    (hkn : k * n' ≤ 2 * m') (htd : t * d ≤ 48 * n' * lg k)
    (hnH : nH ≤ n') (hmH : mH ≤ m') (hdH : dH ≤ d) :
    addArcsBound C₄ nH mH k t dH ≤ 97 * C₄ * (m' * lg k * lg n') := by
  unfold addArcsBound
  have hktd : k * t * dH ≤ 96 * m' * lg k :=
    le_trans (Nat.mul_le_mul_left (k * t) hdH) (k_mul_t_mul_d_le hkn htd)
  have hlgk : 1 ≤ lg k := lg_pos k
  have hm_le : mH ≤ m' * lg k := le_trans hmH (Nat.le_mul_of_pos_right m' hlgk)
  have hsum : mH + k * t * dH ≤ 97 * (m' * lg k) := by
    calc mH + k * t * dH ≤ m' * lg k + 96 * m' * lg k := Nat.add_le_add hm_le hktd
      _ = 97 * (m' * lg k) := by ring
  have hlgn : lg nH ≤ lg n' := lg_mono hnH
  calc C₄ * ((mH + k * t * dH) * lg nH)
      ≤ C₄ * ((97 * (m' * lg k)) * lg n') :=
        Nat.mul_le_mul_left C₄ (Nat.mul_le_mul hsum hlgn)
    _ = 97 * C₄ * (m' * lg k * lg n') := by ring

lemma addWorkBound_le {C₄' n' m' k t d nH mH dH : ℕ}
    (hn2 : 2 ≤ n') (hkn : k * n' ≤ 2 * m') (hnm : n' ≤ m') (htd : t * d ≤ 48 * n' * lg k)
    (hnH : nH ≤ n') (hmH : mH ≤ m') (hdH : dH ≤ d) :
    addWorkBound C₄' nH mH k t dH ≤ 99 * C₄' * (m' * lg k * lg n') := by
  unfold addWorkBound
  have hktd : k * t * dH ≤ 96 * m' * lg k :=
    le_trans (Nat.mul_le_mul_left (k * t) hdH) (k_mul_t_mul_d_le hkn htd)
  have hlgk : 1 ≤ lg k := lg_pos k
  have hlgn' : 1 ≤ lg n' := lg_pos n'
  have hn_le : nH ≤ m' * lg k := le_trans (le_trans hnH hnm) (Nat.le_mul_of_pos_right m' hlgk)
  have hm_le : mH ≤ m' * lg k := le_trans hmH (Nat.le_mul_of_pos_right m' hlgk)
  have hsum : nH + mH + k * t * dH ≤ 98 * (m' * lg k) := by
    calc nH + mH + k * t * dH ≤ m' * lg k + m' * lg k + 96 * m' * lg k :=
          Nat.add_le_add (Nat.add_le_add hn_le hm_le) hktd
      _ = 98 * (m' * lg k) := by ring
  have hone : 1 ≤ m' * lg k * lg n' := by
    have hm1 : 1 ≤ m' := by omega
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ m' * lg k * lg n' := Nat.mul_le_mul (Nat.mul_le_mul hm1 hlgk) hlgn'
  have hlgn : lg nH ≤ lg n' := lg_mono hnH
  calc C₄' * ((nH + mH + k * t * dH) * lg nH + 1)
      ≤ C₄' * ((98 * (m' * lg k)) * lg n' + m' * lg k * lg n') :=
        Nat.mul_le_mul_left C₄' (Nat.add_le_add (Nat.mul_le_mul hsum hlgn) hone)
    _ = 99 * C₄' * (m' * lg k * lg n') := by ring

lemma reduceWorkBound_le {C₅ n' m' k : ℕ}
    (hn2 : 2 ≤ n') (hkn : k * n' ≤ 2 * m') (hnm : n' ≤ m') :
    reduceWorkBound C₅ n' m' k ≤ 4 * C₅ * (m' * lg k * lg n') := by
  unfold reduceWorkBound
  have hlgk : 1 ≤ lg k := lg_pos k
  have hlgn' : 1 ≤ lg n' := lg_pos n'
  have hm1 : 1 ≤ m' := by omega
  have h1 : m' + k * n' + 1 ≤ 4 * m' := by omega
  have h2 : m' ≤ m' * lg k * lg n' := by
    calc m' = m' * 1 * 1 := by ring
      _ ≤ m' * lg k * lg n' := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hlgk) hlgn'
  calc C₅ * (m' + k * n' + 1)
      ≤ C₅ * (4 * m') := Nat.mul_le_mul_left C₅ h1
    _ = 4 * C₅ * m' := by ring
    _ ≤ 4 * C₅ * (m' * lg k * lg n') := Nat.mul_le_mul_left (4 * C₅) h2

lemma roundOverheadBound_le {C₀ n' m' k : ℕ}
    (hn2 : 2 ≤ n') (hnm : n' ≤ m') :
    roundOverheadBound C₀ n' m' ≤ 3 * C₀ * (m' * lg k * lg n') := by
  unfold roundOverheadBound
  have hlgk : 1 ≤ lg k := lg_pos k
  have hlgn' : 1 ≤ lg n' := lg_pos n'
  have h1 : n' + m' + 1 ≤ 3 * m' := by omega
  have h2 : m' ≤ m' * lg k * lg n' := by
    calc m' = m' * 1 * 1 := by ring
      _ ≤ m' * lg k * lg n' := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hlgk) hlgn'
  calc C₀ * (n' + m' + 1)
      ≤ C₀ * (3 * m') := Nat.mul_le_mul_left C₀ h1
    _ = 3 * C₀ * m' := by ring
    _ ≤ 3 * C₀ * (m' * lg k * lg n') := Nat.mul_le_mul_left (3 * C₀) h2

/-- Flow arcs in one round (Step 1 on `G'` plus at most one Step 3 call on `H ⊆ G'`):
at most `194 * C₄ * (m' * lg k * lg n')`. -/
lemma oneRound_arcs_le {C₄ n' m' k t d nH mH dH : ℕ}
    (hkn : k * n' ≤ 2 * m') (htd : t * d ≤ 48 * n' * lg k)
    (hnH : nH ≤ n') (hmH : mH ≤ m') (hdH : dH ≤ d) :
    addArcsBound C₄ n' m' k t d + addArcsBound C₄ nH mH k t dH ≤
      194 * C₄ * (m' * lg k * lg n') := by
  have h1 := addArcsBound_le (C₄ := C₄) hkn htd le_rfl le_rfl le_rfl
  have h2 := addArcsBound_le (C₄ := C₄) hkn htd hnH hmH hdH
  calc addArcsBound C₄ n' m' k t d + addArcsBound C₄ nH mH k t dH
      ≤ 97 * C₄ * (m' * lg k * lg n') + 97 * C₄ * (m' * lg k * lg n') := Nat.add_le_add h1 h2
    _ = 194 * C₄ * (m' * lg k * lg n') := by ring

/-- Other work in one round (Step 1 Theorem 4 + Step 2 Theorem 5 + Step 3 Theorem 4 + overhead):
at most `(198 * C₄' + 4 * C₅ + 3 * C₀) * (m' * lg k * lg n')`. -/
lemma oneRound_work_le {C₀ C₄' C₅ n' m' k t d nH mH dH : ℕ}
    (hn2 : 2 ≤ n') (hkn : k * n' ≤ 2 * m') (hnm : n' ≤ m') (htd : t * d ≤ 48 * n' * lg k)
    (hnH : nH ≤ n') (hmH : mH ≤ m') (hdH : dH ≤ d) :
    addWorkBound C₄' n' m' k t d + reduceWorkBound C₅ n' m' k +
      addWorkBound C₄' nH mH k t dH + roundOverheadBound C₀ n' m' ≤
      (198 * C₄' + 4 * C₅ + 3 * C₀) * (m' * lg k * lg n') := by
  have h1 := addWorkBound_le (C₄' := C₄') hn2 hkn hnm htd le_rfl le_rfl le_rfl
  have h2 := reduceWorkBound_le (C₅ := C₅) hn2 hkn hnm
  have h3 := addWorkBound_le (C₄' := C₄') hn2 hkn hnm htd hnH hmH hdH
  have h4 := roundOverheadBound_le (C₀ := C₀) (k := k) hn2 hnm
  calc addWorkBound C₄' n' m' k t d + reduceWorkBound C₅ n' m' k +
        addWorkBound C₄' nH mH k t dH + roundOverheadBound C₀ n' m'
      ≤ 99 * C₄' * (m' * lg k * lg n') + 4 * C₅ * (m' * lg k * lg n') +
          99 * C₄' * (m' * lg k * lg n') + 3 * C₀ * (m' * lg k * lg n') := by omega
    _ = (198 * C₄' + 4 * C₅ + 3 * C₀) * (m' * lg k * lg n') := by ring

/-! ## Summing across all rounds (Section 6.3) -/

private lemma list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

/-- Summing a per-round bound `B * (m' * lg k * lg n')` over at most `⌈log₂ n'⌉` rounds gives
`2 * B * (m * lg k * lg m ^ 2)` when `2 ≤ n' ≤ m' ≤ m`. -/
lemma sum_over_rounds_le {B n' m' m k : ℕ} {perRound : List ℕ}
    (hn2 : 2 ≤ n') (hnm : n' ≤ m') (hm'm : m' ≤ m)
    (hlen : perRound.length ≤ Nat.clog 2 n')
    (hbound : ∀ x ∈ perRound, x ≤ B * (m' * lg k * lg n')) :
    perRound.sum ≤ 2 * B * (m * lg k * lg m ^ 2) := by
  have hclog : Nat.clog 2 n' ≤ 2 * lg n' := clog_le_two_mul_lg (by omega)
  have hlgn_le : lg n' ≤ lg m := lg_mono (le_trans hnm hm'm)
  calc perRound.sum
      ≤ perRound.length * (B * (m' * lg k * lg n')) := list_sum_le_length_mul hbound
    _ ≤ (2 * lg n') * (B * (m' * lg k * lg n')) :=
        Nat.mul_le_mul_right _ (le_trans hlen hclog)
    _ = 2 * B * (m' * lg k * (lg n' * lg n')) := by ring
    _ ≤ 2 * B * (m * lg k * (lg m * lg m)) := by
        refine Nat.mul_le_mul_left (2 * B) ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (lg k) hm'm)
          (Nat.mul_le_mul hlgn_le hlgn_le)
    _ = 2 * B * (m * lg k * lg m ^ 2) := by ring

/-- Total flow arcs across all rounds of Algorithm 4 on `G'` (`2 ≤ n' ≤ m' ≤ m`):
at most `388 * C₄ * (m * lg k * lg m ^ 2)`. -/
lemma allRounds_arcs_le {C₄ n' m' m k : ℕ} {roundArcs : List ℕ}
    (hn2 : 2 ≤ n') (hnm : n' ≤ m') (hm'm : m' ≤ m)
    (hlen : roundArcs.length ≤ Nat.clog 2 n')
    (hbound : ∀ x ∈ roundArcs, x ≤ 194 * C₄ * (m' * lg k * lg n')) :
    roundArcs.sum ≤ 388 * C₄ * (m * lg k * lg m ^ 2) := by
  calc roundArcs.sum
      ≤ 2 * (194 * C₄) * (m * lg k * lg m ^ 2) := sum_over_rounds_le hn2 hnm hm'm hlen hbound
    _ = 388 * C₄ * (m * lg k * lg m ^ 2) := by ring

/-- Total other work across all rounds of Algorithm 4 on `G'` (`2 ≤ n' ≤ m' ≤ m`):
at most `2 * (198 * C₄' + 4 * C₅ + 3 * C₀) * (m * lg k * lg m ^ 2)`. -/
lemma allRounds_work_le {C₀ C₄' C₅ n' m' m k : ℕ} {roundWork : List ℕ}
    (hn2 : 2 ≤ n') (hnm : n' ≤ m') (hm'm : m' ≤ m)
    (hlen : roundWork.length ≤ Nat.clog 2 n')
    (hbound : ∀ x ∈ roundWork, x ≤ (198 * C₄' + 4 * C₅ + 3 * C₀) * (m' * lg k * lg n')) :
    roundWork.sum ≤ 2 * (198 * C₄' + 4 * C₅ + 3 * C₀) * (m * lg k * lg m ^ 2) :=
  sum_over_rounds_le hn2 hnm hm'm hlen hbound

/-! ## Overall Theorem 2 bounds in the shape of `PartitionStatement` -/

/-- Case 1 (`k ≥ m`): `0` flow arcs and `peelDirectWorkBound C₁ m` other work fit inside
`partitionConst`. -/
lemma partition_totals_direct {C₁ C₂ C₀ C₄ C₄' C₅ n m k : ℕ} :
    0 ≤ partitionConst C₁ C₂ C₀ C₄ C₄' C₅ * (m * lg k * lg m ^ 2) ∧
    peelDirectWorkBound C₁ m ≤
      partitionConst C₁ C₂ C₀ C₄ C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  refine ⟨Nat.zero_le _, ?_⟩
  unfold peelDirectWorkBound partitionConst
  have hlg : 1 ≤ lg k * lg m ^ 2 := by
    have h1 := lg_pos k; have h2 := lg_pos m
    calc 1 = 1 * (1 * 1) := by ring
      _ ≤ lg k * (lg m * lg m) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      _ = lg k * lg m ^ 2 := by ring
  have hm : m ≤ m * lg k * lg m ^ 2 := by
    calc m = m * 1 := by ring
      _ ≤ m * (lg k * lg m ^ 2) := Nat.mul_le_mul_left m hlg
      _ = m * lg k * lg m ^ 2 := by ring
  exact Nat.mul_le_mul (le_max_left _ _) (by omega)

/-- Case 2 with `G'` empty: `0` flow arcs and `peelWorkBound C₂ n m` other work fit inside
`partitionConst`. -/
lemma partition_totals_empty {C₁ C₂ C₀ C₄ C₄' C₅ n m k : ℕ} :
    0 ≤ partitionConst C₁ C₂ C₀ C₄ C₄' C₅ * (m * lg k * lg m ^ 2) ∧
    peelWorkBound C₂ n m ≤
      partitionConst C₁ C₂ C₀ C₄ C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  refine ⟨Nat.zero_le _, ?_⟩
  unfold peelWorkBound partitionConst
  have hlg : 1 ≤ lg k * lg m ^ 2 := by
    have h1 := lg_pos k; have h2 := lg_pos m
    calc 1 = 1 * (1 * 1) := by ring
      _ ≤ lg k * (lg m * lg m) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      _ = lg k * lg m ^ 2 := by ring
  have hm : m ≤ m * lg k * lg m ^ 2 := by
    calc m = m * 1 := by ring
      _ ≤ m * (lg k * lg m ^ 2) := Nat.mul_le_mul_left m hlg
      _ = m * lg k * lg m ^ 2 := by ring
  have hC : C₂ ≤ max C₁ (C₂ + 388 * C₄ + 2 * (198 * C₄' + 4 * C₅ + 3 * C₀)) :=
    le_trans (by omega) (le_max_right _ _)
  exact Nat.mul_le_mul hC (by omega)

/-- Case 2 with `G'` nonempty: combining Lemma 6.1's `peelWorkBound C₂ n m` with the round totals
of Algorithm 4 gives the exact bounds of `PartitionStatement`:
`(L.map fun N => N.arcs.length).sum ≤ C * (m * lg k * lg m ^ 2)` and
`otherWork + D * flowCost ≤ C * (n + m * lg k * lg m ^ 2 + 1) + D * flowCost`. -/
lemma partition_totals_nonempty {C₁ C₂ C₀ C₄ C₄' C₅ D n m k totalArcs roundsWork flowCost : ℕ}
    (harcs : totalArcs ≤ 388 * C₄ * (m * lg k * lg m ^ 2))
    (hwork : roundsWork ≤ 2 * (198 * C₄' + 4 * C₅ + 3 * C₀) * (m * lg k * lg m ^ 2)) :
    let C := partitionConst C₁ C₂ C₀ C₄ C₄' C₅
    totalArcs ≤ C * (m * lg k * lg m ^ 2) ∧
    peelWorkBound C₂ n m + roundsWork + D * flowCost ≤
      C * (n + m * lg k * lg m ^ 2 + 1) + D * flowCost := by
  intro C
  have hlg : 1 ≤ lg k * lg m ^ 2 := by
    have h1 := lg_pos k; have h2 := lg_pos m
    calc 1 = 1 * (1 * 1) := by ring
      _ ≤ lg k * (lg m * lg m) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      _ = lg k * lg m ^ 2 := by ring
  have hm : m ≤ m * lg k * lg m ^ 2 := by
    calc m = m * 1 := by ring
      _ ≤ m * (lg k * lg m ^ 2) := Nat.mul_le_mul_left m hlg
      _ = m * lg k * lg m ^ 2 := by ring
  have hC_arcs : 388 * C₄ ≤ C := le_trans (by omega) (le_max_right _ _)
  have hC_work : C₂ + 2 * (198 * C₄' + 4 * C₅ + 3 * C₀) ≤ C :=
    le_trans (by omega) (le_max_right _ _)
  refine ⟨le_trans harcs (Nat.mul_le_mul_right _ hC_arcs), ?_⟩
  refine Nat.add_le_add_right ?_ (D * flowCost)
  set X := n + m * lg k * lg m ^ 2 + 1
  have hpeel : peelWorkBound C₂ n m ≤ C₂ * X := Nat.mul_le_mul_left C₂ (by omega)
  have hrw : roundsWork ≤ 2 * (198 * C₄' + 4 * C₅ + 3 * C₀) * X :=
    le_trans hwork (Nat.mul_le_mul_left _ (by omega))
  calc peelWorkBound C₂ n m + roundsWork
      ≤ C₂ * X + 2 * (198 * C₄' + 4 * C₅ + 3 * C₀) * X := Nat.add_le_add hpeel hrw
    _ = (C₂ + 2 * (198 * C₄' + 4 * C₅ + 3 * C₀)) * X := by ring
    _ ≤ C * X := Nat.mul_le_mul_right X hC_work

/-! ## Output formatting helpers for `IsPartitionAnswer` -/

lemma isPartitionAnswer_of_coloring {G : Multigraph} {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsColoring k c) :
    G.IsPartitionAnswer k (1 :: (List.range G.m).map c) :=
  Or.inl ⟨c, hc, rfl⟩

lemma isPartitionAnswer_of_violatingSet {G : Multigraph} {k : ℕ} {S : Finset ℕ}
    (hS : G.IsViolatingSet k S) :
    G.IsPartitionAnswer k (0 :: S.sort (· ≤ ·)) := by
  refine Or.inr ⟨S.sort (· ≤ ·), Finset.sort_nodup _ _, ?_, rfl⟩
  have heq : (S.sort (· ≤ ·)).toFinset = S := by
    ext v; simp
  rwa [heq]

end Arboricity.Full
