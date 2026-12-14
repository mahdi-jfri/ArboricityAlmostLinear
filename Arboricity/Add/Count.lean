module

public import Arboricity.Add.CallSize
public import Arboricity.Full.PartitionBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Lemma 4.6: Potential, recursive accounting, and Section 4 bounds

This file completes the formalization of **Lemma 4.6** (Section 4.4),
building on the per-call size, child-edge, depth, and block-update bounds in
`Arboricity/Add/CallSize.lean` (re-exported publicly):

* **Inductive potential (`callPotential`)**: for a call with `L = ⌈log₂ |U|⌉`, `old` old edges,
  `new` new edges, and constants `a ≥ c`, `b ≥ 2a + c`, we define
  `Φ = a · (old + new · (L + 1)) + b · k · t · |U| · (L + 1)`.
  This potential encodes the paper's per-depth accounting in a form suited to induction over calls:
  - each new edge is partitioned disjointly between the two children, so it appears at most once
    per depth across the `L + 1` remaining depths and contributes `a` per depth (`a · new · (L + 1)`);
  - each call's `old` edges pay `a · old` at the current depth and are replaced in the two children
    by at most `2 k t |U|` old edges at depth `L - 1`, whose `2 a k t |U|` charge plus the call's
    `c |U|` vertex-group work is absorbed by the `b k t |U|` term released when `L` drops by `1`
    (using `b ≥ 2a + c`).
  At the top level, `Φ ≤ C · (m + kt|D|) · (lg n + 1)` and `Φ ≤ addArcsBound (3 · max a b) n m k t |D|`.
  The same potential bounds both non-merge work and flow arcs (each call's Theorem 3 network has
  `O(s)` arcs).
* **`lemma_4_6` and `lemma_4_6_exec`**: combine the per-call `H.m ≤ G.m` bound, `callPotential`,
  the `≤ 2|U| - 1` call-count bound, the `O(n log n)` block-name update bound, and the `O(n + m)`
  initialization and final scan into `addArcsBound` and `addWorkBound`
  (`Arboricity/Full/PartitionBounds.lean`), both in algebraic form and over the recursive
  execution relation `CallCostExec` (wired to `CallExec` and `lemma_4_3`).
-/

@[expose] public section

namespace Arboricity.Add

open Multigraph Arboricity.Full

/-! ## 5. Potential for the program's induction -/

/-- Inductive potential of a recursive call with group size `u = |U|`, `old` old edges, and `new`
new edges (`L = ⌈log₂ u⌉`):
`Φ = a · (old + new · (L + 1)) + b · k · t · u · (L + 1)`. -/
def callPotential (a b k t u old new : ℕ) : ℕ :=
  let L := Nat.clog 2 u
  a * (old + new * (L + 1)) + b * k * t * u * (L + 1)

/-- Base case (leaf call with no recursive children): own work `≤ c · (u + old + new)` is at most
`callPotential a b k t u old new` whenever `c ≤ a`, `c ≤ b`, `1 ≤ k`, `1 ≤ t`. -/
theorem callPotential_leaf {a b c k t u old new : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    c * (u + old + new) ≤ callPotential a b k t u old new := by
  unfold callPotential
  set L := Nat.clog 2 u
  have hkt : 1 ≤ k * t := Nat.mul_le_mul hk ht
  have hL : 1 ≤ L + 1 := Nat.succ_pos L
  have h1 : c * u ≤ b * k * t * u * (L + 1) := by
    calc c * u ≤ b * u := Nat.mul_le_mul_right u hb
      _ = b * 1 * u * 1 := by ring
      _ ≤ b * (k * t) * u * (L + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right u (Nat.mul_le_mul_left b hkt)) hL
      _ = b * k * t * u * (L + 1) := by ring
  have h2 : c * old ≤ a * old := Nat.mul_le_mul_right old ha
  have h3 : c * new ≤ a * (new * (L + 1)) := by
    calc c * new ≤ a * new := Nat.mul_le_mul_right new ha
      _ = a * (new * 1) := by ring
      _ ≤ a * (new * (L + 1)) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left new hL)
  calc c * (u + old + new)
      = c * u + c * old + c * new := by ring
    _ ≤ b * k * t * u * (L + 1) + a * old + a * (new * (L + 1)) := by omega
    _ = a * (old + new * (L + 1)) + b * k * t * u * (L + 1) := by ring

/-- Dividing call (two recursive children): own work `c · (u + old + new)` plus both children's
potentials is at most the parent's potential `callPotential a b k t u old new`, whenever
`c ≤ a`, `2 * a + c ≤ b`, `1 ≤ k`, `1 ≤ t`, `old₁, old₂ ≤ k * t * u`, `new₁ + new₂ ≤ new`,
`u₁ + u₂ = u`, and `⌈log₂ u_i⌉ + 1 ≤ ⌈log₂ u⌉`. -/
theorem callPotential_divide {a b c k t u old new u₁ old₁ new₁ u₂ old₂ new₂ : ℕ}
    (ha : c ≤ a) (hb : 2 * a + c ≤ b) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hold₁ : old₁ ≤ k * t * u) (hold₂ : old₂ ≤ k * t * u)
    (hnew : new₁ + new₂ ≤ new) (hu : u₁ + u₂ = u)
    (hL₁ : Nat.clog 2 u₁ + 1 ≤ Nat.clog 2 u)
    (hL₂ : Nat.clog 2 u₂ + 1 ≤ Nat.clog 2 u) :
    c * (u + old + new) +
      callPotential a b k t u₁ old₁ new₁ +
      callPotential a b k t u₂ old₂ new₂ ≤
    callPotential a b k t u old new := by
  unfold callPotential
  set L := Nat.clog 2 u
  set L₁ := Nat.clog 2 u₁
  set L₂ := Nat.clog 2 u₂
  have hkt : 1 ≤ k * t := Nat.mul_le_mul hk ht
  have hold_sum : a * old₁ + a * old₂ ≤ 2 * a * (k * t * u) := by
    calc a * old₁ + a * old₂
        ≤ a * (k * t * u) + a * (k * t * u) :=
          Nat.add_le_add (Nat.mul_le_mul_left a hold₁) (Nat.mul_le_mul_left a hold₂)
      _ = 2 * a * (k * t * u) := by ring
  have hnew_sum : c * new + a * (new₁ * (L₁ + 1)) + a * (new₂ * (L₂ + 1)) ≤
      a * (new * (L + 1)) := by
    have h1 : new₁ * (L₁ + 1) + new₂ * (L₂ + 1) ≤ new * L := by
      calc new₁ * (L₁ + 1) + new₂ * (L₂ + 1)
          ≤ new₁ * L + new₂ * L :=
            Nat.add_le_add (Nat.mul_le_mul_left new₁ hL₁) (Nat.mul_le_mul_left new₂ hL₂)
        _ = (new₁ + new₂) * L := by ring
        _ ≤ new * L := Nat.mul_le_mul_right L hnew
    calc c * new + a * (new₁ * (L₁ + 1)) + a * (new₂ * (L₂ + 1))
        = c * new + a * (new₁ * (L₁ + 1) + new₂ * (L₂ + 1)) := by ring
      _ ≤ a * new + a * (new * L) :=
          Nat.add_le_add (Nat.mul_le_mul_right new ha) (Nat.mul_le_mul_left a h1)
      _ = a * (new * (L + 1)) := by ring
  have hu_sum : b * k * t * u₁ * (L₁ + 1) + b * k * t * u₂ * (L₂ + 1) ≤
      b * k * t * u * L := by
    calc b * k * t * u₁ * (L₁ + 1) + b * k * t * u₂ * (L₂ + 1)
        ≤ b * k * t * u₁ * L + b * k * t * u₂ * L :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hL₁) (Nat.mul_le_mul_left _ hL₂)
      _ = b * k * t * (u₁ + u₂) * L := by ring
      _ = b * k * t * u * L := by rw [hu]
  have hcu : c * u ≤ c * (k * t * u) := by
    calc c * u = c * (1 * u) := by ring
      _ ≤ c * ((k * t) * u) := Nat.mul_le_mul_left c (Nat.mul_le_mul_right u hkt)
      _ = c * (k * t * u) := by ring
  have hb_step : c * u + (a * old₁ + a * old₂) +
      (b * k * t * u₁ * (L₁ + 1) + b * k * t * u₂ * (L₂ + 1)) ≤
      b * k * t * u * (L + 1) := by
    calc c * u + (a * old₁ + a * old₂) +
          (b * k * t * u₁ * (L₁ + 1) + b * k * t * u₂ * (L₂ + 1))
        ≤ c * (k * t * u) + 2 * a * (k * t * u) + b * k * t * u * L := by omega
      _ = (2 * a + c) * (k * t * u) + b * k * t * u * L := by ring
      _ ≤ b * (k * t * u) + b * k * t * u * L :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _
      _ = b * k * t * u * (L + 1) := by ring
  have hcold : c * old ≤ a * old := Nat.mul_le_mul_right old ha
  calc c * (u + old + new) +
        (a * (old₁ + new₁ * (L₁ + 1)) + b * k * t * u₁ * (L₁ + 1)) +
        (a * (old₂ + new₂ * (L₂ + 1)) + b * k * t * u₂ * (L₂ + 1))
      = c * old +
        (c * new + a * (new₁ * (L₁ + 1)) + a * (new₂ * (L₂ + 1))) +
        (c * u + (a * old₁ + a * old₂) +
          (b * k * t * u₁ * (L₁ + 1) + b * k * t * u₂ * (L₂ + 1))) := by ring
    _ ≤ a * old + a * (new * (L + 1)) + b * k * t * u * (L + 1) := by omega
    _ = a * (old + new * (L + 1)) + b * k * t * u * (L + 1) := by ring

/-- Concrete dividing-call specialization using `step6Child1Input` and `step6Child2Input` directly:
plugs Parts 2 and 5 together in one lemma for the program's induction. -/
theorem callPotential_step6 {G : Multigraph} (hG : G.IsValid) {a b c k t : ℕ}
    {st st₁ : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (ha : c ≤ a) (hb : 2 * a + c ≤ b) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hU2 : 2 ≤ inp.U.length) (hX_le : out.X.card ≤ t * inp.U.length)
    (href : Refines G st.blk st₁.blk) {ret₁ : Finset ℕ}
    (hret_lt : ∀ j ∈ ret₁, j < G.m)
    (hret_col : ∀ j ∈ ret₁, 1 ≤ st₁.col j ∧ st₁.col j ≤ k)
    (hret_in : ∀ j ∈ ret₁, edgeInsideBlocks G st₁.blk
      (resultingBlocks G st st₁ (step6Child1Input G st inp out.X)) j)
    (hret_bet : ∀ j ∈ ret₁, edgeBetweenBlocks G st₁.blk j)
    (hret_forest : ∀ i, 1 ≤ i → i ≤ k →
      (G.mapVerts st₁.blk).IsForest {j | j ∈ ret₁ ∧ st₁.col j = i}) :
    let c1 := step6Child1Input G st inp out.X
    let c2 := step6Child2Input G st st₁ inp out.X ret₁
    c * (inp.U.length + inp.oldEdges.card + inp.newEdges.card) +
      callPotential a b k t c1.U.length c1.oldEdges.card c1.newEdges.card +
      callPotential a b k t c2.U.length c2.oldEdges.card c2.newEdges.card ≤
    callPotential a b k t inp.U.length inp.oldEdges.card inp.newEdges.card := by
  have h1 := (step6Child1_oldEdges_card_le hG hpre out hX_le).2
  have h2 := (step6Child2_oldEdges_card_le hG hpre out hU2 hX_le href
    hret_lt hret_col hret_in hret_bet hret_forest).2
  have hnew := (step6_children_newEdges_disjoint G st st₁ inp out.X ret₁).2.2.2
  have hhalves := halves_clog_lt hU2
  have hsumU := firstHalf_add_secondHalf_length inp.U
  exact callPotential_divide ha hb hk ht h1 h2 hnew hsumU hhalves.2.2.1 hhalves.2.2.2

/-- Top-level potential bound: when `old + new ≤ m` and `d ≤ n` (`1 ≤ n`),
`Φ ≤ 2 * max a b * (m + k * t * d) * (lg n + 1)` and
`Φ ≤ 3 * max a b * ((m + k * t * d) * lg n) = addArcsBound (3 * max a b) n m k t d`. -/
theorem callPotential_top_le {a b k t n m d old new : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n) (hm : old + new ≤ m) :
    callPotential a b k t d old new ≤ 2 * max a b * (m + k * t * d) * (lg n + 1) ∧
    callPotential a b k t d old new ≤ addArcsBound (3 * max a b) n m k t d := by
  unfold callPotential addArcsBound
  have hclog_d : Nat.clog 2 d ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hd
  have hclog_n : Nat.clog 2 n ≤ 2 * lg n := clog_le_two_mul_lg hn
  have hlg : 1 ≤ lg n := lg_pos n
  have hL_le1 : Nat.clog 2 d + 1 ≤ 2 * (lg n + 1) := by omega
  have hL_le2 : Nat.clog 2 d + 1 ≤ 3 * lg n := by omega
  have hbase : a * (old + new * (Nat.clog 2 d + 1)) + b * k * t * d * (Nat.clog 2 d + 1) ≤
      max a b * (m + k * t * d) * (Nat.clog 2 d + 1) := by
    have h1 : old + new * (Nat.clog 2 d + 1) ≤ m * (Nat.clog 2 d + 1) := by
      have hold_le : old ≤ old * (Nat.clog 2 d + 1) := Nat.le_mul_of_pos_right old (Nat.succ_pos _)
      calc old + new * (Nat.clog 2 d + 1)
          ≤ old * (Nat.clog 2 d + 1) + new * (Nat.clog 2 d + 1) := Nat.add_le_add_right hold_le _
        _ = (old + new) * (Nat.clog 2 d + 1) := by ring
        _ ≤ m * (Nat.clog 2 d + 1) := Nat.mul_le_mul_right _ hm
    calc a * (old + new * (Nat.clog 2 d + 1)) + b * k * t * d * (Nat.clog 2 d + 1)
        ≤ max a b * (m * (Nat.clog 2 d + 1)) + max a b * (k * t * d) * (Nat.clog 2 d + 1) :=
          Nat.add_le_add
            (Nat.mul_le_mul (le_max_left a b) h1)
            (by
              calc b * k * t * d * (Nat.clog 2 d + 1)
                  = b * (k * t * d * (Nat.clog 2 d + 1)) := by ring
                _ ≤ max a b * (k * t * d * (Nat.clog 2 d + 1)) :=
                    Nat.mul_le_mul_right _ (le_max_right a b)
                _ = max a b * (k * t * d) * (Nat.clog 2 d + 1) := by ring)
      _ = max a b * (m + k * t * d) * (Nat.clog 2 d + 1) := by ring
  refine ⟨?_, ?_⟩
  · calc a * (old + new * (Nat.clog 2 d + 1)) + b * k * t * d * (Nat.clog 2 d + 1)
        ≤ max a b * (m + k * t * d) * (Nat.clog 2 d + 1) := hbase
      _ ≤ max a b * (m + k * t * d) * (2 * (lg n + 1)) := Nat.mul_le_mul_left _ hL_le1
      _ = 2 * max a b * (m + k * t * d) * (lg n + 1) := by ring
  · calc a * (old + new * (Nat.clog 2 d + 1)) + b * k * t * d * (Nat.clog 2 d + 1)
        ≤ max a b * (m + k * t * d) * (Nat.clog 2 d + 1) := hbase
      _ ≤ max a b * (m + k * t * d) * (3 * lg n) := Nat.mul_le_mul_left _ hL_le2
      _ = 3 * max a b * ((m + k * t * d) * lg n) := by ring

/-- For the top-level call input `topCallInput G D U`, `oldEdges` and `newEdges` are disjoint
subsets of `Finset.range G.m`, so `oldEdges.card + newEdges.card ≤ G.m`. -/
theorem topCallInput_edges_sum_le (G : Multigraph) (D : Finset ℕ) (U : List ℕ) :
    (topCallInput G D U).oldEdges.card + (topCallInput G D U).newEdges.card = G.m := by
  dsimp only [topCallInput]
  have hdisj : Disjoint
      ((Finset.range G.m).filter fun j => ¬ G.IsMeeting D j)
      ((Finset.range G.m).filter fun j => G.IsMeeting D j) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : ((Finset.range G.m).filter fun j => ¬ G.IsMeeting D j) ∪
      ((Finset.range G.m).filter fun j => G.IsMeeting D j) = Finset.range G.m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases h : G.IsMeeting D j <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-! ## 6. Lemma 4.6: Combined bounds in the shape of `addArcsBound` and `addWorkBound` -/

/-- **Lemma 4.6** (Flow arcs and running time, Section 4.4):
1. Every `Step2Graph` built in Step 2 has `H.m ≤ G.m`.
2. When `D = ∅` (`0` flow arcs and `C_empty * (n + m + 1)` work), the totals fit in
   `addArcsBound` and `addWorkBound`.
3. When `1 ≤ n` and `d ≤ n`, combining:
   - flow arcs bounded by `callPotential c_arc (3 * c_arc) k t d old new` (`old + new ≤ m`),
   - non-merge recursive work bounded by `callPotential c_work (3 * c_work) k t d old new`,
   - largest-block merge updates (`≤ c_upd * (n * lg n)` by `block_updates_bound`), and
   - initialization + final scan (`≤ C_setup * (n + m + 1)`),
   yields `addArcsBound (9 * c_arc) n m k t d` flow arcs and
   `addWorkBound (C_setup + c_upd + 9 * c_work) n m k t d` other work. -/
theorem lemma_4_6 {c_arc c_work c_upd C_setup : ℕ} :
    (∀ (G : Multigraph) (k : ℕ) (st : State) (inp : CallInput),
      CallPre G k st inp → ∀ sg : Step2Graph G st inp, sg.H.m ≤ G.m) ∧
    (∀ (n m k t d : ℕ),
      0 ≤ addArcsBound (9 * c_arc) n m k t d ∧
      C_setup * (n + m + 1) ≤ addWorkBound (C_setup + c_upd + 9 * c_work) n m k t d) ∧
    (∀ (n m k t d old new totalArcs recWork updWork : ℕ),
      1 ≤ n → d ≤ n → old + new ≤ m →
      totalArcs ≤ callPotential c_arc (3 * c_arc) k t d old new →
      recWork ≤ callPotential c_work (3 * c_work) k t d old new →
      updWork ≤ c_upd * (n * lg n) →
      totalArcs ≤ addArcsBound (9 * c_arc) n m k t d ∧
      C_setup * (n + m + 1) + recWork + updWork ≤
        addWorkBound (C_setup + c_upd + 9 * c_work) n m k t d) := by
  refine ⟨fun _ _ _ _ hpre sg => sg.m_le_G hpre, fun n m k t d => ?_, ?_⟩
  · refine ⟨Nat.zero_le _, ?_⟩
    unfold addWorkBound
    have hlg : 1 ≤ lg n := lg_pos n
    have h1 : n + m + 1 ≤ (n + m + k * t * d) * lg n + 1 := by
      have hnm : n + m ≤ (n + m + k * t * d) * lg n :=
        le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hlg)
      omega
    exact Nat.mul_le_mul (by omega) h1
  · intro n m k t d old new totalArcs recWork updWork hn hd hm harcs hrec hupd
    have hmax_a : max c_arc (3 * c_arc) = 3 * c_arc := max_eq_right (by omega)
    have hmax_w : max c_work (3 * c_work) = 3 * c_work := max_eq_right (by omega)
    have harcs_le : totalArcs ≤ addArcsBound (9 * c_arc) n m k t d := by
      have h := (callPotential_top_le (a := c_arc) (b := 3 * c_arc) (k := k) (t := t) hn hd hm).2
      rw [hmax_a] at h
      calc totalArcs ≤ callPotential c_arc (3 * c_arc) k t d old new := harcs
        _ ≤ addArcsBound (3 * (3 * c_arc)) n m k t d := h
        _ = addArcsBound (9 * c_arc) n m k t d := by unfold addArcsBound; ring
    refine ⟨harcs_le, ?_⟩
    unfold addWorkBound
    set X := (n + m + k * t * d) * lg n + 1
    have hlg : 1 ≤ lg n := lg_pos n
    have hsetup : C_setup * (n + m + 1) ≤ C_setup * X := by
      refine Nat.mul_le_mul_left C_setup ?_
      have hnm : n + m ≤ (n + m + k * t * d) * lg n :=
        le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hlg)
      omega
    have hrec_le : recWork ≤ 9 * c_work * X := by
      have h := (callPotential_top_le (a := c_work) (b := 3 * c_work) (k := k) (t := t) hn hd hm).2
      rw [hmax_w] at h
      unfold addArcsBound at h
      have hsub : (m + k * t * d) * lg n ≤ X := by
        have : (m + k * t * d) * lg n ≤ (n + m + k * t * d) * lg n :=
          Nat.mul_le_mul_right (lg n) (by omega)
        omega
      calc recWork ≤ callPotential c_work (3 * c_work) k t d old new := hrec
        _ ≤ 3 * (3 * c_work) * ((m + k * t * d) * lg n) := h
        _ = 9 * c_work * ((m + k * t * d) * lg n) := by ring
        _ ≤ 9 * c_work * X := Nat.mul_le_mul_left _ hsub
    have hupd_le : updWork ≤ c_upd * X := by
      have hsub : n * lg n ≤ X := by
        have : n * lg n ≤ (n + m + k * t * d) * lg n :=
          Nat.mul_le_mul_right (lg n) (by omega)
        omega
      exact le_trans hupd (Nat.mul_le_mul_left c_upd hsub)
    calc C_setup * (n + m + 1) + recWork + updWork
        ≤ C_setup * X + 9 * c_work * X + c_upd * X := by omega
      _ = (C_setup + c_upd + 9 * c_work) * X := by ring

/-- Execution relation mirroring `CallExec`, additionally tracking:
* Step 5's largest-block merge rule (`IsLargestBlock`) and updated-vertex sets `upds`,
* per-call flow arcs `arcs` (at most `c_arc · (old + new)` per call that builds `H`),
* per-call non-merge work `work` (at most `c_work · (|U| + old + new)` per call), and
* the total number of recursive calls `calls`. -/
inductive CallCostExec (G : Multigraph) (k t c_arc c_work : ℕ) :
    State → CallInput → State → Finset ℕ → ℕ → ℕ → ℕ → ℕ → List (Finset ℕ) → Prop
  | step1 {st inp ownWork} (hno : inp.newEdges = ∅)
      (hwork : ownWork ≤ c_work * (inp.U.length + inp.oldEdges.card + inp.newEdges.card)) :
      CallCostExec G k t c_arc c_work st inp st inp.oldEdges 0 0 ownWork 1 []
  | step4 {st inp ownArcs ownWork} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hnomiss : missingEdges out = ∅)
      (harcs : ownArcs ≤ c_arc * (inp.oldEdges.card + inp.newEdges.card))
      (hwork : ownWork ≤ c_work * (inp.U.length + inp.oldEdges.card + inp.newEdges.card)) :
      CallCostExec G k t c_arc c_work st inp (step4State out) (inp.oldEdges ∪ inp.newEdges) 0
        ownArcs ownWork 1 []
  | step5 {st inp ownArcs ownWork} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hmiss : (missingEdges out).Nonempty) (hmerge : shouldMerge t inp out.X)
      (rep : ℕ) (hrep : IsLargestBlock G st out.X rep)
      (harcs : ownArcs ≤ c_arc * (inp.oldEdges.card + inp.newEdges.card))
      (hwork : ownWork ≤ c_work * (inp.U.length + inp.oldEdges.card + inp.newEdges.card)) :
      CallCostExec G k t c_arc c_work st inp (step5State out rep) (step5Ret out)
        (step5Unfilled k inp) ownArcs ownWork 1 [updatedVerts G st out.X rep]
  | step6 {st inp ownArcs ownWork} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hmiss : (missingEdges out).Nonempty) (hdiv : ¬ shouldMerge t inp out.X)
      (harcs : ownArcs ≤ c_arc * (inp.oldEdges.card + inp.newEdges.card))
      (hwork : ownWork ≤ c_work * (inp.U.length + inp.oldEdges.card + inp.newEdges.card))
      {st₁ st₂ ret₁ ret₂ unfilled₁ unfilled₂ arcs₁ arcs₂ work₁ work₂ calls₁ calls₂ upds₁ upds₂}
      (hc₁ : CallCostExec G k t c_arc c_work (step6PreState out)
        (step6Child1Input G st inp out.X) st₁ ret₁ unfilled₁ arcs₁ work₁ calls₁ upds₁)
      (hc₂ : CallCostExec G k t c_arc c_work st₁
        (step6Child2Input G st st₁ inp out.X ret₁) st₂ ret₂ unfilled₂ arcs₂ work₂ calls₂ upds₂) :
      CallCostExec G k t c_arc c_work st inp st₂ (step6Ret G st inp out.X ret₂)
        (unfilled₁ + unfilled₂)
        (ownArcs + arcs₁ + arcs₂) (ownWork + work₁ + work₂) (1 + calls₁ + calls₂) (upds₁ ++ upds₂)

/-- Every `CallCostExec` forgets its accounting to a `CallExec`. -/
theorem CallCostExec.toCallExec {G : Multigraph} {k t c_arc c_work : ℕ}
    {st st' : State} {inp : CallInput} {ret : Finset ℕ} {unfilled arcs work calls : ℕ}
    {upds : List (Finset ℕ)}
    (h : CallCostExec G k t c_arc c_work st inp st' ret unfilled arcs work calls upds) :
    CallExec G k t st inp st' ret unfilled := by
  induction h with
  | step1 hno _ => exact .step1 hno
  | step4 hne out hnomiss _ _ => exact .step4 hne out hnomiss
  | step5 hne out hmiss hmerge rep hrep _ _ => exact .step5 hne out hmiss hmerge rep hrep.1
  | step6 hne out hmiss hdiv _ _ _ _ ih₁ ih₂ => exact .step6 hne out hmiss hdiv ih₁ ih₂

/-- Every `CallCostExec` produces a valid largest-block `MergeTrace`. -/
theorem CallCostExec.mergeTrace {G : Multigraph} {k t c_arc c_work : ℕ}
    {st st' : State} {inp : CallInput} {ret : Finset ℕ} {unfilled arcs work calls : ℕ}
    {upds : List (Finset ℕ)}
    (h : CallCostExec G k t c_arc c_work st inp st' ret unfilled arcs work calls upds) :
    MergeTrace G st st' upds := by
  induction h with
  | step1 _ _ => exact .unchanged rfl
  | step4 _ _ _ _ _ => exact .unchanged rfl
  | step5 _ _ _ _ _ hrep _ _ => exact .cons (.merge hrep rfl) (.unchanged rfl)
  | @step6 st₀ _ _ _ _ out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact (MergeTrace.of_blk_eq_left (st₀ := st₀) (st₁ := step6PreState out) rfl ih₁).append ih₂

/-- Inductive accounting over `CallCostExec`: bounds flow arcs and non-merge work by
`callPotential`, bounds the number of recursive calls by `2|U| - 1`, and gives `MergeTrace`. -/
theorem CallCostExec.bounds {G : Multigraph} (hG : G.IsValid) {k t c_arc c_work : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) {st st' : State} {inp : CallInput} {ret : Finset ℕ}
    {unfilled arcs work calls : ℕ} {upds : List (Finset ℕ)}
    (hpre : CallPre G k st inp)
    (h : CallCostExec G k t c_arc c_work st inp st' ret unfilled arcs work calls upds) :
    arcs ≤ callPotential c_arc (3 * c_arc) k t inp.U.length inp.oldEdges.card inp.newEdges.card ∧
    work ≤ callPotential c_work (3 * c_work) k t inp.U.length inp.oldEdges.card inp.newEdges.card ∧
    calls ≤ 2 * inp.U.length - 1 ∧
    MergeTrace G st st' upds := by
  refine ⟨?_, ?_, ?_, h.mergeTrace⟩
  · induction h with
    | step1 _ _ => exact Nat.zero_le _
    | step4 _ _ _ harcs _ | step5 _ _ _ _ _ _ harcs _ =>
      exact le_trans (le_trans harcs (Nat.mul_le_mul_left c_arc (by omega)))
        (callPotential_leaf le_rfl (by omega) hk ht)
    | @step6 st₀ inp₀ ownArcs _ _ out _ hdiv harcs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc₁ _ ih₁ ih₂ =>
      have hU2 : 2 ≤ inp₀.U.length := by
        have := hpre.U_length_pos; have hne1 : inp₀.U.length ≠ 1 := fun h => hdiv (Or.inl h); omega
      have hX_le : out.X.card ≤ t * inp₀.U.length := by
        have hnot : ¬ t * inp₀.U.length < out.X.card := fun h => hdiv (Or.inr h); omega
      have hpre₁ := step6_child1_pre hG hpre out hU2
      have hpost₁ := lemma_4_3 hG hk ht hpre₁ hc₁.toCallExec
      have hpre₂ := step6_child2_pre hG hpre out hU2 hpost₁
      have h1 := ih₁ hpre₁
      have h2 := ih₂ hpre₂
      have hstep := callPotential_step6 hG hpre out (a := c_arc) (b := 3 * c_arc) (c := c_arc)
        le_rfl (by omega) hk ht hU2 hX_le hpost₁.refines
        hpost₁.ret_lt_m hpost₁.ret_colored hpost₁.ret_inside hpost₁.ret_between hpost₁.ret_forest
      have hown : ownArcs ≤ c_arc * (inp₀.U.length + inp₀.oldEdges.card + inp₀.newEdges.card) :=
        le_trans harcs (Nat.mul_le_mul_left c_arc (by omega))
      omega
  · induction h with
    | step1 _ hwork | step4 _ _ _ _ hwork | step5 _ _ _ _ _ _ _ hwork =>
      exact le_trans hwork (callPotential_leaf le_rfl (by omega) hk ht)
    | @step6 st₀ inp₀ _ ownWork _ out _ hdiv _ hwork _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc₁ _ ih₁ ih₂ =>
      have hU2 : 2 ≤ inp₀.U.length := by
        have := hpre.U_length_pos; have hne1 : inp₀.U.length ≠ 1 := fun h => hdiv (Or.inl h); omega
      have hX_le : out.X.card ≤ t * inp₀.U.length := by
        have hnot : ¬ t * inp₀.U.length < out.X.card := fun h => hdiv (Or.inr h); omega
      have hpre₁ := step6_child1_pre hG hpre out hU2
      have hpost₁ := lemma_4_3 hG hk ht hpre₁ hc₁.toCallExec
      have hpre₂ := step6_child2_pre hG hpre out hU2 hpost₁
      have h1 := ih₁ hpre₁
      have h2 := ih₂ hpre₂
      have hstep := callPotential_step6 hG hpre out (a := c_work) (b := 3 * c_work) (c := c_work)
        le_rfl (by omega) hk ht hU2 hX_le hpost₁.refines
        hpost₁.ret_lt_m hpost₁.ret_colored hpost₁.ret_inside hpost₁.ret_between hpost₁.ret_forest
      omega
  · induction h with
    | step1 _ _ | step4 _ _ _ _ _ | step5 _ _ _ _ _ _ _ _ =>
      have := hpre.U_length_pos; omega
    | @step6 st₀ inp₀ _ _ _ out _ hdiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc₁ _ ih₁ ih₂ =>
      have hU2 : 2 ≤ inp₀.U.length := by
        have := hpre.U_length_pos; have hne1 : inp₀.U.length ≠ 1 := fun h => hdiv (Or.inl h); omega
      have hpre₁ := step6_child1_pre hG hpre out hU2
      have hpost₁ := lemma_4_3 hG hk ht hpre₁ hc₁.toCallExec
      have hpre₂ := step6_child2_pre hG hpre out hU2 hpost₁
      have h1 := ih₁ hpre₁
      have h2 := ih₂ hpre₂
      have hsum := firstHalf_add_secondHalf_length inp₀.U
      have hpos1 : 1 ≤ (firstHalf inp₀.U).length := hpre₁.U_length_pos
      have hpos2 : 1 ≤ (secondHalf inp₀.U).length := hpre₂.U_length_pos
      dsimp only [step6Child1Input, step6Child2Input] at h1 h2
      omega

/-- **Lemma 4.6** over a complete top-level execution `CallCostExec`: wires `lemma_4_3`,
`CallCostExec.bounds`, `block_updates_bound`, `topCall_pre`, and `lemma_4_6` into `addArcsBound`,
`addWorkBound`, and `calls ≤ 2|D| - 1`. -/
theorem lemma_4_6_exec {G : Multigraph} (hG : G.IsValid) (hn : 1 ≤ G.n) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    (hD : D ⊆ Finset.range G.n) (hc₀ : G.IsColoringOff k c₀ D)
    (hU_ne : U ≠ []) (hU_nd : U.Nodup) (hU_eq : U.toFinset = D)
    {c_arc c_work c_upd C_setup : ℕ} {st' : State} {ret : Finset ℕ}
    {unfilled arcs work calls : ℕ} {upds : List (Finset ℕ)}
    (hexec : CallCostExec G k t c_arc c_work (initState c₀) (topCallInput G D U)
      st' ret unfilled arcs work calls upds) :
    arcs ≤ addArcsBound (9 * c_arc) G.n G.m k t D.card ∧
    C_setup * (G.n + G.m + 1) + work + c_upd * (upds.map Finset.card).sum ≤
      addWorkBound (C_setup + c_upd + 9 * c_work) G.n G.m k t D.card ∧
    calls ≤ 2 * D.card - 1 ∧
    CallPost G k t (initState c₀) (topCallInput G D U) st' ret unfilled := by
  have hpre := topCall_pre hG hD hU_ne hU_nd hU_eq hc₀
  have ⟨harcs, hwork, hcalls, htr⟩ := hexec.bounds hG hk ht hpre
  have hlen : U.length = D.card := by rw [← hU_eq, List.toFinset_card_of_nodup hU_nd]
  have hDn : D.card ≤ G.n := by
    calc D.card ≤ (Finset.range G.n).card := Finset.card_le_card hD
      _ = G.n := Finset.card_range G.n
  have hm : (topCallInput G D U).oldEdges.card + (topCallInput G D U).newEdges.card ≤ G.m :=
    le_of_eq (topCallInput_edges_sum_le G D U)
  have hupd : c_upd * (upds.map Finset.card).sum ≤ c_upd * (G.n * lg G.n) :=
    Nat.mul_le_mul_left c_upd (block_updates_bound htr).2.2
  dsimp only [topCallInput] at harcs hwork hcalls
  rw [hlen] at harcs hwork hcalls
  have ⟨ha_le, hw_le⟩ :=
    (lemma_4_6 (c_arc := c_arc) (c_work := c_work) (c_upd := c_upd) (C_setup := C_setup)).2.2
      G.n G.m k t D.card _ _ arcs work _ hn hDn hm harcs hwork hupd
  exact ⟨ha_le, hw_le, hcalls, lemma_4_3 hG hk ht hpre hexec.toCallExec⟩


/-- Non-vacuity witness showing all hypotheses of `lemma_4_6_exec` hold simultaneously. -/
theorem exists_callCostExec :
    let G : Multigraph := ⟨2, []⟩
    ∃ st' ret unfilled arcs work calls upds,
      G.IsValid ∧ 1 ≤ G.n ∧ G.IsColoringOff 1 (fun _ => 0) {0} ∧
      CallCostExec G 1 1 1 1 (initState (fun _ => 0)) (topCallInput G {0} [0])
        st' ret unfilled arcs work calls upds := by
  let G : Multigraph := ⟨2, []⟩
  refine ⟨initState (fun _ => 0), (topCallInput G {0} [0]).oldEdges, 0, 0, 0, 1, [],
    ?_, by decide, ?_, ?_⟩
  · intro _ he; cases he
  · refine ⟨⟨fun _ hj => by simp [Multigraph.m] at hj, fun i hi1 _ => ?_⟩,
      fun _ hj => by simp [Multigraph.m] at hj⟩
    have hempty : {j : ℕ | (0 : ℕ) = i} = ∅ := by ext x; simp; omega
    rw [hempty]; exact isForest_empty G
  · exact .step1 (by simp [topCallInput, Multigraph.m]) (Nat.zero_le _)

end Arboricity.Add
