module

public import Arboricity.Choose.ProgReduceRoot
public import Arboricity.Choose.ProgReduceBridge

/-!
# Forming `H` and initial weights (Algorithm 1, lines 1–6) and `AdjustWeights` interface

This file implements and verifies `formHAndWeights`, the `O(m + k n)` WordRAM procedure for
Algorithm 1 lines 1–6 (Section 5.1) together with the root weight reset of
Algorithm 3 line 2:

* Composes `buildColorAdj`, `initDegG`, `WordRAM.Std.fill`, `rootAllColors`, and `initWeights`.
* Outputs `par` (`k * n` words, holding `parentH G k c (ci + 1) v`), `chCnt` (`k * n` words,
  holding `(childrenIn G k c (range H.m) (ci + 1) u).card`), and `W_enc` (`n + 1` words, holding
  the biased exact integer weights `k * t * (adjustInitState G k c t).w v + 2 * k * t`).
* Also defines `adjustScratchSpace`, `ProgAdjustArgs`, and `adjustWeightsSpec`, the shared
  WordRAM specification for Algorithm 3 (`AdjustWeights`) called by `reduceDensity`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Scratch space and wrapper procedure `formHAndWeights` -/

/-- Exact scratch space (in words) used by `formHAndWeights` for `degH` (`n + 1`), DFS stack
(`n`), and per-color adjacency (`colorAdjSpace n m k = 6 * m + k * n + 1`). -/
def formHScratchSpace (n m k : ℕ) : ℕ :=
  6 * m + k * n + 2 * n + 2

/-- Algorithm 1 lines 1–6 (+ Algorithm 3 line 2): build per-color adjacency, compute `deg_G`,
root each color component into `par`/`chCnt`/`degH`, and compute biased initial weights
`W_enc[v] = k * t * w(v) + 2 * k * t` at `wAddr`. -/
wram_def formHAndWeights (adjP degP fillP rootP wtP : ℕ)
    (e, n, m, k, t, cAddr, parAddr, chCntAddr, wAddr, scratchHp) {
  degHAddr := scratchHp
  stkAddr := degHAddr + (n + 1)
  adjHp := stkAddr + n
  z := adjP(e, n, m, k, cAddr, adjHp)
  z := degP(e, m, degHAddr)
  kn := k * n
  z := fillP(parAddr, kn, n + 1)
  offAddr := adjHp + (m + m + m + m)
  tgtAddr := offAddr + kn + 1
  z := rootP(offAddr, tgtAddr, parAddr, chCntAddr, degHAddr, stkAddr, k, n)
  z := wtP(degHAddr, wAddr, n, k, t)
  return 0
}

/-- Named argument bundle for `formHAndWeightsSpec`. -/
structure ProgFormHArgs where
  G : Multigraph
  k : ℕ
  t : ℕ
  c : ℕ → ℕ

/-- Cost of `formHAndWeights`. -/
def formHAndWeightsCost (x : ProgFormHArgs) : ℕ :=
  buildColorAdjCost x.G.n x.G.m x.k +
  initDegGCost x.G.m +
  (14 * (x.k * x.G.n) + 10) +
  rootAllColorsCost ⟨x.G, x.c, x.k⟩ +
  initWeightsCost x.G.n + 120

/-- Specification of `formHAndWeights` without cost.
Takes `[e, n, m, k, t, cAddr, parAddr, chCntAddr, wAddr, scratchHp]`, leaves input lists `e` and
`cAddr` unchanged, writes `par` (`k * n` words), `chCnt` (`k * n` words), and biased weights
`progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH)` (`n + 1` words) satisfying
`ProgColorRooting G c k par chCnt degH`, and returns `0`. -/
def formHAndWeightsSpec (w : ℕ) : Spec ProgFormHArgs where
  pre := fun x args =>
    ⨆ (e : ℕ) (cAddr : ℕ) (parAddr : ℕ) (chCntAddr : ℕ) (wAddr : ℕ) (scratchHp : ℕ),
      ⌜args = [e, x.G.n, x.G.m, x.k, x.t, cAddr, parAddr, chCntAddr, wAddr, scratchHp] ∧
        x.G.IsValid ∧ 1 ≤ x.k ∧ 1 ≤ x.t ∧ x.t ≤ x.G.n ∧
        x.G.IsPartialColoring x.k x.c ∧
        scratchHp + formHScratchSpace x.G.n x.G.m x.k < 2 ^ w ∧
        3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list e (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c) *
      Assn.free parAddr (x.k * x.G.n) *
      Assn.free chCntAddr (x.k * x.G.n) *
      Assn.free wAddr (x.G.n + 1) *
      Assn.free scratchHp (formHScratchSpace x.G.n x.G.m x.k)
  post := fun x args res =>
    ⨆ (e : ℕ) (cAddr : ℕ) (parAddr : ℕ) (chCntAddr : ℕ) (wAddr : ℕ) (scratchHp : ℕ)
      (par : List ℕ) (chCnt : List ℕ) (degH : List ℕ),
      ⌜args = [e, x.G.n, x.G.m, x.k, x.t, cAddr, parAddr, chCntAddr, wAddr, scratchHp] ∧
        res = 0 ∧
        ProgColorRooting x.G x.c x.k par chCnt degH⌝ *
      Assn.list e (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c) *
      Assn.list parAddr par *
      Assn.list chCntAddr chCnt *
      Assn.list wAddr (progEncodeWeights (2 * x.k * x.t) (progInitWeightsZ x.G.n x.k x.t degH))

private theorem free_carve_formHScratch (a n m k : ℕ) :
    Assn.free a (formHScratchSpace n m k) =
      Assn.free a (n + 1) *
      Assn.free (a + (n + 1)) n *
      Assn.free (a + (n + 1) + n) (colorAdjSpace n m k + 0) := by
  have h1 : formHScratchSpace n m k = (n + 1) + (n + (colorAdjSpace n m k + 0)) := by
    unfold formHScratchSpace colorAdjSpace; omega
  rw [h1, Assn.free_add' a (n + 1), Assn.free_add' (a + (n + 1)) n, mul_assoc]

theorem formHAndWeights_meets {w : ℕ} {p : Program} {f adjP degP fillP rootP wtP : ℕ}
    (hproc : p.procs[f]? = some (formHAndWeights adjP degP fillP rootP wtP))
    (hadj : Meets w p adjP ((buildColorAdjSpec w).withCost fun x _ => buildColorAdjCost x.1.n x.1.m x.2.2.1))
    (hdeg : Meets w p degP ((initDegGSpec w).withCost fun G _ => initDegGCost G.m))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hroot : Meets w p rootP ((rootAllColorsSpec w).withCost fun x _ => rootAllColorsCost x))
    (hwt : Meets w p wtP ((initWeightsSpec w).withCost fun x _ => initWeightsCost x.1)) :
    Meets w p f ((formHAndWeightsSpec w).withCost fun x _ => formHAndWeightsCost x) := by
  sep_enter x with hG hk ht htn hpart hscr hword
  have hn1 : 1 ≤ x.G.n := by omega
  have hkn_le : x.k ≤ x.k * x.G.n := Nat.le_mul_of_pos_right x.k hn1
  have hn_le_kn : x.G.n ≤ x.k * x.G.n := Nat.le_mul_of_pos_left x.G.n hk
  have hmul_t : x.G.m + x.k * x.G.n + 2 * x.k ≤ x.t * (x.G.m + x.k * x.G.n + 2 * x.k) :=
    Nat.le_mul_of_pos_left _ ht
  have h3mul : 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) =
      3 * (x.t * (x.G.m + x.k * x.G.n + 2 * x.k)) := by ring
  have h2kt_le : 2 * x.k * x.t ≤ 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by
    have : 2 * x.k * x.t = x.t * (2 * x.k) := by ring
    have h1 : x.t * (2 * x.k) ≤ x.t * (x.G.m + x.k * x.G.n + 2 * x.k) :=
      Nat.mul_le_mul_left x.t (by omega)
    have h2 : x.t * (x.G.m + x.k * x.G.n + 2 * x.k) ≤ 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by
      have : 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) =
          3 * (x.t * (x.G.m + x.k * x.G.n + 2 * x.k)) := by ring
      omega
    omega
  have hw1 : 1 < 2 ^ w := by omega
  have hkn4 : x.k * x.G.n + x.k + 4 < 2 ^ w := by omega
  have hkn2 : x.k * x.G.n + 2 < 2 ^ w := by omega
  have hmk2 : x.G.m + x.k + 2 < 2 ^ w := by omega
  have h2m2 : 2 * x.G.m + 2 < 2 ^ w := by omega
  have h4m_lt : 4 * x.G.m < 2 ^ w := by unfold formHScratchSpace at hscr; omega
  have h2k_lt : x.k + x.k < 2 ^ w := by omega
  have h2kt_lt : (x.k + x.k) * x.t < 2 ^ w := by
    have : (x.k + x.k) * x.t = 2 * x.k * x.t := by ring
    omega
  have hadjFit : scratchHp + (x.G.n + 1) + x.G.n + colorAdjSpace x.G.n x.G.m x.k + 0 < 2 ^ w := by
    unfold formHScratchSpace at hscr; unfold colorAdjSpace; omega
  have hdegFit : scratchHp + x.G.n + 1 < 2 ^ w := by
    unfold formHScratchSpace at hscr; omega
  have hoffFit : scratchHp + (x.G.n + 1) + x.G.n + 4 * x.G.m < 2 ^ w := by
    unfold formHScratchSpace at hscr; omega
  have htgtFit : scratchHp + (x.G.n + 1) + x.G.n + 4 * x.G.m + x.k * x.G.n + 1 < 2 ^ w := by
    unfold formHScratchSpace at hscr; omega
  sep_apply free_carve_formHScratch scratchHp x.G.n x.G.m x.k
  sep_step; sep_step; sep_step
  have hadjHp_eq : adjHp = scratchHp + (x.G.n + 1) + x.G.n := by rw [hadjHp, hstkAddr]
  have hstk_eq : stkAddr = scratchHp + (x.G.n + 1) := hstkAddr
  sep_step from (x.G, x.c, x.k, 0)
  sep_step from x.G
  sep_step
  have hfree_par : Assn.free parAddr (x.k * x.G.n) =
      Assn.list parAddr (List.replicate (x.k * x.G.n) 0) := rfl
  sep_apply hfree_par
  sep_step from (List.replicate (x.k * x.G.n) 0, x.G.n + 1)
  have hrep_len : (List.replicate (x.k * x.G.n) 0).length = x.k * x.G.n := List.length_replicate
  sep_step; sep_step
  have hoff_eq : offAddr = scratchHp + (x.G.n + 1) + x.G.n + 4 * x.G.m := by
    rw [hoffAddr, hadjHp_eq]; omega
  have htgt_eq : tgtAddr = scratchHp + (x.G.n + 1) + x.G.n + 4 * x.G.m + x.k * x.G.n + 1 := by
    rw [htgtAddr, hoff_eq, hkn]
  sep_step from (⟨x.G, x.c, x.k⟩ : RootAllArgs) with hrooting
  have hdeg_bounds := progColorRooting_degH_le hrooting
  have hdegH_len : degH.length = x.G.n + 1 := hrooting.degH_len
  have hfitV : ∀ v < x.G.n, x.t * degH.getD v 0 + (x.k + x.k) < 2 ^ w := fun v hv => by
    have hd : degH.getD v 0 ≤ x.G.m + x.k := hdeg_bounds.1 v hv
    have h1 : x.t * degH.getD v 0 ≤ x.t * (x.G.m + x.k * x.G.n) :=
      Nat.mul_le_mul_left x.t (by omega)
    have h2 : x.t * (x.G.m + x.k * x.G.n) + (x.k + x.k) ≤
        3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by
      have ha : x.k + x.k ≤ x.t * (2 * x.k) := by
        have := Nat.le_mul_of_pos_left (2 * x.k) ht; omega
      have hb : x.t * (x.G.m + x.k * x.G.n) + x.t * (2 * x.k) =
          x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by ring
      have hc : x.t * (x.G.m + x.k * x.G.n + 2 * x.k) ≤
          3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by
        have : 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) =
            3 * (x.t * (x.G.m + x.k * x.G.n + 2 * x.k)) := by ring
        omega
      omega
    omega
  have hfitR : x.t * degH.getD x.G.n 0 + (x.k + x.k) * x.t < 2 ^ w := by
    have hd : degH.getD x.G.n 0 ≤ x.k * x.G.n := hdeg_bounds.2
    have h1 : x.t * degH.getD x.G.n 0 ≤ x.t * (x.k * x.G.n) := Nat.mul_le_mul_left x.t hd
    have h2 : x.t * (x.k * x.G.n) + (x.k + x.k) * x.t = x.t * (x.k * x.G.n + 2 * x.k) := by ring
    have h3 : x.t * (x.k * x.G.n + 2 * x.k) ≤ 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by
      have ha : x.t * (x.k * x.G.n + 2 * x.k) ≤ x.t * (x.G.m + x.k * x.G.n + 2 * x.k) :=
        Nat.mul_le_mul_left x.t (by omega)
      have hb : 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) =
          3 * (x.t * (x.G.m + x.k * x.G.n + 2 * x.k)) := by ring
      omega
    omega
  sep_step from (x.G.n, x.k, x.t, degH)
  sep_step
  unfold formHAndWeightsCost
  simp only [List.length_replicate]
  rw [← adj_eq offAddr tgtAddr (x.k * x.G.n) (progColorAdj x.G x.c x.k)]
  sep_entail

private theorem formHAndWeightsSpec_pre_pos (w : ℕ) (x : ProgFormHArgs) (args : List ℕ) :
    (formHAndWeightsSpec w).pre x args ≤ ⌜1 ≤ x.k ∧ 1 ≤ x.G.n⌝ * ⊤ := by
  simp only [formHAndWeightsSpec]
  refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun _ => iSup_le fun _ => ?_
  simp only [mul_assoc, Assn.pure_mul_le]
  intro h
  exact Assn.le_pure_mul ⟨h.2.2.1, by omega⟩ le_top

/-- Explicit linear cost of `formHAndWeights`: `700 * (m + k * n + 1)`. -/
def formHLinearCost (n m k : ℕ) : ℕ :=
  700 * (m + k * n + 1)

theorem formHAndWeights_meets_linear {w : ℕ} {p : Program} {f adjP degP fillP rootP wtP : ℕ}
    (hproc : p.procs[f]? = some (formHAndWeights adjP degP fillP rootP wtP))
    (hadj : Meets w p adjP ((buildColorAdjSpec w).withCost fun x _ => buildColorAdjCost x.1.n x.1.m x.2.2.1))
    (hdeg : Meets w p degP ((initDegGSpec w).withCost fun G _ => initDegGCost G.m))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hroot : Meets w p rootP ((rootAllColorsSpec w).withCost fun x _ => rootAllColorsCost x))
    (hwt : Meets w p wtP ((initWeightsSpec w).withCost fun x _ => initWeightsCost x.1)) :
    Meets w p f ((formHAndWeightsSpec w).withCost fun x _ =>
      formHLinearCost x.G.n x.G.m x.k) := by
  refine (formHAndWeights_meets hproc hadj hdeg hfill hroot hwt).withCost_mono_on
    (P := fun x _ => 1 ≤ x.k ∧ 1 ≤ x.G.n)
    (formHAndWeightsSpec_pre_pos w) fun x _ hx => ?_
  rcases hx with ⟨hk, hn⟩
  have hk_le : x.k ≤ x.k * x.G.n := Nat.le_mul_of_pos_right x.k hn
  have hn_le : x.G.n ≤ x.k * x.G.n := Nat.le_mul_of_pos_left x.G.n hk
  simp only [formHLinearCost, formHAndWeightsCost, buildColorAdjCost, buildColorDirEdgesCost,
    adjBuildCost, initDegGCost, rootAllColorsCost, rootVertCredit, rootEdgeCredit, initWeightsCost]
  have hmul : ((85 + 115) * x.G.n + 80) * x.k = 200 * (x.k * x.G.n) + 80 * x.k := by ring
  omega

/-! ### Module for `formHAndWeights` -/

/-- Module containing `formHAndWeights` (depends on `colorAdjMod`, `reduceInitDegMod`,
`reduceRootMod`, `arrayMod`). -/
def formHMod : Module String :=
  ⟨[("formHAndWeights", fun idx =>
      formHAndWeights (idx "buildColorAdj") (idx "initDegG") (idx "fill")
        (idx "rootAllColors") (idx "initWeights"))]⟩

theorem formHMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hm : formHMod.Placed p idx) (hcolM : colorAdjMod.Placed p idx)
    (hdegM : reduceInitDegMod.Placed p idx) (hrootM : reduceRootMod.Placed p idx)
    (hadjM : adjMod.Placed p idx) (harrM : arrayMod.Placed p idx) :
    Meets w p (idx "formHAndWeights")
      ((formHAndWeightsSpec w).withCost fun x _ => formHAndWeightsCost x) ∧
    Meets w p (idx "formHAndWeights")
      ((formHAndWeightsSpec w).withCost fun x _ => formHLinearCost x.G.n x.G.m x.k) := by
  have hproc := hm.get (n := "formHAndWeights")
    (b := fun idx => formHAndWeights (idx "buildColorAdj") (idx "initDegG") (idx "fill")
      (idx "rootAllColors") (idx "initWeights")) (by simp [formHMod])
  have hadj := (colorAdjMod_meets hw hcolM hadjM harrM).2
  have hdegP := hdegM.get (n := "initDegG") (b := fun _ => initDegG) (by simp [reduceInitDegMod])
  have hwtP := hdegM.get (n := "initWeights") (b := fun _ => initWeights) (by simp [reduceInitDegMod])
  have hfillP := arrayMod_get harrM (n := "fill") (s := fill) (by simp [arrayMod])
  have hroot := reduceRootMod_meets (w := w) hrootM
  exact ⟨formHAndWeights_meets hproc hadj (initDegG_meets hdegP) (fill_meets hfillP) hroot
      (initWeights_meets hwtP),
    formHAndWeights_meets_linear hproc hadj (initDegG_meets hdegP) (fill_meets hfillP) hroot
      (initWeights_meets hwtP)⟩

/-! ### Shared specification for `AdjustWeights` (Algorithm 3) -/

/-- Scratch space (in words) allocated for `AdjustWeights` (Algorithm 3):
covers `negStack` (`n`), optional `inNeg` (`n`), `leafHead` (`n`), and `leafNext` (`k * n`). -/
def adjustScratchSpace (n k : ℕ) : ℕ :=
  k * n + 3 * n

/-- Named argument bundle for `adjustWeightsSpec`. -/
structure ProgAdjustArgs where
  G : Multigraph
  k : ℕ
  t : ℕ
  c : ℕ → ℕ
  par : List ℕ
  chCnt : List ℕ
  degH : List ℕ

/-- **Specification of `AdjustWeights` (Algorithm 3, Lemma 5.11)** without cost (attach cost
with `Spec.withCost fun x _ => K * (x.G.m + x.k * x.G.n + 1)` for an explicit constant `K`).
Takes `[parAddr, chCntAddr, wAddr, jEdgesAddr, jColorsAddr, scratchAddr, n, k, t]`, runs the
`AdjustWeights` loop starting from `par`, `chCnt`, and biased weights
`progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH)`, unbiases the terminal weights to
`W_out` at `wAddr`, and writes the reconnected tree edges `edgeCells (progReconnectedEdges n k par')`
at `jEdgesAddr` and colors `(List.range (k * n)).map (progReconnectedColor n)` at `jColorsAddr`,
returning `0`. Its postcondition guarantees that `(s, par', W_out)` corresponds to a terminal
execution `AdjustSteps G k c (adjustInitState G k c t) steps s` with `IsTerminal G s`. -/
def adjustWeightsSpec (w : ℕ) : Spec ProgAdjustArgs where
  pre := fun x args =>
    ⨆ (parAddr : ℕ) (chCntAddr : ℕ) (wAddr : ℕ) (jEdgesAddr : ℕ) (jColorsAddr : ℕ) (scratchAddr : ℕ),
      ⌜args = [parAddr, chCntAddr, wAddr, jEdgesAddr, jColorsAddr, scratchAddr, x.G.n, x.k, x.t] ∧
        x.G.IsValid ∧ 1 ≤ x.k ∧ 1 ≤ x.t ∧ x.t ≤ x.G.n ∧
        x.G.IsPartialColoring x.k x.c ∧
        ProgColorRooting x.G x.c x.k x.par x.chCnt x.degH ∧
        scratchAddr + adjustScratchSpace x.G.n x.k < 2 ^ w ∧
        3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list parAddr x.par *
      Assn.list chCntAddr x.chCnt *
      Assn.list wAddr (progEncodeWeights (2 * x.k * x.t) (progInitWeightsZ x.G.n x.k x.t x.degH)) *
      Assn.free jEdgesAddr (2 * (x.k * x.G.n)) *
      Assn.free jColorsAddr (x.k * x.G.n) *
      Assn.free scratchAddr (adjustScratchSpace x.G.n x.k)
  post := fun x args res =>
    ⨆ (parAddr : ℕ) (chCntAddr : ℕ) (wAddr : ℕ) (jEdgesAddr : ℕ) (jColorsAddr : ℕ) (scratchAddr : ℕ)
      (steps : ℕ) (s : AdjustState) (par' : List ℕ) (W_out : List ℕ),
      ⌜args = [parAddr, chCntAddr, wAddr, jEdgesAddr, jColorsAddr, scratchAddr, x.G.n, x.k, x.t] ∧
        res = 0 ∧
        AdjustSteps x.G x.k x.c (adjustInitState x.G x.k x.c x.t) steps s ∧
        IsTerminal x.G s ∧
        ProgReconnectedPar x.G x.k x.c s par' ∧
        W_out.length = x.G.n + 1 ∧
        (∀ v < x.G.n + 1, s.w v = (W_out.getD v 0 : ℚ) / ((x.k * x.t : ℕ) : ℚ))⌝ *
      Assn.list wAddr W_out *
      Assn.list jEdgesAddr (edgeCells (progReconnectedEdges x.G.n x.k par')) *
      Assn.list jColorsAddr ((List.range (x.k * x.G.n)).map (progReconnectedColor x.G.n))

end Arboricity.Choose
