module

public import Arboricity.Add.ProgSpec
public import Arboricity.Add.ProgRec
public import Arboricity.Add.ProgTopInit
public import Arboricity.Add.ProgScan
import Arboricity.Add.FinalScan
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Ring

/-!
# Theorem 4 top-level driver (`addVerts`)

This file writes and verifies the top-level procedure `addVerts` of Theorem 4
(Section 4.1) meeting `addSpec` (`Arboricity/Add/ProgSpec.lean`):

1. If `D = []`, write `[0]` at `h` and return `h + 2` (leaving the coloring `c` at `cAddr` intact).
2. Otherwise (`1 ≤ |D|`), reserve `h .. h + n + 1` for the output buffer, lay out the mutable
   global structures of Section 4.4 (`blocks`, `edgeStore`, `aNext`, three flag arrays, local
   numbering, and the three top-level edge-list headers), call `addInitStruct` and `addInitLists`,
   run the recursive procedure `addRec` on `U = D`, copy the resulting coloring back to `cAddr`
   with `copyColorsOut`, and run `finalScanAt` into the reserved output buffer at `h`.

Total flow arcs are bounded by `72 * ((m + k * t * |D|) * lg n)` and total other work by
`addWorkBound (addTopWorkConst KInitE cWork) n m k t |D|`, using `lemma_4_6` (`Count.lean`) and
`addRun_isAddAnswer` (`FinalScan.lean`). All cost constants are independent of `w`, `c'`, `Q`, `T`,
and `Df`.
-/

@[expose] public section

namespace Arboricity.Add

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow Arboricity.Full

/-! ### Top-level work constant and helper arithmetic lemmas -/

/-- Uniform top-level work constant for `addVerts` in `addWorkBound`, from the unit constants of
`initEdgeLists` and `addRec`. Independent of `w`, `c'`, `Q`, `T`, and `Df`. -/
def addTopWorkConst (KInitE cWork : ℕ) : ℕ :=
  KInitE + 1000 + 80 + 9 * cWork

private theorem seq_eq (a : ℕ) (l : List ℕ) :
    Assn.seq a l = (a ↦ l.length) * Assn.list (a + 1) l := rfl

private theorem seq_zero_top (h : ℕ) :
    (h ↦ 1) * (h + 1 ↦ 0) = Assn.seq h [0] := by
  simp [Assn.seq, Assn.list]

private theorem free_split_empty {w h : ℕ} (hfit : h + 2 ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      (h ↦ 0) * (h + 1 ↦ 0) * Assn.free (h + 2) (2 ^ w - (h + 2)) := by
  have h1 : 2 ^ w - h = 2 + (2 ^ w - (h + 2)) := by omega
  have h2 : Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Assn.free_succ, Assn.free_succ, Assn.free_zero, mul_one]
  conv_lhs => rw [h1, Assn.free_add' h 2, h2]

private theorem free_split_top {w h n m : ℕ} (hfit : h + (11 * n + 4 * m + 9) ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) ≤
      Assn.free h (n + 2) *
      Assn.block (h + (n + 2)) (5 * n) *
      Assn.block (h + (n + 2) + 5 * n) (3 * m) *
      Assn.free (h + (n + 2) + 5 * n + 3 * m) m *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m) n *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n) n *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n + n) n *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n + n + n) n *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n) (n + 1) *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1)) 2 *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1) + 2) 2 *
      Assn.block (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1) + 2 + 2) 2 *
      Assn.free (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1) + 2 + 2 + 2)
        (2 ^ w - (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1) + 2 + 2 + 2)) := by
  have htot : 2 ^ w - h = (n + 2) + (5 * n + (3 * m + (m + (n + (n + (n + (n +
      ((n + 1) + (2 + (2 + (2 + (2 ^ w - (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n +
        (n + 1) + 2 + 2 + 2))))))))))))) := by omega
  conv_lhs =>
    rw [htot,
      Assn.free_add' h (n + 2),
      Assn.free_add' (h + (n + 2)) (5 * n),
      Assn.free_add' (h + (n + 2) + 5 * n) (3 * m),
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m) m,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m) n,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n) n,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n + n) n,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n + n + n) n,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n) (n + 1),
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1)) 2,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1) + 2) 2,
      Assn.free_add' (h + (n + 2) + 5 * n + 3 * m + m + n + n + n + n + (n + 1) + 2 + 2) 2]
  simp only [← mul_assoc]
  gcongr <;> exact Assn.free_le_block _ _

private theorem top_space_empty {c' n m : ℕ} :
    2 < addSpace c' n m 0 := by
  unfold addSpace; omega

private theorem top_space_nonempty {w c' h n m d : ℕ} (hd : 1 ≤ d)
    (hsp : h + addSpace c' n m d ≤ 2 ^ w) :
    h + (11 * n + 4 * m + 9) + (2 * d - 1) * recCallSpace c' n m + 2 * n <
      h + addSpace c' n m d ∧
    h + (11 * n + 4 * m + 9) + (2 * d - 1) * recCallSpace c' n m + 2 * n < 2 ^ w := by
  rw [addSpace_eq_recCallSpace] at hsp ⊢
  have hrc : 128 * (n + m + 1) ≤ recCallSpace c' n m := by
    unfold recCallSpace; omega
  have hmul : (2 * d + 1) * recCallSpace c' n m =
      2 * recCallSpace c' n m + (2 * d - 1) * recCallSpace c' n m := by
    have : 2 * d + 1 = 2 + (2 * d - 1) := by omega
    rw [this, Nat.add_mul]
  have hlt : 11 * n + 4 * m + 9 + 2 * n < 2 * recCallSpace c' n m := by omega
  omega

private theorem top_word_bounds {w n m k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hsq : (n + m + k * t + 2) ^ 2 < 2 ^ w) :
    5 < 2 ^ w ∧ n + 2 < 2 ^ w ∧ 5 * n < 2 ^ w ∧ 3 * m < 2 ^ w ∧
    2 * m < 2 ^ w ∧ k * n < 2 ^ w := by
  have hsq' : (n + m + k * t + 2) * (n + m + k * t + 2) < 2 ^ w := by simpa [sq] using hsq
  have hkt : k ≤ k * t := Nat.le_mul_of_pos_right k ht
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem top_cost_empty {KInitE cWork n m k t : ℕ} :
    100 ≤ addWorkBound (addTopWorkConst KInitE cWork) n m k t 0 := by
  have h := (lemma_4_6 (c_arc := 8) (c_work := cWork) (c_upd := 80)
    (C_setup := KInitE + 1000)).2.1 n m k t 0
  have hle : 100 ≤ (KInitE + 1000) * (n + m + 1) := by nlinarith
  exact le_trans hle h.2

private theorem top_cost_nonempty {KInitE cWork n m k t d old new : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n) (he : old + new ≤ m) :
    addInitStructCost n m + addInitListsCost KInitE m d +
      callPotential cWork (3 * cWork) k t d old new +
      (25 * m + 30) + finalScanCost n m + 160 ≤
    addWorkBound (addTopWorkConst KInitE cWork) n m k t d := by
  have hlog : Nat.log 2 n ≤ lg n := le_max_right 1 (Nat.log 2 n)
  have hupd : 80 * (n * Nat.log 2 n) ≤ 80 * (n * lg n) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)
  have hsetup :
      200 * n + 60 * m + 320 + (KInitE * (m + 1) + 80 * d + 260) +
        (25 * m + 30) + (200 * n + 90 * m + 200) + 160 ≤
      (KInitE + 1000) * (n + m + 1) := by
    nlinarith
  have hcomb :
      addInitStructCost n m + addInitListsCost KInitE m d +
        callPotential cWork (3 * cWork) k t d old new +
        (25 * m + 30) + finalScanCost n m + 160 ≤
      (KInitE + 1000) * (n + m + 1) +
        callPotential cWork (3 * cWork) k t d old new + 80 * (n * lg n) := by
    unfold addInitStructCost addInitListsCost finalScanCost
    linarith
  have h46 := ((lemma_4_6 (c_arc := 8) (c_work := cWork) (c_upd := 80)
    (C_setup := KInitE + 1000)).2.2 n m k t d old new 0
    (callPotential cWork (3 * cWork) k t d old new) (80 * (n * lg n))
    hn hd he (Nat.zero_le _) le_rfl le_rfl).2
  exact le_trans hcomb h46

private theorem top_arcs_bound {n m k t d old new totalArcs : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n) (he : old + new ≤ m)
    (harc : totalArcs ≤ callPotential 8 24 k t d old new) :
    totalArcs ≤ 72 * ((m + k * t * d) * lg n) := by
  have h46 := ((lemma_4_6 (c_arc := 8) (c_work := 0) (c_upd := 0) (C_setup := 0)).2.2
    n m k t d old new totalArcs 0 0 hn hd he harc (Nat.zero_le _) (Nat.zero_le _)).1
  simpa [addArcsBound] using h46

/-! ### Top-level procedure `addVerts` -/

/-- Top-level procedure of Theorem 4 (Section 4.1): handles `D = []` directly, otherwise
initializes the Section 4.4 structures, calls `addRec` on `U = D`, copies the coloring back to
`cAddr`, and runs `finalScanAt` into `h`. -/
wram_def addVerts (pInitStruct pInitLists pAddRec pCopyColors pFinalScanAt : ℕ)
    (e, n, m, k, dAddr, cAddr, t, h) {
  dLen := mem[dAddr]
  if dLen == 0 {
    mem[h] := 1
    mem[h + 1] := 0
    return h + 2
  }
  aBlk := h + (n + 2)
  ep := aBlk + 5 * n
  aNext := ep + 3 * m
  aU := aNext + m
  aX := aU + n
  aU2 := aX + n
  aLocal := aU2 + n
  aTouched := aLocal + n
  hOld := aTouched + (n + 1)
  hNew := hOld + 2
  hRet := hNew + 2
  hpRec := hRet + 2
  _z1 := pInitStruct(e, cAddr, n, m, aBlk, ep, aU, aX, aU2, aLocal, aTouched)
  _z2 := pInitLists(ep, n, m, aU, aNext, dAddr + 1, dLen, hOld, hNew, hRet)
  hpEnd := pAddRec(ep, n, m, k, t, aBlk, aNext, aU, aX, aU2, aLocal, aTouched,
    dAddr + 1, dLen, hOld, hNew, hRet, hpRec)
  _z3 := pCopyColors(ep, m, cAddr)
  hpFinal := pFinalScanAt(e, n, m, k, aBlk, h, hpEnd)
  return hpFinal
}

theorem addVerts_noRand (pInitStruct pInitLists pAddRec pCopyColors pFinalScanAt : ℕ) :
    (addVerts pInitStruct pInitLists pAddRec pCopyColors pFinalScanAt).NoRand := by
  simp [addVerts, Stmt.NoRand]

section TopProof

attribute [local irreducible] recGlobals edgeStore blocksAssn flagArray localNum edgeList
  recCallSpace addSpace callPotential addWorkBound addTopWorkConst

theorem addVerts_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program}
    {f pInitStruct pInitLists pAddRec pCopyColors pFinalScanAt KInitE cWork : ℕ}
    (hp_proc : p.procs[f]? = some
      (addVerts pInitStruct pInitLists pAddRec pCopyColors pFinalScanAt))
    (hInitS : Meets w p pInitStruct
      ((addInitStructSpec w).withCost fun x _ => addInitStructCost x.1.G.n x.1.G.m))
    (hInitL : Meets w p pInitLists
      ((addInitListsSpec w).withCost fun x _ => addInitListsCost KInitE x.1.m x.2.2.length))
    (hRec : Meets w p pAddRec
      ((addRecSpec w c' T Df).withCost fun x _ =>
        callPotential cWork (3 * cWork) x.env.k x.env.t
          x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card))
    (hCopy : Meets w p pCopyColors ((copyColorsOutSpec w).withCost fun x _ => 25 * x.1.m + 30))
    (hScan : Meets w p pFinalScanAt
      ((finalScanAtSpec w).withCost fun x _ => finalScanCost x.G.n x.G.m)) :
    Meets w p f ((addSpec w c' T Df 72).withCost fun x _ =>
      addWorkBound (addTopWorkConst KInitE cWork) x.G.n x.G.m x.k x.t x.D.length) := by
  sep_enter x with hGvalid hn1 hk1 ht1 hDnd hDlt hcOff hsp hsq
  have hDsub : x.D.toFinset ⊆ Finset.range x.G.n := by
    intro v hv; exact Finset.mem_range.mpr (hDlt v (List.mem_toFinset.mp hv))
  have hDlen_le : x.D.length ≤ x.G.n := by
    calc x.D.length = x.D.toFinset.card := (List.toFinset_card_of_nodup hDnd).symm
      _ ≤ (Finset.range x.G.n).card := Finset.card_le_card hDsub
      _ = x.G.n := Finset.card_range x.G.n
  obtain ⟨h5lt, hn2lt, h5nlt, h3mlt, h2mlt, hknlt⟩ := top_word_bounds hn1 hk1 ht1 hsq
  sep_apply seq_eq dAddr x.D
  sep_step -- dLen := mem[dAddr]
  subst hdLen
  sep_step -- if dLen == 0
  · -- **Case `D = []`**: return `[0]` at `h` and leave `cAddr` unchanged.
    have hDnil : x.D = [] := List.eq_nil_of_length_eq_zero hcond
    have hDempty : x.D.toFinset = ∅ := by simp [hDnil]
    have h2sp : 2 < addSpace c' x.G.n x.G.m x.D.length := by rw [hcond]; exact top_space_empty
    have hh2_lt : h + 2 < 2 ^ w := by omega
    have hans : x.G.IsAddAnswer x.k x.D.toFinset x.t (.inr x.c) :=
      addRun_isAddAnswer hGvalid hn1 hk1 ht1 hDsub hcOff (Or.inl ⟨hDempty, rfl⟩)
    have hcost0 : 100 ≤ addWorkBound (addTopWorkConst KInitE cWork) x.G.n x.G.m x.k x.t x.D.length := by
      rw [hcond]; exact top_cost_empty
    sep_apply free_split_empty (le_of_lt hh2_lt)
    sep_step -- peel seq_assoc
    sep_step -- mem[h] := 1
    sep_step -- peel seq_assoc
    sep_step -- mem[h + 1] := 0
    sep_apply seq_zero_top h
    sep_apply (seq_eq dAddr x.D).symm
    have hcol0 : ∀ c, (Sum.inr x.c : Finset ℕ ⊕ (ℕ → ℕ)) = Sum.inr c → ∀ j < x.G.m, x.c j = c j := by
      intro c hc _ _; cases hc; rfl
    have hadm0 : ∀ N ∈ ([] : List Network), N.IsAdmissible := by intro _ hN; cases hN
    have harc0 : arcTotal ([] : List Network) ≤ 72 * ((x.G.m + x.k * x.t * x.D.length) * lg x.G.n) := by
      simp [arcTotal]
    have hfc0 : flowCost T ([] : List Network) = 0 := by simp [flowCost]
    sep_step -- return h + 2
    sep_exists e, dAddr, cAddr, h, (Sum.inr x.c : Finset ℕ ⊕ (ℕ → ℕ)), x.c, [0], ([] : List Network)
  · -- **Case `1 ≤ D.length`**: initialize structures, run `addRec`, copy colors, run `finalScanAt`.
    have hd1 : 1 ≤ x.D.length := by omega
    have hDne : x.D ≠ [] := by intro h0; simp [h0] at hd1
    have hDfinNe : x.D.toFinset.Nonempty := by
      rcases List.exists_mem_of_ne_nil x.D hDne with ⟨v, hv⟩
      exact ⟨v, List.mem_toFinset.mpr hv⟩
    obtain ⟨hsp_lt_add, hsp_lt_w⟩ := top_space_nonempty hd1 hsp
    have h11fit : h + (11 * x.G.n + 4 * x.G.m + 9) ≤ 2 ^ w := by omega
    sep_step -- peel nop
    sep_apply free_split_top h11fit
    sep_step; subst haBlk
    sep_step; subst hep
    sep_step; subst haNext
    sep_step; subst haU
    sep_step; subst haX
    sep_step; subst haU2
    sep_step; subst haLocal
    sep_step; subst haTouched
    sep_step; subst hhOld
    sep_step; subst hhNew
    sep_step; subst hhRet
    sep_step; subst hhpRec
    let env : RecEnv :=
      { G := x.G, k := x.k, t := x.t
        aBlk := h + (x.G.n + 2)
        ep := h + (x.G.n + 2) + 5 * x.G.n
        aNext := h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m
        aU := h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m
        aX := h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n
        aU2 := h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n + x.G.n
        aLocal := h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n + x.G.n + x.G.n
        aTouched := h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n + x.G.n + x.G.n + x.G.n }
    -- Call 1: `addInitStruct`
    sep_step from (env, x.c)
    sep_apply recGlobals_eq env (initState x.c)
    -- Call 2: `addInitLists`
    have hDpos : 0 < x.D.length := by omega
    sep_step from (x.G, x.c, x.D)
    sep_apply (recGlobals_eq env (initState x.c)).symm
    -- Call 3: `addRec`
    let topInp : CallInput := topCallInput x.G x.D.toFinset x.D
    have hpreTop : CallPre x.G x.k (initState x.c) topInp :=
      topCall_pre hGvalid hDsub hDne hDnd rfl hcOff
    have holdFin : (topOldPrefix x.G x.D.toFinset x.G.m).toFinset = topInp.oldEdges :=
      topOldPrefix_toFinset x.G x.D.toFinset x.D
    have hnewFin : (topNewPrefix x.G x.D.toFinset x.G.m).toFinset = topInp.newEdges :=
      topNewPrefix_toFinset x.G x.D.toFinset x.D
    have htopSum : topInp.oldEdges.card + topInp.newEdges.card ≤ x.G.m := by
      rw [topCallInput_edges_sum_le]
    let recIn : AddRecInput :=
      ⟨env, initState x.c, topInp,
       topOldPrefix x.G x.D.toFinset x.G.m,
       topNewPrefix x.G x.D.toFinset x.G.m⟩
    have hrec_sp : h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n + x.G.n + x.G.n +
        x.G.n + (x.G.n + 1) + 2 + 2 + 2 +
        (2 * topInp.U.length - 1) * recCallSpace c' x.G.n x.G.m ≤ 2 ^ w := by
      dsimp only [topInp, topCallInput]; omega
    sep_step from recIn
    dsimp only [recIn, env, topInp, topCallInput] at *
    have hhpEnd_lo : h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n + x.G.n + x.G.n +
        x.G.n + (x.G.n + 1) + 2 + 2 + 2 ≤ hpEnd := by assumption
    have hhpEnd_hi : hpEnd ≤ h + (x.G.n + 2) + 5 * x.G.n + 3 * x.G.m + x.G.m + x.G.n + x.G.n +
        x.G.n + x.G.n + (x.G.n + 1) + 2 + 2 + 2 +
        (2 * x.D.length - 1) * recCallSpace c' x.G.n x.G.m := by assumption
    have hexec : CallExec x.G x.k x.t (initState x.c) (topCallInput x.G x.D.toFinset x.D)
        st' retList.toFinset unfilled := by assumption
    have hLadm : ∀ N ∈ L, N.IsAdmissible := by assumption
    have hLarc : arcTotal L ≤ callPotential 8 24 x.k x.t x.D.length
        (topCallInput x.G x.D.toFinset x.D).oldEdges.card
        (topCallInput x.G x.D.toFinset x.D).newEdges.card := by assumption
    -- Call 4: `copyColorsOut`
    sep_apply recGlobals_eq env st'
    have hlen_c : ((List.range x.G.m).map x.c).length = x.G.m := by simp
    sep_step from (x.G, st'.col, (List.range x.G.m).map x.c)
    -- Extract block-name array from `blocksAssn` and run Call 5: `finalScanAt`
    sep_apply blocksAssn_le_blkName
    have hbp : IsBlockPart x.G.n st'.blk := by assumption
    have hblkLt : ∀ v < x.G.n, st'.blk v < x.G.n := hbp.1
    have hscan_hp : hpEnd + 2 * x.G.n < 2 ^ w := by omega
    sep_step from (⟨x.G, x.k, st', e, h + (x.G.n + 2), h, hpEnd⟩ : FinalScanAtInput)
    have hhpFinal_eq : hpFinal = hpEnd + 2 * x.G.n := by assumption
    have hout_len : out.length ≤ x.G.n + 1 := by assumption
    have hout_ok : AddOut (finalScan x.G x.k st') out := by assumption
    -- Combine correctness, arc bound, and work bound!
    have hrun : IsAddRun x.G x.k x.t x.c x.D.toFinset (finalScan x.G x.k st') :=
      Or.inr ⟨hDfinNe, x.D, st', retList.toFinset, unfilled, hDne, hDnd, rfl, hexec,
        finalScan_spec x.G x.k st'⟩
    have hans : x.G.IsAddAnswer x.k x.D.toFinset x.t (finalScan x.G x.k st') :=
      addRun_isAddAnswer hGvalid hn1 hk1 ht1 hDsub hcOff hrun
    have hcol_post : ∀ c, finalScan x.G x.k st' = .inr c → ∀ j < x.G.m, st'.col j = c j := by
      intro c hfs j hj
      have hspec := finalScan_spec x.G x.k st'
      rw [hfs] at hspec
      exact (hspec.2 j hj).symm
    have hLarc_top : arcTotal L ≤ 72 * ((x.G.m + x.k * x.t * x.D.length) * lg x.G.n) :=
      top_arcs_bound hn1 hDlen_le htopSum hLarc
    have hwork_top := top_cost_nonempty (KInitE := KInitE) (cWork := cWork)
      (k := x.k) (t := x.t) hn1 hDlen_le htopSum
    sep_apply (seq_eq dAddr x.D).symm
    sep_step -- return hpFinal
    sep_exists e, dAddr, cAddr, h, (finalScan x.G x.k st'), st'.col, out, L

end TopProof

/-! ### Module bundling `addVerts` -/

def addTopMod : Module String :=
  ⟨[("addVerts", fun idx =>
      addVerts (idx "add_initStruct") (idx "add_initLists") (idx "add_rec")
        (idx "add_copyColorsOut") (idx "add_final_scan_at"))]⟩

theorem addTopMod_noRand : addTopMod.NoRand := by wram_no_rand

theorem addTopMod_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program} {idx : String → ℕ}
    {KInitE cWork : ℕ}
    (hp : addTopMod.Placed p idx)
    (hInitS : Meets w p (idx "add_initStruct")
      ((addInitStructSpec w).withCost fun x _ => addInitStructCost x.1.G.n x.1.G.m))
    (hInitL : Meets w p (idx "add_initLists")
      ((addInitListsSpec w).withCost fun x _ => addInitListsCost KInitE x.1.m x.2.2.length))
    (hRec : Meets w p (idx "add_rec")
      ((addRecSpec w c' T Df).withCost fun x _ =>
        callPotential cWork (3 * cWork) x.env.k x.env.t
          x.inp.U.length x.inp.oldEdges.card x.inp.newEdges.card))
    (hCopy : Meets w p (idx "add_copyColorsOut")
      ((copyColorsOutSpec w).withCost fun x _ => 25 * x.1.m + 30))
    (hScan : Meets w p (idx "add_final_scan_at")
      ((finalScanAtSpec w).withCost fun x _ => finalScanCost x.G.n x.G.m)) :
    Meets w p (idx "addVerts") ((addSpec w c' T Df 72).withCost fun x _ =>
      addWorkBound (addTopWorkConst KInitE cWork) x.G.n x.G.m x.k x.t x.D.length) :=
  addVerts_meets
    (hp.get (n := "addVerts")
      (b := fun idx => addVerts (idx "add_initStruct") (idx "add_initLists") (idx "add_rec")
        (idx "add_copyColorsOut") (idx "add_final_scan_at")) (by simp [addTopMod]))
    hInitS hInitL hRec hCopy hScan

end Arboricity.Add
