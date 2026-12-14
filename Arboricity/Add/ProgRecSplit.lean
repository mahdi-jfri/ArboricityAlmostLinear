module

public import Arboricity.Add.ProgRecBridge
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Edge-list partitioning helpers for Step 6

This file implements and verifies the linear-time edge-list partitioning helpers used by Step 6 of
the recursive procedure in Section 4.1 (Section 4.4):

* `splitOldStep` / `splitOldByX`: partitions `oldEdges` into edges inside `X` (`hOld1`) and edges
  with an endpoint outside `X` (`hOut`). Cost `O(|oldE| + 1)`.
* `splitNewStep` / `splitNewByXU2`: partitions `newEdges` into edges outside `X` (`hOut`), edges
  inside `X` meeting `U₂` (`hNew2`), and edges inside `X` avoiding `U₂` (`hNew1`).
  Cost `O(|newE| + 1)`.
* `recSplitMod`: `WordRAM.Module String` bundling these four procedures, with uniform
  word-size-independent cost bounds (`recSplitMod_meets`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Helper equivalence for `getD` edge endpoints -/

theorem edgeMeetsBlocks_iff_getD {G : Multigraph} {B : ℕ → ℕ} {U : Finset ℕ} {e : ℕ}
    (he : e < G.m) :
    edgeMeetsBlocks G B U e ↔
      B (G.edges.getD e (0, 0)).1 ∈ U ∨ B (G.edges.getD e (0, 0)).2 ∈ U := by
  have hm : e < G.edges.length := he
  have hget : G.edges[e]? = some (G.edges.getD e (0, 0)) := by
    rw [List.getElem?_eq_getElem hm, List.getD_eq_getElem _ _ hm]
  rw [edgeMeetsBlocks_iff]
  constructor
  · rintro ⟨ep, hep, h1⟩; rw [hget] at hep; cases hep; exact h1
  · intro h1; exact ⟨_, hget, h1⟩

/-! ### Shared context for edge-list partitioning -/

/-- Context for `splitOldByX`. -/
structure SplitXCtx where
  G : Multigraph
  col : ℕ → ℕ
  B : ℕ → ℕ
  X : Finset ℕ

/-- Context for `splitNewByXU2`. -/
structure SplitXU2Ctx where
  G : Multigraph
  col : ℕ → ℕ
  B : ℕ → ℕ
  X : Finset ℕ
  U2 : Finset ℕ

/-! ### `splitOldByX`: Step 6 partitioning of `oldEdges` -/

wram_def splitOldStep (pPop pEdgeU pEdgeV pBlockOf pFlagsTest pAppend : ℕ)
    (ep, m, aBlk, aX, aNext, hOld, hOld1, hOut) {
  e := pPop(aNext, m, hOld)
  u := pEdgeU(ep, e)
  v := pEdgeV(ep, m, e)
  bu := pBlockOf(aBlk, u)
  bv := pBlockOf(aBlk, v)
  fu := pFlagsTest(aX, bu)
  fv := pFlagsTest(aX, bv)
  both := fu * fv
  if both == 1 {
    t := pAppend(aNext, m, hOld1, e)
  } else {
    t := pAppend(aNext, m, hOut, e)
  }
  return 0
}

def splitOldStepSpec (w : ℕ) : Spec (SplitXCtx × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ctx, e, rest, in0, out0) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hOld : ℕ) (hOld1 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hOld, hOld1, hOut] ∧
        ctx.G.IsValid ∧ e < ctx.G.m ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n ∧
        1 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hOld (e :: rest) *
      edgeList aNext ctx.G.m hOld1 in0 *
      edgeList aNext ctx.G.m hOut out0
  post := fun (ctx, e, rest, in0, out0) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hOld : ℕ) (hOld1 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hOld, hOld1, hOut] ∧ r = 0⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hOld rest *
      edgeList aNext ctx.G.m hOld1
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e then in0 ++ [e] else in0) *
      edgeList aNext ctx.G.m hOut
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e then out0 else out0 ++ [e])

theorem splitOldStep_meets {w : ℕ} {p : Program}
    {f pPop pEdgeU pEdgeV pBlockOf pFlagsTest pAppend K1 K2 K3 K4 K5 K6 : ℕ}
    (hp : p.procs[f]? = some (splitOldStep pPop pEdgeU pEdgeV pBlockOf pFlagsTest pAppend))
    (hPop : Meets w p pPop (edgeListPopSpec.withCost fun _ _ => K1 * 1))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => K2 * 1))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => K3 * 1))
    (hBlk : Meets w p pBlockOf (blockOfSpec.withCost fun _ _ => K4 * 1))
    (hFl : Meets w p pFlagsTest (flagsTestSpec.withCost fun _ _ => K5 * 1))
    (hApp : Meets w p pAppend (edgeListAppendSpec.withCost fun _ _ => K6 * 1)) :
    Meets w p f ((splitOldStepSpec w).withCost fun _ _ =>
      K1 + K2 + K3 + 2 * K4 + 2 * K5 + K6 + 120) := by
  sep_enter ⟨ctx, e, rest, in0, out0⟩ with hGvalid he hbu_lt hbv_lt h1
  have hu_lt : (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n := by
    have hm : e < ctx.G.edges.length := he
    rw [List.getD_eq_getElem _ _ hm]; exact (hGvalid _ (List.getElem_mem hm)).1
  have hv_lt : (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n := by
    have hm : e < ctx.G.edges.length := he
    rw [List.getD_eq_getElem _ _ hm]; exact (hGvalid _ (List.getElem_mem hm)).2.1
  sep_step from (ctx.G.m, e, rest)
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.X)
  sep_step from (ctx.G.n, ctx.X)
  have hprod_lt : (if ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X then 1 else 0) *
      (if ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  sep_step
  sep_step
  · have hboth : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X := by
      rw [hfu, hfv, hu, hv] at hcond
      split_ifs at hcond with h1x h2x; simp_all
    have hin : edgeInsideBlocks ctx.G ctx.B ctx.X e :=
      (edgeInsideBlocks_iff_getD he).mpr hboth
    sep_step from (ctx.G.m, in0, rest.headD ctx.G.m)
    sep_run
  · have hnot : ¬ (ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X) := by
      rintro ⟨h1x, h2x⟩; rw [hfu, hfv, hu, hv] at hcond; simp only [h1x, h2x, ↓reduceIte] at hcond; omega
    have hnin : ¬ edgeInsideBlocks ctx.G ctx.B ctx.X e := fun h =>
      hnot ((edgeInsideBlocks_iff_getD he).mp h)
    sep_step from (ctx.G.m, out0, rest.headD ctx.G.m)
    sep_run

wram_def splitOldByX (pIsEmpty pStep : ℕ) (ep, m, aBlk, aX, aNext, hOld, hOld1, hOut) {
  emp := pIsEmpty(hOld, m)
  while emp == 0 {
    t := pStep(ep, m, aBlk, aX, aNext, hOld, hOld1, hOut)
    emp := pIsEmpty(hOld, m)
  }
  return 0
}

def splitOldByXSpec (w : ℕ) : Spec (SplitXCtx × List ℕ × List ℕ × List ℕ) where
  pre := fun (ctx, oldE, in0, out0) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hOld : ℕ) (hOld1 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hOld, hOld1, hOut] ∧
        ctx.G.IsValid ∧
        (∀ e ∈ oldE, e < ctx.G.m ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n) ∧
        1 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hOld oldE *
      edgeList aNext ctx.G.m hOld1 in0 *
      edgeList aNext ctx.G.m hOut out0
  post := fun (ctx, oldE, in0, out0) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hOld : ℕ) (hOld1 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hOld, hOld1, hOut] ∧ r = 0⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hOld [] *
      edgeList aNext ctx.G.m hOld1
        (in0 ++ oldE.filter fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e)) *
      edgeList aNext ctx.G.m hOut
        (out0 ++ oldE.filter fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e))

theorem splitOldByX_meets {w : ℕ} {p : Program} {f pIsEmpty pStep K1 K2 : ℕ}
    (hp : p.procs[f]? = some (splitOldByX pIsEmpty pStep))
    (hEmp : Meets w p pIsEmpty ((edgeListIsEmptySpec w).withCost fun _ _ => K1 * 1))
    (hStep : Meets w p pStep ((splitOldStepSpec w).withCost fun _ _ => K2 * 1)) :
    Meets w p f ((splitOldByXSpec w).withCost fun x _ =>
      (K1 + K2 + 45) * x.2.1.length + K1 + 30) := by
  sep_enter ⟨ctx, oldE, in0, out0⟩ with hGvalid hall h1
  sep_step from (aNext, ctx.G.m, oldE)
  sep_while
    (fun (st : List ℕ × List ℕ × List ℕ × ℕ) =>
      ⟨[ep, ctx.G.m, aBlk, aX, aNext, hOld, hOld1, hOut, if st.1 = [] then 1 else 0, st.2.2.2],
       (∀ e ∈ st.1, e < ctx.G.m ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n) ∧
       st.2.1 ++ st.1.filter (fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e)) =
         in0 ++ oldE.filter (fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e)) ∧
       st.2.2.1 ++ st.1.filter (fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)) =
         out0 ++ oldE.filter (fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)),
       ((K1 + K2 + 45) * st.1.length : ℕ) + 10,
       [edgeStore ep ctx.G ctx.col,
        blocksAssn aBlk ctx.G.n ctx.B,
        flagArray aX ctx.G.n ctx.X,
        edgeList aNext ctx.G.m hOld st.1,
        edgeList aNext ctx.G.m hOld1 st.2.1,
        edgeList aNext ctx.G.m hOut st.2.2.1]⟩)
    (fun st => st.1.length)
    from (oldE, in0, out0, 0) with ⟨rem, curIn, curOut, t0⟩
  · cases rem with
    | nil => simp at hcond
    | cons e rest =>
      have he_ok := hinv e (List.mem_cons_self ..)
      have he_lt := he_ok.1
      have hbu_lt := he_ok.2.1
      have hbv_lt := he_ok.2.2
      have hrest_ok : ∀ x ∈ rest, x < ctx.G.m ∧
          ctx.B (ctx.G.edges.getD x (0, 0)).1 < ctx.G.n ∧
          ctx.B (ctx.G.edges.getD x (0, 0)).2 < ctx.G.n :=
        fun x hx => hinv x (List.mem_cons_of_mem e hx)
      let nextIn := if edgeInsideBlocks ctx.G ctx.B ctx.X e then curIn ++ [e] else curIn
      let nextOut := if edgeInsideBlocks ctx.G ctx.B ctx.X e then curOut else curOut ++ [e]
      have hnext_in : nextIn ++ rest.filter (fun x => decide (edgeInsideBlocks ctx.G ctx.B ctx.X x)) =
          in0 ++ oldE.filter (fun x => decide (edgeInsideBlocks ctx.G ctx.B ctx.X x)) := by
        rw [← hinv_1]; dsimp only [nextIn]; rw [List.filter_cons]
        by_cases hin : edgeInsideBlocks ctx.G ctx.B ctx.X e <;> simp [hin, List.append_assoc]
      have hnext_out : nextOut ++ rest.filter (fun x => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X x)) =
          out0 ++ oldE.filter (fun x => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X x)) := by
        rw [← hinv_2]; dsimp only [nextOut]; rw [List.filter_cons]
        by_cases hin : edgeInsideBlocks ctx.G ctx.B ctx.X e <;> simp [hin, List.append_assoc]
      sep_step from (ctx, e, rest, curIn, curOut)
      sep_step from (aNext, ctx.G.m, rest)
  · have hnil : rem = [] := by
      by_contra hne; simp [hne] at hcond
    subst hnil
    simp only [List.filter_nil, List.append_nil] at hinv_1 hinv_2
    rw [hinv_1, hinv_2]
    sep_run

/-! ### `splitNewByXU2`: Step 6 partitioning of `newEdges` -/

wram_def splitNewStep (pPop pEdgeU pEdgeV pBlockOf pFlagsTest pAppend : ℕ)
    (ep, m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut) {
  e := pPop(aNext, m, hNew)
  u := pEdgeU(ep, e)
  v := pEdgeV(ep, m, e)
  bu := pBlockOf(aBlk, u)
  bv := pBlockOf(aBlk, v)
  fu := pFlagsTest(aX, bu)
  fv := pFlagsTest(aX, bv)
  both := fu * fv
  if both == 1 {
    g1 := pFlagsTest(aU2, bu)
    g2 := pFlagsTest(aU2, bv)
    if 0 < g1 + g2 {
      t := pAppend(aNext, m, hNew2, e)
    } else {
      t := pAppend(aNext, m, hNew1, e)
    }
  } else {
    t := pAppend(aNext, m, hOut, e)
  }
  return 0
}

def splitNewStepSpec (w : ℕ) : Spec (SplitXU2Ctx × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ctx, e, rest, n1, n2, out0) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ)
      (hNew : ℕ) (hNew1 : ℕ) (hNew2 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut] ∧
        ctx.G.IsValid ∧ e < ctx.G.m ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n ∧
        2 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      flagArray aU2 ctx.G.n ctx.U2 *
      edgeList aNext ctx.G.m hNew (e :: rest) *
      edgeList aNext ctx.G.m hNew1 n1 *
      edgeList aNext ctx.G.m hNew2 n2 *
      edgeList aNext ctx.G.m hOut out0
  post := fun (ctx, e, rest, n1, n2, out0) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ)
      (hNew : ℕ) (hNew1 : ℕ) (hNew2 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut] ∧ r = 0⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      flagArray aU2 ctx.G.n ctx.U2 *
      edgeList aNext ctx.G.m hNew rest *
      edgeList aNext ctx.G.m hNew1
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e ∧ ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e
          then n1 ++ [e] else n1) *
      edgeList aNext ctx.G.m hNew2
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e ∧ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e
          then n2 ++ [e] else n2) *
      edgeList aNext ctx.G.m hOut
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e then out0 else out0 ++ [e])

theorem splitNewStep_meets {w : ℕ} {p : Program}
    {f pPop pEdgeU pEdgeV pBlockOf pFlagsTest pAppend K1 K2 K3 K4 K5 K6 : ℕ}
    (hp : p.procs[f]? = some (splitNewStep pPop pEdgeU pEdgeV pBlockOf pFlagsTest pAppend))
    (hPop : Meets w p pPop (edgeListPopSpec.withCost fun _ _ => K1 * 1))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => K2 * 1))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => K3 * 1))
    (hBlk : Meets w p pBlockOf (blockOfSpec.withCost fun _ _ => K4 * 1))
    (hFl : Meets w p pFlagsTest (flagsTestSpec.withCost fun _ _ => K5 * 1))
    (hApp : Meets w p pAppend (edgeListAppendSpec.withCost fun _ _ => K6 * 1)) :
    Meets w p f ((splitNewStepSpec w).withCost fun _ _ =>
      K1 + K2 + K3 + 2 * K4 + 4 * K5 + K6 + 150) := by
  sep_enter ⟨ctx, e, rest, n1, n2, out0⟩ with hGvalid he hbu_lt hbv_lt h2
  have hu_lt : (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n := by
    have hm : e < ctx.G.edges.length := he
    rw [List.getD_eq_getElem _ _ hm]; exact (hGvalid _ (List.getElem_mem hm)).1
  have hv_lt : (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n := by
    have hm : e < ctx.G.edges.length := he
    rw [List.getD_eq_getElem _ _ hm]; exact (hGvalid _ (List.getElem_mem hm)).2.1
  sep_step from (ctx.G.m, e, rest)
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G, ctx.col)
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.X)
  sep_step from (ctx.G.n, ctx.X)
  have hprod_lt : (if ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X then 1 else 0) *
      (if ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  sep_step
  sep_step
  · have hboth : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X := by
      rw [hfu, hfv, hu, hv] at hcond
      split_ifs at hcond with h1x h2x; simp_all
    have hin : edgeInsideBlocks ctx.G ctx.B ctx.X e :=
      (edgeInsideBlocks_iff_getD he).mpr hboth
    sep_step
    sep_step from (ctx.G.n, ctx.U2)
    sep_step
    sep_step from (ctx.G.n, ctx.U2)
    have hsum_lt : (if ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.U2 then 1 else 0) +
        (if ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.U2 then 1 else 0) < 2 ^ w := by
      split_ifs <;> omega
    sep_step
    · have hm2 : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.U2 ∨
          ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.U2 := by
        rw [hg1, hg2, hu, hv] at hcond_1
        split_ifs at hcond_1 with h1u h2u <;> simp_all
      have hmeets : edgeMeetsBlocks ctx.G ctx.B ctx.U2 e :=
        (edgeMeetsBlocks_iff_getD he).mpr hm2
      sep_step from (ctx.G.m, n2, rest.headD ctx.G.m)
      sep_run
    · have hnm2 : ¬ (ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.U2 ∨
          ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.U2) := by
        rw [hg1, hg2, hu, hv] at hcond_1
        rintro (h1u | h2u)
        · simp only [h1u, ↓reduceIte] at hcond_1; omega
        · simp only [h2u, ↓reduceIte] at hcond_1; omega
      have hnmeets : ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e := fun h =>
        hnm2 ((edgeMeetsBlocks_iff_getD he).mp h)
      sep_step from (ctx.G.m, n1, rest.headD ctx.G.m)
      sep_run
  · have hnot : ¬ (ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X) := by
      rintro ⟨h1x, h2x⟩; rw [hfu, hfv, hu, hv] at hcond; simp only [h1x, h2x, ↓reduceIte] at hcond; omega
    have hnin : ¬ edgeInsideBlocks ctx.G ctx.B ctx.X e := fun h =>
      hnot ((edgeInsideBlocks_iff_getD he).mp h)
    sep_step from (ctx.G.m, out0, rest.headD ctx.G.m)
    sep_run

wram_def splitNewByXU2 (pIsEmpty pStep : ℕ)
    (ep, m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut) {
  emp := pIsEmpty(hNew, m)
  while emp == 0 {
    t := pStep(ep, m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut)
    emp := pIsEmpty(hNew, m)
  }
  return 0
}

def splitNewByXU2Spec (w : ℕ) : Spec (SplitXU2Ctx × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ctx, newE, n1, n2, out0) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ)
      (hNew : ℕ) (hNew1 : ℕ) (hNew2 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut] ∧
        ctx.G.IsValid ∧
        (∀ e ∈ newE, e < ctx.G.m ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n) ∧
        2 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      flagArray aU2 ctx.G.n ctx.U2 *
      edgeList aNext ctx.G.m hNew newE *
      edgeList aNext ctx.G.m hNew1 n1 *
      edgeList aNext ctx.G.m hNew2 n2 *
      edgeList aNext ctx.G.m hOut out0
  post := fun (ctx, newE, n1, n2, out0) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ)
      (hNew : ℕ) (hNew1 : ℕ) (hNew2 : ℕ) (hOut : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut] ∧ r = 0⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      flagArray aU2 ctx.G.n ctx.U2 *
      edgeList aNext ctx.G.m hNew [] *
      edgeList aNext ctx.G.m hNew1
        (n1 ++ newE.filter fun e =>
          decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧ ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) *
      edgeList aNext ctx.G.m hNew2
        (n2 ++ newE.filter fun e =>
          decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) *
      edgeList aNext ctx.G.m hOut
        (out0 ++ newE.filter fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e))

theorem splitNewByXU2_meets {w : ℕ} {p : Program} {f pIsEmpty pStep K1 K2 : ℕ}
    (hp : p.procs[f]? = some (splitNewByXU2 pIsEmpty pStep))
    (hEmp : Meets w p pIsEmpty ((edgeListIsEmptySpec w).withCost fun _ _ => K1 * 1))
    (hStep : Meets w p pStep ((splitNewStepSpec w).withCost fun _ _ => K2 * 1)) :
    Meets w p f ((splitNewByXU2Spec w).withCost fun x _ =>
      (K1 + K2 + 50) * x.2.1.length + K1 + 30) := by
  sep_enter ⟨ctx, newE, n1, n2, out0⟩ with hGvalid hall h2
  sep_step from (aNext, ctx.G.m, newE)
  sep_while
    (fun (st : List ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
      ⟨[ep, ctx.G.m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hOut,
        if st.1 = [] then 1 else 0, st.2.2.2.2],
       (∀ e ∈ st.1, e < ctx.G.m ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
          ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n) ∧
       st.2.1 ++ st.1.filter (fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) =
         n1 ++ newE.filter (fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) ∧
       st.2.2.1 ++ st.1.filter (fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) =
         n2 ++ newE.filter (fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) ∧
       st.2.2.2.1 ++ st.1.filter (fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)) =
         out0 ++ newE.filter (fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)),
       ((K1 + K2 + 50) * st.1.length : ℕ) + 10,
       [edgeStore ep ctx.G ctx.col,
        blocksAssn aBlk ctx.G.n ctx.B,
        flagArray aX ctx.G.n ctx.X,
        flagArray aU2 ctx.G.n ctx.U2,
        edgeList aNext ctx.G.m hNew st.1,
        edgeList aNext ctx.G.m hNew1 st.2.1,
        edgeList aNext ctx.G.m hNew2 st.2.2.1,
        edgeList aNext ctx.G.m hOut st.2.2.2.1]⟩)
    (fun st => st.1.length)
    from (newE, n1, n2, out0, 0) with ⟨rem, curN1, curN2, curOut, t0⟩
  · cases rem with
    | nil => simp at hcond
    | cons e rest =>
      have he_ok := hinv e (List.mem_cons_self ..)
      have he_lt := he_ok.1
      have hbu_lt := he_ok.2.1
      have hbv_lt := he_ok.2.2
      have hrest_ok : ∀ x ∈ rest, x < ctx.G.m ∧
          ctx.B (ctx.G.edges.getD x (0, 0)).1 < ctx.G.n ∧
          ctx.B (ctx.G.edges.getD x (0, 0)).2 < ctx.G.n :=
        fun x hx => hinv x (List.mem_cons_of_mem e hx)
      let nextN1 := if edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e then curN1 ++ [e] else curN1
      let nextN2 := if edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          edgeMeetsBlocks ctx.G ctx.B ctx.U2 e then curN2 ++ [e] else curN2
      let nextOut := if edgeInsideBlocks ctx.G ctx.B ctx.X e then curOut else curOut ++ [e]
      have h1_eq : nextN1 ++ rest.filter (fun x => decide (edgeInsideBlocks ctx.G ctx.B ctx.X x ∧
          ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 x)) =
          n1 ++ newE.filter (fun x => decide (edgeInsideBlocks ctx.G ctx.B ctx.X x ∧
          ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 x)) := by
        rw [← hinv_1]; dsimp only [nextN1]; rw [List.filter_cons]
        by_cases h1 : edgeInsideBlocks ctx.G ctx.B ctx.X e ∧ ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e <;>
          simp [h1, List.append_assoc]
      have h2_eq : nextN2 ++ rest.filter (fun x => decide (edgeInsideBlocks ctx.G ctx.B ctx.X x ∧
          edgeMeetsBlocks ctx.G ctx.B ctx.U2 x)) =
          n2 ++ newE.filter (fun x => decide (edgeInsideBlocks ctx.G ctx.B ctx.X x ∧
          edgeMeetsBlocks ctx.G ctx.B ctx.U2 x)) := by
        rw [← hinv_2]; dsimp only [nextN2]; rw [List.filter_cons]
        by_cases h2 : edgeInsideBlocks ctx.G ctx.B ctx.X e ∧ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e <;>
          simp [h2, List.append_assoc]
      have h3_eq : nextOut ++ rest.filter (fun x => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X x)) =
          out0 ++ newE.filter (fun x => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X x)) := by
        rw [← hinv_3]; dsimp only [nextOut]; rw [List.filter_cons]
        by_cases hin : edgeInsideBlocks ctx.G ctx.B ctx.X e <;> simp [hin, List.append_assoc]
      sep_step from (ctx, e, rest, curN1, curN2, curOut)
      sep_step from (aNext, ctx.G.m, rest)
  · have hnil : rem = [] := by
      by_contra hne; simp [hne] at hcond
    subst hnil
    simp only [List.filter_nil, List.append_nil] at hinv_1 hinv_2 hinv_3
    rw [hinv_1, hinv_2, hinv_3]
    sep_run

/-! ### Module bundling the edge-list partitioning helpers -/

def recSplitMod : Module String :=
  ⟨[("add_splitOldStep", fun idx =>
      splitOldStep (idx "edgeListPop") (idx "edgeU") (idx "edgeV")
        (idx "blockOf") (idx "flagsTest") (idx "edgeListAppend")),
    ("add_splitOld", fun idx => splitOldByX (idx "edgeListIsEmpty") (idx "add_splitOldStep")),
    ("add_splitNewStep", fun idx =>
      splitNewStep (idx "edgeListPop") (idx "edgeU") (idx "edgeV")
        (idx "blockOf") (idx "flagsTest") (idx "edgeListAppend")),
    ("add_splitNew", fun idx => splitNewByXU2 (idx "edgeListIsEmpty") (idx "add_splitNewStep"))]⟩

theorem recSplitMod_noRand : recSplitMod.NoRand := by wram_no_rand

/-- Uniform per-edge cost constant for `add_splitOld`. -/
def splitOldUnitCost (Ke Kp Ka Ku Kv Kb Kf : ℕ) : ℕ :=
  Ke + Kp + Ku + Kv + 2 * Kb + 2 * Kf + Ka + 165

/-- Uniform per-edge cost constant for `add_splitNew`. -/
def splitNewUnitCost (Ke Kp Ka Ku Kv Kb Kf : ℕ) : ℕ :=
  Ke + Kp + Ku + Kv + 2 * Kb + 4 * Kf + Ka + 200

theorem recSplitMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {Ke Kp Ka Ku Kv Kb Kf : ℕ}
    (hp : recSplitMod.Placed p idx)
    (hEmp : Meets w p (idx "edgeListIsEmpty") ((edgeListIsEmptySpec w).withCost fun _ _ => Ke))
    (hPop : Meets w p (idx "edgeListPop") (edgeListPopSpec.withCost fun _ _ => Kp))
    (hApp : Meets w p (idx "edgeListAppend") (edgeListAppendSpec.withCost fun _ _ => Ka))
    (hU : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => Ku))
    (hV : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => Kv))
    (hBlk : Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => Kb))
    (hFl : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => Kf)) :
    Meets w p (idx "add_splitOld") ((splitOldByXSpec w).withCost fun x _ =>
      splitOldUnitCost Ke Kp Ka Ku Kv Kb Kf * (x.2.1.length + 1)) ∧
    Meets w p (idx "add_splitNew") ((splitNewByXU2Spec w).withCost fun x _ =>
      splitNewUnitCost Ke Kp Ka Ku Kv Kb Kf * (x.2.1.length + 1)) := by
  have hEmp' : Meets w p (idx "edgeListIsEmpty") ((edgeListIsEmptySpec w).withCost fun _ _ => Ke * 1) :=
    hEmp.withCost_mono fun _ _ => by simp
  have hPop' : Meets w p (idx "edgeListPop") (edgeListPopSpec.withCost fun _ _ => Kp * 1) :=
    hPop.withCost_mono fun _ _ => by simp
  have hApp' : Meets w p (idx "edgeListAppend") (edgeListAppendSpec.withCost fun _ _ => Ka * 1) :=
    hApp.withCost_mono fun _ _ => by simp
  have hU' : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => Ku * 1) :=
    hU.withCost_mono fun _ _ => by simp
  have hV' : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => Kv * 1) :=
    hV.withCost_mono fun _ _ => by simp
  have hBlk' : Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => Kb * 1) :=
    hBlk.withCost_mono fun _ _ => by simp
  have hFl' : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => Kf * 1) :=
    hFl.withCost_mono fun _ _ => by simp
  have hOStep := splitOldStep_meets
    (hp.get (n := "add_splitOldStep") (b := fun idx =>
      splitOldStep (idx "edgeListPop") (idx "edgeU") (idx "edgeV")
        (idx "blockOf") (idx "flagsTest") (idx "edgeListAppend")) (by simp [recSplitMod]))
    hPop' hU' hV' hBlk' hFl' hApp'
  have hNStep := splitNewStep_meets
    (hp.get (n := "add_splitNewStep") (b := fun idx =>
      splitNewStep (idx "edgeListPop") (idx "edgeU") (idx "edgeV")
        (idx "blockOf") (idx "flagsTest") (idx "edgeListAppend")) (by simp [recSplitMod]))
    hPop' hU' hV' hBlk' hFl' hApp'
  have hSO := splitOldByX_meets (K2 := Kp + Ku + Kv + 2 * Kb + 2 * Kf + Ka + 120)
    (hp.get (n := "add_splitOld") (b := fun idx =>
      splitOldByX (idx "edgeListIsEmpty") (idx "add_splitOldStep")) (by simp [recSplitMod]))
    hEmp' (hOStep.withCost_mono fun _ _ => by simp)
  have hSN := splitNewByXU2_meets (K2 := Kp + Ku + Kv + 2 * Kb + 4 * Kf + Ka + 150)
    (hp.get (n := "add_splitNew") (b := fun idx =>
      splitNewByXU2 (idx "edgeListIsEmpty") (idx "add_splitNewStep")) (by simp [recSplitMod]))
    hEmp' (hNStep.withCost_mono fun _ _ => by simp)
  refine ⟨hSO.withCost_mono fun x _ => ?_, hSN.withCost_mono fun x _ => ?_⟩
  · unfold splitOldUnitCost; nlinarith
  · unfold splitNewUnitCost; nlinarith

end Arboricity.Add
