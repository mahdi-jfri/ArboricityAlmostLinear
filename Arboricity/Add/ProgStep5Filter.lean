module

public import Arboricity.Add.ProgReverseH

/-!
# Step 5 helpers: `shouldMerge` test and outside-edge filtering

This file implements the helper procedures for Step 5 ("Merge") of Section 4.1, all with uniform
`w`-independent `Meets` bounds:

* `testShouldMerge` (`testShouldMergeSpec`): tests `shouldMerge t inp X` (`|U| = 1 ∨ t * |U| < |X|`)
  in `O(1)` time (`testShouldMergeConst = 30`).
* `filterOutsideStep` (`filterOutsideStepSpec`): processes one popped edge `e`, appending it to
  `hRet` iff it has an endpoint outside `X` (`¬ edgeInsideBlocks G B X e`), and otherwise releasing
  its `aNext` cell (edges inside `X` are stored in `I(b)` or left uncolored inside `b`). Cost `O(1)`.
* `filterOutsideList` (`filterOutsideListSpec`): drains an `edgeList` `hSrc`, appending every edge
  with an endpoint outside `X` onto `hRet`. Cost `O(|srcE| + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### `testShouldMerge`: Step 5 merge condition `|U| = 1 ∨ t * |U| < |X|` -/

wram_def testShouldMerge (t, uLen, xLen) {
  if uLen == 1 {
    return 1
  }
  prod := t * uLen
  if prod < xLen {
    return 1
  }
  return 0
}

instance (t : ℕ) (inp : CallInput) (X : Finset ℕ) : Decidable (shouldMerge t inp X) := by
  unfold shouldMerge; infer_instance

/-- Test Step 5's merge condition `shouldMerge t inp X` (`|U| = 1 ∨ t * |U| < |X|`) in `O(1)`. -/
def testShouldMergeSpec (w : ℕ) : Spec (ℕ × CallInput × Finset ℕ) where
  pre := fun (t, inp, X) args =>
    ⌜args = [t, inp.U.length, X.card] ∧ t * inp.U.length < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (t, inp, X) args r =>
    ⌜args = [t, inp.U.length, X.card] ∧ r = if shouldMerge t inp X then 1 else 0⌝

/-- Uniform `w`-independent cost constant for `testShouldMerge`. -/
def testShouldMergeConst : ℕ := 30

theorem testShouldMerge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some testShouldMerge) :
    Meets w p f ((testShouldMergeSpec w).withCost fun _ _ => testShouldMergeConst * 1) := by
  unfold testShouldMergeConst
  simp only [Nat.mul_one]
  sep_enter ⟨t, inp, X⟩ with hprod h1
  sep_step
  · have hm : shouldMerge t inp X := Or.inl hcond
    sep_step
  · sep_step
    sep_step
    sep_step
    · have hm : shouldMerge t inp X := Or.inr (by omega)
      sep_step
    · have hnm : ¬ shouldMerge t inp X := by
        unfold shouldMerge; push Not; exact ⟨hcond, by omega⟩
      sep_run

/-! ### `filterOutsideStep`: classify one popped edge as outside vs inside `X` -/

wram_def filterOutsideStep (pEdgeU pEdgeV pBlockOf pFlagsTest pAppend : ℕ)
    (ep, m, aBlk, aX, aNext, hRet, e) {
  u := pEdgeU(ep, e)
  v := pEdgeV(ep, m, e)
  bu := pBlockOf(aBlk, u)
  bv := pBlockOf(aBlk, v)
  uIn := pFlagsTest(aX, bu)
  vIn := pFlagsTest(aX, bv)
  if uIn == 1 {
    if vIn == 1 {
      t := 0
    } else {
      t := pAppend(aNext, m, hRet, e)
    }
  } else {
    t := pAppend(aNext, m, hRet, e)
  }
  return 0
}

/-- Append popped edge `e` (owning `aNext + e ↦ oldNxt`) to `hRet` iff `e` has an endpoint
outside `X` (`¬ edgeInsideBlocks ctx.G ctx.B ctx.X e`); edges inside `X` are dropped (their
`aNext` cell is reclaimed by `gc`). Cost `O(1)`. -/
def filterOutsideStepSpec (w : ℕ) : Spec (ApplyOutCtx × (ℕ → ℕ) × List ℕ × ℕ) where
  pre := fun (ctx, col, retE, oldNxt) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hRet : ℕ) (e : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hRet, e] ∧ ctx.G.IsValid ∧ e < ctx.G.m ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n ∧
        ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G col * blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hRet retE * (aNext + e ↦ oldNxt)
  post := fun (ctx, col, retE, _) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hRet : ℕ) (e : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hRet, e] ∧ r = 0⌝ *
      edgeStore ep ctx.G col * blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hRet
        (if edgeInsideBlocks ctx.G ctx.B ctx.X e then retE else retE ++ [e])

/-- Uniform `w`-independent cost constant for `filterOutsideStep`. -/
def filterOutsideStepConst (K1 K2 K3 K4 K5 : ℕ) : ℕ :=
  K1 + K2 + 2 * K3 + 2 * K4 + K5 + 100

theorem filterOutsideStep_meets {w : ℕ} {p : Program}
    {f pEdgeU pEdgeV pBlockOf pFlagsTest pAppend : ℕ}
    {K1 K2 K3 K4 K5 : ℕ}
    (hp : p.procs[f]? = some (filterOutsideStep pEdgeU pEdgeV pBlockOf pFlagsTest pAppend))
    (hU : Meets w p pEdgeU (edgeUSpec.withCost fun _ _ => K1 * 1))
    (hV : Meets w p pEdgeV (edgeVSpec.withCost fun _ _ => K2 * 1))
    (hBlk : Meets w p pBlockOf (blockOfSpec.withCost fun _ _ => K3 * 1))
    (hFl : Meets w p pFlagsTest (flagsTestSpec.withCost fun _ _ => K4 * 1))
    (hApp : Meets w p pAppend (edgeListAppendSpec.withCost fun _ _ => K5 * 1)) :
    Meets w p f ((filterOutsideStepSpec w).withCost fun _ _ =>
      filterOutsideStepConst K1 K2 K3 K4 K5 * 1) := by
  unfold filterOutsideStepConst
  simp only [Nat.mul_one]
  sep_enter ⟨ctx, col, retE, oldNxt⟩ with hGvalid he hbu_lt hbv_lt h1
  have hmemE : ctx.G.edges.getD e (0, 0) ∈ ctx.G.edges := by
    rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
  have hu_lt : (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n := (hGvalid _ hmemE).1
  have hv_lt : (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n := (hGvalid _ hmemE).2.1
  have hins := edgeInsideBlocks_iff_getD (G := ctx.G) (blk := ctx.B) (B := ctx.X) he
  sep_step from (ctx.G, col)
  sep_step from (ctx.G, col)
  subst hu hv
  sep_step from (ctx.G.n, ctx.B)
  sep_step from (ctx.G.n, ctx.B)
  subst hbu hbv
  sep_step from (ctx.G.n, ctx.X)
  sep_step from (ctx.G.n, ctx.X)
  sep_step
  · have hbu_in : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∈ ctx.X := by
      by_contra hnot; rw [huIn] at hcond; simp only [hnot, ↓reduceIte] at hcond; omega
    sep_step
    · have hbv_in : ctx.B (ctx.G.edges.getD e (0, 0)).2 ∈ ctx.X := by
        by_contra hnot; rw [hvIn] at hcond_1; simp only [hnot, ↓reduceIte] at hcond_1; omega
      have hsame : (if edgeInsideBlocks ctx.G ctx.B ctx.X e then retE else retE ++ [e]) =
          retE := by simp only [hins.2 ⟨hbu_in, hbv_in⟩, ↓reduceIte]
      sep_run
      exact hsame.symm
    · have hbv_not : ctx.B (ctx.G.edges.getD e (0, 0)).2 ∉ ctx.X := by
        intro hin; rw [hvIn] at hcond_1; simp only [hin, ↓reduceIte] at hcond_1; exact hcond_1 rfl
      have hnot : ¬ edgeInsideBlocks ctx.G ctx.B ctx.X e := fun h => hbv_not (hins.1 h).2
      have hupd : (if edgeInsideBlocks ctx.G ctx.B ctx.X e then retE else retE ++ [e]) =
          retE ++ [e] := by simp only [hnot, ↓reduceIte]
      sep_step from (ctx.G.m, retE, oldNxt)
      sep_step
      exact hupd.symm
  · have hbu_not : ctx.B (ctx.G.edges.getD e (0, 0)).1 ∉ ctx.X := by
      intro hin; rw [huIn] at hcond; simp only [hin, ↓reduceIte] at hcond; exact hcond rfl
    have hnot : ¬ edgeInsideBlocks ctx.G ctx.B ctx.X e := fun h => hbu_not (hins.1 h).1
    have hupd : (if edgeInsideBlocks ctx.G ctx.B ctx.X e then retE else retE ++ [e]) =
        retE ++ [e] := by simp only [hnot, ↓reduceIte]
    sep_step from (ctx.G.m, retE, oldNxt)
    sep_step
    exact hupd.symm

/-! ### `filterOutsideList`: drain an edge list, keeping only edges outside `X` -/

wram_def filterOutsideList (pIsEmpty pPop pStep : ℕ)
    (ep, m, aBlk, aX, aNext, hSrc, hRet) {
  emp := pIsEmpty(hSrc, m)
  while emp == 0 {
    e := pPop(aNext, m, hSrc)
    t := pStep(ep, m, aBlk, aX, aNext, hRet, e)
    emp := pIsEmpty(hSrc, m)
  }
  return 0
}

/-- Drain `hSrc` (`srcE`), appending every edge with an endpoint outside `X` onto `hRet` (`retE`),
leaving `hSrc` empty. Cost `O(|srcE| + 1)`. -/
def filterOutsideListSpec (w : ℕ) : Spec (ApplyOutCtx × (ℕ → ℕ) × List ℕ × List ℕ) where
  pre := fun (ctx, col, srcE, retE) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hSrc : ℕ) (hRet : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hSrc, hRet] ∧ ctx.G.IsValid ∧ 1 < 2 ^ w⌝ *
      edgeStore ep ctx.G col * blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hSrc srcE * edgeList aNext ctx.G.m hRet retE
  post := fun (ctx, col, srcE, retE) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aNext : ℕ) (hSrc : ℕ) (hRet : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aNext, hSrc, hRet] ∧ r = 0⌝ *
      edgeStore ep ctx.G col * blocksAssn aBlk ctx.G.n ctx.B * flagArray aX ctx.G.n ctx.X *
      edgeList aNext ctx.G.m hSrc [] *
      edgeList aNext ctx.G.m hRet
        (retE ++ srcE.filter (fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)))

private theorem filter_cons_not_inside (ctx : ApplyOutCtx) (e : ℕ) (rest acc : List ℕ) :
    (if edgeInsideBlocks ctx.G ctx.B ctx.X e then acc else acc ++ [e]) ++
      rest.filter (fun j => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X j)) =
    acc ++ (e :: rest).filter (fun j => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X j)) := by
  by_cases h : edgeInsideBlocks ctx.G ctx.B ctx.X e
  · simp [h]
  · simp [h, List.append_assoc]

/-- Uniform `w`-independent cost constant for `filterOutsideList`. -/
def filterOutsideListConst (K1 K2 K3 : ℕ) : ℕ :=
  2 * K1 + K2 + K3 + 85

/-- Explicit `w`-independent cost function for `filterOutsideList`. -/
def filterOutsideListCost (K1 K2 K3 : ℕ)
    (x : ApplyOutCtx × (ℕ → ℕ) × List ℕ × List ℕ) (_ : List ℕ) : ℕ :=
  filterOutsideListConst K1 K2 K3 * (x.2.2.1.length + 1)

theorem filterOutsideList_meets {w : ℕ} {p : Program}
    {f pIsEmpty pPop pStep K1 K2 K3 : ℕ}
    (hp : p.procs[f]? = some (filterOutsideList pIsEmpty pPop pStep))
    (hEmp : Meets w p pIsEmpty ((edgeListIsEmptySpec w).withCost fun _ _ => K1 * 1))
    (hPop : Meets w p pPop (edgeListPopSpec.withCost fun _ _ => K2 * 1))
    (hStep : Meets w p pStep ((filterOutsideStepSpec w).withCost fun _ _ => K3 * 1)) :
    Meets w p f ((filterOutsideListSpec w).withCost (filterOutsideListCost K1 K2 K3)) := by
  have hraw : Meets w p f ((filterOutsideListSpec w).withCost fun x _ =>
      (K1 + K2 + K3 + 45) * x.2.2.1.length + K1 + 40) := by
    sep_enter ⟨ctx, col, srcE, retE⟩ with hGvalid h1
    sep_apply blocksAssn_isBlockPart (a := aBlk) (n := ctx.G.n) (blk := ctx.B)
    let pred : ℕ → Bool := fun j => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X j)
    sep_step from (aNext, ctx.G.m, srcE)
    sep_while (fun (st : List ℕ × List ℕ × ℕ) =>
      (⟨[ep, ctx.G.m, aBlk, aX, aNext, hSrc, hRet,
          if st.1 = [] then 1 else 0, st.2.2, 0],
        st.2.1 ++ st.1.filter pred = retE ++ srcE.filter pred,
        ((K1 + K2 + K3 + 35) * st.1.length : ℕ) + 15,
        [edgeStore ep ctx.G col, blocksAssn aBlk ctx.G.n ctx.B, flagArray aX ctx.G.n ctx.X,
         edgeList aNext ctx.G.m hSrc st.1, edgeList aNext ctx.G.m hRet st.2.1]⟩ : SInv))
      (fun st => st.1.length) from (srcE, retE, 0) with ⟨rem, acc, te⟩
    · cases rem with
      | nil => simp at hcond
      | cons e rest =>
        sep_step from (ctx.G.m, e, rest) with he_lt
        have hmemE : ctx.G.edges.getD e (0, 0) ∈ ctx.G.edges := by
          rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt
        have hbu_lt : ctx.B (ctx.G.edges.getD e (0, 0)).1 < ctx.G.n :=
          h.1 _ (hGvalid _ hmemE).1
        have hbv_lt : ctx.B (ctx.G.edges.getD e (0, 0)).2 < ctx.G.n :=
          h.1 _ (hGvalid _ hmemE).2.1
        let acc' := if edgeInsideBlocks ctx.G ctx.B ctx.X e then acc else acc ++ [e]
        have hnextInv : acc' ++ rest.filter pred = retE ++ srcE.filter pred := by
          dsimp only [acc', pred]
          rw [filter_cons_not_inside ctx e rest acc]
          exact hinv
        sep_step from (ctx, col, acc, rest.headD ctx.G.m)
        sep_step from (aNext, ctx.G.m, rest)
    · have hnil : rem = [] := by
        by_contra hne
        simp [hne] at hcond
      subst hnil
      simp only [List.filter_nil, List.append_nil] at hinv
      rw [hinv]
      sep_step
  refine hraw.withCost_mono fun x _ => ?_
  unfold filterOutsideListCost filterOutsideListConst
  have h1 : (2 * K1 + K2 + K3 + 85) * (x.2.2.1.length + 1) =
      (K1 + K2 + K3 + 45) * x.2.2.1.length + (K1 + 40) * x.2.2.1.length +
      2 * K1 + K2 + K3 + 85 := by ring
  omega

end Arboricity.Add
