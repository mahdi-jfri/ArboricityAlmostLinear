module

public import Arboricity.Add.ProgStep3
public import Arboricity.Add.ProgRecSplit
public import Arboricity.Add.CallSize
public import Arboricity.Add.DivideStep

/-!
# Step 6 of Theorem 4: dividing `U`, preparing both children's inputs, and reattaching outside edges

This file implements Step 6 ("Divide") of the recursive procedure in Section 4.1, using the
edge-list partitioners `splitOldByX` and
`splitNewByXU2` from `Arboricity/Add/ProgRecSplit.lean`:

> **Divide.** Otherwise, `|U| ≥ 2` and `|X| ≤ t|U|`. Save the old and new edges with an endpoint
> outside `X` and their proposed colors from Step 2. Restore the old edges inside `X \ U` to their
> colors before Step 2. Split `U` into its first `⌈|U|/2⌉` vertices (the *first half*) and
> remaining `⌊|U|/2⌋` vertices (the *second half*).
> (a) Recursively add the first half to `X \ U`. Give it the restored old edges inside `X \ U`,
>     and the new edges inside `X` avoiding the second half.
> (b) Recursively add the second half to the blocks from the first call. Give it the first call's
>     returned edges as old edges, and the new edges inside `X` meeting the second half.
> Reattach the saved outside edges at their endpoints' current blocks. Return them with the edges
> from the second call.

* `step6InitHeaders` (`step6InitHeadersSpec`): initializes the 5 child edge-list headers in a
  10-word block `hHdrs` (`hOld1 = hHdrs`, `hNew1 = hHdrs + 2`, `hNew2 = hHdrs + 4`,
  `hRet1 = hHdrs + 6`, `hRet2 = hHdrs + 8`) in `O(1)`.
* `step6SplitLists` (`step6SplitListsSpec`): sets `aU2` flags for `secondHalf U`, partitions
  `hOld` (`splitOldByX`) and `hNew` (`splitNewByXU2`), and clears `aU2`. Cost `O(|U₂| + |oldE| + |newE| + 1)`.
* `step6Pre` (`step6PreSpec`): accepts proposed colors only outside `X` (`applyProposedOutside`,
  producing `(step6PreState out).col` and keeping restored old colors inside `X \ U` intact),
  initializes the 5 child headers, splits `U` into `firstHalf U` and `secondHalf U` in place,
  forms the inputs of both children (`step6Child1Input`, and the `newEdges` part of
  `step6Child2Input` independent of child 1) and the saved outside edges (`outsideEdges`) at
  `hRet`, clears `aX` and `aU2`, and returns `mid = (|U| + 1) / 2`.
  Cost `O(|U| + |oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant `step6PreConst`.
* `step6Post` (`step6PostSpec`): reattaches the saved outside edges (no scan needed, as endpoints
  look up blocks via `blocksAssn`) and concatenates child 2's returned edges `hRet2` onto `hRet`
  in `O(1)`, producing `step6Ret`.
* `step6Mod`: `WordRAM.Module String` bundling all four procedures with uniform `w`-independent
  `step6Mod_meets` and `step6Mod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### `step6InitHeaders`: initialize 5 empty edge-list headers in `hHdrs .. hHdrs + 9` -/

wram_def step6InitHeaders (pEdgeListNew : ℕ) (m, hHdrs) {
  t := pEdgeListNew(hHdrs, m)
  a := hHdrs + 2
  t := pEdgeListNew(a, m)
  a := a + 2
  t := pEdgeListNew(a, m)
  a := a + 2
  t := pEdgeListNew(a, m)
  a := a + 2
  t := pEdgeListNew(a, m)
  return 0
}

/-- Initialize a 10-word block at `hHdrs` into 5 empty edge-list headers at offsets `0, 2, 4, 6, 8`. -/
def step6InitHeadersSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (_aNext, m) args => ⨆ hHdrs : ℕ,
    ⌜args = [m, hHdrs] ∧ m < 2 ^ w ∧ 2 < 2 ^ w⌝ * Assn.block hHdrs 10
  post := fun (aNext, m) args r => ⨆ hHdrs : ℕ,
    ⌜args = [m, hHdrs] ∧ r = 0⌝ *
    edgeList aNext m hHdrs [] *
    edgeList aNext m (hHdrs + 2) [] *
    edgeList aNext m (hHdrs + 4) [] *
    edgeList aNext m (hHdrs + 6) [] *
    edgeList aNext m (hHdrs + 8) []

/-- Uniform `w`-independent cost constant for `step6InitHeaders`. -/
def step6InitHeadersConst (KNew : ℕ) : ℕ :=
  5 * KNew + 60

private theorem block_split_10 (a : ℕ) :
    Assn.block a 10 =
      Assn.block a 2 * Assn.block (a + 2) 2 * Assn.block (a + 4) 2 *
      Assn.block (a + 6) 2 * Assn.block (a + 8) 2 := by
  have h1 : Assn.block a 10 = Assn.block a 2 * Assn.block (a + 2) 8 := by
    rw [show (10 : ℕ) = 2 + 8 by omega, Assn.block_add]
  have h2 : Assn.block (a + 2) 8 = Assn.block (a + 2) 2 * Assn.block (a + 4) 6 := by
    rw [show (8 : ℕ) = 2 + 6 by omega, Assn.block_add, show a + 2 + 2 = a + 4 by omega]
  have h3 : Assn.block (a + 4) 6 = Assn.block (a + 4) 2 * Assn.block (a + 6) 4 := by
    rw [show (6 : ℕ) = 2 + 4 by omega, Assn.block_add, show a + 4 + 2 = a + 6 by omega]
  have h4 : Assn.block (a + 6) 4 = Assn.block (a + 6) 2 * Assn.block (a + 8) 2 := by
    rw [show (4 : ℕ) = 2 + 2 by omega, Assn.block_add, show a + 6 + 2 = a + 8 by omega]
  rw [h1, h2, h3, h4]
  simp only [mul_assoc]

theorem step6InitHeaders_meets {w : ℕ} {p : Program} {f pEdgeListNew KNew : ℕ}
    (hp : p.procs[f]? = some (step6InitHeaders pEdgeListNew))
    (hNew : Meets w p pEdgeListNew ((edgeListNewSpec w).withCost fun _ _ => KNew * 1)) :
    Meets w p f ((step6InitHeadersSpec w).withCost fun _ _ => step6InitHeadersConst KNew * 1) := by
  unfold step6InitHeadersConst
  simp only [Nat.mul_one]
  sep_enter ⟨aNext, m⟩ with hm h2
  have hblk : Assn.block hHdrs 10 = ⨆ ys : List ℕ, ⌜ys.length = 10⌝ * Assn.list hHdrs ys := rfl
  sep_apply hblk
  sep_words
  have hne : ys ≠ [] := by intro he; rw [he] at h; simp at h
  have hfit10 : hHdrs + 10 ≤ 2 ^ w := by
    have := ‹ys ≠ [] → hHdrs + ys.length ≤ 2 ^ w› hne
    omega
  sep_apply Assn.list_le_block (a := hHdrs) h
  sep_apply block_split_10 hHdrs
  sep_step from (aNext, m)
  sep_step
  sep_step from (aNext, m)
  sep_step
  sep_step from (aNext, m)
  sep_step
  sep_step from (aNext, m)
  sep_step
  sep_step from (aNext, m)
  sep_step

/-! ### `step6SplitLists`: set `aU2`, split `hOld` and `hNew`, clear `aU2` -/

wram_def step6SplitLists (pFlagsSet pSplitOld pSplitNew pFlagsClear : ℕ)
    (ep, m, aBlk, aX, aU2, aNext, u2Arr, u2Len, hOld, hNew, hRet, hHdrs) {
  t := pFlagsSet(aU2, u2Arr, u2Len)
  t := pSplitOld(ep, m, aBlk, aX, aNext, hOld, hHdrs, hRet)
  hNew1 := hHdrs + 2
  hNew2 := hNew1 + 2
  t := pSplitNew(ep, m, aBlk, aX, aU2, aNext, hNew, hNew1, hNew2, hRet)
  t := pFlagsClear(aU2, u2Arr, u2Len)
  return 0
}

/-- Partition `hOld` (`oldE`) and `hNew` (`newE`) using `aX` and `secondHalf U` (`u2`), setting and
clearing `aU2` around the partition. Cost `O(|u2| + |oldE| + |newE| + 1)`. -/
def step6SplitListsSpec (w : ℕ) : Spec (SplitXU2Ctx × List ℕ × List ℕ × List ℕ) where
  pre := fun (ctx, u2, oldE, newE) args =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ) (u2Arr : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (hHdrs : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aU2, aNext, u2Arr, u2.length, hOld, hNew, hRet, hHdrs] ∧
        ctx.G.IsValid ∧ u2.toFinset = ctx.U2 ∧ (∀ v ∈ u2, v < ctx.G.n) ∧ 2 < 2 ^ w⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      flagArray aU2 ctx.G.n ∅ *
      Assn.list u2Arr u2 *
      edgeList aNext ctx.G.m hOld oldE *
      edgeList aNext ctx.G.m hNew newE *
      edgeList aNext ctx.G.m hRet [] *
      edgeList aNext ctx.G.m hHdrs [] *
      edgeList aNext ctx.G.m (hHdrs + 2) [] *
      edgeList aNext ctx.G.m (hHdrs + 4) []
  post := fun (ctx, u2, oldE, newE) args r =>
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ) (u2Arr : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (hHdrs : ℕ),
      ⌜args = [ep, ctx.G.m, aBlk, aX, aU2, aNext, u2Arr, u2.length, hOld, hNew, hRet, hHdrs] ∧
        r = 0⌝ *
      edgeStore ep ctx.G ctx.col *
      blocksAssn aBlk ctx.G.n ctx.B *
      flagArray aX ctx.G.n ctx.X *
      flagArray aU2 ctx.G.n ∅ *
      Assn.list u2Arr u2 *
      edgeList aNext ctx.G.m hOld [] *
      edgeList aNext ctx.G.m hNew [] *
      edgeList aNext ctx.G.m hRet
        (([] ++ oldE.filter fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)) ++
          newE.filter fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)) *
      edgeList aNext ctx.G.m hHdrs
        ([] ++ oldE.filter fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e)) *
      edgeList aNext ctx.G.m (hHdrs + 2)
        ([] ++ newE.filter fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          ¬ edgeMeetsBlocks ctx.G ctx.B ctx.U2 e)) *
      edgeList aNext ctx.G.m (hHdrs + 4)
        ([] ++ newE.filter fun e => decide (edgeInsideBlocks ctx.G ctx.B ctx.X e ∧
          edgeMeetsBlocks ctx.G ctx.B ctx.U2 e))

private theorem edges_ok_of_all_lt {G : Multigraph} {B : ℕ → ℕ} {es : List ℕ}
    (hG : G.IsValid) (hP : IsBlockPart G.n B) (hlt : ∀ e ∈ es, e < G.m) :
    ∀ e ∈ es, e < G.m ∧ B (G.edges.getD e (0, 0)).1 < G.n ∧ B (G.edges.getD e (0, 0)).2 < G.n := by
  intro e he
  have hem : e < G.m := hlt e he
  have hmem : G.edges.getD e (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hem]; exact List.getElem_mem hem
  exact ⟨hem, hP.1 _ (hG _ hmem).1, hP.1 _ (hG _ hmem).2.1⟩

/-- Explicit `w`-independent cost function for `step6SplitLists`. -/
def step6SplitListsCost (KSet KSO KSN KClr : ℕ)
    (x : SplitXU2Ctx × List ℕ × List ℕ × List ℕ) (_ : List ℕ) : ℕ :=
  (KSet + KClr) * (x.2.1.length + 1) + KSO * (x.2.2.1.length + 1) + KSN * (x.2.2.2.length + 1) + 70

theorem step6SplitLists_meets {w : ℕ} {p : Program}
    {f pFlagsSet pSplitOld pSplitNew pFlagsClear KSet KSO KSN KClr : ℕ}
    (hp : p.procs[f]? = some (step6SplitLists pFlagsSet pSplitOld pSplitNew pFlagsClear))
    (hSet : Meets w p pFlagsSet ((flagsSetSpec w).withCost fun x _ => KSet * (x.2.2.length + 1)))
    (hSO : Meets w p pSplitOld ((splitOldByXSpec w).withCost fun x _ => KSO * (x.2.1.length + 1)))
    (hSN : Meets w p pSplitNew ((splitNewByXU2Spec w).withCost fun x _ => KSN * (x.2.1.length + 1)))
    (hClr : Meets w p pFlagsClear ((flagsClearSpec w).withCost fun x _ => KClr * (x.2.2.length + 1))) :
    Meets w p f ((step6SplitListsSpec w).withCost (step6SplitListsCost KSet KSO KSN KClr)) := by
  unfold step6SplitListsCost
  sep_enter ⟨ctx, u2, oldE, newE⟩ with hGvalid hu2Fin hu2Lt h2
  sep_apply blocksAssn_isBlockPart (a := aBlk) (n := ctx.G.n) (blk := ctx.B)
  sep_apply edgeList_all_lt_eq aNext ctx.G.m hOld oldE
  sep_apply edgeList_all_lt_eq aNext ctx.G.m hNew newE
  have holdOk := edges_ok_of_all_lt hGvalid h h_1
  have hnewOk := edges_ok_of_all_lt hGvalid h h_2
  have h1 : 1 < 2 ^ w := by omega
  sep_apply edgeList_nil aNext ctx.G.m (hHdrs + 4)
  sep_words
  sep_apply (edgeList_nil aNext ctx.G.m (hHdrs + 4)).symm
  have hHdrs4_lt : hHdrs + 4 < 2 ^ w := by omega
  have hHdrs2_lt : hHdrs + 2 < 2 ^ w := by omega
  sep_step from (ctx.G.n, (∅ : Finset ℕ), u2)
  have hu2Eq : (∅ : Finset ℕ) ∪ u2.toFinset = ctx.U2 := by rw [Finset.empty_union, hu2Fin]
  sep_apply congrArg (flagArray aU2 ctx.G.n) hu2Eq
  let ctxX : SplitXCtx := ⟨ctx.G, ctx.col, ctx.B, ctx.X⟩
  sep_step from (ctxX, oldE, ([] : List ℕ), ([] : List ℕ))
  sep_step
  sep_step
  have hh2_eq : hNew2 = hHdrs + 4 := by omega
  let outOld : List ℕ := [] ++ oldE.filter fun e => decide (¬ edgeInsideBlocks ctx.G ctx.B ctx.X e)
  sep_step from (ctx, newE, ([] : List ℕ), ([] : List ℕ), outOld)
  sep_step from (ctx.G.n, ctx.U2, u2)
  have hu2Clr : ctx.U2 \ u2.toFinset = ∅ := by rw [hu2Fin, Finset.sdiff_self]
  sep_apply congrArg (flagArray aU2 ctx.G.n) hu2Clr
  sep_step

/-! ### `step6Pre`: Step 6 before the two recursive calls -/

/-- Input data for the Step 6 pre-recursion procedure (`step6Pre`). -/
structure Step6PreInput where
  G : Multigraph
  k : ℕ
  st : State
  inp : CallInput
  out : Step2Outcome G k st inp
  edgeMap : List ℕ
  c' : ℕ → ℕ
  oldE : List ℕ
  newE : List ℕ
  xList : List ℕ

wram_def step6Pre (pApplyOut pInitHdrs pSplitLists pFlagsClear : ℕ)
    (ep, m, aBlk, aX, aU2, aNext, hEdgeMap, propCol, hM,
      uArr, uLen, xArr, xLen, hOld, hNew, hRet, hHdrs) {
  t := pApplyOut(ep, m, aBlk, aX, hEdgeMap, propCol, hM)
  t := pInitHdrs(m, hHdrs)
  mid := (uLen + 1) / 2
  u2Arr := uArr + mid
  u2Len := uLen - mid
  t := pSplitLists(ep, m, aBlk, aX, aU2, aNext, u2Arr, u2Len, hOld, hNew, hRet, hHdrs)
  t := pFlagsClear(aX, xArr, xLen)
  return mid
}

/-- **Step 6 before the calls (`step6Pre`)** (Section 4.1):
save proposed colors on outside edges (`step6PreState out`, keeping restored old colors inside
`X \ U` intact), initialize the 5 child headers at `hHdrs .. hHdrs + 9`, split `U` in place into
`firstHalf U` and `secondHalf U`, form the edge lists of `step6Child1Input`, the `newEdges` of
`step6Child2Input`, and `outsideEdges` at `hRet`, clear `aU2` and `aX`, and return
`mid = (|U| + 1) / 2`.
Cost `O(|U| + |oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant `step6PreConst`. -/
def step6PreSpec (w : ℕ) : Spec Step6PreInput where
  pre x args :=
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ)
      (uArr : ℕ) (xArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (hHdrs : ℕ),
      ⌜args = [ep, x.G.m, aBlk, aX, aU2, aNext, hEdgeMap, propCol, x.edgeMap.length,
          uArr, x.inp.U.length, xArr, x.xList.length, hOld, hNew, hRet, hHdrs] ∧
        x.G.IsValid ∧ CallPre x.G x.k x.st x.inp ∧ 2 ≤ x.inp.U.length ∧
        PropColData x.out x.edgeMap x.c' ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.xList.Nodup ∧ x.xList.toFinset = x.out.X ∧
        x.G.m < 2 ^ w ∧ x.inp.U.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      edgeStore ep x.G x.st.col *
      blocksAssn aBlk x.G.n x.st.blk *
      flagArray aX x.G.n x.out.X *
      flagArray aU2 x.G.n ∅ *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.c') *
      Assn.list uArr x.inp.U *
      Assn.list xArr x.xList *
      edgeList aNext x.G.m hOld x.oldE *
      edgeList aNext x.G.m hNew x.newE *
      edgeList aNext x.G.m hRet [] *
      Assn.block hHdrs 10
  post x args mid :=
    ⨆ (ep : ℕ) (aBlk : ℕ) (aX : ℕ) (aU2 : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ)
      (uArr : ℕ) (xArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ) (hHdrs : ℕ)
      (old1 : List ℕ) (new1 : List ℕ) (new2 : List ℕ) (outList : List ℕ),
      ⌜args = [ep, x.G.m, aBlk, aX, aU2, aNext, hEdgeMap, propCol, x.edgeMap.length,
          uArr, x.inp.U.length, xArr, x.xList.length, hOld, hNew, hRet, hHdrs] ∧
        mid = (x.inp.U.length + 1) / 2 ∧
        old1.toFinset = (step6Child1Input x.G x.st x.inp x.out.X).oldEdges ∧
        new1.toFinset = (step6Child1Input x.G x.st x.inp x.out.X).newEdges ∧
        new2.toFinset = x.inp.newEdges.filter (fun j =>
          edgeInsideBlocks x.G x.st.blk x.out.X j ∧
          edgeMeetsBlocks x.G x.st.blk (secondHalf x.inp.U).toFinset j) ∧
        outList.toFinset = outsideEdges x.G x.st x.inp x.out.X⌝ *
      edgeStore ep x.G (step6PreState x.out).col *
      blocksAssn aBlk x.G.n (step6PreState x.out).blk *
      flagArray aX x.G.n ∅ *
      flagArray aU2 x.G.n ∅ *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.c') *
      Assn.list uArr (firstHalf x.inp.U) *
      Assn.list (uArr + mid) (secondHalf x.inp.U) *
      Assn.list xArr x.xList *
      edgeList aNext x.G.m hOld [] *
      edgeList aNext x.G.m hNew [] *
      edgeList aNext x.G.m hRet outList *
      edgeList aNext x.G.m hHdrs old1 *
      edgeList aNext x.G.m (hHdrs + 2) new1 *
      edgeList aNext x.G.m (hHdrs + 4) new2 *
      edgeList aNext x.G.m (hHdrs + 6) [] *
      edgeList aNext x.G.m (hHdrs + 8) []

private theorem step6_old1_toFinset {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (X : Finset ℕ) {oldE : List ℕ}
    (hold : oldE.toFinset = inp.oldEdges) :
    ([] ++ oldE.filter fun e => decide (edgeInsideBlocks G st.blk X e)).toFinset =
      (step6Child1Input G st inp X).oldEdges := by
  ext e
  simp only [List.nil_append, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    step6Child1Input, Finset.mem_filter, ← hold]
  constructor
  · rintro ⟨he, hin⟩
    refine ⟨he, ?_⟩
    have hnotU := hpre.oldEdges_not_meets_U (hold ▸ List.mem_toFinset.mpr he)
    rcases edgeInsideBlocks_iff.mp hin with ⟨ep, hep, h1, h2⟩
    refine edgeInsideBlocks_iff.mpr ⟨ep, hep, Finset.mem_sdiff.mpr ⟨h1, fun hu => ?_⟩,
      Finset.mem_sdiff.mpr ⟨h2, fun hu => ?_⟩⟩
    · exact hnotU (edgeMeetsBlocks_iff.mpr ⟨ep, hep, Or.inl hu⟩)
    · exact hnotU (edgeMeetsBlocks_iff.mpr ⟨ep, hep, Or.inr hu⟩)
  · rintro ⟨he, hin⟩
    exact ⟨he, edgeInsideBlocks_mono Finset.sdiff_subset hin⟩

private theorem step6_new1_toFinset {G : Multigraph} {st : State} {inp : CallInput}
    (X : Finset ℕ) {newE : List ℕ} (hnew : newE.toFinset = inp.newEdges) :
    ([] ++ newE.filter fun e => decide (edgeInsideBlocks G st.blk X e ∧
      ¬ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset e)).toFinset =
      (step6Child1Input G st inp X).newEdges := by
  ext e
  simp only [List.nil_append, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    step6Child1Input, Finset.mem_filter, ← hnew]

private theorem step6_new2_toFinset {G : Multigraph} {st : State} {inp : CallInput}
    (X : Finset ℕ) {newE : List ℕ} (hnew : newE.toFinset = inp.newEdges) :
    ([] ++ newE.filter fun e => decide (edgeInsideBlocks G st.blk X e ∧
      edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset e)).toFinset =
      inp.newEdges.filter (fun j => edgeInsideBlocks G st.blk X j ∧
        edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j) := by
  ext e
  simp only [List.nil_append, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter, ← hnew]

private theorem step6_out_toFinset {G : Multigraph} {st : State} {inp : CallInput}
    (X : Finset ℕ) {oldE newE : List ℕ}
    (hold : oldE.toFinset = inp.oldEdges) (hnew : newE.toFinset = inp.newEdges) :
    (([] ++ oldE.filter fun e => decide (¬ edgeInsideBlocks G st.blk X e)) ++
      newE.filter fun e => decide (¬ edgeInsideBlocks G st.blk X e)).toFinset =
      outsideEdges G st inp X := by
  ext e
  simp only [List.nil_append, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq, outsideEdges, Finset.mem_filter, ← hold, ← hnew]
  tauto

private theorem list_split_halves (uArr : ℕ) (U : List ℕ) :
    Assn.list uArr U =
      Assn.list uArr (firstHalf U) * Assn.list (uArr + (U.length + 1) / 2) (secondHalf U) := by
  conv_lhs => rw [← firstHalf_append_secondHalf U]
  rw [Assn.list_append, firstHalf_length]

private theorem step6PreSpec_pre_facts (w : ℕ) (x : Step6PreInput) (args : List ℕ) :
    (step6PreSpec w).pre x args ≤
      ⌜CallPre x.G x.k x.st x.inp ∧ PropColData x.out x.edgeMap x.c' ∧
        x.oldE.Nodup ∧ x.oldE.toFinset = x.inp.oldEdges ∧
        x.newE.Nodup ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.xList.Nodup ∧ x.xList.toFinset = x.out.X⌝ * ⊤ := by
  simp only [step6PreSpec]
  refine iSup_le fun ep => iSup_le fun aBlk => iSup_le fun aX => iSup_le fun aU2 =>
    iSup_le fun aNext => iSup_le fun hEdgeMap => iSup_le fun propCol => iSup_le fun uArr =>
    iSup_le fun xArr => iSup_le fun hOld => iSup_le fun hNew => iSup_le fun hRet =>
    iSup_le fun hHdrs => ?_
  intro g c hx
  obtain ⟨_, _, _, _, _, rfl, rfl, h1, _⟩ := hx
  obtain ⟨_, _, _, _, _, rfl, rfl, h2, _⟩ := h1
  obtain ⟨_, _, _, _, _, rfl, rfl, h3, hnewL⟩ := h2
  obtain ⟨_, _, _, _, _, rfl, rfl, h4, holdL⟩ := h3
  obtain ⟨_, _, _, _, _, rfl, rfl, h5, _⟩ := h4
  obtain ⟨_, _, _, _, _, rfl, rfl, h6, _⟩ := h5
  obtain ⟨_, _, _, _, _, rfl, rfl, h7, _⟩ := h6
  obtain ⟨_, _, _, _, _, rfl, rfl, h8, _⟩ := h7
  obtain ⟨_, _, _, _, _, rfl, rfl, h9, _⟩ := h8
  obtain ⟨_, _, _, _, _, rfl, rfl, h10, _⟩ := h9
  obtain ⟨_, _, _, _, _, rfl, rfl, h11, _⟩ := h10
  obtain ⟨_, _, _, _, _, rfl, rfl, hpure, _⟩ := h11
  obtain ⟨hφ, _, _⟩ := hpure
  have holdNd : x.oldE.Nodup :=
    (Assn.pure_mul_apply.mp (edgeList_nodup aNext x.G.m hOld x.oldE _ _ holdL)).1
  have hnewNd : x.newE.Nodup :=
    (Assn.pure_mul_apply.mp (edgeList_nodup aNext x.G.m hNew x.newE _ _ hnewL)).1
  exact Assn.pure_mul_apply.mpr
    ⟨⟨hφ.2.2.1, hφ.2.2.2.2.1, holdNd, hφ.2.2.2.2.2.1, hnewNd, hφ.2.2.2.2.2.2.1,
      hφ.2.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.2.1⟩, trivial⟩

/-- Uniform `w`-independent cost constant for `step6Pre`. -/
def step6PreConst (KOut KInit KSet KSO KSN KClr : ℕ) : ℕ :=
  KOut + KInit + KSet + KSO + KSN + 3 * KClr + 150

/-- Explicit `w`-independent cost function for `step6Pre`. -/
def step6PreCost (KOut KInit KSet KSO KSN KClr : ℕ) (x : Step6PreInput) (_ : List ℕ) : ℕ :=
  step6PreConst KOut KInit KSet KSO KSN KClr *
    (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)

theorem step6Pre_meets {w : ℕ} {p : Program}
    {f pApplyOut pInitHdrs pSplitLists pFlagsClear KOut KInit KSet KSO KSN KClr : ℕ}
    (hp : p.procs[f]? = some (step6Pre pApplyOut pInitHdrs pSplitLists pFlagsClear))
    (hOut : Meets w p pApplyOut ((applyProposedOutsideSpec w).withCost fun x _ =>
      KOut * (x.2.2.1.length + 1)))
    (hInit : Meets w p pInitHdrs ((step6InitHeadersSpec w).withCost fun _ _ => KInit * 1))
    (hSplit : Meets w p pSplitLists
      ((step6SplitListsSpec w).withCost (step6SplitListsCost KSet KSO KSN KClr)))
    (hClr : Meets w p pFlagsClear ((flagsClearSpec w).withCost fun x _ =>
      KClr * (x.2.2.length + 1))) :
    Meets w p f ((step6PreSpec w).withCost (step6PreCost KOut KInit KSet KSO KSN KClr)) := by
  have hraw : Meets w p f ((step6PreSpec w).withCost fun x _ =>
      KOut * (x.edgeMap.length + 1) + KInit +
      (KSet + KClr) * ((secondHalf x.inp.U).length + 1) +
      KSO * (x.oldE.length + 1) + KSN * (x.newE.length + 1) +
      KClr * (x.xList.length + 1) + 150) := by
    sep_enter x with hGvalid hpre hU2 hprop holdFin hnewFin hxNd hxFin hm hU1 h2
    have h1 : 1 < 2 ^ w := by omega
    have hnd : x.edgeMap.Nodup := hprop.nodup
    have hlt : ∀ e ∈ x.edgeMap, e < x.G.m := hprop.all_lt_m hpre
    have hcolEq := hprop.outside_col_eq_step6PreState
    have hxLt : ∀ b ∈ x.xList, b < x.G.n := by
      intro b hb
      have hbX : b ∈ x.out.X := hxFin ▸ List.mem_toFinset.mpr hb
      have hbBlks : b ∈ x.st.blocks x.G := hpre.activeBlocks_sub_blocks (x.out.X_sub_active hbX)
      rcases State.mem_blocks_iff.mp hbBlks with ⟨v, hv, rfl⟩
      exact hpre.valid_state.blk_lt v hv
    have hu2Lt : ∀ v ∈ secondHalf x.inp.U, v < x.G.n :=
      fun v hv => hpre.U_lt_n v (secondHalf_subset hv)
    let ctxOut : ApplyOutCtx := ⟨x.G, x.st.blk, x.out.X⟩
    sep_step from (ctxOut, x.st.col, x.edgeMap, x.c')
    sep_apply congrArg (edgeStore ep x.G) hcolEq
    sep_step from (aNext, x.G.m)
    sep_apply list_split_halves uArr x.inp.U
    sep_words
    have hmid_eq : (x.inp.U.length + 1) / 2 ≤ x.inp.U.length := by omega
    have hlen2 : (secondHalf x.inp.U).length = x.inp.U.length - (x.inp.U.length + 1) / 2 := by
      rw [secondHalf_length]; omega
    have hu2Arr_lt : uArr + (x.inp.U.length + 1) / 2 < 2 ^ w := by
      have hne2 : secondHalf x.inp.U ≠ [] := secondHalf_ne_nil hU2
      have hpos2 : 0 < (secondHalf x.inp.U).length := List.length_pos_of_ne_nil hne2
      have hfit2 : uArr + (x.inp.U.length + 1) / 2 + (secondHalf x.inp.U).length ≤ 2 ^ w :=
        ‹secondHalf x.inp.U ≠ [] → uArr + (x.inp.U.length + 1) / 2 + (secondHalf x.inp.U).length ≤ 2 ^ w› hne2
      omega
    sep_step
    sep_step
    sep_step
    let ctxSplit : SplitXU2Ctx := ⟨x.G, (step6PreState x.out).col, x.st.blk, x.out.X, (secondHalf x.inp.U).toFinset⟩
    sep_step from (ctxSplit, secondHalf x.inp.U, x.oldE, x.newE)
    sep_step from (x.G.n, x.out.X, x.xList)
    have hxClr : x.out.X \ x.xList.toFinset = ∅ := by rw [hxFin, Finset.sdiff_self]
    have hold1Fin := step6_old1_toFinset hpre x.out.X holdFin
    have hnew1Fin := step6_new1_toFinset (G := x.G) (st := x.st) (inp := x.inp) x.out.X hnewFin
    have hnew2Fin := step6_new2_toFinset (G := x.G) (st := x.st) (inp := x.inp) x.out.X hnewFin
    have houtFin := step6_out_toFinset (G := x.G) (st := x.st) (inp := x.inp) x.out.X holdFin hnewFin
    sep_apply congrArg (flagArray aX x.G.n) hxClr
    sep_step
    unfold step6SplitListsCost
    dsimp only
    omega
  refine hraw.withCost_mono_on (step6PreSpec_pre_facts w) fun x _ hf => ?_
  unfold step6PreCost step6PreConst
  obtain ⟨hpre, hprop, holdNd, holdFin, hnewNd, hnewFin, hxNd, hxFin⟩ := hf
  have hmap_le : x.edgeMap.length ≤ x.inp.oldEdges.card + x.inp.newEdges.card := hprop.length_le
  have hold_eq : x.oldE.length = x.inp.oldEdges.card := by
    rw [← List.toFinset_card_of_nodup holdNd, holdFin]
  have hnew_eq : x.newE.length = x.inp.newEdges.card := by
    rw [← List.toFinset_card_of_nodup hnewNd, hnewFin]
  have hu2_le : (secondHalf x.inp.U).length ≤ x.inp.U.length := by rw [secondHalf_length]; omega
  have hx_le : x.xList.length ≤
      1 + 2 * (x.inp.oldEdges.card + x.inp.newEdges.card) + x.inp.U.length := by
    rw [← List.toFinset_card_of_nodup hxNd, hxFin]
    exact step3_X_card_le_linear hpre x.out
  set s := x.inp.oldEdges.card + x.inp.newEdges.card
  set u := x.inp.U.length
  have h1 : KOut * (x.edgeMap.length + 1) ≤ KOut * (s + 1) := Nat.mul_le_mul_left KOut (by omega)
  have h2 : (KSet + KClr) * ((secondHalf x.inp.U).length + 1) ≤ (KSet + KClr) * (u + 1) :=
    Nat.mul_le_mul_left (KSet + KClr) (by omega)
  have h3 : KSO * (x.oldE.length + 1) ≤ KSO * (s + 1) := by rw [hold_eq]; exact Nat.mul_le_mul_left KSO (by omega)
  have h4 : KSN * (x.newE.length + 1) ≤ KSN * (s + 1) := by rw [hnew_eq]; exact Nat.mul_le_mul_left KSN (by omega)
  have h5 : KClr * (x.xList.length + 1) ≤ KClr * (2 * s + u + 2) :=
    Nat.mul_le_mul_left KClr (by omega)
  have h6 : (KOut + KInit + KSet + KSO + KSN + 3 * KClr + 150) *
        (u + x.inp.oldEdges.card + x.inp.newEdges.card + 1) =
      KOut * (s + 1) + KOut * u +
      KInit * (u + s) + KInit +
      (KSet + KClr) * (u + 1) + KSet * s +
      KSO * (s + 1) + KSO * u +
      KSN * (s + 1) + KSN * u +
      KClr * (2 * s + u + 2) + KClr * (s + u) +
      150 * (u + s) + 150 := by ring
  omega

/-! ### `step6Post`: Step 6 after the two recursive calls -/

/-- Input data for the Step 6 post-recursion procedure (`step6Post`). -/
structure Step6PostInput where
  G : Multigraph
  st : State
  inp : CallInput
  X : Finset ℕ
  outList : List ℕ
  ret2 : List ℕ

wram_def step6Post (pConcat : ℕ) (aNext, m, hRet, hRet2) {
  t := pConcat(aNext, m, hRet, hRet2)
  return 0
}

/-- **Step 6 after the calls (`step6Post`)** (Sections 4.1 and 4.4):
reattach the saved outside edges at their endpoints' current blocks (automatic, as edges look up
blocks via `blocksAssn`) and concatenate child 2's returned edges `hRet2` onto `hRet` in `O(1)`,
producing `step6Ret G st inp X ret2.toFinset`. -/
def step6PostSpec : Spec Step6PostInput where
  pre x args :=
    ⨆ (aNext : ℕ) (hRet : ℕ) (hRet2 : ℕ),
      ⌜args = [aNext, x.G.m, hRet, hRet2] ∧
        x.outList.toFinset = outsideEdges x.G x.st x.inp x.X⌝ *
      edgeList aNext x.G.m hRet x.outList *
      edgeList aNext x.G.m hRet2 x.ret2
  post x args r :=
    ⨆ (aNext : ℕ) (hRet : ℕ) (hRet2 : ℕ) (retList : List ℕ),
      ⌜args = [aNext, x.G.m, hRet, hRet2] ∧ r = 0 ∧
        retList = x.outList ++ x.ret2 ∧
        retList.toFinset = step6Ret x.G x.st x.inp x.X x.ret2.toFinset⌝ *
      edgeList aNext x.G.m hRet retList *
      edgeList aNext x.G.m hRet2 []

/-- Uniform `w`-independent cost constant for `step6Post`. -/
def step6PostConst (KCat : ℕ) : ℕ :=
  KCat + 20

theorem step6Post_meets {w : ℕ} {p : Program} {f pConcat KCat : ℕ}
    (hp : p.procs[f]? = some (step6Post pConcat))
    (hCat : Meets w p pConcat (edgeListConcatSpec.withCost fun _ _ => KCat * 1)) :
    Meets w p f (step6PostSpec.withCost fun _ _ => step6PostConst KCat * 1) := by
  unfold step6PostConst
  simp only [Nat.mul_one]
  sep_enter x with houtFin
  have hretFin : (x.outList ++ x.ret2).toFinset = step6Ret x.G x.st x.inp x.X x.ret2.toFinset := by
    rw [List.toFinset_append, houtFin]; rfl
  sep_step from (x.G.m, x.outList, x.ret2)
  sep_step

/-! ### Module bundling Step 6 procedures -/

/-- The `WordRAM.Module` holding the Step 6 procedures. Expects `edgesMod`, `flagsMod`,
`reverseHMod`, and `recSplitMod` (`add_splitOld`, `add_splitNew`) to be linked alongside it. -/
def step6Mod : Module String :=
  ⟨[("step6InitHeaders", fun idx => step6InitHeaders (idx "edgeListNew")),
    ("step6SplitLists", fun idx =>
      step6SplitLists (idx "flagsSet") (idx "add_splitOld") (idx "add_splitNew")
        (idx "flagsClear")),
    ("step6Pre", fun idx =>
      step6Pre (idx "applyProposedOutside") (idx "step6InitHeaders") (idx "step6SplitLists")
        (idx "flagsClear")),
    ("step6Post", fun idx => step6Post (idx "edgeListConcat"))]⟩

theorem step6Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {KNew KCat KSet KClr KOut KSO KSN : ℕ}
    (hp : step6Mod.Placed p idx)
    (hNew : Meets w p (idx "edgeListNew") ((edgeListNewSpec w).withCost fun _ _ => KNew * 1))
    (hCat : Meets w p (idx "edgeListConcat") (edgeListConcatSpec.withCost fun _ _ => KCat * 1))
    (hSet : Meets w p (idx "flagsSet") ((flagsSetSpec w).withCost fun x _ => KSet * (x.2.2.length + 1)))
    (hClr : Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ => KClr * (x.2.2.length + 1)))
    (hOut : Meets w p (idx "applyProposedOutside") ((applyProposedOutsideSpec w).withCost fun x _ =>
      KOut * (x.2.2.1.length + 1)))
    (hSO : Meets w p (idx "add_splitOld") ((splitOldByXSpec w).withCost fun x _ => KSO * (x.2.1.length + 1)))
    (hSN : Meets w p (idx "add_splitNew") ((splitNewByXU2Spec w).withCost fun x _ => KSN * (x.2.1.length + 1))) :
    Meets w p (idx "step6InitHeaders")
      ((step6InitHeadersSpec w).withCost fun _ _ => step6InitHeadersConst KNew * 1) ∧
    Meets w p (idx "step6SplitLists")
      ((step6SplitListsSpec w).withCost (step6SplitListsCost KSet KSO KSN KClr)) ∧
    Meets w p (idx "step6Pre")
      ((step6PreSpec w).withCost (step6PreCost KOut (step6InitHeadersConst KNew) KSet KSO KSN KClr)) ∧
    Meets w p (idx "step6Post")
      (step6PostSpec.withCost fun _ _ => step6PostConst KCat * 1) := by
  have hInit := step6InitHeaders_meets
    (hp.get (n := "step6InitHeaders") (b := fun idx => step6InitHeaders (idx "edgeListNew"))
      (by simp [step6Mod])) hNew
  have hSplit := step6SplitLists_meets
    (hp.get (n := "step6SplitLists")
      (b := fun idx => step6SplitLists (idx "flagsSet") (idx "add_splitOld") (idx "add_splitNew")
        (idx "flagsClear"))
      (by simp [step6Mod])) hSet hSO hSN hClr
  have hPre := step6Pre_meets
    (hp.get (n := "step6Pre")
      (b := fun idx => step6Pre (idx "applyProposedOutside") (idx "step6InitHeaders")
        (idx "step6SplitLists") (idx "flagsClear"))
      (by simp [step6Mod])) hOut hInit hSplit hClr
  have hPost := step6Post_meets
    (hp.get (n := "step6Post") (b := fun idx => step6Post (idx "edgeListConcat"))
      (by simp [step6Mod])) hCat
  exact ⟨hInit, hSplit, hPre, hPost⟩

theorem step6Mod_noRand : step6Mod.NoRand := by wram_no_rand

end Arboricity.Add
