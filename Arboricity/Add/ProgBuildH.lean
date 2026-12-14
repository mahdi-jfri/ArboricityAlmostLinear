module

public import Arboricity.Add.ProgBuildHSteps
public import Arboricity.Add.ProgBuildHBridge

/-!
# Step 2: building the star-insertion multigraph `H` (`buildH` and `buildHMod`)

This file provides the top-level Step 2 builder `buildH` (Sections 4.1 and 4.4),
specified directly in terms of `Arboricity.Add.State`, `CallInput`,
`CallPre`, `Step2Graph`, `Step2Graph.initColor`, `starEdges`, `setAsideEdges`, and
`WordRAM.Std.edgeCells`:

* When no star edge remains (`r = 0`), `starEdges G st inp = ∅`, `touched = []`, and the three
  output buffers remain intact blocks of capacity `cap`.
* When at least one star edge remains (`0 < r`), `buildH` produces a `sg : Step2Graph G st inp`
  with `sg.r = 0`, `r = sg.H.m`, `sg.H.n = touched.length + 1`, and
  `sg.toBlock = fun v => touched.getD (v - 1) 0`, holding `Assn.list hEdges (edgeCells sg.H.edges)`
  and `Assn.list hCol ((List.range sg.H.m).map sg.initColor)` (matching `Star.starSpec`),
  `Assn.list hEdgeMap sg.edgeList`, `localNum aLocal aTouched G.n touched`, and
  `Assn.vec hAside cap aside` with `aside.Nodup` and `aside.toFinset = setAsideEdges G st inp`.
* Total cost: `O(|oldE| + |newE| + 1)`.
* `buildHMod` bundles all Step 2 builder procedures with `buildHMod_meets` and `buildHMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-- Input data for the top-level Step 2 builder `buildH`. -/
structure BuildHInput where
  /-- The multigraph `G`. -/
  G : Multigraph
  /-- The number of colors `k`. -/
  k : ℕ
  /-- Current state `(blk, stored, col)` before Step 2. -/
  st : State
  /-- Current call input `(oldBlocks, oldEdges, U, newEdges)`. -/
  inp : CallInput
  /-- Buffer capacity (at least `|oldE| + |newE|`). -/
  cap : ℕ
  /-- Current `oldEdges` linked list. -/
  oldE : List ℕ
  /-- Current `newEdges` linked list. -/
  newE : List ℕ

wram_def buildH (pNew pOld : ℕ)
    (ep, m, aBlk, aU, aLocal, aTouched, aNext, hOld, hNew, hEdges, hCol, hEdgeMap, hAside) {
  idx := pNew(ep, m, aBlk, aU, aLocal, aTouched, aNext, hNew, hEdges, hCol, hEdgeMap, hAside)
  if 0 < idx {
    idx := pOld(ep, m, aBlk, aLocal, aTouched, aNext, hOld, hEdges, hCol, hEdgeMap, idx)
  }
  return idx
}

/-- Output buffers for Step 2: intact blocks when `osg = none` (`starEdges = ∅`), or `H`'s edges
(`edgeCells sg.H.edges`), initial `H - r` coloring (`sg.initColor`), and edge map (`sg.edgeList`)
when `osg = some sg`. -/
def step2OutBuffers {G : Multigraph} {st : State} {inp : CallInput}
    (hEdges hCol hEdgeMap cap r : ℕ) (touched : List ℕ)
    (osg : Option (Step2Graph G st inp)) : Assn :=
  match osg with
  | none =>
      ⌜r = 0 ∧ starEdges G st inp = ∅ ∧ touched = []⌝ *
      Assn.block hEdges (2 * cap) *
      Assn.block hCol cap *
      Assn.block hEdgeMap cap
  | some sg =>
      ⌜0 < r ∧ (starEdges G st inp).Nonempty ∧
        sg.r = 0 ∧ r = sg.H.m ∧ sg.H.n = touched.length + 1 ∧
        sg.toBlock = (fun v => touched.getD (v - 1) 0) ∧ sg.H.m ≤ cap⌝ *
      Assn.list hEdges (edgeCells sg.H.edges) *
      Assn.block (hEdges + 2 * sg.H.m) (2 * (cap - sg.H.m)) *
      Assn.list hCol ((List.range sg.H.m).map sg.initColor) *
      Assn.block (hCol + sg.H.m) (cap - sg.H.m) *
      Assn.list hEdgeMap sg.edgeList *
      Assn.block (hEdgeMap + sg.H.m) (cap - sg.H.m)

/-- **Step 2 builder (`buildH`)**: from a valid call satisfying `CallPre x.G x.k x.st x.inp`,
build the star-insertion multigraph `sg : Step2Graph x.G x.st x.inp` (or report `r = 0` when
`starEdges x.G x.st x.inp = ∅`), together with `localNum` and `aside` (`setAsideEdges`).
Cost `O(|oldE| + |newE| + 1)`. -/
def buildHSpec (w : ℕ) : Spec BuildHInput where
  pre x args :=
    ⨆ (ep : ℕ) (aBlk : ℕ) (aU : ℕ) (aLocal : ℕ) (aTouched : ℕ) (aNext : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ),
      ⌜args = [ep, x.G.m, aBlk, aU, aLocal, aTouched, aNext, hOld, hNew,
          hEdges, hCol, hEdgeMap, hAside] ∧
        x.G.IsValid ∧ CallPre x.G x.k x.st x.inp ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.oldE.length + x.newE.length ≤ x.cap ∧ x.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      edgeStore ep x.G x.st.col *
      blocksAssn aBlk x.G.n x.st.blk *
      flagArray aU x.G.n x.inp.U.toFinset *
      localNum aLocal aTouched x.G.n [] *
      edgeList aNext x.G.m hOld x.oldE *
      edgeList aNext x.G.m hNew x.newE *
      Assn.block hEdges (2 * x.cap) *
      Assn.block hCol x.cap *
      Assn.block hEdgeMap x.cap *
      Assn.vec hAside x.cap []
  post x args r :=
    ⨆ (ep : ℕ) (aBlk : ℕ) (aU : ℕ) (aLocal : ℕ) (aTouched : ℕ) (aNext : ℕ)
      (hOld : ℕ) (hNew : ℕ) (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ)
      (touched : List ℕ) (aside : List ℕ) (osg : Option (Step2Graph x.G x.st x.inp)),
      ⌜args = [ep, x.G.m, aBlk, aU, aLocal, aTouched, aNext, hOld, hNew,
          hEdges, hCol, hEdgeMap, hAside] ∧
        aside.Nodup ∧ aside.toFinset = setAsideEdges x.G x.st x.inp⌝ *
      edgeStore ep x.G x.st.col *
      blocksAssn aBlk x.G.n x.st.blk *
      flagArray aU x.G.n x.inp.U.toFinset *
      localNum aLocal aTouched x.G.n touched *
      edgeList aNext x.G.m hOld x.oldE *
      edgeList aNext x.G.m hNew x.newE *
      step2OutBuffers hEdges hCol hEdgeMap x.cap r touched osg *
      Assn.vec hAside x.cap aside

private theorem hBuffers_le_step2Out_none {G : Multigraph} {st : State} {inp : CallInput}
    {hEdges hCol hEdgeMap cap : ℕ} {bs : BuildHState}
    (h0 : bs.hEdges.length = 0) (hno : starEdges G st inp = ∅) (ht : bs.touched = []) :
    hBuffers hEdges hCol hEdgeMap cap bs ≤
      step2OutBuffers (G := G) (st := st) (inp := inp) hEdges hCol hEdgeMap cap 0 bs.touched none := by
  rw [hBuffers_eq, step2OutBuffers]
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨_, hcl, hml⟩ => ?_
  have heNil : bs.hEdges = [] := List.eq_nil_of_length_eq_zero h0
  have hcNil : bs.hCol = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hmNil : bs.edgeMap = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [heNil, hcNil, hmNil]
  simp only [edgeCells, List.flatMap_nil, List.length_nil, Assn.list_nil, Nat.mul_zero,
    Nat.add_zero, Nat.sub_zero, one_mul, hno, ht, and_self, Assn.pure_of_holds]
  exact le_rfl

private theorem hBuffers_le_step2Out_some {G : Multigraph} {st : State} {inp : CallInput}
    {hEdges hCol hEdgeMap cap : ℕ} {bs : BuildHState} (sg : Step2Graph G st inp)
    (hpos : 0 < bs.hEdges.length) (hne : (starEdges G st inp).Nonempty)
    (hH : sg.H = bs.toMultigraph) (hr : sg.r = 0) (hmap : sg.edgeList = bs.edgeMap)
    (htb : sg.toBlock = fun v => bs.touched.getD (v - 1) 0)
    (hcol : bs.hCol = (List.range sg.H.m).map sg.initColor) :
    hBuffers hEdges hCol hEdgeMap cap bs ≤
      step2OutBuffers hEdges hCol hEdgeMap cap bs.hEdges.length bs.touched (some sg) := by
  rw [hBuffers_eq, step2OutBuffers]
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hcap, _, _⟩ => ?_
  have hm_eq : sg.H.m = bs.hEdges.length := by rw [hH]; rfl
  have hed_eq : sg.H.edges = bs.hEdges := by rw [hH]; rfl
  have hn_eq : sg.H.n = bs.touched.length + 1 := by rw [hH]; rfl
  have hpure : 0 < bs.hEdges.length ∧ (starEdges G st inp).Nonempty ∧
      sg.r = 0 ∧ bs.hEdges.length = sg.H.m ∧ sg.H.n = bs.touched.length + 1 ∧
      sg.toBlock = (fun v => bs.touched.getD (v - 1) 0) ∧ sg.H.m ≤ cap :=
    ⟨hpos, hne, hr, hm_eq.symm, hn_eq, htb, hm_eq ▸ hcap⟩
  rw [Assn.pure_of_holds hpure, one_mul, hed_eq, hmap, hcol, hm_eq]

theorem buildH_meets {w : ℕ} {p : Program} {f pNew pOld K1 K2 : ℕ}
    (hp : p.procs[f]? = some (buildH pNew pOld))
    (hNewM : Meets w p pNew ((buildHNewSpec w).withCost fun x _ => K1 * (x.2.length + 1)))
    (hOldM : Meets w p pOld ((buildHOldSpec w).withCost fun x _ => K2 * (x.2.2.length + 1))) :
    Meets w p f ((buildHSpec w).withCost fun x _ =>
      K1 * (x.newE.length + 1) + K2 * (x.oldE.length + 1) + 50) := by
  sep_enter x with hGvalid hpre holdFin hnewFin hcap hn h1
  sep_apply edgeList_nodup aNext x.G.m hOld x.oldE
  sep_apply edgeList_nodup aNext x.G.m hNew x.newE
  have holdAll : ∀ e ∈ x.oldE, IsStep2OldEdge x.G x.st.blk x.inp.U.toFinset e := fun e he =>
    isStep2OldEdge_of_callPre hpre (holdFin ▸ List.mem_toFinset.2 he)
  have hnewAll : ∀ e ∈ x.newE, IsStep2NewEdge x.G x.st.blk x.inp.U.toFinset e := fun e he =>
    isStep2NewEdge_of_callPre hpre (hnewFin ▸ List.mem_toFinset.2 he)
  sep_apply blocks_le_hBuffers_empty hEdges hCol hEdgeMap x.cap
  have hnew_cap : x.newE.length ≤ x.cap := by omega
  sep_step from (⟨x.G, x.st.col, x.st.blk, x.inp.U.toFinset, x.cap⟩, x.newE)
  have hstN_cnt := (buildHNewState_inv hnewAll).2
  have hspec := buildHState_spec hpre h holdFin h_1 hnewFin
  obtain ⟨haside_nd, haside_fin, hcases⟩ := hspec
  sep_step
  · -- `0 < stN.hEdges.length`: scan `oldE`
    have hne0 : (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE).hEdges.length ≠ 0 := by omega
    have hsum_cap : (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE).hEdges.length +
        x.oldE.length ≤ x.cap := by omega
    sep_step from (⟨x.G, x.st.col, x.st.blk, x.inp.U.toFinset, x.cap⟩,
      buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE, x.oldE)
    have hfold_aside : ∀ (es : List ℕ) (s : BuildHState),
        (es.foldl (stepOldEdge x.G x.st.col x.st.blk) s).aside = s.aside := by
      intro es; induction es with
      | nil => intro s; rfl
      | cons e rest ih => intro s; simp only [List.foldl_cons, ih, (stepOldEdge_count ..).2]
    have hbs_eq : buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE =
        x.oldE.foldl (stepOldEdge x.G x.st.col x.st.blk)
          (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE) := by
      simp only [buildHState, hne0, ↓reduceIte]
    rcases hcases with ⟨h0, _, _⟩ | ⟨sg, hpos, hne, hH, hr, hmap, htb, hcol⟩
    · exfalso
      have hlen_ge : (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE).hEdges.length ≤
          (buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE).hEdges.length := by
        rw [hbs_eq]
        suffices ∀ (es : List ℕ) (s : BuildHState),
            s.hEdges.length ≤ (es.foldl (stepOldEdge x.G x.st.col x.st.blk) s).hEdges.length from
          this _ _
        intro es; induction es with
        | nil => intro s; exact le_rfl
        | cons e rest ih =>
          intro s; simp only [List.foldl_cons]
          have := ih (stepOldEdge x.G x.st.col x.st.blk s e)
          have := (stepOldEdge_count x.G x.st.col x.st.blk s e).1; omega
      omega
    · have hbuf : hBuffers hEdges hCol hEdgeMap x.cap
          (x.oldE.foldl (stepOldEdge x.G x.st.col x.st.blk)
            (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE)) ≤
          step2OutBuffers hEdges hCol hEdgeMap x.cap
            (buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE).hEdges.length
            (buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE).touched (some sg) := by
        rw [← hbs_eq]
        exact hBuffers_le_step2Out_some sg hpos hne hH hr hmap htb hcol
      sep_apply hbuf
      sep_step
      sep_exists ep, aBlk, aU, aLocal, aTouched, aNext, hOld, hNew, hEdges, hCol, hEdgeMap, hAside,
        (buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE).touched,
        (buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE).aside,
        (some sg)
      rw [hidx_1, hbs_eq]
      sep_entail
  · -- `stN.hEdges.length = 0`: no star edge remains, skip `oldE`
    have heq0 : (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE).hEdges.length = 0 := by omega
    have hbs_eq : buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE =
        buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE := by
      simp only [buildHState, heq0, ↓reduceIte]
    rcases hcases with ⟨h0, hno, ht⟩ | ⟨_, hpos, _⟩
    · have hbuf : hBuffers hEdges hCol hEdgeMap x.cap
          (buildHNewState x.G x.st.blk x.inp.U.toFinset x.newE) ≤
          step2OutBuffers (G := x.G) (st := x.st) (inp := x.inp) hEdges hCol hEdgeMap x.cap 0
            (buildHState x.G x.st.col x.st.blk x.inp.U.toFinset x.oldE x.newE).touched none := by
        rw [← hbs_eq]
        exact hBuffers_le_step2Out_none (G := x.G) (st := x.st) (inp := x.inp) h0 hno ht
      sep_apply hbuf
      sep_step
      sep_step
      · rw [← hbs_eq]; exact haside_nd
      · rw [← hbs_eq]; exact haside_fin
    · exfalso; rw [hbs_eq, heq0] at hpos; omega

/-! ### Module bundling all Step 2 `H`-builder procedures -/

/-- Explicit cost constant for `buildHNew` as a function of its callees' constant-time cost
bounds (independent of the word size `w`). -/
def buildHNewCostConst (Ku Kv Kblk Kfl Kloc Kps : ℕ) : ℕ :=
  Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + Kps + 225

/-- Explicit cost constant for `buildHOld` as a function of its callees' constant-time cost
bounds (independent of the word size `w`). -/
def buildHOldCostConst (Ku Kv Kc Kblk Kloc : ℕ) : ℕ :=
  Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 205

/-- Explicit cost constant for `buildH` as a function of its callees' constant-time cost
bounds (independent of the word size `w`). -/
def buildHCostConst (Ku Kv Kc Kblk Kfl Kloc Kps : ℕ) : ℕ :=
  2 * Ku + 2 * Kv + Kc + 4 * Kblk + 2 * Kfl + 3 * Kloc + Kps + 480

/-- The `WordRAM.Module` holding the Step 2 `H`-builder procedures. Expects `edgesMod`,
`blocksMod`, `flagsMod`, and `WordRAM.Std.stackMod` to be linked alongside it. -/
def buildHMod : Module String :=
  ⟨[("hBufEmit", fun _ => hBufEmit),
    ("buildHNewStep", fun idx =>
      buildHNewStep (idx "edgeU") (idx "edgeV") (idx "blockOf") (idx "flagsTest")
        (idx "localGetOrAdd") (idx "hBufEmit") (idx "stackPush")),
    ("buildHNew", fun idx => buildHNew (idx "buildHNewStep")),
    ("buildHOldStep", fun idx =>
      buildHOldStep (idx "edgeU") (idx "edgeV") (idx "edgeGetCol") (idx "blockOf")
        (idx "localGetOrAdd") (idx "hBufEmit")),
    ("buildHOld", fun idx => buildHOld (idx "buildHOldStep")),
    ("buildH", fun idx => buildH (idx "buildHNew") (idx "buildHOld"))]⟩

theorem buildHMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {Ku Kv Kc Kblk Kfl Kloc Kps : ℕ}
    (hp : buildHMod.Placed p idx)
    (hU : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => Ku))
    (hV : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => Kv))
    (hC : Meets w p (idx "edgeGetCol") (edgeGetColSpec.withCost fun _ _ => Kc))
    (hBlk : Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => Kblk))
    (hFl : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => Kfl))
    (hLoc : Meets w p (idx "localGetOrAdd") ((localGetOrAddSpec w).withCost fun _ _ => Kloc))
    (hPs : Meets w p (idx "stackPush") (WordRAM.Std.stackPushSpec.withCost fun _ _ => Kps)) :
    Meets w p (idx "hBufEmit") ((hBufEmitSpec w).withCost fun _ _ => 60) ∧
    Meets w p (idx "buildHNew") ((buildHNewSpec w).withCost fun x _ =>
      buildHNewCostConst Ku Kv Kblk Kfl Kloc Kps * (x.2.length + 1)) ∧
    Meets w p (idx "buildHOld") ((buildHOldSpec w).withCost fun x _ =>
      buildHOldCostConst Ku Kv Kc Kblk Kloc * (x.2.2.length + 1)) ∧
    Meets w p (idx "buildH") ((buildHSpec w).withCost fun x _ =>
      buildHCostConst Ku Kv Kc Kblk Kfl Kloc Kps * (x.oldE.length + x.newE.length + 1)) := by
  have hEm : Meets w p (idx "hBufEmit") ((hBufEmitSpec w).withCost fun _ _ => 60) :=
    hBufEmit_meets (hp.get (n := "hBufEmit") (b := fun _ => hBufEmit) (by simp [buildHMod]))
  have hU1 := hU.withCost_mono (T' := fun _ _ => Ku * 1) fun _ _ => by simp
  have hV1 := hV.withCost_mono (T' := fun _ _ => Kv * 1) fun _ _ => by simp
  have hC1 := hC.withCost_mono (T' := fun _ _ => Kc * 1) fun _ _ => by simp
  have hBlk1 := hBlk.withCost_mono (T' := fun _ _ => Kblk * 1) fun _ _ => by simp
  have hFl1 := hFl.withCost_mono (T' := fun _ _ => Kfl * 1) fun _ _ => by simp
  have hLoc1 := hLoc.withCost_mono (T' := fun _ _ => Kloc * 1) fun _ _ => by simp
  have hPs1 := hPs.withCost_mono (T' := fun _ _ => Kps * 1) fun _ _ => by simp
  have hNS := buildHNewStep_meets (K6 := 60)
    (hp.get (n := "buildHNewStep")
      (b := fun idx => buildHNewStep (idx "edgeU") (idx "edgeV") (idx "blockOf")
        (idx "flagsTest") (idx "localGetOrAdd") (idx "hBufEmit") (idx "stackPush"))
      (by simp [buildHMod]))
    hU1 hV1 hBlk1 hFl1 hLoc1 hEm hPs1
  have hNew : Meets w p (idx "buildHNew") ((buildHNewSpec w).withCost fun x _ =>
      buildHNewCostConst Ku Kv Kblk Kfl Kloc Kps * (x.2.length + 1)) :=
    (buildHNew_meets (K := Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + 60 + Kps + 120)
      (hp.get (n := "buildHNew") (b := fun idx => buildHNew (idx "buildHNewStep"))
        (by simp [buildHMod]))
      (hNS.withCost_mono fun _ _ => by simp)).withCost_mono fun x _ => by
        unfold buildHNewCostConst
        have h1 : (Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + 60 + Kps + 120 + 45) * x.2.length + 30 =
            (Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + Kps + 225) * x.2.length + 30 := by ring
        have h2 : (Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + Kps + 225) * (x.2.length + 1) =
            (Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + Kps + 225) * x.2.length +
            (Ku + Kv + 2 * Kblk + 2 * Kfl + Kloc + Kps + 225) := by ring
        omega
  have hOS := buildHOldStep_meets (K6 := 60)
    (hp.get (n := "buildHOldStep")
      (b := fun idx => buildHOldStep (idx "edgeU") (idx "edgeV") (idx "edgeGetCol")
        (idx "blockOf") (idx "localGetOrAdd") (idx "hBufEmit"))
      (by simp [buildHMod]))
    hU1 hV1 hC1 hBlk1 hLoc1 hEm
  have hOld : Meets w p (idx "buildHOld") ((buildHOldSpec w).withCost fun x _ =>
      buildHOldCostConst Ku Kv Kc Kblk Kloc * (x.2.2.length + 1)) :=
    (buildHOld_meets (K := Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 60 + 100)
      (hp.get (n := "buildHOld") (b := fun idx => buildHOld (idx "buildHOldStep"))
        (by simp [buildHMod]))
      (hOS.withCost_mono fun _ _ => by simp)).withCost_mono fun x _ => by
        unfold buildHOldCostConst
        have h1 : (Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 60 + 100 + 45) * x.2.2.length + 30 =
            (Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 205) * x.2.2.length + 30 := by ring
        have h2 : (Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 205) * (x.2.2.length + 1) =
            (Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 205) * x.2.2.length +
            (Ku + Kv + Kc + 2 * Kblk + 2 * Kloc + 205) := by ring
        omega
  have hB : Meets w p (idx "buildH") ((buildHSpec w).withCost fun x _ =>
      buildHCostConst Ku Kv Kc Kblk Kfl Kloc Kps * (x.oldE.length + x.newE.length + 1)) :=
    (buildH_meets
      (hp.get (n := "buildH") (b := fun idx => buildH (idx "buildHNew") (idx "buildHOld"))
        (by simp [buildHMod]))
      hNew hOld).withCost_mono fun x _ => by
        have hsum : buildHNewCostConst Ku Kv Kblk Kfl Kloc Kps +
            buildHOldCostConst Ku Kv Kc Kblk Kloc + 50 =
            buildHCostConst Ku Kv Kc Kblk Kfl Kloc Kps := by
          unfold buildHNewCostConst buildHOldCostConst buildHCostConst; omega
        rw [← hsum]
        set K1 := buildHNewCostConst Ku Kv Kblk Kfl Kloc Kps
        set K2 := buildHOldCostConst Ku Kv Kc Kblk Kloc
        have h1 : (K1 + K2 + 50) * (x.oldE.length + x.newE.length + 1) =
            K1 * (x.newE.length + 1) + K2 * (x.oldE.length + 1) +
            K1 * x.oldE.length + K2 * x.newE.length +
            50 * x.oldE.length + 50 * x.newE.length + 50 := by ring
        omega
  exact ⟨hEm, hNew, hOld, hB⟩

theorem buildHMod_noRand : buildHMod.NoRand := by wram_no_rand

end Arboricity.Add
