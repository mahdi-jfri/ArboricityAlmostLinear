module

public import WordRAM.Std.Stack
public import Arboricity.Add.ProgBlocksMerge
public import Arboricity.Add.ProgBuildH
public import Arboricity.Add.ProgReverseH
public import Arboricity.Add.ProgSteps
public import Arboricity.Add.ProgTop
public import Arboricity.Star.ProgMain
public import Arboricity.Flow.SolveNet
import WordRAM.Sep.Tactic

/-!
# Theorem 4 linked module lists (`addFullMods`, `addCoreMods`, `addProgramMods`) and `theorem_4`

This file bundles all deterministic `WordRAM.Module String`s implementing Theorem 4
(Sections 1.2 and 4 of *Constructive Arboricity in Almost-Linear Time*),
both parameterized by `"starInsert"` and fully linked with Theorem 3 (`Arboricity/Star/ProgMain.lean`):

* `addFullMods`: the 14 Theorem 4 modules (`WordRAM.Std.stackMod`, `blocksMod`, `edgesMod`,
  `flagsMod`, `buildHMod`, `reverseHMod`, `recSplitMod`, `stepsMod`, `step2Mod`, `recSetupMod`,
  `recMod`, `finalScanMod`, `topInitMod`, `addTopMod`), with `addFullMods_noRand`,
  `addFullMods_linkNames_nodup`, `addFullWorkConst`, and `addFullMods_meets`.
* `addCoreMods`: `addFullMods` together with Theorem 3's modules (`Star.starMod "solveNet"`,
  `Star.readTailChoiceMod`, `Star.recoverColorMod`, `Star.tightMod`, `WordRAM.Std.bfsMod`),
  excluding `adjMod`, `arrayMod`, and `solveNetMod` so it plugs directly into
  `Full.theorem_1_of_add_placed` and `Full.theorem_2_of_add_placed` (`Arboricity/Full/Assembly.lean`),
  with `addCoreMods_noRand`, `addCoreMods_linkNames_nodup`, and `addCoreMods_meets`
  (arc constant `72`, work constant `addFullWorkConst 5000`).
* `addProgramMods`: complete standalone Theorem 4 module list (`solveNetMod`, `arrayMod`, `adjMod`,
  and `addCoreMods`), with `addProgramMods_noRand`, `addProgramMods_linkNames_nodup`,
  `theorem_4_in_mods`, and unconditional `theorem_4_linked` on `linkWithFlowSolver addProgramMods Q`
  for every deterministic minimum-cost flow solver `Q` and every word size `w`.
* `theorem_4`: parameterized over any `mods` containing `addFullMods` and a uniform `"starInsert"`
  proof (`KStar`), directly matching `Full.theorem_2_of_add`.
-/

@[expose] public section

namespace Arboricity.Add

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow Arboricity.Full

/-! ### Theorem 4 module list (`addFullMods`) and determinism -/

/-- All 14 deterministic modules implementing Theorem 4 (`"addVerts"`), leaving only `"starInsert"`
(Theorem 3) to be linked alongside them. -/
def addFullMods : List (Module String) :=
  [WordRAM.Std.stackMod,
   blocksMod, edgesMod, flagsMod,
   buildHMod, reverseHMod,
   recSplitMod, stepsMod,
   step2Mod, recSetupMod, recMod,
   finalScanMod, topInitMod, addTopMod]

private theorem stackMod_noRand_add : WordRAM.Std.stackMod.NoRand := by
  unfold WordRAM.Std.stackMod; wram_no_rand

private theorem bfsMod_noRand_add : WordRAM.Std.bfsMod.NoRand := by
  unfold WordRAM.Std.bfsMod; wram_no_rand

private theorem arrayMod_noRand_add : WordRAM.Std.arrayMod.NoRand := by
  unfold WordRAM.Std.arrayMod; wram_no_rand

private theorem adjMod_noRand_add : WordRAM.Std.adjMod.NoRand := by
  unfold WordRAM.Std.adjMod; wram_no_rand

/-- Every module in `addFullMods` is deterministic (`NoRand`). -/
theorem addFullMods_noRand : ∀ m ∈ addFullMods, m.NoRand := by
  intro m hm
  unfold addFullMods at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stackMod_noRand_add
  · exact blocksMod_noRand
  · exact edgesMod_noRand
  · exact flagsMod_noRand
  · exact buildHMod_noRand
  · exact reverseHMod_noRand
  · exact recSplitMod_noRand
  · exact stepsMod_noRand
  · exact step2Mod_noRand
  · exact recSetupMod_noRand
  · exact recMod_noRand
  · exact finalScanMod_noRand
  · exact topInitMod_noRand
  · exact addTopMod_noRand

/-- All procedure names in `addFullMods` are pairwise distinct, and neither `"starInsert"` nor
`"flowRunner"` appears among them. -/
theorem addFullMods_linkNames_nodup :
    (linkNames addFullMods).Nodup ∧
      "starInsert" ∉ linkNames addFullMods ∧
      "flowRunner" ∉ linkNames addFullMods := by
  decide

/-! ### Uniform work constant for `addFullMods` -/

/-- Concrete uniform per-call work constant for `addRec` from Theorem 3's constant `KStar`. -/
def addRecFullWorkUnit (KStar : ℕ) : ℕ :=
  let KBuildH := buildHCostConst 10 15 18 10 10 60 20
  let KApply := applyProposedAllCostConst 22
  let KOut := applyProposedOutsideCostConst 10 15 10 10 22
  let KMapX := mapTightSetToXConst 12 15 20
  let KSO := splitOldUnitCost 20 40 50 10 15 10 10
  let KSN := splitNewUnitCost 20 40 50 10 15 10 10
  let KStep2 := step2UnitCost (step2BuildUnitCost 35 KBuildH 35) 10 KStar 25
  let KStep3 := step3Const KMapX 40 (hasMissingEdgesConst 10)
  let KStep4 := step4Const KApply 70
  let KStep5 := step5Const KApply
    (filterOutsideListConst 20 40 (filterOutsideStepConst 10 15 10 10 50)) 220 35
  let KStep6Pre := step6PreConst KOut (step6InitHeadersConst 25) 35 KSO KSN 35
  let KStep6Post := step6PostConst 70
  let KSetup := recSetupUnitCost KStep2 KStep3
  let KDone := recDoneUnitCost KStep4 35
  recWorkUnitCost 20 70 KSetup KDone testShouldMergeConst KStep5 KStep6Pre KStep6Post

/-- Explicit uniform work constant in `addWorkBound` for Theorem 4 (`addFullMods`) as a function
of Theorem 3's uniform work constant `KStar`, independent of `w`, `c'`, `Q`, `T`, and `Df`. -/
def addFullWorkConst (KStar : ℕ) : ℕ :=
  addTopWorkConst initEdgeListsConcreteUnit (addRecFullWorkUnit KStar)

/-! ### Composing all 14 modules of `addFullMods` -/

/-- Placing `addFullMods` alongside a `"starInsert"` meeting `Star.starSpec` with uniform constant
`KStar` proves `addSpec` for `"addVerts"` with arc constant `72` and work
`addWorkBound (addFullWorkConst KStar) n m k t |D|`. -/
theorem addFullMods_meets {w c' : ℕ} {T : Network → ℕ} {Df KStar : ℕ}
    {p : Program} {idx : String → ℕ}
    (hPlaced : ∀ m ∈ addFullMods, m.Placed p idx)
    (hStar : Meets w p (idx "starInsert") ((Star.starSpec w c' T Df).withCost fun x _ =>
      KStar * (x.H.n + x.H.m + 1))) :
    Meets w p (idx "addVerts") ((addSpec w c' T Df 72).withCost fun x _ =>
      addWorkBound (addFullWorkConst KStar) x.G.n x.G.m x.k x.t x.D.length) := by
  have hpStack := hPlaced WordRAM.Std.stackMod (by simp [addFullMods])
  have hpBlk := hPlaced blocksMod (by simp [addFullMods])
  have hpEdge := hPlaced edgesMod (by simp [addFullMods])
  have hpFlag := hPlaced flagsMod (by simp [addFullMods])
  have hpBuild := hPlaced buildHMod (by simp [addFullMods])
  have hpRev := hPlaced reverseHMod (by simp [addFullMods])
  have hpSplit := hPlaced recSplitMod (by simp [addFullMods])
  have hpSteps := hPlaced stepsMod (by simp [addFullMods])
  have hpStep2 := hPlaced step2Mod (by simp [addFullMods])
  have hpSetup := hPlaced recSetupMod (by simp [addFullMods])
  have hpRec := hPlaced recMod (by simp [addFullMods])
  have hpScan := hPlaced finalScanMod (by simp [addFullMods])
  have hpInit := hPlaced topInitMod (by simp [addFullMods])
  have hpTop := hPlaced addTopMod (by simp [addFullMods])
  -- 1. Stack primitives (`stackPush`, `stackSize`)
  have hPush : Meets w p (idx "stackPush") (WordRAM.Std.stackPushSpec.withCost fun _ _ => 20) :=
    WordRAM.Std.stackPush_meets
      (hpStack.get (n := "stackPush") (b := fun _ => WordRAM.Std.stackPush)
        (by simp [WordRAM.Std.stackMod]))
  have hSize : Meets w p (idx "stackSize") (WordRAM.Std.stackSizeSpec.withCost fun _ _ => 10) :=
    WordRAM.Std.stackSize_meets
      (hpStack.get (n := "stackSize") (b := fun _ => WordRAM.Std.stackSize)
        (by simp [WordRAM.Std.stackMod]))
  -- 2. Section 4.4 data structures (`blocksMod`, `edgesMod`, `flagsMod`)
  obtain ⟨hBlkInit, hBlkOf, _, _, _, hBlkMerge⟩ := blocksMod_meets (w := w) hpBlk
  obtain ⟨hEdgeInit, hU, hV, hGetCol, hSetCol, hListNew, hListEmp, hListApp, hListPop, hListCat⟩ :=
    edgesMod_meets (w := w) hpEdge
  obtain ⟨hFlInit, hFlSet, hFlClr, hFlTest, hFlSetOne, _, hLocInit, hLocGet, hLocMap, hLocCnt, hLocClr⟩ :=
    flagsMod_meets (w := w) hpFlag
  -- 3. `buildHMod`, `reverseHMod`, `mapTightSetToX_meets_keepLocal`, `recSplitMod`
  have hBuild := (buildHMod_meets hpBuild hU hV hGetCol hBlkOf hFlTest hLocGet hPush).2.2.2
  obtain ⟨hCopyProp, hApplyAll, hApplyOut, _⟩ :=
    reverseHMod_meets hpRev hU hV hBlkOf hFlTest hSetCol hLocMap hFlSetOne hPush
  have hMapX := mapTightSetToX_meets_keepLocal (K1 := 12) (K2 := 15) (K3 := 20)
    (hpRev.get (n := "mapTightSetToX")
      (b := fun idx => mapTightSetToX (idx "localMapBack") (idx "flagsSetOne") (idx "stackPush"))
      (by simp [reverseHMod]))
    (hLocMap.withCost_mono fun _ _ => by simp)
    (hFlSetOne.withCost_mono fun _ _ => by simp)
    (hPush.withCost_mono fun _ _ => by simp)
  obtain ⟨hSO, hSN⟩ := recSplitMod_meets hpSplit hListEmp hListPop hListApp hU hV hBlkOf hFlTest
  -- 4. `stepsMod` (Steps 3–6)
  obtain ⟨hStep3, hStep4, hMrg, hStep5, hStep6Pre, hStep6Post⟩ := stepsMod_meets
    (KU := 10) (KV := 15) (KBlk := 10) (KFl := 10) (KApp := 50) (KEmp := 20)
    (KPop := 40) (KNew := 25) (KCat := 70) (KSz := 10) hpSteps
    (hU.withCost_mono fun _ _ => by simp)
    (hV.withCost_mono fun _ _ => by simp)
    (hBlkOf.withCost_mono fun _ _ => by simp)
    (hFlTest.withCost_mono fun _ _ => by simp)
    (hListApp.withCost_mono fun _ _ => by simp)
    (hListEmp.withCost_mono fun _ _ => by simp)
    (hListPop.withCost_mono fun _ _ => by simp)
    (hListNew.withCost_mono fun _ _ => by simp)
    (hListCat.withCost_mono fun _ _ => by simp)
    (hSize.withCost_mono fun _ _ => by simp)
    hFlSet hFlClr hLocClr hMapX hApplyAll hApplyOut hBlkMerge hSO hSN
  -- 5. `step2Mod`, `recSetupMod`, `recMod`
  have hStep2 := step2Mod_meets hpStep2 hFlSet hBuild hFlClr hLocCnt hStar hCopyProp
  obtain ⟨hRecSetup, hRecDone⟩ := recSetupMod_meets hpSetup hStep2 hStep3 hStep4 hFlClr
  have hRec := recMod_meets
    (KMrg := testShouldMergeConst) (KStep6Post := step6PostConst 70)
    hpRec hListEmp hListCat hRecSetup hRecDone
    (hMrg.withCost_mono fun _ _ => by simp)
    hStep5 hStep6Pre
    (hStep6Post.withCost_mono fun _ _ => by simp)
  -- 6. `finalScanMod`, `topInitMod`, `addTopMod`
  have hScanAt := (finalScanMod_meets (w := w) hpScan).2
  obtain ⟨hInitS, hInitL, hCopyOut⟩ := topInitMod_meets hpInit
    hBlkInit hEdgeInit hFlInit hLocInit hListNew hFlSet hFlClr hU hV hFlTest hListApp
  exact addTopMod_meets hpTop hInitS hInitL hRec hCopyOut hScanAt

/-! ### Linking with Theorem 3 (`addCoreMods` and `addProgramMods`) -/

/-- All 19 deterministic modules for Theorems 3 and 4 (`"addVerts"` and `"starInsert"`), excluding
`adjMod`, `arrayMod`, and `solveNetMod` so it plugs directly into `Full.theorem_1_of_add_placed`
and `Full.theorem_2_of_add_placed`. -/
def addCoreMods : List (Module String) :=
  addFullMods ++
    [Star.starMod "solveNet", Star.readTailChoiceMod, Star.recoverColorMod,
     Star.tightMod, WordRAM.Std.bfsMod]

/-- Every module in `addCoreMods` is deterministic (`NoRand`). -/
theorem addCoreMods_noRand : ∀ m ∈ addCoreMods, m.NoRand := by
  intro m hm
  unfold addCoreMods at hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact addFullMods_noRand m h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl
    · exact Star.starMod_noRand _
    · exact Star.readTailChoiceMod_noRand
    · exact Star.recoverColorMod_noRand
    · exact Star.tightMod_noRand
    · exact bfsMod_noRand_add

/-- All procedure names in `addCoreMods` are pairwise distinct, include `"addVerts"`, and omit
`"solveNet"` and `"flowRunner"`. -/
theorem addCoreMods_linkNames_nodup :
    (linkNames addCoreMods).Nodup ∧
      "addVerts" ∈ linkNames addCoreMods ∧
      "solveNet" ∉ linkNames addCoreMods ∧
      "flowRunner" ∉ linkNames addCoreMods := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Placing `addCoreMods` alongside `adjMod`, `arrayMod`, and a `"solveNet"` meeting `solveNetSpec`
discharges Theorem 3 (`Star.starMod_meets`, constant `5000`) and proves `addSpec` for `"addVerts"`
with arc constant `72` and work constant `addFullWorkConst 5000`. Matches the `hAdd` interface of
`Full.theorem_1_of_add_placed` and `Full.theorem_2_of_add_placed`. -/
theorem addCoreMods_meets {w c' Df : ℕ} {p : Program} {T : Network → ℕ} {idx : String → ℕ}
    (hw : 1 < 2 ^ w)
    (hPlaced : ∀ m ∈ addCoreMods, m.Placed p idx)
    (hadj : WordRAM.Std.adjMod.Placed p idx)
    (harr : WordRAM.Std.arrayMod.Placed p idx)
    (hsolve : Meets w p (idx "solveNet") (solveNetSpec w c' Df T)) :
    Meets w p (idx "addVerts") ((addSpec w c' T Df 72).withCost fun x _ =>
      addWorkBound (addFullWorkConst 5000) x.G.n x.G.m x.k x.t x.D.length) := by
  have hFull : ∀ m ∈ addFullMods, m.Placed p idx :=
    fun m hm => hPlaced m (by simp [addCoreMods, hm])
  have hStar : Meets w p (idx "starInsert") ((Star.starSpec w c' T Df).withCost fun x _ =>
      5000 * (x.H.n + x.H.m + 1)) :=
    Star.starMod_meets (solveName := "solveNet") hw
      (hPlaced (Star.starMod "solveNet") (by simp [addCoreMods]))
      (hPlaced Star.readTailChoiceMod (by simp [addCoreMods]))
      (hPlaced Star.recoverColorMod (by simp [addCoreMods]))
      (hPlaced Star.tightMod (by simp [addCoreMods]))
      harr hadj
      (hPlaced WordRAM.Std.bfsMod (by simp [addCoreMods]))
      hsolve
  exact addFullMods_meets hFull hStar

private theorem addSpec_vacuous {w c' Df C : ℕ} {T : Network → ℕ} {p : Program} {f : ℕ}
    {body : Stmt} {cost : AddInput → List ℕ → ℕ}
    (hp : p.procs[f]? = some body) (hw : ¬ 1 < 2 ^ w) :
    Meets w p f ((addSpec w c' T Df C).withCost cost) := by
  sep_enter x with _ _ _ _ _ _ _ _ hsq
  have h4 : 4 ≤ (x.G.n + x.G.m + x.k * x.t + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ _) (by omega : 2 ≤ _)
  omega

/-- Complete standalone module list for Theorem 4 (`"addVerts"`), including Theorem 3,
`WordRAM.Std` helpers (`arrayMod`, `adjMod`, `bfsMod`, `stackMod`), and `solveNetMod`. -/
def addProgramMods : List (Module String) :=
  solveNetMod "solveNet" "flowRunner" ::
    WordRAM.Std.arrayMod :: WordRAM.Std.adjMod :: addCoreMods

theorem addProgramMods_noRand : ∀ m ∈ addProgramMods, m.NoRand := by
  intro m hm
  unfold addProgramMods at hm
  simp only [List.mem_cons] at hm
  rcases hm with rfl | rfl | rfl | hm'
  · exact solveNetMod_noRand _ _
  · exact arrayMod_noRand_add
  · exact adjMod_noRand_add
  · exact addCoreMods_noRand m hm'

theorem addProgramMods_linkNames_nodup :
    (linkNames addProgramMods).Nodup ∧
      "flowRunner" ∉ linkNames addProgramMods := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **Theorem 4 in any enclosing module stack (`theorem_4_in_mods`)**: for any module list `mods`
containing `addProgramMods` with pairwise distinct procedure names and `"flowRunner" ∉ linkNames mods`,
linking with any deterministic minimum-cost flow solver `Q` meeting `SolvesMinCostFlow Q c' T`
yields `addSpec` for `"addVerts"` with arc constant `72` and uniform work constant
`addFullWorkConst 5000` (independent of `Q`, `c'`, `T`, and `w`). Matches `Full.theorem_2_of_add`. -/
theorem theorem_4_in_mods
    (mods : List (Module String))
    (hnd : (linkNames mods).Nodup)
    (hrun : "flowRunner" ∉ linkNames mods)
    (hsub : ∀ m ∈ addProgramMods, m ∈ mods) :
    ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "addVerts")
          ((addSpec w c' T (flowDebtFactor Q) 72).withCost fun x _ =>
            addWorkBound (addFullWorkConst 5000) x.G.n x.G.m x.k x.t x.D.length) := by
  intro Q c' T hdet hQ
  dsimp only
  intro w
  by_cases hw : 1 < 2 ^ w
  · have hPlaced : ∀ m ∈ addCoreMods, m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) :=
      fun m hm => linkWithFlowSolver_placed hnd (hsub m (by simp [addProgramMods, hm])) Q
    have hadj := linkWithFlowSolver_placed hnd
      (hsub WordRAM.Std.adjMod (by simp [addProgramMods])) Q
    have harr := linkWithFlowSolver_placed hnd
      (hsub WordRAM.Std.arrayMod (by simp [addProgramMods])) Q
    have hsolve := linkWithFlowSolver_solveNet_meets (w := w) hnd
      (hsub (solveNetMod "solveNet" "flowRunner") (by simp [addProgramMods])) hrun hdet hQ
    exact addCoreMods_meets hw hPlaced hadj harr hsolve
  · have hpTop := linkWithFlowSolver_placed hnd
      (hsub addTopMod (by simp [addProgramMods, addCoreMods, addFullMods])) Q
    exact addSpec_vacuous
      (hpTop.get (n := "addVerts")
        (b := fun idx => addVerts (idx "add_initStruct") (idx "add_initLists") (idx "add_rec")
          (idx "add_copyColorsOut") (idx "add_final_scan_at"))
        (by simp [addTopMod])) hw

/-- **Theorem 4 (parameterized over `"starInsert"`)** (Sections 1.2 and 4):
for any module list `mods` containing `addFullMods` with pairwise distinct procedure names, and any
uniform Theorem 3 (`Star.starSpec`) proof for `"starInsert"` in `linkWithFlowSolver mods Q` with
constant `KStar`, the linked `"addVerts"` procedure meets `addSpec` with arc constant `72` and
uniform work constant `addFullWorkConst KStar` (independent of `Q`, `c'`, `T`, and `w`). Directly
matches the `hAdd` hypothesis of `Full.theorem_2_of_add`. -/
theorem theorem_4
    (mods : List (Module String))
    (hnd : (linkNames mods).Nodup)
    (hsub : ∀ m ∈ addFullMods, m ∈ mods)
    (KStar : ℕ)
    (hStar : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "starInsert")
          ((Star.starSpec w c' T (flowDebtFactor Q)).withCost fun x _ =>
            KStar * (x.H.n + x.H.m + 1))) :
    ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "addVerts")
          ((addSpec w c' T (flowDebtFactor Q) 72).withCost fun x _ =>
            addWorkBound (addFullWorkConst KStar) x.G.n x.G.m x.k x.t x.D.length) := by
  intro Q c' T hdet hQ
  dsimp only
  intro w
  have hPlaced : ∀ m ∈ addFullMods, m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) :=
    fun m hm => linkWithFlowSolver_placed hnd (hsub m hm) Q
  exact addFullMods_meets hPlaced (hStar Q c' T hdet hQ w)

/-- **Theorem 4 (unconditional, linked with Theorem 3)** (Sections 1.2 and 4):
linked with any deterministic minimum-cost flow solver `Q` meeting `SolvesMinCostFlow Q c' T`, the
deterministic program `linkWithFlowSolver addProgramMods Q` meets `addSpec` at `"addVerts"` with
arc constant `72` and uniform work constant `addFullWorkConst 5000`, for every word size `w`. -/
theorem theorem_4_linked :
    ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let p := linkWithFlowSolver addProgramMods Q
      ∀ w : ℕ,
        Meets w p (linkIndex addProgramMods "addVerts")
          ((addSpec w c' T (flowDebtFactor Q) 72).withCost fun x _ =>
            addWorkBound (addFullWorkConst 5000) x.G.n x.G.m x.k x.t x.D.length) :=
  theorem_4_in_mods addProgramMods
    addProgramMods_linkNames_nodup.1 addProgramMods_linkNames_nodup.2 (fun _ hm => hm)

end Arboricity.Add
