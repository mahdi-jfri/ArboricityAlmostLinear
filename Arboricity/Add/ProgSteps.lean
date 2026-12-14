module

public import Arboricity.Add.ProgStep3
public import Arboricity.Add.ProgStep4
public import Arboricity.Add.ProgStep5
public import Arboricity.Add.ProgStep6

/-!
# Bundled `WordRAM.Module` for Steps 3–6 of Theorem 4 (`stepsMod`)

This file bundles all non-recursive step procedures of Section 4.1
from `ProgStep3`, `ProgStep4`, `ProgStep5Filter`, `ProgStep5`, and `ProgStep6` into a single
`WordRAM.Module String`:

* `stepsMod`: contains `hasMissingEdges`, `step3`, `step4`, `testShouldMerge`,
  `filterOutsideStep`, `filterOutsideList`, `step5`, `step6InitHeaders`, `step6SplitLists`,
  `step6Pre`, and `step6Post`. Expects `edgesMod`, `blocksMod`, `flagsMod`, `reverseHMod`,
  `recSplitMod` (`add_splitOld`, `add_splitNew`), and `WordRAM.Std.stackMod` to be linked
  alongside it.
* `stepsMod_noRand`: determinism (`Module.NoRand`).
* `stepsMod_meets`: uniform `w`-independent `Meets` specifications for all six step entry points
  (`step3`, `step4`, `testShouldMerge`, `step5`, `step6Pre`, `step6Post`), with explicit
  cost functions (`step3Cost`, `step4Cost`, `testShouldMergeConst`, `step5Cost`, `step6PreCost`,
  `step6PostConst`) whose constants depend only on the callees' constants and never on `w`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-- The `WordRAM.Module` bundling all Step 3–6 procedures of Theorem 4. -/
def stepsMod : Module String :=
  ⟨step3Mod.procs ++ step4Mod.procs ++ step5Mod.procs ++ step6Mod.procs⟩

theorem stepsMod_noRand : stepsMod.NoRand := by
  wram_no_rand

private theorem placed_step3Mod {p : Program} {idx : String → ℕ} (hp : stepsMod.Placed p idx) :
    step3Mod.Placed p idx :=
  fun n b hmem => hp n b (by simp only [stepsMod, List.mem_append]; exact Or.inl (Or.inl (Or.inl hmem)))

private theorem placed_step4Mod {p : Program} {idx : String → ℕ} (hp : stepsMod.Placed p idx) :
    step4Mod.Placed p idx :=
  fun n b hmem => hp n b (by simp only [stepsMod, List.mem_append]; exact Or.inl (Or.inl (Or.inr hmem)))

private theorem placed_step5Mod {p : Program} {idx : String → ℕ} (hp : stepsMod.Placed p idx) :
    step5Mod.Placed p idx :=
  fun n b hmem => hp n b (by simp only [stepsMod, List.mem_append]; exact Or.inl (Or.inr hmem))

private theorem placed_step6Mod {p : Program} {idx : String → ℕ} (hp : stepsMod.Placed p idx) :
    step6Mod.Placed p idx :=
  fun n b hmem => hp n b (by simp only [stepsMod, List.mem_append]; exact Or.inr hmem)

/-- Uniform `w`-independent specifications for all Step 3–6 procedures in `stepsMod`.
Note that `hMapX` (for `mapTightSetToXKeepLocalSpec`) can be obtained directly from
`reverseHMod.Placed` via `mapTightSetToX_meets_keepLocal`. -/
theorem stepsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {KU KV KBlk KFl KApp KEmp KPop KNew KCat KSz KSet KClr KLocClr
      KMapX KApply KOut KMerge KSO KSN : ℕ}
    (hp : stepsMod.Placed p idx)
    (hU : Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => KU * 1))
    (hV : Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => KV * 1))
    (hBlk : Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => KBlk * 1))
    (hFl : Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => KFl * 1))
    (hApp : Meets w p (idx "edgeListAppend") (edgeListAppendSpec.withCost fun _ _ => KApp * 1))
    (hEmp : Meets w p (idx "edgeListIsEmpty") ((edgeListIsEmptySpec w).withCost fun _ _ => KEmp * 1))
    (hPop : Meets w p (idx "edgeListPop") (edgeListPopSpec.withCost fun _ _ => KPop * 1))
    (hNew : Meets w p (idx "edgeListNew") ((edgeListNewSpec w).withCost fun _ _ => KNew * 1))
    (hCat : Meets w p (idx "edgeListConcat") (edgeListConcatSpec.withCost fun _ _ => KCat * 1))
    (hSz : Meets w p (idx "stackSize") (WordRAM.Std.stackSizeSpec.withCost fun _ _ => KSz * 1))
    (hSet : Meets w p (idx "flagsSet") ((flagsSetSpec w).withCost fun x _ => KSet * (x.2.2.length + 1)))
    (hClr : Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ => KClr * (x.2.2.length + 1)))
    (hLocClr : Meets w p (idx "localClear") ((localClearSpec w).withCost fun x _ => KLocClr * (x.2.length + 1)))
    (hMapX : Meets w p (idx "mapTightSetToX") ((mapTightSetToXKeepLocalSpec w).withCost fun x _ =>
      KMapX * (x.2.2.2.1.length + x.2.2.2.2.1.length + 1)))
    (hApply : Meets w p (idx "applyProposedAll") ((applyProposedAllSpec w).withCost fun x _ =>
      KApply * (x.2.2.1.length + 1)))
    (hOut : Meets w p (idx "applyProposedOutside") ((applyProposedOutsideSpec w).withCost fun x _ =>
      KOut * (x.2.2.1.length + 1)))
    (hMerge : Meets w p (idx "blocksMerge") ((blocksMergeSpec w).withCost fun x _ =>
      KMerge * (x.2.2.length + 1)))
    (hSO : Meets w p (idx "add_splitOld") ((splitOldByXSpec w).withCost fun x _ => KSO * (x.2.1.length + 1)))
    (hSN : Meets w p (idx "add_splitNew") ((splitNewByXU2Spec w).withCost fun x _ => KSN * (x.2.1.length + 1))) :
    let KStep := filterOutsideStepConst KU KV KBlk KFl KApp
    let KFilt := filterOutsideListConst KEmp KPop KStep
    Meets w p (idx "step3")
      ((step3Spec w).withCost (step3Cost KMapX KLocClr (hasMissingEdgesConst KSz))) ∧
    Meets w p (idx "step4")
      ((step4Spec w).withCost (step4Cost KApply KCat)) ∧
    Meets w p (idx "testShouldMerge")
      ((testShouldMergeSpec w).withCost fun _ _ => testShouldMergeConst * 1) ∧
    Meets w p (idx "step5")
      ((step5Spec w).withCost (step5Cost KApply KFilt KMerge KClr)) ∧
    Meets w p (idx "step6Pre")
      ((step6PreSpec w).withCost (step6PreCost KOut (step6InitHeadersConst KNew) KSet KSO KSN KClr)) ∧
    Meets w p (idx "step6Post")
      (step6PostSpec.withCost fun _ _ => step6PostConst KCat * 1) := by
  have h3 := step3Mod_meets (placed_step3Mod hp) hMapX hLocClr hSz
  have h4 := step4Mod_meets (placed_step4Mod hp) hApply hCat
  have h5 := step5Mod_meets (placed_step5Mod hp) hU hV hBlk hFl hApp hEmp hPop hApply hMerge hClr
  have h6 := step6Mod_meets (placed_step6Mod hp) hNew hCat hSet hClr hOut hSO hSN
  exact ⟨h3.2, h4, h5.1, h5.2.2, h6.2.2.1, h6.2.2.2⟩

end Arboricity.Add
