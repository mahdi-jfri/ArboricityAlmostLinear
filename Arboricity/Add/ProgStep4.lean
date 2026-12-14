module

public import Arboricity.Add.ProgStep3

/-!
# Step 4 of Theorem 4: accepting all proposed colors and returning all edges

This file implements Step 4 ("Done") of the recursive procedure in Section 4.1:

> **Done.** If no new edge is missing, accept the proposed colors on all old and new edges.
> Leave `U` as singleton blocks and return all old and new edges.

* `step4` (`step4Spec`): accepts all proposed colors into `G`'s edge store via `applyProposedAll`
  (producing `(step4State out).col`) and concatenates `oldE` and `newE` into `hRet` in `O(1)` via
  `edgeListConcat` (producing `oldE ++ newE` at `hRet`, whose finset is
  `inp.oldEdges ∪ inp.newEdges`, and leaving `hOld` and `hNew` empty).
  Cost `O(|oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant `step4Const`.
* `step4Mod`: `WordRAM.Module String` bundling `step4`, with `step4Mod_meets` and `step4Mod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-- Input data for the Step 4 procedure (`step4`). -/
structure Step4Input where
  G : Multigraph
  k : ℕ
  st : State
  inp : CallInput
  out : Step2Outcome G k st inp
  edgeMap : List ℕ
  c' : ℕ → ℕ
  oldE : List ℕ
  newE : List ℕ

wram_def step4 (pApplyAll pConcat : ℕ)
    (ep, m, aNext, hEdgeMap, propCol, hM, hOld, hNew, hRet) {
  t := pApplyAll(ep, m, hEdgeMap, propCol, hM)
  t := pConcat(aNext, m, hRet, hOld)
  t := pConcat(aNext, m, hRet, hNew)
  return 0
}

/-- **Step 4 (Done)** (Section 4.1): accept all proposed colors
into `G`'s edge store (producing `step4State out`) and move `hOld` and `hNew` into `hRet` in
`O(1)`, returning all old and new edges (`inp.oldEdges ∪ inp.newEdges`) at `hRet` and leaving
`hOld` and `hNew` empty.
Cost `O(|oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant `step4Const`. -/
def step4Spec (w : ℕ) : Spec Step4Input where
  pre x args :=
    ⨆ (ep : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ),
      ⌜args = [ep, x.G.m, aNext, hEdgeMap, propCol, x.edgeMap.length, hOld, hNew, hRet] ∧
        CallPre x.G x.k x.st x.inp ∧
        PropColData x.out x.edgeMap x.c' ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        1 < 2 ^ w⌝ *
      edgeStore ep x.G x.st.col *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.c') *
      edgeList aNext x.G.m hOld x.oldE *
      edgeList aNext x.G.m hNew x.newE *
      edgeList aNext x.G.m hRet []
  post x args r :=
    ⨆ (ep : ℕ) (aNext : ℕ) (hEdgeMap : ℕ) (propCol : ℕ) (hOld : ℕ) (hNew : ℕ) (hRet : ℕ)
      (retE : List ℕ),
      ⌜args = [ep, x.G.m, aNext, hEdgeMap, propCol, x.edgeMap.length, hOld, hNew, hRet] ∧
        r = 0 ∧ retE = x.oldE ++ x.newE ∧
        retE.toFinset = x.inp.oldEdges ∪ x.inp.newEdges⌝ *
      edgeStore ep x.G (step4State x.out).col *
      Assn.list hEdgeMap x.edgeMap *
      Assn.list propCol ((List.range x.edgeMap.length).map x.c') *
      edgeList aNext x.G.m hOld [] *
      edgeList aNext x.G.m hNew [] *
      edgeList aNext x.G.m hRet retE

/-- Uniform `w`-independent cost constant for `step4`. -/
def step4Const (KApply KCat : ℕ) : ℕ :=
  KApply + 2 * KCat + 40

/-- Explicit `w`-independent cost function for `step4`. -/
def step4Cost (KApply KCat : ℕ) (x : Step4Input) (_ : List ℕ) : ℕ :=
  step4Const KApply KCat * (x.inp.oldEdges.card + x.inp.newEdges.card + 1)

theorem step4_meets {w : ℕ} {p : Program} {f pApplyAll pConcat KApply KCat : ℕ}
    (hp : p.procs[f]? = some (step4 pApplyAll pConcat))
    (hApply : Meets w p pApplyAll ((applyProposedAllSpec w).withCost fun x _ =>
      KApply * (x.2.2.1.length + 1)))
    (hCat : Meets w p pConcat (edgeListConcatSpec.withCost fun _ _ => KCat * 1)) :
    Meets w p f ((step4Spec w).withCost (step4Cost KApply KCat)) := by
  have hraw : Meets w p f ((step4Spec w).withCost fun x _ =>
      KApply * (x.edgeMap.length + 1) + 2 * KCat + 40) := by
    sep_enter x with hpre hprop holdFin hnewFin h1
    have hnd : x.edgeMap.Nodup := hprop.nodup
    have hlt : ∀ e ∈ x.edgeMap, e < x.G.m := hprop.all_lt_m hpre
    have hcolEq : liftColor x.edgeMap x.c' x.st.col = (step4State x.out).col :=
      hprop.liftColor_eq_propCol
    have hretFin : (x.oldE ++ x.newE).toFinset = x.inp.oldEdges ∪ x.inp.newEdges := by
      rw [List.toFinset_append, holdFin, hnewFin]
    sep_step from (x.G, x.st.col, x.edgeMap, x.c')
    sep_step from (x.G.m, ([] : List ℕ), x.oldE)
    sep_step from (x.G.m, ([] ++ x.oldE), x.newE)
    sep_apply congrArg (edgeStore ep x.G) hcolEq
    sep_step
  refine hraw.withCost_mono_on
    (P := fun x _ => PropColData x.out x.edgeMap x.c')
    (fun x args => ?_) (fun x _ hprop => ?_)
  · simp only [step4Spec]
    refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    simp only [mul_assoc]
    exact Assn.pure_mul_le.mpr fun hφ => Assn.le_pure_mul hφ.2.2.1 le_top
  · unfold step4Cost step4Const
    have hlen := hprop.length_le
    have h1 : KApply * (x.edgeMap.length + 1) ≤
        KApply * (x.inp.oldEdges.card + x.inp.newEdges.card + 1) :=
      Nat.mul_le_mul_left KApply (by omega)
    have h2 : (KApply + 2 * KCat + 40) * (x.inp.oldEdges.card + x.inp.newEdges.card + 1) =
        KApply * (x.inp.oldEdges.card + x.inp.newEdges.card + 1) +
        (2 * KCat + 40) * (x.inp.oldEdges.card + x.inp.newEdges.card) + 2 * KCat + 40 := by ring
    omega

/-! ### Module bundling Step 4 -/

/-- The `WordRAM.Module` holding the Step 4 procedure. Expects `reverseHMod` and `edgesMod` to be
linked alongside it. -/
def step4Mod : Module String :=
  ⟨[("step4", fun idx => step4 (idx "applyProposedAll") (idx "edgeListConcat"))]⟩

theorem step4Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ} {KApply KCat : ℕ}
    (hp : step4Mod.Placed p idx)
    (hApply : Meets w p (idx "applyProposedAll") ((applyProposedAllSpec w).withCost fun x _ =>
      KApply * (x.2.2.1.length + 1)))
    (hCat : Meets w p (idx "edgeListConcat") (edgeListConcatSpec.withCost fun _ _ => KCat * 1)) :
    Meets w p (idx "step4") ((step4Spec w).withCost (step4Cost KApply KCat)) :=
  step4_meets
    (hp.get (n := "step4") (b := fun idx => step4 (idx "applyProposedAll") (idx "edgeListConcat"))
      (by simp [step4Mod])) hApply hCat

theorem step4Mod_noRand : step4Mod.NoRand := by wram_no_rand

end Arboricity.Add
