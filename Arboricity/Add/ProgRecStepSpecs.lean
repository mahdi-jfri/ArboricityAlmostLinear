module

public import Arboricity.Add.ProgRecBridge
public import Arboricity.Add.ProgStep3
public import Arboricity.Flow.Cost

/-!
# Interface specification for Step 2 of `addRec`

This file defines `step2Space`, `AddStep2Input`, and `addStep2Spec` (implemented in
`ProgRecStep2.lean`), aligned directly with `PropColData`, `Step3Data`, `step3Spec`, `step4Spec`,
`step5Spec`, and `step6PreSpec` from `ProgStep3.lean`, `ProgStep4.lean`, `ProgStep5.lean`, and
`ProgStep6.lean` (Sections 4.1 and 4.4).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Add

/-! ### Step 2 specification (`addStep2Spec`) -/

/-- Heap space (in words) consumed by `addStep2`: 3 metadata cells, `H` buffers (`6 * m + 1`
words), and one call to Theorem 3 on a multigraph with `≤ 2 * m + 1` vertices and `≤ m` edges. -/
def step2Space (c' m : ℕ) : ℕ :=
  4 + 6 * m + Star.starSpace c' (2 * m + 1) m

/-- Logical input to Step 2 (`addStep2`). -/
structure AddStep2Input where
  env : RecEnv
  st : State
  inp : CallInput
  oldE : List ℕ
  newE : List ℕ

/-- **Step 2 specification (`addStep2`)**:
* Arguments: `[ep, n, m, k, aBlk, aNext, aU, aLocal, aTouched, uArr, uLen, hOld, hNew, hp]`.
* Builds `H` via `buildH` (setting and clearing `aU`), runs Theorem 3 (`Star.starSpec`) when
  `0 < hM`, copies the proposed colors into `propCol = hp + 3 + 4 * m`, writes `[hM, sArr, sLen]`
  at `hp .. hp + 2`, and returns the updated heap pointer `hpNext`.
* Produces `PropColData out edgeMap c'` and `Step3Data out touched sVerts aside
  ((List.range edgeMap.length).map col')` directly, matching `step3Spec`, `step4Spec`, `step5Spec`,
  and `step6PreSpec`.
* Flow networks: at most 1 admissible network with `≤ 8 * (|oldE| + |newE|)` arcs. -/
def addStep2Spec (w c' : ℕ) (T : Network → ℕ) (Df : ℕ) : Spec AddStep2Input where
  pre x args :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hp : ℕ),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.k, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aLocal, x.env.aTouched, uArr, x.inp.U.length, hOld, hNew, hp] ∧
        x.env.G.IsValid ∧ 1 ≤ x.env.G.n ∧ 1 ≤ x.env.k ∧
        CallPre x.env.G x.env.k x.st x.inp ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        hp + step2Space c' x.env.G.m ≤ 2 ^ w ∧
        (x.env.G.n + x.env.G.m + 2) ^ 2 < 2 ^ w⌝ *
      edgeStore x.env.ep x.env.G x.st.col *
      blocksAssn x.env.aBlk x.env.G.n x.st.blk *
      flagArray x.env.aU x.env.G.n ∅ *
      localNum x.env.aLocal x.env.aTouched x.env.G.n [] *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      Assn.free hp (2 ^ w - hp)
  post x args hpNext :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hp : ℕ) (sArr : ℕ)
      (edgeMap : List ℕ) (col' : ℕ → ℕ) (touched : List ℕ) (sVerts : List ℕ) (aside : List ℕ)
      (out : Step2Outcome x.env.G x.env.k x.st x.inp) (L : List Network),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.k, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aLocal, x.env.aTouched, uArr, x.inp.U.length, hOld, hNew, hp] ∧
        hp + 4 + 6 * x.env.G.m ≤ hpNext ∧ hpNext ≤ hp + step2Space c' x.env.G.m ∧
        PropColData out edgeMap col' ∧
        Step3Data out touched sVerts aside ((List.range edgeMap.length).map col') ∧
        (∀ N ∈ L, N.IsAdmissible) ∧ L.length ≤ 1 ∧
        arcTotal L ≤ 8 * (x.oldE.length + x.newE.length)⌝ *
      edgeStore x.env.ep x.env.G x.st.col *
      blocksAssn x.env.aBlk x.env.G.n x.st.blk *
      flagArray x.env.aU x.env.G.n ∅ *
      localNum x.env.aLocal x.env.aTouched x.env.G.n touched *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      (hp ↦ edgeMap.length) * ((hp + 1) ↦ sArr) * ((hp + 2) ↦ sVerts.length) *
      Assn.list (hp + 3 + 3 * x.env.G.m) edgeMap *
      Assn.list (hp + 3 + 4 * x.env.G.m) ((List.range edgeMap.length).map col') *
      Assn.list sArr sVerts *
      Assn.vec (hp + 3 + 5 * x.env.G.m) x.env.G.m aside *
      Assn.free hpNext (2 ^ w - hpNext) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

end Arboricity.Add
