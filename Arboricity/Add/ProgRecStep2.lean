module

public import Arboricity.Add.ProgRecStepSpecs
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Step 2 of Theorem 4's recursive call (`addStep2Build`, `addStep2`, `step2Mod`)

This file implements and verifies Step 2 of Section 4.1 (Sections 4.1 and 4.4)
with explicit word-size-independent cost bounds:

* `addStep2Build`: sets `aU` to `inp.U`, invokes `buildH` (`Arboricity/Add/ProgBuildH.lean`) to
  construct `H` (or detect `starEdges = ∅`), and clears `aU` back to `∅`.
* `addStep2`: splits the per-call scratch buffers (`hMeta`, `hEdges`, `hCol`, `hEdgeMap`,
  `propCol`, `hAside`) out of `Assn.free hp (2 ^ w - hp)`, runs `addStep2Build`, and whenever
  `0 < hM` invokes Theorem 3 (`Star.starSpec`), copies the proposed colors into `propCol` via
  `copyProposedColors`, and records `[hM, sArr, sLen]` at `hp .. hp + 2`.
  Meets `addStep2Spec w c' T Df` producing `PropColData` and `Step3Data` directly, with explicit
  word-size-independent linear cost in `|U| + |oldE| + |newE| + 1` and at most one admissible
  flow network of `≤ 8 * (|oldE| + |newE|)` arcs.
* `step2Mod`: `WordRAM.Module String` bundling `addStep2Build` and `addStep2`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Add

/-! ### Helper lemmas for heap splitting and Step 2 bounds -/

private theorem free_split_step2 {hp m rem : ℕ} (h : 4 + 6 * m ≤ rem) :
    Assn.free hp rem ≤
      (hp ↦ 0) * ((hp + 1) ↦ 0) * ((hp + 2) ↦ 0) *
      Assn.block (hp + 3) (2 * m) *
      Assn.block (hp + 3 + 2 * m) m *
      Assn.block (hp + 3 + 3 * m) m *
      Assn.block (hp + 3 + 4 * m) m *
      Assn.vec (hp + 3 + 5 * m) m [] *
      Assn.free (hp + 4 + 6 * m) (rem - (4 + 6 * m)) := by
  have h1 : rem = 1 + (1 + (1 + (2 * m + (m + (m + (m + ((m + 1) + (rem - (4 + 6 * m))))))))) := by
    omega
  conv_lhs => rw [h1]
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
    Assn.free_add', Assn.free_add', Assn.free_add']
  have hpt : ∀ a : ℕ, Assn.free a 1 = (a ↦ 0) := fun a => by
    rw [Assn.free, List.replicate_one, Assn.list_singleton]
  simp only [hpt]
  have ha1 : hp + 1 + 1 = hp + 2 := by omega
  have ha2 : hp + 1 + 1 + 1 = hp + 3 := by omega
  have ha3 : hp + 3 + 2 * m + m = hp + 3 + 3 * m := by omega
  have ha4 : hp + 3 + 3 * m + m = hp + 3 + 4 * m := by omega
  have ha5 : hp + 3 + 4 * m + m = hp + 3 + 5 * m := by omega
  have ha6 : hp + 3 + 5 * m + (m + 1) = hp + 4 + 6 * m := by omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6]
  simp only [mul_assoc]
  refine Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl ?_))
  refine Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
    (Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
      (Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
        (Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
          (Assn.mul_le_mul_of_le (Assn.free_le_vec_nil _ _) le_rfl))))

private theorem block_split_le {a k m : ℕ} (h : k ≤ m) :
    Assn.block a m ≤ Assn.block a k * Assn.gc := by
  have hsplit : m = k + (m - k) := by omega
  rw [hsplit, Assn.block_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_block _ _)

private theorem callPre_edges_sum_le_m {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {oldE newE : List ℕ}
    (hond : oldE.Nodup) (hoset : oldE.toFinset = inp.oldEdges)
    (hnnd : newE.Nodup) (hnset : newE.toFinset = inp.newEdges) :
    oldE.length + newE.length ≤ G.m := by
  rw [← List.toFinset_card_of_nodup hond, hoset, ← List.toFinset_card_of_nodup hnnd, hnset,
    ← Finset.card_union_of_disjoint hpre.disj_oldEdges_newEdges]
  have hsub : inp.oldEdges ∪ inp.newEdges ⊆ Finset.range G.m := by
    intro e he
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp he with h | h
    · exact hpre.oldEdges_lt_m e h
    · exact hpre.newEdges_lt_m e h
  exact (Finset.card_le_card hsub).trans (by simp)

/-! ### Part 1: `addStep2Build` (set `aU`, call `buildH`, clear `aU`) -/

wram_def addStep2Build (pFlagsSet pBuildH pFlagsClear : ℕ)
    (ep, n, m, aBlk, aNext, aU, aLocal, aTouched, uArr, uLen, hOld, hNew,
      hEdges, hCol, hEdgeMap, hAside) {
  t := pFlagsSet(aU, uArr, uLen)
  hM := pBuildH(ep, m, aBlk, aU, aLocal, aTouched, aNext, hOld, hNew,
    hEdges, hCol, hEdgeMap, hAside)
  t := pFlagsClear(aU, uArr, uLen)
  return hM
}

/-- Specification of `addStep2Build`: sets `aU` to `inp.U`, builds `H` via `buildH` with
capacity `G.m`, and clears `aU` back to `∅`. -/
def addStep2BuildSpec (w : ℕ) : Spec AddStep2Input where
  pre x args :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aLocal, x.env.aTouched, uArr, x.inp.U.length, hOld, hNew,
          hEdges, hCol, hEdgeMap, hAside] ∧
        x.env.G.IsValid ∧ CallPre x.env.G x.env.k x.st x.inp ∧
        x.oldE.toFinset = x.inp.oldEdges ∧ x.newE.toFinset = x.inp.newEdges ∧
        x.env.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      edgeStore x.env.ep x.env.G x.st.col *
      blocksAssn x.env.aBlk x.env.G.n x.st.blk *
      flagArray x.env.aU x.env.G.n ∅ *
      localNum x.env.aLocal x.env.aTouched x.env.G.n [] *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      Assn.block hEdges (2 * x.env.G.m) *
      Assn.block hCol x.env.G.m *
      Assn.block hEdgeMap x.env.G.m *
      Assn.vec hAside x.env.G.m []
  post x args r :=
    ⨆ (uArr : ℕ) (hOld : ℕ) (hNew : ℕ) (hEdges : ℕ) (hCol : ℕ) (hEdgeMap : ℕ) (hAside : ℕ)
      (touched : List ℕ) (aside : List ℕ) (osg : Option (Step2Graph x.env.G x.st x.inp)),
      ⌜args = [x.env.ep, x.env.G.n, x.env.G.m, x.env.aBlk, x.env.aNext,
          x.env.aU, x.env.aLocal, x.env.aTouched, uArr, x.inp.U.length, hOld, hNew,
          hEdges, hCol, hEdgeMap, hAside] ∧
        aside.Nodup ∧ aside.toFinset = setAsideEdges x.env.G x.st x.inp⌝ *
      edgeStore x.env.ep x.env.G x.st.col *
      blocksAssn x.env.aBlk x.env.G.n x.st.blk *
      flagArray x.env.aU x.env.G.n ∅ *
      localNum x.env.aLocal x.env.aTouched x.env.G.n touched *
      Assn.list uArr x.inp.U *
      edgeList x.env.aNext x.env.G.m hOld x.oldE *
      edgeList x.env.aNext x.env.G.m hNew x.newE *
      step2OutBuffers hEdges hCol hEdgeMap x.env.G.m r touched osg *
      Assn.vec hAside x.env.G.m aside

/-- Uniform per-unit cost constant for `addStep2Build`. -/
def step2BuildUnitCost (KSet KBld KClr : ℕ) : ℕ :=
  KSet + KBld + KClr + 60

theorem addStep2Build_meets {w : ℕ} {p : Program} {f pFlagsSet pBuildH pFlagsClear K1 K2 K3 : ℕ}
    (hp : p.procs[f]? = some (addStep2Build pFlagsSet pBuildH pFlagsClear))
    (hSet : Meets w p pFlagsSet ((flagsSetSpec w).withCost fun x _ => K1 * (x.2.2.length + 1)))
    (hBld : Meets w p pBuildH ((buildHSpec w).withCost fun x _ =>
      K2 * (x.oldE.length + x.newE.length + 1)))
    (hClr : Meets w p pFlagsClear ((flagsClearSpec w).withCost fun x _ => K3 * (x.2.2.length + 1))) :
    Meets w p f ((addStep2BuildSpec w).withCost fun x _ =>
      step2BuildUnitCost K1 K2 K3 * (x.inp.U.length + x.oldE.length + x.newE.length + 1)) := by
  have hraw : Meets w p f ((addStep2BuildSpec w).withCost fun x _ =>
      (K1 + K3) * (x.inp.U.length + 1) + K2 * (x.oldE.length + x.newE.length + 1) + 60) := by
    sep_enter x with hGvalid hpre holdFin hnewFin hn h1
    sep_apply edgeList_nodup x.env.aNext x.env.G.m hOld x.oldE
    sep_apply edgeList_nodup x.env.aNext x.env.G.m hNew x.newE
    have hU_lt : ∀ v ∈ x.inp.U, v < x.env.G.n := fun v hv => hpre.U_lt_n v hv
    have hsum_le : x.oldE.length + x.newE.length ≤ x.env.G.m :=
      callPre_edges_sum_le_m hpre h holdFin h_1 hnewFin
    sep_step from (x.env.G.n, (∅ : Finset ℕ), x.inp.U)
    simp only [Finset.empty_union]
    sep_step from (⟨x.env.G, x.env.k, x.st, x.inp, x.env.G.m, x.oldE, x.newE⟩ : BuildHInput)
    sep_step from (x.env.G.n, x.inp.U.toFinset, x.inp.U)
    simp only [sdiff_self]
    sep_run
  exact hraw.withCost_mono fun x _ => by unfold step2BuildUnitCost; nlinarith

/-! ### Part 2: `addStep2` (build `H`, run Theorem 3, copy proposed colors) -/

wram_def addStep2 (pBuild pLocalCount pStar pCopyProp : ℕ)
    (ep, n, m, k, aBlk, aNext, aU, aLocal, aTouched, uArr, uLen, hOld, hNew, hp) {
  hEdges := hp + 3
  hCol := hEdges + 2 * m
  hEdgeMap := hCol + m
  propCol := hEdgeMap + m
  hAside := propCol + m
  starHp := hAside + m + 1
  hM := pBuild(ep, n, m, aBlk, aNext, aU, aLocal, aTouched, uArr, uLen, hOld, hNew,
    hEdges, hCol, hEdgeMap, hAside)
  if 0 < hM {
    tCnt := pLocalCount(aTouched)
    hN := tCnt + 1
    hpNext := pStar(hEdges, hN, hM, 0, k, hCol, starHp)
    t := pCopyProp(starHp, propCol, hM)
    sLen := mem[starHp + hM]
    sArr := starHp + hM + 1
    mem[hp] := hM
    mem[hp + 1] := sArr
    mem[hp + 2] := sLen
    return hpNext
  } else {
    mem[hp] := 0
    mem[hp + 1] := 0
    mem[hp + 2] := 0
    return starHp
  }
}

private theorem step2OutBuffers_none_eq {G : Multigraph} {st : State} {inp : CallInput}
    (hEdges hCol hEdgeMap cap r : ℕ) (touched : List ℕ) :
    step2OutBuffers (G := G) (st := st) (inp := inp) hEdges hCol hEdgeMap cap r touched none =
      ⌜r = 0 ∧ starEdges G st inp = ∅ ∧ touched = []⌝ *
      Assn.block hEdges (2 * cap) *
      Assn.block hCol cap *
      Assn.block hEdgeMap cap := rfl

private theorem step2OutBuffers_some_eq {G : Multigraph} {st : State} {inp : CallInput}
    (hEdges hCol hEdgeMap cap r : ℕ) (touched : List ℕ) (sg : Step2Graph G st inp) :
    step2OutBuffers (G := G) (st := st) (inp := inp) hEdges hCol hEdgeMap cap r touched (some sg) =
      ⌜0 < r ∧ (starEdges G st inp).Nonempty ∧
        sg.r = 0 ∧ r = sg.H.m ∧ sg.H.n = touched.length + 1 ∧
        sg.toBlock = (fun v => touched.getD (v - 1) 0) ∧ sg.H.m ≤ cap⌝ *
      Assn.list hEdges (edgeCells sg.H.edges) *
      Assn.block (hEdges + 2 * sg.H.m) (2 * (cap - sg.H.m)) *
      Assn.list hCol ((List.range sg.H.m).map sg.initColor) *
      Assn.block (hCol + sg.H.m) (cap - sg.H.m) *
      Assn.list hEdgeMap sg.edgeList *
      Assn.block (hEdgeMap + sg.H.m) (cap - sg.H.m) := rfl

private theorem seq_split_eq (a : ℕ) (xs : List ℕ) :
    Assn.seq a xs = (a ↦ xs.length) * Assn.list (a + 1) xs := rfl

private theorem list_nil_of_one (a : ℕ) : (1 : Assn) ≤ Assn.list a [] := by
  simp [Assn.list_nil]

private theorem starSpace_pos (c' n m : ℕ) : 1 ≤ Star.starSpace c' n m := by
  unfold Star.starSpace Star.starScratchSpace Star.starSolverSpace; omega

private theorem step2_arith_bounds {w c' hp n m : ℕ}
    (hsp : hp + step2Space c' m ≤ 2 ^ w) (hsq : (n + m + 2) ^ 2 < 2 ^ w) :
    1 < 2 ^ w ∧ n < 2 ^ w ∧ 2 * m < 2 ^ w ∧
    4 + 6 * m ≤ 2 ^ w - hp ∧ hp + 4 + 6 * m < 2 ^ w := by
  have hsq' : (n + m + 2) * (n + m + 2) < 2 ^ w := by simpa [sq] using hsq
  have hsp_pos := starSpace_pos c' (2 * m + 1) m
  have hsp' : hp + (4 + 6 * m + Star.starSpace c' (2 * m + 1) m) ≤ 2 ^ w := hsp
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by omega, by omega⟩

private theorem step2_sg_bounds {w c' hp n m u old new sgN sgM : ℕ}
    (hsp : hp + step2Space c' m ≤ 2 ^ w) (hsq : (n + m + 2) ^ 2 < 2 ^ w)
    (hm_G : sgM ≤ m) (hm_sum : sgM ≤ old + new) (hn_le : sgN ≤ 1 + 2 * sgM)
    (K3 K4 : ℕ) :
    hp + 4 + 6 * m + Star.starSpace c' sgN sgM ≤ 2 ^ w ∧
    (sgM + 1) ^ 2 < 2 ^ w ∧ sgN < 2 ^ w ∧
    hp + 4 + 6 * m + Star.starSpace c' sgN sgM ≤ hp + step2Space c' m ∧
    K3 * (sgN + sgM + 1) ≤ 3 * K3 * (u + old + new + 1) + 2 * K3 ∧
    K4 * (sgM + 1) ≤ K4 * (u + old + new + 1) := by
  have hsq' : (n + m + 2) * (n + m + 2) < 2 ^ w := by simpa [sq] using hsq
  have hmono : Star.starSpace c' sgN sgM ≤ Star.starSpace c' (2 * m + 1) m :=
    starSpace_mono (by omega) hm_G
  have hsp' : hp + (4 + 6 * m + Star.starSpace c' (2 * m + 1) m) ≤ 2 ^ w := hsp
  refine ⟨by omega, by rw [sq]; nlinarith, by nlinarith, by unfold step2Space; omega,
    by nlinarith, by nlinarith⟩

/-- Uniform per-unit cost constant for `addStep2`. -/
def step2UnitCost (KBld KCnt KStar KCopy : ℕ) : ℕ :=
  KBld + KCnt + 5 * KStar + KCopy + 180

section Step2Proof

attribute [local irreducible] edgeStore blocksAssn flagArray localNum edgeList
  step2OutBuffers Star.starSpace step2Space

theorem addStep2_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program}
    {f pBuild pLocalCount pStar pCopyProp K1 K2 K3 K4 : ℕ}
    (hp_proc : p.procs[f]? = some (addStep2 pBuild pLocalCount pStar pCopyProp))
    (hBld : Meets w p pBuild ((addStep2BuildSpec w).withCost fun x _ =>
      K1 * (x.inp.U.length + x.oldE.length + x.newE.length + 1)))
    (hCnt : Meets w p pLocalCount (localCountSpec.withCost fun _ _ => K2))
    (hStar : Meets w p pStar ((Star.starSpec w c' T Df).withCost fun x _ =>
      K3 * (x.H.n + x.H.m + 1)))
    (hCopy : Meets w p pCopyProp ((copyProposedColorsSpec w).withCost fun pCol _ =>
      K4 * (pCol.length + 1))) :
    Meets w p f ((addStep2Spec w c' T Df).withCost fun x _ =>
      step2UnitCost K1 K2 K3 K4 * (x.inp.U.length + x.oldE.length + x.newE.length + 1)) := by
  have hraw : Meets w p f ((addStep2Spec w c' T Df).withCost fun x _ =>
      (K1 + 3 * K3 + K4) * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
        K2 + 2 * K3 + 180) := by
    sep_enter x with hGvalid hn1 hk1 hpre holdFin hnewFin hsp hsq
    obtain ⟨h1, hn_lt, h2m_lt, h46_le, hstarHp_lt⟩ := step2_arith_bounds hsp hsq
    sep_apply edgeList_nodup x.env.aNext x.env.G.m hOld x.oldE
    sep_apply edgeList_nodup x.env.aNext x.env.G.m hNew x.newE
    have hOldNd : x.oldE.Nodup := by assumption
    have hNewNd : x.newE.Nodup := by assumption
    sep_apply free_split_step2 (hp := hp) (m := x.env.G.m) (rem := 2 ^ w - hp) h46_le
    have hrem_eq : 2 ^ w - hp - (4 + 6 * x.env.G.m) = 2 ^ w - (hp + 4 + 6 * x.env.G.m) := by omega
    rw [hrem_eq]
    sep_step -- hEdges
    sep_step -- hCol
    sep_step -- hEdgeMap
    sep_step -- propCol
    sep_step -- hAside
    sep_step -- starHp
    have hhCol_eq : hCol = hp + 3 + 2 * x.env.G.m := by omega
    have hhEdgeMap_eq : hEdgeMap = hp + 3 + 3 * x.env.G.m := by omega
    have hpropCol_eq : propCol = hp + 3 + 4 * x.env.G.m := by omega
    have hhAside_eq : hAside = hp + 3 + 5 * x.env.G.m := by omega
    have hstarHp_eq : starHp = hp + 4 + 6 * x.env.G.m := by omega
    subst hhCol_eq hhEdgeMap_eq hpropCol_eq hhAside_eq hstarHp_eq
    sep_step from x
    have hAsideNd : aside.Nodup := by assumption
    have hAsideFin : aside.toFinset = setAsideEdges x.env.G x.st x.inp := by assumption
    sep_step
    · -- `0 < hM`: `osg` must be `some sg`
      cases osg with
      | none =>
        sep_apply step2OutBuffers_none_eq (G := x.env.G) (st := x.st) (inp := x.inp)
          (hp + 3) (hp + 3 + 2 * x.env.G.m) (hp + 3 + 3 * x.env.G.m) x.env.G.m hM touched
        have hM0 : hM = 0 := by assumption
        omega
      | some sg =>
        sep_apply step2OutBuffers_some_eq (G := x.env.G) (st := x.st) (inp := x.inp)
          (hp + 3) (hp + 3 + 2 * x.env.G.m) (hp + 3 + 3 * x.env.G.m) x.env.G.m hM touched sg
        have hsg_pos : 0 < hM := by assumption
        have hstar_ne : (starEdges x.env.G x.st x.inp).Nonempty := by assumption
        have hsg_r : sg.r = 0 := by assumption
        have hM_eq : hM = sg.H.m := by assumption
        have hsg_n : sg.H.n = touched.length + 1 := by assumption
        have hsg_tb : sg.toBlock = fun v => touched.getD (v - 1) 0 := by assumption
        have hsg_cap : sg.H.m ≤ x.env.G.m := by assumption
        sep_apply localNum_props (aLocal := x.env.aLocal) (aTouched := x.env.aTouched)
          (n := x.env.G.n) (touched := touched)
        have htNd : touched.Nodup := by assumption
        have htLt : ∀ b ∈ touched, b < x.env.G.n := by assumption
        have hsg_valid : sg.H.IsValid := sg.isValid hpre
        have hsg_colOff : sg.H.IsColoringOff x.env.k sg.initColor {sg.r} := sg.isColoringOff hpre
        have hsg_m_le_G : sg.H.m ≤ x.env.G.m := sg.m_le_G hpre
        have hsg_m_le_sum : sg.H.m ≤ x.oldE.length + x.newE.length := by
          have h1' := sg.m_le_sum
          rw [← holdFin, List.toFinset_card_of_nodup hOldNd,
            ← hnewFin, List.toFinset_card_of_nodup hNewNd] at h1'
          exact h1'
        obtain ⟨hstar_fit, hsq_sg, hsg_n_lt, hsp_le, hstar_cost, hcopy_cost⟩ :=
          step2_sg_bounds (u := x.inp.U.length) hsp hsq hsg_m_le_G hsg_m_le_sum sg.n_le K3 K4
        have hr_lt : sg.r < sg.H.n := sg.r_lt
        have hel_len : sg.edgeList.length = sg.H.m := sg.edges_length.symm
        sep_step from (x.env.aLocal, x.env.G.n, touched)
        sep_step -- hN := tCnt + 1
        sep_apply block_split_le (a := hp + 3 + 4 * x.env.G.m) hsg_m_le_G
        sep_step from (⟨sg.H, sg.r, x.env.k, sg.initColor⟩ : Star.StarInput)
        have hhp_lo : hp + 4 + 6 * x.env.G.m + sg.H.m + 2 ≤ hpNext := by assumption
        have hhp_hi : hpNext ≤ hp + 4 + 6 * x.env.G.m + Star.starSpace c' sg.H.n sg.H.m := by assumption
        have hstarAns : sg.H.IsStarAnswer x.env.k sg.r c'f sList.toFinset := by assumption
        have hsNd : sList.Nodup := by assumption
        have hLadm : ∀ N ∈ L, N.IsAdmissible := by assumption
        have hLlen : L.length ≤ 1 := by assumption
        have hLarc : arcTotal L ≤ 8 * sg.H.m := by assumption
        sep_apply (show Assn.block (hp + 3 + 4 * x.env.G.m) sg.H.m =
            Assn.block (hp + 3 + 4 * x.env.G.m) ((List.range sg.H.m).map c'f).length by simp)
        sep_step from ((List.range sg.H.m).map c'f)
        sep_apply seq_split_eq (hp + 4 + 6 * x.env.G.m + sg.H.m) sList
        have hsArr_lt : hp + 4 + 6 * x.env.G.m + sg.H.m + 1 < 2 ^ w := by omega
        sep_step -- sLen := mem[starHp + hM]
        sep_step -- sArr := starHp + hM + 1
        sep_step -- mem[hp] := hM
        sep_step -- mem[hp + 1] := sArr
        sep_step -- mem[hp + 2] := sLen
        let out : Step2Outcome x.env.G x.env.k x.st x.inp :=
          .star hstar_ne sg c'f sList.toFinset hstarAns
        have hProp : PropColData out sg.edgeList c'f := ⟨rfl, fun _ _ => rfl⟩
        have hS3 : Step3Data out touched sList aside ((List.range sg.edgeList.length).map c'f) := by
          rw [hel_len]
          exact step3Data_star hpre hstar_ne sg hstarAns hAsideFin htNd htLt hsNd
            hsg_r hsg_n hsg_tb
        have hhp_lo' : hp + 4 + 6 * x.env.G.m ≤ hpNext := by omega
        have hhp_hi' : hpNext ≤ hp + step2Space c' x.env.G.m := by omega
        have hLarc' : arcTotal L ≤ 8 * (x.oldE.length + x.newE.length) := by omega
        have hcre_star :
            (K1 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
             K2 + K3 * (sg.H.n + sg.H.m + 1) +
             K4 * (((List.range sg.H.m).map c'f).length + 1) + 109 : ℕ) ≤
            (K1 + 3 * K3 + K4) * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
              K2 + 2 * K3 + 180 := by
          simp only [List.length_map, List.length_range]
          have hexp : (K1 + 3 * K3 + K4) * (x.inp.U.length + x.oldE.length + x.newE.length + 1) =
              K1 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
              3 * K3 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
              K4 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) := by ring
          omega
        sep_step -- return hpNext
        sep_exists uArr, hOld, hNew, hp, (hp + 4 + 6 * x.env.G.m + sg.H.m + 1),
          sg.edgeList, c'f, touched, sList, aside, out, L
        refine Assn.NoDebt.mul (Assn.noDebt_credits ?_) ?_
        · omega
        · exact (Assn.noDebt_block _ _).mul ((Assn.noDebt_block _ _).mul
            ((Assn.noDebt_block _ _).mul ((Assn.noDebt_list _ _).mul
              ((Assn.noDebt_list _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                (Assn.noDebt_list _ _))))))
    · -- `hM = 0`: `osg` must be `none`
      cases osg with
      | some sg =>
        sep_apply step2OutBuffers_some_eq (G := x.env.G) (st := x.st) (inp := x.inp)
          (hp + 3) (hp + 3 + 2 * x.env.G.m) (hp + 3 + 3 * x.env.G.m) x.env.G.m hM touched sg
        have hsg_pos : 0 < hM := by assumption
        omega
      | none =>
        sep_apply step2OutBuffers_none_eq (G := x.env.G) (st := x.st) (inp := x.inp)
          (hp + 3) (hp + 3 + 2 * x.env.G.m) (hp + 3 + 3 * x.env.G.m) x.env.G.m hM touched
        have hM0 : hM = 0 := by assumption
        have hnoStar : starEdges x.env.G x.st x.inp = ∅ := by assumption
        sep_step -- mem[hp] := 0
        sep_step -- mem[hp + 1] := 0
        sep_step -- mem[hp + 2] := 0
        let out : Step2Outcome x.env.G x.env.k x.st x.inp := .noStar hnoStar
        have hProp : PropColData out [] (fun _ => 0) := rfl
        have hS3 : Step3Data out [] [] aside ((List.range ([] : List ℕ).length).map fun _ => 0) :=
          step3Data_noStar hnoStar hAsideFin
        have hhp_hi' : hp + 4 + 6 * x.env.G.m ≤ hp + step2Space c' x.env.G.m := by
          unfold step2Space; omega
        have hcre_none :
            K1 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) + 100 ≤
            (K1 + 3 * K3 + K4) * (x.inp.U.length + x.oldE.length + x.newE.length + 1) +
              K2 + 2 * K3 + 180 := by
          have h1 : K1 * (x.inp.U.length + x.oldE.length + x.newE.length + 1) ≤
              (K1 + 3 * K3 + K4) * (x.inp.U.length + x.oldE.length + x.newE.length + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        sep_step -- return starHp
        sep_exists uArr, hOld, hNew, hp, 0, ([] : List ℕ), (fun _ => 0),
          ([] : List ℕ), ([] : List ℕ), aside, out, ([] : List Network)
        simp only [List.length_nil, List.range_zero, List.map_nil, Assn.list_nil,
          flowCost, List.sum_nil, Nat.mul_zero, Nat.cast_zero, neg_zero, mul_one]
        sep_entail
        · refine Assn.NoDebt.mul (Assn.noDebt_credits ?_) ?_
          · omega
          · exact (Assn.noDebt_block _ _).mul ((Assn.noDebt_block _ _).mul
              ((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)))
        · simp
        · simp [arcTotal]
  exact hraw.withCost_mono fun x _ => by unfold step2UnitCost; nlinarith

end Step2Proof

/-! ### Module bundling Step 2 procedures -/

/-- `WordRAM.Module` holding Step 2's procedures (`add_step2Build` and `add_step2`).
Expects `flagsMod`, `buildHMod`, `reverseHMod`, and `"starInsert"` to be linked alongside it. -/
def step2Mod : Module String :=
  ⟨[("add_step2Build", fun idx =>
      addStep2Build (idx "flagsSet") (idx "buildH") (idx "flagsClear")),
    ("add_step2", fun idx =>
      addStep2 (idx "add_step2Build") (idx "localCount") (idx "starInsert")
        (idx "copyProposedColors"))]⟩

theorem step2Mod_noRand : step2Mod.NoRand := by wram_no_rand

theorem step2Mod_meets {w c' : ℕ} {T : Network → ℕ} {Df : ℕ} {p : Program} {idx : String → ℕ}
    {KSet KBld KClr KCnt KStar KCopy : ℕ}
    (hp : step2Mod.Placed p idx)
    (hSet : Meets w p (idx "flagsSet") ((flagsSetSpec w).withCost fun x _ => KSet * (x.2.2.length + 1)))
    (hBld : Meets w p (idx "buildH") ((buildHSpec w).withCost fun x _ =>
      KBld * (x.oldE.length + x.newE.length + 1)))
    (hClr : Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ => KClr * (x.2.2.length + 1)))
    (hCnt : Meets w p (idx "localCount") (localCountSpec.withCost fun _ _ => KCnt))
    (hStar : Meets w p (idx "starInsert") ((Star.starSpec w c' T Df).withCost fun x _ =>
      KStar * (x.H.n + x.H.m + 1)))
    (hCopy : Meets w p (idx "copyProposedColors") ((copyProposedColorsSpec w).withCost fun pCol _ =>
      KCopy * (pCol.length + 1))) :
    Meets w p (idx "add_step2") ((addStep2Spec w c' T Df).withCost fun x _ =>
      step2UnitCost (step2BuildUnitCost KSet KBld KClr) KCnt KStar KCopy *
        (x.inp.U.length + x.oldE.length + x.newE.length + 1)) := by
  have hB := addStep2Build_meets
    (hp.get (n := "add_step2Build")
      (b := fun idx => addStep2Build (idx "flagsSet") (idx "buildH") (idx "flagsClear"))
      (by simp [step2Mod]))
    hSet hBld hClr
  exact addStep2_meets
    (hp.get (n := "add_step2")
      (b := fun idx => addStep2 (idx "add_step2Build") (idx "localCount") (idx "starInsert")
        (idx "copyProposedColors"))
      (by simp [step2Mod]))
    hB hCnt hStar hCopy

end Arboricity.Add
