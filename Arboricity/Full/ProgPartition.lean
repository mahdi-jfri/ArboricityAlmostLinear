module

public import Arboricity.Full.ProgPartitionPeeled
public import Arboricity.Full.ProgPartitionMain
public import Arboricity.Full.ProgTrivial
public import Arboricity.Choose.ProgReduce
public import Arboricity.Choose.ProgAdjustLoop
public import Arboricity.Choose.ProgGreedyCover

/-!
# Theorem 2: full procedure (`partitionProc`) and conditional assembly

This file assembles the complete procedure of **Theorem 2** (Section 6.1–6.3) meeting
`partitionSpec` (`Arboricity/Full/ProgSpec.lean`), and composes it with
`partitionStatement_of_partitionSpec` (`Arboricity/Full/ProgPartitionMain.lean`) to obtain
`PartitionStatement` (`Arboricity/Statement/Main.lean`) from any deterministic implementations of
Theorem 4 (`Add.addSpec`) and Theorem 5 (`Choose.reduceDensitySpec`) with uniform (word-size
independent) cost constants:

* `partitionProc`: branches on `k < m` (Lemma 6.1).
  - If `k ≥ m`, writes `1 :: [1, …, m]` via `trivialColorAlloc` (`Arboricity/Full/ProgTrivial.lean`)
    with no flow calls in `O(1 + m)` time.
  - If `k < m`, runs queue-based peeling (`peelGraph`, `Arboricity/Full/ProgPeel.lean`) followed
    by `partitionPeeled` (`Arboricity/Full/ProgPartitionPeeled.lean`), which compacts `G'`, runs
    Algorithm 4 (`partitionRounds`, `Arboricity/Full/ProgRounds.lean`) if `V'` is nonempty, and
    either extends the coloring via `extendPeelColoring` or maps the violating set back to `G`.
* `partitionProc_meets`: proves `partitionProc` meets `partitionSpec` with flow arc constant
  `388 * C₄` and non-flow work constant `partitionWorkConst C₄' C₅` (independent of `w`, `c'`, `Q`,
  `T`, `Df`), requiring only `1 ≤ c'` (discharged by `SolvesMinCostFlow.one_le_const`).
* `partitionCoreMods` and `partitionCoreMods_meets`: bundles all Section 6 modules (I/O, Lemma 6.1,
  compaction, Algorithm 4, and `partitionProc`) and discharges every internal call via `Placed`.
* `theorem_2_of_add_and_reduce`: links `partitionEntryMod`, `partitionCoreMods`, and any
  deterministic modules meeting `addSpec` and `reduceDensitySpec` with `linkWithFlowSolver` to
  yield `PartitionStatement`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.list a l) := ⟨Assn.noDebt_list a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩
local instance {a : ℕ} {l : List ℕ} : Affine (Assn.seq a l) := ⟨Assn.noDebt_seq a l⟩

/-! ### Top-level Theorem 2 procedure (`partitionProc`) -/

/-- **Theorem 2 procedure** (Section 6.2):
* If `k < m`, reserves `m + 2` words at `h` for the output, peels vertices of degree `≤ k` via
  `peelFn` (`peelGraph`), and runs `peeledFn` (`partitionPeeled`).
* If `k ≥ m`, writes the trivial coloring `1 :: [1, …, m]` at `h` via `trivFn`
  (`trivialColorAlloc`). -/
wram_def partitionProc (trivFn peelFn peeledFn : ℕ) (e, n, m, k, h) {
  if k < m {
    h1 := h + (m + 2)
    h2 := peelFn(e, n, m, k, h1)
    hEnd := peeledFn(n, m, k, h, h1, h2)
    return hEnd
  } else {
    mem[h] := m + 1
    mem[h + 1] := 1
    hEnd := trivFn(m, h + 2)
    return hEnd
  }
}

theorem partitionProc_noRand (trivFn peelFn peeledFn : ℕ) :
    (partitionProc trivFn peelFn peeledFn).NoRand := by
  simp [partitionProc, Stmt.NoRand]

/-- Constant factor for the non-flow work of `partitionProc` (independent of `w`, `c'`, `Q`, `T`,
and `Df`). -/
def partitionWorkConst (C₄' C₅ : ℕ) : ℕ :=
  partitionPeeledWorkConst C₄' C₅ + 450

private theorem free_split_two {h w : ℕ} (hle : h + 2 ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      (h ↦ 0) * (h + 1 ↦ 0) * Assn.free (h + 2) (2 ^ w - (h + 2)) := by
  have hsub : 2 ^ w - h = 2 + (2 ^ w - (h + 2)) := by omega
  rw [hsub, Assn.free_add, show (2 : ℕ) = 1 + 1 from rfl]
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]

private theorem free_split_buf {h len w : ℕ} (hle : h + len ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      Assn.list h (List.replicate len 0) * Assn.free (h + len) (2 ^ w - (h + len)) := by
  have hsub : 2 ^ w - h = len + (2 ^ w - (h + len)) := by omega
  rw [hsub, Assn.free_add]

private theorem seq_cons_triv (h m : ℕ) :
    (h ↦ m + 1) * (h + 1 ↦ 1) * Assn.list (h + 2) ((List.range m).map (fun j => j + 1)) =
      Assn.seq h (1 :: (List.range m).map (fun j => j + 1)) := by
  rw [Assn.seq, List.length_cons, List.length_map, List.length_range, Assn.list_cons,
    show h + 1 + 1 = h + 2 by omega, mul_assoc]

private theorem m_le_m_lg_sq' (m k : ℕ) : m ≤ m * lg k * lg m ^ 2 := by
  have h1 := lg_pos k; have h2 := lg_pos m
  calc m = m * 1 * (1 * 1) := by ring
    _ ≤ m * lg k * (lg m * lg m) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) (Nat.mul_le_mul h2 h2)
    _ = m * lg k * lg m ^ 2 := by ring

private theorem partition_cost_peel {C₄' C₅ n m k : ℕ} :
    (230 * n + 420 * m + 350) +
      partitionPeeledWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) + 50 ≤
      partitionWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  have hm := m_le_m_lg_sq' m k
  have h450 : (230 * n + 420 * m + 350) + 50 ≤ 450 * (n + m * lg k * lg m ^ 2 + 1) := by omega
  unfold partitionWorkConst
  rw [Nat.add_mul]
  omega

private theorem partition_cost_triv {C₄' C₅ n m k : ℕ} :
    (16 * m + 12) + 50 ≤ partitionWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  have hm := m_le_m_lg_sq' m k
  have h450 : 450 ≤ partitionWorkConst C₄' C₅ := by unfold partitionWorkConst; omega
  have h1 : (16 * m + 12) + 50 ≤ 450 * (n + m * lg k * lg m ^ 2 + 1) := by omega
  exact le_trans h1 (Nat.mul_le_mul_right _ h450)

/-- **Theorem 2 (`partitionProc`)** meets `partitionSpec` with arc constant `388 * C₄` and
non-flow work constant `partitionWorkConst C₄' C₅`, whenever `1 ≤ c'`. -/
theorem partitionProc_meets {w c' Df C₄ C₄' C₅ : ℕ} {p : Program} {T : Network → ℕ}
    {f trivFn peelFn peeledFn : ℕ}
    (_hc' : 1 ≤ c')
    (hp : p.procs[f]? = some (partitionProc trivFn peelFn peeledFn))
    (hTriv : Meets w p trivFn ((trivialColorAllocSpec w).withCost fun x _ => 16 * x.1.m + 12))
    (hPeel : Meets w p peelFn ((peelGraphSpec w).withCost fun x _ =>
      230 * x.1.n + 420 * x.1.m + 350))
    (hPeeled : Meets w p peeledFn ((partitionPeeledSpec w c' T Df C₄).withCost fun x _ =>
      partitionPeeledWorkConst C₄' C₅ * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1))) :
    Meets w p f ((partitionSpec w c' T Df (388 * C₄)).withCost fun x _ =>
      partitionWorkConst C₄' C₅ * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1)) := by
  sep_enter ⟨G, k⟩ with hG hk hSpace hWord
  have hEmptySp : (G.m + 2) + (7 * G.n + 8 * G.m + 6) + 2 * G.n + G.m + 1 ≤
      partitionSpace c' G.n G.m := partitionSpace_ge_peeled_empty
  have h2_lt : 2 < 2 ^ w := by
    have : 4 ≤ (G.n + G.m + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ G.n + G.m + 2) 2
    omega
  have h1_lt : 1 < 2 ^ w := by omega
  sep_step
  · -- Branch `k < G.m`: Lemma 6.1(2) peeling + `partitionPeeled`
    have hkm : k < G.m := by omega
    have hk1_lt : k + 1 < 2 ^ w := by omega
    have hbuf_le : h + (G.m + 2) ≤ 2 ^ w := by omega
    have hpeel_lt : h + (G.m + 2) + (7 * G.n + 8 * G.m + 6) < 2 ^ w := by omega
    have hCostP := partition_cost_peel (C₄' := C₄') (C₅ := C₅) (n := G.n) (m := G.m) (k := k)
    sep_apply free_split_buf (h := h) (len := G.m + 2) (w := w) hbuf_le
    sep_step
    have hh1_eq : h1 = h + (G.m + 2) := by omega
    subst hh1_eq
    sep_step from (G, k) with hV_sub hSubl hdeg hne
    sep_step from (⟨G, k⟩ : PartitionInput) with hv_lo hv_hi hans hLadm hLarcs
    sep_step
    sep_exists e, h, out, L
  · -- Branch `¬ (k < G.m)`: Lemma 6.1(1) trivial coloring
    have hmk : G.m ≤ k := by omega
    have h2_le : h + 2 ≤ 2 ^ w := by omega
    have htriv_lt : h + 2 + G.m < 2 ^ w := by omega
    have hCostT := partition_cost_triv (C₄' := C₄') (C₅ := C₅) (n := G.n) (m := G.m) (k := k)
    sep_apply free_split_two (h := h) (w := w) h2_le
    sep_step; sep_step
    sep_step from (G, k) with hcol
    have hans : G.IsPartitionAnswer k (1 :: (List.range G.m).map (fun j => j + 1)) :=
      Or.inl ⟨fun j => j + 1, hcol, rfl⟩
    sep_apply seq_cons_triv h G.m
    sep_step
    sep_exists e, h, (1 :: (List.range G.m).map (fun j => j + 1)), ([] : List Network)
    · simp
    · simp

/-! ### Module bundle and uniform module-level specification -/

/-- Module containing Theorem 2's top-level procedure `"partition"`. -/
def partitionMod : Module String := ⟨[
  ("partition", fun idx =>
    partitionProc (idx "trivialColorAlloc") (idx "peelGraph") (idx "partitionPeeled"))
]⟩

theorem partitionMod_noRand : partitionMod.NoRand := by
  unfold partitionMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun idx => partitionProc_noRand _ _ _

/-- All deterministic Section 6 modules required for Theorem 2 (everything except the external
callees `"addVerts"` of Theorem 4 and `"reduceDensity"` of Theorem 5). -/
def partitionCoreMods : List (Module String) :=
  [ioMod, trivialMod, incidenceMod, peelStepMod, peelMod, peelExtendMod,
   partitionCompactMod, partitionPeeledMod, partitionMod] ++ allRoundsMods

theorem partitionCoreMods_noRand : ∀ m ∈ partitionCoreMods, m.NoRand := by
  intro m hm
  unfold partitionCoreMods at hm
  rcases List.mem_append.mp hm with hm1 | hm2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ioMod_noRand
    · exact trivialMod_noRand
    · exact incidenceMod_noRand
    · exact peelStepMod_noRand
    · exact peelMod_noRand
    · exact peelExtendMod_noRand
    · exact partitionCompactMod_noRand
    · exact partitionPeeledMod_noRand
    · exact partitionMod_noRand
  · exact allRoundsMods_noRand m hm2

/-- All procedure names in `partitionEntryMod :: partitionCoreMods` are pairwise distinct and
none equals `"flowRunner"`. -/
theorem partitionEntry_core_linkNames_nodup :
    (linkNames (partitionEntryMod :: partitionCoreMods)).Nodup ∧
      "flowRunner" ∉ linkNames (partitionEntryMod :: partitionCoreMods) := by
  decide

/-- Every procedure in `partitionCoreMods` composed cleanly: given any program `p` in which
`partitionCoreMods` is placed under `idx`, together with uniform `Meets` proofs for `"addVerts"`
(Theorem 4) and `"reduceDensity"` (Theorem 5), `"partition"` meets `partitionSpec` with arc
constant `388 * C₄` and non-flow work constant `partitionWorkConst C₄' C₅`. -/
theorem partitionCoreMods_meets {w c' Df C₄ C₄' C₅ : ℕ} {p : Program} {T : Network → ℕ}
    {idx : String → ℕ} (hc' : 1 ≤ c')
    (hPlaced : ∀ m ∈ partitionCoreMods, m.Placed p idx)
    (hAdd : Meets w p (idx "addVerts") ((Add.addSpec w c' T Df C₄).withCost fun x _ =>
      addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length))
    (hRed : Meets w p (idx "reduceDensity") ((Choose.reduceDensitySpec w).withCost fun x _ =>
      reduceWorkBound C₅ x.G.n x.G.m x.k)) :
    Meets w p (idx "partition") ((partitionSpec w c' T Df (388 * C₄)).withCost fun x _ =>
      partitionWorkConst C₄' C₅ * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1)) := by
  have hpTriv := hPlaced trivialMod (by simp [partitionCoreMods])
  have hpInc := hPlaced incidenceMod (by simp [partitionCoreMods])
  have hpPStep := hPlaced peelStepMod (by simp [partitionCoreMods])
  have hpPeel := hPlaced peelMod (by simp [partitionCoreMods])
  have hpPExt := hPlaced peelExtendMod (by simp [partitionCoreMods])
  have hpComp := hPlaced partitionCompactMod (by simp [partitionCoreMods])
  have hpPeeled := hPlaced partitionPeeledMod (by simp [partitionCoreMods])
  have hpPart := hPlaced partitionMod (by simp [partitionCoreMods])
  have hpS3H := hPlaced roundStep3HelpersMod (by simp [partitionCoreMods, allRoundsMods])
  have hpS3P := hPlaced roundStep3PrepMod (by simp [partitionCoreMods, allRoundsMods])
  have hpS3R := hPlaced roundStep3RunMod (by simp [partitionCoreMods, allRoundsMods])
  have hpOne := hPlaced roundOneMod (by simp [partitionCoreMods, allRoundsMods])
  have hpRnd := hPlaced roundsMod (by simp [partitionCoreMods, allRoundsMods])
  -- Lemma 6.1(1)
  have hTriv := trivialColorAlloc_meets (w := w) (hpTriv.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  -- Lemma 6.1(2a): CSR + queue peeling
  have hDeg := computeDegrees_meets (w := w) (hpInc.get (List.mem_cons_self ..))
  have hOff := buildIncOffsets_meets (w := w) (hpInc.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hFill := fillIncidence_meets (w := w)
    (hpInc.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hCSR := peelBuildCSR_meets
    (hpPeel.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    hDeg hOff hFill
  have hInit := initPeelQueue_meets (w := w) (hpPStep.get (List.mem_cons_self ..))
  have hScan := peelScanVertex_meets (w := w) (hpPStep.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hStep := peelLoopStep_meets (hpPeel.get (List.mem_cons_self ..)) hScan
  have hLoop := peelLoop_meets (hpPeel.get (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hStep
  have hExt := extractInduced_meets (w := w)
    (hpPStep.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hPeel := peelGraph_meets
    (hpPeel.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    hCSR hInit hLoop hExt
  -- Lemma 6.1(2b): coloring extension
  have hLiftP := liftPeelColoring_meets (w := w) (hpPExt.get (List.mem_cons_self ..))
  have hRest1 := restoreOneEntry_meets (w := w) (hpPExt.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hRest := restorePeelRecord_meets
    (hpPExt.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hRest1
  have hExtend := extendPeelColoring_meets
    (hpPExt.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    hLiftP hRest
  -- Algorithm 4 (rounds)
  have hMark := markFlags_meets (w := w) (hpS3H.get (List.mem_cons_self ..))
  have hDiff := buildDiff_meets (w := w) (hpS3H.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hScanS := scanSubgraph_meets (w := w)
    (hpS3H.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hLiftS := liftColoringProg_meets (w := w)
    (hpS3H.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have hPrep := step3Prep_meets (hpS3P.get (List.mem_cons_self ..)) hMark hDiff hScanS
  have hRun3 := step3Run_meets (hpS3R.get (List.mem_cons_self ..)) hPrep hAdd hLiftS
  have hHasZ := hasZero_meets (w := w) (hpOne.get (List.mem_cons_self ..))
  have hOne := oneRound_meets (hpOne.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    hAdd hHasZ hRed hRun3
  have hInitR := initRange_meets (w := w) (hpRnd.get (List.mem_cons_self ..))
  have hZeroA := zeroArray_meets (w := w) (hpRnd.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hCopyL := copyList_meets (w := w)
    (hpRnd.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hRounds := partitionRounds_meets
    (hpRnd.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    hInitR hZeroA hOne hCopyL
  -- Compaction and answer writers
  have hMapC := buildCompactMaps_meets (w := w) (hpComp.get (List.mem_cons_self ..))
  have hRelC := relabelCompactEdges_meets (w := w)
    (hpComp.get (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hMapV := mapBackCompactViolating_meets (w := w)
    (hpComp.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hComp := peelCompactProc_meets
    (hpComp.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    hMapC hRelC
  have hWriteC := writeColoringAnswer_meets
    (hpComp.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) hCopyL
  have hWriteV := writeViolatingAnswer_meets
    (hpComp.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))) hMapV
  -- Post-peeling continuation and top-level dispatch
  have hPeeled := partitionPeeled_meets hc' (hpPeeled.get (List.mem_cons_self ..))
    hComp hRounds hExtend hWriteC hWriteV
  exact partitionProc_meets hc' (hpPart.get (List.mem_cons_self ..)) hTriv hPeel hPeeled

/-! ### Conditional Theorem 2 (`PartitionStatement`) from Theorem 4 and Theorem 5 -/

/-- **Theorem 2 (`PartitionStatement`) from Theorem 4 and Theorem 5**: given deterministic modules
`addAndReduceMods` whose `"addVerts"` procedure meets `Add.addSpec` with uniform constants `(C₄, C₄')`
and whose `"reduceDensity"` procedure meets `Choose.reduceDensitySpec` with uniform constant `C₅`
when linked with `partitionEntryMod`, `partitionCoreMods`, and any flow solver `Q`, linking via
`linkWithFlowSolver` proves `PartitionStatement`. -/
theorem theorem_2_of_add_and_reduce
    (addAndReduceMods : List (Module String))
    (hnd : (linkNames (partitionEntryMod :: (partitionCoreMods ++ addAndReduceMods))).Nodup)
    (hnoRand : ∀ m ∈ addAndReduceMods, m.NoRand)
    (C₄ C₄' C₅ : ℕ)
    (hAdd : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let mods := partitionEntryMod :: (partitionCoreMods ++ addAndReduceMods)
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "addVerts")
          ((Add.addSpec w c' T (flowDebtFactor Q) C₄).withCost fun x _ =>
            addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length))
    (hRed : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let mods := partitionEntryMod :: (partitionCoreMods ++ addAndReduceMods)
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "reduceDensity")
          ((Choose.reduceDensitySpec w).withCost fun x _ =>
            reduceWorkBound C₅ x.G.n x.G.m x.k)) :
    PartitionStatement := by
  refine partitionStatement_of_partitionSpec (partitionCoreMods ++ addAndReduceMods) hnd ?_
    (by simp [partitionCoreMods]) (388 * C₄) (partitionWorkConst C₄' C₅) ?_
  · intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact partitionCoreMods_noRand m h1
    · exact hnoRand m h2
  · intro Q c' T hdet hQ
    dsimp only
    intro w
    let mods := partitionEntryMod :: (partitionCoreMods ++ addAndReduceMods)
    have hPlaced : ∀ m ∈ partitionCoreMods,
        m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) := fun m hm =>
      linkWithFlowSolver_placed hnd (List.mem_cons_of_mem _ (List.mem_append_left _ hm)) Q
    exact partitionCoreMods_meets (SolvesMinCostFlow.one_le_const hQ) hPlaced
      (hAdd Q c' T hdet hQ w) (hRed Q c' T hdet hQ w)

/-! ### Discharging Theorem 5 (`ReduceDensity`) — Theorem 2 modulo Theorem 4 only -/

/-- All deterministic modules implementing Algorithm 1 (`ReduceDensity`, Theorem 5), including
Algorithm 3 (`AdjustWeights`) and Algorithm 2 (`Choose`, Theorem 6). -/
def reduceDensityFullMods : List (Module String) :=
  [Choose.reduceDensityMod, Choose.adjustWeightsMod, Choose.formHMod,
   Choose.reduceInitDegMod, Choose.reduceRootMod] ++ Choose.chooseFullMods

private theorem adjMod_noRand_part : adjMod.NoRand := by
  unfold adjMod; wram_no_rand

private theorem arrayMod_noRand_part : arrayMod.NoRand := by
  unfold arrayMod; wram_no_rand

theorem reduceDensityFullMods_noRand : ∀ m ∈ reduceDensityFullMods, m.NoRand := by
  intro m hm
  unfold reduceDensityFullMods Choose.chooseFullMods at hm
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Choose.reduceDensityMod_noRand
  · exact Choose.adjustWeightsMod_noRand
  · exact Choose.formHMod_noRand
  · exact Choose.reduceInitDegMod_noRand
  · exact Choose.reduceRootMod_noRand
  · exact Choose.chooseMod_noRand
  · exact Choose.greedyCoverMod_noRand
  · exact Choose.greedyMod_noRand
  · exact Choose.groupsMod_noRand
  · exact Choose.dfsMod_noRand
  · exact Choose.colorAdjMod_noRand
  · exact adjMod_noRand_part
  · exact arrayMod_noRand_part

/-- All procedure names in `partitionEntryMod :: (partitionCoreMods ++ reduceDensityFullMods)`
are pairwise distinct and none equals `"flowRunner"`. -/
theorem partitionEntry_core_reduce_linkNames_nodup :
    (linkNames (partitionEntryMod :: (partitionCoreMods ++ reduceDensityFullMods))).Nodup ∧
      "flowRunner" ∉ linkNames (partitionEntryMod :: (partitionCoreMods ++ reduceDensityFullMods)) := by
  decide

private theorem reduceDensitySpec_vacuous {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    (hp : p.procs[f]? = some body) (hw : ¬ 1 < 2 ^ w) :
    Meets w p f ((Choose.reduceDensitySpec w).withCost fun x _ =>
      reduceWorkBound 7270 x.G.n x.G.m x.k) := by
  sep_enter x
  omega

/-- Placing `reduceDensityFullMods` discharges `"reduceDensity"` (`Choose.reduceDensitySpec`)
for every word size `w` with explicit uniform cost constant `7270`. -/
theorem reduceDensityFullMods_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hPlaced : ∀ m ∈ reduceDensityFullMods, m.Placed p idx) :
    Meets w p (idx "reduceDensity") ((Choose.reduceDensitySpec w).withCost fun x _ =>
      reduceWorkBound 7270 x.G.n x.G.m x.k) := by
  by_cases hw : 1 < 2 ^ w
  · have hmRed := hPlaced Choose.reduceDensityMod (by simp [reduceDensityFullMods])
    have hmAdj := hPlaced Choose.adjustWeightsMod (by simp [reduceDensityFullMods])
    have hmForm := hPlaced Choose.formHMod (by simp [reduceDensityFullMods])
    have hmDeg := hPlaced Choose.reduceInitDegMod (by simp [reduceDensityFullMods])
    have hmRoot := hPlaced Choose.reduceRootMod (by simp [reduceDensityFullMods])
    have hmCh := hPlaced Choose.chooseMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmCov := hPlaced Choose.greedyCoverMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmGre := hPlaced Choose.greedyMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmGrp := hPlaced Choose.groupsMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmDfs := hPlaced Choose.dfsMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmCA := hPlaced Choose.colorAdjMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmAdjM := hPlaced adjMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hmArrM := hPlaced arrayMod (by simp [reduceDensityFullMods, Choose.chooseFullMods])
    have hAdjust := (Choose.adjustWeightsMod_meets (w := w) hmAdj).2
    have hChoose := (Choose.chooseMod_meets_complete hw hmCh hmCov hmGre hmGrp hmDfs hmCA hmAdjM hmArrM).1
    exact (Choose.reduceDensityMod_meets hw hmRed hmForm hmCA hmDeg hmRoot hmAdjM hmArrM
      hAdjust hChoose).withCost_mono fun x _ => by
        unfold Choose.reduceDensityModCost reduceWorkBound
        omega
  · have hmRed := hPlaced Choose.reduceDensityMod (by simp [reduceDensityFullMods])
    exact reduceDensitySpec_vacuous
      (hmRed.get (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hw

/-- **Theorem 2 (`PartitionStatement`) modulo Theorem 4 (`addSpec`) only**: given deterministic
modules `addMods` whose `"addVerts"` procedure meets `Add.addSpec` with uniform constants
`(C₄, C₄')` when linked with `partitionEntryMod`, `partitionCoreMods`, `reduceDensityFullMods`,
and any flow solver `Q`, linking via `linkWithFlowSolver` proves `PartitionStatement`. -/
theorem theorem_2_of_add
    (addMods : List (Module String))
    (hnd : (linkNames (partitionEntryMod ::
      (partitionCoreMods ++ (reduceDensityFullMods ++ addMods)))).Nodup)
    (hnoRand : ∀ m ∈ addMods, m.NoRand)
    (C₄ C₄' : ℕ)
    (hAdd : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let mods := partitionEntryMod :: (partitionCoreMods ++ (reduceDensityFullMods ++ addMods))
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "addVerts")
          ((Add.addSpec w c' T (flowDebtFactor Q) C₄).withCost fun x _ =>
            addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length)) :
    PartitionStatement := by
  refine theorem_2_of_add_and_reduce (reduceDensityFullMods ++ addMods) hnd ?_ C₄ C₄' 7270 hAdd ?_
  · intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact reduceDensityFullMods_noRand m h1
    · exact hnoRand m h2
  · intro Q c' T _ _
    dsimp only
    intro w
    let mods := partitionEntryMod :: (partitionCoreMods ++ (reduceDensityFullMods ++ addMods))
    have hPlaced : ∀ m ∈ reduceDensityFullMods,
        m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) := fun m hm =>
      linkWithFlowSolver_placed hnd
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hm))) Q
    exact reduceDensityFullMods_meets hPlaced

end Arboricity.Full
