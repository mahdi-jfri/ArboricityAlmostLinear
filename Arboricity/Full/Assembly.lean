module

public import Arboricity.Full.ProgPartition
public import Arboricity.Full.ProgMainThm1
public import Arboricity.Add.ProgTheorem4
public import Arboricity.Star.ProgMain
public import WordRAM.Std.Bfs

/-!
# Final assembly of Theorems 1 and 2

This file connects the Theorem 1 driver (`Arboricity/Full/ProgMainThm1.lean`), Theorem 2's
Section 6 and Theorem 5 modules (`Arboricity/Full/ProgPartition.lean`), Theorem 4
(`Arboricity/Add/ProgTheorem4.lean`), and Theorem 3 (`Arboricity/Star/ProgMain.lean`), producing
unconditional proofs of **Theorem 1** (`ArboricityStatement`) and **Theorem 2**
(`PartitionStatement`):

* `arboricityEntryMod`: concrete `String`-named instance of `arboricityCoreMod` using fresh
  `"arboricity_*"` procedure names and calling `"partition"` from `partitionCoreMods`.
* `theorem_1_of_add`: proves **Theorem 1** (`ArboricityStatement`) from the same hypotheses as
  `theorem_2_of_add` (`Arboricity/Full/ProgPartition.lean`), discharging `partitionSpec` with
  `partitionCoreMods_meets` and `reduceDensityFullMods_meets`.
* `theorem_1_of_add_placed` and `theorem_2_of_add_placed`: accept a single `Module.Placed`-polymorphic
  Theorem 4 correctness proof `hAdd` over `addCoreMods` (taking `adjMod.Placed`, `arrayMod.Placed`
  from `reduceDensityFullMods`, and `solveNetSpec` from `solveNetMod`), discharging `1 < 2 ^ w`,
  `1 ≤ c'`, `adjMod`/`arrayMod` placement, and `linkWithFlowSolver_solveNet_meets` automatically.
* `addCoreMods_meets_placed`: Theorem 4 linked with Theorem 3 (`Add.addCoreMods`,
  `Add.addCoreMods_meets`, Section 1.2), in the form of the hypothesis `hAdd` of
  `theorem_{1,2}_of_add_placed`.
* `theorem_1_full : ArboricityStatement` and `theorem_2_full : PartitionStatement`: unconditional
  proofs of **Theorem 1** and **Theorem 2** of *Constructive Arboricity in Almost-Linear Time*.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

/-! ### Theorem 1 entry module (`arboricityEntryMod`) -/

/-- Concrete `String`-named Theorem 1 entry module (`arboricityCoreMod`), using `"arboricity_*"`
names so it is disjoint from `ioMod`, `trivialMod`, `arrayMod`, `partitionCoreMods`,
`reduceDensityFullMods`, and all Theorem 3/4 modules, and calling Theorem 2's `"partition"`. -/
def arboricityEntryMod : Module String :=
  arboricityCoreMod
    "arboricity_main" "arboricity_read" "arboricity_drop"
    "arboricity_triv" "arboricity_bs" "arboricity_copy"
    "arboricity_write" "partition"

theorem arboricityEntryMod_noRand : arboricityEntryMod.NoRand :=
  arboricityCoreMod_noRand _ _ _ _ _ _ _ _

/-- All procedure names in `arboricityEntryMod :: (partitionCoreMods ++ reduceDensityFullMods)` are
pairwise distinct and none equals `"flowRunner"`. -/
theorem arboricityEntry_core_reduce_linkNames_nodup :
    (linkNames (arboricityEntryMod :: (partitionCoreMods ++ reduceDensityFullMods))).Nodup ∧
      "flowRunner" ∉
        linkNames (arboricityEntryMod :: (partitionCoreMods ++ reduceDensityFullMods)) :=
  ⟨nodup_of_check (by decide), by decide⟩

/-! ### Theorem 1 modulo Theorem 4 (`theorem_1_of_add`) -/

/-- **Theorem 1 (`ArboricityStatement`) modulo Theorem 4 (`addSpec`) only**: given deterministic
modules `addMods` whose `"addVerts"` procedure meets `Add.addSpec` with uniform constants
`(C₄, C₄')` when linked with `arboricityEntryMod`, `partitionCoreMods`, `reduceDensityFullMods`,
and any deterministic flow solver `Q`, linking with Lemma 2.5's flow solver via
`arboricity_of_partitionMods` proves `ArboricityStatement`. -/
theorem theorem_1_of_add
    (addMods : List (Module String))
    (hnd : (linkNames (arboricityEntryMod ::
      (partitionCoreMods ++ (reduceDensityFullMods ++ addMods)))).Nodup)
    (hnoRand : ∀ m ∈ addMods, m.NoRand)
    (C₄ C₄' : ℕ)
    (hAdd : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let mods := arboricityEntryMod :: (partitionCoreMods ++ (reduceDensityFullMods ++ addMods))
      let p := linkWithFlowSolver mods Q
      ∀ w : ℕ,
        Meets w p (linkIndex mods "addVerts")
          ((Add.addSpec w c' T (flowDebtFactor Q) C₄).withCost fun x _ =>
            addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length)) :
    ArboricityStatement := by
  refine arboricity_of_partitionMods
    "arboricity_main" "arboricity_read" "arboricity_drop"
    "arboricity_triv" "arboricity_bs" "arboricity_copy"
    "arboricity_write" "partition"
    (partitionCoreMods ++ (reduceDensityFullMods ++ addMods))
    (388 * C₄) (partitionWorkConst C₄' 7270) ?_ hnd ?_
  · intro m hm
    rcases List.mem_append.mp hm with h1 | h23
    · exact partitionCoreMods_noRand m h1
    · rcases List.mem_append.mp h23 with h2 | h3
      · exact reduceDensityFullMods_noRand m h2
      · exact hnoRand m h3
  · intro Q c' T hdet hQ
    refine ⟨flowDebtFactor Q, fun w => ?_⟩
    let mods := arboricityEntryMod :: (partitionCoreMods ++ (reduceDensityFullMods ++ addMods))
    have hPlacedCore : ∀ m ∈ partitionCoreMods,
        m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) := fun m hm =>
      linkWithFlowSolver_placed hnd (List.mem_cons_of_mem _ (List.mem_append_left _ hm)) Q
    have hPlacedRed : ∀ m ∈ reduceDensityFullMods,
        m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) := fun m hm =>
      linkWithFlowSolver_placed hnd
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hm))) Q
    exact partitionCoreMods_meets (SolvesMinCostFlow.one_le_const hQ) hPlacedCore
      (hAdd Q c' T hdet hQ w) (reduceDensityFullMods_meets hPlacedRed)

/-! ### Uniform `Placed`-based instantiation for both Theorem 1 and Theorem 2 -/

private theorem addSpec_vacuous {w c' Df C C₄' : ℕ} {p : Program} {T : Network → ℕ} {f : ℕ}
    {body : Stmt} (hp : p.procs[f]? = some body) (hw : ¬ 1 < 2 ^ w) :
    Meets w p f ((Add.addSpec w c' T Df C).withCost fun x _ =>
      addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length) := by
  sep_enter x with _ _ _ _ _ _ _ _ hWord
  have h4 : 4 ≤ (x.G.n + x.G.m + x.k * x.t + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega : 2 ≤ x.G.n + x.G.m + x.k * x.t + 2) 2
  omega

private theorem exists_proc_of_mem_linkNames {mods : List (Module String)} {name : String}
    (hnd : (linkNames mods).Nodup) (hmem : name ∈ linkNames mods) (Q : Program) :
    ∃ body, (linkWithFlowSolver mods Q).procs[linkIndex mods name]? = some body := by
  unfold linkNames linkProcs at hmem
  obtain ⟨⟨n, b⟩, hnb, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hnb
  exact ⟨b (linkIndex mods), (linkWithFlowSolver_placed hnd hm Q).get hqm⟩

private theorem mem_reduceDensityFullMods_adjMod : adjMod ∈ reduceDensityFullMods := by
  simp [reduceDensityFullMods, Choose.chooseFullMods]

private theorem mem_reduceDensityFullMods_arrayMod : arrayMod ∈ reduceDensityFullMods := by
  simp [reduceDensityFullMods, Choose.chooseFullMods]

/-- Helper turning a `Module.Placed`-polymorphic Theorem 4 proof into the `hAdd` hypothesis for any
linked program `linkWithFlowSolver (entryMod :: (partitionCoreMods ++ (reduceDensityFullMods ++
(solveNetMod solveName runName :: addCoreMods)))) Q`. -/
theorem addVerts_meets_of_placed
    (entryMod : Module String) (addCoreMods : List (Module String))
    (solveName runName : String)
    (hnd : (linkNames (entryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods))))).Nodup)
    (hrun : runName ∉ linkNames (entryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods)))))
    (hAddMem : "addVerts" ∈ linkNames addCoreMods)
    (C₄ C₄' : ℕ)
    (hAdd : ∀ {w c' Df : ℕ} {p : Program} {T : Network → ℕ} {idx : String → ℕ},
      1 < 2 ^ w → 1 ≤ c' →
      (∀ m ∈ addCoreMods, m.Placed p idx) →
      adjMod.Placed p idx →
      arrayMod.Placed p idx →
      Meets w p (idx solveName) (solveNetSpec w c' Df T) →
      Meets w p (idx "addVerts")
        ((Add.addSpec w c' T Df C₄).withCost fun x _ =>
          addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length))
    (Q : Program) (c' : ℕ) (T : Network → ℕ)
    (hdet : Q.IsDeterministic) (hQ : SolvesMinCostFlow Q c' T) (w : ℕ) :
    let mods := entryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods)))
    Meets w (linkWithFlowSolver mods Q) (linkIndex mods "addVerts")
      ((Add.addSpec w c' T (flowDebtFactor Q) C₄).withCost fun x _ =>
        addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length) := by
  intro mods
  by_cases hw : 1 < 2 ^ w
  · have hPlacedAdd : ∀ m ∈ addCoreMods,
        m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) := fun m hm =>
      linkWithFlowSolver_placed hnd
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))) Q
    have hPlacedAdj : adjMod.Placed (linkWithFlowSolver mods Q) (linkIndex mods) :=
      linkWithFlowSolver_placed hnd
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ mem_reduceDensityFullMods_adjMod))) Q
    have hPlacedArr : arrayMod.Placed (linkWithFlowSolver mods Q) (linkIndex mods) :=
      linkWithFlowSolver_placed hnd
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ mem_reduceDensityFullMods_arrayMod))) Q
    have hSolveMem : solveNetMod solveName runName ∈ mods :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)))
    have hSolve : Meets w (linkWithFlowSolver mods Q) (linkIndex mods solveName)
        (solveNetSpec w c' (flowDebtFactor Q) T) :=
      linkWithFlowSolver_solveNet_meets hnd hSolveMem hrun hdet hQ
    exact hAdd hw (SolvesMinCostFlow.one_le_const hQ) hPlacedAdd hPlacedAdj hPlacedArr hSolve
  · have hMemMods : "addVerts" ∈ linkNames mods := by
      simp only [mods, linkNames, linkProcs_cons, linkProcs_append, List.map_append,
        List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inr hAddMem)))
    obtain ⟨body, hbody⟩ := exists_proc_of_mem_linkNames hnd hMemMods Q
    exact addSpec_vacuous hbody hw

/-- **Theorem 1 (`ArboricityStatement`)** directly from a `Module.Placed`-polymorphic Theorem 4
proof over `addCoreMods` (excluding `adjMod`, `arrayMod`, and `solveNetMod`, which are supplied
automatically). -/
theorem theorem_1_of_add_placed
    (addCoreMods : List (Module String)) (solveName runName : String)
    (hnd : (linkNames (arboricityEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods))))).Nodup)
    (hrun : runName ∉ linkNames (arboricityEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods)))))
    (hAddMem : "addVerts" ∈ linkNames addCoreMods)
    (hnoRand : ∀ m ∈ addCoreMods, m.NoRand)
    (C₄ C₄' : ℕ)
    (hAdd : ∀ {w c' Df : ℕ} {p : Program} {T : Network → ℕ} {idx : String → ℕ},
      1 < 2 ^ w → 1 ≤ c' →
      (∀ m ∈ addCoreMods, m.Placed p idx) →
      adjMod.Placed p idx →
      arrayMod.Placed p idx →
      Meets w p (idx solveName) (solveNetSpec w c' Df T) →
      Meets w p (idx "addVerts")
        ((Add.addSpec w c' T Df C₄).withCost fun x _ =>
          addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length)) :
    ArboricityStatement := by
  refine theorem_1_of_add (solveNetMod solveName runName :: addCoreMods) hnd ?_ C₄ C₄' ?_
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact solveNetMod_noRand _ _
    · exact hnoRand m hm'
  · intro Q c' T hdet hQ
    dsimp only
    intro w
    exact addVerts_meets_of_placed arboricityEntryMod addCoreMods solveName runName
      hnd hrun hAddMem C₄ C₄' hAdd Q c' T hdet hQ w

/-- **Theorem 2 (`PartitionStatement`)** directly from the exact same `Module.Placed`-polymorphic
Theorem 4 proof over `addCoreMods` as `theorem_1_of_add_placed`. -/
theorem theorem_2_of_add_placed
    (addCoreMods : List (Module String)) (solveName runName : String)
    (hnd : (linkNames (partitionEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods))))).Nodup)
    (hrun : runName ∉ linkNames (partitionEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod solveName runName :: addCoreMods)))))
    (hAddMem : "addVerts" ∈ linkNames addCoreMods)
    (hnoRand : ∀ m ∈ addCoreMods, m.NoRand)
    (C₄ C₄' : ℕ)
    (hAdd : ∀ {w c' Df : ℕ} {p : Program} {T : Network → ℕ} {idx : String → ℕ},
      1 < 2 ^ w → 1 ≤ c' →
      (∀ m ∈ addCoreMods, m.Placed p idx) →
      adjMod.Placed p idx →
      arrayMod.Placed p idx →
      Meets w p (idx solveName) (solveNetSpec w c' Df T) →
      Meets w p (idx "addVerts")
        ((Add.addSpec w c' T Df C₄).withCost fun x _ =>
          addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length)) :
    PartitionStatement := by
  refine theorem_2_of_add (solveNetMod solveName runName :: addCoreMods) hnd ?_ C₄ C₄' ?_
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact solveNetMod_noRand _ _
    · exact hnoRand m hm'
  · intro Q c' T hdet hQ
    dsimp only
    intro w
    exact addVerts_meets_of_placed partitionEntryMod addCoreMods solveName runName
      hnd hrun hAddMem C₄ C₄' hAdd Q c' T hdet hQ w

/-! ### Unconditional Theorems 1 and 2 -/

/-- Theorem 4 linked with Theorem 3 (`Add.addCoreMods_meets`), in the form that
`theorem_{1,2}_of_add_placed` take (`1 ≤ c'` is not needed). -/
theorem addCoreMods_meets_placed {w c' Df : ℕ} {p : Program} {T : Network → ℕ}
    {idx : String → ℕ} (hw : 1 < 2 ^ w) (_hc' : 1 ≤ c')
    (hPlaced : ∀ m ∈ Add.addCoreMods, m.Placed p idx)
    (hAdj : adjMod.Placed p idx) (hArr : arrayMod.Placed p idx)
    (hSolve : Meets w p (idx "solveNet") (solveNetSpec w c' Df T)) :
    Meets w p (idx "addVerts")
      ((Add.addSpec w c' T Df 72).withCost fun x _ =>
        addWorkBound (Add.addFullWorkConst 5000) x.G.n x.G.m x.k x.t x.D.length) :=
  Add.addCoreMods_meets hw hPlaced hAdj hArr hSolve

private theorem addVerts_mem_addCoreMods : "addVerts" ∈ linkNames Add.addCoreMods := by
  decide +kernel

/-- Every procedure name in Theorem 1's complete module stack is unique, and `"flowRunner"` does
not appear. -/
theorem arboricity_full_linkNames_nodup :
    (linkNames (arboricityEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod "solveNet" "flowRunner" :: Add.addCoreMods))))).Nodup ∧
    "flowRunner" ∉ linkNames (arboricityEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod "solveNet" "flowRunner" :: Add.addCoreMods)))) :=
  ⟨nodup_of_check (by decide +kernel), by decide +kernel⟩

/-- Every procedure name in Theorem 2's complete module stack is unique, and `"flowRunner"` does
not appear. -/
theorem partition_full_linkNames_nodup :
    (linkNames (partitionEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod "solveNet" "flowRunner" :: Add.addCoreMods))))).Nodup ∧
    "flowRunner" ∉ linkNames (partitionEntryMod :: (partitionCoreMods ++
      (reduceDensityFullMods ++ (solveNetMod "solveNet" "flowRunner" :: Add.addCoreMods)))) :=
  ⟨nodup_of_check (by decide +kernel), by decide +kernel⟩

/-- **Theorem 1** (Exact arboricity, Sections 1.1 and 6.5): unconditional proof
of `ArboricityStatement` from the linked deterministic word-RAM program. -/
theorem theorem_1_full : ArboricityStatement :=
  theorem_1_of_add_placed Add.addCoreMods "solveNet" "flowRunner"
    arboricity_full_linkNames_nodup.1
    arboricity_full_linkNames_nodup.2
    addVerts_mem_addCoreMods
    Add.addCoreMods_noRand
    72 (Add.addFullWorkConst 5000)
    addCoreMods_meets_placed

/-- **Theorem 2** (Partition into `k` forests, Sections 1.1 and 6.3):
unconditional proof of `PartitionStatement` from the linked deterministic word-RAM program. -/
theorem theorem_2_full : PartitionStatement :=
  theorem_2_of_add_placed Add.addCoreMods "solveNet" "flowRunner"
    partition_full_linkNames_nodup.1
    partition_full_linkNames_nodup.2
    addVerts_mem_addCoreMods
    Add.addCoreMods_noRand
    72 (Add.addFullWorkConst 5000)
    addCoreMods_meets_placed

end Arboricity.Full
