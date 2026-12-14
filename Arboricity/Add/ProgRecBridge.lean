module

public import Arboricity.Add.Count
public import Arboricity.Add.ProgBuildH
public import Arboricity.Add.ProgReverseH
public import Arboricity.Add.ProgSpec

/-!
# Mathematical bridges and shared state for the recursive procedure of Theorem 4

This file provides the bridge lemmas, heap space budget, and global separation-logic state shared
between the recursive driver (`ProgRec*.lean`) and the non-recursive step procedures of Section 4.1
(Sections 4.1 and 4.4):

* `localNum_props`: extracts `touched.Nodup` and `∀ b ∈ touched, b < n` from `localNum`.
* `missingEdges_star_empty_iff` and `missingEdges_noStar_nonempty`: characterize `missingEdges out`
  in terms of `aside` (`setAsideEdges`) and the proposed coloring `c'` returned by Theorem 3.
* `tightSetBlocks_star_props` and `tightSetBlocks_noStar`: bridge `mapTightSetToX`'s output
  `xList` with `Step2Outcome.X`, active block representatives, and `Nodup`.
* `recCallSpace`, `addSpace_eq_recCallSpace`, `starSpace_mono`, `recCallSpace_divide_sum`: heap
  budget per recursive call and inductive subtree sum `2|U| - 1`.
* `RecEnv`, `recGlobals`, `blocksAssn_le_blkName`, `edgeStore_congr_col`: immutable global
  addresses, bundled global data structures assertion, and final-scan extraction lemmas.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Extraction helpers for `localNum`, `blocksAssn`, and `edgeStore` -/

/-- Extract `touched.Nodup` and `∀ b ∈ touched, b < n` from `localNum`. -/
theorem localNum_props {aLocal aTouched n : ℕ} {touched : List ℕ} :
    localNum aLocal aTouched n touched ≤
      ⌜touched.Nodup ∧ ∀ b ∈ touched, b < n⌝ * localNum aLocal aTouched n touched := by
  rw [localNum_eq]
  refine iSup_le fun loc => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hL => ?_
  rw [Assn.pure_of_holds ⟨hL.2.1, hL.2.2.1⟩, one_mul]
  refine le_iSup_of_le loc ?_
  simp only [Assn.pure_of_holds hL, one_mul, le_rfl]

/-- Extracting `blocksAssn`'s block-name list and `IsBlockPart` at the end of the top-level call
(for running the final scan). -/
theorem blocksAssn_le_blkName {a n : ℕ} {B : ℕ → ℕ} :
    blocksAssn a n B ≤ ⌜IsBlockPart n B⌝ * Assn.list a ((List.range n).map B) * Assn.gc := by
  unfold blocksAssn
  refine iSup_le fun bn => iSup_le fun bs => iSup_le fun bh =>
    iSup_le fun bt => iSup_le fun vn => iSup_le fun verts => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hI => ?_
  have hbn_eq : bn = (List.range n).map B := by
    refine List.ext_getElem (by simp [hI.len_name]) fun v h₁ h₂ => ?_
    have hv : v < n := by simp at h₂; exact h₂
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h₁, hI.name_eq v hv]
  rw [hbn_eq, Assn.pure_of_holds hI.part, one_mul]
  have hgc : Assn.list (a + n) bs * (Assn.list (a + 2 * n) bh *
      (Assn.list (a + 3 * n) bt * (Assn.list (a + 4 * n) vn *
        $ ((blockPotUnit * blockPotential n B : ℕ) : ℤ)))) ≤ Assn.gc :=
    (Assn.noDebt_list _ _).mul ((Assn.noDebt_list _ _).mul
      ((Assn.noDebt_list _ _).mul ((Assn.noDebt_list _ _).mul
        (Assn.noDebt_credits (Int.natCast_nonneg _)))))
  exact Assn.mul_le_mul_of_le le_rfl hgc

/-- `edgeStore` depends on `col` only on indices `< G.m`. -/
theorem edgeStore_congr_col {ep : ℕ} {G : Multigraph} {c₁ c₂ : ℕ → ℕ}
    (h : ∀ j < G.m, c₁ j = c₂ j) :
    edgeStore ep G c₁ = edgeStore ep G c₂ := by
  unfold edgeStore
  congr 1
  congr 1
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-! ### Bridging Step 2 outputs to Step 3 (`missingEdges` and `X`) -/

/-- In the `star` case, `missingEdges out = ∅` iff no new edge was set aside (`aside = []`) and
every edge of `H` received a nonzero proposed color (`0 ∉ (List.range sg.H.m).map c'`). -/
theorem missingEdges_star_empty_iff {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hne : (starEdges G st inp).Nonempty)
    (sg : Step2Graph G st inp) {c' : ℕ → ℕ} {S : Finset ℕ}
    (hstar : sg.H.IsStarAnswer k sg.r c' S) {aside : List ℕ}
    (haside : aside.toFinset = setAsideEdges G st inp) :
    let out : Step2Outcome G k st inp := .star hne sg c' S hstar
    missingEdges out = ∅ ↔ aside = [] ∧ 0 ∉ (List.range sg.H.m).map c' := by
  intro out
  have hsg_len : sg.edgeList.length = sg.H.m := sg.edges_length.symm
  constructor
  · intro hemp
    refine ⟨?_, ?_⟩
    · cases has : aside with
      | nil => rfl
      | cons e es =>
        have he_sa : e ∈ setAsideEdges G st inp := by rw [← haside, has]; simp
        have he_new : e ∈ inp.newEdges := (Finset.mem_filter.mp he_sa).1
        have hcol0 : out.propCol e = 0 := out.propCol_setAside_zero hpre he_sa
        have hmem : e ∈ missingEdges out := Finset.mem_filter.mpr ⟨he_new, hcol0⟩
        rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty e)
    · intro hmem0
      rcases List.mem_map.mp hmem0 with ⟨idx, hidx_mem, hc0⟩
      have hidx : idx < sg.H.m := List.mem_range.mp hidx_mem
      have hi : idx < sg.edgeList.length := hsg_len ▸ hidx
      let e := sg.edgeList[idx]'hi
      have he_step2 : e ∈ step2Edges G st inp := sg.edgeList_mem_step2.mp (List.getElem_mem hi)
      have hprop : out.propCol e = c' idx :=
        liftColor_getElem sg.edgeList_nodup c' st.col hi
      rcases Finset.mem_union.mp he_step2 with hold | hstar_e
      · have hpos_c := out.propCol_old_pos hpre hold; omega
      · have he_new : e ∈ inp.newEdges := (Finset.mem_filter.mp hstar_e).1
        have hmem : e ∈ missingEdges out := Finset.mem_filter.mpr ⟨he_new, hprop.trans hc0⟩
        rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty e)
  · rintro ⟨has_nil, hno0⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he_miss
    have ⟨he_new, hcol0⟩ := Finset.mem_filter.mp he_miss
    by_cases hinU : edgeInsideBlocks G st.blk inp.U.toFinset e
    · have he_sa : e ∈ setAsideEdges G st inp := Finset.mem_filter.mpr ⟨he_new, hinU⟩
      rw [← haside, has_nil] at he_sa
      simp at he_sa
    · have he_step2 : e ∈ step2Edges G st inp :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_new, hinU⟩)
      have he_mem : e ∈ sg.edgeList := sg.edgeList_mem_step2.mpr he_step2
      rcases List.mem_iff_getElem.mp he_mem with ⟨idx, hi, rfl⟩
      have hprop : out.propCol (sg.edgeList[idx]'hi) = c' idx :=
        liftColor_getElem sg.edgeList_nodup c' st.col hi
      have hidx_mem : idx ∈ List.range sg.H.m := List.mem_range.mpr (hsg_len ▸ hi)
      exact hno0 (List.mem_map.mpr ⟨idx, hidx_mem, hprop.symm.trans hcol0⟩)

/-- In the `noStar` case with `newEdges` nonempty, `missingEdges` is nonempty. -/
theorem missingEdges_noStar_nonempty {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hne : inp.newEdges.Nonempty) (hno : starEdges G st inp = ∅) :
    (missingEdges (Step2Outcome.noStar (k := k) hno)).Nonempty := by
  rcases hne with ⟨e, he⟩
  exact ⟨e, Finset.mem_filter.mpr ⟨he, hpre.newEdges_uncolored e he⟩⟩

/-- In the `noStar` case, `X = U` is already listed by `inp.U` (duplicate-free active
representatives). -/
theorem tightSetBlocks_noStar {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hno : starEdges G st inp = ∅) :
    inp.U.Nodup ∧ inp.U.toFinset = (Step2Outcome.noStar (k := k) hno).X ∧
    (∀ b ∈ inp.U, b < G.n ∧ st.blk b = b) :=
  ⟨hpre.U_nodup, rfl, fun b hb => ⟨hpre.U_lt_n b hb, hpre.blk_of_mem_U hb⟩⟩

/-- Properties needed for `mapTightSetToX` in the `star` case of Step 2 (`buildHSpec` +
`Star.starSpec`): `sList` lies in `0 .. touched.length`, `touched` is disjoint from `inp.U`, and
`out.X` equals the finset produced by `mapTightSetToX`. -/
theorem step2_star_mapX_props {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hP : IsBlockPart G.n st.blk)
    (hne : (starEdges G st inp).Nonempty) (sg : Step2Graph G st inp)
    {touched sList : List ℕ} {c' : ℕ → ℕ}
    (hr0 : sg.r = 0) (hn_eq : sg.H.n = touched.length + 1)
    (htb : sg.toBlock = fun v => touched.getD (v - 1) 0)
    (hstar : sg.H.IsStarAnswer k sg.r c' sList.toFinset) :
    let out : Step2Outcome G k st inp := .star hne sg c' sList.toFinset hstar
    (∀ v ∈ sList, v ≤ touched.length) ∧
    (∀ b ∈ touched, b ∉ inp.U) ∧
    out.X = (sList.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ inp.U.toFinset ∧
    (∀ b ∈ out.X, b < G.n ∧ st.blk b = b) := by
  intro out
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have hlt : v < sg.H.n := Finset.mem_range.mp (hstar.subset (List.mem_toFinset.mpr hv))
    omega
  · intro b hb hbU
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    have hv_lt : i + 1 < sg.H.n := by omega
    have htb_i : sg.toBlock (i + 1) = touched[i]'hi := by
      rw [htb]; simpa using List.getD_eq_getElem touched 0 hi
    have htouch := sg.toBlock_mem (i + 1) hv_lt (by omega)
    rw [htb_i] at htouch
    have holdb : touched[i]'hi ∈ inp.oldBlocks := (Finset.mem_filter.mp htouch).1
    exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks holdb (List.mem_toFinset.mpr hbU)
  · simp only [out, Step2Outcome.X, hr0, htb]
  · intro b hbX
    have hbBlks : b ∈ st.blocks G := hpre.activeBlocks_sub_blocks (out.X_sub_active hbX)
    exact (mem_blocks_iff_rep hP).mp hbBlks

/-! ### Heap space accounting and bundled global state for `addRec` -/

/-- Heap budget (in words) for a single recursive call (excluding recursive children). -/
def recCallSpace (c' n m : ℕ) : ℕ :=
  128 * (n + m + 1) + Star.starSpace c' (2 * m + 1) m

theorem addSpace_eq_recCallSpace (c' n m d : ℕ) :
    addSpace c' n m d = (2 * d + 1) * recCallSpace c' n m := rfl

theorem starSpace_mono {c' n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    Star.starSpace c' n₁ m₁ ≤ Star.starSpace c' n₂ m₂ := by
  unfold Star.starSpace Star.starScratchSpace Star.starSolverSpace
  have hpow : (2 * (m₁ + 30) ^ 2) ^ c' ≤ (2 * (m₂ + 30) ^ 2) ^ c' := by
    apply Nat.pow_le_pow_left
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 2
  omega

theorem recCallSpace_divide_sum {u : ℕ} (hu : 2 ≤ u) :
    1 + (2 * ((u + 1) / 2) - 1) + (2 * (u / 2) - 1) = 2 * u - 1 := by
  omega

/-- Immutable global addresses and problem parameters shared across all recursive calls of
Theorem 4. -/
structure RecEnv where
  G : Multigraph
  k : ℕ
  t : ℕ
  ep : ℕ
  aBlk : ℕ
  aNext : ℕ
  aU : ℕ
  aX : ℕ
  aU2 : ℕ
  aLocal : ℕ
  aTouched : ℕ

/-- Bundled separation-logic assertion for the global mutable data structures of Section 4.4 at
the boundary of every recursive call (all temporary flags and local numbers are empty). -/
def recGlobals (env : RecEnv) (st : State) : Assn :=
  edgeStore env.ep env.G st.col *
  blocksAssn env.aBlk env.G.n st.blk *
  flagArray env.aU env.G.n ∅ *
  flagArray env.aX env.G.n ∅ *
  flagArray env.aU2 env.G.n ∅ *
  localNum env.aLocal env.aTouched env.G.n []

theorem recGlobals_eq (env : RecEnv) (st : State) :
    recGlobals env st =
      edgeStore env.ep env.G st.col *
      blocksAssn env.aBlk env.G.n st.blk *
      flagArray env.aU env.G.n ∅ *
      flagArray env.aX env.G.n ∅ *
      flagArray env.aU2 env.G.n ∅ *
      localNum env.aLocal env.aTouched env.G.n [] := rfl

theorem noDebt_recGlobals (env : RecEnv) (st : State) : Assn.NoDebt (recGlobals env st) :=
  (((((noDebt_edgeStore _ _ _).mul (noDebt_blocksAssn _ _ _)).mul
    (noDebt_flagArray _ _ _)).mul (noDebt_flagArray _ _ _)).mul
    (noDebt_flagArray _ _ _)).mul (noDebt_localNum _ _ _ _)

instance Affine.recGlobals {env : RecEnv} {st : State} : Affine (recGlobals env st) :=
  ⟨noDebt_recGlobals env st⟩

end Arboricity.Add
