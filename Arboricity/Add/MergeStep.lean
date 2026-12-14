module

public import Arboricity.Add.OneStep
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Non-dividing steps of Lemma 4.3 (Steps 1, 4, 5) and merge accounting

This file proves the three non-dividing cases of **Lemma 4.3** (Section 4.2),
together with the per-merge statements underlying Lemmas 4.4 and 4.5:

* `inducedEdges_eq_card_filter`: expresses `G.inducedEdges S` as the cardinality of the edge
  indices `< G.m` with `G.IsInside S j`.
* `lemma_4_3_step1`: Step 1 (no new edges) satisfies `CallPost` with `unfilled = 0`.
* `lemma_4_3_step4`: Step 4 (no missing edges) satisfies `CallPost` with `unfilled = 0`.
* `step5_deficit_eq` (Lemma 4.4(1) for a merge): merging `X` increases `deficit` by
  `k * (|U| - 1)`.
* `step5_unfilled_le` (Lemma 4.4(2) for a merge): `t * (k * (|U| - 1)) ≤ k * (|X| - 1)`.
* `step5_exact_unit_U` (Lemma 4.5 for a merge): when `2t ≥ n` or `G` has no dense set, and
  `deficit = 0` before the merge, we must have `|U| = 1`.
* `lemma_4_3_step5`: Step 5 (merge `X` into any `rep ∈ X`) satisfies `CallPost` with
  `unfilled = k * (|U| - 1)`.
-/

public section

namespace Arboricity.Add

open Multigraph

/-- `inducedEdges G S` equals the number of edge indices `j < G.m` with `G.IsInside S j`. -/
theorem inducedEdges_eq_card_filter (G : Multigraph) (S : Finset ℕ) :
    G.inducedEdges S = ((Finset.range G.m).filter fun j => G.IsInside S j).card := by
  unfold Multigraph.inducedEdges Multigraph.m
  have hcard : ((Finset.range G.edges.length).filter fun j => G.IsInside S j).card =
      (List.range G.edges.length).countP (fun j => decide (G.IsInside S j)) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext j
    simp
  rw [hcard]
  have h1 : G.edges = (List.finRange G.edges.length).map (fun i => G.edges[i.1]'i.2) := by
    apply List.ext_getElem <;> simp
  have h2 : List.range G.edges.length = (List.finRange G.edges.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  conv_lhs => rw [h1]
  rw [h2, List.countP_map, List.countP_map]
  congr 1
  funext i
  simp [Multigraph.IsInside]

/-! ### Helper: `resultingBlocks` when `blk` is unchanged -/

private theorem resultingBlocks_same_blk {G : Multigraph} {k : ℕ} {st st' : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hblk : st'.blk = st.blk) :
    resultingBlocks G st st' inp = inp.activeBlocks := by
  ext b
  simp only [resultingBlocks, Finset.mem_image, State.mem_regionVerts_iff, hblk]
  constructor
  · rintro ⟨v, ⟨_, hb⟩, rfl⟩; exact hb
  · intro hb
    have hmem : b ∈ st.blocks G := hpre.activeBlocks_sub_blocks hb
    rcases State.mem_blocks_iff.mp hmem with ⟨v, hv, rfl⟩
    exact ⟨v, ⟨hv, hb⟩, rfl⟩

/-! ### Lemma 4.3, Case 1: Step 1 (no new edges) -/

/-- **Lemma 4.3, Step 1 (No new edges)** (Section 4.2): when `inp.newEdges = ∅`,
keeping `st` unchanged and returning `inp.oldEdges` satisfies `CallPost` with `unfilled = 0`. -/
theorem lemma_4_3_step1 {G : Multigraph} {k t : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hno : inp.newEdges = ∅) :
    CallPost G k t st inp st inp.oldEdges 0 := by
  have hres : resultingBlocks G st st inp = inp.activeBlocks := resultingBlocks_same_blk hpre rfl
  refine
    { valid_state := hpre.valid_state
      refines := Refines.refl G st.blk
      untouched_blk := fun _ _ _ => rfl
      active_maps_into_active := fun _ _ h => h
      untouched_stored := fun _ _ _ => rfl
      untouched_col := fun _ _ _ => rfl
      stored_mono := Finset.Subset.refl _
      ret_lt_m := hpre.oldEdges_lt_m
      ret_colored := hpre.oldEdges_colored
      ret_inside := fun j hj => by
        rw [hres]
        exact edgeInsideBlocks_mono Finset.subset_union_left (hpre.oldEdges_inside j hj)
      ret_between := hpre.oldEdges_between
      ret_forest := hpre.oldEdges_forest
      disj_ret_newlyStored := by simp
      ret_newlyStored_sub := by simp
      oldEdges_covered := by simp
      uncolored_new_inside_block := fun j hj => by rw [hno] at hj; exact absurd hj (Finset.notMem_empty j)
      deficit_eq := by simp
      blocks_card_le := le_rfl
      unfilled_le := by simp
      exact_zero := fun _ _ => rfl }

/-! ### Lemma 4.3, Case 2: Step 4 (done — no missing edges) -/

/-- **Lemma 4.3, Step 4 (Done)** (Section 4.2): when `inp.newEdges` is nonempty and
`missingEdges out = ∅`, accepting `out.propCol` and returning `inp.oldEdges ∪ inp.newEdges`
satisfies `CallPost` with `unfilled = 0`. -/
theorem lemma_4_3_step4 {G : Multigraph} (hG : G.IsValid) {k t : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (_hne : inp.newEdges.Nonempty)
    (out : Step2Outcome G k st inp) (hnomiss : missingEdges out = ∅) :
    CallPost G k t st inp (step4State out) (inp.oldEdges ∪ inp.newEdges) 0 := by
  have hcol_all : ∀ j ∈ inp.oldEdges ∪ inp.newEdges, 1 ≤ out.propCol j ∧ out.propCol j ≤ k := by
    intro j hj
    refine ⟨?_, out.propCol_le_k hpre hj⟩
    rcases Finset.mem_union.mp hj with hold | hnew
    · exact out.propCol_old_pos hpre hold
    · by_contra hlt
      have h0 : out.propCol j = 0 := by omega
      have hm : j ∈ missingEdges out := Finset.mem_filter.mpr ⟨hnew, h0⟩
      rw [hnomiss] at hm
      exact Finset.notMem_empty j hm
  -- Because no new edge is missing, setAsideEdges = ∅ and X = U.toFinset
  have hno_setAside : ∀ j ∈ inp.newEdges, ¬ edgeInsideBlocks G st.blk inp.U.toFinset j := by
    intro j hnew hinU
    have h0 := out.propCol_setAside_zero hpre (Finset.mem_filter.mpr ⟨hnew, hinU⟩)
    have hm : j ∈ missingEdges out := Finset.mem_filter.mpr ⟨hnew, h0⟩
    rw [hnomiss] at hm
    exact Finset.notMem_empty j hm
  have hX_eq_U : out.X = inp.U.toFinset := by
    cases out with
    | noStar hno => rfl
    | star _ sg c' S hstar =>
      have hall_col : ∀ idx < sg.H.m, c' idx ≠ 0 := by
        intro idx hidx
        have hi : idx < sg.edgeList.length := sg.edges_length ▸ hidx
        have hj_mem : sg.edgeList[idx] ∈ step2Edges G st inp :=
          sg.edgeList_mem_step2.mp (List.getElem_mem hi)
        have hj_in : sg.edgeList[idx] ∈ inp.oldEdges ∪ inp.newEdges := by
          rcases Finset.mem_union.mp hj_mem with hold | hst'
          · exact Finset.mem_union_left _ hold
          · exact Finset.mem_union_right _ (Finset.mem_filter.mp hst').1
        have hpos := (hcol_all _ hj_in).1
        dsimp only [Step2Outcome.propCol] at hpos
        rw [liftColor_getElem sg.edgeList_nodup c' st.col hi] at hpos
        omega
      have hS_eq : S = {sg.r} := hstar.eq_singleton hall_col
      simp [Step2Outcome.X, hS_eq]
  have hout_eq_all : outsideEdges G st inp out.X = inp.oldEdges ∪ inp.newEdges := by
    ext j
    simp only [outsideEdges, Finset.mem_filter, and_iff_left_iff_imp, hX_eq_U]
    intro hj hinU
    rcases Finset.mem_union.mp hj with hold | hnew
    · rcases edgeInsideBlocks_iff.mp hinU with ⟨e, he, hu, _⟩
      exact hpre.oldEdges_not_meets_U hold (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl hu⟩)
    · exact hno_setAside j hnew hinU
  have hunt_col : ∀ j, j ∉ inp.oldEdges ∪ inp.newEdges → out.propCol j = st.col j := by
    intro j hj
    apply out.propCol_eq_of_not_step2
    intro h2
    apply hj
    rcases Finset.mem_union.mp h2 with hold | hstar
    · exact Finset.mem_union_left _ hold
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hstar).1
  have hcol_stored : ∀ b ∈ st.blocks G, ∀ j ∈ st.stored b, out.propCol j = st.col j := by
    intro b hb j hj
    apply hunt_col
    intro hmem
    exact Finset.disjoint_left.mp (hpre.disj_edges_allStored hG) hmem
      (Finset.mem_biUnion.mpr ⟨b, hb, hj⟩)
  have hvalid4 : ValidState G k (step4State out) :=
    { blk_lt := hpre.valid_state.blk_lt
      stored_empty_of_not_block := hpre.valid_state.stored_empty_of_not_block
      stored_lt_m := hpre.valid_state.stored_lt_m
      stored_colored := fun b hb j hj => by
        dsimp only [step4State]
        rw [hcol_stored b hb j hj]
        exact hpre.valid_state.stored_colored b hb j hj
      stored_inside := hpre.valid_state.stored_inside
      stored_forest := fun b hb i hi1 hik => by
        have hset : {j | j ∈ (step4State out).stored b ∧ (step4State out).col j = i} =
            {j | j ∈ st.stored b ∧ st.col j = i} := by
          ext j; simp only [step4State, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hj, hc⟩ => ⟨hj, (hcol_stored b hb j hj) ▸ hc⟩,
            fun ⟨hj, hc⟩ => ⟨hj, (hcol_stored b hb j hj).symm ▸ hc⟩⟩
        rw [hset]
        exact hpre.valid_state.stored_forest b hb i hi1 hik }
  have hres : resultingBlocks G st (step4State out) inp = inp.activeBlocks :=
    resultingBlocks_same_blk hpre rfl
  refine
    { valid_state := hvalid4
      refines := Refines.refl G st.blk
      untouched_blk := fun _ _ _ => rfl
      active_maps_into_active := fun _ _ h => h
      untouched_stored := fun _ _ _ => rfl
      untouched_col := fun j _ hj => hunt_col j hj
      stored_mono := Finset.Subset.refl _
      ret_lt_m := fun j hj => by
        rcases Finset.mem_union.mp hj with hold | hnew
        · exact hpre.oldEdges_lt_m j hold
        · exact hpre.newEdges_lt_m j hnew
      ret_colored := hcol_all
      ret_inside := fun j hj => by
        rw [hres]
        rcases Finset.mem_union.mp hj with hold | hnew
        · exact edgeInsideBlocks_mono Finset.subset_union_left (hpre.oldEdges_inside j hold)
        · exact hpre.newEdges_inside j hnew
      ret_between := fun j hj => by
        rcases Finset.mem_union.mp hj with hold | hnew
        · exact hpre.oldEdges_between j hold
        · exact hpre.newEdges_between hG hnew
      ret_forest := fun i hi1 hik => by
        -- Lemma 4.1(3) gives forest after contracting X = U to G.n; split back via Lemma 2.4
        have hvGn : ∀ b ∈ st.blocks G, b ∉ out.X → b ≠ G.n := by
          intro b hb _
          rcases State.mem_blocks_iff.mp hb with ⟨v, hv, rfl⟩
          have := hpre.valid_state.blk_lt v hv
          omega
        have h413 := lemma_4_1_3 hG hpre out hvGn hi1 hik
        rw [hout_eq_all] at h413
        have hcomp : ((G.mapVerts st.blk).mapVerts (contractMap out.X G.n)).edges =
            (G.mapVerts (contractMap out.X G.n ∘ st.blk)).edges := by
          rw [mapVerts_edges_comp]
        have hF_c : ((G.mapVerts st.blk).mapVerts (contractMap out.X G.n)).IsForest
            {j | j ∈ inp.oldEdges ∪ inp.newEdges ∧ out.propCol j = i} :=
          (isForest_of_edges_eq hcomp).mpr h413
        have hno_loop : ∀ j ∈ {j | j ∈ inp.oldEdges ∪ inp.newEdges ∧ out.propCol j = i}, ∀ w,
            ¬ ((G.mapVerts st.blk).mapVerts (contractMap out.X G.n)).Joins j w w := by
          intro j ⟨hjmem, _⟩ w hjoin
          rw [joins_of_edges_eq hcomp] at hjoin
          rcases mapVerts_joins_iff.mp hjoin with ⟨a, b, hab, ha, hb⟩
          have hval := hab.endpoints_lt hG
          have hnotX : ¬ edgeInsideBlocks G st.blk out.X j := by
            have hjout : j ∈ outsideEdges G st inp out.X := hout_eq_all.symm ▸ hjmem
            exact (Finset.mem_filter.mp hjout).2
          have hbet : edgeBetweenBlocks G st.blk j := by
            rcases Finset.mem_union.mp hjmem with hold | hnew
            · exact hpre.oldEdges_between j hold
            · exact hpre.newEdges_between hG hnew
          have hne_blk : st.blk a ≠ st.blk b := fun heq =>
            hbet.2 ((inFibre_of_joins hab).mpr heq)
          have hlt1 := hpre.valid_state.blk_lt a hval.1
          have hlt2 := hpre.valid_state.blk_lt b hval.2.1
          have hceq : contractMap out.X G.n (st.blk a) = contractMap out.X G.n (st.blk b) :=
            ha.trans hb.symm
          unfold contractMap at hceq
          split_ifs at hceq with h1 h2 h2
          · exact hnotX ((isInside_of_joins (mapVerts_joins_of_joins hab)).mpr ⟨h1, h2⟩)
          · omega
          · omega
          · exact hne_blk hceq
        have hres_f := lemma_2_4_of_no_loop hno_loop (E_in := ∅)
          (fun _ h => absurd h (Set.notMem_empty _)) (isForest_empty _) hF_c
        simpa [step4State] using hres_f
      disj_ret_newlyStored := by
        have hall : (step4State out).allStored G = st.allStored G := rfl
        rw [hall]; simp
      ret_newlyStored_sub := by
        have hall : (step4State out).allStored G = st.allStored G := rfl
        rw [hall]; simp
      oldEdges_covered := by
        have hall : (step4State out).allStored G = st.allStored G := rfl
        rw [hall]; simp
      uncolored_new_inside_block := fun j hj hnot => by
        exfalso; apply hnot
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hj)
      deficit_eq := by
        have hdef : (step4State out).deficit G k = st.deficit G k := rfl
        omega
      blocks_card_le := le_rfl
      unfilled_le := by simp
      exact_zero := fun _ _ => rfl }

/-! ### Step 5 (Merge) structural lemmas -/

private theorem step5_blocks {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {rep : ℕ} (hrep : rep ∈ out.X) :
    (step5State out rep).blocks G = insert rep (st.blocks G \ out.X) := by
  ext b
  simp only [State.mem_blocks_iff, step5State, Finset.mem_insert, Finset.mem_sdiff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    split_ifs with hX
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨v, hv, rfl⟩, hX⟩
  · rintro (rfl | ⟨⟨v, hv, rfl⟩, hnotX⟩)
    · have hrep_b : b ∈ st.blocks G := hpre.activeBlocks_sub_blocks (out.X_sub_active hrep)
      rcases State.mem_blocks_iff.mp hrep_b with ⟨v, hv, hbv⟩
      exact ⟨v, hv, by simp [hbv, hrep]⟩
    · exact ⟨v, hv, by simp [hnotX]⟩

private theorem step5_blocks_card {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {rep : ℕ} (hrep : rep ∈ out.X) :
    ((step5State out rep).blocks G).card + (out.X.card - 1) = (st.blocks G).card := by
  rw [step5_blocks hpre out hrep]
  have hnotmem : rep ∉ st.blocks G \ out.X := fun h => (Finset.mem_sdiff.mp h).2 hrep
  have hX_sub : out.X ⊆ st.blocks G := out.X_sub_active.trans hpre.activeBlocks_sub_blocks
  have hX_pos : 1 ≤ out.X.card := Finset.card_pos.mpr ⟨rep, hrep⟩
  have hle : out.X.card ≤ (st.blocks G).card := Finset.card_le_card hX_sub
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_sdiff, Finset.inter_eq_left.mpr hX_sub]
  omega

private theorem step5_blockVerts_rep {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) {rep : ℕ} (hrep : rep ∈ out.X) :
    (step5State out rep).blockVerts G rep = st.regionVerts G out.X := by
  ext v
  simp only [State.mem_blockVerts_iff, State.mem_regionVerts_iff, step5State]
  constructor
  · rintro ⟨hv, hif⟩
    refine ⟨hv, ?_⟩
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hif
    exact hnot (hif ▸ hrep)
  · rintro ⟨hv, hX⟩
    exact ⟨hv, by simp [hX]⟩

private theorem step5_blockVerts_other {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) {rep b : ℕ} (hrep : rep ∈ out.X) (hb : b ∉ out.X) :
    (step5State out rep).blockVerts G b = st.blockVerts G b := by
  ext v
  simp only [State.mem_blockVerts_iff, step5State]
  constructor
  · rintro ⟨hv, hif⟩
    refine ⟨hv, ?_⟩
    by_cases hX : st.blk v ∈ out.X
    · simp only [hX, ↓reduceIte] at hif
      exact absurd (hif ▸ hrep) hb
    · simp only [hX, ↓reduceIte] at hif; exact hif
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, by simp [hb]⟩

private theorem step5_allStored {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {rep : ℕ} (hrep : rep ∈ out.X) :
    (step5State out rep).allStored G = st.allStored G ∪ insideColoredEdges out := by
  have hX_sub : out.X ⊆ st.blocks G := out.X_sub_active.trans hpre.activeBlocks_sub_blocks
  ext j
  simp only [State.allStored, step5_blocks hpre out hrep, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨b, rfl | ⟨hb_st, hb_notX⟩, hj⟩
    · simp only [step5State, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion] at hj
      rcases hj with ⟨b', hb'X, hjb'⟩ | hjic
      · exact Or.inl ⟨b', hX_sub hb'X, hjb'⟩
      · exact Or.inr hjic
    · have hne : b ≠ rep := fun h => hb_notX (h ▸ hrep)
      simp only [step5State, hne, hb_notX, ↓reduceIte] at hj
      exact Or.inl ⟨b, hb_st, hj⟩
  · rintro (⟨b, hb_st, hjb⟩ | hjic)
    · by_cases hbX : b ∈ out.X
      · refine ⟨rep, Or.inl rfl, ?_⟩
        simp only [step5State, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inl ⟨b, hbX, hjb⟩
      · have hne : b ≠ rep := fun h => hbX (h ▸ hrep)
        refine ⟨b, Or.inr ⟨hb_st, hbX⟩, ?_⟩
        simp only [step5State, hne, hbX, ↓reduceIte]
        exact hjb
    · refine ⟨rep, Or.inl rfl, ?_⟩
      simp only [step5State, ↓reduceIte, Finset.mem_union]
      exact Or.inr hjic

private theorem step5_validState {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {rep : ℕ} (hrep : rep ∈ out.X) :
    ValidState G k (step5State out rep) := by
  have hX_sub : out.X ⊆ st.blocks G := out.X_sub_active.trans hpre.activeBlocks_sub_blocks
  have hunt_col : ∀ j, j ∉ inp.oldEdges ∪ inp.newEdges → out.propCol j = st.col j := by
    intro j hj
    apply out.propCol_eq_of_not_step2
    intro h2
    apply hj
    rcases Finset.mem_union.mp h2 with hold | hstar
    · exact Finset.mem_union_left _ hold
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hstar).1
  have hcol_stored : ∀ b ∈ st.blocks G, ∀ j ∈ st.stored b, out.propCol j = st.col j := by
    intro b hb j hj
    apply hunt_col
    intro hmem
    exact Finset.disjoint_left.mp (hpre.disj_edges_allStored hG) hmem
      (Finset.mem_biUnion.mpr ⟨b, hb, hj⟩)
  have hrep_lt : rep < G.n := by
    rcases State.mem_blocks_iff.mp (hX_sub hrep) with ⟨v, hv, rfl⟩
    exact hpre.valid_state.blk_lt v hv
  refine
    { blk_lt := fun v hv => by
        dsimp only [step5State]
        split_ifs
        · exact hrep_lt
        · exact hpre.valid_state.blk_lt v hv
      stored_empty_of_not_block := fun b hb => by
        rw [step5_blocks hpre out hrep, Finset.mem_insert, Finset.mem_sdiff] at hb
        push Not at hb
        dsimp only [step5State]
        by_cases hbX : b ∈ out.X
        · simp [hb.1, hbX]
        · have hb_notst : b ∉ st.blocks G := fun h => hbX (hb.2 h)
          simp [hb.1, hbX, hpre.valid_state.stored_empty_of_not_block b hb_notst]
      stored_lt_m := fun b hb j hj => by
        rw [step5_blocks hpre out hrep, Finset.mem_insert, Finset.mem_sdiff] at hb
        rcases hb with rfl | ⟨hb_st, hb_notX⟩
        · simp only [step5State, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion] at hj
          rcases hj with ⟨b', hb'X, hjb'⟩ | hjic
          · exact hpre.valid_state.stored_lt_m b' (hX_sub hb'X) j hjb'
          · rcases Finset.mem_union.mp (Finset.mem_filter.mp hjic).1 with hold | hnew
            · exact hpre.oldEdges_lt_m j hold
            · exact hpre.newEdges_lt_m j hnew
        · have hne : b ≠ rep := fun h => hb_notX (h ▸ hrep)
          simp only [step5State, hne, hb_notX, ↓reduceIte] at hj
          exact hpre.valid_state.stored_lt_m b hb_st j hj
      stored_colored := fun b hb j hj => by
        rw [step5_blocks hpre out hrep, Finset.mem_insert, Finset.mem_sdiff] at hb
        rcases hb with rfl | ⟨hb_st, hb_notX⟩
        · simp only [step5State, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion] at hj
          dsimp only [step5State]
          rcases hj with ⟨b', hb'X, hjb'⟩ | hjic
          · rw [hcol_stored b' (hX_sub hb'X) j hjb']
            exact hpre.valid_state.stored_colored b' (hX_sub hb'X) j hjb'
          · have hf := Finset.mem_filter.mp hjic
            have hle := out.propCol_le_k hpre hf.1
            have hne0 := hf.2.2
            omega
        · have hne : b ≠ rep := fun h => hb_notX (h ▸ hrep)
          simp only [step5State, hne, hb_notX, ↓reduceIte] at hj
          dsimp only [step5State]
          rw [hcol_stored b hb_st j hj]
          exact hpre.valid_state.stored_colored b hb_st j hj
      stored_inside := fun b hb j hj => by
        rw [step5_blocks hpre out hrep, Finset.mem_insert, Finset.mem_sdiff] at hb
        rcases hb with rfl | ⟨hb_st, hb_notX⟩
        · rw [step5_blockVerts_rep out hrep]
          simp only [step5State, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion] at hj
          rcases hj with ⟨b', hb'X, hjb'⟩ | hjic
          · rcases isInside_iff.mp (hpre.valid_state.stored_inside b' (hX_sub hb'X) j hjb') with
              ⟨e, he, h1, h2⟩
            exact isInside_iff.mpr ⟨e, he,
              State.mem_regionVerts_iff.mpr ⟨(State.mem_blockVerts_iff.mp h1).1,
                (State.mem_blockVerts_iff.mp h1).2 ▸ hb'X⟩,
              State.mem_regionVerts_iff.mpr ⟨(State.mem_blockVerts_iff.mp h2).1,
                (State.mem_blockVerts_iff.mp h2).2 ▸ hb'X⟩⟩
          · have hinX := (Finset.mem_filter.mp hjic).2.1
            rcases edgeInsideBlocks_iff.mp hinX with ⟨e, he, h1, h2⟩
            have hval := hG e (List.mem_of_getElem? he)
            exact isInside_iff.mpr ⟨e, he,
              State.mem_regionVerts_iff.mpr ⟨hval.1, h1⟩,
              State.mem_regionVerts_iff.mpr ⟨hval.2.1, h2⟩⟩
        · have hne : b ≠ rep := fun h => hb_notX (h ▸ hrep)
          rw [step5_blockVerts_other out hrep hb_notX]
          simp only [step5State, hne, hb_notX, ↓reduceIte] at hj
          exact hpre.valid_state.stored_inside b hb_st j hj
      stored_forest := fun b hb i hi1 hik => by
        rw [step5_blocks hpre out hrep, Finset.mem_insert, Finset.mem_sdiff] at hb
        rcases hb with rfl | ⟨hb_st, hb_notX⟩
        · -- Remark 4.2 applied to X: internal stored forests + insideColoredEdges forest on X
          let Ein : Set ℕ := {j | j ∈ out.X.biUnion st.stored ∧ out.propCol j = i}
          let Eout : Set ℕ := {j | j ∈ insideColoredEdges out ∧ out.propCol j = i}
          have hset : {j | j ∈ (step5State out b).stored b ∧ (step5State out b).col j = i} =
              Ein ∪ Eout := by
            ext j
            simp only [step5State, ↓reduceIte, Finset.mem_union, Ein, Eout, Set.mem_union,
              Set.mem_ofPred_eq]
            tauto
          rw [hset]
          refine remark_4_2 hG (φ := st.blk) ?_ ?_ ?_ ((lemma_4_1_2 hpre out).1 i hi1 hik).1
          · intro j hj
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hj.1).1 with hold | hnew
            · exact (hpre.oldEdges_between j hold).2
            · exact (hpre.newEdges_between hG hnew).2
          · intro j hj
            rcases Finset.mem_biUnion.mp hj.1 with ⟨b', hb'X, hjb'⟩
            rcases isInside_iff.mp (hpre.valid_state.stored_inside b' (hX_sub hb'X) j hjb') with
              ⟨e, he, h1, h2⟩
            exact inFibre_iff.mpr ⟨e, he,
              (State.mem_blockVerts_iff.mp h1).2.trans (State.mem_blockVerts_iff.mp h2).2.symm⟩
          · intro c
            by_cases hcX : c ∈ out.X
            · refine (hpre.valid_state.stored_forest c (hX_sub hcX) i hi1 hik).mono ?_
              intro j ⟨⟨hjbi, hjcol⟩, hjfib⟩
              rcases Finset.mem_biUnion.mp hjbi with ⟨b', hb'X, hjb'⟩
              rcases isInside_iff.mp (hpre.valid_state.stored_inside b' (hX_sub hb'X) j hjb') with
                ⟨e, he, h1, _⟩
              rcases isInside_iff.mp hjfib with ⟨e', he', hc1, _⟩
              rw [he] at he'; cases he'
              have hcb' : b' = c :=
                (State.mem_blockVerts_iff.mp h1).2.symm.trans (Finset.mem_filter.mp hc1).2
              subst hcb'
              exact ⟨hjb', (hcol_stored b' (hX_sub hb'X) j hjb') ▸ hjcol⟩
            · have hempty : Ein ∩ G.edgesInside ((Finset.range G.n).filter fun v => st.blk v = c) = ∅ := by
                ext j
                simp only [Set.mem_inter_iff, Ein, Set.mem_ofPred_eq, mem_edgesInside,
                  Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨hjbi, _⟩ hjfib
                rcases Finset.mem_biUnion.mp hjbi with ⟨b', hb'X, hjb'⟩
                rcases isInside_iff.mp (hpre.valid_state.stored_inside b' (hX_sub hb'X) j hjb') with
                  ⟨e, he, h1, _⟩
                rcases isInside_iff.mp hjfib with ⟨e', he', hc1, _⟩
                rw [he] at he'; cases he'
                have hcb' : b' = c :=
                  (State.mem_blockVerts_iff.mp h1).2.symm.trans (Finset.mem_filter.mp hc1).2
                exact hcX (hcb' ▸ hb'X)
              rw [hempty]
              exact isForest_empty G
        · have hne : b ≠ rep := fun h => hb_notX (h ▸ hrep)
          have hset : {j | j ∈ (step5State out rep).stored b ∧ (step5State out rep).col j = i} =
              {j | j ∈ st.stored b ∧ st.col j = i} := by
            ext j
            simp only [step5State, hne, hb_notX, ↓reduceIte, Set.mem_ofPred_eq]
            exact ⟨fun ⟨hj, hc⟩ => ⟨hj, (hcol_stored b hb_st j hj) ▸ hc⟩,
              fun ⟨hj, hc⟩ => ⟨hj, (hcol_stored b hb_st j hj).symm ▸ hc⟩⟩
          rw [hset]
          exact hpre.valid_state.stored_forest b hb_st i hi1 hik }

/-! ### Step 5 accounting: Lemma 4.4(1)--(2) and Lemma 4.5 for a merge -/

/-- **Lemma 4.4(1) for one merge** (Section 4.3): merging `X` into `rep ∈ X`
increases `deficit` by `k * (|U| - 1)` (the unfilled places at this merge). -/
theorem step5_deficit_eq {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {rep : ℕ} (hrep : rep ∈ out.X) :
    (step5State out rep).deficit G k = st.deficit G k + step5Unfilled k inp := by
  have hX_sub : out.X ⊆ st.blocks G := out.X_sub_active.trans hpre.activeBlocks_sub_blocks
  have hnotmem : rep ∉ st.blocks G \ out.X := fun h => (Finset.mem_sdiff.mp h).2 hrep
  -- Split st'.deficit into rep and st.blocks G \ out.X
  have hdef' : (step5State out rep).deficit G k =
      (k * (((step5State out rep).blockVerts G rep).card - 1) -
        ((step5State out rep).stored rep).card) +
      ∑ b ∈ st.blocks G \ out.X, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card) := by
    unfold State.deficit
    rw [step5_blocks hpre out hrep, Finset.sum_insert hnotmem]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hb_notX := (Finset.mem_sdiff.mp hb).2
    have hne : b ≠ rep := fun h => hb_notX (h ▸ hrep)
    rw [step5_blockVerts_other out hrep hb_notX]
    simp [step5State, hne, hb_notX]
  -- Split st.deficit into out.X and st.blocks G \ out.X
  have hdef : st.deficit G k =
      (∑ b ∈ out.X, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card)) +
      ∑ b ∈ st.blocks G \ out.X, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card) := by
    unfold State.deficit
    rw [← Finset.sum_sdiff hX_sub, Nat.add_comm]
  -- Compute the term at rep vs the sum over out.X
  have hR_card : ((step5State out rep).blockVerts G rep).card =
      ∑ b ∈ out.X, (st.blockVerts G b).card := by
    rw [step5_blockVerts_rep out hrep, State.regionVerts_card]
  have hX_ge1 : ∀ b ∈ out.X, 1 ≤ (st.blockVerts G b).card := fun b hb =>
    Finset.card_pos.mpr (State.blockVerts_nonempty_of_mem_blocks (hX_sub hb))
  have hsum_sub : ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) + out.X.card =
      ∑ b ∈ out.X, (st.blockVerts G b).card := by
    calc ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) + out.X.card
        = ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) + ∑ _b ∈ out.X, 1 := by simp
      _ = ∑ b ∈ out.X, (((st.blockVerts G b).card - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ b ∈ out.X, (st.blockVerts G b).card := by
          apply Finset.sum_congr rfl
          intro b hb
          have := hX_ge1 b hb
          omega
  have hstored_disj : Disjoint (out.X.biUnion st.stored) (insideColoredEdges out) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_biUnion.mp hj1 with ⟨b, hbX, hjb⟩
    exact Finset.disjoint_left.mp (hpre.disj_edges_allStored hG)
      (Finset.mem_filter.mp hj2).1 (Finset.mem_biUnion.mpr ⟨b, hX_sub hbX, hjb⟩)
  have hstored_rep_card : ((step5State out rep).stored rep).card =
      (∑ b ∈ out.X, (st.stored b).card) + k * (out.X.card - inp.U.length) := by
    simp only [step5State, ↓reduceIte]
    rw [Finset.card_union_of_disjoint hstored_disj, (lemma_4_1_2 hpre out).2]
    congr 1
    apply Finset.card_biUnion
    intro b₁ hb₁ b₂ hb₂ hne
    exact hpre.valid_state.stored_disjoint (hX_sub hb₁) (hX_sub hb₂) hne
  have hsum_def_X : ∑ b ∈ out.X, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card) +
      ∑ b ∈ out.X, (st.stored b).card = k * ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hle := hpre.valid_state.stored_card_le hG (hX_sub hb)
    omega
  have hU_le_X : inp.U.length ≤ out.X.card := by
    rw [← hpre.U_toFinset_card]
    exact Finset.card_le_card out.U_sub_X
  have hU_pos : 1 ≤ inp.U.length := hpre.U_length_pos
  have hX_pos : 1 ≤ out.X.card := by omega
  have hR_ge_X : out.X.card ≤ ((step5State out rep).blockVerts G rep).card := by
    rw [hR_card]; omega
  have hrep_le : ((step5State out rep).stored rep).card ≤
      k * (((step5State out rep).blockVerts G rep).card - 1) := by
    have hval5 := step5_validState hG hpre out hrep
    exact hval5.stored_card_le hG (by rw [step5_blocks hpre out hrep]; exact Finset.mem_insert_self _ _)
  -- Now pure Nat arithmetic on the two sums!
  have hkey : k * (((step5State out rep).blockVerts G rep).card - 1) -
      ((step5State out rep).stored rep).card =
      (∑ b ∈ out.X, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card)) +
      k * (inp.U.length - 1) := by
    set R := ((step5State out rep).blockVerts G rep).card
    set A := ∑ b ∈ out.X, ((st.blockVerts G b).card - 1)
    set B := ∑ b ∈ out.X, (st.stored b).card
    set D := ∑ b ∈ out.X, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card)
    have hRA : A + out.X.card = R := by rw [hR_card]; exact hsum_sub
    have hDB : D + B = k * A := hsum_def_X
    have hS : ((step5State out rep).stored rep).card = B + k * (out.X.card - inp.U.length) :=
      hstored_rep_card
    have hmul1 : k * (R - 1) = k * A + k * (out.X.card - 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hmul2 : k * (out.X.card - 1) = k * (out.X.card - inp.U.length) + k * (inp.U.length - 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  unfold step5Unfilled
  rw [hdef', hdef, hkey]
  omega

/-- **Lemma 4.4(2) for one merge** (Section 4.3): if `shouldMerge t inp out.X`,
then `t * (k * (|U| - 1)) ≤ k * (|X| - 1) = k * (|blocks| - |blocks'|)`. -/
theorem step5_unfilled_le {G : Multigraph} {k t : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hmerge : shouldMerge t inp out.X) {rep : ℕ} (hrep : rep ∈ out.X) :
    t * step5Unfilled k inp ≤
      k * ((st.blocks G).card - ((step5State out rep).blocks G).card) := by
  have hcards := step5_blocks_card hpre out hrep
  have hdiff : (st.blocks G).card - ((step5State out rep).blocks G).card = out.X.card - 1 := by
    omega
  rw [hdiff]
  unfold step5Unfilled
  rcases hmerge with h1 | hgt
  · simp [h1]
  · have hle : t * (inp.U.length - 1) ≤ out.X.card - 1 := by
      have h1 : t * (inp.U.length - 1) ≤ t * inp.U.length := Nat.mul_le_mul_left t (Nat.sub_le _ _)
      omega
    calc t * (k * (inp.U.length - 1))
        = k * (t * (inp.U.length - 1)) := Nat.mul_left_comm t k _
      _ ≤ k * (out.X.card - 1) := Nat.mul_le_mul_left k hle

/-- **Lemma 4.5 for one merge** (Section 4.3): if `2t ≥ n` or `G` has no dense set,
and `st.deficit G k = 0` right before a Step 5 merge, then `|U| = 1`. -/
theorem step5_exact_unit_U {G : Multigraph} (hG : G.IsValid) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {st : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hmerge : shouldMerge t inp out.X) (hdef : st.deficit G k = 0)
    (hexact : G.n ≤ 2 * t ∨ ∀ S ⊆ Finset.range G.n, ¬ G.IsDense k t S) :
    inp.U.length = 1 := by
  by_contra hne1
  have hU_ge2 : 2 ≤ inp.U.length := by have := hpre.U_length_pos; omega
  have hgt : t * inp.U.length < out.X.card := hmerge.resolve_left hne1
  have hX_sub : out.X ⊆ st.blocks G := out.X_sub_active.trans hpre.activeBlocks_sub_blocks
  rcases hexact with h2t | hnoDense
  · have hX_le_n : out.X.card ≤ G.n :=
      (Finset.card_le_card hX_sub).trans State.blocks_card_le_n
    have hmul : 2 * t ≤ t * inp.U.length := by
      calc 2 * t = t * 2 := Nat.mul_comm 2 t
        _ ≤ t * inp.U.length := Nat.mul_le_mul_left t hU_ge2
    omega
  · let R := st.regionVerts G out.X
    have hR_sub : R ⊆ Finset.range G.n := by
      intro v hv
      exact Finset.mem_range.mpr (State.mem_regionVerts_iff.mp hv).1
    have hX_le_R : out.X.card ≤ R.card := by
      rw [State.regionVerts_card]
      calc out.X.card = ∑ _b ∈ out.X, 1 := by simp
        _ ≤ ∑ b ∈ out.X, (st.blockVerts G b).card := Finset.sum_le_sum fun b hb =>
            Finset.card_pos.mpr (State.blockVerts_nonempty_of_mem_blocks (hX_sub hb))
    have hU_le_X : inp.U.length ≤ out.X.card := by
      rw [← hpre.U_toFinset_card]
      exact Finset.card_le_card out.U_sub_X
    -- Stored edges inside R count to k * (|R| - |X|)
    have hstored_sum : (out.X.biUnion st.stored).card = k * (R.card - out.X.card) := by
      have hbi : (out.X.biUnion st.stored).card = ∑ b ∈ out.X, (st.stored b).card := by
        apply Finset.card_biUnion
        intro b₁ hb₁ b₂ hb₂ hne
        exact hpre.valid_state.stored_disjoint (hX_sub hb₁) (hX_sub hb₂) hne
      rw [hbi]
      have hsum_eq : ∑ b ∈ out.X, (st.stored b).card =
          k * ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        exact hpre.valid_state.stored_eq_all_of_deficit_zero hG hdef (hX_sub hb)
      have hsum_sub : ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) + out.X.card = R.card := by
        rw [State.regionVerts_card]
        calc ∑ b ∈ out.X, ((st.blockVerts G b).card - 1) + out.X.card
            = ∑ b ∈ out.X, (((st.blockVerts G b).card - 1) + 1) := by
                rw [Finset.sum_add_distrib]; simp
          _ = ∑ b ∈ out.X, (st.blockVerts G b).card := by
              apply Finset.sum_congr rfl
              intro b hb
              have := Finset.card_pos.mpr (State.blockVerts_nonempty_of_mem_blocks (hX_sub hb))
              omega
      rw [hsum_eq]
      congr 1
      omega
    have hstored_disj : Disjoint (out.X.biUnion st.stored) (insideColoredEdges out) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_biUnion.mp hj1 with ⟨b, hbX, hjb⟩
      exact Finset.disjoint_left.mp (hpre.disj_edges_allStored hG)
        (Finset.mem_filter.mp hj2).1 (Finset.mem_biUnion.mpr ⟨b, hX_sub hbX, hjb⟩)
    have hsub_ind : out.X.biUnion st.stored ∪ insideColoredEdges out ⊆
        (Finset.range G.m).filter fun j => G.IsInside R j := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range]
      rcases Finset.mem_union.mp hj with hst' | hic
      · rcases Finset.mem_biUnion.mp hst' with ⟨b, hbX, hjb⟩
        refine ⟨hpre.valid_state.stored_lt_m b (hX_sub hbX) j hjb, ?_⟩
        rcases isInside_iff.mp (hpre.valid_state.stored_inside b (hX_sub hbX) j hjb) with
          ⟨e, he, h1, h2⟩
        exact isInside_iff.mpr ⟨e, he,
          State.mem_regionVerts_iff.mpr ⟨(State.mem_blockVerts_iff.mp h1).1,
            (State.mem_blockVerts_iff.mp h1).2 ▸ hbX⟩,
          State.mem_regionVerts_iff.mpr ⟨(State.mem_blockVerts_iff.mp h2).1,
            (State.mem_blockVerts_iff.mp h2).2 ▸ hbX⟩⟩
      · have hf := Finset.mem_filter.mp hic
        refine ⟨?_, ?_⟩
        · rcases Finset.mem_union.mp hf.1 with hold | hnew
          · exact hpre.oldEdges_lt_m j hold
          · exact hpre.newEdges_lt_m j hnew
        · rcases edgeInsideBlocks_iff.mp hf.2.1 with ⟨e, he, h1, h2⟩
          have hval := hG e (List.mem_of_getElem? he)
          exact isInside_iff.mpr ⟨e, he,
            State.mem_regionVerts_iff.mpr ⟨hval.1, h1⟩,
            State.mem_regionVerts_iff.mpr ⟨hval.2.1, h2⟩⟩
    have hind_ge : k * (R.card - inp.U.length) ≤ G.inducedEdges R := by
      rw [inducedEdges_eq_card_filter]
      calc k * (R.card - inp.U.length)
          = k * (R.card - out.X.card) + k * (out.X.card - inp.U.length) := by
              rw [← Nat.mul_add]; congr 1; omega
        _ = (out.X.biUnion st.stored).card + (insideColoredEdges out).card := by
              rw [hstored_sum, (lemma_4_1_2 hpre out).2]
        _ = (out.X.biUnion st.stored ∪ insideColoredEdges out).card :=
              (Finset.card_union_of_disjoint hstored_disj).symm
        _ ≤ ((Finset.range G.m).filter fun j => G.IsInside R j).card := Finset.card_le_card hsub_ind
    have hnd : ¬ G.IsDense k t R := hnoDense R hR_sub
    unfold Multigraph.IsDense at hnd
    push Not at hnd
    have hq_ge : ((k * (R.card - inp.U.length) : ℕ) : ℚ) ≤ (G.inducedEdges R : ℚ) :=
      Nat.cast_le.mpr hind_ge
    have hq_le : ((k * (R.card - inp.U.length) : ℕ) : ℚ) ≤
        (k : ℚ) * (1 - 1 / (t : ℚ)) * (R.card : ℚ) := hq_ge.trans hnd
    have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hcast_sub : ((k * (R.card - inp.U.length) : ℕ) : ℚ) =
        (k : ℚ) * ((R.card : ℚ) - (inp.U.length : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (hU_le_X.trans hX_le_R)]
    rw [hcast_sub] at hq_le
    -- Multiply by t / k > 0: t * (|R| - |U|) ≤ (t - 1) * |R|, hence |R| ≤ t * |U|
    have hq_cancel : ((R.card : ℚ) - (inp.U.length : ℚ)) ≤ (1 - 1 / (t : ℚ)) * (R.card : ℚ) := by
      nlinarith
    have hq_mul : (t : ℚ) * ((R.card : ℚ) - (inp.U.length : ℚ)) ≤
        (t : ℚ) * ((1 - 1 / (t : ℚ)) * (R.card : ℚ)) :=
      mul_le_mul_of_nonneg_left hq_cancel (le_of_lt ht_pos)
    have hsimp : (t : ℚ) * ((1 - 1 / (t : ℚ)) * (R.card : ℚ)) =
        ((t : ℚ) - 1) * (R.card : ℚ) := by
      have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
      rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel ht_ne]
    rw [hsimp] at hq_mul
    have hR_le_q : (R.card : ℚ) ≤ (t : ℚ) * (inp.U.length : ℚ) := by linarith
    have hR_le : R.card ≤ t * inp.U.length := by
      exact_mod_cast (show (R.card : ℚ) ≤ ((t * inp.U.length : ℕ) : ℚ) by
        push_cast; exact hR_le_q)
    omega

/-! ### Lemma 4.3, Case 3: Step 5 (merge) -/

/-- **Lemma 4.3, Step 5 (Merge)** (Section 4.2): when `shouldMerge t inp out.X`,
merging `X` into any representative `rep ∈ out.X` satisfies `CallPost` with
`unfilled = k * (|U| - 1)`. -/
theorem lemma_4_3_step5 {G : Multigraph} (hG : G.IsValid) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {st : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hmerge : shouldMerge t inp out.X) {rep : ℕ} (hrep : rep ∈ out.X) :
    CallPost G k t st inp (step5State out rep) (step5Ret out) (step5Unfilled k inp) := by
  have hX_sub_act : out.X ⊆ inp.activeBlocks := out.X_sub_active
  have hX_sub : out.X ⊆ st.blocks G := hX_sub_act.trans hpre.activeBlocks_sub_blocks
  have hres_eq : resultingBlocks G st (step5State out rep) inp =
      insert rep (inp.activeBlocks \ out.X) := by
    ext b
    simp only [resultingBlocks, Finset.mem_image, State.mem_regionVerts_iff, step5State,
      Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, ⟨hv, hact⟩, rfl⟩
      split_ifs with hX
      · exact Or.inl rfl
      · exact Or.inr ⟨hact, hX⟩
    · rintro (rfl | ⟨hact, hnotX⟩)
      · rcases State.mem_blocks_iff.mp (hX_sub hrep) with ⟨v, hv, hbv⟩
        exact ⟨v, ⟨hv, hbv ▸ hX_sub_act hrep⟩, by simp [hbv, hrep]⟩
      · rcases State.mem_blocks_iff.mp (hpre.activeBlocks_sub_blocks hact) with ⟨v, hv, hbv⟩
        exact ⟨v, ⟨hv, hbv ▸ hact⟩, by simp [hbv, hnotX]⟩
  have hblk_eq_contract : (step5State out rep).blk = contractMap out.X rep ∘ st.blk := by
    funext v; rfl
  have hvX : ∀ b ∈ st.blocks G, b ∉ out.X → b ≠ rep := fun b _ hnot h => hnot (h ▸ hrep)
  have hunt_col : ∀ j, j ∉ inp.oldEdges ∪ inp.newEdges → out.propCol j = st.col j := by
    intro j hj
    apply out.propCol_eq_of_not_step2
    intro h2
    apply hj
    rcases Finset.mem_union.mp h2 with hold | hstar
    · exact Finset.mem_union_left _ hold
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hstar).1
  have hnewlyStored : (step5State out rep).allStored G \ st.allStored G = insideColoredEdges out := by
    rw [step5_allStored hpre out hrep]
    have hdisj : Disjoint (insideColoredEdges out) (st.allStored G) := by
      rw [Finset.disjoint_left]
      intro j hj
      exact Finset.disjoint_left.mp (hpre.disj_edges_allStored hG) (Finset.mem_filter.mp hj).1
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hnot⟩
      · exact absurd h1 hnot
      · exact h2
    · intro hj
      exact ⟨Or.inr hj, Finset.disjoint_left.mp hdisj hj⟩
  have hcards := step5_blocks_card hpre out hrep
  refine
    { valid_state := step5_validState hG hpre out hrep
      refines := fun u _ v _ h => by simp [step5State, h]
      untouched_blk := fun v _ hnot => by
        have hnotX : st.blk v ∉ out.X := fun h => hnot (hX_sub_act h)
        simp [step5State, hnotX]
      active_maps_into_active := fun v _ hact => by
        dsimp only [step5State]
        split_ifs
        · exact hX_sub_act hrep
        · exact hact
      untouched_stored := fun b _ hnot => by
        have hnotX : b ∉ out.X := fun h => hnot (hX_sub_act h)
        have hne : b ≠ rep := fun h => hnotX (h ▸ hrep)
        simp [step5State, hne, hnotX]
      untouched_col := fun j _ hj => hunt_col j hj
      stored_mono := by rw [step5_allStored hpre out hrep]; exact Finset.subset_union_left
      ret_lt_m := fun j hj => by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hj).1 with hold | hnew
        · exact hpre.oldEdges_lt_m j hold
        · exact hpre.newEdges_lt_m j hnew
      ret_colored := (lemma_4_1_1 hpre out).2
      ret_inside := fun j hj => by
        rw [hres_eq, edgeInsideBlocks_iff]
        have hmem := (Finset.mem_filter.mp hj).1
        have hin : edgeInsideBlocks G st.blk inp.activeBlocks j := by
          rcases Finset.mem_union.mp hmem with hold | hnew
          · exact edgeInsideBlocks_mono Finset.subset_union_left (hpre.oldEdges_inside j hold)
          · exact hpre.newEdges_inside j hnew
        rcases edgeInsideBlocks_iff.mp hin with ⟨e, he, h1, h2⟩
        refine ⟨e, he, ?_, ?_⟩ <;> {
          dsimp only [step5State]
          split_ifs with hX
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨by assumption, hX⟩)
        }
      ret_between := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        have hbet : edgeBetweenBlocks G st.blk j := by
          rcases Finset.mem_union.mp hf.1 with hold | hnew
          · exact hpre.oldEdges_between j hold
          · exact hpre.newEdges_between hG hnew
        rcases edgeBetweenBlocks_iff.mp hbet with ⟨e, he, hne⟩
        rw [edgeBetweenBlocks_iff]
        refine ⟨e, he, ?_⟩
        dsimp only [step5State]
        split_ifs with h1 h2 h2
        · exact absurd (edgeInsideBlocks_iff.mpr ⟨e, he, h1, h2⟩) hf.2
        · exact fun h => h2 (h ▸ hrep)
        · exact fun h => h1 (h.symm ▸ hrep)
        · exact hne
      ret_forest := fun i hi1 hik => by
        dsimp only [step5State, step5Ret]
        rw [show (fun v => if st.blk v ∈ out.X then rep else st.blk v) =
            contractMap out.X rep ∘ st.blk from rfl]
        exact lemma_4_1_3 hG hpre out hvX hi1 hik
      disj_ret_newlyStored := by
        rw [hnewlyStored, Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2.1
      ret_newlyStored_sub := by
        rw [hnewlyStored]
        exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      oldEdges_covered := fun j hj => by
        rw [hnewlyStored, Finset.mem_union]
        by_cases hinX : edgeInsideBlocks G st.blk out.X j
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hj, hinX, ?_⟩)
          have hpos := out.propCol_old_pos hpre hj
          omega
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hj, hinX⟩)
      uncolored_new_inside_block := fun j hj hnot => by
        rw [hnewlyStored, Finset.mem_union] at hnot
        push Not at hnot
        have hinX : edgeInsideBlocks G st.blk out.X j := by
          by_contra hnotX
          exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hj, hnotX⟩)
        have hzero : out.propCol j = 0 := by
          by_contra hne0
          exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hj, hinX, hne0⟩)
        refine ⟨hzero, rep, hres_eq ▸ Finset.mem_insert_self _ _, ?_⟩
        rcases edgeInsideBlocks_iff.mp hinX with ⟨e, he, h1, h2⟩
        exact edgeInsideBlock_iff.mpr ⟨e, he, by simp [step5State, h1], by simp [step5State, h2]⟩
      deficit_eq := step5_deficit_eq hG hpre out hrep
      blocks_card_le := by omega
      unfilled_le := step5_unfilled_le hpre out hmerge hrep
      exact_zero := fun hexact hdef => by
        have hu1 := step5_exact_unit_U hG hk ht hpre out hmerge hdef hexact
        simp [step5Unfilled, hu1] }

end Arboricity.Add

