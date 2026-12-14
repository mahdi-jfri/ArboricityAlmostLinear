module

public import Arboricity.Add.Step
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Properties of one step (Lemma 4.1)

This file proves **Lemma 4.1** (Section 4.2) for any outcome `Step2Outcome` of
Steps 2 and 3:

* `lemma_4_1_1`: every missing edge lies inside `X` and meets `U`, and every old or new edge with
  an endpoint outside `X` gets a proposed color in `1..k`.
* `lemma_4_1_2`: in each color `1 ≤ i ≤ k`, the edges from Step 2 with proposed color `i` inside
  `X` form a forest on `X` with `|X| - |U|` edges (`k(|X| - |U|)` edges across all colors).
* `lemma_4_1_3`: in each color `1 ≤ i ≤ k`, contracting `X` to any vertex `vX` outside
  `st.blocks G \ X` turns the edges from Step 2 with proposed color `i` and at most one endpoint
  in `X` into a forest.
* `lemma_4_1`: combines all three parts.
-/

public section

namespace Arboricity.Add

open Multigraph

private theorem step2_star_inside_iff {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range sg.H.n) (hrS : sg.r ∈ S)
    {idx : ℕ} (hi : idx < sg.edgeList.length) :
    sg.H.IsInside S idx ↔
      edgeInsideBlocks G st.blk ((S.erase sg.r).image sg.toBlock ∪ inp.U.toFinset) sg.edgeList[idx] := by
  let X := (S.erase sg.r).image sg.toBlock ∪ inp.U.toFinset
  rcases sg.edges_rel idx hi with ⟨e, he, hp1lt, hp2lt, hp1, hp2⟩
  have hget : sg.H.edges[idx]? = some (sg.H.edges[idx]'(sg.edges_length ▸ hi)) :=
    List.getElem?_eq_getElem (sg.edges_length ▸ hi)
  have hpt : ∀ (p : ℕ) (hplt : p < sg.H.n) (b : ℕ),
      ((p = sg.r ∧ b ∈ inp.U.toFinset) ∨ (p ≠ sg.r ∧ sg.toBlock p = b)) →
      (p ∈ S ↔ b ∈ X) := by
    intro p hplt b hrel
    rcases hrel with ⟨rfl, hbU⟩ | ⟨hnr, htb⟩
    · exact ⟨fun _ => Finset.mem_union_right _ hbU, fun _ => hrS⟩
    · constructor
      · intro hpS
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hnr, hpS⟩, htb⟩)
      · intro hbX
        have hbold := (Finset.mem_filter.mp (sg.toBlock_mem p hplt hnr)).1
        have hnotU : b ∉ inp.U.toFinset :=
          Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb ▸ hbold)
        have hmem := (Finset.mem_union.mp hbX).resolve_right hnotU
        rcases Finset.mem_image.mp hmem with ⟨q, hq, hqb⟩
        rw [Finset.mem_erase] at hq
        have hqlt : q < sg.H.n := Finset.mem_range.mp (hS_sub hq.2)
        have hpq : p = q := sg.toBlock_inj p hplt q hqlt hnr hq.1 (htb.trans hqb.symm)
        exact hpq ▸ hq.2
  rw [isInside_iff, edgeInsideBlocks_iff]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    rw [hget] at hp; cases hp
    exact ⟨e, he, (hpt _ hp1lt _ hp1).mp h1, (hpt _ hp2lt _ hp2).mp h2⟩
  · rintro ⟨e', he', h1, h2⟩
    rw [he] at he'; cases he'
    exact ⟨sg.H.edges[idx]'(sg.edges_length ▸ hi), hget,
      (hpt _ hp1lt _ hp1).mpr h1, (hpt _ hp2lt _ hp2).mpr h2⟩

/-- **Lemma 4.1(1)** (Section 4.2): Every missing edge lies inside `X` and meets
`U`. Every old or new edge with an endpoint outside `X` gets a proposed color in Step 2. -/
theorem lemma_4_1_1 {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) :
    (∀ j ∈ missingEdges out, edgeInsideBlocks G st.blk out.X j ∧
        edgeMeetsBlocks G st.blk inp.U.toFinset j) ∧
    (∀ j ∈ outsideEdges G st inp out.X, 1 ≤ out.propCol j ∧ out.propCol j ≤ k) := by
  constructor
  · intro j hj
    have hnew : j ∈ inp.newEdges := (Finset.mem_filter.mp hj).1
    have hzero : out.propCol j = 0 := (Finset.mem_filter.mp hj).2
    refine ⟨?_, hpre.newEdges_meets_U j hnew⟩
    cases out with
    | noStar hno =>
      by_contra hnotIn
      have hstar : j ∈ starEdges G st inp := Finset.mem_filter.mpr ⟨hnew, hnotIn⟩
      rw [hno] at hstar
      exact Finset.notMem_empty j hstar
    | star _ sg c' S hstar =>
      by_cases hinU : edgeInsideBlocks G st.blk inp.U.toFinset j
      · exact edgeInsideBlocks_mono Finset.subset_union_right hinU
      · have hmem : j ∈ sg.edgeList :=
          sg.edgeList_mem_step2.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnew, hinU⟩))
        rcases List.mem_iff_getElem.mp hmem with ⟨idx, hi, rfl⟩
        dsimp only [Step2Outcome.propCol] at hzero
        rw [liftColor_getElem sg.edgeList_nodup c' st.col hi] at hzero
        have hinS := hstar.uncolored_inside idx (by rw [Multigraph.m, sg.edges_length]; exact hi) hzero
        exact (step2_star_inside_iff hpre sg hstar.subset hstar.root_mem hi).mp hinS
  · intro j hj
    have hmem : j ∈ inp.oldEdges ∪ inp.newEdges := (Finset.mem_filter.mp hj).1
    have hnotX : ¬ edgeInsideBlocks G st.blk out.X j := (Finset.mem_filter.mp hj).2
    refine ⟨?_, out.propCol_le_k hpre hmem⟩
    rcases Finset.mem_union.mp hmem with hold | hnew
    · exact out.propCol_old_pos hpre hold
    · by_contra hlt
      have hzero : out.propCol j = 0 := by omega
      cases out with
      | noStar hno =>
        have hnotU : ¬ edgeInsideBlocks G st.blk inp.U.toFinset j := hnotX
        have hstar : j ∈ starEdges G st inp := Finset.mem_filter.mpr ⟨hnew, hnotU⟩
        rw [hno] at hstar
        exact Finset.notMem_empty j hstar
      | star _ sg c' S hstar =>
        have hnotU : ¬ edgeInsideBlocks G st.blk inp.U.toFinset j := fun h =>
          hnotX (edgeInsideBlocks_mono Finset.subset_union_right h)
        have hmemL : j ∈ sg.edgeList :=
          sg.edgeList_mem_step2.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnew, hnotU⟩))
        rcases List.mem_iff_getElem.mp hmemL with ⟨idx, hi, rfl⟩
        dsimp only [Step2Outcome.propCol] at hzero
        rw [liftColor_getElem sg.edgeList_nodup c' st.col hi] at hzero
        have hinS := hstar.uncolored_inside idx (by rw [Multigraph.m, sg.edges_length]; exact hi) hzero
        exact hnotX ((step2_star_inside_iff hpre sg hstar.subset hstar.root_mem hi).mp hinS)

/-- **Lemma 4.1(2)** (Section 4.2): In each color `1 ≤ i ≤ k`, the edges from
Step 2 with proposed color `i` inside `X` form a forest on `X` with `|X| - |U|` edges. Across all
`k` colors, there are `k(|X| - |U|)` such edges. -/
theorem lemma_4_1_2 {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) :
    (∀ i, 1 ≤ i → i ≤ k →
      (G.mapVerts st.blk).IsForest {j | j ∈ insideColoredEdges out ∧ out.propCol j = i} ∧
      ((insideColoredEdges out).filter fun j => out.propCol j = i).card =
        out.X.card - inp.U.length) ∧
    (insideColoredEdges out).card = k * (out.X.card - inp.U.length) := by
  have hperColor : ∀ i, 1 ≤ i → i ≤ k →
      (G.mapVerts st.blk).IsForest {j | j ∈ insideColoredEdges out ∧ out.propCol j = i} ∧
      ((insideColoredEdges out).filter fun j => out.propCol j = i).card =
        out.X.card - inp.U.length := by
    intro i hi1 hik
    cases out with
    | noStar hno =>
      have hempty : insideColoredEdges (Step2Outcome.noStar (k := k) hno) = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        unfold insideColoredEdges at hj
        rw [Finset.mem_filter] at hj
        rcases hj with ⟨hjmem, hinU, hne⟩
        rcases Finset.mem_union.mp hjmem with hold | hnew
        · rcases edgeInsideBlocks_iff.mp hinU with ⟨e, he, hu, _⟩
          exact hpre.oldEdges_not_meets_U hold (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl hu⟩)
        · exact hne (hpre.newEdges_uncolored j hnew)
      rw [hempty]
      refine ⟨?_, ?_⟩
      · dsimp only [Step2Outcome.propCol]
        have hset : {j | j ∈ (∅ : Finset ℕ) ∧ st.col j = i} = ∅ := by ext j; simp
        rw [hset]
        exact isForest_empty _
      · simp [Step2Outcome.X, hpre.U_toFinset_card]
    | star hne sg c' S hstar =>
      let X := (S.erase sg.r).image sg.toBlock ∪ inp.U.toFinset
      have hcard_X : X.card = (S.card - 1) + inp.U.length := by
        have hdisj : Disjoint ((S.erase sg.r).image sg.toBlock) inp.U.toFinset := by
          rw [Finset.disjoint_left]
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
          rw [Finset.mem_erase] at hv
          have hvlt : v < sg.H.n := Finset.mem_range.mp (hstar.subset hv.2)
          exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks
            (Finset.mem_filter.mp (sg.toBlock_mem v hvlt hv.1)).1
        have hinj : Set.InjOn sg.toBlock (S.erase sg.r : Set ℕ) := by
          intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_coe, Finset.mem_erase] at hv₁ hv₂
          exact sg.toBlock_inj v₁ (Finset.mem_range.mp (hstar.subset hv₁.2))
            v₂ (Finset.mem_range.mp (hstar.subset hv₂.2)) hv₁.1 hv₂.1 heq
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
          Finset.card_erase_of_mem hstar.root_mem, hpre.U_toFinset_card]
      have hX_sub_U : X.card - inp.U.length = S.card - 1 := by omega
      let FiH := sg.H.edgesIn {idx | c' idx = i} S
      have h22 := lemma_2_2 (sg.isValid hpre) hstar.colors_off.1 hstar.tight i hi1 hik
      have hFiH_card : FiH.card = S.card - 1 := h22.2
      let FiG := (insideColoredEdges (Step2Outcome.star hne sg c' S hstar)).filter
        fun j => liftColor sg.edgeList c' st.col j = i
      have hmem_FiG_iff : ∀ j, j ∈ FiG ↔
          ∃ (idx : ℕ) (hi : idx < sg.edgeList.length), idx ∈ FiH ∧ sg.edgeList[idx] = j := by
        intro j
        dsimp only [FiG, FiH]
        rw [Finset.mem_filter, insideColoredEdges, Finset.mem_filter]
        simp only [Step2Outcome.X, Step2Outcome.propCol, mem_edgesIn, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hmem, hinX, hne'⟩, hcol⟩
          have hnotU : ¬ edgeInsideBlocks G st.blk inp.U.toFinset j := by
            intro hinU
            rcases Finset.mem_union.mp hmem with hold | hnew
            · rcases edgeInsideBlocks_iff.mp hinU with ⟨e, he, hu, _⟩
              exact hpre.oldEdges_not_meets_U hold (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl hu⟩)
            · have h0 := Step2Outcome.propCol_setAside_zero hpre
                (Step2Outcome.star hne sg c' S hstar) (Finset.mem_filter.mpr ⟨hnew, hinU⟩)
              exact hne' h0
          have h2 : j ∈ step2Edges G st inp := by
            rcases Finset.mem_union.mp hmem with hold | hnew
            · exact Finset.mem_union_left _ hold
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnew, hnotU⟩)
          rcases List.mem_iff_getElem.mp (sg.edgeList_mem_step2.mpr h2) with ⟨idx, hi, rfl⟩
          rw [liftColor_getElem sg.edgeList_nodup c' st.col hi] at hcol
          exact ⟨idx, hi, ⟨hcol, (step2_star_inside_iff hpre sg hstar.subset hstar.root_mem hi).mpr hinX⟩, rfl⟩
        · rintro ⟨idx, hi, ⟨hcol, hinS⟩, rfl⟩
          have h2 : sg.edgeList[idx] ∈ step2Edges G st inp :=
            sg.edgeList_mem_step2.mp (List.getElem_mem hi)
          have hmem : sg.edgeList[idx] ∈ inp.oldEdges ∪ inp.newEdges := by
            rcases Finset.mem_union.mp h2 with hold | hstar'
            · exact Finset.mem_union_left _ hold
            · exact Finset.mem_union_right _ (Finset.mem_filter.mp hstar').1
          have hinX := (step2_star_inside_iff hpre sg hstar.subset hstar.root_mem hi).mp hinS
          have hlc : liftColor sg.edgeList c' st.col sg.edgeList[idx] = i := by
            rw [liftColor_getElem sg.edgeList_nodup c' st.col hi]; exact hcol
          exact ⟨⟨hmem, hinX, by omega⟩, hlc⟩
      have hcard_eq : FiG.card = FiH.card := by
        refine (Finset.card_bij (fun idx hidx => sg.edgeList[idx]'(by
            have hlt : idx < sg.H.m := (mem_edgesIn.mp hidx).2.lt_m
            exact sg.edges_length ▸ hlt)) ?_ ?_ ?_).symm
        · intro idx hidx
          have hi : idx < sg.edgeList.length := sg.edges_length ▸ (mem_edgesIn.mp hidx).2.lt_m
          exact (hmem_FiG_iff _).mpr ⟨idx, hi, hidx, rfl⟩
        · intro a ha b hb hab
          exact (List.Nodup.getElem_inj_iff sg.edgeList_nodup).mp hab
        · intro j hj
          rcases (hmem_FiG_iff j).mp hj with ⟨idx, hi, hidx, rfl⟩
          exact ⟨idx, hidx, rfl⟩
      refine ⟨?_, ?_⟩
      · have hkeep : ∀ j ∈ sg.edgeList, j < (G.mapVerts (Step2Graph.contractU G st inp)).m := by
          intro j hj; rw [mapVerts_m]; exact sg.edgeList_lt_m hpre hj
        have hF_H : sg.H.IsForest (FiH : Set ℕ) := by
          rw [coe_edgesIn]
          exact h22.1.1
        have hF_contractU : (G.mapVerts (Step2Graph.contractU G st inp)).IsForest (FiG : Set ℕ) := by
          have h1 := (isForest_mapVerts_iff_of_injOn (sg.isValid hpre) (sg.liftVert_injOn hpre)).mpr hF_H
          rw [isForest_of_edges_eq (sg.mapVerts_edges_eq hpre),
            isForest_keepEdges_iff hkeep sg.edgeList_nodup] at h1
          have hset : (FiG : Set ℕ) =
              {j | ∃ (idx : ℕ) (hi : idx < sg.edgeList.length), idx ∈ (FiH : Set ℕ) ∧ sg.edgeList[idx] = j} := by
            ext j; simpa using hmem_FiG_iff j
          rw [hset]
          exact h1
        have hcomp : ((G.mapVerts st.blk).mapVerts (contractMap inp.U.toFinset G.n)).edges =
            (G.mapVerts (Step2Graph.contractU G st inp)).edges := by
          rw [mapVerts_edges_comp]; rfl
        have hF_split : ((G.mapVerts st.blk).mapVerts (contractMap inp.U.toFinset G.n)).IsForest
            (FiG : Set ℕ) := (isForest_of_edges_eq hcomp).mpr hF_contractU
        have hno_loop : ∀ j ∈ (FiG : Set ℕ), ∀ w,
            ¬ ((G.mapVerts st.blk).mapVerts (contractMap inp.U.toFinset G.n)).Joins j w w := by
          intro j hj w hjoin
          rw [joins_of_edges_eq hcomp] at hjoin
          rcases (hmem_FiG_iff j).mp (Finset.mem_coe.mp hj) with ⟨idx, hi, _, rfl⟩
          have hjH : (sg.H.mapVerts sg.liftVert).Joins idx w w := by
            rw [joins_of_edges_eq (sg.mapVerts_edges_eq hpre)]
            exact (keepEdges_joins_iff hkeep).mpr ⟨hi, hjoin⟩
          rcases mapVerts_joins_iff.mp hjH with ⟨a, b, hab, ha, hb⟩
          have hval := hab.endpoints_lt (sg.isValid hpre)
          exact hval.2.2 (sg.liftVert_injOn hpre hval.1 hval.2.1 (ha.trans hb.symm))
        have hres := lemma_2_4_of_no_loop hno_loop (E_in := ∅) (fun _ h => absurd h (Set.notMem_empty _))
          (isForest_empty _) hF_split
        have hset_eq : {j | j ∈ insideColoredEdges (Step2Outcome.star hne sg c' S hstar) ∧
            (Step2Outcome.star hne sg c' S hstar).propCol j = i} = (∅ ∪ (FiG : Set ℕ)) := by
          ext j; simp [FiG, Step2Outcome.propCol]
        rw [hset_eq]
        exact hres
      · change FiG.card = X.card - inp.U.length
        rw [hcard_eq, hFiH_card, hX_sub_U]
  refine ⟨hperColor, ?_⟩
  let colorSet : ℕ → Finset ℕ := fun i => (insideColoredEdges out).filter fun j => out.propCol j = i
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) colorSet := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : (Finset.Icc 1 k).biUnion colorSet = insideColoredEdges out := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_Icc, colorSet, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hj, _⟩; exact hj
    · intro hj
      have hj' := Finset.mem_filter.mp hj
      have hle := out.propCol_le_k hpre hj'.1
      exact ⟨out.propCol j, ⟨by omega, hle⟩, hj, rfl⟩
  calc (insideColoredEdges out).card
      = ((Finset.Icc 1 k).biUnion colorSet).card := by rw [hbi]
    _ = ∑ i ∈ Finset.Icc 1 k, (colorSet i).card := Finset.card_biUnion hdisj
    _ = ∑ _i ∈ Finset.Icc 1 k, (out.X.card - inp.U.length) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact (hperColor i hi.1 hi.2).2
    _ = k * (out.X.card - inp.U.length) := by simp [Nat.card_Icc]

/-- Helper: swapping two natural numbers is injective. -/
private def swapNat (a b x : ℕ) : ℕ :=
  if x = a then b else if x = b then a else x

private theorem swapNat_injective (a b : ℕ) : Function.Injective (swapNat a b) := by
  intro x y h
  unfold swapNat at h
  split_ifs at h <;> omega

/-- Helper for Lemma 4.1(3): forest when `X` is contracted to the fresh vertex `G.n`. -/
private theorem lemma_4_1_3_at_n {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (G.mapVerts (contractMap out.X G.n ∘ st.blk)).IsForest
      {j | j ∈ outsideEdges G st inp out.X ∧ out.propCol j = i} := by
  let Fout : Set ℕ := {j | j ∈ outsideEdges G st inp out.X ∧ out.propCol j = i}
  cases out with
  | noStar hno =>
    have hsub_old : Fout ⊆ {j | j ∈ inp.oldEdges ∧ st.col j = i} := by
      intro j ⟨hjout, hcol⟩
      have hmem := (Finset.mem_filter.mp hjout).1
      have hnotX := (Finset.mem_filter.mp hjout).2
      rcases Finset.mem_union.mp hmem with hold | hnew
      · exact ⟨hold, hcol⟩
      · have hstar : j ∈ starEdges G st inp := Finset.mem_filter.mpr ⟨hnew, hnotX⟩
        rw [hno] at hstar
        exact absurd hstar (Finset.notMem_empty j)
    refine IsForest.mono hsub_old ?_
    refine isForest_of_edgeMap (σ := id) (Set.injOn_id _) (fun _ h => h) ?_
      (hpre.oldEdges_forest i hi1 hik)
    intro j hj u v huv
    obtain ⟨a, b, hab, ha, hb⟩ := mapVerts_joins_iff.mp huv
    have hnotU := hpre.oldEdges_not_meets_U hj.1
    have ha_notU : st.blk a ∉ inp.U.toFinset := fun h =>
      hnotU ((isMeeting_of_joins (mapVerts_joins_of_joins hab)).mpr (Or.inl h))
    have hb_notU : st.blk b ∉ inp.U.toFinset := fun h =>
      hnotU ((isMeeting_of_joins (mapVerts_joins_of_joins hab)).mpr (Or.inr h))
    have ha' : st.blk a = u := by
      simpa [Step2Outcome.X, Function.comp_apply, contractMap, ha_notU] using ha
    have hb' : st.blk b = v := by
      simpa [Step2Outcome.X, Function.comp_apply, contractMap, hb_notU] using hb
    rw [← ha', ← hb']
    exact mapVerts_joins_of_joins hab
  | star hne sg c' S hstar =>
    let outIdx : List ℕ :=
      (List.range sg.edgeList.length).filter fun idx => decide (¬ sg.H.IsInside S idx)
    let outG : List ℕ := outIdx.map fun idx => sg.edgeList.getD idx 0
    have houtIdx_lt : ∀ idx ∈ outIdx, idx < sg.edgeList.length := by
      intro idx hidx
      simp only [outIdx, List.mem_filter, List.mem_range] at hidx
      exact hidx.1
    have houtIdx_nodup : outIdx.Nodup := List.nodup_range.filter _
    have houtIdx_notS : ∀ idx ∈ outIdx, ¬ sg.H.IsInside S idx := by
      intro idx hidx
      simp only [outIdx, List.mem_filter, decide_eq_true_eq] at hidx
      exact hidx.2
    have houtG_lt : ∀ j ∈ outG, j < G.m := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨idx, hidx, rfl⟩
      have hi := houtIdx_lt idx hidx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact sg.edgeList_lt_m hpre (List.getElem_mem hi)
    have houtG_nodup : outG.Nodup := by
      rw [List.nodup_map_iff_inj_on houtIdx_nodup]
      intro a ha b hb hab
      have ha' := houtIdx_lt a ha
      have hb' := houtIdx_lt b hb
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
        List.getElem?_eq_getElem hb', Option.getD_some] at hab
      exact (List.Nodup.getElem_inj_iff sg.edgeList_nodup).mp hab
    have h23 := lemma_2_3_tight (sg.isValid hpre) (fun _ => hstar.root_mem)
      hstar.colors_off.1 hstar.tight i hi1 hik
    have houtIdx_lt_H : ∀ idx ∈ outIdx, idx < sg.H.m := fun idx h => by
      rw [Multigraph.m, sg.edges_length]; exact houtIdx_lt idx h
    let H_out := sg.H.keepEdges outIdx
    have hH_out_len : H_out.edges.length = outIdx.length := keepEdges_m houtIdx_lt_H
    have hH_out_valid : H_out.IsValid := keepEdges_isValid (sg.isValid hpre) outIdx
    have hH_out_c_valid : (H_out.mapVerts (contractMap S sg.r)).IsValid := by
      apply mapVerts_isValid hH_out_valid
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨k', hk', rfl⟩
      have hk_len : k' < outIdx.length := hH_out_len ▸ hk'
      have hget : H_out.edges[k']? = sg.H.edges[outIdx[k']]? := keepEdges_getElem? houtIdx_lt_H hk_len
      rw [List.getElem?_eq_getElem hk'] at hget
      intro hceq
      have hfib : sg.H.InFibre (contractMap S sg.r) outIdx[k'] :=
        inFibre_iff.mpr ⟨_, hget.symm, hceq⟩
      have hinS := (inFibre_contractMap_iff (sg.isValid hpre) (fun _ => hstar.root_mem)).mp hfib
      exact houtIdx_notS _ (List.getElem_mem hk_len) hinS
    have hF_H_out : (H_out.mapVerts (contractMap S sg.r)).IsForest
        {k' | ∃ (hk' : k' < outIdx.length), c' outIdx[k'] = i} := by
      have hkeep1 : ∀ idx ∈ outIdx, idx < (sg.H.mapVerts (contractMap S sg.r)).m := by
        intro idx hidx; rw [mapVerts_m]; exact houtIdx_lt_H idx hidx
      have hcomm : (H_out.mapVerts (contractMap S sg.r)).edges =
          ((sg.H.mapVerts (contractMap S sg.r)).keepEdges outIdx).edges := by
        rw [keepEdges_edges_eq_map hkeep1]
        dsimp only [H_out, mapVerts]
        rw [keepEdges_edges_eq_map houtIdx_lt_H, List.map_map]
        apply List.map_congr_left
        rintro ⟨a, ha⟩ _
        exact (List.getElem_map (f := fun e : ℕ × ℕ => (contractMap S sg.r e.1, contractMap S sg.r e.2))).symm
      rw [isForest_of_edges_eq hcomm, isForest_keepEdges_iff hkeep1 houtIdx_nodup]
      refine h23.mono ?_
      rintro idx ⟨k', hk', ⟨_, hci⟩, rfl⟩
      exact ⟨hci, houtIdx_notS _ (List.getElem_mem hk')⟩
    have hn_le : (H_out.mapVerts (contractMap S sg.r)).n ≤ sg.H.n := by
      apply mapVerts_n_le
      intro v hv
      unfold contractMap
      split_ifs
      · exact sg.r_lt
      · exact hv
    have hF_lifted := (isForest_mapVerts_iff_of_injOn hH_out_c_valid
      ((sg.liftVert_injOn hpre).mono (fun x hx => lt_of_lt_of_le hx hn_le))).mpr hF_H_out
    let X := (S.erase sg.r).image sg.toBlock ∪ inp.U.toFinset
    have hkeepG : ∀ j ∈ outG, j < (G.mapVerts (contractMap X G.n ∘ st.blk)).m := by
      intro j hj; rw [mapVerts_m]; exact houtG_lt j hj
    have hedges_bridge : ((H_out.mapVerts (contractMap S sg.r)).mapVerts sg.liftVert).edges =
        ((G.mapVerts (contractMap X G.n ∘ st.blk)).keepEdges outG).edges := by
      rw [mapVerts_edges_comp, keepEdges_edges_eq_map hkeepG]
      apply List.ext_getElem
      · simp only [mapVerts, List.length_map, List.length_attach, hH_out_len, outG]
      · intro k' h1 h2
        have hk_len : k' < outIdx.length := by simpa [mapVerts, hH_out_len] using h1
        have hidx_lt : outIdx[k'] < sg.edgeList.length := houtIdx_lt _ (List.getElem_mem hk_len)
        rcases sg.edges_rel outIdx[k'] hidx_lt with ⟨e, he, hp1lt, hp2lt, hp1, hp2⟩
        have houtG_len : k' < outG.length := by simpa [outG] using hk_len
        have houtG_k : outG[k'] = sg.edgeList[outIdx[k']] := by
          simp [outG, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
        have hH_k : H_out.edges[k']'(hH_out_len.symm ▸ hk_len) =
            sg.H.edges[outIdx[k']]'(sg.edges_length ▸ hidx_lt) := by
          have hget := keepEdges_getElem? houtIdx_lt_H hk_len
          rw [List.getElem?_eq_getElem (hH_out_len.symm ▸ hk_len),
            List.getElem?_eq_getElem (sg.edges_length ▸ hidx_lt)] at hget
          exact Option.some.inj hget
        have hjm_k : outG[k'] < G.m := houtG_lt _ (List.getElem_mem houtG_len)
        have hG_k : G.edges[outG[k']]'hjm_k = e := by
          have hget := List.getElem?_eq_getElem hjm_k
          have hget' : G.edges[outG[k']]? = some e := by rw [houtG_k]; exact he
          exact Option.some.inj (hget.symm.trans hget')
        have hpt : ∀ (p : ℕ) (hplt : p < sg.H.n) (b : ℕ),
            ((p = sg.r ∧ b ∈ inp.U.toFinset) ∨ (p ≠ sg.r ∧ sg.toBlock p = b)) →
            sg.liftVert (contractMap S sg.r p) = contractMap X G.n b := by
          intro p hplt b hrel
          unfold Step2Graph.liftVert contractMap
          rcases hrel with ⟨rfl, hbU⟩ | ⟨hnr, htb⟩
          · simp [hstar.root_mem, X, hbU]
          · have hb_notU : b ∉ inp.U.toFinset :=
              Finset.disjoint_left.mp hpre.U_disj_oldBlocks
                (htb ▸ (Finset.mem_filter.mp (sg.toBlock_mem p hplt hnr)).1)
            by_cases hpS : p ∈ S
            · have hbX : b ∈ X := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hnr, hpS⟩, htb⟩)
              simp [hpS, hbX]
            · have hb_notX : b ∉ X := by
                intro hbX
                have hm := (Finset.mem_union.mp hbX).resolve_right hb_notU
                rcases Finset.mem_image.mp hm with ⟨q, hq, hqb⟩
                rw [Finset.mem_erase] at hq
                have hpq := sg.toBlock_inj p hplt q (Finset.mem_range.mp (hstar.subset hq.2))
                  hnr hq.1 (htb.trans hqb.symm)
                exact hpS (hpq ▸ hq.2)
              simp [hpS, hnr, hb_notX, htb]
        simp only [mapVerts, List.getElem_map, List.getElem_attach, Function.comp_apply]
        rw [hH_k]
        exact Prod.ext
          ((hpt _ hp1lt _ hp1).trans (congrArg (fun p : ℕ × ℕ => contractMap X G.n (st.blk p.1)) hG_k.symm))
          ((hpt _ hp2lt _ hp2).trans (congrArg (fun p : ℕ × ℕ => contractMap X G.n (st.blk p.2)) hG_k.symm))
    rw [isForest_of_edges_eq hedges_bridge, isForest_keepEdges_iff hkeepG houtG_nodup] at hF_lifted
    refine hF_lifted.mono ?_
    intro j ⟨hjout, hcol⟩
    have hmem := (Finset.mem_filter.mp hjout).1
    have hnotX : ¬ edgeInsideBlocks G st.blk X j := (Finset.mem_filter.mp hjout).2
    have hnotU : ¬ edgeInsideBlocks G st.blk inp.U.toFinset j := fun h =>
      hnotX (edgeInsideBlocks_mono Finset.subset_union_right h)
    have h2 : j ∈ step2Edges G st inp := by
      rcases Finset.mem_union.mp hmem with hold | hnew
      · exact Finset.mem_union_left _ hold
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnew, hnotU⟩)
    rcases List.mem_iff_getElem.mp (sg.edgeList_mem_step2.mpr h2) with ⟨idx, hi, rfl⟩
    have hnotS : ¬ sg.H.IsInside S idx := fun hinS =>
      hnotX ((step2_star_inside_iff hpre sg hstar.subset hstar.root_mem hi).mp hinS)
    have hidx_mem : idx ∈ outIdx := by simp [outIdx, hi, hnotS]
    rcases List.mem_iff_getElem.mp hidx_mem with ⟨k', hk', hk'_eq⟩
    refine ⟨k', by simpa [outG] using hk', ⟨hk', ?_⟩, ?_⟩
    · rw [hk'_eq]
      dsimp only [Step2Outcome.propCol] at hcol
      rw [liftColor_getElem sg.edgeList_nodup c' st.col hi] at hcol
      exact hcol
    · simp [outG, hk'_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **Lemma 4.1(3)** (Section 4.2): In each color `1 ≤ i ≤ k`, contracting `X` to
any vertex `vX` not in `st.blocks G \ X` turns the edges from Step 2 with proposed color `i` and
at most one endpoint in `X` into a forest. -/
theorem lemma_4_1_3 {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {vX : ℕ} (hvX : ∀ b ∈ st.blocks G, b ∉ out.X → b ≠ vX)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (G.mapVerts (contractMap out.X vX ∘ st.blk)).IsForest
      {j | j ∈ outsideEdges G st inp out.X ∧ out.propCol j = i} := by
  have hout_lt_m : ∀ j ∈ outsideEdges G st inp out.X, j < G.m := by
    intro j hj
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hj).1 with hold | hnew
    · exact hpre.oldEdges_lt_m j hold
    · exact hpre.newEdges_lt_m j hnew
  have hout_noloop_Gn : ∀ j ∈ outsideEdges G st inp out.X,
      ¬ G.InFibre (contractMap out.X G.n ∘ st.blk) j := by
    intro j hj hfib
    rcases inFibre_iff.mp hfib with ⟨e, he, hceq⟩
    have hval := hG e (List.mem_of_getElem? he)
    have hnotX : ¬ edgeInsideBlocks G st.blk out.X j := (Finset.mem_filter.mp hj).2
    have hbet : edgeBetweenBlocks G st.blk j := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hj).1 with hold | hnew
      · exact hpre.oldEdges_between j hold
      · exact hpre.newEdges_between hG hnew
    have hne_blk : st.blk e.1 ≠ st.blk e.2 := by
      rcases edgeBetweenBlocks_iff.mp hbet with ⟨e', he', hne⟩
      rw [he] at he'; cases he'; exact hne
    have hlt1 := hpre.valid_state.blk_lt e.1 hval.1
    have hlt2 := hpre.valid_state.blk_lt e.2 hval.2.1
    simp only [Function.comp_apply, contractMap] at hceq
    split_ifs at hceq with h1 h2 h2
    · exact hnotX (edgeInsideBlocks_iff.mpr ⟨e, he, h1, h2⟩)
    · omega
    · omega
    · exact hne_blk hceq
  have hGn := lemma_4_1_3_at_n hpre out hi1 hik
  let outList := (outsideEdges G st inp out.X).toList
  have houtList_nodup : outList.Nodup := Finset.nodup_toList _
  have houtList_lt : ∀ j ∈ outList, j < G.m := fun j hj => hout_lt_m j (Finset.mem_toList.mp hj)
  have hkeepGn : ∀ j ∈ outList, j < (G.mapVerts (contractMap out.X G.n ∘ st.blk)).m := by
    intro j hj; rw [mapVerts_m]; exact houtList_lt j hj
  have hkeepVx : ∀ j ∈ outList, j < (G.mapVerts (contractMap out.X vX ∘ st.blk)).m := by
    intro j hj; rw [mapVerts_m]; exact houtList_lt j hj
  let G_Gn := (G.mapVerts (contractMap out.X G.n ∘ st.blk)).keepEdges outList
  have hG_Gn_len : G_Gn.edges.length = outList.length := keepEdges_m hkeepGn
  have hG_Gn_valid : G_Gn.IsValid := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨k', hk', rfl⟩
    have hk_len : k' < outList.length := hG_Gn_len ▸ hk'
    have hget := keepEdges_getElem? hkeepGn hk_len
    rw [List.getElem?_eq_getElem hk', mapVerts_getElem?] at hget
    have hj_mem : outList[k'] ∈ outsideEdges G st inp out.X := Finset.mem_toList.mp (List.getElem_mem hk_len)
    have hjm := hout_lt_m _ hj_mem
    rw [List.getElem?_eq_getElem hjm, Option.map_some] at hget
    have heq := Option.some.inj hget
    have hval := hG _ (List.getElem_mem hjm)
    rw [heq]
    refine ⟨mapVerts_apply_lt G (contractMap out.X G.n ∘ st.blk) hval.1,
      mapVerts_apply_lt G (contractMap out.X G.n ∘ st.blk) hval.2.1, ?_⟩
    intro hceq
    exact hout_noloop_Gn _ hj_mem (inFibre_iff.mpr ⟨_, List.getElem?_eq_getElem hjm, hceq⟩)
  have hF_keepGn : G_Gn.IsForest {k' | ∃ (hk' : k' < outList.length), out.propCol outList[k'] = i} := by
    rw [isForest_keepEdges_iff hkeepGn houtList_nodup]
    refine hGn.mono ?_
    rintro j ⟨k', hk', ⟨_, hcol⟩, rfl⟩
    exact ⟨Finset.mem_toList.mp (List.getElem_mem hk'), hcol⟩
  have hF_swap := (isForest_mapVerts_iff_of_inj hG_Gn_valid (swapNat_injective G.n vX)).mpr hF_keepGn
  have hswap_edges : (G_Gn.mapVerts (swapNat G.n vX)).edges =
      ((G.mapVerts (contractMap out.X vX ∘ st.blk)).keepEdges outList).edges := by
    rw [keepEdges_edges_eq_map hkeepVx]
    apply List.ext_getElem
    · simp only [mapVerts, List.length_map, List.length_attach, hG_Gn_len]
    · intro k' h1 h2
      have hk_len : k' < outList.length := by simpa [mapVerts, hG_Gn_len] using h1
      have hjm := houtList_lt _ (List.getElem_mem hk_len)
      have hval := hG _ (List.getElem_mem hjm)
      have hG_Gn_k : G_Gn.edges[k']'(hG_Gn_len.symm ▸ hk_len) =
          (contractMap out.X G.n (st.blk G.edges[outList[k']].1),
           contractMap out.X G.n (st.blk G.edges[outList[k']].2)) := by
        have hget := keepEdges_getElem? hkeepGn hk_len
        rw [List.getElem?_eq_getElem (hG_Gn_len.symm ▸ hk_len), mapVerts_getElem?,
          List.getElem?_eq_getElem hjm, Option.map_some] at hget
        exact Option.some.inj hget
      have hpt : ∀ v < G.n,
          swapNat G.n vX (contractMap out.X G.n (st.blk v)) = contractMap out.X vX (st.blk v) := by
        intro v hv
        unfold swapNat contractMap
        by_cases hX : st.blk v ∈ out.X
        · simp [hX]
        · have hlt := hpre.valid_state.blk_lt v hv
          have hne_n : st.blk v ≠ G.n := by omega
          have hne_vX : st.blk v ≠ vX := hvX _ (State.mem_blocks_iff.mpr ⟨v, hv, rfl⟩) hX
          simp [hX, hne_n, hne_vX]
      simp only [mapVerts, List.getElem_map, List.getElem_attach, Function.comp_apply]
      rw [hG_Gn_k]
      exact Prod.ext (hpt _ hval.1) (hpt _ hval.2.1)
  rw [isForest_of_edges_eq hswap_edges, isForest_keepEdges_iff hkeepVx houtList_nodup] at hF_swap
  refine hF_swap.mono ?_
  intro j ⟨hjout, hcol⟩
  rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hjout) with ⟨k', hk', rfl⟩
  exact ⟨k', hk', ⟨hk', hcol⟩, rfl⟩

/-- **Lemma 4.1** (Properties of one step, Section 4.2): combines
parts (1), (2), and (3). -/
theorem lemma_4_1 {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) :
    ((∀ j ∈ missingEdges out, edgeInsideBlocks G st.blk out.X j ∧
        edgeMeetsBlocks G st.blk inp.U.toFinset j) ∧
      (∀ j ∈ outsideEdges G st inp out.X, 1 ≤ out.propCol j ∧ out.propCol j ≤ k)) ∧
    ((∀ i, 1 ≤ i → i ≤ k →
        (G.mapVerts st.blk).IsForest {j | j ∈ insideColoredEdges out ∧ out.propCol j = i} ∧
        ((insideColoredEdges out).filter fun j => out.propCol j = i).card =
          out.X.card - inp.U.length) ∧
      (insideColoredEdges out).card = k * (out.X.card - inp.U.length)) ∧
    (∀ vX, (∀ b ∈ st.blocks G, b ∉ out.X → b ≠ vX) → ∀ i, 1 ≤ i → i ≤ k →
      (G.mapVerts (contractMap out.X vX ∘ st.blk)).IsForest
        {j | j ∈ outsideEdges G st inp out.X ∧ out.propCol j = i}) :=
  ⟨lemma_4_1_1 hpre out, lemma_4_1_2 hpre out,
    fun _ hvX _ hi1 hik => lemma_4_1_3 hG hpre out hvX hi1 hik⟩

end Arboricity.Add
