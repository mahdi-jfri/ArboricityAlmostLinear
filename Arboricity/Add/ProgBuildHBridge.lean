module

public import Arboricity.Add.ProgBuildHDefs
public import Arboricity.Add.Step

/-!
# Bridge between Step 2 builder (`BuildHState`) and `Step2Graph`

This file proves that the Step 2 builder `buildHState` (`Arboricity/Add/ProgBuildHDefs.lean`)
realizes the mathematical Step 2 graph `Step2Graph G st inp` (`Arboricity/Add/Step.lean`):

* `isStep2NewEdge_of_callPre` / `isStep2OldEdge_of_callPre`: `CallPre G k st inp` implies the
  per-edge preconditions of `buildHNewState` and `buildHState`.
* `buildHState_spec`: under `CallPre G k st inp` and duplicate-free listings `oldE`, `newE` of
  `inp.oldEdges` and `inp.newEdges`:
  - `bs.aside` is duplicate-free and represents `setAsideEdges G st inp`;
  - `bs.hEdges.length = 0` iff `starEdges G st inp = ∅` (and then `bs.touched = []`);
  - whenever `0 < bs.hEdges.length`, `bs` yields a `sg : Step2Graph G st inp` with `r = 0`,
    `H = bs.toMultigraph`, `edgeList = bs.edgeMap`, `toBlock v = bs.touched.getD (v - 1) 0`, and
    `bs.hCol = (List.range sg.H.m).map sg.initColor`.
-/

@[expose] public section

namespace Arboricity.Add

theorem isStep2NewEdge_of_callPre {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {e : ℕ} (he : e ∈ inp.newEdges) :
    IsStep2NewEdge G st.blk inp.U.toFinset e := by
  have hlt : e < G.m := hpre.newEdges_lt_m e he
  have hget : G.edges[e]? = some (G.edges.getD e (0, 0)) := by
    rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]
  rcases edgeInsideBlocks_iff.mp (hpre.newEdges_inside e he) with ⟨ep, hep, h1, h2⟩
  have hep_eq : ep = G.edges.getD e (0, 0) := Option.some.inj (hep.symm.trans hget)
  subst hep_eq
  rcases State.mem_blocks_iff.mp (hpre.activeBlocks_sub_blocks h1) with ⟨v1, hv1, hv1eq⟩
  rcases State.mem_blocks_iff.mp (hpre.activeBlocks_sub_blocks h2) with ⟨v2, hv2, hv2eq⟩
  rcases edgeMeetsBlocks_iff.mp (hpre.newEdges_meets_U e he) with ⟨ep', hep', hor⟩
  have hep'_eq : ep' = G.edges.getD e (0, 0) := Option.some.inj (hep'.symm.trans hget)
  subst hep'_eq
  exact ⟨hlt, hv1eq ▸ hpre.valid_state.blk_lt v1 hv1,
    hv2eq ▸ hpre.valid_state.blk_lt v2 hv2, hor⟩

theorem isStep2OldEdge_of_callPre {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {e : ℕ} (he : e ∈ inp.oldEdges) :
    IsStep2OldEdge G st.blk inp.U.toFinset e := by
  have hlt : e < G.m := hpre.oldEdges_lt_m e he
  have hget : G.edges[e]? = some (G.edges.getD e (0, 0)) := by
    rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]
  rcases edgeInsideBlocks_iff.mp (hpre.oldEdges_inside e he) with ⟨ep, hep, h1, h2⟩
  have hep_eq : ep = G.edges.getD e (0, 0) := Option.some.inj (hep.symm.trans hget)
  subst hep_eq
  rcases State.mem_blocks_iff.mp (hpre.oldBlocks_sub h1) with ⟨v1, hv1, hv1eq⟩
  rcases State.mem_blocks_iff.mp (hpre.oldBlocks_sub h2) with ⟨v2, hv2, hv2eq⟩
  have hnotU1 : st.blk (G.edges.getD e (0, 0)).1 ∉ inp.U.toFinset :=
    Finset.disjoint_left.mp hpre.U_disj_oldBlocks h1
  have hnotU2 : st.blk (G.edges.getD e (0, 0)).2 ∉ inp.U.toFinset :=
    Finset.disjoint_left.mp hpre.U_disj_oldBlocks h2
  rcases edgeBetweenBlocks_iff.mp (hpre.oldEdges_between e he) with ⟨ep', hep', hne⟩
  have hep'_eq : ep' = G.edges.getD e (0, 0) := Option.some.inj (hep'.symm.trans hget)
  subst hep'_eq
  exact ⟨hlt, hv1eq ▸ hpre.valid_state.blk_lt v1 hv1,
    hv2eq ▸ hpre.valid_state.blk_lt v2 hv2, hnotU1, hnotU2, hne⟩

private theorem localAdd_getD_of_lt {touched : List ℕ} {b i : ℕ} (hi : i < touched.length) :
    (localAdd touched b).getD i 0 = touched.getD i 0 := by
  unfold localAdd
  by_cases h : b ∈ touched
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
      List.getElem_append_left hi]

theorem edgeInsideBlocks_iff_getD {G : Multigraph} {blk : ℕ → ℕ} {B : Finset ℕ}
    {e : ℕ} (he : e < G.m) :
    edgeInsideBlocks G blk B e ↔
      blk (G.edges.getD e (0, 0)).1 ∈ B ∧ blk (G.edges.getD e (0, 0)).2 ∈ B := by
  rw [edgeInsideBlocks_iff]
  have hget : G.edges[e]? = some (G.edges.getD e (0, 0)) := by
    rw [List.getElem?_eq_getElem he, List.getD_eq_getElem _ _ he]
  constructor
  · rintro ⟨ep, hep, h1, h2⟩
    have := Option.some.inj (hep.symm.trans hget); subst this; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, hget, h1, h2⟩

private theorem buildHNewState_lists {G : Multigraph} {blk : ℕ → ℕ} {U : Finset ℕ}
    {newE : List ℕ} (hlt : ∀ e ∈ newE, e < G.m) :
    let stN := buildHNewState G blk U newE
    stN.edgeMap = newE.filter (fun e => decide (¬ edgeInsideBlocks G blk U e)) ∧
    stN.aside = newE.filter (fun e => decide (edgeInsideBlocks G blk U e)) := by
  unfold buildHNewState
  suffices ∀ (s : BuildHState),
      (newE.foldl (stepNewEdge G blk U) s).edgeMap =
        s.edgeMap ++ newE.filter (fun e => decide (¬ edgeInsideBlocks G blk U e)) ∧
      (newE.foldl (stepNewEdge G blk U) s).aside =
        s.aside ++ newE.filter (fun e => decide (edgeInsideBlocks G blk U e)) by
    simpa [BuildHState.empty] using this BuildHState.empty
  induction newE with
  | nil => intro s; simp
  | cons e rest ih =>
    intro s
    have he : e < G.m := hlt e (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < G.m := fun x hx => hlt x (List.mem_cons_of_mem e hx)
    simp only [List.foldl_cons, List.filter_cons]
    obtain ⟨hm, ha⟩ := ih hrest (stepNewEdge G blk U s e)
    rw [hm, ha]
    unfold stepNewEdge
    dsimp only
    have hins : edgeInsideBlocks G blk U e ↔
        blk (G.edges.getD e (0, 0)).1 ∈ U ∧ blk (G.edges.getD e (0, 0)).2 ∈ U :=
      edgeInsideBlocks_iff_getD he
    by_cases h1 : blk (G.edges.getD e (0, 0)).1 ∈ U
    · by_cases h2 : blk (G.edges.getD e (0, 0)).2 ∈ U
      · have htrue : edgeInsideBlocks G blk U e := hins.2 ⟨h1, h2⟩
        simp only [h1, h2, htrue, ↓reduceIte, decide_true, not_true_eq_false, decide_false,
          Bool.false_eq_true, List.append_assoc, List.singleton_append, and_self]
      · have hfalse : ¬ edgeInsideBlocks G blk U e := fun h => h2 (hins.1 h).2
        simp only [h1, h2, hfalse, ↓reduceIte, not_false_eq_true, decide_true, decide_false,
          Bool.false_eq_true, List.append_assoc, List.singleton_append, and_self]
    · have hfalse : ¬ edgeInsideBlocks G blk U e := fun h => h1 (hins.1 h).1
      simp only [h1, hfalse, ↓reduceIte, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, List.append_assoc, List.singleton_append, and_self]

private theorem foldl_stepOldEdge_lists (G : Multigraph) (col blk : ℕ → ℕ)
    (oldE : List ℕ) (s : BuildHState) :
    (oldE.foldl (stepOldEdge G col blk) s).edgeMap = s.edgeMap ++ oldE ∧
    (oldE.foldl (stepOldEdge G col blk) s).aside = s.aside := by
  induction oldE generalizing s with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hm, ha⟩ := ih (stepOldEdge G col blk s e)
    rw [hm, ha]
    simp [stepOldEdge, List.append_assoc]

/-- Relational invariant connecting an intermediate `BuildHState` to `Step2Graph G st inp`. -/
private structure BuildHStep2Rel (G : Multigraph) (st : State) (inp : CallInput)
    (bs : BuildHState) : Prop where
  len_col : bs.hCol.length = bs.hEdges.length
  len_map : bs.edgeMap.length = bs.hEdges.length
  touched_sub : ∀ b ∈ bs.touched, b ∈ touchedBlocks G st inp
  edges_rel : ∀ (idx : ℕ) (hi : idx < bs.edgeMap.length),
    ∃ e, G.edges[bs.edgeMap[idx]]? = some e ∧
      let p := bs.hEdges[idx]'(len_map ▸ hi)
      p.1 < bs.touched.length + 1 ∧ p.2 < bs.touched.length + 1 ∧
      ((p.1 = 0 ∧ st.blk e.1 ∈ inp.U.toFinset) ∨
        (p.1 ≠ 0 ∧ bs.touched.getD (p.1 - 1) 0 = st.blk e.1)) ∧
      ((p.2 = 0 ∧ st.blk e.2 ∈ inp.U.toFinset) ∨
        (p.2 ≠ 0 ∧ bs.touched.getD (p.2 - 1) 0 = st.blk e.2))
  col_rel : ∀ (idx : ℕ) (hi : idx < bs.edgeMap.length),
    bs.hCol[idx]'(len_col.trans len_map.symm ▸ hi) =
      if bs.edgeMap[idx] ∈ inp.oldEdges then st.col bs.edgeMap[idx] else 0

private theorem buildHStep2Rel_empty (G : Multigraph) (st : State) (inp : CallInput) :
    BuildHStep2Rel G st inp BuildHState.empty where
  len_col := rfl
  len_map := rfl
  touched_sub := by simp [BuildHState.empty]
  edges_rel := fun _ hi => by simp [BuildHState.empty] at hi
  col_rel := fun _ hi => by simp [BuildHState.empty] at hi

private theorem buildHStep2Rel_stepNew {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {bs : BuildHState} (hR : BuildHStep2Rel G st inp bs)
    {e : ℕ} (he : e ∈ inp.newEdges) :
    BuildHStep2Rel G st inp (stepNewEdge G st.blk inp.U.toFinset bs e) := by
  have hlt : e < G.m := hpre.newEdges_lt_m e he
  set ep := G.edges.getD e (0, 0)
  have hget : G.edges[e]? = some ep := by
    rw [List.getElem?_eq_getElem hlt]; congr 1; exact (List.getD_eq_getElem _ _ hlt).symm
  have hnotOld : e ∉ inp.oldEdges := Finset.disjoint_right.mp hpre.disj_oldEdges_newEdges he
  rcases edgeInsideBlocks_iff.mp (hpre.newEdges_inside e he) with ⟨ep1, hep1, hact1, hact2⟩
  have hep1_eq : ep1 = ep := Option.some.inj (hep1.symm.trans hget)
  subst hep1_eq
  rcases edgeMeetsBlocks_iff.mp (hpre.newEdges_meets_U e he) with ⟨ep2, hep2, hmeetU⟩
  have hep2_eq : ep2 = ep := Option.some.inj (hep2.symm.trans hget)
  subst hep2_eq
  unfold stepNewEdge; dsimp only
  change BuildHStep2Rel G st inp
    (if st.blk ep.1 ∈ inp.U.toFinset then
      if st.blk ep.2 ∈ inp.U.toFinset then { bs with aside := bs.aside ++ [e] }
      else
        { bs with
          touched := localAdd bs.touched (st.blk ep.2)
          hEdges := bs.hEdges ++ [(0, localIdOf bs.touched (st.blk ep.2))]
          hCol := bs.hCol ++ [0]
          edgeMap := bs.edgeMap ++ [e] }
    else
      { bs with
        touched := localAdd bs.touched (st.blk ep.1)
        hEdges := bs.hEdges ++ [(localIdOf bs.touched (st.blk ep.1), 0)]
        hCol := bs.hCol ++ [0]
        edgeMap := bs.edgeMap ++ [e] })
  by_cases h1 : st.blk ep.1 ∈ inp.U.toFinset
  · by_cases h2 : st.blk ep.2 ∈ inp.U.toFinset
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨hR.len_col, hR.len_map, hR.touched_sub, hR.edges_rel, hR.col_rel⟩
    · simp only [h1, h2, ↓reduceIte]
      have hstar : e ∈ starEdges G st inp := Finset.mem_filter.mpr
        ⟨he, fun h => h2 ((edgeInsideBlocks_iff_getD hlt).mp h).2⟩
      have hbv_old : st.blk ep.2 ∈ inp.oldBlocks :=
        (Finset.mem_union.mp hact2).resolve_right h2
      have hbv_touched : st.blk ep.2 ∈ touchedBlocks G st inp :=
        Finset.mem_filter.mpr ⟨hbv_old, e, Finset.mem_union_right _ hstar,
          edgeMeetsBlocks_iff.mpr ⟨ep, hget, Or.inr (Finset.mem_singleton_self _)⟩⟩
      have hlv_pos := localIdOf_pos bs.touched (st.blk ep.2)
      have hlv_le := localIdOf_le_length bs.touched (st.blk ep.2)
      have hle_len := length_le_localAdd bs.touched (st.blk ep.2)
      refine
        { len_col := by simp [hR.len_col]
          len_map := by simp [hR.len_map]
          touched_sub := fun b hb => by
            unfold localAdd at hb
            by_cases hm : st.blk ep.2 ∈ bs.touched
            · simp only [hm, ↓reduceIte] at hb; exact hR.touched_sub b hb
            · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hb
              rcases hb with hb | rfl
              · exact hR.touched_sub b hb
              · exact hbv_touched
          edges_rel := fun idx hi => ?_
          col_rel := fun idx hi => ?_ }
      · dsimp only at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt_idx : idx < bs.edgeMap.length
        · rcases hR.edges_rel idx hlt_idx with ⟨e0, he0, hp1lt, hp2lt, hp1, hp2⟩
          refine ⟨e0, ?_, ?_⟩
          · rw [List.getElem_append_left hlt_idx]; exact he0
          · have hlt_ed : idx < bs.hEdges.length := hR.len_map ▸ hlt_idx
            rw [List.getElem_append_left hlt_ed]
            refine ⟨by omega, by omega, ?_, ?_⟩
            · rcases hp1 with h | ⟨hne, hget1⟩
              · exact Or.inl h
              · exact Or.inr ⟨hne, by rw [localAdd_getD_of_lt (by omega), hget1]⟩
            · rcases hp2 with h | ⟨hne, hget2⟩
              · exact Or.inl h
              · exact Or.inr ⟨hne, by rw [localAdd_getD_of_lt (by omega), hget2]⟩
        · have hidx_eq : idx = bs.edgeMap.length := by omega
          subst hidx_eq
          refine ⟨ep, ?_, ?_⟩
          · rw [List.getElem_append_right (le_refl _)]; simpa using hget
          · have hge_ed : bs.hEdges.length ≤ bs.edgeMap.length := by rw [hR.len_map]
            rw [List.getElem_append_right hge_ed]
            simp only [hR.len_map, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨by omega, by omega, Or.inl ⟨trivial, h1⟩,
              Or.inr ⟨by omega, localAdd_getElem_localIdOf bs.touched (st.blk ep.2)⟩⟩
      · dsimp only at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt_idx : idx < bs.edgeMap.length
        · have hlt_c : idx < bs.hCol.length := by rw [hR.len_col, ← hR.len_map]; exact hlt_idx
          rw [List.getElem_append_left hlt_c, List.getElem_append_left hlt_idx]
          exact hR.col_rel idx hlt_idx
        · have hidx_eq : idx = bs.edgeMap.length := by omega
          subst hidx_eq
          have hge_c : bs.hCol.length ≤ bs.edgeMap.length := by rw [hR.len_col, ← hR.len_map]
          rw [List.getElem_append_right hge_c, List.getElem_append_right (le_refl _)]
          simp [hR.len_col, hR.len_map, hnotOld]
  · simp only [h1, ↓reduceIte]
    have h2 : st.blk ep.2 ∈ inp.U.toFinset := hmeetU.resolve_left h1
    have hstar : e ∈ starEdges G st inp := Finset.mem_filter.mpr
      ⟨he, fun h => h1 ((edgeInsideBlocks_iff_getD hlt).mp h).1⟩
    have hbu_old : st.blk ep.1 ∈ inp.oldBlocks :=
      (Finset.mem_union.mp hact1).resolve_right h1
    have hbu_touched : st.blk ep.1 ∈ touchedBlocks G st inp :=
      Finset.mem_filter.mpr ⟨hbu_old, e, Finset.mem_union_right _ hstar,
        edgeMeetsBlocks_iff.mpr ⟨ep, hget, Or.inl (Finset.mem_singleton_self _)⟩⟩
    have hlu_pos := localIdOf_pos bs.touched (st.blk ep.1)
    have hlu_le := localIdOf_le_length bs.touched (st.blk ep.1)
    have hle_len := length_le_localAdd bs.touched (st.blk ep.1)
    refine
      { len_col := by simp [hR.len_col]
        len_map := by simp [hR.len_map]
        touched_sub := fun b hb => by
          unfold localAdd at hb
          by_cases hm : st.blk ep.1 ∈ bs.touched
          · simp only [hm, ↓reduceIte] at hb; exact hR.touched_sub b hb
          · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact hR.touched_sub b hb
            · exact hbu_touched
        edges_rel := fun idx hi => ?_
        col_rel := fun idx hi => ?_ }
    · dsimp only at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt_idx : idx < bs.edgeMap.length
      · rcases hR.edges_rel idx hlt_idx with ⟨e0, he0, hp1lt, hp2lt, hp1, hp2⟩
        refine ⟨e0, ?_, ?_⟩
        · rw [List.getElem_append_left hlt_idx]; exact he0
        · have hlt_ed : idx < bs.hEdges.length := hR.len_map ▸ hlt_idx
          rw [List.getElem_append_left hlt_ed]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rcases hp1 with h | ⟨hne, hget1⟩
            · exact Or.inl h
            · exact Or.inr ⟨hne, by rw [localAdd_getD_of_lt (by omega), hget1]⟩
          · rcases hp2 with h | ⟨hne, hget2⟩
            · exact Or.inl h
            · exact Or.inr ⟨hne, by rw [localAdd_getD_of_lt (by omega), hget2]⟩
      · have hidx_eq : idx = bs.edgeMap.length := by omega
        subst hidx_eq
        refine ⟨ep, ?_, ?_⟩
        · rw [List.getElem_append_right (le_refl _)]; simpa using hget
        · have hge_ed : bs.hEdges.length ≤ bs.edgeMap.length := by rw [hR.len_map]
          rw [List.getElem_append_right hge_ed]
          simp only [hR.len_map, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨by omega, by omega,
            Or.inr ⟨by omega, localAdd_getElem_localIdOf bs.touched (st.blk ep.1)⟩,
            Or.inl ⟨trivial, h2⟩⟩
    · dsimp only at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt_idx : idx < bs.edgeMap.length
      · have hlt_c : idx < bs.hCol.length := by rw [hR.len_col, ← hR.len_map]; exact hlt_idx
        rw [List.getElem_append_left hlt_c, List.getElem_append_left hlt_idx]
        exact hR.col_rel idx hlt_idx
      · have hidx_eq : idx = bs.edgeMap.length := by omega
        subst hidx_eq
        have hge_c : bs.hCol.length ≤ bs.edgeMap.length := by rw [hR.len_col, ← hR.len_map]
        rw [List.getElem_append_right hge_c, List.getElem_append_right (le_refl _)]
        simp [hR.len_col, hR.len_map, hnotOld]

private theorem buildHStep2Rel_stepOld {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {bs : BuildHState} (hR : BuildHStep2Rel G st inp bs)
    {e : ℕ} (he : e ∈ inp.oldEdges) :
    BuildHStep2Rel G st inp (stepOldEdge G st.col st.blk bs e) := by
  have hlt : e < G.m := hpre.oldEdges_lt_m e he
  set ep := G.edges.getD e (0, 0)
  have hget : G.edges[e]? = some ep := by
    rw [List.getElem?_eq_getElem hlt]; congr 1; exact (List.getD_eq_getElem _ _ hlt).symm
  rcases edgeInsideBlocks_iff.mp (hpre.oldEdges_inside e he) with ⟨ep1, hep1, hold1, hold2⟩
  have hep1_eq : ep1 = ep := Option.some.inj (hep1.symm.trans hget)
  subst hep1_eq
  have hbu_touched : st.blk ep.1 ∈ touchedBlocks G st inp :=
    Finset.mem_filter.mpr ⟨hold1, e, Finset.mem_union_left _ he,
      edgeMeetsBlocks_iff.mpr ⟨ep, hget, Or.inl (Finset.mem_singleton_self _)⟩⟩
  have hbv_touched : st.blk ep.2 ∈ touchedBlocks G st inp :=
    Finset.mem_filter.mpr ⟨hold2, e, Finset.mem_union_left _ he,
      edgeMeetsBlocks_iff.mpr ⟨ep, hget, Or.inr (Finset.mem_singleton_self _)⟩⟩
  unfold stepOldEdge; dsimp only
  set t1 := localAdd bs.touched (st.blk ep.1)
  have ht1_len : t1.length = (localAdd bs.touched (st.blk ep.1)).length := rfl
  change BuildHStep2Rel G st inp
    { bs with
      touched := localAdd t1 (st.blk ep.2)
      hEdges := bs.hEdges ++ [(localIdOf bs.touched (st.blk ep.1), localIdOf t1 (st.blk ep.2))]
      hCol := bs.hCol ++ [st.col e]
      edgeMap := bs.edgeMap ++ [e] }
  have hlu_pos := localIdOf_pos bs.touched (st.blk ep.1)
  have hlu_le := localIdOf_le_length bs.touched (st.blk ep.1)
  have h1_ge := length_le_localAdd bs.touched (st.blk ep.1)
  have hlv_pos := localIdOf_pos t1 (st.blk ep.2)
  have hlv_le := localIdOf_le_length t1 (st.blk ep.2)
  have h2_ge := length_le_localAdd t1 (st.blk ep.2)
  have ht1_sub : ∀ b ∈ t1, b ∈ touchedBlocks G st inp := by
    intro b hb; unfold t1 localAdd at hb
    by_cases hm : st.blk ep.1 ∈ bs.touched
    · simp only [hm, ↓reduceIte] at hb; exact hR.touched_sub b hb
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hR.touched_sub b hb
      · exact hbu_touched
  refine
    { len_col := by simp [hR.len_col]
      len_map := by simp [hR.len_map]
      touched_sub := fun b hb => by
        unfold localAdd at hb
        by_cases hm : st.blk ep.2 ∈ t1
        · simp only [hm, ↓reduceIte] at hb; exact ht1_sub b hb
        · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact ht1_sub b hb
          · exact hbv_touched
      edges_rel := fun idx hi => ?_
      col_rel := fun idx hi => ?_ }
  · dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt_idx : idx < bs.edgeMap.length
    · rcases hR.edges_rel idx hlt_idx with ⟨e0, he0, hp1lt, hp2lt, hp1, hp2⟩
      refine ⟨e0, ?_, ?_⟩
      · rw [List.getElem_append_left hlt_idx]; exact he0
      · have hlt_ed : idx < bs.hEdges.length := hR.len_map ▸ hlt_idx
        rw [List.getElem_append_left hlt_ed]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rcases hp1 with h | ⟨hne, hget1⟩
          · exact Or.inl h
          · refine Or.inr ⟨hne, ?_⟩
            rw [localAdd_getD_of_lt (by omega), localAdd_getD_of_lt (by omega), hget1]
        · rcases hp2 with h | ⟨hne, hget2⟩
          · exact Or.inl h
          · refine Or.inr ⟨hne, ?_⟩
            rw [localAdd_getD_of_lt (by omega), localAdd_getD_of_lt (by omega), hget2]
    · have hidx_eq : idx = bs.edgeMap.length := by omega
      subst hidx_eq
      refine ⟨ep, ?_, ?_⟩
      · rw [List.getElem_append_right (le_refl _)]; simpa using hget
      · have hge_ed : bs.hEdges.length ≤ bs.edgeMap.length := by rw [hR.len_map]
        rw [List.getElem_append_right hge_ed]
        simp only [hR.len_map, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨by omega, by omega, Or.inr ⟨by omega, ?_⟩,
          Or.inr ⟨by omega, localAdd_getElem_localIdOf t1 (st.blk ep.2)⟩⟩
        rw [localAdd_getD_of_lt (by omega)]
        exact localAdd_getElem_localIdOf bs.touched (st.blk ep.1)
  · dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt_idx : idx < bs.edgeMap.length
    · have hlt_c : idx < bs.hCol.length := by rw [hR.len_col, ← hR.len_map]; exact hlt_idx
      rw [List.getElem_append_left hlt_c, List.getElem_append_left hlt_idx]
      exact hR.col_rel idx hlt_idx
    · have hidx_eq : idx = bs.edgeMap.length := by omega
      subst hidx_eq
      have hge_c : bs.hCol.length ≤ bs.edgeMap.length := by rw [hR.len_col, ← hR.len_map]
      rw [List.getElem_append_right hge_c, List.getElem_append_right (le_refl _)]
      simp [hR.len_col, hR.len_map, he]

/-- Under `CallPre G k st inp` with `oldE` and `newE` duplicate-free listings of `inp.oldEdges`
and `inp.newEdges`, `bs := buildHState G st.col st.blk inp.U.toFinset oldE newE` sets aside
`setAsideEdges G st inp`, detects `starEdges G st inp = ∅`, and otherwise constructs a
`sg : Step2Graph G st inp` with `r = 0`, `H = bs.toMultigraph`, `edgeList = bs.edgeMap`,
`toBlock v = bs.touched.getD (v - 1) 0`, and `bs.hCol = (List.range sg.H.m).map sg.initColor`. -/
theorem buildHState_spec {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {oldE newE : List ℕ}
    (hold_nd : oldE.Nodup) (hold_fin : oldE.toFinset = inp.oldEdges)
    (hnew_nd : newE.Nodup) (hnew_fin : newE.toFinset = inp.newEdges) :
    let bs := buildHState G st.col st.blk inp.U.toFinset oldE newE
    bs.aside.Nodup ∧ bs.aside.toFinset = setAsideEdges G st inp ∧
    ((bs.hEdges.length = 0 ∧ starEdges G st inp = ∅ ∧ bs.touched = []) ∨
     (∃ sg : Step2Graph G st inp,
        0 < bs.hEdges.length ∧ (starEdges G st inp).Nonempty ∧
        sg.H = bs.toMultigraph ∧ sg.r = 0 ∧ sg.edgeList = bs.edgeMap ∧
        sg.toBlock = (fun v => bs.touched.getD (v - 1) 0) ∧
        bs.hCol = (List.range sg.H.m).map sg.initColor)) := by
  intro bs
  have hnewAll : ∀ e ∈ newE, IsStep2NewEdge G st.blk inp.U.toFinset e := fun e he =>
    isStep2NewEdge_of_callPre hpre (hnew_fin ▸ List.mem_toFinset.2 he)
  have holdAll : ∀ e ∈ oldE, IsStep2OldEdge G st.blk inp.U.toFinset e := fun e he =>
    isStep2OldEdge_of_callPre hpre (hold_fin ▸ List.mem_toFinset.2 he)
  have hnew_lt : ∀ e ∈ newE, e < G.m := fun e he => (hnewAll e he).1
  obtain ⟨hIN, _⟩ := buildHNewState_inv hnewAll
  obtain ⟨hI, _⟩ := buildHState_inv (col := st.col) hnewAll holdAll
  have hI_len_map : bs.edgeMap.length = bs.hEdges.length := hI.len_map
  have hI_len_col : bs.hCol.length = bs.hEdges.length := hI.len_col
  have hI_nodup : bs.touched.Nodup := hI.nodup
  obtain ⟨hN_map, hN_aside⟩ := buildHNewState_lists (blk := st.blk) (U := inp.U.toFinset) hnew_lt
  have haside_nd : (buildHNewState G st.blk inp.U.toFinset newE).aside.Nodup := by
    rw [hN_aside]; exact hnew_nd.filter _
  have haside_fin : (buildHNewState G st.blk inp.U.toFinset newE).aside.toFinset =
      setAsideEdges G st inp := by
    rw [hN_aside]; ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, setAsideEdges,
      Finset.mem_filter, ← hnew_fin]
  have hN_map_fin : (buildHNewState G st.blk inp.U.toFinset newE).edgeMap.toFinset =
      starEdges G st inp := by
    rw [hN_map]; ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, starEdges,
      Finset.mem_filter, ← hnew_fin]
  have hN_rel : BuildHStep2Rel G st inp (buildHNewState G st.blk inp.U.toFinset newE) := by
    unfold buildHNewState
    suffices ∀ (es : List ℕ) (s : BuildHState),
        (∀ e ∈ es, e ∈ inp.newEdges) → BuildHStep2Rel G st inp s →
        BuildHStep2Rel G st inp (es.foldl (stepNewEdge G st.blk inp.U.toFinset) s) from
      this newE BuildHState.empty (fun e he => hnew_fin ▸ List.mem_toFinset.2 he)
        (buildHStep2Rel_empty G st inp)
    intro es; induction es with
    | nil => intro s _ hR; exact hR
    | cons e rest ih =>
      intro s hes hR
      exact ih _ (fun x hx => hes x (List.mem_cons_of_mem e hx))
        (buildHStep2Rel_stepNew hpre hR (hes e (List.mem_cons_self ..)))
  by_cases h0 : (buildHNewState G st.blk inp.U.toFinset newE).hEdges.length = 0
  · have hbs_eq : bs = buildHNewState G st.blk inp.U.toFinset newE := by
      simp only [bs, buildHState, h0, ↓reduceIte]
    rw [hbs_eq]
    refine ⟨haside_nd, haside_fin, Or.inl ⟨h0, ?_, ?_⟩⟩
    · rw [← hN_map_fin]
      have hnil : (buildHNewState G st.blk inp.U.toFinset newE).edgeMap = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hIN.len_map, h0])
      simp [hnil]
    · exact List.eq_nil_of_length_eq_zero (by have := hIN.touched_le; omega)
  · have hbs_eq : bs = oldE.foldl (stepOldEdge G st.col st.blk)
        (buildHNewState G st.blk inp.U.toFinset newE) := by
      simp only [bs, buildHState, h0, ↓reduceIte]
    obtain ⟨hB_map, hB_aside⟩ := foldl_stepOldEdge_lists G st.col st.blk oldE
      (buildHNewState G st.blk inp.U.toFinset newE)
    rw [← hbs_eq] at hB_map hB_aside
    have hB_rel : BuildHStep2Rel G st inp bs := by
      rw [hbs_eq]
      suffices ∀ (es : List ℕ) (s : BuildHState),
          (∀ e ∈ es, e ∈ inp.oldEdges) → BuildHStep2Rel G st inp s →
          BuildHStep2Rel G st inp (es.foldl (stepOldEdge G st.col st.blk) s) from
        this oldE _ (fun e he => hold_fin ▸ List.mem_toFinset.2 he) hN_rel
      intro es; induction es with
      | nil => intro s _ hR; exact hR
      | cons e rest ih =>
        intro s hes hR
        exact ih _ (fun x hx => hes x (List.mem_cons_of_mem e hx))
          (buildHStep2Rel_stepOld hpre hR (hes e (List.mem_cons_self ..)))
    have hpos : 0 < bs.hEdges.length := by
      have h1 : bs.edgeMap.length = (buildHNewState G st.blk inp.U.toFinset newE).edgeMap.length +
          oldE.length := by rw [hB_map, List.length_append]
      have h2 := hIN.len_map
      omega
    have hstar_ne : (starEdges G st inp).Nonempty := by
      rw [← hN_map_fin]
      have hne : (buildHNewState G st.blk inp.U.toFinset newE).edgeMap ≠ [] := by
        intro hnil; have := congrArg List.length hnil; rw [hIN.len_map] at this; exact h0 this
      rcases List.exists_mem_of_ne_nil _ hne with ⟨e, he⟩
      exact ⟨e, List.mem_toFinset.2 he⟩
    have hmap_nd : bs.edgeMap.Nodup := by
      rw [hB_map]
      refine List.nodup_append.2 ⟨by rw [hN_map]; exact hnew_nd.filter _, hold_nd, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hx_new : x ∈ inp.newEdges :=
        (Finset.mem_filter.mp (hN_map_fin ▸ List.mem_toFinset.2 hx)).1
      have hx_old : x ∈ inp.oldEdges := hold_fin ▸ List.mem_toFinset.2 hy
      exact Finset.disjoint_left.mp hpre.disj_oldEdges_newEdges hx_old hx_new
    have hmap_fin : bs.edgeMap.toFinset = step2Edges G st inp := by
      rw [hB_map, List.toFinset_append, hN_map_fin, hold_fin, step2Edges, Finset.union_comm]
    let sg : Step2Graph G st inp :=
      { H := bs.toMultigraph
        r := 0
        edgeList := bs.edgeMap
        toBlock := fun v => bs.touched.getD (v - 1) 0
        r_lt := by simp [BuildHState.toMultigraph]
        edgeList_nodup := hmap_nd
        edgeList_toFinset := hmap_fin
        edges_length := hI_len_map.symm
        toBlock_mem := fun v hv hne => by
          simp only [BuildHState.toMultigraph] at hv
          have hlt' : v - 1 < bs.touched.length := by omega
          rw [List.getD_eq_getElem _ _ hlt']
          exact hB_rel.touched_sub _ (List.getElem_mem hlt')
        toBlock_inj := fun v₁ hv₁ v₂ hv₂ hne₁ hne₂ heq => by
          simp only [BuildHState.toMultigraph] at hv₁ hv₂
          have h1 : v₁ - 1 < bs.touched.length := by omega
          have h2 : v₂ - 1 < bs.touched.length := by omega
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
          have hinj := (List.nodup_iff_injective_getElem.1 hI_nodup)
            (a₁ := ⟨v₁ - 1, h1⟩) (a₂ := ⟨v₂ - 1, h2⟩) heq
          simp only [Fin.mk.injEq] at hinj; omega
        edges_rel := hB_rel.edges_rel }
    have hcol_eq : bs.hCol = (List.range sg.H.m).map sg.initColor := by
      refine List.ext_getElem
        (by simp [sg, BuildHState.toMultigraph, Multigraph.m]; exact hI_len_col)
        fun idx h1 h2 => ?_
      have hi : idx < bs.edgeMap.length := by rw [hI_len_map, ← hI_len_col]; exact h1
      rw [hB_rel.col_rel idx hi]
      simp only [List.getElem_map, List.getElem_range, Step2Graph.initColor, sg,
        List.getElem?_eq_getElem hi]
    exact ⟨hB_aside ▸ haside_nd, hB_aside ▸ haside_fin,
      Or.inr ⟨sg, hpos, hstar_ne, rfl, rfl, rfl, rfl, hcol_eq⟩⟩

end Arboricity.Add
