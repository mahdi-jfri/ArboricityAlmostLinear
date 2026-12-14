module

public import Arboricity.Add.State
public import Arboricity.Graph.Answers
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One recursive step (Steps 1--6) of Section 4

This file formalizes Steps 1--6 of the recursive procedure in Section 4.1:

* `setAsideEdges`, `starEdges`, `step2Edges`, `touchedBlocks`: the new edges inside `U`, the
  remaining star edges joining `U` to old blocks, the edges placed in `H`, and the old blocks
  meeting them.
* `Step2Graph`: any local vertex numbering and duplicate-free edge list forming the multigraph `H`
  on `r` and the touched old blocks, together with its canonical construction
  (`canonicalStep2Graph`), its Theorem 3 preconditions (`isValid`, `isColoringOff`), and its size
  bounds (`m_le_sum`, `m_le_G`, `n_le`).
* `Step2Outcome`: the outcome of Steps 2 and 3 (either no remaining star edges with `S = {r}`, or
  any `IsStarAnswer` on a `Step2Graph`), defining `propCol` and `X = (S \ {r}) ∪ U`.
* `missingEdges`, `shouldMerge`, `firstHalf`, `secondHalf`, `outsideEdges`, `insideColoredEdges`,
  and the transition definitions for Steps 4, 5, and 6.
-/

@[expose] public section

namespace Arboricity.Add

open Multigraph

/-! ### Step 2 edge subsets and the identified multigraph `H` -/

/-- New edges with both endpoints in `U`, set aside in Step 2. -/
def setAsideEdges (G : Multigraph) (st : State) (inp : CallInput) : Finset ℕ :=
  inp.newEdges.filter fun j => edgeInsideBlocks G st.blk inp.U.toFinset j

/-- Remaining new edges after setting aside edges inside `U`; each joins `U` to an old block. -/
def starEdges (G : Multigraph) (st : State) (inp : CallInput) : Finset ℕ :=
  inp.newEdges.filter fun j => ¬ edgeInsideBlocks G st.blk inp.U.toFinset j

/-- All edges placed in `H` in Step 2: the old edges and the remaining star edges. -/
def step2Edges (G : Multigraph) (st : State) (inp : CallInput) : Finset ℕ :=
  inp.oldEdges ∪ starEdges G st inp

/-- The old blocks meeting at least one edge of `step2Edges`. -/
def touchedBlocks (G : Multigraph) (st : State) (inp : CallInput) : Finset ℕ :=
  inp.oldBlocks.filter fun b => ∃ j ∈ step2Edges G st inp, edgeMeetsBlocks G st.blk {b} j

/-- Local vertex numbering and edge list for the Step 2 multigraph `H` on `r` and the old blocks
meeting an edge of `step2Edges` (Section 4.1, Step 2; Section 4.4). -/
structure Step2Graph (G : Multigraph) (st : State) (inp : CallInput) where
  /-- The multigraph `H` passed to Theorem 3. -/
  H : Multigraph
  /-- The temporary vertex `r` representing `U`. -/
  r : ℕ
  /-- Duplicate-free list of original edge indices of `G` forming `H.edges`. -/
  edgeList : List ℕ
  /-- Map sending each non-`r` vertex `< H.n` of `H` to its old block in `G`. -/
  toBlock : ℕ → ℕ
  r_lt : r < H.n
  edgeList_nodup : edgeList.Nodup
  edgeList_toFinset : edgeList.toFinset = step2Edges G st inp
  edges_length : H.edges.length = edgeList.length
  toBlock_mem : ∀ v < H.n, v ≠ r → toBlock v ∈ touchedBlocks G st inp
  toBlock_inj : ∀ v₁ < H.n, ∀ v₂ < H.n, v₁ ≠ r → v₂ ≠ r → toBlock v₁ = toBlock v₂ → v₁ = v₂
  edges_rel : ∀ (idx : ℕ) (hi : idx < edgeList.length),
    ∃ e, G.edges[edgeList[idx]]? = some e ∧
      let p := H.edges[idx]'(edges_length ▸ hi)
      p.1 < H.n ∧ p.2 < H.n ∧
      ((p.1 = r ∧ st.blk e.1 ∈ inp.U.toFinset) ∨ (p.1 ≠ r ∧ toBlock p.1 = st.blk e.1)) ∧
      ((p.2 = r ∧ st.blk e.2 ∈ inp.U.toFinset) ∨ (p.2 ≠ r ∧ toBlock p.2 = st.blk e.2))

namespace Step2Graph

/-- Initial coloring of `H - r` passed to Theorem 3: old edges keep their colors in `st`, and star
edges (incident to `r`) are uncolored (`0`). -/
def initColor {G : Multigraph} {st : State} {inp : CallInput}
    (sg : Step2Graph G st inp) (idx : ℕ) : ℕ :=
  match sg.edgeList[idx]? with
  | some j => if j ∈ inp.oldEdges then st.col j else 0
  | none => 0

/-- Vertex map sending `r` to the fresh vertex `G.n` and each `v ≠ r` to `sg.toBlock v`. -/
def liftVert {G : Multigraph} {st : State} {inp : CallInput}
    (sg : Step2Graph G st inp) (x : ℕ) : ℕ :=
  if x = sg.r then G.n else sg.toBlock x

/-- Vertex map on `G` contracting `U` to `G.n` and mapping other vertices to their current block. -/
def contractU (G : Multigraph) (st : State) (inp : CallInput) (v : ℕ) : ℕ :=
  contractMap inp.U.toFinset G.n (st.blk v)

theorem edgeList_mem_step2 {G : Multigraph} {st : State} {inp : CallInput}
    (sg : Step2Graph G st inp) {j : ℕ} :
    j ∈ sg.edgeList ↔ j ∈ step2Edges G st inp := by
  rw [← sg.edgeList_toFinset, List.mem_toFinset]

theorem edgeList_lt_m {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) {j : ℕ} (hj : j ∈ sg.edgeList) :
    j < G.m := by
  rw [sg.edgeList_mem_step2] at hj
  rcases Finset.mem_union.mp hj with hold | hstar
  · exact hpre.oldEdges_lt_m j hold
  · exact hpre.newEdges_lt_m j (Finset.mem_filter.mp hstar).1

theorem liftVert_injOn {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) :
    Set.InjOn sg.liftVert {x | x < sg.H.n} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  unfold liftVert at hxy
  by_cases hxr : x = sg.r <;> by_cases hyr : y = sg.r
  · exact hxr.trans hyr.symm
  · simp only [hxr, hyr, ↓reduceIte] at hxy
    have hmem := (Finset.mem_filter.mp (sg.toBlock_mem y hy hyr)).1
    have hbl := hpre.oldBlocks_sub hmem
    rcases State.mem_blocks_iff.mp hbl with ⟨v, hv, hv_eq⟩
    have hlt := hv_eq ▸ hpre.valid_state.blk_lt v hv
    omega
  · simp only [hxr, hyr, ↓reduceIte] at hxy
    have hmem := (Finset.mem_filter.mp (sg.toBlock_mem x hx hxr)).1
    have hbl := hpre.oldBlocks_sub hmem
    rcases State.mem_blocks_iff.mp hbl with ⟨v, hv, hv_eq⟩
    have hlt := hv_eq ▸ hpre.valid_state.blk_lt v hv
    omega
  · simp only [hxr, hyr, ↓reduceIte] at hxy
    exact sg.toBlock_inj x hx y hy hxr hyr hxy

/-- Key bridge equation: lifting `H` via `sg.liftVert` yields the exact same edge list as
keeping `sg.edgeList` in `G.mapVerts (contractU G st inp)`. -/
theorem mapVerts_edges_eq {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) :
    (sg.H.mapVerts sg.liftVert).edges =
      ((G.mapVerts (contractU G st inp)).keepEdges sg.edgeList).edges := by
  have hkeep : ∀ j ∈ sg.edgeList, j < (G.mapVerts (contractU G st inp)).m := by
    intro j hj
    rw [mapVerts_m]
    exact sg.edgeList_lt_m hpre hj
  rw [keepEdges_edges_eq_map hkeep]
  apply List.ext_getElem
  · simp [mapVerts, sg.edges_length]
  · intro idx h1 h2
    have hi : idx < sg.edgeList.length := by simpa [mapVerts, sg.edges_length] using h1
    rcases sg.edges_rel idx hi with ⟨e, he, hp1lt, hp2lt, hp1, hp2⟩
    have hjm : sg.edgeList[idx] < G.m := sg.edgeList_lt_m hpre (List.getElem_mem hi)
    have he_eq : G.edges[sg.edgeList[idx]]'hjm = e := by
      have hget := List.getElem?_eq_getElem hjm
      rw [hget] at he
      exact Option.some.inj he
    have h1_eq : sg.liftVert (sg.H.edges[idx]'(sg.edges_length ▸ hi)).1 =
        contractU G st inp e.1 := by
      unfold liftVert contractU contractMap
      rcases hp1 with ⟨hr, hu⟩ | ⟨hnr, htb⟩
      · simp [hr, hu]
      · have hmem := (Finset.mem_filter.mp (sg.toBlock_mem _ hp1lt hnr)).1
        have hnotU : st.blk e.1 ∉ inp.U.toFinset :=
          Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb ▸ hmem)
        simp [hnr, hnotU, htb]
    have h2_eq : sg.liftVert (sg.H.edges[idx]'(sg.edges_length ▸ hi)).2 =
        contractU G st inp e.2 := by
      unfold liftVert contractU contractMap
      rcases hp2 with ⟨hr, hu⟩ | ⟨hnr, htb⟩
      · simp [hr, hu]
      · have hmem := (Finset.mem_filter.mp (sg.toBlock_mem _ hp2lt hnr)).1
        have hnotU : st.blk e.2 ∉ inp.U.toFinset :=
          Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb ▸ hmem)
        simp [hnr, hnotU, htb]
    simp only [mapVerts, List.getElem_map, List.getElem_attach]
    exact Prod.ext
      (h1_eq.trans (congrArg (fun p : ℕ × ℕ => contractU G st inp p.1) he_eq.symm))
      (h2_eq.trans (congrArg (fun p : ℕ × ℕ => contractU G st inp p.2) he_eq.symm))

/-- Every `Step2Graph` is a valid loopless multigraph. -/
theorem isValid {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) : sg.H.IsValid := by
  intro p hp
  rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
  have hi : idx < sg.edgeList.length := sg.edges_length ▸ hidx
  rcases sg.edges_rel idx hi with ⟨e, he, hp1lt, hp2lt, hp1, hp2⟩
  refine ⟨hp1lt, hp2lt, ?_⟩
  intro heq
  have hj_mem : sg.edgeList[idx] ∈ step2Edges G st inp :=
    sg.edgeList_mem_step2.mp (List.getElem_mem hi)
  rcases Finset.mem_union.mp hj_mem with hold | hstar
  · rcases edgeBetweenBlocks_iff.mp (hpre.oldEdges_between _ hold) with ⟨e', he', hne⟩
    rw [he] at he'; cases he'
    have hnotU := hpre.oldEdges_not_meets_U hold
    have hu1 : st.blk e.1 ∉ inp.U.toFinset := fun h =>
      hnotU (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl h⟩)
    have hu2 : st.blk e.2 ∉ inp.U.toFinset := fun h =>
      hnotU (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inr h⟩)
    rcases hp1 with ⟨_, hu⟩ | ⟨_, htb1⟩
    · exact hu1 hu
    · rcases hp2 with ⟨_, hu⟩ | ⟨_, htb2⟩
      · exact hu2 hu
      · rw [heq] at htb1
        exact hne (htb1.symm.trans htb2)
  · have hnotIn : ¬ edgeInsideBlocks G st.blk inp.U.toFinset sg.edgeList[idx] :=
      (Finset.mem_filter.mp hstar).2
    have hmeets : edgeMeetsBlocks G st.blk inp.U.toFinset sg.edgeList[idx] :=
      hpre.newEdges_meets_U _ (Finset.mem_filter.mp hstar).1
    rcases edgeMeetsBlocks_iff.mp hmeets with ⟨e', he', huv⟩
    rw [he] at he'; cases he'
    rcases hp1 with ⟨hr1, hu1⟩ | ⟨hnr1, htb1⟩
    · rcases hp2 with ⟨_, hu2⟩ | ⟨hnr2, _⟩
      · exact hnotIn (edgeInsideBlocks_iff.mpr ⟨e, he, hu1, hu2⟩)
      · exact hnr2 (heq.symm.trans hr1)
    · rcases hp2 with ⟨hr2, _⟩ | ⟨_, htb2⟩
      · exact hnr1 (heq.trans hr2)
      · have h1m := (Finset.mem_filter.mp (sg.toBlock_mem _ hp1lt hnr1)).1
        have h2m := (Finset.mem_filter.mp (sg.toBlock_mem _ hp2lt (heq ▸ hnr1))).1
        rcases huv with h | h
        · exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb1 ▸ h1m) h
        · exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb2 ▸ h2m) h

/-- An edge `idx` of `H` meets `r` iff its corresponding edge `edgeList[idx]` belongs to
`starEdges` (equivalently, not to `oldEdges`). -/
theorem isMeeting_r_iff {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp)
    {idx : ℕ} (hi : idx < sg.edgeList.length) :
    sg.H.IsMeeting {sg.r} idx ↔ sg.edgeList[idx] ∉ inp.oldEdges := by
  rcases sg.edges_rel idx hi with ⟨e, he, hp1lt, hp2lt, hp1, hp2⟩
  have hget : sg.H.edges[idx]? = some (sg.H.edges[idx]'(sg.edges_length ▸ hi)) :=
    List.getElem?_eq_getElem (sg.edges_length ▸ hi)
  rw [isMeeting_iff]
  constructor
  · rintro ⟨p, hp, hpr⟩
    rw [hget] at hp; cases hp
    simp only [Finset.mem_singleton] at hpr
    intro hold
    have hnotU := hpre.oldEdges_not_meets_U hold
    rcases hpr with h1 | h2
    · rcases hp1 with ⟨_, hu1⟩ | ⟨hnr, _⟩
      · exact hnotU (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inl hu1⟩)
      · exact hnr h1
    · rcases hp2 with ⟨_, hu2⟩ | ⟨hnr, _⟩
      · exact hnotU (edgeMeetsBlocks_iff.mpr ⟨e, he, Or.inr hu2⟩)
      · exact hnr h2
  · intro hnotOld
    have hmem := sg.edgeList_mem_step2.mp (List.getElem_mem hi)
    have hstar : sg.edgeList[idx] ∈ starEdges G st inp :=
      (Finset.mem_union.mp hmem).resolve_left hnotOld
    have hmeets := hpre.newEdges_meets_U _ (Finset.mem_filter.mp hstar).1
    rcases edgeMeetsBlocks_iff.mp hmeets with ⟨e', he', huv⟩
    rw [he] at he'; cases he'
    refine ⟨sg.H.edges[idx]'(sg.edges_length ▸ hi), hget, ?_⟩
    simp only [Finset.mem_singleton]
    rcases huv with hu1 | hu2
    · rcases hp1 with ⟨hr1, _⟩ | ⟨hnr1, htb1⟩
      · exact Or.inl hr1
      · have h1m := (Finset.mem_filter.mp (sg.toBlock_mem _ hp1lt hnr1)).1
        exact absurd hu1 (Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb1 ▸ h1m))
    · rcases hp2 with ⟨hr2, _⟩ | ⟨hnr2, htb2⟩
      · exact Or.inr hr2
      · have h2m := (Finset.mem_filter.mp (sg.toBlock_mem _ hp2lt hnr2)).1
        exact absurd hu2 (Finset.disjoint_left.mp hpre.U_disj_oldBlocks (htb2 ▸ h2m))

/-- The initial coloring `sg.initColor` satisfies Theorem 3's precondition `IsColoringOff` on
`H - r`. -/
theorem isColoringOff {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) :
    sg.H.IsColoringOff k sg.initColor {sg.r} := by
  have hm : sg.H.m = sg.edgeList.length := sg.edges_length
  have hkeep : ∀ j ∈ sg.edgeList, j < (G.mapVerts (contractU G st inp)).m := by
    intro j hj; rw [mapVerts_m]; exact sg.edgeList_lt_m hpre hj
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro idx hidx
    have hi : idx < sg.edgeList.length := hm ▸ hidx
    unfold initColor
    rw [List.getElem?_eq_getElem hi]
    dsimp only
    split_ifs with hold
    · exact (hpre.oldEdges_colored _ hold).2
    · exact Nat.zero_le k
  · intro i hi1 hik
    rw [← isForest_mapVerts_iff_of_injOn (sg.isValid hpre) (sg.liftVert_injOn hpre),
      isForest_of_edges_eq (sg.mapVerts_edges_eq hpre),
      isForest_keepEdges_iff hkeep sg.edgeList_nodup]
    have hF_old := hpre.oldEdges_forest i hi1 hik
    have hsub : {j | ∃ (idx : ℕ) (hi : idx < sg.edgeList.length),
        sg.initColor idx = i ∧ sg.edgeList[idx] = j} ⊆ {j | j ∈ inp.oldEdges ∧ st.col j = i} := by
      rintro j ⟨idx, hi, hci, rfl⟩
      unfold initColor at hci
      rw [List.getElem?_eq_getElem hi] at hci
      dsimp only at hci
      split_ifs at hci with hold
      · exact ⟨hold, hci⟩
      · omega
    refine IsForest.mono hsub ?_
    refine isForest_of_edgeMap (σ := id) (Set.injOn_id _) (fun _ h => h) ?_ hF_old
    intro j hj u v huv
    obtain ⟨a, b, hab, ha, hb⟩ := mapVerts_joins_iff.mp huv
    have hnotU := hpre.oldEdges_not_meets_U hj.1
    have ha_notU : st.blk a ∉ inp.U.toFinset := fun h =>
      hnotU ((isMeeting_of_joins (mapVerts_joins_of_joins hab)).mpr (Or.inl h))
    have hb_notU : st.blk b ∉ inp.U.toFinset := fun h =>
      hnotU ((isMeeting_of_joins (mapVerts_joins_of_joins hab)).mpr (Or.inr h))
    have ha' : st.blk a = u := by simpa [contractU, contractMap, ha_notU] using ha
    have hb' : st.blk b = v := by simpa [contractU, contractMap, hb_notU] using hb
    rw [← ha', ← hb']
    exact mapVerts_joins_of_joins hab
  · intro idx hidx
    have hi : idx < sg.edgeList.length := hm ▸ hidx
    rw [sg.isMeeting_r_iff hpre hi, not_not]
    unfold initColor
    rw [List.getElem?_eq_getElem hi]
    dsimp only
    split_ifs with hold
    · have h1 := (hpre.oldEdges_colored _ hold).1
      exact ⟨fun _ => hold, fun _ => by omega⟩
    · exact ⟨fun h => absurd rfl h, fun h => absurd h hold⟩

/-- Edge count bound: `H.m ≤ |oldEdges| + |newEdges|`. -/
theorem m_le_sum {G : Multigraph} {st : State} {inp : CallInput}
    (sg : Step2Graph G st inp) : sg.H.m ≤ inp.oldEdges.card + inp.newEdges.card := by
  have hm : sg.H.m = (step2Edges G st inp).card := by
    rw [Multigraph.m, sg.edges_length, ← List.toFinset_card_of_nodup sg.edgeList_nodup,
      sg.edgeList_toFinset]
  rw [hm]
  calc (step2Edges G st inp).card
      ≤ inp.oldEdges.card + (starEdges G st inp).card := Finset.card_union_le _ _
    _ ≤ inp.oldEdges.card + inp.newEdges.card :=
        Nat.add_le_add_left (Finset.card_filter_le _ _) _

/-- Edge count bound: `H.m ≤ G.m`. -/
theorem m_le_G {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) : sg.H.m ≤ G.m := by
  have hm : sg.H.m = (step2Edges G st inp).card := by
    rw [Multigraph.m, sg.edges_length, ← List.toFinset_card_of_nodup sg.edgeList_nodup,
      sg.edgeList_toFinset]
  rw [hm]
  have hsub : step2Edges G st inp ⊆ Finset.range G.m := by
    intro j hj
    rw [Finset.mem_range]
    exact sg.edgeList_lt_m hpre (sg.edgeList_mem_step2.mpr hj)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Vertex count bound: `H.n ≤ 1 + 2 * H.m` (every vertex other than `r` meets an edge of `H`). -/
theorem n_le {G : Multigraph} {st : State} {inp : CallInput}
    (sg : Step2Graph G st inp) : sg.H.n ≤ 1 + 2 * sg.H.m := by
  let endBlocks : ℕ → Finset ℕ := fun j =>
    match G.edges[j]? with
    | some e => {st.blk e.1, st.blk e.2}
    | none => ∅
  have hsub_touched : touchedBlocks G st inp ⊆ (step2Edges G st inp).biUnion endBlocks := by
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨j, hj, hmeet⟩
    rcases edgeMeetsBlocks_iff.mp hmeet with ⟨e, he, huv⟩
    simp only [Finset.mem_singleton] at huv
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    simp only [endBlocks, he, Finset.mem_insert, Finset.mem_singleton]
    rcases huv with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have htouched_le : (touchedBlocks G st inp).card ≤ 2 * (step2Edges G st inp).card := by
    calc (touchedBlocks G st inp).card
        ≤ ((step2Edges G st inp).biUnion endBlocks).card := Finset.card_le_card hsub_touched
      _ ≤ ∑ j ∈ step2Edges G st inp, (endBlocks j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ step2Edges G st inp, 2 := by
          apply Finset.sum_le_sum
          intro j _
          unfold endBlocks
          cases G.edges[j]? with
          | none => simp
          | some e => exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * (step2Edges G st inp).card := by simp [Nat.mul_comm]
  have hinj : Set.InjOn sg.toBlock ((Finset.range sg.H.n).erase sg.r : Set ℕ) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hv₁ hv₂
    exact sg.toBlock_inj v₁ hv₁.2 v₂ hv₂.2 hv₁.1 hv₂.1 heq
  have himg_sub : ((Finset.range sg.H.n).erase sg.r).image sg.toBlock ⊆ touchedBlocks G st inp := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rw [Finset.mem_erase, Finset.mem_range] at hv
    exact sg.toBlock_mem v hv.2 hv.1
  have herase_card : ((Finset.range sg.H.n).erase sg.r).card = sg.H.n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr sg.r_lt), Finset.card_range]
  have hm : sg.H.m = (step2Edges G st inp).card := by
    rw [Multigraph.m, sg.edges_length, ← List.toFinset_card_of_nodup sg.edgeList_nodup,
      sg.edgeList_toFinset]
  have hle : sg.H.n - 1 ≤ 2 * sg.H.m := by
    calc sg.H.n - 1 = ((Finset.range sg.H.n).erase sg.r).card := herase_card.symm
      _ = (((Finset.range sg.H.n).erase sg.r).image sg.toBlock).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (touchedBlocks G st inp).card := Finset.card_le_card himg_sub
      _ ≤ 2 * (step2Edges G st inp).card := htouched_le
      _ = 2 * sg.H.m := by rw [hm]
  have hr_pos : 1 ≤ sg.H.n := by have := sg.r_lt; omega
  omega

end Step2Graph

/-- Canonical construction of a `Step2Graph` for any call satisfying `CallPre`, proving that the
`Step2Graph` interface is always inhabited. -/
noncomputable def canonicalStep2Graph {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : Step2Graph G st inp := by
  let eList := (step2Edges G st inp).toList
  let bList := (touchedBlocks G st inp).toList
  let mapBlock : ℕ → ℕ := fun b => if b ∈ inp.U.toFinset then 0 else 1 + bList.idxOf b
  let mapEdge : ℕ → ℕ × ℕ := fun j =>
    match G.edges[j]? with
    | some e => (mapBlock (st.blk e.1), mapBlock (st.blk e.2))
    | none => (0, 0)
  have heList_nodup : eList.Nodup := Finset.nodup_toList _
  have heList_finset : eList.toFinset = step2Edges G st inp := by ext x; simp [eList]
  have hbList_nodup : bList.Nodup := Finset.nodup_toList _
  refine
    { H := ⟨1 + bList.length, eList.map mapEdge⟩
      r := 0
      edgeList := eList
      toBlock := fun v => bList.getD (v - 1) 0
      r_lt := by dsimp only; omega
      edgeList_nodup := heList_nodup
      edgeList_toFinset := heList_finset
      edges_length := by simp
      toBlock_mem := fun v hv hne => by
        dsimp only at hv
        have hlt : v - 1 < bList.length := by omega
        have hget : bList.getD (v - 1) 0 = bList[v - 1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hget]
        exact Finset.mem_toList.mp (List.getElem_mem hlt)
      toBlock_inj := fun v₁ hv₁ v₂ hv₂ hne₁ hne₂ heq => by
        dsimp only at hv₁ hv₂
        have h1 : v₁ - 1 < bList.length := by omega
        have h2 : v₂ - 1 < bList.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, Option.getD_some] at heq
        have hidx := (List.Nodup.getElem_inj_iff hbList_nodup).mp heq
        omega
      edges_rel := fun idx hi => by
        have hj_mem : eList[idx] ∈ step2Edges G st inp :=
          Finset.mem_toList.mp (List.getElem_mem hi)
        have hjm : eList[idx] < G.m := by
          rcases Finset.mem_union.mp hj_mem with hold | hstar
          · exact hpre.oldEdges_lt_m _ hold
          · exact hpre.newEdges_lt_m _ (Finset.mem_filter.mp hstar).1
        have he : G.edges[eList[idx]]? = some G.edges[eList[idx]] := List.getElem?_eq_getElem hjm
        have hin : edgeInsideBlocks G st.blk inp.activeBlocks eList[idx] := by
          rcases Finset.mem_union.mp hj_mem with hold | hstar
          · exact edgeInsideBlocks_mono Finset.subset_union_left (hpre.oldEdges_inside _ hold)
          · exact hpre.newEdges_inside _ (Finset.mem_filter.mp hstar).1
        rcases edgeInsideBlocks_iff.mp hin with ⟨e, he', hb1, hb2⟩
        have heq_e : G.edges[eList[idx]] = e := Option.some.inj (he.symm.trans he')
        have hside : ∀ b, b ∈ inp.activeBlocks →
            (∃ j ∈ step2Edges G st inp, edgeMeetsBlocks G st.blk {b} j) →
            mapBlock b < 1 + bList.length ∧
            ((mapBlock b = 0 ∧ b ∈ inp.U.toFinset) ∨
              (mapBlock b ≠ 0 ∧ bList.getD (mapBlock b - 1) 0 = b)) := by
          intro b hb htouch
          unfold mapBlock
          split_ifs with hbU
          · exact ⟨by omega, Or.inl ⟨rfl, hbU⟩⟩
          · have hbOld : b ∈ inp.oldBlocks := (Finset.mem_union.mp hb).resolve_right hbU
            have hbt : b ∈ touchedBlocks G st inp := Finset.mem_filter.mpr ⟨hbOld, htouch⟩
            have hb_mem : b ∈ bList := Finset.mem_toList.mpr hbt
            have hidx_lt : bList.idxOf b < bList.length := List.idxOf_lt_length_of_mem hb_mem
            refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
            have hsub : 1 + bList.idxOf b - 1 = bList.idxOf b := by omega
            rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
              Option.getD_some, List.getElem_idxOf]
        have h1 := hside (st.blk e.1) hb1
          ⟨eList[idx], hj_mem, edgeMeetsBlocks_iff.mpr ⟨e, he', Or.inl (Finset.mem_singleton_self _)⟩⟩
        have h2 := hside (st.blk e.2) hb2
          ⟨eList[idx], hj_mem, edgeMeetsBlocks_iff.mpr ⟨e, he', Or.inr (Finset.mem_singleton_self _)⟩⟩
        refine ⟨e, he', ?_⟩
        simp only [List.getElem_map, mapEdge, he, heq_e]
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩ }

/-! ### Step 2 outcome, Step 3 (`X` and missing edges), and Steps 1, 4, 5, 6 -/

/-- Lift a coloring `c'` on `H` back to edges of `G` via `edgeList`, keeping `base` elsewhere. -/
def liftColor (edgeList : List ℕ) (c' base : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j ∈ edgeList then c' (edgeList.idxOf j) else base j

theorem liftColor_getElem {edgeList : List ℕ} (hnodup : edgeList.Nodup)
    (c' base : ℕ → ℕ) {idx : ℕ} (hi : idx < edgeList.length) :
    liftColor edgeList c' base edgeList[idx] = c' idx := by
  unfold liftColor
  simp only [List.getElem_mem hi, ↓reduceIte, hnodup.idxOf_getElem]

theorem liftColor_of_not_mem {edgeList : List ℕ} (c' base : ℕ → ℕ) {j : ℕ} (hj : j ∉ edgeList) :
    liftColor edgeList c' base j = base j := by
  unfold liftColor
  simp [hj]

/-- The result of Steps 2 and 3 on a call: either no star edge remained (`S = {r}`), or Theorem 3
returned an `IsStarAnswer` `(c', S)` on a `Step2Graph`. -/
inductive Step2Outcome (G : Multigraph) (k : ℕ) (st : State) (inp : CallInput) where
  | noStar (h : starEdges G st inp = ∅)
  | star (hne : (starEdges G st inp).Nonempty) (sg : Step2Graph G st inp)
      (c' : ℕ → ℕ) (S : Finset ℕ) (hstar : sg.H.IsStarAnswer k sg.r c' S)

namespace Step2Outcome

/-- The proposed coloring produced by Step 2 (kept separate until accepted). -/
def propCol {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput} :
    Step2Outcome G k st inp → ℕ → ℕ
  | .noStar _ => st.col
  | .star _ sg c' _ _ => liftColor sg.edgeList c' st.col

/-- The block set `X = (S \ {r}) ∪ U` produced by Step 3 (splitting `r` back into `U`). -/
def X {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput} :
    Step2Outcome G k st inp → Finset ℕ
  | .noStar _ => inp.U.toFinset
  | .star _ sg _ S _ => (S.erase sg.r).image sg.toBlock ∪ inp.U.toFinset

theorem U_sub_X {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : inp.U.toFinset ⊆ out.X := by
  cases out with
  | noStar _ => exact Finset.Subset.refl _
  | star _ _ _ _ _ => exact Finset.subset_union_right

theorem X_sub_active {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : out.X ⊆ inp.activeBlocks := by
  cases out with
  | noStar _ => exact Finset.subset_union_right
  | star _ sg _ S hstar =>
    refine Finset.union_subset ?_ Finset.subset_union_right
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rw [Finset.mem_erase] at hv
    have hvlt : v < sg.H.n := Finset.mem_range.mp (hstar.subset hv.2)
    exact Finset.mem_union_left _ (Finset.mem_filter.mp (sg.toBlock_mem v hvlt hv.1)).1

theorem X_sdiff_U_sub_old {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : out.X \ inp.U.toFinset ⊆ inp.oldBlocks := by
  intro b hb
  rw [Finset.mem_sdiff] at hb
  exact (Finset.mem_union.mp (out.X_sub_active hb.1)).resolve_right hb.2

theorem propCol_eq_of_not_step2 {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) {j : ℕ} (hj : j ∉ step2Edges G st inp) :
    out.propCol j = st.col j := by
  cases out with
  | noStar _ => rfl
  | star _ sg c' _ _ =>
    exact liftColor_of_not_mem c' st.col (fun h => hj (sg.edgeList_mem_step2.mp h))

theorem propCol_le_k {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {j : ℕ} (hj : j ∈ inp.oldEdges ∪ inp.newEdges) : out.propCol j ≤ k := by
  cases out with
  | noStar _ =>
    rcases Finset.mem_union.mp hj with hold | hnew
    · exact (hpre.oldEdges_colored j hold).2
    · dsimp only [propCol]; rw [hpre.newEdges_uncolored j hnew]; exact Nat.zero_le k
  | star _ sg c' _ hstar =>
    dsimp only [propCol]
    by_cases hmem : j ∈ sg.edgeList
    · unfold liftColor
      simp only [hmem, ↓reduceIte]
      exact hstar.colors_off.1.1 _ (by rw [Multigraph.m, sg.edges_length]; exact List.idxOf_lt_length_of_mem hmem)
    · rw [liftColor_of_not_mem c' st.col hmem]
      rcases Finset.mem_union.mp hj with hold | hnew
      · exact (hpre.oldEdges_colored j hold).2
      · rw [hpre.newEdges_uncolored j hnew]; exact Nat.zero_le k

theorem propCol_old_pos {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {j : ℕ} (hj : j ∈ inp.oldEdges) : 1 ≤ out.propCol j := by
  cases out with
  | noStar _ => exact (hpre.oldEdges_colored j hj).1
  | star _ sg c' _ hstar =>
    have hmem : j ∈ sg.edgeList := sg.edgeList_mem_step2.mpr (Finset.mem_union_left _ hj)
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hi, rfl⟩
    dsimp only [propCol]
    rw [liftColor_getElem sg.edgeList_nodup c' st.col hi]
    have hnotr : ¬ sg.H.IsMeeting {sg.r} idx := by
      rw [sg.isMeeting_r_iff hpre hi, not_not]; exact hj
    have hne := hstar.colors_off.2 idx (by rw [Multigraph.m, sg.edges_length]; exact hi) hnotr
    omega

theorem propCol_setAside_zero {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    {j : ℕ} (hj : j ∈ setAsideEdges G st inp) : out.propCol j = 0 := by
  have hnew : j ∈ inp.newEdges := (Finset.mem_filter.mp hj).1
  have hinU : edgeInsideBlocks G st.blk inp.U.toFinset j := (Finset.mem_filter.mp hj).2
  have hnot2 : j ∉ step2Edges G st inp := by
    intro h2
    rcases Finset.mem_union.mp h2 with hold | hstar
    · exact Finset.disjoint_left.mp hpre.disj_oldEdges_newEdges hold hnew
    · exact (Finset.mem_filter.mp hstar).2 hinU
  rw [out.propCol_eq_of_not_step2 hnot2]
  exact hpre.newEdges_uncolored j hnew

end Step2Outcome

/-- Missing edges (Step 3): new edges that were set aside inside `U` or left uncolored in Step 2. -/
def missingEdges {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : Finset ℕ :=
  inp.newEdges.filter fun j => out.propCol j = 0

/-- The merge condition of Step 5: `|U| = 1` or `|X| > t|U|`. -/
def shouldMerge (t : ℕ) (inp : CallInput) (X : Finset ℕ) : Prop :=
  inp.U.length = 1 ∨ t * inp.U.length < X.card

/-- First half of `U` in Step 6: the first `⌈|U|/2⌉` vertices. -/
def firstHalf (U : List ℕ) : List ℕ :=
  U.take ((U.length + 1) / 2)

/-- Second half of `U` in Step 6: the remaining `⌊|U|/2⌋` vertices. -/
def secondHalf (U : List ℕ) : List ℕ :=
  U.drop ((U.length + 1) / 2)

/-- Edges of the call with at least one endpoint outside `X` (equivalently, at most one endpoint
in `X`). -/
def outsideEdges (G : Multigraph) (st : State) (inp : CallInput) (X : Finset ℕ) : Finset ℕ :=
  (inp.oldEdges ∪ inp.newEdges).filter fun j => ¬ edgeInsideBlocks G st.blk X j

/-- Edges of the call inside `X` that receive a proposed color in Step 2. -/
def insideColoredEdges {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : Finset ℕ :=
  (inp.oldEdges ∪ inp.newEdges).filter fun j =>
    edgeInsideBlocks G st.blk out.X j ∧ out.propCol j ≠ 0

/-! ### Step transitions (Steps 4, 5, 6) -/

/-- Step 4 (Done) state: accept the proposed colors, keep blocks and stored sets unchanged. -/
def step4State {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : State where
  blk := st.blk
  stored := st.stored
  col := out.propCol

/-- Step 5 (Merge) state: accept proposed colors, merge `X` into representative block `rep ∈ X`,
and store `I(b')` for `b' ∈ X` together with all colored edges from Step 2 inside `X`. -/
def step5State {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) (rep : ℕ) : State where
  blk := fun v => if st.blk v ∈ out.X then rep else st.blk v
  stored := fun b =>
    if b = rep then out.X.biUnion st.stored ∪ insideColoredEdges out
    else if b ∈ out.X then ∅
    else st.stored b
  col := out.propCol

/-- Step 5 (Merge) returned edges: colored edges from Step 2 with an endpoint outside `X`. -/
def step5Ret {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : Finset ℕ :=
  outsideEdges G st inp out.X

/-- Step 5 unfilled places: `k * (|U| - 1)`. -/
def step5Unfilled (k : ℕ) (inp : CallInput) : ℕ :=
  k * (inp.U.length - 1)

/-- Step 6 (Divide) state before the first recursive call: accept proposed colors on outside edges
only, keeping restored old colors inside `X \ U` and stored edges intact. -/
def step6PreState {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) : State where
  blk := st.blk
  stored := st.stored
  col := fun j => if j ∈ outsideEdges G st inp out.X then out.propCol j else st.col j

/-- Step 6(a) input for the first recursive call: add `firstHalf U` to `X \ U`. -/
def step6Child1Input (G : Multigraph) (st : State) (inp : CallInput) (X : Finset ℕ) : CallInput where
  oldBlocks := X \ inp.U.toFinset
  oldEdges := inp.oldEdges.filter fun j => edgeInsideBlocks G st.blk (X \ inp.U.toFinset) j
  U := firstHalf inp.U
  newEdges := inp.newEdges.filter fun j =>
    edgeInsideBlocks G st.blk X j ∧ ¬ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j

/-- Step 6(b) input for the second recursive call: add `secondHalf U` to the blocks resulting from
the first call, with its returned edges `ret₁` as old edges. -/
def step6Child2Input (G : Multigraph) (st st₁ : State) (inp : CallInput)
    (X : Finset ℕ) (ret₁ : Finset ℕ) : CallInput where
  oldBlocks := resultingBlocks G st st₁ (step6Child1Input G st inp X)
  oldEdges := ret₁
  U := secondHalf inp.U
  newEdges := inp.newEdges.filter fun j =>
    edgeInsideBlocks G st.blk X j ∧ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j

/-- Step 6 combined returned edges: saved outside edges together with the second call's returned
edges. -/
def step6Ret (G : Multigraph) (st : State) (inp : CallInput) (X : Finset ℕ)
    (ret₂ : Finset ℕ) : Finset ℕ :=
  outsideEdges G st inp X ∪ ret₂

end Arboricity.Add
