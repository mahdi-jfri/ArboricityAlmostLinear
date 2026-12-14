module

public import Arboricity.Add.ProgBuildHBridge

/-!
# Pure bridge lemmas for reverse Step 2 and Steps 3–6

This file proves the equivalence between the loop folds executed by `applyProposedAll`,
`applyProposedOutside`, and `mapTightSetToX` (`Arboricity/Add/ProgReverseH.lean`) and the
mathematical definitions in `Arboricity/Add/Step.lean`:

* `applyColorsAll_eq_liftColor`: applying `edgeMap` and `c'` updates `col` to
  `liftColor edgeMap c' col` (`(step4State out).col` and `(step5State out rep).col`).
* `applyColorsOutside_eq` and `step6PreState_col_eq`: applying `c'` only on edges not inside `X`
  yields `fun j => if edgeInsideBlocks G blk X j then col j else liftColor edgeMap c' col j`,
  which equals `(step6PreState out).col`.
* `tightSetBlocks_toFinset` and `tightSetBlocks_nodup`: mapping `S \ {0}` through `touched` and
  appending `U` produces a list representing `Step2Outcome.X`, without duplicates whenever
  `touched`, `S`, and `U` are duplicate-free and `touched` is disjoint from `U`.
-/

@[expose] public section

namespace Arboricity.Add

/-- Loop fold helper for `applyProposedAll`. -/
def applyColorsAll (col : ℕ → ℕ) (edgeMap propCol : List ℕ) : ℕ → ℕ :=
  (edgeMap.zip propCol).foldl (fun acc p => Function.update acc p.1 p.2) col

/-- Single-edge update helper for `applyProposedOutside`. -/
def applyColorIfOutside (G : Multigraph) (B : ℕ → ℕ) (X : Finset ℕ)
    (col : ℕ → ℕ) (p : ℕ × ℕ) : ℕ → ℕ :=
  let ep := G.edges.getD p.1 (0, 0)
  if B ep.1 ∈ X ∧ B ep.2 ∈ X then col else Function.update col p.1 p.2

/-- Loop fold helper for `applyProposedOutside`. -/
def applyColorsOutside (G : Multigraph) (B : ℕ → ℕ) (X : Finset ℕ)
    (col : ℕ → ℕ) (edgeMap propCol : List ℕ) : ℕ → ℕ :=
  (edgeMap.zip propCol).foldl (applyColorIfOutside G B X) col

/-- Concrete list constructed by `mapTightSetToX`. -/
def tightSetBlocks (touched sVerts uVerts : List ℕ) : List ℕ :=
  (sVerts.filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0) ++ uVerts

theorem zip_take_succ {α β : Type*} (xs : List α) (ys : List β) {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) :
    (xs.take (i + 1)).zip (ys.take (i + 1)) = (xs.take i).zip (ys.take i) ++ [(xs[i], ys[i])] := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy]
  simp only [Option.toList_some]
  have hlen : (xs.take i).length = (ys.take i).length := by simp; omega
  exact List.zip_append hlen

theorem applyColorsAll_of_not_mem {col : ℕ → ℕ} {edgeMap propCol : List ℕ} {e : ℕ}
    (hnot : e ∉ edgeMap) :
    applyColorsAll col edgeMap propCol e = col e := by
  unfold applyColorsAll
  induction edgeMap generalizing col propCol with
  | nil => simp
  | cons x xs ih =>
    cases propCol with
    | nil => simp
    | cons c cs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hne : e ≠ x := fun h => hnot (by simp [h])
      have hnot' : e ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
      rw [ih hnot', Function.update_of_ne hne]

theorem applyColorsAll_getElem {col : ℕ → ℕ} {edgeMap propCol : List ℕ}
    (hnd : edgeMap.Nodup) (hlen : edgeMap.length = propCol.length)
    {j : ℕ} (hj : j < edgeMap.length) :
    applyColorsAll col edgeMap propCol (edgeMap[j]'hj) = propCol[j]'(by omega) := by
  unfold applyColorsAll
  induction edgeMap generalizing col propCol j with
  | nil => simp at hj
  | cons x xs ih =>
    cases propCol with
    | nil => simp at hlen
    | cons c cs =>
      have hnd' := List.nodup_cons.1 hnd
      cases j with
      | zero =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.getElem_cons_zero]
        have hkeep := applyColorsAll_of_not_mem (col := Function.update col x c) (propCol := cs) hnd'.1
        unfold applyColorsAll at hkeep
        rw [hkeep, Function.update_self]
      | succ k =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.getElem_cons_succ]
        exact ih hnd'.2 (by simpa using hlen) (by simpa using hj)

theorem applyColorsAll_eq_liftColor {col c' : ℕ → ℕ} {edgeMap : List ℕ}
    (hnd : edgeMap.Nodup) :
    applyColorsAll col edgeMap ((List.range edgeMap.length).map c') =
      liftColor edgeMap c' col := by
  funext j
  unfold liftColor
  by_cases hm : j ∈ edgeMap
  · simp only [hm, ↓reduceIte]
    have hidx : edgeMap.idxOf j < edgeMap.length := List.idxOf_lt_length_of_mem hm
    have hget := applyColorsAll_getElem (col := col)
      (propCol := (List.range edgeMap.length).map c') hnd (by simp) hidx
    rw [List.getElem_idxOf hidx] at hget
    simpa [List.getElem_map, List.getElem_range] using hget
  · simp only [hm, ↓reduceIte]
    exact applyColorsAll_of_not_mem hm

private theorem applyColorsOutside_of_not_mem {G : Multigraph} {B : ℕ → ℕ} {X : Finset ℕ}
    {col : ℕ → ℕ} {edgeMap propCol : List ℕ} {e : ℕ} (hnot : e ∉ edgeMap) :
    applyColorsOutside G B X col edgeMap propCol e = col e := by
  unfold applyColorsOutside
  induction edgeMap generalizing col propCol with
  | nil => simp
  | cons x xs ih =>
    cases propCol with
    | nil => simp
    | cons c cs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hne : e ≠ x := fun h => hnot (by simp [h])
      have hnot' : e ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
      rw [ih hnot']
      unfold applyColorIfOutside; dsimp only
      split_ifs
      · rfl
      · exact Function.update_of_ne hne _ _

theorem applyColorsOutside_inside {G : Multigraph} {B : ℕ → ℕ} {X : Finset ℕ}
    {col : ℕ → ℕ} {edgeMap propCol : List ℕ} {e : ℕ}
    (hin : B (G.edges.getD e (0, 0)).1 ∈ X ∧ B (G.edges.getD e (0, 0)).2 ∈ X) :
    applyColorsOutside G B X col edgeMap propCol e = col e := by
  unfold applyColorsOutside
  induction edgeMap generalizing col propCol with
  | nil => simp
  | cons x xs ih =>
    cases propCol with
    | nil => simp
    | cons c cs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih]
      unfold applyColorIfOutside; dsimp only
      by_cases hxe : e = x
      · subst hxe; simp only [hin, and_self, ↓reduceIte]
      · split_ifs
        · rfl
        · exact Function.update_of_ne hxe _ _

private theorem applyColorsOutside_getElem {G : Multigraph} {B : ℕ → ℕ} {X : Finset ℕ}
    {col : ℕ → ℕ} {edgeMap propCol : List ℕ}
    (hnd : edgeMap.Nodup) (hlen : edgeMap.length = propCol.length)
    {j : ℕ} (hj : j < edgeMap.length)
    (hout : ¬ (B (G.edges.getD edgeMap[j] (0, 0)).1 ∈ X ∧
               B (G.edges.getD edgeMap[j] (0, 0)).2 ∈ X)) :
    applyColorsOutside G B X col edgeMap propCol (edgeMap[j]'hj) = propCol[j]'(by omega) := by
  unfold applyColorsOutside
  induction edgeMap generalizing col propCol j with
  | nil => simp at hj
  | cons x xs ih =>
    cases propCol with
    | nil => simp at hlen
    | cons c cs =>
      have hnd' := List.nodup_cons.1 hnd
      cases j with
      | zero =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.getElem_cons_zero] at hout ⊢
        have hkeep := applyColorsOutside_of_not_mem (G := G) (B := B) (X := X)
          (col := applyColorIfOutside G B X col (x, c)) (propCol := cs) hnd'.1
        unfold applyColorsOutside at hkeep
        rw [hkeep]
        unfold applyColorIfOutside; dsimp only
        simp only [hout, ↓reduceIte, Function.update_self]
      | succ k =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.getElem_cons_succ] at hout ⊢
        exact ih hnd'.2 (by simpa using hlen) (by simpa using hj) hout

theorem applyColorsOutside_eq {G : Multigraph} {blk : ℕ → ℕ} {X : Finset ℕ}
    {col c' : ℕ → ℕ} {edgeMap : List ℕ}
    (hnd : edgeMap.Nodup) (hlt : ∀ e ∈ edgeMap, e < G.m) :
    applyColorsOutside G blk X col edgeMap ((List.range edgeMap.length).map c') =
      fun j => if edgeInsideBlocks G blk X j then col j else liftColor edgeMap c' col j := by
  funext j
  by_cases hm : j ∈ edgeMap
  · have hjm : j < G.m := hlt j hm
    have hins := edgeInsideBlocks_iff_getD (G := G) (blk := blk) (B := X) hjm
    by_cases h : edgeInsideBlocks G blk X j
    · simp only [h, ↓reduceIte]
      exact applyColorsOutside_inside (hins.1 h)
    · simp only [h, ↓reduceIte, liftColor, hm]
      have hidx : edgeMap.idxOf j < edgeMap.length := List.idxOf_lt_length_of_mem hm
      have hout : ¬ (blk (G.edges.getD edgeMap[edgeMap.idxOf j] (0, 0)).1 ∈ X ∧
          blk (G.edges.getD edgeMap[edgeMap.idxOf j] (0, 0)).2 ∈ X) := by
        rw [List.getElem_idxOf hidx]; exact fun h' => h (hins.2 h')
      have hget := applyColorsOutside_getElem (G := G) (B := blk) (X := X) (col := col)
        (propCol := (List.range edgeMap.length).map c') hnd (by simp) hidx hout
      rw [List.getElem_idxOf hidx] at hget
      simpa [List.getElem_map, List.getElem_range] using hget
  · rw [applyColorsOutside_of_not_mem hm]
    rw [liftColor_of_not_mem c' col hm]
    simp

/-- For any star outcome `out` of Step 2, applying `liftColor sg.edgeList c' st.col` on edges
not inside `out.X` produces `(step6PreState out).col`. -/
theorem step6PreState_col_eq {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {hne : (starEdges G st inp).Nonempty} {sg : Step2Graph G st inp}
    {c' : ℕ → ℕ} {S : Finset ℕ}
    {hstar : sg.H.IsStarAnswer k sg.r c' S} :
    let out := Step2Outcome.star hne sg c' S hstar
    (fun j => if edgeInsideBlocks G st.blk out.X j then st.col j
              else liftColor sg.edgeList c' st.col j) =
      (step6PreState out).col := by
  intro out
  funext j
  simp only [step6PreState, outsideEdges, Finset.mem_filter, Step2Outcome.propCol, out]
  by_cases hm : j ∈ sg.edgeList
  · have hj_step2 : j ∈ step2Edges G st inp := sg.edgeList_mem_step2.1 hm
    have hj_in : j ∈ inp.oldEdges ∪ inp.newEdges := by
      rcases Finset.mem_union.mp hj_step2 with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
    by_cases hins : edgeInsideBlocks G st.blk out.X j <;> simp [out, hj_in, hins]
  · rw [liftColor_of_not_mem c' st.col hm]
    split_ifs <;> rfl

theorem tightSetBlocks_toFinset (touched sVerts uVerts : List ℕ) :
    (tightSetBlocks touched sVerts uVerts).toFinset =
      (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ uVerts.toFinset := by
  unfold tightSetBlocks
  ext b
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (⟨v, ⟨hv, hpos⟩, rfl⟩ | hu)
    · exact Or.inl ⟨v, ⟨by omega, hv⟩, rfl⟩
    · exact Or.inr hu
  · rintro (⟨v, ⟨hne, hv⟩, rfl⟩ | hu)
    · exact Or.inl ⟨v, ⟨hv, by omega⟩, rfl⟩
    · exact Or.inr hu

theorem tightSetBlocks_nodup {touched sVerts uVerts : List ℕ}
    (htnd : touched.Nodup) (hsnd : sVerts.Nodup) (hund : uVerts.Nodup)
    (hsle : ∀ v ∈ sVerts, v ≤ touched.length) (hdisj : ∀ b ∈ touched, b ∉ uVerts) :
    (tightSetBlocks touched sVerts uVerts).Nodup := by
  unfold tightSetBlocks
  refine List.nodup_append.2 ⟨?_, hund, ?_⟩
  · refine List.Nodup.map_on ?_ (hsnd.filter _)
    intro v₁ hv₁ v₂ hv₂ heq
    simp only [List.mem_filter, decide_eq_true_eq] at hv₁ hv₂
    have h1 : v₁ - 1 < touched.length := by have := hsle v₁ hv₁.1; omega
    have h2 : v₂ - 1 < touched.length := by have := hsle v₂ hv₂.1; omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
    have hinj := (List.nodup_iff_injective_getElem.1 htnd)
      (a₁ := ⟨v₁ - 1, h1⟩) (a₂ := ⟨v₂ - 1, h2⟩) heq
    simp only [Fin.mk.injEq] at hinj; omega
  · intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.1 hx with ⟨v, hv, rfl⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hv
    have hlt : v - 1 < touched.length := by have := hsle v hv.1; omega
    rw [List.getD_eq_getElem _ _ hlt] at hy
    exact hdisj _ (List.getElem_mem hlt) hy

end Arboricity.Add
