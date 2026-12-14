module

public import Arboricity.Star.ProgRecoverPass12Math

/-!
# Star insertion, Step 4b (math): Pass 3 upward scan, scan-count bound, clearing, and global proof

This file defines the pure functional models of Pass 3 (`pass3Run`, using `nextUnmarked`) and
Pass 4 (`clearRun`) of Section 3.5, and proves:

* `pass3_inv`: Pass 3 colors every Step 2 edge at vertex `v` with the next color from
  `unusedColors H k r c t v`, leaving all edges outside `acceptedByTail H t v` unchanged.
* `pass3Run_col_le` (**the paper's upward-scan count**): at a vertex `v` with `d` outgoing
  accepted edges, the color pointer ends at `col ≤ d`, so the upward scan checks at most `d`
  colors.
* `pass3_step_bounds`: whenever an uncolored edge is reached in Pass 3, `nextUnmarked` finds a
  valid index `< k` with `c' + 1 ≤ d`.
* `clearRun_spec`: Pass 4 clears only the colors marked at `v`, restoring `used` to
  `List.replicate k 0`.
* `recoverVertexOut_spec` and `recoverAll_eq_map`: applying Passes 1–3 to every vertex in
  `nonemptyTails H t` starting from `List.replicate H.m 0` produces
  `(List.range H.m).map (recoverColor H k r c t)`.
-/

@[expose] public section

namespace Arboricity.Star

/-! ### Pass 3 and Pass 4 pure definitions -/

/-- Scan upward in `usedBuf` from index `col` for the first index whose entry is not `1`. -/
def nextUnmarkedAux (usedBuf : List ℕ) : ℕ → ℕ → ℕ
  | 0, col => col
  | fuel + 1, col =>
    if usedBuf.getD col 0 = 1 then nextUnmarkedAux usedBuf fuel (col + 1) else col

/-- Next unmarked color index `≥ col` in `usedBuf`. -/
def nextUnmarked (usedBuf : List ℕ) (col : ℕ) : ℕ :=
  nextUnmarkedAux usedBuf (usedBuf.length - col) col

/-- One step of Pass 3 (Section 3.5): if `e` is still uncolored (`outBuf[e] = 0`), find the next
unmarked color `c' + 1` upward from `col`, assign it to `e`, mark `c'`, and advance `col` to
`c' + 1`. -/
def pass3Step (st : List ℕ × List ℕ × ℕ) (e : ℕ) : List ℕ × List ℕ × ℕ :=
  if st.1.getD e 0 = 0 then
    (st.1.set e (nextUnmarked st.2.1 st.2.2 + 1),
     st.2.1.set (nextUnmarked st.2.1 st.2.2) 1,
     nextUnmarked st.2.1 st.2.2 + 1)
  else st

/-- Pass 3 over an edge list `L`. -/
def pass3Run (outBuf usedBuf : List ℕ) (col : ℕ) (L : List ℕ) : List ℕ × List ℕ × ℕ :=
  L.foldl pass3Step (outBuf, usedBuf, col)

/-- One step of Pass 4 (clearing): clear `usedBuf[outBuf[e] - 1]` to `0`. -/
def clearStep (outBuf : List ℕ) (usedBuf : List ℕ) (e : ℕ) : List ℕ :=
  usedBuf.set (outBuf.getD e 0 - 1) 0

/-- Pass 4 over an edge list `L`. -/
def clearRun (outBuf usedBuf L : List ℕ) : List ℕ :=
  L.foldl (clearStep outBuf) usedBuf

theorem pass3Run_take_succ (outBuf usedBuf : List ℕ) (col : ℕ) (L : List ℕ)
    {i : ℕ} (hi : i < L.length) :
    pass3Run outBuf usedBuf col (L.take (i + 1)) =
      pass3Step (pass3Run outBuf usedBuf col (L.take i)) (L.getD i 0) := by
  simp only [pass3Run, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

theorem clearRun_take_succ (outBuf usedBuf L : List ℕ) {i : ℕ} (hi : i < L.length) :
    clearRun outBuf usedBuf (L.take (i + 1)) =
      clearStep outBuf (clearRun outBuf usedBuf (L.take i)) (L.getD i 0) := by
  simp only [clearRun, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

theorem length_pass3Run (outBuf usedBuf : List ℕ) (col : ℕ) (L : List ℕ) :
    (pass3Run outBuf usedBuf col L).1.length = outBuf.length ∧
      (pass3Run outBuf usedBuf col L).2.1.length = usedBuf.length := by
  induction L generalizing outBuf usedBuf col with
  | nil => simp [pass3Run]
  | cons e es ih =>
    have hcons : pass3Run outBuf usedBuf col (e :: es) =
        pass3Run (pass3Step (outBuf, usedBuf, col) e).1
          (pass3Step (outBuf, usedBuf, col) e).2.1
          (pass3Step (outBuf, usedBuf, col) e).2.2 es := rfl
    rw [hcons]
    have hih := ih (pass3Step (outBuf, usedBuf, col) e).1
      (pass3Step (outBuf, usedBuf, col) e).2.1 (pass3Step (outBuf, usedBuf, col) e).2.2
    refine ⟨hih.1.trans ?_, hih.2.trans ?_⟩
    · unfold pass3Step; split_ifs <;> simp
    · unfold pass3Step; split_ifs <;> simp

theorem length_clearRun (outBuf usedBuf L : List ℕ) :
    (clearRun outBuf usedBuf L).length = usedBuf.length := by
  induction L generalizing usedBuf with
  | nil => simp [clearRun]
  | cons e es ih =>
    have hcons : clearRun outBuf usedBuf (e :: es) =
        clearRun outBuf (clearStep outBuf usedBuf e) es := rfl
    rw [hcons]
    exact (ih _).trans (by simp [clearStep])

/-! ### Helper lemmas for Pass 3 -/

private theorem nextUnmarkedAux_spec (usedBuf : List ℕ) :
    ∀ fuel col,
      col ≤ nextUnmarkedAux usedBuf fuel col ∧
      nextUnmarkedAux usedBuf fuel col ≤ col + fuel ∧
      (∀ j, col ≤ j → j < nextUnmarkedAux usedBuf fuel col → usedBuf.getD j 0 = 1) ∧
      (nextUnmarkedAux usedBuf fuel col < col + fuel →
        usedBuf.getD (nextUnmarkedAux usedBuf fuel col) 0 ≠ 1) := by
  intro fuel
  induction fuel with
  | zero => intro col; unfold nextUnmarkedAux; exact ⟨le_rfl, le_rfl, fun _ h1 h2 => by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro col
    unfold nextUnmarkedAux
    split_ifs with h1
    · obtain ⟨hge, hle, hall, hstop⟩ := ih (col + 1)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjc : j = col
        · subst hjc; exact h1
        · exact hall j (by omega) hj2
      · intro hlt; exact hstop (by omega)
    · refine ⟨le_rfl, by omega, fun j hj1 hj2 => by omega, fun _ => h1⟩

private theorem nextUnmarked_eq_of_first_zero {usedBuf : List ℕ} {col c' : ℕ}
    (hge : col ≤ c') (hlt : c' < usedBuf.length)
    (hbefore : ∀ j, col ≤ j → j < c' → usedBuf.getD j 0 = 1)
    (hzero : usedBuf.getD c' 0 ≠ 1) :
    nextUnmarked usedBuf col = c' := by
  unfold nextUnmarked
  obtain ⟨h1, h2, hall, hstop⟩ := nextUnmarkedAux_spec usedBuf (usedBuf.length - col) col
  set r := nextUnmarkedAux usedBuf (usedBuf.length - col) col
  rcases lt_trichotomy r c' with hrc | rfl | hcr
  · exfalso
    have hr_lt : r < col + (usedBuf.length - col) := by omega
    exact hstop hr_lt (hbefore r h1 hrc)
  · rfl
  · exfalso
    exact hzero (hall c' hge hcr)

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem step1Edge_mem {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {t : ℕ → Option ℕ}
    {v j e : ℕ} (hs : step1Edge H r c t v j = some e) :
    e < H.m ∧ ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v := by
  unfold step1Edge at hs
  set M := (List.range H.m).filter fun e' => ¬ H.IsMeeting {r} e' ∧ c e' = j ∧ t e' = some v
  have hmem : e ∈ M := by
    cases hf : M.find? (fun e' => origTail H r c e' = v) with
    | some e' =>
      simp only [hf] at hs; cases hs; exact List.mem_of_find?_eq_some hf
    | none =>
      simp only [hf] at hs; exact List.mem_of_head? hs
  have ⟨he_r, hcond⟩ := List.mem_filter.mp hmem
  simp only [List.mem_range, decide_eq_true_eq] at he_r hcond
  exact ⟨he_r, hcond⟩

theorem usedColorsStep1_card_add_step2_length {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (t : ℕ → Option ℕ) (v : ℕ) :
    (usedColorsStep1 H k r c t v).card + (step2Edges H r c t v).length =
      (acceptedByTail H t v).length := by
  let L := acceptedByTail H t v
  let p : ℕ → Bool := fun e => decide (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)
  have hpart := length_filter_add_not L p
  have hstep2 : step2Edges H r c t v = L.filter (fun e => !p e) := by
    simp only [step2Edges, L, acceptedByTail, p, List.filter_filter]
    congr 1; funext e
    by_cases h1 : t e = some v <;>
      by_cases h2 : ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e <;>
      simp [h1, h2]
  rw [hstep2, ← hpart]
  congr 1
  have hnd : (L.filter p).Nodup := (List.nodup_range.filter _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun j _ => (step1Edge H r c t v j).getD 0) ?_ ?_ ?_
  · intro j hj
    simp only [usedColorsStep1, Finset.mem_filter, Finset.mem_Icc] at hj
    cases hs : step1Edge H r c t v j with
    | none => simp [hs] at hj
    | some e =>
      have ⟨he_lt, hnm, hcj, hte⟩ := step1Edge_mem hs
      simp only [Option.getD_some, List.mem_toFinset, List.mem_filter]
      refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr he_lt, by simp [hte]⟩, ?_⟩
      simp [p, hnm, hcj, hs]
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [usedColorsStep1, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    cases hs1 : step1Edge H r c t v j₁ with
    | none => simp [hs1] at hj₁
    | some e₁ =>
      cases hs2 : step1Edge H r c t v j₂ with
      | none => simp [hs2] at hj₂
      | some e₂ =>
        simp only [hs1, hs2, Option.getD_some] at heq
        subst heq
        exact (step1Edge_mem hs1).2.2.1.symm.trans (step1Edge_mem hs2).2.2.1
  · intro e he
    simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq] at he
    have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he.1).1
    have hce_ne : c e ≠ 0 := (hc.2 e he_lt).mpr he.2.1
    have hce_le : c e ≤ k := hc.1.1 e he_lt
    refine ⟨c e, ?_, by simp [he.2.2]⟩
    simp only [usedColorsStep1, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hce_le⟩, by simp [he.2.2]⟩

private theorem unusedColors_length_add_used (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (t : ℕ → Option ℕ) (v : ℕ) :
    (unusedColors H k r c t v).length + (usedColorsStep1 H k r c t v).card = k := by
  have hnd : (unusedColors H k r c t v).Nodup := (List.nodup_range' ..).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : usedColorsStep1 H k r c t v ⊆ Finset.Icc 1 k := Finset.filter_subset _ _
  have heq : (unusedColors H k r c t v).toFinset = Finset.Icc 1 k \ usedColorsStep1 H k r c t v := by
    ext j
    simp only [unusedColors, List.mem_toFinset, List.mem_filter, List.mem_range',
      decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hnot⟩; exact ⟨⟨by omega, by omega⟩, hnot⟩
    · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨j - 1, by omega, by omega⟩, hnot⟩
  rw [heq, Finset.card_sdiff_add_card_eq_card hsub]
  simp

private theorem unusedColors_sorted (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (t : ℕ → Option ℕ) (v : ℕ) :
    (unusedColors H k r c t v).Pairwise (· < ·) := by
  unfold unusedColors
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_range']; omega

private theorem mem_unusedColors_iff {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} {v j : ℕ} :
    j ∈ unusedColors H k r c t v ↔ 1 ≤ j ∧ j ≤ k ∧ j ∉ usedColorsStep1 H k r c t v := by
  simp only [unusedColors, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hnot⟩; exact ⟨by omega, by omega, hnot⟩
  · rintro ⟨h1, h2, hnot⟩; exact ⟨⟨j - 1, by omega, by omega⟩, hnot⟩

/-- Number of Step 2 edges among the first `i` edges of `acceptedByTail H t v`. -/
noncomputable def step2Prefix (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v i : ℕ) :
    List ℕ :=
  ((acceptedByTail H t v).take i).filter fun e =>
    ¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)

theorem step2Prefix_end (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v : ℕ) :
    step2Prefix H r c t v (acceptedByTail H t v).length = step2Edges H r c t v := by
  simp only [step2Prefix, List.take_length, acceptedByTail, step2Edges, List.filter_filter]
  congr 1; funext e
  by_cases h1 : t e = some v <;>
    by_cases h2 : ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e <;>
    simp [h1, h2]

private theorem card_marked_eq {k : ℕ} (S₁ : Finset ℕ) (U : List ℕ) (u : ℕ)
    (hS₁ : ∀ j ∈ S₁, 1 ≤ j ∧ j ≤ k)
    (hU_nd : U.Nodup)
    (hU_mem : ∀ j ∈ U, 1 ≤ j ∧ j ≤ k ∧ j ∉ S₁)
    (hu : u ≤ U.length)
    {usedBuf : List ℕ}
    (hmark : ∀ j < k, usedBuf.getD j 0 = 1 ↔ j + 1 ∈ S₁ ∨ j + 1 ∈ U.take u) :
    ((Finset.range k).filter fun j => usedBuf.getD j 0 = 1).card = S₁.card + u := by
  let T : Finset ℕ := S₁ ∪ (U.take u).toFinset
  have hdisj : Disjoint S₁ (U.take u).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    exact (hU_mem x (List.mem_of_mem_take (List.mem_toFinset.mp hxU))).2.2 hx
  have hT_card : T.card = S₁.card + u := by
    rw [Finset.card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup (hU_nd.sublist (List.take_sublist u U)),
      List.length_take, Nat.min_eq_left hu]
  rw [← hT_card]
  refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [T, Finset.mem_union, List.mem_toFinset]
    exact (hmark j hj.1).mp hj.2
  · intro j₁ _ j₂ _ heq; omega
  · intro x hx
    simp only [T, Finset.mem_union, List.mem_toFinset] at hx
    have hx_b : 1 ≤ x ∧ x ≤ k := by
      rcases hx with h | h
      · exact hS₁ x h
      · have := hU_mem x (List.mem_of_mem_take h); exact ⟨this.1, this.2.1⟩
    refine ⟨x - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, (hmark (x - 1) (by omega)).mpr ?_⟩
    rwa [show x - 1 + 1 = x by omega]

/-! ### Pass 3 invariant, upward-scan count, and Pass 4 clearing -/

/-- Invariant maintained across Pass 3 over the first `i` edges of `L = acceptedByTail H t v`. -/
theorem pass3_inv {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {v : ℕ}
    {out₀ used₀ : List ℕ} (hout₀ : out₀.length = H.m) (hused₀ : used₀.length = k)
    (hused₀_spec : ∀ j < k, used₀.getD j 0 = if j + 1 ∈ usedColorsStep1 H k r c t v then 1 else 0)
    (hout₀_spec : ∀ e, out₀.getD e 0 =
      if e ∈ acceptedByTail H t v then
        if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then c e else 0
      else out₀.getD e 0)
    {i : ℕ} (hi : i ≤ (acceptedByTail H t v).length) :
    let L := acceptedByTail H t v
    let S₁ := usedColorsStep1 H k r c t v
    let U := unusedColors H k r c t v
    let u := (step2Prefix H r c t v i).length
    let res := pass3Run out₀ used₀ 0 (L.take i)
    res.1.length = H.m ∧ res.2.1.length = k ∧
    res.2.2 ≤ S₁.card + u ∧
    (∀ j < k, res.2.1.getD j 0 = if j + 1 ∈ S₁ ∨ j + 1 ∈ U.take u then 1 else 0) ∧
    (∀ j < res.2.2, res.2.1.getD j 0 = 1) ∧
    (∀ idx, u ≤ idx → idx < U.length → res.2.2 ≤ U.getD idx 0 - 1) ∧
    (∀ e ∈ L.take i, res.1.getD e 0 = recoverColor H k r c t e) ∧
    (∀ e, e ∉ L.take i → res.1.getD e 0 = out₀.getD e 0) := by
  intro L S₁ U
  have hd_le_k : L.length ≤ k := by
    have hcard := ht.2.2 v
    have hnd : L.Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hfeq : L.toFinset = (Finset.range H.m).filter fun e => t e = some v := by
      ext e; simp [L, acceptedByTail]
    rw [hfeq]; exact hcard
  have hsum_d : S₁.card + (step2Edges H r c t v).length = L.length :=
    usedColorsStep1_card_add_step2_length hc t v
  have hsum_k : U.length + S₁.card = k := unusedColors_length_add_used H k r c t v
  have hU_sorted : U.Pairwise (· < ·) := unusedColors_sorted H k r c t v
  have hU_nd : U.Nodup := (List.nodup_range' ..).filter _
  have hL_nd : L.Nodup := List.nodup_range.filter _
  have hi_L : i ≤ L.length := hi
  clear hi
  induction i with
  | zero =>
    refine ⟨hout₀, hused₀, by simp [pass3Run], ?_, by simp [pass3Run], ?_, by simp, fun e _ => rfl⟩
    · intro j hj
      simp only [pass3Run, List.take_zero, List.foldl_nil, step2Prefix, List.filter_nil,
        List.length_nil, List.not_mem_nil, or_false]
      exact hused₀_spec j hj
    · intro idx _ _; exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < L.length := by omega
    obtain ⟨hl1, hl2, hcol_le, hused_i, hall_lt, hge_rem, hrec_i, hout_i⟩ := ih (by omega)
    set res := pass3Run out₀ used₀ 0 (L.take i)
    set u := (step2Prefix H r c t v i).length
    set e := L.getD i 0
    have he_eq : e = L[i]'hi' := List.getD_eq_getElem _ _ hi'
    have he_mem : e ∈ L := he_eq ▸ List.getElem_mem hi'
    have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he_mem).1
    have hte : t e = some v := by simpa [L, acceptedByTail] using (List.mem_filter.mp he_mem).2
    have he_not_take : e ∉ L.take i := by
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, Nat.min_eq_left (by omega)] at hj
      rw [List.getElem_take] at hget
      have heq : L[j]'(by omega) = L[i]'hi' := hget.trans he_eq
      have := (hL_nd.getElem_inj_iff).mp heq
      omega
    have htake_succ : L.take (i + 1) = L.take i ++ [e] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, ← he_eq]
    have hrun_succ : pass3Run out₀ used₀ 0 (L.take (i + 1)) = pass3Step res e :=
      pass3Run_take_succ out₀ used₀ 0 L hi'
    dsimp only
    rw [hrun_succ]
    have hres_e : res.1.getD e 0 =
        if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then c e else 0 := by
      rw [hout_i e he_not_take, hout₀_spec e]
      exact ite_eq_left_iff.mpr fun h => absurd he_mem h
    by_cases hst1 : ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e
    · have hce_ne : c e ≠ 0 := (hc.2 e he_lt).mpr hst1.1
      have hres_ce : res.1.getD e 0 = c e := by
        rw [hres_e]; exact ite_eq_left_iff.mpr fun h => absurd hst1 h
      have hstep_eq : pass3Step res e = res := by
        unfold pass3Step
        exact ite_eq_right_iff.mpr fun h => absurd (hres_ce.symm.trans h) hce_ne
      have hs2_eq : step2Prefix H r c t v (i + 1) = step2Prefix H r c t v i := by
        unfold step2Prefix
        change ((L.take (i + 1)).filter _) = ((L.take i).filter _)
        rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil]
        have hdec : decide (¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)) = false :=
          decide_eq_false (not_not.mpr hst1)
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [hstep_eq, hs2_eq]
      refine ⟨hl1, hl2, hcol_le, hused_i, hall_lt, hge_rem, ?_, ?_⟩
      · intro e' he'
        rw [htake_succ, List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact hrec_i e' he'
        · rw [hres_ce]
          unfold recoverColor
          simp only [he_lt, ↓reduceIte, hte]
          exact (ite_eq_left_iff.mpr fun h => absurd hst1 h).symm
      · intro e' he'
        rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at he'
        exact hout_i e' he'.1
    · have hres_e0 : res.1.getD e 0 = 0 := by
        rw [hres_e]; exact ite_eq_right_iff.mpr fun h => absurd h hst1
      have hs2_succ : step2Prefix H r c t v (i + 1) = step2Prefix H r c t v i ++ [e] := by
        unfold step2Prefix
        change ((L.take (i + 1)).filter _) = ((L.take i).filter _) ++ [e]
        rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil]
        have hdec : decide (¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)) = true :=
          decide_eq_true hst1
        simp only [hdec, ↓reduceIte]
      have hu_lt_s2 : u < (step2Edges H r c t v).length := by
        have hsub : (step2Prefix H r c t v (i + 1)).Sublist (step2Edges H r c t v) := by
          rw [← step2Prefix_end]
          exact (List.take_sublist_take_left (show i + 1 ≤ L.length by omega)).filter _
        have hle := hsub.length_le
        rw [hs2_succ, List.length_append, List.length_singleton] at hle
        omega
      have hu_lt_U : u < U.length := by omega
      let c' := U.getD u 0 - 1
      have hUu_eq : U.getD u 0 = U[u]'hu_lt_U := List.getD_eq_getElem _ _ hu_lt_U
      have hUu_mem : U.getD u 0 ∈ U := hUu_eq ▸ List.getElem_mem hu_lt_U
      have hUu_b : 1 ≤ U.getD u 0 ∧ U.getD u 0 ≤ k ∧ U.getD u 0 ∉ S₁ :=
        mem_unusedColors_iff.mp hUu_mem
      have hc'_lt : c' < k := by dsimp only [c']; omega
      have hc'_ge : res.2.2 ≤ c' := hge_rem u le_rfl hu_lt_U
      have hUu_not_take : U.getD u 0 ∉ U.take u := by
        intro hmem
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_take, Nat.min_eq_left (by omega)] at hj
        rw [List.getElem_take] at hget
        have heq : U[j]'(by omega) = U[u]'hu_lt_U := hget.trans hUu_eq
        have := (hU_nd.getElem_inj_iff).mp heq
        omega
      have hc'_zero : res.2.1.getD c' 0 ≠ 1 := by
        rw [hused_i c' hc'_lt, show c' + 1 = U.getD u 0 by dsimp only [c']; omega]
        have hnor : ¬ (U.getD u 0 ∈ S₁ ∨ U.getD u 0 ∈ U.take u) := by
          rintro (h | h)
          · exact hUu_b.2.2 h
          · exact hUu_not_take h
        rw [ite_eq_right_iff.mpr fun h => absurd h hnor]
        omega
      have hbefore : ∀ j, res.2.2 ≤ j → j < c' → res.2.1.getD j 0 = 1 := by
        intro j _ hj_lt
        rw [hused_i j (by omega)]
        by_cases hS1 : j + 1 ∈ S₁
        · exact ite_eq_left_iff.mpr fun h => absurd (Or.inl hS1) h
        · have hjU : j + 1 ∈ U := mem_unusedColors_iff.mpr ⟨by omega, by omega, hS1⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hjU
          have hidx_lt_u : idx < u := by
            by_contra hge
            have hle_u : u ≤ idx := by omega
            rcases Nat.eq_or_lt_of_le hle_u with rfl | hlt_idx
            · have : j + 1 = U.getD u 0 := hget.symm.trans hUu_eq.symm
              dsimp only [c'] at hj_lt; omega
            · have hlt_val := List.pairwise_iff_getElem.mp hU_sorted u idx hu_lt_U hidx hlt_idx
              have : j + 1 = U[idx]'hidx := hget.symm
              dsimp only [c'] at hj_lt; omega
          have hmem_tk : j + 1 ∈ U.take u := by
            rw [← hget]
            exact List.mem_iff_getElem.mpr ⟨idx, by simp; omega, by rw [List.getElem_take]⟩
          exact ite_eq_left_iff.mpr fun h => absurd (Or.inr hmem_tk) h
      have hnext : nextUnmarked res.2.1 res.2.2 = c' :=
        nextUnmarked_eq_of_first_zero hc'_ge (by omega) hbefore hc'_zero
      have hstep_eq : pass3Step res e = (res.1.set e (c' + 1), res.2.1.set c' 1, c' + 1) := by
        unfold pass3Step
        rw [ite_eq_left_iff.mpr fun h => absurd hres_e0 h, hnext]
      rw [hstep_eq, hs2_succ, List.length_append, List.length_singleton]
      have hused_next : ∀ j < k, (res.2.1.set c' 1).getD j 0 =
          if j + 1 ∈ S₁ ∨ j + 1 ∈ U.take (u + 1) then 1 else 0 := by
        intro j hj
        rw [getD_set_eq (by omega)]
        have htkU : U.take (u + 1) = U.take u ++ [U[u]'hu_lt_U] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hu_lt_U, Option.toList_some]
        simp only [htkU, List.mem_append, List.mem_singleton]
        by_cases hjc : j = c'
        · subst hjc
          have hc'u : c' + 1 = U[u]'hu_lt_U := by dsimp only [c']; omega
          rw [ite_eq_left_iff.mpr fun h => absurd rfl h,
            ite_eq_left_iff.mpr fun h => absurd (Or.inr (Or.inr hc'u)) h]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hjc, hused_i j hj]
          have hne_u : j + 1 ≠ U[u]'hu_lt_U := by omega
          have hiff : (j + 1 ∈ S₁ ∨ j + 1 ∈ U.take u) ↔
              (j + 1 ∈ S₁ ∨ j + 1 ∈ U.take u ∨ j + 1 = U[u]'hu_lt_U) := by
            simp [hne_u]
          simp only [hiff]
      have hall_next : ∀ j < c' + 1, (res.2.1.set c' 1).getD j 0 = 1 := by
        intro j hj
        rw [getD_set_eq (by omega)]
        by_cases hjc : j = c'
        · exact ite_eq_left_iff.mpr fun h => absurd hjc h
        · rw [ite_eq_right_iff.mpr fun h => absurd h hjc]
          by_cases hlt_col : j < res.2.2
          · exact hall_lt j hlt_col
          · exact hbefore j (by omega) (by omega)
      have hc'_bound : c' + 1 ≤ S₁.card + (u + 1) := by
        have hsub : Finset.range (c' + 1) ⊆
            (Finset.range k).filter fun j => (res.2.1.set c' 1).getD j 0 = 1 := by
          intro j hj
          rw [Finset.mem_range] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall_next j hj⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        have heq_card := card_marked_eq S₁ U (u + 1)
          (fun j hj => (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1))
          hU_nd (fun j hj => mem_unusedColors_iff.mp hj) (by omega)
          (fun j hj => by rw [hused_next j hj]; split_ifs with h <;> simp [h])
        omega
      refine ⟨by simp [hl1], by simp [hl2], hc'_bound, hused_next, hall_next, ?_, ?_, ?_⟩
      · intro idx hidx1 hidx2
        have hlt_val := List.pairwise_iff_getElem.mp hU_sorted u idx hu_lt_U hidx2 (by omega)
        rw [List.getD_eq_getElem _ _ hidx2]
        dsimp only [c'] at *
        omega
      · intro e' he'
        rw [htake_succ, List.mem_append, List.mem_singleton] at he'
        rw [getD_set_eq (by omega)]
        rcases he' with he' | rfl
        · have hne_e : e' ≠ e := fun h => he_not_take (h ▸ he')
          rw [ite_eq_right_iff.mpr fun h => absurd h hne_e]
          exact hrec_i e' he'
        · rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
          have hidx_eq : (step2Edges H r c t v).idxOf e = u := by
            have hfull : step2Edges H r c t v = step2Prefix H r c t v i ++ e ::
                ((L.drop (i + 1)).filter fun x =>
                  ¬ (¬ H.IsMeeting {r} x ∧ step1Edge H r c t v (c x) = some x)) := by
              rw [← step2Prefix_end]
              unfold step2Prefix
              change (L.take L.length).filter _ = (L.take i).filter _ ++ _
              have hsplit : L = L.take (i + 1) ++ L.drop (i + 1) := (List.take_append_drop _ _).symm
              conv_lhs => rw [List.take_length, hsplit, List.filter_append]
              rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil]
              have hdec : decide (¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)) = true :=
                decide_eq_true hst1
              simp only [hdec, ↓reduceIte, List.append_assoc, List.singleton_append]
            have he_not_pref : e ∉ step2Prefix H r c t v i := fun hm =>
              he_not_take (List.mem_filter.mp hm).1
            rw [hfull, List.idxOf_append_of_notMem he_not_pref, List.idxOf_cons_self, add_zero]
          unfold recoverColor
          simp only [he_lt, ↓reduceIte, hte]
          rw [ite_eq_right_iff.mpr fun h => absurd h hst1, hidx_eq]
          change c' + 1 = U.getD u 0
          dsimp only [c']; omega
      · intro e' he'
        rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at he'
        rw [getD_set_eq (by omega), ite_eq_right_iff.mpr fun h => absurd h he'.2]
        exact hout_i e' he'.1

/-- **The paper's upward-scan count** (Section 3.5): at a vertex `v` with `d` outgoing accepted
edges, Pass 3's color pointer ends at `col ≤ d`, so the upward scan checks at most `d` colors. -/
theorem pass3Run_col_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {v : ℕ}
    {out₀ used₀ : List ℕ} (hout₀ : out₀.length = H.m) (hused₀ : used₀.length = k)
    (hused₀_spec : ∀ j < k, used₀.getD j 0 = if j + 1 ∈ usedColorsStep1 H k r c t v then 1 else 0)
    (hout₀_spec : ∀ e, out₀.getD e 0 =
      if e ∈ acceptedByTail H t v then
        if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then c e else 0
      else out₀.getD e 0) :
    (pass3Run out₀ used₀ 0 (acceptedByTail H t v)).2.2 ≤ (acceptedByTail H t v).length := by
  have h := pass3_inv hc ht hout₀ hused₀ hused₀_spec hout₀_spec le_rfl
  dsimp only at h
  rw [List.take_length, step2Prefix_end] at h
  have hsum := usedColorsStep1_card_add_step2_length hc t v
  omega

/-- Helper lemma for Pass 3's inner `while` loop: when `out_i[e] = 0`, `nextUnmarked` finds a valid
index `< k` bounded by `d - 1`, and `c' + 1 ≤ d`. -/
theorem pass3_step_bounds {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {v : ℕ}
    {out₀ used₀ : List ℕ} (hout₀ : out₀.length = H.m) (hused₀ : used₀.length = k)
    (hused₀_spec : ∀ j < k, used₀.getD j 0 = if j + 1 ∈ usedColorsStep1 H k r c t v then 1 else 0)
    (hout₀_spec : ∀ e, out₀.getD e 0 =
      if e ∈ acceptedByTail H t v then
        if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then c e else 0
      else out₀.getD e 0)
    {i : ℕ} (hi : i < (acceptedByTail H t v).length) :
    let res := pass3Run out₀ used₀ 0 ((acceptedByTail H t v).take i)
    let e := (acceptedByTail H t v).getD i 0
    res.1.getD e 0 = 0 →
      let c' := nextUnmarked res.2.1 res.2.2
      res.2.2 ≤ c' ∧ c' < k ∧ c' + 1 ≤ (acceptedByTail H t v).length ∧
      (∀ j, res.2.2 ≤ j → j < c' → res.2.1.getD j 0 = 1) ∧
      res.2.1.getD c' 0 ≠ 1 := by
  intro res e h0
  have hnext_inv := pass3_inv hc ht hout₀ hused₀ hused₀_spec hout₀_spec (show i + 1 ≤ _ by omega)
  have hcur_inv := pass3_inv hc ht hout₀ hused₀ hused₀_spec hout₀_spec (show i ≤ _ by omega)
  dsimp only at hnext_inv hcur_inv
  rw [pass3Run_take_succ out₀ used₀ 0 (acceptedByTail H t v) hi] at hnext_inv
  have hstep : pass3Step res e =
      (res.1.set e (nextUnmarked res.2.1 res.2.2 + 1),
       res.2.1.set (nextUnmarked res.2.1 res.2.2) 1,
       nextUnmarked res.2.1 res.2.2 + 1) := by
    unfold pass3Step; rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
  rw [hstep] at hnext_inv
  dsimp only at hnext_inv
  have hd_le_k : (acceptedByTail H t v).length ≤ k := by
    have hcard := ht.2.2 v
    have hnd : (acceptedByTail H t v).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hfeq : (acceptedByTail H t v).toFinset = (Finset.range H.m).filter fun e => t e = some v := by
      ext x; simp [acceptedByTail]
    rw [hfeq]; exact hcard
  have hsum := usedColorsStep1_card_add_step2_length hc t v
  have hs2_le : (step2Prefix H r c t v (i + 1)).length ≤ (step2Edges H r c t v).length := by
    rw [← step2Prefix_end]
    exact ((List.take_sublist_take_left (show i + 1 ≤ _ by omega)).filter _).length_le
  have hc'_le_d : nextUnmarked res.2.1 res.2.2 + 1 ≤ (acceptedByTail H t v).length := by
    have := hnext_inv.2.2.1; omega
  have hspec := nextUnmarkedAux_spec res.2.1 (res.2.1.length - res.2.2) res.2.2
  have hlen : res.2.1.length = k := hcur_inv.2.1
  refine ⟨hspec.1, by omega, hc'_le_d, hspec.2.2.1, ?_⟩
  unfold nextUnmarked at hc'_le_d
  exact hspec.2.2.2 (by omega)

/-- Every accepted edge `e ∈ acceptedByTail H t v` gets a color in `1 .. k` under `recoverColor`. -/
theorem recoverColor_bounds_of_mem {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {v e : ℕ}
    (he : e ∈ acceptedByTail H t v) :
    1 ≤ recoverColor H k r c t e ∧ recoverColor H k r c t e ≤ k := by
  have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he).1
  have hte : t e = some v := by simpa [acceptedByTail] using (List.mem_filter.mp he).2
  unfold recoverColor
  simp only [he_lt, ↓reduceIte, hte]
  by_cases hst1 : ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e
  · rw [ite_eq_left_iff.mpr fun h => absurd hst1 h]
    have hce_ne : c e ≠ 0 := (hc.2 e he_lt).mpr hst1.1
    have hce_le : c e ≤ k := hc.1.1 e he_lt
    omega
  · rw [ite_eq_right_iff.mpr fun h => absurd h hst1]
    have he_s2 : e ∈ step2Edges H r c t v := by
      simp only [step2Edges, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨he_lt, hte, hst1⟩
    have hidx_lt : (step2Edges H r c t v).idxOf e < (step2Edges H r c t v).length :=
      List.idxOf_lt_length_of_mem he_s2
    have hsum_d := usedColorsStep1_card_add_step2_length hc t v
    have hsum_k := unusedColors_length_add_used H k r c t v
    have hd_le_k : (acceptedByTail H t v).length ≤ k := by
      have hcard := ht.2.2 v
      have hnd : (acceptedByTail H t v).Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hfeq : (acceptedByTail H t v).toFinset = (Finset.range H.m).filter fun x => t x = some v := by
        ext x; simp [acceptedByTail]
      rw [hfeq]; exact hcard
    have hlt_U : (step2Edges H r c t v).idxOf e < (unusedColors H k r c t v).length := by omega
    rw [List.getD_eq_getElem _ _ hlt_U]
    have hmem := mem_unusedColors_iff.mp (List.getElem_mem hlt_U)
    exact ⟨hmem.1, hmem.2.1⟩

/-- **Pass 4 (clearing)** restores `used` to `List.replicate k 0`. -/
theorem clearRun_spec {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {v : ℕ}
    {outBuf usedBuf : List ℕ} (hused : usedBuf.length = k)
    (hrec : ∀ e ∈ acceptedByTail H t v, outBuf.getD e 0 = recoverColor H k r c t e)
    (hused_spec : ∀ j < k, usedBuf.getD j 0 =
      if j + 1 ∈ usedColorsStep1 H k r c t v ∨
         j + 1 ∈ (unusedColors H k r c t v).take (step2Edges H r c t v).length
      then 1 else 0) :
    clearRun outBuf usedBuf (acceptedByTail H t v) = List.replicate k 0 := by
  let L := acceptedByTail H t v
  have hclear_getD : ∀ (P : List ℕ) (ub : List ℕ), ub.length = k →
      (∀ e ∈ P, 1 ≤ outBuf.getD e 0 ∧ outBuf.getD e 0 ≤ k) →
      ∀ j < k, (clearRun outBuf ub P).getD j 0 =
        if ∃ e ∈ P, outBuf.getD e 0 = j + 1 then 0 else ub.getD j 0 := by
    intro P
    induction P with
    | nil => intro ub _ _ j _; simp [clearRun]
    | cons e es ih =>
      intro ub hub hpos j hj
      have he_b := hpos e (List.mem_cons_self ..)
      have hes_b : ∀ e' ∈ es, 1 ≤ outBuf.getD e' 0 ∧ outBuf.getD e' 0 ≤ k :=
        fun e' h => hpos e' (List.mem_cons_of_mem e h)
      have hcons : clearRun outBuf ub (e :: es) =
          clearRun outBuf (clearStep outBuf ub e) es := rfl
      rw [hcons, ih (clearStep outBuf ub e) (by simp [clearStep, hub]) hes_b j hj]
      by_cases h1 : ∃ e' ∈ es, outBuf.getD e' 0 = j + 1
      · have h1' : ∃ e' ∈ e :: es, outBuf.getD e' 0 = j + 1 := by
          obtain ⟨e', he', ho⟩ := h1; exact ⟨e', List.mem_cons_of_mem e he', ho⟩
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1' h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
        unfold clearStep
        rw [getD_set_eq (by omega)]
        by_cases h0 : outBuf.getD e 0 = j + 1
        · have h1' : ∃ e' ∈ e :: es, outBuf.getD e' 0 = j + 1 := ⟨e, List.mem_cons_self .., h0⟩
          have hje : j = outBuf.getD e 0 - 1 := by omega
          rw [ite_eq_left_iff.mpr fun h => absurd hje h,
            ite_eq_left_iff.mpr fun h => absurd h1' h]
        · have h1' : ¬ ∃ e' ∈ e :: es, outBuf.getD e' 0 = j + 1 := by
            rintro ⟨e', he', ho⟩
            rcases List.mem_cons.mp he' with rfl | he'
            · exact h0 ho
            · exact h1 ⟨e', he', ho⟩
          have hje : j ≠ outBuf.getD e 0 - 1 := by omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hje,
            ite_eq_right_iff.mpr fun h => absurd h h1']
  have hL_pos : ∀ e ∈ L, 1 ≤ outBuf.getD e 0 ∧ outBuf.getD e 0 ≤ k := fun e he => by
    rw [hrec e he]; exact recoverColor_bounds_of_mem hc ht he
  refine List.ext_getElem (by rw [length_clearRun, hused, List.length_replicate]) fun j hj _ => ?_
  rw [length_clearRun, hused] at hj
  rw [← List.getD_eq_getElem _ 0 (by rw [length_clearRun, hused]; exact hj),
    hclear_getD L usedBuf hused hL_pos j hj, List.getElem_replicate]
  split_ifs with hex
  · rfl
  · rw [hused_spec j hj]
    split_ifs with hmark
    · exfalso
      rcases hmark with hS1 | hU
      · simp only [usedColorsStep1, Finset.mem_filter, Finset.mem_Icc] at hS1
        cases hs : step1Edge H r c t v (j + 1) with
        | none => simp [hs] at hS1
        | some e =>
          have ⟨he_r, hnm, hcj, hte⟩ := step1Edge_mem hs
          have heL : e ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr he_r, by simp [hte]⟩
          apply hex ⟨e, heL, ?_⟩
          rw [hrec e heL]
          unfold recoverColor
          simp [he_r, hte, hnm, hcj, hs]
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hU
        have hsum_d := usedColorsStep1_card_add_step2_length hc t v
        have hsum_k := unusedColors_length_add_used H k r c t v
        have hd_le_k : L.length ≤ k := by
          have hcard := ht.2.2 v
          have hnd : L.Nodup := List.nodup_range.filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hfeq : L.toFinset = (Finset.range H.m).filter fun x => t x = some v := by
            ext x; simp [L, acceptedByTail]
          rw [hfeq]; exact hcard
        have hidx_s2 : idx < (step2Edges H r c t v).length := by
          simp only [List.length_take] at hidx; omega
        let e := (step2Edges H r c t v)[idx]'hidx_s2
        have he_s2 : e ∈ step2Edges H r c t v := List.getElem_mem hidx_s2
        have ⟨he_r, hcond⟩ := List.mem_filter.mp he_s2
        simp only [List.mem_range, decide_eq_true_eq] at he_r hcond
        have heL : e ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr he_r, by simp [hcond.1]⟩
        have hnd_s2 : (step2Edges H r c t v).Nodup := List.nodup_range.filter _
        have hidxOf : (step2Edges H r c t v).idxOf e = idx := hnd_s2.idxOf_getElem idx hidx_s2
        apply hex ⟨e, heL, ?_⟩
        rw [hrec e heL]
        unfold recoverColor
        simp only [he_r, ↓reduceIte, hcond.1]
        rw [ite_eq_right_iff.mpr fun h => absurd h hcond.2, hidxOf]
        dsimp only [L] at hd_le_k
        rw [List.getD_eq_getElem _ _ (by omega)]
        rw [List.getElem_take] at hget
        exact hget
    · rfl

/-! ### Global correctness across all active vertices -/

/-- Output coloring array after running Passes 1–3 at vertex `v` on `outBuf`. -/
def recoverVertexOut (H : Multigraph) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (origBuf : List ℕ)
    (k : ℕ) (outBuf : List ℕ) (v : ℕ) : List ℕ :=
  let L := acceptedByTail H t v
  let st1 := pass1Run c origBuf v outBuf (List.replicate k 0) L
  let st2 := pass2Run c st1.1 st1.2 L
  (pass3Run st2.1 st2.2 0 L).1

/-- Running Passes 1–3 at vertex `v` colors every edge in `acceptedByTail H t v` with
`recoverColor H k r c t` and leaves all other edges unchanged. -/
theorem recoverVertexOut_spec {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    {origBuf : List ℕ} (horig : IsOrigTailBuf H r c origBuf) {v : ℕ}
    {outBuf : List ℕ} (hout : outBuf.length = H.m)
    (hzero : ∀ e ∈ acceptedByTail H t v, outBuf.getD e 0 = 0) :
    let out' := recoverVertexOut H c t origBuf k outBuf v
    out'.length = H.m ∧
    (∀ e ∈ acceptedByTail H t v, out'.getD e 0 = recoverColor H k r c t e) ∧
    (∀ e, e ∉ acceptedByTail H t v → out'.getD e 0 = outBuf.getD e 0) := by
  have hp12 := pass12_spec hV hc horig hout hzero
  set L := acceptedByTail H t v
  set st1 := pass1Run c origBuf v outBuf (List.replicate k 0) L
  set st2 := pass2Run c st1.1 st1.2 L
  have hout2_spec : ∀ e, st2.1.getD e 0 =
      if e ∈ L then
        if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then c e else 0
      else st2.1.getD e 0 := by
    intro e
    by_cases he : e ∈ L
    · rw [hp12.2.2.2 e]; simp [he]
    · simp [he]
  have hp3 := pass3_inv hc ht hp12.1 hp12.2.1 hp12.2.2.1 hout2_spec le_rfl
  dsimp only at hp3
  rw [List.take_length] at hp3
  refine ⟨hp3.1, hp3.2.2.2.2.2.2.1, fun e he => ?_⟩
  change (pass3Run st2.1 st2.2 0 L).1.getD e 0 = outBuf.getD e 0
  rw [hp3.2.2.2.2.2.2.2 e he, hp12.2.2.2 e]
  rw [ite_eq_right_iff.mpr fun h => absurd h he]

/-- Output coloring array after recovering the first `i` vertices of `nonemptyTails H t`. -/
def recoverPrefixOut (H : Multigraph) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (origBuf : List ℕ)
    (k i : ℕ) : List ℕ :=
  ((nonemptyTails H t).take i).foldl (recoverVertexOut H c t origBuf k) (List.replicate H.m 0)

theorem recoverPrefixOut_zero (H : Multigraph) (c : ℕ → ℕ) (t : ℕ → Option ℕ)
    (origBuf : List ℕ) (k : ℕ) :
    recoverPrefixOut H c t origBuf k 0 = List.replicate H.m 0 := rfl

theorem recoverPrefixOut_succ (H : Multigraph) (c : ℕ → ℕ) (t : ℕ → Option ℕ)
    (origBuf : List ℕ) (k : ℕ) {i : ℕ} (hi : i < (nonemptyTails H t).length) :
    recoverPrefixOut H c t origBuf k (i + 1) =
      recoverVertexOut H c t origBuf k (recoverPrefixOut H c t origBuf k i)
        ((nonemptyTails H t).getD i 0) := by
  simp only [recoverPrefixOut, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

/-- Invariant of the outer loop of `recoverColors` over `nonemptyTails H t`. -/
theorem recoverPrefixOut_inv {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    {origBuf : List ℕ} (horig : IsOrigTailBuf H r c origBuf) {i : ℕ}
    (hi : i ≤ (nonemptyTails H t).length) :
    (recoverPrefixOut H c t origBuf k i).length = H.m ∧
    ∀ e < H.m, (recoverPrefixOut H c t origBuf k i).getD e 0 =
      if ∃ v ∈ (nonemptyTails H t).take i, t e = some v then recoverColor H k r c t e else 0 := by
  induction i with
  | zero =>
    refine ⟨List.length_replicate, fun e he => ?_⟩
    simp [recoverPrefixOut, List.getD_eq_getElem?_getD, he]
  | succ i ih =>
    have hi' : i < (nonemptyTails H t).length := by omega
    obtain ⟨hlen, hinv⟩ := ih (by omega)
    rw [recoverPrefixOut_succ H c t origBuf k hi']
    set v := (nonemptyTails H t).getD i 0
    have hv_not_take : v ∉ (nonemptyTails H t).take i := by
      have hnd : (nonemptyTails H t).Nodup := nonemptyVerts_nodup _ _
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, Nat.min_eq_left (by omega)] at hj
      rw [List.getElem_take] at hget
      have hv_eq : v = (nonemptyTails H t)[i]'hi' := List.getD_eq_getElem _ _ hi'
      have heq : (nonemptyTails H t)[j]'(by omega) = (nonemptyTails H t)[i]'hi' :=
        hget.trans hv_eq
      have := (hnd.getElem_inj_iff).mp heq
      omega
    have hzero : ∀ e ∈ acceptedByTail H t v, (recoverPrefixOut H c t origBuf k i).getD e 0 = 0 := by
      intro e he
      have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he).1
      have hte : t e = some v := by simpa [acceptedByTail] using (List.mem_filter.mp he).2
      rw [hinv e he_lt]
      have hnot : ¬ ∃ u ∈ (nonemptyTails H t).take i, t e = some u := by
        rintro ⟨u, hu, htu⟩
        rw [hte] at htu; cases htu; exact hv_not_take hu
      simp only [hnot, ↓reduceIte]
    obtain ⟨hlen', hrec_v, hout_v⟩ := recoverVertexOut_spec hV hc ht horig hlen hzero
    refine ⟨hlen', fun e he => ?_⟩
    have htake : (nonemptyTails H t).take (i + 1) = (nonemptyTails H t).take i ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
        ← List.getD_eq_getElem _ _ hi']
    rw [htake]
    by_cases hev : e ∈ acceptedByTail H t v
    · have hte : t e = some v := by simpa [acceptedByTail] using (List.mem_filter.mp hev).2
      rw [hrec_v e hev]
      have hex : ∃ u ∈ (nonemptyTails H t).take i ++ [v], t e = some u :=
        ⟨v, by simp, hte⟩
      simp only [hex, ↓reduceIte]
    · rw [hout_v e hev, hinv e he]
      have hne : t e ≠ some v := fun h =>
        hev (List.mem_filter.mpr ⟨List.mem_range.mpr he, by simp [h]⟩)
      have hiff : (∃ u ∈ (nonemptyTails H t).take i ++ [v], t e = some u) ↔
          (∃ u ∈ (nonemptyTails H t).take i, t e = some u) := by
        constructor
        · rintro ⟨u, hu, htu⟩
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact ⟨u, hu, htu⟩
          · exact absurd htu hne
        · rintro ⟨u, hu, htu⟩
          exact ⟨u, List.mem_append_left _ hu, htu⟩
      simp only [hiff]

/-- **Global correctness of color recovery**: after processing all vertices in `nonemptyTails H t`,
the output array equals `(List.range H.m).map (recoverColor H k r c t)`. -/
theorem recoverAll_eq_map {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    {origBuf : List ℕ} (horig : IsOrigTailBuf H r c origBuf) :
    recoverPrefixOut H c t origBuf k (nonemptyTails H t).length =
      (List.range H.m).map (recoverColor H k r c t) := by
  obtain ⟨hlen, hinv⟩ := recoverPrefixOut_inv hV hc ht horig le_rfl
  rw [List.take_length] at hinv
  refine List.ext_getElem (by simp [hlen]) fun e he _ => ?_
  rw [hlen] at he
  rw [← List.getD_eq_getElem _ 0 (by omega), hinv e he, List.getElem_map, List.getElem_range]
  cases hte : t e with
  | none =>
    have hnot : ¬ ∃ v ∈ nonemptyTails H t, (none : Option ℕ) = some v := by
      rintro ⟨v, _, htv⟩; cases htv
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
    unfold recoverColor
    simp only [he, ↓reduceIte, hte]
  | some v =>
    have hmeet : H.IsMeeting {v} e := (ht.2.1 e he v hte).1
    have hv_lt : v < H.n := by
      rw [isMeeting_singleton_iff_of_lt he] at hmeet
      rcases hmeet with h | h
      · rw [← h]; exact edgeFst_lt hV he
      · rw [← h]; exact edgeSnd_lt hV he
    have he_mem : e ∈ acceptedByTail H t v :=
      List.mem_filter.mpr ⟨List.mem_range.mpr he, by simp [hte]⟩
    have hv_ne : v ∈ nonemptyTails H t :=
      mem_nonemptyVerts_iff.mpr ⟨hv_lt, List.length_pos_of_mem he_mem⟩
    have hex : ∃ v_1 ∈ nonemptyTails H t, some v = some v_1 := ⟨v, hv_ne, rfl⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hex h]

end Arboricity.Star
