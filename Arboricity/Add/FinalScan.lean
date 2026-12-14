module

public import Arboricity.Add.DivideStep
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Final scan, Lemmas 4.4 and 4.5, and Theorem 4 correctness

This file formalizes the final scan of Section 4.1,
**Lemma 4.4** (Counting unfilled places and the final scan), **Lemma 4.5** (The two exact
cases), and the correctness part of **Theorem 4** (`IsAddAnswer`):

* `IsFinalScanResult` and `finalScan`: scans final blocks for any `b` with
  `e_G(b) > k(|b| - 1)` (returning `b` as a violating set), or otherwise returns the coloring
  formed by the top-level returned edges and `I(b)` for all final blocks `b`.
* `IsAddRun`: a complete run of Section 4.1's procedure on `(G, k, t, c₀, D)`, handling both
  `D = ∅` and `D.Nonempty` (via `CallExec` and `IsFinalScanResult`).
* **Lemma 4.4** (`lemma_4_4_1`, `lemma_4_4_2`, `lemma_4_4_3`, `lemma_4_4`): `deficit = unfilled`,
  `unfilled ≤ k(n - 1)/t`, and the final scan returns either a violating set or a partial
  `k`-coloring coloring all of `G - D` with at most `unfilled ≤ k(n - 1)/t` uncolored edges.
* **Lemma 4.5** (`lemma_4_5`, `callExec_merges_unit_U`): when `2t ≥ n` or `G` has no dense set,
  every merge in Step 5 has `|U| = 1`, `unfilled = 0`, and if no violating set is returned then
  no edge is left uncolored.
* **Theorem 4 correctness** (`finalScan_isAddAnswer`, `addRun_isAddAnswer`): the returned answer
  satisfies `G.IsAddAnswer k D t`.
-/

@[expose] public section

namespace Arboricity.Add

open Multigraph

/-! ### Final scan and complete run predicates -/

/-- Specification of the final scan (Section 4.1): either some final block
`b` has `e_G(b) > k(|b| - 1)` and we return its vertex set `S = blockVerts G b`, or every final
block satisfies `e_G(b) ≤ k(|b| - 1)` and we return a coloring agreeing with `st.col` on all edges
of `G`. -/
def IsFinalScanResult (G : Multigraph) (k : ℕ) (st : State) : Finset ℕ ⊕ (ℕ → ℕ) → Prop
  | .inl S => ∃ b ∈ st.blocks G, S = st.blockVerts G b ∧ k * (S.card - 1) < G.inducedEdges S
  | .inr c =>
      (∀ b ∈ st.blocks G, G.inducedEdges (st.blockVerts G b) ≤ k * ((st.blockVerts G b).card - 1)) ∧
      (∀ j < G.m, c j = st.col j)

/-- Canonical final scan function selecting a violating final block if one exists, otherwise
returning `st.col`. -/
noncomputable def finalScan (G : Multigraph) (k : ℕ) (st : State) : Finset ℕ ⊕ (ℕ → ℕ) :=
  let bad := (st.blocks G).filter fun b =>
    k * ((st.blockVerts G b).card - 1) < G.inducedEdges (st.blockVerts G b)
  if h : bad.Nonempty then
    .inl (st.blockVerts G (bad.min' h))
  else
    .inr st.col

theorem finalScan_spec (G : Multigraph) (k : ℕ) (st : State) :
    IsFinalScanResult G k st (finalScan G k st) := by
  unfold finalScan
  dsimp only
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    have hf := Finset.mem_filter.mp hmem
    exact ⟨_, hf.1, rfl, hf.2⟩
  · refine ⟨fun b hb => ?_, fun _ _ => rfl⟩
    by_contra hlt
    push Not at hlt
    exact h ⟨b, Finset.mem_filter.mpr ⟨hb, hlt⟩⟩

/-- A complete run of Section 4.1's procedure on `(G, k, t, c₀, D)` returning `ans`:
if `D = ∅`, returns `.inr c₀`; otherwise runs `CallExec` from `initState c₀` on `topCallInput`
and applies the final scan. -/
def IsAddRun (G : Multigraph) (k t : ℕ) (c₀ : ℕ → ℕ) (D : Finset ℕ)
    (ans : Finset ℕ ⊕ (ℕ → ℕ)) : Prop :=
  (D = ∅ ∧ ans = .inr c₀) ∨
  (D.Nonempty ∧ ∃ U st' retEdges unfilled,
    U ≠ [] ∧ U.Nodup ∧ U.toFinset = D ∧
    CallExec G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled ∧
    IsFinalScanResult G k st' ans)

/-! ### Helper lemmas for the final scan -/

private theorem inducedEdges_zero_of_card_le_one {G : Multigraph} (hG : G.IsValid)
    {S : Finset ℕ} (hcard : S.card ≤ 1) : G.inducedEdges S = 0 := by
  rw [inducedEdges_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hin
  rcases isInside_iff.mp hin with ⟨e, he, h1, h2⟩
  have hval := hG e (List.mem_of_getElem? he)
  exact hval.2.2 (Finset.card_le_one.mp hcard e.1 h1 e.2 h2)

private theorem isForest_of_lt_m {G : Multigraph} {F : Set ℕ}
    (hF : G.IsForest (F ∩ {j | j < G.m})) : G.IsForest F := by
  intro u steps hc
  refine hF u steps ⟨?_, hc.2⟩
  have hsub : ∀ {a b : ℕ} {s : List (ℕ × ℕ)},
      G.IsWalk F a s b → G.IsWalk (F ∩ {j | j < G.m}) a s b := by
    intro a b s hw
    induction hw with
    | nil a => exact .nil a
    | cons he hj _ ih => exact .cons ⟨he, hj.lt_m⟩ hj ih
  exact hsub hc.1

/-! ### Lemma 4.4: Counting unfilled places and the final scan -/

/-- **Lemma 4.4(1)** (Section 4.3): After a top-level call ending in `st'` with
`unfilled` unfilled places, the sum `∑ b, (k(|b| - 1) - |I(b)|)` equals `unfilled`. -/
theorem lemma_4_4_1 {G : Multigraph} {k t : ℕ} {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    {st' : State} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled) :
    st'.deficit G k = unfilled := by
  rw [hpost.deficit_eq, initState_deficit, zero_add]

/-- **Lemma 4.4(2)** (Section 4.3): Across the run, `t * unfilled ≤ k * (n - 1)`,
hence `(unfilled : ℚ) ≤ k * (n - 1) / t`. -/
theorem lemma_4_4_2 {G : Multigraph} (hn : 1 ≤ G.n) {k t : ℕ} (ht : 1 ≤ t)
    {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    {st' : State} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled) :
    t * unfilled ≤ k * (G.n - 1) ∧
    (unfilled : ℚ) ≤ (k : ℚ) * ((G.n : ℚ) - 1) / (t : ℚ) := by
  have hblocks0 : ((initState c₀).blocks G).card = G.n := by
    rw [initState_blocks, Finset.card_range]
  have hblocks'_pos : 1 ≤ (st'.blocks G).card :=
    Finset.card_pos.mpr (State.blocks_nonempty hn)
  have hle_nat : t * unfilled ≤ k * (G.n - 1) := by
    have h1 := hpost.unfilled_le
    rw [hblocks0] at h1
    exact h1.trans (Nat.mul_le_mul_left k (by omega))
  refine ⟨hle_nat, ?_⟩
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ ht_pos]
  have hcast : ((t * unfilled : ℕ) : ℚ) ≤ ((k * (G.n - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hle_nat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hcast
  linarith

/-- **Lemma 4.4(3)** (Section 4.3): After a top-level call satisfying `CallPost`,
the final scan returns either a violating set of `G`, or a partial `k`-coloring of `G` that colors
every edge of `G - D` and leaves at most `unfilled ≤ k(n - 1)/t` edges uncolored. -/
theorem lemma_4_4_3 {G : Multigraph} (hG : G.IsValid) (hn : 1 ≤ G.n) {k t : ℕ} (ht : 1 ≤ t)
    {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    {st' : State} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled)
    {ans : Finset ℕ ⊕ (ℕ → ℕ)} (hscan : IsFinalScanResult G k st' ans) :
    match ans with
    | .inl S => G.IsViolatingSet k S
    | .inr c => G.ColorsOff k c D ∧ G.uncolored c ≤ unfilled ∧
        (G.uncolored c : ℚ) ≤ (k : ℚ) * ((G.n : ℚ) - 1) / (t : ℚ) := by
  let top := topCallInput G D U
  have htop_union : top.oldEdges ∪ top.newEdges = Finset.range G.m := by
    ext j
    simp only [top, topCallInput, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  have hstored0 : (initState c₀).allStored G = ∅ := initState_allStored G c₀
  have hnewly : st'.allStored G \ (initState c₀).allStored G = st'.allStored G := by
    rw [hstored0, Finset.sdiff_empty]
  cases ans with
  | inl S =>
    rcases hscan with ⟨b, hb, rfl, hgt⟩
    refine ⟨?_, ?_, hgt⟩
    · intro v hv
      exact Finset.mem_range.mpr (State.mem_blockVerts_iff.mp hv).1
    · by_contra hlt
      have h0 := inducedEdges_zero_of_card_le_one hG (by omega : (st'.blockVerts G b).card ≤ 1)
      omega
  | inr c =>
    rcases hscan with ⟨hblocks_ok, hcol_eq⟩
    -- 1. Characterize colored edges of c: exactly retEdges ∪ st'.allStored G
    have hcolored_iff : ∀ j < G.m, c j ≠ 0 ↔ j ∈ retEdges ∪ st'.allStored G := by
      intro j hjm
      rw [hcol_eq j hjm]
      constructor
      · intro hne0
        by_contra hnot
        have hj_in : j ∈ top.oldEdges ∪ top.newEdges := htop_union.symm ▸ Finset.mem_range.mpr hjm
        rcases Finset.mem_union.mp hj_in with hold | hnew
        · exact hnot (hnewly ▸ hpost.oldEdges_covered hold)
        · exact hne0 (hpost.uncolored_new_inside_block j hnew (hnewly.symm ▸ hnot)).1
      · intro hmem
        rcases Finset.mem_union.mp hmem with hret | hst'
        · have h1 := (hpost.ret_colored j hret).1; omega
        · rcases Finset.mem_biUnion.mp hst' with ⟨b, hb, hjb⟩
          have h1 := (hpost.valid_state.stored_colored b hb j hjb).1; omega
    -- 2. Prove G.ColorsOff k c D
    have hcolorsOff : G.ColorsOff k c D := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro j hjm
        rw [hcol_eq j hjm]
        by_cases hmem : j ∈ retEdges ∪ st'.allStored G
        · rcases Finset.mem_union.mp hmem with hret | hst'
          · exact (hpost.ret_colored j hret).2
          · rcases Finset.mem_biUnion.mp hst' with ⟨b, hb, hjb⟩
            exact (hpost.valid_state.stored_colored b hb j hjb).2
        · have h0 : st'.col j = 0 := by
            by_contra hne0
            exact hmem ((hcolored_iff j hjm).mp (by rwa [hcol_eq j hjm]))
          rw [h0]
          exact Nat.zero_le k
      · intro i hi1 hik
        -- Apply Remark 4.2 to st'.blk, E_out = retEdges of color i, E_in = allStored of color i
        apply isForest_of_lt_m
        let Eout : Set ℕ := {j | j ∈ retEdges ∧ st'.col j = i}
        let Ein : Set ℕ := {j | j ∈ st'.allStored G ∧ st'.col j = i}
        have hset_eq : {j | c j = i} ∩ {j | j < G.m} = Ein ∪ Eout := by
          ext j
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Ein, Eout]
          constructor
          · rintro ⟨hcj, hjm⟩
            have hne0 : c j ≠ 0 := by omega
            have hmem := (hcolored_iff j hjm).mp hne0
            have hsc : st'.col j = i := (hcol_eq j hjm).symm.trans hcj
            rcases Finset.mem_union.mp hmem with hret | hst'
            · exact Or.inr ⟨hret, hsc⟩
            · exact Or.inl ⟨hst', hsc⟩
          · rintro (⟨hst', hsc⟩ | ⟨hret, hsc⟩)
            · rcases Finset.mem_biUnion.mp hst' with ⟨b, hb, hjb⟩
              have hjm := hpost.valid_state.stored_lt_m b hb j hjb
              exact ⟨(hcol_eq j hjm).trans hsc, hjm⟩
            · have hjm := hpost.ret_lt_m j hret
              exact ⟨(hcol_eq j hjm).trans hsc, hjm⟩
        rw [hset_eq]
        refine remark_4_2 hG (φ := st'.blk) ?_ ?_ ?_ (hpost.ret_forest i hi1 hik)
        · intro j hj; exact (hpost.ret_between j hj.1).2
        · intro j hj
          rcases Finset.mem_biUnion.mp hj.1 with ⟨b, hb, hjb⟩
          rcases isInside_iff.mp (hpost.valid_state.stored_inside b hb j hjb) with ⟨e, he, h1, h2⟩
          exact inFibre_iff.mpr ⟨e, he,
            (State.mem_blockVerts_iff.mp h1).2.trans (State.mem_blockVerts_iff.mp h2).2.symm⟩
        · intro b
          by_cases hb : b ∈ st'.blocks G
          · refine (hpost.valid_state.stored_forest b hb i hi1 hik).mono ?_
            intro j ⟨⟨hjall, hjcol⟩, hjfib⟩
            rcases Finset.mem_biUnion.mp hjall with ⟨b', hb', hjb'⟩
            rcases isInside_iff.mp (hpost.valid_state.stored_inside b' hb' j hjb') with ⟨e, he, h1, _⟩
            rcases isInside_iff.mp hjfib with ⟨e', he', hc1, _⟩
            rw [he] at he'; cases he'
            have hbb' : b' = b :=
              (State.mem_blockVerts_iff.mp h1).2.symm.trans (Finset.mem_filter.mp hc1).2
            subst hbb'
            exact ⟨hjb', hjcol⟩
          · have hempty : Ein ∩ G.edgesInside ((Finset.range G.n).filter fun v => st'.blk v = b) = ∅ := by
              ext j
              simp only [Set.mem_inter_iff, Ein, Set.mem_ofPred_eq, mem_edgesInside,
                Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨hjall, _⟩ hjfib
              rcases isInside_iff.mp hjfib with ⟨e, _, hc1, _⟩
              have hc1' := Finset.mem_filter.mp hc1
              exact hb (State.mem_blocks_iff.mpr ⟨e.1, Finset.mem_range.mp hc1'.1, hc1'.2⟩)
            rw [hempty]
            exact isForest_empty G
      · intro j hjm hnotD
        rw [hcolored_iff j hjm]
        have hold : j ∈ top.oldEdges := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hnotD⟩
        exact hnewly ▸ hpost.oldEdges_covered hold
    -- 3. Bound G.uncolored c by st'.deficit G k = unfilled
    let uncIn : ℕ → Finset ℕ := fun b =>
      (Finset.range G.m).filter fun j => c j = 0 ∧ G.IsInside (st'.blockVerts G b) j
    have hunc_biUnion : (Finset.range G.m).filter (fun j => c j = 0) =
        (st'.blocks G).biUnion uncIn := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, uncIn]
      constructor
      · rintro ⟨hjm, hcj0⟩
        have hnot : j ∉ retEdges ∪ st'.allStored G := fun h =>
          (hcolored_iff j hjm).mpr h hcj0
        have hj_in : j ∈ top.oldEdges ∪ top.newEdges := htop_union.symm ▸ Finset.mem_range.mpr hjm
        have hnew : j ∈ top.newEdges := by
          rcases Finset.mem_union.mp hj_in with hold | hnew
          · exact absurd (hnewly ▸ hpost.oldEdges_covered hold) hnot
          · exact hnew
        rcases (hpost.uncolored_new_inside_block j hnew (hnewly.symm ▸ hnot)).2 with ⟨b, hbres, hinb⟩
        exact ⟨b, CallPost.resultingBlocks_sub_blocks hbres, hjm, hcj0,
          (edgeInsideBlock_iff_isInside_blockVerts hG).mp hinb⟩
      · rintro ⟨_, _, hjm, hcj0, _⟩
        exact ⟨hjm, hcj0⟩
    have hunc_disj : Set.PairwiseDisjoint (st'.blocks G : Set ℕ) uncIn := by
      intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      rcases isInside_iff.mp (Finset.mem_filter.mp h1).2.2 with ⟨e₁, he₁, hu₁, _⟩
      rcases isInside_iff.mp (Finset.mem_filter.mp h2).2.2 with ⟨e₂, he₂, hu₂, _⟩
      rw [he₁] at he₂; cases he₂
      exact hne ((State.mem_blockVerts_iff.mp hu₁).2.symm.trans (State.mem_blockVerts_iff.mp hu₂).2)
    have hunc_block_le : ∀ b ∈ st'.blocks G,
        (uncIn b).card ≤ k * ((st'.blockVerts G b).card - 1) - (st'.stored b).card := by
      intro b hb
      have hdisj : Disjoint (uncIn b) (st'.stored b) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
        have hcj0 := (Finset.mem_filter.mp hj1).2.1
        have hcol1 := (hpost.valid_state.stored_colored b hb j hj2).1
        rw [hcol_eq j hjm] at hcj0
        omega
      have hsub : uncIn b ∪ st'.stored b ⊆
          (Finset.range G.m).filter fun j => G.IsInside (st'.blockVerts G b) j := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range]
        rcases Finset.mem_union.mp hj with h1 | h2
        · have hf := Finset.mem_filter.mp h1
          exact ⟨Finset.mem_range.mp hf.1, hf.2.2⟩
        · exact ⟨hpost.valid_state.stored_lt_m b hb j h2,
            hpost.valid_state.stored_inside b hb j h2⟩
      have hcard_sum : (uncIn b).card + (st'.stored b).card ≤ G.inducedEdges (st'.blockVerts G b) := by
        rw [inducedEdges_eq_card_filter, ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      have hle_k := hblocks_ok b hb
      omega
    have hunc_le : G.uncolored c ≤ unfilled := by
      unfold Multigraph.uncolored
      rw [hunc_biUnion, Finset.card_biUnion hunc_disj, ← lemma_4_4_1 hpost]
      exact Finset.sum_le_sum hunc_block_le
    refine ⟨hcolorsOff, hunc_le, ?_⟩
    exact (Nat.cast_le.mpr hunc_le).trans (lemma_4_4_2 hn ht hpost).2

/-- **Lemma 4.4** (Counting unfilled places and the final scan, Section 4.3,
Lemma 4.4): combined statement for any `CallExec` from the initial state. -/
theorem lemma_4_4 {G : Multigraph} (hG : G.IsValid) (hn : 1 ≤ G.n) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    (hD_sub : D ⊆ Finset.range G.n) (hU_ne : U ≠ []) (hU_nodup : U.Nodup)
    (hU_eq : U.toFinset = D) (hc₀ : G.IsColoringOff k c₀ D)
    {st' : State} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hexec : CallExec G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled)
    {ans : Finset ℕ ⊕ (ℕ → ℕ)} (hscan : IsFinalScanResult G k st' ans) :
    st'.deficit G k = unfilled ∧
    (unfilled : ℚ) ≤ (k : ℚ) * ((G.n : ℚ) - 1) / (t : ℚ) ∧
    match ans with
    | .inl S => G.IsViolatingSet k S
    | .inr c => G.ColorsOff k c D ∧ G.uncolored c ≤ unfilled ∧
        (G.uncolored c : ℚ) ≤ (k : ℚ) * ((G.n : ℚ) - 1) / (t : ℚ) := by
  have hpre := topCall_pre hG hD_sub hU_ne hU_nodup hU_eq hc₀
  have hpost := lemma_4_3 hG hk ht hpre hexec
  exact ⟨lemma_4_4_1 hpost, (lemma_4_4_2 hn ht hpost).2, lemma_4_4_3 hG hn ht hpost hscan⟩

/-! ### Lemma 4.5: The two exact cases -/

/-- An execution of the recursive procedure in which every Step 5 merge has `|U| = 1`
(Lemma 4.5, Section 4.3). -/
inductive CallExecUnitU (G : Multigraph) (k t : ℕ) :
    State → CallInput → State → Finset ℕ → ℕ → Prop
  | step1 {st inp} (hno : inp.newEdges = ∅) :
      CallExecUnitU G k t st inp st inp.oldEdges 0
  | step4 {st inp} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hnomiss : missingEdges out = ∅) :
      CallExecUnitU G k t st inp (step4State out) (inp.oldEdges ∪ inp.newEdges) 0
  | step5 {st inp} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hmiss : (missingEdges out).Nonempty) (hmerge : shouldMerge t inp out.X)
      (hu1 : inp.U.length = 1) (rep : ℕ) (hrep : rep ∈ out.X) :
      CallExecUnitU G k t st inp (step5State out rep) (step5Ret out) (step5Unfilled k inp)
  | step6 {st inp} (hne : inp.newEdges.Nonempty) (out : Step2Outcome G k st inp)
      (hmiss : (missingEdges out).Nonempty) (hdiv : ¬ shouldMerge t inp out.X)
      {st₁ st₂ ret₁ ret₂ unfilled₁ unfilled₂}
      (hc₁ : CallExecUnitU G k t (step6PreState out) (step6Child1Input G st inp out.X)
        st₁ ret₁ unfilled₁)
      (hc₂ : CallExecUnitU G k t st₁ (step6Child2Input G st st₁ inp out.X ret₁)
        st₂ ret₂ unfilled₂) :
      CallExecUnitU G k t st inp st₂ (step6Ret G st inp out.X ret₂) (unfilled₁ + unfilled₂)

/-- In any execution starting with `st.deficit G k = 0`, if `2t ≥ n` or `G` has no dense set,
then every merge in Step 5 has `|U| = 1`. -/
theorem callExec_merges_unit_U {G : Multigraph} (hG : G.IsValid) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hexact : G.n ≤ 2 * t ∨ ∀ S ⊆ Finset.range G.n, ¬ G.IsDense k t S)
    {st st' : State} {inp : CallInput} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpre : CallPre G k st inp) (hdef : st.deficit G k = 0)
    (hexec : CallExec G k t st inp st' retEdges unfilled) :
    CallExecUnitU G k t st inp st' retEdges unfilled := by
  induction hexec with
  | step1 hno => exact .step1 hno
  | step4 hne out hnomiss => exact .step4 hne out hnomiss
  | step5 hne out hmiss hmerge rep hrep =>
    exact .step5 hne out hmiss hmerge (step5_exact_unit_U hG hk ht hpre out hmerge hdef hexact)
      rep hrep
  | @step6 st0 inp0 hne out hmiss hdiv st₁ _ ret₁ _ u₁ _ hc₁ hc₂ ih₁ ih₂ =>
    have hU2 : 2 ≤ inp0.U.length := by
      have hpos := hpre.U_length_pos
      have hne1 : inp0.U.length ≠ 1 := fun h => hdiv (Or.inl h)
      omega
    have hpre₁ := step6_child1_pre hG hpre out hU2
    have hdef0 : (step6PreState out).deficit G k = 0 := hdef
    have hpost₁ := lemma_4_3 hG hk ht hpre₁ hc₁
    have hu1 : u₁ = 0 := hpost₁.exact_zero hexact hdef0
    have hdef1 : st₁.deficit G k = 0 := by rw [hpost₁.deficit_eq, hdef0, hu1]
    have hpre₂ := step6_child2_pre hG hpre out hU2 hpost₁
    exact .step6 hne out hmiss hdiv (ih₁ hpre₁ hdef0) (ih₂ hpre₂ hdef1)

/-- **Lemma 4.5** (The two exact cases, Section 4.3): if `2t ≥ n` or
`G` has no dense set, then every merge in Step 5 has `|U| = 1`, and if the final scan does not
return a violating set, no edge of `G` is left uncolored. -/
theorem lemma_4_5 {G : Multigraph} (hG : G.IsValid) (hn : 1 ≤ G.n) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    (hD_sub : D ⊆ Finset.range G.n) (hU_ne : U ≠ []) (hU_nodup : U.Nodup)
    (hU_eq : U.toFinset = D) (hc₀ : G.IsColoringOff k c₀ D)
    (hexact : G.n ≤ 2 * t ∨ ∀ S ⊆ Finset.range G.n, ¬ G.IsDense k t S)
    {st' : State} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hexec : CallExec G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled)
    {ans : Finset ℕ ⊕ (ℕ → ℕ)} (hscan : IsFinalScanResult G k st' ans) :
    CallExecUnitU G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled ∧
    unfilled = 0 ∧ (∀ c, ans = .inr c → G.uncolored c = 0) := by
  have hpre := topCall_pre hG hD_sub hU_ne hU_nodup hU_eq hc₀
  have hpost := lemma_4_3 hG hk ht hpre hexec
  have hu0 : unfilled = 0 := hpost.exact_zero hexact (initState_deficit G k c₀)
  refine ⟨callExec_merges_unit_U hG hk ht hexact hpre (initState_deficit G k c₀) hexec, hu0, ?_⟩
  intro c hans
  subst hans
  have hle := (lemma_4_4_3 hG hn ht hpost hscan).2.1
  omega

/-! ### Correctness of Theorem 4 (`IsAddAnswer`) -/

/-- **Theorem 4 correctness (from `CallPost`)**: given a top-level `CallPost` and a final scan
result `ans`, `ans` satisfies `G.IsAddAnswer k D t ans`. Shaped for the program's top-level
specification. -/
theorem finalScan_isAddAnswer {G : Multigraph} (hG : G.IsValid) (hn : 1 ≤ G.n) {k t : ℕ}
    (ht : 1 ≤ t) {c₀ : ℕ → ℕ} {D : Finset ℕ} {U : List ℕ}
    {st' : State} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t (initState c₀) (topCallInput G D U) st' retEdges unfilled)
    {ans : Finset ℕ ⊕ (ℕ → ℕ)} (hscan : IsFinalScanResult G k st' ans) :
    G.IsAddAnswer k D t ans := by
  have h443 := lemma_4_4_3 hG hn ht hpost hscan
  cases ans with
  | inl S => exact h443
  | inr c =>
    refine ⟨h443.1, h443.2.2, fun hexact => ?_⟩
    have hu0 : unfilled = 0 := hpost.exact_zero hexact (initState_deficit G k c₀)
    have hle := h443.2.1
    omega

/-- **Theorem 4 correctness (complete run, Section 4.5)**: any run
`IsAddRun G k t c₀ D ans` (whether `D = ∅` or `D.Nonempty`) produces an answer satisfying
`G.IsAddAnswer k D t ans`. -/
theorem addRun_isAddAnswer {G : Multigraph} (hG : G.IsValid) (hn : 1 ≤ G.n) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) {c₀ : ℕ → ℕ} {D : Finset ℕ}
    (hD_sub : D ⊆ Finset.range G.n) (hc₀ : G.IsColoringOff k c₀ D)
    {ans : Finset ℕ ⊕ (ℕ → ℕ)} (hrun : IsAddRun G k t c₀ D ans) :
    G.IsAddAnswer k D t ans := by
  rcases hrun with ⟨rfl, rfl⟩ | ⟨_, U, st', retEdges, unfilled, hU_ne, hU_nodup, hU_eq, hexec, hscan⟩
  · -- D = ∅: return c₀ directly, which colors every edge of G
    have hunc0 : G.uncolored c₀ = 0 := by
      unfold Multigraph.uncolored
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hc0
      have hnot : ¬ G.IsMeeting ∅ j := by
        rw [isMeeting_iff]; rintro ⟨_, _, h | h⟩ <;> exact Finset.notMem_empty _ h
      exact (hc₀.2 j (Finset.mem_range.mp hj)).mpr hnot hc0
    refine ⟨⟨hc₀.1, fun j hjm hnot => (hc₀.2 j hjm).mpr hnot⟩, ?_, fun _ => hunc0⟩
    rw [hunc0, Nat.cast_zero]
    have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℚ) ≤ (G.n : ℚ) := by exact_mod_cast hn
    have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    exact div_nonneg (mul_nonneg hk_nonneg (sub_nonneg.mpr hn_ge1)) (le_of_lt ht_pos)
  · have hpre := topCall_pre hG hD_sub hU_ne hU_nodup hU_eq hc₀
    have hpost := lemma_4_3 hG hk ht hpre hexec
    exact finalScan_isAddAnswer hG hn ht hpost hscan

/-- Non-vacuity witness showing `CallPre`, `Step2Graph`, `Step2Outcome.star`, `CallExec`,
`IsFinalScanResult`, and `IsAddRun` all hold simultaneously on a nontrivial graph
(`n = 2`, one edge `(0, 1)`, `D = {0}`, `k = 1`, `t = 1`). -/
theorem exists_nontrivial_addRun :
    let G : Multigraph := ⟨2, [(0, 1)]⟩
    ∃ ans, G.IsValid ∧ G.IsColoringOff 1 (fun _ => 0) {0} ∧
      IsAddRun G 1 1 (fun _ => 0) {0} ans := by
  let G : Multigraph := ⟨2, [(0, 1)]⟩
  have hG : G.IsValid := by
    intro e he; simp only [G, List.mem_singleton] at he; subst he; dsimp only [G]; exact ⟨by omega, by omega, by omega⟩
  have hc₀ : G.IsColoringOff 1 (fun _ => 0) {0} := by
    refine ⟨⟨fun _ _ => Nat.zero_le 1, fun i hi1 _ => ?_⟩, fun j hj => ?_⟩
    · have hempty : {j : ℕ | (0 : ℕ) = i} = ∅ := by ext x; simp; omega
      rw [hempty]; exact isForest_empty G
    · have hj0 : j = 0 := by simp [G, Multigraph.m] at hj; omega
      subst hj0
      have hm : G.IsMeeting {0} 0 := isMeeting_iff.mpr ⟨(0, 1), rfl, Or.inl (Finset.mem_singleton_self 0)⟩
      simp [hm]
  let st0 := initState (fun _ => 0)
  let inp := topCallInput G {0} [0]
  have hstar_ne : (starEdges G st0 inp).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [inp, topCallInput, Finset.mem_filter, Finset.mem_range, G, Multigraph.m,
        List.length_singleton]
      exact ⟨by omega, isMeeting_iff.mpr ⟨(0, 1), rfl, Or.inl (Finset.mem_singleton_self 0)⟩⟩
    · intro hin
      rcases edgeInsideBlocks_iff.mp hin with ⟨e, he, _, h2⟩
      simp only [G, List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      simp [st0, initState, inp, topCallInput] at h2
  have hstep2_eq : step2Edges G st0 inp = {0} := by
    ext j
    simp only [step2Edges, starEdges, inp, topCallInput, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range, Finset.mem_singleton, G, Multigraph.m, List.length_singleton]
    constructor
    · rintro (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> omega
    · rintro rfl
      refine Or.inr ⟨⟨by omega,
        isMeeting_iff.mpr ⟨(0, 1), rfl, Or.inl (Finset.mem_singleton_self 0)⟩⟩, ?_⟩
      intro hin
      rcases edgeInsideBlocks_iff.mp hin with ⟨e, he, _, h2⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he; simp [st0, initState] at h2
  have htouch : 1 ∈ touchedBlocks G st0 inp := by
    simp only [touchedBlocks, inp, topCallInput, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_range, Finset.mem_singleton, G]
    refine ⟨⟨by omega, by omega⟩, 0, hstep2_eq ▸ Finset.mem_singleton_self 0, ?_⟩
    exact edgeMeetsBlocks_iff.mpr ⟨(0, 1), rfl, Or.inr (by simp [st0, initState])⟩
  let sg : Step2Graph G st0 inp :=
    { H := G
      r := 0
      edgeList := [0]
      toBlock := id
      r_lt := by simp [G]
      edgeList_nodup := List.nodup_singleton 0
      edgeList_toFinset := by rw [hstep2_eq]; simp
      edges_length := by simp [G]
      toBlock_mem := fun v hv hne => by
        simp only [G] at hv
        have hv1 : v = 1 := by omega
        subst hv1; exact htouch
      toBlock_inj := fun _ _ _ _ _ _ h => h
      edges_rel := fun idx hi => by
        have h0 : idx = 0 := by simp at hi; omega
        subst h0
        refine ⟨(0, 1), rfl, by simp [G], by simp [G], Or.inl ⟨rfl, by simp [st0, initState, inp, topCallInput]⟩,
          Or.inr ⟨by simp [G], by simp [st0, initState, G]⟩⟩ }
  have hstar : sg.H.IsStarAnswer 1 sg.r (fun _ => 1) {0} :=
    { colors_off := ⟨⟨fun _ _ => le_rfl, fun i _ _ => isForest_of_m_le_one (by simp [sg, G, Multigraph.m]) _⟩,
        fun _ _ _ => Nat.one_ne_zero⟩
      maximal := fun c'' _ => by
        have h1 : sg.H.coloredAt sg.r c'' ≤ 1 := by
          unfold Multigraph.coloredAt
          calc ((Finset.range sg.H.m).filter _).card ≤ (Finset.range sg.H.m).card := Finset.card_filter_le _ _
            _ = 1 := by simp [sg, G, Multigraph.m]
        have h2 : sg.H.coloredAt sg.r (fun _ => 1) = 1 := by
          unfold Multigraph.coloredAt
          have hfilt : (Finset.range sg.H.m).filter (fun j => (1 : ℕ) ≠ 0 ∧ sg.H.IsMeeting {sg.r} j) = {0} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, sg, G, Multigraph.m,
              List.length_singleton]
            constructor
            · rintro ⟨h, _⟩; omega
            · rintro rfl; exact ⟨by omega, by omega, isMeeting_iff.mpr ⟨(0, 1), rfl, Or.inl (Finset.mem_singleton_self 0)⟩⟩
          rw [hfilt, Finset.card_singleton]
        omega
      subset := by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [sg, G]
      root_mem := Finset.mem_singleton_self 0
      tight := by
        refine ⟨⟨0, Finset.mem_singleton_self 0⟩, ?_⟩
        unfold Multigraph.coloredInside
        have hempty : (Finset.range sg.H.m).filter (fun j => (1 : ℕ) ≠ 0 ∧ sg.H.IsInside {0} j) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
            sg, G, Multigraph.m, List.length_singleton]
          intro hlt _ hin
          have hj0 : j = 0 := by omega
          subst hj0
          rcases isInside_iff.mp hin with ⟨e, he, _, h2⟩
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he; simp at h2
        rw [hempty, Finset.card_empty, Finset.card_singleton]
      uncolored_inside := fun _ _ h => by omega
      eq_singleton := fun _ => rfl }
  let out : Step2Outcome G 1 st0 inp := .star hstar_ne sg (fun _ => 1) {0} hstar
  have hnomiss : missingEdges out = ∅ := by
    ext j
    simp only [missingEdges, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hj
    have hj0 : j = 0 := by
      have := (Finset.mem_filter.mp hj).1
      simp only [Finset.mem_range, G, Multigraph.m, List.length_singleton] at this
      omega
    subst hj0
    simp [out, Step2Outcome.propCol, liftColor, sg]
  have hne_new : inp.newEdges.Nonempty := ⟨_, (Finset.mem_filter.mp hstar_ne.choose_spec).1⟩
  have hexec : CallExec G 1 1 st0 inp (step4State out) (inp.oldEdges ∪ inp.newEdges) 0 :=
    .step4 hne_new out hnomiss
  refine ⟨finalScan G 1 (step4State out), hG, hc₀, Or.inr ⟨⟨0, Finset.mem_singleton_self 0⟩,
    [0], step4State out, inp.oldEdges ∪ inp.newEdges, 0,
    List.cons_ne_nil _ _, List.nodup_singleton 0, by simp, hexec, finalScan_spec G 1 _⟩⟩

end Arboricity.Add
