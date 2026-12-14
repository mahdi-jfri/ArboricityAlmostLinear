module

public import Arboricity.Add.DivideStep
public import Arboricity.Statement.Main
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 4.6 (Parts 1–4): Per-call sizes, child edge bounds, depth, and block updates

This file proves the structural size and counting lemmas of **Lemma 4.6**
(Section 4.4) for the recursive procedure of Section 4:

1. **Per-call sizes** (`step2_graph_size_bounds`, `step3_X_card_bounds`, `step3_X_card_le_linear`):
   if Step 2 builds `H` from `s = |oldEdges| + |newEdges|` edges, then `H.m ≤ s`, `H.m ≤ G.m`,
   `H.n ≤ 1 + 2s`, and `|X| ≤ H.n + |U|`; if `H` is not built, then `|X| = |U|`.
2. **Children of a dividing call** (`|U| ≥ 2`, `|X| ≤ t|U|`): `firstHalf U` and `secondHalf U`
   satisfy `⌈log₂ |U_i|⌉ ≤ ⌈log₂ |U|⌉ - 1` (`halves_clog_lt`), their new edges are disjoint
   subsets of the parent's new edges (`step6_children_newEdges_disjoint`), and each child receives
   at most `k(|X| - 1) ≤ kt|U|` old edges (`step6Child1_oldEdges_card_le`,
   `step6Child2_oldEdges_card_le`, `step6Child2_oldEdges_card_le_of_post`).
3. **Depth** (`ceil_ceil_div_two`, `ceilDivPow2`, `depth_halving_step`, `depth_at_clog_le_one`):
   `⌈⌈x⌉/2⌉ = ⌈x/2⌉`, so every call at depth `d` has `|U| ≤ ⌈|D|/2^d⌉`, and there are at most
   `⌈log₂ n⌉ + 1` depths.
4. **Block-name updates** (`updatedVerts`, `IsLargestBlock`, `exists_largestBlock`,
   `MergeTraceStep`, `MergeTrace`, `block_updates_bound`): merging into a largest block at least
   doubles the block size of every updated vertex, so each vertex is updated at most `⌊log₂ n⌋`
   times and all updates total at most `n ⌊log₂ n⌋ ≤ n lg n`.
-/

@[expose] public section

namespace Arboricity.Add

open Multigraph

/-! ## 1. Per-call size bounds -/

/-- If Step 2 builds `H` (`sg : Step2Graph G st inp`), then `H.m ≤ s`, `H.m ≤ G.m`, and
`H.n ≤ 1 + 2s`, where `s = |oldEdges| + |newEdges|`. -/
theorem step2_graph_size_bounds {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (sg : Step2Graph G st inp) :
    let s := inp.oldEdges.card + inp.newEdges.card
    sg.H.m ≤ s ∧ sg.H.m ≤ G.m ∧ sg.H.n ≤ 1 + 2 * s := by
  have hm_sum : sg.H.m ≤ inp.oldEdges.card + inp.newEdges.card := sg.m_le_sum
  have hm_G : sg.H.m ≤ G.m := sg.m_le_G hpre
  have hn : sg.H.n ≤ 1 + 2 * sg.H.m := sg.n_le
  exact ⟨hm_sum, hm_G, by omega⟩

/-- Bound on `|X|` in Step 3: if Step 2 builds `H`, then `|X| ≤ |V(H)| + |U|` (in fact
`|X| ≤ |V(H)| - 1 + |U|`); if `H` is not built, then `|X| = |U|`. -/
theorem step3_X_card_bounds {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) :
    match out with
    | .noStar _ => out.X.card = inp.U.length
    | .star _ sg _ _ _ => out.X.card ≤ sg.H.n + inp.U.length := by
  cases out with
  | noStar _ =>
    simpa [Step2Outcome.X] using hpre.U_toFinset_card
  | star _ sg _ S hstar =>
    dsimp only [Step2Outcome.X]
    have h1 : ((S.erase sg.r).image sg.toBlock).card ≤ (S.erase sg.r).card :=
      Finset.card_image_le
    have h2 : (S.erase sg.r).card ≤ S.card := Finset.card_erase_le
    have h3 : S.card ≤ sg.H.n :=
      (Finset.card_le_card hstar.subset).trans (by simp)
    calc ((S.erase sg.r).image sg.toBlock ∪ inp.U.toFinset).card
        ≤ ((S.erase sg.r).image sg.toBlock).card + inp.U.toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ sg.H.n + inp.U.length := by
          rw [hpre.U_toFinset_card]; omega

/-- Combined per-call bound `|X| ≤ 1 + 2s + |U|` for any `Step2Outcome` (whether or not `H` is
built). -/
theorem step3_X_card_le_linear {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp) :
    out.X.card ≤ 1 + 2 * (inp.oldEdges.card + inp.newEdges.card) + inp.U.length := by
  have hX := step3_X_card_bounds hpre out
  cases out with
  | noStar _ => dsimp only at hX; omega
  | star _ sg _ _ _ =>
    dsimp only at hX
    have hsz := step2_graph_size_bounds hpre sg
    omega

/-! ## 2. Children of a dividing call -/

/-- The lengths of the two halves sum to `|U|`. -/
theorem firstHalf_add_secondHalf_length (U : List ℕ) :
    (firstHalf U).length + (secondHalf U).length = U.length := by
  rw [firstHalf_length, secondHalf_length]; omega

/-- When `|U| ≥ 2`, both halves are nonempty and strictly smaller than `|U|`, and their ceiling
logarithms drop by at least `1`. -/
theorem halves_clog_lt {U : List ℕ} (hU : 2 ≤ U.length) :
    1 ≤ (firstHalf U).length ∧ 1 ≤ (secondHalf U).length ∧
    Nat.clog 2 (firstHalf U).length + 1 ≤ Nat.clog 2 U.length ∧
    Nat.clog 2 (secondHalf U).length + 1 ≤ Nat.clog 2 U.length := by
  rw [firstHalf_length, secondHalf_length]
  have hclog_pos : 1 ≤ Nat.clog 2 U.length := by
    by_contra h0
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) U.length
    have hc0 : Nat.clog 2 U.length = 0 := by omega
    rw [hc0] at hpow; omega
  have hpow : U.length ≤ 2 ^ Nat.clog 2 U.length := Nat.le_pow_clog (by norm_num) U.length
  have hsplit : 2 ^ Nat.clog 2 U.length = 2 * 2 ^ (Nat.clog 2 U.length - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ']
  have hhalf1 : (U.length + 1) / 2 ≤ 2 ^ (Nat.clog 2 U.length - 1) := by omega
  have hhalf2 : U.length / 2 ≤ 2 ^ (Nat.clog 2 U.length - 1) := by omega
  have hc1 : Nat.clog 2 ((U.length + 1) / 2) ≤ Nat.clog 2 U.length - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhalf1
  have hc2 : Nat.clog 2 (U.length / 2) ≤ Nat.clog 2 U.length - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhalf2
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The new edges of the two recursive children are disjoint subsets of `inp.newEdges`. -/
theorem step6_children_newEdges_disjoint (G : Multigraph) (st st₁ : State) (inp : CallInput)
    (X ret₁ : Finset ℕ) :
    let c1 := step6Child1Input G st inp X
    let c2 := step6Child2Input G st st₁ inp X ret₁
    c1.newEdges ⊆ inp.newEdges ∧
    c2.newEdges ⊆ inp.newEdges ∧
    Disjoint c1.newEdges c2.newEdges ∧
    c1.newEdges.card + c2.newEdges.card ≤ inp.newEdges.card := by
  dsimp only [step6Child1Input, step6Child2Input]
  have hsub1 : (inp.newEdges.filter fun j =>
      edgeInsideBlocks G st.blk X j ∧ ¬ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j) ⊆
      inp.newEdges := Finset.filter_subset _ _
  have hsub2 : (inp.newEdges.filter fun j =>
      edgeInsideBlocks G st.blk X j ∧ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j) ⊆
      inp.newEdges := Finset.filter_subset _ _
  have hdisj : Disjoint
      (inp.newEdges.filter fun j =>
        edgeInsideBlocks G st.blk X j ∧ ¬ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j)
      (inp.newEdges.filter fun j =>
        edgeInsideBlocks G st.blk X j ∧ edgeMeetsBlocks G st.blk (secondHalf inp.U).toFinset j) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_filter.mp hj1).2.2 (Finset.mem_filter.mp hj2).2.2
  refine ⟨hsub1, hsub2, hdisj, ?_⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- General forest edge-count bound on blocks: any edge set `E` partitioned into `k` forests in
`G.mapVerts blk` whose edges join distinct blocks inside `B` has at most `k * (B.card - 1)` edges. -/
theorem card_edges_le_of_k_forests_on_blocks {G : Multigraph} (hG : G.IsValid)
    {blk col : ℕ → ℕ} {B E : Finset ℕ} {k : ℕ}
    (hE_lt : ∀ j ∈ E, j < G.m)
    (hE_col : ∀ j ∈ E, 1 ≤ col j ∧ col j ≤ k)
    (hE_in : ∀ j ∈ E, edgeInsideBlocks G blk B j)
    (hE_bet : ∀ j ∈ E, edgeBetweenBlocks G blk j)
    (hE_forest : ∀ i, 1 ≤ i → i ≤ k → (G.mapVerts blk).IsForest {j | j ∈ E ∧ col j = i}) :
    E.card ≤ k * (B.card - 1) := by
  by_cases hB : B.Nonempty
  · let eList := E.toList
    have heList_nd : eList.Nodup := Finset.nodup_toList E
    have heList_lt : ∀ j ∈ eList, j < (G.mapVerts blk).m := fun j hj => by
      rw [mapVerts_m]; exact hE_lt j (Finset.mem_toList.mp hj)
    let H := (G.mapVerts blk).keepEdges eList
    have hHm : H.m = eList.length := keepEdges_m heList_lt
    have hH_valid : H.IsValid := by
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
      have hi : idx < eList.length := hHm ▸ hidx
      have hget := keepEdges_getElem? heList_lt hi
      rw [List.getElem?_eq_getElem hidx, mapVerts_getElem?] at hget
      have hjE : eList[idx] ∈ E := Finset.mem_toList.mp (List.getElem_mem hi)
      have hjm := hE_lt _ hjE
      rw [List.getElem?_eq_getElem hjm, Option.map_some] at hget
      have hpeq := Option.some.inj hget
      have hval := hG _ (List.getElem_mem hjm)
      rcases edgeBetweenBlocks_iff.mp (hE_bet _ hjE) with ⟨e', he', hne⟩
      rw [List.getElem?_eq_getElem hjm] at he'
      cases he'
      rw [hpeq]
      exact ⟨mapVerts_apply_lt G blk hval.1, mapVerts_apply_lt G blk hval.2.1, hne⟩
    let cH : ℕ → ℕ := fun idx => col (eList[idx]?.getD G.m)
    have hcH_part : H.IsPartialColoring k cH := by
      refine ⟨fun idx hidx => ?_, fun i hi1 hik => ?_⟩
      · have hi : idx < eList.length := hHm ▸ hidx
        simp only [cH, List.getElem?_eq_getElem hi, Option.getD_some]
        exact (hE_col _ (Finset.mem_toList.mp (List.getElem_mem hi))).2
      · rw [isForest_keepEdges_iff heList_lt heList_nd]
        refine (hE_forest i hi1 hik).mono ?_
        rintro j ⟨idx, hi, hci, rfl⟩
        simp only [Set.mem_ofPred_eq, cH, List.getElem?_eq_getElem hi, Option.getD_some] at hci
        exact ⟨Finset.mem_toList.mp (List.getElem_mem hi), hci⟩
    have hcard_eq : E.card = H.coloredInside cH B := by
      rw [← Finset.length_toList E]
      change eList.length = ((Finset.range H.m).filter fun idx => cH idx ≠ 0 ∧ H.IsInside B idx).card
      have hfilt : (Finset.range H.m).filter (fun idx => cH idx ≠ 0 ∧ H.IsInside B idx) =
          Finset.range H.m := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hidx
        have hi : idx < eList.length := hHm ▸ hidx
        have hjE : eList[idx] ∈ E := Finset.mem_toList.mp (List.getElem_mem hi)
        have hcol1 := (hE_col _ hjE).1
        refine ⟨by simp only [cH, List.getElem?_eq_getElem hi, Option.getD_some]; omega, ?_⟩
        rw [isInside_iff]
        have hget := keepEdges_getElem? heList_lt hi
        rcases edgeInsideBlocks_iff.mp (hE_in _ hjE) with ⟨e, he, h1, h2⟩
        rw [mapVerts_getElem?, he, Option.map_some] at hget
        exact ⟨(blk e.1, blk e.2), hget, h1, h2⟩
      rw [hfilt, Finset.card_range, hHm]
    rw [hcard_eq]
    exact coloredInside_le hH_valid hcH_part hB
  · have hB_emp : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    have hE_emp : E = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      rcases edgeInsideBlocks_iff.mp (hE_in j hj) with ⟨_, _, h1, _⟩
      rw [hB_emp] at h1
      exact Finset.notMem_empty _ h1
    simp [hE_emp]

/-- **Lemma 4.6 (first child's old edges)**: in a dividing call (`|U| ≥ 2`, `|X| ≤ t|U|`), the
first child gets at most `k(|X| - 1) ≤ kt|U|` old edges. -/
theorem step6Child1_oldEdges_card_le {G : Multigraph} (hG : G.IsValid) {k t : ℕ}
    {st : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hX_le : out.X.card ≤ t * inp.U.length) :
    let c1 := step6Child1Input G st inp out.X
    c1.oldEdges.card ≤ k * (out.X.card - 1) ∧ c1.oldEdges.card ≤ k * t * inp.U.length := by
  dsimp only [step6Child1Input]
  set E1 := inp.oldEdges.filter fun j => edgeInsideBlocks G st.blk (out.X \ inp.U.toFinset) j
  have hle_blocks : E1.card ≤ k * ((out.X \ inp.U.toFinset).card - 1) := by
    refine card_edges_le_of_k_forests_on_blocks hG (blk := st.blk) (col := st.col)
      (fun j hj => hpre.oldEdges_lt_m j (Finset.mem_filter.mp hj).1)
      (fun j hj => hpre.oldEdges_colored j (Finset.mem_filter.mp hj).1)
      (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun j hj => hpre.oldEdges_between j (Finset.mem_filter.mp hj).1) ?_
    intro i hi1 hik
    refine (hpre.oldEdges_forest i hi1 hik).mono ?_
    intro j hj
    exact ⟨(Finset.mem_filter.mp hj.1).1, hj.2⟩
  have hU_sub : inp.U.toFinset ⊆ out.X := out.U_sub_X
  have hU_pos : 1 ≤ inp.U.toFinset.card := by
    rw [hpre.U_toFinset_card]; exact hpre.U_length_pos
  have hcard_lt : (out.X \ inp.U.toFinset).card ≤ out.X.card - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hU_sub
    omega
  have h1 : E1.card ≤ k * (out.X.card - 1) :=
    le_trans hle_blocks (Nat.mul_le_mul_left k (by omega))
  refine ⟨h1, ?_⟩
  calc E1.card ≤ k * (out.X.card - 1) := h1
    _ ≤ k * out.X.card := Nat.mul_le_mul_left k (Nat.sub_le _ _)
    _ ≤ k * (t * inp.U.length) := Nat.mul_le_mul_left k hX_le
    _ = k * t * inp.U.length := by ring

/-- Under `Refines G st.blk st₁.blk`, the resulting blocks of the first child number at most
`|X| - 1` (because `secondHalf U` is nonempty and disjoint from `c1.activeBlocks ⊆ X`, and merging
cannot increase block count). -/
theorem step6Child1_resultingBlocks_card_le {G : Multigraph} {k : ℕ}
    {st st₁ : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hU2 : 2 ≤ inp.U.length) (href : Refines G st.blk st₁.blk) :
    (resultingBlocks G st st₁ (step6Child1Input G st inp out.X)).card ≤ out.X.card - 1 := by
  let c1 := step6Child1Input G st inp out.X
  have hact_sub : c1.activeBlocks ⊆ out.X := by
    intro b hb
    rcases Finset.mem_union.mp hb with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · exact out.U_sub_X (List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.mem_toFinset.mp h2)))
  -- Pick any vertex `u₂ ∈ secondHalf inp.U`; it lies in `out.X \ c1.activeBlocks`.
  have h2_pos : 0 < (secondHalf inp.U).length := by rw [secondHalf_length]; omega
  let u₂ := (secondHalf inp.U)[0]'h2_pos
  have hu₂_mem2 : u₂ ∈ secondHalf inp.U := List.getElem_mem h2_pos
  have hu₂_memU : u₂ ∈ inp.U := secondHalf_subset hu₂_mem2
  have hu₂_not1 : u₂ ∉ firstHalf inp.U := fun h1 =>
    Finset.disjoint_left.mp (firstHalf_disj_secondHalf hpre.U_nodup)
      (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr hu₂_mem2)
  have hu₂_inX : u₂ ∈ out.X := out.U_sub_X (List.mem_toFinset.mpr hu₂_memU)
  have hu₂_notAct : u₂ ∉ c1.activeBlocks := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (List.mem_toFinset.mpr hu₂_memU)
    · exact hu₂_not1 (List.mem_toFinset.mp h2)
  have hact_lt : c1.activeBlocks.card ≤ out.X.card - 1 := by
    have hsub_erase : c1.activeBlocks ⊆ out.X.erase u₂ :=
      Finset.subset_iff.mpr fun b hb =>
        Finset.mem_erase.mpr ⟨fun heq => hu₂_notAct (heq ▸ hb), hact_sub hb⟩
    calc c1.activeBlocks.card ≤ (out.X.erase u₂).card := Finset.card_le_card hsub_erase
      _ = out.X.card - 1 := Finset.card_erase_of_mem hu₂_inX
  -- Because `st₁.blk` refines `st.blk`, `st₁.blk` is constant on each old block `b ∈ c1.activeBlocks`.
  classical
  let rep : ℕ → ℕ := fun b =>
    if h : (st.blockVerts G b).Nonempty then h.choose else 0
  have hres_sub : resultingBlocks G st st₁ c1 ⊆ c1.activeBlocks.image (fun b => st₁.blk (rep b)) := by
    intro b' hb'
    rcases Finset.mem_image.mp hb' with ⟨v, hv, rfl⟩
    have ⟨hvlt, hvb⟩ := State.mem_regionVerts_iff.mp hv
    refine Finset.mem_image.mpr ⟨st.blk v, hvb, ?_⟩
    have hne : (st.blockVerts G (st.blk v)).Nonempty :=
      ⟨v, State.mem_blockVerts_iff.mpr ⟨hvlt, rfl⟩⟩
    have hrep_mem : rep (st.blk v) ∈ st.blockVerts G (st.blk v) := by
      simp only [rep, hne, ↓reduceDIte]; exact hne.choose_spec
    have ⟨hreplt, hrepblk⟩ := State.mem_blockVerts_iff.mp hrep_mem
    exact href (rep (st.blk v)) hreplt v hvlt hrepblk
  calc (resultingBlocks G st st₁ c1).card
      ≤ (c1.activeBlocks.image (fun b => st₁.blk (rep b))).card := Finset.card_le_card hres_sub
    _ ≤ c1.activeBlocks.card := Finset.card_image_le
    _ ≤ out.X.card - 1 := hact_lt

/-- **Lemma 4.6 (second child's old edges)**: in a dividing call (`|U| ≥ 2`, `|X| ≤ t|U|`), the
first child's returned edges `ret₁` (taken directly with their forest and incidence conditions,
using `IsForest` rather than a bundled `Prop`) number at most `k(|X| - 1) ≤ kt|U|`. -/
theorem step6Child2_oldEdges_card_le {G : Multigraph} (hG : G.IsValid) {k t : ℕ}
    {st st₁ : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hU2 : 2 ≤ inp.U.length) (hX_le : out.X.card ≤ t * inp.U.length)
    (href : Refines G st.blk st₁.blk) {ret₁ : Finset ℕ}
    (hret_lt : ∀ j ∈ ret₁, j < G.m)
    (hret_col : ∀ j ∈ ret₁, 1 ≤ st₁.col j ∧ st₁.col j ≤ k)
    (hret_in : ∀ j ∈ ret₁, edgeInsideBlocks G st₁.blk
      (resultingBlocks G st st₁ (step6Child1Input G st inp out.X)) j)
    (hret_bet : ∀ j ∈ ret₁, edgeBetweenBlocks G st₁.blk j)
    (hret_forest : ∀ i, 1 ≤ i → i ≤ k →
      (G.mapVerts st₁.blk).IsForest {j | j ∈ ret₁ ∧ st₁.col j = i}) :
    let c2 := step6Child2Input G st st₁ inp out.X ret₁
    c2.oldEdges.card ≤ k * (out.X.card - 1) ∧ c2.oldEdges.card ≤ k * t * inp.U.length := by
  dsimp only [step6Child2Input]
  have hle_res := card_edges_le_of_k_forests_on_blocks hG hret_lt hret_col hret_in hret_bet hret_forest
  have hres_le := step6Child1_resultingBlocks_card_le hpre out hU2 href
  have h1 : ret₁.card ≤ k * (out.X.card - 1) :=
    le_trans hle_res (Nat.mul_le_mul_left k (by omega))
  refine ⟨h1, ?_⟩
  calc ret₁.card ≤ k * (out.X.card - 1) := h1
    _ ≤ k * out.X.card := Nat.mul_le_mul_left k (Nat.sub_le _ _)
    _ ≤ k * (t * inp.U.length) := Nat.mul_le_mul_left k hX_le
    _ = k * t * inp.U.length := by ring

/-- Corollary of `step6Child2_oldEdges_card_le` directly from `CallPost` of the first child. -/
theorem step6Child2_oldEdges_card_le_of_post {G : Multigraph} (hG : G.IsValid) {k t : ℕ}
    {st st₁ : State} {inp : CallInput} (hpre : CallPre G k st inp) (out : Step2Outcome G k st inp)
    (hU2 : 2 ≤ inp.U.length) (hX_le : out.X.card ≤ t * inp.U.length)
    {ret₁ : Finset ℕ} {unfilled₁ : ℕ}
    (hpost₁ : CallPost G k t (step6PreState out) (step6Child1Input G st inp out.X) st₁ ret₁ unfilled₁) :
    let c2 := step6Child2Input G st st₁ inp out.X ret₁
    c2.oldEdges.card ≤ k * (out.X.card - 1) ∧ c2.oldEdges.card ≤ k * t * inp.U.length :=
  step6Child2_oldEdges_card_le hG hpre out hU2 hX_le hpost₁.refines
    hpost₁.ret_lt_m hpost₁.ret_colored hpost₁.ret_inside hpost₁.ret_between hpost₁.ret_forest

/-! ## 3. Depth bounds -/

/-- The real ceiling identity `⌈⌈x⌉ / 2⌉ = ⌈x / 2⌉` (the proof of Lemma 4.6). -/
theorem ceil_ceil_div_two (x : ℝ) : ⌈((⌈x⌉ : ℝ) / 2)⌉ = ⌈x / 2⌉ := by
  have hiff : ∀ z : ℤ, ⌈((⌈x⌉ : ℝ) / 2)⌉ ≤ z ↔ ⌈x / 2⌉ ≤ z := by
    intro z
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hmul : (z : ℝ) * 2 = ((2 * z : ℤ) : ℝ) := by push_cast; ring
    rw [hmul, Int.cast_le, Int.ceil_le]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Natural-number ceiling division `⌈a / 2^d⌉ = (a + 2^d - 1) / 2^d`. -/
def ceilDivPow2 (a d : ℕ) : ℕ :=
  (a + 2 ^ d - 1) / 2 ^ d

theorem ceilDivPow2_zero (a : ℕ) : ceilDivPow2 a 0 = a := by
  unfold ceilDivPow2; simp

/-- Halving identity for natural ceiling division: `⌈⌈a / 2^d⌉ / 2⌉ = ⌈a / 2^(d + 1)⌉`. -/
theorem ceilDivPow2_succ (a d : ℕ) : (ceilDivPow2 a d + 1) / 2 = ceilDivPow2 a (d + 1) := by
  unfold ceilDivPow2
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hiff : ∀ z : ℕ, ((a + 2 ^ d - 1) / 2 ^ d + 1) / 2 ≤ z ↔
      (a + 2 ^ (d + 1) - 1) / 2 ^ (d + 1) ≤ z := by
    intro z
    have h1 : ((a + 2 ^ d - 1) / 2 ^ d + 1) / 2 ≤ z ↔ (a + 2 ^ d - 1) / 2 ^ d ≤ 2 * z := by omega
    have h2 : (a + 2 ^ d - 1) / 2 ^ d ≤ 2 * z ↔ a ≤ 2 * z * 2 ^ d := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 ^ d), Nat.mul_comm (2 ^ d)]
      omega
    have h3 : (a + 2 ^ (d + 1) - 1) / 2 ^ (d + 1) ≤ z ↔ a ≤ z * 2 ^ (d + 1) := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity : 0 < 2 ^ (d + 1)), Nat.mul_comm (2 ^ (d + 1))]
      have hpow2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by norm_num)
      omega
    have heq : 2 * z * 2 ^ d = z * 2 ^ (d + 1) := by ring
    rw [h1, h2, h3, heq]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- If a call at depth `d` has `|U| ≤ ⌈|D|/2^d⌉`, then both halves at depth `d + 1` have size at
most `⌈|D|/2^(d + 1)⌉`. -/
theorem depth_halving_step {D_card d u u' : ℕ}
    (hu : u ≤ ceilDivPow2 D_card d) (hu' : u' ≤ (u + 1) / 2) :
    u' ≤ ceilDivPow2 D_card (d + 1) := by
  calc u' ≤ (u + 1) / 2 := hu'
    _ ≤ (ceilDivPow2 D_card d + 1) / 2 := Nat.div_le_div_right (by omega)
    _ = ceilDivPow2 D_card (d + 1) := ceilDivPow2_succ D_card d

/-- At depth `d = ⌈log₂ n⌉` (with `|D| ≤ n`), `⌈|D|/2^d⌉ ≤ 1`, so no call at depth `⌈log₂ n⌉`
can divide (`|U| ≥ 2` is impossible). Thus every call has depth `≤ ⌈log₂ n⌉`, giving at most
`⌈log₂ n⌉ + 1` depths. -/
theorem depth_at_clog_le_one {D_card n : ℕ} (hDn : D_card ≤ n) :
    ceilDivPow2 D_card (Nat.clog 2 n) ≤ 1 := by
  unfold ceilDivPow2
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hpos : 0 < 2 ^ Nat.clog 2 n := by positivity
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  omega

/-! ## 4. Block-name updates (small-to-large merging) -/

/-- The vertices whose block name changes when `X` is merged into representative block `rep`. -/
def updatedVerts (G : Multigraph) (st : State) (X : Finset ℕ) (rep : ℕ) : Finset ℕ :=
  (Finset.range G.n).filter fun v => st.blk v ∈ X ∧ st.blk v ≠ rep

/-- `rep` is a largest block in `X` under state `st`. -/
def IsLargestBlock (G : Multigraph) (st : State) (X : Finset ℕ) (rep : ℕ) : Prop :=
  rep ∈ X ∧ ∀ b ∈ X, (st.blockVerts G b).card ≤ (st.blockVerts G rep).card

/-- Every nonempty finite set `X` of blocks has a largest block `rep ∈ X`. -/
theorem exists_largestBlock (G : Multigraph) (st : State) {X : Finset ℕ} (hX : X.Nonempty) :
    ∃ rep, IsLargestBlock G st X rep := by
  rcases X.exists_max_image (fun b => (st.blockVerts G b).card) hX with ⟨rep, hrep, hmax⟩
  exact ⟨rep, hrep, hmax⟩

/-- One step of a block-partition trace: either `blk` is unchanged, or a set `X` of blocks is
merged into a largest block `rep ∈ X`. -/
inductive MergeTraceStep (G : Multigraph) (st st' : State) : Finset ℕ → Prop
  | unchanged : st'.blk = st.blk → MergeTraceStep G st st' ∅
  | merge {X : Finset ℕ} {rep : ℕ} :
      IsLargestBlock G st X rep →
      st'.blk = (fun v => if st.blk v ∈ X then rep else st.blk v) →
      MergeTraceStep G st st' (updatedVerts G st X rep)

/-- When merging `X` into a largest block `rep ∈ X`, every vertex's block size is nondecreasing,
and every updated vertex's block size at least doubles. -/
theorem mergeTraceStep_blockVerts_card {G : Multigraph} {st st' : State} {upd : Finset ℕ}
    (hstep : MergeTraceStep G st st' upd) (v : ℕ) :
    (st.blockVerts G (st.blk v)).card ≤ (st'.blockVerts G (st'.blk v)).card ∧
    (v ∈ upd → 2 * (st.blockVerts G (st.blk v)).card ≤ (st'.blockVerts G (st'.blk v)).card) := by
  cases hstep with
  | unchanged hblk =>
    have heq : st'.blockVerts G (st'.blk v) = st.blockVerts G (st.blk v) := by
      ext u; simp [State.mem_blockVerts_iff, hblk]
    rw [heq]
    exact ⟨le_rfl, fun h => absurd h (Finset.notMem_empty v)⟩
  | @merge X rep hlarg hblk =>
    have hsub : st.blockVerts G (st.blk v) ⊆ st'.blockVerts G (st'.blk v) := by
      intro u hu
      have ⟨hult, hublk⟩ := State.mem_blockVerts_iff.mp hu
      rw [State.mem_blockVerts_iff]
      refine ⟨hult, ?_⟩
      rw [hblk]; dsimp only
      rw [hublk]
    refine ⟨Finset.card_le_card hsub, fun hv_upd => ?_⟩
    have ⟨_, hX, hne⟩ := Finset.mem_filter.mp hv_upd
    have hsub_rep : st.blockVerts G rep ⊆ st'.blockVerts G (st'.blk v) := by
      intro u hu
      have ⟨hult, hublk⟩ := State.mem_blockVerts_iff.mp hu
      rw [State.mem_blockVerts_iff]
      refine ⟨hult, ?_⟩
      rw [hblk]; dsimp only
      simp [hublk, hlarg.1, hX]
    have hdisj : Disjoint (st.blockVerts G (st.blk v)) (st.blockVerts G rep) :=
      State.blockVerts_disjoint hne
    have hunion : st.blockVerts G (st.blk v) ∪ st.blockVerts G rep ⊆
        st'.blockVerts G (st'.blk v) := Finset.union_subset hsub hsub_rep
    have hle_rep := hlarg.2 (st.blk v) hX
    calc 2 * (st.blockVerts G (st.blk v)).card
        = (st.blockVerts G (st.blk v)).card + (st.blockVerts G (st.blk v)).card := by ring
      _ ≤ (st.blockVerts G (st.blk v)).card + (st.blockVerts G rep).card :=
          Nat.add_le_add_left hle_rep _
      _ = (st.blockVerts G (st.blk v) ∪ st.blockVerts G rep).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (st'.blockVerts G (st'.blk v)).card := Finset.card_le_card hunion

/-- Multi-step sequence of block-merge transitions recording the list of updated-vertex sets. -/
inductive MergeTrace (G : Multigraph) : State → State → List (Finset ℕ) → Prop
  | unchanged {st₁ st₂ : State} : st₂.blk = st₁.blk → MergeTrace G st₁ st₂ []
  | cons {st₁ st₂ st₃ : State} {upd : Finset ℕ} {upds : List (Finset ℕ)} :
      MergeTraceStep G st₁ st₂ upd →
      MergeTrace G st₂ st₃ upds →
      MergeTrace G st₁ st₃ (upd :: upds)

theorem MergeTrace.of_blk_eq_left {G : Multigraph} {st₀ st₁ st₂ : State} {upds : List (Finset ℕ)}
    (hblk : st₁.blk = st₀.blk) (htr : MergeTrace G st₁ st₂ upds) :
    MergeTrace G st₀ st₂ upds := by
  cases htr with
  | unchanged h => exact .unchanged (h.trans hblk)
  | cons hstep hrest =>
    refine .cons ?_ hrest
    cases hstep with
    | unchanged h => exact .unchanged (h.trans hblk)
    | @merge X rep hlarg h =>
      have hbv : ∀ b, st₀.blockVerts G b = st₁.blockVerts G b := fun b => by
        ext v; simp [State.mem_blockVerts_iff, hblk]
      have hupd : updatedVerts G st₁ X rep = updatedVerts G st₀ X rep := by
        ext v; simp [updatedVerts, hblk]
      rw [hupd]
      exact .merge ⟨hlarg.1, fun b hb => by rw [hbv, hbv]; exact hlarg.2 b hb⟩ (by rw [← hblk]; exact h)

theorem MergeTrace.append {G : Multigraph} {st₁ st₂ st₃ : State} {u₁ u₂ : List (Finset ℕ)}
    (h1 : MergeTrace G st₁ st₂ u₁) (h2 : MergeTrace G st₂ st₃ u₂) :
    MergeTrace G st₁ st₃ (u₁ ++ u₂) := by
  induction h1 with
  | unchanged hblk => exact h2.of_blk_eq_left hblk
  | cons hstep _ ih => exact .cons hstep (ih h2)

private theorem mergeTrace_pow_mul_le {G : Multigraph} {st₁ st₂ : State}
    {upds : List (Finset ℕ)} (htr : MergeTrace G st₁ st₂ upds) (v : ℕ) :
    2 ^ (upds.countP fun S => decide (v ∈ S)) * (st₁.blockVerts G (st₁.blk v)).card ≤
      (st₂.blockVerts G (st₂.blk v)).card := by
  induction htr with
  | @unchanged st₁' st₂' hblk =>
    have heq : st₂'.blockVerts G (st₂'.blk v) = st₁'.blockVerts G (st₁'.blk v) := by
      ext u; simp [State.mem_blockVerts_iff, hblk]
    simp [heq]
  | @cons st₁ st₂ st₃ upd rest hstep _ ih =>
    have ⟨hmono, hdouble⟩ := mergeTraceStep_blockVerts_card hstep v
    simp only [List.countP_cons]
    by_cases hvm : v ∈ upd
    · simp only [hvm, decide_true, ↓reduceIte]
      calc 2 ^ (rest.countP (fun S => decide (v ∈ S)) + 1) * (st₁.blockVerts G (st₁.blk v)).card
          = 2 ^ (rest.countP fun S => decide (v ∈ S)) *
              (2 * (st₁.blockVerts G (st₁.blk v)).card) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (rest.countP fun S => decide (v ∈ S)) *
              (st₂.blockVerts G (st₂.blk v)).card := Nat.mul_le_mul_left _ (hdouble hvm)
        _ ≤ (st₃.blockVerts G (st₃.blk v)).card := ih
    · simp only [hvm, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact le_trans (Nat.mul_le_mul_left _ hmono) ih

private theorem mergeTrace_updated_subset_range {G : Multigraph} {st₁ st₂ : State}
    {upds : List (Finset ℕ)} (htr : MergeTrace G st₁ st₂ upds) :
    ∀ S ∈ upds, S ⊆ Finset.range G.n := by
  induction htr with
  | unchanged _ => intro S hS; cases hS
  | @cons st₁ st₂ st₃ upd rest hstep _ ih =>
    intro S hS
    rcases List.mem_cons.mp hS with rfl | hrest
    · cases hstep with
      | unchanged _ => exact Finset.empty_subset _
      | merge _ _ => exact Finset.filter_subset _ _
    · exact ih S hrest

/-- **Lemma 4.6 (block-name updates)**: in any sequence of largest-block merges, each vertex
`v < G.n` is updated at most `⌊log₂ n⌋` times, and all block-name updates across the entire run
total at most `n ⌊log₂ n⌋ ≤ n lg n`. -/
theorem block_updates_bound {G : Multigraph} {st₁ st₂ : State} {upds : List (Finset ℕ)}
    (htr : MergeTrace G st₁ st₂ upds) :
    (∀ v < G.n, upds.countP (fun S => decide (v ∈ S)) ≤ Nat.log 2 G.n) ∧
    (upds.map Finset.card).sum ≤ G.n * Nat.log 2 G.n ∧
    (upds.map Finset.card).sum ≤ G.n * lg G.n := by
  have hperV : ∀ v < G.n, upds.countP (fun S => decide (v ∈ S)) ≤ Nat.log 2 G.n := by
    intro v hv
    have hpow := mergeTrace_pow_mul_le htr v
    have h1 : 1 ≤ (st₁.blockVerts G (st₁.blk v)).card :=
      Finset.card_pos.mpr ⟨v, State.mem_blockVerts_iff.mpr ⟨hv, rfl⟩⟩
    have hle_n : (st₂.blockVerts G (st₂.blk v)).card ≤ G.n := by
      calc (st₂.blockVerts G (st₂.blk v)).card ≤ (Finset.range G.n).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = G.n := Finset.card_range G.n
    have h2 : 2 ^ (upds.countP fun S => decide (v ∈ S)) ≤ G.n := by
      calc 2 ^ (upds.countP fun S => decide (v ∈ S))
          ≤ 2 ^ (upds.countP fun S => decide (v ∈ S)) * (st₁.blockVerts G (st₁.blk v)).card :=
            Nat.le_mul_of_pos_right _ h1
        _ ≤ (st₂.blockVerts G (st₂.blk v)).card := hpow
        _ ≤ G.n := hle_n
    exact Nat.le_log_of_pow_le (by norm_num) h2
  have hsum_eq : (upds.map Finset.card).sum =
      ∑ v ∈ Finset.range G.n, upds.countP (fun S => decide (v ∈ S)) := by
    have hsub := mergeTrace_updated_subset_range htr
    clear hperV htr
    induction upds with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [Finset.sum_add_distrib, ← ih fun T hT => hsub T (by simp [hT])]
      have hS : S ⊆ Finset.range G.n := hsub S (by simp)
      have hcard : S.card = ∑ v ∈ Finset.range G.n, (if decide (v ∈ S) = true then 1 else 0) := by
        simp only [decide_eq_true_eq]
        rw [← Finset.sum_filter]
        have hf : (Finset.range G.n).filter (fun v => v ∈ S) = S := by
          ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hS h
        rw [hf]; simp
      omega
  have htot : (upds.map Finset.card).sum ≤ G.n * Nat.log 2 G.n := by
    rw [hsum_eq]
    calc ∑ v ∈ Finset.range G.n, upds.countP (fun S => decide (v ∈ S))
        ≤ ∑ _v ∈ Finset.range G.n, Nat.log 2 G.n :=
          Finset.sum_le_sum fun v hv => hperV v (Finset.mem_range.mp hv)
      _ = G.n * Nat.log 2 G.n := by simp
  exact ⟨hperV, htot, le_trans htot (Nat.mul_le_mul_left G.n (le_max_right 1 _))⟩


end Arboricity.Add
