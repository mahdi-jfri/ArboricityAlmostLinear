module

public import Arboricity.Star.Network
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Lemmas 3.2 and 3.3: Optimality of minimum-cost flows and properties of color recovery

This file proves:

* `repeatedColorCost_le`: every choice of tails has repeated-color cost at most `m(m + 1)`.
* **Lemma 3.2** (`lemma_3_2`, Section 3.1): the choice of tails from an
  integral minimum-cost flow minimizes the number of rejected new edges, and among choices with
  that minimum number, minimizes the repeated-color cost.
* **Lemma 3.3** (`lemma_3_3`, Section 3.2): the color recovery rule colors
  every old edge and every accepted new edge with colors in `{1, …, k}`, leaves only rejected
  new edges uncolored, and satisfies parts (1), (2), and (3).
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Lemma 3.2: What an optimal flow minimizes -/

public section

/-- Every choice of tails has repeated-color cost at most `m(m + 1)` (proof of Lemma 3.2). -/
lemma repeatedColorCost_le {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) :
    repeatedColorCost H k r c t ≤ H.m * (H.m + 1) := by
  have hsum_cnt : ∑ v ∈ Finset.range H.n, ∑ j ∈ Finset.Icc 1 k, oldTailCount H r c t v j ≤ H.m := by
    rw [← Finset.sum_product']
    let oldE := (Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e
    have hmaps : ∀ e ∈ oldE, ((t e).getD 0, c e) ∈ Finset.range H.n ×ˢ Finset.Icc 1 k := by
      intro e he
      simp only [oldE, Finset.mem_filter, Finset.mem_range] at he
      rcases Option.isSome_iff_exists.mp (ht.1 e he.1 he.2) with ⟨v, hv⟩
      rw [hv, Option.getD_some]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr
        ⟨color_pos_of_isOldEdge hc ⟨he.1, he.2⟩, color_le_of_isOldEdge hc ⟨he.1, he.2⟩⟩⟩
      rcases isMeeting_singleton_iff.mp (ht.2.1 e he.1 v hv).1 with ⟨_, h1 | h2⟩
      · exact h1 ▸ edgeFst_lt hH he.1
      · exact h2 ▸ edgeSnd_lt hH he.1
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    have heq : ∑ p ∈ Finset.range H.n ×ˢ Finset.Icc 1 k, oldTailCount H r c t p.1 p.2 = oldE.card := by
      rw [hcard]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨v, j⟩
      unfold oldTailCount
      congr 1
      ext e
      simp only [oldE, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨he, hn, hce, hte⟩
        exact ⟨⟨he, hn⟩, by simp [hte], hce⟩
      · rintro ⟨⟨he, hn⟩, hget, hce⟩
        rcases Option.isSome_iff_exists.mp (ht.1 e he hn) with ⟨w, hw⟩
        rw [hw, Option.getD_some] at hget
        exact ⟨he, hn, hce, hget ▸ hw⟩
    rw [heq]
    calc oldE.card ≤ (Finset.range H.m).card := Finset.card_filter_le _ _
      _ = H.m := Finset.card_range H.m
  calc repeatedColorCost H k r c t
      = ∑ v ∈ Finset.range H.n, ∑ j ∈ Finset.Icc 1 k,
          (oldTailCount H r c t v j - 1) * colorCost H r c j v := rfl
    _ ≤ ∑ v ∈ Finset.range H.n, ∑ j ∈ Finset.Icc 1 k,
          oldTailCount H r c t v j * (H.m + 1) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
        exact Nat.mul_le_mul (Nat.sub_le _ 1) (colorCost_le H r c j v)
    _ = (∑ v ∈ Finset.range H.n, ∑ j ∈ Finset.Icc 1 k, oldTailCount H r c t v j) * (H.m + 1) := by
        simp only [Finset.sum_mul]
    _ ≤ H.m * (H.m + 1) := Nat.mul_le_mul_right _ hsum_cnt

/-- **Lemma 3.2** (What an optimal flow minimizes, Section 3.1).
Let `f` be an integral minimum-cost flow of `S` and let `t = tailChoiceOfFlow S f`. Then for every
choice of tails `t'`:
1. `rejectedCount H t ≤ rejectedCount H t'`;
2. if `rejectedCount H t = rejectedCount H t'`, then
   `repeatedColorCost H k r c t ≤ repeatedColorCost H k r c t'`. -/
theorem lemma_3_2 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {f : ℕ → ℕ} (hf : S.net.IsMinCostFlow f)
    {t' : ℕ → Option ℕ} (ht' : IsTailChoice H k r t') :
    rejectedCount H (tailChoiceOfFlow S f) ≤ rejectedCount H t' ∧
      (rejectedCount H (tailChoiceOfFlow S f) = rejectedCount H t' →
        repeatedColorCost H k r c (tailChoiceOfFlow S f) ≤ repeatedColorCost H k r c t') := by
  set t := tailChoiceOfFlow S f
  have h1 := (lemma_3_1_part1 hH hc S hf.1).2
  have h2 := lemma_3_1_part2 hH hc S ht'
  have hopt : S.net.cost (fun i => (f i : ℝ)) ≤ S.net.cost (fun i => (flowOfTailChoice S t' i : ℝ)) :=
    hf.2 _ h2.1
  have htot_real : (totalCost H k r c t : ℝ) ≤ (totalCost H k r c t' : ℝ) := by
    linarith [h1, h2.2, hopt]
  have htot : totalCost H k r c t ≤ totalCost H k r c t' := by exact_mod_cast htot_real
  unfold totalCost at htot
  have hP2 : repeatedColorCost H k r c t' ≤ H.m * (H.m + 1) := repeatedColorCost_le hH hc ht'
  have hlt : H.m * (H.m + 1) < (H.m + 1) ^ 2 := by nlinarith
  have hrej : rejectedCount H t ≤ rejectedCount H t' := by
    by_contra hgt
    have hge : rejectedCount H t' + 1 ≤ rejectedCount H t := by omega
    have hmul : (H.m + 1) ^ 2 * (rejectedCount H t' + 1) ≤ (H.m + 1) ^ 2 * rejectedCount H t :=
      Nat.mul_le_mul_left _ hge
    nlinarith
  refine ⟨hrej, fun heq => ?_⟩
  rw [heq] at htot
  omega

end

/-! ### Helper lemmas for color recovery (Section 3.2) -/

private lemma step1Edge_spec {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {t : ℕ → Option ℕ}
    {v j e : ℕ} (h : step1Edge H r c t v j = some e) :
    e < H.m ∧ ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v := by
  unfold step1Edge at h
  dsimp only at h
  set L := (List.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v
  have hmem : e ∈ L := by
    cases hfind : L.find? (fun x => decide (origTail H r c x = v)) with
    | some e' =>
      rw [hfind] at h
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_of_find?_eq_some hfind
    | none =>
      rw [hfind] at h
      exact List.mem_of_head? h
  simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
  exact hmem

private lemma step1Edge_isSome_iff {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {t : ℕ → Option ℕ}
    (v j : ℕ) :
    (step1Edge H r c t v j).isSome ↔
      ∃ e < H.m, ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨e, he⟩
    exact ⟨e, step1Edge_spec he⟩
  · rintro ⟨e, helt, hnotr, hce, hte⟩
    unfold step1Edge
    dsimp only
    set L := (List.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v
    have hmem : e ∈ L := by
      simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨helt, hnotr, hce, hte⟩
    cases hfind : L.find? (fun x => decide (origTail H r c x = v)) with
    | some e' => rfl
    | none =>
      cases hL : L with
      | nil => rw [hL] at hmem; simp at hmem
      | cons a as => rfl

private lemma step1Edge_eq_of_origTail {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} {v e : ℕ}
    (he : IsOldEdge H r e) (hte : t e = some v) (horig : origTail H r c e = v) :
    step1Edge H r c t v (c e) = some e := by
  unfold step1Edge
  dsimp only
  set L := (List.range H.m).filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e ∧ t x = some v
  have hmem : e ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨he.1, he.2, trivial, hte⟩
  cases hfind : L.find? (fun x => decide (origTail H r c x = v)) with
  | some e' =>
    have hmem' := List.mem_of_find?_eq_some hfind
    have hpred' : origTail H r c e' = v := by simpa using List.find?_some hfind
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem'
    have heq : e' = e :=
      origTail_unique hH hc ⟨hmem'.1, hmem'.2.1⟩ he hmem'.2.2.1 hpred' horig
    rw [heq]
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind e hmem
    simp [horig] at hnone

private lemma mem_step2Edges_iff {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {t : ℕ → Option ℕ}
    {v e : ℕ} :
    e ∈ step2Edges H r c t v ↔
      e < H.m ∧ t e = some v ∧ ¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e) := by
  unfold step2Edges
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma step2Edges_nodup (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v : ℕ) :
    (step2Edges H r c t v).Nodup :=
  List.nodup_range.filter _

private lemma mem_unusedColors_iff {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ} {t : ℕ → Option ℕ}
    {v i : ℕ} :
    i ∈ unusedColors H k r c t v ↔ 1 ≤ i ∧ i ≤ k ∧ i ∉ usedColorsStep1 H k r c t v := by
  unfold unusedColors
  simp only [List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩; exact ⟨by omega, by omega, hnot⟩
  · rintro ⟨h1, hk, hnot⟩; exact ⟨⟨i - 1, by omega, by omega⟩, hnot⟩

private lemma unusedColors_nodup (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ) (t : ℕ → Option ℕ) (v : ℕ) :
    (unusedColors H k r c t v).Nodup :=
  (List.nodup_range' (s := 1) (n := k)).filter _

private lemma step2Edges_length_le_unusedColors {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) (v : ℕ) :
    (step2Edges H r c t v).length ≤ (unusedColors H k r c t v).length := by
  let S1 := (Finset.range H.m).filter fun e =>
    t e = some v ∧ ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e
  let S2 := (Finset.range H.m).filter fun e =>
    t e = some v ∧ ¬ (¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e)
  let Out := (Finset.range H.m).filter fun e => t e = some v
  have hS1_eq_used : S1.card = (usedColorsStep1 H k r c t v).card := by
    refine Finset.card_bij (fun e _ => c e) ?_ ?_ ?_
    · intro e he
      simp only [S1, Finset.mem_filter, Finset.mem_range] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨color_pos_of_isOldEdge hc ⟨he.1, he.2.2.1⟩, color_le_of_isOldEdge hc ⟨he.1, he.2.2.1⟩⟩, ?_⟩
      rw [he.2.2.2]; rfl
    · intro e₁ he₁ e₂ he₂ hcol
      simp only [S1, Finset.mem_filter, Finset.mem_range] at he₁ he₂
      have h1 := he₁.2.2.2
      rw [hcol, he₂.2.2.2] at h1
      exact (Option.some.inj h1).symm
    · intro j hj
      simp only [usedColorsStep1, Finset.mem_filter] at hj
      rcases Option.isSome_iff_exists.mp hj.2 with ⟨e, he⟩
      have hspec := step1Edge_spec he
      refine ⟨e, ?_, hspec.2.2.1⟩
      simp only [S1, Finset.mem_filter, Finset.mem_range]
      exact ⟨hspec.1, hspec.2.2.2, hspec.2.1, hspec.2.2.1.symm ▸ he⟩
  have hS2_len : (step2Edges H r c t v).length = S2.card := by
    rw [← List.toFinset_card_of_nodup (step2Edges_nodup H r c t v)]
    congr 1
    ext e
    simp only [List.mem_toFinset, mem_step2Edges_iff, S2, Finset.mem_filter, Finset.mem_range]
  have hpart : S1.card + S2.card = Out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [S1, S2, Out, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      tauto
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
  have hunused_len : (unusedColors H k r c t v).length + (usedColorsStep1 H k r c t v).card = k := by
    have hun_eq : (unusedColors H k r c t v).toFinset =
        Finset.Icc 1 k \ usedColorsStep1 H k r c t v := by
      ext i
      simp only [List.mem_toFinset, mem_unusedColors_iff, Finset.mem_sdiff, Finset.mem_Icc]
      tauto
    rw [← List.toFinset_card_of_nodup (unusedColors_nodup H k r c t v), hun_eq]
    have hsub : usedColorsStep1 H k r c t v ⊆ Finset.Icc 1 k := Finset.filter_subset _ _
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    simpa using hcard
  have hout_le : Out.card ≤ k := ht.2.2 v
  omega

/-! ### Lemma 3.3: Properties of color recovery -/

public section

lemma recoverColor_eq_zero_of_none {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} {e : ℕ} (ht : t e = none) :
    recoverColor H k r c t e = 0 := by
  unfold recoverColor
  split_ifs <;> simp [ht]

lemma recoverColor_pos_and_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    {e v : ℕ} (he : e < H.m) (hte : t e = some v) :
    1 ≤ recoverColor H k r c t e ∧ recoverColor H k r c t e ≤ k := by
  unfold recoverColor
  simp only [he, ↓reduceIte, hte]
  split_ifs with h1
  · exact ⟨color_pos_of_isOldEdge hc ⟨he, h1.1⟩, color_le_of_isOldEdge hc ⟨he, h1.1⟩⟩
  · have hmem : e ∈ step2Edges H r c t v := mem_step2Edges_iff.mpr ⟨he, hte, h1⟩
    have hidx_lt : (step2Edges H r c t v).idxOf e < (step2Edges H r c t v).length :=
      List.idxOf_lt_length_of_mem hmem
    have hlt_un : (step2Edges H r c t v).idxOf e < (unusedColors H k r c t v).length :=
      lt_of_lt_of_le hidx_lt (step2Edges_length_le_unusedColors hc ht v)
    rw [List.getD_eq_getElem _ _ hlt_un]
    have hcol := mem_unusedColors_iff.mp (List.getElem_mem hlt_un)
    exact ⟨hcol.1, hcol.2.1⟩

lemma recoverColor_eq_zero_iff {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    {e : ℕ} (he : e < H.m) :
    recoverColor H k r c t e = 0 ↔ t e = none := by
  cases hte : t e with
  | none =>
    simp [recoverColor_eq_zero_of_none hte]
  | some v =>
    have hpos := (recoverColor_pos_and_le hc ht he hte).1
    constructor
    · intro h0; omega
    · intro h; cases h

lemma recoverColor_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    {e : ℕ} (he : e < H.m) :
    recoverColor H k r c t e ≤ k := by
  cases hte : t e with
  | none => rw [recoverColor_eq_zero_of_none hte]; exact Nat.zero_le k
  | some v => exact (recoverColor_pos_and_le hc ht he hte).2

/-- **Lemma 3.3** (Properties of color recovery, Section 3.2).
Given any choice of tails `t`:
* every old edge and accepted new edge gets a color in `{1, …, k}`, and rejected new edges stay
  uncolored (`0`);
* (1) every vertex `v ≠ r` is the tail of at most one edge of each new color, and `r` is the tail
  of no edge;
* (2) if an old edge `e` of old color `j` with tail `v` gets new color `i ≠ j`, then `e` reversed
  from its original direction (`origTail H r c e ≠ v`) and another old edge `e' ≠ e` of old color
  `j` also has tail `v`;
* (3) if an accepted edge `e` with tail `v` gets new color `i`, and `e` is a new edge or has old
  color different from `i`, then no old edge of old color `i` has tail `v`. -/
theorem lemma_3_3 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) :
    (∀ e < H.m, recoverColor H k r c t e ≤ k) ∧
    (∀ e < H.m, recoverColor H k r c t e = 0 ↔ t e = none) ∧
    (∀ e < H.m, ¬ H.IsMeeting {r} e → recoverColor H k r c t e ≠ 0) ∧
    -- Part (1): at most one outgoing edge per new color at each vertex, and `r` is never a tail
    (∀ e₁ < H.m, ∀ e₂ < H.m, ∀ v, t e₁ = some v → t e₂ = some v →
      recoverColor H k r c t e₁ = recoverColor H k r c t e₂ → e₁ = e₂) ∧
    (∀ e < H.m, t e ≠ some r) ∧
    -- Part (2): an old edge changing color reversed and shares its tail with another of its old color
    (∀ e < H.m, ∀ v, ¬ H.IsMeeting {r} e → t e = some v →
      recoverColor H k r c t e ≠ c e →
      origTail H r c e ≠ v ∧
        ∃ e' < H.m, e' ≠ e ∧ ¬ H.IsMeeting {r} e' ∧ c e' = c e ∧ t e' = some v) ∧
    -- Part (3): a new edge or color-changed edge getting color `i` implies no old color-`i` at `v`
    (∀ e < H.m, ∀ v i, t e = some v → recoverColor H k r c t e = i →
      (H.IsMeeting {r} e ∨ c e ≠ i) →
      ∀ e' < H.m, ¬ H.IsMeeting {r} e' → c e' = i → t e' ≠ some v) := by
  have hle : ∀ e < H.m, recoverColor H k r c t e ≤ k := fun e he => recoverColor_le hc ht he
  have hzero : ∀ e < H.m, recoverColor H k r c t e = 0 ↔ t e = none :=
    fun e he => recoverColor_eq_zero_iff hc ht he
  have hold_col : ∀ e < H.m, ¬ H.IsMeeting {r} e → recoverColor H k r c t e ≠ 0 := by
    intro e he hn h0
    have hnone := (hzero e he).mp h0
    have hsome := ht.1 e he hn
    rw [hnone] at hsome; simp at hsome
  have hr_never : ∀ e < H.m, t e ≠ some r := fun e he hr => (ht.2.1 e he r hr).2 rfl
  -- Part (1): injectivity of `recoverColor` on accepted edges with tail `v`
  have hpart1 : ∀ e₁ < H.m, ∀ e₂ < H.m, ∀ v, t e₁ = some v → t e₂ = some v →
      recoverColor H k r c t e₁ = recoverColor H k r c t e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ v ht₁ ht₂ hcol
    unfold recoverColor at hcol
    simp only [he₁, he₂, ↓reduceIte, ht₁, ht₂] at hcol
    split_ifs at hcol with h1 h2 h2
    · have ha := h1.2
      rw [hcol, h2.2] at ha
      exact (Option.some.inj ha).symm
    · -- e₁ in step 1 (color in usedColorsStep1), e₂ in step 2 (color in unusedColors)
      exfalso
      have hmem₂ : e₂ ∈ step2Edges H r c t v := mem_step2Edges_iff.mpr ⟨he₂, ht₂, h2⟩
      have hlt₂ : (step2Edges H r c t v).idxOf e₂ < (unusedColors H k r c t v).length :=
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem₂) (step2Edges_length_le_unusedColors hc ht v)
      rw [List.getD_eq_getElem _ _ hlt₂] at hcol
      have hnot := (mem_unusedColors_iff.mp (List.getElem_mem hlt₂)).2.2
      rw [← hcol] at hnot
      refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨color_pos_of_isOldEdge hc ⟨he₁, h1.1⟩, color_le_of_isOldEdge hc ⟨he₁, h1.1⟩⟩, ?_⟩)
      rw [h1.2]; rfl
    · -- e₁ in step 2, e₂ in step 1
      exfalso
      have hmem₁ : e₁ ∈ step2Edges H r c t v := mem_step2Edges_iff.mpr ⟨he₁, ht₁, h1⟩
      have hlt₁ : (step2Edges H r c t v).idxOf e₁ < (unusedColors H k r c t v).length :=
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem₁) (step2Edges_length_le_unusedColors hc ht v)
      rw [List.getD_eq_getElem _ _ hlt₁] at hcol
      have hnot := (mem_unusedColors_iff.mp (List.getElem_mem hlt₁)).2.2
      rw [hcol] at hnot
      refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨color_pos_of_isOldEdge hc ⟨he₂, h2.1⟩, color_le_of_isOldEdge hc ⟨he₂, h2.1⟩⟩, ?_⟩)
      rw [h2.2]; rfl
    · -- both e₁ and e₂ in step 2
      have hmem₁ : e₁ ∈ step2Edges H r c t v := mem_step2Edges_iff.mpr ⟨he₁, ht₁, h1⟩
      have hmem₂ : e₂ ∈ step2Edges H r c t v := mem_step2Edges_iff.mpr ⟨he₂, ht₂, h2⟩
      have hi₁ := List.idxOf_lt_length_of_mem hmem₁
      have hi₂ := List.idxOf_lt_length_of_mem hmem₂
      have hlt₁ : (step2Edges H r c t v).idxOf e₁ < (unusedColors H k r c t v).length :=
        lt_of_lt_of_le hi₁ (step2Edges_length_le_unusedColors hc ht v)
      have hlt₂ : (step2Edges H r c t v).idxOf e₂ < (unusedColors H k r c t v).length :=
        lt_of_lt_of_le hi₂ (step2Edges_length_le_unusedColors hc ht v)
      rw [List.getD_eq_getElem _ _ hlt₁, List.getD_eq_getElem _ _ hlt₂] at hcol
      have hinj := List.nodup_iff_injective_getElem.mp (unusedColors_nodup H k r c t v)
      have hidx_eq : (step2Edges H r c t v).idxOf e₁ = (step2Edges H r c t v).idxOf e₂ := by
        have := @hinj ⟨_, hlt₁⟩ ⟨_, hlt₂⟩ hcol
        simpa using this
      have hg₁ := List.getElem_idxOf hi₁
      have hg₂ := List.getElem_idxOf hi₂
      rw [← hg₁, ← hg₂]
      congr 1
  -- Part (2): old edge getting new color ≠ old color
  have hpart2 : ∀ e < H.m, ∀ v, ¬ H.IsMeeting {r} e → t e = some v →
      recoverColor H k r c t e ≠ c e →
      origTail H r c e ≠ v ∧
        ∃ e' < H.m, e' ≠ e ∧ ¬ H.IsMeeting {r} e' ∧ c e' = c e ∧ t e' = some v := by
    intro e he v hn hte hne
    have hnot_s1 : step1Edge H r c t v (c e) ≠ some e := by
      intro hs1
      apply hne
      unfold recoverColor
      simp [he, hte, hn, hs1]
    have horig_ne : origTail H r c e ≠ v := by
      intro horig
      exact hnot_s1 (step1Edge_eq_of_origTail hH hc ⟨he, hn⟩ hte horig)
    have hsome : (step1Edge H r c t v (c e)).isSome :=
      (step1Edge_isSome_iff v (c e)).mpr ⟨e, he, hn, rfl, hte⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨e', he'⟩
    have hspec := step1Edge_spec he'
    have hne' : e' ≠ e := fun h => hnot_s1 (h ▸ he')
    exact ⟨horig_ne, e', hspec.1, hne', hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  -- Part (3): new edge or color-changed edge getting color `i` implies no old color-`i` at `v`
  have hpart3 : ∀ e < H.m, ∀ v i, t e = some v → recoverColor H k r c t e = i →
      (H.IsMeeting {r} e ∨ c e ≠ i) →
      ∀ e' < H.m, ¬ H.IsMeeting {r} e' → c e' = i → t e' ≠ some v := by
    intro e he v i hte hcol hcond e' he' hn' hc' ht'
    have hsome : (step1Edge H r c t v i).isSome :=
      (step1Edge_isSome_iff v i).mpr ⟨e', he', hn', hc', ht'⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨e₀, he₀⟩
    have hspec := step1Edge_spec he₀
    have hcol₀ : recoverColor H k r c t e₀ = i := by
      unfold recoverColor
      simp [hspec.1, hspec.2.2.2, hspec.2.1, hspec.2.2.1, he₀]
    have heq : e₀ = e := hpart1 e₀ hspec.1 e he v hspec.2.2.2 hte (hcol₀.trans hcol.symm)
    subst heq
    rcases hcond with hmeet | hcne
    · exact hspec.2.1 hmeet
    · exact hcne hspec.2.2.1
  exact ⟨hle, hzero, hold_col, hpart1, hr_never, hpart2, hpart3⟩

end

end Star

end Arboricity
