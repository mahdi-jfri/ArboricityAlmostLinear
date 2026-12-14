module

public import Arboricity.Choose.ProgReduceBridge
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loop invariants for `AdjustWeights` (Algorithm 3)

This file defines the three mutable-array loop invariants for Algorithm 3 (`AdjustWeights`,
Section 5.3, Lemma 5.11) and proves initialization (`adjustArraysMatch_init`),
leaf-color existence (`exists_leafColor_of_neg`), and termination (`isTerminal_of_negTop_zero`),
building on the rooting bridge in `Arboricity/Choose/ProgReduceBridgeH.lean`:

* `AdjustArraysMatch`: relates `(par, chCnt, W_enc)` to an `AdjustState s`, using biased words
  `W_enc[v] = k * t * w(v) + 2 * k * t`.
* `LeafListInv`: per-vertex stacks `(leafStk, leafLen)` holding the exact colors in which each
  vertex has a parent and no children.
* `NegListInv`: stack `(negStk, negTop)` holding the exact vertices `v < n` with `W_enc[v] < bias`.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Loop state invariants (`AdjustArraysMatch`, `LeafListInv`, `NegListInv`) -/

/-- Exact correspondence between the WordRAM mutable arrays `(par, chCnt, W_enc)` and an
`AdjustState s` of `Adjust.lean`, using biased word weights `W_enc[v] = k * t * w(v) + 2 * k * t`. -/
structure AdjustArraysMatch (G : Multigraph) (k t : ℕ) (c : ℕ → ℕ) (s : AdjustState)
    (par chCnt W_enc : List ℕ) : Prop where
  par_len : par.length = k * G.n
  chCnt_len : chCnt.length = k * G.n
  W_len : W_enc.length = G.n + 1
  par_eq : ∀ ci < k, ∀ v < G.n,
    par.getD (ci * G.n + v) (G.n + 1) =
      if parentEdgeH G k c (ci + 1) v ∈ s.active then parentH G k c (ci + 1) v else G.n + 1
  chCnt_eq : ∀ ci < k, ∀ u < G.n,
    chCnt.getD (ci * G.n + u) 0 = (childrenIn G k c s.active (ci + 1) u).card
  W_eq : ∀ v < G.n + 1,
    ((W_enc.getD v 0 : ℤ) - ((2 * k * t : ℕ) : ℤ) : ℚ) = (k : ℚ) * t * s.w v
  W_le : ∀ v < G.n + 1, W_enc.getD v 0 ≤ t * (G.m + k * G.n + 2 * k)

/-- Invariant for the per-vertex stacks `leafStk` (length `k * n`) and `leafLen` (length `n`):
for each vertex `u < n`, `leafStk[u * k .. u * k + leafLen[u] - 1]` is a duplicate-free list of
exactly those colors `ci < k` in which `u` has a parent (`par[ci * n + u] ≤ n`) and no children
(`chCnt[ci * n + u] = 0`). -/
structure LeafListInv (n k : ℕ) (par chCnt leafStk leafLen : List ℕ) : Prop where
  stk_len : leafStk.length = k * n
  len_len : leafLen.length = n
  len_le : ∀ u < n, leafLen.getD u 0 ≤ k
  vals_lt : ∀ u < n, ∀ j < leafLen.getD u 0, leafStk.getD (u * k + j) k < k
  vals_inj : ∀ u < n, ∀ j₁ < leafLen.getD u 0, ∀ j₂ < leafLen.getD u 0,
    j₁ ≠ j₂ → leafStk.getD (u * k + j₁) k ≠ leafStk.getD (u * k + j₂) k
  mem_iff : ∀ u < n, ∀ ci < k,
    (∃ j < leafLen.getD u 0, leafStk.getD (u * k + j) k = ci) ↔
      par.getD (ci * n + u) (n + 1) ≤ n ∧ chCnt.getD (ci * n + u) 0 = 0

/-- Invariant for the negative-weight vertex stack `negStk` (length `n`) and top pointer `negTop`:
`negStk[0 .. negTop - 1]` is a duplicate-free list of exactly those vertices `v < n` with
`W_enc[v] < bias`. -/
structure NegListInv (n bias : ℕ) (W_enc negStk : List ℕ) (negTop : ℕ) : Prop where
  stk_len : negStk.length = n
  top_le : negTop ≤ n
  vals_lt : ∀ j < negTop, negStk.getD j n < n
  vals_inj : ∀ j₁ < negTop, ∀ j₂ < negTop, j₁ ≠ j₂ →
    negStk.getD j₁ n ≠ negStk.getD j₂ n
  mem_iff : ∀ v < n,
    (∃ j < negTop, negStk.getD j n = v) ↔ W_enc.getD v 0 < bias

/-! ### Helper lemmas for indexing and pigeonhole -/

theorem slot_lt_mul {n k ci v : ℕ} (hci : ci < k) (hv : v < n) : ci * n + v < k * n := by
  have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))

theorem vslot_lt_mul {n k v j : ℕ} (hv : v < n) (hj : j < k) : v * k + j < k * n := by
  rw [Nat.mul_comm k n]
  exact slot_lt_mul hv hj

theorem slot_inj {n ci₁ v₁ ci₂ v₂ : ℕ} (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (heq : ci₁ * n + v₁ = ci₂ * n + v₂) : ci₁ = ci₂ ∧ v₁ = v₂ := by
  have h1 : (ci₁ * n + v₁) / n = ci₁ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv₁, Nat.add_zero]
  have h2 : (ci₂ * n + v₂) / n = ci₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv₂, Nat.add_zero]
  rw [heq] at h1
  have hci : ci₁ = ci₂ := h1.symm.trans h2
  subst hci; exact ⟨rfl, by omega⟩

theorem getD_set_eq_of_lt {xs : List ℕ} {i val d : ℕ} (hi : i < xs.length) :
    (xs.set i val).getD i d = val := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

theorem getD_set_ne_of_lt {xs : List ℕ} {i j val d : ℕ} (hj : j < xs.length) (hne : i ≠ j) :
    (xs.set i val).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_set_ne hne,
    ← List.getD_eq_getElem _ d hj]

theorem card_lt_of_inj_not_mem {m N x : ℕ} {f : ℕ → ℕ}
    (hx : x < N)
    (hlt : ∀ j < m, f j < N)
    (hinj : ∀ j₁ < m, ∀ j₂ < m, j₁ ≠ j₂ → f j₁ ≠ f j₂)
    (hnot : ∀ j < m, f j ≠ x) : m < N := by
  have himg : ((Finset.range m).image f) ⊂ Finset.range N := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (hlt j (Finset.mem_range.mp hj))
    · intro heq
      have hx_in : x ∈ (Finset.range m).image f := by
        rw [heq]; exact Finset.mem_range.mpr hx
      rcases Finset.mem_image.mp hx_in with ⟨j, hj, hfj⟩
      exact hnot j (Finset.mem_range.mp hj) hfj
  have hcard : ((Finset.range m).image f).card = m := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro a ha b hb hab
      by_contra hne
      exact hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne hab
  have hlt_card := Finset.card_lt_card himg
  rw [hcard, Finset.card_range] at hlt_card
  exact hlt_card

/-! ### Initial correspondence, leaf existence, and termination -/

theorem adjustArraysMatch_init {G : Multigraph} (hG : G.IsValid) {k t : ℕ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {par chCnt degH : List ℕ}
    (hR : ProgColorRooting G c k par chCnt degH) :
    AdjustArraysMatch G k t c (adjustInitState G k c t) par chCnt
      (progEncodeWeights (2 * k * t) (progInitWeightsZ G.n k t degH)) := by
  have hdeg_le : ∀ v < G.n + 1, degH.getD v 0 ≤ G.m + k * G.n := by
    intro v hv
    rw [progColorRooting_degH_eq_degree hG hR hv]
    have h1 : (graphH G k c).degree v ≤ (graphH G k c).m := List.countP_le_length
    have h2 : (graphH G k c).m = k * G.n + G.uncolored c := graphH_m hG hc
    have h3 : G.uncolored c ≤ G.m := by
      unfold Multigraph.uncolored
      calc ((Finset.range G.m).filter fun j => c j = 0).card
          ≤ (Finset.range G.m).card := Finset.card_filter_le _ _
        _ = G.m := Finset.card_range G.m
    omega
  refine ⟨hR.par_len, hR.chCnt_len, by simp [progEncodeWeights, progInitWeightsZ], ?_, ?_, ?_, ?_⟩
  · intro ci hci v hv
    have hmem : parentEdgeH G k c (ci + 1) v ∈ (adjustInitState G k c t).active :=
      Finset.mem_range.mpr (parentEdgeH_lt_m hG hc (by omega) (by omega) hv)
    simp only [hmem, ↓reduceIte]
    exact progColorRooting_par_eq_parentH hG hc hci hv hR
  · intro ci hci u hu
    exact progColorRooting_chCnt_eq_childrenIn hG hc hci hu hR
  · intro v hv
    have hlen : (progEncodeWeights (2 * k * t) (progInitWeightsZ G.n k t degH)).length = G.n + 1 := by
      simp [progEncodeWeights, progInitWeightsZ]
    have hdeg := progColorRooting_degH_eq_degree hG hR hv
    have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have htne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    rw [List.getD_eq_getElem _ _ (by omega)]
    unfold progEncodeWeights progInitWeightsZ
    rw [List.getElem_map]
    by_cases hvn : v < G.n
    · rw [List.getElem_append_left (by simp [hvn]), List.getElem_map, List.getElem_range]
      have h : (t : ℤ) * (degH.getD v 0 : ℤ) - 2 * (k : ℤ) * ((t : ℤ) - 1) + ((2 * k * t : ℕ) : ℤ) =
          ((t * degH.getD v 0 + (k + k) : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast, hdeg, adjustInitState_weight_nonroot G k c t hvn]
      unfold initWeight
      push_cast; field_simp; ring
    · have hveq : v = G.n := by omega
      subst hveq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
      have h : (t : ℤ) * (degH.getD G.n 0 : ℤ) + ((2 * k * t : ℕ) : ℤ) =
          ((t * degH.getD G.n 0 + (k + k) * t : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast, hdeg]
      unfold adjustInitState
      simp only [↓reduceIte]
      push_cast; field_simp; ring
  · intro v hv
    have hlen : (progEncodeWeights (2 * k * t) (progInitWeightsZ G.n k t degH)).length = G.n + 1 := by
      simp [progEncodeWeights, progInitWeightsZ]
    rw [List.getD_eq_getElem _ _ (by omega)]
    unfold progEncodeWeights progInitWeightsZ
    rw [List.getElem_map]
    by_cases hvn : v < G.n
    · rw [List.getElem_append_left (by simp [hvn]), List.getElem_map, List.getElem_range]
      have h : (t : ℤ) * (degH.getD v 0 : ℤ) - 2 * (k : ℤ) * ((t : ℤ) - 1) + ((2 * k * t : ℕ) : ℤ) =
          ((t * degH.getD v 0 + (k + k) : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
      have hd := hdeg_le v hv
      have h1 : t * degH.getD v 0 ≤ t * (G.m + k * G.n) := Nat.mul_le_mul_left t hd
      have h2 : k + k ≤ t * (2 * k) := by
        have : 2 * k ≤ t * (2 * k) := Nat.le_mul_of_pos_left _ ht
        omega
      have h3 : t * (G.m + k * G.n + 2 * k) = t * (G.m + k * G.n) + t * (2 * k) := Nat.mul_add ..
      omega
    · have hveq : v = G.n := by omega
      subst hveq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
      have h : (t : ℤ) * (degH.getD G.n 0 : ℤ) + ((2 * k * t : ℕ) : ℤ) =
          ((t * degH.getD G.n 0 + (k + k) * t : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
      have hd := hdeg_le G.n hv
      have h1 : t * degH.getD G.n 0 ≤ t * (G.m + k * G.n) := Nat.mul_le_mul_left t hd
      have h2 : (k + k) * t = t * (2 * k) := by ring
      have h3 : t * (G.m + k * G.n + 2 * k) = t * (G.m + k * G.n) + t * (2 * k) := Nat.mul_add ..
      omega

/-- Whenever `s` is reachable from `adjustInitState` and `s.w v < 0` (`v < G.n`), there is a color
`ci < k` in which `v` has a parent and no children. -/
theorem exists_leafColor_of_neg {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    {v : ℕ} (hv : v < G.n) (hwv : s.w v < 0) :
    ∃ ci < k, HasParentIn G k c s.active (ci + 1) v ∧
      childrenIn G k c s.active (ci + 1) v = ∅ := by
  have hinv := (lemma_5_8 hG hk hc t (fun _ hu => adjustInitState_weight_nonroot G k c t hu) hsteps).2.1
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hbound := hinv.2.2.2.1 v hv
  have hlt : numChildren G k c s.active v < numParents G k c s.active v := by
    have hneg : (k : ℚ) * s.w v < 0 := mul_neg_of_pos_of_neg hkpos hwv
    have : (numChildren G k c s.active v : ℚ) < (numParents G k c s.active v : ℚ) := by linarith
    exact_mod_cast this
  by_contra hall
  push Not at hall
  have hge : numParents G k c s.active v ≤ numChildren G k c s.active v := by
    unfold numParents numChildren
    calc (parentsIn G k c s.active v).card
        = ∑ _i ∈ parentsIn G k c s.active v, 1 := by simp
      _ ≤ ∑ i ∈ parentsIn G k c s.active v, (childrenIn G k c s.active i v).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases mem_parentsIn.mp hi with ⟨hi_icc, hpar⟩
          rcases Finset.mem_Icc.mp hi_icc with ⟨hi1, hik⟩
          have hsub : i - 1 + 1 = i := by omega
          have hne := hall (i - 1) (by omega) (by rwa [hsub])
          rw [hsub] at hne
          exact Finset.Nonempty.card_pos hne
      _ ≤ ∑ i ∈ Finset.Icc 1 k, (childrenIn G k c s.active i v).card :=
          Finset.sum_le_sum_of_subset (fun x hx => (mem_parentsIn.mp hx).1)
  omega

/-- If `negTop = 0`, then every vertex `v ≤ G.n` has `0 ≤ s.w v` (`IsTerminal G s`). -/
theorem isTerminal_of_negTop_zero {G : Multigraph} (hG : G.IsValid) {k t : ℕ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    {par chCnt W_enc negStk : List ℕ}
    (hm : AdjustArraysMatch G k t c s par chCnt W_enc)
    (hneg : NegListInv G.n (2 * k * t) W_enc negStk 0) :
    IsTerminal G s := by
  intro v hv
  by_cases hvn : v < G.n
  · have hge : 2 * k * t ≤ W_enc.getD v 0 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj, _⟩ := (hneg.mem_iff v hvn).mpr hlt
      omega
    have hweq := hm.W_eq v hv
    have hktpos : (0 : ℚ) < (k : ℚ) * t := mul_pos (by exact_mod_cast hk) (by exact_mod_cast ht)
    have hnonneg : (0 : ℚ) ≤ (W_enc.getD v 0 : ℤ) - ((2 * k * t : ℕ) : ℤ) := by
      have : ((2 * k * t : ℕ) : ℤ) ≤ (W_enc.getD v 0 : ℤ) := by exact_mod_cast hge
      exact_mod_cast Int.sub_nonneg.mpr this
    nlinarith
  · have hveq : v = G.n := by omega
    subst hveq
    exact (lemma_5_10 hG hk hc t hsteps).1

end Arboricity.Choose
