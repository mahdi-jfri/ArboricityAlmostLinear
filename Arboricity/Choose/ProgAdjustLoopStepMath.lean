module

public import Arboricity.Choose.ProgAdjustLoopMath
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure single-step transition lemmas for `AdjustWeights` (Algorithm 3)

This file proves that a single constant-time iteration of the `while` loop of Algorithm 3
(`AdjustWeights`, Section 5.3, proof of Lemma 5.11) preserves all three
invariants of `ProgAdjustLoopMath.lean` and advances `AdjustSteps` by one `AdjustStep`:

* `adjustArraysMatch_step`: updating `W_enc[v]`, `W_enc[y]`, `par[ci * n + v]`, and (when `y < n`)
  `chCnt[ci * n + y]` produces a valid `AdjustStep G k c s s'` and preserves `AdjustArraysMatch`,
  while proving `δ ≤ W_enc[y]` (no unsigned underflow) and `1 ≤ chCnt[ci * n + y]`.
* `leafListInv_step`: popping `ci` from `v`'s leaf stack and conditionally pushing `ci` onto `y`'s
  leaf stack preserves `LeafListInv` and certifies `leafLen[y] < k` before pushing.
* `negListInv_step`: popping `v` when `W_enc'[v] = bias` and conditionally pushing `y` preserves
  `NegListInv` and certifies `negTop₁ < n` before pushing.
-/

@[expose] public section

namespace Arboricity.Choose

/-- Core step lemma: given `v < G.n` with `W_enc[v] < 2 * k * t` and a leaf color `ci < k`
(`par[ci*n+v] ≤ n` and `chCnt[ci*n+v] = 0`), performing one iteration of `AdjustWeights` on
`(W_enc, par, chCnt)` produces a valid `AdjustStep G k c s s'` and preserves `AdjustArraysMatch`,
and proves `δ ≤ W_enc[y]` (no unsigned underflow) and `1 ≤ chCnt[ci*n+y]` when `y < G.n`. -/
theorem adjustArraysMatch_step {G : Multigraph} (hG : G.IsValid) {k t : ℕ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    {par chCnt W_enc : List ℕ}
    (hm : AdjustArraysMatch G k t c s par chCnt W_enc)
    {v ci : ℕ} (hv : v < G.n) (hci : ci < k)
    (hneg_v : W_enc.getD v 0 < 2 * k * t)
    (hpar_le : par.getD (ci * G.n + v) (G.n + 1) ≤ G.n)
    (hch_zero : chCnt.getD (ci * G.n + v) 0 = 0) :
    let y := par.getD (ci * G.n + v) (G.n + 1)
    let δ := min t (2 * k * t - W_enc.getD v 0)
    let W' := (W_enc.set v (W_enc.getD v 0 + δ)).set y (W_enc.getD y 0 - δ)
    let par' := par.set (ci * G.n + v) (G.n + 1)
    let chCnt' := if y < G.n then chCnt.set (ci * G.n + y) (chCnt.getD (ci * G.n + y) 0 - 1)
                  else chCnt
    y = parentH G k c (ci + 1) v ∧
    y ≠ v ∧
    δ ≤ W_enc.getD y 0 ∧
    (y < G.n → 1 ≤ chCnt.getD (ci * G.n + y) 0 ∧ par.getD (ci * G.n + y) (G.n + 1) ≤ G.n) ∧
    ∃ s', AdjustStep G k c s s' ∧ AdjustArraysMatch G k t c s' par' chCnt' W' := by
  have hinv := (lemma_5_8 hG hk hc t (fun _ hu => adjustInitState_weight_nonroot G k c t hu) hsteps).2.1
  have hpar_eq := hm.par_eq ci hci v hv
  have he_mem : parentEdgeH G k c (ci + 1) v ∈ s.active := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hpar_eq
    omega
  have hy_eq : par.getD (ci * G.n + v) (G.n + 1) = parentH G k c (ci + 1) v := by
    simpa [he_mem] using hpar_eq
  have hy_lt : parentH G k c (ci + 1) v < G.n + 1 := parentH_lt hG hc (by omega) (by omega) hv
  have hy_ne : parentH G k c (ci + 1) v ≠ v := parentH_ne hG hc (by omega) (by omega) hv
  have hch_empty : childrenIn G k c s.active (ci + 1) v = ∅ := by
    have hcard := hm.chCnt_eq ci hci v hv
    rw [hch_zero] at hcard
    exact Finset.card_eq_zero.mp hcard.symm
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have htpos : (0 : ℚ) < t := by exact_mod_cast ht
  have hktpos : (0 : ℚ) < (k : ℚ) * t := mul_pos hkpos htpos
  have hwv_neg : s.w v < 0 := by
    have hw := hm.W_eq v (by omega)
    have hlt_z : (W_enc.getD v 0 : ℤ) - ((2 * k * t : ℕ) : ℤ) < 0 := by omega
    have hlt : (((W_enc.getD v 0 : ℤ) - ((2 * k * t : ℕ) : ℤ)) : ℚ) < 0 := by exact_mod_cast hlt_z
    nlinarith
  set y := par.getD (ci * G.n + v) (G.n + 1)
  set δ := min t (2 * k * t - W_enc.getD v 0)
  let s' : AdjustState :=
    ⟨s.active.erase (parentEdgeH G k c (ci + 1) v),
     updateWeight s.w v (parentH G k c (ci + 1) v) (min (1 / (k : ℚ)) (- s.w v))⟩
  have hstep : AdjustStep G k c s s' :=
    ⟨v, hv, ci + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hwv_neg, ⟨hv, he_mem⟩, hch_empty, rfl, rfl⟩
  have hsteps' : AdjustSteps G k c (adjustInitState G k c t) (steps + 1) s' :=
    .step hsteps hstep
  have hδ_q : (k : ℚ) * t * min (1 / (k : ℚ)) (- s.w v) = (δ : ℚ) := by
    rw [mul_min_of_nonneg _ _ (le_of_lt hktpos)]
    have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
    have h1 : (k : ℚ) * t * (1 / (k : ℚ)) = (t : ℚ) := by field_simp
    have h2 : (k : ℚ) * t * (- s.w v) = ((2 * k * t - W_enc.getD v 0 : ℕ) : ℚ) := by
      have hw := hm.W_eq v (by omega)
      rw [Nat.cast_sub (by omega)]; push_cast at hw ⊢; linarith
    rw [h1, h2]
    dsimp only [δ]
    rw [Nat.cast_min]
  have hδ_le_wy : δ ≤ W_enc.getD y 0 := by
    have hwy_eq := hm.W_eq y (by omega)
    have hsw'_y : s'.w y = s.w y - min (1 / (k : ℚ)) (- s.w v) := by
      dsimp only [s', updateWeight]
      rw [← hy_eq]
      have hne' : y ≠ v := hy_eq ▸ hy_ne
      simp [hne']
    have hlower : -((k : ℚ) * t) ≤ (k : ℚ) * t * s'.w y := by
      by_cases hyn : y < G.n
      · have hinv' := (lemma_5_8 hG hk hc t (fun _ hu => adjustInitState_weight_nonroot G k c t hu) hsteps').2.1
        have hb := hinv'.2.2.2.1 y hyn
        have hnp : numParents G k c s'.active y ≤ k := by
          unfold numParents
          have hsub : parentsIn G k c s'.active y ⊆ Finset.Icc 1 k :=
            fun i hi => (mem_parentsIn.mp hi).1
          exact (Finset.card_le_card hsub).trans (by simp)
        have hnp_q : (numParents G k c s'.active y : ℚ) ≤ (k : ℚ) := by exact_mod_cast hnp
        have hnc_q : (0 : ℚ) ≤ (numChildren G k c s'.active y : ℚ) := Nat.cast_nonneg _
        have hkw : -(k : ℚ) ≤ (k : ℚ) * s'.w y := by linarith
        nlinarith
      · have hyr : y = G.n := by omega
        rw [hyr]
        have hr0 := (lemma_5_10 hG hk hc t hsteps').1
        nlinarith
    have hq : (δ : ℚ) ≤ (W_enc.getD y 0 : ℚ) := by
      have hmul : (k : ℚ) * t * s'.w y = (W_enc.getD y 0 : ℚ) - (2 * k * t : ℕ) - (δ : ℚ) := by
        rw [hsw'_y, mul_sub, hδ_q, ← hwy_eq]; push_cast; ring
      have h2kt : ((2 * k * t : ℕ) : ℚ) = 2 * ((k : ℚ) * t) := by push_cast; ring
      linarith
    exact_mod_cast hq
  have hy_props : y < G.n → 1 ≤ chCnt.getD (ci * G.n + y) 0 ∧ par.getD (ci * G.n + y) (G.n + 1) ≤ G.n := by
    intro hyn
    refine ⟨?_, ?_⟩
    · rw [hm.chCnt_eq ci hci y hyn]
      exact Finset.Nonempty.card_pos ⟨v, mem_childrenIn.mpr ⟨hv, hy_eq.symm, he_mem⟩⟩
    · have hpruned := hinv.2.2.1 (ci + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hy_act : parentEdgeH G k c (ci + 1) y ∈ s.active := by
        have := hpruned v hv he_mem (hy_eq ▸ hyn)
        rwa [← hy_eq] at this
      rw [hm.par_eq ci hci y hyn]
      simp only [hy_act, ↓reduceIte]
      have hlt_py := parentH_lt hG hc (i := ci + 1) (by omega) (by omega) hyn
      omega
  refine ⟨hy_eq, hy_eq ▸ hy_ne, hδ_le_wy, hy_props, s', hstep, ?_⟩
  have hpar_len' : (par.set (ci * G.n + v) (G.n + 1)).length = k * G.n := by simp [hm.par_len]
  have hch_len' : (if y < G.n then chCnt.set (ci * G.n + y) (chCnt.getD (ci * G.n + y) 0 - 1)
      else chCnt).length = k * G.n := by split_ifs <;> simp [hm.chCnt_len]
  have hW_len' : ((W_enc.set v (W_enc.getD v 0 + δ)).set y (W_enc.getD y 0 - δ)).length = G.n + 1 := by
    simp [hm.W_len]
  refine ⟨hpar_len', hch_len', hW_len', ?_, ?_, ?_, ?_⟩
  · -- `par'`
    intro c' hc' u hu
    have hslot : c' * G.n + u < par.length := by rw [hm.par_len]; exact slot_lt_mul hc' hu
    by_cases hsame : c' = ci ∧ u = v
    · rcases hsame with ⟨rfl, rfl⟩
      rw [getD_set_eq_of_lt hslot]
      simp [s']
    · have hne_slot : ci * G.n + v ≠ c' * G.n + u := fun h => by
        have ⟨h1, h2⟩ := slot_inj hv hu h; exact hsame ⟨h1.symm, h2.symm⟩
      rw [getD_set_ne_of_lt hslot hne_slot, hm.par_eq c' hc' u hu]
      have hne_e : parentEdgeH G k c (c' + 1) u ≠ parentEdgeH G k c (ci + 1) v := by
        intro heq
        have ⟨h1, h2⟩ := parentEdgeH_inj hG hc (by omega) (by omega) (by omega) (by omega) hu hv heq
        exact hsame ⟨by omega, h2⟩
      simp [s', hne_e]
  · -- `chCnt'`
    intro c' hc' u hu
    have hslot : c' * G.n + u < chCnt.length := by rw [hm.chCnt_len]; exact slot_lt_mul hc' hu
    by_cases hsame : c' = ci ∧ u = y
    · rcases hsame with ⟨rfl, rfl⟩
      simp only [hu, ↓reduceIte]
      rw [getD_set_eq_of_lt hslot, hm.chCnt_eq c' hc' y hu]
      have hset : childrenIn G k c s'.active (c' + 1) y =
          (childrenIn G k c s.active (c' + 1) y).erase v := by
        ext w
        simp only [s', mem_childrenIn, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hp, hne, hwa⟩
          exact ⟨fun hwv => hne (hwv ▸ rfl), hw, hp, hwa⟩
        · rintro ⟨hne, hw, hp, hwa⟩
          refine ⟨hw, hp, ?_, hwa⟩
          intro heq
          exact hne (parentEdgeH_inj hG hc (by omega) (by omega) (by omega) (by omega) hw hv heq).2
      rw [hset, Finset.card_erase_of_mem (mem_childrenIn.mpr ⟨hv, hy_eq.symm, he_mem⟩)]
    · have hch_eq : (if y < G.n then chCnt.set (ci * G.n + y) (chCnt.getD (ci * G.n + y) 0 - 1)
          else chCnt).getD (c' * G.n + u) 0 = chCnt.getD (c' * G.n + u) 0 := by
        split_ifs with hyn
        · have hne_slot : ci * G.n + y ≠ c' * G.n + u := fun h => by
            have ⟨h1, h2⟩ := slot_inj hyn hu h; exact hsame ⟨h1.symm, h2.symm⟩
          exact getD_set_ne_of_lt hslot hne_slot
        · rfl
      rw [hch_eq, hm.chCnt_eq c' hc' u hu]
      congr 1; ext w
      simp only [s', mem_childrenIn]
      constructor
      · rintro ⟨hw, hp, hwa⟩
        refine ⟨hw, hp, Finset.mem_erase.mpr ⟨?_, hwa⟩⟩
        intro heq
        have ⟨h1, h2⟩ := parentEdgeH_inj hG hc (by omega) (by omega) (by omega) (by omega) hw hv heq
        have hc_eq : c' = ci := by omega
        subst hc_eq; subst h2
        exact hsame ⟨rfl, hp.symm.trans hy_eq.symm⟩
      · rintro ⟨hw, hp, hmem⟩; exact ⟨hw, hp, (Finset.mem_erase.mp hmem).2⟩
  · -- `W'` exact value
    intro u hu
    have hW1_len : (W_enc.set v (W_enc.getD v 0 + δ)).length = G.n + 1 := by simp [hm.W_len]
    have hvy : y ≠ v := hy_eq ▸ hy_ne
    by_cases huy : u = y
    · subst huy
      rw [getD_set_eq_of_lt (by omega)]
      dsimp only [s', updateWeight]
      rw [← hy_eq]
      simp only [hvy, ↓reduceIte]
      rw [mul_sub, hδ_q, ← hm.W_eq y hu, Nat.cast_sub hδ_le_wy]
      push_cast; ring
    · rw [getD_set_ne_of_lt (by omega) (Ne.symm huy)]
      by_cases huv : u = v
      · subst huv
        rw [getD_set_eq_of_lt (by rw [hm.W_len]; omega)]
        dsimp only [s', updateWeight]
        simp only [↓reduceIte]
        rw [mul_add, hδ_q, ← hm.W_eq u hu]
        push_cast; ring
      · rw [getD_set_ne_of_lt (by rw [hm.W_len]; omega) (Ne.symm huv)]
        dsimp only [s', updateWeight]
        rw [← hy_eq]
        simp only [huv, huy, ↓reduceIte]
        exact hm.W_eq u hu
  · -- `W'` upper bound
    intro u hu
    have hW1_len : (W_enc.set v (W_enc.getD v 0 + δ)).length = G.n + 1 := by simp [hm.W_len]
    by_cases huy : u = y
    · subst huy
      rw [getD_set_eq_of_lt (by omega)]
      have := hm.W_le y hu; omega
    · rw [getD_set_ne_of_lt (by omega) (Ne.symm huy)]
      by_cases huv : u = v
      · subst huv
        rw [getD_set_eq_of_lt (by rw [hm.W_len]; omega)]
        have h1 : W_enc.getD u 0 + δ ≤ 2 * k * t := by dsimp only [δ]; omega
        have h2 : 2 * k * t ≤ t * (G.m + k * G.n + 2 * k) := by
          have : t * (G.m + k * G.n + 2 * k) = t * (G.m + k * G.n) + 2 * k * t := by ring
          omega
        omega
      · rw [getD_set_ne_of_lt (by rw [hm.W_len]; omega) (Ne.symm huv)]
        exact hm.W_le u hu

/-- Updating `leafStk` and `leafLen` during one iteration of `AdjustWeights`: popping `ci` from
`v`'s stack and (if `y < n` and `chCnt[ci * n + y] = 1`) pushing `ci` onto `y`'s stack preserves
`LeafListInv`. Also certifies `leafLen[y] < k` when pushing. -/
theorem leafListInv_step {n k v y : ℕ} {par chCnt leafStk leafLen : List ℕ}
    (hL : LeafListInv n k par chCnt leafStk leafLen)
    (hv : v < n) (hy_ne : y ≠ v)
    (hlv_pos : 0 < leafLen.getD v 0)
    (hy_ch : y < n → 1 ≤ chCnt.getD (leafStk.getD (v * k + (leafLen.getD v 0 - 1)) k * n + y) 0 ∧
      par.getD (leafStk.getD (v * k + (leafLen.getD v 0 - 1)) k * n + y) (n + 1) ≤ n)
    (hpar_len : par.length = k * n) (hch_len : chCnt.length = k * n) :
    let lv := leafLen.getD v 0 - 1
    let ci := leafStk.getD (v * k + lv) k
    let par' := par.set (ci * n + v) (n + 1)
    let chCnt' := if y < n then chCnt.set (ci * n + y) (chCnt.getD (ci * n + y) 0 - 1) else chCnt
    let leafLen₁ := leafLen.set v lv
    let pushY := y < n ∧ chCnt.getD (ci * n + y) 0 = 1
    let ly := leafLen₁.getD y 0
    let leafStk' := if pushY then leafStk.set (y * k + ly) ci else leafStk
    let leafLen' := if pushY then leafLen₁.set y (ly + 1) else leafLen₁
    ci < k ∧
    par.getD (ci * n + v) (n + 1) ≤ n ∧
    chCnt.getD (ci * n + v) 0 = 0 ∧
    (pushY → ly < k) ∧
    LeafListInv n k par' chCnt' leafStk' leafLen' := by
  let lv := leafLen.getD v 0 - 1
  let ci := leafStk.getD (v * k + lv) k
  have hlv_lt : lv < leafLen.getD v 0 := by omega
  have hci : ci < k := hL.vals_lt v hv lv hlv_lt
  have hleaf_v : par.getD (ci * n + v) (n + 1) ≤ n ∧ chCnt.getD (ci * n + v) 0 = 0 :=
    (hL.mem_iff v hv ci hci).mp ⟨lv, hlv_lt, rfl⟩
  let leafLen₁ := leafLen.set v lv
  have hlen₁_len : leafLen₁.length = n := by simp [leafLen₁, hL.len_len]
  have hly_eq : leafLen₁.getD y 0 = leafLen.getD y 0 := by
    by_cases hyn : y < n
    · exact getD_set_ne_of_lt (by rw [hL.len_len]; exact hyn) hy_ne.symm
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [hL.len_len]; omega)]
  let pushY : Prop := y < n ∧ chCnt.getD (ci * n + y) 0 = 1
  let ly := leafLen₁.getD y 0
  have hly_lt : pushY → ly < k := by
    rintro ⟨hyn, hch1⟩
    dsimp only [ly]; rw [hly_eq]
    apply card_lt_of_inj_not_mem hci (hL.vals_lt y hyn) (hL.vals_inj y hyn)
    intro j hj heq
    have := ((hL.mem_iff y hyn ci hci).mp ⟨j, hj, heq⟩).2
    omega
  let par' := par.set (ci * n + v) (n + 1)
  let chCnt' := if y < n then chCnt.set (ci * n + y) (chCnt.getD (ci * n + y) 0 - 1) else chCnt
  let leafStk' := if pushY then leafStk.set (y * k + ly) ci else leafStk
  let leafLen' := if pushY then leafLen₁.set y (ly + 1) else leafLen₁
  have hlen'_v : leafLen'.getD v 0 = lv := by
    dsimp only [leafLen']
    by_cases hp : pushY
    · simp only [hp, ↓reduceIte]
      rw [getD_set_ne_of_lt (by omega) hy_ne, getD_set_eq_of_lt (by rw [hL.len_len]; exact hv)]
    · simp only [hp, ↓reduceIte]
      exact getD_set_eq_of_lt (by rw [hL.len_len]; exact hv)
  have hlen'_y : ∀ hyn : y < n, leafLen'.getD y 0 = if pushY then ly + 1 else leafLen.getD y 0 := by
    intro hyn
    dsimp only [leafLen']
    by_cases hp : pushY
    · simp only [hp, ↓reduceIte]; exact getD_set_eq_of_lt (by omega)
    · simp only [hp, ↓reduceIte]; exact hly_eq
  have hlen'_other : ∀ u < n, u ≠ v → u ≠ y → leafLen'.getD u 0 = leafLen.getD u 0 := by
    intro u hu huv huy
    dsimp only [leafLen']
    by_cases hp : pushY
    · simp only [hp, ↓reduceIte]
      rw [getD_set_ne_of_lt (by omega) huy.symm, getD_set_ne_of_lt (by rw [hL.len_len]; exact hu) huv.symm]
    · simp only [hp, ↓reduceIte]
      exact getD_set_ne_of_lt (by rw [hL.len_len]; exact hu) huv.symm
  have hlen'_le : ∀ u < n, leafLen'.getD u 0 ≤ k := by
    intro u hu
    by_cases huv : u = v
    · rw [huv, hlen'_v]; have := hL.len_le v hv; omega
    · by_cases huy : u = y
      · rw [huy, hlen'_y (huy ▸ hu)]
        by_cases hp : pushY
        · simp only [hp, ↓reduceIte]; have := hly_lt hp; omega
        · simp only [hp, ↓reduceIte]; exact hL.len_le y (huy ▸ hu)
      · rw [hlen'_other u hu huv huy]; exact hL.len_le u hu
  have hstk'_eq : ∀ u < n, ∀ j < k,
      leafStk'.getD (u * k + j) k =
        if pushY ∧ u = y ∧ j = ly then ci else leafStk.getD (u * k + j) k := by
    intro u hu j hj
    have hslot : u * k + j < leafStk.length := by rw [hL.stk_len]; exact vslot_lt_mul hu hj
    dsimp only [leafStk']
    by_cases hp : pushY
    · simp only [hp, true_and, ↓reduceIte]
      by_cases huyj : u = y ∧ j = ly
      · rcases huyj with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact getD_set_eq_of_lt hslot
      · simp only [huyj, ↓reduceIte]
        have hne : y * k + ly ≠ u * k + j := fun heq => by
          have ⟨h1, h2⟩ := slot_inj (hly_lt hp) hj heq
          exact huyj ⟨h1.symm, h2.symm⟩
        exact getD_set_ne_of_lt hslot hne
    · simp only [hp, false_and, ↓reduceIte]
  have hL' : LeafListInv n k par' chCnt' leafStk' leafLen' := by
    refine ⟨by dsimp only [leafStk']; split_ifs <;> simp [hL.stk_len],
            by dsimp only [leafLen']; split_ifs <;> simp [hlen₁_len],
            hlen'_le, ?_, ?_, ?_⟩
    · -- `vals_lt`
      intro u hu j hj
      have hjk : j < k := lt_of_lt_of_le hj (hlen'_le u hu)
      rw [hstk'_eq u hu j hjk]
      by_cases hcond : pushY ∧ u = y ∧ j = ly
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]; exact hci
      · simp only [hcond, ↓reduceIte]
        by_cases huv : u = v
        · subst huv; rw [hlen'_v] at hj; exact hL.vals_lt u hu j (by omega)
        · by_cases huy : u = y
          · subst huy; rw [hlen'_y hu] at hj
            by_cases hp : pushY
            · simp only [hp, ↓reduceIte] at hj
              have hne : j ≠ ly := fun h => hcond ⟨hp, rfl, h⟩
              exact hL.vals_lt u hu j (by dsimp only [ly] at hj hne; rw [hly_eq] at hj hne; omega)
            · simp only [hp, ↓reduceIte] at hj; exact hL.vals_lt u hu j hj
          · rw [hlen'_other u hu huv huy] at hj; exact hL.vals_lt u hu j hj
    · -- `vals_inj`
      intro u hu j₁ hj₁ j₂ hj₂ hne
      have hj₁k : j₁ < k := lt_of_lt_of_le hj₁ (hlen'_le u hu)
      have hj₂k : j₂ < k := lt_of_lt_of_le hj₂ (hlen'_le u hu)
      rw [hstk'_eq u hu j₁ hj₁k, hstk'_eq u hu j₂ hj₂k]
      by_cases h1 : pushY ∧ u = y ∧ j₁ = ly
      · have h2 : ¬ (pushY ∧ u = y ∧ j₂ = ly) := fun h => hne (h1.2.2.trans h.2.2.symm)
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2)]
        rcases h1 with ⟨hp, rfl, rfl⟩
        rw [hlen'_y hu] at hj₂; simp only [hp, ↓reduceIte] at hj₂
        have hj₂' : j₂ < leafLen.getD u 0 := by
          have hne2 : j₂ ≠ ly := fun h => h2 ⟨hp, rfl, h⟩
          dsimp only [ly] at hj₂ hne2; rw [hly_eq] at hj₂ hne2; omega
        intro heq
        have := ((hL.mem_iff u hu ci hci).mp ⟨j₂, hj₂', heq.symm⟩).2
        have := hp.2; omega
      · by_cases h2 : pushY ∧ u = y ∧ j₂ = ly
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          rcases h2 with ⟨hp, rfl, rfl⟩
          rw [hlen'_y hu] at hj₁; simp only [hp, ↓reduceIte] at hj₁
          have hj₁' : j₁ < leafLen.getD u 0 := by
            have hne1 : j₁ ≠ ly := fun h => h1 ⟨hp, rfl, h⟩
            dsimp only [ly] at hj₁ hne1; rw [hly_eq] at hj₁ hne1; omega
          intro heq
          have := ((hL.mem_iff u hu ci hci).mp ⟨j₁, hj₁', heq⟩).2
          have := hp.2; omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2)]
          by_cases huv : u = v
          · subst huv; rw [hlen'_v] at hj₁ hj₂
            exact hL.vals_inj u hu j₁ (by omega) j₂ (by omega) hne
          · by_cases huy : u = y
            · subst huy; rw [hlen'_y hu] at hj₁ hj₂
              by_cases hp : pushY
              · simp only [hp, ↓reduceIte] at hj₁ hj₂
                have hj₁' : j₁ < leafLen.getD u 0 := by
                  have : j₁ ≠ ly := fun h => h1 ⟨hp, rfl, h⟩
                  dsimp only [ly] at hj₁ this; rw [hly_eq] at hj₁ this; omega
                have hj₂' : j₂ < leafLen.getD u 0 := by
                  have : j₂ ≠ ly := fun h => h2 ⟨hp, rfl, h⟩
                  dsimp only [ly] at hj₂ this; rw [hly_eq] at hj₂ this; omega
                exact hL.vals_inj u hu j₁ hj₁' j₂ hj₂' hne
              · simp only [hp, ↓reduceIte] at hj₁ hj₂
                exact hL.vals_inj u hu j₁ hj₁ j₂ hj₂ hne
            · rw [hlen'_other u hu huv huy] at hj₁ hj₂
              exact hL.vals_inj u hu j₁ hj₁ j₂ hj₂ hne
    · -- `mem_iff`
      intro u hu c' hc'
      have hslot_u : c' * n + u < k * n := slot_lt_mul hc' hu
      by_cases huv : u = v
      · subst huv
        have hne_uy : u ≠ y := hy_ne.symm
        have hch'_u : chCnt'.getD (c' * n + u) 0 = chCnt.getD (c' * n + u) 0 := by
          dsimp only [chCnt']
          split_ifs with hyn
          · exact getD_set_ne_of_lt (by omega) (fun h => hne_uy (slot_inj hyn hu h).2.symm)
          · rfl
        rw [hlen'_v, hch'_u]
        by_cases hcc : c' = ci
        · rw [hcc]
          have hslot_ci : ci * n + u < par.length := by rw [hpar_len]; exact slot_lt_mul hci hu
          have hpar'_eq : par'.getD (ci * n + u) (n + 1) = n + 1 := getD_set_eq_of_lt hslot_ci
          rw [hpar'_eq]
          constructor
          · rintro ⟨j, hj, heq⟩
            have hjk : j < k := by have := hL.len_le u hu; omega
            rw [hstk'_eq u hu j hjk] at heq
            simp only [hne_uy, false_and, and_false, ↓reduceIte] at heq
            exact absurd heq (hL.vals_inj u hu j (by omega) lv hlv_lt (by omega))
          · intro h; omega
        · have hpar'_eq : par'.getD (c' * n + u) (n + 1) = par.getD (c' * n + u) (n + 1) :=
            getD_set_ne_of_lt (by omega) (fun h => hcc (slot_inj hu hu h).1.symm)
          rw [hpar'_eq, ← hL.mem_iff u hu c' hc']
          constructor
          · rintro ⟨j, hj, heq⟩
            have hjk : j < k := by have := hL.len_le u hu; omega
            rw [hstk'_eq u hu j hjk] at heq
            simp only [hne_uy, false_and, and_false, ↓reduceIte] at heq
            exact ⟨j, by omega, heq⟩
          · rintro ⟨j, hj, heq⟩
            have hj_ne : j ≠ lv := fun h => hcc (heq.symm.trans (by rw [h]))
            have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
            refine ⟨j, by omega, ?_⟩
            rw [hstk'_eq u hu j hjk]
            simp only [hne_uy, false_and, and_false, ↓reduceIte]
            exact heq
      · have hpar'_u : par'.getD (c' * n + u) (n + 1) = par.getD (c' * n + u) (n + 1) :=
          getD_set_ne_of_lt (by omega) (fun h => huv (slot_inj hv hu h).2.symm)
        rw [hpar'_u]
        by_cases huy : u = y
        · subst huy
          rw [hlen'_y hu]
          by_cases hcc : c' = ci
          · rw [hcc]
            have hslot_ci : ci * n + u < chCnt.length := by rw [hch_len]; exact slot_lt_mul hci hu
            have hch'_y : chCnt'.getD (ci * n + u) 0 = chCnt.getD (ci * n + u) 0 - 1 := by
              dsimp only [chCnt']; simp only [hu, ↓reduceIte]
              exact getD_set_eq_of_lt hslot_ci
            rw [hch'_y]
            have hhy := hy_ch hu
            by_cases hch1 : chCnt.getD (ci * n + u) 0 = 1
            · have hp : pushY := ⟨hu, hch1⟩
              simp only [hp, ↓reduceIte]
              constructor
              · intro _; exact ⟨hhy.2, by omega⟩
              · intro _
                refine ⟨ly, by omega, ?_⟩
                rw [hstk'_eq u hu ly (hly_lt hp)]
                simp [hp]
            · have hnp : ¬ pushY := fun h => hch1 h.2
              simp only [hnp, ↓reduceIte]
              have hch_ge : 1 ≤ chCnt.getD (ci * n + u) 0 := hhy.1
              constructor
              · rintro ⟨j, hj, heq⟩
                have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
                rw [hstk'_eq u hu j hjk] at heq
                simp only [hnp, false_and, ↓reduceIte] at heq
                have := ((hL.mem_iff u hu ci hci).mp ⟨j, hj, heq⟩).2
                omega
              · intro h; omega
          · have hch'_y : chCnt'.getD (c' * n + u) 0 = chCnt.getD (c' * n + u) 0 := by
              dsimp only [chCnt']; simp only [hu, ↓reduceIte]
              exact getD_set_ne_of_lt (by omega) (fun h => hcc (slot_inj hu hu h).1.symm)
            rw [hch'_y, ← hL.mem_iff u hu c' hc']
            by_cases hp : pushY
            · simp only [hp, ↓reduceIte]
              constructor
              · rintro ⟨j, hj, heq⟩
                have hjk : j < k := by have := hly_lt hp; omega
                rw [hstk'_eq u hu j hjk] at heq
                by_cases hjly : j = ly
                · simp only [hp, hjly, and_self, ↓reduceIte] at heq
                  exact absurd heq.symm hcc
                · simp only [hp, hjly, true_and, ↓reduceIte] at heq
                  exact ⟨j, by dsimp only [ly] at hj hjly; rw [hly_eq] at hj hjly; omega, heq⟩
              · rintro ⟨j, hj, heq⟩
                have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
                have hj_lt_ly : j < ly := by dsimp only [ly]; rw [hly_eq]; exact hj
                refine ⟨j, by omega, ?_⟩
                rw [hstk'_eq u hu j hjk]
                have hne : ¬ (pushY ∧ u = u ∧ j = ly) := fun h => by omega
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
                exact heq
            · simp only [hp, ↓reduceIte]
              constructor
              · rintro ⟨j, hj, heq⟩
                have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
                rw [hstk'_eq u hu j hjk] at heq
                simp only [hp, false_and, ↓reduceIte] at heq
                exact ⟨j, hj, heq⟩
              · rintro ⟨j, hj, heq⟩
                have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
                refine ⟨j, hj, ?_⟩
                rw [hstk'_eq u hu j hjk]
                simp only [hp, false_and, ↓reduceIte]
                exact heq
        · have hch'_u : chCnt'.getD (c' * n + u) 0 = chCnt.getD (c' * n + u) 0 := by
            dsimp only [chCnt']
            split_ifs with hyn
            · exact getD_set_ne_of_lt (by omega) (fun h => huy (slot_inj hyn hu h).2.symm)
            · rfl
          rw [hch'_u, hlen'_other u hu huv huy, ← hL.mem_iff u hu c' hc']
          constructor
          · rintro ⟨j, hj, heq⟩
            have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
            rw [hstk'_eq u hu j hjk] at heq
            simp only [huy, false_and, and_false, ↓reduceIte] at heq
            exact ⟨j, hj, heq⟩
          · rintro ⟨j, hj, heq⟩
            have hjk : j < k := lt_of_lt_of_le hj (hL.len_le u hu)
            refine ⟨j, hj, ?_⟩
            rw [hstk'_eq u hu j hjk]
            simp only [huy, false_and, and_false, ↓reduceIte]
            exact heq
  exact ⟨hci, hleaf_v.1, hleaf_v.2, hly_lt, hL'⟩

/-- Updating `negStk` and `negTop` during one iteration of `AdjustWeights`: popping `v` when
`W_enc'[v] = bias`, then pushing `y` when `y < n ∧ bias ≤ W_enc[y] ∧ W_enc'[y] < bias`, preserves
`NegListInv` and certifies `negTop₁ < n` before pushing `y`. -/
theorem negListInv_step {n bias y δ negTop : ℕ} {W_enc negStk : List ℕ}
    (hN : NegListInv n bias W_enc negStk negTop)
    (hW_len : W_enc.length = n + 1)
    (htop_pos : 0 < negTop)
    (hy_le : y ≤ n)
    (hy_ne : y ≠ negStk.getD (negTop - 1) n)
    (hδ_le : δ ≤ bias - W_enc.getD (negStk.getD (negTop - 1) n) 0) :
    let v := negStk.getD (negTop - 1) n
    let W' := (W_enc.set v (W_enc.getD v 0 + δ)).set y (W_enc.getD y 0 - δ)
    let top₁ := if W_enc.getD v 0 + δ = bias then negTop - 1 else negTop
    let pushY := y < n ∧ bias ≤ W_enc.getD y 0 ∧ W_enc.getD y 0 - δ < bias
    let negStk' := if pushY then negStk.set top₁ y else negStk
    let top' := if pushY then top₁ + 1 else top₁
    v < n ∧
    W_enc.getD v 0 < bias ∧
    (pushY → top₁ < n) ∧
    NegListInv n bias W' negStk' top' := by
  let v := negStk.getD (negTop - 1) n
  have hv : v < n := hN.vals_lt (negTop - 1) (by omega)
  have hv_neg : W_enc.getD v 0 < bias := (hN.mem_iff v hv).mp ⟨negTop - 1, by omega, rfl⟩
  let W' := (W_enc.set v (W_enc.getD v 0 + δ)).set y (W_enc.getD y 0 - δ)
  let top₁ := if W_enc.getD v 0 + δ = bias then negTop - 1 else negTop
  let pushY : Prop := y < n ∧ bias ≤ W_enc.getD y 0 ∧ W_enc.getD y 0 - δ < bias
  have htop₁_le : top₁ ≤ negTop := by dsimp only [top₁]; split_ifs <;> omega
  have htop₁_lt : pushY → top₁ < n := by
    rintro ⟨hyn, hge, _⟩
    apply card_lt_of_inj_not_mem hyn
      (fun j hj => hN.vals_lt j (by omega))
      (fun j₁ hj₁ j₂ hj₂ hne => hN.vals_inj j₁ (by omega) j₂ (by omega) hne)
    intro j hj heq
    have := (hN.mem_iff y hyn).mp ⟨j, by omega, heq⟩
    omega
  let negStk' := if pushY then negStk.set top₁ y else negStk
  let top' := if pushY then top₁ + 1 else top₁
  have htop'_le : top' ≤ n := by
    dsimp only [top']
    by_cases hp : pushY
    · simp only [hp, ↓reduceIte]; have := htop₁_lt hp; omega
    · simp only [hp, ↓reduceIte]; have := hN.top_le; omega
  have hstk'_eq : ∀ j < top', negStk'.getD j n =
      if pushY ∧ j = top₁ then y else negStk.getD j n := by
    intro j hj
    dsimp only [negStk']
    by_cases hp : pushY
    · simp only [hp, true_and, ↓reduceIte]
      by_cases hjt : j = top₁
      · subst hjt; simp only [↓reduceIte]; exact getD_set_eq_of_lt (by rw [hN.stk_len]; exact htop₁_lt hp)
      · simp only [hjt, ↓reduceIte]
        have hj_lt : j < n := lt_of_lt_of_le hj htop'_le
        exact getD_set_ne_of_lt (by rw [hN.stk_len]; exact hj_lt) (Ne.symm hjt)
    · simp only [hp, false_and, ↓reduceIte]
  have hN' : NegListInv n bias W' negStk' top' := by
    refine ⟨by dsimp only [negStk']; split_ifs <;> simp [hN.stk_len], htop'_le, ?_, ?_, ?_⟩
    · -- `vals_lt`
      intro j hj
      rw [hstk'_eq j hj]
      by_cases hc : pushY ∧ j = top₁
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]; exact hc.1.1
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        have hj1 : j < top₁ := by
          dsimp only [top'] at hj; by_cases hp : pushY
          · simp only [hp, ↓reduceIte] at hj; have : j ≠ top₁ := fun h => hc ⟨hp, h⟩; omega
          · simp only [hp, ↓reduceIte] at hj; exact hj
        exact hN.vals_lt j (by omega)
    · -- `vals_inj`
      intro j₁ hj₁ j₂ hj₂ hne
      rw [hstk'_eq j₁ hj₁, hstk'_eq j₂ hj₂]
      by_cases h1 : pushY ∧ j₁ = top₁
      · have h2 : ¬ (pushY ∧ j₂ = top₁) := fun h => hne (h1.2.trans h.2.symm)
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2)]
        rcases h1 with ⟨hp, rfl⟩
        have hj₂' : j₂ < top₁ := by
          dsimp only [top'] at hj₂; simp only [hp, ↓reduceIte] at hj₂
          have : j₂ ≠ top₁ := fun h => h2 ⟨hp, h⟩; omega
        intro heq
        have := (hN.mem_iff y hp.1).mp ⟨j₂, by omega, heq.symm⟩
        have := hp.2.1; omega
      · by_cases h2 : pushY ∧ j₂ = top₁
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          rcases h2 with ⟨hp, rfl⟩
          have hj₁' : j₁ < top₁ := by
            dsimp only [top'] at hj₁; simp only [hp, ↓reduceIte] at hj₁
            have : j₁ ≠ top₁ := fun h => h1 ⟨hp, h⟩; omega
          intro heq
          have := (hN.mem_iff y hp.1).mp ⟨j₁, by omega, heq⟩
          have := hp.2.1; omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2)]
          have hj₁' : j₁ < top₁ := by
            dsimp only [top'] at hj₁; by_cases hp : pushY
            · simp only [hp, ↓reduceIte] at hj₁; have : j₁ ≠ top₁ := fun h => h1 ⟨hp, h⟩; omega
            · simp only [hp, ↓reduceIte] at hj₁; exact hj₁
          have hj₂' : j₂ < top₁ := by
            dsimp only [top'] at hj₂; by_cases hp : pushY
            · simp only [hp, ↓reduceIte] at hj₂; have : j₂ ≠ top₁ := fun h => h2 ⟨hp, h⟩; omega
            · simp only [hp, ↓reduceIte] at hj₂; exact hj₂
          exact hN.vals_inj j₁ (by omega) j₂ (by omega) hne
    · -- `mem_iff`
      intro u hu
      have hW1_len : (W_enc.set v (W_enc.getD v 0 + δ)).length = n + 1 := by simp [hW_len]
      by_cases huy : u = y
      · subst huy
        have hW'_u : W'.getD u 0 = W_enc.getD u 0 - δ := getD_set_eq_of_lt (by omega)
        rw [hW'_u]
        by_cases hge : bias ≤ W_enc.getD u 0
        · by_cases hlt : W_enc.getD u 0 - δ < bias
          · have hp : pushY := ⟨hu, hge, hlt⟩
            constructor
            · intro _; exact hlt
            · intro _
              have htop'_eq : top' = top₁ + 1 := by dsimp only [top']; simp [hp]
              refine ⟨top₁, by omega, ?_⟩
              rw [hstk'_eq top₁ (by omega)]
              exact ite_eq_left_iff.mpr (fun h => absurd ⟨hp, rfl⟩ h)
          · have hnp : ¬ pushY := fun h => hlt h.2.2
            have htop'_eq : top' = top₁ := by dsimp only [top']; simp [hnp]
            constructor
            · rintro ⟨j, hj, heq⟩
              rw [hstk'_eq j hj] at heq
              have hne_c : ¬ (pushY ∧ j = top₁) := fun h => hnp h.1
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne_c)] at heq
              have := (hN.mem_iff u hu).mp ⟨j, by omega, heq⟩
              omega
            · intro h; exact absurd h hlt
        · have hlt_old : W_enc.getD u 0 < bias := by omega
          have hlt_new : W_enc.getD u 0 - δ < bias := by omega
          have hnp : ¬ pushY := fun h => hge h.2.1
          have htop'_eq : top' = top₁ := by dsimp only [top']; simp [hnp]
          obtain ⟨j, hj, heq⟩ := (hN.mem_iff u hu).mpr hlt_old
          have hj_ne : j ≠ negTop - 1 := fun h => hy_ne (heq.symm.trans (by rw [h]))
          have hj_lt : j < top₁ := by dsimp only [top₁]; split_ifs <;> omega
          constructor
          · intro _; exact hlt_new
          · intro _
            refine ⟨j, by omega, ?_⟩
            have hne_c : ¬ (pushY ∧ j = top₁) := fun h => hnp h.1
            rw [hstk'_eq j (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne_c)]
            exact heq
      · have hW1_u : W'.getD u 0 = (W_enc.set v (W_enc.getD v 0 + δ)).getD u 0 :=
          getD_set_ne_of_lt (by omega) (Ne.symm huy)
        rw [hW1_u]
        by_cases huv : u = v
        · rw [huv]
          have hW'_v : (W_enc.set v (W_enc.getD v 0 + δ)).getD v 0 = W_enc.getD v 0 + δ :=
            getD_set_eq_of_lt (by rw [hW_len]; omega)
          rw [hW'_v]
          have hδ_le_v : δ ≤ bias - W_enc.getD v 0 := hδ_le
          by_cases heqb : W_enc.getD v 0 + δ = bias
          · have htop1 : top₁ = negTop - 1 := by
              dsimp only [top₁]; exact ite_eq_left_iff.mpr (fun h => absurd heqb h)
            constructor
            · rintro ⟨j, hj, heq⟩
              rw [hstk'_eq j hj] at heq
              by_cases hc : pushY ∧ j = top₁
              · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at heq; exact absurd heq.symm (huv ▸ huy)
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at heq
                have hj1 : j < top₁ := by
                  dsimp only [top'] at hj; by_cases hp : pushY
                  · simp only [hp, ↓reduceIte] at hj; have : j ≠ top₁ := fun h => hc ⟨hp, h⟩; omega
                  · simp only [hp, ↓reduceIte] at hj; exact hj
                exact absurd heq (hN.vals_inj j (by omega) (negTop - 1) (by omega) (by omega))
            · intro h; omega
          · have htop1 : top₁ = negTop := by
              dsimp only [top₁]; exact ite_eq_right_iff.mpr (fun h => absurd h heqb)
            have hlt_new : W_enc.getD v 0 + δ < bias := by omega
            constructor
            · intro _; exact hlt_new
            · intro _
              have hj_lt : negTop - 1 < top' := by
                dsimp only [top']; by_cases hp : pushY <;> simp [hp] <;> omega
              refine ⟨negTop - 1, hj_lt, ?_⟩
              rw [hstk'_eq (negTop - 1) hj_lt]
              have hne_c : ¬ (pushY ∧ negTop - 1 = top₁) := fun h => by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne_c)]
        · have hW'_u : (W_enc.set v (W_enc.getD v 0 + δ)).getD u 0 = W_enc.getD u 0 :=
            getD_set_ne_of_lt (by rw [hW_len]; omega) (Ne.symm huv)
          rw [hW'_u, ← hN.mem_iff u hu]
          constructor
          · rintro ⟨j, hj, heq⟩
            rw [hstk'_eq j hj] at heq
            by_cases hc : pushY ∧ j = top₁
            · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at heq; exact absurd heq.symm huy
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at heq
              have hj1 : j < top₁ := by
                dsimp only [top'] at hj; by_cases hp : pushY
                · simp only [hp, ↓reduceIte] at hj; have : j ≠ top₁ := fun h => hc ⟨hp, h⟩; omega
                · simp only [hp, ↓reduceIte] at hj; exact hj
              exact ⟨j, by omega, heq⟩
          · rintro ⟨j, hj, heq⟩
            have hj_ne : j ≠ negTop - 1 := fun h => huv (heq.symm.trans (by rw [h]))
            have hj1 : j < top₁ := by dsimp only [top₁]; split_ifs <;> omega
            have hj' : j < top' := by
              dsimp only [top']; by_cases hp : pushY <;> simp [hp] <;> omega
            refine ⟨j, hj', ?_⟩
            rw [hstk'_eq j hj']
            have hne_c : ¬ (pushY ∧ j = top₁) := fun h => by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne_c)]
            exact heq
  exact ⟨hv, hv_neg, htop₁_lt, hN'⟩

end Arboricity.Choose
