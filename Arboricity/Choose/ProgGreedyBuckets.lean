module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax

/-!
# Doubly-linked bucket lists for greedy set cover (Theorem 6)

This file implements and verifies the `O(1)`-move bucket doubly-linked lists used by the greedy
loop of Algorithm 2 (`Choose`, proof of Theorem 6, Section 5.2: "For each vertex,
count how many groups we would meet for the first time by choosing it. Keep a list of vertices
for each count from `0` to `k`. … Each move takes constant time with linked lists."):

* `BucketsPartialInv` / `BucketsInv`: memory invariant for `(cnt, head, prev, next)` where
  `head[0 .. k]` holds bucket heads (sentinel `n` for empty), `cnt[u] ≤ k` is the bucket of
  vertex `u < n`, and `(prev, next)` form acyclic doubly-linked lists per bucket.
* `bucketPush`: inserts an inactive vertex `u` at the head of bucket `c` in `O(1)` time.
* `bucketUnlink`: removes an active vertex `u` from bucket `c` in `O(1)` time.
* `bucketMoveDown`: decrements `cnt[u]` (`≥ 1`) by `1` and moves `u` to bucket `cnt[u] - 1`
  in `O(1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Choose

/-! ### Bucket doubly-linked list invariant -/

/-- Partial doubly-linked bucket invariant on vertex set `{u < n | active u}` across buckets
`0, …, k`, using sentinel `n` for empty/nil links. Acyclicity is witnessed by a strictly
increasing `rank` along `prev` links. -/
structure BucketsPartialInv (n k : ℕ) (active : ℕ → Prop)
    (cnt head prev next : List ℕ) : Prop where
  cnt_len : cnt.length = n
  head_len : head.length = k + 1
  prev_len : prev.length = n
  next_len : next.length = n
  cnt_le : ∀ u < n, active u → cnt.getD u 0 ≤ k
  head_le : ∀ c ≤ k, head.getD c n ≤ n
  prev_le : ∀ u < n, active u → prev.getD u n ≤ n
  next_le : ∀ u < n, active u → next.getD u n ≤ n
  head_ok : ∀ c ≤ k, head.getD c n < n →
    active (head.getD c n) ∧ cnt.getD (head.getD c n) 0 = c ∧ prev.getD (head.getD c n) n = n
  prev_nil : ∀ u < n, active u → prev.getD u n = n → head.getD (cnt.getD u 0) n = u
  prev_some : ∀ u < n, active u → prev.getD u n < n →
    active (prev.getD u n) ∧ next.getD (prev.getD u n) n = u ∧
    cnt.getD (prev.getD u n) 0 = cnt.getD u 0
  next_some : ∀ u < n, active u → next.getD u n < n →
    active (next.getD u n) ∧ prev.getD (next.getD u n) n = u ∧
    cnt.getD (next.getD u n) 0 = cnt.getD u 0
  acyclic : ∃ rank : ℕ → ℕ, ∀ u < n, active u → prev.getD u n < n →
    rank (prev.getD u n) < rank u

/-- Full doubly-linked bucket invariant where all vertices `0, …, n - 1` are active. -/
def BucketsInv (n k : ℕ) (cnt head prev next : List ℕ) : Prop :=
  BucketsPartialInv n k (fun u => u < n) cnt head prev next

theorem BucketsInv.head_lt_cnt {n k c : ℕ} {cnt head prev next : List ℕ}
    (hb : BucketsInv n k cnt head prev next) (hc : c ≤ k) (h : head.getD c n < n) :
    cnt.getD (head.getD c n) 0 = c :=
  (hb.head_ok c hc h).2.1

theorem BucketsInv.head_eq_nil_cnt_ne {n k c : ℕ} {cnt head prev next : List ℕ}
    (hb : BucketsInv n k cnt head prev next) (_hc : c ≤ k) (h : head.getD c n = n) :
    ∀ u < n, cnt.getD u 0 ≠ c := by
  obtain ⟨rank, hrank⟩ := hb.acyclic
  suffices ∀ r u, u < n → rank u = r → cnt.getD u 0 ≠ c by
    intro u hu; exact this (rank u) u hu rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu hr hcu
    have hple := hb.prev_le u hu hu
    by_cases hpn : prev.getD u n = n
    · have := hb.prev_nil u hu hu hpn
      rw [hcu, h] at this; omega
    · have hplt : prev.getD u n < n := by omega
      have hp := hb.prev_some u hu hu hplt
      have hrlt : rank (prev.getD u n) < r := hr ▸ hrank u hu hu hplt
      exact ih (rank (prev.getD u n)) hrlt (prev.getD u n) hplt rfl (hp.2.2.trans hcu)

theorem bucketsPartialInv_ext {n k : ℕ} {act₁ act₂ : ℕ → Prop}
    {cnt head prev next : List ℕ}
    (heq : ∀ u < n, act₁ u ↔ act₂ u)
    (hb : BucketsPartialInv n k act₁ cnt head prev next) :
    BucketsPartialInv n k act₂ cnt head prev next := by
  refine ⟨hb.cnt_len, hb.head_len, hb.prev_len, hb.next_len,
    fun u hu ha => hb.cnt_le u hu ((heq u hu).mpr ha),
    hb.head_le,
    fun u hu ha => hb.prev_le u hu ((heq u hu).mpr ha),
    fun u hu ha => hb.next_le u hu ((heq u hu).mpr ha),
    fun c hc hh => by
      have h := hb.head_ok c hc hh
      exact ⟨(heq _ hh).mp h.1, h.2⟩,
    fun u hu ha => hb.prev_nil u hu ((heq u hu).mpr ha),
    fun u hu ha hp => by
      have h := hb.prev_some u hu ((heq u hu).mpr ha) hp
      exact ⟨(heq _ hp).mp h.1, h.2⟩,
    fun u hu ha hn => by
      have h := hb.next_some u hu ((heq u hu).mpr ha) hn
      exact ⟨(heq _ hn).mp h.1, h.2⟩,
    ?_⟩
  obtain ⟨rank, hrank⟩ := hb.acyclic
  exact ⟨rank, fun u hu ha => hrank u hu ((heq u hu).mpr ha)⟩

theorem bucketsPartialInv_empty {n k : ℕ} {cnt prev next : List ℕ}
    (hcnt : cnt.length = n) (hprev : prev.length = n) (hnext : next.length = n) :
    BucketsPartialInv n k (fun _ => False) cnt (List.replicate (k + 1) n) prev next := by
  refine ⟨hcnt, by simp, hprev, hnext,
    fun _ _ h => h.elim,
    fun c hc => by rw [List.getD_eq_getElem _ n (by simp; omega), List.getElem_replicate],
    fun _ _ h => h.elim,
    fun _ _ h => h.elim,
    fun c hc hh => by
      rw [List.getD_eq_getElem _ n (by simp; omega), List.getElem_replicate] at hh; omega,
    fun _ _ h => h.elim,
    fun _ _ h => h.elim,
    fun _ _ h => h.elim,
    ⟨fun _ => 0, fun _ _ h => h.elim⟩⟩

theorem getD_set_eq {xs : List ℕ} {i j v d : ℕ} (hi : i < xs.length) :
    (xs.set i v).getD j d = if j = i then v else xs.getD j d := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ d (by simp; exact hj), List.getD_eq_getElem _ d hj]
    by_cases hji : j = i
    · subst hji; simp [List.getElem_set_self]
    · simp [hji, List.getElem_set_ne (Ne.symm hji)]
  · have hji : j ≠ i := by omega
    rw [List.getD_eq_default _ d (by simp; omega), List.getD_eq_default _ d (by omega)]
    simp [hji]

theorem bucketsPartialInv_set_cnt_inactive {n k u val : ℕ} {active : ℕ → Prop}
    {cnt head prev next : List ℕ}
    (hb : BucketsPartialInv n k active cnt head prev next) (hu : u < n) (hnot : ¬ active u) :
    BucketsPartialInv n k active (cnt.set u val) head prev next := by
  have hcl : u < cnt.length := by rw [hb.cnt_len]; exact hu
  have hget : ∀ x, active x → (cnt.set u val).getD x 0 = cnt.getD x 0 := fun x hx => by
    rw [getD_set_eq hcl]
    have hne : x ≠ u := fun heq => hnot (heq ▸ hx)
    simp only [hne, ↓reduceIte]
  refine ⟨by simp [hb.cnt_len], hb.head_len, hb.prev_len, hb.next_len,
    fun x hx ha => by rw [hget x ha]; exact hb.cnt_le x hx ha,
    hb.head_le, hb.prev_le, hb.next_le,
    fun c hc hh => by
      have h := hb.head_ok c hc hh
      exact ⟨h.1, by rw [hget _ h.1]; exact h.2.1, h.2.2⟩,
    fun x hx ha hp => by rw [hget x ha]; exact hb.prev_nil x hx ha hp,
    fun x hx ha hp => by
      have h := hb.prev_some x hx ha hp
      exact ⟨h.1, h.2.1, by rw [hget _ h.1, hget x ha]; exact h.2.2⟩,
    fun x hx ha hn => by
      have h := hb.next_some x hx ha hn
      exact ⟨h.1, h.2.1, by rw [hget _ h.1, hget x ha]; exact h.2.2⟩,
    hb.acyclic⟩

/-! ### Pure transition lemmas for `bucketPush` and `bucketUnlink` -/

theorem bucketsPartialInv_push {n k u c : ℕ} {active : ℕ → Prop}
    {cnt head prev next : List ℕ}
    (hb : BucketsPartialInv n k active cnt head prev next)
    (hu : u < n) (hnot : ¬ active u) (hc : c ≤ k) (hcnt : cnt.getD u 0 = c) :
    let h := head.getD c n
    let head' := head.set c u
    let prev' := if h < n then (prev.set u n).set h u else prev.set u n
    let next' := next.set u h
    BucketsPartialInv n k (fun x => active x ∨ x = u) cnt head' prev' next' := by
  intro h head' prev' next'
  have hhl : c < head.length := by rw [hb.head_len]; omega
  have hpl : u < prev.length := by rw [hb.prev_len]; exact hu
  have hnl : u < next.length := by rw [hb.next_len]; exact hu
  have hh_le : h ≤ n := hb.head_le c hc
  have hh_ne_u : h < n → h ≠ u := fun hlt heq => hnot (heq ▸ (hb.head_ok c hc hlt).1)
  have hprev_len : prev'.length = n := by
    dsimp only [prev']; split_ifs <;> simp [hb.prev_len]
  have hhead_get : ∀ c', head'.getD c' n = if c' = c then u else head.getD c' n :=
    fun _ => getD_set_eq hhl
  have hnext_get : ∀ x, next'.getD x n = if x = u then h else next.getD x n :=
    fun _ => getD_set_eq hnl
  have hprev_get : ∀ x, prev'.getD x n =
      if h < n ∧ x = h then u else if x = u then n else prev.getD x n := by
    intro x
    dsimp only [prev']
    by_cases h1 : h < n
    · simp only [h1, true_and, ↓reduceIte]
      rw [getD_set_eq (by simp [hb.prev_len]; exact h1)]
      by_cases hxh : x = h
      · simp only [hxh, ↓reduceIte]
      · simp only [hxh, ↓reduceIte, getD_set_eq hpl]
    · simp only [h1, false_and, ↓reduceIte, getD_set_eq hpl]
  refine ⟨hb.cnt_len, by simp [head', hb.head_len], hprev_len, by simp [next', hb.next_len],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x hx (ha | rfl)
    · exact hb.cnt_le x hx ha
    · omega
  · intro c' hc'
    rw [hhead_get]; split_ifs
    · omega
    · exact hb.head_le c' hc'
  · rintro x hx (ha | rfl)
    · rw [hprev_get]; split_ifs
      · omega
      · omega
      · exact hb.prev_le x hx ha
    · rw [hprev_get]; split_ifs with h1 h2
      · exact absurd h1.2.symm (hh_ne_u h1.1)
      · exact le_rfl
      · exact absurd rfl h2
  · rintro x hx (ha | rfl)
    · rw [hnext_get]; split_ifs
      · exact hh_le
      · exact hb.next_le x hx ha
    · rw [hnext_get]; simp only [↓reduceIte]; exact hh_le
  · intro c' hc' hh'
    rw [hhead_get] at hh' ⊢
    by_cases hcc : c' = c
    · subst hcc
      simp only [↓reduceIte] at hh' ⊢
      refine ⟨Or.inr trivial, hcnt, ?_⟩
      rw [hprev_get]; split_ifs with h1 h2
      · exact absurd h1.2.symm (hh_ne_u h1.1)
      · rfl
      · exact absurd rfl h2
    · simp only [hcc, ↓reduceIte] at hh' ⊢
      have hok := hb.head_ok c' hc' hh'
      have hne_u : head.getD c' n ≠ u := fun heq => hnot (heq ▸ hok.1)
      have hne_h : h < n → head.getD c' n ≠ h := fun hlt heq => by
        have hch := (hb.head_ok c hc hlt).2.1
        dsimp only [h] at heq
        rw [← heq, hok.2.1] at hch; exact hcc hch
      refine ⟨Or.inl hok.1, hok.2.1, ?_⟩
      rw [hprev_get]
      have hn1 : ¬ (h < n ∧ head.getD c' n = h) := fun h1 => hne_h h1.1 h1.2
      simp only [hn1, hne_u, ↓reduceIte]
      exact hok.2.2
  · rintro x hx (ha | rfl) hpn
    · have hxu : x ≠ u := fun heq => hnot (heq ▸ ha)
      rw [hprev_get] at hpn
      have hnot_h : ¬ (h < n ∧ x = h) := fun h1 => by
        simp only [h1, and_self, ↓reduceIte] at hpn; omega
      simp only [hnot_h, hxu, ↓reduceIte] at hpn
      have hhd := hb.prev_nil x hx ha hpn
      rw [hhead_get]
      split_ifs with hcc
      · rw [hcc] at hhd
        exact absurd ⟨show h < n by dsimp only [h]; rw [hhd]; exact hx, hhd.symm⟩ hnot_h
      · exact hhd
    · rw [hcnt, hhead_get]; simp only [↓reduceIte]
  · rintro x hx (ha | rfl) hplt
    · have hxu : x ≠ u := fun heq => hnot (heq ▸ ha)
      rw [hprev_get] at hplt ⊢
      by_cases h1 : h < n ∧ x = h
      · have hxh := h1.2; subst hxh
        simp only [h1.1, and_self, ↓reduceIte] at hplt ⊢
        refine ⟨Or.inr trivial, ?_, ?_⟩
        · rw [hnext_get]; simp only [↓reduceIte]
        · rw [hcnt]; exact (hb.head_ok c hc h1.1).2.1.symm
      · simp only [h1, hxu, ↓reduceIte] at hplt ⊢
        have hps := hb.prev_some x hx ha hplt
        have hpne : prev.getD x n ≠ u := fun heq => hnot (heq ▸ hps.1)
        refine ⟨Or.inl hps.1, ?_, hps.2.2⟩
        rw [hnext_get]; simp only [hpne, ↓reduceIte]; exact hps.2.1
    · rw [hprev_get] at hplt
      split_ifs at hplt with h1 h2
      · exact absurd h1.2.symm (hh_ne_u h1.1)
      · omega
      · exact absurd rfl h2
  · rintro x hx (ha | rfl) hnlt
    · have hxu : x ≠ u := fun heq => hnot (heq ▸ ha)
      rw [hnext_get] at hnlt ⊢
      simp only [hxu, ↓reduceIte] at hnlt ⊢
      have hns := hb.next_some x hx ha hnlt
      have hqne_u : next.getD x n ≠ u := fun heq => hnot (heq ▸ hns.1)
      have hqne_h : h < n → next.getD x n ≠ h := fun hlt heq => by
        have hph := (hb.head_ok c hc hlt).2.2
        dsimp only [h] at heq
        rw [← heq, hns.2.1] at hph; omega
      refine ⟨Or.inl hns.1, ?_, hns.2.2⟩
      rw [hprev_get]
      have hn1 : ¬ (h < n ∧ next.getD x n = h) := fun h1 => hqne_h h1.1 h1.2
      simp only [hn1, hqne_u, ↓reduceIte]
      exact hns.2.1
    · rw [hnext_get] at hnlt ⊢
      simp only [↓reduceIte] at hnlt ⊢
      have hok := hb.head_ok c hc hnlt
      refine ⟨Or.inl hok.1, ?_, hok.2.1.trans hcnt.symm⟩
      rw [hprev_get]; simp only [hnlt, and_self, ↓reduceIte]
  · obtain ⟨rank, hrank⟩ := hb.acyclic
    refine ⟨fun z => if z = u then 0 else rank z + 1, ?_⟩
    rintro x hx (ha | rfl) hplt
    · have hxu : x ≠ u := fun heq => hnot (heq ▸ ha)
      rw [hprev_get] at hplt ⊢
      by_cases h1 : h < n ∧ x = h
      · have hxh := h1.2; subst hxh
        simp only [h1.1, and_self, ↓reduceIte]
        simp only [hxu, ↓reduceIte]; omega
      · simp only [h1, hxu, ↓reduceIte] at hplt ⊢
        have hps := hb.prev_some x hx ha hplt
        have hpne : prev.getD x n ≠ u := fun heq => hnot (heq ▸ hps.1)
        simp only [hpne, ↓reduceIte]
        have := hrank x hx ha hplt; omega
    · rw [hprev_get] at hplt
      split_ifs at hplt with h1 h2
      · exact absurd h1.2.symm (hh_ne_u h1.1)
      · omega
      · exact absurd rfl h2

theorem bucketsPartialInv_unlink {n k u c : ℕ} {active : ℕ → Prop}
    {cnt head prev next : List ℕ}
    (hb : BucketsPartialInv n k active cnt head prev next)
    (hu : u < n) (hact : active u) (hcnt : cnt.getD u 0 = c) :
    let p := prev.getD u n
    let q := next.getD u n
    let head' := if p = n then head.set c q else head
    let next' := if p = n then next else next.set p q
    let prev' := if q < n then prev.set q p else prev
    BucketsPartialInv n k (fun x => active x ∧ x ≠ u) cnt head' prev' next' := by
  intro p q head' next' prev'
  have hc : c ≤ k := hcnt ▸ hb.cnt_le u hu hact
  have hp_le : p ≤ n := hb.prev_le u hu hact
  have hq_le : q ≤ n := hb.next_le u hu hact
  obtain ⟨rank, hrank⟩ := hb.acyclic
  have hp_ne_u : p < n → p ≠ u := fun hlt heq => by
    have := hrank u hu hact hlt; dsimp only [p] at heq; rw [heq] at this; omega
  have hq_ne_u : q < n → q ≠ u := fun hlt heq => by
    have hns := hb.next_some u hu hact hlt
    have := hrank q hlt hns.1 (by rw [hns.2.1]; exact hu)
    rw [hns.2.1] at this; rw [heq] at this; omega
  have hhead_len : head'.length = k + 1 := by
    dsimp only [head']; split_ifs <;> simp [hb.head_len]
  have hnext_len : next'.length = n := by
    dsimp only [next']; split_ifs <;> simp [hb.next_len]
  have hprev_len : prev'.length = n := by
    dsimp only [prev']; split_ifs <;> simp [hb.prev_len]
  have hhead_get : ∀ c', head'.getD c' n = if p = n ∧ c' = c then q else head.getD c' n := by
    intro c'; dsimp only [head']
    by_cases hpn : p = n
    · simp only [hpn, true_and, ↓reduceIte]
      exact getD_set_eq (by rw [hb.head_len]; omega)
    · simp only [hpn, false_and, ↓reduceIte]
  have hnext_get : ∀ x, next'.getD x n = if p < n ∧ x = p then q else next.getD x n := by
    intro x; dsimp only [next']
    by_cases hpn : p = n
    · simp only [hpn, ↓reduceIte, lt_irrefl, false_and]
    · have hplt : p < n := by omega
      simp only [hpn, hplt, true_and, ↓reduceIte]
      exact getD_set_eq (by rw [hb.next_len]; exact hplt)
  have hprev_get : ∀ x, prev'.getD x n = if q < n ∧ x = q then p else prev.getD x n := by
    intro x; dsimp only [prev']
    by_cases hqlt : q < n
    · simp only [hqlt, true_and, ↓reduceIte]
      exact getD_set_eq (by rw [hb.prev_len]; exact hqlt)
    · simp only [hqlt, false_and, ↓reduceIte]
  refine ⟨hb.cnt_len, hhead_len, hprev_len, hnext_len,
    fun x hx ha => hb.cnt_le x hx ha.1,
    fun c' hc' => by rw [hhead_get]; split_ifs; exact hq_le; exact hb.head_le c' hc',
    fun x hx ha => by rw [hprev_get]; split_ifs; exact hp_le; exact hb.prev_le x hx ha.1,
    fun x hx ha => by rw [hnext_get]; split_ifs; exact hq_le; exact hb.next_le x hx ha.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc' hh'
    rw [hhead_get] at hh' ⊢
    by_cases h1 : p = n ∧ c' = c
    · have hcc := h1.2; subst hcc
      simp only [h1.1, and_self, ↓reduceIte] at hh' ⊢
      have hns := hb.next_some u hu hact hh'
      refine ⟨⟨hns.1, hq_ne_u hh'⟩, hns.2.2.trans hcnt, ?_⟩
      rw [hprev_get]; simp only [hh', and_self, ↓reduceIte]; exact h1.1
    · simp only [h1, ↓reduceIte] at hh' ⊢
      have hok := hb.head_ok c' hc' hh'
      have hne_u : head.getD c' n ≠ u := fun heq => by
        have hp_n : p = n := by dsimp only [p]; rw [← heq]; exact hok.2.2
        have hcc : c' = c := by rw [← hcnt, ← heq]; exact hok.2.1.symm
        exact h1 ⟨hp_n, hcc⟩
      have hne_q : q < n → head.getD c' n ≠ q := fun hlt heq => by
        have hns := hb.next_some u hu hact hlt
        dsimp only [q] at heq
        rw [← heq, hok.2.2] at hns; omega
      refine ⟨⟨hok.1, hne_u⟩, hok.2.1, ?_⟩
      rw [hprev_get]; split_ifs with h2
      · exact absurd h2.2 (hne_q h2.1)
      · exact hok.2.2
  · intro x hx ha hpn
    rw [hprev_get] at hpn
    by_cases h1 : q < n ∧ x = q
    · simp only [h1, and_self, ↓reduceIte] at hpn
      have hns := hb.next_some u hu hact h1.1
      rw [h1.2, hns.2.2, hcnt, hhead_get]; simp only [hpn, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte] at hpn
      have hhd := hb.prev_nil x hx ha.1 hpn
      rw [hhead_get]; split_ifs with h2
      · have hhu := hb.prev_nil u hu hact h2.1
        rw [hcnt] at hhu; rw [h2.2] at hhd
        exact absurd (hhd.symm.trans hhu) ha.2
      · exact hhd
  · intro x hx ha hplt
    rw [hprev_get] at hplt ⊢
    by_cases h1 : q < n ∧ x = q
    · have hxq := h1.2; subst hxq
      simp only [h1.1, and_self, ↓reduceIte] at hplt ⊢
      have hps := hb.prev_some u hu hact hplt
      have hns := hb.next_some u hu hact h1.1
      refine ⟨⟨hps.1, hp_ne_u hplt⟩, ?_, hps.2.2.trans hns.2.2.symm⟩
      rw [hnext_get]; simp only [hplt, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte] at hplt ⊢
      have hps := hb.prev_some x hx ha.1 hplt
      have hrne_u : prev.getD x n ≠ u := fun heq => by
        have hqx : q = x := by dsimp only [q]; rw [← heq]; exact hps.2.1
        exact h1 ⟨hqx ▸ hx, hqx.symm⟩
      have hrne_p : p < n → prev.getD x n ≠ p := fun hlt heq => by
        have hpu := hb.prev_some u hu hact hlt
        dsimp only [p] at heq
        rw [← heq, hps.2.1] at hpu; exact ha.2 hpu.2.1
      refine ⟨⟨hps.1, hrne_u⟩, ?_, hps.2.2⟩
      rw [hnext_get]; split_ifs with h2
      · exact absurd h2.2 (hrne_p h2.1)
      · exact hps.2.1
  · intro x hx ha hnlt
    rw [hnext_get] at hnlt ⊢
    by_cases h1 : p < n ∧ x = p
    · have hxp := h1.2; subst hxp
      simp only [h1.1, and_self, ↓reduceIte] at hnlt ⊢
      have hps := hb.prev_some u hu hact h1.1
      have hns := hb.next_some u hu hact hnlt
      refine ⟨⟨hns.1, hq_ne_u hnlt⟩, ?_, hns.2.2.trans hps.2.2.symm⟩
      rw [hprev_get]; simp only [hnlt, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte] at hnlt ⊢
      have hns := hb.next_some x hx ha.1 hnlt
      have hrne_u : next.getD x n ≠ u := fun heq => by
        have hpx : p = x := by dsimp only [p]; rw [← heq]; exact hns.2.1
        exact h1 ⟨hpx ▸ hx, hpx.symm⟩
      have hrne_q : q < n → next.getD x n ≠ q := fun hlt heq => by
        have hqu := hb.next_some u hu hact hlt
        dsimp only [q] at heq
        rw [← heq, hns.2.1] at hqu; exact ha.2 hqu.2.1
      refine ⟨⟨hns.1, hrne_u⟩, ?_, hns.2.2⟩
      rw [hprev_get]; split_ifs with h2
      · exact absurd h2.2 (hrne_q h2.1)
      · exact hns.2.1
  · refine ⟨rank, fun x hx ha hplt => ?_⟩
    rw [hprev_get] at hplt ⊢
    by_cases h1 : q < n ∧ x = q
    · have hxq := h1.2; subst hxq
      simp only [h1.1, and_self, ↓reduceIte] at hplt ⊢
      have hns := hb.next_some u hu hact h1.1
      have h1r := hrank u hu hact hplt
      have h2r := hrank q h1.1 hns.1 (by rw [hns.2.1]; exact hu)
      rw [hns.2.1] at h2r; dsimp only [p]; omega
    · simp only [h1, ↓reduceIte] at hplt ⊢
      exact hrank x hx ha.1 hplt

/-! ### `bucketPush` procedure -/

/-- Insert vertex `u` at the front of bucket `c` in `(head, prev, next)`. -/
wram_def bucketPush (n, u, c, head, prev, next) {
  h := mem[head + c]
  mem[prev + u] := n
  mem[next + u] := h
  mem[head + c] := u
  if h < n {
    mem[prev + h] := u
  }
  return 0
}

/-- Named input tuple for `bucketPushSpec`. -/
structure ProgBucketPushArgs where
  n : ℕ
  k : ℕ
  u : ℕ
  c : ℕ
  active : ℕ → Prop
  cnt : List ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ

/-- Specification of `bucketPush` without cost. -/
def bucketPushSpec (w : ℕ) : Spec ProgBucketPushArgs where
  pre := fun x args =>
    ⨆ (headA : ℕ) (prevA : ℕ) (nextA : ℕ),
      ⌜args = [x.n, x.u, x.c, headA, prevA, nextA] ∧
        x.u < x.n ∧ ¬ x.active x.u ∧ x.c ≤ x.k ∧ x.cnt.getD x.u 0 = x.c ∧
        BucketsPartialInv x.n x.k x.active x.cnt x.head x.prev x.next ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        x.n < 2 ^ w⌝ *
      Assn.list headA x.head *
      Assn.list prevA x.prev *
      Assn.list nextA x.next
  post := fun x args v =>
    ⨆ (headA : ℕ) (prevA : ℕ) (nextA : ℕ) (head' : List ℕ) (prev' : List ℕ) (next' : List ℕ),
      ⌜args = [x.n, x.u, x.c, headA, prevA, nextA] ∧ v = 0 ∧
        BucketsPartialInv x.n x.k (fun z => x.active z ∨ z = x.u) x.cnt head' prev' next'⌝ *
      Assn.list headA head' *
      Assn.list prevA prev' *
      Assn.list nextA next'

/-- Constant cost of `bucketPush`. -/
def bucketPushCost : ℕ := 50

theorem bucketPush_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some bucketPush) :
    Meets w p f ((bucketPushSpec w).withCost fun _ _ => bucketPushCost) := by
  sep_enter ⟨n, k, u, c, active, cnt, head, prev, next⟩
    with hu hnot hc hcnt hb hheadA hprevA hnextA hnW
  have hhl := hb.head_len
  have hpl := hb.prev_len
  have hnl := hb.next_len
  have hh_eq : head[c]'(by omega) = head.getD c n :=
    (List.getD_eq_getElem head n (by omega)).symm
  have hpush := bucketsPartialInv_push hb hu hnot hc hcnt
  unfold bucketPushCost
  sep_run
  · have hlt : head.getD c n < n := by rw [← hh_eq]; exact hcond
    simp only [hlt, ↓reduceIte] at hpush
    rw [← hh_eq] at hpush
    exact hpush
  · have hnotlt : ¬ (head.getD c n < n) := by rw [← hh_eq]; omega
    simp only [hnotlt, ↓reduceIte] at hpush
    rw [← hh_eq] at hpush
    exact hpush

/-! ### `bucketUnlink` procedure -/

/-- Unlink active vertex `u` from bucket `c` in `(head, prev, next)`. -/
wram_def bucketUnlink (n, u, c, head, prev, next) {
  p := mem[prev + u]
  q := mem[next + u]
  if p == n {
    mem[head + c] := q
  } else {
    mem[next + p] := q
  }
  if q < n {
    mem[prev + q] := p
  }
  return 0
}

/-- Named input tuple for `bucketUnlinkSpec`. -/
structure ProgBucketUnlinkArgs where
  n : ℕ
  k : ℕ
  u : ℕ
  c : ℕ
  active : ℕ → Prop
  cnt : List ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ

/-- Specification of `bucketUnlink` without cost. -/
def bucketUnlinkSpec (w : ℕ) : Spec ProgBucketUnlinkArgs where
  pre := fun x args =>
    ⨆ (headA : ℕ) (prevA : ℕ) (nextA : ℕ),
      ⌜args = [x.n, x.u, x.c, headA, prevA, nextA] ∧
        x.u < x.n ∧ x.active x.u ∧ x.cnt.getD x.u 0 = x.c ∧
        BucketsPartialInv x.n x.k x.active x.cnt x.head x.prev x.next ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        x.n < 2 ^ w⌝ *
      Assn.list headA x.head *
      Assn.list prevA x.prev *
      Assn.list nextA x.next
  post := fun x args v =>
    ⨆ (headA : ℕ) (prevA : ℕ) (nextA : ℕ) (head' : List ℕ) (prev' : List ℕ) (next' : List ℕ),
      ⌜args = [x.n, x.u, x.c, headA, prevA, nextA] ∧ v = 0 ∧
        BucketsPartialInv x.n x.k (fun z => x.active z ∧ z ≠ x.u) x.cnt head' prev' next'⌝ *
      Assn.list headA head' *
      Assn.list prevA prev' *
      Assn.list nextA next'

/-- Constant cost of `bucketUnlink`. -/
def bucketUnlinkCost : ℕ := 60

theorem bucketUnlink_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some bucketUnlink) :
    Meets w p f ((bucketUnlinkSpec w).withCost fun _ _ => bucketUnlinkCost) := by
  sep_enter ⟨n, k, u, c, active, cnt, head, prev, next⟩
    with hu hact hcnt hb hheadA hprevA hnextA hnW
  have hhl := hb.head_len
  have hpl := hb.prev_len
  have hnl := hb.next_len
  have hc : c ≤ k := hcnt ▸ hb.cnt_le u hu hact
  have hp_le : prev.getD u n ≤ n := hb.prev_le u hu hact
  have hq_le : next.getD u n ≤ n := hb.next_le u hu hact
  have hp_eq : prev[u]'(by omega) = prev.getD u n :=
    (List.getD_eq_getElem prev n (by omega)).symm
  have hq_eq : next[u]'(by omega) = next.getD u n :=
    (List.getD_eq_getElem next n (by omega)).symm
  have hunl := bucketsPartialInv_unlink hb hu hact hcnt
  unfold bucketUnlinkCost
  sep_run
  · have hp_n : prev.getD u n = n := by rw [← hp_eq]; exact hcond
    have hq_lt : next.getD u n < n := by rw [← hq_eq]; exact hcond_1
    simp only [hp_n, hq_lt, ↓reduceIte] at hunl
    rw [hcond, hq_eq]; exact hunl
  · have hp_n : prev.getD u n = n := by rw [← hp_eq]; exact hcond
    have hq_not : ¬ (next.getD u n < n) := by rw [← hq_eq]; omega
    simp only [hp_n, hq_not, ↓reduceIte] at hunl
    rw [hq_eq]; exact hunl
  · have hp_ne : prev.getD u n ≠ n := by rw [← hp_eq]; exact hcond
    have hq_lt : next.getD u n < n := by rw [← hq_eq]; exact hcond_1
    simp only [hp_ne, hq_lt, ↓reduceIte] at hunl
    rw [hp_eq, hq_eq]; exact hunl
  · have hp_ne : prev.getD u n ≠ n := by rw [← hp_eq]; exact hcond
    have hq_not : ¬ (next.getD u n < n) := by rw [← hq_eq]; omega
    simp only [hp_ne, hq_not, ↓reduceIte] at hunl
    rw [hp_eq, hq_eq]; exact hunl

/-! ### `bucketMoveDown` procedure -/

/-- Decrement `cnt[u]` by `1` (requiring `1 ≤ cnt[u]`) and move `u` to bucket `cnt[u] - 1`. -/
wram_def bucketMoveDown (unlinkP pushP : ℕ) (n, u, cnt, head, prev, next) {
  c := mem[cnt + u]
  x := unlinkP(n, u, c, head, prev, next)
  c1 := c - 1
  mem[cnt + u] := c1
  x := pushP(n, u, c1, head, prev, next)
  return 0
}

/-- Named input tuple for `bucketMoveDownSpec`. -/
structure ProgBucketMoveArgs where
  n : ℕ
  k : ℕ
  u : ℕ
  cnt : List ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ

/-- Specification of `bucketMoveDown` without cost. -/
def bucketMoveDownSpec (w : ℕ) : Spec ProgBucketMoveArgs where
  pre := fun x args =>
    ⨆ (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ),
      ⌜args = [x.n, x.u, cntA, headA, prevA, nextA] ∧
        x.u < x.n ∧ 1 ≤ x.cnt.getD x.u 0 ∧
        BucketsInv x.n x.k x.cnt x.head x.prev x.next ∧
        cntA + x.n < 2 ^ w ∧ headA + x.k + 1 < 2 ^ w ∧
        prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        x.n + 2 < 2 ^ w⌝ *
      Assn.list cntA x.cnt *
      Assn.list headA x.head *
      Assn.list prevA x.prev *
      Assn.list nextA x.next
  post := fun x args v =>
    ⨆ (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ)
      (head' : List ℕ) (prev' : List ℕ) (next' : List ℕ),
      ⌜args = [x.n, x.u, cntA, headA, prevA, nextA] ∧ v = 0 ∧
        BucketsInv x.n x.k (x.cnt.set x.u (x.cnt.getD x.u 0 - 1)) head' prev' next'⌝ *
      Assn.list cntA (x.cnt.set x.u (x.cnt.getD x.u 0 - 1)) *
      Assn.list headA head' *
      Assn.list prevA prev' *
      Assn.list nextA next'

/-- Constant cost of `bucketMoveDown`. -/
def bucketMoveDownCost : ℕ := 160

theorem bucketMoveDown_meets {w : ℕ} {p : Program} {f unlinkP pushP : ℕ}
    (hproc : p.procs[f]? = some (bucketMoveDown unlinkP pushP))
    (hunlink : Meets w p unlinkP ((bucketUnlinkSpec w).withCost fun _ _ => bucketUnlinkCost))
    (hpush : Meets w p pushP ((bucketPushSpec w).withCost fun _ _ => bucketPushCost)) :
    Meets w p f ((bucketMoveDownSpec w).withCost fun _ _ => bucketMoveDownCost) := by
  sep_enter ⟨n, k, u, cnt, head, prev, next⟩
    with hu hpos hb hcntA hheadA hprevA hnextA hnW
  have hcl := hb.cnt_len
  have hcle : cnt.getD u 0 ≤ k := hb.cnt_le u hu hu
  have hc_eq : cnt[u]'(by omega) = cnt.getD u 0 :=
    (List.getD_eq_getElem cnt 0 (by omega)).symm
  have hb0 : BucketsPartialInv n k (fun z => z < n) cnt head prev next := hb
  sep_step
  sep_step from (⟨n, k, u, cnt.getD u 0, fun z => z < n, cnt, head, prev, next⟩ :
    ProgBucketUnlinkArgs) with _ hb1
  sep_step; sep_step
  have hc1_eq : c1 = cnt.getD u 0 - 1 := by rw [hc1, hc_eq]
  rw [hc1_eq] at *
  have hb2 : BucketsPartialInv n k (fun z => z < n ∧ z ≠ u)
      (cnt.set u (cnt.getD u 0 - 1)) head' prev' next' :=
    bucketsPartialInv_set_cnt_inactive hb1 hu (fun h => h.2 rfl)
  have hcnt_u : (cnt.set u (cnt.getD u 0 - 1)).getD u 0 = cnt.getD u 0 - 1 := by
    rw [getD_set_eq (by omega)]; simp only [↓reduceIte]
  sep_step from (⟨n, k, u, cnt.getD u 0 - 1, fun z => z < n ∧ z ≠ u,
    cnt.set u (cnt.getD u 0 - 1), head', prev', next'⟩ : ProgBucketPushArgs) with hb3
  have hb4 : BucketsInv n k (cnt.set u (cnt.getD u 0 - 1)) head'_1 prev'_1 next'_1 :=
    bucketsPartialInv_ext (fun z hz => by
      constructor
      · intro _; exact hz
      · intro _; by_cases hzu : z = u; exact Or.inr hzu; exact Or.inl ⟨hz, hzu⟩) hb3
  sep_run
  · unfold bucketMoveDownCost bucketUnlinkCost bucketPushCost; omega

end Arboricity.Choose
