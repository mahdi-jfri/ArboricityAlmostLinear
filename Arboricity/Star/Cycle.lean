module

public import Arboricity.Star.OptAndRecover

/-!
# Oriented cycles of a new color (Lemma 3.4 setup)

This file extracts any cycle of a new color `i` into an oriented cycle `DirectedCycle` with
distinct vertices `v_0, …, v_{p-1}` and distinct edges `e_0, …, e_{p-1}` directed from `v_a` to
`v_{(a + 1) % p}`, and proves that all edges of the cycle are old edges and at least one changed
color (`c (e_a) ≠ i`). This is the first half of the proof of Lemma 3.4
(Section 3.3).
-/

namespace Arboricity

namespace Star

open Multigraph

@[expose] public section

/-- An oriented cycle of new color `i` with `p ≥ 2` distinct vertices `v 0, …, v (p - 1)` and
`p` distinct edges `e 0, …, e (p - 1)`, where `e a` joins `v a` and `v ((a + 1) % p)` and has
tail `v a`. -/
structure DirectedCycle (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (t : ℕ → Option ℕ) (i : ℕ) where
  p : ℕ
  hp : 2 ≤ p
  v : ℕ → ℕ
  e : ℕ → ℕ
  v_inj : ∀ a < p, ∀ b < p, v a = v b → a = b
  e_inj : ∀ a < p, ∀ b < p, e a = e b → a = b
  e_lt : ∀ a < p, e a < H.m
  e_color : ∀ a < p, recoverColor H k r c t (e a) = i
  e_joins : ∀ a < p, H.Joins (e a) (v a) (v ((a + 1) % p))
  e_tail : ∀ a < p, t (e a) = some (v a)

end

public section

lemma mod_next_prev {p a : ℕ} (hp : 2 ≤ p) (ha : a < p) :
    ((a + p - 1) % p + 1) % p = a := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : (0 + p - 1) % p = p - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : (a + p - 1) % p = a - 1 := by
      have : a + p - 1 = (a - 1) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ha]

lemma mod_prev_next {p a : ℕ} (hp : 2 ≤ p) (ha : a < p) :
    ((a + 1) % p + p - 1) % p = a := by
  by_cases hlast : a + 1 = p
  · rw [hlast, Nat.mod_self, zero_add]
    have hlt : p - 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt : a + 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : a + 1 + p - 1 = a + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Extract an oriented `DirectedCycle` from any cycle in `{e | recoverColor H k r c t e = i}`
(paragraph 1 of the proof of Lemma 3.4). -/
lemma exists_directedCycle_of_isCycle {H : Multigraph} (hH : H.IsValid)
    {k r i : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r})
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    (hi : 1 ≤ i) {u : ℕ} {steps : List (ℕ × ℕ)}
    (hcyc : H.IsCycle {e | recoverColor H k r c t e = i} u steps) :
    Nonempty (DirectedCycle H k r c t i) := by
  rcases hcyc with ⟨hw, hcard2, hndV⟩
  have h33 := lemma_3_3 hH hc ht
  let p := steps.length
  have hp : 2 ≤ p := by
    have h1 : (steps.map Prod.fst).toFinset.card ≤ (steps.map Prod.fst).length :=
      List.toFinset_card_le _
    rw [List.length_map] at h1
    omega
  have hne_nil : steps ≠ [] := by intro h; simp [p, h] at hp
  let v0 : ℕ → ℕ := fun a => walkVert u steps a
  let e0 : ℕ → ℕ := fun a => (steps.getD a (0, 0)).1
  have hv0_eq_snd : ∀ a < p, v0 a = (steps[(a + p - 1) % p]'(Nat.mod_lt _ (by omega))).2 := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      have hidx : (0 + p - 1) % p = p - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hidx]
      have hlast : (steps.getLast hne_nil).2 = u := isWalk_getLast_snd hw hne_nil
      rw [List.getLast_eq_getElem] at hlast
      simpa [v0, walkVert_zero, p] using hlast.symm
    · have hidx : (a + p - 1) % p = a - 1 := by
        have : a + p - 1 = (a - 1) + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hidx]
      have h1 : a = (a - 1) + 1 := by omega
      dsimp only [v0]
      conv_lhs => rw [h1]
      exact walkVert_succ_eq_snd u steps (by omega)
  have hv0_inj : ∀ a < p, ∀ b < p, v0 a = v0 b → a = b := by
    intro a ha b hb heq
    rw [hv0_eq_snd a ha, hv0_eq_snd b hb] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hndV
    have h1 : ((a + p - 1) % p) = ((b + p - 1) % p) := by
      have := @hinj ⟨(a + p - 1) % p, by simp [p]; exact Nat.mod_lt _ (by omega)⟩
        ⟨(b + p - 1) % p, by simp [p]; exact Nat.mod_lt _ (by omega)⟩ (by simpa using heq)
      simpa using this
    have := congrArg (fun x => (x + 1) % p) h1
    rwa [mod_next_prev hp ha, mod_next_prev hp hb] at this
  have he0_joins : ∀ a < p, H.Joins (e0 a) (v0 a) (v0 ((a + 1) % p)) := by
    intro a ha
    have hstep := isWalk_step_joins hw ha
    have he0_eq : e0 a = (steps[a]'ha).1 := by
      simp only [e0, List.getD_eq_getElem _ _ ha]
    rw [he0_eq]
    by_cases hlast : a + 1 = p
    · rw [hlast, Nat.mod_self]
      have hwl : walkVert u steps (a + 1) = u := by rw [hlast]; exact walkVert_length hw
      rwa [hwl] at hstep
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact hstep
  have he0_lt : ∀ a < p, e0 a < H.m := fun a ha => joins_lt (he0_joins a ha)
  have he0_col : ∀ a < p, recoverColor H k r c t (e0 a) = i := by
    intro a ha
    have hmem : steps[a]'ha ∈ steps := List.getElem_mem ha
    have he0_eq : e0 a = (steps[a]'ha).1 := by simp only [e0, List.getD_eq_getElem _ _ ha]
    rw [he0_eq]
    exact (isWalk_edge_mem hw hmem).1
  have he0_inj : ∀ a < p, ∀ b < p, e0 a = e0 b → a = b := by
    intro a ha b hb heq
    by_contra hne
    by_cases hp2 : p = 2
    · have h01 : e0 0 = e0 1 := by
        have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq
        · exact heq.symm
      have hsub : (steps.map Prod.fst).toFinset ⊆ {e0 0} := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
        have hidx2 : idx = 0 ∨ idx = 1 := by omega
        have heq_idx : (steps[idx]'hidx).1 = e0 idx := by
          simp only [e0, List.getD_eq_getElem _ _ hidx]
        rw [Finset.mem_singleton, heq_idx]
        rcases hidx2 with rfl | rfl
        · rfl
        · exact h01.symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    · have hp3 : 3 ≤ p := by omega
      have hj1 := he0_joins a ha
      have hj2 := he0_joins b hb
      rw [heq] at hj1
      rcases joins_eq_or_eq hj1 hj2 with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hne (hv0_inj a ha b hb h1)
      · have ha1 : a = (b + 1) % p := hv0_inj a ha _ (Nat.mod_lt _ (by omega)) h1
        have hb1 : (a + 1) % p = b := hv0_inj _ (Nat.mod_lt _ (by omega)) b hb h2
        have hmod : (b + 2) % p = b := by
          calc (b + 2) % p = ((b + 1) + 1) % p := rfl
            _ = ((b + 1) % p + 1) % p := by rw [Nat.mod_add_mod]
            _ = (a + 1) % p := by rw [← ha1]
            _ = b := hb1
        by_cases hlt : b + 2 < p
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub_lt : b + 2 - p < p := by omega
          have heq2 : b + 2 = (b + 2 - p) + p := by omega
          have hsub : (b + 2) % p = b + 2 - p := by
            conv_lhs => rw [heq2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          rw [hsub] at hmod; omega
  -- Given an unoriented cycle `(v, e)` where `t (e 0) = some (v 0)`, orient every edge `e a`
  have orient : ∀ (v e : ℕ → ℕ),
      (∀ a < p, ∀ b < p, v a = v b → a = b) →
      (∀ a < p, ∀ b < p, e a = e b → a = b) →
      (∀ a < p, e a < H.m) →
      (∀ a < p, recoverColor H k r c t (e a) = i) →
      (∀ a < p, H.Joins (e a) (v a) (v ((a + 1) % p))) →
      t (e 0) = some (v 0) →
      Nonempty (DirectedCycle H k r c t i) := by
    intro v e hvinj heinj helt hcol hjoins ht0
    have htail_mem : ∀ a < p, t (e a) = some (v a) ∨ t (e a) = some (v ((a + 1) % p)) := by
      intro a ha
      have hne0 : recoverColor H k r c t (e a) ≠ 0 := by rw [hcol a ha]; omega
      have hsome : t (e a) ≠ none := fun hn => hne0 ((h33.2.1 (e a) (helt a ha)).mpr hn)
      rcases Option.ne_none_iff_exists'.mp hsome with ⟨w, hw⟩
      have hmeet := (ht.2.1 (e a) (helt a ha) w hw).1
      rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩ <;>
        rcases joins_iff_endpoints.mp (hjoins a ha) with ⟨_, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩
      · left; rw [hw, ← h1, ← ha1]
      · right; rw [hw, ← h1, ← ha2]
      · right; rw [hw, ← h2, ← ha2]
      · left; rw [hw, ← h2, ← ha1]
    have hsurj : ∀ a < p, ∃ b < p, t (e b) = some (v a) := by
      let tailIdx : ℕ → ℕ := fun b => if t (e b) = some (v b) then b else (b + 1) % p
      have htailIdx_eq : ∀ b < p, t (e b) = some (v (tailIdx b)) := by
        intro b hb
        dsimp only [tailIdx]
        split_ifs with h1
        · exact h1
        · exact (htail_mem b hb).resolve_left h1
      have hmaps : Set.MapsTo tailIdx (Finset.range p) (Finset.range p) := by
        intro b hb
        have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
        simp only [Finset.mem_coe, Finset.mem_range, tailIdx]
        split_ifs
        · exact hb'
        · exact Nat.mod_lt _ (by omega)
      have hinj : Set.InjOn tailIdx (Finset.range p) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hb₁' := Finset.mem_range.mp (Finset.mem_coe.mp hb₁)
        have hb₂' := Finset.mem_range.mp (Finset.mem_coe.mp hb₂)
        have ht₁ := htailIdx_eq b₁ hb₁'
        have ht₂ := htailIdx_eq b₂ hb₂'
        rw [heq] at ht₁
        have he_eq : e b₁ = e b₂ :=
          h33.2.2.2.1 (e b₁) (helt b₁ hb₁') (e b₂) (helt b₂ hb₂') (v (tailIdx b₂)) ht₁ ht₂
            ((hcol b₁ hb₁').trans (hcol b₂ hb₂').symm)
        exact heinj b₁ hb₁' b₂ hb₂' he_eq
      have hbij := Finset.surjOn_of_injOn_of_card_le tailIdx hmaps hinj le_rfl
      intro a ha
      obtain ⟨b, hb, hba⟩ := hbij (Finset.mem_coe.mpr (Finset.mem_range.mpr ha))
      have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      exact ⟨b, hb', hba ▸ htailIdx_eq b hb'⟩
    have hall : ∀ a < p, t (e a) = some (v a) := by
      intro a
      induction a with
      | zero => intro _; exact ht0
      | succ a' ih =>
        intro hsucc
        have ha' : a' < p := by omega
        have hprev := ih ha'
        obtain ⟨b, hb, htb⟩ := hsurj (a' + 1) hsucc
        have hb_cases : b = a' + 1 ∨ b = a' := by
          rcases htail_mem b hb with h1 | h2
          · rw [htb, Option.some.injEq] at h1
            exact Or.inl (hvinj b hb (a' + 1) hsucc h1.symm)
          · rw [htb, Option.some.injEq] at h2
            have hmod := hvinj _ (Nat.mod_lt _ (by omega)) (a' + 1) hsucc h2.symm
            have hprev_eq := congrArg (fun x => (x + p - 1) % p) hmod
            rw [mod_prev_next hp hb] at hprev_eq
            have hrhs : (a' + 1 + p - 1) % p = a' := by
              have : a' + 1 + p - 1 = a' + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha']
            exact Or.inr (hprev_eq.trans hrhs)
        rcases hb_cases with rfl | hba
        · exact htb
        · exfalso
          rw [hba, hprev, Option.some.injEq] at htb
          have := hvinj a' ha' (a' + 1) hsucc htb
          omega
    exact ⟨⟨p, hp, v, e, hvinj, heinj, helt, hcol, hjoins, hall⟩⟩
  have hne0 : recoverColor H k r c t (e0 0) ≠ 0 := by rw [he0_col 0 (by omega)]; omega
  have hsome0 : t (e0 0) ≠ none := fun hn => hne0 ((h33.2.1 (e0 0) (he0_lt 0 (by omega))).mpr hn)
  rcases Option.ne_none_iff_exists'.mp hsome0 with ⟨w0, hw0⟩
  have h0_cases : t (e0 0) = some (v0 0) ∨ t (e0 0) = some (v0 1) := by
    have hmeet := (ht.2.1 (e0 0) (he0_lt 0 (by omega)) w0 hw0).1
    have hj0 := he0_joins 0 (by omega)
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < p)] at hj0
    rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩ <;>
      rcases joins_iff_endpoints.mp hj0 with ⟨_, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩
    · left; rw [hw0, ← h1, ← ha1]
    · right; rw [hw0, ← h1, ← ha2]
    · right; rw [hw0, ← h2, ← ha2]
    · left; rw [hw0, ← h2, ← ha1]
  rcases h0_cases with ht0 | ht1
  · exact orient v0 e0 hv0_inj he0_inj he0_lt he0_col he0_joins ht0
  · let v' : ℕ → ℕ := fun a => v0 ((p + 1 - a) % p)
    let e' : ℕ → ℕ := fun a => e0 ((p - a) % p)
    refine orient v' e' ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha b hb heq
      have hm := hv0_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
      by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1
      · have ha' : (p + 1 - a) % p = 1 - a := by
          have : p + 1 - a = (1 - a) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb' : (p + 1 - b) % p = 1 - b := by
          have : p + 1 - b = (1 - b) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ha', hb'] at hm; omega
      · have ha' : (p + 1 - a) % p = 1 - a := by
          have : p + 1 - a = (1 - a) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb' : (p + 1 - b) % p = p + 1 - b := Nat.mod_eq_of_lt (by omega)
        rw [ha', hb'] at hm; omega
      · have ha' : (p + 1 - a) % p = p + 1 - a := Nat.mod_eq_of_lt (by omega)
        have hb' : (p + 1 - b) % p = 1 - b := by
          have : p + 1 - b = (1 - b) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ha', hb'] at hm; omega
      · have ha' : (p + 1 - a) % p = p + 1 - a := Nat.mod_eq_of_lt (by omega)
        have hb' : (p + 1 - b) % p = p + 1 - b := Nat.mod_eq_of_lt (by omega)
        rw [ha', hb'] at hm; omega
    · intro a ha b hb heq
      have hm := he0_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro a _; exact he0_lt _ (Nat.mod_lt _ (by omega))
    · intro a _; exact he0_col _ (Nat.mod_lt _ (by omega))
    · intro a ha
      have hj := joins_symm (he0_joins ((p - a) % p) (Nat.mod_lt _ (by omega)))
      have h1 : ((p - a) % p + 1) % p = (p + 1 - a) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have h2 : (p + 1 - (a + 1) % p) % p = (p - a) % p := by
        by_cases hlast : a + 1 = p
        · rw [hlast, Nat.mod_self, Nat.sub_zero]
          have hL : (p + 1) % p = 1 := by
            have : p + 1 = 1 + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hR : (p - a) % p = 1 := by
            have : p - a = 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hL, hR]
        · have hlt : a + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt]
          congr 1; omega
      rw [h1] at hj
      simpa only [v', e', h2] using hj
    · simp only [v', e', Nat.sub_zero, Nat.mod_self]
      have h1 : (p + 1) % p = 1 := by
        have : p + 1 = 1 + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rwa [h1]

lemma DirectedCycle.v_ne_root {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    (C : DirectedCycle H k r c t i) {a : ℕ} (ha : a < C.p) : C.v a ≠ r :=
  (ht.2.1 (C.e a) (C.e_lt a ha) (C.v a) (C.e_tail a ha)).2

lemma DirectedCycle.v_lt {H : Multigraph} (hH : H.IsValid) {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i) {a : ℕ} (ha : a < C.p) :
    C.v a < H.n :=
  joins_left_lt hH (C.e_joins a ha)

lemma DirectedCycle.e_isOld {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t)
    (C : DirectedCycle H k r c t i) {a : ℕ} (ha : a < C.p) :
    IsOldEdge H r (C.e a) := by
  have hC := C.hp
  refine ⟨C.e_lt a ha, fun hmeet => ?_⟩
  rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩ <;>
    rcases joins_iff_endpoints.mp (C.e_joins a ha) with ⟨_, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩
  · exact C.v_ne_root ht ha (ha1.trans h1)
  · exact C.v_ne_root ht (Nat.mod_lt _ (by omega)) (ha2.trans h1)
  · exact C.v_ne_root ht (Nat.mod_lt _ (by omega)) (ha2.trans h2)
  · exact C.v_ne_root ht ha (ha1.trans h2)

/-- Because old color `i` formed a forest, at least one edge of `C` changed color. -/
lemma DirectedCycle.exists_changed {H : Multigraph} {k r i : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) (hi1 : 1 ≤ i) (hik : i ≤ k)
    {t : ℕ → Option ℕ} (C : DirectedCycle H k r c t i) :
    ∃ a < C.p, c (C.e a) ≠ i := by
  have hC := C.hp
  by_contra hall
  push Not at hall
  have hwalk_from : ∀ m (hm : m ≤ C.p),
      H.IsWalk {e | c e = i} (C.v ((C.p - m) % C.p))
        ((List.range' (C.p - m) m).map fun a => (C.e a, C.v ((a + 1) % C.p)))
        (C.v 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.mod_self, List.range'_zero, List.map_nil]
      exact .nil _
    | succ m' ih =>
      intro hm
      have ha : C.p - (m' + 1) < C.p := by omega
      have hsucc : C.p - (m' + 1) + 1 = C.p - m' := by omega
      rw [List.range'_succ, List.map_cons, Nat.mod_eq_of_lt ha, hsucc]
      exact .cons (hall _ ha) (by simpa [hsucc] using C.e_joins _ ha) (ih (by omega))
  have hw := hwalk_from C.p le_rfl
  simp only [Nat.sub_self, Nat.zero_mod] at hw
  let steps := (List.range' 0 C.p).map fun a => (C.e a, C.v ((a + 1) % C.p))
  have hcard : 2 ≤ (steps.map Prod.fst).toFinset.card := by
    have hnd : (steps.map Prod.fst).Nodup := by
      rw [List.map_map]
      refine (List.nodup_range' (s := 0) (n := C.p)).map_on fun a ha b hb heq => ?_
      have ha' : a < C.p := by simp only [List.mem_range'] at ha; omega
      have hb' : b < C.p := by simp only [List.mem_range'] at hb; omega
      exact C.e_inj a ha' b hb' heq
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range']
    exact C.hp
  have hndV : (steps.map Prod.snd).Nodup := by
    rw [List.map_map]
    refine (List.nodup_range' (s := 0) (n := C.p)).map_on fun a ha b hb heq => ?_
    have ha' : a < C.p := by simp only [List.mem_range'] at ha; omega
    have hb' : b < C.p := by simp only [List.mem_range'] at hb; omega
    have hm := C.v_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
    have := congrArg (fun x => (x + C.p - 1) % C.p) hm
    rwa [mod_prev_next C.hp ha', mod_prev_next C.hp hb'] at this
  exact hc.1.2 i hi1 hik (C.v 0) steps ⟨hw, hcard, hndV⟩

end

end Star

end Arboricity
