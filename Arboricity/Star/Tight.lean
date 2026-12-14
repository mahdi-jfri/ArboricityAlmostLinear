module

public import Arboricity.Star.Forest
import Mathlib.Logic.Relation

/-!
# Lemma 3.5 and correctness of Theorem 3

This file proves:

* `isDirectedOldWalk_iff_reflTransGen` and `mem_reachableSet_iff`: equivalence between
  `IsDirectedOldWalk` and `Relation.ReflTransGen (DirectedOldStep H r t)`, characterizing
  `reachableSet H r t` directly for breadth-first search implementations;
* **Lemma 3.5** (`lemma_3_5`, Section 3.4): `S = tightSet H r t` contains `r`
  and both endpoints of every uncolored edge (with `S = {r}` if none is uncolored), `S` is tight,
  and `recoverColor H k r c t` maximizes the number of colored edges at `r` among all partial
  colorings of `H` with `k` colors that color every edge of `H - r`;
* **Correctness of Theorem 3**:
  - `star_correct_flow`: for any `S : StarNetwork H k r c` and any integral minimum-cost flow
    `f` of `S`, the recovered coloring and tight set satisfy `H.IsStarAnswer k r c' T`;
  - `star_correct_large_k`: when `H.m ≤ k`, `trivialColoring H` and `trivialTightSet r` satisfy
    `H.IsStarAnswer k r (trivialColoring H) (trivialTightSet r)`.
-/

namespace Arboricity

namespace Star

open Multigraph

/-! ### Directed old walks and `reachableSet` characterization -/

public section

lemma isDirectedOldWalk_append {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u v w : ℕ} {s₁ s₂ : List (ℕ × ℕ)}
    (h1 : IsDirectedOldWalk H r t u s₁ v) (h2 : IsDirectedOldWalk H r t v s₂ w) :
    IsDirectedOldWalk H r t u (s₁ ++ s₂) w := by
  induction h1 with
  | nil _ => exact h2
  | cons he hn ht hj _ ih => exact .cons he hn ht hj (ih h2)

lemma isDirectedOldWalk_take {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : IsDirectedOldWalk H r t u steps v)
    {i : ℕ} (hi : i ≤ steps.length) :
    IsDirectedOldWalk H r t u (steps.take i) (walkVert u steps i) := by
  induction hw generalizing i with
  | nil u =>
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    exact .nil u
  | cons he hn ht hj _ ih =>
    cases i with
    | zero => exact .nil _
    | succ i' => exact .cons he hn ht hj (ih (Nat.le_of_succ_le_succ hi))

lemma isDirectedOldWalk_drop {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : IsDirectedOldWalk H r t u steps v)
    {i : ℕ} (hi : i ≤ steps.length) :
    IsDirectedOldWalk H r t (walkVert u steps i) (steps.drop i) v := by
  induction hw generalizing i with
  | nil u =>
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    exact .nil u
  | cons he hn ht hj rest ih =>
    cases i with
    | zero => exact .cons he hn ht hj rest
    | succ i' => exact ih (Nat.le_of_succ_le_succ hi)

lemma isDirectedOldWalk_walkVert_length {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : IsDirectedOldWalk H r t u steps v) :
    walkVert u steps steps.length = v := by
  induction hw with
  | nil _ => rfl
  | cons _ _ _ _ _ ih => exact ih

lemma isDirectedOldWalk_step {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : IsDirectedOldWalk H r t u steps v)
    {i : ℕ} (hi : i < steps.length) :
    (steps[i]'hi).1 < H.m ∧ ¬ H.IsMeeting {r} (steps[i]'hi).1 ∧
      t (steps[i]'hi).1 = some (walkVert u steps i) ∧
      H.Joins (steps[i]'hi).1 (walkVert u steps i) (walkVert u steps (i + 1)) := by
  induction hw generalizing i with
  | nil _ => exact absurd hi (Nat.not_lt_zero _)
  | cons he hn ht hj _ ih =>
    cases i with
    | zero => exact ⟨he, hn, ht, hj⟩
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

lemma isDirectedOldWalk_end_lt_ne_root {H : Multigraph} (hH : H.IsValid) {r : ℕ}
    {t : ℕ → Option ℕ} {u w : ℕ} {steps : List (ℕ × ℕ)}
    (hw : IsDirectedOldWalk H r t u steps w) (hu_lt : u < H.n) (hu_ne : u ≠ r) :
    w < H.n ∧ w ≠ r := by
  induction hw with
  | nil _ => exact ⟨hu_lt, hu_ne⟩
  | @cons a b _ e _ he hn _ hj _ ih =>
    have hb_lt : b < H.n := joins_right_lt hH hj
    have hb_ne : b ≠ r := fun hbr => hn (hbr ▸ joins_isMeeting_right hj)
    exact ih hb_lt hb_ne

/-- `IsDirectedOldWalk` existence is equivalent to `Relation.ReflTransGen (DirectedOldStep H r t)`. -/
lemma isDirectedOldWalk_iff_reflTransGen {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ} {u w : ℕ} :
    (∃ steps, IsDirectedOldWalk H r t u steps w) ↔
      Relation.ReflTransGen (DirectedOldStep H r t) u w := by
  constructor
  · rintro ⟨steps, hw⟩
    induction hw with
    | nil _ => exact .refl
    | cons he hn ht hj _ ih =>
      exact Relation.ReflTransGen.head ⟨_, he, hn, ht, hj⟩ ih
  · intro h
    induction h with
    | refl => exact ⟨[], .nil _⟩
    | @tail b c _ hstep ih =>
      obtain ⟨steps, hw⟩ := ih
      rcases hstep with ⟨e, he, hn, ht, hj⟩
      exact ⟨steps ++ [(e, c)], isDirectedOldWalk_append hw (.cons he hn ht hj (.nil c))⟩

/-- Characterization of `reachableSet H r t` via `Relation.ReflTransGen (DirectedOldStep H r t)`. -/
lemma mem_reachableSet_iff {H : Multigraph} (hH : H.IsValid) {r : ℕ} {t : ℕ → Option ℕ} {w : ℕ} :
    w ∈ reachableSet H r t ↔
      ∃ e < H.m, H.IsMeeting {r} e ∧ t e = none ∧
        Relation.ReflTransGen (DirectedOldStep H r t) (newEdgeOther H r e) w := by
  unfold reachableSet IsReachableFromRejected
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, e, he, hmeet, hnone, steps, hw⟩
    exact ⟨e, he, hmeet, hnone, isDirectedOldWalk_iff_reflTransGen.mp ⟨steps, hw⟩⟩
  · rintro ⟨e, he, hmeet, hnone, hrt⟩
    obtain ⟨steps, hw⟩ := isDirectedOldWalk_iff_reflTransGen.mpr hrt
    have hne := newEdgeOther_ne_root hH ⟨he, hmeet⟩
    have hlt := newEdgeOther_lt hH ⟨he, hmeet⟩
    exact ⟨(isDirectedOldWalk_end_lt_ne_root hH hw hlt hne).1, e, he, hmeet, hnone, steps, hw⟩

end

/-! ### Shortest directed old walks and full outdegree on `reachableSet` -/

private lemma exists_simple_directedOldWalk {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u w : ℕ} (h : ∃ steps, IsDirectedOldWalk H r t u steps w) :
    ∃ steps, IsDirectedOldWalk H r t u steps w ∧ (u :: steps.map Prod.snd).Nodup := by
  have hne : ({d : ℕ | ∃ steps, IsDirectedOldWalk H r t u steps w ∧ steps.length = d}).Nonempty := by
    obtain ⟨s, hs⟩ := h
    exact ⟨s.length, s, hs, rfl⟩
  obtain ⟨steps, hw, hlen⟩ := Nat.sInf_mem hne
  have hmin : ∀ s', IsDirectedOldWalk H r t u s' w → steps.length ≤ s'.length := fun s' hs' => by
    rw [hlen]; exact Nat.sInf_le ⟨s', hs', rfl⟩
  refine ⟨steps, hw, ?_⟩
  by_contra hdup
  rw [List.nodup_iff_injective_getElem] at hdup
  simp only [Function.Injective] at hdup
  push Not at hdup
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne_ij⟩ := hdup
  have hne' : i ≠ j := fun h => hne_ij (Fin.ext h)
  simp only [List.length_cons, List.length_map] at hi hj
  have aux : ∀ a b (ha : a ≤ steps.length) (hb : b ≤ steps.length),
      (u :: steps.map Prod.snd)[a]'(by simp; omega) =
        (u :: steps.map Prod.snd)[b]'(by simp; omega) → a < b → False := by
    intro a b ha hb hab hlt
    have h1 := isDirectedOldWalk_take hw ha
    have h2 := isDirectedOldWalk_drop hw hb
    have hveq : walkVert u steps a = walkVert u steps b := by
      rw [walkVert_eq_getElem u steps ha, walkVert_eq_getElem u steps hb]
      exact hab
    rw [← hveq] at h2
    have hle := hmin _ (isDirectedOldWalk_append h1 h2)
    simp only [List.length_append, List.length_take, List.length_drop] at hle
    omega
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact aux i j (by omega) (by omega) heq hlt
  · exact aux j i (by omega) (by omega) heq.symm hlt

/-- Every vertex `w ∈ reachableSet H r t` is the tail of exactly `k` accepted edges
(paragraph 2 of the proof of Lemma 3.5). -/
private lemma outdeg_eq_k_of_mem_reachableSet {H : Multigraph} (hH : H.IsValid)
    {k r : ℕ} {c : ℕ → ℕ} (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {f : ℕ → ℕ} (hf : S.net.IsMinCostFlow f)
    {w : ℕ} (hw : w ∈ reachableSet H r (tailChoiceOfFlow S f)) :
    ((Finset.range H.m).filter fun e => tailChoiceOfFlow S f e = some w).card = k := by
  set t := tailChoiceOfFlow S f
  have ht : IsTailChoice H k r t := (lemma_3_1_part1 hH hc S hf.1).1
  have hle : ((Finset.range H.m).filter fun e => t e = some w).card ≤ k := ht.2.2 w
  by_contra hne
  have hlt : ((Finset.range H.m).filter fun e => t e = some w).card < k := by omega
  -- Extract a rejected new edge `e_rej` and a simple directed old walk from `w0` to `w`
  obtain ⟨e_rej, he_rej_lt, he_rej_meet, he_rej_none, hrt⟩ := (mem_reachableSet_iff hH).mp hw
  let w0 := newEdgeOther H r e_rej
  obtain ⟨steps, hwalk, hndV⟩ :=
    exists_simple_directedOldWalk (isDirectedOldWalk_iff_reflTransGen.mpr hrt)
  let ℓ := steps.length
  let v : ℕ → ℕ := fun a => walkVert w0 steps a
  let e : ℕ → ℕ := fun a => (steps.getD a (0, 0)).1
  have hv0 : v 0 = w0 := rfl
  have hvℓ : v ℓ = w := isDirectedOldWalk_walkVert_length hwalk
  have hv_inj : ∀ a ≤ ℓ, ∀ b ≤ ℓ, v a = v b → a = b := by
    intro a ha b hb heq
    dsimp only [v] at heq
    rw [walkVert_eq_getElem w0 steps ha, walkVert_eq_getElem w0 steps hb] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hndV
    have := @hinj ⟨a, by simp; omega⟩ ⟨b, by simp; omega⟩ heq
    simpa using this
  have hstep : ∀ a < ℓ, e a < H.m ∧ ¬ H.IsMeeting {r} (e a) ∧
      t (e a) = some (v a) ∧ H.Joins (e a) (v a) (v (a + 1)) := by
    intro a ha
    have hs := isDirectedOldWalk_step hwalk ha
    have heq : e a = (steps[a]'ha).1 := by simp only [e, List.getD_eq_getElem _ _ ha]
    rwa [heq]
  have he_inj : ∀ a < ℓ, ∀ b < ℓ, e a = e b → a = b := by
    intro a ha b hb heq
    have h1 := (hstep a ha).2.2.1
    have h2 := (hstep b hb).2.2.1
    rw [heq, h2, Option.some.injEq] at h1
    exact hv_inj a (Nat.le_of_lt ha) b (Nat.le_of_lt hb) h1.symm
  have he_ne_rej : ∀ a < ℓ, e a ≠ e_rej := fun a ha h => (hstep a ha).2.1 (h ▸ he_rej_meet)
  -- Build augmented tail choice `t'` accepting `e_rej` at `w0` and reversing the path edges
  let t' : ℕ → Option ℕ := fun x =>
    letI := Classical.decPred fun y => ∃ a < ℓ, e a = y
    if x = e_rej then some w0
    else if h : ∃ a < ℓ, e a = x then some (v (Classical.choose h + 1))
    else t x
  have ht'_rej : t' e_rej = some w0 := by
    dsimp only [t']; simp
  have ht'_path : ∀ a < ℓ, t' (e a) = some (v (a + 1)) := by
    intro a ha
    dsimp only [t']
    have hne_r : e a ≠ e_rej := he_ne_rej a ha
    have hex : ∃ b < ℓ, e b = e a := ⟨a, ha, rfl⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h hne_r, dite_eq_left_of_eq_true (eq_true hex)]
    have hs := Classical.choose_spec hex
    rw [he_inj _ hs.1 a ha hs.2]
  have ht'_other : ∀ x, x ≠ e_rej → (∀ a < ℓ, e a ≠ x) → t' x = t x := by
    intro x hnr hnp
    dsimp only [t']
    have hno : ¬ ∃ a < ℓ, e a = x := fun ⟨a, ha, h⟩ => hnp a ha h
    rw [ite_eq_right_iff.mpr fun h => absurd h hnr, dite_eq_right_of_eq_false (eq_false hno)]
  -- Verify `IsTailChoice H k r t'`
  have ht'_choice : IsTailChoice H k r t' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hn
      by_cases hxr : x = e_rej
      · rw [hxr, ht'_rej]; rfl
      · by_cases hxp : ∃ a < ℓ, e a = x
        · rcases hxp with ⟨a, ha, rfl⟩
          rw [ht'_path a ha]; rfl
        · push Not at hxp
          rw [ht'_other x hxr hxp]
          exact ht.1 x hx hn
    · intro x hx u hu
      by_cases hxr : x = e_rej
      · subst hxr
        rw [ht'_rej, Option.some.injEq] at hu
        subst hu
        exact ⟨newEdgeOther_isMeeting ⟨he_rej_lt, he_rej_meet⟩,
          newEdgeOther_ne_root hH ⟨he_rej_lt, he_rej_meet⟩⟩
      · by_cases hxp : ∃ a < ℓ, e a = x
        · rcases hxp with ⟨a, ha, rfl⟩
          rw [ht'_path a ha, Option.some.injEq] at hu
          subst hu
          have hj := (hstep a ha).2.2.2
          have hnotr := (hstep a ha).2.1
          exact ⟨joins_isMeeting_right hj, fun hvr => hnotr (hvr ▸ joins_isMeeting_right hj)⟩
        · push Not at hxp
          rw [ht'_other x hxr hxp] at hu
          exact ht.2.1 x hx u hu
    · intro x
      -- Compare `outdeg` of `x` under `t'` with `outdeg` under `t`
      let S_old := (Finset.range H.m).filter fun y => t y = some x
      let S_new := (Finset.range H.m).filter fun y => t' y = some x
      by_cases hx : ∃ a ≤ ℓ, v a = x
      · rcases hx with ⟨a, ha, rfl⟩
        -- Incoming gained edge is `e_rej` if `a = 0`, else `e (a - 1)`
        -- Outgoing lost edge (if `a < ℓ`) is `e a`
        let e_in := if a = 0 then e_rej else e (a - 1)
        have he_in_lt : e_in < H.m := by
          dsimp only [e_in]; split_ifs
          · exact he_rej_lt
          · exact (hstep (a - 1) (by omega)).1
        have he_in_not_old : e_in ∉ S_old := by
          intro hm
          have hte := (Finset.mem_filter.mp hm).2
          dsimp only [e_in] at hte
          split_ifs at hte with ha0
          · rw [he_rej_none] at hte; cases hte
          · rw [(hstep (a - 1) (by omega)).2.2.1, Option.some.injEq] at hte
            have := hv_inj (a - 1) (by omega) a ha hte
            omega
        by_cases halt : a < ℓ
        · -- `v a` gains `e_in` and loses `e a`, keeping outdegree unchanged
          have hea_in_old : e a ∈ S_old :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hstep a halt).1, (hstep a halt).2.2.1⟩
          have hset : S_new = insert e_in (S_old.erase (e a)) := by
            ext y
            simp only [S_new, S_old, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_erase]
            by_cases hyr : y = e_rej
            · rw [hyr, ht'_rej, he_rej_none]
              constructor
              · rintro ⟨_, hvw⟩
                have ha0 : a = 0 := hv_inj a ha 0 (Nat.zero_le ℓ) (Option.some.inj hvw).symm
                left; simp [e_in, ha0]
              · rintro (hy | ⟨_, _, hnone⟩)
                · dsimp only [e_in] at hy
                  split_ifs at hy with ha0
                  · exact ⟨he_rej_lt, by rw [ha0, hv0]⟩
                  · exact absurd hy.symm (he_ne_rej (a - 1) (by omega))
                · cases hnone
            · by_cases hyp : ∃ b < ℓ, e b = y
              · rcases hyp with ⟨b, hb, rfl⟩
                rw [ht'_path b hb, (hstep b hb).2.2.1, Option.some.injEq, Option.some.injEq]
                constructor
                · rintro ⟨_, hvb⟩
                  have hb1 : b + 1 = a := hv_inj (b + 1) (by omega) a ha hvb
                  have ha0 : a ≠ 0 := by omega
                  have hb_eq : b = a - 1 := by omega
                  left; simp [e_in, ha0, hb_eq]
                · rintro (hy | ⟨hne_ea, _, hvb⟩)
                  · dsimp only [e_in] at hy
                    split_ifs at hy with ha0
                    · exact absurd hy (he_ne_rej b hb)
                    · have hba : b = a - 1 := he_inj b hb (a - 1) (by omega) hy
                      exact ⟨(hstep b hb).1, by rw [hba, Nat.sub_add_cancel (by omega)]⟩
                  · exfalso
                    exact hne_ea (by rw [hv_inj b (Nat.le_of_lt hb) a ha hvb])
              · push Not at hyp
                rw [ht'_other y hyr hyp]
                have hne_in : y ≠ e_in := by
                  dsimp only [e_in]; split_ifs
                  · exact hyr
                  · exact fun h => hyp (a - 1) (by omega) h.symm
                have hne_ea : y ≠ e a := fun h => hyp a halt h.symm
                simp [hne_in, hne_ea]
          change S_new.card ≤ k
          rw [hset, Finset.card_insert_of_notMem (fun h => he_in_not_old (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hea_in_old]
          have hpos : 1 ≤ S_old.card := Finset.card_pos.mpr ⟨e a, hea_in_old⟩
          have hle_old : S_old.card ≤ k := ht.2.2 (v a)
          omega
        · -- `a = ℓ`, so `v a = w` gains `e_in` (`outdeg` goes from `< k` to `≤ k`)
          have haℓ : a = ℓ := by omega
          subst haℓ
          have hset : S_new = insert e_in S_old := by
            ext y
            simp only [S_new, S_old, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            by_cases hyr : y = e_rej
            · rw [hyr, ht'_rej, he_rej_none]
              constructor
              · rintro ⟨_, hvw⟩
                have hℓ0 : ℓ = 0 := hv_inj ℓ le_rfl 0 (Nat.zero_le ℓ) (Option.some.inj hvw).symm
                left; simp [e_in, hℓ0]
              · rintro (hy | ⟨_, hnone⟩)
                · dsimp only [e_in] at hy
                  split_ifs at hy with hℓ0
                  · exact ⟨he_rej_lt, by rw [hℓ0, hv0]⟩
                  · exact absurd hy.symm (he_ne_rej (ℓ - 1) (by omega))
                · cases hnone
            · by_cases hyp : ∃ b < ℓ, e b = y
              · rcases hyp with ⟨b, hb, rfl⟩
                rw [ht'_path b hb, (hstep b hb).2.2.1, Option.some.injEq, Option.some.injEq]
                constructor
                · rintro ⟨_, hvb⟩
                  have hb1 : b + 1 = ℓ := hv_inj (b + 1) (by omega) ℓ le_rfl hvb
                  have hℓ0 : ℓ ≠ 0 := by omega
                  have hb_eq : b = ℓ - 1 := by omega
                  left; simp [e_in, hℓ0, hb_eq]
                · rintro (hy | ⟨_, hvb⟩)
                  · dsimp only [e_in] at hy
                    split_ifs at hy with hℓ0
                    · exact absurd hy (he_ne_rej b hb)
                    · have hba : b = ℓ - 1 := he_inj b hb (ℓ - 1) (by omega) hy
                      exact ⟨(hstep b hb).1, by rw [hba, Nat.sub_add_cancel (by omega)]⟩
                  · exfalso
                    have := hv_inj b (Nat.le_of_lt hb) ℓ le_rfl hvb
                    omega
              · push Not at hyp
                rw [ht'_other y hyr hyp]
                have hne_in : y ≠ e_in := by
                  dsimp only [e_in]; split_ifs
                  · exact hyr
                  · exact fun h => hyp (ℓ - 1) (by omega) h.symm
                simp [hne_in]
          change S_new.card ≤ k
          rw [hset, Finset.card_insert_of_notMem he_in_not_old]
          have : S_old.card < k := by simpa [S_old, hvℓ] using hlt
          omega
      · push Not at hx
        have heq : S_new = S_old := by
          ext y
          simp only [S_new, S_old, Finset.mem_filter, Finset.mem_range]
          by_cases hyr : y = e_rej
          · subst hyr
            rw [ht'_rej, he_rej_none]
            have hne0 : w0 ≠ x := hx 0 (Nat.zero_le ℓ)
            simp [hne0]
          · by_cases hyp : ∃ b < ℓ, e b = y
            · rcases hyp with ⟨b, hb, rfl⟩
              rw [ht'_path b hb, (hstep b hb).2.2.1]
              simp [hx b (Nat.le_of_lt hb), hx (b + 1) (by omega)]
            · push Not at hyp
              rw [ht'_other y hyr hyp]
        change S_new.card ≤ k
        rw [heq]
        exact ht.2.2 x
  -- `t'` has one fewer rejected edge than `t`, contradicting Lemma 3.2(1)
  have hrej_mem : e_rej ∈ rejectedEdges H t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_rej_lt, he_rej_none⟩
  have hrej_eq : rejectedEdges H t' = (rejectedEdges H t).erase e_rej := by
    ext y
    simp only [rejectedEdges, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    by_cases hyr : y = e_rej
    · subst hyr; rw [ht'_rej]; simp
    · by_cases hyp : ∃ b < ℓ, e b = y
      · rcases hyp with ⟨b, hb, rfl⟩
        rw [ht'_path b hb, (hstep b hb).2.2.1]; simp
      · push Not at hyp
        rw [ht'_other y hyr hyp]; simp [hyr]
  have hrej_drop : rejectedCount H t' + 1 = rejectedCount H t := by
    unfold rejectedCount
    rw [hrej_eq, Finset.card_erase_of_mem hrej_mem]
    have hpos : 1 ≤ (rejectedEdges H t).card := Finset.card_pos.mpr ⟨e_rej, hrej_mem⟩
    omega
  have hopt : rejectedCount H t ≤ rejectedCount H t' := (lemma_3_2 hH hc S hf ht'_choice).1
  omega

/-! ### Lemma 3.5: Tight set and maximality -/

public section

/-- **Lemma 3.5** (Tight set and maximality, Section 3.4).
Apply the color recovery rule of Section 3.2 to `t = tailChoiceOfFlow S f` for an integral
minimum-cost flow `f` of `S`, and let `T = tightSet H r t`. Then:
1. `T ⊆ Finset.range H.n`, `r ∈ T`, every uncolored edge lies inside `T`, and if no edge is
   uncolored then `T = {r}`;
2. `T` is tight (`H.IsTight k c' T`);
3. every partial coloring `c''` with `k` colors that colors every edge of `H - r` satisfies
   `H.coloredAt r c'' ≤ H.coloredAt r c'`. -/
theorem lemma_3_5 {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hr : r < H.n) (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {f : ℕ → ℕ} (hf : S.net.IsMinCostFlow f) :
    let t := tailChoiceOfFlow S f
    let c' := recoverColor H k r c t
    let T := tightSet H r t
    T ⊆ Finset.range H.n ∧
    r ∈ T ∧
    (∀ e < H.m, c' e = 0 → H.IsInside T e) ∧
    ((∀ e < H.m, c' e ≠ 0) → T = {r}) ∧
    H.IsTight k c' T ∧
    (∀ c'', H.ColorsOff k c'' {r} → H.coloredAt r c'' ≤ H.coloredAt r c') := by
  set t := tailChoiceOfFlow S f
  set c' := recoverColor H k r c t
  set R := reachableSet H r t
  set T := tightSet H r t
  have ht : IsTailChoice H k r t := (lemma_3_1_part1 hH hc S hf.1).1
  have h33 := lemma_3_3 hH hc ht
  -- Part (1)
  have hT_sub : T ⊆ Finset.range H.n := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvR
    · exact Finset.mem_range.mpr hr
    · unfold reachableSet at hvR
      simp only [Finset.mem_filter] at hvR
      exact hvR.1
  have hr_mem : r ∈ T := Finset.mem_insert_self r R
  have huncol_in : ∀ e < H.m, c' e = 0 → H.IsInside T e := by
    intro e he hc0
    have hnone : t e = none := (h33.2.1 e he).mp hc0
    have hnew : H.IsMeeting {r} e := by
      by_contra hnot
      have hsome := ht.1 e he hnot
      rw [hnone] at hsome; simp at hsome
    have hoth_R : newEdgeOther H r e ∈ R :=
      (mem_reachableSet_iff hH).mpr ⟨e, he, hnew, hnone, .refl⟩
    have hoth_T : newEdgeOther H r e ∈ T := Finset.mem_insert_of_mem hoth_R
    rcases joins_iff_endpoints.mp (newEdgeOther_joins ⟨he, hnew⟩) with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact isInside_iff.mpr ⟨he, h1 ▸ hr_mem, h2 ▸ hoth_T⟩
    · exact isInside_iff.mpr ⟨he, h2 ▸ hoth_T, h1 ▸ hr_mem⟩
  have hnone_uncol : (∀ e < H.m, c' e ≠ 0) → T = {r} := by
    intro hall
    have hRempty : R = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨e, he, _, hnone, _⟩ := (mem_reachableSet_iff hH).mp hw
      exact hall e he ((h33.2.1 e he).mpr hnone)
    simp [T, tightSet, R, hRempty]
  -- Part (2): `T` is tight
  have hr_not_R : r ∉ R := by
    intro hrR
    obtain ⟨e, he, hmeet, _, hrt⟩ := (mem_reachableSet_iff hH).mp hrR
    obtain ⟨steps, hwalk⟩ := isDirectedOldWalk_iff_reflTransGen.mpr hrt
    have hne := newEdgeOther_ne_root hH ⟨he, hmeet⟩
    have hlt := newEdgeOther_lt hH ⟨he, hmeet⟩
    exact (isDirectedOldWalk_end_lt_ne_root hH hwalk hlt hne).2 rfl
  have hT_card : T.card = R.card + 1 := Finset.card_insert_of_notMem hr_not_R
  have hcolored_inside_iff : ∀ e < H.m, (c' e ≠ 0 ∧ H.IsInside T e) ↔ ∃ v ∈ R, t e = some v := by
    intro e he
    constructor
    · rintro ⟨hcne, hin⟩
      have hne_none : t e ≠ none := fun hn => hcne ((h33.2.1 e he).mpr hn)
      rcases Option.ne_none_iff_exists'.mp hne_none with ⟨v, hv⟩
      have ⟨hmeet, hvr⟩ := ht.2.1 e he v hv
      rcases isInside_iff.mp hin with ⟨_, hfst, hsnd⟩
      have hvT : v ∈ T := by
        rcases isMeeting_singleton_iff.mp hmeet with ⟨_, h1 | h2⟩
        · exact h1 ▸ hfst
        · exact h2 ▸ hsnd
      have hvR : v ∈ R := (Finset.mem_insert.mp hvT).resolve_left hvr
      exact ⟨v, hvR, hv⟩
    · rintro ⟨v, hvR, hv⟩
      have hcne : c' e ≠ 0 := fun h0 => by
        have := (h33.2.1 e he).mp h0
        rw [hv] at this; cases this
      refine ⟨hcne, ?_⟩
      have ⟨hmeet, hvr⟩ := ht.2.1 e he v hv
      obtain ⟨u, hj⟩ := exists_joins_of_isMeeting hmeet
      have hvT : v ∈ T := Finset.mem_insert_of_mem hvR
      have huT : u ∈ T := by
        by_cases hur : u = r
        · exact hur ▸ hr_mem
        · have hold : ¬ H.IsMeeting {r} e := by
            intro hm
            rcases isMeeting_singleton_iff.mp hm with ⟨_, h1 | h2⟩ <;>
              rcases joins_iff_endpoints.mp hj with ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
            · exact hvr (ha.trans h1)
            · exact hur (hb.trans h1)
            · exact hur (hb.trans h2)
            · exact hvr (ha.trans h2)
          obtain ⟨er, her_lt, her_meet, her_none, hrt⟩ := (mem_reachableSet_iff hH).mp hvR
          have huR : u ∈ R :=
            (mem_reachableSet_iff hH).mpr
              ⟨er, her_lt, her_meet, her_none, hrt.tail ⟨e, he, hold, hv, hj⟩⟩
          exact Finset.mem_insert_of_mem huR
      rcases joins_iff_endpoints.mp hj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact isInside_iff.mpr ⟨he, h1 ▸ hvT, h2 ▸ huT⟩
      · exact isInside_iff.mpr ⟨he, h2 ▸ huT, h1 ▸ hvT⟩
  have htight : H.IsTight k c' T := by
    refine ⟨⟨r, hr_mem⟩, ?_⟩
    unfold Multigraph.coloredInside
    let A := (Finset.range H.m).filter fun e => c' e ≠ 0 ∧ H.IsInside T e
    have hmaps : ∀ e ∈ A, (t e).getD 0 ∈ R := by
      intro e he
      have ⟨he_lt, hcne, hin⟩ := Finset.mem_filter.mp he
      obtain ⟨v, hvR, hv⟩ := (hcolored_inside_iff e (Finset.mem_range.mp he_lt)).mp ⟨hcne, hin⟩
      rwa [hv, Option.getD_some]
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    have hsum : ∑ v ∈ R, (A.filter fun e => (t e).getD 0 = v).card = ∑ _v ∈ R, k := by
      refine Finset.sum_congr rfl fun v hvR => ?_
      have hfilt : A.filter (fun e => (t e).getD 0 = v) =
          (Finset.range H.m).filter fun e => t e = some v := by
        ext e
        simp only [A, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨he_lt, hcne, hin⟩, hget⟩
          obtain ⟨w, _, hw⟩ := (hcolored_inside_iff e he_lt).mp ⟨hcne, hin⟩
          rw [hw, Option.getD_some] at hget
          exact ⟨he_lt, hget ▸ hw⟩
        · rintro ⟨he_lt, hte⟩
          have ⟨hcne, hin⟩ := (hcolored_inside_iff e he_lt).mpr ⟨v, hvR, hte⟩
          exact ⟨⟨he_lt, hcne, hin⟩, by simp [hte]⟩
      rw [hfilt]
      exact outdeg_eq_k_of_mem_reachableSet hH hc S hf hvR
    rw [hfib, hsum, Finset.sum_const, smul_eq_mul, hT_card, Nat.add_sub_cancel, mul_comm]
  -- Part (3): maximality of `coloredAt r c'`
  have hmax : ∀ c'', H.ColorsOff k c'' {r} → H.coloredAt r c'' ≤ H.coloredAt r c' := by
    intro c'' hc''
    -- First bound `H.coloredInside c'' T ≤ k * (T.card - 1)`
    have hc''_inside_le : H.coloredInside c'' T ≤ k * (T.card - 1) := by
      unfold Multigraph.coloredInside
      let B := (Finset.range H.m).filter fun e => c'' e ≠ 0 ∧ H.IsInside T e
      have hmaps : ∀ e ∈ B, c'' e ∈ Finset.Icc 1 k := by
        intro e he
        have ⟨he_lt, hne0, _⟩ := Finset.mem_filter.mp he
        have hle := hc''.1.1 e (Finset.mem_range.mp he_lt)
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ i ∈ Finset.Icc 1 k, (B.filter fun e => c'' e = i).card
          ≤ ∑ _i ∈ Finset.Icc 1 k, (T.card - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
            refine forest_edges_inside_le hH (hc''.1.2 i hi1 hik) ⟨r, hr_mem⟩ ?_ ?_
            · intro e he; exact (Finset.mem_filter.mp he).2
            · intro e he; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2
        _ = k * (T.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    -- Split `coloredInside` into old edges inside `T` and colored new edges inside `T`
    have hsplit_in : ∀ g : ℕ → ℕ, (∀ e < H.m, ¬ H.IsMeeting {r} e → g e ≠ 0) →
        H.coloredInside g T =
          ((Finset.range H.m).filter fun e => ¬ H.IsMeeting {r} e ∧ H.IsInside T e).card +
          ((Finset.range H.m).filter fun e => g e ≠ 0 ∧ H.IsMeeting {r} e ∧ H.IsInside T e).card := by
      intro g hg
      unfold Multigraph.coloredInside
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨he, hne, hin⟩
          by_cases hm : H.IsMeeting {r} e
          · exact Or.inr ⟨he, hne, hm, hin⟩
          · exact Or.inl ⟨he, hm, hin⟩
        · rintro (⟨he, hn, hin⟩ | ⟨he, hne, _, hin⟩)
          · exact ⟨he, hg e he hn, hin⟩
          · exact ⟨he, hne, hin⟩
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h1.2.1 h2.2.2.1
    have hnew_in_le :
        ((Finset.range H.m).filter fun e => c'' e ≠ 0 ∧ H.IsMeeting {r} e ∧ H.IsInside T e).card ≤
        ((Finset.range H.m).filter fun e => c' e ≠ 0 ∧ H.IsMeeting {r} e ∧ H.IsInside T e).card := by
      have h1 := hsplit_in c'' hc''.2
      have h2 := hsplit_in c' h33.2.2.1
      have h3 := htight.2
      omega
    -- Every new edge outside `T` is colored by `c'` (Part (1))
    have hnew_out_le :
        ((Finset.range H.m).filter fun e => c'' e ≠ 0 ∧ H.IsMeeting {r} e ∧ ¬ H.IsInside T e).card ≤
        ((Finset.range H.m).filter fun e => c' e ≠ 0 ∧ H.IsMeeting {r} e ∧ ¬ H.IsInside T e).card := by
      refine Finset.card_le_card fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
      refine ⟨he.1, ?_, he.2.2.1, he.2.2.2⟩
      intro hc0
      exact he.2.2.2 (huncol_in e he.1 hc0)
    -- Split `coloredAt r` into inside `T` and outside `T`
    have hsplit_at : ∀ g : ℕ → ℕ,
        H.coloredAt r g =
          ((Finset.range H.m).filter fun e => g e ≠ 0 ∧ H.IsMeeting {r} e ∧ H.IsInside T e).card +
          ((Finset.range H.m).filter fun e => g e ≠ 0 ∧ H.IsMeeting {r} e ∧ ¬ H.IsInside T e).card := by
      intro g
      unfold Multigraph.coloredAt
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h2.2.2.2 h1.2.2.2
    rw [hsplit_at c'', hsplit_at c']
    omega
  exact ⟨hT_sub, hr_mem, huncol_in, hnone_uncol, htight, hmax⟩

/-! ### Correctness of Theorem 3 (both cases: `1 ≤ k < m` and `k ≥ m`) -/

/-- **Correctness of Theorem 3** (Section 3.5, flow case `1 ≤ k < m`):
for every `StarNetwork` `S` realizing Table 1 and every integral minimum-cost flow `f` of `S`,
the coloring `recoverColor H k r c (tailChoiceOfFlow S f)` and tight set
`tightSet H r (tailChoiceOfFlow S f)` satisfy `H.IsStarAnswer k r c' T`. -/
theorem star_correct_flow {H : Multigraph} (hH : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hr : r < H.n) (hc : H.IsColoringOff k c {r}) (S : StarNetwork H k r c)
    {f : ℕ → ℕ} (hf : S.net.IsMinCostFlow f) :
    H.IsStarAnswer k r
      (recoverColor H k r c (tailChoiceOfFlow S f))
      (tightSet H r (tailChoiceOfFlow S f)) := by
  have ht : IsTailChoice H k r (tailChoiceOfFlow S f) := (lemma_3_1_part1 hH hc S hf.1).1
  have h33 := lemma_3_3 hH hc ht
  have h35 := lemma_3_5 hH hr hc S hf
  exact {
    colors_off := ⟨⟨h33.1, fun i hi1 hik => lemma_3_4 hH hc S hf hi1 hik⟩, h33.2.2.1⟩
    maximal := h35.2.2.2.2.2
    subset := h35.1
    root_mem := h35.2.1
    tight := h35.2.2.2.2.1
    uncolored_inside := h35.2.2.1
    eq_singleton := h35.2.2.2.1
  }

/-- **Correctness of Theorem 3** (Section 3.5, case `k ≥ m`):
giving the `m` edges distinct colors `1, …, m` in input order and returning `S = {r}` satisfies
`H.IsStarAnswer k r (trivialColoring H) (trivialTightSet r)`. -/
theorem star_correct_large_k {H : Multigraph} (hH : H.IsValid) {k r : ℕ}
    (hr : r < H.n) (hmk : H.m ≤ k) :
    H.IsStarAnswer k r (trivialColoring H) (trivialTightSet r) := by
  have hcol_off : H.ColorsOff k (trivialColoring H) {r} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he; simp only [trivialColoring, he, ↓reduceIte]; omega
    · intro i hi1 hik u steps ⟨hw, hcard2, _⟩
      -- At most one edge has `trivialColoring H e = i`, contradicting `2 ≤ card`
      have hsub : (steps.map Prod.fst).toFinset ⊆ {i - 1} := by
        intro e he
        rw [List.mem_toFinset, List.mem_map] at he
        obtain ⟨p, hp, rfl⟩ := he
        have ⟨hcol, hlt⟩ := isWalk_edge_mem hw hp
        change trivialColoring H p.1 = i at hcol
        simp only [trivialColoring, hlt, ↓reduceIte] at hcol
        rw [Finset.mem_singleton]
        omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    · intro e he _; simp [trivialColoring, he]
  have hmax : ∀ c'', H.ColorsOff k c'' {r} →
      H.coloredAt r c'' ≤ H.coloredAt r (trivialColoring H) := by
    intro c'' _
    unfold Multigraph.coloredAt
    refine Finset.card_le_card fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
    exact ⟨he.1, by simp [trivialColoring, he.1], he.2.2⟩
  have htight : H.IsTight k (trivialColoring H) {r} := by
    refine ⟨Finset.singleton_nonempty r, ?_⟩
    simp only [Finset.card_singleton, Nat.sub_self, mul_zero]
    unfold Multigraph.coloredInside
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he ⟨_, hin⟩
    rcases isInside_iff.mp hin with ⟨helt, h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2
    exact edgeFst_ne_edgeSnd hH helt (h1.trans h2.symm)
  exact {
    colors_off := hcol_off
    maximal := hmax
    subset := Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hr)
    root_mem := Finset.mem_singleton_self r
    tight := htight
    uncolored_inside := fun e he h0 => by simp [trivialColoring, he] at h0
    eq_singleton := fun _ => rfl
  }

end

end Star

end Arboricity
