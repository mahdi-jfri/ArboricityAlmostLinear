module

public import Arboricity.Choose.Defs
import Arboricity.Graph.Walks
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# Spanning-tree walks and properties of `dfsOrder`

This file proves the basic properties of non-backtracking walks in a forest and derives the
fundamental properties of `dfsOrder G F r` on a spanning tree `F` of a valid multigraph `G`:

* `forest_nodup_of_noBacktrack`: every non-backtracking walk in a forest has distinct vertices.
* `forest_noBacktrack_unique`: between any two vertices of a forest there is at most one
  non-backtracking walk.
* `dfsOrder_head?`, `dfsOrder_nodup`, `mem_dfsOrder_iff`, `dfsOrder_eq_cons_tail`,
  `dfsOrder_tail_nodup`, `mem_dfsOrder_tail_iff`: `dfsOrder G F r` starts with `r`, has no
  duplicate vertices, and contains every vertex `< G.n`.
-/

namespace Arboricity.Choose

/-! ### Helper lemmas on `Multigraph.Joins` and `Multigraph.IsWalk` -/

public lemma joins_symm {G : Multigraph} {e u v : ℕ} (h : G.Joins e u v) : G.Joins e v u :=
  h.symm

public lemma joins_lt_and_ne {G : Multigraph} (hG : G.IsValid) {e u v : ℕ}
    (h : G.Joins e u v) : e < G.m ∧ u < G.n ∧ v < G.n ∧ u ≠ v :=
  ⟨h.lt_m, h.endpoints_lt hG⟩

public lemma joins_other_unique {G : Multigraph} (hG : G.IsValid) {e u v₁ v₂ : ℕ}
    (h1 : G.Joins e u v₁) (h2 : G.Joins e u v₂) : v₁ = v₂ := by
  have hne1 : u ≠ v₁ := (h1.endpoints_lt hG).2.2
  rcases h1.eq_endpoints h2 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact absurd h.symm hne1

public lemma isWalk_append {G : Multigraph} {F : Set ℕ} {u v w : ℕ}
    {s₁ s₂ : List (ℕ × ℕ)} (h1 : G.IsWalk F u s₁ v) (h2 : G.IsWalk F v s₂ w) :
    G.IsWalk F u (s₁ ++ s₂) w :=
  h1.append h2

public lemma isWalk_split {G : Multigraph} {F : Set ℕ} {u w : ℕ}
    {s₁ s₂ : List (ℕ × ℕ)} (h : G.IsWalk F u (s₁ ++ s₂) w) :
    ∃ v, G.IsWalk F u s₁ v ∧ G.IsWalk F v s₂ w := by
  induction s₁ generalizing u with
  | nil => exact ⟨u, .nil u, h⟩
  | cons p s₁ ih =>
      cases h with
      | cons he hj hrest =>
          obtain ⟨v, h1, h2⟩ := ih hrest
          exact ⟨v, .cons he hj h1, h2⟩

public lemma isWalk_end_eq {G : Multigraph} {F : Set ℕ} {u v : ℕ} {s : List (ℕ × ℕ)}
    (h : G.IsWalk F u s v) : (u :: s.map Prod.snd).getLast (List.cons_ne_nil _ _) = v := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ ih =>
      simp only [List.map_cons]
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact ih

public lemma isWalk_verts_lt {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {u v : ℕ}
    {s : List (ℕ × ℕ)} (hu : u < G.n) (h : G.IsWalk F u s v) :
    ∀ x ∈ u :: s.map Prod.snd, x < G.n := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hu
  · exact h.snd_lt_n hG x hx

private lemma reverseSteps_head?_map_fst (u : ℕ) (s : List (ℕ × ℕ)) :
    (Multigraph.reverseSteps u s).head?.map Prod.fst = s.getLast?.map Prod.fst := by
  rw [← List.head?_map, Multigraph.reverseSteps_map_fst, List.head?_reverse, List.getLast?_map]

/-! ### Non-backtracking walks in a forest -/

/-- A walk is non-backtracking if no two consecutive steps use the same edge. -/
@[expose] public def NoBacktrack (s : List (ℕ × ℕ)) : Prop :=
  s.IsChain fun p q => p.1 ≠ q.1

public lemma noBacktrack_of_append_left {s₁ s₂ : List (ℕ × ℕ)} (h : NoBacktrack (s₁ ++ s₂)) :
    NoBacktrack s₁ := by
  induction s₁ with
  | nil => exact .nil
  | cons a s₁ ih =>
      cases s₁ with
      | nil => exact .singleton a
      | cons b s₁' =>
          simp only [List.cons_append] at h
          cases h with
          | cons_cons hab hrest => exact .cons_cons hab (ih hrest)

public lemma noBacktrack_of_append_right {s₁ s₂ : List (ℕ × ℕ)} (h : NoBacktrack (s₁ ++ s₂)) :
    NoBacktrack s₂ := by
  induction s₁ with
  | nil => exact h
  | cons a s₁ ih =>
      cases s₁ with
      | nil =>
          cases s₂ with
          | nil => exact .nil
          | cons b s₂' =>
              cases h with
              | cons_cons _ hrest => exact hrest
      | cons b s₁' =>
          simp only [List.cons_append] at h
          cases h with
          | cons_cons _ hrest => exact ih hrest

public lemma noBacktrack_append {s₁ s₂ : List (ℕ × ℕ)}
    (h1 : NoBacktrack s₁) (h2 : NoBacktrack s₂)
    (hjoin : ∀ p q, s₁.getLast? = some p → s₂.head? = some q → p.1 ≠ q.1) :
    NoBacktrack (s₁ ++ s₂) := by
  induction s₁ with
  | nil => exact h2
  | cons a s₁ ih =>
      cases s₁ with
      | nil =>
          cases s₂ with
          | nil => exact .singleton a
          | cons b s₂' =>
              exact .cons_cons (hjoin a b rfl rfl) h2
      | cons b s₁' =>
          cases h1 with
          | cons_cons hab hrest =>
              exact .cons_cons hab (ih hrest fun p q hp hq => hjoin p q (by simpa using hp) hq)

private lemma noBacktrack_iff_isChain_fst (s : List (ℕ × ℕ)) :
    NoBacktrack s ↔ (s.map Prod.fst).IsChain (· ≠ ·) := by
  induction s with
  | nil => simp [NoBacktrack]
  | cons a s ih =>
      cases s with
      | nil => simp [NoBacktrack]
      | cons b s' =>
          simp only [NoBacktrack, List.map_cons, List.isChain_cons_cons] at ih ⊢
          exact and_congr_right fun _ => ih

private lemma isChain_ne_reverse {l : List ℕ} (h : l.IsChain (· ≠ ·)) :
    l.reverse.IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  have hi' : l.length - 1 - (i + 1) + 1 < l.length := by omega
  have hne := h (l.length - 1 - (i + 1)) hi'
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have h1 : l.length - 1 - i = l.length - 1 - (i + 1) + 1 := by omega
  simp only [h1]
  exact Ne.symm hne

private lemma noBacktrack_reverseSteps {u : ℕ} {s : List (ℕ × ℕ)} (h : NoBacktrack s) :
    NoBacktrack (Multigraph.reverseSteps u s) := by
  rw [noBacktrack_iff_isChain_fst] at h ⊢
  rw [Multigraph.reverseSteps_map_fst]
  exact isChain_ne_reverse h

/-- In a valid multigraph, a nonempty closed non-backtracking walk in a forest is impossible
because a shortest closed subwalk with at least one edge is a cycle. -/
private lemma not_closed_noBacktrack_in_forest {G : Multigraph} (hG : G.IsValid) {F : Set ℕ}
    (hF : G.IsForest F) :
    ∀ n, ∀ u s, s.length = n → s ≠ [] → G.IsWalk F u s u → NoBacktrack s → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro u s hlen hne hw hnb
      by_cases hnd : (s.map Prod.snd).Nodup
      · have hlen2 : 2 ≤ s.length := by
          cases s with
          | nil => exact absurd rfl hne
          | cons p s' =>
              cases s' with
              | nil =>
                  cases hw with
                  | cons _ hj hnil =>
                      cases hnil
                      exact absurd rfl (joins_lt_and_ne hG hj).2.2.2
              | cons q s'' => simp
        cases s with
        | nil => exact absurd rfl hne
        | cons p s' =>
            cases s' with
            | nil => simp at hlen2
            | cons q s'' =>
                cases hnb with
                | cons_cons hpq _ =>
                    have hcard : 2 ≤ (((p :: q :: s'').map Prod.fst).toFinset).card := by
                      have hsub : ({p.1, q.1} : Finset ℕ) ⊆ ((p :: q :: s'').map Prod.fst).toFinset := by
                        intro x hx
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        simp only [List.mem_toFinset, List.mem_map]
                        rcases hx with rfl | rfl
                        · exact ⟨p, by simp, rfl⟩
                        · exact ⟨q, by simp, rfl⟩
                      have h2 : ({p.1, q.1} : Finset ℕ).card = 2 := Finset.card_pair hpq
                      calc 2 = ({p.1, q.1} : Finset ℕ).card := h2.symm
                        _ ≤ ((p :: q :: s'').map Prod.fst).toFinset.card := Finset.card_le_card hsub
                    exact hF u (p :: q :: s'') ⟨hw, hcard, hnd⟩
      · rw [List.nodup_iff_injective_getElem] at hnd
        simp only [Function.Injective] at hnd
        push Not at hnd
        obtain ⟨⟨i, hi0⟩, ⟨j, hj0⟩, heq, hij⟩ := hnd
        have hi : i < s.length := by simpa using hi0
        have hj : j < s.length := by simpa using hj0
        simp only [List.getElem_map] at heq
        have heq' : s[i].2 = s[j].2 := heq
        have hij' : i ≠ j := fun h => hij (Fin.ext h)
        clear heq hi0 hj0 hij
        wlog hlt : i < j generalizing i j
        · exact this j i hj hi heq'.symm hij'.symm (by omega)
        have hdecomp : s = s.take (i + 1) ++ ((s.drop (i + 1)).take (j - i) ++ s.drop (j + 1)) := by
          have h1 : s = s.take (i + 1) ++ s.drop (i + 1) := (List.take_append_drop (i + 1) s).symm
          have h2 : s.drop (i + 1) = (s.drop (i + 1)).take (j - i) ++ (s.drop (i + 1)).drop (j - i) :=
            (List.take_append_drop (j - i) _).symm
          rw [List.drop_drop] at h2
          have hadd : i + 1 + (j - i) = j + 1 := by omega
          rw [hadd] at h2
          rw [h2] at h1
          exact h1
        rw [hdecomp] at hw hnb
        obtain ⟨x, hw1, hw23⟩ := isWalk_split hw
        obtain ⟨y, hw2, _⟩ := isWalk_split hw23
        have hx : x = s[i].2 := by
          have hlast := isWalk_end_eq hw1
          have hne1 : (s.take (i + 1)).map Prod.snd ≠ [] := by
            simp [List.take_eq_nil_iff]; omega
          rw [List.getLast_cons hne1, List.getLast_eq_getElem] at hlast
          simp only [List.length_map, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ s.length),
            List.getElem_map, List.getElem_take] at hlast
          simpa using hlast.symm
        have hy : y = s[j].2 := by
          have hw12 : G.IsWalk F u (s.take (i + 1) ++ (s.drop (i + 1)).take (j - i)) y :=
            hw1.append hw2
          have htake : s.take (i + 1) ++ (s.drop (i + 1)).take (j - i) = s.take (j + 1) := by
            have h1 := List.take_append_drop (i + 1) (s.take (j + 1))
            rw [List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j + 1), List.drop_take] at h1
            have hsub : j + 1 - (i + 1) = j - i := by omega
            rw [hsub] at h1
            exact h1
          rw [htake] at hw12
          have hlast := isWalk_end_eq hw12
          have hne2 : (s.take (j + 1)).map Prod.snd ≠ [] := by
            simp [List.take_eq_nil_iff]; omega
          rw [List.getLast_cons hne2, List.getLast_eq_getElem] at hlast
          simp only [List.length_map, List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ s.length),
            List.getElem_map, List.getElem_take] at hlast
          simpa using hlast.symm
        have hxy : y = x := by rw [hy, hx, heq']
        rw [hxy] at hw2
        set s₂ := (s.drop (i + 1)).take (j - i)
        have hs₂_len : s₂.length = j - i := by
          simp only [s₂, List.length_take, List.length_drop]
          omega
        have hs₂_lt : s₂.length < n := by omega
        have hs₂_ne : s₂ ≠ [] := by
          intro h; rw [h] at hs₂_len; simp at hs₂_len; omega
        have hs₂_nb : NoBacktrack s₂ :=
          noBacktrack_of_append_left (noBacktrack_of_append_right hnb)
        exact ih s₂.length hs₂_lt x s₂ rfl hs₂_ne hw2 hs₂_nb

/-- Key forest lemma: every non-backtracking walk in a forest has all vertices distinct. -/
public lemma forest_nodup_of_noBacktrack {G : Multigraph} (hG : G.IsValid) {F : Set ℕ}
    (hF : G.IsForest F) {u v : ℕ} {s : List (ℕ × ℕ)}
    (hw : G.IsWalk F u s v) (hnb : NoBacktrack s) :
    (u :: s.map Prod.snd).Nodup := by
  induction hw with
  | nil _ => simp
  | @cons u' v' w' e' steps' he hj hrest ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (noBacktrack_of_append_right (s₁ := [(e', v')]) hnb)⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact (joins_lt_and_ne hG hj).2.2.2 rfl
      · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem'
        simp only [List.length_map] at hk
        simp only [List.getElem_map] at hget
        have hsplit := List.take_append_drop (k + 1) steps'
        rw [← hsplit] at hrest
        obtain ⟨z, hw1, _⟩ := isWalk_split hrest
        have hz : z = u' := by
          have hlast := isWalk_end_eq hw1
          have hne1 : (steps'.take (k + 1)).map Prod.snd ≠ [] := by
            intro h
            have hl := congrArg List.length h
            simp only [List.length_map, List.length_take, List.length_nil] at hl
            omega
          rw [List.getLast_cons hne1, List.getLast_eq_getElem] at hlast
          simp only [List.length_map, List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ steps'.length),
            List.getElem_map, List.getElem_take] at hlast
          simpa using hlast.symm.trans hget
        rw [hz] at hw1
        have hw_closed : G.IsWalk F u' ((e', v') :: steps'.take (k + 1)) u' := .cons he hj hw1
        have hnb_closed : NoBacktrack ((e', v') :: steps'.take (k + 1)) :=
          noBacktrack_of_append_left (s₁ := (e', v') :: steps'.take (k + 1))
            (s₂ := steps'.drop (k + 1)) (by simpa [hsplit] using hnb)
        exact not_closed_noBacktrack_in_forest hG hF _ u' _ rfl (List.cons_ne_nil _ _) hw_closed hnb_closed

public lemma noBacktrack_length_lt {G : Multigraph} (hG : G.IsValid) {F : Set ℕ}
    (hF : G.IsForest F) {u v : ℕ} {s : List (ℕ × ℕ)} (hu : u < G.n)
    (hw : G.IsWalk F u s v) (hnb : NoBacktrack s) :
    s.length < G.n := by
  have hnd := forest_nodup_of_noBacktrack hG hF hw hnb
  have hsub : (u :: s.map Prod.snd).toFinset ⊆ Finset.range G.n := by
    intro x hx
    rw [Finset.mem_range]
    exact isWalk_verts_lt hG hu hw x (List.mem_toFinset.mp hx)
  have hcard : (u :: s.map Prod.snd).length ≤ G.n := by
    calc (u :: s.map Prod.snd).length
        = (u :: s.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
      _ = G.n := Finset.card_range G.n
  simp only [List.length_cons, List.length_map] at hcard
  omega

/-- Every walk can be shortened to a non-backtracking walk with the same endpoints. -/
public lemma exists_noBacktrack_walk {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {u v : ℕ}
    {s : List (ℕ × ℕ)} (hw : G.IsWalk F u s v) :
    ∃ s', G.IsWalk F u s' v ∧ NoBacktrack s' := by
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing u s with
  | ind n ih =>
      subst hn
      by_cases hnb : NoBacktrack s
      · exact ⟨s, hw, hnb⟩
      · have hex : ∃ i, ∃ (_h1 : i + 1 < s.length), s[i].1 = s[i + 1].1 := by
          rw [NoBacktrack, List.isChain_iff_getElem] at hnb
          push Not at hnb
          obtain ⟨i, hi, heq⟩ := hnb
          exact ⟨i, hi, heq⟩
        obtain ⟨i, hi, heq⟩ := hex
        obtain ⟨e₁, v₁, hp1⟩ : ∃ e₁ v₁, s[i] = (e₁, v₁) := ⟨s[i].1, s[i].2, rfl⟩
        obtain ⟨e₂, v₂, hp2⟩ : ∃ e₂ v₂, s[i + 1] = (e₂, v₂) := ⟨s[i + 1].1, s[i + 1].2, rfl⟩
        rw [hp1, hp2] at heq
        dsimp only at heq
        have hdecomp : s = s.take i ++ ((e₁, v₁) :: (e₂, v₂) :: s.drop (i + 2)) := by
          have h1 := (List.take_append_drop i s).symm
          have h2 : s.drop i = (e₁, v₁) :: s.drop (i + 1) := by
            rw [← hp1]; exact List.drop_eq_getElem_cons (by omega)
          have h3 : s.drop (i + 1) = (e₂, v₂) :: s.drop (i + 2) := by
            rw [← hp2]; exact List.drop_eq_getElem_cons hi
          rw [h2, h3] at h1
          exact h1
        rw [hdecomp] at hw
        obtain ⟨x, hw1, hw2⟩ := isWalk_split hw
        cases hw2 with
        | cons _ hj1 hw3 =>
            cases hw3 with
            | cons _ hj2 hw4 =>
                have hsame : x = v₂ := by
                  rw [← heq] at hj2
                  exact joins_other_unique hG hj1.symm hj2
                rw [← hsame] at hw4
                have hw' := hw1.append hw4
                have hlen' : (s.take i ++ s.drop (i + 2)).length < s.length := by
                  simp only [List.length_append, List.length_take, List.length_drop]
                  omega
                exact ih _ hlen' hw' rfl

/-- Uniqueness of non-backtracking walks between two vertices in a forest. -/
public lemma forest_noBacktrack_unique {G : Multigraph} (hG : G.IsValid) {F : Set ℕ}
    (hF : G.IsForest F) {u v : ℕ} {s₁ s₂ : List (ℕ × ℕ)}
    (hw1 : G.IsWalk F u s₁ v) (hnb1 : NoBacktrack s₁)
    (hw2 : G.IsWalk F u s₂ v) (hnb2 : NoBacktrack s₂) :
    s₁ = s₂ := by
  generalize hn : s₁.length + s₂.length = n
  induction n using Nat.strong_induction_on generalizing v s₁ s₂ with
  | ind n ih =>
      subst hn
      cases h1 : s₁.reverse with
      | nil =>
          have hs1 : s₁ = [] := List.reverse_eq_nil_iff.mp h1
          subst hs1
          cases hw1
          cases s₂ with
          | nil => rfl
          | cons _ _ =>
              exfalso
              exact not_closed_noBacktrack_in_forest hG hF _ u _ rfl (List.cons_ne_nil _ _) hw2 hnb2
      | cons p₁ r₁ =>
          cases h2 : s₂.reverse with
          | nil =>
              have hs2 : s₂ = [] := List.reverse_eq_nil_iff.mp h2
              subst hs2
              cases hw2
              exfalso
              have hne1 : s₁ ≠ [] := by intro h; simp [h] at h1
              exact not_closed_noBacktrack_in_forest hG hF _ u _ rfl hne1 hw1 hnb1
          | cons p₂ r₂ =>
              have hs1 : s₁ = r₁.reverse ++ [p₁] := by
                have := congrArg List.reverse h1; simpa using this
              have hs2 : s₂ = r₂.reverse ++ [p₂] := by
                have := congrArg List.reverse h2; simpa using this
              subst hs1; subst hs2
              obtain ⟨x₁, hw1', hlast1⟩ := isWalk_split hw1
              obtain ⟨x₂, hw2', hlast2⟩ := isWalk_split hw2
              cases hlast1 with
              | @cons _ _ _ e₁ _ _ hj1 hnil1 =>
                  cases hnil1
                  cases hlast2 with
                  | @cons _ _ _ e₂ _ _ hj2 hnil2 =>
                      cases hnil2
                      by_cases he : e₁ = e₂
                      · have hx : x₁ = x₂ := by
                          rw [← he] at hj2
                          exact joins_other_unique hG hj1.symm hj2.symm
                        subst hx
                        have hsub : r₁.reverse.length + r₂.reverse.length <
                            (r₁.reverse ++ [(e₁, v)]).length + (r₂.reverse ++ [(e₂, v)]).length := by
                          simp; omega
                        have hpre := ih _ hsub hw1' (noBacktrack_of_append_left hnb1)
                          hw2' (noBacktrack_of_append_left hnb2) rfl
                        rw [hpre, he]
                      · exfalso
                        have hrev := hw2.reverse
                        have hnb_rev := noBacktrack_reverseSteps (u := u) hnb2
                        have hclosed := hw1.append hrev
                        have hnb_closed : NoBacktrack ((r₁.reverse ++ [(e₁, v)]) ++
                            Multigraph.reverseSteps u (r₂.reverse ++ [(e₂, v)])) := by
                          refine noBacktrack_append hnb1 hnb_rev ?_
                          intro a b ha hb
                          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                            List.getLast?_singleton, Option.some.injEq] at ha
                          have hhead := reverseSteps_head?_map_fst u (r₂.reverse ++ [(e₂, v)])
                          rw [hb] at hhead
                          simp only [Option.map_some,
                            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                            List.getLast?_singleton, Option.some.injEq] at hhead
                          subst ha
                          rw [hhead]
                          exact he
                        exact not_closed_noBacktrack_in_forest hG hF _ u _ rfl (by simp)
                          hclosed hnb_closed

/-! ### Properties of `incidentEdges` -/

public lemma mem_incidentEdges_iff {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : F ⊆ Finset.range G.m) {u j v : ℕ} :
    (j, v) ∈ incidentEdges G F u ↔ j ∈ F ∧ G.Joins j u v := by
  unfold incidentEdges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j', _, hres⟩
    split_ifs at hres with hmem
    cases hget : G.edges[j']? with
    | none => rw [hget] at hres; cases hres
    | some e =>
        rcases e with ⟨a, b⟩
        rw [hget] at hres
        dsimp only at hres
        split_ifs at hres with h1 h2
        · cases hres
          exact ⟨hmem, Or.inl (by simpa [h1] using hget)⟩
        · cases hres
          exact ⟨hmem, Or.inr (by simpa [h2] using hget)⟩
  · rintro ⟨hmem, hjoin⟩
    have hjlt : j < G.m := Finset.mem_range.mp (hF hmem)
    refine ⟨j, List.mem_range.mpr hjlt, ?_⟩
    simp only [hmem, ↓reduceIte]
    rcases hjoin with hget | hget
    · rw [hget]; simp
    · rw [hget]
      have hne := (joins_lt_and_ne hG (Or.inr hget)).2.2.2
      simp [Ne.symm hne]

public lemma incidentEdges_fst_nodup (G : Multigraph) (F : Finset ℕ) (u : ℕ) :
    ((incidentEdges G F u).map Prod.fst).Nodup := by
  unfold incidentEdges
  have hgen : ∀ l : List ℕ, List.Sublist ((l.filterMap fun j =>
      if j ∈ F then
        match G.edges[j]? with
        | some (a, b) =>
            if a = u then some (j, b)
            else if b = u then some (j, a)
            else none
        | none => none
      else none).map Prod.fst) l := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
        simp only [List.filterMap_cons]
        split_ifs
        · cases G.edges[j]? with
          | none => exact ih.trans (List.sublist_cons_self j l)
          | some e =>
              rcases e with ⟨a, b⟩
              dsimp only
              split_ifs
              · simpa using List.Sublist.cons_cons j ih
              · simpa using List.Sublist.cons_cons j ih
              · exact ih.trans (List.sublist_cons_self j l)
        · exact ih.trans (List.sublist_cons_self j l)
  exact List.Nodup.sublist (hgen (List.range G.m)) List.nodup_range

/-! ### Subtrees and characterization of `dfsOrder` -/

/-- `InSubtree G F r p v` means the unique non-backtracking walk in `F` from `r` to `v` extends
the prefix walk `p`. -/
@[expose] public def InSubtree (G : Multigraph) (F : Finset ℕ) (r : ℕ) (p : List (ℕ × ℕ))
    (v : ℕ) : Prop :=
  v < G.n ∧ ∃ rest, G.IsWalk (F : Set ℕ) r (p ++ rest) v ∧ NoBacktrack (p ++ rest)

public lemma inSubtree_child_disjoint {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} {p : List (ℕ × ℕ)}
    {c₁ c₂ : ℕ × ℕ} (hne : c₁.1 ≠ c₂.1) {v : ℕ}
    (h1 : InSubtree G F r (p ++ [c₁]) v) (h2 : InSubtree G F r (p ++ [c₂]) v) : False := by
  obtain ⟨_, r₁, hw1, hnb1⟩ := h1
  obtain ⟨_, r₂, hw2, hnb2⟩ := h2
  have heq := forest_noBacktrack_unique hG hF.2.1 hw1 hnb1 hw2 hnb2
  rw [List.append_assoc, List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
  exact hne (congrArg Prod.fst htail.1)

public lemma not_inSubtree_child_self {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r u : ℕ} {p : List (ℕ × ℕ)}
    (hwp : G.IsWalk (F : Set ℕ) r p u) (hnbp : NoBacktrack p)
    {c : ℕ × ℕ} (hsub : InSubtree G F r (p ++ [c]) u) : False := by
  obtain ⟨_, rest, hw, hnb⟩ := hsub
  have heq := forest_noBacktrack_unique hG hF.2.1 hwp hnbp hw hnb
  have hlen := congrArg List.length heq
  simp at hlen

private lemma dfsOrderAux_spec {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    ∀ fuel u (p : List (ℕ × ℕ)),
      G.IsWalk (F : Set ℕ) r p u →
      NoBacktrack p →
      G.n ≤ p.length + fuel →
      (dfsOrderAux G F fuel u (p.getLast?.map Prod.fst)).head? = some u ∧
      (dfsOrderAux G F fuel u (p.getLast?.map Prod.fst)).Nodup ∧
      (∀ v, v ∈ dfsOrderAux G F fuel u (p.getLast?.map Prod.fst) ↔ InSubtree G F r p v) := by
  intro fuel
  induction fuel with
  | zero =>
      intro u p hwp hnbp hfuel
      have hlt := noBacktrack_length_lt hG hF.2.1 hr hwp hnbp
      omega
  | succ fuel ih =>
      intro u p hwp hnbp hfuel
      have hu_lt : u < G.n := isWalk_verts_lt hG hr hwp u (by
        have := isWalk_end_eq hwp
        rw [← this]
        exact List.getLast_mem _)
      set pe := p.getLast?.map Prod.fst
      set children := (incidentEdges G F u).filter fun q => some q.1 ≠ pe
      have hchild_walk : ∀ c ∈ children,
          G.IsWalk (F : Set ℕ) r (p ++ [c]) c.2 ∧ NoBacktrack (p ++ [c]) ∧
          (p ++ [c]).getLast?.map Prod.fst = some c.1 ∧
          G.n ≤ (p ++ [c]).length + fuel := by
        intro c hc
        rw [List.mem_filter] at hc
        obtain ⟨he, hj⟩ := (mem_incidentEdges_iff hG hF.1).mp hc.1
        have hne : some c.1 ≠ pe := of_decide_eq_true hc.2
        have hw' : G.IsWalk (F : Set ℕ) r (p ++ [c]) c.2 :=
          hwp.append (.cons he hj (.nil c.2))
        have hnb' : NoBacktrack (p ++ [c]) := by
          refine noBacktrack_append hnbp (.singleton c) ?_
          intro a b ha hb
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          intro hsame
          apply hne
          simp [pe, ha, hsame]
        exact ⟨hw', hnb', by simp, by simp; omega⟩
      have hchild_spec : ∀ c ∈ children,
          (dfsOrderAux G F fuel c.2 (some c.1)).Nodup ∧
          (∀ v, v ∈ dfsOrderAux G F fuel c.2 (some c.1) ↔ InSubtree G F r (p ++ [c]) v) := by
        intro c hc
        obtain ⟨hw', hnb', hpe', hf'⟩ := hchild_walk c hc
        have h := ih c.2 (p ++ [c]) hw' hnb' hf'
        rw [hpe'] at h
        exact ⟨h.2.1, h.2.2⟩
      simp only [dfsOrderAux]
      refine ⟨rfl, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hu_mem
          rw [List.mem_flatMap] at hu_mem
          obtain ⟨c, hc, hmem⟩ := hu_mem
          exact not_inSubtree_child_self hG hF hwp hnbp ((hchild_spec c hc).2 u |>.mp hmem)
        · rw [List.nodup_flatMap]
          refine ⟨fun c hc => (hchild_spec c hc).1, ?_⟩
          have hcnodup : (children.map Prod.fst).Nodup :=
            List.Nodup.sublist (List.filter_sublist.map Prod.fst) (incidentEdges_fst_nodup G F u)
          have hpair : children.Pairwise (fun c₁ c₂ => c₁.1 ≠ c₂.1) := by
            rw [← List.pairwise_map]
            exact hcnodup
          refine hpair.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne => ?_
          intro v hv1 hv2
          exact inSubtree_child_disjoint hG hF hne
            ((hchild_spec c₁ hc₁).2 v |>.mp hv1)
            ((hchild_spec c₂ hc₂).2 v |>.mp hv2)
      · intro v
        simp only [List.mem_cons, List.mem_flatMap]
        constructor
        · rintro (rfl | ⟨c, hc, hmem⟩)
          · exact ⟨hu_lt, [], by simpa using hwp, by simpa using hnbp⟩
          · obtain ⟨hv_lt, rest, hw', hnb'⟩ := (hchild_spec c hc).2 v |>.mp hmem
            exact ⟨hv_lt, c :: rest, by simpa [List.append_assoc] using hw',
              by simpa [List.append_assoc] using hnb'⟩
        · rintro ⟨hv_lt, rest, hw', hnb'⟩
          cases rest with
          | nil =>
              left
              simp only [List.append_nil] at hw'
              exact (isWalk_end_eq hw').symm.trans (isWalk_end_eq hwp)
          | cons c rest' =>
              right
              have hsplit : G.IsWalk (F : Set ℕ) r p u ∧ G.IsWalk (F : Set ℕ) u (c :: rest') v := by
                obtain ⟨u', hw1, hw2⟩ := isWalk_split hw'
                have hu' : u' = u := (isWalk_end_eq hw1).symm.trans (isWalk_end_eq hwp)
                subst hu'
                exact ⟨hw1, hw2⟩
              cases hsplit.2 with
              | @cons _ vc _ ec _ he hj _ =>
                  have hc_inc : (ec, vc) ∈ incidentEdges G F u :=
                    (mem_incidentEdges_iff hG hF.1).mpr ⟨he, hj⟩
                  have hc_ne : some ec ≠ pe := by
                    intro hpe_eq
                    cases hp_last : p.getLast? with
                    | none => simp [pe, hp_last] at hpe_eq
                    | some q =>
                        simp only [pe, hp_last, Option.map_some, Option.some.injEq] at hpe_eq
                        have hne_p : p ≠ [] := by intro h; simp [h] at hp_last
                        have hp_eq : p = p.dropLast ++ [q] := by
                          have := List.dropLast_append_getLast hne_p
                          have hql : p.getLast hne_p = q := by
                            rw [List.getLast?_eq_some_getLast hne_p] at hp_last
                            exact Option.some.inj hp_last
                          rw [hql] at this; exact this.symm
                        rw [hp_eq, List.append_assoc] at hnb'
                        have hnb_qc := noBacktrack_of_append_right hnb'
                        cases hnb_qc with
                        | cons_cons hneq _ => exact hneq hpe_eq.symm
                  have hc_mem : (ec, vc) ∈ children :=
                    List.mem_filter.mpr ⟨hc_inc, decide_eq_true hc_ne⟩
                  refine ⟨(ec, vc), hc_mem, (hchild_spec (ec, vc) hc_mem).2 v |>.mpr ?_⟩
                  exact ⟨hv_lt, rest', by simpa [List.append_assoc] using hw',
                    by simpa [List.append_assoc] using hnb'⟩

public lemma dfsOrder_head? {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    (dfsOrder G F r).head? = some r :=
  (dfsOrderAux_spec hG hF hr G.n r [] (.nil r) .nil (by simp)).1

public lemma dfsOrder_nodup {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    (dfsOrder G F r).Nodup :=
  (dfsOrderAux_spec hG hF hr G.n r [] (.nil r) .nil (by simp)).2.1

public lemma mem_dfsOrder_iff {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) (v : ℕ) :
    v ∈ dfsOrder G F r ↔ v < G.n := by
  have hspec := (dfsOrderAux_spec hG hF hr G.n r [] (.nil r) .nil (by simp)).2.2 v
  change v ∈ dfsOrder G F r ↔ InSubtree G F r [] v at hspec
  rw [hspec]
  constructor
  · exact fun h => h.1
  · intro hv
    obtain ⟨s, hw⟩ := hF.2.2 r hr v hv
    obtain ⟨s', hw', hnb'⟩ := exists_noBacktrack_walk hG hw
    exact ⟨hv, s', hw', hnb'⟩

public lemma dfsOrder_eq_cons_tail {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    dfsOrder G F r = r :: (dfsOrder G F r).tail := by
  have hh := dfsOrder_head? hG hF hr
  cases h : dfsOrder G F r with
  | nil => simp [h] at hh
  | cons a l =>
      rw [h] at hh
      have : a = r := Option.some.inj hh
      subst this; rfl

public lemma dfsOrder_tail_nodup {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    (dfsOrder G F r).tail.Nodup := by
  have h := dfsOrder_nodup hG hF hr
  rw [dfsOrder_eq_cons_tail hG hF hr, List.nodup_cons] at h
  exact h.2

public lemma mem_dfsOrder_tail_iff {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) (v : ℕ) :
    v ∈ (dfsOrder G F r).tail ↔ v < G.n ∧ v ≠ r := by
  have hnd := dfsOrder_nodup hG hF hr
  have heq := dfsOrder_eq_cons_tail hG hF hr
  rw [heq, List.nodup_cons] at hnd
  constructor
  · intro hv
    have hv' : v ∈ dfsOrder G F r := by rw [heq]; exact List.mem_cons_of_mem _ hv
    exact ⟨(mem_dfsOrder_iff hG hF hr v).mp hv', fun h => hnd.1 (h ▸ hv)⟩
  · rintro ⟨hv, hne⟩
    have hv' : v ∈ dfsOrder G F r := (mem_dfsOrder_iff hG hF hr v).mpr hv
    rw [heq, List.mem_cons] at hv'
    exact hv'.resolve_left hne

end Arboricity.Choose
