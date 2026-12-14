module

public import Arboricity.Choose.Defs
import Arboricity.Choose.TreeWalk
import Arboricity.Graph.Walks
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# Euler-tour DFS walk and edge-entry count

This file proves the edge-traversal property of `dfsWalk G F r` on a spanning tree `F` of a valid
multigraph `G` (the proof of Lemma 5.3):

* Every edge of `F` is traversed once in each direction by `dfsWalk G F r`
  (`dfsWalk_count_directed`).
* Consequently, `dfsWalk G F r` enters any vertex set `S` exactly `cut G F S` times
  (`countEntries_dfsWalk`).
-/

namespace Arboricity.Choose

/-- Number of times a vertex sequence `u :: rest` enters `S` (moves from `∉ S` to `∈ S`). -/
@[expose] public def countEntries (S : Finset ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, v :: vs => (if prev ∉ S ∧ v ∈ S then 1 else 0) + countEntries S v vs

/-- `directedSteps u steps` converts a walk `u, (e₁, v₁), …, (e_ℓ, v_ℓ)` into its list of
directed edge traversals `(from, edge, to)`. -/
private def directedSteps : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | u, (e, v) :: rest => (u, e, v) :: directedSteps v rest

private lemma directedSteps_append {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {s₁ s₂ : List (ℕ × ℕ)} (h1 : G.IsWalk F u s₁ v) :
    directedSteps u (s₁ ++ s₂) = directedSteps u s₁ ++ directedSteps v s₂ := by
  induction h1 with
  | nil _ => rfl
  | cons _ _ _ ih => simp [directedSteps, ih]

private lemma isWalk_dfsWalkAux {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hFsub : F ⊆ Finset.range G.m) :
    ∀ fuel u pe, G.IsWalk (F : Set ℕ) u (dfsWalkAux G F fuel u pe) u := by
  intro fuel
  induction fuel with
  | zero => intro u _; exact .nil u
  | succ fuel ih =>
      intro u pe
      simp only [dfsWalkAux]
      have hgen : ∀ l : List (ℕ × ℕ),
          (∀ p ∈ l, p.1 ∈ F ∧ G.Joins p.1 u p.2) →
          G.IsWalk (F : Set ℕ) u
            (l.flatMap fun p => (p.1, p.2) :: dfsWalkAux G F fuel p.2 (some p.1) ++ [(p.1, u)]) u := by
        intro l hl
        induction l with
        | nil => exact .nil u
        | cons p l ihl =>
            obtain ⟨he, hj⟩ := hl p (List.mem_cons_self ..)
            have hchild : G.IsWalk (F : Set ℕ) u
                ((p.1, p.2) :: dfsWalkAux G F fuel p.2 (some p.1) ++ [(p.1, u)]) u := by
              refine .cons he hj ?_
              exact (ih p.2 (some p.1)).append (.cons he hj.symm (.nil u))
            exact hchild.append (ihl fun q hq => hl q (List.mem_cons_of_mem _ hq))
      refine hgen _ fun p hp => ?_
      rw [List.mem_filter] at hp
      exact (mem_incidentEdges_iff hG hFsub).mp hp.1

/-- Edge `e` lies in the subtree rooted at walk `p` if its downward traversal (away from `r`)
extends `p`. -/
private def EdgeInSubtree (G : Multigraph) (F : Finset ℕ) (r : ℕ) (p : List (ℕ × ℕ)) (e : ℕ) :
    Prop :=
  e ∈ F ∧ ∃ a b rest, G.IsWalk (F : Set ℕ) r (p ++ rest ++ [(e, b)]) b ∧
    NoBacktrack (p ++ rest ++ [(e, b)]) ∧
    G.IsWalk (F : Set ℕ) r (p ++ rest) a ∧ G.Joins e a b

/-- Every edge `e ∈ F` has an orientation away from `r`. -/
private lemma edge_has_orientation {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {e a b : ℕ}
    (he : e ∈ F) (hj : G.Joins e a b) :
    (∃ p, G.IsWalk (F : Set ℕ) r (p ++ [(e, b)]) b ∧ NoBacktrack (p ++ [(e, b)]) ∧
          G.IsWalk (F : Set ℕ) r p a) ∨
    (∃ p, G.IsWalk (F : Set ℕ) r (p ++ [(e, a)]) a ∧ NoBacktrack (p ++ [(e, a)]) ∧
          G.IsWalk (F : Set ℕ) r p b) := by
  have ⟨_, ha_lt, _, _⟩ := joins_lt_and_ne hG hj
  obtain ⟨s, hws⟩ := hF.2.2 r hr a ha_lt
  obtain ⟨p, hwp, hnbp⟩ := exists_noBacktrack_walk hG hws
  by_cases hlast : p.getLast?.map Prod.fst = some e
  · right
    cases hrev : p.reverse with
    | nil =>
        have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
        simp [hp0] at hlast
    | cons last q =>
        have hp_eq : p = q.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hp_eq] at hlast hwp hnbp
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
        obtain ⟨x, hwq, hlast_w⟩ := isWalk_split hwp
        cases hlast_w with
        | @cons _ _ _ e_last _ _ hj_last hnil =>
            cases hnil
            have he_eq : e_last = e := hlast
            subst he_eq
            have hxb : x = b := joins_other_unique hG hj_last.symm hj
            subst hxb
            exact ⟨q.reverse, hwp, hnbp, hwq⟩
  · left
    refine ⟨p, hwp.append (.cons he hj (.nil b)), ?_, hwp⟩
    refine noBacktrack_append hnbp (.singleton (e, b)) ?_
    intro x y hx hy
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    intro hsame
    apply hlast
    simp [hx, hsame]

private lemma not_edgeInSubtree_child_self {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r u : ℕ} {p : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (hwp : G.IsWalk (F : Set ℕ) r p u) (hj_c : G.Joins c.1 u c.2) :
    ¬ EdgeInSubtree G F r (p ++ [c]) c.1 := by
  rintro ⟨_, a, b, rest, hw_e, hnb_e, _, _⟩
  cases rest with
  | nil =>
      rw [List.append_nil, List.append_assoc] at hnb_e
      cases noBacktrack_of_append_right hnb_e with
      | cons_cons hneq _ => exact hneq rfl
  | cons d rest' =>
      have hnd := forest_nodup_of_noBacktrack hG hF.2.1 hw_e hnb_e
      obtain ⟨z, _, hw_last⟩ := isWalk_split hw_e
      cases hw_last with
      | cons _ hj_last hnil =>
          cases hnil
          have hzb := hj_c.eq_endpoints hj_last
          have hu_in : u ∈ r :: (p ++ [c] ++ (d :: rest')).map Prod.snd := by
            have hmem_p : u ∈ r :: p.map Prod.snd := isWalk_end_eq hwp ▸ List.getLast_mem _
            rcases List.mem_cons.mp hmem_p with hru | hmp
            · exact hru ▸ List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (by simp [hmp])
          have hc2_in : c.2 ∈ r :: (p ++ [c] ++ (d :: rest')).map Prod.snd :=
            List.mem_cons_of_mem _ (by simp)
          have hb_in : b ∈ r :: (p ++ [c] ++ (d :: rest')).map Prod.snd := by
            rcases hzb with ⟨_, h⟩ | ⟨h, _⟩
            · exact h ▸ hc2_in
            · exact h ▸ hu_in
          have hnd' : ((r :: (p ++ [c] ++ (d :: rest')).map Prod.snd) ++ [b]).Nodup := by
            simpa [List.map_append] using hnd
          rw [List.nodup_append] at hnd'
          exact hnd'.2.2 b hb_in b (List.mem_singleton_self b) rfl

private lemma sum_indicator_of_unique {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (hnd : l.Nodup) (hun : ∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) :
    (l.map fun c => if P c then 1 else 0).sum = if ∃ c ∈ l, P c then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ihl =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : P a
      · have hnone : ∀ b ∈ l, ¬ P b := fun b hb hpb =>
          hnd.1 ((hun a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) ha hpb) ▸ hb)
        have hzero : (l.map fun c => if P c then 1 else 0).sum = 0 := by
          have : l.map (fun c => if P c then 1 else 0) = l.map (fun _ => 0) :=
            List.map_congr_left fun b hb => by simp only [hnone b hb, ↓reduceIte]
          rw [this]; simp
        simp only [ha, ↓reduceIte, hzero]
        have hex : ∃ c ∈ a :: l, P c := ⟨a, List.mem_cons_self .., ha⟩
        simp only [hex, ↓reduceIte]
      · simp only [ha, ↓reduceIte, Nat.zero_add]
        rw [ihl hnd.2 (fun x hx y hy => hun x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
        congr 1
        exact propext ⟨fun ⟨c, hc, hpc⟩ => ⟨c, List.mem_cons_of_mem _ hc, hpc⟩,
          fun ⟨c, hc, hpc⟩ => by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact absurd hpc ha
            · exact ⟨c, hc', hpc⟩⟩

open Classical in
/-- Every edge in `EdgeInSubtree G F r p` is traversed once in each direction by `dfsWalkAux`,
and no edge outside it is traversed at all. -/
private lemma dfsWalkAux_count_directed {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    ∀ fuel u (p : List (ℕ × ℕ)),
      G.IsWalk (F : Set ℕ) r p u →
      NoBacktrack p →
      G.n ≤ p.length + fuel →
      ∀ (x e y : ℕ),
        (directedSteps u (dfsWalkAux G F fuel u (p.getLast?.map Prod.fst))).count (x, e, y) =
          if e ∈ F ∧ G.Joins e x y ∧ EdgeInSubtree G F r p e then 1 else 0 := by
  intro fuel
  induction fuel with
  | zero =>
      intro u p hwp hnbp hfuel
      have hlt := noBacktrack_length_lt hG hF.2.1 hr hwp hnbp
      omega
  | succ fuel ih =>
      intro u p hwp hnbp hfuel x e y
      set pe := p.getLast?.map Prod.fst
      set children := (incidentEdges G F u).filter fun q => some q.1 ≠ pe
      have hchild_walk : ∀ c ∈ children,
          c.1 ∈ F ∧ G.Joins c.1 u c.2 ∧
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
          intro hsame; apply hne; simp [pe, ha, hsame]
        exact ⟨he, hj, hw', hnb', by simp, by simp; omega⟩
      have hdir_flat : ∀ l : List (ℕ × ℕ),
          (∀ c ∈ l, c.1 ∈ F ∧ G.Joins c.1 u c.2) →
          directedSteps u (l.flatMap fun c => (c.1, c.2) :: dfsWalkAux G F fuel c.2 (some c.1) ++ [(c.1, u)]) =
          l.flatMap fun c =>
            (u, c.1, c.2) :: directedSteps c.2 (dfsWalkAux G F fuel c.2 (some c.1)) ++ [(c.2, c.1, u)] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons c l ihl =>
            obtain ⟨he, hj⟩ := hl c (List.mem_cons_self ..)
            have hw_c : G.IsWalk (F : Set ℕ) u
                ((c.1, c.2) :: dfsWalkAux G F fuel c.2 (some c.1) ++ [(c.1, u)]) u :=
              .cons he hj ((isWalk_dfsWalkAux hG hF.1 fuel c.2 (some c.1)).append
                (.cons he hj.symm (.nil u)))
            simp only [List.flatMap_cons]
            rw [directedSteps_append hw_c, ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
            congr 1
            simp only [List.cons_append, directedSteps]
            congr 1
            rw [directedSteps_append (isWalk_dfsWalkAux hG hF.1 fuel c.2 (some c.1))]
            rfl
      simp only [dfsWalkAux]
      rw [hdir_flat children (fun c hc => ⟨(hchild_walk c hc).1, (hchild_walk c hc).2.1⟩)]
      have hcount_flat : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → List (ℕ × ℕ × ℕ)),
          (l.flatMap f).count (x, e, y) = (l.map fun c => (f c).count (x, e, y)).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons a l ihl => simp [List.count_append, ihl]
      rw [hcount_flat]
      have hchild_term : ∀ c ∈ children,
          ((u, c.1, c.2) :: directedSteps c.2 (dfsWalkAux G F fuel c.2 (some c.1)) ++ [(c.2, c.1, u)]).count
            (x, e, y) =
          if e ∈ F ∧ G.Joins e x y ∧ (e = c.1 ∨ EdgeInSubtree G F r (p ++ [c]) e) then 1 else 0 := by
        intro c hc
        obtain ⟨he_c, hj_c, hw_c, hnb_c, hpe_c, hf_c⟩ := hchild_walk c hc
        have hih := ih c.2 (p ++ [c]) hw_c hnb_c hf_c x e y
        rw [hpe_c] at hih
        have hne_c : u ≠ c.2 := (joins_lt_and_ne hG hj_c).2.2.2
        have hnot_sub : ¬ EdgeInSubtree G F r (p ++ [c]) c.1 :=
          not_edgeInSubtree_child_self hG hF hwp hj_c
        simp only [List.cons_append, List.count_cons, List.count_append]
        rw [hih]
        by_cases hec : e = c.1
        · subst hec
          simp only [hnot_sub, and_false, ↓reduceIte, or_false, he_c, true_and, and_true]
          by_cases hjxy : G.Joins c.1 x y
          · simp only [hjxy, ↓reduceIte]
            rcases hj_c.eq_endpoints hjxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [Ne.symm hne_c]
            · simp [hne_c]
          · simp only [hjxy, ↓reduceIte]
            have h1 : ((u, c.1, c.2) == (x, c.1, y)) = false := by
              rw [beq_eq_false_iff_ne]
              intro h; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact hjxy (h1 ▸ h2 ▸ hj_c)
            have h2 : ((c.2, c.1, u) == (x, c.1, y)) = false := by
              rw [beq_eq_false_iff_ne]
              intro h; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact hjxy (h1 ▸ h2 ▸ hj_c.symm)
            simp [h1, h2]
        · have h1 : ((u, c.1, c.2) == (x, e, y)) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; exact hec (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          have h2 : ((c.2, c.1, u) == (x, e, y)) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; exact hec (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp [h1, h2, hec]
      rw [List.map_congr_left hchild_term]
      have hunique : ∀ c₁ ∈ children, ∀ c₂ ∈ children,
          (e = c₁.1 ∨ EdgeInSubtree G F r (p ++ [c₁]) e) →
          (e = c₂.1 ∨ EdgeInSubtree G F r (p ++ [c₂]) e) → c₁ = c₂ := by
        intro c₁ hc₁ c₂ hc₂ h1 h2
        have hwalk_of : ∀ c ∈ children, (e = c.1 ∨ EdgeInSubtree G F r (p ++ [c]) e) →
            ∃ a b rest, G.IsWalk (F : Set ℕ) r (p ++ [c] ++ rest) b ∧ NoBacktrack (p ++ [c] ++ rest) ∧
              (p ++ [c] ++ rest).getLast?.map Prod.fst = some e ∧ G.Joins e a b := by
          intro c hc hor
          obtain ⟨_, hj_c, hw_c, hnb_c, _, _⟩ := hchild_walk c hc
          rcases hor with rfl | ⟨_, a, b, rest, hw_e, hnb_e, _, hj_e⟩
          · exact ⟨u, c.2, [], by simpa using hw_c, by simpa using hnb_c, by simp, hj_c⟩
          · refine ⟨a, b, rest ++ [(e, b)], by simpa [List.append_assoc] using hw_e,
              by simpa [List.append_assoc] using hnb_e, ?_, hj_e⟩
            rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
        obtain ⟨a₁, b₁, r₁, hw1, hnb1, _, hj1⟩ := hwalk_of c₁ hc₁ h1
        obtain ⟨a₂, b₂, r₂, hw2, hnb2, hl2, hj2⟩ := hwalk_of c₂ hc₂ h2
        by_contra hne_c
        have hb_cases : b₁ = b₂ ∨ b₁ = a₂ := by
          rcases hj1.eq_endpoints hj2 with ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        rcases hb_cases with rfl | rfl
        · have heq := forest_noBacktrack_unique hG hF.2.1 hw1 hnb1 hw2 hnb2
          rw [List.append_assoc, List.append_assoc] at heq
          have htail := List.append_cancel_left heq
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
          exact hne_c htail.1
        · cases r₂ with
          | nil =>
              have hbe : b₁ = u := by
                simp only [List.append_nil] at hw2 hl2
                have hce : c₂.1 = e := by simpa using hl2
                have hjc2 := (hchild_walk c₂ hc₂).2.1
                rw [hce] at hjc2
                have hb2 : c₂.2 = b₂ :=
                  (isWalk_end_eq (hchild_walk c₂ hc₂).2.2.1).symm.trans (isWalk_end_eq hw2)
                rw [hb2] at hjc2
                exact joins_other_unique hG hj2.symm hjc2.symm
              subst b₁
              exact not_inSubtree_child_self hG hF hwp hnbp
                ⟨isWalk_verts_lt hG hr hwp u (isWalk_end_eq hwp ▸ List.getLast_mem _), r₁, hw1, hnb1⟩
          | cons d r₂' =>
              have hne_r2 : d :: r₂' ≠ [] := List.cons_ne_nil _ _
              set pref := (d :: r₂').dropLast
              obtain ⟨e_last, v_last, hlast_eq⟩ : ∃ e_last v_last, (d :: r₂').getLast hne_r2 = (e_last, v_last) :=
                ⟨((d :: r₂').getLast hne_r2).1, ((d :: r₂').getLast hne_r2).2, rfl⟩
              have hr2_eq : d :: r₂' = pref ++ [(e_last, v_last)] := by
                rw [← hlast_eq]; exact (List.dropLast_append_getLast hne_r2).symm
              rw [hr2_eq, ← List.append_assoc] at hw2 hnb2 hl2
              obtain ⟨z, hw_z, hw_last⟩ := isWalk_split hw2
              cases hw_last with
              | cons _ hj_last hnil =>
                  cases hnil
                  have hle : e_last = e := by
                    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl2
                    simpa using hl2
                  subst hle
                  have hzb : z = b₁ := joins_other_unique hG hj_last.symm hj2.symm
                  subst z
                  have heq := forest_noBacktrack_unique hG hF.2.1 hw1 hnb1 hw_z
                    (noBacktrack_of_append_left hnb2)
                  rw [List.append_assoc, List.append_assoc] at heq
                  have htail := List.append_cancel_left heq
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
                  exact hne_c htail.1
      have hex_iff : EdgeInSubtree G F r p e ↔
          ∃ c ∈ children, e = c.1 ∨ EdgeInSubtree G F r (p ++ [c]) e := by
        constructor
        · rintro ⟨heF, a, b, rest, hw_e, hnb_e, hw_a, hj_e⟩
          cases rest with
          | nil =>
              simp only [List.append_nil] at hw_e hnb_e hw_a
              have hau : a = u := (isWalk_end_eq hw_a).symm.trans (isWalk_end_eq hwp)
              subst a
              have hc_inc : (e, b) ∈ incidentEdges G F u :=
                (mem_incidentEdges_iff hG hF.1).mpr ⟨heF, hj_e⟩
              have hc_ne : some e ≠ pe := by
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
                    rw [hp_eq, List.append_assoc] at hnb_e
                    cases noBacktrack_of_append_right hnb_e with
                    | cons_cons hneq _ => exact hneq hpe_eq.symm
              exact ⟨(e, b), List.mem_filter.mpr ⟨hc_inc, decide_eq_true hc_ne⟩, Or.inl rfl⟩
          | cons c rest' =>
              obtain ⟨u', hw_p', hw_rest⟩ := isWalk_split hw_a
              have hu' : u' = u := (isWalk_end_eq hw_p').symm.trans (isWalk_end_eq hwp)
              subst u'
              cases hw_rest with
              | @cons _ vc _ ec _ he_c hj_c _ =>
                  have hc_inc : (ec, vc) ∈ incidentEdges G F u :=
                    (mem_incidentEdges_iff hG hF.1).mpr ⟨he_c, hj_c⟩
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
                        rw [hp_eq, List.append_assoc, List.append_assoc] at hnb_e
                        cases noBacktrack_of_append_right hnb_e with
                        | cons_cons hneq _ => exact hneq hpe_eq.symm
                  refine ⟨(ec, vc), List.mem_filter.mpr ⟨hc_inc, decide_eq_true hc_ne⟩,
                    Or.inr ⟨heF, a, b, rest', ?_, ?_, ?_, hj_e⟩⟩
                  · simpa [List.append_assoc] using hw_e
                  · simpa [List.append_assoc] using hnb_e
                  · simpa [List.append_assoc] using hw_a
        · rintro ⟨c, hc, hor⟩
          obtain ⟨he_c, hj_c, hw_c, hnb_c, _, _⟩ := hchild_walk c hc
          rcases hor with rfl | ⟨heF, a, b, rest, hw_e, hnb_e, hw_a, hj_e⟩
          · exact ⟨he_c, u, c.2, [], by simpa using hw_c, by simpa using hnb_c, by simpa using hwp, hj_c⟩
          · exact ⟨heF, a, b, c :: rest, by simpa [List.append_assoc] using hw_e,
              by simpa [List.append_assoc] using hnb_e, by simpa [List.append_assoc] using hw_a, hj_e⟩
      have hchildren_nodup : children.Nodup :=
        List.Nodup.of_map Prod.fst (List.Nodup.sublist (List.filter_sublist.map Prod.fst)
          (incidentEdges_fst_nodup G F u))
      rw [sum_indicator_of_unique children
        (fun c => e ∈ F ∧ G.Joins e x y ∧ (e = c.1 ∨ EdgeInSubtree G F r (p ++ [c]) e))
        hchildren_nodup
        (fun c₁ hc₁ c₂ hc₂ h1 h2 => hunique c₁ hc₁ c₂ hc₂ h1.2.2 h2.2.2)]
      congr 1
      exact propext ⟨fun ⟨c, hc, h1, h2, h3⟩ => ⟨h1, h2, hex_iff.mpr ⟨c, hc, h3⟩⟩,
        fun ⟨h1, h2, h3⟩ => let ⟨c, hc, h4⟩ := hex_iff.mp h3; ⟨c, hc, h1, h2, h4⟩⟩

open Classical in
/-- Every edge `e ∈ F` appears once in each direction in `dfsWalk G F r`. -/
private lemma dfsWalk_count_directed {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) (x e y : ℕ) :
    (directedSteps r (dfsWalk G F r)).count (x, e, y) =
      if e ∈ F ∧ G.Joins e x y then 1 else 0 := by
  have h := dfsWalkAux_count_directed hG hF hr G.n r [] (.nil r) .nil (by simp) x e y
  have heq : (e ∈ F ∧ G.Joins e x y ∧ EdgeInSubtree G F r [] e) ↔ (e ∈ F ∧ G.Joins e x y) := by
    refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h1, ?_⟩⟩
    rcases edge_has_orientation hG hF hr h1 h2 with ⟨p, hw, hnb, hwa⟩ | ⟨p, hw, hnb, hwb⟩
    · exact ⟨x, y, p, hw, hnb, hwa, h2⟩
    · exact ⟨y, x, p, hw, hnb, hwb, h2.symm⟩
  simpa only [dfsWalk, List.getLast?_nil, Option.map_none, heq] using h

private lemma countEntries_eq_countP_directed (S : Finset ℕ) (u : ℕ) (steps : List (ℕ × ℕ)) :
    countEntries S u (steps.map Prod.snd) =
      (directedSteps u steps).countP fun t => decide (t.1 ∉ S ∧ t.2.2 ∈ S) := by
  induction steps generalizing u with
  | nil => simp [countEntries, directedSteps]
  | cons p steps ih =>
      simp only [List.map_cons, countEntries, directedSteps, List.countP_cons, ih]
      by_cases h : u ∉ S ∧ p.2 ∈ S
      · simp [h]; omega
      · simp [h]

private lemma countP_eq_sum_count {α : Type*} [DecidableEq α] (l : List α) (P : α → Bool)
    (T : Finset α) (hsub : ∀ a ∈ l, P a = true → a ∈ T) :
    l.countP P = ∑ a ∈ T.filter (fun a => P a = true), l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hsub' : ∀ a ∈ l, P a = true → a ∈ T := fun a ha => hsub a (List.mem_cons_of_mem _ ha)
      rw [List.countP_cons, ih hsub']
      have hcount_step : (∑ a ∈ T.filter (fun a => P a = true), (x :: l).count a) =
          (∑ a ∈ T.filter (fun a => P a = true), l.count a) +
          ∑ a ∈ T.filter (fun a => P a = true), if x = a then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [List.count_cons]
        by_cases hxa : x = a <;> simp [hxa]
      rw [hcount_step]
      by_cases hx : P x = true
      · have hxT : x ∈ T.filter (fun a => P a = true) :=
          Finset.mem_filter.mpr ⟨hsub x (List.mem_cons_self ..) hx, hx⟩
        have h1 : (∑ a ∈ T.filter (fun a => P a = true), if x = a then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hbx; simp [Ne.symm hbx]
          · intro hnot; exact absurd hxT hnot
        simp [hx, h1]
      · have h0 : (∑ a ∈ T.filter (fun a => P a = true), if x = a then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [Finset.mem_filter] at ha
          have hne : x ≠ a := fun h => hx (h ▸ ha.2)
          simp [hne]
        simp [hx, h0]

/-- The DFS walk of `F` from `r` enters `S` exactly `cut G F S` times (the proof of Lemma 5.3). -/
public theorem countEntries_dfsWalk {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) (S : Finset ℕ) :
    countEntries S r ((dfsWalk G F r).map Prod.snd) = cut G F S := by
  rw [countEntries_eq_countP_directed]
  set L := directedSteps r (dfsWalk G F r)
  have hmem_L : ∀ t ∈ L, t.2.1 ∈ F ∧ G.Joins t.2.1 t.1 t.2.2 := by
    intro ⟨a, e, b⟩ ht
    have hc : 0 < L.count (a, e, b) := List.count_pos_iff.mpr ht
    rw [dfsWalk_count_directed hG hF hr a e b] at hc
    split_ifs at hc with h
    · exact h
    · omega
  let toTriple (e : ℕ) : ℕ × ℕ × ℕ :=
    match G.edges[e]? with
    | some (a, b) => if a ∉ S ∧ b ∈ S then (a, e, b) else (b, e, a)
    | none => (0, e, 0)
  have htoTriple_mem : ∀ e ∈ F.filter (IsCutEdge G S),
      let t := toTriple e
      t.2.1 = e ∧ G.Joins e t.1 t.2.2 ∧ t.1 ∉ S ∧ t.2.2 ∈ S := by
    intro e he
    rw [Finset.mem_filter] at he
    have hcut := he.2
    unfold IsCutEdge at hcut
    cases hget : G.edges[e]? with
    | none => simp [hget] at hcut
    | some p =>
        rcases p with ⟨a, b⟩
        rw [hget] at hcut
        simp only [Option.any_some, decide_eq_true_eq] at hcut
        dsimp only [toTriple]
        rw [hget]
        dsimp only
        rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]; exact Or.inr hget
        · simp [h1, h2]; exact Or.inl hget
  set T := (F.filter (IsCutEdge G S)).image toTriple
  have hsub : ∀ t ∈ L, decide (t.1 ∉ S ∧ t.2.2 ∈ S) = true → t ∈ T := by
    intro ⟨a, e, b⟩ ht hdec
    have ⟨ha, hb⟩ : a ∉ S ∧ b ∈ S := of_decide_eq_true hdec
    have ⟨heF, hj⟩ := hmem_L (a, e, b) ht
    have hcut : IsCutEdge G S e := by
      unfold IsCutEdge
      rcases hj with hget | hget <;> simp [hget, ha, hb]
    have he_mem : e ∈ F.filter (IsCutEdge G S) := Finset.mem_filter.mpr ⟨heF, hcut⟩
    rw [Finset.mem_image]
    refine ⟨e, he_mem, ?_⟩
    rcases hj with hget | hget
    · simp [toTriple, hget, ha, hb]
    · simp only [toTriple, hget]
      have hnot : ¬ (b ∉ S ∧ a ∈ S) := fun h => h.1 hb
      simp only [hnot, ↓reduceIte]
  rw [countP_eq_sum_count L _ T hsub]
  have hfilt : T.filter (fun t => decide (t.1 ∉ S ∧ t.2.2 ∈ S) = true) = T := by
    rw [Finset.filter_eq_self]
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨e, he, rfl⟩ := ht
    have ⟨_, _, h1, h2⟩ := htoTriple_mem e he
    exact decide_eq_true ⟨h1, h2⟩
  rw [hfilt]
  have hsum1 : ∑ t ∈ T, L.count t = T.card := by
    calc ∑ t ∈ T, L.count t
        = ∑ _t ∈ T, 1 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.mem_image] at ht
            obtain ⟨e, he, rfl⟩ := ht
            have heF := (Finset.mem_filter.mp he).1
            have ⟨h21, hj, _, _⟩ := htoTriple_mem e he
            have hcount := dfsWalk_count_directed hG hF hr (toTriple e).1 (toTriple e).2.1 (toTriple e).2.2
            have hteq : toTriple e = ((toTriple e).1, e, (toTriple e).2.2) := by
              rcases h : toTriple e with ⟨a, e', b⟩
              rw [h] at h21
              exact congrArg (fun x => (a, x, b)) h21
            rw [h21] at hcount
            rw [hteq]
            have hcond : e ∈ F ∧ G.Joins e (toTriple e).1 (toTriple e).2.2 := ⟨heF, hj⟩
            simp only [L, hcount, hcond, and_self, ↓reduceIte]
      _ = T.card := by simp
  rw [hsum1]
  have hinj : Set.InjOn toTriple (F.filter (IsCutEdge G S) : Set ℕ) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := (htoTriple_mem e₁ he₁).1
    have h2 := (htoTriple_mem e₂ he₂).1
    have h := congrArg (fun t => t.2.1) heq
    rw [h1, h2] at h
    exact h
  exact Finset.card_image_of_injOn hinj

end Arboricity.Choose
