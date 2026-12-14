module

public import Arboricity.Choose.Defs
import Arboricity.Choose.TreeWalk
import Arboricity.Choose.DFSWalk
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Lemma 5.3 (DFS intervals)

This file proves **Lemma 5.3** (Section 5.2):

> For every `S ⊆ V \ {r}` with `w(S) > cut_{F_i}(S)`, there is an interval `I` in the DFS order
> of `F_i` such that `I ⊆ S` and `w(I) > 1`.

Following the proof of Lemma 5.3, we show that recording first visits along `dfsWalk G F r`
produces `dfsOrder G F r`, and decomposing first visits at entries into `S` splits the vertices
of `S` into at most `countEntries S r ((dfsWalk G F r).map Prod.snd) = cut G F S` intervals in
`dfsOrder G F r`, so at least one interval has weight greater than `1`.
-/

namespace Arboricity.Choose

/-- Vertices visited for the first time along a vertex list, starting from already-seen set `seen`. -/
private def firstVisitsAux : Finset ℕ → List ℕ → List ℕ
  | _, [] => []
  | seen, v :: vs =>
      if v ∈ seen then firstVisitsAux seen vs
      else v :: firstVisitsAux (insert v seen) vs

private lemma firstVisitsAux_append (seen : Finset ℕ) (l₁ l₂ : List ℕ) :
    firstVisitsAux seen (l₁ ++ l₂) =
      firstVisitsAux seen l₁ ++ firstVisitsAux (seen ∪ l₁.toFinset) l₂ := by
  induction l₁ generalizing seen with
  | nil => simp [firstVisitsAux]
  | cons v l₁ ih =>
      simp only [List.cons_append, firstVisitsAux, List.toFinset_cons]
      by_cases hv : v ∈ seen
      · simp only [hv, ↓reduceIte]
        rw [ih seen]
        have hun : seen ∪ insert v l₁.toFinset = seen ∪ l₁.toFinset := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨fun h => by rcases h with h | rfl | h <;> [exact Or.inl h; exact Or.inl hv; exact Or.inr h],
            fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))⟩
        rw [hun]
      · simp only [hv, ↓reduceIte]
        rw [ih (insert v seen)]
        have hun : insert v seen ∪ l₁.toFinset = seen ∪ insert v l₁.toFinset := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [hun, List.cons_append]

private lemma dfsWalkAux_verts_subset {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    ∀ fuel u (p : List (ℕ × ℕ)),
      G.IsWalk (F : Set ℕ) r p u →
      NoBacktrack p →
      G.n ≤ p.length + fuel →
      ∀ v ∈ u :: (dfsWalkAux G F fuel u (p.getLast?.map Prod.fst)).map Prod.snd,
        InSubtree G F r p v := by
  intro fuel
  induction fuel with
  | zero =>
      intro u p hwp hnbp hfuel
      have := noBacktrack_length_lt hG hF.2.1 hr hwp hnbp
      omega
  | succ fuel ih =>
      intro u p hwp hnbp hfuel v hv
      have hu_lt : u < G.n := isWalk_verts_lt hG hr hwp u (isWalk_end_eq hwp ▸ List.getLast_mem _)
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨hu_lt, [], by simpa using hwp, by simpa using hnbp⟩
      · simp only [dfsWalkAux, List.map_flatMap, List.mem_flatMap] at hv
        obtain ⟨c, hc, hvc⟩ := hv
        rw [List.mem_filter] at hc
        obtain ⟨he, hj⟩ := (mem_incidentEdges_iff hG hF.1).mp hc.1
        have hne : some c.1 ≠ p.getLast?.map Prod.fst := of_decide_eq_true hc.2
        have hw' : G.IsWalk (F : Set ℕ) r (p ++ [c]) c.2 :=
          isWalk_append hwp (.cons he hj (.nil c.2))
        have hnb' : NoBacktrack (p ++ [c]) := by
          refine noBacktrack_append hnbp (.singleton c) ?_
          intro a b ha hb
          simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
          intro hsame; apply hne; simp [ha, hsame]
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
          List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hvc
        rcases hvc with rfl | hvc | rfl
        · exact ⟨(joins_lt_and_ne hG hj).2.2.1, [c], hw', hnb'⟩
        · have hsub := ih c.2 (p ++ [c]) hw' hnb' (by simp; omega) v
            (List.mem_cons_of_mem _ (by simpa using hvc))
          obtain ⟨hv_lt, rest, hwr, hnbr⟩ := hsub
          exact ⟨hv_lt, c :: rest, by simpa [List.append_assoc] using hwr,
            by simpa [List.append_assoc] using hnbr⟩
        · exact ⟨hu_lt, [], by simpa using hwp, by simpa using hnbp⟩

/-- Recording first visits along `dfsWalkAux` reproduces `dfsOrderAux`. -/
private lemma firstVisits_dfsWalkAux {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    ∀ fuel u (p : List (ℕ × ℕ)) (seen : Finset ℕ),
      G.IsWalk (F : Set ℕ) r p u →
      NoBacktrack p →
      G.n ≤ p.length + fuel →
      (∀ v ∈ seen, ¬ InSubtree G F r p v) →
      firstVisitsAux seen (u :: (dfsWalkAux G F fuel u (p.getLast?.map Prod.fst)).map Prod.snd) =
        dfsOrderAux G F fuel u (p.getLast?.map Prod.fst) := by
  intro fuel
  induction fuel with
  | zero =>
      intro u p _ hwp hnbp hfuel _
      have := noBacktrack_length_lt hG hF.2.1 hr hwp hnbp
      omega
  | succ fuel ih =>
      intro u p seen hwp hnbp hfuel hdisj
      have hu_lt : u < G.n := isWalk_verts_lt hG hr hwp u (isWalk_end_eq hwp ▸ List.getLast_mem _)
      have hu_sub : InSubtree G F r p u := ⟨hu_lt, [], by simpa using hwp, by simpa using hnbp⟩
      have hu_not_seen : u ∉ seen := fun h => hdisj u h hu_sub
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
          isWalk_append hwp (.cons he hj (.nil c.2))
        have hnb' : NoBacktrack (p ++ [c]) := by
          refine noBacktrack_append hnbp (.singleton c) ?_
          intro a b ha hb
          simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
          intro hsame; apply hne; simp [pe, ha, hsame]
        exact ⟨hw', hnb', by simp, by simp; omega⟩
      simp only [dfsWalkAux, dfsOrderAux, firstVisitsAux, hu_not_seen, ↓reduceIte]
      congr 1
      have hpair : children.Pairwise (fun c₁ c₂ => c₁.1 ≠ c₂.1) := by
        rw [← List.pairwise_map]
        exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) (incidentEdges_fst_nodup G F u)
      have hgen : ∀ (l : List (ℕ × ℕ)) (s : Finset ℕ),
          (∀ c ∈ l, c ∈ children) →
          l.Pairwise (fun c₁ c₂ => c₁.1 ≠ c₂.1) →
          u ∈ s →
          (∀ c ∈ l, ∀ v ∈ s, ¬ InSubtree G F r (p ++ [c]) v) →
          firstVisitsAux s
            ((l.flatMap fun c => (c.1, c.2) :: dfsWalkAux G F fuel c.2 (some c.1) ++ [(c.1, u)]).map Prod.snd) =
          l.flatMap fun c => dfsOrderAux G F fuel c.2 (some c.1) := by
        intro l
        induction l with
        | nil => intro s _ _ _ _; rfl
        | cons c l ihl =>
            intro s hl hp hus hds
            rw [List.pairwise_cons] at hp
            have hc : c ∈ children := hl c (List.mem_cons_self ..)
            obtain ⟨hw_c, hnb_c, hpe_c, hf_c⟩ := hchild_walk c hc
            rw [List.flatMap_cons, List.map_append, firstVisitsAux_append]
            have hhead_step : firstVisitsAux s
                (((c.1, c.2) :: dfsWalkAux G F fuel c.2 (some c.1) ++ [(c.1, u)]).map Prod.snd) =
                dfsOrderAux G F fuel c.2 (some c.1) := by
              have hlist : ((c.1, c.2) :: dfsWalkAux G F fuel c.2 (some c.1) ++ [(c.1, u)]).map Prod.snd =
                  (c.2 :: (dfsWalkAux G F fuel c.2 (some c.1)).map Prod.snd) ++ [u] := by
                simp
              rw [hlist, firstVisitsAux_append]
              have h1 := ih c.2 (p ++ [c]) s hw_c hnb_c hf_c (hds c (List.mem_cons_self ..))
              rw [hpe_c] at h1
              rw [h1]
              have hu_in : u ∈ s ∪ (c.2 :: (dfsWalkAux G F fuel c.2 (some c.1)).map Prod.snd).toFinset :=
                Finset.mem_union_left _ hus
              simp only [firstVisitsAux, hu_in, ↓reduceIte, List.append_nil]
            rw [hhead_step, List.flatMap_cons]
            congr 1
            refine ihl _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hp.2
              (Finset.mem_union_left _ hus) ?_
            intro q hq v hv
            rw [Finset.mem_union] at hv
            rcases hv with hvs | hvwalk
            · exact hds q (List.mem_cons_of_mem _ hq) v hvs
            · rw [List.mem_toFinset] at hvwalk
              simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
                List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hvwalk
              rcases hvwalk with rfl | hvw | rfl
              · have hsub_c : InSubtree G F r (p ++ [c]) c.2 :=
                  ⟨isWalk_verts_lt hG hr hw_c c.2 (isWalk_end_eq hw_c ▸ List.getLast_mem _),
                    [], by simpa using hw_c, by simpa using hnb_c⟩
                exact fun hsub_q => inSubtree_child_disjoint hG hF (hp.1 q hq) hsub_c hsub_q
              · have hsub_c := dfsWalkAux_verts_subset hG hF hr fuel c.2 (p ++ [c]) hw_c hnb_c hf_c v
                  (List.mem_cons_of_mem _ (by simpa [hpe_c] using hvw))
                exact fun hsub_q => inSubtree_child_disjoint hG hF (hp.1 q hq) hsub_c hsub_q
              · exact not_inSubtree_child_self hG hF hwp hnbp
      exact hgen children (insert u seen) (fun _ h => h) hpair (Finset.mem_insert_self u seen)
        (fun c _ v hv => by
          rw [Finset.mem_insert] at hv
          rcases hv with rfl | hvs
          · exact not_inSubtree_child_self hG hF hwp hnbp
          · intro ⟨hv_lt, rest, hwr, hnbr⟩
            exact hdisj v hvs ⟨hv_lt, c :: rest, by simpa [List.append_assoc] using hwr,
              by simpa [List.append_assoc] using hnbr⟩)

private lemma firstVisits_dfsWalk {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    firstVisitsAux ∅ (r :: (dfsWalk G F r).map Prod.snd) = dfsOrder G F r := by
  have h := firstVisits_dfsWalkAux hG hF hr G.n r [] ∅ (.nil r) .nil (by simp) (by simp)
  simpa [dfsWalk, dfsOrder] using h

/-- Pure list lemma: decomposing `firstVisitsAux seen (u :: rest)` at entries into `S` produces
at most `countEntries S u rest` intervals inside `S` (or `+ 1` with a leading prefix interval
when `u ∈ S`) whose concatenation equals `(firstVisitsAux seen (u :: rest)).filter (· ∈ S)`. -/
private lemma firstVisits_intervals_of_entries (S : Finset ℕ) :
    ∀ (rest : List ℕ) (u : ℕ) (seen : Finset ℕ),
      ∃ Is : List (List ℕ),
        (∀ I ∈ Is, I <:+: firstVisitsAux seen (u :: rest) ∧ ∀ x ∈ I, x ∈ S) ∧
        Is.flatten = (firstVisitsAux seen (u :: rest)).filter (fun x => decide (x ∈ S)) ∧
        (Is.length ≤ countEntries S u rest ∨
          (u ∈ S ∧ Is.length ≤ countEntries S u rest + 1 ∧
            ∃ I₀ Is₁, Is = I₀ :: Is₁ ∧ I₀ <+: firstVisitsAux seen (u :: rest))) := by
  intro rest
  induction rest with
  | nil =>
      intro u seen
      by_cases hus : u ∈ S
      · by_cases hseen : u ∈ seen
        · refine ⟨[], by simp, by simp [firstVisitsAux, hseen], Or.inl (by simp)⟩
        · refine ⟨[[u]], ?_, ?_, Or.inr ⟨hus, by simp [countEntries], [u], [], rfl, ?_⟩⟩
          · intro I hI
            simp only [List.mem_singleton] at hI
            subst hI
            exact ⟨by simp [firstVisitsAux, hseen], fun x hx => by simp at hx; exact hx ▸ hus⟩
          · simp [firstVisitsAux, hseen, hus]
          · simp [firstVisitsAux, hseen]
      · refine ⟨[], by simp, ?_, Or.inl (by simp)⟩
        by_cases hseen : u ∈ seen <;> simp [firstVisitsAux, hseen, hus]
  | cons v vs ih =>
      intro u seen
      set seen' := if u ∈ seen then seen else insert u seen
      set L' := firstVisitsAux seen' (v :: vs)
      have hL : firstVisitsAux seen (u :: v :: vs) = if u ∈ seen then L' else u :: L' := by
        by_cases hseen : u ∈ seen <;> simp [firstVisitsAux, seen', L', hseen]
      obtain ⟨Is', hIs'_in, hIs'_flat, hIs'_len⟩ := ih v seen'
      have hlift_infix : ∀ I, I <:+: L' → I <:+: firstVisitsAux seen (u :: v :: vs) := by
        intro I hI
        rw [hL]
        split_ifs
        · exact hI
        · exact hI.trans (List.suffix_cons u L').isInfix
      by_cases hus : u ∈ S
      · by_cases hvs : v ∈ S
        · have hce : countEntries S u (v :: vs) = countEntries S v vs := by
            simp [countEntries, hus]
          by_cases hseen : u ∈ seen
          · rw [hL]; simp only [hseen, ↓reduceIte]
            refine ⟨Is', fun I hI => ⟨(hIs'_in I hI).1, (hIs'_in I hI).2⟩, hIs'_flat, ?_⟩
            rcases hIs'_len with hl | ⟨_, hl, I₀, Is₁, heq, hpre⟩
            · exact Or.inl (hce ▸ hl)
            · exact Or.inr ⟨hus, hce ▸ hl, I₀, Is₁, heq, hpre⟩
          · rw [hL]; simp only [hseen, ↓reduceIte]
            rcases hIs'_len with hl | ⟨_, hl, I₀, Is₁, rfl, hpre⟩
            · refine ⟨[u] :: Is', ?_, ?_, Or.inr ⟨hus, by simp [hce]; omega, [u], Is', rfl,
                (List.prefix_cons_inj u).mpr List.nil_prefix⟩⟩
              · intro I hI
                rcases List.mem_cons.mp hI with rfl | hI'
                · exact ⟨((List.prefix_cons_inj u).mpr List.nil_prefix).isInfix,
                    fun x hx => by simp at hx; exact hx ▸ hus⟩
                · exact ⟨(hIs'_in I hI').1.trans (List.suffix_cons u L').isInfix, (hIs'_in I hI').2⟩
              · simp [hIs'_flat, hus, L']
            · refine ⟨(u :: I₀) :: Is₁, ?_, ?_, Or.inr ⟨hus, by simpa [hce] using hl,
                u :: I₀, Is₁, rfl, (List.prefix_cons_inj u).mpr hpre⟩⟩
              · intro I hI
                rcases List.mem_cons.mp hI with rfl | hI'
                · refine ⟨((List.prefix_cons_inj u).mpr hpre).isInfix, fun x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hus
                  · exact (hIs'_in I₀ (List.mem_cons_self ..)).2 x hx'
                · exact ⟨(hIs'_in I (List.mem_cons_of_mem _ hI')).1.trans
                    (List.suffix_cons u L').isInfix,
                    (hIs'_in I (List.mem_cons_of_mem _ hI')).2⟩
              · simp [List.flatten_cons, hus, L'] at hIs'_flat ⊢
                exact hIs'_flat
        · have hce : countEntries S u (v :: vs) = countEntries S v vs := by
            simp [countEntries, hus]
          have hl : Is'.length ≤ countEntries S v vs := by
            rcases hIs'_len with hl | ⟨hvs', _⟩
            · exact hl
            · exact absurd hvs' hvs
          by_cases hseen : u ∈ seen
          · rw [hL]; simp only [hseen, ↓reduceIte]
            exact ⟨Is', hIs'_in, hIs'_flat, Or.inl (hce ▸ hl)⟩
          · rw [hL]; simp only [hseen, ↓reduceIte]
            refine ⟨[u] :: Is', ?_, ?_, Or.inr ⟨hus, by simp [hce]; omega, [u], Is', rfl,
              (List.prefix_cons_inj u).mpr List.nil_prefix⟩⟩
            · intro I hI
              rcases List.mem_cons.mp hI with rfl | hI'
              · exact ⟨((List.prefix_cons_inj u).mpr List.nil_prefix).isInfix,
                  fun x hx => by simp at hx; exact hx ▸ hus⟩
              · exact ⟨(hIs'_in I hI').1.trans (List.suffix_cons u L').isInfix, (hIs'_in I hI').2⟩
            · simp [hIs'_flat, hus, L']
      · refine ⟨Is', fun I hI => ⟨hlift_infix I (hIs'_in I hI).1, (hIs'_in I hI).2⟩, ?_, Or.inl ?_⟩
        · rw [hL]
          by_cases hseen : u ∈ seen
          · simp only [hseen, ↓reduceIte]; exact hIs'_flat
          · simp only [hseen, ↓reduceIte, List.filter_cons, hus, decide_false, Bool.false_eq_true]
            exact hIs'_flat
        · rcases hIs'_len with hl | ⟨hvs, hl, _⟩
          · simp only [countEntries]; omega
          · simp only [countEntries, hus, not_false_eq_true, hvs, and_self, ↓reduceIte]; omega

/-- **Lemma 5.3** (Section 5.2):
For a spanning tree `F` of a valid multigraph `G`, root `r < G.n`, vertex weights `w : ℕ → ℚ`,
and every `S ⊆ V \ {r}` with `w(S) > cut_F(S)`, there is an interval `I` in `(dfsOrder G F r).tail`
(hence also in `dfsOrder G F r`) such that `I.toFinset ⊆ S` and `w(I) > 1`. -/
public theorem lemma_5_3 {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) (w : ℕ → ℚ)
    {S : Finset ℕ} (hS : S ⊆ Finset.range G.n) (hrS : r ∉ S)
    (hcut : (cut G F S : ℚ) < weightSum w S) :
    ∃ I : List ℕ, I <:+: (dfsOrder G F r).tail ∧ I.toFinset ⊆ S ∧ 1 < weightSum w I.toFinset := by
  obtain ⟨Is, hIs_in, hIs_flat, hIs_len⟩ :=
    firstVisits_intervals_of_entries S ((dfsWalk G F r).map Prod.snd) r ∅
  rw [firstVisits_dfsWalk hG hF hr] at hIs_in hIs_flat
  have hlen : Is.length ≤ cut G F S := by
    rcases hIs_len with hl | ⟨hrS', _⟩
    · rwa [countEntries_dfsWalk hG hF hr S] at hl
    · exact absurd hrS' hrS
  have hord_nd := dfsOrder_nodup hG hF hr
  have hfilt_nd : ((dfsOrder G F r).filter fun x => decide (x ∈ S)).Nodup :=
    hord_nd.filter _
  have hfilt_finset : ((dfsOrder G F r).filter fun x => decide (x ∈ S)).toFinset = S := by
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_dfsOrder_iff hG hF hr]
    exact ⟨fun h => h.2, fun hv => ⟨Finset.mem_range.mp (hS hv), hv⟩⟩
  have hwS : weightSum w S = (Is.map fun I => (I.map w).sum).sum := by
    unfold weightSum
    rw [← hfilt_finset, List.sum_toFinset _ hfilt_nd, ← hIs_flat, List.map_flatten, List.sum_flatten,
      List.map_map]
    rfl
  have hex : ∃ I ∈ Is, 1 < (I.map w).sum := by
    by_contra hall
    push Not at hall
    have hle : (Is.map fun I => (I.map w).sum).sum ≤ (Is.length : ℚ) := by
      clear hwS hlen hcut hIs_in hIs_flat hIs_len
      induction Is with
      | nil => simp
      | cons I Is ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 : (I.map w).sum ≤ 1 := hall I (List.mem_cons_self ..)
          have h2 := ih (fun J hJ => hall J (List.mem_cons_of_mem _ hJ))
          linarith
    have hcut_le : (Is.length : ℚ) ≤ (cut G F S : ℚ) := Nat.cast_le.mpr hlen
    linarith
  obtain ⟨I, hI_mem, hI_wt⟩ := hex
  obtain ⟨hI_inf, hI_sub⟩ := hIs_in I hI_mem
  have hI_nd : I.Nodup := hord_nd.sublist hI_inf.sublist
  have hI_fin : I.toFinset ⊆ S := fun x hx => hI_sub x (List.mem_toFinset.mp hx)
  have hI_wt' : 1 < weightSum w I.toFinset := by
    unfold weightSum
    rwa [List.sum_toFinset _ hI_nd]
  have hI_tail : I <:+: (dfsOrder G F r).tail := by
    rw [dfsOrder_eq_cons_tail hG hF hr] at hI_inf
    obtain ⟨l₁, l₂, hl⟩ := hI_inf
    cases l₁ with
    | nil =>
        cases I with
        | nil => exact List.nil_infix
        | cons a I' =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
            exact absurd (hl.1 ▸ hI_sub a (List.mem_cons_self ..)) hrS
    | cons b l₁' =>
        simp only [List.cons_append, List.cons.injEq] at hl
        exact ⟨l₁', l₂, hl.2⟩
  exact ⟨I, hI_tail, hI_fin, hI_wt'⟩

end Arboricity.Choose
