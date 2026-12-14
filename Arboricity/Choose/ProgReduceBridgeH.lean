module

public import Arboricity.Choose.ProgReduceRootGraph
public import Arboricity.Choose.Reduce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge between program-layer representations and Sections 5.1 & 5.3 mathematics

This file connects the concrete arrays computed by the Section 5 word-RAM procedures to the
mathematical definitions of `Weights.lean`, `Adjust.lean`, `Reconnect.lean`, and `Reduce.lean`:

1. **Forming `H` and initial weights** (Algorithm 1, lines 1–6):
   * `progColorRooting_root_iff_isCompMin`: `par[ci * n + v] = n` iff `v` is the minimum vertex
     of its component in color `ci + 1` (`IsCompMin`).
   * `progColorRooting_par_eq_parentH`: `par[ci * n + v] = parentH G k c (ci + 1) v`.
   * `progColorRooting_chCnt_eq_childrenIn`: `chCnt[ci * n + u] = (childrenIn … (ci + 1) u).card`.
   * `progColorRooting_degH_eq_degree`: `degH[v] = (graphH G k c).degree v` for all `v ≤ n`.
   * `progInitWeightsZ_eq_adjustInitState`: `(progInitWeightsZ n k t degH)[v] = k * t * (adjustInitState G k c t).w v`.
2. **Reconnected tree graph for `Choose` and `IsReduceAnswer`** (Theorem 5):
   * `ProgReconnectedPar G k c s par'`: says `par'` holds the reconnected parents of `s.active`.
   * `progAdjustChooseInput`: packages `progReconnectedGraph G.n k par'` with weights `s.w` as a
     `ChooseInput` whose color cuts match `reconnectGraph G k c s.active`.
   * `isReduceAnswer_of_progAdjustChooseOutput`: any `IsChooseOutput` on `progAdjustChooseInput`
     yields `G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n)` via `lemma_5_11` and
     `theorem_6_correct`.
   * `adjustSteps_weight_word_bound`: proves `3 * W_out[v] < 2 ^ w` for calling `Choose`.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Part 1: Bridging `ProgColorRooting` to `graphH`, `parentH`, `childrenIn`, `adjustInitState` -/

private theorem progColorReach_iff_reachableIn {G : Multigraph} {c : ℕ → ℕ} {i u v : ℕ} :
    ProgColorReach G c i u v ↔ G.ReachableIn (colorEdgeSet G c i : Set ℕ) u v := by
  constructor
  · rintro ⟨steps, hw⟩
    refine ⟨steps, ?_⟩
    have hsub : ∀ {a b} {st : List (ℕ × ℕ)}, G.IsWalk {j | c j = i} a st b →
        G.IsWalk (colorEdgeSet G c i : Set ℕ) a st b := by
      intro a b st h
      induction h with
      | nil x => exact .nil x
      | cons hmem hjoins _ ih =>
        exact .cons (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjoins.lt_m, hmem⟩) hjoins ih
    exact hsub hw
  · rintro ⟨steps, hw⟩
    exact ⟨steps, hw.mono fun j hj => by
      simp only [Finset.mem_coe, colorEdgeSet, Finset.mem_filter] at hj; exact hj.2⟩

private theorem walk_to_root_from_par {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci : ℕ}
    (hci : ci < k) {par chCnt degH : List ℕ} (hroot : ProgColorRooting G c k par chCnt degH) :
    ∀ d v, v < G.n → ProgParReachesRoot G.n par ci d v →
      ∃ r < G.n, par.getD (ci * G.n + r) (G.n + 1) = G.n ∧ ProgColorReach G c (ci + 1) v r := by
  intro d
  induction d with
  | zero => intro v hv h; dsimp [ProgParReachesRoot] at h; omega
  | succ d ih =>
    intro v hv h
    rcases h with rfl | ⟨_, hrest⟩
    · omega
    · set p := par.getD (ci * G.n + v) (G.n + 1)
      have hp_le := hroot.par_le ci hci v hv
      by_cases hpn : p = G.n
      · exact ⟨v, hv, hpn, progColorReach_refl G c (ci + 1) v⟩
      · have hp_lt : p < G.n := by omega
        have hadj := hroot.par_edge ci hci v hv hp_lt
        obtain ⟨r, hr, hpr, hreach⟩ := ih p hp_lt hrest
        exact ⟨r, hr, hpr, progColorReach_trans (progColorReach_of_mem_adj hG hci hv hadj) hreach⟩

/-- `par[ci * G.n + v] = G.n` iff `v` is the minimum vertex of its component in color `ci + 1`. -/
theorem progColorRooting_root_iff_isCompMin {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k ci v : ℕ} (hci : ci < k) (hv : v < G.n) {par chCnt degH : List ℕ}
    (hroot : ProgColorRooting G c k par chCnt degH) :
    par.getD (ci * G.n + v) (G.n + 1) = G.n ↔
      IsCompMin G (colorEdgeSet G c (ci + 1) : Set ℕ) v := by
  constructor
  · intro hpar
    refine ⟨hv, fun u huv hreach => ?_⟩
    exact hroot.root_min ci hci v hv hpar u huv (progColorReach_iff_reachableIn.mpr hreach)
  · intro hmin
    obtain ⟨r, hr, hpr, hreach⟩ :=
      walk_to_root_from_par hG hci hroot G.n v hv (hroot.par_reaches ci hci v hv)
    have hmin_r : IsCompMin G (colorEdgeSet G c (ci + 1) : Set ℕ) r :=
      ⟨hr, fun u hur hru => hroot.root_min ci hci r hr hpr u hur (progColorReach_iff_reachableIn.mpr hru)⟩
    have heq : v = r := eq_of_isCompMin_of_reachable hmin hmin_r (progColorReach_iff_reachableIn.mp hreach)
    rwa [heq]

private theorem exists_edge_H_of_par {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci v : ℕ}
    (hci : ci < k) (hv : v < G.n) {par chCnt degH : List ℕ}
    (hroot : ProgColorRooting G c k par chCnt degH) :
    let p := par.getD (ci * G.n + v) (G.n + 1)
    ∃ e ∈ colorEdgeSet (graphH G k c) (colorH G k c) (ci + 1),
      (graphH G k c).Joins e p v := by
  intro p
  have hp_le := hroot.par_le ci hci v hv
  by_cases hpn : p = G.n
  · have hmin : IsCompMin G (colorEdgeSet G c (ci + 1) : Set ℕ) v :=
      (progColorRooting_root_iff_isCompMin hG hci hv hroot).mp hpn
    have hmem : ((G.n, v), ci + 1) ∈ newColoredEdges G k c :=
      mem_newColoredEdges.mpr ⟨by omega, by omega, v, hmin, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨G.m + idx, ?_, ?_⟩
    · simp only [colorEdgeSet, Finset.mem_filter, Finset.mem_range, graphH_m_eq]
      refine ⟨by omega, ?_⟩
      rw [colorH_ge (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx, hget]
      simp
    · rw [hpn]
      left
      rw [graphH_edges_ge (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx, hget]
      simp
  · have hp_lt : p < G.n := by omega
    have hadj := hroot.par_edge ci hci v hv hp_lt
    rw [mem_progColorAdj_iff hG c hci hv] at hadj
    obtain ⟨j, hj_m, hcj, hjoins⟩ := hadj
    refine ⟨j, ?_, (graphH_joins_of_lt hj_m).mpr hjoins.symm⟩
    simp only [colorEdgeSet, Finset.mem_filter, Finset.mem_range, graphH_m_eq]
    exact ⟨by omega, by rw [colorH_lt hj_m]; exact hcj⟩

/-- Minimum hop distance from `v` to `G.n` via `par` in color `ci`. -/
private noncomputable def parMinDist (n : ℕ) (par : List ℕ) (ci v : ℕ)
    (h : ∃ d, ProgParReachesRoot n par ci d v) : ℕ :=
  @Nat.find _ (Classical.decPred _) h

private lemma parMinDist_spec {n : ℕ} {par : List ℕ} {ci v : ℕ}
    (h : ∃ d, ProgParReachesRoot n par ci d v) :
    ProgParReachesRoot n par ci (parMinDist n par ci v h) v :=
  @Nat.find_spec _ (Classical.decPred _) h

private theorem exists_path_H_via_par {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci : ℕ}
    (hci : ci < k) {par chCnt degH : List ℕ} (hroot : ProgColorRooting G c k par chCnt degH) :
    ∀ D v (hv : v < G.n),
      parMinDist G.n par ci v ⟨G.n, hroot.par_reaches ci hci v hv⟩ ≤ D →
      ∃ steps,
        (graphH G k c).IsPath (colorEdgeSet (graphH G k c) (colorH G k c) (ci + 1) : Set ℕ)
          G.n steps v ∧
        (∀ u ∈ steps.map Prod.snd, ∃ hu : u < G.n,
          parMinDist G.n par ci u ⟨G.n, hroot.par_reaches ci hci u hu⟩ ≤
            parMinDist G.n par ci v ⟨G.n, hroot.par_reaches ci hci v hv⟩) ∧
        Multigraph.vertAt G.n steps (steps.length - 1) = par.getD (ci * G.n + v) (G.n + 1) := by
  intro D
  induction D with
  | zero =>
    intro v hv hd
    have h0 : parMinDist G.n par ci v ⟨G.n, hroot.par_reaches ci hci v hv⟩ = 0 := by omega
    have hspec := parMinDist_spec ⟨G.n, hroot.par_reaches ci hci v hv⟩
    rw [h0] at hspec
    dsimp [ProgParReachesRoot] at hspec; omega
  | succ D ih =>
    intro v hv hd
    set d := parMinDist G.n par ci v ⟨G.n, hroot.par_reaches ci hci v hv⟩
    have hd_spec : ProgParReachesRoot G.n par ci d v :=
      parMinDist_spec ⟨G.n, hroot.par_reaches ci hci v hv⟩
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at hd_spec; dsimp [ProgParReachesRoot] at hd_spec; omega
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [hd'] at hd_spec
    have hrest : ProgParReachesRoot G.n par ci d' (par.getD (ci * G.n + v) (G.n + 1)) := by
      rcases hd_spec with h | ⟨_, h⟩
      · omega
      · exact h
    set p := par.getD (ci * G.n + v) (G.n + 1)
    have hp_le := hroot.par_le ci hci v hv
    obtain ⟨e, he, hjoins⟩ := exists_edge_H_of_par hG hci hv hroot
    by_cases hpn : p = G.n
    · change (graphH G k c).Joins e p v at hjoins
      rw [hpn] at hjoins ⊢
      refine ⟨[(e, v)], ⟨.cons he hjoins (.nil v), ?_⟩, ?_, by simp [Multigraph.vertAt]⟩
      · simp; omega
      · intro u hu; simp at hu; subst hu; exact ⟨hv, le_refl _⟩
    · have hp_lt : p < G.n := by omega
      have hp_dist_le : parMinDist G.n par ci p ⟨G.n, hroot.par_reaches ci hci p hp_lt⟩ ≤ d' :=
        @Nat.find_min' _ (Classical.decPred _) _ _ hrest
      obtain ⟨steps, hpath, hverts, _⟩ := ih p hp_lt (by omega)
      have hv_not_in : v ∉ G.n :: steps.map Prod.snd := by
        simp only [List.mem_cons, not_or]
        refine ⟨by omega, fun hmem => ?_⟩
        obtain ⟨_, hle⟩ := hverts v hmem
        omega
      have hwalk' : (graphH G k c).IsWalk
          (colorEdgeSet (graphH G k c) (colorH G k c) (ci + 1) : Set ℕ) G.n (steps ++ [(e, v)]) v :=
        hpath.1.append (.cons he hjoins (.nil v))
      have hnd' : (G.n :: (steps ++ [(e, v)]).map Prod.snd).Nodup := by
        rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
        refine ⟨hpath.2, List.nodup_singleton v, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        intro heq; subst heq; exact hv_not_in hx
      refine ⟨steps ++ [(e, v)], ⟨hwalk', hnd'⟩, ?_, ?_⟩
      · intro u hu
        rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hu
        rcases hu with huS | rfl
        · obtain ⟨hu_lt, hule⟩ := hverts u huS
          exact ⟨hu_lt, by omega⟩
        · exact ⟨hv, le_refl _⟩
      · have hlen : (steps ++ [(e, v)]).length - 1 = steps.length := by simp
        rw [hlen]
        have htake : Multigraph.vertAt G.n (steps ++ [(e, v)]) steps.length =
            Multigraph.vertAt G.n steps steps.length := by
          have hgen : ∀ (a : ℕ) (l₁ l₂ : List (ℕ × ℕ)),
              Multigraph.vertAt a (l₁ ++ l₂) l₁.length = Multigraph.vertAt a l₁ l₁.length := by
            intro a l₁ l₂
            induction l₁ generalizing a with
            | nil => rfl
            | cons step rest ih => exact ih step.2
          exact hgen G.n steps [(e, v)]
        rw [htake, hpath.1.vertAt_length]

/-- Exact parent agreement: `par[ci * G.n + v] = parentH G k c (ci + 1) v`. -/
theorem progColorRooting_par_eq_parentH {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k ci v : ℕ} (hc : G.IsPartialColoring k c) (hci : ci < k) (hv : v < G.n)
    {par chCnt degH : List ℕ} (hroot : ProgColorRooting G c k par chCnt degH) :
    par.getD (ci * G.n + v) (G.n + 1) = parentH G k c (ci + 1) v := by
  have hd_le : parMinDist G.n par ci v ⟨G.n, hroot.par_reaches ci hci v hv⟩ ≤ G.n :=
    @Nat.find_min' _ (Classical.decPred _) _ _ (hroot.par_reaches ci hci v hv)
  obtain ⟨steps, hpath, _, hvert⟩ := exists_path_H_via_par hG hci hroot G.n v hv hd_le
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ ci + 1 ∧ ci + 1 ≤ k :=
    ⟨hG, hc, by omega, by omega⟩
  unfold parentH
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  unfold treeParent
  have huniq : steps = treePath (graphH G k c)
      (colorEdgeSet (graphH G k c) (colorH G k c) (ci + 1))
      (graphH_color_isSpanningTree hG hc (by omega) (by omega)) G.n (by simp [graphH]) v :=
    treePath_eq_of_isPath (graphH_isValid hG k c)
      (graphH_color_isSpanningTree hG hc (by omega) (by omega))
      (by simp [graphH]) (by simp [graphH]; omega) hpath
  rw [← huniq, hvert]

/-- Exact child-count agreement: `chCnt[ci * G.n + u] = (childrenIn … (ci + 1) u).card`. -/
theorem progColorRooting_chCnt_eq_childrenIn {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k ci u : ℕ} (hc : G.IsPartialColoring k c) (hci : ci < k) (hu : u < G.n)
    {par chCnt degH : List ℕ} (hroot : ProgColorRooting G c k par chCnt degH) :
    chCnt.getD (ci * G.n + u) 0 =
      (childrenIn G k c (Finset.range (graphH G k c).m) (ci + 1) u).card := by
  rw [hroot.chCnt_eq ci hci u hu]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext v
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    mem_childrenIn, Finset.mem_range]
  constructor
  · rintro ⟨hv, hpar⟩
    rw [progColorRooting_par_eq_parentH hG hc hci hv hroot] at hpar
    exact ⟨hv, hpar, parentEdgeH_lt_m hG hc (by omega) (by omega) hv⟩
  · rintro ⟨hv, hpar, _⟩
    rw [progColorRooting_par_eq_parentH hG hc hci hv hroot]
    exact ⟨hv, hpar⟩

/-- Exact degree agreement: `degH[v] = (graphH G k c).degree v` for all `v < G.n + 1`. -/
theorem progColorRooting_degH_eq_degree {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k : ℕ}
    {par chCnt degH : List ℕ} (hroot : ProgColorRooting G c k par chCnt degH)
    {v : ℕ} (hv : v < G.n + 1) :
    degH.getD v 0 = (graphH G k c).degree v := by
  unfold Multigraph.degree graphH
  simp only [List.countP_append, List.countP_map]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hv_lt | rfl
  · rw [hroot.degH_vert v hv_lt]
    congr 1
    -- Count how many new colored edges have endpoint `v`: one per `ci < k` with `IsCompMin ... v`
    unfold newColoredEdges
    have hflat : ∀ (ls : List ℕ),
        (ls.flatMap fun i0 =>
          (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).map fun x => ((G.n, x), i0 + 1)).countP
            (fun p => decide (p.1.1 = v ∨ p.1.2 = v)) =
        (ls.filter fun i0 => decide (par.getD (i0 * G.n + v) (G.n + 1) = G.n)).length →
        True := fun _ _ => trivial
    clear hflat
    have hcount : ∀ (ls : List ℕ), (∀ i0 ∈ ls, i0 < k) →
        ((ls.flatMap fun i0 =>
          (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).map fun x => ((G.n, x), i0 + 1)).countP
            ((fun e : ℕ × ℕ => decide (e.1 = v ∨ e.2 = v)) ∘ Prod.fst)) =
        (ls.filter fun i0 => decide (par.getD (i0 * G.n + v) (G.n + 1) = G.n)).length := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons i0 rest ih =>
        have hi0 : i0 < k := hls i0 (List.mem_cons_self ..)
        have hrest := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.filter_cons, hrest]
        have hone : (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).countP
            (fun x => decide (G.n = v ∨ x = v)) =
            if par.getD (i0 * G.n + v) (G.n + 1) = G.n then 1 else 0 := by
          have hne : G.n ≠ v := by omega
          have hsimp : (fun x => decide (G.n = v ∨ x = v)) = (fun x => decide (x = v)) := by
            funext x; simp [hne]
          rw [hsimp, List.countP_eq_length_filter]
          by_cases hpar : par.getD (i0 * G.n + v) (G.n + 1) = G.n
          · simp only [hpar, ↓reduceIte]
            have hmem : v ∈ compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ) :=
              mem_compReps.mpr ((progColorRooting_root_iff_isCompMin hG hi0 hv_lt hroot).mp hpar)
            have hcard : ((compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).filter fun x => decide (x = v)).length =
                ((compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).toFinset.filter fun x => x = v).card := by
              rw [← List.toFinset_card_of_nodup ((compReps_nodup G _).filter _)]
              congr 1; ext x; simp
            rw [hcard]
            have hsing : ((compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).toFinset.filter fun x => x = v) = {v} := by
              ext x; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨_, rfl⟩; rfl
              · rintro rfl; exact ⟨hmem, rfl⟩
            rw [hsing, Finset.card_singleton]
          · simp only [hpar, ↓reduceIte]
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx
            simp only [decide_eq_true_eq]
            rintro rfl
            exact hpar ((progColorRooting_root_iff_isCompMin hG hi0 hv_lt hroot).mpr (mem_compReps.mp hx))
        have hcomp : ((fun e : ℕ × ℕ => decide (e.1 = v ∨ e.2 = v)) ∘ Prod.fst) ∘
            (fun x => ((G.n, x), i0 + 1)) = fun x => decide (G.n = v ∨ x = v) := rfl
        rw [hcomp, hone]
        by_cases hpar : par.getD (i0 * G.n + v) (G.n + 1) = G.n
        · simp only [hpar, ↓reduceIte, decide_true, List.length_cons]; omega
        · simp only [hpar, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.zero_add]
    exact (hcount (List.range k) (fun i0 hi0 => List.mem_range.mp hi0)).symm
  · rw [hroot.degH_root]
    have hG0 : G.edges.countP (fun e => decide (e.1 = G.n ∨ e.2 = G.n)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he
      have := hG e he
      simp; omega
    rw [hG0, Nat.zero_add]
    unfold newColoredEdges
    have hcount : ∀ (ls : List ℕ), (∀ i0 ∈ ls, i0 < k) →
        ((ls.flatMap fun i0 =>
          (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).map fun x => ((G.n, x), i0 + 1)).countP
            ((fun e : ℕ × ℕ => decide (e.1 = G.n ∨ e.2 = G.n)) ∘ Prod.fst)) =
        (ls.map fun i0 =>
          ((List.range G.n).filter fun u => decide (par.getD (i0 * G.n + u) (G.n + 1) = G.n)).length).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons i0 rest ih =>
        have hi0 : i0 < k := hls i0 (List.mem_cons_self ..)
        have hrest := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.map_cons,
          List.sum_cons, hrest]
        congr 1
        have hcomp : ((fun e : ℕ × ℕ => decide (e.1 = G.n ∨ e.2 = G.n)) ∘ Prod.fst) ∘
            (fun x => ((G.n, x), i0 + 1)) = fun _ => true := by funext _; simp
        rw [hcomp, List.countP_true]
        unfold compReps
        congr 1
        apply List.filter_congr
        intro u hu
        simp only [List.mem_range] at hu
        simp only [decide_eq_decide]
        exact (progColorRooting_root_iff_isCompMin hG hi0 hu hroot).symm
    exact (hcount (List.range k) (fun i0 hi0 => List.mem_range.mp hi0)).symm

/-- Exact initial-weight agreement:
`progInitWeightsZ G.n k t degH` stores `k * t * (adjustInitState G k c t).w v` for every `v ≤ G.n`. -/
theorem progInitWeightsZ_eq_adjustInitState {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) {par chCnt degH : List ℕ}
    (hroot : ProgColorRooting G c k par chCnt degH) {v : ℕ} (hv : v < G.n + 1) :
    ((progInitWeightsZ G.n k t degH).getD v 0 : ℚ) =
      (k : ℚ) * t * (adjustInitState G k c t).w v := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have htpos : (0 : ℚ) < t := by exact_mod_cast ht
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  have htne : (t : ℚ) ≠ 0 := ne_of_gt htpos
  have hdeg := progColorRooting_degH_eq_degree hG hroot hv
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hv_lt | rfl
  · have hget : (progInitWeightsZ G.n k t degH).getD v 0 =
        (t : ℤ) * (degH.getD v 0 : ℤ) - 2 * (k : ℤ) * ((t : ℤ) - 1) := by
      unfold progInitWeightsZ
      rw [List.getD_append _ _ _ _ (by simp; exact hv_lt),
        List.getD_eq_getElem _ _ (by simp; exact hv_lt)]
      simp
    rw [hget, hdeg]
    unfold adjustInitState initWeight
    have hne : v ≠ G.n := by omega
    simp only [hne, ↓reduceIte]
    push_cast
    field_simp
  · have hget : (progInitWeightsZ G.n k t degH).getD G.n 0 = (t : ℤ) * (degH.getD G.n 0 : ℤ) := by
      unfold progInitWeightsZ
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
    rw [hget, hdeg]
    unfold adjustInitState
    simp only [↓reduceIte]
    push_cast
    field_simp

/-- Degree upper bounds on `degH` from `ProgColorRooting` (used for word-size fit). -/
theorem progColorRooting_degH_le {G : Multigraph} {c : ℕ → ℕ} {k : ℕ}
    {par chCnt degH : List ℕ} (hroot : ProgColorRooting G c k par chCnt degH) :
    (∀ v < G.n, degH.getD v 0 ≤ G.m + k) ∧ degH.getD G.n 0 ≤ k * G.n := by
  constructor
  · intro v hv
    rw [hroot.degH_vert v hv]
    have h1 : G.degree v ≤ G.m := degree_le_m G v
    have h2 : ((List.range k).filter fun ci =>
        decide (par.getD (ci * G.n + v) (G.n + 1) = G.n)).length ≤ k := by
      calc _ ≤ (List.range k).length := List.length_filter_le ..
        _ = k := List.length_range
    omega
  · rw [hroot.degH_root]
    have hle : ∀ m, ((List.range m).map fun ci =>
        ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = G.n)).length).sum ≤
        m * G.n := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Nat.add_mul, Nat.one_mul]
        have h1 : ((List.range G.n).filter fun v =>
            decide (par.getD (m * G.n + v) (G.n + 1) = G.n)).length ≤ G.n := by
          calc _ ≤ (List.range G.n).length := List.length_filter_le ..
            _ = G.n := List.length_range
        omega
    exact hle k

end Arboricity.Choose
