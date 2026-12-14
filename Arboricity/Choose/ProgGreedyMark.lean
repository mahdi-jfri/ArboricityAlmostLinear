module

public import Arboricity.Choose.ProgGroups
public import Arboricity.Choose.ProgGreedyBuckets

/-!
# Marking covered groups and updating vertex counts (`markGroup`, `processVertex`)

This file implements and verifies the inner loops of the greedy set-cover phase of Algorithm 2
(`Choose`, Section 5.2, proof of Theorem 6: "Each time we meet a
group for the first time, decrease the count of each of its vertices by one and move it to the
corresponding list. … We visit the members of each group only once."):

* `remGroups`, `remCount`, `remEntries`, `newlyMarkedEntries`, `remVEntries`: mathematical
  projections of the remaining (unmarked) groups and their entry counts from `(gs, marked)`.
* `markGroup`: marks a single unmarked group `g` in `gDone` and decrements `cnt[u]` (moving `u`
  down one bucket via `bucketMoveDown`) for each vertex `u ∈ gs[g]`, in `O(|gs[g]| + 1)` time.
* `processVertex`: scans all groups containing vertex `v` via `(vDeg, vGrps)` and calls
  `markGroup` on each unmarked group, in `O(vDeg[v] + newlyMarkedEntries + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Choose

/-! ### Remaining groups and entry accounting -/

/-- The list of still-unmarked groups of `gs` (indices `g < gs.length` with `marked[g] = 0`). -/
def remGroups (gs : List (List ℕ)) (marked : List ℕ) : List (List ℕ) :=
  ((List.range gs.length).filter fun g => decide (marked.getD g 0 = 0)).map fun g => gs.getD g []

/-- Number of unmarked groups containing vertex `u`. -/
def remCount (gs : List (List ℕ)) (marked : List ℕ) (u : ℕ) : ℕ :=
  groupCount (remGroups gs marked) u

/-- Total vertex-group incidences across all unmarked groups. -/
def remEntries (gs : List (List ℕ)) (marked : List ℕ) : ℕ :=
  groupsTotalEntries (remGroups gs marked)

/-- Total length of unmarked groups in `idxs`. -/
def remVEntries (gs : List (List ℕ)) (marked : List ℕ) (idxs : List ℕ) : ℕ :=
  ((idxs.filter fun g => decide (marked.getD g 0 = 0)).map fun g => (gs.getD g []).length).sum

/-- Total length of unmarked groups containing `v`. -/
def newlyMarkedEntries (gs : List (List ℕ)) (marked : List ℕ) (v : ℕ) : ℕ :=
  remVEntries gs marked ((List.range gs.length).filter fun g => decide (v ∈ gs.getD g []))

theorem remGroups_congr {gs : List (List ℕ)} {m₁ m₂ : List ℕ}
    (h : ∀ g < gs.length, m₁.getD g 0 = 0 ↔ m₂.getD g 0 = 0) :
    remGroups gs m₁ = remGroups gs m₂ := by
  unfold remGroups
  congr 1
  refine List.filter_congr fun g hg => ?_
  have hlt := List.mem_range.mp hg
  simp only [decide_eq_decide]
  exact h g hlt

theorem remGroups_replicate_zero (gs : List (List ℕ)) (m : ℕ) :
    remGroups gs (List.replicate m 0) = gs := by
  unfold remGroups
  have hfilt : ((List.range gs.length).filter fun g => decide ((List.replicate m 0).getD g 0 = 0)) =
      List.range gs.length := by
    rw [List.filter_eq_self]
    intro g _
    by_cases hgm : g < m
    · rw [List.getD_eq_getElem _ 0 (by simp; exact hgm), List.getElem_replicate]; decide
    · rw [List.getD_eq_default _ 0 (by simp; omega)]; decide
  rw [hfilt]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem gs [] h2

theorem remCount_replicate_zero (gs : List (List ℕ)) (m u : ℕ) :
    remCount gs (List.replicate m 0) u = groupCount gs u := by
  unfold remCount
  rw [remGroups_replicate_zero]

theorem remEntries_replicate_zero (gs : List (List ℕ)) (m : ℕ) :
    remEntries gs (List.replicate m 0) = groupsTotalEntries gs := by
  unfold remEntries
  rw [remGroups_replicate_zero]

private theorem list_countP_filter_set_one {l : List ℕ} (hnd : l.Nodup) {gs : List (List ℕ)}
    {marked : List ℕ} {g u : ℕ} (hg_mem : g ∈ l) (hglt : g < marked.length)
    (hunm : marked.getD g 0 = 0) :
    ((l.filter fun i => decide ((marked.set g 1).getD i 0 = 0)).map fun i => gs.getD i []).countP
      (fun C => decide (u ∈ C)) =
    ((l.filter fun i => decide (marked.getD i 0 = 0)).map fun i => gs.getD i []).countP
      (fun C => decide (u ∈ C)) - (if u ∈ gs.getD g [] then 1 else 0) := by
  induction l with
  | nil => simp at hg_mem
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hg_mem with hga | hg_as
    · subst hga
      have hfilt : as.filter (fun i => decide ((marked.set g 1).getD i 0 = 0)) =
          as.filter (fun i => decide (marked.getD i 0 = 0)) := by
        refine List.filter_congr fun i hi => ?_
        have hia : i ≠ g := fun heq => hnd.1 (heq ▸ hi)
        rw [getD_set_eq hglt]; simp only [hia, ↓reduceIte]
      have ha1 : (marked.set g 1).getD g 0 = 1 := by
        rw [getD_set_eq hglt]; simp only [↓reduceIte]
      simp only [List.filter_cons, ha1, hunm, Nat.one_ne_zero, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.countP_cons, hfilt]
      by_cases hu : u ∈ gs.getD g []
      · simp only [hu, decide_true, ↓reduceIte]; omega
      · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hag : a ≠ g := fun heq => hnd.1 (heq ▸ hg_as)
      have ha_eq : (marked.set g 1).getD a 0 = marked.getD a 0 := by
        rw [getD_set_eq hglt]; simp only [hag, ↓reduceIte]
      have hih := ih hnd.2 hg_as
      have hpos : (if u ∈ gs.getD g [] then 1 else 0) ≤
          ((as.filter fun i => decide (marked.getD i 0 = 0)).map fun i => gs.getD i []).countP
            (fun C => decide (u ∈ C)) := by
        split_ifs with hu
        · rw [Nat.succ_le_iff, List.countP_pos_iff]
          exact ⟨gs.getD g [], List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg_as, decide_eq_true hunm⟩, rfl⟩,
            decide_eq_true hu⟩
        · exact Nat.zero_le _
      simp only [List.filter_cons, ha_eq]
      by_cases hma : marked.getD a 0 = 0
      · simp only [hma, decide_true, ↓reduceIte, List.map_cons, List.countP_cons, hih]
        by_cases hua : u ∈ gs.getD a [] <;> simp only [hua, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [hma, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hih

theorem remCount_pos_of_mem {gs : List (List ℕ)} {marked : List ℕ} {g u : ℕ}
    (hg : g < gs.length) (hunm : marked.getD g 0 = 0) (hu : u ∈ gs.getD g []) :
    1 ≤ remCount gs marked u := by
  unfold remCount groupCount remGroups
  rw [Nat.succ_le_iff, List.countP_pos_iff]
  exact ⟨gs.getD g [],
    List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨List.mem_range.mpr hg, decide_eq_true hunm⟩, rfl⟩,
    decide_eq_true hu⟩

theorem remCount_set_one {gs : List (List ℕ)} {marked : List ℕ} {g u : ℕ}
    (hg : g < gs.length) (hglt : g < marked.length) (hunm : marked.getD g 0 = 0) :
    remCount gs (marked.set g 1) u =
      remCount gs marked u - if u ∈ gs.getD g [] then 1 else 0 :=
  list_countP_filter_set_one List.nodup_range (List.mem_range.mpr hg) hglt hunm

private theorem list_entries_filter_set_one {l : List ℕ} (hnd : l.Nodup) {gs : List (List ℕ)}
    {marked : List ℕ} {g : ℕ} (hg_mem : g ∈ l) (hglt : g < marked.length)
    (hunm : marked.getD g 0 = 0) :
    remVEntries gs (marked.set g 1) l + (gs.getD g []).length = remVEntries gs marked l := by
  induction l with
  | nil => simp at hg_mem
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hg_mem with hga | hg_as
    · subst hga
      have hfilt : as.filter (fun i => decide ((marked.set g 1).getD i 0 = 0)) =
          as.filter (fun i => decide (marked.getD i 0 = 0)) := by
        refine List.filter_congr fun i hi => ?_
        have hia : i ≠ g := fun heq => hnd.1 (heq ▸ hi)
        rw [getD_set_eq hglt]; simp only [hia, ↓reduceIte]
      have ha1 : (marked.set g 1).getD g 0 = 1 := by
        rw [getD_set_eq hglt]; simp only [↓reduceIte]
      unfold remVEntries
      simp only [List.filter_cons, ha1, hunm, Nat.one_ne_zero, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hfilt]
      omega
    · have hag : a ≠ g := fun heq => hnd.1 (heq ▸ hg_as)
      have ha_eq : (marked.set g 1).getD a 0 = marked.getD a 0 := by
        rw [getD_set_eq hglt]; simp only [hag, ↓reduceIte]
      have hih := ih hnd.2 hg_as
      unfold remVEntries at hih ⊢
      simp only [List.filter_cons, ha_eq]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]; omega
      · exact hih

theorem remEntries_eq_remVEntries (gs : List (List ℕ)) (marked : List ℕ) :
    remEntries gs marked = remVEntries gs marked (List.range gs.length) := by
  unfold remEntries groupsTotalEntries remGroups remVEntries
  rw [List.map_map]; rfl

theorem remEntries_set_one {gs : List (List ℕ)} {marked : List ℕ} {g : ℕ}
    (hg : g < gs.length) (hglt : g < marked.length) (hunm : marked.getD g 0 = 0) :
    remEntries gs (marked.set g 1) + (gs.getD g []).length = remEntries gs marked := by
  rw [remEntries_eq_remVEntries, remEntries_eq_remVEntries]
  exact list_entries_filter_set_one List.nodup_range (List.mem_range.mpr hg) hglt hunm

theorem remVEntries_set_one_not_mem {gs : List (List ℕ)} {marked : List ℕ} {idxs : List ℕ} {g : ℕ}
    (hglt : g < marked.length) (hnot : g ∉ idxs) :
    remVEntries gs (marked.set g 1) idxs = remVEntries gs marked idxs := by
  unfold remVEntries
  congr 2
  refine List.filter_congr fun i hi => ?_
  have hig : i ≠ g := fun heq => hnot (heq ▸ hi)
  rw [getD_set_eq hglt]; simp only [hig, ↓reduceIte]

theorem remGroups_after_vertex {gs : List (List ℕ)} {m₁ m₂ : List ℕ} {v : ℕ}
    (h : ∀ g < gs.length, m₂.getD g 0 = 0 ↔ m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) :
    remGroups gs m₂ = (remGroups gs m₁).filter fun C => decide (v ∉ C) := by
  unfold remGroups
  rw [List.filter_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun g hg => ?_
  have hlt := List.mem_range.mp hg
  simp only [Function.comp_apply]
  by_cases h1 : m₂.getD g 0 = 0
  · have ⟨hm1, hv⟩ := (h g hlt).mp h1
    simp only [h1, hm1, hv, not_false_eq_true, decide_true, Bool.true_and]
  · have hn : ¬ (m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) := fun h2 => h1 ((h g hlt).mpr h2)
    by_cases hm1 : m₁.getD g 0 = 0
    · have hv : v ∈ gs.getD g [] := by
        by_contra hnv; exact hn ⟨hm1, hnv⟩
      simp only [h1, hm1, hv, not_true_eq_false, decide_false, decide_true, Bool.false_and]
    · simp only [h1, hm1, decide_false, Bool.and_false]

theorem remEntries_after_vertex {gs : List (List ℕ)} {m₁ m₂ : List ℕ} {v : ℕ}
    (h : ∀ g < gs.length, m₂.getD g 0 = 0 ↔ m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) :
    remEntries gs m₂ + newlyMarkedEntries gs m₁ v = remEntries gs m₁ := by
  rw [remEntries_eq_remVEntries, remEntries_eq_remVEntries]
  unfold newlyMarkedEntries remVEntries
  rw [List.filter_filter]
  have hsplit : ∀ l : List ℕ, (∀ g ∈ l, g < gs.length) →
      ((l.filter fun g => decide (m₂.getD g 0 = 0)).map fun g => (gs.getD g []).length).sum +
      ((l.filter fun g => decide (m₁.getD g 0 = 0) && decide (v ∈ gs.getD g [])).map
          fun g => (gs.getD g []).length).sum =
      ((l.filter fun g => decide (m₁.getD g 0 = 0)).map fun g => (gs.getD g []).length).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons g rest ih =>
      have hg : g < gs.length := hl g (List.mem_cons_self ..)
      have hrest := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
      simp only [List.filter_cons]
      by_cases hm1 : m₁.getD g 0 = 0
      · by_cases hv : v ∈ gs.getD g []
        · have hm2 : ¬ (m₂.getD g 0 = 0) := fun h2 => ((h g hg).mp h2).2 hv
          simp only [hm1, hv, hm2, decide_true, decide_false, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons]
          omega
        · have hm2 : m₂.getD g 0 = 0 := (h g hg).mpr ⟨hm1, hv⟩
          simp only [hm1, hv, hm2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons]
          omega
      · have hm2 : ¬ (m₂.getD g 0 = 0) := fun h2 => hm1 ((h g hg).mp h2).1
        simp only [hm1, hm2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hrest
  exact hsplit (List.range gs.length) fun g hg => List.mem_range.mp hg

theorem groupsTotalEntries_take_succ {gs : List (List ℕ)} {g : ℕ} (hg : g < gs.length) :
    groupsTotalEntries (gs.take (g + 1)) = groupsTotalEntries (gs.take g) + (gs[g]'hg).length := by
  unfold groupsTotalEntries
  rw [List.take_add_one, List.getElem?_eq_getElem hg, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]

/-! ### `markGroup` procedure -/

/-- Mark unmarked group `g` in `gDone` and decrease `cnt[u]` (moving `u` down one bucket) for
every vertex `u ∈ gs[g]`. -/
wram_def markGroup (moveP : ℕ) (n, g, gOff, gVerts, gDone, cnt, head, prev, next) {
  mem[gDone + g] := 1
  lo := mem[gOff + g]
  hi := mem[gOff + (g + 1)]
  p := lo
  while p < hi {
    u := mem[gVerts + p]
    x := moveP(n, u, cnt, head, prev, next)
    p := p + 1
  }
  return 0
}

/-- Named input tuple for `markGroupSpec`. -/
structure ProgMarkGroupArgs where
  n : ℕ
  k : ℕ
  g : ℕ
  gs : List (List ℕ)
  gOff : List ℕ
  gVerts : List ℕ
  vGrps : List ℕ
  vDeg : List ℕ
  marked : List ℕ
  cnt : List ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ

/-- Specification of `markGroup` without cost. -/
def markGroupSpec (w : ℕ) : Spec ProgMarkGroupArgs where
  pre := fun x args =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (gDoneA : ℕ) (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ),
      ⌜args = [x.n, x.g, gOffA, gVertsA, gDoneA, cntA, headA, prevA, nextA] ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        x.g < x.gs.length ∧
        x.marked.length = x.k * x.n ∧ x.marked.getD x.g 0 = 0 ∧
        (∀ u < x.n, x.cnt.getD u 0 = remCount x.gs x.marked u) ∧
        BucketsInv x.n x.k x.cnt x.head x.prev x.next ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧ gVertsA + x.k * x.n < 2 ^ w ∧
        gDoneA + x.k * x.n < 2 ^ w ∧ cntA + x.n < 2 ^ w ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        x.k * x.n + x.n + x.k + 4 < 2 ^ w⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list gDoneA x.marked *
      Assn.list cntA x.cnt *
      Assn.list headA x.head *
      Assn.list prevA x.prev *
      Assn.list nextA x.next
  post := fun x args v =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (gDoneA : ℕ) (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ)
      (cnt' : List ℕ) (head' : List ℕ) (prev' : List ℕ) (next' : List ℕ),
      ⌜args = [x.n, x.g, gOffA, gVertsA, gDoneA, cntA, headA, prevA, nextA] ∧ v = 0 ∧
        (∀ u < x.n, cnt'.getD u 0 = remCount x.gs (x.marked.set x.g 1) u) ∧
        BucketsInv x.n x.k cnt' head' prev' next'⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list gDoneA (x.marked.set x.g 1) *
      Assn.list cntA cnt' *
      Assn.list headA head' *
      Assn.list prevA prev' *
      Assn.list nextA next'

/-- Cost of `markGroup` on a group of length `len`. -/
def markGroupCost (len : ℕ) : ℕ := 200 * len + 50

private structure MarkGroupInv (n k g lo : ℕ) (gs : List (List ℕ)) (marked : List ℕ)
    (p : ℕ) (cnt head prev next : List ℕ) : Prop where
  p_bounds : lo ≤ p ∧ p ≤ lo + (gs.getD g []).length
  cnt_eq : ∀ u < n, cnt.getD u 0 =
    remCount gs marked u - if u ∈ (gs.getD g []).take (p - lo) then 1 else 0
  buckets : BucketsInv n k cnt head prev next

theorem markGroup_meets {w : ℕ} {p : Program} {f moveP : ℕ}
    (hproc : p.procs[f]? = some (markGroup moveP))
    (hmove : Meets w p moveP ((bucketMoveDownSpec w).withCost fun _ _ => bucketMoveDownCost)) :
    Meets w p f ((markGroupSpec w).withCost fun x _ => markGroupCost (x.gs.getD x.g []).length) := by
  sep_enter ⟨n, k, g, gs, gOff, gVerts, vGrps, vDeg, marked, cnt₀, head₀, prev₀, next₀⟩
    with hgi hg hmlen hunm hcnt₀ hb₀ hgOffA hgVertsA hgDoneA hcntA hheadA hprevA hnextA hbig
  have hgsLen := hgi.len_le_tot
  have htot := hgi.tot_le
  have hgOffL := hgi.gOff_len
  have hgVertsL := hgi.gVerts_len
  have hglt_kn : g < k * n := by omega
  have hC_eq : gs.getD g [] = gs[g]'hg := List.getD_eq_getElem gs [] hg
  have hlo_eq : gOff[g]'(by omega) = groupsTotalEntries (gs.take g) := by
    rw [← List.getD_eq_getElem gOff 0 (by omega)]; exact hgi.gOff_eq g (by omega)
  have hhi_eq : gOff[g + 1]'(by omega) = groupsTotalEntries (gs.take g) + (gs[g]'hg).length := by
    rw [← List.getD_eq_getElem gOff 0 (by omega), hgi.gOff_eq (g + 1) (by omega)]
    exact groupsTotalEntries_take_succ hg
  have hhi_le : groupsTotalEntries (gs.take g) + (gs[g]'hg).length ≤ k * n := by
    rw [← groupsTotalEntries_take_succ hg]
    have hle : groupsTotalEntries (gs.take (g + 1)) ≤ groupsTotalEntries gs := by
      have hsplit : gs = gs.take (g + 1) ++ gs.drop (g + 1) := (List.take_append_drop (g + 1) gs).symm
      conv_rhs => rw [hsplit]
      unfold groupsTotalEntries
      rw [List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    omega
  set loVal := groupsTotalEntries (gs.take g)
  set hiVal := loVal + (gs[g]'hg).length
  have hCnd : (gs[g]'hg).Nodup := hgi.nodup _ (List.getElem_mem hg)
  sep_step; sep_step; sep_step; sep_step
  have hhi_r : hi = hiVal := hhi.trans hhi_eq
  rw [hhi_r] at *
  have hinit : MarkGroupInv n k g loVal gs marked loVal cnt₀ head₀ prev₀ next₀ := by
    refine ⟨⟨le_rfl, by rw [hC_eq]; omega⟩, fun u hu => ?_, hb₀⟩
    simp only [Nat.sub_self, List.take_zero, List.not_mem_nil, ↓reduceIte, Nat.sub_zero]
    exact hcnt₀ u hu
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let (pCur, cnt, head, prev, next, u₀, x₀) := st
      ⟨[n, g, gOffA, gVertsA, gDoneA, cntA, headA, prevA, nextA, loVal, hiVal, pCur, u₀, x₀],
       MarkGroupInv n k g loVal gs marked pCur cnt head prev next,
       200 * (hiVal - pCur : ℤ) + 20,
       [Assn.list gOffA gOff,
        Assn.list gVertsA gVerts,
        Assn.list gDoneA (marked.set g 1),
        Assn.list cntA cnt,
        Assn.list headA head,
        Assn.list prevA prev,
        Assn.list nextA next]⟩)
    (fun st => hiVal - st.1)
    from (loVal, cnt₀, head₀, prev₀, next₀, 0, 0)
    with ⟨pCur, cnt, head, prev, next, u₀, x₀⟩
  · have hm : MarkGroupInv n k g loVal gs marked pCur cnt head prev next := hinv
    have hplt : pCur < hiVal := hcond
    have hlo_le : loVal ≤ pCur := hm.p_bounds.1
    have hq_lt : pCur - loVal < (gs[g]'hg).length := by dsimp only [hiVal] at hplt; omega
    have hp_lt_gv : pCur < gVerts.length := by rw [hgVertsL]; dsimp only [hiVal] at hplt; omega
    have huv_eq : gVerts[pCur]'hp_lt_gv = (gs[g]'hg)[pCur - loVal]'hq_lt := by
      rw [← List.getD_eq_getElem gVerts 0 hp_lt_gv]
      have hadd : loVal + (pCur - loVal) = pCur := by omega
      conv_lhs => rw [← hadd]
      exact hgi.gVerts_eq g hg (pCur - loVal) hq_lt
    set uVal := (gs[g]'hg)[pCur - loVal]'hq_lt
    have hu_mem : uVal ∈ gs[g]'hg := List.getElem_mem hq_lt
    have hu_lt : uVal < n := hgi.mem_lt _ (List.getElem_mem hg) uVal hu_mem
    have hu_not_prev : uVal ∉ (gs[g]'hg).take (pCur - loVal) := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨r, hr, hru⟩ := hmem
      simp only [List.length_take] at hr
      have hrlt : r < pCur - loVal := by omega
      rw [List.getElem_take] at hru
      have hinj := List.nodup_iff_injective_getElem.mp hCnd
        (a₁ := ⟨r, by omega⟩) (a₂ := ⟨pCur - loVal, hq_lt⟩) hru
      have : r = pCur - loVal := congrArg Fin.val hinj
      omega
    have hu_cnt : cnt.getD uVal 0 = remCount gs marked uVal := by
      have h1 := hm.cnt_eq uVal hu_lt
      rw [hC_eq] at h1
      simp only [hu_not_prev, ↓reduceIte, Nat.sub_zero] at h1
      exact h1
    have hu_pos : 1 ≤ cnt.getD uVal 0 := by
      rw [hu_cnt]
      exact remCount_pos_of_mem hg hunm (hC_eq ▸ hu_mem)
    have hbCur := hm.buckets
    sep_step
    sep_step from (⟨n, k, uVal, cnt, head, prev, next⟩ : ProgBucketMoveArgs) with _ hbNext
    have htake_next : (gs[g]'hg).take (pCur + 1 - loVal) = (gs[g]'hg).take (pCur - loVal) ++ [uVal] := by
      have hsub : pCur + 1 - loVal = (pCur - loVal) + 1 := by omega
      rw [hsub, List.take_add_one, List.getElem?_eq_getElem hq_lt]; simp [uVal]
    have hmNext : MarkGroupInv n k g loVal gs marked (pCur + 1)
        (cnt.set uVal (cnt.getD uVal 0 - 1)) head' prev' next' := by
      refine ⟨⟨by omega, by rw [hC_eq]; dsimp only [hiVal] at hplt; omega⟩, fun z hz => ?_, hbNext⟩
      rw [getD_set_eq (by rw [hbCur.cnt_len]; exact hu_lt), hC_eq, htake_next]
      by_cases hzu : z = uVal
      · subst hzu
        simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte, hu_cnt]
      · simp only [hzu, List.mem_append, List.mem_singleton, or_false, ↓reduceIte]
        have := hm.cnt_eq z hz; rw [hC_eq] at this; exact this
    sep_run
    · unfold bucketMoveDownCost; omega
  · have hm : MarkGroupInv n k g loVal gs marked pCur cnt head prev next := hinv
    have hpeq : pCur = hiVal := by
      have := hm.p_bounds.2; rw [hC_eq] at this; dsimp only [hiVal] at *; omega
    subst hpeq
    have hcntEnd : ∀ u < n, cnt.getD u 0 = remCount gs (marked.set g 1) u := by
      intro u hu
      have h1 := hm.cnt_eq u hu
      have hsub : hiVal - loVal = (gs.getD g []).length := by rw [hC_eq]; dsimp only [hiVal]; omega
      rw [hsub, List.take_length] at h1
      rw [h1, remCount_set_one hg (by omega) hunm]
    have hbEnd := hm.buckets
    sep_run
  · unfold markGroupCost
    rw [hC_eq]; dsimp only [hiVal]; omega

/-! ### `processVertex` procedure -/

/-- Mark every unmarked group containing vertex `v` and update all affected vertex counts and
buckets. -/
wram_def processVertex (markP : ℕ)
    (n, k, v, gOff, gVerts, vGrps, vDeg, gDone, cnt, head, prev, next) {
  deg := mem[vDeg + v]
  base := v * k
  j := 0
  while j < deg {
    g := mem[vGrps + (base + j)]
    mk := mem[gDone + g]
    if mk == 0 {
      x := markP(n, g, gOff, gVerts, gDone, cnt, head, prev, next)
    }
    j := j + 1
  }
  return 0
}

/-- Named input tuple for `processVertexSpec`. -/
structure ProgProcessVertexArgs where
  n : ℕ
  k : ℕ
  v : ℕ
  gs : List (List ℕ)
  gOff : List ℕ
  gVerts : List ℕ
  vGrps : List ℕ
  vDeg : List ℕ
  marked : List ℕ
  cnt : List ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ

/-- Specification of `processVertex` without cost. -/
def processVertexSpec (w : ℕ) : Spec ProgProcessVertexArgs where
  pre := fun x args =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (gDoneA : ℕ)
      (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ),
      ⌜args = [x.n, x.k, x.v, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA] ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        x.v < x.n ∧ x.marked.length = x.k * x.n ∧
        (∀ u < x.n, x.cnt.getD u 0 = remCount x.gs x.marked u) ∧
        BucketsInv x.n x.k x.cnt x.head x.prev x.next ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧ gVertsA + x.k * x.n < 2 ^ w ∧
        vGrpsA + x.k * x.n < 2 ^ w ∧ vDegA + x.n < 2 ^ w ∧
        gDoneA + x.k * x.n < 2 ^ w ∧ cntA + x.n < 2 ^ w ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        x.k * x.n + x.n + x.k + 4 < 2 ^ w⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.list gDoneA x.marked *
      Assn.list cntA x.cnt *
      Assn.list headA x.head *
      Assn.list prevA x.prev *
      Assn.list nextA x.next
  post := fun x args ret =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (gDoneA : ℕ)
      (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ)
      (marked' : List ℕ) (cnt' : List ℕ) (head' : List ℕ) (prev' : List ℕ) (next' : List ℕ),
      ⌜args = [x.n, x.k, x.v, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA] ∧
        ret = 0 ∧
        marked'.length = x.k * x.n ∧
        (∀ g < x.gs.length, marked'.getD g 0 = 0 ↔ x.marked.getD g 0 = 0 ∧ x.v ∉ x.gs.getD g []) ∧
        (∀ u < x.n, cnt'.getD u 0 = remCount x.gs marked' u) ∧
        BucketsInv x.n x.k cnt' head' prev' next'⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.list gDoneA marked' *
      Assn.list cntA cnt' *
      Assn.list headA head' *
      Assn.list prevA prev' *
      Assn.list nextA next'

/-- Cost of `processVertex` on vertex with original degree `deg` and `newlyMarked` newly
marked group-member entries. -/
def processVertexCost (deg newlyMarked : ℕ) : ℕ :=
  60 * deg + 260 * newlyMarked + 60

private structure ProcVertInv (n k v : ℕ) (gs : List (List ℕ)) (marked₀ : List ℕ)
    (vGs : List ℕ) (j : ℕ) (marked cnt head prev next : List ℕ) : Prop where
  j_le : j ≤ vGs.length
  marked_len : marked.length = k * n
  marked_spec : ∀ g < gs.length,
    marked.getD g 0 = 0 ↔ marked₀.getD g 0 = 0 ∧ g ∉ vGs.take j
  cnt_eq : ∀ u < n, cnt.getD u 0 = remCount gs marked u
  buckets : BucketsInv n k cnt head prev next

attribute [local irreducible] remGroups remCount remEntries remVEntries newlyMarkedEntries in
theorem processVertex_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hproc : p.procs[f]? = some (processVertex markP))
    (hmark : Meets w p markP ((markGroupSpec w).withCost fun x _ =>
      markGroupCost (x.gs.getD x.g []).length)) :
    Meets w p f ((processVertexSpec w).withCost fun x _ =>
      processVertexCost (x.vDeg.getD x.v 0) (newlyMarkedEntries x.gs x.marked x.v)) := by
  sep_enter ⟨n, k, v, gs, gOff, gVerts, vGrps, vDeg, marked₀, cnt₀, head₀, prev₀, next₀⟩
    with hgi hv hmlen hcnt₀ hb₀ hgOffA hgVertsA hvGrpsA hvDegA hgDoneA hcntA hheadA hprevA hnextA hbig
  set vGs := (List.range gs.length).filter fun g => decide (v ∈ gs.getD g [])
  have hvGs_nd : vGs.Nodup := List.nodup_range.filter _
  have hvGrps_eq := hgi.vGrps_eq v hv
  have hdeg_eq : vDeg.getD v 0 = vGs.length := by
    have := congrArg List.length hvGrps_eq; simpa [vGs] using this
  have hdeg_le : vDeg.getD v 0 ≤ k := hgi.vDeg_le v hv
  have hvDegL := hgi.vDeg_len
  have hvGrpsL := hgi.vGrps_len
  have hvk_le : v * k + k ≤ k * n := by
    have h1 : v * k + k = (v + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.mul_comm n k] at h2; omega
  have hdeg_get : vDeg[v]'(by omega) = vGs.length := by
    rw [← List.getD_eq_getElem vDeg 0 (by omega)]; exact hdeg_eq
  sep_step; sep_step; sep_step
  have hinit : ProcVertInv n k v gs marked₀ vGs 0 marked₀ cnt₀ head₀ prev₀ next₀ :=
    ⟨Nat.zero_le _, hmlen, fun _ _ => by simp, hcnt₀, hb₀⟩
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      let (j, marked, cnt, head, prev, next, g₀, mk₀, x₀) := st
      ⟨[n, k, v, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA,
        vGs.length, v * k, j, g₀, mk₀, x₀],
       ProcVertInv n k v gs marked₀ vGs j marked cnt head prev next,
       60 * (vGs.length - j : ℤ) + 260 * (remVEntries gs marked (vGs.drop j) : ℤ) + 20,
       [Assn.list gOffA gOff,
        Assn.list gVertsA gVerts,
        Assn.list vGrpsA vGrps,
        Assn.list vDegA vDeg,
        Assn.list gDoneA marked,
        Assn.list cntA cnt,
        Assn.list headA head,
        Assn.list prevA prev,
        Assn.list nextA next]⟩)
    (fun st => vGs.length - st.1)
    from (0, marked₀, cnt₀, head₀, prev₀, next₀, 0, 0, 0)
    with ⟨j, marked, cnt, head, prev, next, g₀, mk₀, x₀⟩
  · have hpv : ProcVertInv n k v gs marked₀ vGs j marked cnt head prev next := hinv
    have hj : j < vGs.length := hcond
    have hidx_lt : v * k + j < vGrps.length := by rw [hvGrpsL]; omega
    have hg_eq : vGrps[v * k + j]'hidx_lt = vGs[j]'hj := by
      have hget := congrArg (fun l => l[j]?) hvGrps_eq
      change ((List.range (vDeg.getD v 0)).map fun j => vGrps.getD (v * k + j) 0)[j]? = vGs[j]? at hget
      rw [List.getElem?_map, List.getElem?_range (show j < vDeg.getD v 0 by omega),
        Option.map_some, List.getElem?_eq_getElem hj, Option.some.injEq] at hget
      rw [← List.getD_eq_getElem vGrps 0 hidx_lt]
      exact hget
    set gVal := vGs[j]'hj
    have hg_mem_vGs : gVal ∈ vGs := List.getElem_mem hj
    have hg_lt_gs : gVal < gs.length := List.mem_range.mp (List.mem_filter.mp hg_mem_vGs).1
    have hgsLen := hgi.len_le_tot
    have htot := hgi.tot_le
    have hml := hpv.marked_len
    have hg_lt_m : gVal < marked.length := by omega
    have hdrop_eq : vGs.drop j = gVal :: vGs.drop (j + 1) := List.drop_eq_getElem_cons hj
    have htake_eq : vGs.take (j + 1) = vGs.take j ++ [gVal] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp [gVal]
    have hg_not_drop : gVal ∉ vGs.drop (j + 1) := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨r, hr, hrg⟩ := hmem
      simp only [List.length_drop] at hr
      rw [List.getElem_drop] at hrg
      have hinj := List.nodup_iff_injective_getElem.mp hvGs_nd
        (a₁ := ⟨j + 1 + r, by omega⟩) (a₂ := ⟨j, hj⟩) hrg
      have : j + 1 + r = j := congrArg Fin.val hinj
      omega
    have hmk_get : marked[gVal]'hg_lt_m = marked.getD gVal 0 :=
      (List.getD_eq_getElem marked 0 hg_lt_m).symm
    sep_step
    have hg_r : g = gVal := hg.trans hg_eq
    rw [hg_r] at *
    sep_step; sep_step
    · -- `mk = 0`: group `gVal` is unmarked, call `markGroup`!
      have hunm : marked.getD gVal 0 = 0 := by rw [← hmk_get]; exact hcond_1
      have hcntCur := hpv.cnt_eq
      have hbCur := hpv.buckets
      sep_step from (⟨n, k, gVal, gs, gOff, gVerts, vGrps, vDeg, marked, cnt, head, prev, next⟩ :
        ProgMarkGroupArgs) with hcntNext hbNext
      have hlen_pos : 1 ≤ (gs.getD gVal []).length := by
        rw [List.getD_eq_getElem gs [] hg_lt_gs]
        exact hgi.nonempty _ (List.getElem_mem hg_lt_gs)
      have hrem_drop : remVEntries gs marked (vGs.drop j) =
          (gs.getD gVal []).length + remVEntries gs (marked.set gVal 1) (vGs.drop (j + 1)) := by
        rw [hdrop_eq]
        have hcons : remVEntries gs marked (gVal :: vGs.drop (j + 1)) =
            (gs.getD gVal []).length + remVEntries gs marked (vGs.drop (j + 1)) := by
          unfold remVEntries
          simp only [List.filter_cons, hunm, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [hcons, remVEntries_set_one_not_mem hg_lt_m hg_not_drop]
      have hpvNext : ProcVertInv n k v gs marked₀ vGs (j + 1)
          (marked.set gVal 1) cnt' head' prev' next' := by
        refine ⟨by omega, by simp [hml], fun i hi => ?_, hcntNext, hbNext⟩
        rw [getD_set_eq hg_lt_m, htake_eq]
        by_cases hig : i = gVal
        · subst hig; simp
        · simp only [hig, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
          exact hpv.marked_spec i hi
      sep_run
      · unfold markGroupCost; rw [hrem_drop]; omega
    · -- `mk ≠ 0`: group `gVal` is already marked!
      have hne0 : marked.getD gVal 0 ≠ 0 := by rw [← hmk_get]; exact hcond_1
      have hrem_drop : remVEntries gs marked (vGs.drop j) =
          remVEntries gs marked (vGs.drop (j + 1)) := by
        rw [hdrop_eq]
        unfold remVEntries
        simp only [List.filter_cons, hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpvNext : ProcVertInv n k v gs marked₀ vGs (j + 1) marked cnt head prev next := by
        refine ⟨by omega, hml, fun i hi => ?_, hpv.cnt_eq, hpv.buckets⟩
        rw [htake_eq]
        by_cases hig : i = gVal
        · subst hig
          simp only [List.mem_append, List.mem_singleton, or_true, not_true_eq_false, and_false,
            iff_false]
          exact hne0
        · simp only [List.mem_append, List.mem_singleton, hig, or_false]
          exact hpv.marked_spec i hi
      sep_run
  · have hpv : ProcVertInv n k v gs marked₀ vGs j marked cnt head prev next := hinv
    have hjeq : j = vGs.length := by have := hpv.j_le; omega
    subst hjeq
    have hspec : ∀ g < gs.length, marked.getD g 0 = 0 ↔ marked₀.getD g 0 = 0 ∧ v ∉ gs.getD g [] := by
      intro g hg
      have h1 := hpv.marked_spec g hg
      rw [List.take_length] at h1
      rw [h1]
      have hmem : g ∈ vGs ↔ v ∈ gs.getD g [] := by
        simp [vGs, hg]
      rw [hmem]
    have hml := hpv.marked_len
    have hcntEnd := hpv.cnt_eq
    have hbEnd := hpv.buckets
    sep_run
  · unfold processVertexCost newlyMarkedEntries
    rw [hdeg_eq, List.drop_zero]
    dsimp only [vGs]
    omega

end Arboricity.Choose
