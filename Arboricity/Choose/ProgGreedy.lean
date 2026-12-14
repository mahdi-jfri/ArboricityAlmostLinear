module

public import Arboricity.Choose.ProgGreedyInit
public import Arboricity.Choose.ProgGreedyMark
public import WordRAM.Module
import Arboricity.Choose.Groups

/-!
# Greedy set cover for Algorithm 2 (`Choose`, Theorem 6)

This file implements and verifies the greedy set-cover loop of Algorithm 2 (`Choose`,
Section 5.2, proof of Theorem 6) using the doubly-linked bucket
lists of `ProgGreedyBuckets.lean` / `ProgGreedyInit.lean` and the group-marking routines of
`ProgGreedyMark.lean`:

* `greedyLoop`: starting from initialized buckets `(cnt, head, prev, next)` and zeroed `gDone`,
  repeatedly takes a vertex `v` from the largest nonempty bucket `curMax`, appends `v` to `out`,
  and marks all of `v`'s groups via `processVertex`, moving down `curMax` whenever its bucket is
  empty. Returns `chosen.length` with `IsGreedyRun gs chosen` (`Arboricity/Choose/Defs.lean`)
  in `O(k n + n + k + 1)` time.
* `greedySetCover`: initializes the buckets with `bucketsInit` and runs `greedyLoop`. Proves
  explicit cost `greedySetCoverCost n k` (`greedySetCover_meets`), and `≤ 860 * (n * k)` when
  `1 ≤ n` and `1 ≤ k` (`greedySetCoverCost_le_nk`).
* `count_pos_groupCount_allGroups_le`: helper showing `outCap = I.G.n - 1` suffices when called
  on `allGroups I` (since the root `I.r` appears in no group).
* `greedyMod`, `greedyMod_noRand`, `greedyMod_meets`: self-contained deterministic `Module`
  packaging all eight greedy procedures for linking into `Choose`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Choose

/-! ### Remaining vertex and degree-sum potentials -/

/-- Number of vertices `u < n` that still belong to at least one unmarked group. -/
def greedyRemVerts (n : ℕ) (gs : List (List ℕ)) (marked : List ℕ) : ℕ :=
  ((List.range n).filter fun u => decide (0 < remCount gs marked u)).length

/-- Sum of original group degrees `vDeg[u]` over vertices `u < n` with `0 < remCount gs marked u`. -/
def remVGrps (n : ℕ) (gs : List (List ℕ)) (vDeg marked : List ℕ) : ℕ :=
  (((List.range n).filter fun u => decide (0 < remCount gs marked u)).map
    fun u => vDeg.getD u 0).sum

theorem greedyRemVerts_le_n (n : ℕ) (gs : List (List ℕ)) (marked : List ℕ) :
    greedyRemVerts n gs marked ≤ n := by
  unfold greedyRemVerts
  calc ((List.range n).filter _).length ≤ (List.range n).length := List.length_filter_le _ _
    _ = n := List.length_range

private theorem sum_groupCount_eq_totalEntries {n : ℕ} {gs : List (List ℕ)}
    (hnd : ∀ C ∈ gs, C.Nodup) (hlt : ∀ C ∈ gs, ∀ u ∈ C, u < n) :
    ((List.range n).map fun u => groupCount gs u).sum = groupsTotalEntries gs := by
  induction gs with
  | nil => simp [groupCount, groupsTotalEntries]
  | cons C rest ih =>
    have hCnd : C.Nodup := hnd C (List.mem_cons_self ..)
    have hClt : ∀ u ∈ C, u < n := hlt C (List.mem_cons_self ..)
    have hrest := ih (fun g hg => hnd g (List.mem_cons_of_mem _ hg))
      (fun g hg => hlt g (List.mem_cons_of_mem _ hg))
    unfold groupsTotalEntries at hrest ⊢
    simp only [List.map_cons, List.sum_cons, ← hrest]
    have hsplit : ∀ l : List ℕ,
        (l.map fun u => groupCount (C :: rest) u).sum =
        (l.map fun u => if u ∈ C then 1 else 0).sum + (l.map fun u => groupCount rest u).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, groupCount, List.countP_cons] at ihx ⊢
        by_cases hx : x ∈ C
        · simp [hx]; omega
        · simp [hx]; omega
    rw [hsplit]
    congr 1
    have hsum_filt : ∀ l : List ℕ,
        (l.map fun u => if u ∈ C then 1 else 0).sum = (l.filter fun u => decide (u ∈ C)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ihx]
        by_cases hx : x ∈ C
        · simp [hx]; omega
        · simp [hx]
    rw [hsum_filt, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← List.toFinset_card_of_nodup hCnd]
    congr 1
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hClt u h, h⟩⟩

theorem remVGrps_le_totalEntries {n k : ℕ} {gs : List (List ℕ)}
    {gOff gVerts vGrps vDeg marked : List ℕ}
    (hgi : ProgGroupsInv n k gs gOff gVerts vGrps vDeg) :
    remVGrps n gs vDeg marked ≤ groupsTotalEntries gs := by
  unfold remVGrps
  have hle : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ),
      ((l.filter p).map f).sum ≤ (l.map f).sum := by
    intro l p f
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]; omega
      · omega
  calc (((List.range n).filter _).map fun u => vDeg.getD u 0).sum
      ≤ ((List.range n).map fun u => vDeg.getD u 0).sum := hle _ _ _
    _ = ((List.range n).map fun u => groupCount gs u).sum := by
        congr 1
        refine List.map_congr_left fun u hu => ?_
        exact hgi.vDeg_eq_groupCount (List.mem_range.mp hu)
    _ = groupsTotalEntries gs := sum_groupCount_eq_totalEntries hgi.nodup hgi.mem_lt

theorem remCount_le_groupCount (gs : List (List ℕ)) (marked : List ℕ) (u : ℕ) :
    remCount gs marked u ≤ groupCount gs u := by
  unfold remCount groupCount remGroups
  have h1 : (((List.range gs.length).filter fun g => decide (marked.getD g 0 = 0)).map
      fun g => gs.getD g []).countP (fun C => decide (u ∈ C)) ≤
      ((List.range gs.length).map fun g => gs.getD g []).countP (fun C => decide (u ∈ C)) := by
    have hfilt : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → List ℕ) (q : List ℕ → Bool),
        ((l.filter p).map f).countP q ≤ (l.map f).countP q := by
      intro l p f q
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.countP_cons]
        by_cases hp : p x = true <;> by_cases hq : q (f x) = true <;>
          simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.countP_cons] <;> omega
    exact hfilt _ _ _ _
  have hmap : (List.range gs.length).map (fun g => gs.getD g []) = gs := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem gs [] h2
  rw [hmap] at h1
  exact h1

theorem remCount_after_vertex_le {gs : List (List ℕ)} {m₁ m₂ : List ℕ} {v : ℕ}
    (h : ∀ g < gs.length, m₂.getD g 0 = 0 ↔ m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) (u : ℕ) :
    remCount gs m₂ u ≤ remCount gs m₁ u := by
  unfold remCount groupCount
  rw [remGroups_after_vertex h]
  have hle : ∀ (l : List (List ℕ)) (p q : List ℕ → Bool),
      (l.filter p).countP q ≤ l.countP q := by
    intro l p q
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.countP_cons]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;>
        simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega
  exact hle _ _ _

theorem remCount_after_vertex_self {gs : List (List ℕ)} {m₁ m₂ : List ℕ} {v : ℕ}
    (h : ∀ g < gs.length, m₂.getD g 0 = 0 ↔ m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) :
    remCount gs m₂ v = 0 := by
  unfold remCount groupCount
  rw [remGroups_after_vertex h, List.countP_eq_zero]
  intro C hC
  have hnot := of_decide_eq_true (List.mem_filter.mp hC).2
  simp [hnot]

private theorem filter_sub_drop_one {l : List ℕ} (hnd : l.Nodup) {p q : ℕ → Bool} {f : ℕ → ℕ}
    {v : ℕ} (hv : v ∈ l) (hpv : p v = true) (hqv : q v = false)
    (hsub : ∀ x ∈ l, q x = true → p x = true) :
    ((l.filter q).map f).sum + f v ≤ ((l.filter p).map f).sum := by
  induction l with
  | nil => simp at hv
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hv with rfl | hv_as
    · simp only [List.filter_cons, hpv, hqv, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      have hle : ∀ xs : List ℕ, (∀ x ∈ xs, q x = true → p x = true) →
          ((xs.filter q).map f).sum ≤ ((xs.filter p).map f).sum := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons y ys ihy =>
          have h1 := ihy fun x hx => hxs x (List.mem_cons_of_mem _ hx)
          simp only [List.filter_cons]
          by_cases hqy : q y = true
          · have hpy := hxs y (List.mem_cons_self ..) hqy
            simp only [hqy, hpy, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          · simp only [hqy, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp only [List.map_cons, List.sum_cons]; omega
            · exact h1
      have := hle as fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      omega
    · have hih := ih hnd.2 hv_as fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.filter_cons]
      by_cases hqa : q a = true
      · have hpa := hsub a (List.mem_cons_self ..) hqa
        simp only [hqa, hpa, ↓reduceIte, List.map_cons, List.sum_cons]; omega
      · simp only [hqa, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · exact hih

theorem remVerts_after_vertex {n : ℕ} {gs : List (List ℕ)} {m₁ m₂ : List ℕ} {v : ℕ}
    (hv : v < n) (hpos : 0 < remCount gs m₁ v)
    (h : ∀ g < gs.length, m₂.getD g 0 = 0 ↔ m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) :
    greedyRemVerts n gs m₂ + 1 ≤ greedyRemVerts n gs m₁ := by
  have hsum := filter_sub_drop_one (l := List.range n) List.nodup_range (f := fun _ => 1)
    (p := fun u => decide (0 < remCount gs m₁ u))
    (q := fun u => decide (0 < remCount gs m₂ u))
    (List.mem_range.mpr hv) (decide_eq_true hpos)
    (by rw [remCount_after_vertex_self h]; decide)
    (fun u _ hu => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hu)
      (remCount_after_vertex_le h u)))
  have hlen : ∀ l : List ℕ, (l.map fun _ => 1).sum = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  unfold greedyRemVerts
  rw [hlen, hlen] at hsum
  exact hsum

theorem remVGrps_after_vertex {n : ℕ} {gs : List (List ℕ)} {vDeg m₁ m₂ : List ℕ} {v : ℕ}
    (hv : v < n) (hpos : 0 < remCount gs m₁ v)
    (h : ∀ g < gs.length, m₂.getD g 0 = 0 ↔ m₁.getD g 0 = 0 ∧ v ∉ gs.getD g []) :
    remVGrps n gs vDeg m₂ + vDeg.getD v 0 ≤ remVGrps n gs vDeg m₁ :=
  filter_sub_drop_one (l := List.range n) List.nodup_range (f := fun u => vDeg.getD u 0)
    (p := fun u => decide (0 < remCount gs m₁ u))
    (q := fun u => decide (0 < remCount gs m₂ u))
    (List.mem_range.mpr hv) (decide_eq_true hpos)
    (by rw [remCount_after_vertex_self h]; decide)
    (fun u _ hu => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hu)
      (remCount_after_vertex_le h u)))

private theorem chosen_succ_le_cap {n outCap v : ℕ} {gs : List (List ℕ)} {chosen : List ℕ}
    (hcap : ((List.range n).filter fun u => decide (0 < groupCount gs u)).length ≤ outCap)
    (hnd : chosen.Nodup) (hv_not : v ∉ chosen)
    (hsub : ∀ u ∈ chosen, u < n ∧ 0 < groupCount gs u)
    (hv_lt : v < n) (hv_pos : 0 < groupCount gs v) :
    chosen.length + 1 ≤ outCap := by
  have hnd' : (v :: chosen).Nodup := List.nodup_cons.mpr ⟨hv_not, hnd⟩
  have hcard : (v :: chosen).toFinset.card ≤
      ((List.range n).filter fun u => decide (0 < groupCount gs u)).toFinset.card := by
    refine Finset.card_le_card fun u hu => ?_
    rw [List.mem_toFinset] at hu ⊢
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨hv_lt, hv_pos⟩
    · exact hsub u hu'
  rw [List.toFinset_card_of_nodup hnd',
    List.toFinset_card_of_nodup (List.nodup_range.filter _), List.length_cons] at hcard
  omega

/-- For `allGroups I`, at most `I.G.n - 1` vertices belong to at least one group (since the root
`I.r < I.G.n` belongs to no group). This lets `Choose` pass `outCap = I.G.n - 1` directly into
`greedySetCover`. -/
theorem count_pos_groupCount_allGroups_le (I : ChooseInput) :
    ((List.range I.G.n).filter fun v => decide (0 < groupCount (allGroups I) v)).length ≤
      I.G.n - 1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hsub : ((List.range I.G.n).filter fun v => decide (0 < groupCount (allGroups I) v)).toFinset ⊆
      (Finset.range I.G.n).erase I.r := by
    intro v hv
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, hv.1⟩
    intro heq; subst heq
    unfold groupCount at hv
    obtain ⟨C, hC, hrC⟩ := List.countP_pos_iff.mp hv.2
    exact ((allGroups_props I hC).2.2.2 I.r (of_decide_eq_true hrC)).2 rfl
  calc ((List.range I.G.n).filter fun v => decide (0 < groupCount (allGroups I) v)).toFinset.card
      ≤ ((Finset.range I.G.n).erase I.r).card := Finset.card_le_card hsub
    _ = I.G.n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr I.root_lt), Finset.card_range]

/-! ### `greedyLoop` procedure -/

/-- Main greedy set-cover loop (Algorithm 2, lines 16–19, Section 5.2):
starting from initialized buckets `(cnt, head, prev, next)` and zeroed `gDone`, repeatedly pick
a vertex from the largest nonempty bucket `curMax`, record it in `out`, and mark all of its
groups via `processVertex`. Returns the number of chosen vertices. -/
wram_def greedyLoop (procVP : ℕ)
    (n, k, gOff, gVerts, vGrps, vDeg, gDone, cnt, head, prev, next, out) {
  curMax := k
  outLen := 0
  while 0 < curMax {
    v := mem[head + curMax]
    if v == n {
      curMax := curMax - 1
    } else {
      mem[out + outLen] := v
      outLen := outLen + 1
      x := procVP(n, k, v, gOff, gVerts, vGrps, vDeg, gDone, cnt, head, prev, next)
      skip
    }
  }
  return outLen
}

/-- Named input tuple for `greedyLoopSpec`. -/
structure ProgGreedyLoopArgs where
  n : ℕ
  k : ℕ
  outCap : ℕ
  gs : List (List ℕ)
  gOff : List ℕ
  gVerts : List ℕ
  vGrps : List ℕ
  vDeg : List ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ

/-- Specification of `greedyLoop` without cost. -/
def greedyLoopSpec (w : ℕ) : Spec ProgGreedyLoopArgs where
  pre := fun x args =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (gDoneA : ℕ)
      (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ) (outA : ℕ),
      ⌜args = [x.n, x.k, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA, outA] ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        BucketsInv x.n x.k x.vDeg x.head x.prev x.next ∧
        ((List.range x.n).filter fun u => decide (0 < groupCount x.gs u)).length ≤ x.outCap ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧ gVertsA + x.k * x.n < 2 ^ w ∧
        vGrpsA + x.k * x.n < 2 ^ w ∧ vDegA + x.n < 2 ^ w ∧
        gDoneA + x.k * x.n < 2 ^ w ∧ cntA + x.n < 2 ^ w ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        outA + x.outCap < 2 ^ w ∧
        x.k * x.n + x.n + x.k + 4 < 2 ^ w⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.free gDoneA (x.k * x.n) *
      Assn.list cntA x.vDeg *
      Assn.list headA x.head *
      Assn.list prevA x.prev *
      Assn.list nextA x.next *
      Assn.free outA x.outCap
  post := fun x args ret =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (gDoneA : ℕ)
      (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ) (outA : ℕ) (chosen : List ℕ),
      ⌜args = [x.n, x.k, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA, outA] ∧
        ret = chosen.length ∧ chosen.length ≤ x.outCap ∧ IsGreedyRun x.gs chosen⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.list outA chosen

/-- Cost of `greedyLoop` on `n` vertices and `k` colors. -/
def greedyLoopCost (n k : ℕ) : ℕ :=
  320 * (k * n) + 200 * n + 40 * k + 60

private structure GreedyLoopInv (n k outCap : ℕ) (gs : List (List ℕ))
    (curMax : ℕ) (chosen : List ℕ) (marked cnt head prev next outBuf : List ℕ) : Prop where
  curMax_le : curMax ≤ k
  marked_len : marked.length = k * n
  cnt_eq : ∀ u < n, cnt.getD u 0 = remCount gs marked u
  max_le : ∀ u < n, remCount gs marked u ≤ curMax
  buckets : BucketsInv n k cnt head prev next
  out_len : outBuf.length = outCap
  chosen_le : chosen.length ≤ outCap
  out_prefix : outBuf.take chosen.length = chosen
  chosen_nodup : chosen.Nodup
  chosen_sub : ∀ u ∈ chosen, u < n ∧ 0 < groupCount gs u ∧ remCount gs marked u = 0
  cont : ∀ tail, IsGreedyRun (remGroups gs marked) tail → IsGreedyRun gs (chosen ++ tail)

private theorem take_set_append_out {xs pref : List ℕ} {v : ℕ}
    (hpref : xs.take pref.length = pref) (hlen : pref.length < xs.length) :
    (xs.set pref.length v).take (pref.length + 1) = pref ++ [v] := by
  have h1 : (xs.set pref.length v).take (pref.length + 1) =
      (xs.set pref.length v).take pref.length ++
        [(xs.set pref.length v)[pref.length]'(by simpa)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa)]; simp
  rw [h1, List.take_set_of_le le_rfl, hpref, List.getElem_set_self]

attribute [local irreducible]
  remGroups remCount remEntries remVEntries newlyMarkedEntries greedyRemVerts remVGrps in
theorem greedyLoop_meets {w : ℕ} {p : Program} {f procVP : ℕ}
    (hproc : p.procs[f]? = some (greedyLoop procVP))
    (hprocV : Meets w p procVP ((processVertexSpec w).withCost fun x _ =>
      processVertexCost (x.vDeg.getD x.v 0) (newlyMarkedEntries x.gs x.marked x.v))) :
    Meets w p f ((greedyLoopSpec w).withCost fun x _ => greedyLoopCost x.n x.k) := by
  sep_enter ⟨n, k, outCap, gs, gOff, gVerts, vGrps, vDeg, head₀, prev₀, next₀⟩
    with hgi hb₀ hcap hgOffA hgVertsA hvGrpsA hvDegA hgDoneA hcntA hheadA hprevA hnextA houtA hbig
  sep_step; sep_step
  have hinit : GreedyLoopInv n k outCap gs k [] (List.replicate (k * n) 0) vDeg head₀ prev₀ next₀
      (List.replicate outCap 0) := by
    refine ⟨le_rfl, by simp, fun u hu => ?_, fun u hu => ?_, hb₀, by simp, Nat.zero_le _,
      by simp, List.nodup_nil, fun _ h => by simp at h, fun tail ht => ?_⟩
    · rw [remCount_replicate_zero]; exact hgi.vDeg_eq_groupCount hu
    · rw [remCount_replicate_zero, ← hgi.vDeg_eq_groupCount hu]; exact hgi.vDeg_le u hu
    · rw [remGroups_replicate_zero] at ht; simpa using ht
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let (curMax, chosen, marked, cnt, head, prev, next, outBuf, v₀, x₀) := st
      ⟨[n, k, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA, outA,
        curMax, chosen.length, v₀, x₀],
       GreedyLoopInv n k outCap gs curMax chosen marked cnt head prev next outBuf,
       40 * (curMax : ℤ) + 200 * (greedyRemVerts n gs marked : ℤ) +
         60 * (remVGrps n gs vDeg marked : ℤ) + 260 * (remEntries gs marked : ℤ) + 20,
       [Assn.list gOffA gOff,
        Assn.list gVertsA gVerts,
        Assn.list vGrpsA vGrps,
        Assn.list vDegA vDeg,
        Assn.list gDoneA marked,
        Assn.list cntA cnt,
        Assn.list headA head,
        Assn.list prevA prev,
        Assn.list nextA next,
        Assn.list outA outBuf]⟩)
    (fun st => st.1 + greedyRemVerts n gs st.2.2.1)
    from (k, [], List.replicate (k * n) 0, vDeg, head₀, prev₀, next₀, List.replicate outCap 0, 0, 0)
    with ⟨curMax, chosen, marked, cnt, head, prev, next, outBuf, v₀, x₀⟩
  · have hg : GreedyLoopInv n k outCap gs curMax chosen marked cnt head prev next outBuf := hinv
    have hcm_pos : 0 < curMax := hcond
    have hcm_le : curMax ≤ k := hg.curMax_le
    have hbCur := hg.buckets
    have hhl := hbCur.head_len
    have hv_eq : head[curMax]'(by omega) = head.getD curMax n :=
      (List.getD_eq_getElem head n (by omega)).symm
    have hv_le : head.getD curMax n ≤ n := hbCur.head_le curMax hcm_le
    sep_step; sep_step
    · -- Branch `v == n`: bucket `curMax` is empty, move `curMax` down by 1.
      have hnil : head.getD curMax n = n := by rw [← hv_eq]; exact hcond_1
      have hmax' : ∀ u < n, remCount gs marked u ≤ curMax - 1 := by
        intro u hu
        have hne := hbCur.head_eq_nil_cnt_ne hcm_le hnil u hu
        rw [hg.cnt_eq u hu] at hne
        have hle := hg.max_le u hu
        omega
      have hgNext : GreedyLoopInv n k outCap gs (curMax - 1) chosen marked cnt head prev next outBuf :=
        ⟨by omega, hg.marked_len, hg.cnt_eq, hmax', hbCur, hg.out_len, hg.chosen_le, hg.out_prefix,
          hg.chosen_nodup, hg.chosen_sub, hg.cont⟩
      sep_run
    · -- Branch `v ≠ n`: `v < n` is in bucket `curMax ≥ 1`.
      have hv_lt : head.getD curMax n < n := by
        have hne : head.getD curMax n ≠ n := by rw [← hv_eq]; exact hcond_1
        omega
      set vVal := head.getD curMax n
      have hv_cnt : remCount gs marked vVal = curMax := by
        rw [← hg.cnt_eq vVal hv_lt]
        exact hbCur.head_lt_cnt hcm_le hv_lt
      have hv_pos : 0 < remCount gs marked vVal := by omega
      have hv_gpos : 0 < groupCount gs vVal :=
        lt_of_lt_of_le hv_pos (remCount_le_groupCount gs marked vVal)
      have hv_not_ch : vVal ∉ chosen := fun hmem => by
        have := (hg.chosen_sub vVal hmem).2.2; omega
      have hch_succ_le : chosen.length + 1 ≤ outCap :=
        chosen_succ_le_cap hcap hg.chosen_nodup hv_not_ch
          (fun u hu => ⟨(hg.chosen_sub u hu).1, (hg.chosen_sub u hu).2.1⟩) hv_lt hv_gpos
      have houtL := hg.out_len
      have hml := hg.marked_len
      have hcntCur := hg.cnt_eq
      have hv_r : head[curMax]'(by omega) = vVal := hv_eq
      sep_step; sep_step
      sep_step from (⟨n, k, vVal, gs, gOff, gVerts, vGrps, vDeg, marked, cnt, head, prev, next⟩ :
        ProgProcessVertexArgs) with _ hml' hmspec hcntNext hbNext
      have hrem_verts := remVerts_after_vertex hv_lt hv_pos hmspec
      have hrem_vgrps := remVGrps_after_vertex (vDeg := vDeg) hv_lt hv_pos hmspec
      have hrem_ent := remEntries_after_vertex hmspec
      have hmax_all : ∀ u, groupCount (remGroups gs marked) u ≤ groupCount (remGroups gs marked) vVal := by
        intro u
        have h1 : groupCount (remGroups gs marked) u = remCount gs marked u := by unfold remCount; rfl
        have h2 : groupCount (remGroups gs marked) vVal = remCount gs marked vVal := by unfold remCount; rfl
        rw [h1, h2, hv_cnt]
        by_cases hu : u < n
        · exact hg.max_le u hu
        · have h0 : remCount gs marked u = 0 := by
            unfold remCount groupCount remGroups
            rw [List.countP_eq_zero]
            intro C hC
            obtain ⟨g, hgmem, rfl⟩ := List.mem_map.mp hC
            have hglt : g < gs.length := List.mem_range.mp (List.mem_filter.mp hgmem).1
            rw [List.getD_eq_getElem gs [] hglt]
            simp only [decide_eq_true_eq]
            intro huC
            exact hu (hgi.mem_lt _ (List.getElem_mem hglt) u huC)
          omega
      have hrem_ne : remGroups gs marked ≠ [] := by
        intro hnil
        unfold remCount groupCount at hv_pos
        rw [hnil] at hv_pos; simp at hv_pos
      have hgNext : GreedyLoopInv n k outCap gs curMax (chosen ++ [vVal]) marked' cnt' head' prev' next'
          (outBuf.set chosen.length vVal) := by
        refine ⟨hcm_le, hml', hcntNext,
          fun u hu => le_trans (remCount_after_vertex_le hmspec u) (hg.max_le u hu),
          hbNext, by simp [houtL], by simpa using hch_succ_le,
          by simpa [List.length_append] using take_set_append_out hg.out_prefix (by omega),
          List.nodup_append.mpr ⟨hg.chosen_nodup, List.nodup_singleton _, fun a ha b hb => by
            rw [List.mem_singleton.mp hb]; intro heq; exact hv_not_ch (heq ▸ ha)⟩,
          fun u hu => ?_, fun tail ht => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · have hs := hg.chosen_sub u hu
            have hle := remCount_after_vertex_le hmspec u
            exact ⟨hs.1, hs.2.1, by omega⟩
          · exact ⟨hv_lt, hv_gpos, remCount_after_vertex_self hmspec⟩
        · rw [remGroups_after_vertex hmspec] at ht
          have hv_pos' : 0 < groupCount (remGroups gs marked) vVal := by unfold remCount at hv_pos; exact hv_pos
          have hcons : IsGreedyRun (remGroups gs marked) (vVal :: tail) :=
            .cons hrem_ne hv_pos' hmax_all ht
          simpa [List.append_assoc] using hg.cont (vVal :: tail) hcons
      have hlen_eq : (chosen ++ [vVal]).length = chosen.length + 1 := by simp
      sep_run
      rw [hv_eq]
      sep_exists (curMax, chosen ++ [vVal], marked', cnt', head', prev', next',
        outBuf.set chosen.length vVal, vVal, 0)
      · unfold processVertexCost; omega
  · -- Loop exit: `curMax = 0`
    have hg : GreedyLoopInv n k outCap gs curMax chosen marked cnt head prev next outBuf := hinv
    have hcm0 : curMax = 0 := by omega
    have hrem_nil : remGroups gs marked = [] := by
      cases hrg : remGroups gs marked with
      | nil => rfl
      | cons C rest =>
        exfalso
        have hC_in_rg : C ∈ remGroups gs marked := by rw [hrg]; exact List.mem_cons_self ..
        have hC_in_rg' : C ∈ ((List.range gs.length).filter fun g => decide (marked.getD g 0 = 0)).map
            fun g => gs.getD g [] := by unfold remGroups at hC_in_rg; exact hC_in_rg
        obtain ⟨g, hgmem, hCg⟩ := List.mem_map.mp hC_in_rg'
        have hglt : g < gs.length := List.mem_range.mp (List.mem_filter.mp hgmem).1
        have hC_in_gs : C ∈ gs := by
          rw [← hCg, List.getD_eq_getElem gs [] hglt]; exact List.getElem_mem hglt
        have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (hgi.nonempty C hC_in_gs)
        obtain ⟨u, huC⟩ := List.exists_mem_of_ne_nil C hC_ne
        have hu_lt : u < n := hgi.mem_lt C hC_in_gs u huC
        have hpos : 0 < remCount gs marked u := by
          unfold remCount groupCount
          rw [List.countP_pos_iff]
          exact ⟨C, hC_in_rg, decide_eq_true huC⟩
        have hle := hg.max_le u hu_lt
        omega
    have hrun : IsGreedyRun gs chosen := by
      have := hg.cont [] (by rw [hrem_nil]; exact .nil)
      simpa using this
    have hch_le := hg.chosen_le
    have hout_split : Assn.list outA outBuf =
        Assn.list outA chosen * Assn.list (outA + chosen.length) (outBuf.drop chosen.length) := by
      conv_lhs => rw [← List.take_append_drop chosen.length outBuf, hg.out_prefix]
      exact Assn.list_append outA chosen (outBuf.drop chosen.length)
    sep_apply hout_split
    sep_run
  · have hrv := greedyRemVerts_le_n n gs (List.replicate (k * n) 0)
    have hrg := remVGrps_le_totalEntries (marked := List.replicate (k * n) 0) hgi
    have hre : remEntries gs (List.replicate (k * n) 0) = groupsTotalEntries gs :=
      remEntries_replicate_zero gs (k * n)
    have htot := hgi.tot_le
    simp only [Assn.free]
    unfold greedyLoopCost
    sep_entail

/-! ### Top-level `greedySetCover` procedure and module -/

/-- Greedy set cover of Algorithm 2 (`Choose`, Section 5.2):
initializes the doubly-linked bucket lists from `vDeg` and runs the greedy loop.
Returns `chosen.length` and writes a greedy run `chosen` (`IsGreedyRun gs chosen`) at `out`. -/
wram_def greedySetCover (initP loopP : ℕ)
    (n, k, gOff, gVerts, vGrps, vDeg, gDone, cnt, head, prev, next, out) {
  x := initP(n, k, vDeg, cnt, head, prev, next)
  outLen := loopP(n, k, gOff, gVerts, vGrps, vDeg, gDone, cnt, head, prev, next, out)
  return outLen
}

/-- Named input tuple for `greedySetCoverSpec`. -/
structure GreedySetCoverArgs where
  n : ℕ
  k : ℕ
  outCap : ℕ
  gs : List (List ℕ)
  gOff : List ℕ
  gVerts : List ℕ
  vGrps : List ℕ
  vDeg : List ℕ

/-- Specification of `greedySetCover` without cost. -/
def greedySetCoverSpec (w : ℕ) : Spec GreedySetCoverArgs where
  pre := fun x args =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (gDoneA : ℕ)
      (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ) (outA : ℕ),
      ⌜args = [x.n, x.k, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA, outA] ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        ((List.range x.n).filter fun u => decide (0 < groupCount x.gs u)).length ≤ x.outCap ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧ gVertsA + x.k * x.n < 2 ^ w ∧
        vGrpsA + x.k * x.n < 2 ^ w ∧ vDegA + x.n < 2 ^ w ∧
        gDoneA + x.k * x.n < 2 ^ w ∧ cntA + x.n < 2 ^ w ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        outA + x.outCap < 2 ^ w ∧
        x.k * x.n + x.n + x.k + 4 < 2 ^ w⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.free gDoneA (x.k * x.n) *
      Assn.free cntA x.n *
      Assn.free headA (x.k + 1) *
      Assn.free prevA x.n *
      Assn.free nextA x.n *
      Assn.free outA x.outCap
  post := fun x args ret =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (gDoneA : ℕ)
      (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ) (outA : ℕ) (chosen : List ℕ),
      ⌜args = [x.n, x.k, gOffA, gVertsA, vGrpsA, vDegA, gDoneA, cntA, headA, prevA, nextA, outA] ∧
        ret = chosen.length ∧ chosen.length ≤ x.outCap ∧ IsGreedyRun x.gs chosen⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.list outA chosen

/-- Cost of `greedySetCover` on `n` vertices and `k` colors. -/
def greedySetCoverCost (n k : ℕ) : ℕ :=
  320 * (k * n) + 290 * n + 70 * k + 180

theorem greedySetCover_meets {w : ℕ} {p : Program} {f initP loopP : ℕ}
    (hproc : p.procs[f]? = some (greedySetCover initP loopP))
    (hinit : Meets w p initP ((bucketsInitSpec w).withCost fun x _ => bucketsInitCost x.n x.k))
    (hloop : Meets w p loopP ((greedyLoopSpec w).withCost fun x _ => greedyLoopCost x.n x.k)) :
    Meets w p f ((greedySetCoverSpec w).withCost fun x _ => greedySetCoverCost x.n x.k) := by
  sep_enter ⟨n, k, outCap, gs, gOff, gVerts, vGrps, vDeg⟩
    with hgi hcap hgOffA hgVertsA hvGrpsA hvDegA hgDoneA hcntA hheadA hprevA hnextA houtA hbig
  have hvDegL := hgi.vDeg_len
  have hvDegLe := hgi.vDeg_le
  sep_step from (⟨n, k, vDeg⟩ : ProgBucketsInitArgs) with hb
  sep_step from (⟨n, k, outCap, gs, gOff, gVerts, vGrps, vDeg, headL, prevL, nextL⟩ :
    ProgGreedyLoopArgs) with hch_le hrun
  sep_run
  · unfold greedySetCoverCost bucketsInitCost greedyLoopCost; omega

/-- `O(n k)` bound for `greedySetCover` when `1 ≤ n` and `1 ≤ k` (as in Theorem 6). -/
theorem greedySetCoverCost_le_nk {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    greedySetCoverCost n k ≤ 860 * (n * k) := by
  have h1 : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have h2 : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  have h3 : 1 ≤ n * k := Nat.mul_pos hn hk
  have hcomm : k * n = n * k := Nat.mul_comm k n
  unfold greedySetCoverCost
  omega

/-- Self-contained module packaging all eight greedy set-cover procedures for linking into `Choose`. -/
def greedyMod : Module String :=
  ⟨[("bucketPush", fun _ => bucketPush),
    ("bucketUnlink", fun _ => bucketUnlink),
    ("bucketMoveDown", fun idx => bucketMoveDown (idx "bucketUnlink") (idx "bucketPush")),
    ("bucketsInit", fun idx => bucketsInit (idx "bucketPush")),
    ("markGroup", fun idx => markGroup (idx "bucketMoveDown")),
    ("processVertex", fun idx => processVertex (idx "markGroup")),
    ("greedyLoop", fun idx => greedyLoop (idx "processVertex")),
    ("greedySetCover", fun idx => greedySetCover (idx "bucketsInit") (idx "greedyLoop"))]⟩

theorem greedyMod_noRand : greedyMod.NoRand := by
  unfold greedyMod
  wram_no_rand

/-- One-shot theorem giving `Meets` with explicit cost `greedySetCoverCost` for `greedySetCover`
in any program placing `greedyMod`. -/
theorem greedyMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : greedyMod.Placed p idx) :
    Meets w p (idx "greedySetCover")
      ((greedySetCoverSpec w).withCost fun x _ => greedySetCoverCost x.n x.k) := by
  have hpushP := hm.get (n := "bucketPush") (b := fun _ => bucketPush) (by simp [greedyMod])
  have hunlP := hm.get (n := "bucketUnlink") (b := fun _ => bucketUnlink) (by simp [greedyMod])
  have hmoveP := hm.get (n := "bucketMoveDown")
    (b := fun idx => bucketMoveDown (idx "bucketUnlink") (idx "bucketPush")) (by simp [greedyMod])
  have hinitP := hm.get (n := "bucketsInit")
    (b := fun idx => bucketsInit (idx "bucketPush")) (by simp [greedyMod])
  have hmarkP := hm.get (n := "markGroup")
    (b := fun idx => markGroup (idx "bucketMoveDown")) (by simp [greedyMod])
  have hpvP := hm.get (n := "processVertex")
    (b := fun idx => processVertex (idx "markGroup")) (by simp [greedyMod])
  have hloopP := hm.get (n := "greedyLoop")
    (b := fun idx => greedyLoop (idx "processVertex")) (by simp [greedyMod])
  have hgscP := hm.get (n := "greedySetCover")
    (b := fun idx => greedySetCover (idx "bucketsInit") (idx "greedyLoop")) (by simp [greedyMod])
  have hpush := bucketPush_meets (w := w) hpushP
  have hunl := bucketUnlink_meets (w := w) hunlP
  have hmove := bucketMoveDown_meets hmoveP hunl hpush
  have hinit := bucketsInit_meets hinitP hpush
  have hmark := markGroup_meets hmarkP hmove
  have hpv := processVertex_meets hpvP hmark
  have hloop := greedyLoop_meets hloopP hpv
  exact greedySetCover_meets hgscP hinit hloop

/-- Non-vacuity witness: the precondition of `greedySetCoverSpec` is satisfiable (for `n = 1`,
`k = 1`, `gs = []`, `outCap = 0`, at `w = 8`). -/
example : ∃ (x : GreedySetCoverArgs) (args : List ℕ) (h : Heap) (c : ℤ),
    (greedySetCoverSpec 8).pre x args h c := by
  let x : GreedySetCoverArgs :=
    ⟨1, 1, 0, [], [0, 0], [0], [0], [0]⟩
  have hgi : ProgGroupsInv 1 1 [] [0, 0] [0] [0] [0] := progGroupsInv_init 1 1
  have hcap : ((List.range 1).filter fun u => decide (0 < groupCount [] u)).length ≤ 0 := by
    simp [groupCount]
  have hmem : ListAt (fun _ => 0) 0 (List.replicate 11 0) := by
    intro i hi; rw [List.getElem_replicate]
  obtain ⟨h, hh, _, _⟩ := Assn.exists_list_of_listAt (w := 8) hmem (by decide)
  have hsplit : Assn.list 0 (List.replicate 11 0) =
      Assn.list 0 [0, 0] * Assn.list 2 [0] * Assn.list 3 [0] * Assn.list 4 [0] *
      Assn.free 5 1 * Assn.free 6 1 * Assn.free 7 2 * Assn.free 9 1 * Assn.free 10 1 *
      Assn.free 11 0 := by
    simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsplit] at hh
  refine ⟨x, [1, 1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 11], h, 0, ?_⟩
  simp only [greedySetCoverSpec, Assn.iSup_apply]
  refine ⟨0, 2, 3, 4, 5, 6, 7, 9, 10, 11, ?_⟩
  have hfacts : ([1, 1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 11] : List ℕ) =
      [x.n, x.k, 0, 2, 3, 4, 5, 6, 7, 9, 10, 11] ∧
      ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
      ((List.range x.n).filter fun u => decide (0 < groupCount x.gs u)).length ≤ x.outCap ∧
      0 + x.k * x.n + 1 < 2 ^ 8 ∧ 2 + x.k * x.n < 2 ^ 8 ∧
      3 + x.k * x.n < 2 ^ 8 ∧ 4 + x.n < 2 ^ 8 ∧
      5 + x.k * x.n < 2 ^ 8 ∧ 6 + x.n < 2 ^ 8 ∧
      7 + x.k + 1 < 2 ^ 8 ∧ 9 + x.n < 2 ^ 8 ∧ 10 + x.n < 2 ^ 8 ∧
      11 + x.outCap < 2 ^ 8 ∧
      x.k * x.n + x.n + x.k + 4 < 2 ^ 8 :=
    ⟨rfl, hgi, hcap, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
  have hle : Assn.list 0 [0, 0] * Assn.list 2 [0] * Assn.list 3 [0] * Assn.list 4 [0] *
      Assn.free 5 1 * Assn.free 6 1 * Assn.free 7 2 * Assn.free 9 1 * Assn.free 10 1 *
      Assn.free 11 0 ≤
      ⌜([1, 1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 11] : List ℕ) =
        [x.n, x.k, 0, 2, 3, 4, 5, 6, 7, 9, 10, 11] ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        ((List.range x.n).filter fun u => decide (0 < groupCount x.gs u)).length ≤ x.outCap ∧
        0 + x.k * x.n + 1 < 2 ^ 8 ∧ 2 + x.k * x.n < 2 ^ 8 ∧
        3 + x.k * x.n < 2 ^ 8 ∧ 4 + x.n < 2 ^ 8 ∧
        5 + x.k * x.n < 2 ^ 8 ∧ 6 + x.n < 2 ^ 8 ∧
        7 + x.k + 1 < 2 ^ 8 ∧ 9 + x.n < 2 ^ 8 ∧ 10 + x.n < 2 ^ 8 ∧
        11 + x.outCap < 2 ^ 8 ∧
        x.k * x.n + x.n + x.k + 4 < 2 ^ 8⌝ *
      Assn.list 0 x.gOff * Assn.list 2 x.gVerts * Assn.list 3 x.vGrps * Assn.list 4 x.vDeg *
      Assn.free 5 (x.k * x.n) * Assn.free 6 x.n * Assn.free 7 (x.k + 1) * Assn.free 9 x.n *
      Assn.free 10 x.n * Assn.free 11 x.outCap := by
    simp only [mul_assoc]
    exact Assn.le_pure_mul hfacts le_rfl
  exact hle h 0 hh

end Arboricity.Choose
