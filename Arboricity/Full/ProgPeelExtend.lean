module

public import Arboricity.Full.Peel
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.ListFacts

/-!
# Lemma 6.1(2b): extending a coloring from `G[V']` to `G`

This file implements the `O(n + m)` coloring-extension procedure of **Lemma 6.1(2b)**
(Section 6.1):

> Any complete coloring of `G'` with `k` colors extends to a complete coloring of `G` with `k`
> colors in `O(n + m)` time. If `G'` is empty, the empty coloring extends in the same time.

The removal record `record : List RemovalEntry` of `Arboricity/Full/Peel.lean` is stored in CSR
format:
* `recOff`: `recOffsets record`, length `record.length + 1`, prefix sums of saved-edge counts;
* `recEdge`: `recEdgesFlat record`, the concatenation of `entry.savedEdges` across `record`.

Procedures:
* `liftPeelColoring (col', keepEdge, m', col)`: writes `liftColoring G V' c'` into a zeroed array
  `col` of length `G.m`, in `O(1 + m')` steps.
* `restoreOneEntry (lo, hi, recEdge, col)`: applies `extendStep` for a single removal entry,
  assigning its saved edges distinct colors `1, 2, …`, in `O(1 + hi - lo)` steps.
* `restorePeelRecord (restoreOneFn) (numRem, recOff, recEdge, col)`: iterates `record` in reverse
  order, computing `record.reverse.foldl extendStep f`, in `O(1 + numRem + totalSaved)` steps.
* `extendPeelColoring (liftFn restoreFn) (col', keepEdge, m', numRem, recOff, recEdge, col)`:
  composes `liftPeelColoring` and `restorePeelRecord` to compute
  `extendColoring G (peeledVerts G k) (peelRecord G k) c'` and certifies `G.IsColoring k` via
  `lemma_6_1_part2b`, in `O(G.n + G.m + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Multigraph

namespace Arboricity.Full

/-! ### CSR layout for `List RemovalEntry` -/

/-- Starting index in `recEdgesFlat record` of entry `i`'s saved edges. -/
def recSavedStart (record : List RemovalEntry) (i : ℕ) : ℕ :=
  ((record.take i).map fun e => e.savedEdges.length).sum

/-- Offset array `[recSavedStart record 0, …, recSavedStart record record.length]`. -/
def recOffsets (record : List RemovalEntry) : List ℕ :=
  (List.range (record.length + 1)).map (recSavedStart record)

/-- Flattened array of all saved edges in `record`, in removal order. -/
def recEdgesFlat (record : List RemovalEntry) : List ℕ :=
  record.flatMap RemovalEntry.savedEdges

theorem recSavedStart_zero (record : List RemovalEntry) : recSavedStart record 0 = 0 := rfl

theorem recSavedStart_succ {record : List RemovalEntry} {i : ℕ} (hi : i < record.length) :
    recSavedStart record (i + 1) =
      recSavedStart record i + (record[i]'hi).savedEdges.length := by
  unfold recSavedStart
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append]
  simp

theorem recSavedStart_mono (record : List RemovalEntry) {i j : ℕ} (h : i ≤ j) :
    recSavedStart record i ≤ recSavedStart record j := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hlt : m < record.length
    · rw [recSavedStart_succ hlt]; omega
    · unfold recSavedStart
      rw [List.take_of_length_le (by omega : record.length ≤ m + 1)]
      have h1 : record.take m = record := List.take_of_length_le (by omega)
      unfold recSavedStart at ih
      rwa [h1] at ih

theorem recOffsets_length (record : List RemovalEntry) :
    (recOffsets record).length = record.length + 1 := by
  simp [recOffsets]

theorem recEdgesFlat_length (record : List RemovalEntry) :
    (recEdgesFlat record).length = recSavedStart record record.length := by
  unfold recEdgesFlat recSavedStart
  rw [List.take_length, List.length_flatMap]

theorem recEdgesFlat_getElem {record : List RemovalEntry} {i r : ℕ} (hi : i < record.length)
    (hr : r < (record[i]'hi).savedEdges.length)
    (hp : recSavedStart record i + r < (recEdgesFlat record).length) :
    (recEdgesFlat record)[recSavedStart record i + r]'hp = (record[i]'hi).savedEdges[r]'hr := by
  have hsplit : record = record.take i ++ record[i]'hi :: record.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hflat : recEdgesFlat record =
      (record.take i).flatMap RemovalEntry.savedEdges ++
      ((record[i]'hi).savedEdges ++ (record.drop (i + 1)).flatMap RemovalEntry.savedEdges) := by
    unfold recEdgesFlat
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have hpref : ((record.take i).flatMap RemovalEntry.savedEdges).length = recSavedStart record i := by
    rw [List.length_flatMap]; rfl
  have hge : ((record.take i).flatMap RemovalEntry.savedEdges).length ≤ recSavedStart record i + r := by
    omega
  simp only [hflat, List.getElem_append_right hge, hpref, Nat.add_sub_cancel_left,
    List.getElem_append_left hr]

/-! ### Bounds on `peelRecord G k` -/

private lemma extendRecordInv_bounds {G : Multigraph} {k : ℕ} {present : Finset ℕ}
    {L : List RemovalEntry} (hrec : ExtendRecordInv G k present L)
    (hsub : present ∪ (L.map RemovalEntry.vertex).toFinset = Finset.range G.n) :
    L.length + present.card = G.n ∧
    (∀ e ∈ L, ∀ j ∈ e.savedEdges, j < G.m) ∧
    (L.flatMap RemovalEntry.savedEdges).Nodup ∧
    ∀ j ∈ L.flatMap RemovalEntry.savedEdges, ¬ G.IsInside present j := by
  induction L generalizing present with
  | nil =>
    simp only [List.length_nil, zero_add, List.map_nil, List.toFinset_nil, Finset.union_empty,
      List.not_mem_nil, false_implies, implies_true, List.flatMap_nil, List.nodup_nil,
      and_true] at hsub ⊢
    rw [hsub, Finset.card_range]
  | cons entry rest ih =>
    obtain ⟨hv_not, hnd, _, hsaved, hrest⟩ := hrec
    have hsub' : insert entry.vertex present ∪ (rest.map RemovalEntry.vertex).toFinset =
        Finset.range G.n := by
      rw [← hsub]; ext x; simp
    have ⟨hlen, hlt, hnd_rest, hnot_in⟩ := ih hrest hsub'
    have hcard_ins : (insert entry.vertex present).card = present.card + 1 :=
      Finset.card_insert_of_notMem hv_not
    have hsaved_lt : ∀ j ∈ entry.savedEdges, j < G.m := fun j hj => ((hsaved j).mp hj).1
    have hsaved_not : ∀ j ∈ entry.savedEdges, ¬ G.IsInside present j := by
      intro j hj hin
      have hmv := ((hsaved j).mp hj).2.1
      obtain ⟨e, he, h1, h2⟩ := isInside_iff.mp hin
      obtain ⟨e', he', hv1 | hv2⟩ := isMeeting_iff.mp hmv
      · rw [he] at he'; cases he'
        exact hv_not (Finset.mem_singleton.mp hv1 ▸ h1)
      · rw [he] at he'; cases he'
        exact hv_not (Finset.mem_singleton.mp hv2 ▸ h2)
    have hdisj : ∀ j ∈ entry.savedEdges, j ∉ rest.flatMap RemovalEntry.savedEdges := by
      intro j hj hmem
      exact hnot_in j hmem ((hsaved j).mp hj).2.2
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · intro e he j hj
      rcases List.mem_cons.mp he with rfl | herest
      · exact hsaved_lt j hj
      · exact hlt e herest j hj
    · rw [List.flatMap_cons, List.nodup_append]
      exact ⟨hnd, hnd_rest, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    · intro j hj hin
      rw [List.flatMap_cons, List.mem_append] at hj
      rcases hj with h1 | h2
      · exact hsaved_not j h1 hin
      · apply hnot_in j h2
        obtain ⟨e, he, ha, hb⟩ := isInside_iff.mp hin
        exact isInside_iff.mpr
          ⟨e, he, Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩

theorem peelRecord_length_le {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    (peelRecord G k).length ≤ G.n := by
  have hinv := peelRun_inv hG k
  have hunion : peeledVerts G k ∪ ((peelRecord G k).reverse.map RemovalEntry.vertex).toFinset =
      Finset.range G.n := by
    rw [List.map_reverse, List.toFinset_reverse]; exact hinv.union_eq
  have h := (extendRecordInv_bounds hinv.record_inv hunion).1
  rw [List.length_reverse] at h
  unfold peelRecord
  omega

theorem peelRecord_edges_lt_m {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    ∀ e ∈ peelRecord G k, ∀ j ∈ e.savedEdges, j < G.m := by
  have hinv := peelRun_inv hG k
  have hunion : peeledVerts G k ∪ ((peelRecord G k).reverse.map RemovalEntry.vertex).toFinset =
      Finset.range G.n := by
    rw [List.map_reverse, List.toFinset_reverse]; exact hinv.union_eq
  have h := (extendRecordInv_bounds hinv.record_inv hunion).2.1
  intro e he j hj
  exact h e (List.mem_reverse.mpr he) j hj

theorem peelRecord_saved_total_le {G : Multigraph} (hG : G.IsValid) (k : ℕ) :
    (recEdgesFlat (peelRecord G k)).length ≤ G.m := by
  have hinv := peelRun_inv hG k
  have hunion : peeledVerts G k ∪ ((peelRecord G k).reverse.map RemovalEntry.vertex).toFinset =
      Finset.range G.n := by
    rw [List.map_reverse, List.toFinset_reverse]; exact hinv.union_eq
  have ⟨_, hlt, hnd, _⟩ := extendRecordInv_bounds hinv.record_inv hunion
  unfold peelRecord
  have hlen_rev : (recEdgesFlat (peelRun G k).record).length =
      ((peelRun G k).record.reverse.flatMap RemovalEntry.savedEdges).length := by
    simp only [recEdgesFlat, List.length_flatMap, List.map_reverse, List.sum_reverse]
  rw [hlen_rev, ← List.toFinset_card_of_nodup hnd]
  have hsub : ((peelRun G k).record.reverse.flatMap RemovalEntry.savedEdges).toFinset ⊆
      Finset.range G.m := by
    intro j hj
    rw [List.mem_toFinset, List.mem_flatMap] at hj
    obtain ⟨e, he, hj'⟩ := hj
    exact Finset.mem_range.mpr (hlt e he j hj')
  exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])

/-! ### Sub-procedure 1: lift `G[V']`'s coloring into `col[0..m-1]` -/

/-- Lift a coloring `c'` of `inducedSubgraph G V'` from `col'` into a zeroed array `col[0..m-1]`
using `keepEdge = keptEdgeIndices G V'`. -/
wram_def liftPeelColoring (col', keepEdge, m', col) {
  for i in 0 .. m' {
    j := mem[keepEdge + i]
    mem[col + j] := mem[col' + i]
  }
  return 0
}

/-- Specification of `liftPeelColoring`: transforms `List.replicate G.m 0` at `col` into
`(List.range G.m).map (liftColoring G V' c')` in `O(1 + (inducedSubgraph G V').m)` steps. -/
def liftPeelColoringSpec (w : ℕ) : Spec (Multigraph × Finset ℕ × (ℕ → ℕ)) where
  pre := fun (G, V', c') args => ⨆ (col' : ℕ) (keepEdge : ℕ) (col : ℕ),
    ⌜args = [col', keepEdge, (inducedSubgraph G V').m, col] ∧ 1 < 2 ^ w⌝ *
      Assn.list col' ((List.range (inducedSubgraph G V').m).map c') *
      Assn.list keepEdge (keptEdgeIndices G V') *
      Assn.list col (List.replicate G.m 0)
  post := fun (G, V', c') args r => ⨆ (col' : ℕ) (keepEdge : ℕ) (col : ℕ),
    ⌜args = [col', keepEdge, (inducedSubgraph G V').m, col] ∧ r = 0⌝ *
      Assn.list col' ((List.range (inducedSubgraph G V').m).map c') *
      Assn.list keepEdge (keptEdgeIndices G V') *
      Assn.list col ((List.range G.m).map (liftColoring G V' c'))

theorem liftPeelColoring_noRand : liftPeelColoring.NoRand := by
  simp [liftPeelColoring, forRange, forUp, Stmt.NoRand]

private def liftPref (G : Multigraph) (V' : Finset ℕ) (c' : ℕ → ℕ) (t j : ℕ) : ℕ :=
  if j ∈ (keptEdgeIndices G V').take t then c' ((keptEdgeIndices G V').idxOf j) else 0

private lemma liftPref_zero (G : Multigraph) (V' : Finset ℕ) (c' : ℕ → ℕ) (j : ℕ) :
    liftPref G V' c' 0 j = 0 := by
  simp [liftPref]

private lemma liftPref_full (G : Multigraph) (V' : Finset ℕ) (c' : ℕ → ℕ) {j : ℕ} (hj : j < G.m) :
    liftPref G V' c' (inducedSubgraph G V').m j = liftColoring G V' c' j := by
  unfold liftPref liftColoring
  rw [inducedSubgraph_m_eq_kept_length, List.take_length]
  have hiff := mem_keptEdgeIndices_iff G V' j
  by_cases hin : G.IsInside V' j
  · have hm : j ∈ keptEdgeIndices G V' := hiff.mpr ⟨hj, hin⟩
    simp [hin, hm]
  · have hm : j ∉ keptEdgeIndices G V' := fun h => hin (hiff.mp h).2
    simp [hin, hm]

private lemma liftPref_step {G : Multigraph} {V' : Finset ℕ} {c' : ℕ → ℕ} {i : ℕ}
    (hi : i < (keptEdgeIndices G V').length) :
    ((List.range G.m).map (liftPref G V' c' i)).set ((keptEdgeIndices G V')[i]'hi) (c' i) =
      (List.range G.m).map (liftPref G V' c' (i + 1)) := by
  have hnd := keptEdgeIndices_nodup G V'
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_set, List.length_map, List.length_range] at hj ⊢
  rw [List.getElem_set]
  simp only [List.getElem_map, List.getElem_range]
  unfold liftPref
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  by_cases hjeq : (keptEdgeIndices G V')[i]'hi = j
  · subst hjeq
    simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
    rw [hnd.idxOf_getElem i hi]
  · have hne : j ≠ (keptEdgeIndices G V')[i]'hi := Ne.symm hjeq
    simp only [hjeq, hne, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]

theorem liftPeelColoring_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some liftPeelColoring) :
    Meets w p f ((liftPeelColoringSpec w).withCost fun x _ =>
      25 * (inducedSubgraph x.1 x.2.1).m + 15) := by
  sep_enter ⟨G, V', c'⟩ with h1
  set m' := (inducedSubgraph G V').m
  set kept := keptEdgeIndices G V'
  set cs' := (List.range m').map c'
  have hkeptLen : kept.length = m' := (inducedSubgraph_m_eq_kept_length G V').symm
  have hcs'Len : cs'.length = m' := by simp [cs']
  let colL : ℕ → List ℕ := fun t => (List.range G.m).map (liftPref G V' c' t)
  have hcol0 : List.replicate G.m 0 = colL 0 := by
    refine List.ext_getElem (by simp [colL]) fun j hj _ => ?_
    simp [colL, liftPref_zero]
  sep_for (fun i (j0 : ℕ) =>
    ⟨[col', keepEdge, m', col, i, j0], i ≤ m', 16 * (m' - i) + 4,
      [Assn.list col' cs', Assn.list keepEdge kept, Assn.list col (colL i)]⟩) with j0
  · have hi' : i < kept.length := by omega
    have hj_lt : kept[i]'hi' < G.m :=
      ((mem_keptEdgeIndices_iff G V' _).mp (List.getElem_mem hi')).1
    have hcs_get : cs'[i]'(by omega) = c' i := by simp [cs']
    have hcolLen : (colL i).length = G.m := by simp [colL]
    sep_run
    · simp only [hcs_get, colL]
      exact liftPref_step hi'
  · sep_run
    · refine List.ext_getElem (by simp [colL]) fun j hj _ => ?_
      simp only [List.length_map, List.length_range, colL] at hj ⊢
      simp only [List.getElem_map, List.getElem_range]
      exact liftPref_full G V' c' hj

/-! ### Sub-procedure 2: restore one removal entry (`extendStep`) -/

/-- Assign colors `1, 2, …` to the saved edges in `recEdge[lo .. hi - 1]`. -/
wram_def restoreOneEntry (lo, hi, recEdge, col) {
  c := 1
  for p in lo .. hi {
    eIdx := mem[recEdge + p]
    mem[col + eIdx] := c
    c := c + 1
  }
  return 0
}

/-- Specification of `restoreOneEntry`: updates `col` from `f` to `extendStep f (record[i])` in
`O(1 + (record[i]).savedEdges.length)` steps. -/
def restoreOneEntrySpec (w : ℕ) : Spec (Multigraph × List RemovalEntry × ℕ × (ℕ → ℕ)) where
  pre := fun (G, record, i, f) args => ⨆ (recEdge : ℕ) (col : ℕ),
    ⌜args = [recSavedStart record i, recSavedStart record (i + 1), recEdge, col] ∧
      (∃ hi : i < record.length,
        (∀ j ∈ (record[i]'hi).savedEdges, j < G.m) ∧
        (record[i]'hi).savedEdges.length + 1 < 2 ^ w) ∧
      1 < 2 ^ w⌝ *
      Assn.list recEdge (recEdgesFlat record) *
      Assn.list col ((List.range G.m).map f)
  post := fun (G, record, i, f) args r => ⨆ (recEdge : ℕ) (col : ℕ),
    ⌜args = [recSavedStart record i, recSavedStart record (i + 1), recEdge, col] ∧ r = 0⌝ *
      Assn.list recEdge (recEdgesFlat record) *
      Assn.list col ((List.range G.m).map (extendStep f (record.getD i ⟨0, []⟩)))

theorem restoreOneEntry_noRand : restoreOneEntry.NoRand := by
  simp [restoreOneEntry, forRange, forUp, Stmt.NoRand]

private def extendPref (f : ℕ → ℕ) (es : List ℕ) (r : ℕ) : ℕ → ℕ :=
  (es.take r).zipIdx.foldl (fun acc p => Function.update acc p.1 (p.2 + 1)) f

private lemma extendPref_zero (f : ℕ → ℕ) (es : List ℕ) : extendPref f es 0 = f := rfl

private lemma extendPref_full (f : ℕ → ℕ) (entry : RemovalEntry) :
    extendPref f entry.savedEdges entry.savedEdges.length = extendStep f entry := by
  unfold extendPref extendStep
  rw [List.take_length]

private lemma zipIdx_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).zipIdx = l.zipIdx ++ [(a, l.length)] := by
  have h : ∀ (k : ℕ) (l : List α), (l ++ [a]).zipIdx k = l.zipIdx k ++ [(a, k + l.length)] := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append, List.zipIdx_cons, List.length_cons, ih (k + 1)]
      congr 1; simp; omega
  simpa using h 0 l

private lemma extendPref_succ (f : ℕ → ℕ) {es : List ℕ} {r : ℕ} (hr : r < es.length) :
    extendPref f es (r + 1) = Function.update (extendPref f es r) (es[r]'hr) (r + 1) := by
  unfold extendPref
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    zipIdx_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.length_take, Nat.min_eq_left hr.le]

private lemma map_range_set_update {m j v : ℕ} (g : ℕ → ℕ) :
    ((List.range m).map g).set j v = (List.range m).map (Function.update g j v) := by
  refine List.ext_getElem (by simp) fun x hx _ => ?_
  simp only [List.length_set, List.length_map, List.length_range] at hx ⊢
  rw [List.getElem_set]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hxj : j = x
  · subst hxj; simp
  · simp [hxj, Ne.symm hxj]

theorem restoreOneEntry_meets {w : ℕ} {prog : Program} {fIdx : ℕ}
    (hp : prog.procs[fIdx]? = some restoreOneEntry) :
    Meets w prog fIdx ((restoreOneEntrySpec w).withCost fun x _ =>
      30 * (x.2.1.getD x.2.2.1 ⟨0, []⟩).savedEdges.length + 25) := by
  sep_enter ⟨G, record, i, f⟩ with hInfo h1
  obtain ⟨hi, hlt_m, hlen_w⟩ := hInfo
  set lo := recSavedStart record i
  set hiOff := recSavedStart record (i + 1)
  set entry := record[i]'hi
  have hentry_eq : record.getD i ⟨0, []⟩ = entry := list_getD_eq_getElem record _ hi
  have hhi_eq : hiOff = lo + entry.savedEdges.length := recSavedStart_succ hi
  have hflat_len : (recEdgesFlat record).length = recSavedStart record record.length :=
    recEdgesFlat_length record
  have hhi_le_flat : hiOff ≤ (recEdgesFlat record).length := by
    rw [hflat_len]; exact recSavedStart_mono record (by omega)
  sep_run
  sep_for (fun p (e0 : ℕ) =>
    ⟨[lo, hiOff, recEdge, col, p - lo + 1, p, e0],
      lo ≤ p ∧ p ≤ hiOff,
      21 * (hiOff - p) + 4,
      [Assn.list recEdge (recEdgesFlat record),
       Assn.list col ((List.range G.m).map (extendPref f entry.savedEdges (p - lo)))]⟩) with e0
  · have hr_lt : p - lo < entry.savedEdges.length := by omega
    have hp_lt_flat : p < (recEdgesFlat record).length := by omega
    have hrec_get : (recEdgesFlat record)[p]'hp_lt_flat = entry.savedEdges[p - lo]'hr_lt := by
      have h := recEdgesFlat_getElem hi hr_lt (by omega)
      convert h using 2; omega
    have heIdx_lt : entry.savedEdges[p - lo]'hr_lt < G.m := hlt_m _ (List.getElem_mem hr_lt)
    have hcolLen : ((List.range G.m).map (extendPref f entry.savedEdges (p - lo))).length = G.m := by
      simp
    have hsucc : p + 1 - lo = p - lo + 1 := by omega
    have hupd := map_range_set_update (m := G.m) (j := entry.savedEdges[p - lo]'hr_lt)
      (v := p - lo + 1) (extendPref f entry.savedEdges (p - lo))
    have hstep := extendPref_succ f hr_lt
    sep_run
  · have hdiff : hiOff - lo = entry.savedEdges.length := by omega
    sep_run
    · rw [hdiff, extendPref_full, hentry_eq]
  · simp [extendPref_zero]
  · rw [hentry_eq]; omega

/-! ### Sub-procedure 3: restore the entire removal record in reverse order -/

/-- Restore all `numRem` removed vertices in reverse order, updating `col` via `restoreOneFn`. -/
wram_def restorePeelRecord (restoreOneFn : ℕ) (numRem, recOff, recEdge, col) {
  i := numRem
  while i {
    i := i - 1
    lo := mem[recOff + i]
    hi := mem[recOff + (i + 1)]
    _r := restoreOneFn(lo, hi, recEdge, col)
  }
  return 0
}

/-- Specification of `restorePeelRecord`: computes `record.reverse.foldl extendStep f` in
`O(1 + record.length + (recEdgesFlat record).length)` steps. -/
def restorePeelRecordSpec (w : ℕ) : Spec (Multigraph × List RemovalEntry × (ℕ → ℕ)) where
  pre := fun (G, record, f) args => ⨆ (recOff : ℕ) (recEdge : ℕ) (col : ℕ),
    ⌜args = [record.length, recOff, recEdge, col] ∧
      (∀ e ∈ record, (∀ j ∈ e.savedEdges, j < G.m) ∧ e.savedEdges.length + 1 < 2 ^ w) ∧
      1 < 2 ^ w⌝ *
      Assn.list recOff (recOffsets record) *
      Assn.list recEdge (recEdgesFlat record) *
      Assn.list col ((List.range G.m).map f)
  post := fun (G, record, f) args r => ⨆ (recOff : ℕ) (recEdge : ℕ) (col : ℕ),
    ⌜args = [record.length, recOff, recEdge, col] ∧ r = 0⌝ *
      Assn.list recOff (recOffsets record) *
      Assn.list recEdge (recEdgesFlat record) *
      Assn.list col ((List.range G.m).map (record.reverse.foldl extendStep f))

theorem restorePeelRecord_noRand (restoreOneFn : ℕ) :
    (restorePeelRecord restoreOneFn).NoRand := by
  simp [restorePeelRecord, Stmt.NoRand]

private lemma foldl_drop_reverse_succ {record : List RemovalEntry} {i : ℕ} (hi : i < record.length)
    (f : ℕ → ℕ) :
    (record.drop i).reverse.foldl extendStep f =
      extendStep ((record.drop (i + 1)).reverse.foldl extendStep f) (record.getD i ⟨0, []⟩) := by
  rw [List.drop_eq_getElem_cons hi, List.reverse_cons, List.foldl_append, List.foldl_cons,
    List.foldl_nil, list_getD_eq_getElem _ _ hi]

theorem restorePeelRecord_meets {w : ℕ} {p : Program} {fIdx restoreOneFn : ℕ}
    (hp : p.procs[fIdx]? = some (restorePeelRecord restoreOneFn))
    (hOne : Meets w p restoreOneFn ((restoreOneEntrySpec w).withCost fun x _ =>
      30 * (x.2.1.getD x.2.2.1 ⟨0, []⟩).savedEdges.length + 25)) :
    Meets w p fIdx ((restorePeelRecordSpec w).withCost fun x _ =>
      60 * x.2.1.length + 30 * (recEdgesFlat x.2.1).length + 20) := by
  sep_enter ⟨G, record, f⟩ with hall h1
  have hoff_len : (recOffsets record).length = record.length + 1 := recOffsets_length record
  have hflat_len : (recEdgesFlat record).length = recSavedStart record record.length :=
    recEdgesFlat_length record
  sep_run
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[record.length, recOff, recEdge, col, st.1, st.2.1, st.2.2.1, st.2.2.2],
      st.1 ≤ record.length,
      60 * st.1 + 30 * recSavedStart record st.1 + 10,
      [Assn.list recOff (recOffsets record),
       Assn.list recEdge (recEdgesFlat record),
       Assn.list col ((List.range G.m).map ((record.drop st.1).reverse.foldl extendStep f))]⟩)
    (fun st => st.1) from (record.length, 0, 0, 0) with ⟨i, lo0, hi0, r0⟩
  · have hi_lt : i - 1 < record.length := by omega
    have hsucc_i : i - 1 + 1 = i := by omega
    have hlo_get : (recOffsets record)[i - 1]'(by omega) = recSavedStart record (i - 1) := by
      simp [recOffsets]
    have hhi_get : (recOffsets record)[i - 1 + 1]'(by omega) = recSavedStart record i := by
      simp [recOffsets, hsucc_i]
    have hinfo : ∃ h : i - 1 < record.length,
        (∀ j ∈ (record[i - 1]'h).savedEdges, j < G.m) ∧
        (record[i - 1]'h).savedEdges.length + 1 < 2 ^ w :=
      ⟨hi_lt, hall _ (List.getElem_mem hi_lt)⟩
    have hstart_step : recSavedStart record i =
        recSavedStart record (i - 1) + (record.getD (i - 1) ⟨0, []⟩).savedEdges.length := by
      have hs := recSavedStart_succ hi_lt
      rw [hsucc_i] at hs
      rw [list_getD_eq_getElem _ _ hi_lt]
      exact hs
    have hfold_step := foldl_drop_reverse_succ hi_lt f
    sep_step; sep_step; sep_step
    have hlo_eq : lo = recSavedStart record (i - 1) := by subst_vars; exact hlo_get
    have hhi_eq : hi = recSavedStart record (i - 1 + 1) := by
      subst_vars; rw [hhi_get, hsucc_i]
    sep_step from (G, record, i - 1, (record.drop i).reverse.foldl extendStep f)
  · sep_run

/-! ### Composed procedure: `extendPeelColoring` (Lemma 6.1(2b)) -/

/-- **Lemma 6.1(2b)**: extend a complete `k`-coloring of `peeledGraph G k` (stored at `col'`) to a
complete `k`-coloring of `G` (written into the zeroed array `col[0..G.m-1]`), using `keepEdge` and
the removal record `(numRem, recOff, recEdge)`. -/
wram_def extendPeelColoring (liftFn restoreFn : ℕ) (col', keepEdge, m', numRem, recOff, recEdge, col) {
  _r1 := liftFn(col', keepEdge, m', col)
  _r2 := restoreFn(numRem, recOff, recEdge, col)
  return 0
}

/-- Specification of `extendPeelColoring` (Lemma 6.1(2b)): given any complete `k`-coloring `c'` of
`peeledGraph G k`, writes `(List.range G.m).map (extendColoring G (peeledVerts G k) (peelRecord G k) c')`
into `col`, which is a complete `k`-coloring of `G`. -/
def extendPeelColoringSpec (w : ℕ) : Spec (Multigraph × ℕ × (ℕ → ℕ)) where
  pre := fun (G, k, c') args => ⨆ (col' : ℕ) (keepEdge : ℕ) (recOff : ℕ) (recEdge : ℕ) (col : ℕ),
    ⌜args = [col', keepEdge, (peeledGraph G k).m, (peelRecord G k).length, recOff, recEdge, col] ∧
      G.IsValid ∧ (peeledGraph G k).IsColoring k c' ∧
      G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list col' ((List.range (peeledGraph G k).m).map c') *
      Assn.list keepEdge (keptEdgeIndices G (peeledVerts G k)) *
      Assn.list recOff (recOffsets (peelRecord G k)) *
      Assn.list recEdge (recEdgesFlat (peelRecord G k)) *
      Assn.list col (List.replicate G.m 0)
  post := fun (G, k, c') args r => ⨆ (col' : ℕ) (keepEdge : ℕ) (recOff : ℕ) (recEdge : ℕ) (col : ℕ),
    let c := extendColoring G (peeledVerts G k) (peelRecord G k) c'
    ⌜args = [col', keepEdge, (peeledGraph G k).m, (peelRecord G k).length, recOff, recEdge, col] ∧
      r = 0 ∧ G.IsColoring k c⌝ *
      Assn.list col' ((List.range (peeledGraph G k).m).map c') *
      Assn.list keepEdge (keptEdgeIndices G (peeledVerts G k)) *
      Assn.list recOff (recOffsets (peelRecord G k)) *
      Assn.list recEdge (recEdgesFlat (peelRecord G k)) *
      Assn.list col ((List.range G.m).map c)

theorem extendPeelColoring_noRand (liftFn restoreFn : ℕ) :
    (extendPeelColoring liftFn restoreFn).NoRand := by
  simp [extendPeelColoring, Stmt.NoRand]

/-- **Lemma 6.1(2b)** (`extendPeelColoring`): exact cost `60 * G.n + 55 * G.m + 60`. -/
theorem extendPeelColoring_meets {w : ℕ} {p : Program} {fIdx liftFn restoreFn : ℕ}
    (hp : p.procs[fIdx]? = some (extendPeelColoring liftFn restoreFn))
    (hLift : Meets w p liftFn ((liftPeelColoringSpec w).withCost fun x _ =>
      25 * (inducedSubgraph x.1 x.2.1).m + 15))
    (hRest : Meets w p restoreFn ((restorePeelRecordSpec w).withCost fun x _ =>
      60 * x.2.1.length + 30 * (recEdgesFlat x.2.1).length + 20)) :
    Meets w p fIdx ((extendPeelColoringSpec w).withCost fun x _ =>
      60 * x.1.n + 55 * x.1.m + 60) := by
  sep_enter ⟨G, k, c'⟩ with hG hc' hm1 h1
  have hcol : G.IsColoring k (extendColoring G (peeledVerts G k) (peelRecord G k) c') :=
    lemma_6_1_part2b hG hc'
  have hrec_len : (peelRecord G k).length ≤ G.n := peelRecord_length_le hG k
  have hsaved_tot : (recEdgesFlat (peelRecord G k)).length ≤ G.m := peelRecord_saved_total_le hG k
  have hm'_le : (peeledGraph G k).m ≤ G.m := inducedSubgraph_m_le G (peeledVerts G k)
  have hall : ∀ e ∈ peelRecord G k,
      (∀ j ∈ e.savedEdges, j < G.m) ∧ e.savedEdges.length + 1 < 2 ^ w := by
    intro e he
    refine ⟨peelRecord_edges_lt_m hG k e he, ?_⟩
    have hle : e.savedEdges.length ≤ (recEdgesFlat (peelRecord G k)).length := by
      unfold recEdgesFlat
      exact (List.sublist_flatten_of_mem (List.mem_map_of_mem he)).length_le
    omega
  sep_step from (G, peeledVerts G k, c')
  sep_step from (G, peelRecord G k, liftColoring G (peeledVerts G k) c')
  sep_run

/-! ### Module -/

/-- Module containing the Lemma 6.1(2b) coloring-extension procedures. -/
def peelExtendMod : Module String := ⟨[
  ("liftPeelColoring", fun _ => liftPeelColoring),
  ("restoreOneEntry", fun _ => restoreOneEntry),
  ("restorePeelRecord", fun idx => restorePeelRecord (idx "restoreOneEntry")),
  ("extendPeelColoring", fun idx =>
    extendPeelColoring (idx "liftPeelColoring") (idx "restorePeelRecord"))
]⟩

theorem peelExtendMod_noRand : peelExtendMod.NoRand := by
  unfold peelExtendMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact fun _ => liftPeelColoring_noRand
  · exact fun _ => restoreOneEntry_noRand
  · exact fun _ => restorePeelRecord_noRand _
  · exact fun _ => extendPeelColoring_noRand _ _

end Arboricity.Full
