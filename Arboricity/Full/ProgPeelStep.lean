module

public import Arboricity.Full.ProgIncidence
public import Arboricity.Full.ProgPeelExtend
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.ListFacts

/-!
# Lemma 6.1(2): queue initialization, vertex scan, and induced-subgraph extraction

This file implements the three single-loop building blocks of the `O(n + m)` small-degree removal
procedure (**Lemma 6.1(2)**, Section 6.1), directly computing
the definitions of `Arboricity/Full/Peel.lean`:

* `initPeelQueue (deg, n, k, rem, qBuf)`: marks all `n` vertices remaining (`1`) and enqueues all
  vertices of degree at most `k` in input order, computing `(peelInit G k).queue`, in `O(1 + n)`
  steps.
* `peelScanVertex (v, k, off, adjEdge, adjNbr, rem, deg, qBuf, recEdge, stPtr)`: scans the
  incident edges of a popped vertex `v` in input order, saving those to remaining vertices,
  decrementing neighbors' degrees, and enqueuing neighbors whose degree drops to `k`, computing one
  `peelStep G k st` transition in `O(1 + G.degree v)` steps.
* `extractInduced (e, m, rem, eOut, keepOut)`: scans the edges of `G` and writes
  `edgeCells (inducedSubgraph G V').edges` and `keptEdgeIndices G V'` for the remaining vertex set
  `V'`, returning `(inducedSubgraph G V').m`, in `O(1 + m)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Multigraph

namespace Arboricity.Full

/-! ### Shared helpers on `PeelState` and `PeelInv` -/

private lemma block_eq_iSup_ps (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

private lemma peelInv_bounds {G : Multigraph} {k : ℕ} {st : PeelState}
    (hinv : PeelInv G k st) :
    st.record.length + st.remaining.card = G.n ∧
    st.record.length + st.queue.length ≤ G.n ∧
    (recEdgesFlat st.record).length ≤ G.m := by
  have hunion : st.remaining ∪ (st.record.reverse.map RemovalEntry.vertex).toFinset =
      Finset.range G.n := by
    rw [List.map_reverse, List.toFinset_reverse]; exact hinv.union_eq
  have hrec := hinv.record_inv
  have haux : ∀ (present : Finset ℕ) (L : List RemovalEntry),
      ExtendRecordInv G k present L →
      present ∪ (L.map RemovalEntry.vertex).toFinset = Finset.range G.n →
      L.length + present.card = G.n ∧
      (∀ e ∈ L, ∀ j ∈ e.savedEdges, j < G.m) ∧
      (L.flatMap RemovalEntry.savedEdges).Nodup ∧
      ∀ j ∈ L.flatMap RemovalEntry.savedEdges, ¬ G.IsInside present j := by
    intro present L hL hU
    induction L generalizing present with
    | nil =>
      simp only [List.length_nil, zero_add, List.map_nil, List.toFinset_nil, Finset.union_empty,
        List.not_mem_nil, false_implies, implies_true, List.flatMap_nil, List.nodup_nil,
        and_true] at hU ⊢
      rw [hU, Finset.card_range]
    | cons entry rest ih =>
      obtain ⟨hv_not, hnd, _, hsaved, hrest⟩ := hL
      have hU' : insert entry.vertex present ∪ (rest.map RemovalEntry.vertex).toFinset =
          Finset.range G.n := by rw [← hU]; ext x; simp
      have ⟨hlen, hlt, hnd_rest, hnot_in⟩ := ih (insert entry.vertex present) hrest hU'
      have hcard_ins := Finset.card_insert_of_notMem hv_not
      have hsaved_not : ∀ j ∈ entry.savedEdges, ¬ G.IsInside present j := by
        intro j hj hin
        have hmv := ((hsaved j).mp hj).2.1
        obtain ⟨e, he, h1, h2⟩ := isInside_iff.mp hin
        obtain ⟨e', he', hv1 | hv2⟩ := isMeeting_iff.mp hmv
        · rw [he] at he'; cases he'
          exact hv_not (Finset.mem_singleton.mp hv1 ▸ h1)
        · rw [he] at he'; cases he'
          exact hv_not (Finset.mem_singleton.mp hv2 ▸ h2)
      have hdisj : ∀ j ∈ entry.savedEdges, j ∉ rest.flatMap RemovalEntry.savedEdges :=
        fun j hj hmem => hnot_in j hmem ((hsaved j).mp hj).2.2
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro e he j hj
        rcases List.mem_cons.mp he with rfl | hr
        · exact ((hsaved j).mp hj).1
        · exact hlt e hr j hj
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
  have ⟨hlen, hlt, hnd, _⟩ := haux st.remaining st.record.reverse hrec hunion
  rw [List.length_reverse] at hlen
  have hq_le : st.queue.length ≤ st.remaining.card := by
    rw [← List.toFinset_card_of_nodup hinv.queue_nodup]
    exact Finset.card_le_card fun x hx => hinv.queue_mem_rem x (List.mem_toFinset.mp hx)
  have hflat_le : (recEdgesFlat st.record).length ≤ G.m := by
    have hrev : (recEdgesFlat st.record).length =
        (st.record.reverse.flatMap RemovalEntry.savedEdges).length := by
      simp only [recEdgesFlat, List.length_flatMap, List.map_reverse, List.sum_reverse]
    rw [hrev, ← List.toFinset_card_of_nodup hnd]
    have hsub : (st.record.reverse.flatMap RemovalEntry.savedEdges).toFinset ⊆ Finset.range G.m := by
      intro j hj
      rw [List.mem_toFinset, List.mem_flatMap] at hj
      obtain ⟨e, he, hj'⟩ := hj
      exact Finset.mem_range.mpr (hlt e he j hj')
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  exact ⟨hlen, by omega, hflat_le⟩

/-! ### Sub-procedure 1: initialize remaining flags and initial queue -/

/-- Set `rem[0..n-1]` to `1` and enqueue all vertices `v < n` with `deg[v] ≤ k` into `qBuf`,
returning the initial queue length. -/
wram_def initPeelQueue (deg, n, k, rem, qBuf) {
  tl := 0
  k1 := k + 1
  for v in 0 .. n {
    mem[rem + v] := 1
    if mem[deg + v] < k1 {
      mem[qBuf + tl] := v
      tl := tl + 1
    } else {
      skip
    }
  }
  return tl
}

/-- Specification of `initPeelQueue`: populates `rem = List.replicate G.n 1` and writes
`(peelInit G k).queue` into the prefix of `qBuf`, returning `(peelInit G k).queue.length` in
`O(1 + G.n)` steps. -/
def initPeelQueueSpec (w : ℕ) : Spec (Multigraph × ℕ) where
  pre := fun (G, k) args => ⨆ (deg : ℕ) (rem : ℕ) (qBuf : ℕ),
    ⌜args = [deg, G.n, k, rem, qBuf] ∧ k + 1 < 2 ^ w ∧ G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.block rem G.n * Assn.block qBuf G.n
  post := fun (G, k) args tl => ⨆ (deg : ℕ) (rem : ℕ) (qBuf : ℕ) (qArr : List ℕ),
    ⌜args = [deg, G.n, k, rem, qBuf] ∧
      tl = (peelInit G k).queue.length ∧ qArr.length = G.n ∧
      qArr.take tl = (peelInit G k).queue⌝ *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.list rem (List.replicate G.n 1) * Assn.list qBuf qArr

theorem initPeelQueue_noRand : initPeelQueue.NoRand := by
  simp [initPeelQueue, forRange, forUp, Stmt.NoRand]

private def initQPref (G : Multigraph) (k i : ℕ) : List ℕ :=
  (List.range i).filter fun v => decide (G.degree v ≤ k)

private lemma initQPref_succ (G : Multigraph) (k i : ℕ) :
    initQPref G k (i + 1) =
      if G.degree i ≤ k then initQPref G k i ++ [i] else initQPref G k i := by
  unfold initQPref
  rw [List.range_succ, List.filter_append]
  by_cases h : G.degree i ≤ k <;> simp [h]

private lemma initQPref_length_le (G : Multigraph) (k i : ℕ) :
    (initQPref G k i).length ≤ i := by
  unfold initQPref
  exact le_trans (List.length_filter_le _ _) (by simp)

private lemma take_set_append {xs : List ℕ} {pref : List ℕ} {x : ℕ}
    (hxs : pref.length < xs.length) (htake : xs.take pref.length = pref) :
    (xs.set pref.length x).take (pref.length + 1) = pref ++ [x] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_set_self,
    Option.toList_some, List.take_set_of_le (le_refl _), htake]

theorem initPeelQueue_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initPeelQueue) :
    Meets w p f ((initPeelQueueSpec w).withCost fun x _ => 45 * x.1.n + 30) := by
  sep_enter ⟨G, k⟩ with hk1 hn h1
  sep_apply block_eq_iSup_ps rem G.n
  sep_apply block_eq_iSup_ps qBuf G.n
  set degs := (List.range G.n).map G.degree
  have hdegsLen : degs.length = G.n := by simp [degs]
  sep_run
  sep_for (fun v (qArr : List ℕ) =>
    ⟨[deg, G.n, k, rem, qBuf, (initQPref G k v).length, k + 1, v],
      v ≤ G.n ∧ qArr.length = G.n ∧ qArr.take (initQPref G k v).length = initQPref G k v,
      36 * (G.n - v) + 4,
      [Assn.list deg degs,
       Assn.list rem (List.replicate v 1 ++ ys.drop v),
       Assn.list qBuf qArr]⟩) with qArr
  · have hdeg_get : degs[v]'(by omega) = G.degree v := by simp [degs]
    have hq_le : (initQPref G k v).length ≤ v := initQPref_length_le G k v
    have hrem_step : (List.replicate v 1 ++ ys.drop v).set v 1 =
        List.replicate (v + 1) 1 ++ ys.drop (v + 1) := by
      have h1 : ((List.replicate G.n 1).take v ++ ys.drop v).set v 1 =
          (List.replicate G.n 1).take (v + 1) ++ ys.drop (v + 1) :=
        set_take_append_drop (P := List.replicate G.n 1) (Y := ys) (i := v)
          (by simp; omega) (by simp [h]) (by simp)
      simpa only [List.take_replicate, Nat.min_eq_left hhi.le,
        Nat.min_eq_left (Nat.succ_le_of_lt hhi)] using h1
    sep_step
    by_cases hd : G.degree v ≤ k
    · have hcond_lt : degs[v]'(by omega) < k + 1 := by omega
      have hpref_succ : initQPref G k (v + 1) = initQPref G k v ++ [v] := by
        rw [initQPref_succ]; simp only [hd, ↓reduceIte]
      have hpref_len : (initQPref G k (v + 1)).length = (initQPref G k v).length + 1 := by
        rw [hpref_succ, List.length_append, List.length_singleton]
      have htake_next : (qArr.set (initQPref G k v).length v).take (initQPref G k (v + 1)).length =
          initQPref G k (v + 1) := by
        rw [hpref_len, hpref_succ]
        exact take_set_append (by omega) hinv_2
      sep_step
      · sep_run
    · have hcond_ge : ¬ degs[v]'(by omega) < k + 1 := by omega
      have hpref_eq : initQPref G k (v + 1) = initQPref G k v := by
        rw [initQPref_succ]; simp only [hd, ↓reduceIte]
      sep_step
      · sep_run
  · sep_run

/-! ### Sub-procedure 2: scan incident edges of one popped vertex -/

/-- Scan all incident edges of vertex `v` (from `off[v]` to `off[v + 1] - 1`): for each edge to a
vertex `u` still marked remaining (`rem[u] = 1`), save the edge into `recEdge[ts]`, decrement
`deg[u]`, and enqueue `u` at `qBuf[tl]` if its degree drops to `k`. Reads and updates `[tl, ts]`
at `stPtr, stPtr + 1`. -/
wram_def peelScanVertex (v, k, off, adjEdge, adjNbr, rem, deg, qBuf, recEdge, stPtr) {
  lo := mem[off + v]
  hi := mem[off + (v + 1)]
  tl := mem[stPtr]
  ts := mem[stPtr + 1]
  for p in lo .. hi {
    eIdx := mem[adjEdge + p]
    u := mem[adjNbr + p]
    if mem[rem + u] == 1 {
      mem[recEdge + ts] := eIdx
      ts := ts + 1
      d := mem[deg + u] - 1
      mem[deg + u] := d
      if d == k {
        mem[qBuf + tl] := u
        tl := tl + 1
      } else {
        skip
      }
    } else {
      skip
    }
  }
  mem[stPtr] := tl
  mem[stPtr + 1] := ts
  return 0
}

/-- Specification of `peelScanVertex`: executes the edge scan of one `peelStep G k st` transition
when `st.queue = v :: rest` and `rem` has already been updated to `st.remaining.erase v`, in
`O(1 + G.degree v)` steps. -/
def peelScanVertexSpec (w : ℕ) : Spec (Multigraph × ℕ × PeelState × ℕ × List ℕ) where
  pre := fun (G, k, st, v, rest) args =>
    ⨆ (off : ℕ) (adjEdge : ℕ) (adjNbr : ℕ) (rem : ℕ) (deg : ℕ) (qBuf : ℕ) (recEdge : ℕ)
      (stPtr : ℕ) (qArr : List ℕ) (eArr : List ℕ),
    ⌜args = [v, k, off, adjEdge, adjNbr, rem, deg, qBuf, recEdge, stPtr] ∧
      G.IsValid ∧ PeelInv G k st ∧ st.queue = v :: rest ∧
      qArr.length = G.n ∧ qArr.take (st.record.length + st.queue.length) =
        st.record.map RemovalEntry.vertex ++ st.queue ∧
      eArr.length = G.m ∧ eArr.take (recEdgesFlat st.record).length = recEdgesFlat st.record ∧
      G.n < 2 ^ w ∧ G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ st.remaining.erase v then 1 else 0) *
      Assn.list deg ((List.range G.n).map st.curDeg) *
      Assn.list qBuf qArr * Assn.list recEdge eArr *
      (stPtr ↦ st.record.length + st.queue.length) *
      (stPtr + 1 ↦ (recEdgesFlat st.record).length)
  post := fun (G, k, st, v, _) args r =>
    let st' := peelStep G k st
    ⨆ (off : ℕ) (adjEdge : ℕ) (adjNbr : ℕ) (rem : ℕ) (deg : ℕ) (qBuf : ℕ) (recEdge : ℕ)
      (stPtr : ℕ) (qArr' : List ℕ) (eArr' : List ℕ),
    ⌜args = [v, k, off, adjEdge, adjNbr, rem, deg, qBuf, recEdge, stPtr] ∧ r = 0 ∧
      qArr'.length = G.n ∧ qArr'.take (st'.record.length + st'.queue.length) =
        st'.record.map RemovalEntry.vertex ++ st'.queue ∧
      eArr'.length = G.m ∧ eArr'.take (recEdgesFlat st'.record).length = recEdgesFlat st'.record⌝ *
      Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ st'.remaining then 1 else 0) *
      Assn.list deg ((List.range G.n).map st'.curDeg) *
      Assn.list qBuf qArr' * Assn.list recEdge eArr' *
      (stPtr ↦ st'.record.length + st'.queue.length) *
      (stPtr + 1 ↦ (recEdgesFlat st'.record).length)

theorem peelScanVertex_noRand : peelScanVertex.NoRand := by
  simp [peelScanVertex, forRange, forUp, Stmt.NoRand]

private def scanSavedPref (G : Multigraph) (rem' : Finset ℕ) (v r : ℕ) : List ℕ :=
  ((incEdges G v).take r).filter fun j => decide (otherEndpoint G v j ∈ rem')

private lemma otherEndpoint_mem_erase_iff {G : Multigraph} (hG : G.IsValid) {rem : Finset ℕ}
    {v j : ℕ} (hv : v ∈ rem) (hm : G.IsMeeting {v} j) :
    otherEndpoint G v j ∈ rem.erase v ↔ G.IsInside rem j := by
  obtain ⟨e, he, hend⟩ := isMeeting_iff.mp hm
  have hvalid := hG e (List.mem_of_getElem? he)
  simp only [Finset.mem_singleton] at hend
  unfold otherEndpoint
  rw [he, Finset.mem_erase, isInside_iff]
  rcases hend with h1 | h2
  · simp only [h1, ↓reduceIte]
    have hne : e.2 ≠ v := by rw [← h1]; exact hvalid.2.2.symm
    exact ⟨fun ⟨_, h2⟩ => ⟨e, he, h1 ▸ hv, h2⟩, fun ⟨e', he', _, h2⟩ => by
      rw [he] at he'; cases he'; exact ⟨hne, h2⟩⟩
  · have hne : e.1 ≠ v := by rw [← h2]; exact hvalid.2.2
    simp only [hne, ↓reduceIte]
    exact ⟨fun ⟨_, h1⟩ => ⟨e, he, h1, h2 ▸ hv⟩, fun ⟨e', he', h1, _⟩ => by
      rw [he] at he'; cases he'; exact ⟨hne, h1⟩⟩

private lemma scanSavedPref_full {G : Multigraph} (hG : G.IsValid) {rem : Finset ℕ} {v : ℕ}
    (hv : v ∈ rem) :
    scanSavedPref G (rem.erase v) v (G.degree v) =
      (List.range G.m).filter fun j => decide (G.IsMeeting {v} j ∧ G.IsInside rem j) := by
  unfold scanSavedPref
  rw [← incEdges_length G v, List.take_length]
  unfold incEdges
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases hm : G.IsMeeting {v} j
  · simp [hm, otherEndpoint_mem_erase_iff hG hv hm]
  · simp [hm]

private lemma scanSavedPref_succ {G : Multigraph} {rem' : Finset ℕ} {v r : ℕ}
    (hr : r < (incEdges G v).length) :
    scanSavedPref G rem' v (r + 1) =
      if otherEndpoint G v ((incEdges G v)[r]'hr) ∈ rem' then
        scanSavedPref G rem' v r ++ [(incEdges G v)[r]'hr]
      else scanSavedPref G rem' v r := by
  unfold scanSavedPref
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.filter_append]
  by_cases h : otherEndpoint G v ((incEdges G v)[r]'hr) ∈ rem' <;> simp [h]

private lemma scanSavedPref_prefix_full {G : Multigraph} {rem' : Finset ℕ} {v r : ℕ} :
    ∃ suf, scanSavedPref G rem' v (G.degree v) = scanSavedPref G rem' v r ++ suf := by
  unfold scanSavedPref
  have hlen : (incEdges G v).length = G.degree v := incEdges_length G v
  have hsplit : (incEdges G v).take (G.degree v) =
      (incEdges G v).take r ++ (incEdges G v).drop r := by
    rw [← hlen, List.take_length, List.take_append_drop]
  rw [hsplit, List.filter_append]
  exact ⟨_, rfl⟩

private lemma peelProcessEdge_foldl_prefix (G : Multigraph) (k v : ℕ) (L : List ℕ)
    (deg : ℕ → ℕ) (q : List ℕ) :
    ∃ suf, (L.foldl (peelProcessEdge G k v) (deg, q)).2 = q ++ suf := by
  induction L generalizing deg q with
  | nil => exact ⟨[], by simp⟩
  | cons a t ih =>
    simp only [List.foldl_cons, peelProcessEdge]
    by_cases h : deg (otherEndpoint G v a) - 1 = k
    · simp only [h, ↓reduceIte]
      obtain ⟨suf, hsuf⟩ := ih (Function.update deg (otherEndpoint G v a) k)
        (q ++ [otherEndpoint G v a])
      exact ⟨otherEndpoint G v a :: suf, by simpa [List.append_assoc] using hsuf⟩
    · simp only [h, ↓reduceIte]
      exact ih (Function.update deg (otherEndpoint G v a) (deg (otherEndpoint G v a) - 1)) q

private lemma peelProcessEdge_foldl_deg (G : Multigraph) (k v : ℕ) (L : List ℕ)
    (deg : ℕ → ℕ) (q : List ℕ) (u : ℕ) :
    (L.foldl (peelProcessEdge G k v) (deg, q)).1 u =
      deg u - L.countP (fun j => decide (otherEndpoint G v j = u)) := by
  induction L generalizing deg q with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, peelProcessEdge, List.countP_cons]
    rw [ih]
    by_cases hu : otherEndpoint G v a = u
    · subst hu; simp only [Function.update_self, decide_true, ↓reduceIte]; omega
    · simp only [Function.update_of_ne (Ne.symm hu), decide_eq_true_eq, hu, ↓reduceIte,
        Nat.add_zero]

private lemma saved_countP_le_curDeg {G : Multigraph} (hG : G.IsValid) {k v : ℕ}
    {st : PeelState} (hinv : PeelInv G k st) (hv : v ∈ st.remaining)
    {u : ℕ} (hu : u ∈ st.remaining.erase v) :
    (scanSavedPref G (st.remaining.erase v) v (G.degree v)).countP
        (fun j => decide (otherEndpoint G v j = u)) ≤ st.curDeg u := by
  have hu_rem : u ∈ st.remaining := Finset.mem_of_mem_erase hu
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  rw [hinv.curDeg_eq u hu_rem, inducedSubgraph_degree_eq, scanSavedPref_full hG hv]
  have hnd : ((List.range G.m).filter fun j =>
      decide (G.IsMeeting {v} j ∧ G.IsInside st.remaining j)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hnd)]
  refine Finset.card_le_card fun j hj => ?_
  rw [List.mem_toFinset, List.mem_filter, List.mem_filter, List.mem_range] at hj
  obtain ⟨⟨hjlt, hmv_in⟩, hoth⟩ := hj
  have ⟨hmv, hin⟩ := of_decide_eq_true hmv_in
  have hoth_eq : otherEndpoint G v j = u := of_decide_eq_true hoth
  have hmu : G.IsMeeting {u} j := by
    obtain ⟨e, he, hend⟩ := isMeeting_iff.mp hmv
    unfold otherEndpoint at hoth_eq
    rw [he] at hoth_eq
    rw [isMeeting_iff]
    simp only [Finset.mem_singleton] at hend ⊢
    rcases hend with h1 | h2
    · simp only [h1, ↓reduceIte] at hoth_eq
      exact ⟨e, he, Or.inr hoth_eq⟩
    · have hne : e.1 ≠ v := by
        rw [← h2]; exact (hG e (List.mem_of_getElem? he)).2.2
      simp only [hne, ↓reduceIte] at hoth_eq
      exact ⟨e, he, Or.inl hoth_eq⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hmu, hin⟩

private lemma otherEndpoint_lt_n {G : Multigraph} (hG : G.IsValid) {v j : ℕ} (hj : j < G.m) :
    otherEndpoint G v j < G.n := by
  unfold otherEndpoint
  rw [List.getElem?_eq_getElem hj]
  have ⟨h1, h2, _⟩ := hG _ (List.getElem_mem hj)
  dsimp only
  split_ifs <;> assumption

private lemma map_range_set_update' {n j v : ℕ} (g : ℕ → ℕ) :
    ((List.range n).map g).set j v = (List.range n).map (Function.update g j v) := by
  refine List.ext_getElem (by simp) fun x hx _ => ?_
  simp only [List.length_set, List.length_map, List.length_range] at hx ⊢
  rw [List.getElem_set]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hxj : j = x
  · subst hxj; simp
  · simp [hxj, Ne.symm hxj]

private def ScanInv (G : Multigraph) (k : ℕ) (st : PeelState) (v : ℕ) (rest : List ℕ)
    (lo hi p : ℕ) (qArr eArr : List ℕ) : Prop :=
  let saved := scanSavedPref G (st.remaining.erase v) v (p - lo)
  let res := saved.foldl (peelProcessEdge G k v) (st.curDeg, rest)
  lo ≤ p ∧ p ≤ hi ∧
  qArr.length = G.n ∧
  qArr.take (st.record.length + 1 + res.2.length) =
    st.record.map RemovalEntry.vertex ++ [v] ++ res.2 ∧
  eArr.length = G.m ∧
  eArr.take ((recEdgesFlat st.record).length + saved.length) = recEdgesFlat st.record ++ saved

theorem peelScanVertex_meets {w : ℕ} {prog : Program} {fIdx : ℕ}
    (hp : prog.procs[fIdx]? = some peelScanVertex) :
    Meets w prog fIdx ((peelScanVertexSpec w).withCost fun x _ =>
      95 * x.1.degree x.2.2.2.1 + 65) := by
  sep_enter ⟨G, k, st, v, rest⟩ with hG hinv hq hqLen hqTake heLen heTake hn hm h1
  have hv_rem : v ∈ st.remaining := hinv.queue_mem_rem v (by rw [hq]; simp)
  have hv_lt : v < G.n := Finset.mem_range.mp (hinv.rem_sub hv_rem)
  have hst'_inv : PeelInv G k (peelStep G k st) := peelStep_inv hG hinv
  have ⟨_, hst'_q_le, hst'_e_le⟩ := peelInv_bounds hst'_inv
  have hst'_eq : peelStep G k st =
      let saved := scanSavedPref G (st.remaining.erase v) v (G.degree v)
      let res := saved.foldl (peelProcessEdge G k v) (st.curDeg, rest)
      { remaining := st.remaining.erase v
        queue := res.2
        curDeg := res.1
        record := st.record ++ [⟨v, saved⟩] } := by
    unfold peelStep
    rw [hq, scanSavedPref_full hG hv_rem]
  set lo := incStart G v
  set hi := incStart G (v + 1)
  have hhi_eq : hi = lo + G.degree v := incStart_succ G v
  have hoff_len : (incOffsets G).length = G.n + 1 := incOffsets_length G
  have hlo_get : (incOffsets G)[v]'(by omega) = lo := by simp [incOffsets, lo]
  have hhi_get : (incOffsets G)[v + 1]'(by omega) = hi := by simp [incOffsets, hi]
  have hae_len : (incEdgeFlat G).length = 2 * G.m := incEdgeFlat_length hG
  have han_len : (incNbrFlat G).length = 2 * G.m := incNbrFlat_length hG
  have hhi_le_2m : hi ≤ 2 * G.m := by
    rw [← incStart_n hG]; exact incStart_mono G (by omega)
  set remArr := (List.range G.n).map fun x => if x ∈ st.remaining.erase v then 1 else 0
  have hremLen : remArr.length = G.n := by simp [remArr]
  sep_step; sep_step; sep_step; sep_step
  have hlo_r : lo_1 = lo := by subst_vars; exact hlo_get
  have hhi_r : hi_1 = hi := by subst_vars; exact hhi_get
  subst hlo_r; subst hhi_r; subst htl; subst hts
  sep_for (fun p (lSt : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    let saved := scanSavedPref G (st.remaining.erase v) v (p - lo)
    let res := saved.foldl (peelProcessEdge G k v) (st.curDeg, rest)
    ⟨[v, k, off, adjEdge, adjNbr, rem, deg, qBuf, recEdge, stPtr,
      lo, hi, st.record.length + 1 + res.2.length, (recEdgesFlat st.record).length + saved.length,
      p, lSt.2.2.1, lSt.2.2.2.1, lSt.2.2.2.2],
      ScanInv G k st v rest lo hi p lSt.1 lSt.2.1,
      86 * (hi - p) + 20,
      [Assn.list off (incOffsets G), Assn.list adjEdge (incEdgeFlat G),
       Assn.list adjNbr (incNbrFlat G), Assn.list rem remArr,
       Assn.list deg ((List.range G.n).map res.1),
       Assn.list qBuf lSt.1, Assn.list recEdge lSt.2.1,
       stPtr ↦ st.record.length + st.queue.length,
       stPtr + 1 ↦ (recEdgesFlat st.record).length]⟩) with ⟨qCur, eCur, eIdx0, u0, d0⟩
  · obtain ⟨hlo_p, hp_hi, hqCurLen, hqCurTake, heCurLen, heCurTake⟩ := hinv_1
    have hr_deg : p - lo < G.degree v := by omega
    have hr_inc : p - lo < (incEdges G v).length := by rw [incEdges_length]; exact hr_deg
    have hp_lt_2m : p < 2 * G.m := by omega
    have heIdx_get : (incEdgeFlat G)[p]'(by omega) = (incEdges G v)[p - lo]'hr_inc := by
      have h := incEdgeFlat_getElem hv_lt hr_deg (by omega)
      convert h using 2; omega
    have hu_get : (incNbrFlat G)[p]'(by omega) =
        otherEndpoint G v ((incEdges G v)[p - lo]'hr_inc) := by
      have h := incNbrFlat_getElem hv_lt hr_deg (by omega)
      have h2 : (incNbrs G v)[p - lo]'(by rw [incNbrs_length]; exact hr_deg) =
          otherEndpoint G v ((incEdges G v)[p - lo]'hr_inc) := by simp [incNbrs]
      rw [← h2]; convert h using 2; omega
    let eIdxV := (incEdges G v)[p - lo]'hr_inc
    let uV := otherEndpoint G v eIdxV
    have heIdx_lt_m : eIdxV < G.m := by
      have hm := List.getElem_mem hr_inc
      unfold incEdges at hm
      exact List.mem_range.mp (List.mem_filter.mp hm).1
    have hu_lt_n : uV < G.n := otherEndpoint_lt_n hG heIdx_lt_m
    have hrem_get : remArr[uV]'(by omega) = if uV ∈ st.remaining.erase v then 1 else 0 := by
      simp [remArr]
    have hsucc_r : p + 1 - lo = (p - lo) + 1 := by omega
    sep_step; sep_step
    have heIdx_eq : eIdx = eIdxV := by rw [heIdx]; exact heIdx_get
    have hu_eq : u = uV := by rw [hu]; exact hu_get
    by_cases hurem : uV ∈ st.remaining.erase v
    · have hrem1 : remArr[uV]'(by omega) = 1 := by simp only [hrem_get, hurem, ↓reduceIte]
      have hsaved_succ : scanSavedPref G (st.remaining.erase v) v (p + 1 - lo) =
          scanSavedPref G (st.remaining.erase v) v (p - lo) ++ [eIdxV] := by
        rw [hsucc_r, scanSavedPref_succ hr_inc]
        exact ite_eq_left_iff.mpr fun h => absurd hurem h
      have ⟨sufSaved, hsufSaved⟩ := scanSavedPref_prefix_full (G := G)
        (rem' := st.remaining.erase v) (v := v) (r := p + 1 - lo)
      have hts_lt_m : (recEdgesFlat st.record).length +
          (scanSavedPref G (st.remaining.erase v) v (p - lo)).length < G.m := by
        have htot : (recEdgesFlat (peelStep G k st).record).length =
            (recEdgesFlat st.record).length +
            (scanSavedPref G (st.remaining.erase v) v (G.degree v)).length := by
          rw [hst'_eq]; simp [recEdgesFlat]
        have hlen_s := congrArg List.length hsufSaved
        rw [List.length_append, hsaved_succ, List.length_append, List.length_singleton] at hlen_s
        omega
      let savedR := scanSavedPref G (st.remaining.erase v) v (p - lo)
      let resR := savedR.foldl (peelProcessEdge G k v) (st.curDeg, rest)
      have hres_succ : (scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).foldl
          (peelProcessEdge G k v) (st.curDeg, rest) =
          peelProcessEdge G k v resR eIdxV := by
        rw [hsaved_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hdeg_pos : 1 ≤ resR.1 uV := by
        dsimp only [resR]
        rw [peelProcessEdge_foldl_deg]
        have hcnt_le := saved_countP_le_curDeg hG hinv hv_rem hurem
        have hcnt_split := congrArg (List.countP fun j => decide (otherEndpoint G v j = uV)) hsufSaved
        rw [hsaved_succ, List.countP_append, List.countP_append, List.countP_singleton] at hcnt_split
        have hself : decide (otherEndpoint G v eIdxV = uV) = true := decide_eq_true rfl
        simp only [hself, ↓reduceIte] at hcnt_split
        dsimp only [savedR]
        omega
      have hdeg_get : ((List.range G.n).map resR.1)[uV]'(by simp; exact hu_lt_n) = resR.1 uV := by
        simp
      have heArr_next : (eCur.set ((recEdgesFlat st.record).length + savedR.length) eIdxV).take
          ((recEdgesFlat st.record).length + (savedR.length + 1)) =
          recEdgesFlat st.record ++ (savedR ++ [eIdxV]) := by
        rw [← Nat.add_assoc, ← List.length_append, ← List.append_assoc]
        exact take_set_append (by rw [List.length_append]; dsimp only [savedR]; omega)
          (by rw [List.length_append]; exact heCurTake)
      have hdeg_upd : ((List.range G.n).map resR.1).set uV (resR.1 uV - 1) =
          (List.range G.n).map (Function.update resR.1 uV (resR.1 uV - 1)) :=
        map_range_set_update' resR.1
      have hdegLen : ((List.range G.n).map resR.1).length = G.n := by simp
      sep_step
      · sep_step; sep_step; sep_step; sep_step
        have hd_eq : d = resR.1 uV - 1 := by
          rw [hd]; simp only [hu_eq, resR, savedR, List.getElem_map, List.getElem_range]
        have hres_fst : ((scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).foldl
            (peelProcessEdge G k v) (st.curDeg, rest)).1 = Function.update resR.1 uV (resR.1 uV - 1) := by
          rw [hres_succ]; rfl
        have hsaved_len_succ : (scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).length =
            savedR.length + 1 := by
          rw [hsaved_succ, List.length_append, List.length_singleton]
        by_cases hdk : resR.1 uV - 1 = k
        · have hres_q : ((scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).foldl
              (peelProcessEdge G k v) (st.curDeg, rest)).2 = resR.2 ++ [uV] := by
            rw [hres_succ]; unfold peelProcessEdge
            exact ite_eq_left_iff.mpr fun h => absurd hdk h
          have hres_q_len : ((scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).foldl
              (peelProcessEdge G k v) (st.curDeg, rest)).2.length = resR.2.length + 1 := by
            rw [hres_q, List.length_append, List.length_singleton]
          have htl_lt_n : st.record.length + 1 +
              ((scanSavedPref G (st.remaining.erase v) v (p - lo)).foldl
                (peelProcessEdge G k v) (st.curDeg, rest)).2.length < G.n := by
            obtain ⟨sufQ, hsufQ⟩ := peelProcessEdge_foldl_prefix G k v sufSaved
              (peelProcessEdge G k v resR eIdxV).1 (peelProcessEdge G k v resR eIdxV).2
            have hq_full : (peelStep G k st).queue =
                (resR.2 ++ [uV]) ++ sufQ := by
              rw [hst'_eq]; dsimp only
              rw [hsufSaved, List.foldl_append]
              have h1 : (scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).foldl
                  (peelProcessEdge G k v) (st.curDeg, rest) = peelProcessEdge G k v resR eIdxV :=
                hres_succ
              rw [h1]
              have h2 : (peelProcessEdge G k v resR eIdxV).2 = resR.2 ++ [uV] := by
                rw [← hres_succ]; exact hres_q
              rw [← h2]; exact hsufQ
            have hrec_len : (peelStep G k st).record.length = st.record.length + 1 := by
              rw [hst'_eq]; simp
            have hql := congrArg List.length hq_full
            simp only [List.length_append, List.length_singleton] at hql
            dsimp only [resR, savedR] at hql
            omega
          have hqArr_next : (qCur.set (st.record.length + 1 + resR.2.length) uV).take
              (st.record.length + 1 + (resR.2.length + 1)) =
              st.record.map RemovalEntry.vertex ++ [v] ++ (resR.2 ++ [uV]) := by
            have hlen_p : (st.record.map RemovalEntry.vertex ++ [v] ++ resR.2).length =
                st.record.length + 1 + resR.2.length := by simp; omega
            rw [← Nat.add_assoc, ← hlen_p, ← List.append_assoc]
            exact take_set_append (by rw [hqCurLen, hlen_p]; exact htl_lt_n) (by rw [hlen_p]; exact hqCurTake)
          have hnext_inv : ScanInv G k st v rest lo hi (p + 1)
              (qCur.set (st.record.length + 1 + resR.2.length) u)
              (eCur.set ((recEdgesFlat st.record).length + savedR.length) eIdx) := by
            refine ⟨by omega, by omega, by simp [hqCurLen], ?_, by simp [heCurLen], ?_⟩
            · rw [hres_q_len, hres_q, hu_eq]; exact hqArr_next
            · rw [hsaved_len_succ, hsaved_succ, heIdx_eq]; exact heArr_next
          sep_step
          · sep_run
            · rw [hu_eq, hd_eq, hdeg_upd, hres_fst]
            · rw [hres_q_len]; dsimp only [resR, savedR]; omega
            · rw [hts, hsaved_len_succ]; dsimp only [savedR]; omega
        · have hres_q : ((scanSavedPref G (st.remaining.erase v) v (p + 1 - lo)).foldl
              (peelProcessEdge G k v) (st.curDeg, rest)).2 = resR.2 := by
            rw [hres_succ]; unfold peelProcessEdge
            exact ite_eq_right_iff.mpr fun h => absurd h hdk
          have hnext_inv : ScanInv G k st v rest lo hi (p + 1)
              qCur (eCur.set ((recEdgesFlat st.record).length + savedR.length) eIdx) := by
            refine ⟨by omega, by omega, hqCurLen, ?_, by simp [heCurLen], ?_⟩
            · rw [hres_q]; exact hqCurTake
            · rw [hsaved_len_succ, hsaved_succ, heIdx_eq]; exact heArr_next
          sep_step
          · sep_run
            · rw [hu_eq, hd_eq, hdeg_upd, hres_fst]
            · rw [hres_q]
            · rw [hts, hsaved_len_succ]; dsimp only [savedR]; omega
      · simp only [hu_eq, hrem1] at hcond; exact absurd rfl hcond
    · have hrem0 : remArr[uV]'(by omega) = 0 := by simp only [hrem_get, hurem, ↓reduceIte]
      have hsaved_eq : scanSavedPref G (st.remaining.erase v) v (p + 1 - lo) =
          scanSavedPref G (st.remaining.erase v) v (p - lo) := by
        rw [hsucc_r, scanSavedPref_succ hr_inc]
        exact ite_eq_right_iff.mpr fun h => absurd h hurem
      have hnext_inv : ScanInv G k st v rest lo hi (p + 1) qCur eCur := by
        refine ⟨by omega, by omega, hqCurLen, ?_, heCurLen, ?_⟩
        · rw [hsaved_eq]; exact hqCurTake
        · rw [hsaved_eq]; exact heCurTake
      sep_step
      · simp only [hu_eq, hrem0] at hcond; exact absurd hcond (by decide)
      · sep_run
        · rw [hsaved_eq]
        · rw [hsaved_eq]
        · rw [hsaved_eq]
  · obtain ⟨_, _, hqCurLen, hqCurTake, heCurLen, heCurTake⟩ := hinv_1
    have hdiff : hi - lo = G.degree v := by omega
    have hrec_len : (peelStep G k st).record.length = st.record.length + 1 := by
      rw [hst'_eq]; simp
    have hrec_map : (peelStep G k st).record.map RemovalEntry.vertex =
        st.record.map RemovalEntry.vertex ++ [v] := by
      rw [hst'_eq]; simp
    have hrec_flat : recEdgesFlat (peelStep G k st).record =
        recEdgesFlat st.record ++ scanSavedPref G (st.remaining.erase v) v (G.degree v) := by
      rw [hst'_eq]; simp [recEdgesFlat]
    have hq_eq : (peelStep G k st).queue =
        ((scanSavedPref G (st.remaining.erase v) v (G.degree v)).foldl
          (peelProcessEdge G k v) (st.curDeg, rest)).2 := by
      rw [hst'_eq]
    have hdeg_eq : (peelStep G k st).curDeg =
        ((scanSavedPref G (st.remaining.erase v) v (G.degree v)).foldl
          (peelProcessEdge G k v) (st.curDeg, rest)).1 := by
      rw [hst'_eq]
    have hrem_eq : (peelStep G k st).remaining = st.remaining.erase v := by
      rw [hst'_eq]
    have hq_post : qCur.take ((peelStep G k st).record.length + (peelStep G k st).queue.length) =
        (peelStep G k st).record.map RemovalEntry.vertex ++ (peelStep G k st).queue := by
      rw [hrec_len, hrec_map, hq_eq, ← hdiff]; exact hqCurTake
    have he_post : eCur.take (recEdgesFlat (peelStep G k st).record).length =
        recEdgesFlat (peelStep G k st).record := by
      rw [hrec_flat, List.length_append, ← hdiff]; exact heCurTake
    sep_run
    · simp only [remArr, hrem_eq]
    · rw [hdiff, ← hdeg_eq]
    · rw [hdiff, hrec_len, hq_eq, hrec_flat, List.length_append]
      sep_entail
  · simp [scanSavedPref]
  · simp [scanSavedPref, hq]; omega
  · simp [scanSavedPref]
  · refine ⟨le_rfl, by omega, hqLen, ?_, heLen, ?_⟩
    · simp only [Nat.sub_self, scanSavedPref, List.take_zero, List.filter_nil, List.foldl_nil]
      rw [show st.record.length + 1 + rest.length = st.record.length + st.queue.length by simp [hq]; omega]
      simpa [hq, List.append_assoc] using hqTake
    · simpa [scanSavedPref] using heTake

/-! ### Sub-procedure 3: extract `inducedSubgraph G V'` and `keptEdgeIndices G V'` -/

/-- Scan the `m` edges at `e` and keep all edges with both endpoints marked `1` in `rem`, writing
their endpoint pairs to `eOut` and their original edge indices to `keepOut`. Returns `m'`. -/
wram_def extractInduced (e, m, rem, eOut, keepOut) {
  cnt := 0
  for j in 0 .. m {
    p := j + j
    u := mem[e + p]
    v := mem[e + (p + 1)]
    if mem[rem + u] == 1 {
      if mem[rem + v] == 1 {
        q := cnt + cnt
        mem[eOut + q] := u
        mem[eOut + (q + 1)] := v
        mem[keepOut + cnt] := j
        cnt := cnt + 1
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return cnt
}

/-- Specification of `extractInduced`: produces `edgeCells (inducedSubgraph G V').edges` at `eOut`
and `keptEdgeIndices G V'` at `keepOut`, returning `(inducedSubgraph G V').m`, in `O(1 + G.m)`
steps. -/
def extractInducedSpec (w : ℕ) : Spec (Multigraph × Finset ℕ) where
  pre := fun (G, V') args => ⨆ (e : ℕ) (rem : ℕ) (eOut : ℕ) (keepOut : ℕ),
    ⌜args = [e, G.m, rem, eOut, keepOut] ∧ G.IsValid ∧ 2 * G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ V' then 1 else 0) *
      Assn.block eOut (2 * G.m) * Assn.block keepOut G.m
  post := fun (G, V') args m' => ⨆ (e : ℕ) (rem : ℕ) (eOut : ℕ) (keepOut : ℕ),
    ⌜args = [e, G.m, rem, eOut, keepOut] ∧ m' = (inducedSubgraph G V').m⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ V' then 1 else 0) *
      Assn.list eOut (edgeCells (inducedSubgraph G V').edges) *
      Assn.block (eOut + 2 * m') (2 * G.m - 2 * m') *
      Assn.list keepOut (keptEdgeIndices G V') *
      Assn.block (keepOut + m') (G.m - m')

theorem extractInduced_noRand : extractInduced.NoRand := by
  simp [extractInduced, forRange, forUp, Stmt.NoRand]

private def keptPref (G : Multigraph) (V' : Finset ℕ) (t : ℕ) : List ℕ :=
  (List.range t).filter fun j => decide (G.IsInside V' j)

private def indEdgesPref (G : Multigraph) (V' : Finset ℕ) (t : ℕ) : List (ℕ × ℕ) :=
  (G.edges.take t).filter fun e => decide (e.1 ∈ V' ∧ e.2 ∈ V')

private lemma keptPref_succ {G : Multigraph} {V' : Finset ℕ} {j : ℕ} (hj : j < G.m) :
    keptPref G V' (j + 1) =
      if (G.edges[j]'hj).1 ∈ V' ∧ (G.edges[j]'hj).2 ∈ V' then
        keptPref G V' j ++ [j]
      else keptPref G V' j := by
  unfold keptPref
  rw [List.range_succ, List.filter_append]
  have hiff : G.IsInside V' j ↔ (G.edges[j]'hj).1 ∈ V' ∧ (G.edges[j]'hj).2 ∈ V' := by
    rw [isInside_iff]
    exact ⟨fun ⟨e, he, h⟩ => by rw [List.getElem?_eq_getElem hj] at he; cases he; exact h,
      fun h => ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj, h⟩⟩
  by_cases h : (G.edges[j]'hj).1 ∈ V' ∧ (G.edges[j]'hj).2 ∈ V' <;> simp [hiff, h]

private lemma indEdgesPref_succ {G : Multigraph} {V' : Finset ℕ} {j : ℕ} (hj : j < G.m) :
    indEdgesPref G V' (j + 1) =
      if (G.edges[j]'hj).1 ∈ V' ∧ (G.edges[j]'hj).2 ∈ V' then
        indEdgesPref G V' j ++ [G.edges[j]'hj]
      else indEdgesPref G V' j := by
  unfold indEdgesPref
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  by_cases h : (G.edges[j]'hj).1 ∈ V' ∧ (G.edges[j]'hj).2 ∈ V' <;> simp [h]

private lemma keptPref_length_eq (G : Multigraph) (V' : Finset ℕ) {t : ℕ} (ht : t ≤ G.m) :
    (keptPref G V' t).length = (indEdgesPref G V' t).length := by
  induction t with
  | zero => simp [keptPref, indEdgesPref]
  | succ t ih =>
    rw [keptPref_succ (by omega), indEdgesPref_succ (by omega)]
    split_ifs <;> simp [ih (by omega)]

private lemma keptPref_length_le (G : Multigraph) (V' : Finset ℕ) (t : ℕ) :
    (keptPref G V' t).length ≤ t :=
  le_trans (List.length_filter_le _ _) (by simp)

private lemma take_set_pair {xs pref : List ℕ} {a b : ℕ}
    (hxs : pref.length + 1 < xs.length) (htake : xs.take pref.length = pref) :
    ((xs.set pref.length a).set (pref.length + 1) b).take (pref.length + 2) = pref ++ [a, b] := by
  have h1 := take_set_append (xs := xs) (pref := pref) (x := a) (by omega) htake
  have h2 := take_set_append (xs := xs.set pref.length a) (pref := pref ++ [a]) (x := b)
    (by simp; omega) (by simpa using h1)
  simpa [List.append_assoc] using h2

theorem extractInduced_meets {w : ℕ} {prog : Program} {fIdx : ℕ}
    (hp : prog.procs[fIdx]? = some extractInduced) :
    Meets w prog fIdx ((extractInducedSpec w).withCost fun x _ => 80 * x.1.m + 30) := by
  sep_enter ⟨G, V'⟩ with hG hm2 h1
  sep_apply block_eq_iSup_ps eOut (2 * G.m)
  sep_apply block_eq_iSup_ps keepOut G.m
  have heLen : (edgeCells G.edges).length = 2 * G.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  set remArr := (List.range G.n).map fun x => if x ∈ V' then 1 else 0
  have hremLen : remArr.length = G.n := by simp [remArr]
  sep_run
  sep_for (fun j (lSt : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[e, G.m, rem, eOut, keepOut, (keptPref G V' j).length, j,
      lSt.2.2.1, lSt.2.2.2.1, lSt.2.2.2.2.1, lSt.2.2.2.2.2],
      j ≤ G.m ∧ lSt.1.length = 2 * G.m ∧
        lSt.1.take (2 * (keptPref G V' j).length) = edgeCells (indEdgesPref G V' j) ∧
        lSt.2.1.length = G.m ∧
        lSt.2.1.take (keptPref G V' j).length = keptPref G V' j,
      71 * (G.m - j) + 6,
      [Assn.list e (edgeCells G.edges), Assn.list rem remArr,
       Assn.list eOut lSt.1, Assn.list keepOut lSt.2.1]⟩) with ⟨eo, ko, p0, u0, v0, q0⟩
  · have hlt_m : j < G.edges.length := hhi
    have hu : (edgeCells G.edges)[j + j]'(by omega) = (G.edges[j]'hlt_m).1 := by
      rw [edgeCells_getElem_fst hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hv : (edgeCells G.edges)[j + j + 1]'(by omega) = (G.edges[j]'hlt_m).2 := by
      rw [edgeCells_getElem_snd hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hvalid := hG (G.edges[j]'hlt_m) (List.getElem_mem hlt_m)
    have hcnt_le : (keptPref G V' j).length ≤ j := keptPref_length_le G V' j
    have hrem_u : remArr[(G.edges[j]'hlt_m).1]'(by omega) =
        if (G.edges[j]'hlt_m).1 ∈ V' then 1 else 0 := by simp [remArr]
    have hrem_v : remArr[(G.edges[j]'hlt_m).2]'(by omega) =
        if (G.edges[j]'hlt_m).2 ∈ V' then 1 else 0 := by simp [remArr]
    sep_step; sep_step; sep_step
    have hu_eq : u = (G.edges[j]'hlt_m).1 := by subst_vars; exact hu
    have hv_eq : v = (G.edges[j]'hlt_m).2 := by subst_vars; exact hv
    by_cases huV : (G.edges[j]'hlt_m).1 ∈ V'
    · have hru1 : remArr[(G.edges[j]'hlt_m).1]'(by omega) = 1 := by
        simp only [hrem_u, huV, ↓reduceIte]
      sep_step
      · by_cases hvV : (G.edges[j]'hlt_m).2 ∈ V'
        · have hrv1 : remArr[(G.edges[j]'hlt_m).2]'(by omega) = 1 := by
            simp only [hrem_v, hvV, ↓reduceIte]
          have hboth : (G.edges[j]'hlt_m).1 ∈ V' ∧ (G.edges[j]'hlt_m).2 ∈ V' := ⟨huV, hvV⟩
          have hk_succ : keptPref G V' (j + 1) = keptPref G V' j ++ [j] := by
            rw [keptPref_succ hhi]
            exact ite_eq_left_iff.mpr fun h => absurd hboth h
          have hie_succ : indEdgesPref G V' (j + 1) =
              indEdgesPref G V' j ++ [G.edges[j]'hlt_m] := by
            rw [indEdgesPref_succ hhi]
            exact ite_eq_left_iff.mpr fun h => absurd hboth h
          have hec_len : (edgeCells (indEdgesPref G V' j)).length = 2 * (keptPref G V' j).length := by
            rw [length_edgeCells, ← keptPref_length_eq G V' (by omega)]; omega
          have hec_succ : edgeCells (indEdgesPref G V' (j + 1)) =
              edgeCells (indEdgesPref G V' j) ++ [(G.edges[j]'hlt_m).1, (G.edges[j]'hlt_m).2] := by
            rw [hie_succ]; simp [edgeCells]
          have heo_next : ((eo.set (2 * (keptPref G V' j).length) (G.edges[j]'hlt_m).1).set
              (2 * (keptPref G V' j).length + 1) (G.edges[j]'hlt_m).2).take
              (2 * (keptPref G V' j).length + 2) = edgeCells (indEdgesPref G V' (j + 1)) := by
            rw [hec_succ, ← hec_len]
            exact take_set_pair (by omega) (by rw [hec_len]; exact hinv_2)
          have hko_next : (ko.set (keptPref G V' j).length j).take ((keptPref G V' j).length + 1) =
              keptPref G V' (j + 1) := by
            rw [hk_succ]
            exact take_set_append (by omega) hinv_4
          sep_step
          · sep_run
            · rw [hk_succ, List.length_append, List.length_singleton, hq, hu_eq, hv_eq,
                show (keptPref G V' j).length + (keptPref G V' j).length =
                  2 * (keptPref G V' j).length by omega,
                show 2 * ((keptPref G V' j).length + 1) = 2 * (keptPref G V' j).length + 2 by omega]
              exact heo_next
          · simp only [hv_eq, hrv1] at hcond_1; exact absurd rfl hcond_1
        · have hrv0 : remArr[(G.edges[j]'hlt_m).2]'(by omega) = 0 := by
            simp only [hrem_v, hvV, ↓reduceIte]
          have hnot : ¬ ((G.edges[j]'hlt_m).1 ∈ V' ∧ (G.edges[j]'hlt_m).2 ∈ V') :=
            fun h => hvV h.2
          have hk_eq : keptPref G V' (j + 1) = keptPref G V' j := by
            rw [keptPref_succ hhi]
            exact ite_eq_right_iff.mpr fun h => absurd h hnot
          have hie_eq : indEdgesPref G V' (j + 1) = indEdgesPref G V' j := by
            rw [indEdgesPref_succ hhi]
            exact ite_eq_right_iff.mpr fun h => absurd h hnot
          sep_step
          · simp only [hv_eq, hrv0] at hcond_1; exact absurd hcond_1 (by decide)
          · sep_run
      · simp only [hu_eq, hru1] at hcond; exact absurd rfl hcond
    · have hru0 : remArr[(G.edges[j]'hlt_m).1]'(by omega) = 0 := by
        simp only [hrem_u, huV, ↓reduceIte]
      have hnot : ¬ ((G.edges[j]'hlt_m).1 ∈ V' ∧ (G.edges[j]'hlt_m).2 ∈ V') :=
        fun h => huV h.1
      have hk_eq : keptPref G V' (j + 1) = keptPref G V' j := by
        rw [keptPref_succ hhi]
        exact ite_eq_right_iff.mpr fun h => absurd h hnot
      have hie_eq : indEdgesPref G V' (j + 1) = indEdgesPref G V' j := by
        rw [indEdgesPref_succ hhi]
        exact ite_eq_right_iff.mpr fun h => absurd h hnot
      sep_step
      · simp only [hu_eq, hru0] at hcond; exact absurd hcond (by decide)
      · sep_run
  · have hk_full : keptPref G V' G.m = keptEdgeIndices G V' := rfl
    have hie_full : indEdgesPref G V' G.m = (inducedSubgraph G V').edges := by
      rw [Multigraph.inducedSubgraph_edges]
      unfold indEdgesPref Multigraph.m
      rw [List.take_length]
    have hm'_eq : (keptPref G V' G.m).length = (inducedSubgraph G V').m := by
      rw [hk_full, inducedSubgraph_m_eq_kept_length]
    have heo_split : Assn.list eOut eo ≤
        Assn.list eOut (edgeCells (inducedSubgraph G V').edges) *
        Assn.block (eOut + 2 * (inducedSubgraph G V').m) (2 * G.m - 2 * (inducedSubgraph G V').m) := by
      have heq : eo = eo.take (2 * (keptPref G V' G.m).length) ++
          eo.drop (2 * (keptPref G V' G.m).length) := (List.take_append_drop _ eo).symm
      conv_lhs => rw [heq]
      rw [Assn.list_append, hinv_2, hie_full, length_edgeCells]
      have hmlen : (inducedSubgraph G V').edges.length = (inducedSubgraph G V').m := rfl
      rw [show (inducedSubgraph G V').edges.length + (inducedSubgraph G V').edges.length =
          2 * (inducedSubgraph G V').m by omega]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hinv_1, hm'_eq]))
    have hko_split : Assn.list keepOut ko ≤
        Assn.list keepOut (keptEdgeIndices G V') *
        Assn.block (keepOut + (inducedSubgraph G V').m) (G.m - (inducedSubgraph G V').m) := by
      have heq : ko = ko.take (keptPref G V' G.m).length ++ ko.drop (keptPref G V' G.m).length :=
        (List.take_append_drop _ ko).symm
      conv_lhs => rw [heq]
      rw [Assn.list_append, hinv_4, hk_full, ← inducedSubgraph_m_eq_kept_length]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hinv_3]))
    sep_apply heo_split
    sep_apply hko_split
    sep_run

/-! ### Module -/

/-- Module containing the low-level building blocks of Lemma 6.1(2)'s removal procedure. -/
def peelStepMod : Module String := ⟨[
  ("initPeelQueue", fun _ => initPeelQueue),
  ("peelScanVertex", fun _ => peelScanVertex),
  ("extractInduced", fun _ => extractInduced)
]⟩

theorem peelStepMod_noRand : peelStepMod.NoRand := by
  unfold peelStepMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact fun _ => initPeelQueue_noRand
  · exact fun _ => peelScanVertex_noRand
  · exact fun _ => extractInduced_noRand

end Arboricity.Full
