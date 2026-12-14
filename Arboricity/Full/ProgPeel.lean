module

public import Arboricity.Full.ProgPeelStep
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 6.1(2): small-degree vertex removal procedure

This file completes the `O(n + m)` removal procedure of **Lemma 6.1(2)**
(Section 6.1), computing `peeledVerts G k`,
`peelRecord G k`, `peeledGraph G k = G.inducedSubgraph (peeledVerts G k)`, and
`keptEdgeIndices G (peeledVerts G k)` from `Arboricity/Full/Peel.lean`:

* `peelLoopStep (scanFn) (hd, k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr)`:
  executes one iteration of the peeling loop (popping `v = qBuf[hd]`, marking `v` removed, recording
  `v`, calling `scanFn`, and saving the new offset `recOff[hd + 1]`), advancing `(peelStep G k)^[t]`
  to `(peelStep G k)^[t + 1]` in `O(1 + G.degree v)` steps.
* `peelLoop (stepFn) (k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr)`:
  runs the queue loop until empty, computing `peelRun G k` in `O(G.n + G.m + 1)` steps.
* `peelBuildCSR (degFn, offFn, fillFn) (e, n, m, deg, off, cur, adjEdge, adjNbr)`:
  computes degrees and builds the undirected incidence CSR arrays in `O(G.n + G.m + 1)` steps.
* `peelGraph (csrFn, initFn, loopFn, extFn) (e, n, m, k, h)`:
  heap-discipline driver allocating `7 * G.n + 8 * G.m + 6` cells from `Assn.free h (2 ^ w - h)`,
  producing the remaining-vertex indicator `rem`, the removal record CSR `(recVert, recOff, recEdge)`,
  the induced subgraph edges `eOut = edgeCells (peeledGraph G k).edges` (a sublist of `G.edges`),
  the kept edge indices `keepOut = keptEdgeIndices G (peeledVerts G k)`, and `[numRem, m']` at
  `h + 3 * G.n + 4 * G.m + 1`, returning the new heap pointer `h + 7 * G.n + 8 * G.m + 6`, in
  `O(G.n + G.m + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Multigraph

namespace Arboricity.Full

/-! ### Helper lemmas for `peelLoopStep` and `peelLoop` -/

private lemma block_eq_iSup_pl (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

private lemma peelStep_of_queue_nil {G : Multigraph} {k : ℕ} {st : PeelState}
    (hq : st.queue = []) : peelStep G k st = st := by
  unfold peelStep; rw [hq]

private lemma peelStep_iterate_eq_of_queue_nil {G : Multigraph} {k : ℕ} {st : PeelState}
    (hq : st.queue = []) (d : ℕ) : (peelStep G k)^[d] st = st := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, peelStep_of_queue_nil hq, ih]

private lemma peelRun_eq_of_iterate_queue_nil {G : Multigraph} {k t : ℕ} (ht : t ≤ G.n)
    (hq : ((peelStep G k)^[t] (peelInit G k)).queue = []) :
    (peelStep G k)^[t] (peelInit G k) = peelRun G k := by
  unfold peelRun
  have hadd : G.n = (G.n - t) + t := by omega
  rw [hadd, Function.iterate_add_apply, peelStep_iterate_eq_of_queue_nil hq]

private lemma peelInv_rec_len_le {G : Multigraph} {k : ℕ} {st : PeelState}
    (hinv : PeelInv G k st) : st.record.length + st.remaining.card = G.n := by
  have hunion : st.remaining ∪ (st.record.reverse.map RemovalEntry.vertex).toFinset =
      Finset.range G.n := by
    rw [List.map_reverse, List.toFinset_reverse]; exact hinv.union_eq
  have haux : ∀ (present : Finset ℕ) (L : List RemovalEntry),
      ExtendRecordInv G k present L →
      present ∪ (L.map RemovalEntry.vertex).toFinset = Finset.range G.n →
      L.length + present.card = G.n := by
    intro present L hL hU
    induction L generalizing present with
    | nil =>
      simp only [List.length_nil, zero_add, List.map_nil, List.toFinset_nil,
        Finset.union_empty] at hU ⊢
      rw [hU, Finset.card_range]
    | cons entry rest ih =>
      obtain ⟨hv_not, _, _, _, hrest⟩ := hL
      have hU' : insert entry.vertex present ∪ (rest.map RemovalEntry.vertex).toFinset =
          Finset.range G.n := by rw [← hU]; ext x; simp
      have hih := ih (insert entry.vertex present) hrest hU'
      have hcard := Finset.card_insert_of_notMem hv_not
      simp only [List.length_cons]; omega
  have h := haux st.remaining st.record.reverse hinv.record_inv hunion
  rw [List.length_reverse] at h
  exact h

private lemma rem_set_zero_eq {G : Multigraph} {rem : Finset ℕ} {v : ℕ} :
    ((List.range G.n).map fun x => if x ∈ rem then 1 else 0).set v 0 =
      (List.range G.n).map fun x => if x ∈ rem.erase v then 1 else 0 := by
  refine List.ext_getElem (by simp) fun x hx _ => ?_
  simp only [List.length_set, List.length_map, List.length_range] at hx ⊢
  rw [List.getElem_set]
  simp only [List.getElem_map, List.getElem_range, Finset.mem_erase]
  by_cases hxv : v = x
  · subst hxv; simp
  · have hne : x ≠ v := Ne.symm hxv
    simp [hxv, hne]

private lemma recOffsets_append_entry (record : List RemovalEntry) (entry : RemovalEntry) :
    recOffsets (record ++ [entry]) =
      recOffsets record ++ [(recEdgesFlat (record ++ [entry])).length] := by
  unfold recOffsets
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hilt : i < record.length + 1 := List.mem_range.mp hi
    unfold recSavedStart
    rw [List.take_append_of_le_length (by omega)]
  · rw [recEdgesFlat_length]; simp

private lemma take_set_append' {xs pref : List ℕ} {x : ℕ}
    (hxs : pref.length < xs.length) (htake : xs.take pref.length = pref) :
    (xs.set pref.length x).take (pref.length + 1) = pref ++ [x] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_set_self,
    Option.toList_some, List.take_set_of_le (le_refl _), htake]

private lemma sum_deg_erase {G : Multigraph} {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) :
    ∑ u ∈ S, G.degree u = ∑ u ∈ S.erase v, G.degree u + G.degree v := by
  rw [← Finset.sum_erase_add S G.degree hv]

private lemma take_list_split {a k : ℕ} {xs pref : List ℕ}
    (hlen : pref.length = k) (htake : xs.take k = pref) :
    Assn.list a xs ≤ Assn.list a pref * Assn.block (a + k) (xs.length - k) := by
  have heq : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv_lhs => rw [heq]
  rw [Assn.list_append, htake, hlen]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp))

/-! ### Bundled state assertion for the peeling loop -/

/-- Bundled ownership of the peeling arrays (everything except `stPtr ↦ qTail`, which stays exposed
for the `while` guard) after `t` iterations of `peelStep G k`. -/
def peelStateBody (G : Multigraph) (k t off adjEdge adjNbr rem deg qBuf recVert recOff recEdge
    stPtr : ℕ) : Assn :=
  let st := (peelStep G k)^[t] (peelInit G k)
  ⨆ (qArr : List ℕ) (rvArr : List ℕ) (roArr : List ℕ) (reArr : List ℕ),
    ⌜qArr.length = G.n ∧
      qArr.take (st.record.length + st.queue.length) =
        st.record.map RemovalEntry.vertex ++ st.queue ∧
      rvArr.length = G.n ∧
      rvArr.take st.record.length = st.record.map RemovalEntry.vertex ∧
      roArr.length = G.n + 1 ∧
      roArr.take (st.record.length + 1) = recOffsets st.record ∧
      reArr.length = G.m ∧
      reArr.take (recEdgesFlat st.record).length = recEdgesFlat st.record⌝ *
      Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ st.remaining then 1 else 0) *
      Assn.list deg ((List.range G.n).map st.curDeg) *
      Assn.list qBuf qArr * Assn.list recVert rvArr *
      Assn.list recOff roArr * Assn.list recEdge reArr *
      (stPtr + 1 ↦ (recEdgesFlat st.record).length)

private lemma peelStateBody_pack {G : Multigraph} {k t off adjEdge adjNbr rem deg qBuf recVert
    recOff recEdge stPtr : ℕ} {qArr rvArr roArr reArr : List ℕ}
    (hqL : qArr.length = G.n)
    (hqT : qArr.take (((peelStep G k)^[t] (peelInit G k)).record.length +
        ((peelStep G k)^[t] (peelInit G k)).queue.length) =
      ((peelStep G k)^[t] (peelInit G k)).record.map RemovalEntry.vertex ++
        ((peelStep G k)^[t] (peelInit G k)).queue)
    (hrvL : rvArr.length = G.n)
    (hrvT : rvArr.take ((peelStep G k)^[t] (peelInit G k)).record.length =
      ((peelStep G k)^[t] (peelInit G k)).record.map RemovalEntry.vertex)
    (hroL : roArr.length = G.n + 1)
    (hroT : roArr.take (((peelStep G k)^[t] (peelInit G k)).record.length + 1) =
      recOffsets ((peelStep G k)^[t] (peelInit G k)).record)
    (hreL : reArr.length = G.m)
    (hreT : reArr.take (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length =
      recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record) :
    Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x =>
        if x ∈ ((peelStep G k)^[t] (peelInit G k)).remaining then 1 else 0) *
      Assn.list deg ((List.range G.n).map ((peelStep G k)^[t] (peelInit G k)).curDeg) *
      Assn.list qBuf qArr * Assn.list recVert rvArr *
      Assn.list recOff roArr * Assn.list recEdge reArr *
      (stPtr + 1 ↦ (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length) ≤
    peelStateBody G k t off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr := by
  unfold peelStateBody
  refine le_iSup_of_le qArr (le_iSup_of_le rvArr (le_iSup_of_le roArr (le_iSup_of_le reArr ?_)))
  have hpure : ⌜qArr.length = G.n ∧
      qArr.take (((peelStep G k)^[t] (peelInit G k)).record.length +
          ((peelStep G k)^[t] (peelInit G k)).queue.length) =
        ((peelStep G k)^[t] (peelInit G k)).record.map RemovalEntry.vertex ++
          ((peelStep G k)^[t] (peelInit G k)).queue ∧
      rvArr.length = G.n ∧
      rvArr.take ((peelStep G k)^[t] (peelInit G k)).record.length =
        ((peelStep G k)^[t] (peelInit G k)).record.map RemovalEntry.vertex ∧
      roArr.length = G.n + 1 ∧
      roArr.take (((peelStep G k)^[t] (peelInit G k)).record.length + 1) =
        recOffsets ((peelStep G k)^[t] (peelInit G k)).record ∧
      reArr.length = G.m ∧
      reArr.take (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length =
        recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record⌝ = (1 : Assn) := by
    simp [hqL, hqT, hrvL, hrvT, hroL, hroT, hreL, hreT]
  simp only [hpure, one_mul]
  exact le_rfl

private lemma peelStateBody_unpack_post {G : Multigraph} {k t off adjEdge adjNbr rem deg qBuf
    recVert recOff recEdge stPtr : ℕ}
    (ht : t ≤ G.n) (hq_nil : ((peelStep G k)^[t] (peelInit G k)).queue = []) :
    peelStateBody G k t off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr *
      (stPtr ↦ ((peelStep G k)^[t] (peelInit G k)).record.length +
        ((peelStep G k)^[t] (peelInit G k)).queue.length) ≤
    let prec := peelRecord G k
    Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ peeledVerts G k then 1 else 0) *
      Assn.block deg G.n * Assn.block qBuf G.n *
      Assn.list recVert (prec.map RemovalEntry.vertex) *
      Assn.block (recVert + prec.length) (G.n - prec.length) *
      Assn.list recOff (recOffsets prec) *
      Assn.block (recOff + (prec.length + 1)) (G.n - prec.length) *
      Assn.list recEdge (recEdgesFlat prec) *
      Assn.block (recEdge + (recEdgesFlat prec).length) (G.m - (recEdgesFlat prec).length) *
      Assn.block stPtr 2 := by
  have hrun_eq : (peelStep G k)^[t] (peelInit G k) = peelRun G k :=
    peelRun_eq_of_iterate_queue_nil ht hq_nil
  have hrec_eq : ((peelStep G k)^[t] (peelInit G k)).record = peelRecord G k := by
    rw [hrun_eq]; rfl
  have hrem_eq : ((peelStep G k)^[t] (peelInit G k)).remaining = peeledVerts G k := by
    rw [hrun_eq]; rfl
  unfold peelStateBody
  simp only [Assn.iSup_mul]
  refine iSup_le fun qArr => iSup_le fun rvArr => iSup_le fun roArr => iSup_le fun reArr => ?_
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    mul_assoc, mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hqL, _, hrvL, hrvT, hroL, hroT, hreL, hreT⟩ => ?_
  have hrv_split : Assn.list recVert rvArr ≤
      Assn.list recVert ((peelRecord G k).map RemovalEntry.vertex) *
      Assn.block (recVert + (peelRecord G k).length) (G.n - (peelRecord G k).length) := by
    rw [← hrvL]; exact take_list_split (by simp) (by rw [← hrec_eq]; exact hrvT)
  have hro_split : Assn.list recOff roArr ≤
      Assn.list recOff (recOffsets (peelRecord G k)) *
      Assn.block (recOff + ((peelRecord G k).length + 1)) (G.n - (peelRecord G k).length) := by
    have hsub : roArr.length - ((peelRecord G k).length + 1) = G.n - (peelRecord G k).length := by
      omega
    rw [← hsub]; exact take_list_split (recOffsets_length _) (by rw [← hrec_eq]; exact hroT)
  have hre_split : Assn.list recEdge reArr ≤
      Assn.list recEdge (recEdgesFlat (peelRecord G k)) *
      Assn.block (recEdge + (recEdgesFlat (peelRecord G k)).length)
        (G.m - (recEdgesFlat (peelRecord G k)).length) := by
    rw [← hreL]; exact take_list_split rfl (by rw [← hrec_eq]; exact hreT)
  have hdeg_b : Assn.list deg ((List.range G.n).map ((peelStep G k)^[t] (peelInit G k)).curDeg) ≤
      Assn.block deg G.n := Assn.list_le_block (by simp)
  have hq_b : Assn.list qBuf qArr ≤ Assn.block qBuf G.n := Assn.list_le_block hqL
  have hst_b : (stPtr + 1 ↦ (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length) *
      (stPtr ↦ ((peelStep G k)^[t] (peelInit G k)).record.length +
        ((peelStep G k)^[t] (peelInit G k)).queue.length) ≤ Assn.block stPtr 2 := by
    rw [mul_comm]
    have heq : (stPtr ↦ ((peelStep G k)^[t] (peelInit G k)).record.length +
          ((peelStep G k)^[t] (peelInit G k)).queue.length) *
        (stPtr + 1 ↦ (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length) =
        Assn.list stPtr [((peelStep G k)^[t] (peelInit G k)).record.length +
            ((peelStep G k)^[t] (peelInit G k)).queue.length,
          (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length] := by
      simp [Assn.list_cons]
    rw [heq]; exact Assn.list_le_block rfl
  rw [hrem_eq]
  calc Assn.list off (incOffsets G) * (Assn.list adjEdge (incEdgeFlat G) *
        (Assn.list adjNbr (incNbrFlat G) *
        (Assn.list rem ((List.range G.n).map fun x => if x ∈ peeledVerts G k then 1 else 0) *
        (Assn.list deg ((List.range G.n).map ((peelStep G k)^[t] (peelInit G k)).curDeg) *
        (Assn.list qBuf qArr * (Assn.list recVert rvArr * (Assn.list recOff roArr *
        (Assn.list recEdge reArr *
        ((stPtr + 1 ↦ (recEdgesFlat ((peelStep G k)^[t] (peelInit G k)).record).length) *
          (stPtr ↦ ((peelStep G k)^[t] (peelInit G k)).record.length +
            ((peelStep G k)^[t] (peelInit G k)).queue.length))))))))))
      ≤ Assn.list off (incOffsets G) * (Assn.list adjEdge (incEdgeFlat G) *
        (Assn.list adjNbr (incNbrFlat G) *
        (Assn.list rem ((List.range G.n).map fun x => if x ∈ peeledVerts G k then 1 else 0) *
        (Assn.block deg G.n * (Assn.block qBuf G.n *
        ((Assn.list recVert ((peelRecord G k).map RemovalEntry.vertex) *
          Assn.block (recVert + (peelRecord G k).length) (G.n - (peelRecord G k).length)) *
        ((Assn.list recOff (recOffsets (peelRecord G k)) *
          Assn.block (recOff + ((peelRecord G k).length + 1)) (G.n - (peelRecord G k).length)) *
        ((Assn.list recEdge (recEdgesFlat (peelRecord G k)) *
          Assn.block (recEdge + (recEdgesFlat (peelRecord G k)).length)
            (G.m - (recEdgesFlat (peelRecord G k)).length)) *
        Assn.block stPtr 2)))))))) := by
        refine Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le hdeg_b (Assn.mul_le_mul_of_le hq_b
          (Assn.mul_le_mul_of_le hrv_split (Assn.mul_le_mul_of_le hro_split
          (Assn.mul_le_mul_of_le hre_split hst_b))))))))
    _ = _ := by ac_rfl

/-! ### Sub-procedure 1: one iteration of the peeling loop -/

/-- One iteration of the peeling loop: pops `v = qBuf[hd]`, marks `v` removed in `rem`, records `v`
in `recVert[hd]`, calls `scanFn`, and writes the updated saved-edge offset `recOff[hd + 1]`. -/
wram_def peelLoopStep (scanFn : ℕ)
    (hd, k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr) {
  v := mem[qBuf + hd]
  mem[rem + v] := 0
  mem[recVert + hd] := v
  _r := scanFn(v, k, off, adjEdge, adjNbr, rem, deg, qBuf, recEdge, stPtr)
  ts := mem[stPtr + 1]
  mem[recOff + hd + 1] := ts
  return 0
}

/-- Specification of `peelLoopStep`: advances `peelStateBody` from iteration `t` to `t + 1` in
`O(1 + G.degree v)` steps where `v` is the head of `((peelStep G k)^[t] (peelInit G k)).queue`. -/
def peelLoopStepSpec (w : ℕ) : Spec (Multigraph × ℕ × ℕ) where
  pre := fun (G, k, t) args =>
    let st := (peelStep G k)^[t] (peelInit G k)
    ⨆ (off : ℕ) (adjEdge : ℕ) (adjNbr : ℕ) (rem : ℕ) (deg : ℕ) (qBuf : ℕ)
      (recVert : ℕ) (recOff : ℕ) (recEdge : ℕ) (stPtr : ℕ),
    ⌜args = [t, k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr] ∧
      G.IsValid ∧ t ≤ G.n ∧ st.record.length = t ∧ PeelInv G k st ∧ st.queue ≠ [] ∧
      G.n < 2 ^ w ∧ G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      peelStateBody G k t off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr *
      (stPtr ↦ st.record.length + st.queue.length)
  post := fun (G, k, t) args r =>
    let st' := (peelStep G k)^[t + 1] (peelInit G k)
    ⨆ (off : ℕ) (adjEdge : ℕ) (adjNbr : ℕ) (rem : ℕ) (deg : ℕ) (qBuf : ℕ)
      (recVert : ℕ) (recOff : ℕ) (recEdge : ℕ) (stPtr : ℕ),
    ⌜args = [t, k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr] ∧
      r = 0⌝ *
      peelStateBody G k (t + 1) off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr *
      (stPtr ↦ st'.record.length + st'.queue.length)

theorem peelLoopStep_noRand (scanFn : ℕ) : (peelLoopStep scanFn).NoRand := by
  simp [peelLoopStep, Stmt.NoRand]

theorem peelLoopStep_meets {w : ℕ} {prog : Program} {fIdx scanFn : ℕ}
    (hp : prog.procs[fIdx]? = some (peelLoopStep scanFn))
    (hScan : Meets w prog scanFn ((peelScanVertexSpec w).withCost fun x _ =>
      95 * x.1.degree x.2.2.2.1 + 65)) :
    Meets w prog fIdx ((peelLoopStepSpec w).withCost fun x _ =>
      95 * x.1.degree (((peelStep x.1 x.2.1)^[x.2.2] (peelInit x.1 x.2.1)).queue.headD 0) + 120) := by
  sep_enter ⟨G, k, t⟩ with hG ht_le hrec_t hst_inv hq_ne hn hm h1
  set st := (peelStep G k)^[t] (peelInit G k)
  obtain ⟨v, rest, hq_cons⟩ := List.exists_cons_of_ne_nil hq_ne
  have hhead_v : st.queue.headD 0 = v := by rw [hq_cons]; rfl
  have hv_rem : v ∈ st.remaining := hst_inv.queue_mem_rem v (by rw [hq_cons]; simp)
  have hv_lt : v < G.n := Finset.mem_range.mp (hst_inv.rem_sub hv_rem)
  have hrem_card : st.record.length + st.remaining.card = G.n := peelInv_rec_len_le hst_inv
  have hrem_pos : 1 ≤ st.remaining.card := Finset.card_pos.mpr ⟨v, hv_rem⟩
  have ht_lt : t < G.n := by omega
  have hbody_unfold : peelStateBody G k t off adjEdge adjNbr rem deg qBuf recVert recOff recEdge
      stPtr ≤
      ⨆ (qArr : List ℕ) (rvArr : List ℕ) (roArr : List ℕ) (reArr : List ℕ),
      ⌜qArr.length = G.n ∧
        qArr.take (st.record.length + st.queue.length) =
          st.record.map RemovalEntry.vertex ++ st.queue ∧
        rvArr.length = G.n ∧
        rvArr.take st.record.length = st.record.map RemovalEntry.vertex ∧
        roArr.length = G.n + 1 ∧
        roArr.take (st.record.length + 1) = recOffsets st.record ∧
        reArr.length = G.m ∧
        reArr.take (recEdgesFlat st.record).length = recEdgesFlat st.record⌝ *
        Assn.list off (incOffsets G) *
        Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
        Assn.list rem ((List.range G.n).map fun x => if x ∈ st.remaining then 1 else 0) *
        Assn.list deg ((List.range G.n).map st.curDeg) *
        Assn.list qBuf qArr * Assn.list recVert rvArr *
        Assn.list recOff roArr * Assn.list recEdge reArr *
        (stPtr + 1 ↦ (recEdgesFlat st.record).length) := le_rfl
  sep_apply hbody_unfold
  have hqL : qArr.length = G.n := h
  have hqT : qArr.take (st.record.length + st.queue.length) =
      st.record.map RemovalEntry.vertex ++ st.queue := h_1
  have hrvL : rvArr.length = G.n := h_2
  have hrvT : rvArr.take st.record.length = st.record.map RemovalEntry.vertex := h_3
  have hroL : roArr.length = G.n + 1 := h_4
  have hroT : roArr.take (st.record.length + 1) = recOffsets st.record := h_5
  have hreL : reArr.length = G.m := h_6
  have hreT : reArr.take (recEdgesFlat st.record).length = recEdgesFlat st.record := h_7
  have hv_get : qArr[t]'(by omega) = v := by
    have hidx_lt : t < (st.record.map RemovalEntry.vertex ++ st.queue).length := by
      rw [List.length_append, List.length_map, hq_cons]; simp; omega
    have htake_get : (qArr.take (st.record.length + st.queue.length))[t]'(by
        rw [hqT]; exact hidx_lt) = qArr[t]'(by omega) := List.getElem_take
    rw [← htake_get]
    have hget_rhs : (st.record.map RemovalEntry.vertex ++ st.queue)[t]'hidx_lt = v := by
      rw [List.getElem_append_right (by simp [hrec_t])]
      simp [hq_cons, hrec_t]
    simpa only [hqT] using hget_rhs
  have hst'_eq : (peelStep G k)^[t + 1] (peelInit G k) = peelStep G k st :=
    Function.iterate_succ_apply' (peelStep G k) t (peelInit G k)
  have hst'_rec_len : (peelStep G k st).record.length = t + 1 := by
    unfold peelStep; rw [hq_cons]; simp [hrec_t]
  have hst'_rec_map : (peelStep G k st).record.map RemovalEntry.vertex =
      st.record.map RemovalEntry.vertex ++ [v] := by
    unfold peelStep; rw [hq_cons]; simp
  have hrv_next : (rvArr.set t v).take (t + 1) =
      (peelStep G k st).record.map RemovalEntry.vertex := by
    rw [hst'_rec_map, ← hrec_t]
    have hlen_m : (st.record.map RemovalEntry.vertex).length = st.record.length := by simp
    rw [← hlen_m]
    exact take_set_append' (by omega) (by rw [hlen_m]; exact hrvT)
  have hro_len_eq : (recOffsets st.record).length = t + 1 := by
    rw [recOffsets_length, hrec_t]
  have hro_next : (roArr.set (t + 1) (recEdgesFlat (peelStep G k st).record).length).take
      (t + 1 + 1) = recOffsets (peelStep G k st).record := by
    have hrec_eq : (peelStep G k st).record =
        st.record ++ [⟨v, (List.range G.m).filter fun j =>
          decide (G.IsMeeting {v} j ∧ G.IsInside st.remaining j)⟩] := by
      unfold peelStep; rw [hq_cons]
    rw [hrec_eq, recOffsets_append_entry, ← hrec_eq, ← hro_len_eq]
    exact take_set_append' (by omega) (by rw [hro_len_eq, ← hrec_t]; exact hroT)
  sep_step; sep_step; sep_step
  rw [hv_get]
  have hrem_atom : Assn.list rem
      (((List.range G.n).map fun x => if x ∈ st.remaining then 1 else 0).set v 0) ≤
      Assn.list rem ((List.range G.n).map fun x => if x ∈ st.remaining.erase v then 1 else 0) := by
    rw [rem_set_zero_eq]
  sep_apply hrem_atom
  sep_step from (G, k, st, v, rest) with hqL' hqT' heL' heT'
  sep_step; sep_step
  have hpack : Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ (peelStep G k st).remaining then 1 else 0) *
      Assn.list deg ((List.range G.n).map (peelStep G k st).curDeg) *
      Assn.list qBuf qArr' * Assn.list recVert (rvArr.set t v) *
      Assn.list recOff (roArr.set (t + 1) (recEdgesFlat (peelStep G k st).record).length) *
      Assn.list recEdge eArr' *
      (stPtr + 1 ↦ (recEdgesFlat (peelStep G k st).record).length) ≤
      peelStateBody G k (t + 1) off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr := by
    have h := peelStateBody_pack (G := G) (k := k) (t := t + 1) (off := off) (adjEdge := adjEdge)
      (adjNbr := adjNbr) (rem := rem) (deg := deg) (qBuf := qBuf) (recVert := recVert)
      (recOff := recOff) (recEdge := recEdge) (stPtr := stPtr)
      (qArr := qArr') (rvArr := rvArr.set t v)
      (roArr := roArr.set (t + 1) (recEdgesFlat (peelStep G k st).record).length) (reArr := eArr')
      hqL' (by rw [hst'_eq]; exact hqT') (by simp [hrvL])
      (by rw [hst'_eq, hst'_rec_len]; exact hrv_next) (by simp [hroL])
      (by rw [hst'_eq, hst'_rec_len]; exact hro_next) heL' (by rw [hst'_eq]; exact heT')
    simpa only [hst'_eq] using h
  have hstPtr_eq : (stPtr ↦ (peelStep G k st).record.length + (peelStep G k st).queue.length) ≤
      (stPtr ↦ ((peelStep G k)^[t + 1] (peelInit G k)).record.length +
        ((peelStep G k)^[t + 1] (peelInit G k)).queue.length) := by
    rw [hst'_eq]
  sep_apply hpack
  sep_apply hstPtr_eq
  sep_run

/-! ### Sub-procedure 2: main peeling `while` loop -/

/-- Main queue-based peeling loop: while `hd < mem[stPtr]`, runs one peeling iteration via `stepFn`
and increments `hd`. Returns `numRem = (peelRecord G k).length`. -/
wram_def peelLoop (stepFn : ℕ) (k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr) {
  hd := 0
  mem[recOff] := 0
  while hd < mem[stPtr] {
    _r := stepFn(hd, k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr)
    hd := hd + 1
  }
  return hd
}

/-- Specification of `peelLoop`: transforms the initial peeling state `(peelInit G k)` into
`peelRun G k`, writing `peeledVerts G k`, `peelRecord G k` (in CSR format), and returning
`(peelRecord G k).length`, in `O(G.n + G.m + 1)` steps. -/
def peelLoopSpec (w : ℕ) : Spec (Multigraph × ℕ) where
  pre := fun (G, k) args =>
    ⨆ (off : ℕ) (adjEdge : ℕ) (adjNbr : ℕ) (rem : ℕ) (deg : ℕ) (qBuf : ℕ)
      (recVert : ℕ) (recOff : ℕ) (recEdge : ℕ) (stPtr : ℕ) (qArr : List ℕ),
    ⌜args = [k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr] ∧
      G.IsValid ∧ qArr.length = G.n ∧ qArr.take (peelInit G k).queue.length = (peelInit G k).queue ∧
      G.n < 2 ^ w ∧ G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem (List.replicate G.n 1) *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.list qBuf qArr *
      Assn.block recVert G.n * Assn.block recOff (G.n + 1) * Assn.block recEdge G.m *
      (stPtr ↦ (peelInit G k).queue.length) * (stPtr + 1 ↦ 0)
  post := fun (G, k) args numRem =>
    ⨆ (off : ℕ) (adjEdge : ℕ) (adjNbr : ℕ) (rem : ℕ) (deg : ℕ) (qBuf : ℕ)
      (recVert : ℕ) (recOff : ℕ) (recEdge : ℕ) (stPtr : ℕ),
    let prec := peelRecord G k
    ⌜args = [k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr] ∧
      numRem = prec.length⌝ *
      Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem ((List.range G.n).map fun x => if x ∈ peeledVerts G k then 1 else 0) *
      Assn.block deg G.n * Assn.block qBuf G.n *
      Assn.list recVert (prec.map RemovalEntry.vertex) *
      Assn.block (recVert + prec.length) (G.n - prec.length) *
      Assn.list recOff (recOffsets prec) *
      Assn.block (recOff + (prec.length + 1)) (G.n - prec.length) *
      Assn.list recEdge (recEdgesFlat prec) *
      Assn.block (recEdge + (recEdgesFlat prec).length) (G.m - (recEdgesFlat prec).length) *
      Assn.block stPtr 2

theorem peelLoop_noRand (stepFn : ℕ) : (peelLoop stepFn).NoRand := by
  simp [peelLoop, Stmt.NoRand]

theorem peelLoop_meets {w : ℕ} {prog : Program} {fIdx stepFn : ℕ}
    (hp : prog.procs[fIdx]? = some (peelLoop stepFn))
    (hStep : Meets w prog stepFn ((peelLoopStepSpec w).withCost fun x _ =>
      95 * x.1.degree (((peelStep x.1 x.2.1)^[x.2.2] (peelInit x.1 x.2.1)).queue.headD 0) + 120)) :
    Meets w prog fIdx ((peelLoopSpec w).withCost fun x _ =>
      145 * x.1.n + 190 * x.1.m + 50) := by
  sep_enter ⟨G, k⟩ with hG hqLen hqTake hn hm h1
  sep_apply block_eq_iSup_pl recVert G.n
  sep_apply block_eq_iSup_pl recOff (G.n + 1)
  sep_apply block_eq_iSup_pl recEdge G.m
  have hrem0 : List.replicate G.n 1 =
      (List.range G.n).map fun x => if x ∈ (peelInit G k).remaining then 1 else 0 := by
    refine List.ext_getElem (by simp) fun x hx _ => ?_
    simp only [List.length_replicate] at hx
    simp [peelInit, hx]
  have hsum0 : ∑ u ∈ (peelInit G k).remaining, G.degree u = 2 * G.m := by
    simpa [peelInit] using sum_degree_eq_two_mul_m hG
  have hcard0 : (peelInit G k).remaining.card = G.n := by
    simp [peelInit]
  sep_step; sep_step
  have hpack0 : Assn.list off (incOffsets G) *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G) *
      Assn.list rem (List.replicate G.n 1) *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.list qBuf qArr * Assn.list recVert ys *
      Assn.list recOff (ys_1.set 0 0) * Assn.list recEdge ys_2 *
      (stPtr + 1 ↦ 0) ≤
      peelStateBody G k 0 off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr := by
    have h := peelStateBody_pack (G := G) (k := k) (t := 0) (off := off) (adjEdge := adjEdge)
      (adjNbr := adjNbr) (rem := rem) (deg := deg) (qBuf := qBuf) (recVert := recVert)
      (recOff := recOff) (recEdge := recEdge) (stPtr := stPtr)
      (qArr := qArr) (rvArr := ys) (roArr := ys_1.set 0 0) (reArr := ys_2)
      hqLen (by simpa [peelInit] using hqTake) h (by simp [peelInit]) (by simp [h_1]) (by
        simp only [Function.iterate_zero_apply, peelInit, List.length_nil]
        rw [List.take_add_one, List.take_zero, List.nil_append,
          List.getElem?_eq_getElem (by simp; omega), List.getElem_set_self]; rfl)
      h_2 (by simp [peelInit, recEdgesFlat])
    rw [Function.iterate_zero_apply, ← hrem0] at h
    simpa only [peelInit, recEdgesFlat, List.flatMap_nil, List.length_nil] using h
  sep_apply hpack0
  sep_while (fun (t : ℕ) =>
    let st := (peelStep G k)^[t] (peelInit G k)
    ⟨[k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr, t, 0],
      t ≤ G.n ∧ st.record.length = t ∧ PeelInv G k st,
      145 * st.remaining.card + 95 * (∑ u ∈ st.remaining, G.degree u) + 20,
      [peelStateBody G k t off adjEdge adjNbr rem deg qBuf recVert recOff recEdge stPtr,
       stPtr ↦ st.record.length + st.queue.length]⟩)
    (fun t => ((peelStep G k)^[t] (peelInit G k)).remaining.card)
    from 0 with t
  · set st := (peelStep G k)^[t] (peelInit G k)
    have ht_le : t ≤ G.n := hinv
    have hrec_t : st.record.length = t := hinv_1
    have hst_inv : PeelInv G k st := hinv_2
    have hq_ne : st.queue ≠ [] := by
      intro hnil; rw [hnil] at hcond; simp at hcond; omega
    obtain ⟨v, rest, hq_cons⟩ := List.exists_cons_of_ne_nil hq_ne
    have hhead_v : st.queue.headD 0 = v := by rw [hq_cons]; rfl
    have hv_rem : v ∈ st.remaining := hst_inv.queue_mem_rem v (by rw [hq_cons]; simp)
    have hrem_card : st.record.length + st.remaining.card = G.n := peelInv_rec_len_le hst_inv
    have hrem_pos : 1 ≤ st.remaining.card := Finset.card_pos.mpr ⟨v, hv_rem⟩
    have ht_lt : t < G.n := by omega
    have hst'_eq : (peelStep G k)^[t + 1] (peelInit G k) = peelStep G k st :=
      Function.iterate_succ_apply' (peelStep G k) t (peelInit G k)
    have hst'_inv : PeelInv G k ((peelStep G k)^[t + 1] (peelInit G k)) := by
      rw [hst'_eq]; exact peelStep_inv hG hst_inv
    have hst'_rec_len : ((peelStep G k)^[t + 1] (peelInit G k)).record.length = t + 1 := by
      rw [hst'_eq]; unfold peelStep; rw [hq_cons]; simp [hrec_t]
    have hst'_rem : ((peelStep G k)^[t + 1] (peelInit G k)).remaining = st.remaining.erase v := by
      rw [hst'_eq]; unfold peelStep; rw [hq_cons]
    have hcard_step : ((peelStep G k)^[t + 1] (peelInit G k)).remaining.card + 1 =
        st.remaining.card := by
      rw [hst'_rem, Finset.card_erase_of_mem hv_rem]; omega
    have hdeg_step : ∑ u ∈ st.remaining, G.degree u =
        ∑ u ∈ ((peelStep G k)^[t + 1] (peelInit G k)).remaining, G.degree u + G.degree v := by
      rw [hst'_rem]; exact sum_deg_erase hv_rem
    sep_step from (G, k, t)
    sep_step
    · dsimp only [st] at *; rw [hhead_v]; omega
    · dsimp only [st] at *; omega
  · have ht_le : t ≤ G.n := hinv
    have hrec_t : ((peelStep G k)^[t] (peelInit G k)).record.length = t := hinv_1
    have hq_nil : ((peelStep G k)^[t] (peelInit G k)).queue = [] := by
      cases hq : ((peelStep G k)^[t] (peelInit G k)).queue with
      | nil => rfl
      | cons a as => rw [hq] at hcond; simp at hcond; omega
    have hrun_eq : (peelStep G k)^[t] (peelInit G k) = peelRun G k :=
      peelRun_eq_of_iterate_queue_nil ht_le hq_nil
    have hrec_eq : ((peelStep G k)^[t] (peelInit G k)).record = peelRecord G k := by
      rw [hrun_eq]; rfl
    sep_apply peelStateBody_unpack_post ht_le hq_nil
    sep_run
    · rw [← hrec_eq]; exact hrec_t.symm
  · rw [Function.iterate_zero_apply, mul_comm]
    have hzero : ((peelInit G k).record.length + (peelInit G k).queue.length) =
        (peelInit G k).queue.length := by simp [peelInit]
    rw [hzero]
    refine Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits ?_)
    rw [hcard0, hsum0]; omega
  · exact peelInit_inv hG k

/-! ### Sub-procedure 3: build degrees and incidence CSR -/

/-- Compute vertex degrees and build the undirected incidence CSR arrays (`off`, `adjEdge`,
`adjNbr`), consuming the scratch write-cursor array `cur`. -/
wram_def peelBuildCSR (degFn offFn fillFn : ℕ) (e, n, m, deg, off, cur, adjEdge, adjNbr) {
  _r1 := degFn(e, m, deg)
  _r2 := offFn(deg, n, off, cur)
  _r3 := fillFn(e, m, cur, adjEdge, adjNbr)
  return 0
}

/-- Specification of `peelBuildCSR`: computes degrees and undirected incidence CSR in
`O(G.n + G.m + 1)` steps. -/
def peelBuildCSRSpec (w : ℕ) : Spec Multigraph where
  pre := fun G args => ⨆ (e : ℕ) (deg : ℕ) (off : ℕ) (cur : ℕ) (adjEdge : ℕ) (adjNbr : ℕ),
    ⌜args = [e, G.n, G.m, deg, off, cur, adjEdge, adjNbr] ∧
      G.IsValid ∧ 2 * G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list deg (List.replicate G.n 0) *
      Assn.block off (G.n + 1) * Assn.block cur G.n *
      Assn.block adjEdge (2 * G.m) * Assn.block adjNbr (2 * G.m)
  post := fun G args r => ⨆ (e : ℕ) (deg : ℕ) (off : ℕ) (cur : ℕ) (adjEdge : ℕ) (adjNbr : ℕ),
    ⌜args = [e, G.n, G.m, deg, off, cur, adjEdge, adjNbr] ∧ r = 0⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.list off (incOffsets G) * Assn.block cur G.n *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G)

theorem peelBuildCSR_noRand (degFn offFn fillFn : ℕ) :
    (peelBuildCSR degFn offFn fillFn).NoRand := by
  simp [peelBuildCSR, Stmt.NoRand]

theorem peelBuildCSR_meets {w : ℕ} {prog : Program} {fIdx degFn offFn fillFn : ℕ}
    (hp : prog.procs[fIdx]? = some (peelBuildCSR degFn offFn fillFn))
    (hDeg : Meets w prog degFn ((computeDegreesSpec w).withCost fun G _ => 55 * G.m + 20))
    (hOff : Meets w prog offFn ((buildIncOffsetsSpec w).withCost fun G _ => 40 * G.n + 30))
    (hFill : Meets w prog fillFn ((fillIncidenceSpec w).withCost fun G _ => 95 * G.m + 20)) :
    Meets w prog fIdx ((peelBuildCSRSpec w).withCost fun G _ => 40 * G.n + 150 * G.m + 100) := by
  sep_enter G with hG hm2 h1
  sep_step from G
  sep_step from G
  sep_step from G
  sep_run

/-! ### Composed procedure: `peelGraph` (Lemma 6.1(2), heap discipline) -/

/-- **Lemma 6.1(2)** removal procedure in the heap discipline.
Allocates `7 * n + 8 * m + 6` cells from `h`:
* `h`: `rem` (`0/1` indicator of `peeledVerts G k`, length `n`)
* `h + n`: `recVert` (`(peelRecord G k).map RemovalEntry.vertex`, length `numRem`)
* `h + 2 * n`: `recOff` (`recOffsets (peelRecord G k)`, length `numRem + 1`)
* `h + 3 * n + 1`: `recEdge` (`recEdgesFlat (peelRecord G k)`, length `totalSaved`)
* `h + 3 * n + m + 1`: `eOut` (`edgeCells (peeledGraph G k).edges`, length `2 * m'`)
* `h + 3 * n + 3 * m + 1`: `keepOut` (`keptEdgeIndices G (peeledVerts G k)`, length `m'`)
* `h + 3 * n + 4 * m + 1`: 2-word header `[numRem, m']`
Returns the new heap pointer `h + 7 * n + 8 * m + 6`. -/
wram_def peelGraph (csrFn initFn loopFn extFn : ℕ) (e, n, m, k, h) {
  rem := h
  recVert := rem + n
  recOff := recVert + n
  recEdge := recOff + (n + 1)
  eOut := recEdge + m
  keepOut := eOut + (m + m)
  hdr := keepOut + m
  deg := hdr + 2
  off := deg + n
  cur := off + (n + 1)
  adjEdge := cur + n
  adjNbr := adjEdge + (m + m)
  qBuf := adjNbr + (m + m)
  stPtr := qBuf + n
  _r1 := csrFn(e, n, m, deg, off, cur, adjEdge, adjNbr)
  tl := initFn(deg, n, k, rem, qBuf)
  mem[stPtr] := tl
  mem[stPtr + 1] := 0
  numRem := loopFn(k, off, adjEdge, adjNbr, rem, deg, qBuf, recVert, recOff, recEdge, stPtr)
  m' := extFn(e, m, rem, eOut, keepOut)
  mem[hdr] := numRem
  mem[hdr + 1] := m'
  return stPtr + 2
}

/-- Specification of `peelGraph` (**Lemma 6.1(2)**) in the heap discipline: computes `V' =
peeledVerts G k`, `peelRecord G k`, `G' = peeledGraph G k` (with `G'.edges.Sublist G.edges`),
and `keptEdgeIndices G V'` in `O(G.n + G.m + 1)` steps. -/
def peelGraphSpec (w : ℕ) : Spec (Multigraph × ℕ) where
  pre := fun (G, k) args => ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, G.n, G.m, k, h] ∧ G.IsValid ∧ 1 ≤ k ∧
      k + 1 < 2 ^ w ∧ h + (7 * G.n + 8 * G.m + 6) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) * Assn.free h (2 ^ w - h)
  post := fun (G, k) args h' => ⨆ (e : ℕ) (h : ℕ),
    let V' := peeledVerts G k
    let G' := peeledGraph G k
    let prec := peelRecord G k
    ⌜args = [e, G.n, G.m, k, h] ∧ h' = h + (7 * G.n + 8 * G.m + 6) ∧
      V' ⊆ Finset.range G.n ∧ G'.edges.Sublist G.edges ∧
      (∀ v ∈ V', k + 1 ≤ G'.degree v) ∧
      (V'.Nonempty → 2 ≤ V'.card ∧ k * V'.card ≤ 2 * G'.m ∧ V'.card ≤ G'.m)⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list h ((List.range G.n).map fun x => if x ∈ V' then 1 else 0) *
      Assn.list (h + G.n) (prec.map RemovalEntry.vertex) *
      Assn.list (h + 2 * G.n) (recOffsets prec) *
      Assn.list (h + (3 * G.n + 1)) (recEdgesFlat prec) *
      Assn.list (h + (3 * G.n + G.m + 1)) (edgeCells G'.edges) *
      Assn.list (h + (3 * G.n + 3 * G.m + 1)) (keptEdgeIndices G V') *
      (h + (3 * G.n + 4 * G.m + 1) ↦ prec.length) *
      (h + (3 * G.n + 4 * G.m + 2) ↦ G'.m) *
      Assn.free (h + (7 * G.n + 8 * G.m + 6)) (2 ^ w - (h + (7 * G.n + 8 * G.m + 6)))

theorem peelGraph_noRand (csrFn initFn loopFn extFn : ℕ) :
    (peelGraph csrFn initFn loopFn extFn).NoRand := by
  simp [peelGraph, Stmt.NoRand]

private theorem free_carve_pair {h r : ℕ} :
    Assn.free h (2 + r) = (h ↦ 0) * (h + 1 ↦ 0) * Assn.free (h + 2) r := by
  rw [Assn.free_add, show (2 : ℕ) = 1 + 1 from rfl]
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]

private theorem split_free_peelGraph {h n m w : ℕ} (hle : h + (7 * n + 8 * m + 6) ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) ≤
      Assn.block h n *
      Assn.block (h + n) n *
      Assn.block (h + 2 * n) (n + 1) *
      Assn.block (h + (3 * n + 1)) m *
      Assn.block (h + (3 * n + m + 1)) (2 * m) *
      Assn.block (h + (3 * n + 3 * m + 1)) m *
      (h + (3 * n + 4 * m + 1) ↦ 0) *
      (h + (3 * n + 4 * m + 2) ↦ 0) *
      Assn.list (h + (3 * n + 4 * m + 3)) (List.replicate n 0) *
      Assn.block (h + (4 * n + 4 * m + 3)) (n + 1) *
      Assn.block (h + (5 * n + 4 * m + 4)) n *
      Assn.block (h + (6 * n + 4 * m + 4)) (2 * m) *
      Assn.block (h + (6 * n + 6 * m + 4)) (2 * m) *
      Assn.block (h + (6 * n + 8 * m + 4)) n *
      (h + (7 * n + 8 * m + 4) ↦ 0) *
      (h + (7 * n + 8 * m + 5) ↦ 0) *
      Assn.free (h + (7 * n + 8 * m + 6)) (2 ^ w - (h + (7 * n + 8 * m + 6))) := by
  have h0 : 2 ^ w - h = n + (n + ((n + 1) + (m + (2 * m + (m + (2 +
      (n + ((n + 1) + (n + (2 * m + (2 * m + (n + (2 + (2 ^ w - (h + (7 * n + 8 * m + 6)))))))))))))))) := by
    omega
  rw [h0, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add,
    free_carve_pair, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add,
    Assn.free_add, free_carve_pair]
  rw [show h + n + n = h + 2 * n by omega,
    show h + 2 * n + (n + 1) = h + (3 * n + 1) by omega,
    show h + (3 * n + 1) + m = h + (3 * n + m + 1) by omega,
    show h + (3 * n + m + 1) + 2 * m = h + (3 * n + 3 * m + 1) by omega,
    show h + (3 * n + 3 * m + 1) + m = h + (3 * n + 4 * m + 1) by omega,
    show h + (3 * n + 4 * m + 1) + 1 = h + (3 * n + 4 * m + 2) by omega,
    show h + (3 * n + 4 * m + 1) + 2 = h + (3 * n + 4 * m + 3) by omega,
    show h + (3 * n + 4 * m + 3) + n = h + (4 * n + 4 * m + 3) by omega,
    show h + (4 * n + 4 * m + 3) + (n + 1) = h + (5 * n + 4 * m + 4) by omega,
    show h + (5 * n + 4 * m + 4) + n = h + (6 * n + 4 * m + 4) by omega,
    show h + (6 * n + 4 * m + 4) + 2 * m = h + (6 * n + 6 * m + 4) by omega,
    show h + (6 * n + 6 * m + 4) + 2 * m = h + (6 * n + 8 * m + 4) by omega,
    show h + (6 * n + 8 * m + 4) + n = h + (7 * n + 8 * m + 4) by omega,
    show h + (7 * n + 8 * m + 4) + 1 = h + (7 * n + 8 * m + 5) by omega,
    show h + (7 * n + 8 * m + 4) + 2 = h + (7 * n + 8 * m + 6) by omega]
  simp only [← mul_assoc]
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le
      (Assn.list_le_block List.length_replicate)
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      le_rfl) le_rfl) le_rfl)
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
      le_rfl) le_rfl) le_rfl

/-- **Lemma 6.1(2)** (`peelGraph`): exact cost `230 * G.n + 420 * G.m + 350`. -/
theorem peelGraph_meets {w : ℕ} {prog : Program} {fIdx csrFn initFn loopFn extFn : ℕ}
    (hp : prog.procs[fIdx]? = some (peelGraph csrFn initFn loopFn extFn))
    (hCSR : Meets w prog csrFn ((peelBuildCSRSpec w).withCost fun G _ => 40 * G.n + 150 * G.m + 100))
    (hInit : Meets w prog initFn ((initPeelQueueSpec w).withCost fun x _ => 45 * x.1.n + 30))
    (hLoop : Meets w prog loopFn ((peelLoopSpec w).withCost fun x _ => 145 * x.1.n + 190 * x.1.m + 50))
    (hExt : Meets w prog extFn ((extractInducedSpec w).withCost fun x _ => 80 * x.1.m + 30)) :
    Meets w prog fIdx ((peelGraphSpec w).withCost fun x _ => 230 * x.1.n + 420 * x.1.m + 350) := by
  sep_enter ⟨G, k⟩ with hG hk hk1 hh h2
  have h2a := lemma_6_1_part2a hG hk
  have hV_sub := h2a.1
  have hG'_sub := h2a.2.1
  have hdeg_ge := h2a.2.2.1
  have hne_prop := h2a.2.2.2
  have hfit_n : G.n < 2 ^ w := by omega
  have hfit_m : G.m < 2 ^ w := by omega
  have hfit_2m : 2 * G.m < 2 ^ w := by omega
  have hfit_1 : 1 < 2 ^ w := by omega
  sep_apply split_free_peelGraph (h := h) (n := G.n) (m := G.m) (w := w) (by omega)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from G
  sep_step from (G, k) with hqLen hqTake
  sep_step; sep_step
  sep_step from (G, k)
  sep_step from (G, peeledVerts G k)
  subst hnumRem hm'
  sep_run
  · rw [mul_left_comm]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    repeat' apply Assn.NoDebt.mul
    all_goals first
      | exact Assn.noDebt_list _ _
      | exact Assn.noDebt_block _ _
      | (apply Assn.noDebt_credits; omega)

/-! ### Module -/

/-- Module containing the composed Lemma 6.1(2) removal procedures. -/
def peelMod : Module String := ⟨[
  ("peelLoopStep", fun idx => peelLoopStep (idx "peelScanVertex")),
  ("peelLoop", fun idx => peelLoop (idx "peelLoopStep")),
  ("peelBuildCSR", fun idx =>
    peelBuildCSR (idx "computeDegrees") (idx "buildIncOffsets") (idx "fillIncidence")),
  ("peelGraph", fun idx =>
    peelGraph (idx "peelBuildCSR") (idx "initPeelQueue") (idx "peelLoop") (idx "extractInduced"))
]⟩

theorem peelMod_noRand : peelMod.NoRand := by
  unfold peelMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact fun idx => peelLoopStep_noRand _
  · exact fun idx => peelLoop_noRand _
  · exact fun idx => peelBuildCSR_noRand _ _ _
  · exact fun idx => peelGraph_noRand _ _ _ _

end Arboricity.Full
