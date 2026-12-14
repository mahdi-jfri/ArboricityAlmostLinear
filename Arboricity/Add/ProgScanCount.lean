module

public import Arboricity.Add.FinalScan
public import Arboricity.Star.ProgDefs
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts

/-!
# Final scan counting procedures (Sections 4.1 and 4.4)

This file implements and verifies the two counting passes of the final scan:

* `scanBlockSizes (n, blkAddr, szAddr)`: scans vertices `0 .. n - 1` and counts the size `|b|`
  of each block `b < n` into the initially zeroed array `sz` at `szAddr` in `O(n + 1)` time.
* `scanBlockEdges (e, m, blkAddr, cntAddr)`: scans edges `0 .. m - 1` of `G` and counts the
  internal edges `e_G(b)` of each block `b < n` into the initially zeroed array `cnt` at `cntAddr`
  in `O(m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-! ### Counting block sizes (`|b|`) -/

/-- Partial block-size histogram after scanning vertices `0, …, i - 1`: entry `b` holds the
number of vertices `v < i` with `blk v = b`. -/
def blockSizeList (n : ℕ) (blk : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range n).map fun b => ((Finset.range i).filter fun v => blk v = b).card

theorem blockSizeList_length (n : ℕ) (blk : ℕ → ℕ) (i : ℕ) :
    (blockSizeList n blk i).length = n := by
  simp [blockSizeList]

theorem blockSizeList_zero (n : ℕ) (blk : ℕ → ℕ) :
    blockSizeList n blk 0 = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [blockSizeList]
  · intro b hb _
    simp [blockSizeList]

theorem blockSizeList_getElem (n : ℕ) (blk : ℕ → ℕ) (i b : ℕ) (hb : b < n) :
    (blockSizeList n blk i)[b]'(by rw [blockSizeList_length]; exact hb) =
      ((Finset.range i).filter fun v => blk v = b).card := by
  simp [blockSizeList]

theorem blockSizeList_getElem_le (n : ℕ) (blk : ℕ → ℕ) (i b : ℕ) (hb : b < n) :
    (blockSizeList n blk i)[b]'(by rw [blockSizeList_length]; exact hb) ≤ i := by
  rw [blockSizeList_getElem n blk i b hb]
  calc ((Finset.range i).filter fun v => blk v = b).card
      ≤ (Finset.range i).card := Finset.card_filter_le _ _
    _ = i := Finset.card_range i

theorem blockSizeList_set (n : ℕ) (blk : ℕ → ℕ) {i : ℕ} (hb : blk i < n) :
    (blockSizeList n blk i).set (blk i)
      ((blockSizeList n blk i)[blk i]'(by rw [blockSizeList_length]; exact hb) + 1) =
    blockSizeList n blk (i + 1) := by
  apply List.ext_getElem
  · simp [blockSizeList_length]
  · intro b hb1 _
    rw [List.length_set, blockSizeList_length] at hb1
    rw [List.getElem_set]
    rw [blockSizeList_getElem n blk (i + 1) b hb1]
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases heq : blk i = b
    · subst heq
      simp only [↓reduceIte]
      rw [blockSizeList_getElem n blk i (blk i) hb, Finset.card_insert_of_notMem (by simp)]
    · simp only [heq, ↓reduceIte]
      rw [blockSizeList_getElem n blk i b hb1]

theorem blockSizeList_end_getElem (G : Multigraph) (st : State) {b : ℕ} (hb : b < G.n) :
    (blockSizeList G.n st.blk G.n)[b]'(by rw [blockSizeList_length]; exact hb) =
      (st.blockVerts G b).card := by
  rw [blockSizeList_getElem G.n st.blk G.n b hb]
  rfl

/-- Scan vertices `0 .. n - 1` and count each block's vertex count into `szAddr`. -/
wram_def scanBlockSizes (n, blkAddr, szAddr) {
  for v in 0 .. n {
    b := mem[blkAddr + v]
    mem[szAddr + b] := mem[szAddr + b] + 1
  }
  return 0
}

theorem scanBlockSizes_noRand : scanBlockSizes.NoRand := by
  simp [scanBlockSizes, forRange, forUp, Stmt.NoRand]

/-- Input for `scanBlockSizes`. -/
structure ScanSizesInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Block-name map `blk`. -/
  blk : ℕ → ℕ
  /-- Address of the block-name array. -/
  blkAddr : ℕ
  /-- Address of the zeroed size array of length `n`. -/
  szAddr : ℕ

/-- Specification of `scanBlockSizes`: populates `szAddr` with `blockSizeList n blk n`. -/
def scanBlockSizesSpec (w : ℕ) : Spec ScanSizesInput where
  pre x args :=
    ⌜args = [x.n, x.blkAddr, x.szAddr] ∧
      (∀ v < x.n, x.blk v < x.n) ∧
      x.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list x.blkAddr ((List.range x.n).map x.blk) *
    Assn.free x.szAddr x.n
  post x args v :=
    ⌜args = [x.n, x.blkAddr, x.szAddr] ∧ v = 0⌝ *
    Assn.list x.blkAddr ((List.range x.n).map x.blk) *
    Assn.list x.szAddr (blockSizeList x.n x.blk x.n)

theorem scanBlockSizes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanBlockSizes) :
    Meets w p f ((scanBlockSizesSpec w).withCost fun x _ => 45 * x.n + 30) := by
  sep_enter x with hblk hn h1
  sep_apply (show Assn.free x.szAddr x.n = Assn.list x.szAddr (blockSizeList x.n x.blk 0) by
    rw [Assn.free, blockSizeList_zero])
  sep_for (fun v (b0 : ℕ) =>
    ⟨[x.n, x.blkAddr, x.szAddr, v, b0], v ≤ x.n, 35 * (x.n - v) + 15,
      [Assn.list x.blkAddr ((List.range x.n).map x.blk),
       Assn.list x.szAddr (blockSizeList x.n x.blk v)]⟩) with b0
  · have hb_lt : x.blk v < x.n := hblk v hhi
    have hsz_len : (blockSizeList x.n x.blk v).length = x.n := blockSizeList_length x.n x.blk v
    have hblk_len : ((List.range x.n).map x.blk).length = x.n := by simp
    have hget : ((List.range x.n).map x.blk)[v]'(by rw [hblk_len]; exact hhi) = x.blk v := by simp
    have hsz_le : (blockSizeList x.n x.blk v)[x.blk v]'(by rw [hsz_len]; exact hb_lt) < x.n := by
      have hle := blockSizeList_getElem_le x.n x.blk v (x.blk v) hb_lt
      omega
    sep_step
    rw [hget] at hb
    subst hb
    sep_run
    exact blockSizeList_set x.n x.blk hb_lt
  · sep_run

/-! ### Counting internal edges (`e_G(b)`) -/

/-- Partial internal-edge histogram after scanning edges `0, …, i - 1`: entry `b` holds the
number of edges `j < i` with both endpoints in block `b`. -/
def blockEdgeCountList (G : Multigraph) (blk : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range G.n).map fun b => ((Finset.range i).filter fun j => edgeInsideBlock G blk b j).card

theorem blockEdgeCountList_length (G : Multigraph) (blk : ℕ → ℕ) (i : ℕ) :
    (blockEdgeCountList G blk i).length = G.n := by
  simp [blockEdgeCountList]

theorem blockEdgeCountList_zero (G : Multigraph) (blk : ℕ → ℕ) :
    blockEdgeCountList G blk 0 = List.replicate G.n 0 := by
  apply List.ext_getElem
  · simp [blockEdgeCountList]
  · intro b hb _
    simp [blockEdgeCountList]

theorem blockEdgeCountList_getElem (G : Multigraph) (blk : ℕ → ℕ) (i b : ℕ) (hb : b < G.n) :
    (blockEdgeCountList G blk i)[b]'(by rw [blockEdgeCountList_length]; exact hb) =
      ((Finset.range i).filter fun j => edgeInsideBlock G blk b j).card := by
  simp [blockEdgeCountList]

theorem blockEdgeCountList_getElem_le (G : Multigraph) (blk : ℕ → ℕ) (i b : ℕ) (hb : b < G.n) :
    (blockEdgeCountList G blk i)[b]'(by rw [blockEdgeCountList_length]; exact hb) ≤ i := by
  rw [blockEdgeCountList_getElem G blk i b hb]
  calc ((Finset.range i).filter fun j => edgeInsideBlock G blk b j).card
      ≤ (Finset.range i).card := Finset.card_filter_le _ _
    _ = i := Finset.card_range i

theorem blockEdgeCountList_step_eq {G : Multigraph} {blk : ℕ → ℕ} {j : ℕ} (hj : j < G.m)
    (heq : blk (Star.edgeFst G j) = blk (Star.edgeSnd G j))
    (hblt : blk (Star.edgeFst G j) < G.n) :
    (blockEdgeCountList G blk j).set (blk (Star.edgeFst G j))
      ((blockEdgeCountList G blk j)[blk (Star.edgeFst G j)]'(by rw [blockEdgeCountList_length]; exact hblt) + 1) =
    blockEdgeCountList G blk (j + 1) := by
  have he : G.edges[j]? = some (Star.edgeFst G j, Star.edgeSnd G j) := by
    have hm : j < G.edges.length := hj
    simp only [Star.edgeFst, Star.edgeSnd, List.getElem?_eq_getElem hm, Option.map_some,
      Option.getD_some, Prod.mk.eta]
  apply List.ext_getElem
  · simp [blockEdgeCountList_length]
  · intro b hb1 _
    rw [List.length_set, blockEdgeCountList_length] at hb1
    rw [List.getElem_set]
    rw [blockEdgeCountList_getElem G blk (j + 1) b hb1]
    rw [Finset.range_add_one, Finset.filter_insert]
    have hiff : edgeInsideBlock G blk b j ↔ blk (Star.edgeFst G j) = b := by
      rw [edgeInsideBlock_iff]
      constructor
      · rintro ⟨e, he', h1, _⟩
        rw [he] at he'; cases he'; exact h1
      · intro h1
        exact ⟨_, he, h1, heq.symm.trans h1⟩
    by_cases hcond : blk (Star.edgeFst G j) = b
    · subst hcond
      have hin : edgeInsideBlock G blk (blk (Star.edgeFst G j)) j := hiff.mpr rfl
      simp only [hin, ↓reduceIte]
      rw [blockEdgeCountList_getElem G blk j (blk (Star.edgeFst G j)) hblt,
        Finset.card_insert_of_notMem (by simp)]
    · have hnotin : ¬ edgeInsideBlock G blk b j := fun h => hcond (hiff.mp h)
      simp only [hcond, hnotin, ↓reduceIte]
      rw [blockEdgeCountList_getElem G blk j b hb1]

theorem blockEdgeCountList_step_ne {G : Multigraph} {blk : ℕ → ℕ} {j : ℕ} (hj : j < G.m)
    (hne : blk (Star.edgeFst G j) ≠ blk (Star.edgeSnd G j)) :
    blockEdgeCountList G blk j = blockEdgeCountList G blk (j + 1) := by
  have he : G.edges[j]? = some (Star.edgeFst G j, Star.edgeSnd G j) := by
    have hm : j < G.edges.length := hj
    simp only [Star.edgeFst, Star.edgeSnd, List.getElem?_eq_getElem hm, Option.map_some,
      Option.getD_some, Prod.mk.eta]
  apply List.ext_getElem
  · simp [blockEdgeCountList_length]
  · intro b hb _
    rw [blockEdgeCountList_length] at hb
    rw [blockEdgeCountList_getElem G blk j b hb,
      blockEdgeCountList_getElem G blk (j + 1) b hb,
      Finset.range_add_one, Finset.filter_insert]
    have hnot : ¬ edgeInsideBlock G blk b j := by
      rw [edgeInsideBlock_iff]
      rintro ⟨e, he', h1, h2⟩
      rw [he] at he'; cases he'
      exact hne (h1.trans h2.symm)
    simp [hnot]

theorem blockEdgeCountList_end_getElem {G : Multigraph} (hG : G.IsValid) (st : State)
    {b : ℕ} (hb : b < G.n) :
    (blockEdgeCountList G st.blk G.m)[b]'(by rw [blockEdgeCountList_length]; exact hb) =
      G.inducedEdges (st.blockVerts G b) := by
  rw [blockEdgeCountList_getElem G st.blk G.m b hb, inducedEdges_eq_card_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun _ => edgeInsideBlock_iff_isInside_blockVerts hG

/-- Scan edges `0 .. m - 1` and count each block's internal edges into `cntAddr`. -/
wram_def scanBlockEdges (e, m, blkAddr, cntAddr) {
  for j in 0 .. m {
    p := 2 * j
    u := mem[e + p]
    v := mem[e + (p + 1)]
    bu := mem[blkAddr + u]
    bv := mem[blkAddr + v]
    if bu == bv {
      mem[cntAddr + bu] := mem[cntAddr + bu] + 1
    } else {
      skip
    }
  }
  return 0
}

theorem scanBlockEdges_noRand : scanBlockEdges.NoRand := by
  simp [scanBlockEdges, forRange, forUp, Stmt.NoRand]

/-- Input for `scanBlockEdges`. -/
structure ScanEdgesInput where
  /-- The valid multigraph `G`. -/
  G : Multigraph
  /-- Block-name map `blk`. -/
  blk : ℕ → ℕ
  /-- Address of `edgeCells G.edges`. -/
  eAddr : ℕ
  /-- Address of the block-name array. -/
  blkAddr : ℕ
  /-- Address of the zeroed edge-count array of length `G.n`. -/
  cntAddr : ℕ

/-- Specification of `scanBlockEdges`: populates `cntAddr` with `blockEdgeCountList G blk G.m`. -/
def scanBlockEdgesSpec (w : ℕ) : Spec ScanEdgesInput where
  pre x args :=
    ⌜args = [x.eAddr, x.G.m, x.blkAddr, x.cntAddr] ∧
      x.G.IsValid ∧
      (∀ v < x.G.n, x.blk v < x.G.n) ∧
      2 * x.G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list x.eAddr (edgeCells x.G.edges) *
    Assn.list x.blkAddr ((List.range x.G.n).map x.blk) *
    Assn.free x.cntAddr x.G.n
  post x args v :=
    ⌜args = [x.eAddr, x.G.m, x.blkAddr, x.cntAddr] ∧ v = 0⌝ *
    Assn.list x.eAddr (edgeCells x.G.edges) *
    Assn.list x.blkAddr ((List.range x.G.n).map x.blk) *
    Assn.list x.cntAddr (blockEdgeCountList x.G x.blk x.G.m)

theorem scanBlockEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanBlockEdges) :
    Meets w p f ((scanBlockEdgesSpec w).withCost fun x _ => 80 * x.G.m + 30) := by
  sep_enter x with hG hblk hm h2
  sep_apply (show Assn.free x.cntAddr x.G.n = Assn.list x.cntAddr (blockEdgeCountList x.G x.blk 0) by
    rw [Assn.free, blockEdgeCountList_zero])
  sep_for (fun j (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[x.eAddr, x.G.m, x.blkAddr, x.cntAddr, j, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      j ≤ x.G.m, 70 * (x.G.m - j) + 15,
      [Assn.list x.eAddr (edgeCells x.G.edges),
       Assn.list x.blkAddr ((List.range x.G.n).map x.blk),
       Assn.list x.cntAddr (blockEdgeCountList x.G x.blk j)]⟩) with ⟨p0, u0, v0, bu0, bv0⟩
  · have hec_len : (edgeCells x.G.edges).length = 2 * x.G.m := Star.length_edgeCells_multigraph x.G
    have hblk_len : ((List.range x.G.n).map x.blk).length = x.G.n := by simp
    have hcnt_len : (blockEdgeCountList x.G x.blk j).length = x.G.n :=
      blockEdgeCountList_length x.G x.blk j
    have hu_lt : Star.edgeFst x.G j < x.G.n := Star.edgeFst_lt hG hhi
    have hv_lt : Star.edgeSnd x.G j < x.G.n := Star.edgeSnd_lt hG hhi
    have hbu_lt : x.blk (Star.edgeFst x.G j) < x.G.n := hblk _ hu_lt
    have hbv_lt : x.blk (Star.edgeSnd x.G j) < x.G.n := hblk _ hv_lt
    have hge_even : (edgeCells x.G.edges)[2 * j]'(by rw [hec_len]; omega) = Star.edgeFst x.G j :=
      Star.edgeCells_getElem_even hhi
    have hge_odd : (edgeCells x.G.edges)[2 * j + 1]'(by rw [hec_len]; omega) = Star.edgeSnd x.G j :=
      Star.edgeCells_getElem_odd hhi
    have hcnt_le :
        (blockEdgeCountList x.G x.blk j)[x.blk (Star.edgeFst x.G j)]'(by rw [hcnt_len]; exact hbu_lt) < x.G.m := by
      have hle := blockEdgeCountList_getElem_le x.G x.blk j (x.blk (Star.edgeFst x.G j)) hbu_lt
      omega
    sep_step
    sep_step
    rw [hge_even] at hu
    subst hu
    sep_step
    rw [hge_odd] at hv
    subst hv
    sep_step
    simp only [List.getElem_map, List.getElem_range] at hbu
    subst hbu
    sep_step
    simp only [List.getElem_map, List.getElem_range] at hbv
    subst hbv
    sep_step
    · sep_run
      exact blockEdgeCountList_step_eq hhi hcond hbu_lt
    · sep_run
      exact blockEdgeCountList_step_ne hhi hcond
  · sep_run

end Arboricity.Add
