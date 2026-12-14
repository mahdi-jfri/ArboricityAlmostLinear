module

public import Arboricity.Add.ProgScanCount
public import Arboricity.Add.ProgScanFind
public import Arboricity.Add.ProgSpec
public import WordRAM.Module

/-!
# Final scan procedure (Sections 4.1 and 4.4)

This file assembles the four passes of `ProgScanCount.lean` and `ProgScanFind.lean` into the
complete final scan procedure of Section 4.1:

* `finalScanSpace n = 3 * n + 2`: heap words used by the final scan (output buffer of `n + 2`
  words, block-size array of `n` words, internal-edge count array of `n` words).
* `finalScanProc`: counts `|b|` and `e_G(b)` for every block `b < n`, finds the smallest
  violating block `bad` if any exists, writes `1 :: blockVertsList` or `[0]` as `Assn.seq h out`,
  and returns `h + finalScanSpace n`.
* `finalScanProc_meets` and `finalScanMod_meets`: prove that the output matches
  `finalScan G k st` (hence `IsFinalScanResult G k st` and `AddOut`) in `O(n + m + 1)` time with
  explicit word-size-independent constants.
* `finalScanMod`: `WordRAM.Module String` packaging the six deterministic procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-! ### Linking `firstBad` with `finalScan` -/

/-- When `b ∉ st.blocks G`, its vertex set is empty and has `0` induced edges. -/
private theorem inducedEdges_blockVerts_eq_zero_of_not_mem {G : Multigraph} {st : State}
    {b : ℕ} (hb : b ∉ st.blocks G) : G.inducedEdges (st.blockVerts G b) = 0 := by
  have hempty : st.blockVerts G b = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases State.mem_blockVerts_iff.mp hv with ⟨hvlt, rfl⟩
    exact hb (State.mem_blocks_iff.mpr ⟨v, hvlt, rfl⟩)
  rw [hempty, inducedEdges_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hin
  rcases Multigraph.isInside_iff.mp hin with ⟨_, _, h1, _⟩
  exact Finset.notMem_empty _ h1

/-- Membership in the violating-block filter of `finalScan` is equivalent to the array test
`b < G.n ∧ k * (sz[b] - 1) < cnt[b]`. -/
private theorem mem_finalScan_bad_iff {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    (hblk : ∀ v < G.n, st.blk v < G.n) {b : ℕ} :
    b ∈ (st.blocks G).filter (fun b =>
      k * ((st.blockVerts G b).card - 1) < G.inducedEdges (st.blockVerts G b)) ↔
    b < G.n ∧
      k * ((blockSizeList G.n st.blk G.n).getD b 0 - 1) <
        (blockEdgeCountList G st.blk G.m).getD b 0 := by
  constructor
  · intro hb
    have hf := Finset.mem_filter.mp hb
    rcases State.mem_blocks_iff.mp hf.1 with ⟨v, hv, rfl⟩
    have hblt : st.blk v < G.n := hblk v hv
    refine ⟨hblt, ?_⟩
    have hsz_lt : st.blk v < (blockSizeList G.n st.blk G.n).length := by
      rw [blockSizeList_length]; exact hblt
    have hcnt_lt : st.blk v < (blockEdgeCountList G st.blk G.m).length := by
      rw [blockEdgeCountList_length]; exact hblt
    rw [List.getD_eq_getElem _ _ hsz_lt, List.getD_eq_getElem _ _ hcnt_lt,
      blockSizeList_end_getElem G st hblt, blockEdgeCountList_end_getElem hG st hblt]
    exact hf.2
  · rintro ⟨hblt, hlt⟩
    have hsz_lt : b < (blockSizeList G.n st.blk G.n).length := by
      rw [blockSizeList_length]; exact hblt
    have hcnt_lt : b < (blockEdgeCountList G st.blk G.m).length := by
      rw [blockEdgeCountList_length]; exact hblt
    rw [List.getD_eq_getElem _ _ hsz_lt, List.getD_eq_getElem _ _ hcnt_lt,
      blockSizeList_end_getElem G st hblt, blockEdgeCountList_end_getElem hG st hblt] at hlt
    have hmem : b ∈ st.blocks G := by
      by_contra hnot
      rw [inducedEdges_blockVerts_eq_zero_of_not_mem hnot] at hlt
      omega
    exact Finset.mem_filter.mpr ⟨hmem, hlt⟩

/-- If `firstBad < G.n`, then `finalScan G k st` returns `.inl (st.blockVerts G bad)`. -/
theorem finalScan_eq_inl_of_firstBad_lt {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    (hblk : ∀ v < G.n, st.blk v < G.n)
    (hlt : firstBad G.n k (blockSizeList G.n st.blk G.n) (blockEdgeCountList G st.blk G.m) G.n < G.n) :
    finalScan G k st =
      .inl (st.blockVerts G
        (firstBad G.n k (blockSizeList G.n st.blk G.n) (blockEdgeCountList G st.blk G.m) G.n)) := by
  let bad := firstBad G.n k (blockSizeList G.n st.blk G.n) (blockEdgeCountList G st.blk G.m) G.n
  have hspec := firstBad_lt_spec le_rfl hlt
  have hmem : bad ∈ (st.blocks G).filter (fun b =>
      k * ((st.blockVerts G b).card - 1) < G.inducedEdges (st.blockVerts G b)) :=
    (mem_finalScan_bad_iff hG hblk).mpr ⟨hspec.1, hspec.2.1⟩
  have hne : ((st.blocks G).filter (fun b =>
      k * ((st.blockVerts G b).card - 1) < G.inducedEdges (st.blockVerts G b))).Nonempty :=
    ⟨bad, hmem⟩
  have hmin : ((st.blocks G).filter (fun b =>
      k * ((st.blockVerts G b).card - 1) < G.inducedEdges (st.blockVerts G b))).min' hne = bad := by
    apply le_antisymm
    · exact Finset.min'_le _ bad hmem
    · apply Finset.le_min'
      intro b hb
      have hb' := (mem_finalScan_bad_iff hG hblk).mp hb
      by_contra hlt_b
      have hle := hspec.2.2 b (by omega)
      omega
  unfold finalScan
  simp only [hne, ↓reduceDIte, hmin]
  rfl

/-- If `firstBad = G.n`, then `finalScan G k st` returns `.inr st.col`. -/
theorem finalScan_eq_inr_of_firstBad_eq {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    (hblk : ∀ v < G.n, st.blk v < G.n)
    (heq : firstBad G.n k (blockSizeList G.n st.blk G.n) (blockEdgeCountList G st.blk G.m) G.n = G.n) :
    finalScan G k st = .inr st.col := by
  have hall := (firstBad_eq_n_iff le_rfl).mp heq
  have hnotne : ¬ ((st.blocks G).filter (fun b =>
      k * ((st.blockVerts G b).card - 1) < G.inducedEdges (st.blockVerts G b))).Nonempty := by
    rintro ⟨b, hb⟩
    have hb' := (mem_finalScan_bad_iff hG hblk).mp hb
    have hle := hall b hb'.1
    omega
  unfold finalScan
  simp only [hnotne, ↓reduceDIte]

/-! ### Combined final scan procedure -/

/-- Heap space (in words) used by `finalScanProc`: `n + 2` for output, `n` for block sizes, and
`n` for internal-edge counts. -/
def finalScanSpace (n : ℕ) : ℕ :=
  3 * n + 2

/-- Combined final scan procedure (Sections 4.1 and 4.4): counts `|b|` and `e_G(b)`, tests
`e_G(b) > k(|b| - 1)`, writes `1 :: blockVerts` or `[0]` at `h`, and returns `h + 3 * n + 2`. -/
wram_def finalScanProc (szProc : ℕ) (edgeProc : ℕ) (findProc : ℕ) (writeProc : ℕ)
    (e, n, m, k, blkAddr, h) {
  szAddr := h + (n + 2)
  cntAddr := szAddr + n
  _t1 := szProc(n, blkAddr, szAddr)
  _t2 := edgeProc(e, m, blkAddr, cntAddr)
  bad := findProc(n, k, szAddr, cntAddr)
  if bad < n {
    _t3 := writeProc(n, blkAddr, bad, h)
  } else {
    mem[h] := 1
    mem[h + 1] := 0
  }
  return cntAddr + n
}

theorem finalScanProc_noRand (szProc edgeProc findProc writeProc : ℕ) :
    (finalScanProc szProc edgeProc findProc writeProc).NoRand := by
  simp [finalScanProc, Stmt.NoRand]

/-- Input for `finalScanProc`. -/
structure FinalScanInput where
  /-- The valid multigraph `G`. -/
  G : Multigraph
  /-- The number of colors `k`. -/
  k : ℕ
  /-- The final state after the recursive call. -/
  st : State
  /-- Address of `edgeCells G.edges`. -/
  eAddr : ℕ
  /-- Address of the block-name array `(List.range G.n).map st.blk`. -/
  blkAddr : ℕ
  /-- Heap pointer where the output `AddOut` is written. -/
  h : ℕ

/-- Specification of `finalScanProc` (without cost): writes `out` at `h` satisfying
`AddOut (finalScan G k st) out` and returns `h + finalScanSpace G.n`. -/
def finalScanSpec (w : ℕ) : Spec FinalScanInput where
  pre x args :=
    ⌜args = [x.eAddr, x.G.n, x.G.m, x.k, x.blkAddr, x.h] ∧
      x.G.IsValid ∧
      (∀ v < x.G.n, x.st.blk v < x.G.n) ∧
      x.h + finalScanSpace x.G.n < 2 ^ w ∧
      x.G.n + 2 < 2 ^ w ∧
      2 * x.G.m < 2 ^ w ∧
      x.k * x.G.n < 2 ^ w ∧
      2 < 2 ^ w⌝ *
    Assn.list x.eAddr (edgeCells x.G.edges) *
    Assn.list x.blkAddr ((List.range x.G.n).map x.st.blk) *
    Assn.free x.h (2 ^ w - x.h)
  post x args v := ⨆ out : List ℕ,
    ⌜args = [x.eAddr, x.G.n, x.G.m, x.k, x.blkAddr, x.h] ∧
      v = x.h + finalScanSpace x.G.n ∧
      x.h + out.length + 1 ≤ v ∧
      AddOut (finalScan x.G x.k x.st) out⌝ *
    Assn.list x.eAddr (edgeCells x.G.edges) *
    Assn.list x.blkAddr ((List.range x.G.n).map x.st.blk) *
    Assn.seq x.h out *
    Assn.free v (2 ^ w - v)

private theorem free_split_scan {w h n : ℕ} (hfit : h + finalScanSpace n < 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      Assn.free h (n + 2) *
      Assn.free (h + (n + 2)) n *
      Assn.free (h + (n + 2) + n) n *
      Assn.free (h + (n + 2) + n + n) (2 ^ w - (h + (n + 2) + n + n)) := by
  unfold finalScanSpace at hfit
  have h1 : 2 ^ w - h = (n + 2) + (n + (n + (2 ^ w - (h + (n + 2) + n + n)))) := by omega
  rw [h1, Assn.free_add' h (n + 2), Assn.free_add' (h + (n + 2)) n,
    Assn.free_add' (h + (n + 2) + n) n, ← mul_assoc, ← mul_assoc]

private theorem free_split_zero_out (h n : ℕ) :
    Assn.free h (n + 2) = (h ↦ 0) * (h + 1 ↦ 0) * Assn.free (h + 2) n := by
  have h1 : n + 2 = (n + 1) + 1 := by omega
  rw [h1, Assn.free_succ, Assn.free_succ, mul_assoc]

private theorem seq_zero_out (h : ℕ) :
    (h ↦ 1) * (h + 1 ↦ 0) = Assn.seq h [0] := by
  simp [Assn.seq, Assn.list]

theorem finalScanProc_meets {w : ℕ} {p : Program}
    {f szProc edgeProc findProc writeProc : ℕ}
    (hp : p.procs[f]? = some (finalScanProc szProc edgeProc findProc writeProc))
    (hsz : Meets w p szProc ((scanBlockSizesSpec w).withCost fun x _ => 45 * x.n + 30))
    (hedge : Meets w p edgeProc ((scanBlockEdgesSpec w).withCost fun x _ => 80 * x.G.m + 30))
    (hfind : Meets w p findProc ((scanFindBadSpec w).withCost fun x _ => 75 * x.n + 35))
    (hwrite : Meets w p writeProc ((scanWriteBlockSpec w).withCost fun x _ => 65 * x.n + 45)) :
    Meets w p f ((finalScanSpec w).withCost fun x _ => 200 * x.G.n + 90 * x.G.m + 200) := by
  sep_enter x with hG hblk hfit hn2 hm2 hkn h2
  have hspace : finalScanSpace x.G.n = 3 * x.G.n + 2 := rfl
  sep_apply free_split_scan hfit
  sep_step
  subst hszAddr
  sep_step
  subst hcntAddr
  let szIn : ScanSizesInput := ⟨x.G.n, x.st.blk, x.blkAddr, x.h + (x.G.n + 2)⟩
  sep_step from szIn
  dsimp only [szIn]
  let edgeIn : ScanEdgesInput := ⟨x.G, x.st.blk, x.eAddr, x.blkAddr, x.h + (x.G.n + 2) + x.G.n⟩
  sep_step from edgeIn
  dsimp only [edgeIn]
  let szL := blockSizeList x.G.n x.st.blk x.G.n
  let cntL := blockEdgeCountList x.G x.st.blk x.G.m
  have hsz_len : szL.length = x.G.n := blockSizeList_length x.G.n x.st.blk x.G.n
  have hcnt_len : cntL.length = x.G.n := blockEdgeCountList_length x.G x.st.blk x.G.m
  have hlim : ∀ b < x.G.n, x.k * (szL.getD b 0 - 1) < 2 ^ w := by
    intro b hb
    have hblt : b < szL.length := by omega
    rw [List.getD_eq_getElem _ _ hblt]
    have hle : szL[b]'hblt ≤ x.G.n := blockSizeList_getElem_le x.G.n x.st.blk x.G.n b hb
    have hmul : x.k * (szL[b]'hblt - 1) ≤ x.k * x.G.n := Nat.mul_le_mul_left x.k (by omega)
    exact lt_of_le_of_lt hmul hkn
  let findIn : ScanFindInput :=
    ⟨x.G.n, x.k, szL, cntL, x.h + (x.G.n + 2), x.h + (x.G.n + 2) + x.G.n⟩
  sep_step from findIn
  dsimp only [findIn] at hbad ⊢
  subst hbad
  sep_step
  · let bad := firstBad x.G.n x.k szL cntL x.G.n
    have hbad_lt : bad < x.G.n := hcond
    let writeIn : ScanWriteInput := ⟨x.G.n, x.st.blk, x.blkAddr, bad, x.h⟩
    have hwrite_fit : writeIn.outAddr + writeIn.n + 2 ≤ 2 ^ w := by dsimp only [writeIn]; omega
    sep_step from writeIn
    dsimp only [writeIn]
    have hlen_le : (blockVertsList x.st.blk bad x.G.n).length ≤ x.G.n :=
      blockVertsList_length_le x.st.blk bad x.G.n
    have hfs : finalScan x.G x.k x.st = .inl (x.st.blockVerts x.G bad) :=
      finalScan_eq_inl_of_firstBad_lt hG hblk hbad_lt
    have hout : AddOut (finalScan x.G x.k x.st) (1 :: blockVertsList x.st.blk bad x.G.n) := by
      rw [hfs]
      exact ⟨blockVertsList x.st.blk bad x.G.n, blockVertsList_nodup x.st.blk bad x.G.n,
        blockVertsList_toFinset x.G x.st bad, rfl⟩
    sep_step
  · have hfb_le : firstBad x.G.n x.k szL cntL x.G.n ≤ x.G.n :=
      firstBad_le x.G.n x.k szL cntL x.G.n le_rfl
    have hfb_eq : firstBad x.G.n x.k szL cntL x.G.n = x.G.n := by omega
    have hfs : finalScan x.G x.k x.st = .inr x.st.col :=
      finalScan_eq_inr_of_firstBad_eq hG hblk hfb_eq
    have hout : AddOut (finalScan x.G x.k x.st) [0] := by
      rw [hfs]; rfl
    sep_apply free_split_zero_out x.h x.G.n
    sep_step
    sep_step
    sep_step
    sep_apply seq_zero_out x.h
    sep_step

/-- Explicit word-size-independent cost of the final scan (`O(n + m + 1)`). -/
def finalScanCost (n m : ℕ) : ℕ :=
  200 * n + 90 * m + 200

/-! ### Split-output variant (`finalScanAt`) for top-level Theorem 4 -/

/-- Final scan with a pre-reserved output buffer `outAddr` (`n + 2` zeroed cells) and scratch
heap `hp` (`2 * n` zeroed cells for block sizes and internal-edge counts), returning `hp + 2 * n`. -/
wram_def finalScanAt (szProc : ℕ) (edgeProc : ℕ) (findProc : ℕ) (writeProc : ℕ)
    (e, n, m, k, blkAddr, outAddr, hp) {
  cntAddr := hp + n
  _t1 := szProc(n, blkAddr, hp)
  _t2 := edgeProc(e, m, blkAddr, cntAddr)
  bad := findProc(n, k, hp, cntAddr)
  if bad < n {
    _t3 := writeProc(n, blkAddr, bad, outAddr)
  } else {
    mem[outAddr] := 1
    mem[outAddr + 1] := 0
  }
  return cntAddr + n
}

theorem finalScanAt_noRand (szProc edgeProc findProc writeProc : ℕ) :
    (finalScanAt szProc edgeProc findProc writeProc).NoRand := by
  simp [finalScanAt, Stmt.NoRand]

/-- Input for `finalScanAt`. -/
structure FinalScanAtInput where
  G : Multigraph
  k : ℕ
  st : State
  eAddr : ℕ
  blkAddr : ℕ
  outAddr : ℕ
  hp : ℕ

/-- Specification of `finalScanAt`: writes `AddOut (finalScan G k st) out` into the reserved
buffer `outAddr` (`n + 2` free cells), uses `2 * n` free cells at `hp`, and returns `hp + 2 * n`. -/
def finalScanAtSpec (w : ℕ) : Spec FinalScanAtInput where
  pre x args :=
    ⌜args = [x.eAddr, x.G.n, x.G.m, x.k, x.blkAddr, x.outAddr, x.hp] ∧
      x.G.IsValid ∧
      (∀ v < x.G.n, x.st.blk v < x.G.n) ∧
      x.outAddr + x.G.n + 2 ≤ 2 ^ w ∧
      x.hp + 2 * x.G.n < 2 ^ w ∧
      x.G.n + 2 < 2 ^ w ∧
      2 * x.G.m < 2 ^ w ∧
      x.k * x.G.n < 2 ^ w ∧
      2 < 2 ^ w⌝ *
    Assn.list x.eAddr (edgeCells x.G.edges) *
    Assn.list x.blkAddr ((List.range x.G.n).map x.st.blk) *
    Assn.free x.outAddr (x.G.n + 2) *
    Assn.free x.hp (2 ^ w - x.hp)
  post x args v := ⨆ out : List ℕ,
    ⌜args = [x.eAddr, x.G.n, x.G.m, x.k, x.blkAddr, x.outAddr, x.hp] ∧
      v = x.hp + 2 * x.G.n ∧
      out.length ≤ x.G.n + 1 ∧
      AddOut (finalScan x.G x.k x.st) out⌝ *
    Assn.list x.eAddr (edgeCells x.G.edges) *
    Assn.list x.blkAddr ((List.range x.G.n).map x.st.blk) *
    Assn.seq x.outAddr out *
    Assn.free v (2 ^ w - v)

private theorem free_split_scan_at {w hp n : ℕ} (hfit : hp + 2 * n < 2 ^ w) :
    Assn.free hp (2 ^ w - hp) =
      Assn.free hp n *
      Assn.free (hp + n) n *
      Assn.free (hp + n + n) (2 ^ w - (hp + n + n)) := by
  have h1 : 2 ^ w - hp = n + (n + (2 ^ w - (hp + n + n))) := by omega
  rw [h1, Assn.free_add' hp n, Assn.free_add' (hp + n) n, ← mul_assoc]

theorem finalScanAt_meets {w : ℕ} {p : Program}
    {f szProc edgeProc findProc writeProc : ℕ}
    (hp_proc : p.procs[f]? = some (finalScanAt szProc edgeProc findProc writeProc))
    (hsz : Meets w p szProc ((scanBlockSizesSpec w).withCost fun x _ => 45 * x.n + 30))
    (hedge : Meets w p edgeProc ((scanBlockEdgesSpec w).withCost fun x _ => 80 * x.G.m + 30))
    (hfind : Meets w p findProc ((scanFindBadSpec w).withCost fun x _ => 75 * x.n + 35))
    (hwrite : Meets w p writeProc ((scanWriteBlockSpec w).withCost fun x _ => 65 * x.n + 45)) :
    Meets w p f ((finalScanAtSpec w).withCost fun x _ => finalScanCost x.G.n x.G.m) := by
  sep_enter x with hG hblk houtFit hhpFit hn2 hm2 hkn h2
  sep_apply free_split_scan_at hhpFit
  sep_step
  subst hcntAddr
  let szIn : ScanSizesInput := ⟨x.G.n, x.st.blk, x.blkAddr, x.hp⟩
  sep_step from szIn
  dsimp only [szIn]
  let edgeIn : ScanEdgesInput := ⟨x.G, x.st.blk, x.eAddr, x.blkAddr, x.hp + x.G.n⟩
  sep_step from edgeIn
  dsimp only [edgeIn]
  let szL := blockSizeList x.G.n x.st.blk x.G.n
  let cntL := blockEdgeCountList x.G x.st.blk x.G.m
  have hsz_len : szL.length = x.G.n := blockSizeList_length x.G.n x.st.blk x.G.n
  have hcnt_len : cntL.length = x.G.n := blockEdgeCountList_length x.G x.st.blk x.G.m
  have hlim : ∀ b < x.G.n, x.k * (szL.getD b 0 - 1) < 2 ^ w := by
    intro b hb
    have hblt : b < szL.length := by omega
    rw [List.getD_eq_getElem _ _ hblt]
    have hle : szL[b]'hblt ≤ x.G.n := blockSizeList_getElem_le x.G.n x.st.blk x.G.n b hb
    have hmul : x.k * (szL[b]'hblt - 1) ≤ x.k * x.G.n := Nat.mul_le_mul_left x.k (by omega)
    exact lt_of_le_of_lt hmul hkn
  let findIn : ScanFindInput := ⟨x.G.n, x.k, szL, cntL, x.hp, x.hp + x.G.n⟩
  sep_step from findIn
  dsimp only [findIn] at hbad ⊢
  subst hbad
  sep_step
  · let bad := firstBad x.G.n x.k szL cntL x.G.n
    have hbad_lt : bad < x.G.n := hcond
    let writeIn : ScanWriteInput := ⟨x.G.n, x.st.blk, x.blkAddr, bad, x.outAddr⟩
    have hwrite_fit : writeIn.outAddr + writeIn.n + 2 ≤ 2 ^ w := by dsimp only [writeIn]; omega
    sep_step from writeIn
    dsimp only [writeIn]
    have hlen_le : (blockVertsList x.st.blk bad x.G.n).length ≤ x.G.n :=
      blockVertsList_length_le x.st.blk bad x.G.n
    have hfs : finalScan x.G x.k x.st = .inl (x.st.blockVerts x.G bad) :=
      finalScan_eq_inl_of_firstBad_lt hG hblk hbad_lt
    have hout : AddOut (finalScan x.G x.k x.st) (1 :: blockVertsList x.st.blk bad x.G.n) := by
      rw [hfs]
      exact ⟨blockVertsList x.st.blk bad x.G.n, blockVertsList_nodup x.st.blk bad x.G.n,
        blockVertsList_toFinset x.G x.st bad, rfl⟩
    have hcost : finalScanCost x.G.n x.G.m = 200 * x.G.n + 90 * x.G.m + 200 := rfl
    sep_step
  · have hfb_le : firstBad x.G.n x.k szL cntL x.G.n ≤ x.G.n :=
      firstBad_le x.G.n x.k szL cntL x.G.n le_rfl
    have hfb_eq : firstBad x.G.n x.k szL cntL x.G.n = x.G.n := by omega
    have hfs : finalScan x.G x.k x.st = .inr x.st.col :=
      finalScan_eq_inr_of_firstBad_eq hG hblk hfb_eq
    have hout : AddOut (finalScan x.G x.k x.st) [0] := by
      rw [hfs]; rfl
    have hcost : finalScanCost x.G.n x.G.m = 200 * x.G.n + 90 * x.G.m + 200 := rfl
    sep_apply free_split_zero_out x.outAddr x.G.n
    sep_step
    sep_step
    sep_step
    sep_apply seq_zero_out x.outAddr
    sep_step

/-! ### Module for the final scan -/

/-- Module containing the final scan procedures and their four helper passes. -/
def finalScanMod : Module String where
  procs :=
    [ ("add_scan_sizes", fun _ => scanBlockSizes),
      ("add_scan_edges", fun _ => scanBlockEdges),
      ("add_scan_find", fun _ => scanFindBad),
      ("add_scan_write", fun _ => scanWriteBlock),
      ("add_final_scan", fun idx =>
        finalScanProc (idx "add_scan_sizes") (idx "add_scan_edges")
          (idx "add_scan_find") (idx "add_scan_write")),
      ("add_final_scan_at", fun idx =>
        finalScanAt (idx "add_scan_sizes") (idx "add_scan_edges")
          (idx "add_scan_find") (idx "add_scan_write")) ]

theorem finalScanMod_noRand : finalScanMod.NoRand := by
  intro q hq idx
  simp only [finalScanMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact scanBlockSizes_noRand
  · exact scanBlockEdges_noRand
  · exact scanFindBad_noRand
  · exact scanWriteBlock_noRand
  · exact finalScanProc_noRand _ _ _ _
  · exact finalScanAt_noRand _ _ _ _

theorem finalScanMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : finalScanMod.Placed p idx) :
    Meets w p (idx "add_final_scan")
      ((finalScanSpec w).withCost fun x _ => finalScanCost x.G.n x.G.m) ∧
    Meets w p (idx "add_final_scan_at")
      ((finalScanAtSpec w).withCost fun x _ => finalScanCost x.G.n x.G.m) := by
  have hsz := scanBlockSizes_meets (w := w)
    (hpl "add_scan_sizes" (fun _ => scanBlockSizes) (by simp [finalScanMod]))
  have hedge := scanBlockEdges_meets (w := w)
    (hpl "add_scan_edges" (fun _ => scanBlockEdges) (by simp [finalScanMod]))
  have hfind := scanFindBad_meets (w := w)
    (hpl "add_scan_find" (fun _ => scanFindBad) (by simp [finalScanMod]))
  have hwrite := scanWriteBlock_meets (w := w)
    (hpl "add_scan_write" (fun _ => scanWriteBlock) (by simp [finalScanMod]))
  refine ⟨finalScanProc_meets
      (hpl "add_final_scan"
        (fun idx => finalScanProc (idx "add_scan_sizes") (idx "add_scan_edges")
          (idx "add_scan_find") (idx "add_scan_write"))
        (by simp [finalScanMod])) hsz hedge hfind hwrite,
    finalScanAt_meets
      (hpl "add_final_scan_at"
        (fun idx => finalScanAt (idx "add_scan_sizes") (idx "add_scan_edges")
          (idx "add_scan_find") (idx "add_scan_write"))
        (by simp [finalScanMod])) hsz hedge hfind hwrite⟩

end Arboricity.Add
