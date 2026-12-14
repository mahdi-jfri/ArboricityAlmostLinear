module

public import Arboricity.Add.FinalScan
public import WordRAM.Syntax
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts

/-!
# Final scan search and output procedures (Sections 4.1 and 4.4)

This file implements and verifies the remaining two passes of the final scan:

* `scanFindBad (n, k, szAddr, cntAddr)`: scans `b = 0 .. n - 1` and returns the smallest `b < n`
  with `k * (sz[b] - 1) < cnt[b]`, or `n` if no such block exists, in `O(n + 1)` time.
* `scanWriteBlock (n, blkAddr, bad, outAddr)`: scans vertices `0 .. n - 1` and writes
  `1 :: l` as a length-prefixed sequence `Assn.seq outAddr (1 :: l)` where `l` is the list of
  vertices in block `bad` in increasing order, in `O(n + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Finding the first violating block -/

/-- Smallest index `b < i` satisfying `k * (sz.getD b 0 - 1) < cnt.getD b 0`, or `n` if none. -/
def firstBad (n k : ℕ) (sz cnt : List ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 =>
    let prev := firstBad n k sz cnt i
    if prev = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0 then i else prev

theorem firstBad_le (n k : ℕ) (sz cnt : List ℕ) (i : ℕ) (hi : i ≤ n) :
    firstBad n k sz cnt i ≤ n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    unfold firstBad
    dsimp only
    split_ifs
    · omega
    · exact ih (by omega)

theorem firstBad_eq_n_iff {n k : ℕ} {sz cnt : List ℕ} {i : ℕ} (hi : i ≤ n) :
    firstBad n k sz cnt i = n ↔ ∀ b < i, cnt.getD b 0 ≤ k * (sz.getD b 0 - 1) := by
  induction i with
  | zero => simp [firstBad]
  | succ i ih =>
    unfold firstBad
    dsimp only
    have ih' := ih (by omega)
    by_cases hprev : firstBad n k sz cnt i = n
    · by_cases hlt : k * (sz.getD i 0 - 1) < cnt.getD i 0
      · have hite : (if firstBad n k sz cnt i = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0
            then i else firstBad n k sz cnt i) = i := by
          simp only [hprev, hlt, and_self, ↓reduceIte]
        rw [hite]
        constructor
        · intro h; omega
        · intro hall; have := hall i (by omega); omega
      · have hite : (if firstBad n k sz cnt i = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0
            then i else firstBad n k sz cnt i) = firstBad n k sz cnt i := by
          simp only [hprev, hlt, and_false, ↓reduceIte]
        rw [hite]
        constructor
        · intro _ b hb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbi | rfl
          · exact ih'.mp hprev b hbi
          · omega
        · intro _; exact hprev
    · have hite : (if firstBad n k sz cnt i = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0
          then i else firstBad n k sz cnt i) = firstBad n k sz cnt i := by
        simp only [hprev, false_and, ↓reduceIte]
      rw [hite]
      constructor
      · intro h; exact absurd h hprev
      · intro hall
        exact absurd (ih'.mpr fun b hb => hall b (by omega)) hprev

theorem firstBad_lt_spec {n k : ℕ} {sz cnt : List ℕ} {i : ℕ} (hi : i ≤ n)
    (hlt : firstBad n k sz cnt i < n) :
    firstBad n k sz cnt i < i ∧
    k * (sz.getD (firstBad n k sz cnt i) 0 - 1) < cnt.getD (firstBad n k sz cnt i) 0 ∧
    ∀ b < firstBad n k sz cnt i, cnt.getD b 0 ≤ k * (sz.getD b 0 - 1) := by
  induction i with
  | zero => simp [firstBad] at hlt
  | succ i ih =>
    unfold firstBad at hlt ⊢
    dsimp only at hlt ⊢
    by_cases hcond : firstBad n k sz cnt i = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0
    · have hite : (if firstBad n k sz cnt i = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0
          then i else firstBad n k sz cnt i) = i := by
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      rw [hite]
      exact ⟨by omega, hcond.2, (firstBad_eq_n_iff (by omega)).mp hcond.1⟩
    · have hite : (if firstBad n k sz cnt i = n ∧ k * (sz.getD i 0 - 1) < cnt.getD i 0
          then i else firstBad n k sz cnt i) = firstBad n k sz cnt i := by
        simp only [hcond, ↓reduceIte]
      rw [hite] at hlt ⊢
      have hrec := ih (by omega) hlt
      exact ⟨by omega, hrec.2.1, hrec.2.2⟩

/-- Scan blocks `0 .. n - 1` and return the smallest `b` with `k * (sz[b] - 1) < cnt[b]`, or `n`. -/
wram_def scanFindBad (n, k, szAddr, cntAddr) {
  ans := n
  for b in 0 .. n {
    s := mem[szAddr + b]
    c := mem[cntAddr + b]
    lim := k * (s - 1)
    if ans == n {
      if lim < c {
        ans := b
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return ans
}

theorem scanFindBad_noRand : scanFindBad.NoRand := by
  simp [scanFindBad, forRange, forUp, Stmt.NoRand]

/-- Input for `scanFindBad`. -/
structure ScanFindInput where
  /-- Number of blocks/vertices `n`. -/
  n : ℕ
  /-- Number of colors `k`. -/
  k : ℕ
  /-- Block-size array of length `n`. -/
  sz : List ℕ
  /-- Internal-edge count array of length `n`. -/
  cnt : List ℕ
  /-- Address of `sz`. -/
  szAddr : ℕ
  /-- Address of `cnt`. -/
  cntAddr : ℕ

/-- Specification of `scanFindBad`: returns `firstBad n k sz cnt n`. -/
def scanFindBadSpec (w : ℕ) : Spec ScanFindInput where
  pre x args :=
    ⌜args = [x.n, x.k, x.szAddr, x.cntAddr] ∧
      x.sz.length = x.n ∧ x.cnt.length = x.n ∧
      (∀ b < x.n, x.k * (x.sz.getD b 0 - 1) < 2 ^ w) ∧
      x.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list x.szAddr x.sz *
    Assn.list x.cntAddr x.cnt
  post x args v :=
    ⌜args = [x.n, x.k, x.szAddr, x.cntAddr] ∧ v = firstBad x.n x.k x.sz x.cnt x.n⌝ *
    Assn.list x.szAddr x.sz *
    Assn.list x.cntAddr x.cnt

theorem scanFindBad_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanFindBad) :
    Meets w p f ((scanFindBadSpec w).withCost fun x _ => 75 * x.n + 35) := by
  sep_enter x with hsz hcnt hlim hn h1
  sep_step
  sep_for (fun b (t : ℕ × ℕ × ℕ) =>
    ⟨[x.n, x.k, x.szAddr, x.cntAddr, firstBad x.n x.k x.sz x.cnt b, b, t.1, t.2.1, t.2.2],
      b ≤ x.n, 60 * (x.n - b) + 15,
      [Assn.list x.szAddr x.sz, Assn.list x.cntAddr x.cnt]⟩) with ⟨s0, c0, lim0⟩
  · have hbsz : b < x.sz.length := by omega
    have hbcnt : b < x.cnt.length := by omega
    have hget_sz : x.sz[b]'hbsz = x.sz.getD b 0 := (List.getD_eq_getElem x.sz 0 hbsz).symm
    have hget_cnt : x.cnt[b]'hbcnt = x.cnt.getD b 0 := (List.getD_eq_getElem x.cnt 0 hbcnt).symm
    have hlim_b : x.k * (x.sz.getD b 0 - 1) < 2 ^ w := hlim b hhi
    have hfb_le : firstBad x.n x.k x.sz x.cnt b ≤ x.n := firstBad_le x.n x.k x.sz x.cnt b (by omega)
    sep_step
    rw [hget_sz] at hs
    subst hs
    sep_step
    rw [hget_cnt] at hc
    subst hc
    sep_step
    subst hlim_1
    sep_step
    · sep_step
      · sep_run
        simp only [firstBad, hcond, hcond_1, and_self, ↓reduceIte]
      · sep_run
        have hnot : ¬ (x.k * (x.sz.getD b 0 - 1) < x.cnt.getD b 0) := by omega
        simp only [firstBad, hnot, and_false, ↓reduceIte]
    · sep_run
      simp only [firstBad, hcond, false_and, ↓reduceIte]
  · have hfb_le : firstBad x.n x.k x.sz x.cnt x.n ≤ x.n := firstBad_le x.n x.k x.sz x.cnt x.n le_rfl
    sep_run

/-! ### Writing a violating block as `Assn.seq outAddr (1 :: l)` -/

/-- Vertices `v < i` belonging to block `bad`, in increasing order. -/
def blockVertsList (blk : ℕ → ℕ) (bad : ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun v => decide (blk v = bad)

theorem blockVertsList_zero (blk : ℕ → ℕ) (bad : ℕ) :
    blockVertsList blk bad 0 = [] := rfl

theorem blockVertsList_succ (blk : ℕ → ℕ) (bad v : ℕ) :
    blockVertsList blk bad (v + 1) =
      if blk v = bad then blockVertsList blk bad v ++ [v] else blockVertsList blk bad v := by
  unfold blockVertsList
  rw [List.range_succ, List.filter_append]
  by_cases h : blk v = bad
  · simp [h]
  · simp [h]

theorem blockVertsList_length_le (blk : ℕ → ℕ) (bad i : ℕ) :
    (blockVertsList blk bad i).length ≤ i := by
  unfold blockVertsList
  calc ((List.range i).filter _).length ≤ (List.range i).length := List.length_filter_le _ _
    _ = i := List.length_range

theorem blockVertsList_nodup (blk : ℕ → ℕ) (bad i : ℕ) :
    (blockVertsList blk bad i).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem blockVertsList_toFinset (G : Multigraph) (st : State) (bad : ℕ) :
    (blockVertsList st.blk bad G.n).toFinset = st.blockVerts G bad := by
  ext v
  simp [blockVertsList, State.blockVerts]

/-- Write `1 :: blockVertsList blk bad n` as a length-prefixed sequence at `outAddr`. -/
wram_def scanWriteBlock (n, blkAddr, bad, outAddr) {
  mem[outAddr + 1] := 1
  len := 1
  for v in 0 .. n {
    b := mem[blkAddr + v]
    if b == bad {
      mem[outAddr + (len + 1)] := v
      len := len + 1
    } else {
      skip
    }
  }
  mem[outAddr] := len
  return 0
}

theorem scanWriteBlock_noRand : scanWriteBlock.NoRand := by
  simp [scanWriteBlock, forRange, forUp, Stmt.NoRand]

/-- Input for `scanWriteBlock`. -/
structure ScanWriteInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Block-name map `blk`. -/
  blk : ℕ → ℕ
  /-- Address of the block-name array. -/
  blkAddr : ℕ
  /-- Violating block identifier. -/
  bad : ℕ
  /-- Output address with `n + 2` free cells. -/
  outAddr : ℕ

/-- Specification of `scanWriteBlock`: writes `Assn.seq outAddr (1 :: blockVertsList blk bad n)`. -/
def scanWriteBlockSpec (w : ℕ) : Spec ScanWriteInput where
  pre x args :=
    ⌜args = [x.n, x.blkAddr, x.bad, x.outAddr] ∧
      x.outAddr + x.n + 2 ≤ 2 ^ w ∧
      x.n + 2 < 2 ^ w ∧ x.bad < 2 ^ w⌝ *
    Assn.list x.blkAddr ((List.range x.n).map x.blk) *
    Assn.free x.outAddr (x.n + 2)
  post x args v :=
    ⌜args = [x.n, x.blkAddr, x.bad, x.outAddr] ∧ v = 0⌝ *
    Assn.list x.blkAddr ((List.range x.n).map x.blk) *
    Assn.seq x.outAddr (1 :: blockVertsList x.blk x.bad x.n)

private theorem free_split_two (a n : ℕ) :
    Assn.free a (n + 2) = (a ↦ 0) * (a + 1 ↦ 0) * Assn.free (a + 2) n := by
  have h1 : n + 2 = (n + 1) + 1 := by omega
  rw [h1, Assn.free_succ, Assn.free_succ, mul_assoc]

private theorem list_one_concat (a : ℕ) (l : List ℕ) (v : ℕ) :
    Assn.list (a + 1) (1 :: l) * (a + (1 + l.length + 1) ↦ v) =
      Assn.list (a + 1) (1 :: (l ++ [v])) := by
  have hlen : (1 :: l).length = 1 + l.length := by simp; omega
  have haddr : a + 1 + (1 :: l).length = a + (1 + l.length + 1) := by rw [hlen]; omega
  rw [← haddr, ← Assn.list_concat]
  rfl

private theorem seq_of_one_list (a : ℕ) (l : List ℕ) :
    (a ↦ 1 + l.length) * Assn.list (a + 1) (1 :: l) = Assn.seq a (1 :: l) := by
  simp [Assn.seq, Nat.add_comm]

theorem scanWriteBlock_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanWriteBlock) :
    Meets w p f ((scanWriteBlockSpec w).withCost fun x _ => 65 * x.n + 45) := by
  sep_enter x with hout hn hbad
  sep_apply free_split_two x.outAddr x.n
  sep_step
  sep_step
  sep_apply (show (x.outAddr + 1 ↦ 1) = Assn.list (x.outAddr + 1) (1 :: blockVertsList x.blk x.bad 0) by
    simp [blockVertsList_zero])
  sep_apply (show Assn.free (x.outAddr + 2) x.n =
      Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad 0).length + 1))
        (x.n - (blockVertsList x.blk x.bad 0).length) by
    simp [blockVertsList_zero])
  sep_for (fun v (b0 : ℕ) =>
    ⟨[x.n, x.blkAddr, x.bad, x.outAddr, 1 + (blockVertsList x.blk x.bad v).length, v, b0],
      v ≤ x.n, 50 * (x.n - v) + 25,
      [Assn.list x.blkAddr ((List.range x.n).map x.blk),
       (x.outAddr ↦ 0),
       Assn.list (x.outAddr + 1) (1 :: blockVertsList x.blk x.bad v),
       Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad v).length + 1))
         (x.n - (blockVertsList x.blk x.bad v).length)]⟩) with b0
  · have hlen_le : (blockVertsList x.blk x.bad v).length ≤ v :=
      blockVertsList_length_le x.blk x.bad v
    have hblk_len : ((List.range x.n).map x.blk).length = x.n := by simp
    have hget : ((List.range x.n).map x.blk)[v]'(by rw [hblk_len]; exact hhi) = x.blk v := by simp
    sep_step
    rw [hget] at hb
    subst hb
    sep_step
    · have hsub : x.n - (blockVertsList x.blk x.bad v).length =
          (x.n - ((blockVertsList x.blk x.bad v).length + 1)) + 1 := by omega
      sep_apply (show Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad v).length + 1))
            (x.n - (blockVertsList x.blk x.bad v).length) =
          (x.outAddr + (1 + (blockVertsList x.blk x.bad v).length + 1) ↦ 0) *
          Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad v).length + 1) + 1)
            (x.n - ((blockVertsList x.blk x.bad v).length + 1)) by
        rw [hsub, Assn.free_succ])
      sep_step
      sep_apply list_one_concat x.outAddr (blockVertsList x.blk x.bad v) v
      have hnext := blockVertsList_succ x.blk x.bad v
      simp only [hcond, ↓reduceIte] at hnext
      have hnext_len : (blockVertsList x.blk x.bad (v + 1)).length =
          (blockVertsList x.blk x.bad v).length + 1 := by
        rw [hnext, List.length_append, List.length_singleton]
      sep_apply (show Assn.list (x.outAddr + 1) (1 :: (blockVertsList x.blk x.bad v ++ [v])) =
          Assn.list (x.outAddr + 1) (1 :: blockVertsList x.blk x.bad (v + 1)) by rw [hnext])
      sep_apply (show Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad v).length + 1) + 1)
            (x.n - ((blockVertsList x.blk x.bad v).length + 1)) =
          Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad (v + 1)).length + 1))
            (x.n - (blockVertsList x.blk x.bad (v + 1)).length) by
        rw [hnext_len]; congr 1)
      sep_run
    · have hnext := blockVertsList_succ x.blk x.bad v
      simp only [hcond, ↓reduceIte] at hnext
      sep_apply (show Assn.list (x.outAddr + 1) (1 :: blockVertsList x.blk x.bad v) =
          Assn.list (x.outAddr + 1) (1 :: blockVertsList x.blk x.bad (v + 1)) by rw [hnext])
      sep_apply (show Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad v).length + 1))
            (x.n - (blockVertsList x.blk x.bad v).length) =
          Assn.free (x.outAddr + (1 + (blockVertsList x.blk x.bad (v + 1)).length + 1))
            (x.n - (blockVertsList x.blk x.bad (v + 1)).length) by rw [hnext])
      sep_run
  · have hlen_le : (blockVertsList x.blk x.bad x.n).length ≤ x.n :=
      blockVertsList_length_le x.blk x.bad x.n
    sep_step
    sep_apply seq_of_one_list x.outAddr (blockVertsList x.blk x.bad x.n)
    sep_run

end Arboricity.Add
