module

public import Arboricity.Add.ProgBlocksDefs
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax

/-!
# Blocks data structure: initialization, lookup, size, and largest-block search

This file implements the basic operations on the blocks data structure (`blocksAssn`, Section 4.4):

* `blocksInit (a, n)`: initializes `5 * n` cells at `a` into singleton blocks (`B = id`),
  depositing the initial potential `blockPotUnit * n * ⌊log₂ n⌋`. Cost `O(n log n + 1)`.
* `blockOf (a, v)`: constant-time endpoint lookup returning `B v`. Cost `O(1)`.
* `blockSizeOf (a, n, b)`: constant-time block size lookup returning `blockSize n B b`. Cost `O(1)`.
* `blocksFindLargest (a, n, xArr, xLen)`: finds a largest block in a nonempty list `xs` of blocks.
  Cost `O(|xs| + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Helper lemmas for initialization -/

/-- Partial initialization of a list of length `n`: entries `< i` hold `f j`, entries `≥ i` hold
the old entries of `xs`. -/
def initPrefix (n i : ℕ) (f : ℕ → ℕ) (xs : List ℕ) : List ℕ :=
  (List.range n).map fun j => if j < i then f j else xs.getD j 0

theorem length_initPrefix (n i : ℕ) (f : ℕ → ℕ) (xs : List ℕ) :
    (initPrefix n i f xs).length = n := by
  simp [initPrefix]

theorem initPrefix_zero {n : ℕ} {f : ℕ → ℕ} {xs : List ℕ} (hxs : xs.length = n) :
    initPrefix n 0 f xs = xs := by
  refine List.ext_getElem (by simp [initPrefix, hxs]) fun j h₁ h₂ => ?_
  simp only [initPrefix, List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
    List.getD_eq_getElem _ _ h₂]

theorem initPrefix_succ {n i : ℕ} {f : ℕ → ℕ} {xs : List ℕ} (hi : i < n) :
    (initPrefix n i f xs).set i (f i) = initPrefix n (i + 1) f xs := by
  refine List.ext_getElem (by simp [initPrefix]) fun j h₁ h₂ => ?_
  simp only [initPrefix, List.length_set, List.length_map, List.length_range] at h₁ h₂
  simp only [initPrefix, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hji : j = i
  · subst hji; simp
  · by_cases hjlt : j < i
    · have hjlt' : j < i + 1 := by omega
      simp [Ne.symm hji, hjlt, hjlt']
    · have hjlt' : ¬ j < i + 1 := by omega
      simp [Ne.symm hji, hjlt, hjlt']

theorem initPrefix_self_id (n : ℕ) (xs : List ℕ) :
    initPrefix n n id xs = List.range n := by
  refine List.ext_getElem (by simp [initPrefix]) fun j h₁ h₂ => ?_
  simp only [initPrefix, List.length_map, List.length_range] at h₁
  simp only [initPrefix, List.getElem_map, List.getElem_range, h₁, ↓reduceIte, id_eq]

theorem initPrefix_self_const (n c : ℕ) (xs : List ℕ) :
    initPrefix n n (fun _ => c) xs = List.replicate n c := by
  refine List.ext_getElem (by simp [initPrefix]) fun j h₁ h₂ => ?_
  simp only [initPrefix, List.length_map, List.length_range] at h₁
  simp only [initPrefix, List.getElem_map, List.getElem_range, h₁, ↓reduceIte, List.getElem_replicate]

/-- Split `Assn.block a (5 * n)` into five contiguous lists of length `n`. -/
theorem block_five_split (a n : ℕ) :
    Assn.block a (5 * n) =
      ⨆ (l1 : List ℕ) (l2 : List ℕ) (l3 : List ℕ) (l4 : List ℕ) (l5 : List ℕ),
        ⌜l1.length = n ∧ l2.length = n ∧ l3.length = n ∧ l4.length = n ∧ l5.length = n⌝ *
        Assn.list a l1 * Assn.list (a + n) l2 * Assn.list (a + 2 * n) l3 *
        Assn.list (a + 3 * n) l4 * Assn.list (a + 4 * n) l5 := by
  have h5 : 5 * n = n + (n + (n + (n + n))) := by omega
  rw [h5, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  have h2 : a + n + n = a + 2 * n := by omega
  have h3 : a + n + n + n = a + 3 * n := by omega
  have h4 : a + n + n + n + n = a + 4 * n := by omega
  rw [h2, show a + 2 * n + n = a + 3 * n by omega, show a + 3 * n + n = a + 4 * n by omega]
  simp only [Assn.block]
  apply le_antisymm
  · simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine iSup_le fun l5 => iSup_le fun l4 => iSup_le fun l3 => iSup_le fun l2 => iSup_le fun l1 => ?_
    refine Assn.le_iSup_of l1 (Assn.le_iSup_of l2 (Assn.le_iSup_of l3
      (Assn.le_iSup_of l4 (Assn.le_iSup_of l5 ?_))))
    sep_entail
  · refine iSup_le fun l1 => iSup_le fun l2 => iSup_le fun l3 => iSup_le fun l4 => iSup_le fun l5 => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨h1, h2', h3', h4', h5'⟩ => ?_
    exact Assn.mul_le_mul_of_le (Assn.le_iSup_of l1 (by rw [Assn.pure_of_holds h1, one_mul]))
      (Assn.mul_le_mul_of_le (Assn.le_iSup_of l2 (by rw [Assn.pure_of_holds h2', one_mul]))
        (Assn.mul_le_mul_of_le (Assn.le_iSup_of l3 (by rw [Assn.pure_of_holds h3', one_mul]))
          (Assn.mul_le_mul_of_le (Assn.le_iSup_of l4 (by rw [Assn.pure_of_holds h4', one_mul]))
            (Assn.le_iSup_of l5 (by rw [Assn.pure_of_holds h5', one_mul])))))

/-! ### Initialization (`blocksInit`) -/

wram_def blocksInit (a, n) {
  aSize := a + n
  aHead := aSize + n
  aTail := aHead + n
  aNext := aTail + n
  for i in 0 .. n {
    mem[a + i] := i
    mem[aSize + i] := 1
    mem[aHead + i] := i
    mem[aTail + i] := i
    mem[aNext + i] := n
  }
  return 0
}

/-- Initialize the blocks structure at `a` for `n` vertices into singleton blocks (`id`). -/
def blocksInitSpec (w : ℕ) : Spec ℕ where
  pre n args := ⨆ (a : ℕ),
    ⌜args = [a, n] ∧ 1 < 2 ^ w ∧ n < 2 ^ w ∧ a + 5 * n < 2 ^ w⌝ * Assn.block a (5 * n)
  post n args v := ⨆ (a : ℕ), ⌜args = [a, n] ∧ v = 0⌝ * blocksAssn a n id

theorem blocksInit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some blocksInit) :
    Meets w p f ((blocksInitSpec w).withCost fun n _ =>
      blockPotUnit * (n * Nat.log 2 n) + 50 * n + 40) := by
  sep_enter n with h1 hn ha5
  sep_apply block_five_split a n
  sep_apply (congrArg (Assn.list a) (initPrefix_zero (f := id) h)).symm
  sep_apply (congrArg (Assn.list (a + n)) (initPrefix_zero (f := fun _ => 1) h_1)).symm
  sep_apply (congrArg (Assn.list (a + 2 * n)) (initPrefix_zero (f := id) h_2)).symm
  sep_apply (congrArg (Assn.list (a + 3 * n)) (initPrefix_zero (f := id) h_3)).symm
  sep_apply (congrArg (Assn.list (a + 4 * n)) (initPrefix_zero (f := fun _ => n) h_4)).symm
  iterate 4 sep_step
  have haHead : aHead = a + 2 * n := by omega
  have haTail : aHead + n = a + 3 * n := by omega
  have haNext : aNext = a + 4 * n := by omega
  sep_for fun i => ⟨[a, n, a + n, aHead, aHead + n, aNext, i], i ≤ n,
    (blockPotUnit * (n * Nat.log 2 n) : ℕ) + 40 * (n - i) + 5,
    [Assn.list a (initPrefix n i id l1),
     Assn.list (a + n) (initPrefix n i (fun _ => 1) l2),
     Assn.list (a + 2 * n) (initPrefix n i id l3),
     Assn.list (a + 3 * n) (initPrefix n i id l4),
     Assn.list (a + 4 * n) (initPrefix n i (fun _ => n) l5)]⟩
  · have hl1 : (initPrefix n i id l1).length = n := length_initPrefix ..
    have hl2 : (initPrefix n i (fun _ => 1) l2).length = n := length_initPrefix ..
    have hl3 : (initPrefix n i id l3).length = n := length_initPrefix ..
    have hl4 : (initPrefix n i id l4).length = n := length_initPrefix ..
    have hl5 : (initPrefix n i (fun _ => n) l5).length = n := length_initPrefix ..
    sep_run
    · exact initPrefix_succ hhi
    · exact initPrefix_succ hhi
    · rw [show aHead + i - (a + 2 * n) = i by omega]; exact initPrefix_succ hhi
    · rw [show aHead + n + i - (a + 3 * n) = i by omega]; exact initPrefix_succ hhi
    · rw [show aNext + i - (a + 4 * n) = i by omega]; exact initPrefix_succ hhi
  · rw [initPrefix_self_id, initPrefix_self_const, initPrefix_self_id, initPrefix_self_id,
      initPrefix_self_const]
    have hpot : blockPotential n id = n * Nat.log 2 n := blockPotential_id n
    sep_step
    rw [blocksAssn_eq]
    sep_exists List.range n, List.replicate n 1, List.range n, List.range n,
      List.replicate n n, (fun v => [v])
    · rw [hpot]; omega
    · exact blocksInv_init n

/-! ### Constant-time endpoint lookup (`blockOf`) -/

wram_def blockOf (a, v) {
  return mem[a + v]
}

/-- Constant-time lookup of vertex `v`'s current block representative `B v`. -/
def blockOfSpec : Spec (ℕ × (ℕ → ℕ)) where
  pre := fun (n, B) args => ⨆ (a : ℕ) (v : ℕ), ⌜args = [a, v] ∧ v < n⌝ * blocksAssn a n B
  post := fun (n, B) args r => ⨆ (a : ℕ) (v : ℕ), ⌜args = [a, v] ∧ r = B v⌝ * blocksAssn a n B

theorem blockOf_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some blockOf) :
    Meets w p f (blockOfSpec.withCost fun _ _ => 10) := by
  sep_enter ⟨n, B⟩ with hv
  sep_apply blocksAssn_eq a n B
  have hlen := h.len_name
  have hval : blkName[v]'(by omega) = B v := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.name_eq v hv
  sep_step
  rw [blocksAssn_eq]
  sep_exists blkName, blkSize, blkHead, blkTail, vNext, verts

/-! ### Constant-time block size lookup (`blockSizeOf`) -/

wram_def blockSizeOf (a, n, b) {
  aSize := a + n
  return mem[aSize + b]
}

/-- Constant-time lookup of block `b`'s size `blockSize n B b`. -/
def blockSizeOfSpec : Spec (ℕ × (ℕ → ℕ)) where
  pre := fun (n, B) args => ⨆ (a : ℕ) (b : ℕ), ⌜args = [a, n, b] ∧ b < n⌝ * blocksAssn a n B
  post := fun (n, B) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, n, b] ∧ r = blockSize n B b⌝ * blocksAssn a n B

theorem blockSizeOf_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some blockSizeOf) :
    Meets w p f (blockSizeOfSpec.withCost fun _ _ => 15) := by
  sep_enter ⟨n, B⟩ with hb
  sep_apply blocksAssn_eq a n B
  have hlen := h.len_size
  have hval : blkSize[b]'(by omega) = blockSize n B b := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.size_eq_blockSize hb
  sep_words
  have haSize_lt : a + n < 2 ^ w := by
    have hne : blkSize ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
    have := hwords_2 hne; omega
  sep_step
  sep_step
  rw [blocksAssn_eq]
  sep_exists blkName, blkSize, blkHead, blkTail, vNext, verts

/-! ### Finding a largest block in `X` (`blocksFindLargest`) -/

wram_def blocksFindLargest (a, n, xArr, xLen) {
  aSize := a + n
  best := mem[xArr + 0]
  bestSz := mem[aSize + best]
  for i in 0 .. xLen {
    b := mem[xArr + i]
    sz := mem[aSize + b]
    if bestSz < sz {
      best := b
      bestSz := sz
    }
  }
  return best
}

/-- Find a block `best ∈ xs` maximizing `blockSize n B best`. -/
def blocksFindLargestSpec (w : ℕ) : Spec (ℕ × (ℕ → ℕ) × List ℕ) where
  pre := fun (n, B, xs) args => ⨆ (a : ℕ) (xArr : ℕ),
    ⌜args = [a, n, xArr, xs.length] ∧ xs ≠ [] ∧ (∀ b ∈ xs, b < n) ∧ 1 < 2 ^ w⌝ *
    blocksAssn a n B * Assn.list xArr xs
  post := fun (n, B, xs) args r => ⨆ (a : ℕ) (xArr : ℕ),
    ⌜args = [a, n, xArr, xs.length] ∧ r ∈ xs ∧ ∀ b ∈ xs, blockSize n B b ≤ blockSize n B r⌝ *
    blocksAssn a n B * Assn.list xArr xs

theorem blocksFindLargest_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some blocksFindLargest) :
    Meets w p f ((blocksFindLargestSpec w).withCost fun x _ => 40 * x.2.2.length + 40) := by
  sep_enter ⟨n, B, xs⟩ with hne hall h1
  sep_apply blocksAssn_eq a n B
  have hlen := h.len_size
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hb0_lt : xs[0] < n := hall xs[0] (List.getElem_mem hpos)
  sep_words
  have haSize_lt : a + n < 2 ^ w := by
    have hneS : blkSize ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
    have := hwords_2 hneS; omega
  have hsz0 : blkSize[xs[0]]'(by omega) = blockSize n B xs[0] := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.size_eq_blockSize hb0_lt
  iterate 3 sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[a, n, xArr, xs.length, a + n, st.1, blockSize n B st.1, i, st.2.1, st.2.2],
     i ≤ xs.length ∧ st.1 ∈ xs ∧ (∀ j < i, ∀ (hj : j < xs.length),
       blockSize n B xs[j] ≤ blockSize n B st.1),
     (blockPotUnit * blockPotential n B : ℕ) + 30 * (xs.length - i) + 10,
     [Assn.list a blkName, Assn.list (a + n) blkSize, Assn.list (a + 2 * n) blkHead,
      Assn.list (a + 3 * n) blkTail, Assn.list (a + 4 * n) vNext, Assn.list xArr xs]⟩)
    with ⟨curBest, tB, tSz⟩
  · have hbi_lt : xs[i] < n := hall xs[i] (List.getElem_mem hhi)
    have hszi : blkSize[xs[i]]'(by omega) = blockSize n B xs[i] := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.size_eq_blockSize hbi_lt
    sep_step
    sep_step
    sep_step
    · -- `blockSize n B curBest < blockSize n B xs[i]`
      sep_run
      · exact List.getElem_mem hhi
      · intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; exact le_rfl
        · exact le_trans (hinv_2 j (by omega) hj2) (by omega)
    · -- `¬ blockSize n B curBest < blockSize n B xs[i]`
      sep_run
      intro j hj1 hj2
      by_cases hji : j = i
      · subst hji; omega
      · exact hinv_2 j (by omega) hj2
  · have hmax : ∀ b ∈ xs, blockSize n B b ≤ blockSize n B curBest := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      exact hinv_2 j hj hj
    sep_step
    rw [blocksAssn_eq]
    sep_exists blkName, blkSize, blkHead, blkTail, vNext, verts
  · exact List.getElem_mem hpos

end Arboricity.Add
