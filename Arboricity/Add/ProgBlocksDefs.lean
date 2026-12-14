module

public import Arboricity.Add.State
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.Layouts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

/-!
# Blocks data structure: definitions, invariant and amortized potential

This file defines the mathematical partition representation, memory invariant, amortized
potential, and separation-logic assertion for the block data structure of Section 4.4
("Data structures and running time") of *Constructive Arboricity in Almost-Linear Time*:

> An array of length `n` stores each vertex's current block name, giving constant-time endpoint
> lookup. Each block keeps its size and a linked list of its vertices, with first and last pointers
> for constant-time appending. When Step 5 merges `X`, we pick a largest block in `X`. For each
> other block in `X`, we update its vertices in the block-name array and append its vertex list. We
> also add its size to the largest block and set its size to `0`.

In memory, `blocksAssn a n B` owns `5 * n` contiguous cells starting at `a`:
* `a + 0 * n` (length `n`): `blkName`, each vertex's current block representative `B v`;
* `a + 1 * n` (length `n`): `blkSize`, the number of vertices in block `b` (`0` if inactive);
* `a + 2 * n` (length `n`): `blkHead`, first vertex of block `b`'s linked list;
* `a + 3 * n` (length `n`): `blkTail`, last vertex of block `b`'s linked list;
* `a + 4 * n` (length `n`): `vNext`, next vertex in the linked list (`n` as null sentinel).

It also holds the amortized potential credits
`blockPotUnit * ∑ v ∈ Finset.range n, (Nat.log 2 n - Nat.log 2 (blockSize n B (B v)))`,
matching the proof of Lemma 4.6: moving a block `b` into a block `best` with `|b| ≤ |best|`
at least doubles the block size of every vertex in `b`, dropping the potential by at least `|b|`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Partitions into blocks and amortized potential -/

/-- The size of block `b` under block map `blk` of `0, …, n - 1`. For a `State`, this is
definitionally `(st.blockVerts G b).card`. -/
def blockSize (n : ℕ) (blk : ℕ → ℕ) (b : ℕ) : ℕ :=
  ((Finset.range n).filter fun v => blk v = b).card

@[simp] theorem blockSize_eq_card_blockVerts (G : Multigraph) (st : State) (b : ℕ) :
    blockSize G.n st.blk b = (st.blockVerts G b).card := rfl

/-- `blk` represents a partition of `0, …, n - 1` into nonempty blocks, where each active block is
named by an idempotent representative `b < n` with `blk b = b`. -/
def IsBlockPart (n : ℕ) (blk : ℕ → ℕ) : Prop :=
  (∀ v < n, blk v < n) ∧ (∀ v < n, blk (blk v) = blk v)

theorem mem_blocks_iff_rep {G : Multigraph} {st : State} (hP : IsBlockPart G.n st.blk) {b : ℕ} :
    b ∈ st.blocks G ↔ b < G.n ∧ st.blk b = b := by
  rw [State.mem_blocks_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hP.1 v hv, hP.2 v hv⟩
  · rintro ⟨hb, hBb⟩
    exact ⟨b, hb, hBb⟩

theorem isBlockPart_merge {n : ℕ} {blk : ℕ → ℕ} (hP : IsBlockPart n blk)
    {X : Finset ℕ} {rep : ℕ} (hrep : rep < n) (hBrep : blk rep = rep) (hrepX : rep ∈ X) :
    IsBlockPart n (fun v => if blk v ∈ X then rep else blk v) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · dsimp only; split_ifs
    · exact hrep
    · exact hP.1 v hv
  · dsimp only; by_cases hvX : blk v ∈ X
    · simp only [hvX, ↓reduceIte, hBrep, hrepX]
    · simp only [hvX, ↓reduceIte, hP.2 v hv]

/-- The amortized potential of a block partition `blk` on `n` vertices (Lemma 4.6):
each vertex `v` carries `⌊log₂ n⌋ - ⌊log₂ |block(v)|⌋` units of potential. -/
def blockPotential (n : ℕ) (blk : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.range n, (Nat.log 2 n - Nat.log 2 (blockSize n blk (blk v)))

/-- Credits held per unit of block potential, paying for one block-name update step. -/
def blockPotUnit : ℕ := 30

/-- Merge a single block `b` into block `best`. -/
def mergeTwoBlocks (blk : ℕ → ℕ) (best b : ℕ) : ℕ → ℕ :=
  fun v => if blk v = b then best else blk v

theorem blockSize_le (n : ℕ) (B : ℕ → ℕ) (b : ℕ) : blockSize n B b ≤ n := by
  unfold blockSize
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem blockSize_add_le (n : ℕ) (B : ℕ → ℕ) {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    blockSize n B b₁ + blockSize n B b₂ ≤ n := by
  unfold blockSize
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun v _ h₁ h₂ => hne (h₁.symm.trans h₂))]
  exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))).trans (Finset.card_range n).le

theorem blockSize_pos_of_rep {n : ℕ} {B : ℕ → ℕ} {b : ℕ}
    (hb : b < n) (hBb : B b = b) : 1 ≤ blockSize n B b := by
  unfold blockSize
  exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, hBb⟩⟩

theorem blockSize_id (n : ℕ) {b : ℕ} (hb : b < n) : blockSize n id b = 1 := by
  unfold blockSize
  rw [Finset.card_eq_one]
  exact ⟨b, by ext v; simp only [Finset.mem_filter, Finset.mem_range, id_eq,
    Finset.mem_singleton]; omega⟩

theorem blockPotential_id (n : ℕ) : blockPotential n id = n * Nat.log 2 n := by
  unfold blockPotential
  calc ∑ v ∈ Finset.range n, (Nat.log 2 n - Nat.log 2 (blockSize n id (id v)))
      = ∑ _v ∈ Finset.range n, Nat.log 2 n := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hlt := Finset.mem_range.1 hv
        simp only [id_eq, blockSize_id n hlt, Nat.log_one_right, Nat.sub_zero]
    _ = n * Nat.log 2 n := by simp

theorem isBlockPart_id (n : ℕ) : IsBlockPart n id :=
  ⟨fun _ hv => hv, fun _ _ => rfl⟩

theorem IsBlockPart.mergeTwo {n : ℕ} {B : ℕ → ℕ} (hP : IsBlockPart n B)
    {best b : ℕ} (hbest : best < n) (hBbest : B best = best) (hne : b ≠ best) :
    IsBlockPart n (mergeTwoBlocks B best b) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · unfold mergeTwoBlocks
    split_ifs
    · exact hbest
    · exact hP.1 v hv
  · unfold mergeTwoBlocks
    by_cases hvB : B v = b
    · simp only [hvB, ↓reduceIte, hBbest, Ne.symm hne]
    · simp only [hvB, ↓reduceIte, hP.2 v hv]

theorem blockSize_mergeTwo {n : ℕ} {B : ℕ → ℕ} {best b : ℕ} (hne : b ≠ best) (r : ℕ) :
    blockSize n (mergeTwoBlocks B best b) r =
      if r = best then blockSize n B best + blockSize n B b
      else if r = b then 0 else blockSize n B r := by
  unfold blockSize mergeTwoBlocks
  split_ifs with h₁ h₂
  · subst h₁
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
      by_cases hvb : B v = b
      · simp [hvb, hne]
      · simp [hvb]
    · exact Finset.disjoint_filter.2 fun v _ h₁ h₂ => hne (h₂.symm.trans h₁)
  · subst h₂
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    by_cases hvb : B v = r
    · simp only [hvb, ↓reduceIte]; exact Ne.symm hne
    · simp only [hvb, ↓reduceIte, not_false_eq_true]
  · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega

/-- Merging a block `b` into a block `best` with `|b| ≤ |best|` drops the potential by at least
`|b|`. This is the charging step of Lemma 4.6: every vertex of `b` moves into a block of at least
twice its old size, increasing `⌊log₂ |block(v)|⌋` by at least `1`. -/
theorem blockPotential_mergeTwo_le {n : ℕ} {B : ℕ → ℕ}
    {best b : ℕ} (hb : b < n) (hBb : B b = b)
    (hne : b ≠ best) (hsz : blockSize n B b ≤ blockSize n B best) :
    blockPotential n (mergeTwoBlocks B best b) + blockSize n B b ≤ blockPotential n B := by
  let B' := mergeTwoBlocks B best b
  have hB'_best : blockSize n B' best = blockSize n B best + blockSize n B b := by
    simp [B', blockSize_mergeTwo hne]
  have hsum_le : blockSize n B best + blockSize n B b ≤ n := blockSize_add_le n B (Ne.symm hne)
  have hlog_best_le : Nat.log 2 (blockSize n B' best) ≤ Nat.log 2 n :=
    Nat.log_mono_right (hB'_best ▸ hsum_le)
  have hpos_b : 1 ≤ blockSize n B b := blockSize_pos_of_rep hb hBb
  have hlog_step : Nat.log 2 (blockSize n B b) + 1 ≤ Nat.log 2 (blockSize n B' best) := by
    have h2 : blockSize n B b * 2 ≤ blockSize n B' best := by omega
    have hlog2 : Nat.log 2 (blockSize n B b * 2) = Nat.log 2 (blockSize n B b) + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    rw [← hlog2]
    exact Nat.log_mono_right h2
  have hterm : ∀ v ∈ Finset.range n,
      (Nat.log 2 n - Nat.log 2 (blockSize n B' (B' v))) + (if B v = b then 1 else 0) ≤
        Nat.log 2 n - Nat.log 2 (blockSize n B (B v)) := by
    intro v hv
    by_cases hvb : B v = b
    · have hB'v : B' v = best := by simp [B', mergeTwoBlocks, hvb]
      simp only [hvb, hB'v, ↓reduceIte]
      omega
    · have hB'v : B' v = B v := by simp [B', mergeTwoBlocks, hvb]
      simp only [hvb, hB'v, ↓reduceIte, Nat.add_zero]
      by_cases hvbest : B v = best
      · rw [hvbest, hB'_best]
        have hmono : Nat.log 2 (blockSize n B best) ≤
            Nat.log 2 (blockSize n B best + blockSize n B b) :=
          Nat.log_mono_right (Nat.le_add_right _ _)
        omega
      · have hsame : blockSize n B' (B v) = blockSize n B (B v) := by
          simp [B', blockSize_mergeTwo hne, hvbest, hvb]
        rw [hsame]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hcount : ∑ v ∈ Finset.range n, (if B v = b then 1 else 0) = blockSize n B b := by
    simp [blockSize]
  rw [hcount] at hsum
  exact hsum

/-! ### Null-terminated vertex linked lists -/

/-- `IsNextChain n next l`: `l` is a null-terminated singly linked list stored in the array `next`,
with `n` as the null sentinel. -/
def IsNextChain (n : ℕ) (next : List ℕ) : List ℕ → Prop
  | [] => True
  | [x] => next.getD x 0 = n
  | x :: y :: rest => next.getD x 0 = y ∧ IsNextChain n next (y :: rest)

theorem getD_set_nat (l : List ℕ) (i j v : ℕ) :
    (l.set j v).getD i 0 = if i = j ∧ j < l.length then v else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hj : i < l.length <;> simp [hj]
  · simp [Ne.symm h, h]

theorem IsNextChain.set_of_not_mem {n : ℕ} {next l : List ℕ} {t v : ℕ}
    (hc : IsNextChain n next l) (hnt : t ∉ l) :
    IsNextChain n (next.set t v) l := by
  induction l with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [IsNextChain] at hc ⊢
      have hx : x ≠ t := fun h => hnt (by simp [h])
      rw [getD_set_nat]
      simp only [hx, false_and, ↓reduceIte, hc]
    | cons y ys =>
      simp only [IsNextChain] at hc ⊢
      have hx : x ≠ t := fun h => hnt (by simp [h])
      refine ⟨?_, ih hc.2 (fun h => hnt (List.mem_cons_of_mem x h))⟩
      rw [getD_set_nat]
      simp only [hx, false_and, ↓reduceIte, hc.1]

theorem IsNextChain.append_link {n : ℕ} {next l₁ l₂ : List ℕ}
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) (hnd : l₁.Nodup)
    (hc₁ : IsNextChain n next l₁) (hc₂ : IsNextChain n next l₂)
    (hdisj : l₁.getLast hl₁ ∉ l₂) (htlt : l₁.getLast hl₁ < next.length) :
    IsNextChain n (next.set (l₁.getLast hl₁) (l₂.head hl₂)) (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact absurd rfl hl₁
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl hl₂
      | cons y ys =>
        simp only [List.getLast_singleton, List.head_cons] at hdisj htlt ⊢
        simp only [List.singleton_append, IsNextChain]
        refine ⟨?_, hc₂.set_of_not_mem hdisj⟩
        rw [getD_set_nat]
        simp [htlt]
    | cons y ys =>
      have hne : (y :: ys) ≠ [] := by simp
      have hlast : (x :: y :: ys).getLast hl₁ = (y :: ys).getLast hne := by simp
      have hnd_cons := List.nodup_cons.1 hnd
      have hxne : x ≠ (y :: ys).getLast hne := fun h => hnd_cons.1 (h ▸ List.getLast_mem hne)
      simp only [hlast] at hdisj htlt ⊢
      simp only [List.cons_append, IsNextChain]
      refine ⟨?_, ih hne hnd_cons.2 hc₁.2 hdisj htlt⟩
      rw [getD_set_nat]
      simp only [hxne, false_and, ↓reduceIte, hc₁.1]

/-! ### The full Blocks invariant and assertion -/

/-- The five arrays `blkName`, `blkSize`, `blkHead`, `blkTail`, `vNext` of length `n` represent
the block partition `B` with per-block vertex lists `verts`. -/
structure BlocksInv (n : ℕ) (blkName blkSize blkHead blkTail vNext : List ℕ)
    (B : ℕ → ℕ) (verts : ℕ → List ℕ) : Prop where
  len_name : blkName.length = n
  len_size : blkSize.length = n
  len_head : blkHead.length = n
  len_tail : blkTail.length = n
  len_next : vNext.length = n
  part : IsBlockPart n B
  name_eq : ∀ v < n, blkName.getD v 0 = B v
  size_eq : ∀ b < n, blkSize.getD b 0 = (verts b).length
  nodup : ∀ b < n, (verts b).Nodup
  mem_verts : ∀ b < n, ∀ v, v ∈ verts b ↔ v < n ∧ B v = b
  head_eq : ∀ b < n, ∀ (h : verts b ≠ []), blkHead.getD b 0 = (verts b).head h
  tail_eq : ∀ b < n, ∀ (h : verts b ≠ []), blkTail.getD b 0 = (verts b).getLast h
  chain : ∀ b < n, IsNextChain n vNext (verts b)

theorem BlocksInv.verts_length_eq_blockSize {n : ℕ} {bn bs bh bt vn : List ℕ}
    {B : ℕ → ℕ} {verts : ℕ → List ℕ} (hI : BlocksInv n bn bs bh bt vn B verts)
    {b : ℕ} (hb : b < n) : (verts b).length = blockSize n B b := by
  unfold blockSize
  rw [← List.toFinset_card_of_nodup (hI.nodup b hb)]
  congr 1; ext v
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, hI.mem_verts b hb v]

theorem BlocksInv.size_eq_blockSize {n : ℕ} {bn bs bh bt vn : List ℕ}
    {B : ℕ → ℕ} {verts : ℕ → List ℕ} (hI : BlocksInv n bn bs bh bt vn B verts)
    {b : ℕ} (hb : b < n) : bs.getD b 0 = blockSize n B b :=
  (hI.size_eq b hb).trans (hI.verts_length_eq_blockSize hb)

theorem BlocksInv.verts_nonempty_of_rep {n : ℕ} {bn bs bh bt vn : List ℕ}
    {B : ℕ → ℕ} {verts : ℕ → List ℕ} (hI : BlocksInv n bn bs bh bt vn B verts)
    {b : ℕ} (hb : b < n) (hBb : B b = b) : verts b ≠ [] := by
  intro hnil
  have hmem := (hI.mem_verts b hb b).2 ⟨hb, hBb⟩
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- Initial singleton block state: each vertex `v < n` is its own block `[v]`. -/
theorem blocksInv_init (n : ℕ) :
    BlocksInv n (List.range n) (List.replicate n 1) (List.range n) (List.range n)
      (List.replicate n n) id (fun v => [v]) where
  len_name := List.length_range
  len_size := List.length_replicate
  len_head := List.length_range
  len_tail := List.length_range
  len_next := List.length_replicate
  part := isBlockPart_id n
  name_eq v hv := by
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_range]; rfl
  size_eq b hb := by
    rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_replicate]; rfl
  nodup _ _ := List.nodup_singleton _
  mem_verts b hb v := by
    simp only [List.mem_singleton, id_eq]
    constructor
    · rintro rfl; exact ⟨hb, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  head_eq b hb _ := by
    rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_range]; rfl
  tail_eq b hb _ := by
    rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_range]; rfl
  chain b hb := by
    simp only [IsNextChain]
    rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_replicate]

/-- Merging block `b` into `best` preserves `BlocksInv`, given the updated `blkName` array `bn'`
and the four O(1) pointer/size writes. -/
theorem BlocksInv.mergeTwo {n : ℕ} {bn bn' bs bh bt vn : List ℕ}
    {B : ℕ → ℕ} {verts : ℕ → List ℕ} (hI : BlocksInv n bn bs bh bt vn B verts)
    {best b : ℕ} (hbest : best < n) (hb : b < n) (hBbest : B best = best) (hBb : B b = b)
    (hne : b ≠ best)
    (hbn'_len : bn'.length = n)
    (hbn'_eq : ∀ v < n, bn'.getD v 0 = mergeTwoBlocks B best b v) :
    let hneBest := hI.verts_nonempty_of_rep hbest hBbest
    let hneB := hI.verts_nonempty_of_rep hb hBb
    let tailBest := (verts best).getLast hneBest
    let headB := (verts b).head hneB
    let tailB := (verts b).getLast hneB
    BlocksInv n
      bn'
      ((bs.set best ((verts best).length + (verts b).length)).set b 0)
      bh
      (bt.set best tailB)
      (vn.set tailBest headB)
      (mergeTwoBlocks B best b)
      (fun r => if r = best then verts best ++ verts b else if r = b then [] else verts r) := by
  intro hneBest hneB tailBest headB tailB
  have htailBest_lt : tailBest < n :=
    ((hI.mem_verts best hbest tailBest).1 (List.getLast_mem hneBest)).1
  have htailBest_B : B tailBest = best :=
    ((hI.mem_verts best hbest tailBest).1 (List.getLast_mem hneBest)).2
  have hdisj : ∀ v, v ∈ verts best → v ∉ verts b := by
    intro v hv1 hv2
    have h1 := ((hI.mem_verts best hbest v).1 hv1).2
    have h2 := ((hI.mem_verts b hb v).1 hv2).2
    exact hne (h2.symm.trans h1)
  refine
    { len_name := hbn'_len
      len_size := by simp [hI.len_size]
      len_head := hI.len_head
      len_tail := by simp [hI.len_tail]
      len_next := by simp [hI.len_next]
      part := hI.part.mergeTwo hbest hBbest hne
      name_eq := hbn'_eq
      size_eq := fun r hr => ?_
      nodup := fun r hr => ?_
      mem_verts := fun r hr v => ?_
      head_eq := fun r hr hne' => ?_
      tail_eq := fun r hr hne' => ?_
      chain := fun r hr => ?_ }
  · rw [getD_set_nat, getD_set_nat]
    simp only [List.length_set, hI.len_size]
    by_cases hrb : r = b
    · subst hrb; simp only [hb, and_self, ↓reduceIte, hne, List.length_nil]
    · by_cases hrbest : r = best
      · subst hrbest; simp only [hrb, false_and, ↓reduceIte, hbest, and_self, List.length_append]
      · simp only [hrb, hrbest, false_and, ↓reduceIte, hI.size_eq r hr]
  · by_cases hrbest : r = best
    · subst hrbest
      simp only [↓reduceIte]
      exact List.nodup_append.2 ⟨hI.nodup r hr, hI.nodup b hb, fun x hx y hy hxy =>
        hdisj x hx (hxy ▸ hy)⟩
    · by_cases hrb : r = b
      · subst hrb; simp only [hrbest, ↓reduceIte, List.nodup_nil]
      · simp only [hrbest, hrb, ↓reduceIte]; exact hI.nodup r hr
  · unfold mergeTwoBlocks
    by_cases hrbest : r = best
    · subst hrbest
      simp only [↓reduceIte, List.mem_append, hI.mem_verts r hr v, hI.mem_verts b hb v]
      constructor
      · rintro (⟨hvn, hBv⟩ | ⟨hvn, hBv⟩)
        · exact ⟨hvn, by simp only [hBv, Ne.symm hne, ↓reduceIte]⟩
        · exact ⟨hvn, by simp only [hBv, ↓reduceIte]⟩
      · rintro ⟨hvn, hBv⟩
        by_cases h : B v = b
        · exact Or.inr ⟨hvn, h⟩
        · simp only [h, ↓reduceIte] at hBv; exact Or.inl ⟨hvn, hBv⟩
    · by_cases hrb : r = b
      · subst hrb
        simp only [hrbest, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
        intro _
        by_cases h : B v = r
        · simp only [h, ↓reduceIte]; exact Ne.symm hrbest
        · simp only [h, ↓reduceIte, not_false_eq_true]
      · simp only [hrbest, hrb, ↓reduceIte, hI.mem_verts r hr v]
        constructor
        · rintro ⟨hvn, hBv⟩; exact ⟨hvn, by simp only [hBv, hrb, ↓reduceIte]⟩
        · rintro ⟨hvn, hBv⟩
          by_cases h : B v = b
          · simp only [h, ↓reduceIte] at hBv; exact absurd hBv.symm hrbest
          · simp only [h, ↓reduceIte] at hBv; exact ⟨hvn, hBv⟩
  · by_cases hrbest : r = best
    · subst hrbest
      simp only [↓reduceIte] at hne' ⊢
      rw [List.head_append_of_ne_nil hneBest]
      exact hI.head_eq r hr hneBest
    · by_cases hrb : r = b
      · subst hrb; simp only [hrbest, ↓reduceIte] at hne'; exact absurd rfl hne'
      · simp only [hrbest, hrb, ↓reduceIte] at hne' ⊢
        exact hI.head_eq r hr hne'
  · rw [getD_set_nat]
    simp only [hI.len_tail]
    by_cases hrbest : r = best
    · subst hrbest
      simp only [↓reduceIte, hbest, and_self] at hne' ⊢
      exact (List.getLast_append_of_ne_nil _ hneB).symm
    · by_cases hrb : r = b
      · subst hrb; simp only [hrbest, ↓reduceIte] at hne'; exact absurd rfl hne'
      · simp only [hrbest, hrb, false_and, ↓reduceIte] at hne' ⊢
        exact hI.tail_eq r hr hne'
  · by_cases hrbest : r = best
    · subst hrbest
      simp only [↓reduceIte]
      exact (hI.chain r hr).append_link hneBest hneB (hI.nodup r hr)
        (hI.chain b hb) (hdisj tailBest (List.getLast_mem hneBest)) (by rw [hI.len_next]; exact htailBest_lt)
    · by_cases hrb : r = b
      · subst hrb; simp only [hrbest, ↓reduceIte]; trivial
      · simp only [hrbest, hrb, ↓reduceIte]
        refine (hI.chain r hr).set_of_not_mem ?_
        intro hmem
        have hBr := ((hI.mem_verts r hr tailBest).1 hmem).2
        exact hrbest (hBr.symm.trans htailBest_B)

/-! ### Separation-logic assertion for Blocks -/

/-- The blocks data structure at base address `a` for `n` vertices, representing partition `B`
and holding `blockPotUnit * blockPotential n B` amortized credits. -/
def blocksAssn (a n : ℕ) (B : ℕ → ℕ) : Assn :=
  ⨆ (blkName : List ℕ) (blkSize : List ℕ) (blkHead : List ℕ) (blkTail : List ℕ)
    (vNext : List ℕ) (verts : ℕ → List ℕ),
    ⌜BlocksInv n blkName blkSize blkHead blkTail vNext B verts⌝ *
    Assn.list a blkName *
    Assn.list (a + n) blkSize *
    Assn.list (a + 2 * n) blkHead *
    Assn.list (a + 3 * n) blkTail *
    Assn.list (a + 4 * n) vNext *
    $ ((blockPotUnit * blockPotential n B : ℕ) : ℤ)

theorem blocksAssn_eq (a n : ℕ) (B : ℕ → ℕ) :
    blocksAssn a n B =
      ⨆ (blkName : List ℕ) (blkSize : List ℕ) (blkHead : List ℕ) (blkTail : List ℕ)
        (vNext : List ℕ) (verts : ℕ → List ℕ),
        ⌜BlocksInv n blkName blkSize blkHead blkTail vNext B verts⌝ *
        Assn.list a blkName *
        Assn.list (a + n) blkSize *
        Assn.list (a + 2 * n) blkHead *
        Assn.list (a + 3 * n) blkTail *
        Assn.list (a + 4 * n) vNext *
        $ ((blockPotUnit * blockPotential n B : ℕ) : ℤ) := rfl

theorem blocksAssn_intro {a n : ℕ} {bn bs bh bt vn : List ℕ} {B : ℕ → ℕ}
    {verts : ℕ → List ℕ} (hI : BlocksInv n bn bs bh bt vn B verts) :
    Assn.list a bn * Assn.list (a + n) bs * Assn.list (a + 2 * n) bh *
      Assn.list (a + 3 * n) bt * Assn.list (a + 4 * n) vn *
      $ ((blockPotUnit * blockPotential n B : ℕ) : ℤ) ≤ blocksAssn a n B * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of bn (Assn.le_iSup_of bs (Assn.le_iSup_of bh
    (Assn.le_iSup_of bt (Assn.le_iSup_of vn (Assn.le_iSup_of verts le_rfl))))))
  rw [Assn.pure_of_holds hI, one_mul]

theorem noDebt_blocksAssn (a n : ℕ) (B : ℕ → ℕ) : Assn.NoDebt (blocksAssn a n B) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    ((((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_credits (Int.natCast_nonneg _))

instance Affine.blocksAssn {a n : ℕ} {B : ℕ → ℕ} : Affine (blocksAssn a n B) :=
  ⟨noDebt_blocksAssn a n B⟩

theorem blocksAssn_initState (a : ℕ) (G : Multigraph) (c₀ : ℕ → ℕ) :
    blocksAssn a G.n (initState c₀).blk = blocksAssn a G.n id := rfl

theorem blocksAssn_isBlockPart {a n : ℕ} {blk : ℕ → ℕ} :
    blocksAssn a n blk ≤ ⌜IsBlockPart n blk⌝ * blocksAssn a n blk := by
  unfold blocksAssn
  refine iSup_le fun bn => iSup_le fun bs => iSup_le fun bh =>
    iSup_le fun bt => iSup_le fun vn => iSup_le fun verts => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hI => ?_
  rw [Assn.pure_of_holds hI.part, one_mul]
  refine Assn.le_iSup_of bn (Assn.le_iSup_of bs (Assn.le_iSup_of bh
    (Assn.le_iSup_of bt (Assn.le_iSup_of vn (Assn.le_iSup_of verts ?_)))))
  simp only [Assn.pure_of_holds hI, one_mul, le_rfl]

end Arboricity.Add
