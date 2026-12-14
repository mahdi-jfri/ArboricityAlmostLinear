module

public import Arboricity.Add.ProgBlocks
public import WordRAM.Module

/-!
# Blocks data structure: amortized merge operations

This file implements the amortized block merge operations of Section 4.4 and Lemma 4.6
("Data structures and running time") of *Constructive Arboricity in Almost-Linear Time*:

* `blocksMergeTwo (a, n, best, b)`: moves all vertices of active block `b` into active block
  `best` when `|b| ≤ |best|` (updating `blkName` for every vertex of `b`, appending `b`'s linked
  list onto `best`'s in `O(1)`, adding `|b|` to `blkSize[best]`, and setting `blkSize[b] := 0`).
  Amortized cost `O(1)` using the potential drop `blockPotential_mergeTwo_le`.
* `blocksMerge (findLargest, mergeTwo) (a, n, xArr, xLen)`: picks a largest block `best ∈ X`
  via `blocksFindLargest` and merges every other block of `X` into `best` via `blocksMergeTwo`.
  Amortized cost `O(|X| + 1)`.
* `blocksMod`: the `WordRAM.Module` bundling all block procedures, with `blocksMod_meets`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Loop invariant helper for `blocksMergeTwo` -/

/-- State invariant during the `while v < n` block-name update walk in `blocksMergeTwo`. -/
def MergeWalkInv (n best : ℕ) (B : ℕ → ℕ) (vertsB vNext : List ℕ)
    (rem bnCurr : List ℕ) : Prop :=
  IsNextChain n vNext rem ∧
  rem.Nodup ∧
  (∀ u ∈ rem, u ∈ vertsB) ∧
  bnCurr.length = n ∧
  (∀ u < n, bnCurr.getD u 0 = if u ∈ vertsB ∧ u ∉ rem then best else B u)

theorem MergeWalkInv.step {n best : ℕ} {B : ℕ → ℕ} {vertsB vNext : List ℕ}
    {x : ℕ} {rest bnCurr : List ℕ}
    (hW : MergeWalkInv n best B vertsB vNext (x :: rest) bnCurr)
    (hx_lt : x < n) :
    MergeWalkInv n best B vertsB vNext rest (bnCurr.set x best) := by
  obtain ⟨hchain, hnd, hsub, hlen, heq⟩ := hW
  have hnd' := List.nodup_cons.1 hnd
  refine ⟨?_, hnd'.2, fun u hu => hsub u (List.mem_cons_of_mem x hu), by simp [hlen], fun u hu => ?_⟩
  · cases rest with
    | nil => trivial
    | cons y ys => exact hchain.2
  · rw [getD_set_nat]
    simp only [hlen]
    by_cases hux : u = x
    · subst hux
      simp only [hx_lt, and_self, ↓reduceIte, hsub u (List.mem_cons_self ..), hnd'.1,
        not_false_eq_true]
    · simp only [hux, false_and, ↓reduceIte, heq u hu]
      by_cases h1 : u ∈ vertsB
      · by_cases h2 : u ∈ rest
        · simp [h1, h2]
        · simp [h1, h2, hux]
      · simp [h1]

theorem isNextChain_headD_next {n : ℕ} {vNext : List ℕ} {x : ℕ} {rest : List ℕ}
    (hc : IsNextChain n vNext (x :: rest)) :
    vNext.getD x 0 = rest.headD n := by
  cases rest with
  | nil => exact hc
  | cons y ys => exact hc.1

/-! ### Merging two blocks in `O(1)` amortized time (`blocksMergeTwo`) -/

wram_def blocksMergeTwo (a, n, best, b) {
  aSize := a + n
  aHead := aSize + n
  aTail := aHead + n
  aNext := aTail + n
  headB := mem[aHead + b]
  v := headB
  while v < n {
    mem[a + v] := best
    v := mem[aNext + v]
  }
  tailBest := mem[aTail + best]
  tailB := mem[aTail + b]
  mem[aNext + tailBest] := headB
  mem[aTail + best] := tailB
  szBest := mem[aSize + best]
  szB := mem[aSize + b]
  mem[aSize + best] := szBest + szB
  mem[aSize + b] := 0
  return 0
}

/-- Merge active block `b` into active block `best` when `|b| ≤ |best|`. -/
def blocksMergeTwoSpec : Spec (ℕ × (ℕ → ℕ)) where
  pre := fun (n, B) args => ⨆ (a : ℕ) (best : ℕ) (b : ℕ),
    ⌜args = [a, n, best, b] ∧ best < n ∧ b < n ∧ B best = best ∧ B b = b ∧
      b ≠ best ∧ blockSize n B b ≤ blockSize n B best⌝ *
    blocksAssn a n B
  post := fun (n, B) args r => ⨆ (a : ℕ) (best : ℕ) (b : ℕ),
    ⌜args = [a, n, best, b] ∧ r = 0⌝ *
    blocksAssn a n (mergeTwoBlocks B best b)

theorem blocksMergeTwo_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some blocksMergeTwo) :
    Meets w p f (blocksMergeTwoSpec.withCost fun _ _ => 140) := by
  sep_enter ⟨n, B⟩ with hbest hb hBbest hBb hne hsz
  sep_apply blocksAssn_eq a n B
  have hlenN := h.len_name
  have hlenS := h.len_size
  have hlenH := h.len_head
  have hlenT := h.len_tail
  have hlenV := h.len_next
  have hneBest : verts best ≠ [] := h.verts_nonempty_of_rep hbest hBbest
  have hneB : verts b ≠ [] := h.verts_nonempty_of_rep hb hBb
  have hlenB : (verts b).length = blockSize n B b := h.verts_length_eq_blockSize hb
  have hlenBest : (verts best).length = blockSize n B best := h.verts_length_eq_blockSize hbest
  have hpot : blockPotential n (mergeTwoBlocks B best b) + (verts b).length ≤
      blockPotential n B := by
    rw [hlenB]; exact blockPotential_mergeTwo_le hb hBb hne hsz
  sep_words
  have hneV : vNext ≠ [] := by intro he; rw [he] at hlenV; simp at hlenV; omega
  have ha5_le : a + 5 * n ≤ 2 ^ w := by have := hwords_5 hneV; omega
  have haSize_lt : a + n < 2 ^ w := by omega
  have haHead_lt : a + 2 * n < 2 ^ w := by omega
  have haTail_lt : a + 3 * n < 2 ^ w := by omega
  have haNext_lt : a + 4 * n < 2 ^ w := by omega
  have hn_lt : n < 2 ^ w := by omega
  have hheadB_eq : blkHead[b]'(by omega) = (verts b).head hneB := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.head_eq b hb hneB
  iterate 6 sep_step
  have haHead_eq : aHead = a + 2 * n := by omega
  have haTail_eq : aHead + n = a + 3 * n := by omega
  have haNext_eq : aNext = a + 4 * n := by omega
  have hheadB_val : headB = (verts b).head hneB := by
    rw [hheadB]; simp only [show aHead + b - (a + 2 * n) = b by omega]; exact hheadB_eq
  have hheadD0 : headB = (verts b).headD n := by
    rw [hheadB_val]
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hneB
    simp [hx]
  sep_while (fun (st : List ℕ × List ℕ) =>
    (⟨[a, n, best, b, a + n, aHead, aHead + n, aNext, headB, st.1.headD n, 0, 0, 0, 0],
      MergeWalkInv n best B (verts b) vNext st.1 st.2,
      (blockPotUnit * blockPotential n (mergeTwoBlocks B best b) : ℕ) +
        (blockPotUnit * st.1.length : ℕ) + 75,
      [Assn.list a st.2, Assn.list (a + n) blkSize, Assn.list (a + 2 * n) blkHead,
       Assn.list (a + 3 * n) blkTail, Assn.list (a + 4 * n) vNext]⟩ : SInv))
    (fun st => st.1.length) from (verts b, blkName) with ⟨rem, bnCurr⟩
  · -- loop body: `rem.headD n < n`, so `rem = x :: rest`
    cases rem with
    | nil => simp at hcond
    | cons x rest =>
      simp only [List.headD_cons] at hcond ⊢
      have hx_in : x ∈ verts b := hinv.2.2.1 x (List.mem_cons_self ..)
      have hx_lt : x < n := ((h.mem_verts b hb x).1 hx_in).1
      have hbn_len : bnCurr.length = n := hinv.2.2.2.1
      have hvn_x : vNext[x]'(by omega) = rest.headD n := by
        rw [← List.getD_eq_getElem _ 0 (by omega)]
        exact isNextChain_headD_next hinv.1
      have hnextW : MergeWalkInv n best B (verts b) vNext rest (bnCurr.set x best) :=
        hinv.step hx_lt
      sep_step
      sep_step
      sep_exists (rest, bnCurr.set x best)
      · simp [blockPotUnit]; omega
      · simp only [show aNext + x - (a + 4 * n) = x by omega]; exact hvn_x
  · -- exit: `¬ rem.headD n < n`, so `rem = []`
    have hrem_nil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons x rest =>
        simp only [List.headD_cons] at hcond
        have hx_lt : x < n := ((h.mem_verts b hb x).1 (hinv.2.2.1 x (List.mem_cons_self ..))).1
        omega
    subst hrem_nil
    have hbn_len : bnCurr.length = n := hinv.2.2.2.1
    have hbn_eq : ∀ u < n, bnCurr.getD u 0 = mergeTwoBlocks B best b u := by
      intro u hu
      have := hinv.2.2.2.2 u hu
      simp only [List.not_mem_nil, not_false_eq_true, and_true, h.mem_verts b hb u, hu, true_and] at this
      exact this
    have htailBest_eq : blkTail[best]'(by omega) = (verts best).getLast hneBest := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.tail_eq best hbest hneBest
    have htailBest_lt : (verts best).getLast hneBest < n :=
      ((h.mem_verts best hbest _).1 (List.getLast_mem hneBest)).1
    have htailB_eq : blkTail[b]'(by omega) = (verts b).getLast hneB := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.tail_eq b hb hneB
    have hszBest_eq : blkSize[best]'(by omega) = (verts best).length := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.size_eq best hbest
    have hszB_eq : blkSize[b]'(by omega) = (verts b).length := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.size_eq b hb
    have hsum_lt : (verts best).length + (verts b).length < 2 ^ w := by
      have := blockSize_add_le n B (Ne.symm hne); omega
    sep_step
    have htailBest_val : tailBest = (verts best).getLast hneBest := by
      rw [htailBest]; simp only [show aHead + n + best - (a + 3 * n) = best by omega]
      exact htailBest_eq
    sep_step
    have htailB_val : tailB = (verts b).getLast hneB := by
      rw [htailB]; simp only [show aHead + n + b - (a + 3 * n) = b by omega]
      exact htailB_eq
    have hI' := h.mergeTwo hbest hb hBbest hBb hne hbn_len hbn_eq
    sep_run
    rw [blocksAssn_eq]
    sep_exists bnCurr,
      ((blkSize.set best ((verts best).length + (verts b).length)).set b 0),
      blkHead,
      (blkTail.set best ((verts b).getLast hneB)),
      (vNext.set ((verts best).getLast hneBest) ((verts b).head hneB)),
      (fun r => if r = best then verts best ++ verts b else if r = b then [] else verts r)
  · have hmul : blockPotUnit * (blockPotential n (mergeTwoBlocks B best b) + (verts b).length) ≤
        blockPotUnit * blockPotential n B := Nat.mul_le_mul_left blockPotUnit hpot
    have hdist : blockPotUnit * (blockPotential n (mergeTwoBlocks B best b) + (verts b).length) =
        blockPotUnit * blockPotential n (mergeTwoBlocks B best b) +
        blockPotUnit * (verts b).length := Nat.mul_add ..
    have hle : (blockPotUnit * blockPotential n (mergeTwoBlocks B best b) : ℕ) +
        (blockPotUnit * (verts b).length : ℕ) ≤ blockPotUnit * blockPotential n B := by omega
    omega
  · exact ⟨h.chain b hb, h.nodup b hb, fun _ hu => hu, hlenN, fun u hu => by
      simp only [and_not_self, ↓reduceIte]; exact h.name_eq u hu⟩

/-! ### Helper lemmas for merging a set `X` of blocks -/

private def mergePrefix (B : ℕ → ℕ) (ys : List ℕ) (best : ℕ) : ℕ → ℕ :=
  fun v => if B v ∈ ys then best else B v

private theorem mergeTwoBlocks_prefix {B : ℕ → ℕ} {xs : List ℕ} {best b : ℕ}
    (hbest : best ≠ b) :
    mergeTwoBlocks (mergePrefix B xs best) best b = mergePrefix B (xs ++ [b]) best := by
  funext v
  unfold mergeTwoBlocks mergePrefix
  simp only [List.mem_append, List.mem_singleton]
  by_cases h1 : B v ∈ xs
  · simp only [h1, ↓reduceIte, hbest, true_or]
  · by_cases h2 : B v = b
    · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, or_true]
    · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, or_false]

private theorem mergePrefix_nil (B : ℕ → ℕ) (best : ℕ) : mergePrefix B [] best = B := by
  funext v; simp [mergePrefix]

private theorem mergePrefix_snoc_best {B : ℕ → ℕ} {xs : List ℕ} {best : ℕ} :
    mergePrefix B (xs ++ [best]) best = mergePrefix B xs best := by
  funext v
  unfold mergePrefix
  simp only [List.mem_append, List.mem_singleton]
  by_cases h1 : B v ∈ xs
  · simp [h1]
  · by_cases h2 : B v = best <;> simp [h1, h2]

private theorem mergePrefix_eq_finset (B : ℕ → ℕ) (xs : List ℕ) (best : ℕ) :
    mergePrefix B xs best = fun v => if B v ∈ xs.toFinset then best else B v := by
  funext v; simp [mergePrefix]

private theorem blockSize_mergePrefix_best_ge {n : ℕ} {B : ℕ → ℕ} {ys : List ℕ} {best : ℕ} :
    blockSize n B best ≤ blockSize n (mergePrefix B ys best) best := by
  unfold blockSize mergePrefix
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
  refine ⟨hv.1, ?_⟩
  by_cases h : B v ∈ ys
  · simp [h]
  · simp [hv.2]

private theorem blockSize_mergePrefix_not_mem {n : ℕ} {B : ℕ → ℕ} {ys : List ℕ} {best b : ℕ}
    (hb : b ∉ ys) (hne : b ≠ best) :
    blockSize n (mergePrefix B ys best) b = blockSize n B b := by
  unfold blockSize mergePrefix
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases h : B v ∈ ys
  · simp only [h, ↓reduceIte]
    constructor
    · rintro ⟨_, hEq⟩; exact absurd hEq.symm hne
    · rintro ⟨_, hEq⟩; exact absurd (hEq ▸ h) hb
  · simp only [h, ↓reduceIte]

private theorem mergePrefix_take_succ {B : ℕ → ℕ} {xs : List ℕ} {i best : ℕ} (hi : i < xs.length) :
    mergePrefix B (xs.take (i + 1)) best = mergePrefix B (xs.take i ++ [xs[i]]) best := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

/-! ### Merging a set `X` of blocks in `O(|X|)` amortized time (`blocksMerge`) -/

wram_def blocksMerge (findLargest mergeTwo : ℕ) (a, n, xArr, xLen) {
  best := findLargest(a, n, xArr, xLen)
  for i in 0 .. xLen {
    b := mem[xArr + i]
    if b == best {
      t := 0
    } else {
      t := mergeTwo(a, n, best, b)
    }
    t := 0
  }
  return best
}

/-- Merge a nonempty `Nodup` list `xs` of distinct active blocks into a largest block `best ∈ xs`,
returning `best`. The resulting block map `fun v => if B v ∈ xs.toFinset then best else B v`
equals `(step5State out best).blk` whenever `xs.toFinset = out.X`. -/
def blocksMergeSpec (w : ℕ) : Spec (ℕ × (ℕ → ℕ) × List ℕ) where
  pre := fun (n, B, xs) args => ⨆ (a : ℕ) (xArr : ℕ),
    ⌜args = [a, n, xArr, xs.length] ∧ xs ≠ [] ∧ xs.Nodup ∧
      (∀ b ∈ xs, b < n ∧ B b = b) ∧ 1 < 2 ^ w⌝ *
    blocksAssn a n B * Assn.list xArr xs
  post := fun (n, B, xs) args r => ⨆ (a : ℕ) (xArr : ℕ),
    ⌜args = [a, n, xArr, xs.length] ∧ r ∈ xs ∧
      (∀ b ∈ xs, blockSize n B b ≤ blockSize n B r)⌝ *
    blocksAssn a n (fun v => if B v ∈ xs.toFinset then r else B v) * Assn.list xArr xs

theorem blocksMerge_meets {w : ℕ} {p : Program} {f findLargest mergeTwo : ℕ}
    {K1 K2 : ℕ}
    (hp : p.procs[f]? = some (blocksMerge findLargest mergeTwo))
    (hfind : Meets w p findLargest
      ((blocksFindLargestSpec w).withCost fun x _ => K1 * (x.2.2.length + 1)))
    (hmerge : Meets w p mergeTwo (blocksMergeTwoSpec.withCost fun _ _ => K2 * 1)) :
    Meets w p f ((blocksMergeSpec w).withCost fun x _ =>
      K1 * (x.2.2.length + 1) + (K2 + 40) * x.2.2.length + 30) := by
  sep_enter ⟨n, B, xs⟩ with hne hnd hall h1
  have hall_lt : ∀ b ∈ xs, b < n := fun b hb => (hall b hb).1
  sep_step from (n, B, xs) with hbest_mem hbest_max
  have hbest_lt : best < n := (hall best hbest_mem).1
  have hBbest : B best = best := (hall best hbest_mem).2
  sep_apply (congrArg (blocksAssn a n) (mergePrefix_nil B best).symm)
  sep_for (fun i (tb : ℕ) =>
    ⟨[a, n, xArr, xs.length, best, i, tb, 0],
     i ≤ xs.length,
     ((K2 + 25) * (xs.length - i) : ℕ) + 10,
     [blocksAssn a n (mergePrefix B (xs.take i) best), Assn.list xArr xs]⟩)
    with tb
  · have hb_mem : xs[i] ∈ xs := List.getElem_mem hhi
    have hb_lt : xs[i] < n := (hall xs[i] hb_mem).1
    have hBb : B xs[i] = xs[i] := (hall xs[i] hb_mem).2
    sep_step
    sep_step
    · -- `xs[i] = best`
      have hsame : mergePrefix B (xs.take (i + 1)) best = mergePrefix B (xs.take i) best := by
        rw [mergePrefix_take_succ hhi, hcond, mergePrefix_snoc_best]
      sep_step
      rw [hsame]
      sep_step
    · -- `xs[i] ≠ best`
      have hb_not_take : xs[i] ∉ xs.take i := by
        intro hmem
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
        have hjlt : j < i := by simp at hj; omega
        have hjlen : j < xs.length := by omega
        rw [List.getElem_take] at hjeq
        have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, hjlen⟩) (a₂ := ⟨i, hhi⟩) hjeq
        simp at this; omega
      have hBi_best : mergePrefix B (xs.take i) best best = best := by
        unfold mergePrefix; by_cases h : B best ∈ xs.take i <;> simp [hBbest]
      have hBi_b : mergePrefix B (xs.take i) best xs[i] = xs[i] := by
        unfold mergePrefix; simp [hBb, hb_not_take]
      have hsz_le : blockSize n (mergePrefix B (xs.take i) best) xs[i] ≤
          blockSize n (mergePrefix B (xs.take i) best) best := by
        rw [blockSize_mergePrefix_not_mem hb_not_take hcond]
        exact le_trans (hbest_max xs[i] hb_mem) blockSize_mergePrefix_best_ge
      sep_step from (n, mergePrefix B (xs.take i) best)
      have hupd : mergeTwoBlocks (mergePrefix B (xs.take i) best) best xs[i] =
          mergePrefix B (xs.take (i + 1)) best := by
        rw [mergePrefix_take_succ hhi, mergeTwoBlocks_prefix (Ne.symm hcond)]
      rw [hupd]
      sep_step
  · rw [List.take_length, mergePrefix_eq_finset]
    sep_run

/-! ### Module bundling all Blocks procedures -/

/-- The `WordRAM.Module` holding all Blocks data-structure procedures. -/
def blocksMod : Module String :=
  ⟨[("blocksInit", fun _ => blocksInit),
    ("blockOf", fun _ => blockOf),
    ("blockSizeOf", fun _ => blockSizeOf),
    ("blocksFindLargest", fun _ => blocksFindLargest),
    ("blocksMergeTwo", fun _ => blocksMergeTwo),
    ("blocksMerge", fun idx => blocksMerge (idx "blocksFindLargest") (idx "blocksMergeTwo"))]⟩

/-- Every procedure in `blocksMod` meets its specification with an explicit, word-size-independent
Section 4.4 / Lemma 4.6 amortized cost bound. -/
theorem blocksMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : blocksMod.Placed p idx) :
    Meets w p (idx "blocksInit")
      ((blocksInitSpec w).withCost fun n _ => 80 * (n * (Nat.log 2 n + 1) + 1)) ∧
    Meets w p (idx "blockOf") (blockOfSpec.withCost fun _ _ => 10) ∧
    Meets w p (idx "blockSizeOf") (blockSizeOfSpec.withCost fun _ _ => 15) ∧
    Meets w p (idx "blocksFindLargest")
      ((blocksFindLargestSpec w).withCost fun x _ => 40 * (x.2.2.length + 1)) ∧
    Meets w p (idx "blocksMergeTwo") (blocksMergeTwoSpec.withCost fun _ _ => 140) ∧
    Meets w p (idx "blocksMerge")
      ((blocksMergeSpec w).withCost fun x _ => 220 * (x.2.2.length + 1)) := by
  have hinit : Meets w p (idx "blocksInit")
      ((blocksInitSpec w).withCost fun n _ => 80 * (n * (Nat.log 2 n + 1) + 1)) :=
    (blocksInit_meets (hp.get (n := "blocksInit") (b := fun _ => blocksInit) (by simp [blocksMod]))).withCost_mono
      fun n _ => by
        have h1 : n * (Nat.log 2 n + 1) = n * Nat.log 2 n + n := by ring
        rw [h1]
        have h2 : 80 * (n * Nat.log 2 n + n + 1) =
            30 * (n * Nat.log 2 n) + 50 * (n * Nat.log 2 n) + 80 * n + 80 := by ring
        unfold blockPotUnit
        omega
  have hfind : Meets w p (idx "blocksFindLargest")
      ((blocksFindLargestSpec w).withCost fun x _ => 40 * (x.2.2.length + 1)) :=
    (blocksFindLargest_meets
      (hp.get (n := "blocksFindLargest") (b := fun _ => blocksFindLargest) (by simp [blocksMod]))).withCost_mono
      fun _ _ => by omega
  have htwo : Meets w p (idx "blocksMergeTwo") (blocksMergeTwoSpec.withCost fun _ _ => 140) :=
    blocksMergeTwo_meets
      (hp.get (n := "blocksMergeTwo") (b := fun _ => blocksMergeTwo) (by simp [blocksMod]))
  have hmerge : Meets w p (idx "blocksMerge")
      ((blocksMergeSpec w).withCost fun x _ => 220 * (x.2.2.length + 1)) :=
    (blocksMerge_meets (K1 := 40) (K2 := 140)
      (hp.get (n := "blocksMerge")
        (b := fun idx => blocksMerge (idx "blocksFindLargest") (idx "blocksMergeTwo"))
        (by simp [blocksMod]))
      hfind htwo).withCost_mono fun _ _ => by omega
  exact
    ⟨hinit,
     blockOf_meets (hp.get (n := "blockOf") (b := fun _ => blockOf) (by simp [blocksMod])),
     blockSizeOf_meets (hp.get (n := "blockSizeOf") (b := fun _ => blockSizeOf) (by simp [blocksMod])),
     hfind,
     htwo,
     hmerge⟩

theorem blocksMod_noRand : blocksMod.NoRand := by wram_no_rand

end Arboricity.Add
