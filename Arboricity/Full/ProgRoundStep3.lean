module

public import Arboricity.Full.Rounds
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
public import WordRAM.Std.ListFacts
import Mathlib.Data.Finset.Card

/-!
# Step 3 of Algorithm 4: subgraph scan and coloring lift

This file implements the word-RAM helper procedures for Step 3 of Algorithm 4 (`PartitionRounds`,
Sections 6.2–6.3):

* `markFlags (sAddr, flagAddr)`: marks every vertex of a length-prefixed vertex list `S` in a
  zero-initialized flag array of length `n`, producing `flagArray n S.toFinset` in `O(|S| + 1)`
  time.
* `buildDiff (dAddr, inAAddr, outAddr)`: scans a duplicate-free vertex list `D` against the flag
  array of `A` to write the length-prefixed list `diffList A D` representing `D \ A` in
  `O(|D| + 1)` time.
* `scanSubgraph (eAddr, m, cAddr, inAAddr, inDAddr, hEdgesAddr, edgeMapAddr, cHAddr)`: scans the
  edges of `G` once using the flag arrays of `A` and `D` to build `H = G.deleteVerts A =
  G.inducedSubgraph (V \ A)` in input order, the edge-index map `keptEdgeIndices G (V \ A)`, the
  restricted coloring `restrictColoring G (V \ A) c₀` of `H - (D \ A)`, and a flag indicating
  whether any edge of `H` meets `D \ A`, in `O(m + 1)` time.
* `liftColoringProg (m, edgeMapAddr, cHAddr, cAddr)`: lifts a coloring of `H = G - A` back to `G`
  via the edge-index map (`liftColoring G (V \ A) cH`), zeroing edges meeting `A`, in `O(m + 1)`
  time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

/-! ### Pure definitions and mathematical lemmas for Step 3 -/

/-- For a valid multigraph `G`, the edge indices kept by `G.deleteVerts A` equal
`keptEdgeIndices G (Finset.range G.n \ A)`. -/
theorem deleteVerts_kept_eq {G : Multigraph} (hG : G.IsValid) (A : Finset ℕ) :
    ((List.range G.m).filter fun j => decide (¬ G.IsMeeting A j)) =
      keptEdgeIndices G (Finset.range G.n \ A) := by
  unfold keptEdgeIndices
  refine List.filter_congr fun j hj => ?_
  have hjlt : j < G.m := List.mem_range.mp hj
  simp only [decide_eq_decide]
  exact (isInside_sdiff_iff_not_isMeeting hG A hjlt).symm

/-- For a valid multigraph `G`, `G.deleteVerts A` equals
`G.inducedSubgraph (Finset.range G.n \ A)`. -/
theorem deleteVerts_eq_inducedSubgraph {G : Multigraph} (hG : G.IsValid) (A : Finset ℕ) :
    G.deleteVerts A = G.inducedSubgraph (Finset.range G.n \ A) := by
  unfold Multigraph.deleteVerts Multigraph.inducedSubgraph
  rw [deleteVerts_kept_eq hG A]
  rfl

/-- Boolean `0`/`1` flag array of length `n` indicating membership in `S`. -/
def flagArray (n : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ S then 1 else 0

theorem flagArray_length (n : ℕ) (S : Finset ℕ) : (flagArray n S).length = n := by
  simp [flagArray]

theorem flagArray_getElem (n : ℕ) (S : Finset ℕ) {v : ℕ} (hv : v < n) :
    (flagArray n S)[v]'(by rw [flagArray_length]; exact hv) = if v ∈ S then 1 else 0 := by
  simp [flagArray]

theorem flagArray_empty (n : ℕ) : flagArray n ∅ = List.replicate n 0 := by
  refine List.ext_getElem (by simp [flagArray]) fun i hi _ => ?_
  simp [flagArray]

theorem flagArray_set_insert (n : ℕ) (S : Finset ℕ) {v : ℕ} (hv : v < n) :
    (flagArray n S).set v 1 = flagArray n (insert v S) := by
  refine List.ext_getElem (by simp [flagArray]) fun i hi _ => ?_
  have hi' : i < n := by simp [flagArray] at hi; exact hi
  by_cases hiv : i = v
  · subst hiv
    simp [flagArray]
  · rw [List.getElem_set_ne (Ne.symm hiv)]
    simp [flagArray, hiv]

/-- Filter `xs` to the elements not in `A`, preserving order. -/
def diffList (A : Finset ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun v => decide (v ∉ A)

theorem diffList_nodup {A : Finset ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    (diffList A xs).Nodup :=
  hnd.filter _

theorem diffList_toFinset (A : Finset ℕ) (xs : List ℕ) :
    (diffList A xs).toFinset = xs.toFinset \ A := by
  ext v
  simp [diffList]

theorem diffList_length_le (A : Finset ℕ) (xs : List ℕ) :
    (diffList A xs).length ≤ xs.length :=
  List.length_filter_le _ _

theorem diffList_mem_lt {A : Finset ℕ} {xs : List ℕ} {n : ℕ} (h : ∀ v ∈ xs, v < n) :
    ∀ v ∈ diffList A xs, v < n :=
  fun v hv => h v (List.mem_of_mem_filter hv)

theorem diffList_take_succ (A : Finset ℕ) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    diffList A (xs.take (i + 1)) =
      if xs[i]'hi ∈ A then diffList A (xs.take i) else diffList A (xs.take i) ++ [xs[i]'hi] := by
  unfold diffList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : xs[i]'hi ∈ A <;> simp [h]

/-- Helper for appending one element into a zero-padded array `ys ++ replicate (cap - ys.length) 0`. -/
theorem set_append_replicate_zero {ys : List ℕ} {cap v : ℕ} (h : ys.length < cap) :
    (ys ++ List.replicate (cap - ys.length) 0).set ys.length v =
      (ys ++ [v]) ++ List.replicate (cap - (ys ++ [v]).length) 0 := by
  refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
  have hk_lt : k < cap := by simp at hk; omega
  by_cases hky : k = ys.length
  · subst hky
    rw [List.getElem_set_self (by simp; omega)]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
    simp
  · rw [List.getElem_set_ne (Ne.symm hky)]
    by_cases hlt : k < ys.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; omega),
        List.getElem_append_left hlt]
    · have hgt : ys.length < k := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp

/-- Helper for writing two consecutive words `[u, v]` into a zero-padded array
`ys ++ replicate (cap - ys.length) 0`. -/
theorem set_two_append_replicate_zero {ys : List ℕ} {cap u v : ℕ} (h : ys.length + 1 < cap) :
    ((ys ++ List.replicate (cap - ys.length) 0).set ys.length u).set (ys.length + 1) v =
      (ys ++ [u, v]) ++ List.replicate (cap - (ys ++ [u, v]).length) 0 := by
  rw [set_append_replicate_zero (by omega)]
  have hlen : (ys ++ [u]).length = ys.length + 1 := by simp
  rw [← hlen, set_append_replicate_zero (by simp; omega)]
  simp [List.append_assoc]

/-- Zero-padded array with `0` already at position `ys.length` equals `(ys ++ [0]) ++ rest`. -/
theorem append_zero_replicate {ys : List ℕ} {cap : ℕ} (h : ys.length < cap) :
    ys ++ List.replicate (cap - ys.length) 0 =
      (ys ++ [0]) ++ List.replicate (cap - (ys ++ [0]).length) 0 := by
  have hsub : cap - ys.length = (cap - (ys ++ [0]).length) + 1 := by simp; omega
  rw [hsub, List.replicate_succ]
  simp [List.append_assoc]

/-- Prefix of kept edge indices in `G - A` among edges `0, …, j - 1`. -/
def keepPrefix (G : Multigraph) (A : Finset ℕ) (j : ℕ) : List ℕ :=
  (List.range j).filter fun idx => decide (¬ G.IsMeeting A idx)

/-- Prefix of flattened edge cells of `G - A` among edges `0, …, j - 1`. -/
def hEdgesPrefix (G : Multigraph) (A : Finset ℕ) (j : ℕ) : List ℕ :=
  (keepPrefix G A j).flatMap fun idx =>
    match G.edges[idx]? with
    | some (u, v) => [u, v]
    | none => []

/-- Coloring `c₁` zeroed out on edges meeting `D \ A`, as in `step3_restricted_coloringOff`. -/
def step3ZeroedColor (G : Multigraph) (D A : Finset ℕ) (c₁ : ℕ → ℕ) (idx : ℕ) : ℕ :=
  if G.IsMeeting (D \ A) idx then 0 else c₁ idx

/-- Prefix of the restricted coloring of `H = G - A` among edges `0, …, j - 1`. -/
def cHPrefix (G : Multigraph) (D A : Finset ℕ) (c₁ : ℕ → ℕ) (j : ℕ) : List ℕ :=
  (keepPrefix G A j).map (step3ZeroedColor G D A c₁)

/-- `1` if some edge `idx < j` lies in `G - A` and meets `D \ A`, else `0`. -/
def hasMeetPrefix (G : Multigraph) (D A : Finset ℕ) (j : ℕ) : ℕ :=
  if ∃ idx < j, ¬ G.IsMeeting A idx ∧ G.IsMeeting (D \ A) idx then 1 else 0

theorem keepPrefix_zero (G : Multigraph) (A : Finset ℕ) : keepPrefix G A 0 = [] := rfl

theorem hEdgesPrefix_zero (G : Multigraph) (A : Finset ℕ) : hEdgesPrefix G A 0 = [] := rfl

theorem cHPrefix_zero (G : Multigraph) (D A : Finset ℕ) (c₁ : ℕ → ℕ) :
    cHPrefix G D A c₁ 0 = [] := rfl

theorem hasMeetPrefix_zero (G : Multigraph) (D A : Finset ℕ) :
    hasMeetPrefix G D A 0 = 0 := by
  simp [hasMeetPrefix]

theorem keepPrefix_length_le (G : Multigraph) (A : Finset ℕ) (j : ℕ) :
    (keepPrefix G A j).length ≤ j := by
  simpa [keepPrefix] using List.length_filter_le (fun idx => decide (¬ G.IsMeeting A idx)) (List.range j)

theorem hEdgesPrefix_length {G : Multigraph} (A : Finset ℕ) {j : ℕ} (hj : j ≤ G.m) :
    (hEdgesPrefix G A j).length = 2 * (keepPrefix G A j).length := by
  unfold hEdgesPrefix
  let fn : ℕ → List ℕ := fun idx =>
    match G.edges[idx]? with
    | some (u, v) => [u, v]
    | none => []
  change ((keepPrefix G A j).flatMap fn).length = 2 * (keepPrefix G A j).length
  have hmem : ∀ idx ∈ keepPrefix G A j, (fn idx).length = 2 := by
    intro idx hidx
    have hlt : idx < j := List.mem_range.mp (List.mem_of_mem_filter hidx)
    have hltm : idx < G.edges.length := by unfold Multigraph.m at hj; omega
    dsimp only [fn]
    rw [List.getElem?_eq_getElem hltm]
    rfl
  generalize keepPrefix G A j = l at hmem ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hmem a List.mem_cons_self
    have hl := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [ha, hl]
    omega

theorem cHPrefix_length (G : Multigraph) (D A : Finset ℕ) (c₁ : ℕ → ℕ) (j : ℕ) :
    (cHPrefix G D A c₁ j).length = (keepPrefix G A j).length := by
  simp [cHPrefix]

theorem keepPrefix_succ (G : Multigraph) (A : Finset ℕ) (j : ℕ) :
    keepPrefix G A (j + 1) =
      if G.IsMeeting A j then keepPrefix G A j else keepPrefix G A j ++ [j] := by
  unfold keepPrefix
  rw [List.range_succ, List.filter_append]
  by_cases h : G.IsMeeting A j <;> simp [h]

theorem hEdgesPrefix_succ {G : Multigraph} (A : Finset ℕ) {j : ℕ} (hj : j < G.m) :
    hEdgesPrefix G A (j + 1) =
      if G.IsMeeting A j then hEdgesPrefix G A j
      else hEdgesPrefix G A j ++ [(G.edges[j]'hj).1, (G.edges[j]'hj).2] := by
  unfold hEdgesPrefix
  rw [keepPrefix_succ]
  split_ifs with h
  · rfl
  · rw [List.flatMap_append, List.flatMap_singleton, List.getElem?_eq_getElem hj]

theorem cHPrefix_succ (G : Multigraph) (D A : Finset ℕ) (c₁ : ℕ → ℕ) (j : ℕ) :
    cHPrefix G D A c₁ (j + 1) =
      if G.IsMeeting A j then cHPrefix G D A c₁ j
      else cHPrefix G D A c₁ j ++ [step3ZeroedColor G D A c₁ j] := by
  unfold cHPrefix
  rw [keepPrefix_succ]
  split_ifs <;> simp

theorem hasMeetPrefix_succ (G : Multigraph) (D A : Finset ℕ) (j : ℕ) :
    hasMeetPrefix G D A (j + 1) =
      if ¬ G.IsMeeting A j ∧ G.IsMeeting (D \ A) j then 1 else hasMeetPrefix G D A j := by
  unfold hasMeetPrefix
  by_cases hcur : ¬ G.IsMeeting A j ∧ G.IsMeeting (D \ A) j
  · have hex : ∃ idx < j + 1, ¬ G.IsMeeting A idx ∧ G.IsMeeting (D \ A) idx :=
      ⟨j, by omega, hcur⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hex h), ite_eq_left_iff.mpr (fun h => absurd hcur h)]
  · simp only [hcur, ↓reduceIte]
    congr 1
    apply propext
    constructor
    · rintro ⟨idx, hlt, h1, h2⟩
      by_cases heq : idx = j
      · subst heq; exact absurd ⟨h1, h2⟩ hcur
      · exact ⟨idx, by omega, h1, h2⟩
    · rintro ⟨idx, hlt, h1, h2⟩
      exact ⟨idx, by omega, h1, h2⟩

theorem keepPrefix_m_eq {G : Multigraph} (hG : G.IsValid) (A : Finset ℕ) :
    keepPrefix G A G.m = keptEdgeIndices G (Finset.range G.n \ A) :=
  deleteVerts_kept_eq hG A

theorem hEdgesPrefix_m_eq (G : Multigraph) (A : Finset ℕ) :
    hEdgesPrefix G A G.m = edgeCells (G.deleteVerts A).edges := by
  unfold hEdgesPrefix edgeCells Multigraph.deleteVerts Multigraph.keepEdges keepPrefix
  induction (List.range G.m).filter (fun idx => decide (¬ G.IsMeeting A idx)) with
  | nil => rfl
  | cons idx rest ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    cases h : G.edges[idx]? with
    | none => simp [ih]
    | some e =>
      rcases e with ⟨u, v⟩
      simp [ih]

theorem cHPrefix_m_eq {G : Multigraph} (hG : G.IsValid) (D A : Finset ℕ) (c₁ : ℕ → ℕ) :
    cHPrefix G D A c₁ G.m =
      (List.range (G.deleteVerts A).m).map
        (restrictColoring G (Finset.range G.n \ A) (step3ZeroedColor G D A c₁)) := by
  rw [deleteVerts_eq_inducedSubgraph hG A, inducedSubgraph_m_eq_kept_length]
  unfold cHPrefix restrictColoring
  rw [keepPrefix_m_eq hG A]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < (keptEdgeIndices G (Finset.range G.n \ A)).length := by simpa using hi
  simp [hi']

theorem edgeCells_getElem_even (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j]'(by rw [length_edgeCells]; omega) = (es[j]'hj).1 := by
  induction es generalizing j with
  | nil => cases hj
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < es.length := by simpa using hj
      have := ih hj'
      have hidx : (j + 1) + (j + 1) = (j + j) + 2 := by omega
      simpa [edgeCells, hidx] using this

theorem edgeCells_getElem_odd (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[(j + j) + 1]'(by rw [length_edgeCells]; omega) = (es[j]'hj).2 := by
  induction es generalizing j with
  | nil => cases hj
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < es.length := by simpa using hj
      have := ih hj'
      have hidx : ((j + 1) + (j + 1)) + 1 = ((j + j) + 1) + 2 := by omega
      simpa [edgeCells, hidx] using this

/-! ### Procedure 1: `markFlags` -/

/-- Mark every vertex in the length-prefixed list at `sAddr` in the zero-initialized flag array
at `flagAddr`. -/
wram_def markFlags (sAddr, flagAddr) {
  len := mem[sAddr]
  base := sAddr + 1
  for i in 0 .. len {
    v := mem[base + i]
    mem[flagAddr + v] := 1
  }
  return 0
}

/-- Specification of `markFlags`: populates `flagArray n xs.toFinset` at `flagAddr` from
`Assn.seq sAddr xs` in `O(xs.length + 1)` time. -/
def markFlagsSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, xs) args => ⨆ (sAddr : ℕ) (flagAddr : ℕ),
    ⌜args = [sAddr, flagAddr] ∧ (∀ v ∈ xs, v < n) ∧ sAddr + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.seq sAddr xs * Assn.list flagAddr (List.replicate n 0)
  post := fun (n, xs) args v => ⨆ (sAddr : ℕ) (flagAddr : ℕ),
    ⌜args = [sAddr, flagAddr] ∧ v = 0⌝ *
      Assn.seq sAddr xs * Assn.list flagAddr (flagArray n xs.toFinset)

theorem markFlags_noRand : markFlags.NoRand := by
  simp [markFlags, forRange, forUp, Stmt.NoRand]

private theorem seq_unfold (a : ℕ) (l : List ℕ) :
    Assn.seq a l = (a ↦ l.length) * Assn.list (a + 1) l := rfl

theorem markFlags_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markFlags) :
    Meets w p f ((markFlagsSpec w).withCost fun x _ => 25 * x.2.length + 30) := by
  sep_enter ⟨n, xs⟩ with hlt hs1 h1
  sep_apply seq_unfold sAddr xs
  sep_apply (show Assn.list flagAddr (List.replicate n 0) =
      Assn.list flagAddr (flagArray n (xs.take 0).toFinset) by simp [flagArray_empty])
  sep_run
  sep_for (fun i (v : ℕ) =>
    ⟨[sAddr, flagAddr, xs.length, sAddr + 1, i, v], i ≤ xs.length,
      14 * (xs.length - i) + 4,
      [sAddr ↦ xs.length, Assn.list (sAddr + 1) xs,
       Assn.list flagAddr (flagArray n (xs.take i).toFinset)]⟩) with v
  · have hv_lt : xs[i]'hhi < n := hlt _ (List.getElem_mem hhi)
    have hfl : (flagArray n (xs.take i).toFinset).length = n := flagArray_length n _
    sep_run
    rw [flagArray_set_insert n _ hv_lt]
    congr 1
    ext x
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases hti : t = i
      · subst hti; exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, rfl⟩
  · rw [List.take_length]
    sep_apply (seq_unfold sAddr xs).symm
    sep_run

/-! ### Procedure 2: `buildDiff` -/

/-- Build the length-prefixed list `D \ A` at `outAddr` from `D` (at `dAddr`) and the flag array
of `A` (at `inAAddr`), returning `|D \ A|`. -/
wram_def buildDiff (dAddr, inAAddr, outAddr) {
  len := mem[dAddr]
  src := dAddr + 1
  dst := outAddr + 1
  cnt := 0
  for i in 0 .. len {
    v := mem[src + i]
    fl := mem[inAAddr + v]
    if fl == 0 {
      mem[dst + cnt] := v
      cnt := cnt + 1
    }
  }
  mem[outAddr] := cnt
  return cnt
}

/-- Specification of `buildDiff`: writes `Assn.seq outAddr (diffList A dList)` into a
zero-initialized buffer of length `cap + 1` (`dList.length ≤ cap`) in `O(dList.length + 1)` time. -/
def buildDiffSpec (w : ℕ) : Spec (ℕ × ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, cap, A, dList) args => ⨆ (dAddr : ℕ) (inAAddr : ℕ) (outAddr : ℕ),
    ⌜args = [dAddr, inAAddr, outAddr] ∧ (∀ v ∈ dList, v < n) ∧ dList.length ≤ cap ∧
      dAddr + 1 < 2 ^ w ∧ outAddr + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.seq dAddr dList * Assn.list inAAddr (flagArray n A) *
      Assn.list outAddr (List.replicate (cap + 1) 0)
  post := fun (n, _, A, dList) args v => ⨆ (dAddr : ℕ) (inAAddr : ℕ) (outAddr : ℕ),
    ⌜args = [dAddr, inAAddr, outAddr] ∧ v = (diffList A dList).length⌝ *
      Assn.seq dAddr dList * Assn.list inAAddr (flagArray n A) *
      Assn.seq outAddr (diffList A dList)

theorem buildDiff_noRand : buildDiff.NoRand := by
  simp [buildDiff, forRange, forUp, Stmt.NoRand]

private theorem replicate_succ_split (a cap : ℕ) :
    Assn.list a (List.replicate (cap + 1) 0) =
      (a ↦ 0) * Assn.list (a + 1) (List.replicate cap 0) := by
  rw [List.replicate_succ, Assn.list_cons]

private theorem seq_of_padded_list (outAddr cap : ℕ) (ys : List ℕ) :
    (outAddr ↦ ys.length) * Assn.list (outAddr + 1) (ys ++ List.replicate (cap - ys.length) 0) ≤
      Assn.seq outAddr ys * Assn.gc := by
  rw [Assn.list_append, seq_unfold, mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _))

theorem buildDiff_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildDiff) :
    Meets w p f ((buildDiffSpec w).withCost fun x _ => 40 * x.2.2.2.length + 50) := by
  sep_enter ⟨n, cap, A, dList⟩ with hlt hcap hd1 hout1 h1
  sep_apply seq_unfold dAddr dList
  sep_apply replicate_succ_split outAddr cap
  sep_apply (show Assn.list (outAddr + 1) (List.replicate cap 0) =
      Assn.list (outAddr + 1) (diffList A (dList.take 0) ++
        List.replicate (cap - (diffList A (dList.take 0)).length) 0) by simp [diffList])
  sep_run
  sep_for (fun i (tmp : ℕ × ℕ) =>
    ⟨[dAddr, inAAddr, outAddr, dList.length, dAddr + 1, outAddr + 1,
      (diffList A (dList.take i)).length, i, tmp.1, tmp.2],
      i ≤ dList.length,
      28 * (dList.length - i) + 12,
      [dAddr ↦ dList.length, Assn.list (dAddr + 1) dList,
       Assn.list inAAddr (flagArray n A), outAddr ↦ 0,
       Assn.list (outAddr + 1)
         (diffList A (dList.take i) ++
           List.replicate (cap - (diffList A (dList.take i)).length) 0)]⟩) with ⟨v, fl⟩
  · have hv_lt : dList[i]'hhi < n := hlt _ (List.getElem_mem hhi)
    have hfl_len : (flagArray n A).length = n := flagArray_length n A
    have hcur_le : (diffList A (dList.take i)).length ≤ i := by
      have h1' := diffList_length_le A (dList.take i)
      simp at h1'; omega
    have hcur_lt : (diffList A (dList.take i)).length < cap := by omega
    have hbuf_len : (diffList A (dList.take i) ++
        List.replicate (cap - (diffList A (dList.take i)).length) 0).length = cap := by
      simp; omega
    sep_step; sep_step
    have hget_fl : (flagArray n A)[dList[i]'hhi]'(by omega) =
        if dList[i]'hhi ∈ A then 1 else 0 := flagArray_getElem n A hv_lt
    by_cases hmem : dList[i]'hhi ∈ A
    · have hfl_eq : (flagArray n A)[dList[i]'hhi]'(by omega) = 1 := by simp [hget_fl, hmem]
      rw [hfl_eq] at hfl_1
      subst hfl_1
      sep_run
      · rw [diffList_take_succ A dList hhi, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      · rw [diffList_take_succ A dList hhi, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
    · have hfl_eq : (flagArray n A)[dList[i]'hhi]'(by omega) = 0 := by simp [hget_fl, hmem]
      rw [hfl_eq] at hfl_1
      subst hfl_1
      sep_run
      · rw [diffList_take_succ A dList hhi, ite_eq_right_iff.mpr (fun h => absurd h hmem)]
        exact set_append_replicate_zero hcur_lt
      · rw [diffList_take_succ A dList hhi, ite_eq_right_iff.mpr (fun h => absurd h hmem)]
        simp
  · rw [List.take_length]
    sep_step
    sep_apply (seq_unfold dAddr dList).symm
    sep_apply seq_of_padded_list outAddr cap (diffList A dList)
    sep_run

/-! ### Procedure 3: `scanSubgraph` -/

/-- Named input for `scanSubgraph`. -/
structure ScanSubgraphInput where
  G : Multigraph
  D : Finset ℕ
  A : Finset ℕ
  c₁ : ℕ → ℕ

/-- Scan `G` once using the flag arrays of `A` and `D` to build `H = G - A`, the edge-index map
`keptEdgeIndices G (V \ A)`, the restricted coloring of `H - (D \ A)`, and return `1` iff some
edge of `H` meets `D \ A`. -/
wram_def scanSubgraph (eAddr, m, cAddr, inAAddr, inDAddr, hEdgesAddr, edgeMapAddr, cHAddr) {
  emBase := edgeMapAddr + 1
  cnt := 0
  hasMeet := 0
  for j in 0 .. m {
    j2 := j + j
    u := mem[eAddr + j2]
    v := mem[eAddr + (j2 + 1)]
    fa := mem[inAAddr + u] + mem[inAAddr + v]
    if fa == 0 {
      c2 := cnt + cnt
      mem[hEdgesAddr + c2] := u
      mem[hEdgesAddr + (c2 + 1)] := v
      mem[emBase + cnt] := j
      fd := mem[inDAddr + u] + mem[inDAddr + v]
      if fd == 0 {
        mem[cHAddr + cnt] := mem[cAddr + j]
      } else {
        hasMeet := 1
      }
      cnt := cnt + 1
    }
  }
  mem[edgeMapAddr] := cnt
  return hasMeet
}

/-- Specification of `scanSubgraph`: builds `H = G.deleteVerts A = G.inducedSubgraph (V \ A)` in
input order, the length-prefixed edge map `keptEdgeIndices G (V \ A)` at `edgeMapAddr`, the
restricted coloring of `H - (D \ A)` at `cHAddr`, and returns `1` iff some edge of `H` meets
`D \ A`, in `O(G.m + 1)` time. -/
def scanSubgraphSpec (w : ℕ) : Spec ScanSubgraphInput where
  pre := fun x args => ⨆ (eAddr : ℕ) (cAddr : ℕ) (inAAddr : ℕ) (inDAddr : ℕ)
      (hEdgesAddr : ℕ) (edgeMapAddr : ℕ) (cHAddr : ℕ),
    ⌜args = [eAddr, x.G.m, cAddr, inAAddr, inDAddr, hEdgesAddr, edgeMapAddr, cHAddr] ∧
      x.G.IsValid ∧ edgeMapAddr + 1 < 2 ^ w ∧ 2 * x.G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c₁) *
      Assn.list inAAddr (flagArray x.G.n x.A) *
      Assn.list inDAddr (flagArray x.G.n x.D) *
      Assn.list hEdgesAddr (List.replicate (2 * x.G.m) 0) *
      Assn.list edgeMapAddr (List.replicate (x.G.m + 1) 0) *
      Assn.list cHAddr (List.replicate x.G.m 0)
  post := fun x args v => ⨆ (eAddr : ℕ) (cAddr : ℕ) (inAAddr : ℕ) (inDAddr : ℕ)
      (hEdgesAddr : ℕ) (edgeMapAddr : ℕ) (cHAddr : ℕ),
    ⌜args = [eAddr, x.G.m, cAddr, inAAddr, inDAddr, hEdgesAddr, edgeMapAddr, cHAddr] ∧
      (v = 0 ∨ v = 1) ∧
      (v = 1 ↔ ∃ j < x.G.m, ¬ x.G.IsMeeting x.A j ∧ x.G.IsMeeting (x.D \ x.A) j)⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c₁) *
      Assn.list inAAddr (flagArray x.G.n x.A) *
      Assn.list inDAddr (flagArray x.G.n x.D) *
      Assn.list hEdgesAddr (edgeCells (x.G.deleteVerts x.A).edges) *
      Assn.seq edgeMapAddr (keptEdgeIndices x.G (Finset.range x.G.n \ x.A)) *
      Assn.list cHAddr ((List.range (x.G.deleteVerts x.A).m).map
        (restrictColoring x.G (Finset.range x.G.n \ x.A)
          (step3ZeroedColor x.G x.D x.A x.c₁)))

theorem scanSubgraph_noRand : scanSubgraph.NoRand := by
  simp [scanSubgraph, forRange, forUp, Stmt.NoRand]

private theorem isMeeting_iff_flag_sum_ne_zero {G : Multigraph} {S : Finset ℕ} {j : ℕ}
    (hj : j < G.m) :
    G.IsMeeting S j ↔
      (if (G.edges[j]'hj).1 ∈ S then 1 else 0) + (if (G.edges[j]'hj).2 ∈ S then 1 else 0) ≠ 0 := by
  rw [Multigraph.isMeeting_iff]
  constructor
  · rintro ⟨e, he, hmem⟩
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
    subst he
    rcases hmem with h1 | h2
    · simp [h1]
    · simp [h2]
  · intro hne
    refine ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj, ?_⟩
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hne

private theorem isMeeting_sdiff_of_not_meeting {G : Multigraph} {D A : Finset ℕ} {j : ℕ}
    (hnotA : ¬ G.IsMeeting A j) :
    G.IsMeeting (D \ A) j ↔ G.IsMeeting D j := by
  rw [Multigraph.isMeeting_iff, Multigraph.isMeeting_iff]
  constructor
  · rintro ⟨e, he, h1 | h2⟩
    · exact ⟨e, he, Or.inl (Finset.mem_sdiff.mp h1).1⟩
    · exact ⟨e, he, Or.inr (Finset.mem_sdiff.mp h2).1⟩
  · rintro ⟨e, he, h1 | h2⟩
    · have hna : e.1 ∉ A := fun ha => hnotA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inl ha⟩)
      exact ⟨e, he, Or.inl (Finset.mem_sdiff.mpr ⟨h1, hna⟩)⟩
    · have hna : e.2 ∉ A := fun ha => hnotA (Multigraph.isMeeting_iff.mpr ⟨e, he, Or.inr ha⟩)
      exact ⟨e, he, Or.inr (Finset.mem_sdiff.mpr ⟨h2, hna⟩)⟩

private theorem list_drop_tail_le (a : ℕ) (xs tail : List ℕ) :
    Assn.list a (xs ++ tail) ≤ Assn.list a xs * Assn.gc := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _)

theorem scanSubgraph_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanSubgraph) :
    Meets w p f ((scanSubgraphSpec w).withCost fun x _ => 110 * x.G.m + 50) := by
  sep_enter ⟨G, D, A, c₁⟩ with hG hem1 h2m h2
  have heLen : (edgeCells G.edges).length = 2 * G.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  have hcLen : ((List.range G.m).map c₁).length = G.m := by simp
  have hA_len : (flagArray G.n A).length = G.n := flagArray_length G.n A
  have hD_len : (flagArray G.n D).length = G.n := flagArray_length G.n D
  sep_apply replicate_succ_split edgeMapAddr G.m
  sep_apply (show Assn.list hEdgesAddr (List.replicate (2 * G.m) 0) =
      Assn.list hEdgesAddr (hEdgesPrefix G A 0 ++
        List.replicate (2 * G.m - (hEdgesPrefix G A 0).length) 0) by simp [hEdgesPrefix_zero])
  sep_apply (show Assn.list (edgeMapAddr + 1) (List.replicate G.m 0) =
      Assn.list (edgeMapAddr + 1) (keepPrefix G A 0 ++
        List.replicate (G.m - (keepPrefix G A 0).length) 0) by simp [keepPrefix_zero])
  sep_apply (show Assn.list cHAddr (List.replicate G.m 0) =
      Assn.list cHAddr (cHPrefix G D A c₁ 0 ++
        List.replicate (G.m - (cHPrefix G D A c₁ 0).length) 0) by simp [cHPrefix_zero])
  sep_run
  sep_for (fun j (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[eAddr, G.m, cAddr, inAAddr, inDAddr, hEdgesAddr, edgeMapAddr, cHAddr,
      edgeMapAddr + 1, (keepPrefix G A j).length, hasMeetPrefix G D A j, j,
      tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2],
      j ≤ G.m,
      95 * (G.m - j) + 12,
      [Assn.list eAddr (edgeCells G.edges),
       Assn.list cAddr ((List.range G.m).map c₁),
       Assn.list inAAddr (flagArray G.n A),
       Assn.list inDAddr (flagArray G.n D),
       Assn.list hEdgesAddr (hEdgesPrefix G A j ++
         List.replicate (2 * G.m - (hEdgesPrefix G A j).length) 0),
       edgeMapAddr ↦ 0,
       Assn.list (edgeMapAddr + 1) (keepPrefix G A j ++
         List.replicate (G.m - (keepPrefix G A j).length) 0),
       Assn.list cHAddr (cHPrefix G D A c₁ j ++
         List.replicate (G.m - (cHPrefix G D A c₁ j).length) 0)]⟩) with ⟨j2, u, v, fa, c2, fd⟩
  · have hj_m : j < G.edges.length := hhi
    have he_val := hG (G.edges[j]'hj_m) (List.getElem_mem hj_m)
    have hu_lt : (G.edges[j]'hj_m).1 < G.n := he_val.1
    have hv_lt : (G.edges[j]'hj_m).2 < G.n := he_val.2.1
    have hcnt_le : (keepPrefix G A j).length ≤ j := keepPrefix_length_le G A j
    have hhe_len : (hEdgesPrefix G A j).length = 2 * (keepPrefix G A j).length :=
      hEdgesPrefix_length A (by omega)
    have hch_len : (cHPrefix G D A c₁ j).length = (keepPrefix G A j).length :=
      cHPrefix_length G D A c₁ j
    have hbuf_he : (hEdgesPrefix G A j ++
        List.replicate (2 * G.m - (hEdgesPrefix G A j).length) 0).length = 2 * G.m := by
      simp; omega
    have hbuf_kp : (keepPrefix G A j ++
        List.replicate (G.m - (keepPrefix G A j).length) 0).length = G.m := by
      simp; omega
    have hbuf_ch : (cHPrefix G D A c₁ j ++
        List.replicate (G.m - (cHPrefix G D A c₁ j).length) 0).length = G.m := by
      simp; omega
    have hget_u : (edgeCells G.edges)[j + j]'(by omega) = (G.edges[j]'hj_m).1 :=
      edgeCells_getElem_even G.edges hj_m
    have hget_v : (edgeCells G.edges)[(j + j) + 1]'(by omega) = (G.edges[j]'hj_m).2 :=
      edgeCells_getElem_odd G.edges hj_m
    sep_step; sep_step; sep_step
    rw [hget_u] at hu_1
    rw [hget_v] at hv_1
    subst hu_1 hv_1
    have hfa1 : (flagArray G.n A)[(G.edges[j]'hj_m).1]'(by omega) =
        if (G.edges[j]'hj_m).1 ∈ A then 1 else 0 := flagArray_getElem G.n A hu_lt
    have hfa2 : (flagArray G.n A)[(G.edges[j]'hj_m).2]'(by omega) =
        if (G.edges[j]'hj_m).2 ∈ A then 1 else 0 := flagArray_getElem G.n A hv_lt
    have hfa_lt : (flagArray G.n A)[(G.edges[j]'hj_m).1]'(by omega) +
        (flagArray G.n A)[(G.edges[j]'hj_m).2]'(by omega) < 2 ^ w := by
      rw [hfa1, hfa2]; split_ifs <;> omega
    sep_step
    rw [hfa1, hfa2] at hfa_1
    by_cases hmeetA : G.IsMeeting A j
    · have hsum_ne : (if (G.edges[j]'hj_m).1 ∈ A then 1 else 0) +
          (if (G.edges[j]'hj_m).2 ∈ A then 1 else 0) ≠ 0 :=
        (isMeeting_iff_flag_sum_ne_zero hhi).mp hmeetA
      have hfa_ne : fa_1 ≠ 0 := by omega
      sep_run
      · rw [hEdgesPrefix_succ A hhi, ite_eq_left_iff.mpr (fun h => absurd hmeetA h)]
      · rw [keepPrefix_succ, ite_eq_left_iff.mpr (fun h => absurd hmeetA h)]
      · rw [cHPrefix_succ, ite_eq_left_iff.mpr (fun h => absurd hmeetA h)]
      · rw [keepPrefix_succ, ite_eq_left_iff.mpr (fun h => absurd hmeetA h)]
      · rw [hasMeetPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd hmeetA h.1)]
    · have hsum_eq : (if (G.edges[j]'hj_m).1 ∈ A then 1 else 0) +
          (if (G.edges[j]'hj_m).2 ∈ A then 1 else 0) = 0 := by
        by_contra hne
        exact hmeetA ((isMeeting_iff_flag_sum_ne_zero hhi).mpr hne)
      rw [hsum_eq] at hfa_1
      subst hfa_1
      have hfd1 : (flagArray G.n D)[(G.edges[j]'hj_m).1]'(by omega) =
          if (G.edges[j]'hj_m).1 ∈ D then 1 else 0 := flagArray_getElem G.n D hu_lt
      have hfd2 : (flagArray G.n D)[(G.edges[j]'hj_m).2]'(by omega) =
          if (G.edges[j]'hj_m).2 ∈ D then 1 else 0 := flagArray_getElem G.n D hv_lt
      have hfd_lt : (flagArray G.n D)[(G.edges[j]'hj_m).1]'(by omega) +
          (flagArray G.n D)[(G.edges[j]'hj_m).2]'(by omega) < 2 ^ w := by
        rw [hfd1, hfd2]; split_ifs <;> omega
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      rw [hfd1, hfd2] at hfd_1
      by_cases hmeetD : G.IsMeeting D j
      · have hmeetDA : G.IsMeeting (D \ A) j :=
          (isMeeting_sdiff_of_not_meeting hmeetA).mpr hmeetD
        have hfd_ne : (if (G.edges[j]'hj_m).1 ∈ D then 1 else 0) +
            (if (G.edges[j]'hj_m).2 ∈ D then 1 else 0) ≠ 0 :=
          (isMeeting_iff_flag_sum_ne_zero hhi).mp hmeetD
        have hfd1_ne : fd_1 ≠ 0 := by omega
        sep_run
        · rw [hEdgesPrefix_succ A hhi, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]
          have h2eq : c2_1 = (hEdgesPrefix G A j).length := by omega
          rw [h2eq]
          exact set_two_append_replicate_zero (cap := 2 * G.m) (by omega)
        · rw [keepPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]
          exact set_append_replicate_zero (cap := G.m) (by omega)
        · rw [cHPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]
          unfold step3ZeroedColor
          rw [ite_eq_left_iff.mpr (fun h => absurd hmeetDA h)]
          exact append_zero_replicate (cap := G.m) (by omega)
        · rw [keepPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]; simp
        · rw [hasMeetPrefix_succ, ite_eq_left_iff.mpr (fun h => absurd ⟨hmeetA, hmeetDA⟩ h)]
      · have hnotDA : ¬ G.IsMeeting (D \ A) j :=
          fun h => hmeetD ((isMeeting_sdiff_of_not_meeting hmeetA).mp h)
        have hfd_eq : (if (G.edges[j]'hj_m).1 ∈ D then 1 else 0) +
            (if (G.edges[j]'hj_m).2 ∈ D then 1 else 0) = 0 := by
          by_contra hne
          exact hmeetD ((isMeeting_iff_flag_sum_ne_zero hhi).mpr hne)
        rw [hfd_eq] at hfd_1
        subst hfd_1
        sep_run
        · rw [hEdgesPrefix_succ A hhi, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]
          have h2eq : c2_1 = (hEdgesPrefix G A j).length := by omega
          rw [h2eq]
          exact set_two_append_replicate_zero (cap := 2 * G.m) (by omega)
        · rw [keepPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]
          exact set_append_replicate_zero (cap := G.m) (by omega)
        · rw [cHPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]
          unfold step3ZeroedColor
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnotDA)]
          have hget_c : ((List.range G.m).map c₁)[j]'(by omega) = c₁ j := by simp
          rw [hget_c, ← hch_len]
          exact set_append_replicate_zero (cap := G.m) (by omega)
        · rw [keepPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h hmeetA)]; simp
        · rw [hasMeetPrefix_succ, ite_eq_right_iff.mpr (fun h => absurd h.2 hnotDA)]
  · rw [hEdgesPrefix_m_eq G A, keepPrefix_m_eq hG A, cHPrefix_m_eq hG D A c₁]
    sep_step
    sep_apply list_drop_tail_le hEdgesAddr (edgeCells (G.deleteVerts A).edges) _
    sep_apply seq_of_padded_list edgeMapAddr G.m (keptEdgeIndices G (Finset.range G.n \ A))
    sep_apply list_drop_tail_le cHAddr ((List.range (G.deleteVerts A).m).map
        (restrictColoring G (Finset.range G.n \ A) (step3ZeroedColor G D A c₁))) _
    sep_run
    · unfold hasMeetPrefix; split_ifs <;> simp
    · unfold hasMeetPrefix; split_ifs with h <;> simp [h]

/-! ### Procedure 4: `liftColoringProg` -/

/-- Lift a coloring `cH` of `H = G - A` (at `cHAddr`) back to `G` (at `cAddr`) via the
length-prefixed edge-index map at `edgeMapAddr`, setting edges meeting `A` to `0`. -/
wram_def liftColoringProg (m, edgeMapAddr, cHAddr, cAddr) {
  for j in 0 .. m {
    mem[cAddr + j] := 0
  }
  mH := mem[edgeMapAddr]
  emBase := edgeMapAddr + 1
  for i in 0 .. mH {
    j := mem[emBase + i]
    mem[cAddr + j] := mem[cHAddr + i]
  }
  return 0
}

/-- Specification of `liftColoringProg`: overwrites `cAddr[0 .. G.m)` with
`(List.range G.m).map (liftColoring G (Finset.range G.n \ A) cH)` in `O(G.m + 1)` time. -/
def liftColoringProgSpec (w : ℕ) : Spec (Multigraph × Finset ℕ × (ℕ → ℕ)) where
  pre := fun (G, A, cH) args => ⨆ (edgeMapAddr : ℕ) (cHAddr : ℕ) (cAddr : ℕ),
    ⌜args = [G.m, edgeMapAddr, cHAddr, cAddr] ∧ G.IsValid ∧
      edgeMapAddr + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.seq edgeMapAddr (keptEdgeIndices G (Finset.range G.n \ A)) *
      Assn.list cHAddr ((List.range (keptEdgeIndices G (Finset.range G.n \ A)).length).map cH) *
      Assn.block cAddr G.m
  post := fun (G, A, cH) args v => ⨆ (edgeMapAddr : ℕ) (cHAddr : ℕ) (cAddr : ℕ),
    ⌜args = [G.m, edgeMapAddr, cHAddr, cAddr] ∧ v = 0⌝ *
      Assn.seq edgeMapAddr (keptEdgeIndices G (Finset.range G.n \ A)) *
      Assn.list cHAddr ((List.range (keptEdgeIndices G (Finset.range G.n \ A)).length).map cH) *
      Assn.list cAddr ((List.range G.m).map (liftColoring G (Finset.range G.n \ A) cH))

theorem liftColoringProg_noRand : liftColoringProg.NoRand := by
  simp [liftColoringProg, forRange, forUp, Stmt.NoRand]

private theorem block_eq_iSup_step3 (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

/-- Prefix array during the scatter loop of `liftColoringProg`: after processing `i` kept edges,
edge `j < m` has color `cH (keep.idxOf j)` if `j ∈ keep.take i`, else `0`. -/
private def liftPrefix (m : ℕ) (keep : List ℕ) (cH : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range m).map fun j => if j ∈ keep.take i then cH (keep.idxOf j) else 0

private theorem liftPrefix_zero (m : ℕ) (keep : List ℕ) (cH : ℕ → ℕ) :
    liftPrefix m keep cH 0 = List.replicate m 0 := by
  refine List.ext_getElem (by simp [liftPrefix]) fun j hj _ => ?_
  simp [liftPrefix]

private theorem liftPrefix_succ {m : ℕ} {keep : List ℕ} (hnd : keep.Nodup)
    (hlt : ∀ j ∈ keep, j < m) (cH : ℕ → ℕ) {i : ℕ} (hi : i < keep.length) :
    (liftPrefix m keep cH i).set (keep[i]'hi) (cH i) = liftPrefix m keep cH (i + 1) := by
  have hki_lt : keep[i]'hi < m := hlt _ (List.getElem_mem hi)
  refine List.ext_getElem (by simp [liftPrefix]) fun j hj _ => ?_
  have hj_lt : j < m := by simp [liftPrefix] at hj; exact hj
  by_cases hjk : j = keep[i]'hi
  · subst hjk
    rw [List.getElem_set_self (by simp [liftPrefix]; exact hki_lt)]
    have hmem : keep[i]'hi ∈ keep.take (i + 1) :=
      List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
    simp only [liftPrefix, List.getElem_map, List.getElem_range, hmem, ↓reduceIte]
    rw [hnd.idxOf_getElem i hi]
  · rw [List.getElem_set_ne (Ne.symm hjk)]
    simp only [liftPrefix, List.getElem_map, List.getElem_range]
    have hmem_iff : j ∈ keep.take (i + 1) ↔ j ∈ keep.take i := by
      rw [List.mem_take_iff_getElem, List.mem_take_iff_getElem]
      constructor
      · rintro ⟨t, ht, hjt⟩
        have hti : t ≠ i := by
          rintro rfl
          exact hjk hjt.symm
        exact ⟨t, by omega, hjt⟩
      · rintro ⟨t, ht, hjt⟩
        exact ⟨t, by omega, hjt⟩
    simp [hmem_iff]

private theorem liftPrefix_end (G : Multigraph) (V' : Finset ℕ) (cH : ℕ → ℕ) :
    liftPrefix G.m (keptEdgeIndices G V') cH (keptEdgeIndices G V').length =
      (List.range G.m).map (liftColoring G V' cH) := by
  refine List.ext_getElem (by simp [liftPrefix]) fun j hj _ => ?_
  have hj_lt : j < G.m := by simp [liftPrefix] at hj; exact hj
  simp only [liftPrefix, List.take_length, List.getElem_map, List.getElem_range, liftColoring]
  simp only [mem_keptEdgeIndices_iff G V' j, hj_lt, true_and]

theorem liftColoringProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some liftColoringProg) :
    Meets w p f ((liftColoringProgSpec w).withCost fun x _ => 50 * x.1.m + 45) := by
  sep_enter ⟨G, A, cH⟩ with hG hem1 h1
  set V' := Finset.range G.n \ A
  set keep := keptEdgeIndices G V'
  have hkeep_le : keep.length ≤ G.m := by
    rw [← inducedSubgraph_m_eq_kept_length]; exact inducedSubgraph_m_le G V'
  have hkeep_nd : keep.Nodup := keptEdgeIndices_nodup G V'
  have hkeep_lt : ∀ j ∈ keep, j < G.m := keptEdgeIndices_lt_m G V'
  sep_apply block_eq_iSup_step3 cAddr G.m
  sep_apply seq_unfold edgeMapAddr keep
  sep_for fun j =>
    ⟨[G.m, edgeMapAddr, cHAddr, cAddr, j, 0, 0, 0], j ≤ G.m,
      6 * (G.m - j) + 27 * keep.length + 22,
      [edgeMapAddr ↦ keep.length, Assn.list (edgeMapAddr + 1) keep,
       Assn.list cHAddr ((List.range keep.length).map cH),
       Assn.list cAddr (List.replicate j 0 ++ ys.drop j)]⟩
  · sep_run
    refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
    by_cases hkj : k = j
    · subst hkj
      rw [List.getElem_set_self (by simp; omega), List.getElem_append_left (by simp)]
      simp
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hlt : k < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_drop]
        congr 1
        omega
  · rw [List.drop_of_length_le (by omega), List.append_nil]
    sep_apply (show Assn.list cAddr (List.replicate G.m 0) =
        Assn.list cAddr (liftPrefix G.m keep cH 0) by rw [liftPrefix_zero])
    sep_run
    sep_for (fun i (j : ℕ) =>
      ⟨[G.m, edgeMapAddr, cHAddr, cAddr, j, keep.length, edgeMapAddr + 1, i],
        i ≤ keep.length,
        16 * (keep.length - i) + 4,
        [edgeMapAddr ↦ keep.length, Assn.list (edgeMapAddr + 1) keep,
         Assn.list cHAddr ((List.range keep.length).map cH),
         Assn.list cAddr (liftPrefix G.m keep cH i)]⟩) with j
    · have hki_lt : keep[i]'hhi < G.m := hkeep_lt _ (List.getElem_mem hhi)
      have hlp_len : (liftPrefix G.m keep cH i).length = G.m := by simp [liftPrefix]
      sep_run
      have hget : ((List.range keep.length).map cH)[i]'(by simp; exact hhi) = cH i := by simp
      rw [hget]
      exact liftPrefix_succ hkeep_nd hkeep_lt cH hhi
    · rw [liftPrefix_end]
      sep_apply (seq_unfold edgeMapAddr keep).symm
      sep_run

/-! ### Module -/

/-- Module containing the four Step 3 helper procedures. -/
def roundStep3HelpersMod : Module String := ⟨[
  ("markFlags", fun _ => markFlags),
  ("buildDiff", fun _ => buildDiff),
  ("scanSubgraph", fun _ => scanSubgraph),
  ("liftColoringProg", fun _ => liftColoringProg)
]⟩

theorem roundStep3HelpersMod_noRand : roundStep3HelpersMod.NoRand := by
  unfold roundStep3HelpersMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact fun _ => markFlags_noRand
  · exact fun _ => buildDiff_noRand
  · exact fun _ => scanSubgraph_noRand
  · exact fun _ => liftColoringProg_noRand

end Arboricity.Full
