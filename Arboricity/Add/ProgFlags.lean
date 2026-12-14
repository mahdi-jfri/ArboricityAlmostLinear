module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Std.Stack
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Global flag arrays and local numbering table

This file implements the global flag arrays and local vertex numbering table of Section 4.4
("Data structures and running time") of *Constructive Arboricity in Almost-Linear Time*:

> Global arrays of length `n`, initialized once, hold membership flags for `U`, `X`, and the second
> half. They also assign local numbers `1, …, |V(H)|` to `r` and the old blocks touched by Step 2,
> recording touched blocks to map back in constant time. Each call clears only entries it touched
> before recursing.

* **Flag arrays** (`flagArray a n S`): an array of `n` words at `a` holding `1` at `v ∈ S` and
  `0` at `v ∉ S` for `S ⊆ Finset.range n`. Three instances serve as the global membership arrays
  for `U`, `X`, and the second half.
  Operations: `flagsInit` (`O(n + 1)`), `flagsSet` (`O(|vs| + 1)`), `flagsClear` (`O(|vs| + 1)`),
  `flagsTest`, `flagsSetOne`, `flagsClearOne` (`O(1)` each).
* **Local numbering** (`localNum aLocal aTouched n touched`): an array `aLocal` of length `n`
  together with a vector `aTouched` (`Assn.vec aTouched n touched`) recording the distinct touched
  old blocks in order. Vertex `0` of `H` is `r`, and `touched[i]` has local vertex number `i + 1`
  stored in `aLocal[touched[i]]` (`0` means untouched).
  Operations: `localInit` (`O(n + 1)`), `localGetOrAdd` (`O(1)`), `localMapBack` (`O(1)`),
  `localCount` (`O(1)`), `localClear` (`O(|touched| + 1)`).
* `flagsMod`: the `WordRAM.Module` bundling all flag and local-numbering procedures, with
  `flagsMod_meets`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Helper for `getD` after `set` -/

private theorem getD_set_eq (l : List ℕ) (i j v : ℕ) :
    (l.set j v).getD i 0 = if i = j ∧ j < l.length then v else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hj : i < l.length <;> simp [hj]
  · simp [Ne.symm h, h]

/-! ### Flag arrays (`flagArray`) -/

/-- `xs` is a 0/1 membership array of length `n` for `S ⊆ Finset.range n`. -/
def FlagInv (n : ℕ) (xs : List ℕ) (S : Finset ℕ) : Prop :=
  xs.length = n ∧ S ⊆ Finset.range n ∧ ∀ v < n, xs.getD v 0 = if v ∈ S then 1 else 0

/-- An array of length `n` at `a` storing membership flags for `S ⊆ Finset.range n`. -/
def flagArray (a n : ℕ) (S : Finset ℕ) : Assn :=
  ⨆ xs : List ℕ, ⌜FlagInv n xs S⌝ * Assn.list a xs

theorem flagArray_eq (a n : ℕ) (S : Finset ℕ) :
    flagArray a n S = ⨆ xs : List ℕ, ⌜FlagInv n xs S⌝ * Assn.list a xs := rfl

theorem noDebt_flagArray (a n : ℕ) (S : Finset ℕ) : Assn.NoDebt (flagArray a n S) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)

instance Affine.flagArray {a n : ℕ} {S : Finset ℕ} : Affine (flagArray a n S) :=
  ⟨noDebt_flagArray a n S⟩

theorem FlagInv.empty (n : ℕ) : FlagInv n (List.replicate n 0) ∅ :=
  ⟨List.length_replicate, Finset.empty_subset _, fun v hv => by
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; simp⟩

theorem FlagInv.insert {n : ℕ} {xs : List ℕ} {S : Finset ℕ} {v : ℕ}
    (hF : FlagInv n xs S) (hv : v < n) :
    FlagInv n (xs.set v 1) (insert v S) := by
  refine ⟨by simp [hF.1], Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 hv, hF.2.1⟩,
    fun u hu => ?_⟩
  rw [getD_set_eq]
  simp only [hF.1]
  by_cases huv : u = v
  · subst huv; simp [hv]
  · simp only [huv, false_and, ↓reduceIte, Finset.mem_insert, false_or, hF.2.2 u hu]

theorem FlagInv.erase {n : ℕ} {xs : List ℕ} {S : Finset ℕ} {v : ℕ}
    (hF : FlagInv n xs S) :
    FlagInv n (xs.set v 0) (S.erase v) := by
  refine ⟨by simp [hF.1], (Finset.erase_subset v S).trans hF.2.1, fun u hu => ?_⟩
  rw [getD_set_eq]
  simp only [hF.1]
  by_cases huv : u = v
  · subst huv; simp [hu]
  · simp only [huv, false_and, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true,
      true_and, hF.2.2 u hu]

/-! ### `flagsInit`: zero-initialize a flag array of length `n` in `O(n)` -/

wram_def flagsInit (a, n) {
  for i in 0 .. n {
    mem[a + i] := 0
  }
  return 0
}

/-- Initialize `n` cells at `a` to the empty flag array `flagArray a n ∅`. -/
def flagsInitSpec (w : ℕ) : Spec ℕ where
  pre n args := ⨆ (a : ℕ), ⌜args = [a, n] ∧ 1 < 2 ^ w ∧ n < 2 ^ w⌝ * Assn.block a n
  post n args r := ⨆ (a : ℕ), ⌜args = [a, n] ∧ r = 0⌝ * flagArray a n ∅

theorem flagsInit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flagsInit) :
    Meets w p f ((flagsInitSpec w).withCost fun n _ => 25 * n + 20) := by
  sep_enter n with h1 hn
  have hblk : Assn.block a n = ⨆ xs : List ℕ, ⌜xs.length = n⌝ * Assn.list a xs := rfl
  sep_apply hblk
  sep_for fun i =>
    ⟨[a, n, i], i ≤ n, 15 * (n - i) + 5,
     [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩
  · sep_run
    have hset : (List.replicate i 0 ++ xs.drop i).set i 0 =
        List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
      rw [List.replicate_succ', List.append_assoc, List.set_append_right _ _ (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.singleton_append]
      rw [List.drop_eq_getElem_cons (by omega), List.set_cons_zero]
    exact hset
  · have hdone : List.replicate n 0 ++ xs.drop n = List.replicate n 0 := by
      rw [List.drop_of_length_le (by omega), List.append_nil]
    rw [hdone]
    sep_step
    rw [flagArray_eq]
    sep_exists List.replicate n 0

/-! ### `flagsSet` and `flagsClear`: set/clear flags for a list of vertices -/

wram_def flagsSet (a, vsArr, vsLen) {
  for i in 0 .. vsLen {
    v := mem[vsArr + i]
    mem[a + v] := 1
  }
  return 0
}

/-- Set flags in `flagArray a n S` for all elements of `vs`, yielding `S ∪ vs.toFinset`. -/
def flagsSetSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, S, vs) args => ⨆ (a : ℕ) (vsArr : ℕ),
    ⌜args = [a, vsArr, vs.length] ∧ (∀ v ∈ vs, v < n) ∧ 1 < 2 ^ w⌝ *
    flagArray a n S * Assn.list vsArr vs
  post := fun (n, S, vs) args r => ⨆ (a : ℕ) (vsArr : ℕ),
    ⌜args = [a, vsArr, vs.length] ∧ r = 0⌝ *
    flagArray a n (S ∪ vs.toFinset) * Assn.list vsArr vs

theorem flagsSet_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flagsSet) :
    Meets w p f ((flagsSetSpec w).withCost fun x _ => 35 * x.2.2.length + 25) := by
  sep_enter ⟨n, S, vs⟩ with hall h1
  sep_apply flagArray_eq a n S
  sep_for (fun i (st : ℕ × List ℕ) =>
    ⟨[a, vsArr, vs.length, i, st.1],
     i ≤ vs.length ∧ FlagInv n st.2 (S ∪ (vs.take i).toFinset),
     25 * (vs.length - i) + 5,
     [Assn.list a st.2, Assn.list vsArr vs]⟩)
    with ⟨tv, cur⟩
  · have hv_lt : vs[i] < n := hall vs[i] (List.getElem_mem hhi)
    have hcur_len : cur.length = n := hinv_1.1
    have hS' : S ∪ (vs.take (i + 1)).toFinset = insert vs[i] (S ∪ (vs.take i).toFinset) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]
      ext x; simp only [Option.toList_some, Finset.mem_union, Finset.mem_insert,
        List.mem_toFinset, List.mem_append, List.mem_singleton]
      tauto
    sep_step
    sep_step
    rw [hS']
    exact hinv_1.insert hv_lt
  · rw [List.take_length] at hinv_1
    sep_step
    rw [flagArray_eq]
    sep_exists cur
  · simpa using h

wram_def flagsClear (a, vsArr, vsLen) {
  for i in 0 .. vsLen {
    v := mem[vsArr + i]
    mem[a + v] := 0
  }
  return 0
}

/-- Clear flags in `flagArray a n S` for all elements of `vs`, yielding `S \ vs.toFinset`. -/
def flagsClearSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, S, vs) args => ⨆ (a : ℕ) (vsArr : ℕ),
    ⌜args = [a, vsArr, vs.length] ∧ (∀ v ∈ vs, v < n) ∧ 1 < 2 ^ w⌝ *
    flagArray a n S * Assn.list vsArr vs
  post := fun (n, S, vs) args r => ⨆ (a : ℕ) (vsArr : ℕ),
    ⌜args = [a, vsArr, vs.length] ∧ r = 0⌝ *
    flagArray a n (S \ vs.toFinset) * Assn.list vsArr vs

theorem flagsClear_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flagsClear) :
    Meets w p f ((flagsClearSpec w).withCost fun x _ => 35 * x.2.2.length + 25) := by
  sep_enter ⟨n, S, vs⟩ with hall h1
  sep_apply flagArray_eq a n S
  sep_for (fun i (st : ℕ × List ℕ) =>
    ⟨[a, vsArr, vs.length, i, st.1],
     i ≤ vs.length ∧ FlagInv n st.2 (S \ (vs.take i).toFinset),
     25 * (vs.length - i) + 5,
     [Assn.list a st.2, Assn.list vsArr vs]⟩)
    with ⟨tv, cur⟩
  · have hv_lt : vs[i] < n := hall vs[i] (List.getElem_mem hhi)
    have hcur_len : cur.length = n := hinv_1.1
    have hS' : S \ (vs.take (i + 1)).toFinset = (S \ (vs.take i).toFinset).erase vs[i] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]
      ext x; simp only [Option.toList_some, Finset.mem_sdiff, Finset.mem_erase,
        List.mem_toFinset, List.mem_append, List.mem_singleton]
      tauto
    sep_step
    sep_step
    rw [hS']
    exact hinv_1.erase
  · rw [List.take_length] at hinv_1
    sep_step
    rw [flagArray_eq]
    sep_exists cur
  · simpa using h

/-! ### `flagsTest`, `flagsSetOne`, `flagsClearOne`: `O(1)` single-entry flag operations -/

wram_def flagsTest (a, v) {
  return mem[a + v]
}

/-- Test whether `v ∈ S` in `O(1)` time (returns `1` if `v ∈ S`, `0` otherwise). -/
def flagsTestSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (n, S) args => ⨆ (a : ℕ) (v : ℕ), ⌜args = [a, v] ∧ v < n⌝ * flagArray a n S
  post := fun (n, S) args r => ⨆ (a : ℕ) (v : ℕ),
    ⌜args = [a, v] ∧ r = if v ∈ S then 1 else 0⌝ * flagArray a n S

theorem flagsTest_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some flagsTest) :
    Meets w p f (flagsTestSpec.withCost fun _ _ => 10) := by
  sep_enter ⟨n, S⟩ with hv
  sep_apply flagArray_eq a n S
  have hlen := h.1
  have hval : xs[v]'(by omega) = if v ∈ S then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.2.2 v hv
  sep_step
  rw [flagArray_eq]
  sep_exists xs

wram_def flagsSetOne (a, v) {
  mem[a + v] := 1
  return 0
}

/-- Set flag `v` in `O(1)` time. -/
def flagsSetOneSpec (w : ℕ) : Spec (ℕ × Finset ℕ) where
  pre := fun (n, S) args => ⨆ (a : ℕ) (v : ℕ),
    ⌜args = [a, v] ∧ v < n ∧ 1 < 2 ^ w⌝ * flagArray a n S
  post := fun (n, S) args r => ⨆ (a : ℕ) (v : ℕ),
    ⌜args = [a, v] ∧ r = 0⌝ * flagArray a n (insert v S)

theorem flagsSetOne_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some flagsSetOne) :
    Meets w p f ((flagsSetOneSpec w).withCost fun _ _ => 15) := by
  sep_enter ⟨n, S⟩ with hv h1
  sep_apply flagArray_eq a n S
  have hlen := h.1
  sep_step
  sep_step
  rw [flagArray_eq]
  sep_exists xs.set v 1
  exact h.insert hv

wram_def flagsClearOne (a, v) {
  mem[a + v] := 0
  return 0
}

/-- Clear flag `v` in `O(1)` time. -/
def flagsClearOneSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (n, S) args => ⨆ (a : ℕ) (v : ℕ), ⌜args = [a, v] ∧ v < n⌝ * flagArray a n S
  post := fun (n, S) args r => ⨆ (a : ℕ) (v : ℕ),
    ⌜args = [a, v] ∧ r = 0⌝ * flagArray a n (S.erase v)

theorem flagsClearOne_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some flagsClearOne) :
    Meets w p f (flagsClearOneSpec.withCost fun _ _ => 15) := by
  sep_enter ⟨n, S⟩ with hv
  sep_apply flagArray_eq a n S
  have hlen := h.1
  sep_step
  sep_step
  rw [flagArray_eq]
  sep_exists xs.set v 0
  exact h.erase

/-! ### Local vertex numbering table (`localNum`) -/

/-- Append `b` to `touched` if not already present. -/
def localAdd (touched : List ℕ) (b : ℕ) : List ℕ :=
  if b ∈ touched then touched else touched ++ [b]

/-- The local vertex number (`≥ 1`) assigned to old block `b` after inserting it into `touched`.
Vertex `0` of `H` is reserved for `r`, so old block `touched[i]` gets vertex number `i + 1`. -/
def localIdOf (touched : List ℕ) (b : ℕ) : ℕ :=
  (localAdd touched b).idxOf b + 1

/-- Invariant of the local numbering table: `loc` (length `n`) maps each `touched[i]` to `i + 1`
and all other entries `< n` to `0`. -/
def LocalNumInv (n : ℕ) (loc touched : List ℕ) : Prop :=
  loc.length = n ∧
  touched.Nodup ∧
  (∀ b ∈ touched, b < n) ∧
  (∀ i (hi : i < touched.length), loc.getD (touched[i]'hi) 0 = i + 1) ∧
  (∀ b < n, b ∉ touched → loc.getD b 0 = 0)

/-- The local numbering table: global array `aLocal` of length `n` and touched-block vector
`aTouched` of capacity `n`. -/
def localNum (aLocal aTouched n : ℕ) (touched : List ℕ) : Assn :=
  ⨆ loc : List ℕ, ⌜LocalNumInv n loc touched⌝ * Assn.list aLocal loc * Assn.vec aTouched n touched

theorem localNum_eq (aLocal aTouched n : ℕ) (touched : List ℕ) :
    localNum aLocal aTouched n touched =
      ⨆ loc : List ℕ, ⌜LocalNumInv n loc touched⌝ * Assn.list aLocal loc *
        Assn.vec aTouched n touched := rfl

theorem noDebt_localNum (aLocal aTouched n : ℕ) (touched : List ℕ) :
    Assn.NoDebt (localNum aLocal aTouched n touched) :=
  Assn.noDebt_iSup fun _ =>
    ((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_vec _ _ _)

instance Affine.localNum {aLocal aTouched n : ℕ} {touched : List ℕ} :
    Affine (localNum aLocal aTouched n touched) :=
  ⟨noDebt_localNum aLocal aTouched n touched⟩

theorem LocalNumInv.empty (n : ℕ) : LocalNumInv n (List.replicate n 0) [] :=
  ⟨List.length_replicate, List.nodup_nil, by simp, by simp, fun b hb _ => by
    rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_replicate]⟩

theorem LocalNumInv.length_lt_of_not_mem {n : ℕ} {loc touched : List ℕ} {b : ℕ}
    (hL : LocalNumInv n loc touched) (hb : b < n) (hnt : b ∉ touched) :
    touched.length < n := by
  have hsub : insert b touched.toFinset ⊆ Finset.range n := by
    refine Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 hb, fun x hx => ?_⟩
    exact Finset.mem_range.2 (hL.2.2.1 x (List.mem_toFinset.1 hx))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_insert_of_notMem (by simp [hnt]),
    List.toFinset_card_of_nodup hL.2.1] at hcard
  omega

theorem LocalNumInv.getD_eq_zero_iff {n : ℕ} {loc touched : List ℕ} {b : ℕ}
    (hL : LocalNumInv n loc touched) (hb : b < n) :
    loc.getD b 0 = 0 ↔ b ∉ touched := by
  constructor
  · intro h0 hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have := hL.2.2.2.1 i hi
    omega
  · exact hL.2.2.2.2 b hb

theorem LocalNumInv.getD_of_mem {n : ℕ} {loc touched : List ℕ} {b : ℕ}
    (hL : LocalNumInv n loc touched) (hmem : b ∈ touched) :
    loc.getD b 0 = localIdOf touched b := by
  have hi : touched.idxOf b < touched.length := List.idxOf_lt_length_of_mem hmem
  have hget : touched[touched.idxOf b]'hi = b := List.getElem_idxOf hi
  have hval := hL.2.2.2.1 (touched.idxOf b) hi
  rw [hget] at hval
  simp only [localIdOf, localAdd, hmem, ↓reduceIte, hval]

theorem localIdOf_of_not_mem {touched : List ℕ} {b : ℕ} (hnt : b ∉ touched) :
    localIdOf touched b = touched.length + 1 := by
  simp only [localIdOf, localAdd, hnt, ↓reduceIte]
  have hidx : (touched ++ [b]).idxOf b = touched.length := by
    induction touched with
    | nil => simp
    | cons x xs ih =>
      have hxb : x ≠ b := fun h => hnt (by simp [h])
      have hnt' : b ∉ xs := fun h => hnt (List.mem_cons_of_mem x h)
      simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hxb, ↓reduceIte, List.length_cons]
      rw [ih hnt']
  rw [hidx]

theorem LocalNumInv.add {n : ℕ} {loc touched : List ℕ} {b : ℕ}
    (hL : LocalNumInv n loc touched) (hb : b < n) (hnt : b ∉ touched) :
    LocalNumInv n (loc.set b (touched.length + 1)) (touched ++ [b]) := by
  refine ⟨by simp [hL.1],
    List.nodup_append.2 ⟨hL.2.1, List.nodup_singleton b, fun x hx y hy hxy =>
      hnt (by simp only [List.mem_singleton] at hy; subst hy; exact hxy ▸ hx)⟩,
    fun x hx => ?_, fun i hi => ?_, fun x hx hnx => ?_⟩
  · rcases List.mem_append.1 hx with h | h
    · exact hL.2.2.1 x h
    · simp only [List.mem_singleton] at h; subst h; exact hb
  · rw [getD_set_eq]; simp only [hL.1]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < touched.length
    · have hget : (touched ++ [b])[i]'(by simp; omega) = touched[i]'hilt :=
        List.getElem_append_left hilt
      have hne : touched[i]'hilt ≠ b := fun h => hnt (h ▸ List.getElem_mem hilt)
      simp only [hget, hne, false_and, ↓reduceIte]
      exact hL.2.2.2.1 i hilt
    · have hieq : i = touched.length := by omega
      subst hieq
      have hget : (touched ++ [b])[touched.length]'(by simp) = b := by simp
      simp only [hget, hb, and_self, ↓reduceIte]
  · rw [getD_set_eq]; simp only [hL.1]
    have hne : x ≠ b := fun h => hnx (by simp [h])
    have hntx : x ∉ touched := fun h => hnx (List.mem_append_left _ h)
    simp only [hne, false_and, ↓reduceIte]
    exact hL.2.2.2.2 x hx hntx

/-! ### `localInit`: initialize local numbering table in `O(n)` -/

wram_def localInit (aLocal, aTouched, n) {
  for i in 0 .. n {
    mem[aLocal + i] := 0
  }
  mem[aTouched] := 0
  return 0
}

/-- Initialize `aLocal` (length `n`) and `aTouched` (length `n + 1`) to an empty local numbering
table `localNum aLocal aTouched n []`. -/
def localInitSpec (w : ℕ) : Spec ℕ where
  pre n args := ⨆ (aLocal : ℕ) (aTouched : ℕ),
    ⌜args = [aLocal, aTouched, n] ∧ 1 < 2 ^ w ∧ n < 2 ^ w⌝ *
    Assn.block aLocal n * Assn.block aTouched (n + 1)
  post n args r := ⨆ (aLocal : ℕ) (aTouched : ℕ),
    ⌜args = [aLocal, aTouched, n] ∧ r = 0⌝ * localNum aLocal aTouched n []

theorem localInit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some localInit) :
    Meets w p f ((localInitSpec w).withCost fun n _ => 25 * n + 30) := by
  sep_enter n with h1 hn
  have hblk1 : Assn.block aLocal n = ⨆ xs : List ℕ, ⌜xs.length = n⌝ * Assn.list aLocal xs := rfl
  have hblk2 : Assn.block aTouched (n + 1) =
      ⨆ (c : ℕ), (aTouched ↦ c) * Assn.block (aTouched + 1) n := by
    rw [show n + 1 = 1 + n by omega, Assn.block_add]
    simp only [Assn.block]
    apply le_antisymm
    · simp only [Assn.iSup_mul, mul_assoc]
      refine iSup_le fun l => Assn.pure_mul_le.mpr fun hl => ?_
      match l, hl with
      | [c], _ =>
        exact Assn.le_iSup_of c (by simp [Assn.list])
    · refine iSup_le fun c =>
        Assn.mul_le_mul_of_le (Assn.le_iSup_of [c] (by
          rw [Assn.pure_of_holds (show [c].length = 1 from rfl), one_mul]; simp [Assn.list]))
          le_rfl
  sep_apply hblk1
  sep_apply hblk2
  sep_for fun i =>
    ⟨[aLocal, aTouched, n, i], i ≤ n, 15 * (n - i) + 15,
     [Assn.list aLocal (List.replicate i 0 ++ xs.drop i),
      aTouched ↦ c, Assn.block (aTouched + 1) n]⟩
  · sep_run
    have hset : (List.replicate i 0 ++ xs.drop i).set i 0 =
        List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
      rw [List.replicate_succ', List.append_assoc, List.set_append_right _ _ (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.singleton_append]
      rw [List.drop_eq_getElem_cons (by omega), List.set_cons_zero]
    exact hset
  · have hdone : List.replicate n 0 ++ xs.drop n = List.replicate n 0 := by
      rw [List.drop_of_length_le (by omega), List.append_nil]
    rw [hdone]
    sep_step
    sep_step
    rw [localNum_eq]
    sep_exists List.replicate n 0
    rw [WordRAM.Std.vec_eq_parts]
    simp only [List.length_nil, Nat.zero_le, Assn.pure_of_holds, one_mul, Assn.list_nil,
      mul_one, Nat.add_zero, Nat.sub_zero]
    sep_entail

/-! ### `localGetOrAdd`: assign or retrieve a local vertex number in `O(1)` -/

wram_def localGetOrAdd (aLocal, aTouched, b) {
  id := mem[aLocal + b]
  if id == 0 {
    cnt := mem[aTouched]
    id := cnt + 1
    mem[aLocal + b] := id
    mem[aTouched + 1 + cnt] := b
    mem[aTouched] := id
  }
  return id
}

/-- Look up or assign the local vertex number (`1, …, |V(H)| - 1`) for old block `b < n`,
recording `b` in `aTouched` if newly assigned. -/
def localGetOrAddSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, touched) args => ⨆ (aLocal : ℕ) (aTouched : ℕ) (b : ℕ),
    ⌜args = [aLocal, aTouched, b] ∧ b < n ∧ n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    localNum aLocal aTouched n touched
  post := fun (n, touched) args r => ⨆ (aLocal : ℕ) (aTouched : ℕ) (b : ℕ),
    ⌜args = [aLocal, aTouched, b] ∧ r = localIdOf touched b⌝ *
    localNum aLocal aTouched n (localAdd touched b)

theorem localGetOrAdd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some localGetOrAdd) :
    Meets w p f ((localGetOrAddSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨n, touched⟩ with hb hn h1
  sep_apply localNum_eq aLocal aTouched n touched
  have hlen := h.1
  sep_step
  sep_step
  · -- `loc[b] = 0`, so `b ∉ touched`: assign `touched.length + 1`
    have hnt : b ∉ touched := (h.getD_eq_zero_iff hb).1 (by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hcond)
    have hlt : touched.length < n := h.length_lt_of_not_mem hb hnt
    sep_apply Assn.vec_eq_iSup hlt
    have hadd_eq : localAdd touched b = touched ++ [b] := by simp [localAdd, hnt]
    have hid_new : localIdOf touched b = touched.length + 1 := localIdOf_of_not_mem hnt
    sep_run
    rw [localNum_eq, hadd_eq]
    sep_exists loc.set b (touched.length + 1)
    · rw [Assn.vec_concat hlt b, hid]
      sep_entail
    · exact h.add hb hnt
  · -- `loc[b] ≠ 0`, so `b ∈ touched`: return existing local id
    have hmem : b ∈ touched := by
      by_contra hnt
      have := (h.getD_eq_zero_iff hb).2 hnt
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      exact hcond this
    have hid_eq : loc[b]'(by omega) = localIdOf touched b := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact h.getD_of_mem hmem
    have hadd_eq : localAdd touched b = touched := by simp [localAdd, hmem]
    sep_run
    rw [localNum_eq, hadd_eq]
    sep_exists loc

/-! ### `localMapBack` and `localCount`: `O(1)` reverse map and touched count -/

wram_def localMapBack (aTouched, v) {
  return mem[aTouched + v]
}

/-- Map local vertex number `v` (`1 ≤ v ≤ touched.length`) back to its original old block name
`touched[v - 1]` in `O(1)`, preserving `localNum aLocal aTouched n touched`. -/
def localMapBackSpec : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (aLocal, n, touched) args => ⨆ (aTouched : ℕ) (v : ℕ),
    ⌜args = [aTouched, v] ∧ 1 ≤ v ∧ v ≤ touched.length⌝ *
    localNum aLocal aTouched n touched
  post := fun (aLocal, n, touched) args r => ⨆ (aTouched : ℕ) (v : ℕ),
    ⌜args = [aTouched, v] ∧ r = touched.getD (v - 1) 0⌝ *
    localNum aLocal aTouched n touched

theorem localMapBack_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some localMapBack) :
    Meets w p f (localMapBackSpec.withCost fun _ _ => 12) := by
  sep_enter ⟨aLocal, n, touched⟩ with hv1 hv2
  sep_apply localNum_eq aLocal aTouched n touched
  sep_apply WordRAM.Std.vec_eq_parts aTouched n touched
  have hval_eq : touched[v - 1]'(by omega) = touched.getD (v - 1) 0 :=
    (List.getD_eq_getElem _ _ (by omega)).symm
  sep_step
  · rw [localNum_eq]
    sep_exists loc
    rw [WordRAM.Std.vec_eq_parts]
    sep_entail
  · simp only [show aTouched + v - (aTouched + 1) = v - 1 by omega]; exact hval_eq

wram_def localCount (aTouched) {
  return mem[aTouched]
}

/-- Read the number of touched old blocks `touched.length` in `O(1)`, preserving
`localNum aLocal aTouched n touched`. -/
def localCountSpec : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (aLocal, n, touched) args => ⨆ (aTouched : ℕ),
    ⌜args = [aTouched]⌝ * localNum aLocal aTouched n touched
  post := fun (aLocal, n, touched) args r => ⨆ (aTouched : ℕ),
    ⌜args = [aTouched] ∧ r = touched.length⌝ * localNum aLocal aTouched n touched

theorem localCount_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some localCount) :
    Meets w p f (localCountSpec.withCost fun _ _ => 10) := by
  sep_enter ⟨aLocal, n, touched⟩
  sep_apply localNum_eq aLocal aTouched n touched
  sep_apply WordRAM.Std.vec_eq_parts aTouched n touched
  sep_step
  rw [localNum_eq]
  sep_exists loc
  rw [WordRAM.Std.vec_eq_parts]
  sep_entail

/-! ### `localClear`: clear only the touched entries in `O(|touched| + 1)` -/

wram_def localClear (aLocal, aTouched) {
  cnt := mem[aTouched]
  for i in 0 .. cnt {
    b := mem[aTouched + 1 + i]
    mem[aLocal + b] := 0
  }
  mem[aTouched] := 0
  return 0
}

/-- Clear all touched entries of `aLocal` and reset `aTouched` to `[]` in `O(|touched| + 1)`. -/
def localClearSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, touched) args => ⨆ (aLocal : ℕ) (aTouched : ℕ),
    ⌜args = [aLocal, aTouched] ∧ 1 < 2 ^ w⌝ * localNum aLocal aTouched n touched
  post := fun (n, _) args r => ⨆ (aLocal : ℕ) (aTouched : ℕ),
    ⌜args = [aLocal, aTouched] ∧ r = 0⌝ * localNum aLocal aTouched n []

/-- Partial-clear invariant during `localClear`: entries `touched[0..i-1]` are cleared to `0`,
and entries `touched[i..cnt-1]` still hold their assigned numbers. -/
def LocalClearInv (n i : ℕ) (loc touched : List ℕ) : Prop :=
  loc.length = n ∧
  ∀ x < n, (x ∉ touched.drop i) → loc.getD x 0 = 0

theorem localClear_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some localClear) :
    Meets w p f ((localClearSpec w).withCost fun x _ => 40 * x.2.length + 35) := by
  sep_enter ⟨n, touched⟩ with h1
  sep_apply localNum_eq aLocal aTouched n touched
  sep_apply WordRAM.Std.vec_eq_parts aTouched n touched
  sep_step
  sep_for (fun i (st : ℕ × List ℕ) =>
    ⟨[aLocal, aTouched, touched.length, i, st.1],
     i ≤ touched.length ∧ LocalClearInv n i st.2 touched,
     30 * (touched.length - i) + 15,
     [Assn.list aLocal st.2, aTouched ↦ touched.length,
      Assn.list (aTouched + 1) touched,
      Assn.block (aTouched + 1 + touched.length) (n - touched.length)]⟩)
    with ⟨tb, cur⟩
  · have hb_lt : touched[i] < n := h.2.2.1 touched[i] (List.getElem_mem hhi)
    have hcur_len : cur.length = n := hinv_1.1
    sep_step
    sep_step
    refine ⟨by simp [hcur_len], fun x hx hnx => ?_⟩
    rw [getD_set_eq]; simp only [hcur_len]
    by_cases hxe : x = touched[i]
    · subst hxe; simp [hb_lt]
    · simp only [hxe, false_and, ↓reduceIte]
      refine hinv_1.2 x hx ?_
      intro hmem
      rw [List.drop_eq_getElem_cons hhi, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact hxe rfl
      · exact hnx hrest
  · have hcur_zero : cur = List.replicate n 0 := by
      refine List.ext_getElem (by simp [hinv_1.1]) fun j h₁ h₂ => ?_
      have hj : j < n := by simp at h₂; exact h₂
      rw [List.getElem_replicate, ← List.getD_eq_getElem _ 0 h₁]
      exact hinv_1.2 j hj (by rw [List.drop_of_length_le le_rfl]; simp)
    rw [hcur_zero]
    sep_step
    sep_step
    rw [localNum_eq]
    sep_exists List.replicate n 0
    · have hblk : Assn.list (aTouched + 1) touched *
          Assn.block (aTouched + 1 + touched.length) (n - touched.length) ≤
          Assn.block (aTouched + 1) n := by
        conv_rhs => rw [show n = touched.length + (n - touched.length) by omega, Assn.block_add]
        exact Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      rw [WordRAM.Std.vec_eq_parts]
      simp only [List.length_nil, Nat.zero_le, Assn.pure_of_holds, one_mul, Assn.list_nil,
        mul_one, Nat.add_zero, Nat.sub_zero]
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hblk) le_rfl)
      sep_entail
  · exact ⟨h.1, fun x hx hnx => h.2.2.2.2 x hx (by simpa using hnx)⟩

/-! ### Module bundling all Flag and Local-Numbering procedures -/

/-- The `WordRAM.Module` holding all global flag and local numbering procedures. -/
def flagsMod : Module String :=
  ⟨[("flagsInit", fun _ => flagsInit),
    ("flagsSet", fun _ => flagsSet),
    ("flagsClear", fun _ => flagsClear),
    ("flagsTest", fun _ => flagsTest),
    ("flagsSetOne", fun _ => flagsSetOne),
    ("flagsClearOne", fun _ => flagsClearOne),
    ("localInit", fun _ => localInit),
    ("localGetOrAdd", fun _ => localGetOrAdd),
    ("localMapBack", fun _ => localMapBack),
    ("localCount", fun _ => localCount),
    ("localClear", fun _ => localClear)]⟩

theorem flagsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flagsMod.Placed p idx) :
    Meets w p (idx "flagsInit") ((flagsInitSpec w).withCost fun n _ => 25 * (n + 1)) ∧
    Meets w p (idx "flagsSet") ((flagsSetSpec w).withCost fun x _ => 35 * (x.2.2.length + 1)) ∧
    Meets w p (idx "flagsClear") ((flagsClearSpec w).withCost fun x _ => 35 * (x.2.2.length + 1)) ∧
    Meets w p (idx "flagsTest") (flagsTestSpec.withCost fun _ _ => 10) ∧
    Meets w p (idx "flagsSetOne") ((flagsSetOneSpec w).withCost fun _ _ => 15) ∧
    Meets w p (idx "flagsClearOne") (flagsClearOneSpec.withCost fun _ _ => 15) ∧
    Meets w p (idx "localInit") ((localInitSpec w).withCost fun n _ => 30 * (n + 1)) ∧
    Meets w p (idx "localGetOrAdd") ((localGetOrAddSpec w).withCost fun _ _ => 60) ∧
    Meets w p (idx "localMapBack") (localMapBackSpec.withCost fun _ _ => 12) ∧
    Meets w p (idx "localCount") (localCountSpec.withCost fun _ _ => 10) ∧
    Meets w p (idx "localClear") ((localClearSpec w).withCost fun x _ => 40 * (x.2.length + 1)) :=
  ⟨(flagsInit_meets (hp.get (n := "flagsInit") (b := fun _ => flagsInit) (by simp [flagsMod]))).withCost_mono
      fun _ _ => by omega,
   (flagsSet_meets (hp.get (n := "flagsSet") (b := fun _ => flagsSet) (by simp [flagsMod]))).withCost_mono
      fun _ _ => by omega,
   (flagsClear_meets (hp.get (n := "flagsClear") (b := fun _ => flagsClear) (by simp [flagsMod]))).withCost_mono
      fun _ _ => by omega,
   flagsTest_meets (hp.get (n := "flagsTest") (b := fun _ => flagsTest) (by simp [flagsMod])),
   flagsSetOne_meets (hp.get (n := "flagsSetOne") (b := fun _ => flagsSetOne) (by simp [flagsMod])),
   flagsClearOne_meets (hp.get (n := "flagsClearOne") (b := fun _ => flagsClearOne) (by simp [flagsMod])),
   (localInit_meets (hp.get (n := "localInit") (b := fun _ => localInit) (by simp [flagsMod]))).withCost_mono
      fun _ _ => by omega,
   localGetOrAdd_meets (hp.get (n := "localGetOrAdd") (b := fun _ => localGetOrAdd) (by simp [flagsMod])),
   localMapBack_meets (hp.get (n := "localMapBack") (b := fun _ => localMapBack) (by simp [flagsMod])),
   localCount_meets (hp.get (n := "localCount") (b := fun _ => localCount) (by simp [flagsMod])),
   (localClear_meets (hp.get (n := "localClear") (b := fun _ => localClear) (by simp [flagsMod]))).withCost_mono
      fun _ _ => by omega⟩

theorem flagsMod_noRand : flagsMod.NoRand := by wram_no_rand

end Arboricity.Add
