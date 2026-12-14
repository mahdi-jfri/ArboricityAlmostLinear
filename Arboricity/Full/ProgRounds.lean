module

public import Arboricity.Full.ProgRoundOne

/-!
# Algorithm 4 (`PartitionRounds`): the round-based loop

This file implements Algorithm 4 (`PartitionRounds`, Section 6.2,
line 57) as a word-RAM procedure calling `oneRound` (`Arboricity/Full/ProgRoundOne.lean`) in a
`while` loop, together with three linear-time array helpers (`initRange`, `zeroArray`, `copyList`):

* `roundsSpace c' n m k`: total heap space (in words) required by `partitionRounds`.
* `roundsWorkConst C₄' C₅`: constant factor for the total non-flow work of `partitionRounds`,
  satisfying `roundsWorkConst C₄' C₅ ≤ 2 * (198 * C₄' + 4 * C₅ + 3 * 575)`.
* `partitionRoundsSpec`: specification of Algorithm 4 taking `[eAddr, n, m, k, cAddr, h]` on a
  valid multigraph `G` with `2 ≤ n`, `1 ≤ k`, `k * n ≤ 2 * m`, `n ≤ m`, producing either a
  complete `k`-coloring at `cAddr` (`mem[h] = 1`) or a nodup violating set `S` at `h + 1` as
  `Assn.seq (h + 1) S` (`mem[h] = 0`), solving admissible networks `L` with
  `arcTotal L ≤ 388 * C₄ * (m * lg k * lg m ^ 2)` and carrying debt `Df * flowCost T L`.
* `partitionRounds_meets`: proves `partitionRounds` meets `partitionRoundsSpec` in
  `roundsWorkConst C₄' C₅ * (G.m * lg k * lg G.m ^ 2)` other work using `lemma_6_2`
  (`Arboricity/Full/Rounds.lean`) and `PartitionBounds.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow Arboricity.Add Arboricity.Choose

namespace Arboricity.Full

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.seq a l) := ⟨Assn.noDebt_seq a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-! ### Linear-time array helpers -/

/-- Write the length-prefixed list `[0, 1, …, n - 1]` at `dst`. -/
wram_def initRange (dst, n) {
  mem[dst] := n
  base := dst + 1
  for i in 0 .. n {
    mem[base + i] := i
  }
  return 0
}

/-- Specification of `initRange`: initializes `Assn.seq dst (List.range n)` in `O(n + 1)` time. -/
def initRangeSpec (w : ℕ) : Spec ℕ where
  pre := fun n args => ⨆ (dst : ℕ),
    ⌜args = [dst, n] ∧ dst + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list dst (List.replicate (n + 1) 0)
  post := fun n args v => ⨆ (dst : ℕ),
    ⌜args = [dst, n] ∧ v = 0⌝ * Assn.seq dst (List.range n)

theorem initRange_noRand : initRange.NoRand := by
  simp [initRange, forRange, forUp, Stmt.NoRand]

private theorem replicate_succ_eq (a n : ℕ) :
    Assn.list a (List.replicate (n + 1) 0) =
      (a ↦ 0) * Assn.list (a + 1) (List.replicate n 0) := by
  rw [List.replicate_succ, Assn.list_cons]

private theorem seq_eq_init (a : ℕ) (xs : List ℕ) :
    Assn.seq a xs = (a ↦ xs.length) * Assn.list (a + 1) xs := rfl

private theorem set_range_append_rep {n i : ℕ} (hi : i < n) :
    (List.range i ++ List.replicate (n - i) 0).set i i =
      List.range (i + 1) ++ List.replicate (n - (i + 1)) 0 := by
  refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
  by_cases hki : k = i
  · subst hki
    rw [List.getElem_set_self (by simp; omega), List.getElem_append_left (by simp)]
    simp
  · rw [List.getElem_set_ne (Ne.symm hki)]
    by_cases hlt : k < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp

theorem initRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initRange) :
    Meets w p f ((initRangeSpec w).withCost fun n _ => 18 * n + 30) := by
  sep_enter n with hdst1 h1
  sep_apply replicate_succ_eq dst n
  sep_apply (show Assn.list (dst + 1) (List.replicate n 0) =
      Assn.list (dst + 1) (List.range 0 ++ List.replicate (n - 0) 0) by simp)
  sep_run
  sep_for fun i =>
    ⟨[dst, n, dst + 1, i], i ≤ n, 8 * (n - i) + 4,
      [dst ↦ n, Assn.list (dst + 1) (List.range i ++ List.replicate (n - i) 0)]⟩
  · sep_run
    exact set_range_append_rep hhi
  · rw [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_apply (show (dst ↦ n) * Assn.list (dst + 1) (List.range n) =
        Assn.seq dst (List.range n) by rw [seq_eq_init, List.length_range])
    sep_run

/-- Zero `m` consecutive cells starting at `dst`. -/
wram_def zeroArray (dst, m) {
  for j in 0 .. m {
    mem[dst + j] := 0
  }
  return 0
}

/-- Specification of `zeroArray`: overwrites `Assn.block dst m` with zeros
(`(List.range m).map (fun _ => 0)`) in `O(m + 1)` time. -/
def zeroArraySpec (w : ℕ) : Spec ℕ where
  pre := fun m args => ⨆ (dst : ℕ),
    ⌜args = [dst, m] ∧ 1 < 2 ^ w⌝ * Assn.block dst m
  post := fun m args v => ⨆ (dst : ℕ),
    ⌜args = [dst, m] ∧ v = 0⌝ * Assn.list dst ((List.range m).map fun _ => 0)

theorem zeroArray_noRand : zeroArray.NoRand := by
  simp [zeroArray, forRange, forUp, Stmt.NoRand]

private theorem block_eq_iSup_rounds (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

theorem zeroArray_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some zeroArray) :
    Meets w p f ((zeroArraySpec w).withCost fun m _ => 16 * m + 16) := by
  sep_enter m with h1
  sep_apply block_eq_iSup_rounds dst m
  sep_for fun j =>
    ⟨[dst, m, j], j ≤ m, 6 * (m - j) + 4,
      [Assn.list dst (List.replicate j 0 ++ ys.drop j)]⟩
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
        congr 1; omega
  · rw [List.drop_of_length_le (by omega), List.append_nil]
    sep_apply (show Assn.list dst (List.replicate m 0) =
        Assn.list dst ((List.range m).map fun _ => 0) by
      congr 1; refine List.ext_getElem (by simp) fun k hk _ => by simp)
    sep_run

/-- Copy `len` words from `src` to `dst`. -/
wram_def copyList (src, dst, len) {
  for i in 0 .. len {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- Specification of `copyList`: copies `xs` into a zero-initialized buffer of length `cap ≥ xs.length`
and drops the unused suffix into `gc`, in `O(xs.length + 1)` time. -/
def copyListSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, cap) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ xs.length ≤ cap ∧ 1 < 2 ^ w⌝ *
      Assn.list src xs * Assn.list dst (List.replicate cap 0)
  post := fun (xs, _) args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ v = 0⌝ *
      Assn.list src xs * Assn.list dst xs

theorem copyList_noRand : copyList.NoRand := by
  simp [copyList, forRange, forUp, Stmt.NoRand]

private theorem list_drop_suffix_le (a : ℕ) (xs tail : List ℕ) :
    Assn.list a (xs ++ tail) ≤ Assn.list a xs * Assn.gc := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _)

theorem copyList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyList) :
    Meets w p f ((copyListSpec w).withCost fun x _ => 18 * x.1.length + 16) := by
  sep_enter ⟨xs, cap⟩ with hcap h1
  sep_apply (show Assn.list dst (List.replicate cap 0) =
      Assn.list dst (xs.take 0 ++ (List.replicate cap 0).drop 0) by simp)
  sep_for fun i =>
    ⟨[src, dst, xs.length, i], i ≤ xs.length, 8 * (xs.length - i) + 4,
      [Assn.list src xs, Assn.list dst (xs.take i ++ (List.replicate cap 0).drop i)]⟩
  · sep_run
    exact set_take_append_drop hhi (by simp; omega) rfl
  · rw [List.take_length]
    sep_apply list_drop_suffix_le dst xs ((List.replicate cap 0).drop xs.length)
    sep_run

/-! ### Algorithm 4 (`partitionRounds`): space, cost, specification, and proof -/

/-- Total heap space (in words) required by `partitionRounds` on `(n, m, k)`. -/
def roundsSpace (c' n m k : ℕ) : ℕ :=
  2 * n + 6 + Nat.clog 2 n * oneRoundSpace c' n m k + 1

/-- Constant factor for the total non-flow work of `partitionRounds`:
`2 * (oneRoundWorkConst C₄' C₅ + 40) + 245`, which is at most `2 * (198 * C₄' + 4 * C₅ + 3 * 575)`. -/
def roundsWorkConst (C₄' C₅ : ℕ) : ℕ :=
  2 * (oneRoundWorkConst C₄' C₅ + 40) + 245

theorem roundsWorkConst_le (C₄' C₅ : ℕ) :
    roundsWorkConst C₄' C₅ ≤ 2 * (198 * C₄' + 4 * C₅ + 3 * 575) := by
  unfold roundsWorkConst oneRoundWorkConst
  omega

/-- Named input for `partitionRounds`. -/
structure RoundsInput where
  G : Multigraph
  k : ℕ

/-- **Algorithm 4 (`PartitionRounds`)**, Section 6.2.
Writes at `h`:
* `mem[h] = 1` and `mem[h + 1] = 0` with a complete `k`-coloring at `cAddr`, OR
* `mem[h] = 0` and `Assn.seq (h + 1) S` for a nodup violating set `S` of `G` for `k`,
and returns the updated heap pointer `hCur`. -/
wram_def partitionRounds (initRangeIdx zeroArrIdx oneRoundIdx copyListIdx : ℕ)
    (eAddr, n, m, k, cAddr, h) {
  statusAddr := (h + n) + 2
  dAddr := statusAddr + 3
  hCur := (dAddr + n) + 1
  r0 := initRangeIdx(dAddr, n)
  r1 := zeroArrIdx(cAddr, m)
  t := 1
  status := 0
  ptr := dAddr
  sLen := 0
  while status == 0 {
    hCur := oneRoundIdx(eAddr, n, m, k, ptr, cAddr, t, statusAddr, hCur)
    status := mem[statusAddr]
    ptr := mem[statusAddr + 1]
    sLen := mem[statusAddr + 2]
    t := t + t
  }
  if status == 1 {
    mem[h] := 1
    mem[h + 1] := 0
    return hCur
  } else {
    mem[h] := 0
    mem[h + 1] := sLen
    r2 := copyListIdx(ptr, h + 2, sLen)
    return hCur
  }
}

/-- **Specification of Algorithm 4 (`PartitionRounds`)**, without cost. -/
def partitionRoundsSpec (w c' : ℕ) (T : Network → ℕ) (Df C₄ : ℕ) : Spec RoundsInput where
  pre := fun x args => ⨆ (eAddr : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.G.n, x.G.m, x.k, cAddr, h] ∧
      x.G.IsValid ∧ 2 ≤ x.G.n ∧ 1 ≤ x.k ∧
      x.k * x.G.n ≤ 2 * x.G.m ∧ x.G.n ≤ x.G.m ∧
      h + roundsSpace c' x.G.n x.G.m x.k ≤ 2 ^ w ∧
      (x.G.n + x.G.m + x.k * x.G.n + 2) ^ 2 < 2 ^ w ∧
      3 * x.G.n * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.block cAddr x.G.m *
      Assn.free h (2 ^ w - h)
  post := fun x args v => ⨆ (eAddr : ℕ) (cAddr : ℕ) (h : ℕ)
      (tag : ℕ) (cOut : ℕ → ℕ) (sOut : List ℕ) (L : List Network),
    ⌜args = [eAddr, x.G.n, x.G.m, x.k, cAddr, h] ∧
      h + x.G.n + 2 ≤ v ∧ v ≤ h + roundsSpace c' x.G.n x.G.m x.k ∧
      ((tag = 1 ∧ x.G.IsColoring x.k cOut ∧ sOut = []) ∨
       (tag = 0 ∧ sOut.Nodup ∧ x.G.IsViolatingSet x.k sOut.toFinset)) ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ 388 * C₄ * (x.G.m * lg x.k * lg x.G.m ^ 2)⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map cOut) *
      (h ↦ tag) *
      Assn.seq (h + 1) sOut *
      Assn.free v (2 ^ w - v) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

theorem partitionRounds_noRand (initRangeIdx zeroArrIdx oneRoundIdx copyListIdx : ℕ) :
    (partitionRounds initRangeIdx zeroArrIdx oneRoundIdx copyListIdx).NoRand := by
  simp [partitionRounds, Stmt.NoRand]

/-- State tracked by the `sep_while` invariant of `partitionRounds`. -/
private structure RoundsLoopState where
  j : ℕ
  st : RoundState
  status : ℕ
  ptr : ℕ
  sLen : ℕ
  tReg : ℕ
  hCur : ℕ
  cCur : ℕ → ℕ
  aList : List ℕ
  sList : List ℕ
  L : List Network

/-- Pure loop invariant for the `while status == 0` loop of `partitionRounds`. -/
private def RoundsLoopInv (w c' : ℕ) (G : Multigraph) (k h0 C₄ : ℕ)
    (s : RoundsLoopState) : Prop :=
  s.j ≤ Nat.clog 2 G.n ∧
  h0 + 2 * G.n + 6 ≤ s.hCur ∧
  s.hCur ≤ h0 + 2 * G.n + 6 + s.j * oneRoundSpace c' G.n G.m k ∧
  (∀ N ∈ s.L, N.IsAdmissible) ∧
  arcTotal s.L ≤ s.j * (194 * C₄ * (G.m * lg k * lg G.n)) ∧
  ((s.status = 0 ∧ RoundReach G k s.j s.st ∧ s.j < Nat.clog 2 G.n ∧ s.tReg = s.st.t ∧
      s.aList.Nodup ∧ s.aList.toFinset = s.st.D ∧ (∀ v ∈ s.aList, v < G.n) ∧
      (∀ idx < G.m, s.cCur idx = s.st.c idx) ∧ s.ptr + 1 < 2 ^ w) ∨
   (s.status = 1 ∧ G.IsColoring k s.cCur) ∨
   (s.status = 2 ∧ s.sList.Nodup ∧ G.IsViolatingSet k s.sList.toFinset ∧
      s.sLen = s.sList.length))

private theorem split_free_roundsInit {h n w : ℕ} (hle : h + (2 * n + 6) ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      (h ↦ 0) * (h + 1 ↦ 0) *
      Assn.list (h + 2) (List.replicate n 0) *
      Assn.list (h + n + 2) (List.replicate 3 0) *
      Assn.list (h + n + 5) (List.replicate (n + 1) 0) *
      Assn.free (h + 2 * n + 6) (2 ^ w - (h + 2 * n + 6)) := by
  have split1 : ∀ (a k r : ℕ), Assn.free a (k + r) =
      Assn.list a (List.replicate k 0) * Assn.free (a + k) r := Assn.free_add
  have e1 : 2 ^ w - h = 1 + (2 ^ w - (h + 1)) := by omega
  have e2 : 2 ^ w - (h + 1) = 1 + (2 ^ w - (h + 2)) := by omega
  have e3 : 2 ^ w - (h + 2) = n + (2 ^ w - (h + n + 2)) := by omega
  have e4 : 2 ^ w - (h + n + 2) = 3 + (2 ^ w - (h + n + 5)) := by omega
  have e5 : 2 ^ w - (h + n + 5) = (n + 1) + (2 ^ w - (h + 2 * n + 6)) := by omega
  rw [e1, split1, e2, split1, show h + 1 + 1 = h + 2 by omega,
    e3, split1, show h + 2 + n = h + n + 2 by omega,
    e4, split1, show h + n + 2 + 3 = h + n + 5 by omega,
    e5, split1, show h + n + 5 + (n + 1) = h + 2 * n + 6 by omega]
  simp only [List.replicate_one, Assn.list_singleton]
  ac_rfl

private theorem list_three_le_block (a x y z : ℕ) :
    Assn.list a [x, y, z] ≤ Assn.block a 3 :=
  Assn.list_le_block rfl

private theorem list_rep3_le_block (a : ℕ) :
    Assn.list a (List.replicate 3 0) ≤ Assn.block a 3 :=
  Assn.list_le_block rfl

private theorem isColoring_congr_rounds {G : Multigraph} {k : ℕ} {c₁ c₂ : ℕ → ℕ}
    (h : ∀ j < G.m, c₁ j = c₂ j) (hc : G.IsColoring k c₂) : G.IsColoring k c₁ := by
  refine ⟨⟨fun j hj => by rw [h j hj]; exact hc.1.1 j hj, fun col h1 hk => ?_⟩,
    fun j hj => by rw [h j hj]; exact hc.2 j hj⟩
  intro u steps hcyc
  refine hc.1.2 col h1 hk u steps ⟨?_, hcyc.2⟩
  have hwalk : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
      G.IsWalk {j | c₁ j = col} a st b → G.IsWalk {j | c₂ j = col} a st b := by
    intro a b st hw
    induction hw with
    | nil a => exact .nil a
    | cons he hj _ ih =>
      refine .cons ?_ hj ih
      simp only [Set.mem_ofPred_eq] at he ⊢
      rw [← h _ hj.lt_m]; exact he
  exact hwalk hcyc.1

private theorem violating_nodup_length_le_n {G : Multigraph} {k : ℕ} {S : List ℕ}
    (hnd : S.Nodup) (hV : G.IsViolatingSet k S.toFinset) : S.length ≤ G.n := by
  have hcard : S.toFinset.card ≤ G.n := by
    simpa [Finset.card_range] using Finset.card_le_card hV.1
  rwa [List.toFinset_card_of_nodup hnd] at hcard

private theorem rounds_total_arcs_le {C₄ n m k j : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    (hj : j ≤ Nat.clog 2 n) :
    j * (194 * C₄ * (m * lg k * lg n)) ≤ 388 * C₄ * (m * lg k * lg m ^ 2) := by
  have hclog : Nat.clog 2 n ≤ 2 * lg n := clog_le_two_mul_lg (by omega)
  have hlgn : lg n ≤ lg m := lg_mono hnm
  calc j * (194 * C₄ * (m * lg k * lg n))
      ≤ (2 * lg n) * (194 * C₄ * (m * lg k * lg n)) :=
        Nat.mul_le_mul_right _ (le_trans hj hclog)
    _ = 388 * C₄ * (m * lg k * (lg n * lg n)) := by ring
    _ ≤ 388 * C₄ * (m * lg k * (lg m * lg m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hlgn hlgn))
    _ = 388 * C₄ * (m * lg k * lg m ^ 2) := by ring

private theorem rounds_total_work_le {C₄' C₅ n m k : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m) :
    Nat.clog 2 n * ((oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg n)) +
      (45 * n + 20 * m + 180) ≤
      roundsWorkConst C₄' C₅ * (m * lg k * lg m ^ 2) := by
  have hclog : Nat.clog 2 n ≤ 2 * lg n := clog_le_two_mul_lg (by omega)
  have hlgn : lg n ≤ lg m := lg_mono hnm
  have hlgk : 1 ≤ lg k := lg_pos k
  have hlgm : 1 ≤ lg m := lg_pos m
  have hm1 : 1 ≤ m := by omega
  have hmlg : m ≤ m * lg k * lg m ^ 2 := by
    calc m = m * 1 * (1 * 1) := by ring
      _ ≤ m * lg k * (lg m * lg m) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hlgk) (Nat.mul_le_mul hlgm hlgm)
      _ = m * lg k * lg m ^ 2 := by ring
  have hloop : Nat.clog 2 n * ((oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg n)) ≤
      2 * (oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg m ^ 2) := by
    calc Nat.clog 2 n * ((oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg n))
        ≤ (2 * lg n) * ((oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg n)) :=
          Nat.mul_le_mul_right _ hclog
      _ = 2 * (oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * (lg n * lg n)) := by ring
      _ ≤ 2 * (oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * (lg m * lg m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hlgn hlgn))
      _ = 2 * (oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg m ^ 2) := by ring
  have hov : 45 * n + 20 * m + 180 ≤ 245 * (m * lg k * lg m ^ 2) := by
    have h1 : 45 * n + 20 * m + 180 ≤ 245 * m := by omega
    exact le_trans h1 (Nat.mul_le_mul_left 245 hmlg)
  unfold roundsWorkConst
  have hdist : (2 * (oneRoundWorkConst C₄' C₅ + 40) + 245) * (m * lg k * lg m ^ 2) =
      2 * (oneRoundWorkConst C₄' C₅ + 40) * (m * lg k * lg m ^ 2) +
        245 * (m * lg k * lg m ^ 2) := by ring
  omega

private theorem two_pow_lt_of_lt_clog_rounds {j n : ℕ} (h : j < Nat.clog 2 n) : 2 ^ j < n := by
  by_contra hge
  have hle : n ≤ 2 ^ j := Nat.le_of_not_lt hge
  have hclog : Nat.clog 2 n ≤ j := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  omega

/-- **Algorithm 4 (`PartitionRounds`)** meets `partitionRoundsSpec` in
`roundsWorkConst C₄' C₅ * (G.m * lg k * lg G.m ^ 2)` other work. -/
theorem partitionRounds_meets {w c' Df C₄ C₄' C₅ : ℕ} {p : Program} {T : Network → ℕ}
    {f initRangeIdx zeroArrIdx oneRoundIdx copyListIdx : ℕ}
    (hp : p.procs[f]? = some (partitionRounds initRangeIdx zeroArrIdx oneRoundIdx copyListIdx))
    (hinit : Meets w p initRangeIdx ((initRangeSpec w).withCost fun n _ => 18 * n + 30))
    (hzero : Meets w p zeroArrIdx ((zeroArraySpec w).withCost fun m _ => 16 * m + 16))
    (hround : Meets w p oneRoundIdx ((oneRoundSpec w c' T Df C₄).withCost fun x _ =>
      oneRoundWorkConst C₄' C₅ * (x.G.m * lg x.k * lg x.G.n)))
    (hcopy : Meets w p copyListIdx ((copyListSpec w).withCost fun x _ => 18 * x.1.length + 16)) :
    Meets w p f ((partitionRoundsSpec w c' T Df C₄).withCost fun x _ =>
      roundsWorkConst C₄' C₅ * (x.G.m * lg x.k * lg x.G.m ^ 2)) := by
  sep_enter ⟨G, k⟩ with hG hn2 hk1 hkn hnm hSpace hWord hWordRed
  have h2_lt : 2 < 2 ^ w := by
    have : 4 ≤ (G.n + G.m + k * G.n + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega : 2 ≤ G.n + G.m + k * G.n + 2) 2
    omega
  have h1_lt : 1 < 2 ^ w := by omega
  have h2n_lt : 2 * G.n < 2 ^ w := by
    have : 2 * G.n ≤ (G.n + G.m + k * G.n + 2) ^ 2 := by
      have h1 : G.n + G.m + k * G.n + 2 ≤ (G.n + G.m + k * G.n + 2) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
    omega
  have hInitFit : h + (2 * G.n + 6) < 2 ^ w := by unfold roundsSpace at hSpace; omega
  have hOneStepUnit : 1 ≤ G.m * lg k * lg G.n := by
    have h1 := lg_pos k; have h2 := lg_pos G.n
    exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2
  have hWorkInit := rounds_total_work_le (C₄' := C₄') (C₅ := C₅) (k := k) hn2 hnm
  set R := Nat.clog 2 G.n
  set B := (oneRoundWorkConst C₄' C₅ + 40) * (G.m * lg k * lg G.n)
  set E := 25 * G.n + 80
  sep_apply split_free_roundsInit (le_of_lt hInitFit)
  sep_apply list_rep3_le_block (h + G.n + 2)
  sep_step; sep_step; sep_step
  have hstAddr : statusAddr = h + G.n + 2 := by omega
  have hh0Cur : hCur = h + 2 * G.n + 6 := by omega
  subst hstAddr hh0Cur
  have hd0_eq : h + G.n + 2 + 3 = h + G.n + 5 := by omega
  rw [hd0_eq]
  have hd0_plus1 : h + G.n + 5 + 1 < 2 ^ w := by omega
  sep_step from G.n
  sep_step from G.m
  sep_step; sep_step; sep_step; sep_step
  subst hptr
  -- Initial loop state `s₀`
  have hreach0 : RoundReach G k 0 (roundInit G) := RoundReach.init
  have hinv0_clog := (lemma_6_2 hG hn2 hk1).1 0 (roundInit G) hreach0
  sep_apply (roundPayload_zero (h + G.n + 5) (List.range G.n) []).symm
  sep_while (fun s : RoundsLoopState =>
    ⟨[eAddr, G.n, G.m, k, cAddr, h, h + G.n + 2, h + G.n + 5, s.hCur, 0, 0,
      s.tReg, s.status, s.ptr, s.sLen, 0],
      RoundsLoopInv w c' G k h C₄ s,
      (((R - s.j : ℕ) : ℤ) * (B : ℤ) + (E : ℤ)) - ((Df * flowCost T s.L : ℕ) : ℤ),
      [Assn.list eAddr (edgeCells G.edges),
       Assn.list cAddr ((List.range G.m).map s.cCur),
       h ↦ 0, h + 1 ↦ 0,
       Assn.list (h + 2) (List.replicate G.n 0),
       Assn.block (h + G.n + 2) 3,
       roundPayload s.status s.ptr s.aList s.sList,
       Assn.free s.hCur (2 ^ w - s.hCur)]⟩)
    (fun s : RoundsLoopState => if s.status = 0 then R - s.j + 1 else 0)
    from (⟨0, roundInit G, 0, h + G.n + 5, 0, 1, h + 2 * G.n + 6, fun _ => 0,
            List.range G.n, [], []⟩ : RoundsLoopState) with s
  · -- Loop body: `s.status = 0`
    rcases hinv with ⟨hs_j_le, hs_hlo, hs_hhi, hs_Ladm, hs_Larcs, hs_br⟩
    rcases hs_br with ⟨_, hreach, hj_lt, ht_eq, haNd, haFin, haLt, hc_eq, hptr1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · have ⟨hinv_st, _⟩ := (lemma_6_2 hG hn2 hk1).1 s.j s.st hreach
      have ht_lt : s.st.t < G.n := by
        rw [hinv_st.t_eq]; exact two_pow_lt_of_lt_clog_rounds hj_lt
      have h2t_lt : s.st.t + s.st.t < 2 ^ w := by omega
      have hSpaceStep : s.hCur + oneRoundSpace c' G.n G.m k ≤ 2 ^ w := by
        have hmul : (s.j + 1) * oneRoundSpace c' G.n G.m k ≤
            Nat.clog 2 G.n * oneRoundSpace c' G.n G.m k :=
          Nat.mul_le_mul_right _ (by omega)
        unfold roundsSpace at hSpace
        have hstep_mul : (s.j + 1) * oneRoundSpace c' G.n G.m k =
            s.j * oneRoundSpace c' G.n G.m k + oneRoundSpace c' G.n G.m k := by ring
        omega
      sep_apply (show roundPayload s.status s.ptr s.aList s.sList = Assn.seq s.ptr s.aList by
        rw [hcond]; rfl)
      have hc_list : (List.range G.m).map s.cCur = (List.range G.m).map s.st.c :=
        List.map_congr_left fun idx hidx => hc_eq idx (List.mem_range.mp hidx)
      sep_apply (show Assn.list cAddr ((List.range G.m).map s.cCur) =
          Assn.list cAddr ((List.range G.m).map s.st.c) by rw [hc_list])
      rw [ht_eq]
      sep_step from (⟨G, k, s.j, s.st, s.aList⟩ : OneRoundInput) with
        hh'_lo hh'_hi hrPost hptr1' hLr_adm hLr_arcs
      sep_step; sep_step; sep_step; sep_step
      sep_apply list_three_le_block (h + G.n + 2) status ptr sLen
      have hL_all_adm : ∀ N ∈ s.L ++ L, N.IsAdmissible := fun N hN =>
        (List.mem_append.mp hN).elim (hs_Ladm N) (hLr_adm N)
      have hL_all_arcs : arcTotal (s.L ++ L) ≤ (s.j + 1) * (194 * C₄ * (G.m * lg k * lg G.n)) := by
        rw [arcTotal_append, Nat.add_mul, one_mul]; omega
      have hh'_hi_next : hCur ≤ h + 2 * G.n + 6 + (s.j + 1) * oneRoundSpace c' G.n G.m k := by
        rw [Nat.add_mul, one_mul]; omega
      have hcred_step : ((R - s.j : ℕ) : ℤ) * (B : ℤ) =
          ((R - (s.j + 1) : ℕ) : ℤ) * (B : ℤ) + (B : ℤ) := by
        have hsub : R - s.j = (R - (s.j + 1)) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hB_ge : oneRoundWorkConst C₄' C₅ * (G.m * lg k * lg G.n) + 40 ≤ B := by
        dsimp only [B]
        have : (oneRoundWorkConst C₄' C₅ + 40) * (G.m * lg k * lg G.n) =
            oneRoundWorkConst C₄' C₅ * (G.m * lg k * lg G.n) + 40 * (G.m * lg k * lg G.n) := by ring
        omega
      rcases hrPost with ⟨hrStep, ⟨rfl, st', rfl, haNd', haFin', haLt', hc_eq'⟩ |
        ⟨rfl, c₁, rfl, hc_eq'⟩ | ⟨rfl, S, rfl, hsNd', hsFin', hsLen'⟩⟩
      · -- Continue to next round (`status = 0`)
        have hreach' : RoundReach G k (s.j + 1) st' := RoundReach.step hreach hrStep
        have hinv' := (lemma_6_2 hG hn2 hk1).1 (s.j + 1) st' hreach'
        have ht'_eq : s.st.t + s.st.t = st'.t := by
          rw [hinv_st.t_eq, hinv'.1.t_eq, pow_succ']; omega
        have hInvNext : RoundsLoopInv w c' G k h C₄
            ⟨s.j + 1, st', 0, ptr, sLen, s.st.t + s.st.t, hCur, cNext, aOut, sOut, s.L ++ L⟩ := by
          dsimp only [RoundsLoopInv]
          exact ⟨by omega, by omega, hh'_hi_next, hL_all_adm, hL_all_arcs,
            Or.inl ⟨rfl, hreach', hinv'.2, ht'_eq, haNd', haFin', haLt', hc_eq', hptr1' rfl⟩⟩
        sep_exists (⟨s.j + 1, st', 0, ptr, sLen, s.st.t + s.st.t, hCur, cNext,
            aOut, sOut, s.L ++ L⟩ : RoundsLoopState)
        · rw [flowCost_append, Nat.mul_add, Nat.cast_add]; omega
        · simp [hcond]; omega
      · -- Stopped with complete coloring (`status = 1`)
        have hcol1 : G.IsColoring k c₁ := roundStep_stop_correct hrStep
        have hcolNext : G.IsColoring k cNext := isColoring_congr_rounds hc_eq' hcol1
        have hInvNext : RoundsLoopInv w c' G k h C₄
            ⟨s.j + 1, s.st, 1, ptr, sLen, s.st.t + s.st.t, hCur, cNext, aOut, sOut, s.L ++ L⟩ := by
          dsimp only [RoundsLoopInv]
          exact ⟨by omega, by omega, hh'_hi_next, hL_all_adm, hL_all_arcs,
            Or.inr (Or.inl ⟨rfl, hcolNext⟩)⟩
        sep_exists (⟨s.j + 1, s.st, 1, ptr, sLen, s.st.t + s.st.t, hCur, cNext,
            aOut, sOut, s.L ++ L⟩ : RoundsLoopState)
        · rw [flowCost_append, Nat.mul_add, Nat.cast_add]; omega
        · simp [hcond]
      · -- Stopped with violating set (`status = 2`)
        have hviol : G.IsViolatingSet k S := roundStep_stop_correct hrStep
        have hviol' : G.IsViolatingSet k sOut.toFinset := by rwa [hsFin']
        have hInvNext : RoundsLoopInv w c' G k h C₄
            ⟨s.j + 1, s.st, 2, ptr, sLen, s.st.t + s.st.t, hCur, cNext, aOut, sOut, s.L ++ L⟩ := by
          dsimp only [RoundsLoopInv]
          exact ⟨by omega, by omega, hh'_hi_next, hL_all_adm, hL_all_arcs,
            Or.inr (Or.inr ⟨rfl, hsNd', hviol', hsLen'⟩)⟩
        sep_exists (⟨s.j + 1, s.st, 2, ptr, sLen, s.st.t + s.st.t, hCur, cNext,
            aOut, sOut, s.L ++ L⟩ : RoundsLoopState)
        · rw [flowCost_append, Nat.mul_add, Nat.cast_add]; omega
        · simp [hcond]
    · omega
    · omega
  · -- Loop exit (`s.status ≠ 0`)
    rcases hinv with ⟨hs_j_le, hs_hlo, hs_hhi, hs_Ladm, hs_Larcs, hs_br⟩
    have hrem_nn : 0 ≤ ((R - s.j : ℕ) : ℤ) * (B : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hcur_hi : s.hCur ≤ h + roundsSpace c' G.n G.m k := by
      have hmul : s.j * oneRoundSpace c' G.n G.m k ≤ Nat.clog 2 G.n * oneRoundSpace c' G.n G.m k :=
        Nat.mul_le_mul_right _ hs_j_le
      unfold roundsSpace; omega
    have hL_tot : arcTotal s.L ≤ 388 * C₄ * (G.m * lg k * lg G.m ^ 2) :=
      le_trans hs_Larcs (rounds_total_arcs_le hn2 hnm hs_j_le)
    rcases hs_br with ⟨h0, _⟩ | ⟨h1, hcol⟩ | ⟨h2, hsNd, hsViol, hsLen⟩
    · exact absurd h0 hcond
    · -- Complete coloring (`s.status = 1`)
      rw [h1]
      sep_step; sep_step; sep_step
      sep_apply (show (h + 1 ↦ 0) = Assn.seq (h + 1) [] by simp)
      sep_step
      sep_exists eAddr, cAddr, h, 1, s.cCur, ([] : List ℕ), s.L
      exact Or.inl ⟨rfl, hcol, rfl⟩
    · -- Violating set (`s.status = 2`)
      rw [h2]
      have hsLen_le : s.sList.length ≤ G.n := violating_nodup_length_le_n hsNd hsViol
      sep_apply (show roundPayload 2 s.ptr s.aList s.sList = Assn.list s.ptr s.sList by rfl)
      sep_step; sep_step; sep_step
      rw [hsLen]
      sep_step from (s.sList, G.n)
      sep_apply (show (h + 1 ↦ s.sList.length) * Assn.list (h + 2) s.sList =
          Assn.seq (h + 1) s.sList by
        rw [seq_eq_init, show h + 1 + 1 = h + 2 by omega])
      sep_step
      sep_exists eAddr, cAddr, h, 0, s.cCur, s.sList, s.L
      exact Or.inr ⟨rfl, hsNd, hsViol⟩
  · -- Entry credit inequality
    simp only [Nat.sub_zero, flowCost_nil, mul_zero, Nat.cast_zero, sub_zero]
    have hW : ((R * B : ℕ) : ℤ) + (45 * G.n + 20 * G.m + 180 : ℕ) ≤
        ((roundsWorkConst C₄' C₅ * (G.m * lg k * lg G.m ^ 2) : ℕ) : ℤ) := by
      exact_mod_cast hWorkInit
    rw [Nat.cast_mul] at hW
    dsimp only [E]
    omega
  · -- Entry invariant for `s₀`
    dsimp only [RoundsLoopInv]
    refine ⟨by omega, le_rfl, by simp, by simp, by simp, Or.inl ?_⟩
    refine ⟨rfl, hreach0, hinv0_clog.2, rfl, List.nodup_range, ?_, ?_, fun _ _ => rfl, hd0_plus1⟩
    · ext v; simp [roundInit]
    · intro v hv; exact List.mem_range.mp hv

/-! ### Module -/

/-- Module containing `initRange`, `zeroArray`, `copyList`, and `partitionRounds`. -/
def roundsMod : Module String := ⟨[
  ("initRange", fun _ => initRange),
  ("zeroArray", fun _ => zeroArray),
  ("copyList", fun _ => copyList),
  ("partitionRounds", fun idx => partitionRounds
    (idx "initRange") (idx "zeroArray") (idx "oneRound") (idx "copyList"))
]⟩

theorem roundsMod_noRand : roundsMod.NoRand := by
  unfold roundsMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact fun _ => initRange_noRand
  · exact fun _ => zeroArray_noRand
  · exact fun _ => copyList_noRand
  · exact fun idx => partitionRounds_noRand _ _ _ _

/-- All Algorithm 4 procedures in one list of modules (expecting callees `"addVerts"` and
`"reduceDensity"`). -/
def allRoundsMods : List (Module String) :=
  [roundsMod, roundOneMod, roundStep3RunMod, roundStep3PrepMod, roundStep3HelpersMod]

theorem allRoundsMods_noRand : ∀ m ∈ allRoundsMods, m.NoRand := by
  intro m hm
  simp only [allRoundsMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact roundsMod_noRand
  · exact roundOneMod_noRand
  · exact roundStep3RunMod_noRand
  · exact roundStep3PrepMod_noRand
  · exact roundStep3HelpersMod_noRand

end Arboricity.Full
