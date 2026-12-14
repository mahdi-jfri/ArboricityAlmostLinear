module

public import Arboricity.Cited.Translate
public import WordRAM.Std.Bits
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module
import Mathlib.Tactic

/-!
# Computing `(toInstance N).bitLength` on the word RAM

This file implements and verifies the first phase of the minimum-cost flow bridge: given a network
encoded as `N.encode` at address `a`, compute `(toInstance N).bitLength` (the bit length `z` of
the translated `MinCostFlow.Instance`, from which `limbWidth = Nat.log 2 z + 1` is obtained).

* `arcsBitLength`: sums `arcBits` over all encoded arcs at `a` (`5` words per arc), calling
  `WordRAM.Std.log2` on `tail`, `head`, `capacity`, and `cost.natAbs`.
* `supplyBitLength`: sums `supplyBits` over all encoded supplies at `a` (`2` words per node).
* `computeBitLength`: combines `log2 n + 2`, `log2 m + 2`, `arcsBitLength`, and `supplyBitLength`.
* `bitLengthMod`: module bundling the three procedures.

Each procedure runs in `O(bitLength + 1)` steps (specifically `≤ 40 * bitLength + 220`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Cited

/-! ## Helper lemmas -/

theorem size_le_log_two_add_one (x : ℕ) : Nat.size x ≤ Nat.log 2 x + 1 := by
  have h := WordRAM.Std.log_two_eq_size_sub_one x
  omega

private theorem sum_take_add_drop {α : Type*} (f : α → ℕ) (l : List α) (j : ℕ) :
    ((l.take j).map f).sum + ((l.drop j).map f).sum = (l.map f).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem sum_take_succ {α : Type*} (f : α → ℕ) (l : List α) {j : ℕ} (hj : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f (l[j]'hj) := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

private theorem sum_drop_eq {α : Type*} (f : α → ℕ) (l : List α) {j : ℕ} (hj : j < l.length) :
    ((l.drop j).map f).sum = f (l[j]'hj) + ((l.drop (j + 1)).map f).sum := by
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]

private theorem ten_mul_length_le_sum_arcBits (as : List Arc) :
    10 * as.length ≤ (as.map arcBits).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [arcBits]; omega

private theorem two_mul_length_le_sum_supplyBits (ds : List ℤ) :
    2 * ds.length ≤ (ds.map supplyBits).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [supplyBits]; omega

/-! ## `arcsBitLength` -/

/-- Sum `arcBits` over `m` encoded arcs stored consecutively at `a` (`5` words per arc). -/
wram_def arcsBitLength (log2 : ℕ) (a, m) {
  tot := 0
  p := a
  v := 0
  t := 0
  for j in 0 .. m {
    v := mem[p]
    t := log2(v)
    tot := tot + t
    v := mem[p + 1]
    t := log2(v)
    tot := tot + t
    v := mem[p + 2]
    t := log2(v)
    tot := tot + t
    v := mem[p + 4]
    t := log2(v)
    tot := tot + t + 10
    p := p + 5
  }
  return tot
}

/-- Specification of `arcsBitLength`: returns `(as.map arcBits).sum` without modifying memory. -/
def arcsBitLengthSpec (w : ℕ) : Spec (ℕ × List Arc) where
  pre x args :=
    ⌜args = [x.1, x.2.length] ∧ x.1 + 5 * x.2.length < 2 ^ w ∧
      (x.2.map arcBits).sum < 2 ^ w ∧ 10 < 2 ^ w⌝ *
    Assn.list x.1 (x.2.flatMap arcWords) *
    $ ((30 * (x.2.map arcBits).sum + 35 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.1, x.2.length] ∧ v = (x.2.map arcBits).sum⌝ *
    Assn.list x.1 (x.2.flatMap arcWords)

theorem arcsBitLength_meets {w : ℕ} {p : Program} {f log2 : ℕ}
    (hp : p.procs[f]? = some (arcsBitLength log2))
    (hlog2 : Meets w p log2 ((WordRAM.Std.log2Spec w).withCost fun x _ => 12 * Nat.size x + 17)) :
    Meets w p f (arcsBitLengthSpec w) := by
  sep_enter ⟨a, as⟩ with hfit hsum h10
  have hlen : (as.flatMap arcWords).length = 5 * as.length := length_flatMap_arcWords as
  have h10m : 10 * as.length ≤ (as.map arcBits).sum := ten_mul_length_le_sum_arcBits as
  sep_run
  sep_for (fun j (vt : ℕ × ℕ) =>
    ⟨[a, as.length, ((as.take j).map arcBits).sum, a + 5 * j, vt.1, vt.2, j],
     j ≤ as.length,
     25 * ((as.drop j).map arcBits).sum + 5,
     [Assn.list a (as.flatMap arcWords)]⟩) with ⟨v, t⟩
  · have htake : ((as.take j).map arcBits).sum + ((as.drop j).map arcBits).sum =
        (as.map arcBits).sum := sum_take_add_drop arcBits as j
    have hdrop : ((as.drop j).map arcBits).sum =
        arcBits (as[j]'hhi) + ((as.drop (j + 1)).map arcBits).sum :=
      sum_drop_eq arcBits as hhi
    have hsucc : ((as.take (j + 1)).map arcBits).sum =
        ((as.take j).map arcBits).sum + arcBits (as[j]'hhi) :=
      sum_take_succ arcBits as hhi
    have he0 : (as.flatMap arcWords)[5 * j]'(by omega) = (as[j]'hhi).tail := by
      simpa [arcWords] using getElem_flatMap_arcWords as hhi (r := 0) (by omega)
    have he1 : (as.flatMap arcWords)[5 * j + 1]'(by omega) = (as[j]'hhi).head := by
      simpa [arcWords] using getElem_flatMap_arcWords as hhi (r := 1) (by omega)
    have he2 : (as.flatMap arcWords)[5 * j + 2]'(by omega) = (as[j]'hhi).capacity := by
      simpa [arcWords] using getElem_flatMap_arcWords as hhi (r := 2) (by omega)
    have he4 : (as.flatMap arcWords)[5 * j + 4]'(by omega) = (as[j]'hhi).cost.natAbs := by
      simpa [arcWords, Network.encodeInt] using getElem_flatMap_arcWords as hhi (r := 4) (by omega)
    have hs0 := size_le_log_two_add_one (as[j]'hhi).tail
    have hs1 := size_le_log_two_add_one (as[j]'hhi).head
    have hs2 := size_le_log_two_add_one (as[j]'hhi).capacity
    have hs4 := size_le_log_two_add_one (as[j]'hhi).cost.natAbs
    have hab : arcBits (as[j]'hhi) =
        Nat.log 2 (as[j]'hhi).tail + Nat.log 2 (as[j]'hhi).head +
          Nat.log 2 (as[j]'hhi).capacity + Nat.log 2 (as[j]'hhi).cost.natAbs + 10 := rfl
    sep_run
    all_goals
      simp only [he0, he1, he2, he4] at *
      subst_vars
      omega
  · simp only [List.take_length]
    sep_run
  · simp only [List.drop_zero]
    omega

/-! ## `supplyBitLength` -/

/-- Sum `supplyBits` over `n` encoded supplies stored consecutively at `a` (`2` words per node). -/
wram_def supplyBitLength (log2 : ℕ) (a, n) {
  tot := 0
  p := a
  v := 0
  t := 0
  for j in 0 .. n {
    v := mem[p + 1]
    t := log2(v)
    tot := tot + t + 2
    p := p + 2
  }
  return tot
}

/-- Specification of `supplyBitLength`: returns `(ds.map supplyBits).sum` without modifying
memory. -/
def supplyBitLengthSpec (w : ℕ) : Spec (ℕ × List ℤ) where
  pre x args :=
    ⌜args = [x.1, x.2.length] ∧ x.1 + 2 * x.2.length < 2 ^ w ∧
      (x.2.map supplyBits).sum < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list x.1 (x.2.flatMap Network.encodeInt) *
    $ ((40 * (x.2.map supplyBits).sum + 35 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.1, x.2.length] ∧ v = (x.2.map supplyBits).sum⌝ *
    Assn.list x.1 (x.2.flatMap Network.encodeInt)

theorem supplyBitLength_meets {w : ℕ} {p : Program} {f log2 : ℕ}
    (hp : p.procs[f]? = some (supplyBitLength log2))
    (hlog2 : Meets w p log2 ((WordRAM.Std.log2Spec w).withCost fun x _ => 12 * Nat.size x + 17)) :
    Meets w p f (supplyBitLengthSpec w) := by
  sep_enter ⟨a, ds⟩ with hfit hsum h4
  have hlen : (ds.flatMap Network.encodeInt).length = 2 * ds.length := length_flatMap_encodeInt ds
  have h2n : 2 * ds.length ≤ (ds.map supplyBits).sum := two_mul_length_le_sum_supplyBits ds
  sep_run
  sep_for (fun j (vt : ℕ × ℕ) =>
    ⟨[a, ds.length, ((ds.take j).map supplyBits).sum, a + 2 * j, vt.1, vt.2, j],
     j ≤ ds.length,
     35 * ((ds.drop j).map supplyBits).sum + 5,
     [Assn.list a (ds.flatMap Network.encodeInt)]⟩) with ⟨v, t⟩
  · have htake : ((ds.take j).map supplyBits).sum + ((ds.drop j).map supplyBits).sum =
        (ds.map supplyBits).sum := sum_take_add_drop supplyBits ds j
    have hdrop : ((ds.drop j).map supplyBits).sum =
        supplyBits (ds[j]'hhi) + ((ds.drop (j + 1)).map supplyBits).sum :=
      sum_drop_eq supplyBits ds hhi
    have hsucc : ((ds.take (j + 1)).map supplyBits).sum =
        ((ds.take j).map supplyBits).sum + supplyBits (ds[j]'hhi) :=
      sum_take_succ supplyBits ds hhi
    have he1 : (ds.flatMap Network.encodeInt)[2 * j + 1]'(by omega) = (ds[j]'hhi).natAbs := by
      simpa [Network.encodeInt] using getElem_flatMap_encodeInt ds hhi (r := 1) (by omega)
    have hs1 := size_le_log_two_add_one (ds[j]'hhi).natAbs
    have hsb : supplyBits (ds[j]'hhi) = Nat.log 2 (ds[j]'hhi).natAbs + 2 := rfl
    sep_run
    all_goals
      simp only [he1] at *
      subst_vars
      omega
  · simp only [List.take_length]
    sep_run
  · simp only [List.drop_zero]
    omega

/-! ## `computeBitLength` -/

/-- Compute `(toInstance N).bitLength` from `N.encode` at address `a`. -/
wram_def computeBitLength (log2 : ℕ) (arcsBL : ℕ) (supBL : ℕ) (a) {
  n := mem[a]
  m := mem[a + 1]
  t1 := log2(n)
  t2 := log2(m)
  s1 := arcsBL(a + 2, m)
  s2 := supBL(a + 2 + 5 * m, n)
  res := t1 + t2 + 4
  res := res + s1
  res := res + s2
  return res
}

private theorem list_encode_split (a : ℕ) (N : Network) :
    Assn.list a N.encode =
      (a ↦ N.nodes) * ((a + 1) ↦ N.arcs.length) *
        Assn.list (a + 2) (N.arcs.flatMap arcWords) *
        Assn.list (a + 2 + 5 * N.arcs.length) (N.supply.flatMap Network.encodeInt) := by
  rw [encode_eq, Assn.list_cons, Assn.list_cons, Assn.list_append, length_flatMap_arcWords]
  have h1 : a + 1 + 1 = a + 2 := by omega
  rw [h1]
  ac_rfl

/-- Specification of `computeBitLength`: returns `(toInstance N).bitLength` without modifying
`N.encode`. -/
def computeBitLengthSpec (w : ℕ) : Spec (ℕ × Network) where
  pre x args :=
    ⌜args = [x.1] ∧ x.1 + x.2.encode.length < 2 ^ w ∧
      (toInstance x.2).bitLength < 2 ^ w ∧ 10 < 2 ^ w⌝ *
    Assn.list x.1 x.2.encode *
    $ ((40 * (toInstance x.2).bitLength + 220 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.1] ∧ v = (toInstance x.2).bitLength⌝ *
    Assn.list x.1 x.2.encode

theorem computeBitLength_meets {w : ℕ} {p : Program} {f log2 arcsBL supBL : ℕ}
    (hp : p.procs[f]? = some (computeBitLength log2 arcsBL supBL))
    (hlog2 : Meets w p log2 ((WordRAM.Std.log2Spec w).withCost fun x _ => 12 * Nat.size x + 17))
    (harcs : Meets w p arcsBL (arcsBitLengthSpec w))
    (hsup : Meets w p supBL (supplyBitLengthSpec w)) :
    Meets w p f (computeBitLengthSpec w) := by
  sep_enter ⟨a, N⟩ with hfit hBL h10
  have hlen : N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := length_encode N
  have hBL_eq := toInstance_bitLength_eq N
  have hs_n := size_le_log_two_add_one N.nodes
  have hs_m := size_le_log_two_add_one N.arcs.length
  have hnodes : N.supply.length = N.nodes := rfl
  sep_apply list_encode_split a N
  have hfit_arcs : a + 2 + 5 * N.arcs.length < 2 ^ w := by omega
  have hfit_sup : a + 2 + 5 * N.arcs.length + 2 * N.supply.length < 2 ^ w := by omega
  have hsum_arcs : (N.arcs.map arcBits).sum < 2 ^ w := by omega
  have hsum_sup : (N.supply.map supplyBits).sum < 2 ^ w := by omega
  sep_run
  sep_apply (list_encode_split a N).symm
  sep_entail

/-! ## Module -/

/-- Module containing the bit-length procedures. -/
def bitLengthMod : Module String :=
  ⟨[("arcsBitLength", fun idx => arcsBitLength (idx "log2")),
    ("supplyBitLength", fun idx => supplyBitLength (idx "log2")),
    ("computeBitLength", fun idx =>
      computeBitLength (idx "log2") (idx "arcsBitLength") (idx "supplyBitLength"))]⟩

theorem bitLengthMod_noRand : bitLengthMod.NoRand := by
  wram_no_rand

end Arboricity.Cited
