module

public import Arboricity.Cited.Translate
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Encoding `(toInstance N).encode` on the word RAM

This file implements and verifies the second phase of the minimum-cost flow bridge: given
`N.encode` at `src`, `k = (toInstance N).limbWidth`, and `base = 2 ^ k`, write
`(toInstance N).encode` into free memory starting at `dst`, splitting each integer into base-`2^k`
limbs (`MinCostFlow.encodeInt`).

* `writeInt`: writes `[sign, (Nat.digits base val).length] ++ Nat.digits base val` into free
  memory starting at `out` and returns the next free address.
* `encodeArcs`: writes `as.flatMap (edgeEncode k)` for `m` encoded arcs at `src`.
* `encodeSupply`: writes `ds.flatMap (MinCostFlow.encodeInt k)` for `n` encoded supplies at `src`.
* `encodeInstance`: writes `[k, n, m]` followed by `encodeArcs` and `encodeSupply`.
* `encodeMod`: module bundling the four procedures.

The total cost is linear in `(toInstance N).encode.length` (`≤ 50 * len + 180`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Cited

/-! ## Helper lemmas on `Assn.free` and `List.flatMap` -/

private theorem free_split1 {a r : ℕ} (hr : 1 ≤ r) :
    Assn.free a r = (a ↦ 0) * Assn.free (a + 1) (r - 1) := by
  have h : r = (r - 1) + 1 := by omega
  conv_lhs => rw [h, Assn.free_succ]

private theorem free_split2 {a r : ℕ} (hr : 2 ≤ r) :
    Assn.free a r = (a ↦ 0) * ((a + 1) ↦ 0) * Assn.free (a + 2) (r - 2) := by
  rw [free_split1 (by omega), free_split1 (a := a + 1) (by omega)]
  have h1 : a + 1 + 1 = a + 2 := by omega
  have h2 : r - 1 - 1 = r - 2 := by omega
  rw [h1, h2, mul_assoc]

private theorem free_split3 {a r : ℕ} (hr : 3 ≤ r) :
    Assn.free a r = (a ↦ 0) * ((a + 1) ↦ 0) * ((a + 2) ↦ 0) * Assn.free (a + 3) (r - 3) := by
  rw [free_split2 (by omega), free_split1 (a := a + 2) (by omega)]
  have h1 : a + 2 + 1 = a + 3 := by omega
  have h2 : r - 2 - 1 = r - 3 := by omega
  rw [h1, h2]
  ac_rfl

private theorem free_split4 {a r : ℕ} (hr : 4 ≤ r) :
    Assn.free a r = (a ↦ 0) * ((a + 1) ↦ 0) * ((a + 2) ↦ 0) * ((a + 3) ↦ 0) *
      Assn.free (a + 4) (r - 4) := by
  rw [free_split3 (by omega), free_split1 (a := a + 3) (by omega)]
  have h1 : a + 3 + 1 = a + 4 := by omega
  have h2 : r - 3 - 1 = r - 4 := by omega
  rw [h1, h2]
  ac_rfl

private theorem list_snoc (a : ℕ) (xs : List ℕ) (v : ℕ) :
    Assn.list a xs * ((a + xs.length) ↦ v) = Assn.list a (xs ++ [v]) := by
  rw [Assn.list_append, Assn.list_singleton]

private theorem list_cons2 (a x y : ℕ) (xs : List ℕ) :
    (a ↦ x) * ((a + 1) ↦ y) * Assn.list (a + 2) xs = Assn.list a (x :: y :: xs) := by
  rw [Assn.list_cons, Assn.list_cons, show a + 1 + 1 = a + 2 by omega, mul_assoc]

private theorem list_cons3 (a x y z : ℕ) (xs : List ℕ) :
    (a ↦ x) * ((a + 1) ↦ y) * ((a + 2) ↦ z) * Assn.list (a + 3) xs =
      Assn.list a (x :: y :: z :: xs) := by
  rw [Assn.list_cons, Assn.list_cons, Assn.list_cons,
    show a + 1 + 1 = a + 2 by omega, show a + 2 + 1 = a + 3 by omega]
  ac_rfl

private theorem list_cons4 (a x y z u : ℕ) (xs : List ℕ) :
    (a ↦ x) * ((a + 1) ↦ y) * ((a + 2) ↦ z) * ((a + 3) ↦ u) * Assn.list (a + 4) xs =
      Assn.list a (x :: y :: z :: u :: xs) := by
  rw [Assn.list_cons, Assn.list_cons, Assn.list_cons, Assn.list_cons,
    show a + 1 + 1 = a + 2 by omega, show a + 2 + 1 = a + 3 by omega,
    show a + 3 + 1 = a + 4 by omega]
  ac_rfl

private theorem list_encode_split_enc (a : ℕ) (N : Network) :
    Assn.list a N.encode =
      (a ↦ N.nodes) * ((a + 1) ↦ N.arcs.length) *
        Assn.list (a + 2) (N.arcs.flatMap arcWords) *
        Assn.list (a + 2 + 5 * N.arcs.length) (N.supply.flatMap Network.encodeInt) := by
  rw [encode_eq, Assn.list_cons, Assn.list_cons, Assn.list_append, length_flatMap_arcWords]
  have h1 : a + 1 + 1 = a + 2 := by omega
  rw [h1]
  ac_rfl

private theorem flatMap_take_add_drop {α β : Type*} (f : α → List β) (l : List α) (j : ℕ) :
    ((l.take j).flatMap f).length + ((l.drop j).flatMap f).length = (l.flatMap f).length := by
  rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]

private theorem flatMap_take_succ {α β : Type*} (f : α → List β) (l : List α) {j : ℕ}
    (hj : j < l.length) :
    (l.take (j + 1)).flatMap f = (l.take j).flatMap f ++ f (l[j]'hj) := by
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, List.flatMap_singleton]

private theorem flatMap_drop_eq {α β : Type*} (f : α → List β) (l : List α) {j : ℕ}
    (hj : j < l.length) :
    (l.drop j).flatMap f = f (l[j]'hj) ++ (l.drop (j + 1)).flatMap f := by
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons]

private theorem eight_mul_length_le_edgeEncode (k : ℕ) (as : List Arc) :
    8 * as.length ≤ (as.flatMap (edgeEncode k)).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, edgeEncode,
      MinCostFlow.encodeInt]
    omega

private theorem two_mul_length_le_encodeInt (k : ℕ) (ds : List ℤ) :
    2 * ds.length ≤ (ds.flatMap (MinCostFlow.encodeInt k)).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, MinCostFlow.encodeInt]
    omega

/-! ## `writeInt` -/

/-- Write `[sign, (Nat.digits base val).length] ++ Nat.digits base val` starting at `out` and
return the address immediately after the last written word. -/
wram_def writeInt (out, sign, val, base) {
  mem[out] := sign
  p := out + 2
  d := 0
  while val {
    mem[p] := val % base
    val := val / base
    p := p + 1
    d := d + 1
  }
  mem[out + 1] := d
  return p
}

/-- Ghost argument for `writeIntSpec`. -/
structure WriteIntArg where
  out : ℕ
  sign : ℕ
  val : ℕ
  base : ℕ
  rem : ℕ

/-- Specification of `writeInt`. -/
def writeIntSpec (w : ℕ) : Spec WriteIntArg where
  pre x args :=
    ⌜args = [x.out, x.sign, x.val, x.base] ∧ 2 ≤ x.base ∧
      2 + (Nat.digits x.base x.val).length ≤ x.rem ∧
      x.out + (2 + (Nat.digits x.base x.val).length) < 2 ^ w⌝ *
    Assn.free x.out x.rem *
    $ ((35 * (Nat.digits x.base x.val).length + 50 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.out, x.sign, x.val, x.base] ∧
      v = x.out + 2 + (Nat.digits x.base x.val).length⌝ *
    Assn.list x.out (x.sign :: (Nat.digits x.base x.val).length :: Nat.digits x.base x.val) *
    Assn.free v (x.rem - (2 + (Nat.digits x.base x.val).length))

theorem writeInt_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some writeInt) :
    Meets w p f (writeIntSpec w) := by
  sep_enter x with hbase hrem hfit
  rcases x with ⟨out, sign, val0, base, rem⟩
  dsimp only at hbase hrem hfit ⊢
  sep_apply free_split2 (a := out) (r := rem) (by omega)
  sep_run
  sep_while (fun q : ℕ × List ℕ =>
    ⟨[out, sign, q.1, base, out + 2 + q.2.length, q.2.length],
     Nat.digits base val0 = q.2 ++ Nat.digits base q.1,
     35 * (Nat.digits base q.1).length + 20,
     [(out ↦ sign), ((out + 1) ↦ 0), Assn.list (out + 2) q.2,
      Assn.free (out + 2 + q.2.length) (rem - 2 - q.2.length)]⟩)
    (fun q => q.1) from (val0, []) with ⟨curVal, pref⟩
  · have hpos : 0 < curVal := Nat.pos_of_ne_zero hcond
    have hdig : Nat.digits base curVal = curVal % base :: Nat.digits base (curVal / base) :=
      Nat.digits_def' hbase hpos
    have hlen_all : (Nat.digits base val0).length = pref.length + (Nat.digits base curVal).length := by
      rw [hinv, List.length_append]
    have hlen_dig : (Nat.digits base curVal).length = (Nat.digits base (curVal / base)).length + 1 := by
      rw [hdig, List.length_cons]
    have hrem_pos : 1 ≤ rem - 2 - pref.length := by omega
    sep_apply free_split1 (a := out + 2 + pref.length) (r := rem - 2 - pref.length) hrem_pos
    sep_step
    sep_apply list_snoc (out + 2) pref (curVal % base)
    have hdiv_lt : curVal / base < curVal := Nat.div_lt_self hpos (by omega)
    have hinv' : Nat.digits base val0 = (pref ++ [curVal % base]) ++ Nat.digits base (curVal / base) := by
      rw [hinv, hdig]; simp
    have hlen' : (pref ++ [curVal % base]).length = pref.length + 1 := by simp
    sep_run
  · simp only [Nat.digits_zero, List.append_nil] at hinv
    subst hinv
    sep_step
    sep_apply list_cons2 out sign (Nat.digits base val0).length (Nat.digits base val0)
    sep_step
  · simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil]
    sep_entail

/-! ## `encodeArcs` -/

/-- Encode `m` arcs from `N.encode` at `src` into `(toInstance N).encode` format starting at `dst`,
returning the address after the last written word. -/
wram_def encodeArcs (writeInt : ℕ) (src, dst, m, base) {
  p := src
  q := dst
  s := 0
  v := 0
  for j in 0 .. m {
    v := mem[p]
    mem[q] := v
    v := mem[p + 1]
    mem[q + 1] := v
    mem[q + 2] := 0
    mem[q + 3] := 0
    v := mem[p + 2]
    q := writeInt(q + 4, 0, v, base)
    s := mem[p + 3]
    v := mem[p + 4]
    q := writeInt(q, s, v, base)
    p := p + 5
  }
  return q
}

/-- Ghost argument for `encodeArcsSpec`. -/
structure EncodeArcsArg where
  src : ℕ
  dst : ℕ
  as : List Arc
  k : ℕ
  rem : ℕ

/-- Specification of `encodeArcs`. -/
def encodeArcsSpec (w : ℕ) : Spec EncodeArcsArg where
  pre x args :=
    ⌜args = [x.src, x.dst, x.as.length, 2 ^ x.k] ∧ 1 ≤ x.k ∧
      x.src + 5 * x.as.length < 2 ^ w ∧
      (x.as.flatMap (edgeEncode x.k)).length ≤ x.rem ∧
      x.dst + (x.as.flatMap (edgeEncode x.k)).length < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list x.src (x.as.flatMap arcWords) *
    Assn.free x.dst x.rem *
    $ ((40 * (x.as.flatMap (edgeEncode x.k)).length + 50 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.src, x.dst, x.as.length, 2 ^ x.k] ∧
      v = x.dst + (x.as.flatMap (edgeEncode x.k)).length⌝ *
    Assn.list x.src (x.as.flatMap arcWords) *
    Assn.list x.dst (x.as.flatMap (edgeEncode x.k)) *
    Assn.free v (x.rem - (x.as.flatMap (edgeEncode x.k)).length)

theorem encodeArcs_meets {w : ℕ} {p : Program} {f wi : ℕ}
    (hp : p.procs[f]? = some (encodeArcs wi))
    (hwi : Meets w p wi (writeIntSpec w)) :
    Meets w p f (encodeArcsSpec w) := by
  sep_enter x with hk hsrc hrem hdst h6
  rcases x with ⟨src, dst, as, k, rem⟩
  dsimp only at hk hsrc hrem hdst h6 ⊢
  have hbase : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hlen_in : (as.flatMap arcWords).length = 5 * as.length := length_flatMap_arcWords as
  have h8m : 8 * as.length ≤ (as.flatMap (edgeEncode k)).length :=
    eight_mul_length_le_edgeEncode k as
  sep_run
  sep_for (fun j (sv : ℕ × ℕ) =>
    ⟨[src, dst, as.length, 2 ^ k, src + 5 * j,
      dst + ((as.take j).flatMap (edgeEncode k)).length, sv.1, sv.2, j],
     j ≤ as.length,
     35 * ((as.drop j).flatMap (edgeEncode k)).length + 5,
     [Assn.list src (as.flatMap arcWords),
      Assn.list dst ((as.take j).flatMap (edgeEncode k)),
      Assn.free (dst + ((as.take j).flatMap (edgeEncode k)).length)
        (rem - ((as.take j).flatMap (edgeEncode k)).length)]⟩) with ⟨s, v⟩
  · set a := as[j]'hhi
    set pref := (as.take j).flatMap (edgeEncode k)
    set suf := (as.drop (j + 1)).flatMap (edgeEncode k)
    have htake : pref.length + ((as.drop j).flatMap (edgeEncode k)).length =
        (as.flatMap (edgeEncode k)).length := flatMap_take_add_drop (edgeEncode k) as j
    have hdrop : ((as.drop j).flatMap (edgeEncode k)).length =
        (edgeEncode k a).length + suf.length := by
      rw [flatMap_drop_eq (edgeEncode k) as hhi, List.length_append]
    have hsucc : (as.take (j + 1)).flatMap (edgeEncode k) = pref ++ edgeEncode k a :=
      flatMap_take_succ (edgeEncode k) as hhi
    have hsucc_len : ((as.take (j + 1)).flatMap (edgeEncode k)).length =
        pref.length + (edgeEncode k a).length := by
      rw [hsucc, List.length_append]
    have hlen_e : (edgeEncode k a).length =
        8 + (Nat.digits (2 ^ k) a.capacity).length + (Nat.digits (2 ^ k) a.cost.natAbs).length := by
      simp [edgeEncode, MinCostFlow.encodeInt]
      omega
    have he0 : (as.flatMap arcWords)[5 * j]'(by omega) = a.tail := by
      simpa [arcWords, a] using getElem_flatMap_arcWords as hhi (r := 0) (by omega)
    have he1 : (as.flatMap arcWords)[5 * j + 1]'(by omega) = a.head := by
      simpa [arcWords, a] using getElem_flatMap_arcWords as hhi (r := 1) (by omega)
    have he2 : (as.flatMap arcWords)[5 * j + 2]'(by omega) = a.capacity := by
      simpa [arcWords, a] using getElem_flatMap_arcWords as hhi (r := 2) (by omega)
    have he3 : (as.flatMap arcWords)[5 * j + 3]'(by omega) = if a.cost < 0 then 1 else 0 := by
      simpa [arcWords, Network.encodeInt, a] using getElem_flatMap_arcWords as hhi (r := 3) (by omega)
    have he4 : (as.flatMap arcWords)[5 * j + 4]'(by omega) = a.cost.natAbs := by
      simpa [arcWords, Network.encodeInt, a] using getElem_flatMap_arcWords as hhi (r := 4) (by omega)
    have hq_rem : 4 ≤ rem - pref.length := by omega
    sep_apply free_split4 (a := dst + pref.length) (r := rem - pref.length) hq_rem
    -- Step through the 4 stores and load `capacity`
    sep_step; simp only [he0] at *; subst_vars
    sep_step
    sep_step; simp only [he1] at *; subst_vars
    sep_step
    sep_step
    sep_step
    sep_step; simp only [he2] at *; subst_vars
    -- First `writeInt` call: capacity
    let w1 : WriteIntArg := ⟨dst + pref.length + 4, 0, a.capacity, 2 ^ k, rem - pref.length - 4⟩
    have hw1_rem : 2 + (Nat.digits (2 ^ k) a.capacity).length ≤ rem - pref.length - 4 := by omega
    have hw1_fit : dst + pref.length + 4 + (2 + (Nat.digits (2 ^ k) a.capacity).length) < 2 ^ w := by
      omega
    sep_step from w1
    dsimp only [w1] at *
    -- Load `costSign` and `costAbs`
    sep_step; simp only [he3] at *; subst_vars
    sep_step; simp only [he4] at *; subst_vars
    -- Second `writeInt` call: cost
    let q1 := dst + pref.length + 4 + 2 + (Nat.digits (2 ^ k) a.capacity).length
    let w2 : WriteIntArg :=
      ⟨q1, if a.cost < 0 then 1 else 0, a.cost.natAbs, 2 ^ k,
       rem - pref.length - 4 - (2 + (Nat.digits (2 ^ k) a.capacity).length)⟩
    have hw2_rem : 2 + (Nat.digits (2 ^ k) a.cost.natAbs).length ≤ w2.rem := by
      dsimp only [w2]; omega
    have hw2_fit : q1 + (2 + (Nat.digits (2 ^ k) a.cost.natAbs).length) < 2 ^ w := by
      dsimp only [q1]; omega
    sep_step from w2
    dsimp only [w2, q1] at *
    -- Combine the written words into `edgeEncode k a` and append to `pref`
    have hcap_eq : (0 :: (Nat.digits (2 ^ k) a.capacity).length :: Nat.digits (2 ^ k) a.capacity) =
        MinCostFlow.encodeInt k (a.capacity : ℤ) := by
      simp [MinCostFlow.encodeInt]
    have hcost_eq : ((if a.cost < 0 then 1 else 0) :: (Nat.digits (2 ^ k) a.cost.natAbs).length ::
        Nat.digits (2 ^ k) a.cost.natAbs) = MinCostFlow.encodeInt k a.cost := rfl
    have hcomb :
        (dst + pref.length ↦ a.tail) * (dst + pref.length + 1 ↦ a.head) *
          (dst + pref.length + 2 ↦ 0) * (dst + pref.length + 3 ↦ 0) *
          Assn.list (dst + pref.length + 4)
            (0 :: (Nat.digits (2 ^ k) a.capacity).length :: Nat.digits (2 ^ k) a.capacity) *
          Assn.list (dst + pref.length + 4 + 2 + (Nat.digits (2 ^ k) a.capacity).length)
            ((if a.cost < 0 then 1 else 0) :: (Nat.digits (2 ^ k) a.cost.natAbs).length ::
              Nat.digits (2 ^ k) a.cost.natAbs) =
        Assn.list (dst + pref.length) (edgeEncode k a) := by
      rw [hcap_eq, hcost_eq]
      have hlen_c : (MinCostFlow.encodeInt k (a.capacity : ℤ)).length =
          2 + (Nat.digits (2 ^ k) a.capacity).length := by simp [MinCostFlow.encodeInt]; omega
      have haddr : dst + pref.length + 4 + 2 + (Nat.digits (2 ^ k) a.capacity).length =
          dst + pref.length + 4 + (MinCostFlow.encodeInt k (a.capacity : ℤ)).length := by omega
      rw [haddr, mul_assoc _ (Assn.list (dst + pref.length + 4) _), ← Assn.list_append]
      exact list_cons4 (dst + pref.length) a.tail a.head 0 0 _
    sep_apply hcomb
    sep_apply (Assn.list_append dst pref (edgeEncode k a)).symm
    rw [← hsucc]
    sep_run
  · simp only [List.take_length]
    sep_run
  · simp only [List.take_zero, List.flatMap_nil, List.length_nil, List.drop_zero,
      Nat.add_zero, Nat.sub_zero, Assn.list_nil]
    sep_entail

/-! ## `encodeSupply` -/

/-- Encode `n` supplies from `N.encode` at `src` into `(toInstance N).encode` format starting at
`dst`, returning the address after the last written word. -/
wram_def encodeSupply (writeInt : ℕ) (src, dst, n, base) {
  p := src
  q := dst
  s := 0
  v := 0
  for j in 0 .. n {
    s := mem[p]
    v := mem[p + 1]
    q := writeInt(q, s, v, base)
    p := p + 2
  }
  return q
}

/-- Ghost argument for `encodeSupplySpec`. -/
structure EncodeSupplyArg where
  src : ℕ
  dst : ℕ
  ds : List ℤ
  k : ℕ
  rem : ℕ

/-- Specification of `encodeSupply`. -/
def encodeSupplySpec (w : ℕ) : Spec EncodeSupplyArg where
  pre x args :=
    ⌜args = [x.src, x.dst, x.ds.length, 2 ^ x.k] ∧ 1 ≤ x.k ∧
      x.src + 2 * x.ds.length < 2 ^ w ∧
      (x.ds.flatMap (MinCostFlow.encodeInt x.k)).length ≤ x.rem ∧
      x.dst + (x.ds.flatMap (MinCostFlow.encodeInt x.k)).length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list x.src (x.ds.flatMap Network.encodeInt) *
    Assn.free x.dst x.rem *
    $ ((55 * (x.ds.flatMap (MinCostFlow.encodeInt x.k)).length + 50 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.src, x.dst, x.ds.length, 2 ^ x.k] ∧
      v = x.dst + (x.ds.flatMap (MinCostFlow.encodeInt x.k)).length⌝ *
    Assn.list x.src (x.ds.flatMap Network.encodeInt) *
    Assn.list x.dst (x.ds.flatMap (MinCostFlow.encodeInt x.k)) *
    Assn.free v (x.rem - (x.ds.flatMap (MinCostFlow.encodeInt x.k)).length)

theorem encodeSupply_meets {w : ℕ} {p : Program} {f wi : ℕ}
    (hp : p.procs[f]? = some (encodeSupply wi))
    (hwi : Meets w p wi (writeIntSpec w)) :
    Meets w p f (encodeSupplySpec w) := by
  sep_enter x with hk hsrc hrem hdst h4
  rcases x with ⟨src, dst, ds, k, rem⟩
  dsimp only at hk hsrc hrem hdst h4 ⊢
  have hbase : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hlen_in : (ds.flatMap Network.encodeInt).length = 2 * ds.length :=
    length_flatMap_encodeInt ds
  have h2n : 2 * ds.length ≤ (ds.flatMap (MinCostFlow.encodeInt k)).length :=
    two_mul_length_le_encodeInt k ds
  sep_run
  sep_for (fun j (sv : ℕ × ℕ) =>
    ⟨[src, dst, ds.length, 2 ^ k, src + 2 * j,
      dst + ((ds.take j).flatMap (MinCostFlow.encodeInt k)).length, sv.1, sv.2, j],
     j ≤ ds.length,
     50 * ((ds.drop j).flatMap (MinCostFlow.encodeInt k)).length + 5,
     [Assn.list src (ds.flatMap Network.encodeInt),
      Assn.list dst ((ds.take j).flatMap (MinCostFlow.encodeInt k)),
      Assn.free (dst + ((ds.take j).flatMap (MinCostFlow.encodeInt k)).length)
        (rem - ((ds.take j).flatMap (MinCostFlow.encodeInt k)).length)]⟩) with ⟨s, v⟩
  · set z := ds[j]'hhi
    set pref := (ds.take j).flatMap (MinCostFlow.encodeInt k)
    set suf := (ds.drop (j + 1)).flatMap (MinCostFlow.encodeInt k)
    have htake : pref.length + ((ds.drop j).flatMap (MinCostFlow.encodeInt k)).length =
        (ds.flatMap (MinCostFlow.encodeInt k)).length :=
      flatMap_take_add_drop (MinCostFlow.encodeInt k) ds j
    have hdrop : ((ds.drop j).flatMap (MinCostFlow.encodeInt k)).length =
        (MinCostFlow.encodeInt k z).length + suf.length := by
      rw [flatMap_drop_eq (MinCostFlow.encodeInt k) ds hhi, List.length_append]
    have hsucc : (ds.take (j + 1)).flatMap (MinCostFlow.encodeInt k) =
        pref ++ MinCostFlow.encodeInt k z :=
      flatMap_take_succ (MinCostFlow.encodeInt k) ds hhi
    have hsucc_len : ((ds.take (j + 1)).flatMap (MinCostFlow.encodeInt k)).length =
        pref.length + (MinCostFlow.encodeInt k z).length := by
      rw [hsucc, List.length_append]
    have hlen_z : (MinCostFlow.encodeInt k z).length =
        2 + (Nat.digits (2 ^ k) z.natAbs).length := by
      simp [MinCostFlow.encodeInt]; omega
    have he0 : (ds.flatMap Network.encodeInt)[2 * j]'(by omega) = if z < 0 then 1 else 0 := by
      simpa [Network.encodeInt, z] using getElem_flatMap_encodeInt ds hhi (r := 0) (by omega)
    have he1 : (ds.flatMap Network.encodeInt)[2 * j + 1]'(by omega) = z.natAbs := by
      simpa [Network.encodeInt, z] using getElem_flatMap_encodeInt ds hhi (r := 1) (by omega)
    sep_step; simp only [he0] at *; subst_vars
    sep_step; simp only [he1] at *; subst_vars
    let w1 : WriteIntArg :=
      ⟨dst + pref.length, if z < 0 then 1 else 0, z.natAbs, 2 ^ k, rem - pref.length⟩
    have hw1_rem : 2 + (Nat.digits (2 ^ k) z.natAbs).length ≤ w1.rem := by
      dsimp only [w1]; omega
    have hw1_fit : dst + pref.length + (2 + (Nat.digits (2 ^ k) z.natAbs).length) < 2 ^ w := by
      omega
    sep_step from w1
    dsimp only [w1] at *
    have hlist_z :
        Assn.list (dst + pref.length)
          ((if z < 0 then 1 else 0) :: (Nat.digits (2 ^ k) z.natAbs).length ::
            Nat.digits (2 ^ k) z.natAbs) =
        Assn.list (dst + pref.length) (MinCostFlow.encodeInt k z) := rfl
    sep_apply hlist_z
    sep_apply (Assn.list_append dst pref (MinCostFlow.encodeInt k z)).symm
    rw [← hsucc]
    sep_run
  · simp only [List.take_length]
    sep_run
  · simp only [List.take_zero, List.flatMap_nil, List.length_nil, List.drop_zero,
      Nat.add_zero, Nat.sub_zero, Assn.list_nil]
    sep_entail

/-! ## `encodeInstance` -/

/-- Write `(toInstance N).encode` into free memory starting at `dst` from `N.encode` at `src`,
given `k = (toInstance N).limbWidth` and `base = 2 ^ k`. Returns `dst + (toInstance N).encode.length`. -/
wram_def encodeInstance (encArcs : ℕ) (encSup : ℕ) (src, dst, k, base) {
  n := mem[src]
  m := mem[src + 1]
  mem[dst] := k
  mem[dst + 1] := n
  mem[dst + 2] := m
  q := encArcs(src + 2, dst + 3, m, base)
  q := encSup(src + 2 + 5 * m, q, n, base)
  return q
}

/-- Ghost argument for `encodeInstanceSpec`. -/
structure EncodeInstanceArg where
  src : ℕ
  dst : ℕ
  N : Network
  rem : ℕ

/-- Specification of `encodeInstance`. -/
def encodeInstanceSpec (w : ℕ) : Spec EncodeInstanceArg where
  pre x args :=
    ⌜args = [x.src, x.dst, (toInstance x.N).limbWidth, 2 ^ (toInstance x.N).limbWidth] ∧
      x.src + x.N.encode.length < 2 ^ w ∧
      (toInstance x.N).encode.length ≤ x.rem ∧
      x.dst + (toInstance x.N).encode.length < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list x.src x.N.encode *
    Assn.free x.dst x.rem *
    $ ((55 * (toInstance x.N).encode.length + 180 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.src, x.dst, (toInstance x.N).limbWidth, 2 ^ (toInstance x.N).limbWidth] ∧
      v = x.dst + (toInstance x.N).encode.length⌝ *
    Assn.list x.src x.N.encode *
    Assn.list x.dst (toInstance x.N).encode *
    Assn.free v (x.rem - (toInstance x.N).encode.length)

theorem encodeInstance_meets {w : ℕ} {p : Program} {f ea es : ℕ}
    (hp : p.procs[f]? = some (encodeInstance ea es))
    (hea : Meets w p ea (encodeArcsSpec w))
    (hes : Meets w p es (encodeSupplySpec w)) :
    Meets w p f (encodeInstanceSpec w) := by
  sep_enter x with hsrc hrem hdst h6
  rcases x with ⟨src, dst, N, rem⟩
  dsimp only at hsrc hrem hdst h6 ⊢
  set k := (toInstance N).limbWidth
  have hk : 1 ≤ k := by have := three_le_toInstance_limbWidth N; omega
  have hlen_in : N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := length_encode N
  have henc_eq : (toInstance N).encode =
      k :: N.nodes :: N.arcs.length ::
        (N.arcs.flatMap (edgeEncode k) ++ N.supply.flatMap (MinCostFlow.encodeInt k)) :=
    toInstance_encode_eq N
  have hlen_out : (toInstance N).encode.length =
      3 + (N.arcs.flatMap (edgeEncode k)).length +
        (N.supply.flatMap (MinCostFlow.encodeInt k)).length := by
    rw [henc_eq]; simp; omega
  have hnodes : N.supply.length = N.nodes := rfl
  sep_apply list_encode_split_enc src N
  sep_apply free_split3 (a := dst) (r := rem) (by omega)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  let a1 : EncodeArcsArg := ⟨src + 2, dst + 3, N.arcs, k, rem - 3⟩
  have ha1_src : src + 2 + 5 * N.arcs.length < 2 ^ w := by omega
  have ha1_rem : (N.arcs.flatMap (edgeEncode k)).length ≤ rem - 3 := by omega
  have ha1_dst : dst + 3 + (N.arcs.flatMap (edgeEncode k)).length < 2 ^ w := by omega
  sep_step from a1
  dsimp only [a1] at *
  let a2 : EncodeSupplyArg :=
    ⟨src + 2 + 5 * N.arcs.length, dst + 3 + (N.arcs.flatMap (edgeEncode k)).length,
     N.supply, k, rem - 3 - (N.arcs.flatMap (edgeEncode k)).length⟩
  have ha2_src : src + 2 + 5 * N.arcs.length + 2 * N.supply.length < 2 ^ w := by omega
  have ha2_rem : (N.supply.flatMap (MinCostFlow.encodeInt k)).length ≤
      rem - 3 - (N.arcs.flatMap (edgeEncode k)).length := by omega
  have ha2_dst : dst + 3 + (N.arcs.flatMap (edgeEncode k)).length +
      (N.supply.flatMap (MinCostFlow.encodeInt k)).length < 2 ^ w := by omega
  sep_step from a2
  dsimp only [a2] at *
  sep_apply (Assn.list_append (dst + 3) (N.arcs.flatMap (edgeEncode k))
    (N.supply.flatMap (MinCostFlow.encodeInt k))).symm
  sep_apply list_cons3 dst k N.nodes N.arcs.length
    (N.arcs.flatMap (edgeEncode k) ++ N.supply.flatMap (MinCostFlow.encodeInt k))
  rw [← henc_eq]
  sep_apply (list_encode_split_enc src N).symm
  sep_run
  dsimp only [a1, a2] at *; omega

/-! ## Module -/

/-- Module containing the instance-encoding procedures. -/
def encodeMod : Module String :=
  ⟨[("writeInt", fun _ => writeInt),
    ("encodeArcs", fun idx => encodeArcs (idx "writeInt")),
    ("encodeSupply", fun idx => encodeSupply (idx "writeInt")),
    ("encodeInstance", fun idx => encodeInstance (idx "encodeArcs") (idx "encodeSupply"))]⟩

theorem encodeMod_noRand : encodeMod.NoRand := by
  wram_no_rand

end Arboricity.Cited
