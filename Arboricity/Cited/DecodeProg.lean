module

public import Arboricity.Cited.Translate
public import WordRAM.Sep.Tactic
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Module
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Decoding the minimum-cost flow answer on the word RAM

This file implements and verifies the final phase of the minimum-cost flow bridge: reading the
base-`2 ^ k` limb-encoded flow values returned by the `MinCostFlow` solver and writing the decoded
natural numbers `(List.finRange m).map f` into memory at address `dst`.

* `decodeVal`: evaluates `Nat.ofDigits base (Nat.digits base val)` from `[sign, d] ++ digits`
  using Horner's method from most significant limb to least significant limb. Every intermediate
  accumulator equals `val / base ^ i ≤ val`, so no intermediate value overflows `2 ^ w`.
* `decodeFlow`: decodes `m` consecutive encoded nonnegative integers starting at `src` into an
  `m`-word array at `dst`, returning `m`.
* `decodeMod`: module bundling the two procedures.

The total cost is linear in the encoded answer length (`≤ 45 * encLen + 50`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Cited

/-! ## Digit reconstruction (Horner's method) -/

/-- The encoded limbs of a nonnegative integer `x` in base `2 ^ k`. -/
def encNat (k x : ℕ) : List ℕ :=
  MinCostFlow.encodeInt k (x : ℤ)

theorem encNat_eq (k x : ℕ) :
    encNat k x = 0 :: (Nat.digits (2 ^ k) x).length :: Nat.digits (2 ^ k) x := by
  simp [encNat, MinCostFlow.encodeInt]

/-- Evaluating the suffix `drop i` of `Nat.digits base val` in base `base ≥ 2` yields
`val / base ^ i`. -/
theorem ofDigits_drop_digits {base val : ℕ} (hb : 2 ≤ base) (i : ℕ) :
    Nat.ofDigits base ((Nat.digits base val).drop i) = val / base ^ i := by
  induction i generalizing val with
  | zero =>
    simp only [List.drop_zero, pow_zero, Nat.div_one]
    exact Nat.ofDigits_digits base val
  | succ i ih =>
    rcases Nat.eq_zero_or_pos val with rfl | hpos
    · simp
    · rw [Nat.digits_def' hb hpos, List.drop_succ_cons, ih, Nat.div_div_eq_div_mul, pow_succ']

/-- One step of Horner's method: `ofDigits base (ds.drop i) = ofDigits base (ds.drop (i + 1)) * base + ds[i]`. -/
theorem ofDigits_drop_succ (base : ℕ) (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    Nat.ofDigits base (ds.drop i) = Nat.ofDigits base (ds.drop (i + 1)) * base + ds[i] := by
  rw [List.drop_eq_getElem_cons hi, Nat.ofDigits_cons]
  ring

private theorem flatMap_take_add_drop_dec {α β : Type*} (f : α → List β) (l : List α) (j : ℕ) :
    ((l.take j).flatMap f).length + ((l.drop j).flatMap f).length = (l.flatMap f).length := by
  rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]

private theorem flatMap_take_succ_dec {α β : Type*} (f : α → List β) (l : List α) {j : ℕ}
    (hj : j < l.length) :
    (l.take (j + 1)).flatMap f = (l.take j).flatMap f ++ f (l[j]'hj) := by
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, List.flatMap_singleton]

private theorem flatMap_drop_eq_dec {α β : Type*} (f : α → List β) (l : List α) {j : ℕ}
    (hj : j < l.length) :
    (l.drop j).flatMap f = f (l[j]'hj) ++ (l.drop (j + 1)).flatMap f := by
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons]

private theorem two_mul_length_le_encNat (k : ℕ) (vals : List ℕ) :
    2 * vals.length ≤ (vals.flatMap (encNat k)).length := by
  induction vals with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encNat_eq]
    omega

/-! ## `decodeVal` -/

/-- Decode a nonnegative integer stored as `[sign, d] ++ Nat.digits base val` at `ptr` using
Horner's method. -/
wram_def decodeVal (ptr, base) {
  d := mem[ptr + 1]
  acc := 0
  i := d
  t := 0
  while i {
    i := i - 1
    t := mem[ptr + (2 + i)]
    acc := acc * base + t
  }
  return acc
}

/-- Ghost argument for `decodeValSpec`. -/
structure DecodeValArg where
  ptr : ℕ
  sign : ℕ
  val : ℕ
  base : ℕ

/-- Specification of `decodeVal`: returns `val` without modifying memory. -/
def decodeValSpec (w : ℕ) : Spec DecodeValArg where
  pre x args :=
    ⌜args = [x.ptr, x.base] ∧ 2 ≤ x.base ∧ x.val < 2 ^ w ∧
      x.ptr + (2 + (Nat.digits x.base x.val).length) ≤ 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list x.ptr (x.sign :: (Nat.digits x.base x.val).length :: Nat.digits x.base x.val) *
    $ ((35 * (Nat.digits x.base x.val).length + 40 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.ptr, x.base] ∧ v = x.val⌝ *
    Assn.list x.ptr (x.sign :: (Nat.digits x.base x.val).length :: Nat.digits x.base x.val)

theorem decodeVal_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some decodeVal) :
    Meets w p f (decodeValSpec w) := by
  sep_enter x with hbase hval hfit h2
  rcases x with ⟨ptr, sign, val, base⟩
  dsimp only at hbase hval hfit h2 ⊢
  set ds := Nat.digits base val
  sep_run
  sep_while (fun q : ℕ × ℕ =>
    ⟨[ptr, base, ds.length, Nat.ofDigits base (ds.drop q.1), q.1, q.2],
     q.1 ≤ ds.length,
     35 * q.1 + 10,
     [Assn.list ptr (sign :: ds.length :: ds)]⟩)
    (fun q => q.1) from (ds.length, 0) with ⟨i, t⟩
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hcond
    have hi' : i - 1 < ds.length := by omega
    have hstep_eq : Nat.ofDigits base (ds.drop (i - 1)) =
        Nat.ofDigits base (ds.drop i) * base + ds[i - 1]'hi' := by
      have h := ofDigits_drop_succ base ds hi'
      have hsub : i - 1 + 1 = i := by omega
      rwa [hsub] at h
    have hbound : Nat.ofDigits base (ds.drop (i - 1)) ≤ val := by
      rw [ofDigits_drop_digits hbase]
      exact Nat.div_le_self val _
    have hmul_lt : Nat.ofDigits base (ds.drop i) * base < 2 ^ w := by omega
    have hadd_lt : Nat.ofDigits base (ds.drop i) * base + ds[i - 1]'hi' < 2 ^ w := by omega
    have hget : (sign :: ds.length :: ds)[2 + (i - 1)]'(by simp; omega) = ds[i - 1]'hi' := by
      have hidx : 2 + (i - 1) = (i - 1) + 1 + 1 := by omega
      simp [hidx]
    sep_step
    sep_step
    · simp only [hget] at ht_1
      subst ht_1
      sep_step
  · have hres : Nat.ofDigits base (ds.drop 0) = val := by
      rw [ofDigits_drop_digits hbase, pow_zero, Nat.div_one]
    rw [hres]
    sep_run

/-! ## `decodeFlow` -/

/-- Decode `m` consecutive base-`base` encoded nonnegative integers from `src` into `dst[0 .. m-1]`,
returning `m`. -/
wram_def decodeFlow (decVal : ℕ) (src, dst, m, base) {
  p := src
  v := 0
  d := 0
  for j in 0 .. m {
    v := decVal(p, base)
    mem[dst + j] := v
    d := mem[p + 1]
    p := p + 2 + d
  }
  return m
}

/-- Ghost argument for `decodeFlowSpec`. -/
structure DecodeFlowArg where
  src : ℕ
  dst : ℕ
  vals : List ℕ
  oldBuf : List ℕ
  k : ℕ

/-- Specification of `decodeFlow`: overwrites `oldBuf` at `dst` with `vals` and returns
`vals.length`. -/
def decodeFlowSpec (w : ℕ) : Spec DecodeFlowArg where
  pre x args :=
    ⌜args = [x.src, x.dst, x.vals.length, 2 ^ x.k] ∧ 1 ≤ x.k ∧
      x.oldBuf.length = x.vals.length ∧ (∀ v ∈ x.vals, v < 2 ^ w) ∧
      x.src + (x.vals.flatMap (encNat x.k)).length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list x.src (x.vals.flatMap (encNat x.k)) *
    Assn.list x.dst x.oldBuf *
    $ ((45 * (x.vals.flatMap (encNat x.k)).length + 50 : ℕ) : ℤ)
  post x args v :=
    ⌜args = [x.src, x.dst, x.vals.length, 2 ^ x.k] ∧ v = x.vals.length⌝ *
    Assn.list x.src (x.vals.flatMap (encNat x.k)) *
    Assn.list x.dst x.vals

theorem decodeFlow_meets {w : ℕ} {p : Program} {f dv : ℕ}
    (hp : p.procs[f]? = some (decodeFlow dv))
    (hdv : Meets w p dv (decodeValSpec w)) :
    Meets w p f (decodeFlowSpec w) := by
  sep_enter x with hk hold hvals hsrc h2
  rcases x with ⟨src, dst, vals, oldBuf, k⟩
  dsimp only at hk hold hvals hsrc h2 ⊢
  have hbase : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2m : 2 * vals.length ≤ (vals.flatMap (encNat k)).length :=
    two_mul_length_le_encNat k vals
  sep_run
  sep_apply (show Assn.list src (vals.flatMap (encNat k)) =
    Assn.list src ((vals.take 0).flatMap (encNat k)) *
      Assn.list (src + ((vals.take 0).flatMap (encNat k)).length)
        ((vals.drop 0).flatMap (encNat k)) by simp)
  sep_for (fun j (vd : ℕ × ℕ) =>
    ⟨[src, dst, vals.length, 2 ^ k,
      src + ((vals.take j).flatMap (encNat k)).length, vd.1, vd.2, j],
     j ≤ vals.length,
     40 * ((vals.drop j).flatMap (encNat k)).length + 5,
     [Assn.list src ((vals.take j).flatMap (encNat k)),
      Assn.list (src + ((vals.take j).flatMap (encNat k)).length)
        ((vals.drop j).flatMap (encNat k)),
      Assn.list dst (vals.take j ++ oldBuf.drop j)]⟩) with ⟨v, d⟩
  · set x := vals[j]'hhi
    set pref := (vals.take j).flatMap (encNat k)
    set suf := (vals.drop (j + 1)).flatMap (encNat k)
    have htake : pref.length + ((vals.drop j).flatMap (encNat k)).length =
        (vals.flatMap (encNat k)).length :=
      flatMap_take_add_drop_dec (encNat k) vals j
    have hdrop_eq : (vals.drop j).flatMap (encNat k) = encNat k x ++ suf :=
      flatMap_drop_eq_dec (encNat k) vals hhi
    have hdrop_len : ((vals.drop j).flatMap (encNat k)).length =
        (encNat k x).length + suf.length := by
      rw [hdrop_eq, List.length_append]
    have hsucc : (vals.take (j + 1)).flatMap (encNat k) = pref ++ encNat k x :=
      flatMap_take_succ_dec (encNat k) vals hhi
    have hsucc_len : ((vals.take (j + 1)).flatMap (encNat k)).length =
        pref.length + (encNat k x).length := by
      rw [hsucc, List.length_append]
    have hlen_x : (encNat k x).length = 2 + (Nat.digits (2 ^ k) x).length := by
      simp [encNat_eq]; omega
    have hx_lt : x < 2 ^ w := hvals x (List.getElem_mem hhi)
    have hsplit : Assn.list (src + pref.length) ((vals.drop j).flatMap (encNat k)) =
        Assn.list (src + pref.length)
          (0 :: (Nat.digits (2 ^ k) x).length :: Nat.digits (2 ^ k) x) *
        Assn.list (src + pref.length + (encNat k x).length) suf := by
      rw [hdrop_eq, Assn.list_append, encNat_eq]
    sep_apply hsplit
    let dvArg : DecodeValArg := ⟨src + pref.length, 0, x, 2 ^ k⟩
    have hdv_fit : src + pref.length + (2 + (Nat.digits (2 ^ k) x).length) ≤ 2 ^ w := by omega
    sep_step from dvArg
    dsimp only [dvArg] at *
    have hbuf_len : (vals.take j ++ oldBuf.drop j).length = vals.length := by
      simp [hold]; omega
    sep_step
    have hset_eq : (vals.take j ++ oldBuf.drop j).set j x =
        vals.take (j + 1) ++ oldBuf.drop (j + 1) :=
      set_take_append_drop (P := vals) (Y := oldBuf) hhi (by omega) rfl
    rw [hset_eq]
    sep_step
    have hd_val : (0 :: (Nat.digits (2 ^ k) x).length :: Nat.digits (2 ^ k) x)[1]'(by simp) =
        (Nat.digits (2 ^ k) x).length := rfl
    simp only [hd_val] at hd_1
    subst hd_1
    have hmerge :
        Assn.list src pref *
          Assn.list (src + pref.length)
            (0 :: (Nat.digits (2 ^ k) x).length :: Nat.digits (2 ^ k) x) =
        Assn.list src ((vals.take (j + 1)).flatMap (encNat k)) := by
      rw [← encNat_eq, ← Assn.list_append, ← hsucc]
    sep_apply hmerge
    sep_run
  · simp only [List.take_length, List.drop_length, List.flatMap_nil, Assn.list_nil]
    rw [List.drop_eq_nil_of_le (show oldBuf.length ≤ vals.length by omega), List.append_nil]
    sep_run
  · simp only [List.drop_zero]
    omega

/-! ## Module -/

/-- Module containing the flow-decoding procedures. -/
def decodeMod : Module String :=
  ⟨[("decodeVal", fun _ => decodeVal),
    ("decodeFlow", fun idx => decodeFlow (idx "decodeVal"))]⟩

theorem decodeMod_noRand : decodeMod.NoRand := by
  wram_no_rand

end Arboricity.Cited
