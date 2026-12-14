module

public import Arboricity.Statement.Multigraph
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
public import WordRAM.Std.ListFacts
import Mathlib.Data.Finset.Card

/-!
# Input and output procedures for Theorems 1 and 2

This file implements the word-RAM procedures that read the encoded inputs of Theorem 2
(`k :: G.encode`) and Theorem 1 (`G.encode`) into the memory layout of Section 6, and write the
encoded outputs of `Multigraph.IsPartitionAnswer` and `Multigraph.IsArboricityAnswer`:

* `readPartitionInput (inp, h)`: unpacks `k :: G.encode` at `inp` into `(h ↦ k) * (h + 1 ↦ G.n) *
  (h + 2 ↦ G.m) * Assn.list (h + 3) (edgeCells G.edges)` from the heap `Assn.free h (2 ^ w - h)`,
  returning the new heap pointer `h + 3 + 2 * G.m` and releasing `inp` as a scratch block of length
  `3 + 2 * G.m`, in `O(1 + G.m)` steps.
* `readArboricityInput (inp, h)`: unpacks `G.encode` at `inp` into `(h ↦ G.n) * (h + 1 ↦ G.m) *
  Assn.list (h + 2) (edgeCells G.edges)`, returning `h + 2 + 2 * G.m` and releasing `inp` as a
  scratch block of length `2 + 2 * G.m`, in `O(1 + G.m)` steps.
* `writePartitionColoring (out, col, m)`: writes `1 :: (List.range G.m).map c` at `out` and returns
  `G.m + 1`, establishing `G.IsPartitionAnswer k`, in `O(1 + G.m)` steps.
* `writePartitionViolating (out, sPtr, sLen)`: writes `0 :: S` at `out` and returns `S.length + 1`,
  establishing `G.IsPartitionAnswer k`, in `O(1 + S.length)` steps.
* `writeArboricityAnswer (out, a, col, m)`: writes `G.arboricity :: (List.range G.m).map c` at `out`
  and returns `G.m + 1`, establishing `G.IsArboricityAnswer`, in `O(1 + G.m)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

/-! ### Encoding and layout lemmas -/

theorem encode_eq (G : Multigraph) :
    G.encode = G.n :: G.m :: edgeCells G.edges :=
  rfl

theorem encode_length (G : Multigraph) :
    G.encode.length = 2 + 2 * G.m := by
  rw [encode_eq, List.length_cons, List.length_cons, length_edgeCells]
  unfold Multigraph.m
  omega

theorem partitionInput_length (k : ℕ) (G : Multigraph) :
    (k :: G.encode).length = 3 + 2 * G.m := by
  rw [List.length_cons, encode_length]
  omega

/-- Any violating set `S` for `k ≥ 1` has at most `G.m` vertices, since
`|S| - 1 ≤ k(|S| - 1) < e_G(S) ≤ G.m`. -/
theorem violating_card_le_m {G : Multigraph} {k : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k) (hV : G.IsViolatingSet k S) : S.card ≤ G.m := by
  have hind : G.inducedEdges S ≤ G.m := List.countP_le_length
  have h1 : S.card - 1 ≤ k * (S.card - 1) := Nat.le_mul_of_pos_left _ hk
  have h2 := hV.2.2
  omega

/-- Any duplicate-free list representing a violating set for `k ≥ 1` has length at most `G.m`. -/
theorem violating_list_length_le_m {G : Multigraph} {k : ℕ} {S : List ℕ}
    (hk : 1 ≤ k) (hnd : S.Nodup) (hV : G.IsViolatingSet k S.toFinset) : S.length ≤ G.m := by
  have hcard : S.toFinset.card = S.length := List.toFinset_card_of_nodup hnd
  have hle := violating_card_le_m hk hV
  omega

/-- A block of `n₁` cells can be shrunk to `n₂ ≤ n₁` cells by discarding the suffix into `gc`. -/
theorem block_shrink {a n₁ n₂ : ℕ} (h : n₂ ≤ n₁) :
    Assn.block a n₁ ≤ Assn.block a n₂ * Assn.gc := by
  rw [show n₁ = n₂ + (n₁ - n₂) by omega, Assn.block_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_block _ _)

theorem block_encode_ge_answer (a : ℕ) (G : Multigraph) :
    Assn.block a (2 + 2 * G.m) ≤ Assn.block a (G.m + 1) * Assn.gc :=
  block_shrink (by omega)

theorem block_partitionInput_ge_coloring (a : ℕ) (G : Multigraph) :
    Assn.block a (3 + 2 * G.m) ≤ Assn.block a (G.m + 1) * Assn.gc :=
  block_shrink (by omega)

theorem block_partitionInput_ge_violating {a : ℕ} {G : Multigraph} {k : ℕ} {S : List ℕ}
    (hk : 1 ≤ k) (hnd : S.Nodup) (hV : G.IsViolatingSet k S.toFinset) :
    Assn.block a (3 + 2 * G.m) ≤ Assn.block a (S.length + 1) * Assn.gc := by
  have hle := violating_list_length_le_m hk hnd hV
  exact block_shrink (by omega)

private theorem split_free_eq {h n w : ℕ} (hle : h + n ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      Assn.list h (List.replicate n 0) * Assn.free (h + n) (2 ^ w - (h + n)) := by
  have hsub : 2 ^ w - h = n + (2 ^ w - (h + n)) := by omega
  rw [hsub, Assn.free_add]

private theorem split_free_hdr3 {h eLen w : ℕ} (hle : h + (3 + eLen) ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * Assn.list (h + 3) (List.replicate eLen 0) *
        Assn.free (h + (3 + eLen)) (2 ^ w - (h + (3 + eLen))) := by
  rw [split_free_eq hle, show 3 + eLen = 1 + (1 + (1 + eLen)) by omega]
  simp only [List.replicate_add, List.replicate_one, Assn.list_append, Assn.list_singleton]
  simp only [List.length_singleton]
  rw [show h + 1 + 1 = h + 2 by omega, show h + 2 + 1 = h + 3 by omega,
    show h + (1 + (1 + (1 + eLen))) = h + (3 + eLen) by omega]
  ac_rfl

private theorem split_free_hdr2 {h eLen w : ℕ} (hle : h + (2 + eLen) ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      (h ↦ 0) * (h + 1 ↦ 0) * Assn.list (h + 2) (List.replicate eLen 0) *
        Assn.free (h + (2 + eLen)) (2 ^ w - (h + (2 + eLen))) := by
  rw [split_free_eq hle, show 2 + eLen = 1 + (1 + eLen) by omega]
  simp only [List.replicate_add, List.replicate_one, Assn.list_append, Assn.list_singleton]
  simp only [List.length_singleton]
  rw [show h + 1 + 1 = h + 2 by omega, show h + (1 + (1 + eLen)) = h + (2 + eLen) by omega]
  ac_rfl

private theorem block_succ_eq_iSup (a n : ℕ) :
    Assn.block a (n + 1) = ⨆ (x : ℕ) (ys : List ℕ), ⌜ys.length = n⌝ * (a ↦ x) * Assn.list (a + 1) ys := by
  rw [Assn.block_succ]
  ext h c
  simp only [Assn.mul_apply, Assn.iSup_apply, Assn.pure_apply, Assn.block]
  constructor
  · rintro ⟨x, h₁, h₂, c₁, c₂, hd, rfl, rfl, hx, ⟨ys, hys⟩⟩
    obtain ⟨hl, hys⟩ := Assn.pure_mul_apply.mp hys
    refine ⟨x, ys, h₁, h₂, c₁, c₂, hd, rfl, rfl, Assn.pure_mul_apply.mpr ⟨hl, hx⟩, hys⟩
  · rintro ⟨x, ys, h₁, h₂, c₁, c₂, hd, rfl, rfl, h1, hys⟩
    obtain ⟨hl, hx⟩ := Assn.pure_mul_apply.mp h1
    exact ⟨x, h₁, h₂, c₁, c₂, hd, rfl, rfl, hx, ⟨ys, Assn.pure_mul_apply.mpr ⟨hl, hys⟩⟩⟩

private theorem list_input3_le_block (inp k n m : ℕ) (es : List ℕ) (hlen : es.length = 2 * m) :
    (inp ↦ k) * (inp + 1 ↦ n) * (inp + 2 ↦ m) * Assn.list (inp + 3) es ≤
      Assn.block inp (3 + 2 * m) := by
  have heq : (inp ↦ k) * (inp + 1 ↦ n) * (inp + 2 ↦ m) * Assn.list (inp + 3) es =
      Assn.list inp (k :: n :: m :: es) := by
    simp only [Assn.list_cons]
    rw [show inp + 1 + 1 = inp + 2 by omega, show inp + 2 + 1 = inp + 3 by omega]
    ac_rfl
  rw [heq]
  exact Assn.list_le_block (by simp [hlen]; omega)

private theorem list_input2_le_block (inp n m : ℕ) (es : List ℕ) (hlen : es.length = 2 * m) :
    (inp ↦ n) * (inp + 1 ↦ m) * Assn.list (inp + 2) es ≤
      Assn.block inp (2 + 2 * m) := by
  have heq : (inp ↦ n) * (inp + 1 ↦ m) * Assn.list (inp + 2) es =
      Assn.list inp (n :: m :: es) := by
    simp only [Assn.list_cons]
    rw [show inp + 1 + 1 = inp + 2 by omega]
    ac_rfl
  rw [heq]
  exact Assn.list_le_block (by simp [hlen]; omega)

/-! ### Reading inputs -/

/-- Read `k :: G.encode` from `inp` into the heap at `h`, returning the new heap pointer
`h + 3 + 2 * m`. Stores `k`, `n`, `m` at `h`, `h + 1`, `h + 2` and `edgeCells G.edges` at
`h + 3`. -/
wram_def readPartitionInput (inp, h) {
  k := mem[inp]
  n := mem[inp + 1]
  m := mem[inp + 2]
  mem[h] := k
  mem[h + 1] := n
  mem[h + 2] := m
  eLen := m + m
  src := inp + 3
  dst := h + 3
  for i in 0 .. eLen {
    mem[dst + i] := mem[src + i]
  }
  return dst + eLen
}

/-- Specification of `readPartitionInput`: unpacks `k :: G.encode` into the graph layout at `h`
and releases `[inp, inp + 3 + 2 * G.m)` as a scratch block. -/
def readPartitionInputSpec (w : ℕ) : Spec (ℕ × Multigraph) where
  pre := fun (k, G) args => ⨆ (inp : ℕ) (h : ℕ),
    ⌜args = [inp, h] ∧ inp + 3 < 2 ^ w ∧ h + (3 + 2 * G.m) < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list inp (k :: G.encode) * Assn.free h (2 ^ w - h)
  post := fun (k, G) args v => ⨆ (inp : ℕ) (h : ℕ),
    ⌜args = [inp, h] ∧ v = h + (3 + 2 * G.m)⌝ *
      Assn.block inp (3 + 2 * G.m) *
      (h ↦ k) * (h + 1 ↦ G.n) * (h + 2 ↦ G.m) *
      Assn.list (h + 3) (edgeCells G.edges) *
      Assn.free (h + (3 + 2 * G.m)) (2 ^ w - (h + (3 + 2 * G.m)))

theorem readPartitionInput_noRand : readPartitionInput.NoRand := by
  simp [readPartitionInput, forRange, forUp, Stmt.NoRand]

theorem readPartitionInput_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readPartitionInput) :
    Meets w p f ((readPartitionInputSpec w).withCost fun x _ => 34 * x.2.m + 75) := by
  sep_enter ⟨k, G⟩ with hinp hh h3
  have heLen : (edgeCells G.edges).length = 2 * G.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  have hinp_eq : Assn.list inp (k :: G.encode) =
      (inp ↦ k) * (inp + 1 ↦ G.n) * (inp + 2 ↦ G.m) *
        Assn.list (inp + 3) (edgeCells G.edges) := by
    rw [encode_eq]
    simp only [Assn.list_cons]
    rw [show inp + 1 + 1 = inp + 2 by omega, show inp + 2 + 1 = inp + 3 by omega]
    ac_rfl
  sep_apply hinp_eq
  sep_apply split_free_hdr3 (h := h) (eLen := 2 * G.m) (w := w) (by omega)
  sep_run
  sep_for fun i =>
    ⟨[inp, h, k, G.n, G.m, G.m + G.m, inp + 3, h + 3, i], i ≤ 2 * G.m,
      8 * (2 * G.m - i) + 6,
      [inp ↦ k, inp + 1 ↦ G.n, inp + 2 ↦ G.m,
       Assn.list (inp + 3) (edgeCells G.edges),
       h ↦ k, h + 1 ↦ G.n, h + 2 ↦ G.m,
       Assn.list (h + 3) ((edgeCells G.edges).take i ++ (List.replicate (2 * G.m) 0).drop i),
       Assn.free (h + (3 + 2 * G.m)) (2 ^ w - (h + (3 + 2 * G.m)))]⟩
  · sep_run
    exact set_take_append_drop (by omega) (by simp; omega) rfl
  · sep_apply list_input3_le_block inp k G.n G.m (edgeCells G.edges) heLen
    sep_run
    rw [List.drop_of_length_le (by simp; omega), List.append_nil,
      List.take_of_length_le (by omega)]

/-- Read `G.encode` from `inp` into the heap at `h`, returning the new heap pointer
`h + 2 + 2 * m`. Stores `n`, `m` at `h`, `h + 1` and `edgeCells G.edges` at `h + 2`. -/
wram_def readArboricityInput (inp, h) {
  n := mem[inp]
  m := mem[inp + 1]
  mem[h] := n
  mem[h + 1] := m
  eLen := m + m
  src := inp + 2
  dst := h + 2
  for i in 0 .. eLen {
    mem[dst + i] := mem[src + i]
  }
  return dst + eLen
}

/-- Specification of `readArboricityInput`: unpacks `G.encode` into the graph layout at `h`
and releases `[inp, inp + 2 + 2 * G.m)` as a scratch block. -/
def readArboricityInputSpec (w : ℕ) : Spec Multigraph where
  pre := fun G args => ⨆ (inp : ℕ) (h : ℕ),
    ⌜args = [inp, h] ∧ inp + 2 < 2 ^ w ∧ h + (2 + 2 * G.m) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list inp G.encode * Assn.free h (2 ^ w - h)
  post := fun G args v => ⨆ (inp : ℕ) (h : ℕ),
    ⌜args = [inp, h] ∧ v = h + (2 + 2 * G.m)⌝ *
      Assn.block inp (2 + 2 * G.m) *
      (h ↦ G.n) * (h + 1 ↦ G.m) *
      Assn.list (h + 2) (edgeCells G.edges) *
      Assn.free (h + (2 + 2 * G.m)) (2 ^ w - (h + (2 + 2 * G.m)))

theorem readArboricityInput_noRand : readArboricityInput.NoRand := by
  simp [readArboricityInput, forRange, forUp, Stmt.NoRand]

theorem readArboricityInput_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readArboricityInput) :
    Meets w p f ((readArboricityInputSpec w).withCost fun G _ => 34 * G.m + 65) := by
  sep_enter G with hinp hh h2
  have heLen : (edgeCells G.edges).length = 2 * G.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  have hinp_eq : Assn.list inp G.encode =
      (inp ↦ G.n) * (inp + 1 ↦ G.m) * Assn.list (inp + 2) (edgeCells G.edges) := by
    rw [encode_eq]
    simp only [Assn.list_cons]
    rw [show inp + 1 + 1 = inp + 2 by omega]
    ac_rfl
  sep_apply hinp_eq
  sep_apply split_free_hdr2 (h := h) (eLen := 2 * G.m) (w := w) (by omega)
  sep_run
  sep_for fun i =>
    ⟨[inp, h, G.n, G.m, G.m + G.m, inp + 2, h + 2, i], i ≤ 2 * G.m,
      8 * (2 * G.m - i) + 6,
      [inp ↦ G.n, inp + 1 ↦ G.m,
       Assn.list (inp + 2) (edgeCells G.edges),
       h ↦ G.n, h + 1 ↦ G.m,
       Assn.list (h + 2) ((edgeCells G.edges).take i ++ (List.replicate (2 * G.m) 0).drop i),
       Assn.free (h + (2 + 2 * G.m)) (2 ^ w - (h + (2 + 2 * G.m)))]⟩
  · sep_run
    exact set_take_append_drop (by omega) (by simp; omega) rfl
  · sep_apply list_input2_le_block inp G.n G.m (edgeCells G.edges) heLen
    sep_run
    rw [List.drop_of_length_le (by simp; omega), List.append_nil,
      List.take_of_length_le (by omega)]

/-! ### Writing outputs -/

/-- Write a tag word at `out`, followed by `len` words copied from `src`, and return `len + 1`. -/
wram_def writeTagged (out, tag, src, len) {
  mem[out] := tag
  dst := out + 1
  for i in 0 .. len {
    mem[dst + i] := mem[src + i]
  }
  return len + 1
}

/-- Specification of `writeTagged`: writes `tag :: xs` at `out` and returns `xs.length + 1`. -/
def writeTaggedSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (tag, xs) args => ⨆ (out : ℕ) (src : ℕ),
    ⌜args = [out, tag, src, xs.length] ∧ out + 1 < 2 ^ w ∧ xs.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.block out (xs.length + 1) * Assn.list src xs
  post := fun (tag, xs) args v => ⨆ (out : ℕ) (src : ℕ),
    ⌜args = [out, tag, src, xs.length] ∧ v = xs.length + 1⌝ *
      Assn.list out (tag :: xs) * Assn.list src xs

theorem writeTagged_noRand : writeTagged.NoRand := by
  simp [writeTagged, forRange, forUp, Stmt.NoRand]

theorem writeTagged_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeTagged) :
    Meets w p f ((writeTaggedSpec w).withCost fun x _ => 17 * x.2.length + 30) := by
  sep_enter ⟨tag, xs⟩ with hout hlen h1
  sep_apply block_succ_eq_iSup out xs.length
  sep_run
  sep_for fun i =>
    ⟨[out, tag, src, xs.length, out + 1, i], i ≤ xs.length, 8 * (xs.length - i) + 4,
      [out ↦ tag, Assn.list (out + 1) (xs.take i ++ ys.drop i), Assn.list src xs]⟩
  · sep_run
    exact set_take_append_drop hhi (by omega) rfl
  · sep_run
    rw [List.take_length, List.drop_of_length_le (by omega), List.append_nil, Assn.list_cons]
    sep_entail

/-- Write a complete coloring answer `1 :: (List.range G.m).map c` at `out` and return `m + 1`. -/
wram_def writePartitionColoring (out, col, m) {
  mem[out] := 1
  dst := out + 1
  for i in 0 .. m {
    mem[dst + i] := mem[col + i]
  }
  return m + 1
}

/-- Specification of `writePartitionColoring`: produces an output satisfying
`G.IsPartitionAnswer k`. -/
def writePartitionColoringSpec (w : ℕ) : Spec (Multigraph × ℕ × (ℕ → ℕ)) where
  pre := fun (G, k, c) args => ⨆ (out : ℕ) (col : ℕ),
    ⌜args = [out, col, G.m] ∧ G.IsColoring k c ∧
      out + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.block out (G.m + 1) * Assn.list col ((List.range G.m).map c)
  post := fun (G, k, c) args v => ⨆ (out : ℕ) (col : ℕ),
    ⌜args = [out, col, G.m] ∧ v = G.m + 1 ∧
      G.IsPartitionAnswer k (1 :: (List.range G.m).map c)⌝ *
      Assn.list out (1 :: (List.range G.m).map c) * Assn.list col ((List.range G.m).map c)

theorem writePartitionColoring_noRand : writePartitionColoring.NoRand := by
  simp [writePartitionColoring, forRange, forUp, Stmt.NoRand]

theorem writePartitionColoring_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writePartitionColoring) :
    Meets w p f ((writePartitionColoringSpec w).withCost fun x _ => 17 * x.1.m + 30) := by
  sep_enter ⟨G, k, c⟩ with hcol hout hm h1
  have hans : G.IsPartitionAnswer k (1 :: (List.range G.m).map c) :=
    Or.inl ⟨c, hcol, rfl⟩
  set cs := (List.range G.m).map c
  have hcs : cs.length = G.m := by simp [cs]
  sep_apply block_succ_eq_iSup out G.m
  sep_run
  sep_for fun i =>
    ⟨[out, col, G.m, out + 1, i], i ≤ G.m, 8 * (G.m - i) + 4,
      [out ↦ 1, Assn.list (out + 1) (cs.take i ++ ys.drop i), Assn.list col cs]⟩
  · sep_run
    exact set_take_append_drop (by omega) (by omega) rfl
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil,
      Assn.list_cons]
    sep_entail

/-- Write a violating-set answer `0 :: S` at `out` and return `sLen + 1`. -/
wram_def writePartitionViolating (out, sPtr, sLen) {
  mem[out] := 0
  dst := out + 1
  for i in 0 .. sLen {
    mem[dst + i] := mem[sPtr + i]
  }
  return sLen + 1
}

/-- Specification of `writePartitionViolating`: produces an output satisfying
`G.IsPartitionAnswer k`. -/
def writePartitionViolatingSpec (w : ℕ) : Spec (Multigraph × ℕ × List ℕ) where
  pre := fun (G, k, S) args => ⨆ (out : ℕ) (sPtr : ℕ),
    ⌜args = [out, sPtr, S.length] ∧ S.Nodup ∧ G.IsViolatingSet k S.toFinset ∧
      out + 1 < 2 ^ w ∧ S.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.block out (S.length + 1) * Assn.list sPtr S
  post := fun (G, k, S) args v => ⨆ (out : ℕ) (sPtr : ℕ),
    ⌜args = [out, sPtr, S.length] ∧ v = S.length + 1 ∧
      G.IsPartitionAnswer k (0 :: S)⌝ *
      Assn.list out (0 :: S) * Assn.list sPtr S

theorem writePartitionViolating_noRand : writePartitionViolating.NoRand := by
  simp [writePartitionViolating, forRange, forUp, Stmt.NoRand]

theorem writePartitionViolating_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writePartitionViolating) :
    Meets w p f ((writePartitionViolatingSpec w).withCost fun x _ => 17 * x.2.2.length + 30) := by
  sep_enter ⟨G, k, S⟩ with hnd hV hout hS h1
  have hans : G.IsPartitionAnswer k (0 :: S) := Or.inr ⟨S, hnd, hV, rfl⟩
  sep_apply block_succ_eq_iSup out S.length
  sep_run
  sep_for fun i =>
    ⟨[out, sPtr, S.length, out + 1, i], i ≤ S.length, 8 * (S.length - i) + 4,
      [out ↦ 0, Assn.list (out + 1) (S.take i ++ ys.drop i), Assn.list sPtr S]⟩
  · sep_run
    exact set_take_append_drop hhi (by omega) rfl
  · sep_run
    rw [List.take_length, List.drop_of_length_le (by omega), List.append_nil, Assn.list_cons]
    sep_entail

/-- Write an arboricity answer `a :: (List.range G.m).map c` at `out` and return `m + 1`. -/
wram_def writeArboricityAnswer (out, a, col, m) {
  mem[out] := a
  dst := out + 1
  for i in 0 .. m {
    mem[dst + i] := mem[col + i]
  }
  return m + 1
}

/-- Specification of `writeArboricityAnswer`: produces an output satisfying
`G.IsArboricityAnswer`. -/
def writeArboricityAnswerSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ)) where
  pre := fun (G, c) args => ⨆ (out : ℕ) (col : ℕ),
    ⌜args = [out, G.arboricity, col, G.m] ∧ G.IsColoring G.arboricity c ∧
      out + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.block out (G.m + 1) * Assn.list col ((List.range G.m).map c)
  post := fun (G, c) args v => ⨆ (out : ℕ) (col : ℕ),
    ⌜args = [out, G.arboricity, col, G.m] ∧ v = G.m + 1 ∧
      G.IsArboricityAnswer (G.arboricity :: (List.range G.m).map c)⌝ *
      Assn.list out (G.arboricity :: (List.range G.m).map c) * Assn.list col ((List.range G.m).map c)

theorem writeArboricityAnswer_noRand : writeArboricityAnswer.NoRand := by
  simp [writeArboricityAnswer, forRange, forUp, Stmt.NoRand]

theorem writeArboricityAnswer_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeArboricityAnswer) :
    Meets w p f ((writeArboricityAnswerSpec w).withCost fun x _ => 17 * x.1.m + 30) := by
  sep_enter ⟨G, c⟩ with hcol hout hm h1
  have hans : G.IsArboricityAnswer (G.arboricity :: (List.range G.m).map c) :=
    ⟨c, hcol, rfl⟩
  set cs := (List.range G.m).map c
  have hcs : cs.length = G.m := by simp [cs]
  sep_apply block_succ_eq_iSup out G.m
  sep_run
  sep_for fun i =>
    ⟨[out, G.arboricity, col, G.m, out + 1, i], i ≤ G.m, 8 * (G.m - i) + 4,
      [out ↦ G.arboricity, Assn.list (out + 1) (cs.take i ++ ys.drop i), Assn.list col cs]⟩
  · sep_run
    exact set_take_append_drop (by omega) (by omega) rfl
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil,
      Assn.list_cons]
    sep_entail

/-! ### Module -/

/-- Module containing the input/output procedures for Theorems 1 and 2. -/
def ioMod : Module String := ⟨[
  ("readPartitionInput", fun _ => readPartitionInput),
  ("readArboricityInput", fun _ => readArboricityInput),
  ("writeTagged", fun _ => writeTagged),
  ("writePartitionColoring", fun _ => writePartitionColoring),
  ("writePartitionViolating", fun _ => writePartitionViolating),
  ("writeArboricityAnswer", fun _ => writeArboricityAnswer)
]⟩

theorem ioMod_noRand : ioMod.NoRand := by
  unfold ioMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ => readPartitionInput_noRand
  · exact fun _ => readArboricityInput_noRand
  · exact fun _ => writeTagged_noRand
  · exact fun _ => writePartitionColoring_noRand
  · exact fun _ => writePartitionViolating_noRand
  · exact fun _ => writeArboricityAnswer_noRand

end Arboricity.Full
