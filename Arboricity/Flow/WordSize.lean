module

public import Arboricity.Statement.Flow
public import Arboricity.Statement.Multigraph
public import WordRAM.Link
import WordRAM.Entry
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Word-size and memory bounds for flow networks

This file bounds the encoding size, largest word, and word size of a flow network `N` satisfying
the hypotheses of Lemma 2.5 (`N.IsFlowNetwork`, `1 ≤ N.arcs.length`, `N.maxAbs ≤ (a + 1) ^ 2`
where `a = N.arcs.length`), and gives explicit polynomial memory bounds and host word-size
constants for callers of `solveNet`:

* `nodes_le_two_mul_arcs`: `N.nodes ≤ 2 * N.arcs.length` (no isolated nodes).
* `encode_length`, `encode_length_le`, `encode_length_le_mul`:
  `|N.encode| = 2 + 5a + 2s ≤ 9a + 2 ≤ 11a`.
* `encode_foldr_max_le`: every word of `N.encode` is at most `(a + 1) ^ 2`.
* `wordSize_encode_le`, `two_pow_wordSize_encode_le`:
  `wordSize c' N.encode ≤ c' * (2 * log₂(a + 1) + 6) ≤ 8 * c' * a` and
  `2 ^ wordSize c' N.encode ≤ (32 * (a + 1) ^ 2) ^ c'`.
* `netMemBound c' a`: explicit polynomial `2 * (32 * (a + 1) ^ 2) ^ c' + 2` bounding
  `2 ^ (wordSize c' N.encode + 1) + 2` (and hence the memory footprint of one `solveNet` call).
* `runnerScale_cost_le`:
  `runnerScale Q * (T N + |N.encode| + wordSize c' N.encode + 1) ≤ runnerDebtFactor Q c' * (T N + a)`.
* `flowWordConst A d B e c'` and `memory_lt_two_pow_wordSize` /
  `memory_lt_two_pow_wordSize_partition` / `memory_lt_two_pow_wordSize_multigraph`:
  for any fixed polynomial number `p(n, m) ≤ A * (n + m + 2) ^ d` of `solveNet` calls on networks
  with at most `12m` arcs plus `q(n, m) ≤ B * (n + m + 2) ^ e` extra words of memory,
  `2 ^ wordSize (flowWordConst A d B e c') input` covers the entire run.
-/

@[expose] public section

namespace Arboricity.Flow

open WordRAM

/-! ### Helper lemmas on `foldr max 0` and `flatMap` -/

private theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact le_max_left _ _
    · exact le_trans (ih hys) (le_max_right _ _)

private theorem foldr_max_le_of_forall {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => exact Nat.zero_le M
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact max_le (h y List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem y hz))

private theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    ring

/-! ### Encoding size and largest word of a flow network -/

/-- A flow network has no isolated nodes, so it has at most `2 * N.arcs.length` nodes. -/
theorem nodes_le_two_mul_arcs {N : Network} (hN : N.IsFlowNetwork) :
    N.nodes ≤ 2 * N.arcs.length := by
  classical
  let ends : List ℕ := N.arcs.flatMap fun a => [a.tail, a.head]
  have hsub : Finset.range N.nodes ⊆ ends.toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨a, ha, hinc⟩ := hN.2 v hv
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨a, ha, ?_⟩
    rcases hinc with rfl | rfl <;> simp
  have hcard : N.nodes ≤ ends.toFinset.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hlen : ends.length = 2 * N.arcs.length :=
    flatMap_const_length N.arcs (fun a => [a.tail, a.head]) 2 (fun _ _ => rfl)
  exact le_trans hcard (le_trans (List.toFinset_card_le ends) (le_of_eq hlen))

/-- Exact length of `N.encode`: `2 + 5 * a + 2 * s`. -/
theorem encode_length (N : Network) :
    N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := by
  unfold Network.encode Network.nodes
  simp only [List.length_cons, List.length_append]
  have h1 : (N.arcs.flatMap fun a => a.tail :: a.head :: a.capacity :: Network.encodeInt a.cost).length =
      5 * N.arcs.length :=
    flatMap_const_length N.arcs _ 5 (fun _ _ => rfl)
  have h2 : (N.supply.flatMap Network.encodeInt).length = 2 * N.supply.length :=
    flatMap_const_length N.supply _ 2 (fun _ _ => rfl)
  rw [h1, h2]
  omega

/-- Upper bound `|N.encode| ≤ 9 * a + 2` for a flow network with `a` arcs. -/
theorem encode_length_le {N : Network} (hN : N.IsFlowNetwork) :
    N.encode.length ≤ 9 * N.arcs.length + 2 := by
  have hn := nodes_le_two_mul_arcs hN
  rw [encode_length]
  omega

/-- Linear upper bound `|N.encode| ≤ 11 * a` when `1 ≤ a`. -/
theorem encode_length_le_mul {N : Network} (hN : N.IsFlowNetwork)
    (ha : 1 ≤ N.arcs.length) : N.encode.length ≤ 11 * N.arcs.length := by
  have h := encode_length_le hN
  omega

/-- Every word in `N.encode` is at most `(N.arcs.length + 1) ^ 2`. -/
theorem encode_mem_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    ∀ x ∈ N.encode, x ≤ (N.arcs.length + 1) ^ 2 := by
  have hnodes : N.nodes ≤ 2 * N.arcs.length := nodes_le_two_mul_arcs hN
  have h2a : 2 * N.arcs.length ≤ (N.arcs.length + 1) ^ 2 := by
    have : (N.arcs.length + 1) ^ 2 = N.arcs.length ^ 2 + 2 * N.arcs.length + 1 := by ring
    omega
  have h1 : 1 ≤ (N.arcs.length + 1) ^ 2 := by
    have : (N.arcs.length + 1) ^ 2 = N.arcs.length ^ 2 + 2 * N.arcs.length + 1 := by ring
    omega
  intro x hx
  unfold Network.encode at hx
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | ⟨arc, harc, hmem⟩ | ⟨s, hs, hmem⟩
  · omega
  · omega
  · have harc_le : max arc.capacity arc.cost.natAbs ≤ N.maxAbs := by
      apply le_foldr_max_of_mem
      exact List.mem_append_left _ (List.mem_map.mpr ⟨arc, harc, rfl⟩)
    have hends := hN.1 arc harc
    simp only [Network.encodeInt, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · have : arc.capacity ≤ max arc.capacity arc.cost.natAbs := le_max_left _ _
      omega
    · split_ifs <;> omega
    · have : arc.cost.natAbs ≤ max arc.capacity arc.cost.natAbs := le_max_right _ _
      omega
  · have hs_le : s.natAbs ≤ N.maxAbs := by
      apply le_foldr_max_of_mem
      exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    simp only [Network.encodeInt, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · split_ifs <;> omega
    · omega

/-- The largest word of `N.encode` is at most `(N.arcs.length + 1) ^ 2`. -/
theorem encode_foldr_max_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    N.encode.foldr max 0 ≤ (N.arcs.length + 1) ^ 2 :=
  foldr_max_le_of_forall (encode_mem_le hN habs)

/-- Bound on `|N.encode| + max(N.encode) + 2`: at most `16 * (a + 1) ^ 2`. -/
theorem encode_size_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    N.encode.length + N.encode.foldr max 0 + 2 ≤ 16 * (N.arcs.length + 1) ^ 2 := by
  have hlen := encode_length_le hN
  have hmax := encode_foldr_max_le hN habs
  have hexp : (N.arcs.length + 1) ^ 2 = N.arcs.length ^ 2 + 2 * N.arcs.length + 1 := by ring
  omega

/-! ### Word size and `2 ^ wordSize` bounds -/

/-- Logarithmic upper bound on `wordSize c' N.encode`. -/
theorem wordSize_encode_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) (c' : ℕ) :
    wordSize c' N.encode ≤ c' * (2 * Nat.log 2 (N.arcs.length + 1) + 6) := by
  unfold wordSize
  apply Nat.mul_le_mul_left
  set B := N.encode.length + N.encode.foldr max 0 + 2
  set L := Nat.log 2 (N.arcs.length + 1)
  have hB : B ≤ 16 * (N.arcs.length + 1) ^ 2 := encode_size_le hN habs
  have hlt1 : N.arcs.length + 1 < 2 ^ (L + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (N.arcs.length + 1)
  have hsq : (N.arcs.length + 1) ^ 2 < 2 ^ (2 * L + 2) := by
    calc (N.arcs.length + 1) ^ 2
        < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hlt1 (by decide)
      _ = 2 ^ ((L + 1) * 2) := (pow_mul 2 (L + 1) 2).symm
      _ = 2 ^ (2 * L + 2) := by ring_nf
  have hB_lt : B < 2 ^ (2 * L + 6) := by
    calc B ≤ 16 * (N.arcs.length + 1) ^ 2 := hB
      _ < 16 * 2 ^ (2 * L + 2) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 2 ^ 4 * 2 ^ (2 * L + 2) := rfl
      _ = 2 ^ (4 + (2 * L + 2)) := (pow_add 2 4 (2 * L + 2)).symm
      _ = 2 ^ (2 * L + 6) := by ring_nf
  have hlog : Nat.log 2 B < 2 * L + 6 := Nat.log_lt_of_lt_pow (by omega) hB_lt
  omega

/-- Linear upper bound `wordSize c' N.encode ≤ 8 * c' * a` when `1 ≤ a`. -/
theorem wordSize_encode_le_mul {N : Network} (hN : N.IsFlowNetwork)
    (ha : 1 ≤ N.arcs.length) (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) (c' : ℕ) :
    wordSize c' N.encode ≤ 8 * c' * N.arcs.length := by
  have h1 := wordSize_encode_le hN habs c'
  have hlog_le : Nat.log 2 (N.arcs.length + 1) ≤ N.arcs.length := by
    have hlt : N.arcs.length + 1 < 2 ^ (N.arcs.length + 1) := Nat.lt_two_pow_self
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have h2 : 2 * Nat.log 2 (N.arcs.length + 1) + 6 ≤ 8 * N.arcs.length := by omega
  calc wordSize c' N.encode
      ≤ c' * (2 * Nat.log 2 (N.arcs.length + 1) + 6) := h1
    _ ≤ c' * (8 * N.arcs.length) := Nat.mul_le_mul_left c' h2
    _ = 8 * c' * N.arcs.length := by ring

/-- Explicit polynomial bound on `2 ^ wordSize c' N.encode` of degree `2 * c'` in `a + 1`. -/
theorem two_pow_wordSize_encode_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) (c' : ℕ) :
    2 ^ wordSize c' N.encode ≤ (32 * (N.arcs.length + 1) ^ 2) ^ c' := by
  unfold wordSize
  set B := N.encode.length + N.encode.foldr max 0 + 2
  have hB : B ≤ 16 * (N.arcs.length + 1) ^ 2 := encode_size_le hN habs
  have hpow : 2 ^ (Nat.log 2 B + 1) ≤ 32 * (N.arcs.length + 1) ^ 2 := by
    have hlog : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
    rw [pow_succ']
    omega
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hpow c'

/-! ### Per-call memory bound and `runnerScale` cost bound -/

/-- Explicit polynomial bound (of degree `2 * c'` in `a + 1`) on the memory required for one flow
call on a network with at most `a` arcs. -/
def netMemBound (c' a : ℕ) : ℕ :=
  2 * (32 * (a + 1) ^ 2) ^ c' + 2

theorem netMemBound_mono {c' a₁ a₂ : ℕ} (h : a₁ ≤ a₂) :
    netMemBound c' a₁ ≤ netMemBound c' a₂ := by
  unfold netMemBound
  have h1 : (a₁ + 1) ^ 2 ≤ (a₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (32 * (a₁ + 1) ^ 2) ^ c' ≤ (32 * (a₂ + 1) ^ 2) ^ c' :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 h1) c'
  omega

/-- `netMemBound c' a` covers `2 ^ (wordSize c' N.encode + 1) + 2` for every valid network with
at most `a` arcs. -/
theorem two_pow_wordSize_encode_succ_add_two_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) {a : ℕ} (ha : N.arcs.length ≤ a) (c' : ℕ) :
    2 ^ (wordSize c' N.encode + 1) + 2 ≤ netMemBound c' a := by
  have h1 := two_pow_wordSize_encode_le hN habs c'
  have h2 : netMemBound c' N.arcs.length ≤ netMemBound c' a := netMemBound_mono ha
  unfold netMemBound at h2 ⊢
  rw [pow_succ']
  omega

/-- `netMemBound c' a` covers `2 ^ wordSize c' N.encode + 2`. -/
theorem two_pow_wordSize_encode_add_two_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) {a : ℕ} (ha : N.arcs.length ≤ a) (c' : ℕ) :
    2 ^ wordSize c' N.encode + 2 ≤ netMemBound c' a := by
  have h := two_pow_wordSize_encode_succ_add_two_le hN habs ha c'
  rw [pow_succ'] at h
  omega

/-- `netMemBound c' a` covers `1 + 2 ^ wordSize c' N.encode` (the heap-pointer increment of one
`solveNet` call). -/
theorem one_add_two_pow_wordSize_encode_le {N : Network} (hN : N.IsFlowNetwork)
    (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) {a : ℕ} (ha : N.arcs.length ≤ a) (c' : ℕ) :
    1 + 2 ^ wordSize c' N.encode ≤ netMemBound c' a := by
  have h := two_pow_wordSize_encode_add_two_le hN habs ha c'
  omega

/-- The constant factor `D` for `WordRAM.runner Q c' b`, depending only on `Q` and `c'`. -/
def runnerDebtFactor (Q : Program) (c' : ℕ) : ℕ :=
  runnerScale Q * (12 + 8 * c')

/-- Cost bound for `WordRAM.runner Q c' b` on a valid network with `a ≥ 1` arcs:
`runnerScale Q * (T N + |N.encode| + wordSize c' N.encode + 1) ≤ D * (T N + a)`. -/
theorem runnerScale_cost_le (Q : Program) (c' : ℕ) (T : Network → ℕ) {N : Network}
    (hN : N.IsFlowNetwork) (ha : 1 ≤ N.arcs.length) (habs : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    runnerScale Q * (T N + N.encode.length + wordSize c' N.encode + 1) ≤
      runnerDebtFactor Q c' * (T N + N.arcs.length) := by
  have hlen := encode_length_le_mul hN ha
  have hw := wordSize_encode_le_mul hN ha habs c'
  unfold runnerDebtFactor
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h1 : T N + N.encode.length + wordSize c' N.encode + 1 ≤
      T N + (12 + 8 * c') * N.arcs.length := by
    have : (12 + 8 * c') * N.arcs.length = 12 * N.arcs.length + 8 * c' * N.arcs.length := by ring
    omega
  have h2 : T N ≤ (12 + 8 * c') * T N := Nat.le_mul_of_pos_left (T N) (by omega)
  have h3 : (12 + 8 * c') * (T N + N.arcs.length) =
      (12 + 8 * c') * T N + (12 + 8 * c') * N.arcs.length := by ring
  omega

/-! ### Host word-size constant covering polynomially many calls and extra memory -/

/-- Host word-size constant `c(c')` covering up to `A * S ^ d` calls of `solveNet` on networks
with at most `12 * m` arcs (for `m ≤ S`), plus `B * S ^ e` extra words of memory, where
`S = input.length + input.foldr max 0 + 2`. -/
def flowWordConst (A d B e c' : ℕ) : ℕ :=
  15 * c' + max d e + Nat.log 2 (A + B + 1) + 3

theorem one_le_flowWordConst (A d B e c' : ℕ) : 1 ≤ flowWordConst A d B e c' := by
  unfold flowWordConst; omega

/-- For `m ≤ S` and `2 ≤ S`, `netMemBound c' (12 * m) ≤ S ^ (15 * c' + 2)`. -/
theorem netMemBound_twelve_le {c' m S : ℕ} (hm : m ≤ S) (hS : 2 ≤ S) :
    netMemBound c' (12 * m) ≤ S ^ (15 * c' + 2) := by
  unfold netMemBound
  have h13 : 12 * m + 1 ≤ 13 * S := by omega
  have hsq : 32 * (12 * m + 1) ^ 2 ≤ S ^ 15 := by
    have hpow13 : 5408 ≤ S ^ 13 :=
      le_trans (by decide : 5408 ≤ 2 ^ 13) (Nat.pow_le_pow_left hS 13)
    calc 32 * (12 * m + 1) ^ 2
        ≤ 32 * (13 * S) ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h13 2)
      _ = 5408 * S ^ 2 := by ring
      _ ≤ S ^ 13 * S ^ 2 := Nat.mul_le_mul_right (S ^ 2) hpow13
      _ = S ^ 15 := by rw [← pow_add]
  have hc : (32 * (12 * m + 1) ^ 2) ^ c' ≤ S ^ (15 * c') := by
    calc (32 * (12 * m + 1) ^ 2) ^ c'
        ≤ (S ^ 15) ^ c' := Nat.pow_le_pow_left hsq c'
      _ = S ^ (15 * c') := (pow_mul S 15 c').symm
  have hpos : 1 ≤ S ^ (15 * c') := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ S ^ 2 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hS 2)
  calc 2 * (32 * (12 * m + 1) ^ 2) ^ c' + 2
      ≤ 2 * S ^ (15 * c') + 2 * S ^ (15 * c') := by omega
    _ = 4 * S ^ (15 * c') := by ring
    _ ≤ S ^ 2 * S ^ (15 * c') := Nat.mul_le_mul_right _ h4
    _ = S ^ (15 * c' + 2) := by rw [← pow_add, Nat.add_comm]

/-- General memory-coverage lemma: `2 ^ wordSize (flowWordConst A d B e c') input` strictly
exceeds `input.length + extra + calls * netMemBound c' (12 * m)` whenever `m ≤ S`,
`calls ≤ A * S ^ d`, and `extra ≤ B * S ^ e` for `S = input.length + input.foldr max 0 + 2`. -/
theorem memory_lt_two_pow_wordSize {A d B e c' m calls extra : ℕ} {input : List ℕ}
    (hm : m ≤ input.length + input.foldr max 0 + 2)
    (hcalls : calls ≤ A * (input.length + input.foldr max 0 + 2) ^ d)
    (hextra : extra ≤ B * (input.length + input.foldr max 0 + 2) ^ e) :
    input.length + extra + calls * netMemBound c' (12 * m) <
      2 ^ wordSize (flowWordConst A d B e c') input := by
  set S := input.length + input.foldr max 0 + 2
  have hS : 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  set M := 15 * c' + max d e + 2
  have h1 : input.length ≤ S ^ M :=
    le_trans (by omega : input.length ≤ S) (Nat.le_self_pow (by omega : M ≠ 0) S)
  have h2 : extra ≤ B * S ^ M := by
    calc extra ≤ B * S ^ e := hextra
      _ ≤ B * S ^ M := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hS1 (by omega))
  have h3 : calls * netMemBound c' (12 * m) ≤ A * S ^ M := by
    calc calls * netMemBound c' (12 * m)
        ≤ (A * S ^ d) * S ^ (15 * c' + 2) :=
          Nat.mul_le_mul hcalls (netMemBound_twelve_le hm hS)
      _ = A * (S ^ d * S ^ (15 * c' + 2)) := by ring
      _ = A * S ^ (d + (15 * c' + 2)) := by rw [← pow_add]
      _ ≤ A * S ^ M := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hS1 (by omega))
  set L := Nat.log 2 (A + B + 1) + 1
  have hcoeff : 1 + B + A ≤ S ^ L := by
    have hlt : A + B + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (A + B + 1)
    have h2S : 2 ^ L ≤ S ^ L := Nat.pow_le_pow_left hS L
    omega
  have hsum : input.length + extra + calls * netMemBound c' (12 * m) ≤
      S ^ flowWordConst A d B e c' := by
    calc input.length + extra + calls * netMemBound c' (12 * m)
        ≤ S ^ M + B * S ^ M + A * S ^ M := by omega
      _ = (1 + B + A) * S ^ M := by ring
      _ ≤ S ^ L * S ^ M := Nat.mul_le_mul_right (S ^ M) hcoeff
      _ = S ^ (L + M) := (pow_add S L M).symm
      _ = S ^ flowWordConst A d B e c' := by
          congr 1; unfold flowWordConst; omega
  exact lt_of_le_of_lt hsum (pow_lt_two_pow_wordSize (one_le_flowWordConst A d B e c') input)

/-- For `G.encode`, `G.n + G.m + 2 ≤ |G.encode| + max(G.encode) + 2`. -/
theorem multigraph_size_le_encode (G : Multigraph) :
    G.n + G.m + 2 ≤ G.encode.length + G.encode.foldr max 0 + 2 := by
  have hlen : G.encode.length = 2 + 2 * G.m := by
    unfold Multigraph.encode Multigraph.m
    simp only [List.length_cons]
    have hflat : (G.edges.flatMap fun e => [e.1, e.2]).length = 2 * G.edges.length :=
      flatMap_const_length G.edges _ 2 (fun _ _ => rfl)
    rw [hflat]
    omega
  have hn : G.n ≤ G.encode.foldr max 0 := by
    apply le_foldr_max_of_mem
    simp [Multigraph.encode]
  omega

/-- For `k :: G.encode` (the input of Theorem 2), `G.n + G.m + 2 ≤ |input| + max(input) + 2`. -/
theorem partition_size_le_encode (G : Multigraph) (k : ℕ) :
    G.n + G.m + 2 ≤ (k :: G.encode).length + (k :: G.encode).foldr max 0 + 2 := by
  have h := multigraph_size_le_encode G
  simp only [List.length_cons, List.foldr_cons]
  have : G.encode.foldr max 0 ≤ max k (G.encode.foldr max 0) := le_max_right _ _
  omega

/-- Memory coverage for Theorem 2 (`input = k :: G.encode`): for any call-count function `p`
bounded by `A * (n + m + 2) ^ d` and extra memory `q` bounded by `B * (n + m + 2) ^ e`,
`2 ^ wordSize (flowWordConst A d B e c') (k :: G.encode)` covers `p(n, m)` calls of `solveNet`
on networks with at most `12 * m` arcs plus `q(n, m)` extra memory. -/
theorem memory_lt_two_pow_wordSize_partition {A d B e c' : ℕ} {p q : ℕ → ℕ → ℕ}
    (hp : ∀ n m, p n m ≤ A * (n + m + 2) ^ d)
    (hq : ∀ n m, q n m ≤ B * (n + m + 2) ^ e) (G : Multigraph) (k : ℕ) :
    (k :: G.encode).length + q G.n G.m + p G.n G.m * netMemBound c' (12 * G.m) <
      2 ^ wordSize (flowWordConst A d B e c') (k :: G.encode) := by
  have hS := partition_size_le_encode G k
  exact memory_lt_two_pow_wordSize (A := A) (d := d) (B := B) (e := e) (c' := c')
    (by omega)
    (le_trans (hp G.n G.m) (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hS d)))
    (le_trans (hq G.n G.m) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hS e)))

/-- Memory coverage for Theorem 1 (`input = G.encode`). -/
theorem memory_lt_two_pow_wordSize_multigraph {A d B e c' : ℕ} {p q : ℕ → ℕ → ℕ}
    (hp : ∀ n m, p n m ≤ A * (n + m + 2) ^ d)
    (hq : ∀ n m, q n m ≤ B * (n + m + 2) ^ e) (G : Multigraph) :
    G.encode.length + q G.n G.m + p G.n G.m * netMemBound c' (12 * G.m) <
      2 ^ wordSize (flowWordConst A d B e c') G.encode := by
  have hS := multigraph_size_le_encode G
  exact memory_lt_two_pow_wordSize (A := A) (d := d) (B := B) (e := e) (c' := c')
    (by omega)
    (le_trans (hp G.n G.m) (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hS d)))
    (le_trans (hq G.n G.m) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hS e)))

end Arboricity.Flow
