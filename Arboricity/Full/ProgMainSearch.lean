module

public import Arboricity.Full.ProgSpec
public import Arboricity.Full.BinarySearch
public import WordRAM.Std.Array
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Binary search procedure (Section 6.5)

This file implements the binary search loop of **Theorem 1** (Section 6.5): given the
isolated-vertex-free multigraph `G' = dropIsolated G`
(`n' ≤ 2m`, `m ≥ 1`) and the initial `m`-coloring `j ↦ j + 1` in memory at `colAddr`, the procedure
`binarySearch` maintains a range `[lo, hi]` containing `a(G)` and a saved `hi`-coloring at
`colAddr`. While `lo < hi`, it tests the midpoint `k = (lo + hi) / 2` using Theorem 2's procedure
(`partitionSpec`), copies the returned coloring into `colAddr` and sets `hi ← k` when Theorem 2
finds `k` forests, and sets `lo ← k + 1` when Theorem 2 returns a violating set.

Main definitions and theorems:
* `SearchPrefix`: forward execution trace of `SearchStep`, converting to `SearchRun` upon exit so
  `binary_search_correct` applies directly.
* `binarySearchSpace`: heap space `⌈log₂ m⌉ * partitionSpace c' n' m + 1` needed across all
  binary search iterations.
* `binarySearch`: the Word-RAM procedure (`wram_def`).
* `binarySearchSpec`: specification returning `G.arboricity`, leaving an optimal coloring at
  `colAddr`, and carrying flow debt `$ (-(Df * flowCost T L))` for admissible networks `L` with
  `arcTotal L ≤ 2 * C * G.m * lg G.m ^ 4`.
* `binarySearch_meets`: correctness, flow-arc bound, and explicit
  `O(m * lg⁴ m + 1)` other-work bound.
* `binarySearchMod` and `binarySearchMod_noRand`: deterministic module wrapper.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

/-! ### Forward trace converting to `SearchRun` -/

/-- Forward sequence of `tests` steps of Theorem 1's binary search from `st₀` to `st`. -/
inductive SearchPrefix (G : Multigraph) (st₀ : SearchState) : ℕ → SearchState → Prop
  | refl : SearchPrefix G st₀ 0 st₀
  | snoc {st₁ st₂ : SearchState} {r : ℕ} :
      SearchPrefix G st₀ r st₁ → SearchStep G st₁ st₂ → SearchPrefix G st₀ (r + 1) st₂

lemma SearchPrefix.append_run {G : Multigraph} {st₀ st₁ st₂ : SearchState} {r₁ r₂ : ℕ}
    (hp : SearchPrefix G st₀ r₁ st₁) (hr : SearchRun G st₁ r₂ st₂) :
    SearchRun G st₀ (r₁ + r₂) st₂ := by
  induction hp generalizing r₂ with
  | refl => simpa using hr
  | @snoc st_a st_b r _ hstep ih =>
    have h1 := ih (SearchRun.step hstep hr)
    rwa [show r + (r₂ + 1) = r + 1 + r₂ by omega] at h1

/-- A forward trace ending at `st.lo = st.hi` yields a `SearchRun`. -/
lemma SearchPrefix.toSearchRun {G : Multigraph} {st₀ st : SearchState} {r : ℕ}
    (hp : SearchPrefix G st₀ r st) (heq : st.lo = st.hi) :
    SearchRun G st₀ r st := by
  simpa using hp.append_run (SearchRun.done heq)

/-! ### Binary search procedure and specification -/

/-- Heap space (in words) required by `binarySearch` on `G' = dropIsolated G` (`n'` vertices,
`m` edges): at most `⌈log₂ m⌉` calls to Theorem 2's procedure, plus `1` word of headroom. -/
def binarySearchSpace (c' n' m : ℕ) : ℕ :=
  Nat.clog 2 m * partitionSpace c' n' m + 1

/-- Binary search over `k ∈ {1, …, m}` calling Theorem 2's procedure `partIdx` on `G' = dropIsolated G`
and `copyIdx` to save each improved coloring into `colAddr`. Returns `G.arboricity`. -/
wram_def binarySearch (partIdx copyIdx : ℕ) (e, n', m, colAddr, h) {
  lo := 1
  hi := m
  hCur := h
  while lo < hi {
    k := (lo + hi) / 2
    hNext := partIdx(e, n', m, k, hCur)
    tag := mem[hCur + 1]
    if tag == 1 {
      src := hCur + 2
      tmp := copyIdx(src, colAddr, m)
      hi := k
      hCur := hNext
    } else {
      lo := k + 1
      hCur := hNext
    }
  }
  return hi
}

theorem binarySearch_noRand (partIdx copyIdx : ℕ) : (binarySearch partIdx copyIdx).NoRand := by
  simp [binarySearch, Stmt.NoRand]

/-- **Specification of `binarySearch`** (Section 6.5), without other-work cost
(attach the cost with `Spec.withCost`).
* Arguments: `[e, (dropIsolated G).n, G.m, colAddr, h]`.
* Pre: `G` is valid with `1 ≤ G.m`, the memory `binarySearchSpace` fits from `h`, and words hold
  `((dropIsolated G).n + G.m + 2) ^ 2`. Owns the edge list of `dropIsolated G` at `e`, the initial
  coloring `1, …, m` at `colAddr`, and all free memory from `h`.
* Post: returns `G.arboricity`, leaves an optimal coloring `c` at `colAddr`, and carries the flow
  debt `Df * flowCost T L` for a list `L` of admissible networks with
  `arcTotal L ≤ 2 * C * G.m * lg G.m ^ 4`. -/
def binarySearchSpec (w c' : ℕ) (T : Network → ℕ) (Df C : ℕ) : Spec Multigraph where
  pre G args := ⨆ (e : ℕ) (colAddr : ℕ) (h : ℕ),
    ⌜args = [e, (dropIsolated G).n, G.m, colAddr, h] ∧
      G.IsValid ∧ 1 ≤ G.m ∧
      h + binarySearchSpace c' (dropIsolated G).n G.m ≤ 2 ^ w ∧
      ((dropIsolated G).n + G.m + 2) ^ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells (dropIsolated G).edges) *
    Assn.list colAddr ((List.range G.m).map fun j => j + 1) *
    Assn.free h (2 ^ w - h)
  post G args v := ⨆ (e : ℕ) (colAddr : ℕ) (h : ℕ) (c : ℕ → ℕ) (L : List Network),
    ⌜args = [e, (dropIsolated G).n, G.m, colAddr, h] ∧
      v = G.arboricity ∧
      G.IsColoring G.arboricity c ∧
      G.IsArboricityAnswer (v :: (List.range G.m).map c) ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ 2 * C * G.m * lg G.m ^ 4⌝ *
    Assn.list e (edgeCells (dropIsolated G).edges) *
    Assn.list colAddr ((List.range G.m).map c) *
    $ (-((Df * flowCost T L : ℕ) : ℤ))

/-! ### Helper lemmas for the binary search proof -/

private structure SearchLoopIdx where
  st : SearchState
  tests : ℕ
  rem : ℕ
  hCur : ℕ
  L : List Network
  rK : ℕ
  rHNext : ℕ
  rTag : ℕ
  rSrc : ℕ
  rTmp : ℕ

private structure SearchLoopInv (G : Multigraph) (c' C h : ℕ) (idx : SearchLoopIdx) : Prop where
  inv : SearchInv G idx.st
  pref : SearchPrefix G (searchInit G) idx.tests idx.st
  sum_eq : idx.tests + idx.rem = Nat.clog 2 G.m
  gap_lt : idx.st.hi - idx.st.lo < 2 ^ idx.rem
  hCur_le : idx.hCur + idx.rem * partitionSpace c' (dropIsolated G).n G.m ≤
    h + Nat.clog 2 G.m * partitionSpace c' (dropIsolated G).n G.m
  admissible : ∀ N ∈ idx.L, N.IsAdmissible
  arcs_le : arcTotal idx.L ≤ idx.tests * (C * (G.m * lg G.m ^ 3))

private theorem seq_cons_eq (h tag : ℕ) (rest : List ℕ) :
    Assn.seq h (tag :: rest) =
      (h ↦ (tag :: rest).length) * (h + 1 ↦ tag) * Assn.list (h + 2) rest := by
  unfold Assn.seq
  rw [Assn.list_cons, show h + 1 + 1 = h + 2 by omega, mul_assoc]

private theorem step_rem_pos {lo hi rem : ℕ} (hlt : lo < hi) (hgap : hi - lo < 2 ^ rem) :
    1 ≤ rem := by
  cases rem with
  | zero => simp only [pow_zero] at hgap; omega
  | succ _ => omega

private theorem step_gap_lt {lo hi lo' hi' rem : ℕ} (hrem : 1 ≤ rem)
    (hgap : hi - lo < 2 ^ rem) (hshrink : hi' - lo' ≤ (hi - lo) / 2) :
    hi' - lo' < 2 ^ (rem - 1) := by
  have hpow : 2 ^ rem = 2 * 2 ^ (rem - 1) := by
    conv_lhs => rw [show rem = (rem - 1) + 1 by omega, pow_succ']
  omega

private theorem step_hCur_bounds {hCur hNext rem total S cap : ℕ}
    (hrem : 1 ≤ rem) (hcur : hCur + rem * S ≤ total) (hcap : total + 1 ≤ cap)
    (hnext : hNext ≤ hCur + S) :
    hCur + S ≤ cap ∧
    hNext + (rem - 1) * S ≤ total := by
  have h1 : S ≤ rem * S := Nat.le_mul_of_pos_left S hrem
  have h2 : rem * S = S + (rem - 1) * S := by
    conv_lhs => rw [show rem = (rem - 1) + 1 by omega, Nat.succ_mul, Nat.add_comm]
  omega

private theorem binarySearch_entry_credits {Cp m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 m * ((4 * Cp + 100) * (m * lg m ^ 3)) + 30 ≤
      (8 * Cp + 240) * (m * lg m ^ 4 + 1) := by
  have hclog : Nat.clog 2 m ≤ 2 * lg m := clog_le_two_mul_lg hm
  have h1 : Nat.clog 2 m * ((4 * Cp + 100) * (m * lg m ^ 3)) ≤
      (2 * lg m) * ((4 * Cp + 100) * (m * lg m ^ 3)) :=
    Nat.mul_le_mul_right _ hclog
  have h2 : (2 * lg m) * ((4 * Cp + 100) * (m * lg m ^ 3)) =
      (8 * Cp + 200) * (m * lg m ^ 4) := by ring
  have h3 : (8 * Cp + 200) * (m * lg m ^ 4) + 30 ≤ (8 * Cp + 240) * (m * lg m ^ 4 + 1) := by
    have : (8 * Cp + 240) * (m * lg m ^ 4 + 1) =
        (8 * Cp + 200) * (m * lg m ^ 4) + 40 * (m * lg m ^ 4) + 8 * Cp + 240 := by ring
    omega
  omega

private theorem binarySearch_step_credits {Cp m : ℕ} (hm : 1 ≤ m) :
    4 * Cp * (m * lg m ^ 3) + (17 * m + 10) + 65 ≤
      (4 * Cp + 100) * (m * lg m ^ 3) := by
  have hlgm : 1 ≤ lg m ^ 3 := Nat.one_le_pow 3 (lg m) (lg_pos m)
  have hm_le : m ≤ m * lg m ^ 3 := Nat.le_mul_of_pos_right m hlgm
  have h1_le : 1 ≤ m * lg m ^ 3 := le_trans hm hm_le
  have hexp : (4 * Cp + 100) * (m * lg m ^ 3) =
      4 * Cp * (m * lg m ^ 3) + 100 * (m * lg m ^ 3) := by ring
  omega

private theorem binarySearch_arcs_final {C m tests : ℕ} (hm : 1 ≤ m)
    (htests : tests ≤ Nat.clog 2 m) {A : ℕ}
    (hA : A ≤ tests * (C * (m * lg m ^ 3))) :
    A ≤ 2 * C * m * lg m ^ 4 := by
  have hclog : Nat.clog 2 m ≤ 2 * lg m := clog_le_two_mul_lg hm
  calc A ≤ tests * (C * (m * lg m ^ 3)) := hA
    _ ≤ (2 * lg m) * (C * (m * lg m ^ 3)) := Nat.mul_le_mul_right _ (le_trans htests hclog)
    _ = 2 * C * m * lg m ^ 4 := by ring

/-! ### Correctness and running-time proof -/

attribute [local irreducible] partitionSpace in
/-- **Binary search correctness and cost** (Section 6.5): given Theorem 2's
procedure meeting `partitionSpec` with other-work constant `Cp` and `WordRAM.Std.copy`,
`binarySearch` meets `binarySearchSpec` with explicit other-work bound
`(8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1)`. -/
theorem binarySearch_meets {w c' Df C Cp f partIdx copyIdx : ℕ} {p : Program}
    {T : Network → ℕ}
    (hp : p.procs[f]? = some (binarySearch partIdx copyIdx))
    (hpart : Meets w p partIdx ((partitionSpec w c' T Df C).withCost fun x _ =>
      Cp * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1)))
    (hcopy : Meets w p copyIdx ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((binarySearchSpec w c' T Df C).withCost fun G _ =>
      (8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1)) := by
  sep_enter G with hG hm hSpace hWord
  set G' := dropIsolated G with hG'_def
  have hG'_valid : G'.IsValid := dropIsolated_isValid hG
  have hG'_n_le : G'.n ≤ 2 * G.m := dropIsolated_n_le hG
  have hG'_m : G'.m = G.m := dropIsolated_m hG
  have hSpace' : h + Nat.clog 2 G.m * partitionSpace c' G'.n G.m + 1 ≤ 2 ^ w := by
    unfold binarySearchSpace at hSpace
    omega
  have hWord' : (G'.n + G'.m + 2) ^ 2 < 2 ^ w := by
    rw [hG'_m]; exact hWord
  have h2m_lt : 2 * G.m < 2 ^ w := by
    have : 2 * G.m ≤ (G'.n + G'.m + 2) ^ 2 := by
      have : (G'.n + G'.m + 2) ^ 2 = (G'.n + G'.m) ^ 2 + 4 * (G'.n + G'.m) + 4 := by ring
      omega
    omega
  have h2_lt : 2 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  sep_step; sep_step; sep_step
  let stepCost := (4 * Cp + 100) * (G.m * lg G.m ^ 3)
  let initIdx : SearchLoopIdx :=
    { st := searchInit G, tests := 0, rem := Nat.clog 2 G.m, hCur := h, L := [],
      rK := 0, rHNext := 0, rTag := 0, rSrc := 0, rTmp := 0 }
  sep_while (fun idx : SearchLoopIdx =>
    ({ regs := [e, G'.n, G.m, colAddr, h, idx.st.lo, idx.st.hi, idx.hCur,
                idx.rK, idx.rHNext, idx.rTag, idx.rSrc, idx.rTmp],
       fact := SearchLoopInv G c' C h idx,
       credits := ((idx.rem * stepCost + 20 : ℕ) : ℤ) - ((Df * flowCost T idx.L : ℕ) : ℤ),
       own := [Assn.list e (edgeCells G'.edges),
               Assn.list colAddr ((List.range G.m).map idx.st.coloring),
               Assn.free idx.hCur (2 ^ w - idx.hCur)] } : SInv))
    (fun idx => idx.rem) from initIdx with idx
  · -- Loop body: `lo < hi`
    have hlt : idx.st.lo < idx.st.hi := by
      simpa using hcond
    have hinv_st := hinv.inv
    have hpref := hinv.pref
    have hsum := hinv.sum_eq
    have hgap := hinv.gap_lt
    have hhcur := hinv.hCur_le
    have hadm := hinv.admissible
    have harcs := hinv.arcs_le
    have hrem_pos : 1 ≤ idx.rem := step_rem_pos hlt hgap
    have hlo_pos := hinv_st.lo_pos
    have hhi_le := hinv_st.hi_le_m
    have hlo_hi_lt : idx.st.lo + idx.st.hi < 2 ^ w := by omega
    have ⟨hk_pos, hk_lt⟩ := searchStep_midpoint_bounds hinv_st hlt
    have hpart_bounds := step_hCur_bounds hrem_pos hhcur hSpace' le_rfl
    have hpart_space : idx.hCur + partitionSpace c' G'.n G'.m ≤ 2 ^ w := by
      rw [hG'_m]; exact hpart_bounds.1
    -- Step `k := (lo + hi) / 2`
    sep_step
    -- Call `hNext := partIdx(e, n', m, k, hCur)`
    have hG'_m_eq : G'.m = G.m := hG'_m
    have hk_pos' : 1 ≤ k := by rw [hk]; exact hk_pos
    have hk_lt' : k < G.m := by rw [hk]; exact hk_lt
    sep_step from ({ G := G', k := k } : PartitionInput) with _ hhlo hhhi hans hL_adm hL_arcs
    -- Rewrite `L_step` and test bounds
    have htest := search_test_bounds (C := C) hm hG'_n_le hk_lt'
    have htest_work := search_test_bounds (C := Cp) hm hG'_n_le hk_lt'
    have hstep_cred := binarySearch_step_credits (Cp := Cp) hm
    have hnext_le : hNext + (idx.rem - 1) * partitionSpace c' G'.n G.m ≤
        h + Nat.clog 2 G.m * partitionSpace c' G'.n G.m := by
      have hhhi' : hNext ≤ idx.hCur + partitionSpace c' G'.n G.m := by
        simpa [hG'_m] using hhhi
      exact (step_hCur_bounds hrem_pos hhcur hSpace' hhhi').2
    have hrem_split : idx.rem * stepCost = (idx.rem - 1) * stepCost + stepCost := by
      conv_lhs => rw [show idx.rem = (idx.rem - 1) + 1 by omega, Nat.succ_mul]
    have hfc_app : Df * flowCost T (idx.L ++ L) =
        Df * flowCost T idx.L + Df * flowCost T L := by
      rw [flowCost_append, Nat.mul_add]
    have harcs_app : arcTotal (idx.L ++ L) ≤ (idx.tests + 1) * (C * (G.m * lg G.m ^ 3)) := by
      rw [arcTotal_append, Nat.succ_mul]
      have hL_arcs' : arcTotal L ≤ C * (G.m * lg k * lg G.m ^ 2) := by
        simpa [hG'_m] using hL_arcs
      have : arcTotal L ≤ C * (G.m * lg G.m ^ 3) := le_trans hL_arcs' htest.1
      omega
    have hadm_app : ∀ N ∈ idx.L ++ L, N.IsAdmissible := by
      intro N hN
      rcases List.mem_append.mp hN with h1 | h2
      · exact hadm N h1
      · exact hL_adm N h2
    -- Split on the two cases of `IsPartitionAnswer`
    rcases hans with ⟨c_new, hc_new, rfl⟩ | ⟨S, hS_nd, hS_viol, rfl⟩
    · -- Case 1: Theorem 2 returned a complete `k`-coloring of `G'`
      have hhcur_fit : idx.hCur + 2 < 2 ^ w := by
        simp only [List.length_cons, List.length_map, List.length_range] at hhlo
        have : hNext < 2 ^ w := by
          have : hNext ≤ h + Nat.clog 2 G.m * partitionSpace c' G'.n G.m := by omega
          omega
        omega
      sep_apply seq_cons_eq idx.hCur 1 ((List.range G'.m).map c_new)
      -- `tag := mem[hCur + 1]` gives `tag = 1`
      sep_step
      -- `if tag == 1` closes the `else` branch automatically
      sep_step
      -- `src := hCur + 2`
      sep_step
      -- `tmp := copyIdx(src, colAddr, m)`
      have hlen_cnew : ((List.range G'.m).map c_new).length = G.m := by simp [hG'_m]
      have hlen_old : ((List.range G.m).map idx.st.coloring).length = G.m := by simp
      sep_step from (((List.range G'.m).map c_new), ((List.range G.m).map idx.st.coloring))
      -- `hi := k`; `hCur := hNext`
      sep_step
      -- Instantiate next loop index directly via `SE.assign` so `sep_entail` does not unify `idx`
      have hstep_rel : SearchStep G idx.st
          { lo := idx.st.lo, hi := k, coloring := c_new } := by
        rw [hk]
        exact SearchStep.coloring hlt (by rwa [← hk])
      have ⟨hinv', hshrink⟩ := searchStep_inv hG hinv_st hstep_rel
      let nextIdx : SearchLoopIdx :=
        { st := { lo := idx.st.lo, hi := k, coloring := c_new },
          tests := idx.tests + 1,
          rem := idx.rem - 1,
          hCur := hNext,
          L := idx.L ++ L,
          rK := k,
          rHNext := hNext,
          rTag := 1,
          rSrc := idx.hCur + 2,
          rTmp := 0 }
      have hnext_inv : SearchLoopInv G c' C h nextIdx :=
        { inv := hinv',
          pref := SearchPrefix.snoc hpref hstep_rel,
          sum_eq := by dsimp [nextIdx]; omega,
          gap_lt := step_gap_lt hrem_pos hgap hshrink,
          hCur_le := hnext_le,
          admissible := hadm_app,
          arcs_le := harcs_app }
      have hlist_eq : (List.range G'.m).map c_new = (List.range G.m).map c_new := by
        rw [hG'_m]
      sep_apply (show Assn.list colAddr ((List.range G'.m).map c_new) =
          Assn.list colAddr ((List.range G.m).map c_new) by rw [hlist_eq])
      have hpart_leZ : ((Cp * (G'.n + G'.m * lg k * lg G'.m ^ 2 + 1) : ℕ) : ℤ) ≤
          (((4 * Cp) * (G.m * lg G.m ^ 3) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (by simpa [hG'_m] using htest_work.2)
      have hstep_credZ : (((4 * Cp) * (G.m * lg G.m ^ 3) + (17 * G.m + 10) + 65 : ℕ) : ℤ) ≤
          (stepCost : ℤ) := Int.ofNat_le.mpr hstep_cred
      have hrem_splitZ : ((idx.rem * stepCost : ℕ) : ℤ) =
          (((idx.rem - 1) * stepCost : ℕ) : ℤ) + (stepCost : ℤ) := by
        exact_mod_cast hrem_split
      have hfc_appZ : ((Df * flowCost T (idx.L ++ L) : ℕ) : ℤ) =
          ((Df * flowCost T idx.L : ℕ) : ℤ) + ((Df * flowCost T L : ℕ) : ℤ) := by
        exact_mod_cast hfc_app
      refine SE.assign (EvalsTo.reg 9) (by simp) rfl rfl rfl ?_
      dsimp only [SE.loopPost, outcomePost, List.set]
      sep_exists nextIdx
      · dsimp only [nextIdx, Expr.size]
        rw [hlen_cnew]
        push_cast at hpart_leZ hstep_credZ ⊢
        omega
      · dsimp only [nextIdx]; omega
    · -- Case 2: Theorem 2 returned a violating set `S` of `G'`
      have hhcur_fit : idx.hCur + 1 < 2 ^ w := by
        simp only [List.length_cons] at hhlo
        have : hNext < 2 ^ w := by
          have : hNext ≤ h + Nat.clog 2 G.m * partitionSpace c' G'.n G.m := by omega
          omega
        omega
      sep_apply seq_cons_eq idx.hCur 0 S
      -- `tag := mem[hCur + 1]` gives `tag = 0`
      sep_step
      -- `if tag == 1` closes the `then` branch automatically
      sep_step
      -- `lo := k + 1`; `hCur := hNext`
      sep_step
      have hstep_rel : SearchStep G idx.st
          { lo := k + 1, hi := idx.st.hi, coloring := idx.st.coloring } := by
        rw [hk]
        exact SearchStep.violating hlt (by rwa [← hk])
      have ⟨hinv', hshrink⟩ := searchStep_inv hG hinv_st hstep_rel
      let nextIdx : SearchLoopIdx :=
        { st := { lo := k + 1, hi := idx.st.hi, coloring := idx.st.coloring },
          tests := idx.tests + 1,
          rem := idx.rem - 1,
          hCur := hNext,
          L := idx.L ++ L,
          rK := k,
          rHNext := hNext,
          rTag := 0,
          rSrc := idx.rSrc,
          rTmp := idx.rTmp }
      have hnext_inv : SearchLoopInv G c' C h nextIdx :=
        { inv := hinv',
          pref := SearchPrefix.snoc hpref hstep_rel,
          sum_eq := by dsimp [nextIdx]; omega,
          gap_lt := step_gap_lt hrem_pos hgap hshrink,
          hCur_le := hnext_le,
          admissible := hadm_app,
          arcs_le := harcs_app }
      have hpart_leZ : ((Cp * (G'.n + G'.m * lg k * lg G'.m ^ 2 + 1) : ℕ) : ℤ) ≤
          (((4 * Cp) * (G.m * lg G.m ^ 3) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (by simpa [hG'_m] using htest_work.2)
      have hstep_credZ : (((4 * Cp) * (G.m * lg G.m ^ 3) + (17 * G.m + 10) + 65 : ℕ) : ℤ) ≤
          (stepCost : ℤ) := Int.ofNat_le.mpr hstep_cred
      have hrem_splitZ : ((idx.rem * stepCost : ℕ) : ℤ) =
          (((idx.rem - 1) * stepCost : ℕ) : ℤ) + (stepCost : ℤ) := by
        exact_mod_cast hrem_split
      have hfc_appZ : ((Df * flowCost T (idx.L ++ L) : ℕ) : ℤ) =
          ((Df * flowCost T idx.L : ℕ) : ℤ) + ((Df * flowCost T L : ℕ) : ℤ) := by
        exact_mod_cast hfc_app
      refine SE.assign (EvalsTo.reg 9) (by simp) rfl rfl rfl ?_
      dsimp only [SE.loopPost, outcomePost, List.set]
      sep_exists nextIdx
      · dsimp only [nextIdx, Expr.size]
        push_cast at hpart_leZ hstep_credZ ⊢
        omega
      · dsimp only [nextIdx]; omega
  · -- Loop exit: `¬ (lo < hi)`, then `return hi`
    have hinv_st := hinv.inv
    have hlo_eq : idx.st.lo = idx.st.hi := by
      have h1 := hinv_st.lo_le_arb
      have h2 := hinv_st.arb_le_hi
      have hge : ¬ idx.st.lo < idx.st.hi := by simpa using hcond
      omega
    have hrun := hinv.pref.toSearchRun hlo_eq
    have ⟨htests, harb, hans⟩ := binary_search_correct hG hm hrun
    have hcol : G.IsColoring G.arboricity idx.st.coloring := by
      rw [← harb]; exact hinv_st.is_coloring
    have harcs_final : arcTotal idx.L ≤ 2 * C * G.m * lg G.m ^ 4 :=
      binarySearch_arcs_final hm htests hinv.arcs_le
    have hadm_final : ∀ N ∈ idx.L, N.IsAdmissible := hinv.admissible
    sep_step
    sep_exists e, colAddr, h, idx.st.coloring, idx.L
  · -- Entry credits
    have hcred : ((Nat.clog 2 G.m * stepCost + 30 : ℕ) : ℤ) ≤
        (((8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (binarySearch_entry_credits (Cp := Cp) hm)
    have hfc0 : flowCost T initIdx.L = 0 := rfl
    dsimp only [initIdx] at *
    rw [hfc0]
    omega
  · -- Entry invariant at `initIdx`
    refine
      { inv := searchInit_inv hm,
        pref := SearchPrefix.refl,
        sum_eq := by dsimp [initIdx]; omega,
        gap_lt := by
          dsimp [initIdx, searchInit]
          have hle := Nat.le_pow_clog (by norm_num : 1 < 2) G.m
          omega,
        hCur_le := le_rfl,
        admissible := fun _ hN => (by cases hN),
        arcs_le := by simp [initIdx, arcTotal] }

/-! ### Module -/

/-- Module placing `binarySearch` at `bsName`, calling `partName` and `copyName`. -/
def binarySearchMod {ι : Type} (bsName partName copyName : ι) : Module ι :=
  ⟨[(bsName, fun idx => binarySearch (idx partName) (idx copyName))]⟩

theorem binarySearchMod_noRand {ι : Type} (bsName partName copyName : ι) :
    (binarySearchMod bsName partName copyName).NoRand := by
  unfold binarySearchMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun idx => binarySearch_noRand (idx partName) (idx copyName)

end Arboricity.Full
