module

public import Arboricity.Full.ProgPartitionCompact
public import Arboricity.Full.ProgPeelExtend
public import Arboricity.Full.ProgPeel
public import Arboricity.Full.ProgSpec

/-!
# Theorem 2, Case 2 continuation: running Algorithm 4 and extending/uncompacting

This file implements the continuation of Theorem 2 (Section 6.2)
after Lemma 6.1(2)'s queue-based peeling (`peelGraph`, `Arboricity/Full/ProgPeel.lean`) has
completed on `G` with `1 ≤ k < G.m`:

1. Compact `peeledGraph G k` into `peeledCompact G k` (`peelCompactProc`), obtaining `n' = |V'|`,
   `oldId = compactVerts V'`, and the compacted edge list.
2. If `n' = 0` (`V' = ∅`): extend the empty coloring via `extendPeelColoring` (Lemma 6.1(2b))
   and write the coloring answer at `outAddr`.
3. If `n' > 0` (`V'.Nonempty`): run Algorithm 4 (`partitionRounds`) on `peeledCompact G k`.
   * If it returns a complete coloring (`tag = 1`), extend it to `G` via `extendPeelColoring`
     (using `compactSubgraph_isColoring_iff`) and write the coloring answer at `outAddr`.
   * If it returns a violating set (`tag = 0`), map it back to original vertex names via
     `writeViolatingAnswer` (using `compactSubgraph_isViolatingSet`) at `outAddr`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.list a l) := ⟨Assn.noDebt_list a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩
local instance {a : ℕ} {l : List ℕ} : Affine (Assn.seq a l) := ⟨Assn.noDebt_seq a l⟩

/-! ### Space and word-size lemmas bridging `partitionSpace` to `roundsSpace` -/

theorem reduceSpace_mono {n₁ n₂ m₁ m₂ k₁ k₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hk : k₁ ≤ k₂) :
    Choose.reduceSpace n₁ m₁ k₁ ≤ Choose.reduceSpace n₂ m₂ k₂ := by
  unfold Choose.reduceSpace Choose.chooseSpace
  have hkn : k₁ * n₁ ≤ k₂ * n₂ := Nat.mul_le_mul hk hn
  have hkn1 : k₁ * (n₁ + 1) ≤ k₂ * (n₂ + 1) := Nat.mul_le_mul hk (by omega)
  omega

theorem oneRoundSpace_le_partitionSlice {c' n' m' k n m : ℕ}
    (hn : n' ≤ n) (hm : m' ≤ m) (hk : k ≤ m) :
    oneRoundSpace c' n' m' k ≤
      2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1) := by
  unfold oneRoundSpace step3RunSpace step3PrepSpace
  have hadd : Add.addSpace c' n' m' n' ≤ Add.addSpace c' n m n := addSpace_mono hn hm hn
  have hred : Choose.reduceSpace n' m' k ≤ Choose.reduceSpace n m m := reduceSpace_mono hn hm hk
  omega

theorem clog_two_le_lg_add_one {n' n : ℕ} (hle : n' ≤ n) :
    Nat.clog 2 n' ≤ lg n + 1 := by
  have hclog : Nat.clog 2 n' ≤ Nat.log 2 n' + 1 := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide) n')
  have hlog : Nat.log 2 n' ≤ Nat.log 2 n := Nat.log_mono_right hle
  have hlg : Nat.log 2 n ≤ lg n := le_max_right 1 (Nat.log 2 n)
  omega

theorem partitionSpace_ge_peeled_nonempty {c' n' m' k n m : ℕ}
    (hn' : 1 ≤ n') (hn : n' ≤ n) (hm : m' ≤ m) (hk : k ≤ m) :
    (m + 2) + (7 * n + 8 * m + 6) + (2 * n + 2 * m') + m' +
      roundsSpace c' n' m' k + m + 1 ≤ partitionSpace c' n m := by
  set S := 2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1)
  have hps : partitionSpace c' n m = (lg n + 2) * S := rfl
  have hone : oneRoundSpace c' n' m' k ≤ S := oneRoundSpace_le_partitionSlice hn hm hk
  have hclog : Nat.clog 2 n' ≤ lg n + 1 := clog_two_le_lg_add_one hn
  have hmul : Nat.clog 2 n' * oneRoundSpace c' n' m' k ≤ (lg n + 1) * S :=
    Nat.mul_le_mul hclog hone
  have hov : (m + 2) + (7 * n + 8 * m + 6) + (2 * n + 2 * m') + m' +
      (2 * n' + 6 + 1) + m + 1 ≤ S := by
    dsimp only [S]; omega
  rw [hps, show lg n + 2 = (lg n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  unfold roundsSpace
  omega

theorem partitionSpace_ge_peeled_empty {c' n m : ℕ} :
    (m + 2) + (7 * n + 8 * m + 6) + 2 * n + m + 1 ≤ partitionSpace c' n m := by
  set S := 2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1)
  have hps : partitionSpace c' n m = (lg n + 2) * S := rfl
  have h1 : 1 * S ≤ (lg n + 2) * S := Nat.mul_le_mul_right S (by omega)
  have h2 : (m + 2) + (7 * n + 8 * m + 6) + 2 * n + m + 1 ≤ S := by
    dsimp only [S]; omega
  rw [hps]; omega

theorem partitionSpace_ge_starQuad {c' n m : ℕ} (hc' : 1 ≤ c') (hn : 2 ≤ n) :
    120 * (m + 30) ^ 2 + 120 ≤ partitionSpace c' n m := by
  have hpow : 2 * (m + 30) ^ 2 ≤ (2 * (m + 30) ^ 2) ^ c' := by
    calc 2 * (m + 30) ^ 2 = (2 * (m + 30) ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (m + 30) ^ 2) ^ c' := Nat.pow_le_pow_right (by positivity) hc'
  have hsol : 4 * (m + 30) ^ 2 + 4 ≤ Star.starSolverSpace c' m := by
    unfold Star.starSolverSpace; omega
  have hstar : 4 * (m + 30) ^ 2 + 4 ≤ Star.starSpace c' (2 * m + 1) m := by
    unfold Star.starSpace; omega
  have hadd : 20 * (m + 30) ^ 2 + 20 ≤ Add.addSpace c' n m n := by
    unfold Add.addSpace
    have h5 : 5 ≤ 2 * n + 1 := by omega
    calc 20 * (m + 30) ^ 2 + 20 = 5 * (4 * (m + 30) ^ 2 + 4) := by ring
      _ ≤ (2 * n + 1) * (128 * (n + m + 1) + Star.starSpace c' (2 * m + 1) m) :=
          Nat.mul_le_mul h5 (by omega)
  have hlg : 3 ≤ lg n + 2 := by have := lg_pos n; omega
  unfold partitionSpace
  calc 120 * (m + 30) ^ 2 + 120 = 3 * (2 * (20 * (m + 30) ^ 2 + 20)) := by ring
    _ ≤ (lg n + 2) * (2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1)) :=
        Nat.mul_le_mul hlg (by omega)

theorem rounds_word_bounds_of_partitionSpace {c' n' m' k n m h w : ℕ}
    (hc' : 1 ≤ c') (hn2 : 2 ≤ n') (hkn : k * n' ≤ 2 * m') (hnm : n' ≤ m')
    (hn : n' ≤ n) (hm : m' ≤ m) (hk : k < m)
    (hsp : h + partitionSpace c' n m ≤ 2 ^ w) :
    (n' + m' + k * n' + 2) ^ 2 < 2 ^ w ∧
      3 * n' * (m' + k * n' + 2 * k) + 10 < 2 ^ w := by
  have hquad : 120 * (m + 30) ^ 2 + 120 ≤ partitionSpace c' n m :=
    partitionSpace_ge_starQuad hc' (by omega)
  have hexp : 120 * (m + 30) ^ 2 + 120 = 120 * m ^ 2 + 7200 * m + 108120 := by ring
  constructor
  · have hlin : n' + m' + k * n' + 2 ≤ 4 * m + 2 := by omega
    have hsq : (n' + m' + k * n' + 2) ^ 2 ≤ (4 * m + 2) ^ 2 :=
      Nat.pow_le_pow_left hlin 2
    have h4 : (4 * m + 2) ^ 2 = 16 * m ^ 2 + 16 * m + 4 := by ring
    omega
  · have hfac : m' + k * n' + 2 * k ≤ 5 * m := by omega
    have hprod : 3 * n' * (m' + k * n' + 2 * k) ≤ 3 * m * (5 * m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 (le_trans hnm hm)) hfac
    have h15 : 3 * m * (5 * m) = 15 * m ^ 2 := by ring
    omega

/-! ### Pure helpers for empty/nonempty peeled branches -/

private theorem peeledGraph_empty_m {G : Multigraph} {k : ℕ}
    (hempty : peeledVerts G k = ∅) : (peeledGraph G k).m = 0 := by
  unfold peeledGraph Multigraph.m
  rw [Multigraph.inducedSubgraph_edges]
  simp [hempty]

private theorem peeledGraph_empty_isColoring {G : Multigraph} {k : ℕ}
    (hempty : peeledVerts G k = ∅) : (peeledGraph G k).IsColoring k (fun _ => 0) := by
  have hm0 := peeledGraph_empty_m hempty
  refine ⟨⟨fun j hj => by omega, fun i h1 _ => ?_⟩, fun j hj => by omega⟩
  have hset : {j : ℕ | (0 : ℕ) = i} = ∅ := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
  rw [hset]; exact Multigraph.isForest_empty _

private theorem free_split_zero {a n w : ℕ} (hle : a + n ≤ 2 ^ w) :
    Assn.free a (2 ^ w - a) =
      Assn.list a (List.replicate n 0) * Assn.free (a + n) (2 ^ w - (a + n)) := by
  have hsub : 2 ^ w - a = n + (2 ^ w - (a + n)) := by omega
  rw [hsub, Assn.free_add]

private theorem free_split_block {a n w : ℕ} (hle : a + n ≤ 2 ^ w) :
    Assn.free a (2 ^ w - a) ≤
      Assn.block a n * Assn.free (a + n) (2 ^ w - (a + n)) := by
  rw [free_split_zero hle]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block List.length_replicate) le_rfl

private theorem m_le_m_lg_sq (m k : ℕ) : m ≤ m * lg k * lg m ^ 2 := by
  have h1 := lg_pos k; have h2 := lg_pos m
  calc m = m * 1 * (1 * 1) := by ring
    _ ≤ m * lg k * (lg m * lg m) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) (Nat.mul_le_mul h2 h2)
    _ = m * lg k * lg m ^ 2 := by ring

private theorem m_lg_sq_mono {m' m k : ℕ} (hm : m' ≤ m) :
    m' * lg k * lg m' ^ 2 ≤ m * lg k * lg m ^ 2 := by
  have hlg : lg m' ≤ lg m := lg_mono hm
  calc m' * lg k * lg m' ^ 2 = m' * lg k * (lg m' * lg m') := by ring
    _ ≤ m * lg k * (lg m * lg m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (lg k) hm) (Nat.mul_le_mul hlg hlg)
    _ = m * lg k * lg m ^ 2 := by ring

private theorem peeled_violating_length_le {G : Multigraph} {k : ℕ} {S' : List ℕ}
    (hG : G.IsValid) (hk : 1 ≤ k) (hpos : 0 < (peeledCompact G k).n)
    (hnd : S'.Nodup) (hS : (peeledCompact G k).IsViolatingSet k S'.toFinset) :
    S'.length ≤ G.m := by
  have hcomp := lemma_6_1_compact hG hk
  have hnm := (hcomp.2.2.2.2.2.1 hpos).2.2
  have hmle := hcomp.2.2.2.1
  have hcard : S'.toFinset.card ≤ (peeledCompact G k).n := by
    simpa [Finset.card_range] using Finset.card_le_card hS.1
  rw [List.toFinset_card_of_nodup hnd] at hcard
  omega

private theorem seq_unfold_pair (a : ℕ) (xs : List ℕ) :
    Assn.seq a xs = (a ↦ xs.length) * Assn.list (a + 1) xs := rfl

/-! ### Procedure: `partitionPeeled` -/

/-- Continuation of Theorem 2 after `peelGraph` (`1 ≤ k < G.m`): compacts `peeledGraph G k`,
handles `V' = ∅` by extending the empty coloring, and handles `V'.Nonempty` by calling Algorithm 4
(`partitionRounds`) followed by either coloring extension (`extendPeelColoring`) or violating-set
uncompaction (`writeViolatingAnswer`). -/
wram_def partitionPeeled (compactFn roundsFn extendFn writeColFn writeViolFn : ℕ)
    (n, m, k, outAddr, peelBase, h2) {
  recOff := peelBase + (n + n)
  recEdge := (recOff + n) + 1
  eOut := recEdge + m
  keepOut := eOut + (m + m)
  hdr := keepOut + m
  numRem := mem[hdr]
  m' := mem[hdr + 1]
  n' := compactFn(peelBase, eOut, n, m', h2)
  h3 := (h2 + (n + n)) + (m' + m')
  if n' == 0 {
    colAddr := h3
    col'Addr := h3 + m
    _r1 := extendFn(col'Addr, keepOut, m', numRem, recOff, recEdge, colAddr)
    _r2 := writeColFn(colAddr, m, outAddr)
    return h3 + m
  } else {
    col'Addr := h3
    h4 := h3 + m'
    h5 := roundsFn(h2 + n, n', m', k, col'Addr, h4)
    if mem[h4] == 1 {
      colAddr := h5
      _r1 := extendFn(col'Addr, keepOut, m', numRem, recOff, recEdge, colAddr)
      _r2 := writeColFn(colAddr, m, outAddr)
      return h5 + m
    } else {
      sLen := mem[h4 + 1]
      _r3 := writeViolFn(h2, h4 + 2, sLen, outAddr)
      return h5
    }
  }
}

/-- Specification of `partitionPeeled`, consuming the outputs of `peelGraph` and producing
`Assn.seq outAddr out` with `G.IsPartitionAnswer k out`, flow arc bound, and flow debt. -/
def partitionPeeledSpec (w c' : ℕ) (T : Network → ℕ) (Df C₄ : ℕ) : Spec PartitionInput where
  pre := fun x args => ⨆ (outAddr : ℕ) (peelBase : ℕ) (h2 : ℕ),
    let G := x.G
    let k := x.k
    let V' := peeledVerts G k
    let G' := peeledGraph G k
    let prec := peelRecord G k
    ⌜args = [G.n, G.m, k, outAddr, peelBase, h2] ∧
      peelBase = outAddr + (G.m + 2) ∧
      h2 = peelBase + (7 * G.n + 8 * G.m + 6) ∧
      G.IsValid ∧ 1 ≤ k ∧ k < G.m ∧
      outAddr + partitionSpace c' G.n G.m ≤ 2 ^ w ∧
      (G.n + G.m + 2) ^ 2 < 2 ^ w⌝ *
      Assn.list outAddr (List.replicate (G.m + 2) 0) *
      Assn.list peelBase ((List.range G.n).map fun v => if v ∈ V' then 1 else 0) *
      Assn.list (peelBase + 2 * G.n) (recOffsets prec) *
      Assn.list (peelBase + (3 * G.n + 1)) (recEdgesFlat prec) *
      Assn.list (peelBase + (3 * G.n + G.m + 1)) (edgeCells G'.edges) *
      Assn.list (peelBase + (3 * G.n + 3 * G.m + 1)) (keptEdgeIndices G V') *
      (peelBase + (3 * G.n + 4 * G.m + 1) ↦ prec.length) *
      (peelBase + (3 * G.n + 4 * G.m + 2) ↦ G'.m) *
      Assn.free h2 (2 ^ w - h2)
  post := fun x args v => ⨆ (outAddr : ℕ) (peelBase : ℕ) (h2 : ℕ)
      (out : List ℕ) (L : List Network),
    ⌜args = [x.G.n, x.G.m, x.k, outAddr, peelBase, h2] ∧
      outAddr + out.length + 1 ≤ v ∧ v ≤ outAddr + partitionSpace c' x.G.n x.G.m ∧
      x.G.IsPartitionAnswer x.k out ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ 388 * C₄ * (x.G.m * lg x.k * lg x.G.m ^ 2)⌝ *
      Assn.seq outAddr out *
      Assn.free v (2 ^ w - v) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

theorem partitionPeeled_noRand (compactFn roundsFn extendFn writeColFn writeViolFn : ℕ) :
    (partitionPeeled compactFn roundsFn extendFn writeColFn writeViolFn).NoRand := by
  simp [partitionPeeled, Stmt.NoRand]

/-- Constant factor for the non-flow work of `partitionPeeled`. -/
def partitionPeeledWorkConst (C₄' C₅ : ℕ) : ℕ :=
  roundsWorkConst C₄' C₅ + 300

private theorem peeled_cost_empty {C₄' C₅ n m k : ℕ} :
    (45 * n + 80) + (60 * n + 55 * m + 60) + (18 * m + 40) + 120 ≤
      partitionPeeledWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  have hm := m_le_m_lg_sq m k
  have h300 : 300 ≤ partitionPeeledWorkConst C₄' C₅ := by
    unfold partitionPeeledWorkConst; omega
  have h1 : (45 * n + 80) + (60 * n + 55 * m + 60) + (18 * m + 40) + 120 ≤
      300 * (n + m * lg k * lg m ^ 2 + 1) := by omega
  exact le_trans h1 (Nat.mul_le_mul_right _ h300)

private theorem peeled_cost_color {C₄' C₅ n m m' k : ℕ} (hm' : m' ≤ m) :
    (45 * n + 48 * m' + 80) + roundsWorkConst C₄' C₅ * (m' * lg k * lg m' ^ 2) +
      (60 * n + 55 * m + 60) + (18 * m + 40) + 120 ≤
      partitionPeeledWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  have hm := m_le_m_lg_sq m k
  have hmlg := m_lg_sq_mono (k := k) hm'
  have hR : roundsWorkConst C₄' C₅ * (m' * lg k * lg m' ^ 2) ≤
      roundsWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hO : (45 * n + 48 * m' + 80) + (60 * n + 55 * m + 60) + (18 * m + 40) + 120 ≤
      300 * (n + m * lg k * lg m ^ 2 + 1) := by omega
  unfold partitionPeeledWorkConst
  rw [Nat.add_mul]
  omega

private theorem peeled_cost_viol {C₄' C₅ n m m' sLen k : ℕ} (hm' : m' ≤ m) (hs : sLen ≤ m) :
    (45 * n + 48 * m' + 80) + roundsWorkConst C₄' C₅ * (m' * lg k * lg m' ^ 2) +
      (25 * sLen + 40) + 120 ≤
      partitionPeeledWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) := by
  have hm := m_le_m_lg_sq m k
  have hmlg := m_lg_sq_mono (k := k) hm'
  have hR : roundsWorkConst C₄' C₅ * (m' * lg k * lg m' ^ 2) ≤
      roundsWorkConst C₄' C₅ * (n + m * lg k * lg m ^ 2 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hO : (45 * n + 48 * m' + 80) + (25 * sLen + 40) + 120 ≤
      300 * (n + m * lg k * lg m ^ 2 + 1) := by omega
  unfold partitionPeeledWorkConst
  rw [Nat.add_mul]
  omega

/-- Proof that `partitionPeeled` meets `partitionPeeledSpec` in
`partitionPeeledWorkConst C₄' C₅ * (G.n + G.m * lg k * lg G.m ^ 2 + 1)` non-flow steps. -/
theorem partitionPeeled_meets {w c' Df C₄ C₄' C₅ : ℕ} {p : Program} {T : Network → ℕ}
    {f compactFn roundsFn extendFn writeColFn writeViolFn : ℕ}
    (hc' : 1 ≤ c')
    (hp : p.procs[f]? = some (partitionPeeled compactFn roundsFn extendFn writeColFn writeViolFn))
    (hCompact : Meets w p compactFn ((peelCompactProcSpec w).withCost fun x _ =>
      45 * x.1.n + 48 * (x.1.inducedSubgraph x.2).m + 80))
    (hRounds : Meets w p roundsFn ((partitionRoundsSpec w c' T Df C₄).withCost fun x _ =>
      roundsWorkConst C₄' C₅ * (x.G.m * lg x.k * lg x.G.m ^ 2)))
    (hExtend : Meets w p extendFn ((extendPeelColoringSpec w).withCost fun x _ =>
      60 * x.1.n + 55 * x.1.m + 60))
    (hWriteCol : Meets w p writeColFn ((writeColoringAnswerSpec w).withCost fun x _ =>
      18 * x.1.m + 40))
    (hWriteViol : Meets w p writeViolFn ((writeViolatingAnswerSpec w).withCost fun x _ =>
      25 * x.2.2.2.1.length + 40)) :
    Meets w p f ((partitionPeeledSpec w c' T Df C₄).withCost fun x _ =>
      partitionPeeledWorkConst C₄' C₅ * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1)) := by
  sep_enter ⟨G, k⟩ with hpb hh2 hG hk hkm hSpace hWord
  have h2a := lemma_6_1_part2a hG hk
  have hV_sub : peeledVerts G k ⊆ Finset.range G.n := h2a.1
  have hcomp := lemma_6_1_compact hG hk
  set V' := peeledVerts G k
  set G' := peeledGraph G k
  set Gc := peeledCompact G k
  set prec := peelRecord G k
  have hm'_le : G'.m ≤ G.m := inducedSubgraph_m_le G V'
  have hGc_m : Gc.m = G'.m := compactSubgraph_m G V'
  have h2_lt : 2 < 2 ^ w := by
    have : 4 ≤ (G.n + G.m + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ G.n + G.m + 2) 2
    omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hEmptySp : (G.m + 2) + (7 * G.n + 8 * G.m + 6) + 2 * G.n + G.m + 1 ≤
      partitionSpace c' G.n G.m := partitionSpace_ge_peeled_empty
  have hCompactFit : h2 + (2 * G.n + 2 * (G.inducedSubgraph V').m) < 2 ^ w := by
    change h2 + (2 * G.n + 2 * G'.m) < 2 ^ w
    by_cases h0 : V'.card = 0
    · have hm0 : G'.m = 0 := peeledGraph_empty_m (Finset.card_eq_zero.mp h0)
      omega
    · have hsp := partitionSpace_ge_peeled_nonempty (c' := c') (n' := V'.card) (m' := G'.m)
        (k := k) (n := G.n) (m := G.m) (by omega) hcomp.2.2.1 hm'_le (by omega)
      omega
  have houtFit : outAddr + G.m + 2 < 2 ^ w := by omega
  have hGm1 : G.m + 1 < 2 ^ w := by omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hrecOff_eq : recOff = peelBase + 2 * G.n := by omega
  have hrecEdge_eq : recEdge = peelBase + (3 * G.n + 1) := by omega
  have heOut_eq : eOut = peelBase + (3 * G.n + G.m + 1) := by omega
  have hkeepOut_eq : keepOut = peelBase + (3 * G.n + 3 * G.m + 1) := by omega
  have hhdr_eq : hdr = peelBase + (3 * G.n + 4 * G.m + 1) := by omega
  subst hrecOff_eq hrecEdge_eq heOut_eq hkeepOut_eq hhdr_eq
  sep_step; sep_step
  sep_step from (G, V')
  sep_step
  have hh3_eq : h3 = h2 + (2 * G.n + 2 * G'.m) := by omega
  subst hh3_eq
  sep_step
  · -- Branch `n' = 0`: `V' = ∅`
    have hVempty : V' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hm'0 : G'.m = 0 := peeledGraph_empty_m hVempty
    have hcol0 : G'.IsColoring k (fun _ => 0) := peeledGraph_empty_isColoring hVempty
    have hCostE := peeled_cost_empty (C₄' := C₄') (C₅ := C₅) (n := G.n) (m := G.m) (k := k)
    have hfree_eq : h2 + (2 * G.n + 2 * G'.m) + G.m ≤ 2 ^ w := by omega
    sep_apply free_split_zero (a := h2 + (2 * G.n + 2 * G'.m)) (n := G.m) (w := w) hfree_eq
    have hnil : (1 : Assn) = Assn.list (h2 + (2 * G.n + 2 * G'.m) + G.m)
        ((List.range G'.m).map (fun _ => 0)) := by
      rw [hm'0, List.range_zero, List.map_nil, Assn.list_nil]
    sep_step; sep_step
    have hnil' : Assn.list (h2 + (2 * G.n + 2 * G'.m)) (List.replicate G.m 0) =
        Assn.list (h2 + (2 * G.n + 2 * G'.m)) (List.replicate G.m 0) *
          Assn.list (h2 + (2 * G.n + 2 * G'.m) + G.m) ((List.range G'.m).map (fun _ => 0)) := by
      rw [← hnil, mul_one]
    sep_apply hnil'
    sep_step from (G, k, fun _ => 0) with hExtCol
    sep_step from (G, k, extendColoring G V' prec (fun _ => 0)) with hOutLen hOutAns
    sep_step
    sep_exists outAddr, peelBase, h2,
      (1 :: (List.range G.m).map (extendColoring G V' prec (fun _ => 0))), ([] : List Network)
    · simp
    · simp
  · -- Branch `n' ≠ 0`: `V'.Nonempty`
    have hpos : 0 < Gc.n := by change 0 < V'.card; omega
    have hGc_valid : Gc.IsValid := hcomp.1
    have hGc_n_eq : Gc.n = V'.card := rfl
    have hGc_n_le : Gc.n ≤ G.n := hcomp.2.2.1
    have hGc_m_le : Gc.m ≤ G.m := hcomp.2.2.2.1
    have ⟨hGc_n2, hGc_kn, hGc_nm⟩ := hcomp.2.2.2.2.2.1 hpos
    have hSpNonempty := partitionSpace_ge_peeled_nonempty (c' := c') (n' := Gc.n) (m' := Gc.m)
      (k := k) (n := G.n) (m := G.m) (by omega) hGc_n_le hGc_m_le (by omega)
    have ⟨hW1, hW2⟩ := rounds_word_bounds_of_partitionSpace hc' hGc_n2 hGc_kn hGc_nm
      hGc_n_le hGc_m_le hkm hSpace
    have hh4_eq : h2 + (2 * G.n + 2 * G'.m) + G'.m ≤ 2 ^ w := by omega
    sep_apply free_split_block (a := h2 + (2 * G.n + 2 * G'.m)) (n := G'.m) (w := w) hh4_eq
    sep_step; sep_step
    have hh4_def : h4 = h2 + (2 * G.n + 2 * G'.m) + G'.m := by omega
    subst hh4_def
    have hRoundsSp : h2 + (2 * G.n + 2 * G'.m) + G'.m + roundsSpace c' Gc.n Gc.m k ≤ 2 ^ w := by
      omega
    sep_step from (⟨Gc, k⟩ : RoundsInput) with _ _ hh5_lo hh5_hi hbr hLadm hLarcs
    have hLarcsG : arcTotal L ≤ 388 * C₄ * (G.m * lg k * lg G.m ^ 2) :=
      le_trans hLarcs (Nat.mul_le_mul_left _ (m_lg_sq_mono hGc_m_le))
    sep_step
    · -- Sub-branch `tag = 1`: complete coloring of `Gc`, extend to `G`
      rcases hbr with ⟨_, hGc_col, _⟩ | ⟨ht0, _⟩
      · have hG'_col : G'.IsColoring k cOut :=
          (compactSubgraph_isColoring_iff hG V' k cOut).mp hGc_col
        have hCostC := peeled_cost_color (C₄' := C₄') (C₅ := C₅) (n := G.n) (m := G.m)
          (m' := Gc.m) (k := k) hGc_m_le
        have hh5m : h5 + G.m ≤ 2 ^ w := by omega
        sep_apply free_split_zero (a := h5) (n := G.m) (w := w) hh5m
        sep_apply (show Assn.list col'Addr ((List.range Gc.m).map cOut) =
            Assn.list col'Addr ((List.range G'.m).map cOut) by rw [hGc_m])
        sep_step
        sep_step from (G, k, cOut) with hExtCol
        sep_step from (G, k, extendColoring G V' prec cOut) with hOutLen hOutAns
        sep_step
        sep_exists outAddr, peelBase, h2,
          (1 :: (List.range G.m).map (extendColoring G V' prec cOut)), L
      · omega
    · -- Sub-branch `tag ≠ 1`, so `tag = 0`: violating set `sOut` of `Gc`, map back to `G`
      rcases hbr with ⟨ht1, _⟩ | ⟨_, hsNd, hsViol⟩
      · omega
      · have hsLen_le : sOut.length ≤ G.m :=
          peeled_violating_length_le hG hk hpos hsNd hsViol
        have hCostV := peeled_cost_viol (C₄' := C₄') (C₅ := C₅) (n := G.n) (m := G.m)
          (m' := Gc.m) (sLen := sOut.length) (k := k) hGc_m_le hsLen_le
        sep_apply seq_unfold_pair (h2 + (2 * G.n + 2 * G'.m) + G'.m + 1) sOut
        sep_step
        have hadd2 : h2 + (2 * G.n + 2 * G'.m) + G'.m + 1 + 1 =
            h2 + (2 * G.n + 2 * G'.m) + G'.m + 2 := by omega
        rw [hadd2]
        sep_step from (G, V', k, sOut, G.m + 2) with hOutLen hOutAns
        sep_step
        sep_exists outAddr, peelBase, h2,
          (0 :: sOut.map fun u => (compactVerts V').getD u 0), L

/-! ### Module -/

/-- Module containing the post-peeling continuation of Theorem 2. -/
def partitionPeeledMod : Module String := ⟨[
  ("partitionPeeled", fun idx =>
    partitionPeeled (idx "peelCompactProc") (idx "partitionRounds")
      (idx "extendPeelColoring") (idx "writeColoringAnswer") (idx "writeViolatingAnswer"))
]⟩

theorem partitionPeeledMod_noRand : partitionPeeledMod.NoRand := by
  unfold partitionPeeledMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun idx => partitionPeeled_noRand _ _ _ _ _

end Arboricity.Full
