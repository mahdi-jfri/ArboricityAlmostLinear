module

public import Arboricity.Full.ProgIO
public import Arboricity.Full.ProgTrivial
public import Arboricity.Full.ProgMainDrop
public import Arboricity.Full.ProgMainSearch
public import Arboricity.Flow.EntryDebt

/-!
# Theorem 1: Entry procedure and entry-debt specification (Section 6.5)

This file assembles the full Word-RAM entry procedure `arboricityMain` of **Theorem 1**:

1. Read `G.encode` from address `0` into the heap via `readArboricityInput` (`ProgIO.lean`),
   releasing address `0` as an output buffer of length `2 + 2 * G.m`.
2. If `m = 0`, write `0` at address `0` and return `1` (`a(G) = 0`, empty coloring, no flow calls).
3. Otherwise (`1 ≤ m`):
   * Drop isolated vertices via `mainDropIsolated` (`ProgMainDrop.lean`) in `O(n + m)` time to
     obtain `G' = dropIsolated G` with `n' ≤ 2m` vertices and `m` edges.
   * Initialize the trivial `m`-coloring `1, …, m` via `trivialColorAlloc` (`ProgTrivial.lean`).
   * Run `binarySearch` (`ProgMainSearch.lean`) over `k ∈ {1, …, m}` calling Theorem 2's
     procedure on `G'`, obtaining `a = G.arboricity`, an optimal coloring at `colAddr`, and flow
     debt `Df * flowCost T L` for admissible networks `L` with
     `arcTotal L ≤ 2 * C * G.m * lg G.m ^ 4`.
   * Write `G.arboricity :: (List.range G.m).map c` at address `0` via `writeArboricityAnswer`
     (`ProgIO.lean`) and return `m + 1`.

`arboricityMain_meets` proves `entryDebtSpec` with explicit other-work bound
`300 * (n + m + 1) + (8 * Cp + 240) * (m * lg⁴ m + 1)` and flow debt `Df * flowCost T L`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

/-! ### Total space, work cost, precondition, and postcondition -/

/-- Total memory (in words, starting from address `0`) needed by `arboricityMain` on `G`. -/
def arboricityTotalSpace (c' : ℕ) (G : Multigraph) : ℕ :=
  2 * G.n + 7 * G.m + 4 + binarySearchSpace c' (dropIsolated G).n G.m

/-- Explicit non-flow work cost of `arboricityMain` as a function of the encoded input `G.encode`,
given Theorem 2's other-work constant `Cp`. -/
def arboricityWorkCost (Cp : ℕ) (input : List ℕ) : ℕ :=
  let n := input.getD 0 0
  let m := input.getD 1 0
  300 * (n + m + 1) + (8 * Cp + 240) * (m * lg m ^ 4 + 1)

/-- Input precondition for `arboricityMain` at host word size `w` and solver word-size constant
`c'`. -/
def ArboricityPre (w c' : ℕ) (input : List ℕ) : Prop :=
  ∃ G : Multigraph, input = G.encode ∧ G.IsValid ∧
    arboricityTotalSpace c' G ≤ 2 ^ w ∧
    (G.n + G.m + 2) ^ 2 < 2 ^ w

/-- Output guarantee of `arboricityMain` for `entryDebtSpec`: on any valid multigraph `G` encoded
as `input`, the output satisfies `G.IsArboricityAnswer` and the solved flow networks `L` are
admissible with at most `2 * C * G.m * lg G.m ^ 4` arcs in total. -/
def ArboricityGood (C : ℕ) (input out : List ℕ) (L : List Network) : Prop :=
  ∀ G : Multigraph, input = G.encode → G.IsValid →
    G.IsArboricityAnswer out ∧
    (∀ N ∈ L, N.IsAdmissible) ∧
    arcTotal L ≤ 2 * C * G.m * lg G.m ^ 4

/-! ### Injectivity of `Multigraph.encode` and layout helpers -/

private theorem edgeCells_inj : ∀ {E₁ E₂ : List (ℕ × ℕ)},
    edgeCells E₁ = edgeCells E₂ → E₁ = E₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [edgeCells] at h
  | _ :: _, [], h => by simp [edgeCells] at h
  | (a₁, b₁) :: t₁, (a₂, b₂) :: t₂, h => by
    simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, ht⟩
    rw [edgeCells_inj ht]

/-- `Multigraph.encode` uniquely determines the multigraph. -/
theorem multigraph_encode_inj {G₁ G₂ : Multigraph} (h : G₁.encode = G₂.encode) : G₁ = G₂ := by
  cases G₁ with | mk n₁ e₁ =>
  cases G₂ with | mk n₂ e₂ =>
  simp only [Multigraph.encode, List.cons.injEq] at h
  rcases h with ⟨rfl, _, he⟩
  have he' : edgeCells e₁ = edgeCells e₂ := he
  rw [edgeCells_inj he']

private theorem block_one_eq_iSup (a : ℕ) :
    Assn.block a 1 = ⨆ x : ℕ, (a ↦ x) := by
  ext g c
  simp only [Assn.block, Assn.iSup_apply, Assn.pure_mul_apply]
  constructor
  · rintro ⟨l, hl, hlist⟩
    rcases l with _ | ⟨x, _ | _⟩ <;> simp at hl
    exact ⟨x, by simpa [Assn.list_singleton] using hlist⟩
  · rintro ⟨x, hx⟩
    exact ⟨[x], rfl, by simpa [Assn.list_singleton] using hx⟩

private theorem dropIsolated_n_le_n (G : Multigraph) : (dropIsolated G).n ≤ G.n := by
  have hsub : nonIsolated G ⊆ Finset.range G.n := nonIsolated_subset G
  calc (dropIsolated G).n = (nonIsolated G).card := rfl
    _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n := Finset.card_range G.n

/-! ### Entry procedure -/

/-- Entry procedure `0` of **Theorem 1** (Section 6.5):
reads `G.encode`, handles `m = 0`, drops isolated vertices, initializes the trivial `m`-coloring,
runs binary search with Theorem 2's procedure, and writes `a(G)` and the optimal coloring at
address `0`. -/
wram_def arboricityMain (readIdx dropIdx trivIdx bsIdx writeIdx : ℕ) (len) {
  h0 := len
  h1 := readIdx(0, h0)
  n := mem[h0]
  m := mem[h0 + 1]
  if m == 0 {
    mem[0] := 0
    return 1
  } else {
    eAddr := h0 + 2
    n' := dropIdx(eAddr, n, m, h1)
    outE := h1 + n + n
    colAddr := outE + m + m
    h3 := trivIdx(m, colAddr)
    a := bsIdx(outE, n', m, colAddr, h3)
    outLen := writeIdx(0, a, colAddr, m)
    return outLen
  }
}

theorem arboricityMain_noRand (readIdx dropIdx trivIdx bsIdx writeIdx : ℕ) :
    (arboricityMain readIdx dropIdx trivIdx bsIdx writeIdx).NoRand := by
  simp [arboricityMain, Stmt.NoRand]

/-! ### Entry-debt proof -/

attribute [local irreducible] partitionSpace binarySearchSpace in
/-- **Entry-debt theorem for `arboricityMain`**: given its five verified subroutines, procedure `0`
meets `entryDebtSpec` with explicit non-flow work cost `arboricityWorkCost Cp` and flow debt
`Df * flowCost T L`. -/
theorem arboricityMain_meets {w c' Df C Cp readIdx dropIdx trivIdx bsIdx writeIdx : ℕ}
    {p : Program} {T : Network → ℕ}
    (hp : p.procs[0]? = some (arboricityMain readIdx dropIdx trivIdx bsIdx writeIdx))
    (hread : Meets w p readIdx ((readArboricityInputSpec w).withCost fun G _ => 34 * G.m + 65))
    (hdrop : Meets w p dropIdx ((mainDropIsolatedSpec w).withCost fun G _ =>
      30 * G.n + 110 * G.m + 90))
    (htriv : Meets w p trivIdx ((trivialColorAllocSpec w).withCost fun x _ => 16 * x.1.m + 12))
    (hbs : Meets w p bsIdx ((binarySearchSpec w c' T Df C).withCost fun G _ =>
      (8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1)))
    (hwrite : Meets w p writeIdx ((writeArboricityAnswerSpec w).withCost fun x _ =>
      17 * x.1.m + 30)) :
    Meets w p 0 (entryDebtSpec w (ArboricityPre w c') (arboricityWorkCost Cp)
      (fun L => Df * flowCost T L) (ArboricityGood C)) := by
  sep_enter input with hPre
  rcases hPre with ⟨G, rfl, hG, hTotSpace, hWord⟩
  have hlen : G.encode.length = 2 + 2 * G.m := encode_length G
  have hwork_eq : arboricityWorkCost Cp G.encode =
      300 * (G.n + G.m + 1) + (8 * Cp + 240) * (G.m * lg G.m ^ 4 + 1) := rfl
  have hbs_pos : 1 ≤ binarySearchSpace c' (dropIsolated G).n G.m := by
    unfold binarySearchSpace; omega
  have hTot' : 2 * G.n + 7 * G.m + 4 + binarySearchSpace c' (dropIsolated G).n G.m ≤ 2 ^ w :=
    hTotSpace
  have h4_lt : 4 ≤ (G.n + G.m + 2) ^ 2 := by
    have : (G.n + G.m + 2) ^ 2 = (G.n + G.m) ^ 2 + 4 * (G.n + G.m) + 4 := by ring
    omega
  have h2_lt : 2 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hread_fit : G.encode.length + (2 + 2 * G.m) < 2 ^ w := by omega
  -- `h0 := len`; `h1 := readIdx(0, h0)`
  sep_step
  sep_step from G
  -- `n := mem[h0]`; `m := mem[h0 + 1]`
  sep_step
  sep_step
  -- `if m == 0`
  sep_step
  · -- Case `G.m = 0`
    have hm0 : G.m = 0 := by omega
    have hblk1 : Assn.block 0 (2 + 2 * G.m) ≤ Assn.block 0 1 * Assn.gc :=
      block_shrink (by omega)
    sep_apply hblk1
    sep_apply block_one_eq_iSup 0
    sep_step
    sep_apply (show (0 ↦ 0) = Assn.list 0 [0] by rw [Assn.list_singleton])
    sep_step
    sep_exists [0], ([] : List Network)
    intro G₂ hEnc _
    have hEq : G = G₂ := multigraph_encode_inj hEnc
    subst hEq
    refine ⟨(arboricity_eq_zero_of_m_eq_zero hm0).2, (fun _ hN => by cases hN), by simp [arcTotal]⟩
  · -- Case `1 ≤ G.m`
    have hm1 : 1 ≤ G.m := by omega
    -- `eAddr := h0 + 2`
    sep_step
    -- `n' := dropIdx(eAddr, n, m, h1)`
    have hdrop_fit : G.encode.length + (2 + 2 * G.m) + mainDropIsolatedSpace G.n G.m < 2 ^ w := by
      unfold mainDropIsolatedSpace; omega
    sep_step from G
    -- `outE := h1 + n + n`; `colAddr := outE + m + m`
    have houtE_fit : G.encode.length + (2 + 2 * G.m) + G.n + G.n < 2 ^ w := by omega
    have hcol_fit : G.encode.length + (2 + 2 * G.m) + G.n + G.n + G.m + G.m < 2 ^ w := by omega
    sep_step
    sep_step
    -- `h3 := trivIdx(m, colAddr)`
    have hcol_eq : G.encode.length + (2 + 2 * G.m) + G.n + G.n + G.m + G.m =
        G.encode.length + (2 + 2 * G.m) + mainDropIsolatedSpace G.n G.m := by
      unfold mainDropIsolatedSpace; omega
    have htriv_fit : G.encode.length + (2 + 2 * G.m) + mainDropIsolatedSpace G.n G.m + G.m < 2 ^ w := by
      unfold mainDropIsolatedSpace; omega
    sep_step from (G, G.m)
    -- `a := bsIdx(outE, n', m, colAddr, h3)`
    have h3_space : G.encode.length + (2 + 2 * G.m) + mainDropIsolatedSpace G.n G.m + G.m +
        binarySearchSpace c' (dropIsolated G).n G.m ≤ 2 ^ w := by
      unfold mainDropIsolatedSpace; omega
    have hdrop_word : ((dropIsolated G).n + G.m + 2) ^ 2 < 2 ^ w := by
      have hn' := dropIsolated_n_le_n G
      have hsq : ((dropIsolated G).n + G.m + 2) ^ 2 ≤ (G.n + G.m + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
    sep_step from G with _ hcol hL_adm hL_arcs _
    -- Shrink `Assn.block 0 (2 + 2 * G.m)` to `Assn.block 0 (G.m + 1)`
    sep_apply block_encode_ge_answer 0 G
    -- `outLen := writeIdx(0, a, colAddr, m)`
    have hm_succ_lt : G.m + 1 < 2 ^ w := by omega
    sep_step from (G, c) with _
    -- `return outLen`
    sep_step
    sep_exists (G.arboricity :: (List.range G.m).map c), L
    intro G₂ hEnc _
    have hEq : G = G₂ := multigraph_encode_inj hEnc
    subst hEq
    exact ⟨⟨c, hcol, rfl⟩, hL_adm, hL_arcs⟩

/-! ### Module -/

/-- Entry module placing `arboricityMain` at `mainName`. -/
def arboricityMainMod {ι : Type} (mainName readName dropName trivName bsName writeName : ι) :
    Module ι :=
  ⟨[(mainName, fun idx =>
    arboricityMain (idx readName) (idx dropName) (idx trivName) (idx bsName) (idx writeName))]⟩

theorem arboricityMainMod_noRand {ι : Type}
    (mainName readName dropName trivName bsName writeName : ι) :
    (arboricityMainMod mainName readName dropName trivName bsName writeName).NoRand := by
  unfold arboricityMainMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun idx => arboricityMain_noRand _ _ _ _ _

end Arboricity.Full
