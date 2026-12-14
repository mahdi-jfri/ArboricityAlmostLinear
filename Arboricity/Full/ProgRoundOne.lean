module

public import Arboricity.Full.ProgRoundStep3Run
public import Arboricity.Choose.ProgDefs

/-!
# One round of Algorithm 4 (`PartitionRounds`)

This file implements:

* `hasZero (arr, len)`: checks whether a coloring array contains an uncolored edge (`0`), returning
  `1` iff `0 < G.uncolored c`, in `O(m + 1)` time.
* `oneRound (addIdx hasZeroIdx redIdx step3Idx) (eAddr, n, m, k, dAddr, cAddr, t, statusAddr, h)`:
  executes one full round of Algorithm 4 (Section 6.2), calling
  Theorem 4 (`addSpec`), `hasZero`, Theorem 5 (`reduceDensitySpec`), and `step3Run`, combining
  their flow debts and using `oneRound_arcs_le` and `oneRound_work_le`
  (`Arboricity/Full/PartitionBounds.lean`) to bound per-round flow arcs by
  `194 * C₄ * (m * lg k * lg n)` and per-round other work by
  `(198 * C₄' + 4 * C₅ + 1560) * (m * lg k * lg n)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow Arboricity.Add Arboricity.Choose

namespace Arboricity.Full

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.seq a l) := ⟨Assn.noDebt_seq a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-! ### Helper: `hasZero` -/

/-- Return `1` if `arr[0 .. len)` contains `0`, and `0` otherwise. -/
wram_def hasZero (arr, len) {
  found := 0
  for j in 0 .. len {
    x := mem[arr + j]
    if x == 0 {
      found := 1
    }
  }
  return found
}

/-- Specification of `hasZero`: tests `0 ∈ xs` in `O(xs.length + 1)` time. -/
def hasZeroSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args => ⨆ (arr : ℕ),
    ⌜args = [arr, xs.length] ∧ 1 < 2 ^ w⌝ * Assn.list arr xs
  post := fun xs args v => ⨆ (arr : ℕ),
    ⌜args = [arr, xs.length] ∧ v = (if 0 ∈ xs then 1 else 0)⌝ * Assn.list arr xs

theorem hasZero_noRand : hasZero.NoRand := by
  simp [hasZero, forRange, forUp, Stmt.NoRand]

theorem hasZero_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hasZero) :
    Meets w p f ((hasZeroSpec w).withCost fun xs _ => 35 * xs.length + 25) := by
  sep_enter xs with h1
  sep_run
  sep_for (fun j (x : ℕ) =>
    ⟨[arr, xs.length, if 0 ∈ xs.take j then 1 else 0, j, x], j ≤ xs.length,
      20 * (xs.length - j) + 4, [Assn.list arr xs]⟩) with x
  · sep_step
    by_cases hx0 : xs[j]'hhi = 0
    · sep_run
      have hmem : 0 ∈ xs.take (j + 1) :=
        List.mem_take_iff_getElem.mpr ⟨j, by omega, hx0⟩
      simp [hmem]
    · sep_run
      have hiff : 0 ∈ xs.take (j + 1) ↔ 0 ∈ xs.take j := by
        rw [List.mem_take_iff_getElem, List.mem_take_iff_getElem]
        constructor
        · rintro ⟨t, ht, h0⟩
          have htj : t ≠ j := by rintro rfl; exact hx0 h0
          exact ⟨t, by omega, h0⟩
        · rintro ⟨t, ht, h0⟩
          exact ⟨t, by omega, h0⟩
      simp [hiff]
  · rw [List.take_length]
    sep_run

/-- `0 ∈ (List.range G.m).map c` iff `0 < G.uncolored c`. -/
theorem zero_mem_map_range_iff_uncolored_pos (G : Multigraph) (c : ℕ → ℕ) :
    0 ∈ (List.range G.m).map c ↔ 0 < G.uncolored c := by
  unfold Multigraph.uncolored
  simp only [List.mem_map, List.mem_range, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_range]

/-! ### Space, work, and specification for `oneRound` -/

/-- Heap space (in words) required by one round of Algorithm 4. -/
def oneRoundSpace (c' n m k : ℕ) : ℕ :=
  addSpace c' n m n + reduceSpace n m k + step3RunSpace c' n m + 1

/-- Constant factor for the per-round other work of Algorithm 4 (from `oneRound_work_le` with
overhead constant `C₀ = 520`). -/
def oneRoundWorkConst (C₄' C₅ : ℕ) : ℕ :=
  198 * C₄' + 4 * C₅ + 1560

/-- Named input for `oneRound`: the graph `G`, `k`, round index `j`, mathematical state `st`,
and list representation `dList` of `st.D`. -/
structure OneRoundInput where
  G : Multigraph
  k : ℕ
  j : ℕ
  st : RoundState
  dList : List ℕ

/-- Execute one round of Algorithm 4 (Section 6.2). -/
wram_def oneRound (addIdx hasZeroIdx redIdx step3Idx : ℕ)
    (eAddr, n, m, k, dAddr, cAddr, t, statusAddr, h) {
  h1 := addIdx(eAddr, n, m, k, dAddr, cAddr, t, h)
  flag1 := mem[h + 1]
  if flag1 == 1 {
    sLen := mem[h] - 1
    mem[statusAddr] := 2
    mem[statusAddr + 1] := h + 2
    mem[statusAddr + 2] := sLen
    return h1
  } else {
    uncol := hasZeroIdx(cAddr, m)
    if uncol == 0 {
      mem[statusAddr] := 1
      mem[statusAddr + 1] := 0
      mem[statusAddr + 2] := 0
      return h1
    } else {
      h2 := redIdx(eAddr, n, m, k, t, cAddr, h1)
      h3 := step3Idx(eAddr, n, m, k, cAddr, h1, dAddr, t, statusAddr, h2)
      return h3
    }
  }
}

/-- Specification of `oneRound`, without cost. -/
def oneRoundSpec (w c' : ℕ) (T : Network → ℕ) (Df C₄ : ℕ) : Spec OneRoundInput where
  pre := fun x args => ⨆ (eAddr : ℕ) (dAddr : ℕ) (cAddr : ℕ) (statusAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.G.n, x.G.m, x.k, dAddr, cAddr, x.st.t, statusAddr, h] ∧
      x.G.IsValid ∧ 2 ≤ x.G.n ∧ 1 ≤ x.k ∧
      x.k * x.G.n ≤ 2 * x.G.m ∧ x.G.n ≤ x.G.m ∧
      RoundInv x.G x.k x.j x.st ∧ x.j < Nat.clog 2 x.G.n ∧
      x.dList.Nodup ∧ x.dList.toFinset = x.st.D ∧ (∀ v ∈ x.dList, v < x.G.n) ∧
      dAddr + 1 < 2 ^ w ∧
      h + oneRoundSpace c' x.G.n x.G.m x.k ≤ 2 ^ w ∧
      (x.G.n + x.G.m + x.k * x.G.n + 2) ^ 2 < 2 ^ w ∧
      3 * x.G.n * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.seq dAddr x.dList *
      Assn.list cAddr ((List.range x.G.m).map x.st.c) *
      Assn.block statusAddr 3 *
      Assn.free h (2 ^ w - h)
  post := fun x args v => ⨆ (eAddr : ℕ) (dAddr : ℕ) (cAddr : ℕ) (statusAddr : ℕ) (h : ℕ)
      (status : ℕ) (ptr : ℕ) (sLen : ℕ)
      (cNext : ℕ → ℕ) (aOut : List ℕ) (sOut : List ℕ) (res : RoundResult) (L : List Network),
    ⌜args = [eAddr, x.G.n, x.G.m, x.k, dAddr, cAddr, x.st.t, statusAddr, h] ∧
      h ≤ v ∧ v ≤ h + oneRoundSpace c' x.G.n x.G.m x.k ∧
      RoundStepPost x.G x.k x.st status ptr sLen cNext aOut sOut res ∧
      (status = 0 → ptr + 1 < 2 ^ w) ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ 194 * C₄ * (x.G.m * lg x.k * lg x.G.n)⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map cNext) *
      Assn.list statusAddr [status, ptr, sLen] *
      roundPayload status ptr aOut sOut *
      Assn.free v (2 ^ w - v) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

theorem oneRound_noRand (addIdx hasZeroIdx redIdx step3Idx : ℕ) :
    (oneRound addIdx hasZeroIdx redIdx step3Idx).NoRand := by
  simp [oneRound, Stmt.NoRand]

private theorem two_pow_lt_of_lt_clog {j n : ℕ} (h : j < Nat.clog 2 n) : 2 ^ j < n := by
  by_contra hge
  have hle : n ≤ 2 ^ j := Nat.le_of_not_lt hge
  have hclog : Nat.clog 2 n ≤ j := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  omega

private theorem free_split_for_reduce {h1 sp w : ℕ} (h : h1 + sp + 1 ≤ 2 ^ w) :
    Assn.free h1 (2 ^ w - h1) =
      Assn.free h1 (sp + (2 ^ w - 1 - (h1 + sp))) * Assn.free (2 ^ w - 1) 1 := by
  have heq : 2 ^ w - h1 = (sp + (2 ^ w - 1 - (h1 + sp))) + 1 := by omega
  have haddr : h1 + (sp + (2 ^ w - 1 - (h1 + sp))) = 2 ^ w - 1 := by omega
  rw [heq, Assn.free_add, haddr]
  rfl

private theorem free_rejoin_after_reduce {h2 w : ℕ} (h : h2 + 1 ≤ 2 ^ w) :
    Assn.free h2 (2 ^ w - 1 - h2) * Assn.free (2 ^ w - 1) 1 = Assn.free h2 (2 ^ w - h2) := by
  have heq : 2 ^ w - h2 = (2 ^ w - 1 - h2) + 1 := by omega
  have haddr : h2 + (2 ^ w - 1 - h2) = 2 ^ w - 1 := by omega
  rw [heq, Assn.free_add, haddr]
  rfl

private theorem uncolored_congr {G : Multigraph} {c₁ c₁' : ℕ → ℕ}
    (h : ∀ j < G.m, c₁' j = c₁ j) : G.uncolored c₁' = G.uncolored c₁ := by
  unfold Multigraph.uncolored
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hc⟩; exact ⟨hj, by rw [← h j hj]; exact hc⟩
  · rintro ⟨hj, hc⟩; exact ⟨hj, by rw [h j hj]; exact hc⟩

private theorem isPartialColoring_congr {G : Multigraph} {k : ℕ} {c₁ c₁' : ℕ → ℕ}
    (h : ∀ j < G.m, c₁' j = c₁ j) (hc : G.IsPartialColoring k c₁) :
    G.IsPartialColoring k c₁' := by
  refine ⟨fun j hj => by rw [h j hj]; exact hc.1 j hj, fun col h1 hk => ?_⟩
  intro u steps hcyc
  refine hc.2 col h1 hk u steps ⟨?_, hcyc.2⟩
  have hwalk : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
      G.IsWalk {j | c₁' j = col} a st b → G.IsWalk {j | c₁ j = col} a st b := by
    intro a b st hw
    induction hw with
    | nil a => exact .nil a
    | cons he hj _ ih =>
      refine .cons ?_ hj ih
      simp only [Set.mem_ofPred_eq] at he ⊢
      rw [← h _ hj.lt_m]; exact he
  exact hwalk hcyc.1

private theorem isAddAnswer_inr_congr {G : Multigraph} {k : ℕ} {D : Finset ℕ} {t : ℕ}
    {c₁ c₁' : ℕ → ℕ} (h : ∀ j < G.m, c₁' j = c₁ j)
    (hans : G.IsAddAnswer k D t (.inr c₁)) : G.IsAddAnswer k D t (.inr c₁') := by
  refine ⟨⟨isPartialColoring_congr h hans.1.1, fun j hj hnotD => ?_⟩, ?_, ?_⟩
  · rw [h j hj]; exact hans.1.2 j hj hnotD
  · rw [uncolored_congr h]; exact hans.2.1
  · intro hcond; rw [uncolored_congr h]; exact hans.2.2 hcond

private theorem oneRound_overhead_le {n m : ℕ} :
    90 * n + 195 * m + 520 ≤ roundOverheadBound 520 n m := by
  unfold roundOverheadBound; omega

theorem oneRound_meets {w c' Df C₄ C₄' C₅ : ℕ} {p : Program} {T : Network → ℕ}
    {f addIdx hasZeroIdx redIdx step3Idx : ℕ}
    (hp : p.procs[f]? = some (oneRound addIdx hasZeroIdx redIdx step3Idx))
    (hadd : Meets w p addIdx ((addSpec w c' T Df C₄).withCost fun x _ =>
      addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length))
    (hzero : Meets w p hasZeroIdx ((hasZeroSpec w).withCost fun xs _ => 35 * xs.length + 25))
    (hred : Meets w p redIdx ((reduceDensitySpec w).withCost fun x _ =>
      reduceWorkBound C₅ x.G.n x.G.m x.k))
    (hstep3 : Meets w p step3Idx ((step3RunSpec w c' T Df C₄).withCost fun x _ =>
      step3RunCost C₄' x)) :
    Meets w p f ((oneRoundSpec w c' T Df C₄).withCost fun x _ =>
      oneRoundWorkConst C₄' C₅ * (x.G.m * lg x.k * lg x.G.n)) := by
  sep_enter ⟨G, k, j, st, dList⟩ with
    hG hn2 hk1 hkn hnm hinv hj_clog hdNd hdFin hdLt hd1 hSpace hWord hWordRed
  have hn1 : 1 ≤ G.n := by omega
  have ht_pos : 1 ≤ st.t := by rw [hinv.t_eq]; exact Nat.one_le_pow j 2 (by decide)
  have ht_lt : st.t < G.n := by rw [hinv.t_eq]; exact two_pow_lt_of_lt_clog hj_clog
  have hd_card : dList.length = st.D.card := by
    rw [← List.toFinset_card_of_nodup hdNd, hdFin]
  have hd_le_n : dList.length ≤ G.n := by
    rw [hd_card]
    simpa [Finset.card_range] using Finset.card_le_card hinv.D_sub
  have htd : st.t * dList.length ≤ 48 * G.n * lg k := by
    rw [hd_card]; exact hinv.t_mul_D_le
  have hWord_t : (G.n + G.m + k * st.t + 2) ^ 2 < 2 ^ w := by
    have h1 : G.n + G.m + k * st.t + 2 ≤ G.n + G.m + k * G.n + 2 := by
      have : k * st.t ≤ k * G.n := Nat.mul_le_mul_left k (le_of_lt ht_lt)
      omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h1 2) hWord
  have h2_lt : 2 < 2 ^ w := by
    have : 4 ≤ (G.n + G.m + k * st.t + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega : 2 ≤ G.n + G.m + k * st.t + 2) 2
    omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hAddSp1 : h + addSpace c' G.n G.m dList.length ≤ 2 ^ w := by
    have hm := addSpace_mono (c' := c') (n₁ := G.n) (m₁ := G.m) le_rfl le_rfl hd_le_n
    unfold oneRoundSpace at hSpace; omega
  have hColorOff : G.IsColoringOff k st.c dList.toFinset := by
    rw [hdFin]; exact hinv.coloring_off
  have hWorkTot :
      addWorkBound C₄' G.n G.m k st.t dList.length + reduceWorkBound C₅ G.n G.m k +
        addWorkBound C₄' G.n G.m k st.t dList.length + roundOverheadBound 520 G.n G.m ≤
        oneRoundWorkConst C₄' C₅ * (G.m * lg k * lg G.n) := by
    unfold oneRoundWorkConst
    exact oneRound_work_le hn2 hkn hnm htd le_rfl le_rfl le_rfl
  have hArcTot :
      addArcsBound C₄ G.n G.m k st.t dList.length + addArcsBound C₄ G.n G.m k st.t dList.length ≤
        194 * C₄ * (G.m * lg k * lg G.n) :=
    oneRound_arcs_le hkn htd le_rfl le_rfl le_rfl
  -- Step 1: call Theorem 4 (`addIdx`)
  sep_step from (⟨G, k, dList, st.c, st.t⟩ : AddInput) with
    hh1_lo hh1_hi hans1 hout1 hc₁_agree hL1_adm hL1_arcs
  have hh1_le : h1 ≤ h + addSpace c' G.n G.m G.n := by
    have hm := addSpace_mono (c' := c') (n₁ := G.n) (m₁ := G.m) le_rfl le_rfl hd_le_n; omega
  cases res with
  | inl S =>
    obtain ⟨sList, hsNd, hsFin, rfl⟩ := hout1
    sep_apply seq_addOut_inl
    sep_apply block_three_eq statusAddr
    have hs_pos : 2 ≤ sList.length := by
      have h2s := hans1.2.1
      rw [← hsFin, List.toFinset_card_of_nodup hsNd] at h2s
      exact h2s
    have hh2_lt : h + 2 < 2 ^ w := by simp only [List.length_cons] at hh1_lo; omega
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hstep : RoundStep G k st (.inl (.inl S)) :=
      RoundStep.stop_violating (by rwa [← hdFin])
    have hpost : RoundStepPost G k st 2 (h + 2) sList.length c₁ [] sList (.inl (.inl S)) :=
      ⟨hstep, Or.inr (Or.inr ⟨rfl, S, rfl, hsNd, hsFin, rfl⟩)⟩
    sep_apply (roundPayload_two (h + 2) [] sList).symm
    sep_step
    sep_exists eAddr, dAddr, cAddr, statusAddr, h,
      2, (h + 2), sList.length, c₁, [], sList, (.inl (.inl S) : RoundResult), L
    · have hov := oneRound_overhead_le (n := G.n) (m := G.m)
      omega
    · unfold oneRoundSpace; omega
    · unfold addArcsBound at hArcTot; omega
  | inr c₁_math =>
    rcases hout1 with rfl
    sep_apply seq_addOut_inr h
    sep_step; sep_step
    have hc₁_eq : ∀ idx < G.m, c₁ idx = c₁_math idx := hc₁_agree c₁_math rfl
    have hans1' : G.IsAddAnswer k st.D st.t (.inr c₁) := by
      rw [← hdFin]; exact isAddAnswer_inr_congr hc₁_eq hans1
    -- Check whether any edge stays uncolored
    have hlen_c : ((List.range G.m).map c₁).length = G.m := by simp
    sep_step from ((List.range G.m).map c₁)
    by_cases hu0 : G.uncolored c₁ = 0
    · have hnot0 : 0 ∉ (List.range G.m).map c₁ := by
        rw [zero_mem_map_range_iff_uncolored_pos]; omega
      have huncol_eq : (if 0 ∈ (List.range G.m).map c₁ then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hnot0
      rw [huncol_eq] at huncol
      subst huncol
      sep_apply block_three_eq statusAddr
      sep_step; sep_step; sep_step; sep_step
      have hstep : RoundStep G k st (.inl (.inr c₁)) :=
        RoundStep.stop_coloring hans1' hu0
      have hpost : RoundStepPost G k st 1 0 0 c₁ [] [] (.inl (.inr c₁)) :=
        ⟨hstep, Or.inr (Or.inl ⟨rfl, c₁, rfl, fun _ _ => rfl⟩)⟩
      sep_apply (show (h ↦ 1) = (h ↦ 1) * roundPayload 1 0 [] [] by
        rw [roundPayload_one, mul_one])
      sep_step
      sep_exists eAddr, dAddr, cAddr, statusAddr, h,
        1, 0, 0, c₁, [], [], (.inl (.inr c₁) : RoundResult), L
      · have hov := oneRound_overhead_le (n := G.n) (m := G.m)
        omega
      · unfold oneRoundSpace; omega
      · unfold addArcsBound at hArcTot; omega
    · have hu_pos : 0 < G.uncolored c₁ := by omega
      have h0mem : 0 ∈ (List.range G.m).map c₁ :=
        (zero_mem_map_range_iff_uncolored_pos G c₁).mpr hu_pos
      have huncol_eq : (if 0 ∈ (List.range G.m).map c₁ then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd h0mem h
      rw [huncol_eq] at huncol
      subst huncol
      sep_step
      -- Step 2: call Theorem 5 (`ReduceDensity`)
      have hred_fit : h1 + reduceSpace G.n G.m k + 1 ≤ 2 ^ w := by
        unfold oneRoundSpace at hSpace; omega
      have hred_rem : h1 + reduceSpace G.n G.m k + (2 ^ w - 1 - (h1 + reduceSpace G.n G.m k)) < 2 ^ w := by
        omega
      have hred_word : 3 * st.t * (G.m + k * G.n + 2 * k) + 10 < 2 ^ w := by
        have h1' : 3 * st.t * (G.m + k * G.n + 2 * k) ≤ 3 * G.n * (G.m + k * G.n + 2 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (le_of_lt ht_lt))
        omega
      have hc₁_part : G.IsPartialColoring k c₁ := hans1'.1.1
      have ht_le_n : st.t ≤ G.n := le_of_lt ht_lt
      sep_apply free_split_for_reduce (h1 := h1) (sp := reduceSpace G.n G.m k) (w := w) hred_fit
      sep_step from (⟨G, k, st.t, c₁, 2 ^ w - 1 - (h1 + reduceSpace G.n G.m k)⟩ : ProgReduceArgs) with
        haNd hredAns
      sep_apply free_rejoin_after_reduce (h2 := h1 + reduceSpace G.n G.m k) (w := w) hred_fit
      have haLt : ∀ v ∈ A, v < G.n := fun v hv =>
        Finset.mem_range.mp (hredAns.1 (List.mem_toFinset.mpr hv))
      have hh1_plus1 : h1 + 1 < 2 ^ w := by
        have hred_pos : 1 ≤ reduceSpace G.n G.m k := by unfold reduceSpace; omega
        omega
      have hStep3Fit : h1 + reduceSpace G.n G.m k + step3RunSpace c' G.n G.m ≤ 2 ^ w := by
        unfold oneRoundSpace at hSpace; omega
      -- Step 3: call `step3Run`
      sep_step from (⟨G, k, st, dList, c₁, A⟩ : Step3RunInput) with
        hh3_lo hh3_hi hstep3Post hptr1 hL2_adm hL2_arcs
      rename' L => L₁
      rename' L_1 => L₂
      have hL_adm : ∀ N ∈ L₁ ++ L₂, N.IsAdmissible := by
        intro N hN
        rcases List.mem_append.mp hN with hN1 | hN2
        · exact hL1_adm N hN1
        · exact hL2_adm N hN2
      have hL_arcs : arcTotal (L₁ ++ L₂) ≤ 194 * C₄ * (G.m * lg k * lg G.n) := by
        rw [arcTotal_append]
        unfold addArcsBound at hArcTot hL2_arcs
        omega
      sep_step
      sep_exists eAddr, dAddr, cAddr, statusAddr, h,
        status, ptr, sLen, cNext, aOut, sOut, res, (L₁ ++ L₂)
      · rw [flowCost_append, Nat.mul_add, Nat.cast_add]
        unfold step3RunCost; dsimp only
        have hov := oneRound_overhead_le (n := G.n) (m := G.m)
        omega
      · unfold oneRoundSpace; omega

/-! ### Module -/

/-- Module containing `hasZero` and `oneRound`. -/
def roundOneMod : Module String := ⟨[
  ("hasZero", fun _ => hasZero),
  ("oneRound", fun idx => oneRound (idx "addVerts") (idx "hasZero") (idx "reduceDensity") (idx "step3Run"))
]⟩

theorem roundOneMod_noRand : roundOneMod.NoRand := by
  unfold roundOneMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun _ => hasZero_noRand
  · exact fun idx => oneRound_noRand _ _ _ _

end Arboricity.Full
