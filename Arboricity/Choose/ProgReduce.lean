module

public import Arboricity.Choose.ProgReduceFormH

/-!
# `ReduceDensity` (Algorithm 1) and Theorem 5

This file implements and verifies `dropRootCopy` and `reduceDensity` (Algorithm 1,
Section 5.1), proving **Theorem 5**: `reduceDensity` meets `reduceDensitySpec`
(`Arboricity/Choose/ProgDefs.lean`) in `O(m + k n)` time.

* `dropRootCopy`: copies a length-prefixed vertex list `r :: A` at `src` into `dst` with the
  leading root `r` removed, writing `Assn.seq dst A` in `O(|A| + 1)` time.
* `reduceDensity`: partitions the allocated heap block `[hp, hp + reduceSpace n m k + rem)` into
  non-overlapping regions and calls `formHAndWeights` (Algorithm 1 lines 1–6), `adjustWeights`
  (Algorithm 3), `choose` (Algorithm 2), and `dropRootCopy` (Algorithm 1 line 9).
* `theorem_5`: composes the explicit-cost specifications of `formHAndWeights`, `adjustWeights`,
  `choose`, and `dropRootCopy` with `isReduceAnswer_of_progAdjustChooseOutput` (Lemma 5.11 and
  Theorem 6) to obtain `Meets w p f ((reduceDensitySpec w).withCost fun x _ =>
  reduceDensityCost K₁ K₂ K₃ K₄ x.G.n x.G.m x.k)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### `dropRootCopy`: dropping the leading root `r` from `Choose`'s output -/

/-- Copy a length-prefixed list `r :: A` at `src` into `dst` with the leading element `r` dropped,
writing `Assn.seq dst A`. Runs in `O(|A| + 1)` time. -/
wram_def dropRootCopy (src, dst) {
  len := mem[src] - 1
  mem[dst] := len
  src2 := src + 2
  dst1 := dst + 1
  for i in 0 .. len {
    mem[dst1 + i] := mem[src2 + i]
  }
  return 0
}

/-- Cost of `dropRootCopy` on a list of length `len`. -/
def dropRootCopyCost (len : ℕ) : ℕ :=
  25 * len + 60

/-- Specification of `dropRootCopy` without cost.
Takes `[src, dst]` owning `Assn.seq src (r :: A) * Assn.free dst (1 + A.length)`, copies `A` as
`Assn.seq dst A` while preserving `Assn.seq src (r :: A)`, and returns `0`. -/
def dropRootCopySpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (r, A) args =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, dst] ∧ 1 < 2 ^ w ∧ src + 2 < 2 ^ w ∧ dst + 1 < 2 ^ w⌝ *
      Assn.seq src (r :: A) *
      Assn.free dst (1 + A.length)
  post := fun (r, A) args res =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, dst] ∧ res = 0⌝ *
      Assn.seq src (r :: A) *
      Assn.seq dst A

private theorem seq_cons_unpack (a r : ℕ) (A : List ℕ) :
    Assn.seq a (r :: A) = (a ↦ A.length + 1) * ((a + 1) ↦ r) * Assn.list (a + 2) A := by
  simp only [Assn.seq, List.length_cons, Assn.list_cons, Nat.add_assoc, mul_assoc]

private theorem free_one_add_unpack (a n : ℕ) :
    Assn.free a (1 + n) = (a ↦ 0) * Assn.list (a + 1) (List.replicate n 0) := by
  rw [Nat.add_comm 1 n, Assn.free, List.replicate_succ, Assn.list_cons]

private theorem set_take_append_replicate (A : List ℕ) {i : ℕ} (hi : i < A.length) :
    (A.take i ++ List.replicate (A.length - i) 0).set i (A[i]'hi) =
      A.take (i + 1) ++ List.replicate (A.length - (i + 1)) 0 := by
  have h1 : (A.take i).length = i := by simp [Nat.le_of_lt hi]
  have hsub : A.length - i = (A.length - (i + 1)) + 1 := by omega
  rw [List.set_append, ite_eq_right (by omega), h1, Nat.sub_self, hsub, List.replicate_succ,
    List.set_cons_zero, List.take_succ_eq_append_getElem hi, List.append_assoc,
    List.singleton_append]

theorem dropRootCopy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some dropRootCopy) :
    Meets w p f ((dropRootCopySpec w).withCost fun x _ => dropRootCopyCost x.2.length) := by
  sep_enter ⟨r, A⟩ with hw1 hsrc2 hdst1
  sep_apply seq_cons_unpack src r A
  sep_apply free_one_add_unpack dst A.length
  sep_step; sep_step; sep_step; sep_step
  sep_for fun i => ⟨[src, dst, A.length, src + 2, dst + 1, i], i ≤ A.length,
      15 * ((A.length : ℤ) - (i : ℤ)) + 10,
      [(src ↦ A.length + 1), ((src + 1) ↦ r), Assn.list (src + 2) A,
       (dst ↦ A.length),
       Assn.list (dst + 1) (A.take i ++ List.replicate (A.length - i) 0)]⟩
  · sep_run
    exact set_take_append_replicate A (by omega)
  · simp only [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_apply (seq_cons_unpack src r A).symm
    have hseq_dst : (dst ↦ A.length) * Assn.list (dst + 1) A = Assn.seq dst A := rfl
    sep_apply hseq_dst
    sep_run
  · unfold dropRootCopyCost; omega

/-! ### `reduceDensity` (Algorithm 1) -/

/-- **Algorithm 1 (`ReduceDensity`, Section 5.1)**: partitions the heap block
`[hp, hp + reduceSpace n m k + rem)` into non-overlapping regions, calls `formHAndWeights`
(lines 1–6), `adjustWeights` (Algorithm 3), `choose` (Algorithm 2), and `dropRootCopy` (line 9),
writing the resulting vertex set `A` at `Assn.seq hp A` and returning `hp + reduceSpace n m k`. -/
wram_def reduceDensity (formHP adjustP chooseP dropP : ℕ)
    (e, n, m, k, t, cAddr, hp) {
  n1 := n + 1
  kn := k * n
  kn2 := kn + kn
  parAddr := hp + n1
  chCntAddr := parAddr + kn
  wAddr := chCntAddr + kn
  jEdgesAddr := wAddr + n1
  jColorsAddr := jEdgesAddr + kn2
  formHScr := jColorsAddr + kn
  adjScr := formHScr + (6 * m + kn + 2 * n + 2)
  chooseHp := adjScr + (kn + 3 * n)
  z := formHP(e, n, m, k, t, cAddr, parAddr, chCntAddr, wAddr, formHScr)
  z := adjustP(parAddr, chCntAddr, wAddr, jEdgesAddr, jColorsAddr, adjScr, n, k, t)
  denom := k * t
  retHp := chooseP(jEdgesAddr, n1, kn, k, n, jColorsAddr, wAddr, denom, chooseHp)
  z := dropP(chooseHp, hp)
  return retHp
}

private theorem free_carve_reduce (hp n m k rem : ℕ) :
    Assn.free hp (reduceSpace n m k + rem) =
      Assn.free hp (n + 1) *
      Assn.free (hp + (n + 1)) (k * n) *
      Assn.free (hp + (n + 1) + k * n) (k * n) *
      Assn.free (hp + (n + 1) + k * n + k * n) (n + 1) *
      Assn.free (hp + (n + 1) + k * n + k * n + (n + 1)) (2 * (k * n)) *
      Assn.free (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n)) (k * n) *
      Assn.free (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n) + k * n)
        (formHScratchSpace n m k) *
      Assn.free (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n) + k * n +
          formHScratchSpace n m k)
        (adjustScratchSpace n k) *
      Assn.free (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n) + k * n +
          formHScratchSpace n m k + adjustScratchSpace n k)
        (chooseSpace (n + 1) (k * n) k + rem) := by
  have hsum : reduceSpace n m k + rem =
      (n + 1) + (k * n + (k * n + ((n + 1) + (2 * (k * n) + (k * n +
        (formHScratchSpace n m k + (adjustScratchSpace n k +
          (chooseSpace (n + 1) (k * n) k + rem)))))))) := by
    unfold reduceSpace formHScratchSpace adjustScratchSpace; omega
  rw [hsum]
  rw [Assn.free_add' hp (n + 1)]
  rw [Assn.free_add' (hp + (n + 1)) (k * n)]
  rw [Assn.free_add' (hp + (n + 1) + k * n) (k * n)]
  rw [Assn.free_add' (hp + (n + 1) + k * n + k * n) (n + 1)]
  rw [Assn.free_add' (hp + (n + 1) + k * n + k * n + (n + 1)) (2 * (k * n))]
  rw [Assn.free_add' (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n)) (k * n)]
  rw [Assn.free_add' (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n) + k * n)
    (formHScratchSpace n m k)]
  rw [Assn.free_add' (hp + (n + 1) + k * n + k * n + (n + 1) + 2 * (k * n) + k * n +
    formHScratchSpace n m k) (adjustScratchSpace n k)]
  simp only [mul_assoc]

private theorem free_split_out (hp n len : ℕ) (hlen : len ≤ n) :
    Assn.free hp (n + 1) =
      Assn.free hp (1 + len) * Assn.free (hp + (1 + len)) (n - len) := by
  have h : n + 1 = (1 + len) + (n - len) := by omega
  rw [h, Assn.free_add']

private theorem drop_root_toFinset {r : ℕ} {A : List ℕ} (hnodup : (r :: A).Nodup) :
    A.Nodup ∧ A.toFinset = (r :: A).toFinset.erase r := by
  rw [List.nodup_cons] at hnodup
  refine ⟨hnodup.2, ?_⟩
  ext v
  simp only [List.mem_toFinset, Finset.mem_erase, List.mem_cons]
  constructor
  · intro hv
    exact ⟨fun h => hnodup.1 (h ▸ hv), Or.inr hv⟩
  · rintro ⟨hne, rfl | hv⟩
    · exact absurd rfl hne
    · exact hv

private theorem reduceDensity_meets {w : ℕ} {p : Program} {f formHP adjustP chooseP dropP : ℕ}
    {K₁ K₂ K₃ K₄ : ℕ}
    (hproc : p.procs[f]? = some (reduceDensity formHP adjustP chooseP dropP))
    (hform : Meets w p formHP ((formHAndWeightsSpec w).withCost fun x _ =>
      K₁ * (x.G.m + x.k * x.G.n + 1)))
    (hadj : Meets w p adjustP ((adjustWeightsSpec w).withCost fun x _ =>
      K₂ * (x.G.m + x.k * x.G.n + 1)))
    (hchoose : Meets w p chooseP ((chooseOutputSpec w).withCost fun x _ =>
      K₃ * (x.input.G.m + x.input.k * x.input.G.n + 1)))
    (hdrop : Meets w p dropP ((dropRootCopySpec w).withCost fun x _ =>
      K₄ * (x.2.length + 1))) :
    Meets w p f ((reduceDensitySpec w).withCost fun x _ =>
      (K₁ + K₂ + 3 * K₃ + K₄ + 160) * (x.G.m + x.k * x.G.n + 1)) := by
  sep_enter x with hG hk ht htn hpart hspace hword
  have hn1 : 1 ≤ x.G.n := by omega
  have hk_le_kn : x.k ≤ x.k * x.G.n := Nat.le_mul_of_pos_right x.k hn1
  have hn_le_kn : x.G.n ≤ x.k * x.G.n := Nat.le_mul_of_pos_left x.G.n hk
  have hmul_t : x.G.m + x.k * x.G.n + 2 * x.k ≤ x.t * (x.G.m + x.k * x.G.n + 2 * x.k) :=
    Nat.le_mul_of_pos_left _ ht
  have h3mul : 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) =
      3 * (x.t * (x.G.m + x.k * x.G.n + 2 * x.k)) := by ring
  have h2kt_le : 2 * (x.k * x.t) ≤ 3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) := by
    have h1 : 2 * (x.k * x.t) = x.t * (2 * x.k) := by ring
    have h2 : x.t * (2 * x.k) ≤ x.t * (x.G.m + x.k * x.G.n + 2 * x.k) :=
      Nat.mul_le_mul_left x.t (by omega)
    omega
  have hw1 : 1 < 2 ^ w := by omega
  have hw10 : 10 < 2 ^ w := by omega
  have h2kt_lt : 2 * (x.k * x.t) < 2 ^ w := by omega
  have hkt_lt : x.k * x.t < 2 ^ w := by omega
  have hkt_pos : 1 ≤ x.k * x.t := Nat.mul_pos hk ht
  have hchooseSp_pos : 6 ≤ chooseSpace (x.G.n + 1) (x.k * x.G.n) x.k := by
    unfold chooseSpace; omega
  have hred_unfold : reduceSpace x.G.n x.G.m x.k =
      6 * x.G.m + 7 * (x.k * x.G.n) + 7 * x.G.n + 4 +
        chooseSpace (x.G.n + 1) (x.k * x.G.n) x.k := rfl
  have h6m_lt : 6 * x.G.m < 2 ^ w := by omega
  have h2n_lt : 2 * x.G.n < 2 ^ w := by omega
  have h3n_lt : 3 * x.G.n < 2 ^ w := by omega
  have hformScr_lt : formHScratchSpace x.G.n x.G.m x.k < 2 ^ w := by
    unfold formHScratchSpace; omega
  have hadjScr_lt : adjustScratchSpace x.G.n x.k < 2 ^ w := by
    unfold adjustScratchSpace; omega
  sep_apply free_carve_reduce hp x.G.n x.G.m x.k x.rem
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  have hchCntAddr_eq : chCntAddr = hp + (x.G.n + 1) + x.k * x.G.n := by
    rw [hchCntAddr, hn1_1, hkn]
  have hjEdgesAddr_eq : jEdgesAddr =
      hp + (x.G.n + 1) + x.k * x.G.n + x.k * x.G.n + (x.G.n + 1) := by
    rw [hjEdgesAddr, hchCntAddr_eq, hn1_1, hkn]
  have hjColorsAddr_eq : jColorsAddr =
      hp + (x.G.n + 1) + x.k * x.G.n + x.k * x.G.n + (x.G.n + 1) + 2 * (x.k * x.G.n) := by
    rw [hjColorsAddr, hjEdgesAddr_eq, hkn]; omega
  have hadjScr_eq : adjScr =
      hp + (x.G.n + 1) + x.k * x.G.n + x.k * x.G.n + (x.G.n + 1) + 2 * (x.k * x.G.n) +
        x.k * x.G.n + formHScratchSpace x.G.n x.G.m x.k := by
    rw [hadjScr, hjColorsAddr_eq, hkn]; unfold formHScratchSpace; omega
  have hchooseHp_eq : chooseHp =
      hp + (x.G.n + 1) + x.k * x.G.n + x.k * x.G.n + (x.G.n + 1) + 2 * (x.k * x.G.n) +
        x.k * x.G.n + formHScratchSpace x.G.n x.G.m x.k + adjustScratchSpace x.G.n x.k := by
    rw [hchooseHp, hadjScr_eq, hkn]; unfold adjustScratchSpace; omega
  have hformScr_fit : jColorsAddr + kn + formHScratchSpace x.G.n x.G.m x.k < 2 ^ w := by
    rw [hjColorsAddr_eq, hkn]; unfold formHScratchSpace; omega
  have hadjScr_fit : adjScr + adjustScratchSpace x.G.n x.k < 2 ^ w := by
    rw [hadjScr_eq]; unfold formHScratchSpace adjustScratchSpace; omega
  have hchoose_end : chooseHp + chooseSpace (x.G.n + 1) (x.k * x.G.n) x.k =
      hp + reduceSpace x.G.n x.G.m x.k := by
    rw [hchooseHp_eq]; unfold reduceSpace formHScratchSpace adjustScratchSpace; omega
  have hchoose_fit : chooseHp + chooseSpace (x.G.n + 1) (x.k * x.G.n) x.k + x.rem < 2 ^ w := by
    rw [hchoose_end]; exact hspace
  -- Call 1: formHAndWeights
  sep_step from (⟨x.G, x.k, x.t, x.c⟩ : ProgFormHArgs) with hrooting
  -- Call 2: adjustWeights
  sep_step from (⟨x.G, x.k, x.t, x.c, par, chCnt, degH⟩ : ProgAdjustArgs)
    with hsteps hterm hpar' hW_len hW_val
  -- Compute denom := k * t
  sep_step
  -- Call 3: Choose on progAdjustChooseInput
  let I : ChooseInput := progAdjustChooseInput hG hk hpart hn1 hsteps hterm hpar'
  have hIG_n : I.G.n = x.G.n + 1 := rfl
  have hIG_m : I.G.m = x.k * x.G.n := progReconnectedGraph_m x.G.n x.k par'
  have hI_k : I.k = x.k := rfl
  have hI_r : I.r = x.G.n := rfl
  have hIG_edges : I.G.edges = progReconnectedEdges x.G.n x.k par' := rfl
  have hI_part : I.G.IsPartialColoring I.k (progReconnectedColor x.G.n) :=
    progReconnectedColor_isPartialColoring hG hk hpart hn1 hsteps hterm hpar'
  have hI_F : ∀ i, 1 ≤ i → i ≤ I.k →
      I.F i = progColorEdges I.G (progReconnectedColor x.G.n) i := fun _ _ _ => rfl
  have hI_W_fit : ∀ v < I.G.n, 3 * W_out.getD v 0 < 2 ^ w :=
    adjustSteps_weight_word_bound hG hk ht htn hsteps hW_val hword
  have hI_choose_fit : chooseHp + chooseSpace I.G.n I.G.m I.k + x.rem < 2 ^ w := by
    rw [hIG_n, hIG_m, hI_k, hchoose_end]; exact hspace
  have hfree_ch : Assn.free chooseHp (chooseSpace (x.G.n + 1) (x.k * x.G.n) x.k + x.rem) =
      Assn.free chooseHp (chooseSpace I.G.n I.G.m I.k + x.rem) := by
    rw [hIG_n, hIG_m, hI_k]
  have hcol_ch : Assn.list jColorsAddr ((List.range (x.k * x.G.n)).map (progReconnectedColor x.G.n)) =
      Assn.list jColorsAddr ((List.range I.G.m).map (progReconnectedColor x.G.n)) := by
    rw [hIG_m]
  sep_apply hfree_ch
  sep_apply hcol_ch
  sep_step from (⟨I, progReconnectedColor x.G.n, W_out, x.k * x.t, x.rem⟩ : ProgChooseArgs)
    with _ _ _ _ hretHp hAnodup hAhead hAchoose
  -- Unpack A_with_r = x.G.n :: A and deduce IsReduceAnswer + A.length ≤ x.G.n
  cases A with
  | nil => simp at hAhead
  | cons rA A_tail =>
    have hrA : rA = x.G.n := by simpa [I, progAdjustChooseInput] using hAhead
    subst hrA
    obtain ⟨hAtail_nodup, hAtail_finset⟩ := drop_root_toFinset hAnodup
    have hreduce_ans : x.G.IsReduceAnswer x.k x.t (x.G.uncolored x.c) A_tail.toFinset := by
      rw [hAtail_finset]
      exact isReduceAnswer_of_progAdjustChooseOutput hG hk hpart hn1 hsteps hterm hpar' hAchoose
    have hAtail_len : A_tail.length ≤ x.G.n := by
      rw [← List.toFinset_card_of_nodup hAtail_nodup]
      calc A_tail.toFinset.card ≤ (Finset.range x.G.n).card := Finset.card_le_card hreduce_ans.1
        _ = x.G.n := Finset.card_range x.G.n
    have hchooseHp2 : chooseHp + 2 < 2 ^ w := by omega
    have hhp1 : hp + 1 < 2 ^ w := by omega
    sep_apply free_split_out hp x.G.n A_tail.length hAtail_len
    -- Call 4: dropRootCopy
    sep_step from (x.G.n, A_tail)
    -- Return retHp
    have hretHp_eq : retHp = hp + reduceSpace x.G.n x.G.m x.k := by
      rw [hretHp, hIG_n, hIG_m, hI_k, hchoose_end]
    have hfree_rem : Assn.free (chooseHp + chooseSpace I.G.n I.G.m I.k) x.rem =
        Assn.free (hp + reduceSpace x.G.n x.G.m x.k) x.rem := by
      rw [hIG_n, hIG_m, hI_k, hchoose_end]
    sep_apply hfree_rem
    have hseq_choose_unpack : Assn.seq chooseHp (x.G.n :: A_tail) =
        (chooseHp ↦ A_tail.length + 1) * ((chooseHp + 1) ↦ x.G.n) *
          Assn.list (chooseHp + 2) A_tail := seq_cons_unpack chooseHp x.G.n A_tail
    sep_apply hseq_choose_unpack
    sep_step
    · -- Cost arithmetic
      have hch_cost : I.G.m + I.k * I.G.n + 1 ≤ 3 * (x.G.m + x.k * x.G.n + 1) := by
        rw [hIG_m, hIG_n, hI_k, Nat.mul_succ]
        omega
      have hdrop_cost : A_tail.length + 1 ≤ x.G.m + x.k * x.G.n + 1 := by omega
      have hK3 : K₃ * (I.G.m + I.k * I.G.n + 1) ≤ (3 * K₃) * (x.G.m + x.k * x.G.n + 1) := by
        calc K₃ * (I.G.m + I.k * I.G.n + 1)
            ≤ K₃ * (3 * (x.G.m + x.k * x.G.n + 1)) := Nat.mul_le_mul_left K₃ hch_cost
          _ = (3 * K₃) * (x.G.m + x.k * x.G.n + 1) := by ring
      have hK4 : K₄ * (A_tail.length + 1) ≤ K₄ * (x.G.m + x.k * x.G.n + 1) :=
        Nat.mul_le_mul_left K₄ hdrop_cost
      have hdist : (K₁ + K₂ + 3 * K₃ + K₄ + 160) * (x.G.m + x.k * x.G.n + 1) =
          K₁ * (x.G.m + x.k * x.G.n + 1) + K₂ * (x.G.m + x.k * x.G.n + 1) +
          (3 * K₃) * (x.G.m + x.k * x.G.n + 1) + K₄ * (x.G.m + x.k * x.G.n + 1) +
          160 * (x.G.m + x.k * x.G.n + 1) := by ring
      have h160 : 160 ≤ 160 * (x.G.m + x.k * x.G.n + 1) := by omega
      omega

/-- Explicit cost of `reduceDensity` (**Theorem 5**) given the cost constants `K₁, K₂, K₃, K₄`
of `formHAndWeights`, `adjustWeights`, `choose`, and `dropRootCopy`. -/
def reduceDensityCost (K₁ K₂ K₃ K₄ n m k : ℕ) : ℕ :=
  (K₁ + K₂ + 3 * K₃ + K₄ + 160) * (m + k * n + 1)

/-- **Theorem 5 (Section 5)**: `reduceDensity` meets
`reduceDensitySpec` with explicit cost
`reduceDensityCost K₁ K₂ K₃ K₄ n m k = (K₁ + K₂ + 3 * K₃ + K₄ + 160) * (m + k * n + 1)`,
returning a vertex set `A` satisfying `G.IsReduceAnswer k t (G.uncolored c) A.toFinset`. -/
theorem theorem_5 {w K₁ K₂ K₃ K₄ : ℕ} {p : Program} {f formHP adjustP chooseP dropP : ℕ}
    (hproc : p.procs[f]? = some (reduceDensity formHP adjustP chooseP dropP))
    (hform : Meets w p formHP ((formHAndWeightsSpec w).withCost fun x _ =>
      K₁ * (x.G.m + x.k * x.G.n + 1)))
    (hadj : Meets w p adjustP ((adjustWeightsSpec w).withCost fun x _ =>
      K₂ * (x.G.m + x.k * x.G.n + 1)))
    (hchoose : Meets w p chooseP ((chooseOutputSpec w).withCost fun x _ =>
      K₃ * (x.input.G.m + x.input.k * x.input.G.n + 1)))
    (hdrop : Meets w p dropP ((dropRootCopySpec w).withCost fun x _ =>
      K₄ * (x.2.length + 1))) :
    Meets w p f ((reduceDensitySpec w).withCost fun x _ =>
      reduceDensityCost K₁ K₂ K₃ K₄ x.G.n x.G.m x.k) :=
  reduceDensity_meets hproc hform hadj hchoose hdrop

/-! ### Module for `reduceDensity` -/

/-- Module containing `dropRootCopy` and `reduceDensity` (depends on `formHMod`, an
`"adjustWeights"` procedure meeting `adjustWeightsSpec`, and a `"choose"` procedure meeting
`chooseOutputSpec`). -/
def reduceDensityMod : Module String :=
  ⟨[("dropRootCopy", fun _ => dropRootCopy),
    ("reduceDensity", fun idx =>
      reduceDensity (idx "formHAndWeights") (idx "adjustWeights")
        (idx "choose") (idx "dropRootCopy"))]⟩

/-- Explicit cost of `reduceDensityMod` given the cost constants `Kadj` of `adjustWeights` and
`Kch` of `choose`: `(Kadj + 3 * Kch + 920) * (m + k * n + 1)`. -/
def reduceDensityModCost (Kadj Kch n m k : ℕ) : ℕ :=
  (Kadj + 3 * Kch + 920) * (m + k * n + 1)

theorem reduceDensityMod_meets {w Kadj Kch : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hm : reduceDensityMod.Placed p idx)
    (hformM : formHMod.Placed p idx) (hcolM : colorAdjMod.Placed p idx)
    (hdegM : reduceInitDegMod.Placed p idx) (hrootM : reduceRootMod.Placed p idx)
    (hadjM : adjMod.Placed p idx) (harrM : arrayMod.Placed p idx)
    (hadjust : Meets w p (idx "adjustWeights") ((adjustWeightsSpec w).withCost fun x _ =>
      Kadj * (x.G.m + x.k * x.G.n + 1)))
    (hchoose : Meets w p (idx "choose") ((chooseOutputSpec w).withCost fun x _ =>
      Kch * (x.input.G.m + x.input.k * x.input.G.n + 1))) :
    Meets w p (idx "reduceDensity") ((reduceDensitySpec w).withCost fun x _ =>
      reduceDensityModCost Kadj Kch x.G.n x.G.m x.k) := by
  have hdropP := hm.get (n := "dropRootCopy") (b := fun _ => dropRootCopy)
    (by simp [reduceDensityMod])
  have hredP := hm.get (n := "reduceDensity")
    (b := fun idx => reduceDensity (idx "formHAndWeights") (idx "adjustWeights")
      (idx "choose") (idx "dropRootCopy")) (by simp [reduceDensityMod])
  have hform := (formHMod_meets hw hformM hcolM hdegM hrootM hadjM harrM).2
  have hdrop : Meets w p (idx "dropRootCopy")
      ((dropRootCopySpec w).withCost fun x _ => 60 * (x.2.length + 1)) :=
    (dropRootCopy_meets hdropP).withCost_mono fun x _ => by unfold dropRootCopyCost; omega
  exact (theorem_5 hredP hform hadjust hchoose hdrop).withCost_mono fun x _ => by
    unfold reduceDensityCost reduceDensityModCost
    have : 700 + Kadj + 3 * Kch + 60 + 160 = Kadj + 3 * Kch + 920 := by omega
    rw [this]

/-! ### Determinism (`NoRand`) of the `ReduceDensity` modules -/

theorem reduceInitDegMod_noRand : reduceInitDegMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [reduceInitDegMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h <;> cases h <;>
    simp [initDegG, initWeights, forRange, forUp, Stmt.NoRand]

theorem reduceRootMod_noRand : reduceRootMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [reduceRootMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h <;> cases h <;>
    simp [rootScanNeigh, rootOneComp, rootOneColor, rootAllColors, forRange, forUp, Stmt.NoRand]

theorem formHMod_noRand : formHMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [formHMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases hmem
  simp [formHAndWeights, Stmt.NoRand]

theorem reduceDensityMod_noRand : reduceDensityMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [reduceDensityMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h <;> cases h <;>
    simp [dropRootCopy, reduceDensity, forRange, forUp, Stmt.NoRand]

end Arboricity.Choose
