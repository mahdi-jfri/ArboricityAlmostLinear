module

public import Arboricity.Choose.ProgAdjustLoopMath
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec

/-!
# Initializing the `AdjustWeights` lists in `O(n k)` time (Algorithm 3, Lemma 5.11)

This file implements and verifies the data-structure initialization procedures of Lemma 5.11's proof
(Section 5.3):

* `adjustBuildLeafOne`: for a single vertex `v < n`, scans colors `ci = 0, …, k - 1` and pushes
  every color with `chCnt[ci * n + v] = 0` onto `leafStk[v * k ..]`, storing the count in
  `leafLen[v]`. Takes `O(k)` time.
* `adjustBuildLeaf`: runs `adjustBuildLeafOne` for `v = 0, …, n - 1`, establishing `LeafListInv`
  when every `(ci, v)` initially has a parent (`par[ci * n + v] ≤ n`). Takes `O(n k)` time.
* `adjustBuildNeg`: scans `v = 0, …, n - 1` and pushes every vertex with `W_enc[v] < bias` onto
  `negStk`, returning `negTop` and establishing `NegListInv`. Takes `O(n)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Choose

/-! ### `adjustBuildLeafOne` -/

/-- Build the leaf-color stack `leafStk[v * k ..]` and length `leafLen[v]` for one vertex `v`. -/
wram_def adjustBuildLeafOne (chCnt, leafStk, leafLen, v, n, k) {
  base := v * k
  len := 0
  for ci in 0 .. k {
    if mem[chCnt + (ci * n + v)] == 0 {
      mem[leafStk + (base + len)] := ci
      len := len + 1
    }
  }
  mem[leafLen + v] := len
  return 0
}

/-- Named argument bundle for `adjustBuildLeafOneSpec`. -/
structure LeafOneArgs where
  n : ℕ
  k : ℕ
  v : ℕ
  chCnt : List ℕ
  leafStk : List ℕ
  leafLen : List ℕ

/-- Per-vertex slice invariant during `adjustBuildLeafOne` after scanning colors `0 .. ci - 1`. -/
def LeafSliceInv (n k v ci len : ℕ) (chCnt leafStk₀ leafStk : List ℕ) : Prop :=
  ci ≤ k ∧
  leafStk.length = k * n ∧
  len ≤ ci ∧
  (∀ j < len, leafStk.getD (v * k + j) k < ci) ∧
  (∀ j₁ < len, ∀ j₂ < len, j₁ ≠ j₂ →
    leafStk.getD (v * k + j₁) k ≠ leafStk.getD (v * k + j₂) k) ∧
  (∀ c' < ci, (∃ j < len, leafStk.getD (v * k + j) k = c') ↔ chCnt.getD (c' * n + v) 0 = 0) ∧
  (∀ u < n, u ≠ v → ∀ j < k, leafStk.getD (u * k + j) k = leafStk₀.getD (u * k + j) k)

/-- Cost of `adjustBuildLeafOne` on `k` colors. -/
def adjustBuildLeafOneCost (k : ℕ) : ℕ := 50 * k + 35

/-- Specification of `adjustBuildLeafOne` without cost. -/
def adjustBuildLeafOneSpec (w : ℕ) : Spec LeafOneArgs where
  pre := fun x args =>
    ⨆ (chA : ℕ) (lsA : ℕ) (llA : ℕ),
      ⌜args = [chA, lsA, llA, x.v, x.n, x.k] ∧
        1 ≤ x.k ∧ x.v < x.n ∧
        x.chCnt.length = x.k * x.n ∧
        x.leafStk.length = x.k * x.n ∧
        x.leafLen.length = x.n ∧
        x.k * x.n + 2 < 2 ^ w⌝ *
      Assn.list chA x.chCnt *
      Assn.list lsA x.leafStk *
      Assn.list llA x.leafLen
  post := fun x args res =>
    ⨆ (chA : ℕ) (lsA : ℕ) (llA : ℕ) (leafStk' : List ℕ) (leafLen' : List ℕ),
      ⌜args = [chA, lsA, llA, x.v, x.n, x.k] ∧
        res = 0 ∧
        leafLen'.length = x.n ∧
        LeafSliceInv x.n x.k x.v x.k (leafLen'.getD x.v 0) x.chCnt x.leafStk leafStk' ∧
        (∀ u < x.n, u ≠ x.v → leafLen'.getD u 0 = x.leafLen.getD u 0)⌝ *
      Assn.list chA x.chCnt *
      Assn.list lsA leafStk' *
      Assn.list llA leafLen'

private lemma leafSliceInv_init {n k v : ℕ} {chCnt leafStk : List ℕ}
    (hlen : leafStk.length = k * n) :
    LeafSliceInv n k v 0 0 chCnt leafStk leafStk :=
  ⟨Nat.zero_le _, hlen, le_rfl, fun _ h => by omega, fun _ h => by omega,
   fun _ h => by omega, fun _ _ _ _ _ => rfl⟩

private lemma leafSliceInv_step_push {n k v ci len : ℕ} {chCnt leafStk₀ leafStk : List ℕ}
    (hv : v < n) (hci : ci < k)
    (hinv : LeafSliceInv n k v ci len chCnt leafStk₀ leafStk)
    (hzero : chCnt.getD (ci * n + v) 0 = 0) :
    LeafSliceInv n k v (ci + 1) (len + 1) chCnt leafStk₀ (leafStk.set (v * k + len) ci) := by
  rcases hinv with ⟨_, hstk_len, hlen_le, hlt, hinj, hmem, hother⟩
  have hslot_new : v * k + len < leafStk.length := by
    rw [hstk_len]; exact vslot_lt_mul hv (by omega)
  refine ⟨by omega, by simp [hstk_len], by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
    · rw [getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega)]
      have := hlt j hltj; omega
    · rw [getD_set_eq_of_lt hslot_new]; omega
  · intro j₁ hj₁ j₂ hj₂ hne
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h1 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
      · rw [getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega),
            getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega)]
        exact hinj j₁ h1 j₂ h2 hne
      · rw [getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega),
            getD_set_eq_of_lt hslot_new]
        have := hlt j₁ h1; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
      · rw [getD_set_eq_of_lt hslot_new,
            getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega)]
        have := hlt j₂ h2; omega
      · exact absurd rfl hne
  · intro c' hc'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hltc | rfl
    · rw [← hmem c' hltc]
      constructor
      · rintro ⟨j, hj, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
        · rw [getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega)] at heq
          exact ⟨j, hltj, heq⟩
        · rw [getD_set_eq_of_lt hslot_new] at heq; omega
      · rintro ⟨j, hj, heq⟩
        refine ⟨j, by omega, ?_⟩
        rw [getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hv (by omega)) (by omega)]
        exact heq
    · constructor
      · intro _; exact hzero
      · intro _
        refine ⟨len, by omega, getD_set_eq_of_lt hslot_new⟩
  · intro u hu hne j hj
    have hne_slot : v * k + len ≠ u * k + j := fun h =>
      hne (slot_inj (by omega) hj h).1.symm
    rw [getD_set_ne_of_lt (by rw [hstk_len]; exact vslot_lt_mul hu hj) hne_slot]
    exact hother u hu hne j hj

private lemma leafSliceInv_step_skip {n k v ci len : ℕ} {chCnt leafStk₀ leafStk : List ℕ}
    (hci : ci < k)
    (hinv : LeafSliceInv n k v ci len chCnt leafStk₀ leafStk)
    (hnz : chCnt.getD (ci * n + v) 0 ≠ 0) :
    LeafSliceInv n k v (ci + 1) len chCnt leafStk₀ leafStk := by
  rcases hinv with ⟨_, hstk_len, hlen_le, hlt, hinj, hmem, hother⟩
  refine ⟨by omega, hstk_len, by omega, fun j hj => by have := hlt j hj; omega, hinj, ?_, hother⟩
  intro c' hc'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hltc | rfl
  · exact hmem c' hltc
  · constructor
    · rintro ⟨j, hj, heq⟩; have := hlt j hj; omega
    · intro h; exact absurd h hnz

theorem adjustBuildLeafOne_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some adjustBuildLeafOne) :
    Meets w p f ((adjustBuildLeafOneSpec w).withCost fun x _ => adjustBuildLeafOneCost x.k) := by
  sep_enter x with hk hv hch_len hls_len hll_len hkn
  have hvk_lt : x.v * x.k < x.k * x.n := by
    have : x.v * x.k + 0 < x.k * x.n := vslot_lt_mul hv (by omega)
    omega
  have hk_lt : x.k + 2 < 2 ^ w := by
    have : x.k ≤ x.k * x.n := Nat.le_mul_of_pos_right x.k (by omega)
    omega
  sep_step; sep_step
  sep_for
    (fun ci (st : ℕ × List ℕ) =>
      ⟨[chA, lsA, llA, x.v, x.n, x.k, x.v * x.k, st.1, ci],
       LeafSliceInv x.n x.k x.v ci st.1 x.chCnt x.leafStk st.2,
       40 * (x.k - ci : ℤ) + 15,
       [Assn.list chA x.chCnt,
        Assn.list lsA st.2,
        Assn.list llA x.leafLen]⟩)
    with ⟨len, ls⟩
  · have hci : ci < x.k := hhi
    have hstk_len : ls.length = x.k * x.n := hinv.2.1
    have hlen_le : len ≤ ci := hinv.2.2.1
    have hslot_c : ci * x.n + x.v < x.k * x.n := slot_lt_mul hci hv
    have hslot_l : x.v * x.k + len < x.k * x.n := vslot_lt_mul hv (by omega)
    sep_step
    · have hzero : x.chCnt.getD (ci * x.n + x.v) 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcond
      have hnext := leafSliceInv_step_push hv hci hinv hzero
      sep_run
    · have hnz : x.chCnt.getD (ci * x.n + x.v) 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcond
      have hnext := leafSliceInv_step_skip hci hinv hnz
      sep_run
  · have hll_set_len : (x.leafLen.set x.v len).length = x.n := by simp [hll_len]
    have hll_v : (x.leafLen.set x.v len).getD x.v 0 = len :=
      getD_set_eq_of_lt (by omega)
    have hll_other : ∀ u < x.n, u ≠ x.v → (x.leafLen.set x.v len).getD u 0 = x.leafLen.getD u 0 :=
      fun u hu hne => getD_set_ne_of_lt (by omega) hne.symm
    have hslice : LeafSliceInv x.n x.k x.v x.k ((x.leafLen.set x.v len).getD x.v 0) x.chCnt x.leafStk ls := by
      rwa [hll_v]
    sep_run
  · have hinit := leafSliceInv_init (n := x.n) (k := x.k) (v := x.v) (chCnt := x.chCnt) hls_len
    unfold adjustBuildLeafOneCost
    omega

/-! ### `adjustBuildLeaf` -/

/-- Build the per-vertex leaf-color stacks `(leafStk, leafLen)` for all vertices `0, …, n - 1`. -/
wram_def adjustBuildLeaf (oneP : ℕ) (chCnt, leafStk, leafLen, n, k) {
  for v in 0 .. n {
    z := oneP(chCnt, leafStk, leafLen, v, n, k)
    tmp := 0
  }
  return 0
}

/-- Named argument bundle for `adjustBuildLeafSpec`. -/
structure LeafAllArgs where
  n : ℕ
  k : ℕ
  par : List ℕ
  chCnt : List ℕ

/-- Cost of `adjustBuildLeaf` on `(n, k)`. -/
def adjustBuildLeafCost (n k : ℕ) : ℕ := (50 * k + 65) * n + 20

/-- Specification of `adjustBuildLeaf` without cost. Assumes every vertex initially has a parent
in every color (`par[ci * n + v] ≤ n`). -/
def adjustBuildLeafSpec (w : ℕ) : Spec LeafAllArgs where
  pre := fun x args =>
    ⨆ (chA : ℕ) (lsA : ℕ) (llA : ℕ),
      ⌜args = [chA, lsA, llA, x.n, x.k] ∧
        1 ≤ x.k ∧ 1 ≤ x.n ∧
        x.chCnt.length = x.k * x.n ∧
        (∀ ci < x.k, ∀ u < x.n, x.par.getD (ci * x.n + u) (x.n + 1) ≤ x.n) ∧
        x.k * x.n + 2 < 2 ^ w⌝ *
      Assn.list chA x.chCnt *
      Assn.free lsA (x.k * x.n) *
      Assn.free llA x.n
  post := fun x args res =>
    ⨆ (chA : ℕ) (lsA : ℕ) (llA : ℕ) (leafStk : List ℕ) (leafLen : List ℕ),
      ⌜args = [chA, lsA, llA, x.n, x.k] ∧
        res = 0 ∧
        LeafListInv x.n x.k x.par x.chCnt leafStk leafLen⌝ *
      Assn.list chA x.chCnt *
      Assn.list lsA leafStk *
      Assn.list llA leafLen

private def leafAllPrefixInv (n k v : ℕ) (chCnt leafStk leafLen : List ℕ) : Prop :=
  v ≤ n ∧
  leafStk.length = k * n ∧
  leafLen.length = n ∧
  (∀ u < v, leafLen.getD u 0 ≤ k) ∧
  (∀ u < v, ∀ j < leafLen.getD u 0, leafStk.getD (u * k + j) k < k) ∧
  (∀ u < v, ∀ j₁ < leafLen.getD u 0, ∀ j₂ < leafLen.getD u 0, j₁ ≠ j₂ →
    leafStk.getD (u * k + j₁) k ≠ leafStk.getD (u * k + j₂) k) ∧
  (∀ u < v, ∀ ci < k,
    (∃ j < leafLen.getD u 0, leafStk.getD (u * k + j) k = ci) ↔ chCnt.getD (ci * n + u) 0 = 0)

theorem adjustBuildLeaf_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hproc : p.procs[f]? = some (adjustBuildLeaf oneP))
    (hone : Meets w p oneP ((adjustBuildLeafOneSpec w).withCost fun x _ => adjustBuildLeafOneCost x.k)) :
    Meets w p f ((adjustBuildLeafSpec w).withCost fun x _ => adjustBuildLeafCost x.n x.k) := by
  sep_enter x with hk hn hch_len hpar_le hkn
  have hfree_ls : Assn.free lsA (x.k * x.n) = Assn.list lsA (List.replicate (x.k * x.n) 0) := rfl
  have hfree_ll : Assn.free llA x.n = Assn.list llA (List.replicate x.n 0) := rfl
  sep_apply hfree_ls
  sep_apply hfree_ll
  sep_for
    (fun v (st : List ℕ × List ℕ × ℕ × ℕ) =>
      ⟨[chA, lsA, llA, x.n, x.k, v, st.2.2.1, st.2.2.2],
       leafAllPrefixInv x.n x.k v x.chCnt st.1 st.2.1,
       ((50 * x.k + 50 : ℕ) : ℤ) * (x.n - v : ℤ) + 10,
       [Assn.list chA x.chCnt,
        Assn.list lsA st.1,
        Assn.list llA st.2.1]⟩)
    with ⟨ls, ll, z₀, tmp₀⟩
  · rcases hinv with ⟨hv_le, hls_len, hll_len, hlen_le, hlt, hinj, hmem⟩
    have hv : v < x.n := hhi
    sep_step from (⟨x.n, x.k, v, x.chCnt, ls, ll⟩ : LeafOneArgs)
      with hll'_len hslice hll'_other
    have hnext : leafAllPrefixInv x.n x.k (v + 1) x.chCnt leafStk' leafLen' := by
      rcases hslice with ⟨_, hls'_len, hlv_le, hlv_lt, hlv_inj, hlv_mem, hls'_other⟩
      refine ⟨by omega, hls'_len, hll'_len, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
        · rw [hll'_other u (by omega) (by omega)]; exact hlen_le u hltu
        · exact hlv_le
      · intro u hu j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
        · rw [hll'_other u (by omega) (by omega)] at hj
          have hj_k : j < x.k := lt_of_lt_of_le hj (hlen_le u hltu)
          rw [hls'_other u (by omega) (by omega) j hj_k]
          exact hlt u hltu j hj
        · exact hlv_lt j hj
      · intro u hu j₁ hj₁ j₂ hj₂ hne
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
        · rw [hll'_other u (by omega) (by omega)] at hj₁ hj₂
          rw [hls'_other u (by omega) (by omega) j₁ (lt_of_lt_of_le hj₁ (hlen_le u hltu)),
              hls'_other u (by omega) (by omega) j₂ (lt_of_lt_of_le hj₂ (hlen_le u hltu))]
          exact hinj u hltu j₁ hj₁ j₂ hj₂ hne
        · exact hlv_inj j₁ hj₁ j₂ hj₂ hne
      · intro u hu ci hci
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
        · rw [hll'_other u (by omega) (by omega), ← hmem u hltu ci hci]
          constructor <;> (rintro ⟨j, hj, heq⟩; refine ⟨j, hj, ?_⟩)
          · rwa [hls'_other u (by omega) (by omega) j (lt_of_lt_of_le hj (hlen_le u hltu))] at heq
          · rwa [hls'_other u (by omega) (by omega) j (lt_of_lt_of_le hj (hlen_le u hltu))]
        · exact hlv_mem ci hci
    sep_step
    unfold adjustBuildLeafOneCost
    have hmul : (((50 * x.k + 50 : ℕ) : ℤ)) * ((x.n : ℤ) - (v : ℤ)) =
        (((50 * x.k + 50 : ℕ) : ℤ)) * ((x.n : ℤ) - ((v + 1 : ℕ) : ℤ)) +
        (((50 * x.k + 50 : ℕ) : ℤ)) := by push_cast; ring
    have h50 : (((50 * x.k + 50 : ℕ) : ℤ)) = 50 * (x.k : ℤ) + 50 := by push_cast; ring
    have h35 : (((50 * x.k + 35 : ℕ) : ℤ)) = 50 * (x.k : ℤ) + 35 := by push_cast; ring
    linarith only [hmul, h50, h35]
  · rcases hinv with ⟨_, hls_len, hll_len, hlen_le, hlt, hinj, hmem⟩
    have hL : LeafListInv x.n x.k x.par x.chCnt ls ll :=
      ⟨hls_len, hll_len, hlen_le, hlt, hinj, fun u hu ci hci => by
        rw [hmem u hu ci hci]; exact ⟨fun h => ⟨hpar_le ci hci u hu, h⟩, fun h => h.2⟩⟩
    sep_step
  · have hinit : leafAllPrefixInv x.n x.k 0 x.chCnt (List.replicate (x.k * x.n) 0) (List.replicate x.n 0) :=
      ⟨Nat.zero_le _, by simp, by simp, fun _ h => by omega, fun _ h => by omega,
       fun _ h => by omega, fun _ h => by omega⟩
    unfold adjustBuildLeafCost
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]
    have h1 : (((50 * x.k + 65) * x.n + 20 : ℕ) : ℤ) =
        (((50 * x.k + 50 : ℕ) : ℤ)) * (x.n : ℤ) + 15 * (x.n : ℤ) + 20 := by push_cast; ring
    omega

/-! ### `adjustBuildNeg` -/

/-- Build the negative-weight vertex stack `negStk` from biased weights `W_enc`, returning `negTop`. -/
wram_def adjustBuildNeg (wAddr, negStk, n, bias) {
  negTop := 0
  for v in 0 .. n {
    if mem[wAddr + v] < bias {
      mem[negStk + negTop] := v
      negTop := negTop + 1
    }
  }
  return negTop
}

/-- Named argument bundle for `adjustBuildNegSpec`. -/
structure NegBuildArgs where
  n : ℕ
  bias : ℕ
  W_enc : List ℕ

/-- Cost of `adjustBuildNeg` on `n` vertices. -/
def adjustBuildNegCost (n : ℕ) : ℕ := 45 * n + 25

/-- Specification of `adjustBuildNeg` without cost. -/
def adjustBuildNegSpec (w : ℕ) : Spec NegBuildArgs where
  pre := fun x args =>
    ⨆ (wA : ℕ) (nsA : ℕ),
      ⌜args = [wA, nsA, x.n, x.bias] ∧
        x.W_enc.length = x.n + 1 ∧
        x.n + 2 < 2 ^ w ∧
        x.bias < 2 ^ w⌝ *
      Assn.list wA x.W_enc *
      Assn.free nsA x.n
  post := fun x args negTop =>
    ⨆ (wA : ℕ) (nsA : ℕ) (negStk : List ℕ),
      ⌜args = [wA, nsA, x.n, x.bias] ∧
        NegListInv x.n x.bias x.W_enc negStk negTop⌝ *
      Assn.list wA x.W_enc *
      Assn.list nsA negStk

private def negPrefixInv (n bias v top : ℕ) (W_enc negStk : List ℕ) : Prop :=
  v ≤ n ∧
  negStk.length = n ∧
  top ≤ v ∧
  (∀ j < top, negStk.getD j n < v) ∧
  (∀ j₁ < top, ∀ j₂ < top, j₁ ≠ j₂ → negStk.getD j₁ n ≠ negStk.getD j₂ n) ∧
  (∀ u < v, (∃ j < top, negStk.getD j n = u) ↔ W_enc.getD u 0 < bias)

theorem adjustBuildNeg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some adjustBuildNeg) :
    Meets w p f ((adjustBuildNegSpec w).withCost fun x _ => adjustBuildNegCost x.n) := by
  sep_enter x with hW_len hn_w hbias_w
  have hfree : Assn.free nsA x.n = Assn.list nsA (List.replicate x.n 0) := rfl
  sep_apply hfree
  sep_step
  sep_for
    (fun v (st : ℕ × List ℕ) =>
      ⟨[wA, nsA, x.n, x.bias, st.1, v],
       negPrefixInv x.n x.bias v st.1 x.W_enc st.2,
       35 * (x.n - v : ℤ) + 10,
       [Assn.list wA x.W_enc,
        Assn.list nsA st.2]⟩)
    with ⟨top, ns⟩
  · rcases hinv with ⟨hv_le, hns_len, htop_le, hlt, hinj, hmem⟩
    have hv : v < x.n := hhi
    sep_step
    · have hlt_b : x.W_enc.getD v 0 < x.bias := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcond
      have hnext : negPrefixInv x.n x.bias (v + 1) (top + 1) x.W_enc (ns.set top v) := by
        refine ⟨by omega, by simp [hns_len], by omega, ?_, ?_, ?_⟩
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
          · rw [getD_set_ne_of_lt (by omega) (by omega)]; have := hlt j hltj; omega
          · rw [getD_set_eq_of_lt (by omega)]; omega
        · intro j₁ hj₁ j₂ hj₂ hne
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h1 | rfl
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
            · rw [getD_set_ne_of_lt (by omega) (by omega), getD_set_ne_of_lt (by omega) (by omega)]
              exact hinj j₁ h1 j₂ h2 hne
            · rw [getD_set_ne_of_lt (by omega) (by omega), getD_set_eq_of_lt (by omega)]
              have := hlt j₁ h1; omega
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
            · rw [getD_set_eq_of_lt (by omega), getD_set_ne_of_lt (by omega) (by omega)]
              have := hlt j₂ h2; omega
            · exact absurd rfl hne
        · intro u hu
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
          · rw [← hmem u hltu]
            constructor
            · rintro ⟨j, hj, heq⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
              · rw [getD_set_ne_of_lt (by omega) (by omega)] at heq; exact ⟨j, hltj, heq⟩
              · rw [getD_set_eq_of_lt (by omega)] at heq; omega
            · rintro ⟨j, hj, heq⟩
              refine ⟨j, by omega, ?_⟩
              rw [getD_set_ne_of_lt (by omega) (by omega)]; exact heq
          · exact ⟨fun _ => hlt_b, fun _ => ⟨top, by omega, getD_set_eq_of_lt (by omega)⟩⟩
      sep_run
    · have hge_b : ¬ x.W_enc.getD v 0 < x.bias := by
        rw [List.getD_eq_getElem _ _ (by omega)]; omega
      have hnext : negPrefixInv x.n x.bias (v + 1) top x.W_enc ns := by
        refine ⟨by omega, hns_len, by omega, fun j hj => by have := hlt j hj; omega, hinj, ?_⟩
        intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
        · exact hmem u hltu
        · exact ⟨fun ⟨j, hj, heq⟩ => by have := hlt j hj; omega, fun h => absurd h hge_b⟩
      sep_run
  · rcases hinv with ⟨_, hns_len, htop_le, hlt, hinj, hmem⟩
    have hN : NegListInv x.n x.bias x.W_enc ns top := ⟨hns_len, htop_le, hlt, hinj, hmem⟩
    sep_step
  · have hinit : negPrefixInv x.n x.bias 0 0 x.W_enc (List.replicate x.n 0) :=
      ⟨Nat.zero_le _, by simp, le_rfl, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    unfold adjustBuildNegCost
    omega

end Arboricity.Choose
