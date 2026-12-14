module

public import Arboricity.Choose.ProgAdjustLoopMath
public import Arboricity.Choose.ProgColorAdj
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec

/-!
# Reconnection to `r` and weight unbiasing for `AdjustWeights` (Algorithm 3, lines 10–14)

This file implements and verifies the final `O(n k)` pass of Algorithm 3 (`AdjustWeights`,
Section 5.3, proof of Lemma 5.11):

* `adjustReconnectOne`: for one color `ci < k`, scans `v = 0, …, n - 1`, replaces isolated parents
  `n + 1` by `n` in `par`, writes edge `(v, p)` to `eJ`, and writes color `ci + 1` to `cJ`.
* `adjustReconnectAll`: runs `adjustReconnectOne` for `ci = 0, …, k - 1`, producing
  `par' = progReconnectPar n par`, `edgeCells (progReconnectedEdges n k par')`, and
  `(List.range (k * n)).map (progReconnectedColor n)` in `O(n k)` time.
* `adjustUnbiasWeights`: subtracts `bias = 2 * k * t` in place from `W_enc[0 .. n]` in `O(n)` time,
  producing nonnegative integer weights `W_out` ready for Algorithm 2 (`Choose`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Pure list helpers for reconnection and unbiasing -/

private lemma progReconnectedColor_slot {n ci v : ℕ} (hv : v < n) :
    progReconnectedColor n (ci * n + v) = ci + 1 := by
  unfold progReconnectedColor
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]

private lemma progReconnectPar_length (n : ℕ) (par : List ℕ) :
    (progReconnectPar n par).length = par.length := by
  simp [progReconnectPar]

private lemma progReconnectPar_getD {n : ℕ} {par : List ℕ} {idx : ℕ} (hidx : idx < par.length) :
    (progReconnectPar n par).getD idx n =
      if par.getD idx (n + 1) = n + 1 then n else par.getD idx (n + 1) := by
  rw [List.getD_eq_getElem _ _ (by simp [progReconnectPar, hidx]),
      List.getD_eq_getElem par (n + 1) hidx]
  simp [progReconnectPar]

private lemma edgeCells_progReconnectedEdges_eq {n k : ℕ} {par' eJ : List ℕ}
    (hlen : eJ.length = 2 * (k * n))
    (heven : ∀ ci < k, ∀ v < n, eJ.getD ((ci * n + v) + (ci * n + v)) 0 = v)
    (hodd : ∀ ci < k, ∀ v < n,
      eJ.getD ((ci * n + v) + (ci * n + v) + 1) 0 = par'.getD (ci * n + v) n) :
    eJ = edgeCells (progReconnectedEdges n k par') := by
  have hlen_rhs : (edgeCells (progReconnectedEdges n k par')).length = 2 * (k * n) := by
    rw [length_edgeCells, progReconnectedEdges_length]
  apply List.ext_getElem (by omega)
  intro i hi₁ hi₂
  have hi : i < 2 * (k * n) := by omega
  let j := i / 2
  have hj : j < k * n := by omega
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, Nat.mul_zero] at hj; omega
  let ci := j / n
  let v := j % n
  have hci : ci < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hv : v < n := Nat.mod_lt j hn_pos
  have hjeq : ci * n + v = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j n
  have hj_len : j < (progReconnectedEdges n k par').length := by
    rw [progReconnectedEdges_length]; exact hj
  have hget_edge : (progReconnectedEdges n k par')[j]'hj_len = (v, par'.getD j n) := by
    have h := progReconnectedEdges_getElem? par' hci hv
    rw [hjeq, List.getElem?_eq_getElem hj_len, Option.some.injEq] at h
    exact h
  rcases Nat.even_or_odd i with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hqj : q = j := by omega
    subst hqj
    have hi_eq : i = (ci * n + v) + (ci * n + v) := by omega
    have hlhs : eJ[i]'hi₁ = v := by
      rw [← List.getD_eq_getElem eJ 0 hi₁, hi_eq]; exact heven ci hci v hv
    have hrhs : (edgeCells (progReconnectedEdges n k par'))[i]'hi₂ = v := by
      have he := edgeCells_getElem_even (E := progReconnectedEdges n k par') hj_len
      rw [hget_edge] at he
      simpa [hq] using he
    rw [hlhs, hrhs]
  · have hqj : q = j := by omega
    subst hqj
    have hi_eq : i = (ci * n + v) + (ci * n + v) + 1 := by omega
    have hlhs : eJ[i]'hi₁ = par'.getD j n := by
      rw [← List.getD_eq_getElem eJ 0 hi₁, hi_eq, ← hjeq]; exact hodd ci hci v hv
    have hrhs : (edgeCells (progReconnectedEdges n k par'))[i]'hi₂ = par'.getD j n := by
      have ho := edgeCells_getElem_odd (E := progReconnectedEdges n k par') hj_len
      rw [hget_edge] at ho
      have hq2 : 2 * j + 1 = j + j + 1 := by omega
      simpa [hq, hq2] using ho
    rw [hlhs, hrhs]

private lemma colors_progReconnected_eq {n k : ℕ} {cJ : List ℕ}
    (hlen : cJ.length = k * n)
    (hcol : ∀ ci < k, ∀ v < n, cJ.getD (ci * n + v) 0 = ci + 1) :
    cJ = (List.range (k * n)).map (progReconnectedColor n) := by
  apply List.ext_getElem (by simp [hlen])
  intro j hj₁ hj₂
  have hjm : j < k * n := by omega
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, Nat.mul_zero] at hjm; omega
  let ci := j / n
  let v := j % n
  have hci : ci < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hv : v < n := Nat.mod_lt j hn_pos
  have hjeq : ci * n + v = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j n
  have h1 : cJ[j]'hj₁ = ci + 1 := by
    rw [← List.getD_eq_getElem cJ 0 hj₁, ← hjeq]; exact hcol ci hci v hv
  have h2 : ((List.range (k * n)).map (progReconnectedColor n))[j]'hj₂ = ci + 1 := by
    rw [List.getElem_map, List.getElem_range, ← hjeq, progReconnectedColor_slot hv]
  exact h1.trans h2.symm

/-! ### `adjustReconnectOne` -/

/-- For one color `ci < k`, reconnect isolated vertices (`par[ci * n + v] == n + 1`) to `r = n`
and emit their edges into `eJ` and colors into `cJ`. -/
wram_def adjustReconnectOne (par, eJ, cJ, ci, n) {
  base := ci * n
  for v in 0 .. n {
    idx := base + v
    p := mem[par + idx]
    isIso := p == n + 1
    p := p - isIso
    mem[par + idx] := p
    mem[eJ + (idx + idx)] := v
    mem[eJ + (idx + idx + 1)] := p
    mem[cJ + idx] := ci + 1
  }
  return 0
}

/-- Named argument bundle for `adjustReconnectOneSpec`. -/
structure ReconOneArgs where
  n : ℕ
  k : ℕ
  ci : ℕ
  par : List ℕ
  eJ : List ℕ
  cJ : List ℕ

/-- Per-color loop invariant for `adjustReconnectOne` after processing `0 .. v - 1`. -/
def ReconOneInv (x : ReconOneArgs) (v : ℕ) (par' eJ' cJ' : List ℕ) : Prop :=
  v ≤ x.n ∧
  par'.length = x.k * x.n ∧
  eJ'.length = 2 * (x.k * x.n) ∧
  cJ'.length = x.k * x.n ∧
  (∀ u < v,
    par'.getD (x.ci * x.n + u) x.n =
      (if x.par.getD (x.ci * x.n + u) (x.n + 1) = x.n + 1 then x.n
       else x.par.getD (x.ci * x.n + u) (x.n + 1)) ∧
    eJ'.getD ((x.ci * x.n + u) + (x.ci * x.n + u)) 0 = u ∧
    eJ'.getD ((x.ci * x.n + u) + (x.ci * x.n + u) + 1) 0 = par'.getD (x.ci * x.n + u) x.n ∧
    cJ'.getD (x.ci * x.n + u) 0 = x.ci + 1) ∧
  (∀ u, v ≤ u → u < x.n →
    par'.getD (x.ci * x.n + u) (x.n + 1) = x.par.getD (x.ci * x.n + u) (x.n + 1)) ∧
  (∀ c' < x.k, c' ≠ x.ci → ∀ u < x.n,
    par'.getD (c' * x.n + u) (x.n + 1) = x.par.getD (c' * x.n + u) (x.n + 1) ∧
    eJ'.getD ((c' * x.n + u) + (c' * x.n + u)) 0 = x.eJ.getD ((c' * x.n + u) + (c' * x.n + u)) 0 ∧
    eJ'.getD ((c' * x.n + u) + (c' * x.n + u) + 1) 0 = x.eJ.getD ((c' * x.n + u) + (c' * x.n + u) + 1) 0 ∧
    cJ'.getD (c' * x.n + u) 0 = x.cJ.getD (c' * x.n + u) 0)

/-- Cost of `adjustReconnectOne` on `n` vertices. -/
def adjustReconnectOneCost (n : ℕ) : ℕ := 75 * n + 25

/-- Specification of `adjustReconnectOne` without cost. -/
def adjustReconnectOneSpec (w : ℕ) : Spec ReconOneArgs where
  pre := fun x args =>
    ⨆ (parA : ℕ) (eJA : ℕ) (cJA : ℕ),
      ⌜args = [parA, eJA, cJA, x.ci, x.n] ∧
        x.ci < x.k ∧ 1 ≤ x.n ∧
        x.par.length = x.k * x.n ∧
        x.eJ.length = 2 * (x.k * x.n) ∧
        x.cJ.length = x.k * x.n ∧
        (∀ u < x.n, x.par.getD (x.ci * x.n + u) (x.n + 1) ≤ x.n + 1) ∧
        2 * (x.k * x.n) + 2 < 2 ^ w⌝ *
      Assn.list parA x.par *
      Assn.list eJA x.eJ *
      Assn.list cJA x.cJ
  post := fun x args res =>
    ⨆ (parA : ℕ) (eJA : ℕ) (cJA : ℕ) (par' : List ℕ) (eJ' : List ℕ) (cJ' : List ℕ),
      ⌜args = [parA, eJA, cJA, x.ci, x.n] ∧
        res = 0 ∧
        ReconOneInv x x.n par' eJ' cJ'⌝ *
      Assn.list parA par' *
      Assn.list eJA eJ' *
      Assn.list cJA cJ'

private lemma reconOneInv_step {x : ReconOneArgs} {v : ℕ} {par₁ eJ₁ cJ₁ : List ℕ}
    (hci : x.ci < x.k) (hv : v < x.n)
    (hpar_le : x.par.getD (x.ci * x.n + v) (x.n + 1) ≤ x.n + 1)
    (hinv : ReconOneInv x v par₁ eJ₁ cJ₁) :
    let idx := x.ci * x.n + v
    let p0 := par₁.getD idx (x.n + 1)
    let p := p0 - (if p0 = x.n + 1 then 1 else 0)
    let par₂ := par₁.set idx p
    let eJ₂ := (eJ₁.set (idx + idx) v).set (idx + idx + 1) p
    let cJ₂ := cJ₁.set idx (x.ci + 1)
    ReconOneInv x (v + 1) par₂ eJ₂ cJ₂ := by
  rcases hinv with ⟨hv_le, hpar_len, heJ_len, hcJ_len, hdone, hrem, hother⟩
  set idx := x.ci * x.n + v
  set p0 := par₁.getD idx (x.n + 1)
  set p := p0 - (if p0 = x.n + 1 then 1 else 0)
  have hslot : idx < x.k * x.n := slot_lt_mul hci hv
  have hp0_eq : p0 = x.par.getD idx (x.n + 1) := hrem v (le_refl v) hv
  have hp_eq : p = if x.par.getD idx (x.n + 1) = x.n + 1 then x.n
      else x.par.getD idx (x.n + 1) := by
    dsimp only [p]; rw [hp0_eq]; split_ifs <;> omega
  refine ⟨by omega, by simp [hpar_len], by simp [heJ_len], by simp [hcJ_len], ?_, ?_, ?_⟩
  · intro u hu
    have hslot_u : x.ci * x.n + u < x.k * x.n := slot_lt_mul hci (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hltu | rfl
    · have hne_idx : idx ≠ x.ci * x.n + u := by omega
      have hp_u : (par₁.set idx p).getD (x.ci * x.n + u) x.n =
          par₁.getD (x.ci * x.n + u) x.n := getD_set_ne_of_lt (by omega) hne_idx
      have he1 : ((eJ₁.set (idx + idx) v).set (idx + idx + 1) p).getD ((x.ci * x.n + u) + (x.ci * x.n + u)) 0 =
          eJ₁.getD ((x.ci * x.n + u) + (x.ci * x.n + u)) 0 := by
        rw [getD_set_ne_of_lt (by simp [heJ_len]; omega) (by omega),
            getD_set_ne_of_lt (by omega) (by omega)]
      have he2 : ((eJ₁.set (idx + idx) v).set (idx + idx + 1) p).getD ((x.ci * x.n + u) + (x.ci * x.n + u) + 1) 0 =
          eJ₁.getD ((x.ci * x.n + u) + (x.ci * x.n + u) + 1) 0 := by
        rw [getD_set_ne_of_lt (by simp [heJ_len]; omega) (by omega),
            getD_set_ne_of_lt (by omega) (by omega)]
      have hc : (cJ₁.set idx (x.ci + 1)).getD (x.ci * x.n + u) 0 = cJ₁.getD (x.ci * x.n + u) 0 :=
        getD_set_ne_of_lt (by omega) hne_idx
      rw [hp_u, he1, he2, hc]
      exact hdone u hltu
    · have hp_v : (par₁.set idx p).getD idx x.n =
          if x.par.getD idx (x.n + 1) = x.n + 1 then x.n
          else x.par.getD idx (x.n + 1) := by
        rw [getD_set_eq_of_lt (by omega), hp_eq]
      have he1 : ((eJ₁.set (idx + idx) u).set (idx + idx + 1) p).getD (idx + idx) 0 = u := by
        rw [getD_set_ne_of_lt (by simp [heJ_len]; omega) (by omega),
            getD_set_eq_of_lt (by omega)]
      have he2 : ((eJ₁.set (idx + idx) u).set (idx + idx + 1) p).getD (idx + idx + 1) 0 =
          (par₁.set idx p).getD idx x.n := by
        rw [getD_set_eq_of_lt (by simp [heJ_len]; omega), getD_set_eq_of_lt (by omega)]
      have hc : (cJ₁.set idx (x.ci + 1)).getD idx 0 = x.ci + 1 :=
        getD_set_eq_of_lt (by omega)
      exact ⟨hp_v, he1, he2, hc⟩
  · intro u hge hu
    rw [getD_set_ne_of_lt (by rw [hpar_len]; exact slot_lt_mul hci hu) (by omega)]
    exact hrem u (by omega) hu
  · intro c' hc' hne u hu
    have hslot_u : c' * x.n + u < x.k * x.n := slot_lt_mul hc' hu
    have hne_slot : idx ≠ c' * x.n + u := fun h => hne (slot_inj hv hu h).1.symm
    have hp_c : (par₁.set idx p).getD (c' * x.n + u) (x.n + 1) = par₁.getD (c' * x.n + u) (x.n + 1) :=
      getD_set_ne_of_lt (by omega) hne_slot
    have he1 : ((eJ₁.set (idx + idx) v).set (idx + idx + 1) p).getD ((c' * x.n + u) + (c' * x.n + u)) 0 =
        eJ₁.getD ((c' * x.n + u) + (c' * x.n + u)) 0 := by
      rw [getD_set_ne_of_lt (by simp [heJ_len]; omega) (by omega),
          getD_set_ne_of_lt (by omega) (by omega)]
    have he2 : ((eJ₁.set (idx + idx) v).set (idx + idx + 1) p).getD ((c' * x.n + u) + (c' * x.n + u) + 1) 0 =
        eJ₁.getD ((c' * x.n + u) + (c' * x.n + u) + 1) 0 := by
      rw [getD_set_ne_of_lt (by simp [heJ_len]; omega) (by omega),
          getD_set_ne_of_lt (by omega) (by omega)]
    have hc : (cJ₁.set idx (x.ci + 1)).getD (c' * x.n + u) 0 = cJ₁.getD (c' * x.n + u) 0 :=
      getD_set_ne_of_lt (by omega) hne_slot
    rw [hp_c, he1, he2, hc]
    exact hother c' hc' hne u hu

theorem adjustReconnectOne_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some adjustReconnectOne) :
    Meets w p f ((adjustReconnectOneSpec w).withCost fun x _ => adjustReconnectOneCost x.n) := by
  sep_enter x with hci hn hpar_len heJ_len hcJ_len hpar_le h2kn
  have hbase_le : x.ci * x.n + x.n ≤ x.k * x.n := by
    have : x.ci * x.n + x.n = (x.ci + 1) * x.n := by rw [Nat.add_mul, Nat.one_mul]
    rw [this]; exact Nat.mul_le_mul_right x.n (by omega)
  have hn_lt : x.n + 2 < 2 ^ w := by
    have : x.n ≤ x.k * x.n := Nat.le_mul_of_pos_left x.n (by omega)
    omega
  have hk_lt : x.k + 2 < 2 ^ w := by
    have : x.k ≤ x.k * x.n := Nat.le_mul_of_pos_right x.k (by omega)
    omega
  sep_step
  sep_for
    (fun v (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      ⟨[parA, eJA, cJA, x.ci, x.n, x.ci * x.n, v, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
       ReconOneInv x v st.1 st.2.1 st.2.2.1,
       65 * (x.n - v : ℤ) + 10,
       [Assn.list parA st.1,
        Assn.list eJA st.2.1,
        Assn.list cJA st.2.2.1]⟩)
    with ⟨par₁, eJ₁, cJ₁, idx₀, p₀, iso₀⟩
  · have hv : v < x.n := hhi
    have hpar₁_len : par₁.length = x.k * x.n := hinv.2.1
    have heJ₁_len : eJ₁.length = 2 * (x.k * x.n) := hinv.2.2.1
    have hcJ₁_len : cJ₁.length = x.k * x.n := hinv.2.2.2.1
    have hslot : x.ci * x.n + v < x.k * x.n := slot_lt_mul hci hv
    have hp0_eq : par₁.getD (x.ci * x.n + v) (x.n + 1) = par₁[x.ci * x.n + v]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hnext := reconOneInv_step hci hv (hpar_le v hv) hinv
    dsimp only at hnext
    rw [hp0_eq] at hnext
    sep_run
  · sep_step
  · have hinit : ReconOneInv x 0 x.par x.eJ x.cJ :=
      ⟨Nat.zero_le _, hpar_len, heJ_len, hcJ_len, fun _ h => by omega,
       fun _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    unfold adjustReconnectOneCost
    omega

/-! ### `adjustReconnectAll` -/

/-- Reconnect isolated vertices across all `k` colors and emit `(eJ, cJ)`. -/
wram_def adjustReconnectAll (oneP : ℕ) (par, eJ, cJ, n, k) {
  for ci in 0 .. k {
    z := oneP(par, eJ, cJ, ci, n)
    tmp := 0
  }
  return 0
}

/-- Named argument bundle for `adjustReconnectAllSpec`. -/
structure ReconAllArgs where
  n : ℕ
  k : ℕ
  par : List ℕ

/-- Cost of `adjustReconnectAll` on `(n, k)`. -/
def adjustReconnectAllCost (n k : ℕ) : ℕ := (75 * n + 55) * k + 20

/-- Specification of `adjustReconnectAll` without cost. -/
def adjustReconnectAllSpec (w : ℕ) : Spec ReconAllArgs where
  pre := fun x args =>
    ⨆ (parA : ℕ) (eJA : ℕ) (cJA : ℕ),
      ⌜args = [parA, eJA, cJA, x.n, x.k] ∧
        1 ≤ x.k ∧ 1 ≤ x.n ∧
        x.par.length = x.k * x.n ∧
        (∀ ci < x.k, ∀ u < x.n, x.par.getD (ci * x.n + u) (x.n + 1) ≤ x.n + 1) ∧
        2 * (x.k * x.n) + 2 < 2 ^ w⌝ *
      Assn.list parA x.par *
      Assn.free eJA (2 * (x.k * x.n)) *
      Assn.free cJA (x.k * x.n)
  post := fun x args res =>
    ⨆ (parA : ℕ) (eJA : ℕ) (cJA : ℕ),
      ⌜args = [parA, eJA, cJA, x.n, x.k] ∧
        res = 0⌝ *
      Assn.list parA (progReconnectPar x.n x.par) *
      Assn.list eJA (edgeCells (progReconnectedEdges x.n x.k (progReconnectPar x.n x.par))) *
      Assn.list cJA ((List.range (x.k * x.n)).map (progReconnectedColor x.n))

private def reconAllPrefixInv (x : ReconAllArgs) (ci : ℕ) (par₁ eJ₁ cJ₁ : List ℕ) : Prop :=
  ci ≤ x.k ∧
  par₁.length = x.k * x.n ∧
  eJ₁.length = 2 * (x.k * x.n) ∧
  cJ₁.length = x.k * x.n ∧
  (∀ c' < ci, ∀ u < x.n,
    par₁.getD (c' * x.n + u) x.n =
      (if x.par.getD (c' * x.n + u) (x.n + 1) = x.n + 1 then x.n
       else x.par.getD (c' * x.n + u) (x.n + 1)) ∧
    eJ₁.getD ((c' * x.n + u) + (c' * x.n + u)) 0 = u ∧
    eJ₁.getD ((c' * x.n + u) + (c' * x.n + u) + 1) 0 = par₁.getD (c' * x.n + u) x.n ∧
    cJ₁.getD (c' * x.n + u) 0 = c' + 1) ∧
  (∀ c', ci ≤ c' → c' < x.k → ∀ u < x.n,
    par₁.getD (c' * x.n + u) (x.n + 1) = x.par.getD (c' * x.n + u) (x.n + 1))

theorem adjustReconnectAll_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hproc : p.procs[f]? = some (adjustReconnectAll oneP))
    (hone : Meets w p oneP ((adjustReconnectOneSpec w).withCost fun x _ => adjustReconnectOneCost x.n)) :
    Meets w p f ((adjustReconnectAllSpec w).withCost fun x _ => adjustReconnectAllCost x.n x.k) := by
  sep_enter x with hk hn hpar_len hpar_le h2kn
  have hfree_e : Assn.free eJA (2 * (x.k * x.n)) = Assn.list eJA (List.replicate (2 * (x.k * x.n)) 0) := rfl
  have hfree_c : Assn.free cJA (x.k * x.n) = Assn.list cJA (List.replicate (x.k * x.n) 0) := rfl
  sep_apply hfree_e
  sep_apply hfree_c
  sep_for
    (fun ci (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      ⟨[parA, eJA, cJA, x.n, x.k, ci, st.2.2.2.1, st.2.2.2.2],
       reconAllPrefixInv x ci st.1 st.2.1 st.2.2.1,
       ((75 * x.n + 40 : ℕ) : ℤ) * (x.k - ci : ℤ) + 10,
       [Assn.list parA st.1,
        Assn.list eJA st.2.1,
        Assn.list cJA st.2.2.1]⟩)
    with ⟨par₁, eJ₁, cJ₁, z₀, tmp₀⟩
  · rcases hinv with ⟨hci_le, hpar₁_len, heJ₁_len, hcJ₁_len, hdone, hrem⟩
    have hci : ci < x.k := hhi
    have hpar₁_ci_le : ∀ u < x.n, par₁.getD (ci * x.n + u) (x.n + 1) ≤ x.n + 1 := fun u hu => by
      rw [hrem ci (le_refl ci) hci u hu]; exact hpar_le ci hci u hu
    sep_step from (⟨x.n, x.k, ci, par₁, eJ₁, cJ₁⟩ : ReconOneArgs) with hpost
    dsimp only [ReconOneInv] at hpost
    have hnext : reconAllPrefixInv x (ci + 1) par' eJ' cJ' := by
      rcases hpost with ⟨_, hpar'_len, heJ'_len, hcJ'_len, hci_done, _, hother⟩
      refine ⟨by omega, hpar'_len, heJ'_len, hcJ'_len, ?_, ?_⟩
      · intro c' hc' u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hltc | rfl
        · have ho := hother c' (by omega) (by omega) u hu
          have hp_eq : par'.getD (c' * x.n + u) x.n = par₁.getD (c' * x.n + u) x.n := by
            have hslot : c' * x.n + u < x.k * x.n := slot_lt_mul (by omega) hu
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
            have h1 := ho.1
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
            exact h1
          rw [hp_eq, ho.2.1, ho.2.2.1, ho.2.2.2]
          exact hdone c' hltc u hu
        · have hd := hci_done u hu
          rw [hrem c' (le_refl c') hci u hu] at hd
          exact hd
      · intro c' hge hlt u hu
        rw [(hother c' hlt (by omega) u hu).1]
        exact hrem c' (by omega) hlt u hu
    sep_step
    unfold adjustReconnectOneCost
    have hmul : (((75 * x.n + 40 : ℕ) : ℤ)) * ((x.k : ℤ) - (ci : ℤ)) =
        (((75 * x.n + 40 : ℕ) : ℤ)) * ((x.k : ℤ) - ((ci + 1 : ℕ) : ℤ)) +
        (((75 * x.n + 40 : ℕ) : ℤ)) := by push_cast; ring
    have h40 : (((75 * x.n + 40 : ℕ) : ℤ)) = 75 * (x.n : ℤ) + 40 := by push_cast; ring
    have h25 : (((75 * x.n + 25 : ℕ) : ℤ)) = 75 * (x.n : ℤ) + 25 := by push_cast; ring
    linarith only [hmul, h40, h25]
  · rcases hinv with ⟨_, hpar₁_len, heJ₁_len, hcJ₁_len, hdone, _⟩
    have hpar_eq : par₁ = progReconnectPar x.n x.par := by
      apply List.ext_getElem (by rw [hpar₁_len, progReconnectPar_length, hpar_len])
      intro j hj₁ hj₂
      have hjm : j < x.k * x.n := by omega
      let ci := j / x.n
      let u := j % x.n
      have hci : ci < x.k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hu : u < x.n := Nat.mod_lt j (by omega)
      have hjeq : ci * x.n + u = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j x.n
      rw [← List.getD_eq_getElem par₁ x.n hj₁, ← List.getD_eq_getElem (progReconnectPar x.n x.par) x.n hj₂,
          progReconnectPar_getD (by omega), ← hjeq]
      exact (hdone ci hci u hu).1
    have heJ_eq : eJ₁ = edgeCells (progReconnectedEdges x.n x.k (progReconnectPar x.n x.par)) := by
      rw [← hpar_eq]
      exact edgeCells_progReconnectedEdges_eq heJ₁_len
        (fun ci hci u hu => (hdone ci hci u hu).2.1)
        (fun ci hci u hu => (hdone ci hci u hu).2.2.1)
    have hcJ_eq : cJ₁ = (List.range (x.k * x.n)).map (progReconnectedColor x.n) :=
      colors_progReconnected_eq hcJ₁_len (fun ci hci u hu => (hdone ci hci u hu).2.2.2)
    rw [hpar_eq, heJ_eq, hcJ_eq]
    sep_step
  · have hinit : reconAllPrefixInv x 0 x.par (List.replicate (2 * (x.k * x.n)) 0) (List.replicate (x.k * x.n) 0) :=
      ⟨Nat.zero_le _, hpar_len, by simp, by simp, fun _ h => by omega, fun _ _ _ _ _ => rfl⟩
    unfold adjustReconnectAllCost
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]
    have h1 : (((75 * x.n + 55) * x.k + 20 : ℕ) : ℤ) =
        (((75 * x.n + 40 : ℕ) : ℤ)) * (x.k : ℤ) + 15 * (x.k : ℤ) + 20 := by push_cast; ring
    omega

/-! ### `adjustUnbiasWeights` -/

/-- Subtract `bias` in place from `W_enc[0 .. n]` to obtain the nonnegative scaled weights `W_out`. -/
wram_def adjustUnbiasWeights (wAddr, n, bias) {
  for v in 0 .. n + 1 {
    mem[wAddr + v] := mem[wAddr + v] - bias
  }
  return 0
}

/-- Cost of `adjustUnbiasWeights` on `n + 1` vertices. -/
def adjustUnbiasWeightsCost (n : ℕ) : ℕ := 45 * n + 65

/-- Specification of `adjustUnbiasWeights` without cost. -/
def adjustUnbiasWeightsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (n, bias, W_enc) args =>
    ⨆ (wA : ℕ),
      ⌜args = [wA, n, bias] ∧
        W_enc.length = n + 1 ∧
        n + 2 < 2 ^ w ∧
        bias < 2 ^ w⌝ *
      Assn.list wA W_enc
  post := fun (n, bias, W_enc) args res =>
    ⨆ (wA : ℕ),
      ⌜args = [wA, n, bias] ∧ res = 0⌝ *
      Assn.list wA (W_enc.map (· - bias))

private def unbiasPrefix (bias v : ℕ) (W_enc : List ℕ) : List ℕ :=
  (W_enc.take v).map (· - bias) ++ W_enc.drop v

private lemma unbiasPrefix_length {bias v : ℕ} {W_enc : List ℕ} (hv : v ≤ W_enc.length) :
    (unbiasPrefix bias v W_enc).length = W_enc.length := by
  unfold unbiasPrefix
  simp [List.length_take, List.length_drop]; omega

private lemma unbiasPrefix_zero (bias : ℕ) (W_enc : List ℕ) :
    unbiasPrefix bias 0 W_enc = W_enc := by
  simp [unbiasPrefix]

private lemma unbiasPrefix_full (bias : ℕ) (W_enc : List ℕ) :
    unbiasPrefix bias W_enc.length W_enc = W_enc.map (· - bias) := by
  simp [unbiasPrefix]

private lemma unbiasPrefix_getElem {bias v i : ℕ} {W_enc : List ℕ}
    (hv : v ≤ W_enc.length) (hi : i < W_enc.length) :
    (unbiasPrefix bias v W_enc)[i]'(by rw [unbiasPrefix_length hv]; exact hi) =
      if i < v then W_enc[i]'hi - bias else W_enc[i]'hi := by
  have ht : ((W_enc.take v).map (· - bias)).length = v := by simp; omega
  have hget : (unbiasPrefix bias v W_enc)[i]'(by rw [unbiasPrefix_length hv]; exact hi) =
      ((W_enc.take v).map (· - bias) ++ W_enc.drop v)[i]'(by simp; omega) := rfl
  rw [hget]
  by_cases hlt : i < v
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_take]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

private lemma unbiasPrefix_succ {bias v : ℕ} {W_enc : List ℕ} (hv : v < W_enc.length) :
    (unbiasPrefix bias v W_enc).set v ((unbiasPrefix bias v W_enc)[v]'(by rw [unbiasPrefix_length (by omega)]; exact hv) - bias) =
      unbiasPrefix bias (v + 1) W_enc := by
  have hlen1 : (unbiasPrefix bias v W_enc).length = W_enc.length := unbiasPrefix_length (by omega)
  have hlen2 : (unbiasPrefix bias (v + 1) W_enc).length = W_enc.length := unbiasPrefix_length (by omega)
  apply List.ext_getElem
  · rw [List.length_set, hlen1, hlen2]
  · intro i hi₁ hi₂
    have hi : i < W_enc.length := by omega
    rw [unbiasPrefix_getElem (by omega) hi]
    by_cases hiv : i = v
    · subst hiv
      rw [List.getElem_set_self, unbiasPrefix_getElem (by omega) hi]
      simp
    · rw [List.getElem_set_ne (Ne.symm hiv), unbiasPrefix_getElem (by omega) hi]
      by_cases hlt : i < v
      · have hlt2 : i < v + 1 := by omega
        simp [hlt, hlt2]
      · have hge2 : ¬ i < v + 1 := by omega
        simp [hlt, hge2]

theorem adjustUnbiasWeights_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some adjustUnbiasWeights) :
    Meets w p f ((adjustUnbiasWeightsSpec w).withCost fun x _ => adjustUnbiasWeightsCost x.1) := by
  sep_enter ⟨n, bias, W_enc⟩ with hlen hn_w hbias_w
  have hzero : Assn.list wA W_enc = Assn.list wA (unbiasPrefix bias 0 W_enc) := by
    rw [unbiasPrefix_zero]
  sep_apply hzero
  sep_for
    (fun v =>
      ⟨[wA, n, bias, v],
       v ≤ n + 1,
       25 * (n + 1 - v : ℤ) + 5,
       [Assn.list wA (unbiasPrefix bias v W_enc)]⟩)
  · have hv : v < n + 1 := hhi
    have hplen : (unbiasPrefix bias v W_enc).length = n + 1 := by
      rw [unbiasPrefix_length (by omega), hlen]
    sep_run
    exact unbiasPrefix_succ (by omega)
  · have hfull : unbiasPrefix bias (n + 1) W_enc = W_enc.map (· - bias) := by
      rw [← hlen, unbiasPrefix_full]
    rw [hfull]
    sep_step
  · unfold adjustUnbiasWeightsCost
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]
    omega

end Arboricity.Choose
