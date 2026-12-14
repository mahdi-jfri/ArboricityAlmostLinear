module

public import Arboricity.Choose.ProgColorAdj

/-!
# Computing vertex degrees in `G` and initial biased weights for `ReduceDensity`

This file implements and verifies two linear-time procedures for Algorithm 1 (`ReduceDensity`,
Section 5.1) and Algorithm 3 line 2 (Section 5.3):

* `initDegG`: scans the `m` edges of `G` and accumulates `deg_G(v)` for `v = 0, …, n - 1` into
  an array of length `n + 1` (leaving entry `n`, for the new root `r = n`, at `0`), in `O(m)` time.
* `initWeights`: given `deg_H(0 .. n)`, computes the biased exact integer weights
  `W_enc(v) = k * t * w(v) + 2 * k * t` (Definition 5.1 for `v < n`, and `w(r) = deg_H(r) / k`
  for `r = n`, Lemma 5.11 Section 5.3), matching
  `progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH)`, in `O(n)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Prefix degree list for `initDegG` -/

/-- Degree counts of vertices `0, …, G.n` among the first `j` edges of `G`. -/
def progDegPrefix (G : Multigraph) (j : ℕ) : List ℕ :=
  (List.range (G.n + 1)).map fun x =>
    (G.edges.take j).countP fun e => e.1 = x ∨ e.2 = x

theorem progDegPrefix_length (G : Multigraph) (j : ℕ) :
    (progDegPrefix G j).length = G.n + 1 := by
  simp [progDegPrefix]

theorem progDegPrefix_zero (G : Multigraph) :
    progDegPrefix G 0 = List.replicate (G.n + 1) 0 := by
  apply List.ext_getElem (by simp [progDegPrefix])
  intro i hi _
  simp [progDegPrefix]

theorem progDegPrefix_getElem (G : Multigraph) (j i : ℕ) (hi : i < G.n + 1) :
    (progDegPrefix G j)[i]'(by rw [progDegPrefix_length]; exact hi) =
      (G.edges.take j).countP fun e => e.1 = i ∨ e.2 = i := by
  simp [progDegPrefix]

theorem progDegPrefix_le (G : Multigraph) (j i : ℕ) (hi : i < G.n + 1) :
    (progDegPrefix G j)[i]'(by rw [progDegPrefix_length]; exact hi) ≤ j := by
  rw [progDegPrefix_getElem G j i hi]
  calc ((G.edges.take j).countP fun e => e.1 = i ∨ e.2 = i)
      ≤ (G.edges.take j).length := List.countP_le_length
    _ ≤ j := List.length_take_le j G.edges

theorem progDegPrefix_full_getD {G : Multigraph} {v : ℕ} (hv : v < G.n) :
    (progDegPrefix G G.m).getD v 0 = G.degree v := by
  rw [List.getD_eq_getElem _ _ (by rw [progDegPrefix_length]; omega)]
  rw [progDegPrefix_getElem G G.m v (by omega), Multigraph.m, List.take_length]
  rfl

theorem progDegPrefix_full_root {G : Multigraph} (hG : G.IsValid) :
    (progDegPrefix G G.m).getD G.n 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [progDegPrefix_length]; omega)]
  rw [progDegPrefix_getElem G G.m G.n (by omega), Multigraph.m, List.take_length, List.countP_eq_zero]
  intro e he
  have := hG e he
  simp; omega

theorem progDegPrefix_succ {G : Multigraph} (hG : G.IsValid) {j : ℕ} (hj : j < G.m) :
    let u := (G.edges[j]'hj).1
    let v := (G.edges[j]'hj).2
    let l₁ := (progDegPrefix G j).set u
      ((progDegPrefix G j)[u]'(by rw [progDegPrefix_length]; have := hG _ (List.getElem_mem hj); omega) + 1)
    l₁.set v (l₁[v]'(by rw [List.length_set, progDegPrefix_length]; have := hG _ (List.getElem_mem hj); omega) + 1) =
      progDegPrefix G (j + 1) := by
  have he := hG (G.edges[j]'hj) (List.getElem_mem hj)
  set u := (G.edges[j]'hj).1
  set v := (G.edges[j]'hj).2
  have htake : G.edges.take (j + 1) = G.edges.take j ++ [G.edges[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp
  apply List.ext_getElem
  · simp [progDegPrefix_length]
  · intro i hi₁ hi₂
    have hi : i < G.n + 1 := by simpa [progDegPrefix_length] using hi₂
    rw [progDegPrefix_getElem G (j + 1) i hi, htake, List.countP_append, List.countP_singleton]
    by_cases hiv : i = v
    · subst hiv
      have huv : u ≠ v := he.2.2
      rw [List.getElem_set_self, List.getElem_set_ne huv, progDegPrefix_getElem G j v hi]
      simp [v]
    · rw [List.getElem_set_ne (Ne.symm hiv)]
      by_cases hiu : i = u
      · subst hiu
        rw [List.getElem_set_self, progDegPrefix_getElem G j u hi]
        simp [u]
      · rw [List.getElem_set_ne (Ne.symm hiu), progDegPrefix_getElem G j i hi]
        have hcond : decide (u = i ∨ v = i) = false := by
          simp only [decide_eq_false_iff_not, not_or]; exact ⟨Ne.symm hiu, Ne.symm hiv⟩
        simp [u, v, hcond]

/-! ### `initDegG` -/

/-- Accumulate vertex degrees `deg_G(v)` for `v < n` into a zero-initialized array `degH` of
length `n + 1`. -/
wram_def initDegG (e, m, degH) {
  for j in 0 .. m {
    u := mem[e + (j + j)]
    v := mem[e + (j + j + 1)]
    mem[degH + u] := mem[degH + u] + 1
    mem[degH + v] := mem[degH + v] + 1
  }
  return 0
}

/-- Specification of `initDegG` without cost. -/
def initDegGSpec (w : ℕ) : Spec Multigraph where
  pre := fun G args =>
    ⨆ (e : ℕ) (degH : ℕ),
      ⌜args = [e, G.m, degH] ∧
        G.IsValid ∧
        2 * G.m + 2 < 2 ^ w ∧
        degH + G.n + 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.free degH (G.n + 1)
  post := fun G args v =>
    ⨆ (e : ℕ) (degH : ℕ),
      ⌜args = [e, G.m, degH] ∧ v = 0⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list degH (progDegPrefix G G.m)

/-- Cost of `initDegG` on `m` edges. -/
def initDegGCost (m : ℕ) : ℕ := 50 * m + 15

theorem initDegG_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some initDegG) :
    Meets w p f ((initDegGSpec w).withCost fun G _ => initDegGCost G.m) := by
  sep_enter G with hG hm hdeg
  have hlenE : (edgeCells G.edges).length = 2 * G.m := length_edgeCells G.edges
  have hzero : Assn.free degH (G.n + 1) = Assn.list degH (progDegPrefix G 0) := by
    rw [progDegPrefix_zero]; rfl
  sep_apply hzero
  sep_for
    (fun j (t : ℕ × ℕ) =>
      ⟨[e, G.m, degH, j, t.1, t.2],
       j ≤ G.m,
       40 * (G.m - j : ℤ) + 5,
       [Assn.list e (edgeCells G.edges),
        Assn.list degH (progDegPrefix G j)]⟩)
    with ⟨u₀, v₀⟩
  · have hj : j < G.m := hhi
    have he := hG (G.edges[j]'hj) (List.getElem_mem hj)
    have hE1 : (edgeCells G.edges)[j + j]'(by rw [hlenE]; omega) = (G.edges[j]'hj).1 :=
      edgeCells_getElem_even hj
    have hE2 : (edgeCells G.edges)[j + j + 1]'(by rw [hlenE]; omega) = (G.edges[j]'hj).2 :=
      edgeCells_getElem_odd hj
    have hplen : (progDegPrefix G j).length = G.n + 1 := progDegPrefix_length G j
    have hu_le : (progDegPrefix G j)[(G.edges[j]'hj).1]'(by rw [hplen]; omega) ≤ j :=
      progDegPrefix_le G j _ (by omega)
    have hv_le : (progDegPrefix G j)[(G.edges[j]'hj).2]'(by rw [hplen]; omega) ≤ j :=
      progDegPrefix_le G j _ (by omega)
    sep_step
    have hu' : u = (G.edges[j]'hj).1 := hu.trans hE1
    subst hu'
    sep_step
    have hv' : v = (G.edges[j]'hj).2 := hv.trans hE2
    subst hv'
    sep_step
    have hne : (G.edges[j]'hj).1 ≠ (G.edges[j]'hj).2 := he.2.2
    have hv_set : ((progDegPrefix G j).set (G.edges[j]'hj).1
        ((progDegPrefix G j)[(G.edges[j]'hj).1]'(by rw [hplen]; omega) + 1))[(G.edges[j]'hj).2]'(by
          rw [List.length_set, hplen]; omega) ≤ j := by
      rw [List.getElem_set_ne hne]; exact hv_le
    sep_run
    exact progDegPrefix_succ hG hj
  · sep_run
  · unfold initDegGCost; omega

/-! ### Prefix weights and exact encoding lemma for `initWeights` -/

/-- Exact equivalence between `progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH)` and
the direct unsigned formula `t * deg_H(v) + 2 * k` (for `v < n`) and `t * deg_H(n) + 2 * k * t`
(for `r = n`). -/
theorem progEncodeWeights_progInitWeightsZ (n k t : ℕ) (degH : List ℕ) :
    progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH) =
      (List.range n).map (fun v => t * degH.getD v 0 + (k + k)) ++
        [t * degH.getD n 0 + (k + k) * t] := by
  unfold progEncodeWeights progInitWeightsZ
  rw [List.map_append, List.map_map, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply]
    have h : (t : ℤ) * (degH.getD v 0 : ℤ) - 2 * (k : ℤ) * ((t : ℤ) - 1) + ((2 * k * t : ℕ) : ℤ) =
        ((t * degH.getD v 0 + (k + k) : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  · congr 1
    have h : (t : ℤ) * (degH.getD n 0 : ℤ) + ((2 * k * t : ℕ) : ℤ) =
        ((t * degH.getD n 0 + (k + k) * t : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]

/-- Prefix of the weights array after processing vertices `0, …, i - 1`. -/
def progInitWeightsPrefix (n k t : ℕ) (degH : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).map (fun v => t * degH.getD v 0 + (k + k)) ++
    List.replicate (n + 1 - i) 0

theorem progInitWeightsPrefix_length (n k t : ℕ) (degH : List ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    (progInitWeightsPrefix n k t degH i).length = n + 1 := by
  simp [progInitWeightsPrefix]; omega

theorem progInitWeightsPrefix_zero (n k t : ℕ) (degH : List ℕ) :
    progInitWeightsPrefix n k t degH 0 = List.replicate (n + 1) 0 := by
  simp [progInitWeightsPrefix]

theorem progInitWeightsPrefix_succ (n k t : ℕ) (degH : List ℕ) {i : ℕ} (hi : i < n) :
    (progInitWeightsPrefix n k t degH i).set i (t * degH.getD i 0 + (k + k)) =
      progInitWeightsPrefix n k t degH (i + 1) := by
  unfold progInitWeightsPrefix
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.sub_self]
  have hsub : n + 1 - i = (n + 1 - (i + 1)) + 1 := by omega
  rw [hsub, List.replicate_succ, List.set_cons_zero, List.range_succ, List.map_append,
    List.map_singleton, List.append_assoc, List.singleton_append]

theorem progInitWeightsPrefix_set_root (n k t : ℕ) (degH : List ℕ) :
    (progInitWeightsPrefix n k t degH n).set n (t * degH.getD n 0 + (k + k) * t) =
      progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH) := by
  rw [progEncodeWeights_progInitWeightsZ]
  unfold progInitWeightsPrefix
  rw [List.set_append_right _ _ (by simp)]
  simp

/-! ### `initWeights` -/

/-- Compute the biased initial weights `W_enc[v] = k * t * w(v) + 2 * k * t` for `v = 0, …, n`
from `degH[0 .. n]`. -/
wram_def initWeights (degH, wAddr, n, k, t) {
  twoK := k + k
  for v in 0 .. n {
    d := mem[degH + v]
    mem[wAddr + v] := t * d + twoK
  }
  dr := mem[degH + n]
  mem[wAddr + n] := t * dr + twoK * t
  return 0
}

/-- Specification of `initWeights` without cost. -/
def initWeightsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (n, k, t, degH) args =>
    ⨆ (degHAddr : ℕ) (wAddr : ℕ),
      ⌜args = [degHAddr, wAddr, n, k, t] ∧
        degH.length = n + 1 ∧
        1 < 2 ^ w ∧
        (k + k) * t < 2 ^ w ∧
        k + k < 2 ^ w ∧
        (∀ v < n, t * degH.getD v 0 + (k + k) < 2 ^ w) ∧
        t * degH.getD n 0 + (k + k) * t < 2 ^ w⌝ *
      Assn.list degHAddr degH *
      Assn.free wAddr (n + 1)
  post := fun (n, k, t, degH) args v =>
    ⨆ (degHAddr : ℕ) (wAddr : ℕ),
      ⌜args = [degHAddr, wAddr, n, k, t] ∧ v = 0⌝ *
      Assn.list degHAddr degH *
      Assn.list wAddr (progEncodeWeights (2 * k * t) (progInitWeightsZ n k t degH))

/-- Cost of `initWeights` on `n + 1` vertices. -/
def initWeightsCost (n : ℕ) : ℕ := 35 * n + 35

theorem initWeights_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some initWeights) :
    Meets w p f ((initWeightsSpec w).withCost fun x _ => initWeightsCost x.1) := by
  sep_enter ⟨n, k, t, degH⟩ with hlen hw h2kt h2k hfitV hfitR
  have hzero : Assn.free wAddr (n + 1) = Assn.list wAddr (progInitWeightsPrefix n k t degH 0) := by
    rw [progInitWeightsPrefix_zero]; rfl
  sep_apply hzero
  sep_step
  sep_for
    (fun v (d₀ : ℕ) =>
      ⟨[degHAddr, wAddr, n, k, t, k + k, v, d₀, 0],
       v ≤ n,
       25 * (n - v : ℤ) + 20,
       [Assn.list degHAddr degH,
        Assn.list wAddr (progInitWeightsPrefix n k t degH v)]⟩)
    with d₀
  · have hv : v < n := hhi
    have hd_eq : degH[v]'(by omega) = degH.getD v 0 := (List.getD_eq_getElem degH 0 (by omega)).symm
    have hfv : t * degH[v]'(by omega) + (k + k) < 2 ^ w := by rw [hd_eq]; exact hfitV v hv
    have hplen : (progInitWeightsPrefix n k t degH v).length = n + 1 :=
      progInitWeightsPrefix_length n k t degH (by omega)
    sep_run
    rw [hd_eq]
    exact progInitWeightsPrefix_succ n k t degH hv
  · have hdr_eq : degH[n]'(by omega) = degH.getD n 0 := (List.getD_eq_getElem degH 0 (by omega)).symm
    have hfr : t * degH[n]'(by omega) + (k + k) * t < 2 ^ w := by rw [hdr_eq]; exact hfitR
    have hplen : (progInitWeightsPrefix n k t degH n).length = n + 1 :=
      progInitWeightsPrefix_length n k t degH (by omega)
    sep_run
    rw [hdr_eq]
    exact progInitWeightsPrefix_set_root n k t degH
  · unfold initWeightsCost; omega

/-! ### Module -/

/-- Module containing `initDegG` and `initWeights`. -/
def reduceInitDegMod : Module String :=
  ⟨[("initDegG", fun _ => initDegG),
    ("initWeights", fun _ => initWeights)]⟩

end Arboricity.Choose
