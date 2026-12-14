module

public import Arboricity.Choose.ProgDfs
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec

/-!
# Group formation for one color and across all colors (Algorithm 2, lines 4–15)

This file implements and verifies the group-formation phase of Algorithm 2 (`Choose`,
Section 5.2, proof of Theorem 6: "In each color, DFS and one pass through the
array take `O(n)` time. Store the vertices of each group and the groups containing each vertex."):

* `progFormGroupsInt`: exact integer-arithmetic counterpart of `formGroups`
  (`Arboricity/Choose/Defs.lean`), proved identical when `w v = W[v] / denom` (`formGroups_eq_int`).
* `ProgGroupsInv`: memory invariant for the CSR group arrays `(gOff, gVerts)` and per-vertex
  group table `(vGrps, vDeg)` representing a group list `gs`.
* `emitGroup`: appends a single contiguous slice `ord[lo .. hi - 1]` as group `gs.length` in
  `O(hi - lo + 1)` steps.
* `formGroupsColor`: scans `ord[1 .. n - 1] = ord.tail` left to right and appends
  `formGroups w ord.tail` in `O(n)` steps.
* `buildAllGroups`: loops over colors `ci = 0, …, k - 1`, calling `dfsColor` and
  `formGroupsColor`, producing `allGroups I` in `O(m + k n)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Integer-arithmetic equivalence with `formGroups` -/

/-- Integer-arithmetic counterpart of `formGroupsAux` for rational weights `w v = W[v] / denom`:
threshold `1/3` is tested as `denom ≤ 3 * sum`. -/
def progFormGroupsInt (W : List ℕ) (denom : ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | v :: vs, cur, s =>
    let wv := W.getD v 0
    if denom ≤ 3 * wv then
      [v] :: progFormGroupsInt W denom vs [] 0
    else
      let cur' := cur ++ [v]
      let s' := s + wv
      if denom ≤ 3 * s' then
        cur' :: progFormGroupsInt W denom vs [] 0
      else
        progFormGroupsInt W denom vs cur' s'

private theorem div_ge_one_third_iff {a denom : ℕ} (hd : 1 ≤ denom) :
    ((a : ℚ) / (denom : ℚ) ≥ 1 / 3) ↔ denom ≤ 3 * a := by
  have hd_pos : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast (show 0 < denom by omega)
  constructor
  · intro h
    have h1 : (denom : ℚ) ≤ 3 * (a : ℚ) := by
      have := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hd_pos).mp h
      linarith
    exact_mod_cast h1
  · intro h
    have h1 : (denom : ℚ) ≤ 3 * (a : ℚ) := by exact_mod_cast h
    exact (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hd_pos).mpr (by linarith)

theorem formGroupsAux_eq_int {W : List ℕ} {w : ℕ → ℚ} {denom : ℕ}
    (hdenom : 1 ≤ denom) (hw : ∀ v < W.length, w v = (W.getD v 0 : ℚ) / (denom : ℚ)) :
    ∀ (vs cur : List ℕ) (s : ℕ), (∀ v ∈ vs, v < W.length) →
      formGroupsAux w vs cur ((s : ℚ) / (denom : ℚ)) = progFormGroupsInt W denom vs cur s := by
  intro vs
  induction vs with
  | nil => intro _ _ _; rfl
  | cons v vs ih =>
    intro cur s hvs
    have hv : v < W.length := hvs v (List.mem_cons_self ..)
    have hrest : ∀ u ∈ vs, u < W.length := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
    have hwv : w v = (W.getD v 0 : ℚ) / (denom : ℚ) := hw v hv
    simp only [formGroupsAux, progFormGroupsInt, hwv]
    by_cases h1 : denom ≤ 3 * W.getD v 0
    · have hq : (W.getD v 0 : ℚ) / (denom : ℚ) ≥ 1 / 3 :=
        (div_ge_one_third_iff hdenom).mpr h1
      simp only [h1, hq, ↓reduceIte, List.nil_append, zero_add]
      congr 1
      simpa using ih [] 0 hrest
    · have hq : ¬ ((W.getD v 0 : ℚ) / (denom : ℚ) ≥ 1 / 3) :=
        fun h => h1 ((div_ge_one_third_iff hdenom).mp h)
      simp only [h1, hq, ↓reduceIte]
      have hadd : (s : ℚ) / (denom : ℚ) + (W.getD v 0 : ℚ) / (denom : ℚ) =
          ((s + W.getD v 0 : ℕ) : ℚ) / (denom : ℚ) := by
        push_cast; rw [add_div]
      rw [hadd]
      by_cases h2 : denom ≤ 3 * (s + W.getD v 0)
      · have hq2 : ((s + W.getD v 0 : ℕ) : ℚ) / (denom : ℚ) ≥ 1 / 3 :=
          (div_ge_one_third_iff hdenom).mpr h2
        simp only [h2, hq2, ↓reduceIte]
        congr 1
        simpa using ih [] 0 hrest
      · have hq2 : ¬ (((s + W.getD v 0 : ℕ) : ℚ) / (denom : ℚ) ≥ 1 / 3) :=
          fun h => h2 ((div_ge_one_third_iff hdenom).mp h)
        simp only [h2, hq2, ↓reduceIte]
        exact ih (cur ++ [v]) (s + W.getD v 0) hrest

theorem formGroups_eq_int {W : List ℕ} {w : ℕ → ℚ} {denom : ℕ}
    (hdenom : 1 ≤ denom) (hw : ∀ v < W.length, w v = (W.getD v 0 : ℚ) / (denom : ℚ))
    {vs : List ℕ} (hvs : ∀ v ∈ vs, v < W.length) :
    formGroups w vs = progFormGroupsInt W denom vs [] 0 := by
  simpa [formGroups] using formGroupsAux_eq_int hdenom hw vs [] 0 hvs

/-! ### Group-table memory invariant -/

/-- Total number of vertex-group incidences in `gs`. -/
def groupsTotalEntries (gs : List (List ℕ)) : ℕ :=
  (gs.map List.length).sum

/-- Memory invariant for the CSR group arrays `(gOff, gVerts)` and per-vertex group table
`(vGrps, vDeg)` representing the group list `gs` on vertex universe `0, …, n - 1` with at most
`k` groups per vertex. -/
structure ProgGroupsInv (n k : ℕ) (gs : List (List ℕ))
    (gOff gVerts vGrps vDeg : List ℕ) : Prop where
  gOff_len : gOff.length = k * n + 1
  gVerts_len : gVerts.length = k * n
  vGrps_len : vGrps.length = k * n
  vDeg_len : vDeg.length = n
  nonempty : ∀ g ∈ gs, 0 < g.length
  nodup : ∀ g ∈ gs, g.Nodup
  mem_lt : ∀ g ∈ gs, ∀ u ∈ g, u < n
  tot_le : groupsTotalEntries gs ≤ k * n
  gOff_eq : ∀ g ≤ gs.length, gOff.getD g 0 = groupsTotalEntries (gs.take g)
  gVerts_eq : ∀ g (hg : g < gs.length), ∀ p (hp : p < (gs[g]'hg).length),
    gVerts.getD (groupsTotalEntries (gs.take g) + p) 0 = (gs[g]'hg)[p]'hp
  vDeg_le : ∀ u < n, vDeg.getD u 0 ≤ k
  vGrps_eq : ∀ u < n,
    ((List.range (vDeg.getD u 0)).map fun j => vGrps.getD (u * k + j) 0) =
      (List.range gs.length).filter fun g => decide (u ∈ gs.getD g [])

theorem ProgGroupsInv.len_le_tot {n k : ℕ} {gs : List (List ℕ)} {gOff gVerts vGrps vDeg : List ℕ}
    (h : ProgGroupsInv n k gs gOff gVerts vGrps vDeg) :
    gs.length ≤ groupsTotalEntries gs := by
  unfold groupsTotalEntries
  have : ∀ l : List (List ℕ), (∀ g ∈ l, 0 < g.length) → l.length ≤ (l.map List.length).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a (List.mem_cons_self ..)
      have hrest := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact this gs h.nonempty

theorem ProgGroupsInv.vDeg_eq_groupCount {n k : ℕ} {gs : List (List ℕ)}
    {gOff gVerts vGrps vDeg : List ℕ}
    (h : ProgGroupsInv n k gs gOff gVerts vGrps vDeg) {u : ℕ} (hu : u < n) :
    vDeg.getD u 0 = groupCount gs u := by
  have heq := congrArg List.length (h.vGrps_eq u hu)
  simp only [List.length_map, List.length_range] at heq
  rw [heq]
  unfold groupCount
  have : ∀ l : List (List ℕ),
      ((List.range l.length).filter fun g => decide (u ∈ l.getD g [])).length =
        l.countP fun C => decide (u ∈ C) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.countP_cons]
      have h0 : (a :: as).getD 0 [] = a := rfl
      rw [h0, List.filter_map]
      have hcomp : ((fun g => decide (u ∈ (a :: as).getD g [])) ∘ (· + 1)) =
          (fun g => decide (u ∈ as.getD g [])) := by
        funext g; rfl
      rw [hcomp]
      by_cases hu : u ∈ a
      · simp only [hu, decide_true, ↓reduceIte, List.length_cons, List.length_map, ih]
      · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_map, ih,
          Nat.add_zero]
  exact this gs

theorem progGroupsInv_init (n k : ℕ) :
    ProgGroupsInv n k []
      (List.replicate (k * n + 1) 0) (List.replicate (k * n) 0)
      (List.replicate (k * n) 0) (List.replicate n 0) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp [groupsTotalEntries], ?_, ?_, ?_, ?_⟩
  · intro g hg
    have : g = 0 := by simp at hg; omega
    subst this
    rw [List.getD_eq_getElem _ 0 (by simp), List.getElem_replicate]
    rfl
  · intro g hg; simp at hg
  · intro u hu
    rw [List.getD_eq_getElem _ 0 (by simp; exact hu), List.getElem_replicate]
    exact Nat.zero_le k
  · intro u hu
    rw [List.getD_eq_getElem _ 0 (by simp; exact hu), List.getElem_replicate]
    simp

/-! ### `emitGroup` procedure and proof -/

/-- Slice `ord[lo .. hi - 1]`. -/
def listSlice (xs : List ℕ) (lo hi : ℕ) : List ℕ :=
  (xs.drop lo).take (hi - lo)

theorem listSlice_length {xs : List ℕ} {lo hi : ℕ} (_h1 : lo ≤ hi) (h2 : hi ≤ xs.length) :
    (listSlice xs lo hi).length = hi - lo := by
  unfold listSlice; simp; omega

theorem listSlice_empty (xs : List ℕ) (lo : ℕ) : listSlice xs lo lo = [] := by
  simp [listSlice]

theorem listSlice_succ {xs : List ℕ} {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi < xs.length) :
    listSlice xs lo (hi + 1) = listSlice xs lo hi ++ [xs[hi]'h2] := by
  unfold listSlice
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hsub, List.take_add_one]
  have hlt : hi - lo < (xs.drop lo).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_drop]
  have hadd : lo + (hi - lo) = hi := by omega
  simp [hadd]

theorem listSlice_singleton {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    listSlice xs i (i + 1) = [xs[i]'hi] := by
  simpa [listSlice_empty] using listSlice_succ (xs := xs) (lo := i) (hi := i) le_rfl hi

/-- Append the slice `ord[lo .. hi - 1]` as group `numG` into `(gOff, gVerts, vGrps, vDeg)`.
Returns the updated `vTot`. -/
wram_def emitGroup (ord, lo, hi, k, gOff, gVerts, vGrps, vDeg, numG, vTot) {
  mem[gOff + numG] := vTot
  p := lo
  while p < hi {
    u := mem[ord + p]
    mem[gVerts + vTot] := u
    vTot := vTot + 1
    d := mem[vDeg + u]
    mem[vGrps + (u * k + d)] := numG
    mem[vDeg + u] := d + 1
    p := p + 1
  }
  mem[gOff + (numG + 1)] := vTot
  return vTot
}

/-- Named input tuple for `emitGroupSpec`. -/
structure ProgEmitArgs where
  n : ℕ
  k : ℕ
  ord : List ℕ
  lo : ℕ
  hi : ℕ
  gs : List (List ℕ)
  gOff : List ℕ
  gVerts : List ℕ
  vGrps : List ℕ
  vDeg : List ℕ

/-- Specification of `emitGroup` without cost. -/
def emitGroupSpec (w : ℕ) : Spec ProgEmitArgs where
  pre := fun x args =>
    ⨆ (ordA : ℕ) (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ),
      ⌜args = [ordA, x.lo, x.hi, x.k, gOffA, gVertsA, vGrpsA, vDegA,
          x.gs.length, groupsTotalEntries x.gs] ∧
        x.ord.length = x.n ∧ x.ord.Nodup ∧ (∀ u ∈ x.ord, u < x.n) ∧
        x.lo < x.hi ∧ x.hi ≤ x.n ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        groupsTotalEntries x.gs + (x.hi - x.lo) ≤ x.k * x.n ∧
        (∀ u ∈ listSlice x.ord x.lo x.hi, x.vDeg.getD u 0 < x.k) ∧
        x.k * x.n + x.k + 4 < 2 ^ w ∧
        ordA + x.n < 2 ^ w ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧
        gVertsA + x.k * x.n < 2 ^ w ∧
        vGrpsA + x.k * x.n < 2 ^ w ∧
        vDegA + x.n < 2 ^ w⌝ *
      Assn.list ordA x.ord *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg
  post := fun x args v =>
    ⨆ (ordA : ℕ) (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ)
      (gOff' : List ℕ) (gVerts' : List ℕ) (vGrps' : List ℕ) (vDeg' : List ℕ),
      ⌜args = [ordA, x.lo, x.hi, x.k, gOffA, gVertsA, vGrpsA, vDegA,
          x.gs.length, groupsTotalEntries x.gs] ∧
        v = groupsTotalEntries x.gs + (x.hi - x.lo) ∧
        ProgGroupsInv x.n x.k (x.gs ++ [listSlice x.ord x.lo x.hi]) gOff' gVerts' vGrps' vDeg' ∧
        (∀ u < x.n, u ∉ listSlice x.ord x.lo x.hi → vDeg'.getD u 0 = x.vDeg.getD u 0) ∧
        (∀ u ∈ listSlice x.ord x.lo x.hi, vDeg'.getD u 0 = x.vDeg.getD u 0 + 1)⌝ *
      Assn.list ordA x.ord *
      Assn.list gOffA gOff' *
      Assn.list gVertsA gVerts' *
      Assn.list vGrpsA vGrps' *
      Assn.list vDegA vDeg'

/-- Cost of `emitGroup` on a slice of length `len = hi - lo`. -/
def emitGroupCost (len : ℕ) : ℕ := 90 * len + 40

/-- Loop invariant for `emitGroup` at position `p` (`lo ≤ p ≤ hi`). -/
private structure EmitLoopInv (n k lo hi p : ℕ) (ord : List ℕ) (gs : List (List ℕ))
    (vDeg₀ gVerts vGrps vDeg : List ℕ) : Prop where
  p_bounds : lo ≤ p ∧ p ≤ hi
  gVerts_len : gVerts.length = k * n
  vGrps_len : vGrps.length = k * n
  vDeg_len : vDeg.length = n
  old_gVerts : ∀ g (hg : g < gs.length), ∀ q (hq : q < (gs[g]'hg).length),
    gVerts.getD (groupsTotalEntries (gs.take g) + q) 0 = (gs[g]'hg)[q]'hq
  new_gVerts : ∀ q, q < p - lo →
    gVerts.getD (groupsTotalEntries gs + q) 0 = ord.getD (lo + q) 0
  vDeg_done : ∀ u ∈ listSlice ord lo p, vDeg.getD u 0 = vDeg₀.getD u 0 + 1
  vDeg_todo : ∀ u < n, u ∉ listSlice ord lo p → vDeg.getD u 0 = vDeg₀.getD u 0
  vGrps_done : ∀ u < n, u ∈ listSlice ord lo p →
    ((List.range (vDeg.getD u 0)).map fun j => vGrps.getD (u * k + j) 0) =
      ((List.range gs.length).filter fun g => decide (u ∈ gs.getD g [])) ++ [gs.length]
  vGrps_todo : ∀ u < n, u ∉ listSlice ord lo p →
    ((List.range (vDeg.getD u 0)).map fun j => vGrps.getD (u * k + j) 0) =
      (List.range gs.length).filter fun g => decide (u ∈ gs.getD g [])

private theorem groupsTotalEntries_take_lt {gs : List (List ℕ)} {g q : ℕ}
    (hg : g < gs.length) (hq : q < (gs[g]'hg).length) :
    groupsTotalEntries (gs.take g) + q < groupsTotalEntries gs := by
  have hsplit : gs = gs.take g ++ gs[g]'hg :: gs.drop (g + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  conv_rhs => rw [hsplit]
  unfold groupsTotalEntries
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem mem_listSlice_iff {xs : List ℕ} {lo hi u : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ xs.length) :
    u ∈ listSlice xs lo hi ↔ ∃ (i : ℕ) (h : i < xs.length), lo ≤ i ∧ i < hi ∧ xs[i]'h = u := by
  unfold listSlice
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨q, hq, hqu⟩
    simp only [List.length_take, List.length_drop] at hq
    have hq' : q < hi - lo := by omega
    rw [List.getElem_take, List.getElem_drop] at hqu
    exact ⟨lo + q, by omega, by omega, by omega, hqu⟩
  · rintro ⟨i, hi', hlo, hhi, heq⟩
    refine ⟨i - lo, by simp; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have hadd : lo + (i - lo) = i := by omega
    simp [hadd, heq]

private theorem emitLoopInv_step {n k lo hi p : ℕ} {ord : List ℕ} {gs : List (List ℕ)}
    {gOff gVerts₀ vGrps₀ vDeg₀ gVerts vGrps vDeg : List ℕ}
    (hordLen : ord.length = n) (hordNd : ord.Nodup) (hordLt : ∀ u ∈ ord, u < n)
    (hhi : hi ≤ n) (hinv : ProgGroupsInv n k gs gOff gVerts₀ vGrps₀ vDeg₀)
    (htot : groupsTotalEntries gs + (hi - lo) ≤ k * n)
    (hdegLt : ∀ u ∈ listSlice ord lo hi, vDeg₀.getD u 0 < k)
    (hl : EmitLoopInv n k lo hi p ord gs vDeg₀ gVerts vGrps vDeg)
    (hp : p < hi) :
    let u := ord[p]'(by omega)
    let d := vDeg.getD u 0
    let vt := groupsTotalEntries gs + (p - lo)
    u < n ∧ d < k ∧ u * k + d < k * n ∧ vt < k * n ∧
    EmitLoopInv n k lo hi (p + 1) ord gs vDeg₀
      (gVerts.set vt u) (vGrps.set (u * k + d) gs.length) (vDeg.set u (d + 1)) := by
  intro u d vt
  have hlo_le := hl.p_bounds.1
  have hu_lt : u < n := hordLt u (List.getElem_mem (by omega))
  have hu_in_full : u ∈ listSlice ord lo hi :=
    (mem_listSlice_iff (by omega) (by omega)).mpr ⟨p, by omega, hlo_le, hp, rfl⟩
  have hu_not_prev : u ∉ listSlice ord lo p := by
    intro hmem
    obtain ⟨i, hi', _, hip, hiu⟩ := (mem_listSlice_iff hlo_le (by omega)).mp hmem
    have := List.nodup_iff_injective_getElem.mp hordNd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨p, by omega⟩) hiu
    have : i = p := congrArg Fin.val this
    omega
  have hd_eq : d = vDeg₀.getD u 0 := hl.vDeg_todo u hu_lt hu_not_prev
  have hd_lt : d < k := hd_eq ▸ hdegLt u hu_in_full
  have huk_lt : u * k + d < k * n := by
    have h1 : u * k + k = (u + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (u + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.mul_comm n k] at h2; omega
  have hvt_lt : vt < k * n := by dsimp only [vt]; omega
  refine ⟨hu_lt, hd_lt, huk_lt, hvt_lt, ?_⟩
  have hslice_next : listSlice ord lo (p + 1) = listSlice ord lo p ++ [u] :=
    listSlice_succ hlo_le (by omega)
  have hgvL := hl.gVerts_len
  have hvgL := hl.vGrps_len
  have hvdL := hl.vDeg_len
  refine ⟨⟨by omega, by omega⟩, by simp [hgvL], by simp [hvgL], by simp [hvdL],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg q hq
    have hlt := groupsTotalEntries_take_lt hg hq
    rw [List.getD_eq_getElem _ 0 (by simp [hgvL]; omega),
      List.getElem_set_ne (by dsimp only [vt]; omega),
      ← List.getD_eq_getElem _ 0 (by omega)]
    exact hl.old_gVerts g hg q hq
  · intro q hq
    by_cases hqp : q = p - lo
    · subst hqp
      rw [List.getD_eq_getElem _ 0 (by simp [hgvL]; exact hvt_lt), List.getElem_set_self]
      rw [List.getD_eq_getElem _ 0 (by omega)]
      have : lo + (p - lo) = p := by omega
      simp [this, u]
    · rw [List.getD_eq_getElem _ 0 (by simp [hgvL]; omega),
        List.getElem_set_ne (by dsimp only [vt]; omega),
        ← List.getD_eq_getElem _ 0 (by omega)]
      exact hl.new_gVerts q (by omega)
  · intro x hx
    rw [hslice_next, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hxu : x ≠ u := fun heq => hu_not_prev (heq ▸ hx)
      have hxlt : x < n := hordLt x (by
        obtain ⟨i, hi', _, _, rfl⟩ := (mem_listSlice_iff hl.p_bounds.1 (by omega)).mp hx
        exact List.getElem_mem hi')
      rw [List.getD_eq_getElem _ 0 (by simp [hvdL]; exact hxlt),
        List.getElem_set_ne (Ne.symm hxu), ← List.getD_eq_getElem _ 0 (by omega)]
      exact hl.vDeg_done x hx
    · rw [List.getD_eq_getElem _ 0 (by simp [hvdL]; exact hu_lt), List.getElem_set_self, hd_eq]
  · intro x hxlt hxnot
    rw [hslice_next, List.mem_append, List.mem_singleton] at hxnot
    push Not at hxnot
    rw [List.getD_eq_getElem _ 0 (by simp [hvdL]; exact hxlt),
      List.getElem_set_ne (Ne.symm hxnot.2), ← List.getD_eq_getElem _ 0 (by omega)]
    exact hl.vDeg_todo x hxlt hxnot.1
  · intro x hxlt hx
    rw [hslice_next, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hxu : x ≠ u := fun heq => hu_not_prev (heq ▸ hx)
      have hdx : (vDeg.set u (d + 1)).getD x 0 = vDeg.getD x 0 := by
        rw [List.getD_eq_getElem _ 0 (by simp [hvdL]; exact hxlt),
          List.getElem_set_ne (Ne.symm hxu), ← List.getD_eq_getElem _ 0 (by omega)]
      rw [hdx, ← hl.vGrps_done x hxlt hx]
      refine List.map_congr_left fun j hj => ?_
      have hjlt : j < vDeg.getD x 0 := List.mem_range.mp hj
      have hx_in_full : x ∈ listSlice ord lo hi := by
        obtain ⟨i, hi', hlo, hip, rfl⟩ := (mem_listSlice_iff hl.p_bounds.1 (by omega)).mp hx
        exact (mem_listSlice_iff (by omega) (by omega)).mpr ⟨i, hi', hlo, by omega, rfl⟩
      have hvd_le : vDeg.getD x 0 ≤ k := by
        rw [hl.vDeg_done x hx]; have := hdegLt x hx_in_full; omega
      have hne_idx : u * k + d ≠ x * k + j := by
        intro heq
        have hdiv1 : (u * k + d) / k = u := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd_lt, Nat.add_zero]
        have hdiv2 : (x * k + j) / k = x := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [heq] at hdiv1; exact hxu (hdiv1.symm.trans hdiv2).symm
      rw [List.getD_eq_getElem _ 0 (by simp [hvgL]; nlinarith),
        List.getElem_set_ne hne_idx, ← List.getD_eq_getElem _ 0 (by nlinarith)]
    · have hdu : (vDeg.set u (d + 1)).getD u 0 = d + 1 := by
        rw [List.getD_eq_getElem _ 0 (by simp [hvdL]; exact hu_lt), List.getElem_set_self]
      rw [hdu, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · rw [← hl.vGrps_todo u hu_lt hu_not_prev]
        refine List.map_congr_left fun j hj => ?_
        have hjlt : j < d := List.mem_range.mp hj
        rw [List.getD_eq_getElem _ 0 (by simp [hvgL]; omega),
          List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
      · rw [List.getD_eq_getElem _ 0 (by simp [hvgL]; exact huk_lt), List.getElem_set_self]
  · intro x hxlt hxnot
    rw [hslice_next, List.mem_append, List.mem_singleton] at hxnot
    push Not at hxnot
    have hdx : (vDeg.set u (d + 1)).getD x 0 = vDeg.getD x 0 := by
      rw [List.getD_eq_getElem _ 0 (by simp [hvdL]; exact hxlt),
        List.getElem_set_ne (Ne.symm hxnot.2), ← List.getD_eq_getElem _ 0 (by omega)]
    rw [hdx, ← hl.vGrps_todo x hxlt hxnot.1]
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < vDeg.getD x 0 := List.mem_range.mp hj
    have hvd_le : vDeg.getD x 0 ≤ k := by
      rw [hl.vDeg_todo x hxlt hxnot.1]; exact hinv.vDeg_le x hxlt
    have hne_idx : u * k + d ≠ x * k + j := by
      intro heq
      have hdiv1 : (u * k + d) / k = u := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd_lt, Nat.add_zero]
      have hdiv2 : (x * k + j) / k = x := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [heq] at hdiv1; exact hxnot.2 (hdiv1.symm.trans hdiv2).symm
    rw [List.getD_eq_getElem _ 0 (by simp [hvgL]; nlinarith),
      List.getElem_set_ne hne_idx, ← List.getD_eq_getElem _ 0 (by nlinarith)]

private theorem emitLoopInv_finish {n k lo hi : ℕ} {ord : List ℕ} {gs : List (List ℕ)}
    {gOff gVerts₀ vGrps₀ vDeg₀ gVerts vGrps vDeg : List ℕ}
    (hordLen : ord.length = n) (hordNd : ord.Nodup) (hordLt : ∀ u ∈ ord, u < n)
    (hlo : lo < hi) (hhi : hi ≤ n)
    (hinv : ProgGroupsInv n k gs gOff gVerts₀ vGrps₀ vDeg₀)
    (htot : groupsTotalEntries gs + (hi - lo) ≤ k * n)
    (hdegLt : ∀ u ∈ listSlice ord lo hi, vDeg₀.getD u 0 < k)
    (hl : EmitLoopInv n k lo hi hi ord gs vDeg₀ gVerts vGrps vDeg) :
    let C := listSlice ord lo hi
    let gOff' := (gOff.set gs.length (groupsTotalEntries gs)).set
      (gs.length + 1) (groupsTotalEntries gs + (hi - lo))
    ProgGroupsInv n k (gs ++ [C]) gOff' gVerts vGrps vDeg := by
  intro C gOff'
  have hClen : C.length = hi - lo := listSlice_length (by omega) (by omega)
  have hgsLen := hinv.len_le_tot
  have hgOffL := hinv.gOff_len
  refine ⟨by simp [gOff', hgOffL], hl.gVerts_len, hl.vGrps_len, hl.vDeg_len, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hinv.nonempty g hg
    · omega
  · intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hinv.nodup g hg
    · exact hordNd.drop.take
  · intro g hg u hu
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hinv.mem_lt g hg u hu
    · obtain ⟨i, hi', _, _, rfl⟩ := (mem_listSlice_iff (by omega) (by omega)).mp hu
      exact hordLt _ (List.getElem_mem hi')
  · unfold groupsTotalEntries at htot ⊢
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hClen]
    exact htot
  · intro g hg
    simp only [List.length_append, List.length_singleton] at hg
    by_cases hglast : g = gs.length + 1
    · subst hglast
      rw [List.getD_eq_getElem _ 0 (by simp [gOff', hgOffL]; omega), List.getElem_set_self]
      unfold groupsTotalEntries
      rw [List.take_of_length_le (by simp)]
      simp [hClen]
    · by_cases hgeq : g = gs.length
      · subst hgeq
        rw [List.getD_eq_getElem _ 0 (by simp [gOff', hgOffL]; omega),
          List.getElem_set_ne (by omega), List.getElem_set_self, List.take_left]
      · rw [List.getD_eq_getElem _ 0 (by simp [gOff', hgOffL]; omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          ← List.getD_eq_getElem _ 0 (by omega),
          List.take_append_of_le_length (by omega)]
        exact hinv.gOff_eq g (by omega)
  · intro g hg q hq
    simp only [List.length_append, List.length_singleton] at hg
    by_cases hglt : g < gs.length
    · rw [List.take_append_of_le_length (by omega)]
      have hget : (gs ++ [C])[g]'(by simp; omega) = gs[g]'hglt :=
        List.getElem_append_left hglt
      have hq' : q < (gs[g]'hglt).length := by rw [← hget]; exact hq
      simpa only [hget] using hl.old_gVerts g hglt q hq'
    · have hgeq : g = gs.length := by omega
      subst hgeq
      rw [List.take_left]
      have hget : (gs ++ [C])[gs.length]'(by simp) = C := by
        rw [List.getElem_append_right le_rfl]; simp
      have hq' : q < hi - lo := by rw [hget, hClen] at hq; exact hq
      rw [hl.new_gVerts q hq', List.getD_eq_getElem _ 0 (by omega)]
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton, C,
        listSlice, List.getElem_take, List.getElem_drop]
  · intro u hu
    by_cases hmem : u ∈ C
    · rw [hl.vDeg_done u hmem]; have := hdegLt u hmem; omega
    · rw [hl.vDeg_todo u hu hmem]; exact hinv.vDeg_le u hu
  · intro u hu
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.filter_singleton]
    have hpref : (List.range gs.length).filter (fun g => decide (u ∈ (gs ++ [C]).getD g [])) =
        (List.range gs.length).filter (fun g => decide (u ∈ gs.getD g [])) := by
      refine List.filter_congr fun g hg => ?_
      have hglt : g < gs.length := List.mem_range.mp hg
      rw [List.getD_eq_getElem _ [] (by simp; omega), List.getElem_append_left hglt,
        ← List.getD_eq_getElem _ [] hglt]
    have hlast : (gs ++ [C]).getD gs.length [] = C := by
      rw [List.getD_eq_getElem _ [] (by simp), List.getElem_append_right le_rfl]; simp
    rw [hpref, hlast]
    by_cases hmem : u ∈ C
    · simp only [hmem, decide_true, Bool.cond_true]
      exact hl.vGrps_done u hu hmem
    · simp only [hmem, decide_false, Bool.cond_false, List.append_nil]
      exact hl.vGrps_todo u hu hmem

theorem emitGroup_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitGroup) :
    Meets w p f ((emitGroupSpec w).withCost fun x _ => emitGroupCost (x.hi - x.lo)) := by
  sep_enter ⟨n, k, ord, lo, hi, gs, gOff₀, gVerts₀, vGrps₀, vDeg₀⟩
    with hordLen hordNd hordLt hlo hhi hinv htot hdegLt hbig hordA hgOffA hgVertsA hvGrpsA hvDegA
  have hgsLen := hinv.len_le_tot
  have hgOffL := hinv.gOff_len
  have hnumG_lt : gs.length < gOff₀.length := by omega
  sep_step; sep_step
  have hinit : EmitLoopInv n k lo hi lo ord gs vDeg₀ gVerts₀ vGrps₀ vDeg₀ := by
    refine ⟨⟨le_rfl, by omega⟩, hinv.gVerts_len, hinv.vGrps_len, hinv.vDeg_len,
      hinv.gVerts_eq, fun _ hq => by omega,
      fun _ h => by simp [listSlice_empty] at h,
      fun _ _ _ => rfl,
      fun _ _ h => by simp [listSlice_empty] at h,
      fun u hu _ => hinv.vGrps_eq u hu⟩
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let (pCur, gVerts, vGrps, vDeg, u₀, d₀) := st
      ⟨[ordA, lo, hi, k, gOffA, gVertsA, vGrpsA, vDegA, gs.length,
        groupsTotalEntries gs + (pCur - lo), pCur, u₀, d₀],
       EmitLoopInv n k lo hi pCur ord gs vDeg₀ gVerts vGrps vDeg,
       90 * (hi - pCur : ℤ) + 20,
       [Assn.list ordA ord,
        Assn.list gOffA (gOff₀.set gs.length (groupsTotalEntries gs)),
        Assn.list gVertsA gVerts,
        Assn.list vGrpsA vGrps,
        Assn.list vDegA vDeg]⟩)
    (fun st => hi - st.1)
    from (lo, gVerts₀, vGrps₀, vDeg₀, 0, 0)
    with ⟨pCur, gVerts, vGrps, vDeg, u₀, d₀⟩
  · have hl : EmitLoopInv n k lo hi pCur ord gs vDeg₀ gVerts vGrps vDeg := hinv_1
    have hp : pCur < hi := hcond
    have hstep := emitLoopInv_step hordLen hordNd hordLt hhi hinv htot hdegLt hl hp
    obtain ⟨hu_lt, hd_lt, huk_lt, hvt_lt, hlNext⟩ := hstep
    have hgvL := hl.gVerts_len
    have hvgL := hl.vGrps_len
    have hvdL := hl.vDeg_len
    have hp_ge : lo ≤ pCur := hl.p_bounds.1
    have huk_w : ord[pCur]'(by omega) * k < 2 ^ w := by omega
    have hd_eq_get : vDeg[ord[pCur]'(by omega)]'(by rw [hvdL]; exact hu_lt) =
        vDeg.getD (ord[pCur]'(by omega)) 0 :=
      (List.getD_eq_getElem vDeg 0 (by rw [hvdL]; exact hu_lt)).symm
    have hd1_w : vDeg.getD (ord[pCur]'(by omega)) 0 + 1 < 2 ^ w := by omega
    have hvt1_w : groupsTotalEntries gs + (pCur - lo) + 1 < 2 ^ w := by omega
    have hp1_w : pCur + 1 < 2 ^ w := by omega
    have hukd_lt' : ord[pCur]'(by omega) * k + vDeg.getD (ord[pCur]'(by omega)) 0 < vGrps.length := by
      rw [hvgL]; exact huk_lt
    sep_step; sep_step; sep_step; sep_step
    have hd' : d = vDeg.getD (ord[pCur]'(by omega)) 0 := hd.trans hd_eq_get
    have hukd_lt'' : ord[pCur]'(by omega) * k + d < vGrps.length := by rw [hd']; exact hukd_lt'
    have hd1_w' : d + 1 < 2 ^ w := by rw [hd']; exact hd1_w
    sep_run
    · rw [hd']; exact hlNext
  · have hl : EmitLoopInv n k lo hi pCur ord gs vDeg₀ gVerts vGrps vDeg := hinv_1
    have hpeq : pCur = hi := by have := hl.p_bounds.2; omega
    subst hpeq
    have hfin := emitLoopInv_finish hordLen hordNd hordLt hlo hhi hinv htot hdegLt hl
    have hnumG1_lt : gs.length + 1 < gOff₀.length := by omega
    sep_run
    · exact hl.vDeg_todo
    · exact hl.vDeg_done
  · unfold emitGroupCost; omega

end Arboricity.Choose
