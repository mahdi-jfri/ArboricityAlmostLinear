module

public import Arboricity.Choose.ProgGroups
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec

/-!
# Group formation across one color and all colors (`formGroupsColor`, `buildAllGroups`)

This file implements and verifies:
* `formGroupsColor`: scans `ord[1 .. n - 1]` left to right (Algorithm 2, lines 5–15) and calls
  `emitGroup` to append `progFormGroupsInt W denom ord.tail [] 0 = formGroups w ord.tail` to
  the group tables in `O(n)` steps.
* `buildAllGroups`: loops over colors `ci = 0, …, k - 1`, calling `dfsColor` and
  `formGroupsColor`, producing the exact group list `allGroups I` (`Arboricity/Choose/Defs.lean`)
  in `O(m + k n)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### `formGroupsColor` -/

/-- Scan `ord[1 .. n - 1]` left to right and append the groups of weight `≥ 1/3` (i.e.
`denom ≤ 3 * sum`) to `(gOff, gVerts, vGrps, vDeg)`, updating `[numG, vTot]` at `state`. -/
wram_def formGroupsColor (emitP : ℕ) (ord, n, k, wAddr, denom, gOff, gVerts, vGrps, vDeg, state) {
  numG := mem[state]
  vTot := mem[state + 1]
  startIdx := 1
  s := 0
  idx := 1
  while idx < n {
    v := mem[ord + idx]
    wv := mem[wAddr + v]
    if 3 * wv < denom {
      s := s + wv
      if 3 * s < denom {
        skip
      } else {
        vTot := emitP(ord, startIdx, idx + 1, k, gOff, gVerts, vGrps, vDeg, numG, vTot)
        numG := numG + 1
        startIdx := idx + 1
        s := 0
      }
    } else {
      vTot := emitP(ord, idx, idx + 1, k, gOff, gVerts, vGrps, vDeg, numG, vTot)
      numG := numG + 1
      startIdx := idx + 1
      s := 0
    }
    idx := idx + 1
  }
  mem[state] := numG
  mem[state + 1] := vTot
  return 0
}

/-- Named input tuple for `formGroupsColorSpec`. -/
structure ProgFormColorArgs where
  n : ℕ
  k : ℕ
  ci : ℕ
  ord : List ℕ
  W : List ℕ
  denom : ℕ
  gs₀ : List (List ℕ)
  gOff₀ : List ℕ
  gVerts₀ : List ℕ
  vGrps₀ : List ℕ
  vDeg₀ : List ℕ

/-- Specification of `formGroupsColor` without cost. -/
def formGroupsColorSpec (w : ℕ) : Spec ProgFormColorArgs where
  pre := fun x args =>
    ⨆ (ordA : ℕ) (wAddr : ℕ) (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (stateA : ℕ),
      ⌜args = [ordA, x.n, x.k, wAddr, x.denom, gOffA, gVertsA, vGrpsA, vDegA, stateA] ∧
        1 ≤ x.n ∧ x.ci < x.k ∧ 1 ≤ x.denom ∧
        x.ord.length = x.n ∧ x.ord.Nodup ∧ (∀ u ∈ x.ord, u < x.n) ∧
        x.W.length = x.n ∧
        ProgGroupsInv x.n x.k x.gs₀ x.gOff₀ x.gVerts₀ x.vGrps₀ x.vDeg₀ ∧
        groupsTotalEntries x.gs₀ ≤ x.ci * x.n ∧
        (∀ u < x.n, x.vDeg₀.getD u 0 ≤ x.ci) ∧
        x.k * x.n + x.k + 4 < 2 ^ w ∧
        (∀ v < x.n, 3 * x.W.getD v 0 < 2 ^ w) ∧
        2 * x.denom < 2 ^ w ∧
        ordA + x.n < 2 ^ w ∧ wAddr + x.n ≤ 2 ^ w ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧ gVertsA + x.k * x.n < 2 ^ w ∧
        vGrpsA + x.k * x.n < 2 ^ w ∧ vDegA + x.n < 2 ^ w ∧
        stateA + 2 < 2 ^ w⌝ *
      Assn.list ordA x.ord *
      Assn.list wAddr x.W *
      Assn.list gOffA x.gOff₀ *
      Assn.list gVertsA x.gVerts₀ *
      Assn.list vGrpsA x.vGrps₀ *
      Assn.list vDegA x.vDeg₀ *
      Assn.list stateA [x.gs₀.length, groupsTotalEntries x.gs₀]
  post := fun x args v =>
    ⨆ (ordA : ℕ) (wAddr : ℕ) (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (stateA : ℕ)
      (gOff' : List ℕ) (gVerts' : List ℕ) (vGrps' : List ℕ) (vDeg' : List ℕ),
      ⌜args = [ordA, x.n, x.k, wAddr, x.denom, gOffA, gVertsA, vGrpsA, vDegA, stateA] ∧
        v = 0 ∧
        ProgGroupsInv x.n x.k (x.gs₀ ++ progFormGroupsInt x.W x.denom x.ord.tail [] 0)
          gOff' gVerts' vGrps' vDeg' ∧
        groupsTotalEntries (x.gs₀ ++ progFormGroupsInt x.W x.denom x.ord.tail [] 0) ≤
          (x.ci + 1) * x.n ∧
        (∀ u < x.n, vDeg'.getD u 0 ≤ x.ci + 1)⌝ *
      Assn.list ordA x.ord *
      Assn.list wAddr x.W *
      Assn.list gOffA gOff' *
      Assn.list gVertsA gVerts' *
      Assn.list vGrpsA vGrps' *
      Assn.list vDegA vDeg' *
      Assn.list stateA
        [(x.gs₀ ++ progFormGroupsInt x.W x.denom x.ord.tail [] 0).length,
         groupsTotalEntries (x.gs₀ ++ progFormGroupsInt x.W x.denom x.ord.tail [] 0)]

/-- Cost of `formGroupsColor` on `n` vertices. -/
def formGroupsColorCost (n : ℕ) : ℕ := 260 * n + 80

private structure FormColorInv (n k ci : ℕ) (ord W : List ℕ) (denom : ℕ)
    (gs₀ : List (List ℕ)) (idx startIdx s : ℕ) (gs : List (List ℕ))
    (gOff gVerts vGrps vDeg : List ℕ) : Prop where
  bounds : 1 ≤ startIdx ∧ startIdx ≤ idx ∧ idx ≤ n
  s_lt : 3 * s < denom
  suffix_eq : gs ++ progFormGroupsInt W denom (ord.drop idx) (listSlice ord startIdx idx) s =
    gs₀ ++ progFormGroupsInt W denom ord.tail [] 0
  groups_inv : ProgGroupsInv n k gs gOff gVerts vGrps vDeg
  tot_le : groupsTotalEntries gs ≤ ci * n + (startIdx - 1)
  deg_le : ∀ u < n, vDeg.getD u 0 ≤ ci + 1
  deg_rem : ∀ i, i < n → startIdx ≤ i → vDeg.getD (ord.getD i 0) 0 ≤ ci

private theorem mem_listSlice_lt_deg {n ci lo hi : ℕ} {ord vDeg : List ℕ}
    (hordLen : ord.length = n) (hhi : hi ≤ n)
    (hrem : ∀ i, i < n → lo ≤ i → vDeg.getD (ord.getD i 0) 0 ≤ ci) :
    ∀ u ∈ listSlice ord lo hi, vDeg.getD u 0 ≤ ci := by
  intro u hu
  unfold listSlice at hu
  rw [List.mem_iff_getElem] at hu
  obtain ⟨q, hq, rfl⟩ := hu
  simp only [List.length_take, List.length_drop] at hq
  have hq' : q < hi - lo := by omega
  rw [List.getElem_take, List.getElem_drop]
  have hget : ord[lo + q]'(by omega) = ord.getD (lo + q) 0 :=
    (List.getD_eq_getElem ord 0 (by omega)).symm
  rw [hget]
  exact hrem (lo + q) (by omega) (by omega)

private theorem formColorInv_emit {n k ci idx startIdx s lo : ℕ}
    {ord W : List ℕ} {denom : ℕ} {gs₀ gs : List (List ℕ)}
    {gOff gVerts vGrps vDeg gOff' gVerts' vGrps' vDeg' : List ℕ}
    (hordLen : ord.length = n) (hordNd : ord.Nodup) (hordLt : ∀ u ∈ ord, u < n)
    (hinv : FormColorInv n k ci ord W denom gs₀ idx startIdx s gs gOff gVerts vGrps vDeg)
    (hidx : idx < n) (hlo_ge : startIdx ≤ lo) (hlo_le : lo ≤ idx)
    (hsuf : (gs ++ [listSlice ord lo (idx + 1)]) ++
        progFormGroupsInt W denom (ord.drop (idx + 1)) [] 0 =
      gs₀ ++ progFormGroupsInt W denom ord.tail [] 0)
    (hinv' : ProgGroupsInv n k (gs ++ [listSlice ord lo (idx + 1)]) gOff' gVerts' vGrps' vDeg')
    (hdeg_out : ∀ u < n, u ∉ listSlice ord lo (idx + 1) → vDeg'.getD u 0 = vDeg.getD u 0)
    (hdeg_in : ∀ u ∈ listSlice ord lo (idx + 1), vDeg'.getD u 0 = vDeg.getD u 0 + 1) :
    FormColorInv n k ci ord W denom gs₀ (idx + 1) (idx + 1) 0
      (gs ++ [listSlice ord lo (idx + 1)]) gOff' gVerts' vGrps' vDeg' := by
  have hb := hinv.bounds
  have htot' : groupsTotalEntries (gs ++ [listSlice ord lo (idx + 1)]) ≤ ci * n + idx := by
    unfold groupsTotalEntries
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [listSlice_length (by omega) (by omega)]
    have := hinv.tot_le
    unfold groupsTotalEntries at this
    omega
  refine ⟨⟨by omega, le_rfl, by omega⟩, by have := hinv.s_lt; omega, ?_, hinv', by simpa using htot',
    ?_, ?_⟩
  · simpa [listSlice_empty] using hsuf
  · intro u hu
    by_cases hmem : u ∈ listSlice ord lo (idx + 1)
    · rw [hdeg_in u hmem]
      have hle := mem_listSlice_lt_deg hordLen (by omega)
        (fun i hi hge => hinv.deg_rem i hi (by omega)) u hmem
      omega
    · rw [hdeg_out u hu hmem]
      exact hinv.deg_le u hu
  · intro i hi hge
    have hu_lt : ord.getD i 0 < n := by
      rw [List.getD_eq_getElem ord 0 (by omega)]
      exact hordLt _ (List.getElem_mem (by omega))
    have hu_not : ord.getD i 0 ∉ listSlice ord lo (idx + 1) := by
      intro hmem
      unfold listSlice at hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨q, hq, hqu⟩ := hmem
      simp only [List.length_take, List.length_drop] at hq
      have hq' : q < idx + 1 - lo := by omega
      rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem ord 0 (by omega)] at hqu
      have hinj := List.nodup_iff_injective_getElem.mp hordNd
        (a₁ := ⟨lo + q, by omega⟩) (a₂ := ⟨i, by omega⟩) hqu
      have : lo + q = i := congrArg Fin.val hinj
      omega
    rw [hdeg_out (ord.getD i 0) hu_lt hu_not]
    exact hinv.deg_rem i hi (by omega)

private theorem groupsTotalEntries_append_slice {gs : List (List ℕ)} {ord : List ℕ} {lo hi : ℕ}
    (h1 : lo ≤ hi) (h2 : hi ≤ ord.length) :
    groupsTotalEntries (gs ++ [listSlice ord lo hi]) = groupsTotalEntries gs + (hi - lo) := by
  unfold groupsTotalEntries
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    listSlice_length h1 h2]

theorem formGroupsColor_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hproc : p.procs[f]? = some (formGroupsColor emitP))
    (hemit : Meets w p emitP ((emitGroupSpec w).withCost fun x _ => emitGroupCost (x.hi - x.lo))) :
    Meets w p f ((formGroupsColorSpec w).withCost fun x _ => formGroupsColorCost x.n) := by
  sep_enter ⟨n, k, ci, ord, W, denom, gs₀, gOff₀, gVerts₀, vGrps₀, vDeg₀⟩
    with hn hci hdenom hordLen hordNd hordLt hWlen hinv₀ htot₀ hdeg₀ hbig hWfit hDfit
      hordA hwAddr hgOffA hgVertsA hvGrpsA hvDegA hstateA
  have hcin : ci * n + n ≤ k * n := by
    have : ci * n + n = (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    rw [this]; exact Nat.mul_le_mul_right n (by omega)
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hinit : FormColorInv n k ci ord W denom gs₀ 1 1 0 gs₀ gOff₀ gVerts₀ vGrps₀ vDeg₀ := by
    refine ⟨⟨le_rfl, le_rfl, hn⟩, by omega, ?_, hinv₀, by omega,
      fun u hu => by have := hdeg₀ u hu; omega,
      fun i hi _ => hdeg₀ _ (by rw [List.getD_eq_getElem ord 0 (by omega)]; exact hordLt _ (List.getElem_mem (by omega)))⟩
    have hdrop1 : ord.drop 1 = ord.tail := by cases ord <;> rfl
    rw [hdrop1, listSlice_empty]
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let (idx, startIdx, s, gs, gOff, gVerts, vGrps, vDeg, v₀, wv₀) := st
      ⟨[ordA, n, k, wAddr, denom, gOffA, gVertsA, vGrpsA, vDegA, stateA,
        gs.length, groupsTotalEntries gs, startIdx, s, idx, v₀, wv₀],
       FormColorInv n k ci ord W denom gs₀ idx startIdx s gs gOff gVerts vGrps vDeg,
       100 * (n - startIdx : ℤ) + 150 * (n - idx : ℤ) + 30,
       [Assn.list ordA ord,
        Assn.list wAddr W,
        Assn.list gOffA gOff,
        Assn.list gVertsA gVerts,
        Assn.list vGrpsA vGrps,
        Assn.list vDegA vDeg,
        Assn.list stateA [gs₀.length, groupsTotalEntries gs₀]]⟩)
    (fun st => n - st.1)
    from (1, 1, 0, gs₀, gOff₀, gVerts₀, vGrps₀, vDeg₀, 0, 0)
    with ⟨idx, startIdx, s, gs, gOff, gVerts, vGrps, vDeg, v₀, wv₀⟩
  · have hfc : FormColorInv n k ci ord W denom gs₀ idx startIdx s gs gOff gVerts vGrps vDeg := hinv
    have hidx : idx < n := hcond
    have hb := hfc.bounds
    have hs_lt := hfc.s_lt
    have hgi := hfc.groups_inv
    have htot := hfc.tot_le
    have hgsLen := hgi.len_le_tot
    have hv_lt : ord[idx]'(by omega) < n := hordLt _ (List.getElem_mem (by omega))
    have hwv_get : W[ord[idx]'(by omega)]'(by omega) = W.getD (ord[idx]'(by omega)) 0 :=
      (List.getD_eq_getElem W 0 (by omega)).symm
    have h3wv_w : 3 * W.getD (ord[idx]'(by omega)) 0 < 2 ^ w := hWfit _ hv_lt
    have hdrop_eq : ord.drop idx = ord[idx]'(by omega) :: ord.drop (idx + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hsuf := hfc.suffix_eq
    rw [hdrop_eq, progFormGroupsInt] at hsuf
    sep_step; sep_step; sep_step
    · -- Branch `3 * wv < denom`
      have h3wv_lt : 3 * W.getD (ord[idx]'(by omega)) 0 < denom := by
        rw [hwv, hwv_get] at hcond_1; exact hcond_1
      have hnot1 : ¬ (denom ≤ 3 * W.getD (ord[idx]'(by omega)) 0) := by omega
      simp only [hnot1, ↓reduceIte] at hsuf
      have hswv_w : s + W.getD (ord[idx]'(by omega)) 0 < 2 ^ w := by omega
      have h3swv_w : 3 * (s + W.getD (ord[idx]'(by omega)) 0) < 2 ^ w := by omega
      have hslice_next : listSlice ord startIdx (idx + 1) =
          listSlice ord startIdx idx ++ [ord[idx]'(by omega)] :=
        listSlice_succ hb.2.1 (by omega)
      have hwv_eq : wv = W.getD (ord[idx]'(by omega)) 0 := hwv.trans hwv_get
      rw [hwv_eq] at *
      sep_step; sep_step; sep_step
      · -- Inner `3 * (s + wv) < denom`: continue collecting
        have hnot2 : ¬ (denom ≤ 3 * (s + W.getD (ord[idx]'(by omega)) 0)) := by omega
        simp only [hnot2, ↓reduceIte] at hsuf
        have hfcNext : FormColorInv n k ci ord W denom gs₀ (idx + 1) startIdx
            (s + W.getD (ord[idx]'(by omega)) 0) gs gOff gVerts vGrps vDeg := by
          refine ⟨⟨hb.1, by omega, by omega⟩, by omega, ?_, hgi, htot, hfc.deg_le, hfc.deg_rem⟩
          rw [hslice_next]; exact hsuf
        sep_run
      · -- Inner `denom ≤ 3 * (s + wv)`: emit `listSlice ord startIdx (idx + 1)`
        have hge2 : denom ≤ 3 * (s + W.getD (ord[idx]'(by omega)) 0) := by omega
        simp only [hge2, ↓reduceIte] at hsuf
        have htot_emit : groupsTotalEntries gs + (idx + 1 - startIdx) ≤ k * n := by omega
        have hdeg_emit : ∀ u ∈ listSlice ord startIdx (idx + 1), vDeg.getD u 0 < k := by
          intro u hu
          have := mem_listSlice_lt_deg hordLen (by omega) hfc.deg_rem u hu
          omega
        sep_step
        sep_step from (⟨n, k, ord, startIdx, idx + 1, gs, gOff, gVerts, vGrps, vDeg⟩ : ProgEmitArgs)
          with hgi' hdeg_out hdeg_in
        have hsuf' : (gs ++ [listSlice ord startIdx (idx + 1)]) ++
            progFormGroupsInt W denom (ord.drop (idx + 1)) [] 0 =
          gs₀ ++ progFormGroupsInt W denom ord.tail [] 0 := by
          rw [List.append_assoc, List.singleton_append, hslice_next]; exact hsuf
        have hfcNext := formColorInv_emit hordLen hordNd hordLt hfc hidx le_rfl hb.2.1
          hsuf' hgi' hdeg_out hdeg_in
        have htotEq := groupsTotalEntries_append_slice (gs := gs) (ord := ord)
          (lo := startIdx) (hi := idx + 1) (by omega) (by omega)
        have hlenEq : (gs ++ [listSlice ord startIdx (idx + 1)]).length = gs.length + 1 := by simp
        sep_run
        sep_exists (idx + 1, idx + 1, 0, gs ++ [listSlice ord startIdx (idx + 1)],
          gOff', gVerts', vGrps', vDeg', ord[idx]'(by omega), W.getD (ord[idx]'(by omega)) 0)
        · unfold emitGroupCost; omega
    · -- Branch `denom ≤ 3 * wv`: emit singleton `listSlice ord idx (idx + 1)`
      have hge1 : denom ≤ 3 * W.getD (ord[idx]'(by omega)) 0 := by
        rw [hwv, hwv_get] at hcond_1; omega
      simp only [hge1, ↓reduceIte] at hsuf
      have htot_emit : groupsTotalEntries gs + (idx + 1 - idx) ≤ k * n := by omega
      have hdeg_emit : ∀ u ∈ listSlice ord idx (idx + 1), vDeg.getD u 0 < k := by
        intro u hu
        have := mem_listSlice_lt_deg hordLen (by omega)
          (fun i hi hge => hfc.deg_rem i hi (by omega)) u hu
        omega
      sep_step
      sep_step from (⟨n, k, ord, idx, idx + 1, gs, gOff, gVerts, vGrps, vDeg⟩ : ProgEmitArgs)
        with hgi' hdeg_out hdeg_in
      have hsuf' : (gs ++ [listSlice ord idx (idx + 1)]) ++
          progFormGroupsInt W denom (ord.drop (idx + 1)) [] 0 =
        gs₀ ++ progFormGroupsInt W denom ord.tail [] 0 := by
        rw [List.append_assoc, List.singleton_append, listSlice_singleton (by omega)]; exact hsuf
      have hfcNext := formColorInv_emit hordLen hordNd hordLt hfc hidx hb.2.1 le_rfl
        hsuf' hgi' hdeg_out hdeg_in
      have htotEq := groupsTotalEntries_append_slice (gs := gs) (ord := ord)
        (lo := idx) (hi := idx + 1) (by omega) (by omega)
      have hlenEq : (gs ++ [listSlice ord idx (idx + 1)]).length = gs.length + 1 := by simp
      sep_run
      sep_exists (idx + 1, idx + 1, 0, gs ++ [listSlice ord idx (idx + 1)],
        gOff', gVerts', vGrps', vDeg', ord[idx]'(by omega), W.getD (ord[idx]'(by omega)) 0)
      · unfold emitGroupCost; omega
  · -- Loop exit: `idx = n`
    have hfc : FormColorInv n k ci ord W denom gs₀ idx startIdx s gs gOff gVerts vGrps vDeg := hinv
    have hb := hfc.bounds
    have hidxEq : idx = n := by omega
    have hgsEq : gs = gs₀ ++ progFormGroupsInt W denom ord.tail [] 0 := by
      have hs := hfc.suffix_eq
      rw [hidxEq, ← hordLen, List.drop_length, progFormGroupsInt, List.append_nil] at hs
      exact hs
    have htotEnd : groupsTotalEntries gs ≤ (ci + 1) * n := by
      have := hfc.tot_le
      have hmul : (ci + 1) * n = ci * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hgi := hfc.groups_inv
    have hdegEnd := hfc.deg_le
    subst hgsEq
    sep_run
  · -- Loop entry
    unfold formGroupsColorCost; omega

/-! ### `buildAllGroups` across all `k` colors -/

/-- Prefix of `allGroups I` across colors `1, …, ci`. -/
def allGroupsPrefix (I : ChooseInput) (ci : ℕ) : List (List ℕ) :=
  ((List.range ci).map (· + 1)).flatMap (colorGroups I)

theorem allGroupsPrefix_zero (I : ChooseInput) : allGroupsPrefix I 0 = [] := rfl

theorem allGroupsPrefix_full (I : ChooseInput) : allGroupsPrefix I I.k = allGroups I := rfl

theorem allGroupsPrefix_succ (I : ChooseInput) (ci : ℕ) :
    allGroupsPrefix I (ci + 1) = allGroupsPrefix I ci ++ colorGroups I (ci + 1) := by
  simp [allGroupsPrefix, List.range_succ, List.flatMap_append]

/-- Build `allGroups I` across all `k` colors by running `dfsColor` and `formGroupsColor` for
each color `ci = 0, …, k - 1`. -/
wram_def buildAllGroups (dfsP formP : ℕ)
    (off, nbr, n, k, r, wAddr, denom, vis, ord, stkV, stkP, gOff, gVerts, vGrps, vDeg, state) {
  ci := 0
  while ci < k {
    x := dfsP(off, nbr, n, ci, r, vis, ord, stkV, stkP)
    x := formP(ord, n, k, wAddr, denom, gOff, gVerts, vGrps, vDeg, state)
    ci := ci + 1
  }
  return 0
}

/-- Specification of `buildAllGroups` without cost. -/
def buildAllGroupsSpec (w : ℕ) : Spec (ChooseInput × (ℕ → ℕ) × List ℕ × ℕ) where
  pre := fun (I, c, W, denom) args =>
    ⨆ (off : ℕ) (nbr : ℕ) (wAddr : ℕ) (vis : ℕ) (ord : ℕ) (stkV : ℕ) (stkP : ℕ)
      (gOff : ℕ) (gVerts : ℕ) (vGrps : ℕ) (vDeg : ℕ) (state : ℕ),
      ⌜args = [off, nbr, I.G.n, I.k, I.r, wAddr, denom, vis, ord, stkV, stkP,
          gOff, gVerts, vGrps, vDeg, state] ∧
        1 ≤ I.k ∧ 1 ≤ denom ∧
        (∀ i, 1 ≤ i → i ≤ I.k → I.F i = progColorEdges I.G c i) ∧
        W.length = I.G.n ∧
        (∀ v < I.G.n, I.w v = (W.getD v 0 : ℚ) / (denom : ℚ)) ∧
        I.k * I.G.n + I.k + 2 * I.G.m + 4 < 2 ^ w ∧
        (∀ v < I.G.n, 3 * W.getD v 0 < 2 ^ w) ∧
        2 * denom < 2 ^ w ∧
        off + I.k * I.G.n + 1 < 2 ^ w ∧ nbr + 2 * I.G.m < 2 ^ w ∧
        wAddr + I.G.n ≤ 2 ^ w ∧ vis + I.G.n < 2 ^ w ∧ ord + I.G.n < 2 ^ w ∧
        stkV + I.G.n < 2 ^ w ∧ stkP + I.G.n < 2 ^ w ∧
        gOff + I.k * I.G.n + 1 < 2 ^ w ∧ gVerts + I.k * I.G.n < 2 ^ w ∧
        vGrps + I.k * I.G.n < 2 ^ w ∧ vDeg + I.G.n < 2 ^ w ∧
        state + 2 < 2 ^ w⌝ *
      Assn.adj off nbr (I.k * I.G.n) (progColorAdj I.G c I.k) *
      Assn.list wAddr W *
      Assn.free vis I.G.n *
      Assn.free ord I.G.n *
      Assn.free stkV I.G.n *
      Assn.free stkP I.G.n *
      Assn.free gOff (I.k * I.G.n + 1) *
      Assn.free gVerts (I.k * I.G.n) *
      Assn.free vGrps (I.k * I.G.n) *
      Assn.free vDeg I.G.n *
      Assn.free state 2
  post := fun (I, c, W, denom) args v =>
    ⨆ (off : ℕ) (nbr : ℕ) (wAddr : ℕ) (vis : ℕ) (ord : ℕ) (stkV : ℕ) (stkP : ℕ)
      (gOff : ℕ) (gVerts : ℕ) (vGrps : ℕ) (vDeg : ℕ) (state : ℕ)
      (gOffL : List ℕ) (gVertsL : List ℕ) (vGrpsL : List ℕ) (vDegL : List ℕ),
      ⌜args = [off, nbr, I.G.n, I.k, I.r, wAddr, denom, vis, ord, stkV, stkP,
          gOff, gVerts, vGrps, vDeg, state] ∧
        v = 0 ∧
        ProgGroupsInv I.G.n I.k (allGroups I) gOffL gVertsL vGrpsL vDegL⌝ *
      Assn.adj off nbr (I.k * I.G.n) (progColorAdj I.G c I.k) *
      Assn.list wAddr W *
      Assn.list gOff gOffL *
      Assn.list gVerts gVertsL *
      Assn.list vGrps vGrpsL *
      Assn.list vDeg vDegL *
      Assn.list state [(allGroups I).length, groupsTotalEntries (allGroups I)]

/-- Cost of `buildAllGroups`. -/
def buildAllGroupsCost (n m k : ℕ) : ℕ :=
  260 * m + 390 * (k * n) + 220 * k + 40

private structure AllGrpInv (I : ChooseInput) (ci : ℕ)
    (visL ordL stkVL stkPL gOffL gVertsL vGrpsL vDegL : List ℕ) : Prop where
  ci_le : ci ≤ I.k
  vis_len : visL.length = I.G.n
  vis_le : ∀ v < I.G.n, visL.getD v 0 ≤ ci
  ord_len : ordL.length = I.G.n
  stkV_len : stkVL.length = I.G.n
  stkP_len : stkPL.length = I.G.n
  groups_inv : ProgGroupsInv I.G.n I.k (allGroupsPrefix I ci) gOffL gVertsL vGrpsL vDegL
  tot_le : groupsTotalEntries (allGroupsPrefix I ci) ≤ ci * I.G.n
  deg_le : ∀ u < I.G.n, vDegL.getD u 0 ≤ ci

theorem buildAllGroups_meets {w : ℕ} {p : Program} {f dfsP formP : ℕ}
    (hproc : p.procs[f]? = some (buildAllGroups dfsP formP))
    (hdfs : Meets w p dfsP ((dfsColorSpec w).withCost fun x _ => dfsColorCost x.G x.c x.k x.ci))
    (hform : Meets w p formP ((formGroupsColorSpec w).withCost fun x _ => formGroupsColorCost x.n)) :
    Meets w p f ((buildAllGroupsSpec w).withCost fun x _ =>
      buildAllGroupsCost x.1.G.n x.1.G.m x.1.k) := by
  sep_enter ⟨I, c, W, denom⟩
    with hk hdenom hF_eq hWlen hw_eq hbig hWfit hDfit hoff hnbr hwAddr hvisA hordA
      hstkVA hstkPA hgOffA hgVertsA hvGrpsA hvDegA hstateA
  have hG : I.G.IsValid := I.valid
  have hr : I.r < I.G.n := I.root_lt
  have hn : 1 ≤ I.G.n := by omega
  set adj := progColorAdj I.G c I.k
  have hstart_le : start adj (I.k * I.G.n) ≤ 2 * I.G.m := by
    have h1 : start adj (I.k * I.G.n) = (progColorDirEdges I.G c I.k).length :=
      start_adjOf_eq (fun x hx => (progColorDirEdges_bounds hG c I.k x hx).1)
    have h2 := progColorDirEdges_length_le I.G c I.k
    omega
  -- Unfold `Assn.free` into `Assn.list _ (List.replicate _ 0)`
  have hfree2 : Assn.free state 2 = Assn.list state [0, 0] := rfl
  sep_apply hfree2
  sep_step
  have hinit : AllGrpInv I 0 (List.replicate I.G.n 0) (List.replicate I.G.n 0)
      (List.replicate I.G.n 0) (List.replicate I.G.n 0)
      (List.replicate (I.k * I.G.n + 1) 0) (List.replicate (I.k * I.G.n) 0)
      (List.replicate (I.k * I.G.n) 0) (List.replicate I.G.n 0) := by
    refine ⟨Nat.zero_le _, by simp, ?_, by simp, by simp, by simp,
      progGroupsInv_init I.G.n I.k, by simp [allGroupsPrefix_zero, groupsTotalEntries], ?_⟩
    · intro v hv; rw [List.getD_eq_getElem _ 0 (by simp; exact hv), List.getElem_replicate]
    · intro u hu; rw [List.getD_eq_getElem _ 0 (by simp; exact hu), List.getElem_replicate]
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
        List ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
      let (ci, visL, ordL, stkVL, stkPL, gOffL, gVertsL, vGrpsL, vDegL, x₀) := st
      let gs := allGroupsPrefix I ci
      ⟨[off, nbr, I.G.n, I.k, I.r, wAddr, denom, vis, ord, stkV, stkP,
        gOff, gVerts, vGrps, vDeg, state, ci, x₀],
       AllGrpInv I ci visL ordL stkVL stkPL gOffL gVertsL vGrpsL vDegL,
       130 * (start adj (I.k * I.G.n) - start adj (ci * I.G.n) : ℤ) +
         (390 * (I.G.n : ℤ) + 220) * (I.k - ci : ℤ) + 20,
       [Assn.adj off nbr (I.k * I.G.n) adj,
        Assn.list wAddr W,
        Assn.list vis visL,
        Assn.list ord ordL,
        Assn.list stkV stkVL,
        Assn.list stkP stkPL,
        Assn.list gOff gOffL,
        Assn.list gVerts gVertsL,
        Assn.list vGrps vGrpsL,
        Assn.list vDeg vDegL,
        Assn.list state [gs.length, groupsTotalEntries gs]]⟩)
    (fun st => I.k - st.1)
    from (0, List.replicate I.G.n 0, List.replicate I.G.n 0, List.replicate I.G.n 0,
      List.replicate I.G.n 0, List.replicate (I.k * I.G.n + 1) 0,
      List.replicate (I.k * I.G.n) 0, List.replicate (I.k * I.G.n) 0,
      List.replicate I.G.n 0, 0)
    with ⟨ci, visL, ordL, stkVL, stkPL, gOffL, gVertsL, vGrpsL, vDegL, x₀⟩
  · have ha : AllGrpInv I ci visL ordL stkVL stkPL gOffL gVertsL vGrpsL vDegL := hinv
    have hci : ci < I.k := hcond
    have hFci : I.F (ci + 1) = progColorEdges I.G c (ci + 1) := hF_eq (ci + 1) (by omega) (by omega)
    have hTree : IsSpanningTree I.G (progColorEdges I.G c (ci + 1)) :=
      hFci ▸ I.is_tree (ci + 1) (by omega) (by omega)
    have hvisL := ha.vis_len
    have hvisLe := ha.vis_le
    have hordL := ha.ord_len
    have hstkVL := ha.stkV_len
    have hstkPL := ha.stkP_len
    have hgi := ha.groups_inv
    have htot := ha.tot_le
    have hdeg := ha.deg_le
    sep_step from (⟨I.G, c, I.k, ci, I.r, visL, ordL, stkVL, stkPL⟩ : ProgDfsArgs)
      with hvisL' hvisLe' hstkVL' hstkPL'
    set ordDfs := dfsOrder I.G (progColorEdges I.G c (ci + 1)) I.r
    have hordDfsLen : ordDfs.length = I.G.n := dfsOrder_length hG hTree hr
    have hordDfsNd : ordDfs.Nodup := dfsOrder_nodup hG hTree hr
    have hordDfsLt : ∀ u ∈ ordDfs, u < I.G.n := fun u hu => (mem_dfsOrder_iff hG hTree hr u).mp hu
    sep_step from (⟨I.G.n, I.k, ci, ordDfs, W, denom, allGroupsPrefix I ci,
      gOffL, gVertsL, vGrpsL, vDegL⟩ : ProgFormColorArgs)
      with hgi' htot' hdeg'
    have hcg_eq : progFormGroupsInt W denom ordDfs.tail [] 0 = colorGroups I (ci + 1) := by
      unfold colorGroups
      rw [hFci]
      refine (formGroups_eq_int hdenom (fun v hv => hw_eq v (by omega)) ?_).symm
      intro v hv
      rw [hWlen]; exact hordDfsLt v (List.mem_of_mem_tail hv)
    have hpref_next : allGroupsPrefix I ci ++ progFormGroupsInt W denom ordDfs.tail [] 0 =
        allGroupsPrefix I (ci + 1) := by
      rw [hcg_eq, ← allGroupsPrefix_succ]
    rw [hpref_next] at hgi' htot' ⊢
    have haNext : AllGrpInv I (ci + 1) visL' ordDfs stkVBuf' stkPBuf'
        gOff' gVerts' vGrps' vDeg' :=
      ⟨by omega, hvisL', hvisLe', hordDfsLen, hstkVL', hstkPL', hgi', htot', hdeg'⟩
    have hst_mono1 : start adj (ci * I.G.n) ≤ start adj ((ci + 1) * I.G.n) :=
      start_mono adj (Nat.mul_le_mul_right I.G.n (Nat.le_succ ci))
    have hst_mono2 : start adj ((ci + 1) * I.G.n) ≤ start adj (I.k * I.G.n) :=
      start_mono adj (Nat.mul_le_mul_right I.G.n (by omega))
    sep_run
    · unfold dfsColorCost formGroupsColorCost colorDegSum
      dsimp only [adj] at hst_mono1 hst_mono2 ⊢
      have hsub : (I.k - ci : ℤ) = (I.k - (ci + 1 : ℕ) : ℤ) + 1 := by omega
      have hdist : (390 * (I.G.n : ℤ) + 220) * ((I.k - (ci + 1 : ℕ) : ℤ) + 1) =
          (390 * (I.G.n : ℤ) + 220) * (I.k - (ci + 1 : ℕ) : ℤ) + 390 * (I.G.n : ℤ) + 220 := by
        ring
      rw [hsub, hdist]; omega
  · have ha : AllGrpInv I ci visL ordL stkVL stkPL gOffL gVertsL vGrpsL vDegL := hinv
    have hcieq : ci = I.k := by have := ha.ci_le; omega
    subst hcieq
    have hgi : ProgGroupsInv I.G.n I.k (allGroups I) gOffL gVertsL vGrpsL vDegL :=
      allGroupsPrefix_full I ▸ ha.groups_inv
    rw [allGroupsPrefix_full]
    sep_run
  · simp only [Nat.zero_mul, start_zero, Assn.free]
    unfold buildAllGroupsCost
    sep_entail

/-- Module containing `emitGroup`, `formGroupsColor`, and `buildAllGroups` (depends on `dfsMod`). -/
def groupsMod : Module String :=
  ⟨[("emitGroup", fun _ => emitGroup),
    ("formGroupsColor", fun idx => formGroupsColor (idx "emitGroup")),
    ("buildAllGroups", fun idx => buildAllGroups (idx "dfsColor") (idx "formGroupsColor"))]⟩

/-! ### Interface specification for the greedy set-cover phase (Algorithm 2, lines 16–20) -/

/-- Scratch space (in words) allocated by the greedy set-cover phase (`gCov`, `cnt`,
`bHead`, `bPrev`, `bNext`: `k * n + n + (k + 1) + n + n`). -/
def greedySpace (n k : ℕ) : ℕ :=
  k * n + 3 * n + k + 1

/-- Named input tuple for `greedyCoverSpec` (Algorithm 2, lines 16–20): the group table produced
by `buildAllGroups` under `ProgGroupsInv`. -/
structure ProgGreedyArgs where
  /-- Number of vertices `n` (`1 ≤ n`). -/
  n : ℕ
  /-- Number of colors `k` (`1 ≤ k`). -/
  k : ℕ
  /-- Root vertex `r < n`, not contained in any group of `gs`. -/
  r : ℕ
  /-- List of groups `gs` (`allGroups I` when called from `Choose`). -/
  gs : List (List ℕ)
  /-- CSR group offsets array (`gOff`, length `k * n + 1`). -/
  gOff : List ℕ
  /-- CSR group vertex array (`gVerts`, length `k * n`). -/
  gVerts : List ℕ
  /-- Per-vertex group table (`vGrps`, length `k * n`, stride `k`). -/
  vGrps : List ℕ
  /-- Per-vertex group counts (`vDeg`, length `n`). -/
  vDeg : List ℕ

/-- **Specification of the greedy set-cover step of `Choose`** (Algorithm 2, lines 1 & 16–20),
without cost (attach `O(k * n + 1)` cost with `Spec.withCost`). Takes
`[n, k, r, gOff, gVerts, vGrps, vDeg, numGroups, outA, hp]`, where `(gOff, gVerts, vGrps, vDeg)`
satisfies `ProgGroupsInv n k gs`, `outA` has `n + 1` free cells, and `hp` has `greedySpace n k`
free cells. Writes `Assn.seq outA (r :: chosen)` for a greedy run `IsGreedyRun gs chosen`, and
returns `0`. -/
def greedyCoverSpec (w : ℕ) : Spec ProgGreedyArgs where
  pre := fun x args =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (outA : ℕ) (hp : ℕ),
      ⌜args = [x.n, x.k, x.r, gOffA, gVertsA, vGrpsA, vDegA, x.gs.length, outA, hp] ∧
        1 ≤ x.k ∧ x.r < x.n ∧ (∀ g ∈ x.gs, x.r ∉ g) ∧
        ProgGroupsInv x.n x.k x.gs x.gOff x.gVerts x.vGrps x.vDeg ∧
        gOffA + x.k * x.n + 1 < 2 ^ w ∧
        gVertsA + x.k * x.n < 2 ^ w ∧
        vGrpsA + x.k * x.n < 2 ^ w ∧
        vDegA + x.n < 2 ^ w ∧
        outA + x.n + 1 < 2 ^ w ∧
        hp + greedySpace x.n x.k < 2 ^ w ∧
        x.k * x.n + x.k + x.n + 4 < 2 ^ w⌝ *
      Assn.list gOffA x.gOff *
      Assn.list gVertsA x.gVerts *
      Assn.list vGrpsA x.vGrps *
      Assn.list vDegA x.vDeg *
      Assn.free outA (x.n + 1) *
      Assn.free hp (greedySpace x.n x.k)
  post := fun x args v =>
    ⨆ (gOffA : ℕ) (gVertsA : ℕ) (vGrpsA : ℕ) (vDegA : ℕ) (outA : ℕ) (hp : ℕ)
      (chosen : List ℕ),
      ⌜args = [x.n, x.k, x.r, gOffA, gVertsA, vGrpsA, vDegA, x.gs.length, outA, hp] ∧
        v = 0 ∧
        IsGreedyRun x.gs chosen⌝ *
      Assn.seq outA (x.r :: chosen)

end Arboricity.Choose
