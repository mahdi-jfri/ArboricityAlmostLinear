module

public import Arboricity.Add.ProgRecBridge

/-!
# Step 3 of Theorem 4: splitting `r` into `X` and detecting missing edges

This file implements Step 3 of the recursive procedure in Section 4.1
and shared proposed-color bridge predicates for Steps 3–6:

> **Split `r` back into `U`.** Replace `r` in `S` by `U` to form `X = (S \ {r}) ∪ U`. Here each
> old block in `S \ {r}` and each vertex of `U` counts as one block of `X`. Call a new edge
> *missing* if it was set aside inside `U` or left uncolored in Step 2.

* `PropColData`: relates a `Step2Outcome G k st inp` (either `noStar` or `star`) to the concrete
  `(edgeMap, c')` arrays held in memory, proving `liftColor edgeMap c' st.col = out.propCol` and
  `(step6PreState out).col` uniformly for both outcomes.
* `Step3Data`: relates a `Step2Outcome G k st inp` to the Step 2 output arrays
  `(touched, sVerts, aside, propCol)`, with convenience constructors `step3Data_noStar` and
  `step3Data_star`.
* `hasMissingEdges` (`hasMissingEdgesSpec`): checks whether any new edge was set aside in `hAside`
  or left uncolored (`0`) in `propCol` in `O(|propCol| + 1)` with uniform `w`-independent constant.
* `step3` (`step3Spec`): calls `mapTightSetToX` to populate `xOut` and `flagArray aX G.n out.X`,
  clears `localNum` back to `[]` via `localClear`, and calls `hasMissingEdges` to return `0` iff
  `missingEdges out = ∅` (`1` otherwise).
  Cost `O(|U| + |oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant `step3Const`.
* `step3Mod`: `WordRAM.Module String` bundling `hasMissingEdges` and `step3`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-! ### Shared proposed-color bridge for Steps 4–6 (`PropColData`) -/

/-- Relates a `Step2Outcome` (either `noStar` or `star`) to the concrete edge-map list `edgeMap`
and proposed color function `c'` stored in memory (`edgeMap = []` when Step 2 did not build `H`,
and `edgeMap = sg.edgeList` with `c'` agreeing with `c'_s` on `0 .. sg.H.m - 1` otherwise). -/
def PropColData {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) (edgeMap : List ℕ) (c' : ℕ → ℕ) : Prop :=
  match out with
  | .noStar _ => edgeMap = []
  | .star _ sg c'_s _ _ => edgeMap = sg.edgeList ∧ ∀ i < sg.H.m, c' i = c'_s i

theorem PropColData.nodup {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {out : Step2Outcome G k st inp} {edgeMap : List ℕ} {c' : ℕ → ℕ}
    (h : PropColData out edgeMap c') : edgeMap.Nodup := by
  cases out with
  | noStar _ => rw [h]; exact List.nodup_nil
  | star _ sg _ _ _ => rw [h.1]; exact sg.edgeList_nodup

theorem PropColData.all_lt_m {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {out : Step2Outcome G k st inp} {edgeMap : List ℕ} {c' : ℕ → ℕ}
    (h : PropColData out edgeMap c') : ∀ e ∈ edgeMap, e < G.m := by
  cases out with
  | noStar _ => rw [h]; simp
  | star _ sg _ _ _ => rw [h.1]; exact fun e he => sg.edgeList_lt_m hpre he

theorem PropColData.length_le {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {out : Step2Outcome G k st inp} {edgeMap : List ℕ} {c' : ℕ → ℕ}
    (h : PropColData out edgeMap c') :
    edgeMap.length ≤ inp.oldEdges.card + inp.newEdges.card := by
  cases out with
  | noStar _ => rw [h]; simp
  | star _ sg _ _ _ =>
    rw [h.1]
    have hm : sg.edgeList.length = sg.H.m := sg.edges_length.symm
    rw [hm]
    exact sg.m_le_sum

theorem PropColData.liftColor_eq_propCol {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {out : Step2Outcome G k st inp} {edgeMap : List ℕ} {c' : ℕ → ℕ}
    (h : PropColData out edgeMap c') :
    liftColor edgeMap c' st.col = out.propCol := by
  cases out with
  | noStar _ =>
    rw [h]; funext j; simp [liftColor, Step2Outcome.propCol]
  | star _ sg c'_s _ _ =>
    rcases h with ⟨rfl, hc⟩
    funext j
    simp only [Step2Outcome.propCol, liftColor]
    split_ifs with hj
    · exact hc _ (show List.idxOf j sg.edgeList < sg.H.edges.length by
        rw [sg.edges_length]; exact List.idxOf_lt_length_of_mem hj)
    · rfl

theorem PropColData.outside_col_eq_step6PreState {G : Multigraph} {k : ℕ} {st : State}
    {inp : CallInput} {out : Step2Outcome G k st inp} {edgeMap : List ℕ} {c' : ℕ → ℕ}
    (h : PropColData out edgeMap c') :
    (fun j => if edgeInsideBlocks G st.blk out.X j then st.col j
              else liftColor edgeMap c' st.col j) =
      (step6PreState out).col := by
  rw [h.liftColor_eq_propCol]
  cases out with
  | noStar _ =>
    funext j; simp [step6PreState, Step2Outcome.propCol]
  | star hne sg c'_s S hstar =>
    exact step6PreState_col_eq (hne := hne) (sg := sg) (c' := c'_s) (S := S) (hstar := hstar)

/-! ### Step 3 bridge (`Step3Data`) -/

/-- Relates a `Step2Outcome` to the concrete arrays produced by Step 2 (`buildH` and, when
`starEdges` is nonempty, `starInsert`). -/
def Step3Data {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (out : Step2Outcome G k st inp) (touched sVerts aside propCol : List ℕ) : Prop :=
  aside.toFinset = setAsideEdges G st inp ∧
  touched.Nodup ∧ (∀ b ∈ touched, b < G.n) ∧ (∀ b ∈ touched, b ∉ inp.U) ∧
  sVerts.Nodup ∧ (∀ v ∈ sVerts, v ≤ touched.length) ∧
  match out with
  | .noStar _ => touched = [] ∧ sVerts = [] ∧ propCol = []
  | .star _ sg c' S _ =>
      sg.r = 0 ∧
      sg.H.n = touched.length + 1 ∧
      sg.toBlock = (fun v => touched.getD (v - 1) 0) ∧
      sVerts.toFinset = S ∧
      propCol = (List.range sg.H.m).map c'

/-- Build `Step3Data` directly in the `noStar` case (`buildH` returned `osg = none`). -/
theorem step3Data_noStar {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hno : starEdges G st inp = ∅) {aside : List ℕ}
    (haside : aside.toFinset = setAsideEdges G st inp) :
    Step3Data (Step2Outcome.noStar (k := k) hno) [] [] aside [] :=
  ⟨haside, List.nodup_nil, by simp, by simp, List.nodup_nil, by simp, rfl, rfl, rfl⟩

/-- Build `Step3Data` directly in the `star` case (`buildH` returned `some sg` and `starInsert`
returned `(c', sVerts)`). -/
theorem step3Data_star {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) (hne : (starEdges G st inp).Nonempty)
    (sg : Step2Graph G st inp) {c' : ℕ → ℕ} {touched sVerts aside : List ℕ}
    (hstar : sg.H.IsStarAnswer k sg.r c' sVerts.toFinset)
    (haside : aside.toFinset = setAsideEdges G st inp)
    (htnd : touched.Nodup) (htlt : ∀ b ∈ touched, b < G.n)
    (hsnd : sVerts.Nodup)
    (hr : sg.r = 0) (hn : sg.H.n = touched.length + 1)
    (htb : sg.toBlock = fun v => touched.getD (v - 1) 0) :
    Step3Data (Step2Outcome.star hne sg c' sVerts.toFinset hstar)
      touched sVerts aside ((List.range sg.H.m).map c') := by
  refine ⟨haside, htnd, htlt, ?_, hsnd, ?_, hr, hn, htb, rfl, rfl⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hlt : i + 1 < sg.H.n := by omega
    have hmem := sg.toBlock_mem (i + 1) hlt (by omega)
    have htb_eq : sg.toBlock (i + 1) = touched[i]'hi := by
      rw [htb]; dsimp only; rw [show i + 1 - 1 = i by omega, List.getD_eq_getElem _ _ hi]
    rw [htb_eq] at hmem
    have hold : touched[i]'hi ∈ inp.oldBlocks := (Finset.mem_filter.mp hmem).1
    intro hU
    exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks hold (List.mem_toFinset.mpr hU)
  · intro v hv
    have hlt : v < sg.H.n := Finset.mem_range.mp (hstar.subset (List.mem_toFinset.mpr hv))
    omega

theorem Step3Data.X_eq {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {out : Step2Outcome G k st inp} {touched sVerts aside propCol : List ℕ}
    (h : Step3Data out touched sVerts aside propCol) :
    (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ inp.U.toFinset = out.X := by
  cases out with
  | noStar _ =>
    rcases h.2.2.2.2.2.2 with ⟨_, rfl, _⟩
    simp [Step2Outcome.X]
  | star _ sg _ S _ =>
    rcases h.2.2.2.2.2.2 with ⟨hr, _, htb, hsS, _⟩
    simp [Step2Outcome.X, hr, htb, hsS]

theorem Step3Data.missing_empty_iff {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp)
    {out : Step2Outcome G k st inp} {touched sVerts aside propCol : List ℕ}
    (h : Step3Data out touched sVerts aside propCol) :
    missingEdges out = ∅ ↔ aside = [] ∧ 0 ∉ propCol := by
  have haside_eq := h.1
  cases out with
  | noStar hno =>
    rcases h.2.2.2.2.2.2 with ⟨_, _, rfl⟩
    have hmiss_eq : missingEdges (Step2Outcome.noStar (k := k) hno) = setAsideEdges G st inp := by
      ext e
      rw [missingEdges, setAsideEdges, Finset.mem_filter, Finset.mem_filter]
      simp only [Step2Outcome.propCol]
      constructor
      · rintro ⟨he, _⟩
        refine ⟨he, ?_⟩
        by_contra hnot
        have hmem : e ∈ starEdges G st inp := Finset.mem_filter.mpr ⟨he, hnot⟩
        rw [hno] at hmem
        exact Finset.notMem_empty e hmem
      · rintro ⟨he, _⟩
        exact ⟨he, hpre.newEdges_uncolored e he⟩
    rw [hmiss_eq, ← haside_eq]
    simp only [List.not_mem_nil, not_false_eq_true, and_true]
    constructor
    · intro hfin
      cases aside with
      | nil => rfl
      | cons a as =>
        have : a ∈ (a :: as).toFinset := by simp
        rw [hfin] at this
        exact absurd this (Finset.notMem_empty a)
    · rintro rfl; simp
  | star hne sg c' S hstar =>
    rcases h.2.2.2.2.2.2 with ⟨_, _, _, _, rfl⟩
    exact missingEdges_star_empty_iff hpre hne sg hstar haside_eq

theorem Step3Data.len_bound {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {out : Step2Outcome G k st inp} {touched sVerts aside propCol : List ℕ}
    (h : Step3Data out touched sVerts aside propCol) :
    sVerts.length + propCol.length ≤ 3 * (inp.oldEdges.card + inp.newEdges.card) + 1 := by
  cases out with
  | noStar _ =>
    rcases h.2.2.2.2.2.2 with ⟨_, rfl, rfl⟩
    simp
  | star _ sg c' S hstar =>
    rcases h.2.2.2.2.2.2 with ⟨_, hn, _, hsS, rfl⟩
    have hm_le : sg.H.m ≤ inp.oldEdges.card + inp.newEdges.card := sg.m_le_sum
    have hn_le : sg.H.n ≤ 1 + 2 * sg.H.m := sg.n_le
    have hs_le : sVerts.length ≤ sg.H.n := by
      rw [← List.toFinset_card_of_nodup h.2.2.2.2.1, hsS]
      exact (Finset.card_le_card hstar.subset).trans (by simp)
    simp only [List.length_map, List.length_range]
    omega

theorem Step3Data.touched_length_le {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    {out : Step2Outcome G k st inp} {touched sVerts aside propCol : List ℕ}
    (h : Step3Data out touched sVerts aside propCol) :
    touched.length ≤ 2 * (inp.oldEdges.card + inp.newEdges.card) := by
  cases out with
  | noStar _ =>
    rcases h.2.2.2.2.2.2 with ⟨rfl, _, _⟩
    simp
  | star _ sg _ _ _ =>
    rcases h.2.2.2.2.2.2 with ⟨_, hn, _, _, _⟩
    have hm_le : sg.H.m ≤ inp.oldEdges.card + inp.newEdges.card := sg.m_le_sum
    have hn_le : sg.H.n ≤ 1 + 2 * sg.H.m := sg.n_le
    omega

/-! ### `hasMissingEdges`: check whether any new edge is missing -/

wram_def hasMissingEdges (pStackSize : ℕ) (hAside, propCol, hM) {
  cnt := pStackSize(hAside)
  if 0 < cnt {
    return 1
  }
  res := 0
  for i in 0 .. hM {
    c := mem[propCol + i]
    if c == 0 {
      res := 1
    } else {
      skip
    }
  }
  return res
}

/-- Check whether `aside` is nonempty or `propCol` contains `0`, returning `1` if so and `0`
otherwise, in `O(|propCol| + 1)`. -/
def hasMissingEdgesSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (aCap, aside, propCol) args =>
    ⨆ (hAside : ℕ) (propColAddr : ℕ),
      ⌜args = [hAside, propColAddr, propCol.length] ∧ 1 < 2 ^ w⌝ *
      Assn.vec hAside aCap aside * Assn.list propColAddr propCol
  post := fun (aCap, aside, propCol) args r =>
    ⨆ (hAside : ℕ) (propColAddr : ℕ),
      ⌜args = [hAside, propColAddr, propCol.length] ∧
        r = if aside = [] ∧ 0 ∉ propCol then 0 else 1⌝ *
      Assn.vec hAside aCap aside * Assn.list propColAddr propCol

/-- Uniform `w`-independent cost constant for `hasMissingEdges`. -/
def hasMissingEdgesConst (KSz : ℕ) : ℕ :=
  KSz + 60

/-- Explicit `w`-independent cost function for `hasMissingEdges`. -/
def hasMissingEdgesCost (KSz : ℕ) (x : ℕ × List ℕ × List ℕ) (_ : List ℕ) : ℕ :=
  hasMissingEdgesConst KSz * (x.2.2.length + 1)

theorem hasMissingEdges_meets {w : ℕ} {p : Program} {f pStackSize KSz : ℕ}
    (hp : p.procs[f]? = some (hasMissingEdges pStackSize))
    (hsz : Meets w p pStackSize (WordRAM.Std.stackSizeSpec.withCost fun _ _ => KSz * 1)) :
    Meets w p f ((hasMissingEdgesSpec w).withCost (hasMissingEdgesCost KSz)) := by
  have hraw : Meets w p f ((hasMissingEdgesSpec w).withCost fun x _ =>
      KSz + 30 * x.2.2.length + 30) := by
    sep_enter ⟨aCap, aside, propCol⟩ with h1
    sep_step from (aCap, aside)
    sep_step
    · have hne : ¬ (aside = [] ∧ 0 ∉ propCol) := fun ⟨h, _⟩ => by simp [h] at hcond
      sep_step
    · have hnil : aside = [] := List.eq_nil_of_length_eq_zero (by omega)
      sep_step
      sep_step
      sep_for (fun i (tc : ℕ) =>
        ⟨[hAside, propColAddr, propCol.length, aside.length,
          if 0 ∈ propCol.take i then 1 else 0, i, tc],
         i ≤ propCol.length,
         20 * (propCol.length - i) + 5,
         [Assn.vec hAside aCap aside, Assn.list propColAddr propCol]⟩)
        with tc
      · have htake : propCol.take (i + 1) = propCol.take i ++ [propCol[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hhi]; simp
        sep_step
        sep_step
        · have hmem : 0 ∈ propCol.take (i + 1) := by rw [htake]; simp [hcond_1]
          sep_run
        · have hiff : (0 ∈ propCol.take (i + 1)) ↔ (0 ∈ propCol.take i) := by
            rw [htake]; simp only [List.mem_append, List.mem_singleton, Ne.symm hcond_1, or_false]
          sep_run
          simp [hiff]
      · rw [List.take_length]
        sep_step
  refine hraw.withCost_mono fun x _ => ?_
  unfold hasMissingEdgesCost hasMissingEdgesConst
  have hmul : (KSz + 60) * (x.2.2.length + 1) =
      KSz * x.2.2.length + KSz + 60 * x.2.2.length + 60 := by ring
  omega

/-! ### `mapTightSetToX` spec preserving `aLocal` (for `localClear` afterwards) -/

/-- Specification of `ProgReverseH.mapTightSetToX` that keeps `aLocal` in the `Spec` index
(rather than existentially quantifying it in `post`), so callers can subsequently call
`localClear(aLocal, aTouched)` on the same `localNum` table. -/
def mapTightSetToXKeepLocalSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (aLocal, n, touched, sVerts, uVerts, cap) args =>
    ⨆ (aTouched : ℕ) (aX : ℕ) (sArr : ℕ) (uArr : ℕ) (xOut : ℕ),
      ⌜args = [aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut] ∧
        (∀ b ∈ touched, b < n) ∧
        (∀ v ∈ sVerts, v ≤ touched.length) ∧
        (∀ u ∈ uVerts, u < n) ∧
        sVerts.length + uVerts.length ≤ cap ∧ 1 < 2 ^ w⌝ *
      localNum aLocal aTouched n touched *
      flagArray aX n ∅ *
      Assn.list sArr sVerts *
      Assn.list uArr uVerts *
      Assn.vec xOut cap []
  post := fun (aLocal, n, touched, sVerts, uVerts, cap) args r =>
    ⨆ (aTouched : ℕ) (aX : ℕ) (sArr : ℕ) (uArr : ℕ) (xOut : ℕ) (xList : List ℕ),
      let X := (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ uVerts.toFinset
      ⌜args = [aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut] ∧ r = 0 ∧
        xList.toFinset = X ∧
        (touched.Nodup → sVerts.Nodup → uVerts.Nodup → (∀ b ∈ touched, b ∉ uVerts) → xList.Nodup)⌝ *
      localNum aLocal aTouched n touched *
      flagArray aX n X *
      Assn.list sArr sVerts *
      Assn.list uArr uVerts *
      Assn.vec xOut cap xList

/-- Uniform `w`-independent cost constant for `mapTightSetToX`. -/
def mapTightSetToXConst (K1 K2 K3 : ℕ) : ℕ :=
  K1 + K2 + K3 + 100

theorem mapTightSetToX_meets_keepLocal {w : ℕ} {p : Program}
    {f pMapBack pFlagSetOne pPush K1 K2 K3 : ℕ}
    (hp : p.procs[f]? = some (mapTightSetToX pMapBack pFlagSetOne pPush))
    (hMap : Meets w p pMapBack (localMapBackSpec.withCost fun _ _ => K1 * 1))
    (hSet : Meets w p pFlagSetOne ((flagsSetOneSpec w).withCost fun _ _ => K2 * 1))
    (hPush : Meets w p pPush (WordRAM.Std.stackPushSpec.withCost fun _ _ => K3 * 1)) :
    Meets w p f ((mapTightSetToXKeepLocalSpec w).withCost fun x _ =>
      mapTightSetToXConst K1 K2 K3 * (x.2.2.2.1.length + x.2.2.2.2.1.length + 1)) := by
  have hraw : Meets w p f ((mapTightSetToXKeepLocalSpec w).withCost fun x _ =>
      (K1 + K2 + K3 + 60) * (x.2.2.2.1.length + x.2.2.2.2.1.length) + 40) := by
    sep_enter ⟨aLocal, n, touched, sVerts, uVerts, cap⟩ with hTlt hSle hUlt hcap h1
    let sPref (i : ℕ) : List ℕ :=
      ((sVerts.take i).filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0)
    have hsPref_len : ∀ i, (sPref i).length ≤ i := fun i => by
      dsimp only [sPref]
      calc (((sVerts.take i).filter _).map _).length
          = ((sVerts.take i).filter _).length := List.length_map ..
        _ ≤ (sVerts.take i).length := List.length_filter_le ..
        _ ≤ i := List.length_take_le ..
    sep_for (fun i (st : ℕ × ℕ) =>
      ⟨[aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut, i, st.1, st.2, 0, 0, 0],
       i ≤ sVerts.length,
       ((K1 + K2 + K3 + 45) * (sVerts.length - i + uVerts.length) : ℕ) + 20,
       [localNum aLocal aTouched n touched,
        flagArray aX n (sPref i).toFinset,
        Assn.list sArr sVerts,
        Assn.list uArr uVerts,
        Assn.vec xOut cap (sPref i)]⟩)
      with ⟨tv, tb⟩
    · have hv_le : sVerts[i] ≤ touched.length := hSle sVerts[i] (List.getElem_mem hhi)
      sep_step
      sep_step
      · have hv_pos : 1 ≤ sVerts[i] := by omega
        have hb_lt : touched.getD (sVerts[i] - 1) 0 < n := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hTlt _ (List.getElem_mem (by omega))
        have hlen_lt : (sPref i).length < cap := by have := hsPref_len i; omega
        have hnext : sPref (i + 1) = sPref i ++ [touched.getD (sVerts[i] - 1) 0] := by
          dsimp only [sPref]
          rw [List.take_add_one, List.getElem?_eq_getElem hhi]
          simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
            decide_eq_true_eq.mpr hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfin : (sPref (i + 1)).toFinset =
            insert (touched.getD (sVerts[i] - 1) 0) (sPref i).toFinset := by
          rw [hnext]; ext x; simp [Or.comm]
        sep_step
        sep_step from (aLocal, n, touched)
        subst hb
        sep_step
        sep_step from (n, (sPref i).toFinset)
        sep_step from (cap, sPref i)
        rw [← hnext, ← hfin]
        sep_step
      · have hnext : sPref (i + 1) = sPref i := by
          dsimp only [sPref]
          rw [List.take_add_one, List.getElem?_eq_getElem hhi]
          have hnot : ¬ (0 < sVerts[i]) := Nat.not_lt.mpr hcond
          simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
            decide_eq_false_iff_not.mpr hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [← hnext]
        sep_run
    · have hsAll : sPref sVerts.length =
          (sVerts.filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0) := by
        dsimp only [sPref]; rw [List.take_length]
      sep_for (fun j (tu : ℕ) =>
        ⟨[aTouched, aX, sArr, sVerts.length, uArr, uVerts.length, xOut, sVerts.length, tv, tb, 0,
          j, tu],
         j ≤ uVerts.length,
         ((K2 + K3 + 35) * (uVerts.length - j) : ℕ) + 10,
         [localNum aLocal aTouched n touched,
          flagArray aX n (sPref sVerts.length ++ uVerts.take j).toFinset,
          Assn.list sArr sVerts,
          Assn.list uArr uVerts,
          Assn.vec xOut cap (sPref sVerts.length ++ uVerts.take j)]⟩)
        with tu
      · have hu_lt : uVerts[j] < n := hUlt uVerts[j] (List.getElem_mem hhi)
        have hlen_lt : (sPref sVerts.length ++ uVerts.take j).length < cap := by
          have := hsPref_len sVerts.length
          simp only [List.length_append, List.length_take]
          omega
        have hnext : sPref sVerts.length ++ uVerts.take (j + 1) =
            (sPref sVerts.length ++ uVerts.take j) ++ [uVerts[j]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hhi]
          simp [List.append_assoc]
        have hfin : (sPref sVerts.length ++ uVerts.take (j + 1)).toFinset =
            insert uVerts[j] (sPref sVerts.length ++ uVerts.take j).toFinset := by
          rw [hnext]; ext x
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
          tauto
        sep_step
        sep_step from (n, (sPref sVerts.length ++ uVerts.take j).toFinset)
        sep_step from (cap, sPref sVerts.length ++ uVerts.take j)
        rw [← hnext, ← hfin]
        sep_step
      · rw [List.take_length, hsAll]
        have hfin_eq : ((sVerts.filter (fun v => decide (0 < v))).map (fun v => touched.getD (v - 1) 0) ++
              uVerts).toFinset =
            (sVerts.toFinset.erase 0).image (fun v => touched.getD (v - 1) 0) ∪ uVerts.toFinset :=
          tightSetBlocks_toFinset touched sVerts uVerts
        have hnd_imp : touched.Nodup → sVerts.Nodup → uVerts.Nodup →
            (∀ b ∈ touched, b ∉ uVerts) → (tightSetBlocks touched sVerts uVerts).Nodup :=
          fun ht hs hu hd => tightSetBlocks_nodup ht hs hu hSle hd
        sep_apply (congrArg (flagArray aX n) hfin_eq)
        sep_step
  refine hraw.withCost_mono fun x _ => ?_
  unfold mapTightSetToXConst
  have hmul : (K1 + K2 + K3 + 100) * (x.2.2.2.1.length + x.2.2.2.2.1.length + 1) =
      (K1 + K2 + K3 + 60) * (x.2.2.2.1.length + x.2.2.2.2.1.length) +
      40 * (x.2.2.2.1.length + x.2.2.2.2.1.length) + K1 + K2 + K3 + 100 := by ring
  omega

/-! ### `step3`: Step 3 (split `r` back into `U` to form `X`, clear `localNum`, test missing) -/

/-- Input data for the Step 3 procedure (`step3`). -/
structure Step3Input where
  G : Multigraph
  k : ℕ
  st : State
  inp : CallInput
  out : Step2Outcome G k st inp
  touched : List ℕ
  sVerts : List ℕ
  aside : List ℕ
  propCol : List ℕ
  xCap : ℕ
  aCap : ℕ

wram_def step3 (pMapX pLocalClear pHasMiss : ℕ)
    (aLocal, aTouched, aX, sArr, sLen, uArr, uLen, xOut, hAside, propCol, hM) {
  t := pMapX(aTouched, aX, sArr, sLen, uArr, uLen, xOut)
  t := pLocalClear(aLocal, aTouched)
  r := pHasMiss(hAside, propCol, hM)
  return r
}

/-- **Step 3** (Section 4.1): map `S \ {r}` back through `aTouched`
and combine with `U` to form `X = (S \ {r}) ∪ U` (`Step2Outcome.X`) in `xOut` and `flagArray aX`,
clear `localNum` back to `[]`, and return `0` iff `missingEdges out = ∅` (`1` otherwise).
Cost `O(|U| + |oldEdges| + |newEdges| + 1)` with uniform `w`-independent constant `step3Const`. -/
def step3Spec (w : ℕ) : Spec Step3Input where
  pre x args :=
    ⨆ (aLocal : ℕ) (aTouched : ℕ) (aX : ℕ) (sArr : ℕ) (uArr : ℕ) (xOut : ℕ)
      (hAside : ℕ) (propColAddr : ℕ),
      ⌜args = [aLocal, aTouched, aX, sArr, x.sVerts.length, uArr, x.inp.U.length,
          xOut, hAside, propColAddr, x.propCol.length] ∧
        CallPre x.G x.k x.st x.inp ∧
        Step3Data x.out x.touched x.sVerts x.aside x.propCol ∧
        x.sVerts.length + x.inp.U.length ≤ x.xCap ∧ 1 < 2 ^ w⌝ *
      localNum aLocal aTouched x.G.n x.touched *
      flagArray aX x.G.n ∅ *
      Assn.list sArr x.sVerts *
      Assn.list uArr x.inp.U *
      Assn.vec xOut x.xCap [] *
      Assn.vec hAside x.aCap x.aside *
      Assn.list propColAddr x.propCol
  post x args r :=
    ⨆ (aLocal : ℕ) (aTouched : ℕ) (aX : ℕ) (sArr : ℕ) (uArr : ℕ) (xOut : ℕ)
      (hAside : ℕ) (propColAddr : ℕ) (xList : List ℕ),
      ⌜args = [aLocal, aTouched, aX, sArr, x.sVerts.length, uArr, x.inp.U.length,
          xOut, hAside, propColAddr, x.propCol.length] ∧
        r = (if missingEdges x.out = ∅ then 0 else 1) ∧
        xList.Nodup ∧ xList.toFinset = x.out.X ∧ xList ≠ [] ∧
        (∀ b ∈ xList, b < x.G.n ∧ b ∈ x.st.blocks x.G ∧
          (IsBlockPart x.G.n x.st.blk → x.st.blk b = b))⌝ *
      localNum aLocal aTouched x.G.n [] *
      flagArray aX x.G.n x.out.X *
      Assn.list sArr x.sVerts *
      Assn.list uArr x.inp.U *
      Assn.vec xOut x.xCap xList *
      Assn.vec hAside x.aCap x.aside *
      Assn.list propColAddr x.propCol

/-- Uniform `w`-independent cost constant for `step3`. -/
def step3Const (KMapX KClr KMiss : ℕ) : ℕ :=
  3 * KMapX + 2 * KClr + 3 * KMiss + 60

/-- Explicit `w`-independent cost function for `step3`. -/
def step3Cost (KMapX KClr KMiss : ℕ) (x : Step3Input) (_ : List ℕ) : ℕ :=
  step3Const KMapX KClr KMiss * (x.inp.U.length + x.inp.oldEdges.card + x.inp.newEdges.card + 1)

theorem step3_meets {w : ℕ} {p : Program} {f pMapX pLocalClear pHasMiss KMapX KClr KMiss : ℕ}
    (hp : p.procs[f]? = some (step3 pMapX pLocalClear pHasMiss))
    (hMapX : Meets w p pMapX ((mapTightSetToXKeepLocalSpec w).withCost fun x _ =>
      KMapX * (x.2.2.2.1.length + x.2.2.2.2.1.length + 1)))
    (hClr : Meets w p pLocalClear ((localClearSpec w).withCost fun x _ =>
      KClr * (x.2.length + 1)))
    (hMiss : Meets w p pHasMiss ((hasMissingEdgesSpec w).withCost fun x _ =>
      KMiss * (x.2.2.length + 1))) :
    Meets w p f ((step3Spec w).withCost (step3Cost KMapX KClr KMiss)) := by
  have hraw : Meets w p f ((step3Spec w).withCost fun x _ =>
      KMapX * (x.sVerts.length + x.inp.U.length + 1) +
      KClr * (x.touched.length + 1) +
      KMiss * (x.propCol.length + 1) + 60) := by
    sep_enter x with hpre hdata hcap h1
    have htlt : ∀ b ∈ x.touched, b < x.G.n := hdata.2.2.1
    have hsle : ∀ v ∈ x.sVerts, v ≤ x.touched.length := hdata.2.2.2.2.2.1
    have hult : ∀ u ∈ x.inp.U, u < x.G.n := hpre.U_lt_n
    sep_step from (aLocal, x.G.n, x.touched, x.sVerts, x.inp.U, x.xCap) with hxFin hxNdImp
    have hxEq : (x.sVerts.toFinset.erase 0).image (fun v => x.touched.getD (v - 1) 0) ∪
        x.inp.U.toFinset = x.out.X := hdata.X_eq
    have hxNd : xList.Nodup :=
      hxNdImp hdata.2.1 hdata.2.2.2.2.1 hpre.U_nodup hdata.2.2.2.1
    have hxSet : xList.toFinset = x.out.X := hxFin.trans hxEq
    have hxNe : xList ≠ [] := by
      intro hnil
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil x.inp.U hpre.U_nonempty
      have huX : u ∈ x.out.X := x.out.U_sub_X (List.mem_toFinset.mpr hu)
      rw [← hxSet, hnil] at huX
      exact Finset.notMem_empty u huX
    have hxBlks : ∀ b ∈ xList, b < x.G.n ∧ b ∈ x.st.blocks x.G ∧
        (IsBlockPart x.G.n x.st.blk → x.st.blk b = b) := by
      intro b hb
      have hbX : b ∈ x.out.X := hxSet ▸ List.mem_toFinset.mpr hb
      have hbBlk : b ∈ x.st.blocks x.G := hpre.activeBlocks_sub_blocks (x.out.X_sub_active hbX)
      rcases State.mem_blocks_iff.mp hbBlk with ⟨v, hv, rfl⟩
      exact ⟨hpre.valid_state.blk_lt v hv, hbBlk, fun hP => ((mem_blocks_iff_rep hP).mp hbBlk).2⟩
    sep_step from (x.G.n, x.touched)
    sep_step from (x.aCap, x.aside, x.propCol)
    have hmissIff : missingEdges x.out = ∅ ↔ x.aside = [] ∧ 0 ∉ x.propCol :=
      hdata.missing_empty_iff hpre
    have hrEq : (if x.aside = [] ∧ 0 ∉ x.propCol then 0 else 1) =
        if missingEdges x.out = ∅ then 0 else 1 := by
      by_cases hm0 : missingEdges x.out = ∅
      · simp [hm0, hmissIff.mp hm0]
      · have hnot : ¬ (x.aside = [] ∧ 0 ∉ x.propCol) := fun h' => hm0 (hmissIff.mpr h')
        simp [hm0, hnot]
    sep_apply congrArg (flagArray aX x.G.n) hxEq
    sep_step
  refine hraw.withCost_mono_on
    (P := fun x _ => Step3Data x.out x.touched x.sVerts x.aside x.propCol)
    (fun x args => ?_) (fun x _ hdata => ?_)
  · simp only [step3Spec]
    refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    simp only [mul_assoc]
    exact Assn.pure_mul_le.mpr fun hφ => Assn.le_pure_mul hφ.2.2.1 le_top
  · unfold step3Cost step3Const
    have hlen := hdata.len_bound
    have htlen := hdata.touched_length_le
    set s := x.inp.oldEdges.card + x.inp.newEdges.card
    set u := x.inp.U.length
    have h1 : KMapX * (x.sVerts.length + u + 1) ≤ KMapX * (3 * s + u + 2) :=
      Nat.mul_le_mul_left KMapX (by omega)
    have h2 : KClr * (x.touched.length + 1) ≤ KClr * (2 * s + 1) :=
      Nat.mul_le_mul_left KClr (by omega)
    have h3 : KMiss * (x.propCol.length + 1) ≤ KMiss * (3 * s + 2) :=
      Nat.mul_le_mul_left KMiss (by omega)
    have h4 : (3 * KMapX + 2 * KClr + 3 * KMiss + 60) *
          (u + x.inp.oldEdges.card + x.inp.newEdges.card + 1) =
        KMapX * (3 * s + u + 2) + KMapX * (2 * u + 1) +
        KClr * (2 * s + 1) + KClr * (2 * u + 1) +
        KMiss * (3 * s + 2) + KMiss * (3 * u + 1) +
        60 * (u + s) + 60 := by ring
    omega

/-! ### Module bundling Step 3 procedures -/

/-- The `WordRAM.Module` holding the Step 3 procedures. Expects `reverseHMod`, `flagsMod`, and
`WordRAM.Std.stackMod` to be linked alongside it. -/
def step3Mod : Module String :=
  ⟨[("hasMissingEdges", fun idx => hasMissingEdges (idx "stackSize")),
    ("step3", fun idx => step3 (idx "mapTightSetToX") (idx "localClear") (idx "hasMissingEdges"))]⟩

theorem step3Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ} {KMapX KClr KSz : ℕ}
    (hp : step3Mod.Placed p idx)
    (hMapX : Meets w p (idx "mapTightSetToX") ((mapTightSetToXKeepLocalSpec w).withCost fun x _ =>
      KMapX * (x.2.2.2.1.length + x.2.2.2.2.1.length + 1)))
    (hClr : Meets w p (idx "localClear") ((localClearSpec w).withCost fun x _ =>
      KClr * (x.2.length + 1)))
    (hSz : Meets w p (idx "stackSize") (WordRAM.Std.stackSizeSpec.withCost fun _ _ => KSz * 1)) :
    Meets w p (idx "hasMissingEdges")
      ((hasMissingEdgesSpec w).withCost (hasMissingEdgesCost KSz)) ∧
    Meets w p (idx "step3")
      ((step3Spec w).withCost (step3Cost KMapX KClr (hasMissingEdgesConst KSz))) := by
  have hMiss := hasMissingEdges_meets
    (hp.get (n := "hasMissingEdges") (b := fun idx => hasMissingEdges (idx "stackSize"))
      (by simp [step3Mod])) hSz
  have hS3 := step3_meets
    (hp.get (n := "step3")
      (b := fun idx => step3 (idx "mapTightSetToX") (idx "localClear") (idx "hasMissingEdges"))
      (by simp [step3Mod])) hMapX hClr hMiss
  exact ⟨hMiss, hS3⟩

theorem step3Mod_noRand : step3Mod.NoRand := by wram_no_rand

end Arboricity.Add
