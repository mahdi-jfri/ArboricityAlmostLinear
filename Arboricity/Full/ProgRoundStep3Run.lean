module

public import Arboricity.Full.ProgRoundStep3Prep
public import Arboricity.Full.PartitionBounds
public import Arboricity.Add.ProgSpec

/-!
# Step 3 of Algorithm 4: execution with Theorem 4 and coloring lift

This file implements `step3Run`, which executes all of Step 3 of Algorithm 4 (`PartitionRounds`,
Section 6.2):

1. Calls `step3Prep` (`Arboricity/Full/ProgRoundStep3Prep.lean`) to mark `A` and `D`, build
   `D \ A`, scan `G` once to construct `H = G - A`, the edge-index map `keptEdgeIndices G (V \ A)`,
   the restricted coloring of `H - (D \ A)`, and `hasMeet`.
2. If `hasMeet = 1`, calls Theorem 4's procedure (`addSpec`) on `(H, D \ A, cH, t)`. If it returns
   a violating set `S`, records `status = 2` with `S` and returns. Otherwise it returns a complete
   coloring `c₂` of `H`, which `liftColoringProg` lifts back to `G` at `cAddr`, recording
   `status = 0` and next vertex set `A`.
3. If `hasMeet = 0`, lifts the restricted coloring `cH` back to `G` via `liftColoringProg` (which
   equals `fun j => if G.IsMeeting A j then 0 else c₁ j` by `liftColoring_restrict_no_meeting`),
   recording `status = 0` and next vertex set `A`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow Arboricity.Add

namespace Arboricity.Full

/-! ### Space monotonicity and round-status representation -/

theorem starSpace_mono {c' n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    Star.starSpace c' n₁ m₁ ≤ Star.starSpace c' n₂ m₂ := by
  unfold Star.starSpace Star.starScratchSpace Star.starSolverSpace
  have hpow : (2 * (m₁ + 30) ^ 2) ^ c' ≤ (2 * (m₂ + 30) ^ 2) ^ c' :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)) c'
  omega

theorem addSpace_mono {c' n₁ n₂ m₁ m₂ d₁ d₂ : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂) :
    addSpace c' n₁ m₁ d₁ ≤ addSpace c' n₂ m₂ d₂ := by
  unfold addSpace
  have hs := starSpace_mono (c' := c') (n₁ := 2 * m₁ + 1) (n₂ := 2 * m₂ + 1) (by omega) hm
  exact Nat.mul_le_mul (by omega) (by omega)

theorem addArcsBound_mono {C n₁ n₂ m₁ m₂ k t d₁ d₂ : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂) :
    addArcsBound C n₁ m₁ k t d₁ ≤ addArcsBound C n₂ m₂ k t d₂ := by
  unfold addArcsBound
  exact Nat.mul_le_mul_left C
    (Nat.mul_le_mul (Nat.add_le_add hm (Nat.mul_le_mul_left (k * t) hd)) (lg_mono hn))

theorem addWorkBound_mono {C n₁ n₂ m₁ m₂ k t d₁ d₂ : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂) :
    addWorkBound C n₁ m₁ k t d₁ ≤ addWorkBound C n₂ m₂ k t d₂ := by
  unfold addWorkBound
  have h1 : n₁ + m₁ + k * t * d₁ ≤ n₂ + m₂ + k * t * d₂ :=
    Nat.add_le_add (Nat.add_le_add hn hm) (Nat.mul_le_mul_left (k * t) hd)
  exact Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.mul_le_mul h1 (lg_mono hn)) 1)

/-- Heap space (in words) required by `step3Run` on a graph with `n` vertices and `m` edges. -/
def step3RunSpace (c' n m : ℕ) : ℕ :=
  step3PrepSpace n m + addSpace c' n m n

/-- Payload owned by the status record of a round (`0` = next `D` as `Assn.seq ptr aList`,
`1` = complete coloring at `cAddr`, `2` = violating set as `Assn.list ptr sList`). -/
def roundPayload (status ptr : ℕ) (aList sList : List ℕ) : Assn :=
  if status = 0 then Assn.seq ptr aList
  else if status = 2 then Assn.list ptr sList
  else 1

@[simp] theorem roundPayload_zero (ptr : ℕ) (aList sList : List ℕ) :
    roundPayload 0 ptr aList sList = Assn.seq ptr aList := rfl

@[simp] theorem roundPayload_one (ptr : ℕ) (aList sList : List ℕ) :
    roundPayload 1 ptr aList sList = 1 := rfl

@[simp] theorem roundPayload_two (ptr : ℕ) (aList sList : List ℕ) :
    roundPayload 2 ptr aList sList = Assn.list ptr sList := rfl

instance roundPayload_affine {status ptr : ℕ} {aList sList : List ℕ} :
    Affine (roundPayload status ptr aList sList) := by
  refine ⟨?_⟩
  unfold roundPayload
  split_ifs
  · exact Assn.noDebt_seq _ _
  · exact Assn.noDebt_list _ _
  · exact Assn.noDebt_one

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.seq a l) := ⟨Assn.noDebt_seq a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-- Pure postcondition relating the 3-word status record `[status, ptr, sLen]` and arrays to a
`RoundStep G k st res` transition (`Arboricity/Full/Rounds.lean`). -/
def RoundStepPost (G : Multigraph) (k : ℕ) (st : RoundState)
    (status _ptr sLen : ℕ) (cNext : ℕ → ℕ) (aList sList : List ℕ)
    (res : RoundResult) : Prop :=
  RoundStep G k st res ∧
  ((status = 0 ∧ ∃ st', res = .inr st' ∧
      aList.Nodup ∧ aList.toFinset = st'.D ∧ (∀ v ∈ aList, v < G.n) ∧
      (∀ j < G.m, cNext j = st'.c j)) ∨
   (status = 1 ∧ ∃ c₁, res = .inl (.inr c₁) ∧
      (∀ j < G.m, cNext j = c₁ j)) ∨
   (status = 2 ∧ ∃ S, res = .inl (.inl S) ∧
      sList.Nodup ∧ sList.toFinset = S ∧ sLen = sList.length))

theorem block_three_eq (dst : ℕ) :
    Assn.block dst 3 = ⨆ (y₀ : ℕ) (y₁ : ℕ) (y₂ : ℕ), Assn.list dst [y₀, y₁, y₂] := by
  ext g c
  simp only [Assn.block, Assn.iSup_apply, Assn.pure_mul_apply]
  constructor
  · rintro ⟨l, hl, hlist⟩
    rcases l with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩ <;> simp at hl
    exact ⟨y₀, y₁, y₂, hlist⟩
  · rintro ⟨y₀, y₁, y₂, hlist⟩
    exact ⟨[y₀, y₁, y₂], rfl, hlist⟩

theorem seq_addOut_inl {h : ℕ} {sList : List ℕ} :
    Assn.seq h (1 :: sList) =
      (h ↦ sList.length + 1) * (h + 1 ↦ 1) * Assn.list (h + 2) sList := by
  unfold Assn.seq
  rw [List.length_cons, Assn.list_cons, show h + 1 + 1 = h + 2 by omega]
  ac_rfl

theorem seq_addOut_inr (h : ℕ) :
    Assn.seq h [0] = (h ↦ 1) * (h + 1 ↦ 0) := by
  unfold Assn.seq
  simp

/-! ### Procedure `step3Run` -/

/-- Named input for `step3Run`: the round state after Step 1 returned an incomplete coloring `c₁`
and Step 2 returned `aList`. -/
structure Step3RunInput where
  G : Multigraph
  k : ℕ
  st : RoundState
  dList : List ℕ
  c₁ : ℕ → ℕ
  aList : List ℕ

/-- Execute Step 3 of Algorithm 4 (Section 6.2). -/
wram_def step3Run (prepIdx addIdx liftIdx : ℕ)
    (eAddr, n, m, k, cAddr, aAddr, dAddr, t, statusAddr, h) {
  hasMeet := prepIdx(eAddr, n, m, cAddr, aAddr, dAddr, h)
  dMinusA := h + (n + n)
  hEdges := (dMinusA + n) + 1
  edgeMap := hEdges + (m + m)
  cH := (edgeMap + m) + 1
  h3 := cH + m
  if hasMeet == 1 {
    mH := mem[edgeMap]
    h4 := addIdx(hEdges, n, mH, k, dMinusA, cH, t, h3)
    flag := mem[h3 + 1]
    if flag == 1 {
      sLen := mem[h3] - 1
      mem[statusAddr] := 2
      mem[statusAddr + 1] := h3 + 2
      mem[statusAddr + 2] := sLen
      return h4
    } else {
      rLift := liftIdx(m, edgeMap, cH, cAddr)
      mem[statusAddr] := 0
      mem[statusAddr + 1] := aAddr
      mem[statusAddr + 2] := 0
      return h4
    }
  } else {
    rLift2 := liftIdx(m, edgeMap, cH, cAddr)
    mem[statusAddr] := 0
    mem[statusAddr + 1] := aAddr
    mem[statusAddr + 2] := 0
    return h3
  }
}

/-- Specification of `step3Run`, without cost. -/
def step3RunSpec (w c' : ℕ) (T : Network → ℕ) (Df C₄ : ℕ) : Spec Step3RunInput where
  pre := fun x args => ⨆ (eAddr : ℕ) (cAddr : ℕ) (aAddr : ℕ) (dAddr : ℕ)
      (statusAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.G.n, x.G.m, x.k, cAddr, aAddr, dAddr, x.st.t, statusAddr, h] ∧
      x.G.IsValid ∧ 1 ≤ x.G.n ∧ 1 ≤ x.k ∧ 1 ≤ x.st.t ∧
      x.dList.Nodup ∧ x.dList.toFinset = x.st.D ∧ (∀ v ∈ x.dList, v < x.G.n) ∧
      x.aList.Nodup ∧ (∀ v ∈ x.aList, v < x.G.n) ∧
      x.G.IsAddAnswer x.k x.st.D x.st.t (.inr x.c₁) ∧
      0 < x.G.uncolored x.c₁ ∧
      x.G.IsReduceAnswer x.k x.st.t (x.G.uncolored x.c₁) x.aList.toFinset ∧
      aAddr + 1 < 2 ^ w ∧ dAddr + 1 < 2 ^ w ∧
      h + step3RunSpace c' x.G.n x.G.m ≤ 2 ^ w ∧
      (x.G.n + x.G.m + x.k * x.st.t + 2) ^ 2 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c₁) *
      Assn.seq aAddr x.aList *
      Assn.seq dAddr x.dList *
      Assn.block statusAddr 3 *
      Assn.free h (2 ^ w - h)
  post := fun x args v => ⨆ (eAddr : ℕ) (cAddr : ℕ) (aAddr : ℕ) (dAddr : ℕ)
      (statusAddr : ℕ) (h : ℕ) (status : ℕ) (ptr : ℕ) (sLen : ℕ)
      (cNext : ℕ → ℕ) (aOut : List ℕ) (sOut : List ℕ) (res : RoundResult) (L : List Network),
    ⌜args = [eAddr, x.G.n, x.G.m, x.k, cAddr, aAddr, dAddr, x.st.t, statusAddr, h] ∧
      h + step3PrepSpace x.G.n x.G.m ≤ v ∧ v ≤ h + step3RunSpace c' x.G.n x.G.m ∧
      RoundStepPost x.G x.k x.st status ptr sLen cNext aOut sOut res ∧
      (status = 0 → ptr + 1 < 2 ^ w) ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      arcTotal L ≤ addArcsBound C₄ x.G.n x.G.m x.k x.st.t x.dList.length⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map cNext) *
      Assn.list statusAddr [status, ptr, sLen] *
      roundPayload status ptr aOut sOut *
      Assn.free v (2 ^ w - v) *
      $ (-((Df * flowCost T L : ℕ) : ℤ))

theorem step3Run_noRand (prepIdx addIdx liftIdx : ℕ) :
    (step3Run prepIdx addIdx liftIdx).NoRand := by
  simp [step3Run, Stmt.NoRand]

private theorem nodup_lt_le_n {n : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < n) : xs.length ≤ n := by
  have hsub : xs.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hcard : xs.toFinset.card ≤ n := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd] at hcard

private theorem liftColoring_congr_on_m {G : Multigraph} {V' : Finset ℕ} {c₂ c₂' : ℕ → ℕ}
    (h : ∀ i < (G.inducedSubgraph V').m, c₂' i = c₂ i) {j : ℕ} (hj : j < G.m) :
    liftColoring G V' c₂' j = liftColoring G V' c₂ j := by
  unfold liftColoring
  split_ifs with hin
  · have hmem : j ∈ keptEdgeIndices G V' := (mem_keptEdgeIndices_iff G V' j).mpr ⟨hj, hin⟩
    have hlt : (keptEdgeIndices G V').idxOf j < (G.inducedSubgraph V').m := by
      rw [inducedSubgraph_m_eq_kept_length]
      exact List.idxOf_lt_length_of_mem hmem
    exact h _ hlt
  · rfl

private theorem seq_eq_head_tail (a : ℕ) (xs : List ℕ) :
    Assn.seq a xs = (a ↦ xs.length) * Assn.list (a + 1) xs := rfl

private theorem list_le_block_m {a m : ℕ} {c : ℕ → ℕ} :
    Assn.list a ((List.range m).map c) ≤ Assn.block a m :=
  Assn.list_le_block (by simp)

/-- Cost of `step3Run`: `addWorkBound C₄' n m k t |D| + 90 * n + 160 * m + 420`. -/
def step3RunCost (C₄' : ℕ) (x : Step3RunInput) : ℕ :=
  addWorkBound C₄' x.G.n x.G.m x.k x.st.t x.dList.length + 90 * x.G.n + 160 * x.G.m + 420

theorem step3Run_meets {w c' Df C₄ C₄' : ℕ} {p : Program} {T : Network → ℕ}
    {f prepIdx addIdx liftIdx : ℕ}
    (hp : p.procs[f]? = some (step3Run prepIdx addIdx liftIdx))
    (hprep : Meets w p prepIdx ((step3PrepSpec w).withCost fun x _ =>
      90 * x.G.n + 110 * x.G.m + 240))
    (hadd : Meets w p addIdx ((addSpec w c' T Df C₄).withCost fun x _ =>
      addWorkBound C₄' x.G.n x.G.m x.k x.t x.D.length))
    (hlift : Meets w p liftIdx ((liftColoringProgSpec w).withCost fun x _ => 50 * x.1.m + 45)) :
    Meets w p f ((step3RunSpec w c' T Df C₄).withCost fun x _ => step3RunCost C₄' x) := by
  sep_enter ⟨G, k, st, dList, c₁, aList⟩ with
    hG hn1 hk1 ht1 hdNd hdFin hdLt haNd haLt hans1 hu1 hred ha1 hd1 hSpace hWord
  set A := aList.toFinset
  set V' := Finset.range G.n \ A
  set H := G.deleteVerts A
  have hH_eq : H = G.inducedSubgraph V' := deleteVerts_eq_inducedSubgraph hG A
  have hH_n : H.n = G.n := rfl
  have hH_m_le : H.m ≤ G.m := by rw [hH_eq]; exact inducedSubgraph_m_le G V'
  have hH_m_kept : H.m = (keptEdgeIndices G V').length := by
    rw [hH_eq]; exact inducedSubgraph_m_eq_kept_length G V'
  have hH_valid : H.IsValid := Multigraph.deleteVerts_isValid hG A
  have hdLen_le : dList.length ≤ G.n := nodup_lt_le_n hdNd hdLt
  have hdiff_nd : (diffList A dList).Nodup := diffList_nodup hdNd
  have hdiff_fin : (diffList A dList).toFinset = st.D \ A := by
    rw [diffList_toFinset, hdFin]
  have hdiff_lt : ∀ v ∈ diffList A dList, v < H.n := diffList_mem_lt hdLt
  have hdiff_len_le : (diffList A dList).length ≤ dList.length := diffList_length_le A dList
  have hdiff_le_n : (diffList A dList).length ≤ G.n := le_trans hdiff_len_le hdLen_le
  have h2_lt : 2 < 2 ^ w := by
    have : 4 ≤ (G.n + G.m + k * st.t + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega : 2 ≤ G.n + G.m + k * st.t + 2) 2
    omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hPrepSpace : h + step3PrepSpace G.n G.m < 2 ^ w := by
    have hpos : 1 ≤ addSpace c' G.n G.m G.n := by
      unfold addSpace
      exact Nat.mul_pos (by omega) (by omega)
    unfold step3RunSpace at hSpace; omega
  have hsp3 : h + (3 * G.n + 4 * G.m + 2) < 2 ^ w := hPrepSpace
  have hAddSpaceH : h + step3PrepSpace G.n G.m + addSpace c' H.n H.m (diffList A dList).length ≤ 2 ^ w := by
    have hm := addSpace_mono (c' := c') (le_of_eq hH_n) hH_m_le hdiff_le_n
    unfold step3RunSpace at hSpace; omega
  have hWordH : (H.n + H.m + k * st.t + 2) ^ 2 < 2 ^ w := by
    have h1 : H.n + H.m + k * st.t + 2 ≤ G.n + G.m + k * st.t + 2 := by omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h1 2) hWord
  have hArcMono : addArcsBound C₄ H.n H.m k st.t (diffList A dList).length ≤
      addArcsBound C₄ G.n G.m k st.t dList.length :=
    addArcsBound_mono (le_of_eq hH_n) hH_m_le hdiff_len_le
  have hWorkMono : addWorkBound C₄' H.n H.m k st.t (diffList A dList).length ≤
      addWorkBound C₄' G.n G.m k st.t dList.length :=
    addWorkBound_mono (le_of_eq hH_n) hH_m_le hdiff_len_le
  have hOff_em : h + step3EdgeMapOff G.n G.m + 1 < 2 ^ w := by
    unfold step3EdgeMapOff; omega
  sep_apply block_three_eq statusAddr
  sep_step from (⟨G, aList, dList, c₁⟩ : Step3PrepInput) with hhm01 hhmIff
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hdma_eq : dMinusA = h + step3DiffOff G.n := by unfold step3DiffOff; omega
  have hhe_eq : hEdges = h + step3HEdgesOff G.n := by unfold step3HEdgesOff; omega
  have hem_eq : edgeMap = h + step3EdgeMapOff G.n G.m := by unfold step3EdgeMapOff; omega
  have hch_eq : cH = h + step3CHOff G.n G.m := by unfold step3CHOff; omega
  have hh3_eq : h3 = h + step3PrepSpace G.n G.m := by unfold step3PrepSpace; omega
  subst hdma_eq hhe_eq hem_eq hch_eq hh3_eq
  rcases hhm01 with rfl | rfl
  · -- Case `hasMeet = 0`: no edge of `H` meets `D \ A`
    have hno : ∀ j < G.m, ¬ G.IsMeeting A j → ¬ G.IsMeeting (st.D \ A) j := by
      intro j hj hnotA hDA
      have h1 : (0 : ℕ) = 1 := hhmIff.mpr ⟨j, hj, hnotA, by rwa [hdFin]⟩
      omega
    sep_step
    sep_apply list_le_block_m
    have hcH_len_eq : (List.range H.m).map
        (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁)) =
      (List.range (keptEdgeIndices G V').length).map
        (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁)) := by
      rw [hH_m_kept]
    sep_apply (show Assn.list (h + step3CHOff G.n G.m)
        ((List.range H.m).map (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁))) =
      Assn.list (h + step3CHOff G.n G.m)
        ((List.range (keptEdgeIndices G V').length).map
          (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁))) by rw [hcH_len_eq])
    sep_step from (G, A, restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁))
    sep_step; sep_step; sep_step
    have hstep : RoundStep G k st (.inr
        { D := A, t := 2 * st.t, c := fun j => if G.IsMeeting A j then 0 else c₁ j }) :=
      RoundStep.cont_no_meeting hans1 hu1 hred hno
    have hc_agree : ∀ j < G.m,
        liftColoring G V' (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁)) j =
          if G.IsMeeting A j then 0 else c₁ j := fun j hj => by
      rw [hdFin]
      exact liftColoring_restrict_no_meeting hG hno hj
    have hpost : RoundStepPost G k st 0 aAddr 0
        (liftColoring G V' (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁)))
        aList [] (.inr { D := A, t := 2 * st.t, c := fun j => if G.IsMeeting A j then 0 else c₁ j }) :=
      ⟨hstep, Or.inl ⟨rfl, _, rfl, haNd, rfl, haLt, hc_agree⟩⟩
    sep_apply (roundPayload_zero aAddr aList []).symm
    sep_step
    sep_exists eAddr, cAddr, aAddr, dAddr, statusAddr, h, 0, aAddr, 0,
      liftColoring G V' (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁)),
      aList, [],
      (.inr { D := A, t := 2 * st.t, c := fun j => if G.IsMeeting A j then 0 else c₁ j } : RoundResult),
      ([] : List Network)
    · simp only [flowCost_nil, mul_zero, Nat.cast_zero, neg_zero]
      unfold step3RunCost; dsimp only; omega
    · unfold step3RunSpace; omega
    · simp
    · simp
  · -- Case `hasMeet = 1`: some edge of `H` meets `D \ A`, run Theorem 4 on `H`
    have hex : ∃ j < G.m, ¬ G.IsMeeting A j ∧ G.IsMeeting (st.D \ A) j := by
      rw [← hdFin]; exact hhmIff.mp rfl
    have hcH_off : H.IsColoringOff k
        (restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁))
        (diffList A dList).toFinset := by
      rw [hdiff_fin, hH_eq, hdFin]
      exact step3_restricted_coloringOff hG hans1.1
    sep_step
    sep_apply seq_eq_head_tail (h + step3EdgeMapOff G.n G.m) (keptEdgeIndices G V')
    sep_step
    rw [← hH_m_kept]
    sep_step from (⟨H, k, diffList A dList,
      restrictColoring G V' (step3ZeroedColor G dList.toFinset A c₁), st.t⟩ : AddInput) with
      _ _ hh4_lo hh4_hi hansH houtH hc₂_agree hL_adm hL_arcs
    have hh4_hi' : h4 ≤ h + step3RunSpace c' G.n G.m := by
      have hm := addSpace_mono (c' := c') (le_of_eq hH_n) hH_m_le hdiff_le_n
      unfold step3RunSpace; omega
    have hL_arcs' : arcTotal L ≤ addArcsBound C₄ G.n G.m k st.t dList.length :=
      le_trans hL_arcs hArcMono
    cases res with
    | inl S =>
      obtain ⟨sList, hsNd, hsFin, rfl⟩ := houtH
      sep_apply seq_addOut_inl
      have hs_pos : 2 ≤ sList.length := by
        have h2s := hansH.2.1
        rw [← hsFin, List.toFinset_card_of_nodup hsNd] at h2s
        exact h2s
      have hh3_2 : h + step3PrepSpace G.n G.m + 2 < 2 ^ w := by
        simp only [List.length_cons] at hh4_lo; omega
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hstep : RoundStep G k st (.inl (.inl S)) :=
        RoundStep.stop_step3_violating hans1 hu1 hred hex (by rwa [← hH_eq, ← hdiff_fin])
      have hpost : RoundStepPost G k st 2 (h + step3PrepSpace G.n G.m + 2) sList.length
          c₁ [] sList (.inl (.inl S)) :=
        ⟨hstep, Or.inr (Or.inr ⟨rfl, S, rfl, hsNd, hsFin, rfl⟩)⟩
      sep_apply (roundPayload_two (h + step3PrepSpace G.n G.m + 2) [] sList).symm
      sep_step
      sep_exists eAddr, cAddr, aAddr, dAddr, statusAddr, h,
        2, (h + step3PrepSpace G.n G.m + 2), sList.length, c₁, [], sList,
        (.inl (.inl S) : RoundResult), L
      unfold step3RunCost; dsimp only; omega
    | inr c₂ =>
      rcases houtH with rfl
      sep_apply seq_addOut_inr (h + step3PrepSpace G.n G.m)
      sep_step; sep_step
      sep_apply (seq_eq_head_tail (h + step3EdgeMapOff G.n G.m) (keptEdgeIndices G V')).symm
      sep_apply list_le_block_m
      have hc₂_len : (List.range H.m).map c₁_1 =
          (List.range (keptEdgeIndices G V').length).map c₁_1 := by rw [hH_m_kept]
      sep_apply (show Assn.list (h + step3CHOff G.n G.m) ((List.range H.m).map c₁_1) =
          Assn.list (h + step3CHOff G.n G.m)
            ((List.range (keptEdgeIndices G V').length).map c₁_1) by rw [hc₂_len])
      sep_step from (G, A, c₁_1)
      sep_step; sep_step; sep_step
      have hstep : RoundStep G k st (.inr
          { D := A, t := 2 * st.t, c := liftColoring G V' c₂ }) :=
        RoundStep.cont_step3_coloring hans1 hu1 hred hex (by rwa [← hH_eq, ← hdiff_fin])
      have hc_agree : ∀ j < G.m, liftColoring G V' c₁_1 j = liftColoring G V' c₂ j :=
        fun j hj => liftColoring_congr_on_m (fun i hi => hc₂_agree c₂ rfl i (by rwa [hH_eq])) hj
      have hpost : RoundStepPost G k st 0 aAddr 0 (liftColoring G V' c₁_1) aList []
          (.inr { D := A, t := 2 * st.t, c := liftColoring G V' c₂ }) :=
        ⟨hstep, Or.inl ⟨rfl, _, rfl, haNd, rfl, haLt, hc_agree⟩⟩
      sep_apply (roundPayload_zero aAddr aList []).symm
      sep_step
      sep_exists eAddr, cAddr, aAddr, dAddr, statusAddr, h,
        0, aAddr, 0, liftColoring G V' c₁_1, aList, [],
        (.inr { D := A, t := 2 * st.t, c := liftColoring G V' c₂ } : RoundResult), L
      unfold step3RunCost; dsimp only; omega

/-! ### Module -/

/-- Module containing `step3Run`. -/
def roundStep3RunMod : Module String := ⟨[
  ("step3Run", fun idx => step3Run (idx "step3Prep") (idx "addVerts") (idx "liftColoringProg"))
]⟩

theorem roundStep3RunMod_noRand : roundStep3RunMod.NoRand := by
  unfold roundStep3RunMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun idx => step3Run_noRand _ _ _

end Arboricity.Full
