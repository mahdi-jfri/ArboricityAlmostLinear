module

public import Arboricity.Full.ProgRoundStep3

/-!
# Step 3 of Algorithm 4: combined preparation procedure

This file composes the four helper procedures of `Arboricity/Full/ProgRoundStep3.lean` into a
single heap-allocating preparation procedure `step3Prep` for Step 3 of Algorithm 4
(Sections 6.2–6.3):

* `step3PrepSpace n m := 3 * n + 4 * m + 2`: words allocated from the heap `h` for the flag arrays
  `inA`, `inD`, the vertex list `D \ A`, the edge array of `H = G - A`, the edge-index map
  `keptEdgeIndices G (V \ A)`, and the restricted coloring `cH` of `H - (D \ A)`.
* `step3Prep`: marks `A` and `D`, builds `D \ A`, scans `G` once to build `H`, the edge map, and
  `cH`, and returns `1` iff some edge of `H` meets `D \ A`, in `O(n + m + 1)` time.
* `liftColoring_restrict_no_meeting`: proves that when no edge of `H` meets `D \ A`, lifting the
  restricted coloring `cH` back to `G` produces `fun j => if G.IsMeeting A j then 0 else c₁ j`,
  matching the `cont_no_meeting` transition of `RoundStep` (`Arboricity/Full/Rounds.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

/-! ### Layout constants and heap-splitting lemma -/

/-- Heap space (in words) allocated by `step3Prep` on a graph with `n` vertices and `m` edges. -/
def step3PrepSpace (n m : ℕ) : ℕ :=
  3 * n + 4 * m + 2

/-- Offsets of the arrays allocated by `step3Prep` from base heap pointer `h`. -/
def step3DiffOff (n : ℕ) : ℕ := 2 * n
def step3HEdgesOff (n : ℕ) : ℕ := 3 * n + 1
def step3EdgeMapOff (n m : ℕ) : ℕ := 3 * n + 1 + 2 * m
def step3CHOff (n m : ℕ) : ℕ := 3 * n + 2 + 3 * m

/-- Split `Assn.free h (2 ^ w - h)` into the six zero-initialized arrays of `step3Prep` plus the
remaining free heap starting at `h + step3PrepSpace n m`. -/
theorem split_free_step3Prep {h n m w : ℕ} (hle : h + step3PrepSpace n m ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      Assn.list h (List.replicate n 0) *
      Assn.list (h + n) (List.replicate n 0) *
      Assn.list (h + step3DiffOff n) (List.replicate (n + 1) 0) *
      Assn.list (h + step3HEdgesOff n) (List.replicate (2 * m) 0) *
      Assn.list (h + step3EdgeMapOff n m) (List.replicate (m + 1) 0) *
      Assn.list (h + step3CHOff n m) (List.replicate m 0) *
      Assn.free (h + step3PrepSpace n m) (2 ^ w - (h + step3PrepSpace n m)) := by
  have split1 : ∀ (a k r : ℕ), Assn.free a (k + r) = Assn.list a (List.replicate k 0) * Assn.free (a + k) r :=
    fun a k r => Assn.free_add a k r
  unfold step3PrepSpace at hle
  have e1 : 2 ^ w - h = n + (2 ^ w - (h + n)) := by omega
  have e2 : 2 ^ w - (h + n) = n + (2 ^ w - (h + step3DiffOff n)) := by
    unfold step3DiffOff; omega
  have e3 : 2 ^ w - (h + step3DiffOff n) = (n + 1) + (2 ^ w - (h + step3HEdgesOff n)) := by
    unfold step3DiffOff step3HEdgesOff; omega
  have e4 : 2 ^ w - (h + step3HEdgesOff n) = (2 * m) + (2 ^ w - (h + step3EdgeMapOff n m)) := by
    unfold step3HEdgesOff step3EdgeMapOff; omega
  have e5 : 2 ^ w - (h + step3EdgeMapOff n m) = (m + 1) + (2 ^ w - (h + step3CHOff n m)) := by
    unfold step3EdgeMapOff step3CHOff; omega
  have e6 : 2 ^ w - (h + step3CHOff n m) = m + (2 ^ w - (h + step3PrepSpace n m)) := by
    unfold step3PrepSpace step3CHOff; omega
  rw [e1, split1, e2, split1, show h + n + n = h + step3DiffOff n by unfold step3DiffOff; omega,
    e3, split1, show h + step3DiffOff n + (n + 1) = h + step3HEdgesOff n by
      unfold step3DiffOff step3HEdgesOff; omega,
    e4, split1, show h + step3HEdgesOff n + 2 * m = h + step3EdgeMapOff n m by
      unfold step3HEdgesOff step3EdgeMapOff; omega,
    e5, split1, show h + step3EdgeMapOff n m + (m + 1) = h + step3CHOff n m by
      unfold step3EdgeMapOff step3CHOff; omega,
    e6, split1, show h + step3CHOff n m + m = h + step3PrepSpace n m by
      unfold step3CHOff step3PrepSpace; omega]
  ac_rfl

/-- When no edge of `G - A` meets `D \ A`, lifting the restricted coloring produced by
`scanSubgraph` back to `G` yields `fun j => if G.IsMeeting A j then 0 else c₁ j` on all edges
`j < G.m`. -/
theorem liftColoring_restrict_no_meeting {G : Multigraph} (hG : G.IsValid) {D A : Finset ℕ}
    {c₁ : ℕ → ℕ} (hno : ∀ j < G.m, ¬ G.IsMeeting A j → ¬ G.IsMeeting (D \ A) j)
    {j : ℕ} (hj : j < G.m) :
    liftColoring G (Finset.range G.n \ A)
        (restrictColoring G (Finset.range G.n \ A) (step3ZeroedColor G D A c₁)) j =
      if G.IsMeeting A j then 0 else c₁ j := by
  unfold liftColoring restrictColoring step3ZeroedColor
  by_cases hA : G.IsMeeting A j
  · have hnotIn : ¬ G.IsInside (Finset.range G.n \ A) j := by
      rw [isInside_sdiff_iff_not_isMeeting hG A hj]; exact not_not.mpr hA
    simp [hA, hnotIn]
  · have hIn : G.IsInside (Finset.range G.n \ A) j :=
      (isInside_sdiff_iff_not_isMeeting hG A hj).mpr hA
    have hmem : j ∈ keptEdgeIndices G (Finset.range G.n \ A) :=
      (mem_keptEdgeIndices_iff G _ j).mpr ⟨hj, hIn⟩
    have hidx : (keptEdgeIndices G (Finset.range G.n \ A)).idxOf j <
        (keptEdgeIndices G (Finset.range G.n \ A)).length :=
      List.idxOf_lt_length_of_mem hmem
    have hget : (keptEdgeIndices G (Finset.range G.n \ A))[
        (keptEdgeIndices G (Finset.range G.n \ A)).idxOf j]'hidx = j :=
      List.getElem_idxOf hidx
    have hnotDA : ¬ G.IsMeeting (D \ A) j := hno j hj hA
    simp only [hIn, hA, ↓reduceIte, List.getElem?_eq_getElem hidx, Option.getD_some, hget, hnotDA]

/-! ### Combined preparation procedure `step3Prep` -/

/-- Named input for `step3Prep`. -/
structure Step3PrepInput where
  G : Multigraph
  aList : List ℕ
  dList : List ℕ
  c₁ : ℕ → ℕ

/-- Prepare all inputs for Step 3 of Algorithm 4: mark `A` and `D` in flag arrays, construct
`D \ A`, scan `G` once to build `H = G - A`, the edge-index map, and the restricted coloring `cH`,
and return `1` iff some edge of `H` meets `D \ A`. -/
wram_def step3Prep (markIdx diffIdx scanIdx : ℕ) (eAddr, n, m, cAddr, aAddr, dAddr, h) {
  inA := h
  inD := h + n
  dMinusA := inD + n
  hEdges := (dMinusA + n) + 1
  edgeMap := hEdges + (m + m)
  cH := (edgeMap + m) + 1
  r1 := markIdx(aAddr, inA)
  r2 := markIdx(dAddr, inD)
  r3 := diffIdx(dAddr, inA, dMinusA)
  hasMeet := scanIdx(eAddr, m, cAddr, inA, inD, hEdges, edgeMap, cH)
  return hasMeet
}

/-- Specification of `step3Prep`: allocates `step3PrepSpace G.n G.m` words from `h`, builds
`D \ A`, `H = G.deleteVerts A`, `keptEdgeIndices G (V \ A)`, and the restricted coloring of
`H - (D \ A)`, and returns `1` iff some edge of `H` meets `D \ A`, in `O(G.n + G.m + 1)` time. -/
def step3PrepSpec (w : ℕ) : Spec Step3PrepInput where
  pre := fun x args => ⨆ (eAddr : ℕ) (cAddr : ℕ) (aAddr : ℕ) (dAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.G.n, x.G.m, cAddr, aAddr, dAddr, h] ∧
      x.G.IsValid ∧
      x.aList.Nodup ∧ (∀ v ∈ x.aList, v < x.G.n) ∧
      x.dList.Nodup ∧ (∀ v ∈ x.dList, v < x.G.n) ∧
      aAddr + 1 < 2 ^ w ∧ dAddr + 1 < 2 ^ w ∧
      h + step3PrepSpace x.G.n x.G.m < 2 ^ w ∧
      2 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c₁) *
      Assn.seq aAddr x.aList *
      Assn.seq dAddr x.dList *
      Assn.free h (2 ^ w - h)
  post := fun x args v => ⨆ (eAddr : ℕ) (cAddr : ℕ) (aAddr : ℕ) (dAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.G.n, x.G.m, cAddr, aAddr, dAddr, h] ∧
      (v = 0 ∨ v = 1) ∧
      (v = 1 ↔ ∃ j < x.G.m,
        ¬ x.G.IsMeeting x.aList.toFinset j ∧
        x.G.IsMeeting (x.dList.toFinset \ x.aList.toFinset) j)⌝ *
      Assn.list eAddr (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c₁) *
      Assn.seq aAddr x.aList *
      Assn.seq dAddr x.dList *
      Assn.seq (h + step3DiffOff x.G.n) (diffList x.aList.toFinset x.dList) *
      Assn.list (h + step3HEdgesOff x.G.n) (edgeCells (x.G.deleteVerts x.aList.toFinset).edges) *
      Assn.seq (h + step3EdgeMapOff x.G.n x.G.m)
        (keptEdgeIndices x.G (Finset.range x.G.n \ x.aList.toFinset)) *
      Assn.list (h + step3CHOff x.G.n x.G.m)
        ((List.range (x.G.deleteVerts x.aList.toFinset).m).map
          (restrictColoring x.G (Finset.range x.G.n \ x.aList.toFinset)
            (step3ZeroedColor x.G x.dList.toFinset x.aList.toFinset x.c₁))) *
      Assn.free (h + step3PrepSpace x.G.n x.G.m) (2 ^ w - (h + step3PrepSpace x.G.n x.G.m))

theorem step3Prep_noRand (markIdx diffIdx scanIdx : ℕ) :
    (step3Prep markIdx diffIdx scanIdx).NoRand := by
  simp [step3Prep, Stmt.NoRand]

private theorem nodup_lt_length_le {n : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < n) : xs.length ≤ n := by
  have hsub : xs.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hcard : xs.toFinset.card ≤ n := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd] at hcard

theorem step3Prep_meets {w : ℕ} {p : Program} {f markIdx diffIdx scanIdx : ℕ}
    (hp : p.procs[f]? = some (step3Prep markIdx diffIdx scanIdx))
    (hmark : Meets w p markIdx ((markFlagsSpec w).withCost fun x _ => 25 * x.2.length + 30))
    (hdiff : Meets w p diffIdx ((buildDiffSpec w).withCost fun x _ => 40 * x.2.2.2.length + 50))
    (hscan : Meets w p scanIdx ((scanSubgraphSpec w).withCost fun x _ => 110 * x.G.m + 50)) :
    Meets w p f ((step3PrepSpec w).withCost fun x _ => 90 * x.G.n + 110 * x.G.m + 240) := by
  sep_enter ⟨G, aList, dList, c₁⟩ with hG haNd haLt hdNd hdLt ha1 hd1 hSpace h2
  have haLen : aList.length ≤ G.n := nodup_lt_length_le haNd haLt
  have hdLen : dList.length ≤ G.n := nodup_lt_length_le hdNd hdLt
  have hsp : h + (3 * G.n + 4 * G.m + 2) < 2 ^ w := hSpace
  have h1 : 1 < 2 ^ w := by omega
  have h2m : 2 * G.m < 2 ^ w := by omega
  have hdiff_lt : h + step3DiffOff G.n + 1 < 2 ^ w := by unfold step3DiffOff; omega
  have hem_lt : h + step3EdgeMapOff G.n G.m + 1 < 2 ^ w := by unfold step3EdgeMapOff; omega
  sep_apply split_free_step3Prep (le_of_lt hSpace)
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hcH_lt : edgeMap + G.m + 1 < 2 ^ w := by omega
  sep_step
  have h_inD : inD = h + G.n := by omega
  have h_dMA : dMinusA = h + step3DiffOff G.n := by unfold step3DiffOff; omega
  have h_hE : hEdges = h + step3HEdgesOff G.n := by unfold step3HEdgesOff; omega
  have h_em : edgeMap = h + step3EdgeMapOff G.n G.m := by unfold step3EdgeMapOff; omega
  have h_cH : cH = h + step3CHOff G.n G.m := by unfold step3CHOff; omega
  subst h_inD h_dMA h_hE h_em h_cH
  sep_step from (G.n, aList)
  sep_step from (G.n, dList)
  sep_step from (G.n, G.n, aList.toFinset, dList)
  sep_step from ⟨G, dList.toFinset, aList.toFinset, c₁⟩ with hhm01 hhmIff
  sep_run

/-! ### Module -/

/-- Module containing `step3Prep`. -/
def roundStep3PrepMod : Module String := ⟨[
  ("step3Prep", fun idx => step3Prep (idx "markFlags") (idx "buildDiff") (idx "scanSubgraph"))
]⟩

theorem roundStep3PrepMod_noRand : roundStep3PrepMod.NoRand := by
  unfold roundStep3PrepMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun idx => step3Prep_noRand _ _ _

end Arboricity.Full
