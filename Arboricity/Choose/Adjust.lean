module

public import Arboricity.Choose.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `AdjustWeights` loop: Lemmas 5.7, 5.8, and 5.10

This file formalizes the while loop of Algorithm 3 (`AdjustWeights`, Section 5.3)
as a state-transition relation so that every lemma holds for any valid choice of negative-weight
vertex `v` and leaf color `i`:

* **Rooted tree helpers** in `H = graphH G k c`: `parentH`, `parentEdgeH`, `depthH`, `HasParentIn`,
  `parentsIn`, `childrenIn`, `numParents`, `numChildren`, `IsIsolatedInColor`, `IsPrunedColor`.
* **Lemma 5.7** (`lemma_5_7`): every `v ≠ r` with initial weight `w(v) < 0` is a leaf in some
  color `i ∈ {1, …, k}`.
* **Transition relation**: `AdjustState`, `updateWeight`, `AdjustStep`, `AdjustSteps`,
  `adjustInitState`, `IsTerminal`.
* **Lemma 5.8** (`lemma_5_8`, `exists_terminal_adjustSteps`): the paper's invariant
  `k w(v) ≥ numChildren(v) - numParents(v)` holds throughout the loop, every step is possible
  while a non-root vertex has negative weight, the loop takes at most `k n` steps, and every
  `v ≠ r` isolated in any color has weight `≤ 0` (hence `0` at termination).
* **Lemma 5.10** (`lemma_5_10`): setting `w(r) = deg_H(r) / k` before the loop keeps `w(r) ≥ 0`
  and maintains total weight `∑_{v ∈ V ∪ {r}} w(v) = 2(n/t + u/k)` throughout the loop.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Rooted tree parents, children, and isolation in `H` -/

/-- Parent of vertex `v` in color-`i` tree `F_i` of `graphH G k c` rooted at `r = G.n`
(defaults to `G.n` outside the valid range). -/
noncomputable def parentH (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (i v : ℕ) : ℕ :=
  @dite _ (G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k) (Classical.propDecidable _)
    (fun h => treeParent (graphH G k c) (colorEdgeSet (graphH G k c) (colorH G k c) i)
      (graphH_color_isSpanningTree h.1 h.2.1 h.2.2.1 h.2.2.2) G.n (by simp [graphH]) v)
    (fun _ => G.n)

/-- Parent edge of vertex `v` in color-`i` tree `F_i` of `graphH G k c` rooted at `r = G.n`
(defaults to `0` outside the valid range). -/
noncomputable def parentEdgeH (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (i v : ℕ) : ℕ :=
  @dite _ (G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k) (Classical.propDecidable _)
    (fun h => treeParentEdge (graphH G k c) (colorEdgeSet (graphH G k c) (colorH G k c) i)
      (graphH_color_isSpanningTree h.1 h.2.1 h.2.2.1 h.2.2.2) G.n (by simp [graphH]) v)
    (fun _ => 0)

/-- Depth of vertex `v` in color-`i` tree `F_i` of `graphH G k c` rooted at `r = G.n`. -/
noncomputable def depthH (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (i v : ℕ) : ℕ :=
  @dite _ (G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k) (Classical.propDecidable _)
    (fun h => treeDepth (graphH G k c) (colorEdgeSet (graphH G k c) (colorH G k c) i)
      (graphH_color_isSpanningTree h.1 h.2.1 h.2.2.1 h.2.2.2) G.n (by simp [graphH]) v)
    (fun _ => 0)

lemma parentH_lt {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    parentH G k c i v < G.n + 1 := by
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k := ⟨hG, hc, hi1, hik⟩
  unfold parentH
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact treeParent_lt (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi1 hik) (by simp [graphH])
    (by simp [graphH]; omega) (by omega)

lemma parentH_ne {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    parentH G k c i v ≠ v := by
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k := ⟨hG, hc, hi1, hik⟩
  unfold parentH
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact treeParent_ne (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi1 hik) (by simp [graphH])
    (by simp [graphH]; omega) (by omega)

lemma parentEdgeH_mem {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    parentEdgeH G k c i v ∈ colorEdgeSet (graphH G k c) (colorH G k c) i := by
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k := ⟨hG, hc, hi1, hik⟩
  unfold parentEdgeH
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact treeParentEdge_mem (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi1 hik) (by simp [graphH])
    (by simp [graphH]; omega) (by omega)

lemma parentEdgeH_lt_m {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    parentEdgeH G k c i v < (graphH G k c).m :=
  Finset.mem_range.mp (Finset.mem_filter.mp (parentEdgeH_mem hG hc hi1 hik hv)).1

lemma parentEdgeH_color {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    colorH G k c (parentEdgeH G k c i v) = i :=
  (Finset.mem_filter.mp (parentEdgeH_mem hG hc hi1 hik hv)).2

lemma parentEdgeH_joins {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    (graphH G k c).Joins (parentEdgeH G k c i v) (parentH G k c i v) v := by
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k := ⟨hG, hc, hi1, hik⟩
  unfold parentH parentEdgeH
  rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)]
  exact treeParentEdge_joins (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi1 hik) (by simp [graphH])
    (by simp [graphH]; omega) (by omega)

lemma depthH_parent {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {v : ℕ} (hv : v < G.n) :
    depthH G k c i (parentH G k c i v) + 1 = depthH G k c i v := by
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k := ⟨hG, hc, hi1, hik⟩
  unfold depthH parentH
  simp only [dite_eq_left_of_eq_true (eq_true hcond)]
  exact treeDepth_parent (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi1 hik) (by simp [graphH])
    (by simp [graphH]; omega) (by omega)

lemma parentEdgeH_inj {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i₁ i₂ v₁ v₂ : ℕ}
    (hi₁1 : 1 ≤ i₁) (hi₁k : i₁ ≤ k) (hi₂1 : 1 ≤ i₂) (hi₂k : i₂ ≤ k)
    (hv₁ : v₁ < G.n) (hv₂ : v₂ < G.n)
    (heq : parentEdgeH G k c i₁ v₁ = parentEdgeH G k c i₂ v₂) :
    i₁ = i₂ ∧ v₁ = v₂ := by
  have hcol : i₁ = i₂ := by
    have h1 := parentEdgeH_color hG hc hi₁1 hi₁k hv₁
    have h2 := parentEdgeH_color hG hc hi₂1 hi₂k hv₂
    rw [heq] at h1
    exact h1.symm.trans h2
  subst hcol
  refine ⟨rfl, ?_⟩
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i₁ ∧ i₁ ≤ k := ⟨hG, hc, hi₁1, hi₁k⟩
  unfold parentEdgeH at heq
  simp only [dite_eq_left_of_eq_true (eq_true hcond)] at heq
  exact treeParentEdge_inj (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi₁1 hi₁k) (by simp [graphH])
    (by simp [graphH]; omega) (by omega) (by simp [graphH]; omega) (by omega) heq

lemma exists_parentEdgeH_of_mem {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {e : ℕ} (he : e ∈ colorEdgeSet (graphH G k c) (colorH G k c) i) :
    ∃ v < G.n, parentEdgeH G k c i v = e := by
  have hcond : G.IsValid ∧ G.IsPartialColoring k c ∧ 1 ≤ i ∧ i ≤ k := ⟨hG, hc, hi1, hik⟩
  obtain ⟨v, hv, hne, heq⟩ := exists_treeParentEdge_of_mem (graphH_isValid hG k c)
    (graphH_color_isSpanningTree hG hc hi1 hik) (r := G.n) (by simp [graphH]) he
  rw [graphH_n] at hv
  refine ⟨v, by omega, ?_⟩
  unfold parentEdgeH
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact heq

/-! ### Active parents, children, pruned subtrees, and Lemma 5.7 -/

/-- Vertex `v < G.n` still has its parent edge in color `i` in `active`. -/
def HasParentIn (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) (i v : ℕ) : Prop :=
  v < G.n ∧ parentEdgeH G k c i v ∈ active

/-- The colors `i ∈ {1, …, k}` in which `v` has a parent in `active`. -/
noncomputable def parentsIn (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) (v : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun i => HasParentIn G k c active i v) (Classical.decPred _) (Finset.Icc 1 k)

/-- The children of `v` in color `i` in `active`: vertices `u < G.n` whose parent in `F_i` is `v`
and whose parent edge is still in `active`. -/
noncomputable def childrenIn (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) (i v : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun u => parentH G k c i u = v ∧ parentEdgeH G k c i u ∈ active)
    (Classical.decPred _) (Finset.range G.n)

/-- Total number of parents of `v` across colors `1, …, k` in `active`. -/
noncomputable def numParents (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) (v : ℕ) : ℕ :=
  (parentsIn G k c active v).card

/-- Total number of children of `v` across colors `1, …, k` in `active` (counting each color
separately, as in Lemma 5.8's proof). -/
noncomputable def numChildren (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) (v : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, (childrenIn G k c active i v).card

/-- Vertex `v` is isolated in color `i` in `active` (meets no edge of color `i` in `active`). -/
def IsIsolatedInColor (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) (i v : ℕ) : Prop :=
  ∀ j ∈ active, colorH G k c j = i → ¬ (graphH G k c).IsMeeting {v} j

/-- Pruned-subtree invariant in color `i`: whenever `u < G.n` keeps its parent edge in `active`
and its parent `y < G.n`, `y` also keeps its parent edge in `active`. -/
def IsPrunedColor (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) (i : ℕ) : Prop :=
  ∀ u < G.n, parentEdgeH G k c i u ∈ active → parentH G k c i u < G.n →
    parentEdgeH G k c i (parentH G k c i u) ∈ active

lemma mem_parentsIn {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ} {v i : ℕ} :
    i ∈ parentsIn G k c active v ↔ i ∈ Finset.Icc 1 k ∧ HasParentIn G k c active i v := by
  unfold parentsIn; simp

lemma mem_childrenIn {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ} {i v u : ℕ} :
    u ∈ childrenIn G k c active i v ↔
      u < G.n ∧ parentH G k c i u = v ∧ parentEdgeH G k c i u ∈ active := by
  unfold childrenIn; simp

lemma isIsolatedInColor_iff {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hpruned : IsPrunedColor G k c active i)
    {v : ℕ} (hv : v < G.n) :
    IsIsolatedInColor G k c active i v ↔ parentEdgeH G k c i v ∉ active := by
  constructor
  · intro hiso hmem
    have hj := parentEdgeH_joins hG hc hi1 hik hv
    have hm : (graphH G k c).IsMeeting {v} (parentEdgeH G k c i v) :=
      (Multigraph.isMeeting_of_joins hj).mpr (Or.inr (Finset.mem_singleton_self v))
    exact hiso _ hmem (parentEdgeH_color hG hc hi1 hik hv) hm
  · intro hnot j hj hcol hmeet
    have hj_mem : j ∈ colorEdgeSet (graphH G k c) (colorH G k c) i :=
      Finset.mem_filter.mpr ⟨hsub hj, hcol⟩
    obtain ⟨u, hu, rfl⟩ := exists_parentEdgeH_of_mem hG hc hi1 hik hj_mem
    have hjoin := parentEdgeH_joins hG hc hi1 hik hu
    have hor := (Multigraph.isMeeting_of_joins hjoin).mp hmeet
    simp only [Finset.mem_singleton] at hor
    rcases hor with hp | rfl
    · have := hpruned u hu hj (hp ▸ hv)
      rw [hp] at this
      exact hnot this
    · exact hnot hj

/-- Under `IsPrunedColor`, every vertex `v < G.n` keeping its parent edge in color `i` is
reachable from `r = G.n` using active edges of color `i`. -/
lemma reachable_root_of_parentEdge_mem {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hpruned : IsPrunedColor G k c active i) :
    ∀ {v : ℕ}, v < G.n → parentEdgeH G k c i v ∈ active →
      (graphH G k c).ReachableIn ((active.filter fun j => colorH G k c j = i : Finset ℕ) : Set ℕ)
        G.n v := by
  suffices ∀ d, ∀ v < G.n, depthH G k c i v = d → parentEdgeH G k c i v ∈ active →
      (graphH G k c).ReachableIn ((active.filter fun j => colorH G k c j = i : Finset ℕ) : Set ℕ)
        G.n v by
    intro v hv hmem
    exact this (depthH G k c i v) v hv rfl hmem
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hv hd hmem
    have hy_lt : parentH G k c i v < G.n + 1 := parentH_lt hG hc hi1 hik hv
    have he_in : parentEdgeH G k c i v ∈
        ((active.filter fun j => colorH G k c j = i : Finset ℕ) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, parentEdgeH_color hG hc hi1 hik hv⟩)
    have hstep : (graphH G k c).ReachableIn
        ((active.filter fun j => colorH G k c j = i : Finset ℕ) : Set ℕ)
        (parentH G k c i v) v :=
      Multigraph.ReachableIn.single he_in (parentEdgeH_joins hG hc hi1 hik hv)
    by_cases hyr : parentH G k c i v = G.n
    · rwa [hyr] at hstep
    · have hyG : parentH G k c i v < G.n := by omega
      have hy_mem : parentEdgeH G k c i (parentH G k c i v) ∈ active := hpruned v hv hmem hyG
      have hdy : depthH G k c i (parentH G k c i v) < d := by
        have := depthH_parent hG hc hi1 hik hv
        omega
      exact (ih (depthH G k c i (parentH G k c i v)) hdy (parentH G k c i v) hyG rfl hy_mem).trans
        hstep

/-- For any `v < G.n`, `numParents(v) + numChildren(v) ≤ deg_H(v)`.
Used in both Lemma 5.7 and the initial invariant of Lemma 5.8. -/
lemma numParents_add_numChildren_le_degree {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (active : Finset ℕ) {v : ℕ} (hv : v < G.n) :
    numParents G k c active v + numChildren G k c active v ≤ (graphH G k c).degree v := by
  classical
  let H := graphH G k c
  let inc := (Finset.range H.m).filter (H.IsMeeting {v})
  rw [degree_eq_card_filter H v]
  let Pset := (parentsIn G k c active v).image (fun i => parentEdgeH G k c i v)
  let Cset := (Finset.Icc 1 k).biUnion fun i =>
    (childrenIn G k c active i v).image (fun u => parentEdgeH G k c i u)
  have hP_card : Pset.card = numParents G k c active v := by
    unfold Pset numParents
    refine Finset.card_image_of_injOn ?_
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_Icc.mp (mem_parentsIn.mp hi₁).1
    have h2 := Finset.mem_Icc.mp (mem_parentsIn.mp hi₂).1
    exact (parentEdgeH_inj hG hc h1.1 h1.2 h2.1 h2.2 hv hv heq).1
  have hC_card : Cset.card = numChildren G k c active v := by
    unfold Cset numChildren
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      refine Finset.card_image_of_injOn ?_
      intro u₁ hu₁ u₂ hu₂ heq
      exact (parentEdgeH_inj hG hc hi1 hik hi1 hik
        (mem_childrenIn.mp hu₁).1 (mem_childrenIn.mp hu₂).1 heq).2
    · intro i₁ hi₁ i₂ hi₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨u₂, hu₂, heq⟩
      have h1 := Finset.mem_Icc.mp hi₁
      have h2 := Finset.mem_Icc.mp hi₂
      exact hne (parentEdgeH_inj hG hc h1.1 h1.2 h2.1 h2.2
        (mem_childrenIn.mp hu₁).1 (mem_childrenIn.mp hu₂).1 heq.symm).1
  have hdisj : Disjoint Pset Cset := by
    rw [Finset.disjoint_left]
    intro e heP heC
    rcases Finset.mem_image.mp heP with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_biUnion.mp heC with ⟨i₂, hi₂, he₂⟩
    rcases Finset.mem_image.mp he₂ with ⟨u, hu, heq⟩
    have h1 := Finset.mem_Icc.mp (mem_parentsIn.mp hi₁).1
    have h2 := Finset.mem_Icc.mp hi₂
    rcases mem_childrenIn.mp hu with ⟨hu_lt, hp_eq, _⟩
    have ⟨rfl, huv⟩ := parentEdgeH_inj hG hc h1.1 h1.2 h2.1 h2.2 hv hu_lt heq.symm
    subst huv
    exact parentH_ne hG hc h1.1 h1.2 hv hp_eq
  have hsub_inc : Pset ∪ Cset ⊆ inc := by
    intro e he
    rcases Finset.mem_union.mp he with heP | heC
    · rcases Finset.mem_image.mp heP with ⟨i, hi, rfl⟩
      have h1 := Finset.mem_Icc.mp (mem_parentsIn.mp hi).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (parentEdgeH_lt_m hG hc h1.1 h1.2 hv),
        (Multigraph.isMeeting_of_joins (parentEdgeH_joins hG hc h1.1 h1.2 hv)).mpr
          (Or.inr (Finset.mem_singleton_self v))⟩
    · rcases Finset.mem_biUnion.mp heC with ⟨i, hi, he₂⟩
      rcases Finset.mem_image.mp he₂ with ⟨u, hu, rfl⟩
      have h1 := Finset.mem_Icc.mp hi
      rcases mem_childrenIn.mp hu with ⟨hu_lt, hp_eq, _⟩
      have hj := parentEdgeH_joins hG hc h1.1 h1.2 hu_lt
      rw [hp_eq] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (parentEdgeH_lt_m hG hc h1.1 h1.2 hu_lt),
        (Multigraph.isMeeting_of_joins hj).mpr (Or.inl (Finset.mem_singleton_self v))⟩
  rw [← hP_card, ← hC_card, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub_inc

lemma numParents_full {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {v : ℕ} (hv : v < G.n) :
    numParents G k c (Finset.range (graphH G k c).m) v = k := by
  unfold numParents
  have heq : parentsIn G k c (Finset.range (graphH G k c).m) v = Finset.Icc 1 k := by
    ext i
    simp only [mem_parentsIn, HasParentIn, Finset.mem_range, and_iff_left_iff_imp]
    intro hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact ⟨hv, parentEdgeH_lt_m hG hc hi1 hik hv⟩
  rw [heq, Nat.card_Icc]
  omega

/-- **Lemma 5.7** (Section 5.3): for every vertex `v ≠ r` (`v < G.n`) with `w(v) < 0` in
Definition 5.1, there is a color `i ∈ {1, …, k}` in which `v` is a leaf (has a parent and no
children). -/
theorem lemma_5_7 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t : ℕ} (ht : 1 ≤ t)
    {v : ℕ} (hv : v < G.n) (hw : initWeight (graphH G k c) k t v < 0) :
    ∃ i ∈ Finset.Icc 1 k,
      HasParentIn G k c (Finset.range (graphH G k c).m) i v ∧
      childrenIn G k c (Finset.range (graphH G k c).m) i v = ∅ := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have htpos : (0 : ℚ) < t := by exact_mod_cast ht
  have hdeg_lt : (graphH G k c).degree v < 2 * k := by
    unfold initWeight at hw
    have hmul : ((graphH G k c).degree v : ℚ) < 2 * (k : ℚ) * (1 - 1 / (t : ℚ)) := by
      have h1 := mul_lt_mul_of_pos_left hw hkpos
      have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
      have h2 : (k : ℚ) * (((graphH G k c).degree v : ℚ) / k - 2 * (1 - 1 / (t : ℚ))) =
          ((graphH G k c).degree v : ℚ) - 2 * (k : ℚ) * (1 - 1 / (t : ℚ)) := by
        field_simp
      linarith
    have h1t : (1 : ℚ) - 1 / (t : ℚ) < 1 := by
      have : (0 : ℚ) < 1 / (t : ℚ) := div_pos zero_lt_one htpos
      linarith
    have h2k : 2 * (k : ℚ) * (1 - 1 / (t : ℚ)) < 2 * (k : ℚ) := by nlinarith
    exact_mod_cast lt_trans hmul h2k
  have hle := numParents_add_numChildren_le_degree hG hc (Finset.range (graphH G k c).m) hv
  rw [numParents_full hG hc hv] at hle
  by_contra hall
  push Not at hall
  have hge : k ≤ numChildren G k c (Finset.range (graphH G k c).m) v := by
    unfold numChildren
    have h1 : ∀ i ∈ Finset.Icc 1 k,
        1 ≤ (childrenIn G k c (Finset.range (graphH G k c).m) i v).card := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      exact Finset.Nonempty.card_pos
        (hall i hi ⟨hv, Finset.mem_range.mpr (parentEdgeH_lt_m hG hc hi1 hik hv)⟩)
    calc k = ∑ _i ∈ Finset.Icc 1 k, 1 := by simp
      _ ≤ ∑ i ∈ Finset.Icc 1 k, (childrenIn G k c (Finset.range (graphH G k c).m) i v).card :=
          Finset.sum_le_sum h1
  omega

/-! ### `AdjustWeights` state-transition relation (Algorithm 3) -/

/-- State of the while loop of `AdjustWeights`: the remaining active edge indices of `H` and
the current vertex weights `w : ℕ → ℚ`. -/
structure AdjustState where
  /-- Edge indices of `H = graphH G k c` currently present in `H_0`. -/
  active : Finset ℕ
  /-- Current vertex weights `w(v)`. -/
  w : ℕ → ℚ

/-- Weight update in step 2 of `AdjustWeights`: add `δ` to `w(v)` and subtract `δ` from `w(y)`. -/
def updateWeight (w : ℕ → ℚ) (v y : ℕ) (δ : ℚ) (u : ℕ) : ℚ :=
  if u = v then w v + δ else if u = y then w y - δ else w u

/-- One iteration of the while loop of `AdjustWeights` (Algorithm 3, lines 4–9): pick any
`v < G.n` with `s.w v < 0` and any color `i ∈ {1, …, k}` in which `v` has a parent `y` and no
children in `s.active`, set `δ = min (1 / k) (- s.w v)`, transfer `δ` from `y` to `v`, and remove
the parent edge `e` of `v` in color `i` from `s.active`. -/
def AdjustStep (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (s s' : AdjustState) : Prop :=
  ∃ v < G.n, ∃ i ∈ Finset.Icc 1 k,
    s.w v < 0 ∧
    HasParentIn G k c s.active i v ∧
    childrenIn G k c s.active i v = ∅ ∧
    s'.active = s.active.erase (parentEdgeH G k c i v) ∧
    s'.w = updateWeight s.w v (parentH G k c i v) (min (1 / (k : ℚ)) (- s.w v))

/-- Multi-step execution of the while loop of `AdjustWeights` from `s₀` counted by `steps`. -/
inductive AdjustSteps (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (s₀ : AdjustState) :
    ℕ → AdjustState → Prop
  | refl : AdjustSteps G k c s₀ 0 s₀
  | step {n : ℕ} {s₁ s₂ : AdjustState} :
      AdjustSteps G k c s₀ n s₁ → AdjustStep G k c s₁ s₂ →
      AdjustSteps G k c s₀ (n + 1) s₂

/-- Initial state of Algorithm 3 (`AdjustWeights`, lines 1–2): `H_0 = H`, Definition 5.1 weights
on `v < G.n`, and `w(r) = deg_H(r) / k` at `r = G.n`. -/
noncomputable def adjustInitState (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (t : ℕ) : AdjustState where
  active := Finset.range (graphH G k c).m
  w := fun v =>
    if v = G.n then ((graphH G k c).degree G.n : ℚ) / k
    else initWeight (graphH G k c) k t v

/-- A state is terminal for the while loop of `AdjustWeights` when every vertex of `V ∪ {r}` has
nonnegative weight. -/
def IsTerminal (G : Multigraph) (s : AdjustState) : Prop :=
  ∀ v < G.n + 1, 0 ≤ s.w v

lemma weightSum_updateWeight {w : ℕ → ℚ} {v y : ℕ} (hne : v ≠ y) (δ : ℚ) (S : Finset ℕ) :
    weightSum (updateWeight w v y δ) S =
      weightSum w S + (if v ∈ S then δ else 0) - (if y ∈ S then δ else 0) := by
  unfold weightSum updateWeight
  have h : ∑ u ∈ S, (if u = v then w v + δ else if u = y then w y - δ else w u) =
      ∑ u ∈ S, (w u + (if u = v then δ else 0) - (if u = y then δ else 0)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hne]
    · by_cases huy : u = y
      · subst huy; simp [huv]
      · simp [huv, huy]
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

/-! ### Loop invariant and Lemma 5.8 -/

/-- The combined loop invariant maintained by `AdjustStep` (Lemmas 5.8 and 5.9):
1. `active ⊆ Finset.range H.m`, and every uncolored edge of `H` stays in `active`;
2. every color `i ∈ {1, …, k}` satisfies `IsPrunedColor`;
3. for every `v < G.n`, `k · w(v) ≥ numChildren(v) - numParents(v)` (Equation (3));
4. every `v < G.n` isolated in some color `i ∈ {1, …, k}` has `w(v) ≤ 0`;
5. total active colored edges plus `steps` equals `k · G.n`;
6. total weight `∑_{v < G.n + 1} w(v)` equals its initial value. -/
def AdjustInv (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (W₀ : ℚ) (steps : ℕ)
    (s : AdjustState) : Prop :=
  s.active ⊆ Finset.range (graphH G k c).m ∧
  (∀ j < (graphH G k c).m, colorH G k c j = 0 → j ∈ s.active) ∧
  (∀ i ∈ Finset.Icc 1 k, IsPrunedColor G k c s.active i) ∧
  (∀ v < G.n,
    (numChildren G k c s.active v : ℚ) - (numParents G k c s.active v : ℚ) ≤ (k : ℚ) * s.w v) ∧
  (∀ v < G.n, (∃ i ∈ Finset.Icc 1 k, parentEdgeH G k c i v ∉ s.active) → s.w v ≤ 0) ∧
  (s.active.filter fun j => colorH G k c j ≠ 0).card + steps = k * G.n ∧
  weightSum s.w (Finset.range (G.n + 1)) = W₀

private lemma numParents_erase_parentEdge {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) {v u : ℕ} (hv : v < G.n) (hu : u < G.n)
    (hmem : parentEdgeH G k c i v ∈ active) :
    numParents G k c (active.erase (parentEdgeH G k c i v)) u =
      if u = v then numParents G k c active u - 1 else numParents G k c active u := by
  unfold numParents
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have heq : parentsIn G k c (active.erase (parentEdgeH G k c i u)) u =
        (parentsIn G k c active u).erase i := by
      ext j
      simp only [mem_parentsIn, Finset.mem_erase, Finset.mem_Icc, HasParentIn]
      constructor
      · rintro ⟨⟨hj1, hjk⟩, _, hne, hja⟩
        exact ⟨fun hji => hne (hji ▸ rfl), ⟨hj1, hjk⟩, hu, hja⟩
      · rintro ⟨hne, ⟨hj1, hjk⟩, _, hja⟩
        refine ⟨⟨hj1, hjk⟩, hu, ?_, hja⟩
        intro heq_e
        exact hne (parentEdgeH_inj hG hc hj1 hjk hi1 hik hu hu heq_e).1
    rw [heq, Finset.card_erase_of_mem]
    exact mem_parentsIn.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hik⟩, hu, hmem⟩
  · simp only [huv, ↓reduceIte]
    congr 1
    ext j
    simp only [mem_parentsIn, Finset.mem_Icc, HasParentIn, Finset.mem_erase]
    constructor
    · rintro ⟨hj, _, _, hja⟩; exact ⟨hj, hu, hja⟩
    · rintro ⟨⟨hj1, hjk⟩, _, hja⟩
      refine ⟨⟨hj1, hjk⟩, hu, ?_, hja⟩
      intro heq_e
      exact huv (parentEdgeH_inj hG hc hj1 hjk hi1 hik hu hv heq_e).2

private lemma numChildren_erase_parentEdge {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) {v u : ℕ} (hv : v < G.n)
    (hmem : parentEdgeH G k c i v ∈ active) :
    numChildren G k c (active.erase (parentEdgeH G k c i v)) u =
      if u = parentH G k c i v then numChildren G k c active u - 1 else numChildren G k c active u := by
  unfold numChildren
  have hcol : ∀ j ∈ Finset.Icc 1 k,
      (childrenIn G k c (active.erase (parentEdgeH G k c i v)) j u).card =
        if j = i ∧ u = parentH G k c i v then
          (childrenIn G k c active j u).card - 1
        else (childrenIn G k c active j u).card := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    by_cases hcond : j = i ∧ u = parentH G k c i v
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have heq : childrenIn G k c (active.erase (parentEdgeH G k c j v)) j (parentH G k c j v) =
          (childrenIn G k c active j (parentH G k c j v)).erase v := by
        ext w
        simp only [mem_childrenIn, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hp, hne, hwa⟩
          exact ⟨fun h => hne (h ▸ rfl), hw, hp, hwa⟩
        · rintro ⟨hne, hw, hp, hwa⟩
          refine ⟨hw, hp, ?_, hwa⟩
          intro heq_e
          exact hne (parentEdgeH_inj hG hc hj1 hjk hj1 hjk hw hv heq_e).2
      rw [heq, Finset.card_erase_of_mem]
      exact mem_childrenIn.mpr ⟨hv, rfl, hmem⟩
    · simp only [hcond, ↓reduceIte]
      congr 1
      ext w
      simp only [mem_childrenIn, Finset.mem_erase]
      constructor
      · rintro ⟨hw, hp, _, hwa⟩; exact ⟨hw, hp, hwa⟩
      · rintro ⟨hw, hp, hwa⟩
        refine ⟨hw, hp, ?_, hwa⟩
        intro heq_e
        obtain ⟨rfl, rfl⟩ := parentEdgeH_inj hG hc hj1 hjk hi1 hik hw hv heq_e
        exact hcond ⟨rfl, hp.symm⟩
  rw [Finset.sum_congr rfl hcol]
  by_cases huy : u = parentH G k c i v
  · subst huy
    simp only [and_true, ↓reduceIte]
    have hi_mem : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi1, hik⟩
    have hv_child : v ∈ childrenIn G k c active i (parentH G k c i v) :=
      mem_childrenIn.mpr ⟨hv, rfl, hmem⟩
    have hpos : 1 ≤ (childrenIn G k c active i (parentH G k c i v)).card :=
      Finset.Nonempty.card_pos ⟨v, hv_child⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ (Finset.Icc 1 k).erase i,
        (if x = i then (childrenIn G k c active x (parentH G k c i v)).card - 1
          else (childrenIn G k c active x (parentH G k c i v)).card) =
        ∑ x ∈ (Finset.Icc 1 k).erase i, (childrenIn G k c active x (parentH G k c i v)).card := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [(Finset.mem_erase.mp hx).1]
    rw [hrest]
    omega
  · simp only [huy, and_false, ↓reduceIte]

lemma adjustInv_init {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {w₀ : ℕ → ℚ}
    (hw₀ : ∀ v < G.n, w₀ v = initWeight (graphH G k c) k t v) :
    AdjustInv G k c (weightSum w₀ (Finset.range (G.n + 1))) 0
      ⟨Finset.range (graphH G k c).m, w₀⟩ := by
  let H := graphH G k c
  let cH := colorH G k c
  refine ⟨Finset.Subset.rfl, fun j hj _ => Finset.mem_range.mpr hj, ?_, ?_, ?_, ?_, rfl⟩
  · intro i hi _ _ _ hy
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact Finset.mem_range.mpr (parentEdgeH_lt_m hG hc hi1 hik hy)
  · intro v hv
    dsimp only
    rw [hw₀ v hv, numParents_full hG hc hv]
    have hle := numParents_add_numChildren_le_degree hG hc (Finset.range H.m) hv
    rw [numParents_full hG hc hv] at hle
    have hle_q : (k : ℚ) + (numChildren G k c (Finset.range H.m) v : ℚ) ≤ (H.degree v : ℚ) := by
      exact_mod_cast hle
    unfold initWeight
    have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hmul : (k : ℚ) * ((H.degree v : ℚ) / k - 2 * (1 - 1 / (t : ℚ))) =
        (H.degree v : ℚ) - 2 * (k : ℚ) + 2 * (k : ℚ) / (t : ℚ) := by
      field_simp; ring
    have hnonneg : (0 : ℚ) ≤ 2 * (k : ℚ) / (t : ℚ) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) (Nat.cast_nonneg t)
    linarith
  · intro v hv ⟨i, hi, hnot⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact absurd (Finset.mem_range.mpr (parentEdgeH_lt_m hG hc hi1 hik hv)) hnot
  · dsimp only
    rw [Nat.add_zero]
    have hpart : (Finset.range H.m).filter (fun j => cH j ≠ 0) =
        (Finset.range H.m) \ ((Finset.range H.m).filter fun j => cH j = 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
      tauto
    have hsub : (Finset.range H.m).filter (fun j => cH j = 0) ⊆ Finset.range H.m :=
      Finset.filter_subset _ _
    rw [hpart, Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have hm : H.m = k * G.n + G.uncolored c := graphH_m hG hc
    have hu : ((Finset.range H.m).filter fun j => cH j = 0).card = G.uncolored c := by
      simpa [Multigraph.uncolored] using graphH_uncolored G k c
    omega

lemma adjustInv_step {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {W₀ : ℚ} {n : ℕ} {s s' : AdjustState}
    (hinv : AdjustInv G k c W₀ n s) (hstep : AdjustStep G k c s s') :
    AdjustInv G k c W₀ (n + 1) s' := by
  rcases hinv with ⟨hsub, huncol, hpruned, hbound, hiso, hcnt, hsum⟩
  rcases hstep with ⟨v, hv, i, hi, hwv, hpar, hnoch, hact', hw'⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
  have he_mem : parentEdgeH G k c i v ∈ s.active := hpar.2
  have hy_lt : parentH G k c i v < G.n + 1 := parentH_lt hG hc hi1 hik hv
  have hvy : v ≠ parentH G k c i v := (parentH_ne hG hc hi1 hik hv).symm
  have hcol_e : colorH G k c (parentEdgeH G k c i v) = i := parentEdgeH_color hG hc hi1 hik hv
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  have hδ_le_inv : min (1 / (k : ℚ)) (- s.w v) ≤ 1 / (k : ℚ) := min_le_left _ _
  have hδ_le_neg : min (1 / (k : ℚ)) (- s.w v) ≤ - s.w v := min_le_right _ _
  have hδ_pos : 0 < min (1 / (k : ℚ)) (- s.w v) := lt_min (div_pos zero_lt_one hkpos) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hact']
    exact (Finset.erase_subset _ _).trans hsub
  · intro j hj hcj
    rw [hact']
    refine Finset.mem_erase.mpr ⟨?_, huncol j hj hcj⟩
    intro hje; rw [hje] at hcj; omega
  · intro j hj u hu hu_mem hp_lt
    rw [hact'] at hu_mem ⊢
    rcases Finset.mem_erase.mp hu_mem with ⟨_, hu_old⟩
    have hp_old := hpruned j hj u hu hu_old hp_lt
    refine Finset.mem_erase.mpr ⟨?_, hp_old⟩
    intro heq_e
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    obtain ⟨rfl, hp_eq⟩ := parentEdgeH_inj hG hc hj1 hjk hi1 hik hp_lt hv heq_e
    have hu_child : u ∈ childrenIn G k c s.active j v :=
      mem_childrenIn.mpr ⟨hu, hp_eq, hu_old⟩
    rw [hnoch] at hu_child
    exact Finset.notMem_empty u hu_child
  · intro u hu
    rw [hact', hw', numParents_erase_parentEdge hG hc hi1 hik hv hu he_mem,
      numChildren_erase_parentEdge hG hc hi1 hik hv he_mem]
    unfold updateWeight
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, hvy]
      have hpar_pos : 1 ≤ numParents G k c s.active u :=
        Finset.Nonempty.card_pos ⟨i, mem_parentsIn.mpr ⟨hi, hpar⟩⟩
      have hpar_q : (numParents G k c s.active u - 1 : ℕ) =
          (numParents G k c s.active u : ℚ) - 1 := by
        rw [Nat.cast_sub hpar_pos]; simp
      rw [hpar_q]
      have hold := hbound u hu
      by_cases hcase : 1 / (k : ℚ) ≤ - s.w u
      · have hδ_eq : min (1 / (k : ℚ)) (- s.w u) = 1 / (k : ℚ) := min_eq_left hcase
        have hkmul : (k : ℚ) * (s.w u + min (1 / (k : ℚ)) (- s.w u)) = (k : ℚ) * s.w u + 1 := by
          rw [hδ_eq]; field_simp
        linarith
      · push Not at hcase
        have hδ_eq : min (1 / (k : ℚ)) (- s.w u) = - s.w u := min_eq_right (le_of_lt hcase)
        have hkmul : (k : ℚ) * (s.w u + min (1 / (k : ℚ)) (- s.w u)) = 0 := by rw [hδ_eq]; ring
        have hlt_int : numChildren G k c s.active u < numParents G k c s.active u := by
          have hneg : (k : ℚ) * s.w u < 0 := mul_neg_of_pos_of_neg hkpos hwv
          have : (numChildren G k c s.active u : ℚ) < (numParents G k c s.active u : ℚ) := by
            linarith
          exact_mod_cast this
        have hle_q : (numChildren G k c s.active u : ℚ) + 1 ≤ (numParents G k c s.active u : ℚ) := by
          exact_mod_cast hlt_int
        linarith
    · by_cases huy : u = parentH G k c i v
      · simp only [huy, hvy.symm, ↓reduceIte]
        have hch_pos : 1 ≤ numChildren G k c s.active (parentH G k c i v) := by
          unfold numChildren
          have h1 : 1 ≤ (childrenIn G k c s.active i (parentH G k c i v)).card :=
            Finset.Nonempty.card_pos ⟨v, mem_childrenIn.mpr ⟨hv, rfl, he_mem⟩⟩
          calc 1 ≤ (childrenIn G k c s.active i (parentH G k c i v)).card := h1
            _ ≤ ∑ j ∈ Finset.Icc 1 k, (childrenIn G k c s.active j (parentH G k c i v)).card :=
                Finset.single_le_sum
                  (f := fun j => (childrenIn G k c s.active j (parentH G k c i v)).card)
                  (fun _ _ => Nat.zero_le _) hi
        have hch_q : (numChildren G k c s.active (parentH G k c i v) - 1 : ℕ) =
            (numChildren G k c s.active (parentH G k c i v) : ℚ) - 1 := by
          rw [Nat.cast_sub hch_pos]; simp
        rw [hch_q]
        have hold := hbound u hu
        rw [huy] at hold
        have hkδ : (k : ℚ) * min (1 / (k : ℚ)) (- s.w v) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hδ_le_inv (le_of_lt hkpos)
          rwa [mul_one_div_cancel hkne] at this
        linarith
      · simp only [huv, huy, ↓reduceIte]
        exact hbound u hu
  · intro u hu ⟨j, hj, hnot⟩
    rw [hw']; unfold updateWeight
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      linarith
    · have hnot_old : parentEdgeH G k c j u ∉ s.active := by
        intro hmem_old
        rw [hact', Finset.mem_erase] at hnot
        apply hnot
        refine ⟨?_, hmem_old⟩
        intro heq_e
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
        exact huv (parentEdgeH_inj hG hc hj1 hjk hi1 hik hu hv heq_e).2
      have hold := hiso u hu ⟨j, hj, hnot_old⟩
      by_cases huy : u = parentH G k c i v
      · simp only [huy, hvy.symm, ↓reduceIte]
        rw [huy] at hold
        linarith
      · simp only [huv, huy, ↓reduceIte]
        exact hold
  · rw [hact', Finset.filter_erase]
    have he_in_f : parentEdgeH G k c i v ∈ s.active.filter (fun j => colorH G k c j ≠ 0) :=
      Finset.mem_filter.mpr ⟨he_mem, by omega⟩
    have hpos : 1 ≤ (s.active.filter fun j => colorH G k c j ≠ 0).card :=
      Finset.Nonempty.card_pos ⟨_, he_in_f⟩
    rw [Finset.card_erase_of_mem he_in_f]
    omega
  · rw [hw', weightSum_updateWeight hvy _ (Finset.range (G.n + 1))]
    have hv_in : v ∈ Finset.range (G.n + 1) := Finset.mem_range.mpr (by omega)
    have hy_in : parentH G k c i v ∈ Finset.range (G.n + 1) := Finset.mem_range.mpr hy_lt
    simp [hv_in, hy_in, hsum]

lemma adjustInv_steps {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {W₀ : ℚ} {n : ℕ} {s₀ s : AdjustState}
    (hinv₀ : AdjustInv G k c W₀ 0 s₀) (hsteps : AdjustSteps G k c s₀ n s) :
    AdjustInv G k c W₀ n s := by
  induction hsteps with
  | refl => exact hinv₀
  | step _ hstep ih => exact adjustInv_step hG hk hc ih hstep

/-- Whenever `AdjustInv` holds and some non-root vertex `v < G.n` has `s.w v < 0`, a valid
`AdjustStep` exists (progress part of Lemma 5.8). -/
lemma exists_adjustStep_of_neg {G : Multigraph} {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} {W₀ : ℚ} {n : ℕ} {s : AdjustState}
    (hinv : AdjustInv G k c W₀ n s) {v : ℕ} (hv : v < G.n) (hwv : s.w v < 0) :
    ∃ s', AdjustStep G k c s s' := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hbound := hinv.2.2.2.1 v hv
  have hlt : numChildren G k c s.active v < numParents G k c s.active v := by
    have hneg : (k : ℚ) * s.w v < 0 := mul_neg_of_pos_of_neg hkpos hwv
    have : (numChildren G k c s.active v : ℚ) < (numParents G k c s.active v : ℚ) := by linarith
    exact_mod_cast this
  have hex : ∃ i ∈ Finset.Icc 1 k,
      HasParentIn G k c s.active i v ∧ childrenIn G k c s.active i v = ∅ := by
    by_contra hall
    push Not at hall
    have hge : numParents G k c s.active v ≤ numChildren G k c s.active v := by
      unfold numParents numChildren
      calc (parentsIn G k c s.active v).card
          = ∑ _i ∈ parentsIn G k c s.active v, 1 := by simp
        _ ≤ ∑ i ∈ parentsIn G k c s.active v, (childrenIn G k c s.active i v).card := by
            refine Finset.sum_le_sum fun i hi => ?_
            rcases mem_parentsIn.mp hi with ⟨hi_icc, hpar⟩
            exact Finset.Nonempty.card_pos (hall i hi_icc hpar)
        _ ≤ ∑ i ∈ Finset.Icc 1 k, (childrenIn G k c s.active i v).card :=
            Finset.sum_le_sum_of_subset (fun x hx => (mem_parentsIn.mp hx).1)
    omega
  obtain ⟨i, hi, hpar, hnoch⟩ := hex
  exact ⟨⟨s.active.erase (parentEdgeH G k c i v),
    updateWeight s.w v (parentH G k c i v) (min (1 / (k : ℚ)) (- s.w v))⟩,
    v, hv, i, hi, hwv, hpar, hnoch, rfl, rfl⟩

/-- **Lemma 5.8** (Section 5.3): starting from any initial weights `w₀` agreeing with
Definition 5.1 on `V` (`v < G.n`), every execution of `AdjustWeights` takes at most `k · n`
repetitions, maintains the invariant `k w(v) ≥ numChildren(v) - numParents(v)`, and at any
terminal state (`∀ v ≤ G.n, 0 ≤ w(v)`) every vertex `v < G.n` isolated in any color has
weight `0`. -/
theorem lemma_5_8 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {w₀ : ℕ → ℚ}
    (hw₀ : ∀ v < G.n, w₀ v = initWeight (graphH G k c) k t v)
    {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c ⟨Finset.range (graphH G k c).m, w₀⟩ steps s) :
    steps ≤ k * G.n ∧
    AdjustInv G k c (weightSum w₀ (Finset.range (G.n + 1))) steps s ∧
    (IsTerminal G s → ∀ v < G.n, ∀ i ∈ Finset.Icc 1 k,
      IsIsolatedInColor G k c s.active i v → s.w v = 0) := by
  have hinv := adjustInv_steps hG hk hc (adjustInv_init hG hk hc t hw₀) hsteps
  refine ⟨by have := hinv.2.2.2.2.2.1; omega, hinv, ?_⟩
  intro hterm v hv i hi hiso
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
  have hnot : parentEdgeH G k c i v ∉ s.active :=
    (isIsolatedInColor_iff hG hc hinv.1 hi1 hik (hinv.2.2.1 i hi) hv).mp hiso
  have hle := hinv.2.2.2.2.1 v hv ⟨i, hi, hnot⟩
  have hge := hterm v (by omega)
  linarith

/-- Termination of the `AdjustWeights` loop (Lemma 5.8): assuming `w(r)` stays nonnegative along
steps from `s₀`, there exists a terminal state `s` reachable in at most `k · n` steps. -/
theorem exists_terminal_adjustSteps {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {w₀ : ℕ → ℚ}
    (hw₀ : ∀ v < G.n, w₀ v = initWeight (graphH G k c) k t v)
    (hroot : ∀ n s, AdjustSteps G k c ⟨Finset.range (graphH G k c).m, w₀⟩ n s → 0 ≤ s.w G.n) :
    ∃ steps ≤ k * G.n, ∃ s,
      AdjustSteps G k c ⟨Finset.range (graphH G k c).m, w₀⟩ steps s ∧ IsTerminal G s := by
  let s₀ : AdjustState := ⟨Finset.range (graphH G k c).m, w₀⟩
  suffices ∀ rem n s, AdjustSteps G k c s₀ n s → k * G.n - n ≤ rem →
      ∃ steps ≤ k * G.n, ∃ s', AdjustSteps G k c s₀ steps s' ∧ IsTerminal G s' from
    this (k * G.n) 0 s₀ .refl (by omega)
  intro rem
  induction rem with
  | zero =>
    intro n s hsteps hrem
    have hinv := adjustInv_steps hG hk hc (adjustInv_init hG hk hc t hw₀) hsteps
    have hn_le : n ≤ k * G.n := by have := hinv.2.2.2.2.2.1; omega
    refine ⟨n, hn_le, s, hsteps, ?_⟩
    intro v hv
    by_cases hvr : v = G.n
    · subst hvr; exact hroot n s hsteps
    · by_contra hlt
      push Not at hlt
      obtain ⟨s', hstep⟩ := exists_adjustStep_of_neg hk hinv (by omega) hlt
      have hinv' := adjustInv_step hG hk hc hinv hstep
      have := hinv'.2.2.2.2.2.1
      omega
  | succ rem ih =>
    intro n s hsteps hrem
    have hinv := adjustInv_steps hG hk hc (adjustInv_init hG hk hc t hw₀) hsteps
    have hn_le : n ≤ k * G.n := by have := hinv.2.2.2.2.2.1; omega
    by_cases hall : ∀ v < G.n, 0 ≤ s.w v
    · refine ⟨n, hn_le, s, hsteps, ?_⟩
      intro v hv
      by_cases hvr : v = G.n
      · subst hvr; exact hroot n s hsteps
      · exact hall v (by omega)
    · push Not at hall
      obtain ⟨v, hv, hwv⟩ := hall
      obtain ⟨s', hstep⟩ := exists_adjustStep_of_neg hk hinv hv hwv
      exact ih (n + 1) s' (.step hsteps hstep) (by omega)

/-! ### Lemma 5.10 (the root weight) -/

/-- Number of active edges incident to the root `r = G.n`. -/
noncomputable def rootActiveDeg (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) : ℕ :=
  (active.filter ((graphH G k c).IsMeeting {G.n})).card

lemma adjustInitState_weight_nonroot (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (t : ℕ)
    {v : ℕ} (hv : v < G.n) :
    (adjustInitState G k c t).w v = initWeight (graphH G k c) k t v := by
  unfold adjustInitState
  have hne : v ≠ G.n := by omega
  simp [hne]

lemma adjustInitState_weightSum {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) :
    weightSum (adjustInitState G k c t).w (Finset.range (G.n + 1)) =
      2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k) := by
  have hinit := initWeight_sum_eq hG hk hc t
  unfold weightSum at hinit ⊢
  rw [Finset.sum_range_succ] at hinit ⊢
  have hrest : ∑ v ∈ Finset.range G.n, (adjustInitState G k c t).w v =
      ∑ v ∈ Finset.range G.n, initWeight (graphH G k c) k t v := by
    refine Finset.sum_congr rfl fun v hv =>
      adjustInitState_weight_nonroot G k c t (Finset.mem_range.mp hv)
  rw [hrest]
  have hr : (adjustInitState G k c t).w G.n =
      initWeight (graphH G k c) k t G.n + 2 * (1 - 1 / (t : ℚ)) := by
    unfold adjustInitState initWeight
    simp
  rw [hr]
  linarith

/-- **Lemma 5.10** (Section 5.3): setting `w(r) = deg_H(r) / k` before the loop keeps
`w(r) ≥ 0` and maintains total weight `∑_{v ∈ V ∪ {r}} w(v) = 2(n/t + u/k)` throughout the loop. -/
theorem lemma_5_10 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s) :
    0 ≤ s.w G.n ∧
    weightSum s.w (Finset.range (G.n + 1)) = 2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k) := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hroot_inv : (rootActiveDeg G k c s.active : ℚ) / k ≤ s.w G.n := by
    induction hsteps with
    | refl =>
      unfold adjustInitState rootActiveDeg
      dsimp only
      rw [← degree_eq_card_filter (graphH G k c) G.n]
      simp
    | @step m s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨v, hv, i, hi, _, hpar, _, hact', hw'⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      have hv_ne : G.n ≠ v := by omega
      rw [hw']; unfold updateWeight
      simp only [hv_ne, ↓reduceIte]
      by_cases hyr : G.n = parentH G k c i v
      · simp only [hyr, ↓reduceIte]
        have he_meet : (graphH G k c).IsMeeting {G.n} (parentEdgeH G k c i v) := by
          have hj := parentEdgeH_joins hG hc hi1 hik hv
          rw [← hyr] at hj
          exact (Multigraph.isMeeting_of_joins hj).mpr (Or.inl (Finset.mem_singleton_self G.n))
        have he_in : parentEdgeH G k c i v ∈ s₁.active.filter ((graphH G k c).IsMeeting {G.n}) :=
          Finset.mem_filter.mpr ⟨hpar.2, he_meet⟩
        have hpos : 1 ≤ rootActiveDeg G k c s₁.active := Finset.Nonempty.card_pos ⟨_, he_in⟩
        have hdeg' : rootActiveDeg G k c s₂.active = rootActiveDeg G k c s₁.active - 1 := by
          unfold rootActiveDeg
          rw [hact', Finset.filter_erase, Finset.card_erase_of_mem he_in]
        rw [hdeg', Nat.cast_sub hpos, Nat.cast_one, sub_div, ← hyr]
        have hδ_le : min (1 / (k : ℚ)) (- s₁.w v) ≤ 1 / (k : ℚ) := min_le_left _ _
        linarith
      · simp only [hyr, ↓reduceIte]
        have hdeg_le : rootActiveDeg G k c s₂.active ≤ rootActiveDeg G k c s₁.active := by
          unfold rootActiveDeg
          rw [hact']
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        have hdeg_q : (rootActiveDeg G k c s₂.active : ℚ) / k ≤
            (rootActiveDeg G k c s₁.active : ℚ) / k :=
          div_le_div_of_nonneg_right (by exact_mod_cast hdeg_le) (le_of_lt hkpos)
        linarith
  have hinv := adjustInv_steps hG hk hc
    (adjustInv_init hG hk hc t (fun v hv => adjustInitState_weight_nonroot G k c t hv)) hsteps
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hkpos)) hroot_inv, ?_⟩
  rw [hinv.2.2.2.2.2.2, adjustInitState_weightSum hG hk hc t]

end Arboricity.Choose
