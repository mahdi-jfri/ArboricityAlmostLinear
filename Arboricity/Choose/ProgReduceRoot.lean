module

public import Arboricity.Choose.ProgReduceRootComp
public import Arboricity.Choose.ProgReduceInitDeg

/-!
# Per-color and all-color component rooting for forming `H` (Algorithm 1, lines 1–4)

This file implements and verifies the outer two procedures of Algorithm 1 lines 1–4
(Section 5.1):

* `rootOneColor`: scans vertices `s = 0, …, n - 1` in color `ci`; whenever `s` is unvisited
  (`par[ci * n + s] == n + 1`), sets `par[ci * n + s] := n`, increments `degH[s]` and `degH[n]`,
  and calls `rootOneComp` to root the component of `s`. Takes `O(n + deg_{ci})` time.
* `rootAllColors`: runs `rootOneColor` for `ci = 0, …, k - 1`, producing `ProgColorRooting G c k
  par chCnt degH` in `O(m + k n)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Degree upper bounds during rooting -/

private theorem filter_range_length_lt_of_false {N idx : ℕ} (hidx : idx < N) (p : ℕ → Bool)
    (hf : p idx = false) :
    ((List.range N).filter p).length < N := by
  have hcard : ((List.range N).filter p).length =
      ((Finset.range N).filter fun i => p i = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p)]
    congr 1; ext i; simp
  rw [hcard]
  have hsub : ((Finset.range N).filter fun i => p i = true) ⊂ Finset.range N := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset .., fun heq => ?_⟩
    have hmem : idx ∈ (Finset.range N).filter fun i => p i = true := by
      rw [heq]; exact Finset.mem_range.mpr hidx
    simp only [Finset.mem_filter] at hmem
    rw [hf] at hmem; simp at hmem
  simpa using Finset.card_lt_card hsub

private theorem degree_le_m (G : Multigraph) (v : ℕ) : G.degree v ≤ G.m :=
  List.countP_le_length

private theorem sum_filter_range_lt_mul {k n ci s : ℕ} (hci : ci < k) (hs : s < n)
    (p : ℕ → ℕ → Bool) (hf : p ci s = false) :
    ((List.range k).map fun c' => ((List.range n).filter fun v => p c' v).length).sum < k * n := by
  have hle : ∀ c', ((List.range n).filter fun v => p c' v).length ≤ n := fun c' => by
    calc ((List.range n).filter fun v => p c' v).length
        ≤ (List.range n).length := List.length_filter_le ..
      _ = n := List.length_range
  have hlt : ((List.range n).filter fun v => p ci v).length < n :=
    filter_range_length_lt_of_false hs (p ci) hf
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Nat.add_mul, Nat.one_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hci with hlt_ci | rfl
    · have := ih hlt_ci
      have := hle k
      omega
    · have hsum_le : ∀ m, ((List.range m).map fun c' =>
          ((List.range n).filter fun v => p c' v).length).sum ≤ m * n := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Nat.add_mul, Nat.one_mul]
          have := hle m; omega
      have := hsum_le ci; omega

/-! ### `rootOneColor` -/

/-- Root all components of color `ci` in input order of vertices `0, …, n - 1`, updating `par`,
`chCnt`, and `degH`. -/
wram_def rootOneColor (compP : ℕ) (off, tgt, par, chCnt, degH, stk, ci, n) {
  base := ci * n
  for s in 0 .. n {
    if mem[par + (base + s)] == n + 1 {
      mem[par + (base + s)] := n
      mem[degH + s] := mem[degH + s] + 1
      mem[degH + n] := mem[degH + n] + 1
      z := compP(off, tgt, par, chCnt, stk, base, s, n)
      tmp := 0
    }
  }
  return 0
}

/-- Named argument bundle for `rootOneColorSpec`. -/
structure RootColorArgs where
  G : Multigraph
  c : ℕ → ℕ
  k : ℕ
  ci : ℕ
  par : List ℕ
  chCnt : List ℕ
  degH : List ℕ
  stk : List ℕ

/-- Cost of `rootOneColor` on color `ci`. -/
def rootOneColorCost (x : RootColorArgs) : ℕ :=
  (rootVertCredit + 115) * x.G.n +
    rootEdgeCredit * (start (progColorAdj x.G x.c x.k) ((x.ci + 1) * x.G.n) -
      start (progColorAdj x.G x.c x.k) (x.ci * x.G.n)) + 40

/-- Degree invariant maintained by `degH` relative to `par`. -/
def DegHInv (G : Multigraph) (k : ℕ) (par degH : List ℕ) : Prop :=
  degH.length = G.n + 1 ∧
  (∀ v < G.n, degH.getD v 0 = G.degree v +
    ((List.range k).filter fun c' => decide (par.getD (c' * G.n + v) (G.n + 1) = G.n)).length) ∧
  degH.getD G.n 0 =
    ((List.range k).map fun c' =>
      ((List.range G.n).filter fun v => decide (par.getD (c' * G.n + v) (G.n + 1) = G.n)).length).sum

/-- Specification of `rootOneColor` without cost. -/
def rootOneColorSpec (w : ℕ) : Spec RootColorArgs where
  pre := fun x args =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (degA : ℕ) (stkA : ℕ),
      ⌜args = [off, tgt, parA, chA, degA, stkA, x.ci, x.G.n] ∧
        x.G.IsValid ∧ x.ci < x.k ∧ 1 ≤ x.G.n ∧
        x.par.length = x.k * x.G.n ∧ x.chCnt.length = x.k * x.G.n ∧ x.stk.length = x.G.n ∧
        (∀ v < x.G.n, x.par.getD (x.ci * x.G.n + v) (x.G.n + 1) = x.G.n + 1 ∧
          x.chCnt.getD (x.ci * x.G.n + v) 0 = 0) ∧
        DegHInv x.G x.k x.par x.degH ∧
        x.k * x.G.n + 2 < 2 ^ w ∧
        x.G.m + x.k + 2 < 2 ^ w ∧
        2 * x.G.m + 2 < 2 ^ w⌝ *
      Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list parA x.par *
      Assn.list chA x.chCnt *
      Assn.list degA x.degH *
      Assn.list stkA x.stk
  post := fun x args res =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (degA : ℕ) (stkA : ℕ)
      (par' : List ℕ) (chCnt' : List ℕ) (degH' : List ℕ) (stk' : List ℕ),
      ⌜args = [off, tgt, parA, chA, degA, stkA, x.ci, x.G.n] ∧
        res = 0 ∧
        stk'.length = x.G.n ∧
        ColorRootInv x.G x.c x.k x.ci par' chCnt' [] ∧
        (∀ v < x.G.n, par'.getD (x.ci * x.G.n + v) (x.G.n + 1) ≤ x.G.n) ∧
        (∀ c' < x.k, c' ≠ x.ci → ∀ v < x.G.n,
          par'.getD (c' * x.G.n + v) (x.G.n + 1) = x.par.getD (c' * x.G.n + v) (x.G.n + 1) ∧
          chCnt'.getD (c' * x.G.n + v) 0 = x.chCnt.getD (c' * x.G.n + v) 0) ∧
        DegHInv x.G x.k par' degH'⌝ *
      Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list parA par' *
      Assn.list chA chCnt' *
      Assn.list degA degH' *
      Assn.list stkA stk'

private def colorForFact (x : RootColorArgs) (s : ℕ)
    (par' chCnt' degH' stk' : List ℕ) : Prop :=
  s ≤ x.G.n ∧ stk'.length = x.G.n ∧
  ColorRootInv x.G x.c x.k x.ci par' chCnt' [] ∧
  (∀ v < s, par'.getD (x.ci * x.G.n + v) (x.G.n + 1) ≤ x.G.n) ∧
  (∀ c' < x.k, c' ≠ x.ci → ∀ v < x.G.n,
    par'.getD (c' * x.G.n + v) (x.G.n + 1) = x.par.getD (c' * x.G.n + v) (x.G.n + 1) ∧
    chCnt'.getD (c' * x.G.n + v) 0 = x.chCnt.getD (c' * x.G.n + v) 0) ∧
  DegHInv x.G x.k par' degH'

private theorem degHInv_of_root_iff {G : Multigraph} {k : ℕ} {par par' degH : List ℕ}
    (h : DegHInv G k par degH)
    (hiff : ∀ c' < k, ∀ v < G.n,
      (par'.getD (c' * G.n + v) (G.n + 1) = G.n) ↔ (par.getD (c' * G.n + v) (G.n + 1) = G.n)) :
    DegHInv G k par' degH := by
  refine ⟨h.1, fun v hv => ?_, ?_⟩
  · rw [h.2.1 v hv]
    congr 2
    apply List.filter_congr
    intro c' hc'
    simp only [List.mem_range] at hc'
    simp only [hiff c' hc' v hv]
  · rw [h.2.2]
    congr 1
    apply List.map_congr_left
    intro c' hc'
    simp only [List.mem_range] at hc'
    congr 1
    apply List.filter_congr
    intro v hv
    simp only [List.mem_range] at hv
    simp only [hiff c' hc' v hv]

theorem rootOneColor_meets {w : ℕ} {p : Program} {f compP : ℕ}
    (hproc : p.procs[f]? = some (rootOneColor compP))
    (hcomp : Meets w p compP (rootOneCompSpec w)) :
    Meets w p f ((rootOneColorSpec w).withCost fun x _ => rootOneColorCost x) := by
  sep_enter x with hG hci hn1 hpar_len hch_len hstk_len hinit hdeg0 hkn hmk hm
  have hcin_le : x.ci * x.G.n + x.G.n ≤ x.k * x.G.n := by
    have : x.ci * x.G.n + x.G.n = (x.ci + 1) * x.G.n := by rw [Nat.add_mul, Nat.one_mul]
    rw [this]; exact Nat.mul_le_mul_right x.G.n (by omega)
  have hn_lt_w : x.G.n + 2 < 2 ^ w := by
    have : x.G.n ≤ x.k * x.G.n := Nat.le_mul_of_pos_left x.G.n (by omega)
    omega
  have hinit_inv : ColorRootInv x.G x.c x.k x.ci x.par x.chCnt [] :=
    colorRootInv_init hpar_len hch_len (fun v hv => (hinit v hv).1) (fun v hv => (hinit v hv).2)
  have hinit_pot := init_potential (G := x.G) (c := x.c) (k := x.k) (ci := x.ci)
    (fun v hv => (hinit v hv).1)
  sep_step
  sep_for
    (fun s (st : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      ⟨[off, tgt, parA, chA, degA, stkA, x.ci, x.G.n, x.ci * x.G.n, s, st.2.2.2.2.1, st.2.2.2.2.2],
       colorForFact x s st.1 st.2.1 st.2.2.1 st.2.2.2.1,
       (rootVertCredit * remVerts x.G.n st.1 x.ci [] +
        rootEdgeCredit * remDeg x.G x.c x.k x.ci st.1 [] +
        105 * (x.G.n - s : ℤ) + 15 : ℤ),
       [Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)),
        Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)),
        Assn.list parA st.1,
        Assn.list chA st.2.1,
        Assn.list degA st.2.2.1,
        Assn.list stkA st.2.2.2.1]⟩)
    with ⟨par₁, ch₁, deg₁, stk₁, z₀, tmp₀⟩
  · rcases hinv with ⟨hs_le, hstk₁_len, hcinv, hprev, hother, hdeg₁⟩
    have hs : s < x.G.n := hhi
    have hpar₁_len : par₁.length = x.k * x.G.n := hcinv.par_len
    have hch₁_len : ch₁.length = x.k * x.G.n := hcinv.chCnt_len
    have hdeg₁_len : deg₁.length = x.G.n + 1 := hdeg₁.1
    have hslot_s : x.ci * x.G.n + s < x.k * x.G.n := by omega
    sep_step
    · -- unvisited root `s`
      have hunvis : par₁.getD (x.ci * x.G.n + s) (x.G.n + 1) = x.G.n + 1 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcond
      have hdeg_s_lt : deg₁[s]'(by omega) + 1 < 2 ^ w := by
        rw [← List.getD_eq_getElem _ 0, hdeg₁.2.1 s hs]
        have h1 : x.G.degree s ≤ x.G.m := degree_le_m x.G s
        have h2 : ((List.range x.k).filter fun c' =>
            decide (par₁.getD (c' * x.G.n + s) (x.G.n + 1) = x.G.n)).length < x.k :=
          filter_range_length_lt_of_false hci _ (by rw [hunvis]; simp)
        omega
      have hdeg_n_lt : deg₁[x.G.n]'(by omega) + 1 < 2 ^ w := by
        rw [← List.getD_eq_getElem _ 0, hdeg₁.2.2]
        have hlt := sum_filter_range_lt_mul hci hs
          (fun c' v => decide (par₁.getD (c' * x.G.n + v) (x.G.n + 1) = x.G.n))
          (by rw [hunvis]; simp)
        omega
      set par₂ := par₁.set (x.ci * x.G.n + s) x.G.n
      set deg₂ := (deg₁.set s (deg₁[s]'(by omega) + 1)).set x.G.n
        ((deg₁.set s (deg₁[s]'(by omega) + 1))[x.G.n]'(by simp [hdeg₁_len]) + 1)
      have hdeg2_inv : DegHInv x.G x.k par₂ deg₂ := by
        have hupd := degH_update_root hpar₁_len hdeg₁_len hci hs hunvis hdeg₁.2.1 hdeg₁.2.2
        have heq_s : deg₁[s]'(by omega) = deg₁.getD s 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
        have heq_n : (deg₁.set s (deg₁.getD s 0 + 1))[x.G.n]'(by simp [hdeg₁_len]) =
            (deg₁.set s (deg₁.getD s 0 + 1)).getD x.G.n 0 :=
          (List.getD_eq_getElem _ 0 (by simp [hdeg₁_len])).symm
        have hdeg2_eq : deg₂ = (deg₁.set s (deg₁.getD s 0 + 1)).set x.G.n
            ((deg₁.set s (deg₁.getD s 0 + 1)).getD x.G.n 0 + 1) := by
          dsimp only [deg₂]; rw [heq_s, heq_n]
        rw [hdeg2_eq]
        exact ⟨by simp [hdeg₁_len], hupd.1, hupd.2⟩
      have hcinv2 : ColorRootInv x.G x.c x.k x.ci par₂ ch₁ [s] :=
        colorRootInv_root_start hG hci hs hcinv hunvis hprev
      have hpot2 := mark_push_potential (c := x.c) hpar₁_len hci hs (le_refl x.G.n) hunvis (S := [])
      simp only [List.nil_append] at hpot2
      have hdeg_n_after_s : (deg₁.set s (deg₁[s]'(by omega) + 1))[x.G.n]'(by simp [hdeg₁_len]) + 1 < 2 ^ w := by
        rw [List.getElem_set_ne (by omega)]; exact hdeg_n_lt
      sep_step; sep_step; sep_step
      have hpot_comp :
          remVerts x.G.n par₂ x.ci [s] = remVerts x.G.n par₁ x.ci [] ∧
          remDeg x.G x.c x.k x.ci par₂ [s] = remDeg x.G x.c x.k x.ci par₁ [] :=
        ⟨hpot2.2.1, hpot2.2.2⟩
      sep_step from (⟨x.G, x.c, x.k, x.ci, s, par₂, ch₁, stk₁⟩ : RootCompArgs)
        with hstk3_len hcinv3 hext3
      have hprev3 : ∀ v < s + 1, par'.getD (x.ci * x.G.n + v) (x.G.n + 1) ≤ x.G.n := by
        intro v hv
        apply hext3.vis_mono v (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · dsimp only [par₂]
          have hslot_v : x.ci * x.G.n + v < par₁.length := by omega
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot_v),
            List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (x.G.n + 1) hslot_v]
          exact hprev v hlt
        · dsimp only [par₂]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
      have hother3 : ∀ c' < x.k, c' ≠ x.ci → ∀ v < x.G.n,
          par'.getD (c' * x.G.n + v) (x.G.n + 1) = x.par.getD (c' * x.G.n + v) (x.G.n + 1) ∧
          chCnt'.getD (c' * x.G.n + v) 0 = x.chCnt.getD (c' * x.G.n + v) 0 := by
        intro c' hc' hne v hv
        have h1 := hext3.other_colors c' hc' hne v hv
        have h2 := hother c' hc' hne v hv
        have hpar2_c' : par₂.getD (c' * x.G.n + v) (x.G.n + 1) =
            par₁.getD (c' * x.G.n + v) (x.G.n + 1) :=
          getD_set_other_color hpar₁_len hc' hs hv hne
        exact ⟨h1.1.trans (hpar2_c'.trans h2.1), h1.2.trans h2.2⟩
      have hdeg3_inv : DegHInv x.G x.k par' deg₂ :=
        degHInv_of_root_iff hdeg2_inv hext3.root_iff
      have hfact3 : colorForFact x (s + 1) par' chCnt' deg₂ stk' :=
        ⟨by omega, hstk3_len, hcinv3, hprev3, hother3, hdeg3_inv⟩
      sep_step
      rw [hpot_comp.1, hpot_comp.2]; unfold rootVertCredit rootEdgeCredit; omega
    · -- already visited
      have hvis_s : par₁.getD (x.ci * x.G.n + s) (x.G.n + 1) ≤ x.G.n := by
        have hle := hcinv.par_vals s hs
        rw [List.getD_eq_getElem _ _ (by omega)] at hle ⊢
        omega
      have hprev_next : ∀ v < s + 1, par₁.getD (x.ci * x.G.n + v) (x.G.n + 1) ≤ x.G.n := by
        intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact hprev v hlt
        · exact hvis_s
      have hfact_next : colorForFact x (s + 1) par₁ ch₁ deg₁ stk₁ :=
        ⟨by omega, hstk₁_len, hcinv, hprev_next, hother, hdeg₁⟩
      sep_run
      unfold rootVertCredit rootEdgeCredit; omega
  · rcases hinv with ⟨_, hstk₁_len, hcinv, hprev, hother, hdeg₁⟩
    sep_step
  · unfold rootOneColorCost rootVertCredit rootEdgeCredit
    omega

/-! ### `rootAllColors` -/

/-- Root all `k` colors in order `ci = 0, …, k - 1`, producing `ProgColorRooting G c k par chCnt degH`. -/
wram_def rootAllColors (oneColorP : ℕ) (off, tgt, par, chCnt, degH, stk, k, n) {
  for ci in 0 .. k {
    z := oneColorP(off, tgt, par, chCnt, degH, stk, ci, n)
    tmp := 0
  }
  return 0
}

/-- Named argument bundle for `rootAllColorsSpec`. -/
structure RootAllArgs where
  G : Multigraph
  c : ℕ → ℕ
  k : ℕ

/-- Cost of `rootAllColors`. -/
def rootAllColorsCost (x : RootAllArgs) : ℕ :=
  ((rootVertCredit + 115) * x.G.n + 80) * x.k + rootEdgeCredit * (2 * x.G.m) + 40

/-- Specification of `rootAllColors` without cost. -/
def rootAllColorsSpec (w : ℕ) : Spec RootAllArgs where
  pre := fun x args =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (degA : ℕ) (stkA : ℕ),
      ⌜args = [off, tgt, parA, chA, degA, stkA, x.k, x.G.n] ∧
        x.G.IsValid ∧ 1 ≤ x.k ∧ 1 ≤ x.G.n ∧
        x.G.IsPartialColoring x.k x.c ∧
        x.k * x.G.n + 2 < 2 ^ w ∧
        x.G.m + x.k + 2 < 2 ^ w ∧
        2 * x.G.m + 2 < 2 ^ w⌝ *
      Assn.adj off tgt (x.k * x.G.n) (progColorAdj x.G x.c x.k) *
      Assn.list parA (List.replicate (x.k * x.G.n) (x.G.n + 1)) *
      Assn.free chA (x.k * x.G.n) *
      Assn.list degA (progDegPrefix x.G x.G.m) *
      Assn.free stkA x.G.n
  post := fun x args res =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (degA : ℕ) (stkA : ℕ)
      (par : List ℕ) (chCnt : List ℕ) (degH : List ℕ),
      ⌜args = [off, tgt, parA, chA, degA, stkA, x.k, x.G.n] ∧
        res = 0 ∧
        ProgColorRooting x.G x.c x.k par chCnt degH⌝ *
      Assn.adj off tgt (x.k * x.G.n) (progColorAdj x.G x.c x.k) *
      Assn.list parA par *
      Assn.list chA chCnt *
      Assn.list degA degH

private def allColorsFact (x : RootAllArgs) (ci : ℕ)
    (par chCnt degH stk : List ℕ) : Prop :=
  ci ≤ x.k ∧ par.length = x.k * x.G.n ∧ chCnt.length = x.k * x.G.n ∧ stk.length = x.G.n ∧
  (∀ c' < ci, ColorRootInv x.G x.c x.k c' par chCnt [] ∧
    ∀ v < x.G.n, par.getD (c' * x.G.n + v) (x.G.n + 1) ≤ x.G.n) ∧
  (∀ c', ci ≤ c' → c' < x.k → ∀ v < x.G.n,
    par.getD (c' * x.G.n + v) (x.G.n + 1) = x.G.n + 1 ∧ chCnt.getD (c' * x.G.n + v) 0 = 0) ∧
  DegHInv x.G x.k par degH

private theorem colorRootInv_of_eq_on_color {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k c' : ℕ} (hc' : c' < k) {par chCnt par' chCnt' : List ℕ}
    (hinv : ColorRootInv G c k c' par chCnt [])
    (hpar_len : par'.length = k * G.n) (hch_len : chCnt'.length = k * G.n)
    (heq : ∀ v < G.n,
      par'.getD (c' * G.n + v) (G.n + 1) = par.getD (c' * G.n + v) (G.n + 1) ∧
      chCnt'.getD (c' * G.n + v) 0 = chCnt.getD (c' * G.n + v) 0) :
    ColorRootInv G c k c' par' chCnt' [] := by
  have hreach_eq : ∀ d v, ProgParReachesRoot G.n par c' d v →
      ProgParReachesRoot G.n par' c' d v := by
    intro d
    induction d with
    | zero => intro v h; exact h
    | succ d ih =>
      intro v h
      rcases h with rfl | ⟨hv, hrest⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hv, (heq v hv).1.symm ▸ ih _ hrest⟩
  refine
    { par_len := hpar_len
      chCnt_len := hch_len
      par_vals := fun v hv => (heq v hv).1.symm ▸ hinv.par_vals v hv
      par_ne := fun v hv => (heq v hv).1.symm ▸ hinv.par_ne v hv
      par_edge := fun v hv hlt => by
        rw [(heq v hv).1] at hlt ⊢; exact hinv.par_edge v hv hlt
      par_reaches := fun v hv hle => by
        rw [(heq v hv).1] at hle
        obtain ⟨d, hd⟩ := hinv.par_reaches v hv hle
        exact ⟨d, hreach_eq d v hd⟩
      stack_nodup := List.nodup_nil
      stack_visited := fun _ h => by simp at h
      closed := fun u hu hle hnotS w hw => by
        rw [(heq u hu).1] at hle
        have hw_lt : w < G.n := (mem_progColorAdj_lt hG c hc' hu hw).1
        rw [(heq w hw_lt).1]
        exact hinv.closed u hu hle hnotS w hw
      root_min := fun v hv hroot => by
        rw [(heq v hv).1] at hroot; exact hinv.root_min v hv hroot
      chCnt_eq := fun u hu => by
        rw [(heq u hu).2, hinv.chCnt_eq u hu]
        congr 1
        apply List.filter_congr
        intro v hv
        simp only [List.mem_range] at hv
        rw [(heq v hv).1] }

theorem rootAllColors_meets {w : ℕ} {p : Program} {f oneColorP : ℕ}
    (hproc : p.procs[f]? = some (rootAllColors oneColorP))
    (hone : Meets w p oneColorP ((rootOneColorSpec w).withCost fun x _ => rootOneColorCost x)) :
    Meets w p f ((rootAllColorsSpec w).withCost fun x _ => rootAllColorsCost x) := by
  sep_enter x with hG hk hn1 hpart hkn hmk hm
  sep_apply (adj_eq off tgt (x.k * x.G.n) (progColorAdj x.G x.c x.k)).symm
  have hfree_ch : Assn.free chA (x.k * x.G.n) = Assn.list chA (List.replicate (x.k * x.G.n) 0) := rfl
  have hfree_stk : Assn.free stkA x.G.n = Assn.list stkA (List.replicate x.G.n 0) := rfl
  sep_apply hfree_ch
  sep_apply hfree_stk
  have hstart_2m : start (progColorAdj x.G x.c x.k) (x.k * x.G.n) ≤ 2 * x.G.m :=
    start_progColorAdj_le hG x.c x.k
  have hdeg0 : DegHInv x.G x.k (List.replicate (x.k * x.G.n) (x.G.n + 1)) (progDegPrefix x.G x.G.m) := by
    refine ⟨progDegPrefix_length x.G x.G.m, fun v hv => ?_, ?_⟩
    · rw [progDegPrefix_full_getD hv]
      have hfilt : ((List.range x.k).filter fun c' =>
          decide ((List.replicate (x.k * x.G.n) (x.G.n + 1)).getD (c' * x.G.n + v) (x.G.n + 1) = x.G.n)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c' hc'
        simp only [List.mem_range] at hc'
        have hslot : c' * x.G.n + v < x.k * x.G.n := by
          have : c' * x.G.n + v < (c' + 1) * x.G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right x.G.n (by omega))
        rw [List.getD_eq_getElem _ _ (by simp [hslot]), List.getElem_replicate]
        simp
      omega
    · rw [progDegPrefix_full_root hG]
      symm
      rw [List.sum_eq_zero_iff]
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨c', hc', rfl⟩ := ha
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v hv
      simp only [List.mem_range] at hv
      have hslot : c' * x.G.n + v < x.k * x.G.n := by
        have : c' * x.G.n + v < (c' + 1) * x.G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right x.G.n (by omega))
      rw [List.getD_eq_getElem _ _ (by simp [hslot]), List.getElem_replicate]
      simp
  sep_for
    (fun ci (st : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      ⟨[off, tgt, parA, chA, degA, stkA, x.k, x.G.n, ci, st.2.2.2.2.1, st.2.2.2.2.2],
       allColorsFact x ci st.1 st.2.1 st.2.2.1 st.2.2.2.1,
       (((rootVertCredit + 115) * x.G.n + 65 : ℕ) * (x.k - ci : ℤ) +
        rootEdgeCredit * (start (progColorAdj x.G x.c x.k) (x.k * x.G.n) -
          start (progColorAdj x.G x.c x.k) (ci * x.G.n) : ℤ) + 15),
       [Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)),
        Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)),
        Assn.list parA st.1,
        Assn.list chA st.2.1,
        Assn.list degA st.2.2.1,
        Assn.list stkA st.2.2.2.1]⟩)
    with ⟨par₁, ch₁, deg₁, stk₁, z₀, tmp₀⟩
  · rcases hinv with ⟨hci_le, hpar₁_len, hch₁_len, hstk₁_len, hdone_prev, hinit_rem, hdeg₁⟩
    have hci : ci < x.k := hhi
    have hinit_ci := hinit_rem ci (le_refl ci) hci
    have hmono1 : start (progColorAdj x.G x.c x.k) (ci * x.G.n) ≤
        start (progColorAdj x.G x.c x.k) ((ci + 1) * x.G.n) :=
      start_mono _ (Nat.mul_le_mul_right x.G.n (by omega))
    have hmono2 : start (progColorAdj x.G x.c x.k) ((ci + 1) * x.G.n) ≤
        start (progColorAdj x.G x.c x.k) (x.k * x.G.n) :=
      start_mono _ (Nat.mul_le_mul_right x.G.n (by omega))
    sep_step from (⟨x.G, x.c, x.k, ci, par₁, ch₁, deg₁, stk₁⟩ : RootColorArgs)
      with hstk2_len hcinv2 hall_ci hother2 hdeg2
    have hfact2 : allColorsFact x (ci + 1) par' chCnt' degH' stk' := by
      refine ⟨by omega, hcinv2.par_len, hcinv2.chCnt_len, hstk2_len, ?_, ?_, hdeg2⟩
      · intro c' hc'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
        · have heq_c' := hother2 c' (by omega) (by omega)
          exact ⟨colorRootInv_of_eq_on_color hG (by omega) (hdone_prev c' hlt).1
            hcinv2.par_len hcinv2.chCnt_len heq_c',
            fun v hv => (heq_c' v hv).1.symm ▸ (hdone_prev c' hlt).2 v hv⟩
        · exact ⟨hcinv2, hall_ci⟩
      · intro c' hge hlt v hv
        have heq_c' := hother2 c' hlt (by omega) v hv
        rw [heq_c'.1, heq_c'.2]
        exact hinit_rem c' (by omega) hlt v hv
    sep_step
    unfold rootOneColorCost rootVertCredit rootEdgeCredit
    dsimp only
    have hmul_sub : (((85 + 115) * x.G.n + 65 : ℕ) : ℤ) * ((x.k : ℤ) - (ci : ℤ)) =
        (((85 + 115) * x.G.n + 65 : ℕ) : ℤ) * ((x.k : ℤ) - ((ci + 1 : ℕ) : ℤ)) +
        (((85 + 115) * x.G.n + 65 : ℕ) : ℤ) := by push_cast; ring
    have hsub_deg : ((start (progColorAdj x.G x.c x.k) ((ci + 1) * x.G.n) -
        start (progColorAdj x.G x.c x.k) (ci * x.G.n) : ℕ) : ℤ) =
        ((start (progColorAdj x.G x.c x.k) ((ci + 1) * x.G.n) : ℤ) -
          (start (progColorAdj x.G x.c x.k) (ci * x.G.n) : ℤ)) := by omega
    have hsplit_cost : (((85 + 115) * x.G.n + 80 *
        (start (progColorAdj x.G x.c x.k) ((ci + 1) * x.G.n) -
          start (progColorAdj x.G x.c x.k) (ci * x.G.n)) + 40 : ℕ) : ℤ) =
        (((85 + 115) * x.G.n : ℕ) : ℤ) +
        80 * ((start (progColorAdj x.G x.c x.k) ((ci + 1) * x.G.n) : ℤ) -
          (start (progColorAdj x.G x.c x.k) (ci * x.G.n) : ℤ)) + 40 := by
      push_cast [hsub_deg]; ring
    rw [hsplit_cost]
    have h65 : (((85 + 115) * x.G.n + 65 : ℕ) : ℤ) = (((85 + 115) * x.G.n : ℕ) : ℤ) + 65 := by
      push_cast; ring
    have h80 : ((80 : ℕ) : ℤ) = 80 := rfl
    rw [h80]
    linarith only [hmul_sub, h65]
  · rcases hinv with ⟨_, hpar₁_len, hch₁_len, _, hdone_all, _, hdeg₁⟩
    have hroot : ProgColorRooting x.G x.c x.k par₁ ch₁ deg₁ :=
      progColorRooting_of_all_colors hG hpart hpar₁_len hch₁_len hdeg₁.1 hdone_all hdeg₁.2.1 hdeg₁.2.2
    sep_apply adj_eq off tgt (x.k * x.G.n) (progColorAdj x.G x.c x.k)
    sep_step
  · unfold rootAllColorsCost rootVertCredit rootEdgeCredit
    simp only [Nat.zero_mul, start_zero, Nat.sub_zero, Nat.cast_zero, sub_zero]
    have hmul : (((85 + 115) * x.G.n + 80) * x.k : ℕ) =
        ((85 + 115) * x.G.n + 65) * x.k + 15 * x.k := by ring
    omega

/-! ### Module -/

/-- Module containing the four component-rooting procedures of Algorithm 1 lines 1–4. -/
def reduceRootMod : Module String :=
  ⟨[("rootScanNeigh", fun _ => rootScanNeigh),
    ("rootOneComp", fun idx => rootOneComp (idx "rootScanNeigh")),
    ("rootOneColor", fun idx => rootOneColor (idx "rootOneComp")),
    ("rootAllColors", fun idx => rootAllColors (idx "rootOneColor"))]⟩

theorem reduceRootMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : reduceRootMod.Placed p idx) :
    Meets w p (idx "rootAllColors")
      ((rootAllColorsSpec w).withCost fun x _ => rootAllColorsCost x) := by
  have hscanP := hm.get (n := "rootScanNeigh") (b := fun _ => rootScanNeigh) (by simp [reduceRootMod])
  have hcompP := hm.get (n := "rootOneComp") (b := fun idx => rootOneComp (idx "rootScanNeigh"))
    (by simp [reduceRootMod])
  have honeP := hm.get (n := "rootOneColor") (b := fun idx => rootOneColor (idx "rootOneComp"))
    (by simp [reduceRootMod])
  have hallP := hm.get (n := "rootAllColors") (b := fun idx => rootAllColors (idx "rootOneColor"))
    (by simp [reduceRootMod])
  have hscan := rootScanNeigh_meets (w := w) hscanP
  have hcomp := rootOneComp_meets hcompP hscan
  have hone := rootOneColor_meets honeP hcomp
  exact rootAllColors_meets hallP hone

end Arboricity.Choose
