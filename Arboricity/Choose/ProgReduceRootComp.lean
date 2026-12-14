module

public import Arboricity.Choose.ProgReduceRootInv

/-!
# Neighbor scan and component DFS procedures for forming `H`

This file implements and verifies the inner two procedures of Algorithm 1 lines 1–4
(Section 5.1):

* `rootScanNeigh`: scans the color-`ci` neighbors of a popped vertex `u` in the per-color
  adjacency arrays, assigns `par[ci * n + w] := u` for each unvisited neighbor `w`, increments
  `chCnt[ci * n + u]`, and pushes `w` onto the DFS stack `stk`. Runs in `O(deg_{ci}(u) + 1)` time.
* `rootOneComp`: roots the entire connected component of a component root `s` in color `ci` by
  pushing `s` onto `stk` and repeatedly popping `u` and calling `rootScanNeigh`, returning the
  unused potential `$ (rootVertCredit * remVerts' + rootEdgeCredit * remDeg')` to its caller.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Preservation predicate for non-root updates within color `ci` -/

/-- `ParChExt G k ci par chCnt par' chCnt'` records that `(par', chCnt')` was obtained from
`(par, chCnt)` by visiting additional vertices in color `ci` with non-root parents `< G.n`,
leaving all other colors and all root indicators `par[c' * G.n + v] = G.n` unchanged. -/
structure ParChExt (G : Multigraph) (k ci : ℕ)
    (par chCnt par' chCnt' : List ℕ) : Prop where
  other_colors : ∀ c' < k, c' ≠ ci → ∀ x < G.n,
    par'.getD (c' * G.n + x) (G.n + 1) = par.getD (c' * G.n + x) (G.n + 1) ∧
    chCnt'.getD (c' * G.n + x) 0 = chCnt.getD (c' * G.n + x) 0
  root_iff : ∀ c' < k, ∀ x < G.n,
    (par'.getD (c' * G.n + x) (G.n + 1) = G.n) ↔ (par.getD (c' * G.n + x) (G.n + 1) = G.n)
  vis_mono : ∀ x < G.n,
    par.getD (ci * G.n + x) (G.n + 1) ≤ G.n → par'.getD (ci * G.n + x) (G.n + 1) ≤ G.n

theorem parChExt_refl (G : Multigraph) (k ci : ℕ) (par chCnt : List ℕ) :
    ParChExt G k ci par chCnt par chCnt :=
  ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => Iff.rfl, fun _ _ h => h⟩

theorem parChExt_trans {G : Multigraph} {k ci : ℕ} {p₁ c₁ p₂ c₂ p₃ c₃ : List ℕ}
    (h1 : ParChExt G k ci p₁ c₁ p₂ c₂) (h2 : ParChExt G k ci p₂ c₂ p₃ c₃) :
    ParChExt G k ci p₁ c₁ p₃ c₃ :=
  ⟨fun c' hc' hne x hx =>
      ⟨(h2.other_colors c' hc' hne x hx).1.trans (h1.other_colors c' hc' hne x hx).1,
       (h2.other_colors c' hc' hne x hx).2.trans (h1.other_colors c' hc' hne x hx).2⟩,
   fun c' hc' x hx => (h2.root_iff c' hc' x hx).trans (h1.root_iff c' hc' x hx),
   fun x hx hvis => h2.vis_mono x hx (h1.vis_mono x hx hvis)⟩

theorem parChExt_step {G : Multigraph} {k ci w u : ℕ} {par chCnt : List ℕ}
    (hpar_len : par.length = k * G.n) (hch_len : chCnt.length = k * G.n)
    (hci : ci < k) (hw : w < G.n) (hu : u < G.n)
    (hunvis : par.getD (ci * G.n + w) (G.n + 1) = G.n + 1) :
    ParChExt G k ci par chCnt
      (par.set (ci * G.n + w) u)
      (chCnt.set (ci * G.n + u) (chCnt.getD (ci * G.n + u) 0 + 1)) := by
  refine
    { other_colors := fun c' hc' hne x hx =>
        ⟨getD_set_other_color hpar_len hc' hw hx hne,
         getD_set_other_color hch_len hc' hu hx hne⟩
      root_iff := par_eq_root_iff_set_lt hpar_len hu hunvis
      vis_mono := fun x hx hvis => by
        have hslot : ci * G.n + x < par.length := by
          rw [hpar_len]
          have : ci * G.n + x < (ci + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right G.n (by omega))
        by_cases hxw : x = w
        · subst hxw
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot),
            List.getElem_set_self]; omega
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot),
            List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (G.n + 1) hslot]
          exact hvis }

/-! ### Stack helper lemmas -/

private theorem take_set_succ {stk : List ℕ} {sp v : ℕ} (hsp : sp < stk.length) :
    (stk.set sp v).take (sp + 1) = stk.take sp ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    have hi : i < sp + 1 := by simp at hi₂; omega
    rw [List.getElem_take]
    by_cases hisp : i = sp
    · subst hisp
      rw [List.getElem_set_self, List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_set_ne (Ne.symm hisp), List.getElem_append_left (by simp; omega),
        List.getElem_take]

private theorem take_split_last {stk : List ℕ} {sp : ℕ} (hpos : 0 < sp) (hle : sp ≤ stk.length) :
    stk.take sp = stk.take (sp - 1) ++ [stk[sp - 1]'(by omega)] := by
  have h : sp = (sp - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp

private theorem chCnt_lt_n_of_unvisited {G : Multigraph} {c : ℕ → ℕ} {k ci u r w : ℕ}
    {par chCnt S} (hinv : ColorRootScanInv G c k ci u r par chCnt S)
    (hw : w < G.n) (hunvis : par.getD (ci * G.n + w) (G.n + 1) = G.n + 1) :
    chCnt.getD (ci * G.n + u) 0 < G.n := by
  rw [hinv.chCnt_eq u hinv.u_lt]
  have hcard : ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = u)).length =
      ((Finset.range G.n).filter fun v => par.getD (ci * G.n + v) (G.n + 1) = u).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext v; simp
  rw [hcard]
  have hsub : ((Finset.range G.n).filter fun v => par.getD (ci * G.n + v) (G.n + 1) = u) ⊂
      Finset.range G.n := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset .., fun heq => ?_⟩
    have hw_mem : w ∈ (Finset.range G.n).filter fun v => par.getD (ci * G.n + v) (G.n + 1) = u := by
      rw [heq]; exact Finset.mem_range.mpr hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw_mem
    have := hinv.u_lt
    omega
  have := Finset.card_lt_card hsub
  simpa using this

/-! ### `rootScanNeigh` -/

/-- Scan the color-`ci` neighbors of `u`, marking unvisited neighbors with parent `u`,
incrementing `chCnt[base + u]`, and pushing them onto `stk`. Returns the updated stack pointer. -/
wram_def rootScanNeigh (off, tgt, par, chCnt, stk, base, u, sp, n) {
  lo := mem[off + (base + u)]
  hi := mem[off + (base + u + 1)]
  deg := hi - lo
  for r in 0 .. deg {
    v := mem[tgt + (lo + r)]
    if mem[par + (base + v)] == n + 1 {
      mem[par + (base + v)] := u
      mem[chCnt + (base + u)] := mem[chCnt + (base + u)] + 1
      mem[stk + sp] := v
      sp := sp + 1
    }
  }
  return sp
}

/-- Named argument bundle for `rootScanNeighSpec`. -/
structure RootScanArgs where
  G : Multigraph
  c : ℕ → ℕ
  k : ℕ
  ci : ℕ
  u : ℕ
  par : List ℕ
  chCnt : List ℕ
  stk : List ℕ
  sp : ℕ

/-- Per-edge credit cost of `rootScanNeigh`. -/
def rootEdgeCredit : ℕ := 80

/-- Cost of `rootScanNeigh` on vertex `u` in color `ci`. -/
def rootScanNeighCost (x : RootScanArgs) : ℕ :=
  rootEdgeCredit * (progColorAdj x.G x.c x.k (x.ci * x.G.n + x.u)).length + 50

/-- Specification of `rootScanNeigh` without cost. -/
def rootScanNeighSpec (w : ℕ) : Spec RootScanArgs where
  pre := fun x args =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (stkA : ℕ),
      ⌜args = [off, tgt, parA, chA, stkA, x.ci * x.G.n, x.u, x.sp, x.G.n] ∧
        x.G.IsValid ∧ x.ci < x.k ∧
        x.stk.length = x.G.n ∧ x.sp ≤ x.G.n ∧
        ColorRootScanInv x.G x.c x.k x.ci x.u 0 x.par x.chCnt (x.stk.take x.sp) ∧
        x.k * x.G.n + 2 < 2 ^ w ∧
        x.G.n + 2 < 2 ^ w ∧
        2 * x.G.m + 2 < 2 ^ w⌝ *
      Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list parA x.par *
      Assn.list chA x.chCnt *
      Assn.list stkA x.stk
  post := fun x args res =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (stkA : ℕ)
      (par' : List ℕ) (chCnt' : List ℕ) (stk' : List ℕ) (sp' : ℕ),
      ⌜args = [off, tgt, parA, chA, stkA, x.ci * x.G.n, x.u, x.sp, x.G.n] ∧
        res = sp' ∧
        stk'.length = x.G.n ∧ sp' ≤ x.G.n ∧
        ColorRootInv x.G x.c x.k x.ci par' chCnt' (stk'.take sp') ∧
        ParChExt x.G x.k x.ci x.par x.chCnt par' chCnt' ∧
        remVerts x.G.n par' x.ci (stk'.take sp') =
          remVerts x.G.n x.par x.ci (x.stk.take x.sp) ∧
        remDeg x.G x.c x.k x.ci par' (stk'.take sp') =
          remDeg x.G x.c x.k x.ci x.par (x.stk.take x.sp)⌝ *
      Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list parA par' *
      Assn.list chA chCnt' *
      Assn.list stkA stk'

private def scanLoopFact (x : RootScanArgs) (r sp' : ℕ) (par' chCnt' stk' : List ℕ) : Prop :=
  r ≤ (progColorAdj x.G x.c x.k (x.ci * x.G.n + x.u)).length ∧
  stk'.length = x.G.n ∧ sp' ≤ x.G.n ∧
  ColorRootScanInv x.G x.c x.k x.ci x.u r par' chCnt' (stk'.take sp') ∧
  ParChExt x.G x.k x.ci x.par x.chCnt par' chCnt' ∧
  remVerts x.G.n par' x.ci (stk'.take sp') = remVerts x.G.n x.par x.ci (x.stk.take x.sp) ∧
  remDeg x.G x.c x.k x.ci par' (stk'.take sp') = remDeg x.G x.c x.k x.ci x.par (x.stk.take x.sp)

theorem rootScanNeigh_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rootScanNeigh) :
    Meets w p f ((rootScanNeighSpec w).withCost fun x _ => rootScanNeighCost x) := by
  sep_enter x with hG hci hstk_len hsp_le hinv0 hkn hn hm
  set adj := progColorAdj x.G x.c x.k
  have hu_lt : x.u < x.G.n := hinv0.u_lt
  have hslot_u : x.ci * x.G.n + x.u < x.k * x.G.n := by
    have : x.ci * x.G.n + x.u < (x.ci + 1) * x.G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right x.G.n (by omega))
  have hoff_len : (offsets (x.k * x.G.n) adj).length = x.k * x.G.n + 1 := length_offsets _ _
  have htgt_len : (targets (x.k * x.G.n) adj).length = start adj (x.k * x.G.n) := length_targets _ _
  have hlo_eq : (offsets (x.k * x.G.n) adj)[x.ci * x.G.n + x.u]'(by omega) =
      start adj (x.ci * x.G.n + x.u) := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by omega)]
  have hhi_eq : (offsets (x.k * x.G.n) adj)[x.ci * x.G.n + x.u + 1]'(by omega) =
      start adj (x.ci * x.G.n + x.u) + (adj (x.ci * x.G.n + x.u)).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by omega), start_succ]
  have hstart_le : start adj (x.ci * x.G.n + x.u) + (adj (x.ci * x.G.n + x.u)).length ≤
      start adj (x.k * x.G.n) := by
    rw [← start_succ]
    exact start_mono adj (by omega)
  have hstart_2m : start adj (x.k * x.G.n) ≤ 2 * x.G.m := start_progColorAdj_le hG x.c x.k
  sep_step
  have hlo' : lo = start adj (x.ci * x.G.n + x.u) := hlo.trans hlo_eq
  clear hlo; subst hlo'
  sep_step
  have hhi' : hi = start adj (x.ci * x.G.n + x.u) + (adj (x.ci * x.G.n + x.u)).length :=
    hhi.trans hhi_eq
  clear hhi; subst hhi'
  sep_step
  have hdeg' : deg = (adj (x.ci * x.G.n + x.u)).length := by rw [hdeg]; omega
  clear hdeg; subst hdeg'
  sep_for
    (fun r (st : ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
      ⟨[off, tgt, parA, chA, stkA, x.ci * x.G.n, x.u, st.1, x.G.n,
        start adj (x.ci * x.G.n + x.u),
        start adj (x.ci * x.G.n + x.u) + (adj (x.ci * x.G.n + x.u)).length,
        (adj (x.ci * x.G.n + x.u)).length, r, st.2.2.2.2],
       scanLoopFact x r st.1 st.2.1 st.2.2.1 st.2.2.2.1,
       70 * ((adj (x.ci * x.G.n + x.u)).length - r : ℤ) + 10,
       [Assn.list off (offsets (x.k * x.G.n) adj),
        Assn.list tgt (targets (x.k * x.G.n) adj),
        Assn.list parA st.2.1,
        Assn.list chA st.2.2.1,
        Assn.list stkA st.2.2.2.1]⟩)
    with ⟨sp₁, par₁, ch₁, stk₁, v₀⟩
  · rcases hinv with ⟨hr_le, hstk₁_len, hsp₁_le, hsinv, hext, hrv, hrd⟩
    have hr : r < (adj (x.ci * x.G.n + x.u)).length := hhi
    have hpar₁_len : par₁.length = x.k * x.G.n := hsinv.par_len
    have hch₁_len : ch₁.length = x.k * x.G.n := hsinv.chCnt_len
    have hv_eq : (targets (x.k * x.G.n) adj)[start adj (x.ci * x.G.n + x.u) + r]'(by omega) =
        (adj (x.ci * x.G.n + x.u))[r]'hr := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hslot_u hr, List.getD_eq_getElem _ 0 hr]
    set nb := (adj (x.ci * x.G.n + x.u))[r]'hr
    have hnb_lt : nb < x.G.n := (mem_progColorAdj_lt hG x.c hci hu_lt (List.getElem_mem hr)).1
    have hslot_nb : x.ci * x.G.n + nb < x.k * x.G.n := by
      have : x.ci * x.G.n + nb < (x.ci + 1) * x.G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right x.G.n (by omega))
    sep_step
    have hv' : v = nb := hv.trans hv_eq
    subst hv'
    sep_step
    · -- unvisited: `par₁[base + nb] == n + 1`
      have hunvis : par₁.getD (x.ci * x.G.n + nb) (x.G.n + 1) = x.G.n + 1 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcond
      have hrv_le : remVerts x.G.n par₁ x.ci (stk₁.take sp₁) ≤ x.G.n :=
        colorRootScanInv_remVerts_le hsinv
      have hnb_unvis : nb ∈ unvisitedVerts x.G.n par₁ x.ci := by
        simp only [unvisitedVerts, Finset.mem_filter, Finset.mem_range]; exact ⟨hnb_lt, hunvis⟩
      have hunvis_pos : 0 < (unvisitedVerts x.G.n par₁ x.ci).card :=
        Finset.card_pos.mpr ⟨nb, hnb_unvis⟩
      have htake_len : (stk₁.take sp₁).length = sp₁ := by simp [hstk₁_len, hsp₁_le]
      have hsp₁_lt : sp₁ < x.G.n := by
        unfold remVerts at hrv_le; rw [htake_len] at hrv_le; omega
      have hch_lt : ch₁[x.ci * x.G.n + x.u]'(by omega) < x.G.n := by
        rw [← List.getD_eq_getElem _ 0]
        exact chCnt_lt_n_of_unvisited hsinv hnb_lt hunvis
      have hch_getD : ch₁[x.ci * x.G.n + x.u]'(by omega) = ch₁.getD (x.ci * x.G.n + x.u) 0 :=
        (List.getD_eq_getElem _ 0 (by omega)).symm
      have htake_next : (stk₁.set sp₁ nb).take (sp₁ + 1) = stk₁.take sp₁ ++ [nb] :=
        take_set_succ (by omega)
      have hsinv_next := colorRootScanInv_step_unvisited hG hci hsinv hr hunvis
      have hext_step := parChExt_step hpar₁_len hch₁_len hci hnb_lt hu_lt hunvis
      have hpot := mark_push_potential (c := x.c) hpar₁_len hci hnb_lt (by omega : x.u ≤ x.G.n) hunvis
        (S := stk₁.take sp₁)
      have hfact_next : scanLoopFact x (r + 1) (sp₁ + 1)
          (par₁.set (x.ci * x.G.n + nb) x.u)
          (ch₁.set (x.ci * x.G.n + x.u) (ch₁[x.ci * x.G.n + x.u]'(by omega) + 1))
          (stk₁.set sp₁ nb) := by
        rw [hch_getD]
        have hr_le' : r + 1 ≤ (progColorAdj x.G x.c x.k (x.ci * x.G.n + x.u)).length := hr
        refine ⟨hr_le', by simp [hstk₁_len], by omega, ?_, parChExt_trans hext hext_step, ?_, ?_⟩
        · rw [htake_next]; exact hsinv_next
        · rw [htake_next, hpot.2.1, hrv]
        · rw [htake_next, hpot.2.2, hrd]
      sep_run
    · -- already visited: `par₁[base + nb] ≠ n + 1`
      have hvis : par₁.getD (x.ci * x.G.n + nb) (x.G.n + 1) ≤ x.G.n := by
        have hle := hsinv.par_vals nb hnb_lt
        rw [List.getD_eq_getElem _ _ (by omega)] at hle ⊢
        omega
      have hsinv_next := colorRootScanInv_step_visited hsinv hr hvis
      have hfact_next : scanLoopFact x (r + 1) sp₁ par₁ ch₁ stk₁ :=
        ⟨hr, hstk₁_len, hsp₁_le, hsinv_next, hext, hrv, hrd⟩
      sep_run
  · rcases hinv with ⟨_, hstk₁_len, hsp₁_le, hsinv, hext, hrv, hrd⟩
    have hdone : ColorRootInv x.G x.c x.k x.ci par₁ ch₁ (stk₁.take sp₁) :=
      colorRootScanInv_done hsinv
    sep_step
  · unfold rootScanNeighCost rootEdgeCredit; dsimp only [adj]; omega
  · exact ⟨by omega, hstk_len, hsp_le, hinv0, parChExt_refl .., rfl, rfl⟩

/-! ### `rootOneComp` -/

/-- Root the connected component of `s` in color `ci`, assuming `par[base + s]` was already set
to `n` (with `ColorRootInv` holding for `[s]` after pushing `s`). -/
wram_def rootOneComp (scanP : ℕ) (off, tgt, par, chCnt, stk, base, s, n) {
  mem[stk] := s
  sp := 1
  while 0 < sp {
    sp := sp - 1
    u := mem[stk + sp]
    sp := scanP(off, tgt, par, chCnt, stk, base, u, sp, n)
    tmp := 0
  }
  return 0
}

/-- Per-vertex credit budget in `rootOneComp` (covers popping + calling `rootScanNeigh`). -/
def rootVertCredit : ℕ := 85

/-- Named argument bundle for `rootOneCompSpec`. -/
structure RootCompArgs where
  G : Multigraph
  c : ℕ → ℕ
  k : ℕ
  ci : ℕ
  s : ℕ
  par : List ℕ
  chCnt : List ℕ
  stk : List ℕ

/-- Specification of `rootOneComp` with potential credits in both `pre` and `post`:
takes `rootVertCredit * remVerts + rootEdgeCredit * remDeg + 35` credits in `pre` and returns
the remaining potential `rootVertCredit * remVerts' + rootEdgeCredit * remDeg'` in `post`. -/
def rootOneCompSpec (w : ℕ) : Spec RootCompArgs where
  pre := fun x args =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (stkA : ℕ),
      ⌜args = [off, tgt, parA, chA, stkA, x.ci * x.G.n, x.s, x.G.n] ∧
        x.G.IsValid ∧ x.ci < x.k ∧ x.s < x.G.n ∧
        x.stk.length = x.G.n ∧
        ColorRootInv x.G x.c x.k x.ci x.par x.chCnt [x.s] ∧
        x.k * x.G.n + 2 < 2 ^ w ∧
        x.G.n + 2 < 2 ^ w ∧
        2 * x.G.m + 2 < 2 ^ w⌝ *
      Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list parA x.par *
      Assn.list chA x.chCnt *
      Assn.list stkA x.stk *
      $ (rootVertCredit * remVerts x.G.n x.par x.ci [x.s] +
         rootEdgeCredit * remDeg x.G x.c x.k x.ci x.par [x.s] + 35 : ℤ)
  post := fun x args res =>
    ⨆ (off : ℕ) (tgt : ℕ) (parA : ℕ) (chA : ℕ) (stkA : ℕ)
      (par' : List ℕ) (chCnt' : List ℕ) (stk' : List ℕ),
      ⌜args = [off, tgt, parA, chA, stkA, x.ci * x.G.n, x.s, x.G.n] ∧
        res = 0 ∧
        stk'.length = x.G.n ∧
        ColorRootInv x.G x.c x.k x.ci par' chCnt' [] ∧
        ParChExt x.G x.k x.ci x.par x.chCnt par' chCnt'⌝ *
      Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)) *
      Assn.list parA par' *
      Assn.list chA chCnt' *
      Assn.list stkA stk' *
      $ (rootVertCredit * remVerts x.G.n par' x.ci [] +
         rootEdgeCredit * remDeg x.G x.c x.k x.ci par' [] : ℤ)

private def compWhileFact (x : RootCompArgs) (sp : ℕ) (par' chCnt' stk' : List ℕ) : Prop :=
  stk'.length = x.G.n ∧ sp ≤ x.G.n ∧
  ColorRootInv x.G x.c x.k x.ci par' chCnt' (stk'.take sp) ∧
  ParChExt x.G x.k x.ci x.par x.chCnt par' chCnt'

theorem rootOneComp_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hproc : p.procs[f]? = some (rootOneComp scanP))
    (hscan : Meets w p scanP ((rootScanNeighSpec w).withCost fun x _ => rootScanNeighCost x)) :
    Meets w p f (rootOneCompSpec w) := by
  sep_enter x with hG hci hs hstk_len hinv0 hkn hn hm
  have hs_lt_stk : 0 < x.stk.length := by omega
  have htake1 : (x.stk.set 0 x.s).take 1 = [x.s] := by
    simpa using take_set_succ (stk := x.stk) (sp := 0) (v := x.s) hs_lt_stk
  sep_step; sep_step
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      ⟨[off, tgt, parA, chA, stkA, x.ci * x.G.n, x.s, x.G.n,
        st.1, st.2.2.2.2.1, st.2.2.2.2.2],
       compWhileFact x st.1 st.2.1 st.2.2.1 st.2.2.2.1,
       (rootVertCredit * remVerts x.G.n st.2.1 x.ci (st.2.2.2.1.take st.1) +
        rootEdgeCredit * remDeg x.G x.c x.k x.ci st.2.1 (st.2.2.2.1.take st.1) + 12 : ℤ),
       [Assn.list off (offsets (x.k * x.G.n) (progColorAdj x.G x.c x.k)),
        Assn.list tgt (targets (x.k * x.G.n) (progColorAdj x.G x.c x.k)),
        Assn.list parA st.2.1,
        Assn.list chA st.2.2.1,
        Assn.list stkA st.2.2.2.1]⟩)
    (fun st => remVerts x.G.n st.2.1 x.ci (st.2.2.2.1.take st.1))
    from (1, x.par, x.chCnt, x.stk.set 0 x.s, 0, 0)
    with ⟨sp₁, par₁, ch₁, stk₁, u₀, tmp₀⟩
  · rcases hinv with ⟨hstk₁_len, hsp₁_le, hcinv, hext⟩
    have hsp_pos : 0 < sp₁ := hcond
    have hsplit : stk₁.take sp₁ = stk₁.take (sp₁ - 1) ++ [stk₁[sp₁ - 1]'(by omega)] :=
      take_split_last hsp_pos (by omega)
    set u_val := stk₁[sp₁ - 1]'(by omega)
    have hcinv_split : ColorRootInv x.G x.c x.k x.ci par₁ ch₁ (stk₁.take (sp₁ - 1) ++ [u_val]) := by
      rwa [← hsplit]
    have hscan_inv : ColorRootScanInv x.G x.c x.k x.ci u_val 0 par₁ ch₁ (stk₁.take (sp₁ - 1)) :=
      colorRootInv_pop hcinv_split
    have hpot := pop_potential (c := x.c) (k := x.k) hcinv_split.stack_nodup hcinv_split.stack_visited
    rw [← hsplit] at hpot
    sep_step
    sep_step
    have hu' : u = u_val := hu
    subst hu'
    have hsp_pred : sp₁ - 1 ≤ x.G.n := by omega
    sep_step from (⟨x.G, x.c, x.k, x.ci, u_val, par₁, ch₁, stk₁, sp₁ - 1⟩ : RootScanArgs)
      with hstk2_len hsp2_le hcinv2 hext2 hrv2 hrd2
    have hfact2 : compWhileFact x sp' par' chCnt' stk' :=
      ⟨hstk2_len, hsp2_le, hcinv2, parChExt_trans hext hext2⟩
    sep_step
    rw [hrv2, hrd2]
    unfold rootScanNeighCost rootVertCredit rootEdgeCredit at *
    dsimp only
    omega
  · -- exit: `sp₁ = 0`
    rcases hinv with ⟨hstk₁_len, _, hcinv, hext⟩
    have hsp0 : sp₁ = 0 := by omega
    subst hsp0
    simp only [List.take_zero] at hcinv
    sep_step
    simp only [List.take_zero, rootVertCredit, rootEdgeCredit]; omega
  · rw [htake1]
    unfold rootVertCredit rootEdgeCredit
    omega
  · exact ⟨by simp [hstk_len], by omega, by rw [htake1]; exact hinv0, parChExt_refl ..⟩

end Arboricity.Choose
