module

public import Arboricity.Full.Peel
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
public import WordRAM.Std.ListFacts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Undirected incidence CSR and degree computation

This file implements the `O(n + m)` preprocessing that computes vertex degrees and builds an
undirected incidence array (compressed sparse row format) for a loopless multigraph `G`, keeping
incident edges at each vertex in input order:

* `incEdges G v`: edge indices `j ∈ {0, …, G.m - 1}` incident to `v`, in increasing order.
* `incNbrs G v`: the corresponding opposite endpoints `otherEndpoint G v j`.
* `incStart G v`, `incOffsets G`, `incEdgeFlat G`, `incNbrFlat G`: prefix sums and flattened
  arrays of total length `2 * G.m`.
* `computeDegrees (e, m, deg)`: computes `(List.range G.n).map G.degree` into a zeroed array `deg`
  of length `G.n`, in `O(1 + m)` steps.
* `buildIncOffsets (deg, n, off, cur)`: computes `incOffsets G` (length `n + 1`) into `off` and
  its first `n` entries into the write-cursor array `cur`, in `O(1 + n)` steps.
* `fillIncidence (e, m, cur, adjEdge, adjNbr)`: populates `adjEdge = incEdgeFlat G` and
  `adjNbr = incNbrFlat G` in input order, in `O(1 + m)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Multigraph

namespace Arboricity.Full

/-! ### Undirected incidence lists and CSR layout -/

/-- The incident edge indices at vertex `v`, in increasing input order. -/
def incEdges (G : Multigraph) (v : ℕ) : List ℕ :=
  (List.range G.m).filter fun j => decide (G.IsMeeting {v} j)

/-- The opposite endpoints of the edges incident to `v`, in increasing input order of edges. -/
def incNbrs (G : Multigraph) (v : ℕ) : List ℕ :=
  (incEdges G v).map (otherEndpoint G v)

/-- The starting offset of vertex `v` in the flattened undirected incidence arrays. -/
def incStart (G : Multigraph) (v : ℕ) : ℕ :=
  ((List.range v).map G.degree).sum

/-- The offset array `[incStart G 0, …, incStart G G.n]` of length `G.n + 1`. -/
def incOffsets (G : Multigraph) : List ℕ :=
  (List.range (G.n + 1)).map (incStart G)

/-- The flattened incident edge-index array of length `2 * G.m`. -/
def incEdgeFlat (G : Multigraph) : List ℕ :=
  (List.range G.n).flatMap (incEdges G)

/-- The flattened incident neighbor array of length `2 * G.m`. -/
def incNbrFlat (G : Multigraph) : List ℕ :=
  (List.range G.n).flatMap (incNbrs G)

theorem incEdges_length (G : Multigraph) (v : ℕ) :
    (incEdges G v).length = G.degree v := by
  rw [degree_eq_card_filter, incEdges]
  have hnd : ((List.range G.m).filter fun j => decide (G.IsMeeting {v} j)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp

theorem incNbrs_length (G : Multigraph) (v : ℕ) :
    (incNbrs G v).length = G.degree v := by
  simp [incNbrs, incEdges_length]

theorem incStart_zero (G : Multigraph) : incStart G 0 = 0 := rfl

theorem incStart_succ (G : Multigraph) (v : ℕ) :
    incStart G (v + 1) = incStart G v + G.degree v := by
  simp [incStart, List.range_succ]

theorem incStart_mono (G : Multigraph) {u v : ℕ} (h : u ≤ v) :
    incStart G u ≤ incStart G v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [incStart_succ]; omega

theorem incStart_eq_sum (G : Multigraph) (v : ℕ) :
    incStart G v = ∑ u ∈ Finset.range v, G.degree u := by
  induction v with
  | zero => simp [incStart]
  | succ v ih => rw [incStart_succ, ih, Finset.sum_range_succ]

theorem incStart_n {G : Multigraph} (hG : G.IsValid) :
    incStart G G.n = 2 * G.m := by
  rw [incStart_eq_sum, sum_degree_eq_two_mul_m hG]

theorem incOffsets_length (G : Multigraph) :
    (incOffsets G).length = G.n + 1 := by
  simp [incOffsets]

private theorem length_flatMap_range (f : ℕ → List ℕ) (n : ℕ) :
    ((List.range n).flatMap f).length = ((List.range n).map fun u => (f u).length).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih]

theorem incEdgeFlat_length {G : Multigraph} (hG : G.IsValid) :
    (incEdgeFlat G).length = 2 * G.m := by
  rw [incEdgeFlat, length_flatMap_range]
  have hmap : (List.range G.n).map (fun u => (incEdges G u).length) =
      (List.range G.n).map G.degree := by
    apply List.map_congr_left
    intro u _; exact incEdges_length G u
  rw [hmap]
  exact incStart_n hG

theorem incNbrFlat_length {G : Multigraph} (hG : G.IsValid) :
    (incNbrFlat G).length = 2 * G.m := by
  rw [incNbrFlat, length_flatMap_range]
  have hmap : (List.range G.n).map (fun u => (incNbrs G u).length) =
      (List.range G.n).map G.degree := by
    apply List.map_congr_left
    intro u _; exact incNbrs_length G u
  rw [hmap]
  exact incStart_n hG

private theorem flatMap_range_getElem {G : Multigraph} (f : ℕ → List ℕ)
    (hlen : ∀ u, (f u).length = G.degree u) {n v r : ℕ} (hv : v < n) (hr : r < G.degree v)
    (hp : incStart G v + r < ((List.range n).flatMap f).length) :
    ((List.range n).flatMap f)[incStart G v + r]'hp = (f v)[r]'(by rw [hlen]; exact hr) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hflat : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      simp [List.range_succ, List.flatMap_append]
    have hpref_len : ((List.range n).flatMap f).length = incStart G n := by
      rw [length_flatMap_range, incStart]
      congr 1; apply List.map_congr_left; intro u _; exact hlen u
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
    · have hlt : incStart G v + r < ((List.range n).flatMap f).length := by
        rw [hpref_len]
        have h1 := incStart_mono G (show v + 1 ≤ n by omega)
        rw [incStart_succ] at h1
        omega
      have heq : ((List.range (n + 1)).flatMap f)[incStart G v + r]'hp =
          ((List.range n).flatMap f)[incStart G v + r]'hlt := by
        simp only [hflat, List.getElem_append_left hlt]
      rw [heq, ih hvlt hlt]
    · have hge : ((List.range v).flatMap f).length ≤ incStart G v + r := by
        rw [hpref_len]; omega
      simp only [hflat, List.getElem_append_right hge, hpref_len, Nat.add_sub_cancel_left]

theorem incEdgeFlat_getElem {G : Multigraph} {v r : ℕ} (hv : v < G.n) (hr : r < G.degree v)
    (hp : incStart G v + r < (incEdgeFlat G).length) :
    (incEdgeFlat G)[incStart G v + r]'hp =
      (incEdges G v)[r]'(by rw [incEdges_length]; exact hr) :=
  flatMap_range_getElem (incEdges G) (incEdges_length G) hv hr hp

theorem incNbrFlat_getElem {G : Multigraph} {v r : ℕ} (hv : v < G.n) (hr : r < G.degree v)
    (hp : incStart G v + r < (incNbrFlat G).length) :
    (incNbrFlat G)[incStart G v + r]'hp =
      (incNbrs G v)[r]'(by rw [incNbrs_length]; exact hr) :=
  flatMap_range_getElem (incNbrs G) (incNbrs_length G) hv hr hp

private theorem exists_vertex_slot {G : Multigraph} (hG : G.IsValid) {p : ℕ} (hp : p < 2 * G.m) :
    ∃ v < G.n, ∃ r < G.degree v, p = incStart G v + r := by
  have haux : ∀ n, p < incStart G n → ∃ v < n, ∃ r < G.degree v, p = incStart G v + r := by
    intro n
    induction n with
    | zero => simp [incStart]
    | succ n ih =>
      intro hlt
      rw [incStart_succ] at hlt
      by_cases hpn : p < incStart G n
      · obtain ⟨v, hv, r, hr, hp_eq⟩ := ih hpn
        exact ⟨v, by omega, r, hr, hp_eq⟩
      · exact ⟨n, Nat.lt_succ_self n, p - incStart G n, by omega, by omega⟩
  exact haux G.n (by rw [incStart_n hG]; exact hp)

/-! ### Sub-procedure 1: compute vertex degrees -/

/-- Count the degree of every vertex `0, …, n - 1` into the zeroed array `deg[0..n-1]`. -/
wram_def computeDegrees (e, m, deg) {
  for j in 0 .. m {
    p := j + j
    u := mem[e + p]
    v := mem[e + (p + 1)]
    mem[deg + u] := mem[deg + u] + 1
    mem[deg + v] := mem[deg + v] + 1
  }
  return 0
}

/-- Specification of `computeDegrees`: fills `deg` with `(List.range G.n).map G.degree` in
`O(1 + G.m)` steps. -/
def computeDegreesSpec (w : ℕ) : Spec Multigraph where
  pre := fun G args => ⨆ (e : ℕ) (deg : ℕ),
    ⌜args = [e, G.m, deg] ∧ G.IsValid ∧ 2 * G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) * Assn.list deg (List.replicate G.n 0)
  post := fun G args r => ⨆ (e : ℕ) (deg : ℕ),
    ⌜args = [e, G.m, deg] ∧ r = 0⌝ *
      Assn.list e (edgeCells G.edges) * Assn.list deg ((List.range G.n).map G.degree)

theorem computeDegrees_noRand : computeDegrees.NoRand := by
  simp [computeDegrees, forRange, forUp, Stmt.NoRand]

private def prefDeg (G : Multigraph) (t v : ℕ) : ℕ :=
  (G.edges.take t).countP fun e => e.1 = v ∨ e.2 = v

private lemma prefDeg_zero (G : Multigraph) (v : ℕ) : prefDeg G 0 v = 0 := rfl

private lemma prefDeg_full (G : Multigraph) (v : ℕ) : prefDeg G G.m v = G.degree v := by
  unfold prefDeg Multigraph.degree Multigraph.m
  rw [List.take_of_length_le (le_refl G.edges.length)]

private lemma prefDeg_le (G : Multigraph) (t v : ℕ) : prefDeg G t v ≤ t :=
  le_trans List.countP_le_length (List.length_take_le t G.edges)

private lemma prefDeg_succ {G : Multigraph} (hG : G.IsValid) {j : ℕ} (hj : j < G.m) (x : ℕ) :
    prefDeg G (j + 1) x =
      prefDeg G j x +
        (if (G.edges[j]'hj).1 = x then 1 else 0) +
        (if (G.edges[j]'hj).2 = x then 1 else 0) := by
  have hne := (hG _ (List.getElem_mem hj)).2.2
  unfold prefDeg
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.countP_append,
    List.countP_singleton]
  by_cases h1 : (G.edges[j]'hj).1 = x
  · have h2 : (G.edges[j]'hj).2 ≠ x := fun h => hne (h1.trans h.symm)
    simp [h1, h2]
  · by_cases h2 : (G.edges[j]'hj).2 = x
    · simp [h1, h2]
    · simp [h1, h2]

private lemma prefDeg_step_list {G : Multigraph} (hG : G.IsValid) {j : ℕ} (hj : j < G.m) :
    let dL (t : ℕ) := (List.range G.n).map (prefDeg G t)
    let u := (G.edges[j]'hj).1
    let v := (G.edges[j]'hj).2
    let d1 := (dL j).set u (prefDeg G j u + 1)
    d1.set v (prefDeg G j v + 1) = dL (j + 1) := by
  intro dL u v d1
  have ⟨hu, hv, hne⟩ := hG (G.edges[j]'hj) (List.getElem_mem hj)
  refine List.ext_getElem (by simp [d1, dL]) fun x hx _ => ?_
  simp only [d1, dL, List.length_set, List.length_map, List.length_range] at hx ⊢
  rw [List.getElem_set, List.getElem_set]
  simp only [List.getElem_map, List.getElem_range, prefDeg_succ hG hj x]
  by_cases hxv : v = x
  · have hxu : u ≠ x := fun h => hne (h.trans hxv.symm)
    simp [u, v, hxv, hxu]
  · by_cases hxu : u = x
    · simp [u, v, hxv, hxu]
    · simp [u, v, hxv, hxu]

theorem computeDegrees_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some computeDegrees) :
    Meets w p f ((computeDegreesSpec w).withCost fun G _ => 55 * G.m + 20) := by
  sep_enter G with hG hm2 h1
  have heLen : (edgeCells G.edges).length = 2 * G.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  let dL : ℕ → List ℕ := fun t => (List.range G.n).map (prefDeg G t)
  have hdL0 : List.replicate G.n 0 = dL 0 := by
    refine List.ext_getElem (by simp [dL]) fun i hi _ => ?_
    simp [dL, prefDeg_zero]
  sep_for (fun j (t : ℕ × ℕ × ℕ) =>
    ⟨[e, G.m, deg, j, t.1, t.2.1, t.2.2], j ≤ G.m, 46 * (G.m - j) + 4,
      [Assn.list e (edgeCells G.edges), Assn.list deg (dL j)]⟩) with ⟨p0, u0, v0⟩
  · have hlt_m : j < G.edges.length := hhi
    have hu : (edgeCells G.edges)[j + j]'(by omega) = (G.edges[j]'hlt_m).1 := by
      rw [edgeCells_getElem_fst hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hv : (edgeCells G.edges)[j + j + 1]'(by omega) = (G.edges[j]'hlt_m).2 := by
      rw [edgeCells_getElem_snd hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hvalid := hG (G.edges[j]'hlt_m) (List.getElem_mem hlt_m)
    have hdu_le : prefDeg G j (G.edges[j]'hlt_m).1 ≤ j := prefDeg_le G j _
    have hdv_le : prefDeg G j (G.edges[j]'hlt_m).2 ≤ j := prefDeg_le G j _
    have hdu_get : (dL j)[(G.edges[j]'hlt_m).1]'(by simp [dL]; exact hvalid.1) =
        prefDeg G j (G.edges[j]'hlt_m).1 := by simp [dL]
    have hdv_get : ((dL j).set (G.edges[j]'hlt_m).1 (prefDeg G j (G.edges[j]'hlt_m).1 + 1))[
        (G.edges[j]'hlt_m).2]'(by simp [dL]; exact hvalid.2.1) =
        prefDeg G j (G.edges[j]'hlt_m).2 := by
      rw [List.getElem_set_ne hvalid.2.2]; simp [dL]
    have hdLen : (dL j).length = G.n := by simp [dL]
    have hstep := prefDeg_step_list hG hhi
    sep_run
    · subst_vars; simp only [hu, hdu_get]; omega
    · subst_vars; simp only [hu, hv, hdu_get, hdv_get]; omega
    · subst_vars
      simp only [hu, hv, hdu_get, hdv_get]
      exact hstep
  · sep_run
    · refine List.ext_getElem (by simp [dL]) fun i hi _ => ?_
      simp [dL, prefDeg_full]

/-! ### Sub-procedure 2: build CSR offsets and write cursors -/

/-- Compute prefix sums `incOffsets G` (length `n + 1`) into `off` and its first `n` entries into
`cur`, from `deg = (List.range G.n).map G.degree`. -/
wram_def buildIncOffsets (deg, n, off, cur) {
  acc := 0
  for v in 0 .. n {
    mem[off + v] := acc
    mem[cur + v] := acc
    acc := acc + mem[deg + v]
  }
  mem[off + n] := acc
  return 0
}

/-- Specification of `buildIncOffsets`: produces `incOffsets G` at `off` and `(List.range G.n).map
(incStart G)` at `cur` in `O(1 + G.n)` steps. -/
def buildIncOffsetsSpec (w : ℕ) : Spec Multigraph where
  pre := fun G args => ⨆ (deg : ℕ) (off : ℕ) (cur : ℕ),
    ⌜args = [deg, G.n, off, cur] ∧ G.IsValid ∧ 2 * G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.block off (G.n + 1) * Assn.block cur G.n
  post := fun G args r => ⨆ (deg : ℕ) (off : ℕ) (cur : ℕ),
    ⌜args = [deg, G.n, off, cur] ∧ r = 0⌝ *
      Assn.list deg ((List.range G.n).map G.degree) *
      Assn.list off (incOffsets G) * Assn.list cur ((List.range G.n).map (incStart G))

theorem buildIncOffsets_noRand : buildIncOffsets.NoRand := by
  simp [buildIncOffsets, forRange, forUp, Stmt.NoRand]

private lemma block_eq_iSup_inc (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

theorem buildIncOffsets_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildIncOffsets) :
    Meets w p f ((buildIncOffsetsSpec w).withCost fun G _ => 40 * G.n + 30) := by
  sep_enter G with hG hm2 h1
  sep_apply block_eq_iSup_inc off (G.n + 1)
  sep_apply block_eq_iSup_inc cur G.n
  set degs := (List.range G.n).map G.degree
  set offs := incOffsets G
  set curs := (List.range G.n).map (incStart G)
  have hdegs : degs.length = G.n := by simp [degs]
  have hoffs : offs.length = G.n + 1 := incOffsets_length G
  have hcurs : curs.length = G.n := by simp [curs]
  sep_run
  sep_for fun v =>
    ⟨[deg, G.n, off, cur, incStart G v, v], v ≤ G.n, 31 * (G.n - v) + 12,
      [Assn.list deg degs,
       Assn.list off (offs.take v ++ ys.drop v),
       Assn.list cur (curs.take v ++ ys_1.drop v)]⟩
  · have hst_le : incStart G (v + 1) ≤ 2 * G.m := by
      rw [← incStart_n hG]; exact incStart_mono G (by omega)
    have hst_succ := incStart_succ G v
    have hdeg_get : degs[v]'(by omega) = G.degree v := by simp [degs]
    have hoff_get : offs[v]'(by omega) = incStart G v := by simp [offs, incOffsets]
    have hcur_get : curs[v]'(by omega) = incStart G v := by simp [curs]
    sep_run
    · exact set_take_append_drop (by omega) (by omega) hoff_get
    · exact set_take_append_drop (by omega) (by omega) hcur_get
  · have hoff_last : offs[G.n]'(by omega) = incStart G G.n := by simp [offs, incOffsets]
    sep_run
    · have h1 := set_take_append_drop (P := offs) (Y := ys) (i := G.n) (by omega) (by omega) hoff_last
      rw [h1, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
    · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

/-! ### Sub-procedure 3: fill undirected incidence CSR arrays -/

/-- Fill `adjEdge` and `adjNbr` (each of length `2 * m`) in edge input order using the write
cursors `cur`. -/
wram_def fillIncidence (e, m, cur, adjEdge, adjNbr) {
  for j in 0 .. m {
    p := j + j
    u := mem[e + p]
    v := mem[e + (p + 1)]
    pu := mem[cur + u]
    mem[adjEdge + pu] := j
    mem[adjNbr + pu] := v
    mem[cur + u] := pu + 1
    pv := mem[cur + v]
    mem[adjEdge + pv] := j
    mem[adjNbr + pv] := u
    mem[cur + v] := pv + 1
  }
  return 0
}

/-- Specification of `fillIncidence`: populates `adjEdge = incEdgeFlat G` and
`adjNbr = incNbrFlat G` in `O(1 + G.m)` steps. -/
def fillIncidenceSpec (w : ℕ) : Spec Multigraph where
  pre := fun G args => ⨆ (e : ℕ) (cur : ℕ) (adjEdge : ℕ) (adjNbr : ℕ),
    ⌜args = [e, G.m, cur, adjEdge, adjNbr] ∧ G.IsValid ∧ 2 * G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list cur ((List.range G.n).map (incStart G)) *
      Assn.block adjEdge (2 * G.m) * Assn.block adjNbr (2 * G.m)
  post := fun G args r => ⨆ (e : ℕ) (cur : ℕ) (adjEdge : ℕ) (adjNbr : ℕ),
    ⌜args = [e, G.m, cur, adjEdge, adjNbr] ∧ r = 0⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.block cur G.n *
      Assn.list adjEdge (incEdgeFlat G) * Assn.list adjNbr (incNbrFlat G)

theorem fillIncidence_noRand : fillIncidence.NoRand := by
  simp [fillIncidence, forRange, forUp, Stmt.NoRand]

private def incEdgesPref (G : Multigraph) (v t : ℕ) : List ℕ :=
  (List.range t).filter fun i => decide (G.IsMeeting {v} i)

private lemma incEdgesPref_zero (G : Multigraph) (v : ℕ) : incEdgesPref G v 0 = [] := rfl

private lemma incEdgesPref_full (G : Multigraph) (v : ℕ) : incEdgesPref G v G.m = incEdges G v := rfl

private lemma incEdgesPref_succ (G : Multigraph) (j x : ℕ) :
    incEdgesPref G x (j + 1) =
      if G.IsMeeting {x} j then incEdgesPref G x j ++ [j] else incEdgesPref G x j := by
  unfold incEdgesPref
  rw [List.range_succ, List.filter_append]
  by_cases hm : G.IsMeeting {x} j <;> simp [hm]

private lemma incEdgesPref_length_le {G : Multigraph} {t : ℕ} (ht : t ≤ G.m) (x : ℕ) :
    (incEdgesPref G x t).length ≤ G.degree x := by
  rw [← incEdges_length G x]
  unfold incEdgesPref incEdges
  have hr : List.range G.m = List.range t ++ (List.range (G.m - t)).map (t + ·) := by
    have := List.range_add (n := t) (m := G.m - t)
    rwa [Nat.add_sub_cancel' ht] at this
  rw [hr, List.filter_append, List.length_append]
  omega

private lemma incEdgesPref_length_lt_of_meeting {G : Multigraph} {j : ℕ} (hj : j < G.m) {x : ℕ}
    (hm : G.IsMeeting {x} j) : (incEdgesPref G x j).length < G.degree x := by
  have hle := incEdgesPref_length_le (G := G) (by omega : j + 1 ≤ G.m) x
  rw [incEdgesPref_succ G j x] at hle
  simp only [hm, ↓reduceIte, List.length_append, List.length_singleton] at hle
  omega

private def FillIncInv (G : Multigraph) (j : ℕ) (ae an : List ℕ) : Prop :=
  j ≤ G.m ∧ ae.length = 2 * G.m ∧ an.length = 2 * G.m ∧
    ∀ x < G.n, ∀ r (hr : r < (incEdgesPref G x j).length),
      ae.getD (incStart G x + r) 0 = (incEdgesPref G x j)[r]'hr ∧
      an.getD (incStart G x + r) 0 = otherEndpoint G x ((incEdgesPref G x j)[r]'hr)

private lemma slot_disjoint {G : Multigraph} {x y rx ry : ℕ}
    (hrx : rx < G.degree x) (hry : ry < G.degree y) (hxy : x ≠ y) :
    incStart G x + rx ≠ incStart G y + ry := by
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 := incStart_mono G (show x + 1 ≤ y by omega)
    rw [incStart_succ] at h1; omega
  · have h1 := incStart_mono G (show y + 1 ≤ x by omega)
    rw [incStart_succ] at h1; omega

private lemma fillInc_step_inv {G : Multigraph} (hG : G.IsValid) {j : ℕ} (hj : j < G.m)
    {ae an : List ℕ} (hinv : FillIncInv G j ae an) :
    let u := (G.edges[j]'hj).1
    let v := (G.edges[j]'hj).2
    let pu := incStart G u + (incEdgesPref G u j).length
    let pv := incStart G v + (incEdgesPref G v j).length
    FillIncInv G (j + 1) ((ae.set pu j).set pv j) ((an.set pu v).set pv u) := by
  intro u v pu pv
  obtain ⟨_, hae, han, hmap⟩ := hinv
  have ⟨hu, hv, hne⟩ := hG (G.edges[j]'hj) (List.getElem_mem hj)
  have hmu : G.IsMeeting {u} j :=
    isMeeting_iff.mpr ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj, Or.inl (by simp [u])⟩
  have hmv : G.IsMeeting {v} j :=
    isMeeting_iff.mpr ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj, Or.inr (by simp [v])⟩
  have hru : (incEdgesPref G u j).length < G.degree u := incEdgesPref_length_lt_of_meeting hj hmu
  have hrv : (incEdgesPref G v j).length < G.degree v := incEdgesPref_length_lt_of_meeting hj hmv
  have hpu_lt : pu < 2 * G.m := by
    have h1 := incStart_mono G (show u + 1 ≤ G.n by omega)
    rw [incStart_succ, incStart_n hG] at h1; omega
  have hpv_lt : pv < 2 * G.m := by
    have h1 := incStart_mono G (show v + 1 ≤ G.n by omega)
    rw [incStart_succ, incStart_n hG] at h1; omega
  have hpuv : pu ≠ pv := slot_disjoint hru hrv hne
  have hoth_u : otherEndpoint G u j = v := by
    unfold otherEndpoint; rw [List.getElem?_eq_getElem hj]; simp [u, v]
  have hoth_v : otherEndpoint G v j = u := by
    unfold otherEndpoint; rw [List.getElem?_eq_getElem hj]; simp [u, v, hne]
  refine ⟨by omega, by simp [hae], by simp [han], fun x hx r hr => ?_⟩
  have hsucc := incEdgesPref_succ G j x
  by_cases hxu : x = u
  · subst hxu
    have hlen_x : (incEdgesPref G u (j + 1)).length = (incEdgesPref G u j).length + 1 := by
      rw [hsucc]; simp only [hmu, ↓reduceIte, List.length_append, List.length_singleton]
    have hslot_lt : incStart G u + r < 2 * G.m := by
      have hle := incEdgesPref_length_le (G := G) (by omega : j + 1 ≤ G.m) u
      have h1 := incStart_mono G (show u + 1 ≤ G.n by omega)
      rw [incStart_succ, incStart_n hG] at h1; omega
    have hneq_pv : incStart G u + r ≠ pv := by
      have hr_deg : r < G.degree u :=
        lt_of_lt_of_le hr (incEdgesPref_length_le (by omega) u)
      exact slot_disjoint hr_deg hrv hne
    rw [list_getD_eq_getElem _ _ (by simp [hae]; omega),
      list_getD_eq_getElem _ _ (by simp [han]; omega),
      List.getElem_set_ne hneq_pv.symm, List.getElem_set_ne hneq_pv.symm]
    by_cases hrlast : r = (incEdgesPref G u j).length
    · have hget_new : (incEdgesPref G u (j + 1))[r]'hr = j := by
        simp only [hsucc, hmu, ↓reduceIte, hrlast, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_cons_zero]
      have hidx_eq : incStart G u + r = pu := by omega
      simp only [hidx_eq, List.getElem_set_self, hget_new, hoth_u, and_self]
    · have hr_old : r < (incEdgesPref G u j).length := by omega
      have hget_old : (incEdgesPref G u (j + 1))[r]'hr = (incEdgesPref G u j)[r]'hr_old := by
        simp only [hsucc, hmu, ↓reduceIte, List.getElem_append_left hr_old]
      have hneq_pu : pu ≠ incStart G u + r := by omega
      rw [List.getElem_set_ne hneq_pu, List.getElem_set_ne hneq_pu, hget_old,
        ← list_getD_eq_getElem ae 0 (by omega), ← list_getD_eq_getElem an 0 (by omega)]
      exact hmap u hx r hr_old
  · by_cases hxv : x = v
    · subst hxv
      have hlen_x : (incEdgesPref G v (j + 1)).length = (incEdgesPref G v j).length + 1 := by
        rw [hsucc]; simp only [hmv, ↓reduceIte, List.length_append, List.length_singleton]
      have hslot_lt : incStart G v + r < 2 * G.m := by
        have hle := incEdgesPref_length_le (G := G) (by omega : j + 1 ≤ G.m) v
        have h1 := incStart_mono G (show v + 1 ≤ G.n by omega)
        rw [incStart_succ, incStart_n hG] at h1; omega
      rw [list_getD_eq_getElem _ _ (by simp [hae]; omega),
        list_getD_eq_getElem _ _ (by simp [han]; omega)]
      by_cases hrlast : r = (incEdgesPref G v j).length
      · have hget_new : (incEdgesPref G v (j + 1))[r]'hr = j := by
          simp only [hsucc, hmv, ↓reduceIte, hrlast, List.getElem_append_right (le_refl _),
            Nat.sub_self, List.getElem_cons_zero]
        have hidx_eq : incStart G v + r = pv := by omega
        simp only [hidx_eq, List.getElem_set_self, hget_new, hoth_v, and_self]
      · have hr_old : r < (incEdgesPref G v j).length := by omega
        have hget_old : (incEdgesPref G v (j + 1))[r]'hr = (incEdgesPref G v j)[r]'hr_old := by
          simp only [hsucc, hmv, ↓reduceIte, List.getElem_append_left hr_old]
        have hneq_pv : pv ≠ incStart G v + r := by omega
        have hneq_pu : pu ≠ incStart G v + r := by
          have hr_deg : r < G.degree v :=
            lt_of_lt_of_le hr (incEdgesPref_length_le (by omega) v)
          exact slot_disjoint hru hr_deg hne
        rw [List.getElem_set_ne hneq_pv, List.getElem_set_ne hneq_pu,
          List.getElem_set_ne hneq_pv, List.getElem_set_ne hneq_pu, hget_old,
          ← list_getD_eq_getElem ae 0 (by omega), ← list_getD_eq_getElem an 0 (by omega)]
        exact hmap v hx r hr_old
    · have hnotm : ¬ G.IsMeeting {x} j := by
        rw [isMeeting_iff]
        rintro ⟨e, he, h1 | h2⟩
        · rw [List.getElem?_eq_getElem hj] at he; cases he
          exact hxu (Finset.mem_singleton.mp h1).symm
        · rw [List.getElem?_eq_getElem hj] at he; cases he
          exact hxv (Finset.mem_singleton.mp h2).symm
      have heq_pref : incEdgesPref G x (j + 1) = incEdgesPref G x j := by
        rw [hsucc]; simp only [hnotm, ↓reduceIte]
      have hr_old : r < (incEdgesPref G x j).length := by rwa [← heq_pref]
      have hr_deg : r < G.degree x := lt_of_lt_of_le hr_old (incEdgesPref_length_le (by omega) x)
      have hslot_lt : incStart G x + r < 2 * G.m := by
        have h1 := incStart_mono G (show x + 1 ≤ G.n by omega)
        rw [incStart_succ, incStart_n hG] at h1; omega
      have hneq_pu : pu ≠ incStart G x + r := slot_disjoint hru hr_deg (Ne.symm hxu)
      have hneq_pv : pv ≠ incStart G x + r := slot_disjoint hrv hr_deg (Ne.symm hxv)
      have hget_eq : (incEdgesPref G x (j + 1))[r]'hr = (incEdgesPref G x j)[r]'hr_old := by
        simp only [heq_pref]
      rw [list_getD_eq_getElem _ _ (by simp [hae]; omega),
        list_getD_eq_getElem _ _ (by simp [han]; omega),
        List.getElem_set_ne hneq_pv, List.getElem_set_ne hneq_pu,
        List.getElem_set_ne hneq_pv, List.getElem_set_ne hneq_pu,
        ← list_getD_eq_getElem ae 0 (by omega), ← list_getD_eq_getElem an 0 (by omega),
        hget_eq]
      exact hmap x hx r hr_old

private lemma cur_step_list {G : Multigraph} (hG : G.IsValid) {j : ℕ} (hj : j < G.m) :
    let cL (t : ℕ) := (List.range G.n).map fun x => incStart G x + (incEdgesPref G x t).length
    let u := (G.edges[j]'hj).1
    let v := (G.edges[j]'hj).2
    let pu := incStart G u + (incEdgesPref G u j).length
    let pv := incStart G v + (incEdgesPref G v j).length
    ((cL j).set u (pu + 1)).set v (pv + 1) = cL (j + 1) := by
  intro cL u v pu pv
  have ⟨hu, hv, hne⟩ := hG (G.edges[j]'hj) (List.getElem_mem hj)
  refine List.ext_getElem (by simp [cL]) fun x hx _ => ?_
  simp only [cL, List.length_set, List.length_map, List.length_range] at hx ⊢
  rw [List.getElem_set, List.getElem_set]
  simp only [List.getElem_map, List.getElem_range, incEdgesPref_succ G j x]
  by_cases hxv : v = x
  · subst hxv
    have hmv : G.IsMeeting {v} j :=
      isMeeting_iff.mpr ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj, Or.inr (by simp [v])⟩
    simp [v, pv, hmv, Nat.add_assoc]
  · by_cases hxu : u = x
    · subst hxu
      have hmu : G.IsMeeting {u} j :=
        isMeeting_iff.mpr ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj, Or.inl (by simp [u])⟩
      simp [u, pu, hmu, hxv, Nat.add_assoc]
    · have hnotm : ¬ G.IsMeeting {x} j := by
        rw [isMeeting_iff]; rintro ⟨e, he, h1 | h2⟩
        · rw [List.getElem?_eq_getElem hj] at he; cases he
          exact hxu (Finset.mem_singleton.mp h1)
        · rw [List.getElem?_eq_getElem hj] at he; cases he
          exact hxv (Finset.mem_singleton.mp h2)
      simp [hxv, hxu, hnotm]

private lemma fillInc_final_eq {G : Multigraph} (hG : G.IsValid) {ae an : List ℕ}
    (hinv : FillIncInv G G.m ae an) :
    ae = incEdgeFlat G ∧ an = incNbrFlat G := by
  obtain ⟨_, hae, han, hmap⟩ := hinv
  have hlenE := incEdgeFlat_length hG
  have hlenN := incNbrFlat_length hG
  constructor
  · refine List.ext_getElem (by omega) fun p hp _ => ?_
    obtain ⟨v, hv, r, hr, rfl⟩ := exists_vertex_slot hG (by omega : p < 2 * G.m)
    have hr' : r < (incEdgesPref G v G.m).length := by
      rw [incEdgesPref_full, incEdges_length]; exact hr
    rw [incEdgeFlat_getElem hv hr, ← list_getD_eq_getElem _ 0 hp]
    exact (hmap v hv r hr').1
  · refine List.ext_getElem (by omega) fun p hp _ => ?_
    obtain ⟨v, hv, r, hr, rfl⟩ := exists_vertex_slot hG (by omega : p < 2 * G.m)
    have hr' : r < (incEdgesPref G v G.m).length := by
      rw [incEdgesPref_full, incEdges_length]; exact hr
    rw [incNbrFlat_getElem hv hr, ← list_getD_eq_getElem _ 0 hp]
    have h2 := (hmap v hv r hr').2
    simpa [incNbrs, incEdgesPref_full] using h2

theorem fillIncidence_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillIncidence) :
    Meets w p f ((fillIncidenceSpec w).withCost fun G _ => 95 * G.m + 20) := by
  sep_enter G with hG hm2 h1
  sep_apply block_eq_iSup_inc adjEdge (2 * G.m)
  sep_apply block_eq_iSup_inc adjNbr (2 * G.m)
  have heLen : (edgeCells G.edges).length = 2 * G.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  let cL : ℕ → List ℕ := fun t =>
    (List.range G.n).map fun x => incStart G x + (incEdgesPref G x t).length
  have hcL0 : (List.range G.n).map (incStart G) = cL 0 := by
    refine List.ext_getElem (by simp [cL]) fun i hi _ => ?_
    simp [cL, incEdgesPref_zero]
  sep_for (fun j (st : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[e, G.m, cur, adjEdge, adjNbr, j, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      FillIncInv G j st.1 st.2.1,
      86 * (G.m - j) + 4,
      [Assn.list e (edgeCells G.edges), Assn.list cur (cL j),
       Assn.list adjEdge st.1, Assn.list adjNbr st.2.1]⟩) with ⟨ae, an, p0, u0, v0, pu0, pv0⟩
  · have hlt_m : j < G.edges.length := hhi
    have hu : (edgeCells G.edges)[j + j]'(by omega) = (G.edges[j]'hlt_m).1 := by
      rw [edgeCells_getElem_fst hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hv : (edgeCells G.edges)[j + j + 1]'(by omega) = (G.edges[j]'hlt_m).2 := by
      rw [edgeCells_getElem_snd hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hvalid := hG (G.edges[j]'hlt_m) (List.getElem_mem hlt_m)
    have hmu : G.IsMeeting {(G.edges[j]'hlt_m).1} j :=
      isMeeting_iff.mpr ⟨G.edges[j]'hlt_m, List.getElem?_eq_getElem hlt_m, Or.inl (Finset.mem_singleton_self _)⟩
    have hmv : G.IsMeeting {(G.edges[j]'hlt_m).2} j :=
      isMeeting_iff.mpr ⟨G.edges[j]'hlt_m, List.getElem?_eq_getElem hlt_m, Or.inr (Finset.mem_singleton_self _)⟩
    have hru := incEdgesPref_length_lt_of_meeting hhi hmu
    have hrv := incEdgesPref_length_lt_of_meeting hhi hmv
    have hpu_lt : incStart G (G.edges[j]'hlt_m).1 + (incEdgesPref G (G.edges[j]'hlt_m).1 j).length <
        2 * G.m := by
      have h1 := incStart_mono G (show (G.edges[j]'hlt_m).1 + 1 ≤ G.n by omega)
      rw [incStart_succ, incStart_n hG] at h1; omega
    have hpv_lt : incStart G (G.edges[j]'hlt_m).2 + (incEdgesPref G (G.edges[j]'hlt_m).2 j).length <
        2 * G.m := by
      have h1 := incStart_mono G (show (G.edges[j]'hlt_m).2 + 1 ≤ G.n by omega)
      rw [incStart_succ, incStart_n hG] at h1; omega
    have hcu_get : (cL j)[(G.edges[j]'hlt_m).1]'(by simp [cL]; exact hvalid.1) =
        incStart G (G.edges[j]'hlt_m).1 + (incEdgesPref G (G.edges[j]'hlt_m).1 j).length := by
      simp [cL]
    have hcv_get : ((cL j).set (G.edges[j]'hlt_m).1
        (incStart G (G.edges[j]'hlt_m).1 + (incEdgesPref G (G.edges[j]'hlt_m).1 j).length + 1))[
        (G.edges[j]'hlt_m).2]'(by simp [cL]; exact hvalid.2.1) =
        incStart G (G.edges[j]'hlt_m).2 + (incEdgesPref G (G.edges[j]'hlt_m).2 j).length := by
      rw [List.getElem_set_ne hvalid.2.2]; simp [cL]
    have hcLen : (cL j).length = G.n := by simp [cL]
    have haeLen : ae.length = 2 * G.m := hinv.2.1
    have hanLen : an.length = 2 * G.m := hinv.2.2.1
    have hnext_inv := fillInc_step_inv hG hhi hinv
    have hnext_cur := cur_step_list hG hhi
    sep_step; sep_step; sep_step; sep_step
    have hu_eq : u = (G.edges[j]'hlt_m).1 := by subst_vars; exact hu
    have hv_eq : v = (G.edges[j]'hlt_m).2 := by subst_vars; exact hv
    have hpu_eq : pu = incStart G (G.edges[j]'hlt_m).1 + (incEdgesPref G (G.edges[j]'hlt_m).1 j).length := by
      rw [hpu]; simp only [hu_eq, hcu_get]
    sep_step; sep_step; sep_step; sep_step
    have hpv_eq : pv = incStart G (G.edges[j]'hlt_m).2 + (incEdgesPref G (G.edges[j]'hlt_m).2 j).length := by
      rw [hpv]; simp only [hu_eq, hv_eq, hpu_eq, hcv_get]
    sep_run
    · simp only [hu_eq, hv_eq, hpu_eq, hpv_eq]; exact hnext_cur
    · simp only [hu_eq, hv_eq, hpu_eq, hpv_eq]; exact hnext_inv
  · have ⟨hae_eq, han_eq⟩ := fillInc_final_eq hG hinv
    have hcur_block : Assn.list cur (cL G.m) ≤ Assn.block cur G.n :=
      Assn.list_le_block (by simp [cL])
    sep_apply hcur_block
    sep_run
  · exact ⟨Nat.zero_le G.m, h, h_1, fun _ _ _ hr => by simp [incEdgesPref_zero] at hr⟩

/-! ### Module -/

/-- Module containing the degree-computation and undirected incidence CSR procedures. -/
def incidenceMod : Module String := ⟨[
  ("computeDegrees", fun _ => computeDegrees),
  ("buildIncOffsets", fun _ => buildIncOffsets),
  ("fillIncidence", fun _ => fillIncidence)
]⟩

theorem incidenceMod_noRand : incidenceMod.NoRand := by
  unfold incidenceMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact fun _ => computeDegrees_noRand
  · exact fun _ => buildIncOffsets_noRand
  · exact fun _ => fillIncidence_noRand

end Arboricity.Full
