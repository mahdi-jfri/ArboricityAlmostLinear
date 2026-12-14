module

public import Arboricity.Choose.ProgDfsTree
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency

/-!
# Iterative stack DFS for one color (`dfsColor`)

This file implements and verifies `dfsColor`, the iterative stack DFS used by Algorithm 2
(`Choose`, proof of Theorem 6: "In each color, DFS and one pass through the array take `O(n)`
time"). Given the per-color adjacency arrays `progColorAdj G c k`, a color index `ci < k` whose
edge set `F = progColorEdges G c (ci + 1)` is a spanning tree on `0, …, G.n - 1`, and a root
`r < G.n`, `dfsColor` writes the exact preorder `dfsOrder G F r` (`Arboricity/Choose/Defs.lean`)
into `ord[0 .. G.n - 1]` using timestamped visited flags `vis` (avoiding per-color re-zeroing),
in `O(n + degSum_ci)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Degree-sum identity for one color -/

/-- Total directed-edge degree of color `ci` in `progColorAdj G c k`. -/
def colorDegSum (adj : ℕ → List ℕ) (n ci : ℕ) : ℕ :=
  start adj ((ci + 1) * n) - start adj (ci * n)

theorem start_add_eq (adj : ℕ → List ℕ) (a b : ℕ) :
    start adj (a + b) = start adj a + ((List.range b).map fun v => (adj (a + v)).length).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, start_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp [Nat.add_assoc]

theorem colorDegSum_eq_sum (adj : ℕ → List ℕ) (n ci : ℕ) :
    colorDegSum adj n ci = ((List.range n).map fun v => (adj (ci * n + v)).length).sum := by
  unfold colorDegSum
  have hmul : (ci + 1) * n = ci * n + n := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul, start_add_eq]
  omega

theorem colorDegSum_eq_incidentEdges {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ)
    {k ci : ℕ} (hci : ci < k) :
    colorDegSum (progColorAdj G c k) G.n ci =
      ((List.range G.n).map fun v =>
        (incidentEdges G (progColorEdges G c (ci + 1)) v).length).sum := by
  rw [colorDegSum_eq_sum]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  have hvlt : v < G.n := List.mem_range.mp hv
  rw [progColorAdj_eq_incidentEdges_snd hG c hci hvlt, List.length_map]

theorem sum_colorDegSum (adj : ℕ → List ℕ) (n k : ℕ) :
    ((List.range k).map fun ci => colorDegSum adj n ci).sum = start adj (k * n) := by
  induction k with
  | zero => simp [start_zero]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton, colorDegSum]
    have hmono : start adj (k * n) ≤ start adj ((k + 1) * n) :=
      start_mono adj (Nat.mul_le_mul_right n (Nat.le_succ k))
    omega

/-! ### Pure memory invariant for `dfsColor` -/

/-- Pure invariant relating the in-memory arrays `(visL, ordBuf, stkVBuf, stkPBuf)` of `dfsColor`
to the abstract DFS state `(ord, frames)`. -/
private structure DfsMemInv (G : Multigraph) (c : ℕ → ℕ) (k ci r : ℕ)
    (ord : List ℕ) (frames : List ProgDfsFrame)
    (visL ordBuf stkVBuf stkPBuf : List ℕ) : Prop where
  stack_inv : ProgDfsStackInv G (progColorEdges G c (ci + 1)) r ord frames
  vis_len : visL.length = G.n
  ordBuf_len : ordBuf.length = G.n
  stkV_len : stkVBuf.length = G.n
  stkP_len : stkPBuf.length = G.n
  vis_le : ∀ v < G.n, visL.getD v 0 ≤ ci + 1
  vis_eq : ∀ v < G.n, visL.getD v 0 = ci + 1 ↔ v ∈ ord
  ord_prefix : ordBuf.take ord.length = ord
  stkV_match : ∀ i (hi : i < frames.length),
    stkVBuf.getD i 0 = (frames.reverse[i]'(by simpa using hi)).u
  stkP_match : ∀ i (hi : i < frames.length),
    let fr := frames.reverse[i]'(by simpa using hi)
    stkPBuf.getD i 0 = start (progColorAdj G c k) (ci * G.n + fr.u) + fr.idx

private theorem take_set_append {xs pref : List ℕ} {v : ℕ}
    (hpref : xs.take pref.length = pref) (hlen : pref.length < xs.length) :
    (xs.set pref.length v).take (pref.length + 1) = pref ++ [v] := by
  have h1 : (xs.set pref.length v).take (pref.length + 1) =
      (xs.set pref.length v).take pref.length ++ [(xs.set pref.length v)[pref.length]'(by simpa)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa)]; simp
  rw [h1, List.take_set_of_le le_rfl, hpref, List.getElem_set_self]

private theorem dfsMemInv_init {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci r : ℕ}
    (_hci : ci < k) (hr : r < G.n) (hF : IsSpanningTree G (progColorEdges G c (ci + 1)))
    {visL ordBuf stkVBuf stkPBuf : List ℕ}
    (hvl : visL.length = G.n) (hol : ordBuf.length = G.n)
    (hsvl : stkVBuf.length = G.n) (hspl : stkPBuf.length = G.n)
    (hvis0 : ∀ v < G.n, visL.getD v 0 ≤ ci) :
    DfsMemInv G c k ci r [r] [⟨r, [], 0⟩]
      (visL.set r (ci + 1)) (ordBuf.set 0 r) (stkVBuf.set 0 r)
      (stkPBuf.set 0 (start (progColorAdj G c k) (ci * G.n + r))) := by
  have hinit := (dfsStack_init hG hF hr).1
  refine ⟨hinit, by simp [hvl], by simp [hol], by simp [hsvl], by simp [hspl], ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hvr : v = r
    · subst hvr; rw [List.getD_eq_getElem _ 0 (by simp [hvl]; exact hr), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ 0 (by simp [hvl]; exact hv),
        List.getElem_set_ne (Ne.symm hvr), ← List.getD_eq_getElem _ 0 (by omega)]
      have := hvis0 v hv; omega
  · intro v hv
    by_cases hvr : v = r
    · subst hvr
      rw [List.getD_eq_getElem _ 0 (by simp [hvl]; exact hr), List.getElem_set_self]
      simp
    · rw [List.getD_eq_getElem _ 0 (by simp [hvl]; exact hv),
        List.getElem_set_ne (Ne.symm hvr), ← List.getD_eq_getElem _ 0 (by omega)]
      have := hvis0 v hv
      simp only [List.mem_singleton]
      omega
  · simpa using take_set_append (xs := ordBuf) (pref := []) rfl (by simp; omega) (v := r)
  · intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    rw [List.getD_eq_getElem _ 0 (by simp [hsvl]; omega), List.getElem_set_self]
    rfl
  · intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    rw [List.getD_eq_getElem _ 0 (by simp [hspl]; omega), List.getElem_set_self]
    simp

private theorem dfsMemInv_skip {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci r : ℕ}
    (_hci : ci < k) (hr : r < G.n) (hF : IsSpanningTree G (progColorEdges G c (ci + 1)))
    {ord : List ℕ} {fr : ProgDfsFrame} {rest : List ProgDfsFrame}
    {visL ordBuf stkVBuf stkPBuf : List ℕ}
    (hm : DfsMemInv G c k ci r ord (fr :: rest) visL ordBuf stkVBuf stkPBuf)
    (hidx : fr.idx < (incidentEdges G (progColorEdges G c (ci + 1)) fr.u).length)
    (hvis : ((incidentEdges G (progColorEdges G c (ci + 1)) fr.u)[fr.idx]'hidx).2 ∈ ord) :
    let fr' : ProgDfsFrame := ⟨fr.u, fr.path, fr.idx + 1⟩
    DfsMemInv G c k ci r ord (fr' :: rest) visL ordBuf stkVBuf
      (stkPBuf.set rest.length (start (progColorAdj G c k) (ci * G.n + fr.u) + fr.idx + 1)) ∧
    dfsPotential G (progColorEdges G c (ci + 1)) (fr' :: rest) + 1 =
      dfsPotential G (progColorEdges G c (ci + 1)) (fr :: rest) := by
  intro fr'
  obtain ⟨hstep, hpot⟩ := dfsStack_step_skip hG hF hr hm.stack_inv hidx hvis
  have hflen := hm.stack_inv.frames_length_le hG hF hr
  simp only [List.length_cons] at hflen
  have hstkP_len := hm.stkP_len
  refine ⟨⟨hstep, hm.vis_len, hm.ordBuf_len, hm.stkV_len, by simp [hstkP_len],
    hm.vis_le, hm.vis_eq, hm.ord_prefix, ?_, ?_⟩, hpot⟩
  · intro i hi
    have hi' : i < (fr :: rest).length := by simpa using hi
    have hprev := hm.stkV_match i hi'
    rw [hprev]
    simp only [List.reverse_cons]
    by_cases hir : i < rest.length
    · rw [List.getElem_append_left (by simpa), List.getElem_append_left (by simpa)]
    · have hieq : i = rest.length := by simp at hi; omega
      subst hieq
      simp [fr']
  · intro i hi
    have hi' : i < (fr :: rest).length := by simpa using hi
    simp only [List.reverse_cons]
    by_cases hir : i < rest.length
    · rw [List.getD_eq_getElem _ 0 (by simp [hstkP_len]; omega),
        List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
      have hprev := hm.stkP_match i hi'
      simp only [List.reverse_cons] at hprev
      rw [List.getElem_append_left (by simpa using hir)] at hprev ⊢
      exact hprev
    · have hieq : i = rest.length := by simp at hi; omega
      subst hieq
      rw [List.getD_eq_getElem _ 0 (by simp [hstkP_len]; omega), List.getElem_set_self]
      simp [fr', Nat.add_assoc]

private theorem dfsMemInv_push {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci r : ℕ}
    (_hci : ci < k) (hr : r < G.n) (hF : IsSpanningTree G (progColorEdges G c (ci + 1)))
    {ord : List ℕ} {fr : ProgDfsFrame} {rest : List ProgDfsFrame}
    {visL ordBuf stkVBuf stkPBuf : List ℕ}
    (hm : DfsMemInv G c k ci r ord (fr :: rest) visL ordBuf stkVBuf stkPBuf)
    (hidx : fr.idx < (incidentEdges G (progColorEdges G c (ci + 1)) fr.u).length)
    (hunvis : ((incidentEdges G (progColorEdges G c (ci + 1)) fr.u)[fr.idx]'hidx).2 ∉ ord) :
    let p := (incidentEdges G (progColorEdges G c (ci + 1)) fr.u)[fr.idx]'hidx
    let frAdv : ProgDfsFrame := ⟨fr.u, fr.path, fr.idx + 1⟩
    let frChild : ProgDfsFrame := ⟨p.2, fr.path ++ [p], 0⟩
    DfsMemInv G c k ci r (ord ++ [p.2]) (frChild :: frAdv :: rest)
      (visL.set p.2 (ci + 1)) (ordBuf.set ord.length p.2)
      (stkVBuf.set (rest.length + 1) p.2)
      ((stkPBuf.set rest.length (start (progColorAdj G c k) (ci * G.n + fr.u) + fr.idx + 1)).set
        (rest.length + 1) (start (progColorAdj G c k) (ci * G.n + p.2))) ∧
    dfsPotential G (progColorEdges G c (ci + 1)) (frChild :: frAdv :: rest) + 1 =
      dfsPotential G (progColorEdges G c (ci + 1)) (fr :: rest) := by
  intro p frAdv frChild
  obtain ⟨hstep, hpot, hv_lt⟩ := dfsStack_step_push hG hF hr hm.stack_inv hidx hunvis
  have hflen := hstep.frames_length_le hG hF hr
  have holen := hstep.ord_length_le hG hF hr
  simp only [List.length_cons, List.length_append, List.length_nil] at hflen holen
  have hvis_len := hm.vis_len
  have hord_len := hm.ordBuf_len
  have hstkV_len := hm.stkV_len
  have hstkP_len := hm.stkP_len
  have hv_lt' : p.2 < G.n := hv_lt
  refine ⟨⟨hstep, by simp [hvis_len], by simp [hord_len], by simp [hstkV_len],
    by simp [hstkP_len], ?_, ?_, ?_, ?_, ?_⟩, hpot⟩
  · intro v hv
    by_cases hvp : v = p.2
    · subst hvp; rw [List.getD_eq_getElem _ 0 (by simp [hvis_len]; exact hv_lt'), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ 0 (by simp [hvis_len]; exact hv),
        List.getElem_set_ne (Ne.symm hvp), ← List.getD_eq_getElem _ 0 (by omega)]
      exact hm.vis_le v hv
  · intro v hv
    by_cases hvp : v = p.2
    · subst hvp
      rw [List.getD_eq_getElem _ 0 (by simp [hvis_len]; exact hv_lt'), List.getElem_set_self]
      simp
    · rw [List.getD_eq_getElem _ 0 (by simp [hvis_len]; exact hv),
        List.getElem_set_ne (Ne.symm hvp), ← List.getD_eq_getElem _ 0 (by omega)]
      simp only [List.mem_append, List.mem_singleton, hvp, or_false]
      exact hm.vis_eq v hv
  · rw [List.length_append, List.length_singleton]
    exact take_set_append hm.ord_prefix (by omega)
  · intro i hi
    simp only [List.reverse_cons]
    by_cases hir : i < rest.length
    · rw [List.getD_eq_getElem _ 0 (by simp [hstkV_len]; omega),
        List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
      have hprev := hm.stkV_match i (by simp; omega)
      simp only [List.reverse_cons] at hprev
      rw [List.getElem_append_left (by simpa using hir)] at hprev
      rw [hprev, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using hir)]
    · by_cases hi1 : i = rest.length
      · subst hi1
        rw [List.getD_eq_getElem _ 0 (by simp [hstkV_len]; omega),
          List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
        have hprev := hm.stkV_match rest.length (by simp)
        simp only [List.reverse_cons] at hprev
        rw [List.getElem_append_right (by simp)] at hprev
        simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton] at hprev
        rw [hprev, List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp [frAdv]
      · have hi2 : i = rest.length + 1 := by simp at hi; omega
        subst hi2
        rw [List.getD_eq_getElem _ 0 (by simp [hstkV_len]; omega), List.getElem_set_self]
        rw [List.getElem_append_right (by simp)]
        simp [frChild]
  · intro i hi
    simp only [List.reverse_cons]
    by_cases hir : i < rest.length
    · rw [List.getD_eq_getElem _ 0 (by simp [hstkP_len]; omega),
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        ← List.getD_eq_getElem _ 0 (by omega)]
      have hprev := hm.stkP_match i (by simp; omega)
      simp only [List.reverse_cons] at hprev
      rw [List.getElem_append_left (by simpa using hir)] at hprev
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using hir)]
      exact hprev
    · by_cases hi1 : i = rest.length
      · subst hi1
        rw [List.getD_eq_getElem _ 0 (by simp [hstkP_len]; omega),
          List.getElem_set_ne (by omega), List.getElem_set_self]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp [frAdv, Nat.add_assoc]
      · have hi2 : i = rest.length + 1 := by simp at hi; omega
        subst hi2
        rw [List.getD_eq_getElem _ 0 (by simp [hstkP_len]; omega), List.getElem_set_self]
        rw [List.getElem_append_right (by simp)]
        simp [frChild]

private theorem dfsMemInv_pop {G : Multigraph} {c : ℕ → ℕ} {k ci r : ℕ}
    {ord : List ℕ} {fr : ProgDfsFrame} {rest : List ProgDfsFrame}
    {visL ordBuf stkVBuf stkPBuf : List ℕ}
    (hm : DfsMemInv G c k ci r ord (fr :: rest) visL ordBuf stkVBuf stkPBuf)
    (hd : fr.idx = (incidentEdges G (progColorEdges G c (ci + 1)) fr.u).length) :
    DfsMemInv G c k ci r ord rest visL ordBuf stkVBuf stkPBuf ∧
    dfsPotential G (progColorEdges G c (ci + 1)) rest + 1 =
      dfsPotential G (progColorEdges G c (ci + 1)) (fr :: rest) := by
  obtain ⟨hstep, hpot⟩ := dfsStack_step_pop hm.stack_inv hd
  refine ⟨⟨hstep, hm.vis_len, hm.ordBuf_len, hm.stkV_len, hm.stkP_len,
    hm.vis_le, hm.vis_eq, hm.ord_prefix, ?_, ?_⟩, hpot⟩
  · intro i hi
    have hprev := hm.stkV_match i (by simp; omega)
    simp only [List.reverse_cons] at hprev
    rw [List.getElem_append_left (by simpa using hi)] at hprev
    exact hprev
  · intro i hi
    have hprev := hm.stkP_match i (by simp; omega)
    simp only [List.reverse_cons] at hprev
    rw [List.getElem_append_left (by simpa using hi)] at hprev
    exact hprev

/-! ### `dfsColor` procedure and proof -/

/-- Run iterative stack DFS from `r` in color `ci` (`0 ≤ ci < k`), writing `dfsOrder G F r`
into `ord[0 .. n - 1]`. Uses timestamp `ci + 1` in `vis[0 .. n - 1]`. Returns `n`. -/
wram_def dfsColor (off, nbr, n, ci, r, vis, ord, stkV, stkP) {
  stamp := ci + 1
  base := ci * n
  mem[vis + r] := stamp
  mem[ord] := r
  ordLen := 1
  mem[stkV] := r
  mem[stkP] := mem[off + (base + r)]
  sp := 1
  while 0 < sp {
    top := sp - 1
    u := mem[stkV + top]
    p := mem[stkP + top]
    hi := mem[off + (base + u + 1)]
    if p < hi {
      mem[stkP + top] := p + 1
      v := mem[nbr + p]
      if mem[vis + v] < stamp {
        mem[vis + v] := stamp
        mem[ord + ordLen] := v
        ordLen := ordLen + 1
        mem[stkV + sp] := v
        mem[stkP + sp] := mem[off + (base + v)]
        sp := sp + 1
      }
    } else {
      sp := top
    }
  }
  return ordLen
}

/-- Named input tuple for `dfsColorSpec`. -/
structure ProgDfsArgs where
  G : Multigraph
  c : ℕ → ℕ
  k : ℕ
  ci : ℕ
  r : ℕ
  visL : List ℕ
  ordBuf : List ℕ
  stkVBuf : List ℕ
  stkPBuf : List ℕ

/-- Specification of `dfsColor` without cost. -/
def dfsColorSpec (w : ℕ) : Spec ProgDfsArgs where
  pre := fun x args =>
    ⨆ (off : ℕ) (nbr : ℕ) (vis : ℕ) (ord : ℕ) (stkV : ℕ) (stkP : ℕ),
      ⌜args = [off, nbr, x.G.n, x.ci, x.r, vis, ord, stkV, stkP] ∧
        x.G.IsValid ∧ x.ci < x.k ∧ x.r < x.G.n ∧
        IsSpanningTree x.G (progColorEdges x.G x.c (x.ci + 1)) ∧
        x.visL.length = x.G.n ∧ (∀ v < x.G.n, x.visL.getD v 0 ≤ x.ci) ∧
        x.ordBuf.length = x.G.n ∧ x.stkVBuf.length = x.G.n ∧ x.stkPBuf.length = x.G.n ∧
        x.k * x.G.n + x.k + 2 * x.G.m + 4 < 2 ^ w ∧
        off + x.k * x.G.n + 1 < 2 ^ w ∧
        nbr + 2 * x.G.m < 2 ^ w ∧
        vis + x.G.n < 2 ^ w ∧ ord + x.G.n < 2 ^ w ∧
        stkV + x.G.n < 2 ^ w ∧ stkP + x.G.n < 2 ^ w⌝ *
      Assn.adj off nbr (x.k * x.G.n) (progColorAdj x.G x.c x.k) *
      Assn.list vis x.visL *
      Assn.list ord x.ordBuf *
      Assn.list stkV x.stkVBuf *
      Assn.list stkP x.stkPBuf
  post := fun x args v =>
    ⨆ (off : ℕ) (nbr : ℕ) (vis : ℕ) (ord : ℕ) (stkV : ℕ) (stkP : ℕ)
      (visL' : List ℕ) (stkVBuf' : List ℕ) (stkPBuf' : List ℕ),
      ⌜args = [off, nbr, x.G.n, x.ci, x.r, vis, ord, stkV, stkP] ∧
        v = x.G.n ∧
        visL'.length = x.G.n ∧ (∀ u < x.G.n, visL'.getD u 0 ≤ x.ci + 1) ∧
        stkVBuf'.length = x.G.n ∧ stkPBuf'.length = x.G.n⌝ *
      Assn.adj off nbr (x.k * x.G.n) (progColorAdj x.G x.c x.k) *
      Assn.list vis visL' *
      Assn.list ord (dfsOrder x.G (progColorEdges x.G x.c (x.ci + 1)) x.r) *
      Assn.list stkV stkVBuf' *
      Assn.list stkP stkPBuf'

/-- Cost of `dfsColor` on color `ci`. -/
def dfsColorCost (G : Multigraph) (c : ℕ → ℕ) (k ci : ℕ) : ℕ :=
  130 * (G.n + colorDegSum (progColorAdj G c k) G.n ci) + 80

private theorem start_lt_bound {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ) {k u : ℕ}
    (hu : u ≤ k * G.n) :
    start (progColorAdj G c k) u ≤ 2 * G.m := by
  have h1 := start_mono (progColorAdj G c k) hu
  have h2 : start (progColorAdj G c k) (k * G.n) = (progColorDirEdges G c k).length :=
    start_adjOf_eq (fun x hx => (progColorDirEdges_bounds hG c k x hx).1)
  have h3 := progColorDirEdges_length_le G c k
  omega

theorem dfsColor_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some dfsColor) :
    Meets w p f ((dfsColorSpec w).withCost fun x _ => dfsColorCost x.G x.c x.k x.ci) := by
  sep_enter ⟨G, c, k, ci, r, visL₀, ordBuf₀, stkVBuf₀, stkPBuf₀⟩
    with hG hci hr hF hvl₀ hvis₀ hol₀ hsvl₀ hspl₀ hbig hoff hnbr hvisA hordA hstkVA hstkPA
  set adj := progColorAdj G c k
  set F := progColorEdges G c (ci + 1)
  have hbase_le : ci * G.n + G.n ≤ k * G.n := by
    have : ci * G.n + G.n = (ci + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]
    rw [this]; exact Nat.mul_le_mul_right G.n (by omega)
  have hbase_w : ci * G.n < 2 ^ w := by omega
  have hoff_len : (offsets (k * G.n) adj).length = k * G.n + 1 := length_offsets _ _
  have htar_len : (targets (k * G.n) adj).length = start adj (k * G.n) := length_targets _ _
  have htar_le : start adj (k * G.n) ≤ 2 * G.m := start_lt_bound hG c le_rfl
  sep_apply (adj_eq off nbr (k * G.n) adj).symm
  -- Step through the 8 initialization statements before the `while` loop
  have hOffR : (offsets (k * G.n) adj)[ci * G.n + r]'(by rw [hoff_len]; omega) =
      start adj (ci * G.n + r) := by
    rw [← List.getD_eq_getElem _ _ (by rw [hoff_len]; omega), offsets_getD adj (by omega)]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hinitMem := dfsMemInv_init hG hci hr hF hvl₀ hol₀ hsvl₀ hspl₀ hvis₀
  have hinitPot : dfsPotential G F [⟨r, [], 0⟩] = G.n + colorDegSum adj G.n ci := by
    rw [(dfsStack_init hG hF hr).2, colorDegSum_eq_incidentEdges hG c hci]
  -- Run the `while 0 < sp` loop using a flat tuple index so `sep_entail` never confuses projections
  sep_while
    (fun (st : List ℕ × List ProgDfsFrame × List ℕ × List ℕ × List ℕ × List ℕ ×
        ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let (ordL, frames, visL, ordBuf, stkVBuf, stkPBuf, top₀, u₀, p₀, hi₀, v₀) := st
      ⟨[off, nbr, G.n, ci, r, vis, ord, stkV, stkP, ci + 1, ci * G.n,
        ordL.length, frames.length, top₀, u₀, p₀, hi₀, v₀],
       DfsMemInv G c k ci r ordL frames visL ordBuf stkVBuf stkPBuf,
       130 * (dfsPotential G F frames : ℤ) + 15,
       [Assn.list off (offsets (k * G.n) adj),
        Assn.list nbr (targets (k * G.n) adj),
        Assn.list vis visL,
        Assn.list ord ordBuf,
        Assn.list stkV stkVBuf,
        Assn.list stkP stkPBuf]⟩)
    (fun st => dfsPotential G F st.2.1)
    from ([r], [⟨r, [], 0⟩], visL₀.set r (ci + 1), ordBuf₀.set 0 r,
          stkVBuf₀.set 0 r, stkPBuf₀.set 0 (start adj (ci * G.n + r)), 0, 0, 0, 0, 0)
    with ⟨ordL, frames, visL, ordBuf, stkVBuf, stkPBuf, top₀, u₀, p₀, hi₀, v₀⟩
  · -- Loop body: `0 < frames.length`
    cases hfr : frames with
    | nil => rw [hfr] at hcond; simp at hcond
    | cons fr rest =>
      subst hfr
      have hm : DfsMemInv G c k ci r ordL (fr :: rest) visL ordBuf stkVBuf stkPBuf := hinv
      have hok := hm.stack_inv.frames_ok fr (List.mem_cons_self ..)
      have hflen := hm.stack_inv.frames_length_le hG hF hr
      have holen := hm.stack_inv.ord_length_le hG hF hr
      simp only [List.length_cons] at hflen
      have htop_lt : rest.length < G.n := by omega
      have hvu_eq : stkVBuf[rest.length]'(by rw [hm.stkV_len]; exact htop_lt) = fr.u := by
        rw [← List.getD_eq_getElem _ _ (by rw [hm.stkV_len]; exact htop_lt)]
        have := hm.stkV_match rest.length (by simp)
        simpa [List.reverse_cons] using this
      have hpu_eq : stkPBuf[rest.length]'(by rw [hm.stkP_len]; exact htop_lt) =
          start adj (ci * G.n + fr.u) + fr.idx := by
        rw [← List.getD_eq_getElem _ _ (by rw [hm.stkP_len]; exact htop_lt)]
        have := hm.stkP_match rest.length (by simp)
        simpa [List.reverse_cons] using this
      have hadj_eq : adj (ci * G.n + fr.u) = (incidentEdges G F fr.u).map Prod.snd :=
        progColorAdj_eq_incidentEdges_snd hG c hci hok.u_lt
      have hdeg_eq : (adj (ci * G.n + fr.u)).length = (incidentEdges G F fr.u).length := by
        rw [hadj_eq, List.length_map]
      have hu_lt : fr.u < G.n := hok.u_lt
      have hOffHi : (offsets (k * G.n) adj)[ci * G.n + fr.u + 1]'(by rw [hoff_len]; omega) =
          start adj (ci * G.n + fr.u) + (incidentEdges G F fr.u).length := by
        rw [← List.getD_eq_getElem _ 0 (by rw [hoff_len]; omega),
          offsets_getD adj (by omega), start_succ, hdeg_eq]
      have hst_le : start adj (ci * G.n + fr.u + 1) ≤ 2 * G.m :=
        start_lt_bound hG c (by omega)
      have hst_succ := start_succ adj (ci * G.n + fr.u)
      have hVisLen := hm.vis_len
      have hOrdLen := hm.ordBuf_len
      have hStkVLen := hm.stkV_len
      have hStkPLen := hm.stkP_len
      -- Step `top`, `u`, `p`, `hi`, and `if p < hi`
      sep_step; sep_step; sep_step; sep_step; sep_step
      · -- Branch `p < hi`: scan next neighbor `v`
        have hu_eq' : u = fr.u := hu.trans hvu_eq
        have hp_eq' : p_1 = start adj (ci * G.n + fr.u) + fr.idx := hp_1.trans hpu_eq
        have hhi_eq' : hi = start adj (ci * G.n + fr.u) + (incidentEdges G F fr.u).length := by
          rw [hhi]; simp only [hu_eq']; exact hOffHi
        have hidx : fr.idx < (incidentEdges G F fr.u).length := by
          rw [hp_eq', hhi_eq'] at hcond_1; omega
        have hp_lt_tar : start adj (ci * G.n + fr.u) + fr.idx < (targets (k * G.n) adj).length := by
          rw [htar_len]
          have h1 := start_mono adj (show ci * G.n + fr.u + 1 ≤ k * G.n by omega)
          rw [start_succ, hdeg_eq] at h1; omega
        have hNbrV : (targets (k * G.n) adj)[start adj (ci * G.n + fr.u) + fr.idx]'hp_lt_tar =
            ((incidentEdges G F fr.u)[fr.idx]'hidx).2 := by
          rw [← List.getD_eq_getElem _ 0 hp_lt_tar,
            targets_getD (by omega) (by rw [hdeg_eq]; exact hidx),
            List.getD_eq_getElem _ 0 (by rw [hdeg_eq]; exact hidx)]
          simp [hadj_eq]
        have hv_lt : ((incidentEdges G F fr.u)[fr.idx]'hidx).2 < G.n := by
          obtain ⟨-, hj⟩ := (mem_incidentEdges_iff hG hF.1).mp (List.getElem_mem hidx)
          exact (joins_lt_and_ne hG hj).2.2.1
        have hp1_w : start adj (ci * G.n + fr.u) + fr.idx + 1 < 2 ^ w := by omega
        -- Step store `stkP[top]`, load `v`, and `if vis[v] < stamp`
        rw [hp_eq'] at *
        sep_step; sep_step; sep_step
        · -- `vis[v] < stamp` -> unvisited child: push child frame!
          have hv_eq' : v = ((incidentEdges G F fr.u)[fr.idx]'hidx).2 := hv.trans hNbrV
          have hunvis : ((incidentEdges G F fr.u)[fr.idx]'hidx).2 ∉ ordL := by
            intro hmem
            have heq := (hm.vis_eq _ hv_lt).mpr hmem
            rw [List.getD_eq_getElem _ 0 (by rw [hVisLen]; exact hv_lt)] at heq
            simp only [hv_eq'] at hcond_2
            omega
          obtain ⟨hmNext, hpotNext⟩ := dfsMemInv_push hG hci hr hF hm hidx hunvis
          have hNextFLen := hmNext.stack_inv.frames_length_le hG hF hr
          have hNextOLen := hmNext.stack_inv.ord_length_le hG hF hr
          simp only [List.length_cons, List.length_append, List.length_nil] at hNextFLen hNextOLen
          have hOffV : (offsets (k * G.n) adj)[ci * G.n + ((incidentEdges G F fr.u)[fr.idx]'hidx).2]'(by
              rw [hoff_len]; omega) =
              start adj (ci * G.n + ((incidentEdges G F fr.u)[fr.idx]'hidx).2) := by
            rw [← List.getD_eq_getElem _ 0 (by rw [hoff_len]; omega), offsets_getD adj (by omega)]
          have hstV_le : start adj (ci * G.n + ((incidentEdges G F fr.u)[fr.idx]'hidx).2) ≤ 2 * G.m :=
            start_lt_bound hG c (by omega)
          have hordLt : ordL.length < ordBuf.length := by omega
          have hspLt : rest.length + 1 < stkVBuf.length := by omega
          have hspLtP : rest.length + 1 < stkPBuf.length := by omega
          rw [hv_eq'] at *
          sep_run
          sep_exists (ordL ++ [((incidentEdges G F fr.u)[fr.idx]'hidx).2],
            ⟨((incidentEdges G F fr.u)[fr.idx]'hidx).2,
              fr.path ++ [(incidentEdges G F fr.u)[fr.idx]'hidx], 0⟩ ::
              ⟨fr.u, fr.path, fr.idx + 1⟩ :: rest,
            visL.set ((incidentEdges G F fr.u)[fr.idx]'hidx).2 (ci + 1),
            ordBuf.set ordL.length ((incidentEdges G F fr.u)[fr.idx]'hidx).2,
            stkVBuf.set (rest.length + 1) ((incidentEdges G F fr.u)[fr.idx]'hidx).2,
            (stkPBuf.set rest.length (start adj (ci * G.n + fr.u) + fr.idx + 1)).set
              (rest.length + 1) (start adj (ci * G.n + ((incidentEdges G F fr.u)[fr.idx]'hidx).2)),
            rest.length, u, start adj (ci * G.n + fr.u) + fr.idx, hi,
            ((incidentEdges G F fr.u)[fr.idx]'hidx).2)
          · dsimp only [F] at hpotNext ⊢; omega
          · dsimp only [F] at hpotNext ⊢; omega
        · -- `¬ (vis[v] < stamp)` -> already visited (parent): skip!
          have hv_eq' : v = ((incidentEdges G F fr.u)[fr.idx]'hidx).2 := hv.trans hNbrV
          have hvis : ((incidentEdges G F fr.u)[fr.idx]'hidx).2 ∈ ordL := by
            have hle := hm.vis_le _ hv_lt
            rw [List.getD_eq_getElem _ 0 (by rw [hVisLen]; exact hv_lt)] at hle
            simp only [hv_eq'] at hcond_2
            exact (hm.vis_eq _ hv_lt).mp (by
              rw [List.getD_eq_getElem _ 0 (by rw [hVisLen]; exact hv_lt)]; omega)
          obtain ⟨hmNext, hpotNext⟩ := dfsMemInv_skip hG hci hr hF hm hidx hvis
          sep_run
          sep_exists (ordL, ⟨fr.u, fr.path, fr.idx + 1⟩ :: rest, visL, ordBuf, stkVBuf,
            stkPBuf.set rest.length (start adj (ci * G.n + fr.u) + fr.idx + 1),
            rest.length, u, start adj (ci * G.n + fr.u) + fr.idx, hi, v)
          · dsimp only [F] at hpotNext ⊢; omega
          · dsimp only [F] at hpotNext ⊢; omega
      · -- Branch `¬ (p < hi)`: pop frame!
        have hu_eq' : u = fr.u := hu.trans hvu_eq
        have hp_eq' : p_1 = start adj (ci * G.n + fr.u) + fr.idx := hp_1.trans hpu_eq
        have hhi_eq' : hi = start adj (ci * G.n + fr.u) + (incidentEdges G F fr.u).length := by
          rw [hhi]; simp only [hu_eq']; exact hOffHi
        have hd : fr.idx = (incidentEdges G F fr.u).length := by
          rw [hp_eq', hhi_eq'] at hcond_1
          have := hok.idx_le
          dsimp only [F] at hcond_1 ⊢; omega
        obtain ⟨hmNext, hpotNext⟩ := dfsMemInv_pop hm hd
        sep_run
        · dsimp only [F] at hpotNext ⊢; omega
        · dsimp only [F] at hpotNext ⊢; omega
  · -- Loop exit: `frames.length = 0` -> `frames = []` -> `ordL = dfsOrder G F r`!
    have hfrNil : frames = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hfrNil
    have hm : DfsMemInv G c k ci r ordL [] visL ordBuf stkVBuf stkPBuf := hinv
    have hordEq : ordL = dfsOrder G F r := dfsStack_done hm.stack_inv
    have hordLen : ordL.length = G.n := hordEq ▸ dfsOrder_length hG hF hr
    have hbufEq : ordBuf = dfsOrder G F r := by
      have hp := hm.ord_prefix
      rw [hordLen, ← hm.ordBuf_len, List.take_length] at hp
      exact hp.trans hordEq
    rw [hordLen, hbufEq]
    sep_apply adj_eq off nbr (k * G.n) adj
    sep_run
    · exact hm.vis_len
    · exact hm.vis_le
    · exact hm.stkV_len
    · exact hm.stkP_len
  · -- Loop entry entailment
    rw [hinitPot]
    unfold dfsColorCost
    dsimp only [adj]; omega

/-- Module containing `dfsColor`. -/
def dfsMod : Module String :=
  ⟨[("dfsColor", fun _ => dfsColor)]⟩

end Arboricity.Choose
