module

public import Arboricity.Star.ProgRecoverPasses
public import WordRAM.Std.Array

/-!
# Star insertion, Step 4b: color recovery (`recoverVertex` and `recoverColors`)

This file implements and verifies the color recovery phase of Step 4 of Theorem 3
(Section 3.5):

> For color recovery, allocate one boolean array of size `k < m`, initialized to false, in `O(m)`
> time. This array marks colors taken at the current vertex. At each vertex `v` with `d ≥ 1`
> outgoing accepted edges, make three passes over its outgoing list. First, give each old edge that
> kept its original tail its old color, and mark that color. Second, for each remaining old edge
> whose old color is unmarked, give it that color and mark that color. Third, scan colors upward
> from `1`, giving each still uncolored edge the next unmarked color and marking that color. Then
> clear only the colors marked at `v`. ... Because at most `d` colors are marked or assigned at
> `v`, the scan checks at most `d` colors. So vertex `v` takes `O(d)` time, and all vertices
> together take `O(m)` time.

## Contents
* `recoverVertex`: runs `recoverPass1`, `recoverPass2`, `recoverPass3`, and `recoverClear` at a
  single vertex `v` in `O(d + 1)` time, restoring the boolean array `used` to all zeros.
* `recoverColors`: initializes `cOut` (size `m`) and `used` (size `k < m`) to zero and calls
  `recoverVertex` on every vertex in `nonemptyTails H t`, producing
  `(List.range H.m).map (recoverColor H k r c t)` in `O(m + 1)` time.
* `recoverColorMod`: `Module String` bundling `scanNextUnmarked`, the four passes, `recoverVertex`,
  and `recoverColors`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Per-vertex color recovery: `recoverVertex` -/

/-- Run Passes 1, 2, 3, and 4 (clearing) at vertex `v`. -/
wram_def recoverVertex (p1 p2 p3 clr : ℕ)
    (offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v) {
  x := p1(offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v)
  x := p2(offAddr, targAddr, cAddr, cOutAddr, usedAddr, v)
  x := p3(offAddr, targAddr, cOutAddr, usedAddr, v)
  x := clr(offAddr, targAddr, cOutAddr, usedAddr, v)
  return 0
}

/-- Precondition of `recoverVertex`. -/
def RecoverVertexPre (ctx : RecoverCtx) (origBuf outBuf : List ℕ) (v : ℕ) : Prop :=
  ctx.H.IsValid ∧
  ctx.H.IsColoringOff ctx.k ctx.c {ctx.r} ∧
  IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
  IsOrigTailBuf ctx.H ctx.r ctx.c origBuf ∧
  v < ctx.H.n ∧
  outBuf.length = ctx.H.m ∧
  (∀ e ∈ acceptedByTail ctx.H ctx.t v, outBuf.getD e 0 = 0)

/-- Specification of `recoverVertex`: updates `cOutAddr` to `recoverVertexOut` and leaves
`usedAddr` cleared back to `List.replicate ctx.k 0`. -/
def recoverVertexSpec (w : ℕ) : Spec (RecoverCtx × List ℕ × List ℕ × ℕ) where
  pre := fun (ctx, origBuf, outBuf, v) args =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v] ∧
        RecoverVertexPre ctx origBuf outBuf v ∧ 1 < 2 ^ w ∧ ctx.k < 2 ^ w⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list origAddr origBuf *
      Assn.list cOutAddr outBuf *
      Assn.list usedAddr (List.replicate ctx.k 0)
  post := fun (ctx, origBuf, outBuf, v) args res =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v] ∧ res = 0⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list origAddr origBuf *
      Assn.list cOutAddr (recoverVertexOut ctx.H ctx.c ctx.t origBuf ctx.k outBuf v) *
      Assn.list usedAddr (List.replicate ctx.k 0)

/-- Explicit cost of `recoverVertex`: `O(d + 1)`. -/
def recoverVertexCost (d : ℕ) : ℕ := 320 * d + 260

/-- Explicit cost proof for `recoverVertex`. -/
theorem recoverVertex_meets {w : ℕ} {p : Program} {fn p1 p2 p3 clr : ℕ}
    (hp : p.procs[fn]? = some (recoverVertex p1 p2 p3 clr))
    (h1 : Meets w p p1 ((recoverPass1Spec w).withCost fun x _ =>
      75 * (acceptedByTail x.1.H x.1.t x.2.2.2.2).length + 40))
    (h2 : Meets w p p2 ((recoverPass2Spec w).withCost fun x _ =>
      75 * (acceptedByTail x.1.H x.1.t x.2.2.2).length + 40))
    (h3 : Meets w p p3 ((recoverPass3Spec w).withCost fun x _ =>
      120 * (acceptedByTail x.1.H x.1.t x.2.2.2).length + 50))
    (h4 : Meets w p clr ((recoverClearSpec w).withCost fun x _ =>
      50 * (acceptedByTail x.1.H x.1.t x.2.2.2).length + 40)) :
    Meets w p fn ((recoverVertexSpec w).withCost fun x _ =>
      recoverVertexCost (acceptedByTail x.1.H x.1.t x.2.2.2).length) := by
  sep_enter ⟨ctx, origBuf, outBuf, v⟩ with hpre hw1 hkw
  obtain ⟨hV, hc, ht, horig, hv, hout, hzero⟩ := hpre
  set L := acceptedByTail ctx.H ctx.t v
  set st1 := pass1Run ctx.c origBuf v outBuf (List.replicate ctx.k 0) L
  set st2 := pass2Run ctx.c st1.1 st1.2 L
  set st3 := pass3Run st2.1 st2.2 0 L
  have hrep_len : (List.replicate ctx.k 0).length = ctx.k := List.length_replicate
  have horig_len : origBuf.length = ctx.H.m := horig.1
  -- Pass 1
  sep_step from (ctx, origBuf, outBuf, List.replicate ctx.k 0, v)
  have hlen1 := length_pass1Run ctx.c origBuf v outBuf (List.replicate ctx.k 0) L
  have hlen1_1 : st1.1.length = ctx.H.m := by simpa [st1, hout] using hlen1.1
  have hlen1_2 : st1.2.length = ctx.k := by simpa [st1, hrep_len] using hlen1.2
  -- Pass 2
  sep_step from (ctx, st1.1, st1.2, v)
  -- Pass 3
  have hp12 := pass12_spec hV hc horig hout hzero
  have hp3_ready : Pass3Ready ctx st2.1 st2.2 v := by
    refine ⟨hc, ht, hv, hp12.1, hp12.2.1, hp12.2.2.1, ?_⟩
    intro e
    dsimp only [L] at hp12 ⊢
    by_cases he : e ∈ acceptedByTail ctx.H ctx.t v
    · rw [hp12.2.2.2 e, ite_eq_left_iff.mpr (fun h => absurd he h),
        ite_eq_left_iff.mpr (fun h => absurd he h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h he)]
  sep_step from (ctx, st2.1, st2.2, v)
  -- Pass 4 (clearing)
  have hp3 := pass3_inv hc ht hp3_ready.2.2.2.1 hp3_ready.2.2.2.2.1
    hp3_ready.2.2.2.2.2.1 hp3_ready.2.2.2.2.2.2 le_rfl
  dsimp only at hp3
  rw [List.take_length, step2Prefix_end] at hp3
  have hpos3 : ∀ e ∈ L, 1 ≤ st3.1.getD e 0 ∧ st3.1.getD e 0 ≤ ctx.k := by
    intro e he
    rw [hp3.2.2.2.2.2.2.1 e he]
    exact recoverColor_bounds_of_mem hc ht he
  have hlen3_1 : st3.1.length = ctx.H.m := hp3.1
  have hlen3_2 : st3.2.1.length = ctx.k := hp3.2.1
  sep_step from (ctx, st3.1, st3.2.1, v)
  -- Clear result equals List.replicate ctx.k 0
  have hclr_eq : clearRun st3.1 st3.2.1 L = List.replicate ctx.k 0 :=
    clearRun_spec hc ht hlen3_2 hp3.2.2.2.2.2.2.1 hp3.2.2.2.1
  rw [hclr_eq]
  have hout_eq : st3.1 = recoverVertexOut ctx.H ctx.c ctx.t origBuf ctx.k outBuf v := rfl
  rw [hout_eq]
  sep_run
  dsimp only [recoverVertexCost, L]
  omega

/-! ### Full color recovery across all active tails: `recoverColors` -/

/-- Full color recovery (Section 3.5, Item 2): initialize `cOut` (length `m`) and boolean array
`used` (length `k < m`) to zero, then run `recoverVertex` on every vertex in `nonemptyTails H t`.
Runs in `O(m + 1)` time. -/
wram_def recoverColors (fillP vtxP : ℕ)
    (offAddr, targAddr, actAddr, cAddr, origAddr, cOutAddr, usedAddr, m, k) {
  x := fillP(cOutAddr, m, 0)
  x := fillP(usedAddr, k, 0)
  actLen := mem[actAddr]
  for idx in 0 .. actLen {
    v := mem[actAddr + (1 + idx)]
    x := vtxP(offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v)
  }
  return 0
}

/-- Specification of `recoverColors` (Section 3.5, Item 2). -/
def recoverColorsSpec (w : ℕ) : Spec (RecoverCtx × List ℕ) where
  pre := fun (ctx, origBuf) args =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (actAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ)
      (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, actAddr, cAddr, origAddr, cOutAddr, usedAddr, ctx.H.m, ctx.k] ∧
        ctx.H.IsValid ∧ ctx.H.IsColoringOff ctx.k ctx.c {ctx.r} ∧
        IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
        IsOrigTailBuf ctx.H ctx.r ctx.c origBuf ∧
        ctx.k < ctx.H.m ∧ 1 < 2 ^ w ∧ ctx.H.m < 2 ^ w⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.seq actAddr (nonemptyTails ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list origAddr origBuf *
      Assn.block cOutAddr ctx.H.m *
      Assn.block usedAddr ctx.k
  post := fun (ctx, origBuf) args res =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (actAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ)
      (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, actAddr, cAddr, origAddr, cOutAddr, usedAddr, ctx.H.m, ctx.k] ∧
        res = 0⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.seq actAddr (nonemptyTails ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list origAddr origBuf *
      Assn.list cOutAddr ((List.range ctx.H.m).map (recoverColor ctx.H ctx.k ctx.r ctx.c ctx.t)) *
      Assn.list usedAddr (List.replicate ctx.k 0)

/-- Sum of outgoing accepted degrees of vertices remaining from index `idx` onward. -/
private def remDeg (H : Multigraph) (t : ℕ → Option ℕ) (idx : ℕ) : ℕ :=
  (((nonemptyTails H t).drop idx).map fun v => (acceptedByTail H t v).length).sum

private theorem remDeg_zero_le {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {t : ℕ → Option ℕ}
    (ht : IsTailChoice H k r t) :
    remDeg H t 0 ≤ H.m := by
  unfold remDeg
  rw [List.drop_zero]
  have hnd : (nonemptyTails H t).Nodup := nonemptyVerts_nodup _ _
  have hsub : (nonemptyTails H t).toFinset ⊆ Finset.range H.n := fun v hv => by
    rw [List.mem_toFinset] at hv
    exact Finset.mem_range.mpr (mem_nonemptyVerts_iff.mp hv).1
  have hsum_le : ((nonemptyTails H t).map fun v => (acceptedByTail H t v).length).sum ≤
      start (acceptedByTail H t) H.n := by
    rw [start, ← List.sum_toFinset _ hnd, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    exact Finset.sum_le_sum_of_subset hsub
  have hfit : ∀ p ∈ acceptedPairs H t, p.1 < H.n := by
    rintro ⟨v, e⟩ hp
    rw [mem_acceptedPairs_iff] at hp
    have hm := (ht.2.1 e hp.1 v hp.2).1
    rw [isMeeting_singleton_iff_of_lt hp.1] at hm
    rcases hm with h | h
    · rw [← h]; exact edgeFst_lt hV hp.1
    · rw [← h]; exact edgeSnd_lt hV hp.1
  rw [start_acceptedByTail_eq hfit] at hsum_le
  have := length_acceptedPairs_add_rejectedList H t
  omega

private theorem remDeg_step (H : Multigraph) (t : ℕ → Option ℕ) {idx : ℕ}
    (hidx : idx < (nonemptyTails H t).length) :
    remDeg H t idx =
      (acceptedByTail H t ((nonemptyTails H t).getD idx 0)).length + remDeg H t (idx + 1) := by
  unfold remDeg
  rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.sum_cons,
    List.getD_eq_getElem _ _ hidx]

private theorem seq_unfold (a : ℕ) (l : List ℕ) :
    Assn.seq a l = (a ↦ l.length) * Assn.list (a + 1) l := rfl

/-- Explicit cost of `recoverColors`: `O(m + 1)` (independent of `n`). -/
def recoverColorsCost (m : ℕ) : ℕ := 680 * m + 120

/-- Explicit cost proof for `recoverColors`: `680 * m + 120` steps (`O(m)`). -/
theorem recoverColors_meets {w : ℕ} {p : Program} {fn fillP vtxP : ℕ}
    (hp : p.procs[fn]? = some (recoverColors fillP vtxP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hvtx : Meets w p vtxP ((recoverVertexSpec w).withCost fun x _ =>
      recoverVertexCost (acceptedByTail x.1.H x.1.t x.2.2.2).length)) :
    Meets w p fn ((recoverColorsSpec w).withCost fun x _ => recoverColorsCost x.1.H.m) := by
  sep_enter ⟨ctx, origBuf⟩ with hV hc ht horig hkm hw1 hmw
  set A := nonemptyTails ctx.H ctx.t
  have hrem0 : remDeg ctx.H ctx.t 0 ≤ ctx.H.m := remDeg_zero_le hV ht
  have hAlen_le : A.length ≤ ctx.H.m := by
    have hfit : ∀ q ∈ acceptedPairs ctx.H ctx.t, q.1 < ctx.H.n := by
      rintro ⟨v, e⟩ hq
      rw [mem_acceptedPairs_iff] at hq
      have hm := (ht.2.1 e hq.1 v hq.2).1
      rw [isMeeting_singleton_iff_of_lt hq.1] at hm
      rcases hm with h | h
      · rw [← h]; exact edgeFst_lt hV hq.1
      · rw [← h]; exact edgeSnd_lt hV hq.1
    have h1 := length_nonemptyVerts_le (acceptedByTail ctx.H ctx.t) ctx.H.n
    rw [start_acceptedByTail_eq hfit] at h1
    have := length_acceptedPairs_add_rejectedList ctx.H ctx.t
    dsimp only [A, nonemptyTails] at *
    omega
  -- Zero cOut (length m)
  sep_apply (show Assn.block cOutAddr ctx.H.m =
      ⨆ (cOutInit : List ℕ), ⌜cOutInit.length = ctx.H.m⌝ * Assn.list cOutAddr cOutInit from rfl)
  have hcOutInit : cOutInit.length = ctx.H.m := by assumption
  sep_step from (cOutInit, 0)
  -- Zero used (length k)
  sep_apply (show Assn.block usedAddr ctx.k =
      ⨆ (usedInit : List ℕ), ⌜usedInit.length = ctx.k⌝ * Assn.list usedAddr usedInit from rfl)
  have husedInit : usedInit.length = ctx.k := by assumption
  sep_step from (usedInit, 0)
  -- Read actLen
  sep_apply seq_unfold actAddr A
  sep_step
  rw [hcOutInit, husedInit]
  have h0out : List.replicate ctx.H.m 0 = recoverPrefixOut ctx.H ctx.c ctx.t origBuf ctx.k 0 := rfl
  sep_apply (congrArg (Assn.list cOutAddr) h0out)
  sep_for (fun idx (tmp : ℕ × ℕ) =>
      ⟨[offAddr, targAddr, actAddr, cAddr, origAddr, cOutAddr, usedAddr, ctx.H.m, ctx.k,
        tmp.1, A.length, idx, tmp.2],
       idx ≤ A.length,
       620 * remDeg ctx.H ctx.t idx + 15,
       [Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t),
        (actAddr ↦ A.length),
        Assn.list (actAddr + 1) A,
        Assn.list cAddr ((List.range ctx.H.m).map ctx.c),
        Assn.list origAddr origBuf,
        Assn.list cOutAddr (recoverPrefixOut ctx.H ctx.c ctx.t origBuf ctx.k idx),
        Assn.list usedAddr (List.replicate ctx.k 0)]⟩)
    with ⟨x0, v0⟩
  · have hv_get : A[idx]'hhi = A.getD idx 0 := (List.getD_eq_getElem _ _ hhi).symm
    set curV := A.getD idx 0
    have hv_mem : curV ∈ A := by rw [← hv_get]; exact List.getElem_mem hhi
    have hv_spec := mem_nonemptyVerts_iff.mp hv_mem
    have hv_lt : curV < ctx.H.n := hv_spec.1
    have hd_pos : 0 < (acceptedByTail ctx.H ctx.t curV).length := hv_spec.2
    have hrem_step := remDeg_step ctx.H ctx.t hhi
    obtain ⟨hlen_cur, hinv_cur⟩ := recoverPrefixOut_inv hV hc ht horig (show idx ≤ A.length by omega)
    have hv_not_take : curV ∉ A.take idx := by
      have hnd : A.Nodup := nonemptyVerts_nodup _ _
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, Nat.min_eq_left (by omega)] at hj
      rw [List.getElem_take] at hget
      have heq : A[j]'(by omega) = A[idx]'hhi := by rw [hget, hv_get]
      have := (hnd.getElem_inj_iff).mp heq
      omega
    have hzero : ∀ e ∈ acceptedByTail ctx.H ctx.t curV,
        (recoverPrefixOut ctx.H ctx.c ctx.t origBuf ctx.k idx).getD e 0 = 0 := by
      intro e he
      have he_lt : e < ctx.H.m := List.mem_range.mp (List.mem_filter.mp he).1
      have hte : ctx.t e = some curV := by simpa [acceptedByTail] using (List.mem_filter.mp he).2
      rw [hinv_cur e he_lt]
      have hnot : ¬ ∃ u ∈ (nonemptyTails ctx.H ctx.t).take idx, ctx.t e = some u := by
        rintro ⟨u, hu, htu⟩
        rw [hte] at htu; cases htu; exact hv_not_take hu
      exact ite_eq_right_iff.mpr fun h => absurd h hnot
    have hvpre : RecoverVertexPre ctx origBuf (recoverPrefixOut ctx.H ctx.c ctx.t origBuf ctx.k idx) curV :=
      ⟨hV, hc, ht, horig, hv_lt, hlen_cur, hzero⟩
    have hkw : ctx.k < 2 ^ w := by omega
    sep_step
    sep_step from (ctx, origBuf, recoverPrefixOut ctx.H ctx.c ctx.t origBuf ctx.k idx, curV)
    · exact (recoverPrefixOut_succ ctx.H ctx.c ctx.t origBuf ctx.k hhi).symm
    · dsimp only [recoverVertexCost, curV, A] at *; omega
  · rw [recoverAll_eq_map hV hc ht horig]
    sep_apply (seq_unfold actAddr A).symm
    sep_run
  · dsimp only [recoverColorsCost] at *
    omega

/-! ### Module -/

/-- The procedures of Step 4b (color recovery), by name. Calls `fill` (`arrayMod`). -/
def recoverColorMod : Module String :=
  ⟨[("scanNextUnmarked", fun _ => scanNextUnmarked),
    ("recoverPass1", fun _ => recoverPass1),
    ("recoverPass2", fun _ => recoverPass2),
    ("recoverPass3", fun idx => recoverPass3 (idx "scanNextUnmarked")),
    ("recoverClear", fun _ => recoverClear),
    ("recoverVertex", fun idx =>
      recoverVertex (idx "recoverPass1") (idx "recoverPass2") (idx "recoverPass3")
        (idx "recoverClear")),
    ("recoverColors", fun idx => recoverColors (idx "fill") (idx "recoverVertex"))]⟩

/-- All procedures of `recoverColorMod` are deterministic (`Stmt.NoRand`). -/
theorem recoverColorMod_noRand : recoverColorMod.NoRand := by
  wram_no_rand

/-- In any program placing `recoverColorMod` and `arrayMod`, `recoverColors` meets
`recoverColorsSpec` with explicit cost `recoverColorsCost m` (`O(m)`). -/
theorem recoverColorMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : recoverColorMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "recoverColors")
      ((recoverColorsSpec w).withCost fun x _ => recoverColorsCost x.1.H.m) := by
  have hsc := hp.get (n := "scanNextUnmarked") (b := fun _ => scanNextUnmarked)
    (by simp [recoverColorMod])
  have hp1 := hp.get (n := "recoverPass1") (b := fun _ => recoverPass1)
    (by simp [recoverColorMod])
  have hp2 := hp.get (n := "recoverPass2") (b := fun _ => recoverPass2)
    (by simp [recoverColorMod])
  have hp3 := hp.get (n := "recoverPass3")
    (b := fun idx => recoverPass3 (idx "scanNextUnmarked")) (by simp [recoverColorMod])
  have hcl := hp.get (n := "recoverClear") (b := fun _ => recoverClear)
    (by simp [recoverColorMod])
  have hv := hp.get (n := "recoverVertex")
    (b := fun idx => recoverVertex (idx "recoverPass1") (idx "recoverPass2")
      (idx "recoverPass3") (idx "recoverClear")) (by simp [recoverColorMod])
  have hrc := hp.get (n := "recoverColors")
    (b := fun idx => recoverColors (idx "fill") (idx "recoverVertex"))
    (by simp [recoverColorMod])
  have hfill := arrayMod_get ha (n := "fill") (s := fill) (by simp [arrayMod])
  exact recoverColors_meets hrc (fill_meets hfill)
    (recoverVertex_meets hv (recoverPass1_meets hp1) (recoverPass2_meets hp2)
      (recoverPass3_meets hp3 (scanNextUnmarked_meets hsc)) (recoverClear_meets hcl))

end Arboricity.Star
