module

public import Arboricity.Star.ProgRecoverMath
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Star insertion, Step 4b (passes): the four per-vertex color-recovery passes

This file implements and verifies the four Word-RAM passes at a single vertex `v` from Section 3.5
of Section 3:

1. `recoverPass1`: give each old edge with tail `v` that kept its original tail its old color and
   mark that color (`O(d + 1)`).
2. `recoverPass2`: for each remaining old edge with tail `v` whose old color is unmarked, give it
   that color and mark that color (`O(d + 1)`).
3. `scanNextUnmarked` and `recoverPass3`: scan colors upward from `1`, giving each still-uncolored
   edge the next unmarked color and marking that color. Using `pass3_step_bounds` from
   `ProgRecoverMath.lean` (the paper's count: the upward scan checks at most `d` colors), the
   amortized credit invariant proves `recoverPass3` takes `O(d + 1)` time.
4. `recoverClear`: clear only the colors assigned at `v`, restoring the boolean array to all zeros
   in `O(d + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-- Common context for color recovery at a vertex. -/
structure RecoverCtx where
  /-- The multigraph `H`. -/
  H : Multigraph
  /-- Number of colors `k`. -/
  k : ℕ
  /-- The star center `r`. -/
  r : ℕ
  /-- Input coloring `c` of `H - r`. -/
  c : ℕ → ℕ
  /-- Chosen tails `t`. -/
  t : ℕ → Option ℕ

/-! ### Pass 1: old edges that kept their original tail -/

/-- Pass 1 at vertex `v`: give each old edge with tail `v` that kept its original tail its old
color and mark that color in `used`. -/
wram_def recoverPass1 (offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v) {
  lo := mem[offAddr + v]
  hi := mem[offAddr + (v + 1)]
  for j in lo .. hi {
    e := mem[targAddr + j]
    oc := mem[cAddr + e]
    if oc == 0 {
      skip
    } else {
      ot := mem[origAddr + e]
      if ot == v {
        mem[cOutAddr + e] := oc
        mem[usedAddr + (oc - 1)] := 1
      }
    }
  }
  return 0
}

/-- Specification of `recoverPass1`. -/
def recoverPass1Spec (w : ℕ) : Spec (RecoverCtx × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (ctx, origBuf, outBuf, usedBuf, v) args =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v] ∧
        ctx.H.IsColoringOff ctx.k ctx.c {ctx.r} ∧ v < ctx.H.n ∧
        origBuf.length = ctx.H.m ∧ outBuf.length = ctx.H.m ∧ usedBuf.length = ctx.k ∧
        1 < 2 ^ w⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list origAddr origBuf *
      Assn.list cOutAddr outBuf *
      Assn.list usedAddr usedBuf
  post := fun (ctx, origBuf, outBuf, usedBuf, v) args res =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      let st := pass1Run ctx.c origBuf v outBuf usedBuf (acceptedByTail ctx.H ctx.t v)
      ⌜args = [offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v] ∧ res = 0⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list origAddr origBuf *
      Assn.list cOutAddr st.1 *
      Assn.list usedAddr st.2

/-- Explicit cost proof for `recoverPass1`: `75 * d + 40` steps. -/
theorem recoverPass1_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some recoverPass1) :
    Meets w p fn ((recoverPass1Spec w).withCost fun x _ =>
      75 * (acceptedByTail x.1.H x.1.t x.2.2.2.2).length + 40) := by
  sep_enter ⟨ctx, origBuf, outBuf, usedBuf, v⟩ with hc hv horig hout hused h1
  set G := acceptedByTail ctx.H ctx.t
  sep_apply (adj_eq offAddr targAddr ctx.H.n G).symm
  have hlo_len := length_offsets ctx.H.n G
  have hO0 : (offsets ctx.H.n G)[v]'(by omega) = start G v := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega)]
  have hO1 : (offsets ctx.H.n G)[v + 1]'(by omega) = start G v + (G v).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo; rw [hO1] at hhi
  subst hlo hhi
  have hS0 : pass1Run ctx.c origBuf v outBuf usedBuf ((G v).take (start G v - start G v)) =
      (outBuf, usedBuf) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list cOutAddr S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list usedAddr S.2) hS0).symm
  sep_for (fun j (tmp : ℕ × ℕ × ℕ) =>
      ⟨[offAddr, targAddr, cAddr, origAddr, cOutAddr, usedAddr, v,
        start G v, start G v + (G v).length, j, tmp.1, tmp.2.1, tmp.2.2],
       start G v ≤ j,
       65 * (start G v + (G v).length - j) + 10,
       [Assn.list offAddr (offsets ctx.H.n G),
        Assn.list targAddr (targets ctx.H.n G),
        Assn.list cAddr ((List.range ctx.H.m).map ctx.c),
        Assn.list origAddr origBuf,
        Assn.list cOutAddr (pass1Run ctx.c origBuf v outBuf usedBuf ((G v).take (j - start G v))).1,
        Assn.list usedAddr (pass1Run ctx.c origBuf v outBuf usedBuf ((G v).take (j - start G v))).2]⟩)
    with ⟨e0, oc0, ot0⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = start G v + i := ⟨j - start G v, by omega⟩
    have hi : i < (G v).length := by omega
    rw [Nat.add_sub_cancel_left, show start G v + i + 1 - start G v = i + 1 by omega,
      pass1Run_take_succ ctx.c origBuf v outBuf usedBuf (G v) hi]
    have hlen_st := length_pass1Run ctx.c origBuf v outBuf usedBuf ((G v).take i)
    generalize pass1Run ctx.c origBuf v outBuf usedBuf ((G v).take i) = st at hlen_st ⊢
    obtain ⟨ob, ub⟩ := st
    simp only at hlen_st ⊢
    have hlt_T := length_targets ctx.H.n G
    have hsn := start_mono G (show v + 1 ≤ ctx.H.n by omega)
    rw [start_succ] at hsn
    have hT : (targets ctx.H.n G)[start G v + i]'(by omega) = (G v).getD i 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hv hi]
    have he_mem : (G v).getD i 0 ∈ G v := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have he_lt : (G v).getD i 0 < ctx.H.m :=
      List.mem_range.mp (List.mem_filter.mp he_mem).1
    have hlenC : ((List.range ctx.H.m).map ctx.c).length = ctx.H.m := by simp
    sep_step
    rw [hT] at he; subst he
    have hc_get : ((List.range ctx.H.m).map ctx.c)[(G v).getD i 0]'(by omega) =
        ctx.c ((G v).getD i 0) := by simp
    sep_step
    rw [hc_get] at hoc; subst hoc
    sep_step
    · unfold pass1Step
      simp only [hcond, ↓reduceIte]
      sep_run
    · have hce_le : ctx.c ((G v).getD i 0) ≤ ctx.k := hc.1.1 _ he_lt
      have ho_get : origBuf[(G v).getD i 0]'(by omega) = origBuf.getD ((G v).getD i 0) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step
      rw [ho_get] at hot; subst hot
      sep_step
      · unfold pass1Step
        simp only [hcond, ↓reduceIte, hcond_1]
        sep_run
      · unfold pass1Step
        simp only [hcond, ↓reduceIte, hcond_1]
        sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_apply adj_eq offAddr targAddr ctx.H.n G
    sep_run

/-! ### Pass 2: remaining old edges whose old color is unmarked -/

/-- Pass 2 at vertex `v`: for each old edge with tail `v` whose old color is unmarked in `used`,
give it that color and mark that color. -/
wram_def recoverPass2 (offAddr, targAddr, cAddr, cOutAddr, usedAddr, v) {
  lo := mem[offAddr + v]
  hi := mem[offAddr + (v + 1)]
  for j in lo .. hi {
    e := mem[targAddr + j]
    oc := mem[cAddr + e]
    if oc == 0 {
      skip
    } else {
      mk := mem[usedAddr + (oc - 1)]
      if mk == 0 {
        mem[cOutAddr + e] := oc
        mem[usedAddr + (oc - 1)] := 1
      }
    }
  }
  return 0
}

/-- Specification of `recoverPass2`. -/
def recoverPass2Spec (w : ℕ) : Spec (RecoverCtx × List ℕ × List ℕ × ℕ) where
  pre := fun (ctx, outBuf, usedBuf, v) args =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cAddr, cOutAddr, usedAddr, v] ∧
        ctx.H.IsColoringOff ctx.k ctx.c {ctx.r} ∧ v < ctx.H.n ∧
        outBuf.length = ctx.H.m ∧ usedBuf.length = ctx.k ∧
        1 < 2 ^ w⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list cOutAddr outBuf *
      Assn.list usedAddr usedBuf
  post := fun (ctx, outBuf, usedBuf, v) args res =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      let st := pass2Run ctx.c outBuf usedBuf (acceptedByTail ctx.H ctx.t v)
      ⌜args = [offAddr, targAddr, cAddr, cOutAddr, usedAddr, v] ∧ res = 0⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cAddr ((List.range ctx.H.m).map ctx.c) *
      Assn.list cOutAddr st.1 *
      Assn.list usedAddr st.2

/-- Explicit cost proof for `recoverPass2`: `75 * d + 40` steps. -/
theorem recoverPass2_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some recoverPass2) :
    Meets w p fn ((recoverPass2Spec w).withCost fun x _ =>
      75 * (acceptedByTail x.1.H x.1.t x.2.2.2).length + 40) := by
  sep_enter ⟨ctx, outBuf, usedBuf, v⟩ with hc hv hout hused h1
  set G := acceptedByTail ctx.H ctx.t
  sep_apply (adj_eq offAddr targAddr ctx.H.n G).symm
  have hlo_len := length_offsets ctx.H.n G
  have hO0 : (offsets ctx.H.n G)[v]'(by omega) = start G v := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega)]
  have hO1 : (offsets ctx.H.n G)[v + 1]'(by omega) = start G v + (G v).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo; rw [hO1] at hhi
  subst hlo hhi
  have hS0 : pass2Run ctx.c outBuf usedBuf ((G v).take (start G v - start G v)) =
      (outBuf, usedBuf) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list cOutAddr S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list usedAddr S.2) hS0).symm
  sep_for (fun j (tmp : ℕ × ℕ × ℕ) =>
      ⟨[offAddr, targAddr, cAddr, cOutAddr, usedAddr, v,
        start G v, start G v + (G v).length, j, tmp.1, tmp.2.1, tmp.2.2],
       start G v ≤ j,
       65 * (start G v + (G v).length - j) + 10,
       [Assn.list offAddr (offsets ctx.H.n G),
        Assn.list targAddr (targets ctx.H.n G),
        Assn.list cAddr ((List.range ctx.H.m).map ctx.c),
        Assn.list cOutAddr (pass2Run ctx.c outBuf usedBuf ((G v).take (j - start G v))).1,
        Assn.list usedAddr (pass2Run ctx.c outBuf usedBuf ((G v).take (j - start G v))).2]⟩)
    with ⟨e0, oc0, mk0⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = start G v + i := ⟨j - start G v, by omega⟩
    have hi : i < (G v).length := by omega
    rw [Nat.add_sub_cancel_left, show start G v + i + 1 - start G v = i + 1 by omega,
      pass2Run_take_succ ctx.c outBuf usedBuf (G v) hi]
    have hlen_st := length_pass2Run ctx.c outBuf usedBuf ((G v).take i)
    generalize pass2Run ctx.c outBuf usedBuf ((G v).take i) = st at hlen_st ⊢
    obtain ⟨ob, ub⟩ := st
    simp only at hlen_st ⊢
    have hlt_T := length_targets ctx.H.n G
    have hsn := start_mono G (show v + 1 ≤ ctx.H.n by omega)
    rw [start_succ] at hsn
    have hT : (targets ctx.H.n G)[start G v + i]'(by omega) = (G v).getD i 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hv hi]
    have he_mem : (G v).getD i 0 ∈ G v := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have he_lt : (G v).getD i 0 < ctx.H.m :=
      List.mem_range.mp (List.mem_filter.mp he_mem).1
    have hlenC : ((List.range ctx.H.m).map ctx.c).length = ctx.H.m := by simp
    sep_step
    rw [hT] at he; subst he
    have hc_get : ((List.range ctx.H.m).map ctx.c)[(G v).getD i 0]'(by omega) =
        ctx.c ((G v).getD i 0) := by simp
    sep_step
    rw [hc_get] at hoc; subst hoc
    sep_step
    · unfold pass2Step
      simp only [hcond, ↓reduceIte]
      sep_run
    · have hce_le : ctx.c ((G v).getD i 0) ≤ ctx.k := hc.1.1 _ he_lt
      have hu_get : ub[ctx.c ((G v).getD i 0) - 1]'(by omega) =
          ub.getD (ctx.c ((G v).getD i 0) - 1) 0 := (List.getD_eq_getElem _ _ _).symm
      sep_step
      rw [hu_get] at hmk; subst hmk
      sep_step
      · unfold pass2Step
        simp only [hcond, ↓reduceIte, hcond_1]
        sep_run
      · unfold pass2Step
        simp only [hcond, ↓reduceIte, hcond_1]
        sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_apply adj_eq offAddr targAddr ctx.H.n G
    sep_run

/-! ### Pass 3: upward scan of colors (`scanNextUnmarked` + `recoverPass3`) -/

/-- Scan upward in `usedAddr` from `col` until `used[col] ≠ 1`, returning that index. -/
wram_def scanNextUnmarked (usedAddr, col) {
  while mem[usedAddr + col] == 1 {
    col := col + 1
  }
  return col
}

/-- Specification of `scanNextUnmarked`: given a target `c' ≥ col` with `c' < usedBuf.length`,
all entries in `[col, c')` equal to `1`, and `usedBuf[c'] ≠ 1`, returns `c'` in
`25 * (c' - col) + 15` steps. -/
def scanNextUnmarkedSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (usedBuf, col, c') args =>
    ⨆ (usedAddr : ℕ),
      ⌜args = [usedAddr, col] ∧ col ≤ c' ∧ c' < usedBuf.length ∧ 1 < 2 ^ w ∧
        (∀ j, col ≤ j → j < c' → usedBuf.getD j 0 = 1) ∧ usedBuf.getD c' 0 ≠ 1⌝ *
      Assn.list usedAddr usedBuf
  post := fun (usedBuf, col, c') args res =>
    ⨆ (usedAddr : ℕ),
      ⌜args = [usedAddr, col] ∧ res = c'⌝ *
      Assn.list usedAddr usedBuf

/-- Explicit cost proof for `scanNextUnmarked`: `25 * (c' - col) + 15` steps. -/
theorem scanNextUnmarked_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some scanNextUnmarked) :
    Meets w p fn ((scanNextUnmarkedSpec w).withCost fun x _ => 25 * (x.2.2 - x.2.1) + 15) := by
  sep_enter ⟨usedBuf, col, cTgt⟩ with hle hlt h1 hall hstop
  sep_while (fun cur : ℕ =>
      (⟨[usedAddr, cur], col ≤ cur ∧ cur ≤ cTgt, 25 * (cTgt - cur) + 10,
        [Assn.list usedAddr usedBuf]⟩ : SInv))
    (fun cur => cTgt - cur) from col with cur
  · have hcur_ne : cur ≠ cTgt := by
      intro heq; rcases heq with rfl
      have hget : usedBuf[cur]'hlt = usedBuf.getD cur 0 := (List.getD_eq_getElem _ _ hlt).symm
      rw [hget] at hcond; exact hstop hcond
    sep_run
  · have hcur_eq : cur = cTgt := by
      by_contra hne
      have hcur_lt : cur < cTgt := by omega
      have hget : usedBuf[cur]'(by omega) = usedBuf.getD cur 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      rw [hget] at hcond
      exact hcond (hall cur hinv hcur_lt)
    subst hcur_eq
    sep_run

/-- Pass 3 at vertex `v`: scan colors upward from `1`, giving each still-uncolored accepted edge
with tail `v` the next unmarked color and marking that color. Returns the final `col ≤ d`. -/
wram_def recoverPass3 (scanP : ℕ) (offAddr, targAddr, cOutAddr, usedAddr, v) {
  lo := mem[offAddr + v]
  hi := mem[offAddr + (v + 1)]
  col := 0
  for j in lo .. hi {
    e := mem[targAddr + j]
    cur := mem[cOutAddr + e]
    if cur == 0 {
      col := scanP(usedAddr, col)
      mem[cOutAddr + e] := col + 1
      mem[usedAddr + col] := 1
      col := col + 1
    }
  }
  return col
}

/-- Precondition on `(outBuf, usedBuf)` entering Pass 3 (the exact postcondition of Pass 2). -/
def Pass3Ready (ctx : RecoverCtx) (outBuf usedBuf : List ℕ) (v : ℕ) : Prop :=
  ctx.H.IsColoringOff ctx.k ctx.c {ctx.r} ∧
  IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
  v < ctx.H.n ∧
  outBuf.length = ctx.H.m ∧ usedBuf.length = ctx.k ∧
  (∀ j < ctx.k, usedBuf.getD j 0 = if j + 1 ∈ usedColorsStep1 ctx.H ctx.k ctx.r ctx.c ctx.t v then 1 else 0) ∧
  (∀ e, outBuf.getD e 0 =
    if e ∈ acceptedByTail ctx.H ctx.t v then
      if ¬ ctx.H.IsMeeting {ctx.r} e ∧ step1Edge ctx.H ctx.r ctx.c ctx.t v (ctx.c e) = some e
      then ctx.c e else 0
    else outBuf.getD e 0)

/-- Specification of `recoverPass3`. -/
def recoverPass3Spec (w : ℕ) : Spec (RecoverCtx × List ℕ × List ℕ × ℕ) where
  pre := fun (ctx, outBuf, usedBuf, v) args =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cOutAddr, usedAddr, v] ∧
        Pass3Ready ctx outBuf usedBuf v ∧ 1 < 2 ^ w ∧ ctx.k < 2 ^ w⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cOutAddr outBuf *
      Assn.list usedAddr usedBuf
  post := fun (ctx, outBuf, usedBuf, v) args res =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      let st := pass3Run outBuf usedBuf 0 (acceptedByTail ctx.H ctx.t v)
      ⌜args = [offAddr, targAddr, cOutAddr, usedAddr, v] ∧ res = st.2.2 ∧
        res ≤ (acceptedByTail ctx.H ctx.t v).length⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cOutAddr st.1 *
      Assn.list usedAddr st.2.1

/-- Explicit cost proof for `recoverPass3`: `120 * d + 50` steps (using the paper's `col ≤ d`
upward-scan count via the amortized potential `25 * (d - col)`). -/
theorem recoverPass3_meets {w : ℕ} {p : Program} {fn scanP : ℕ}
    (hp : p.procs[fn]? = some (recoverPass3 scanP))
    (hscan : Meets w p scanP ((scanNextUnmarkedSpec w).withCost fun x _ =>
      25 * (x.2.2 - x.2.1) + 15)) :
    Meets w p fn ((recoverPass3Spec w).withCost fun x _ =>
      120 * (acceptedByTail x.1.H x.1.t x.2.2.2).length + 50) := by
  sep_enter ⟨ctx, outBuf, usedBuf, v⟩ with hready h1 hkw
  obtain ⟨hc, ht, hv, hout, hused, hused_spec, hout_spec⟩ := hready
  set G := acceptedByTail ctx.H ctx.t
  sep_apply (adj_eq offAddr targAddr ctx.H.n G).symm
  have hlo_len := length_offsets ctx.H.n G
  have hO0 : (offsets ctx.H.n G)[v]'(by omega) = start G v := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega)]
  have hO1 : (offsets ctx.H.n G)[v + 1]'(by omega) = start G v + (G v).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo; rw [hO1] at hhi
  subst hlo hhi
  sep_step
  have hS0 : pass3Run outBuf usedBuf 0 ((G v).take (start G v - start G v)) =
      (outBuf, usedBuf, 0) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list cOutAddr S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list usedAddr S.2.1) hS0).symm
  sep_for (fun j (tmp : ℕ × ℕ) =>
      ⟨[offAddr, targAddr, cOutAddr, usedAddr, v,
        start G v, start G v + (G v).length,
        (pass3Run outBuf usedBuf 0 ((G v).take (j - start G v))).2.2,
        j, tmp.1, tmp.2],
       start G v ≤ j,
       80 * (start G v + (G v).length - j) +
         25 * ((G v).length - (pass3Run outBuf usedBuf 0 ((G v).take (j - start G v))).2.2) + 10,
       [Assn.list offAddr (offsets ctx.H.n G),
        Assn.list targAddr (targets ctx.H.n G),
        Assn.list cOutAddr (pass3Run outBuf usedBuf 0 ((G v).take (j - start G v))).1,
        Assn.list usedAddr (pass3Run outBuf usedBuf 0 ((G v).take (j - start G v))).2.1]⟩)
    with ⟨e0, cur0⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = start G v + i := ⟨j - start G v, by omega⟩
    have hi : i < (G v).length := by omega
    rw [Nat.add_sub_cancel_left, show start G v + i + 1 - start G v = i + 1 by omega,
      pass3Run_take_succ outBuf usedBuf 0 (G v) hi]
    have hinv_i := pass3_inv hc ht hout hused hused_spec hout_spec (show i ≤ (G v).length by omega)
    dsimp only at hinv_i
    have hsum_d := usedColorsStep1_card_add_step2_length hc ctx.t v
    have hs2_le : (step2Prefix ctx.H ctx.r ctx.c ctx.t v i).length ≤
        (step2Edges ctx.H ctx.r ctx.c ctx.t v).length := by
      rw [← step2Prefix_end]
      exact ((List.take_sublist_take_left (show i ≤ (G v).length by omega)).filter _).length_le
    have hcol_le_d : (pass3Run outBuf usedBuf 0 ((G v).take i)).2.2 ≤ (G v).length := by
      have := hinv_i.2.2.1; dsimp only [G] at *; omega
    have hsb := pass3_step_bounds hc ht hout hused hused_spec hout_spec hi
    dsimp only at hsb
    have hlen_st := length_pass3Run outBuf usedBuf 0 ((G v).take i)
    generalize pass3Run outBuf usedBuf 0 ((G v).take i) = st at hlen_st hcol_le_d hsb ⊢
    obtain ⟨ob, ub, col⟩ := st
    simp only at hlen_st hcol_le_d hsb ⊢
    have hlt_T := length_targets ctx.H.n G
    have hsn := start_mono G (show v + 1 ≤ ctx.H.n by omega)
    rw [start_succ] at hsn
    have hT : (targets ctx.H.n G)[start G v + i]'(by omega) = (G v).getD i 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hv hi]
    have he_mem : (G v).getD i 0 ∈ G v := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have he_lt : (G v).getD i 0 < ctx.H.m :=
      List.mem_range.mp (List.mem_filter.mp he_mem).1
    sep_step
    rw [hT] at he; subst he
    have hob_get : ob[(G v).getD i 0]'(by omega) = ob.getD ((G v).getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step
    rw [hob_get] at hcur; subst hcur
    sep_step
    · -- cur == 0: call scanP and assign c' + 1
      obtain ⟨hc'_ge, hc'_lt, hc'_le_d, hbefore, hstop⟩ := hsb hcond
      set cTgt := nextUnmarked ub col
      have hlen_ub : cTgt < ub.length := by omega
      sep_step from (ub, col, cTgt)
      unfold pass3Step
      rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      dsimp only [cTgt] at *
      sep_run
    · -- cur ≠ 0: unchanged
      unfold pass3Step
      rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    have hcol_end : (pass3Run outBuf usedBuf 0 (G v)).2.2 ≤ (G v).length :=
      pass3Run_col_le hc ht hout hused hused_spec hout_spec
    sep_apply adj_eq offAddr targAddr ctx.H.n G
    sep_run
  · rw [hS0]

/-! ### Pass 4: clearing only the colors marked at `v` -/

/-- Pass 4 at vertex `v`: clear `used[cOut[e] - 1]` to `0` for each accepted edge `e` with tail `v`. -/
wram_def recoverClear (offAddr, targAddr, cOutAddr, usedAddr, v) {
  lo := mem[offAddr + v]
  hi := mem[offAddr + (v + 1)]
  for j in lo .. hi {
    e := mem[targAddr + j]
    nc := mem[cOutAddr + e]
    mem[usedAddr + (nc - 1)] := 0
  }
  return 0
}

/-- Specification of `recoverClear`. -/
def recoverClearSpec (w : ℕ) : Spec (RecoverCtx × List ℕ × List ℕ × ℕ) where
  pre := fun (ctx, outBuf, usedBuf, v) args =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cOutAddr, usedAddr, v] ∧
        v < ctx.H.n ∧ outBuf.length = ctx.H.m ∧ usedBuf.length = ctx.k ∧
        (∀ e ∈ acceptedByTail ctx.H ctx.t v, 1 ≤ outBuf.getD e 0 ∧ outBuf.getD e 0 ≤ ctx.k) ∧
        1 < 2 ^ w⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cOutAddr outBuf *
      Assn.list usedAddr usedBuf
  post := fun (ctx, outBuf, usedBuf, v) args res =>
    ⨆ (offAddr : ℕ) (targAddr : ℕ) (cOutAddr : ℕ) (usedAddr : ℕ),
      ⌜args = [offAddr, targAddr, cOutAddr, usedAddr, v] ∧ res = 0⌝ *
      Assn.adj offAddr targAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list cOutAddr outBuf *
      Assn.list usedAddr (clearRun outBuf usedBuf (acceptedByTail ctx.H ctx.t v))

/-- Explicit cost proof for `recoverClear`: `50 * d + 40` steps. -/
theorem recoverClear_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some recoverClear) :
    Meets w p fn ((recoverClearSpec w).withCost fun x _ =>
      50 * (acceptedByTail x.1.H x.1.t x.2.2.2).length + 40) := by
  sep_enter ⟨ctx, outBuf, usedBuf, v⟩ with hv hout hused hpos h1
  set G := acceptedByTail ctx.H ctx.t
  sep_apply (adj_eq offAddr targAddr ctx.H.n G).symm
  have hlo_len := length_offsets ctx.H.n G
  have hO0 : (offsets ctx.H.n G)[v]'(by omega) = start G v := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega)]
  have hO1 : (offsets ctx.H.n G)[v + 1]'(by omega) = start G v + (G v).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo; rw [hO1] at hhi
  subst hlo hhi
  have hS0 : clearRun outBuf usedBuf ((G v).take (start G v - start G v)) = usedBuf := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (Assn.list usedAddr) hS0).symm
  sep_for (fun j (tmp : ℕ × ℕ) =>
      ⟨[offAddr, targAddr, cOutAddr, usedAddr, v,
        start G v, start G v + (G v).length, j, tmp.1, tmp.2],
       start G v ≤ j,
       40 * (start G v + (G v).length - j) + 10,
       [Assn.list offAddr (offsets ctx.H.n G),
        Assn.list targAddr (targets ctx.H.n G),
        Assn.list cOutAddr outBuf,
        Assn.list usedAddr (clearRun outBuf usedBuf ((G v).take (j - start G v)))]⟩)
    with ⟨e0, nc0⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = start G v + i := ⟨j - start G v, by omega⟩
    have hi : i < (G v).length := by omega
    rw [Nat.add_sub_cancel_left, show start G v + i + 1 - start G v = i + 1 by omega,
      clearRun_take_succ outBuf usedBuf (G v) hi]
    have hlen_ub := length_clearRun outBuf usedBuf ((G v).take i)
    generalize clearRun outBuf usedBuf ((G v).take i) = ub at hlen_ub ⊢
    have hlt_T := length_targets ctx.H.n G
    have hsn := start_mono G (show v + 1 ≤ ctx.H.n by omega)
    rw [start_succ] at hsn
    have hT : (targets ctx.H.n G)[start G v + i]'(by omega) = (G v).getD i 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hv hi]
    have he_mem : (G v).getD i 0 ∈ G v := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have he_lt : (G v).getD i 0 < ctx.H.m :=
      List.mem_range.mp (List.mem_filter.mp he_mem).1
    have hnc_b := hpos _ he_mem
    sep_step
    rw [hT] at he; subst he
    have hob_get : outBuf[(G v).getD i 0]'(by omega) = outBuf.getD ((G v).getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step
    rw [hob_get] at hnc; subst hnc
    unfold clearStep
    sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_apply adj_eq offAddr targAddr ctx.H.n G
    sep_run

end Arboricity.Star
