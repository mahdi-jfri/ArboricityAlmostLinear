module

public import Arboricity.Flow.DetRunnerDefs
public import Arboricity.Flow.WordSize
public import WordRAM.Sep.BridgeRunner

/-!
# Specifications of `detRunner`: first-layer and separation-logic bridges

This file proves the first-layer simulation theorem `detRunner_spec` for `detRunner Q b`
(`Arboricity/Flow/DetRunnerDefs.lean`), lifts it to the separation-logic specification
`detRunnerSpec` (`detRunner_meets`), and proves the cost bound `detRunnerScale_cost_le` on
valid flow networks.
-/

@[expose] public section

open WordRAM.Sep

namespace Arboricity.Flow

open WordRAM

/-! ### First-layer specification of `detRunner` -/

/-- **Main first-layer specification of `detRunner Q b`.** For any deterministic program `Q` and
any guest word size `w'`, procedure `b` runs `Q` on `x` stored at `[a, a + len)` using only memory
in `[h, h + 1 + 2 ^ w')`, returns a new heap pointer `v` with
`h + 1 + out.length ≤ v ≤ h + 1 + 2 ^ w'`, writes `out` as a length-prefixed sequence at `h`,
leaves memory below `h` unchanged and memory from `v` onward zero, and runs in cost at most
`detRunnerScale Q * (cost + len + 1)`. -/
theorem detRunner_spec {w w' : ℕ} {p Q : Program} {b a len h pos : ℕ}
    {mem : ℕ → ℕ} {x out : List ℕ} {cost : ℕ} {ω ω₀ : ℕ → Bool}
    (hdet : Q.IsDeterministic)
    (hp : p.HasAt b (detRunner Q b))
    (hpos : a + len ≤ h)
    (hlen : len = x.length)
    (hlist : ListAt mem a x)
    (hzero : ZeroFrom mem h)
    (hwords : ∀ v ∈ x, v < 2 ^ w')
    (hw : h + 2 ^ w' + 2 ≤ 2 ^ w)
    (hrun : RunsTo w' Q x ω₀ out cost) :
    ∃ body o st' c_H,
      p.procs[b]? = some body ∧
      Runs w p ω body (startState [a, len, h] mem pos) o st' c_H ∧
      h + 1 + out.length ≤ o.value ∧
      o.value ≤ h + 1 + 2 ^ w' ∧
      st'.mem h = out.length ∧
      ListAt st'.mem (h + 1) out ∧
      (∀ j < h, st'.mem j = mem j) ∧
      ZeroFrom st'.mem o.value ∧
      c_H ≤ detRunnerScale Q * (cost + len + 1) := by
  have hpow : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
  have h4 : 4 ≤ 2 ^ w := four_le_two_pow_of_ge_three (by omega)
  have hlt1 : 1 < 2 ^ w := by omega
  have hw_le : w' ≤ w := le_of_lt (two_pow_lt_of_lt_pow (by omega))
  -- Unpack `RunsTo w' Q`
  rcases hrun with ⟨fuel, hrun_eq⟩
  simp only [run] at hrun_eq
  cases hex_top : exec w' Q ω₀ fuel (.call 0 0 [.const x.length])
      { mem := initMem x, regs := fun _ => 0, pos := 0 } with
  | none => simp [hex_top] at hrun_eq
  | some res_top =>
    rcases res_top with ⟨o_top, st_top, c_top⟩
    simp only [hex_top, Option.some.injEq, Prod.mk.injEq] at hrun_eq
    rcases hrun_eq with ⟨hout_eq, hcost_eq⟩
    have hruns_top : Runs w' Q ω₀ (.call 0 0 [.const x.length])
        { mem := initMem x, regs := fun _ => 0, pos := 0 } o_top st_top c_top := ⟨fuel, hex_top⟩
    rw [runs_call_iff] at hruns_top
    rcases hruns_top with ⟨vs_top, body0, o0, st0, c0, hargs_top, hproc0, hrun0, _, rfl, rfl⟩
    simp only [Function.update_self] at hout_eq
    simp only [evalArgs, Expr.eval] at hargs_top
    have hlen_lt_w' : x.length < 2 ^ w' := by
      by_contra hnot; simp [hnot] at hargs_top
    simp only [hlen_lt_w', ↓reduceIte, Option.some.injEq] at hargs_top
    subst hargs_top
    have hq_mem0 : ∀ addr, initMem x addr < 2 ^ w' := by
      intro addr
      simp only [initMem, List.getD_eq_getElem?_getD]
      cases hget : x[addr]? with
      | none => simp
      | some v => exact hwords v (List.mem_of_getElem? hget)
    have hq_regs0 : ∀ r, (startState [x.length] (initMem x) 0).regs r < 2 ^ w' := by
      intro r
      rcases r with _ | r
      · simpa [startState] using hlen_lt_w'
      · simp [startState]
    have hbody0_mem : body0 ∈ Q.procs := by
      rw [List.getElem?_eq_some_iff] at hproc0
      rcases hproc0 with ⟨h0_lt, rfl⟩
      exact List.getElem_mem h0_lt
    have hproc0_len : 0 < Q.procs.length := by
      rw [List.getElem?_eq_some_iff] at hproc0; exact hproc0.1
    have hproc_entry : p.procs[b]? = some (detRunnerEntry Q b) := by
      simpa [detRunner] using hp 0 (by simp [detRunner])
    have hproc_b1 : p.procs[b + 1]? = some (relocDetStmt Q.regBound b body0) := by
      have hhas := hp 1 (by simp [detRunner]; exact hproc0_len)
      rw [List.getElem?_eq_some_iff] at hproc0
      rcases hproc0 with ⟨_, rfl⟩
      simpa [detRunner] using hhas
    set st0H := startState [a, len, h] mem pos
    -- 1. initMax: mem[h] := len
    set st1 : State := { st0H with mem := Function.update mem h x.length }
    have hinit : Runs w p ω (.store (.reg 2) (.reg 1)) st0H .normal st1 3 := by
      rw [runs_store_iff]
      exact ⟨h, x.length, by simp [Expr.eval, st0H, startState],
        by simp [Expr.eval, st0H, startState, hlen], rfl, rfl, by simp [Expr.size]⟩
    -- 2. setBase: reg 6 := h + 1
    set st2 : State := { st1 with regs := Function.update st1.regs 6 (h + 1) }
    have hsetBase : Runs w p ω (.assign 6 (.bin .add (.reg 2) (.const 1))) st1 .normal st2 4 := by
      rw [runs_assign_iff]
      exact ⟨h + 1, by simp [Expr.eval, BinOp.eval, st1, st0H, startState, hlt1, show h + 1 < 2 ^ w by omega],
        rfl, rfl, by simp [Expr.size]⟩
    -- 3. copyIn: copyWordsStmt 0 6 1 5
    have hlist_st2 : ListAt st2.mem a x := fun i hi => by
      simp [st2, st1, show a + i ≠ h by omega, hlist i hi]
    have hcp := Link.copyWords_runs (p := p) (ω := ω) (by decide : ([0, 6, 1, 5] : List ℕ).Nodup)
      (show st2.regs 0 = a by simp [st2, st1, st0H, startState])
      (show st2.regs 6 = h + 1 by simp [st2])
      (show st2.regs 1 = x.length by simp [st2, st1, st0H, startState, hlen])
      hlist_st2 (by omega) (by omega) h4
    rcases hcp with ⟨st3, c_cp, hcp_r, hst3_list, hst3_outs, _, hst3_regs, hc_cp⟩
    -- 4. Call relocated proc 0
    set R := Q.regBound
    have h1R : 1 ≤ R := Link.one_le_regBound Q
    set callArgs : List Expr := [.reg 1] ++ List.replicate (R - 1) (.const 0) ++ [.reg 6, .reg 2]
    have hst3_1 : st3.regs 1 = x.length := by
      rw [hst3_regs 1 (by omega)]; simp [st2, st1, st0H, startState, hlen]
    have hst3_2 : st3.regs 2 = h := by
      rw [hst3_regs 2 (by omega)]; simp [st2, st1, st0H, startState]
    have hst3_6 : st3.regs 6 = h + 1 := by
      rw [hst3_regs 6 (by omega)]; simp [st2]
    have hcall_eval : evalArgs w st3 callArgs =
        some ([x.length] ++ List.replicate (R - 1) 0 ++ [h + 1, h]) :=
      Link.evalArgs_append
        (Link.evalArgs_append (by simp [evalArgs, Expr.eval, hst3_1]) Link.evalArgs_replicate_zero)
        (by simp [evalArgs, Expr.eval, hst3_6, hst3_2])
    set vs_call := [x.length] ++ List.replicate (R - 1) 0 ++ [h + 1, h]
    set st_H_call : State := startState vs_call st3.mem st3.pos
    have hlen1 : ([x.length] ++ List.replicate (R - 1) 0).length = R := by simp; omega
    have hbase_call : st_H_call.regs R = h + 1 := by
      simp only [st_H_call, startState, vs_call, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (le_of_eq hlen1), hlen1, Nat.sub_self]; simp
    have hmaxR_call : st_H_call.regs (R + 1) = h := by
      simp only [st_H_call, startState, vs_call, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen1, show R + 1 - R = 1 by omega]; simp
    have hregs_call : ∀ r < R, st_H_call.regs r = (startState [x.length] (initMem x) 0).regs r := by
      intro r hr
      simp only [st_H_call, startState, vs_call, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      rcases r with _ | r'
      · simp
      · simp [show r' < R - 1 by omega]
    have hst3_memh : st3.mem h = x.length := by
      rw [hst3_outs h (Or.inl (by omega))]; simp [st2, st1]
    have hmem_call : ∀ addr < 2 ^ w', st_H_call.mem (h + 1 + addr) = initMem x addr := by
      intro addr _
      simp only [st_H_call, startState, initMem, List.getD_eq_getElem?_getD]
      by_cases had : addr < x.length
      · rw [hst3_list addr had, List.getElem?_eq_getElem had]; rfl
      · rw [hst3_outs (h + 1 + addr) (Or.inr (by omega))]
        simp only [st2, st1, Function.update_of_ne (show h + 1 + addr ≠ h by omega)]
        rw [hzero (h + 1 + addr) (by omega), List.getElem?_eq_none (Nat.le_of_not_lt had)]; rfl
    rcases hrun0 with ⟨fuel0, hex0⟩
    have hp_reloc : ∀ f body, Q.procs[f]? = some body →
        p.procs[b + 1 + f]? = some (relocDetStmt Q.regBound b body) := by
      intro f body hfq
      rw [List.getElem?_eq_some_iff] at hfq
      rcases hfq with ⟨hf, rfl⟩
      have hhas := hp (f + 1) (by simp [detRunner]; exact hf)
      simpa [detRunner, show b + (f + 1) = b + 1 + f by omega] using hhas
    rcases runs_relocDetStmt (ω := ω) (ω₀ := ω₀) hdet hp_reloc hw_le hw fuel0 body0
        (startState [x.length] (initMem x) 0) st_H_call o0 st0 c0
        (hdet body0 hbody0_mem) (Link.regBound_le_of_mem hbody0_mem)
        hbase_call hmaxR_call hregs_call hq_regs0 hq_mem0 hmem_call
        (by simpa [st_H_call, startState, hst3_memh] using hlen_lt_w'.le) hex0 with
      ⟨st_H1, c_H1, hr_body, hc_H1, ho0_lt, _, _, _, _, _, hmem1, hMlo, hMhi, houts1⟩
    rw [show st_H_call.mem h = x.length from hst3_memh] at hMlo
    set st4 : State := { st_H1 with regs := Function.update st3.regs 7 o0.value }
    have hcall_r : Runs w p ω (.call 7 (b + 1) callArgs) st3 .normal st4
        (argsSize callArgs + c_H1 + 1) :=
      runs_call_iff.mpr ⟨vs_call, relocDetStmt R b body0, o0, st_H1, c_H1,
        hcall_eval, hproc_b1, hr_body, rfl, rfl, rfl⟩
    -- 5. loadMax, updMax, storeLen, retPtr
    set M₁ := st_H1.mem h
    set st5 : State := { st4 with regs := Function.update st4.regs 5 M₁ }
    have hloadMax : Runs w p ω (.assign 5 (.load (.reg 2))) st4 .normal st5 3 := by
      rw [runs_assign_iff]
      exact ⟨M₁, by simp [Expr.eval, st4, hst3_2, M₁], rfl, rfl, by simp [Expr.size]⟩
    set M := max M₁ o0.value
    have hupdMax : ∃ st6 c_upd,
        Runs w p ω (.cond (.bin .lt (.reg 5) (.reg 7)) (.assign 5 (.reg 7)) .nop)
          st5 .normal st6 c_upd ∧
        c_upd ≤ 6 ∧ st6.regs 5 = M ∧ st6.regs 6 = h + 1 ∧ st6.regs 2 = h ∧
        st6.regs 7 = o0.value ∧ st6.mem = st_H1.mem := by
      have he_lt : (Expr.bin .lt (.reg 5) (.reg 7)).eval w st5 =
          some (if M₁ < o0.value then 1 else 0) := by
        simp only [Expr.eval, BinOp.eval, st5, st4, Function.update_self,
          Function.update_of_ne (by decide : (7 : ℕ) ≠ 5)]
        by_cases hcmp : M₁ < o0.value <;> simp [hcmp, hlt1]
      by_cases hcmp : M₁ < o0.value
      · set st6 : State := { st5 with regs := Function.update st5.regs 5 o0.value }
        have hasgn : Runs w p ω (.assign 5 (.reg 7)) st5 .normal st6 2 :=
          runs_assign_iff.mpr ⟨o0.value, by simp [Expr.eval, st5, st4], rfl, rfl, by simp [Expr.size]⟩
        refine ⟨st6, 6, runs_cond_iff.mpr ⟨1, 2, by simpa [hcmp] using he_lt,
          by simpa using hasgn, by simp [Expr.size]⟩, le_rfl,
          by simp [st6, M, Nat.max_eq_right (le_of_lt hcmp)],
          by simp [st6, st5, st4, hst3_6], by simp [st6, st5, st4, hst3_2],
          by simp [st6, st5, st4], rfl⟩
      · refine ⟨st5, 5, runs_cond_iff.mpr ⟨0, 1, by simpa [hcmp] using he_lt,
          by simpa using runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩, by simp [Expr.size]⟩, by omega,
          by simp [st5, M, Nat.max_eq_left (Nat.le_of_not_lt hcmp)],
          by simp [st5, st4, hst3_6], by simp [st5, st4, hst3_2],
          by simp [st5, st4], rfl⟩
    rcases hupdMax with ⟨st6, c_upd, hupd_r, hc_upd, hst6_5, hst6_6, hst6_2, hst6_7, hst6_mem⟩
    set st7 : State := { st6 with mem := Function.update st6.mem h o0.value }
    have hstoreLen : Runs w p ω (.store (.reg 2) (.reg 7)) st6 .normal st7 3 :=
      runs_store_iff.mpr ⟨h, o0.value, by simp [Expr.eval, hst6_2], by simp [Expr.eval, hst6_7],
        rfl, rfl, by simp [Expr.size]⟩
    have hret_r : Runs w p ω (.ret (.bin .add (.reg 6) (.reg 5))) st7
        (.returned (h + 1 + M)) st7 4 := by
      rw [runs_ret_iff]
      have hM_le : M ≤ 2 ^ w' := max_le hMhi ho0_lt.le
      have hsum_lt : h + 1 + M < 2 ^ w := by omega
      exact ⟨h + 1 + M, by simp [Expr.eval, BinOp.eval, st7, hst6_6, hst6_5, hsum_lt],
        rfl, rfl, by simp [Expr.size]⟩
    -- Combine sequences
    have hr78 := runs_seq_iff.mpr (Or.inr ⟨st7, 3, 4, hstoreLen, hret_r, rfl⟩)
    have hr68 := runs_seq_iff.mpr (Or.inr ⟨st6, c_upd, 3 + 4 + 1, hupd_r, hr78, rfl⟩)
    have hr58 := runs_seq_iff.mpr (Or.inr ⟨st5, 3, c_upd + (3 + 4 + 1) + 1, hloadMax, hr68, rfl⟩)
    have hr48 := runs_seq_iff.mpr (Or.inr ⟨st4, argsSize callArgs + c_H1 + 1,
      3 + (c_upd + (3 + 4 + 1) + 1) + 1, hcall_r, hr58, rfl⟩)
    have hr38 := runs_seq_iff.mpr (Or.inr ⟨st3, c_cp, _, hcp_r, hr48, rfl⟩)
    have hr28 := runs_seq_iff.mpr (Or.inr ⟨st2, 4, _, hsetBase, hr38, rfl⟩)
    have hr18 := runs_seq_iff.mpr (Or.inr ⟨st1, 3, _, hinit, hr28, rfl⟩)
    have hlen_out_eq : out.length = o0.value := by rw [← hout_eq]; simp
    have hargs_sz : argsSize callArgs = R + 2 := by
      simp only [callArgs, Link.argsSize_append, Link.argsSize_replicate_const]
      simp [argsSize, Expr.size]; omega
    refine ⟨detRunnerEntry Q b, .returned (h + 1 + M), st7, _, hproc_entry,
      by simpa [detRunnerEntry, callArgs, R] using hr18, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Outcome.value]; have : o0.value ≤ M := le_max_right _ _; omega
    · simp only [Outcome.value]; have : M ≤ 2 ^ w' := max_le hMhi ho0_lt.le; omega
    · simp [st7, hlen_out_eq]
    · intro i hi
      have hlen_o : i < o0.value := by rw [hlen_out_eq] at hi; exact hi
      simp only [st7, hst6_mem, Function.update_of_ne (show h + 1 + i ≠ h by omega)]
      rw [hmem1 i (by omega)]
      calc st0.mem i = ((List.range o0.value).map st0.mem).getD i 0 := by
            simp [List.getD_eq_getElem?_getD, hlen_o]
        _ = out.getD i 0 := by rw [hout_eq]
        _ = out[i] := by simp [List.getD_eq_getElem?_getD, hi]
    · intro j hj
      simp only [st7, hst6_mem, Function.update_of_ne (show j ≠ h by omega)]
      rw [houts1 j (Or.inl hj), show st_H_call.mem = st3.mem from rfl,
        hst3_outs j (Or.inl (by omega))]
      simp [st2, st1, show j ≠ h by omega]
    · intro addr ha
      simp only [Outcome.value] at ha
      have hM1_le : M₁ ≤ M := le_max_left _ _
      simp only [st7, hst6_mem, Function.update_of_ne (show addr ≠ h by omega)]
      rw [houts1 addr (Or.inr (by omega)), show st_H_call.mem = st3.mem from rfl,
        hst3_outs addr (Or.inr (by omega))]
      simp only [st2, st1, Function.update_of_ne (show addr ≠ h by omega)]
      exact hzero addr (by omega)
    · have hc_cost : c0 + 2 = cost := by
        rw [← hcost_eq]; simp [argsSize, Expr.size]; omega
      unfold detRunnerScale
      change 3 + (4 + (c_cp + (argsSize callArgs + c_H1 + 1 +
          (3 + (c_upd + (3 + 4 + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤ (R + 40) * (cost + len + 1)
      have hc_H1' : c_H1 ≤ (R + 20) * c0 := hc_H1
      have hm1 : (R + 20) * c0 ≤ (R + 40) * c0 := Nat.mul_le_mul_right c0 (by omega)
      have hmul : (R + 40) * (cost + len + 1) =
          (R + 40) * c0 + 3 * (R + 40) + (R + 40) * len := by
        rw [← hc_cost]; ring
      have hlen_m : 17 * len ≤ (R + 40) * len := Nat.mul_le_mul_right len (by omega)
      have hcp_le : c_cp ≤ 17 * (len + 1) := by simpa [hlen] using hc_cp
      omega

/-! ### Second-layer specification of `detRunner` -/

/-- Second-layer specification of `detRunner Q b` at host word size `w`, for guest word size
function `wOf`, time bound `T`, and output property `Good`. -/
def detRunnerSpec (w : ℕ) (wOf : List ℕ → ℕ) (Q : Program) (T : List ℕ → ℕ)
    (Good : List ℕ → List ℕ → Prop) : Spec (ℕ × List ℕ × ℕ) where
  pre y args :=
    ⌜args = [y.1, y.2.1.length, y.2.2] ∧ y.1 + y.2.1.length ≤ y.2.2 ∧
      y.2.2 + 2 ^ wOf y.2.1 + 2 ≤ 2 ^ w ∧
      (∀ z ∈ y.2.1, z < 2 ^ wOf y.2.1) ∧
      ∃ out cost, RunsTo (wOf y.2.1) Q y.2.1 (fun _ => false) out cost ∧
        cost ≤ T y.2.1 ∧ Good y.2.1 out⌝ *
    $ ((detRunnerScale Q * (T y.2.1 + y.2.1.length + 1) : ℕ) : ℤ) *
    (Assn.list y.1 y.2.1 * Assn.free y.2.2 (2 ^ w - y.2.2))
  post y _ v :=
    ⨆ out : List ℕ,
      ⌜y.2.2 + 1 + out.length ≤ v ∧ v ≤ y.2.2 + 1 + 2 ^ wOf y.2.1 ∧ Good y.2.1 out⌝ *
      (Assn.list y.1 y.2.1 *
        (Assn.seq y.2.2 out *
          Assn.block (y.2.2 + 1 + out.length) (v - (y.2.2 + 1 + out.length))) *
        Assn.free v (2 ^ w - v))

/-- **`detRunner_spec` in the separation logic.** For any deterministic `Q` placed as
`detRunner Q b` at procedure `b`, procedure `b` meets `detRunnerSpec`. -/
theorem detRunner_meets {w : ℕ} {p Q : Program} {b : ℕ} {wOf : List ℕ → ℕ}
    {T : List ℕ → ℕ} {Good : List ℕ → List ℕ → Prop}
    (hdet : Q.IsDeterministic) (hp : p.HasAt b (detRunner Q b)) :
    Meets w p b (detRunnerSpec w wOf Q T Good) := by
  refine ⟨_, hp.head, fun ⟨a, x, h⟩ args => ?_⟩
  intro st ω hh hf cr hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hargs, hpos, hbud, hwords, out, cost, hrunQ, hcost, hG⟩, hx⟩ :=
    Assn.pure_credits_apply.mp hpre
  dsimp only at hargs hpos hbud hwords hrunQ hcost hG hx
  subst hargs
  set w' := wOf x with hw'
  rw [Assn.list_eq_cells] at hx
  have hpow : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
  have hH : h ≤ 2 ^ w := by omega
  obtain ⟨hc0, hbelow, rfl⟩ := Assn.cells_mul_free_top hH hx hok
  obtain ⟨hagree, hzero⟩ := heap_pre_core hH hbelow hin
  set st₀ := st.withHigh w fun _ => 0
  have hst : ∀ y < 2 ^ w, st₀.mem y = st.mem y := fun y hy =>
    show memMix w st.mem (fun _ => 0) y = st.mem y from memMix_of_lt hy
  have hlist : ListAt st₀.mem a x := fun i hi => by
    rw [hagree (a + i) (by simp; omega)]
    simp [hi]
  obtain ⟨body, o, st₁, k, hproc, hrun, hv_lo, hv_hi, hlen, houtAt, hlow, hz, hk⟩ :=
    detRunner_spec (pos := st.pos) (ω := ω) (mem := st₀.mem) hdet hp hpos rfl hlist hzero
      hwords hbud hrunQ
  rw [hp.head] at hproc
  cases hproc
  rw [show startState [a, x.length, h] st₀.mem st.pos = st₀ from
    (eq_startState_of_regs (st := st₀) hρ).symm] at hrun
  have hrun' := Runs.of_withHigh_zero hrun hw
  obtain ⟨hcells, hdisj', hin'⟩ := heap_post_core (F := ∅) (F' := ∅)
    (E := Set.Ico a (a + x.length)) (m₀ := fun y => x.getD (y - a) 0) (st := st) (st₁ := st₁)
    (H := h) (v := o.value) (by simpa using hbelow) (Set.empty_disjoint _) hH
    (by simpa using Heap.disjoint_restrict_left.mp hd) ((Heap.in_union hd).mp hin).2
    (fun y hy => by
      rw [← hst y (by have := hbelow y hy; omega)]
      simpa [hbelow y hy] using hagree y hy)
    (by omega) (by omega) hz (fun y hy _ => by rw [hlow y hy, hst y (by omega)])
    (fun y hy => absurd hy (Set.notMem_empty y))
  simp only [Set.empty_union, Set.sdiff_empty, Assn.cells_empty, one_mul] at hcells hdisj' hin'
  have hk_bound : k ≤ detRunnerScale Q * (T x + x.length + 1) :=
    le_trans hk (Nat.mul_le_mul_left _ (by omega))
  refine ⟨o, st₁.withHigh w st.mem, k, _, cr - k, hrun', ?_, hdisj', hin',
    Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok), by omega⟩
  refine Assn.mul_gc_of_le (c := 0) ((Assn.iSup_apply _ _ _).mpr ⟨out, ?_⟩) (by omega)
  refine Assn.pure_mul_apply.mpr ⟨⟨hv_lo, hv_hi, hG⟩, ?_⟩
  rw [← Assn.list_eq_cells] at hcells
  have hnew : Assn.cells (Set.Ico h o.value) st₁.mem ≤
      Assn.seq h out * Assn.block (h + 1 + out.length) (o.value - (h + 1 + out.length)) := by
    have heq : o.value = h + 1 + (o.value - (h + 1)) := by omega
    have hsub : o.value - (h + 1) - out.length = o.value - (h + 1 + out.length) := by omega
    conv_lhs => rw [heq]
    simpa [hsub] using Assn.cells_Ico_le_seq_block hlen houtAt (by omega : out.length ≤ o.value - (h + 1))
  have key : Assn.cells (Set.Ico h o.value) st₁.mem * Assn.list a x *
      Assn.free o.value (2 ^ w - o.value) ≤
      Assn.list a x *
        (Assn.seq h out * Assn.block (h + 1 + out.length) (o.value - (h + 1 + out.length))) *
        Assn.free o.value (2 ^ w - o.value) := by
    rw [mul_comm (Assn.cells _ _) (Assn.list a x)]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hnew) le_rfl
  exact key _ _ hcells

/-- Cost bound for `detRunner Q b` on a valid flow network:
`detRunnerScale Q * (T N + |N.encode| + 1) ≤ flowDebtFactor Q * (T N + a)`. -/
theorem detRunnerScale_cost_le (Q : Program) (T : Network → ℕ) {N : Network}
    (hN : N.IsFlowNetwork) (ha : 1 ≤ N.arcs.length) :
    detRunnerScale Q * (T N + N.encode.length + 1) ≤
      flowDebtFactor Q * (T N + N.arcs.length) := by
  have hlen := encode_length_le_mul hN ha
  unfold flowDebtFactor
  rw [Nat.mul_comm 12, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

end Arboricity.Flow
