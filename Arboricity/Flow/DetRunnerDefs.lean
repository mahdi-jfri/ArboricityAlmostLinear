module

public import WordRAM.Link
public import WordRAM.Exec

/-!
# Deterministic whole-program runner independent of the guest word-size constant

Theorem 2 (`PartitionStatement` in `Arboricity/Statement/Main.lean`) asks for a map
`P : Program → Program` that transforms any deterministic minimum-cost flow solver `Q` (with an
arbitrary unknown word-size constant `c'`) into a deterministic program `P Q`. Because `c'` is
quantified after `P`, `P Q` cannot bake `c'` into `WordRAM.runner Q c' b`.

This file provides a general deterministic runner `detRunner Q b : List Stmt` that depends only
on `Q` and its procedure base `b`:

* Every relocated `.store` updates a high-water mark stored in `mem[h]` (the cell just below
  `Q`'s relocated memory `[h + 1, h + 1 + 2 ^ w')`) to `max(mem[h], addr + 1)`.
* On return, `detRunnerEntry Q b` reads the high-water mark `M`, updates it with `out.length`,
  stores `out.length` at `h`, and returns the new heap pointer `h' = h + 1 + max M out.length`.
  Because every write of `Q` at word size `w'` has address `< 2 ^ w'`, we have
  `h + 1 + out.length ≤ h' ≤ h + 1 + 2 ^ w'`, and every cell from `h'` onward remains zero.
* Every statement of `detRunner Q b` is `Stmt.NoRand` (`detRunner_noRand`).
* `detRunner_spec` proves the first-layer simulation theorem, and `detRunner_meets` lifts it to
  the separation-logic specification `detRunnerSpec`.
* `flowDebtFactor Q := 12 * detRunnerScale Q` gives the cost bound `detRunnerScale_cost_le`
  depending only on `Q`.
-/

@[expose] public section

namespace Arboricity.Flow

open WordRAM

/-- Constant factor in the cost bound of `detRunner Q b`. -/
def detRunnerScale (Q : Program) : ℕ :=
  Q.regBound + 40

/-- Debt multiplier `D` for `solveNet` using `detRunner Q b`, depending only on `Q`. -/
def flowDebtFactor (Q : Program) : ℕ :=
  12 * detRunnerScale Q

/-- Relocate a deterministic statement of `Q` to procedure base `b + 1`, with `base = reg R`
(`h + 1`), `maxEndAddr = reg (R + 1)` (`h`), and scratch register `R + 2`. Every store updates
`mem[h]` to `max(mem[h], addr + 1)`. -/
def relocDetStmt (R b : ℕ) : Stmt → Stmt
  | .nop => .nop
  | .assign r e => .assign r (relocExpr R e)
  | .store a e =>
    .seq (.assign (R + 2) (relocExpr R a))
      (.seq (.store (.bin .add (.reg R) (.reg (R + 2))) (relocExpr R e))
        (.cond (.bin .lt (.load (.reg (R + 1))) (.bin .add (.reg (R + 2)) (.const 1)))
          (.store (.reg (R + 1)) (.bin .add (.reg (R + 2)) (.const 1)))
          .nop))
  | .rand _ => .nop
  | .seq s t => .seq (relocDetStmt R b s) (relocDetStmt R b t)
  | .cond e s t => .cond (relocExpr R e) (relocDetStmt R b s) (relocDetStmt R b t)
  | .loop e body => .loop (relocExpr R e) (relocDetStmt R b body)
  | .call r f args =>
    .call r (b + 1 + f)
      (args.map (relocExpr R) ++ List.replicate (R - args.length) (.const 0) ++
        [.reg R, .reg (R + 1)])
  | .ret e => .ret (relocExpr R e)

/-- Entry procedure (at index `b`) of `detRunner Q b`, taking arguments `[a, len, h]`. -/
def detRunnerEntry (Q : Program) (b : ℕ) : Stmt :=
  let R := Q.regBound
  let initMax := .store (.reg 2) (.reg 1)
  let setBase := .assign 6 (.bin .add (.reg 2) (.const 1))
  let copyIn := copyWordsStmt 0 6 1 5
  let callArgs := [.reg 1] ++ List.replicate (R - 1) (.const 0) ++ [.reg 6, .reg 2]
  let runQ := .call 7 (b + 1) callArgs
  let loadMax := .assign 5 (.load (.reg 2))
  let updMax := .cond (.bin .lt (.reg 5) (.reg 7)) (.assign 5 (.reg 7)) .nop
  let storeLen := .store (.reg 2) (.reg 7)
  let retPtr := .ret (.bin .add (.reg 6) (.reg 5))
  .seq initMax (.seq setBase (.seq copyIn (.seq runQ
    (.seq loadMax (.seq updMax (.seq storeLen retPtr))))))

/-- Module for running a deterministic program `Q` inside a host program starting at procedure
index `b`, without depending on `Q`'s word-size constant `c'`. -/
def detRunner (Q : Program) (b : ℕ) : List Stmt :=
  detRunnerEntry Q b :: Q.procs.map (relocDetStmt Q.regBound b)

/-! ### Determinism of `detRunner` -/

theorem relocDetStmt_noRand (R b : ℕ) (s : Stmt) : (relocDetStmt R b s).NoRand := by
  induction s with
  | nop | assign _ _ | rand _ | call _ _ _ | ret _ => simp [relocDetStmt, Stmt.NoRand]
  | store _ _ => simp [relocDetStmt, Stmt.NoRand]
  | seq _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | cond _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | loop _ _ ih => exact ih

theorem detRunnerEntry_noRand (Q : Program) (b : ℕ) : (detRunnerEntry Q b).NoRand := by
  simp [detRunnerEntry, copyWordsStmt, Stmt.NoRand]

theorem detRunner_noRand (Q : Program) (b : ℕ) : ∀ s ∈ detRunner Q b, s.NoRand := by
  intro s hs
  simp only [detRunner, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨t, -, rfl⟩
  · exact detRunnerEntry_noRand Q b
  · exact relocDetStmt_noRand Q.regBound b t

/-! ### Expression and statement simulation -/

theorem two_pow_lt_of_lt_pow {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_contra hle
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hle)
  omega

theorem four_le_two_pow_of_ge_three {w : ℕ} (h : 3 ≤ 2 ^ w) : 4 ≤ 2 ^ w := by
  rcases w with _ | _ | w
  · simp at h
  · simp at h
  · have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [pow_succ, pow_succ]
    omega

private theorem eval_relocExpr_det {w w' R h : ℕ} {e : Expr} {st_Q st_H : State} {v : ℕ}
    (hw_le : w' ≤ w) (hh : h + 1 + 2 ^ w' ≤ 2 ^ w)
    (he_reg : e.regBound ≤ R)
    (hregs : ∀ r < R, st_H.regs r = st_Q.regs r)
    (hbase : st_H.regs R = h + 1)
    (hq_regs : ∀ r, st_Q.regs r < 2 ^ w')
    (hq_mem : ∀ a, st_Q.mem a < 2 ^ w')
    (hmem : ∀ a < 2 ^ w', st_H.mem (h + 1 + a) = st_Q.mem a)
    (he : e.eval w' st_Q = some v) :
    (relocExpr R e).eval w st_H = some v ∧ v < 2 ^ w' := by
  have hpow_le : 2 ^ w' ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw_le
  induction e generalizing v with
  | const k =>
    simp only [Expr.eval] at he
    split_ifs at he with hk
    cases he
    exact ⟨by simp [relocExpr, Expr.eval, lt_of_lt_of_le hk hpow_le], hk⟩
  | reg r =>
    simp only [Expr.eval, Option.some.injEq] at he
    subst he
    have hr : r < R := by simpa [Expr.regBound] using he_reg
    simp [relocExpr, Expr.eval, hregs r hr, hq_regs r]
  | load addr ih =>
    simp only [Expr.eval, Option.map_eq_some_iff] at he
    rcases he with ⟨addr_val, ha_eval, rfl⟩
    rcases ih (by simpa [Expr.regBound] using he_reg) ha_eval with ⟨ha_H, ha_lt⟩
    have hsum_lt : h + 1 + addr_val < 2 ^ w := by omega
    simp only [relocExpr, Expr.eval, BinOp.eval, hbase, ha_H, hsum_lt, ↓reduceIte,
      Option.map_some]
    exact ⟨congrArg some (hmem addr_val ha_lt), hq_mem addr_val⟩
  | bin op a b iha ihb =>
    simp only [Expr.eval] at he
    cases ha : a.eval w' st_Q with
    | none => simp [ha] at he
    | some x =>
      cases hb : b.eval w' st_Q with
      | none => simp [ha, hb] at he
      | some y =>
        simp only [ha, hb] at he
        split_ifs at he with hxy
        cases he
        simp only [Expr.regBound, max_le_iff] at he_reg
        rcases iha he_reg.1 ha with ⟨ha_H, _⟩
        rcases ihb he_reg.2 hb with ⟨hb_H, _⟩
        exact ⟨by simp [relocExpr, Expr.eval, ha_H, hb_H, lt_of_lt_of_le hxy hpow_le], hxy⟩

private theorem evalArgs_reloc_det {w w' R h : ℕ} {args : List Expr} {st_Q st_H : State}
    {vs : List ℕ}
    (hw_le : w' ≤ w) (hh : h + 1 + 2 ^ w' ≤ 2 ^ w)
    (hargs_reg : argsRegBound args ≤ R)
    (hregs : ∀ r < R, st_H.regs r = st_Q.regs r)
    (hbase : st_H.regs R = h + 1)
    (hq_regs : ∀ r, st_Q.regs r < 2 ^ w')
    (hq_mem : ∀ a, st_Q.mem a < 2 ^ w')
    (hmem : ∀ a < 2 ^ w', st_H.mem (h + 1 + a) = st_Q.mem a)
    (hargs : evalArgs w' st_Q args = some vs) :
    evalArgs w st_H (args.map (relocExpr R)) = some vs ∧ vs.length = args.length ∧
      (∀ v ∈ vs, v < 2 ^ w') := by
  induction args generalizing vs with
  | nil =>
    simp only [evalArgs, Option.some.injEq] at hargs
    subst hargs
    simp [evalArgs]
  | cons e es ih =>
    simp only [evalArgs] at hargs
    cases he : e.eval w' st_Q with
    | none => simp [he] at hargs
    | some x =>
      cases hes : evalArgs w' st_Q es with
      | none => simp [he, hes] at hargs
      | some xs =>
        simp only [he, hes, Option.some.injEq] at hargs
        subst hargs
        simp only [argsRegBound, max_le_iff] at hargs_reg
        rcases eval_relocExpr_det hw_le hh hargs_reg.1 hregs hbase hq_regs hq_mem hmem he with
          ⟨he_H, hx_lt⟩
        rcases ih hargs_reg.2 hes with ⟨hes_H, hlen, hxs_lt⟩
        refine ⟨by simp [evalArgs, he_H, hes_H], by simp [hlen], ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx_lt
        · exact hxs_lt v hv'

/-- Simulation of relocated deterministic statements, tracking the high-water mark in `mem[h]`. -/
theorem runs_relocDetStmt {w w' h b : ℕ} {Q p : Program} {ω ω₀ : ℕ → Bool}
    (hdet : Q.IsDeterministic)
    (hp : ∀ f body, Q.procs[f]? = some body →
      p.procs[b + 1 + f]? = some (relocDetStmt Q.regBound b body))
    (hw_le : w' ≤ w) (hh : h + 2 ^ w' + 2 ≤ 2 ^ w) :
    ∀ fuel s st_Q st_H o st_Q' c_Q,
      s.NoRand →
      s.regBound ≤ Q.regBound →
      st_H.regs Q.regBound = h + 1 →
      st_H.regs (Q.regBound + 1) = h →
      (∀ r < Q.regBound, st_H.regs r = st_Q.regs r) →
      (∀ r, st_Q.regs r < 2 ^ w') →
      (∀ a, st_Q.mem a < 2 ^ w') →
      (∀ a < 2 ^ w', st_H.mem (h + 1 + a) = st_Q.mem a) →
      st_H.mem h ≤ 2 ^ w' →
      exec w' Q ω₀ fuel s st_Q = some (o, st_Q', c_Q) →
      ∃ st_H' c_H,
        Runs w p ω (relocDetStmt Q.regBound b s) st_H o st_H' c_H ∧
        c_H ≤ (Q.regBound + 20) * c_Q ∧
        o.value < 2 ^ w' ∧
        st_H'.regs Q.regBound = h + 1 ∧
        st_H'.regs (Q.regBound + 1) = h ∧
        (∀ r < Q.regBound, st_H'.regs r = st_Q'.regs r) ∧
        (∀ r, st_Q'.regs r < 2 ^ w') ∧
        (∀ a, st_Q'.mem a < 2 ^ w') ∧
        (∀ a < 2 ^ w', st_H'.mem (h + 1 + a) = st_Q'.mem a) ∧
        st_H.mem h ≤ st_H'.mem h ∧
        st_H'.mem h ≤ 2 ^ w' ∧
        (∀ addr, addr < h ∨ h + 1 + st_H'.mem h ≤ addr → st_H'.mem addr = st_H.mem addr) := by
  set R := Q.regBound
  have h1R : 1 ≤ R := Link.one_le_regBound Q
  have hpow_pos : 0 < 2 ^ w' := Nat.two_pow_pos w'
  have hpow : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
  have h4 : 4 ≤ 2 ^ w := four_le_two_pow_of_ge_three (by omega)
  have hlt1 : 1 < 2 ^ w := by omega
  have hhh : h + 1 + 2 ^ w' ≤ 2 ^ w := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro s st_Q st_H o st_Q' c_Q _ _ _ _ _ _ _ _ _ hex
    simp [exec] at hex
  | succ fuel ih =>
    intro s st_Q st_H o st_Q' c_Q hnr hs_reg hbase hmaxR hregs hq_regs hq_mem hmem hM hex
    cases s with
    | nop =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      exact ⟨st_H, 1, runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩, by omega, hpow_pos,
        hbase, hmaxR, hregs, hq_regs, hq_mem, hmem, le_rfl, hM, fun _ _ => rfl⟩
    | rand r =>
      exact absurd hnr id
    | assign r e =>
      simp only [exec] at hex
      cases he : e.eval w' st_Q with
      | none => simp [he] at hex
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl⟩
        simp only [Stmt.regBound, max_le_iff] at hs_reg
        rcases eval_relocExpr_det hw_le hhh hs_reg.2 hregs hbase hq_regs hq_mem hmem he with
          ⟨he_H, hv_lt⟩
        set st_H' : State := { st_H with regs := Function.update st_H.regs r v }
        have hc_eq : (relocExpr R e).size + 1 ≤ (R + 20) * (e.size + 1) := by
          have h1 := Link.relocExpr_size_le R e
          have h2 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
          have hmul : (R + 20) * (e.size + 1) = (R + 20) * e.size + (R + 20) := by ring
          omega
        refine ⟨st_H', (relocExpr R e).size + 1, runs_assign_iff.mpr ⟨v, he_H, rfl, rfl, rfl⟩,
          hc_eq, hpow_pos, ?_, ?_, ?_, ?_, hq_mem, hmem, le_rfl, hM, fun _ _ => rfl⟩
        · simp [st_H', hbase, show R ≠ r by omega]
        · simp [st_H', hmaxR, show R + 1 ≠ r by omega]
        · intro r' hr'
          by_cases hrr' : r' = r
          · subst hrr'; simp [st_H']
          · simp [st_H', hrr', hregs r' hr']
        · intro r'
          by_cases hrr' : r' = r
          · subst hrr'; simpa using hv_lt
          · simp [Function.update, hrr', hq_regs r']
    | store a e =>
      simp only [exec] at hex
      cases ha : a.eval w' st_Q with
      | none => simp [ha] at hex
      | some addr_v =>
        cases he : e.eval w' st_Q with
        | none => simp [ha, he] at hex
        | some val_v =>
          simp only [ha, he, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          simp only [Stmt.regBound, max_le_iff] at hs_reg
          rcases eval_relocExpr_det hw_le hhh hs_reg.1 hregs hbase hq_regs hq_mem hmem ha with
            ⟨ha_H, haddr_lt⟩
          set st1 : State := { st_H with regs := Function.update st_H.regs (R + 2) addr_v }
          have hs1 : Runs w p ω (.assign (R + 2) (relocExpr R a)) st_H .normal st1
              ((relocExpr R a).size + 1) :=
            runs_assign_iff.mpr ⟨addr_v, ha_H, rfl, rfl, rfl⟩
          have hst1_regs : ∀ r < R, st1.regs r = st_Q.regs r := fun r hr => by
            simp [st1, show r ≠ R + 2 by omega, hregs r hr]
          have hst1_base : st1.regs R = h + 1 := by simp [st1, hbase]
          have hst1_maxR : st1.regs (R + 1) = h := by simp [st1, hmaxR]
          have hst1_r2 : st1.regs (R + 2) = addr_v := by simp [st1]
          rcases eval_relocExpr_det hw_le hhh hs_reg.2 hst1_regs hst1_base hq_regs hq_mem hmem he with
            ⟨he_H, hval_lt⟩
          have hsum_lt : h + 1 + addr_v < 2 ^ w := by omega
          have haddr_H : (Expr.bin .add (.reg R) (.reg (R + 2))).eval w st1 =
              some (h + 1 + addr_v) := by
            simp [Expr.eval, BinOp.eval, hst1_base, hst1_r2, hsum_lt]
          set st2 : State := { st1 with mem := Function.update st1.mem (h + 1 + addr_v) val_v }
          have hs2 : Runs w p ω (.store (.bin .add (.reg R) (.reg (R + 2))) (relocExpr R e))
              st1 .normal st2 (3 + (relocExpr R e).size + 1) :=
            runs_store_iff.mpr ⟨h + 1 + addr_v, val_v, haddr_H, he_H, rfl, rfl, by simp [Expr.size]⟩
          have haddr1_lt : addr_v + 1 < 2 ^ w := by omega
          have hst2_memh : st2.mem h = st_H.mem h := by
            simp [st2, st1, show h ≠ h + 1 + addr_v by omega]
          have hcond_eval :
              (Expr.bin .lt (.load (.reg (R + 1))) (.bin .add (.reg (R + 2)) (.const 1))).eval w st2 =
                some (if st_H.mem h < addr_v + 1 then 1 else 0) := by
            simp only [Expr.eval, BinOp.eval, st2, hst1_maxR, hst1_r2, hlt1, haddr1_lt, ↓reduceIte,
              Option.map_some]
            rw [Function.update_of_ne (show h ≠ h + 1 + addr_v by omega)]
            by_cases hcmp : st_H.mem h < addr_v + 1 <;> simp [st1, hcmp, hlt1]
          have hupd : ∃ st3 c3,
              Runs w p ω
                (.cond (.bin .lt (.load (.reg (R + 1))) (.bin .add (.reg (R + 2)) (.const 1)))
                  (.store (.reg (R + 1)) (.bin .add (.reg (R + 2)) (.const 1))) .nop)
                st2 .normal st3 c3 ∧
              c3 ≤ 12 ∧
              st3.regs = st1.regs ∧
              st3.mem h = max (st_H.mem h) (addr_v + 1) ∧
              (∀ addr, addr ≠ h → st3.mem addr = st2.mem addr) := by
            by_cases hcmp : st_H.mem h < addr_v + 1
            · set st3 : State := { st2 with mem := Function.update st2.mem h (addr_v + 1) }
              have hst_upd : Runs w p ω
                  (.store (.reg (R + 1)) (.bin .add (.reg (R + 2)) (.const 1)))
                  st2 .normal st3 5 := by
                rw [runs_store_iff]
                refine ⟨h, addr_v + 1, by simp [Expr.eval, st2, hst1_maxR],
                  by simp [Expr.eval, BinOp.eval, st2, hst1_r2, hlt1, haddr1_lt],
                  rfl, rfl, by simp [Expr.size]⟩
              refine ⟨st3, 6 + 5 + 1, runs_cond_iff.mpr ⟨1, 5, by simpa [hcmp] using hcond_eval,
                by simpa using hst_upd, by simp [Expr.size]⟩, by omega, rfl, ?_, ?_⟩
              · simp [st3, Nat.max_eq_right (le_of_lt hcmp)]
              · intro addr hne; simp [st3, hne]
            · refine ⟨st2, 6 + 1 + 1, runs_cond_iff.mpr ⟨0, 1, by simpa [hcmp] using hcond_eval,
                by simpa using runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩, by simp [Expr.size]⟩,
                by omega, rfl, ?_, fun _ _ => rfl⟩
              rw [hst2_memh, Nat.max_eq_left (Nat.le_of_not_lt hcmp)]
          rcases hupd with ⟨st3, c3, hs3, hc3, hst3_regs, hst3_memh, hst3_other⟩
          have hseq23 := runs_seq_iff.mpr (Or.inr ⟨st2, 3 + (relocExpr R e).size + 1, c3, hs2, hs3, rfl⟩)
          have hseq123 := runs_seq_iff.mpr (Or.inr ⟨st1, (relocExpr R a).size + 1,
            3 + (relocExpr R e).size + 1 + c3 + 1, hs1, hseq23, rfl⟩)
          have hc_eq : (relocExpr R a).size + 1 + (3 + (relocExpr R e).size + 1 + c3 + 1) + 1 ≤
              (R + 20) * (a.size + e.size + 1) := by
            have h1 := Link.relocExpr_size_le R a
            have h2 := Link.relocExpr_size_le R e
            have h3 : 3 * a.size ≤ (R + 20) * a.size := Nat.mul_le_mul_right a.size (by omega)
            have h4 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
            have hmul : (R + 20) * (a.size + e.size + 1) =
                (R + 20) * a.size + (R + 20) * e.size + (R + 20) := by ring
            omega
          refine ⟨st3, _, hseq123, hc_eq, hpow_pos,
            by rw [hst3_regs]; exact hst1_base, by rw [hst3_regs]; exact hst1_maxR,
            fun r hr => by rw [hst3_regs]; exact hst1_regs r hr, hq_regs, ?_, ?_, ?_, ?_, ?_⟩
          · intro addr'
            by_cases ha' : addr' = addr_v
            · subst ha'; simpa using hval_lt
            · simp [Function.update, ha', hq_mem addr']
          · intro addr' haddr'
            rw [hst3_other (h + 1 + addr') (by omega)]
            by_cases ha' : addr' = addr_v
            · subst ha'; simp [st2]
            · simp [st2, st1, Function.update, ha', hmem addr' haddr']
          · rw [hst3_memh]; exact le_max_left _ _
          · rw [hst3_memh]; exact max_le hM (by omega)
          · intro addr haddr
            rw [hst3_memh] at haddr
            have hne_h : addr ≠ h := by omega
            have hne_v : addr ≠ h + 1 + addr_v := by
              rcases haddr with hlt | hge
              · omega
              · have : addr_v + 1 ≤ max (st_H.mem h) (addr_v + 1) := le_max_right _ _
                omega
            rw [hst3_other addr hne_h]
            simp [st2, st1, hne_v]
    | seq s₁ s₂ =>
      simp only [exec] at hex
      simp only [Stmt.regBound, max_le_iff] at hs_reg
      rcases hnr with ⟨hnr1, hnr2⟩
      cases hs₁ : exec w' Q ω₀ fuel s₁ st_Q with
      | none => simp [hs₁] at hex
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v =>
          simp only [hs₁, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          rcases ih s₁ st_Q st_H (.returned v) st₁ c₁ hnr1 hs_reg.1 hbase hmaxR hregs hq_regs
              hq_mem hmem hM hs₁ with
            ⟨st_H', c_H1, hr1, hc1, hv_lt, hb', hmR', hregs', hqr', hqm', hmm', hMlo, hMhi, houts⟩
          refine ⟨st_H', c_H1 + 1, runs_seq_iff.mpr (Or.inl ⟨v, c_H1, hr1, rfl, rfl⟩),
            ?_, hv_lt, hb', hmR', hregs', hqr', hqm', hmm', hMlo, hMhi, houts⟩
          have : (R + 20) * (c₁ + 1) = (R + 20) * c₁ + (R + 20) := by ring
          omega
        | normal =>
          simp only [hs₁] at hex
          cases hs₂ : exec w' Q ω₀ fuel s₂ st₁ with
          | none => simp [hs₂] at hex
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [hs₂, Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            rcases ih s₁ st_Q st_H .normal st₁ c₁ hnr1 hs_reg.1 hbase hmaxR hregs hq_regs
                hq_mem hmem hM hs₁ with
              ⟨st_H1, c_H1, hr1, hc1, _, hb1, hmR1, hregs1, hqr1, hqm1, hmm1, hMlo1, hMhi1, houts1⟩
            rcases ih s₂ st₁ st_H1 o₂ st₂ c₂ hnr2 hs_reg.2 hb1 hmR1 hregs1 hqr1
                hqm1 hmm1 hMhi1 hs₂ with
              ⟨st_H', c_H2, hr2, hc2, ho', hb', hmR', hregs', hqr', hqm', hmm', hMlo2, hMhi2, houts2⟩
            refine ⟨st_H', c_H1 + c_H2 + 1, runs_seq_iff.mpr (Or.inr ⟨st_H1, c_H1, c_H2, hr1, hr2, rfl⟩),
              ?_, ho', hb', hmR', hregs', hqr', hqm', hmm', le_trans hMlo1 hMlo2, hMhi2, ?_⟩
            · have : (R + 20) * (c₁ + c₂ + 1) = (R + 20) * c₁ + (R + 20) * c₂ + (R + 20) := by ring
              omega
            · intro addr haddr
              rw [houts2 addr haddr, houts1 addr (by rcases haddr with hlt | hge <;> omega)]
    | cond e s₁ s₂ =>
      simp only [exec] at hex
      rcases hnr with ⟨hnr1, hnr2⟩
      cases he : e.eval w' st_Q with
      | none => simp [he] at hex
      | some v =>
        simp only [he] at hex
        cases hbr : exec w' Q ω₀ fuel (if v = 0 then s₂ else s₁) st_Q with
        | none => simp [hbr] at hex
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          simp only [Stmt.regBound, max_le_iff] at hs_reg
          rcases eval_relocExpr_det hw_le hhh hs_reg.1 hregs hbase hq_regs hq_mem hmem he with
            ⟨he_H, _⟩
          have hbr_nr : (if v = 0 then s₂ else s₁).NoRand := by split_ifs <;> assumption
          have hbr_reg : (if v = 0 then s₂ else s₁).regBound ≤ R := by
            split_ifs <;> [exact hs_reg.2.2; exact hs_reg.2.1]
          have hbr_reloc : relocDetStmt R b (if v = 0 then s₂ else s₁) =
              if v = 0 then relocDetStmt R b s₂ else relocDetStmt R b s₁ := by
            split_ifs <;> rfl
          rcases ih (if v = 0 then s₂ else s₁) st_Q st_H o₁ st₁ c₁ hbr_nr hbr_reg hbase hmaxR
              hregs hq_regs hq_mem hmem hM hbr with
            ⟨st_H', c_H1, hr_br, hc1, ho', hb', hmR', hregs', hqr', hqm', hmm', hMlo, hMhi, houts⟩
          rw [hbr_reloc] at hr_br
          have hc_eq : (relocExpr R e).size + c_H1 + 1 ≤ (R + 20) * (e.size + c₁ + 1) := by
            have h1 := Link.relocExpr_size_le R e
            have h2 : (R + 20) * (e.size + c₁ + 1) =
                (R + 20) * e.size + (R + 20) * c₁ + (R + 20) := by ring
            have h3 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
            omega
          exact ⟨st_H', (relocExpr R e).size + c_H1 + 1,
            runs_cond_iff.mpr ⟨v, c_H1, he_H, hr_br, rfl⟩,
            hc_eq, ho', hb', hmR', hregs', hqr', hqm', hmm', hMlo, hMhi, houts⟩
    | loop e body =>
      simp only [exec] at hex
      cases he : e.eval w' st_Q with
      | none => simp [he] at hex
      | some v =>
        simp only [he] at hex
        have hs_reg' := hs_reg
        simp only [Stmt.regBound, max_le_iff] at hs_reg
        rcases eval_relocExpr_det hw_le hhh hs_reg.1 hregs hbase hq_regs hq_mem hmem he with
          ⟨he_H, _⟩
        by_cases hv : v = 0
        · subst hv
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          have hc_eq : (relocExpr R e).size + 1 ≤ (R + 20) * (e.size + 1) := by
            have h1 := Link.relocExpr_size_le R e
            have h2 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
            have hmul : (R + 20) * (e.size + 1) = (R + 20) * e.size + (R + 20) := by ring
            omega
          exact ⟨st_H, (relocExpr R e).size + 1, runs_loop_iff.mpr (Or.inl ⟨he_H, rfl, rfl, rfl⟩),
            hc_eq, hpow_pos, hbase, hmaxR, hregs, hq_regs, hq_mem, hmem, le_rfl, hM, fun _ _ => rfl⟩
        · simp only [hv, ↓reduceIte] at hex
          cases hbody : exec w' Q ω₀ fuel body st_Q with
          | none => simp [hbody] at hex
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              rcases ih body st_Q st_H (.returned u) st₁ c₁ hnr hs_reg.2 hbase hmaxR hregs
                  hq_regs hq_mem hmem hM hbody with
                ⟨st_H', c_H1, hr1, hc1, hu_lt, hb', hmR', hregs', hqr', hqm', hmm', hMlo, hMhi, houts⟩
              have hc_eq : (relocExpr R e).size + c_H1 + 1 ≤ (R + 20) * (e.size + c₁ + 1) := by
                have h1 := Link.relocExpr_size_le R e
                have h2 : (R + 20) * (e.size + c₁ + 1) =
                    (R + 20) * e.size + (R + 20) * c₁ + (R + 20) := by ring
                have h3 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
                omega
              exact ⟨st_H', (relocExpr R e).size + c_H1 + 1,
                runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, c_H1, he_H, hv, hr1, rfl, rfl⟩)),
                hc_eq, hu_lt, hb', hmR', hregs', hqr', hqm', hmm', hMlo, hMhi, houts⟩
            | normal =>
              simp only [hbody] at hex
              cases hloop : exec w' Q ω₀ fuel (.loop e body) st₁ with
              | none => simp [hloop] at hex
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl, rfl⟩
                rcases ih body st_Q st_H .normal st₁ c₁ hnr hs_reg.2 hbase hmaxR hregs
                    hq_regs hq_mem hmem hM hbody with
                  ⟨st_H1, c_H1, hr1, hc1, _, hb1, hmR1, hregs1, hqr1, hqm1, hmm1, hMlo1, hMhi1, houts1⟩
                rcases ih (.loop e body) st₁ st_H1 o₂ st₂ c₂ hnr hs_reg' hb1 hmR1 hregs1
                    hqr1 hqm1 hmm1 hMhi1 hloop with
                  ⟨st_H', c_H2, hr2, hc2, ho', hb', hmR', hregs', hqr', hqm', hmm', hMlo2, hMhi2, houts2⟩
                have hc_eq : (relocExpr R e).size + c_H1 + c_H2 + 1 ≤
                    (R + 20) * (e.size + c₁ + c₂ + 1) := by
                  have h1 := Link.relocExpr_size_le R e
                  have h2 : (R + 20) * (e.size + c₁ + c₂ + 1) =
                      (R + 20) * e.size + (R + 20) * c₁ + (R + 20) * c₂ + (R + 20) := by ring
                  have h3 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
                  omega
                refine ⟨st_H', (relocExpr R e).size + c_H1 + c_H2 + 1,
                  runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st_H1, c_H1, c_H2, he_H, hv, hr1, hr2, rfl⟩)),
                  hc_eq, ho', hb', hmR', hregs', hqr', hqm', hmm', le_trans hMlo1 hMlo2, hMhi2, ?_⟩
                intro addr haddr
                rw [houts2 addr haddr, houts1 addr (by rcases haddr with hlt | hge <;> omega)]
    | call r f args =>
      simp only [exec] at hex
      cases hargs : evalArgs w' st_Q args with
      | none => simp [hargs] at hex
      | some vs =>
        cases hproc : Q.procs[f]? with
        | none => simp [hargs, hproc] at hex
        | some body =>
          simp only [hargs, hproc] at hex
          cases hbody : exec w' Q ω₀ fuel body { st_Q with regs := fun i => vs.getD i 0 } with
          | none => simp only [hbody] at hex; cases hex
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            simp only [Stmt.regBound, max_le_iff] at hs_reg
            rcases hs_reg with ⟨hr_R, hargs_len, hargs_rb⟩
            rcases evalArgs_reloc_det hw_le hhh hargs_rb hregs hbase hq_regs hq_mem hmem hargs with
              ⟨hargs_H, hvs_len, hvs_lt⟩
            have hbody_mem : body ∈ Q.procs := by
              rw [List.getElem?_eq_some_iff] at hproc
              rcases hproc with ⟨hf_lt', rfl⟩
              exact List.getElem_mem hf_lt'
            have hbody_nr : body.NoRand := hdet body hbody_mem
            have hbody_rb : body.regBound ≤ R := Link.regBound_le_of_mem hbody_mem
            have hproc_H : p.procs[b + 1 + f]? = some (relocDetStmt R b body) := hp f body hproc
            let pad : List Expr := List.replicate (R - args.length) (.const 0)
            let extra : List Expr := [.reg R, .reg (R + 1)]
            let fullArgs : List Expr := args.map (relocExpr R) ++ pad ++ extra
            have hpad_eval : evalArgs w st_H pad = some (List.replicate (R - args.length) 0) :=
              Link.evalArgs_replicate_zero (w := w)
            have hextra_eval : evalArgs w st_H extra = some [h + 1, h] := by
              simp [extra, evalArgs, Expr.eval, hbase, hmaxR]
            have hfull_eval : evalArgs w st_H fullArgs =
                some (vs ++ List.replicate (R - args.length) 0 ++ [h + 1, h]) :=
              Link.evalArgs_append (Link.evalArgs_append hargs_H hpad_eval) hextra_eval
            set vs_H := vs ++ List.replicate (R - args.length) 0 ++ [h + 1, h]
            set st_Q_call : State := { st_Q with regs := fun i => vs.getD i 0 }
            set st_H_call : State := startState vs_H st_H.mem st_H.pos
            have hlen1 : (vs ++ List.replicate (R - args.length) 0).length = R := by
              simp [hvs_len]; omega
            have hbase_call : st_H_call.regs R = h + 1 := by
              simp only [st_H_call, startState, vs_H, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (le_of_eq hlen1), hlen1, Nat.sub_self]; simp
            have hmaxR_call : st_H_call.regs (R + 1) = h := by
              simp only [st_H_call, startState, vs_H, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1,
                show R + 1 - R = 1 by omega]; simp
            have hregs_call : ∀ i < R, st_H_call.regs i = st_Q_call.regs i := by
              intro i hi
              simp only [st_H_call, startState, st_Q_call, vs_H, List.getD_eq_getElem?_getD]
              by_cases hivs : i < vs.length
              · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hivs]
              · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
                have hnone : vs[i]? = none := List.getElem?_eq_none (by omega)
                have hzero : (List.replicate (R - args.length) 0)[i - vs.length]? = some 0 := by
                  rw [List.getElem?_replicate]
                  simp [show i - vs.length < R - args.length by omega]
                simp [hnone, hzero]
            have hq_regs_call : ∀ i, st_Q_call.regs i < 2 ^ w' := by
              intro i
              simp only [st_Q_call, List.getD_eq_getElem?_getD]
              cases hget : vs[i]? with
              | none => simp [hpow_pos]
              | some v => exact hvs_lt v (List.mem_of_getElem? hget)
            rcases ih body st_Q_call st_H_call o₁ st₁ c₁ hbody_nr hbody_rb hbase_call hmaxR_call
                hregs_call hq_regs_call hq_mem hmem hM hbody with
              ⟨st_H1, c_H1, hr_body, hc_body, ho1_lt, _, _, _, hqr1, hqm1, hmm1, hMlo, hMhi, houts⟩
            set st_H' : State := { st_H1 with regs := Function.update st_H.regs r o₁.value }
            have hargs_bound : argsSize fullArgs ≤ 3 * argsSize args + R + 2 := by
              have h1 := Link.argsSize_reloc_le R args
              have h2 : argsSize pad = R - args.length := Link.argsSize_replicate_const _ _
              have h3 : argsSize extra = 2 := by simp [extra, argsSize, Expr.size]
              simp only [fullArgs, Link.argsSize_append, h2, h3]
              omega
            have hc_eq : argsSize fullArgs + c_H1 + 1 ≤ (R + 20) * (argsSize args + c₁ + 1) := by
              have hmul : (R + 20) * (argsSize args + c₁ + 1) =
                  (R + 20) * argsSize args + (R + 20) * c₁ + (R + 20) := by ring
              have h1 : 3 * argsSize args ≤ (R + 20) * argsSize args :=
                Nat.mul_le_mul_right (argsSize args) (by omega)
              omega
            refine ⟨st_H', argsSize fullArgs + c_H1 + 1,
              runs_call_iff.mpr ⟨vs_H, relocDetStmt R b body, o₁, st_H1, c_H1,
                hfull_eval, hproc_H, hr_body, rfl, rfl, rfl⟩,
              hc_eq, hpow_pos, ?_, ?_, ?_, ?_, hqm1, hmm1, hMlo, hMhi, houts⟩
            · simp [st_H', hbase, show R ≠ r by omega]
            · simp [st_H', hmaxR, show R + 1 ≠ r by omega]
            · intro i hi
              by_cases hir : i = r
              · subst hir; simp [st_H', Outcome.value]; rfl
              · simp [st_H', hir, hregs i hi]
            · intro i
              by_cases hir : i = r
              · subst hir; simp only [Function.update_self]; exact ho1_lt
              · simp only [Function.update_of_ne hir]; exact hq_regs i
    | ret e =>
      simp only [exec] at hex
      cases he : e.eval w' st_Q with
      | none => simp [he] at hex
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl⟩
        have he_rb : e.regBound ≤ R := by simpa [Stmt.regBound] using hs_reg
        rcases eval_relocExpr_det hw_le hhh he_rb hregs hbase hq_regs hq_mem hmem he with
          ⟨he_H, hv_lt⟩
        have hc_eq : (relocExpr R e).size + 1 ≤ (R + 20) * (e.size + 1) := by
          have h1 := Link.relocExpr_size_le R e
          have h2 : 3 * e.size ≤ (R + 20) * e.size := Nat.mul_le_mul_right e.size (by omega)
          have hmul : (R + 20) * (e.size + 1) = (R + 20) * e.size + (R + 20) := by ring
          omega
        exact ⟨st_H, (relocExpr R e).size + 1, runs_ret_iff.mpr ⟨v, he_H, rfl, rfl, rfl⟩,
          hc_eq, hv_lt, hbase, hmaxR, hregs, hq_regs, hq_mem, hmem, le_rfl, hM, fun _ _ => rfl⟩

end Arboricity.Flow
