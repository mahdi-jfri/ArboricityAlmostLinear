module

public import WordRAM.Sep.Entry
import WordRAM.Sep.Adequacy

/-!
# Entry theorem for specifications with debt

In our program proofs, procedures that solve flow networks do not receive the flow-solver time
in their preconditions; instead, their postconditions carry a negative credit amount (a debt)
`$ (-(F L : ℤ))` depending on the list `L` of networks solved during the run.

This file provides:

* `entryDebtSpec w Pre T F Good`: the specification of procedure `0` of a whole program whose
  precondition assumes `Pre input`, holds `$ (T input)` credits and all free memory after `input`,
  and whose postcondition yields `out` at address `0`, a witness `L : α` satisfying
  `Good input out L`, and a debt `$ (-(F L : ℤ))`.
* `runsTo_of_meets_entryDebt`: from `Meets w p 0 (entryDebtSpec w Pre T F Good)` and `Pre input`,
  proves directly from the definition of `Tri` (`k + c' ≤ c`, with `Assn.gc` holding no debt)
  that `p` halts with some `out`, `cost`, and `L` such that `Good input out L` and
  `cost ≤ T input + F L + 2`.
* `runsTo_of_meets_entryDebt_wordSize`: the same at `wordSize c input` for `1 ≤ c`.
-/

@[expose] public section

open WordRAM.Sep

namespace Arboricity.Flow

open WordRAM

/-- Specification of procedure `0` of a whole program whose precondition assumes `Pre input` and
whose postcondition may carry a debt `F L` depending on a witness `L : α` produced during the run
(for example, the list of flow networks solved). -/
def entryDebtSpec {α : Type*} (w : ℕ) (Pre : List ℕ → Prop) (T : List ℕ → ℕ) (F : α → ℕ)
    (Good : List ℕ → List ℕ → α → Prop) : Spec (List ℕ) where
  pre input args := ⌜args = [input.length] ∧ Pre input⌝ * $ (T input : ℤ) *
    (Assn.list 0 input * Assn.free input.length (2 ^ w - input.length))
  post input _ v := ⨆ (out : List ℕ) (L : α),
    ⌜v = out.length ∧ Good input out L⌝ * $ (-(F L : ℤ)) * Assn.list 0 out

/-- **Entry theorem with debt.** If procedure `0` meets `entryDebtSpec w Pre T F Good`, then on
every input of words satisfying `Pre input` whose length is a word, and for every sequence of
random bits, the program halts with an output `out` and witness `L` satisfying `Good input out L`,
in at most `T input + F L + 2` steps. -/
theorem runsTo_of_meets_entryDebt {α : Type*} {w : ℕ} {p : Program} {Pre : List ℕ → Prop}
    {T : List ℕ → ℕ} {F : α → ℕ} {Good : List ℕ → List ℕ → α → Prop}
    (hp : Meets w p 0 (entryDebtSpec w Pre T F Good)) {input : List ℕ}
    (hpre_in : Pre input) (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (ω : ℕ → Bool) :
    ∃ (out : List ℕ) (cost : ℕ) (L : α),
      RunsTo w p input ω out cost ∧ Good input out L ∧ cost ≤ T input + F L + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [input.length] = argRegs [input.length]⌝ *
      (entryDebtSpec w Pre T F Good).pre input [input.length]) h (T input : ℤ) :=
    Assn.pure_mul_apply.mpr ⟨rfl,
      Assn.pure_credits_apply.mpr ⟨⟨rfl, hpre_in⟩, by rw [sub_self]; exact hl⟩⟩
  set st₀ := startState [input.length] (initMem input) 0
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', -, hk⟩ :=
    ht input [input.length] st₀ ω h (h.rest (initMem input)) (T input : ℤ)
      hpre (Heap.disjoint_rest h (initMem input)) (Heap.in_union_rest hin) hok
      (wordsOk_startState (by simpa using hlen) hmem)
  -- Unpack `post * gc`: the garbage holds nonnegative credits, and `post` holds `-(F L)`.
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hpost, hgc⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨L, hL⟩ := (Assn.iSup_apply _ _ _).mp hout
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_credits_apply.mp hL
  have hc₁ : c₁ - (-(F L : ℤ)) = 0 := Assn.list_credits hlo
  have hgc' : 0 ≤ c₂ := hgc
  have hin₁ : h₁.In st'.mem := ((Heap.in_union hd₁₂).mp hin'.of_union_left).1
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo hin₁
  refine ⟨out, argsSize [.const input.length] + k + 1, L, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[input.length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
        hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size]
    omega

/-- `runsTo_of_meets_entryDebt` at `wordSize c input` for any `1 ≤ c`. -/
theorem runsTo_of_meets_entryDebt_wordSize {α : Type*} {c : ℕ} (hc : 1 ≤ c) {p : Program}
    {Pre : List ℕ → Prop} {T : List ℕ → ℕ} {F : α → ℕ} {Good : List ℕ → List ℕ → α → Prop}
    {input : List ℕ} (hpre_in : Pre input)
    (hp : Meets (wordSize c input) p 0 (entryDebtSpec (wordSize c input) Pre T F Good))
    (ω : ℕ → Bool) :
    ∃ (out : List ℕ) (cost : ℕ) (L : α),
      RunsTo (wordSize c input) p input ω out cost ∧ Good input out L ∧
      cost ≤ T input + F L + 2 :=
  runsTo_of_meets_entryDebt hp hpre_in (length_lt_two_pow_wordSize hc input)
    (fun _ hx => lt_two_pow_wordSize_of_mem hc hx) ω

end Arboricity.Flow
