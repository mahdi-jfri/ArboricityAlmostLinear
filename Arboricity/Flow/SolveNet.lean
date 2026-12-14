module

public import Arboricity.Flow.Cost
public import Arboricity.Flow.DetRunner
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Sep.Tactic

/-!
# Solving flow networks inside programs (`solveNet`)

This file defines the single procedure `solveNet` through which all algorithms of the paper solve
minimum-cost flow networks, together with its separation-logic specification carrying flow time
as a debt, and the module/linking helpers that build the `P : Program → Program` map of Theorem 2.

* `solveNet (runIdx : ℕ) (a, h)`: reads the node count `s = mem[a]` and arc count `m = mem[a + 1]`
  of `N.encode`, computes `len = 2 + (5 * m + 2 * s)`, invokes the flow-solver runner at procedure
  index `runIdx` on `[a, len, h]`, and returns the updated heap pointer `h'`.
* `solveNetSpec w c' D T`: precondition owns `N.encode` at `a`, all free memory from `h` to
  `2 ^ w`, a constant `solveNetOverhead` credits, the Lemma 2.5 hypotheses on `N`, and the memory
  bound `h + 2 ^ (wordSize c' N.encode + 1) + 2 ≤ 2 ^ w`. Postcondition preserves `N.encode`,
  leaves `(List.range N.arcs.length).map f` at `h + 1` for an integral minimum-cost flow `f` of
  `N`, returns `h'` with `h + 1 + N.arcs.length ≤ h' ≤ h + 1 + 2 ^ wordSize c' N.encode` and free
  memory from `h'` to `2 ^ w`, and carries the debt `$ (-((D * (T N + N.arcs.length) : ℕ) : ℤ))`.
* `solveNet_meets`: proves `Meets w p f (solveNetSpec w c' (flowDebtFactor Q) T)` when procedure
  `b` holds `detRunner Q b` (no `c'` baked into the program, so `P : Program → Program` works for
  `PartitionStatement`).
* `solveNet_meets_runner`: proves `Meets w p f (solveNetSpec w c' (runnerDebtFactor Q c') T)` when
  procedure `b` holds `WordRAM.runner Q c' b`.
* `solveNetMod` and `linkWithFlowSolver`: link any list of algorithm modules with `detRunner Q`,
  producing a deterministic `Program → Program` map.
-/

@[expose] public section

open WordRAM.Sep

namespace Arboricity.Flow

open WordRAM

/-- Constant credit overhead of `solveNet` itself (excluding the flow-solver call, which is
charged to the postcondition debt). -/
def solveNetOverhead : ℕ := 30

/-- Call the flow-solver runner `runIdx` on the network `N.encode` stored at `a` using heap
pointer `h`, and return the updated heap pointer `h'`. The output flow is left at `h + 1`. -/
wram_def solveNet (runIdx : ℕ) (a, h) {
  s := mem[a]
  m := mem[a + 1]
  len := 2 + (5 * m + 2 * s)
  h' := runIdx(a, len, h)
  return h'
}

/-- Specification of `solveNet` at host word size `w`, solver word-size constant `c'`, debt
multiplier `D`, and solver time function `T`. The named value is `(a, N, h)`. -/
def solveNetSpec (w c' D : ℕ) (T : Network → ℕ) : Spec (ℕ × Network × ℕ) where
  pre y args :=
    ⌜args = [y.1, y.2.2] ∧
      y.2.1.IsFlowNetwork ∧ 1 ≤ y.2.1.arcs.length ∧ y.2.1.IsFeasible ∧
      y.2.1.maxAbs ≤ (y.2.1.arcs.length + 1) ^ 2 ∧
      y.2.2 + 2 ^ (wordSize c' y.2.1.encode + 1) + 2 ≤ 2 ^ w⌝ *
    $ (solveNetOverhead : ℤ) *
    (Assn.list y.1 y.2.1.encode * Assn.free y.2.2 (2 ^ w - y.2.2))
  post y _ v :=
    ⨆ f : ℕ → ℕ,
      ⌜y.2.1.IsMinCostFlow f ∧
        y.2.2 + 1 + y.2.1.arcs.length ≤ v ∧
        v ≤ y.2.2 + 1 + 2 ^ wordSize c' y.2.1.encode⌝ *
      $ (-((D * (T y.2.1 + y.2.1.arcs.length) : ℕ) : ℤ)) *
      (Assn.list y.1 y.2.1.encode *
        Assn.list (y.2.2 + 1) ((List.range y.2.1.arcs.length).map f) *
        Assn.free v (2 ^ w - v))

/-- Owning a nonempty list at `a` and all free memory from `h` to `2 ^ w` implies `a + |l| ≤ h`. -/
theorem WordFact.list_mul_free_top {w a h : ℕ} {l : List ℕ} (hl : l ≠ []) (hH : h ≤ 2 ^ w) :
    WordFact w (Assn.list a l * Assn.free h (2 ^ w - h)) (a + l.length ≤ h) := by
  intro g c hx hok _ _ _
  rw [Assn.list_eq_cells] at hx
  obtain ⟨-, hbelow, -⟩ := Assn.cells_mul_free_top hH hx hok
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl
  have hmem : a + l.length - 1 ∈ Set.Ico a (a + l.length) := by
    simp only [Set.mem_Ico]; omega
  have hlt := hbelow (a + l.length - 1) hmem
  omega

/-- Inside an `SE` proof, owning `Assn.list a l` and `Assn.free h (2 ^ w - h)` with `l ≠ []` and
`h ≤ 2 ^ w` allows assuming `a + l.length ≤ h`. -/
private theorem se_list_mul_free_top {w : ℕ} {p : Program} {names : List String} {vals : List ℕ}
    {c : ℤ} {a h : ℕ} {l : List ℕ} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hl : l ≠ []) (hH : h ≤ 2 ^ w)
    (ht : a + l.length ≤ h → SE w p names vals c [Assn.list a l, Assn.free h (2 ^ w - h)] s Q) :
    SE w p names vals c [Assn.list a l, Assn.free h (2 ^ w - h)] s Q := by
  unfold SE at ht ⊢
  refine Tri.of_wordFact (fun ρ => ?_) ht
  refine ((WordFact.list_mul_free_top hl hH).mul_left (⌜ρ = argRegs vals⌝ * $ c)).of_le ?_
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  exact le_rfl

/-- Unpack `Assn.seq h out` into `(h ↦ out.length) * Assn.list (h + 1) out` for `sep_apply`. -/
private theorem seq_eq_pointsTo_list (h : ℕ) (out : List ℕ) :
    Assn.seq h out = (h ↦ out.length) * Assn.list (h + 1) out := rfl

private theorem block_le_one_gc (a n : ℕ) : Assn.block a n ≤ 1 * Assn.gc := by
  rw [one_mul]; exact Assn.noDebt_block a n

/-- **`solveNet` using `detRunner Q b`.** Proves `solveNetSpec` with debt multiplier
`flowDebtFactor Q` (independent of `c'`), assuming `Q.IsDeterministic` and
`SolvesMinCostFlow Q c' T`. -/
theorem solveNet_meets {w c' f b : ℕ} {p Q : Program} {T : Network → ℕ}
    (hdet : Q.IsDeterministic) (hQ : SolvesMinCostFlow Q c' T)
    (hp : p.procs[f]? = some (solveNet b))
    (hrun : p.HasAt b (detRunner Q b)) :
    Meets w p f (solveNetSpec w c' (flowDebtFactor Q) T) := by
  have hc' : 1 ≤ c' := SolvesMinCostFlow.one_le_const hQ
  sep_enter ⟨a, N, h⟩ with hNet hArcs hFeas hAbs hBud
  have hpow : 1 ≤ 2 ^ (wordSize c' N.encode + 1) := Nat.one_le_two_pow
  have hH_le : h ≤ 2 ^ w := by omega
  have hne : N.encode ≠ [] := by simp [Network.encode]
  apply se_list_mul_free_top hne hH_le
  intro hpos
  have hlen_eq : N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := encode_length N
  have h5_lt : 5 < 2 ^ w := by
    have : 7 ≤ N.encode.length := by omega
    omega
  have h0_lt : 0 < N.encode.length := by omega
  have h1_lt : 1 < N.encode.length := by omega
  have henc0 : N.encode[0] = N.nodes := rfl
  have henc1 : N.encode[1] = N.arcs.length := rfl
  have h5m_lt : 5 * N.arcs.length < 2 ^ w := by omega
  have h2s_lt : 2 * N.nodes < 2 ^ w := by omega
  have h5m2s_lt : 5 * N.arcs.length + 2 * N.nodes < 2 ^ w := by omega
  have hlen_lt : 2 + (5 * N.arcs.length + 2 * N.nodes) < 2 ^ w := by omega
  have hbud_det : h + 2 ^ wordSize c' N.encode + 2 ≤ 2 ^ w := by
    have : 2 ^ (wordSize c' N.encode + 1) = 2 * 2 ^ wordSize c' N.encode := by rw [pow_succ']
    omega
  have hwords : ∀ z ∈ N.encode, z < 2 ^ wordSize c' N.encode :=
    fun _ hz => lt_two_pow_wordSize_of_mem hc' hz
  let Tlist : List ℕ → ℕ := fun x => if x = N.encode then T N else 0
  let Goodlist : List ℕ → List ℕ → Prop :=
    fun _ out => ∃ fl, N.IsMinCostFlow fl ∧ out = (List.range N.arcs.length).map fl
  have hGoodRun : ∃ out cost, RunsTo (wordSize c' N.encode) Q N.encode (fun _ => false) out cost ∧
      cost ≤ Tlist N.encode ∧ Goodlist N.encode out := by
    simpa [Tlist, Goodlist] using hQ N hNet hArcs hFeas hAbs (fun _ => false)
  have hcallee : Meets w p b (detRunnerSpec w (wordSize c') Q Tlist Goodlist) :=
    detRunner_meets hdet hrun
  sep_step
  sep_step
  sep_step
  sep_step from (a, N.encode, h) with hlo hhi hG
  rcases hG with ⟨fl, hfl, rfl⟩
  simp only [List.length_map, List.length_range] at hlo
  sep_apply (seq_eq_pointsTo_list h ((List.range N.arcs.length).map fl))
  sep_apply (block_le_one_gc _ _)
  sep_step
  have hcost := detRunnerScale_cost_le Q T hNet hArcs
  simp only [Tlist, ↓reduceIte, solveNetOverhead] at *
  omega

/-- **`solveNet` using `WordRAM.runner Q c' b`.** Proves the same `solveNetSpec` with debt
multiplier `runnerDebtFactor Q c'`, assuming `SolvesMinCostFlow Q c' T`. -/
theorem solveNet_meets_runner {w c' f b : ℕ} {p Q : Program} {T : Network → ℕ}
    (hQ : SolvesMinCostFlow Q c' T)
    (hp : p.procs[f]? = some (solveNet b))
    (hrun : p.HasAt b (runner Q c' b)) :
    Meets w p f (solveNetSpec w c' (runnerDebtFactor Q c') T) := by
  have hc' : 1 ≤ c' := SolvesMinCostFlow.one_le_const hQ
  sep_enter ⟨a, N, h⟩ with hNet hArcs hFeas hAbs hBud
  have hpow : 1 ≤ 2 ^ (wordSize c' N.encode + 1) := Nat.one_le_two_pow
  have hH_le : h ≤ 2 ^ w := by omega
  have hne : N.encode ≠ [] := by simp [Network.encode]
  apply se_list_mul_free_top hne hH_le
  intro hpos
  have hlen_eq : N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := encode_length N
  have h5_lt : 5 < 2 ^ w := by
    have : 7 ≤ N.encode.length := by omega
    omega
  have h0_lt : 0 < N.encode.length := by omega
  have h1_lt : 1 < N.encode.length := by omega
  have henc0 : N.encode[0] = N.nodes := rfl
  have henc1 : N.encode[1] = N.arcs.length := rfl
  have h5m_lt : 5 * N.arcs.length < 2 ^ w := by omega
  have h2s_lt : 2 * N.nodes < 2 ^ w := by omega
  have h5m2s_lt : 5 * N.arcs.length + 2 * N.nodes < 2 ^ w := by omega
  have hlen_lt : 2 + (5 * N.arcs.length + 2 * N.nodes) < 2 ^ w := by omega
  let Tlist : List ℕ → ℕ := fun x => if x = N.encode then T N else 0
  let Goodlist : List ℕ → List ℕ → Prop :=
    fun _ out => ∃ fl, N.IsMinCostFlow fl ∧ out = (List.range N.arcs.length).map fl
  have hGoodRun : ∀ ω' : ℕ → Bool, ∃ out cost,
      RunsTo (wordSize c' N.encode) Q N.encode ω' out cost ∧
      cost ≤ Tlist N.encode ∧ Goodlist N.encode out := fun ω' => by
    simpa [Tlist, Goodlist] using hQ N hNet hArcs hFeas hAbs ω'
  have hcallee : Meets w p b (runnerSpec w c' Q Tlist Goodlist) :=
    runner_meets hc' hrun
  sep_step
  sep_step
  sep_step
  sep_step from (a, N.encode, h) with hG
  rcases hG with ⟨fl, hfl, rfl⟩
  have hfl_len_lt : N.arcs.length < 2 ^ wordSize c' N.encode := by
    have hlen_lt_w' : N.encode.length < 2 ^ wordSize c' N.encode :=
      length_lt_two_pow_wordSize hc' N.encode
    omega
  sep_apply (seq_eq_pointsTo_list h ((List.range N.arcs.length).map fl))
  sep_apply (block_le_one_gc _ _)
  sep_step
  have hcost := runnerScale_cost_le Q c' T hNet hArcs hAbs
  simp only [Tlist, ↓reduceIte, solveNetOverhead] at *
  omega

/-! ### Module and linking with the flow solver (`P : Program → Program`) -/

/-- The module placing `solveNet` at name `solveName`, calling the runner at name `runName`. -/
def solveNetMod {ι : Type} (solveName runName : ι) : Module ι :=
  ⟨[(solveName, fun idx => solveNet (idx runName))]⟩

theorem solveNetMod_noRand {ι : Type} (solveName runName : ι) :
    (solveNetMod solveName runName).NoRand := by
  wram_no_rand

/-- Link a list of algorithm modules `mods` with `detRunner Q` appended at index
`(linkProcs mods).length`. Because `detRunner Q` does not depend on `c'`, `linkWithFlowSolver mods`
has type `Program → Program`, matching Theorem 2 (`PartitionStatement`). -/
def linkWithFlowSolver {ι : Type} [DecidableEq ι] (mods : List (Module ι)) (Q : Program) :
    Program :=
  ⟨(link mods).procs ++ detRunner Q (linkProcs mods).length⟩

/-- If every module in `mods` has no `rand`, then `linkWithFlowSolver mods Q` is deterministic
(for every `Q`, and in particular when `Q.IsDeterministic`). -/
theorem linkWithFlowSolver_isDeterministic {ι : Type} [DecidableEq ι] {mods : List (Module ι)}
    (hmods : ∀ m ∈ mods, m.NoRand) (Q : Program) :
    (linkWithFlowSolver mods Q).IsDeterministic := by
  intro s hs
  simp only [linkWithFlowSolver, List.mem_append] at hs
  rcases hs with hs | hs
  · exact link_isDeterministic hmods s hs
  · exact detRunner_noRand Q (linkProcs mods).length s hs

/-- Every module of `mods` stays placed at `linkIndex mods` inside `linkWithFlowSolver mods Q`. -/
theorem linkWithFlowSolver_placed {ι : Type} [DecidableEq ι] {mods : List (Module ι)}
    (hnd : (linkNames mods).Nodup) {m : Module ι} (hm : m ∈ mods) (Q : Program) :
    m.Placed (linkWithFlowSolver mods Q) (linkIndex mods) := by
  have hp := link_placed hnd hm
  intro n b hq
  have h1 : (link mods).procs[linkIndex mods n]? = some (b (linkIndex mods)) := hp n b hq
  have hlt : linkIndex mods n < (link mods).procs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h1
    cases h1
  show ((link mods).procs ++ detRunner Q (linkProcs mods).length)[linkIndex mods n]? = _
  rw [List.getElem?_append_left hlt]
  exact h1

/-- Procedure `0` of `linkWithFlowSolver (m :: ms) Q` is the first procedure of `m`. -/
theorem linkWithFlowSolver_proc0 {ι : Type} [DecidableEq ι] (m : Module ι) (ms : List (Module ι))
    {n : ι} {b : Body ι} {rest : List (ι × Body ι)} (hm : m.procs = (n, b) :: rest) (Q : Program) :
    (linkWithFlowSolver (m :: ms) Q).procs[0]? = some (b (linkIndex (m :: ms))) := by
  simp [linkWithFlowSolver, link, hm]

/-- `detRunner Q` is placed at index `(linkProcs mods).length` in `linkWithFlowSolver mods Q`. -/
theorem linkWithFlowSolver_hasAt_runner {ι : Type} [DecidableEq ι] (mods : List (Module ι))
    (Q : Program) :
    (linkWithFlowSolver mods Q).HasAt (linkProcs mods).length
      (detRunner Q (linkProcs mods).length) := by
  have h := Program.hasAt_append_right (l₁ := (link mods).procs)
    (Program.hasAt_self (detRunner Q (linkProcs mods).length))
  simpa [linkWithFlowSolver, link_procs_length] using h

/-- Any name `runName` not appearing in `linkNames mods` gets index `(linkProcs mods).length`,
which is the entry index of `detRunner Q` in `linkWithFlowSolver mods Q`. -/
theorem linkIndex_eq_runner {ι : Type} [DecidableEq ι] {mods : List (Module ι)} {runName : ι}
    (hnot : runName ∉ linkNames mods) :
    linkIndex mods runName = (linkProcs mods).length := by
  have hidx : ∀ (l : List ι), runName ∉ l → l.idxOf runName = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mem_cons, not_or] at hl
      rw [List.idxOf_cons_ne _ (Ne.symm hl.1), ih hl.2, List.length_cons]
  unfold linkIndex
  rw [hidx _ hnot]
  simp [linkNames]

/-- One-line specialization of `solveNet_meets` for `linkWithFlowSolver mods Q`. -/
theorem linkWithFlowSolver_solveNet_meets {ι : Type} [DecidableEq ι] {w c' : ℕ}
    {mods : List (Module ι)} {solveName runName : ι} {Q : Program} {T : Network → ℕ}
    (hnd : (linkNames mods).Nodup)
    (hmem : solveNetMod solveName runName ∈ mods)
    (hnot : runName ∉ linkNames mods)
    (hdet : Q.IsDeterministic) (hQ : SolvesMinCostFlow Q c' T) :
    Meets w (linkWithFlowSolver mods Q) (linkIndex mods solveName)
      (solveNetSpec w c' (flowDebtFactor Q) T) := by
  have hproc : (linkWithFlowSolver mods Q).procs[linkIndex mods solveName]? =
      some (solveNet (linkIndex mods runName)) :=
    (linkWithFlowSolver_placed hnd hmem Q).get (List.mem_cons_self ..)
  rw [linkIndex_eq_runner hnot] at hproc
  exact solveNet_meets hdet hQ hproc (linkWithFlowSolver_hasAt_runner mods Q)

end Arboricity.Flow
