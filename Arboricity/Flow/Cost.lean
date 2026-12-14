module

public import Arboricity.Statement.Flow
import Mathlib.Data.List.Basic

/-!
# Flow costs and arc totals

This file defines the two sums that appear in Theorem 2 (`Arboricity/Statement/Main.lean`) for a
list `L` of flow networks solved during a run:

* `flowCost T L`: `∑ N ∈ L, (T N + N.arcs.length)`, the total flow time charged to `L` up to the
  solver-dependent factor `D`.
* `arcTotal L`: `∑ N ∈ L, N.arcs.length`, the total number of arcs across the networks of `L`.

It also proves `SolvesMinCostFlow.one_le_const`: any program satisfying `SolvesMinCostFlow Q c' T`
must have `1 ≤ c'`, because `wordSize 0 N.encode = 0` cannot even represent the input length of a
nonempty flow network.
-/

@[expose] public section

namespace Arboricity.Flow

open WordRAM

/-- Total flow cost across a list `L` of solved networks: `∑ N ∈ L, (T N + N.arcs.length)`. -/
def flowCost (T : Network → ℕ) (L : List Network) : ℕ :=
  (L.map fun N => T N + N.arcs.length).sum

/-- Total number of arcs across a list `L` of solved networks. -/
def arcTotal (L : List Network) : ℕ :=
  (L.map fun N => N.arcs.length).sum

@[simp] theorem flowCost_nil (T : Network → ℕ) : flowCost T [] = 0 := rfl

@[simp] theorem flowCost_cons (T : Network → ℕ) (N : Network) (L : List Network) :
    flowCost T (N :: L) = T N + N.arcs.length + flowCost T L := rfl

@[simp] theorem flowCost_singleton (T : Network → ℕ) (N : Network) :
    flowCost T [N] = T N + N.arcs.length := by
  simp [flowCost]

theorem flowCost_append (T : Network → ℕ) (L₁ L₂ : List Network) :
    flowCost T (L₁ ++ L₂) = flowCost T L₁ + flowCost T L₂ := by
  simp [flowCost, List.map_append, List.sum_append]

theorem flowCost_flatten (T : Network → ℕ) (Ls : List (List Network)) :
    flowCost T Ls.flatten = (Ls.map (flowCost T)).sum := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    simp [List.flatten_cons, flowCost_append, ih]

theorem flowCost_mono {T₁ T₂ : Network → ℕ} {L : List Network}
    (h : ∀ N ∈ L, T₁ N ≤ T₂ N) : flowCost T₁ L ≤ flowCost T₂ L := by
  induction L with
  | nil => exact le_rfl
  | cons N L ih =>
    simp only [flowCost_cons]
    have hN := h N List.mem_cons_self
    have hL := ih fun M hM => h M (List.mem_cons_of_mem N hM)
    omega

@[simp] theorem arcTotal_nil : arcTotal [] = 0 := rfl

@[simp] theorem arcTotal_cons (N : Network) (L : List Network) :
    arcTotal (N :: L) = N.arcs.length + arcTotal L := rfl

@[simp] theorem arcTotal_singleton (N : Network) :
    arcTotal [N] = N.arcs.length := by
  simp [arcTotal]

theorem arcTotal_append (L₁ L₂ : List Network) :
    arcTotal (L₁ ++ L₂) = arcTotal L₁ + arcTotal L₂ := by
  simp [arcTotal, List.map_append, List.sum_append]

theorem arcTotal_flatten (Ls : List (List Network)) :
    arcTotal Ls.flatten = (Ls.map arcTotal).sum := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    simp [List.flatten_cons, arcTotal_append, ih]

theorem arcTotal_le_flowCost (T : Network → ℕ) (L : List Network) :
    arcTotal L ≤ flowCost T L := by
  induction L with
  | nil => exact le_rfl
  | cons N L ih =>
    simp only [arcTotal_cons, flowCost_cons]
    omega

/-- A trivial feasible one-arc flow network (two nodes of zero supply, one zero-capacity arc),
used to show that `SolvesMinCostFlow Q c' T` implies `1 ≤ c'`. -/
def trivialNetwork : Network where
  supply := [0, 0]
  arcs := [{ tail := 0, head := 1, capacity := 0, cost := 0 }]

theorem trivialNetwork_isFlowNetwork : trivialNetwork.IsFlowNetwork := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [trivialNetwork, List.mem_singleton] at ha
    subst ha
    decide
  · intro v hv
    simp only [trivialNetwork, Network.nodes, List.length_cons, List.length_nil] at hv
    refine ⟨{ tail := 0, head := 1, capacity := 0, cost := 0 }, by simp [trivialNetwork], ?_⟩
    dsimp only
    omega

theorem trivialNetwork_isFeasible : trivialNetwork.IsFeasible := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro j hj
    simp [trivialNetwork] at hj ⊢
  · intro v hv
    simp only [Network.netOutflow, trivialNetwork, List.length_cons, List.length_nil]
    simp only [trivialNetwork, Network.nodes, List.length_cons, List.length_nil] at hv
    have h01 : v = 0 ∨ v = 1 := by omega
    rcases h01 with rfl | rfl <;> simp

theorem trivialNetwork_maxAbs : trivialNetwork.maxAbs = 0 := by
  rfl

/-- Any minimum-cost flow solver satisfying `SolvesMinCostFlow Q c' T` must use a positive
word-size constant `1 ≤ c'`: at `c' = 0` the word size is `0`, so `Q` cannot even start on
the nonempty encoding of `trivialNetwork`. -/
theorem SolvesMinCostFlow.one_le_const {Q : Program} {c' : ℕ} {T : Network → ℕ}
    (hQ : SolvesMinCostFlow Q c' T) : 1 ≤ c' := by
  by_contra hc
  have hc0 : c' = 0 := by omega
  subst hc0
  obtain ⟨out, cost, ⟨fuel, hrun⟩, -, -⟩ :=
    hQ trivialNetwork trivialNetwork_isFlowNetwork (by decide) trivialNetwork_isFeasible
      (by decide) (fun _ => false)
  cases fuel with
  | zero => simp [run, exec] at hrun
  | succ fuel =>
    have hlen : 1 ≤ trivialNetwork.encode.length := by decide
    have hw : wordSize 0 trivialNetwork.encode = 0 := by simp [wordSize]
    simp [run, exec, evalArgs, Expr.eval, hw, show ¬ trivialNetwork.encode.length < 1 by omega] at hrun

end Arboricity.Flow
