module

public import Arboricity.Statement.Multigraph
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.ListFacts
import Arboricity.Graph.Forest

/-!
# Lemma 6.1(1): trivial coloring when `k ≥ m`

This file formalizes part (1) of **Lemma 6.1** (Section 6.1):

> If `k ≥ m`, a complete coloring of `G` with `k` colors can be found in `O(1 + m)` time with no
> flow calls.

When `m = 0`, the empty coloring is complete in constant time. Otherwise `1 ≤ m ≤ k`, and giving
edge `j` the color `j + 1` places at most one edge in each color class, so every color class is a
forest.

* `trivialColoring_isColoring`: `fun j => j + 1` is a complete `k`-coloring whenever `G.m ≤ k`.
* `trivialColor (col, m)`: writes `1, …, m` into a block of length `m` at `col`, in `O(1 + m)`
  steps with no flow calls.
* `trivialColorAlloc (m, h)`: heap-discipline version allocating `m` cells from `Assn.free h
  (2 ^ w - h)` and returning `h + m`, in `O(1 + m)` steps with no flow calls.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

/-- **Lemma 6.1(1)** (mathematical claim): when `G.m ≤ k`, assigning edge `j` the color `j + 1`
yields a complete coloring of `G` with `k` colors, since each color receives at most one edge. -/
theorem trivialColoring_isColoring {G : Multigraph} {k : ℕ} (hm : G.m ≤ k) :
    G.IsColoring k (fun j => j + 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hj
    dsimp only; omega
  · intro i _ _
    apply Multigraph.isForest_of_subsingleton
    intro e₁ he₁ e₂ he₂
    simp only [Set.mem_ofPred_eq] at he₁ he₂
    omega
  · intro j _
    dsimp only; omega

/-- Write the trivial coloring `j ↦ j + 1` for `j = 0, …, m - 1` into the array at `col`. -/
wram_def trivialColor (col, m) {
  for j in 0 .. m {
    mem[col + j] := j + 1
  }
  return 0
}

/-- Specification of `trivialColor` (Lemma 6.1(1)): given a scratch block of length `G.m` at `col`
and `G.m ≤ k`, writes the complete `k`-coloring `fun j => j + 1`. -/
def trivialColorSpec (w : ℕ) : Spec (Multigraph × ℕ) where
  pre := fun (G, k) args => ⨆ (col : ℕ),
    ⌜args = [col, G.m] ∧ G.m ≤ k ∧ G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.block col G.m
  post := fun (G, k) args v => ⨆ (col : ℕ),
    ⌜args = [col, G.m] ∧ v = 0 ∧ G.IsColoring k (fun j => j + 1)⌝ *
      Assn.list col ((List.range G.m).map (fun j => j + 1))

theorem trivialColor_noRand : trivialColor.NoRand := by
  simp [trivialColor, forRange, forUp, Stmt.NoRand]

private theorem block_eq_iSup (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

private theorem set_trivial_step {ys : List ℕ} {m j : ℕ} (hy : ys.length = m) (hj : j < m) :
    (((List.range m).map (fun x => x + 1)).take j ++ ys.drop j).set j (j + 1) =
      ((List.range m).map (fun x => x + 1)).take (j + 1) ++ ys.drop (j + 1) := by
  have h1 : j < ((List.range m).map (fun x => x + 1)).length := by simp; omega
  have hval : ((List.range m).map (fun x => x + 1))[j]'h1 = j + 1 := by simp
  exact set_take_append_drop h1 (by simp [hy]) hval

/-- **Lemma 6.1(1)** (`trivialColor`): exact cost `16 * G.m + 10`, with no flow calls. -/
theorem trivialColor_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some trivialColor) :
    Meets w p f ((trivialColorSpec w).withCost fun x _ => 16 * x.1.m + 10) := by
  sep_enter ⟨G, k⟩ with hmk hm h1
  have hcol : G.IsColoring k (fun j => j + 1) := trivialColoring_isColoring hmk
  sep_apply block_eq_iSup col G.m
  set cs := (List.range G.m).map (fun j => j + 1)
  have hcs : cs.length = G.m := by simp [cs]
  sep_for fun j =>
    ⟨[col, G.m, j], j ≤ G.m, 7 * (G.m - j) + 2,
      [Assn.list col (cs.take j ++ ys.drop j)]⟩
  · sep_run
    exact set_trivial_step h hhi
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

/-- Heap-allocating version of `trivialColor`: writes `1, …, m` at `h, …, h + m - 1` from
`Assn.free h (2 ^ w - h)` and returns the new heap pointer `h + m`. -/
wram_def trivialColorAlloc (m, h) {
  for j in 0 .. m {
    mem[h + j] := j + 1
  }
  return h + m
}

/-- Specification of `trivialColorAlloc` in the heap discipline (Lemma 6.1(1)). -/
def trivialColorAllocSpec (w : ℕ) : Spec (Multigraph × ℕ) where
  pre := fun (G, k) args => ⨆ (h : ℕ),
    ⌜args = [G.m, h] ∧ G.m ≤ k ∧ h + G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.free h (2 ^ w - h)
  post := fun (G, k) args v => ⨆ (h : ℕ),
    ⌜args = [G.m, h] ∧ v = h + G.m ∧ G.IsColoring k (fun j => j + 1)⌝ *
      Assn.list h ((List.range G.m).map (fun j => j + 1)) *
      Assn.free (h + G.m) (2 ^ w - (h + G.m))

theorem trivialColorAlloc_noRand : trivialColorAlloc.NoRand := by
  simp [trivialColorAlloc, forRange, forUp, Stmt.NoRand]

private theorem free_split_m {h m w : ℕ} (hle : h + m ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      Assn.list h (List.replicate m 0) * Assn.free (h + m) (2 ^ w - (h + m)) := by
  have hsub : 2 ^ w - h = m + (2 ^ w - (h + m)) := by omega
  rw [hsub, Assn.free_add]

/-- **Lemma 6.1(1)** (`trivialColorAlloc`): exact cost `16 * G.m + 12`, with no flow calls. -/
theorem trivialColorAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some trivialColorAlloc) :
    Meets w p f ((trivialColorAllocSpec w).withCost fun x _ => 16 * x.1.m + 12) := by
  sep_enter ⟨G, k⟩ with hmk hh h1
  have hcol : G.IsColoring k (fun j => j + 1) := trivialColoring_isColoring hmk
  sep_apply free_split_m (h := h) (m := G.m) (w := w) (by omega)
  set cs := (List.range G.m).map (fun j => j + 1)
  have hcs : cs.length = G.m := by simp [cs]
  sep_for fun j =>
    ⟨[G.m, h, j], j ≤ G.m, 7 * (G.m - j) + 4,
      [Assn.list h (cs.take j ++ (List.replicate G.m 0).drop j),
       Assn.free (h + G.m) (2 ^ w - (h + G.m))]⟩
  · sep_run
    exact set_trivial_step (List.length_replicate) hhi
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by simp), List.append_nil]

/-- Module containing the Lemma 6.1(1) trivial-coloring procedures. -/
def trivialMod : Module String := ⟨[
  ("trivialColor", fun _ => trivialColor),
  ("trivialColorAlloc", fun _ => trivialColorAlloc)
]⟩

theorem trivialMod_noRand : trivialMod.NoRand := by
  unfold trivialMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun _ => trivialColor_noRand
  · exact fun _ => trivialColorAlloc_noRand

end Arboricity.Full
