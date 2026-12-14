module

public import Arboricity.Star.ProgDefs
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts

/-!
# Star insertion, Step 1 (`k ≥ m`)

This file implements and verifies Step 1 of Theorem 3 (Section 3.5):
when `k ≥ m`, assign edge `j` the distinct color `j + 1` (`trivialColoring H`) in input order,
write `S = [r]` (`trivialTightSet r`) as a length-prefixed list at `h + m`, and return
`h + m + 2`, using `O(m + 1)` time and no flow call.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Step 1 Word-RAM procedure -/

/-- Step 1 of star insertion (`k ≥ m`): write `1, …, m` into `h .. h + m - 1`, write `1` at `h + m`
and `r` at `h + m + 1`, and return `h + m + 2`. -/
wram_def starStep1 (m, r, h) {
  for i in 0 .. m {
    mem[h + i] := i + 1
  }
  mem[h + m] := 1
  mem[h + m + 1] := r
  return h + m + 2
}

/-- Specification of `starStep1`: writes `(List.range m).map (· + 1)` at `h` and
`Assn.seq (h + m) [r]`, returning `h + m + 2`. -/
def starStep1Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (m, r, h) args =>
    ⌜args = [m, r, h] ∧ h + m + 2 < 2 ^ w ∧ r < 2 ^ w⌝ *
    Assn.free h (m + 2)
  post := fun (m, r, h) args v =>
    ⌜args = [m, r, h] ∧ v = h + m + 2⌝ *
    Assn.list h ((List.range m).map (· + 1)) *
    Assn.seq (h + m) [r]

private def step1Buf (m i : ℕ) : List ℕ :=
  (List.range i).map (· + 1) ++ List.replicate (m - i) 0

private theorem length_step1Buf (m i : ℕ) (hi : i ≤ m) : (step1Buf m i).length = m := by
  simp [step1Buf]; omega

private theorem step1Buf_zero (m : ℕ) : step1Buf m 0 = List.replicate m 0 := by
  simp [step1Buf]

private theorem step1Buf_end (m : ℕ) : step1Buf m m = (List.range m).map (· + 1) := by
  simp [step1Buf]

private theorem step1Buf_set (m i : ℕ) (hi : i < m) :
    (step1Buf m i).set i (i + 1) = step1Buf m (i + 1) := by
  unfold step1Buf
  have hsub : m - i = (m - (i + 1)) + 1 := by omega
  rw [hsub, List.replicate_succ, List.set_append]
  have hlen : ((List.range i).map (· + 1)).length = i := by simp
  simp only [hlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
  rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]

private theorem seq_singleton (a r : ℕ) :
    (a ↦ 1) * (a + 1 ↦ r) = Assn.seq a [r] := by
  simp [Assn.seq, Assn.list]

theorem map_trivialColoring (H : Multigraph) :
    (List.range H.m).map (trivialColoring H) = (List.range H.m).map (· + 1) := by
  refine List.map_congr_left ?_
  intro e he
  rw [List.mem_range] at he
  simp [trivialColoring, he]

theorem toFinset_singleton_eq_trivialTightSet (r : ℕ) :
    ([r] : List ℕ).toFinset = trivialTightSet r := by
  simp [trivialTightSet]

/-- Explicit cost proof for `starStep1`. -/
theorem starStep1_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starStep1) :
    Meets w p f ((starStep1Spec w).withCost fun x _ => 25 * x.1 + 40) := by
  sep_enter ⟨m, r, h⟩ with hfit hr
  sep_apply Assn.free_add h m 2
  sep_apply (congrArg (Assn.list h) (step1Buf_zero m)).symm
  have hbuf0 := length_step1Buf m 0 (Nat.zero_le m)
  sep_for fun i => ⟨[m, r, h, i], i ≤ m ∧ (step1Buf m i).length = m,
    15 * (m - i) + 25, [Assn.list h (step1Buf m i), Assn.free (h + m) 2]⟩
  · sep_run
    · exact step1Buf_set m i hhi
    · exact length_step1Buf m (i + 1) (by omega)
  · rw [step1Buf_end]
    sep_apply Assn.free_succ (h + m) 1
    sep_apply Assn.free_succ (h + m + 1) 0
    sep_step
    sep_step
    sep_apply seq_singleton (h + m) r
    sep_run

end Arboricity.Star
