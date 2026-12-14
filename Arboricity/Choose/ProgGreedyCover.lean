module

public import Arboricity.Choose.ProgChoose
public import Arboricity.Choose.ProgGreedy

/-!
# Greedy cover wrapper and complete Theorem 6 assembly (`greedyCover`, `theorem_6_linked`)

This file wraps `greedySetCover` (`Arboricity/Choose/ProgGreedy.lean`) to meet the exact
greedy-phase interface `greedyCoverSpec` (`Arboricity/Choose/ProgFormGroups.lean`) of Algorithm 2
(`Choose`, Section 5.2, proof of Theorem 6), and instantiates
`chooseMod_meets` (`Arboricity/Choose/ProgChoose.lean`) to obtain **Theorem 6** with no
hypothesis about the greedy step:

* `greedyCover`: carves `greedySpace n k = k * n + 3 * n + k + 1` scratch words at `hp` into
  `(gDone, cnt, head, prev, next)`, writes `r` at `outA + 1`, calls `greedySetCover` to write
  a greedy run `chosen` (`IsGreedyRun gs chosen`) at `outA + 2`, writes `chosen.length + 1` at
  `outA` to form `Assn.seq outA (r :: chosen)`, and returns `0`.
* `greedyCover_meets` and `greedyCover_meets_linear`: verify `greedyCover` against
  `greedyCoverSpec` with exact cost `greedyCoverCost n k` and explicit linear cost
  `greedyCoverLinearCost n k = 900 * (k * n + 1)`.
* `greedyCoverMod`, `greedyCoverMod_noRand`, `greedyCoverMod_meets`: deterministic `Module`
  providing `"greedyCover"` (calling `"greedySetCover"` from `greedyMod`).
* `chooseMod_meets_complete`: instantiates `chooseMod_meets` with `greedyCoverMod_meets` for
  any program placing the `Choose` and greedy modules (no greedy-step hypothesis), with explicit
  cost `chooseLinkedCost n m k = 1900 * (m + k * n + 1)`.
* `chooseFullMods`, `chooseLinkedProg`, `chooseLinkedProg_isDeterministic`, `theorem_6_linked`:
  links all `Choose` modules into a concrete deterministic Word-RAM program proving **Theorem 6**
  (`theorem6Spec` and `chooseOutputSpec`) with explicit cost `chooseLinkedCost n m k` and
  `chooseSpace n m k` space.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### `greedyCover` wrapper procedure -/

/-- Entry point for the greedy set-cover phase of Algorithm 2 (`Choose`, lines 1 & 16–20):
carves `greedySpace n k` scratch words from `hp`, writes `Assn.seq outA (r :: chosen)` for a
greedy run `chosen` on `gs`, and returns `0`. -/
wram_def greedyCover (gscP : ℕ)
    (n, k, r, gOff, gVerts, vGrps, vDeg, numGroups, outA, hp) {
  kn := k * n
  gDone := hp
  cnt := gDone + kn
  head := cnt + n
  prev := head + (k + 1)
  next := prev + n
  outBuf := outA + 2
  mem[outA + 1] := r
  outLen := gscP(n, k, gOff, gVerts, vGrps, vDeg, gDone, cnt, head, prev, next, outBuf)
  mem[outA] := outLen + 1
  return 0
}

/-- Exact cost of `greedyCover` on `n` vertices and `k` colors. -/
def greedyCoverCost (n k : ℕ) : ℕ :=
  greedySetCoverCost n k + 120

private theorem count_pos_groupCount_le_sub_one {n r : ℕ} {gs : List (List ℕ)}
    (hr : r < n) (hr_not : ∀ g ∈ gs, r ∉ g) :
    ((List.range n).filter fun u => decide (0 < groupCount gs u)).length ≤ n - 1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hsub : ((List.range n).filter fun u => decide (0 < groupCount gs u)).toFinset ⊆
      (Finset.range n).erase r := by
    intro v hv
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, hv.1⟩
    intro heq; subst heq
    unfold groupCount at hv
    obtain ⟨C, hC, hrC⟩ := List.countP_pos_iff.mp hv.2
    exact hr_not C hC (of_decide_eq_true hrC)
  calc ((List.range n).filter fun u => decide (0 < groupCount gs u)).toFinset.card
      ≤ ((Finset.range n).erase r).card := Finset.card_le_card hsub
    _ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range]

private theorem free_carve_greedySpace (hp n k : ℕ) :
    Assn.free hp (greedySpace n k) =
      Assn.free hp (k * n) *
      Assn.free (hp + k * n) n *
      Assn.free (hp + k * n + n) (k + 1) *
      Assn.free (hp + k * n + n + (k + 1)) n *
      Assn.free (hp + k * n + n + (k + 1) + n) n := by
  have heq : greedySpace n k = k * n + (n + ((k + 1) + (n + n))) := by
    unfold greedySpace; omega
  rw [heq, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [Assn.free, Nat.add_assoc, mul_assoc]

private theorem free_carve_out {outA n : ℕ} (hn : 1 ≤ n) :
    Assn.free outA (n + 1) =
      (outA ↦ 0) * (outA + 1 ↦ 0) * Assn.free (outA + 2) (n - 1) := by
  have heq : n + 1 = 1 + (1 + (n - 1)) := by omega
  rw [heq, Assn.free_add, Assn.free_add]
  simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one,
    show outA + 1 + 1 = outA + 2 by omega, mul_assoc]

private theorem seq_cons_eq (outA r : ℕ) (chosen : List ℕ) :
    (outA ↦ chosen.length + 1) * (outA + 1 ↦ r) * Assn.list (outA + 2) chosen =
      Assn.seq outA (r :: chosen) := by
  simp only [Assn.seq, List.length_cons, Assn.list_cons,
    show outA + 1 + 1 = outA + 2 by omega, mul_assoc]

/-- Exact-cost correctness proof for `greedyCover` against `greedyCoverSpec`. -/
theorem greedyCover_meets {w : ℕ} {p : Program} {f gscP : ℕ}
    (hproc : p.procs[f]? = some (greedyCover gscP))
    (hgsc : Meets w p gscP ((greedySetCoverSpec w).withCost fun x _ => greedySetCoverCost x.n x.k)) :
    Meets w p f ((greedyCoverSpec w).withCost fun x _ => greedyCoverCost x.n x.k) := by
  sep_enter ⟨n, k, r, gs, gOff, gVerts, vGrps, vDeg⟩
    with hk hr hr_not hgi hgOffA hgVertsA hvGrpsA hvDegA houtA hhp hbig
  have hn : 1 ≤ n := by omega
  have hcap : ((List.range n).filter fun u => decide (0 < groupCount gs u)).length ≤ n - 1 :=
    count_pos_groupCount_le_sub_one hr hr_not
  have hhp_exp : hp + k * n + n + (k + 1) + n + n < 2 ^ w := by
    unfold greedySpace at hhp; omega
  sep_apply free_carve_greedySpace hp n k
  sep_apply free_carve_out (outA := outA) hn
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hcnt_eq : cnt = hp + k * n := by omega
  have hprev_eq : prev = hp + k * n + n + (k + 1) := by omega
  rw [hcnt_eq, hprev_eq] at *
  sep_step from (⟨n, k, n - 1, gs, gOff, gVerts, vGrps, vDeg⟩ : GreedySetCoverArgs)
    with hch_le hrun
  sep_step
  sep_apply seq_cons_eq outA r chosen
  sep_run
  unfold greedyCoverCost; omega

/-- Explicit linear cost of `greedyCover` on `n` vertices and `k` colors: `900 * (k * n + 1)`. -/
def greedyCoverLinearCost (n k : ℕ) : ℕ :=
  900 * (k * n + 1)

/-- Linear-cost bound for `greedyCover` against `greedyCoverSpec` (Theorem 6). -/
theorem greedyCover_meets_linear {w : ℕ} {p : Program} {f gscP : ℕ}
    (hproc : p.procs[f]? = some (greedyCover gscP))
    (hgsc : Meets w p gscP ((greedySetCoverSpec w).withCost fun x _ => greedySetCoverCost x.n x.k)) :
    Meets w p f ((greedyCoverSpec w).withCost fun x _ => greedyCoverLinearCost x.n x.k) :=
  (greedyCover_meets hproc hgsc).withCost_mono_on (P := fun x _ => 1 ≤ x.k ∧ 1 ≤ x.n)
    (fun _ _ => by
      simp only [greedyCoverSpec]
      refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun _ => iSup_le fun _ => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun hpre =>
        Assn.le_pure_mul ⟨hpre.2.1, by have := hpre.2.2.1; omega⟩ le_top)
    (fun x _ ⟨hk, hn⟩ => by
      have h1 : x.n ≤ x.k * x.n := Nat.le_mul_of_pos_left x.n hk
      have h2 : x.k ≤ x.k * x.n := Nat.le_mul_of_pos_right x.k hn
      unfold greedyCoverLinearCost greedyCoverCost greedySetCoverCost; omega)

/-! ### Module assembly and complete Theorem 6 instantiation -/

/-- Module providing `"greedyCover"` (calls `"greedySetCover"` from `greedyMod`). -/
def greedyCoverMod : Module String :=
  ⟨[("greedyCover", fun idx => greedyCover (idx "greedySetCover"))]⟩

theorem greedyCoverMod_noRand : greedyCoverMod.NoRand := by
  unfold greedyCoverMod
  wram_no_rand

/-- One-shot theorem giving `Meets` with exact cost `greedyCoverCost` and explicit linear cost
`greedyCoverLinearCost` for `"greedyCover"` in any program placing `greedyCoverMod` and
`greedyMod`. -/
theorem greedyCoverMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hcovM : greedyCoverMod.Placed p idx)
    (hgreM : greedyMod.Placed p idx) :
    Meets w p (idx "greedyCover")
      ((greedyCoverSpec w).withCost fun x _ => greedyCoverCost x.n x.k) ∧
    Meets w p (idx "greedyCover")
      ((greedyCoverSpec w).withCost fun x _ => greedyCoverLinearCost x.n x.k) := by
  have hcovP := hcovM.get (n := "greedyCover")
    (b := fun idx => greedyCover (idx "greedySetCover")) (by simp [greedyCoverMod])
  have hgsc := greedyMod_meets (w := w) hgreM
  exact ⟨greedyCover_meets hcovP hgsc, greedyCover_meets_linear hcovP hgsc⟩

/-- Explicit cost of linked `Choose` (**Theorem 6**): `1900 * (m + k * n + 1)`. -/
def chooseLinkedCost (n m k : ℕ) : ℕ :=
  1900 * (m + k * n + 1)

/-- Complete **Theorem 6** module instantiation (`chooseMod_meets` with the greedy step
discharged by `greedyCoverMod_meets`): for any program placing `chooseMod`, `greedyCoverMod`,
`greedyMod`, `groupsMod`, `dfsMod`, `colorAdjMod`, `adjMod`, and `arrayMod`, procedure
`"choose"` meets both `chooseOutputSpec` and `theorem6Spec` with explicit cost
`chooseLinkedCost n m k = 1900 * (m + k * n + 1)` and no remaining hypothesis about the greedy
step. -/
theorem chooseMod_meets_complete {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hchM : chooseMod.Placed p idx)
    (hcovM : greedyCoverMod.Placed p idx)
    (hgreM : greedyMod.Placed p idx)
    (hgrpM : groupsMod.Placed p idx)
    (hdfsM : dfsMod.Placed p idx)
    (hcaM : colorAdjMod.Placed p idx)
    (hadjM : adjMod.Placed p idx)
    (harrM : arrayMod.Placed p idx) :
    Meets w p (idx "choose") ((chooseOutputSpec w).withCost fun x _ =>
      chooseLinkedCost x.input.G.n x.input.G.m x.input.k) ∧
    Meets w p (idx "choose") ((theorem6Spec w).withCost fun x _ =>
      chooseLinkedCost x.input.G.n x.input.G.m x.input.k) :=
  chooseMod_meets (Kg := 900) hw hchM hgrpM hdfsM hcaM hadjM harrM
    (greedyCoverMod_meets hcovM hgreM).2

/-- Full list of modules implementing Algorithm 2 (`Choose`, Theorem 6), with `"choose"` at
index `0`. -/
def chooseFullMods : List (Module String) :=
  [chooseMod, greedyCoverMod, greedyMod, groupsMod, dfsMod, colorAdjMod, adjMod, arrayMod]

/-- Linked deterministic Word-RAM program implementing Algorithm 2 (`Choose`, Theorem 6) with
`"choose"` at procedure `0`. -/
def chooseLinkedProg : Program := link chooseFullMods

private theorem adjMod_noRand : adjMod.NoRand := by
  unfold adjMod; wram_no_rand

private theorem arrayMod_noRand : arrayMod.NoRand := by
  unfold arrayMod; wram_no_rand

theorem chooseLinkedProg_isDeterministic : chooseLinkedProg.IsDeterministic := by
  unfold chooseLinkedProg chooseFullMods
  refine link_isDeterministic ?_
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chooseMod_noRand
  · exact greedyCoverMod_noRand
  · exact greedyMod_noRand
  · exact groupsMod_noRand
  · exact dfsMod_noRand
  · exact colorAdjMod_noRand
  · exact adjMod_noRand
  · exact arrayMod_noRand

/-- **Theorem 6** (Section 5.2), fully linked with no remaining
hypotheses: procedure `0` of the deterministic program `chooseLinkedProg` meets both
`chooseOutputSpec` and `theorem6Spec` with explicit cost
`chooseLinkedCost n m k = 1900 * (m + k * n + 1)` and `chooseSpace n m k` space. -/
theorem theorem_6_linked {w : ℕ} (hw : 1 < 2 ^ w) :
    Meets w chooseLinkedProg 0 ((chooseOutputSpec w).withCost fun x _ =>
      chooseLinkedCost x.input.G.n x.input.G.m x.input.k) ∧
    Meets w chooseLinkedProg 0 ((theorem6Spec w).withCost fun x _ =>
      chooseLinkedCost x.input.G.n x.input.G.m x.input.k) := by
  have hnd : (linkNames chooseFullMods).Nodup :=
    nodup_of_check (by decide)
  have hchM : chooseMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hcovM : greedyCoverMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hgreM : greedyMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hgrpM : groupsMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hdfsM : dfsMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hcaM : colorAdjMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hadjM : adjMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have harrM : arrayMod.Placed chooseLinkedProg (linkIndex chooseFullMods) :=
    link_placed hnd (by unfold chooseFullMods; wram_module_mem)
  have hidx0 : linkIndex chooseFullMods "choose" = 0 := by decide
  rw [← hidx0]
  exact chooseMod_meets_complete hw hchM hcovM hgreM hgrpM hdfsM hcaM hadjM harrM

end Arboricity.Choose
