module

public import Arboricity.Choose.ProgColorAdj
public import Arboricity.Choose.ProgFormGroups
public import Arboricity.Choose.Theorem6
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
import Arboricity.Choose.Groups

/-!
# Algorithm 2 (`Choose`) and Theorem 6 (`ProgChoose`)

This file assembles **Algorithm 2** (`Choose`, Section 5.2, Theorem 6) from:

* `buildColorAdj` (`Arboricity/Choose/ProgColorAdj.lean`): builds per-color adjacency lists in
  `O(m + k n)` time and `colorAdjSpace n m k` space.
* `buildAllGroups` (`Arboricity/Choose/ProgFormGroups.lean`): computes the DFS preorder of each
  color `1, …, k` from `r` and forms all groups `allGroups I` together with the CSR group table
  `(gOff, gVerts)` and per-vertex group table `(vGrps, vDeg)` in `O(m + k n)` time.
* A greedy set-cover procedure meeting `greedyCoverSpec` (`Arboricity/Choose/ProgFormGroups.lean`)
  in `O(k n + 1)` time and `greedySpace n k` space.

It proves:

* `chooseProg_meets` and `chooseProg_meets_cost`: `chooseProg` meets `chooseOutputSpec`
  (`IsChooseOutput`) with explicit cost `chooseCost Kg n m k = (Kg + 1000) * (m + k * n + 1)` and
  `chooseSpace n m k` space.
* `theorem_6`: **Theorem 6** (Section 5.2), combining
  `chooseProg_meets_cost` with `theorem_6_correct` (`Arboricity/Choose/Theorem6.lean`) to establish
  the cut bound `w(S) ≤ cut_{F_i}(S)` for every `S ⊆ V \ A` and color `1 ≤ i ≤ k`, the size bound
  `|A \ {r}| ≤ 3 W H_k`, and explicit cost `chooseCost Kg n m k` and `chooseSpace n m k` space.
* `chooseMod`, `chooseMod_meets`, and `NoRand` proofs for all modules of `Choose`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Theorem 6 full specification (`theorem6Spec`) -/

/-- Full specification of **Theorem 6** (Section 5.2) without cost:
same precondition and memory layout as `chooseOutputSpec`, with the full Theorem 6 postcondition
(`A ⊆ range n`, `r ∈ A`, `weightSum w S ≤ cut G (F i) S` for every `S ⊆ range n \ A` and every
color `1 ≤ i ≤ k`, and `|A \ {r}| ≤ 3 * totalWeight * harmonic k`, plus `IsChooseOutput`). -/
def theorem6Spec (w : ℕ) : Spec ProgChooseArgs where
  pre := (chooseOutputSpec w).pre
  post := fun x args v =>
    ⨆ (e : ℕ) (cAddr : ℕ) (wAddr : ℕ) (hp : ℕ) (A : List ℕ),
      ⌜args = [e, x.input.G.n, x.input.G.m, x.input.k, x.input.r, cAddr, wAddr, x.denom, hp] ∧
        v = hp + chooseSpace x.input.G.n x.input.G.m x.input.k ∧
        A.Nodup ∧ A.head? = some x.input.r ∧
        A.toFinset ⊆ Finset.range x.input.G.n ∧
        x.input.r ∈ A.toFinset ∧
        (∀ S ⊆ Finset.range x.input.G.n \ A.toFinset, ∀ i, 1 ≤ i → i ≤ x.input.k →
          weightSum x.input.w S ≤ (cut x.input.G (x.input.F i) S : ℚ)) ∧
        (((A.toFinset \ {x.input.r}).card : ℚ) ≤
          3 * x.input.totalWeight * harmonic x.input.k) ∧
        IsChooseOutput x.input A.toFinset⌝ *
      Assn.list e (edgeCells x.input.G.edges) *
      Assn.list cAddr ((List.range x.input.G.m).map x.c) *
      Assn.list wAddr x.W *
      Assn.seq hp A *
      Assn.free (hp + chooseSpace x.input.G.n x.input.G.m x.input.k) x.rem

/-! ### `chooseProg`: Algorithm 2 (`Choose`) -/

/-- Word-RAM implementation of Algorithm 2 (`Choose`, Section 5.2), parameterized by
the procedure indices of `buildColorAdj`, `buildAllGroups`, and `greedyCover`. -/
wram_def chooseProg (adjP grpP greedyP : ℕ) (e, n, m, k, r, cAddr, wAddr, denom, hp) {
  kn := k * n
  outA := hp
  adjHp := hp + n + 1
  grpHp := adjP(e, n, m, k, cAddr, adjHp)
  off := adjHp + 4 * m
  nbr := off + kn + 1
  vis := grpHp
  ord := vis + n
  stkV := ord + n
  stkP := stkV + n
  gOff := stkP + n
  gVerts := gOff + kn + 1
  vGrps := gVerts + kn
  vDeg := vGrps + kn
  state := vDeg + n
  x := grpP(off, nbr, n, k, r, wAddr, denom, vis, ord, stkV, stkP, gOff, gVerts, vGrps, vDeg, state)
  numGroups := mem[state]
  greedyHp := state + 2
  x := greedyP(n, k, r, gOff, gVerts, vGrps, vDeg, numGroups, outA, greedyHp)
  endHp := greedyHp + kn + 3 * n + k + 1
  return endHp
}

/-- Explicit cost of `chooseProg` given a greedy constant `Kg`. -/
def chooseProgCost (Kg n m k : ℕ) : ℕ :=
  buildColorAdjCost n m k + buildAllGroupsCost n m k + Kg * (k * n + 1) + 200

private theorem free_carve_choose {hp n m k rem : ℕ} :
    Assn.free hp (chooseSpace n m k + rem) =
      Assn.free hp (n + 1) *
      Assn.free (hp + n + 1)
        (colorAdjSpace n m k + (3 * (k * n) + 5 * n + 3 + greedySpace n k + rem)) := by
  have h1 : chooseSpace n m k + rem =
      (n + 1) + (colorAdjSpace n m k + (3 * (k * n) + 5 * n + 3 + greedySpace n k + rem)) := by
    unfold chooseSpace colorAdjSpace greedySpace; omega
  rw [h1, Assn.free_add', ← Nat.add_assoc]

private theorem free_carve_groups {grpHp n k rem : ℕ} :
    Assn.free grpHp (3 * (k * n) + 5 * n + 3 + greedySpace n k + rem) =
      Assn.free grpHp n *
      Assn.free (grpHp + n) n *
      Assn.free (grpHp + n + n) n *
      Assn.free (grpHp + n + n + n) n *
      Assn.free (grpHp + n + n + n + n) (k * n + 1) *
      Assn.free (grpHp + n + n + n + n + (k * n + 1)) (k * n) *
      Assn.free (grpHp + n + n + n + n + (k * n + 1) + k * n) (k * n) *
      Assn.free (grpHp + n + n + n + n + (k * n + 1) + k * n + k * n) n *
      Assn.free (grpHp + n + n + n + n + (k * n + 1) + k * n + k * n + n) 2 *
      Assn.free (grpHp + n + n + n + n + (k * n + 1) + k * n + k * n + n + 2)
        (greedySpace n k) *
      Assn.free
        (grpHp + n + n + n + n + (k * n + 1) + k * n + k * n + n + 2 + greedySpace n k) rem := by
  have h1 : 3 * (k * n) + 5 * n + 3 + greedySpace n k + rem =
      n + (n + (n + (n + ((k * n + 1) + (k * n + (k * n + (n + (2 + (greedySpace n k + rem))))))))) := by
    omega
  rw [h1]
  simp only [Assn.free_add', Nat.add_assoc, mul_assoc]

theorem chooseProg_meets {w Kg : ℕ} {p : Program} {f adjP grpP greedyP : ℕ}
    (hproc : p.procs[f]? = some (chooseProg adjP grpP greedyP))
    (hadj : Meets w p adjP ((buildColorAdjSpec w).withCost fun x _ =>
      buildColorAdjCost x.1.n x.1.m x.2.2.1))
    (hgrp : Meets w p grpP ((buildAllGroupsSpec w).withCost fun x _ =>
      buildAllGroupsCost x.1.G.n x.1.G.m x.1.k))
    (hgreedy : Meets w p greedyP ((greedyCoverSpec w).withCost fun x _ =>
      Kg * (x.k * x.n + 1))) :
    Meets w p f ((chooseOutputSpec w).withCost fun x _ =>
      chooseProgCost Kg x.input.G.n x.input.G.m x.input.k) := by
  sep_enter x with hk hdenom hpart hF_eq hWlen hw_eq hfit hWfit hDfit h10
  sep_words
  have hG : x.input.G.IsValid := x.input.valid
  have hr : x.input.r < x.input.G.n := x.input.root_lt
  have hn : 1 ≤ x.input.G.n := by omega
  have hWne : x.W ≠ [] := by intro h; rw [h] at hWlen; simp at hWlen; omega
  have hwAddr_le : wAddr + x.input.G.n ≤ 2 ^ w := by
    have := hwords_3 hWne; omega
  have hfit' : hp + (6 * x.input.G.m + 5 * (x.input.k * x.input.G.n) + 9 * x.input.G.n +
      x.input.k + 6) + x.rem < 2 ^ w := by
    unfold chooseSpace at hfit; exact hfit
  have hkn_le : x.input.k * x.input.G.n < 2 ^ w := by omega
  have hknk4 : x.input.k * x.input.G.n + x.input.k + 4 < 2 ^ w := by omega
  have hbig : x.input.k * x.input.G.n + x.input.k + 2 * x.input.G.m + 4 < 2 ^ w := by omega
  have hknkn4 : x.input.k * x.input.G.n + x.input.k + x.input.G.n + 4 < 2 ^ w := by omega
  have hchoose_eq : hp + chooseSpace x.input.G.n x.input.G.m x.input.k =
      hp + x.input.G.n + 1 + colorAdjSpace x.input.G.n x.input.G.m x.input.k +
        x.input.G.n + x.input.G.n + x.input.G.n + x.input.G.n +
        (x.input.k * x.input.G.n + 1) + x.input.k * x.input.G.n +
        x.input.k * x.input.G.n + x.input.G.n + 2 +
        greedySpace x.input.G.n x.input.k := by
    unfold chooseSpace colorAdjSpace greedySpace; omega
  have hadjFit : hp + x.input.G.n + 1 + colorAdjSpace x.input.G.n x.input.G.m x.input.k +
      (3 * (x.input.k * x.input.G.n) + 5 * x.input.G.n + 3 +
        greedySpace x.input.G.n x.input.k + x.rem) < 2 ^ w := by
    unfold colorAdjSpace greedySpace; omega
  sep_apply free_carve_choose
  sep_step; sep_step; sep_step
  rw [hkn, hadjHp] at *
  sep_step from (x.input.G, x.c, x.input.k,
      3 * (x.input.k * x.input.G.n) + 5 * x.input.G.n + 3 +
        greedySpace x.input.G.n x.input.k + x.rem)
  rw [hgrpHp] at *
  sep_apply free_carve_groups
  have hca_eq : colorAdjSpace x.input.G.n x.input.G.m x.input.k =
      6 * x.input.G.m + x.input.k * x.input.G.n + 1 := rfl
  have hgr_eq : greedySpace x.input.G.n x.input.k =
      x.input.k * x.input.G.n + 3 * x.input.G.n + x.input.k + 1 := rfl
  sep_step; rw [hoff] at *
  sep_step; rw [hnbr] at *
  sep_step; sep_step; rw [hord] at *
  sep_step; rw [hstkV] at *
  sep_step; rw [hstkP] at *
  sep_step; rw [hgOff] at *
  sep_step; rw [hgVerts] at *
  sep_step; rw [hvGrps] at *
  sep_step; rw [hvDeg] at *
  sep_step; rw [hstate] at *
  sep_step from (x.input, x.c, x.W, x.denom) with hgi
  sep_step; rw [hnumGroups] at *
  sep_step; rw [hgreedyHp] at *
  have hr_not_all : ∀ g ∈ allGroups x.input, x.input.r ∉ g := fun g hg hmem =>
    ((allGroups_props x.input hg).2.2.2 x.input.r hmem).2 rfl
  sep_step from
    (⟨x.input.G.n, x.input.k, x.input.r, allGroups x.input,
      gOffL, gVertsL, vGrpsL, vDegL⟩ : ProgGreedyArgs)
    with hrun
  obtain ⟨_, hnd, hverts, _⟩ := lemma_5_6 x.input hrun
  have hr_not_ch : x.input.r ∉ chosen := fun h => (hverts x.input.r h).2 rfl
  have hA_nd : (x.input.r :: chosen).Nodup := List.nodup_cons.mpr ⟨hr_not_ch, hnd⟩
  have hA_out : IsChooseOutput x.input (x.input.r :: chosen).toFinset :=
    ⟨chosen, hrun, by simp⟩
  sep_step; rw [hendHp] at *
  have hend_eq : hp + x.input.G.n + 1 + colorAdjSpace x.input.G.n x.input.G.m x.input.k +
      x.input.G.n + x.input.G.n + x.input.G.n + x.input.G.n +
      (x.input.k * x.input.G.n + 1) + x.input.k * x.input.G.n +
      x.input.k * x.input.G.n + x.input.G.n + 2 +
      x.input.k * x.input.G.n + 3 * x.input.G.n + x.input.k + 1 =
      hp + chooseSpace x.input.G.n x.input.G.m x.input.k := by
    unfold chooseSpace colorAdjSpace; omega
  have hrem_eq : Assn.free
      (hp + x.input.G.n + 1 + colorAdjSpace x.input.G.n x.input.G.m x.input.k +
        x.input.G.n + x.input.G.n + x.input.G.n + x.input.G.n +
        (x.input.k * x.input.G.n + 1) + x.input.k * x.input.G.n +
        x.input.k * x.input.G.n + x.input.G.n + 2 +
        greedySpace x.input.G.n x.input.k) x.rem =
      Assn.free (hp + chooseSpace x.input.G.n x.input.G.m x.input.k) x.rem := by
    rw [← hchoose_eq]
  sep_apply hrem_eq
  sep_apply (adj_eq _ _ _ _).symm
  sep_run
  unfold chooseProgCost; push_cast; omega

/-- Explicit linear cost of `chooseProg` (and Theorem 6) given a greedy constant `Kg`:
`(Kg + 1000) * (m + k * n + 1)`. -/
def chooseCost (Kg n m k : ℕ) : ℕ :=
  (Kg + 1000) * (m + k * n + 1)

/-- `chooseProg` meets `chooseOutputSpec` with explicit cost `chooseCost Kg n m k`. -/
theorem chooseProg_meets_cost {w Kg : ℕ} {p : Program} {f adjP grpP greedyP : ℕ}
    (hproc : p.procs[f]? = some (chooseProg adjP grpP greedyP))
    (hadj : Meets w p adjP ((buildColorAdjSpec w).withCost fun x _ =>
      buildColorAdjCost x.1.n x.1.m x.2.2.1))
    (hgrp : Meets w p grpP ((buildAllGroupsSpec w).withCost fun x _ =>
      buildAllGroupsCost x.1.G.n x.1.G.m x.1.k))
    (hgreedy : Meets w p greedyP ((greedyCoverSpec w).withCost fun x _ =>
      Kg * (x.k * x.n + 1))) :
    Meets w p f ((chooseOutputSpec w).withCost fun x _ =>
      chooseCost Kg x.input.G.n x.input.G.m x.input.k) := by
  refine (chooseProg_meets hproc hadj hgrp hgreedy).withCost_mono_on
    (P := fun x _ => 1 ≤ x.input.G.n) ?_ ?_
  · intro x args
    have hn : 1 ≤ x.input.G.n := by have := x.input.root_lt; omega
    exact fun h c _ => Assn.pure_mul_apply.mpr ⟨hn, trivial⟩
  · intro x _ hn
    have hk_le : x.input.k ≤ x.input.k * x.input.G.n := Nat.le_mul_of_pos_right x.input.k hn
    have hmul : Kg * (x.input.k * x.input.G.n + 1) ≤
        Kg * (x.input.G.m + x.input.k * x.input.G.n + 1) :=
      Nat.mul_le_mul_left Kg (by omega)
    unfold chooseCost chooseProgCost buildColorAdjCost buildColorDirEdgesCost adjBuildCost
      buildAllGroupsCost
    rw [Nat.add_mul]
    omega

/-- **Theorem 6** (Section 5.2):
Algorithm 2 (`chooseProg`) finds a set `A ⊆ V` containing `r` such that
`weightSum w S ≤ cut G (F i) S` for every `S ⊆ V \ A` and every color `1 ≤ i ≤ k`, with
`|A \ {r}| ≤ 3 * totalWeight * harmonic k`, with explicit cost
`chooseCost Kg n m k = (Kg + 1000) * (m + k * n + 1)` and `chooseSpace n m k` (`O(m + k n)`)
space. -/
theorem theorem_6 {w Kg : ℕ} {p : Program} {f adjP grpP greedyP : ℕ}
    (hproc : p.procs[f]? = some (chooseProg adjP grpP greedyP))
    (hadj : Meets w p adjP ((buildColorAdjSpec w).withCost fun x _ =>
      buildColorAdjCost x.1.n x.1.m x.2.2.1))
    (hgrp : Meets w p grpP ((buildAllGroupsSpec w).withCost fun x _ =>
      buildAllGroupsCost x.1.G.n x.1.G.m x.1.k))
    (hgreedy : Meets w p greedyP ((greedyCoverSpec w).withCost fun x _ =>
      Kg * (x.k * x.n + 1))) :
    Meets w p f ((theorem6Spec w).withCost fun x _ =>
      chooseCost Kg x.input.G.n x.input.G.m x.input.k) := by
  refine (chooseProg_meets_cost hproc hadj hgrp hgreedy).conseq
    (fun _ _ => Assn.le_mul_gc _) fun x args v h c hx => ?_
  simp only [Spec.withCost, chooseOutputSpec, Assn.iSup_apply] at hx
  obtain ⟨e, cAddr, wAddr, hp, A, hx⟩ := hx
  simp only [mul_assoc, Assn.pure_mul_apply] at hx
  obtain ⟨⟨hargs, hv, hnd, hhd, hout⟩, hmem⟩ := hx
  obtain ⟨hsub, hrmem, hcut, hcard⟩ := theorem_6_correct x.input hout
  refine Assn.le_mul_gc _ h c ?_
  simp only [Spec.withCost, theorem6Spec, Assn.iSup_apply]
  refine ⟨e, cAddr, wAddr, hp, A, ?_⟩
  simp only [mul_assoc, Assn.pure_mul_apply]
  exact ⟨⟨hargs, hv, hnd, hhd, hsub, hrmem, hcut, by rw [← mul_assoc]; exact hcard, hout⟩, hmem⟩

/-! ### Module assembly and determinism (`NoRand`) -/

/-- Module containing `choose` (depends on `colorAdjMod`, `dfsMod`, `groupsMod`, and a module
providing `"greedyCover"`). -/
def chooseMod : Module String :=
  ⟨[("choose", fun idx => chooseProg (idx "buildColorAdj") (idx "buildAllGroups")
      (idx "greedyCover"))]⟩

theorem chooseMod_meets {w Kg : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hchM : chooseMod.Placed p idx)
    (hgrpM : groupsMod.Placed p idx)
    (hdfsM : dfsMod.Placed p idx)
    (hcaM : colorAdjMod.Placed p idx)
    (hadjM : adjMod.Placed p idx)
    (harrM : arrayMod.Placed p idx)
    (hgreedy : Meets w p (idx "greedyCover")
      ((greedyCoverSpec w).withCost fun x _ => Kg * (x.k * x.n + 1))) :
    Meets w p (idx "choose") ((chooseOutputSpec w).withCost fun x _ =>
      chooseCost Kg x.input.G.n x.input.G.m x.input.k) ∧
    Meets w p (idx "choose") ((theorem6Spec w).withCost fun x _ =>
      chooseCost Kg x.input.G.n x.input.G.m x.input.k) := by
  have hca := (colorAdjMod_meets hw hcaM hadjM harrM).2
  have hdfsP := hdfsM.get (n := "dfsColor") (b := fun _ => dfsColor) (by simp [dfsMod])
  have hemitP := hgrpM.get (n := "emitGroup") (b := fun _ => emitGroup) (by simp [groupsMod])
  have hfcP := hgrpM.get (n := "formGroupsColor")
    (b := fun idx => formGroupsColor (idx "emitGroup")) (by simp [groupsMod])
  have hbagP := hgrpM.get (n := "buildAllGroups")
    (b := fun idx => buildAllGroups (idx "dfsColor") (idx "formGroupsColor"))
    (by simp [groupsMod])
  have hchP := hchM.get (n := "choose")
    (b := fun idx => chooseProg (idx "buildColorAdj") (idx "buildAllGroups") (idx "greedyCover"))
    (by simp [chooseMod])
  have hdfs := dfsColor_meets (w := w) hdfsP
  have hemit := emitGroup_meets (w := w) hemitP
  have hfc := formGroupsColor_meets hfcP hemit
  have hbag := buildAllGroups_meets hbagP hdfs hfc
  exact ⟨chooseProg_meets_cost hchP hca hbag hgreedy, theorem_6 hchP hca hbag hgreedy⟩

theorem colorAdjMod_noRand : colorAdjMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [colorAdjMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h <;> cases h <;>
    simp [buildColorDirEdges, buildColorAdj, forRange, forUp, Stmt.NoRand]

theorem dfsMod_noRand : dfsMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [dfsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases hmem
  simp [dfsColor, Stmt.NoRand]

theorem groupsMod_noRand : groupsMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [groupsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h <;> cases h <;>
    simp [emitGroup, formGroupsColor, buildAllGroups, Stmt.NoRand]

theorem chooseMod_noRand : chooseMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [chooseMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases hmem
  simp [chooseProg, Stmt.NoRand]

end Arboricity.Choose
