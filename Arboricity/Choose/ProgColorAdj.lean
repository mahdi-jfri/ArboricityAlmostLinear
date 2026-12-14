module

public import Arboricity.Choose.ProgDefs
public import WordRAM.Std.Adjacency

/-!
# Separating edges by color into per-color adjacency arrays

This file implements and verifies the `O(m + k n)` preprocessing step used by both Algorithm 1
(`ReduceDensity`) and Algorithm 2 (`Choose`, proof of Theorem 6: "Separating the edges by color
takes `O(m + n k)` time"):

* `buildColorDirEdges`: scans the `m` edges of `G` and their colors `c 0, …, c (m - 1)` and writes
  the directed edge list `progColorDirEdges G c k` on the `k * n` vertex-color pairs `ci * n + u`.
* `buildColorAdj`: calls `buildColorDirEdges` and `WordRAM.Std.adjBuild` to construct the
  per-color adjacency arrays
  `Assn.adj (hp + 4 * m) (hp + 4 * m + k * n + 1) (k * n) (progColorAdj G c k)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Prefix helper lemmas for `progColorDirEdges` -/

/-- Exact space (in words) allocated by `buildColorAdj` on `(n, m, k)`. -/
def colorAdjSpace (n m k : ℕ) : ℕ :=
  6 * m + k * n + 1

/-- Directed edges emitted from the first `j` edges of `G`. -/
def progColorDirEdgesPrefix (G : Multigraph) (c : ℕ → ℕ) (k j : ℕ) : List (ℕ × ℕ) :=
  progColorDirEdgesAux G.n k (G.edges.take j) (((List.range G.m).map c).take j)

theorem progColorDirEdgesAux_append (n k : ℕ) {es₁ es₂ : List (ℕ × ℕ)} {cs₁ cs₂ : List ℕ}
    (hlen : es₁.length = cs₁.length) :
    progColorDirEdgesAux n k (es₁ ++ es₂) (cs₁ ++ cs₂) =
      progColorDirEdgesAux n k es₁ cs₁ ++ progColorDirEdgesAux n k es₂ cs₂ := by
  induction es₁ generalizing cs₁ with
  | nil =>
    cases cs₁ with
    | nil => simp [progColorDirEdgesAux]
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases cs₁ with
    | nil => simp at hlen
    | cons col cs =>
      simp only [List.cons_append, progColorDirEdgesAux]
      have hlen' : es.length = cs.length := by simp at hlen; omega
      split_ifs
      · simp [ih hlen']
      · exact ih hlen'

theorem progColorDirEdgesPrefix_zero (G : Multigraph) (c : ℕ → ℕ) (k : ℕ) :
    progColorDirEdgesPrefix G c k 0 = [] := rfl

theorem progColorDirEdgesPrefix_full (G : Multigraph) (c : ℕ → ℕ) (k : ℕ) :
    progColorDirEdgesPrefix G c k G.m = progColorDirEdges G c k := by
  simp only [progColorDirEdgesPrefix, progColorDirEdges, Multigraph.m]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

theorem progColorDirEdgesPrefix_succ {G : Multigraph} (c : ℕ → ℕ) (k : ℕ) {j : ℕ} (hj : j < G.m) :
    progColorDirEdgesPrefix G c k (j + 1) =
      progColorDirEdgesPrefix G c k j ++
        if 1 ≤ c j ∧ c j ≤ k then
          [((c j - 1) * G.n + (G.edges[j]'hj).1, (G.edges[j]'hj).2),
           ((c j - 1) * G.n + (G.edges[j]'hj).2, (G.edges[j]'hj).1)]
        else [] := by
  unfold progColorDirEdgesPrefix
  have h1 : G.edges.take (j + 1) = G.edges.take j ++ [G.edges[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp
  have h2 : ((List.range G.m).map c).take (j + 1) =
      ((List.range G.m).map c).take j ++ [c j] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hj)]; simp
  rw [h1, h2, progColorDirEdgesAux_append]
  · simp [progColorDirEdgesAux]
  · simp [Multigraph.m]

theorem progColorDirEdgesPrefix_length_le (G : Multigraph) (c : ℕ → ℕ) (k j : ℕ) :
    (progColorDirEdgesPrefix G c k j).length ≤ 2 * j := by
  unfold progColorDirEdgesPrefix
  have h := progColorDirEdgesAux_length_le G.n k (G.edges.take j) (((List.range G.m).map c).take j)
  have htake : (G.edges.take j).length ≤ j := List.length_take_le j G.edges
  omega

theorem length_edgeCells (E : List (ℕ × ℕ)) : (edgeCells E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp [edgeCells]; omega

theorem edgeCells_append (E₁ E₂ : List (ℕ × ℕ)) :
    edgeCells (E₁ ++ E₂) = edgeCells E₁ ++ edgeCells E₂ := by
  simp [edgeCells, List.flatMap_append]

theorem edgeCells_getElem_even {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) :
    (edgeCells E)[j + j]'(by rw [length_edgeCells]; omega) = (E[j]'hj).1 := by
  induction E generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ j =>
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append]
      have hidx : j + 1 + (j + 1) = j + j + 2 := by omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih (by simp at hj; omega)

theorem edgeCells_getElem_odd {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) :
    (edgeCells E)[j + j + 1]'(by rw [length_edgeCells]; omega) = (E[j]'hj).2 := by
  induction E generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ j =>
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append]
      have hidx : j + 1 + (j + 1) + 1 = j + j + 1 + 2 := by omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih (by simp at hj; omega)

/-! ### Helper assertion lemmas for carving 4 cells from `Assn.free` -/

private theorem free_split_four {a r : ℕ} (hr : 4 ≤ r) :
    Assn.free a r =
      (a ↦ 0) * ((a + 1) ↦ 0) * ((a + 2) ↦ 0) * ((a + 3) ↦ 0) * Assn.free (a + 4) (r - 4) := by
  have h : r = 4 + (r - 4) := by omega
  conv_lhs => rw [h]
  rw [Assn.free_add]
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  simp only [Nat.add_assoc, mul_assoc]

private theorem list_append_four (a : ℕ) (xs : List ℕ) (x₀ x₁ x₂ x₃ : ℕ) :
    Assn.list a xs * (a + xs.length ↦ x₀) * (a + (xs.length + 1) ↦ x₁) *
        (a + (xs.length + 2) ↦ x₂) * (a + (xs.length + 3) ↦ x₃) =
      Assn.list a (xs ++ [x₀, x₁, x₂, x₃]) := by
  rw [Assn.list_append]
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]

/-! ### `buildColorDirEdges` -/

/-- Scan the `m` edges of `G` and their colors and write `progColorDirEdges G c k` at `out`.
Returns the number of directed edges written (`≤ 2 * m`). -/
wram_def buildColorDirEdges (e, n, m, k, cAddr, out) {
  cnt := 0
  for j in 0 .. m {
    col := mem[cAddr + j]
    if 0 < col {
      if col < k + 1 {
        base := (col - 1) * n
        u := mem[e + (j + j)]
        v := mem[e + (j + j + 1)]
        p := cnt + cnt
        mem[out + p] := base + u
        mem[out + (p + 1)] := v
        mem[out + (p + 2)] := base + v
        mem[out + (p + 3)] := u
        cnt := cnt + 2
      }
    }
  }
  return cnt
}

/-- Specification of `buildColorDirEdges` without cost. -/
def buildColorDirEdgesSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ) × ℕ) where
  pre := fun (G, c, k) args =>
    ⨆ (e : ℕ) (cAddr : ℕ) (out : ℕ),
      ⌜args = [e, G.n, G.m, k, cAddr, out] ∧
        G.IsValid ∧ 1 ≤ k ∧
        k * G.n + k + 4 < 2 ^ w ∧
        out + 4 * G.m < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list cAddr ((List.range G.m).map c) *
      Assn.free out (4 * G.m)
  post := fun (G, c, k) args v =>
    ⨆ (e : ℕ) (cAddr : ℕ) (out : ℕ),
      ⌜args = [e, G.n, G.m, k, cAddr, out] ∧
        v = (progColorDirEdges G c k).length⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list cAddr ((List.range G.m).map c) *
      Assn.list out (edgeCells (progColorDirEdges G c k)) *
      Assn.free (out + 2 * (progColorDirEdges G c k).length)
        (4 * G.m - 2 * (progColorDirEdges G c k).length)

/-- Cost of `buildColorDirEdges` on `m` edges. -/
def buildColorDirEdgesCost (m : ℕ) : ℕ := 105 * m + 25

private theorem list_append_four_addr {a p : ℕ} {xs : List ℕ} (hp : p = xs.length)
    (x₀ x₁ x₂ x₃ : ℕ) :
    Assn.list a xs * (a + p ↦ x₀) * (a + p + 1 ↦ x₁) *
        (a + p + 2 ↦ x₂) * (a + p + 3 ↦ x₃) =
      Assn.list a (xs ++ [x₀, x₁, x₂, x₃]) := by
  subst hp
  simpa only [Nat.add_assoc] using list_append_four a xs x₀ x₁ x₂ x₃

theorem buildColorDirEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some buildColorDirEdges) :
    Meets w p f ((buildColorDirEdgesSpec w).withCost fun x _ => buildColorDirEdgesCost x.1.m) := by
  sep_enter ⟨G, c, k⟩ with hG hk hkn hout
  sep_step
  have hlenE : (edgeCells G.edges).length = 2 * G.m := length_edgeCells G.edges
  have hlenC : ((List.range G.m).map c).length = G.m := by simp
  sep_for
    (fun j (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let E := progColorDirEdgesPrefix G c k j
      ⟨[e, G.n, G.m, k, cAddr, out, E.length, j, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
       j ≤ G.m,
       95 * (G.m - j : ℤ) + 10,
       [Assn.list e (edgeCells G.edges),
        Assn.list cAddr ((List.range G.m).map c),
        Assn.list out (edgeCells E),
        Assn.free (out + 2 * E.length) (4 * G.m - 2 * E.length)]⟩)
    with ⟨col₀, base₀, u₀, v₀, p₀⟩
  · have hj : j < G.m := hhi
    have hElen := progColorDirEdgesPrefix_length_le G c k j
    have hEcLen : (edgeCells (progColorDirEdgesPrefix G c k j)).length =
        2 * (progColorDirEdgesPrefix G c k j).length := length_edgeCells _
    have hCval : ((List.range G.m).map c)[j]'(by simp; exact hj) = c j := by simp
    have hE1 : (edgeCells G.edges)[j + j]'(by rw [hlenE]; omega) = (G.edges[j]'hj).1 :=
      edgeCells_getElem_even hj
    have hE2 : (edgeCells G.edges)[j + j + 1]'(by rw [hlenE]; omega) = (G.edges[j]'hj).2 :=
      edgeCells_getElem_odd hj
    have hedge := hG (G.edges[j]'hj) (List.getElem_mem hj)
    have hnext := progColorDirEdgesPrefix_succ c k hj
    sep_step
    sep_step
    · -- 0 < col
      sep_step
      · -- col < k + 1
        have hcol_bounds : 1 ≤ c j ∧ c j ≤ k := by
          rw [hcol, hCval] at hcond hcond_1; omega
        have hbase_le : (c j - 1) * G.n + G.n ≤ k * G.n := by
          have : (c j - 1) * G.n + G.n = c j * G.n := by
            cases hcj : c j with
            | zero => omega
            | succ d => simp [Nat.add_mul]
          rw [this]
          exact Nat.mul_le_mul_right G.n hcol_bounds.2
        have hbase_w : (c j - 1) * G.n < 2 ^ w := by omega
        have hbu_lt : (c j - 1) * G.n + (G.edges[j]'hj).1 < 2 ^ w := by omega
        have hbv_lt : (c j - 1) * G.n + (G.edges[j]'hj).2 < 2 ^ w := by omega
        have hrem4 : 4 ≤ 4 * G.m - 2 * (progColorDirEdgesPrefix G c k j).length := by omega
        sep_apply free_split_four hrem4
        have hcol' : col = c j := hcol.trans hCval
        subst hcol'
        sep_step; sep_step; sep_step; sep_step
        sep_step; sep_step; sep_step; sep_step
        have hlen_next : (progColorDirEdgesPrefix G c k (j + 1)).length =
            (progColorDirEdgesPrefix G c k j).length + 2 := by
          rw [hnext, ite_pos' hcol_bounds]; simp
        have happ : edgeCells (progColorDirEdgesPrefix G c k j) ++
            [base + u, v, base + v, u] =
            edgeCells (progColorDirEdgesPrefix G c k (j + 1)) := by
          rw [hnext, ite_pos' hcol_bounds, edgeCells_append, hbase, hu, hv, hE1, hE2]
          simp [edgeCells]
        have hmerge := list_append_four_addr (a := out)
          (p := 2 * (progColorDirEdgesPrefix G c k j).length) hEcLen.symm
          (base + u) v (base + v) u
        rw [happ] at hmerge
        sep_apply hmerge
        sep_run
      · -- ¬ (col < k + 1)
        have hcol_out : ¬ (1 ≤ c j ∧ c j ≤ k) := by
          rw [hcol, hCval] at hcond hcond_1; omega
        have hsame : progColorDirEdgesPrefix G c k (j + 1) =
            progColorDirEdgesPrefix G c k j := by
          rw [hnext, ite_neg' hcol_out, List.append_nil]
        rw [← hsame]
        sep_run
    · -- ¬ (0 < col)
      have hcol_out : ¬ (1 ≤ c j ∧ c j ≤ k) := by
        rw [hcol, hCval] at hcond; omega
      have hsame : progColorDirEdgesPrefix G c k (j + 1) =
          progColorDirEdgesPrefix G c k j := by
        rw [hnext, ite_neg' hcol_out, List.append_nil]
      rw [← hsame]
      sep_run
  · rw [progColorDirEdgesPrefix_full]
    sep_run
  · simp [progColorDirEdgesPrefix_zero, edgeCells, buildColorDirEdgesCost]
    sep_entail

/-! ### `buildColorAdj` -/

/-- Build the per-color adjacency arrays of `G` from `hp`: offsets at `hp + 4 * m`, targets at
`hp + 4 * m + k * n + 1`, returning the new heap pointer `hp + colorAdjSpace n m k`. -/
wram_def buildColorAdj (dirP adjP : ℕ) (e, n, m, k, cAddr, hp) {
  dirM := dirP(e, n, m, k, cAddr, hp)
  x := adjP(hp, k * n, dirM, hp + 4 * m)
  return hp + 4 * m + (k * n + 1 + 2 * m)
}

/-- Specification of `buildColorAdj` without cost. -/
def buildColorAdjSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ) × ℕ × ℕ) where
  pre := fun (G, c, k, rem) args =>
    ⨆ (e : ℕ) (cAddr : ℕ) (hp : ℕ),
      ⌜args = [e, G.n, G.m, k, cAddr, hp] ∧
        G.IsValid ∧ 1 ≤ k ∧
        hp + colorAdjSpace G.n G.m k + rem < 2 ^ w ∧
        k * G.n + k + 4 < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list cAddr ((List.range G.m).map c) *
      Assn.free hp (colorAdjSpace G.n G.m k + rem)
  post := fun (G, c, k, rem) args v =>
    ⨆ (e : ℕ) (cAddr : ℕ) (hp : ℕ),
      ⌜args = [e, G.n, G.m, k, cAddr, hp] ∧
        v = hp + colorAdjSpace G.n G.m k⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list cAddr ((List.range G.m).map c) *
      Assn.adj (hp + 4 * G.m) (hp + 4 * G.m + k * G.n + 1) (k * G.n) (progColorAdj G c k) *
      Assn.free (hp + colorAdjSpace G.n G.m k) rem

/-- Cost of `buildColorAdj`. -/
def buildColorAdjCost (n m k : ℕ) : ℕ :=
  buildColorDirEdgesCost m + adjBuildCost (k * n) (2 * m) + (k * n + 1 + 2 * m) + 40

private theorem free_carve_colorAdj {hp n m k dirM rem : ℕ} (hdir : dirM ≤ 2 * m) :
    Assn.free hp (colorAdjSpace n m k + rem) =
      Assn.free hp (4 * m) *
      Assn.free (hp + 4 * m) (k * n + 1 + dirM) *
      Assn.free (hp + 4 * m + (k * n + 1 + dirM)) (2 * m - dirM) *
      Assn.free (hp + colorAdjSpace n m k) rem := by
  have h1 : colorAdjSpace n m k + rem =
      4 * m + ((k * n + 1 + dirM) + ((2 * m - dirM) + rem)) := by
    unfold colorAdjSpace; omega
  have h2 : hp + 4 * m + (k * n + 1 + dirM) + (2 * m - dirM) = hp + colorAdjSpace n m k := by
    unfold colorAdjSpace; omega
  calc Assn.free hp (colorAdjSpace n m k + rem)
      = Assn.free hp (4 * m + ((k * n + 1 + dirM) + ((2 * m - dirM) + rem))) := by rw [h1]
    _ = Assn.free hp (4 * m) *
          Assn.free (hp + 4 * m) ((k * n + 1 + dirM) + ((2 * m - dirM) + rem)) :=
        Assn.free_add' ..
    _ = Assn.free hp (4 * m) *
          (Assn.free (hp + 4 * m) (k * n + 1 + dirM) *
            Assn.free (hp + 4 * m + (k * n + 1 + dirM)) ((2 * m - dirM) + rem)) := by
        rw [Assn.free_add' (hp + 4 * m) (k * n + 1 + dirM)]
    _ = Assn.free hp (4 * m) *
          (Assn.free (hp + 4 * m) (k * n + 1 + dirM) *
            (Assn.free (hp + 4 * m + (k * n + 1 + dirM)) (2 * m - dirM) *
              Assn.free (hp + colorAdjSpace n m k) rem)) := by
        rw [Assn.free_add' (hp + 4 * m + (k * n + 1 + dirM)) (2 * m - dirM) rem, h2]
    _ = _ := by simp only [mul_assoc]

theorem buildColorAdj_meets {w : ℕ} {p : Program} {f dirP adjP : ℕ}
    (hproc : p.procs[f]? = some (buildColorAdj dirP adjP))
    (hdir : Meets w p dirP ((buildColorDirEdgesSpec w).withCost fun x _ => buildColorDirEdgesCost x.1.m))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((buildColorAdjSpec w).withCost fun x _ => buildColorAdjCost x.1.n x.1.m x.2.2.1) := by
  sep_enter ⟨G, c, k, rem⟩ with hG hk hfit hkn
  have hdirLen : (progColorDirEdges G c k).length ≤ 2 * G.m := progColorDirEdges_length_le G c k
  have hdirBounds : ∀ x ∈ progColorDirEdges G c k, x.1 < k * G.n := fun x hx =>
    (progColorDirEdges_bounds hG c k x hx).1
  have hhp4m : hp + 4 * G.m < 2 ^ w := by unfold colorAdjSpace at hfit; omega
  have hhpAdj : hp + 4 * G.m + k * G.n + 1 + (progColorDirEdges G c k).length < 2 ^ w := by
    unfold colorAdjSpace at hfit; omega
  have hretFit : hp + 4 * G.m + (k * G.n + 1 + 2 * G.m) < 2 ^ w := by
    unfold colorAdjSpace at hfit; omega
  sep_apply free_carve_colorAdj hdirLen
  sep_step from (G, c, k)
  have htank : Assn.free (hp + 4 * G.m) (k * G.n + 1 + (progColorDirEdges G c k).length) =
      Assn.tank (hp + 4 * G.m) (k * G.n + 1 + (progColorDirEdges G c k).length) *
        $ (-(k * G.n + 1 + (progColorDirEdges G c k).length : ℤ)) := by
    rw [Assn.tank, mul_assoc, ← Assn.credits_add]; simp
  sep_apply htank
  sep_step from (k * G.n, progColorDirEdges G c k, 0)
  sep_run
  · unfold buildColorAdjCost buildColorDirEdgesCost adjBuildCost; omega
  · unfold colorAdjSpace; omega

/-! ### Module -/

/-- Module containing `buildColorDirEdges` and `buildColorAdj` (depends on `adjMod`). -/
def colorAdjMod : Module String :=
  ⟨[("buildColorDirEdges", fun _ => buildColorDirEdges),
    ("buildColorAdj", fun idx => buildColorAdj (idx "buildColorDirEdges") (idx "adjBuild"))]⟩

theorem colorAdjMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hm : colorAdjMod.Placed p idx) (hadjM : adjMod.Placed p idx) (harrM : arrayMod.Placed p idx) :
    Meets w p (idx "buildColorDirEdges")
      ((buildColorDirEdgesSpec w).withCost fun x _ => buildColorDirEdgesCost x.1.m) ∧
    Meets w p (idx "buildColorAdj")
      ((buildColorAdjSpec w).withCost fun x _ => buildColorAdjCost x.1.n x.1.m x.2.2.1) := by
  have hdirP := hm.get (n := "buildColorDirEdges") (b := fun _ => buildColorDirEdges)
    (by simp [colorAdjMod])
  have hbuildP := hm.get (n := "buildColorAdj")
    (b := fun idx => buildColorAdj (idx "buildColorDirEdges") (idx "adjBuild"))
    (by simp [colorAdjMod])
  have hcnt := hadjM.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])
  have hpre := arrayMod_get harrM (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])
  have hfill := hadjM.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])
  have hab := hadjM.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])
  have hdir := buildColorDirEdges_meets (w := w) hdirP
  have hadj := adjBuild_meets hab (adjCount_meets hw hcnt) (prefixSums_meets hpre)
    (adjFill_meets hw hfill)
  exact ⟨hdir, buildColorAdj_meets hbuildP hdir hadj⟩

end Arboricity.Choose
