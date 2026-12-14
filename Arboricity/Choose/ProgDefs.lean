module

public import Arboricity.Graph.Answers
public import Arboricity.Choose.Defs
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency

/-!
# Program-layer definitions and specifications for Section 5

This file defines the WordRAM specifications, space bounds, and intermediate program-layer
structures for the algorithms of Section 5 of *Constructive Arboricity in Almost-Linear Time*,
built directly on top of the mathematical definitions in `Arboricity/Choose/Defs.lean`:

* `chooseOutputSpec` and `chooseSpace`: specification of Algorithm 2 (`Choose`, Theorem 6)
  producing `IsChooseOutput I A.toFinset` in `O(m + k n)` time and space.
* `reduceDensitySpec` and `reduceSpace`: specification of Algorithm 1 (`ReduceDensity`, Theorem 5)
  producing `G.IsReduceAnswer k t (G.uncolored c) A.toFinset` in `O(m + k n)` time and space.
* Program-layer intermediate representations prefixed with `prog`/`Prog`:
  color-separated adjacency arrays (`progColorDirEdges`, `progColorAdj`), rooting of `H`
  (`ProgColorRooting`), biased integer weights `k * t * w(v)` (`progInitWeightsZ`,
  `progEncodeWeights`), and `AdjustWeights` reconnection (`progReconnectPar`,
  `progReconnectedGraph`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Edge set of a color class -/

/-- The `Finset` of edge indices of `G` assigned color `i` by `c`. -/
def progColorEdges (G : Multigraph) (c : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.range G.m).filter fun j => c j = i

/-! ### Phase 0: Color-separated adjacency arrays -/

/-- Auxiliary builder for `progColorDirEdges`: emits directed edges `((col - 1) * n + u, v)` and
`((col - 1) * n + v, u)` for each edge `(u, v)` with `1 ≤ col ≤ k`. -/
def progColorDirEdgesAux (n k : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | (u, v) :: es, col :: cs =>
    if 1 ≤ col ∧ col ≤ k then
      ((col - 1) * n + u, v) :: ((col - 1) * n + v, u) :: progColorDirEdgesAux n k es cs
    else
      progColorDirEdgesAux n k es cs
  | _, _ => []

/-- The list of directed edges on `k * G.n` vertex-color pairs `(ci * G.n + u, v)` obtained by
separating the colored edges of `G` by color `1, …, k` in input order. -/
def progColorDirEdges (G : Multigraph) (c : ℕ → ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  progColorDirEdgesAux G.n k G.edges ((List.range G.m).map c)

/-- The per-color adjacency function: `progColorAdj G c k (ci * G.n + u)` is the list of
neighbors of `u` in color `ci + 1` in input order of `G.edges`. -/
def progColorAdj (G : Multigraph) (c : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ :=
  adjOf (progColorDirEdges G c k)

theorem progColorDirEdgesAux_length_le (n k : ℕ) (es : List (ℕ × ℕ)) (cs : List ℕ) :
    (progColorDirEdgesAux n k es cs).length ≤ 2 * es.length := by
  induction es generalizing cs with
  | nil => simp [progColorDirEdgesAux]
  | cons e es ih =>
    cases cs with
    | nil => simp [progColorDirEdgesAux]
    | cons col cs =>
      simp only [progColorDirEdgesAux, List.length_cons]
      split_ifs
      · have := ih cs; simp only [List.length_cons]; omega
      · have := ih cs; omega

theorem progColorDirEdges_length_le (G : Multigraph) (c : ℕ → ℕ) (k : ℕ) :
    (progColorDirEdges G c k).length ≤ 2 * G.m := by
  simpa [progColorDirEdges, Multigraph.m] using
    progColorDirEdgesAux_length_le G.n k G.edges ((List.range G.m).map c)

theorem progColorDirEdgesAux_bounds {n k : ℕ} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ x ∈ progColorDirEdgesAux n k es cs, x.1 < k * n ∧ x.2 < n := by
  induction es generalizing cs with
  | nil => simp [progColorDirEdgesAux]
  | cons e es ih =>
    cases cs with
    | nil => simp [progColorDirEdgesAux]
    | cons col cs =>
      simp only [progColorDirEdgesAux]
      have he := hv e (List.mem_cons_self ..)
      have hrest := ih (cs := cs) fun e' he' => hv e' (List.mem_cons_of_mem _ he')
      split_ifs with hcol
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨?_, he.2⟩
          have : (col - 1) * n + e.1 < (col - 1 + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨?_, he.1⟩
            have : (col - 1) * n + e.2 < (col - 1 + 1) * n := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
          · exact hrest x hx
      · exact hrest

theorem progColorDirEdges_bounds {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ) (k : ℕ) :
    ∀ x ∈ progColorDirEdges G c k, x.1 < k * G.n ∧ x.2 < G.n :=
  progColorDirEdgesAux_bounds fun e he => ⟨(hG e he).1, (hG e he).2.1⟩

/-- `progColorAdj G c k (ci * G.n + u)` equals the neighbor list `(incidentEdges G F u).map Prod.snd`
for `F = progColorEdges G c (ci + 1)` (preserving input order of `G.edges`). -/
theorem progColorAdj_eq_incidentEdges_snd {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ)
    {k ci u : ℕ} (hci : ci < k) (hu : u < G.n) :
    progColorAdj G c k (ci * G.n + u) =
      (incidentEdges G (progColorEdges G c (ci + 1)) u).map Prod.snd := by
  unfold progColorAdj adjOf progColorDirEdges incidentEdges progColorEdges
  simp only [Finset.mem_filter, Finset.mem_range]
  suffices h : ∀ (es : List (ℕ × ℕ)) (js : List ℕ),
      (∀ e ∈ es, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2) →
      (∀ t (ht : t < js.length), G.edges[js[t]'ht]? = es[t]?) →
      es.length = js.length →
      (∀ t ∈ js, t < G.m) →
      ((progColorDirEdgesAux G.n k es (js.map c)).filter fun x => decide (x.1 = ci * G.n + u)).map Prod.snd =
        (js.filterMap fun j =>
          if j < G.m ∧ c j = ci + 1 then
            match G.edges[j]? with
            | some (a, b) => if a = u then some (j, b) else if b = u then some (j, a) else none
            | none => none
          else none).map Prod.snd by
    exact h G.edges (List.range G.m) hG
      (fun t ht => by simp at ht; simp)
      (by simp [Multigraph.m])
      (fun t ht => by simpa using ht)
  intro es js hvalid hmatch hlen hlt
  induction es generalizing js with
  | nil =>
    cases js with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases js with
    | nil => simp at hlen
    | cons j js =>
      have he := hvalid e (List.mem_cons_self ..)
      have hje : G.edges[j]? = some e := by
        have := hmatch 0 (by simp)
        simpa using this
      have hjlt : j < G.m := hlt j (List.mem_cons_self ..)
      have hrest := ih js
        (fun e' he' => hvalid e' (List.mem_cons_of_mem _ he'))
        (fun t ht => by
          have := hmatch (t + 1) (by simp; omega)
          simpa using this)
        (by simp at hlen; omega)
        (fun t ht => hlt t (List.mem_cons_of_mem _ ht))
      rcases e with ⟨a, b⟩
      dsimp only at he hje
      simp only [List.map_cons, progColorDirEdgesAux, List.filterMap_cons, hjlt, true_and, hje]
      by_cases hcj : c j = ci + 1
      · have hbounds : 1 ≤ c j ∧ c j ≤ k := by omega
        have hsub : c j - 1 = ci := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hbounds h), ite_eq_left_iff.mpr (fun h => absurd hcj h)]
        rw [hsub]
        by_cases hau : a = u
        · have hbu : b ≠ u := by omega
          have h2 : ci * G.n + b ≠ ci * G.n + u := by omega
          simp only [List.filter_cons, h2, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, hau, hrest]
        · by_cases hbu : b = u
          · have h1 : ci * G.n + a ≠ ci * G.n + u := by omega
            simp only [List.filter_cons, h1, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.map_cons, hau, hbu, hrest]
          · have h1 : ci * G.n + a ≠ ci * G.n + u := by omega
            have h2 : ci * G.n + b ≠ ci * G.n + u := by omega
            simp only [List.filter_cons, h1, h2, decide_false, Bool.false_eq_true,
              ↓reduceIte, hau, hbu, hrest]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcj)]
        split_ifs with hbounds
        · have hne : c j - 1 ≠ ci := by omega
          have h1 : (c j - 1) * G.n + a ≠ ci * G.n + u := by
            intro heq
            have hdiv1 : ((c j - 1) * G.n + a) / G.n = c j - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he.1, Nat.add_zero]
            have hdiv2 : (ci * G.n + u) / G.n = ci := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
            rw [heq] at hdiv1; omega
          have h2 : (c j - 1) * G.n + b ≠ ci * G.n + u := by
            intro heq
            have hdiv1 : ((c j - 1) * G.n + b) / G.n = c j - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he.2.1, Nat.add_zero]
            have hdiv2 : (ci * G.n + u) / G.n = ci := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
            rw [heq] at hdiv1; omega
          simp only [List.filter_cons, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, hrest]
        · exact hrest

/-! ### Phase 1: Forming `H` and rooting each color (Algorithm 1, lines 1–6) -/

/-- Reachability in `G` using only edges of color `i`. -/
def ProgColorReach (G : Multigraph) (c : ℕ → ℕ) (i u v : ℕ) : Prop :=
  ∃ steps, G.IsWalk {j | c j = i} u steps v

/-- Following `par` in color `ci` from `v` reaches the root `n` in at most `d` hops. -/
def ProgParReachesRoot (n : ℕ) (par : List ℕ) (ci : ℕ) : ℕ → ℕ → Prop
  | 0, v => v = n
  | d + 1, v => v = n ∨ (v < n ∧ ProgParReachesRoot n par ci d (par.getD (ci * n + v) (n + 1)))

/-- `ProgColorRooting G c k par chCnt degH` specifies the output of Algorithm 1, lines 1–4:
forming `H` by joining the new root `r = G.n` to the first vertex (in `0, …, G.n - 1`) of each
component of each color `i ∈ {1, …, k}`, rooting each tree `F_i` at `r`, recording `par[ci*n+v]`
and `chCnt[ci*n+u]` for `ci < k` and `v, u < G.n`, and recording `degH[0 .. G.n]`. -/
structure ProgColorRooting (G : Multigraph) (c : ℕ → ℕ) (k : ℕ)
    (par chCnt degH : List ℕ) : Prop where
  par_len : par.length = k * G.n
  chCnt_len : chCnt.length = k * G.n
  degH_len : degH.length = G.n + 1
  par_le : ∀ ci < k, ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n
  par_ne : ∀ ci < k, ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≠ v
  par_edge : ∀ ci < k, ∀ v < G.n,
    par.getD (ci * G.n + v) (G.n + 1) < G.n →
      par.getD (ci * G.n + v) (G.n + 1) ∈ progColorAdj G c k (ci * G.n + v)
  par_reaches : ∀ ci < k, ∀ v < G.n, ProgParReachesRoot G.n par ci G.n v
  root_min : ∀ ci < k, ∀ v < G.n,
    par.getD (ci * G.n + v) (G.n + 1) = G.n →
      ∀ u < v, ¬ ProgColorReach G c (ci + 1) u v
  edges_oriented : ∀ ci < k, ∀ u < G.n, ∀ v ∈ progColorAdj G c k (ci * G.n + u),
    par.getD (ci * G.n + u) (G.n + 1) = v ∨ par.getD (ci * G.n + v) (G.n + 1) = u
  chCnt_eq : ∀ ci < k, ∀ u < G.n,
    chCnt.getD (ci * G.n + u) 0 =
      ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = u)).length
  degH_vert : ∀ v < G.n,
    degH.getD v 0 = G.degree v +
      ((List.range k).filter fun ci => decide (par.getD (ci * G.n + v) (G.n + 1) = G.n)).length
  degH_root :
    degH.getD G.n 0 =
      ((List.range k).map fun ci =>
        ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = G.n)).length).sum

/-- The initial integer weights `W(v) = k * t * w(v)` of Algorithm 1 line 6 and Algorithm 3 line 2:
`t * deg_H(v) - 2 * k * (t - 1)` for `v < n`, and `t * deg_H(n)` for `r = n`. -/
def progInitWeightsZ (n k t : ℕ) (degH : List ℕ) : List ℤ :=
  (List.range n).map (fun v => (t : ℤ) * (degH.getD v 0 : ℤ) - 2 * (k : ℤ) * ((t : ℤ) - 1)) ++
    [(t : ℤ) * (degH.getD n 0 : ℤ)]

/-- Biased word encoding of `W(v) = k * t * w(v)` with offset `bias = 2 * k * t`:
`W_enc(v) = (W(v) + 2 * k * t).toNat`. -/
def progEncodeWeights (bias : ℕ) (W : List ℤ) : List ℕ :=
  W.map fun x => (x + (bias : ℤ)).toNat

/-! ### Phase 2: AdjustWeights reconnection (Algorithm 3) -/

/-- Reconnect isolated vertices to `r = n` in `par`: replace `n + 1` with `n`. -/
def progReconnectPar (n : ℕ) (par : List ℕ) : List ℕ :=
  par.map fun p => if p = n + 1 then n else p

/-- The colored edges of the reconnected graph `J` on `n + 1` vertices: for `ci = 0, …, k - 1`
and `v = 0, …, n - 1`, edge `ci * n + v` joins `v` and `par'[ci * n + v]`. -/
def progReconnectedEdges (n k : ℕ) (par' : List ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun ci =>
    (List.range n).map fun v => (v, par'.getD (ci * n + v) n)

/-- The color of edge `j = ci * n + v` in `progReconnectedEdges`: `j / n + 1`. -/
def progReconnectedColor (n : ℕ) (j : ℕ) : ℕ :=
  j / n + 1

/-- The multigraph `J_col` of the `k * n` colored edges returned by `AdjustWeights`. -/
def progReconnectedGraph (n k : ℕ) (par' : List ℕ) : Multigraph :=
  ⟨n + 1, progReconnectedEdges n k par'⟩

/-! ### Space bounds and WordRAM specifications of `Choose` and `ReduceDensity` -/

/-- Exact scratch + output space (in words) allocated by `Choose` on `(N, m, k)`. -/
def chooseSpace (N m k : ℕ) : ℕ :=
  6 * m + 5 * (k * N) + 9 * N + k + 6

/-- Exact scratch + output space (in words) allocated by `ReduceDensity` on `(n, m, k)`. -/
def reduceSpace (n m k : ℕ) : ℕ :=
  6 * m + 7 * (k * n) + 7 * n + 4 + chooseSpace (n + 1) (k * n) k

theorem chooseSpace_le {N m k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    chooseSpace N m k ≤ 21 * (m + k * N + 1) := by
  have h1 : N ≤ k * N := Nat.le_mul_of_pos_left N hk
  have h2 : k ≤ k * N := Nat.le_mul_of_pos_right k hN
  unfold chooseSpace; omega

theorem reduceSpace_le {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    reduceSpace n m k ≤ 48 * (m + k * n + 1) := by
  have h1 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have h2 : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  have h3 : k * (n + 1) = k * n + k := Nat.mul_succ k n
  unfold reduceSpace chooseSpace; omega

/-- Named input tuple for `chooseOutputSpec` (Algorithm 2, Theorem 6), wrapping `ChooseInput`
from `Arboricity/Choose/Defs.lean` together with its WordRAM encoding (`c`, integer numerators
`W`, common denominator `denom`, and heap remainder `rem`). -/
structure ProgChooseArgs where
  /-- Mathematical input of Theorem 6 (`Arboricity/Choose/Defs.lean`). -/
  input : ChooseInput
  /-- Partial coloring whose color classes `1, …, k` are `input.F 1, …, input.F k`. -/
  c : ℕ → ℕ
  /-- Scaled nonnegative integer weights `W[v] = denom * input.w v` of length `input.G.n`. -/
  W : List ℕ
  /-- Common positive denominator (`1 ≤ denom`). -/
  denom : ℕ
  /-- Remaining free heap cells after `chooseSpace`. -/
  rem : ℕ

/-- **Specification of `Choose` (Algorithm 2, Theorem 6)** without cost (attach cost with
`Spec.withCost`). Takes `[e, n, m, k, r, cAddr, wAddr, denom, hp]`, writes `A` as a
length-prefixed list `Assn.seq hp A` with `A.Nodup`, `A.head? = some x.input.r`, and
`IsChooseOutput x.input A.toFinset`, and returns the new heap pointer
`hp + chooseSpace x.input.G.n x.input.G.m x.input.k`. -/
def chooseOutputSpec (w : ℕ) : Spec ProgChooseArgs where
  pre := fun x args =>
    ⨆ (e : ℕ) (cAddr : ℕ) (wAddr : ℕ) (hp : ℕ),
      ⌜args = [e, x.input.G.n, x.input.G.m, x.input.k, x.input.r, cAddr, wAddr, x.denom, hp] ∧
        1 ≤ x.input.k ∧ 1 ≤ x.denom ∧
        x.input.G.IsPartialColoring x.input.k x.c ∧
        (∀ i, 1 ≤ i → i ≤ x.input.k → x.input.F i = progColorEdges x.input.G x.c i) ∧
        x.W.length = x.input.G.n ∧
        (∀ v < x.input.G.n, x.input.w v = (x.W.getD v 0 : ℚ) / (x.denom : ℚ)) ∧
        hp + chooseSpace x.input.G.n x.input.G.m x.input.k + x.rem < 2 ^ w ∧
        (∀ v < x.input.G.n, 3 * x.W.getD v 0 < 2 ^ w) ∧
        2 * x.denom < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list e (edgeCells x.input.G.edges) *
      Assn.list cAddr ((List.range x.input.G.m).map x.c) *
      Assn.list wAddr x.W *
      Assn.free hp (chooseSpace x.input.G.n x.input.G.m x.input.k + x.rem)
  post := fun x args v =>
    ⨆ (e : ℕ) (cAddr : ℕ) (wAddr : ℕ) (hp : ℕ) (A : List ℕ),
      ⌜args = [e, x.input.G.n, x.input.G.m, x.input.k, x.input.r, cAddr, wAddr, x.denom, hp] ∧
        v = hp + chooseSpace x.input.G.n x.input.G.m x.input.k ∧
        A.Nodup ∧ A.head? = some x.input.r ∧
        IsChooseOutput x.input A.toFinset⌝ *
      Assn.list e (edgeCells x.input.G.edges) *
      Assn.list cAddr ((List.range x.input.G.m).map x.c) *
      Assn.list wAddr x.W *
      Assn.seq hp A *
      Assn.free (hp + chooseSpace x.input.G.n x.input.G.m x.input.k) x.rem

/-- Named input tuple for `reduceDensitySpec`. -/
structure ProgReduceArgs where
  /-- The multigraph `G` with `n` vertices and `m` edges. -/
  G : Multigraph
  /-- Number of colors (`k ≥ 1`). -/
  k : ℕ
  /-- Density parameter (`1 ≤ t ≤ G.n`). -/
  t : ℕ
  /-- Partial coloring of `G` with `k` colors. -/
  c : ℕ → ℕ
  /-- Remaining free heap cells after `reduceSpace G.n G.m k`. -/
  rem : ℕ

/-- **Specification of `ReduceDensity` (Algorithm 1, Theorem 5)** without cost (attach cost with
`Spec.withCost`). Takes `[e, n, m, k, t, cAddr, hp]`, writes `A` as a length-prefixed
list `Assn.seq hp A` with `A.Nodup` satisfying `G.IsReduceAnswer k t (G.uncolored c) A.toFinset`,
and returns the new heap pointer `hp + reduceSpace G.n G.m k`. -/
def reduceDensitySpec (w : ℕ) : Spec ProgReduceArgs where
  pre := fun x args =>
    ⨆ (e : ℕ) (cAddr : ℕ) (hp : ℕ),
      ⌜args = [e, x.G.n, x.G.m, x.k, x.t, cAddr, hp] ∧
        x.G.IsValid ∧ 1 ≤ x.k ∧ 1 ≤ x.t ∧ x.t ≤ x.G.n ∧
        x.G.IsPartialColoring x.k x.c ∧
        hp + reduceSpace x.G.n x.G.m x.k + x.rem < 2 ^ w ∧
        3 * x.t * (x.G.m + x.k * x.G.n + 2 * x.k) + 10 < 2 ^ w⌝ *
      Assn.list e (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c) *
      Assn.free hp (reduceSpace x.G.n x.G.m x.k + x.rem)
  post := fun x args v =>
    ⨆ (e : ℕ) (cAddr : ℕ) (hp : ℕ) (A : List ℕ),
      ⌜args = [e, x.G.n, x.G.m, x.k, x.t, cAddr, hp] ∧
        v = hp + reduceSpace x.G.n x.G.m x.k ∧
        A.Nodup ∧
        x.G.IsReduceAnswer x.k x.t (x.G.uncolored x.c) A.toFinset⌝ *
      Assn.list e (edgeCells x.G.edges) *
      Assn.list cAddr ((List.range x.G.m).map x.c) *
      Assn.seq hp A *
      Assn.free (hp + reduceSpace x.G.n x.G.m x.k) x.rem

end Arboricity.Choose
