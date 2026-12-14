module

public import Arboricity.Star.Walks
public import Arboricity.Flow.Cost
public import Arboricity.Flow.SolveNet
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Std.Adjacency

/-!
# Star insertion: program specifications and concrete Table 1 network

This file defines the Word-RAM specifications for Theorem 3 (Section 3.5) in terms of the
mathematical definitions in `Arboricity/Star/Defs.lean` and the flow
definitions in `Arboricity/Flow/Cost.lean` and `Arboricity/Flow/SolveNet.lean`:

* `starScratchSpace`, `starSolverSpace`, `starSpace`: explicit polynomial memory bounds for
  Theorem 3.
* `starSpec`: the public interface specification of Theorem 3 (`IsStarAnswer`).
* `starProgSpec`: the program-layer specification whose postcondition states that the output is
  `trivialColoring` / `trivialTightSet` when `k ≥ m`, or `recoverColor` / `tightSet` for a
  concrete `StarNetwork` `S` and an integral minimum-cost flow `f` of `S.net` when `1 ≤ k < m`.
* `mkStarNetwork`: builds a `StarNetwork H k r c` from the nodup lists of active vertices `vList`
  and active color pairs `cnList` produced by linear scans in Steps 2–3, placing each edge `e`'s
  two outgoing arcs at indices `2 * e` and `2 * e + 1`, together with size, validity, and
  word-size bounds.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Star

/-! ### Space bounds -/

/-- Scratch and output memory (in words) allocated by `starInsert` before calling `solveNet`. -/
def starScratchSpace (n m : ℕ) : ℕ :=
  9 * n + 69 * m + 7

/-- Upper bound on `2 ^ (wordSize c' N.encode + 1) + 2` for a Table 1 network of an `m`-edge
multigraph. -/
def starSolverSpace (c' m : ℕ) : ℕ :=
  2 * (2 * (m + 30) ^ 2) ^ c' + 4

/-- Total heap space (in words) required by `starInsert` on a multigraph with `n` vertices and `m`
edges when the flow solver uses word-size constant `c'`. -/
def starSpace (c' n m : ℕ) : ℕ :=
  starScratchSpace n m + starSolverSpace c' m

/-! ### Theorem 3 specifications -/

/-- Input parameters for Theorem 3 (star insertion). -/
structure StarInput where
  /-- The multigraph `H`. -/
  H : Multigraph
  /-- The star center `r < H.n`. -/
  r : ℕ
  /-- The number of colors `k ≥ 1`. -/
  k : ℕ
  /-- The input coloring of `H - r` with `k` colors. -/
  c : ℕ → ℕ

/-- **Specification of Theorem 3** (`starInsert`):
* Arguments: `[eAddr, n, m, r, k, cAddr, h]`.
* Pre: `H` is valid, `r < n`, `1 ≤ k`, `c` colors `H - r` with `k` colors,
  `h + starSpace c' n m ≤ 2 ^ w`, `(m + 1) ^ 2 < 2 ^ w`. Owns the edge list at `eAddr`, the old
  coloring at `cAddr`, and all free memory from `h` up to `2 ^ w`.
* Post: returns the new heap pointer `v` with `h + m + 2 ≤ v ≤ h + starSpace c' n m`, keeps the
  input arrays unchanged, writes the new coloring `(List.range m).map c'` at `h`, writes the tight
  set `S` as a length-prefixed nodup list `sList` at `h + m` (`Assn.seq (h + m) sList`), owns the
  remaining free memory from `v` up to `2 ^ w`, satisfies `H.IsStarAnswer k r c' sList.toFinset`,
  and carries flow debt `$ (-(D * flowCost T L))` for a list `L` with `L.length ≤ 1` and
  `arcTotal L ≤ 8 * m`. -/
def starSpec (w c' : ℕ) (T : Network → ℕ) (D : ℕ) : Spec StarInput where
  pre x args := ⨆ (eAddr : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.H.n, x.H.m, x.r, x.k, cAddr, h] ∧
      x.H.IsValid ∧ x.r < x.H.n ∧ 1 ≤ x.k ∧
      x.H.IsColoringOff x.k x.c {x.r} ∧
      h + starSpace c' x.H.n x.H.m ≤ 2 ^ w ∧
      (x.H.m + 1) ^ 2 < 2 ^ w⌝ *
    Assn.list eAddr (edgeCells x.H.edges) *
    Assn.list cAddr ((List.range x.H.m).map x.c) *
    Assn.free h (2 ^ w - h)
  post x args v := ⨆ (eAddr : ℕ) (cAddr : ℕ) (h : ℕ) (c'f : ℕ → ℕ) (sList : List ℕ)
      (L : List Network),
    ⌜args = [eAddr, x.H.n, x.H.m, x.r, x.k, cAddr, h] ∧
      h + x.H.m + 2 ≤ v ∧ v ≤ h + starSpace c' x.H.n x.H.m ∧
      x.H.IsStarAnswer x.k x.r c'f sList.toFinset ∧
      sList.Nodup ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      L.length ≤ 1 ∧ arcTotal L ≤ 8 * x.H.m⌝ *
    Assn.list eAddr (edgeCells x.H.edges) *
    Assn.list cAddr ((List.range x.H.m).map x.c) *
    Assn.list h ((List.range x.H.m).map c'f) *
    Assn.seq (h + x.H.m) sList *
    Assn.free v (2 ^ w - v) *
    $ (-((D * flowCost T L : ℕ) : ℤ))

/-- What the star-insertion program computes, expressed directly in terms of the mathematical
definitions of `Arboricity/Star/Defs.lean`:
* When `m ≤ k`, it outputs `trivialColoring H` and `trivialTightSet r` with `L = []`.
* When `k < m`, it builds a `StarNetwork H k r c`, solves it for an integral minimum-cost flow
  `f`, and outputs `recoverColor H k r c (tailChoiceOfFlow S f)` and
  `tightSet H r (tailChoiceOfFlow S f)` with `L = [S.net]`. -/
def StarProgResult (x : StarInput) (c'f : ℕ → ℕ) (sList : List ℕ) (L : List Network) : Prop :=
  (x.H.m ≤ x.k ∧ L = [] ∧ (∀ e < x.H.m, c'f e = trivialColoring x.H e) ∧
    sList.toFinset = trivialTightSet x.r) ∨
  (x.k < x.H.m ∧ ∃ (S : StarNetwork x.H x.k x.r x.c) (f : ℕ → ℕ),
    L = [S.net] ∧ S.net.IsMinCostFlow f ∧
    (∀ e < x.H.m, c'f e = recoverColor x.H x.k x.r x.c (tailChoiceOfFlow S f) e) ∧
    sList.toFinset = tightSet x.H x.r (tailChoiceOfFlow S f))

/-- Program-layer specification of `starInsert`: identical to `starSpec`, except the postcondition
gives `StarProgResult` directly in terms of `Defs.lean`. Composing with the mathematical
correctness lemmas of Section 3 (`IsStarAnswer`) yields `starSpec` (`theorem_3`). -/
def starProgSpec (w c' : ℕ) (T : Network → ℕ) (D : ℕ) : Spec StarInput where
  pre := (starSpec w c' T D).pre
  post x args v := ⨆ (eAddr : ℕ) (cAddr : ℕ) (h : ℕ) (c'f : ℕ → ℕ) (sList : List ℕ)
      (L : List Network),
    ⌜args = [eAddr, x.H.n, x.H.m, x.r, x.k, cAddr, h] ∧
      h + x.H.m + 2 ≤ v ∧ v ≤ h + starSpace c' x.H.n x.H.m ∧
      StarProgResult x c'f sList L ∧
      sList.Nodup ∧
      (∀ N ∈ L, N.IsAdmissible) ∧
      L.length ≤ 1 ∧ arcTotal L ≤ 8 * x.H.m⌝ *
    Assn.list eAddr (edgeCells x.H.edges) *
    Assn.list cAddr ((List.range x.H.m).map x.c) *
    Assn.list h ((List.range x.H.m).map c'f) *
    Assn.seq (h + x.H.m) sList *
    Assn.free v (2 ^ w - v) *
    $ (-((D * flowCost T L : ℕ) : ℤ))

/-! ### Endpoint and `edgeCells` helper lemmas -/




theorem isMeeting_singleton_iff_of_lt {H : Multigraph} {v e : ℕ} (he : e < H.m) :
    H.IsMeeting {v} e ↔ edgeFst H e = v ∨ edgeSnd H e = v := by
  have hm : e < H.edges.length := he
  simp only [Multigraph.IsMeeting, List.getElem?_eq_getElem hm, Option.any_some,
    Finset.mem_singleton, decide_eq_true_eq, edgeFst, edgeSnd, Option.map_some, Option.getD_some]

theorem old_edge_endpoints_ne {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {e : ℕ} (he : e < H.m) (hce : c e ≠ 0) :
    edgeFst H e ≠ r ∧ edgeSnd H e ≠ r := by
  have hnm : ¬ H.IsMeeting {r} e := (hc.2 e he).mp hce
  rw [isMeeting_singleton_iff_of_lt he] at hnm
  exact ⟨fun h => hnm (Or.inl h), fun h => hnm (Or.inr h)⟩

theorem newEdgeOther_lt_and_ne {H : Multigraph} (hV : H.IsValid) {r e : ℕ}
    (he : e < H.m) (hmeet : H.IsMeeting {r} e) :
    newEdgeOther H r e < H.n ∧ newEdgeOther H r e ≠ r ∧ H.IsMeeting {newEdgeOther H r e} e := by
  rw [isMeeting_singleton_iff_of_lt he] at hmeet
  have hne := edgeFst_ne_edgeSnd hV he
  have hu := edgeFst_lt hV he
  have hv := edgeSnd_lt hV he
  unfold newEdgeOther
  split_ifs with h
  · exact ⟨hv, by omega, (isMeeting_singleton_iff_of_lt he).mpr (Or.inr rfl)⟩
  · rcases hmeet with h1 | h2
    · exact absurd h1 h
    · exact ⟨hu, by omega, (isMeeting_singleton_iff_of_lt he).mpr (Or.inl rfl)⟩

theorem length_edgeCells_list (E : List (ℕ × ℕ)) :
    (edgeCells E).length = 2 * E.length := by
  unfold edgeCells
  induction E with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

theorem length_edgeCells_multigraph (H : Multigraph) :
    (edgeCells H.edges).length = 2 * H.m :=
  length_edgeCells_list H.edges

private theorem edgeCells_getElem_even_aux (E : List (ℕ × ℕ)) {e : ℕ} (hm : e < E.length) :
    (edgeCells E)[2 * e]'(by rw [length_edgeCells_list]; omega) = (E[e]'hm).1 := by
  induction E generalizing e with
  | nil => simp at hm
  | cons p ps ih =>
    cases e with
    | zero => simp [edgeCells]
    | succ e' =>
      simpa [edgeCells, show 2 * (e' + 1) = (2 * e' + 1) + 1 by omega] using ih (by simpa using hm)

private theorem edgeCells_getElem_odd_aux (E : List (ℕ × ℕ)) {e : ℕ} (hm : e < E.length) :
    (edgeCells E)[2 * e + 1]'(by rw [length_edgeCells_list]; omega) = (E[e]'hm).2 := by
  induction E generalizing e with
  | nil => simp at hm
  | cons p ps ih =>
    cases e with
    | zero => simp [edgeCells]
    | succ e' =>
      simpa [edgeCells, show 2 * (e' + 1) + 1 = (2 * e' + 1) + 2 by omega] using ih (by simpa using hm)

theorem edgeCells_getElem_even {H : Multigraph} {e : ℕ} (he : e < H.m) :
    (edgeCells H.edges)[2 * e]'(by rw [length_edgeCells_multigraph]; omega) = edgeFst H e := by
  have hm : e < H.edges.length := he
  simp only [edgeFst, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
  exact edgeCells_getElem_even_aux H.edges hm

theorem edgeCells_getElem_odd {H : Multigraph} {e : ℕ} (he : e < H.m) :
    (edgeCells H.edges)[2 * e + 1]'(by rw [length_edgeCells_multigraph]; omega) = edgeSnd H e := by
  have hm : e < H.edges.length := he
  simp only [edgeSnd, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
  exact edgeCells_getElem_odd_aux H.edges hm

/-! ### Concrete `StarNetwork` from linear-scan node lists -/

/-- `vList` lists without duplicates all active vertex nodes (`v ≠ r` meeting some edge of `H`). -/
def IsActiveVerts (H : Multigraph) (r : ℕ) (vList : List ℕ) : Prop :=
  vList.Nodup ∧ vList.length ≤ 2 * H.m ∧ ∀ v, v ∈ vList ↔ v ≠ r ∧ HasIncidentEdge H v

/-- `cnList` lists without duplicates all active color nodes `(v, j)` (`HasOldColorAt H r c v j`). -/
def IsActiveColors (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (cnList : List (ℕ × ℕ)) : Prop :=
  cnList.Nodup ∧ cnList.length ≤ 2 * H.m ∧ ∀ v j, (v, j) ∈ cnList ↔ HasOldColorAt H r c v j

/-- Node numbering produced by Steps 2–3:
* edge node `e` ↦ `e` (`0 .. m - 1`),
* sink ↦ `m`,
* vertex node `v` ↦ `m + 1 + vList.idxOf v`,
* color node `(v, j)` ↦ `m + 1 + vList.length + cnList.idxOf (v, j)`. -/
def scanNodeId (H : Multigraph) (vList : List ℕ) (cnList : List (ℕ × ℕ)) : Node → ℕ
  | .edge e => e
  | .sink => H.m
  | .vertex v => H.m + 1 + vList.idxOf v
  | .color v j => H.m + 1 + vList.length + cnList.idxOf (v, j)

/-- Inverse of `scanNodeId`. -/
def scanNodeOf (H : Multigraph) (vList : List ℕ) (cnList : List (ℕ × ℕ)) (u : ℕ) : Node :=
  if u < H.m then .edge u
  else if u = H.m then .sink
  else if u < H.m + 1 + vList.length then .vertex (vList.getD (u - (H.m + 1)) 0)
  else
    let p := cnList.getD (u - (H.m + 1 + vList.length)) (0, 0)
    .color p.1 p.2

/-- Arc numbering produced by Step 3:
* edge `e`'s two outgoing arcs sit at `2 * e` and `2 * e + 1` (`0 .. 2m - 1`),
* color node `ci`'s free and paid arcs sit at `2m + 2 * ci` and `2m + 2 * ci + 1`,
* vertex node `vi`'s sink arc sits at `2m + 2 * cnList.length + vi`. -/
def scanArcId (H : Multigraph) (vList : List ℕ) (cnList : List (ℕ × ℕ)) : TableArc → ℕ
  | .oldFst e => 2 * e
  | .oldSnd e => 2 * e + 1
  | .newAccept e => 2 * e
  | .newReject e => 2 * e + 1
  | .colorFree v j => 2 * H.m + 2 * cnList.idxOf (v, j)
  | .colorPaid v j => 2 * H.m + 2 * cnList.idxOf (v, j) + 1
  | .vertexSink v => 2 * H.m + 2 * cnList.length + vList.idxOf v

/-- Inverse of `scanArcId`. -/
def scanArcOf (H : Multigraph) (r : ℕ) (vList : List ℕ) (cnList : List (ℕ × ℕ)) (i : ℕ) :
    TableArc :=
  if i < 2 * H.m then
    let e := i / 2
    if ¬ H.IsMeeting {r} e then
      if i % 2 = 0 then .oldFst e else .oldSnd e
    else
      if i % 2 = 0 then .newAccept e else .newReject e
  else if i < 2 * H.m + 2 * cnList.length then
    let ci := (i - 2 * H.m) / 2
    let p := cnList.getD ci (0, 0)
    if (i - 2 * H.m) % 2 = 0 then .colorFree p.1 p.2 else .colorPaid p.1 p.2
  else
    .vertexSink (vList.getD (i - (2 * H.m + 2 * cnList.length)) 0)

/-- The concrete `Network` built by Step 3 from `vList` and `cnList`. -/
noncomputable def scanNetwork (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) : Network where
  supply := List.replicate H.m (1 : ℤ) ++ [-(H.m : ℤ)] ++
    List.replicate (vList.length + cnList.length) 0
  arcs := (List.range (2 * H.m + 2 * cnList.length + vList.length)).map fun i =>
    (scanArcOf H r vList cnList i).toArc H k r c (scanNodeId H vList cnList)

theorem scanNetwork_nodes (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) :
    (scanNetwork H k r c vList cnList).nodes = H.m + 1 + vList.length + cnList.length := by
  simp only [Network.nodes, scanNetwork, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

theorem scanNetwork_arcs_length (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) :
    (scanNetwork H k r c vList cnList).arcs.length =
      2 * H.m + 2 * cnList.length + vList.length := by
  simp [scanNetwork]

private theorem getD_idxOf_of_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x d : α}
    (hx : x ∈ l) : l.getD (l.idxOf x) d = x := by
  have hlt := List.idxOf_lt_length_of_mem hx
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

private theorem idxOf_getD_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) (d : α) :
    l.idxOf (l.getD i d) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hnd.idxOf_getElem i hi

/-- `scanNetwork` realizes `StarNetwork H k r c` whenever `vList` and `cnList` list the active
vertices and active color pairs without duplicates. -/
noncomputable def mkStarNetwork {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList) :
    StarNetwork H k r c where
  net := scanNetwork H k r c vList cnList
  nodeId := scanNodeId H vList cnList
  nodeOf := scanNodeOf H vList cnList
  nodeId_lt := by
    intro x hx
    rw [scanNetwork_nodes]
    cases x with
    | edge e => exact Nat.lt_of_lt_of_le hx (by omega)
    | sink => simp [scanNodeId]; omega
    | vertex v =>
      have hmem : v ∈ vList := (hv.2.2 v).mpr hx
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp [scanNodeId]; omega
    | color v j =>
      have hmem : (v, j) ∈ cnList := (hcn.2.2 v j).mpr hx
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp [scanNodeId]; omega
  nodeOf_nodeId := by
    intro x hx
    cases x with
    | edge e =>
      have he : e < H.m := hx
      simp [scanNodeId, scanNodeOf, he]
    | sink => simp [scanNodeId, scanNodeOf]
    | vertex v =>
      have hmem : v ∈ vList := (hv.2.2 v).mpr hx
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp only [scanNodeId, scanNodeOf]
      have h1 : ¬ (H.m + 1 + vList.idxOf v < H.m) := by omega
      have h2 : ¬ (H.m + 1 + vList.idxOf v = H.m) := by omega
      have h3 : H.m + 1 + vList.idxOf v < H.m + 1 + vList.length := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [getD_idxOf_of_mem hmem]
    | color v j =>
      have hmem : (v, j) ∈ cnList := (hcn.2.2 v j).mpr hx
      simp only [scanNodeId, scanNodeOf]
      have h1 : ¬ (H.m + 1 + vList.length + cnList.idxOf (v, j) < H.m) := by omega
      have h2 : ¬ (H.m + 1 + vList.length + cnList.idxOf (v, j) = H.m) := by omega
      have h3 : ¬ (H.m + 1 + vList.length + cnList.idxOf (v, j) < H.m + 1 + vList.length) := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [getD_idxOf_of_mem hmem]
  nodeOf_active := by
    intro u hu
    rw [scanNetwork_nodes] at hu
    unfold scanNodeOf
    split_ifs with h1 h2 h3
    · exact h1
    · trivial
    · have hi : u - (H.m + 1) < vList.length := by omega
      have hmem : vList.getD (u - (H.m + 1)) 0 ∈ vList := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact (hv.2.2 _).mp hmem
    · have hi : u - (H.m + 1 + vList.length) < cnList.length := by omega
      have hmem : cnList.getD (u - (H.m + 1 + vList.length)) (0, 0) ∈ cnList := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact (hcn.2.2 _ _).mp hmem
  nodeId_nodeOf := by
    intro u hu
    rw [scanNetwork_nodes] at hu
    unfold scanNodeOf
    split_ifs with h1 h2 h3
    · rfl
    · exact h2.symm
    · have hi : u - (H.m + 1) < vList.length := by omega
      simp only [scanNodeId, idxOf_getD_of_nodup hv.1 hi]
      omega
    · have hi : u - (H.m + 1 + vList.length) < cnList.length := by omega
      simp only [scanNodeId, Prod.mk.eta, idxOf_getD_of_nodup hcn.1 hi]
      omega
  supply_eq := by
    intro u hu
    have hu' : u < H.m + 1 + vList.length + cnList.length := by
      rwa [← scanNetwork_nodes H k r c vList cnList]
    simp only [scanNetwork]
    unfold scanNodeOf
    split_ifs with h1 h2 h3
    · simp only [Node.supply]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
    · subst h2
      simp only [Node.supply]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · simp only [Node.supply]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · simp only [Node.supply]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  arcId := scanArcId H vList cnList
  arcOf := scanArcOf H r vList cnList
  arcId_lt := by
    intro a ha
    rw [scanNetwork_arcs_length]
    cases a with
    | oldFst e => have := ha.1; simp only [scanArcId]; omega
    | oldSnd e => have := ha.1; simp only [scanArcId]; omega
    | newAccept e => have := ha.1; simp only [scanArcId]; omega
    | newReject e => have := ha.1; simp only [scanArcId]; omega
    | colorFree v j =>
      have hlt := List.idxOf_lt_length_of_mem ((hcn.2.2 v j).mpr ha)
      simp [scanArcId]; omega
    | colorPaid v j =>
      have hlt := List.idxOf_lt_length_of_mem ((hcn.2.2 v j).mpr ha)
      simp [scanArcId]; omega
    | vertexSink v =>
      have hlt := List.idxOf_lt_length_of_mem ((hv.2.2 v).mpr ha)
      simp [scanArcId]; omega
  arcOf_arcId := by
    intro a ha
    cases a with
    | oldFst e =>
      simp only [scanArcId, scanArcOf]
      have h1 : 2 * e < 2 * H.m := by have := ha.1; omega
      have h2 : 2 * e / 2 = e := by omega
      have h3 : 2 * e % 2 = 0 := by omega
      simp [h1, h2, h3, ha.2]
    | oldSnd e =>
      simp only [scanArcId, scanArcOf]
      have h1 : 2 * e + 1 < 2 * H.m := by have := ha.1; omega
      have h2 : (2 * e + 1) / 2 = e := by omega
      have h3 : (2 * e + 1) % 2 = 1 := by omega
      simp [h1, h2, h3, ha.2]
    | newAccept e =>
      simp only [scanArcId, scanArcOf]
      have h1 : 2 * e < 2 * H.m := by have := ha.1; omega
      have h2 : 2 * e / 2 = e := by omega
      have h3 : 2 * e % 2 = 0 := by omega
      simp [h1, h2, h3, ha.2]
    | newReject e =>
      simp only [scanArcId, scanArcOf]
      have h1 : 2 * e + 1 < 2 * H.m := by have := ha.1; omega
      have h2 : (2 * e + 1) / 2 = e := by omega
      have h3 : (2 * e + 1) % 2 = 1 := by omega
      simp [h1, h2, h3, ha.2]
    | colorFree v j =>
      have hmem := (hcn.2.2 v j).mpr ha
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp only [scanArcId, scanArcOf]
      have h1 : ¬ (2 * H.m + 2 * cnList.idxOf (v, j) < 2 * H.m) := by omega
      have h2 : 2 * H.m + 2 * cnList.idxOf (v, j) < 2 * H.m + 2 * cnList.length := by omega
      have h3 : (2 * H.m + 2 * cnList.idxOf (v, j) - 2 * H.m) / 2 = cnList.idxOf (v, j) := by omega
      have h4 : (2 * H.m + 2 * cnList.idxOf (v, j) - 2 * H.m) % 2 = 0 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [getD_idxOf_of_mem hmem]
    | colorPaid v j =>
      have hmem := (hcn.2.2 v j).mpr ha
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp only [scanArcId, scanArcOf]
      have h1 : ¬ (2 * H.m + 2 * cnList.idxOf (v, j) + 1 < 2 * H.m) := by omega
      have h2 : 2 * H.m + 2 * cnList.idxOf (v, j) + 1 < 2 * H.m + 2 * cnList.length := by omega
      have h3 : (2 * H.m + 2 * cnList.idxOf (v, j) + 1 - 2 * H.m) / 2 = cnList.idxOf (v, j) := by omega
      have h4 : (2 * H.m + 2 * cnList.idxOf (v, j) + 1 - 2 * H.m) % 2 = 1 := by omega
      simp only [h1, h2, h3, h4, one_ne_zero, ↓reduceIte]
      rw [getD_idxOf_of_mem hmem]
    | vertexSink v =>
      have hmem := (hv.2.2 v).mpr ha
      simp only [scanArcId, scanArcOf]
      have h1 : ¬ (2 * H.m + 2 * cnList.length + vList.idxOf v < 2 * H.m) := by omega
      have h2 : ¬ (2 * H.m + 2 * cnList.length + vList.idxOf v < 2 * H.m + 2 * cnList.length) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [getD_idxOf_of_mem hmem]
  arcOf_active := by
    intro i hi
    rw [scanNetwork_arcs_length] at hi
    unfold scanArcOf
    by_cases h1 : i < 2 * H.m
    · simp only [h1, ↓reduceIte]
      by_cases h2 : H.IsMeeting {r} (i / 2)
      · simp only [h2, not_true_eq_false, ↓reduceIte]
        by_cases h3 : i % 2 = 0 <;> simp only [h3, ↓reduceIte] <;> exact ⟨by omega, h2⟩
      · simp only [h2, not_false_eq_true, ↓reduceIte]
        by_cases h3 : i % 2 = 0 <;> simp only [h3, ↓reduceIte] <;> exact ⟨by omega, h2⟩
    · simp only [h1, ↓reduceIte]
      by_cases h4 : i < 2 * H.m + 2 * cnList.length
      · simp only [h4, ↓reduceIte]
        have hci : (i - 2 * H.m) / 2 < cnList.length := by omega
        have hmem : cnList.getD ((i - 2 * H.m) / 2) (0, 0) ∈ cnList := by
          rw [List.getD_eq_getElem _ _ hci]; exact List.getElem_mem hci
        by_cases h5 : (i - 2 * H.m) % 2 = 0 <;> simp only [h5, ↓reduceIte] <;>
          exact (hcn.2.2 _ _).mp hmem
      · simp only [h4, ↓reduceIte]
        have hvi : i - (2 * H.m + 2 * cnList.length) < vList.length := by omega
        have hmem : vList.getD (i - (2 * H.m + 2 * cnList.length)) 0 ∈ vList := by
          rw [List.getD_eq_getElem _ _ hvi]; exact List.getElem_mem hvi
        exact (hv.2.2 _).mp hmem
  arcId_arcOf := by
    intro i hi
    rw [scanNetwork_arcs_length] at hi
    unfold scanArcOf
    by_cases h1 : i < 2 * H.m
    · simp only [h1, ↓reduceIte]
      by_cases h2 : H.IsMeeting {r} (i / 2)
      · simp only [h2, not_true_eq_false, ↓reduceIte]
        by_cases h3 : i % 2 = 0 <;> simp only [h3, ↓reduceIte, scanArcId] <;> omega
      · simp only [h2, not_false_eq_true, ↓reduceIte]
        by_cases h3 : i % 2 = 0 <;> simp only [h3, ↓reduceIte, scanArcId] <;> omega
    · simp only [h1, ↓reduceIte]
      by_cases h4 : i < 2 * H.m + 2 * cnList.length
      · simp only [h4, ↓reduceIte]
        have hci : (i - 2 * H.m) / 2 < cnList.length := by omega
        by_cases h5 : (i - 2 * H.m) % 2 = 0 <;>
          simp only [h5, ↓reduceIte, scanArcId, Prod.mk.eta, idxOf_getD_of_nodup hcn.1 hci] <;>
          omega
      · simp only [h4, ↓reduceIte]
        have hvi : i - (2 * H.m + 2 * cnList.length) < vList.length := by omega
        simp only [scanArcId, idxOf_getD_of_nodup hv.1 hvi]; omega
  arc_eq := by
    intro i hi
    simp [scanNetwork]

/-! ### Network size, validity and word-size bounds for `scanNetwork` -/

theorem scanNetwork_arcs_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList) :
    (scanNetwork H k r c vList cnList).arcs.length ≤ 8 * H.m := by
  rw [scanNetwork_arcs_length]
  have := hv.2.1; have := hcn.2.1; omega

theorem scanNetwork_nodes_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList) :
    (scanNetwork H k r c vList cnList).nodes ≤ 5 * H.m + 1 := by
  rw [scanNetwork_nodes]
  have := hv.2.1; have := hcn.2.1; omega

theorem scanNetwork_isFlowNetwork {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hm : 1 ≤ H.m) {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList) :
    (scanNetwork H k r c vList cnList).IsFlowNetwork := by
  set S := mkStarNetwork (k := k) hv hcn
  have hSnet : S.net = scanNetwork H k r c vList cnList := rfl
  rw [← hSnet]
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [S.arc_eq i hi]
    have hact := S.arcOf_active i hi
    have htail : (S.arcOf i).tailNode.Active H r c := by
      cases h : S.arcOf i <;> rw [h] at hact <;> simp only [TableArc.tailNode, Node.Active]
      · exact hact.1
      · exact hact.1
      · exact hact.1
      · exact hact.1
      · exact hact
      · exact hact
      · exact hact
    have hhead : ((S.arcOf i).headNode H r c).Active H r c := by
      cases h : S.arcOf i with
      | oldFst e =>
        rw [h] at hact
        exact ⟨e, hact.1, hact.2, rfl, (isMeeting_singleton_iff_of_lt hact.1).mpr (Or.inl rfl)⟩
      | oldSnd e =>
        rw [h] at hact
        exact ⟨e, hact.1, hact.2, rfl, (isMeeting_singleton_iff_of_lt hact.1).mpr (Or.inr rfl)⟩
      | newAccept e =>
        rw [h] at hact
        have ⟨_, hne, hm'⟩ := newEdgeOther_lt_and_ne hV hact.1 hact.2
        exact ⟨hne, e, hact.1, hm'⟩
      | newReject e => trivial
      | colorFree v j =>
        rw [h] at hact
        obtain ⟨e, he, hnm, _, hmv⟩ := hact
        refine ⟨?_, e, he, hmv⟩
        intro hvr; subst hvr; exact hnm hmv
      | colorPaid v j =>
        rw [h] at hact
        obtain ⟨e, he, hnm, _, hmv⟩ := hact
        refine ⟨?_, e, he, hmv⟩
        intro hvr; subst hvr; exact hnm hmv
      | vertexSink v => trivial
    exact ⟨S.nodeId_lt _ htail, S.nodeId_lt _ hhead⟩
  · intro u hu
    have hact := S.nodeOf_active u hu
    cases h : S.nodeOf u with
    | edge e =>
      rw [h] at hact
      by_cases hmr : H.IsMeeting {r} e
      · have ha : TableArc.Active H r c (.newReject e) := ⟨hact, hmr⟩
        refine ⟨S.net.arcs[S.arcId (.newReject e)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
        rw [S.arc_eq, S.arcOf_arcId _ ha]
        simp only [TableArc.toArc, TableArc.tailNode, ← h, S.nodeId_nodeOf u hu]
      · have ha : TableArc.Active H r c (.oldFst e) := ⟨hact, hmr⟩
        refine ⟨S.net.arcs[S.arcId (.oldFst e)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
        rw [S.arc_eq, S.arcOf_arcId _ ha]
        simp only [TableArc.toArc, TableArc.tailNode, ← h, S.nodeId_nodeOf u hu]
    | sink =>
      have hne := edgeFst_ne_edgeSnd hV hm
      have hex : ∃ v, v ≠ r ∧ HasIncidentEdge H v := by
        by_cases hu0 : edgeFst H 0 = r
        · exact ⟨edgeSnd H 0, by omega, 0, hm, (isMeeting_singleton_iff_of_lt hm).mpr (Or.inr rfl)⟩
        · exact ⟨edgeFst H 0, hu0, 0, hm, (isMeeting_singleton_iff_of_lt hm).mpr (Or.inl rfl)⟩
      obtain ⟨v, hv'⟩ := hex
      have ha : TableArc.Active H r c (.vertexSink v) := hv'
      refine ⟨S.net.arcs[S.arcId (.vertexSink v)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inr ?_⟩
      rw [S.arc_eq, S.arcOf_arcId _ ha]
      simp only [TableArc.toArc, TableArc.headNode, ← h, S.nodeId_nodeOf u hu]
    | vertex v =>
      rw [h] at hact
      have ha : TableArc.Active H r c (.vertexSink v) := hact
      refine ⟨S.net.arcs[S.arcId (.vertexSink v)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
      rw [S.arc_eq, S.arcOf_arcId _ ha]
      simp only [TableArc.toArc, TableArc.tailNode, ← h, S.nodeId_nodeOf u hu]
    | color v j =>
      rw [h] at hact
      have ha : TableArc.Active H r c (.colorFree v j) := hact
      refine ⟨S.net.arcs[S.arcId (.colorFree v j)]'(S.arcId_lt _ ha), List.getElem_mem _, Or.inl ?_⟩
      rw [S.arc_eq, S.arcOf_arcId _ ha]
      simp only [TableArc.toArc, TableArc.tailNode, ← h, S.nodeId_nodeOf u hu]

private theorem foldr_max_le_iff {l : List ℕ} {B : ℕ} :
    l.foldr max 0 ≤ B ↔ ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => simp
  | cons a as ih => simp [Nat.max_le, ih]

theorem scanNetwork_maxAbs_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hk : k < H.m) (vList : List ℕ) (cnList : List (ℕ × ℕ)) :
    (scanNetwork H k r c vList cnList).maxAbs ≤ (H.m + 1) ^ 2 := by
  unfold Network.maxAbs
  rw [foldr_max_le_iff]
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨a, ha, rfl⟩ | ⟨s, hs, rfl⟩
  · simp only [scanNetwork, List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    cases scanArcOf H r vList cnList i with
    | oldFst _ | oldSnd _ | newAccept _ | colorFree _ _ =>
      simp [TableArc.toArc, TableArc.capacity, TableArc.cost]; nlinarith
    | newReject _ =>
      simp only [TableArc.toArc, TableArc.capacity, TableArc.cost, Nat.max_le]
      refine ⟨by nlinarith, ?_⟩
      have : (((H.m + 1 : ℕ) ^ 2 : ℕ) : ℤ) = ((H.m + 1 : ℤ) ^ 2) := by push_cast; rfl
      rw [← this, Int.natAbs_natCast]
    | colorPaid v j =>
      simp only [TableArc.toArc, TableArc.capacity, TableArc.cost, Nat.max_le, Int.natAbs_natCast]
      have hcc : colorCost H r c j v ≤ H.m + 1 := Nat.sub_le _ _
      exact ⟨by nlinarith, by nlinarith⟩
    | vertexSink _ =>
      simp only [TableArc.toArc, TableArc.capacity, TableArc.cost, Nat.max_le, Int.natAbs_zero,
        Nat.zero_le, and_true]
      nlinarith
  · simp only [scanNetwork, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · simp; nlinarith
    · simp; nlinarith
    · simp

theorem network_encode_length (N : Network) :
    N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := by
  unfold Network.encode Network.nodes Network.encodeInt
  simp only [List.length_cons, List.length_append, List.length_flatMap, List.length_nil]
  have h1 : (N.arcs.map fun _ : Arc => 0 + 1 + 1 + 1 + 1 + 1).sum = 5 * N.arcs.length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]; omega
  have h2 : (N.supply.map fun _ : ℤ => 0 + 1 + 1).sum = 2 * N.supply.length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]; omega
  rw [h1, h2]; omega

theorem scanNetwork_encode_length_le {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList) :
    (scanNetwork H k r c vList cnList).encode.length ≤ 50 * H.m + 4 := by
  rw [network_encode_length]
  have ha := scanNetwork_arcs_le (k := k) (c := c) hv hcn
  have hn := scanNetwork_nodes_le (k := k) (c := c) hv hcn
  omega

theorem network_encode_foldr_max_le {N : Network} (hfn : N.IsFlowNetwork) :
    N.encode.foldr max 0 ≤ max N.nodes (max N.arcs.length (max N.maxAbs 1)) := by
  rw [foldr_max_le_iff]
  intro x hx
  unfold Network.encode Network.encodeInt at hx
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | ⟨a, ha, hxa⟩ | ⟨s, hs, hxs⟩
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · have hnd := hfn.1 a ha
    have hma : max a.capacity a.cost.natAbs ≤ N.maxAbs := by
      have hmem : max a.capacity a.cost.natAbs ∈
          (N.arcs.map fun a => max a.capacity a.cost.natAbs) ++ N.supply.map Int.natAbs :=
        List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      exact foldr_max_le_iff.mp le_rfl _ hmem
    simp only [List.not_mem_nil, or_false] at hxa
    rcases hxa with rfl | rfl | rfl | rfl | rfl
    · exact le_trans hnd.1.le (le_max_left _ _)
    · exact le_trans hnd.2.le (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) hma)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · split_ifs
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact Nat.zero_le _
    · exact le_trans (le_trans (le_max_right _ _) hma)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have hms : s.natAbs ≤ N.maxAbs := by
      have hmem : s.natAbs ∈
          (N.arcs.map fun a => max a.capacity a.cost.natAbs) ++ N.supply.map Int.natAbs :=
        List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      exact foldr_max_le_iff.mp le_rfl _ hmem
    simp only [List.not_mem_nil, or_false] at hxs
    rcases hxs with rfl | rfl
    · split_ifs
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact Nat.zero_le _
    · exact le_trans hms
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem two_pow_wordSize_scan_le {H : Multigraph} (hV : H.IsValid) {k r c' : ℕ} {c : ℕ → ℕ}
    (hk : k < H.m) (hm : 1 ≤ H.m)
    {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList) :
    2 ^ (wordSize c' (scanNetwork H k r c vList cnList).encode + 1) + 2 ≤
      starSolverSpace c' H.m := by
  set N := scanNetwork H k r c vList cnList
  have hfn := scanNetwork_isFlowNetwork (k := k) (c := c) hV hm hv hcn
  have hlen := scanNetwork_encode_length_le (k := k) (c := c) hv hcn
  have hnod := scanNetwork_nodes_le (k := k) (c := c) hv hcn
  have harc := scanNetwork_arcs_le (k := k) (c := c) hv hcn
  have hmax := scanNetwork_maxAbs_le (r := r) (c := c) hk vList cnList
  have hfold := network_encode_foldr_max_le hfn
  have hfold_le : N.encode.foldr max 0 ≤ (H.m + 1) ^ 2 + 8 * H.m := by
    have : max N.nodes (max N.arcs.length (max N.maxAbs 1)) ≤ (H.m + 1) ^ 2 + 8 * H.m := by
      refine max_le (by nlinarith) (max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith)))
    exact le_trans hfold this
  set X := N.encode.length + N.encode.foldr max 0 + 2
  have hX_pos : X ≠ 0 := by omega
  have hX_le : X ≤ (H.m + 30) ^ 2 := by dsimp only [X]; nlinarith
  have hpow1 : 2 ^ (Nat.log 2 X + 1) ≤ 2 * (H.m + 30) ^ 2 := by
    rw [Nat.pow_succ, mul_comm]
    have hlog := Nat.pow_log_le_self 2 hX_pos
    omega
  have hpow_ws : 2 ^ wordSize c' N.encode ≤ (2 * (H.m + 30) ^ 2) ^ c' := by
    unfold wordSize
    rw [mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left hpow1 c'
  unfold starSolverSpace
  rw [Nat.pow_succ, mul_comm]
  omega

end Arboricity.Star
