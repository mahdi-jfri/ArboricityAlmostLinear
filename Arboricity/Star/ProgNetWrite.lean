module

public import Arboricity.Star.ProgNetVNodes
public import WordRAM.Syntax

/-!
# Star insertion, Step 3b: Writing `scanNetwork.encode` into memory

This file implements the four single-loop procedures that write the encoded Table 1 flow network
`(scanNetwork H k r c vList cnList).encode` into consecutive free cells (Section 3.5), each in `O(m
+ 1)` time:

* `starWriteEdgeArcs`: writes the `10 * m` words encoding the `2 * m` edge arcs.
* `starWriteColorArcs`: writes the `10 * numCN` words encoding the `2 * numCN` color-node arcs.
* `starWriteVertArcs`: writes the `5 * numV` words encoding the `numV` vertex-node arcs.
* `starWriteSupplies`: writes the `2 * (m + 1 + numV + numCN)` supply words (the caller writes the
  2-word header `[numNodes, numArcs]`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Encoding helpers and `Assn.free` splitting lemmas -/

/-- Encode a single `Arc` into its 5 words `[tail, head, cap, sign, absCost]`. -/
def encodeArc (a : Arc) : List ℕ :=
  a.tail :: a.head :: a.capacity :: Network.encodeInt a.cost

/-- Encode a list of arcs. -/
def encodeArcs (arcs : List Arc) : List ℕ :=
  arcs.flatMap encodeArc

theorem network_encode_eq (N : Network) :
    N.encode = [N.nodes, N.arcs.length] ++ encodeArcs N.arcs ++ N.supply.flatMap Network.encodeInt := by
  unfold Network.encode encodeArcs encodeArc; rfl

theorem encodeArcs_append (l₁ l₂ : List Arc) :
    encodeArcs (l₁ ++ l₂) = encodeArcs l₁ ++ encodeArcs l₂ :=
  List.flatMap_append

theorem length_encodeArc (a : Arc) : (encodeArc a).length = 5 := rfl

theorem length_encodeArcs (arcs : List Arc) : (encodeArcs arcs).length = 5 * arcs.length := by
  induction arcs with
  | nil => simp [encodeArcs]
  | cons a as ih =>
    simp only [encodeArcs, List.flatMap_cons, List.length_append, List.length_cons]
    change (encodeArc a).length + (encodeArcs as).length = 5 * (as.length + 1)
    rw [length_encodeArc, ih]; omega

theorem free_two_split (a r : ℕ) :
    Assn.free a (2 + r) = (a ↦ 0) * (a + 1 ↦ 0) * Assn.free (a + 2) r := by
  have h1 := Assn.free_succ a (1 + r)
  have h2 := Assn.free_succ (a + 1) r
  rw [show 2 + r = (1 + r) + 1 by omega, h1, show 1 + r = r + 1 by omega, h2,
    show a + 1 + 1 = a + 2 by omega, mul_assoc]

theorem free_five_split (a r : ℕ) :
    Assn.free a (5 + r) =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) *
      Assn.free (a + 5) r := by
  rw [show 5 + r = (4 + r) + 1 by omega, Assn.free_succ,
      show 4 + r = (3 + r) + 1 by omega, Assn.free_succ,
      show 3 + r = (2 + r) + 1 by omega, Assn.free_succ,
      show 2 + r = (1 + r) + 1 by omega, Assn.free_succ,
      show 1 + r = r + 1 by omega, Assn.free_succ]
  simp only [show a + 1 + 1 = a + 2 by omega, show a + 2 + 1 = a + 3 by omega,
    show a + 3 + 1 = a + 4 by omega, show a + 4 + 1 = a + 5 by omega, mul_assoc]

theorem free_ten_split (a r : ℕ) :
    Assn.free a (10 + r) =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) *
      (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) * (a + 8 ↦ 0) * (a + 9 ↦ 0) *
      Assn.free (a + 10) r := by
  rw [show 10 + r = 5 + (5 + r) by omega, free_five_split a (5 + r), free_five_split (a + 5) r]
  simp only [show a + 5 + 1 = a + 6 by omega, show a + 5 + 2 = a + 7 by omega,
    show a + 5 + 3 = a + 8 by omega, show a + 5 + 4 = a + 9 by omega,
    show a + 5 + 5 = a + 10 by omega, mul_assoc]

theorem list_append_two (a : ℕ) (l : List ℕ) (x₀ x₁ : ℕ) :
    Assn.list a l * ((a + l.length ↦ x₀) * (a + l.length + 1 ↦ x₁)) =
      Assn.list a (l ++ [x₀, x₁]) := by
  rw [Assn.list_append]
  simp [Assn.list]

theorem list_append_five (a : ℕ) (l : List ℕ) (x₀ x₁ x₂ x₃ x₄ : ℕ) :
    Assn.list a l *
      ((a + l.length ↦ x₀) * (a + l.length + 1 ↦ x₁) * (a + l.length + 2 ↦ x₂) *
       (a + l.length + 3 ↦ x₃) * (a + l.length + 4 ↦ x₄)) =
      Assn.list a (l ++ [x₀, x₁, x₂, x₃, x₄]) := by
  rw [Assn.list_append]
  simp only [Assn.list, mul_one, show a + l.length + 1 + 1 = a + l.length + 2 by omega,
    show a + l.length + 2 + 1 = a + l.length + 3 by omega,
    show a + l.length + 3 + 1 = a + l.length + 4 by omega, mul_assoc]

theorem list_append_ten (a : ℕ) (l : List ℕ) (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : ℕ) :
    Assn.list a l *
      ((a + l.length ↦ x₀) * (a + l.length + 1 ↦ x₁) * (a + l.length + 2 ↦ x₂) *
       (a + l.length + 3 ↦ x₃) * (a + l.length + 4 ↦ x₄) * (a + l.length + 5 ↦ x₅) *
       (a + l.length + 6 ↦ x₆) * (a + l.length + 7 ↦ x₇) * (a + l.length + 8 ↦ x₈) *
       (a + l.length + 9 ↦ x₉)) =
      Assn.list a (l ++ [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉]) := by
  rw [Assn.list_append]
  simp only [Assn.list, mul_one,
    show a + l.length + 1 + 1 = a + l.length + 2 by omega,
    show a + l.length + 2 + 1 = a + l.length + 3 by omega,
    show a + l.length + 3 + 1 = a + l.length + 4 by omega,
    show a + l.length + 4 + 1 = a + l.length + 5 by omega,
    show a + l.length + 5 + 1 = a + l.length + 6 by omega,
    show a + l.length + 6 + 1 = a + l.length + 7 by omega,
    show a + l.length + 7 + 1 = a + l.length + 8 by omega,
    show a + l.length + 8 + 1 = a + l.length + 9 by omega, mul_assoc]

/-! ### Splitting `scanNetwork.arcs` into edge, color, and vertex arc slices -/

/-- The first `2 * i` arcs of `scanNetwork` (for `i ≤ H.m`). -/
noncomputable def scanEdgeArcsPrefix (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) (i : ℕ) : List Arc :=
  (List.range (2 * i)).map fun idx =>
    (scanArcOf H r vList cnList idx).toArc H k r c (scanNodeId H vList cnList)

/-- The `2 * i` color-node arcs of `scanNetwork` (for `i ≤ cnList.length`). -/
noncomputable def scanColorArcsPrefix (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) (i : ℕ) : List Arc :=
  (List.range (2 * i)).map fun idx =>
    (scanArcOf H r vList cnList (2 * H.m + idx)).toArc H k r c (scanNodeId H vList cnList)

/-- The `i` vertex-node arcs of `scanNetwork` (for `i ≤ vList.length`). -/
noncomputable def scanVertArcsPrefix (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) (i : ℕ) : List Arc :=
  (List.range i).map fun idx =>
    (scanArcOf H r vList cnList (2 * H.m + 2 * cnList.length + idx)).toArc H k r c
      (scanNodeId H vList cnList)

theorem scanNetwork_arcs_split (H : Multigraph) (k r : ℕ) (c : ℕ → ℕ)
    (vList : List ℕ) (cnList : List (ℕ × ℕ)) :
    (scanNetwork H k r c vList cnList).arcs =
      scanEdgeArcsPrefix H k r c vList cnList H.m ++
      scanColorArcsPrefix H k r c vList cnList cnList.length ++
      scanVertArcsPrefix H k r c vList cnList vList.length := by
  unfold scanNetwork scanEdgeArcsPrefix scanColorArcsPrefix scanVertArcsPrefix
  dsimp only
  rw [List.range_add, List.map_append, List.range_add, List.map_append]
  simp [List.map_map, Function.comp_def]

/-! ### Step 3b-1: Writing the `2 * m` edge arcs (`starWriteEdgeArcs`) -/

/-- Write the `10 * m` words encoding the `2 * m` edge arcs starting at `outA`. -/
wram_def starWriteEdgeArcs (eAddr, cAddr, ec1, ec2, vNode, outA, m, r, numV) {
  rejCost := (m + 1) * (m + 1)
  cnBase := m + 1 + numV
  for e in 0 .. m {
    base := outA + 10 * e
    col := mem[cAddr + e]
    if (0 < col) {
      c1 := cnBase + mem[ec1 + e]
      c2 := cnBase + mem[ec2 + e]
      mem[base] := e
      mem[base + 1] := c1
      mem[base + 2] := 1
      mem[base + 3] := 0
      mem[base + 4] := 0
      mem[base + 5] := e
      mem[base + 6] := c2
      mem[base + 7] := 1
      mem[base + 8] := 0
      mem[base + 9] := 0
      skip
    } else {
      u := mem[eAddr + 2 * e]
      v := mem[eAddr + 2 * e + 1]
      if (u == r) {
        w := v
        vw := m + 1 + (mem[vNode + w] - 1)
        mem[base] := e
        mem[base + 1] := vw
        mem[base + 2] := 1
        mem[base + 3] := 0
        mem[base + 4] := 0
        mem[base + 5] := e
        mem[base + 6] := m
        mem[base + 7] := 1
        mem[base + 8] := 0
        mem[base + 9] := rejCost
        skip
      } else {
        w := u
        vw := m + 1 + (mem[vNode + w] - 1)
        mem[base] := e
        mem[base + 1] := vw
        mem[base + 2] := 1
        mem[base + 3] := 0
        mem[base + 4] := 0
        mem[base + 5] := e
        mem[base + 6] := m
        mem[base + 7] := 1
        mem[base + 8] := 0
        mem[base + 9] := rejCost
        skip
      }
    }
  }
  return 0
}

/-- Named value for `starWriteEdgeArcs`. -/
structure WriteEdgeArcsVal where
  H : Multigraph
  k : ℕ
  r : ℕ
  c : ℕ → ℕ
  vList : List ℕ
  cnList : List (ℕ × ℕ)
  ec1 : List ℕ
  ec2 : List ℕ
  vNode : List ℕ

/-- Specification of `starWriteEdgeArcs`. -/
def starWriteEdgeArcsSpec (w : ℕ) : Spec WriteEdgeArcsVal where
  pre v args := ⨆ (eA : ℕ) (cA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (vnA : ℕ) (outA : ℕ),
    ⌜args = [eA, cA, ec1A, ec2A, vnA, outA, v.H.m, v.r, v.vList.length] ∧
      v.H.IsValid ∧ v.H.IsColoringOff v.k v.c {v.r} ∧
      IsActiveVerts v.H v.r v.vList ∧ IsActiveColors v.H v.r v.c v.cnList ∧
      VNodeMap v.H.n v.vList v.vNode ∧
      v.ec1.length = v.H.m ∧ v.ec2.length = v.H.m ∧
      (∀ e < v.H.m, v.c e ≠ 0 →
        v.ec1.getD e 0 = v.cnList.idxOf (edgeFst v.H e, v.c e) ∧
        v.ec2.getD e 0 = v.cnList.idxOf (edgeSnd v.H e, v.c e)) ∧
      outA + 10 * v.H.m ≤ 2 ^ w ∧
      (v.H.m + 1) ^ 2 < 2 ^ w ∧
      5 * v.H.m + 10 < 2 ^ w⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list cA ((List.range v.H.m).map v.c) *
    Assn.list ec1A v.ec1 *
    Assn.list ec2A v.ec2 *
    Assn.list vnA v.vNode *
    Assn.free outA (10 * v.H.m)
  post v args _ := ⨆ (eA : ℕ) (cA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (vnA : ℕ) (outA : ℕ),
    ⌜args = [eA, cA, ec1A, ec2A, vnA, outA, v.H.m, v.r, v.vList.length]⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list cA ((List.range v.H.m).map v.c) *
    Assn.list ec1A v.ec1 *
    Assn.list ec2A v.ec2 *
    Assn.list vnA v.vNode *
    Assn.list outA (encodeArcs (scanEdgeArcsPrefix v.H v.k v.r v.c v.vList v.cnList v.H.m))

private theorem encode_scanEdgeArcsPrefix_succ_old {H : Multigraph} {k r e : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)} (he : e < H.m) (hnm : ¬ H.IsMeeting {r} e) :
    encodeArcs (scanEdgeArcsPrefix H k r c vList cnList (e + 1)) =
      encodeArcs (scanEdgeArcsPrefix H k r c vList cnList e) ++
        [e, H.m + 1 + vList.length + cnList.idxOf (edgeFst H e, c e), 1, 0, 0,
         e, H.m + 1 + vList.length + cnList.idxOf (edgeSnd H e, c e), 1, 0, 0] := by
  unfold scanEdgeArcsPrefix
  rw [show 2 * (e + 1) = (2 * e + 1) + 1 by omega, List.range_succ, List.range_succ,
    List.map_append, List.map_append, List.map_singleton, List.map_singleton,
    encodeArcs_append, encodeArcs_append, List.append_assoc]
  congr 1
  simp only [encodeArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeArc,
    scanArcOf, show 2 * e < 2 * H.m by omega, show 2 * e + 1 < 2 * H.m by omega,
    show 2 * e / 2 = e by omega, show (2 * e + 1) / 2 = e by omega,
    show 2 * e % 2 = 0 by omega, show (2 * e + 1) % 2 = 1 by omega,
    hnm, not_false_eq_true, ↓reduceIte, one_ne_zero,
    TableArc.toArc, TableArc.tailNode, TableArc.headNode, TableArc.capacity, TableArc.cost,
    scanNodeId, Network.encodeInt]
  rfl

private theorem encode_scanEdgeArcsPrefix_succ_new {H : Multigraph} {k r e : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)} (he : e < H.m) (hm : H.IsMeeting {r} e) :
    encodeArcs (scanEdgeArcsPrefix H k r c vList cnList (e + 1)) =
      encodeArcs (scanEdgeArcsPrefix H k r c vList cnList e) ++
        [e, H.m + 1 + vList.idxOf (newEdgeOther H r e), 1, 0, 0,
         e, H.m, 1, 0, (H.m + 1) * (H.m + 1)] := by
  unfold scanEdgeArcsPrefix
  rw [show 2 * (e + 1) = (2 * e + 1) + 1 by omega, List.range_succ, List.range_succ,
    List.map_append, List.map_append, List.map_singleton, List.map_singleton,
    encodeArcs_append, encodeArcs_append, List.append_assoc]
  congr 1
  have hneg : ¬ (((H.m + 1 : ℤ) ^ 2) < 0) := not_lt.mpr (sq_nonneg _)
  have habs : ((H.m + 1 : ℤ) ^ 2).natAbs = (H.m + 1) * (H.m + 1) := by
    have : ((H.m + 1 : ℤ) ^ 2) = (((H.m + 1) * (H.m + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  simp only [encodeArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeArc,
    scanArcOf, show 2 * e < 2 * H.m by omega, show 2 * e + 1 < 2 * H.m by omega,
    show 2 * e / 2 = e by omega, show (2 * e + 1) / 2 = e by omega,
    show 2 * e % 2 = 0 by omega, show (2 * e + 1) % 2 = 1 by omega,
    hm, not_true_eq_false, ↓reduceIte, one_ne_zero,
    TableArc.toArc, TableArc.tailNode, TableArc.headNode, TableArc.capacity, TableArc.cost,
    scanNodeId, Network.encodeInt, hneg, habs]
  rfl

/-- Explicit cost proof for `starWriteEdgeArcs`: `130 * m + 40`. -/
theorem starWriteEdgeArcs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starWriteEdgeArcs) :
    Meets w p f ((starWriteEdgeArcsSpec w).withCost fun v _ => 130 * v.H.m + 40) := by
  sep_enter val with hV hcol hvAct hcnAct hvmap hec1l hec2l hecSpec houtFit hsq hm5
  have hec_len : (edgeCells val.H.edges).length = 2 * val.H.m := length_edgeCells_multigraph val.H
  have hclen : ((List.range val.H.m).map val.c).length = val.H.m := by simp
  have hvnlen : val.vNode.length = val.H.n := hvmap.1
  have hv_le : val.vList.length ≤ 2 * val.H.m := hvAct.2.1
  have hcn_le : val.cnList.length ≤ 2 * val.H.m := hcnAct.2.1
  have hrej_w : (val.H.m + 1) * (val.H.m + 1) < 2 ^ w := by nlinarith
  have hcnB_w : val.H.m + 1 + val.vList.length < 2 ^ w := by omega
  sep_step
  sep_step
  have hfree0 : Assn.free outA (10 * val.H.m) =
      Assn.list outA (encodeArcs (scanEdgeArcsPrefix val.H val.k val.r val.c val.vList val.cnList 0)) *
      Assn.free (outA + 10 * 0) (10 * (val.H.m - 0)) := by
    simp [scanEdgeArcsPrefix, encodeArcs]
  sep_apply hfree0
  sep_for (fun e (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[eA, cA, ec1A, ec2A, vnA, outA, val.H.m, val.r, val.vList.length,
          (val.H.m + 1) * (val.H.m + 1), val.H.m + 1 + val.vList.length, e,
          tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2.1,
          tmp.2.2.2.2.2.2.1, tmp.2.2.2.2.2.2.2],
        e ≤ val.H.m,
        120 * (val.H.m - e) + 10,
        [Assn.list eA (edgeCells val.H.edges), Assn.list cA ((List.range val.H.m).map val.c),
         Assn.list ec1A val.ec1, Assn.list ec2A val.ec2, Assn.list vnA val.vNode,
         Assn.list outA (encodeArcs (scanEdgeArcsPrefix val.H val.k val.r val.c val.vList val.cnList e)),
         Assn.free (outA + 10 * e) (10 * (val.H.m - e))]⟩) with ⟨base, col, c1, c2, u, v, wv, vw⟩
  · have hpref_len : (encodeArcs (scanEdgeArcsPrefix val.H val.k val.r val.c val.vList val.cnList e)).length =
        10 * e := by
      rw [length_encodeArcs]; simp [scanEdgeArcsPrefix]; omega
    have hsplit_free : Assn.free (outA + 10 * e) (10 * (val.H.m - e)) =
        (outA + 10 * e ↦ 0) * (outA + 10 * e + 1 ↦ 0) * (outA + 10 * e + 2 ↦ 0) *
        (outA + 10 * e + 3 ↦ 0) * (outA + 10 * e + 4 ↦ 0) * (outA + 10 * e + 5 ↦ 0) *
        (outA + 10 * e + 6 ↦ 0) * (outA + 10 * e + 7 ↦ 0) * (outA + 10 * e + 8 ↦ 0) *
        (outA + 10 * e + 9 ↦ 0) * Assn.free (outA + 10 * (e + 1)) (10 * (val.H.m - (e + 1))) := by
      rw [show 10 * (val.H.m - e) = 10 + 10 * (val.H.m - (e + 1)) by omega, free_ten_split,
        show outA + 10 * e + 10 = outA + 10 * (e + 1) by omega]
    sep_apply hsplit_free
    have h10e_w : outA + 10 * e + 9 < 2 ^ w := by omega
    sep_step
    subst hbase_1
    sep_step
    have hc_get : ((List.range val.H.m).map val.c)[e]'(by simp; omega) = val.c e := by simp
    rw [hc_get] at hcol_1
    subst hcol_1
    sep_step
    · -- Old edge (val.c e > 0)
      have hce_ne : val.c e ≠ 0 := by omega
      have hnm : ¬ val.H.IsMeeting {val.r} e := (hcol.2 e hhi).mp hce_ne
      obtain ⟨hec1_eq, hec2_eq⟩ := hecSpec e hhi hce_ne
      have hec1_get : val.ec1[e]'(by omega) = val.cnList.idxOf (edgeFst val.H e, val.c e) := by
        rw [← List.getD_eq_getElem _ _ (by omega)]; exact hec1_eq
      have hec2_get : val.ec2[e]'(by omega) = val.cnList.idxOf (edgeSnd val.H e, val.c e) := by
        rw [← List.getD_eq_getElem _ _ (by omega)]; exact hec2_eq
      have hmem1 : (edgeFst val.H e, val.c e) ∈ val.cnList :=
        (hcnAct.2.2 _ _).mpr ⟨e, hhi, hnm, rfl, (isMeeting_singleton_iff_of_lt hhi).mpr (Or.inl rfl)⟩
      have hmem2 : (edgeSnd val.H e, val.c e) ∈ val.cnList :=
        (hcnAct.2.2 _ _).mpr ⟨e, hhi, hnm, rfl, (isMeeting_singleton_iff_of_lt hhi).mpr (Or.inr rfl)⟩
      have hidx1_lt := List.idxOf_lt_length_of_mem hmem1
      have hidx2_lt := List.idxOf_lt_length_of_mem hmem2
      have hc1_w : val.H.m + 1 + val.vList.length + val.cnList.idxOf (edgeFst val.H e, val.c e) < 2 ^ w := by omega
      have hc2_w : val.H.m + 1 + val.vList.length + val.cnList.idxOf (edgeSnd val.H e, val.c e) < 2 ^ w := by omega
      sep_step
      rw [hec1_get] at hc1_1
      subst hc1_1
      sep_step
      rw [hec2_get] at hc2_1
      subst hc2_1
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      have hjoin := list_append_ten outA
        (encodeArcs (scanEdgeArcsPrefix val.H val.k val.r val.c val.vList val.cnList e))
        e (val.H.m + 1 + val.vList.length + val.cnList.idxOf (edgeFst val.H e, val.c e)) 1 0 0
        e (val.H.m + 1 + val.vList.length + val.cnList.idxOf (edgeSnd val.H e, val.c e)) 1 0 0
      rw [hpref_len, ← encode_scanEdgeArcsPrefix_succ_old hhi hnm] at hjoin
      sep_apply hjoin
      sep_step
    · -- New edge (val.c e = 0)
      have hce_z : val.c e = 0 := by omega
      have hmr : val.H.IsMeeting {val.r} e := by
        by_contra hnm; exact ((hcol.2 e hhi).mpr hnm) hce_z
      obtain ⟨hw_lt, hw_ne, hw_meet⟩ := newEdgeOther_lt_and_ne hV hhi hmr
      have hw_mem : newEdgeOther val.H val.r e ∈ val.vList :=
        (hvAct.2.2 _).mpr ⟨hw_ne, e, hhi, hw_meet⟩
      have hw_idx_lt := List.idxOf_lt_length_of_mem hw_mem
      have hvn_get : val.vNode[newEdgeOther val.H val.r e]'(by omega) =
          val.vList.idxOf (newEdgeOther val.H val.r e) + 1 := by
        rw [← List.getD_eq_getElem _ _ (by omega), hvmap.2.2.2 _ hw_lt]; simp only [hw_mem, ↓reduceIte]
      have hvw_w : val.H.m + 1 + val.vList.idxOf (newEdgeOther val.H val.r e) < 2 ^ w := by omega
      have hu_get : (edgeCells val.H.edges)[2 * e]'(by omega) = edgeFst val.H e := edgeCells_getElem_even hhi
      have hv_get : (edgeCells val.H.edges)[2 * e + 1]'(by omega) = edgeSnd val.H e := edgeCells_getElem_odd hhi
      sep_step
      rw [hu_get] at hu_1
      subst hu_1
      sep_step
      rw [hv_get] at hv_1
      subst hv_1
      sep_step
      · -- u == r, so w = edgeSnd H e = newEdgeOther H r e
        have hw_eq : edgeSnd val.H e = newEdgeOther val.H val.r e := by
          unfold newEdgeOther; simp [hcond_1]
        sep_step
        rw [hw_eq] at hw_1
        subst hw_1
        sep_step
        rw [hvn_get, Nat.add_sub_cancel] at hvw_1
        subst hvw_1
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        have hjoin := list_append_ten outA
          (encodeArcs (scanEdgeArcsPrefix val.H val.k val.r val.c val.vList val.cnList e))
          e (val.H.m + 1 + val.vList.idxOf (newEdgeOther val.H val.r e)) 1 0 0
          e val.H.m 1 0 ((val.H.m + 1) * (val.H.m + 1))
        rw [hpref_len, ← encode_scanEdgeArcsPrefix_succ_new hhi hmr] at hjoin
        sep_apply hjoin
        sep_step
      · -- u ≠ r, so w = edgeFst H e = newEdgeOther H r e
        have hw_eq : edgeFst val.H e = newEdgeOther val.H val.r e := by
          unfold newEdgeOther; simp [hcond_1]
        sep_step
        rw [hw_eq] at hw_1
        subst hw_1
        sep_step
        rw [hvn_get, Nat.add_sub_cancel] at hvw_1
        subst hvw_1
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        have hjoin := list_append_ten outA
          (encodeArcs (scanEdgeArcsPrefix val.H val.k val.r val.c val.vList val.cnList e))
          e (val.H.m + 1 + val.vList.idxOf (newEdgeOther val.H val.r e)) 1 0 0
          e val.H.m 1 0 ((val.H.m + 1) * (val.H.m + 1))
        rw [hpref_len, ← encode_scanEdgeArcsPrefix_succ_new hhi hmr] at hjoin
        sep_apply hjoin
        sep_step
  · sep_run

/-! ### Step 3b-2: Writing the `2 * numCN` color-node arcs (`starWriteColorArcs`) -/

/-- Write the `10 * numCN` words encoding the `2 * numCN` color-node arcs starting at `outA`. -/
wram_def starWriteColorArcs (cnVert, cnCost, vNode, outA, m, numV, numCN) {
  cnBase := m + 1 + numV
  for ci in 0 .. numCN {
    base := outA + 10 * ci
    v := mem[cnVert + ci]
    cost := mem[cnCost + ci]
    cnId := cnBase + ci
    vId := m + 1 + (mem[vNode + v] - 1)
    mem[base] := cnId
    mem[base + 1] := vId
    mem[base + 2] := 1
    mem[base + 3] := 0
    mem[base + 4] := 0
    mem[base + 5] := cnId
    mem[base + 6] := vId
    mem[base + 7] := m
    mem[base + 8] := 0
    mem[base + 9] := cost
    skip
  }
  return 0
}

/-- Named value for `starWriteColorArcs`. -/
structure WriteColorArcsVal where
  H : Multigraph
  k : ℕ
  r : ℕ
  c : ℕ → ℕ
  vList : List ℕ
  cnList : List (ℕ × ℕ)
  cnVert : List ℕ
  cnCost : List ℕ
  vNode : List ℕ

/-- Specification of `starWriteColorArcs`. -/
def starWriteColorArcsSpec (w : ℕ) : Spec WriteColorArcsVal where
  pre v args := ⨆ (cnvA : ℕ) (cncA : ℕ) (vnA : ℕ) (outA : ℕ),
    ⌜args = [cnvA, cncA, vnA, outA, v.H.m, v.vList.length, v.cnList.length] ∧
      v.H.IsValid ∧
      IsActiveVerts v.H v.r v.vList ∧ IsActiveColors v.H v.r v.c v.cnList ∧
      VNodeMap v.H.n v.vList v.vNode ∧
      v.cnVert.length = 2 * v.H.m ∧ v.cnCost.length = 2 * v.H.m ∧
      (∀ ci (hci : ci < v.cnList.length),
        v.cnVert.getD ci 0 = (v.cnList[ci]'hci).1 ∧
        v.cnCost.getD ci 0 = colorCost v.H v.r v.c (v.cnList[ci]'hci).2 (v.cnList[ci]'hci).1) ∧
      outA + 10 * v.cnList.length ≤ 2 ^ w ∧
      5 * v.H.m + 10 < 2 ^ w⌝ *
    Assn.list cnvA v.cnVert *
    Assn.list cncA v.cnCost *
    Assn.list vnA v.vNode *
    Assn.free outA (10 * v.cnList.length)
  post v args _ := ⨆ (cnvA : ℕ) (cncA : ℕ) (vnA : ℕ) (outA : ℕ),
    ⌜args = [cnvA, cncA, vnA, outA, v.H.m, v.vList.length, v.cnList.length]⌝ *
    Assn.list cnvA v.cnVert *
    Assn.list cncA v.cnCost *
    Assn.list vnA v.vNode *
    Assn.list outA (encodeArcs (scanColorArcsPrefix v.H v.k v.r v.c v.vList v.cnList v.cnList.length))

private theorem encode_scanColorArcsPrefix_succ {H : Multigraph} {k r ci : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)} (hci : ci < cnList.length) :
    encodeArcs (scanColorArcsPrefix H k r c vList cnList (ci + 1)) =
      encodeArcs (scanColorArcsPrefix H k r c vList cnList ci) ++
        [H.m + 1 + vList.length + cnList.idxOf (cnList[ci]'hci),
         H.m + 1 + vList.idxOf (cnList[ci]'hci).1, 1, 0, 0,
         H.m + 1 + vList.length + cnList.idxOf (cnList[ci]'hci),
         H.m + 1 + vList.idxOf (cnList[ci]'hci).1, H.m, 0,
         colorCost H r c (cnList[ci]'hci).2 (cnList[ci]'hci).1] := by
  unfold scanColorArcsPrefix
  rw [show 2 * (ci + 1) = (2 * ci + 1) + 1 by omega, List.range_succ, List.range_succ,
    List.map_append, List.map_append, List.map_singleton, List.map_singleton,
    encodeArcs_append, encodeArcs_append, List.append_assoc]
  congr 1
  simp only [encodeArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeArc,
    scanArcOf, show ¬ (2 * H.m + 2 * ci < 2 * H.m) by omega,
    show ¬ (2 * H.m + (2 * ci + 1) < 2 * H.m) by omega,
    show 2 * H.m + 2 * ci < 2 * H.m + 2 * cnList.length by omega,
    show 2 * H.m + (2 * ci + 1) < 2 * H.m + 2 * cnList.length by omega,
    show (2 * H.m + 2 * ci - 2 * H.m) / 2 = ci by omega,
    show (2 * H.m + (2 * ci + 1) - 2 * H.m) / 2 = ci by omega,
    show (2 * H.m + 2 * ci - 2 * H.m) % 2 = 0 by omega,
    show (2 * H.m + (2 * ci + 1) - 2 * H.m) % 2 = 1 by omega,
    ↓reduceIte, one_ne_zero, List.getD_eq_getElem _ _ hci,
    TableArc.toArc, TableArc.tailNode, TableArc.headNode, TableArc.capacity, TableArc.cost,
    scanNodeId, Network.encodeInt, Prod.mk.eta, Int.natAbs_natCast,
    show ¬ ((colorCost H r c (cnList[ci]'hci).2 (cnList[ci]'hci).1 : ℤ) < 0) by omega]
  rfl

/-- Explicit cost proof for `starWriteColorArcs`: `110 * numCN + 30`. -/
theorem starWriteColorArcs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starWriteColorArcs) :
    Meets w p f ((starWriteColorArcsSpec w).withCost fun v _ => 110 * v.cnList.length + 30) := by
  sep_enter val with hV hvAct hcnAct hvmap hcnvl hcncl hcnSpec houtFit hm5
  have hvnlen : val.vNode.length = val.H.n := hvmap.1
  have hv_le : val.vList.length ≤ 2 * val.H.m := hvAct.2.1
  have hcn_le : val.cnList.length ≤ 2 * val.H.m := hcnAct.2.1
  have hcnB_w : val.H.m + 1 + val.vList.length < 2 ^ w := by omega
  sep_step
  have hfree0 : Assn.free outA (10 * val.cnList.length) =
      Assn.list outA (encodeArcs (scanColorArcsPrefix val.H val.k val.r val.c val.vList val.cnList 0)) *
      Assn.free (outA + 10 * 0) (10 * (val.cnList.length - 0)) := by
    simp [scanColorArcsPrefix, encodeArcs]
  sep_apply hfree0
  sep_for (fun ci (tmp : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[cnvA, cncA, vnA, outA, val.H.m, val.vList.length, val.cnList.length,
          val.H.m + 1 + val.vList.length, ci, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2],
        ci ≤ val.cnList.length,
        100 * (val.cnList.length - ci) + 10,
        [Assn.list cnvA val.cnVert, Assn.list cncA val.cnCost, Assn.list vnA val.vNode,
         Assn.list outA (encodeArcs (scanColorArcsPrefix val.H val.k val.r val.c val.vList val.cnList ci)),
         Assn.free (outA + 10 * ci) (10 * (val.cnList.length - ci))]⟩) with ⟨base, v, cost, cnId, vId⟩
  · have hpref_len : (encodeArcs (scanColorArcsPrefix val.H val.k val.r val.c val.vList val.cnList ci)).length =
        10 * ci := by
      rw [length_encodeArcs]; simp [scanColorArcsPrefix]; omega
    have hsplit_free : Assn.free (outA + 10 * ci) (10 * (val.cnList.length - ci)) =
        (outA + 10 * ci ↦ 0) * (outA + 10 * ci + 1 ↦ 0) * (outA + 10 * ci + 2 ↦ 0) *
        (outA + 10 * ci + 3 ↦ 0) * (outA + 10 * ci + 4 ↦ 0) * (outA + 10 * ci + 5 ↦ 0) *
        (outA + 10 * ci + 6 ↦ 0) * (outA + 10 * ci + 7 ↦ 0) * (outA + 10 * ci + 8 ↦ 0) *
        (outA + 10 * ci + 9 ↦ 0) * Assn.free (outA + 10 * (ci + 1)) (10 * (val.cnList.length - (ci + 1))) := by
      rw [show 10 * (val.cnList.length - ci) = 10 + 10 * (val.cnList.length - (ci + 1)) by omega,
        free_ten_split, show outA + 10 * ci + 10 = outA + 10 * (ci + 1) by omega]
    sep_apply hsplit_free
    obtain ⟨hcv_eq, hcc_eq⟩ := hcnSpec ci hhi
    have hmem_cn : (val.cnList[ci]'hhi) ∈ val.cnList := List.getElem_mem hhi
    have hact_cn : HasOldColorAt val.H val.r val.c (val.cnList[ci]'hhi).1 (val.cnList[ci]'hhi).2 :=
      (hcnAct.2.2 _ _).mp (by simp [hmem_cn])
    obtain ⟨e, hem, hnm, _, hmv⟩ := hact_cn
    have hv_ne : (val.cnList[ci]'hhi).1 ≠ val.r := fun h => hnm (h ▸ hmv)
    have hv_mem : (val.cnList[ci]'hhi).1 ∈ val.vList := (hvAct.2.2 _).mpr ⟨hv_ne, e, hem, hmv⟩
    have hv_lt : (val.cnList[ci]'hhi).1 < val.H.n := hvmap.2.2.1 _ hv_mem
    have hv_idx_lt := List.idxOf_lt_length_of_mem hv_mem
    have hidx_ci : val.cnList.idxOf (val.cnList[ci]'hhi) = ci := hcnAct.1.idxOf_getElem ci hhi
    have hcv_get : val.cnVert[ci]'(by omega) = (val.cnList[ci]'hhi).1 := by
      rw [← List.getD_eq_getElem _ _ (by omega)]; exact hcv_eq
    have hcc_get : val.cnCost[ci]'(by omega) = colorCost val.H val.r val.c (val.cnList[ci]'hhi).2 (val.cnList[ci]'hhi).1 := by
      rw [← List.getD_eq_getElem _ _ (by omega)]; exact hcc_eq
    have hvn_get : val.vNode[(val.cnList[ci]'hhi).1]'(by omega) =
        val.vList.idxOf (val.cnList[ci]'hhi).1 + 1 := by
      rw [← List.getD_eq_getElem _ _ (by omega), hvmap.2.2.2 _ hv_lt]; simp only [hv_mem, ↓reduceIte]
    have h10_w : outA + 10 * ci + 9 < 2 ^ w := by omega
    have hcnId_w : val.H.m + 1 + val.vList.length + ci < 2 ^ w := by omega
    have hvId_w : val.H.m + 1 + val.vList.idxOf (val.cnList[ci]'hhi).1 < 2 ^ w := by omega
    sep_step
    subst hbase_1
    sep_step
    rw [hcv_get] at hv_1
    subst hv_1
    sep_step
    rw [hcc_get] at hcost_1
    subst hcost_1
    sep_step
    subst hcnId_1
    sep_step
    rw [hvn_get, Nat.add_sub_cancel] at hvId_1
    subst hvId_1
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    have hjoin := list_append_ten outA
      (encodeArcs (scanColorArcsPrefix val.H val.k val.r val.c val.vList val.cnList ci))
      (val.H.m + 1 + val.vList.length + ci) (val.H.m + 1 + val.vList.idxOf (val.cnList[ci]'hhi).1) 1 0 0
      (val.H.m + 1 + val.vList.length + ci) (val.H.m + 1 + val.vList.idxOf (val.cnList[ci]'hhi).1) val.H.m 0
      (colorCost val.H val.r val.c (val.cnList[ci]'hhi).2 (val.cnList[ci]'hhi).1)
    have hsucc := encode_scanColorArcsPrefix_succ (H := val.H) (k := val.k) (r := val.r)
      (c := val.c) (vList := val.vList) hhi
    simp only [hidx_ci] at hsucc
    rw [hpref_len, ← hsucc] at hjoin
    sep_apply hjoin
    sep_step
  · sep_run

/-! ### Step 3b-3: Writing vertex arcs and supplies (`starWriteVertArcs`, `starWriteSupplies`) -/

/-- Write the `5 * numV` words encoding the `numV` vertex-node arcs starting at `outA`. -/
wram_def starWriteVertArcs (outA, m, k, numV) {
  for vi in 0 .. numV {
    base := outA + 5 * vi
    mem[base] := m + 1 + vi
    mem[base + 1] := m
    mem[base + 2] := k
    mem[base + 3] := 0
    mem[base + 4] := 0
    skip
  }
  return 0
}

/-- Named value for `starWriteVertArcs`. -/
structure WriteVertArcsVal where
  H : Multigraph
  k : ℕ
  r : ℕ
  c : ℕ → ℕ
  vList : List ℕ
  cnList : List (ℕ × ℕ)

/-- Specification of `starWriteVertArcs`. -/
def starWriteVertArcsSpec (w : ℕ) : Spec WriteVertArcsVal where
  pre v args := ⨆ (outA : ℕ),
    ⌜args = [outA, v.H.m, v.k, v.vList.length] ∧
      IsActiveVerts v.H v.r v.vList ∧
      v.k < v.H.m ∧
      outA + 5 * v.vList.length ≤ 2 ^ w ∧
      5 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.free outA (5 * v.vList.length)
  post v args _ := ⨆ (outA : ℕ),
    ⌜args = [outA, v.H.m, v.k, v.vList.length]⌝ *
    Assn.list outA (encodeArcs (scanVertArcsPrefix v.H v.k v.r v.c v.vList v.cnList v.vList.length))

private theorem encode_scanVertArcsPrefix_succ {H : Multigraph} {k r vi : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)} (hnd : vList.Nodup) (hvi : vi < vList.length) :
    encodeArcs (scanVertArcsPrefix H k r c vList cnList (vi + 1)) =
      encodeArcs (scanVertArcsPrefix H k r c vList cnList vi) ++
        [H.m + 1 + vi, H.m, k, 0, 0] := by
  unfold scanVertArcsPrefix
  rw [List.range_succ, List.map_append, List.map_singleton, encodeArcs_append]
  congr 1
  simp only [encodeArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeArc,
    scanArcOf, show ¬ (2 * H.m + 2 * cnList.length + vi < 2 * H.m) by omega,
    show ¬ (2 * H.m + 2 * cnList.length + vi < 2 * H.m + 2 * cnList.length) by omega,
    ↓reduceIte, Nat.add_sub_cancel_left,
    TableArc.toArc, TableArc.tailNode, TableArc.headNode, TableArc.capacity, TableArc.cost,
    scanNodeId, Network.encodeInt, List.getD_eq_getElem _ _ hvi, hnd.idxOf_getElem vi hvi]
  rfl

/-- Explicit cost proof for `starWriteVertArcs`: `60 * numV + 25`. -/
theorem starWriteVertArcs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starWriteVertArcs) :
    Meets w p f ((starWriteVertArcsSpec w).withCost fun v _ => 60 * v.vList.length + 25) := by
  sep_enter val with hvAct hkm houtFit hm5
  have hv_le := hvAct.2.1
  have hfree0 : Assn.free outA (5 * val.vList.length) =
      Assn.list outA (encodeArcs (scanVertArcsPrefix val.H val.k val.r val.c val.vList val.cnList 0)) *
      Assn.free (outA + 5 * 0) (5 * (val.vList.length - 0)) := by
    simp [scanVertArcsPrefix, encodeArcs]
  sep_apply hfree0
  sep_for (fun vi (base : ℕ) =>
      ⟨[outA, val.H.m, val.k, val.vList.length, vi, base],
        vi ≤ val.vList.length,
        50 * (val.vList.length - vi) + 10,
        [Assn.list outA (encodeArcs (scanVertArcsPrefix val.H val.k val.r val.c val.vList val.cnList vi)),
         Assn.free (outA + 5 * vi) (5 * (val.vList.length - vi))]⟩) with base
  · have hpref_len : (encodeArcs (scanVertArcsPrefix val.H val.k val.r val.c val.vList val.cnList vi)).length =
        5 * vi := by
      rw [length_encodeArcs]; simp [scanVertArcsPrefix]
    have hsplit_free : Assn.free (outA + 5 * vi) (5 * (val.vList.length - vi)) =
        (outA + 5 * vi ↦ 0) * (outA + 5 * vi + 1 ↦ 0) * (outA + 5 * vi + 2 ↦ 0) *
        (outA + 5 * vi + 3 ↦ 0) * (outA + 5 * vi + 4 ↦ 0) *
        Assn.free (outA + 5 * (vi + 1)) (5 * (val.vList.length - (vi + 1))) := by
      rw [show 5 * (val.vList.length - vi) = 5 + 5 * (val.vList.length - (vi + 1)) by omega,
        free_five_split, show outA + 5 * vi + 5 = outA + 5 * (vi + 1) by omega]
    sep_apply hsplit_free
    have h5_w : outA + 5 * vi + 4 < 2 ^ w := by omega
    have htail_w : val.H.m + 1 + vi < 2 ^ w := by omega
    sep_step
    subst hbase_1
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    have hjoin := list_append_five outA
      (encodeArcs (scanVertArcsPrefix val.H val.k val.r val.c val.vList val.cnList vi))
      (val.H.m + 1 + vi) val.H.m val.k 0 0
    rw [hpref_len, ← encode_scanVertArcsPrefix_succ hvAct.1 hhi] at hjoin
    sep_apply hjoin
    sep_step
  · sep_run

/-! ### Step 3b-4: Writing supplies (`starWriteSupplies`) -/

/-- Write the `2 * (m + 1)` nonzero supply words (`+1` for edges `0 .. m - 1`, `-m` for sink `m`)
starting at `supA`. The remaining `2 * (numV + numCN)` zero supply words stay `0`. -/
wram_def starWriteSupplies (supA, m) {
  for e in 0 .. m {
    base := supA + 2 * e
    mem[base] := 0
    mem[base + 1] := 1
    skip
  }
  mem[supA + 2 * m] := 1
  mem[supA + 2 * m + 1] := m
  return 0
}

theorem encode_replicate_one (i : ℕ) :
    (List.replicate i (1 : ℤ)).flatMap Network.encodeInt =
      (List.range i).flatMap fun _ => [0, 1] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    have hcomm : ∀ n, [0, 1] ++ (List.range n).flatMap (fun _ => [0, 1]) =
        (List.range n).flatMap (fun _ => [0, 1]) ++ [0, 1] := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ihn]
    exact hcomm i

theorem encode_replicate_zero (k : ℕ) :
    (List.replicate k (0 : ℤ)).flatMap Network.encodeInt = List.replicate (2 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      List.replicate_succ, List.replicate_succ]
    rfl

/-- Specification of `starWriteSupplies`. -/
def starWriteSuppliesSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (m, extra) args => ⨆ (supA : ℕ),
    ⌜args = [supA, m] ∧ 1 ≤ m ∧ supA + 2 * (m + 1 + extra) ≤ 2 ^ w ∧ m < 2 ^ w⌝ *
    Assn.free supA (2 * (m + 1 + extra))
  post := fun (m, extra) args _ => ⨆ (supA : ℕ),
    ⌜args = [supA, m]⌝ *
    Assn.list supA ((List.replicate m (1 : ℤ) ++ [-(m : ℤ)] ++
      List.replicate extra 0).flatMap Network.encodeInt)

/-- Explicit cost proof for `starWriteSupplies`: `40 * m + 40`. -/
theorem starWriteSupplies_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starWriteSupplies) :
    Meets w p f ((starWriteSuppliesSpec w).withCost fun x _ => 40 * x.1 + 40) := by
  sep_enter ⟨m, extra⟩ with hm1 hfit hmw
  have hsplit0 : Assn.free supA (2 * (m + 1 + extra)) =
      Assn.list supA ((List.replicate 0 (1 : ℤ)).flatMap Network.encodeInt) *
      Assn.free (supA + 2 * 0) (2 * (m - 0)) *
      Assn.free (supA + 2 * m) (2 + 2 * extra) := by
    rw [show 2 * (m + 1 + extra) = 2 * m + (2 + 2 * extra) by omega, Assn.free_add']
    simp
  sep_apply hsplit0
  sep_for (fun e (base : ℕ) =>
      ⟨[supA, m, e, base],
        e ≤ m,
        30 * (m - e) + 25,
        [Assn.list supA ((List.replicate e (1 : ℤ)).flatMap Network.encodeInt),
         Assn.free (supA + 2 * e) (2 * (m - e)),
         Assn.free (supA + 2 * m) (2 + 2 * extra)]⟩) with base
  · have hpref_len : ((List.replicate e (1 : ℤ)).flatMap Network.encodeInt).length = 2 * e := by
      rw [encode_replicate_one, List.length_flatMap]
      have : ∀ x ∈ List.range e, ([0, 1] : List ℕ).length = 2 := fun _ _ => rfl
      rw [List.map_congr_left this, List.map_const', List.length_range, List.sum_replicate,
        smul_eq_mul]; omega
    have hsp : Assn.free (supA + 2 * e) (2 * (m - e)) =
        (supA + 2 * e ↦ 0) * (supA + 2 * e + 1 ↦ 0) *
        Assn.free (supA + 2 * (e + 1)) (2 * (m - (e + 1))) := by
      rw [show 2 * (m - e) = 2 + 2 * (m - (e + 1)) by omega, free_two_split,
        show supA + 2 * e + 2 = supA + 2 * (e + 1) by omega]
    sep_apply hsp
    have h2e_w : supA + 2 * e + 1 < 2 ^ w := by omega
    sep_step
    subst hbase_1
    sep_step
    sep_step
    have hjoin := list_append_two supA ((List.replicate e (1 : ℤ)).flatMap Network.encodeInt) 0 1
    have hrep_succ : (List.replicate (e + 1) (1 : ℤ)).flatMap Network.encodeInt =
        (List.replicate e (1 : ℤ)).flatMap Network.encodeInt ++ [0, 1] := by
      rw [encode_replicate_one, encode_replicate_one, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
    rw [hpref_len, ← hrep_succ] at hjoin
    sep_apply hjoin
    sep_step
  · sep_apply free_two_split (supA + 2 * m) (2 * extra)
    have h2m_w : supA + 2 * m + 1 < 2 ^ w := by omega
    sep_step
    sep_step
    have hpref_len : ((List.replicate m (1 : ℤ)).flatMap Network.encodeInt).length = 2 * m := by
      rw [encode_replicate_one, List.length_flatMap]
      have : ∀ x ∈ List.range m, ([0, 1] : List ℕ).length = 2 := fun _ _ => rfl
      rw [List.map_congr_left this, List.map_const', List.length_range, List.sum_replicate,
        smul_eq_mul]; omega
    have hjoin1 := list_append_two supA ((List.replicate m (1 : ℤ)).flatMap Network.encodeInt) 1 m
    rw [hpref_len] at hjoin1
    sep_apply hjoin1
    have hfree_eq : Assn.free (supA + 2 * m + 2) (2 * extra) =
        Assn.list (supA + ((List.replicate m (1 : ℤ)).flatMap Network.encodeInt ++ [1, m]).length)
          ((List.replicate extra (0 : ℤ)).flatMap Network.encodeInt) := by
      rw [encode_replicate_zero, List.length_append, hpref_len]
      simp [Assn.free, add_assoc]
    sep_apply hfree_eq
    have hjoin2 : Assn.list supA ((List.replicate m (1 : ℤ)).flatMap Network.encodeInt ++ [1, m]) *
        Assn.list (supA + ((List.replicate m (1 : ℤ)).flatMap Network.encodeInt ++ [1, m]).length)
          ((List.replicate extra (0 : ℤ)).flatMap Network.encodeInt) =
        Assn.list supA ((List.replicate m (1 : ℤ) ++ [-(m : ℤ)] ++
          List.replicate extra 0).flatMap Network.encodeInt) := by
      rw [← Assn.list_append]
      congr 1
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Network.encodeInt, Int.natAbs_neg, Int.natAbs_natCast, show (-(m : ℤ) < 0) by omega,
        ↓reduceIte]
    sep_apply hjoin2
    sep_run

end Arboricity.Star
