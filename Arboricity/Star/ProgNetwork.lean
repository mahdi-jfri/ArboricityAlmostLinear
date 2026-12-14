module

public import Arboricity.Star.ProgRootAll
public import Arboricity.Star.ProgNetWrite
public import Arboricity.Star.Network
public import Arboricity.Flow.SolveNet
public import WordRAM.Syntax

/-!
# Star insertion, Step 3 and Steps 2–3 composition with `solveNet`

This file composes the Step 3 procedures (`ProgNetVNodes`, `ProgNetWrite`) and the Step 2
procedures (`ProgGroup`, `ProgRootAll`) with the minimum-cost flow solver `solveNet`
(`Arboricity/Flow/SolveNet.lean`):

* `starBuildNet`: assigns active vertex node IDs (`starAssignVNodes`), writes the 2-word header
  `[numNodes, numArcs]`, writes the edge, color, and vertex arcs (`starWriteEdgeArcs`,
  `starWriteColorArcs`, `starWriteVertArcs`), and writes the node supplies (`starWriteSupplies`),
  producing `(scanNetwork H k r c vList cnList).encode` in `O(m + 1)` steps.
* `starStep23Solve`: runs Steps 2 and 3 (`starGroupOld`, `starRootAll`, `starBuildNet`) and calls
  `solveNet` on the Table 1 network `S = mkStarNetwork H k r c hv hcn`, using
  `lemma_3_1_solvesMinCostFlow_hyps` (`Arboricity/Star/Network.lean`) to discharge the Lemma 2.5
  admissibility hypotheses. It returns the updated heap pointer `h'` and leaves:
  - `origTail` (length `m`) at `h + m + n + 1` with `origTail.getD e 0 = origTail H r c e` for
    every old edge `e`,
  - the optimal flow `(List.range S.net.arcs.length).map f` at `h + starScratchSpace n m + 1`,
  - the remaining untouched output buffer `Assn.free h (m + n + 1)`, reusable scratch memory, and
    `Assn.free h' (2 ^ w - h')`,
  carrying flow debt `$ (-((D * (T S.net + S.net.arcs.length) : ℕ) : ℤ))` in `O(m + 1)` other work.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Star

/-! ### Part 1: Building the encoded Table 1 network (`starBuildNet`) -/

/-- Build `(scanNetwork H k r c vList cnList).encode` at `netBuf` and return `numArcs`. -/
wram_def starBuildNet (assignVP writeEdgeP writeColorP writeVertP writeSuppP : ℕ)
    (eAddr, cAddr, ec1, ec2, cnVert, cnCost, vNode, netBuf, m, r, k, numCN) {
  numV := assignVP(eAddr, m, r, vNode)
  numNodes := m + 1 + numV + numCN
  numArcs := 2 * m + 2 * numCN + numV
  mem[netBuf] := numNodes
  mem[netBuf + 1] := numArcs
  z := writeEdgeP(eAddr, cAddr, ec1, ec2, vNode, netBuf + 2, m, r, numV)
  z := writeColorP(cnVert, cnCost, vNode, netBuf + 2 + 10 * m, m, numV, numCN)
  z := writeVertP(netBuf + 2 + 10 * m + 10 * numCN, m, k, numV)
  z := writeSuppP(netBuf + 2 + 5 * numArcs, m)
  return numArcs
}

/-- Named value for `starBuildNet`. -/
structure BuildNetVal where
  H : Multigraph
  r : ℕ
  k : ℕ
  c : ℕ → ℕ
  cnList : List (ℕ × ℕ)
  ec1 : List ℕ
  ec2 : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ

/-- Specification of `starBuildNet`. -/
def starBuildNetSpec (w : ℕ) : Spec BuildNetVal where
  pre v args := ⨆ (eA : ℕ) (cA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (cnvA : ℕ) (cncA : ℕ)
      (vnA : ℕ) (netA : ℕ),
    ⌜args = [eA, cA, ec1A, ec2A, cnvA, cncA, vnA, netA, v.H.m, v.r, v.k, v.cnList.length] ∧
      v.H.IsValid ∧ v.r < v.H.n ∧ 1 ≤ v.k ∧ v.k < v.H.m ∧
      v.H.IsColoringOff v.k v.c {v.r} ∧
      IsActiveColors v.H v.r v.c v.cnList ∧
      v.ec1.length = v.H.m ∧ v.ec2.length = v.H.m ∧
      v.cnVert.length = 2 * v.H.m ∧ v.cnCost.length = 2 * v.H.m ∧
      (∀ e < v.H.m, v.c e ≠ 0 →
        v.ec1.getD e 0 = v.cnList.idxOf (edgeFst v.H e, v.c e) ∧
        v.ec2.getD e 0 = v.cnList.idxOf (edgeSnd v.H e, v.c e)) ∧
      (∀ i (hi : i < v.cnList.length),
        v.cnVert.getD i 0 = (v.cnList[i]'hi).1 ∧
        v.cnCost.getD i 0 = colorCost v.H v.r v.c (v.cnList[i]'hi).2 (v.cnList[i]'hi).1) ∧
      netA + (50 * v.H.m + 4) ≤ 2 ^ w ∧
      v.H.n < 2 ^ w ∧ (v.H.m + 1) ^ 2 < 2 ^ w⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list cA ((List.range v.H.m).map v.c) *
    Assn.list ec1A v.ec1 *
    Assn.list ec2A v.ec2 *
    Assn.list cnvA v.cnVert *
    Assn.list cncA v.cnCost *
    Assn.free vnA v.H.n *
    Assn.free netA (50 * v.H.m + 4)
  post v args ret := ⨆ (vList : List ℕ) (eA : ℕ) (cA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (cnvA : ℕ) (cncA : ℕ)
      (vnA : ℕ) (netA : ℕ) (vNode : List ℕ),
    let N := scanNetwork v.H v.k v.r v.c vList v.cnList
    ⌜args = [eA, cA, ec1A, ec2A, cnvA, cncA, vnA, netA, v.H.m, v.r, v.k, v.cnList.length] ∧
      ret = N.arcs.length ∧
      IsActiveVerts v.H v.r vList ∧ VNodeMap v.H.n vList vNode ∧
      N.encode.length ≤ 50 * v.H.m + 4⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list cA ((List.range v.H.m).map v.c) *
    Assn.list ec1A v.ec1 *
    Assn.list ec2A v.ec2 *
    Assn.list cnvA v.cnVert *
    Assn.list cncA v.cnCost *
    Assn.list vnA vNode *
    Assn.list netA N.encode *
    Assn.free (netA + N.encode.length) (50 * v.H.m + 4 - N.encode.length)

private theorem scanNetwork_encode_assemble {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)} (netA : ℕ) :
    let N := scanNetwork H k r c vList cnList
    let numV := vList.length
    let numCN := cnList.length
    let numNodes := H.m + 1 + numV + numCN
    let numArcs := 2 * H.m + 2 * numCN + numV
    (netA ↦ numNodes) * (netA + 1 ↦ numArcs) *
    Assn.list (netA + 2) (encodeArcs (scanEdgeArcsPrefix H k r c vList cnList H.m)) *
    Assn.list (netA + 2 + 10 * H.m) (encodeArcs (scanColorArcsPrefix H k r c vList cnList numCN)) *
    Assn.list (netA + 2 + 10 * H.m + 10 * numCN)
      (encodeArcs (scanVertArcsPrefix H k r c vList cnList numV)) *
    Assn.list (netA + 2 + 5 * numArcs)
      ((List.replicate H.m (1 : ℤ) ++ [-(H.m : ℤ)] ++
        List.replicate (numV + numCN) 0).flatMap Network.encodeInt) =
    Assn.list netA N.encode := by
  intro N numV numCN numNodes numArcs
  have hlen1 : (encodeArcs (scanEdgeArcsPrefix H k r c vList cnList H.m)).length = 10 * H.m := by
    rw [length_encodeArcs]; unfold scanEdgeArcsPrefix; simp; omega
  have hlen2 : (encodeArcs (scanColorArcsPrefix H k r c vList cnList numCN)).length = 10 * numCN := by
    rw [length_encodeArcs]; unfold scanColorArcsPrefix; simp; omega
  have hlen3 : (encodeArcs (scanVertArcsPrefix H k r c vList cnList numV)).length = 5 * numV := by
    rw [length_encodeArcs]; unfold scanVertArcsPrefix; simp
  have hhdr : (netA ↦ numNodes) * (netA + 1 ↦ numArcs) = Assn.list netA [numNodes, numArcs] := by
    simp [Assn.list]
  rw [hhdr, network_encode_eq N]
  have hN_nodes : N.nodes = numNodes := scanNetwork_nodes H k r c vList cnList
  have hN_arcs : N.arcs.length = numArcs := scanNetwork_arcs_length H k r c vList cnList
  have hN_sup : N.supply = List.replicate H.m (1 : ℤ) ++ [-(H.m : ℤ)] ++
      List.replicate (numV + numCN) 0 := rfl
  rw [hN_nodes, hN_arcs, hN_sup, scanNetwork_arcs_split, encodeArcs_append, encodeArcs_append]
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  dsimp only [numCN, numV] at hlen2 hlen3
  simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen2, hlen3,
    mul_assoc]
  have h1 : netA + (0 + 1 + 1) = netA + 2 := by omega
  have h3 : netA + 2 + (10 * H.m + 10 * cnList.length) = netA + 2 + 10 * H.m + 10 * numCN := by
    dsimp only [numCN]; omega
  have h4 : netA + (0 + 1 + 1 + (10 * H.m + 10 * cnList.length + 5 * vList.length)) = netA + 2 + 5 * numArcs := by
    dsimp only [numArcs, numCN, numV]; omega
  rw [h1, h3, h4]

/-- Explicit cost proof for `starBuildNet`: `640 * m + 260`. -/
theorem starBuildNet_meets {w : ℕ} {p : Program}
    {f assignVP writeEdgeP writeColorP writeVertP writeSuppP : ℕ}
    (hp : p.procs[f]? = some (starBuildNet assignVP writeEdgeP writeColorP writeVertP writeSuppP))
    (hassign : Meets w p assignVP ((starAssignVNodesSpec w).withCost fun x _ => 85 * x.1.m + 40))
    (hedge : Meets w p writeEdgeP ((starWriteEdgeArcsSpec w).withCost fun v _ => 130 * v.H.m + 40))
    (hcolor : Meets w p writeColorP
      ((starWriteColorArcsSpec w).withCost fun v _ => 110 * v.cnList.length + 30))
    (hvert : Meets w p writeVertP
      ((starWriteVertArcsSpec w).withCost fun v _ => 60 * v.vList.length + 25))
    (hsupp : Meets w p writeSuppP ((starWriteSuppliesSpec w).withCost fun x _ => 40 * x.1 + 40)) :
    Meets w p f ((starBuildNetSpec w).withCost fun v _ => 640 * v.H.m + 260) := by
  sep_enter v with hV hr hk1 hkm hcol hcnAct hec1l hec2l hcnvl hcncl hecSpec hcnSpec hnetFit hn hm2
  have hm_ge1 : 1 ≤ v.H.m := by omega
  have h2m_w : 2 * v.H.m + 2 < 2 ^ w := by nlinarith
  -- Call 1: assign active vertex node IDs
  sep_step from (v.H, v.r)
  have hvAct : IsActiveVerts v.H v.r vList := by assumption
  have hvmap : VNodeMap v.H.n vList vNode := by assumption
  have hvLen : vList.length ≤ 2 * v.H.m := hvAct.2.1
  have hcnLen : v.cnList.length ≤ 2 * v.H.m := hcnAct.2.1
  set N := scanNetwork v.H v.k v.r v.c vList v.cnList
  have hN_enc_le : N.encode.length ≤ 50 * v.H.m + 4 := scanNetwork_encode_length_le hvAct hcnAct
  have hN_enc_eq : N.encode.length =
      2 + 5 * (2 * v.H.m + 2 * v.cnList.length + vList.length) +
        2 * (v.H.m + 1 + (vList.length + v.cnList.length)) := by
    rw [network_encode_length, scanNetwork_arcs_length, scanNetwork_nodes]
    omega
  -- Split `Assn.free netA (50 * m + 4)` into the 6 contiguous regions
  have hfree_split : Assn.free netA (50 * v.H.m + 4) =
      (netA ↦ 0) * (netA + 1 ↦ 0) *
      Assn.free (netA + 2) (10 * v.H.m) *
      Assn.free (netA + 2 + 10 * v.H.m) (10 * v.cnList.length) *
      Assn.free (netA + 2 + 10 * v.H.m + 10 * v.cnList.length) (5 * vList.length) *
      Assn.free (netA + 2 + 5 * (2 * v.H.m + 2 * v.cnList.length + vList.length))
        (2 * (v.H.m + 1 + (vList.length + v.cnList.length))) *
      Assn.free (netA + N.encode.length) (50 * v.H.m + 4 - N.encode.length) := by
    have h1 : 50 * v.H.m + 4 = 2 + (10 * v.H.m + (10 * v.cnList.length + (5 * vList.length +
        (2 * (v.H.m + 1 + (vList.length + v.cnList.length)) +
          (50 * v.H.m + 4 - N.encode.length))))) := by omega
    conv_lhs =>
      rw [h1, free_two_split, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
    have ha1 : netA + 2 + 10 * v.H.m + 10 * v.cnList.length + 5 * vList.length =
        netA + 2 + 5 * (2 * v.H.m + 2 * v.cnList.length + vList.length) := by omega
    have ha2 : netA + 2 + 5 * (2 * v.H.m + 2 * v.cnList.length + vList.length) +
        2 * (v.H.m + 1 + (vList.length + v.cnList.length)) = netA + N.encode.length := by omega
    rw [ha1, ha2]
    simp only [Assn.free, mul_assoc]
  sep_apply hfree_split
  -- Write header [numNodes, numArcs]
  have hnn_w : v.H.m + 1 + vList.length + v.cnList.length < 2 ^ w := by nlinarith
  have hna_w : 2 * v.H.m + 2 * v.cnList.length + vList.length < 2 ^ w := by nlinarith
  have hnet1_w : netA + 1 < 2 ^ w := by omega
  sep_step
  subst hnumNodes
  sep_step
  subst hnumArcs
  sep_step
  sep_step
  -- Call 2: write edge arcs
  have h5m10 : 5 * v.H.m + 10 < 2 ^ w := by omega
  have hbuf1_fit : netA + 2 + 10 * v.H.m ≤ 2 ^ w := by omega
  let edgeArg : WriteEdgeArcsVal :=
    ⟨v.H, v.k, v.r, v.c, vList, v.cnList, v.ec1, v.ec2, vNode⟩
  sep_step from edgeArg
  -- Call 3: write color arcs
  have hbuf2_fit : netA + 2 + 10 * v.H.m + 10 * v.cnList.length ≤ 2 ^ w := by omega
  let colorArg : WriteColorArcsVal :=
    ⟨v.H, v.k, v.r, v.c, vList, v.cnList, v.cnVert, v.cnCost, vNode⟩
  sep_step from colorArg
  -- Call 4: write vertex arcs
  have h5m2 : 5 * v.H.m + 2 < 2 ^ w := by omega
  have hbuf3_fit : netA + 2 + 10 * v.H.m + 10 * v.cnList.length + 5 * vList.length ≤ 2 ^ w := by omega
  let vertArg : WriteVertArcsVal := ⟨v.H, v.k, v.r, v.c, vList, v.cnList⟩
  sep_step from vertArg
  -- Call 5: write supplies
  have hbuf4_fit : netA + 2 + 5 * (2 * v.H.m + 2 * v.cnList.length + vList.length) +
      2 * (v.H.m + 1 + (vList.length + v.cnList.length)) ≤ 2 ^ w := by omega
  have hsup_w : 2 * (v.H.m + 1 + (vList.length + v.cnList.length)) + 2 < 2 ^ w := by omega
  sep_step from (v.H.m, vList.length + v.cnList.length)
  -- Assemble `Assn.list netA N.encode`
  have hasm := scanNetwork_encode_assemble (H := v.H) (k := v.k) (r := v.r) (c := v.c)
    (vList := vList) (cnList := v.cnList) netA
  dsimp only at hasm
  sep_apply hasm
  have hret_eq : 2 * v.H.m + 2 * v.cnList.length + vList.length = N.arcs.length :=
    (scanNetwork_arcs_length v.H v.k v.r v.c vList v.cnList).symm
  sep_step
  dsimp only [edgeArg, colorArg, vertArg]; omega

/-! ### Part 2: Steps 2–3 + minimum-cost flow solver call (`starStep23Solve`) -/

/-- Run Steps 2 and 3 (`starGroupOld`, `starRootAll`, `starBuildNet`) and invoke `solveNet` on the
Table 1 network, returning the new heap pointer `h'`.

Memory layout relative to the caller's heap pointer `h` (total `starScratchSpace n m = 9n + 69m + 7`
words before the solver's heap pointer `hSolver`):
* `[h, h + m + n + 1)`: untouched `Assn.free` reserved for outputs `outC` and `outS`.
* `[h + m + n + 1, h + 2m + n + 1)`: `origTail` (length `m`), holding `origTail H r c e` for all
  old edges `e`.
* `[h + 2m + n + 1, h + 52m + n + 5)`: `netBuf` (`50m + 4` words) holding `S.net.encode` and free
  tail.
* `[h + 52m + n + 5, h + 9n + 69m + 7)`: scratch area (`8n + 17m + 2` words, returned as
  `Assn.block` so Steps 4–5 can reuse it directly).
* `hSolver = h + 9n + 69m + 7`: optimal flow `(List.range S.net.arcs.length).map f` at
  `hSolver + 1`, and free memory `Assn.free h' (2 ^ w - h')`. -/
wram_def starStep23Solve (groupP rootAllP buildNetP solveP : ℕ)
    (eAddr, n, m, r, k, cAddr, h) {
  origA := h + m + n + 1
  netA := origA + m
  chA := netA + (50 * m + 4)
  cnA := chA + (m + 1)
  adjA := cnA + m
  heToA := adjA + n
  heEdgeA := heToA + 2 * m
  heNextA := heEdgeA + 2 * m
  visA := heNextA + 2 * m
  vdA := visA + n
  vcnA := vdA + n
  qA := vcnA + n
  tA := qA + n
  ec1A := tA + n
  ec2A := ec1A + m
  cnvA := ec2A + m
  cncA := cnvA + 2 * m
  hSolver := h + 9 * n + 69 * m + 7
  z := groupP(cAddr, m, chA, cnA)
  numCN := rootAllP(eAddr, chA, cnA, adjA, heToA, heEdgeA, heNextA, visA, vdA, vcnA,
    qA, tA, origA, ec1A, ec2A, cnvA, cncA, m, k)
  z := buildNetP(eAddr, cAddr, ec1A, ec2A, cnvA, cncA, visA, netA, m, r, k, numCN)
  h' := solveP(netA, hSolver)
  return h'
}

/-- Specification of `starStep23Solve` for the flow case `1 ≤ k < m`. -/
def starStep23SolveSpec (w c' D : ℕ) (T : Network → ℕ) : Spec StarInput where
  pre x args := ⨆ (eAddr : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, x.H.n, x.H.m, x.r, x.k, cAddr, h] ∧
      x.H.IsValid ∧ x.r < x.H.n ∧ 1 ≤ x.k ∧ x.k < x.H.m ∧
      x.H.IsColoringOff x.k x.c {x.r} ∧
      h + starSpace c' x.H.n x.H.m ≤ 2 ^ w ∧
      (x.H.m + 1) ^ 2 < 2 ^ w⌝ *
    Assn.list eAddr (edgeCells x.H.edges) *
    Assn.list cAddr ((List.range x.H.m).map x.c) *
    Assn.free h (2 ^ w - h)
  post x args v := ⨆ (vList : List ℕ) (cnList : List (ℕ × ℕ)) (f : ℕ → ℕ)
      (eAddr : ℕ) (cAddr : ℕ) (h : ℕ) (otBuf : List ℕ),
    let hv_net := scanNetwork x.H x.k x.r x.c vList cnList
    let hSolver := h + starScratchSpace x.H.n x.H.m
    ⌜args = [eAddr, x.H.n, x.H.m, x.r, x.k, cAddr, h] ∧
      IsActiveVerts x.H x.r vList ∧ IsActiveColors x.H x.r x.c cnList ∧
      hv_net.IsAdmissible ∧ hv_net.IsMinCostFlow f ∧
      2 * x.H.m ≤ hv_net.arcs.length ∧ hv_net.arcs.length ≤ 8 * x.H.m ∧
      hSolver + 1 + hv_net.arcs.length ≤ v ∧ v ≤ h + starSpace c' x.H.n x.H.m ∧
      otBuf.length = x.H.m ∧
      (∀ e < x.H.m, ¬ x.H.IsMeeting {x.r} e →
        otBuf.getD e 0 = Arboricity.Star.origTail x.H x.r x.c e)⌝ *
    Assn.list eAddr (edgeCells x.H.edges) *
    Assn.list cAddr ((List.range x.H.m).map x.c) *
    Assn.free h (x.H.m + x.H.n + 1) *
    Assn.list (h + x.H.m + x.H.n + 1) otBuf *
    Assn.block (h + 2 * x.H.m + x.H.n + 1) (8 * x.H.n + 67 * x.H.m + 6) *
    Assn.list (hSolver + 1) ((List.range hv_net.arcs.length).map f) *
    Assn.free v (2 ^ w - v) *
    $ (-((D * (T hv_net + hv_net.arcs.length) : ℕ) : ℤ))

private theorem list_to_block_le (a : ℕ) (l : List ℕ) :
    Assn.list a l ≤ Assn.block a l.length :=
  Assn.le_iSup_of l (by simp)

private theorem free_to_block_le (a n : ℕ) :
    Assn.free a n ≤ Assn.block a n := by
  simpa only [Assn.free, List.length_replicate] using list_to_block_le a (List.replicate n 0)

/-- Explicit cost proof for `starStep23Solve`: `3300 * m + 500` other work, plus flow debt. -/
theorem starStep23Solve_meets {w c' D : ℕ} {T : Network → ℕ} {p : Program}
    {fn groupP rootAllP buildNetP solveP : ℕ}
    (hp : p.procs[fn]? = some (starStep23Solve groupP rootAllP buildNetP solveP))
    (hgroup : Meets w p groupP ((starGroupOldSpec w).withCost fun x _ => 60 * x.1 + 30))
    (hroot : Meets w p rootAllP ((starRootAllSpec w).withCost fun v _ => 2500 * v.H.m + 40))
    (hbuild : Meets w p buildNetP ((starBuildNetSpec w).withCost fun v _ => 640 * v.H.m + 260))
    (hsolve : Meets w p solveP (solveNetSpec w c' D T)) :
    Meets w p fn ((starStep23SolveSpec w c' D T).withCost fun x _ => 3300 * x.H.m + 700) := by
  sep_enter x with hV hr hk1 hkm hcol hspace hm2
  set n := x.H.n
  set m := x.H.m
  have hscr_lt : h + 9 * n + 69 * m + 7 < 2 ^ w := by
    unfold starSpace starScratchSpace starSolverSpace at hspace; omega
  have hscr_le : h + (9 * n + 69 * m + 7) ≤ 2 ^ w := by omega
  have hn_w : n < 2 ^ w := by omega
  have hm_w : 2 * m + 2 < 2 ^ w := by omega
  -- Split `Assn.free h (2 ^ w - h)` into all scratch regions + solver tail
  have hfree_all : Assn.free h (2 ^ w - h) =
      Assn.free h (m + n + 1) *
      Assn.list (h + m + n + 1) (List.replicate m 0) *
      Assn.free (h + m + n + 1 + m) (50 * m + 4) *
      Assn.free (h + m + n + 1 + m + (50 * m + 4)) (m + 1) *
      Assn.free (h + m + n + 1 + m + (50 * m + 4) + (m + 1)) m *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n) (List.replicate (2 * m) 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m) (List.replicate (2 * m) 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m) (List.replicate (2 * m) 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n) (List.replicate m 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m) (List.replicate m 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m) (List.replicate (2 * m) 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m) (List.replicate (2 * m) 0) *
      Assn.free (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m + 2 * m) (2 * n + 3 * m + 1) *
      Assn.free (h + 9 * n + 69 * m + 7) (2 ^ w - (h + 9 * n + 69 * m + 7)) := by
    have hsum : 2 ^ w - h =
        (m + n + 1) + (m + ((50 * m + 4) + ((m + 1) + (m + (n + (2 * m + (2 * m + (2 * m +
        (n + (n + (n + (n + (n + (m + (m + (2 * m + (2 * m + ((2 * n + 3 * m + 1) +
        (2 ^ w - (h + 9 * n + 69 * m + 7)))))))))))))))))))) := by omega
    rw [hsum,
      Assn.free_add _ (m + n + 1),
      Assn.free_add _ m,
      Assn.free_add _ (50 * m + 4),
      Assn.free_add _ (m + 1),
      Assn.free_add _ m,
      Assn.free_add _ n,
      Assn.free_add _ (2 * m),
      Assn.free_add _ (2 * m),
      Assn.free_add _ (2 * m),
      Assn.free_add _ n,
      Assn.free_add _ n,
      Assn.free_add _ n,
      Assn.free_add _ n,
      Assn.free_add _ n,
      Assn.free_add _ m,
      Assn.free_add _ m,
      Assn.free_add _ (2 * m),
      Assn.free_add _ (2 * m),
      Assn.free_add _ (2 * n + 3 * m + 1)]
    have ha0 : h + (m + n + 1) = h + m + n + 1 := by omega
    have ha1 : h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m +
        n + n + n + n + n + m + m + 2 * m + 2 * m + (2 * n + 3 * m + 1) =
        h + 9 * n + 69 * m + 7 := by omega
    rw [ha0, ha1]
    simp only [Assn.free, mul_assoc]
  sep_apply hfree_all
  -- Compute all 18 pointer registers
  sep_step; subst horigA
  sep_step; subst hnetA
  sep_step; subst hchA
  sep_step; subst hcnA
  sep_step; subst hadjA
  sep_step; subst hheToA
  sep_step; subst hheEdgeA
  sep_step; subst hheNextA
  sep_step; subst hvisA
  sep_step; subst hvdA
  sep_step; subst hvcnA
  sep_step; subst hqA
  sep_step; subst htA
  sep_step; subst hec1A
  sep_step; subst hec2A
  sep_step; subst hcnvA
  sep_step; subst hcncA
  sep_step; subst hhSolver
  -- Call 1: group old edges by color
  have hcol_bd : ∀ e < m, x.c e ≤ x.k := hcol.1.1
  have hch_fit : h + m + n + 1 + m + (50 * m + 4) + (m + 1) < 2 ^ w := by omega
  have hcn_fit : h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m < 2 ^ w := by omega
  sep_step from (m, x.k, x.c)
  have hlb : LinkedBuckets (m + 1) m head next (colorChain m x.c 0) := by assumption
  -- Call 2: root all old trees and assign color nodes
  let rootArg : RootAllVal :=
    ⟨x.H, x.r, x.k, x.c, head, next,
     List.replicate (2 * m) 0, List.replicate (2 * m) 0, List.replicate (2 * m) 0,
     List.replicate n 0, List.replicate n 0, List.replicate m 0,
     List.replicate m 0, List.replicate m 0,
     List.replicate (2 * m) 0, List.replicate (2 * m) 0⟩
  have hr_len_2m : (List.replicate (2 * m) 0).length = 2 * m := List.length_replicate
  have hr_len_n : (List.replicate n 0).length = n := List.length_replicate
  have hr_len_m : (List.replicate m 0).length = m := List.length_replicate
  sep_step from rootArg
  have hcnAct : IsActiveColors x.H x.r x.c cnList := by assumption
  have hto_l : heTo.length = 2 * m := by assumption
  have hedge_l : heEdge.length = 2 * m := by assumption
  have hnxt_l : heNext.length = 2 * m := by assumption
  have hq_l : qBuf.length = n := by assumption
  have ht_l : tBuf.length = n := by assumption
  have hot_l : otBuf.length = m := by assumption
  have hec1_l : ec1.length = m := by assumption
  have hec2_l : ec2.length = m := by assumption
  have hcnv_l : cnVert.length = 2 * m := by assumption
  have hcnc_l : cnCost.length = 2 * m := by assumption
  have hot_spec : ∀ e < m, ¬ x.H.IsMeeting {x.r} e →
      otBuf.getD e 0 = Arboricity.Star.origTail x.H x.r x.c e := by assumption
  have hec_spec : ∀ e < m, x.c e ≠ 0 →
      ec1.getD e 0 = cnList.idxOf (edgeFst x.H e, x.c e) ∧
      ec2.getD e 0 = cnList.idxOf (edgeSnd x.H e, x.c e) := by assumption
  have hcn_spec : ∀ i (hi : i < cnList.length),
      cnVert.getD i 0 = (cnList[i]'hi).1 ∧
      cnCost.getD i 0 = colorCost x.H x.r x.c (cnList[i]'hi).2 (cnList[i]'hi).1 := by assumption
  -- Call 3: build Table 1 network encoding (reusing zeroed `visA` as `vNode`)
  have hnet_fit : h + m + n + 1 + m + (50 * m + 4) ≤ 2 ^ w := by omega
  let buildArg : BuildNetVal := ⟨x.H, x.r, x.k, x.c, cnList, ec1, ec2, cnVert, cnCost⟩
  sep_apply (show Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m)
      (List.replicate n 0) =
      Assn.free (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m) n from rfl)
  sep_step from buildArg
  have hvAct : IsActiveVerts x.H x.r vList := by assumption
  have hvmap : VNodeMap n vList vNode := by assumption
  have hN_enc_le : (scanNetwork x.H x.k x.r x.c vList cnList).encode.length ≤ 50 * m + 4 := by
    assumption
  -- Call 4: solve minimum-cost flow network via `solveNet`
  let S : StarNetwork x.H x.k x.r x.c := mkStarNetwork (k := x.k) hvAct hcnAct
  have hS_net : S.net = scanNetwork x.H x.k x.r x.c vList cnList := rfl
  have hhyps := lemma_3_1_solvesMinCostFlow_hyps hV hk1 hkm hcol S
  rw [hS_net] at hhyps
  have hws_le : 2 ^ (wordSize c' (scanNetwork x.H x.k x.r x.c vList cnList).encode + 1) + 2 ≤
      starSolverSpace c' m := two_pow_wordSize_scan_le (c' := c') hV hkm (by omega) hvAct hcnAct
  have hsol_fit : h + 9 * n + 69 * m + 7 +
      2 ^ (wordSize c' (scanNetwork x.H x.k x.r x.c vList cnList).encode + 1) + 2 ≤ 2 ^ w := by
    unfold starSpace starScratchSpace at hspace; omega
  have hh1 := hhyps.1
  have hh2 := hhyps.2.1
  have hh3 := hhyps.2.2.1
  have hh4 := hhyps.2.2.2
  sep_step from (h + m + n + 1 + m, scanNetwork x.H x.k x.r x.c vList cnList,
      h + 9 * n + 69 * m + 7)
  have hf_opt : (scanNetwork x.H x.k x.r x.c vList cnList).IsMinCostFlow f := by assumption
  have hh'_lo : h + 9 * n + 69 * m + 7 + 1 +
      (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length ≤ h' := by assumption
  have hh'_hi : h' ≤ h + 9 * n + 69 * m + 7 + 1 +
      2 ^ wordSize c' (scanNetwork x.H x.k x.r x.c vList cnList).encode := by assumption
  -- Collapse all scratch arrays `[h + 2m + n + 1, h + 9n + 69m + 7)` into one `Assn.block`
  have hcollapse :
      Assn.list (h + m + n + 1 + m) (scanNetwork x.H x.k x.r x.c vList cnList).encode *
      Assn.free (h + m + n + 1 + m + (scanNetwork x.H x.k x.r x.c vList cnList).encode.length)
        (50 * m + 4 - (scanNetwork x.H x.k x.r x.c vList cnList).encode.length) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4)) head *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1)) next *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n) heTo *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m) heEdge *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m) heNext *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m) vNode *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n) (List.replicate n 0) *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n) qBuf *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n) tBuf *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n) ec1 *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m) ec2 *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m) cnVert *
      Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m) cnCost *
      Assn.free (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m + 2 * m) (2 * n + 3 * m + 1) ≤
      Assn.block (h + 2 * m + n + 1) (8 * n + 67 * m + 6) := by
    have hvn_l : vNode.length = n := hvmap.1
    have hch_l : head.length = m + 1 := hlb.head_len
    have hcn_l : next.length = m := hlb.next_len
    have hb1 : Assn.list (h + m + n + 1 + m) (scanNetwork x.H x.k x.r x.c vList cnList).encode *
        Assn.free (h + m + n + 1 + m + (scanNetwork x.H x.k x.r x.c vList cnList).encode.length)
          (50 * m + 4 - (scanNetwork x.H x.k x.r x.c vList cnList).encode.length) ≤
        Assn.block (h + 2 * m + n + 1) (50 * m + 4) := by
      refine le_trans (Assn.mul_le_mul_of_le (list_to_block_le _ _) (free_to_block_le _ _)) ?_
      rw [show h + m + n + 1 + m = h + 2 * m + n + 1 by omega, ← Assn.block_add,
        show (scanNetwork x.H x.k x.r x.c vList cnList).encode.length +
          (50 * m + 4 - (scanNetwork x.H x.k x.r x.c vList cnList).encode.length) = 50 * m + 4 by omega]
    -- Chain remaining 16 blocks onto `hb1`
    have hmulL : ∀ {a l₁ a' l₂ : ℕ} {P : Assn} {xs : List ℕ},
        (P ≤ Assn.block a l₁) → xs.length = l₂ → a' = a + l₁ →
        (P * Assn.list a' xs ≤ Assn.block a (l₁ + l₂)) := by
      rintro a l₁ a' l₂ P xs h1 rfl rfl
      exact le_trans (Assn.mul_le_mul_of_le h1 (list_to_block_le _ _)) (by rw [Assn.block_add])
    have hmulF : ∀ {a l₁ a' l₂ : ℕ} {P : Assn},
        (P ≤ Assn.block a l₁) → a' = a + l₁ →
        (P * Assn.free a' l₂ ≤ Assn.block a (l₁ + l₂)) := by
      rintro a l₁ a' l₂ P h1 rfl
      exact le_trans (Assn.mul_le_mul_of_le h1 (free_to_block_le _ _)) (by rw [Assn.block_add])
    have hstep :
        Assn.list (h + m + n + 1 + m) (scanNetwork x.H x.k x.r x.c vList cnList).encode *
        Assn.free (h + m + n + 1 + m + (scanNetwork x.H x.k x.r x.c vList cnList).encode.length)
          (50 * m + 4 - (scanNetwork x.H x.k x.r x.c vList cnList).encode.length) *
        Assn.list (h + m + n + 1 + m + (50 * m + 4)) head *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1)) next *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m) (List.replicate n 0) *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n) heTo *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m) heEdge *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m) heNext *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m) vNode *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n) (List.replicate n 0) *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n) (List.replicate n 0) *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n) qBuf *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n) tBuf *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n) ec1 *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m) ec2 *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m) cnVert *
        Assn.list (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m) cnCost *
        Assn.free (h + m + n + 1 + m + (50 * m + 4) + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m + 2 * m) (2 * n + 3 * m + 1) ≤
        Assn.block (h + 2 * m + n + 1)
          (50 * m + 4 + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n + m + m + 2 * m + 2 * m + (2 * n + 3 * m + 1)) := by
      refine hmulF (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL (hmulL
        hb1
        hch_l (by omega))
        hcn_l (by omega))
        List.length_replicate (by omega))
        hto_l (by omega))
        hedge_l (by omega))
        hnxt_l (by omega))
        hvn_l (by omega))
        List.length_replicate (by omega))
        List.length_replicate (by omega))
        hq_l (by omega))
        ht_l (by omega))
        hec1_l (by omega))
        hec2_l (by omega))
        hcnv_l (by omega))
        hcnc_l (by omega))
        (by omega)
    simpa only [show 50 * m + 4 + (m + 1) + m + n + 2 * m + 2 * m + 2 * m + n + n + n + n + n +
        m + m + 2 * m + 2 * m + (2 * n + 3 * m + 1) = 8 * n + 67 * m + 6 by omega] using hstep
  sep_apply hcollapse
  have harcs_ge : 2 * m ≤ (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length := by
    rw [scanNetwork_arcs_length]; omega
  have harcs_le : (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length ≤ 8 * m :=
    scanNetwork_arcs_le hvAct hcnAct
  have hadm : (scanNetwork x.H x.k x.r x.c vList cnList).IsAdmissible := hhyps
  have hh'_lo' : h + starScratchSpace x.H.n x.H.m + 1 +
      (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length ≤ h' := by
    unfold starScratchSpace; omega
  have hh'_ub : h' ≤ h + starSpace c' n m := by
    unfold starSpace starScratchSpace
    have hpow : 2 ^ wordSize c' (scanNetwork x.H x.k x.r x.c vList cnList).encode ≤
        2 ^ (wordSize c' (scanNetwork x.H x.k x.r x.c vList cnList).encode + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  sep_step
  dsimp only [rootArg, buildArg, solveNetOverhead] at *
  sep_exists vList, cnList, f
  rw [show h + 9 * n + 69 * m + 7 + 1 = h + starScratchSpace x.H.n x.H.m + 1 by
    unfold starScratchSpace; omega]
  sep_entail

end Arboricity.Star
