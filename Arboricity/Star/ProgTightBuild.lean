module

public import Arboricity.Star.ProgTightMath

/-!
# Star insertion, Step 5 (edge-list builder): directed BFS edges

This file implements and verifies the linear-time edge-list builder for Step 5 of Theorem 3
(Section 3.5):

* `buildOldDirVertex`: for a single vertex `u < H.n`, appends `(u, otherEnd H e u)` for each old
  edge `e ∈ acceptedByTail H t u` into a pair buffer. Cost: `O(d_u + 1)`.
* `buildOldDirEdges`: loops `u = 0, …, n - 1` calling `buildOldDirVertex`, producing
  `oldDirPairs H r t`. Cost: `O(n + m + 1)`.
* `appendRejectedSources`: appends `(H.n, newEdgeOther H r e)` for each rejected edge
  `e ∈ rejectedList H t`. Cost: `O(|rejected| + 1)`.
* `buildTightBfsEdges`: calls `buildOldDirEdges` then `appendRejectedSources`, producing
  `tightBfsEdges H r t` (`≤ H.m` directed edges on `H.n + 1` vertices). Cost: `O(n + m + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-- Context for Step 5 (tight-set BFS). -/
structure TightCtx where
  H : Multigraph
  k : ℕ
  r : ℕ
  t : ℕ → Option ℕ

/-! ### Private separation-logic helpers -/

private theorem block_pair_step (a k cap : ℕ) (hk : k < cap) :
    Assn.block (a + (k + k)) (2 * (cap - k)) =
      ⨆ (x : ℕ) (y : ℕ), (a + (k + k) ↦ x) * (a + (k + k) + 1 ↦ y) *
        Assn.block (a + (k + 1 + (k + 1))) (2 * (cap - (k + 1))) := by
  have h1 : 2 * (cap - k) = 2 * (cap - (k + 1)) + 1 + 1 := by omega
  rw [h1, Assn.block_succ]
  refine iSup_congr fun x => ?_
  rw [Assn.block_succ, Assn.mul_iSup]
  refine iSup_congr fun y => ?_
  have ha1 : a + (k + k) + 1 + 1 = a + (k + 1 + (k + 1)) := by omega
  rw [ha1, mul_assoc]

private theorem list_edgeCells_concat (a : ℕ) (P : List (ℕ × ℕ)) (x y : ℕ) :
    Assn.list a (edgeCells P) * (a + (P.length + P.length) ↦ x) *
        (a + (P.length + P.length) + 1 ↦ y) =
      Assn.list a (edgeCells (P ++ [(x, y)])) := by
  have hlen : (edgeCells P).length = P.length + P.length := by
    rw [length_edgeCells_list]; omega
  have hcells : edgeCells (P ++ [(x, y)]) = edgeCells P ++ [x, y] := by
    simp [edgeCells]
  rw [hcells, Assn.list_append, hlen, Assn.list_cons, Assn.list_cons, Assn.list_nil,
    mul_one, mul_assoc]

private theorem adj_unfold (o b n : ℕ) (G : ℕ → List ℕ) :
    Assn.adj o b n G = Assn.list o (offsets n G) * Assn.list b (targets n G) := rfl

private theorem seq_unfold (a : ℕ) (l : List ℕ) :
    Assn.seq a l = (a ↦ l.length) * Assn.list (a + 1) l := rfl

private theorem edgeCells_getElem_even' {H : Multigraph} {e : ℕ} (he : e < H.m) :
    (edgeCells H.edges)[e + e]'(by rw [length_edgeCells_multigraph]; omega) = edgeFst H e := by
  have h2 : e + e = 2 * e := by omega
  simpa [h2] using edgeCells_getElem_even he

private theorem edgeCells_getElem_odd' {H : Multigraph} {e : ℕ} (he : e < H.m) :
    (edgeCells H.edges)[e + e + 1]'(by rw [length_edgeCells_multigraph]; omega) = edgeSnd H e := by
  have h2 : e + e + 1 = 2 * e + 1 := by omega
  simpa [h2] using edgeCells_getElem_odd he

/-! ### Part 1: `buildOldDirVertex` -/

/-- For one vertex `u`, appends directed old edges `(u, w)` (for `e ∈ acceptedByTail H t u` with
other endpoint `w ≠ r`) into the edge-pair buffer at `pairAddr`, updating `cnt`. -/
wram_def buildOldDirVertex (eAddr, accOffAddr, accTargAddr, u, r, pairAddr, cnt) {
  lo := mem[accOffAddr + u]
  hi := mem[accOffAddr + u + 1]
  deg := hi - lo
  for i in 0 .. deg {
    e := mem[accTargAddr + lo + i]
    u1 := mem[eAddr + (e + e)]
    v1 := mem[eAddr + (e + e) + 1]
    if u1 == u {
      if v1 == r {
        skip
      } else {
        mem[pairAddr + (cnt + cnt)] := u
        mem[pairAddr + (cnt + cnt) + 1] := v1
        cnt := cnt + 1
      }
    } else {
      if u1 == r {
        skip
      } else {
        mem[pairAddr + (cnt + cnt)] := u
        mem[pairAddr + (cnt + cnt) + 1] := u1
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

/-- Specification of `buildOldDirVertex`: named value `(ctx, prefixPairs, u, cap)`. -/
def buildOldDirVertexSpec (w : ℕ) : Spec (TightCtx × List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (ctx, P, u, cap) args =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (pairAddr : ℕ),
      ⌜args = [eAddr, accOffAddr, accTargAddr, u, ctx.r, pairAddr, P.length] ∧
        ctx.H.IsValid ∧ IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
        u < ctx.H.n ∧
        P.length + (acceptedByTail ctx.H ctx.t u).length ≤ cap ∧
        pairAddr + 2 * cap < 2 ^ w ∧
        eAddr + 2 * ctx.H.m < 2 ^ w ∧
        accTargAddr + start (acceptedByTail ctx.H ctx.t) ctx.H.n < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list pairAddr (edgeCells P) *
      Assn.block (pairAddr + (P.length + P.length)) (2 * (cap - P.length))
  post := fun (ctx, P, u, cap) args v =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (pairAddr : ℕ),
      let P' := P ++ oldDirPairsAt ctx.H ctx.r ctx.t u
      ⌜args = [eAddr, accOffAddr, accTargAddr, u, ctx.r, pairAddr, P.length] ∧
        v = P'.length⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list pairAddr (edgeCells P') *
      Assn.block (pairAddr + (P'.length + P'.length)) (2 * (cap - P'.length))

/-- Explicit cost proof for `buildOldDirVertex`: `75 * d_u + 45` steps. -/
theorem buildOldDirVertex_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some buildOldDirVertex) :
    Meets w p fn ((buildOldDirVertexSpec w).withCost fun x _ =>
      75 * (acceptedByTail x.1.H x.1.t x.2.2.1).length + 45) := by
  sep_enter ⟨ctx, P, u, cap⟩ with hV ht hu hcap hpair hew htarg
  set G := acceptedByTail ctx.H ctx.t
  set L := G u
  sep_apply adj_unfold accOffAddr accTargAddr ctx.H.n G
  have hlo_len := length_offsets ctx.H.n G
  have hO0 : (offsets ctx.H.n G)[u]'(by omega) = start G u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega)]
  have hO1 : (offsets ctx.H.n G)[u + 1]'(by omega) = start G u + L.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega), start_succ]
  have hsub_deg : start G u + L.length - start G u = L.length := by omega
  sep_step
  rw [hO0] at hlo; subst hlo
  sep_step
  rw [hO1] at hhi; subst hhi
  sep_step
  rw [hsub_deg] at hdeg; subst hdeg
  have h0eq : P = P ++ oldDirPairsOf ctx.H ctx.r u (L.take 0) := by
    simp [oldDirPairsOf]
  have h0len : P.length = (P ++ oldDirPairsOf ctx.H ctx.r u (L.take 0)).length :=
    congrArg List.length h0eq
  sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells h0eq))
  sep_apply (show Assn.block (pairAddr + (P.length + P.length)) (2 * (cap - P.length)) =
      Assn.block (pairAddr + ((P ++ oldDirPairsOf ctx.H ctx.r u (L.take 0)).length +
        (P ++ oldDirPairsOf ctx.H ctx.r u (L.take 0)).length))
        (2 * (cap - (P ++ oldDirPairsOf ctx.H ctx.r u (L.take 0)).length)) by
      rw [← h0len])
  sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
      let cur := P ++ oldDirPairsOf ctx.H ctx.r u (L.take i)
      ⟨[eAddr, accOffAddr, accTargAddr, u, ctx.r, pairAddr, cur.length,
        start G u, start G u + L.length, L.length, i, tmp.1, tmp.2.1, tmp.2.2],
       i ≤ L.length,
       65 * (L.length - i) + 10,
       [Assn.list eAddr (edgeCells ctx.H.edges),
        Assn.list accOffAddr (offsets ctx.H.n G),
        Assn.list accTargAddr (targets ctx.H.n G),
        Assn.list pairAddr (edgeCells cur),
        Assn.block (pairAddr + (cur.length + cur.length)) (2 * (cap - cur.length))]⟩)
    with ⟨e0, u10, v10⟩
  · set cur := P ++ oldDirPairsOf ctx.H ctx.r u (L.take i)
    have hlt_T := length_targets ctx.H.n G
    have hstart_le : start G u + L.length ≤ start G ctx.H.n := by
      rw [← start_succ]; exact start_mono G (by omega)
    have hT : (targets ctx.H.n G)[start G u + i]'(by omega) = L.getD i 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hhi]
    set curE := L.getD i 0
    have he_mem : curE ∈ L := by
      dsimp only [curE]; rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have he_lt : curE < ctx.H.m := List.mem_range.mp (List.mem_filter.mp he_mem).1
    have hcells_len : (edgeCells ctx.H.edges).length = 2 * ctx.H.m :=
      length_edgeCells_multigraph ctx.H
    have hev := edgeCells_getElem_even' he_lt
    have hod := edgeCells_getElem_odd' he_lt
    have hcur_le : cur.length < cap := by
      have h1 := length_oldDirPairsOf_le ctx.H ctx.r u (L.take i)
      have h2 : (L.take i).length = i := List.length_take_of_le (by omega)
      simp only [cur, List.length_append]
      omega
    have hstep_eq := oldDirPairsOf_take_succ ctx.H ctx.r u L hhi
    sep_step
    rw [hT] at he; subst he
    sep_step
    rw [hev] at hu1; subst hu1
    sep_step
    rw [hod] at hv1; subst hv1
    sep_step
    · -- branch edgeFst = u: otherEnd H curE u = edgeSnd H curE
      have hoth : otherEnd ctx.H curE u = edgeSnd ctx.H curE := by
        unfold otherEnd; rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      sep_step
      · -- edgeSnd = r
        have hwr : otherEnd ctx.H curE u = ctx.r := hoth.trans hcond_1
        have hcur_next : P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1)) = cur := by
          dsimp only [cur]; rw [hstep_eq]; dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd hwr h)]
        sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells hcur_next.symm))
        sep_apply (show Assn.block (pairAddr + (cur.length + cur.length)) (2 * (cap - cur.length)) =
            Assn.block (pairAddr + ((P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length +
              (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length))
              (2 * (cap - (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length)) by
            rw [hcur_next])
        sep_run
        exact congrArg List.length hcur_next.symm
      · -- edgeSnd ≠ r
        have hwr : otherEnd ctx.H curE u ≠ ctx.r := by
          rw [hoth]; exact hcond_1
        have hcur_next : P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1)) = cur ++ [(u, edgeSnd ctx.H curE)] := by
          dsimp only [cur]; rw [hstep_eq]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h => absurd h hwr), hoth, List.append_assoc]
        have hlen_next : (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length = cur.length + 1 := by
          rw [hcur_next, List.length_append, List.length_singleton]
        sep_apply block_pair_step pairAddr cur.length cap hcur_le
        sep_step; sep_step
        sep_apply list_edgeCells_concat pairAddr cur u (edgeSnd ctx.H curE)
        sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells hcur_next.symm))
        sep_apply (show Assn.block (pairAddr + (cur.length + 1 + (cur.length + 1))) (2 * (cap - (cur.length + 1))) =
            Assn.block (pairAddr + ((P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length +
              (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length))
              (2 * (cap - (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length)) by
            rw [hlen_next])
        sep_run
    · -- branch edgeFst ≠ u: otherEnd H curE u = edgeFst H curE
      have hoth : otherEnd ctx.H curE u = edgeFst ctx.H curE := by
        unfold otherEnd
        rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      sep_step
      · -- edgeFst = r
        have hwr : otherEnd ctx.H curE u = ctx.r := hoth.trans hcond_1
        have hcur_next : P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1)) = cur := by
          dsimp only [cur]; rw [hstep_eq]; dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd hwr h)]
        sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells hcur_next.symm))
        sep_apply (show Assn.block (pairAddr + (cur.length + cur.length)) (2 * (cap - cur.length)) =
            Assn.block (pairAddr + ((P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length +
              (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length))
              (2 * (cap - (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length)) by
            rw [hcur_next])
        sep_run
        exact congrArg List.length hcur_next.symm
      · -- edgeFst ≠ r
        have hwr : otherEnd ctx.H curE u ≠ ctx.r := by
          rw [hoth]; exact hcond_1
        have hcur_next : P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1)) = cur ++ [(u, edgeFst ctx.H curE)] := by
          dsimp only [cur]; rw [hstep_eq]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h => absurd h hwr), hoth, List.append_assoc]
        have hlen_next : (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length = cur.length + 1 := by
          rw [hcur_next, List.length_append, List.length_singleton]
        sep_apply block_pair_step pairAddr cur.length cap hcur_le
        sep_step; sep_step
        sep_apply list_edgeCells_concat pairAddr cur u (edgeFst ctx.H curE)
        sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells hcur_next.symm))
        sep_apply (show Assn.block (pairAddr + (cur.length + 1 + (cur.length + 1))) (2 * (cap - (cur.length + 1))) =
            Assn.block (pairAddr + ((P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length +
              (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length))
              (2 * (cap - (P ++ oldDirPairsOf ctx.H ctx.r u (L.take (i + 1))).length)) by
            rw [hlen_next])
        sep_run
  · rw [List.take_length]
    sep_apply (adj_unfold accOffAddr accTargAddr ctx.H.n G).symm
    sep_run
    dsimp only [oldDirPairsAt, L, G]
    sep_entail

/-! ### Part 2: `buildOldDirEdges` -/

/-- Builds `oldDirPairs H r t` into `pairAddr` by calling `vtxP` (`buildOldDirVertex`) for each
vertex `u = 0, …, n - 1`. -/
wram_def buildOldDirEdges (vtxP : ℕ) (eAddr, accOffAddr, accTargAddr, n, r, pairAddr) {
  cnt := 0
  for u in 0 .. n {
    cnt := vtxP(eAddr, accOffAddr, accTargAddr, u, r, pairAddr, cnt)
  }
  return cnt
}

/-- Specification of `buildOldDirEdges`: named value `ctx`. -/
def buildOldDirEdgesSpec (w : ℕ) : Spec TightCtx where
  pre := fun ctx args =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (pairAddr : ℕ),
      ⌜args = [eAddr, accOffAddr, accTargAddr, ctx.H.n, ctx.r, pairAddr] ∧
        ctx.H.IsValid ∧ IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
        pairAddr + 2 * ctx.H.m < 2 ^ w ∧
        eAddr + 2 * ctx.H.m < 2 ^ w ∧
        accTargAddr + start (acceptedByTail ctx.H ctx.t) ctx.H.n < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.block pairAddr (2 * ctx.H.m)
  post := fun ctx args v =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (pairAddr : ℕ),
      let P := oldDirPairs ctx.H ctx.r ctx.t
      ⌜args = [eAddr, accOffAddr, accTargAddr, ctx.H.n, ctx.r, pairAddr] ∧
        v = P.length⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.list pairAddr (edgeCells P) *
      Assn.block (pairAddr + (P.length + P.length)) (2 * (ctx.H.m - P.length))

private theorem start_acceptedByTail_le_m {H : Multigraph} (hV : H.IsValid) {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) :
    start (acceptedByTail H t) H.n ≤ H.m := by
  have hfit : ∀ p ∈ acceptedPairs H t, p.1 < H.n := by
    rintro ⟨v, e⟩ hp
    rw [mem_acceptedPairs_iff] at hp
    have hm := (ht.2.1 e hp.1 v hp.2).1
    rw [isMeeting_singleton_iff_of_lt hp.1] at hm
    rcases hm with h | h
    · rw [← h]; exact edgeFst_lt hV hp.1
    · rw [← h]; exact edgeSnd_lt hV hp.1
  rw [start_acceptedByTail_eq hfit]
  have := length_acceptedPairs_add_rejectedList H t
  omega

/-- Explicit cost proof for `buildOldDirEdges`: `75 * m + 65 * n + 45` steps. -/
theorem buildOldDirEdges_meets {w : ℕ} {p : Program} {fn vtxP : ℕ}
    (hp : p.procs[fn]? = some (buildOldDirEdges vtxP))
    (hvtx : Meets w p vtxP ((buildOldDirVertexSpec w).withCost fun x _ =>
      75 * (acceptedByTail x.1.H x.1.t x.2.2.1).length + 45)) :
    Meets w p fn ((buildOldDirEdgesSpec w).withCost fun ctx _ =>
      75 * ctx.H.m + 65 * ctx.H.n + 45) := by
  sep_enter ctx with hV ht hpair hew htarg hw1
  set G := acceptedByTail ctx.H ctx.t
  have hstart_le : start G ctx.H.n ≤ ctx.H.m := start_acceptedByTail_le_m hV ht
  sep_step
  have h0pair : Assn.block pairAddr (2 * ctx.H.m) =
      Assn.list pairAddr (edgeCells (oldDirPairsPrefix ctx.H ctx.r ctx.t 0)) *
      Assn.block (pairAddr + ((oldDirPairsPrefix ctx.H ctx.r ctx.t 0).length +
        (oldDirPairsPrefix ctx.H ctx.r ctx.t 0).length))
        (2 * (ctx.H.m - (oldDirPairsPrefix ctx.H ctx.r ctx.t 0).length)) := by
    simp [oldDirPairsPrefix, edgeCells]
  sep_apply h0pair
  sep_for (fun u =>
      let P := oldDirPairsPrefix ctx.H ctx.r ctx.t u
      ⟨[eAddr, accOffAddr, accTargAddr, ctx.H.n, ctx.r, pairAddr, P.length, u],
       u ≤ ctx.H.n,
       75 * (start G ctx.H.n - start G u) + 55 * (ctx.H.n - u) + 10,
       [Assn.list eAddr (edgeCells ctx.H.edges),
        Assn.adj accOffAddr accTargAddr ctx.H.n G,
        Assn.list pairAddr (edgeCells P),
        Assn.block (pairAddr + (P.length + P.length)) (2 * (ctx.H.m - P.length))]⟩)
  · have hP_le : (oldDirPairsPrefix ctx.H ctx.r ctx.t u).length ≤ start G u :=
      length_oldDirPairsPrefix_le ctx.H ctx.r ctx.t u
    have hsucc_le : start G u + (G u).length ≤ start G ctx.H.n := by
      rw [← start_succ]; exact start_mono G (by omega)
    have hcap : (oldDirPairsPrefix ctx.H ctx.r ctx.t u).length + (G u).length ≤ ctx.H.m := by
      omega
    sep_step from (ctx, oldDirPairsPrefix ctx.H ctx.r ctx.t u, u, ctx.H.m)
    · rw [oldDirPairsPrefix_succ]
    · rw [oldDirPairsPrefix_succ]
      sep_entail
      rw [start_succ]
      dsimp only [G] at *
      omega
    · rw [oldDirPairsPrefix_succ]; exact h
  · sep_run
    dsimp only [oldDirPairs]
    sep_entail

/-! ### Part 3: `appendRejectedSources` -/

/-- Appends `(H.n, newEdgeOther H r e)` for each rejected edge `e ∈ rejectedList H t` into the
edge-pair buffer at `pairAddr`, updating `cnt`. -/
wram_def appendRejectedSources (eAddr, rejAddr, n, r, pairAddr, cnt) {
  rejLen := mem[rejAddr]
  for i in 0 .. rejLen {
    e := mem[rejAddr + 1 + i]
    u1 := mem[eAddr + (e + e)]
    v1 := mem[eAddr + (e + e) + 1]
    if u1 == r {
      mem[pairAddr + (cnt + cnt)] := n
      mem[pairAddr + (cnt + cnt) + 1] := v1
      cnt := cnt + 1
    } else {
      mem[pairAddr + (cnt + cnt)] := n
      mem[pairAddr + (cnt + cnt) + 1] := u1
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Specification of `appendRejectedSources`: named value `(ctx, prefixPairs, cap)`. -/
def appendRejectedSourcesSpec (w : ℕ) : Spec (TightCtx × List (ℕ × ℕ) × ℕ) where
  pre := fun (ctx, P, cap) args =>
    ⨆ (eAddr : ℕ) (rejAddr : ℕ) (pairAddr : ℕ),
      ⌜args = [eAddr, rejAddr, ctx.H.n, ctx.r, pairAddr, P.length] ∧
        ctx.H.IsValid ∧ IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
        P.length + (rejectedList ctx.H ctx.t).length ≤ cap ∧
        pairAddr + 2 * cap < 2 ^ w ∧
        eAddr + 2 * ctx.H.m < 2 ^ w ∧
        ctx.H.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.seq rejAddr (rejectedList ctx.H ctx.t) *
      Assn.list pairAddr (edgeCells P) *
      Assn.block (pairAddr + (P.length + P.length)) (2 * (cap - P.length))
  post := fun (ctx, P, cap) args v =>
    ⨆ (eAddr : ℕ) (rejAddr : ℕ) (pairAddr : ℕ),
      let P' := P ++ rejSourcePairs ctx.H ctx.r ctx.t
      ⌜args = [eAddr, rejAddr, ctx.H.n, ctx.r, pairAddr, P.length] ∧
        v = P'.length⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.seq rejAddr (rejectedList ctx.H ctx.t) *
      Assn.list pairAddr (edgeCells P') *
      Assn.block (pairAddr + (P'.length + P'.length)) (2 * (cap - P'.length))

/-- Explicit cost proof for `appendRejectedSources`: `70 * |rejected| + 45` steps. -/
theorem appendRejectedSources_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some appendRejectedSources) :
    Meets w p fn ((appendRejectedSourcesSpec w).withCost fun x _ =>
      70 * (rejectedList x.1.H x.1.t).length + 45) := by
  sep_enter ⟨ctx, P, cap⟩ with hV ht hcap hpair hew hnw hw1
  set R := rejectedList ctx.H ctx.t
  sep_apply seq_unfold rejAddr R
  sep_step
  have h0eq : P = P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t 0 := by
    simp [rejSourcePairsPrefix]
  have h0len : P.length = (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t 0).length :=
    congrArg List.length h0eq
  sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells h0eq))
  sep_apply (show Assn.block (pairAddr + (P.length + P.length)) (2 * (cap - P.length)) =
      Assn.block (pairAddr + ((P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t 0).length +
        (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t 0).length))
        (2 * (cap - (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t 0).length)) by
      rw [← h0len])
  sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
      let cur := P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t i
      ⟨[eAddr, rejAddr, ctx.H.n, ctx.r, pairAddr, cur.length, R.length, i, tmp.1, tmp.2.1, tmp.2.2],
       i ≤ R.length,
       55 * (R.length - i) + 10,
       [Assn.list eAddr (edgeCells ctx.H.edges),
        (rejAddr ↦ R.length),
        Assn.list (rejAddr + 1) R,
        Assn.list pairAddr (edgeCells cur),
        Assn.block (pairAddr + (cur.length + cur.length)) (2 * (cap - cur.length))]⟩)
    with ⟨e0, u10, v10⟩
  · set cur := P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t i
    have hR_get : R[i]'hhi = R.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
    set curE := R.getD i 0
    have he_mem : curE ∈ R := by
      rw [← hR_get]; exact List.getElem_mem hhi
    have he_lt : curE < ctx.H.m := List.mem_range.mp (List.mem_filter.mp he_mem).1
    have hcells_len : (edgeCells ctx.H.edges).length = 2 * ctx.H.m :=
      length_edgeCells_multigraph ctx.H
    have hev := edgeCells_getElem_even' he_lt
    have hod := edgeCells_getElem_odd' he_lt
    have hcur_le : cur.length < cap := by
      have hlen_pre : (rejSourcePairsPrefix ctx.H ctx.r ctx.t i).length = i := by
        unfold rejSourcePairsPrefix
        rw [List.length_map, List.length_take_of_le (show i ≤ (rejectedList ctx.H ctx.t).length by omega)]
      simp only [cur, List.length_append, hlen_pre]
      omega
    have hstep_eq := rejSourcePairsPrefix_succ ctx.H ctx.r ctx.t hhi
    sep_step
    rw [hR_get]
    sep_step
    rw [hev] at hu1; subst hu1
    sep_step
    rw [hod] at hv1; subst hv1
    sep_step
    · -- edgeFst = r: newEdgeOther H r curE = edgeSnd H curE
      have hoth : newEdgeOther ctx.H ctx.r curE = edgeSnd ctx.H curE := by
        unfold newEdgeOther
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hcur_next : P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1) =
          cur ++ [(ctx.H.n, edgeSnd ctx.H curE)] := by
        dsimp only [cur]; rw [hstep_eq, ← hoth, List.append_assoc]
      have hlen_next : (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length = cur.length + 1 := by
        rw [hcur_next, List.length_append, List.length_singleton]
      sep_apply block_pair_step pairAddr cur.length cap hcur_le
      sep_step; sep_step
      sep_apply list_edgeCells_concat pairAddr cur ctx.H.n (edgeSnd ctx.H curE)
      sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells hcur_next.symm))
      sep_apply (show Assn.block (pairAddr + (cur.length + 1 + (cur.length + 1))) (2 * (cap - (cur.length + 1))) =
          Assn.block (pairAddr + ((P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length +
            (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length))
            (2 * (cap - (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length)) by
          rw [hlen_next])
      sep_run
    · -- edgeFst ≠ r: newEdgeOther H r curE = edgeFst H curE
      have hoth : newEdgeOther ctx.H ctx.r curE = edgeFst ctx.H curE := by
        unfold newEdgeOther
        rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hcur_next : P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1) =
          cur ++ [(ctx.H.n, edgeFst ctx.H curE)] := by
        dsimp only [cur]; rw [hstep_eq, ← hoth, List.append_assoc]
      have hlen_next : (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length = cur.length + 1 := by
        rw [hcur_next, List.length_append, List.length_singleton]
      sep_apply block_pair_step pairAddr cur.length cap hcur_le
      sep_step; sep_step
      sep_apply list_edgeCells_concat pairAddr cur ctx.H.n (edgeFst ctx.H curE)
      sep_apply (congrArg (Assn.list pairAddr) (congrArg edgeCells hcur_next.symm))
      sep_apply (show Assn.block (pairAddr + (cur.length + 1 + (cur.length + 1))) (2 * (cap - (cur.length + 1))) =
          Assn.block (pairAddr + ((P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length +
            (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length))
            (2 * (cap - (P ++ rejSourcePairsPrefix ctx.H ctx.r ctx.t (i + 1)).length)) by
          rw [hlen_next])
      sep_run
  · rw [rejSourcePairsPrefix_end]
    sep_apply (seq_unfold rejAddr R).symm
    sep_run

/-! ### Part 4: `buildTightBfsEdges` -/

/-- Builds the complete directed BFS edge list `tightBfsEdges H r t` into `pairAddr`. -/
wram_def buildTightBfsEdges (oldP rejP : ℕ) (eAddr, accOffAddr, accTargAddr, rejAddr, n, r, pairAddr) {
  cnt := oldP(eAddr, accOffAddr, accTargAddr, n, r, pairAddr)
  cnt := rejP(eAddr, rejAddr, n, r, pairAddr, cnt)
  return cnt
}

/-- Specification of `buildTightBfsEdges`: named value `ctx`. -/
def buildTightBfsEdgesSpec (w : ℕ) : Spec TightCtx where
  pre := fun ctx args =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (rejAddr : ℕ) (pairAddr : ℕ),
      ⌜args = [eAddr, accOffAddr, accTargAddr, rejAddr, ctx.H.n, ctx.r, pairAddr] ∧
        ctx.H.IsValid ∧ IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
        pairAddr + 2 * ctx.H.m < 2 ^ w ∧
        eAddr + 2 * ctx.H.m < 2 ^ w ∧
        accTargAddr + start (acceptedByTail ctx.H ctx.t) ctx.H.n < 2 ^ w ∧
        ctx.H.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.seq rejAddr (rejectedList ctx.H ctx.t) *
      Assn.block pairAddr (2 * ctx.H.m)
  post := fun ctx args v =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (rejAddr : ℕ) (pairAddr : ℕ),
      let E := tightBfsEdges ctx.H ctx.r ctx.t
      ⌜args = [eAddr, accOffAddr, accTargAddr, rejAddr, ctx.H.n, ctx.r, pairAddr] ∧
        v = E.length⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.seq rejAddr (rejectedList ctx.H ctx.t) *
      Assn.list pairAddr (edgeCells E) *
      Assn.block (pairAddr + (E.length + E.length)) (2 * (ctx.H.m - E.length))

/-- Explicit cost proof for `buildTightBfsEdges`: `150 * m + 65 * n + 150` steps. -/
theorem buildTightBfsEdges_meets {w : ℕ} {p : Program} {fn oldP rejP : ℕ}
    (hp : p.procs[fn]? = some (buildTightBfsEdges oldP rejP))
    (hold : Meets w p oldP ((buildOldDirEdgesSpec w).withCost fun ctx _ =>
      75 * ctx.H.m + 65 * ctx.H.n + 45))
    (hrej : Meets w p rejP ((appendRejectedSourcesSpec w).withCost fun x _ =>
      70 * (rejectedList x.1.H x.1.t).length + 45)) :
    Meets w p fn ((buildTightBfsEdgesSpec w).withCost fun ctx _ =>
      150 * ctx.H.m + 65 * ctx.H.n + 150) := by
  sep_enter ctx with hV ht hpair hew htarg hnw hw1
  have h1 := length_oldDirPairs_le hV ht
  have h2 := length_acceptedPairs_add_rejectedList ctx.H ctx.t
  have hcap : (oldDirPairs ctx.H ctx.r ctx.t).length + (rejectedList ctx.H ctx.t).length ≤ ctx.H.m := by
    omega
  sep_step from ctx
  subst cnt
  sep_step from (ctx, oldDirPairs ctx.H ctx.r ctx.t, ctx.H.m)
  subst cnt
  sep_run
  dsimp only [tightBfsEdges]
  sep_entail

end Arboricity.Star
