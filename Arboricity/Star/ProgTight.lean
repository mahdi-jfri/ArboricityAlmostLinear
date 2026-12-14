module

public import Arboricity.Star.ProgTightBuild
public import WordRAM.Std.Array

/-!
# Star insertion, Step 5 (program): BFS for `R` and `S = R ∪ {r}`

This file implements and verifies Step 5 of Theorem 3 (Section 3.5):
breadth-first search from the endpoints other than `r` of the rejected edges along outgoing old
edges, returning `S = R ∪ {r}` as a duplicate-free sequence (`Assn.seq`) and certifying both
`R = reachableSet H r t` and `S = tightSet H r t`, in `O(n + m)` time.

* `collectTightSet`: scans BFS distances `D[0 .. n - 1]` and collects every vertex `v < n` with
  `D[v] < n + 1 ∨ v = r` into `Assn.seq sOutAddr (tightListOfDist n r D)`. Cost: `O(n + 1)`.
* `findTightSet`: builds `tightBfsEdges H r t` via `buildTightBfsEdges`, constructs adjacency
  arrays on `n + 1` vertices via `WordRAM.Std.adjBuild`, runs `WordRAM.Std.bfs` from super-source
  `n`, and collects `S` via `collectTightSet`. Cost: `O(n + m + 1)`.
* `tightMod`: `Module String` bundling Step 5's procedures (calling `fill`, `adjBuild`, `bfs`),
  together with determinism (`tightMod_noRand`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Private separation-logic helpers -/

private theorem block_out_head (a n : ℕ) :
    Assn.block a (n + 1) = ⨆ (y : ℕ), (a ↦ y) * Assn.block (a + 1) n :=
  Assn.block_succ a n

private theorem block_seq_step (a k n : ℕ) (hk : k < n) :
    Assn.block (a + (1 + k)) (n - k) =
      ⨆ (y : ℕ), (a + (1 + k) ↦ y) * Assn.block (a + (1 + (k + 1))) (n - (k + 1)) := by
  have h1 : n - k = (n - (k + 1)) + 1 := by omega
  rw [h1, Assn.block_succ]
  refine iSup_congr fun y => ?_
  have ha : a + (1 + k) + 1 = a + (1 + (k + 1)) := by omega
  rw [ha]

private theorem list_seq_concat (a : ℕ) (l : List ℕ) (x : ℕ) :
    Assn.list (a + 1) l * (a + (1 + l.length) ↦ x) = Assn.list (a + 1) (l ++ [x]) := by
  rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one]
  have ha : a + 1 + l.length = a + (1 + l.length) := by omega
  rw [ha]

private theorem list_replicate_zero_eq_tank (a n : ℕ) :
    Assn.list a (List.replicate n 0) = Assn.tank a (n + 0) * $ (-(n : ℤ)) := by
  simp only [Assn.tank, Assn.free, Nat.add_zero, mul_assoc, ← Assn.credits_add, add_neg_cancel,
    Assn.credits_zero, mul_one]

/-- Scratch space needed by `findTightSet`: `3 * n + 3 * m + 4` cells. -/
def tightScratchSize (n m : ℕ) : ℕ := 3 * n + 3 * m + 4

private theorem scratch_split (a n m : ℕ) :
    Assn.block a (tightScratchSize n m) =
      Assn.block a (2 * m) *
      Assn.block (a + (m + m)) (n + 2 + m) *
      Assn.block (a + (m + m) + n + 2 + m) ((n + 1) + (n + 1)) := by
  have h1 : tightScratchSize n m = (2 * m + (n + 2 + m)) + ((n + 1) + (n + 1)) := by
    unfold tightScratchSize; omega
  rw [h1, Assn.block_add, Assn.block_add]
  have ha1 : a + 2 * m = a + (m + m) := by omega
  have ha2 : a + (2 * m + (n + 2 + m)) = a + (m + m) + n + 2 + m := by omega
  rw [ha1, ha2]

private theorem adj_block_split (a n m totE : ℕ) (h : totE ≤ m) :
    Assn.block a (n + 2 + m) =
      ⨆ (ys : List ℕ), ⌜ys.length = n + 2 + totE⌝ * Assn.list a ys *
        Assn.block (a + (n + 2 + totE)) (m - totE) := by
  have h1 : n + 2 + m = (n + 2 + totE) + (m - totE) := by omega
  rw [h1, Assn.block_add]
  change (⨆ (ys : List ℕ), ⌜ys.length = n + 2 + totE⌝ * Assn.list a ys) *
      Assn.block (a + (n + 2 + totE)) (m - totE) = _
  rw [Assn.iSup_mul]

private theorem bfs_block_unfold (a n : ℕ) :
    Assn.block a ((n + 1) + (n + 1)) =
      ⨆ (zs : List ℕ), ⌜zs.length = (n + 1) + (n + 1)⌝ * Assn.list a zs := rfl

private theorem edgeCells_and_tail_le_block (a m : ℕ) {E : List (ℕ × ℕ)} (hE : E.length ≤ m) :
    Assn.list a (edgeCells E) *
        Assn.block (a + (E.length + E.length)) (2 * (m - E.length)) ≤
      Assn.block a (2 * m) := by
  have hlen : (edgeCells E).length = E.length + E.length := by
    rw [length_edgeCells_list]; omega
  have h2 : 2 * m = (edgeCells E).length + 2 * (m - E.length) := by omega
  conv_rhs => rw [h2, Assn.block_add, hlen]
  exact mul_le_mul_left (Assn.list_le_block hlen) _

private theorem adj_and_tail_le_block (a n m : ℕ) {E : List (ℕ × ℕ)}
    (hE : E.length ≤ m) (hfit : ∀ x ∈ E, x.1 < n + 1) :
    Assn.adj a (a + (n + 1) + 1) (n + 1) (adjOf E) *
        Assn.block (a + (n + 2 + E.length)) (m - E.length) ≤
      Assn.block a (n + 2 + m) := by
  have hstart : start (adjOf E) (n + 1) = E.length := start_adjOf_eq hfit
  have hlo : (offsets (n + 1) (adjOf E)).length = n + 2 := length_offsets (n + 1) (adjOf E)
  have hlt : (targets (n + 1) (adjOf E)).length = E.length := by
    rw [length_targets, hstart]
  have hsum : n + 2 + m = (n + 2 + E.length) + (m - E.length) := by omega
  have ha1 : a + (n + 1) + 1 = a + (n + 2) := by omega
  have h1 : Assn.list a (offsets (n + 1) (adjOf E)) ≤ Assn.block a (n + 2) :=
    Assn.list_le_block hlo
  have h2 : Assn.list (a + (n + 2)) (targets (n + 1) (adjOf E)) ≤
      Assn.block (a + (n + 2)) E.length :=
    Assn.list_le_block hlt
  have h12 : Assn.list a (offsets (n + 1) (adjOf E)) *
      Assn.list (a + (n + 2)) (targets (n + 1) (adjOf E)) ≤
      Assn.block a (n + 2) * Assn.block (a + (n + 2)) E.length :=
    le_trans (mul_le_mul_left h1 _) (mul_le_mul_right h2 _)
  have hblk : Assn.block a (n + 2) * Assn.block (a + (n + 2)) E.length =
      Assn.block a (n + 2 + E.length) := (Assn.block_add a (n + 2) E.length).symm
  calc Assn.adj a (a + (n + 1) + 1) (n + 1) (adjOf E) *
          Assn.block (a + (n + 2 + E.length)) (m - E.length)
      = Assn.list a (offsets (n + 1) (adjOf E)) *
          Assn.list (a + (n + 2)) (targets (n + 1) (adjOf E)) *
          Assn.block (a + (n + 2 + E.length)) (m - E.length) := by
        rw [Assn.adj, ha1]
    _ ≤ Assn.block a (n + 2 + E.length) *
          Assn.block (a + (n + 2 + E.length)) (m - E.length) := by
        rw [← hblk]; exact mul_le_mul_left h12 _
    _ = Assn.block a (n + 2 + m) := by
        rw [← Assn.block_add, ← hsum]

private theorem dists_and_q_le_block (a n : ℕ) {D : List ℕ} (hD : D.length = n + 1) :
    Assn.list a D * Assn.block (a + (n + 1)) (n + 1) ≤
      Assn.block a ((n + 1) + (n + 1)) := by
  conv_rhs => rw [Assn.block_add]
  exact mul_le_mul_left (Assn.list_le_block hD) _

private theorem tank_zero_eq_one (a : ℕ) : Assn.tank a 0 = 1 := by
  simp [Assn.tank]

/-! ### Part 1: `collectTightSet` -/

/-- Scans BFS distances `D[0 .. n - 1]` at `distAddr` and writes the vertices `v < n` with
`D[v] < n + 1 ∨ v = r` as `Assn.seq sOutAddr (tightListOfDist n r D)`, returning its length. -/
wram_def collectTightSet (distAddr, n, r, sOutAddr) {
  cnt := 0
  for v in 0 .. n {
    d := mem[distAddr + v]
    if d < n + 1 {
      mem[sOutAddr + 1 + cnt] := v
      cnt := cnt + 1
    } else {
      if v == r {
        mem[sOutAddr + 1 + cnt] := v
        cnt := cnt + 1
      } else {
        skip
      }
    }
  }
  mem[sOutAddr] := cnt
  return cnt
}

/-- Specification of `collectTightSet`: named value `(n, r, D)`. -/
def collectTightSetSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (n, r, D) args =>
    ⨆ (distAddr : ℕ) (sOutAddr : ℕ),
      ⌜args = [distAddr, n, r, sOutAddr] ∧
        D.length = n + 1 ∧
        n + 1 < 2 ^ w ∧
        sOutAddr + n + 1 < 2 ^ w ∧
        distAddr + n + 1 < 2 ^ w⌝ *
      Assn.list distAddr D *
      Assn.block sOutAddr (n + 1)
  post := fun (n, r, D) args v =>
    ⨆ (distAddr : ℕ) (sOutAddr : ℕ),
      let S := tightListOfDist n r D
      ⌜args = [distAddr, n, r, sOutAddr] ∧ v = S.length⌝ *
      Assn.list distAddr D *
      Assn.seq sOutAddr S *
      Assn.block (sOutAddr + (1 + S.length)) (n - S.length)

/-- Explicit cost proof for `collectTightSet`: `55 * n + 40` steps. -/
theorem collectTightSet_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some collectTightSet) :
    Meets w p fn ((collectTightSetSpec w).withCost fun x _ => 55 * x.1 + 40) := by
  sep_enter ⟨n, r, D⟩ with hDlen hnw hsout hdist
  have hw1 : 1 < 2 ^ w := by omega
  sep_step
  sep_apply block_out_head sOutAddr n
  have h0s : Assn.block (sOutAddr + 1) n =
      Assn.list (sOutAddr + 1) (tightListPrefix n r D 0) *
      Assn.block (sOutAddr + (1 + (tightListPrefix n r D 0).length))
        (n - (tightListPrefix n r D 0).length) := by
    simp [tightListPrefix]
  sep_apply h0s
  sep_for (fun v d0 =>
      let S := tightListPrefix n r D v
      ⟨[distAddr, n, r, sOutAddr, S.length, v, d0],
       v ≤ n,
       45 * (n - v) + 15,
       [Assn.list distAddr D,
        (sOutAddr ↦ y),
        Assn.list (sOutAddr + 1) S,
        Assn.block (sOutAddr + (1 + S.length)) (n - S.length)]⟩)
    with d0
  · set S := tightListPrefix n r D v
    have hS_le : S.length ≤ v := length_tightListPrefix_le n r D v
    have hS_lt : S.length < n := by omega
    have hD_get : D[v]'(by omega) = D.getD v 0 := (List.getD_eq_getElem _ _ (by omega)).symm
    sep_step
    rw [hD_get]
    sep_step
    · -- d < n + 1
      have hsucc : tightListPrefix n r D (v + 1) = S ++ [v] :=
        tightListPrefix_succ_pos (Or.inl hcond)
      have hlen_succ : (tightListPrefix n r D (v + 1)).length = S.length + 1 := by
        rw [hsucc, List.length_append, List.length_singleton]
      sep_apply block_seq_step sOutAddr S.length n hS_lt
      sep_step
      sep_apply list_seq_concat sOutAddr S v
      sep_apply (congrArg (Assn.list (sOutAddr + 1)) hsucc.symm)
      sep_apply (show Assn.block (sOutAddr + (1 + (S.length + 1))) (n - (S.length + 1)) =
          Assn.block (sOutAddr + (1 + (tightListPrefix n r D (v + 1)).length))
            (n - (tightListPrefix n r D (v + 1)).length) by rw [hlen_succ])
      sep_run
    · -- ¬ (d < n + 1)
      sep_step
      · -- v = r
        have hsucc : tightListPrefix n r D (v + 1) = S ++ [v] :=
          tightListPrefix_succ_pos (Or.inr hcond_1)
        have hlen_succ : (tightListPrefix n r D (v + 1)).length = S.length + 1 := by
          rw [hsucc, List.length_append, List.length_singleton]
        sep_apply block_seq_step sOutAddr S.length n hS_lt
        sep_step
        sep_apply list_seq_concat sOutAddr S v
        sep_apply (congrArg (Assn.list (sOutAddr + 1)) hsucc.symm)
        sep_apply (show Assn.block (sOutAddr + (1 + (S.length + 1))) (n - (S.length + 1)) =
            Assn.block (sOutAddr + (1 + (tightListPrefix n r D (v + 1)).length))
              (n - (tightListPrefix n r D (v + 1)).length) by rw [hlen_succ])
        sep_run
      · -- v ≠ r
        have hneg : ¬ (D.getD v 0 < n + 1 ∨ v = r) := by
          rintro (h | h); omega; exact hcond_1 h
        have hsucc : tightListPrefix n r D (v + 1) = S := tightListPrefix_succ_neg hneg
        sep_apply (congrArg (Assn.list (sOutAddr + 1)) hsucc.symm)
        sep_apply (show Assn.block (sOutAddr + (1 + S.length)) (n - S.length) =
            Assn.block (sOutAddr + (1 + (tightListPrefix n r D (v + 1)).length))
              (n - (tightListPrefix n r D (v + 1)).length) by rw [hsucc])
        sep_run
  · sep_step
    sep_apply (show (sOutAddr ↦ (tightListPrefix n r D n).length) *
        Assn.list (sOutAddr + 1) (tightListPrefix n r D n) =
        Assn.seq sOutAddr (tightListOfDist n r D) from rfl)
    sep_run
    dsimp only [tightListOfDist]
    sep_entail

/-! ### Part 2: `findTightSet` (Step 5 main procedure) -/

/-- Step 5 of Theorem 3 (Section 3.5): builds the directed BFS graph
on `n + 1` vertices (super-source `n` to non-`r` endpoints of rejected edges, plus directed old
edges from chosen tail to other endpoint), runs `WordRAM.Std.bfs` from `n`, and collects
`S = R ∪ {r}` as `Assn.seq sOutAddr sList`. Returns `|S|`. -/
wram_def findTightSet (edgesP fillP adjBuildP bfsP collectP : ℕ)
    (eAddr, accOffAddr, accTargAddr, rejAddr, n, m, r, sOutAddr, scratchAddr) {
  totE := edgesP(eAddr, accOffAddr, accTargAddr, rejAddr, n, r, scratchAddr)
  adjAddr := scratchAddr + (m + m)
  x := fillP(adjAddr, n + 2 + totE, 0)
  x := adjBuildP(scratchAddr, n + 1, totE, adjAddr)
  bfsAddr := adjAddr + n + 2 + m
  x := fillP(bfsAddr, (n + 1) + (n + 1), 0)
  x := bfsP(adjAddr, adjAddr + n + 2, n + 1, n, bfsAddr)
  sCnt := collectP(bfsAddr, n, r, sOutAddr)
  return sCnt
}

/-- Specification of `findTightSet`: named value `ctx`.
Returns `|S|` and writes `S = R ∪ {r}` as a duplicate-free sequence `Assn.seq sOutAddr sList`
with `sList.toFinset = tightSet H r t`, together with a duplicate-free witness `rList` for
`R = reachableSet H r t`. Uses `tightScratchSize n m = 3 * n + 3 * m + 4` cells of scratch. -/
def findTightSetSpec (w : ℕ) : Spec TightCtx where
  pre := fun ctx args =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (rejAddr : ℕ)
      (sOutAddr : ℕ) (scratchAddr : ℕ),
      ⌜args = [eAddr, accOffAddr, accTargAddr, rejAddr, ctx.H.n, ctx.H.m, ctx.r,
          sOutAddr, scratchAddr] ∧
        ctx.H.IsValid ∧ ctx.r < ctx.H.n ∧ IsTailChoice ctx.H ctx.k ctx.r ctx.t ∧
        scratchAddr + tightScratchSize ctx.H.n ctx.H.m < 2 ^ w ∧
        sOutAddr + ctx.H.n + 1 < 2 ^ w ∧
        eAddr + 2 * ctx.H.m < 2 ^ w ∧
        accTargAddr + start (acceptedByTail ctx.H ctx.t) ctx.H.n < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.seq rejAddr (rejectedList ctx.H ctx.t) *
      Assn.block sOutAddr (ctx.H.n + 1) *
      Assn.block scratchAddr (tightScratchSize ctx.H.n ctx.H.m)
  post := fun ctx args v =>
    ⨆ (eAddr : ℕ) (accOffAddr : ℕ) (accTargAddr : ℕ) (rejAddr : ℕ)
      (sOutAddr : ℕ) (scratchAddr : ℕ) (sList : List ℕ),
      ⌜args = [eAddr, accOffAddr, accTargAddr, rejAddr, ctx.H.n, ctx.H.m, ctx.r,
          sOutAddr, scratchAddr] ∧
        v = sList.length ∧
        sList.length ≤ ctx.H.n ∧
        sList.toFinset = tightSet ctx.H ctx.r ctx.t ∧
        sList.Nodup ∧
        ∃ rList : List ℕ,
          rList.toFinset = reachableSet ctx.H ctx.r ctx.t ∧
          rList.Nodup ∧
          sList.toFinset = insert ctx.r rList.toFinset⌝ *
      Assn.list eAddr (edgeCells ctx.H.edges) *
      Assn.adj accOffAddr accTargAddr ctx.H.n (acceptedByTail ctx.H ctx.t) *
      Assn.seq rejAddr (rejectedList ctx.H ctx.t) *
      Assn.seq sOutAddr sList *
      Assn.block (sOutAddr + (1 + sList.length)) (ctx.H.n - sList.length) *
      Assn.block scratchAddr (tightScratchSize ctx.H.n ctx.H.m)

/-- Explicit cost of `findTightSet`: `O(n + m + 1)`. -/
def findTightSetCost (n m : ℕ) : ℕ := 350 * m + 310 * n + 700

private theorem dists_unfold (a n : ℕ) (G : ℕ → List ℕ) (s : ℕ) :
    Assn.dists a n G s = ⨆ (D : List ℕ), ⌜BfsDist n G s D⌝ * Assn.list a D := rfl

/-- Explicit cost proof for `findTightSet`: `350 * m + 310 * n + 700` steps (`O(n + m)`). -/
theorem findTightSet_meets {w : ℕ} {p : Program}
    {fn edgesP fillP adjBuildP bfsP collectP : ℕ}
    (hp : p.procs[fn]? = some (findTightSet edgesP fillP adjBuildP bfsP collectP))
    (hedges : Meets w p edgesP ((buildTightBfsEdgesSpec w).withCost fun ctx _ =>
      150 * ctx.H.m + 65 * ctx.H.n + 150))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hadj : Meets w p adjBuildP ((adjBuildSpec w).withCost fun x _ =>
      adjBuildCost x.1 x.2.1.length))
    (hbfs : Meets w p bfsP ((bfsSpec w).withCost fun x _ =>
      bfsCost x.1 (start x.2.1 x.1)))
    (hcollect : Meets w p collectP ((collectTightSetSpec w).withCost fun x _ => 55 * x.1 + 40)) :
    Meets w p fn ((findTightSetSpec w).withCost fun ctx _ =>
      findTightSetCost ctx.H.n ctx.H.m) := by
  sep_enter ctx with hV hr ht hscr hsout hew htarg
  let E := tightBfsEdges ctx.H ctx.r ctx.t
  have hE_le : (tightBfsEdges ctx.H ctx.r ctx.t).length ≤ ctx.H.m := length_tightBfsEdges_le hV ht
  have hE_fit : ∀ q ∈ E, q.1 < ctx.H.n + 1 := fun q hq => (tightBfsEdges_bounds hV ht q hq).1
  have hG_fit : ∀ u < ctx.H.n + 1, ∀ v ∈ adjOf E u, v < ctx.H.n + 1 :=
    fun _ _ v hv => adjOf_tightBfsEdges_lt hV ht v hv
  have hstartE : start (adjOf E) (ctx.H.n + 1) = E.length := start_adjOf_eq hE_fit
  have hscr_unfold : scratchAddr + (3 * ctx.H.n + 3 * ctx.H.m + 4) < 2 ^ w := hscr
  have hw1 : 1 < 2 ^ w := by omega
  -- Split scratch into pair (2*m), adj (n+2+m), bfs (2*(n+1))
  sep_apply scratch_split scratchAddr ctx.H.n ctx.H.m
  -- 1. Build directed BFS edges
  sep_step from ctx
  subst totE
  -- 2. Compute adjAddr, split adj block, zero (n + 2 + E.length) cells
  sep_step
  subst adjAddr
  sep_apply adj_block_split (scratchAddr + (ctx.H.m + ctx.H.m)) ctx.H.n ctx.H.m E.length hE_le
  have hys_len : ys.length = ctx.H.n + 2 + E.length := by assumption
  have hys_len_symm : ctx.H.n + 2 + E.length = ys.length := hys_len.symm
  sep_step from (ys, 0)
  -- 3. adjBuild on (n + 1, E, 0)
  sep_apply (show Assn.list (scratchAddr + (ctx.H.m + ctx.H.m)) (List.replicate ys.length 0) =
      Assn.tank (scratchAddr + (ctx.H.m + ctx.H.m)) ((ctx.H.n + 1) + 1 + E.length + 0) *
        $ (-(ys.length : ℤ)) by
      rw [hys_len]; exact list_replicate_zero_eq_tank _ _)
  sep_step from (ctx.H.n + 1, E, 0)
  -- 4. Compute bfsAddr, zero 2 * (n + 1) cells
  sep_step
  subst bfsAddr
  sep_apply bfs_block_unfold (scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 + ctx.H.m) ctx.H.n
  have hzs_len : zs.length = (ctx.H.n + 1) + (ctx.H.n + 1) := by assumption
  sep_step from (zs, 0)
  -- 5. bfs from super-source n on n + 1 vertices
  sep_apply (show Assn.list (scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 + ctx.H.m)
        (List.replicate zs.length 0) =
      Assn.tank (scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 + ctx.H.m)
        ((ctx.H.n + 1) + (ctx.H.n + 1) + 0) * $ (-(zs.length : ℤ)) by
      rw [hzs_len]; exact list_replicate_zero_eq_tank _ _)
  have hadj_addr : scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 =
      scratchAddr + (ctx.H.m + ctx.H.m) + (ctx.H.n + 1) + 1 := by omega
  sep_step from (ctx.H.n + 1, adjOf E, ctx.H.n, 0)
  -- 6. Unpack BFS distances D and collect S = R ∪ {r}
  sep_apply dists_unfold (scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 + ctx.H.m)
    (ctx.H.n + 1) (adjOf E) ctx.H.n
  have hBfsD : BfsDist (ctx.H.n + 1) (adjOf E) ctx.H.n D := by assumption
  have hD_len : D.length = ctx.H.n + 1 := hBfsD.1
  sep_step from (ctx.H.n, ctx.r, D)
  -- Fold all scratch sub-buffers back into Assn.block scratchAddr (tightScratchSize n m)
  sep_apply edgeCells_and_tail_le_block scratchAddr ctx.H.m hE_le
  sep_apply adj_and_tail_le_block (scratchAddr + (ctx.H.m + ctx.H.m)) ctx.H.n ctx.H.m hE_le hE_fit
  sep_apply dists_and_q_le_block (scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 + ctx.H.m)
    ctx.H.n hD_len
  sep_apply tank_zero_eq_one (scratchAddr + (ctx.H.m + ctx.H.m) + ((ctx.H.n + 1) + 1 + E.length))
  sep_apply tank_zero_eq_one
    (scratchAddr + (ctx.H.m + ctx.H.m) + ctx.H.n + 2 + ctx.H.m + ((ctx.H.n + 1) + (ctx.H.n + 1)))
  sep_apply (scratch_split scratchAddr ctx.H.n ctx.H.m).symm
  -- Connect tightListOfDist / reachableListOfDist to tightSet / reachableSet
  have hR_set : (reachableListOfDist ctx.H.n D).toFinset = reachableSet ctx.H ctx.r ctx.t :=
    reachableListOfDist_toFinset hV ht hBfsD
  have hR_nd : (reachableListOfDist ctx.H.n D).Nodup := List.nodup_range.filter _
  obtain ⟨hS_set, hS_nd⟩ := tightListOfDist_toFinset hV hr ht hBfsD
  have hS_len : (tightListOfDist ctx.H.n ctx.r D).length ≤ ctx.H.n :=
    length_tightListPrefix_le ctx.H.n ctx.r D ctx.H.n
  have hS_ins : (tightListOfDist ctx.H.n ctx.r D).toFinset =
      insert ctx.r (reachableListOfDist ctx.H.n D).toFinset := by
    rw [hS_set, hR_set]; rfl
  have hR_ex : ∃ rList : List ℕ,
      rList.toFinset = reachableSet ctx.H ctx.r ctx.t ∧
      rList.Nodup ∧
      (tightListOfDist ctx.H.n ctx.r D).toFinset = insert ctx.r rList.toFinset :=
    ⟨reachableListOfDist ctx.H.n D, hR_set, hR_nd, hS_ins⟩
  sep_run
  dsimp only [findTightSetCost, adjBuildCost, bfsCost, tightScratchSize] at *
  rw [hstartE]
  omega

/-! ### Module -/

/-- The procedures of Step 5 (tight-set BFS), by name. Calls `fill` (`arrayMod`), `adjBuild`
(`adjMod`), and `bfs` (`bfsMod`). -/
def tightMod : Module String :=
  ⟨[("buildOldDirVertex", fun _ => buildOldDirVertex),
    ("buildOldDirEdges", fun idx => buildOldDirEdges (idx "buildOldDirVertex")),
    ("appendRejectedSources", fun _ => appendRejectedSources),
    ("buildTightBfsEdges", fun idx =>
      buildTightBfsEdges (idx "buildOldDirEdges") (idx "appendRejectedSources")),
    ("collectTightSet", fun _ => collectTightSet),
    ("findTightSet", fun idx =>
      findTightSet (idx "buildTightBfsEdges") (idx "fill") (idx "adjBuild")
        (idx "bfs") (idx "collectTightSet"))]⟩

/-- Every procedure in `tightMod` is deterministic. -/
theorem tightMod_noRand : tightMod.NoRand := by
  wram_no_rand

/-- In any program placing `tightMod`, `arrayMod`, `adjMod`, and `bfsMod`, `findTightSet` meets
`findTightSetSpec` with explicit cost `findTightSetCost n m`. -/
theorem tightMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : tightMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hadj : adjMod.Placed p idx) (hbfs : bfsMod.Placed p idx) :
    Meets w p (idx "findTightSet")
      ((findTightSetSpec w).withCost fun ctx _ => findTightSetCost ctx.H.n ctx.H.m) := by
  have hvtx := hp.get (n := "buildOldDirVertex") (b := fun _ => buildOldDirVertex)
    (by simp [tightMod])
  have hold := hp.get (n := "buildOldDirEdges")
    (b := fun idx => buildOldDirEdges (idx "buildOldDirVertex")) (by simp [tightMod])
  have hrej := hp.get (n := "appendRejectedSources") (b := fun _ => appendRejectedSources)
    (by simp [tightMod])
  have hedges := hp.get (n := "buildTightBfsEdges")
    (b := fun idx => buildTightBfsEdges (idx "buildOldDirEdges") (idx "appendRejectedSources"))
    (by simp [tightMod])
  have hcol := hp.get (n := "collectTightSet") (b := fun _ => collectTightSet)
    (by simp [tightMod])
  have hft := hp.get (n := "findTightSet")
    (b := fun idx => findTightSet (idx "buildTightBfsEdges") (idx "fill") (idx "adjBuild")
      (idx "bfs") (idx "collectTightSet")) (by simp [tightMod])
  have hfill := arrayMod_get ha (n := "fill") (s := fill) (by simp [arrayMod])
  have hcnt := hadj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])
  have hpre := arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])
  have hafill := hadj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])
  have hab := hadj.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])
  have hscan := hbfs.get (n := "bfsScan") (b := fun _ => bfsScan) (by simp [bfsMod])
  have hbm := hbfs.get (n := "bfs") (b := fun idx => bfs (idx "bfsScan")) (by simp [bfsMod])
  exact findTightSet_meets hft
    (buildTightBfsEdges_meets hedges (buildOldDirEdges_meets hold (buildOldDirVertex_meets hvtx))
      (appendRejectedSources_meets hrej))
    (fill_meets hfill)
    (adjBuild_meets hab (adjCount_meets hw hcnt) (prefixSums_meets hpre) (adjFill_meets hw hafill))
    (bfs_meets hbm (bfsScan_meets hscan))
    (collectTightSet_meets hcol)

end Arboricity.Star
