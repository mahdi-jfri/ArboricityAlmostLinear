module

public import Arboricity.Full.ProgDropIsolated
public import Arboricity.Full.ProgRounds
public import Arboricity.Full.Peel

/-!
# Theorem 2 helpers: compacting the peeled graph and writing answers

This file provides the linear-time bridge between `peelGraph` (`Arboricity/Full/ProgPeel.lean`),
Algorithm 4 (`partitionRounds`, `Arboricity/Full/ProgRounds.lean`), and the output format of
`partitionSpec` (`Arboricity/Full/ProgSpec.lean`):

* `relabelCompactEdgesSpec` / `relabelCompactEdges_meets`: specifies `relabelEdges` for any
  subset `V' ⊆ Finset.range G.n`, relabeling `edgeCells (inducedSubgraph G V').edges` to
  `edgeCells (compactSubgraph G V').edges` in `O(1 + m')` steps.
* `mapBackCompactViolatingSpec` / `mapBackCompactViolating_meets`: specifies `mapBackViolating`
  for any `V' ⊆ Finset.range G.n`, mapping a duplicate-free violating set of
  `compactSubgraph G V'` back to a duplicate-free violating set of `G` in `O(1 + |S'|)` steps.
* `peelCompactProc`: composes `buildCompactMaps` and `relabelEdges` in the heap discipline to
  produce `oldId = compactVerts V'` at `h` and `edgeCells (compactSubgraph G V').edges` at
  `h + G.n`, returning `|V'|`, in `O(n + m' + 1)` steps using `2 * n + 2 * m'` words.
* `writeColoringAnswer`: writes `Assn.seq outAddr (1 :: (List.range G.m).map c)` for a complete
  `k`-coloring `c` of `G` in `O(1 + m)` steps.
* `writeViolatingAnswer`: writes `Assn.seq outAddr (0 :: S)` for the uncompacted violating set `S`
  of `G` in `O(1 + |S'|)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.list a l) := ⟨Assn.noDebt_list a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-! ### General pure helpers for `compactSubgraph G V'` -/

private theorem block_eq_iSup_c (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

private theorem set_pair_take_drop_c {xs ys : List ℕ} {j a b : ℕ}
    (hlen : ys.length = xs.length) (h2j : j + j + 1 < xs.length)
    (ha : xs[j + j]'(by omega) = a) (hb : xs[j + j + 1]'h2j = b) :
    ((xs.take (2 * j) ++ ys.drop (2 * j)).set (j + j) a).set (j + j + 1) b =
      xs.take (2 * (j + 1)) ++ ys.drop (2 * (j + 1)) := by
  have h1 : (xs.take (2 * j) ++ ys.drop (2 * j)).set (2 * j) a =
      xs.take (2 * j + 1) ++ ys.drop (2 * j + 1) :=
    set_take_append_drop (P := xs) (Y := ys) (by omega) (by omega)
      (by convert ha using 2; omega)
  have h2 : (xs.take (2 * j + 1) ++ ys.drop (2 * j + 1)).set (2 * j + 1) b =
      xs.take (2 * j + 1 + 1) ++ ys.drop (2 * j + 1 + 1) :=
    set_take_append_drop (P := xs) (Y := ys) (by omega) (by omega)
      (by convert hb using 2; omega)
  rw [show j + j = 2 * j by omega, h1, h2, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]

private theorem inducedSubgraph_edge_mem_V' {G : Multigraph} {V' : Finset ℕ} {e : ℕ × ℕ}
    (he : e ∈ (G.inducedSubgraph V').edges) : e.1 ∈ V' ∧ e.2 ∈ V' := by
  rw [Multigraph.inducedSubgraph_edges] at he
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- Mapping a duplicate-free violating set list `S'` of `compactSubgraph G V'` through
`compactVerts V'` yields a duplicate-free violating set list of `G`. -/
theorem compactSubgraph_mapBack_violating {G : Multigraph} {V' : Finset ℕ} {k : ℕ} {S' : List ℕ}
    (hV' : V' ⊆ Finset.range G.n) (hnd : S'.Nodup)
    (hS : (compactSubgraph G V').IsViolatingSet k S'.toFinset) :
    let oldId := compactVerts V'
    (S'.map fun u => oldId.getD u 0).Nodup ∧
      G.IsViolatingSet k (S'.map fun u => oldId.getD u 0).toFinset := by
  dsimp only
  set oldId := compactVerts V'
  have hsub : ∀ u ∈ S', u < oldId.length := by
    intro u hu
    rw [compactVerts_length]
    exact Finset.mem_range.mp (hS.1 (List.mem_toFinset.mpr hu))
  have hnd' : (S'.map fun u => oldId.getD u 0).Nodup := by
    refine hnd.map_on fun a ha b hb heq => ?_
    have ha' := hsub a ha
    have hb' := hsub b hb
    rw [list_getD_eq_getElem _ _ ha', list_getD_eq_getElem _ _ hb'] at heq
    have hfin : (⟨a, ha'⟩ : Fin oldId.length) = ⟨b, hb'⟩ :=
      (List.nodup_iff_injective_getElem.mp (compactVerts_nodup V')) heq
    exact congrArg Fin.val hfin
  have htoFin : (S'.map fun u => oldId.getD u 0).toFinset =
      S'.toFinset.image (fun u => oldId.getD u 0) := by
    ext x; simp
  rw [htoFin]
  exact ⟨hnd', compactSubgraph_isViolatingSet hV' hS⟩

/-! ### Spec 1: `relabelEdges` for any induced subgraph `G[V']` -/

/-- Specification of `relabelEdges` for an arbitrary vertex subset `V' ⊆ Finset.range G.n`:
relabels `edgeCells (G.inducedSubgraph V').edges` to `edgeCells (compactSubgraph G V').edges`. -/
def relabelCompactEdgesSpec (w : ℕ) : Spec (Multigraph × Finset ℕ × List ℕ) where
  pre := fun (G, V', nid) args => ⨆ (e : ℕ) (newId : ℕ) (eOut : ℕ),
    ⌜args = [e, (G.inducedSubgraph V').m, newId, eOut] ∧
      V' ⊆ Finset.range G.n ∧ nid.length = G.n ∧
      (∀ v ∈ V', nid.getD v 0 = (compactVerts V').idxOf v) ∧
      2 * (G.inducedSubgraph V').m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells (G.inducedSubgraph V').edges) *
      Assn.list newId nid *
      Assn.block eOut (2 * (G.inducedSubgraph V').m)
  post := fun (G, V', nid) args r => ⨆ (e : ℕ) (newId : ℕ) (eOut : ℕ),
    ⌜args = [e, (G.inducedSubgraph V').m, newId, eOut] ∧ r = 0⌝ *
      Assn.list e (edgeCells (G.inducedSubgraph V').edges) *
      Assn.list newId nid *
      Assn.list eOut (edgeCells (compactSubgraph G V').edges)

theorem relabelCompactEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some relabelEdges) :
    Meets w p f ((relabelCompactEdgesSpec w).withCost fun x _ =>
      48 * (x.1.inducedSubgraph x.2.1).m + 20) := by
  sep_enter ⟨G, V', nid⟩ with hV' hnidLen hnidMap hm2 h1
  set H := G.inducedSubgraph V'
  sep_apply block_eq_iSup_c eOut (2 * H.m)
  have heLen : (edgeCells H.edges).length = 2 * H.m := by
    rw [length_edgeCells]; unfold Multigraph.m; omega
  set ec' := edgeCells (compactSubgraph G V').edges
  have hm_eq : (compactSubgraph G V').edges.length = H.m := compactSubgraph_m G V'
  have hec'Len : ec'.length = 2 * H.m := by
    rw [length_edgeCells]; omega
  sep_for (fun j (t : ℕ × ℕ × ℕ) =>
    ⟨[e, H.m, newId, eOut, j, t.1, t.2.1, t.2.2], j ≤ H.m, 39 * (H.m - j) + 4,
      [Assn.list e (edgeCells H.edges), Assn.list newId nid,
       Assn.list eOut (ec'.take (2 * j) ++ ys.drop (2 * j))]⟩) with ⟨p0, u0, v0⟩
  · have hlt_m : j < H.edges.length := hhi
    have hlt_m' : j < (compactSubgraph G V').edges.length := by omega
    have hu : (edgeCells H.edges)[j + j]'(by omega) = (H.edges[j]'hlt_m).1 := by
      rw [edgeCells_getElem_fst hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hv : (edgeCells H.edges)[j + j + 1]'(by omega) = (H.edges[j]'hlt_m).2 := by
      rw [edgeCells_getElem_snd hlt_m (by omega), list_getD_eq_getElem _ _ hlt_m]
    have hmemV := inducedSubgraph_edge_mem_V' (List.getElem_mem hlt_m)
    have hlt1 : (H.edges[j]'hlt_m).1 < G.n := Finset.mem_range.mp (hV' hmemV.1)
    have hlt2 : (H.edges[j]'hlt_m).2 < G.n := Finset.mem_range.mp (hV' hmemV.2)
    have hnu : nid[(H.edges[j]'hlt_m).1]'(by omega) =
        (compactVerts V').idxOf (H.edges[j]'hlt_m).1 := by
      rw [← list_getD_eq_getElem _ 0 (by omega)]
      exact hnidMap _ hmemV.1
    have hnv : nid[(H.edges[j]'hlt_m).2]'(by omega) =
        (compactVerts V').idxOf (H.edges[j]'hlt_m).2 := by
      rw [← list_getD_eq_getElem _ 0 (by omega)]
      exact hnidMap _ hmemV.2
    have hec'1 : ec'[j + j]'(by omega) = (compactVerts V').idxOf (H.edges[j]'hlt_m).1 := by
      have hlen' : (edgeCells (compactSubgraph G V').edges).length = 2 * H.m := hec'Len
      rw [edgeCells_getElem_fst hlt_m' (by omega), list_getD_eq_getElem _ _ hlt_m']
      simp [compactSubgraph, H]
    have hec'2 : ec'[j + j + 1]'(by omega) = (compactVerts V').idxOf (H.edges[j]'hlt_m).2 := by
      have hlen' : (edgeCells (compactSubgraph G V').edges).length = 2 * H.m := hec'Len
      rw [edgeCells_getElem_snd hlt_m' (by omega), list_getD_eq_getElem _ _ hlt_m']
      simp [compactSubgraph, H]
    sep_run
    · subst_vars
      simp only [hu, hv, hnu, hnv]
      exact set_pair_take_drop_c (by omega) (by omega) hec'1 hec'2
  · sep_run
    · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

/-! ### Spec 2: `mapBackViolating` for any compacted subgraph `compactSubgraph G V'` -/

/-- Specification of `mapBackViolating` for any `V' ⊆ Finset.range G.n`: maps a duplicate-free
violating set list `S'` of `compactSubgraph G V'` back to a duplicate-free violating set list of
`G`. -/
def mapBackCompactViolatingSpec (w : ℕ) : Spec (Multigraph × Finset ℕ × ℕ × List ℕ) where
  pre := fun (G, V', k, S') args => ⨆ (oldId : ℕ) (sIn : ℕ) (sOut : ℕ),
    ⌜args = [oldId, sIn, S'.length, sOut] ∧ V' ⊆ Finset.range G.n ∧ S'.Nodup ∧
      (compactSubgraph G V').IsViolatingSet k S'.toFinset ∧ 1 < 2 ^ w⌝ *
      Assn.list oldId (compactVerts V') *
      Assn.list sIn S' * Assn.block sOut S'.length
  post := fun (G, V', k, S') args r => ⨆ (oldId : ℕ) (sIn : ℕ) (sOut : ℕ),
    let S := S'.map fun u => (compactVerts V').getD u 0
    ⌜args = [oldId, sIn, S'.length, sOut] ∧ r = 0 ∧
      S.Nodup ∧ G.IsViolatingSet k S.toFinset⌝ *
      Assn.list oldId (compactVerts V') *
      Assn.list sIn S' * Assn.list sOut S

theorem mapBackCompactViolating_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapBackViolating) :
    Meets w p f ((mapBackCompactViolatingSpec w).withCost fun x _ => 25 * x.2.2.2.length + 15) := by
  sep_enter ⟨G, V', k, S'⟩ with hV' hnd hS h1
  have ⟨hSnd, hSV⟩ := compactSubgraph_mapBack_violating hV' hnd hS
  sep_apply block_eq_iSup_c sOut S'.length
  set oldL := compactVerts V'
  set S := S'.map (fun u => oldL.getD u 0)
  have hSlen : S.length = S'.length := by simp [S]
  sep_for (fun i (u0 : ℕ) =>
    ⟨[oldId, sIn, S'.length, sOut, i, u0], i ≤ S'.length, 16 * (S'.length - i) + 4,
      [Assn.list oldId oldL, Assn.list sIn S',
       Assn.list sOut (S.take i ++ ys.drop i)]⟩) with u0
  · have hu_lt : S'[i]'hhi < oldL.length := by
      rw [compactVerts_length]
      exact Finset.mem_range.mp (hS.1 (List.mem_toFinset.mpr (List.getElem_mem hhi)))
    have hS_eq : oldL[S'[i]'hhi]'hu_lt = S[i]'(by omega) := by
      simp only [S, List.getElem_map]
      exact (list_getD_eq_getElem _ _ hu_lt).symm
    sep_run
    · exact set_take_append_drop (by omega) (by omega) hS_eq.symm
  · sep_run
    · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

/-! ### Procedure 3: `peelCompactProc` (heap-discipline vertex compaction of `G[V']`) -/

/-- Compact the remaining subgraph `G[V']` (given its `0/1` indicator `rem` and edge list `eIn`)
into `compactSubgraph G V'` in the heap discipline.
Allocates `2 * n + 2 * m'` words from `h`:
* `h`: `oldId = compactVerts V'` (length `n' = V'.card`)
* `h + n`: `eOut = edgeCells (compactSubgraph G V').edges` (length `2 * m'`)
Returns `n' = V'.card`. -/
wram_def peelCompactProc (mapFn relabFn : ℕ) (rem, eIn, n, m', h) {
  oldId := h
  eOut := h + n
  newId := eOut + (m' + m')
  n' := mapFn(rem, n, newId, oldId)
  _r := relabFn(eIn, m', newId, eOut)
  return n'
}

/-- Specification of `peelCompactProc`: compacts `G.inducedSubgraph V'` into `compactSubgraph G V'`
using `2 * G.n + 2 * (G.inducedSubgraph V').m` words from `h`, returning `V'.card`. -/
def peelCompactProcSpec (w : ℕ) : Spec (Multigraph × Finset ℕ) where
  pre := fun (G, V') args => ⨆ (rem : ℕ) (eIn : ℕ) (h : ℕ),
    let H := G.inducedSubgraph V'
    ⌜args = [rem, eIn, G.n, H.m, h] ∧ V' ⊆ Finset.range G.n ∧
      h + (2 * G.n + 2 * H.m) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list rem ((List.range G.n).map fun v => if v ∈ V' then 1 else 0) *
      Assn.list eIn (edgeCells H.edges) *
      Assn.free h (2 ^ w - h)
  post := fun (G, V') args r => ⨆ (rem : ℕ) (eIn : ℕ) (h : ℕ),
    let H := G.inducedSubgraph V'
    ⌜args = [rem, eIn, G.n, H.m, h] ∧ r = V'.card⌝ *
      Assn.list rem ((List.range G.n).map fun v => if v ∈ V' then 1 else 0) *
      Assn.list eIn (edgeCells H.edges) *
      Assn.list h (compactVerts V') *
      Assn.list (h + G.n) (edgeCells (compactSubgraph G V').edges) *
      Assn.free (h + (2 * G.n + 2 * H.m)) (2 ^ w - (h + (2 * G.n + 2 * H.m)))

theorem peelCompactProc_noRand (mapFn relabFn : ℕ) :
    (peelCompactProc mapFn relabFn).NoRand := by
  simp [peelCompactProc, Stmt.NoRand]

private theorem split_free_peelCompact {h n m' w : ℕ} (hle : h + (2 * n + 2 * m') ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) ≤
      Assn.block h n * Assn.block (h + n) (2 * m') *
      Assn.block (h + n + (m' + m')) n *
      Assn.free (h + (2 * n + 2 * m')) (2 ^ w - (h + (2 * n + 2 * m'))) := by
  have hsub : 2 ^ w - h = n + (2 * m' + (n + (2 ^ w - (h + (2 * n + 2 * m'))))) := by omega
  rw [hsub, Assn.free_add, Assn.free_add, Assn.free_add]
  rw [show h + n + 2 * m' = h + n + (m' + m') by omega,
    show h + n + (m' + m') + n = h + (2 * n + 2 * m') by omega]
  have h1 : Assn.list h (List.replicate n 0) ≤ Assn.block h n :=
    Assn.list_le_block List.length_replicate
  have h2 : Assn.list (h + n) (List.replicate (2 * m') 0) ≤ Assn.block (h + n) (2 * m') :=
    Assn.list_le_block List.length_replicate
  have h3 : Assn.list (h + n + (m' + m')) (List.replicate n 0) ≤
      Assn.block (h + n + (m' + m')) n :=
    Assn.list_le_block List.length_replicate
  have h12 := Assn.mul_le_mul_of_le h1 h2
  have h123 := Assn.mul_le_mul_of_le h12 h3
  have h1234 := Assn.mul_le_mul_of_le h123
    (le_refl (Assn.free (h + (2 * n + 2 * m')) (2 ^ w - (h + (2 * n + 2 * m')))))
  simpa only [mul_assoc] using h1234

theorem peelCompactProc_meets {w : ℕ} {p : Program} {f mapFn relabFn : ℕ}
    (hp : p.procs[f]? = some (peelCompactProc mapFn relabFn))
    (hMap : Meets w p mapFn ((buildCompactMapsSpec w).withCost fun x _ => 45 * x.1 + 30))
    (hRelab : Meets w p relabFn ((relabelCompactEdgesSpec w).withCost fun x _ =>
      48 * (x.1.inducedSubgraph x.2.1).m + 20)) :
    Meets w p f ((peelCompactProcSpec w).withCost fun x _ =>
      45 * x.1.n + 48 * (x.1.inducedSubgraph x.2).m + 80) := by
  sep_enter ⟨G, V'⟩ with hV' hh h1
  set H := G.inducedSubgraph V'
  have hcard : V'.card ≤ G.n := by
    calc V'.card ≤ (Finset.range G.n).card := Finset.card_le_card hV'
      _ = G.n := Finset.card_range G.n
  have hfit_n : G.n < 2 ^ w := by omega
  have hfit_2m' : 2 * H.m < 2 ^ w := by omega
  sep_apply split_free_peelCompact (h := h) (n := G.n) (m' := H.m) (w := w) (by omega)
  sep_step; sep_step; sep_step
  sep_step from (G.n, V', G.n) with hnidLen hnidMap
  sep_step from (G, V', nid)
  sep_run
  · dsimp only [H]; omega

/-! ### Procedure 4: `writeColoringAnswer` -/

/-- Write the Theorem 2 coloring answer `1 :: col[0..m-1]` as a length-prefixed sequence at
`outAddr` (occupying `m + 2` words). -/
wram_def writeColoringAnswer (copyFn : ℕ) (colAddr, m, outAddr) {
  mem[outAddr] := m + 1
  mem[outAddr + 1] := 1
  _r := copyFn(colAddr, outAddr + 2, m)
  return 0
}

/-- Specification of `writeColoringAnswer`: writes `Assn.seq outAddr (1 :: (List.range G.m).map c)`
satisfying `G.IsPartitionAnswer k`. -/
def writeColoringAnswerSpec (w : ℕ) : Spec (Multigraph × ℕ × (ℕ → ℕ)) where
  pre := fun (G, k, c) args => ⨆ (colAddr : ℕ) (outAddr : ℕ),
    ⌜args = [colAddr, G.m, outAddr] ∧ G.IsColoring k c ∧
      outAddr + G.m + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list colAddr ((List.range G.m).map c) *
      Assn.list outAddr (List.replicate (G.m + 2) 0)
  post := fun (G, k, c) args r => ⨆ (colAddr : ℕ) (outAddr : ℕ),
    let out := 1 :: (List.range G.m).map c
    ⌜args = [colAddr, G.m, outAddr] ∧ r = 0 ∧
      out.length = G.m + 1 ∧ G.IsPartitionAnswer k out⌝ *
      Assn.list colAddr ((List.range G.m).map c) *
      Assn.seq outAddr out

theorem writeColoringAnswer_noRand (copyFn : ℕ) :
    (writeColoringAnswer copyFn).NoRand := by
  simp [writeColoringAnswer, Stmt.NoRand]

private theorem replicate_add_two (a n : ℕ) :
    Assn.list a (List.replicate (n + 2) 0) =
      (a ↦ 0) * (a + 1 ↦ 0) * Assn.list (a + 2) (List.replicate n 0) := by
  have h1 : n + 2 = 1 + (1 + n) := by omega
  rw [h1, List.replicate_add, List.replicate_add, Assn.list_append, Assn.list_append]
  simp only [List.replicate_one, List.length_singleton, Assn.list_singleton]
  rw [show a + 1 + 1 = a + 2 by omega]
  ac_rfl

private theorem seq_cons_eq (a tag : ℕ) (xs : List ℕ) :
    Assn.seq a (tag :: xs) = (a ↦ xs.length + 1) * (a + 1 ↦ tag) * Assn.list (a + 2) xs := by
  rw [Assn.seq, List.length_cons, Assn.list_cons, show a + 1 + 1 = a + 2 by omega, mul_assoc]

theorem writeColoringAnswer_meets {w : ℕ} {p : Program} {f copyFn : ℕ}
    (hp : p.procs[f]? = some (writeColoringAnswer copyFn))
    (hCopy : Meets w p copyFn ((copyListSpec w).withCost fun x _ => 18 * x.1.length + 16)) :
    Meets w p f ((writeColoringAnswerSpec w).withCost fun x _ => 18 * x.1.m + 40) := by
  sep_enter ⟨G, k, c⟩ with hc hout h2
  have hm1 : G.m + 1 < 2 ^ w := by omega
  have h1 : 1 < 2 ^ w := by omega
  set colL := (List.range G.m).map c
  have hlen : colL.length = G.m := by simp [colL]
  have hans : G.IsPartitionAnswer k (1 :: colL) := Or.inl ⟨c, hc, rfl⟩
  sep_apply replicate_add_two outAddr G.m
  sep_step; sep_step
  sep_step from (colL, G.m)
  have hseq : (outAddr ↦ G.m + 1) * (outAddr + 1 ↦ 1) * Assn.list (outAddr + 2) colL =
      Assn.seq outAddr (1 :: colL) := by
    rw [seq_cons_eq, hlen]
  sep_apply hseq
  sep_run

/-! ### Procedure 5: `writeViolatingAnswer` -/

/-- Write the Theorem 2 violating-set answer `0 :: S` (mapped from `S'` via `oldId`) as a
length-prefixed sequence at `outAddr`. -/
wram_def writeViolatingAnswer (mapBackFn : ℕ) (oldId, sIn, sLen, outAddr) {
  mem[outAddr] := sLen + 1
  mem[outAddr + 1] := 0
  _r := mapBackFn(oldId, sIn, sLen, outAddr + 2)
  return 0
}

/-- Specification of `writeViolatingAnswer`: writes `Assn.seq outAddr (0 :: S)` where `S` is the
uncompacted duplicate-free violating set of `G` (inside a zeroed buffer of capacity `cap ≥ |S'| + 2`). -/
def writeViolatingAnswerSpec (w : ℕ) : Spec (Multigraph × Finset ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (G, V', k, S', cap) args => ⨆ (oldId : ℕ) (sIn : ℕ) (outAddr : ℕ),
    ⌜args = [oldId, sIn, S'.length, outAddr] ∧
      V' ⊆ Finset.range G.n ∧ S'.Nodup ∧
      (compactSubgraph G V').IsViolatingSet k S'.toFinset ∧
      S'.length + 2 ≤ cap ∧ outAddr + cap < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list oldId (compactVerts V') *
      Assn.list sIn S' *
      Assn.list outAddr (List.replicate cap 0)
  post := fun (G, V', k, S', _) args r => ⨆ (oldId : ℕ) (sIn : ℕ) (outAddr : ℕ),
    let S := S'.map fun u => (compactVerts V').getD u 0
    let out := 0 :: S
    ⌜args = [oldId, sIn, S'.length, outAddr] ∧ r = 0 ∧
      out.length = S'.length + 1 ∧ G.IsPartitionAnswer k out⌝ *
      Assn.list oldId (compactVerts V') *
      Assn.list sIn S' *
      Assn.seq outAddr out

theorem writeViolatingAnswer_noRand (mapBackFn : ℕ) :
    (writeViolatingAnswer mapBackFn).NoRand := by
  simp [writeViolatingAnswer, Stmt.NoRand]

private theorem replicate_carve_out {a k cap : ℕ} (hle : k + 2 ≤ cap) :
    Assn.list a (List.replicate cap 0) ≤
      (a ↦ 0) * (a + 1 ↦ 0) * Assn.block (a + 2) k * Assn.gc := by
  have h1 : cap = (k + 2) + (cap - (k + 2)) := by omega
  rw [h1, List.replicate_add, Assn.list_append, replicate_add_two]
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
    (Assn.list_le_block List.length_replicate)) (Assn.noDebt_list _ _)

theorem writeViolatingAnswer_meets {w : ℕ} {p : Program} {f mapBackFn : ℕ}
    (hp : p.procs[f]? = some (writeViolatingAnswer mapBackFn))
    (hMapBack : Meets w p mapBackFn ((mapBackCompactViolatingSpec w).withCost fun x _ =>
      25 * x.2.2.2.length + 15)) :
    Meets w p f ((writeViolatingAnswerSpec w).withCost fun x _ => 25 * x.2.2.2.1.length + 40) := by
  sep_enter ⟨G, V', k, S', cap⟩ with hV' hnd hS hcap hout h2
  have hlen1 : S'.length + 1 < 2 ^ w := by omega
  have h1 : 1 < 2 ^ w := by omega
  have ⟨hSnd, hSV⟩ := compactSubgraph_mapBack_violating hV' hnd hS
  set S := S'.map fun u => (compactVerts V').getD u 0
  have hSlen : S.length = S'.length := by simp [S]
  have hans : G.IsPartitionAnswer k (0 :: S) := Or.inr ⟨S, hSnd, hSV, rfl⟩
  sep_apply replicate_carve_out (a := outAddr) (k := S'.length) (cap := cap) hcap
  sep_step; sep_step
  sep_step from (G, V', k, S')
  have hseq : (outAddr ↦ S'.length + 1) * (outAddr + 1 ↦ 0) * Assn.list (outAddr + 2) S =
      Assn.seq outAddr (0 :: S) := by
    rw [seq_cons_eq, hSlen]
  sep_apply hseq
  sep_run

/-! ### Module -/

/-- Module containing the vertex-compaction and answer-writing helpers for Theorem 2. -/
def partitionCompactMod : Module String := ⟨[
  ("peelBuildCompactMaps", fun _ => buildCompactMaps),
  ("peelRelabelEdges", fun _ => relabelEdges),
  ("peelMapBackViolating", fun _ => mapBackViolating),
  ("peelCompactProc", fun idx =>
    peelCompactProc (idx "peelBuildCompactMaps") (idx "peelRelabelEdges")),
  ("writeColoringAnswer", fun idx => writeColoringAnswer (idx "copyList")),
  ("writeViolatingAnswer", fun idx => writeViolatingAnswer (idx "peelMapBackViolating"))
]⟩

theorem partitionCompactMod_noRand : partitionCompactMod.NoRand := by
  unfold partitionCompactMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ => buildCompactMaps_noRand
  · exact fun _ => relabelEdges_noRand
  · exact fun _ => mapBackViolating_noRand
  · exact fun idx => peelCompactProc_noRand _ _
  · exact fun idx => writeColoringAnswer_noRand _
  · exact fun idx => writeViolatingAnswer_noRand _

end Arboricity.Full
