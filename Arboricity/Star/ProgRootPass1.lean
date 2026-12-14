module

public import Arboricity.Star.ProgGroup
public import Arboricity.Star.ProgRootTrees
public import WordRAM.Syntax

/-!
# Star insertion, Step 2b (Pass 1): Component BFS and minimum-vertex root

This file defines `ColorAdj` (the half-edge linked-bucket adjacency representation for one old
color `j`) and implements Pass 1 of Step 2b (Section 3.5):

* `starCompScan`: scans the adjacency bucket of one vertex `x`, marking unvisited neighbors
  (`vis[y] == 0`) with `vis[y] := 1` and pushing them onto `queue`.
* `starCompBfs`: runs BFS from an unvisited vertex `s` to mark its entire connected component in
  old color `j` with `vis = 1` and returns the minimum vertex `rootOf H F s` of that component, in
  `O(|comp| + ∑_{v ∈ comp} deg_j(v))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Half-edge adjacency representation for one old color -/

/-- Half-edge linked-bucket adjacency structure for an edge set `F` of `H` (`n = H.n`, `m = H.m`).
Each vertex `x < H.n` owns a bucket `heChains x` of half-edge indices `< 2 * H.m`, with target
vertex `heTo[idx]` and edge number `heEdge[idx]`. -/
structure ColorAdj (H : Multigraph) (F : Set ℕ)
    (adjHead heTo heEdge heNext : List ℕ) (heChains : ℕ → List ℕ) : Prop where
  buckets : LinkedBuckets H.n (2 * H.m) adjHead heNext heChains
  heTo_len : heTo.length = 2 * H.m
  heEdge_len : heEdge.length = 2 * H.m
  he_valid : ∀ x < H.n, ∀ idx ∈ heChains x,
    heTo.getD idx 0 < H.n ∧ heEdge.getD idx 0 ∈ F ∧ H.Joins (heEdge.getD idx 0) x (heTo.getD idx 0)
  he_complete : ∀ x < H.n, ∀ e ∈ F, ∀ y < H.n, H.Joins e x y →
    ∃ idx ∈ heChains x, heTo.getD idx 0 = y ∧ heEdge.getD idx 0 = e

/-- Finite set of vertices `< H.n` reachable from `s` in `F`. -/
noncomputable def compVerts (H : Multigraph) (F : Set ℕ) (s : ℕ) : Finset ℕ :=
  letI := Classical.decPred (ReachableIn H F s)
  (Finset.range H.n).filter fun v => ReachableIn H F s v

theorem mem_compVerts {H : Multigraph} {F : Set ℕ} {s v : ℕ} :
    v ∈ compVerts H F s ↔ v < H.n ∧ ReachableIn H F s v := by
  classical
  simp [compVerts]

/-- Sum of half-edge bucket lengths over a set of vertices `S`. -/
def chainDegSum (heChains : ℕ → List ℕ) (S : Finset ℕ) : ℕ :=
  ∑ v ∈ S, (heChains v).length

theorem chainDegSum_insert {heChains : ℕ → List ℕ} {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) :
    chainDegSum heChains (insert x S) = (heChains x).length + chainDegSum heChains S := by
  unfold chainDegSum
  exact Finset.sum_insert hx

theorem chainDegSum_mono {heChains : ℕ → List ℕ} {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    chainDegSum heChains S₁ ≤ chainDegSum heChains S₂ :=
  Finset.sum_le_sum_of_subset h

/-- The queue buffer: `Q` occupies the first `Q.length` cells of a length-`n` array. -/
def QueueBuf (n : ℕ) (Q qBuf : List ℕ) : Prop :=
  qBuf.length = n ∧ Q.length ≤ n ∧ ∀ i < Q.length, qBuf.getD i 0 = Q.getD i 0

theorem QueueBuf.push {n : ℕ} {Q qBuf : List ℕ} (hq : QueueBuf n Q qBuf) {v : ℕ}
    (hlt : Q.length < n) : QueueBuf n (Q ++ [v]) (qBuf.set Q.length v) := by
  refine ⟨by simp [hq.1], by simp; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hie : i = Q.length
  · subst hie
    rw [List.getD_eq_getElem _ _ (by simp [hq.1, hlt]), List.getElem_set_self,
      List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    simp
  · have hilt : i < Q.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hq.1]; omega), List.getElem_set_ne (Ne.symm hie),
      ← List.getD_eq_getElem _ _ (by rw [hq.1]; omega), hq.2.2 i hilt,
      List.getD_eq_getElem _ _ hilt, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hilt]

/-! ### Pass 1 scan invariant and procedure -/

/-- State of Pass 1 BFS on the component of `s`:
* `vis` has length `H.n`, equals `vis₀` outside `Q`, and equals `1` on `Q`,
* every vertex of `Q` belongs to `compVerts H F s`, and `Q` has no duplicates,
* `vis₀` was `0` on the whole component `compVerts H F s`. -/
structure Pass1Good (H : Multigraph) (F : Set ℕ) (s : ℕ) (vis₀ vis Q : List ℕ) : Prop where
  vis_len : vis.length = H.n
  nodup : Q.Nodup
  mem_comp : ∀ v ∈ Q, v ∈ compVerts H F s
  vis_eq_one : ∀ v ∈ Q, vis.getD v 0 = 1
  vis_eq_old : ∀ v < H.n, v ∉ Q → vis.getD v 0 = vis₀.getD v 0
  comp_zero : ∀ v ∈ compVerts H F s, vis₀.getD v 0 = 0

theorem Pass1Good.mem_iff {H : Multigraph} {F : Set ℕ} {s : ℕ} {vis₀ vis Q : List ℕ}
    (hg : Pass1Good H F s vis₀ vis Q) {v : ℕ} (hv : v ∈ compVerts H F s) :
    v ∈ Q ↔ vis.getD v 0 ≠ 0 := by
  constructor
  · intro hmem; rw [hg.vis_eq_one v hmem]; omega
  · intro hne
    by_contra hnot
    have hlt := (mem_compVerts.mp hv).1
    rw [hg.vis_eq_old v hlt hnot, hg.comp_zero v hv] at hne
    exact hne rfl

theorem Pass1Good.length_le {H : Multigraph} {F : Set ℕ} {s : ℕ} {vis₀ vis Q : List ℕ}
    (hg : Pass1Good H F s vis₀ vis Q) : Q.length ≤ (compVerts H F s).card := by
  rw [← List.toFinset_card_of_nodup hg.nodup]
  exact Finset.card_le_card fun v hv => hg.mem_comp v (List.mem_toFinset.mp hv)

theorem Pass1Good.length_lt_of_not_mem {H : Multigraph} {F : Set ℕ} {s : ℕ} {vis₀ vis Q : List ℕ}
    (hg : Pass1Good H F s vis₀ vis Q) {v : ℕ} (hv : v ∈ compVerts H F s) (hnot : v ∉ Q) :
    Q.length < H.n := by
  have hsub : insert v Q.toFinset ⊆ Finset.range H.n := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_range.mpr (mem_compVerts.mp hv).1
    · exact Finset.mem_range.mpr (mem_compVerts.mp (hg.mem_comp x (List.mem_toFinset.mp hx))).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]),
    List.toFinset_card_of_nodup hg.nodup, Finset.card_range] at hcard
  omega

theorem Pass1Good.visit {H : Multigraph} {F : Set ℕ} {s : ℕ} {vis₀ vis Q : List ℕ}
    (hg : Pass1Good H F s vis₀ vis Q) {v : ℕ} (hv : v ∈ compVerts H F s) (hz : vis.getD v 0 = 0) :
    Pass1Good H F s vis₀ (vis.set v 1) (Q ++ [v]) := by
  have hnot : v ∉ Q := fun h => by rw [hg.vis_eq_one v h] at hz; omega
  have hvlt : v < H.n := (mem_compVerts.mp hv).1
  refine ⟨by simp [hg.vis_len],
    List.nodup_append.mpr ⟨hg.nodup, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩,
    fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hg.mem_comp x hx
      · simp only [List.mem_singleton] at hx; exact hx ▸ hv,
    fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · have hne : x ≠ v := fun h => hnot (h ▸ hx)
        have hxlt : x < H.n := (mem_compVerts.mp (hg.mem_comp x hx)).1
        rw [List.getD_eq_getElem _ _ (by simp [hg.vis_len, hxlt]), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hg.vis_len]; exact hxlt)]
        exact hg.vis_eq_one x hx
      · simp only [List.mem_singleton] at hx; subst hx
        rw [List.getD_eq_getElem _ _ (by simp [hg.vis_len, hvlt]), List.getElem_set_self]
    , fun x hx hnotx => by
      have hne : x ≠ v := fun h => hnotx (List.mem_append_right _ (by simp [h]))
      have hnotQ : x ∉ Q := fun h => hnotx (List.mem_append_left _ h)
      rw [List.getD_eq_getElem _ _ (by simp [hg.vis_len, hx]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hg.vis_len]; exact hx)]
      exact hg.vis_eq_old x hx hnotQ,
    hg.comp_zero⟩

/-- Inner scan of Pass 1: visit all unvisited neighbors of `x` in `adjHead[x]`. -/
wram_def starCompScan (adjHead, heTo, heNext, vis, queue, x, qTail) {
  cur := mem[adjHead + x]
  while (0 < cur) {
    idx := cur - 1
    y := mem[heTo + idx]
    vy := mem[vis + y]
    if (vy == 0) {
      mem[vis + y] := 1
      mem[queue + qTail] := y
      qTail := qTail + 1
    } else {
      skip
    }
    cur := mem[heNext + idx]
  }
  return qTail
}

/-- Named value for `starCompScan`. -/
structure CompScanVal where
  H : Multigraph
  F : Set ℕ
  s : ℕ
  x : ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  heChains : ℕ → List ℕ
  vis₀ : List ℕ
  vis : List ℕ
  Q : List ℕ
  qBuf : List ℕ

/-- Specification of `starCompScan`: scans every half-edge in `heChains x`, keeping `Pass1Good` and
`QueueBuf`, extending `Q` (so `Q` is a prefix of `Q'`), and ensuring every neighbor of `x` in
`heChains x` belongs to `Q'`. -/
def starCompScanSpec (w : ℕ) : Spec CompScanVal where
  pre v args := ⨆ (adjA : ℕ) (heToA : ℕ) (heNextA : ℕ) (visA : ℕ) (qA : ℕ),
    ⌜args = [adjA, heToA, heNextA, visA, qA, v.x, v.Q.length] ∧
      ColorAdj v.H v.F v.adjHead v.heTo v.heEdge v.heNext v.heChains ∧
      v.x ∈ compVerts v.H v.F v.s ∧
      Pass1Good v.H v.F v.s v.vis₀ v.vis v.Q ∧
      QueueBuf v.H.n v.Q v.qBuf ∧
      v.H.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heNextA v.heNext *
    Assn.list visA v.vis *
    Assn.list qA v.qBuf
  post v args ret := ⨆ (adjA : ℕ) (heToA : ℕ) (heNextA : ℕ) (visA : ℕ) (qA : ℕ)
      (vis' : List ℕ) (Q' : List ℕ) (qBuf' : List ℕ),
    ⌜args = [adjA, heToA, heNextA, visA, qA, v.x, v.Q.length] ∧
      ret = Q'.length ∧
      Pass1Good v.H v.F v.s v.vis₀ vis' Q' ∧
      QueueBuf v.H.n Q' qBuf' ∧
      (∃ extra, Q' = v.Q ++ extra) ∧
      (∀ idx ∈ v.heChains v.x, v.heTo.getD idx 0 ∈ Q')⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heNextA v.heNext *
    Assn.list visA vis' *
    Assn.list qA qBuf'

private structure CompScanSt where
  cur : ℕ
  idx : ℕ
  y : ℕ
  vy : ℕ
  pref : List ℕ
  rem : List ℕ
  vis : List ℕ
  Q : List ℕ
  qBuf : List ℕ

private def CompScanInv (v : CompScanVal) (st : CompScanSt) : Prop :=
  v.heChains v.x = st.pref ++ st.rem ∧
  st.cur = headPtr st.rem ∧
  Pass1Good v.H v.F v.s v.vis₀ st.vis st.Q ∧
  QueueBuf v.H.n st.Q st.qBuf ∧
  (∃ extra, st.Q = v.Q ++ extra) ∧
  (∀ idx ∈ st.pref, v.heTo.getD idx 0 ∈ st.Q)

/-- Explicit cost proof for `starCompScan`: `80 * deg(x) + 30`. -/
theorem starCompScan_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starCompScan) :
    Meets w p f ((starCompScanSpec w).withCost fun v _ => 80 * (v.heChains v.x).length + 30) := by
  sep_enter v with hadj hx hgood hqbuf hn h1
  have hxlt : v.x < v.H.n := (mem_compVerts.mp hx).1
  have hadj_len : v.adjHead.length = v.H.n := hadj.buckets.head_len
  have hto_len : v.heTo.length = 2 * v.H.m := hadj.heTo_len
  have hnxt_len : v.heNext.length = 2 * v.H.m := hadj.buckets.next_len
  sep_step
  have hcur0 : v.adjHead[v.x]'(by omega) = headPtr (v.heChains v.x) := by
    rw [← List.getD_eq_getElem _ _ (by omega)]
    have := hadj.buckets.head_eq v.x hxlt
    cases h : v.heChains v.x <;> simpa [headPtr, h] using this
  rw [hcur0] at hcur
  sep_while (fun st : CompScanSt =>
      (⟨[adjA, heToA, heNextA, visA, qA, v.x, st.Q.length, st.cur, st.idx, st.y, st.vy],
        CompScanInv v st,
        80 * st.rem.length + 12,
        [Assn.list adjA v.adjHead, Assn.list heToA v.heTo, Assn.list heNextA v.heNext,
         Assn.list visA st.vis, Assn.list qA st.qBuf]⟩ : SInv))
    (fun st => st.rem.length)
    from ⟨cur, 0, 0, 0, [], v.heChains v.x, v.vis, v.Q, v.qBuf⟩
    with ⟨cur, idx, y, vy, pref, rem, vis, Q, qBuf⟩
  · dsimp only [CompScanInv] at hinv
    obtain ⟨hsplit, hcur_eq, hgd, hqb, ⟨extra, hQeq⟩, hpref⟩ := hinv
    have hvl := hgd.vis_len
    have hql := hqb.1
    obtain ⟨eIdx, rem', rfl, hcur_val, heIdx_lt, hsplit', hnext_eq⟩ :=
      hadj.buckets.walk_step hxlt hsplit hcur_eq (Nat.ne_of_gt hcond)
    have heIdx_mem : eIdx ∈ v.heChains v.x := by rw [hsplit]; simp
    obtain ⟨hy_lt, he_mem, hjoins⟩ := hadj.he_valid v.x hxlt eIdx heIdx_mem
    have hy_comp : v.heTo.getD eIdx 0 ∈ compVerts v.H v.F v.s :=
      mem_compVerts.mpr ⟨hy_lt, reachableIn_trans (mem_compVerts.mp hx).2
        (reachableIn_step he_mem hjoins)⟩
    sep_step
    have hidx_eq : cur - 1 = eIdx := by omega
    sep_step
    have hto_get : v.heTo[cur - 1]'(by omega) = v.heTo.getD eIdx 0 := by
      simp only [hidx_eq]; exact (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hto_get] at hy_1
    subst hy_1
    sep_step
    have hvy_get : vis[v.heTo.getD eIdx 0]'(by omega) = vis.getD (v.heTo.getD eIdx 0) 0 :=
      (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hvy_get] at hvy_1
    subst hvy_1
    sep_step
    · -- vis[y] == 0: visit y
      have hnot : v.heTo.getD eIdx 0 ∉ Q := fun hm => by
        rw [hgd.vis_eq_one _ hm] at hcond_1; omega
      have hQlt : Q.length < v.H.n := hgd.length_lt_of_not_mem hy_comp hnot
      have hgd' := hgd.visit hy_comp hcond_1
      have hqb' := hqb.push (v := v.heTo.getD eIdx 0) hQlt
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      have hnxt_get : v.heNext[cur - 1]'(by omega) = headPtr rem' := by
        simp only [hidx_eq]
        rw [← List.getD_eq_getElem _ _ (by omega)]
        exact hnext_eq
      rw [hnxt_get]
      have hQlen' : (Q ++ [v.heTo.getD eIdx 0]).length = Q.length + 1 := by simp
      have hinv' : CompScanInv v ⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0, vis.getD (v.heTo.getD eIdx 0) 0,
          pref ++ [eIdx], rem', vis.set (v.heTo.getD eIdx 0) 1, Q ++ [v.heTo.getD eIdx 0],
          qBuf.set Q.length (v.heTo.getD eIdx 0)⟩ := by
        refine ⟨hsplit', rfl, hgd', hqb', ⟨extra ++ [v.heTo.getD eIdx 0], by rw [hQeq, List.append_assoc]⟩, ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact List.mem_append_left _ (hpref i hi)
        · simp only [List.mem_singleton] at hi; subst hi; exact List.mem_append_right _ (by simp)
      rw [hqTail, ← hQlen']
      sep_exists (⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0, vis.getD (v.heTo.getD eIdx 0) 0,
          pref ++ [eIdx], rem', vis.set (v.heTo.getD eIdx 0) 1, Q ++ [v.heTo.getD eIdx 0],
          qBuf.set Q.length (v.heTo.getD eIdx 0)⟩ : CompScanSt)
    · -- vis[y] ≠ 0: already in Q
      have hy_inQ : v.heTo.getD eIdx 0 ∈ Q := (hgd.mem_iff hy_comp).mpr hcond_1
      sep_step
      sep_step
      have hnxt_get : v.heNext[cur - 1]'(by omega) = headPtr rem' := by
        simp only [hidx_eq]
        rw [← List.getD_eq_getElem _ _ (by omega)]
        exact hnext_eq
      rw [hnxt_get]
      have hinv' : CompScanInv v ⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0, vis.getD (v.heTo.getD eIdx 0) 0,
          pref ++ [eIdx], rem', vis, Q, qBuf⟩ := by
        refine ⟨hsplit', rfl, hgd, hqb, ⟨extra, hQeq⟩, ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hpref i hi
        · simp only [List.mem_singleton] at hi; subst hi; exact hy_inQ
      sep_exists (⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0, vis.getD (v.heTo.getD eIdx 0) 0,
          pref ++ [eIdx], rem', vis, Q, qBuf⟩ : CompScanSt)
  · dsimp only [CompScanInv] at hinv
    obtain ⟨hsplit, hcur_eq, hgd, hqb, hextra, hpref⟩ := hinv
    have hrem : rem = [] := LinkedBuckets.walk_done hcur_eq (by omega)
    subst hrem
    simp only [List.append_nil] at hsplit
    have hall : ∀ idx ∈ v.heChains v.x, v.heTo.getD idx 0 ∈ Q := by
      rw [hsplit]; exact hpref
    sep_run

/-! ### Pass 1 outer BFS + minimum-vertex scan -/

/-- Pass 1 BFS on the connected component of `s`: marks every vertex of the component with
`vis = 1` and returns the minimum vertex `rootOf H F s` of the component. -/
wram_def starCompBfs (scanP : ℕ) (adjHead, heTo, heNext, vis, queue, s) {
  mem[vis + s] := 1
  mem[queue + 0] := s
  qHead := 0
  qTail := 1
  while (qHead < qTail) {
    x := mem[queue + qHead]
    qHead := qHead + 1
    qTail := scanP(adjHead, heTo, heNext, vis, queue, x, qTail)
    skip
  }
  best := s
  for i in 0 .. qTail {
    y := mem[queue + i]
    if (y < best) {
      best := y
    } else {
      skip
    }
  }
  return best
}

/-- Named value for `starCompBfs`. -/
structure CompBfsVal where
  H : Multigraph
  F : Set ℕ
  s : ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  heChains : ℕ → List ℕ
  vis₀ : List ℕ
  qBuf₀ : List ℕ

/-- Cost of `starCompBfs` on `s`'s component: linear in component size plus sum of degrees. -/
noncomputable def compBfsCost (v : CompBfsVal) : ℕ :=
  80 * chainDegSum v.heChains (compVerts v.H v.F v.s) +
    120 * (compVerts v.H v.F v.s).card + 80

/-- Specification of `starCompBfs`: marks every vertex in `compVerts H F s` with `vis = 1`
(leaving vertices outside the component unchanged) and returns `rootOf H F s`. -/
def starCompBfsSpec (w : ℕ) : Spec CompBfsVal where
  pre v args := ⨆ (adjA : ℕ) (heToA : ℕ) (heNextA : ℕ) (visA : ℕ) (qA : ℕ),
    ⌜args = [adjA, heToA, heNextA, visA, qA, v.s] ∧
      v.H.IsValid ∧
      ColorAdj v.H v.F v.adjHead v.heTo v.heEdge v.heNext v.heChains ∧
      v.s < v.H.n ∧
      v.vis₀.length = v.H.n ∧
      (∀ u ∈ compVerts v.H v.F v.s, v.vis₀.getD u 0 = 0) ∧
      v.qBuf₀.length = v.H.n ∧
      v.H.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heNextA v.heNext *
    Assn.list visA v.vis₀ *
    Assn.list qA v.qBuf₀
  post v args ret := ⨆ (adjA : ℕ) (heToA : ℕ) (heNextA : ℕ) (visA : ℕ) (qA : ℕ)
      (vis' : List ℕ) (qBuf' : List ℕ),
    ⌜args = [adjA, heToA, heNextA, visA, qA, v.s] ∧
      ret = rootOf v.H v.F v.s ∧
      vis'.length = v.H.n ∧
      qBuf'.length = v.H.n ∧
      (∀ u ∈ compVerts v.H v.F v.s, vis'.getD u 0 = 1) ∧
      (∀ u < v.H.n, u ∉ compVerts v.H v.F v.s → vis'.getD u 0 = v.vis₀.getD u 0)⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heNextA v.heNext *
    Assn.list visA vis' *
    Assn.list qA qBuf'

private structure CompBfsSt where
  qHead : ℕ
  x : ℕ
  vis : List ℕ
  Q : List ℕ
  qBuf : List ℕ

private def CompBfsInv (v : CompBfsVal) (st : CompBfsSt) : Prop :=
  st.qHead ≤ st.Q.length ∧
  v.s ∈ st.Q ∧
  Pass1Good v.H v.F v.s v.vis₀ st.vis st.Q ∧
  QueueBuf v.H.n st.Q st.qBuf ∧
  (∀ i < st.qHead, ∀ idx ∈ v.heChains (st.Q.getD i 0), v.heTo.getD idx 0 ∈ st.Q)

private theorem compBfs_complete {v : CompBfsVal} (hV : v.H.IsValid)
    (hadj : ColorAdj v.H v.F v.adjHead v.heTo v.heEdge v.heNext v.heChains)
    (hs : v.s < v.H.n) {vis Q qBuf : List ℕ}
    (hinv : CompBfsInv v ⟨Q.length, 0, vis, Q, qBuf⟩) :
    ∀ u ∈ compVerts v.H v.F v.s, u ∈ Q := by
  obtain ⟨_, hsQ, _, _, hclosed⟩ := hinv
  have hstep : ∀ a b steps, v.H.IsWalk v.F a steps b → a < v.H.n → a ∈ Q → b ∈ Q := by
    intro a b steps hw
    induction hw with
    | nil _ => intro _ haQ; exact haQ
    | @cons x y w e rest he hj hrest ih =>
      intro hxlt hxQ
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hxQ
      have hy_lt : y < v.H.n := (hj.endpoints_lt hV).2.1
      obtain ⟨idx, hidx, hto, _⟩ := hadj.he_complete x hxlt e he y hy_lt hj
      have hqi : Q.getD i 0 = x := by rw [List.getD_eq_getElem _ _ hi]; exact hget
      have hyQ : y ∈ Q := by
        rw [← hto]; exact hclosed i hi idx (hqi.symm ▸ hidx)
      exact ih hy_lt hyQ
  intro u hu
  obtain ⟨_, steps, hw⟩ := mem_compVerts.mp hu
  exact hstep v.s u steps hw hs hsQ

private theorem compBfs_min_eq_rootOf {v : CompBfsVal} (hV : v.H.IsValid)
    {Q : List ℕ} (hs : v.s < v.H.n)
    (hmem : ∀ u, u ∈ Q ↔ u ∈ compVerts v.H v.F v.s)
    {best : ℕ} (hbest_mem : best ∈ Q) (hbest_le : ∀ u ∈ Q, best ≤ u) :
    best = rootOf v.H v.F v.s := by
  have hb_comp : best ∈ compVerts v.H v.F v.s := (hmem best).mp hbest_mem
  have hb_reach : ReachableIn v.H v.F best v.s :=
    reachableIn_symm (mem_compVerts.mp hb_comp).2
  refine (rootOf_eq_of_isMin hb_reach ?_).symm
  intro u hu
  have hult : u < v.H.n := by
    obtain ⟨steps, hw⟩ := hu
    cases steps with
    | nil => cases hw; exact hs
    | cons p rest => exact hw.snd_lt_n hV _ (hw.end_mem_snd (by simp))
  exact hbest_le u ((hmem u).mpr (mem_compVerts.mpr ⟨hult, hu⟩))

private theorem chainDegSum_take_succ {heChains : ℕ → List ℕ} {Q : List ℕ} {i : ℕ}
    (hnd : Q.Nodup) (hi : i < Q.length) :
    chainDegSum heChains (Q.take (i + 1)).toFinset =
      (heChains (Q.getD i 0)).length + chainDegSum heChains (Q.take i).toFinset := by
  have htake : Q.take (i + 1) = Q.take i ++ [Q.getD i 0] := by
    rw [List.getD_eq_getElem _ _ hi, List.take_succ_eq_append_getElem hi]
  rw [htake, List.toFinset_append]
  have hsing : [Q.getD i 0].toFinset = {Q.getD i 0} := by simp
  rw [hsing, Finset.union_comm, Finset.singleton_union]
  have hnot : Q.getD i 0 ∉ (Q.take i).toFinset := by
    rw [List.mem_toFinset, List.getD_eq_getElem _ _ hi]
    intro hmem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_take, Nat.min_eq_left hi.le] at hj
    rw [List.getElem_take] at hget
    have := (hnd.getElem_inj_iff).mp hget
    omega
  exact chainDegSum_insert hnot

private theorem pass1Good_init {H : Multigraph} {F : Set ℕ} {s : ℕ} {vis₀ : List ℕ}
    (hs : s < H.n) (hlen : vis₀.length = H.n)
    (hz : ∀ u ∈ compVerts H F s, vis₀.getD u 0 = 0) :
    Pass1Good H F s vis₀ (vis₀.set s 1) [s] := by
  have hs_comp : s ∈ compVerts H F s := mem_compVerts.mpr ⟨hs, reachableIn_refl H F s⟩
  have hbase : Pass1Good H F s vis₀ vis₀ [] :=
    ⟨hlen, List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ _ _ => rfl, hz⟩
  simpa using hbase.visit hs_comp (hz s hs_comp)

private theorem queueBuf_init {n s : ℕ} {qBuf₀ : List ℕ} (hs : s < n) (hlen : qBuf₀.length = n) :
    QueueBuf n [s] (qBuf₀.set 0 s) := by
  have h0 : QueueBuf n [] qBuf₀ := ⟨hlen, Nat.zero_le n, fun _ h => by simp at h⟩
  simpa using h0.push (show ([] : List ℕ).length < n by simp; omega)

/-- Explicit cost proof for `starCompBfs`: linear in `|comp(s)| + ∑_{v ∈ comp(s)} deg(v)`. -/
theorem starCompBfs_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (starCompBfs scanP))
    (hscan : Meets w p scanP ((starCompScanSpec w).withCost fun v _ => 80 * (v.heChains v.x).length + 30)) :
    Meets w p f ((starCompBfsSpec w).withCost fun v _ => compBfsCost v) := by
  sep_enter v with hV hadj hs hvis0 hcomp0 hqbuf0 hn h1
  have hs_comp : v.s ∈ compVerts v.H v.F v.s := mem_compVerts.mpr ⟨hs, reachableIn_refl _ _ _⟩
  have hcard_pos : 1 ≤ (compVerts v.H v.F v.s).card :=
    Finset.card_pos.mpr ⟨v.s, hs_comp⟩
  have hgd0 := pass1Good_init hs hvis0 hcomp0
  have hqb0 := queueBuf_init hs hqbuf0
  sep_step
  sep_step
  sep_step
  sep_step
  sep_while (fun st : CompBfsSt =>
      (⟨[adjA, heToA, heNextA, visA, qA, v.s, st.qHead, st.Q.length, st.x, 0, 0, 0],
        CompBfsInv v st,
        80 * (chainDegSum v.heChains (compVerts v.H v.F v.s) -
              chainDegSum v.heChains (st.Q.take st.qHead).toFinset) +
          70 * ((compVerts v.H v.F v.s).card - st.qHead) +
          40 * (compVerts v.H v.F v.s).card + 40,
        [Assn.list adjA v.adjHead, Assn.list heToA v.heTo, Assn.list heNextA v.heNext,
         Assn.list visA st.vis, Assn.list qA st.qBuf]⟩ : SInv))
    (fun st => (compVerts v.H v.F v.s).card - st.qHead)
    from ⟨0, 0, v.vis₀.set v.s 1, [v.s], v.qBuf₀.set 0 v.s⟩
    with ⟨qHead, x, vis, Q, qBuf⟩
  · dsimp only [CompBfsInv] at hinv
    obtain ⟨hqle, hsQ, hgd, hqb, hclosed⟩ := hinv
    have hqlen_le : Q.length ≤ (compVerts v.H v.F v.s).card := hgd.length_le
    have hqbuf_len : qBuf.length = v.H.n := hqb.1
    have hQle_n : Q.length ≤ v.H.n := hqb.2.1
    have hq_get : qBuf[qHead]'(by omega) = Q.getD qHead 0 := by
      rw [← List.getD_eq_getElem _ _ (by omega)]; exact hqb.2.2 qHead hcond
    have hx_mem : Q.getD qHead 0 ∈ Q := by
      rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
    have hx_comp : Q.getD qHead 0 ∈ compVerts v.H v.F v.s := hgd.mem_comp _ hx_mem
    have hdeg_succ := chainDegSum_take_succ (heChains := v.heChains) hgd.nodup hcond
    have hdeg_le : chainDegSum v.heChains (Q.take (qHead + 1)).toFinset ≤
        chainDegSum v.heChains (compVerts v.H v.F v.s) :=
      chainDegSum_mono fun u hu => hgd.mem_comp u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
    sep_step
    rw [hq_get]
    sep_step
    let arg : CompScanVal := ⟨v.H, v.F, v.s, Q.getD qHead 0, v.adjHead, v.heTo, v.heEdge,
      v.heNext, v.heChains, v.vis₀, vis, Q, qBuf⟩
    sep_step from arg
    have hgd' : Pass1Good v.H v.F v.s v.vis₀ vis' Q' := by assumption
    have hqb' : QueueBuf v.H.n Q' qBuf' := by assumption
    have hextra : ∃ extra, Q' = Q ++ extra := by assumption
    have hallx : ∀ idx ∈ v.heChains (Q.getD qHead 0), v.heTo.getD idx 0 ∈ Q' := by assumption
    obtain ⟨extra, hQeq⟩ := hextra
    have htake_eq : Q'.take (qHead + 1) = Q.take (qHead + 1) := by
      rw [hQeq, List.take_append_of_le_length (by omega)]
    have hinv' : CompBfsInv v ⟨qHead + 1, Q.getD qHead 0, vis', Q', qBuf'⟩ := by
      dsimp only [CompBfsInv]
      refine ⟨by rw [hQeq, List.length_append]; omega,
        by rw [hQeq]; exact List.mem_append_left _ hsQ, hgd', hqb', ?_⟩
      intro i hi idx hidx
      have hqi : Q'.getD i 0 = Q.getD i 0 := by
        rw [hQeq, List.getD_append _ _ _ _ (by omega)]
      rw [hqi] at hidx
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [hQeq]; exact List.mem_append_left _ (hclosed i hilt idx hidx)
      · exact hallx idx hidx
    sep_step
    sep_exists (⟨qHead + 1, Q.getD qHead 0, vis', Q', qBuf'⟩ : CompBfsSt)
    · dsimp only [arg]; rw [htake_eq]; omega
  · dsimp only [CompBfsInv] at hinv
    obtain ⟨hqle, hsQ, hgd, hqb, hclosed⟩ := hinv
    have hqeq : qHead = Q.length := by omega
    subst hqeq
    have hcomp_in : ∀ u ∈ compVerts v.H v.F v.s, u ∈ Q :=
      compBfs_complete hV hadj hs ⟨le_rfl, hsQ, hgd, hqb, hclosed⟩
    have hmem_iff : ∀ u, u ∈ Q ↔ u ∈ compVerts v.H v.F v.s :=
      fun u => ⟨hgd.mem_comp u, hcomp_in u⟩
    have hQlen_eq : Q.length = (compVerts v.H v.F v.s).card := by
      rw [← List.toFinset_card_of_nodup hgd.nodup]
      congr 1; ext u; rw [List.mem_toFinset, hmem_iff]
    have hqbuf_len : qBuf.length = v.H.n := hqb.1
    have hQle_n : Q.length ≤ v.H.n := hqb.2.1
    sep_step
    sep_for (fun i (bestY : ℕ × ℕ) =>
        ⟨[adjA, heToA, heNextA, visA, qA, v.s, Q.length, Q.length, x, bestY.1, i, bestY.2],
          i ≤ Q.length ∧ bestY.1 ∈ Q ∧ (∀ j < i, bestY.1 ≤ Q.getD j 0),
          30 * (Q.length - i) + 10,
          [Assn.list adjA v.adjHead, Assn.list heToA v.heTo, Assn.list heNextA v.heNext,
           Assn.list visA vis, Assn.list qA qBuf]⟩) with ⟨best, y⟩
    · have hq_get : qBuf[i]'(by omega) = Q.getD i 0 := by
        rw [← List.getD_eq_getElem _ _ (by omega)]; exact hqb.2.2 i hhi
      have hqi_mem : Q.getD i 0 ∈ Q := by
        rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
      sep_step
      rw [hq_get]
      sep_step
      · sep_step
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
        · exact le_trans (le_of_lt hcond_1) (hinv_2 j hjlt)
        · exact le_rfl
      · sep_step
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
        · exact hinv_2 j hjlt
        · omega
    · have hbest_le : ∀ u ∈ Q, best ≤ u := by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
        rw [← List.getD_eq_getElem _ _ hj]
        exact hinv_2 j hj
      have hroot_eq : best = rootOf v.H v.F v.s :=
        compBfs_min_eq_rootOf hV hs hmem_iff hinv_1 hbest_le
      have Hvis1 : ∀ u ∈ compVerts v.H v.F v.s, vis.getD u 0 = 1 :=
        fun u hu => hgd.vis_eq_one u (hcomp_in u hu)
      have Hvis0 : ∀ u < v.H.n, u ∉ compVerts v.H v.F v.s → vis.getD u 0 = v.vis₀.getD u 0 :=
        fun u hu hnot => hgd.vis_eq_old u hu (fun hm => hnot (hgd.mem_comp u hm))
      have hvis_len := hgd.vis_len
      sep_run
    · have hdeg_end : chainDegSum v.heChains (Q.take Q.length).toFinset ≤
          chainDegSum v.heChains (compVerts v.H v.F v.s) :=
        chainDegSum_mono fun u hu => hgd.mem_comp u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
      rw [hQlen_eq] at hdeg_end ⊢; omega
  · simp [compBfsCost, chainDegSum]; omega

end Arboricity.Star

