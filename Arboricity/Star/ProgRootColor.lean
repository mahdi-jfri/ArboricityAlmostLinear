module

public import Arboricity.Star.ProgRootPass2
public import Arboricity.Star.ProgRootAdj
public import WordRAM.Syntax

/-!
# Star insertion, Step 2b: Rooting all components of one old color

This file composes the Step 2b helpers (`ProgRootAdj`, `ProgRootPass1`, `ProgRootPass2`) into
two procedures for processing a single old color `j` (Section 3.5):

* `starRootColorComps`: iterates over the `tLen` vertices in `touched`, running `starCompBfs`
  (Pass 1) and `starDirectTree` (Pass 2) on each unvisited component in `O(|T| + ∑_{v ∈ T} deg(v))`
  total steps.
* `starProcessColor`: builds the half-edge adjacency list (`starBuildColorAdj`), roots and directs
  all components (`starRootColorComps`), fills `edgeCN1`/`edgeCN2` (`starFillEdgeCN`), and clears
  `adjHead`, `vis`, `vDepth`, `vCN` back to all zeros (`starClearColor`), in `O(|E_j| + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Graph helpers for component decomposition within one old color -/

private theorem compVerts_subset_touched {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {j : ℕ}
    {T : List ℕ} (hT : ∀ u, u ∈ T ↔ HasOldColorAt H r c u j) {s : ℕ} (hs : s ∈ T) :
    compVerts H (oldColorEdges H r c j) s ⊆ T.toFinset := by
  intro u hu
  rw [List.mem_toFinset, hT]
  have hreach := (mem_compVerts.mp hu).2
  obtain ⟨steps, hw⟩ := hreach
  cases hw with
  | nil _ => exact (hT s).mp hs
  | cons he hj hw' =>
    -- Walk has at least one edge; take the last edge meeting u
    have hlast : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
        H.IsWalk (oldColorEdges H r c j) a st b → st ≠ [] →
        ∃ e ∈ oldColorEdges H r c j, H.IsMeeting {b} e := by
      intro a b st hwk hne
      induction hwk with
      | nil _ => exact absurd rfl hne
      | @cons u₁ v₁ w₁ e₁ rest he₁ hj₁ hrest ih =>
        cases rest with
        | nil =>
          cases hrest
          refine ⟨e₁, he₁, ?_⟩
          rw [isMeeting_singleton_iff_of_lt he₁.1.1]
          have hje0 : H.Joins e₁ (edgeFst H e₁) (edgeSnd H e₁) := by
            have hm : e₁ < H.edges.length := he₁.1.1
            left
            simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some,
              Option.getD_some, Prod.mk.eta]
          rcases hj₁.eq_endpoints hje0 with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr h2.symm
          · exact Or.inl h2.symm
        | cons _ _ => exact ih (List.cons_ne_nil _ _)
    obtain ⟨e', he', hm'⟩ := hlast (.cons he hj hw') (List.cons_ne_nil _ _)
    exact ⟨e', he'.1.1, he'.1.2, he'.2, hm'⟩

private theorem compVerts_eq_root {H : Multigraph} {F : Set ℕ} (s : ℕ) :
    compVerts H F (rootOf H F s) = compVerts H F s := by
  ext u
  simp only [mem_compVerts]
  have hr := rootOf_reachable H F s
  exact ⟨fun ⟨hu, h⟩ => ⟨hu, reachableIn_trans (reachableIn_symm hr) h⟩,
         fun ⟨hu, h⟩ => ⟨hu, reachableIn_trans hr h⟩⟩

private theorem card_sdiff_add_card {s t : Finset ℕ} (h : t ⊆ s) :
    (s \ t).card + t.card = s.card := by
  have h1 := Finset.card_sdiff_add_card_eq_card h
  exact h1

private theorem chainDegSum_sdiff_add {heChains : ℕ → List ℕ} {s t : Finset ℕ} (h : t ⊆ s) :
    chainDegSum heChains (s \ t) + chainDegSum heChains t = chainDegSum heChains s := by
  unfold chainDegSum
  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

/-! ### Part 1: Rooting all components of color `j` (`starRootColorComps`) -/

/-- Iterate over the `tLen` touched vertices of color `j`; for each unvisited vertex (`vis[s] == 0`),
find its component's minimum vertex via `compBfsP` and direct its tree via `directTreeP`. -/
wram_def starRootColorComps (compBfsP directTreeP : ℕ)
    (adjHead, heTo, heEdge, heNext, vis, vDepth, vCN, queue, touched,
     origTail, cnVert, cnCost, m, tLen, numCN) {
  ti := 0
  while (ti < tLen) {
    s := mem[touched + ti]
    vs := mem[vis + s]
    if (vs == 0) {
      rt := compBfsP(adjHead, heTo, heNext, vis, queue, s)
      numCN := directTreeP(adjHead, heTo, heEdge, heNext, vis, vDepth, vCN, queue,
        origTail, cnVert, cnCost, m, rt, numCN)
      ti := ti + 1
      skip
    } else {
      ti := ti + 1
      skip
    }
  }
  return numCN
}

/-- Named value for `starRootColorComps`. -/
structure RootColorCompsVal where
  H : Multigraph
  r : ℕ
  k : ℕ
  c : ℕ → ℕ
  j : ℕ
  numCN0 : ℕ
  T : List ℕ
  tBuf : List ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  heChains : ℕ → List ℕ
  qBuf₀ : List ℕ
  origTail₀ : List ℕ
  cnVert₀ : List ℕ
  cnCost₀ : List ℕ

/-- Cost of `starRootColorComps`: linear in `|T|` and `chainDegSum heChains T.toFinset`. -/
def rootColorCompsCost (v : RootColorCompsVal) : ℕ :=
  500 * v.T.length + 300 * chainDegSum v.heChains v.T.toFinset + 40

/-- Specification of `starRootColorComps`. -/
def starRootColorCompsSpec (w : ℕ) : Spec RootColorCompsVal where
  pre v args := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ)
      (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ) (tA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA, tA,
        origA, cnVertA, cnCostA, v.H.m, v.T.length, v.numCN0] ∧
      v.H.IsValid ∧ v.H.IsColoringOff v.k v.c {v.r} ∧
      1 ≤ v.j ∧ v.j ≤ v.k ∧
      v.T.Nodup ∧ QueueBuf v.H.n v.T v.tBuf ∧
      (∀ u, u ∈ v.T ↔ HasOldColorAt v.H v.r v.c u v.j) ∧
      ColorAdj v.H (oldColorEdges v.H v.r v.c v.j) v.adjHead v.heTo v.heEdge v.heNext v.heChains ∧
      v.numCN0 + v.T.length ≤ 2 * v.H.m ∧
      v.qBuf₀.length = v.H.n ∧ v.origTail₀.length = v.H.m ∧
      v.cnVert₀.length = 2 * v.H.m ∧ v.cnCost₀.length = 2 * v.H.m ∧
      v.H.n < 2 ^ w ∧ 2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list visA (List.replicate v.H.n 0) *
    Assn.list vDepthA (List.replicate v.H.n 0) *
    Assn.list vCNA (List.replicate v.H.n 0) *
    Assn.list qA v.qBuf₀ *
    Assn.list tA v.tBuf *
    Assn.list origA v.origTail₀ *
    Assn.list cnVertA v.cnVert₀ *
    Assn.list cnCostA v.cnCost₀
  post v args ret := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ)
      (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ) (tA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ)
      (vis : List ℕ) (vDepth : List ℕ) (vCN : List ℕ) (qBuf : List ℕ)
      (otBuf : List ℕ) (cnVert : List ℕ) (cnCost : List ℕ) (D : List ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA, tA,
        origA, cnVertA, cnCostA, v.H.m, v.T.length, v.numCN0] ∧
      ret = v.numCN0 + D.length ∧
      D.Nodup ∧ (∀ u, u ∈ D ↔ u ∈ v.T) ∧
      vis.length = v.H.n ∧ vDepth.length = v.H.n ∧ vCN.length = v.H.n ∧
      qBuf.length = v.H.n ∧ otBuf.length = v.H.m ∧
      cnVert.length = 2 * v.H.m ∧ cnCost.length = 2 * v.H.m ∧
      (∀ u < v.H.n, u ∉ v.T →
        vis.getD u 0 = 0 ∧ vDepth.getD u 0 = 0 ∧ vCN.getD u 0 = 0) ∧
      (∀ i (hi : i < D.length),
        vCN.getD (D[i]'hi) 0 = v.numCN0 + i ∧
        cnVert.getD (v.numCN0 + i) 0 = D[i]'hi ∧
        cnCost.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (D[i]'hi)) ∧
      (∀ i < v.numCN0, cnVert.getD i 0 = v.cnVert₀.getD i 0 ∧
        cnCost.getD i 0 = v.cnCost₀.getD i 0) ∧
      (∀ e ∈ oldColorEdges v.H v.r v.c v.j, otBuf.getD e 0 = origTail v.H v.r v.c e) ∧
      (∀ e < v.H.m, e ∉ oldColorEdges v.H v.r v.c v.j →
        otBuf.getD e 0 = v.origTail₀.getD e 0)⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list visA vis *
    Assn.list vDepthA vDepth *
    Assn.list vCNA vCN *
    Assn.list qA qBuf *
    Assn.list tA v.tBuf *
    Assn.list origA otBuf *
    Assn.list cnVertA cnVert *
    Assn.list cnCostA cnCost

private structure RootCompsSt where
  ti : ℕ
  s : ℕ
  vs : ℕ
  rt : ℕ
  vis : List ℕ
  vDepth : List ℕ
  vCN : List ℕ
  qBuf : List ℕ
  otBuf : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ
  D : List ℕ

/-- Loop invariant for `starRootColorComps` after inspecting `ti` vertices of `T`. -/
private structure RootCompsGood (v : RootColorCompsVal) (st : RootCompsSt) : Prop where
  ti_le : st.ti ≤ v.T.length
  D_nodup : st.D.Nodup
  D_sub : ∀ u ∈ st.D, u ∈ v.T
  D_closed : ∀ u ∈ st.D, ∀ x, ReachableIn v.H (oldColorEdges v.H v.r v.c v.j) u x → x ∈ st.D
  prefix_in_D : ∀ i < st.ti, v.T.getD i 0 ∈ st.D
  vis_len : st.vis.length = v.H.n
  vd_len : st.vDepth.length = v.H.n
  vcn_len : st.vCN.length = v.H.n
  q_len : st.qBuf.length = v.H.n
  ot_len : st.otBuf.length = v.H.m
  cnv_len : st.cnVert.length = 2 * v.H.m
  cnc_len : st.cnCost.length = 2 * v.H.m
  vis_two : ∀ u ∈ st.D, st.vis.getD u 0 = 2
  zero_out : ∀ u < v.H.n, u ∉ st.D →
    st.vis.getD u 0 = 0 ∧ st.vDepth.getD u 0 = 0 ∧ st.vCN.getD u 0 = 0
  cn_eq : ∀ i (hi : i < st.D.length),
    st.vCN.getD (st.D[i]'hi) 0 = v.numCN0 + i ∧
    st.cnVert.getD (v.numCN0 + i) 0 = st.D[i]'hi ∧
    st.cnCost.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (st.D[i]'hi)
  cn_old : ∀ i < v.numCN0,
    st.cnVert.getD i 0 = v.cnVert₀.getD i 0 ∧ st.cnCost.getD i 0 = v.cnCost₀.getD i 0
  ot_done : ∀ e ∈ oldColorEdges v.H v.r v.c v.j,
    edgeFst v.H e ∈ st.D → st.otBuf.getD e 0 = origTail v.H v.r v.c e
  ot_old : ∀ e < v.H.m,
    (e ∉ oldColorEdges v.H v.r v.c v.j ∨ (edgeFst v.H e ∉ st.D ∧ edgeSnd v.H e ∉ st.D)) →
    st.otBuf.getD e 0 = v.origTail₀.getD e 0

/-- Step lemma for `RootCompsGood` after running Pass 1 + Pass 2 on an unvisited vertex `s`. -/
private theorem rootCompsGood_step {v : RootColorCompsVal} {s : ℕ} {st : RootCompsSt}
    (hV : v.H.IsValid) (hT : ∀ u, u ∈ v.T ↔ HasOldColorAt v.H v.r v.c u v.j)
    (hgd : RootCompsGood v st) (hti : st.ti < v.T.length) (hs_eq : s = v.T.getD st.ti 0)
    (hs_notD : s ∉ st.D)
    {vis' vDepth' vCN' qBuf' otBuf' cnVert' cnCost' Q : List ℕ}
    (hQnd : Q.Nodup)
    (hQiff : ∀ u, u ∈ Q ↔ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s)
    (hvl : vis'.length = v.H.n) (hvdl : vDepth'.length = v.H.n) (hvcnl : vCN'.length = v.H.n)
    (hql : qBuf'.length = v.H.n) (hotl : otBuf'.length = v.H.m)
    (hcnvl : cnVert'.length = 2 * v.H.m) (hcncl : cnCost'.length = 2 * v.H.m)
    (hvis2 : ∀ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s, vis'.getD u 0 = 2)
    (hvis_out : ∀ u < v.H.n, u ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s →
      vis'.getD u 0 = st.vis.getD u 0)
    (hvd_out : ∀ u < v.H.n, u ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s →
      vDepth'.getD u 0 = st.vDepth.getD u 0)
    (hcn_new : ∀ i (hi : i < Q.length),
      vCN'.getD (Q[i]'hi) 0 = v.numCN0 + st.D.length + i ∧
      cnVert'.getD (v.numCN0 + st.D.length + i) 0 = Q[i]'hi ∧
      cnCost'.getD (v.numCN0 + st.D.length + i) 0 = colorCost v.H v.r v.c v.j (Q[i]'hi))
    (hvcn_out : ∀ u < v.H.n, u ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s →
      vCN'.getD u 0 = st.vCN.getD u 0)
    (hcn_old' : ∀ i < v.numCN0 + st.D.length,
      cnVert'.getD i 0 = st.cnVert.getD i 0 ∧ cnCost'.getD i 0 = st.cnCost.getD i 0)
    (hot_new : ∀ e ∈ oldColorEdges v.H v.r v.c v.j,
      edgeFst v.H e ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s →
      otBuf'.getD e 0 = origTail v.H v.r v.c e)
    (hot_out : ∀ e < v.H.m,
      (e ∉ oldColorEdges v.H v.r v.c v.j ∨
        (edgeFst v.H e ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s ∧
         edgeSnd v.H e ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) s)) →
      otBuf'.getD e 0 = st.otBuf.getD e 0) :
    RootCompsGood v
      ⟨st.ti + 1, s, 0, rootOf v.H (oldColorEdges v.H v.r v.c v.j) s,
        vis', vDepth', vCN', qBuf', otBuf', cnVert', cnCost', st.D ++ Q⟩ := by
  set F := oldColorEdges v.H v.r v.c v.j
  have hs_inT : s ∈ v.T := by
    rw [hs_eq, List.getD_eq_getElem _ _ hti]; exact List.getElem_mem hti
  have hs_lt : s < v.H.n := by
    obtain ⟨e, hem, _, _, hm⟩ := (hT s).mp hs_inT
    rw [isMeeting_singleton_iff_of_lt hem] at hm
    rcases hm with rfl | rfl
    · exact edgeFst_lt hV hem
    · exact edgeSnd_lt hV hem
  have hdisj : ∀ u, u ∈ st.D → u ∉ Q := by
    intro u huD huQ
    have hreach := (mem_compVerts.mp ((hQiff u).mp huQ)).2
    exact hs_notD (hgd.D_closed u huD s (reachableIn_symm hreach))
  have hCsubT : compVerts v.H F s ⊆ v.T.toFinset := compVerts_subset_touched hT hs_inT
  refine {
    ti_le := by dsimp only; omega
    D_nodup := List.nodup_append.mpr ⟨hgd.D_nodup, hQnd, fun a ha b hb h => hdisj a ha (h ▸ hb)⟩
    D_sub := fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact hgd.D_sub u hu
      · exact List.mem_toFinset.mp (hCsubT ((hQiff u).mp hu))
    D_closed := fun u hu x hux => by
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (hgd.D_closed u hu x hux)
      · have hsu := (mem_compVerts.mp ((hQiff u).mp hu)).2
        have hxlt : x < v.H.n := by
          obtain ⟨steps, hw⟩ := hux
          have hmem : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
              v.H.IsWalk F a st b → a < v.H.n → b < v.H.n := by
            intro a b st hwk ha
            induction hwk with
            | nil _ => exact ha
            | cons _ hj _ ih => exact ih (hj.endpoints_lt hV).2.1
          exact hmem hw (mem_compVerts.mp ((hQiff u).mp hu)).1
        exact List.mem_append_right _ ((hQiff x).mpr (mem_compVerts.mpr ⟨hxlt, reachableIn_trans hsu hux⟩))
    prefix_in_D := fun i hi => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · exact List.mem_append_left _ (hgd.prefix_in_D i hilt)
      · rw [← hs_eq]
        exact List.mem_append_right _ ((hQiff s).mpr (mem_compVerts.mpr ⟨hs_lt, reachableIn_refl _ _ _⟩))
    vis_len := hvl
    vd_len := hvdl
    vcn_len := hvcnl
    q_len := hql
    ot_len := hotl
    cnv_len := hcnvl
    cnc_len := hcncl
    vis_two := fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · have hult : u < v.H.n := by
          obtain ⟨e, hem, _, _, hm⟩ := (hT u).mp (hgd.D_sub u hu)
          rw [isMeeting_singleton_iff_of_lt hem] at hm
          rcases hm with rfl | rfl
          · exact edgeFst_lt hV hem
          · exact edgeSnd_lt hV hem
        rw [hvis_out u hult (fun hm => hdisj u hu ((hQiff u).mpr hm))]
        exact hgd.vis_two u hu
      · exact hvis2 u ((hQiff u).mp hu)
    zero_out := fun u hu hnot => by
      have hnotD : u ∉ st.D := fun h => hnot (List.mem_append_left _ h)
      have hnotC : u ∉ compVerts v.H F s := fun h => hnot (List.mem_append_right _ ((hQiff u).mpr h))
      rw [hvis_out u hu hnotC, hvd_out u hu hnotC, hvcn_out u hu hnotC]
      exact hgd.zero_out u hu hnotD
    cn_eq := fun i hi => by
      simp only [List.length_append] at hi
      by_cases hilt : i < st.D.length
      · rw [List.getElem_append_left hilt]
        have huD : st.D[i]'hilt ∈ st.D := List.getElem_mem hilt
        have hult : st.D[i]'hilt < v.H.n := by
          obtain ⟨e, hem, _, _, hm⟩ := (hT _).mp (hgd.D_sub _ huD)
          rw [isMeeting_singleton_iff_of_lt hem] at hm
          rcases hm with h1 | h1
          · rw [← h1]; exact edgeFst_lt hV hem
          · rw [← h1]; exact edgeSnd_lt hV hem
        have hnotC : st.D[i]'hilt ∉ compVerts v.H F s := fun h => hdisj _ huD ((hQiff _).mpr h)
        rw [hvcn_out _ hult hnotC, (hcn_old' (v.numCN0 + i) (by omega)).1,
          (hcn_old' (v.numCN0 + i) (by omega)).2]
        exact hgd.cn_eq i hilt
      · have hge : st.D.length ≤ i := Nat.le_of_not_lt hilt
        have hk : i - st.D.length < Q.length := by omega
        rw [List.getElem_append_right hge]
        have h := hcn_new (i - st.D.length) hk
        have heq : v.numCN0 + st.D.length + (i - st.D.length) = v.numCN0 + i := by omega
        rw [heq] at h
        exact h
    cn_old := fun i hi => by
      have h := hcn_old' i (by omega)
      have h0 := hgd.cn_old i hi
      exact ⟨h.1.trans h0.1, h.2.trans h0.2⟩
    ot_done := fun e he hmem => by
      rcases List.mem_append.mp hmem with hmem | hmem
      · have hnotC1 : edgeFst v.H e ∉ compVerts v.H F s :=
          fun h => hdisj _ hmem ((hQiff _).mpr h)
        have hje : v.H.Joins e (edgeFst v.H e) (edgeSnd v.H e) := by
          have hm : e < v.H.edges.length := he.1.1
          left
          simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some,
            Option.getD_some, Prod.mk.eta]
        have hnotC2 : edgeSnd v.H e ∉ compVerts v.H F s := fun h => by
          have hreach := (mem_compVerts.mp h).2
          exact hnotC1 (mem_compVerts.mpr ⟨edgeFst_lt hV he.1.1,
            reachableIn_trans hreach (reachableIn_step he hje.symm)⟩)
        rw [hot_out e he.1.1 (Or.inr ⟨hnotC1, hnotC2⟩)]
        exact hgd.ot_done e he hmem
      · exact hot_new e he ((hQiff _).mp hmem)
    ot_old := fun e he hcond => by
      rcases hcond with hnotF | ⟨h1, h2⟩
      · rw [hot_out e he (Or.inl hnotF)]
        exact hgd.ot_old e he (Or.inl hnotF)
      · have hnotD1 : edgeFst v.H e ∉ st.D := fun h => h1 (List.mem_append_left _ h)
        have hnotD2 : edgeSnd v.H e ∉ st.D := fun h => h2 (List.mem_append_left _ h)
        have hnotC1 : edgeFst v.H e ∉ compVerts v.H F s := fun h => h1 (List.mem_append_right _ ((hQiff _).mpr h))
        have hnotC2 : edgeSnd v.H e ∉ compVerts v.H F s := fun h => h2 (List.mem_append_right _ ((hQiff _).mpr h))
        rw [hot_out e he (Or.inr ⟨hnotC1, hnotC2⟩)]
        exact hgd.ot_old e he (Or.inr ⟨hnotD1, hnotD2⟩)
  }

/-- Explicit cost proof for `starRootColorComps`. -/
theorem starRootColorComps_meets {w : ℕ} {p : Program} {f compBfsP directTreeP : ℕ}
    (hp : p.procs[f]? = some (starRootColorComps compBfsP directTreeP))
    (hbfs : Meets w p compBfsP ((starCompBfsSpec w).withCost fun v _ => compBfsCost v))
    (hdir : Meets w p directTreeP ((starDirectTreeSpec w).withCost fun v _ => directTreeCost v)) :
    Meets w p f ((starRootColorCompsSpec w).withCost fun v _ => rootColorCompsCost v) := by
  sep_enter v with hV hcol hj1 hjk hTnd hqb hTiff hadj hcn_bd hq0 hot0 hcnv0 hcnc0 hn hm2
  set F := oldColorEdges v.H v.r v.c v.j
  have hF : v.H.IsForest F := oldColorEdges_isForest hcol hj1 hjk
  have htlen := hqb.1
  have hTle_n := hqb.2.1
  have hgd0 : RootCompsGood v ⟨0, 0, 0, 0, List.replicate v.H.n 0, List.replicate v.H.n 0,
      List.replicate v.H.n 0, v.qBuf₀, v.origTail₀, v.cnVert₀, v.cnCost₀, []⟩ := {
    ti_le := Nat.zero_le _
    D_nodup := List.nodup_nil
    D_sub := fun _ h => by simp at h
    D_closed := fun _ h => by simp at h
    prefix_in_D := fun _ h => by dsimp only at h; omega
    vis_len := List.length_replicate
    vd_len := List.length_replicate
    vcn_len := List.length_replicate
    q_len := hq0
    ot_len := hot0
    cnv_len := hcnv0
    cnc_len := hcnc0
    vis_two := fun _ h => by simp at h
    zero_out := fun u hu _ => by
      rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_replicate]
      exact ⟨rfl, rfl, rfl⟩
    cn_eq := fun _ hi => by simp at hi
    cn_old := fun _ _ => ⟨rfl, rfl⟩
    ot_done := fun _ _ h => by simp at h
    ot_old := fun _ _ _ => rfl
  }
  sep_step
  sep_while (fun st : RootCompsSt =>
      (⟨[adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA, tA,
          origA, cnVertA, cnCostA, v.H.m, v.T.length, v.numCN0 + st.D.length,
          st.ti, st.s, st.vs, st.rt],
        RootCompsGood v st,
        30 * (v.T.length - st.ti) + 450 * (v.T.toFinset \ st.D.toFinset).card +
          280 * chainDegSum v.heChains (v.T.toFinset \ st.D.toFinset) + 15,
        [Assn.list adjA v.adjHead, Assn.list heToA v.heTo, Assn.list heEdgeA v.heEdge,
         Assn.list heNextA v.heNext, Assn.list visA st.vis, Assn.list vDepthA st.vDepth,
         Assn.list vCNA st.vCN, Assn.list qA st.qBuf, Assn.list tA v.tBuf,
         Assn.list origA st.otBuf, Assn.list cnVertA st.cnVert, Assn.list cnCostA st.cnCost]⟩ : SInv))
    (fun st => v.T.length - st.ti)
    from ⟨0, 0, 0, 0, List.replicate v.H.n 0, List.replicate v.H.n 0, List.replicate v.H.n 0,
      v.qBuf₀, v.origTail₀, v.cnVert₀, v.cnCost₀, []⟩
    with st
  · have hgd := hinv
    have hvl := hgd.vis_len
    have hvdl := hgd.vd_len
    have hvcnl := hgd.vcn_len
    have hql := hgd.q_len
    have hotl := hgd.ot_len
    have hcnvl := hgd.cnv_len
    have hcncl := hgd.cnc_len
    have ht_get : v.tBuf[st.ti]'(by omega) = v.T.getD st.ti 0 := by
      rw [← List.getD_eq_getElem _ _ (by omega)]; exact hqb.2.2 st.ti hcond
    have hs_inT : v.T.getD st.ti 0 ∈ v.T := by
      rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
    have hs_lt : v.T.getD st.ti 0 < v.H.n := by
      obtain ⟨e, hem, _, _, hm⟩ := (hTiff _).mp hs_inT
      rw [isMeeting_singleton_iff_of_lt hem] at hm
      rcases hm with h1 | h1
      · rw [← h1]; exact edgeFst_lt hV hem
      · rw [← h1]; exact edgeSnd_lt hV hem
    sep_step
    rw [ht_get] at hs
    subst hs
    sep_step
    have hvs_get : st.vis[v.T.getD st.ti 0]'(by omega) = st.vis.getD (v.T.getD st.ti 0) 0 :=
      (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hvs_get] at hvs
    subst hvs
    sep_step
    · -- vis[s] == 0: unvisited component
      have hs_notD : v.T.getD st.ti 0 ∉ st.D := fun hm => by
        rw [hgd.vis_two _ hm] at hcond_1; omega
      have hCsubU : compVerts v.H F (v.T.getD st.ti 0) ⊆ v.T.toFinset \ st.D.toFinset := by
        intro u hu
        rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
        refine ⟨List.mem_toFinset.mp (compVerts_subset_touched hTiff hs_inT hu), fun huD => ?_⟩
        exact hs_notD (hgd.D_closed u huD _ (reachableIn_symm (mem_compVerts.mp hu).2))
      have hC_zero : ∀ u ∈ compVerts v.H F (v.T.getD st.ti 0), st.vis.getD u 0 = 0 := fun u hu => by
        have hult := (mem_compVerts.mp hu).1
        have hnotD : u ∉ st.D := fun h =>
          (Finset.mem_sdiff.mp (hCsubU hu)).2 (List.mem_toFinset.mpr h)
        exact (hgd.zero_out u hult hnotD).1
      have hC_card_pos : 1 ≤ (compVerts v.H F (v.T.getD st.ti 0)).card :=
        Finset.card_pos.mpr ⟨v.T.getD st.ti 0, mem_compVerts.mpr ⟨hs_lt, reachableIn_refl _ _ _⟩⟩
      have hcard_split := card_sdiff_add_card hCsubU
      have hdeg_split := chainDegSum_sdiff_add (heChains := v.heChains) hCsubU
      have hDsubT : st.D.toFinset ⊆ v.T.toFinset := fun u hu =>
        List.mem_toFinset.mpr (hgd.D_sub u (List.mem_toFinset.mp hu))
      have hD_card : st.D.length = st.D.toFinset.card := (List.toFinset_card_of_nodup hgd.D_nodup).symm
      have hT_card : v.T.length = v.T.toFinset.card := (List.toFinset_card_of_nodup hTnd).symm
      have hDU_card : (v.T.toFinset \ st.D.toFinset).card + st.D.toFinset.card = v.T.toFinset.card :=
        card_sdiff_add_card hDsubT
      have hcn_C_bd : v.numCN0 + st.D.length + (compVerts v.H F (v.T.getD st.ti 0)).card ≤ 2 * v.H.m := by
        omega
      have h1w : 1 < 2 ^ w := by omega
      let bfsArg : CompBfsVal :=
        ⟨v.H, F, v.T.getD st.ti 0, v.adjHead, v.heTo, v.heEdge, v.heNext, v.heChains, st.vis, st.qBuf⟩
      sep_step from bfsArg
      have hrt_eq : rt = rootOf v.H F (v.T.getD st.ti 0) := by assumption
      rename' vis' => vis1, qBuf' => qBuf1
      have hvis1_len : vis1.length = v.H.n := by assumption
      have hq1_len : qBuf1.length = v.H.n := by assumption
      have hvis1_one : ∀ u ∈ compVerts v.H F (v.T.getD st.ti 0), vis1.getD u 0 = 1 := by assumption
      have hvis1_out : ∀ u < v.H.n, u ∉ compVerts v.H F (v.T.getD st.ti 0) →
          vis1.getD u 0 = st.vis.getD u 0 := by assumption
      have hCeq : compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) = compVerts v.H F (v.T.getD st.ti 0) :=
        compVerts_eq_root _
      have hrt_lt : rootOf v.H F (v.T.getD st.ti 0) < v.H.n := by
        have hle := rootOf_le_of_reachable (reachableIn_refl v.H F (v.T.getD st.ti 0))
        omega
      have hrt_idem : rootOf v.H F (rootOf v.H F (v.T.getD st.ti 0)) = rootOf v.H F (v.T.getD st.ti 0) :=
        rootOf_idem _ _ _
      have hcn_C_bd' : v.numCN0 + st.D.length + (compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0))).card ≤ 2 * v.H.m := by
        rwa [hCeq]
      have hvis1_one' : ∀ u ∈ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)), vis1.getD u 0 = 1 :=
        fun u hu => hvis1_one u (hCeq ▸ hu)
      let dirArg : DirectTreeVal :=
        ⟨v.H, v.r, v.c, v.j, rootOf v.H F (v.T.getD st.ti 0), v.numCN0 + st.D.length,
         v.adjHead, v.heTo, v.heEdge, v.heNext, v.heChains,
         vis1, st.vDepth, st.vCN, qBuf1, st.otBuf, st.cnVert, st.cnCost⟩
      rw [hrt_eq]
      sep_step from dirArg
      have hret_eq : numCN = v.numCN0 + st.D.length + Q.length := by assumption
      have hQnd : Q.Nodup := by assumption
      have hQiff_rt : ∀ u, u ∈ Q ↔ u ∈ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) := by assumption
      have hvis2_len : vis'.length = v.H.n := by assumption
      have hvd2_len : vDepth'.length = v.H.n := by assumption
      have hvcn2_len : vCN'.length = v.H.n := by assumption
      have hq2_len : qBuf'.length = v.H.n := by assumption
      have hot2_len : origTail'.length = v.H.m := by assumption
      have hcnv2_len : cnVert'.length = 2 * v.H.m := by assumption
      have hcnc2_len : cnCost'.length = 2 * v.H.m := by assumption
      have hvis2_two : ∀ u ∈ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)), vis'.getD u 0 = 2 := by assumption
      have hvis2_out : ∀ u < v.H.n, u ∉ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) →
          vis'.getD u 0 = vis1.getD u 0 := by assumption
      have hvd2_out : ∀ u < v.H.n, u ∉ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) →
          vDepth'.getD u 0 = st.vDepth.getD u 0 := by assumption
      have hcn2_new : ∀ i (hi : i < Q.length),
          vCN'.getD (Q[i]'hi) 0 = v.numCN0 + st.D.length + i ∧
          cnVert'.getD (v.numCN0 + st.D.length + i) 0 = Q[i]'hi ∧
          cnCost'.getD (v.numCN0 + st.D.length + i) 0 = colorCost v.H v.r v.c v.j (Q[i]'hi) := by assumption
      have hvcn2_out : ∀ u < v.H.n, u ∉ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) →
          vCN'.getD u 0 = st.vCN.getD u 0 := by assumption
      have hcn2_old : ∀ i < v.numCN0 + st.D.length,
          cnVert'.getD i 0 = st.cnVert.getD i 0 ∧ cnCost'.getD i 0 = st.cnCost.getD i 0 := by assumption
      have hot2_new : ∀ e ∈ F, edgeFst v.H e ∈ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) →
          origTail'.getD e 0 = origTail v.H v.r v.c e := by assumption
      have hot2_out : ∀ e < v.H.m,
          (e ∉ F ∨ (edgeFst v.H e ∉ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)) ∧
                    edgeSnd v.H e ∉ compVerts v.H F (rootOf v.H F (v.T.getD st.ti 0)))) →
          origTail'.getD e 0 = st.otBuf.getD e 0 := by assumption
      have hQiff : ∀ u, u ∈ Q ↔ u ∈ compVerts v.H F (v.T.getD st.ti 0) := fun u => by
        rw [hQiff_rt u, hCeq]
      have hgd' := rootCompsGood_step hV hTiff hgd hcond rfl hs_notD hQnd hQiff
        hvis2_len hvd2_len hvcn2_len hq2_len hot2_len hcnv2_len hcnc2_len
        (fun u hu => hvis2_two u (hCeq.symm ▸ hu))
        (fun u hu hnot => (hvis2_out u hu (by rwa [hCeq])).trans (hvis1_out u hu hnot))
        (fun u hu hnot => hvd2_out u hu (by rwa [hCeq]))
        hcn2_new
        (fun u hu hnot => hvcn2_out u hu (by rwa [hCeq]))
        hcn2_old
        (fun e he hm => hot2_new e he (hCeq.symm ▸ hm))
        (fun e he hc => hot2_out e he (by simpa only [hCeq] using hc))
      have hsdiff_eq : v.T.toFinset \ (st.D ++ Q).toFinset =
          (v.T.toFinset \ st.D.toFinset) \ compVerts v.H F (v.T.getD st.ti 0) := by
        ext u; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, hQiff]
        tauto
      have hDQ_len : v.numCN0 + (st.D ++ Q).length = v.numCN0 + st.D.length + Q.length := by
        simp [Nat.add_assoc]
      sep_step
      subst hti
      dsimp only [dirArg]
      refine SE.nop rfl rfl ?_
      rw [hret_eq, ← hDQ_len]
      sep_exists (⟨st.ti + 1, v.T.getD st.ti 0, 0, rootOf v.H F (v.T.getD st.ti 0),
          vis', vDepth', vCN', qBuf', origTail', cnVert', cnCost', st.D ++ Q⟩ : RootCompsSt)
      · dsimp only [bfsArg, dirArg, compBfsCost, directTreeCost]
        rw [hCeq, hsdiff_eq]
        omega
    · -- vis[s] ≠ 0: already in D
      have hs_inD : v.T.getD st.ti 0 ∈ st.D := by
        by_contra hnot
        exact hcond_1 (hgd.zero_out _ hs_lt hnot).1
      have hgd' : RootCompsGood v
          ⟨st.ti + 1, v.T.getD st.ti 0, st.vis.getD (v.T.getD st.ti 0) 0, st.rt,
            st.vis, st.vDepth, st.vCN, st.qBuf, st.otBuf, st.cnVert, st.cnCost, st.D⟩ := {
        ti_le := by dsimp only; omega
        D_nodup := hgd.D_nodup
        D_sub := hgd.D_sub
        D_closed := hgd.D_closed
        prefix_in_D := fun i hi => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · exact hgd.prefix_in_D i hilt
          · exact hs_inD
        vis_len := hgd.vis_len
        vd_len := hgd.vd_len
        vcn_len := hgd.vcn_len
        q_len := hgd.q_len
        ot_len := hgd.ot_len
        cnv_len := hgd.cnv_len
        cnc_len := hgd.cnc_len
        vis_two := hgd.vis_two
        zero_out := hgd.zero_out
        cn_eq := hgd.cn_eq
        cn_old := hgd.cn_old
        ot_done := hgd.ot_done
        ot_old := hgd.ot_old
      }
      sep_step
      subst hti
      refine SE.nop rfl rfl ?_
      sep_exists (⟨st.ti + 1, v.T.getD st.ti 0, st.vis.getD (v.T.getD st.ti 0) 0, st.rt,
          st.vis, st.vDepth, st.vCN, st.qBuf, st.otBuf, st.cnVert, st.cnCost, st.D⟩ : RootCompsSt)
  · have hgd := hinv
    have hti_eq : st.ti = v.T.length := by have := hgd.ti_le; omega
    have hD_iff : ∀ u, u ∈ st.D ↔ u ∈ v.T := fun u =>
      ⟨hgd.D_sub u, fun huT => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huT
        rw [← List.getD_eq_getElem _ _ hi]
        exact hgd.prefix_in_D i (hti_eq ▸ hi)⟩
    have hD_nd := hgd.D_nodup
    have hvl := hgd.vis_len
    have hvdl := hgd.vd_len
    have hvcnl := hgd.vcn_len
    have hql := hgd.q_len
    have hotl := hgd.ot_len
    have hcnvl := hgd.cnv_len
    have hcncl := hgd.cnc_len
    have hzero_T : ∀ u < v.H.n, u ∉ v.T →
        st.vis.getD u 0 = 0 ∧ st.vDepth.getD u 0 = 0 ∧ st.vCN.getD u 0 = 0 :=
      fun u hu hnot => hgd.zero_out u hu (fun h => hnot ((hD_iff u).mp h))
    have hcn_eq := hgd.cn_eq
    have hcn_old := hgd.cn_old
    have hot_F : ∀ e ∈ F, st.otBuf.getD e 0 = origTail v.H v.r v.c e := fun e he => by
      have huT : edgeFst v.H e ∈ v.T :=
        (hTiff _).mpr ⟨e, he.1.1, he.1.2, he.2, (isMeeting_singleton_iff_of_lt he.1.1).mpr (Or.inl rfl)⟩
      exact hgd.ot_done e he ((hD_iff _).mpr huT)
    have hot_notF : ∀ e < v.H.m, e ∉ F → st.otBuf.getD e 0 = v.origTail₀.getD e 0 :=
      fun e he hnot => hgd.ot_old e he (Or.inl hnot)
    sep_step
  · have hcard : v.T.toFinset.card = v.T.length := List.toFinset_card_of_nodup hTnd
    simp only [List.toFinset_nil, Finset.sdiff_empty, rootColorCompsCost]
    rw [hcard]
    omega

/-! ### Part 2: Processing one old color completely (`starProcessColor`) -/

/-- Process one old color `j`: build its adjacency list, root and direct every component, record
`edgeCN1`/`edgeCN2` for edges of color `j`, and clear the size-`n` arrays back to all zeros. -/
wram_def starProcessColor (buildAdjP rootCompsP fillCNP clearP : ℕ)
    (eAddr, colorHead, colorNext, adjHead, heTo, heEdge, heNext, vis, vDepth, vCN,
     queue, touched, origTail, edgeCN1, edgeCN2, cnVert, cnCost, m, j, numCN) {
  tLen := buildAdjP(eAddr, colorHead, colorNext, adjHead, heTo, heEdge, heNext, touched, j)
  numCN := rootCompsP(adjHead, heTo, heEdge, heNext, vis, vDepth, vCN, queue, touched,
    origTail, cnVert, cnCost, m, tLen, numCN)
  z := fillCNP(eAddr, colorHead, colorNext, vCN, edgeCN1, edgeCN2, j)
  z := clearP(adjHead, vis, vDepth, vCN, touched, tLen)
  return numCN
}

/-- Named value for `starProcessColor`. -/
structure ProcessColorVal where
  H : Multigraph
  r : ℕ
  k : ℕ
  c : ℕ → ℕ
  j : ℕ
  numCN0 : ℕ
  colorHead : List ℕ
  colorNext : List ℕ
  heTo₀ : List ℕ
  heEdge₀ : List ℕ
  heNext₀ : List ℕ
  qBuf₀ : List ℕ
  tBuf₀ : List ℕ
  origTail₀ : List ℕ
  edgeCN1₀ : List ℕ
  edgeCN2₀ : List ℕ
  cnVert₀ : List ℕ
  cnCost₀ : List ℕ

/-- Cost of `starProcessColor`: `O(|E_j| + 1)`. -/
def processColorCost (v : ProcessColorVal) : ℕ :=
  2100 * (colorChain v.H.m v.c 0 v.j).length + 250

/-- Specification of `starProcessColor`. -/
def starProcessColorSpec (w : ℕ) : Spec ProcessColorVal where
  pre v args := ⨆ (eA : ℕ) (chA : ℕ) (cnA : ℕ) (adjA : ℕ)
      (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (visA : ℕ) (vdA : ℕ) (vcnA : ℕ)
      (qA : ℕ) (tA : ℕ) (origA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (cnvA : ℕ) (cncA : ℕ),
    ⌜args = [eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, visA, vdA, vcnA,
        qA, tA, origA, ec1A, ec2A, cnvA, cncA, v.H.m, v.j, v.numCN0] ∧
      v.H.IsValid ∧ v.H.IsColoringOff v.k v.c {v.r} ∧
      1 ≤ v.j ∧ v.j ≤ v.k ∧ v.k < v.H.m ∧
      LinkedBuckets (v.H.m + 1) v.H.m v.colorHead v.colorNext (colorChain v.H.m v.c 0) ∧
      v.numCN0 + 2 * (colorChain v.H.m v.c 0 v.j).length ≤ 2 * v.H.m ∧
      v.heTo₀.length = 2 * v.H.m ∧ v.heEdge₀.length = 2 * v.H.m ∧ v.heNext₀.length = 2 * v.H.m ∧
      v.qBuf₀.length = v.H.n ∧ v.tBuf₀.length = v.H.n ∧
      v.origTail₀.length = v.H.m ∧ v.edgeCN1₀.length = v.H.m ∧ v.edgeCN2₀.length = v.H.m ∧
      v.cnVert₀.length = 2 * v.H.m ∧ v.cnCost₀.length = 2 * v.H.m ∧
      v.H.n < 2 ^ w ∧ 2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list adjA (List.replicate v.H.n 0) *
    Assn.list heToA v.heTo₀ *
    Assn.list heEdgeA v.heEdge₀ *
    Assn.list heNextA v.heNext₀ *
    Assn.list visA (List.replicate v.H.n 0) *
    Assn.list vdA (List.replicate v.H.n 0) *
    Assn.list vcnA (List.replicate v.H.n 0) *
    Assn.list qA v.qBuf₀ *
    Assn.list tA v.tBuf₀ *
    Assn.list origA v.origTail₀ *
    Assn.list ec1A v.edgeCN1₀ *
    Assn.list ec2A v.edgeCN2₀ *
    Assn.list cnvA v.cnVert₀ *
    Assn.list cncA v.cnCost₀
  post v args ret := ⨆ (D : List ℕ) (eA : ℕ) (chA : ℕ) (cnA : ℕ) (adjA : ℕ)
      (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (visA : ℕ) (vdA : ℕ) (vcnA : ℕ)
      (qA : ℕ) (tA : ℕ) (origA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (cnvA : ℕ) (cncA : ℕ)
      (heTo : List ℕ) (heEdge : List ℕ) (heNext : List ℕ) (qBuf : List ℕ) (tBuf : List ℕ)
      (otBuf : List ℕ) (ec1 : List ℕ) (ec2 : List ℕ) (cnVert : List ℕ) (cnCost : List ℕ),
    ⌜args = [eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, visA, vdA, vcnA,
        qA, tA, origA, ec1A, ec2A, cnvA, cncA, v.H.m, v.j, v.numCN0] ∧
      ret = v.numCN0 + D.length ∧
      D.Nodup ∧ D.length ≤ 2 * (colorChain v.H.m v.c 0 v.j).length ∧
      (∀ u, u ∈ D ↔ HasOldColorAt v.H v.r v.c u v.j) ∧
      heTo.length = 2 * v.H.m ∧ heEdge.length = 2 * v.H.m ∧ heNext.length = 2 * v.H.m ∧
      qBuf.length = v.H.n ∧ tBuf.length = v.H.n ∧
      otBuf.length = v.H.m ∧ ec1.length = v.H.m ∧ ec2.length = v.H.m ∧
      cnVert.length = 2 * v.H.m ∧ cnCost.length = 2 * v.H.m ∧
      (∀ i (hi : i < D.length),
        cnVert.getD (v.numCN0 + i) 0 = D[i]'hi ∧
        cnCost.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (D[i]'hi)) ∧
      (∀ i < v.numCN0, cnVert.getD i 0 = v.cnVert₀.getD i 0 ∧
        cnCost.getD i 0 = v.cnCost₀.getD i 0) ∧
      (∀ e ∈ oldColorEdges v.H v.r v.c v.j,
        otBuf.getD e 0 = origTail v.H v.r v.c e ∧
        ec1.getD e 0 = v.numCN0 + D.idxOf (edgeFst v.H e) ∧
        ec2.getD e 0 = v.numCN0 + D.idxOf (edgeSnd v.H e)) ∧
      (∀ e < v.H.m, e ∉ oldColorEdges v.H v.r v.c v.j →
        otBuf.getD e 0 = v.origTail₀.getD e 0 ∧
        ec1.getD e 0 = v.edgeCN1₀.getD e 0 ∧
        ec2.getD e 0 = v.edgeCN2₀.getD e 0)⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list adjA (List.replicate v.H.n 0) *
    Assn.list heToA heTo *
    Assn.list heEdgeA heEdge *
    Assn.list heNextA heNext *
    Assn.list visA (List.replicate v.H.n 0) *
    Assn.list vdA (List.replicate v.H.n 0) *
    Assn.list vcnA (List.replicate v.H.n 0) *
    Assn.list qA qBuf *
    Assn.list tA tBuf *
    Assn.list origA otBuf *
    Assn.list ec1A ec1 *
    Assn.list ec2A ec2 *
    Assn.list cnvA cnVert *
    Assn.list cncA cnCost

/-- Explicit cost proof for `starProcessColor`. -/
theorem starProcessColor_meets {w : ℕ} {p : Program}
    {f buildAdjP rootCompsP fillCNP clearP : ℕ}
    (hp : p.procs[f]? = some (starProcessColor buildAdjP rootCompsP fillCNP clearP))
    (hbuild : Meets w p buildAdjP ((starBuildColorAdjSpec w).withCost fun v _ =>
      200 * (colorChain v.H.m v.c 0 v.j).length + 40))
    (hcomps : Meets w p rootCompsP ((starRootColorCompsSpec w).withCost fun v _ =>
      rootColorCompsCost v))
    (hfill : Meets w p fillCNP ((starFillEdgeCNSpec w).withCost fun v _ =>
      100 * (colorChain v.H.m v.c 0 v.j).length + 30))
    (hclear : Meets w p clearP ((starClearColorSpec w).withCost fun v _ => 60 * v.T.length + 30)) :
    Meets w p f ((starProcessColorSpec w).withCost fun v _ => processColorCost v) := by
  sep_enter v with hV hcol hj1 hjk hkm hlb hcn_bd hto0 hedge0 hnxt0 hq0 ht0 hot0 hec10 hec20
    hcnv0 hcnc0 hn hm2
  -- Call 1: build adjacency list for color j
  let buildArg : BuildAdjVal :=
    ⟨v.H, v.r, v.k, v.c, v.j, v.colorHead, v.colorNext, v.heTo₀, v.heEdge₀, v.heNext₀, v.tBuf₀⟩
  sep_step from buildArg
  have hTnd : T.Nodup := by assumption
  have hTle : T.length ≤ 2 * (colorChain v.H.m v.c 0 v.j).length := by assumption
  have hqb : QueueBuf v.H.n T tBuf := by assumption
  have hTiff : ∀ u, u ∈ T ↔ HasOldColorAt v.H v.r v.c u v.j := by assumption
  have hadj : ColorAdj v.H (oldColorEdges v.H v.r v.c v.j) adjHead heTo heEdge heNext heChains := by
    assumption
  have hadj_zero : ∀ u < v.H.n, u ∉ T → adjHead.getD u 0 = 0 := by assumption
  have hdeg_eq : chainDegSum heChains T.toFinset = 2 * (colorChain v.H.m v.c 0 v.j).length := by
    assumption
  -- Call 2: root all components of color j
  have hcn_T_bd : v.numCN0 + T.length ≤ 2 * v.H.m := by omega
  let compsArg : RootColorCompsVal :=
    ⟨v.H, v.r, v.k, v.c, v.j, v.numCN0, T, tBuf, adjHead, heTo, heEdge, heNext, heChains,
     v.qBuf₀, v.origTail₀, v.cnVert₀, v.cnCost₀⟩
  sep_step from compsArg
  have hDnd : D.Nodup := by assumption
  have hDiff : ∀ u, u ∈ D ↔ u ∈ T := by assumption
  have hvl : vis.length = v.H.n := by assumption
  have hvdl : vDepth.length = v.H.n := by assumption
  have hvcnl : vCN.length = v.H.n := by assumption
  have hql : qBuf.length = v.H.n := by assumption
  have hotl : otBuf.length = v.H.m := by assumption
  have hcnvl : cnVert.length = 2 * v.H.m := by assumption
  have hcncl : cnCost.length = 2 * v.H.m := by assumption
  have hzero_out : ∀ u < v.H.n, u ∉ T →
      vis.getD u 0 = 0 ∧ vDepth.getD u 0 = 0 ∧ vCN.getD u 0 = 0 := by assumption
  have hcn_eq : ∀ i (hi : i < D.length),
      vCN.getD (D[i]'hi) 0 = v.numCN0 + i ∧
      cnVert.getD (v.numCN0 + i) 0 = D[i]'hi ∧
      cnCost.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (D[i]'hi) := by assumption
  have hcn_old : ∀ i < v.numCN0,
      cnVert.getD i 0 = v.cnVert₀.getD i 0 ∧ cnCost.getD i 0 = v.cnCost₀.getD i 0 := by assumption
  have hot_F : ∀ e ∈ oldColorEdges v.H v.r v.c v.j,
      otBuf.getD e 0 = origTail v.H v.r v.c e := by assumption
  have hot_notF : ∀ e < v.H.m, e ∉ oldColorEdges v.H v.r v.c v.j →
      otBuf.getD e 0 = v.origTail₀.getD e 0 := by assumption
  -- Call 3: fill edgeCN1 and edgeCN2 for edges of color j
  have hjm : v.j ≤ v.H.m := by omega
  let fillArg : FillEdgeCNVal :=
    ⟨v.H, v.c, v.j, v.colorHead, v.colorNext, vCN, v.edgeCN1₀, v.edgeCN2₀⟩
  sep_step from fillArg
  have hec1l : ec1.length = v.H.m := by assumption
  have hec2l : ec2.length = v.H.m := by assumption
  have hec_in : ∀ e ∈ colorChain v.H.m v.c 0 v.j,
      ec1.getD e 0 = vCN.getD (edgeFst v.H e) 0 ∧ ec2.getD e 0 = vCN.getD (edgeSnd v.H e) 0 := by
    assumption
  have hec_out : ∀ e < v.H.m, e ∉ colorChain v.H.m v.c 0 v.j →
      ec1.getD e 0 = v.edgeCN1₀.getD e 0 ∧ ec2.getD e 0 = v.edgeCN2₀.getD e 0 := by assumption
  -- Call 4: clear size-n arrays back to zeros
  have hTlt : ∀ u ∈ T, u < v.H.n := fun u hu => by
    obtain ⟨e, hem, _, _, hm⟩ := (hTiff u).mp hu
    rw [isMeeting_singleton_iff_of_lt hem] at hm
    rcases hm with rfl | rfl
    · exact edgeFst_lt hV hem
    · exact edgeSnd_lt hV hem
  have hadjl_clr : adjHead.length = v.H.n := hadj.buckets.head_len
  have hzero_clr : ∀ u < v.H.n, u ∉ T →
      adjHead.getD u 0 = 0 ∧ vis.getD u 0 = 0 ∧ vDepth.getD u 0 = 0 ∧ vCN.getD u 0 = 0 :=
    fun u hu hnot => ⟨hadj_zero u hu hnot, (hzero_out u hu hnot).1,
      (hzero_out u hu hnot).2.1, (hzero_out u hu hnot).2.2⟩
  have h1w : 1 < 2 ^ w := by omega
  let clrArg : ClearColorVal := ⟨v.H.n, T, tBuf, adjHead, vis, vDepth, vCN⟩
  sep_step from clrArg
  -- Assemble postcondition facts
  have hDlen_eq : D.length = T.length := by
    rw [← List.toFinset_card_of_nodup hDnd, ← List.toFinset_card_of_nodup hTnd]
    congr 1; ext u; rw [List.mem_toFinset, List.mem_toFinset, hDiff]
  have hDle : D.length ≤ 2 * (colorChain v.H.m v.c 0 v.j).length := hDlen_eq ▸ hTle
  have hD_old : ∀ u, u ∈ D ↔ HasOldColorAt v.H v.r v.c u v.j := fun u => (hDiff u).trans (hTiff u)
  have hchain_iff : ∀ e < v.H.m, e ∈ colorChain v.H.m v.c 0 v.j ↔ e ∈ oldColorEdges v.H v.r v.c v.j := by
    intro e he
    rw [colorChain_zero v.H.m v.c v.j (by omega), List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hm, hce⟩ => ⟨⟨hm, (hcol.2 e hm).mp (by have := of_decide_eq_true hce; omega)⟩,
        of_decide_eq_true hce⟩,
      fun ⟨_, hce⟩ => ⟨he, decide_eq_true hce⟩⟩
  have hF_all : ∀ e ∈ oldColorEdges v.H v.r v.c v.j,
      otBuf.getD e 0 = origTail v.H v.r v.c e ∧
      ec1.getD e 0 = v.numCN0 + D.idxOf (edgeFst v.H e) ∧
      ec2.getD e 0 = v.numCN0 + D.idxOf (edgeSnd v.H e) := by
    intro e he
    have hec := hec_in e ((hchain_iff e he.1.1).mpr he)
    have huD : edgeFst v.H e ∈ D :=
      (hD_old _).mpr ⟨e, he.1.1, he.1.2, he.2, (isMeeting_singleton_iff_of_lt he.1.1).mpr (Or.inl rfl)⟩
    have hvD : edgeSnd v.H e ∈ D :=
      (hD_old _).mpr ⟨e, he.1.1, he.1.2, he.2, (isMeeting_singleton_iff_of_lt he.1.1).mpr (Or.inr rfl)⟩
    have hiu := List.idxOf_lt_length_of_mem huD
    have hiv := List.idxOf_lt_length_of_mem hvD
    have hgu : D[D.idxOf (edgeFst v.H e)]'hiu = edgeFst v.H e := List.getElem_idxOf hiu
    have hgv : D[D.idxOf (edgeSnd v.H e)]'hiv = edgeSnd v.H e := List.getElem_idxOf hiv
    refine ⟨hot_F e he, ?_, ?_⟩
    · have h1 := (hcn_eq _ hiu).1; rw [hgu] at h1; rw [hec.1, h1]
    · have h2 := (hcn_eq _ hiv).1; rw [hgv] at h2; rw [hec.2, h2]
  have hnotF_all : ∀ e < v.H.m, e ∉ oldColorEdges v.H v.r v.c v.j →
      otBuf.getD e 0 = v.origTail₀.getD e 0 ∧
      ec1.getD e 0 = v.edgeCN1₀.getD e 0 ∧
      ec2.getD e 0 = v.edgeCN2₀.getD e 0 := by
    intro e he hnot
    have hec := hec_out e he (fun h => hnot ((hchain_iff e he).mp h))
    exact ⟨hot_notF e he hnot, hec.1, hec.2⟩
  have hto_len : heTo.length = 2 * v.H.m := hadj.heTo_len
  have hedge_len : heEdge.length = 2 * v.H.m := hadj.heEdge_len
  have hnxt_len : heNext.length = 2 * v.H.m := hadj.buckets.next_len
  have ht_len : tBuf.length = v.H.n := hqb.1
  have hcn_post : ∀ i (hi : i < D.length),
      cnVert.getD (v.numCN0 + i) 0 = D[i]'hi ∧
      cnCost.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (D[i]'hi) :=
    fun i hi => ⟨(hcn_eq i hi).2.1, (hcn_eq i hi).2.2⟩
  sep_step
  dsimp only [processColorCost, buildArg, compsArg, fillArg, clrArg, rootColorCompsCost] at *
  rw [hdeg_eq]
  sep_exists D

end Arboricity.Star
