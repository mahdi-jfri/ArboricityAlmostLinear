module

public import Arboricity.Star.ProgRootPass1
public import WordRAM.Syntax

/-!
# Star insertion, Step 2b (Pass 2): Directing a tree and computing depths, costs, and color nodes

This file implements Pass 2 of Step 2b (Sections 3.1 and 3.5):
starting from `root = rootOf H F s` (where `F = oldColorEdges H r c j` and every vertex in
`compVerts H F root` has `vis = 1` from Pass 1):

* `starDirectScan`: scans the adjacency bucket of one vertex `x`, discovering every child `y`
  (`vis[y] < 2`), setting `vis[y] := 2`, `vDepth[y] := dx + 1`, `origTail[e] := y`,
  `vCN[y] := numCN0 + qTail`, `cnVert[cn] := y`, `cnCost[cn] := m + 1 - (dx + 1)`, and pushing `y`
  onto `queue`.
* `starDirectTree`: runs BFS from `root`, marking every vertex `v ∈ compVerts H F root` with
  `vis[v] = 2`, `vDepth[v] = depthIn H F v`, `vCN[v] = numCN0 + idx`, emitting color nodes
  `cnVert`, `cnCost` (`colorCost H r c j v`), and directing every edge `e ∈ F` in the component
  to `origTail H r c e`, returning `numCN0 + |compVerts H F root|`, in
  `O(|comp| + ∑_{v ∈ comp} deg_j(v))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Multigraph

namespace Arboricity.Star

/-! ### Pass 2 invariant and preservation lemmas -/

/-- State of Pass 2 BFS on the component of `root` in old color `j` (`F = oldColorEdges H r c j`):
* `vis` equals `2` on `Q` and `vis₀` outside `Q` (with `vis₀ = 1` on `compVerts H F root`),
* `vDepth` equals `depthIn H F v` on `Q` and `vDepth₀` outside `Q`,
* `vCN` maps `Q[i]` to `numCN0 + i` and equals `vCN₀` outside `Q`,
* `cnVert` and `cnCost` hold `Q[i]` and `colorCost H r c j (Q[i])` at `numCN0 + i`, and stay
  equal to `cnVert₀`, `cnCost₀` below `numCN0`,
* `Q` is path-closed from `root`, and for every edge `e` on the unique path from `root` to any
  `v ∈ Q`, `origTail[e] = origTail H r c e`; every edge outside `F` or outside `compVerts H F root`
  keeps `origTail₀[e]`. -/
structure Pass2Good (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j root numCN0 : ℕ)
    (vis₀ vDepth₀ vCN₀ otBuf₀ cnVert₀ cnCost₀ : List ℕ)
    (vis vDepth vCN otBuf cnVert cnCost Q : List ℕ) : Prop where
  vis_len : vis.length = H.n
  vDepth_len : vDepth.length = H.n
  vCN_len : vCN.length = H.n
  origTail_len : otBuf.length = H.m
  cnVert_len : cnVert.length = 2 * H.m
  cnCost_len : cnCost.length = 2 * H.m
  numCN_bound : numCN0 + (compVerts H (oldColorEdges H r c j) root).card ≤ 2 * H.m
  root_is_root : rootOf H (oldColorEdges H r c j) root = root
  comp_one : ∀ u ∈ compVerts H (oldColorEdges H r c j) root, vis₀.getD u 0 = 1
  nodup : Q.Nodup
  mem_comp : ∀ v ∈ Q, v ∈ compVerts H (oldColorEdges H r c j) root
  vis_eq_two : ∀ v ∈ Q, vis.getD v 0 = 2
  vis_eq_old : ∀ v < H.n, v ∉ Q → vis.getD v 0 = vis₀.getD v 0
  depth_eq : ∀ v ∈ Q, vDepth.getD v 0 = depthIn H (oldColorEdges H r c j) v
  depth_eq_old : ∀ v < H.n, v ∉ Q → vDepth.getD v 0 = vDepth₀.getD v 0
  vCN_eq : ∀ i (hi : i < Q.length), vCN.getD (Q[i]'hi) 0 = numCN0 + i
  vCN_eq_old : ∀ v < H.n, v ∉ Q → vCN.getD v 0 = vCN₀.getD v 0
  cnVert_eq : ∀ i (hi : i < Q.length), cnVert.getD (numCN0 + i) 0 = Q[i]'hi
  cnVert_old : ∀ i < numCN0, cnVert.getD i 0 = cnVert₀.getD i 0
  cnCost_eq : ∀ i (hi : i < Q.length),
    cnCost.getD (numCN0 + i) 0 = colorCost H r c j (Q[i]'hi)
  cnCost_old : ∀ i < numCN0, cnCost.getD i 0 = cnCost₀.getD i 0
  path_closed : ∀ v ∈ Q, ∀ steps, H.IsPath (oldColorEdges H r c j) root steps v →
    (∀ u ∈ root :: steps.map Prod.snd, u ∈ Q) ∧
    (∀ e ∈ steps.map Prod.fst, otBuf.getD e 0 = origTail H r c e)
  origTail_old : ∀ e < H.m,
    (e ∉ oldColorEdges H r c j ∨
      (edgeFst H e ∉ compVerts H (oldColorEdges H r c j) root ∧
       edgeSnd H e ∉ compVerts H (oldColorEdges H r c j) root)) →
    otBuf.getD e 0 = otBuf₀.getD e 0

theorem Pass2Good.length_le {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {j root numCN0 : ℕ}
    {vis₀ vDepth₀ vCN₀ origTail₀ cnVert₀ cnCost₀ vis vDepth vCN origTail cnVert cnCost Q : List ℕ}
    (hg : Pass2Good H r c j root numCN0 vis₀ vDepth₀ vCN₀ origTail₀ cnVert₀ cnCost₀
      vis vDepth vCN origTail cnVert cnCost Q) :
    Q.length ≤ (compVerts H (oldColorEdges H r c j) root).card := by
  rw [← List.toFinset_card_of_nodup hg.nodup]
  exact Finset.card_le_card fun v hv => hg.mem_comp v (List.mem_toFinset.mp hv)

theorem Pass2Good.mem_iff {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {j root numCN0 : ℕ}
    {vis₀ vDepth₀ vCN₀ origTail₀ cnVert₀ cnCost₀ vis vDepth vCN origTail cnVert cnCost Q : List ℕ}
    (hg : Pass2Good H r c j root numCN0 vis₀ vDepth₀ vCN₀ origTail₀ cnVert₀ cnCost₀
      vis vDepth vCN origTail cnVert cnCost Q)
    {v : ℕ} (hv : v ∈ compVerts H (oldColorEdges H r c j) root) :
    v ∈ Q ↔ ¬ (vis.getD v 0 < 2) := by
  constructor
  · intro hm; rw [hg.vis_eq_two v hm]; omega
  · intro hge
    by_contra hnot
    have hlt := (mem_compVerts.mp hv).1
    rw [hg.vis_eq_old v hlt hnot, hg.comp_one v hv] at hge
    omega

theorem Pass2Good.length_lt_of_not_mem {H : Multigraph} {r : ℕ} {c : ℕ → ℕ} {j root numCN0 : ℕ}
    {vis₀ vDepth₀ vCN₀ origTail₀ cnVert₀ cnCost₀ vis vDepth vCN origTail cnVert cnCost Q : List ℕ}
    (hg : Pass2Good H r c j root numCN0 vis₀ vDepth₀ vCN₀ origTail₀ cnVert₀ cnCost₀
      vis vDepth vCN origTail cnVert cnCost Q)
    {v : ℕ} (hv : v ∈ compVerts H (oldColorEdges H r c j) root) (hnot : v ∉ Q) :
    Q.length < (compVerts H (oldColorEdges H r c j) root).card ∧ Q.length < H.n := by
  have hsub : insert v Q.toFinset ⊆ compVerts H (oldColorEdges H r c j) root := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact hg.mem_comp x (List.mem_toFinset.mp hx)
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]),
    List.toFinset_card_of_nodup hg.nodup] at hcard1
  have hcard2 : (compVerts H (oldColorEdges H r c j) root).card ≤ H.n := by
    calc (compVerts H (oldColorEdges H r c j) root).card
        ≤ (Finset.range H.n).card := Finset.card_le_card fun x hx =>
          Finset.mem_range.mpr (mem_compVerts.mp hx).1
      _ = H.n := Finset.card_range H.n
  omega

/-- Updating `Pass2Good` when discovering child `y` from parent `x ∈ Q` across edge `e ∈ F` with
`vis[y] < 2`. -/
theorem Pass2Good.discover {H : Multigraph} (hV : H.IsValid) {r : ℕ} {c : ℕ → ℕ} {j root numCN0 : ℕ}
    (hF : H.IsForest (oldColorEdges H r c j))
    {vis₀ vDepth₀ vCN₀ otBuf₀ cnVert₀ cnCost₀ vis vDepth vCN otBuf cnVert cnCost Q : List ℕ}
    (hg : Pass2Good H r c j root numCN0 vis₀ vDepth₀ vCN₀ otBuf₀ cnVert₀ cnCost₀
      vis vDepth vCN otBuf cnVert cnCost Q)
    {x y e : ℕ} (hxQ : x ∈ Q) (he : e ∈ oldColorEdges H r c j) (hj : H.Joins e x y)
    (hylt : y < H.n) (hvy : vis.getD y 0 < 2) :
    let dy := vDepth.getD x 0 + 1
    let cn := numCN0 + Q.length
    dy ≤ H.m ∧
    y ∉ Q ∧
    Q.length < H.n ∧
    cn < 2 * H.m ∧
    Pass2Good H r c j root numCN0 vis₀ vDepth₀ vCN₀ otBuf₀ cnVert₀ cnCost₀
      (vis.set y 2) (vDepth.set y dy) (vCN.set y cn) (otBuf.set e y)
      (cnVert.set cn y) (cnCost.set cn (H.m + 1 - dy)) (Q ++ [y]) := by
  set F := oldColorEdges H r c j
  have hx_comp := hg.mem_comp x hxQ
  have hy_comp : y ∈ compVerts H F root :=
    mem_compVerts.mpr ⟨hylt, reachableIn_trans (mem_compVerts.mp hx_comp).2 (reachableIn_step he hj)⟩
  have hynot : y ∉ Q := fun hm => by rw [hg.vis_eq_two y hm] at hvy; omega
  have ⟨hQlt_comp, hQlt_n⟩ := hg.length_lt_of_not_mem hy_comp hynot
  have hcn_lt : numCN0 + Q.length < 2 * H.m := by have := hg.numCN_bound; omega
  -- Unique path from `root` to `x`.
  have hrx : rootOf H F x = root := by
    rw [← hg.root_is_root]; exact (rootOf_eq_of_reachable (mem_compVerts.mp hx_comp).2).symm
  obtain ⟨wx, hwx⟩ := (mem_compVerts.mp hx_comp).2
  obtain ⟨px, hpx, _⟩ := hwx.exists_isPath
  have hpx' : H.IsPath F (rootOf H F x) px x := hrx.symm ▸ hpx
  obtain ⟨hroot_xy, hadj_cases⟩ := depthIn_adj_cases_root hV hF he hj
  have hry : rootOf H F y = root := hroot_xy.symm.trans hrx
  have hchild : H.IsPath F (rootOf H F y) (px ++ [(e, y)]) y ∧ depthIn H F y = depthIn H F x + 1 := by
    rcases hadj_cases hpx' with h1 | ⟨hy_on_px, _⟩
    · exact h1
    · rw [hrx] at hy_on_px
      exact absurd ((hg.path_closed x hxQ px hpx).1 y hy_on_px) hynot
  have hdx : vDepth.getD x 0 = depthIn H F x := hg.depth_eq x hxQ
  have hdy_eq : vDepth.getD x 0 + 1 = depthIn H F y := by rw [hdx, hchild.2]
  have hdy_le : vDepth.getD x 0 + 1 ≤ H.m := hdy_eq.symm ▸ depthIn_le_m_of_forest hV hF y
  have hdep_lt : depthIn H (oldColorEdges H r c j) x < depthIn H (oldColorEdges H r c j) y := by
    have := hchild.2; dsimp only [F] at this; omega
  have horig_e : origTail H r c e = y :=
    origTail_eq_of_depth_lt hV he hj hdep_lt
  have hpy : H.IsPath F root (px ++ [(e, y)]) y := hry ▸ hchild.1
  have he_lt : e < H.m := he.1.1
  refine ⟨hdy_le, hynot, hQlt_n, hcn_lt, ?_⟩
  refine {
    vis_len := by simp [hg.vis_len]
    vDepth_len := by simp [hg.vDepth_len]
    vCN_len := by simp [hg.vCN_len]
    origTail_len := by simp [hg.origTail_len]
    cnVert_len := by simp [hg.cnVert_len]
    cnCost_len := by simp [hg.cnCost_len]
    numCN_bound := hg.numCN_bound
    root_is_root := hg.root_is_root
    comp_one := hg.comp_one
    nodup := List.nodup_append.mpr ⟨hg.nodup, List.nodup_singleton y, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h => hynot (h ▸ ha)⟩
    mem_comp := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact hg.mem_comp v hv
      · simp only [List.mem_singleton] at hv; exact hv ▸ hy_comp
    vis_eq_two := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · have hne : v ≠ y := fun h => hynot (h ▸ hv)
        have hvlt := (mem_compVerts.mp (hg.mem_comp v hv)).1
        rw [List.getD_eq_getElem _ _ (by simp [hg.vis_len, hvlt]), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hg.vis_len]; exact hvlt)]
        exact hg.vis_eq_two v hv
      · simp only [List.mem_singleton] at hv; subst hv
        rw [List.getD_eq_getElem _ _ (by simp [hg.vis_len, hylt]), List.getElem_set_self]
    vis_eq_old := fun v hv hnot => by
      have hne : v ≠ y := fun h => hnot (List.mem_append_right _ (by simp [h]))
      have hnotQ : v ∉ Q := fun h => hnot (List.mem_append_left _ h)
      rw [List.getD_eq_getElem _ _ (by simp [hg.vis_len, hv]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hg.vis_len]; exact hv)]
      exact hg.vis_eq_old v hv hnotQ
    depth_eq := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · have hne : v ≠ y := fun h => hynot (h ▸ hv)
        have hvlt := (mem_compVerts.mp (hg.mem_comp v hv)).1
        rw [List.getD_eq_getElem _ _ (by simp [hg.vDepth_len, hvlt]), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hg.vDepth_len]; exact hvlt)]
        exact hg.depth_eq v hv
      · simp only [List.mem_singleton] at hv; subst hv
        rw [List.getD_eq_getElem _ _ (by simp [hg.vDepth_len, hylt]), List.getElem_set_self]
        exact hdy_eq
    depth_eq_old := fun v hv hnot => by
      have hne : v ≠ y := fun h => hnot (List.mem_append_right _ (by simp [h]))
      have hnotQ : v ∉ Q := fun h => hnot (List.mem_append_left _ h)
      rw [List.getD_eq_getElem _ _ (by simp [hg.vDepth_len, hv]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hg.vDepth_len]; exact hv)]
      exact hg.depth_eq_old v hv hnotQ
    vCN_eq := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < Q.length
      · rw [List.getElem_append_left hil]
        have hne : Q[i]'hil ≠ y := fun h => hynot (h ▸ List.getElem_mem hil)
        have hvlt := (mem_compVerts.mp (hg.mem_comp _ (List.getElem_mem hil))).1
        rw [List.getD_eq_getElem _ _ (by simp [hg.vCN_len, hvlt]), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hg.vCN_len]; exact hvlt)]
        exact hg.vCN_eq i hil
      · have hie : i = Q.length := by omega
        subst hie
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [List.getD_eq_getElem _ _ (by simp [hg.vCN_len, hylt]), List.getElem_set_self]
    vCN_eq_old := fun v hv hnot => by
      have hne : v ≠ y := fun h => hnot (List.mem_append_right _ (by simp [h]))
      have hnotQ : v ∉ Q := fun h => hnot (List.mem_append_left _ h)
      rw [List.getD_eq_getElem _ _ (by simp [hg.vCN_len, hv]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hg.vCN_len]; exact hv)]
      exact hg.vCN_eq_old v hv hnotQ
    cnVert_eq := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < Q.length
      · rw [List.getElem_append_left hil]
        have hne : numCN0 + i ≠ numCN0 + Q.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp [hg.cnVert_len]; omega), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hg.cnVert_len]; omega)]
        exact hg.cnVert_eq i hil
      · have hie : i = Q.length := by omega
        subst hie
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [List.getD_eq_getElem _ _ (by simp [hg.cnVert_len, hcn_lt]), List.getElem_set_self]
    cnVert_old := fun i hi => by
      have hne : i ≠ numCN0 + Q.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hg.cnVert_len]; omega), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hg.cnVert_len]; omega)]
      exact hg.cnVert_old i hi
    cnCost_eq := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < Q.length
      · rw [List.getElem_append_left hil]
        have hne : numCN0 + i ≠ numCN0 + Q.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp [hg.cnCost_len]; omega), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hg.cnCost_len]; omega)]
        exact hg.cnCost_eq i hil
      · have hie : i = Q.length := by omega
        subst hie
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [List.getD_eq_getElem _ _ (by simp [hg.cnCost_len, hcn_lt]), List.getElem_set_self]
        unfold colorCost; rw [hdy_eq]
    cnCost_old := fun i hi => by
      have hne : i ≠ numCN0 + Q.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hg.cnCost_len]; omega), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hg.cnCost_len]; omega)]
      exact hg.cnCost_old i hi
    path_closed := fun v hv steps hsteps => by
      have hnot_e_on_Q : ∀ w ∈ Q, ∀ sw, H.IsPath F root sw w → e ∉ sw.map Prod.fst := by
        intro w hw sw hsw hem
        rw [List.mem_map] at hem
        obtain ⟨p, hp, rfl⟩ := hem
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
        have hjk := hsw.1.joins_at hk
        rw [hget] at hjk
        rcases hjk.eq_endpoints hj with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hy_mem : y ∈ root :: sw.map Prod.snd := by
            rw [← h2, vertAt_succ_eq_snd _ _ hk]
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨sw[k], List.getElem_mem hk, rfl⟩)
          exact hynot ((hg.path_closed w hw sw hsw).1 y hy_mem)
        · have hy_mem : y ∈ root :: sw.map Prod.snd := by
            rw [← h1, vertAt_eq_getElem _ _ (by omega)]
            exact List.getElem_mem (by simp; omega)
          exact hynot ((hg.path_closed w hw sw hsw).1 y hy_mem)
      rcases List.mem_append.mp hv with hvQ | hvy_mem
      · obtain ⟨hverts, hedges⟩ := hg.path_closed v hvQ steps hsteps
        have hne_e := hnot_e_on_Q v hvQ steps hsteps
        refine ⟨fun u hu => List.mem_append_left _ (hverts u hu), fun e' he' => ?_⟩
        have hne' : e' ≠ e := fun h => hne_e (h ▸ he')
        have he'lt : e' < H.m := hsteps.1.fst_lt_m e' he'
        rw [List.getD_eq_getElem _ _ (by simp [hg.origTail_len, he'lt]),
          List.getElem_set_ne (Ne.symm hne'),
          ← List.getD_eq_getElem _ _ (by rw [hg.origTail_len]; exact he'lt)]
        exact hedges e' he'
      · simp only [List.mem_singleton] at hvy_mem
        subst hvy_mem
        have hseq : steps = px ++ [(e, v)] := isPath_unique hV hF hsteps hpy
        subst hseq
        obtain ⟨hverts_x, hedges_x⟩ := hg.path_closed x hxQ px hpx
        have hne_e := hnot_e_on_Q x hxQ px hpx
        refine ⟨fun u hu => ?_, fun e' he' => ?_⟩
        · simp only [List.map_append, List.map_singleton, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hu
          rcases hu with rfl | hu | rfl
          · exact List.mem_append_left _ (hverts_x _ List.mem_cons_self)
          · exact List.mem_append_left _ (hverts_x u (List.mem_cons_of_mem _ hu))
          · exact List.mem_append_right _ (by simp)
        · simp only [List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton] at he'
          rcases he' with he' | rfl
          · have hne' : e' ≠ e := fun h => hne_e (h ▸ he')
            have he'lt : e' < H.m := hpx.1.fst_lt_m e' he'
            rw [List.getD_eq_getElem _ _ (by simp [hg.origTail_len, he'lt]),
              List.getElem_set_ne (Ne.symm hne'),
              ← List.getD_eq_getElem _ _ (by rw [hg.origTail_len]; exact he'lt)]
            exact hedges_x e' he'
          · rw [List.getD_eq_getElem _ _ (by simp [hg.origTail_len, he_lt]), List.getElem_set_self]
            exact horig_e.symm
    origTail_old := fun e' he' hcond => by
      have hne' : e' ≠ e := by
        intro h; subst h
        rcases hcond with hnotF | ⟨h1, h2⟩
        · exact hnotF he
        · have hje : H.Joins e' (edgeFst H e') (edgeSnd H e') := by
            have hm : e' < H.edges.length := he_lt
            left
            simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some,
              Option.getD_some, Prod.mk.eta]
          rcases hj.eq_endpoints hje with ⟨hx1, _⟩ | ⟨hx2, _⟩
          · exact h1 (hx1 ▸ hx_comp)
          · exact h2 (hx2 ▸ hx_comp)
      rw [List.getD_eq_getElem _ _ (by simp [hg.origTail_len, he']),
        List.getElem_set_ne (Ne.symm hne'),
        ← List.getD_eq_getElem _ _ (by rw [hg.origTail_len]; exact he')]
      exact hg.origTail_old e' he' hcond
  }

/-! ### Pass 2 single-child visit helper (`starDirectVisit`) -/

/-- Record one newly discovered child `y` along edge `e` from parent depth `dx`:
set `vis[y] := 2`, `vDepth[y] := dx + 1`, `origTail[e] := y`, assign color node
`cn = numCN0 + qTail`, record `vCN[y] := cn`, `cnVert[cn] := y`,
`cnCost[cn] := m + 1 - (dx + 1)`, push `y` onto `queue`, and return `qTail + 1`. -/
wram_def starDirectVisit (vis, vDepth, vCN, queue, origTail, cnVert, cnCost,
    m, numCN0, y, e, dx, qTail) {
  dy := dx + 1
  mem[vis + y] := 2
  mem[vDepth + y] := dy
  mem[origTail + e] := y
  cn := numCN0 + qTail
  mem[vCN + y] := cn
  mem[cnVert + cn] := y
  mem[cnCost + cn] := m + 1 - dy
  mem[queue + qTail] := y
  return qTail + 1
}

/-- Named value for `starDirectVisit`. -/
structure DirectVisitVal where
  n : ℕ
  m : ℕ
  numCN0 : ℕ
  y : ℕ
  e : ℕ
  dx : ℕ
  qTail : ℕ
  vis : List ℕ
  vDepth : List ℕ
  vCN : List ℕ
  qBuf : List ℕ
  origTail : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ

/-- Bundled assertion for the six mutable Pass 2 arrays untouched by `starDirectScan`'s loop
(`vDepth`, `vCN`, `queue`, `origTail`, `cnVert`, `cnCost`). -/
def pass2ExtraArrays (vDepthA vCNA qA origA cnVertA cnCostA : ℕ)
    (vDepth vCN qBuf origTail cnVert cnCost : List ℕ) : Assn :=
  Assn.list vDepthA vDepth *
  Assn.list vCNA vCN *
  Assn.list qA qBuf *
  Assn.list origA origTail *
  Assn.list cnVertA cnVert *
  Assn.list cnCostA cnCost

theorem pass2ExtraArrays_eq (vDepthA vCNA qA origA cnVertA cnCostA : ℕ)
    (vDepth vCN qBuf origTail cnVert cnCost : List ℕ) :
    pass2ExtraArrays vDepthA vCNA qA origA cnVertA cnCostA vDepth vCN qBuf origTail cnVert cnCost =
      Assn.list vDepthA vDepth * Assn.list vCNA vCN * Assn.list qA qBuf *
      Assn.list origA origTail * Assn.list cnVertA cnVert * Assn.list cnCostA cnCost := rfl

/-- Specification of `starDirectVisit`. -/
def starDirectVisitSpec (w : ℕ) : Spec DirectVisitVal where
  pre v args := ⨆ (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ),
    ⌜args = [visA, vDepthA, vCNA, qA, origA, cnVertA, cnCostA,
        v.m, v.numCN0, v.y, v.e, v.dx, v.qTail] ∧
      v.vis.length = v.n ∧ v.vDepth.length = v.n ∧ v.vCN.length = v.n ∧
      v.qBuf.length = v.n ∧ v.origTail.length = v.m ∧
      v.cnVert.length = 2 * v.m ∧ v.cnCost.length = 2 * v.m ∧
      v.y < v.n ∧ v.e < v.m ∧ v.qTail < v.n ∧
      v.numCN0 + v.qTail < 2 * v.m ∧ v.dx + 1 ≤ v.m ∧
      v.n < 2 ^ w ∧ 2 * v.m + 2 < 2 ^ w⌝ *
    Assn.list visA v.vis *
    pass2ExtraArrays vDepthA vCNA qA origA cnVertA cnCostA
      v.vDepth v.vCN v.qBuf v.origTail v.cnVert v.cnCost
  post v args ret := ⨆ (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ),
    ⌜args = [visA, vDepthA, vCNA, qA, origA, cnVertA, cnCostA,
        v.m, v.numCN0, v.y, v.e, v.dx, v.qTail] ∧
      ret = v.qTail + 1⌝ *
    Assn.list visA (v.vis.set v.y 2) *
    pass2ExtraArrays vDepthA vCNA qA origA cnVertA cnCostA
      (v.vDepth.set v.y (v.dx + 1)) (v.vCN.set v.y (v.numCN0 + v.qTail))
      (v.qBuf.set v.qTail v.y) (v.origTail.set v.e v.y)
      (v.cnVert.set (v.numCN0 + v.qTail) v.y)
      (v.cnCost.set (v.numCN0 + v.qTail) (v.m + 1 - (v.dx + 1)))

/-- Explicit cost proof for `starDirectVisit`: `80`. -/
theorem starDirectVisit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starDirectVisit) :
    Meets w p f ((starDirectVisitSpec w).withCost fun _ _ => 80) := by
  sep_enter v with hvisl hvdl hvcnl hql horigl hcnvl hcncl hy he hqt hcn hdx hn hm2
  sep_apply pass2ExtraArrays_eq vDepthA vCNA qA origA cnVertA cnCostA
    v.vDepth v.vCN v.qBuf v.origTail v.cnVert v.cnCost
  have hdy_w : v.dx + 1 < 2 ^ w := by omega
  have hcn_w : v.numCN0 + v.qTail < 2 ^ w := by omega
  have hm1_w : v.m + 1 < 2 ^ w := by omega
  have hcost_w : v.m + 1 - (v.dx + 1) < 2 ^ w := by omega
  have hqt1_w : v.qTail + 1 < 2 ^ w := by omega
  sep_step
  subst hdy
  sep_step
  sep_step
  sep_step
  sep_step
  subst hcn_1
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (pass2ExtraArrays_eq vDepthA vCNA qA origA cnVertA cnCostA
    (v.vDepth.set v.y (v.dx + 1)) (v.vCN.set v.y (v.numCN0 + v.qTail))
    (v.qBuf.set v.qTail v.y) (v.origTail.set v.e v.y)
    (v.cnVert.set (v.numCN0 + v.qTail) v.y)
    (v.cnCost.set (v.numCN0 + v.qTail) (v.m + 1 - (v.dx + 1)))).symm
  sep_step

/-! ### Pass 2 inner scan procedure (`starDirectScan`) -/

/-- Inner scan of Pass 2: for vertex `x`, discover every unvisited (`vis[y] < 2`) neighbor `y` in
`adjHead[x]` by calling `visitP`. -/
wram_def starDirectScan (visitP : ℕ) (adjHead, heTo, heEdge, heNext, vis, vDepth, vCN, queue,
    origTail, cnVert, cnCost, m, numCN0, x, qTail) {
  dx := mem[vDepth + x]
  cur := mem[adjHead + x]
  while (0 < cur) {
    idx := cur - 1
    y := mem[heTo + idx]
    vy := mem[vis + y]
    if (vy < 2) {
      e := mem[heEdge + idx]
      qTail := visitP(vis, vDepth, vCN, queue, origTail, cnVert, cnCost, m, numCN0, y, e, dx, qTail)
      cur := mem[heNext + idx]
      skip
    } else {
      cur := mem[heNext + idx]
      skip
    }
  }
  return qTail
}

/-- Named value for `starDirectScan`. -/
structure DirectScanVal where
  H : Multigraph
  r : ℕ
  c : ℕ → ℕ
  j : ℕ
  root : ℕ
  numCN0 : ℕ
  x : ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  heChains : ℕ → List ℕ
  vis₀ : List ℕ
  vDepth₀ : List ℕ
  vCN₀ : List ℕ
  origTail₀ : List ℕ
  cnVert₀ : List ℕ
  cnCost₀ : List ℕ
  vis : List ℕ
  vDepth : List ℕ
  vCN : List ℕ
  origTail : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ
  Q : List ℕ
  qBuf : List ℕ

/-- Specification of `starDirectScan`. -/
def starDirectScanSpec (w : ℕ) : Spec DirectScanVal where
  pre v args := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ)
      (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA,
        origA, cnVertA, cnCostA, v.H.m, v.numCN0, v.x, v.Q.length] ∧
      v.H.IsValid ∧
      v.H.IsForest (oldColorEdges v.H v.r v.c v.j) ∧
      ColorAdj v.H (oldColorEdges v.H v.r v.c v.j) v.adjHead v.heTo v.heEdge v.heNext v.heChains ∧
      v.x ∈ v.Q ∧
      Pass2Good v.H v.r v.c v.j v.root v.numCN0
        v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
        v.vis v.vDepth v.vCN v.origTail v.cnVert v.cnCost v.Q ∧
      QueueBuf v.H.n v.Q v.qBuf ∧
      v.H.n < 2 ^ w ∧ 2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list visA v.vis *
    Assn.list vDepthA v.vDepth *
    Assn.list vCNA v.vCN *
    Assn.list qA v.qBuf *
    Assn.list origA v.origTail *
    Assn.list cnVertA v.cnVert *
    Assn.list cnCostA v.cnCost
  post v args ret := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ)
      (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ)
      (vis' : List ℕ) (vDepth' : List ℕ) (vCN' : List ℕ) (qBuf' : List ℕ)
      (origTail' : List ℕ) (cnVert' : List ℕ) (cnCost' : List ℕ) (Q' : List ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA,
        origA, cnVertA, cnCostA, v.H.m, v.numCN0, v.x, v.Q.length] ∧
      ret = Q'.length ∧
      Pass2Good v.H v.r v.c v.j v.root v.numCN0
        v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
        vis' vDepth' vCN' origTail' cnVert' cnCost' Q' ∧
      QueueBuf v.H.n Q' qBuf' ∧
      (∃ extra, Q' = v.Q ++ extra) ∧
      (∀ idx ∈ v.heChains v.x, v.heTo.getD idx 0 ∈ Q')⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list visA vis' *
    Assn.list vDepthA vDepth' *
    Assn.list vCNA vCN' *
    Assn.list qA qBuf' *
    Assn.list origA origTail' *
    Assn.list cnVertA cnVert' *
    Assn.list cnCostA cnCost'

private structure DirectScanSt where
  cur : ℕ
  idx : ℕ
  y : ℕ
  vy : ℕ
  e : ℕ
  pref : List ℕ
  rem : List ℕ
  vis : List ℕ
  vDepth : List ℕ
  vCN : List ℕ
  qBuf : List ℕ
  origTail : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ
  Q : List ℕ

private def DirectScanInv (v : DirectScanVal) (st : DirectScanSt) : Prop :=
  v.heChains v.x = st.pref ++ st.rem ∧
  st.cur = headPtr st.rem ∧
  v.x ∈ st.Q ∧
  st.vDepth.getD v.x 0 = v.vDepth.getD v.x 0 ∧
  Pass2Good v.H v.r v.c v.j v.root v.numCN0
    v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
    st.vis st.vDepth st.vCN st.origTail st.cnVert st.cnCost st.Q ∧
  QueueBuf v.H.n st.Q st.qBuf ∧
  (∃ extra, st.Q = v.Q ++ extra) ∧
  (∀ idx ∈ st.pref, v.heTo.getD idx 0 ∈ st.Q)

/-- Explicit cost proof for `starDirectScan`: `150 * deg(x) + 40`. -/
theorem starDirectScan_meets {w : ℕ} {p : Program} {f visitP : ℕ}
    (hp : p.procs[f]? = some (starDirectScan visitP))
    (hvisit : Meets w p visitP ((starDirectVisitSpec w).withCost fun _ _ => 80)) :
    Meets w p f ((starDirectScanSpec w).withCost fun v _ => 150 * (v.heChains v.x).length + 40) := by
  sep_enter v with hV hF hadj hxQ hgood hqbuf hn hm2
  have hx_comp := hgood.mem_comp v.x hxQ
  have hxlt : v.x < v.H.n := (mem_compVerts.mp hx_comp).1
  have hadj_len : v.adjHead.length = v.H.n := hadj.buckets.head_len
  have hto_len : v.heTo.length = 2 * v.H.m := hadj.heTo_len
  have hedge_len : v.heEdge.length = 2 * v.H.m := hadj.heEdge_len
  have hnxt_len : v.heNext.length = 2 * v.H.m := hadj.buckets.next_len
  have hvd0_len : v.vDepth.length = v.H.n := hgood.vDepth_len
  sep_step
  have hdx_eq : v.vDepth[v.x]'(by omega) = v.vDepth.getD v.x 0 :=
    (List.getD_eq_getElem _ _ (by omega)).symm
  rw [hdx_eq] at hdx
  sep_step
  have hcur0 : v.adjHead[v.x]'(by omega) = headPtr (v.heChains v.x) := by
    rw [← List.getD_eq_getElem _ _ (by omega)]
    have := hadj.buckets.head_eq v.x hxlt
    cases h : v.heChains v.x <;> simpa [headPtr, h] using this
  rw [hcur0] at hcur
  sep_apply (pass2ExtraArrays_eq vDepthA vCNA qA origA cnVertA cnCostA
    v.vDepth v.vCN v.qBuf v.origTail v.cnVert v.cnCost).symm
  sep_while (fun st : DirectScanSt =>
      (⟨[adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA,
          origA, cnVertA, cnCostA, v.H.m, v.numCN0, v.x, st.Q.length,
          dx, st.cur, st.idx, st.y, st.vy, st.e],
        DirectScanInv v st,
        150 * st.rem.length + 12,
        [Assn.list adjA v.adjHead, Assn.list heToA v.heTo, Assn.list heEdgeA v.heEdge,
         Assn.list heNextA v.heNext, Assn.list visA st.vis,
         pass2ExtraArrays vDepthA vCNA qA origA cnVertA cnCostA
           st.vDepth st.vCN st.qBuf st.origTail st.cnVert st.cnCost]⟩ : SInv))
    (fun st => st.rem.length)
    from ⟨cur, 0, 0, 0, 0, [], v.heChains v.x, v.vis, v.vDepth, v.vCN, v.qBuf,
      v.origTail, v.cnVert, v.cnCost, v.Q⟩
    with ⟨cur, idx, y, vy, e, pref, rem, vis, vDepth, vCN, qBuf,
      origTail, cnVert, cnCost, Q⟩
  · dsimp only [DirectScanInv] at hinv
    obtain ⟨hsplit, hcur_eq, hxQ', hdx_same, hgd, hqb, ⟨extra, hQeq⟩, hpref⟩ := hinv
    have hvl := hgd.vis_len
    have hvdl := hgd.vDepth_len
    have hvcnl := hgd.vCN_len
    have horigl := hgd.origTail_len
    have hcnvl := hgd.cnVert_len
    have hcncl := hgd.cnCost_len
    have hql := hqb.1
    obtain ⟨eIdx, rem', rfl, hcur_val, heIdx_lt, hsplit', hnext_eq⟩ :=
      hadj.buckets.walk_step hxlt hsplit hcur_eq (Nat.ne_of_gt hcond)
    have heIdx_mem : eIdx ∈ v.heChains v.x := by rw [hsplit]; simp
    obtain ⟨hy_lt, he_mem, hjoins⟩ := hadj.he_valid v.x hxlt eIdx heIdx_mem
    have hy_comp : v.heTo.getD eIdx 0 ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root :=
      mem_compVerts.mpr ⟨hy_lt, reachableIn_trans (mem_compVerts.mp (hgd.mem_comp v.x hxQ')).2
        (reachableIn_step he_mem hjoins)⟩
    have he_lt : v.heEdge.getD eIdx 0 < v.H.m := he_mem.1.1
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
    · -- vis[y] < 2: discover y
      obtain ⟨hdy_le, hynot, hQlt_n, hcn_lt, hgd'⟩ :=
        hgd.discover hV hF hxQ' he_mem hjoins hy_lt hcond_1
      have hqb' := hqb.push (v := v.heTo.getD eIdx 0) hQlt_n
      have hdx_val : dx = vDepth.getD v.x 0 := by rw [hdx, hdx_same]
      have hdx_le : dx + 1 ≤ v.H.m := by omega
      have hne_xy : v.x ≠ v.heTo.getD eIdx 0 := fun h => hynot (h ▸ hxQ')
      have hedge_get : v.heEdge[cur - 1]'(by omega) = v.heEdge.getD eIdx 0 := by
        simp only [hidx_eq]; exact (List.getD_eq_getElem _ _ (by omega)).symm
      have hnxt_get : v.heNext[cur - 1]'(by omega) = headPtr rem' := by
        simp only [hidx_eq]
        rw [← List.getD_eq_getElem _ _ (by omega)]
        exact hnext_eq
      let varg : DirectVisitVal := ⟨v.H.n, v.H.m, v.numCN0, v.heTo.getD eIdx 0,
        v.heEdge.getD eIdx 0, dx, Q.length, vis, vDepth, vCN, qBuf, origTail, cnVert, cnCost⟩
      sep_step
      rw [hedge_get] at he_1
      subst he_1
      sep_step from varg
      have hqt_eq : qTail = varg.qTail + 1 := by assumption
      dsimp only [varg] at hqt_eq ⊢
      sep_step
      rw [hnxt_get] at hcur_1
      subst hcur_1
      sep_step
      have hQlen' : (Q ++ [v.heTo.getD eIdx 0]).length = Q.length + 1 := by simp
      have hvdx' : (vDepth.set (v.heTo.getD eIdx 0) (dx + 1)).getD v.x 0 = v.vDepth.getD v.x 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hvdl, hxlt]), List.getElem_set_ne (Ne.symm hne_xy),
          ← List.getD_eq_getElem _ _ (by rw [hvdl]; exact hxlt), hdx_same]
      have hgd'' : Pass2Good v.H v.r v.c v.j v.root v.numCN0
          v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
          (vis.set (v.heTo.getD eIdx 0) 2)
          (vDepth.set (v.heTo.getD eIdx 0) (dx + 1))
          (vCN.set (v.heTo.getD eIdx 0) (v.numCN0 + Q.length))
          (origTail.set (v.heEdge.getD eIdx 0) (v.heTo.getD eIdx 0))
          (cnVert.set (v.numCN0 + Q.length) (v.heTo.getD eIdx 0))
          (cnCost.set (v.numCN0 + Q.length) (v.H.m + 1 - (dx + 1)))
          (Q ++ [v.heTo.getD eIdx 0]) := by
        simpa only [hdx_val] using hgd'
      have hinv' : DirectScanInv v ⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0,
          vis.getD (v.heTo.getD eIdx 0) 0, v.heEdge.getD eIdx 0,
          pref ++ [eIdx], rem',
          vis.set (v.heTo.getD eIdx 0) 2,
          vDepth.set (v.heTo.getD eIdx 0) (dx + 1),
          vCN.set (v.heTo.getD eIdx 0) (v.numCN0 + Q.length),
          qBuf.set Q.length (v.heTo.getD eIdx 0),
          origTail.set (v.heEdge.getD eIdx 0) (v.heTo.getD eIdx 0),
          cnVert.set (v.numCN0 + Q.length) (v.heTo.getD eIdx 0),
          cnCost.set (v.numCN0 + Q.length) (v.H.m + 1 - (dx + 1)),
          Q ++ [v.heTo.getD eIdx 0]⟩ := by
        refine ⟨hsplit', rfl, List.mem_append_left _ hxQ', hvdx', hgd'', hqb',
          ⟨extra ++ [v.heTo.getD eIdx 0], by rw [hQeq, List.append_assoc]⟩, ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact List.mem_append_left _ (hpref i hi)
        · simp only [List.mem_singleton] at hi; subst hi; exact List.mem_append_right _ (by simp)
      rw [hqt_eq, ← hQlen']
      sep_exists (⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0,
          vis.getD (v.heTo.getD eIdx 0) 0, v.heEdge.getD eIdx 0,
          pref ++ [eIdx], rem',
          vis.set (v.heTo.getD eIdx 0) 2,
          vDepth.set (v.heTo.getD eIdx 0) (dx + 1),
          vCN.set (v.heTo.getD eIdx 0) (v.numCN0 + Q.length),
          qBuf.set Q.length (v.heTo.getD eIdx 0),
          origTail.set (v.heEdge.getD eIdx 0) (v.heTo.getD eIdx 0),
          cnVert.set (v.numCN0 + Q.length) (v.heTo.getD eIdx 0),
          cnCost.set (v.numCN0 + Q.length) (v.H.m + 1 - (dx + 1)),
          Q ++ [v.heTo.getD eIdx 0]⟩ : DirectScanSt)
    · -- vis[y] ≥ 2: already in Q
      have hy_inQ : v.heTo.getD eIdx 0 ∈ Q := (hgd.mem_iff hy_comp).mpr (by omega)
      have hnxt_get : v.heNext[cur - 1]'(by omega) = headPtr rem' := by
        simp only [hidx_eq]
        rw [← List.getD_eq_getElem _ _ (by omega)]
        exact hnext_eq
      sep_step
      rw [hnxt_get] at hcur_1
      subst hcur_1
      sep_step
      have hinv' : DirectScanInv v ⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0,
          vis.getD (v.heTo.getD eIdx 0) 0, e,
          pref ++ [eIdx], rem', vis, vDepth, vCN, qBuf, origTail, cnVert, cnCost, Q⟩ := by
        refine ⟨hsplit', rfl, hxQ', hdx_same, hgd, hqb, ⟨extra, hQeq⟩, ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hpref i hi
        · simp only [List.mem_singleton] at hi; subst hi; exact hy_inQ
      sep_exists (⟨headPtr rem', cur - 1, v.heTo.getD eIdx 0,
          vis.getD (v.heTo.getD eIdx 0) 0, e,
          pref ++ [eIdx], rem', vis, vDepth, vCN, qBuf, origTail, cnVert, cnCost, Q⟩ : DirectScanSt)
  · dsimp only [DirectScanInv] at hinv
    obtain ⟨hsplit, hcur_eq, _, _, hgd, hqb, hextra, hpref⟩ := hinv
    have hrem : rem = [] := LinkedBuckets.walk_done hcur_eq (by omega)
    subst hrem
    simp only [List.append_nil] at hsplit
    have hall : ∀ idx ∈ v.heChains v.x, v.heTo.getD idx 0 ∈ Q := by
      rw [hsplit]; exact hpref
    sep_apply pass2ExtraArrays_eq vDepthA vCNA qA origA cnVertA cnCostA
      vDepth vCN qBuf origTail cnVert cnCost
    sep_run

/-! ### Pass 2 outer BFS procedure (`starDirectTree`) -/

/-- Pass 2 BFS from `root = rootOf H F s`: directs all edges of `root`'s component in old color
`j` toward `root`, sets `vDepth`, `vCN`, `origTail`, `cnVert`, `cnCost`, marks `vis = 2` on the
component, and returns the updated `numCN = numCN0 + |comp|`. -/
wram_def starDirectTree (scanP : ℕ) (adjHead, heTo, heEdge, heNext, vis, vDepth, vCN, queue,
    origTail, cnVert, cnCost, m, root, numCN0) {
  mem[vis + root] := 2
  mem[vDepth + root] := 0
  mem[vCN + root] := numCN0
  mem[cnVert + numCN0] := root
  mem[cnCost + numCN0] := m + 1
  mem[queue + 0] := root
  qHead := 0
  qTail := 1
  while (qHead < qTail) {
    x := mem[queue + qHead]
    qHead := qHead + 1
    qTail := scanP(adjHead, heTo, heEdge, heNext, vis, vDepth, vCN, queue,
      origTail, cnVert, cnCost, m, numCN0, x, qTail)
    skip
  }
  return numCN0 + qTail
}

/-- Named value for `starDirectTree`. -/
structure DirectTreeVal where
  H : Multigraph
  r : ℕ
  c : ℕ → ℕ
  j : ℕ
  root : ℕ
  numCN0 : ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  heChains : ℕ → List ℕ
  vis₀ : List ℕ
  vDepth₀ : List ℕ
  vCN₀ : List ℕ
  qBuf₀ : List ℕ
  origTail₀ : List ℕ
  cnVert₀ : List ℕ
  cnCost₀ : List ℕ

/-- Cost of `starDirectTree`: linear in component size plus sum of degrees. -/
noncomputable def directTreeCost (v : DirectTreeVal) : ℕ :=
  150 * chainDegSum v.heChains (compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root) +
    90 * (compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root).card + 90

/-- Specification of `starDirectTree`. -/
def starDirectTreeSpec (w : ℕ) : Spec DirectTreeVal where
  pre v args := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ)
      (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA,
        origA, cnVertA, cnCostA, v.H.m, v.root, v.numCN0] ∧
      v.H.IsValid ∧
      v.H.IsForest (oldColorEdges v.H v.r v.c v.j) ∧
      ColorAdj v.H (oldColorEdges v.H v.r v.c v.j) v.adjHead v.heTo v.heEdge v.heNext v.heChains ∧
      v.root < v.H.n ∧
      rootOf v.H (oldColorEdges v.H v.r v.c v.j) v.root = v.root ∧
      v.numCN0 + (compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root).card ≤ 2 * v.H.m ∧
      v.vis₀.length = v.H.n ∧
      (∀ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root, v.vis₀.getD u 0 = 1) ∧
      v.vDepth₀.length = v.H.n ∧
      v.vCN₀.length = v.H.n ∧
      v.qBuf₀.length = v.H.n ∧
      v.origTail₀.length = v.H.m ∧
      v.cnVert₀.length = 2 * v.H.m ∧
      v.cnCost₀.length = 2 * v.H.m ∧
      v.H.n < 2 ^ w ∧ 2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list visA v.vis₀ *
    Assn.list vDepthA v.vDepth₀ *
    Assn.list vCNA v.vCN₀ *
    Assn.list qA v.qBuf₀ *
    Assn.list origA v.origTail₀ *
    Assn.list cnVertA v.cnVert₀ *
    Assn.list cnCostA v.cnCost₀
  post v args ret := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ)
      (visA : ℕ) (vDepthA : ℕ) (vCNA : ℕ) (qA : ℕ)
      (origA : ℕ) (cnVertA : ℕ) (cnCostA : ℕ)
      (vis' : List ℕ) (vDepth' : List ℕ) (vCN' : List ℕ) (qBuf' : List ℕ)
      (origTail' : List ℕ) (cnVert' : List ℕ) (cnCost' : List ℕ) (Q : List ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA,
        origA, cnVertA, cnCostA, v.H.m, v.root, v.numCN0] ∧
      ret = v.numCN0 + Q.length ∧
      Q.Nodup ∧
      (∀ u, u ∈ Q ↔ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root) ∧
      vis'.length = v.H.n ∧ vDepth'.length = v.H.n ∧ vCN'.length = v.H.n ∧
      qBuf'.length = v.H.n ∧ origTail'.length = v.H.m ∧
      cnVert'.length = 2 * v.H.m ∧ cnCost'.length = 2 * v.H.m ∧
      (∀ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root, vis'.getD u 0 = 2) ∧
      (∀ u < v.H.n, u ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root →
        vis'.getD u 0 = v.vis₀.getD u 0) ∧
      (∀ u < v.H.n, u ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root →
        vDepth'.getD u 0 = v.vDepth₀.getD u 0) ∧
      (∀ i (hi : i < Q.length),
        vCN'.getD (Q[i]'hi) 0 = v.numCN0 + i ∧
        cnVert'.getD (v.numCN0 + i) 0 = Q[i]'hi ∧
        cnCost'.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (Q[i]'hi)) ∧
      (∀ u < v.H.n, u ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root →
        vCN'.getD u 0 = v.vCN₀.getD u 0) ∧
      (∀ i < v.numCN0, cnVert'.getD i 0 = v.cnVert₀.getD i 0 ∧
        cnCost'.getD i 0 = v.cnCost₀.getD i 0) ∧
      (∀ e ∈ oldColorEdges v.H v.r v.c v.j,
        edgeFst v.H e ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root →
        origTail'.getD e 0 = origTail v.H v.r v.c e) ∧
      (∀ e < v.H.m,
        (e ∉ oldColorEdges v.H v.r v.c v.j ∨
          (edgeFst v.H e ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root ∧
           edgeSnd v.H e ∉ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root)) →
        origTail'.getD e 0 = v.origTail₀.getD e 0)⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list visA vis' *
    Assn.list vDepthA vDepth' *
    Assn.list vCNA vCN' *
    Assn.list qA qBuf' *
    Assn.list origA origTail' *
    Assn.list cnVertA cnVert' *
    Assn.list cnCostA cnCost'

private structure DirectTreeSt where
  qHead : ℕ
  x : ℕ
  vis : List ℕ
  vDepth : List ℕ
  vCN : List ℕ
  qBuf : List ℕ
  origTail : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ
  Q : List ℕ

private def DirectTreeInv (v : DirectTreeVal) (st : DirectTreeSt) : Prop :=
  st.qHead ≤ st.Q.length ∧
  v.root ∈ st.Q ∧
  Pass2Good v.H v.r v.c v.j v.root v.numCN0
    v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
    st.vis st.vDepth st.vCN st.origTail st.cnVert st.cnCost st.Q ∧
  QueueBuf v.H.n st.Q st.qBuf ∧
  (∀ i < st.qHead, ∀ idx ∈ v.heChains (st.Q.getD i 0), v.heTo.getD idx 0 ∈ st.Q)

private theorem pass2Good_init {v : DirectTreeVal} (hV : v.H.IsValid)
    (hF : v.H.IsForest (oldColorEdges v.H v.r v.c v.j))
    (hroot_lt : v.root < v.H.n)
    (hroot_id : rootOf v.H (oldColorEdges v.H v.r v.c v.j) v.root = v.root)
    (hcn_bd : v.numCN0 + (compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root).card ≤ 2 * v.H.m)
    (hvis0 : v.vis₀.length = v.H.n)
    (hcomp1 : ∀ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root, v.vis₀.getD u 0 = 1)
    (hvd0 : v.vDepth₀.length = v.H.n) (hvcn0 : v.vCN₀.length = v.H.n)
    (horig0 : v.origTail₀.length = v.H.m)
    (hcnv0 : v.cnVert₀.length = 2 * v.H.m) (hcnc0 : v.cnCost₀.length = 2 * v.H.m) :
    v.numCN0 < 2 * v.H.m ∧
    Pass2Good v.H v.r v.c v.j v.root v.numCN0
      v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
      (v.vis₀.set v.root 2) (v.vDepth₀.set v.root 0) (v.vCN₀.set v.root v.numCN0)
      v.origTail₀ (v.cnVert₀.set v.numCN0 v.root) (v.cnCost₀.set v.numCN0 (v.H.m + 1)) [v.root] := by
  set F := oldColorEdges v.H v.r v.c v.j
  have hr_comp : v.root ∈ compVerts v.H F v.root :=
    mem_compVerts.mpr ⟨hroot_lt, reachableIn_refl _ _ _⟩
  have hcard_pos : 1 ≤ (compVerts v.H F v.root).card := Finset.card_pos.mpr ⟨v.root, hr_comp⟩
  have hcn_lt : v.numCN0 < 2 * v.H.m := by omega
  have hdep0 : depthIn v.H F v.root = 0 := by
    have := depthIn_root hV hF v.root; rwa [hroot_id] at this
  refine ⟨hcn_lt, {
    vis_len := by simp [hvis0]
    vDepth_len := by simp [hvd0]
    vCN_len := by simp [hvcn0]
    origTail_len := horig0
    cnVert_len := by simp [hcnv0]
    cnCost_len := by simp [hcnc0]
    numCN_bound := hcn_bd
    root_is_root := hroot_id
    comp_one := hcomp1
    nodup := List.nodup_singleton v.root
    mem_comp := fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hr_comp
    vis_eq_two := fun u hu => by
      simp only [List.mem_singleton] at hu; subst hu
      rw [List.getD_eq_getElem _ _ (by simp [hvis0, hroot_lt]), List.getElem_set_self]
    vis_eq_old := fun u hu hnot => by
      have hne : u ≠ v.root := fun h => hnot (by simp [h])
      rw [List.getD_eq_getElem _ _ (by simp [hvis0, hu]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hvis0]; exact hu)]
    depth_eq := fun u hu => by
      simp only [List.mem_singleton] at hu; subst hu
      rw [List.getD_eq_getElem _ _ (by simp [hvd0, hroot_lt]), List.getElem_set_self, hdep0]
    depth_eq_old := fun u hu hnot => by
      have hne : u ≠ v.root := fun h => hnot (by simp [h])
      rw [List.getD_eq_getElem _ _ (by simp [hvd0, hu]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hvd0]; exact hu)]
    vCN_eq := fun i hi => by
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_cons_zero, add_zero]
      rw [List.getD_eq_getElem _ _ (by simp [hvcn0, hroot_lt]), List.getElem_set_self]
    vCN_eq_old := fun u hu hnot => by
      have hne : u ≠ v.root := fun h => hnot (by simp [h])
      rw [List.getD_eq_getElem _ _ (by simp [hvcn0, hu]), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hvcn0]; exact hu)]
    cnVert_eq := fun i hi => by
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_cons_zero, add_zero]
      rw [List.getD_eq_getElem _ _ (by simp [hcnv0, hcn_lt]), List.getElem_set_self]
    cnVert_old := fun i hi => by
      have hne : i ≠ v.numCN0 := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hcnv0]; omega), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hcnv0]; omega)]
    cnCost_eq := fun i hi => by
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_cons_zero, add_zero]
      rw [List.getD_eq_getElem _ _ (by simp [hcnc0, hcn_lt]), List.getElem_set_self]
      unfold colorCost; rw [hdep0]; omega
    cnCost_old := fun i hi => by
      have hne : i ≠ v.numCN0 := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hcnc0]; omega), List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hcnc0]; omega)]
    path_closed := fun u hu steps hsteps => by
      simp only [List.mem_singleton] at hu; subst hu
      have hnil : steps = [] := hsteps.eq_nil_of_eq
      subst hnil
      simp
    origTail_old := fun _ _ _ => rfl
  }⟩

private theorem directTree_complete {v : DirectTreeVal} (hV : v.H.IsValid)
    (hadj : ColorAdj v.H (oldColorEdges v.H v.r v.c v.j) v.adjHead v.heTo v.heEdge v.heNext v.heChains)
    (hr : v.root < v.H.n)
    {vis vDepth vCN qBuf origTail cnVert cnCost Q : List ℕ}
    (hinv : DirectTreeInv v ⟨Q.length, 0, vis, vDepth, vCN, qBuf, origTail, cnVert, cnCost, Q⟩) :
    ∀ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root, u ∈ Q := by
  obtain ⟨_, hrQ, _, _, hclosed⟩ := hinv
  have hstep : ∀ a b steps, v.H.IsWalk (oldColorEdges v.H v.r v.c v.j) a steps b →
      a < v.H.n → a ∈ Q → b ∈ Q := by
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
  exact hstep v.root u steps hw hr hrQ

private theorem directTree_edges_directed {v : DirectTreeVal} (hV : v.H.IsValid)
    (hF : v.H.IsForest (oldColorEdges v.H v.r v.c v.j))
    {vis vDepth vCN otBuf cnVert cnCost Q : List ℕ}
    (hgd : Pass2Good v.H v.r v.c v.j v.root v.numCN0
      v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
      vis vDepth vCN otBuf cnVert cnCost Q)
    (hall : ∀ u ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root, u ∈ Q) :
    ∀ e ∈ oldColorEdges v.H v.r v.c v.j,
      edgeFst v.H e ∈ compVerts v.H (oldColorEdges v.H v.r v.c v.j) v.root →
      otBuf.getD e 0 = origTail v.H v.r v.c e := by
  set F := oldColorEdges v.H v.r v.c v.j
  intro e he hu_comp
  have hem : e < v.H.m := he.1.1
  have hje : v.H.Joins e (edgeFst v.H e) (edgeSnd v.H e) := by
    have hm : e < v.H.edges.length := hem
    left
    simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some,
      Prod.mk.eta]
  have hv_comp : edgeSnd v.H e ∈ compVerts v.H F v.root :=
    mem_compVerts.mpr ⟨edgeSnd_lt hV hem, reachableIn_trans (mem_compVerts.mp hu_comp).2
      (reachableIn_step he hje)⟩
  have hru : rootOf v.H F (edgeFst v.H e) = v.root := by
    rw [← hgd.root_is_root]; exact (rootOf_eq_of_reachable (mem_compVerts.mp hu_comp).2).symm
  obtain ⟨wu, hwu⟩ := (mem_compVerts.mp hu_comp).2
  obtain ⟨pu, hpu, _⟩ := hwu.exists_isPath
  have hpu' : v.H.IsPath F (rootOf v.H F (edgeFst v.H e)) pu (edgeFst v.H e) := hru.symm ▸ hpu
  obtain ⟨hruv, hcases⟩ := depthIn_adj_cases_root hV hF he hje
  rcases hcases hpu' with ⟨hpv, _⟩ | ⟨_, hdep⟩
  · have hpv' : v.H.IsPath F v.root (pu ++ [(e, edgeSnd v.H e)]) (edgeSnd v.H e) := by
      rwa [← hruv, hru] at hpv
    exact (hgd.path_closed _ (hall _ hv_comp) _ hpv').2 e (by simp)
  · -- `edgeFst` is the child of `edgeSnd`: `e` lies on `pu`!
    obtain ⟨wv, hwv⟩ := (mem_compVerts.mp hv_comp).2
    obtain ⟨pv, hpv, _⟩ := hwv.exists_isPath
    have hrv : rootOf v.H F (edgeSnd v.H e) = v.root := hruv.symm.trans hru
    have hpv' : v.H.IsPath F (rootOf v.H F (edgeSnd v.H e)) pv (edgeSnd v.H e) := hrv.symm ▸ hpv
    rcases (depthIn_adj_cases_root hV hF he hje.symm).2 hpv' with ⟨hpu2, _⟩ | ⟨_, hdep2⟩
    · have hpu2' : v.H.IsPath F v.root (pv ++ [(e, edgeFst v.H e)]) (edgeFst v.H e) := by
        rwa [hru] at hpu2
      exact (hgd.path_closed _ (hall _ hu_comp) _ hpu2').2 e (by simp)
    · omega

/-- Explicit cost proof for `starDirectTree`. -/
theorem starDirectTree_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (starDirectTree scanP))
    (hscan : Meets w p scanP ((starDirectScanSpec w).withCost fun v _ => 150 * (v.heChains v.x).length + 40)) :
    Meets w p f ((starDirectTreeSpec w).withCost fun v _ => directTreeCost v) := by
  sep_enter v with hV hF hadj hr hroot_id hcn_bd hvis0 hcomp1 hvd0 hvcn0 hqbuf0 horig0 hcnv0 hcnc0 hn hm2
  set F := oldColorEdges v.H v.r v.c v.j
  have hr_comp : v.root ∈ compVerts v.H F v.root := mem_compVerts.mpr ⟨hr, reachableIn_refl _ _ _⟩
  have hcard_pos : 1 ≤ (compVerts v.H F v.root).card := Finset.card_pos.mpr ⟨v.root, hr_comp⟩
  obtain ⟨hcn_lt, hgd0⟩ := pass2Good_init hV hF hr hroot_id hcn_bd hvis0 hcomp1 hvd0 hvcn0 horig0 hcnv0 hcnc0
  have hqb0 : QueueBuf v.H.n [v.root] (v.qBuf₀.set 0 v.root) := by
    have h0 : QueueBuf v.H.n [] v.qBuf₀ := ⟨hqbuf0, Nat.zero_le _, fun _ h => by simp at h⟩
    simpa using h0.push (show ([] : List ℕ).length < v.H.n by simp; omega)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_while (fun st : DirectTreeSt =>
      (⟨[adjA, heToA, heEdgeA, heNextA, visA, vDepthA, vCNA, qA,
          origA, cnVertA, cnCostA, v.H.m, v.root, v.numCN0, st.qHead, st.Q.length, st.x],
        DirectTreeInv v st,
        150 * (chainDegSum v.heChains (compVerts v.H F v.root) -
               chainDegSum v.heChains (st.Q.take st.qHead).toFinset) +
          90 * ((compVerts v.H F v.root).card - st.qHead) + 20,
        [Assn.list adjA v.adjHead, Assn.list heToA v.heTo, Assn.list heEdgeA v.heEdge,
         Assn.list heNextA v.heNext, Assn.list visA st.vis, Assn.list vDepthA st.vDepth,
         Assn.list vCNA st.vCN, Assn.list qA st.qBuf, Assn.list origA st.origTail,
         Assn.list cnVertA st.cnVert, Assn.list cnCostA st.cnCost]⟩ : SInv))
    (fun st => (compVerts v.H F v.root).card - st.qHead)
    from ⟨0, 0, v.vis₀.set v.root 2, v.vDepth₀.set v.root 0, v.vCN₀.set v.root v.numCN0,
      v.qBuf₀.set 0 v.root, v.origTail₀, v.cnVert₀.set v.numCN0 v.root,
      v.cnCost₀.set v.numCN0 (v.H.m + 1), [v.root]⟩
    with ⟨qHead, x, vis, vDepth, vCN, qBuf, otBuf, cnVert, cnCost, Q⟩
  · dsimp only [DirectTreeInv] at hinv
    obtain ⟨hqle, hrQ, hgd, hqb, hclosed⟩ := hinv
    have hqlen_le : Q.length ≤ (compVerts v.H F v.root).card := hgd.length_le
    have hqbuf_len : qBuf.length = v.H.n := hqb.1
    have hQle_n : Q.length ≤ v.H.n := hqb.2.1
    have hq_get : qBuf[qHead]'(by omega) = Q.getD qHead 0 := by
      rw [← List.getD_eq_getElem _ _ (by omega)]; exact hqb.2.2 qHead hcond
    have hx_mem : Q.getD qHead 0 ∈ Q := by
      rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
    have hdeg_succ : chainDegSum v.heChains (Q.take (qHead + 1)).toFinset =
        (v.heChains (Q.getD qHead 0)).length +
        chainDegSum v.heChains (Q.take qHead).toFinset := by
      have htake : Q.take (qHead + 1) = Q.take qHead ++ [Q.getD qHead 0] := by
        rw [List.getD_eq_getElem _ _ hcond, List.take_succ_eq_append_getElem hcond]
      rw [htake, List.toFinset_append]
      have hsing : [Q.getD qHead 0].toFinset = {Q.getD qHead 0} := by simp
      rw [hsing, Finset.union_comm, Finset.singleton_union]
      have hnot : Q.getD qHead 0 ∉ (Q.take qHead).toFinset := by
        rw [List.mem_toFinset, List.getD_eq_getElem _ _ hcond]
        intro hmem
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
        simp only [List.length_take, Nat.min_eq_left hcond.le] at hk
        rw [List.getElem_take] at hget
        have := (hgd.nodup.getElem_inj_iff).mp hget
        omega
      exact chainDegSum_insert hnot
    have hdeg_le : chainDegSum v.heChains (Q.take (qHead + 1)).toFinset ≤
        chainDegSum v.heChains (compVerts v.H F v.root) :=
      chainDegSum_mono fun u hu => hgd.mem_comp u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
    sep_step
    rw [hq_get]
    sep_step
    let arg : DirectScanVal := ⟨v.H, v.r, v.c, v.j, v.root, v.numCN0, Q.getD qHead 0,
      v.adjHead, v.heTo, v.heEdge, v.heNext, v.heChains,
      v.vis₀, v.vDepth₀, v.vCN₀, v.origTail₀, v.cnVert₀, v.cnCost₀,
      vis, vDepth, vCN, otBuf, cnVert, cnCost, Q, qBuf⟩
    sep_step from arg
    have hgd' : Pass2Good v.H v.r v.c v.j v.root v.numCN0
        v.vis₀ v.vDepth₀ v.vCN₀ v.origTail₀ v.cnVert₀ v.cnCost₀
        vis' vDepth' vCN' origTail' cnVert' cnCost' Q' := by assumption
    have hqb' : QueueBuf v.H.n Q' qBuf' := by assumption
    have hextra : ∃ extra, Q' = Q ++ extra := by assumption
    have hallx : ∀ idx ∈ v.heChains (Q.getD qHead 0), v.heTo.getD idx 0 ∈ Q' := by assumption
    obtain ⟨extra, hQeq⟩ := hextra
    have htake_eq : Q'.take (qHead + 1) = Q.take (qHead + 1) := by
      rw [hQeq, List.take_append_of_le_length (by omega)]
    have hinv' : DirectTreeInv v ⟨qHead + 1, Q.getD qHead 0, vis', vDepth', vCN', qBuf',
        origTail', cnVert', cnCost', Q'⟩ := by
      dsimp only [DirectTreeInv]
      refine ⟨by rw [hQeq, List.length_append]; omega,
        by rw [hQeq]; exact List.mem_append_left _ hrQ, hgd', hqb', ?_⟩
      intro i hi idx hidx
      have hqi : Q'.getD i 0 = Q.getD i 0 := by
        rw [hQeq, List.getD_append _ _ _ _ (by omega)]
      rw [hqi] at hidx
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [hQeq]; exact List.mem_append_left _ (hclosed i hilt idx hidx)
      · exact hallx idx hidx
    sep_step
    sep_exists (⟨qHead + 1, Q.getD qHead 0, vis', vDepth', vCN', qBuf',
        origTail', cnVert', cnCost', Q'⟩ : DirectTreeSt)
    · dsimp only [arg]; rw [htake_eq]; omega
  · dsimp only [DirectTreeInv] at hinv
    obtain ⟨hqle, hrQ, hgd, hqb, hclosed⟩ := hinv
    have hqeq : qHead = Q.length := by omega
    subst hqeq
    have hall : ∀ u ∈ compVerts v.H F v.root, u ∈ Q :=
      directTree_complete hV hadj hr ⟨le_rfl, hrQ, hgd, hqb, hclosed⟩
    have hmem_iff : ∀ u, u ∈ Q ↔ u ∈ compVerts v.H F v.root :=
      fun u => ⟨hgd.mem_comp u, hall u⟩
    have hQlen_le : Q.length ≤ (compVerts v.H F v.root).card := hgd.length_le
    have hdeg_end : chainDegSum v.heChains (Q.take Q.length).toFinset ≤
        chainDegSum v.heChains (compVerts v.H F v.root) :=
      chainDegSum_mono fun u hu => hgd.mem_comp u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
    have hret_lt : v.numCN0 + Q.length < 2 ^ w := by omega
    have hedges := directTree_edges_directed hV hF hgd hall
    have hnodup : Q.Nodup := hgd.nodup
    have hvis_len : vis.length = v.H.n := hgd.vis_len
    have hvDepth_len : vDepth.length = v.H.n := hgd.vDepth_len
    have hvCN_len : vCN.length = v.H.n := hgd.vCN_len
    have hqBuf_len : qBuf.length = v.H.n := hqb.1
    have hot_len : otBuf.length = v.H.m := hgd.origTail_len
    have hcnV_len : cnVert.length = 2 * v.H.m := hgd.cnVert_len
    have hcnC_len : cnCost.length = 2 * v.H.m := hgd.cnCost_len
    have hvis_two : ∀ u ∈ compVerts v.H F v.root, vis.getD u 0 = 2 :=
      fun u hu => hgd.vis_eq_two u (hall u hu)
    have hvis_old : ∀ u < v.H.n, u ∉ compVerts v.H F v.root → vis.getD u 0 = v.vis₀.getD u 0 :=
      fun u hu hnot => hgd.vis_eq_old u hu (fun hm => hnot (hgd.mem_comp u hm))
    have hvd_old : ∀ u < v.H.n, u ∉ compVerts v.H F v.root → vDepth.getD u 0 = v.vDepth₀.getD u 0 :=
      fun u hu hnot => hgd.depth_eq_old u hu (fun hm => hnot (hgd.mem_comp u hm))
    have hcn_all : ∀ i (hi : i < Q.length),
        vCN.getD (Q[i]'hi) 0 = v.numCN0 + i ∧
        cnVert.getD (v.numCN0 + i) 0 = Q[i]'hi ∧
        cnCost.getD (v.numCN0 + i) 0 = colorCost v.H v.r v.c v.j (Q[i]'hi) :=
      fun i hi => ⟨hgd.vCN_eq i hi, hgd.cnVert_eq i hi, hgd.cnCost_eq i hi⟩
    have hvcn_old : ∀ u < v.H.n, u ∉ compVerts v.H F v.root → vCN.getD u 0 = v.vCN₀.getD u 0 :=
      fun u hu hnot => hgd.vCN_eq_old u hu (fun hm => hnot (hgd.mem_comp u hm))
    have hcn_old : ∀ i < v.numCN0, cnVert.getD i 0 = v.cnVert₀.getD i 0 ∧
        cnCost.getD i 0 = v.cnCost₀.getD i 0 :=
      fun i hi => ⟨hgd.cnVert_old i hi, hgd.cnCost_old i hi⟩
    have horig_old := hgd.origTail_old
    sep_step
  · dsimp only [F, directTreeCost, chainDegSum]; omega

end Arboricity.Star
