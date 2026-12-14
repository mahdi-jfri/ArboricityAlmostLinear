module

public import Arboricity.Choose.Adjust
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Reconnection to `r`, Lemma 5.9, and Lemma 5.11

This file formalizes lines 10–14 of Algorithm 3 (`AdjustWeights`, Section 5.3)
and proves Lemmas 5.9 and 5.11:

* **Reconnection to `r`**: `keptEdgeIndices`, `keptColoredEdges`, `reconnectedEdges`,
  `reconnectAllEdges`, `reconnectGraph` (`J`), and `reconnectColor` (`cJ`).
* **Graph properties of `J`**: `reconnectGraph_isValid`, `reconnectColor_isPartialColoring`,
  `reconnectGraph_color_isSpanningTree` (each color `i ∈ {1, …, k}` forms a spanning tree `F'_i`
  on `V ∪ {r}`), `reconnectGraph_m` (`J.m = k · G.n + G.uncolored c`), and `reconnectGraph_cut_eq`
  (removing isolated vertices in color `i` preserves `cut_{F_i^0}` and equals `cut_{F'_i}`).
* **Dense-set invariant** (`dense_cut_invariant`): throughout the `AdjustWeights` loop, every
  dense set `S ⊆ V` of `G` maintains `cut_{H_0}(S) / k < w(S)`.
* **Lemma 5.9** (`lemma_5_9`): assuming `w(r)` is nonnegative at the end of the loop, `J` and
  `w'` satisfy the three properties of Section 5.3.
* **Lemma 5.11** (`exists_terminal_adjustInit`, `lemma_5_11`): starting from `adjustInitState`,
  the loop terminates in at most `k n` steps and every terminal state yields `(J, cJ, w')` with
  each color a spanning tree on `V ∪ {r}`, nonnegative weights summing to `2(n/t + u/k)`, and
  every dense set `S` of `G` containing a subset `T ⊆ S` with `cut_{F'_i}(T) < w'(T)` for some
  color `i`.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Reconnection to `r` (Algorithm 3, lines 10–14) -/

/-- Edge indices of `H = graphH G k c` that remain in `active`, in input order. -/
noncomputable def keptEdgeIndices (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) : List ℕ :=
  (List.range (graphH G k c).m).filter fun j => decide (j ∈ active)

/-- The edges of `H_0` kept in `J`, paired with their colors in `H`. -/
noncomputable def keptColoredEdges (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (keptEdgeIndices G k c active).map fun j =>
    (((graphH G k c).edges[j]?).getD (0, 0), colorH G k c j)

/-- The reconnection edges added in lines 11–13 of Algorithm 3: for each color `i = 1, …, k` and
each `v < G.n` isolated in color `i` in `active`, add edge `(v, G.n)` of color `i`. -/
noncomputable def reconnectedEdges (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range k).flatMap fun i0 =>
    ((List.range G.n).filter fun v =>
      @decide (IsIsolatedInColor G k c active (i0 + 1) v) (Classical.propDecidable _)).map
      fun v => ((v, G.n), i0 + 1)

/-- All `(edge, color)` pairs of the graph `J` returned by `AdjustWeights`. -/
noncomputable def reconnectAllEdges (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) : List ((ℕ × ℕ) × ℕ) :=
  keptColoredEdges G k c active ++ reconnectedEdges G k c active

/-- The graph `J` returned by `AdjustWeights` (Algorithm 3, lines 10–14). -/
noncomputable def reconnectGraph (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) : Multigraph :=
  ⟨G.n + 1, (reconnectAllEdges G k c active).map Prod.fst⟩

/-- The partial coloring of `reconnectGraph G k c active` (and `0` outside `J.m`). -/
noncomputable def reconnectColor (G : Multigraph) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) (j : ℕ) : ℕ :=
  ((reconnectAllEdges G k c active)[j]?.map Prod.snd).getD 0

lemma reconnectGraph_n (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) :
    (reconnectGraph G k c active).n = G.n + 1 := rfl

lemma keptEdgeIndices_nodup (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) :
    (keptEdgeIndices G k c active).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma mem_keptEdgeIndices {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m) {j : ℕ} :
    j ∈ keptEdgeIndices G k c active ↔ j ∈ active := by
  unfold keptEdgeIndices
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun hj => Finset.mem_range.mp (hsub hj)

lemma keptEdgeIndices_lt_m {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {j : ℕ} (hj : j ∈ keptEdgeIndices G k c active) :
    j < (graphH G k c).m := by
  unfold keptEdgeIndices at hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

lemma keptEdgeIndices_length {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m) :
    (keptEdgeIndices G k c active).length = active.card := by
  have hto : (keptEdgeIndices G k c active).toFinset = active := by
    ext j; rw [List.mem_toFinset, mem_keptEdgeIndices hsub]
  rw [← List.toFinset_card_of_nodup (keptEdgeIndices_nodup G k c active), hto]

lemma mem_reconnectedEdges {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {e : ℕ × ℕ} {i : ℕ} :
    (e, i) ∈ reconnectedEdges G k c active ↔
      1 ≤ i ∧ i ≤ k ∧ ∃ v < G.n, IsIsolatedInColor G k c active i v ∧ e = (v, G.n) := by
  unfold reconnectedEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i0, hi0, v, ⟨hv, hiso⟩, he, rfl⟩
    exact ⟨by omega, by omega, v, hv, hiso, he.symm⟩
  · rintro ⟨hi1, hik, v, hv, hiso, rfl⟩
    refine ⟨i - 1, by omega, v, ⟨hv, ?_⟩, rfl, by omega⟩
    rwa [Nat.sub_add_cancel hi1]

lemma reconnectedEdges_nodup (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) :
    (reconnectedEdges G k c active).Nodup := by
  unfold reconnectedEdges
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i0 _
    refine (List.Nodup.filter _ List.nodup_range).map ?_
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1.1
  · refine List.nodup_range.pairwise_of_forall_ne ?_
    intro a _ b _ hne
    simp only [Function.onFun, List.disjoint_left]
    intro x ha hb
    rcases List.mem_map.mp ha with ⟨v₁, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨v₂, _, h2⟩
    simp only [Prod.mk.injEq] at h2
    omega

lemma reconnectGraph_m_eq (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (active : Finset ℕ) :
    (reconnectGraph G k c active).m =
      (keptEdgeIndices G k c active).length + (reconnectedEdges G k c active).length := by
  simp [reconnectGraph, reconnectAllEdges, keptColoredEdges, Multigraph.m]

lemma reconnectGraph_edges_lt {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx : ℕ} (hidx : idx < (keptEdgeIndices G k c active).length) :
    (reconnectGraph G k c active).edges[idx]? =
      (graphH G k c).edges[(keptEdgeIndices G k c active)[idx]'hidx]? := by
  have hlen : (keptColoredEdges G k c active).length = (keptEdgeIndices G k c active).length := by
    simp [keptColoredEdges]
  have hj_lt : (keptEdgeIndices G k c active)[idx]'hidx < (graphH G k c).edges.length :=
    keptEdgeIndices_lt_m (List.getElem_mem hidx)
  unfold reconnectGraph reconnectAllEdges
  rw [List.map_append, List.getElem?_append_left (by simp [hlen, hidx]), List.getElem?_map,
    keptColoredEdges, List.getElem?_map, List.getElem?_eq_getElem hidx]
  simp [List.getElem?_eq_getElem hj_lt]

lemma reconnectColor_lt {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx : ℕ} (hidx : idx < (keptEdgeIndices G k c active).length) :
    reconnectColor G k c active idx = colorH G k c ((keptEdgeIndices G k c active)[idx]'hidx) := by
  have hlen : (keptColoredEdges G k c active).length = (keptEdgeIndices G k c active).length := by
    simp [keptColoredEdges]
  unfold reconnectColor reconnectAllEdges
  rw [List.getElem?_append_left (by omega), keptColoredEdges, List.getElem?_map,
    List.getElem?_eq_getElem hidx]
  simp

lemma reconnectGraph_edges_ge {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx : ℕ} (hge : (keptEdgeIndices G k c active).length ≤ idx) :
    (reconnectGraph G k c active).edges[idx]? =
      ((reconnectedEdges G k c active)[idx - (keptEdgeIndices G k c active).length]?).map Prod.fst := by
  have hlen : ((keptColoredEdges G k c active).map Prod.fst).length =
      (keptEdgeIndices G k c active).length := by simp [keptColoredEdges]
  unfold reconnectGraph reconnectAllEdges
  rw [List.map_append, List.getElem?_append_right (by omega), hlen, List.getElem?_map]

lemma reconnectColor_ge {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx : ℕ} (hge : (keptEdgeIndices G k c active).length ≤ idx) :
    reconnectColor G k c active idx =
      ((reconnectedEdges G k c active)[idx - (keptEdgeIndices G k c active).length]?.map
        Prod.snd).getD 0 := by
  have hlen : (keptColoredEdges G k c active).length = (keptEdgeIndices G k c active).length := by
    simp [keptColoredEdges]
  unfold reconnectColor reconnectAllEdges
  rw [List.getElem?_append_right (by omega), hlen]

lemma reconnectColor_eq_zero_of_ge_m {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx : ℕ} (hge : (reconnectGraph G k c active).m ≤ idx) :
    reconnectColor G k c active idx = 0 := by
  rw [reconnectGraph_m_eq] at hge
  rw [reconnectColor_ge (by omega)]
  have hnone : (reconnectedEdges G k c active)[idx - (keptEdgeIndices G k c active).length]? = none :=
    List.getElem?_eq_none (by omega)
  simp [hnone]

lemma reconnectGraph_newEdge_props {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx : ℕ} (hge : (keptEdgeIndices G k c active).length ≤ idx)
    (hlt : idx < (reconnectGraph G k c active).m) :
    ∃ v < G.n,
      IsIsolatedInColor G k c active (reconnectColor G k c active idx) v ∧
      1 ≤ reconnectColor G k c active idx ∧ reconnectColor G k c active idx ≤ k ∧
      (reconnectGraph G k c active).edges[idx]? = some (v, G.n) := by
  rw [reconnectGraph_m_eq] at hlt
  have hsub : idx - (keptEdgeIndices G k c active).length < (reconnectedEdges G k c active).length := by
    omega
  have hget : (reconnectedEdges G k c active)[idx - (keptEdgeIndices G k c active).length]? =
      some ((reconnectedEdges G k c active)[idx - (keptEdgeIndices G k c active).length]'hsub) :=
    List.getElem?_eq_getElem hsub
  have hmem := List.getElem_mem hsub
  cases hp : (reconnectedEdges G k c active)[idx - (keptEdgeIndices G k c active).length]'hsub with
  | mk e i =>
    rw [hp] at hget hmem
    obtain ⟨hi1, hik, v, hv, hiso, rfl⟩ := mem_reconnectedEdges.mp hmem
    have hcol : reconnectColor G k c active idx = i := by rw [reconnectColor_ge hge, hget]; simp
    have hedg : (reconnectGraph G k c active).edges[idx]? = some (v, G.n) := by
      rw [reconnectGraph_edges_ge hge, hget]; simp
    rw [hcol]
    exact ⟨v, hv, hiso, hi1, hik, hedg⟩

lemma reconnectGraph_isValid {G : Multigraph} (hG : G.IsValid) (k : ℕ) (c : ℕ → ℕ)
    (active : Finset ℕ) : (reconnectGraph G k c active).IsValid := by
  intro e he
  rw [reconnectGraph_n]
  unfold reconnectGraph reconnectAllEdges at he
  rw [List.map_append] at he
  rcases List.mem_append.mp he with heK | heR
  · unfold keptColoredEdges at heK
    rw [List.map_map] at heK
    rcases List.mem_map.mp heK with ⟨j, hj, rfl⟩
    have hj_lt : j < (graphH G k c).edges.length := keptEdgeIndices_lt_m hj
    have hv := graphH_isValid hG k c _ (List.getElem_mem hj_lt)
    rw [graphH_n] at hv
    simpa [List.getElem?_eq_getElem hj_lt] using hv
  · rcases List.mem_map.mp heR with ⟨⟨e', i⟩, hmem, rfl⟩
    obtain ⟨_, _, v, hv, _, rfl⟩ := mem_reconnectedEdges.mp hmem
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

lemma reconnectGraph_joins_lt {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    {idx u v : ℕ} (hidx : idx < (keptEdgeIndices G k c active).length) :
    (reconnectGraph G k c active).Joins idx u v ↔
      (graphH G k c).Joins ((keptEdgeIndices G k c active)[idx]'hidx) u v := by
  unfold Multigraph.Joins
  rw [reconnectGraph_edges_lt hidx]

/-- Each color `i ∈ {1, …, k}` forms a spanning tree in `J = reconnectGraph G k c active`
when `active` satisfies `IsPrunedColor` in color `i` (Lemma 5.9, property 1). -/
theorem reconnectGraph_color_isSpanningTree {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hpruned : IsPrunedColor G k c active i) :
    IsSpanningTree (reconnectGraph G k c active)
      (colorEdgeSet (reconnectGraph G k c active) (reconnectColor G k c active) i) := by
  let J := reconnectGraph G k c active
  let cJ := reconnectColor G k c active
  let kept := keptEdgeIndices G k c active
  have hkept_len : kept.length = (keptEdgeIndices G k c active).length := rfl
  have hJ_valid : J.IsValid := reconnectGraph_isValid hG k c active
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · -- Acyclicity: every reconnection edge `(v, G.n)` has an endpoint `v < G.n` of degree 1 in `F'_i`,
    -- so no cycle can use a reconnection edge; the remaining kept edges embed into `F_i` of `H`.
    have hkept_forest : J.IsForest
        ((colorEdgeSet J cJ i : Set ℕ) ∩ {idx | idx < kept.length}) := by
      refine Multigraph.isForest_of_edgeMap
        (σ := fun idx => kept[idx]?.getD (graphH G k c).m) ?_ ?_ ?_
        (graphH_color_isForest hG hc hi1 hik)
      · rintro a ⟨_, ha⟩ b ⟨_, hb⟩ heq
        simp only [Set.mem_ofPred_eq] at ha hb
        simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
          Option.getD_some] at heq
        exact (List.Nodup.getElem_inj_iff (keptEdgeIndices_nodup G k c active)).mp heq
      · rintro idx ⟨hidx_col, hidx_lt⟩
        simp only [Set.mem_ofPred_eq] at hidx_lt
        have hc_eq : cJ idx = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hidx_col)).2
        rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        rw [Finset.mem_coe, colorEdgeSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨keptEdgeIndices_lt_m (List.getElem_mem hidx_lt), ?_⟩
        have h1 : reconnectColor G k c active idx = i := hc_eq
        rwa [reconnectColor_lt hidx_lt] at h1
      · rintro idx ⟨_, hidx_lt⟩ u v hj
        simp only [Set.mem_ofPred_eq] at hidx_lt
        rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        exact (reconnectGraph_joins_lt hidx_lt).mp hj
    intro u steps hcyc
    have hall_kept : ∀ idx ∈ steps.map Prod.fst, idx < kept.length := by
      intro idx hidx_mem
      by_contra hge
      have hidx_col : idx ∈ (colorEdgeSet J cJ i : Set ℕ) := hcyc.1.fst_mem idx hidx_mem
      have hmf := Finset.mem_filter.mp (Finset.mem_coe.mp hidx_col)
      have hidx_ltm : idx < J.m := Finset.mem_range.mp hmf.1
      have hidx_c : reconnectColor G k c active idx = i := hmf.2
      obtain ⟨v, hv, hiso, _, _, hedg⟩ := reconnectGraph_newEdge_props (by omega) hidx_ltm
      rw [hidx_c] at hiso
      -- `v` meets at most one edge of `colorEdgeSet J cJ i` (namely `idx`)
      have hatmost : ∀ e₁ ∈ (colorEdgeSet J cJ i : Set ℕ), ∀ e₂ ∈ (colorEdgeSet J cJ i : Set ℕ),
          J.IsMeeting {v} e₁ → J.IsMeeting {v} e₂ → e₁ = e₂ := by
        have huniq : ∀ e ∈ (colorEdgeSet J cJ i : Set ℕ), J.IsMeeting {v} e → e = idx := by
          intro e he hmeet
          have hme := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          have he_ltm : e < J.m := Finset.mem_range.mp hme.1
          have he_c : reconnectColor G k c active e = i := hme.2
          by_cases hlt_k : e < kept.length
          · exfalso
            have hmem_act : kept[e]'hlt_k ∈ active :=
              (mem_keptEdgeIndices hsub).mp (List.getElem_mem hlt_k)
            have hcol_k : colorH G k c (kept[e]'hlt_k) = i := by
              rw [← reconnectColor_lt hlt_k]; exact he_c
            have hmeet_H : (graphH G k c).IsMeeting {v} (kept[e]'hlt_k) := by
              rw [Multigraph.isMeeting_iff] at hmeet ⊢
              rcases hmeet with ⟨p, hp, hv_p⟩
              rw [show J.edges[e]? = (graphH G k c).edges[kept[e]'hlt_k]? from
                reconnectGraph_edges_lt hlt_k] at hp
              exact ⟨p, hp, hv_p⟩
            exact hiso _ hmem_act hcol_k hmeet_H
          · obtain ⟨v', hv', _, _, _, hedg'⟩ := reconnectGraph_newEdge_props (by omega) he_ltm
            have hvv' : v' = v := by
              rw [Multigraph.isMeeting_iff] at hmeet
              rcases hmeet with ⟨p, hp, hor⟩
              rw [show J.edges[e]? = some (v', G.n) from hedg', Option.some.injEq] at hp
              subst hp
              simp only [Finset.mem_singleton] at hor
              rcases hor with rfl | hbad
              · rfl
              · omega
            rw [hvv'] at hedg'
            have hlen_r1 : idx - kept.length < (reconnectedEdges G k c active).length := by
              have := hidx_ltm; rw [show J.m = _ from reconnectGraph_m_eq G k c active] at this; omega
            have hlen_r2 : e - kept.length < (reconnectedEdges G k c active).length := by
              have := he_ltm; rw [show J.m = _ from reconnectGraph_m_eq G k c active] at this; omega
            have hget₁ : (reconnectedEdges G k c active)[idx - kept.length]'hlen_r1 = ((v, G.n), i) := by
              have h1 := reconnectGraph_edges_ge (G := G) (k := k) (c := c) (active := active) (idx := idx) (by omega)
              rw [hedg, ← hkept_len, List.getElem?_eq_getElem hlen_r1, Option.map_some,
                Option.some.injEq] at h1
              have h2 := reconnectColor_ge (G := G) (k := k) (c := c) (active := active) (idx := idx) (by omega)
              rw [hidx_c, ← hkept_len, List.getElem?_eq_getElem hlen_r1, Option.map_some,
                Option.getD_some] at h2
              exact Prod.ext h1.symm h2.symm
            have hget₂ : (reconnectedEdges G k c active)[e - kept.length]'hlen_r2 = ((v, G.n), i) := by
              have h1 := reconnectGraph_edges_ge (G := G) (k := k) (c := c) (active := active) (idx := e) (by omega)
              rw [hedg', ← hkept_len, List.getElem?_eq_getElem hlen_r2, Option.map_some,
                Option.some.injEq] at h1
              have h2 := reconnectColor_ge (G := G) (k := k) (c := c) (active := active) (idx := e) (by omega)
              rw [he_c, ← hkept_len, List.getElem?_eq_getElem hlen_r2, Option.map_some,
                Option.getD_some] at h2
              exact Prod.ext h1.symm h2.symm
            have hsub_eq : e - kept.length = idx - kept.length :=
              (List.Nodup.getElem_inj_iff (reconnectedEdges_nodup G k c active)).mp
                (hget₂.trans hget₁.symm)
            omega
        intro e₁ he₁ e₂ he₂ hm₁ hm₂
        exact (huniq e₁ he₁ hm₁).trans (huniq e₂ he₂ hm₂).symm
      have hv_not : v ∉ steps.map Prod.snd :=
        Multigraph.not_mem_cycle_of_at_most_one_meeting hatmost hcyc
      -- Yet `idx` appears on `steps` and meets `v`, so `v ∈ steps.map Prod.snd`!
      obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hidx_mem
      simp only [List.length_map] at hpos
      simp only [List.getElem_map] at hget
      have hjoin_pos := hcyc.1.joins_at hpos
      rw [hget] at hjoin_pos
      have hmeet_idx : J.IsMeeting {v} idx :=
        (Multigraph.isMeeting_of_joins (Or.inl hedg)).mpr (Or.inl (Finset.mem_singleton_self v))
      have hor := (Multigraph.isMeeting_of_joins hjoin_pos).mp hmeet_idx
      simp only [Finset.mem_singleton] at hor
      rcases hor with h1 | h2
      · by_cases hp0 : pos = 0
        · subst hp0
          exact hv_not (h1 ▸ hcyc.start_mem_snd)
        · have hprev := Multigraph.vertAt_succ_eq_snd u steps (i := pos - 1) (by omega)
          have hadd : pos - 1 + 1 = pos := by omega
          rw [hadd, h1] at hprev
          exact hv_not (hprev ▸ List.mem_map.mpr ⟨steps[pos - 1], List.getElem_mem (by omega), rfl⟩)
      · have hnext := Multigraph.vertAt_succ_eq_snd u steps hpos
        rw [h2] at hnext
        exact hv_not (hnext ▸ List.mem_map.mpr ⟨steps[pos], List.getElem_mem hpos, rfl⟩)
    -- All edges of `steps` are `< kept.length`, contradicting `hkept_forest`
    have hw_kept : J.IsWalk ((colorEdgeSet J cJ i : Set ℕ) ∩ {idx | idx < kept.length}) u steps u := by
      have aux : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
          J.IsWalk (colorEdgeSet J cJ i : Set ℕ) a st b →
          (∀ e ∈ st.map Prod.fst, e < kept.length) →
          J.IsWalk ((colorEdgeSet J cJ i : Set ℕ) ∩ {idx | idx < kept.length}) a st b := by
        intro a b st hw hall
        induction hw with
        | nil a => exact .nil a
        | cons he hj _ ih =>
          exact .cons ⟨he, hall _ List.mem_cons_self⟩ hj
            (ih fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
      exact aux hcyc.1 hall_kept
    exact hkept_forest u steps ⟨hw_kept, hcyc.2⟩
  · -- Connectivity: every `v < G.n + 1` is reachable from `G.n` in `colorEdgeSet J cJ i`
    have hreach_r : ∀ v < G.n + 1, J.ReachableIn (colorEdgeSet J cJ i : Set ℕ) G.n v := by
      intro v hv
      by_cases hvr : v = G.n
      · subst hvr; exact .refl G.n
      · have hvG : v < G.n := by omega
        by_cases hpar : parentEdgeH G k c i v ∈ active
        · obtain ⟨steps, hw⟩ := reachable_root_of_parentEdge_mem hG hc hi1 hik hpruned hvG hpar
          -- Lift walk `hw` in `active.filter (cH · = i)` to kept edges in `J`
          have hlift : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
              (graphH G k c).IsWalk ((active.filter fun j => colorH G k c j = i : Finset ℕ) : Set ℕ)
                a st b →
              J.ReachableIn (colorEdgeSet J cJ i : Set ℕ) a b := by
            intro a b st hwalk
            induction hwalk with
            | nil a => exact .refl a
            | @cons a b d e rest he hj _ ih =>
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨he_act, he_col⟩
              have he_kept : e ∈ kept := (mem_keptEdgeIndices hsub).mpr he_act
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he_kept
              have hkept_len : kept.length = (keptEdgeIndices G k c active).length := rfl
              have hidx_ltm : idx < J.m := by
                rw [show J.m = _ from reconnectGraph_m_eq G k c active]; omega
              have hidx_col : cJ idx = i := by
                change reconnectColor G k c active idx = i
                rw [reconnectColor_lt hidx, hget]; exact he_col
              have hidx_mem : idx ∈ (colorEdgeSet J cJ i : Set ℕ) :=
                Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_ltm, hidx_col⟩)
              have hidx_join : J.Joins idx a b :=
                (reconnectGraph_joins_lt hidx).mpr (hget.symm ▸ hj)
              exact (Multigraph.ReachableIn.single hidx_mem hidx_join).trans ih
          exact hlift hw
        · have hiso : IsIsolatedInColor G k c active i v :=
            (isIsolatedInColor_iff hG hc hsub hi1 hik hpruned hvG).mpr hpar
          have hmem_r : ((v, G.n), i) ∈ reconnectedEdges G k c active :=
            mem_reconnectedEdges.mpr ⟨hi1, hik, v, hvG, hiso, rfl⟩
          obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hmem_r
          have hkept_len : kept.length = (keptEdgeIndices G k c active).length := rfl
          let idx := kept.length + pos
          have hidx_ltm : idx < J.m := by
            rw [show J.m = _ from reconnectGraph_m_eq G k c active]; omega
          have hsub_eq : idx - (keptEdgeIndices G k c active).length = pos := by omega
          have hidx_col : cJ idx = i := by
            change reconnectColor G k c active idx = i
            rw [reconnectColor_ge (by omega), hsub_eq, List.getElem?_eq_getElem hpos, hget]; simp
          have hidx_edg : J.edges[idx]? = some (v, G.n) := by
            change (reconnectGraph G k c active).edges[idx]? = some (v, G.n)
            rw [reconnectGraph_edges_ge (by omega), hsub_eq, List.getElem?_eq_getElem hpos, hget]
            simp
          have hidx_mem : idx ∈ (colorEdgeSet J cJ i : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_ltm, hidx_col⟩)
          exact Multigraph.ReachableIn.single hidx_mem (Or.inr hidx_edg)
    intro u hu v hv
    exact (hreach_r u hu).symm.trans (hreach_r v hv)

/-- `reconnectColor` is a partial coloring of `reconnectGraph` with `k` colors. -/
theorem reconnectColor_isPartialColoring {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m)
    (hpruned : ∀ i ∈ Finset.Icc 1 k, IsPrunedColor G k c active i) :
    (reconnectGraph G k c active).IsPartialColoring k (reconnectColor G k c active) := by
  have hcH := colorH_isPartialColoring hG hc
  constructor
  · intro idx hidx
    by_cases hlt : idx < (keptEdgeIndices G k c active).length
    · rw [reconnectColor_lt hlt]
      exact hcH.1 _ (keptEdgeIndices_lt_m (List.getElem_mem hlt))
    · obtain ⟨_, _, _, _, hik, _⟩ := reconnectGraph_newEdge_props (by omega) hidx
      exact hik
  · intro i hi1 hik
    have hset : {j | reconnectColor G k c active j = i} =
        (colorEdgeSet (reconnectGraph G k c active) (reconnectColor G k c active) i : Set ℕ) := by
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, colorEdgeSet, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro h
        refine ⟨?_, h⟩
        by_contra hge
        have hz := reconnectColor_eq_zero_of_ge_m (G := G) (k := k) (c := c) (active := active)
          (idx := j) (by omega)
        omega
      · exact fun h => h.2
    rw [hset]
    exact (reconnectGraph_color_isSpanningTree hG hc hsub hi1 hik
      (hpruned i (Finset.mem_Icc.mpr ⟨hi1, hik⟩))).2.1

/-- `J` has `k · G.n + G.uncolored c` edges (used in Theorem 5's proof). -/
theorem reconnectGraph_m {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m)
    (huncol : ∀ j < (graphH G k c).m, colorH G k c j = 0 → j ∈ active)
    (hpruned : ∀ i ∈ Finset.Icc 1 k, IsPrunedColor G k c active i) :
    (reconnectGraph G k c active).m = k * G.n + G.uncolored c := by
  let J := reconnectGraph G k c active
  let cJ := reconnectColor G k c active
  have hcJ := reconnectColor_isPartialColoring hG hc hsub hpruned
  have hpart : Finset.range J.m =
      (Finset.Icc 1 k).biUnion (fun i => colorEdgeSet J cJ i) ∪
        ((Finset.range J.m).filter fun j => cJ j = 0) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      colorEdgeSet, Finset.mem_filter]
    constructor
    · intro hj
      by_cases hz : cJ j = 0
      · exact Or.inr ⟨hj, hz⟩
      · exact Or.inl ⟨cJ j, ⟨by omega, hcJ.1 j hj⟩, hj, rfl⟩
    · rintro (⟨i, _, hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj_u : Disjoint ((Finset.Icc 1 k).biUnion (fun i => colorEdgeSet J cJ i))
      ((Finset.range J.m).filter fun j => cJ j = 0) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases Finset.mem_biUnion.mp hj₁ with ⟨i, hi, hji⟩
    have h1 := (Finset.mem_Icc.mp hi).1
    have h2 := (Finset.mem_filter.mp hji).2
    have h3 := (Finset.mem_filter.mp hj₂).2
    omega
  have hdisj_c : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
      (fun i => colorEdgeSet J cJ i) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_range, Finset.card_union_of_disjoint hdisj_u,
    Finset.card_biUnion hdisj_c] at hcard
  have hsum : ∑ i ∈ Finset.Icc 1 k, (colorEdgeSet J cJ i).card = k * G.n := by
    have hcongr : ∑ i ∈ Finset.Icc 1 k, (colorEdgeSet J cJ i).card =
        ∑ _i ∈ Finset.Icc 1 k, G.n := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      have hT := reconnectGraph_color_isSpanningTree hG hc hsub hi1 hik (hpruned i hi)
      have hc' := spanningTree_card (reconnectGraph_isValid hG k c active) hT (by simp [reconnectGraph])
      change (colorEdgeSet J cJ i).card + 1 = G.n + 1 at hc'
      omega
    rw [hcongr, Finset.sum_const, Nat.card_Icc]
    simp
  have hu : ((Finset.range J.m).filter fun j => cJ j = 0).card = G.uncolored c := by
    rw [← graphH_uncolored G k c]
    unfold Multigraph.uncolored
    let kept := keptEdgeIndices G k c active
    have hkept_len : kept.length = (keptEdgeIndices G k c active).length := rfl
    refine Finset.card_bij (fun idx _ => kept[idx]?.getD 0) ?_ ?_ ?_
    · intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hidx_m, hidx_c⟩
      have hidx_ltm : idx < J.m := Finset.mem_range.mp hidx_m
      have hidx_k : idx < kept.length := by
        by_contra hge
        obtain ⟨_, _, _, hi1, _, _⟩ := reconnectGraph_newEdge_props (by omega) hidx_ltm
        have : reconnectColor G k c active idx = 0 := hidx_c
        omega
      rw [List.getElem?_eq_getElem hidx_k, Option.getD_some]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (keptEdgeIndices_lt_m (List.getElem_mem hidx_k)), ?_⟩
      have : reconnectColor G k c active idx = 0 := hidx_c
      rwa [reconnectColor_lt hidx_k] at this
    · intro a ha b hb heq
      have ha_k : a < kept.length := by
        rcases Finset.mem_filter.mp ha with ⟨hm, hc0⟩
        by_contra hge
        obtain ⟨_, _, _, hi1, _, _⟩ := reconnectGraph_newEdge_props (by omega) (Finset.mem_range.mp hm)
        have : reconnectColor G k c active a = 0 := hc0; omega
      have hb_k : b < kept.length := by
        rcases Finset.mem_filter.mp hb with ⟨hm, hc0⟩
        by_contra hge
        obtain ⟨_, _, _, hi1, _, _⟩ := reconnectGraph_newEdge_props (by omega) (Finset.mem_range.mp hm)
        have : reconnectColor G k c active b = 0 := hc0; omega
      simp only [List.getElem?_eq_getElem ha_k, List.getElem?_eq_getElem hb_k, Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff (keptEdgeIndices_nodup G k c active)).mp heq
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_m, hj_c⟩
      have hj_act : j ∈ active := huncol j (Finset.mem_range.mp hj_m) hj_c
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_keptEdgeIndices hsub).mpr hj_act)
      have hidx_ltm : idx < J.m := by
        rw [show J.m = _ from reconnectGraph_m_eq G k c active]; omega
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_ltm, ?_⟩, ?_⟩
      · change reconnectColor G k c active idx = 0
        rw [reconnectColor_lt hidx, hget]; exact hj_c
      · rw [List.getElem?_eq_getElem hidx, Option.getD_some, hget]
  rw [hcard, hsum, hu]

/-- If `T ⊆ Finset.range G.n` contains no vertex isolated in color `i` in `active`, then
`cut_{F'_i}(T) = cut_{F_i^0}(T)` (Lemma 5.9 proof). -/
lemma reconnectGraph_cut_eq {G : Multigraph} {k : ℕ} {c : ℕ → ℕ} {active : Finset ℕ}
    (hsub : active ⊆ Finset.range (graphH G k c).m) {i : ℕ} {T : Finset ℕ}
    (hT_sub : T ⊆ Finset.range G.n)
    (hT_noiso : ∀ v ∈ T, ¬ IsIsolatedInColor G k c active i v) :
    cut (reconnectGraph G k c active)
      (colorEdgeSet (reconnectGraph G k c active) (reconnectColor G k c active) i) T =
    cut (graphH G k c) (active.filter fun j => colorH G k c j = i) T := by
  let J := reconnectGraph G k c active
  let cJ := reconnectColor G k c active
  let kept := keptEdgeIndices G k c active
  have hkept_len : kept.length = (keptEdgeIndices G k c active).length := rfl
  unfold cut
  refine Finset.card_bij (fun idx _ => kept[idx]?.getD 0) ?_ ?_ ?_
  · intro idx hidx
    rcases Finset.mem_filter.mp hidx with ⟨hidx_col, hcr⟩
    rcases Finset.mem_filter.mp hidx_col with ⟨hidx_m, hidx_c⟩
    have hidx_ltm : idx < J.m := Finset.mem_range.mp hidx_m
    have hidx_k : idx < kept.length := by
      by_contra hge
      obtain ⟨v, hv, hiso, _, _, hedg⟩ := reconnectGraph_newEdge_props (by omega) hidx_ltm
      have hc_eq : reconnectColor G k c active idx = i := hidx_c
      rw [hc_eq] at hiso
      have hor := (joins_isCutEdge_iff (Or.inl hedg) T).mp hcr
      rcases hor with ⟨hvT, _⟩ | ⟨_, hrT⟩
      · exact hT_noiso v hvT hiso
      · have := Finset.mem_range.mp (hT_sub hrT); omega
    rw [List.getElem?_eq_getElem hidx_k, Option.getD_some]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_keptEdgeIndices hsub).mp (List.getElem_mem hidx_k), ?_⟩, ?_⟩
    · have hc_eq : reconnectColor G k c active idx = i := hidx_c
      rwa [reconnectColor_lt hidx_k] at hc_eq
    · rw [isCutEdge_iff] at hcr ⊢
      rcases hcr with ⟨a, b, hab, hor⟩
      rw [show J.edges[idx]? = (graphH G k c).edges[kept[idx]'hidx_k]? from
        reconnectGraph_edges_lt hidx_k] at hab
      exact ⟨a, b, hab, hor⟩
  · intro a ha b hb heq
    have hlt_k : ∀ idx ∈ (colorEdgeSet J cJ i).filter (IsCutEdge J T), idx < kept.length := by
      intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hcol, hcr⟩
      rcases Finset.mem_filter.mp hcol with ⟨hm, hc⟩
      by_contra hge
      obtain ⟨v, hv, hiso, _, _, hedg⟩ :=
        reconnectGraph_newEdge_props (by omega) (Finset.mem_range.mp hm)
      have hc_eq : reconnectColor G k c active idx = i := hc
      rw [hc_eq] at hiso
      rcases (joins_isCutEdge_iff (Or.inl hedg) T).mp hcr with ⟨hvT, _⟩ | ⟨_, hrT⟩
      · exact hT_noiso v hvT hiso
      · have := Finset.mem_range.mp (hT_sub hrT); omega
    have ha_k := hlt_k a ha
    have hb_k := hlt_k b hb
    simp only [List.getElem?_eq_getElem ha_k, List.getElem?_eq_getElem hb_k, Option.getD_some] at heq
    exact (List.Nodup.getElem_inj_iff (keptEdgeIndices_nodup G k c active)).mp heq
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_f, hcr⟩
    rcases Finset.mem_filter.mp hj_f with ⟨hj_act, hj_col⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_keptEdgeIndices hsub).mpr hj_act)
    have hidx_ltm : idx < J.m := by
      rw [show J.m = _ from reconnectGraph_m_eq G k c active]; omega
    refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_ltm, ?_⟩, ?_⟩, ?_⟩
    · rw [reconnectColor_lt hidx, hget]; exact hj_col
    · rw [isCutEdge_iff] at hcr ⊢
      rcases hcr with ⟨a, b, hab, hor⟩
      refine ⟨a, b, ?_, hor⟩
      rw [reconnectGraph_edges_lt hidx, hget]; exact hab
    · rw [List.getElem?_eq_getElem hidx, Option.getD_some, hget]

/-! ### Dense-set survival invariant, Lemma 5.9, and Lemma 5.11 -/

/-- Throughout the `AdjustWeights` loop, every dense set `S ⊆ V` of `G` satisfies
`cut_{H_0}(S) / k < w(S)` (Lemma 5.9 proof, Section 5.3). -/
lemma dense_cut_invariant {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {w₀ : ℕ → ℚ}
    (hw₀ : ∀ v < G.n, w₀ v = initWeight (graphH G k c) k t v)
    {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c ⟨Finset.range (graphH G k c).m, w₀⟩ steps s)
    {S : Finset ℕ} (hS : S ⊆ Finset.range G.n) (hdense : G.IsDense k t S) :
    (cut (graphH G k c) s.active S : ℚ) / k < weightSum s.w S := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  induction hsteps with
  | refl =>
    have hdH : (graphH G k c).IsDense k t S := (graphH_isDense_iff G k t c hS).mpr hdense
    have h1 := (isDense_iff_cutAll_div_lt_weightSum (graphH_isValid hG k c) hk t S).mp hdH
    have hweq : weightSum w₀ S = weightSum (initWeight (graphH G k c) k t) S := by
      unfold weightSum
      exact Finset.sum_congr rfl fun v hv => hw₀ v (Finset.mem_range.mp (hS hv))
    simpa [cutAll, hweq] using h1
  | @step m s₁ s₂ _ hstep ih =>
    rcases hstep with ⟨v, hv, i, hi, hwv, hpar, _, hact', hw'⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hvy : v ≠ parentH G k c i v := (parentH_ne hG hc hi1 hik hv).symm
    have hδ_pos : 0 < min (1 / (k : ℚ)) (- s₁.w v) :=
      lt_min (div_pos zero_lt_one hkpos) (by linarith)
    have hδ_le : min (1 / (k : ℚ)) (- s₁.w v) ≤ 1 / (k : ℚ) := min_le_left _ _
    have hj := parentEdgeH_joins hG hc hi1 hik hv
    have hcr_iff := joins_isCutEdge_iff hj S
    rw [hw', weightSum_updateWeight hvy _ S, hact']
    by_cases hvS : v ∈ S <;> by_cases hyS : parentH G k c i v ∈ S
    · -- Both in `S`: weight unchanged, cut cannot rise
      have hcut_le : cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S ≤
          cut (graphH G k c) s₁.active S :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have hcut_q : (cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S : ℚ) / k ≤
          (cut (graphH G k c) s₁.active S : ℚ) / k :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcut_le) (le_of_lt hkpos)
      simp only [hvS, hyS, ↓reduceIte]
      linarith
    · -- `v ∈ S, y ∉ S`: weight increases, cut cannot rise
      have hcut_le : cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S ≤
          cut (graphH G k c) s₁.active S :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have hcut_q : (cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S : ℚ) / k ≤
          (cut (graphH G k c) s₁.active S : ℚ) / k :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcut_le) (le_of_lt hkpos)
      simp only [hvS, hyS, ↓reduceIte]
      linarith
    · -- `v ∉ S, y ∈ S`: weight drops by `δ ≤ 1 / k`, edge crosses `S` so cut drops by 1
      have hcr : IsCutEdge (graphH G k c) S (parentEdgeH G k c i v) :=
        hcr_iff.mpr (Or.inl ⟨hyS, hvS⟩)
      have he_in : parentEdgeH G k c i v ∈ s₁.active.filter (IsCutEdge (graphH G k c) S) :=
        Finset.mem_filter.mpr ⟨hpar.2, hcr⟩
      have hpos : 1 ≤ cut (graphH G k c) s₁.active S := Finset.Nonempty.card_pos ⟨_, he_in⟩
      have hcut' : cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S =
          cut (graphH G k c) s₁.active S - 1 := by
        unfold cut
        rw [Finset.filter_erase, Finset.card_erase_of_mem he_in]
      rw [hcut', Nat.cast_sub hpos, Nat.cast_one, sub_div]
      simp only [hvS, hyS, ↓reduceIte]
      linarith
    · -- Neither in `S`: weight unchanged, cut cannot rise
      have hcut_le : cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S ≤
          cut (graphH G k c) s₁.active S :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have hcut_q : (cut (graphH G k c) (s₁.active.erase (parentEdgeH G k c i v)) S : ℚ) / k ≤
          (cut (graphH G k c) s₁.active S : ℚ) / k :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcut_le) (le_of_lt hkpos)
      simp only [hvS, hyS, ↓reduceIte]
      linarith

/-- **Lemma 5.9** (Section 5.3): at any terminal state `s` reached from initial weights `w₀`
agreeing with Definition 5.1 on `V`:
1. each color `i ∈ {1, …, k}` forms a spanning tree `F'_i` in `J = reconnectGraph G k c s.active`
   (rooted at `r = G.n`), with `J.IsValid`, `J.IsPartialColoring k cJ`, and `J.m = k n + u`;
2. all weights `w' = s.w` are nonnegative and their sum equals `∑_{v ≤ n} w₀(v)`;
3. every dense set `S ⊆ V` of `G` contains a subset `T ⊆ S` with `cut_{F'_i}(T) < w'(T)` for
   some color `i ∈ {1, …, k}`. -/
theorem lemma_5_9 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) {w₀ : ℕ → ℚ}
    (hw₀ : ∀ v < G.n, w₀ v = initWeight (graphH G k c) k t v)
    {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c ⟨Finset.range (graphH G k c).m, w₀⟩ steps s)
    (hterm : IsTerminal G s) :
    let J := reconnectGraph G k c s.active
    let cJ := reconnectColor G k c s.active
    (J.IsValid ∧ J.IsPartialColoring k cJ ∧ J.m = k * G.n + G.uncolored c ∧
      ∀ i ∈ Finset.Icc 1 k, IsSpanningTree J (colorEdgeSet J cJ i)) ∧
    ((∀ v < G.n + 1, 0 ≤ s.w v) ∧
      weightSum s.w (Finset.range (G.n + 1)) = weightSum w₀ (Finset.range (G.n + 1))) ∧
    (∀ S ⊆ Finset.range G.n, G.IsDense k t S →
      ∃ T ⊆ S, ∃ i ∈ Finset.Icc 1 k, (cut J (colorEdgeSet J cJ i) T : ℚ) < weightSum s.w T) := by
  have ⟨_, hinv, hiso_zero⟩ := lemma_5_8 hG hk hc t hw₀ hsteps
  dsimp only
  refine ⟨⟨reconnectGraph_isValid hG k c s.active,
    reconnectColor_isPartialColoring hG hc hinv.1 hinv.2.2.1,
    reconnectGraph_m hG hc hinv.1 hinv.2.1 hinv.2.2.1,
    fun i hi => reconnectGraph_color_isSpanningTree hG hc hinv.1
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (hinv.2.2.1 i hi)⟩,
    ⟨hterm, hinv.2.2.2.2.2.2⟩, ?_⟩
  intro S hS hdense
  have hcut_lt := dense_cut_invariant hG hk hc t hw₀ hsteps hS hdense
  obtain ⟨i, hi, hci⟩ := exists_color_cut_lt_weightSum (graphH G k c) (colorH G k c) hk s.active S
    s.w hcut_lt
  classical
  let T : Finset ℕ := S.filter fun v => ¬ IsIsolatedInColor G k c s.active i v
  have hT_sub_S : T ⊆ S := Finset.filter_subset _ _
  have hT_sub_V : T ⊆ Finset.range G.n := hT_sub_S.trans hS
  have hT_noiso : ∀ v ∈ T, ¬ IsIsolatedInColor G k c s.active i v := fun v hv =>
    (Finset.mem_filter.mp hv).2
  -- Removing vertices isolated in color `i` leaves `w'(S)` unchanged (they weigh `0`)
  have hw_eq : weightSum s.w T = weightSum s.w S := by
    unfold weightSum
    refine Finset.sum_subset hT_sub_S fun v hvS hvT => ?_
    have hv_lt : v < G.n := Finset.mem_range.mp (hS hvS)
    have hiso : IsIsolatedInColor G k c s.active i v := by
      by_contra hnot
      exact hvT (Finset.mem_filter.mpr ⟨hvS, hnot⟩)
    exact hiso_zero hterm v hv_lt i hi hiso
  -- Removing vertices isolated in color `i` leaves `cut_{F_i^0}(S)` unchanged
  have hcut0_eq : cut (graphH G k c) (s.active.filter fun j => colorH G k c j = i) T =
      cut (graphH G k c) (s.active.filter fun j => colorH G k c j = i) S := by
    unfold cut
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hj_act, hj_col⟩, hcr⟩
      refine ⟨⟨hj_act, hj_col⟩, ?_⟩
      obtain ⟨a, b, hab, hor⟩ := isCutEdge_iff.mp hcr
      have hnot_iso : ∀ x, (a = x ∨ b = x) → ¬ IsIsolatedInColor G k c s.active i x := by
        intro x hx hiso
        exact hiso j hj_act hj_col (Multigraph.isMeeting_iff.mpr ⟨(a, b), hab, by simpa using hx⟩)
      refine isCutEdge_iff.mpr ⟨a, b, hab, ?_⟩
      rcases hor with ⟨haT, hbT⟩ | ⟨haT, hbT⟩
      · exact Or.inl ⟨hT_sub_S haT, fun hbS => hbT (Finset.mem_filter.mpr ⟨hbS, hnot_iso b (Or.inr rfl)⟩)⟩
      · exact Or.inr ⟨fun haS => haT (Finset.mem_filter.mpr ⟨haS, hnot_iso a (Or.inl rfl)⟩), hT_sub_S hbT⟩
    · rintro ⟨⟨hj_act, hj_col⟩, hcr⟩
      refine ⟨⟨hj_act, hj_col⟩, ?_⟩
      obtain ⟨a, b, hab, hor⟩ := isCutEdge_iff.mp hcr
      have hnot_iso : ∀ x, (a = x ∨ b = x) → ¬ IsIsolatedInColor G k c s.active i x := by
        intro x hx hiso
        exact hiso j hj_act hj_col (Multigraph.isMeeting_iff.mpr ⟨(a, b), hab, by simpa using hx⟩)
      refine isCutEdge_iff.mpr ⟨a, b, hab, ?_⟩
      rcases hor with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨haS, hnot_iso a (Or.inl rfl)⟩, fun hbT => hbS (hT_sub_S hbT)⟩
      · exact Or.inr ⟨fun haT => haS (hT_sub_S haT), Finset.mem_filter.mpr ⟨hbS, hnot_iso b (Or.inr rfl)⟩⟩
  have hcutJ_eq := reconnectGraph_cut_eq hinv.1 hT_sub_V hT_noiso
  refine ⟨T, hT_sub_S, i, hi, ?_⟩
  rw [hcutJ_eq, hcut0_eq, hw_eq]
  exact hci

/-- Existence of a terminal state for `AdjustWeights` starting from `adjustInitState`
(unconditional combination of Lemmas 5.8 and 5.10). -/
theorem exists_terminal_adjustInit {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ) :
    ∃ steps ≤ k * G.n, ∃ s,
      AdjustSteps G k c (adjustInitState G k c t) steps s ∧ IsTerminal G s :=
  exists_terminal_adjustSteps hG hk hc t
    (fun _ hv => adjustInitState_weight_nonroot G k c t hv)
    (fun _ _ hsteps => (lemma_5_10 hG hk hc t hsteps).1)

/-- **Lemma 5.11** (Section 5.3): given `H` and the weights from Definition 5.1, every
terminal execution of `AdjustWeights` (starting from `adjustInitState`) returns a graph
`J = reconnectGraph G k c s.active` on `V ∪ {r}` with coloring `cJ` and weights `w' = s.w`
satisfying:
1. each color `i ∈ {1, …, k}` forms a spanning tree `F'_i` on `V ∪ {r}` (rooted at `r = G.n`);
2. every weight is nonnegative and `∑_{v ∈ V ∪ {r}} w'(v) = 2(n/t + u/k)`;
3. every dense set `S ⊆ V` of `G` contains a subset `T ⊆ S` with `cut_{F'_i}(T) < w'(T)` for
   some color `i ∈ {1, …, k}`. -/
theorem lemma_5_11 {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) (t : ℕ)
    {steps : ℕ} {s : AdjustState}
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) :
    let J := reconnectGraph G k c s.active
    let cJ := reconnectColor G k c s.active
    (J.IsValid ∧ J.IsPartialColoring k cJ ∧ J.m = k * G.n + G.uncolored c ∧
      ∀ i ∈ Finset.Icc 1 k, IsSpanningTree J (colorEdgeSet J cJ i)) ∧
    ((∀ v < G.n + 1, 0 ≤ s.w v) ∧
      weightSum s.w (Finset.range (G.n + 1)) = 2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k)) ∧
    (∀ S ⊆ Finset.range G.n, G.IsDense k t S →
      ∃ T ⊆ S, ∃ i ∈ Finset.Icc 1 k, (cut J (colorEdgeSet J cJ i) T : ℚ) < weightSum s.w T) := by
  have h59 := lemma_5_9 hG hk hc t
    (fun _ hv => adjustInitState_weight_nonroot G k c t hv) hsteps hterm
  have hsum := (lemma_5_10 hG hk hc t hsteps).2
  exact ⟨h59.1, ⟨h59.2.1.1, hsum⟩, h59.2.2⟩

end Arboricity.Choose
