module

public import Arboricity.Choose.ProgReduceBridgeH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge from `progReconnectedGraph` and `AdjustSteps` to `ChooseInput` and `IsReduceAnswer`

This file proves the second half of the bridge to Sections 5.1 and 5.3:
* `ProgReconnectedPar`: links the reconnected parent array `par'` to `s.active` and `parentH`.
* `progReconnectedGraph_color_tree_and_cut`: endpoint-preserving bijection between color `i` of
  `progReconnectedGraph` and color `i` of `reconnectGraph`, transferring `IsSpanningTree` and `cut`.
* `progAdjustChooseInput` and `isReduceAnswer_of_progAdjustChooseOutput`: derives
  `G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n)` from `lemma_5_11` and `theorem_6_correct`.
* `adjustSteps_weight_word_bound`: proves `3 * W_out[v] < 2 ^ w` for calling `Choose`.
-/

@[expose] public section

namespace Arboricity.Choose

/-! ### Part 2: Bridging `progReconnectedGraph` and `AdjustSteps` to `ChooseInput` and `IsReduceAnswer` -/

/-- `ProgReconnectedPar G k c s par'` says `par'` has length `k * G.n` and entry `ci * G.n + v`
stores `parentH G k c (ci + 1) v` when `v`'s parent edge in color `ci + 1` survived in `s.active`,
and `G.n` (reconnected to root `r`) otherwise. -/
def ProgReconnectedPar (G : Multigraph) (k : ℕ) (c : ℕ → ℕ) (s : AdjustState) (par' : List ℕ) : Prop :=
  par'.length = k * G.n ∧
  ∀ ci < k, ∀ v < G.n,
    par'.getD (ci * G.n + v) G.n =
      if parentEdgeH G k c (ci + 1) v ∈ s.active then parentH G k c (ci + 1) v else G.n

theorem progReconnectedEdges_length (n k : ℕ) (par' : List ℕ) :
    (progReconnectedEdges n k par').length = k * n := by
  unfold progReconnectedEdges
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.add_mul]

theorem progReconnectedGraph_m (n k : ℕ) (par' : List ℕ) :
    (progReconnectedGraph n k par').m = k * n :=
  progReconnectedEdges_length n k par'

theorem progReconnectedEdges_getElem? {n k ci v : ℕ} (par' : List ℕ)
    (hci : ci < k) (hv : v < n) :
    (progReconnectedEdges n k par')[ci * n + v]? = some (v, par'.getD (ci * n + v) n) := by
  unfold progReconnectedEdges
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen_l : ((List.range k).flatMap fun c' =>
        (List.range n).map fun u => (u, par'.getD (c' * n + u) n)).length = k * n :=
      progReconnectedEdges_length n k par'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hci with hlt | rfl
    · have hlt_l : ci * n + v < k * n := by
        have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
      rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · rw [List.getElem?_append_right (by omega), hlen_l, Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_map,
        List.getElem?_range hv, Option.map_some]

theorem progReconnectedEdges_getElem {n k ci v : ℕ} (par' : List ℕ)
    (hci : ci < k) (hv : v < n) :
    (progReconnectedEdges n k par')[ci * n + v]'(by
      rw [progReconnectedEdges_length]
      have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))) =
      (v, par'.getD (ci * n + v) n) :=
  Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (progReconnectedEdges_getElem? par' hci hv))

theorem progReconnectedGraph_isValid {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) {s : AdjustState} {par' : List ℕ}
    (hpar : ProgReconnectedPar G k c s par') :
    (progReconnectedGraph G.n k par').IsValid := by
  intro e he
  unfold progReconnectedGraph progReconnectedEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨ci, hci, v, hv, rfl⟩ := he
  change v < G.n + 1 ∧ par'.getD (ci * G.n + v) G.n < G.n + 1 ∧ v ≠ par'.getD (ci * G.n + v) G.n
  rw [hpar.2 ci hci v hv]
  split_ifs
  · have hlt := parentH_lt hG hc (i := ci + 1) (by omega) (by omega) hv
    have hne := parentH_ne hG hc (i := ci + 1) (by omega) (by omega) hv
    exact ⟨by omega, hlt, hne.symm⟩
  · exact ⟨by omega, by omega, by omega⟩

theorem mem_progColorEdges_reconnected {n k i j : ℕ} {par' : List ℕ}
    (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    j ∈ progColorEdges (progReconnectedGraph n k par') (progReconnectedColor n) i ↔
      ∃ v < n, j = (i - 1) * n + v := by
  unfold progColorEdges progReconnectedColor
  rw [Finset.mem_filter, Finset.mem_range, progReconnectedGraph_m]
  constructor
  · rintro ⟨hj, hdiv⟩
    refine ⟨j % n, Nat.mod_lt j (by omega), ?_⟩
    have hq : j / n = i - 1 := by omega
    have hdm := Nat.div_add_mod j n
    rw [hq, Nat.mul_comm] at hdm
    omega
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (i - 1) * n + v < (i - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
    · have hq : ((i - 1) * n + v) / n = i - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
      omega

/-- Transfer `IsSpanningTree` and `cut` across an endpoint-preserving edge bijection between two
edge sets of valid multigraphs on the same vertex count. -/
private theorem spanningTree_and_cut_of_edge_bij {G₁ G₂ : Multigraph}
    (hn : G₁.n = G₂.n) {F₁ F₂ : Finset ℕ}
    (hF₁_sub : F₁ ⊆ Finset.range G₁.m)
    (hT₂ : IsSpanningTree G₂ F₂)
    (φ : ℕ → ℕ)
    (hmaps : ∀ j ∈ F₁, φ j ∈ F₂)
    (hinj : Set.InjOn φ F₁)
    (hsurj : ∀ e ∈ F₂, ∃ j ∈ F₁, φ j = e)
    (hjoins : ∀ j ∈ F₁, ∀ a b, G₁.Joins j a b ↔ G₂.Joins (φ j) a b) :
    IsSpanningTree G₁ F₁ ∧ ∀ S, cut G₁ F₁ S = cut G₂ F₂ S := by
  have map_walk₁₂ : ∀ {u v : ℕ} {steps : List (ℕ × ℕ)},
      G₁.IsWalk (F₁ : Set ℕ) u steps v →
      G₂.IsWalk (F₂ : Set ℕ) u (steps.map fun p => (φ p.1, p.2)) v := by
    intro u v steps hw
    induction hw with
    | nil x => exact .nil x
    | cons he hj _ ih =>
      exact .cons (hmaps _ he) ((hjoins _ he _ _).mp hj) ih
  have map_walk₂₁ : ∀ {u v : ℕ} {steps : List (ℕ × ℕ)},
      G₂.IsWalk (F₂ : Set ℕ) u steps v →
      ∃ steps₁, G₁.IsWalk (F₁ : Set ℕ) u steps₁ v := by
    intro u v steps hw
    induction hw with
    | nil x => exact ⟨[], .nil x⟩
    | cons he hj _ ih =>
      obtain ⟨j, hj₁, rfl⟩ := hsurj _ he
      obtain ⟨steps₁, hw₁⟩ := ih
      exact ⟨(j, _) :: steps₁, .cons hj₁ ((hjoins j hj₁ _ _).mpr hj) hw₁⟩
  refine ⟨⟨hF₁_sub, ?_, ?_⟩, ?_⟩
  · -- `G₁.IsForest (F₁ : Set ℕ)`
    intro u steps ⟨hw, hcard, hnd⟩
    apply hT₂.2.1 u (steps.map fun p => (φ p.1, p.2))
    refine ⟨map_walk₁₂ hw, ?_, ?_⟩
    · have hsub : (steps.map Prod.fst).toFinset ⊆ F₁ := by
        intro j hj
        exact hw.fst_mem j (List.mem_toFinset.mp hj)
      have hcard_eq : ((steps.map fun p => (φ p.1, p.2)).map Prod.fst).toFinset.card =
          (steps.map Prod.fst).toFinset.card := by
        rw [List.map_map]
        have hcomp : (Prod.fst ∘ fun p : ℕ × ℕ => (φ p.1, p.2)) = φ ∘ Prod.fst := rfl
        have himg : ((steps.map Prod.fst).map φ).toFinset = (steps.map Prod.fst).toFinset.image φ := by
          ext x; simp
        rw [hcomp, ← List.map_map, himg]
        exact Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hsub))
      omega
    · rw [List.map_map]
      have hcomp : (Prod.snd ∘ fun p : ℕ × ℕ => (φ p.1, p.2)) = Prod.snd := rfl
      rw [hcomp]; exact hnd
  · -- Connectivity of `F₁`
    intro u hu v hv
    rw [hn] at hu hv
    obtain ⟨steps, hw⟩ := hT₂.2.2 u hu v hv
    exact map_walk₂₁ hw
  · -- `cut G₁ F₁ S = cut G₂ F₂ S`
    intro S
    unfold cut
    refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      refine ⟨hmaps j hj.1, ?_⟩
      obtain ⟨u, v, huv, hor⟩ := isCutEdge_iff.mp hj.2
      have h1 : G₁.Joins j u v := Or.inl huv
      exact (joins_isCutEdge_iff ((hjoins j hj.1 u v).mp h1) S).mpr hor
    · intro j₁ hj₁ j₂ hj₂ heq
      exact hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1 heq
    · intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨j, hj₁, rfl⟩ := hsurj e he.1
      refine ⟨j, Finset.mem_filter.mpr ⟨hj₁, ?_⟩, rfl⟩
      obtain ⟨u, v, huv, hor⟩ := isCutEdge_iff.mp he.2
      have h2 : G₂.Joins (φ j) u v := Or.inl huv
      exact (joins_isCutEdge_iff ((hjoins j hj₁ u v).mpr h2) S).mpr hor

/-- Build the endpoint-preserving edge bijection from color `i` of `progReconnectedGraph` to
color `i` of `reconnectGraph`, proving `IsSpanningTree` and `cut` equality. -/
theorem progReconnectedGraph_color_tree_and_cut {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    (hk : 1 ≤ k) {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t steps : ℕ} {s : AdjustState}
    (hn : 1 ≤ G.n)
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) {par' : List ℕ} (hpar : ProgReconnectedPar G k c s par')
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    let J₁ := progReconnectedGraph G.n k par'
    let F₁ := progColorEdges J₁ (progReconnectedColor G.n) i
    let J₂ := reconnectGraph G k c s.active
    let F₂ := colorEdgeSet J₂ (reconnectColor G k c s.active) i
    IsSpanningTree J₁ F₁ ∧ ∀ S, cut J₁ F₁ S = cut J₂ F₂ S := by
  intro J₁ F₁ J₂ F₂
  have h511 := lemma_5_11 hG hk hc t hsteps hterm
  have hT₂ : IsSpanningTree J₂ F₂ := h511.1.2.2.2 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
  have hinv := adjustInv_steps hG hk hc
    (adjustInv_init hG hk hc t (fun _ hv => adjustInitState_weight_nonroot G k c t hv)) hsteps
  have hsub : s.active ⊆ Finset.range (graphH G k c).m := hinv.1
  have hpruned : IsPrunedColor G k c s.active i := hinv.2.2.1 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
  -- For each `v < G.n`, there is a unique edge `e ∈ F₂` corresponding to `v`
  have hex_e : ∀ v < G.n, ∃ e ∈ F₂,
      J₂.Joins e v (if parentEdgeH G k c i v ∈ s.active then parentH G k c i v else G.n) ∧
      ((parentEdgeH G k c i v ∈ s.active ∧
          ∃ hlt : e < (keptEdgeIndices G k c s.active).length,
            (keptEdgeIndices G k c s.active)[e]'hlt = parentEdgeH G k c i v) ∨
       (parentEdgeH G k c i v ∉ s.active ∧ (keptEdgeIndices G k c s.active).length ≤ e ∧
          J₂.edges[e]? = some (v, G.n))) := by
    intro v hv
    by_cases hact : parentEdgeH G k c i v ∈ s.active
    · have hmem : parentEdgeH G k c i v ∈ keptEdgeIndices G k c s.active :=
        (mem_keptEdgeIndices hsub).mpr hact
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨idx, ?_, ?_, Or.inl ⟨hact, hidx, hget⟩⟩
      · simp only [F₂, colorEdgeSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by rw [reconnectGraph_m_eq]; omega, ?_⟩
        rw [reconnectColor_lt hidx, hget, parentEdgeH_color hG hc hi1 hik hv]
      · simp only [hact, ↓reduceIte]
        rw [reconnectGraph_joins_lt hidx, hget]
        exact (parentEdgeH_joins hG hc hi1 hik hv).symm
    · have hiso : IsIsolatedInColor G k c s.active i v :=
        (isIsolatedInColor_iff hG hc hsub hi1 hik hpruned hv).mpr hact
      have hmem : ((v, G.n), i) ∈ reconnectedEdges G k c s.active :=
        mem_reconnectedEdges.mpr ⟨hi1, hik, v, hv, hiso, rfl⟩
      obtain ⟨ridx, hridx, hrget⟩ := List.mem_iff_getElem.mp hmem
      let e := (keptEdgeIndices G k c s.active).length + ridx
      have hedge : J₂.edges[e]? = some (v, G.n) := by
        rw [reconnectGraph_edges_ge (by omega)]
        simp only [e, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hridx, hrget]; rfl
      refine ⟨e, ?_, ?_, Or.inr ⟨hact, by omega, hedge⟩⟩
      · simp only [F₂, colorEdgeSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by rw [reconnectGraph_m_eq]; omega, ?_⟩
        rw [reconnectColor_ge (by omega)]
        simp only [e, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hridx, hrget]; rfl
      · simp only [hact, ↓reduceIte]
        exact Or.inl hedge
  classical
  let φ : ℕ → ℕ := fun j =>
    if h : j % G.n < G.n then (hex_e (j % G.n) h).choose else 0
  have hφ_spec : ∀ v (hv : v < G.n),
      let j := (i - 1) * G.n + v
      φ j ∈ F₂ ∧
      J₂.Joins (φ j) v (if parentEdgeH G k c i v ∈ s.active then parentH G k c i v else G.n) ∧
      ((parentEdgeH G k c i v ∈ s.active ∧
          ∃ hlt : φ j < (keptEdgeIndices G k c s.active).length,
            (keptEdgeIndices G k c s.active)[φ j]'hlt = parentEdgeH G k c i v) ∨
       (parentEdgeH G k c i v ∉ s.active ∧ (keptEdgeIndices G k c s.active).length ≤ φ j ∧
          J₂.edges[φ j]? = some (v, G.n))) := by
    intro v hv j
    have hmod : j % G.n = v := by
      dsimp only [j]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    have hlt : j % G.n < G.n := hmod ▸ hv
    have hφ_eq : φ j = (hex_e v hv).choose := by
      dsimp only [φ]
      simp only [hlt, ↓reduceDIte]
      congr 1
      simp only [hmod]
    rw [hφ_eq]
    exact (hex_e v hv).choose_spec
  apply spanningTree_and_cut_of_edge_bij (G₁ := J₁) (G₂ := J₂) rfl
    (Finset.filter_subset ..) hT₂ φ
  · -- maps
    intro j hj
    obtain ⟨v, hv, rfl⟩ := (mem_progColorEdges_reconnected hn hi1 hik).mp hj
    exact (hφ_spec v hv).1
  · -- injective on `F₁`
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨v₁, hv₁, rfl⟩ := (mem_progColorEdges_reconnected hn hi1 hik).mp (Finset.mem_coe.mp hj₁)
    obtain ⟨v₂, hv₂, rfl⟩ := (mem_progColorEdges_reconnected hn hi1 hik).mp (Finset.mem_coe.mp hj₂)
    have hs₁ := (hφ_spec v₁ hv₁).2.2
    have hs₂ := (hφ_spec v₂ hv₂).2.2
    rw [← heq] at hs₂
    rcases hs₁ with ⟨_, hlt₁, hget₁⟩ | ⟨_, hge₁, hedge₁⟩
    · rcases hs₂ with ⟨_, _, hget₂⟩ | ⟨_, hge₂, _⟩
      · have hpe : parentEdgeH G k c i v₁ = parentEdgeH G k c i v₂ := hget₁.symm.trans hget₂
        have hv_eq := (parentEdgeH_inj hG hc hi1 hik hi1 hik hv₁ hv₂ hpe).2
        rw [hv_eq]
      · omega
    · rcases hs₂ with ⟨_, hlt₂, _⟩ | ⟨_, _, hedge₂⟩
      · omega
      · rw [hedge₁, Option.some.injEq, Prod.mk.injEq] at hedge₂
        rw [hedge₂.1]
  · -- surjective onto `F₂`
    intro e he
    simp only [F₂, colorEdgeSet, Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨he_m, he_col⟩ := he
    by_cases hlt : e < (keptEdgeIndices G k c s.active).length
    · set orig := (keptEdgeIndices G k c s.active)[e]'hlt
      have horig_act : orig ∈ s.active := (mem_keptEdgeIndices hsub).mp (List.getElem_mem hlt)
      have horig_col : colorH G k c orig = i := by
        rw [← reconnectColor_lt hlt]; exact he_col
      have horig_mem : orig ∈ colorEdgeSet (graphH G k c) (colorH G k c) i :=
        Finset.mem_filter.mpr ⟨hsub horig_act, horig_col⟩
      obtain ⟨v, hv, hpe⟩ := exists_parentEdgeH_of_mem hG hc hi1 hik horig_mem
      refine ⟨(i - 1) * G.n + v, (mem_progColorEdges_reconnected hn hi1 hik).mpr ⟨v, hv, rfl⟩, ?_⟩
      have hs := (hφ_spec v hv).2.2
      have hact : parentEdgeH G k c i v ∈ s.active := hpe ▸ horig_act
      rcases hs with ⟨_, hlt', hget'⟩ | ⟨hnot, _, _⟩
      · have hnodup := keptEdgeIndices_nodup G k c s.active
        have hpe' : (keptEdgeIndices G k c s.active)[φ ((i - 1) * G.n + v)]'hlt' =
            (keptEdgeIndices G k c s.active)[e]'hlt := hget'.trans hpe
        exact (List.Nodup.getElem_inj_iff hnodup).mp hpe'
      · exact absurd hact hnot
    · obtain ⟨v, hv, hiso, _, _, hedge⟩ := reconnectGraph_newEdge_props (by omega) he_m
      rw [he_col] at hiso
      have hnot : parentEdgeH G k c i v ∉ s.active :=
        (isIsolatedInColor_iff hG hc hsub hi1 hik hpruned hv).mp hiso
      refine ⟨(i - 1) * G.n + v, (mem_progColorEdges_reconnected hn hi1 hik).mpr ⟨v, hv, rfl⟩, ?_⟩
      have hs := (hφ_spec v hv).2.2
      rcases hs with ⟨hact, _, _⟩ | ⟨_, hge', hedge'⟩
      · exact absurd hact hnot
      · -- Both `φ(...)` and `e` are in the `reconnectedEdges` suffix with the same `(v, G.n)` and color `i`
        have hlen := reconnectGraph_m_eq G k c s.active
        have hlt_φ : φ ((i - 1) * G.n + v) < (reconnectGraph G k c s.active).m :=
          Finset.mem_range.mp (Finset.mem_filter.mp (hφ_spec v hv).1).1
        have he_m' : e < (reconnectGraph G k c s.active).m := he_m
        have hcol_φ : reconnectColor G k c s.active (φ ((i - 1) * G.n + v)) = i :=
          (Finset.mem_filter.mp (hφ_spec v hv).1).2
        have hr1 : φ ((i - 1) * G.n + v) - (keptEdgeIndices G k c s.active).length <
            (reconnectedEdges G k c s.active).length := by omega
        have hr2 : e - (keptEdgeIndices G k c s.active).length <
            (reconnectedEdges G k c s.active).length := by omega
        have hpair1 : (reconnectedEdges G k c s.active)[φ ((i - 1) * G.n + v) -
            (keptEdgeIndices G k c s.active).length]'hr1 = ((v, G.n), i) := by
          have hg1 := reconnectGraph_edges_ge (G := G) (k := k) (c := c) (active := s.active) hge'
          have hc1 := reconnectColor_ge (G := G) (k := k) (c := c) (active := s.active) hge'
          rw [hedge', List.getElem?_eq_getElem hr1] at hg1
          rw [hcol_φ, List.getElem?_eq_getElem hr1] at hc1
          cases hp : (reconnectedEdges G k c s.active)[φ ((i - 1) * G.n + v) -
              (keptEdgeIndices G k c s.active).length]'hr1 with
          | mk a b =>
            rw [hp] at hg1 hc1; simp at hg1 hc1; simp [hg1.symm, hc1.symm]
        have hpair2 : (reconnectedEdges G k c s.active)[e -
            (keptEdgeIndices G k c s.active).length]'hr2 = ((v, G.n), i) := by
          have hg2 := reconnectGraph_edges_ge (G := G) (k := k) (c := c) (active := s.active) (idx := e) (by omega)
          have hc2 := reconnectColor_ge (G := G) (k := k) (c := c) (active := s.active) (idx := e) (by omega)
          rw [hedge, List.getElem?_eq_getElem hr2] at hg2
          rw [he_col, List.getElem?_eq_getElem hr2] at hc2
          cases hp : (reconnectedEdges G k c s.active)[e -
              (keptEdgeIndices G k c s.active).length]'hr2 with
          | mk a b =>
            rw [hp] at hg2 hc2; simp at hg2 hc2; simp [hg2.symm, hc2.symm]
        have heq_sub := (List.Nodup.getElem_inj_iff (reconnectedEdges_nodup G k c s.active)).mp
          (hpair1.trans hpair2.symm)
        omega
  · -- `Joins` preserved
    intro j hj a b
    obtain ⟨v, hv, rfl⟩ := (mem_progColorEdges_reconnected hn hi1 hik).mp hj
    have hci : i - 1 < k := by omega
    have hslot : (i - 1) * G.n + v < (progReconnectedEdges G.n k par').length := by
      rw [progReconnectedEdges_length]
      have : (i - 1) * G.n + v < (i - 1 + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right G.n (by omega))
    have he1 : J₁.edges[(i - 1) * G.n + v]? = some (v, par'.getD ((i - 1) * G.n + v) G.n) := by
      dsimp only [J₁, progReconnectedGraph]
      rw [List.getElem?_eq_getElem hslot, progReconnectedEdges_getElem par' hci hv]
    have hpar_eq : par'.getD ((i - 1) * G.n + v) G.n =
        if parentEdgeH G k c i v ∈ s.active then parentH G k c i v else G.n := by
      have h := hpar.2 (i - 1) hci v hv
      rwa [Nat.sub_add_cancel hi1] at h
    have hj2 := (hφ_spec v hv).2.1
    rw [hpar_eq] at he1
    set p := if parentEdgeH G k c i v ∈ s.active then parentH G k c i v else G.n
    have hJ1_iff : J₁.Joins ((i - 1) * G.n + v) a b ↔ (a = v ∧ b = p) ∨ (a = p ∧ b = v) := by
      unfold Multigraph.Joins; rw [he1]; simp only [Option.some.injEq, Prod.mk.injEq]; tauto
    have hJ2_iff : J₂.Joins (φ ((i - 1) * G.n + v)) a b ↔ (a = v ∧ b = p) ∨ (a = p ∧ b = v) := by
      constructor
      · intro hab; exact (hab.eq_endpoints hj2).imp (fun h => h) (fun h => h)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hj2
        · exact hj2.symm
    exact hJ1_iff.trans hJ2_iff.symm

/-- `progReconnectedColor G.n` is a partial coloring of `progReconnectedGraph G.n k par'` with `k` colors. -/
theorem progReconnectedColor_isPartialColoring {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    (hk : 1 ≤ k) {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t steps : ℕ} {s : AdjustState}
    (hn : 1 ≤ G.n)
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) {par' : List ℕ} (hpar : ProgReconnectedPar G k c s par') :
    (progReconnectedGraph G.n k par').IsPartialColoring k (progReconnectedColor G.n) := by
  refine ⟨fun j hj => ?_, fun i hi1 hik => ?_⟩
  · rw [progReconnectedGraph_m] at hj
    unfold progReconnectedColor
    have hdiv : j / G.n < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    omega
  · have htree := (progReconnectedGraph_color_tree_and_cut hG hk hc hn hsteps hterm hpar hi1 hik).1
    intro u st hcyc
    apply htree.2.1 u st
    refine ⟨?_, hcyc.2.1, hcyc.2.2⟩
    have hwalk : ∀ {a b} {l : List (ℕ × ℕ)},
        (progReconnectedGraph G.n k par').IsWalk {j | progReconnectedColor G.n j = i} a l b →
        (progReconnectedGraph G.n k par').IsWalk
          (progColorEdges (progReconnectedGraph G.n k par') (progReconnectedColor G.n) i : Set ℕ) a l b := by
      intro a b l hw
      induction hw with
      | nil x => exact .nil x
      | cons hmem hjoins _ ih =>
        exact .cons (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjoins.lt_m, hmem⟩) hjoins ih
    exact hwalk hcyc.1

/-- Package `progReconnectedGraph G.n k par'` with weights `s.w` as a `ChooseInput`. -/
noncomputable def progAdjustChooseInput {G : Multigraph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t steps : ℕ} {s : AdjustState}
    (hn : 1 ≤ G.n)
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) {par' : List ℕ} (hpar : ProgReconnectedPar G k c s par') :
    ChooseInput where
  G := progReconnectedGraph G.n k par'
  k := k
  F := progColorEdges (progReconnectedGraph G.n k par') (progReconnectedColor G.n)
  r := G.n
  w := s.w
  valid := progReconnectedGraph_isValid hG hc hpar
  root_lt := by simp [progReconnectedGraph]
  is_tree := fun i hi1 hik =>
    (progReconnectedGraph_color_tree_and_cut hG hk hc hn hsteps hterm hpar hi1 hik).1
  weight_nonneg := (lemma_5_11 hG hk hc t hsteps hterm).2.1.1

/-- **Theorem 5 correctness bridge for `progReconnectedGraph`**: any valid `Choose` output `A`
on `progAdjustChooseInput` yields `G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n)`. -/
theorem isReduceAnswer_of_progAdjustChooseOutput {G : Multigraph} (hG : G.IsValid) {k : ℕ}
    (hk : 1 ≤ k) {c : ℕ → ℕ} (hc : G.IsPartialColoring k c) {t steps : ℕ} {s : AdjustState}
    (hn : 1 ≤ G.n)
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hterm : IsTerminal G s) {par' : List ℕ} (hpar : ProgReconnectedPar G k c s par')
    {A : Finset ℕ}
    (hA : IsChooseOutput (progAdjustChooseInput hG hk hc hn hsteps hterm hpar) A) :
    G.IsReduceAnswer k t (G.uncolored c) (A.erase G.n) := by
  have h511 := lemma_5_11 hG hk hc t hsteps hterm
  obtain ⟨hA_sub, _, hA_cut, hA_card⟩ :=
    theorem_6_correct (progAdjustChooseInput hG hk hc hn hsteps hterm hpar) hA
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hne, hvA⟩
    have hvlt : v < G.n + 1 := Finset.mem_range.mp (hA_sub hvA)
    exact Finset.mem_range.mpr (by omega)
  · intro S hS
    by_contra hlt
    push Not at hlt
    have hS_sub : S ⊆ Finset.range G.n := fun v hv => (Finset.mem_sdiff.mp (hS hv)).1
    obtain ⟨T, hTS, i, hi, hT_lt⟩ := h511.2.2 S hS_sub hlt
    have hT_off : T ⊆ Finset.range (progAdjustChooseInput hG hk hc hn hsteps hterm hpar).G.n \ A := by
      intro v hvT
      have hvS := hS (hTS hvT)
      rcases Finset.mem_sdiff.mp hvS with ⟨hvV, hvNotA'⟩
      have hv_lt : v < G.n := Finset.mem_range.mp hvV
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (by simp [progAdjustChooseInput, progReconnectedGraph]; omega), ?_⟩
      intro hvA
      exact hvNotA' (Finset.mem_erase.mpr ⟨by omega, hvA⟩)
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hT_le := hA_cut T hT_off i hi1 hik
    dsimp only [progAdjustChooseInput] at hT_le
    rw [(progReconnectedGraph_color_tree_and_cut hG hk hc hn hsteps hterm hpar hi1 hik).2 T] at hT_le
    linarith
  · have htot : (progAdjustChooseInput hG hk hc hn hsteps hterm hpar).totalWeight =
        2 * ((G.n : ℚ) / t + (G.uncolored c : ℚ) / k) := h511.2.1.2
    rw [htot, Finset.sdiff_singleton_eq_erase] at hA_card
    simpa [progAdjustChooseInput, harmonic] using hA_card

/-! ### Weight upper bound for calling `Choose` -/

/-- Throughout `AdjustSteps`, every vertex weight is bounded above by `max 0` of its initial weight. -/
theorem adjustSteps_weight_le_max_init {G : Multigraph} {k t steps : ℕ} {c : ℕ → ℕ}
    {s : AdjustState} (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s) :
    ∀ v < G.n + 1, s.w v ≤ max 0 ((adjustInitState G k c t).w v) := by
  induction hsteps with
  | refl => intro v _; exact le_max_right 0 _
  | @step m s₁ s₂ _ hstep ih =>
    intro u hu
    rcases hstep with ⟨v, _, i, _, hwv, _, _, _, hw'⟩
    rw [hw']; unfold updateWeight
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hmin : min (1 / (k : ℚ)) (- s₁.w u) ≤ - s₁.w u := min_le_right ..
      exact le_trans (by linarith) (le_max_left 0 _)
    · simp only [huv, ↓reduceIte]
      split_ifs with huy
      · subst huy
        have hmin : 0 ≤ min (1 / (k : ℚ)) (- s₁.w v) :=
          le_min (by positivity) (by linarith)
        have hle : s₁.w (parentH G k c i v) - min (1 / (k : ℚ)) (- s₁.w v) ≤ s₁.w (parentH G k c i v) := by
          linarith
        exact le_trans hle (ih (parentH G k c i v) hu)
      · exact ih u hu

/-- Degree upper bound on `graphH G k c`: for `v < G.n`, `deg_H(v) ≤ G.m + k`, and
`deg_H(G.n) ≤ k * G.n`. -/
theorem graphH_degree_le {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ} :
    (∀ v < G.n, (graphH G k c).degree v ≤ G.m + k) ∧ (graphH G k c).degree G.n ≤ k * G.n := by
  have hnew_len : (newColoredEdges G k c).length ≤ k * G.n := by
    unfold newColoredEdges
    have hgen : ∀ (m : ℕ), ((List.range m).flatMap fun i0 =>
        (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).map fun v => ((G.n, v), i0 + 1)).length ≤
        m * G.n := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, Nat.add_mul, Nat.one_mul]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
        have hcomp : (compReps G (colorEdgeSet G c (m + 1) : Set ℕ)).length ≤ G.n := by
          unfold compReps
          calc _ ≤ (List.range G.n).length := List.length_filter_le ..
            _ = G.n := List.length_range
        omega
    exact hgen k
  constructor
  · intro v hv
    unfold Multigraph.degree graphH
    simp only [List.countP_append, List.countP_map]
    have h1 : G.edges.countP (fun e => decide (e.1 = v ∨ e.2 = v)) ≤ G.m := degree_le_m G v
    have h2 : (newColoredEdges G k c).countP
        ((fun e : ℕ × ℕ => decide (e.1 = v ∨ e.2 = v)) ∘ Prod.fst) ≤ k := by
      unfold newColoredEdges
      have hgen : ∀ (m : ℕ), ((List.range m).flatMap fun i0 =>
          (compReps G (colorEdgeSet G c (i0 + 1) : Set ℕ)).map fun x => ((G.n, x), i0 + 1)).countP
            ((fun e : ℕ × ℕ => decide (e.1 = v ∨ e.2 = v)) ∘ Prod.fst) ≤ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.countP_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_map]
          have hone : (compReps G (colorEdgeSet G c (m + 1) : Set ℕ)).countP
              (fun x => decide (G.n = v ∨ x = v)) ≤ 1 := by
            have hne : G.n ≠ v := by omega
            have hsimp : (fun x => decide (G.n = v ∨ x = v)) = (fun x => decide (x = v)) := by
              funext x; simp [hne]
            rw [hsimp, List.countP_eq_length_filter]
            rw [← List.toFinset_card_of_nodup ((compReps_nodup G _).filter _)]
            have hsub : ((compReps G (colorEdgeSet G c (m + 1) : Set ℕ)).filter fun x => decide (x = v)).toFinset ⊆ {v} := by
              intro x hx; simp at hx; simp [hx.2]
            exact le_trans (Finset.card_le_card hsub) (by simp)
          have hcomp : ((fun e : ℕ × ℕ => decide (e.1 = v ∨ e.2 = v)) ∘ Prod.fst) ∘
              (fun x => ((G.n, x), m + 1)) = fun x => decide (G.n = v ∨ x = v) := rfl
          rw [hcomp]; omega
      exact hgen k
    omega
  · unfold Multigraph.degree graphH
    simp only [List.countP_append, List.countP_map]
    have h1 : G.edges.countP (fun e => decide (e.1 = G.n ∨ e.2 = G.n)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he; have := hG e he; simp; omega
    have h2 := List.countP_le_length (l := newColoredEdges G k c)
      (p := (fun e : ℕ × ℕ => decide (e.1 = G.n ∨ e.2 = G.n)) ∘ Prod.fst)
    omega

/-- Word-size bound for `Choose` on the scaled terminal weights `W_out`:
`3 * W_out[v] < 2 ^ w` for every `v < G.n + 1`. -/
theorem adjustSteps_weight_word_bound {G : Multigraph} (hG : G.IsValid) {k t w steps : ℕ}
    {c : ℕ → ℕ} {s : AdjustState} {W_out : List ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (htn : t ≤ G.n)
    (hsteps : AdjustSteps G k c (adjustInitState G k c t) steps s)
    (hW : ∀ v < G.n + 1, s.w v = (W_out.getD v 0 : ℚ) / ((k * t : ℕ) : ℚ))
    (hword : 3 * t * (G.m + k * G.n + 2 * k) + 10 < 2 ^ w) :
    ∀ v < G.n + 1, 3 * W_out.getD v 0 < 2 ^ w := by
  intro v hv
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have htpos : (0 : ℚ) < t := by exact_mod_cast ht
  have hktpos : (0 : ℚ) < ((k * t : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hk ht
  have hle_max := adjustSteps_weight_le_max_init hsteps v hv
  rw [hW v hv] at hle_max
  have hdeg := graphH_degree_le hG (k := k) (c := c)
  have hW_le : W_out.getD v 0 ≤ t * (G.m + k * G.n) := by
    have hrat : (W_out.getD v 0 : ℚ) ≤ ((t * (G.m + k * G.n) : ℕ) : ℚ) := by
      have hmul : (W_out.getD v 0 : ℚ) ≤ ((k * t : ℕ) : ℚ) * max 0 ((adjustInitState G k c t).w v) := by
        have := mul_le_mul_of_nonneg_left hle_max (le_of_lt hktpos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hktpos)] at this
      have hmax_le : ((k * t : ℕ) : ℚ) * max 0 ((adjustInitState G k c t).w v) ≤
          ((t * (G.m + k * G.n) : ℕ) : ℚ) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hktpos), mul_zero]
        apply max_le (Nat.cast_nonneg _)
        unfold adjustInitState initWeight
        by_cases hvn : v = G.n
        · simp only [hvn, ↓reduceIte]
          have h1 : ((k * t : ℕ) : ℚ) * (((graphH G k c).degree G.n : ℚ) / k) =
              ((t * (graphH G k c).degree G.n : ℕ) : ℚ) := by
            push_cast; field_simp
          rw [h1]
          exact_mod_cast Nat.mul_le_mul_left t (by have := hdeg.2; omega)
        · simp only [hvn, ↓reduceIte]
          have h1 : ((k * t : ℕ) : ℚ) *
              (((graphH G k c).degree v : ℚ) / k - 2 * (1 - 1 / (t : ℚ))) =
              (t : ℚ) * ((graphH G k c).degree v : ℚ) - 2 * (k : ℚ) * ((t : ℚ) - 1) := by
            push_cast; field_simp
          rw [h1]
          have hnonneg : (0 : ℚ) ≤ 2 * (k : ℚ) * ((t : ℚ) - 1) := by
            have : (1 : ℚ) ≤ t := by exact_mod_cast ht
            nlinarith
          have hkn_le : k ≤ k * G.n := Nat.le_mul_of_pos_right k (by omega)
          have hdeg_v : (graphH G k c).degree v ≤ G.m + k * G.n := by
            have := hdeg.1 v (by omega); omega
          have h2 : (t : ℚ) * ((graphH G k c).degree v : ℚ) ≤ ((t * (G.m + k * G.n) : ℕ) : ℚ) := by
            exact_mod_cast Nat.mul_le_mul_left t hdeg_v
          linarith
      exact le_trans hmul hmax_le
    exact_mod_cast hrat
  have h3 : 3 * W_out.getD v 0 ≤ 3 * t * (G.m + k * G.n) := by
    calc 3 * W_out.getD v 0 ≤ 3 * (t * (G.m + k * G.n)) := Nat.mul_le_mul_left 3 hW_le
      _ = 3 * t * (G.m + k * G.n) := by ring
  have h4 : 3 * t * (G.m + k * G.n) ≤ 3 * t * (G.m + k * G.n + 2 * k) :=
    Nat.mul_le_mul_left (3 * t) (by omega)
  omega

end Arboricity.Choose
