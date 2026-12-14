module

public import Arboricity.Graph.Forest

/-!
# Contraction and expansion of forests (Lemmas 2.3, 2.4, and Remark 4.2)

This file formalizes the three contraction and expansion results for forests used in Section 4:

* **Lemma 2.3** (`lemma_2_3`, `lemma_2_3_tight`, `lemma_2_3_tight_coloring`): contracting a
  nonempty set `S` on which `F[S]` is connected turns a forest `F` into a forest; in particular,
  contracting a tight set keeps every color a forest.
* **Lemma 2.4** (`lemma_2_4`, `lemma_2_4_of_no_loop`, and the vertex-splitting remark
  `isForest_of_contract`): expanding a contracted set `S` and adding an internal forest `E_in` on
  `S` keeps the graph a forest. Taking `E_in = ∅` shows that splitting a vertex of a forest keeps
  it a forest.
* **Remark 4.2** (`remark_4_2`, `remark_4_2_blocks`): expanding a partition of vertices into
  nonempty blocks one by one using Lemma 2.4 shows that combining the internal forests of all
  blocks with a contracted between-block forest yields a forest.

`G.mapVerts (contractMap S vS)` keeps the edge numbers of `G`, so the edges inside `S` become loops
at `vS` instead of being discarded as in the paper. The lemmas exclude these edges from the edge
sets they speak of (`F \ G.edgesInside S`), so they say what the paper says. The contracted graph is
not `IsValid` when `G` has an edge inside `S`; a caller that needs a valid multigraph drops the
edges `InFibre` with `keepEdges` (see `isForest_keepEdges_iff`).
-/

public section

namespace Arboricity

namespace Multigraph

/-! ### Lemma 2.3: Contracting a connected subgraph of a forest -/

private theorem contractMap_eq_iff {G : Multigraph} {S : Finset ℕ} {vS : ℕ}
    (hvS : vS < G.n → vS ∈ S) {a : ℕ} (ha : a < G.n) :
    contractMap S vS a = vS ↔ a ∈ S := by
  unfold contractMap
  by_cases haS : a ∈ S
  · simp [haS]
  · simp only [haS, ↓reduceIte, iff_false]
    intro h
    exact haS (h ▸ hvS (h ▸ ha))

private theorem contractMap_unique_preimage {S : Finset ℕ} {vS : ℕ}
    {w' : ℕ} (hne : w' ≠ vS) {a : ℕ} (hφ : contractMap S vS a = w') :
    a = w' := by
  unfold contractMap at hφ
  split_ifs at hφ with haS
  · exact absurd hφ.symm hne
  · exact hφ

/-- **Lemma 2.3** (Contracting a connected subgraph of a forest, Section 2).
Let `F` be a forest of a loopless multigraph `G`, and let `S` be a nonempty vertex set such that
`F[S]` is connected. Contracting `S` to a vertex `vS` (with `vS < G.n → vS ∈ S`) turns the
remaining edges `F \ G.edgesInside S` into a forest. -/
theorem lemma_2_3 {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {S : Finset ℕ} {vS : ℕ}
    (hvS : vS < G.n → vS ∈ S)
    (hF : G.IsForest F) (hconn : G.IsConnectedOn F S) :
    (G.mapVerts (contractMap S vS)).IsForest (F \ G.edgesInside S) := by
  let φ := contractMap S vS
  let F' := F \ G.edgesInside S
  intro u' steps' hc'
  by_cases hvmem : vS ∈ steps'.map Prod.snd
  · -- Case 2: the cycle visits `vS`. Rotate it to start and end at `vS`.
    obtain ⟨csteps, hc, _, _⟩ := hc'.rotate hvmem
    have hdrop_ne : ∀ w' ∈ csteps.dropLast.map Prod.snd, w' ≠ vS := by
      intro w' hw' hEq
      rw [hEq] at hw'
      have hne := hc.ne_nil
      have hsplit : csteps = csteps.dropLast ++ [csteps.getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      have hlast : (csteps.getLast hne).2 = vS := by
        have h1 := hc.1.vertAt_length
        have hlen := List.length_pos_of_ne_nil hne
        have h2 := vertAt_succ_eq_snd vS csteps (i := csteps.length - 1) (by omega)
        have heq : csteps.length - 1 + 1 = csteps.length := by omega
        rw [heq] at h2
        rw [List.getLast_eq_getElem]
        exact h2.symm.trans h1
      have hnd := hc.2.2
      rw [hsplit, List.map_append, List.map_singleton, hlast, List.nodup_append] at hnd
      exact hnd.2.2 vS hw' vS (List.mem_singleton_self vS) rfl
    have huniq : ∀ w' ∈ csteps.dropLast.map Prod.snd,
        ∀ a < G.n, ∀ b < G.n, φ a = w' → φ b = w' → a = b := fun w' hw' a _ b _ ha hb =>
      (contractMap_unique_preimage (hdrop_ne w' hw') ha).trans
        (contractMap_unique_preimage (hdrop_ne w' hw') hb).symm
    obtain ⟨x, y, wsteps, hxlt, hylt, hφx, hφy, hwalk, hmap⟩ :=
      lift_walk_mapVerts hG hc.1 hc.ne_nil huniq
    have hxS : x ∈ S := (contractMap_eq_iff hvS hxlt).mp hφx
    have hyS : y ∈ S := (contractMap_eq_iff hvS hylt).mp hφy
    obtain ⟨psteps, hp⟩ := (hconn.2 y hyS x hxS).exists_isPath
    have hw_fst : wsteps.map Prod.fst = csteps.map Prod.fst := by
      rw [← hmap, List.map_map]; rfl
    have hwand : (wsteps.map Prod.fst).Nodup := hw_fst ▸ hc.edges_nodup
    have hdisj : ∀ e ∈ wsteps.map Prod.fst, e ∉ psteps.map Prod.fst := fun e hew hep =>
      (hwalk.fst_mem e hew).2 (hp.1.fst_mem e hep).2
    have hclosed : G.IsWalk F x (wsteps ++ psteps) x :=
      (hwalk.mono Set.sdiff_subset).append (hp.1.mono Set.inter_subset_left)
    have hne_closed : wsteps ++ psteps ≠ [] := by
      intro hnil
      have hwnil : wsteps = [] := (List.append_eq_nil_iff.mp hnil).1
      have hcnil : csteps = [] := by rw [← hmap, hwnil]; rfl
      exact hc.ne_nil hcnil
    have hnd_closed : ((wsteps ++ psteps).map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append]
      exact ⟨hwand, hp.edges_nodup, fun a ha b hb hEq => hdisj a ha (hEq ▸ hb)⟩
    obtain ⟨v, cyc, hcyc, _⟩ := lemma_2_1 hG hclosed hne_closed hnd_closed
    exact hF v cyc hcyc
  · -- Case 1: the cycle avoids `vS`, so it is already a cycle in `G`.
    have hu'_ne : u' ≠ vS := fun hEq => hvmem (hEq ▸ hc'.start_mem_snd)
    have hdrop_ne : ∀ w' ∈ steps'.dropLast.map Prod.snd, w' ≠ vS := fun w' hw' hEq => by
      subst hEq
      have hsub : steps'.dropLast.Sublist steps' := List.dropLast_sublist steps'
      exact hvmem ((hsub.map Prod.snd).subset hw')
    have huniq : ∀ w' ∈ steps'.dropLast.map Prod.snd,
        ∀ a < G.n, ∀ b < G.n, φ a = w' → φ b = w' → a = b := fun w' hw' a _ b _ ha hb =>
      (contractMap_unique_preimage (hdrop_ne w' hw') ha).trans
        (contractMap_unique_preimage (hdrop_ne w' hw') hb).symm
    obtain ⟨x, y, steps, _, _, hφx, hφy, hwalk, hmap⟩ :=
      lift_walk_mapVerts hG hc'.1 hc'.ne_nil huniq
    have hxy : x = y :=
      (contractMap_unique_preimage hu'_ne hφx).trans
        (contractMap_unique_preimage hu'_ne hφy).symm
    subst hxy
    refine hF x steps ⟨hwalk.mono Set.sdiff_subset, ?_, ?_⟩
    · have hf : steps.map Prod.fst = steps'.map Prod.fst := by
        rw [← hmap, List.map_map]; rfl
      rw [hf]; exact hc'.2.1
    · have hs : (steps.map Prod.snd).map φ = steps'.map Prod.snd := by
        rw [← hmap, List.map_map, List.map_map]; rfl
      exact List.Nodup.of_map φ (hs ▸ hc'.2.2)

/-- **Lemma 2.3** (tight-set corollary, Section 2).
If `S` is tight for a partial coloring `c` of `G` with `k` colors, then contracting `S` leaves a
forest in every color `i ∈ {1, …, k}`. -/
theorem lemma_2_3_tight {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ} {S : Finset ℕ}
    {vS : ℕ} (hvS : vS < G.n → vS ∈ S)
    (hc : G.IsPartialColoring k c) (ht : G.IsTight k c S) :
    ∀ i, 1 ≤ i → i ≤ k →
      (G.mapVerts (contractMap S vS)).IsForest ({j | c j = i} \ G.edgesInside S) := by
  intro i hi1 hik
  have htree := (lemma_2_2 hG hc ht i hi1 hik).1
  exact lemma_2_3 hG hvS (hc.2 i hi1 hik) htree.2

/-- **Lemma 2.3** (partial-coloring form): contracting a tight set `S` and uncoloring the edges
inside `S` produces a partial coloring of the contracted graph. -/
theorem lemma_2_3_tight_coloring {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    {S : Finset ℕ} {vS : ℕ} (hvS : vS < G.n → vS ∈ S)
    (hc : G.IsPartialColoring k c) (ht : G.IsTight k c S) :
    (G.mapVerts (contractMap S vS)).IsPartialColoring k
      (fun j => if G.IsInside S j then 0 else c j) := by
  refine ⟨fun j hj => ?_, fun i hi1 hik => ?_⟩
  · dsimp only
    split_ifs
    · exact Nat.zero_le k
    · exact hc.1 j (by simpa using hj)
  · have hset : {j | (if G.IsInside S j then 0 else c j) = i} =
        {j | c j = i} \ G.edgesInside S := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_edgesInside]
      by_cases hj : G.IsInside S j
      · simp [hj, show 0 ≠ i by omega]
      · simp [hj]
    rw [hset]
    exact lemma_2_3_tight hG hvS hc ht i hi1 hik

/-! ### Lemma 2.4: Expanding a contracted set -/

private noncomputable def dropInSteps (φ : ℕ → ℕ) (E_out : Set ℕ)
    (steps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  letI := Classical.propDecidable
  steps.filterMap fun p => if p.1 ∈ E_out then some (p.1, φ p.2) else none

private theorem dropInSteps_walk {G : Multigraph} {S : Finset ℕ} {vS : ℕ}
    {E_out E_in : Set ℕ} (hin : ∀ j ∈ E_in, G.IsInside S j)
    {a b : ℕ} {steps : List (ℕ × ℕ)} (hw : G.IsWalk (E_in ∪ E_out) a steps b) :
    (G.mapVerts (contractMap S vS)).IsWalk E_out
      (contractMap S vS a) (dropInSteps (contractMap S vS) E_out steps) (contractMap S vS b) := by
  induction hw with
  | nil x =>
    simp only [dropInSteps, List.filterMap_nil]
    exact .nil _
  | @cons x y z e rest he hj _ ih =>
    unfold dropInSteps
    by_cases hout : e ∈ E_out
    · simp only [List.filterMap_cons, hout, ↓reduceIte]
      exact .cons hout (mapVerts_joins_of_joins hj) ih
    · simp only [List.filterMap_cons, hout, ↓reduceIte]
      have hein : e ∈ E_in := by
        rcases he with h | h
        · exact h
        · exact absurd h hout
      have ⟨hxS, hyS⟩ := (isInside_of_joins hj).mp (hin e hein)
      have hφeq : contractMap S vS x = contractMap S vS y := by
        simp [contractMap, hxS, hyS]
      rw [hφeq]
      exact ih

private theorem dropInSteps_fst_sublist (φ : ℕ → ℕ) (E_out : Set ℕ)
    (steps : List (ℕ × ℕ)) :
    ((dropInSteps φ E_out steps).map Prod.fst).Sublist (steps.map Prod.fst) := by
  induction steps with
  | nil => simp [dropInSteps]
  | cons p rest ih =>
    unfold dropInSteps
    by_cases hout : p.1 ∈ E_out
    · simp only [List.filterMap_cons, hout, ↓reduceIte, List.map_cons]
      exact List.Sublist.cons_cons p.1 ih
    · simp only [List.filterMap_cons, hout, ↓reduceIte, List.map_cons]
      exact List.Sublist.cons p.1 ih

private theorem dropInSteps_ne_nil_of_mem {φ : ℕ → ℕ} {E_out : Set ℕ}
    {steps : List (ℕ × ℕ)} {e : ℕ} (he : e ∈ steps.map Prod.fst) (hout : e ∈ E_out) :
    dropInSteps φ E_out steps ≠ [] := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  intro hnil
  have hmem : (p.1, φ p.2) ∈ dropInSteps φ E_out steps := by
    unfold dropInSteps
    rw [List.mem_filterMap]
    exact ⟨p, hp, by simp [hout]⟩
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- **Lemma 2.4** (edge-loopless form): if no edge of `E_out` is a loop after contracting `S` to
`vS`, every edge of `E_in` lies inside `S`, `E_in` and `E_out` are disjoint, `E_in` is a forest
in `G`, and `E_out` is a forest after contracting `S`, then `E_in ∪ E_out` is a forest in `G`. -/
theorem lemma_2_4_of_no_loop {G : Multigraph} {S : Finset ℕ} {vS : ℕ}
    {E_out E_in : Set ℕ}
    (hout_noloop : ∀ j ∈ E_out, ∀ w, ¬ (G.mapVerts (contractMap S vS)).Joins j w w)
    (hin : ∀ j ∈ E_in, G.IsInside S j)
    (hFin : G.IsForest E_in)
    (hFout : (G.mapVerts (contractMap S vS)).IsForest E_out) :
    G.IsForest (E_in ∪ E_out) := by
  intro u steps hc
  -- Because `E_in` is a forest, `steps` must use at least one edge of `E_out`.
  have hex_out : ∃ e ∈ steps.map Prod.fst, e ∈ E_out := by
    by_contra hall
    push Not at hall
    have hwalk_in : G.IsWalk E_in u steps u := by
      have aux : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
          G.IsWalk (E_in ∪ E_out) a st b → (∀ e ∈ st.map Prod.fst, e ∉ E_out) →
          G.IsWalk E_in a st b := by
        intro a b st hw hno
        induction hw with
        | nil a => exact .nil a
        | @cons _ _ _ e _ he hj _ ih =>
          have hnot : e ∉ E_out := hno e List.mem_cons_self
          have hein : e ∈ E_in := by
            rcases he with h | h
            · exact h
            · exact absurd h hnot
          exact .cons hein hj (ih fun e' he' => hno e' (List.mem_cons_of_mem _ he'))
      exact aux hc.1 hall
    exact hFin u steps ⟨hwalk_in, hc.2⟩
  obtain ⟨e₀, he₀_mem, he₀_out⟩ := hex_out
  let φ := contractMap S vS
  let proj := dropInSteps φ E_out steps
  have hproj_walk : (G.mapVerts φ).IsWalk E_out (φ u) proj (φ u) :=
    dropInSteps_walk hin hc.1
  have hproj_ne : proj ≠ [] := dropInSteps_ne_nil_of_mem he₀_mem he₀_out
  have hproj_nd : (proj.map Prod.fst).Nodup :=
    hc.edges_nodup.sublist (dropInSteps_fst_sublist φ E_out steps)
  obtain ⟨v, csteps, hcyc, _⟩ := lemma_2_1_of_no_loop hout_noloop hproj_walk hproj_ne hproj_nd
  exact hFout v csteps hcyc

/-- **Lemma 2.4** (Expanding a contracted set, Section 2).
Let `E_out` be a set of edges each having at most one endpoint in `S`, and `E_in` a set of edges
each having both endpoints in `S`. If `E_in` is a forest in `G` and contracting `S` to `vS`
(with `vS < G.n → vS ∈ S`) turns `E_out` into a forest, then `E_in ∪ E_out` is a forest in `G`. -/
theorem lemma_2_4 {G : Multigraph} (hG : G.IsValid) {S : Finset ℕ} {vS : ℕ}
    (hvS : vS < G.n → vS ∈ S)
    {E_out E_in : Set ℕ}
    (hout : ∀ j ∈ E_out, ¬ G.IsInside S j)
    (hin : ∀ j ∈ E_in, G.IsInside S j)
    (hFin : G.IsForest E_in)
    (hFout : (G.mapVerts (contractMap S vS)).IsForest E_out) :
    G.IsForest (E_in ∪ E_out) := by
  refine lemma_2_4_of_no_loop ?_ hin hFin hFout
  intro j hj w
  exact mapVerts_not_joins_self (fun hfib => hout j hj ((inFibre_contractMap_iff hG hvS).mp hfib))

/-- Splitting a vertex of a forest into a set `S` keeps it a forest (remark after Lemma 2.4,
taking `E_in = ∅`). -/
theorem isForest_of_contract {G : Multigraph} (hG : G.IsValid) {S : Finset ℕ} {vS : ℕ}
    (hvS : vS < G.n → vS ∈ S) {E_out : Set ℕ}
    (hout : ∀ j ∈ E_out, ¬ G.IsInside S j)
    (hFout : (G.mapVerts (contractMap S vS)).IsForest E_out) :
    G.IsForest E_out := by
  simpa using lemma_2_4 hG hvS hout (fun _ h => absurd h (Set.notMem_empty _))
    (isForest_empty G) hFout

/-! ### Remark 4.2: Expanding blocks in a forest -/

private theorem lift_walk_of_inj {H : Multigraph} {σ : ℕ → ℕ} (hinj : Function.Injective σ)
    {F : Set ℕ} {u' v' : ℕ} {steps' : List (ℕ × ℕ)}
    (hw : (H.mapVerts σ).IsWalk F u' steps' v') (hne : steps' ≠ []) :
    ∃ x y steps, σ x = u' ∧ σ y = v' ∧ H.IsWalk F x steps y ∧
      steps.map (fun p => (p.1, σ p.2)) = steps' := by
  induction hw with
  | nil _ => exact absurd rfl hne
  | @cons u' w' v' e rest he hj hrest ih =>
    cases rest with
    | nil =>
      cases hrest
      obtain ⟨x, y, hxy, hx, hy⟩ := mapVerts_joins_iff.mp hj
      exact ⟨x, y, [(e, y)], hx, hy, .cons he hxy (.nil y), by simp [hy]⟩
    | cons p rest' =>
      obtain ⟨x₁, y, rsteps, hx₁, hy, hrwalk, hrmap⟩ := ih (List.cons_ne_nil p rest')
      obtain ⟨x, z, hxz, hx, hz⟩ := mapVerts_joins_iff.mp hj
      have hzx₁ : z = x₁ := hinj (hz.trans hx₁.symm)
      subst hzx₁
      exact ⟨x, y, (e, z) :: rsteps, hx, hy, .cons he hxz hrwalk, by simp [hz, hrmap]⟩

private theorem isForest_mapVerts_of_inj_any {H : Multigraph} {σ : ℕ → ℕ}
    (hinj : Function.Injective σ) {F : Set ℕ} (hF : H.IsForest F) :
    (H.mapVerts σ).IsForest F := by
  intro u' steps' hc'
  obtain ⟨x, y, steps, hx, hy, hwalk, hmap⟩ := lift_walk_of_inj hinj hc'.1 hc'.ne_nil
  have hxy : x = y := hinj (hx.trans hy.symm)
  subst hxy
  refine hF x steps ⟨hwalk, ?_, ?_⟩
  · have hf : steps.map Prod.fst = steps'.map Prod.fst := by
      rw [← hmap, List.map_map]; rfl
    rw [hf]; exact hc'.2.1
  · have hs : (steps.map Prod.snd).map σ = steps'.map Prod.snd := by
      rw [← hmap, List.map_map, List.map_map]; rfl
    exact List.Nodup.of_map σ (hs ▸ hc'.2.2)

private theorem remark_4_2_step {G : Multigraph} (hG : G.IsValid) {φ : ℕ → ℕ}
    {E_out E_in : Set ℕ} (hout : ∀ j ∈ E_out, ¬ G.InFibre φ j)
    (hFin : ∀ b, G.IsForest (E_in ∩ G.edgesInside ((Finset.range G.n).filter fun v => φ v = b)))
    (D : Finset ℕ) (b : ℕ) (hb : b ∉ D)
    (ih : (G.mapVerts fun v => if φ v ∈ D then v else G.n + φ v).IsForest
      ((⋃ b' ∈ D, E_in ∩ G.edgesInside ((Finset.range G.n).filter fun v => φ v = b')) ∪ E_out)) :
    (G.mapVerts fun v => if φ v ∈ insert b D then v else G.n + φ v).IsForest
      ((⋃ b' ∈ insert b D,
          E_in ∩ G.edgesInside ((Finset.range G.n).filter fun v => φ v = b')) ∪ E_out) := by
  let fibre (c : ℕ) : Finset ℕ := (Finset.range G.n).filter fun v => φ v = c
  let ψD (v : ℕ) : ℕ := if φ v ∈ D then v else G.n + φ v
  let ψD' (v : ℕ) : ℕ := if φ v ∈ insert b D then v else G.n + φ v
  let FD : Set ℕ := (⋃ b' ∈ D, E_in ∩ G.edgesInside (fibre b')) ∪ E_out
  let Eb : Set ℕ := E_in ∩ G.edgesInside (fibre b)
  let G' := G.mapVerts ψD'
  have hcomp_edges : (G'.mapVerts (contractMap (fibre b) (G.n + b))).edges =
      (G.mapVerts ψD).edges := by
    rw [mapVerts_edges_comp]
    simp only [mapVerts]
    apply List.map_congr_left
    intro e he
    have ⟨h1, h2, _⟩ := hG e he
    have hpt : ∀ v < G.n, contractMap (fibre b) (G.n + b) (ψD' v) = ψD v := by
      intro v hv
      unfold contractMap
      simp only [ψD', ψD, fibre, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      by_cases hvb : φ v = b
      · simp [hvb, hv, hb]
      · by_cases hvD : φ v ∈ D
        · simp [hvb, hvD]
        · have hnotlt : ¬ (G.n + φ v < G.n) := by omega
          simp [hvb, hvD, hnotlt]
    exact Prod.ext (hpt e.1 h1) (hpt e.2 h2)
  have hno_loop : ∀ j ∈ FD, ∀ w, ¬ (G'.mapVerts (contractMap (fibre b) (G.n + b))).Joins j w w := by
    intro j hj w hjoin
    rw [joins_of_edges_eq hcomp_edges] at hjoin
    obtain ⟨x, y, hxy, hx, hy⟩ := mapVerts_joins_iff.mp hjoin
    have ⟨hxlt, hylt, hne⟩ := hxy.endpoints_lt hG
    have hψeq : ψD x = ψD y := hx.trans hy.symm
    rcases hj with hbi | hjout
    · simp only [Set.mem_iUnion] at hbi
      obtain ⟨b', hb'D, _, hjb'⟩ := hbi
      have ⟨hxf, hyf⟩ := (isInside_of_joins hxy).mp hjb'
      simp only [fibre, Finset.mem_filter, Finset.mem_range] at hxf hyf
      simp only [ψD, hxf.2, hyf.2, hb'D, ↓reduceIte] at hψeq
      exact hne hψeq
    · have hφne : φ x ≠ φ y := fun h => hout j hjout ((inFibre_of_joins hxy).mpr h)
      simp only [ψD] at hψeq
      split_ifs at hψeq with hxD hyD
      · exact hne hψeq
      · omega
      · omega
      · exact hφne (by omega)
  have hin' : ∀ j ∈ Eb, G'.IsInside (fibre b) j := by
    intro j hj
    obtain ⟨e, he, h1, h2⟩ := isInside_iff.mp hj.2
    rw [isInside_iff]
    refine ⟨(ψD' e.1, ψD' e.2), ?_, ?_, ?_⟩
    · simp [G', mapVerts, he]
    · have h1' := Finset.mem_filter.mp h1
      simpa [ψD', h1'.2] using h1
    · have h2' := Finset.mem_filter.mp h2
      simpa [ψD', h2'.2] using h2
  have hFin' : G'.IsForest Eb := by
    refine isForest_of_edgeMap (σ := id) (FG := Eb) (Set.injOn_id Eb) (fun _ h => h) ?_ (hFin b)
    intro j hj u v huv
    obtain ⟨x, y, hxy, hx, hy⟩ := mapVerts_joins_iff.mp huv
    have ⟨hxf, hyf⟩ := (isInside_of_joins hxy).mp hj.2
    have hφx : φ x = b := (Finset.mem_filter.mp hxf).2
    have hφy : φ y = b := (Finset.mem_filter.mp hyf).2
    have hux : x = u := by simpa [ψD', hφx] using hx
    have hvy : y = v := by simpa [ψD', hφy] using hy
    subst hux hvy
    exact hxy
  have hFout' : (G'.mapVerts (contractMap (fibre b) (G.n + b))).IsForest FD :=
    (isForest_of_edges_eq hcomp_edges).mpr ih
  have hres := lemma_2_4_of_no_loop hno_loop hin' hFin' hFout'
  have hunion : Eb ∪ FD =
      (⋃ b' ∈ insert b D, E_in ∩ G.edgesInside (fibre b')) ∪ E_out := by
    ext j
    simp [Eb, FD, Set.mem_iUnion, or_assoc]
  rwa [hunion] at hres

/-- **Remark 4.2** (Expanding blocks in a forest, Section 4.2).
Suppose a vertex map `φ : ℕ → ℕ` partitions the vertices of `G` into blocks (the fibres of `φ`).
Let `E_out` be edges between distinct blocks and `E_in` be edges within blocks. If the edges of
`E_in` inside each block form a forest, and contracting every block via `φ` turns `E_out` into a
forest, then `E_in ∪ E_out` is a forest in `G`. -/
theorem remark_4_2 {G : Multigraph} (hG : G.IsValid) {φ : ℕ → ℕ}
    {E_out E_in : Set ℕ}
    (hout : ∀ j ∈ E_out, ¬ G.InFibre φ j)
    (hin : ∀ j ∈ E_in, G.InFibre φ j)
    (hFin : ∀ b, G.IsForest (E_in ∩ G.edgesInside ((Finset.range G.n).filter fun v => φ v = b)))
    (hFout : (G.mapVerts φ).IsForest E_out) :
    G.IsForest (E_in ∪ E_out) := by
  classical
  -- Expand the blocks one by one using Lemma 2.4.
  have hstep : ∀ D : Finset ℕ,
      (G.mapVerts fun v => if φ v ∈ D then v else G.n + φ v).IsForest
        ((⋃ b ∈ D, E_in ∩ G.edgesInside ((Finset.range G.n).filter fun v => φ v = b)) ∪ E_out) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.empty_union]
      have hedges : (G.mapVerts fun v => G.n + φ v).edges =
          ((G.mapVerts φ).mapVerts (G.n + ·)).edges := by
        rw [mapVerts_edges_comp]; rfl
      rw [isForest_of_edges_eq hedges]
      exact isForest_mapVerts_of_inj_any (fun _ _ h => by omega) hFout
    | @insert b D' hb ih =>
      exact remark_4_2_step hG hout hFin D' b hb ih
  -- Specialize to `D = allBlocks`, where every vertex `v < G.n` is expanded.
  let allBlocks := (Finset.range G.n).image φ
  have hall := hstep allBlocks
  have hedges_id : (G.mapVerts fun v => if φ v ∈ allBlocks then v else G.n + φ v).edges =
      G.edges := by
    simp only [mapVerts]
    conv_rhs => rw [← List.map_id G.edges]
    apply List.map_congr_left
    intro e he
    have ⟨h1, h2, _⟩ := hG e he
    have hm1 : φ e.1 ∈ allBlocks := Finset.mem_image_of_mem φ (Finset.mem_range.mpr h1)
    have hm2 : φ e.2 ∈ allBlocks := Finset.mem_image_of_mem φ (Finset.mem_range.mpr h2)
    simp [hm1, hm2]
  rw [isForest_of_edges_eq hedges_id] at hall
  intro u steps hc
  refine hall u steps ⟨?_, hc.2⟩
  have hwalk : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
      G.IsWalk (E_in ∪ E_out) a st b →
      G.IsWalk ((⋃ c ∈ allBlocks,
        E_in ∩ G.edgesInside ((Finset.range G.n).filter fun v => φ v = c)) ∪ E_out) a st b := by
    intro a b st hw
    induction hw with
    | nil a => exact .nil a
    | @cons x y z e _ he hj _ ih =>
      refine .cons ?_ hj ih
      rcases he with hein | heout
      · refine Or.inl ?_
        have ⟨hxlt, hylt, _⟩ := hj.endpoints_lt hG
        have hφeq : φ x = φ y := (inFibre_of_joins hj).mp (hin e hein)
        refine Set.mem_iUnion.mpr ⟨φ x, Set.mem_iUnion.mpr
          ⟨Finset.mem_image_of_mem φ (Finset.mem_range.mpr hxlt), hein, ?_⟩⟩
        rw [mem_edgesInside, isInside_of_joins hj]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, hφeq.symm⟩⟩
      · exact Or.inr heout
  exact hwalk hc.1

/-- **Remark 4.2** (explicit block-family form): given a pairwise disjoint family of blocks
`blocks` with a block-id map `φ` constant on each block and separating distinct blocks, internal
forests `E_in b ⊆ G.edgesInside b`, and a contracted between-block forest `E_out`, their union is
a forest in `G`. -/
theorem remark_4_2_blocks {G : Multigraph} (hG : G.IsValid)
    {blocks : Finset (Finset ℕ)} {φ : ℕ → ℕ}
    (hconst : ∀ b ∈ blocks, ∀ u ∈ b, ∀ v ∈ b, φ u = φ v)
    (hsep : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → ∀ u ∈ b₁, ∀ v ∈ b₂, φ u ≠ φ v)
    {E_in : Finset ℕ → Set ℕ} {E_out : Set ℕ}
    (hEin_sub : ∀ b ∈ blocks, E_in b ⊆ G.edgesInside b)
    (hEin_forest : ∀ b ∈ blocks, G.IsForest (E_in b))
    (hout : ∀ j ∈ E_out, ¬ G.InFibre φ j)
    (hFout : (G.mapVerts φ).IsForest E_out) :
    G.IsForest ((⋃ b ∈ blocks, E_in b) ∪ E_out) := by
  refine remark_4_2 hG hout ?_ ?_ hFout
  · intro j hj
    simp only [Set.mem_iUnion] at hj
    obtain ⟨b, hb, hj_in⟩ := hj
    obtain ⟨e, he, h1, h2⟩ := isInside_iff.mp (hEin_sub b hb hj_in)
    exact inFibre_iff.mpr ⟨e, he, hconst b hb e.1 h1 e.2 h2⟩
  · intro c
    by_cases hex : ∃ b ∈ blocks, ∃ v ∈ b, φ v = c
    · obtain ⟨b, hb, v₀, hv₀, hφv₀⟩ := hex
      refine (hEin_forest b hb).mono ?_
      intro j hj
      obtain ⟨hju, hjfib⟩ := hj
      simp only [Set.mem_iUnion] at hju
      obtain ⟨b', hb', hjb'⟩ := hju
      obtain ⟨e, he, h1, _⟩ := isInside_iff.mp (hEin_sub b' hb' hjb')
      obtain ⟨e', he', hf1, _⟩ := isInside_iff.mp hjfib
      rw [he] at he'; cases he'
      have hφe1 : φ e.1 = c := (Finset.mem_filter.mp hf1).2
      have hb_eq : b' = b := by
        by_contra hne
        exact hsep b' hb' b hb hne e.1 h1 v₀ hv₀ (hφe1.trans hφv₀.symm)
      subst hb_eq
      exact hjb'
    · push Not at hex
      have hempty : (⋃ b ∈ blocks, E_in b) ∩
          G.edgesInside ((Finset.range G.n).filter fun v => φ v = c) = ∅ := by
        ext j
        simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_edgesInside, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro ⟨b, hb, hjb⟩ hjfib
        obtain ⟨e, he, h1, _⟩ := isInside_iff.mp (hEin_sub b hb hjb)
        obtain ⟨e', he', hf1, _⟩ := isInside_iff.mp hjfib
        rw [he] at he'; cases he'
        exact hex b hb e.1 h1 (Finset.mem_filter.mp hf1).2
      rw [hempty]
      exact isForest_empty G

end Multigraph

end Arboricity
