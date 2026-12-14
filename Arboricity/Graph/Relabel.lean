module

public import Arboricity.Graph.Sets
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Relabeling, contraction maps, and subgraphs

This file defines vertex maps (`mapVerts`, `contractMap`), edge-set and sub-multigraph notions for
induced subgraphs and vertex deletion (`edgesInside`, `edgesOff`, `keepEdges`, `inducedSubgraph`,
`deleteVerts`), and proves the basic facts about walks and forests under vertex maps and edge
renumbering:

* a walk in `G.mapVerts φ` lifts to a walk in `G` whenever every interior vertex of the walk has at
  most one preimage in `{0, …, G.n - 1}` (used in Lemma 2.3);
* an injective vertex map preserves forests in both directions;
* deleting edges and renumbering the remaining ones preserves forests (and `keepEdges` preserves
  forests in both directions when `keep` has no duplicate indices);
* `inducedSubgraph` and `deleteVerts` preserve `inducedEdges` and violating sets on vertex subsets
  inside `V'` or outside `A` (used in Section 6).
-/

@[expose] public section

namespace Arboricity

namespace Multigraph

/-! ### Vertex maps and contractions -/

/-- Relabel or contract the vertices of `G` by `φ : ℕ → ℕ`. Edge `j` keeps its number and joins
`φ u` and `φ v`. The vertex bound `n` is the smallest `ℕ` strictly larger than `φ v` for every
`v < G.n` (and `0` when `G.n = 0`). -/
def mapVerts (G : Multigraph) (φ : ℕ → ℕ) : Multigraph where
  n := (Finset.range G.n).sup (fun v => φ v + 1)
  edges := G.edges.map fun e => (φ e.1, φ e.2)

/-- The vertex map that sends every vertex of `S` to `vS` and leaves every other vertex fixed. -/
def contractMap (S : Finset ℕ) (vS : ℕ) (v : ℕ) : ℕ :=
  if v ∈ S then vS else v

/-- Edge `j` is an edge of `G` whose two endpoints map to the same vertex under `φ` (it lies inside
a fibre of `φ`). -/
def InFibre (G : Multigraph) (φ : ℕ → ℕ) (j : ℕ) : Prop :=
  (G.edges[j]?.any fun e => decide (φ e.1 = φ e.2)) = true

instance (G : Multigraph) (φ : ℕ → ℕ) : DecidablePred (G.InFibre φ) := fun _ => by
  unfold InFibre; infer_instance

/-! ### Edge sets and sub-multigraphs -/

/-- The edge set of the induced subgraph `G[S]`, keeping edge numbers of `G`. -/
def edgesInside (G : Multigraph) (S : Finset ℕ) : Set ℕ :=
  {j | G.IsInside S j}

/-- The edge set of `G - A`, keeping edge numbers of `G`. -/
def edgesOff (G : Multigraph) (A : Finset ℕ) : Set ℕ :=
  {j | j < G.m ∧ ¬ G.IsMeeting A j}

/-- Keep the edges of `G` at the indices listed in `keep`, in that order, with the same vertex
bound `G.n`. -/
def keepEdges (G : Multigraph) (keep : List ℕ) : Multigraph where
  n := G.n
  edges := keep.filterMap fun j => G.edges[j]?

/-- The induced subgraph `G[V']` as a multigraph with the same vertex bound `G.n` and edges in
input order. -/
def inducedSubgraph (G : Multigraph) (V' : Finset ℕ) : Multigraph :=
  G.keepEdges ((List.range G.m).filter fun j => decide (G.IsInside V' j))

/-- The subgraph `G - A` as a multigraph with the same vertex bound `G.n` and edges in input
order. -/
def deleteVerts (G : Multigraph) (A : Finset ℕ) : Multigraph :=
  G.keepEdges ((List.range G.m).filter fun j => decide (¬ G.IsMeeting A j))

end Multigraph

end Arboricity

public section

namespace Arboricity

namespace Multigraph

/-! ### Basic properties of `IsInside`, `IsMeeting`, `InFibre`, `edgesInside`, `edgesOff` -/

theorem isInside_iff {G : Multigraph} {S : Finset ℕ} {j : ℕ} :
    G.IsInside S j ↔ ∃ e, G.edges[j]? = some e ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  unfold IsInside
  cases h : G.edges[j]? with
  | none => simp
  | some e => simp

theorem isMeeting_iff {G : Multigraph} {S : Finset ℕ} {j : ℕ} :
    G.IsMeeting S j ↔ ∃ e, G.edges[j]? = some e ∧ (e.1 ∈ S ∨ e.2 ∈ S) := by
  unfold IsMeeting
  cases h : G.edges[j]? with
  | none => simp
  | some e => simp

theorem inFibre_iff {G : Multigraph} {φ : ℕ → ℕ} {j : ℕ} :
    G.InFibre φ j ↔ ∃ e, G.edges[j]? = some e ∧ φ e.1 = φ e.2 := by
  unfold InFibre
  cases h : G.edges[j]? with
  | none => simp
  | some e => simp

theorem IsInside.lt_m {G : Multigraph} {S : Finset ℕ} {j : ℕ} (h : G.IsInside S j) :
    j < G.m := by
  obtain ⟨e, he, _⟩ := isInside_iff.mp h
  exact (List.getElem?_eq_some_iff.mp he).1

theorem IsMeeting.lt_m {G : Multigraph} {S : Finset ℕ} {j : ℕ} (h : G.IsMeeting S j) :
    j < G.m := by
  obtain ⟨e, he, _⟩ := isMeeting_iff.mp h
  exact (List.getElem?_eq_some_iff.mp he).1

theorem Joins.lt_m {G : Multigraph} {j u v : ℕ} (h : G.Joins j u v) : j < G.m := by
  rcases h with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1

theorem Joins.symm {G : Multigraph} {j u v : ℕ} (h : G.Joins j u v) : G.Joins j v u :=
  Or.symm h

theorem Joins.endpoints_lt {G : Multigraph} (hG : G.IsValid) {j u v : ℕ} (h : G.Joins j u v) :
    u < G.n ∧ v < G.n ∧ u ≠ v := by
  rcases h with h | h
  · exact hG _ (List.mem_of_getElem? h)
  · have ⟨hv, hu, hne⟩ := hG _ (List.mem_of_getElem? h)
    exact ⟨hu, hv, hne.symm⟩

theorem IsValid.not_joins_self {G : Multigraph} (hG : G.IsValid) {j v : ℕ} :
    ¬ G.Joins j v v := fun h => (h.endpoints_lt hG).2.2 rfl

theorem isInside_of_joins {G : Multigraph} {S : Finset ℕ} {j u v : ℕ}
    (hj : G.Joins j u v) : G.IsInside S j ↔ u ∈ S ∧ v ∈ S := by
  rw [isInside_iff]
  rcases hj with h | h
  · constructor
    · rintro ⟨e, he, h1, h2⟩
      rw [h] at he; cases he; exact ⟨h1, h2⟩
    · rintro ⟨hu, hv⟩; exact ⟨(u, v), h, hu, hv⟩
  · constructor
    · rintro ⟨e, he, h1, h2⟩
      rw [h] at he; cases he; exact ⟨h2, h1⟩
    · rintro ⟨hu, hv⟩; exact ⟨(v, u), h, hv, hu⟩

theorem isMeeting_of_joins {G : Multigraph} {S : Finset ℕ} {j u v : ℕ}
    (hj : G.Joins j u v) : G.IsMeeting S j ↔ u ∈ S ∨ v ∈ S := by
  rw [isMeeting_iff]
  rcases hj with h | h
  · constructor
    · rintro ⟨e, he, h1⟩
      rw [h] at he; cases he; exact h1
    · intro huv; exact ⟨(u, v), h, huv⟩
  · constructor
    · rintro ⟨e, he, h1⟩
      rw [h] at he; cases he; exact h1.symm
    · intro huv; exact ⟨(v, u), h, huv.symm⟩

theorem inFibre_of_joins {G : Multigraph} {φ : ℕ → ℕ} {j u v : ℕ}
    (hj : G.Joins j u v) : G.InFibre φ j ↔ φ u = φ v := by
  rw [inFibre_iff]
  rcases hj with h | h
  · constructor
    · rintro ⟨e, he, h1⟩; rw [h] at he; cases he; exact h1
    · intro huv; exact ⟨(u, v), h, huv⟩
  · constructor
    · rintro ⟨e, he, h1⟩; rw [h] at he; cases he; exact h1.symm
    · intro huv; exact ⟨(v, u), h, huv.symm⟩

theorem inFibre_contractMap_iff {G : Multigraph} (hG : G.IsValid) {S : Finset ℕ} {vS : ℕ}
    (hvS : vS < G.n → vS ∈ S) {j : ℕ} :
    G.InFibre (contractMap S vS) j ↔ G.IsInside S j := by
  rw [inFibre_iff, isInside_iff]
  constructor
  · rintro ⟨e, he, hφ⟩
    have ⟨h1, h2, hne⟩ := hG e (List.mem_of_getElem? he)
    refine ⟨e, he, ?_⟩
    unfold contractMap at hφ
    by_cases he1 : e.1 ∈ S <;> by_cases he2 : e.2 ∈ S
    · exact ⟨he1, he2⟩
    · simp only [he1, he2, ↓reduceIte] at hφ
      exact absurd (hvS (hφ ▸ h2)) (hφ ▸ he2)
    · simp only [he1, he2, ↓reduceIte] at hφ
      exact absurd (hvS (hφ ▸ h1)) (hφ ▸ he1)
    · simp only [he1, he2, ↓reduceIte] at hφ
      exact absurd hφ hne
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨e, he, by simp [contractMap, h1, h2]⟩

@[simp]
theorem mem_edgesInside {G : Multigraph} {S : Finset ℕ} {j : ℕ} :
    j ∈ G.edgesInside S ↔ G.IsInside S j :=
  Iff.rfl

@[simp]
theorem mem_edgesOff {G : Multigraph} {A : Finset ℕ} {j : ℕ} :
    j ∈ G.edgesOff A ↔ j < G.m ∧ ¬ G.IsMeeting A j :=
  Iff.rfl

theorem edgesOff_eq_edgesInside_sdiff {G : Multigraph} (hG : G.IsValid) (A : Finset ℕ) :
    G.edgesOff A = G.edgesInside (Finset.range G.n \ A) := by
  ext j
  simp only [mem_edgesOff, mem_edgesInside, isInside_iff, isMeeting_iff, Finset.mem_sdiff,
    Finset.mem_range]
  constructor
  · rintro ⟨hj, hnot⟩
    have he : G.edges[j]? = some G.edges[j] := List.getElem?_eq_getElem hj
    have ⟨h1, h2, _⟩ := hG _ (List.getElem_mem hj)
    refine ⟨G.edges[j], he, ⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
    · intro hA; exact hnot ⟨G.edges[j], he, Or.inl hA⟩
    · intro hA; exact hnot ⟨G.edges[j], he, Or.inr hA⟩
  · rintro ⟨e, he, ⟨_, h1⟩, ⟨_, h2⟩⟩
    refine ⟨(List.getElem?_eq_some_iff.mp he).1, ?_⟩
    rintro ⟨e', he', hA | hA⟩
    · rw [he] at he'; cases he'; exact h1 hA
    · rw [he] at he'; cases he'; exact h2 hA

/-! ### Invariance under changing `n` -/

theorem joins_of_edges_eq {G₁ G₂ : Multigraph} (h : G₁.edges = G₂.edges) {j u v : ℕ} :
    G₁.Joins j u v ↔ G₂.Joins j u v := by
  simp only [Joins, h]

theorem isWalk_of_edges_eq {G₁ G₂ : Multigraph} (h : G₁.edges = G₂.edges) {F : Set ℕ}
    {u v : ℕ} {steps : List (ℕ × ℕ)} :
    G₁.IsWalk F u steps v ↔ G₂.IsWalk F u steps v := by
  constructor <;> intro hw
  · induction hw with
    | nil u => exact .nil u
    | cons he hj _ ih => exact .cons he ((joins_of_edges_eq h).mp hj) ih
  · induction hw with
    | nil u => exact .nil u
    | cons he hj _ ih => exact .cons he ((joins_of_edges_eq h).mpr hj) ih

theorem isCycle_of_edges_eq {G₁ G₂ : Multigraph} (h : G₁.edges = G₂.edges) {F : Set ℕ}
    {u : ℕ} {steps : List (ℕ × ℕ)} :
    G₁.IsCycle F u steps ↔ G₂.IsCycle F u steps := by
  simp only [IsCycle, isWalk_of_edges_eq h]

theorem isForest_of_edges_eq {G₁ G₂ : Multigraph} (h : G₁.edges = G₂.edges) {F : Set ℕ} :
    G₁.IsForest F ↔ G₂.IsForest F := by
  simp only [IsForest, isCycle_of_edges_eq h]

/-! ### Properties of `mapVerts` -/

@[simp]
theorem mapVerts_m (G : Multigraph) (φ : ℕ → ℕ) : (G.mapVerts φ).m = G.m := by
  simp [mapVerts, m]

theorem mapVerts_apply_lt (G : Multigraph) (φ : ℕ → ℕ) {v : ℕ} (hv : v < G.n) :
    φ v < (G.mapVerts φ).n := by
  have hle : φ v + 1 ≤ (Finset.range G.n).sup (fun v => φ v + 1) :=
    Finset.le_sup (f := fun v => φ v + 1) (Finset.mem_range.mpr hv)
  exact Nat.lt_of_succ_le hle

theorem mapVerts_n_le (G : Multigraph) (φ : ℕ → ℕ) {n' : ℕ} (h : ∀ v < G.n, φ v < n') :
    (G.mapVerts φ).n ≤ n' := by
  unfold mapVerts
  dsimp only
  apply Finset.sup_le
  intro v hv
  exact h v (Finset.mem_range.mp hv)

@[simp]
theorem mapVerts_id (G : Multigraph) : G.mapVerts id = G := by
  cases G with | mk n edges =>
  simp only [mapVerts, id_eq, Prod.mk.eta, List.map_id', mk.injEq, and_true]
  apply le_antisymm
  · exact Finset.sup_le fun v hv => Finset.mem_range.mp hv
  · cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      exact Finset.le_sup (f := fun v => v + 1) (Finset.mem_range.mpr (Nat.lt_succ_self k))

theorem mapVerts_edges_comp (G : Multigraph) (φ ψ : ℕ → ℕ) :
    ((G.mapVerts φ).mapVerts ψ).edges = (G.mapVerts (ψ ∘ φ)).edges := by
  simp [mapVerts, List.map_map, Function.comp_def]

theorem mapVerts_isValid {G : Multigraph} (hG : G.IsValid) {φ : ℕ → ℕ}
    (hloop : ∀ e ∈ G.edges, φ e.1 ≠ φ e.2) : (G.mapVerts φ).IsValid := by
  intro e' he'
  simp only [mapVerts, List.mem_map] at he'
  obtain ⟨e, he, rfl⟩ := he'
  have ⟨h1, h2, _⟩ := hG e he
  exact ⟨G.mapVerts_apply_lt φ h1, G.mapVerts_apply_lt φ h2, hloop e he⟩

theorem mapVerts_joins_of_joins {G : Multigraph} {φ : ℕ → ℕ} {j u v : ℕ}
    (h : G.Joins j u v) : (G.mapVerts φ).Joins j (φ u) (φ v) := by
  unfold Joins mapVerts at *
  simp only [List.getElem?_map]
  rcases h with h | h <;> simp [h]

theorem mapVerts_joins_iff {G : Multigraph} {φ : ℕ → ℕ} {j u' v' : ℕ} :
    (G.mapVerts φ).Joins j u' v' ↔
      ∃ u v, G.Joins j u v ∧ φ u = u' ∧ φ v = v' := by
  constructor
  · intro h
    unfold Joins mapVerts at h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨a, b⟩, hab, heq⟩ | ⟨⟨a, b⟩, hab, heq⟩
    · cases heq
      exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · cases heq
      exact ⟨b, a, Or.inr hab, rfl, rfl⟩
  · rintro ⟨u, v, hj, rfl, rfl⟩
    exact mapVerts_joins_of_joins hj

theorem mapVerts_not_joins_self {G : Multigraph} {φ : ℕ → ℕ} {j w : ℕ}
    (hnot : ¬ G.InFibre φ j) : ¬ (G.mapVerts φ).Joins j w w := by
  intro hj
  obtain ⟨u, v, huv, hu, hv⟩ := mapVerts_joins_iff.mp hj
  exact hnot ((inFibre_of_joins huv).mpr (hu.trans hv.symm))

theorem isWalk_mapVerts {G : Multigraph} {φ : ℕ → ℕ} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    (G.mapVerts φ).IsWalk F (φ u) (steps.map fun p => (p.1, φ p.2)) (φ v) := by
  induction hw with
  | nil u => exact .nil (φ u)
  | cons he hj _ ih => exact .cons he (mapVerts_joins_of_joins hj) ih

/-- Lift a nonempty walk of `G.mapVerts φ` to a walk of `G` when every interior vertex of the walk
has at most one preimage under `φ` in `{0, …, G.n - 1}`. This is used in Lemma 2.3's proof. -/
theorem lift_walk_mapVerts {G : Multigraph} (hG : G.IsValid) {φ : ℕ → ℕ} {F : Set ℕ}
    {u' v' : ℕ} {steps' : List (ℕ × ℕ)}
    (hw : (G.mapVerts φ).IsWalk F u' steps' v') (hne : steps' ≠ [])
    (huniq : ∀ w' ∈ steps'.dropLast.map Prod.snd,
      ∀ a < G.n, ∀ b < G.n, φ a = w' → φ b = w' → a = b) :
    ∃ x y steps, x < G.n ∧ y < G.n ∧ φ x = u' ∧ φ y = v' ∧
      G.IsWalk F x steps y ∧ steps.map (fun p => (p.1, φ p.2)) = steps' := by
  induction hw with
  | nil _ => exact absurd rfl hne
  | @cons u' w' v' e rest he hj hrest ih =>
    cases rest with
    | nil =>
      cases hrest
      obtain ⟨x, y, hxy, hx, hy⟩ := mapVerts_joins_iff.mp hj
      have ⟨hxlt, hylt, _⟩ := hxy.endpoints_lt hG
      exact ⟨x, y, [(e, y)], hxlt, hylt, hx, hy, .cons he hxy (.nil y), by simp [hy]⟩
    | cons p rest' =>
      have huniq' : ∀ z ∈ (p :: rest').dropLast.map Prod.snd,
          ∀ a < G.n, ∀ b < G.n, φ a = z → φ b = z → a = b := by
        intro z hz
        apply huniq z
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil p rest'), List.map_cons]
        exact List.mem_cons_of_mem _ hz
      obtain ⟨x₁, y, rsteps, hx₁lt, hylt, hx₁, hy, hrwalk, hrmap⟩ :=
        ih (List.cons_ne_nil p rest') huniq'
      obtain ⟨x, z, hxz, hx, hz⟩ := mapVerts_joins_iff.mp hj
      have ⟨hxlt, hzlt, _⟩ := hxz.endpoints_lt hG
      have hw'_mem : w' ∈ ((e, w') :: p :: rest').dropLast.map Prod.snd := by
        simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil p rest')]
      have hzx₁ : z = x₁ := huniq w' hw'_mem z hzlt x₁ hx₁lt hz hx₁
      subst hzx₁
      refine ⟨x, y, (e, z) :: rsteps, hxlt, hylt, hx, hy, .cons he hxz hrwalk, ?_⟩
      simp [hz, hrmap]

private theorem isWalk_snd_lt_n {G : Multigraph} (hG : G.IsValid) {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    ∀ x ∈ steps.map Prod.snd, x < G.n := by
  induction hw with
  | nil _ => simp
  | cons _ hj _ ih =>
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hj.endpoints_lt hG).2.1
    · exact ih x hx

private theorem isWalk_fst_mem {G : Multigraph} {F : Set ℕ} {u v : ℕ}
    {steps : List (ℕ × ℕ)} (hw : G.IsWalk F u steps v) :
    ∀ e ∈ steps.map Prod.fst, e ∈ F := by
  induction hw with
  | nil _ => simp
  | cons he _ _ ih =>
    intro e' he'
    simp only [List.map_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact he
    · exact ih e' he'

private theorem isWalk_map_edges {H G : Multigraph} {FH FG : Set ℕ} {σ : ℕ → ℕ}
    (hmem : ∀ i ∈ FH, σ i ∈ FG)
    (hjoins : ∀ i ∈ FH, ∀ u v, H.Joins i u v → G.Joins (σ i) u v)
    {u v : ℕ} {steps : List (ℕ × ℕ)} (hw : H.IsWalk FH u steps v) :
    G.IsWalk FG u (steps.map fun p => (σ p.1, p.2)) v := by
  induction hw with
  | nil u => exact .nil u
  | cons he hj _ ih => exact .cons (hmem _ he) (hjoins _ he _ _ hj) ih

/-- If `φ` is injective on `{0, …, G.n - 1}`, then `G.mapVerts φ` has the same forests as `G`. -/
theorem isForest_mapVerts_iff_of_injOn {G : Multigraph} (hG : G.IsValid) {φ : ℕ → ℕ}
    (hinj : Set.InjOn φ {v | v < G.n}) {F : Set ℕ} :
    (G.mapVerts φ).IsForest F ↔ G.IsForest F := by
  constructor
  · intro hF' u steps hc
    refine hF' (φ u) (steps.map fun p => (p.1, φ p.2)) ⟨isWalk_mapVerts hc.1, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using hc.2.1
    · rw [List.map_map]
      have hsub := isWalk_snd_lt_n hG hc.1
      have hmap : (steps.map Prod.snd).map φ = steps.map (Prod.snd ∘ fun p => (p.1, φ p.2)) := by
        simp [List.map_map, Function.comp_def]
      rw [← hmap]
      exact hc.2.2.map_on fun a ha b hb hab => hinj (hsub a ha) (hsub b hb) hab
  · intro hF u' steps' hc'
    have hne : steps' ≠ [] := by
      intro hnil
      have h2 := hc'.2.1
      simp [hnil] at h2
    obtain ⟨x, y, steps, hxlt, hylt, hx, hy, hwalk, hmap⟩ :=
      lift_walk_mapVerts hG hc'.1 hne fun _ _ a ha b hb hfa hfb => hinj ha hb (hfa.trans hfb.symm)
    have hxy : x = y := hinj hxlt hylt (hx.trans hy.symm)
    subst hxy
    refine hF x steps ⟨hwalk, ?_, ?_⟩
    · have hf : steps.map Prod.fst = steps'.map Prod.fst := by
        rw [← hmap, List.map_map]; rfl
      rw [hf]; exact hc'.2.1
    · have hs : (steps.map Prod.snd).map φ = steps'.map Prod.snd := by
        rw [← hmap, List.map_map, List.map_map]; rfl
      have hnd : ((steps.map Prod.snd).map φ).Nodup := hs ▸ hc'.2.2
      exact List.Nodup.of_map φ hnd

/-- An injective vertex map preserves forests in both directions. -/
theorem isForest_mapVerts_iff_of_inj {G : Multigraph} (hG : G.IsValid) {φ : ℕ → ℕ}
    (hinj : Function.Injective φ) {F : Set ℕ} :
    (G.mapVerts φ).IsForest F ↔ G.IsForest F :=
  isForest_mapVerts_iff_of_injOn hG (hinj.injOn)

/-! ### Edge renumbering, sublists, `keepEdges`, `inducedSubgraph`, and `deleteVerts` -/

/-- An injective edge-preserving map from `H` to `G` pulls forests back from `G` to `H`. -/
theorem isForest_of_edgeMap {H G : Multigraph} {FH FG : Set ℕ} {σ : ℕ → ℕ}
    (hinj : Set.InjOn σ FH)
    (hmem : ∀ i ∈ FH, σ i ∈ FG)
    (hjoins : ∀ i ∈ FH, ∀ u v, H.Joins i u v → G.Joins (σ i) u v)
    (hG : G.IsForest FG) :
    H.IsForest FH := by
  intro u steps hc
  have hwalk := isWalk_map_edges hmem hjoins hc.1
  have hsub := isWalk_fst_mem hc.1
  refine hG u (steps.map fun p => (σ p.1, p.2)) ⟨hwalk, ?_, ?_⟩
  · have hfs : ((steps.map fun p => (σ p.1, p.2)).map Prod.fst).toFinset =
        (steps.map Prod.fst).toFinset.image σ := by
      ext x
      simp [List.map_map, Function.comp_def]
    rw [hfs, Finset.card_image_of_injOn]
    · exact hc.2.1
    · intro a ha b hb hab
      exact hinj (hsub a (List.mem_toFinset.mp ha)) (hsub b (List.mem_toFinset.mp hb)) hab
  · simpa [List.map_map, Function.comp_def] using hc.2.2

theorem keepEdges_edges_eq_map {G : Multigraph} {keep : List ℕ}
    (hkeep : ∀ j ∈ keep, j < G.m) :
    (G.keepEdges keep).edges = keep.attach.map fun ⟨j, hj⟩ => G.edges[j]'(hkeep j hj) := by
  unfold keepEdges
  induction keep with
  | nil => simp
  | cons a l ih =>
    have ha : a < G.m := hkeep a List.mem_cons_self
    have hl : ∀ j ∈ l, j < G.m := fun j hj => hkeep j (List.mem_cons_of_mem a hj)
    simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.attach_cons, List.map_cons,
      List.map_map]
    congr 1
    simpa [Function.comp_def] using ih hl

theorem keepEdges_m {G : Multigraph} {keep : List ℕ} (hkeep : ∀ j ∈ keep, j < G.m) :
    (G.keepEdges keep).m = keep.length := by
  unfold m
  rw [keepEdges_edges_eq_map hkeep]
  simp

theorem keepEdges_getElem? {G : Multigraph} {keep : List ℕ} (hkeep : ∀ j ∈ keep, j < G.m)
    {i : ℕ} (hi : i < keep.length) :
    (G.keepEdges keep).edges[i]? = G.edges[keep[i]]? := by
  rw [keepEdges_edges_eq_map hkeep]
  have hi' : i < (keep.attach.map fun ⟨j, hj⟩ => G.edges[j]'(hkeep j hj)).length := by simpa
  rw [List.getElem?_eq_getElem hi', List.getElem_map, List.getElem_attach]
  exact (List.getElem?_eq_getElem (hkeep _ (List.getElem_mem hi))).symm

theorem keepEdges_joins_iff {G : Multigraph} {keep : List ℕ} (hkeep : ∀ j ∈ keep, j < G.m)
    {i u v : ℕ} :
    (G.keepEdges keep).Joins i u v ↔ ∃ hi : i < keep.length, G.Joins keep[i] u v := by
  by_cases hi : i < keep.length
  · simp only [Joins, keepEdges_getElem? hkeep hi, hi, exists_true_left]
  · have hnone : (G.keepEdges keep).edges[i]? = none := by
      apply List.getElem?_eq_none
      rw [← m, keepEdges_m hkeep]
      omega
    simp [Joins, hnone, hi]

theorem keepEdges_isValid {G : Multigraph} (hG : G.IsValid) (keep : List ℕ) :
    (G.keepEdges keep).IsValid := by
  intro e he
  unfold keepEdges at he
  simp only [List.mem_filterMap] at he
  obtain ⟨j, _, hj⟩ := he
  exact hG e (List.mem_of_getElem? hj)

/-- Deleting edges and renumbering the remaining ones via `keep` (without duplicates) preserves
forests in both directions. -/
theorem isForest_keepEdges_iff {G : Multigraph} {keep : List ℕ}
    (hkeep : ∀ j ∈ keep, j < G.m) (hnodup : keep.Nodup) {FH : Set ℕ} :
    (G.keepEdges keep).IsForest FH ↔
      G.IsForest {j | ∃ (i : ℕ) (hi : i < keep.length), i ∈ FH ∧ keep[i] = j} := by
  constructor
  · intro hFH
    let σ : ℕ → ℕ := fun j => keep.idxOf j
    refine isForest_of_edgeMap (σ := σ) ?_ ?_ ?_ hFH
    · rintro j₁ ⟨i₁, hi₁, _, rfl⟩ j₂ ⟨i₂, hi₂, _, rfl⟩ heq
      simp only [σ, hnodup.idxOf_getElem] at heq
      subst heq; rfl
    · rintro j ⟨i, hi, hiFH, rfl⟩
      simp only [σ, hnodup.idxOf_getElem]
      exact hiFH
    · rintro j ⟨i, hi, _, rfl⟩ u v hj
      simp only [σ, hnodup.idxOf_getElem]
      exact (keepEdges_joins_iff hkeep).mpr ⟨hi, hj⟩
  · intro hFG
    have h := isForest_of_edgeMap (H := G.keepEdges keep) (G := G)
        (FH := FH ∩ {i | i < keep.length})
        (FG := {j | ∃ (i : ℕ) (hi : i < keep.length), i ∈ FH ∧ keep[i] = j})
        (σ := fun i => keep[i]?.getD G.m) ?_ ?_ ?_ hFG
    · intro u steps hc
      refine h u steps ⟨?_, hc.2⟩
      have hwalk : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
          (G.keepEdges keep).IsWalk FH a st b →
          (G.keepEdges keep).IsWalk (FH ∩ {i | i < keep.length}) a st b := by
        intro a b st hw
        induction hw with
        | nil a => exact .nil a
        | cons he hj _ ih =>
          exact .cons ⟨he, ((keepEdges_joins_iff hkeep).mp hj).1⟩ hj ih
      exact hwalk hc.1
    · rintro i₁ ⟨_, hi₁⟩ i₂ ⟨_, hi₂⟩ heq
      simp only [Set.mem_ofPred_eq] at hi₁ hi₂
      simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff hnodup).mp heq
    · rintro i ⟨hiFH, hi⟩
      simp only [Set.mem_ofPred_eq] at hi
      exact ⟨i, hi, hiFH, by simp [List.getElem?_eq_getElem hi]⟩
    · rintro i ⟨_, hi⟩ u v hj
      simp only [Set.mem_ofPred_eq] at hi
      simp only [List.getElem?_eq_getElem hi, Option.getD_some]
      exact ((keepEdges_joins_iff hkeep).mp hj).2

/-- Any edge sublist of a forest is a forest. -/
theorem isForest_of_sublist {H G : Multigraph} (hsub : H.edges.Sublist G.edges)
    (hG : G.IsForest Set.univ) : H.IsForest Set.univ := by
  have hkeep : ∃ keep : List ℕ, (∀ j ∈ keep, j < G.m) ∧ keep.Nodup ∧
      (G.keepEdges keep).edges = H.edges := by
    have aux : ∀ {l₁ l₂ : List (ℕ × ℕ)}, l₁.Sublist l₂ →
        ∃ keep : List ℕ, (∀ j ∈ keep, j < l₂.length) ∧ keep.Nodup ∧
          keep.filterMap (fun j => l₂[j]?) = l₁ := by
      intro l₁ l₂ hs
      induction hs with
      | slnil => exact ⟨[], by simp, List.nodup_nil, rfl⟩
      | cons a _ ih =>
        obtain ⟨keep, hk, hnd, heq⟩ := ih
        refine ⟨keep.map (· + 1), ?_, hnd.map (fun _ _ h => Nat.succ.inj h), ?_⟩
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
          exact Nat.succ_lt_succ (hk i hi)
        · rw [List.filterMap_map]
          simpa [Function.comp_def] using heq
      | cons_cons a _ ih =>
        obtain ⟨keep, hk, hnd, heq⟩ := ih
        refine ⟨0 :: keep.map (· + 1), ?_, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact Nat.zero_lt_succ _
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
            exact Nat.succ_lt_succ (hk i hi)
        · rw [List.nodup_cons]
          refine ⟨by simp, hnd.map (fun _ _ h => Nat.succ.inj h)⟩
        · simp only [List.filterMap_cons, List.getElem?_cons_zero, List.filterMap_map]
          simpa [Function.comp_def] using heq
    exact aux hsub
  obtain ⟨keep, hk, hnd, heq⟩ := hkeep
  rw [← isForest_of_edges_eq heq, isForest_keepEdges_iff hk hnd]
  intro u steps hc
  refine hG u steps ⟨?_, hc.2⟩
  have hwalk : ∀ {a b : ℕ} {st : List (ℕ × ℕ)} {F : Set ℕ},
      G.IsWalk F a st b → G.IsWalk Set.univ a st b := by
    intro a b st F hw
    induction hw with
    | nil a => exact .nil a
    | cons _ hj _ ih => exact .cons trivial hj ih
  exact hwalk hc.1

/-! ### Induced subgraph `G[V']` and vertex deletion `G - A` -/

private theorem filterMap_range_filter (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) :
    ((List.range l.length).filter fun j => (l[j]?.any p)).filterMap (fun j => l[j]?) =
      l.filter p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    cases hpa : p a with
    | false =>
      simp only [List.getElem?_cons_zero, Option.any_some, hpa, List.filter_cons]
      simpa [Function.comp_def, List.filterMap_map] using ih
    | true =>
      simp only [List.getElem?_cons_zero, Option.any_some, hpa, List.filter_cons]
      simpa [Function.comp_def, List.filterMap_map] using ih

theorem inducedSubgraph_edges (G : Multigraph) (V' : Finset ℕ) :
    (G.inducedSubgraph V').edges = G.edges.filter fun e => decide (e.1 ∈ V' ∧ e.2 ∈ V') := by
  unfold inducedSubgraph keepEdges m IsInside
  simpa [Bool.decide_eq_true] using
    filterMap_range_filter G.edges (fun e => decide (e.1 ∈ V' ∧ e.2 ∈ V'))

theorem deleteVerts_edges (G : Multigraph) (A : Finset ℕ) :
    (G.deleteVerts A).edges = G.edges.filter fun e => decide (¬ (e.1 ∈ A ∨ e.2 ∈ A)) := by
  unfold deleteVerts keepEdges m IsMeeting
  have h : ∀ (l : List (ℕ × ℕ)),
      ((List.range l.length).filter fun j =>
          decide (¬ (l[j]?.any fun e => decide (e.1 ∈ A ∨ e.2 ∈ A)) = true)).filterMap
        (fun j => l[j]?) = l.filter fun e => decide (¬ (e.1 ∈ A ∨ e.2 ∈ A)) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      by_cases ha : a.1 ∈ A ∨ a.2 ∈ A
      · simp only [List.getElem?_cons_zero, Option.any_some, ha, decide_true, not_true_eq_false,
          decide_false, List.filter_cons]
        simpa [Function.comp_def, List.filterMap_map] using ih
      · simp only [List.getElem?_cons_zero, Option.any_some, ha, decide_false, Bool.false_eq_true,
          not_false_eq_true, decide_true, List.filter_cons]
        simpa [Function.comp_def, List.filterMap_map] using ih
  exact h G.edges

theorem inducedEdges_inducedSubgraph {G : Multigraph} {V' S : Finset ℕ} (hS : S ⊆ V') :
    (G.inducedSubgraph V').inducedEdges S = G.inducedEdges S := by
  unfold inducedEdges
  rw [inducedSubgraph_edges, List.countP_filter]
  congr 1
  funext e
  by_cases he : e.1 ∈ S ∧ e.2 ∈ S
  · simp [he, hS he.1, hS he.2]
  · simp [he]

theorem inducedEdges_deleteVerts {G : Multigraph} {A S : Finset ℕ} (hdisj : Disjoint S A) :
    (G.deleteVerts A).inducedEdges S = G.inducedEdges S := by
  unfold inducedEdges
  rw [deleteVerts_edges, List.countP_filter]
  congr 1
  funext e
  by_cases he : e.1 ∈ S ∧ e.2 ∈ S
  · have h1 : e.1 ∉ A := Finset.disjoint_left.mp hdisj he.1
    have h2 : e.2 ∉ A := Finset.disjoint_left.mp hdisj he.2
    simp [he, h1, h2]
  · simp [he]

theorem isViolatingSet_of_inducedSubgraph {G : Multigraph} {V' S : Finset ℕ} {k : ℕ}
    (hS : S ⊆ V') (hv : (G.inducedSubgraph V').IsViolatingSet k S) :
    G.IsViolatingSet k S := by
  refine ⟨hv.1, hv.2.1, ?_⟩
  rw [← inducedEdges_inducedSubgraph hS]
  exact hv.2.2

theorem isViolatingSet_of_deleteVerts {G : Multigraph} {A S : Finset ℕ} {k : ℕ}
    (hdisj : Disjoint S A) (hv : (G.deleteVerts A).IsViolatingSet k S) :
    G.IsViolatingSet k S := by
  refine ⟨hv.1, hv.2.1, ?_⟩
  rw [← inducedEdges_deleteVerts hdisj]
  exact hv.2.2

theorem inducedSubgraph_isValid {G : Multigraph} (hG : G.IsValid) (V' : Finset ℕ) :
    (G.inducedSubgraph V').IsValid :=
  keepEdges_isValid hG _

theorem deleteVerts_isValid {G : Multigraph} (hG : G.IsValid) (A : Finset ℕ) :
    (G.deleteVerts A).IsValid :=
  keepEdges_isValid hG _

/-- Pulling a partial coloring of `G` back along a duplicate-free edge list `keep` gives a partial
coloring of `G.keepEdges keep`. -/
theorem isPartialColoring_keepEdges {G : Multigraph} {keep : List ℕ}
    (hkeep : ∀ j ∈ keep, j < G.m) (hnodup : keep.Nodup) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsPartialColoring k c) :
    (G.keepEdges keep).IsPartialColoring k (fun i => c (keep[i]?.getD G.m)) := by
  refine ⟨fun i hi => ?_, fun col h1 hk => ?_⟩
  · have hi' : i < keep.length := by rwa [keepEdges_m hkeep] at hi
    simp only [List.getElem?_eq_getElem hi', Option.getD_some]
    exact hc.1 _ (hkeep _ (List.getElem_mem hi'))
  · rw [isForest_keepEdges_iff hkeep hnodup]
    intro u steps hcyc
    refine hc.2 col h1 hk u steps ⟨?_, hcyc.2⟩
    have hsub : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
        G.IsWalk {j | ∃ (i : ℕ) (hi : i < keep.length), c (keep[i]?.getD G.m) = col ∧ keep[i] = j}
          a st b → G.IsWalk {j | c j = col} a st b := by
      intro a b st hw
      induction hw with
      | nil a => exact .nil a
      | cons he hj _ ih =>
        obtain ⟨i, hi, hci, rfl⟩ := he
        simp only [List.getElem?_eq_getElem hi, Option.getD_some] at hci
        exact .cons hci hj ih
    exact hsub hcyc.1

/-- Pulling a complete coloring of `G` back along a duplicate-free edge list `keep` gives a
complete coloring of `G.keepEdges keep`. -/
theorem isColoring_keepEdges {G : Multigraph} {keep : List ℕ}
    (hkeep : ∀ j ∈ keep, j < G.m) (hnodup : keep.Nodup) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsColoring k c) :
    (G.keepEdges keep).IsColoring k (fun i => c (keep[i]?.getD G.m)) := by
  refine ⟨isPartialColoring_keepEdges hkeep hnodup hc.1, fun i hi => ?_⟩
  have hi' : i < keep.length := by rwa [keepEdges_m hkeep] at hi
  simp only [List.getElem?_eq_getElem hi', Option.getD_some]
  exact hc.2 _ (hkeep _ (List.getElem_mem hi'))

end Multigraph

end Arboricity
