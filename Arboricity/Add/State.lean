module

public import Arboricity.Graph.Contraction
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# State, input conditions, and postconditions for Section 4

This file formalizes the data and invariants of the recursive procedure in Section 4.1
 for adding a set of vertices `D` to a `k`-colored subgraph `G - D`:

* `State`: the partition of `0, …, G.n - 1` into nonempty blocks via a block-name map `blk`,
  the stored edge sets `stored b` (`I(b)`), and the edge color assignment `col`.
* `ValidState`: the global invariants of `State` (Lemma 4.3(2)): each active block `b` stores
  colored edges inside `b` forming `k` forests on `b`.
* `CallInput` and `CallPre`: a call's old blocks, colored old edges forming `k` forests between
  distinct old blocks, nonempty ordered singleton group `U`, and uncolored new edges inside
  `oldBlocks ∪ U` meeting `U` (Section 4.1 and Lemma 4.3).
* `CallPost`: the output guarantees of a call (Lemma 4.3(1)--(3), the incremental forms of
  Lemma 4.4(1)--(2), and the exact-case invariant of Lemma 4.5).
* `initState` and `topCallInput`: the initial singleton partition and top-level call for a
  nonempty `D`, with `topCall_pre` proving `CallPre` from `G.IsColoringOff k c₀ D`.
-/

@[expose] public section

namespace Arboricity.Add

open Multigraph

/-! ### Global mutable state of the recursive procedure -/

/-- State of the Section 4 procedure: block assignment `blk` on vertices `0, …, G.n - 1`,
stored edge sets `stored b` (`I(b)`), and edge colors `col` (`0` = uncolored). -/
structure State where
  /-- Current block identifier of each vertex `v < G.n`. -/
  blk : ℕ → ℕ
  /-- Stored edge set `I(b)` owned by block `b`. -/
  stored : ℕ → Finset ℕ
  /-- Current color of each edge (`0` means uncolored, `1..k` are colors). -/
  col : ℕ → ℕ

namespace State

/-- The set of original vertices currently in block `b`. -/
def blockVerts (G : Multigraph) (st : State) (b : ℕ) : Finset ℕ :=
  (Finset.range G.n).filter fun v => st.blk v = b

/-- The set of currently active block identifiers (each having nonempty `blockVerts`). -/
def blocks (G : Multigraph) (st : State) : Finset ℕ :=
  (Finset.range G.n).image st.blk

/-- The set of original vertices belonging to blocks in `B`. -/
def regionVerts (G : Multigraph) (st : State) (B : Finset ℕ) : Finset ℕ :=
  B.biUnion (st.blockVerts G)

/-- The union of all stored edge sets `I(b)` over all current blocks `b`. -/
def allStored (G : Multigraph) (st : State) : Finset ℕ :=
  (st.blocks G).biUnion st.stored

/-- Total unfilled forest places across all current blocks:
`∑ b ∈ blocks, (k * (|b| - 1) - |I(b)|)`. -/
def deficit (G : Multigraph) (k : ℕ) (st : State) : ℕ :=
  ∑ b ∈ st.blocks G, (k * ((st.blockVerts G b).card - 1) - (st.stored b).card)

theorem mem_blockVerts_iff {G : Multigraph} {st : State} {b v : ℕ} :
    v ∈ st.blockVerts G b ↔ v < G.n ∧ st.blk v = b := by
  simp [blockVerts]

theorem mem_blocks_iff {G : Multigraph} {st : State} {b : ℕ} :
    b ∈ st.blocks G ↔ ∃ v < G.n, st.blk v = b := by
  simp [blocks]

theorem blockVerts_nonempty_of_mem_blocks {G : Multigraph} {st : State} {b : ℕ}
    (hb : b ∈ st.blocks G) : (st.blockVerts G b).Nonempty := by
  rcases mem_blocks_iff.mp hb with ⟨v, hv, rfl⟩
  exact ⟨v, mem_blockVerts_iff.mpr ⟨hv, rfl⟩⟩

theorem blockVerts_disjoint {G : Multigraph} {st : State} {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (st.blockVerts G b₁) (st.blockVerts G b₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact hne ((mem_blockVerts_iff.mp h1).2.symm.trans (mem_blockVerts_iff.mp h2).2)

theorem mem_regionVerts_iff {G : Multigraph} {st : State} {B : Finset ℕ} {v : ℕ} :
    v ∈ st.regionVerts G B ↔ v < G.n ∧ st.blk v ∈ B := by
  simp only [regionVerts, Finset.mem_biUnion, mem_blockVerts_iff]
  constructor
  · rintro ⟨b, hb, hv, rfl⟩; exact ⟨hv, hb⟩
  · rintro ⟨hv, hmem⟩; exact ⟨st.blk v, hmem, hv, rfl⟩

theorem regionVerts_card {G : Multigraph} {st : State} (B : Finset ℕ) :
    (st.regionVerts G B).card = ∑ b ∈ B, (st.blockVerts G b).card := by
  unfold regionVerts
  apply Finset.card_biUnion
  intro b₁ _ b₂ _ hne
  exact blockVerts_disjoint hne

theorem regionVerts_blocks {G : Multigraph} {st : State} :
    st.regionVerts G (st.blocks G) = Finset.range G.n := by
  ext v
  simp only [mem_regionVerts_iff, mem_blocks_iff, Finset.mem_range]
  exact ⟨fun h => h.1, fun hv => ⟨hv, v, hv, rfl⟩⟩

theorem blocks_card_le_n {G : Multigraph} {st : State} :
    (st.blocks G).card ≤ G.n := by
  calc (st.blocks G).card ≤ (Finset.range G.n).card := Finset.card_image_le
    _ = G.n := Finset.card_range G.n

theorem blocks_nonempty {G : Multigraph} {st : State} (hn : 1 ≤ G.n) :
    (st.blocks G).Nonempty :=
  ⟨st.blk 0, mem_blocks_iff.mpr ⟨0, by omega, rfl⟩⟩

theorem sum_blockVerts_card {G : Multigraph} {st : State} :
    ∑ b ∈ st.blocks G, (st.blockVerts G b).card = G.n := by
  rw [← regionVerts_card, regionVerts_blocks, Finset.card_range]

end State

/-! ### Edge predicates relative to a block map -/

/-- Edge `j` lies inside a set of blocks `B` under block map `blk`: both endpoints lie in blocks
of `B` (Section 4.1). -/
def edgeInsideBlocks (G : Multigraph) (blk : ℕ → ℕ) (B : Finset ℕ) (j : ℕ) : Prop :=
  (G.mapVerts blk).IsInside B j

/-- Edge `j` meets a set of blocks `B` under block map `blk`: at least one endpoint lies in a
block of `B` (Section 4.1). -/
def edgeMeetsBlocks (G : Multigraph) (blk : ℕ → ℕ) (B : Finset ℕ) (j : ℕ) : Prop :=
  (G.mapVerts blk).IsMeeting B j

/-- Edge `j` lies inside a single block `b` under block map `blk`. -/
def edgeInsideBlock (G : Multigraph) (blk : ℕ → ℕ) (b : ℕ) (j : ℕ) : Prop :=
  edgeInsideBlocks G blk {b} j

/-- Edge `j` joins two distinct blocks under block map `blk`. -/
def edgeBetweenBlocks (G : Multigraph) (blk : ℕ → ℕ) (j : ℕ) : Prop :=
  j < G.m ∧ ¬ G.InFibre blk j

instance (G : Multigraph) (blk : ℕ → ℕ) (B : Finset ℕ) :
    DecidablePred (edgeInsideBlocks G blk B) := by
  unfold edgeInsideBlocks; infer_instance

instance (G : Multigraph) (blk : ℕ → ℕ) (B : Finset ℕ) :
    DecidablePred (edgeMeetsBlocks G blk B) := by
  unfold edgeMeetsBlocks; infer_instance

instance (G : Multigraph) (blk : ℕ → ℕ) (b : ℕ) :
    DecidablePred (edgeInsideBlock G blk b) := by
  unfold edgeInsideBlock; infer_instance

instance (G : Multigraph) (blk : ℕ → ℕ) :
    DecidablePred (edgeBetweenBlocks G blk) := by
  unfold edgeBetweenBlocks; infer_instance

theorem mapVerts_getElem? (G : Multigraph) (φ : ℕ → ℕ) (j : ℕ) :
    (G.mapVerts φ).edges[j]? = G.edges[j]?.map fun e => (φ e.1, φ e.2) := by
  simp [mapVerts]

theorem edgeInsideBlocks_iff {G : Multigraph} {blk : ℕ → ℕ} {B : Finset ℕ} {j : ℕ} :
    edgeInsideBlocks G blk B j ↔
      ∃ e, G.edges[j]? = some e ∧ blk e.1 ∈ B ∧ blk e.2 ∈ B := by
  unfold edgeInsideBlocks
  rw [isInside_iff]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    rw [mapVerts_getElem?] at hp
    cases he : G.edges[j]? with
    | none => simp [he] at hp
    | some e =>
      simp only [he, Option.map_some, Option.some.injEq] at hp
      subst hp
      exact ⟨e, rfl, h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨(blk e.1, blk e.2), by rw [mapVerts_getElem?, he]; rfl, h1, h2⟩

theorem edgeMeetsBlocks_iff {G : Multigraph} {blk : ℕ → ℕ} {B : Finset ℕ} {j : ℕ} :
    edgeMeetsBlocks G blk B j ↔
      ∃ e, G.edges[j]? = some e ∧ (blk e.1 ∈ B ∨ blk e.2 ∈ B) := by
  unfold edgeMeetsBlocks
  rw [isMeeting_iff]
  constructor
  · rintro ⟨p, hp, hpB⟩
    rw [mapVerts_getElem?] at hp
    cases he : G.edges[j]? with
    | none => simp [he] at hp
    | some e =>
      simp only [he, Option.map_some, Option.some.injEq] at hp
      subst hp
      exact ⟨e, rfl, hpB⟩
  · rintro ⟨e, he, heB⟩
    exact ⟨(blk e.1, blk e.2), by rw [mapVerts_getElem?, he]; rfl, heB⟩

theorem edgeInsideBlock_iff {G : Multigraph} {blk : ℕ → ℕ} {b j : ℕ} :
    edgeInsideBlock G blk b j ↔
      ∃ e, G.edges[j]? = some e ∧ blk e.1 = b ∧ blk e.2 = b := by
  simp [edgeInsideBlock, edgeInsideBlocks_iff]

theorem edgeBetweenBlocks_iff {G : Multigraph} {blk : ℕ → ℕ} {j : ℕ} :
    edgeBetweenBlocks G blk j ↔
      ∃ e, G.edges[j]? = some e ∧ blk e.1 ≠ blk e.2 := by
  unfold edgeBetweenBlocks
  rw [inFibre_iff]
  constructor
  · rintro ⟨hjm, hnot⟩
    refine ⟨G.edges[j], List.getElem?_eq_getElem hjm, ?_⟩
    intro heq
    exact hnot ⟨G.edges[j], List.getElem?_eq_getElem hjm, heq⟩
  · rintro ⟨e, he, hne⟩
    refine ⟨(List.getElem?_eq_some_iff.mp he).1, ?_⟩
    rintro ⟨e', he', heq⟩
    rw [he] at he'; cases he'
    exact hne heq

theorem edgeInsideBlock_iff_isInside_blockVerts {G : Multigraph} (hG : G.IsValid)
    {st : State} {b j : ℕ} :
    edgeInsideBlock G st.blk b j ↔ G.IsInside (st.blockVerts G b) j := by
  rw [edgeInsideBlock_iff, isInside_iff]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    have hval := hG e (List.mem_of_getElem? he)
    exact ⟨e, he, State.mem_blockVerts_iff.mpr ⟨hval.1, h1⟩,
      State.mem_blockVerts_iff.mpr ⟨hval.2.1, h2⟩⟩
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨e, he, (State.mem_blockVerts_iff.mp h1).2, (State.mem_blockVerts_iff.mp h2).2⟩

theorem edgeInsideBlocks_mono {G : Multigraph} {blk : ℕ → ℕ} {B₁ B₂ : Finset ℕ}
    (hsub : B₁ ⊆ B₂) {j : ℕ} (h : edgeInsideBlocks G blk B₁ j) :
    edgeInsideBlocks G blk B₂ j := by
  rcases edgeInsideBlocks_iff.mp h with ⟨e, he, h1, h2⟩
  exact edgeInsideBlocks_iff.mpr ⟨e, he, hsub h1, hsub h2⟩

/-- Block partition `blk'` coarsens `blk`: vertices in the same block of `blk` stay in the same
block of `blk'` ("blocks only merge"). -/
def Refines (G : Multigraph) (blk blk' : ℕ → ℕ) : Prop :=
  ∀ u < G.n, ∀ v < G.n, blk u = blk v → blk' u = blk' v

theorem Refines.refl (G : Multigraph) (blk : ℕ → ℕ) : Refines G blk blk :=
  fun _ _ _ _ h => h

theorem Refines.trans {G : Multigraph} {b₁ b₂ b₃ : ℕ → ℕ}
    (h12 : Refines G b₁ b₂) (h23 : Refines G b₂ b₃) : Refines G b₁ b₃ :=
  fun u hu v hv h => h23 u hu v hv (h12 u hu v hv h)

/-! ### Global state invariant (`ValidState`) -/

/-- Global invariant of `State` (Section 4.1 and Lemma 4.3(2)):
`blk` partitions `0, …, G.n - 1` into blocks named in `0, …, G.n - 1`, and every block `b` owns
a set `I(b)` of colored edges inside `b` forming `k` forests on `b`. -/
structure ValidState (G : Multigraph) (k : ℕ) (st : State) : Prop where
  blk_lt : ∀ v < G.n, st.blk v < G.n
  stored_empty_of_not_block : ∀ b, b ∉ st.blocks G → st.stored b = ∅
  stored_lt_m : ∀ b ∈ st.blocks G, ∀ j ∈ st.stored b, j < G.m
  stored_colored : ∀ b ∈ st.blocks G, ∀ j ∈ st.stored b, 1 ≤ st.col j ∧ st.col j ≤ k
  stored_inside : ∀ b ∈ st.blocks G, ∀ j ∈ st.stored b, G.IsInside (st.blockVerts G b) j
  stored_forest : ∀ b ∈ st.blocks G, ∀ i, 1 ≤ i → i ≤ k →
    G.IsForest {j | j ∈ st.stored b ∧ st.col j = i}

namespace ValidState

theorem stored_disjoint {G : Multigraph} {k : ℕ} {st : State} (hst : ValidState G k st)
    {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ st.blocks G) (hb₂ : b₂ ∈ st.blocks G) (hne : b₁ ≠ b₂) :
    Disjoint (st.stored b₁) (st.stored b₂) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rcases isInside_iff.mp (hst.stored_inside b₁ hb₁ j h1) with ⟨e₁, he₁, hu₁, _⟩
  rcases isInside_iff.mp (hst.stored_inside b₂ hb₂ j h2) with ⟨e₂, he₂, hu₂, _⟩
  rw [he₁] at he₂
  cases he₂
  exact hne ((State.mem_blockVerts_iff.mp hu₁).2.symm.trans (State.mem_blockVerts_iff.mp hu₂).2)

theorem allStored_card {G : Multigraph} {k : ℕ} {st : State} (hst : ValidState G k st) :
    (st.allStored G).card = ∑ b ∈ st.blocks G, (st.stored b).card := by
  unfold State.allStored
  apply Finset.card_biUnion
  intro b₁ hb₁ b₂ hb₂ hne
  exact hst.stored_disjoint hb₁ hb₂ hne

theorem stored_card_le {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    (hst : ValidState G k st) {b : ℕ} (hb : b ∈ st.blocks G) :
    (st.stored b).card ≤ k * ((st.blockVerts G b).card - 1) := by
  let colorSet : ℕ → Finset ℕ := fun i => (st.stored b).filter fun j => st.col j = i
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) colorSet := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : (Finset.Icc 1 k).biUnion colorSet = st.stored b := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_Icc, colorSet, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hj, _⟩; exact hj
    · intro hj
      have hc := hst.stored_colored b hb j hj
      exact ⟨st.col j, hc, hj, rfl⟩
  have hle : ∀ i ∈ Finset.Icc 1 k, (colorSet i).card ≤ (st.blockVerts G b).card - 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hsub : colorSet i ⊆ G.edgesIn {j | j ∈ st.stored b ∧ st.col j = i} (st.blockVerts G b) := by
      intro j hj
      rw [mem_edgesIn]
      have hj' := Finset.mem_filter.mp hj
      exact ⟨hj', hst.stored_inside b hb j hj'.1⟩
    calc (colorSet i).card
        ≤ (G.edgesIn {j | j ∈ st.stored b ∧ st.col j = i} (st.blockVerts G b)).card :=
          Finset.card_le_card hsub
      _ ≤ (st.blockVerts G b).card - 1 :=
          card_edgesIn_le hG ((hst.stored_forest b hb i hi.1 hi.2).mono Set.inter_subset_left)
            (State.blockVerts_nonempty_of_mem_blocks hb)
  calc (st.stored b).card = ((Finset.Icc 1 k).biUnion colorSet).card := by rw [hbi]
    _ = ∑ i ∈ Finset.Icc 1 k, (colorSet i).card := Finset.card_biUnion hdisj
    _ ≤ ∑ _i ∈ Finset.Icc 1 k, ((st.blockVerts G b).card - 1) := Finset.sum_le_sum hle
    _ = k * ((st.blockVerts G b).card - 1) := by simp [Nat.card_Icc]

theorem stored_singleton_empty {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    (hst : ValidState G k st) {u : ℕ} (hsingle : st.blockVerts G u = {u}) :
    st.stored u = ∅ := by
  by_cases hu : u ∈ st.blocks G
  · have hle := hst.stored_card_le hG hu
    rw [hsingle, Finset.card_singleton] at hle
    exact Finset.card_eq_zero.mp (by omega)
  · exact hst.stored_empty_of_not_block u hu

theorem not_mem_allStored_of_between {G : Multigraph} {k : ℕ} {st : State}
    (hst : ValidState G k st) {j : ℕ} (hbet : edgeBetweenBlocks G st.blk j) :
    j ∉ st.allStored G := by
  intro hmem
  rcases Finset.mem_biUnion.mp hmem with ⟨b, hb, hj⟩
  rcases isInside_iff.mp (hst.stored_inside b hb j hj) with ⟨e, he, hu, hv⟩
  rcases edgeBetweenBlocks_iff.mp hbet with ⟨e', he', hne⟩
  rw [he] at he'
  cases he'
  exact hne ((State.mem_blockVerts_iff.mp hu).2.trans (State.mem_blockVerts_iff.mp hv).2.symm)

theorem stored_eq_all_of_deficit_zero {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    (hst : ValidState G k st) (hdef : st.deficit G k = 0) {b : ℕ} (hb : b ∈ st.blocks G) :
    (st.stored b).card = k * ((st.blockVerts G b).card - 1) := by
  have hzero : k * ((st.blockVerts G b).card - 1) - (st.stored b).card = 0 :=
    (Finset.sum_eq_zero_iff.mp hdef) b hb
  have hle := hst.stored_card_le hG hb
  omega

end ValidState

/-! ### Call inputs, preconditions (`CallPre`), and postconditions (`CallPost`) -/

/-- The arguments passed to one recursive call of Section 4.1. -/
structure CallInput where
  /-- Current old blocks participating in this call (possibly empty). -/
  oldBlocks : Finset ℕ
  /-- Colored old edges between distinct old blocks. -/
  oldEdges : Finset ℕ
  /-- Nonempty ordered group `U` of singleton vertices to add. -/
  U : List ℕ
  /-- Uncolored new edges inside `oldBlocks ∪ U` that meet `U`. -/
  newEdges : Finset ℕ

/-- The active block set `oldBlocks ∪ U` of a call. -/
def CallInput.activeBlocks (inp : CallInput) : Finset ℕ :=
  inp.oldBlocks ∪ inp.U.toFinset

/-- Input conditions of a recursive call (Section 4.1 and Lemma 4.3). -/
structure CallPre (G : Multigraph) (k : ℕ) (st : State) (inp : CallInput) : Prop where
  valid_state : ValidState G k st
  oldBlocks_sub : inp.oldBlocks ⊆ st.blocks G
  U_nonempty : inp.U ≠ []
  U_nodup : inp.U.Nodup
  U_lt_n : ∀ u ∈ inp.U, u < G.n
  U_singleton : ∀ u ∈ inp.U, st.blockVerts G u = {u}
  U_disj_oldBlocks : Disjoint inp.oldBlocks inp.U.toFinset
  oldEdges_lt_m : ∀ j ∈ inp.oldEdges, j < G.m
  oldEdges_colored : ∀ j ∈ inp.oldEdges, 1 ≤ st.col j ∧ st.col j ≤ k
  oldEdges_inside : ∀ j ∈ inp.oldEdges, edgeInsideBlocks G st.blk inp.oldBlocks j
  oldEdges_between : ∀ j ∈ inp.oldEdges, edgeBetweenBlocks G st.blk j
  oldEdges_forest : ∀ i, 1 ≤ i → i ≤ k →
    (G.mapVerts st.blk).IsForest {j | j ∈ inp.oldEdges ∧ st.col j = i}
  newEdges_lt_m : ∀ j ∈ inp.newEdges, j < G.m
  newEdges_uncolored : ∀ j ∈ inp.newEdges, st.col j = 0
  newEdges_inside : ∀ j ∈ inp.newEdges, edgeInsideBlocks G st.blk inp.activeBlocks j
  newEdges_meets_U : ∀ j ∈ inp.newEdges, edgeMeetsBlocks G st.blk inp.U.toFinset j

namespace CallPre

theorem blk_of_mem_U {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {u : ℕ} (hu : u ∈ inp.U) : st.blk u = u := by
  have hmem : u ∈ st.blockVerts G u := by
    rw [hpre.U_singleton u hu]
    exact Finset.mem_singleton_self u
  exact (State.mem_blockVerts_iff.mp hmem).2

theorem blk_eq_of_mem_U {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {u v : ℕ} (hu : u ∈ inp.U) (hv : v < G.n) :
    st.blk v = u ↔ v = u := by
  constructor
  · intro h
    have hmem : v ∈ st.blockVerts G u := State.mem_blockVerts_iff.mpr ⟨hv, h⟩
    rw [hpre.U_singleton u hu] at hmem
    exact Finset.mem_singleton.mp hmem
  · rintro rfl
    exact hpre.blk_of_mem_U hu

theorem U_toFinset_sub_blocks {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : inp.U.toFinset ⊆ st.blocks G := by
  intro u hu
  rw [List.mem_toFinset] at hu
  exact State.mem_blocks_iff.mpr ⟨u, hpre.U_lt_n u hu, hpre.blk_of_mem_U hu⟩

theorem activeBlocks_sub_blocks {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : inp.activeBlocks ⊆ st.blocks G :=
  Finset.union_subset hpre.oldBlocks_sub hpre.U_toFinset_sub_blocks

theorem U_length_pos {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : 1 ≤ inp.U.length :=
  List.length_pos_of_ne_nil hpre.U_nonempty

theorem U_toFinset_card {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : inp.U.toFinset.card = inp.U.length :=
  List.toFinset_card_of_nodup hpre.U_nodup

theorem disj_oldEdges_newEdges {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) : Disjoint inp.oldEdges inp.newEdges := by
  rw [Finset.disjoint_left]
  intro j hold hnew
  have h1 := (hpre.oldEdges_colored j hold).1
  have h0 := hpre.newEdges_uncolored j hnew
  omega

theorem newEdges_between {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {j : ℕ} (hj : j ∈ inp.newEdges) :
    edgeBetweenBlocks G st.blk j := by
  rcases edgeMeetsBlocks_iff.mp (hpre.newEdges_meets_U j hj) with ⟨e, he, huv⟩
  have hval := hG e (List.mem_of_getElem? he)
  rw [edgeBetweenBlocks_iff]
  refine ⟨e, he, ?_⟩
  rcases huv with hu | hv
  · rw [List.mem_toFinset] at hu
    intro heq
    have hu_eq : e.1 = st.blk e.1 := (hpre.blk_eq_of_mem_U hu hval.1).mp rfl
    have hv_eq : e.2 = st.blk e.1 := (hpre.blk_eq_of_mem_U hu hval.2.1).mp heq.symm
    exact hval.2.2 (hu_eq.trans hv_eq.symm)
  · rw [List.mem_toFinset] at hv
    intro heq
    have hv_eq : e.2 = st.blk e.2 := (hpre.blk_eq_of_mem_U hv hval.2.1).mp rfl
    have hu_eq : e.1 = st.blk e.2 := (hpre.blk_eq_of_mem_U hv hval.1).mp heq
    exact hval.2.2 (hu_eq.trans hv_eq.symm)

theorem disj_edges_allStored {G : Multigraph} (hG : G.IsValid) {k : ℕ} {st : State}
    {inp : CallInput} (hpre : CallPre G k st inp) :
    Disjoint (inp.oldEdges ∪ inp.newEdges) (st.allStored G) := by
  rw [Finset.disjoint_left]
  intro j hj
  rcases Finset.mem_union.mp hj with hold | hnew
  · exact hpre.valid_state.not_mem_allStored_of_between (hpre.oldEdges_between j hold)
  · exact hpre.valid_state.not_mem_allStored_of_between (hpre.newEdges_between hG hnew)

theorem oldEdges_not_meets_U {G : Multigraph} {k : ℕ} {st : State} {inp : CallInput}
    (hpre : CallPre G k st inp) {j : ℕ} (hj : j ∈ inp.oldEdges) :
    ¬ edgeMeetsBlocks G st.blk inp.U.toFinset j := by
  intro hmeet
  rcases edgeInsideBlocks_iff.mp (hpre.oldEdges_inside j hj) with ⟨e, he, hu, hv⟩
  rcases edgeMeetsBlocks_iff.mp hmeet with ⟨e', he', hU⟩
  rw [he] at he'
  cases he'
  rcases hU with hu' | hv'
  · exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks hu hu'
  · exact Finset.disjoint_left.mp hpre.U_disj_oldBlocks hv hv'

end CallPre

/-- The resulting blocks of `st'` replacing the active blocks of `inp`. -/
def resultingBlocks (G : Multigraph) (st st' : State) (inp : CallInput) : Finset ℕ :=
  (st.regionVerts G inp.activeBlocks).image st'.blk

/-- Postcondition of a recursive call (Lemma 4.3, Lemma 4.4(1)--(2), and Lemma 4.5).
A call transforms `st` into `st'`, returning `retEdges` and incurring `unfilled` unfilled places. -/
structure CallPost (G : Multigraph) (k t : ℕ) (st : State) (inp : CallInput)
    (st' : State) (retEdges : Finset ℕ) (unfilled : ℕ) : Prop where
  valid_state : ValidState G k st'
  refines : Refines G st.blk st'.blk
  untouched_blk : ∀ v < G.n, st.blk v ∉ inp.activeBlocks → st'.blk v = st.blk v
  active_maps_into_active : ∀ v < G.n, st.blk v ∈ inp.activeBlocks → st'.blk v ∈ inp.activeBlocks
  untouched_stored : ∀ b ∈ st.blocks G, b ∉ inp.activeBlocks → st'.stored b = st.stored b
  untouched_col : ∀ j < G.m, j ∉ inp.oldEdges ∪ inp.newEdges → st'.col j = st.col j
  stored_mono : st.allStored G ⊆ st'.allStored G
  ret_lt_m : ∀ j ∈ retEdges, j < G.m
  ret_colored : ∀ j ∈ retEdges, 1 ≤ st'.col j ∧ st'.col j ≤ k
  ret_inside : ∀ j ∈ retEdges, edgeInsideBlocks G st'.blk (resultingBlocks G st st' inp) j
  ret_between : ∀ j ∈ retEdges, edgeBetweenBlocks G st'.blk j
  ret_forest : ∀ i, 1 ≤ i → i ≤ k →
    (G.mapVerts st'.blk).IsForest {j | j ∈ retEdges ∧ st'.col j = i}
  disj_ret_newlyStored : Disjoint retEdges (st'.allStored G \ st.allStored G)
  ret_newlyStored_sub : retEdges ∪ (st'.allStored G \ st.allStored G) ⊆ inp.oldEdges ∪ inp.newEdges
  oldEdges_covered : inp.oldEdges ⊆ retEdges ∪ (st'.allStored G \ st.allStored G)
  uncolored_new_inside_block : ∀ j ∈ inp.newEdges,
    j ∉ retEdges ∪ (st'.allStored G \ st.allStored G) →
    st'.col j = 0 ∧ ∃ b ∈ resultingBlocks G st st' inp, edgeInsideBlock G st'.blk b j
  deficit_eq : st'.deficit G k = st.deficit G k + unfilled
  blocks_card_le : (st'.blocks G).card ≤ (st.blocks G).card
  unfilled_le : t * unfilled ≤ k * ((st.blocks G).card - (st'.blocks G).card)
  exact_zero : (G.n ≤ 2 * t ∨ ∀ S ⊆ Finset.range G.n, ¬ G.IsDense k t S) →
    st.deficit G k = 0 → unfilled = 0

namespace CallPost

theorem resultingBlocks_sub_active {G : Multigraph} {k t : ℕ} {st st' : State}
    {inp : CallInput} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t st inp st' retEdges unfilled) :
    resultingBlocks G st st' inp ⊆ inp.activeBlocks := by
  intro b hb
  rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
  have hv' := State.mem_regionVerts_iff.mp hv
  exact hpost.active_maps_into_active v hv'.1 hv'.2

theorem resultingBlocks_sub_blocks {G : Multigraph} {st st' : State} {inp : CallInput} :
    resultingBlocks G st st' inp ⊆ st'.blocks G := by
  intro b hb
  rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
  exact State.mem_blocks_iff.mpr ⟨v, (State.mem_regionVerts_iff.mp hv).1, rfl⟩

theorem untouched_blockVerts {G : Multigraph} {k t : ℕ} {st st' : State}
    {inp : CallInput} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t st inp st' retEdges unfilled)
    {b : ℕ} (hb : b ∉ inp.activeBlocks) :
    st'.blockVerts G b = st.blockVerts G b := by
  ext v
  simp only [State.mem_blockVerts_iff]
  constructor
  · rintro ⟨hv, hbv⟩
    refine ⟨hv, ?_⟩
    by_cases hact : st.blk v ∈ inp.activeBlocks
    · exact absurd (hbv ▸ hpost.active_maps_into_active v hv hact) hb
    · rw [← hpost.untouched_blk v hv hact, hbv]
  · rintro ⟨hv, hbv⟩
    refine ⟨hv, ?_⟩
    rw [hpost.untouched_blk v hv (hbv ▸ hb), hbv]

theorem regionVerts_resultingBlocks {G : Multigraph} {k t : ℕ} {st st' : State}
    {inp : CallInput} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t st inp st' retEdges unfilled) :
    st'.regionVerts G (resultingBlocks G st st' inp) = st.regionVerts G inp.activeBlocks := by
  ext v
  simp only [State.mem_regionVerts_iff, resultingBlocks, Finset.mem_image]
  constructor
  · rintro ⟨hv, w, hw, hbw⟩
    refine ⟨hv, ?_⟩
    by_contra hnot
    rw [hpost.untouched_blk v hv hnot] at hbw
    have hwa := hpost.active_maps_into_active w hw.1 hw.2
    rw [hbw] at hwa
    exact hnot hwa
  · rintro ⟨hv, hact⟩
    exact ⟨hv, v, ⟨hv, hact⟩, rfl⟩

theorem blocks_eq {G : Multigraph} {k t : ℕ} {st st' : State}
    {inp : CallInput} {retEdges : Finset ℕ} {unfilled : ℕ}
    (hpost : CallPost G k t st inp st' retEdges unfilled) :
    st'.blocks G = (st.blocks G \ inp.activeBlocks) ∪ resultingBlocks G st st' inp := by
  ext b
  simp only [Finset.mem_union, Finset.mem_sdiff, State.mem_blocks_iff, resultingBlocks,
    Finset.mem_image, State.mem_regionVerts_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hact : st.blk v ∈ inp.activeBlocks
    · exact Or.inr ⟨v, ⟨hv, hact⟩, rfl⟩
    · rw [hpost.untouched_blk v hv hact]
      exact Or.inl ⟨⟨v, hv, rfl⟩, hact⟩
  · rintro (⟨⟨v, hv, rfl⟩, hnot⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
    · exact ⟨v, hv, hpost.untouched_blk v hv hnot⟩
    · exact ⟨v, hv, rfl⟩

end CallPost

/-! ### Initial state and top-level call -/

/-- Initial state before the top-level call: singleton blocks, empty stored sets, initial coloring
`c₀` of `G - D`. -/
def initState (c₀ : ℕ → ℕ) : State where
  blk := id
  stored := fun _ => ∅
  col := c₀

/-- Top-level call input for a nonempty vertex set `D` ordered as `U`. -/
def topCallInput (G : Multigraph) (D : Finset ℕ) (U : List ℕ) : CallInput where
  oldBlocks := Finset.range G.n \ D
  oldEdges := (Finset.range G.m).filter fun j => ¬ G.IsMeeting D j
  U := U
  newEdges := (Finset.range G.m).filter fun j => G.IsMeeting D j

theorem initState_blocks (G : Multigraph) (c₀ : ℕ → ℕ) :
    (initState c₀).blocks G = Finset.range G.n := by
  ext v; simp [initState, State.blocks]

theorem initState_blockVerts (G : Multigraph) (c₀ : ℕ → ℕ) {v : ℕ} (hv : v < G.n) :
    (initState c₀).blockVerts G v = {v} := by
  ext u
  simp only [State.mem_blockVerts_iff, initState, id_eq, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩

theorem initState_allStored (G : Multigraph) (c₀ : ℕ → ℕ) :
    (initState c₀).allStored G = ∅ := by
  ext j; simp [State.allStored, initState]

theorem initState_deficit (G : Multigraph) (k : ℕ) (c₀ : ℕ → ℕ) :
    (initState c₀).deficit G k = 0 := by
  unfold State.deficit
  apply Finset.sum_eq_zero
  intro b hb
  rw [initState_blocks] at hb
  rw [initState_blockVerts G c₀ (Finset.mem_range.mp hb)]
  simp [initState]

theorem initState_valid (G : Multigraph) (k : ℕ) (c₀ : ℕ → ℕ) :
    ValidState G k (initState c₀) where
  blk_lt := fun v hv => hv
  stored_empty_of_not_block := fun _ _ => rfl
  stored_lt_m := fun _ _ _ hj => by simp [initState] at hj
  stored_colored := fun _ _ _ hj => by simp [initState] at hj
  stored_inside := fun _ _ _ hj => by simp [initState] at hj
  stored_forest := fun b _ i _ _ => by
    have hempty : {j | j ∈ (initState c₀).stored b ∧ (initState c₀).col j = i} = ∅ := by
      ext j; simp [initState]
    rw [hempty]
    exact isForest_empty G

/-- The initial state and top-level call input satisfy `CallPre` whenever `D` is nonempty and
`c₀` is a complete `k`-coloring of `G - D`. -/
theorem topCall_pre {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c₀ : ℕ → ℕ}
    {D : Finset ℕ} {U : List ℕ}
    (hD_sub : D ⊆ Finset.range G.n) (hU_ne : U ≠ []) (hU_nodup : U.Nodup)
    (hU_eq : U.toFinset = D) (hc₀ : G.IsColoringOff k c₀ D) :
    CallPre G k (initState c₀) (topCallInput G D U) := by
  have hrel_id : G.mapVerts (initState c₀).blk = G := G.mapVerts_id
  have hact : (topCallInput G D U).activeBlocks = Finset.range G.n := by
    simp only [CallInput.activeBlocks, topCallInput, hU_eq]
    exact Finset.sdiff_union_of_subset hD_sub
  refine
    { valid_state := initState_valid G k c₀
      oldBlocks_sub := by rw [initState_blocks]; exact Finset.sdiff_subset
      U_nonempty := hU_ne
      U_nodup := hU_nodup
      U_lt_n := fun u hu => Finset.mem_range.mp (hD_sub (hU_eq ▸ List.mem_toFinset.mpr hu))
      U_singleton := fun u hu => initState_blockVerts G c₀
        (Finset.mem_range.mp (hD_sub (hU_eq ▸ List.mem_toFinset.mpr hu)))
      U_disj_oldBlocks := by simp [topCallInput, hU_eq, disjoint_sdiff_self_left]
      oldEdges_lt_m := fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      oldEdges_colored := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        have hjm := Finset.mem_range.mp hf.1
        have hne := (hc₀.2 j hjm).mpr hf.2
        have hle := hc₀.1.1 j hjm
        dsimp [initState]
        omega
      oldEdges_inside := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        have hjm := Finset.mem_range.mp hf.1
        have he : G.edges[j]? = some G.edges[j] := List.getElem?_eq_getElem hjm
        have hval := hG _ (List.mem_of_getElem? he)
        have hnotD : ¬ (G.edges[j].1 ∈ D ∨ G.edges[j].2 ∈ D) :=
          fun huv => hf.2 (isMeeting_iff.mpr ⟨_, he, huv⟩)
        rw [edgeInsideBlocks_iff]
        refine ⟨_, he, ?_, ?_⟩ <;> simp [topCallInput, initState, hval.1, hval.2.1]
        · exact fun h => hnotD (Or.inl h)
        · exact fun h => hnotD (Or.inr h)
      oldEdges_between := fun j hj => by
        have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have he : G.edges[j]? = some G.edges[j] := List.getElem?_eq_getElem hjm
        have hval := hG _ (List.mem_of_getElem? he)
        exact edgeBetweenBlocks_iff.mpr ⟨_, he, hval.2.2⟩
      oldEdges_forest := fun i hi1 hik => by
        rw [hrel_id]
        exact (hc₀.1.2 i hi1 hik).mono (fun j hj => hj.2)
      newEdges_lt_m := fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      newEdges_uncolored := fun j hj => by
        have hf := Finset.mem_filter.mp hj
        have hjm := Finset.mem_range.mp hf.1
        dsimp [initState]
        by_contra hne
        exact ((hc₀.2 j hjm).mp hne) hf.2
      newEdges_inside := fun j hj => by
        rw [hact, edgeInsideBlocks_iff]
        have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have he : G.edges[j]? = some G.edges[j] := List.getElem?_eq_getElem hjm
        have hval := hG _ (List.mem_of_getElem? he)
        exact ⟨_, he, Finset.mem_range.mpr hval.1, Finset.mem_range.mpr hval.2.1⟩
      newEdges_meets_U := fun j hj => by
        simp only [topCallInput, edgeMeetsBlocks, hrel_id, hU_eq]
        exact (Finset.mem_filter.mp hj).2 }

/-- Existence lemma showing `CallPre` is non-vacuous: for any valid graph with a nonempty vertex
subset `D` and coloring of `G - D`, the initial state and top-level input satisfy `CallPre`. -/
theorem exists_callPre {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c₀ : ℕ → ℕ}
    {D : Finset ℕ} (hD_sub : D ⊆ Finset.range G.n) (hD_ne : D.Nonempty)
    (hc₀ : G.IsColoringOff k c₀ D) :
    ∃ (st : State) (inp : CallInput), CallPre G k st inp := by
  let U := D.toList
  have hU_eq : U.toFinset = D := by ext x; simp [U]
  have hU_ne : U ≠ [] := by
    intro h
    have : D = ∅ := by rw [← hU_eq, h]; rfl
    exact hD_ne.ne_empty this
  exact ⟨initState c₀, topCallInput G D U,
    topCall_pre hG hD_sub hU_ne (Finset.nodup_toList D) hU_eq hc₀⟩

end Arboricity.Add
