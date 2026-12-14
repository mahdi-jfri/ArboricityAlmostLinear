module

public import Arboricity.Add.ProgFlags
public import Arboricity.Statement.Multigraph

/-!
# Step 2 graph construction `H`: pure definitions and invariants

This file defines the mathematical state and step functions corresponding to Step 2
("Identify `U` and insert a star") of Theorem 4 (Sections 4.1
and 4.4):

> Set aside every new edge inside `U`. Each remaining new edge joins `U` to an old block.
> Introduce a temporary vertex `r` for `U`.
> * If no new edge remains, keep the old colors as the proposed coloring and set `S = {r}`.
> * Otherwise, form `H` on `r` and the old blocks meeting an old edge or remaining new edge.
>   Put all those edges in `H`, attaching endpoints in `U` to `r` and others to their current
>   blocks.

In our 0-indexed `Multigraph` representation:
* vertex `0` of `H` is `r` (representing the identified group `U`);
* vertices `1, …, touched.length` of `H` are the distinct old blocks `touched[0], …, touched[k - 1]`
  in order of first appearance, so `H.n = touched.length + 1`.
* `BuildHState` tracks `touched`, `hEdges`, `hCol`, `edgeMap` (mapping each edge index of `H` back
  to its edge index in `G`), and `aside` (the new edges inside `U` set aside).
* `buildHNewState` scans `newE` via `stepNewEdge`, and `buildHState` scans `oldE` via
  `stepOldEdge` whenever at least one star new edge remains.
-/

@[expose] public section

namespace Arboricity.Add

/-- Accumulated output of Step 2 while building the star-insertion multigraph `H`. -/
structure BuildHState where
  /-- Distinct old blocks touched by edges of `H`; vertex `i + 1` of `H` is `touched[i]`. -/
  touched : List ℕ
  /-- Edges of `H` emitted so far, on vertices `0` (`r`) and `1, …, touched.length`. -/
  hEdges : List (ℕ × ℕ)
  /-- Initial colors of edges of `H`: `0` for new star edges, `col e` for old edges. -/
  hCol : List ℕ
  /-- Map from each edge index `j < hEdges.length` of `H` back to its edge index in `G`. -/
  edgeMap : List ℕ
  /-- New edges with both endpoints in `U`, set aside before calling Theorem 3. -/
  aside : List ℕ

namespace BuildHState

/-- Initial empty builder state before scanning any edges. -/
def empty : BuildHState := ⟨[], [], [], [], []⟩

/-- The multigraph `H` built so far: vertex `0` is `r`, vertices `1..touched.length` are the
touched old blocks. -/
def toMultigraph (st : BuildHState) : Multigraph :=
  ⟨st.touched.length + 1, st.hEdges⟩

/-- The initial partial coloring function of `H - r` (`0` on star edges at `r = 0`). -/
def colFn (st : BuildHState) : ℕ → ℕ :=
  fun j => st.hCol.getD j 0

end BuildHState

/-- Process one new edge `e` of `G` in Step 2: if both endpoint blocks lie in `U`, append `e` to
`aside`; otherwise attach the endpoint in `U` to `r = 0` and the other endpoint to its local
vertex number `≥ 1`, with initial color `0`. -/
def stepNewEdge (G : Multigraph) (B : ℕ → ℕ) (U : Finset ℕ) (st : BuildHState) (e : ℕ) :
    BuildHState :=
  let ep := G.edges.getD e (0, 0)
  let bu := B ep.1
  let bv := B ep.2
  if bu ∈ U then
    if bv ∈ U then
      { st with aside := st.aside ++ [e] }
    else
      let lv := localIdOf st.touched bv
      { st with
        touched := localAdd st.touched bv
        hEdges := st.hEdges ++ [(0, lv)]
        hCol := st.hCol ++ [0]
        edgeMap := st.edgeMap ++ [e] }
  else
    let lu := localIdOf st.touched bu
    { st with
      touched := localAdd st.touched bu
      hEdges := st.hEdges ++ [(lu, 0)]
      hCol := st.hCol ++ [0]
      edgeMap := st.edgeMap ++ [e] }

/-- Process one old edge `e` of `G` in Step 2: assign local numbers to both endpoint blocks and
emit the edge with its current color `col e`. -/
def stepOldEdge (G : Multigraph) (col B : ℕ → ℕ) (st : BuildHState) (e : ℕ) : BuildHState :=
  let ep := G.edges.getD e (0, 0)
  let bu := B ep.1
  let bv := B ep.2
  let lu := localIdOf st.touched bu
  let touched₁ := localAdd st.touched bu
  let lv := localIdOf touched₁ bv
  let touched₂ := localAdd touched₁ bv
  { st with
    touched := touched₂
    hEdges := st.hEdges ++ [(lu, lv)]
    hCol := st.hCol ++ [col e]
    edgeMap := st.edgeMap ++ [e] }

/-- Result of scanning the new edges `newE` in Step 2. -/
def buildHNewState (G : Multigraph) (B : ℕ → ℕ) (U : Finset ℕ) (newE : List ℕ) : BuildHState :=
  newE.foldl (stepNewEdge G B U) BuildHState.empty

/-- Full Step 2 construction of `H`: scan `newE`, and if at least one star edge remains, also
scan `oldE`. -/
def buildHState (G : Multigraph) (col B : ℕ → ℕ) (U : Finset ℕ) (oldE newE : List ℕ) :
    BuildHState :=
  let stN := buildHNewState G B U newE
  if stN.hEdges.length = 0 then stN else oldE.foldl (stepOldEdge G col B) stN

/-! ### Helper lemmas on `localAdd` and `localIdOf` -/

theorem localAdd_nodup {touched : List ℕ} {b : ℕ} (hnd : touched.Nodup) :
    (localAdd touched b).Nodup := by
  unfold localAdd
  by_cases h : b ∈ touched
  · simp only [h, ↓reduceIte]; exact hnd
  · simp only [h, ↓reduceIte]
    exact List.nodup_append.2 ⟨hnd, List.nodup_singleton b, fun x hx y hy hxy =>
      h (by simp only [List.mem_singleton] at hy; subst hy; exact hxy ▸ hx)⟩

theorem localAdd_length_le (touched : List ℕ) (b : ℕ) :
    (localAdd touched b).length ≤ touched.length + 1 := by
  unfold localAdd
  by_cases h : b ∈ touched
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]; omega

theorem length_le_localAdd (touched : List ℕ) (b : ℕ) :
    touched.length ≤ (localAdd touched b).length := by
  unfold localAdd
  by_cases h : b ∈ touched
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]; omega

theorem localAdd_mem_of_mem {touched : List ℕ} {b x : ℕ} (hx : x ∈ touched) :
    x ∈ localAdd touched b := by
  unfold localAdd
  by_cases h : b ∈ touched
  · simp only [h, ↓reduceIte]; exact hx
  · simp only [h, ↓reduceIte]; exact List.mem_append_left _ hx

theorem localIdOf_pos (touched : List ℕ) (b : ℕ) : 1 ≤ localIdOf touched b := by
  unfold localIdOf; omega

theorem localIdOf_le_length (touched : List ℕ) (b : ℕ) :
    localIdOf touched b ≤ (localAdd touched b).length := by
  unfold localIdOf localAdd
  by_cases h : b ∈ touched
  · simp only [h, ↓reduceIte]
    exact List.idxOf_lt_length_of_mem h
  · simp only [h, ↓reduceIte]
    have hm : b ∈ touched ++ [b] := by simp
    exact List.idxOf_lt_length_of_mem hm

theorem localAdd_getElem_localIdOf (touched : List ℕ) (b : ℕ) :
    (localAdd touched b).getD (localIdOf touched b - 1) 0 = b := by
  have hle := localIdOf_le_length touched b
  have hpos := localIdOf_pos touched b
  have hlt : localIdOf touched b - 1 < (localAdd touched b).length := by omega
  rw [List.getD_eq_getElem _ _ hlt]
  unfold localIdOf
  simp only [Nat.add_sub_cancel]
  exact List.getElem_idxOf hlt

theorem localIdOf_ne_of_ne {touched : List ℕ} {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    localIdOf touched b₁ ≠ localIdOf (localAdd touched b₁) b₂ := by
  intro heq
  have h1 := localAdd_getElem_localIdOf touched b₁
  have h2 := localAdd_getElem_localIdOf (localAdd touched b₁) b₂
  have hlt1 : localIdOf touched b₁ - 1 < (localAdd touched b₁).length := by
    have := localIdOf_le_length touched b₁; have := localIdOf_pos touched b₁; omega
  have hpref : (localAdd (localAdd touched b₁) b₂).getD (localIdOf touched b₁ - 1) 0 =
      (localAdd touched b₁).getD (localIdOf touched b₁ - 1) 0 := by
    let t1 := localAdd touched b₁
    change (localAdd t1 b₂).getD (localIdOf touched b₁ - 1) 0 = t1.getD (localIdOf touched b₁ - 1) 0
    have hlt1' : localIdOf touched b₁ - 1 < t1.length := hlt1
    unfold localAdd
    by_cases h : b₂ ∈ t1
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt1',
        List.getElem_append_left hlt1']
  rw [← heq, hpref, h1] at h2
  exact hne h2

/-! ### Invariant preserved by `stepNewEdge` and `stepOldEdge` -/

/-- Structural validity of a `BuildHState`: lengths match, `touched` is a `Nodup` list of old
blocks `< G.n` outside `U`, `|touched| ≤ 2 * |hEdges|`, and `st.toMultigraph` is valid. -/
structure BuildHInv (G : Multigraph) (U : Finset ℕ) (st : BuildHState) : Prop where
  len_col : st.hCol.length = st.hEdges.length
  len_map : st.edgeMap.length = st.hEdges.length
  nodup : st.touched.Nodup
  touched_ok : ∀ b ∈ st.touched, b < G.n ∧ b ∉ U
  touched_le : st.touched.length ≤ 2 * st.hEdges.length
  valid : st.toMultigraph.IsValid
  map_lt : ∀ e ∈ st.edgeMap, e < G.m
  aside_lt : ∀ e ∈ st.aside, e < G.m

theorem buildHInv_empty (G : Multigraph) (U : Finset ℕ) : BuildHInv G U BuildHState.empty where
  len_col := rfl
  len_map := rfl
  nodup := List.nodup_nil
  touched_ok := by simp [BuildHState.empty]
  touched_le := by simp [BuildHState.empty]
  valid := by simp [BuildHState.toMultigraph, BuildHState.empty, Multigraph.IsValid]
  map_lt := by simp [BuildHState.empty]
  aside_lt := by simp [BuildHState.empty]

/-- Input precondition for a new edge `e` in Step 2: `e < G.m`, its endpoint blocks are `< G.n`,
and at least one endpoint block lies in `U`. -/
def IsStep2NewEdge (G : Multigraph) (B : ℕ → ℕ) (U : Finset ℕ) (e : ℕ) : Prop :=
  e < G.m ∧
  let ep := G.edges.getD e (0, 0)
  B ep.1 < G.n ∧ B ep.2 < G.n ∧ (B ep.1 ∈ U ∨ B ep.2 ∈ U)

/-- Input precondition for an old edge `e` in Step 2: `e < G.m`, its endpoint blocks are distinct
old blocks `< G.n` outside `U`. -/
def IsStep2OldEdge (G : Multigraph) (B : ℕ → ℕ) (U : Finset ℕ) (e : ℕ) : Prop :=
  e < G.m ∧
  let ep := G.edges.getD e (0, 0)
  B ep.1 < G.n ∧ B ep.2 < G.n ∧ B ep.1 ∉ U ∧ B ep.2 ∉ U ∧ B ep.1 ≠ B ep.2

theorem BuildHInv.stepNew {G : Multigraph} {B : ℕ → ℕ} {U : Finset ℕ} {st : BuildHState} {e : ℕ}
    (hI : BuildHInv G U st) (he : IsStep2NewEdge G B U e) :
    BuildHInv G U (stepNewEdge G B U st e) := by
  obtain ⟨he_lt, hbu_lt, hbv_lt, hmeet⟩ := he
  unfold stepNewEdge
  dsimp only
  by_cases hbu : B (G.edges.getD e (0, 0)).1 ∈ U
  · by_cases hbv : B (G.edges.getD e (0, 0)).2 ∈ U
    · simp only [hbu, hbv, ↓reduceIte]
      refine ⟨hI.len_col, hI.len_map, hI.nodup, hI.touched_ok, hI.touched_le, hI.valid,
        hI.map_lt, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h | h
      · exact hI.aside_lt x h
      · simp only [List.mem_singleton] at h; subst h; exact he_lt
    · simp only [hbu, hbv, ↓reduceIte]
      have hlen_le := localAdd_length_le st.touched (B (G.edges.getD e (0, 0)).2)
      have hle_len := length_le_localAdd st.touched (B (G.edges.getD e (0, 0)).2)
      have hlv_pos := localIdOf_pos st.touched (B (G.edges.getD e (0, 0)).2)
      have hlv_le := localIdOf_le_length st.touched (B (G.edges.getD e (0, 0)).2)
      refine
        { len_col := by simp [hI.len_col]
          len_map := by simp [hI.len_map]
          nodup := localAdd_nodup hI.nodup
          touched_ok := fun x hx => ?_
          touched_le := by simp only [List.length_append, List.length_singleton]; have := hI.touched_le; omega
          valid := fun ed hed => ?_
          map_lt := fun x hx => ?_
          aside_lt := hI.aside_lt }
      · unfold localAdd at hx
        by_cases hm : B (G.edges.getD e (0, 0)).2 ∈ st.touched
        · simp only [hm, ↓reduceIte] at hx; exact hI.touched_ok x hx
        · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hI.touched_ok x hx
          · exact ⟨hbv_lt, hbv⟩
      · simp only [BuildHState.toMultigraph, List.mem_append, List.mem_singleton] at hed ⊢
        rcases hed with hed | rfl
        · have hv := hI.valid ed hed
          simp only [BuildHState.toMultigraph] at hv
          exact ⟨by omega, by omega, hv.2.2⟩
        · exact ⟨by omega, by omega, by omega⟩
      · rcases List.mem_append.1 hx with h | h
        · exact hI.map_lt x h
        · simp only [List.mem_singleton] at h; subst h; exact he_lt
  · simp only [hbu, ↓reduceIte]
    have hlen_le := localAdd_length_le st.touched (B (G.edges.getD e (0, 0)).1)
    have hle_len := length_le_localAdd st.touched (B (G.edges.getD e (0, 0)).1)
    have hlu_pos := localIdOf_pos st.touched (B (G.edges.getD e (0, 0)).1)
    have hlu_le := localIdOf_le_length st.touched (B (G.edges.getD e (0, 0)).1)
    refine
      { len_col := by simp [hI.len_col]
        len_map := by simp [hI.len_map]
        nodup := localAdd_nodup hI.nodup
        touched_ok := fun x hx => ?_
        touched_le := by simp only [List.length_append, List.length_singleton]; have := hI.touched_le; omega
        valid := fun ed hed => ?_
        map_lt := fun x hx => ?_
        aside_lt := hI.aside_lt }
    · unfold localAdd at hx
      by_cases hm : B (G.edges.getD e (0, 0)).1 ∈ st.touched
      · simp only [hm, ↓reduceIte] at hx; exact hI.touched_ok x hx
      · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hI.touched_ok x hx
        · exact ⟨hbu_lt, hbu⟩
    · simp only [BuildHState.toMultigraph, List.mem_append, List.mem_singleton] at hed ⊢
      rcases hed with hed | rfl
      · have hv := hI.valid ed hed
        simp only [BuildHState.toMultigraph] at hv
        exact ⟨by omega, by omega, hv.2.2⟩
      · exact ⟨by omega, by omega, by omega⟩
    · rcases List.mem_append.1 hx with h | h
      · exact hI.map_lt x h
      · simp only [List.mem_singleton] at h; subst h; exact he_lt

theorem BuildHInv.stepOld {G : Multigraph} {col B : ℕ → ℕ} {U : Finset ℕ} {st : BuildHState} {e : ℕ}
    (hI : BuildHInv G U st) (he : IsStep2OldEdge G B U e) :
    BuildHInv G U (stepOldEdge G col B st e) := by
  obtain ⟨he_lt, hbu_lt, hbv_lt, hbu, hbv, hne⟩ := he
  unfold stepOldEdge
  dsimp only
  set bu := B (G.edges.getD e (0, 0)).1
  set bv := B (G.edges.getD e (0, 0)).2
  set t1 := localAdd st.touched bu
  have ht1_len : t1.length = (localAdd st.touched bu).length := rfl
  have h1_le := localAdd_length_le st.touched bu
  have h1_ge := length_le_localAdd st.touched bu
  have h2_le := localAdd_length_le t1 bv
  have h2_ge := length_le_localAdd t1 bv
  have hlu_le := localIdOf_le_length st.touched bu
  have hlv_le := localIdOf_le_length t1 bv
  have hlu_ne_lv : localIdOf st.touched bu ≠ localIdOf t1 bv := localIdOf_ne_of_ne hne
  have ht1_ok : ∀ x ∈ t1, x < G.n ∧ x ∉ U := by
    intro x hx; unfold t1 localAdd at hx
    by_cases hm : bu ∈ st.touched
    · simp only [hm, ↓reduceIte] at hx; exact hI.touched_ok x hx
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hI.touched_ok x hx
      · exact ⟨hbu_lt, hbu⟩
  refine
    { len_col := by simp [hI.len_col]
      len_map := by simp [hI.len_map]
      nodup := localAdd_nodup (localAdd_nodup hI.nodup)
      touched_ok := fun x hx => ?_
      touched_le := by
        simp only [List.length_append, List.length_singleton]
        have := hI.touched_le; omega
      valid := fun ed hed => ?_
      map_lt := fun x hx => ?_
      aside_lt := hI.aside_lt }
  · unfold localAdd at hx
    by_cases hm : bv ∈ t1
    · simp only [hm, ↓reduceIte] at hx; exact ht1_ok x hx
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ht1_ok x hx
      · exact ⟨hbv_lt, hbv⟩
  · simp only [BuildHState.toMultigraph, List.mem_append, List.mem_singleton] at hed ⊢
    rcases hed with hed | rfl
    · have hv := hI.valid ed hed
      simp only [BuildHState.toMultigraph] at hv
      exact ⟨by omega, by omega, hv.2.2⟩
    · exact ⟨by omega, by omega, hlu_ne_lv⟩
  · rcases List.mem_append.1 hx with h | h
    · exact hI.map_lt x h
    · simp only [List.mem_singleton] at h; subst h; exact he_lt

theorem stepNewEdge_count (G : Multigraph) (B : ℕ → ℕ) (U : Finset ℕ) (st : BuildHState) (e : ℕ) :
    (stepNewEdge G B U st e).hEdges.length + (stepNewEdge G B U st e).aside.length =
      st.hEdges.length + st.aside.length + 1 := by
  unfold stepNewEdge; dsimp only
  by_cases h1 : B (G.edges.getD e (0, 0)).1 ∈ U
  · by_cases h2 : B (G.edges.getD e (0, 0)).2 ∈ U
    · simp only [h1, h2, ↓reduceIte, List.length_append, List.length_singleton]; omega
    · simp only [h1, h2, ↓reduceIte, List.length_append, List.length_singleton]; omega
  · simp only [h1, ↓reduceIte, List.length_append, List.length_singleton]; omega

theorem stepOldEdge_count (G : Multigraph) (col B : ℕ → ℕ) (st : BuildHState) (e : ℕ) :
    (stepOldEdge G col B st e).hEdges.length = st.hEdges.length + 1 ∧
    (stepOldEdge G col B st e).aside = st.aside := by
  unfold stepOldEdge; simp

theorem buildHNewState_inv {G : Multigraph} {B : ℕ → ℕ} {U : Finset ℕ} {newE : List ℕ}
    (hnew : ∀ e ∈ newE, IsStep2NewEdge G B U e) :
    BuildHInv G U (buildHNewState G B U newE) ∧
    (buildHNewState G B U newE).hEdges.length + (buildHNewState G B U newE).aside.length =
      newE.length := by
  unfold buildHNewState
  suffices ∀ (st : BuildHState), BuildHInv G U st →
      BuildHInv G U (newE.foldl (stepNewEdge G B U) st) ∧
      (newE.foldl (stepNewEdge G B U) st).hEdges.length +
        (newE.foldl (stepNewEdge G B U) st).aside.length =
      st.hEdges.length + st.aside.length + newE.length by
    simpa [BuildHState.empty] using this BuildHState.empty (buildHInv_empty G U)
  induction newE with
  | nil => intro st hI; simp [hI]
  | cons e rest ih =>
    intro st hI
    simp only [List.foldl_cons, List.length_cons]
    have hstep := hI.stepNew (hnew e (List.mem_cons_self ..))
    obtain ⟨hinv, hcnt⟩ := ih (fun x hx => hnew x (List.mem_cons_of_mem e hx)) _ hstep
    refine ⟨hinv, ?_⟩
    rw [hcnt, stepNewEdge_count]; omega

theorem buildHState_inv {G : Multigraph} {col B : ℕ → ℕ} {U : Finset ℕ} {oldE newE : List ℕ}
    (hnew : ∀ e ∈ newE, IsStep2NewEdge G B U e)
    (hold : ∀ e ∈ oldE, IsStep2OldEdge G B U e) :
    BuildHInv G U (buildHState G col B U oldE newE) ∧
    (buildHState G col B U oldE newE).hEdges.length +
      (buildHState G col B U oldE newE).aside.length ≤ oldE.length + newE.length := by
  unfold buildHState
  obtain ⟨hI0, hcnt0⟩ := buildHNewState_inv hnew
  dsimp only
  by_cases h0 : (buildHNewState G B U newE).hEdges.length = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨hI0, by omega⟩
  · simp only [h0, ↓reduceIte]
    suffices ∀ (st : BuildHState), BuildHInv G U st →
        BuildHInv G U (oldE.foldl (stepOldEdge G col B) st) ∧
        (oldE.foldl (stepOldEdge G col B) st).hEdges.length = st.hEdges.length + oldE.length ∧
        (oldE.foldl (stepOldEdge G col B) st).aside = st.aside by
      obtain ⟨hI, hm, ha⟩ := this _ hI0
      exact ⟨hI, by rw [hm, ha]; omega⟩
    induction oldE with
    | nil => intro st hI; simp [hI]
    | cons e rest ih =>
      intro st hI
      simp only [List.foldl_cons, List.length_cons]
      have hstep := hI.stepOld (col := col) (hold e (List.mem_cons_self ..))
      obtain ⟨hinv, hm, ha⟩ := ih (fun x hx => hold x (List.mem_cons_of_mem e hx)) _ hstep
      obtain ⟨hm1, ha1⟩ := stepOldEdge_count G col B st e
      exact ⟨hinv, by omega, by rw [ha, ha1]⟩

end Arboricity.Add
