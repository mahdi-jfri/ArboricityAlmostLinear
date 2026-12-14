module

public import Arboricity.Choose.ProgDefs
public import Arboricity.Choose.TreeWalk
import Mathlib.Data.List.Nodup

/-!
# Stack-based DFS invariant for `dfsColor`

This file proves the pure list-level equivalence between the iterative stack DFS used by
`dfsColor` and `dfsOrder G F r` (`Arboricity/Choose/Defs.lean`), building directly on the
spanning-tree walk lemmas of `Arboricity/Choose/TreeWalk.lean`:

* `dfsOrder_length`: `(dfsOrder G F r).length = G.n`.
* `ProgDfsFrame`, `frameRemOrd`, `stackRemOrd`, `ProgDfsStackInv`: the stack invariant
  maintaining `ord ++ stackRemOrd G F frames = dfsOrder G F r` and `frames.length ≤ G.n`.
* `dfsStack_init`, `dfsStack_step_skip`, `dfsStack_step_push`, `dfsStack_step_pop`, and
  `dfsStack_done`: exact initial, transition, and exit lemmas.
* `dfsPotential`: exact potential `unscannedEdges + remPops` that starts at
  `G.n + ∑_{v < G.n} (incidentEdges G F v).length` and decreases by `1` at every iteration.
-/

@[expose] public section

open WordRAM WordRAM.Std

namespace Arboricity.Choose

/-! ### Length of `dfsOrder` and degree sum -/

theorem dfsOrder_length {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    (dfsOrder G F r).length = G.n := by
  have hnd := dfsOrder_nodup hG hF hr
  have hset : (dfsOrder G F r).toFinset = Finset.range G.n := by
    ext v
    rw [List.mem_toFinset, Finset.mem_range]
    exact mem_dfsOrder_iff hG hF hr v
  rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_range]

theorem sum_map_dfsOrder {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) (f : ℕ → ℕ) :
    ((dfsOrder G F r).map f).sum = ((List.range G.n).map f).sum := by
  have hnd₁ := dfsOrder_nodup hG hF hr
  have hnd₂ : (List.range G.n).Nodup := List.nodup_range
  have hperm : (dfsOrder G F r).Perm (List.range G.n) := by
    rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
    intro v
    rw [List.mem_range]
    exact mem_dfsOrder_iff hG hF hr v
  exact (hperm.map f).sum_eq

/-! ### Stack frames and remaining preorder -/

/-- One frame on the explicit call stack of `dfsColor`: vertex `u`, the unique non-backtracking
walk `path` in `F` from `r` to `u`, and the next neighbor index `idx` to scan in
`incidentEdges G F u`. -/
structure ProgDfsFrame where
  /-- Current vertex `< G.n`. -/
  u : ℕ
  /-- Non-backtracking walk in `F` from `r` to `u`. -/
  path : List (ℕ × ℕ)
  /-- Next index in `incidentEdges G F u`. -/
  idx : ℕ

/-- The remaining vertices to be emitted from frame `fr` onward in `dfsOrder G F r`. -/
def frameRemOrd (G : Multigraph) (F : Finset ℕ) (fr : ProgDfsFrame) : List ℕ :=
  (((incidentEdges G F fr.u).drop fr.idx).filter fun p =>
    some p.1 ≠ fr.path.getLast?.map Prod.fst).flatMap fun p =>
      dfsOrderAux G F (G.n - (fr.path.length + 1)) p.2 (some p.1)

/-- The remaining vertices to be emitted by the entire stack `frames` (top frame first). -/
def stackRemOrd (G : Multigraph) (F : Finset ℕ) (frames : List ProgDfsFrame) : List ℕ :=
  frames.flatMap (frameRemOrd G F)

/-- Potential measuring the exact remaining iterations of `dfsColor`: unscanned incident edges
(on the stack and on unvisited vertices) plus remaining frames to pop. -/
def dfsPotential (G : Multigraph) (F : Finset ℕ) (frames : List ProgDfsFrame) : ℕ :=
  (frames.map fun fr => (incidentEdges G F fr.u).length - fr.idx).sum +
    ((stackRemOrd G F frames).map fun v => (incidentEdges G F v).length).sum +
    frames.length + (stackRemOrd G F frames).length

/-- Validity of a single frame relative to the already-visited list `ord`. -/
structure ProgDfsFrameOk (G : Multigraph) (F : Finset ℕ) (r : ℕ) (ord : List ℕ)
    (fr : ProgDfsFrame) : Prop where
  u_lt : fr.u < G.n
  walk : G.IsWalk (F : Set ℕ) r fr.path fr.u
  no_backtrack : NoBacktrack fr.path
  u_mem : fr.u ∈ ord
  idx_le : fr.idx ≤ (incidentEdges G F fr.u).length
  parent_visited : ∀ p ∈ incidentEdges G F fr.u,
    some p.1 = fr.path.getLast?.map Prod.fst → p.2 ∈ ord

/-- Strict monotonicity of path lengths down the stack (ensures `frames.length ≤ G.n`). -/
def ProgDfsStackMono : List ProgDfsFrame → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.path.length < a.path.length ∧ ProgDfsStackMono (b :: rest)

theorem ProgDfsStackMono.length_le {frames : List ProgDfsFrame} (hm : ProgDfsStackMono frames) :
    ∀ fr rest, frames = fr :: rest → frames.length ≤ fr.path.length + 1 := by
  induction frames with
  | nil => intro _ _ h; cases h
  | cons a tl ih =>
    intro fr rest heq
    cases heq
    cases tl with
    | nil => simp
    | cons b rest' =>
      rcases hm with ⟨hlt, hm'⟩
      have hrec := ih hm' b rest' rfl
      simp only [List.length_cons] at hrec ⊢
      omega

/-- Complete mathematical invariant of the iterative stack DFS loop. -/
structure ProgDfsStackInv (G : Multigraph) (F : Finset ℕ) (r : ℕ)
    (ord : List ℕ) (frames : List ProgDfsFrame) : Prop where
  ord_eq : ord ++ stackRemOrd G F frames = dfsOrder G F r
  frames_ok : ∀ fr ∈ frames, ProgDfsFrameOk G F r ord fr
  mono : ProgDfsStackMono frames

theorem ProgDfsStackInv.frames_length_le {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {ord : List ℕ}
    {frames : List ProgDfsFrame} (hinv : ProgDfsStackInv G F r ord frames) :
    frames.length ≤ G.n := by
  cases h : frames with
  | nil => simp
  | cons fr rest =>
    have hok := hinv.frames_ok fr (by rw [h]; exact List.mem_cons_self ..)
    have hlt := noBacktrack_length_lt hG hF.2.1 hr hok.walk hok.no_backtrack
    have hle := hinv.mono.length_le fr rest h
    rw [h] at hle
    omega

theorem ProgDfsStackInv.ord_length_le {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {ord : List ℕ}
    {frames : List ProgDfsFrame} (hinv : ProgDfsStackInv G F r ord frames) :
    ord.length ≤ G.n := by
  have hlen := congrArg List.length hinv.ord_eq
  rw [List.length_append, dfsOrder_length hG hF hr] at hlen
  omega

theorem ProgDfsStackInv.disjoint {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {ord : List ℕ}
    {frames : List ProgDfsFrame} (hinv : ProgDfsStackInv G F r ord frames) :
    List.Disjoint ord (stackRemOrd G F frames) := by
  have hnd := dfsOrder_nodup hG hF hr
  rw [← hinv.ord_eq, List.nodup_append] at hnd
  exact fun x hx₁ hx₂ => hnd.2.2 x hx₁ x hx₂ rfl

/-! ### Entry, transitions, and exit -/

theorem dfsStack_init {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) :
    ProgDfsStackInv G F r [r] [⟨r, [], 0⟩] ∧
    dfsPotential G F [⟨r, [], 0⟩] =
      G.n + ((List.range G.n).map fun v => (incidentEdges G F v).length).sum := by
  have hord : [r] ++ stackRemOrd G F [⟨r, [], 0⟩] = dfsOrder G F r := by
    unfold stackRemOrd frameRemOrd dfsOrder
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm]
    simp [dfsOrderAux]
  refine ⟨⟨hord, ?_, trivial⟩, ?_⟩
  · intro fr hfr
    simp only [List.mem_singleton] at hfr
    subst hfr
    exact ⟨hr, .nil r, .nil, List.mem_cons_self .., Nat.zero_le _, fun _ _ h => by simp at h⟩
  · unfold dfsPotential
    have hdeg := sum_map_dfsOrder hG hF hr (fun v => (incidentEdges G F v).length)
    have hlen := dfsOrder_length hG hF hr
    rw [← hord, List.map_append, List.sum_append] at hdeg
    rw [← hord, List.length_append] at hlen
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_zero,
      List.length_cons, List.length_nil, Nat.add_zero] at hdeg hlen ⊢
    omega

/-- Transition 1 (skip already-visited neighbor = parent edge): advance `fr.idx`. -/
theorem dfsStack_step_skip {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {ord : List ℕ}
    {fr : ProgDfsFrame} {rest : List ProgDfsFrame}
    (hinv : ProgDfsStackInv G F r ord (fr :: rest))
    (hidx : fr.idx < (incidentEdges G F fr.u).length)
    (hvis : ((incidentEdges G F fr.u)[fr.idx]'hidx).2 ∈ ord) :
    let fr' : ProgDfsFrame := ⟨fr.u, fr.path, fr.idx + 1⟩
    ProgDfsStackInv G F r ord (fr' :: rest) ∧
    dfsPotential G F (fr' :: rest) + 1 = dfsPotential G F (fr :: rest) := by
  intro fr'
  set p := (incidentEdges G F fr.u)[fr.idx]'hidx
  have hok := hinv.frames_ok fr (List.mem_cons_self ..)
  -- `some p.1 = fr.path.getLast?.map Prod.fst` (otherwise `p.2 ∈ frameRemOrd`, contradicting `disjoint`)
  have hpe : some p.1 = fr.path.getLast?.map Prod.fst := by
    by_contra hne
    obtain ⟨he, hj⟩ := (mem_incidentEdges_iff hG hF.1).mp (List.getElem_mem hidx)
    have hw' : G.IsWalk (F : Set ℕ) r (fr.path ++ [p]) p.2 :=
      isWalk_append hok.walk (.cons he hj (.nil p.2))
    have hnb' : NoBacktrack (fr.path ++ [p]) := by
      refine noBacktrack_append hok.no_backtrack (.singleton p) ?_
      intro a b ha hb
      simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
      intro hsame; exact hne (by simp [ha, hsame])
    have hlen' := noBacktrack_length_lt hG hF.2.1 hr hw' hnb'
    simp only [List.length_append, List.length_singleton] at hlen'
    have hfuel : ∃ m, G.n - (fr.path.length + 1) = m + 1 := ⟨G.n - (fr.path.length + 2), by omega⟩
    obtain ⟨m, hm⟩ := hfuel
    have hp_mem : p.2 ∈ frameRemOrd G F fr := by
      unfold frameRemOrd
      rw [List.mem_flatMap]
      refine ⟨p, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨?_, decide_eq_true hne⟩
        rw [List.drop_eq_getElem_cons hidx]
        exact List.mem_cons_self ..
      · rw [hm]; simp [dfsOrderAux]
    have hst : p.2 ∈ stackRemOrd G F (fr :: rest) := by
      simp only [stackRemOrd, List.flatMap_cons, List.mem_append]
      exact Or.inl hp_mem
    exact hinv.disjoint hG hF hr hvis hst
  have hrem_eq : frameRemOrd G F fr' = frameRemOrd G F fr := by
    unfold frameRemOrd
    dsimp only [fr']
    rw [List.drop_eq_getElem_cons hidx, List.filter_cons]
    have hf : decide (some p.1 ≠ fr.path.getLast?.map Prod.fst) = false :=
      decide_eq_false (not_not.mpr hpe)
    simp only [p] at hf
    simp [hf]
  have hst_eq : stackRemOrd G F (fr' :: rest) = stackRemOrd G F (fr :: rest) := by
    simp only [stackRemOrd, List.flatMap_cons, hrem_eq]
  refine ⟨⟨by rw [hst_eq]; exact hinv.ord_eq, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hok.u_lt, hok.walk, hok.no_backtrack, hok.u_mem, by dsimp only [fr']; omega,
        hok.parent_visited⟩
    · exact hinv.frames_ok x (List.mem_cons_of_mem _ hx)
  · cases rest with
    | nil => trivial
    | cons b bs => exact hinv.mono
  · unfold dfsPotential
    rw [hst_eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons, fr']
    omega

/-- Transition 2 (visit unvisited child): advance `fr.idx`, append `v` to `ord`, push child frame. -/
theorem dfsStack_step_push {G : Multigraph} (hG : G.IsValid) {F : Finset ℕ}
    (hF : IsSpanningTree G F) {r : ℕ} (hr : r < G.n) {ord : List ℕ}
    {fr : ProgDfsFrame} {rest : List ProgDfsFrame}
    (hinv : ProgDfsStackInv G F r ord (fr :: rest))
    (hidx : fr.idx < (incidentEdges G F fr.u).length)
    (hunvis : ((incidentEdges G F fr.u)[fr.idx]'hidx).2 ∉ ord) :
    let p := (incidentEdges G F fr.u)[fr.idx]'hidx
    let frAdv : ProgDfsFrame := ⟨fr.u, fr.path, fr.idx + 1⟩
    let frChild : ProgDfsFrame := ⟨p.2, fr.path ++ [p], 0⟩
    ProgDfsStackInv G F r (ord ++ [p.2]) (frChild :: frAdv :: rest) ∧
    dfsPotential G F (frChild :: frAdv :: rest) + 1 = dfsPotential G F (fr :: rest) ∧
    p.2 < G.n := by
  intro p frAdv frChild
  have hok := hinv.frames_ok fr (List.mem_cons_self ..)
  have hne : some p.1 ≠ fr.path.getLast?.map Prod.fst :=
    fun heq => hunvis (hok.parent_visited p (List.getElem_mem hidx) heq)
  obtain ⟨he, hj⟩ := (mem_incidentEdges_iff hG hF.1).mp (List.getElem_mem hidx)
  have hv_lt : p.2 < G.n := (joins_lt_and_ne hG hj).2.2.1
  have hw' : G.IsWalk (F : Set ℕ) r (fr.path ++ [p]) p.2 :=
    isWalk_append hok.walk (.cons he hj (.nil p.2))
  have hnb' : NoBacktrack (fr.path ++ [p]) := by
    refine noBacktrack_append hok.no_backtrack (.singleton p) ?_
    intro a b ha hb
    simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
    intro hsame; exact hne (by simp [ha, hsame])
  have hlen' := noBacktrack_length_lt hG hF.2.1 hr hw' hnb'
  simp only [List.length_append, List.length_singleton] at hlen'
  have hrem_split :
      frameRemOrd G F fr = p.2 :: (frameRemOrd G F frChild ++ frameRemOrd G F frAdv) := by
    unfold frameRemOrd
    dsimp only [frChild, frAdv]
    rw [List.drop_eq_getElem_cons hidx, List.filter_cons]
    have ht : decide (some p.1 ≠ fr.path.getLast?.map Prod.fst) = true := decide_eq_true hne
    simp only [p] at ht
    simp only [ht, ↓reduceIte, List.flatMap_cons]
    have hm : G.n - (fr.path.length + 1) = (G.n - (fr.path.length + 1 + 1)) + 1 := by omega
    rw [hm]
    simp only [dfsOrderAux, List.drop_zero, List.length_append, List.length_singleton,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.map_some, List.cons_append, p]
  have hst_split :
      stackRemOrd G F (fr :: rest) = p.2 :: stackRemOrd G F (frChild :: frAdv :: rest) := by
    simp only [stackRemOrd, List.flatMap_cons, hrem_split, List.cons_append, List.append_assoc]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hv_lt⟩
  · rw [← hinv.ord_eq, hst_split, List.append_assoc, List.singleton_append]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨hv_lt, hw', hnb', by simp [frChild], Nat.zero_le _, ?_⟩
      intro q hq hqpe
      dsimp only [frChild] at hq hqpe
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        Option.map_some, Option.some.injEq] at hqpe
      obtain ⟨-, hqj⟩ := (mem_incidentEdges_iff hG hF.1).mp hq
      have hq2 : q.2 = fr.u := joins_other_unique hG (hqpe ▸ hqj) (joins_symm hj)
      rw [hq2]
      exact List.mem_append_left _ hok.u_mem
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hok.u_lt, hok.walk, hok.no_backtrack, List.mem_append_left _ hok.u_mem,
          by dsimp only [frAdv]; omega,
          fun q hq hqpe => List.mem_append_left _ (hok.parent_visited q hq hqpe)⟩
      · have hox := hinv.frames_ok x (List.mem_cons_of_mem _ hx)
        exact ⟨hox.u_lt, hox.walk, hox.no_backtrack, List.mem_append_left _ hox.u_mem,
          hox.idx_le, fun q hq hqpe => List.mem_append_left _ (hox.parent_visited q hq hqpe)⟩
  · refine ⟨by simp [frChild, frAdv], ?_⟩
    cases rest with
    | nil => trivial
    | cons b bs => exact hinv.mono
  · unfold dfsPotential
    rw [hst_split]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.sub_zero, frChild, frAdv]
    omega

/-- Transition 3 (frame finished): pop `fr`. -/
theorem dfsStack_step_pop {G : Multigraph} {F : Finset ℕ} {r : ℕ} {ord : List ℕ}
    {fr : ProgDfsFrame} {rest : List ProgDfsFrame}
    (hinv : ProgDfsStackInv G F r ord (fr :: rest))
    (hd : fr.idx = (incidentEdges G F fr.u).length) :
    ProgDfsStackInv G F r ord rest ∧
    dfsPotential G F rest + 1 = dfsPotential G F (fr :: rest) := by
  have hrem_nil : frameRemOrd G F fr = [] := by
    unfold frameRemOrd
    rw [hd, List.drop_length]; rfl
  have hst_eq : stackRemOrd G F (fr :: rest) = stackRemOrd G F rest := by
    simp only [stackRemOrd, List.flatMap_cons, hrem_nil, List.nil_append]
  refine ⟨⟨by rw [← hst_eq]; exact hinv.ord_eq,
    fun x hx => hinv.frames_ok x (List.mem_cons_of_mem _ hx), ?_⟩, ?_⟩
  · cases rest with
    | nil => trivial
    | cons b bs => exact hinv.mono.2
  · unfold dfsPotential
    rw [hst_eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons, hd, Nat.sub_self, Nat.zero_add]
    omega

/-- Exit condition: when the stack is empty, `ord = dfsOrder G F r`. -/
theorem dfsStack_done {G : Multigraph} {F : Finset ℕ} {r : ℕ} {ord : List ℕ}
    (hinv : ProgDfsStackInv G F r ord []) :
    ord = dfsOrder G F r := by
  simpa [stackRemOrd] using hinv.ord_eq

end Arboricity.Choose
