module

public import Arboricity.Star.ProgRecoverTails
public import WordRAM.Std.Bfs
import Arboricity.Graph.Walks

/-!
# Star insertion, Step 5 (math): BFS for `R` and `S = R ∪ {r}`

This file proves the mathematical bridge between Section 3.4 / Section 3.5 of
Section 3 (`reachableSet` and `tightSet` in `Arboricity/Star/Defs.lean`) and
breadth-first search via `WordRAM.Std.bfs`:

We form a directed graph on `H.n + 1` vertices with super-source `H.n`:
* For each vertex `u < H.n` and each old edge `e` with chosen tail `u` and other endpoint `w`, we
  add the directed edge `(u, w)` (`oldDirPairs H r t`).
* For each rejected new edge `e` (`t e = none`), we add the directed edge
  `(H.n, newEdgeOther H r e)` (`rejSourcePairs H r t`).

We prove (`path_tightBfs_iff_isReachableFromRejected`) that a vertex `w < H.n` is reachable from
`H.n` in this graph (`WordRAM.Std.Path`) if and only if `IsReachableFromRejected H r t w`.
Consequently, from `BfsDist (H.n + 1) (adjOf (tightBfsEdges H r t)) H.n D`:
* filtering `List.range H.n` by `D[v] < H.n + 1` produces `reachableSet H r t` (`R`);
* filtering `List.range H.n` by `D[v] < H.n + 1 ∨ v = r` produces a duplicate-free list whose
  `toFinset` is `tightSet H r t` (`S = R ∪ {r}`).
-/

@[expose] public section

open WordRAM.Std

namespace Arboricity.Star

/-! ### Directed old edges and super-source edges for Step 5 -/

/-- The endpoint of edge `e` other than `u` (when `u` is an endpoint of `e`). -/
def otherEnd (H : Multigraph) (e u : ℕ) : ℕ :=
  if edgeFst H e = u then edgeSnd H e else edgeFst H e

/-- Directed old edges leaving vertex `u` from a sublist `P` of `acceptedByTail H t u`. -/
def oldDirPairsOf (H : Multigraph) (r u : ℕ) (P : List ℕ) : List (ℕ × ℕ) :=
  P.filterMap fun e => if otherEnd H e u = r then none else some (u, otherEnd H e u)

/-- Directed old edges leaving vertex `u` under tail choice `t`. -/
def oldDirPairsAt (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  oldDirPairsOf H r u (acceptedByTail H t u)

/-- Directed old edges leaving vertices `0 .. i - 1`. -/
def oldDirPairsPrefix (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap (oldDirPairsAt H r t)

/-- All directed old edges under tail choice `t`. -/
def oldDirPairs (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) : List (ℕ × ℕ) :=
  oldDirPairsPrefix H r t H.n

/-- Directed edges from the super-source `H.n` to the non-`r` endpoints of the first `i`
rejected edges. -/
def rejSourcePairsPrefix (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  ((rejectedList H t).take i).map fun e => (H.n, newEdgeOther H r e)

/-- Directed edges from the super-source `H.n` to the non-`r` endpoints of all rejected edges. -/
def rejSourcePairs (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) : List (ℕ × ℕ) :=
  (rejectedList H t).map fun e => (H.n, newEdgeOther H r e)

/-- All directed edges of the Step 5 BFS graph on `H.n + 1` vertices. -/
def tightBfsEdges (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) : List (ℕ × ℕ) :=
  oldDirPairs H r t ++ rejSourcePairs H r t

/-- The list of vertices in `R` (`D[v] < n + 1`) extracted from BFS distances `D`. -/
def reachableListOfDist (n : ℕ) (D : List ℕ) : List ℕ :=
  (List.range n).filter fun v => D.getD v 0 < n + 1

/-- The list of vertices in `S = R ∪ {r}` extracted from BFS distances `D`, up to vertex `i`. -/
def tightListPrefix (n r : ℕ) (D : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun v => D.getD v 0 < n + 1 ∨ v = r

/-- The list of vertices in `S = R ∪ {r}` extracted from BFS distances `D`. -/
def tightListOfDist (n r : ℕ) (D : List ℕ) : List ℕ :=
  tightListPrefix n r D n

/-! ### Prefix and length lemmas -/

theorem oldDirPairsOf_nil (H : Multigraph) (r u : ℕ) : oldDirPairsOf H r u [] = [] := rfl

theorem oldDirPairsOf_take_succ (H : Multigraph) (r u : ℕ) (P : List ℕ) {i : ℕ}
    (hi : i < P.length) :
    oldDirPairsOf H r u (P.take (i + 1)) =
      let e := P.getD i 0
      let w := otherEnd H e u
      if w = r then oldDirPairsOf H r u (P.take i)
      else oldDirPairsOf H r u (P.take i) ++ [(u, w)] := by
  simp only [oldDirPairsOf, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.getD_eq_getElem _ _ hi]
  split_ifs <;> simp

theorem oldDirPairsPrefix_zero (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) :
    oldDirPairsPrefix H r t 0 = [] := rfl

theorem oldDirPairsPrefix_succ (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (u : ℕ) :
    oldDirPairsPrefix H r t (u + 1) = oldDirPairsPrefix H r t u ++ oldDirPairsAt H r t u := by
  simp [oldDirPairsPrefix, List.range_succ, List.flatMap_append]

theorem rejSourcePairsPrefix_zero (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) :
    rejSourcePairsPrefix H r t 0 = [] := rfl

theorem rejSourcePairsPrefix_end (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) :
    rejSourcePairsPrefix H r t (rejectedList H t).length = rejSourcePairs H r t := by
  simp [rejSourcePairsPrefix, rejSourcePairs]

theorem rejSourcePairsPrefix_succ (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) {i : ℕ}
    (hi : i < (rejectedList H t).length) :
    rejSourcePairsPrefix H r t (i + 1) =
      rejSourcePairsPrefix H r t i ++ [(H.n, newEdgeOther H r ((rejectedList H t).getD i 0))] := by
  simp only [rejSourcePairsPrefix, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.getD_eq_getElem _ _ hi]

theorem tightListPrefix_zero (n r : ℕ) (D : List ℕ) : tightListPrefix n r D 0 = [] := rfl

theorem tightListPrefix_succ_pos {n r : ℕ} {D : List ℕ} {v : ℕ}
    (h : D.getD v 0 < n + 1 ∨ v = r) :
    tightListPrefix n r D (v + 1) = tightListPrefix n r D v ++ [v] := by
  simp only [tightListPrefix, List.range_succ, List.filter_append, List.filter_cons,
    List.filter_nil, h, decide_true, ↓reduceIte]

theorem tightListPrefix_succ_neg {n r : ℕ} {D : List ℕ} {v : ℕ}
    (h : ¬ (D.getD v 0 < n + 1 ∨ v = r)) :
    tightListPrefix n r D (v + 1) = tightListPrefix n r D v := by
  simp only [tightListPrefix, List.range_succ, List.filter_append, List.filter_cons,
    List.filter_nil, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem length_tightListPrefix_le (n r : ℕ) (D : List ℕ) (i : ℕ) :
    (tightListPrefix n r D i).length ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

theorem length_oldDirPairsOf_le (H : Multigraph) (r u : ℕ) (P : List ℕ) :
    (oldDirPairsOf H r u P).length ≤ P.length := by
  induction P with
  | nil => simp [oldDirPairsOf]
  | cons e es ih =>
    unfold oldDirPairsOf at ih ⊢
    simp only [List.filterMap_cons, List.length_cons]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem length_oldDirPairsPrefix_le (H : Multigraph) (r : ℕ) (t : ℕ → Option ℕ) (u : ℕ) :
    (oldDirPairsPrefix H r t u).length ≤ start (acceptedByTail H t) u := by
  induction u with
  | zero => simp [oldDirPairsPrefix, start]
  | succ u ih =>
    rw [oldDirPairsPrefix_succ, List.length_append, start_succ]
    have : (oldDirPairsAt H r t u).length ≤ (acceptedByTail H t u).length :=
      length_oldDirPairsOf_le H r u (acceptedByTail H t u)
    omega

theorem length_oldDirPairs_le {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {t : ℕ → Option ℕ}
    (ht : IsTailChoice H k r t) :
    (oldDirPairs H r t).length ≤ (acceptedPairs H t).length := by
  have hfit : ∀ p ∈ acceptedPairs H t, p.1 < H.n := by
    rintro ⟨v, e⟩ hp
    rw [mem_acceptedPairs_iff] at hp
    have hm := (ht.2.1 e hp.1 v hp.2).1
    rw [isMeeting_singleton_iff_of_lt hp.1] at hm
    rcases hm with h | h
    · rw [← h]; exact edgeFst_lt hV hp.1
    · rw [← h]; exact edgeSnd_lt hV hp.1
  calc (oldDirPairs H r t).length
      ≤ start (acceptedByTail H t) H.n := length_oldDirPairsPrefix_le H r t H.n
    _ = (acceptedPairs H t).length := start_acceptedByTail_eq hfit

theorem length_tightBfsEdges_le {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {t : ℕ → Option ℕ}
    (ht : IsTailChoice H k r t) :
    (tightBfsEdges H r t).length ≤ H.m := by
  unfold tightBfsEdges
  rw [List.length_append, rejSourcePairs, List.length_map]
  have h1 := length_oldDirPairs_le hV ht
  have h2 := length_acceptedPairs_add_rejectedList H t
  omega

/-! ### Endpoint and adjacency characterizations -/

private theorem otherEnd_joins {H : Multigraph} (hV : H.IsValid) {e u : ℕ}
    (he : e < H.m) (hm : H.IsMeeting {u} e) :
    H.Joins e u (otherEnd H e u) ∧ otherEnd H e u < H.n := by
  rw [isMeeting_singleton_iff_of_lt he] at hm
  have hlt1 := edgeFst_lt hV he
  have hlt2 := edgeSnd_lt hV he
  have hget : H.edges[e]? = some (edgeFst H e, edgeSnd H e) := by
    have hlen : e < H.edges.length := he
    simp [edgeFst, edgeSnd, List.getElem?_eq_getElem hlen]
  unfold otherEnd
  split_ifs with h1
  · exact ⟨Or.inl (by rw [← h1]; exact hget), hlt2⟩
  · rcases hm with h | h
    · exact absurd h h1
    · exact ⟨Or.inr (by rw [← h]; exact hget), hlt1⟩

theorem tightBfsEdges_bounds {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {t : ℕ → Option ℕ}
    (ht : IsTailChoice H k r t) :
    ∀ p ∈ tightBfsEdges H r t, p.1 < H.n + 1 ∧ p.2 < H.n := by
  intro p hp
  unfold tightBfsEdges at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · unfold oldDirPairs oldDirPairsPrefix at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨u, hu, hmem⟩ := hp
    rw [List.mem_range] at hu
    unfold oldDirPairsAt oldDirPairsOf at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨e, he, hsome⟩ := hmem
    split_ifs at hsome with hr
    cases hsome
    have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he).1
    have hte : t e = some u := by simpa [acceptedByTail] using (List.mem_filter.mp he).2
    have hmeet := (ht.2.1 e he_lt u hte).1
    exact ⟨by omega, (otherEnd_joins hV he_lt hmeet).2⟩
  · unfold rejSourcePairs at hp
    rw [List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he).1
    have hte : t e = none := by simpa [rejectedList] using (List.mem_filter.mp he).2
    have hmeet : H.IsMeeting {r} e := by
      by_contra hnm
      have hsome := ht.1 e he_lt hnm
      simp [hte] at hsome
    exact ⟨by omega, (newEdgeOther_lt_and_ne hV he_lt hmeet).1⟩

theorem adjOf_tightBfsEdges_lt {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {t : ℕ → Option ℕ}
    (ht : IsTailChoice H k r t) {u : ℕ} :
    ∀ v ∈ adjOf (tightBfsEdges H r t) u, v < H.n + 1 := by
  intro v hv
  unfold adjOf at hv
  rw [List.mem_map] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  have hp' := (List.mem_filter.mp hp).1
  have hb := tightBfsEdges_bounds hV ht p hp'
  omega

theorem mem_adjOf_tightBfsEdges_of_lt {H : Multigraph} (hV : H.IsValid) {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {u v : ℕ} (hu : u < H.n) :
    v ∈ adjOf (tightBfsEdges H r t) u ↔ DirectedOldStep H r t u v := by
  unfold adjOf
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ⟨hp_mem, hp_fst⟩ := List.mem_filter.mp hp
    simp only [decide_eq_true_eq] at hp_fst
    unfold tightBfsEdges at hp_mem
    rw [List.mem_append] at hp_mem
    rcases hp_mem with hp_old | hp_rej
    · unfold oldDirPairs oldDirPairsPrefix at hp_old
      rw [List.mem_flatMap] at hp_old
      obtain ⟨u', hu', hmem⟩ := hp_old
      unfold oldDirPairsAt oldDirPairsOf at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨e, he, hsome⟩ := hmem
      split_ifs at hsome with hwr
      cases hsome
      dsimp only at hp_fst; subst u'
      have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he).1
      have hte : t e = some u := by simpa [acceptedByTail] using (List.mem_filter.mp he).2
      have ⟨hmeet, hune⟩ := ht.2.1 e he_lt u hte
      have ⟨hj, _⟩ := otherEnd_joins hV he_lt hmeet
      have hnm : ¬ H.IsMeeting {r} e := by
        rw [isMeeting_singleton_iff_of_lt he_lt]
        have hne := edgeFst_ne_edgeSnd hV he_lt
        rw [isMeeting_singleton_iff_of_lt he_lt] at hmeet
        unfold otherEnd at hwr
        split_ifs at hwr with hf
        · rintro (h | h) <;> omega
        · rcases hmeet with h | h
          · exact absurd h hf
          · rintro (h' | h') <;> omega
      exact ⟨e, he_lt, hnm, hte, hj⟩
    · unfold rejSourcePairs at hp_rej
      rw [List.mem_map] at hp_rej
      obtain ⟨e, _, rfl⟩ := hp_rej
      dsimp only at hp_fst; omega
  · rintro ⟨e, he_lt, hnm, hte, hj⟩
    have hv_eq : otherEnd H e u = v := by
      have hmeet : H.IsMeeting {u} e := by
        rcases hj with h | h <;> simp [Multigraph.IsMeeting, h]
      have ⟨hj', _⟩ := otherEnd_joins hV he_lt hmeet
      rcases Multigraph.Joins.eq_endpoints hj hj' with ⟨_, h⟩ | ⟨huv, _⟩
      · exact h.symm
      · exfalso; rw [← huv] at hj'; exact hV.not_joins_self hj'
    have hvr : v ≠ r := by
      intro h; subst h
      apply hnm
      rcases hj with h | h <;> simp [Multigraph.IsMeeting, h]
    refine ⟨(u, v), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
    unfold tightBfsEdges
    apply List.mem_append_left
    unfold oldDirPairs oldDirPairsPrefix
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    unfold oldDirPairsAt oldDirPairsOf
    rw [List.mem_filterMap]
    refine ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he_lt, by simp [hte]⟩, ?_⟩
    simp [hv_eq, hvr]

theorem mem_adjOf_tightBfsEdges_source {H : Multigraph} {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {v : ℕ} :
    v ∈ adjOf (tightBfsEdges H r t) H.n ↔
      ∃ e < H.m, H.IsMeeting {r} e ∧ t e = none ∧ newEdgeOther H r e = v := by
  unfold adjOf
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ⟨hp_mem, hp_fst⟩ := List.mem_filter.mp hp
    simp only [decide_eq_true_eq] at hp_fst
    unfold tightBfsEdges at hp_mem
    rw [List.mem_append] at hp_mem
    rcases hp_mem with hp_old | hp_rej
    · unfold oldDirPairs oldDirPairsPrefix at hp_old
      rw [List.mem_flatMap] at hp_old
      obtain ⟨u, hu, hmem⟩ := hp_old
      rw [List.mem_range] at hu
      unfold oldDirPairsAt oldDirPairsOf at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨e, _, hsome⟩ := hmem
      split_ifs at hsome
      cases hsome; dsimp only at hp_fst; omega
    · unfold rejSourcePairs at hp_rej
      rw [List.mem_map] at hp_rej
      obtain ⟨e, he, rfl⟩ := hp_rej
      have he_lt : e < H.m := List.mem_range.mp (List.mem_filter.mp he).1
      have hte : t e = none := by simpa [rejectedList] using (List.mem_filter.mp he).2
      have hmeet : H.IsMeeting {r} e := by
        by_contra hnm
        have hsome := ht.1 e he_lt hnm
        simp [hte] at hsome
      exact ⟨e, he_lt, hmeet, hte, rfl⟩
  · rintro ⟨e, he_lt, _, hte, rfl⟩
    refine ⟨(H.n, newEdgeOther H r e), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
    unfold tightBfsEdges
    apply List.mem_append_right
    unfold rejSourcePairs
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he_lt, by simp [hte]⟩, rfl⟩

/-! ### Exact equivalence between `WordRAM.Std.Path` and `IsReachableFromRejected` -/

private theorem isDirectedOldWalk_append_step {H : Multigraph} {r : ℕ} {t : ℕ → Option ℕ}
    {u v w e : ℕ} {steps : List (ℕ × ℕ)}
    (hw : IsDirectedOldWalk H r t u steps v)
    (he : e < H.m) (hnm : ¬ H.IsMeeting {r} e) (ht : t e = some v) (hj : H.Joins e v w) :
    IsDirectedOldWalk H r t u (steps ++ [(e, w)]) w := by
  induction hw with
  | nil _ => exact .cons he hnm ht hj (.nil w)
  | cons he' hnm' ht' hj' _ ih => exact .cons he' hnm' ht' hj' (ih ht hj)

private theorem path_tightBfs_le_n {H : Multigraph} (hV : H.IsValid) {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {w len : ℕ}
    (hp : WordRAM.Std.Path (adjOf (tightBfsEdges H r t)) H.n w len) : w ≤ H.n := by
  cases hp with
  | refl => exact le_rfl
  | step _ hmem =>
    unfold adjOf at hmem
    rw [List.mem_map] at hmem
    obtain ⟨p, hp', rfl⟩ := hmem
    have hb := tightBfsEdges_bounds hV ht p (List.mem_filter.mp hp').1
    omega

/-- **Exact reachability equivalence**: for `w < H.n`, `w` is reachable from super-source `H.n`
in `adjOf (tightBfsEdges H r t)` if and only if `IsReachableFromRejected H r t w`. -/
theorem path_tightBfs_iff_isReachableFromRejected {H : Multigraph} (hV : H.IsValid) {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {w : ℕ} (hw : w < H.n) :
    (∃ len, WordRAM.Std.Path (adjOf (tightBfsEdges H r t)) H.n w len) ↔
      IsReachableFromRejected H r t w := by
  constructor
  · rintro ⟨len, hp⟩
    induction hp with
    | refl => omega
    | @step u v len' hp' hmem ih =>
      have hu_le : u ≤ H.n := path_tightBfs_le_n hV ht hp'
      rcases Nat.eq_or_lt_of_le hu_le with rfl | hu_lt
      · obtain ⟨e, he_lt, hmeet, hte, hother⟩ := (mem_adjOf_tightBfsEdges_source ht).mp hmem
        exact ⟨e, he_lt, hmeet, hte, [], by rw [hother]; exact .nil v⟩
      · obtain ⟨e0, he0, hm0, ht0, steps, hwalk⟩ := ih hu_lt
        obtain ⟨e, he_lt, hnm, hte, hj⟩ := (mem_adjOf_tightBfsEdges_of_lt hV ht hu_lt).mp hmem
        exact ⟨e0, he0, hm0, ht0, steps ++ [(e, v)],
          isDirectedOldWalk_append_step hwalk he_lt hnm hte hj⟩
  · rintro ⟨e0, he0, hm0, ht0, steps, hwalk⟩
    have hbase : ∃ len, WordRAM.Std.Path (adjOf (tightBfsEdges H r t)) H.n (newEdgeOther H r e0) len :=
      ⟨1, WordRAM.Std.Path.step WordRAM.Std.Path.refl
        ((mem_adjOf_tightBfsEdges_source ht).mpr ⟨e0, he0, hm0, ht0, rfl⟩)⟩
    have hstep_walk : ∀ {a b : ℕ} {st : List (ℕ × ℕ)},
        IsDirectedOldWalk H r t a st b →
        (∃ len, WordRAM.Std.Path (adjOf (tightBfsEdges H r t)) H.n a len) →
        ∃ len, WordRAM.Std.Path (adjOf (tightBfsEdges H r t)) H.n b len := by
      intro a b st hwk
      induction hwk with
      | nil _ => exact id
      | @cons u v w' e rest he_lt hnm hte hj _ ih =>
        intro ⟨len, hp⟩
        have hu_lt : u < H.n := (Multigraph.Joins.endpoints_lt hV hj).1
        have hmem : v ∈ adjOf (tightBfsEdges H r t) u :=
          (mem_adjOf_tightBfsEdges_of_lt hV ht hu_lt).mpr ⟨e, he_lt, hnm, hte, hj⟩
        exact ih ⟨len + 1, WordRAM.Std.Path.step hp hmem⟩
    exact hstep_walk hwalk hbase

/-- Filtering `0 .. n - 1` by `D[v] < n + 1` gives `reachableSet H r t`. -/
theorem reachableListOfDist_toFinset {H : Multigraph} (hV : H.IsValid) {k r : ℕ}
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {D : List ℕ}
    (hD : BfsDist (H.n + 1) (adjOf (tightBfsEdges H r t)) H.n D) :
    (reachableListOfDist H.n D).toFinset = reachableSet H r t := by
  ext w
  simp only [reachableListOfDist, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, reachableSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hw, hlt⟩
    refine ⟨hw, (path_tightBfs_iff_isReachableFromRejected hV ht hw).mp ?_⟩
    rcases hD.2 w (by omega) with ⟨heq, _⟩ | ⟨_, hp, _⟩
    · omega
    · exact ⟨D.getD w 0, hp⟩
  · rintro ⟨hw, hreach⟩
    refine ⟨hw, ?_⟩
    obtain ⟨len, hp⟩ := (path_tightBfs_iff_isReachableFromRejected hV ht hw).mpr hreach
    rcases hD.2 w (by omega) with ⟨_, hno⟩ | ⟨hlt, _⟩
    · exact absurd hp (hno len)
    · exact hlt

/-- Filtering `0 .. n - 1` by `D[v] < n + 1 ∨ v = r` gives a duplicate-free list whose `toFinset`
is `tightSet H r t`. -/
theorem tightListOfDist_toFinset {H : Multigraph} (hV : H.IsValid) {k r : ℕ} (hr : r < H.n)
    {t : ℕ → Option ℕ} (ht : IsTailChoice H k r t) {D : List ℕ}
    (hD : BfsDist (H.n + 1) (adjOf (tightBfsEdges H r t)) H.n D) :
    (tightListOfDist H.n r D).toFinset = tightSet H r t ∧
      (tightListOfDist H.n r D).Nodup := by
  refine ⟨?_, List.nodup_range.filter _⟩
  have hR := reachableListOfDist_toFinset hV ht hD
  ext w
  simp only [tightListOfDist, tightListPrefix, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, tightSet, Finset.mem_insert, ← hR, reachableListOfDist]
  constructor
  · rintro ⟨hw, hlt | rfl⟩
    · exact Or.inr ⟨hw, hlt⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hw, hlt⟩)
    · exact ⟨hr, Or.inr rfl⟩
    · exact ⟨hw, Or.inl hlt⟩

end Arboricity.Star
