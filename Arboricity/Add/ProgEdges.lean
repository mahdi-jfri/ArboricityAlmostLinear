module

public import Arboricity.Add.ProgEdgeStore
public import WordRAM.Module

/-!
# Constant-time edge linked lists and `edgesMod`

This file implements the linked edge lists of Section 4.4 ("Data structures and running time")
of *Constructive Arboricity in Almost-Linear Time*:

> Every edge list is a linked list with first and last pointers, so list concatenation in Steps 4
> and 6 takes constant time.

* `edgeSeg aNext m L nxt` and `edgeList aNext m h L`: a singly linked list of edge indices `L`
  with first and last pointers at `h` and `h + 1` (using `m` as null sentinel), owning only the
  `aNext + e` cells for `e ∈ L` so disjoint edge lists frame automatically in separation logic.
  Because cells are disjoint, `edgeList` automatically entails `L.Nodup` (`edgeList_nodup`), and
  any two starred `edgeList`s are disjoint (`edgeList_disjoint`).
* Operations: `edgeListNew`, `edgeListIsEmpty`, `edgeListAppend`, `edgeListPop`, `edgeListConcat`
  (`O(1)` each).
* `edgesMod`: the `WordRAM.Module` bundling all edge-store and edge-list procedures, with
  `edgesMod_meets` and `edgesMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Add

/-! ### Linked edge lists (`edgeSeg`, `edgeList`) -/

/-- A singly linked segment of edge indices `L` in the `next` array at `aNext`, owning only the
cells `aNext + e` for `e ∈ L`, ending with `next[last] = nxt`. -/
def edgeSeg (aNext m : ℕ) : List ℕ → ℕ → Assn
  | [], _ => 1
  | [e], nxt => ⌜e < m⌝ * (aNext + e ↦ nxt)
  | e :: e' :: rest, nxt => ⌜e < m⌝ * (aNext + e ↦ e') * edgeSeg aNext m (e' :: rest) nxt

theorem edgeSeg_nil (aNext m nxt : ℕ) : edgeSeg aNext m [] nxt = 1 := rfl

theorem edgeSeg_singleton (aNext m e nxt : ℕ) :
    edgeSeg aNext m [e] nxt = ⌜e < m⌝ * (aNext + e ↦ nxt) := rfl

theorem edgeSeg_cons (aNext m e : ℕ) (rest : List ℕ) (nxt : ℕ) :
    edgeSeg aNext m (e :: rest) nxt =
      ⌜e < m⌝ * (aNext + e ↦ rest.headD nxt) * edgeSeg aNext m rest nxt := by
  cases rest with
  | nil => simp [edgeSeg]
  | cons e' ys => simp [edgeSeg]

theorem edgeSeg_append (aNext m : ℕ) (L₁ L₂ : List ℕ) (nxt : ℕ) :
    edgeSeg aNext m (L₁ ++ L₂) nxt =
      edgeSeg aNext m L₁ (L₂.headD nxt) * edgeSeg aNext m L₂ nxt := by
  induction L₁ with
  | nil => simp [edgeSeg]
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [List.singleton_append, edgeSeg_cons, edgeSeg_nil, List.headD_nil, mul_one]
    | cons e' ys =>
      simp only [List.cons_append, edgeSeg] at ih ⊢
      rw [ih]; simp only [mul_assoc]

theorem edgeSeg_snoc (aNext m : ℕ) (L : List ℕ) (e nxt : ℕ) :
    edgeSeg aNext m (L ++ [e]) nxt = edgeSeg aNext m L e * (⌜e < m⌝ * (aNext + e ↦ nxt)) := by
  rw [edgeSeg_append, List.headD_cons, edgeSeg_singleton]

theorem noDebt_edgeSeg (aNext m : ℕ) (L : List ℕ) (nxt : ℕ) :
    Assn.NoDebt (edgeSeg aNext m L nxt) := by
  induction L with
  | nil => exact Assn.noDebt_one
  | cons e rest ih =>
    rw [edgeSeg_cons]
    exact ((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul ih

instance Affine.edgeSeg {aNext m : ℕ} {L : List ℕ} {nxt : ℕ} :
    Affine (edgeSeg aNext m L nxt) :=
  ⟨noDebt_edgeSeg aNext m L nxt⟩

theorem edgeSeg_all_lt (aNext m : ℕ) (L : List ℕ) (nxt : ℕ) :
    edgeSeg aNext m L nxt ≤ ⌜∀ e ∈ L, e < m⌝ * ⊤ := by
  induction L with
  | nil =>
    rw [edgeSeg_nil]
    exact Assn.le_pure_mul (by simp) le_top
  | cons e rest ih =>
    rw [edgeSeg_cons]
    intro h c hx
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hp1, hp2⟩ := hx
    obtain ⟨h₁a, h₁b, c₁a, c₁b, _, rfl, rfl, ⟨he, rfl, rfl⟩, _⟩ := hp1
    obtain ⟨hrest, _⟩ := Assn.pure_mul_apply.mp (ih _ _ hp2)
    exact Assn.pure_mul_apply.mpr ⟨fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact he
      · exact hrest x hmem, trivial⟩

private theorem edgeSeg_mem_dom {aNext m nxt : ℕ} {L : List ℕ} {h : Heap} {c : ℤ}
    (hx : edgeSeg aNext m L nxt h c) {e : ℕ} (he : e ∈ L) : h (aNext + e) ≠ none := by
  induction L generalizing h c with
  | nil => cases he
  | cons x rest ih =>
    rw [edgeSeg_cons] at hx
    obtain ⟨h₁, h₂, c₁, c₂, _, rfl, rfl, hp1, hp2⟩ := hx
    obtain ⟨h₁a, h₁b, c₁a, c₁b, _, rfl, rfl, ⟨_, rfl, rfl⟩, hpt⟩ := hp1
    rcases List.mem_cons.1 he with rfl | hmem
    · obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hpt
      simp [Heap.union, Heap.empty, Heap.single]
    · have hne := ih hp2 hmem
      simp only [Heap.union, Heap.empty]
      cases h₁b (aNext + e) <;> simp [hne]

theorem edgeSeg_nodup (aNext m : ℕ) (L : List ℕ) (nxt : ℕ) :
    edgeSeg aNext m L nxt ≤ ⌜L.Nodup⌝ * edgeSeg aNext m L nxt := by
  intro h c hx
  refine Assn.pure_mul_apply.mpr ⟨?_, hx⟩
  induction L generalizing h c with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    rw [edgeSeg_cons] at hx
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hp1, hp2⟩ := hx
    obtain ⟨h₁a, h₁b, c₁a, c₁b, _, rfl, rfl, ⟨_, rfl, rfl⟩, hpt⟩ := hp1
    obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hpt
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih h₂ c₂ hp2⟩
    have h2ne := edgeSeg_mem_dom hp2 hmem
    rcases hd (aNext + e) with h1none | h2none
    · simp [Heap.union, Heap.empty, Heap.single] at h1none
    · exact h2ne h2none

theorem edgeSeg_disjoint (aNext m : ℕ) (L₁ L₂ : List ℕ) (nxt₁ nxt₂ : ℕ) :
    edgeSeg aNext m L₁ nxt₁ * edgeSeg aNext m L₂ nxt₂ ≤
      ⌜Disjoint L₁.toFinset L₂.toFinset⌝ *
      (edgeSeg aNext m L₁ nxt₁ * edgeSeg aNext m L₂ nxt₂) := by
  intro h c hx
  refine Assn.pure_mul_apply.mpr ⟨?_, hx⟩
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hx1, hx2⟩ := hx
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1ne := edgeSeg_mem_dom hx1 (List.mem_toFinset.1 he1)
  have h2ne := edgeSeg_mem_dom hx2 (List.mem_toFinset.1 he2)
  rcases hd (aNext + e) with h1 | h2
  · exact h1ne h1
  · exact h2ne h2

/-- An edge linked list `L` with 2-word header at `h` (`first` at `h`, `last` at `h + 1`, using
`m` as null sentinel) and `next` pointers owned in `aNext`. -/
def edgeList (aNext m h : ℕ) (L : List ℕ) : Assn :=
  (h ↦ L.headD m) * (h + 1 ↦ L.getLastD m) * edgeSeg aNext m L m

theorem edgeList_eq (aNext m h : ℕ) (L : List ℕ) :
    edgeList aNext m h L = (h ↦ L.headD m) * (h + 1 ↦ L.getLastD m) * edgeSeg aNext m L m := rfl

theorem edgeList_nil (aNext m h : ℕ) :
    edgeList aNext m h [] = (h ↦ m) * (h + 1 ↦ m) := by
  simp [edgeList, edgeSeg]

theorem noDebt_edgeList (aNext m h : ℕ) (L : List ℕ) : Assn.NoDebt (edgeList aNext m h L) :=
  ((Assn.noDebt_pointsTo _ _).mul (Assn.noDebt_pointsTo _ _)).mul (noDebt_edgeSeg _ _ _ _)

instance Affine.edgeList {aNext m h : ℕ} {L : List ℕ} : Affine (edgeList aNext m h L) :=
  ⟨noDebt_edgeList aNext m h L⟩

theorem edgeList_all_lt_eq (aNext m h : ℕ) (L : List ℕ) :
    edgeList aNext m h L = ⌜∀ e ∈ L, e < m⌝ * edgeList aNext m h L := by
  apply le_antisymm
  · intro g c hx
    obtain ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩ := hx
    obtain ⟨hall, _⟩ := Assn.pure_mul_apply.mp (edgeSeg_all_lt aNext m L m g₂ c₂ h2)
    exact Assn.pure_mul_apply.mpr ⟨hall, ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩⟩
  · exact Assn.pure_mul_le.mpr fun _ => le_rfl

theorem edgeList_nodup (aNext m h : ℕ) (L : List ℕ) :
    edgeList aNext m h L ≤ ⌜L.Nodup⌝ * edgeList aNext m h L := by
  intro g c hx
  obtain ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩ := hx
  obtain ⟨hnd, _⟩ := Assn.pure_mul_apply.mp (edgeSeg_nodup aNext m L m g₂ c₂ h2)
  exact Assn.pure_mul_apply.mpr ⟨hnd, ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩⟩

theorem edgeList_disjoint (aNext m h₁ h₂ : ℕ) (L₁ L₂ : List ℕ) :
    edgeList aNext m h₁ L₁ * edgeList aNext m h₂ L₂ ≤
      ⌜Disjoint L₁.toFinset L₂.toFinset⌝ *
      (edgeList aNext m h₁ L₁ * edgeList aNext m h₂ L₂) := by
  intro g c hx
  refine Assn.pure_mul_apply.mpr ⟨?_, hx⟩
  obtain ⟨ga, gb, ca, cb, hd, rfl, rfl, hxa, hxb⟩ := hx
  obtain ⟨ga1, ga2, ca1, ca2, _, rfl, rfl, _, hseg1⟩ := hxa
  obtain ⟨gb1, gb2, cb1, cb2, _, rfl, rfl, _, hseg2⟩ := hxb
  have hseg_hd : ga2.Disjoint gb2 := by
    intro a
    rcases hd a with ha | hb
    · left; simp only [Heap.union] at ha
      cases hga1 : ga1 a with
      | none => simpa [hga1] using ha
      | some _ => simp [hga1] at ha
    · right; simp only [Heap.union] at hb
      cases hgb1 : gb1 a with
      | none => simpa [hgb1] using hb
      | some _ => simp [hgb1] at hb
  have hmul : (edgeSeg aNext m L₁ m * edgeSeg aNext m L₂ m) (ga2.union gb2) (ca2 + cb2) :=
    ⟨ga2, gb2, ca2, cb2, hseg_hd, rfl, rfl, hseg1, hseg2⟩
  exact (Assn.pure_mul_apply.mp (edgeSeg_disjoint aNext m L₁ L₂ m m _ _ hmul)).1

theorem getLastD_eq_getLast {L : List ℕ} (hne : L ≠ []) (m : ℕ) :
    L.getLastD m = L.getLast hne := by
  induction L generalizing m with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have h := ih (List.cons_ne_nil y ys) x
      simpa only [List.getLastD_cons, List.getLast_cons (List.cons_ne_nil y ys)] using h

/-- Split a nonempty `edgeList` exposing its last element's `next` cell. -/
theorem edgeList_split_last {aNext m h : ℕ} {L : List ℕ} (hne : L ≠ []) :
    edgeList aNext m h L =
      ⌜L.getLast hne < m ∧ ∀ e ∈ L, e < m⌝ *
      (h ↦ L.headD m) * (h + 1 ↦ L.getLast hne) *
      edgeSeg aNext m L.dropLast (L.getLast hne) * (aNext + L.getLast hne ↦ m) := by
  have hseg : edgeSeg aNext m L m =
      edgeSeg aNext m L.dropLast (L.getLast hne) *
        (⌜L.getLast hne < m⌝ * (aNext + L.getLast hne ↦ m)) := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    exact edgeSeg_snoc aNext m L.dropLast (L.getLast hne) m
  rw [edgeList_all_lt_eq, edgeList, getLastD_eq_getLast hne m, hseg]
  apply le_antisymm
  · intro g c hx
    obtain ⟨hall, hg⟩ := Assn.pure_mul_apply.mp hx
    have hlt : L.getLast hne < m := hall _ (List.getLast_mem hne)
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hlt, hall⟩, ?_⟩
    rw [Assn.pure_of_holds hlt, one_mul] at hg
    simpa only [mul_assoc] using hg
  · simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hpair => ?_
    obtain ⟨hlt, hall⟩ := hpair
    rw [Assn.pure_of_holds hall, Assn.pure_of_holds hlt, one_mul, one_mul]

theorem getLastD_append_singleton (L : List ℕ) (e m : ℕ) : (L ++ [e]).getLastD m = e := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa using ih

theorem getLastD_append_of_ne_nil {L₁ L₂ : List ℕ} (hne : L₂ ≠ []) (m : ℕ) :
    (L₁ ++ L₂).getLastD m = L₂.getLastD m := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl hne
      | cons y ys => simp
    | cons y ys =>
      simp only [List.cons_append, List.getLastD_cons] at ih ⊢
      exact ih

theorem headD_append_of_ne_nil {L₁ L₂ : List ℕ} (hne : L₁ ≠ []) (m : ℕ) :
    (L₁ ++ L₂).headD m = L₁.headD m := by
  cases L₁ with
  | nil => exact absurd rfl hne
  | cons x xs => simp

theorem headD_eq_m_iff {L : List ℕ} {m : ℕ} (hall : ∀ e ∈ L, e < m) :
    L.headD m = m ↔ L = [] := by
  cases L with
  | nil => simp
  | cons e rest =>
    have he : e < m := hall e (List.mem_cons_self ..)
    simp only [List.headD_cons, reduceCtorEq, iff_false]
    omega

/-! ### `edgeListNew`: create an empty edge list in `O(1)` -/

wram_def edgeListNew (h, m) {
  mem[h] := m
  mem[h + 1] := m
  return 0
}

/-- Initialize a 2-word header at `h` as an empty edge list with sentinel `m`. -/
def edgeListNewSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (_aNext, m) args => ⨆ (h : ℕ), ⌜args = [h, m] ∧ m < 2 ^ w⌝ * Assn.block h 2
  post := fun (aNext, m) args r => ⨆ (h : ℕ), ⌜args = [h, m] ∧ r = 0⌝ * edgeList aNext m h []

theorem edgeListNew_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some edgeListNew) :
    Meets w p f ((edgeListNewSpec w).withCost fun _ _ => 25) := by
  sep_enter ⟨_aNext, m⟩ with hm
  have hblk : Assn.block h 2 = ⨆ (x : ℕ) (y : ℕ), (h ↦ x) * (h + 1 ↦ y) := by
    simp only [Assn.block]
    apply le_antisymm
    · refine iSup_le fun l => Assn.pure_mul_le.mpr fun hl => ?_
      match l, hl with
      | [x, y], _ =>
        exact Assn.le_iSup_of x (Assn.le_iSup_of y (by simp [Assn.list]))
    · refine iSup_le fun x => iSup_le fun y =>
        Assn.le_iSup_of [x, y] (by
          rw [Assn.pure_of_holds (show [x, y].length = 2 from rfl), one_mul]; simp [Assn.list])
  sep_apply hblk
  sep_step
  sep_step
  sep_step
  rw [edgeList_nil]
  sep_entail

/-! ### `edgeListIsEmpty`: test emptiness in `O(1)` -/

wram_def edgeListIsEmpty (h, m) {
  first := mem[h]
  if first == m {
    return 1
  }
  return 0
}

/-- Return `1` if the edge list at `h` is empty, `0` otherwise. -/
def edgeListIsEmptySpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (aNext, m, L) args => ⨆ (h : ℕ), ⌜args = [h, m] ∧ 1 < 2 ^ w⌝ * edgeList aNext m h L
  post := fun (aNext, m, L) args r => ⨆ (h : ℕ),
    ⌜args = [h, m] ∧ r = if L = [] then 1 else 0⌝ * edgeList aNext m h L

theorem edgeListIsEmpty_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some edgeListIsEmpty) :
    Meets w p f ((edgeListIsEmptySpec w).withCost fun _ _ => 20) := by
  sep_enter ⟨aNext, m, L⟩ with h1
  sep_apply edgeList_all_lt_eq aNext m h L
  sep_apply edgeList_eq aNext m h L
  sep_step
  sep_step
  · have hnil : L = [] := (headD_eq_m_iff h_1).1 hcond
    subst hnil
    sep_step
    rw [edgeList_nil]
    simp only [List.getLastD_nil, edgeSeg_nil]
    sep_entail
  · have hne : L ≠ [] := fun hn => hcond ((headD_eq_m_iff h_1).2 hn)
    sep_run
    rw [edgeList_eq]
    sep_entail

/-! ### `edgeListAppend`: append one edge in `O(1)` -/

wram_def edgeListAppend (aNext, m, h, e) {
  mem[aNext + e] := m
  first := mem[h]
  if first == m {
    mem[h] := e
    mem[h + 1] := e
  } else {
    last := mem[h + 1]
    mem[aNext + last] := e
    mem[h + 1] := e
  }
  return 0
}

/-- Append edge `e < m` (owning its `next` cell at `aNext + e`) to the end of `L` in `O(1)`. -/
def edgeListAppendSpec : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (m, L, oldNxt) args => ⨆ (aNext : ℕ) (h : ℕ) (e : ℕ),
    ⌜args = [aNext, m, h, e] ∧ e < m⌝ * edgeList aNext m h L * (aNext + e ↦ oldNxt)
  post := fun (m, L, _) args r => ⨆ (aNext : ℕ) (h : ℕ) (e : ℕ),
    ⌜args = [aNext, m, h, e] ∧ r = 0⌝ * edgeList aNext m h (L ++ [e])

theorem edgeListAppend_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some edgeListAppend) :
    Meets w p f (edgeListAppendSpec.withCost fun _ _ => 50) := by
  sep_enter ⟨m, L, oldNxt⟩ with he
  sep_apply edgeList_all_lt_eq aNext m h L
  sep_apply edgeList_eq aNext m h L
  sep_step
  sep_step
  sep_step
  · -- `L = []`
    have hnil : L = [] := (headD_eq_m_iff h_1).1 hcond
    subst hnil
    sep_run
    rw [edgeList_eq]
    simp only [List.headD_cons, List.getLastD_cons, List.getLastD_nil, edgeSeg_singleton,
      edgeSeg_nil, Assn.pure_of_holds he, one_mul]
    sep_entail
  · -- `L ≠ []`
    have hne : L ≠ [] := fun hn => hcond ((headD_eq_m_iff h_1).2 hn)
    have hback : (h ↦ L.headD m) * (h + 1 ↦ L.getLastD m) * edgeSeg aNext m L m =
        edgeList aNext m h L := rfl
    sep_apply hback
    sep_apply edgeList_split_last hne
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    rw [edgeList_eq, headD_append_of_ne_nil hne, getLastD_append_singleton,
      edgeSeg_snoc]
    have hrejoin : edgeSeg aNext m L e =
        edgeSeg aNext m L.dropLast (L.getLast hne) * (aNext + L.getLast hne ↦ e) := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [edgeSeg_snoc, Assn.pure_of_holds h_2, one_mul]
    rw [hrejoin, Assn.pure_of_holds he, one_mul]
    sep_entail

/-! ### `edgeListPop`: pop the front edge in `O(1)` -/

wram_def edgeListPop (aNext, m, h) {
  e := mem[h]
  nxt := mem[aNext + e]
  mem[h] := nxt
  if nxt == m {
    mem[h + 1] := m
  }
  return e
}

/-- Pop the first edge `e` of a nonempty edge list `e :: rest`, returning `e` and releasing its
`next` cell `aNext + e`. -/
def edgeListPopSpec : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (m, e, rest) args => ⨆ (aNext : ℕ) (h : ℕ),
    ⌜args = [aNext, m, h]⌝ * edgeList aNext m h (e :: rest)
  post := fun (m, e, rest) args r => ⨆ (aNext : ℕ) (h : ℕ),
    ⌜args = [aNext, m, h] ∧ r = e ∧ e < m⌝ *
    edgeList aNext m h rest * (aNext + e ↦ rest.headD m)

theorem edgeListPop_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some edgeListPop) :
    Meets w p f (edgeListPopSpec.withCost fun _ _ => 40) := by
  sep_enter ⟨m, e, rest⟩
  sep_apply edgeList_eq aNext m h (e :: rest)
  sep_apply edgeSeg_cons aNext m e rest m
  have hrest_lt : edgeSeg aNext m rest m = ⌜∀ x ∈ rest, x < m⌝ * edgeSeg aNext m rest m := by
    apply le_antisymm
    · intro g c hx
      obtain ⟨hall, _⟩ := Assn.pure_mul_apply.mp (edgeSeg_all_lt aNext m rest m g c hx)
      exact Assn.pure_mul_apply.mpr ⟨hall, hx⟩
    · exact Assn.pure_mul_le.mpr fun _ => le_rfl
  sep_apply hrest_lt
  sep_step
  have he1 : e_1 = e := he_1
  subst he1
  sep_step
  sep_step
  sep_step
  · have hnil : rest = [] := (headD_eq_m_iff h_2).1 hcond
    subst hnil
    sep_run
    rw [edgeList_nil]
    sep_entail
  · have hne : rest ≠ [] := fun hn => hcond ((headD_eq_m_iff h_2).2 hn)
    have hlast : (e_1 :: rest).getLastD m = rest.getLastD m := by
      cases rest with
      | nil => exact absurd rfl hne
      | cons y ys => simp
    sep_run
    rw [edgeList_eq, ← hlast]
    sep_entail

/-! ### `edgeListConcat`: constant-time list concatenation -/

wram_def edgeListConcat (aNext, m, h1, h2) {
  f2 := mem[h2]
  if f2 == m {
    return 0
  }
  l2 := mem[h2 + 1]
  f1 := mem[h1]
  if f1 == m {
    mem[h1] := f2
    mem[h1 + 1] := l2
  } else {
    l1 := mem[h1 + 1]
    mem[aNext + l1] := f2
    mem[h1 + 1] := l2
  }
  mem[h2] := m
  mem[h2 + 1] := m
  return 0
}

/-- Concatenate edge list `L2` at `h2` onto the end of `L1` at `h1` in `O(1)`, leaving `h2`
empty. -/
def edgeListConcatSpec : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (m, L1, L2) args => ⨆ (aNext : ℕ) (h1 : ℕ) (h2 : ℕ),
    ⌜args = [aNext, m, h1, h2]⌝ * edgeList aNext m h1 L1 * edgeList aNext m h2 L2
  post := fun (m, L1, L2) args r => ⨆ (aNext : ℕ) (h1 : ℕ) (h2 : ℕ),
    ⌜args = [aNext, m, h1, h2] ∧ r = 0⌝ * edgeList aNext m h1 (L1 ++ L2) * edgeList aNext m h2 []

theorem edgeListConcat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some edgeListConcat) :
    Meets w p f (edgeListConcatSpec.withCost fun _ _ => 70) := by
  sep_enter ⟨m, L1, L2⟩
  sep_apply edgeList_all_lt_eq aNext m h2 L2
  sep_apply edgeList_eq aNext m h2 L2
  sep_step
  sep_step
  · -- `L2 = []`
    have hnil2 : L2 = [] := (headD_eq_m_iff h).1 hcond
    subst hnil2
    sep_step
    rw [edgeList_nil]
    simp only [List.headD_nil, List.getLastD_nil, edgeSeg_nil]
    sep_entail
  · -- `L2 ≠ []`
    have hne2 : L2 ≠ [] := fun hn => hcond ((headD_eq_m_iff h).2 hn)
    sep_apply edgeList_all_lt_eq aNext m h1 L1
    sep_apply edgeList_eq aNext m h1 L1
    iterate 4 sep_step
    · -- `L1 = []`
      have hnil1 : L1 = [] := (headD_eq_m_iff h_1).1 hcond_1
      subst hnil1
      sep_run
      rw [edgeList_eq, edgeList_nil]
      simp only [edgeSeg_nil]
      sep_entail
    · -- `L1 ≠ []`
      have hne1 : L1 ≠ [] := fun hn => hcond_1 ((headD_eq_m_iff h_1).2 hn)
      have hback : (h1 ↦ L1.headD m) * (h1 + 1 ↦ L1.getLastD m) * edgeSeg aNext m L1 m =
          edgeList aNext m h1 L1 := rfl
      sep_apply hback
      sep_apply edgeList_split_last hne1
      sep_run
      rw [edgeList_eq, edgeList_nil, headD_append_of_ne_nil hne1,
        getLastD_append_of_ne_nil hne2, edgeSeg_append]
      have hrejoin : edgeSeg aNext m L1 (L2.headD m) =
          edgeSeg aNext m L1.dropLast (L1.getLast hne1) *
            (aNext + L1.getLast hne1 ↦ L2.headD m) := by
        conv_lhs => rw [← List.dropLast_append_getLast hne1]
        rw [edgeSeg_snoc, Assn.pure_of_holds h_2, one_mul]
      rw [hrejoin]
      sep_entail

/-! ### Module bundling all Edge procedures -/

/-- The `WordRAM.Module` holding all edge-store and edge-list procedures. -/
def edgesMod : Module String :=
  ⟨[("edgeStoreInit", fun _ => edgeStoreInit),
    ("edgeU", fun _ => edgeU),
    ("edgeV", fun _ => edgeV),
    ("edgeGetCol", fun _ => edgeGetCol),
    ("edgeSetCol", fun _ => edgeSetCol),
    ("edgeListNew", fun _ => edgeListNew),
    ("edgeListIsEmpty", fun _ => edgeListIsEmpty),
    ("edgeListAppend", fun _ => edgeListAppend),
    ("edgeListPop", fun _ => edgeListPop),
    ("edgeListConcat", fun _ => edgeListConcat)]⟩

theorem edgesMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : edgesMod.Placed p idx) :
    Meets w p (idx "edgeStoreInit")
      ((edgeStoreInitSpec w).withCost fun x _ => 55 * (x.1.m + 1)) ∧
    Meets w p (idx "edgeU") (edgeUSpec.withCost fun _ _ => 10) ∧
    Meets w p (idx "edgeV") (edgeVSpec.withCost fun _ _ => 15) ∧
    Meets w p (idx "edgeGetCol") (edgeGetColSpec.withCost fun _ _ => 18) ∧
    Meets w p (idx "edgeSetCol") (edgeSetColSpec.withCost fun _ _ => 22) ∧
    Meets w p (idx "edgeListNew") ((edgeListNewSpec w).withCost fun _ _ => 25) ∧
    Meets w p (idx "edgeListIsEmpty") ((edgeListIsEmptySpec w).withCost fun _ _ => 20) ∧
    Meets w p (idx "edgeListAppend") (edgeListAppendSpec.withCost fun _ _ => 50) ∧
    Meets w p (idx "edgeListPop") (edgeListPopSpec.withCost fun _ _ => 40) ∧
    Meets w p (idx "edgeListConcat") (edgeListConcatSpec.withCost fun _ _ => 70) :=
  ⟨(edgeStoreInit_meets
      (hp.get (n := "edgeStoreInit") (b := fun _ => edgeStoreInit) (by simp [edgesMod]))).withCost_mono
      fun _ _ => by omega,
   edgeU_meets (hp.get (n := "edgeU") (b := fun _ => edgeU) (by simp [edgesMod])),
   edgeV_meets (hp.get (n := "edgeV") (b := fun _ => edgeV) (by simp [edgesMod])),
   edgeGetCol_meets (hp.get (n := "edgeGetCol") (b := fun _ => edgeGetCol) (by simp [edgesMod])),
   edgeSetCol_meets (hp.get (n := "edgeSetCol") (b := fun _ => edgeSetCol) (by simp [edgesMod])),
   edgeListNew_meets (hp.get (n := "edgeListNew") (b := fun _ => edgeListNew) (by simp [edgesMod])),
   edgeListIsEmpty_meets (hp.get (n := "edgeListIsEmpty") (b := fun _ => edgeListIsEmpty) (by simp [edgesMod])),
   edgeListAppend_meets (hp.get (n := "edgeListAppend") (b := fun _ => edgeListAppend) (by simp [edgesMod])),
   edgeListPop_meets (hp.get (n := "edgeListPop") (b := fun _ => edgeListPop) (by simp [edgesMod])),
   edgeListConcat_meets (hp.get (n := "edgeListConcat") (b := fun _ => edgeListConcat) (by simp [edgesMod]))⟩

theorem edgesMod_noRand : edgesMod.NoRand := by wram_no_rand

end Arboricity.Add
