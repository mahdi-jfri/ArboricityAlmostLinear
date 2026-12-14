module

public import Arboricity.Statement.Multigraph
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Std.Adjacency
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax

/-!
# Permanent edge store for Section 4.4

This file implements the permanent per-edge arrays of Section 4.4 ("Data structures and running
time") of *Constructive Arboricity in Almost-Linear Time*:

> Each edge permanently stores its original endpoints and one color field, initialized to its color
> in `G - D` or uncolored.

`edgeStore ep G col` owns three contiguous arrays of length `G.m` at `ep` storing `e.1`, `e.2`,
and `col e` for each edge `e < G.m`. Operations:
* `edgeStoreInit` (`O(m + 1)`): initialize from `WordRAM.Std.edgeCells G.edges` and the initial
  coloring array.
* `edgeU`, `edgeV`, `edgeGetCol`, `edgeSetCol` (`O(1)` each): constant-time endpoint and color
  field lookup/update.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Add

/-! ### Edge store assertion and helpers -/

/-- The permanent edge store of `G` at base `ep`: original first endpoints at `ep`, second
endpoints at `ep + G.m`, and current color fields at `ep + 2 * G.m`. -/
def edgeStore (ep : ℕ) (G : Multigraph) (col : ℕ → ℕ) : Assn :=
  Assn.list ep (G.edges.map Prod.fst) *
  Assn.list (ep + G.m) (G.edges.map Prod.snd) *
  Assn.list (ep + 2 * G.m) ((List.range G.m).map col)

theorem edgeStore_eq (ep : ℕ) (G : Multigraph) (col : ℕ → ℕ) :
    edgeStore ep G col =
      Assn.list ep (G.edges.map Prod.fst) *
      Assn.list (ep + G.m) (G.edges.map Prod.snd) *
      Assn.list (ep + 2 * G.m) ((List.range G.m).map col) := rfl

theorem noDebt_edgeStore (ep : ℕ) (G : Multigraph) (col : ℕ → ℕ) :
    Assn.NoDebt (edgeStore ep G col) :=
  ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.edgeStore {ep : ℕ} {G : Multigraph} {col : ℕ → ℕ} :
    Affine (edgeStore ep G col) :=
  ⟨noDebt_edgeStore ep G col⟩

theorem block_three_split (a m : ℕ) :
    Assn.block a (3 * m) =
      ⨆ (l1 : List ℕ) (l2 : List ℕ) (l3 : List ℕ),
        ⌜l1.length = m ∧ l2.length = m ∧ l3.length = m⌝ *
        Assn.list a l1 * Assn.list (a + m) l2 * Assn.list (a + 2 * m) l3 := by
  have h3 : 3 * m = m + (m + m) := by omega
  rw [h3, Assn.block_add, Assn.block_add, show a + m + m = a + 2 * m by omega]
  simp only [Assn.block]
  apply le_antisymm
  · simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine iSup_le fun l3 => iSup_le fun l2 => iSup_le fun l1 => ?_
    refine Assn.le_iSup_of l1 (Assn.le_iSup_of l2 (Assn.le_iSup_of l3 ?_))
    sep_entail
  · refine iSup_le fun l1 => iSup_le fun l2 => iSup_le fun l3 => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨h1, h2, h3'⟩ => ?_
    exact Assn.mul_le_mul_of_le (Assn.le_iSup_of l1 (by rw [Assn.pure_of_holds h1, one_mul]))
      (Assn.mul_le_mul_of_le (Assn.le_iSup_of l2 (by rw [Assn.pure_of_holds h2, one_mul]))
        (Assn.le_iSup_of l3 (by rw [Assn.pure_of_holds h3', one_mul])))

theorem list_set_map_range_update {m e c : ℕ} {col : ℕ → ℕ} (he : e < m) :
    ((List.range m).map col).set e c = (List.range m).map (Function.update col e c) := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.length_set, List.length_map, List.length_range] at h₁
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hje : j = e
  · subst hje; simp [Function.update_self]
  · simp [Ne.symm hje, Function.update_of_ne hje]

/-! ### Initializing the edge store (`edgeStoreInit`) -/

wram_def edgeStoreInit (gEdges, gCol, m, ep) {
  epV := ep + m
  epCol := epV + m
  for i in 0 .. m {
    k := i + i
    mem[ep + i] := mem[gEdges + k]
    mem[epV + i] := mem[gEdges + (k + 1)]
    mem[epCol + i] := mem[gCol + i]
  }
  return 0
}

/-- Initialize `edgeStore ep G col` from the flat edge encoding `edgeCells G.edges` at `gEdges`
and the initial coloring array at `gCol`. -/
def edgeStoreInitSpec (w : ℕ) : Spec (Multigraph × (ℕ → ℕ)) where
  pre := fun (G, col) args => ⨆ (gEdges : ℕ) (gCol : ℕ) (ep : ℕ),
    ⌜args = [gEdges, gCol, G.m, ep] ∧ 1 < 2 ^ w ∧ ep + 3 * G.m < 2 ^ w⌝ *
    Assn.list gEdges (edgeCells G.edges) *
    Assn.list gCol ((List.range G.m).map col) *
    Assn.block ep (3 * G.m)
  post := fun (G, col) args r => ⨆ (gEdges : ℕ) (gCol : ℕ) (ep : ℕ),
    ⌜args = [gEdges, gCol, G.m, ep] ∧ r = 0⌝ *
    Assn.list gEdges (edgeCells G.edges) *
    Assn.list gCol ((List.range G.m).map col) *
    edgeStore ep G col

theorem edgeStoreInit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some edgeStoreInit) :
    Meets w p f ((edgeStoreInitSpec w).withCost fun x _ => 55 * x.1.m + 30) := by
  sep_enter ⟨G, col⟩ with h1 hep3
  sep_apply block_three_split ep G.m
  have hfLen : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
  have hm_lt : G.m < 2 ^ w := by omega
  sep_words
  iterate 2 sep_step
  have hepCol_eq : epCol = ep + 2 * G.m := by omega
  sep_for (fun i (tk : ℕ) =>
    ⟨[gEdges, gCol, G.m, ep, ep + G.m, epCol, i, tk],
     i ≤ G.m,
     45 * (G.m - i) + 5,
     [Assn.list gEdges (edgeCells G.edges),
      Assn.list gCol ((List.range G.m).map col),
      Assn.list ep ((G.edges.map Prod.fst).take i ++ l1.drop i),
      Assn.list (ep + G.m) ((G.edges.map Prod.snd).take i ++ l2.drop i),
      Assn.list (ep + 2 * G.m) (((List.range G.m).map col).take i ++ l3.drop i)]⟩)
    with tk
  · have hlenG : G.edges.length = G.m := rfl
    have h2i_lt : i + i < G.m + G.m := by omega
    have h2i1_lt : i + i + 1 < G.m + G.m := by omega
    have hneF : edgeCells G.edges ≠ [] := by
      intro he; rw [he] at hfLen; simp at hfLen; omega
    have hg_le : gEdges + (G.m + G.m) ≤ 2 ^ w := by have := hwords hneF; omega
    have heven : (edgeCells G.edges)[i + i]'(by omega) = G.edges[i].1 := by
      rw [edgeCells_getElem_fst hhi, List.getD_eq_getElem _ _ hhi]
    have hodd : (edgeCells G.edges)[i + i + 1]'(by omega) = G.edges[i].2 := by
      rw [edgeCells_getElem_snd hhi, List.getD_eq_getElem _ _ hhi]
    sep_run
    · rw [heven]
      exact WordRAM.Std.set_take_append_drop (by simp [hlenG]; exact hhi)
        (by simp [hlenG, h]) (List.getElem_map ..)
    · rw [hodd]
      exact WordRAM.Std.set_take_append_drop (by simp [hlenG]; exact hhi)
        (by simp [hlenG, h_1]) (List.getElem_map ..)
    · rw [show epCol + i - (ep + 2 * G.m) = i by omega]
      exact WordRAM.Std.set_take_append_drop (by simp; exact hhi)
        (by simp [h_2]) rfl
  · have ht1 : (G.edges.map Prod.fst).take G.m ++ l1.drop G.m = G.edges.map Prod.fst := by
      rw [List.take_of_length_le (by simp [Multigraph.m]), List.drop_of_length_le (by omega),
        List.append_nil]
    have ht2 : (G.edges.map Prod.snd).take G.m ++ l2.drop G.m = G.edges.map Prod.snd := by
      rw [List.take_of_length_le (by simp [Multigraph.m]), List.drop_of_length_le (by omega),
        List.append_nil]
    have ht3 : ((List.range G.m).map col).take G.m ++ l3.drop G.m = (List.range G.m).map col := by
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by omega), List.append_nil]
    rw [ht1, ht2, ht3]
    sep_step
    rw [edgeStore_eq]
    sep_entail

/-! ### Constant-time edge field accessors (`edgeU`, `edgeV`, `edgeGetCol`, `edgeSetCol`) -/

wram_def edgeU (ep, e) {
  return mem[ep + e]
}

/-- Read original first endpoint of edge `e`. -/
def edgeUSpec : Spec (Multigraph × (ℕ → ℕ)) where
  pre := fun (G, col) args => ⨆ (ep : ℕ) (e : ℕ), ⌜args = [ep, e] ∧ e < G.m⌝ * edgeStore ep G col
  post := fun (G, col) args r => ⨆ (ep : ℕ) (e : ℕ),
    ⌜args = [ep, e] ∧ r = (G.edges.getD e (0, 0)).1⌝ * edgeStore ep G col

theorem edgeU_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some edgeU) :
    Meets w p f (edgeUSpec.withCost fun _ _ => 10) := by
  sep_enter ⟨G, col⟩ with he
  sep_apply edgeStore_eq ep G col
  have hlenG : G.edges.length = G.m := rfl
  have hval : (G.edges.map Prod.fst)[e]'(by simp [hlenG]; exact he) =
      (G.edges.getD e (0, 0)).1 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp
  sep_step
  rw [edgeStore_eq]
  sep_entail

wram_def edgeV (ep, m, e) {
  epV := ep + m
  return mem[epV + e]
}

/-- Read original second endpoint of edge `e`. -/
def edgeVSpec : Spec (Multigraph × (ℕ → ℕ)) where
  pre := fun (G, col) args => ⨆ (ep : ℕ) (e : ℕ),
    ⌜args = [ep, G.m, e] ∧ e < G.m⌝ * edgeStore ep G col
  post := fun (G, col) args r => ⨆ (ep : ℕ) (e : ℕ),
    ⌜args = [ep, G.m, e] ∧ r = (G.edges.getD e (0, 0)).2⌝ * edgeStore ep G col

theorem edgeV_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some edgeV) :
    Meets w p f (edgeVSpec.withCost fun _ _ => 15) := by
  sep_enter ⟨G, col⟩ with he
  sep_apply edgeStore_eq ep G col
  have hlenG : G.edges.length = G.m := rfl
  sep_words
  have hepV_lt : ep + G.m < 2 ^ w := by
    have hne : G.edges.map Prod.snd ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlenG] at this; omega
    have := hwords_2 hne; simp [hlenG] at this; omega
  have hval : (G.edges.map Prod.snd)[e]'(by simp [hlenG]; exact he) =
      (G.edges.getD e (0, 0)).2 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp
  sep_step
  sep_step
  rw [edgeStore_eq]
  sep_entail

wram_def edgeGetCol (ep, m, e) {
  epCol := ep + m + m
  return mem[epCol + e]
}

/-- Read the current color field of edge `e`. -/
def edgeGetColSpec : Spec (Multigraph × (ℕ → ℕ)) where
  pre := fun (G, col) args => ⨆ (ep : ℕ) (e : ℕ),
    ⌜args = [ep, G.m, e] ∧ e < G.m⌝ * edgeStore ep G col
  post := fun (G, col) args r => ⨆ (ep : ℕ) (e : ℕ),
    ⌜args = [ep, G.m, e] ∧ r = col e⌝ * edgeStore ep G col

theorem edgeGetCol_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some edgeGetCol) :
    Meets w p f (edgeGetColSpec.withCost fun _ _ => 18) := by
  sep_enter ⟨G, col⟩ with he
  sep_apply edgeStore_eq ep G col
  sep_words
  have hne : (List.range G.m).map col ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have h2m_le : ep + 2 * G.m + G.m ≤ 2 ^ w := by
    have := hwords_3 hne; simp at this; omega
  have hepM_lt : ep + G.m < 2 ^ w := by omega
  have hep2M_lt : ep + G.m + G.m < 2 ^ w := by omega
  sep_step
  sep_step
  rw [edgeStore_eq]
  sep_entail
  simp only [show epCol + e - (ep + 2 * G.m) = e by omega, List.getElem_map, List.getElem_range]

wram_def edgeSetCol (ep, m, e, c) {
  epCol := ep + m + m
  mem[epCol + e] := c
  return 0
}

/-- Write `c` into the color field of edge `e`. -/
def edgeSetColSpec : Spec (Multigraph × (ℕ → ℕ)) where
  pre := fun (G, col) args => ⨆ (ep : ℕ) (e : ℕ) (c : ℕ),
    ⌜args = [ep, G.m, e, c] ∧ e < G.m⌝ * edgeStore ep G col
  post := fun (G, col) args r => ⨆ (ep : ℕ) (e : ℕ) (c : ℕ),
    ⌜args = [ep, G.m, e, c] ∧ r = 0⌝ * edgeStore ep G (Function.update col e c)

theorem edgeSetCol_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some edgeSetCol) :
    Meets w p f (edgeSetColSpec.withCost fun _ _ => 22) := by
  sep_enter ⟨G, col⟩ with he
  sep_apply edgeStore_eq ep G col
  sep_words
  have hne : (List.range G.m).map col ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have h2m_le : ep + 2 * G.m + G.m ≤ 2 ^ w := by
    have := hwords_3 hne; simp at this; omega
  have hepM_lt : ep + G.m < 2 ^ w := by omega
  have hep2M_lt : ep + G.m + G.m < 2 ^ w := by omega
  sep_step
  sep_step
  sep_step
  rw [edgeStore_eq]
  rw [show epCol + e - (ep + 2 * G.m) = e by omega, list_set_map_range_update he]
  sep_entail

end Arboricity.Add
