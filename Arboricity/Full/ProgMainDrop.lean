module

public import Arboricity.Full.BinarySearch
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
public import WordRAM.Std.ListFacts
import Mathlib.Data.Finset.Sort

/-!
# Dropping isolated vertices (Section 6.5)

This file implements the isolated-vertex reduction of **Theorem 1** (Section 6.5):

> Read the vertex list to set up a marker array in `O(n)` time. Scan the edges to mark their
> endpoints in `O(m)` time. Form `G'` on the marked vertices with edge set `E`.

The procedure `mainDropIsolated (eAddr, n, m, h)` allocates a marker array of length `n` at `h`,
a compact-index table of length `n` at `h + n`, and the remapped edge array of length `2 * m` at
`h + 2 * n` from `Assn.free h (2 ^ w - h)`. It computes the exact multigraph
`dropIsolated G = compactSubgraph G (nonIsolated G)` of `Arboricity/Full/BinarySearch.lean`,
leaving `edgeCells (dropIsolated G).edges` at `h + 2 * n`, returning `(dropIsolated G).n`, and
leaving free memory from `h + 2 * n + 2 * m`, in `O(n + m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

/-! ### Mathematical helpers for the three linear passes -/

/-- Indicator list of length `n` marking every element appearing in `xs` with `1` and others with
`0`. -/
def mainDropMarkList (n : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range n).map fun u => if u ∈ xs then 1 else 0

/-- Compact vertex ID of `u` inside `V'`, or `0` if `u ∉ V'`. -/
def mainDropCompactIdAt (V' : Finset ℕ) (u : ℕ) : ℕ :=
  if u ∈ V' then (compactVerts V').idxOf u else 0

/-- Table of length `n` mapping each vertex `u < n` to `mainDropCompactIdAt V' u`. -/
def mainDropCompactIdList (n : ℕ) (V' : Finset ℕ) : List ℕ :=
  (List.range n).map (mainDropCompactIdAt V')

private theorem length_edgeCells_mg (G : Multigraph) :
    (edgeCells G.edges).length = 2 * G.m := by
  rw [length_edgeCells]
  unfold Multigraph.m
  omega

private theorem mem_edgeCells_iff (E : List (ℕ × ℕ)) (v : ℕ) :
    v ∈ edgeCells E ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  unfold edgeCells
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, h | h⟩ <;> exact ⟨e, he, by omega⟩
  · rintro ⟨e, he, h | h⟩ <;> exact ⟨e, he, by omega⟩

private theorem edgeCells_mem_nonIsolated {G : Multigraph} (hG : G.IsValid) {v : ℕ}
    (hv : v ∈ edgeCells G.edges) : v < G.n ∧ v ∈ nonIsolated G := by
  obtain ⟨e, he, hve⟩ := (mem_edgeCells_iff G.edges v).mp hv
  have hve' := hG e he
  have hlt : v < G.n := by rcases hve with rfl | rfl <;> omega
  have hdeg : 0 < G.degree v := by
    unfold Multigraph.degree
    exact List.countP_pos_iff.mpr ⟨e, he, by rcases hve with rfl | rfl <;> simp⟩
  exact ⟨hlt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hdeg⟩⟩

private theorem mem_nonIsolated_iff_mem_edgeCells {G : Multigraph} (hG : G.IsValid) {v : ℕ}
    (_hv : v < G.n) : v ∈ nonIsolated G ↔ v ∈ edgeCells G.edges := by
  constructor
  · intro hni
    have hdeg : 0 < G.degree v := (Finset.mem_filter.mp hni).2
    unfold Multigraph.degree at hdeg
    obtain ⟨e, he, hcond⟩ := List.countP_pos_iff.mp hdeg
    rw [mem_edgeCells_iff]
    exact ⟨e, he, by simpa using hcond⟩
  · intro hmem
    exact (edgeCells_mem_nonIsolated hG hmem).2

private theorem markList_nil (n : ℕ) : mainDropMarkList n [] = List.replicate n 0 := by
  refine List.ext_getElem (by simp [mainDropMarkList]) fun i hi _ => ?_
  simp [mainDropMarkList]

private theorem markList_set_step {n i : ℕ} {xs : List ℕ} (hi : i < xs.length)
    (_hxi : xs[i] < n) :
    (mainDropMarkList n (xs.take i)).set xs[i] 1 = mainDropMarkList n (xs.take (i + 1)) := by
  refine List.ext_getElem (by simp [mainDropMarkList]) fun j hj _ => ?_
  have hjn : j < n := by simp [mainDropMarkList] at hj; exact hj
  rw [List.getElem_set]
  simp only [mainDropMarkList, List.getElem_map, List.getElem_range]
  have htake : xs.take (i + 1) = xs.take i ++ [xs[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  rw [htake]
  simp only [List.mem_append, List.mem_singleton]
  by_cases hje : xs[i] = j
  · simp [hje]
  · simp [hje, Ne.symm hje]

private theorem markList_getElem_eq {G : Multigraph} (hG : G.IsValid) {v : ℕ} (hv : v < G.n) :
    (mainDropMarkList G.n (edgeCells G.edges))[v]'(by simp [mainDropMarkList, hv]) =
      if v ∈ nonIsolated G then 1 else 0 := by
  simp only [mainDropMarkList, List.getElem_map, List.getElem_range]
  simp only [mem_nonIsolated_iff_mem_edgeCells hG hv]

private theorem compactVerts_idxOf_eq_card_lt (V' : Finset ℕ) {v : ℕ} (hv : v ∈ V') :
    (compactVerts V').idxOf v = ((Finset.range v).filter (· ∈ V')).card := by
  set L := compactVerts V'
  have hmem : v ∈ L := (mem_compactVerts_iff V' v).mpr hv
  have hk_lt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hmem
  have hle_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort V' (· ≤ ·)
  have hnd : L.Nodup := compactVerts_nodup V'
  have hsorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle_sorted ⊢
    intro a b ha hb hab
    have hle := hle_sorted a b ha hb hab
    have hne : L[a]'ha ≠ L[b]'hb := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
      have : a = b := congrArg Fin.val this
      omega
    omega
  have htake_nd : (L.take (L.idxOf v)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hfin_eq : (L.take (L.idxOf v)).toFinset = (Finset.range v).filter (· ∈ V') := by
    ext u
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      have hj_lt : j < L.idxOf v := by simp [List.length_take] at hj; omega
      have hj_L : j < L.length := lt_trans hj_lt hk_lt
      rw [List.getElem_take]
      have hlt_v : L[j]'hj_L < L[L.idxOf v]'hk_lt :=
        List.pairwise_iff_getElem.mp hsorted j (L.idxOf v) hj_L hk_lt hj_lt
      rw [List.getElem_idxOf hk_lt] at hlt_v
      exact ⟨hlt_v, (mem_compactVerts_iff V' _).mp (List.getElem_mem hj_L)⟩
    · rintro ⟨huv, huV⟩
      have huL : u ∈ L := (mem_compactVerts_iff V' u).mpr huV
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huL
      have hj_lt : j < L.idxOf v := by
        by_contra hge
        have hle : L.idxOf v ≤ j := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [List.getElem_idxOf hk_lt] at huv; omega
        · have hgt := List.pairwise_iff_getElem.mp hsorted (L.idxOf v) j hk_lt hj hlt
          rw [List.getElem_idxOf hk_lt] at hgt
          omega
      have hj_take : j < (L.take (L.idxOf v)).length := by simp [List.length_take]; omega
      have hget : (L.take (L.idxOf v))[j]'hj_take = L[j]'hj := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hj_take
  rw [← hfin_eq, List.toFinset_card_of_nodup htake_nd, List.length_take,
    Nat.min_eq_left (le_of_lt hk_lt)]

private theorem filter_range_succ_card (V' : Finset ℕ) (v : ℕ) :
    ((Finset.range (v + 1)).filter (· ∈ V')).card =
      ((Finset.range v).filter (· ∈ V')).card + if v ∈ V' then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private theorem filter_range_n_card_nonIsolated (G : Multigraph) :
    ((Finset.range G.n).filter (· ∈ nonIsolated G)).card = (dropIsolated G).n := by
  have heq : (Finset.range G.n).filter (· ∈ nonIsolated G) = nonIsolated G := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨nonIsolated_subset G h, h⟩⟩
  rw [heq]
  rfl

private theorem edgeCells_map_pair (E : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    edgeCells (E.map fun e => (f e.1, f e.2)) = (edgeCells E).map f := by
  unfold edgeCells
  induction E with
  | nil => simp
  | cons p ps ih => simp [ih]

private theorem edgeCells_dropIsolated_eq {G : Multigraph} (hG : G.IsValid) :
    edgeCells (dropIsolated G).edges =
      (edgeCells G.edges).map (compactVerts (nonIsolated G)).idxOf := by
  unfold dropIsolated compactSubgraph
  dsimp only
  rw [inducedSubgraph_nonIsolated_eq hG]
  exact edgeCells_map_pair G.edges (compactVerts (nonIsolated G)).idxOf

private theorem dropIsolated_edges_getElem {G : Multigraph} (hG : G.IsValid) {i : ℕ}
    (hi : i < 2 * G.m) :
    (edgeCells (dropIsolated G).edges)[i]'(by
      rw [length_edgeCells_mg, dropIsolated_m hG]; exact hi) =
      (mainDropCompactIdList G.n (nonIsolated G))[(edgeCells G.edges)[i]'(by
        rw [length_edgeCells_mg]; exact hi)]'(by
        simp [mainDropCompactIdList]
        exact (edgeCells_mem_nonIsolated hG (List.getElem_mem _)).1) := by
  have hi_len : i < (edgeCells G.edges).length := by rw [length_edgeCells_mg]; exact hi
  have hmem := edgeCells_mem_nonIsolated hG (List.getElem_mem hi_len)
  simp only [edgeCells_dropIsolated_eq hG, List.getElem_map, mainDropCompactIdList,
    List.getElem_range, mainDropCompactIdAt, hmem.2, ↓reduceIte]

/-! ### Heap splitting helper -/

private theorem free_split_drop {h n m w : ℕ} (hle : h + (2 * n + 2 * m) ≤ 2 ^ w) :
    Assn.free h (2 ^ w - h) =
      Assn.list h (List.replicate n 0) *
      Assn.list (h + n) (List.replicate n 0) *
      Assn.list (h + 2 * n) (List.replicate (2 * m) 0) *
      Assn.free (h + (2 * n + 2 * m)) (2 ^ w - (h + (2 * n + 2 * m))) := by
  have hsub : 2 ^ w - h = n + (n + (2 * m + (2 ^ w - (h + (2 * n + 2 * m))))) := by omega
  rw [hsub, Assn.free_add, Assn.free_add, Assn.free_add]
  rw [show h + n + n = h + 2 * n by omega,
    show h + 2 * n + 2 * m = h + (2 * n + 2 * m) by omega]
  ac_rfl

/-! ### Procedure, specification, and proof -/

/-- Memory (in words) allocated by `mainDropIsolated`: `2 * n + 2 * m` words (`mark[0..n-1]`,
`newId[0..n-1]`, and `outEdges[0..2m-1]`). -/
def mainDropIsolatedSpace (n m : ℕ) : ℕ :=
  2 * n + 2 * m

/-- Drop isolated vertices from `G` (Section 6.5): marks endpoints appearing in `eAddr`,
assigns compact vertex IDs `0, …, n' - 1` in increasing vertex order, writes
`edgeCells (dropIsolated G).edges` at `h + 2 * n`, and returns `n' = (dropIsolated G).n`. -/
wram_def mainDropIsolated (eAddr, n, m, h) {
  eLen := m + m
  for i in 0 .. eLen {
    u1 := mem[eAddr + i]
    mem[h + u1] := 1
  }
  idBase := h + n
  cnt := 0
  for v in 0 .. n {
    mk := mem[h + v]
    if mk == 1 {
      mem[idBase + v] := cnt
      cnt := cnt + 1
    }
  }
  outE := idBase + n
  for i in 0 .. eLen {
    u2 := mem[eAddr + i]
    mem[outE + i] := mem[idBase + u2]
  }
  return cnt
}

theorem mainDropIsolated_noRand : mainDropIsolated.NoRand := by
  simp [mainDropIsolated, forRange, forUp, Stmt.NoRand]

/-- **Specification of `mainDropIsolated`** (Section 6.5), without cost.
* Arguments: `[eAddr, G.n, G.m, h]`.
* Pre: `G.IsValid`, `h + mainDropIsolatedSpace G.n G.m < 2 ^ w`, `1 < 2 ^ w`. Owns
  `edgeCells G.edges` at `eAddr` and all free memory from `h`.
* Post: returns `(dropIsolated G).n`, keeps `edgeCells G.edges` at `eAddr`, writes
  `edgeCells (dropIsolated G).edges` at `h + 2 * G.n`, and leaves free memory from
  `h + mainDropIsolatedSpace G.n G.m`. -/
def mainDropIsolatedSpec (w : ℕ) : Spec Multigraph where
  pre G args := ⨆ (eAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, G.n, G.m, h] ∧
      G.IsValid ∧
      h + mainDropIsolatedSpace G.n G.m < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list eAddr (edgeCells G.edges) *
    Assn.free h (2 ^ w - h)
  post G args v := ⨆ (eAddr : ℕ) (h : ℕ),
    ⌜args = [eAddr, G.n, G.m, h] ∧
      v = (dropIsolated G).n⌝ *
    Assn.list eAddr (edgeCells G.edges) *
    Assn.list (h + 2 * G.n) (edgeCells (dropIsolated G).edges) *
    Assn.free (h + mainDropIsolatedSpace G.n G.m) (2 ^ w - (h + mainDropIsolatedSpace G.n G.m))

private theorem compactId_take_step_not_mem {n v : ℕ} {V' : Finset ℕ} (hv : v < n) (hnm : v ∉ V') :
    (mainDropCompactIdList n V').take v ++ (List.replicate n 0).drop v =
      (mainDropCompactIdList n V').take (v + 1) ++ (List.replicate n 0).drop (v + 1) := by
  have hlen1 : (mainDropCompactIdList n V').length = n := by simp [mainDropCompactIdList]
  have hval : (mainDropCompactIdList n V')[v]'(by omega) = 0 := by
    simp [mainDropCompactIdList, mainDropCompactIdAt, hnm]
  have htake : (mainDropCompactIdList n V').take (v + 1) =
      (mainDropCompactIdList n V').take v ++ [0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hval]; rfl
  have hdrop : (List.replicate n 0).drop v = 0 :: (List.replicate n 0).drop (v + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_replicate]
  rw [htake, hdrop, List.append_assoc, List.singleton_append]

private theorem compactId_set_step_mem {n v : ℕ} {V' : Finset ℕ} (hv : v < n) (hmem : v ∈ V') :
    ((mainDropCompactIdList n V').take v ++ (List.replicate n 0).drop v).set v
        ((Finset.range v).filter (· ∈ V')).card =
      (mainDropCompactIdList n V').take (v + 1) ++ (List.replicate n 0).drop (v + 1) := by
  have hlen1 : (mainDropCompactIdList n V').length = n := by simp [mainDropCompactIdList]
  have hval : (mainDropCompactIdList n V')[v]'(by omega) =
      ((Finset.range v).filter (· ∈ V')).card := by
    simp only [mainDropCompactIdList, List.getElem_map, List.getElem_range, mainDropCompactIdAt,
      hmem, ↓reduceIte]
    exact compactVerts_idxOf_eq_card_lt V' hmem
  exact set_take_append_drop (by omega) (by simp; omega) hval

/-- Correctness and explicit `O(n + m + 1)` cost of `mainDropIsolated`. -/
theorem mainDropIsolated_meets {w f : ℕ} {p : Program}
    (hp : p.procs[f]? = some mainDropIsolated) :
    Meets w p f ((mainDropIsolatedSpec w).withCost fun G _ => 30 * G.n + 110 * G.m + 90) := by
  sep_enter G with hG hSpace h1
  unfold mainDropIsolatedSpace at hSpace
  have heLen : (edgeCells G.edges).length = 2 * G.m := length_edgeCells_mg G
  have hdropLen : (edgeCells (dropIsolated G).edges).length = 2 * G.m := by
    rw [length_edgeCells_mg, dropIsolated_m hG]
  have hmarkLen : ∀ xs, (mainDropMarkList G.n xs).length = G.n :=
    fun xs => by simp [mainDropMarkList]
  have hidLen : (mainDropCompactIdList G.n (nonIsolated G)).length = G.n := by
    simp [mainDropCompactIdList]
  sep_apply free_split_drop (h := h) (n := G.n) (m := G.m) (w := w) (by omega)
  sep_apply (show Assn.list h (List.replicate G.n 0) = Assn.list h (mainDropMarkList G.n []) by
    rw [markList_nil])
  -- `eLen := m + m`
  sep_step
  -- Pass 1: mark endpoints
  sep_for (fun i (ru1 : ℕ) =>
    ⟨[eAddr, G.n, G.m, h, G.m + G.m, i, ru1, 0, 0, 0, 0, 0, 0],
     i ≤ 2 * G.m,
     15 * (2 * G.m - i) + 30 * G.n + 50 * G.m + 60,
     [Assn.list eAddr (edgeCells G.edges),
      Assn.list h (mainDropMarkList G.n ((edgeCells G.edges).take i)),
      Assn.list (h + G.n) (List.replicate G.n 0),
      Assn.list (h + 2 * G.n) (List.replicate (2 * G.m) 0),
      Assn.free (h + (2 * G.n + 2 * G.m)) (2 ^ w - (h + (2 * G.n + 2 * G.m)))]⟩) with ru1
  · have hi_len : i < (edgeCells G.edges).length := by omega
    have hvi : (edgeCells G.edges)[i]'hi_len < G.n :=
      (edgeCells_mem_nonIsolated hG (List.getElem_mem hi_len)).1
    have hml : (mainDropMarkList G.n ((edgeCells G.edges).take i)).length = G.n := hmarkLen _
    sep_run
    rw [hu1]
    exact markList_set_step hi_len hvi
  · -- After Pass 1: `take (2 * m)` is the whole `edgeCells G.edges`
    sep_apply (show Assn.list h (mainDropMarkList G.n ((edgeCells G.edges).take (G.m + G.m))) =
      Assn.list h (mainDropMarkList G.n (edgeCells G.edges)) by
        rw [List.take_of_length_le (by omega)])
    -- `idBase := h + n`; `cnt := 0`
    sep_step; sep_step
    -- Pass 2: assign compact IDs
    have hml_all : (mainDropMarkList G.n (edgeCells G.edges)).length = G.n := hmarkLen _
    sep_for (fun v (rmk : ℕ) =>
      ⟨[eAddr, G.n, G.m, h, G.m + G.m, G.m + G.m, ru1, h + G.n,
        ((Finset.range v).filter (· ∈ nonIsolated G)).card, v, rmk, 0, 0],
       v ≤ G.n,
       20 * (G.n - v) + 50 * G.m + 35,
       [Assn.list eAddr (edgeCells G.edges),
        Assn.list h (mainDropMarkList G.n (edgeCells G.edges)),
        Assn.list (h + G.n) ((mainDropCompactIdList G.n (nonIsolated G)).take v ++
          (List.replicate G.n 0).drop v),
        Assn.list (h + 2 * G.n) (List.replicate (2 * G.m) 0),
        Assn.free (h + (2 * G.n + 2 * G.m)) (2 ^ w - (h + (2 * G.n + 2 * G.m)))]⟩) with rmk
    · have hmk_eq := markList_getElem_eq hG hhi
      have hcnt_le : ((Finset.range v).filter (· ∈ nonIsolated G)).card ≤ v := by
        calc ((Finset.range v).filter (· ∈ nonIsolated G)).card
            ≤ (Finset.range v).card := Finset.card_filter_le _ _
          _ = v := Finset.card_range v
      have hcnt_next := filter_range_succ_card (nonIsolated G) v
      by_cases hv_ni : v ∈ nonIsolated G
      · have hmk1 : (mainDropMarkList G.n (edgeCells G.edges))[v]'(by
            simp [mainDropMarkList, hhi]) = 1 := by
          simp [hmk_eq, hv_ni]
        have hcnt_eq : ((Finset.range (v + 1)).filter (· ∈ nonIsolated G)).card =
            ((Finset.range v).filter (· ∈ nonIsolated G)).card + 1 := by
          simpa [hv_ni] using hcnt_next
        sep_run
        exact compactId_set_step_mem hhi hv_ni
      · have hmk0 : (mainDropMarkList G.n (edgeCells G.edges))[v]'(by
            simp [mainDropMarkList, hhi]) = 0 := by
          simp [hmk_eq, hv_ni]
        have hcnt_eq : ((Finset.range (v + 1)).filter (· ∈ nonIsolated G)).card =
            ((Finset.range v).filter (· ∈ nonIsolated G)).card := by
          simpa [hv_ni] using hcnt_next
        sep_run
        exact compactId_take_step_not_mem hhi hv_ni
    · -- After Pass 2: `idBase` holds `mainDropCompactIdList G.n (nonIsolated G)`
      have hcnt_final := filter_range_n_card_nonIsolated G
      sep_apply (show Assn.list (h + G.n)
          ((mainDropCompactIdList G.n (nonIsolated G)).take G.n ++
            (List.replicate G.n 0).drop G.n) =
        Assn.list (h + G.n) (mainDropCompactIdList G.n (nonIsolated G)) by
          rw [List.take_of_length_le (by omega), List.drop_of_length_le (by simp), List.append_nil])
      -- `outE := idBase + n`
      sep_step
      -- Pass 3: remap edges
      sep_for (fun i (ru2 : ℕ) =>
        ⟨[eAddr, G.n, G.m, h, G.m + G.m, i, ru1, h + G.n,
          ((Finset.range G.n).filter (· ∈ nonIsolated G)).card, G.n, rmk,
          h + G.n + G.n, ru2],
         i ≤ 2 * G.m,
         14 * (2 * G.m - i) + 10,
         [Assn.list eAddr (edgeCells G.edges),
          Assn.list h (mainDropMarkList G.n (edgeCells G.edges)),
          Assn.list (h + G.n) (mainDropCompactIdList G.n (nonIsolated G)),
          Assn.list (h + 2 * G.n) ((edgeCells (dropIsolated G).edges).take i ++
            (List.replicate (2 * G.m) 0).drop i),
          Assn.free (h + (2 * G.n + 2 * G.m)) (2 ^ w - (h + (2 * G.n + 2 * G.m)))]⟩) with ru2
      · have hi_len : i < (edgeCells G.edges).length := by omega
        have hi_lt : i < 2 * G.m := by omega
        have hui : (edgeCells G.edges)[i]'hi_len < G.n :=
          (edgeCells_mem_nonIsolated hG (List.getElem_mem hi_len)).1
        sep_run
        have hval : (mainDropCompactIdList G.n (nonIsolated G))[u2]'(by omega) =
            (edgeCells (dropIsolated G).edges)[i]'(by omega) := by
          simp only [hu2]
          exact (dropIsolated_edges_getElem hG hi_lt).symm
        rw [show h + G.n + G.n + i - (h + 2 * G.n) = i by omega]
        exact set_take_append_drop (Y := List.replicate (2 * G.m) 0)
          (by omega) (by rw [List.length_replicate]; omega) hval.symm
      · -- Return `cnt`
        sep_apply (show Assn.list (h + 2 * G.n)
            ((edgeCells (dropIsolated G).edges).take (G.m + G.m) ++
              (List.replicate (2 * G.m) 0).drop (G.m + G.m)) =
          Assn.list (h + 2 * G.n) (edgeCells (dropIsolated G).edges) by
            rw [List.take_of_length_le (by omega),
              List.drop_of_length_le (by rw [List.length_replicate]; omega),
              List.append_nil])
        sep_run
        unfold mainDropIsolatedSpace
        sep_entail

/-- Module placing `mainDropIsolated` at `dropName`. -/
def mainDropIsolatedMod {ι : Type} (dropName : ι) : Module ι :=
  ⟨[(dropName, fun _ => mainDropIsolated)]⟩

theorem mainDropIsolatedMod_noRand {ι : Type} (dropName : ι) :
    (mainDropIsolatedMod dropName).NoRand := by
  unfold mainDropIsolatedMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact fun _ => mainDropIsolated_noRand

end Arboricity.Full
