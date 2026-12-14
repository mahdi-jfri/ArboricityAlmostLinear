module

public import Arboricity.Full.Subgraph
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts
import Mathlib.Data.Finset.Card

/-!
# Vertex-compaction helpers for induced subgraphs

This file provides the three linear-time vertex-compaction procedures reused by
`Arboricity/Full/ProgPartitionCompact.lean` (`peelCompactProc` and `partitionCompactMod`) to
compact a peeled vertex subset `V' ⊆ {0, …, n - 1}` into `compactSubgraph G V'`
(`Arboricity/Full/Subgraph.lean`) and map violating sets back to `G`:

* `buildCompactMaps (mark, n, newId, oldId)`: given any `0/1` indicator array for `V' ⊆ {0, …, n-1}`,
  builds `newId[v] = (compactVerts V').idxOf v` (for `v ∈ V'`) and `oldId = compactVerts V'`,
  returning `|V'|`, in `O(1 + n)` steps (`buildCompactMapsSpec`, `buildCompactMaps_meets`).
* `relabelEdges (e, m, newId, eOut)`: relabels each edge `(u, v)` at `e` to `(newId[u], newId[v])`
  at `eOut` (specified generally for `compactSubgraph G V'` by `relabelCompactEdgesSpec` in
  `Arboricity/Full/ProgPartitionCompact.lean`).
* `mapBackViolating (oldId, sIn, sLen, sOut)`: maps a vertex list `S'` at `sIn` back through
  `oldId` to `sOut` (specified generally by `mapBackCompactViolatingSpec` in
  `Arboricity/Full/ProgPartitionCompact.lean`).

Theorem 1's isolated-vertex preprocessing (Section 6.5) is
implemented separately by `mainDropIsolated` in `Arboricity/Full/ProgMainDrop.lean` (which needs no
`oldId` inverse map and uses only `2 * n + 2 * m` words).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Full

/-! ### Helper lemmas for `compactVerts` -/

private theorem compactVerts_eq_filter_range {n : ℕ} {V' : Finset ℕ} (hV : V' ⊆ Finset.range n) :
    compactVerts V' = (List.range n).filter (fun v => decide (v ∈ V')) := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  · exact Finset.pairwise_sort V' (· ≤ ·)
  · exact (List.pairwise_lt_range.imp fun h => le_of_lt h).filter _
  · refine (List.perm_ext_iff_of_nodup (compactVerts_nodup V')
      (List.Nodup.filter _ List.nodup_range)).mpr fun x => ?_
    simp only [mem_compactVerts_iff, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hx => ⟨Finset.mem_range.mp (hV hx), hx⟩, fun h => h.2⟩

/-! ### Sub-procedure 1: build forward and inverse compaction maps -/

/-- Scan the `0/1` marker array `mark[0..n-1]` to build `newId` and `oldId` in increasing order,
returning the count `|V'|` of marked vertices. -/
wram_def buildCompactMaps (mark, n, newId, oldId) {
  cnt := 0
  for v in 0 .. n {
    if mem[mark + v] == 1 {
      mem[newId + v] := cnt
      mem[oldId + cnt] := v
      cnt := cnt + 1
    } else {
      skip
    }
  }
  return cnt
}

/-- Specification of `buildCompactMaps`: for any subset `V' ⊆ Finset.range n` with `V'.card ≤ cap`,
writes `compactVerts V'` at `oldId` (followed by `cap - V'.card` scratch cells) and writes
`(compactVerts V').idxOf v` at `newId + v` for every `v ∈ V'`, returning `V'.card`. -/
def buildCompactMapsSpec (w : ℕ) : Spec (ℕ × Finset ℕ × ℕ) where
  pre := fun (n, V', cap) args => ⨆ (mark : ℕ) (newId : ℕ) (oldId : ℕ),
    ⌜args = [mark, n, newId, oldId] ∧ V' ⊆ Finset.range n ∧ V'.card ≤ cap ∧
      n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list mark ((List.range n).map fun v => if v ∈ V' then 1 else 0) *
      Assn.block newId n * Assn.block oldId cap
  post := fun (n, V', cap) args r => ⨆ (mark : ℕ) (newId : ℕ) (oldId : ℕ) (nid : List ℕ),
    ⌜args = [mark, n, newId, oldId] ∧ r = V'.card ∧ nid.length = n ∧
      ∀ v ∈ V', nid.getD v 0 = (compactVerts V').idxOf v⌝ *
      Assn.list mark ((List.range n).map fun v => if v ∈ V' then 1 else 0) *
      Assn.list newId nid *
      Assn.list oldId (compactVerts V') *
      Assn.block (oldId + V'.card) (cap - V'.card)

theorem buildCompactMaps_noRand : buildCompactMaps.NoRand := by
  simp [buildCompactMaps, forRange, forUp, Stmt.NoRand]

private def compactPrefix (V' : Finset ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter (fun v => decide (v ∈ V'))

private lemma compactPrefix_succ (V' : Finset ℕ) (i : ℕ) :
    compactPrefix V' (i + 1) =
      if i ∈ V' then compactPrefix V' i ++ [i] else compactPrefix V' i := by
  unfold compactPrefix
  rw [List.range_succ, List.filter_append]
  by_cases hi : i ∈ V' <;> simp [hi]

private lemma compactPrefix_sub_compactVerts {n : ℕ} {V' : Finset ℕ} (hV : V' ⊆ Finset.range n)
    {i : ℕ} (hi : i ≤ n) :
    ∃ suf, compactVerts V' = compactPrefix V' i ++ suf := by
  rw [compactVerts_eq_filter_range hV]
  have hr : List.range n = List.range i ++ (List.range (n - i)).map (i + ·) := by
    have := List.range_add (n := i) (m := n - i)
    rwa [Nat.add_sub_cancel' hi] at this
  rw [hr, List.filter_append]
  exact ⟨_, rfl⟩

private lemma compactPrefix_length_le {n : ℕ} {V' : Finset ℕ} (hV : V' ⊆ Finset.range n)
    {i : ℕ} (hi : i ≤ n) : (compactPrefix V' i).length ≤ V'.card := by
  obtain ⟨suf, hsuf⟩ := compactPrefix_sub_compactVerts hV hi
  have := congrArg List.length hsuf
  rw [compactVerts_length, List.length_append] at this
  omega

private lemma compactPrefix_idxOf {n : ℕ} {V' : Finset ℕ} (hV : V' ⊆ Finset.range n)
    {v : ℕ} (hv : v < n) (hmem : v ∈ V') :
    (compactVerts V').idxOf v = (compactPrefix V' v).length := by
  obtain ⟨suf, hsuf⟩ := compactPrefix_sub_compactVerts hV (by omega : v + 1 ≤ n)
  rw [compactPrefix_succ] at hsuf
  simp only [hmem, ↓reduceIte, List.append_assoc, List.singleton_append] at hsuf
  have hnot : v ∉ compactPrefix V' v := by
    simp [compactPrefix]
  rw [hsuf, List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]

private lemma compactPrefix_append_set {n : ℕ} {V' : Finset ℕ} {old0 : List ℕ} {cap v : ℕ}
    (hV : V' ⊆ Finset.range n) (hcap : V'.card ≤ cap) (hold0 : old0.length = cap)
    (hv : v < n) (hmem : v ∈ V') :
    (compactPrefix V' v ++ old0.drop (compactPrefix V' v).length).set
        (compactPrefix V' v).length v =
      compactPrefix V' (v + 1) ++ old0.drop (compactPrefix V' (v + 1)).length := by
  have hlen_lt : (compactPrefix V' v).length < cap := by
    have hle := compactPrefix_length_le hV (by omega : v + 1 ≤ n)
    rw [compactPrefix_succ] at hle
    simp only [hmem, ↓reduceIte, List.length_append, List.length_singleton] at hle
    omega
  rw [compactPrefix_succ]
  simp only [hmem, ↓reduceIte, List.length_append, List.length_singleton]
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self,
    List.drop_eq_getElem_cons (by omega), List.set_cons_zero, List.append_assoc,
    List.singleton_append]

private def BuildMapsInv (n : ℕ) (V' : Finset ℕ) (i : ℕ) (nid : List ℕ) : Prop :=
  i ≤ n ∧ nid.length = n ∧ ∀ u < i, u ∈ V' → nid.getD u 0 = (compactVerts V').idxOf u

private lemma block_eq_iSup' (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

theorem buildCompactMaps_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildCompactMaps) :
    Meets w p f ((buildCompactMapsSpec w).withCost fun x _ => 45 * x.1 + 30) := by
  sep_enter ⟨n, V', cap⟩ with hV hcap hn h1
  sep_apply block_eq_iSup' newId n
  sep_apply block_eq_iSup' oldId cap
  set mks := (List.range n).map (fun v => if v ∈ V' then 1 else 0)
  have hmks : mks.length = n := by simp [mks]
  sep_run
  sep_for (fun v (nid : List ℕ) =>
    ⟨[mark, n, newId, oldId, (compactPrefix V' v).length, v],
      BuildMapsInv n V' v nid,
      36 * (n - v) + 4,
      [Assn.list mark mks,
       Assn.list newId nid,
       Assn.list oldId (compactPrefix V' v ++ ys_1.drop (compactPrefix V' v).length)]⟩) with nid
  · have ⟨hle, hnidLen, hnidMap⟩ := hinv
    have hmk_get : mks[v]'(by omega) = if v ∈ V' then 1 else 0 := by simp [mks]
    have hpref_len : (compactPrefix V' v).length ≤ V'.card :=
      compactPrefix_length_le hV (by omega)
    have hlen_old : (compactPrefix V' v ++ ys_1.drop (compactPrefix V' v).length).length = cap := by
      simp [h_1]; omega
    by_cases hv : v ∈ V'
    · have hpref_lt : (compactPrefix V' v).length < V'.card := by
        have hle1 := compactPrefix_length_le hV (by omega : v + 1 ≤ n)
        rw [compactPrefix_succ] at hle1
        simp only [hv, ↓reduceIte, List.length_append, List.length_singleton] at hle1
        omega
      have hV_le_n : V'.card ≤ n := by
        calc V'.card ≤ (Finset.range n).card := Finset.card_le_card hV
          _ = n := Finset.card_range n
      have hcnt_lt : (compactPrefix V' v).length < 2 ^ w := by omega
      have hcnt1_lt : (compactPrefix V' v).length + 1 < 2 ^ w := by omega
      have hcond1 : mks[v]'(by omega) = 1 := by simp only [hmk_get, hv, ↓reduceIte]
      have hnext_inv : BuildMapsInv n V' (v + 1) (nid.set v (compactPrefix V' v).length) := by
        refine ⟨by omega, by simp [hnidLen], fun u hu huV => ?_⟩
        by_cases huv : u = v
        · subst huv
          rw [list_getD_eq_getElem _ _ (by simp [hnidLen]; omega), List.getElem_set_self,
            compactPrefix_idxOf hV hhi hv]
        · rw [list_getD_eq_getElem _ _ (by simp [hnidLen]; omega),
            List.getElem_set_ne (by omega), ← list_getD_eq_getElem _ _ (by omega)]
          exact hnidMap u (by omega) huV
      have hold_step := compactPrefix_append_set hV hcap h_1 hhi hv
      have hpref_succ_len : (compactPrefix V' (v + 1)).length = (compactPrefix V' v).length + 1 := by
        rw [compactPrefix_succ]
        simp only [hv, ↓reduceIte, List.length_append, List.length_singleton]
      sep_step
      · sep_run
    · have hcond0 : mks[v]'(by omega) = 0 := by simp only [hmk_get, hv, ↓reduceIte]
      have hpref_eq : compactPrefix V' (v + 1) = compactPrefix V' v := by
        rw [compactPrefix_succ]
        simp only [hv, ↓reduceIte]
      have hnext_inv : BuildMapsInv n V' (v + 1) nid := by
        refine ⟨by omega, hnidLen, fun u hu huV => ?_⟩
        have huv : u ≠ v := fun h => hv (h ▸ huV)
        exact hnidMap u (by omega) huV
      sep_step
      · sep_run
  · have ⟨_, hnidLen, hnidMap⟩ := hinv
    have hpref_full : compactPrefix V' n = compactVerts V' :=
      (compactVerts_eq_filter_range hV).symm
    have hpref_len : (compactPrefix V' n).length = V'.card := by
      rw [hpref_full, compactVerts_length]
    have hnid_all : ∀ v ∈ V', nid.getD v 0 = (compactVerts V').idxOf v :=
      fun v hv => hnidMap v (Finset.mem_range.mp (hV hv)) hv
    have hold_split :
        Assn.list oldId (compactPrefix V' n ++ ys_1.drop (compactPrefix V' n).length) ≤
          Assn.list oldId (compactVerts V') * Assn.block (oldId + V'.card) (cap - V'.card) := by
      rw [Assn.list_append, hpref_len, hpref_full]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [h_1]))
    sep_apply hold_split
    sep_run

/-! ### Sub-procedure 2: relabel edges -/

/-- Relabel each edge `(u, v)` at `e` to `(newId[u], newId[v])` at `eOut`. -/
wram_def relabelEdges (e, m, newId, eOut) {
  for j in 0 .. m {
    p := j + j
    u := mem[e + p]
    v := mem[e + (p + 1)]
    mem[eOut + p] := mem[newId + u]
    mem[eOut + (p + 1)] := mem[newId + v]
  }
  return 0
}

theorem relabelEdges_noRand : relabelEdges.NoRand := by
  simp [relabelEdges, forRange, forUp, Stmt.NoRand]

/-! ### Sub-procedure 3: map a violating set back through `oldId` -/

/-- Map a vertex list `S'` at `sIn` back to original vertex names at `sOut` using `oldId`. -/
wram_def mapBackViolating (oldId, sIn, sLen, sOut) {
  for i in 0 .. sLen {
    u := mem[sIn + i]
    mem[sOut + i] := mem[oldId + u]
  }
  return 0
}

theorem mapBackViolating_noRand : mapBackViolating.NoRand := by
  simp [mapBackViolating, forRange, forUp, Stmt.NoRand]

end Arboricity.Full
