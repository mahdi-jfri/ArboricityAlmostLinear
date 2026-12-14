module

public import Arboricity.Star.ProgDefs
public import WordRAM.Syntax

/-!
# Star insertion, Step 3a: Assigning active vertex node IDs

This file implements `starAssignVNodes`, the linear scan of Step 3 (Section 3.5) that scans the `2
* m` endpoint cells of `H` in input order and assigns consecutive
1-based vertex-node IDs (`1, …, numV`) in a size-`n` array `vNode` to every vertex `v ≠ r` that
meets at least one edge of `H`, in `O(m + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-- Scan the `2 * m` endpoint cells of `H` at `eAddr` and assign 1-based vertex-node IDs in
`vNode` to every endpoint `≠ r`, returning `numV`. -/
wram_def starAssignVNodes (eAddr, m, r, vNode) {
  numV := 0
  idx := 0
  lim := 2 * m
  while (idx < lim) {
    u := mem[eAddr + idx]
    if (u == r) {
      idx := idx + 1
    } else {
      vu := mem[vNode + u]
      if (vu == 0) {
        numV := numV + 1
        mem[vNode + u] := numV
        idx := idx + 1
      } else {
        idx := idx + 1
      }
    }
  }
  return numV
}

/-- `vNode` (length `n`) maps each `v ∈ vList` to `vList.idxOf v + 1` and all other `v < n` to
`0`. -/
def VNodeMap (n : ℕ) (vList vNode : List ℕ) : Prop :=
  vNode.length = n ∧ vList.Nodup ∧ (∀ v ∈ vList, v < n) ∧
  ∀ v < n, vNode.getD v 0 = if v ∈ vList then vList.idxOf v + 1 else 0

/-- Specification of `starAssignVNodes`. -/
def starAssignVNodesSpec (w : ℕ) : Spec (Multigraph × ℕ) where
  pre := fun (H, r) args => ⨆ (eA : ℕ) (vnA : ℕ),
    ⌜args = [eA, H.m, r, vnA] ∧ H.IsValid ∧ r < H.n ∧ 2 * H.m + 2 < 2 ^ w ∧ H.n < 2 ^ w⌝ *
    Assn.list eA (edgeCells H.edges) *
    Assn.free vnA H.n
  post := fun (H, r) args ret => ⨆ (eA : ℕ) (vnA : ℕ) (vList : List ℕ) (vNode : List ℕ),
    ⌜args = [eA, H.m, r, vnA] ∧ ret = vList.length ∧
      IsActiveVerts H r vList ∧ VNodeMap H.n vList vNode⌝ *
    Assn.list eA (edgeCells H.edges) *
    Assn.list vnA vNode

private theorem vNodeMap_addVert {n x : ℕ} {vList vNode : List ℕ}
    (hm : VNodeMap n vList vNode) (hx : x < n) (hnot : x ∉ vList) :
    VNodeMap n (vList ++ [x]) (vNode.set x (vList.length + 1)) := by
  obtain ⟨hlen, hnd, hlt, hmap⟩ := hm
  refine ⟨by simp [hlen],
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩,
    fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact hlt v hv
      · simp only [List.mem_singleton] at hv; exact hv ▸ hx,
    fun v hv => ?_⟩
  by_cases hvx : v = x
  · subst hvx
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_self]
    have hmem : v ∈ vList ++ [v] := List.mem_append_right _ (by simp)
    have hidx : (vList ++ [v]).idxOf v = vList.length := by
      rw [List.idxOf_append_of_notMem hnot]; simp
    simp [hmem, hidx]
  · rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_ne (Ne.symm hvx),
      ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), hmap v hv]
    by_cases hvL : v ∈ vList
    · have hmem : v ∈ vList ++ [x] := List.mem_append_left _ hvL
      have hidx : (vList ++ [x]).idxOf v = vList.idxOf v := List.idxOf_append_of_mem hvL
      simp [hvL, hmem, hidx]
    · have hnot' : v ∉ vList ++ [x] := by simp [hvL, hvx]
      simp [hvL, hnot']

private theorem edgeCells_getElem_lt {H : Multigraph} (hV : H.IsValid) {idx : ℕ}
    (hidx : idx < 2 * H.m) :
    (edgeCells H.edges)[idx]'(by rw [length_edgeCells_multigraph]; exact hidx) < H.n := by
  have he : idx / 2 < H.m := by omega
  rcases Nat.even_or_odd' idx with ⟨k, rfl | rfl⟩
  · have h : k < H.m := by omega
    rw [edgeCells_getElem_even h]; exact edgeFst_lt hV h
  · have h : k < H.m := by omega
    rw [edgeCells_getElem_odd h]; exact edgeSnd_lt hV h

private theorem exists_edgeCells_iff_hasIncidentEdge {H : Multigraph} (x : ℕ) :
    (∃ k < 2 * H.m, (edgeCells H.edges).getD k 0 = x) ↔ HasIncidentEdge H x := by
  have hlen := length_edgeCells_multigraph H
  constructor
  · rintro ⟨k, hk, hget⟩
    rw [List.getD_eq_getElem _ _ (by omega)] at hget
    rcases Nat.even_or_odd' k with ⟨e, rfl | rfl⟩
    · have he : e < H.m := by omega
      rw [edgeCells_getElem_even he] at hget
      exact ⟨e, he, (isMeeting_singleton_iff_of_lt he).mpr (Or.inl hget)⟩
    · have he : e < H.m := by omega
      rw [edgeCells_getElem_odd he] at hget
      exact ⟨e, he, (isMeeting_singleton_iff_of_lt he).mpr (Or.inr hget)⟩
  · rintro ⟨e, he, hm⟩
    rw [isMeeting_singleton_iff_of_lt he] at hm
    rcases hm with h1 | h2
    · refine ⟨2 * e, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), edgeCells_getElem_even he]; exact h1
    · refine ⟨2 * e + 1, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), edgeCells_getElem_odd he]; exact h2

private structure AssignVSt where
  idx : ℕ
  u : ℕ
  vu : ℕ
  vList : List ℕ
  vNode : List ℕ

private def AssignVInv (H : Multigraph) (r : ℕ) (st : AssignVSt) : Prop :=
  st.idx ≤ 2 * H.m ∧
  st.vList.length ≤ st.idx ∧
  VNodeMap H.n st.vList st.vNode ∧
  ∀ x, x ∈ st.vList ↔ x ≠ r ∧ ∃ k < st.idx, (edgeCells H.edges).getD k 0 = x

/-- Explicit cost proof for `starAssignVNodes`: `85 * m + 40`. -/
theorem starAssignVNodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starAssignVNodes) :
    Meets w p f ((starAssignVNodesSpec w).withCost fun x _ => 85 * x.1.m + 40) := by
  sep_enter ⟨H, r⟩ with hV hr hm2 hn
  have hec_len : (edgeCells H.edges).length = 2 * H.m := length_edgeCells_multigraph H
  have hfree : Assn.free vnA H.n = Assn.list vnA (List.replicate H.n 0) := rfl
  sep_apply hfree
  sep_step
  sep_step
  sep_step
  have hm0 : VNodeMap H.n [] (List.replicate H.n 0) :=
    ⟨List.length_replicate, List.nodup_nil, fun _ h => by simp at h, fun v hv => by
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; simp⟩
  have hinv0 : AssignVInv H r ⟨0, 0, 0, [], List.replicate H.n 0⟩ :=
    ⟨Nat.zero_le _, by simp, hm0, fun x => by simp⟩
  sep_while (fun st : AssignVSt =>
      (⟨[eA, H.m, r, vnA, st.vList.length, st.idx, 2 * H.m, st.u, st.vu],
        AssignVInv H r st,
        42 * (2 * H.m - st.idx) + 12,
        [Assn.list eA (edgeCells H.edges), Assn.list vnA st.vNode]⟩ : SInv))
    (fun st => 2 * H.m - st.idx)
    from ⟨0, 0, 0, [], List.replicate H.n 0⟩
    with ⟨idx, u, vu, vList, vNode⟩
  · dsimp only [AssignVInv] at hinv
    obtain ⟨hile, hlen_le, hvmap, hiff⟩ := hinv
    have hvnlen := hvmap.1
    have hult : (edgeCells H.edges)[idx]'(by omega) < H.n := edgeCells_getElem_lt hV hcond
    have hu_get : (edgeCells H.edges)[idx]'(by omega) = (edgeCells H.edges).getD idx 0 :=
      (List.getD_eq_getElem _ _ (by omega)).symm
    have hiff_same : (edgeCells H.edges).getD idx 0 = r ∨ (edgeCells H.edges).getD idx 0 ∈ vList →
        ∀ x, x ∈ vList ↔ x ≠ r ∧ ∃ k < idx + 1, (edgeCells H.edges).getD k 0 = x := by
      intro hcase x
      rw [hiff x]
      constructor
      · rintro ⟨hxr, k, hk, hgk⟩; exact ⟨hxr, k, by omega, hgk⟩
      · rintro ⟨hxr, k, hk, hgk⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | rfl
        · exact ⟨hxr, k, hklt, hgk⟩
        · rcases hcase with hvr | hvL
          · exact absurd (hgk.symm.trans hvr) hxr
          · exact (hiff x).mp (hgk ▸ hvL)
    sep_step
    rw [hu_get] at hu_1
    subst hu_1
    sep_step
    · -- u == r
      sep_step
      have hinv' : AssignVInv H r ⟨idx + 1, (edgeCells H.edges).getD idx 0, vu, vList, vNode⟩ := by
        dsimp only [AssignVInv]
        exact ⟨by omega, by omega, hvmap, hiff_same (Or.inl hcond_1)⟩
      sep_exists (⟨idx + 1, (edgeCells H.edges).getD idx 0, vu, vList, vNode⟩ : AssignVSt)
    · -- u ≠ r
      have hult' : (edgeCells H.edges).getD idx 0 < H.n := hu_get ▸ hult
      sep_step
      have hvu_get : vNode[(edgeCells H.edges).getD idx 0]'(by omega) =
          vNode.getD ((edgeCells H.edges).getD idx 0) 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      rw [hvu_get] at hvu_1
      subst hvu_1
      sep_step
      · -- vu == 0: add new vertex
        have hnotL : (edgeCells H.edges).getD idx 0 ∉ vList := by
          intro hm; rw [hvmap.2.2.2 _ hult'] at hcond_2; simp only [hm, ↓reduceIte] at hcond_2; omega
        have hvm' := vNodeMap_addVert hvmap hult' hnotL
        have hlen' : (vList ++ [(edgeCells H.edges).getD idx 0]).length = vList.length + 1 := by simp
        sep_step
        subst hnumV
        sep_step
        sep_step
        rw [← hlen']
        have hinv' : AssignVInv H r ⟨idx + 1, (edgeCells H.edges).getD idx 0,
            vNode.getD ((edgeCells H.edges).getD idx 0) 0,
            vList ++ [(edgeCells H.edges).getD idx 0],
            vNode.set ((edgeCells H.edges).getD idx 0) (vList.length + 1)⟩ := by
          dsimp only [AssignVInv]
          refine ⟨by omega, by rw [hlen']; omega, hvm', fun x => ?_⟩
          rw [List.mem_append, List.mem_singleton, hiff x]
          constructor
          · rintro (⟨hxr, k, hk, hgk⟩ | rfl)
            · exact ⟨hxr, k, by omega, hgk⟩
            · exact ⟨hcond_1, idx, Nat.lt_succ_self idx, rfl⟩
          · rintro ⟨hxr, k, hk, hgk⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | rfl
            · exact Or.inl ⟨hxr, k, hklt, hgk⟩
            · exact Or.inr hgk.symm
        sep_exists (⟨idx + 1, (edgeCells H.edges).getD idx 0,
            vNode.getD ((edgeCells H.edges).getD idx 0) 0,
            vList ++ [(edgeCells H.edges).getD idx 0],
            vNode.set ((edgeCells H.edges).getD idx 0) (vList.length + 1)⟩ : AssignVSt)
      · -- vu ≠ 0: already seen
        have hinL : (edgeCells H.edges).getD idx 0 ∈ vList := by
          by_contra hnot; rw [hvmap.2.2.2 _ hult'] at hcond_2; simp only [hnot, ↓reduceIte] at hcond_2; exact hcond_2 rfl
        sep_step
        have hinv' : AssignVInv H r ⟨idx + 1, (edgeCells H.edges).getD idx 0,
            vNode.getD ((edgeCells H.edges).getD idx 0) 0, vList, vNode⟩ := by
          dsimp only [AssignVInv]
          exact ⟨by omega, by omega, hvmap, hiff_same (Or.inr hinL)⟩
        sep_exists (⟨idx + 1, (edgeCells H.edges).getD idx 0,
            vNode.getD ((edgeCells H.edges).getD idx 0) 0, vList, vNode⟩ : AssignVSt)
  · dsimp only [AssignVInv] at hinv
    obtain ⟨hile, hlen_le, hvmap, hiff⟩ := hinv
    have hidx_eq : idx = 2 * H.m := by omega
    subst hidx_eq
    have hact : IsActiveVerts H r vList :=
      ⟨hvmap.2.1, hlen_le, fun x => by rw [hiff x, exists_edgeCells_iff_hasIncidentEdge x]⟩
    sep_run

end Arboricity.Star
