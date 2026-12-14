module

public import Arboricity.Star.ProgRootPass1
public import WordRAM.Syntax

/-!
# Star insertion, Step 2b helpers: Per-color adjacency build, edge-CN fill, and clear

This file implements the linear-in-`|E_j|` helper procedures used by `starProcessColor`
(Section 3.5):

* `starAddHalfEdge`: prepends one directed half-edge `(u → w, edge e)` at slot `heCnt`, appending
  `u` to `touched` if `adjHead[u] == 0`, in `O(1)` steps.
* `starBuildColorAdj`: walks the linked list `colorHead[j]` of old edges of color `j` calling
  `starAddHalfEdge` twice per edge to build undirected half-edge adjacency lists (`ColorAdj`) and
  the nodup list `touched` of endpoints, in `O(|E_j| + 1)` steps.
* `starFillEdgeCN`: walks `colorHead[j]` to record `edgeCN1[e] := vCN[u]` and
  `edgeCN2[e] := vCN[v]` for every old edge `e = (u, v)` of color `j`, in `O(|E_j| + 1)` steps.
* `starClearColor`: clears `adjHead`, `vis`, `vDepth`, `vCN` at the `tLen` vertices in `touched`,
  restoring all four size-`n` arrays to all zeros in `O(tLen + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

private theorem list_getD_set_self (l : List ℕ) {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private theorem list_getD_set_ne (l : List ℕ) {i j v : ℕ} (hj : j < l.length) (hne : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_set_ne hne,
    ← List.getD_eq_getElem _ _ hj]

/-! ### Helper 1a: Adding one directed half-edge (`starAddHalfEdge`) -/

/-- Prepend one directed half-edge `(u → w, edge e)` at fresh slot `heCnt`, appending `u` to
`touched` when `adjHead[u] == 0`, and return the updated `tLen`. -/
wram_def starAddHalfEdge (adjHead, heTo, heEdge, heNext, touched, u, w, e, heCnt, tLen) {
  hu := mem[adjHead + u]
  mem[heTo + heCnt] := w
  mem[heEdge + heCnt] := e
  mem[heNext + heCnt] := hu
  mem[adjHead + u] := heCnt + 1
  if (hu == 0) {
    mem[touched + tLen] := u
    return tLen + 1
  } else {
    return tLen
  }
}

/-- Named value for `starAddHalfEdge`. -/
structure AddHalfEdgeVal where
  n : ℕ
  m2 : ℕ
  u : ℕ
  w : ℕ
  e : ℕ
  heCnt : ℕ
  tLen : ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  tBuf : List ℕ

/-- Specification of `starAddHalfEdge`. -/
def starAddHalfEdgeSpec (w : ℕ) : Spec AddHalfEdgeVal where
  pre v args := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (tA : ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, tA, v.u, v.w, v.e, v.heCnt, v.tLen] ∧
      v.adjHead.length = v.n ∧ v.heTo.length = v.m2 ∧ v.heEdge.length = v.m2 ∧
      v.heNext.length = v.m2 ∧ v.tBuf.length = v.n ∧
      v.u < v.n ∧ v.heCnt < v.m2 ∧
      (v.adjHead.getD v.u 0 = 0 → v.tLen < v.n) ∧
      v.n < 2 ^ w ∧ v.m2 + 2 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list heToA v.heTo *
    Assn.list heEdgeA v.heEdge *
    Assn.list heNextA v.heNext *
    Assn.list tA v.tBuf
  post v args ret := ⨆ (adjA : ℕ) (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (tA : ℕ),
    ⌜args = [adjA, heToA, heEdgeA, heNextA, tA, v.u, v.w, v.e, v.heCnt, v.tLen] ∧
      ret = (if v.adjHead.getD v.u 0 = 0 then v.tLen + 1 else v.tLen)⌝ *
    Assn.list adjA (v.adjHead.set v.u (v.heCnt + 1)) *
    Assn.list heToA (v.heTo.set v.heCnt v.w) *
    Assn.list heEdgeA (v.heEdge.set v.heCnt v.e) *
    Assn.list heNextA (v.heNext.set v.heCnt (v.adjHead.getD v.u 0)) *
    Assn.list tA (if v.adjHead.getD v.u 0 = 0 then v.tBuf.set v.tLen v.u else v.tBuf)

/-- Explicit cost proof for `starAddHalfEdge`: `60`. -/
theorem starAddHalfEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starAddHalfEdge) :
    Meets w p f ((starAddHalfEdgeSpec w).withCost fun _ _ => 60) := by
  sep_enter v with hadjl htol hedgel hnxtl htl hult hcnt htlt hn hm2
  have hcnt1_w : v.heCnt + 1 < 2 ^ w := by omega
  sep_step
  have hhu_get : v.adjHead[v.u]'(by omega) = v.adjHead.getD v.u 0 :=
    (List.getD_eq_getElem _ _ (by omega)).symm
  rw [hhu_get] at hhu
  subst hhu
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  · have htlt' := htlt hcond
    have ht1_w : v.tLen + 1 < 2 ^ w := by omega
    sep_step
    sep_step
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
  · sep_step
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]

/-! ### Helper 1b: Building half-edge adjacency lists for one old color -/

/-- Build undirected half-edge adjacency lists for color `j` and list all touched vertices. -/
wram_def starBuildColorAdj (addHeP : ℕ)
    (eAddr, colorHead, colorNext, adjHead, heTo, heEdge, heNext, touched, j) {
  cur := mem[colorHead + j]
  heCnt := 0
  tLen := 0
  while (0 < cur) {
    e := cur - 1
    u := mem[eAddr + 2 * e]
    v := mem[eAddr + 2 * e + 1]
    tLen := addHeP(adjHead, heTo, heEdge, heNext, touched, u, v, e, heCnt, tLen)
    heCnt := heCnt + 1
    tLen := addHeP(adjHead, heTo, heEdge, heNext, touched, v, u, e, heCnt, tLen)
    heCnt := heCnt + 1
    cur := mem[colorNext + e]
    skip
  }
  return tLen
}

/-- Named value for `starBuildColorAdj`. -/
structure BuildAdjVal where
  H : Multigraph
  r : ℕ
  k : ℕ
  c : ℕ → ℕ
  j : ℕ
  colorHead : List ℕ
  colorNext : List ℕ
  heTo₀ : List ℕ
  heEdge₀ : List ℕ
  heNext₀ : List ℕ
  touched₀ : List ℕ

/-- Specification of `starBuildColorAdj`. -/
def starBuildColorAdjSpec (w : ℕ) : Spec BuildAdjVal where
  pre v args := ⨆ (eA : ℕ) (chA : ℕ) (cnA : ℕ) (adjA : ℕ)
      (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (tA : ℕ),
    ⌜args = [eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, tA, v.j] ∧
      v.H.IsValid ∧ v.H.IsColoringOff v.k v.c {v.r} ∧
      1 ≤ v.j ∧ v.j ≤ v.k ∧ v.k < v.H.m ∧
      LinkedBuckets (v.H.m + 1) v.H.m v.colorHead v.colorNext (colorChain v.H.m v.c 0) ∧
      v.heTo₀.length = 2 * v.H.m ∧ v.heEdge₀.length = 2 * v.H.m ∧
      v.heNext₀.length = 2 * v.H.m ∧ v.touched₀.length = v.H.n ∧
      v.H.n < 2 ^ w ∧ 2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list adjA (List.replicate v.H.n 0) *
    Assn.list heToA v.heTo₀ *
    Assn.list heEdgeA v.heEdge₀ *
    Assn.list heNextA v.heNext₀ *
    Assn.list tA v.touched₀
  post v args ret := ⨆ (eA : ℕ) (chA : ℕ) (cnA : ℕ) (adjA : ℕ)
      (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (tA : ℕ)
      (adjHead : List ℕ) (heTo : List ℕ) (heEdge : List ℕ) (heNext : List ℕ)
      (tBuf : List ℕ) (T : List ℕ) (heChains : ℕ → List ℕ),
    ⌜args = [eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, tA, v.j] ∧
      ret = T.length ∧
      T.Nodup ∧
      T.length ≤ 2 * (colorChain v.H.m v.c 0 v.j).length ∧
      QueueBuf v.H.n T tBuf ∧
      (∀ u, u ∈ T ↔ HasOldColorAt v.H v.r v.c u v.j) ∧
      ColorAdj v.H (oldColorEdges v.H v.r v.c v.j) adjHead heTo heEdge heNext heChains ∧
      (∀ u < v.H.n, u ∉ T → adjHead.getD u 0 = 0) ∧
      chainDegSum heChains T.toFinset = 2 * (colorChain v.H.m v.c 0 v.j).length⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list adjA adjHead *
    Assn.list heToA heTo *
    Assn.list heEdgeA heEdge *
    Assn.list heNextA heNext *
    Assn.list tA tBuf

private structure BuildAdjGood (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (j : ℕ)
    (pref : List ℕ) (adjHead heTo heEdge heNext : List ℕ)
    (heChains : ℕ → List ℕ) (T tBuf : List ℕ) (heCnt : ℕ) : Prop where
  heCnt_eq : heCnt = 2 * pref.length
  heCnt_le : heCnt ≤ 2 * H.m
  buckets : LinkedBuckets H.n (2 * H.m) adjHead heNext heChains
  heTo_len : heTo.length = 2 * H.m
  heEdge_len : heEdge.length = 2 * H.m
  idx_lt_cnt : ∀ x < H.n, ∀ idx ∈ heChains x, idx < heCnt
  he_valid : ∀ x < H.n, ∀ idx ∈ heChains x,
    heTo.getD idx 0 < H.n ∧ heEdge.getD idx 0 ∈ oldColorEdges H r c j ∧
    H.Joins (heEdge.getD idx 0) x (heTo.getD idx 0)
  he_pref : ∀ e ∈ pref,
    (∃ idx ∈ heChains (edgeFst H e), heTo.getD idx 0 = edgeSnd H e ∧ heEdge.getD idx 0 = e) ∧
    (∃ idx ∈ heChains (edgeSnd H e), heTo.getD idx 0 = edgeFst H e ∧ heEdge.getD idx 0 = e)
  T_nodup : T.Nodup
  T_lt : ∀ x ∈ T, x < H.n
  T_iff : ∀ x < H.n, x ∈ T ↔ heChains x ≠ []
  T_len_le : T.length ≤ heCnt
  tBuf_ok : QueueBuf H.n T tBuf
  deg_sum : chainDegSum heChains T.toFinset = heCnt

private theorem addHalfEdge_step {H : Multigraph} {F : Set ℕ}
    {adjHead heTo heEdge heNext : List ℕ} {heChains : ℕ → List ℕ} {T tBuf : List ℕ}
    {heCnt u w e : ℕ}
    (hb : LinkedBuckets H.n (2 * H.m) adjHead heNext heChains)
    (hto_len : heTo.length = 2 * H.m) (hedge_len : heEdge.length = 2 * H.m)
    (hidx_lt : ∀ x < H.n, ∀ idx ∈ heChains x, idx < heCnt)
    (hvalid : ∀ x < H.n, ∀ idx ∈ heChains x,
      heTo.getD idx 0 < H.n ∧ heEdge.getD idx 0 ∈ F ∧ H.Joins (heEdge.getD idx 0) x (heTo.getD idx 0))
    (hTnd : T.Nodup) (hTlt : ∀ x ∈ T, x < H.n)
    (hTiff : ∀ x < H.n, x ∈ T ↔ heChains x ≠ [])
    (hTlen : T.length ≤ heCnt) (htBuf : QueueBuf H.n T tBuf)
    (hdeg : chainDegSum heChains T.toFinset = heCnt)
    (hcnt_lt : heCnt < 2 * H.m) (hu : u < H.n) (hw : w < H.n) (heF : e ∈ F) (hjuw : H.Joins e u w) :
    let T' := if adjHead.getD u 0 = 0 then T ++ [u] else T
    let tBuf' := if adjHead.getD u 0 = 0 then tBuf.set T.length u else tBuf
    let adjHead' := adjHead.set u (heCnt + 1)
    let heTo' := heTo.set heCnt w
    let heEdge' := heEdge.set heCnt e
    let heNext' := heNext.set heCnt (adjHead.getD u 0)
    let heChains' := Function.update heChains u (heCnt :: heChains u)
    (adjHead.getD u 0 = 0 → T.length < H.n) ∧
    LinkedBuckets H.n (2 * H.m) adjHead' heNext' heChains' ∧
    heTo'.length = 2 * H.m ∧ heEdge'.length = 2 * H.m ∧
    (∀ x < H.n, ∀ idx ∈ heChains' x, idx < heCnt + 1) ∧
    (∀ x < H.n, ∀ idx ∈ heChains' x,
      heTo'.getD idx 0 < H.n ∧ heEdge'.getD idx 0 ∈ F ∧ H.Joins (heEdge'.getD idx 0) x (heTo'.getD idx 0)) ∧
    (∀ x < H.n, ∀ idx ∈ heChains x,
      idx ∈ heChains' x ∧ heTo'.getD idx 0 = heTo.getD idx 0 ∧ heEdge'.getD idx 0 = heEdge.getD idx 0) ∧
    (heCnt ∈ heChains' u ∧ heTo'.getD heCnt 0 = w ∧ heEdge'.getD heCnt 0 = e) ∧
    T'.Nodup ∧ (∀ x ∈ T', x < H.n) ∧
    (∀ x < H.n, x ∈ T' ↔ heChains' x ≠ []) ∧
    T'.length ≤ heCnt + 1 ∧ QueueBuf H.n T' tBuf' ∧
    chainDegSum heChains' T'.toFinset = heCnt + 1 := by
  have hfresh : ∀ x < H.n, heCnt ∉ heChains x := fun x hx hm => by
    have := hidx_lt x hx heCnt hm; omega
  have hb' := hb.prepend hu hcnt_lt hfresh
  have hu_zero_iff : adjHead.getD u 0 = 0 ↔ u ∉ T := by
    rw [hb.head_eq u hu, hTiff u hu]
    cases heChains u <;> simp
  have hTlt_if : adjHead.getD u 0 = 0 → T.length < H.n := by
    intro hz
    have hnot : u ∉ T := hu_zero_iff.mp hz
    have hsub : insert u T.toFinset ⊆ Finset.range H.n := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_range.mpr hu
      · exact Finset.mem_range.mpr (hTlt x (List.mem_toFinset.mp hx))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]),
      List.toFinset_card_of_nodup hTnd, Finset.card_range] at hcard
    omega
  refine ⟨hTlt_if, hb', by simp [hto_len], by simp [hedge_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx idx hidx
    by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self, List.mem_cons] at hidx
      rcases hidx with rfl | hidx
      · omega
      · exact Nat.lt_succ_of_lt (hidx_lt x hx idx hidx)
    · simp only [Function.update_of_ne hxu] at hidx
      exact Nat.lt_succ_of_lt (hidx_lt x hx idx hidx)
  · intro x hx idx hidx
    by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self, List.mem_cons] at hidx
      rcases hidx with rfl | hidx
      · rw [list_getD_set_self heTo (by omega), list_getD_set_self heEdge (by omega)]
        exact ⟨hw, heF, hjuw⟩
      · have hne : heCnt ≠ idx := Nat.ne_of_gt (hidx_lt x hx idx hidx)
        have hilt : idx < 2 * H.m := lt_trans (hidx_lt x hx idx hidx) hcnt_lt
        rw [list_getD_set_ne heTo (by omega) hne, list_getD_set_ne heEdge (by omega) hne]
        exact hvalid x hx idx hidx
    · simp only [Function.update_of_ne hxu] at hidx
      have hne : heCnt ≠ idx := Nat.ne_of_gt (hidx_lt x hx idx hidx)
      have hilt : idx < 2 * H.m := lt_trans (hidx_lt x hx idx hidx) hcnt_lt
      rw [list_getD_set_ne heTo (by omega) hne, list_getD_set_ne heEdge (by omega) hne]
      exact hvalid x hx idx hidx
  · intro x hx idx hidx
    have hne : heCnt ≠ idx := Nat.ne_of_gt (hidx_lt x hx idx hidx)
    have hilt : idx < 2 * H.m := lt_trans (hidx_lt x hx idx hidx) hcnt_lt
    refine ⟨?_, list_getD_set_ne heTo (by omega) hne, list_getD_set_ne heEdge (by omega) hne⟩
    · by_cases hxu : x = u
      · subst hxu; simp [Function.update_self, hidx]
      · simp [Function.update_of_ne hxu, hidx]
  · exact ⟨by simp [Function.update_self], list_getD_set_self heTo (by omega),
      list_getD_set_self heEdge (by omega)⟩
  · split_ifs with hz
    · have hnot := hu_zero_iff.mp hz
      exact List.nodup_append.mpr ⟨hTnd, List.nodup_singleton u, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩
    · exact hTnd
  · intro x hx
    split_ifs at hx with hz
    · rcases List.mem_append.mp hx with hx | hx
      · exact hTlt x hx
      · simp only [List.mem_singleton] at hx; exact hx ▸ hu
    · exact hTlt x hx
  · intro x hx
    by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      split_ifs with hz
      · exact List.mem_append_right _ (by simp)
      · by_contra hnot; exact hz (hu_zero_iff.mpr hnot)
    · simp only [Function.update_of_ne hxu]
      split_ifs with hz
      · simp only [List.mem_append, List.mem_singleton, hxu, or_false]; exact hTiff x hx
      · exact hTiff x hx
  · split_ifs with hz
    · simp; omega
    · omega
  · split_ifs with hz
    · exact htBuf.push (v := u) (hTlt_if hz)
    · exact htBuf
  · split_ifs with hz
    · have hnot := hu_zero_iff.mp hz
      have hu_empty : heChains u = [] := by
        by_contra hne; exact hnot ((hTiff u hu).mpr hne)
      have htf : (T ++ [u]).toFinset = insert u T.toFinset := by
        rw [List.toFinset_append]; ext x; simp
      rw [htf, chainDegSum_insert (by rwa [List.mem_toFinset])]
      have hsum_eq : chainDegSum (Function.update heChains u (heCnt :: heChains u)) T.toFinset =
          chainDegSum heChains T.toFinset := by
        unfold chainDegSum
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ u := fun h => hnot (h ▸ List.mem_toFinset.mp hx)
        simp [Function.update_of_ne hne]
      rw [hsum_eq, hdeg, Function.update_self, hu_empty]; simp; omega
    · have hu_mem : u ∈ T.toFinset := by
        rw [List.mem_toFinset]; by_contra hnot; exact hz (hu_zero_iff.mpr hnot)
      unfold chainDegSum at hdeg ⊢
      rw [← Finset.add_sum_erase _ _ hu_mem] at hdeg ⊢
      have hsum_eq : ∑ x ∈ T.toFinset.erase u,
          (Function.update heChains u (heCnt :: heChains u) x).length =
          ∑ x ∈ T.toFinset.erase u, (heChains x).length := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hsum_eq, Function.update_self, List.length_cons]
      omega

private structure BuildAdjSt where
  cur : ℕ
  heCnt : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
  pref : List ℕ
  rem : List ℕ
  adjHead : List ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  T : List ℕ
  tBuf : List ℕ
  heChains : ℕ → List ℕ

private def BuildAdjInv (val : BuildAdjVal) (st : BuildAdjSt) : Prop :=
  colorChain val.H.m val.c 0 val.j = st.pref ++ st.rem ∧
  st.cur = headPtr st.rem ∧
  BuildAdjGood val.H val.r val.c val.j st.pref st.adjHead st.heTo st.heEdge st.heNext
    st.heChains st.T st.tBuf st.heCnt

/-- Explicit cost proof for `starBuildColorAdj`: `200 * |E_j| + 40`. -/
theorem starBuildColorAdj_meets {w : ℕ} {p : Program} {f addHeP : ℕ}
    (hp : p.procs[f]? = some (starBuildColorAdj addHeP))
    (hadd : Meets w p addHeP ((starAddHalfEdgeSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((starBuildColorAdjSpec w).withCost fun v _ =>
      200 * (colorChain v.H.m v.c 0 v.j).length + 40) := by
  sep_enter val with hV hcol hj1 hjk hkm hlb hto0 hedge0 hnxt0 ht0 hn hm2
  have hj_lt : val.j < val.H.m + 1 := by omega
  have hch_len : val.colorHead.length = val.H.m + 1 := hlb.head_len
  have hcn_len : val.colorNext.length = val.H.m := hlb.next_len
  have hec_len : (edgeCells val.H.edges).length = 2 * val.H.m :=
    length_edgeCells_multigraph val.H
  have hchain_le : (colorChain val.H.m val.c 0 val.j).length ≤ val.H.m := by
    unfold colorChain; split_ifs; · simp
    · exact le_trans (List.length_filter_le _ _) (by simp)
  sep_step
  have hcur0 : val.colorHead[val.j]'(by omega) = headPtr (colorChain val.H.m val.c 0 val.j) := by
    rw [← List.getD_eq_getElem _ _ (by omega)]
    have := hlb.head_eq val.j hj_lt
    cases h : colorChain val.H.m val.c 0 val.j <;> simpa [headPtr, h] using this
  rw [hcur0] at hcur
  sep_step
  sep_step
  have hgood0 : BuildAdjGood val.H val.r val.c val.j []
      (List.replicate val.H.n 0) val.heTo₀ val.heEdge₀ val.heNext₀
      (fun _ => []) [] val.touched₀ 0 := by
    refine ⟨rfl, Nat.zero_le _, ?_, hto0, hedge0, fun _ _ _ h => by simp at h,
      fun _ _ _ h => by simp at h, fun _ h => by simp at h, List.nodup_nil,
      fun _ h => by simp at h, fun _ _ => by simp, Nat.zero_le _,
      ⟨ht0, Nat.zero_le _, fun _ h => by simp at h⟩, by simp [chainDegSum]⟩
    exact {
      head_len := List.length_replicate
      next_len := hnxt0
      head_eq := fun b hb => by rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_replicate]
      chain_lt := fun _ _ _ h => by simp at h
      next_eq := fun _ _ _ _ _ h => by simp at h
      disjoint := fun _ _ _ _ _ _ h => by simp at h
      nodup := fun _ _ => List.nodup_nil
    }
  sep_while (fun st : BuildAdjSt =>
      (⟨[eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, tA, val.j,
          st.cur, st.heCnt, st.T.length, st.e, st.u, st.v],
        BuildAdjInv val st,
        200 * st.rem.length + 12,
        [Assn.list eA (edgeCells val.H.edges), Assn.list chA val.colorHead,
         Assn.list cnA val.colorNext, Assn.list adjA st.adjHead,
         Assn.list heToA st.heTo, Assn.list heEdgeA st.heEdge,
         Assn.list heNextA st.heNext, Assn.list tA st.tBuf]⟩ : SInv))
    (fun st => st.rem.length)
    from ⟨cur, 0, 0, 0, 0, [], colorChain val.H.m val.c 0 val.j,
      List.replicate val.H.n 0, val.heTo₀, val.heEdge₀, val.heNext₀, [], val.touched₀, fun _ => []⟩
    with ⟨cur, heCnt, e, u, v, pref, rem, adjHead, heTo, heEdge, heNext, T, tBuf, heChains⟩
  · dsimp only [BuildAdjInv] at hinv
    obtain ⟨hsplit, hcur_eq, hgd⟩ := hinv
    obtain ⟨eIdx, rem', rfl, hcur_val, heIdx_lt, hsplit', hnext_eq⟩ :=
      hlb.walk_step hj_lt hsplit hcur_eq (Nat.ne_of_gt hcond)
    have heIdx_mem : eIdx ∈ colorChain val.H.m val.c 0 val.j := by rw [hsplit]; simp
    have hce_eq : val.c eIdx = val.j := by
      rw [colorChain_zero val.H.m val.c val.j (by omega), List.mem_filter] at heIdx_mem
      exact of_decide_eq_true heIdx_mem.2
    have heF : eIdx ∈ oldColorEdges val.H val.r val.c val.j :=
      ⟨⟨heIdx_lt, (hcol.2 eIdx heIdx_lt).mp (by omega)⟩, hce_eq⟩
    have hje : val.H.Joins eIdx (edgeFst val.H eIdx) (edgeSnd val.H eIdx) := by
      have hm : eIdx < val.H.edges.length := heIdx_lt
      left
      simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some,
        Prod.mk.eta]
    have hult : edgeFst val.H eIdx < val.H.n := edgeFst_lt hV heIdx_lt
    have hvlt : edgeSnd val.H eIdx < val.H.n := edgeSnd_lt hV heIdx_lt
    have hpref_len : pref.length + (rem'.length + 1) ≤ val.H.m := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this
      omega
    have hcnt_eq := hgd.heCnt_eq
    have hcnt_lt1 : heCnt < 2 * val.H.m := by omega
    have hcnt_lt2 : heCnt + 1 < 2 * val.H.m := by omega
    have hadj_len := hgd.buckets.head_len
    have hto_len := hgd.heTo_len
    have hedge_len := hgd.heEdge_len
    have hnxt_len := hgd.buckets.next_len
    have htbuf_len := hgd.tBuf_ok.1
    -- Mathematical steps for both half-edges
    obtain ⟨hTlt1, hb1, hto1, hedge1, hidx1, hval1, hkeep1, hnew1, hTnd1, hTlt1', hTiff1, hTlen1,
        htb1, hdeg1⟩ :=
      addHalfEdge_step hgd.buckets hgd.heTo_len hgd.heEdge_len hgd.idx_lt_cnt hgd.he_valid
        hgd.T_nodup hgd.T_lt hgd.T_iff hgd.T_len_le hgd.tBuf_ok hgd.deg_sum
        hcnt_lt1 hult hvlt heF hje
    set T1 := if adjHead.getD (edgeFst val.H eIdx) 0 = 0 then T ++ [edgeFst val.H eIdx] else T
    set tBuf1 := if adjHead.getD (edgeFst val.H eIdx) 0 = 0 then tBuf.set T.length (edgeFst val.H eIdx) else tBuf
    set adj1 := adjHead.set (edgeFst val.H eIdx) (heCnt + 1)
    set to1 := heTo.set heCnt (edgeSnd val.H eIdx)
    set edge1 := heEdge.set heCnt eIdx
    set next1 := heNext.set heCnt (adjHead.getD (edgeFst val.H eIdx) 0)
    set ch1 := Function.update heChains (edgeFst val.H eIdx) (heCnt :: heChains (edgeFst val.H eIdx))
    have hT1_len : T1.length = if adjHead.getD (edgeFst val.H eIdx) 0 = 0 then T.length + 1 else T.length := by
      dsimp only [T1]; split_ifs <;> simp
    obtain ⟨hTlt2, hb2, hto2, hedge2, hidx2, hval2, hkeep2, hnew2, hTnd2, hTlt2', hTiff2, hTlen2,
        htb2, hdeg2⟩ :=
      addHalfEdge_step hb1 hto1 hedge1 hidx1 hval1 hTnd1 hTlt1' hTiff1 hTlen1 htb1 hdeg1
        hcnt_lt2 hvlt hult heF hje.symm
    set T2 := if adj1.getD (edgeSnd val.H eIdx) 0 = 0 then T1 ++ [edgeSnd val.H eIdx] else T1
    set tBuf2 := if adj1.getD (edgeSnd val.H eIdx) 0 = 0 then tBuf1.set T1.length (edgeSnd val.H eIdx) else tBuf1
    have hT2_len : T2.length = if adj1.getD (edgeSnd val.H eIdx) 0 = 0 then T1.length + 1 else T1.length := by
      dsimp only [T2]; split_ifs <;> simp
    -- Step through the loop body
    sep_step
    have he_eq : cur - 1 = eIdx := by omega
    sep_step
    have hu_get : (edgeCells val.H.edges)[2 * (cur - 1)]'(by omega) = edgeFst val.H eIdx := by
      simp only [he_eq]; exact edgeCells_getElem_even heIdx_lt
    rw [hu_get] at hu_1
    subst hu_1
    sep_step
    have hv_get : (edgeCells val.H.edges)[2 * (cur - 1) + 1]'(by omega) = edgeSnd val.H eIdx := by
      simp only [he_eq]; exact edgeCells_getElem_odd heIdx_lt
    rw [hv_get] at hv_1
    subst hv_1
    -- Call 1: add half-edge u → v
    let arg1 : AddHalfEdgeVal :=
      ⟨val.H.n, 2 * val.H.m, edgeFst val.H eIdx, edgeSnd val.H eIdx, cur - 1, heCnt, T.length,
       adjHead, heTo, heEdge, heNext, tBuf⟩
    sep_step from arg1
    have ht1_eq : tLen = if adjHead.getD (edgeFst val.H eIdx) 0 = 0 then T.length + 1 else T.length := by
      assumption
    dsimp only [arg1] at *
    have hedge1_eq : heEdge.set heCnt (cur - 1) = edge1 := by simp [edge1, he_eq]
    rw [hedge1_eq]
    sep_step
    -- Call 2: add half-edge v → u
    let arg2 : AddHalfEdgeVal :=
      ⟨val.H.n, 2 * val.H.m, edgeSnd val.H eIdx, edgeFst val.H eIdx, cur - 1, heCnt + 1, T1.length,
       adj1, to1, edge1, next1, tBuf1⟩
    have hadj1_l : adj1.length = val.H.n := hb1.head_len
    have hnxt1_l : next1.length = 2 * val.H.m := hb1.next_len
    have htb1_l : tBuf1.length = val.H.n := htb1.1
    rw [ht1_eq, ← hT1_len]
    sep_step from arg2
    have ht2_eq : tLen_1 = if adj1.getD (edgeSnd val.H eIdx) 0 = 0 then T1.length + 1 else T1.length := by
      assumption
    dsimp only [arg2] at *
    have hedge2_eq : edge1.set (heCnt + 1) (cur - 1) = edge1.set (heCnt + 1) eIdx := by simp [he_eq]
    rw [hedge2_eq]
    sep_step
    sep_step
    have hnxt_get : val.colorNext[cur - 1]'(by omega) = headPtr rem' := by
      simp only [he_eq]; rw [← List.getD_eq_getElem _ _ (by omega)]; exact hnext_eq
    rw [hnxt_get] at hcur_1
    subst hcur_1
    sep_step
    -- Build next invariant
    have hpref2 : ∀ e' ∈ pref ++ [eIdx],
        (∃ idx ∈ Function.update ch1 (edgeSnd val.H eIdx) ((heCnt + 1) :: ch1 (edgeSnd val.H eIdx))
            (edgeFst val.H e'),
          (to1.set (heCnt + 1) (edgeFst val.H eIdx)).getD idx 0 = edgeSnd val.H e' ∧
          (edge1.set (heCnt + 1) eIdx).getD idx 0 = e') ∧
        (∃ idx ∈ Function.update ch1 (edgeSnd val.H eIdx) ((heCnt + 1) :: ch1 (edgeSnd val.H eIdx))
            (edgeSnd val.H e'),
          (to1.set (heCnt + 1) (edgeFst val.H eIdx)).getD idx 0 = edgeFst val.H e' ∧
          (edge1.set (heCnt + 1) eIdx).getD idx 0 = e') := by
      intro e' he'
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨⟨i1, hi1, ht1, hed1⟩, ⟨i2, hi2, ht2, hed2⟩⟩ := hgd.he_pref e' he'
        have he'm : e' ∈ colorChain val.H.m val.c 0 val.j := by rw [hsplit]; exact List.mem_append_left _ he'
        have he'lt : e' < val.H.m := by
          rw [colorChain_zero val.H.m val.c val.j (by omega), List.mem_filter, List.mem_range] at he'm
          exact he'm.1
        obtain ⟨hi1', ht1', hed1'⟩ := hkeep1 (edgeFst val.H e') (edgeFst_lt hV he'lt) i1 hi1
        obtain ⟨hi1'', ht1'', hed1''⟩ := hkeep2 (edgeFst val.H e') (edgeFst_lt hV he'lt) i1 hi1'
        obtain ⟨hi2', ht2', hed2'⟩ := hkeep1 (edgeSnd val.H e') (edgeSnd_lt hV he'lt) i2 hi2
        obtain ⟨hi2'', ht2'', hed2''⟩ := hkeep2 (edgeSnd val.H e') (edgeSnd_lt hV he'lt) i2 hi2'
        exact ⟨⟨i1, hi1'', by rw [ht1'', ht1', ht1], by rw [hed1'', hed1', hed1]⟩,
               ⟨i2, hi2'', by rw [ht2'', ht2', ht2], by rw [hed2'', hed2', hed2]⟩⟩
      · simp only [List.mem_singleton] at he'; subst he'
        obtain ⟨hi1', ht1', hed1'⟩ := hkeep2 (edgeFst val.H e') hult heCnt hnew1.1
        exact ⟨⟨heCnt, hi1', by rw [ht1', hnew1.2.1], by rw [hed1', hnew1.2.2]⟩,
               ⟨heCnt + 1, hnew2.1, hnew2.2.1, hnew2.2.2⟩⟩
    have hgd2 : BuildAdjGood val.H val.r val.c val.j (pref ++ [eIdx])
        (adj1.set (edgeSnd val.H eIdx) (heCnt + 1 + 1))
        (to1.set (heCnt + 1) (edgeFst val.H eIdx))
        (edge1.set (heCnt + 1) eIdx)
        (next1.set (heCnt + 1) (adj1.getD (edgeSnd val.H eIdx) 0))
        (Function.update ch1 (edgeSnd val.H eIdx) ((heCnt + 1) :: ch1 (edgeSnd val.H eIdx)))
        T2 tBuf2 (heCnt + 1 + 1) :=
      ⟨by simp; omega, by omega, hb2, hto2, hedge2, hidx2, hval2, hpref2,
        hTnd2, hTlt2', hTiff2, hTlen2, htb2, hdeg2⟩
    have hinv2 : BuildAdjInv val ⟨headPtr rem', heCnt + 1 + 1, cur - 1,
        edgeFst val.H eIdx, edgeSnd val.H eIdx, pref ++ [eIdx], rem',
        adj1.set (edgeSnd val.H eIdx) (heCnt + 1 + 1),
        to1.set (heCnt + 1) (edgeFst val.H eIdx),
        edge1.set (heCnt + 1) eIdx,
        next1.set (heCnt + 1) (adj1.getD (edgeSnd val.H eIdx) 0),
        T2, tBuf2,
        Function.update ch1 (edgeSnd val.H eIdx) ((heCnt + 1) :: ch1 (edgeSnd val.H eIdx))⟩ :=
      ⟨hsplit', rfl, hgd2⟩
    rw [ht2_eq, ← hT2_len]
    sep_exists (⟨headPtr rem', heCnt + 1 + 1, cur - 1,
        edgeFst val.H eIdx, edgeSnd val.H eIdx, pref ++ [eIdx], rem',
        adj1.set (edgeSnd val.H eIdx) (heCnt + 1 + 1),
        to1.set (heCnt + 1) (edgeFst val.H eIdx),
        edge1.set (heCnt + 1) eIdx,
        next1.set (heCnt + 1) (adj1.getD (edgeSnd val.H eIdx) 0),
        T2, tBuf2,
        Function.update ch1 (edgeSnd val.H eIdx) ((heCnt + 1) :: ch1 (edgeSnd val.H eIdx))⟩ : BuildAdjSt)
  · dsimp only [BuildAdjInv] at hinv
    obtain ⟨hsplit, hcur_eq, hgd⟩ := hinv
    have hrem : rem = [] := LinkedBuckets.walk_done hcur_eq (by omega)
    subst hrem
    simp only [List.append_nil] at hsplit
    have hcomplete : ColorAdj val.H (oldColorEdges val.H val.r val.c val.j)
        adjHead heTo heEdge heNext heChains := by
      refine ⟨hgd.buckets, hgd.heTo_len, hgd.heEdge_len, hgd.he_valid, ?_⟩
      intro x hx e he y hy hje
      have he_mem : e ∈ pref := by
        rw [← hsplit, colorChain_zero val.H.m val.c val.j (by omega), List.mem_filter,
          List.mem_range]
        exact ⟨he.1.1, decide_eq_true he.2⟩
      obtain ⟨h1, h2⟩ := hgd.he_pref e he_mem
      have hje0 : val.H.Joins e (edgeFst val.H e) (edgeSnd val.H e) := by
        have hm : e < val.H.edges.length := he.1.1
        left
        simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some,
          Prod.mk.eta]
      rcases hje.eq_endpoints hje0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
    have hT_iff_old : ∀ u, u ∈ T ↔ HasOldColorAt val.H val.r val.c u val.j := by
      intro u
      constructor
      · intro huT
        have hult := hgd.T_lt u huT
        have hne := (hgd.T_iff u hult).mp huT
        cases hch : heChains u with
        | nil => exact absurd hch hne
        | cons idx _ =>
          obtain ⟨_, heF, hj⟩ := hgd.he_valid u hult idx (by rw [hch]; simp)
          exact ⟨heEdge.getD idx 0, heF.1.1, heF.1.2, heF.2,
            (isMeeting_singleton_iff_of_lt heF.1.1).mpr (by
              have hje0 : val.H.Joins (heEdge.getD idx 0) (edgeFst val.H (heEdge.getD idx 0))
                  (edgeSnd val.H (heEdge.getD idx 0)) := by
                have hm : heEdge.getD idx 0 < val.H.edges.length := heF.1.1
                left; simp only [edgeFst, edgeSnd, List.getElem?_eq_getElem hm, Option.map_some,
                  Option.getD_some, Prod.mk.eta]
              rcases hj.eq_endpoints hje0 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1.symm
              · exact Or.inr h1.symm)⟩
      · rintro ⟨e, hem, hnm, hce, hmu⟩
        have hult : u < val.H.n := by
          rw [isMeeting_singleton_iff_of_lt hem] at hmu
          rcases hmu with rfl | rfl
          · exact edgeFst_lt hV hem
          · exact edgeSnd_lt hV hem
        rw [hgd.T_iff u hult]
        have he_mem : e ∈ pref := by
          rw [← hsplit, colorChain_zero val.H.m val.c val.j (by omega), List.mem_filter,
            List.mem_range]
          exact ⟨hem, decide_eq_true hce⟩
        obtain ⟨⟨i1, hi1, _⟩, ⟨i2, hi2, _⟩⟩ := hgd.he_pref e he_mem
        rw [isMeeting_singleton_iff_of_lt hem] at hmu
        rcases hmu with rfl | rfl
        · intro h; rw [h] at hi1; simp at hi1
        · intro h; rw [h] at hi2; simp at hi2
    have hadj_zero : ∀ u < val.H.n, u ∉ T → adjHead.getD u 0 = 0 := by
      intro u hu hnot
      have hnil : heChains u = [] := by
        by_contra hne; exact hnot ((hgd.T_iff u hu).mpr hne)
      rw [hgd.buckets.head_eq u hu, hnil]
    have hT_le : T.length ≤ 2 * (colorChain val.H.m val.c 0 val.j).length := by
      rw [hsplit]; have := hgd.T_len_le; have := hgd.heCnt_eq; omega
    have hdeg_eq : chainDegSum heChains T.toFinset = 2 * (colorChain val.H.m val.c 0 val.j).length := by
      rw [hsplit, hgd.deg_sum, hgd.heCnt_eq]
    have hT_nd : T.Nodup := hgd.T_nodup
    have htBuf_ok : QueueBuf val.H.n T tBuf := hgd.tBuf_ok
    sep_step
    sep_exists eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, tA,
      adjHead, heTo, heEdge, heNext, tBuf, T, heChains

/-! ### Helper 2: Recording `edgeCN1` and `edgeCN2` for color `j` -/

/-- Walk `colorHead[j]` to write `edgeCN1[e] := vCN[u]` and `edgeCN2[e] := vCN[v]` for each old
edge `e = (u, v)` of color `j`. -/
wram_def starFillEdgeCN (eAddr, colorHead, colorNext, vCN, edgeCN1, edgeCN2, j) {
  cur := mem[colorHead + j]
  while (0 < cur) {
    e := cur - 1
    u := mem[eAddr + 2 * e]
    v := mem[eAddr + 2 * e + 1]
    cu := mem[vCN + u]
    cv := mem[vCN + v]
    mem[edgeCN1 + e] := cu
    mem[edgeCN2 + e] := cv
    cur := mem[colorNext + e]
  }
  return 0
}

/-- Named value for `starFillEdgeCN`. -/
structure FillEdgeCNVal where
  H : Multigraph
  c : ℕ → ℕ
  j : ℕ
  colorHead : List ℕ
  colorNext : List ℕ
  vCN : List ℕ
  edgeCN1₀ : List ℕ
  edgeCN2₀ : List ℕ

/-- Specification of `starFillEdgeCN`. -/
def starFillEdgeCNSpec (w : ℕ) : Spec FillEdgeCNVal where
  pre v args := ⨆ (eA : ℕ) (chA : ℕ) (cnA : ℕ) (vCNA : ℕ) (ec1A : ℕ) (ec2A : ℕ),
    ⌜args = [eA, chA, cnA, vCNA, ec1A, ec2A, v.j] ∧
      v.H.IsValid ∧ 1 ≤ v.j ∧ v.j ≤ v.H.m ∧
      LinkedBuckets (v.H.m + 1) v.H.m v.colorHead v.colorNext (colorChain v.H.m v.c 0) ∧
      v.vCN.length = v.H.n ∧ v.edgeCN1₀.length = v.H.m ∧ v.edgeCN2₀.length = v.H.m ∧
      2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list vCNA v.vCN *
    Assn.list ec1A v.edgeCN1₀ *
    Assn.list ec2A v.edgeCN2₀
  post v args _ := ⨆ (eA : ℕ) (chA : ℕ) (cnA : ℕ) (vCNA : ℕ) (ec1A : ℕ) (ec2A : ℕ)
      (ec1 : List ℕ) (ec2 : List ℕ),
    ⌜args = [eA, chA, cnA, vCNA, ec1A, ec2A, v.j] ∧
      ec1.length = v.H.m ∧ ec2.length = v.H.m ∧
      (∀ e ∈ colorChain v.H.m v.c 0 v.j,
        ec1.getD e 0 = v.vCN.getD (edgeFst v.H e) 0 ∧
        ec2.getD e 0 = v.vCN.getD (edgeSnd v.H e) 0) ∧
      (∀ e < v.H.m, e ∉ colorChain v.H.m v.c 0 v.j →
        ec1.getD e 0 = v.edgeCN1₀.getD e 0 ∧ ec2.getD e 0 = v.edgeCN2₀.getD e 0)⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list vCNA v.vCN *
    Assn.list ec1A ec1 *
    Assn.list ec2A ec2

private structure FillEdgeCNSt where
  cur : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
  cu : ℕ
  cv : ℕ
  pref : List ℕ
  rem : List ℕ
  ec1 : List ℕ
  ec2 : List ℕ

private def FillEdgeCNInv (val : FillEdgeCNVal) (st : FillEdgeCNSt) : Prop :=
  colorChain val.H.m val.c 0 val.j = st.pref ++ st.rem ∧
  st.cur = headPtr st.rem ∧
  st.ec1.length = val.H.m ∧ st.ec2.length = val.H.m ∧
  (∀ e ∈ st.pref,
    st.ec1.getD e 0 = val.vCN.getD (edgeFst val.H e) 0 ∧
    st.ec2.getD e 0 = val.vCN.getD (edgeSnd val.H e) 0) ∧
  (∀ e < val.H.m, e ∉ st.pref →
    st.ec1.getD e 0 = val.edgeCN1₀.getD e 0 ∧ st.ec2.getD e 0 = val.edgeCN2₀.getD e 0)

/-- Explicit cost proof for `starFillEdgeCN`: `100 * |E_j| + 30`. -/
theorem starFillEdgeCN_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starFillEdgeCN) :
    Meets w p f ((starFillEdgeCNSpec w).withCost fun v _ =>
      100 * (colorChain v.H.m v.c 0 v.j).length + 30) := by
  sep_enter val with hV hj1 hjm hlb hvcn hec1 hec2 hm2
  have hj_lt : val.j < val.H.m + 1 := by omega
  have hch_len : val.colorHead.length = val.H.m + 1 := hlb.head_len
  have hcn_len : val.colorNext.length = val.H.m := hlb.next_len
  have hec_len : (edgeCells val.H.edges).length = 2 * val.H.m := length_edgeCells_multigraph val.H
  sep_step
  have hcur0 : val.colorHead[val.j]'(by omega) = headPtr (colorChain val.H.m val.c 0 val.j) := by
    rw [← List.getD_eq_getElem _ _ (by omega)]
    have := hlb.head_eq val.j hj_lt
    cases h : colorChain val.H.m val.c 0 val.j <;> simpa [headPtr, h] using this
  rw [hcur0] at hcur
  sep_while (fun st : FillEdgeCNSt =>
      (⟨[eA, chA, cnA, vCNA, ec1A, ec2A, val.j, st.cur, st.e, st.u, st.v, st.cu, st.cv],
        FillEdgeCNInv val st,
        100 * st.rem.length + 10,
        [Assn.list eA (edgeCells val.H.edges), Assn.list chA val.colorHead,
         Assn.list cnA val.colorNext, Assn.list vCNA val.vCN,
         Assn.list ec1A st.ec1, Assn.list ec2A st.ec2]⟩ : SInv))
    (fun st => st.rem.length)
    from ⟨cur, 0, 0, 0, 0, 0, [], colorChain val.H.m val.c 0 val.j, val.edgeCN1₀, val.edgeCN2₀⟩
    with ⟨cur, e, u, v, cu, cv, pref, rem, ec1, ec2⟩
  · dsimp only [FillEdgeCNInv] at hinv
    obtain ⟨hsplit, hcur_eq, hec1l, hec2l, hdone, hold⟩ := hinv
    obtain ⟨eIdx, rem', rfl, hcur_val, heIdx_lt, hsplit', hnext_eq⟩ :=
      hlb.walk_step hj_lt hsplit hcur_eq (Nat.ne_of_gt hcond)
    have hnot_pref : eIdx ∉ pref := by
      have hnd := hlb.nodup val.j hj_lt
      rw [hsplit, List.nodup_append] at hnd
      intro hm; exact hnd.2.2 eIdx hm eIdx (by simp) rfl
    have hult := edgeFst_lt hV heIdx_lt
    have hvlt := edgeSnd_lt hV heIdx_lt
    sep_step
    have he_eq : cur - 1 = eIdx := by omega
    sep_step
    have hu_get : (edgeCells val.H.edges)[2 * (cur - 1)]'(by omega) = edgeFst val.H eIdx := by
      simp only [he_eq]; exact edgeCells_getElem_even heIdx_lt
    rw [hu_get] at hu_1
    subst hu_1
    sep_step
    have hv_get : (edgeCells val.H.edges)[2 * (cur - 1) + 1]'(by omega) = edgeSnd val.H eIdx := by
      simp only [he_eq]; exact edgeCells_getElem_odd heIdx_lt
    rw [hv_get] at hv_1
    subst hv_1
    sep_step
    have hcu_get : val.vCN[edgeFst val.H eIdx]'(by omega) = val.vCN.getD (edgeFst val.H eIdx) 0 :=
      (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hcu_get] at hcu_1
    subst hcu_1
    sep_step
    have hcv_get : val.vCN[edgeSnd val.H eIdx]'(by omega) = val.vCN.getD (edgeSnd val.H eIdx) 0 :=
      (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hcv_get] at hcv_1
    subst hcv_1
    sep_step
    sep_step
    sep_step
    have hnxt_get : val.colorNext[cur - 1]'(by omega) = headPtr rem' := by
      simp only [he_eq]; rw [← List.getD_eq_getElem _ _ (by omega)]; exact hnext_eq
    rw [hnxt_get]
    have hset1 : ec1.set (cur - 1) (val.vCN.getD (edgeFst val.H eIdx) 0) =
        ec1.set eIdx (val.vCN.getD (edgeFst val.H eIdx) 0) := by simp [he_eq]
    have hset2 : ec2.set (cur - 1) (val.vCN.getD (edgeSnd val.H eIdx) 0) =
        ec2.set eIdx (val.vCN.getD (edgeSnd val.H eIdx) 0) := by simp [he_eq]
    rw [hset1, hset2]
    have hinv' : FillEdgeCNInv val ⟨headPtr rem', cur - 1, edgeFst val.H eIdx, edgeSnd val.H eIdx,
        val.vCN.getD (edgeFst val.H eIdx) 0, val.vCN.getD (edgeSnd val.H eIdx) 0,
        pref ++ [eIdx], rem',
        ec1.set eIdx (val.vCN.getD (edgeFst val.H eIdx) 0),
        ec2.set eIdx (val.vCN.getD (edgeSnd val.H eIdx) 0)⟩ := by
      refine ⟨hsplit', rfl, by simp [hec1l], by simp [hec2l], ?_, ?_⟩
      · intro e' he'
        rcases List.mem_append.mp he' with he' | he'
        · have hne : eIdx ≠ e' := fun h => hnot_pref (h ▸ he')
          have he'lt : e' < val.H.m := hlb.chain_lt val.j hj_lt e' (by rw [hsplit]; exact List.mem_append_left _ he')
          rw [list_getD_set_ne ec1 (by omega) hne, list_getD_set_ne ec2 (by omega) hne]
          exact hdone e' he'
        · simp only [List.mem_singleton] at he'; subst he'
          rw [list_getD_set_self ec1 (by omega), list_getD_set_self ec2 (by omega)]
          exact ⟨rfl, rfl⟩
      · intro e' he' hnot'
        have hne : eIdx ≠ e' := fun h => hnot' (List.mem_append_right _ (by simp [h]))
        have hnotp : e' ∉ pref := fun h => hnot' (List.mem_append_left _ h)
        rw [list_getD_set_ne ec1 (by omega) hne, list_getD_set_ne ec2 (by omega) hne]
        exact hold e' he' hnotp
    sep_exists (⟨headPtr rem', cur - 1, edgeFst val.H eIdx, edgeSnd val.H eIdx,
        val.vCN.getD (edgeFst val.H eIdx) 0, val.vCN.getD (edgeSnd val.H eIdx) 0,
        pref ++ [eIdx], rem',
        ec1.set eIdx (val.vCN.getD (edgeFst val.H eIdx) 0),
        ec2.set eIdx (val.vCN.getD (edgeSnd val.H eIdx) 0)⟩ : FillEdgeCNSt)
  · dsimp only [FillEdgeCNInv] at hinv
    obtain ⟨hsplit, hcur_eq, hec1l, hec2l, hdone, hold⟩ := hinv
    have hrem : rem = [] := LinkedBuckets.walk_done hcur_eq (by omega)
    subst hrem
    simp only [List.append_nil] at hsplit
    rw [← hsplit] at hdone hold
    sep_run

/-! ### Helper 3: Clearing touched entries in size-`n` arrays -/

/-- Clear `adjHead`, `vis`, `vDepth`, `vCN` at the `tLen` vertices in `touched`. -/
wram_def starClearColor (adjHead, vis, vDepth, vCN, touched, tLen) {
  i := 0
  while (i < tLen) {
    x := mem[touched + i]
    mem[adjHead + x] := 0
    mem[vis + x] := 0
    mem[vDepth + x] := 0
    mem[vCN + x] := 0
    i := i + 1
  }
  return 0
}

/-- Named value for `starClearColor`. -/
structure ClearColorVal where
  n : ℕ
  T : List ℕ
  tBuf : List ℕ
  adjHead : List ℕ
  vis : List ℕ
  vDepth : List ℕ
  vCN : List ℕ

/-- Specification of `starClearColor`: if all four size-`n` arrays are already `0` outside `T`,
clearing the entries of `T` restores all four arrays to `List.replicate n 0`. -/
def starClearColorSpec (w : ℕ) : Spec ClearColorVal where
  pre v args := ⨆ (adjA : ℕ) (visA : ℕ) (vdA : ℕ) (vcnA : ℕ) (tA : ℕ),
    ⌜args = [adjA, visA, vdA, vcnA, tA, v.T.length] ∧
      QueueBuf v.n v.T v.tBuf ∧
      (∀ u ∈ v.T, u < v.n) ∧
      v.adjHead.length = v.n ∧ v.vis.length = v.n ∧
      v.vDepth.length = v.n ∧ v.vCN.length = v.n ∧
      (∀ u < v.n, u ∉ v.T →
        v.adjHead.getD u 0 = 0 ∧ v.vis.getD u 0 = 0 ∧
        v.vDepth.getD u 0 = 0 ∧ v.vCN.getD u 0 = 0) ∧
      v.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list adjA v.adjHead *
    Assn.list visA v.vis *
    Assn.list vdA v.vDepth *
    Assn.list vcnA v.vCN *
    Assn.list tA v.tBuf
  post v args _ := ⨆ (adjA : ℕ) (visA : ℕ) (vdA : ℕ) (vcnA : ℕ) (tA : ℕ),
    ⌜args = [adjA, visA, vdA, vcnA, tA, v.T.length]⌝ *
    Assn.list adjA (List.replicate v.n 0) *
    Assn.list visA (List.replicate v.n 0) *
    Assn.list vdA (List.replicate v.n 0) *
    Assn.list vcnA (List.replicate v.n 0) *
    Assn.list tA v.tBuf

private theorem list_eq_replicate_zero {l : List ℕ} {n : ℕ} (hlen : l.length = n)
    (hz : ∀ u < n, l.getD u 0 = 0) : l = List.replicate n 0 := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  simp only [List.getElem_replicate]
  rw [← List.getD_eq_getElem _ _ hi]
  exact hz i (hlen ▸ hi)

private structure ClearSt where
  i : ℕ
  x : ℕ
  adj : List ℕ
  vis : List ℕ
  vd : List ℕ
  vcn : List ℕ

private def ClearInv (v : ClearColorVal) (st : ClearSt) : Prop :=
  st.i ≤ v.T.length ∧
  st.adj.length = v.n ∧ st.vis.length = v.n ∧ st.vd.length = v.n ∧ st.vcn.length = v.n ∧
  ∀ u < v.n, u ∉ v.T.drop st.i →
    st.adj.getD u 0 = 0 ∧ st.vis.getD u 0 = 0 ∧ st.vd.getD u 0 = 0 ∧ st.vcn.getD u 0 = 0

/-- Explicit cost proof for `starClearColor`: `60 * |T| + 30`. -/
theorem starClearColor_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starClearColor) :
    Meets w p f ((starClearColorSpec w).withCost fun v _ => 60 * v.T.length + 30) := by
  sep_enter v with hqb hTlt hadj hvis hvd hvcn hzero hn h1w
  have htlen := hqb.1
  have hTlen_le := hqb.2.1
  sep_step
  sep_while (fun st : ClearSt =>
      (⟨[adjA, visA, vdA, vcnA, tA, v.T.length, st.i, st.x],
        ClearInv v st,
        55 * (v.T.length - st.i) + 12,
        [Assn.list adjA st.adj, Assn.list visA st.vis, Assn.list vdA st.vd,
         Assn.list vcnA st.vcn, Assn.list tA v.tBuf]⟩ : SInv))
    (fun st => v.T.length - st.i)
    from ⟨0, 0, v.adjHead, v.vis, v.vDepth, v.vCN⟩
    with ⟨i, x, adj, vis, vd, vcn⟩
  · dsimp only [ClearInv] at hinv
    obtain ⟨hile, hal, hvl, hvdl, hvcnl, hclr⟩ := hinv
    have ht_get : v.tBuf[i]'(by omega) = v.T.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ (by omega)]; exact hqb.2.2 i hcond
    have hx_lt : v.T.getD i 0 < v.n :=
      hTlt _ (by rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond)
    sep_step
    rw [ht_get] at hx_1
    subst hx_1
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    have hinv' : ClearInv v ⟨i + 1, v.T.getD i 0,
        adj.set (v.T.getD i 0) 0, vis.set (v.T.getD i 0) 0,
        vd.set (v.T.getD i 0) 0, vcn.set (v.T.getD i 0) 0⟩ := by
      dsimp only [ClearInv]
      refine ⟨by omega, by simp [hal], by simp [hvl], by simp [hvdl], by simp [hvcnl], ?_⟩
      intro u hu hnot
      by_cases hux : v.T.getD i 0 = u
      · subst hux
        exact ⟨list_getD_set_self adj (by omega), list_getD_set_self vis (by omega),
          list_getD_set_self vd (by omega), list_getD_set_self vcn (by omega)⟩
      · have hnot_i : u ∉ v.T.drop i := by
          have hdrop : v.T.drop i = v.T.getD i 0 :: v.T.drop (i + 1) := by
            rw [List.getD_eq_getElem _ _ hcond, List.cons_getElem_drop_succ]
          rw [hdrop, List.mem_cons]; push Not; exact ⟨Ne.symm hux, hnot⟩
        rw [list_getD_set_ne adj (by omega) hux, list_getD_set_ne vis (by omega) hux,
          list_getD_set_ne vd (by omega) hux, list_getD_set_ne vcn (by omega) hux]
        exact hclr u hu hnot_i
    sep_exists (⟨i + 1, v.T.getD i 0, adj.set (v.T.getD i 0) 0, vis.set (v.T.getD i 0) 0,
        vd.set (v.T.getD i 0) 0, vcn.set (v.T.getD i 0) 0⟩ : ClearSt)
  · dsimp only [ClearInv] at hinv
    obtain ⟨hile, hal, hvl, hvdl, hvcnl, hclr⟩ := hinv
    have hi_eq : i = v.T.length := by omega
    subst hi_eq
    have hdrop_nil : v.T.drop v.T.length = [] := List.drop_eq_nil_of_le le_rfl
    have hz_all : ∀ u < v.n,
        adj.getD u 0 = 0 ∧ vis.getD u 0 = 0 ∧ vd.getD u 0 = 0 ∧ vcn.getD u 0 = 0 :=
      fun u hu => hclr u hu (by simp [hdrop_nil])
    have ha0 := list_eq_replicate_zero hal fun u hu => (hz_all u hu).1
    have hv0 := list_eq_replicate_zero hvl fun u hu => (hz_all u hu).2.1
    have hd0 := list_eq_replicate_zero hvdl fun u hu => (hz_all u hu).2.2.1
    have hc0 := list_eq_replicate_zero hvcnl fun u hu => (hz_all u hu).2.2.2
    rw [ha0, hv0, hd0, hc0]
    sep_run
  · exact ⟨Nat.zero_le _, hadj, hvis, hvd, hvcn, by simpa using hzero⟩

end Arboricity.Star
