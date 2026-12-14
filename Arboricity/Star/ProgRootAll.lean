module

public import Arboricity.Star.ProgRootColor
public import WordRAM.Syntax

/-!
# Star insertion, Step 2b (outer loop): Rooting all old colors (`starRootAll`)

This file implements `starRootAll` (Section 3.5): iterating over old
colors `j = 1, …, k` (`1 ≤ k < m`), invoking `starProcessColor` whenever `colorHead[j] > 0`, and
returning `numCN = cnList.length` with:

* `IsActiveColors H r c cnList`,
* `origTail[e] = origTail H r c e` for every old edge `e`,
* `edgeCN1[e] = cnList.idxOf (edgeFst H e, c e)` and `edgeCN2[e] = cnList.idxOf (edgeSnd H e, c e)`
  for every old edge `e`,
* `cnVert[i] = cnList[i].1` and `cnCost[i] = colorCost H r c cnList[i].2 cnList[i].1` for every
  `i < cnList.length`,
* all four size-`n` working arrays (`adjHead`, `vis`, `vDepth`, `vCN`) restored to all zeros,

in `O(m + 1)` total steps (since `k < m` and `∑_{j=1}^k |E_j| ≤ m`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Sum of color-chain lengths over a range of colors -/

/-- Total number of old edges in colors `j0 + 1, …, k`. -/
def remColorEdges (m : ℕ) (c : ℕ → ℕ) (k j0 : ℕ) : ℕ :=
  (Finset.Ico (j0 + 1) (k + 1)).sum fun j => (colorChain m c 0 j).length

/-- Total number of old edges in colors `1, …, j0`. -/
def doneColorEdges (m : ℕ) (c : ℕ → ℕ) (j0 : ℕ) : ℕ :=
  (Finset.Ico 1 (j0 + 1)).sum fun j => (colorChain m c 0 j).length

private theorem remColorEdges_succ {m : ℕ} {c : ℕ → ℕ} {k j0 : ℕ} (hj : j0 < k) :
    remColorEdges m c k j0 = (colorChain m c 0 (j0 + 1)).length + remColorEdges m c k (j0 + 1) := by
  unfold remColorEdges
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j0 + 1 < k + 1)]

private theorem doneColorEdges_succ {m : ℕ} {c : ℕ → ℕ} (j0 : ℕ) :
    doneColorEdges m c (j0 + 1) = doneColorEdges m c j0 + (colorChain m c 0 (j0 + 1)).length := by
  unfold doneColorEdges
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j0 + 1)]

private theorem done_add_rem_eq {m : ℕ} {c : ℕ → ℕ} {k j0 : ℕ} (hj : j0 ≤ k) :
    doneColorEdges m c j0 + remColorEdges m c k j0 = remColorEdges m c k 0 := by
  unfold doneColorEdges remColorEdges
  exact Finset.sum_Ico_consecutive (fun j => (colorChain m c 0 j).length) (by omega) (by omega)

private theorem remColorEdges_zero_le {m k : ℕ} {c : ℕ → ℕ} {colorHead colorNext : List ℕ}
    (hkm : k < m)
    (hlb : LinkedBuckets (m + 1) m colorHead colorNext (colorChain m c 0)) :
    remColorEdges m c k 0 ≤ m := by
  unfold remColorEdges
  have hsub : Finset.Ico 1 (k + 1) ⊆ Finset.range (m + 1) := fun j hj => by
    rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
  calc (Finset.Ico 1 (k + 1)).sum (fun j => (colorChain m c 0 j).length)
      ≤ (Finset.range (m + 1)).sum (fun j => (colorChain m c 0 j).length) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ m := hlb.sum_lengths_le

private theorem colorChain_empty_of_head_zero {m : ℕ} {c : ℕ → ℕ} {colorHead colorNext : List ℕ}
    (hlb : LinkedBuckets (m + 1) m colorHead colorNext (colorChain m c 0))
    {j : ℕ} (hj : j < m + 1) (hz : colorHead.getD j 0 = 0) :
    colorChain m c 0 j = [] := by
  have heq := hlb.head_eq j hj
  rw [hz] at heq
  cases h : colorChain m c 0 j with
  | nil => rfl
  | cons e _ => rw [h] at heq; simp at heq

private theorem colorChain_nonempty_of_head_pos {m : ℕ} {c : ℕ → ℕ} {colorHead colorNext : List ℕ}
    (hlb : LinkedBuckets (m + 1) m colorHead colorNext (colorChain m c 0))
    {j : ℕ} (hj : j < m + 1) (hpos : 0 < colorHead.getD j 0) :
    1 ≤ (colorChain m c 0 j).length := by
  have heq := hlb.head_eq j hj
  cases h : colorChain m c 0 j with
  | nil => rw [h] at heq; dsimp only [headPtr] at heq; omega
  | cons _ _ => simp

/-! ### `starRootAll` procedure and specification -/

/-- Loop over old colors `j = 1, …, k`, invoking `procColorP` on every non-empty color bucket. -/
wram_def starRootAll (procColorP : ℕ)
    (eAddr, colorHead, colorNext, adjHead, heTo, heEdge, heNext, vis, vDepth, vCN,
     queue, touched, origTail, edgeCN1, edgeCN2, cnVert, cnCost, m, k) {
  numCN := 0
  j0 := 0
  while (j0 < k) {
    j := j0 + 1
    hd := mem[colorHead + j]
    if (0 < hd) {
      numCN := procColorP(eAddr, colorHead, colorNext, adjHead, heTo, heEdge, heNext,
        vis, vDepth, vCN, queue, touched, origTail, edgeCN1, edgeCN2, cnVert, cnCost, m, j, numCN)
      j0 := j0 + 1
      skip
    } else {
      j0 := j0 + 1
      skip
    }
  }
  return numCN
}

/-- Named value for `starRootAll`. -/
structure RootAllVal where
  H : Multigraph
  r : ℕ
  k : ℕ
  c : ℕ → ℕ
  colorHead : List ℕ
  colorNext : List ℕ
  heTo₀ : List ℕ
  heEdge₀ : List ℕ
  heNext₀ : List ℕ
  qBuf₀ : List ℕ
  tBuf₀ : List ℕ
  origTail₀ : List ℕ
  edgeCN1₀ : List ℕ
  edgeCN2₀ : List ℕ
  cnVert₀ : List ℕ
  cnCost₀ : List ℕ

/-- Specification of `starRootAll`. -/
def starRootAllSpec (w : ℕ) : Spec RootAllVal where
  pre v args := ⨆ (eA : ℕ) (chA : ℕ) (cnA : ℕ) (adjA : ℕ)
      (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (visA : ℕ) (vdA : ℕ) (vcnA : ℕ)
      (qA : ℕ) (tA : ℕ) (origA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (cnvA : ℕ) (cncA : ℕ),
    ⌜args = [eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, visA, vdA, vcnA,
        qA, tA, origA, ec1A, ec2A, cnvA, cncA, v.H.m, v.k] ∧
      v.H.IsValid ∧ v.H.IsColoringOff v.k v.c {v.r} ∧
      1 ≤ v.k ∧ v.k < v.H.m ∧
      LinkedBuckets (v.H.m + 1) v.H.m v.colorHead v.colorNext (colorChain v.H.m v.c 0) ∧
      v.heTo₀.length = 2 * v.H.m ∧ v.heEdge₀.length = 2 * v.H.m ∧ v.heNext₀.length = 2 * v.H.m ∧
      v.qBuf₀.length = v.H.n ∧ v.tBuf₀.length = v.H.n ∧
      v.origTail₀.length = v.H.m ∧ v.edgeCN1₀.length = v.H.m ∧ v.edgeCN2₀.length = v.H.m ∧
      v.cnVert₀.length = 2 * v.H.m ∧ v.cnCost₀.length = 2 * v.H.m ∧
      v.H.n < 2 ^ w ∧ 2 * v.H.m + 2 < 2 ^ w⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list adjA (List.replicate v.H.n 0) *
    Assn.list heToA v.heTo₀ *
    Assn.list heEdgeA v.heEdge₀ *
    Assn.list heNextA v.heNext₀ *
    Assn.list visA (List.replicate v.H.n 0) *
    Assn.list vdA (List.replicate v.H.n 0) *
    Assn.list vcnA (List.replicate v.H.n 0) *
    Assn.list qA v.qBuf₀ *
    Assn.list tA v.tBuf₀ *
    Assn.list origA v.origTail₀ *
    Assn.list ec1A v.edgeCN1₀ *
    Assn.list ec2A v.edgeCN2₀ *
    Assn.list cnvA v.cnVert₀ *
    Assn.list cncA v.cnCost₀
  post v args ret := ⨆ (cnList : List (ℕ × ℕ)) (eA : ℕ) (chA : ℕ) (cnA : ℕ) (adjA : ℕ)
      (heToA : ℕ) (heEdgeA : ℕ) (heNextA : ℕ) (visA : ℕ) (vdA : ℕ) (vcnA : ℕ)
      (qA : ℕ) (tA : ℕ) (origA : ℕ) (ec1A : ℕ) (ec2A : ℕ) (cnvA : ℕ) (cncA : ℕ)
      (heTo : List ℕ) (heEdge : List ℕ) (heNext : List ℕ) (qBuf : List ℕ) (tBuf : List ℕ)
      (otBuf : List ℕ) (ec1 : List ℕ) (ec2 : List ℕ) (cnVert : List ℕ) (cnCost : List ℕ),
    ⌜args = [eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, visA, vdA, vcnA,
        qA, tA, origA, ec1A, ec2A, cnvA, cncA, v.H.m, v.k] ∧
      ret = cnList.length ∧
      IsActiveColors v.H v.r v.c cnList ∧
      heTo.length = 2 * v.H.m ∧ heEdge.length = 2 * v.H.m ∧ heNext.length = 2 * v.H.m ∧
      qBuf.length = v.H.n ∧ tBuf.length = v.H.n ∧
      otBuf.length = v.H.m ∧ ec1.length = v.H.m ∧ ec2.length = v.H.m ∧
      cnVert.length = 2 * v.H.m ∧ cnCost.length = 2 * v.H.m ∧
      (∀ e < v.H.m, ¬ v.H.IsMeeting {v.r} e →
        otBuf.getD e 0 = origTail v.H v.r v.c e) ∧
      (∀ e < v.H.m, v.c e ≠ 0 →
        ec1.getD e 0 = cnList.idxOf (edgeFst v.H e, v.c e) ∧
        ec2.getD e 0 = cnList.idxOf (edgeSnd v.H e, v.c e)) ∧
      (∀ i (hi : i < cnList.length),
        cnVert.getD i 0 = (cnList[i]'hi).1 ∧
        cnCost.getD i 0 = colorCost v.H v.r v.c (cnList[i]'hi).2 (cnList[i]'hi).1)⌝ *
    Assn.list eA (edgeCells v.H.edges) *
    Assn.list chA v.colorHead *
    Assn.list cnA v.colorNext *
    Assn.list adjA (List.replicate v.H.n 0) *
    Assn.list heToA heTo *
    Assn.list heEdgeA heEdge *
    Assn.list heNextA heNext *
    Assn.list visA (List.replicate v.H.n 0) *
    Assn.list vdA (List.replicate v.H.n 0) *
    Assn.list vcnA (List.replicate v.H.n 0) *
    Assn.list qA qBuf *
    Assn.list tA tBuf *
    Assn.list origA otBuf *
    Assn.list ec1A ec1 *
    Assn.list ec2A ec2 *
    Assn.list cnvA cnVert *
    Assn.list cncA cnCost

private structure RootAllSt where
  j0 : ℕ
  j : ℕ
  hd : ℕ
  heTo : List ℕ
  heEdge : List ℕ
  heNext : List ℕ
  qBuf : List ℕ
  tBuf : List ℕ
  otBuf : List ℕ
  ec1 : List ℕ
  ec2 : List ℕ
  cnVert : List ℕ
  cnCost : List ℕ
  cnList : List (ℕ × ℕ)

/-- Loop invariant for `starRootAll` after processing colors `1, …, j0`. -/
private structure RootAllGood (v : RootAllVal) (st : RootAllSt) : Prop where
  j0_le : st.j0 ≤ v.k
  cn_nodup : st.cnList.Nodup
  cn_len_le : st.cnList.length ≤ 2 * doneColorEdges v.H.m v.c st.j0
  cn_iff : ∀ u col, (u, col) ∈ st.cnList ↔ 1 ≤ col ∧ col ≤ st.j0 ∧ HasOldColorAt v.H v.r v.c u col
  heTo_len : st.heTo.length = 2 * v.H.m
  heEdge_len : st.heEdge.length = 2 * v.H.m
  heNext_len : st.heNext.length = 2 * v.H.m
  q_len : st.qBuf.length = v.H.n
  t_len : st.tBuf.length = v.H.n
  ot_len : st.otBuf.length = v.H.m
  ec1_len : st.ec1.length = v.H.m
  ec2_len : st.ec2.length = v.H.m
  cnv_len : st.cnVert.length = 2 * v.H.m
  cnc_len : st.cnCost.length = 2 * v.H.m
  done_edges : ∀ e < v.H.m, ¬ v.H.IsMeeting {v.r} e → 1 ≤ v.c e → v.c e ≤ st.j0 →
    st.otBuf.getD e 0 = origTail v.H v.r v.c e ∧
    st.ec1.getD e 0 = st.cnList.idxOf (edgeFst v.H e, v.c e) ∧
    st.ec2.getD e 0 = st.cnList.idxOf (edgeSnd v.H e, v.c e)
  cn_arrays : ∀ i (hi : i < st.cnList.length),
    st.cnVert.getD i 0 = (st.cnList[i]'hi).1 ∧
    st.cnCost.getD i 0 = colorCost v.H v.r v.c (st.cnList[i]'hi).2 (st.cnList[i]'hi).1

private theorem idxOf_map_pair {D : List ℕ} {j u : ℕ} (hu : u ∈ D) :
    (D.map (·, j)).idxOf (u, j) = D.idxOf u := by
  induction D with
  | nil => simp at hu
  | cons a as ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hua : a = u
    · subst hua; simp
    · have hne : (a, j) ≠ (u, j) := fun h => hua (Prod.mk.inj h).1
      have hbeq1 : ((a, j) == (u, j)) = false := beq_false_of_ne hne
      have hbeq2 : (a == u) = false := beq_false_of_ne hua
      rw [hbeq1, hbeq2]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hu' : u ∈ as := by
        simp only [List.mem_cons] at hu; exact hu.resolve_left (Ne.symm hua)
      rw [ih hu']

private theorem rootAllGood_step {v : RootAllVal} {st : RootAllSt}
    (hgd : RootAllGood v st) (hj : st.j0 < v.k)
    {heTo' heEdge' heNext' qBuf' tBuf' otBuf' ec1' ec2' cnVert' cnCost' D : List ℕ}
    (hDnd : D.Nodup) (hDle : D.length ≤ 2 * (colorChain v.H.m v.c 0 (st.j0 + 1)).length)
    (hDiff : ∀ u, u ∈ D ↔ HasOldColorAt v.H v.r v.c u (st.j0 + 1))
    (hto : heTo'.length = 2 * v.H.m) (hedge : heEdge'.length = 2 * v.H.m)
    (hnxt : heNext'.length = 2 * v.H.m) (hq : qBuf'.length = v.H.n) (ht : tBuf'.length = v.H.n)
    (hot : otBuf'.length = v.H.m) (hec1 : ec1'.length = v.H.m) (hec2 : ec2'.length = v.H.m)
    (hcnv : cnVert'.length = 2 * v.H.m) (hcnc : cnCost'.length = 2 * v.H.m)
    (hcn_new : ∀ i (hi : i < D.length),
      cnVert'.getD (st.cnList.length + i) 0 = D[i]'hi ∧
      cnCost'.getD (st.cnList.length + i) 0 = colorCost v.H v.r v.c (st.j0 + 1) (D[i]'hi))
    (hcn_old : ∀ i < st.cnList.length,
      cnVert'.getD i 0 = st.cnVert.getD i 0 ∧ cnCost'.getD i 0 = st.cnCost.getD i 0)
    (hF : ∀ e ∈ oldColorEdges v.H v.r v.c (st.j0 + 1),
      otBuf'.getD e 0 = origTail v.H v.r v.c e ∧
      ec1'.getD e 0 = st.cnList.length + D.idxOf (edgeFst v.H e) ∧
      ec2'.getD e 0 = st.cnList.length + D.idxOf (edgeSnd v.H e))
    (hnotF : ∀ e < v.H.m, e ∉ oldColorEdges v.H v.r v.c (st.j0 + 1) →
      otBuf'.getD e 0 = st.otBuf.getD e 0 ∧
      ec1'.getD e 0 = st.ec1.getD e 0 ∧
      ec2'.getD e 0 = st.ec2.getD e 0)
    (hd : ℕ) :
    RootAllGood v
      ⟨st.j0 + 1, st.j0 + 1, hd, heTo', heEdge', heNext', qBuf', tBuf', otBuf', ec1', ec2', cnVert', cnCost',
        st.cnList ++ D.map (·, st.j0 + 1)⟩ := by
  have hmap_nd : (D.map (·, st.j0 + 1)).Nodup :=
    hDnd.map fun _ _ h => (Prod.mk.inj h).1
  have hdisj : ∀ p ∈ st.cnList, p ∉ D.map (·, st.j0 + 1) := by
    intro ⟨u, col⟩ hp hm
    have hle := ((hgd.cn_iff u col).mp hp).2.1
    rw [List.mem_map] at hm
    obtain ⟨_, _, heq⟩ := hm
    have := (Prod.mk.inj heq).2
    omega
  refine {
    j0_le := by dsimp only; omega
    cn_nodup := List.nodup_append.mpr ⟨hgd.cn_nodup, hmap_nd, fun a ha b hb h => hdisj a ha (h ▸ hb)⟩
    cn_len_le := by
      dsimp only
      rw [List.length_append, List.length_map, doneColorEdges_succ]
      have := hgd.cn_len_le; omega
    cn_iff := fun u col => by
      dsimp only
      rw [List.mem_append, hgd.cn_iff, List.mem_map]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨x, hx, heq⟩)
        · exact ⟨h1, by omega, h3⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨by omega, le_rfl, (hDiff x).mp hx⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
        · exact Or.inl ⟨h1, by omega, h3⟩
        · exact Or.inr ⟨u, (hDiff u).mpr h3, rfl⟩
    heTo_len := hto
    heEdge_len := hedge
    heNext_len := hnxt
    q_len := hq
    t_len := ht
    ot_len := hot
    ec1_len := hec1
    ec2_len := hec2
    cnv_len := hcnv
    cnc_len := hcnc
    done_edges := fun e he hnm hc1 hcle => by
      dsimp only at hcle ⊢
      rcases Nat.lt_or_eq_of_le hcle with hlt | heq
      · have hnot : e ∉ oldColorEdges v.H v.r v.c (st.j0 + 1) := fun h => by
          have := h.2; omega
        have hold := hnotF e he hnot
        have hprev := hgd.done_edges e he hnm hc1 (by omega)
        have hmem1 : (edgeFst v.H e, v.c e) ∈ st.cnList :=
          (hgd.cn_iff _ _).mpr ⟨hc1, by omega,
            ⟨e, he, hnm, rfl, (isMeeting_singleton_iff_of_lt he).mpr (Or.inl rfl)⟩⟩
        have hmem2 : (edgeSnd v.H e, v.c e) ∈ st.cnList :=
          (hgd.cn_iff _ _).mpr ⟨hc1, by omega,
            ⟨e, he, hnm, rfl, (isMeeting_singleton_iff_of_lt he).mpr (Or.inr rfl)⟩⟩
        rw [hold.1, hold.2.1, hold.2.2, List.idxOf_append_of_mem hmem1,
          List.idxOf_append_of_mem hmem2]
        exact hprev
      · have hmemF : e ∈ oldColorEdges v.H v.r v.c (st.j0 + 1) := ⟨⟨he, hnm⟩, heq⟩
        have hcur := hF e hmemF
        have hnot1 : (edgeFst v.H e, st.j0 + 1) ∉ st.cnList := fun h => by
          have := ((hgd.cn_iff _ _).mp h).2.1; omega
        have hnot2 : (edgeSnd v.H e, st.j0 + 1) ∉ st.cnList := fun h => by
          have := ((hgd.cn_iff _ _).mp h).2.1; omega
        have huD : edgeFst v.H e ∈ D := (hDiff _).mpr
          ⟨e, he, hnm, heq, (isMeeting_singleton_iff_of_lt he).mpr (Or.inl rfl)⟩
        have hvD : edgeSnd v.H e ∈ D := (hDiff _).mpr
          ⟨e, he, hnm, heq, (isMeeting_singleton_iff_of_lt he).mpr (Or.inr rfl)⟩
        rw [heq, List.idxOf_append_of_notMem hnot1, List.idxOf_append_of_notMem hnot2,
          idxOf_map_pair huD, idxOf_map_pair hvD]
        exact hcur
    cn_arrays := fun i hi => by
      simp only [List.length_append, List.length_map] at hi
      by_cases hilt : i < st.cnList.length
      · rw [List.getElem_append_left hilt]
        have h1 := hcn_old i hilt
        have h2 := hgd.cn_arrays i hilt
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · have hge : st.cnList.length ≤ i := Nat.le_of_not_lt hilt
        have hk : i - st.cnList.length < D.length := by omega
        rw [List.getElem_append_right hge, List.getElem_map]
        have h := hcn_new (i - st.cnList.length) hk
        have heq : st.cnList.length + (i - st.cnList.length) = i := by omega
        rw [heq] at h
        exact h
  }

/-- Explicit cost proof for `starRootAll`: `2500 * m + 40`. -/
theorem starRootAll_meets {w : ℕ} {p : Program} {f procColorP : ℕ}
    (hp : p.procs[f]? = some (starRootAll procColorP))
    (hproc : Meets w p procColorP ((starProcessColorSpec w).withCost fun v _ => processColorCost v)) :
    Meets w p f ((starRootAllSpec w).withCost fun v _ => 2500 * v.H.m + 40) := by
  sep_enter v with hV hcol hk1 hkm hlb hto0 hedge0 hnxt0 hq0 ht0 hot0 hec10 hec20 hcnv0 hcnc0 hn hm2
  have hch_len : v.colorHead.length = v.H.m + 1 := hlb.head_len
  have hrem0_le : remColorEdges v.H.m v.c v.k 0 ≤ v.H.m := remColorEdges_zero_le hkm hlb
  sep_step
  sep_step
  have hgd0 : RootAllGood v ⟨0, 0, 0, v.heTo₀, v.heEdge₀, v.heNext₀, v.qBuf₀, v.tBuf₀,
      v.origTail₀, v.edgeCN1₀, v.edgeCN2₀, v.cnVert₀, v.cnCost₀, []⟩ := {
    j0_le := Nat.zero_le _
    cn_nodup := List.nodup_nil
    cn_len_le := by simp
    cn_iff := fun _ col => by dsimp only; simp only [List.not_mem_nil, false_iff, not_and]; omega
    heTo_len := hto0
    heEdge_len := hedge0
    heNext_len := hnxt0
    q_len := hq0
    t_len := ht0
    ot_len := hot0
    ec1_len := hec10
    ec2_len := hec20
    cnv_len := hcnv0
    cnc_len := hcnc0
    done_edges := fun _ _ _ hc1 hc0 => by dsimp only at hc0; omega
    cn_arrays := fun _ hi => by simp at hi
  }
  sep_while (fun st : RootAllSt =>
      (⟨[eA, chA, cnA, adjA, heToA, heEdgeA, heNextA, visA, vdA, vcnA,
          qA, tA, origA, ec1A, ec2A, cnvA, cncA, v.H.m, v.k, st.cnList.length,
          st.j0, st.j, st.hd],
        RootAllGood v st,
        2400 * remColorEdges v.H.m v.c v.k st.j0 + 60 * (v.k - st.j0) + 15,
        [Assn.list eA (edgeCells v.H.edges), Assn.list chA v.colorHead,
         Assn.list cnA v.colorNext, Assn.list adjA (List.replicate v.H.n 0),
         Assn.list heToA st.heTo, Assn.list heEdgeA st.heEdge, Assn.list heNextA st.heNext,
         Assn.list visA (List.replicate v.H.n 0), Assn.list vdA (List.replicate v.H.n 0),
         Assn.list vcnA (List.replicate v.H.n 0), Assn.list qA st.qBuf, Assn.list tA st.tBuf,
         Assn.list origA st.otBuf, Assn.list ec1A st.ec1, Assn.list ec2A st.ec2,
         Assn.list cnvA st.cnVert, Assn.list cncA st.cnCost]⟩ : SInv))
    (fun st => v.k - st.j0)
    from ⟨0, 0, 0, v.heTo₀, v.heEdge₀, v.heNext₀, v.qBuf₀, v.tBuf₀, v.origTail₀, v.edgeCN1₀,
      v.edgeCN2₀, v.cnVert₀, v.cnCost₀, []⟩
    with st
  · have hgd := hinv
    have hrem_step := remColorEdges_succ (m := v.H.m) (c := v.c) hcond
    have hdone_rem := done_add_rem_eq (m := v.H.m) (c := v.c) (le_of_lt hcond)
    have hj_lt : st.j0 + 1 < v.H.m + 1 := by omega
    sep_step
    subst hj
    sep_step
    have hhd_get : v.colorHead[st.j0 + 1]'(by omega) = v.colorHead.getD (st.j0 + 1) 0 :=
      (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hhd_get] at hhd
    subst hhd
    sep_step
    · -- Non-empty color st.j0 + 1
      have hpos : 1 ≤ (colorChain v.H.m v.c 0 (st.j0 + 1)).length :=
        colorChain_nonempty_of_head_pos hlb hj_lt hcond_1
      have hcn_bd : st.cnList.length + 2 * (colorChain v.H.m v.c 0 (st.j0 + 1)).length ≤ 2 * v.H.m := by
        have := hgd.cn_len_le; omega
      have h1j : 1 ≤ st.j0 + 1 := by omega
      have hjk : st.j0 + 1 ≤ v.k := by omega
      have hto_s := hgd.heTo_len
      have hedge_s := hgd.heEdge_len
      have hnxt_s := hgd.heNext_len
      have hq_s := hgd.q_len
      have ht_s := hgd.t_len
      have hot_s := hgd.ot_len
      have hec1_s := hgd.ec1_len
      have hec2_s := hgd.ec2_len
      have hcnv_s := hgd.cnv_len
      have hcnc_s := hgd.cnc_len
      let procArg : ProcessColorVal :=
        ⟨v.H, v.r, v.k, v.c, st.j0 + 1, st.cnList.length, v.colorHead, v.colorNext,
         st.heTo, st.heEdge, st.heNext, st.qBuf, st.tBuf, st.otBuf, st.ec1, st.ec2,
         st.cnVert, st.cnCost⟩
      sep_step from procArg
      have hret_eq : numCN = st.cnList.length + D.length := by assumption
      have hDnd : D.Nodup := by assumption
      have hDle : D.length ≤ 2 * (colorChain v.H.m v.c 0 (st.j0 + 1)).length := by assumption
      have hDiff : ∀ u, u ∈ D ↔ HasOldColorAt v.H v.r v.c u (st.j0 + 1) := by assumption
      have hto' : heTo.length = 2 * v.H.m := by assumption
      have hedge' : heEdge.length = 2 * v.H.m := by assumption
      have hnxt' : heNext.length = 2 * v.H.m := by assumption
      have hq' : qBuf.length = v.H.n := by assumption
      have ht' : tBuf.length = v.H.n := by assumption
      have hot' : otBuf.length = v.H.m := by assumption
      have hec1' : ec1.length = v.H.m := by assumption
      have hec2' : ec2.length = v.H.m := by assumption
      have hcnv' : cnVert.length = 2 * v.H.m := by assumption
      have hcnc' : cnCost.length = 2 * v.H.m := by assumption
      have hcn_new : ∀ i (hi : i < D.length),
          cnVert.getD (st.cnList.length + i) 0 = D[i]'hi ∧
          cnCost.getD (st.cnList.length + i) 0 = colorCost v.H v.r v.c (st.j0 + 1) (D[i]'hi) := by
        assumption
      have hcn_old : ∀ i < st.cnList.length,
          cnVert.getD i 0 = st.cnVert.getD i 0 ∧ cnCost.getD i 0 = st.cnCost.getD i 0 := by
        assumption
      have hF : ∀ e ∈ oldColorEdges v.H v.r v.c (st.j0 + 1),
          otBuf.getD e 0 = origTail v.H v.r v.c e ∧
          ec1.getD e 0 = st.cnList.length + D.idxOf (edgeFst v.H e) ∧
          ec2.getD e 0 = st.cnList.length + D.idxOf (edgeSnd v.H e) := by assumption
      have hnotF : ∀ e < v.H.m, e ∉ oldColorEdges v.H v.r v.c (st.j0 + 1) →
          otBuf.getD e 0 = st.otBuf.getD e 0 ∧
          ec1.getD e 0 = st.ec1.getD e 0 ∧
          ec2.getD e 0 = st.ec2.getD e 0 := by assumption
      have hgd' := rootAllGood_step hgd hcond hDnd hDle hDiff hto' hedge' hnxt' hq' ht'
        hot' hec1' hec2' hcnv' hcnc' hcn_new hcn_old hF hnotF (v.colorHead.getD (st.j0 + 1) 0)
      have hlen_eq : (st.cnList ++ D.map (·, st.j0 + 1)).length = st.cnList.length + D.length := by simp
      sep_step
      subst hj0
      dsimp only [procArg]
      refine SE.nop rfl rfl ?_
      rw [hret_eq, ← hlen_eq]
      sep_exists (⟨st.j0 + 1, st.j0 + 1, v.colorHead.getD (st.j0 + 1) 0, heTo, heEdge, heNext, qBuf, tBuf,
          otBuf, ec1, ec2, cnVert, cnCost, st.cnList ++ D.map (·, st.j0 + 1)⟩ : RootAllSt)
      · dsimp only [procArg, processColorCost]; omega
    · -- Empty color st.j0 + 1
      have hnil : colorChain v.H.m v.c 0 (st.j0 + 1) = [] :=
        colorChain_empty_of_head_zero hlb hj_lt (by omega)
      have hno_old : ∀ e < v.H.m, v.c e ≠ st.j0 + 1 := by
        intro e he hce
        have hmem : e ∈ colorChain v.H.m v.c 0 (st.j0 + 1) := by
          rw [colorChain_zero v.H.m v.c (st.j0 + 1) (by omega), List.mem_filter, List.mem_range]
          exact ⟨he, decide_eq_true hce⟩
        rw [hnil] at hmem; simp at hmem
      have hgd' : RootAllGood v
          ⟨st.j0 + 1, st.j0 + 1, v.colorHead.getD (st.j0 + 1) 0, st.heTo, st.heEdge, st.heNext, st.qBuf, st.tBuf,
            st.otBuf, st.ec1, st.ec2, st.cnVert, st.cnCost, st.cnList⟩ := {
        j0_le := by dsimp only; omega
        cn_nodup := hgd.cn_nodup
        cn_len_le := by dsimp only; rw [doneColorEdges_succ, hnil]; simp [hgd.cn_len_le]
        cn_iff := fun u col => by
          dsimp only
          rw [hgd.cn_iff]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
            · exact ⟨h1, by omega, h3⟩
            · obtain ⟨e, he, _, hce, _⟩ := h3
              exact absurd hce (hno_old e he)
        heTo_len := hgd.heTo_len
        heEdge_len := hgd.heEdge_len
        heNext_len := hgd.heNext_len
        q_len := hgd.q_len
        t_len := hgd.t_len
        ot_len := hgd.ot_len
        ec1_len := hgd.ec1_len
        ec2_len := hgd.ec2_len
        cnv_len := hgd.cnv_len
        cnc_len := hgd.cnc_len
        done_edges := fun e he hnm hc1 hcle => by
          dsimp only at hcle ⊢
          rcases Nat.lt_or_eq_of_le hcle with hlt | heq
          · exact hgd.done_edges e he hnm hc1 (by omega)
          · exact absurd heq (hno_old e he)
        cn_arrays := hgd.cn_arrays
      }
      rw [hnil] at hrem_step
      simp only [List.length_nil, zero_add] at hrem_step
      sep_step
      subst hj0
      refine SE.nop rfl rfl ?_
      sep_exists (⟨st.j0 + 1, st.j0 + 1, v.colorHead.getD (st.j0 + 1) 0, st.heTo, st.heEdge, st.heNext,
          st.qBuf, st.tBuf, st.otBuf, st.ec1, st.ec2, st.cnVert, st.cnCost, st.cnList⟩ : RootAllSt)
  · have hgd := hinv
    have hj0_eq : st.j0 = v.k := by have := hgd.j0_le; omega
    have hdone_le : doneColorEdges v.H.m v.c v.k ≤ v.H.m := by
      have := done_add_rem_eq (m := v.H.m) (c := v.c) (le_refl v.k)
      omega
    have hact : IsActiveColors v.H v.r v.c st.cnList := by
      refine ⟨hgd.cn_nodup, by have := hgd.cn_len_le; rw [hj0_eq] at this; omega, fun u col => ?_⟩
      rw [hgd.cn_iff, hj0_eq]
      constructor
      · exact fun ⟨_, _, h⟩ => h
      · intro h
        rcases h with ⟨e, he, hnm, hce, hm⟩
        have hpos : v.c e ≠ 0 := (hcol.2 e he).mpr hnm
        have hle : v.c e ≤ v.k := hcol.1.1 e he
        exact ⟨by omega, by omega, ⟨e, he, hnm, hce, hm⟩⟩
    have hot_all : ∀ e < v.H.m, ¬ v.H.IsMeeting {v.r} e →
        st.otBuf.getD e 0 = origTail v.H v.r v.c e := fun e he hnm => by
      have hpos : v.c e ≠ 0 := (hcol.2 e he).mpr hnm
      have hle : v.c e ≤ v.k := hcol.1.1 e he
      exact (hgd.done_edges e he hnm (by omega) (hj0_eq ▸ hle)).1
    have hec_all : ∀ e < v.H.m, v.c e ≠ 0 →
        st.ec1.getD e 0 = st.cnList.idxOf (edgeFst v.H e, v.c e) ∧
        st.ec2.getD e 0 = st.cnList.idxOf (edgeSnd v.H e, v.c e) := fun e he hce => by
      have hnm : ¬ v.H.IsMeeting {v.r} e := (hcol.2 e he).mp hce
      have hle : v.c e ≤ v.k := hcol.1.1 e he
      exact (hgd.done_edges e he hnm (by omega) (hj0_eq ▸ hle)).2
    have hto := hgd.heTo_len
    have hedge := hgd.heEdge_len
    have hnxt := hgd.heNext_len
    have hq := hgd.q_len
    have ht := hgd.t_len
    have hot := hgd.ot_len
    have hec1 := hgd.ec1_len
    have hec2 := hgd.ec2_len
    have hcnv := hgd.cnv_len
    have hcnc := hgd.cnc_len
    have hcn_arr := hgd.cn_arrays
    sep_step

end Arboricity.Star
