module

public import Arboricity.Choose.ProgGreedyBuckets

/-!
# Bucket initialization for greedy set cover (`bucketsInit`)

This file implements and verifies `bucketsInit`, which initializes the bucket doubly-linked
lists `(cnt, head, prev, next)` from the initial per-vertex group counts `vDeg[0 .. n - 1]`
in `O(n + k + 1)` time (the proof of Theorem 6: "For each vertex, count how many groups we
would meet for the first time by choosing it. Keep a list of vertices for each count from `0`
to `k`.").
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Choose

/-- Initialize `head[0 .. k]` to `n`, copy `vDeg[0 .. n - 1]` into `cnt`, and insert each
vertex `v ∈ 0 .. n - 1` into bucket `vDeg[v]`. -/
wram_def bucketsInit (pushP : ℕ) (n, k, vDeg, cnt, head, prev, next) {
  c := 0
  while c < k + 1 {
    mem[head + c] := n
    c := c + 1
  }
  v := 0
  while v < n {
    d := mem[vDeg + v]
    mem[cnt + v] := d
    x := pushP(n, v, d, head, prev, next)
    v := v + 1
  }
  return 0
}

/-- Named input tuple for `bucketsInitSpec`. -/
structure ProgBucketsInitArgs where
  n : ℕ
  k : ℕ
  vDeg : List ℕ

/-- Specification of `bucketsInit` without cost. -/
def bucketsInitSpec (w : ℕ) : Spec ProgBucketsInitArgs where
  pre := fun x args =>
    ⨆ (vDegA : ℕ) (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ),
      ⌜args = [x.n, x.k, vDegA, cntA, headA, prevA, nextA] ∧
        x.vDeg.length = x.n ∧ (∀ u < x.n, x.vDeg.getD u 0 ≤ x.k) ∧
        vDegA + x.n < 2 ^ w ∧ cntA + x.n < 2 ^ w ∧
        headA + x.k + 1 < 2 ^ w ∧ prevA + x.n < 2 ^ w ∧ nextA + x.n < 2 ^ w ∧
        x.n + x.k + 4 < 2 ^ w⌝ *
      Assn.list vDegA x.vDeg *
      Assn.free cntA x.n *
      Assn.free headA (x.k + 1) *
      Assn.free prevA x.n *
      Assn.free nextA x.n
  post := fun x args v =>
    ⨆ (vDegA : ℕ) (cntA : ℕ) (headA : ℕ) (prevA : ℕ) (nextA : ℕ)
      (headL : List ℕ) (prevL : List ℕ) (nextL : List ℕ),
      ⌜args = [x.n, x.k, vDegA, cntA, headA, prevA, nextA] ∧ v = 0 ∧
        BucketsInv x.n x.k x.vDeg headL prevL nextL⌝ *
      Assn.list vDegA x.vDeg *
      Assn.list cntA x.vDeg *
      Assn.list headA headL *
      Assn.list prevA prevL *
      Assn.list nextA nextL

/-- Cost of `bucketsInit` on `n` vertices and `k` colors. -/
def bucketsInitCost (n k : ℕ) : ℕ := 90 * n + 30 * k + 70

private theorem set_replicate_prefix {m i v : ℕ} (hi : i < m) :
    ((List.replicate i v ++ List.replicate (m - i) 0).set i v) =
      List.replicate (i + 1) v ++ List.replicate (m - (i + 1)) 0 := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  simp only [List.length_set, List.length_append, List.length_replicate] at h1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self, List.getElem_append_left (by simp), List.getElem_replicate]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_replicate,
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
        List.getElem_append_right (by simp; omega), List.getElem_replicate]

private theorem set_take_prefix {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    ((xs.take i ++ List.replicate (xs.length - i) 0).set i (xs[i]'hi)) =
      xs.take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self, List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
        List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
        List.getElem_append_right (by simp; omega), List.getElem_replicate]

theorem bucketsInit_meets {w : ℕ} {p : Program} {f pushP : ℕ}
    (hproc : p.procs[f]? = some (bucketsInit pushP))
    (hpush : Meets w p pushP ((bucketPushSpec w).withCost fun _ _ => bucketPushCost)) :
    Meets w p f ((bucketsInitSpec w).withCost fun x _ => bucketsInitCost x.n x.k) := by
  sep_enter ⟨n, k, vDeg⟩ with hlen hdeg hvDegA hcntA hheadA hprevA hnextA hbig
  sep_step
  sep_while
    (fun (c : ℕ) =>
      ⟨[n, k, vDegA, cntA, headA, prevA, nextA, c, 0, 0, 0],
       c ≤ k + 1,
       90 * (n : ℤ) + 30 * (k + 1 - c : ℤ) + 30,
       [Assn.list vDegA vDeg,
        Assn.list cntA (List.replicate n 0),
        Assn.list headA (List.replicate c n ++ List.replicate (k + 1 - c) 0),
        Assn.list prevA (List.replicate n 0),
        Assn.list nextA (List.replicate n 0)]⟩)
    (fun c => k + 1 - c)
    from 0
    with c
  · have hclt : c < k + 1 := hcond
    have hhl : (List.replicate c n ++ List.replicate (k + 1 - c) 0).length = k + 1 := by
      simp; omega
    sep_run
    exact set_replicate_prefix hclt
  · have hceq : c = k + 1 := by omega
    subst hceq
    have hheadEq : List.replicate (k + 1) n ++ List.replicate (k + 1 - (k + 1)) 0 =
        List.replicate (k + 1) n := by simp
    sep_step
    have hb0 : BucketsPartialInv n k (fun z => z < 0)
        (vDeg.take 0 ++ List.replicate (n - 0) 0) (List.replicate (k + 1) n)
        (List.replicate n 0) (List.replicate n 0) :=
      bucketsPartialInv_ext (fun _ _ => by simp)
        (bucketsPartialInv_empty (by simp) (by simp) (by simp))
    sep_while
      (fun (st : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
        let (v, headL, prevL, nextL, d₀, x₀) := st
        ⟨[n, k, vDegA, cntA, headA, prevA, nextA, k + 1, v, d₀, x₀],
         v ≤ n ∧ BucketsPartialInv n k (fun z => z < v)
           (vDeg.take v ++ List.replicate (n - v) 0) headL prevL nextL,
         90 * (n - v : ℤ) + 15,
         [Assn.list vDegA vDeg,
          Assn.list cntA (vDeg.take v ++ List.replicate (n - v) 0),
          Assn.list headA headL,
          Assn.list prevA prevL,
          Assn.list nextA nextL]⟩)
      (fun st => n - st.1)
      from (0, List.replicate (k + 1) n, List.replicate n 0, List.replicate n 0, 0, 0)
      with ⟨v, headL, prevL, nextL, d₀, x₀⟩
    · have hv : v < n := hcond_1
      have hb : BucketsPartialInv n k (fun z => z < v)
          (vDeg.take v ++ List.replicate (n - v) 0) headL prevL nextL := hinv_1_1
      have hcntLen : (vDeg.take v ++ List.replicate (n - v) 0).length = n := by
        simp [hlen]; omega
      have hd_eq : vDeg[v]'(by omega) = vDeg.getD v 0 :=
        (List.getD_eq_getElem vDeg 0 (by omega)).symm
      have hd_le : vDeg.getD v 0 ≤ k := hdeg v hv
      sep_step; sep_step
      have hset : (vDeg.take v ++ List.replicate (n - v) 0).set v (vDeg[v]'(by omega)) =
          vDeg.take (v + 1) ++ List.replicate (n - (v + 1)) 0 := by
        simpa [hlen] using set_take_prefix (xs := vDeg) (i := v) (by omega)
      have hb1 : BucketsPartialInv n k (fun z => z < v)
          ((vDeg.take v ++ List.replicate (n - v) 0).set v (vDeg[v]'(by omega)))
          headL prevL nextL :=
        bucketsPartialInv_set_cnt_inactive hb hv (by omega)
      have hcnt_v : ((vDeg.take v ++ List.replicate (n - v) 0).set v (vDeg[v]'(by omega))).getD v 0 =
          vDeg[v]'(by omega) := by
        rw [getD_set_eq (by omega)]; simp only [↓reduceIte]
      have hd_le' : vDeg[v]'(by omega) ≤ k := hd_eq ▸ hd_le
      sep_step from (⟨n, k, v, vDeg[v]'(by omega), fun z => z < v,
        (vDeg.take v ++ List.replicate (n - v) 0).set v (vDeg[v]'(by omega)),
        headL, prevL, nextL⟩ : ProgBucketPushArgs) with hb2
      have hb3 : BucketsPartialInv n k (fun z => z < v + 1)
          (vDeg.take (v + 1) ++ List.replicate (n - (v + 1)) 0) head' prev' next' := by
        rw [← hset]
        exact bucketsPartialInv_ext (fun z _ => by omega) hb2
      sep_run
      · unfold bucketPushCost; omega
    · have hveq : v = n := by omega
      subst v
      have hcntEq : vDeg.take n ++ List.replicate (n - n) 0 = vDeg := by
        simp [← hlen]
      have hb : BucketsInv n k vDeg headL prevL nextL := by
        rw [hcntEq] at hinv_1_1; exact hinv_1_1
      rw [hcntEq]
      sep_run
  · simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, Assn.free]
    unfold bucketsInitCost
    sep_entail

end Arboricity.Choose
