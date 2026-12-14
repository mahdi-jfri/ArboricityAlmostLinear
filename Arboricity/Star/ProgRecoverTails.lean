module

public import Arboricity.Star.ProgDefs
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Array

/-!
# Star insertion, Step 4a: reading the choice of tails from the flow

This file implements and verifies the first part of Step 4 of Theorem 3
(Section 3.5):

> After the flow call, we read the two outgoing arcs of each edge node in input order. This lists
> accepted edges by tail in input order and lists rejected edges, taking `O(n + m)` time.

## Contents
* `scanTailChoice`: the tail choice read off a flow `f` under `scanArcId`, proved equal to
  `tailChoiceOfFlow (mkStarNetwork hv hcn) f` (`scanTailChoice_eq_tailChoiceOfFlow`).
* `acceptedByTail`, `rejectedList`, `acceptedPairs`, `nonemptyTails`: the lists of accepted edges
  per vertex (in input order), rejected edges (in input order), `(tail, edge)` pairs, and vertices
  with at least one outgoing accepted edge.
* `extractTails`: scans the `m` edge nodes in input order, reading both outgoing arcs `2 * e` and
  `2 * e + 1` from the flow array, writing `(tail, e)` pairs for accepted edges and `e` for
  rejected edges in `O(m + 1)` time.
* `collectNonemptyTails`: scans the adjacency offsets array to list all vertices `v < n` with at
  least one outgoing accepted edge in `O(n + 1)` time.
* `readTailChoice`: combines `extractTails`, `WordRAM.Std.fill`, `WordRAM.Std.adjBuild`, and
  `collectNonemptyTails` to build `Assn.adj` for `acceptedByTail`, `Assn.seq` for `nonemptyTails`,
  and `Assn.seq` for `rejectedList` in `O(n + m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### Mathematical definitions and pure list lemmas -/

/-- The choice of tails read off flow `f` under `scanArcId`, where edge `e`'s two outgoing arcs
sit at indices `2 * e` (`oldFst e` / `newAccept e`) and `2 * e + 1` (`oldSnd e` / `newReject e`). -/
def scanTailChoice (H : Multigraph) (r : ℕ) (f : ℕ → ℕ) (e : ℕ) : Option ℕ :=
  if e < H.m then
    if ¬ H.IsMeeting {r} e then
      if f (2 * e) = 1 then some (edgeFst H e) else some (edgeSnd H e)
    else
      if f (2 * e) = 1 then some (newEdgeOther H r e) else none
  else none

/-- For `mkStarNetwork`, `scanTailChoice` equals `tailChoiceOfFlow`. -/
theorem scanTailChoice_eq_tailChoiceOfFlow {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    {vList : List ℕ} {cnList : List (ℕ × ℕ)}
    (hv : IsActiveVerts H r vList) (hcn : IsActiveColors H r c cnList)
    (f : ℕ → ℕ) (e : ℕ) :
    scanTailChoice H r f e = tailChoiceOfFlow (mkStarNetwork (k := k) hv hcn) f e := by
  rfl

/-- Accepted edges with chosen tail `v`, in input order. -/
def acceptedByTail (H : Multigraph) (t : ℕ → Option ℕ) (v : ℕ) : List ℕ :=
  (List.range H.m).filter fun e => t e = some v

/-- Rejected edges (`t e = none`), in input order. -/
def rejectedList (H : Multigraph) (t : ℕ → Option ℕ) : List ℕ :=
  (List.range H.m).filter fun e => t e = none

/-- `(tail, edge)` pairs for the first `i` edges that are accepted, in input order. -/
def acceptedPairsPrefix (t : ℕ → Option ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).filterMap fun e => (t e).map fun v => (v, e)

/-- `(tail, edge)` pairs for all accepted edges of `H`, in input order. -/
def acceptedPairs (H : Multigraph) (t : ℕ → Option ℕ) : List (ℕ × ℕ) :=
  acceptedPairsPrefix t H.m

/-- Rejected edges among the first `i` edges, in input order. -/
def rejectedPrefix (t : ℕ → Option ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun e => t e = none

/-- Vertices `v < n` with at least one outgoing edge in `G`, in increasing order. -/
def nonemptyVerts (G : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).filter fun v => 0 < (G v).length

/-- Vertices `v < H.n` with at least one outgoing accepted edge under `t`, in increasing order. -/
def nonemptyTails (H : Multigraph) (t : ℕ → Option ℕ) : List ℕ :=
  nonemptyVerts (acceptedByTail H t) H.n

theorem acceptedPairsPrefix_zero (t : ℕ → Option ℕ) : acceptedPairsPrefix t 0 = [] := rfl

theorem rejectedPrefix_zero (t : ℕ → Option ℕ) : rejectedPrefix t 0 = [] := rfl

theorem acceptedPairsPrefix_succ_some {t : ℕ → Option ℕ} {i v : ℕ} (ht : t i = some v) :
    acceptedPairsPrefix t (i + 1) = acceptedPairsPrefix t i ++ [(v, i)] := by
  simp [acceptedPairsPrefix, List.range_succ, List.filterMap_append, ht]

theorem acceptedPairsPrefix_succ_none {t : ℕ → Option ℕ} {i : ℕ} (ht : t i = none) :
    acceptedPairsPrefix t (i + 1) = acceptedPairsPrefix t i := by
  simp [acceptedPairsPrefix, List.range_succ, List.filterMap_append, ht]

theorem rejectedPrefix_succ_some {t : ℕ → Option ℕ} {i v : ℕ} (ht : t i = some v) :
    rejectedPrefix t (i + 1) = rejectedPrefix t i := by
  simp [rejectedPrefix, List.range_succ, List.filter_append, ht]

theorem rejectedPrefix_succ_none {t : ℕ → Option ℕ} {i : ℕ} (ht : t i = none) :
    rejectedPrefix t (i + 1) = rejectedPrefix t i ++ [i] := by
  simp [rejectedPrefix, List.range_succ, List.filter_append, ht]

theorem length_acceptedPairsPrefix_add_rejectedPrefix (t : ℕ → Option ℕ) (i : ℕ) :
    (acceptedPairsPrefix t i).length + (rejectedPrefix t i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases ht : t i with
    | none =>
      rw [acceptedPairsPrefix_succ_none ht, rejectedPrefix_succ_none ht, List.length_append]
      simp; omega
    | some v =>
      rw [acceptedPairsPrefix_succ_some ht, rejectedPrefix_succ_some ht, List.length_append]
      simp; omega

theorem length_acceptedPairs_add_rejectedList (H : Multigraph) (t : ℕ → Option ℕ) :
    (acceptedPairs H t).length + (rejectedList H t).length = H.m :=
  length_acceptedPairsPrefix_add_rejectedPrefix t H.m

theorem adjOf_filterMap_pairs (t : ℕ → Option ℕ) (l : List ℕ) (v : ℕ) :
    adjOf (l.filterMap fun e => (t e).map fun u => (u, e)) v =
      l.filter fun e => t e = some v := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    cases ht : t e with
    | none =>
      simp only [List.filterMap_cons, ht, Option.map_none, List.filter_cons,
        reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | some u =>
      simp only [List.filterMap_cons, ht, Option.map_some, adjOf, List.filter_cons,
        Option.some.injEq]
      by_cases huv : u = v
      · subst huv
        simp only [decide_true, ↓reduceIte, List.map_cons]
        exact congrArg (e :: ·) ih
      · simp only [huv, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Building adjacency arrays from `acceptedPairs H t` yields `acceptedByTail H t`. -/
theorem adjOf_acceptedPairs (H : Multigraph) (t : ℕ → Option ℕ) (v : ℕ) :
    adjOf (acceptedPairs H t) v = acceptedByTail H t v :=
  adjOf_filterMap_pairs t (List.range H.m) v

theorem adjOf_acceptedPairs_fun (H : Multigraph) (t : ℕ → Option ℕ) :
    adjOf (acceptedPairs H t) = acceptedByTail H t :=
  funext (adjOf_acceptedPairs H t)

theorem mem_acceptedPairs_iff {H : Multigraph} {t : ℕ → Option ℕ} {p : ℕ × ℕ} :
    p ∈ acceptedPairs H t ↔ p.2 < H.m ∧ t p.2 = some p.1 := by
  simp only [acceptedPairs, acceptedPairsPrefix, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, he, hmap⟩
    cases ht : t e with
    | none => simp [ht] at hmap
    | some v =>
      simp only [ht, Option.map_some, Option.some.injEq] at hmap
      subst hmap; exact ⟨he, ht⟩
  · rintro ⟨he, ht⟩
    exact ⟨p.2, he, by simp [ht]⟩

theorem scanTailChoice_fst_lt {H : Multigraph} (hV : H.IsValid) {r : ℕ} {f : ℕ → ℕ}
    {p : ℕ × ℕ} (hp : p ∈ acceptedPairs H (scanTailChoice H r f)) : p.1 < H.n := by
  rcases p with ⟨v, e⟩
  rw [mem_acceptedPairs_iff] at hp
  obtain ⟨he, ht⟩ := hp
  unfold scanTailChoice at ht
  simp only [he, ↓reduceIte] at ht
  by_cases h1 : H.IsMeeting {r} e
  · simp only [h1, not_true_eq_false, ↓reduceIte] at ht
    by_cases h2 : f (2 * e) = 1
    · simp only [h2, ↓reduceIte, Option.some.injEq] at ht
      subst ht; exact (newEdgeOther_lt_and_ne hV he h1).1
    · simp only [h2, ↓reduceIte, reduceCtorEq] at ht
  · simp only [h1, not_false_eq_true, ↓reduceIte] at ht
    by_cases h2 : f (2 * e) = 1
    · simp only [h2, ↓reduceIte, Option.some.injEq] at ht
      subst ht; exact edgeFst_lt hV he
    · simp only [h2, ↓reduceIte, Option.some.injEq] at ht
      subst ht; exact edgeSnd_lt hV he

theorem start_acceptedByTail_eq {H : Multigraph} {t : ℕ → Option ℕ}
    (hfit : ∀ p ∈ acceptedPairs H t, p.1 < H.n) :
    start (acceptedByTail H t) H.n = (acceptedPairs H t).length := by
  rw [← adjOf_acceptedPairs_fun H t]
  exact start_adjOf_eq hfit

theorem length_nonemptyVerts_le (G : ℕ → List ℕ) (n : ℕ) :
    (nonemptyVerts G n).length ≤ start G n := by
  induction n with
  | zero => simp [nonemptyVerts, start]
  | succ n ih =>
    rw [nonemptyVerts, List.range_succ, List.filter_append, List.length_append, start_succ]
    change (nonemptyVerts G n).length + ([n].filter fun v => 0 < (G v).length).length ≤ _
    by_cases h : 0 < (G n).length
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.filter_nil, List.length_cons,
        List.length_nil]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.length_nil]
      omega

theorem nonemptyVerts_nodup (G : ℕ → List ℕ) (n : ℕ) : (nonemptyVerts G n).Nodup :=
  List.nodup_range.filter _

theorem mem_nonemptyVerts_iff {G : ℕ → List ℕ} {n v : ℕ} :
    v ∈ nonemptyVerts G n ↔ v < n ∧ 0 < (G v).length := by
  simp [nonemptyVerts]

/-! ### Separation-logic block helpers -/

private theorem block_pair_unfold {a k m : ℕ} (hk : k < m) :
    Assn.block (a + (k + k)) (2 * (m - k)) =
    ⨆ (y₁ : ℕ) (y₂ : ℕ), (a + (k + k) ↦ y₁) * (a + (k + k + 1) ↦ y₂) *
      Assn.block (a + (k + 1 + (k + 1))) (2 * (m - (k + 1))) := by
  have h1 : 2 * (m - k) = (2 * (m - (k + 1)) + 1) + 1 := by omega
  rw [h1, Assn.block_succ]
  congr 1; funext y₁
  rw [Assn.block_succ, Assn.mul_iSup]
  congr 1; funext y₂
  rw [show a + (k + k) + 1 = a + (k + k + 1) by omega,
    show a + (k + k + 1) + 1 = a + (k + 1 + (k + 1)) by omega, mul_assoc]

private theorem list_edgeCells_concat (a : ℕ) (P : List (ℕ × ℕ)) (u v : ℕ) :
    Assn.list a (edgeCells P) * (a + (P.length + P.length) ↦ u) *
      (a + (P.length + P.length + 1) ↦ v) =
    Assn.list a (edgeCells (P ++ [(u, v)])) := by
  have hec : edgeCells (P ++ [(u, v)]) = edgeCells P ++ [u, v] := by
    simp [edgeCells]
  rw [hec, Assn.list_append, length_edgeCells, Assn.list_cons, Assn.list_singleton, mul_assoc,
    show a + (P.length + P.length) + 1 = a + (P.length + P.length + 1) by omega]

private theorem block_one_unfold {a k m : ℕ} (hk : k < m) :
    Assn.block (a + (1 + k)) (m - k) =
    ⨆ (y : ℕ), (a + (1 + k) ↦ y) * Assn.block (a + (1 + (k + 1))) (m - (k + 1)) := by
  have h1 : m - k = (m - (k + 1)) + 1 := by omega
  rw [h1, Assn.block_succ]
  simp only [show a + (1 + k) + 1 = a + (1 + (k + 1)) by omega]

private theorem list_seq_concat (a : ℕ) (R : List ℕ) (e : ℕ) :
    Assn.list (a + 1) R * (a + (1 + R.length) ↦ e) = Assn.list (a + 1) (R ++ [e]) := by
  rw [Assn.list_concat, show a + 1 + R.length = a + (1 + R.length) by omega]

private theorem block_seq_split (a m : ℕ) :
    Assn.block a (m + 1) = ⨆ (y : ℕ), (a ↦ y) * Assn.block (a + 1) m :=
  Assn.block_succ a m

private theorem seq_of_parts (a : ℕ) (R : List ℕ) :
    (a ↦ R.length) * Assn.list (a + 1) R = Assn.seq a R := rfl

private theorem list_edgeCells_block_le_block {a m : ℕ} {P : List (ℕ × ℕ)} (hP : P.length ≤ m) :
    Assn.list a (edgeCells P) * Assn.block (a + (P.length + P.length)) (2 * (m - P.length)) ≤
      Assn.block a (2 * m) := by
  have h1 : (edgeCells P).length = P.length + P.length := length_edgeCells P
  have h2 : 2 * m = (edgeCells P).length + 2 * (m - P.length) := by omega
  conv_rhs => rw [h2, Assn.block_add, h1]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block h1) le_rfl

/-! ### Sub-procedure 1a: `extractTails` -/

/-- Scan edges `0 .. m - 1` in input order, reading both outgoing arcs `2 * e` and `2 * e + 1` of
each edge node from the flow array at `fAddr`. Write `(tail, e)` pairs for accepted edges at
`pairAddr` and rejected edges as a length-prefixed list at `rejAddr`. Returns the number of
accepted edges. -/
wram_def extractTails (eAddr, m, r, fAddr, pairAddr, rejAddr) {
  acc := 0
  rej := 0
  for e in 0 .. m {
    u := mem[eAddr + (e + e)]
    v := mem[eAddr + (e + e + 1)]
    f0 := mem[fAddr + (e + e)]
    f1 := mem[fAddr + (e + e + 1)]
    isNew := (u == r) + (v == r)
    if isNew == 0 {
      if f0 == 1 {
        mem[pairAddr + (acc + acc)] := u
        mem[pairAddr + (acc + acc + 1)] := e
        acc := acc + 1
      } else {
        mem[pairAddr + (acc + acc)] := v
        mem[pairAddr + (acc + acc + 1)] := e
        acc := acc + 1
      }
    } else {
      if f0 == 1 {
        if u == r {
          mem[pairAddr + (acc + acc)] := v
          mem[pairAddr + (acc + acc + 1)] := e
          acc := acc + 1
        } else {
          mem[pairAddr + (acc + acc)] := u
          mem[pairAddr + (acc + acc + 1)] := e
          acc := acc + 1
        }
      } else {
        mem[rejAddr + (1 + rej)] := e
        rej := rej + 1
      }
    }
  }
  mem[rejAddr] := rej
  return acc
}

/-- Specification of `extractTails`. -/
def extractTailsSpec (w : ℕ) : Spec (Multigraph × ℕ × (ℕ → ℕ) × ℕ) where
  pre := fun (H, r, f, a) args =>
    ⨆ (eAddr : ℕ) (fAddr : ℕ) (pairAddr : ℕ) (rejAddr : ℕ),
      ⌜args = [eAddr, H.m, r, fAddr, pairAddr, rejAddr] ∧
        H.IsValid ∧ r < H.n ∧ 2 * H.m ≤ a ∧ 2 < 2 ^ w ∧
        pairAddr + 2 * H.m < 2 ^ w ∧ rejAddr + 1 + H.m < 2 ^ w ∧
        H.n < 2 ^ w ∧ H.m < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells H.edges) *
      Assn.list fAddr ((List.range a).map f) *
      Assn.block pairAddr (2 * H.m) *
      Assn.block rejAddr (H.m + 1)
  post := fun (H, r, f, a) args v =>
    ⨆ (eAddr : ℕ) (fAddr : ℕ) (pairAddr : ℕ) (rejAddr : ℕ),
      let t := scanTailChoice H r f
      let P := acceptedPairs H t
      let R := rejectedList H t
      ⌜args = [eAddr, H.m, r, fAddr, pairAddr, rejAddr] ∧ v = P.length⌝ *
      Assn.list eAddr (edgeCells H.edges) *
      Assn.list fAddr ((List.range a).map f) *
      Assn.list pairAddr (edgeCells P) *
      Assn.block (pairAddr + (P.length + P.length)) (2 * (H.m - P.length)) *
      Assn.seq rejAddr R *
      Assn.block (rejAddr + (1 + R.length)) (H.m - R.length)

private theorem extractTails_step_old_fst {H : Multigraph} {r : ℕ} {f : ℕ → ℕ} {e : ℕ}
    (he : e < H.m) (hu : edgeFst H e ≠ r) (hv : edgeSnd H e ≠ r) (hf : f (2 * e) = 1) :
    scanTailChoice H r f e = some (edgeFst H e) := by
  have hnm : ¬ H.IsMeeting {r} e := by
    rw [isMeeting_singleton_iff_of_lt he]; rintro (h | h) <;> contradiction
  simp [scanTailChoice, he, hnm, hf]

private theorem extractTails_step_old_snd {H : Multigraph} {r : ℕ} {f : ℕ → ℕ} {e : ℕ}
    (he : e < H.m) (hu : edgeFst H e ≠ r) (hv : edgeSnd H e ≠ r) (hf : f (2 * e) ≠ 1) :
    scanTailChoice H r f e = some (edgeSnd H e) := by
  have hnm : ¬ H.IsMeeting {r} e := by
    rw [isMeeting_singleton_iff_of_lt he]; rintro (h | h) <;> contradiction
  simp [scanTailChoice, he, hnm, hf]

private theorem extractTails_step_new_u {H : Multigraph} {r : ℕ} {f : ℕ → ℕ} {e : ℕ}
    (he : e < H.m) (hu : edgeFst H e = r) (hf : f (2 * e) = 1) :
    scanTailChoice H r f e = some (edgeSnd H e) := by
  have hm : H.IsMeeting {r} e := (isMeeting_singleton_iff_of_lt he).mpr (Or.inl hu)
  simp [scanTailChoice, he, hm, hf, newEdgeOther, hu]

private theorem extractTails_step_new_v {H : Multigraph} {r : ℕ} {f : ℕ → ℕ} {e : ℕ}
    (he : e < H.m) (hu : edgeFst H e ≠ r) (hv : edgeSnd H e = r) (hf : f (2 * e) = 1) :
    scanTailChoice H r f e = some (edgeFst H e) := by
  have hm : H.IsMeeting {r} e := (isMeeting_singleton_iff_of_lt he).mpr (Or.inr hv)
  simp [scanTailChoice, he, hm, hf, newEdgeOther, hu]

private theorem extractTails_step_new_rej {H : Multigraph} {r : ℕ} {f : ℕ → ℕ} {e : ℕ}
    (he : e < H.m) (hmeet : edgeFst H e = r ∨ edgeSnd H e = r) (hf : f (2 * e) ≠ 1) :
    scanTailChoice H r f e = none := by
  have hm : H.IsMeeting {r} e := (isMeeting_singleton_iff_of_lt he).mpr hmeet
  simp [scanTailChoice, he, hm, hf]

/-- Explicit cost proof for `extractTails`: `100 * m + 40` steps. -/
theorem extractTails_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some extractTails) :
    Meets w p fn ((extractTailsSpec w).withCost fun x _ => 100 * x.1.m + 40) := by
  sep_enter ⟨H, r, f, a⟩ with hV hr ha h2 hpair hrej hn hm
  set t := scanTailChoice H r f
  sep_apply block_seq_split rejAddr H.m
  have hlenE : (edgeCells H.edges).length = 2 * H.m := length_edgeCells_multigraph H
  have hlenF : ((List.range a).map f).length = a := by simp
  sep_step
  sep_step
  have h0pair : Assn.block pairAddr (2 * H.m) =
      Assn.list pairAddr (edgeCells (acceptedPairsPrefix t 0)) *
      Assn.block (pairAddr + ((acceptedPairsPrefix t 0).length + (acceptedPairsPrefix t 0).length))
        (2 * (H.m - (acceptedPairsPrefix t 0).length)) := by
    simp [acceptedPairsPrefix, edgeCells]
  have h0rej : Assn.block (rejAddr + 1) H.m =
      Assn.list (rejAddr + 1) (rejectedPrefix t 0) *
      Assn.block (rejAddr + (1 + (rejectedPrefix t 0).length)) (H.m - (rejectedPrefix t 0).length) := by
    simp [rejectedPrefix]
  sep_apply h0pair
  sep_apply h0rej
  sep_for (fun e (tmp : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[eAddr, H.m, r, fAddr, pairAddr, rejAddr,
        (acceptedPairsPrefix t e).length, (rejectedPrefix t e).length,
        e, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2],
       e ≤ H.m,
       90 * (H.m - e) + 15,
       [Assn.list eAddr (edgeCells H.edges),
        Assn.list fAddr ((List.range a).map f),
        (rejAddr ↦ y),
        Assn.list pairAddr (edgeCells (acceptedPairsPrefix t e)),
        Assn.block (pairAddr + ((acceptedPairsPrefix t e).length + (acceptedPairsPrefix t e).length))
          (2 * (H.m - (acceptedPairsPrefix t e).length)),
        Assn.list (rejAddr + 1) (rejectedPrefix t e),
        Assn.block (rejAddr + (1 + (rejectedPrefix t e).length))
          (H.m - (rejectedPrefix t e).length)]⟩)
    with ⟨u0, v0, f00, f10, isN0⟩
  · have hsum := length_acceptedPairsPrefix_add_rejectedPrefix t e
    have hacc_lt : (acceptedPairsPrefix t e).length < H.m := by omega
    have hrej_lt : (rejectedPrefix t e).length < H.m := by omega
    have hu_eq : (edgeCells H.edges)[e + e]'(by omega) = edgeFst H e := by
      have := edgeCells_getElem_even (H := H) hhi
      simpa [show 2 * e = e + e by omega] using this
    have hv_eq : (edgeCells H.edges)[e + e + 1]'(by omega) = edgeSnd H e := by
      have := edgeCells_getElem_odd (H := H) hhi
      simpa [show 2 * e + 1 = e + e + 1 by omega] using this
    have hf0_eq : ((List.range a).map f)[e + e]'(by omega) = f (2 * e) := by
      simp [show e + e = 2 * e by omega]
    have hne_uv : edgeFst H e ≠ edgeSnd H e := edgeFst_ne_edgeSnd hV hhi
    have hu_lt : edgeFst H e < H.n := edgeFst_lt hV hhi
    have hv_lt : edgeSnd H e < H.n := edgeSnd_lt hV hhi
    have hisNew_fit : (if edgeFst H e = r then 1 else 0) + (if edgeSnd H e = r then 1 else 0) < 2 ^ w := by
      split_ifs <;> omega
    sep_step
    sep_step
    sep_step
    sep_step
    rw [hu_eq] at hu; rw [hv_eq] at hv; rw [hf0_eq] at hf0
    subst hu hv hf0
    sep_step
    subst isNew
    sep_step
    · -- Old edge (`isNew == 0`)
      have hne_ur : edgeFst H e ≠ r := by split_ifs at hcond <;> omega
      have hne_vr : edgeSnd H e ≠ r := by split_ifs at hcond <;> omega
      sep_step
      · -- f0 == 1 -> tail is edgeFst H e
        have hte : t e = some (edgeFst H e) := extractTails_step_old_fst hhi hne_ur hne_vr hcond_1
        sep_apply block_pair_unfold (a := pairAddr) hacc_lt
        sep_step
        sep_step
        sep_apply list_edgeCells_concat pairAddr (acceptedPairsPrefix t e) (edgeFst H e) e
        rw [acceptedPairsPrefix_succ_some hte, rejectedPrefix_succ_some hte]
        sep_run
        simp only [List.length_append, List.length_singleton]
        sep_entail
      · -- f0 ≠ 1 -> tail is edgeSnd H e
        have hte : t e = some (edgeSnd H e) := extractTails_step_old_snd hhi hne_ur hne_vr hcond_1
        sep_apply block_pair_unfold (a := pairAddr) hacc_lt
        sep_step
        sep_step
        sep_apply list_edgeCells_concat pairAddr (acceptedPairsPrefix t e) (edgeSnd H e) e
        rw [acceptedPairsPrefix_succ_some hte, rejectedPrefix_succ_some hte]
        sep_run
        simp only [List.length_append, List.length_singleton]
        sep_entail
    · -- New edge (`isNew ≠ 0`)
      have hmeet : edgeFst H e = r ∨ edgeSnd H e = r := by
        by_contra h
        push Not at h
        simp [h.1, h.2] at hcond
      sep_step
      · -- f0 == 1 -> accepted new edge
        sep_step
        · -- u == r -> tail is v
          have hte : t e = some (edgeSnd H e) := extractTails_step_new_u hhi hcond_2 hcond_1
          sep_apply block_pair_unfold (a := pairAddr) hacc_lt
          sep_step
          sep_step
          sep_apply list_edgeCells_concat pairAddr (acceptedPairsPrefix t e) (edgeSnd H e) e
          rw [acceptedPairsPrefix_succ_some hte, rejectedPrefix_succ_some hte]
          sep_run
          simp only [List.length_append, List.length_singleton]
          sep_entail
        · -- u ≠ r -> v == r -> tail is u
          have hv_r : edgeSnd H e = r := hmeet.resolve_left hcond_2
          have hte : t e = some (edgeFst H e) := extractTails_step_new_v hhi hcond_2 hv_r hcond_1
          sep_apply block_pair_unfold (a := pairAddr) hacc_lt
          sep_step
          sep_step
          sep_apply list_edgeCells_concat pairAddr (acceptedPairsPrefix t e) (edgeFst H e) e
          rw [acceptedPairsPrefix_succ_some hte, rejectedPrefix_succ_some hte]
          sep_run
          simp only [List.length_append, List.length_singleton]
          sep_entail
      · -- f0 ≠ 1 -> rejected new edge
        have hte : t e = none := extractTails_step_new_rej hhi hmeet hcond_1
        sep_apply block_one_unfold (a := rejAddr) hrej_lt
        sep_step
        sep_apply list_seq_concat rejAddr (rejectedPrefix t e) e
        rw [acceptedPairsPrefix_succ_none hte, rejectedPrefix_succ_none hte]
        sep_run
        simp only [List.length_append, List.length_singleton]
        sep_entail
  · have hsum := length_acceptedPairsPrefix_add_rejectedPrefix t H.m
    sep_step
    sep_apply seq_of_parts rejAddr (rejectedPrefix t H.m)
    have hP : acceptedPairs H (scanTailChoice H r f) = acceptedPairsPrefix t H.m := rfl
    have hR : rejectedList H (scanTailChoice H r f) = rejectedPrefix t H.m := rfl
    sep_run
    rw [hP, hR]
    sep_entail

/-! ### Sub-procedure 1b: `collectNonemptyTails` -/

/-- Scan the offsets array of length `n + 1` at `offAddr` and write all vertices `v < n` with
`offsets[v] < offsets[v + 1]` as a length-prefixed list at `actAddr`. Returns their count. -/
wram_def collectNonemptyTails (offAddr, n, actAddr) {
  cnt := 0
  for v in 0 .. n {
    lo := mem[offAddr + v]
    hi := mem[offAddr + (v + 1)]
    if lo < hi {
      mem[actAddr + (1 + cnt)] := v
      cnt := cnt + 1
    }
  }
  mem[actAddr] := cnt
  return cnt
}

/-- Specification of `collectNonemptyTails`. -/
def collectNonemptyTailsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ) where
  pre := fun (n, G, cap) args =>
    ⨆ (offAddr : ℕ) (actAddr : ℕ),
      ⌜args = [offAddr, n, actAddr] ∧
        start G n ≤ cap ∧ 1 < 2 ^ w ∧
        actAddr + 1 + cap < 2 ^ w ∧ n < 2 ^ w ∧ cap < 2 ^ w⌝ *
      Assn.list offAddr (offsets n G) *
      Assn.block actAddr (cap + 1)
  post := fun (n, G, cap) args v =>
    ⨆ (offAddr : ℕ) (actAddr : ℕ),
      let A := nonemptyVerts G n
      ⌜args = [offAddr, n, actAddr] ∧ v = A.length⌝ *
      Assn.list offAddr (offsets n G) *
      Assn.seq actAddr A *
      Assn.block (actAddr + (1 + A.length)) (cap - A.length)

private theorem nonemptyVerts_succ_pos {G : ℕ → List ℕ} {v : ℕ} (h : 0 < (G v).length) :
    nonemptyVerts G (v + 1) = nonemptyVerts G v ++ [v] := by
  simp [nonemptyVerts, List.range_succ, List.filter_append, h]

private theorem nonemptyVerts_succ_zero {G : ℕ → List ℕ} {v : ℕ} (h : ¬ 0 < (G v).length) :
    nonemptyVerts G (v + 1) = nonemptyVerts G v := by
  simp [nonemptyVerts, List.range_succ, List.filter_append, h]

/-- Explicit cost proof for `collectNonemptyTails`: `45 * n + 30` steps. -/
theorem collectNonemptyTails_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some collectNonemptyTails) :
    Meets w p fn ((collectNonemptyTailsSpec w).withCost fun x _ => 45 * x.1 + 30) := by
  sep_enter ⟨n, G, cap⟩ with hcap h1 hact hn hcapw
  sep_apply block_seq_split actAddr cap
  have hlenO := length_offsets n G
  sep_step
  have h0act : Assn.block (actAddr + 1) cap =
      Assn.list (actAddr + 1) (nonemptyVerts G 0) *
      Assn.block (actAddr + (1 + (nonemptyVerts G 0).length)) (cap - (nonemptyVerts G 0).length) := by
    simp [nonemptyVerts]
  sep_apply h0act
  sep_for (fun v (tmp : ℕ × ℕ) =>
      ⟨[offAddr, n, actAddr, (nonemptyVerts G v).length, v, tmp.1, tmp.2],
       v ≤ n,
       35 * (n - v) + 15,
       [Assn.list offAddr (offsets n G),
        (actAddr ↦ y),
        Assn.list (actAddr + 1) (nonemptyVerts G v),
        Assn.block (actAddr + (1 + (nonemptyVerts G v).length))
          (cap - (nonemptyVerts G v).length)]⟩)
    with ⟨lo0, hi0⟩
  · have hO0 : (offsets n G)[v]'(by omega) = start G v := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega)]
    have hO1 : (offsets n G)[v + 1]'(by omega) = start G v + (G v).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD G (by omega), start_succ]
    sep_step
    sep_step
    rw [hO0] at hlo_1; rw [hO1] at hhi_1
    subst hlo_1 hhi_1
    sep_step
    · have hpos : 0 < (G v).length := by omega
      have hcnt_le := length_nonemptyVerts_le G v
      have hmono := start_mono G (show v + 1 ≤ n by omega)
      rw [start_succ] at hmono
      have hcnt_lt : (nonemptyVerts G v).length < cap := by omega
      sep_apply block_one_unfold (a := actAddr) hcnt_lt
      sep_step
      sep_apply list_seq_concat actAddr (nonemptyVerts G v) v
      rw [nonemptyVerts_succ_pos hpos]
      sep_run
      simp only [List.length_append, List.length_singleton]
      sep_entail
    · have hzero : ¬ 0 < (G v).length := by omega
      rw [nonemptyVerts_succ_zero hzero]
      sep_run
  · have hcnt_le : (nonemptyVerts G n).length ≤ cap :=
      (length_nonemptyVerts_le G n).trans hcap
    sep_step
    sep_apply seq_of_parts actAddr (nonemptyVerts G n)
    sep_run

/-! ### Main Item 1 procedure: `readTailChoice` -/

/-- Read the choice of tails off the flow values at `fAddr`, building:
* adjacency arrays `Assn.adj outAddr (outAddr + n + 1) n (acceptedByTail H t)` listing accepted
  edges by tail in input order,
* `Assn.seq actAddr (nonemptyTails H t)` listing vertices with at least one outgoing accepted edge,
* `Assn.seq rejAddr (rejectedList H t)` listing rejected edges in input order.
Returns the number of accepted edges. -/
wram_def readTailChoice (extractP fillP adjBuildP actP : ℕ)
    (eAddr, n, m, r, fAddr, outAddr, actAddr, rejAddr, pairAddr) {
  acc := extractP(eAddr, m, r, fAddr, pairAddr, rejAddr)
  x := fillP(outAddr, n + 1 + acc, 0)
  x := adjBuildP(pairAddr, n, acc, outAddr)
  x := actP(outAddr, n, actAddr)
  return acc
}

/-- Specification of `readTailChoice` (Section 3.5, Item 1). -/
def readTailChoiceSpec (w : ℕ) : Spec (Multigraph × ℕ × (ℕ → ℕ) × ℕ) where
  pre := fun (H, r, f, a) args =>
    ⨆ (eAddr : ℕ) (fAddr : ℕ) (outAddr : ℕ) (actAddr : ℕ) (rejAddr : ℕ) (pairAddr : ℕ),
      ⌜args = [eAddr, H.n, H.m, r, fAddr, outAddr, actAddr, rejAddr, pairAddr] ∧
        H.IsValid ∧ r < H.n ∧ 2 * H.m ≤ a ∧ 2 < 2 ^ w ∧
        outAddr + H.n + 1 + H.m < 2 ^ w ∧
        actAddr + 1 + H.m < 2 ^ w ∧
        rejAddr + 1 + H.m < 2 ^ w ∧
        pairAddr + 2 * H.m < 2 ^ w ∧
        H.n < 2 ^ w ∧ H.m < 2 ^ w⌝ *
      Assn.list eAddr (edgeCells H.edges) *
      Assn.list fAddr ((List.range a).map f) *
      Assn.block outAddr (H.n + 1 + H.m) *
      Assn.block actAddr (H.m + 1) *
      Assn.block rejAddr (H.m + 1) *
      Assn.block pairAddr (2 * H.m)
  post := fun (H, r, f, a) args v =>
    ⨆ (eAddr : ℕ) (fAddr : ℕ) (outAddr : ℕ) (actAddr : ℕ) (rejAddr : ℕ) (pairAddr : ℕ),
      let t := scanTailChoice H r f
      let P := acceptedPairs H t
      let A := nonemptyTails H t
      let R := rejectedList H t
      ⌜args = [eAddr, H.n, H.m, r, fAddr, outAddr, actAddr, rejAddr, pairAddr] ∧
        v = P.length ∧ P.length + R.length = H.m ∧ A.length ≤ P.length⌝ *
      Assn.list eAddr (edgeCells H.edges) *
      Assn.list fAddr ((List.range a).map f) *
      Assn.adj outAddr (outAddr + H.n + 1) H.n (acceptedByTail H t) *
      Assn.block (outAddr + (H.n + 1 + P.length)) (H.m - P.length) *
      Assn.seq actAddr A *
      Assn.block (actAddr + (1 + A.length)) (H.m - A.length) *
      Assn.seq rejAddr R *
      Assn.block (rejAddr + (1 + R.length)) (H.m - R.length) *
      Assn.block pairAddr (2 * H.m)

private theorem block_out_split {outAddr n m acc : ℕ} (hacc : acc ≤ m) :
    Assn.block outAddr (n + 1 + m) =
    ⨆ (ys : List ℕ), ⌜ys.length = n + 1 + acc⌝ * Assn.list outAddr ys *
      Assn.block (outAddr + (n + 1 + acc)) (m - acc) := by
  have h1 : n + 1 + m = (n + 1 + acc) + (m - acc) := by omega
  rw [h1, Assn.block_add, Assn.block, Assn.iSup_mul]

private theorem list_replicate_zero_eq_tank (a n : ℕ) :
    Assn.list a (List.replicate n 0) = Assn.tank a (n + 0) * $ (-(n : ℤ)) := by
  simp only [Assn.tank, Assn.free, Nat.add_zero, mul_assoc, ← Assn.credits_add, add_neg_cancel,
    Assn.credits_zero, mul_one]

/-- Explicit cost of `readTailChoice`: `O(n + m + 1)`. -/
def readTailChoiceCost (n m : ℕ) : ℕ := 250 * m + 120 * n + 350

/-- Explicit cost proof for `readTailChoice`. -/
theorem readTailChoice_meets {w : ℕ} {p : Program} {fn extractP fillP adjBuildP actP : ℕ}
    (hp : p.procs[fn]? = some (readTailChoice extractP fillP adjBuildP actP))
    (hext : Meets w p extractP ((extractTailsSpec w).withCost fun x _ => 100 * x.1.m + 40))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hadj : Meets w p adjBuildP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hact : Meets w p actP ((collectNonemptyTailsSpec w).withCost fun x _ => 45 * x.1 + 30)) :
    Meets w p fn ((readTailChoiceSpec w).withCost fun x _ => readTailChoiceCost x.1.n x.1.m) := by
  sep_enter ⟨H, r, f, a⟩ with hV hr ha h2 hout hactw hrej hpair hn hm
  set t := scanTailChoice H r f
  have hsum : (acceptedPairs H t).length + (rejectedList H t).length = H.m :=
    length_acceptedPairs_add_rejectedList H t
  have hacc_le : (acceptedPairs H t).length ≤ H.m := by omega
  have hfit : ∀ q ∈ acceptedPairs H t, q.1 < H.n := fun _ hq => scanTailChoice_fst_lt hV hq
  have hstart : start (acceptedByTail H t) H.n = (acceptedPairs H t).length :=
    start_acceptedByTail_eq hfit
  have hact_le : (nonemptyTails H t).length ≤ (acceptedPairs H t).length := by
    rw [← hstart]; exact length_nonemptyVerts_le (acceptedByTail H t) H.n
  -- Step 1: extractTails
  sep_step from (H, r, f, a)
  subst acc
  -- Step 2: split outAddr and zero the first n + 1 + acc cells with fill
  sep_apply block_out_split (outAddr := outAddr) (n := H.n) hacc_le
  have h1w : 1 < 2 ^ w := by omega
  have hlen_ys : ys.length = H.n + 1 + (acceptedPairs H (scanTailChoice H r f)).length := by assumption
  have hlen_ys_symm : H.n + 1 + (acceptedPairs H (scanTailChoice H r f)).length = ys.length :=
    hlen_ys.symm
  sep_step from (ys, 0)
  -- Step 3: adjBuild on (H.n, acceptedPairs H t, 0)
  have hout_acc : outAddr + H.n + 1 + (acceptedPairs H t).length < 2 ^ w := by omega
  sep_apply (show Assn.list outAddr (List.replicate ys.length 0) =
      Assn.tank outAddr (H.n + 1 + (acceptedPairs H t).length + 0) * $ (-(ys.length : ℤ)) by
      rw [hlen_ys]; exact list_replicate_zero_eq_tank outAddr _)
  sep_step from (H.n, acceptedPairs H t, 0)
  -- Step 4: collectNonemptyTails on (H.n, acceptedByTail H t, H.m)
  rw [adjOf_acceptedPairs_fun H t]
  sep_apply (adj_eq outAddr (outAddr + H.n + 1) H.n (acceptedByTail H t)).symm
  have hstart_le : start (acceptedByTail H t) H.n ≤ H.m := by omega
  sep_step from (H.n, acceptedByTail H t, H.m)
  -- Reassemble adj and pairAddr block, return acc
  sep_apply adj_eq outAddr (outAddr + H.n + 1) H.n (acceptedByTail H t)
  sep_apply list_edgeCells_block_le_block hacc_le
  sep_run
  dsimp only [t, nonemptyTails, readTailChoiceCost, adjBuildCost] at *
  sep_entail

/-! ### Module -/

/-- The procedures of Step 4a (reading the choice of tails), by name. Calls `fill` (`arrayMod`)
and `adjBuild` (`adjMod`). -/
def readTailChoiceMod : Module String :=
  ⟨[("extractTails", fun _ => extractTails),
    ("collectNonemptyTails", fun _ => collectNonemptyTails),
    ("readTailChoice", fun idx =>
      readTailChoice (idx "extractTails") (idx "fill") (idx "adjBuild")
        (idx "collectNonemptyTails"))]⟩

/-- All procedures of `readTailChoiceMod` are deterministic (`Stmt.NoRand`). -/
theorem readTailChoiceMod_noRand : readTailChoiceMod.NoRand := by
  wram_no_rand

/-- In any program placing `readTailChoiceMod`, `arrayMod`, and `adjMod`, `readTailChoice` meets
`readTailChoiceSpec` with explicit cost `readTailChoiceCost n m`. -/
theorem readTailChoiceMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : readTailChoiceMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hadj : adjMod.Placed p idx) :
    Meets w p (idx "readTailChoice")
      ((readTailChoiceSpec w).withCost fun x _ => readTailChoiceCost x.1.n x.1.m) := by
  have hext := hp.get (n := "extractTails") (b := fun _ => extractTails)
    (by simp [readTailChoiceMod])
  have hact := hp.get (n := "collectNonemptyTails") (b := fun _ => collectNonemptyTails)
    (by simp [readTailChoiceMod])
  have hrtc := hp.get (n := "readTailChoice")
    (b := fun idx => readTailChoice (idx "extractTails") (idx "fill") (idx "adjBuild")
      (idx "collectNonemptyTails")) (by simp [readTailChoiceMod])
  have hfill := arrayMod_get ha (n := "fill") (s := fill) (by simp [arrayMod])
  have hcnt := hadj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])
  have hpre := arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])
  have hafill := hadj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])
  have hab := hadj.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])
  exact readTailChoice_meets hrtc (extractTails_meets hext) (fill_meets hfill)
    (adjBuild_meets hab (adjCount_meets hw hcnt) (prefixSums_meets hpre) (adjFill_meets hw hafill))
    (collectNonemptyTails_meets hact)

end Arboricity.Star
