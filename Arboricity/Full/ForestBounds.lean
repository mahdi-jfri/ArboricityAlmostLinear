module

public import Arboricity.Graph.Forest
public import Arboricity.Graph.Relabel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Degree sums, coloring monotonicity, and violating sets

This file provides the short consequences of `Arboricity.Graph.Forest` and
`Arboricity.Graph.Relabel` used across Section 6 of *Constructive Arboricity in Almost-Linear Time*:

* `Finset.card` forms of `degree` and `inducedEdges`, and the handshaking sum
  `∑ v, deg_G(v) = 2m`.
* Monotonicity of complete colorings (`isColoring_mono`, `isColoring_of_m_le`).
* Violating sets rule out `k`-colorings and force `k < G.arboricity`, deduced directly from
  `Multigraph.coloredInside_le`.
-/

@[expose] public section

namespace Arboricity.Full

open Multigraph

lemma isInside_range_of_isValid {G : Multigraph} (hG : G.IsValid) {j : ℕ} (hj : j < G.m) :
    G.IsInside (Finset.range G.n) j := by
  rw [Multigraph.isInside_iff]
  have hmem := hG _ (List.getElem_mem hj)
  exact ⟨G.edges[j]'hj, List.getElem?_eq_getElem hj,
    Finset.mem_range.mpr hmem.1, Finset.mem_range.mpr hmem.2.1⟩

lemma isInside_sdiff_iff_not_isMeeting {G : Multigraph} (hG : G.IsValid) (A : Finset ℕ)
    {j : ℕ} (hj : j < G.m) :
    G.IsInside (Finset.range G.n \ A) j ↔ ¬ G.IsMeeting A j := by
  have heq := Multigraph.edgesOff_eq_edgesInside_sdiff hG A
  have hmem : j ∈ G.edgesOff A ↔ j ∈ G.edgesInside (Finset.range G.n \ A) := by rw [heq]
  simp only [Multigraph.mem_edgesOff, Multigraph.mem_edgesInside, hj, true_and] at hmem
  exact hmem.symm

lemma countP_eq_card_filter_range {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = ((Finset.range l.length).filter fun j => (l[j]?.any p) = true).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.length_cons, ih]
    have hsplit : (Finset.range (t.length + 1)).filter (fun j => ((a :: t)[j]?.any p) = true) =
        (if p a then {0} else ∅) ∪
          ((Finset.range t.length).filter (fun j => (t[j]?.any p) = true)).image (· + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.any_some, Nat.zero_lt_succ, true_and,
          Nat.succ_ne_zero, and_false, exists_false, or_false]
        split_ifs with hpa <;> simp [hpa]
      | succ k =>
        simp only [List.getElem?_cons_succ, Nat.succ_lt_succ_iff, Nat.succ_inj, exists_eq_right]
        split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective]
    · cases p a <;> simp [Nat.add_comm]
    · split_ifs <;> simp

lemma degree_eq_card_filter (G : Multigraph) (v : ℕ) :
    G.degree v = ((Finset.range G.m).filter fun j => G.IsMeeting {v} j).card := by
  unfold degree Multigraph.m
  rw [countP_eq_card_filter_range]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range, IsMeeting, Finset.mem_singleton]

lemma inducedEdges_eq_card_filter (G : Multigraph) (S : Finset ℕ) :
    G.inducedEdges S = ((Finset.range G.m).filter fun j => G.IsInside S j).card := by
  unfold inducedEdges Multigraph.m
  exact countP_eq_card_filter_range G.edges _

private lemma sum_countP_edges (V' : Finset ℕ) (es : List (ℕ × ℕ))
    (hV : ∀ e ∈ es, e.1 ∈ V' ∧ e.2 ∈ V' ∧ e.1 ≠ e.2) :
    ∑ v ∈ V', es.countP (fun e => decide (e.1 = v ∨ e.2 = v)) = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e t ih =>
    have he := hV e (by simp)
    have ht : ∀ e' ∈ t, e'.1 ∈ V' ∧ e'.2 ∈ V' ∧ e'.1 ≠ e'.2 := fun e' h => hV e' (by simp [h])
    simp only [List.countP_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih ht]
    have h1 : ∑ v ∈ V', (if decide (e.1 = v ∨ e.2 = v) = true then 1 else 0) = 2 := by
      have hfilt : V'.filter (fun v => e.1 = v ∨ e.2 = v) = {e.1, e.2} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨he.1, Or.inl rfl⟩
          · exact ⟨he.2.1, Or.inr rfl⟩
      simp only [decide_eq_true_eq]
      rw [← Finset.sum_filter, hfilt]
      simp [Finset.card_pair he.2.2]
    omega

/-- Handshaking lemma for edges inside a vertex set `V'`. -/
lemma sum_degree_eq_two_mul_m_of_inside {G : Multigraph} {V' : Finset ℕ}
    (hV : ∀ e ∈ G.edges, e.1 ∈ V' ∧ e.2 ∈ V' ∧ e.1 ≠ e.2) :
    ∑ v ∈ V', G.degree v = 2 * G.m :=
  sum_countP_edges V' G.edges hV

/-- Handshaking lemma: `∑_{v < n} deg_G(v) = 2m`. -/
lemma sum_degree_eq_two_mul_m {G : Multigraph} (hG : G.IsValid) :
    ∑ v ∈ Finset.range G.n, G.degree v = 2 * G.m :=
  sum_degree_eq_two_mul_m_of_inside fun e he => by
    have h := hG e he
    exact ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2.1, h.2.2⟩

lemma isColoring_mono {G : Multigraph} {k k' : ℕ} {c : ℕ → ℕ}
    (hc : G.IsColoring k c) (hk : k ≤ k') : G.IsColoring k' c := by
  refine ⟨⟨fun j hj => le_trans (hc.1.1 j hj) hk, fun i hi1 hik' => ?_⟩, hc.2⟩
  by_cases hik : i ≤ k
  · exact hc.1.2 i hi1 hik
  · intro u steps ⟨hw, hcard, _⟩
    cases hw with
    | nil => simp at hcard
    | cons hci hj _ =>
      have hle := hc.1.1 _ hj.lt_m
      have : _ = i := hci
      omega

/-- Giving each edge `j` its own color `j + 1` is a complete coloring with `k` colors whenever
`G.m ≤ k`. -/
lemma isColoring_of_m_le (G : Multigraph) {k : ℕ} (hk : G.m ≤ k) :
    G.IsColoring k (fun j => j + 1) := by
  refine ⟨⟨fun j hj => ?_, fun i hi1 _ => ?_⟩, fun j _ => Nat.succ_ne_zero j⟩
  · dsimp only; omega
  · have hset : {j : ℕ | j + 1 = i} = {i - 1} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    rw [hset]
    exact Multigraph.isForest_singleton G (i - 1)

/-- Any `k` forests cover at most `k(|S| - 1)` edges inside any nonempty `S` (Section 2). -/
lemma isColoring_inducedEdges_le {G : Multigraph} (hG : G.IsValid) {k : ℕ} {c : ℕ → ℕ}
    (hc : G.IsColoring k c) {S : Finset ℕ} (hS : S.Nonempty) :
    G.inducedEdges S ≤ k * (S.card - 1) := by
  have heq : G.inducedEdges S = G.coloredInside c S := by
    rw [inducedEdges_eq_card_filter]
    unfold coloredInside
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hj, hin⟩ => ⟨hj, hc.2 j hj, hin⟩, fun ⟨hj, _, hin⟩ => ⟨hj, hin⟩⟩
  rw [heq]
  exact Multigraph.coloredInside_le hG hc.1 hS

/-- A violating set for `k` proves that no complete coloring with `k` colors exists. -/
lemma not_isColoring_of_isViolatingSet {G : Multigraph} (hG : G.IsValid) {k : ℕ} {S : Finset ℕ}
    (hS : G.IsViolatingSet k S) : ¬ ∃ c, G.IsColoring k c := by
  rintro ⟨c, hc⟩
  have hcard : 2 ≤ S.card := hS.2.1
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact absurd hS.2.2 (not_lt.mpr (isColoring_inducedEdges_le hG hc hne))

/-- A violating set for `k` implies `k < G.arboricity`. -/
lemma arboricity_gt_of_isViolatingSet {G : Multigraph} (hG : G.IsValid) {k : ℕ} {S : Finset ℕ}
    (hS : G.IsViolatingSet k S) : k < G.arboricity := by
  have hne : {r | ∃ c, G.IsColoring r c}.Nonempty :=
    ⟨G.m, fun j => j + 1, isColoring_of_m_le G le_rfl⟩
  have hmem : ∃ c, G.IsColoring G.arboricity c := Nat.sInf_mem hne
  by_contra hle
  obtain ⟨c, hc⟩ := hmem
  exact not_isColoring_of_isViolatingSet hG hS ⟨c, isColoring_mono hc (Nat.le_of_not_lt hle)⟩

end Arboricity.Full
