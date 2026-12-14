module

public import Arboricity.Statement.Flow
public import MinCostFlow.Statement.Problem
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Translating flow networks to instances of `MinCostFlow`

This file translates flow networks of `Arboricity/Statement/Flow.lean` (`Arboricity.Network`) into
instances of `MinCostFlow/Statement/Problem.lean` (`MinCostFlow.Instance`), proves that feasible
and minimum-cost flows correspond, and relates the two encodings and their word sizes.

* `toInstance`: turns a network `N` into a `MinCostFlow.Instance` with `n = N.nodes`,
  `demand = N.supply`, and for each arc `a` an edge with lower capacity `0`, upper capacity
  `a.capacity`, and cost `a.cost`. The sign convention of `MinCostFlow.Instance.Routes` (`+1` at
  the tail, `-1` at the head) agrees with `Network.netOutflow`.
* `isFlow_iff_toInstance_isFeasible`, `cost_eq_toInstance_cost`, `isCorrectAnswer_gives_minCostFlow`:
  an integral minimum-cost flow returned by `MinCostFlow.Instance.IsCorrectAnswer` for a feasible
  network gives a nonnegative integral minimum-cost flow of `N` with values bounded by arc
  capacities.
* `wordSize_room`: at host word size `wordSize (3 * c + 4) N.encode`, the input encoding, the
  translated encoding, the base `2 ^ limbWidth`, and the runner workspace `2 ^ (w' + 1)` all fit
  below `2 ^ w`.
* Tight linear/log bounds on `bitLength`, `encode.length`, and digit counts when
  `N.IsFlowNetwork`, `1 ≤ N.arcs.length`, and `N.maxAbs ≤ (N.arcs.length + 1) ^ 2`.
-/

@[expose] public section

namespace Arboricity.Cited

open WordRAM

/-! ## Network to `MinCostFlow.Instance` -/

/-- The words of an arc in `Network.encode`: tail, head, capacity, and two-word cost. -/
def arcWords (a : Arc) : List ℕ :=
  a.tail :: a.head :: a.capacity :: Network.encodeInt a.cost

/-- The contribution of an arc of `N` to `(toInstance N).bitLength`. -/
def arcBits (a : Arc) : ℕ :=
  Nat.log 2 a.tail + Nat.log 2 a.head + Nat.log 2 a.capacity + Nat.log 2 a.cost.natAbs + 10

/-- The contribution of a supply value to `(toInstance N).bitLength`. -/
def supplyBits (z : ℤ) : ℕ :=
  Nat.log 2 z.natAbs + 2

/-- The words of an arc of `N` in `(toInstance N).encode` at limb width `k`: tail, head, lower
capacity `0` (`[0, 0]`), upper capacity, and cost. -/
def edgeEncode (k : ℕ) (a : Arc) : List ℕ :=
  a.tail :: a.head :: 0 :: 0 ::
    (MinCostFlow.encodeInt k (a.capacity : ℤ) ++ MinCostFlow.encodeInt k a.cost)

/-- The `MinCostFlow.Instance` corresponding to a flow network `N`: same node count and supplies
as demands, and each arc becomes an edge with lower capacity `0`, upper capacity `a.capacity`,
and cost `a.cost`. -/
def toInstance (N : Network) : MinCostFlow.Instance where
  n := N.nodes
  edges := N.arcs.map fun a => ⟨a.tail, a.head, 0, (a.capacity : ℤ), a.cost⟩
  demand := N.supply

theorem toInstance_n (N : Network) : (toInstance N).n = N.nodes := rfl

theorem toInstance_m (N : Network) : (toInstance N).m = N.arcs.length := by
  simp [toInstance, MinCostFlow.Instance.m]

theorem toInstance_edge (N : Network) (j : Fin (toInstance N).m) :
    (toInstance N).edge j =
      ⟨(N.arcs[j.1]'(toInstance_m N ▸ j.2)).tail,
       (N.arcs[j.1]'(toInstance_m N ▸ j.2)).head,
       0,
       ((N.arcs[j.1]'(toInstance_m N ▸ j.2)).capacity : ℤ),
       (N.arcs[j.1]'(toInstance_m N ▸ j.2)).cost⟩ := by
  simp [MinCostFlow.Instance.edge, toInstance]

theorem toInstance_d (N : Network) {v : ℕ} (hv : v < N.nodes) :
    (toInstance N).d v = N.supply[v]'hv := by
  exact List.getD_eq_getElem N.supply 0 (show v < N.supply.length from hv)

theorem toInstance_isValid {N : Network} (h : N.IsFlowNetwork) : (toInstance N).IsValid := by
  refine ⟨?_, rfl⟩
  intro e he
  simp only [toInstance, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact h.1 a ha

/-- A flow network has no isolated nodes, so the number of nodes is at most twice the number of
arcs. -/
theorem nodes_le_two_mul_arcs {N : Network} (h : N.IsFlowNetwork) :
    N.nodes ≤ 2 * N.arcs.length := by
  let endpoints : List ℕ := N.arcs.flatMap fun a => [a.tail, a.head]
  have hsub : Finset.range N.nodes ⊆ endpoints.toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨a, ha, hinc⟩ := h.2 v hv
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨a, ha, ?_⟩
    rcases hinc with rfl | rfl <;> simp
  have hcard : N.nodes ≤ endpoints.toFinset.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hlen : endpoints.length = 2 * N.arcs.length := by
    dsimp only [endpoints]
    induction N.arcs with
    | nil => simp
    | cons a as ih => simp [ih]; omega
  exact hcard.trans ((List.toFinset_card_le endpoints).trans hlen.le)

/-! ## Correspondence of flows and minimum-cost flows -/

/-- `N.netOutflow g v` equals the incidence sum `∑_j (b_{e_j})_v * g_j` of `toInstance N`. -/
theorem netOutflow_eq_sum_b (N : Network) (g : ℕ → ℝ) (v : ℕ) :
    N.netOutflow g v = ∑ j : Fin (toInstance N).m, ((toInstance N).edge j).b v * g j.1 := by
  unfold Network.netOutflow
  rw [← Fin.sum_univ_eq_sum_range (n := N.arcs.length)]
  have hm : (toInstance N).m = N.arcs.length := toInstance_m N
  symm
  refine Finset.sum_equiv (finCongr hm) (by simp) ?_
  intro j _
  have hj : j.1 < N.arcs.length := hm ▸ j.2
  rw [toInstance_edge]
  simp only [MinCostFlow.Edge.b, finCongr_apply, Fin.val_cast, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq, eq_comm (a := v)]
  split_ifs <;> ring

/-- A real function `g : ℕ → ℝ` is a flow of `N` iff its restriction to `Fin (toInstance N).m` is
feasible in `toInstance N`. -/
theorem isFlow_iff_toInstance_isFeasible (N : Network) (g : ℕ → ℝ) :
    N.IsFlow g ↔ (toInstance N).IsFeasible (fun j => g j.1) := by
  constructor
  · rintro ⟨hcap, hsup⟩
    refine ⟨?_, ?_⟩
    · intro v
      have hv : v.1 < N.nodes := v.2
      rw [← netOutflow_eq_sum_b, hsup v.1 hv, toInstance_d N hv]
    · intro j
      have hj : j.1 < N.arcs.length := toInstance_m N ▸ j.2
      rw [toInstance_edge]
      simpa using hcap j.1 hj
  · rintro ⟨hroutes, hcap⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      have h := hcap ⟨j, (toInstance_m N).symm ▸ hj⟩
      rw [toInstance_edge] at h
      simpa using h
    · intro v hv
      have h := hroutes ⟨v, hv⟩
      rw [← netOutflow_eq_sum_b, toInstance_d N hv] at h
      exact h

/-- `N.cost g` equals `(toInstance N).cost (fun j => g j.1)`. -/
theorem cost_eq_toInstance_cost (N : Network) (g : ℕ → ℝ) :
    N.cost g = (toInstance N).cost (fun j => g j.1) := by
  unfold Network.cost MinCostFlow.Instance.cost
  rw [← Fin.sum_univ_eq_sum_range (n := N.arcs.length)]
  have hm : (toInstance N).m = N.arcs.length := toInstance_m N
  symm
  refine Finset.sum_equiv (finCongr hm) (by simp) ?_
  intro j _
  have hj : j.1 < N.arcs.length := hm ▸ j.2
  rw [toInstance_edge]
  simp only [finCongr_apply, Fin.val_cast, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some]
  ring

/-- A correct answer of `toInstance N` for a feasible network `N` yields a nonnegative integral
minimum-cost flow of `N`, bounded by arc capacities, whose limb encoding is `out`. -/
theorem isCorrectAnswer_gives_minCostFlow {N : Network} (hfeas : N.IsFeasible)
    {out : List ℕ} (hans : (toInstance N).IsCorrectAnswer out) :
    ∃ f : Fin N.arcs.length → ℕ,
      N.IsMinCostFlow (fun j => if h : j < N.arcs.length then f ⟨j, h⟩ else 0) ∧
      (∀ j : Fin N.arcs.length, f j ≤ N.arcs[j.1].capacity) ∧
      out = 1 :: (List.finRange N.arcs.length).flatMap fun j =>
        MinCostFlow.encodeInt (toInstance N).limbWidth (f j : ℤ) := by
  rcases hans with ⟨_, hno⟩ | ⟨fZ, hmin, hout⟩
  · obtain ⟨g, hg⟩ := hfeas
    exact absurd ((isFlow_iff_toInstance_isFeasible N g).mp hg) (hno _)
  · have hf_bounds : ∀ j : Fin (toInstance N).m,
        0 ≤ fZ j ∧ (fZ j).natAbs ≤ (N.arcs[j.1]'(toInstance_m N ▸ j.2)).capacity := by
      intro j
      have h := hmin.1.2 j
      rw [toInstance_edge] at h
      dsimp only at h
      have h0 : (0 : ℤ) ≤ fZ j := by exact_mod_cast h.1
      have hcap : fZ j ≤ ((N.arcs[j.1]'(toInstance_m N ▸ j.2)).capacity : ℤ) := by
        exact_mod_cast h.2
      exact ⟨h0, by omega⟩
    let f : Fin N.arcs.length → ℕ := fun j => (fZ ⟨j.1, (toInstance_m N).symm ▸ j.2⟩).natAbs
    let fExt : ℕ → ℕ := fun j => if h : j < N.arcs.length then f ⟨j, h⟩ else 0
    have hf_eq : ∀ j : Fin (toInstance N).m, (fExt j.1 : ℝ) = (fZ j : ℝ) := by
      intro j
      have hj : j.1 < N.arcs.length := toInstance_m N ▸ j.2
      have h0 : 0 ≤ fZ j := (hf_bounds j).1
      have hfval : f ⟨j.1, hj⟩ = (fZ j).natAbs := rfl
      simp only [fExt, hj, ↓reduceDIte, hfval]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0]
    refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [isFlow_iff_toInstance_isFeasible]
      convert hmin.1 using 1
      funext j
      exact hf_eq j
    · intro g hg
      rw [cost_eq_toInstance_cost, cost_eq_toInstance_cost]
      have hfeq : (fun j : Fin (toInstance N).m => (fExt j.1 : ℝ)) = fun j => (fZ j : ℝ) :=
        funext hf_eq
      rw [hfeq]
      exact hmin.2 (fun j => g j.1) ((isFlow_iff_toInstance_isFeasible N g).mp hg)
    · intro j
      exact (hf_bounds ⟨j.1, (toInstance_m N).symm ▸ j.2⟩).2
    · rw [hout]
      congr 1
      have hm : (toInstance N).m = N.arcs.length := toInstance_m N
      have hfin : (List.finRange (toInstance N).m).map
          (fun j => MinCostFlow.encodeInt (toInstance N).limbWidth (fZ j)) =
          (List.finRange N.arcs.length).map
          (fun j => MinCostFlow.encodeInt (toInstance N).limbWidth (f j : ℤ)) := by
        refine List.ext_getElem (by simp [hm]) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_finRange]
        have hi' : i < N.arcs.length := by simpa [hm] using hi
        have h0 : 0 ≤ fZ ⟨i, hm.symm ▸ hi'⟩ := (hf_bounds ⟨i, hm.symm ▸ hi'⟩).1
        congr 1
        dsimp only [f]
        exact (Int.natAbs_of_nonneg h0).symm
      simpa only [List.flatMap] using congrArg List.flatten hfin

/-! ## Encoding structure and lengths -/

theorem encode_eq (N : Network) :
    N.encode = N.nodes :: N.arcs.length ::
      (N.arcs.flatMap arcWords ++ N.supply.flatMap Network.encodeInt) :=
  rfl

theorem length_flatMap_arcWords (as : List Arc) :
    (as.flatMap arcWords).length = 5 * as.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [arcWords, Network.encodeInt, ih]; omega

theorem length_flatMap_encodeInt (ds : List ℤ) :
    (ds.flatMap Network.encodeInt).length = 2 * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Network.encodeInt, ih]; omega

theorem length_encode (N : Network) :
    N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := by
  rw [encode_eq]
  simp only [List.length_cons, List.length_append, length_flatMap_arcWords,
    length_flatMap_encodeInt, Network.nodes]
  omega

/-- Indexing into `as.flatMap arcWords` at offset `5 * j + r` (`r < 5`). -/
theorem getElem_flatMap_arcWords (as : List Arc) {j r : ℕ} (hj : j < as.length) (hr : r < 5) :
    (as.flatMap arcWords)[5 * j + r]'(by rw [length_flatMap_arcWords]; omega) =
      (arcWords (as[j]'hj))[r]'(by simp [arcWords, Network.encodeInt]; omega) := by
  induction as generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    simp only [List.flatMap_cons]
    have hlen : (arcWords a).length = 5 := by simp [arcWords, Network.encodeInt]
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      have hidx : 5 * (j + 1) + r - (arcWords a).length = 5 * j + r := by omega
      simp only [hidx]
      exact ih (by simpa using hj)

/-- Indexing into `ds.flatMap Network.encodeInt` at offset `2 * v + r` (`r < 2`). -/
theorem getElem_flatMap_encodeInt (ds : List ℤ) {v r : ℕ} (hv : v < ds.length) (hr : r < 2) :
    (ds.flatMap Network.encodeInt)[2 * v + r]'(by rw [length_flatMap_encodeInt]; omega) =
      (Network.encodeInt (ds[v]'hv))[r]'(by simp [Network.encodeInt]; omega) := by
  induction ds generalizing v with
  | nil => simp at hv
  | cons d ds ih =>
    simp only [List.flatMap_cons]
    have hlen : (Network.encodeInt d).length = 2 := by simp [Network.encodeInt]
    cases v with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ v =>
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      have hidx : 2 * (v + 1) + r - (Network.encodeInt d).length = 2 * v + r := by omega
      simp only [hidx]
      exact ih (by simpa using hv)

theorem toInstance_bitLength_eq (N : Network) :
    (toInstance N).bitLength =
      (Nat.log 2 N.nodes + 2) + (Nat.log 2 N.arcs.length + 2) +
        (N.arcs.map arcBits).sum + (N.supply.map supplyBits).sum := by
  rw [MinCostFlow.Instance.bitLength, toInstance_n, toInstance_m]
  simp only [toInstance, MinCostFlow.intBits, List.map_map, Int.natAbs_natCast]
  congr 2
  · congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, MinCostFlow.Edge.bits, MinCostFlow.intBits, Int.natAbs_natCast,
      Int.natAbs_zero, Nat.log_zero_right, arcBits]
    omega

theorem four_le_toInstance_bitLength (N : Network) : 4 ≤ (toInstance N).bitLength := by
  rw [toInstance_bitLength_eq]
  omega

theorem three_le_toInstance_limbWidth (N : Network) : 3 ≤ (toInstance N).limbWidth := by
  unfold MinCostFlow.Instance.limbWidth
  have h4 : 2 ^ 2 ≤ (toInstance N).bitLength := by
    have := four_le_toInstance_bitLength N; omega
  have hlog : 2 ≤ Nat.log 2 (toInstance N).bitLength := Nat.le_log_of_pow_le (by norm_num) h4
  omega

theorem toInstance_encode_eq (N : Network) :
    (toInstance N).encode = (toInstance N).limbWidth :: N.nodes :: N.arcs.length ::
      (N.arcs.flatMap (edgeEncode (toInstance N).limbWidth) ++
        N.supply.flatMap (MinCostFlow.encodeInt (toInstance N).limbWidth)) := by
  simp only [MinCostFlow.Instance.encode, toInstance_n, toInstance_m]
  congr 3
  simp only [toInstance, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro a _
  simp [MinCostFlow.Edge.encode, edgeEncode, MinCostFlow.encodeInt]

/-! ## Parameter bounds (`maxCapacity`, `maxCost`, `maxAbs`) -/

private theorem foldr_max_le_of_forall :
    ∀ (l : List ℕ) (M : ℕ), (∀ v ∈ l, v ≤ M) → l.foldr max 0 ≤ M
  | [], _, _ => by simp
  | x :: xs, M, h => by
    simp only [List.foldr_cons]
    exact max_le (h x (List.mem_cons_self ..))
      (foldr_max_le_of_forall xs M fun v hv => h v (List.mem_cons_of_mem _ hv))

private theorem le_foldr_max_of_mem :
    ∀ {l : List ℕ} {v : ℕ}, v ∈ l → v ≤ l.foldr max 0
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => le_trans (le_foldr_max_of_mem h) (le_max_right _ _)

theorem capacity_le_maxAbs {N : Network} {a : Arc} (ha : a ∈ N.arcs) :
    a.capacity ≤ N.maxAbs := by
  unfold Network.maxAbs
  refine le_trans (le_max_left a.capacity a.cost.natAbs) (le_foldr_max_of_mem ?_)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem cost_natAbs_le_maxAbs {N : Network} {a : Arc} (ha : a ∈ N.arcs) :
    a.cost.natAbs ≤ N.maxAbs := by
  unfold Network.maxAbs
  refine le_trans (le_max_right a.capacity a.cost.natAbs) (le_foldr_max_of_mem ?_)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem supply_natAbs_le_maxAbs {N : Network} {z : ℤ} (hz : z ∈ N.supply) :
    z.natAbs ≤ N.maxAbs := by
  unfold Network.maxAbs
  exact le_foldr_max_of_mem (List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩))

theorem toInstance_maxCapacity_le (N : Network) :
    (toInstance N).maxCapacity ≤ N.maxAbs := by
  unfold MinCostFlow.Instance.maxCapacity
  apply foldr_max_le_of_forall
  intro v hv
  rcases List.mem_append.mp hv with h1 | h2
  · simp only [toInstance, List.map_map, List.mem_map] at h1
    obtain ⟨a, ha, rfl⟩ := h1
    simp only [Function.comp_apply, Int.natAbs_zero, Int.natAbs_natCast, Nat.zero_max]
    exact capacity_le_maxAbs ha
  · simp only [toInstance, List.mem_map] at h2
    obtain ⟨z, hz, rfl⟩ := h2
    exact supply_natAbs_le_maxAbs hz

theorem toInstance_maxCost_le (N : Network) :
    (toInstance N).maxCost ≤ N.maxAbs := by
  unfold MinCostFlow.Instance.maxCost
  apply foldr_max_le_of_forall
  intro v hv
  simp only [toInstance, List.map_map, List.mem_map] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  exact cost_natAbs_le_maxAbs ha

/-! ## Digit length and word-size room -/

theorem digits_length_le_log_two_add_one {k x : ℕ} (hk : 1 ≤ k) :
    (Nat.digits (2 ^ k) x).length ≤ Nat.log 2 x + 1 := by
  have hb : 1 < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  rw [Nat.digits_length_le_iff hb]
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hle : 2 ^ (Nat.log 2 x + 1) ≤ (2 ^ k) ^ (Nat.log 2 x + 1) :=
    Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 2) _
  exact lt_of_lt_of_le hlt hle

theorem digits_length_le_intBits {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    (Nat.digits (2 ^ k) z.natAbs).length ≤ Nat.log 2 z.natAbs + 2 :=
  (digits_length_le_log_two_add_one hk).trans (by omega)

theorem log_two_le_self (x : ℕ) : Nat.log 2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : Nat.log 2 x < 2 ^ Nat.log 2 x := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx.ne'
    omega

private theorem mem_encode_le_foldr_max {N : Network} {v : ℕ} (hv : v ∈ N.encode) :
    v ≤ N.encode.foldr max 0 :=
  le_foldr_max_of_mem hv

/-- `(toInstance N).bitLength` is bounded by `(N.encode.length + N.encode.foldr max 0 + 2) ^ 2`. -/
theorem toInstance_bitLength_le_sq (N : Network) :
    (toInstance N).bitLength ≤ (N.encode.length + N.encode.foldr max 0 + 2) ^ 2 := by
  set M := N.encode.length + N.encode.foldr max 0 + 2
  have hmem : ∀ v ∈ N.encode, Nat.log 2 v + 2 ≤ M := fun v hv => by
    have h1 := log_two_le_self v
    have h2 := mem_encode_le_foldr_max hv
    omega
  have hn : Nat.log 2 N.nodes + 2 ≤ M := hmem N.nodes (by simp [encode_eq])
  have hm : Nat.log 2 N.arcs.length + 2 ≤ M := hmem N.arcs.length (by simp [encode_eq])
  have harcs : (N.arcs.map arcBits).sum ≤ 5 * N.arcs.length * M := by
    have hle : ∀ a ∈ N.arcs, arcBits a ≤ 5 * M := by
      intro a ha
      have hsub : ∀ v ∈ arcWords a, v ∈ N.encode := fun v hv => by
        rw [encode_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hv⟩)))
      have ht := hmem a.tail (hsub _ (by simp [arcWords]))
      have hh := hmem a.head (hsub _ (by simp [arcWords]))
      have hc := hmem a.capacity (hsub _ (by simp [arcWords]))
      have hk := hmem a.cost.natAbs (hsub _ (by simp [arcWords, Network.encodeInt]))
      unfold arcBits
      omega
    have hsum := List.sum_le_length_nsmul (N.arcs.map arcBits) (5 * M) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hle a ha)
    simpa [List.length_map, smul_eq_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hsum
  have hsup : (N.supply.map supplyBits).sum ≤ N.nodes * M := by
    have hle : ∀ z ∈ N.supply, supplyBits z ≤ M := by
      intro z hz
      have hmemz : z.natAbs ∈ N.encode := by
        rw [encode_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, hz, by simp [Network.encodeInt]⟩)))
      exact hmem z.natAbs hmemz
    have hsum := List.sum_le_length_nsmul (N.supply.map supplyBits) M (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact hle z hz)
    simpa [List.length_map, smul_eq_mul, Network.nodes] using hsum
  rw [toInstance_bitLength_eq]
  have hlen := length_encode N
  calc (Nat.log 2 N.nodes + 2) + (Nat.log 2 N.arcs.length + 2) +
        (N.arcs.map arcBits).sum + (N.supply.map supplyBits).sum
      ≤ M + M + 5 * N.arcs.length * M + N.nodes * M := by omega
    _ = (2 + 5 * N.arcs.length + N.nodes) * M := by ring
    _ ≤ N.encode.length * M := Nat.mul_le_mul_right M (by omega)
    _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
    _ = M ^ 2 := by ring

theorem toInstance_encode_length_le (N : Network) :
    (toInstance N).encode.length ≤
      3 + 8 * N.arcs.length + 2 * N.nodes + (toInstance N).bitLength := by
  have hk : 1 ≤ (toInstance N).limbWidth := by have := three_le_toInstance_limbWidth N; omega
  rw [toInstance_encode_eq, toInstance_bitLength_eq]
  simp only [List.length_cons, List.length_append]
  have harcs : (N.arcs.flatMap (edgeEncode (toInstance N).limbWidth)).length ≤
      8 * N.arcs.length + (N.arcs.map arcBits).sum := by
    induction N.arcs with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons]
      have hcap := digits_length_le_log_two_add_one (x := a.capacity) hk
      have hcost := digits_length_le_log_two_add_one (x := a.cost.natAbs) hk
      simp only [edgeEncode, MinCostFlow.encodeInt, List.length_cons, List.length_append,
        Int.natAbs_natCast, arcBits]
      omega
  have hsup : (N.supply.flatMap (MinCostFlow.encodeInt (toInstance N).limbWidth)).length ≤
      2 * N.nodes + (N.supply.map supplyBits).sum := by
    unfold Network.nodes
    induction N.supply with
    | nil => simp
    | cons z zs ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons, MinCostFlow.encodeInt, supplyBits]
      have hz := digits_length_le_log_two_add_one (x := z.natAbs) hk
      omega
  omega

theorem two_pow_limbWidth_le (N : Network) :
    2 ^ (toInstance N).limbWidth ≤ 2 * (toInstance N).bitLength := by
  unfold MinCostFlow.Instance.limbWidth
  have hpos : (toInstance N).bitLength ≠ 0 := by have := four_le_toInstance_bitLength N; omega
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hpos)

theorem bitLength_lt_two_pow_limbWidth (N : Network) :
    (toInstance N).bitLength < 2 ^ (toInstance N).limbWidth :=
  Nat.lt_pow_succ_log_self (by norm_num) (toInstance N).bitLength

theorem toInstance_foldr_max_le (N : Network) :
    (toInstance N).encode.foldr max 0 ≤ 2 * (N.encode.length + N.encode.foldr max 0 + 2) ^ 2 := by
  set M := N.encode.length + N.encode.foldr max 0 + 2
  have hM4 : 4 ≤ M := by have := length_encode N; omega
  have hM_max : N.encode.foldr max 0 ≤ M := by omega
  have hBL : (toInstance N).bitLength ≤ M ^ 2 := toInstance_bitLength_le_sq N
  have hk : 1 ≤ (toInstance N).limbWidth := by have := three_le_toInstance_limbWidth N; omega
  have hb : 1 < 2 ^ (toInstance N).limbWidth := one_lt_pow₀ (by norm_num) (by omega)
  have hpow : 2 ^ (toInstance N).limbWidth ≤ 2 * M ^ 2 :=
    (two_pow_limbWidth_le N).trans (Nat.mul_le_mul_left 2 hBL)
  have hmem_enc : ∀ v ∈ N.encode, v ≤ 2 * M ^ 2 := fun v hv => by
    have h1 := mem_encode_le_foldr_max hv
    nlinarith
  have hencInt : ∀ (z : ℤ), z.natAbs ∈ N.encode →
      ∀ v ∈ MinCostFlow.encodeInt (toInstance N).limbWidth z, v ≤ 2 * M ^ 2 := by
    intro z hz v hv
    simp only [MinCostFlow.encodeInt, List.mem_cons] at hv
    rcases hv with rfl | rfl | hd
    · split_ifs <;> nlinarith
    · have h1 := digits_length_le_log_two_add_one (x := z.natAbs) hk
      have h2 := log_two_le_self z.natAbs
      have h3 := mem_encode_le_foldr_max hz
      nlinarith
    · have hlt : v < 2 ^ (toInstance N).limbWidth := Nat.digits_lt_base hb hd
      omega
  rw [toInstance_encode_eq]
  apply foldr_max_le_of_forall
  intro v hv
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hv
  rcases hv with rfl | rfl | rfl | ⟨a, ha, hv⟩ | ⟨z, hz, hv⟩
  · have h1 : (toInstance N).limbWidth ≤ 2 ^ (toInstance N).limbWidth := Nat.lt_two_pow_self.le
    omega
  · exact hmem_enc N.nodes (by simp [encode_eq])
  · exact hmem_enc N.arcs.length (by simp [encode_eq])
  · have hsub : ∀ u ∈ arcWords a, u ∈ N.encode := fun u hu => by
      rw [encode_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hu⟩)))
    simp only [edgeEncode, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | rfl | rfl | rfl | hcap | hcost
    · exact hmem_enc a.tail (hsub _ (by simp [arcWords]))
    · exact hmem_enc a.head (hsub _ (by simp [arcWords]))
    · omega
    · omega
    · exact hencInt (a.capacity : ℤ) (by simpa using hsub a.capacity (by simp [arcWords])) v hcap
    · exact hencInt a.cost (hsub a.cost.natAbs (by simp [arcWords, Network.encodeInt])) v hcost
  · have hmemz : z.natAbs ∈ N.encode := by
      rw [encode_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, hz, by simp [Network.encodeInt]⟩)))
    exact hencInt z hmemz v hv

/-- The word size of `(toInstance N).encode` is at most `3 * c` times the bit length of
`N.encode.length + N.encode.foldr max 0 + 2`. -/
theorem wordSize_toInstance_le (c : ℕ) (N : Network) :
    wordSize c (toInstance N).encode ≤
      3 * c * (Nat.log 2 (N.encode.length + N.encode.foldr max 0 + 2) + 1) := by
  set M := N.encode.length + N.encode.foldr max 0 + 2
  set x := Nat.log 2 M
  have hM4 : 4 ≤ M := by have := length_encode N; omega
  have hx2 : 2 ≤ x := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hY : M < 2 ^ (x + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hBL : (toInstance N).bitLength ≤ M ^ 2 := toInstance_bitLength_le_sq N
  have hL := toInstance_encode_length_le N
  have hF : (toInstance N).encode.foldr max 0 ≤ 2 * M ^ 2 := toInstance_foldr_max_le N
  have hlen := length_encode N
  have hsum : (toInstance N).encode.length + (toInstance N).encode.foldr max 0 + 2 ≤ 4 * M ^ 2 := by
    have h1 : 3 + 8 * N.arcs.length + 2 * N.nodes ≤ 2 * M := by omega
    nlinarith
  have hlt : (toInstance N).encode.length + (toInstance N).encode.foldr max 0 + 2 <
      2 ^ (2 * (x + 1) + 2) := by
    have hsq : M ^ 2 < (2 ^ (x + 1)) ^ 2 := Nat.pow_lt_pow_left hY (by norm_num)
    have hpow : 4 * (2 ^ (x + 1)) ^ 2 = 2 ^ (2 * (x + 1) + 2) := by
      rw [← pow_mul, show 2 ^ (2 * (x + 1) + 2) = 2 ^ 2 * 2 ^ ((x + 1) * 2) by
        rw [← pow_add]; congr 1; ring]
      ring
    omega
  have hlog : Nat.log 2 ((toInstance N).encode.length + (toInstance N).encode.foldr max 0 + 2) <
      2 * (x + 1) + 2 :=
    Nat.log_lt_of_lt_pow (by omega) hlt
  unfold wordSize
  have hmul : c * (Nat.log 2 ((toInstance N).encode.length + (toInstance N).encode.foldr max 0 + 2) + 1) ≤
      c * (3 * (x + 1)) := Nat.mul_le_mul_left c (by omega)
  linarith

/-- At host word size `wordSize (3 * c + 4) N.encode` (with `1 ≤ c`), there is enough room for
`N.encode`, `(toInstance N).encode`, the runner workspace `2 ^ (w' + 1)`, the base `2 ^ limbWidth`,
`bitLength`, and small constants. -/
theorem wordSize_room {c : ℕ} (hc : 1 ≤ c) (N : Network) :
    let w := wordSize (3 * c + 4) N.encode
    N.encode.length + (toInstance N).encode.length +
        2 ^ (wordSize c (toInstance N).encode + 1) + 2 ≤ 2 ^ w ∧
      2 ^ (toInstance N).limbWidth < 2 ^ w ∧
      (toInstance N).bitLength < 2 ^ w ∧
      16 < 2 ^ w := by
  intro w
  set M := N.encode.length + N.encode.foldr max 0 + 2
  set x := Nat.log 2 M
  set Y := 2 ^ (x + 1)
  have hM4 : 4 ≤ M := by have := length_encode N; omega
  have hx2 : 2 ≤ x := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hMY : M < Y := Nat.lt_pow_succ_log_self (by norm_num) M
  have hY8 : 8 ≤ Y := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw_eq : 2 ^ w = Y ^ (3 * c + 1) * Y ^ 3 := by
    change 2 ^ ((3 * c + 4) * (x + 1)) = (2 ^ (x + 1)) ^ (3 * c + 1) * (2 ^ (x + 1)) ^ 3
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have hw' : wordSize c (toInstance N).encode ≤ 3 * c * (x + 1) := wordSize_toInstance_le c N
  have hpow' : 2 ^ (wordSize c (toInstance N).encode + 1) ≤ Y ^ (3 * c + 1) := by
    calc 2 ^ (wordSize c (toInstance N).encode + 1)
        ≤ 2 ^ (3 * c * (x + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * Y ^ (3 * c) := by
          rw [Nat.pow_succ, Nat.mul_comm, ← pow_mul]
          congr 2; ring
      _ ≤ Y * Y ^ (3 * c) := Nat.mul_le_mul_right _ (by omega)
      _ = Y ^ (3 * c + 1) := by rw [pow_succ, Nat.mul_comm]
  have hY2_le : Y ^ 2 ≤ Y ^ (3 * c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hY3 : 512 ≤ Y ^ 3 := by
    calc 512 = 8 ^ 3 := by norm_num
      _ ≤ Y ^ 3 := Nat.pow_le_pow_left hY8 3
  have hBL : (toInstance N).bitLength ≤ M ^ 2 := toInstance_bitLength_le_sq N
  have hL := toInstance_encode_length_le N
  have hlen := length_encode N
  have hM2_le : M ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hMY.le 2
  have hL_bound : N.encode.length + (toInstance N).encode.length + 2 ≤ 4 * Y ^ 2 := by
    have h1 : N.encode.length + (3 + 8 * N.arcs.length + 2 * N.nodes) + 2 ≤ 3 * M := by omega
    nlinarith
  have hbase_bound : 2 ^ (toInstance N).limbWidth ≤ 2 * Y ^ 2 := by
    have h1 := two_pow_limbWidth_le N
    nlinarith
  rw [hw_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## Tight bounds for polynomially bounded flow networks -/

/-- When `N` has `a ≥ 1` arcs and `x ≤ (a + 1) ^ 2`, `x` takes at most `2` limbs in base
`2 ^ (toInstance N).limbWidth`. -/
theorem digits_length_le_two {N : Network} (ha : 1 ≤ N.arcs.length) {x : ℕ}
    (hx : x ≤ (N.arcs.length + 1) ^ 2) :
    (Nat.digits (2 ^ (toInstance N).limbWidth) x).length ≤ 2 := by
  have hBL_ge : 10 * N.arcs.length + 4 ≤ (toInstance N).bitLength := by
    rw [toInstance_bitLength_eq]
    have harcs : 10 * N.arcs.length ≤ (N.arcs.map arcBits).sum := by
      induction N.arcs with
      | nil => simp
      | cons a as ih => simp [arcBits]; omega
    omega
  have hbase_gt : N.arcs.length + 1 < 2 ^ (toInstance N).limbWidth := by
    have := bitLength_lt_two_pow_limbWidth N
    omega
  have hlt : x < (2 ^ (toInstance N).limbWidth) ^ 2 :=
    lt_of_le_of_lt hx (Nat.pow_lt_pow_left hbase_gt (by norm_num))
  have hb : 1 < 2 ^ (toInstance N).limbWidth := by omega
  exact (Nat.digits_length_le_iff hb x).mpr hlt

/-- For a flow network with `a ≥ 1` arcs and `N.maxAbs ≤ (a + 1) ^ 2`, the length of
`(toInstance N).encode` is at most `23 * a`. -/
theorem toInstance_encode_length_le_linear {N : Network} (hfn : N.IsFlowNetwork)
    (ha : 1 ≤ N.arcs.length) (hmax : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    (toInstance N).encode.length ≤ 23 * N.arcs.length := by
  have hn : N.nodes ≤ 2 * N.arcs.length := nodes_le_two_mul_arcs hfn
  rw [toInstance_encode_eq]
  simp only [List.length_cons, List.length_append]
  have harcs : (N.arcs.flatMap (edgeEncode (toInstance N).limbWidth)).length ≤ 12 * N.arcs.length := by
    have hbound : ∀ a ∈ N.arcs, (edgeEncode (toInstance N).limbWidth a).length ≤ 12 := by
      intro a hmem
      simp only [edgeEncode, MinCostFlow.encodeInt, List.length_cons, List.length_append,
        Int.natAbs_natCast]
      have h1 := digits_length_le_two ha ((capacity_le_maxAbs hmem).trans hmax)
      have h2 := digits_length_le_two ha ((cost_natAbs_le_maxAbs hmem).trans hmax)
      omega
    have hsum : ∀ (l : List Arc), (∀ a ∈ l, (edgeEncode (toInstance N).limbWidth a).length ≤ 12) →
        (l.flatMap (edgeEncode (toInstance N).limbWidth)).length ≤ 12 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hl a (List.mem_cons_self ..)
        have h2 := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
        omega
    exact hsum N.arcs hbound
  have hsup : (N.supply.flatMap (MinCostFlow.encodeInt (toInstance N).limbWidth)).length ≤
      4 * N.nodes := by
    unfold Network.nodes
    have hbound : ∀ z ∈ N.supply, (MinCostFlow.encodeInt (toInstance N).limbWidth z).length ≤ 4 := by
      intro z hmem
      simp only [MinCostFlow.encodeInt, List.length_cons]
      have h1 := digits_length_le_two ha ((supply_natAbs_le_maxAbs hmem).trans hmax)
      omega
    have hsum : ∀ (l : List ℤ),
        (∀ z ∈ l, (MinCostFlow.encodeInt (toInstance N).limbWidth z).length ≤ 4) →
        (l.flatMap (MinCostFlow.encodeInt (toInstance N).limbWidth)).length ≤ 4 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons z zs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hl z (List.mem_cons_self ..)
        have h2 := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
        omega
    exact hsum N.supply hbound
  omega

/-- For a flow network with `a ≥ 1` arcs and `N.maxAbs ≤ (a + 1) ^ 2`, `(toInstance N).bitLength`
is `O(a * log((a + 1) ^ 2 + 2))`. -/
theorem toInstance_bitLength_le_arcs_log {N : Network} (hfn : N.IsFlowNetwork)
    (ha : 1 ≤ N.arcs.length) (hmax : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    (toInstance N).bitLength ≤ 16 * N.arcs.length * (Nat.log 2 ((N.arcs.length + 1) ^ 2) + 2) := by
  set B := Nat.log 2 ((N.arcs.length + 1) ^ 2) + 2
  have hn : N.nodes ≤ 2 * N.arcs.length := nodes_le_two_mul_arcs hfn
  have h2a : 2 * N.arcs.length ≤ (N.arcs.length + 1) ^ 2 := by nlinarith
  have hlog_le : ∀ x ≤ (N.arcs.length + 1) ^ 2, Nat.log 2 x + 2 ≤ B := fun x hx => by
    have := Nat.log_mono_right (b := 2) hx
    omega
  rw [toInstance_bitLength_eq]
  have hnB : Nat.log 2 N.nodes + 2 ≤ B := hlog_le N.nodes (by omega)
  have hmB : Nat.log 2 N.arcs.length + 2 ≤ B := hlog_le N.arcs.length (by omega)
  have harcs : (N.arcs.map arcBits).sum ≤ 5 * N.arcs.length * B := by
    have hle : ∀ a ∈ N.arcs, arcBits a ≤ 5 * B := by
      intro a hmem
      have hth := hfn.1 a hmem
      have ht := hlog_le a.tail (by omega)
      have hh := hlog_le a.head (by omega)
      have hc := hlog_le a.capacity ((capacity_le_maxAbs hmem).trans hmax)
      have hk := hlog_le a.cost.natAbs ((cost_natAbs_le_maxAbs hmem).trans hmax)
      unfold arcBits
      omega
    have hsum := List.sum_le_length_nsmul (N.arcs.map arcBits) (5 * B) (by
      intro x hx
      obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hx
      exact hle a hmem)
    simpa [List.length_map, smul_eq_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hsum
  have hsup : (N.supply.map supplyBits).sum ≤ N.nodes * B := by
    have hle : ∀ z ∈ N.supply, supplyBits z ≤ B := fun z hmem =>
      hlog_le z.natAbs ((supply_natAbs_le_maxAbs hmem).trans hmax)
    have hsum := List.sum_le_length_nsmul (N.supply.map supplyBits) B (by
      intro x hx
      obtain ⟨z, hmem, rfl⟩ := List.mem_map.mp hx
      exact hle z hmem)
    simpa [List.length_map, smul_eq_mul, Network.nodes] using hsum
  have hB2 : 2 ≤ B := by omega
  nlinarith

/-- For a flow network with `a ≥ 1` arcs and `N.maxAbs ≤ (a + 1) ^ 2`, every element of `N.encode`
is at most `(a + 1) ^ 2`. -/
theorem foldr_max_encode_le {N : Network} (hfn : N.IsFlowNetwork) (ha : 1 ≤ N.arcs.length)
    (hmax : N.maxAbs ≤ (N.arcs.length + 1) ^ 2) :
    N.encode.foldr max 0 ≤ (N.arcs.length + 1) ^ 2 := by
  have hn : N.nodes ≤ 2 * N.arcs.length := nodes_le_two_mul_arcs hfn
  have h2a : 2 * N.arcs.length ≤ (N.arcs.length + 1) ^ 2 := by nlinarith
  rw [encode_eq]
  apply foldr_max_le_of_forall
  intro v hv
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hv
  rcases hv with rfl | rfl | ⟨a, hmem, hv⟩ | ⟨z, hmem, hv⟩
  · omega
  · omega
  · have hth := hfn.1 a hmem
    simp only [arcWords, Network.encodeInt, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact (capacity_le_maxAbs hmem).trans hmax
    · split_ifs <;> nlinarith
    · exact (cost_natAbs_le_maxAbs hmem).trans hmax
  · simp only [Network.encodeInt, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · split_ifs <;> nlinarith
    · exact (supply_natAbs_le_maxAbs hmem).trans hmax

end Arboricity.Cited
