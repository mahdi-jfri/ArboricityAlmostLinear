module

public import Arboricity.Choose.ProgColorAdj
import Arboricity.Graph.Walks

/-!
# Pure graph and invariant lemmas for rooting components into `H`

This file proves the mathematical properties of the iterative component-rooting pass used in
Algorithm 1 lines 1–4 (`ReduceDensity`, Section 5.1):

* Characterizations of `progColorAdj G c k` (incidence, symmetry, bounds, total degree `≤ 2 m`).
* Pigeonhole bound: any vertex reaching root `n` via `par` reaches `n` in at most `n` hops
  (`progParReachesRoot_of_exists`).
* Forest orientation (`edges_oriented_of_rooting`): in a forest, any acyclic parent map with
  minimum-vertex component roots orients every edge of the color class (`lemma_2_1`).
* `ColorRootInv` and `ColorRootScanInv`: invariants for scanning neighbors, rooting one component,
  and rooting one color, together with the linear-time potential `(remVerts, remDeg)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Properties of `progColorAdj` and `ProgColorReach` -/

theorem mem_progColorAdj_iff {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ)
    {k ci u w : ℕ} (hci : ci < k) (hu : u < G.n) :
    w ∈ progColorAdj G c k (ci * G.n + u) ↔
      ∃ j < G.m, c j = ci + 1 ∧ G.Joins j u w := by
  rw [progColorAdj_eq_incidentEdges_snd hG c hci hu]
  unfold incidentEdges progColorEdges
  simp only [List.mem_map, List.mem_filterMap, List.mem_range, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨j, w'⟩, ⟨j', hj', hfilt⟩, rfl⟩
    split_ifs at hfilt with hmem
    · cases he : G.edges[j']? with
      | none => simp [he] at hfilt
      | some e =>
        rcases e with ⟨a, b⟩
        simp only [he] at hfilt
        split_ifs at hfilt with hau hbu
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfilt
          obtain ⟨rfl, rfl⟩ := hfilt
          exact ⟨j', hj', hmem.2, Or.inl (by rw [he, hau])⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfilt
          obtain ⟨rfl, rfl⟩ := hfilt
          exact ⟨j', hj', hmem.2, Or.inr (by rw [he, hbu])⟩
  · rintro ⟨j, hj, hcj, hjoins⟩
    refine ⟨(j, w), ⟨j, hj, ?_⟩, rfl⟩
    have hmem : j < G.m ∧ c j = ci + 1 := ⟨hj, hcj⟩
    simp only [hmem, and_self, ↓reduceIte]
    · rcases hjoins with h1 | h2
      · simp [h1]
      · have hne : w ≠ u := by
          have hv := hG (w, u) (List.mem_of_getElem? h2)
          exact hv.2.2
        simp [h2, hne]

theorem mem_progColorAdj_lt {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ)
    {k ci u w : ℕ} (hci : ci < k) (hu : u < G.n)
    (hw : w ∈ progColorAdj G c k (ci * G.n + u)) :
    w < G.n ∧ w ≠ u := by
  rw [mem_progColorAdj_iff hG c hci hu] at hw
  obtain ⟨j, _, _, hjoins⟩ := hw
  rcases hjoins with h1 | h2
  · have hv := hG (u, w) (List.mem_of_getElem? h1)
    exact ⟨hv.2.1, hv.2.2.symm⟩
  · have hv := hG (w, u) (List.mem_of_getElem? h2)
    exact ⟨hv.1, hv.2.2⟩

theorem mem_progColorAdj_symm {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ)
    {k ci u w : ℕ} (hci : ci < k) (hu : u < G.n) (hw : w < G.n) :
    w ∈ progColorAdj G c k (ci * G.n + u) ↔ u ∈ progColorAdj G c k (ci * G.n + w) := by
  rw [mem_progColorAdj_iff hG c hci hu, mem_progColorAdj_iff hG c hci hw]
  constructor <;> (rintro ⟨j, hj, hcj, hjoins⟩; exact ⟨j, hj, hcj, hjoins.symm⟩)

theorem start_progColorAdj_le {G : Multigraph} (hG : G.IsValid) (c : ℕ → ℕ) (k : ℕ) :
    start (progColorAdj G c k) (k * G.n) ≤ 2 * G.m := by
  unfold progColorAdj
  rw [start_adjOf_eq (fun x hx => (progColorDirEdges_bounds hG c k x hx).1)]
  exact progColorDirEdges_length_le G c k

theorem progColorReach_refl (G : Multigraph) (c : ℕ → ℕ) (i u : ℕ) :
    ProgColorReach G c i u u :=
  ⟨[], .nil u⟩

theorem progColorReach_symm {G : Multigraph} {c : ℕ → ℕ} {i u v : ℕ}
    (h : ProgColorReach G c i u v) : ProgColorReach G c i v u := by
  obtain ⟨steps, hwalk⟩ := h
  exact ⟨Multigraph.reverseSteps u steps, hwalk.reverse⟩

theorem progColorReach_trans {G : Multigraph} {c : ℕ → ℕ} {i u v w : ℕ}
    (h1 : ProgColorReach G c i u v) (h2 : ProgColorReach G c i v w) :
    ProgColorReach G c i u w := by
  obtain ⟨s1, hw1⟩ := h1
  obtain ⟨s2, hw2⟩ := h2
  exact ⟨s1 ++ s2, hw1.append hw2⟩

theorem progColorReach_of_mem_adj {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k ci u w : ℕ} (hci : ci < k) (hu : u < G.n)
    (hw : w ∈ progColorAdj G c k (ci * G.n + u)) :
    ProgColorReach G c (ci + 1) u w := by
  rw [mem_progColorAdj_iff hG c hci hu] at hw
  obtain ⟨j, _, hcj, hjoins⟩ := hw
  exact ⟨[(j, w)], .cons hcj hjoins (.nil w)⟩

/-! ### Pigeonhole bound for `ProgParReachesRoot` -/

theorem progParReachesRoot_mono {n : ℕ} {par : List ℕ} {ci : ℕ} {d₁ d₂ v : ℕ}
    (h : ProgParReachesRoot n par ci d₁ v) (hle : d₁ ≤ d₂) :
    ProgParReachesRoot n par ci d₂ v := by
  induction d₁ generalizing d₂ v with
  | zero =>
    have hv : v = n := h
    cases d₂ with
    | zero => exact hv
    | succ d₂ => exact Or.inl hv
  | succ d₁ ih =>
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      rcases h with rfl | ⟨hv, hrest⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hv, ih hrest (by omega)⟩

/-- Iterate `p` `t` times starting from `v`. -/
private def parIter (n : ℕ) (par : List ℕ) (ci : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | t + 1, v => parIter n par ci t (par.getD (ci * n + v) (n + 1))

private theorem parIter_succ_right (n : ℕ) (par : List ℕ) (ci t v : ℕ) :
    parIter n par ci (t + 1) v = par.getD (ci * n + parIter n par ci t v) (n + 1) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih => exact ih _

private theorem reaches_of_parIter_eq {n : ℕ} {par : List ℕ} {ci : ℕ} :
    ∀ (d v : ℕ), (∀ j < d, parIter n par ci j v < n) → parIter n par ci d v = n →
      ProgParReachesRoot n par ci d v
  | 0, _, _, heq => heq
  | d + 1, v, hlt, heq =>
    Or.inr ⟨hlt 0 (by omega), reaches_of_parIter_eq d _ (fun j hj => hlt (j + 1) (by omega)) heq⟩

private theorem exists_exact_parIter {n : ℕ} {par : List ℕ} {ci : ℕ} :
    ∀ {d v : ℕ}, ProgParReachesRoot n par ci d v →
      ∃ t ≤ d, (∀ j < t, parIter n par ci j v < n) ∧ parIter n par ci t v = n
  | 0, v, h => ⟨0, le_rfl, fun _ hj => by omega, h⟩
  | d + 1, v, h => by
    rcases h with rfl | ⟨hv, hrest⟩
    · exact ⟨0, by omega, fun _ hj => by omega, rfl⟩
    · obtain ⟨t, htd, hlt, heq⟩ := exists_exact_parIter hrest
      refine ⟨t + 1, by omega, fun j hj => ?_, heq⟩
      cases j with
      | zero => exact hv
      | succ j => exact hlt j (by omega)

/-- Any vertex that reaches `n` via `par` in some number of steps reaches `n` in at most `n` steps. -/
theorem progParReachesRoot_of_exists {n : ℕ} {par : List ℕ} {ci v : ℕ}
    (hex : ∃ d, ProgParReachesRoot n par ci d v) :
    ProgParReachesRoot n par ci n v := by
  classical
  let d₀ := Nat.find hex
  have hd₀ : ProgParReachesRoot n par ci d₀ v := Nat.find_spec hex
  have hmin : ∀ d < d₀, ¬ ProgParReachesRoot n par ci d v := fun d hd => Nat.find_min hex hd
  obtain ⟨t, htd, hlt, heq⟩ := exists_exact_parIter hd₀
  have hteq : t = d₀ := by
    by_contra hne
    exact hmin t (by omega) (reaches_of_parIter_eq t v hlt heq)
  rw [hteq] at hlt heq
  suffices hd_le : d₀ ≤ n from progParReachesRoot_mono hd₀ hd_le
  by_contra hgt
  push Not at hgt
  -- Map `Fin (n + 1)` into `Fin n` via `j ↦ parIter n par ci j v` and apply pigeonhole
  let f : Fin (n + 1) → Fin n := fun j => ⟨parIter n par ci j.1 v, hlt j.1 (by omega)⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hfeq, hne⟩ := hnotinj
  have hval : parIter n par ci i.1 v = parIter n par ci j.1 v := congrArg Fin.val hfeq
  wlog hij : i.1 < j.1 generalizing i j
  · exact this j i hfeq.symm hne.symm hval.symm (by omega)
  -- Jumping from `i` directly to `j` shortens the path to `n` by `j - i > 0`
  have hiter_shift : ∀ m, parIter n par ci (i.1 + m) v = parIter n par ci (j.1 + m) v := by
    intro m
    induction m with
    | zero => simpa using hval
    | succ m ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, parIter_succ_right, parIter_succ_right, ih]
  let t' := d₀ - (j.1 - i.1)
  have ht'_lt : t' < d₀ := by omega
  have hreach' : ProgParReachesRoot n par ci t' v := by
    apply reaches_of_parIter_eq t' v
    · intro r hr
      by_cases hri : r < i.1
      · exact hlt r (by omega)
      · have h1 : r = i.1 + (r - i.1) := by omega
        rw [h1, hiter_shift]
        exact hlt (j.1 + (r - i.1)) (by omega)
    · have h1 : t' = i.1 + (d₀ - j.1) := by omega
      have h2 : j.1 + (d₀ - j.1) = d₀ := by omega
      rw [h1, hiter_shift, h2, heq]
  exact hmin t' ht'_lt hreach'

/-! ### Forest orientation from `par_reaches` and `root_min` -/

private theorem walk_to_root_in_par {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci : ℕ}
    (hci : ci < k) {par : List ℕ}
    (hpar_le : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n)
    (hpar_edge : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) < G.n →
      par.getD (ci * G.n + v) (G.n + 1) ∈ progColorAdj G c k (ci * G.n + v)) :
    let Fp : Set ℕ := {j | c j = ci + 1 ∧ ∃ a < G.n,
      par.getD (ci * G.n + a) (G.n + 1) < G.n ∧ G.Joins j a (par.getD (ci * G.n + a) (G.n + 1))}
    ∀ d v, v < G.n → ProgParReachesRoot G.n par ci d v →
      ∃ r < G.n, par.getD (ci * G.n + r) (G.n + 1) = G.n ∧
        ∃ steps, G.IsWalk Fp v steps r := by
  intro Fp d
  induction d with
  | zero =>
    intro v hv hreach
    have : v = G.n := hreach
    omega
  | succ d ih =>
    intro v hv hreach
    rcases hreach with rfl | ⟨_, hrest⟩
    · omega
    · set p := par.getD (ci * G.n + v) (G.n + 1)
      have hp_le : p ≤ G.n := hpar_le v hv
      by_cases hpn : p = G.n
      · exact ⟨v, hv, hpn, [], .nil v⟩
      · have hp_lt : p < G.n := by omega
        have hadj : p ∈ progColorAdj G c k (ci * G.n + v) := hpar_edge v hv hp_lt
        rw [mem_progColorAdj_iff hG c hci hv] at hadj
        obtain ⟨j, _, hcj, hjoins⟩ := hadj
        obtain ⟨r, hr, hpr, steps, hwalk⟩ := ih p hp_lt hrest
        refine ⟨r, hr, hpr, (j, p) :: steps, .cons ⟨hcj, v, hv, hp_lt, hjoins⟩ hjoins hwalk⟩

/-- In a forest, an acyclic parent map whose roots are component minima orients every edge of the
color class. -/
theorem edges_oriented_of_rooting {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci : ℕ}
    (hpart : G.IsPartialColoring k c) (hci : ci < k) {par : List ℕ}
    (hpar_le : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n)
    (hpar_edge : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) < G.n →
      par.getD (ci * G.n + v) (G.n + 1) ∈ progColorAdj G c k (ci * G.n + v))
    (hpar_reaches : ∀ v < G.n, ProgParReachesRoot G.n par ci G.n v)
    (hroot_min : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) = G.n →
      ∀ u < v, ¬ ProgColorReach G c (ci + 1) u v) :
    ∀ u < G.n, ∀ v ∈ progColorAdj G c k (ci * G.n + u),
      par.getD (ci * G.n + u) (G.n + 1) = v ∨ par.getD (ci * G.n + v) (G.n + 1) = u := by
  intro u hu v hv_adj
  by_contra hneither
  push Not at hneither
  obtain ⟨hpu, hpv⟩ := hneither
  have hv_lt : v < G.n := (mem_progColorAdj_lt hG c hci hu hv_adj).1
  rw [mem_progColorAdj_iff hG c hci hu] at hv_adj
  obtain ⟨e, _, hce, he_joins⟩ := hv_adj
  let Fp : Set ℕ := {j | c j = ci + 1 ∧ ∃ a < G.n,
    par.getD (ci * G.n + a) (G.n + 1) < G.n ∧ G.Joins j a (par.getD (ci * G.n + a) (G.n + 1))}
  have hFp_sub : Fp ⊆ {j | c j = ci + 1} := fun _ hj => hj.1
  obtain ⟨ru, hru_lt, hru_root, su, hwu⟩ :=
    walk_to_root_in_par hG hci hpar_le hpar_edge G.n u hu (hpar_reaches u hu)
  obtain ⟨rv, hrv_lt, hrv_root, sv, hwv⟩ :=
    walk_to_root_in_par hG hci hpar_le hpar_edge G.n v hv_lt (hpar_reaches v hv_lt)
  -- `ru = rv` because both are reachable from each other and satisfy `root_min`
  have hru_eq_rv : ru = rv := by
    have hreach_uv : ProgColorReach G c (ci + 1) u v := ⟨[(e, v)], .cons hce he_joins (.nil v)⟩
    have hreach_ru_rv : ProgColorReach G c (ci + 1) ru rv :=
      progColorReach_trans
        (progColorReach_symm ⟨su, hwu.mono hFp_sub⟩)
        (progColorReach_trans hreach_uv ⟨sv, hwv.mono hFp_sub⟩)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hroot_min rv hrv_lt hrv_root ru hlt hreach_ru_rv
    · exact hroot_min ru hru_lt hru_root rv hgt (progColorReach_symm hreach_ru_rv)
  subst hru_eq_rv
  -- Build a path in `Fp` from `v` to `u`
  have hwalk_vu : G.IsWalk Fp v (sv ++ Multigraph.reverseSteps u su) u :=
    hwv.append hwu.reverse
  obtain ⟨P, hP, _⟩ := hwalk_vu.exists_isPath
  -- `e ∉ Fp` because neither `par[u] = v` nor `par[v] = u`
  have he_not_Fp : e ∉ Fp := by
    rintro ⟨_, a, _, _, hja⟩
    rcases he_joins.eq_endpoints hja with ⟨rfl, hp⟩ | ⟨hp1, hp2⟩
    · exact hpu hp.symm
    · rw [← hp2] at hp1; exact hpv hp1.symm
  have he_not_P : e ∉ P.map Prod.fst := fun hmem => he_not_Fp (hP.1.fst_mem e hmem)
  have hclosed : G.IsWalk {j | c j = ci + 1} u ((e, v) :: P) u :=
    .cons hce he_joins (hP.1.mono hFp_sub)
  have hnodup : (((e, v) :: P).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨he_not_P, hP.edges_nodup⟩
  obtain ⟨w, csteps, hcyc, _⟩ := Multigraph.lemma_2_1 hG hclosed (by simp) hnodup
  exact hpart.2 (ci + 1) (by omega) (by omega) w csteps hcyc


/-! ### Degree and slot update helpers -/

private theorem list_range_sum_add_one {k ci : ℕ} (hci : ci < k) (f f' : ℕ → ℕ)
    (heq : ∀ c' < k, c' ≠ ci → f' c' = f c') (hinc : f' ci = f ci + 1) :
    ((List.range k).map f').sum = ((List.range k).map f).sum + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hci with hlt | rfl
    · rw [ih hlt (fun c' hc' hne => heq c' (by omega) hne), heq k (by omega) (by omega)]; omega
    · have hmap : (List.range ci).map f' = (List.range ci).map f := by
        apply List.map_congr_left
        intro c' hc'
        simp only [List.mem_range] at hc'
        exact heq c' (by omega) (by omega)
      rw [hmap, hinc]; omega

/-- Updating `degH[s] += 1` and `degH[n] += 1` when `par[ci * n + s]` changes from `n + 1` to `n`. -/
theorem degH_update_root {G : Multigraph} {k ci s : ℕ} {par degH : List ℕ}
    (hpar_len : par.length = k * G.n) (hdeg_len : degH.length = G.n + 1)
    (hci : ci < k) (hs : s < G.n)
    (hunvis : par.getD (ci * G.n + s) (G.n + 1) = G.n + 1)
    (hdegV : ∀ v < G.n, degH.getD v 0 = G.degree v +
      ((List.range k).filter fun c' => decide (par.getD (c' * G.n + v) (G.n + 1) = G.n)).length)
    (hdegR : degH.getD G.n 0 =
      ((List.range k).map fun c' =>
        ((List.range G.n).filter fun v => decide (par.getD (c' * G.n + v) (G.n + 1) = G.n)).length).sum) :
    let par' := par.set (ci * G.n + s) G.n
    let degH₁ := degH.set s (degH.getD s 0 + 1)
    let degH' := degH₁.set G.n (degH₁.getD G.n 0 + 1)
    (∀ v < G.n, degH'.getD v 0 = G.degree v +
      ((List.range k).filter fun c' => decide (par'.getD (c' * G.n + v) (G.n + 1) = G.n)).length) ∧
    degH'.getD G.n 0 =
      ((List.range k).map fun c' =>
        ((List.range G.n).filter fun v => decide (par'.getD (c' * G.n + v) (G.n + 1) = G.n)).length).sum := by
  intro par' degH₁ degH'
  have hslot : ∀ c' < k, ∀ v < G.n, c' * G.n + v < par.length := fun c' hc' v hv => by
    rw [hpar_len]
    have : c' * G.n + v < (c' + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right G.n (by omega))
  have hslot_eq : ∀ c' < k, ∀ v < G.n, c' * G.n + v = ci * G.n + s ↔ c' = ci ∧ v = s := by
    intro c' _ v hv
    constructor
    · intro heq
      have hdiv1 : (c' * G.n + v) / G.n = c' := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
      have hdiv2 : (ci * G.n + s) / G.n = ci := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero]
      rw [heq] at hdiv1
      have hc'eq : c' = ci := by omega
      subst hc'eq; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hcard : ∀ (N : ℕ) (p : ℕ → Bool),
      ((List.range N).filter p).length = ((Finset.range N).filter fun v => p v = true).card := by
    intro N p
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter p)]
    congr 1; ext v; simp
  constructor
  · intro v hv
    have hv_ne_n : v ≠ G.n := by omega
    have hdeg'_v : degH'.getD v 0 = degH₁.getD v 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [degH', degH₁, hdeg_len]; omega),
        List.getElem_set_ne hv_ne_n.symm,
        ← List.getD_eq_getElem _ 0 (by simp [degH₁, hdeg_len]; omega)]
    rw [hdeg'_v]
    by_cases hvs : v = s
    · subst hvs
      rw [List.getD_eq_getElem _ _ (by simp [degH₁, hdeg_len]; omega), List.getElem_set_self,
        hdegV v hv, hcard, hcard]
      have hnotmem : ci ∉ (Finset.range k).filter fun c' =>
          decide (par.getD (c' * G.n + v) (G.n + 1) = G.n) = true := by
        simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]; omega
      have hset : ((Finset.range k).filter fun c' =>
          decide (par'.getD (c' * G.n + v) (G.n + 1) = G.n) = true) =
          insert ci ((Finset.range k).filter fun c' =>
            decide (par.getD (c' * G.n + v) (G.n + 1) = G.n) = true) := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, decide_eq_true_eq]
        by_cases hcc : c' = ci
        · rcases hcc with rfl
          dsimp only [par']
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot c' hci v hv),
            List.getElem_set_self]
          simp [hci]
        · constructor
          · rintro ⟨hc', hget⟩
            have hne : ci * G.n + v ≠ c' * G.n + v := fun h => hcc ((hslot_eq c' hc' v hv).mp h.symm).1
            dsimp only [par'] at hget
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot c' hc' v hv),
              List.getElem_set_ne hne, ← List.getD_eq_getElem _ (G.n + 1) (hslot c' hc' v hv)] at hget
            exact Or.inr ⟨hc', hget⟩
          · rintro (rfl | ⟨hc', hget⟩)
            · exact absurd rfl hcc
            · refine ⟨hc', ?_⟩
              have hne : ci * G.n + v ≠ c' * G.n + v := fun h => hcc ((hslot_eq c' hc' v hv).mp h.symm).1
              dsimp only [par']
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot c' hc' v hv),
                List.getElem_set_ne hne, ← List.getD_eq_getElem _ (G.n + 1) (hslot c' hc' v hv)]
              exact hget
      rw [hset, Finset.card_insert_of_notMem hnotmem]; omega
    · rw [List.getD_eq_getElem _ _ (by simp [degH₁, hdeg_len]; omega),
        List.getElem_set_ne (Ne.symm hvs), ← List.getD_eq_getElem _ 0 (by omega), hdegV v hv]
      congr 2
      apply List.filter_congr
      intro c' hc'
      simp only [List.mem_range] at hc'
      have hne : ci * G.n + s ≠ c' * G.n + v := fun h => hvs ((hslot_eq c' hc' v hv).mp h.symm).2
      dsimp only [par']
      rw [List.getD_eq_getElem (par.set _ _) _ (by rw [List.length_set]; exact hslot c' hc' v hv),
        List.getElem_set_ne hne, ← List.getD_eq_getElem _ (G.n + 1) (hslot c' hc' v hv)]
  · have hdeg1_n : degH₁.getD G.n 0 = degH.getD G.n 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [degH₁, hdeg_len]),
        List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
    rw [List.getD_eq_getElem _ _ (by simp [degH', degH₁, hdeg_len]),
      List.getElem_set_self, hdeg1_n, hdegR]
    symm
    apply list_range_sum_add_one hci
    · intro c' hc' hne
      congr 1
      apply List.filter_congr
      intro v hv
      simp only [List.mem_range] at hv
      have hslot_ne : ci * G.n + s ≠ c' * G.n + v := fun h => hne ((hslot_eq c' hc' v hv).mp h.symm).1
      dsimp only [par']
      rw [List.getD_eq_getElem (par.set _ _) _ (by rw [List.length_set]; exact hslot c' hc' v hv),
        List.getElem_set_ne hslot_ne, ← List.getD_eq_getElem _ (G.n + 1) (hslot c' hc' v hv)]
    · rw [hcard, hcard]
      have hnotmem : s ∉ (Finset.range G.n).filter fun v =>
          decide (par.getD (ci * G.n + v) (G.n + 1) = G.n) = true := by
        simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]; omega
      have hset : ((Finset.range G.n).filter fun v =>
          decide (par'.getD (ci * G.n + v) (G.n + 1) = G.n) = true) =
          insert s ((Finset.range G.n).filter fun v =>
            decide (par.getD (ci * G.n + v) (G.n + 1) = G.n) = true) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, decide_eq_true_eq]
        by_cases hvs : v = s
        · rcases hvs with rfl
          dsimp only [par']
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot ci hci v hs),
            List.getElem_set_self]
          simp [hs]
        · constructor
          · rintro ⟨hv, hget⟩
            dsimp only [par'] at hget
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot ci hci v hv),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (G.n + 1) (hslot ci hci v hv)] at hget
            exact Or.inr ⟨hv, hget⟩
          · rintro (rfl | ⟨hv, hget⟩)
            · exact absurd rfl hvs
            · refine ⟨hv, ?_⟩
              dsimp only [par']
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot ci hci v hv),
                List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (G.n + 1) (hslot ci hci v hv)]
              exact hget
      rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Changing `par` only on non-root entries (`val < G.n`, from `G.n + 1`) preserves the root-indicator
predicate `par[c' * G.n + v] = G.n` for all `(c', v)`. -/
theorem par_eq_root_iff_set_lt {n k ci w u : ℕ} {par : List ℕ}
    (hlen : par.length = k * n) (hu : u < n)
    (hunvis : par.getD (ci * n + w) (n + 1) = n + 1) :
    ∀ c' < k, ∀ v < n,
      ((par.set (ci * n + w) u).getD (c' * n + v) (n + 1) = n) ↔
        (par.getD (c' * n + v) (n + 1) = n) := by
  intro c' hc' v hv
  have hslot : c' * n + v < par.length := by
    rw [hlen]
    have : c' * n + v < (c' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
  by_cases heq : ci * n + w = c' * n + v
  · rw [← heq]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact heq ▸ hslot),
      List.getElem_set_self, hunvis]
    constructor <;> intro h <;> omega
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot),
      List.getElem_set_ne heq, ← List.getD_eq_getElem _ (n + 1) hslot]

/-- Updating `par` and `chCnt` only within color `ci` preserves `par[c' * n + v]` and
`chCnt[c' * n + v]` for every other color `c' ≠ ci`. -/
theorem getD_set_other_color {n k ci c' w v val d : ℕ} {xs : List ℕ}
    (hlen : xs.length = k * n) (hc' : c' < k) (hw : w < n) (hv : v < n) (hne : c' ≠ ci) :
    (xs.set (ci * n + w) val).getD (c' * n + v) d = xs.getD (c' * n + v) d := by
  have hslot : c' * n + v < xs.length := by
    rw [hlen]
    have : c' * n + v < (c' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
  have hne_slot : ci * n + w ≠ c' * n + v := by
    intro heq
    have hdiv1 : (ci * n + w) / n = ci := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, Nat.add_zero]
    have hdiv2 : (c' * n + v) / n = c' := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
    rw [heq] at hdiv1; omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot),
    List.getElem_set_ne hne_slot, ← List.getD_eq_getElem _ d hslot]

end Arboricity.Choose
