module

public import Arboricity.Choose.ProgReduceRootGraph
import Arboricity.Graph.Walks

/-!
# Loop invariants and potential functions for rooting components into `H`

This file defines the loop invariants `ColorRootInv` and `ColorRootScanInv` and the linear-time
potential `(remVerts, remDeg)` for the iterative component-rooting procedures of Algorithm 1
lines 1–4 (Section 5.1), together with all transition lemmas and the final
assembly `progColorRooting_of_all_colors`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Choose

/-! ### Potential and loop invariants for rooting one color -/

/-- Unvisited vertices in color `ci`: vertices `< n` with `par[ci * n + v] = n + 1`. -/
def unvisitedVerts (n : ℕ) (par : List ℕ) (ci : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun v => par.getD (ci * n + v) (n + 1) = n + 1

/-- Vertices in color `ci` that have not yet been popped from the DFS stack: either unvisited or
currently on the stack `S`. -/
def unpoppedVerts (n : ℕ) (par : List ℕ) (ci : ℕ) (S : List ℕ) : Finset ℕ :=
  unvisitedVerts n par ci ∪ S.toFinset

/-- Remaining vertex potential for color `ci`: unvisited vertices plus stack size. -/
def remVerts (n : ℕ) (par : List ℕ) (ci : ℕ) (S : List ℕ) : ℕ :=
  (unvisitedVerts n par ci).card + S.length

/-- Remaining degree potential for color `ci`: sum of degrees of all unpopped vertices. -/
def remDeg (G : Multigraph) (c : ℕ → ℕ) (k ci : ℕ) (par : List ℕ) (S : List ℕ) : ℕ :=
  ∑ v ∈ unpoppedVerts G.n par ci S, (progColorAdj G c k (ci * G.n + v)).length

/-- Invariant during component rooting of color `ci` (when not mid-scan of a vertex's neighbors). -/
structure ColorRootInv (G : Multigraph) (c : ℕ → ℕ) (k ci : ℕ)
    (par chCnt : List ℕ) (S : List ℕ) : Prop where
  par_len : par.length = k * G.n
  chCnt_len : chCnt.length = k * G.n
  par_vals : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n + 1
  par_ne : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≠ v
  par_edge : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) < G.n →
    par.getD (ci * G.n + v) (G.n + 1) ∈ progColorAdj G c k (ci * G.n + v)
  par_reaches : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n →
    ∃ d, ProgParReachesRoot G.n par ci d v
  stack_nodup : S.Nodup
  stack_visited : ∀ v ∈ S, v < G.n ∧ par.getD (ci * G.n + v) (G.n + 1) ≤ G.n
  closed : ∀ u < G.n, par.getD (ci * G.n + u) (G.n + 1) ≤ G.n → u ∉ S →
    ∀ w ∈ progColorAdj G c k (ci * G.n + u), par.getD (ci * G.n + w) (G.n + 1) ≤ G.n
  root_min : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) = G.n →
    ∀ u < v, ¬ ProgColorReach G c (ci + 1) u v
  chCnt_eq : ∀ u < G.n,
    chCnt.getD (ci * G.n + u) 0 =
      ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = u)).length

/-- Invariant mid-scan of vertex `u`'s neighbors (after scanning the first `r` neighbors of `u`). -/
structure ColorRootScanInv (G : Multigraph) (c : ℕ → ℕ) (k ci u r : ℕ)
    (par chCnt : List ℕ) (S : List ℕ) : Prop where
  par_len : par.length = k * G.n
  chCnt_len : chCnt.length = k * G.n
  u_lt : u < G.n
  u_visited : par.getD (ci * G.n + u) (G.n + 1) ≤ G.n
  u_not_stack : u ∉ S
  par_vals : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n + 1
  par_ne : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≠ v
  par_edge : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) < G.n →
    par.getD (ci * G.n + v) (G.n + 1) ∈ progColorAdj G c k (ci * G.n + v)
  par_reaches : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n →
    ∃ d, ProgParReachesRoot G.n par ci d v
  stack_nodup : S.Nodup
  stack_visited : ∀ v ∈ S, v < G.n ∧ par.getD (ci * G.n + v) (G.n + 1) ≤ G.n
  closed_other : ∀ x < G.n, x ≠ u → par.getD (ci * G.n + x) (G.n + 1) ≤ G.n → x ∉ S →
    ∀ w ∈ progColorAdj G c k (ci * G.n + x), par.getD (ci * G.n + w) (G.n + 1) ≤ G.n
  closed_u : ∀ j < r, ∀ (hj : j < (progColorAdj G c k (ci * G.n + u)).length),
    par.getD (ci * G.n + (progColorAdj G c k (ci * G.n + u))[j]'hj) (G.n + 1) ≤ G.n
  root_min : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) = G.n →
    ∀ x < v, ¬ ProgColorReach G c (ci + 1) x v
  chCnt_eq : ∀ x < G.n,
    chCnt.getD (ci * G.n + x) 0 =
      ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = x)).length

/-! ### Helper lemmas on `unvisitedVerts`, `remVerts`, `remDeg` -/

theorem unvisited_disjoint_stack {n : ℕ} {par : List ℕ} {ci : ℕ} {S : List ℕ}
    (hsv : ∀ v ∈ S, v < n ∧ par.getD (ci * n + v) (n + 1) ≤ n) :
    Disjoint (unvisitedVerts n par ci) S.toFinset := by
  rw [Finset.disjoint_left]
  intro v hv hS
  simp only [unvisitedVerts, Finset.mem_filter, Finset.mem_range] at hv
  have := (hsv v (List.mem_toFinset.mp hS)).2
  omega

theorem remVerts_le_n {n : ℕ} {par : List ℕ} {ci : ℕ} {S : List ℕ}
    (hnd : S.Nodup) (hsv : ∀ v ∈ S, v < n ∧ par.getD (ci * n + v) (n + 1) ≤ n) :
    remVerts n par ci S ≤ n := by
  have hdisj := unvisited_disjoint_stack hsv
  have hsub : unpoppedVerts n par ci S ⊆ Finset.range n := by
    intro v hv
    simp only [unpoppedVerts, Finset.mem_union, unvisitedVerts, Finset.mem_filter,
      Finset.mem_range, List.mem_toFinset] at hv
    rcases hv with ⟨h1, _⟩ | h2
    · exact Finset.mem_range.mpr h1
    · exact Finset.mem_range.mpr (hsv v h2).1
  have hcard : (unpoppedVerts n par ci S).card = remVerts n par ci S := by
    unfold unpoppedVerts remVerts
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnd]
  calc remVerts n par ci S
      = (unpoppedVerts n par ci S).card := hcard.symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

theorem colorRootInv_remVerts_le {G : Multigraph} {c : ℕ → ℕ} {k ci : ℕ}
    {par chCnt S} (h : ColorRootInv G c k ci par chCnt S) :
    remVerts G.n par ci S ≤ G.n :=
  remVerts_le_n h.stack_nodup h.stack_visited

theorem colorRootScanInv_remVerts_le {G : Multigraph} {c : ℕ → ℕ} {k ci u r : ℕ}
    {par chCnt S} (h : ColorRootScanInv G c k ci u r par chCnt S) :
    remVerts G.n par ci S ≤ G.n :=
  remVerts_le_n h.stack_nodup h.stack_visited

/-- Setting `par[ci * n + w] := val` (with `val ≤ n`) removes `w` from `unvisitedVerts`. -/
theorem unvisitedVerts_set {n k ci w val : ℕ} {par : List ℕ}
    (hlen : par.length = k * n) (hci : ci < k) (hw : w < n) (hval : val ≤ n) :
    unvisitedVerts n (par.set (ci * n + w) val) ci =
      (unvisitedVerts n par ci).erase w := by
  have hslot : ci * n + w < par.length := by
    rw [hlen]
    have : ci * n + w < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
  ext v
  simp only [unvisitedVerts, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  by_cases hvw : v = w
  · subst hvw
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot), List.getElem_set_self]
    omega
  · constructor
    · rintro ⟨hv, hget⟩
      have hslotv : ci * n + v < par.length := by
        rw [hlen]
        have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslotv),
        List.getElem_set_ne (by omega)] at hget
      rw [← List.getD_eq_getElem _ (n + 1) hslotv] at hget
      exact ⟨hvw, hv, hget⟩
    · rintro ⟨_, hv, hget⟩
      have hslotv : ci * n + v < par.length := by
        rw [hlen]
        have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
      refine ⟨hv, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslotv),
        List.getElem_set_ne (by omega)]
      rwa [← List.getD_eq_getElem _ (n + 1) hslotv]

/-- Marking an unvisited vertex `w` and pushing `w` onto `S` preserves `unpoppedVerts`,
`remVerts`, and `remDeg`. -/
theorem mark_push_potential {G : Multigraph} {c : ℕ → ℕ} {k ci w val : ℕ}
    {par : List ℕ} {S : List ℕ}
    (hlen : par.length = k * G.n) (hci : ci < k) (hw : w < G.n) (hval : val ≤ G.n)
    (hunvis : par.getD (ci * G.n + w) (G.n + 1) = G.n + 1) :
    let par' := par.set (ci * G.n + w) val
    unpoppedVerts G.n par' ci (S ++ [w]) = unpoppedVerts G.n par ci S ∧
    remVerts G.n par' ci (S ++ [w]) = remVerts G.n par ci S ∧
    remDeg G c k ci par' (S ++ [w]) = remDeg G c k ci par S := by
  intro par'
  have hw_mem : w ∈ unvisitedVerts G.n par ci := by
    simp only [unvisitedVerts, Finset.mem_filter, Finset.mem_range]; exact ⟨hw, hunvis⟩
  have hunvis_eq : unvisitedVerts G.n par' ci = (unvisitedVerts G.n par ci).erase w :=
    unvisitedVerts_set hlen hci hw hval
  have hup : unpoppedVerts G.n par' ci (S ++ [w]) = unpoppedVerts G.n par ci S := by
    unfold unpoppedVerts
    rw [hunvis_eq, List.toFinset_append]
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_singleton]
    by_cases hxw : x = w
    · subst hxw; simp [hw_mem]
    · simp [hxw]
  have hrv : remVerts G.n par' ci (S ++ [w]) = remVerts G.n par ci S := by
    unfold remVerts
    rw [hunvis_eq, Finset.card_erase_of_mem hw_mem, List.length_append, List.length_singleton]
    have hpos : 0 < (unvisitedVerts G.n par ci).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    omega
  have hrd : remDeg G c k ci par' (S ++ [w]) = remDeg G c k ci par S := by
    unfold remDeg; rw [hup]
  exact ⟨hup, hrv, hrd⟩

/-- Popping `u` from the top of `S = S' ++ [u]` decreases `remVerts` by 1 and `remDeg` by
`(progColorAdj G c k (ci * G.n + u)).length`. -/
theorem pop_potential {G : Multigraph} {c : ℕ → ℕ} {k ci u : ℕ}
    {par : List ℕ} {S' : List ℕ}
    (hnd : (S' ++ [u]).Nodup)
    (hsv : ∀ v ∈ S' ++ [u], v < G.n ∧ par.getD (ci * G.n + v) (G.n + 1) ≤ G.n) :
    remVerts G.n par ci S' + 1 = remVerts G.n par ci (S' ++ [u]) ∧
    remDeg G c k ci par S' + (progColorAdj G c k (ci * G.n + u)).length =
      remDeg G c k ci par (S' ++ [u]) := by
  have hu_not_S' : u ∉ S' := by
    rw [List.nodup_append] at hnd
    intro hmem
    exact hnd.2.2 u hmem u (List.mem_singleton_self u) rfl
  have hu_vis : par.getD (ci * G.n + u) (G.n + 1) ≤ G.n :=
    (hsv u (by simp)).2
  have hu_not_unvis : u ∉ unvisitedVerts G.n par ci := by
    simp only [unvisitedVerts, Finset.mem_filter, Finset.mem_range]; omega
  have hu_not_up : u ∉ unpoppedVerts G.n par ci S' := by
    simp only [unpoppedVerts, Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hu_not_unvis, hu_not_S'⟩
  have hup : unpoppedVerts G.n par ci (S' ++ [u]) = insert u (unpoppedVerts G.n par ci S') := by
    unfold unpoppedVerts
    rw [List.toFinset_append]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_singleton]
    tauto
  constructor
  · unfold remVerts; simp; omega
  · unfold remDeg
    rw [hup, Finset.sum_insert hu_not_up]
    omega

/-! ### Preservation of `ProgParReachesRoot` under setting an unvisited entry -/

private theorem reaches_set_unvisited {n k ci w val : ℕ} {par : List ℕ}
    (hlen : par.length = k * n) (hci : ci < k) (hw : w < n)
    (hunvis : par.getD (ci * n + w) (n + 1) = n + 1) :
    ∀ {d v : ℕ}, ProgParReachesRoot n par ci d v →
      ProgParReachesRoot n (par.set (ci * n + w) val) ci d v := by
  intro d
  induction d with
  | zero => intro v h; exact h
  | succ d ih =>
    intro v h
    rcases h with rfl | ⟨hv, hrest⟩
    · exact Or.inl rfl
    · have hvw : v ≠ w := by
        intro heq; subst heq
        rw [hunvis] at hrest
        cases d with
        | zero => dsimp only [ProgParReachesRoot] at hrest; omega
        | succ d =>
          dsimp only [ProgParReachesRoot] at hrest
          rcases hrest with h1 | ⟨h2, _⟩ <;> omega
      have hslotv : ci * n + v < par.length := by
        rw [hlen]
        have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
      have hget : (par.set (ci * n + w) val).getD (ci * n + v) (n + 1) =
          par.getD (ci * n + v) (n + 1) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslotv),
          List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (n + 1) hslotv]
      exact Or.inr ⟨hv, hget ▸ ih hrest⟩

/-- Updating `par[ci * n + w] := u` (when `par[ci * n + w] = n + 1`) adds 1 to the filter count
for `u` and preserves the count for every `x ≠ u`. -/
private theorem filter_par_set {n k ci w u x : ℕ} {par : List ℕ}
    (hlen : par.length = k * n) (hci : ci < k) (hw : w < n) (hx : x < n)
    (hunvis : par.getD (ci * n + w) (n + 1) = n + 1) :
    ((List.range n).filter fun v =>
      decide ((par.set (ci * n + w) u).getD (ci * n + v) (n + 1) = x)).length =
      ((List.range n).filter fun v => decide (par.getD (ci * n + v) (n + 1) = x)).length +
        if x = u then 1 else 0 := by
  have hslot : ∀ v < n, ci * n + v < par.length := fun v hv => by
    rw [hlen]
    have : ci * n + v < (ci + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))
  -- Convert filter lengths over `List.range n` to `Finset.card` over `Finset.range n`
  have hcard : ∀ (p : ℕ → Bool),
      ((List.range n).filter p).length = ((Finset.range n).filter fun v => p v = true).card := by
    intro p
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter p)]
    congr 1; ext v; simp
  rw [hcard, hcard]
  by_cases hxu : x = u
  · subst hxu
    simp only [↓reduceIte]
    have hnotmem : w ∉ (Finset.range n).filter fun v =>
        decide (par.getD (ci * n + v) (n + 1) = x) = true := by
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      omega
    have heq : ((Finset.range n).filter fun v =>
        decide ((par.set (ci * n + w) x).getD (ci * n + v) (n + 1) = x) = true) =
        insert w ((Finset.range n).filter fun v =>
          decide (par.getD (ci * n + v) (n + 1) = x) = true) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, decide_eq_true_eq]
      by_cases hvw : v = w
      · subst hvw
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hw),
          List.getElem_set_self]
        simp [hw]
      · constructor
        · rintro ⟨hv, hget⟩
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hv),
            List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (n + 1) (hslot v hv)] at hget
          exact Or.inr ⟨hv, hget⟩
        · rintro (rfl | ⟨hv, hget⟩)
          · exact absurd rfl hvw
          · refine ⟨hv, ?_⟩
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hv),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (n + 1) (hslot v hv)]
            exact hget
    rw [heq, Finset.card_insert_of_notMem hnotmem]
  · simp only [hxu, ↓reduceIte, Nat.add_zero]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    by_cases hvw : v = w
    · subst hvw
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hw),
        List.getElem_set_self, hunvis]
      constructor <;> intro h <;> omega
    · constructor
      · rintro ⟨hv, hget⟩
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hv),
          List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (n + 1) (hslot v hv)] at hget
        exact ⟨hv, hget⟩
      · rintro ⟨hv, hget⟩
        refine ⟨hv, ?_⟩
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hv),
          List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (n + 1) (hslot v hv)]
        exact hget

/-! ### Transition lemmas for `ColorRootInv` and `ColorRootScanInv` -/

/-- Start of color `ci`: `par` is `n + 1` everywhere in color `ci`, `chCnt` is `0`, stack empty. -/
theorem colorRootInv_init {G : Multigraph} {c : ℕ → ℕ} {k ci : ℕ}
    {par chCnt : List ℕ}
    (hpar_len : par.length = k * G.n) (hch_len : chCnt.length = k * G.n)
    (hpar_init : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) = G.n + 1)
    (hch_init : ∀ v < G.n, chCnt.getD (ci * G.n + v) 0 = 0) :
    ColorRootInv G c k ci par chCnt [] := by
  refine
    { par_len := hpar_len
      chCnt_len := hch_len
      par_vals := fun v hv => by rw [hpar_init v hv]
      par_ne := fun v hv => by rw [hpar_init v hv]; omega
      par_edge := fun v hv hlt => by rw [hpar_init v hv] at hlt; omega
      par_reaches := fun v hv hle => by rw [hpar_init v hv] at hle; omega
      stack_nodup := List.nodup_nil
      stack_visited := fun _ h => by simp at h
      closed := fun u hu hle => by rw [hpar_init u hu] at hle; omega
      root_min := fun v hv heq => by rw [hpar_init v hv] at heq; omega
      chCnt_eq := fun u hu => by
        rw [hch_init u hu]
        symm
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro v hv
        simp only [List.mem_range] at hv
        rw [hpar_init v hv]
        simp; omega }

/-- Initial potential at the start of color `ci`: `remVerts = G.n` and
`remDeg = start adj ((ci + 1) * G.n) - start adj (ci * G.n)`. -/
theorem init_potential {G : Multigraph} {c : ℕ → ℕ} {k ci : ℕ} {par : List ℕ}
    (hpar_init : ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) = G.n + 1) :
    remVerts G.n par ci [] = G.n ∧
    remDeg G c k ci par [] + start (progColorAdj G c k) (ci * G.n) =
      start (progColorAdj G c k) ((ci + 1) * G.n) := by
  have hunvis : unvisitedVerts G.n par ci = Finset.range G.n := by
    ext v
    simp only [unvisitedVerts, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact hpar_init v
  have hup : unpoppedVerts G.n par ci [] = Finset.range G.n := by
    simp [unpoppedVerts, hunvis]
  constructor
  · simp [remVerts, hunvis]
  · unfold remDeg
    rw [hup]
    suffices ∀ m, (∑ v ∈ Finset.range m, (progColorAdj G c k (ci * G.n + v)).length) +
        start (progColorAdj G c k) (ci * G.n) =
        start (progColorAdj G c k) (ci * G.n + m) by
      have h := this G.n
      have heq : ci * G.n + G.n = (ci + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]
      rwa [heq] at h
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, start_succ]
      omega

/-- No vertex in a closed visited set can reach an unvisited vertex in color `ci + 1`. -/
private theorem not_reach_unvisited_of_closed {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k ci : ℕ} (hci : ci < k) {par : List ℕ}
    (hclosed : ∀ u < G.n, par.getD (ci * G.n + u) (G.n + 1) ≤ G.n →
      ∀ w ∈ progColorAdj G c k (ci * G.n + u), par.getD (ci * G.n + w) (G.n + 1) ≤ G.n) :
    ∀ steps u v, u < G.n → par.getD (ci * G.n + u) (G.n + 1) ≤ G.n →
      G.IsWalk {j | c j = ci + 1} u steps v → par.getD (ci * G.n + v) (G.n + 1) ≤ G.n := by
  intro steps
  induction steps with
  | nil =>
    intro u v _ hu hwalk
    cases hwalk
    exact hu
  | cons step rest ih =>
    rcases step with ⟨j, w⟩
    intro u v hu hvis hwalk
    cases hwalk with
    | cons hcj hjoins hrest =>
      have hj_lt : j < G.m := hjoins.lt_m
      have hw_adj : w ∈ progColorAdj G c k (ci * G.n + u) :=
        (mem_progColorAdj_iff hG c hci hu).mpr ⟨j, hj_lt, hcj, hjoins⟩
      have hw_lt : w < G.n := (mem_progColorAdj_lt hG c hci hu hw_adj).1
      exact ih w v hw_lt (hclosed u hu hvis w hw_adj) hrest

/-- Starting a new component at `s` (when stack is empty, `par[ci * n + s] = n + 1`, and all
`u < s` are already visited) preserves `ColorRootInv`. -/
theorem colorRootInv_root_start {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k ci s : ℕ}
    {par chCnt : List ℕ} (hci : ci < k) (hs : s < G.n)
    (hinv : ColorRootInv G c k ci par chCnt [])
    (hunvis : par.getD (ci * G.n + s) (G.n + 1) = G.n + 1)
    (hprev : ∀ u < s, par.getD (ci * G.n + u) (G.n + 1) ≤ G.n) :
    ColorRootInv G c k ci (par.set (ci * G.n + s) G.n) chCnt [s] := by
  have hslot : ∀ v < G.n, ci * G.n + v < par.length := fun v hv => by
    rw [hinv.par_len]
    have : ci * G.n + v < (ci + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right G.n (by omega))
  have hget_ne : ∀ v < G.n, v ≠ s →
      (par.set (ci * G.n + s) G.n).getD (ci * G.n + v) (G.n + 1) =
        par.getD (ci * G.n + v) (G.n + 1) := fun v hv hvs => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hv),
      List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (G.n + 1) (hslot v hv)]
  have hget_eq : (par.set (ci * G.n + s) G.n).getD (ci * G.n + s) (G.n + 1) = G.n := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot s hs),
      List.getElem_set_self]
  refine
    { par_len := by rw [List.length_set, hinv.par_len]
      chCnt_len := hinv.chCnt_len
      par_vals := fun v hv => by
        by_cases hvs : v = s
        · subst hvs; rw [hget_eq]; omega
        · rw [hget_ne v hv hvs]; exact hinv.par_vals v hv
      par_ne := fun v hv => by
        by_cases hvs : v = s
        · subst hvs; rw [hget_eq]; omega
        · rw [hget_ne v hv hvs]; exact hinv.par_ne v hv
      par_edge := fun v hv hlt => by
        by_cases hvs : v = s
        · subst hvs; rw [hget_eq] at hlt; omega
        · rw [hget_ne v hv hvs] at hlt ⊢; exact hinv.par_edge v hv hlt
      par_reaches := fun v hv hle => by
        by_cases hvs : v = s
        · subst hvs; exact ⟨1, Or.inr ⟨hv, hget_eq⟩⟩
        · rw [hget_ne v hv hvs] at hle
          obtain ⟨d, hd⟩ := hinv.par_reaches v hv hle
          exact ⟨d, reaches_set_unvisited hinv.par_len hci hs hunvis hd⟩
      stack_nodup := List.nodup_singleton s
      stack_visited := fun v hv => by
        simp only [List.mem_singleton] at hv; subst hv
        exact ⟨hs, by rw [hget_eq]⟩
      closed := fun u hu hle hnotS w hw => by
        have hus : u ≠ s := by intro heq; exact hnotS (by simp [heq])
        rw [hget_ne u hu hus] at hle
        have hw_lt : w < G.n := (mem_progColorAdj_lt hG c hci hu hw).1
        have hw_vis := hinv.closed u hu hle (by simp) w hw
        by_cases hws : w = s
        · subst hws; rw [hget_eq]
        · rw [hget_ne w hw_lt hws]; exact hw_vis
      root_min := fun v hv heq u huv => by
        by_cases hvs : v = s
        · subst hvs
          rintro ⟨steps, hwalk⟩
          have hvis_u := hprev u huv
          have hcl : ∀ x < G.n, par.getD (ci * G.n + x) (G.n + 1) ≤ G.n →
              ∀ w ∈ progColorAdj G c k (ci * G.n + x), par.getD (ci * G.n + w) (G.n + 1) ≤ G.n :=
            fun x hx hle => hinv.closed x hx hle (by simp)
          have := not_reach_unvisited_of_closed hG hci hcl steps u v (by omega) hvis_u hwalk
          omega
        · rw [hget_ne v hv hvs] at heq
          exact hinv.root_min v hv heq u huv
      chCnt_eq := fun u hu => by
        rw [hinv.chCnt_eq u hu]
        have hf := filter_par_set hinv.par_len hci hs hu hunvis (u := G.n)
        have hne : u ≠ G.n := by omega
        simp only [hne, ↓reduceIte, Nat.add_zero] at hf
        exact hf.symm }

/-- Popping `u` from `S' ++ [u]` transitions from `ColorRootInv` to `ColorRootScanInv` at `r = 0`. -/
theorem colorRootInv_pop {G : Multigraph} {c : ℕ → ℕ} {k ci u : ℕ}
    {par chCnt S'} (hinv : ColorRootInv G c k ci par chCnt (S' ++ [u])) :
    ColorRootScanInv G c k ci u 0 par chCnt S' := by
  have hu_mem : u ∈ S' ++ [u] := by simp
  have hu_vis := hinv.stack_visited u hu_mem
  have hnd := List.nodup_append.mp hinv.stack_nodup
  have hu_not_S' : u ∉ S' := fun h => hnd.2.2 u h u (List.mem_singleton_self u) rfl
  refine
    { par_len := hinv.par_len
      chCnt_len := hinv.chCnt_len
      u_lt := hu_vis.1
      u_visited := hu_vis.2
      u_not_stack := hu_not_S'
      par_vals := hinv.par_vals
      par_ne := hinv.par_ne
      par_edge := hinv.par_edge
      par_reaches := hinv.par_reaches
      stack_nodup := hnd.1
      stack_visited := fun v hv => hinv.stack_visited v (by simp [hv])
      closed_other := fun x hx hxu hvis hxnotS =>
        hinv.closed x hx hvis (by simp [hxnotS, hxu])
      closed_u := fun j hj => by omega
      root_min := hinv.root_min
      chCnt_eq := hinv.chCnt_eq }

/-- Scanning an already-visited neighbor `w` of `u` advances `r` to `r + 1`. -/
theorem colorRootScanInv_step_visited {G : Multigraph} {c : ℕ → ℕ} {k ci u r : ℕ}
    {par chCnt S} (hinv : ColorRootScanInv G c k ci u r par chCnt S)
    (hr : r < (progColorAdj G c k (ci * G.n + u)).length)
    (hvis : par.getD (ci * G.n + (progColorAdj G c k (ci * G.n + u))[r]'hr) (G.n + 1) ≤ G.n) :
    ColorRootScanInv G c k ci u (r + 1) par chCnt S :=
  { hinv with
    closed_u := fun j hj hjl => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hinv.closed_u j hlt hjl
      · exact hvis }

/-- Scanning an unvisited neighbor `w` of `u`: setting `par[ci * n + w] := u`, incrementing
`chCnt[ci * n + u]`, and pushing `w` onto `S` advances `r` to `r + 1`. -/
theorem colorRootScanInv_step_unvisited {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ}
    {k ci u r : ℕ} {par chCnt S} (hci : ci < k)
    (hinv : ColorRootScanInv G c k ci u r par chCnt S)
    (hr : r < (progColorAdj G c k (ci * G.n + u)).length)
    (hunvis : par.getD (ci * G.n + (progColorAdj G c k (ci * G.n + u))[r]'hr) (G.n + 1) = G.n + 1) :
    let w := (progColorAdj G c k (ci * G.n + u))[r]'hr
    let par' := par.set (ci * G.n + w) u
    let chCnt' := chCnt.set (ci * G.n + u) (chCnt.getD (ci * G.n + u) 0 + 1)
    ColorRootScanInv G c k ci u (r + 1) par' chCnt' (S ++ [w]) := by
  intro w par' chCnt'
  have hw_adj : w ∈ progColorAdj G c k (ci * G.n + u) := List.getElem_mem hr
  have ⟨hw_lt, hwu⟩ := mem_progColorAdj_lt hG c hci hinv.u_lt hw_adj
  have hu_adj_w : u ∈ progColorAdj G c k (ci * G.n + w) :=
    (mem_progColorAdj_symm hG c hci hinv.u_lt hw_lt).mp hw_adj
  have hslot : ∀ v < G.n, ci * G.n + v < par.length := fun v hv => by
    rw [hinv.par_len]
    have : ci * G.n + v < (ci + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right G.n (by omega))
  have hslot_ch : ∀ v < G.n, ci * G.n + v < chCnt.length := fun v hv => by
    rw [hinv.chCnt_len]
    have : ci * G.n + v < (ci + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right G.n (by omega))
  have hget_ne : ∀ v < G.n, v ≠ w →
      par'.getD (ci * G.n + v) (G.n + 1) = par.getD (ci * G.n + v) (G.n + 1) := fun v hv hvw => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot v hv),
      List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ (G.n + 1) (hslot v hv)]
  have hget_eq : par'.getD (ci * G.n + w) (G.n + 1) = u := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot w hw_lt),
      List.getElem_set_self]
  have hw_not_S : w ∉ S := fun hmem => by
    have := (hinv.stack_visited w hmem).2
    change par.getD (ci * G.n + w) (G.n + 1) = G.n + 1 at hunvis
    omega
  refine
    { par_len := by rw [List.length_set, hinv.par_len]
      chCnt_len := by rw [List.length_set, hinv.chCnt_len]
      u_lt := hinv.u_lt
      u_visited := by rw [hget_ne u hinv.u_lt hwu.symm]; exact hinv.u_visited
      u_not_stack := by simp [hinv.u_not_stack, hwu.symm]
      par_vals := fun v hv => by
        by_cases hvw : v = w
        · subst hvw; rw [hget_eq]; have := hinv.u_lt; omega
        · rw [hget_ne v hv hvw]; exact hinv.par_vals v hv
      par_ne := fun v hv => by
        by_cases hvw : v = w
        · subst hvw; rw [hget_eq]; exact hwu.symm
        · rw [hget_ne v hv hvw]; exact hinv.par_ne v hv
      par_edge := fun v hv hlt => by
        by_cases hvw : v = w
        · subst hvw; rw [hget_eq]; exact hu_adj_w
        · rw [hget_ne v hv hvw] at hlt ⊢; exact hinv.par_edge v hv hlt
      par_reaches := fun v hv hle => by
        by_cases hvw : v = w
        · subst hvw
          obtain ⟨d, hd⟩ := hinv.par_reaches u hinv.u_lt hinv.u_visited
          exact ⟨d + 1, Or.inr ⟨hv, hget_eq ▸ reaches_set_unvisited hinv.par_len hci hw_lt hunvis hd⟩⟩
        · rw [hget_ne v hv hvw] at hle
          obtain ⟨d, hd⟩ := hinv.par_reaches v hv hle
          exact ⟨d, reaches_set_unvisited hinv.par_len hci hw_lt hunvis hd⟩
      stack_nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.stack_nodup, List.nodup_singleton w, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        intro heq; subst heq; exact hw_not_S hx
      stack_visited := fun v hv => by
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hvS | rfl
        · have ⟨hvlt, hvis⟩ := hinv.stack_visited v hvS
          have hvw : v ≠ w := fun heq => hw_not_S (heq ▸ hvS)
          exact ⟨hvlt, by rw [hget_ne v hvlt hvw]; exact hvis⟩
        · exact ⟨hw_lt, by rw [hget_eq]; have := hinv.u_lt; omega⟩
      closed_other := fun x hx hxu hvis hxnotS y hy => by
        have hxw : x ≠ w := fun heq => hxnotS (by simp [heq])
        have hxnotS0 : x ∉ S := fun h => hxnotS (by simp [h])
        rw [hget_ne x hx hxw] at hvis
        have hy_lt : y < G.n := (mem_progColorAdj_lt hG c hci hx hy).1
        have hy_vis := hinv.closed_other x hx hxu hvis hxnotS0 y hy
        by_cases hyw : y = w
        · subst hyw; rw [hget_eq]; have := hinv.u_lt; omega
        · rw [hget_ne y hy_lt hyw]; exact hy_vis
      closed_u := fun j hj hjl => by
        set y := (progColorAdj G c k (ci * G.n + u))[j]'hjl
        have hy_lt : y < G.n := (mem_progColorAdj_lt hG c hci hinv.u_lt (List.getElem_mem hjl)).1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · by_cases hyw : y = w
          · rw [hyw, hget_eq]; have := hinv.u_lt; omega
          · rw [hget_ne y hy_lt hyw]; exact hinv.closed_u j hlt hjl
        · rw [hget_eq]; have := hinv.u_lt; omega
      root_min := fun v hv heq x hxv => by
        by_cases hvw : v = w
        · subst hvw; rw [hget_eq] at heq; have := hinv.u_lt; omega
        · rw [hget_ne v hv hvw] at heq; exact hinv.root_min v hv heq x hxv
      chCnt_eq := fun x hx => by
        have hf := filter_par_set hinv.par_len hci hw_lt hx hunvis (u := u)
        rw [hf, ← hinv.chCnt_eq x hx]
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot_ch x hx),
            List.getElem_set_self]
        · simp only [hxu, ↓reduceIte, Nat.add_zero]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hslot_ch x hx),
            List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (hslot_ch x hx)] }

/-- Finishing the neighbor scan of `u` restores `ColorRootInv`. -/
theorem colorRootScanInv_done {G : Multigraph} {c : ℕ → ℕ} {k ci u : ℕ}
    {par chCnt S}
    (hinv : ColorRootScanInv G c k ci u (progColorAdj G c k (ci * G.n + u)).length par chCnt S) :
    ColorRootInv G c k ci par chCnt S :=
  { par_len := hinv.par_len
    chCnt_len := hinv.chCnt_len
    par_vals := hinv.par_vals
    par_ne := hinv.par_ne
    par_edge := hinv.par_edge
    par_reaches := hinv.par_reaches
    stack_nodup := hinv.stack_nodup
    stack_visited := hinv.stack_visited
    closed := fun x hx hvis hxnotS w hw => by
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact hinv.closed_u j hj hj
      · exact hinv.closed_other x hx hxu hvis hxnotS w hw
    root_min := hinv.root_min
    chCnt_eq := hinv.chCnt_eq }


/-- Assemble `ProgColorRooting` once every color `ci < k` has been completely rooted. -/
theorem progColorRooting_of_all_colors {G : Multigraph} (hG : G.IsValid) {c : ℕ → ℕ} {k : ℕ}
    (hpart : G.IsPartialColoring k c) {par chCnt degH : List ℕ}
    (hpar_len : par.length = k * G.n) (hch_len : chCnt.length = k * G.n)
    (hdeg_len : degH.length = G.n + 1)
    (hcolors : ∀ ci < k, ColorRootInv G c k ci par chCnt [] ∧
      ∀ v < G.n, par.getD (ci * G.n + v) (G.n + 1) ≤ G.n)
    (hdegV : ∀ v < G.n, degH.getD v 0 = G.degree v +
      ((List.range k).filter fun ci => decide (par.getD (ci * G.n + v) (G.n + 1) = G.n)).length)
    (hdegR : degH.getD G.n 0 =
      ((List.range k).map fun ci =>
        ((List.range G.n).filter fun v => decide (par.getD (ci * G.n + v) (G.n + 1) = G.n)).length).sum) :
    ProgColorRooting G c k par chCnt degH :=
  { par_len := hpar_len
    chCnt_len := hch_len
    degH_len := hdeg_len
    par_le := fun ci hci v hv => (hcolors ci hci).2 v hv
    par_ne := fun ci hci v hv => (hcolors ci hci).1.par_ne v hv
    par_edge := fun ci hci v hv hlt => (hcolors ci hci).1.par_edge v hv hlt
    par_reaches := fun ci hci v hv =>
      progParReachesRoot_of_exists ((hcolors ci hci).1.par_reaches v hv ((hcolors ci hci).2 v hv))
    root_min := fun ci hci v hv heq u huv => (hcolors ci hci).1.root_min v hv heq u huv
    edges_oriented := fun ci hci =>
      edges_oriented_of_rooting hG hpart hci
        (fun v hv => (hcolors ci hci).2 v hv)
        (fun v hv hlt => (hcolors ci hci).1.par_edge v hv hlt)
        (fun v hv => progParReachesRoot_of_exists
          ((hcolors ci hci).1.par_reaches v hv ((hcolors ci hci).2 v hv)))
        (fun v hv heq u huv => (hcolors ci hci).1.root_min v hv heq u huv)
    chCnt_eq := fun ci hci u hu => (hcolors ci hci).1.chCnt_eq u hu
    degH_vert := hdegV
    degH_root := hdegR }

end Arboricity.Choose
