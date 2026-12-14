module

public import Arboricity.Star.ProgDefs
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts

/-!
# Star insertion, Step 2a: Linked buckets and grouping old edges by color

This file defines:
* `LinkedBuckets K M head next chains`: a general 1-based singly-linked bucket representation
  (`0` = null, `e + 1` = index `e < M`) with prepend and traversal lemmas, reused across Steps 2,
  4 and 5.
* `starGroupOld`: Step 2a of Theorem 3 (Section 3.5), which groups
  the old edges of `H - r` by their old color `j ∈ {1, …, k}` (for `k < m`) in strictly increasing
  input order in `O(m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Arboricity.Star

/-! ### 1-based singly-linked buckets -/

/-- `head` (length `K`) and `next` (length `M`) represent disjoint singly-linked lists `chains b`
for `b < K`, using 1-based pointers (`0` = empty, `e + 1` = element `e < M`). -/
structure LinkedBuckets (K M : ℕ) (head next : List ℕ) (chains : ℕ → List ℕ) : Prop where
  head_len : head.length = K
  next_len : next.length = M
  head_eq : ∀ b < K, head.getD b 0 = match chains b with | [] => 0 | e :: _ => e + 1
  chain_lt : ∀ b < K, ∀ e ∈ chains b, e < M
  next_eq : ∀ b < K, ∀ l₁ e l₂, chains b = l₁ ++ e :: l₂ →
    next.getD e 0 = match l₂ with | [] => 0 | e' :: _ => e' + 1
  disjoint : ∀ b₁ < K, ∀ b₂ < K, b₁ ≠ b₂ → ∀ e, e ∈ chains b₁ → e ∉ chains b₂
  nodup : ∀ b < K, (chains b).Nodup

theorem LinkedBuckets.empty (K M : ℕ) :
    LinkedBuckets K M (List.replicate K 0) (List.replicate M 0) (fun _ => []) where
  head_len := List.length_replicate
  next_len := List.length_replicate
  head_eq b hb := by
    rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_replicate]
  chain_lt _ _ _ h := by simp at h
  next_eq _ _ _ _ _ h := by simp at h
  disjoint _ _ _ _ _ _ h := by simp at h
  nodup _ _ := List.nodup_nil

theorem LinkedBuckets.prepend {K M : ℕ} {head next : List ℕ} {chains : ℕ → List ℕ}
    (hb : LinkedBuckets K M head next chains) {b₀ e : ℕ} (hb₀ : b₀ < K) (he : e < M)
    (hfresh : ∀ b < K, e ∉ chains b) :
    LinkedBuckets K M (head.set b₀ (e + 1)) (next.set e (head.getD b₀ 0))
      (Function.update chains b₀ (e :: chains b₀)) where
  head_len := by simp [hb.head_len]
  next_len := by simp [hb.next_len]
  head_eq b hbk := by
    by_cases h : b = b₀
    · subst h
      simp only [Function.update_self]
      rw [List.getD_eq_getElem _ _ (by simp [hb.head_len, hb₀]), List.getElem_set_self]
    · simp only [Function.update_of_ne h]
      rw [List.getD_eq_getElem _ _ (by simp [hb.head_len, hbk]),
        List.getElem_set_ne (Ne.symm h), ← List.getD_eq_getElem _ _ (by rw [hb.head_len]; exact hbk)]
      exact hb.head_eq b hbk
  chain_lt b hbk x hx := by
    by_cases h : b = b₀
    · subst h
      simp only [Function.update_self, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he
      · exact hb.chain_lt b hbk x hx
    · simp only [Function.update_of_ne h] at hx
      exact hb.chain_lt b hbk x hx
  next_eq b hbk l₁ x l₂ hsplit := by
    by_cases h : b = b₀
    · subst h
      simp only [Function.update_self] at hsplit
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, rfl⟩ := hsplit
        rw [List.getD_eq_getElem _ _ (by simp [hb.next_len, he]), List.getElem_set_self]
        exact hb.head_eq b hbk
      | cons y l₁' =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, htail⟩ := hsplit
        have hxmem : x ∈ chains b := by rw [htail]; simp
        have hne : x ≠ e := fun hxe => hfresh b hbk (hxe ▸ hxmem)
        have hxlt : x < M := hb.chain_lt b hbk x hxmem
        rw [List.getD_eq_getElem _ _ (by simp [hb.next_len, hxlt]),
          List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by rw [hb.next_len]; exact hxlt)]
        exact hb.next_eq b hbk l₁' x l₂ htail
    · simp only [Function.update_of_ne h] at hsplit
      have hxmem : x ∈ chains b := by rw [hsplit]; simp
      have hne : x ≠ e := fun hxe => hfresh b hbk (hxe ▸ hxmem)
      have hxlt : x < M := hb.chain_lt b hbk x hxmem
      rw [List.getD_eq_getElem _ _ (by simp [hb.next_len, hxlt]),
        List.getElem_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem _ _ (by rw [hb.next_len]; exact hxlt)]
      exact hb.next_eq b hbk l₁ x l₂ hsplit
  disjoint b₁ hb₁ b₂ hb₂ hne x hx := by
    by_cases h1 : b₁ = b₀
    · subst h1
      simp only [Function.update_self, List.mem_cons] at hx
      simp only [Function.update_of_ne (Ne.symm hne)]
      rcases hx with rfl | hx
      · exact hfresh b₂ hb₂
      · exact hb.disjoint b₁ hb₁ b₂ hb₂ hne x hx
    · simp only [Function.update_of_ne h1] at hx
      by_cases h2 : b₂ = b₀
      · subst h2
        simp only [Function.update_self, List.mem_cons, not_or]
        exact ⟨fun hxe => hfresh b₁ hb₁ (hxe ▸ hx), hb.disjoint b₁ hb₁ b₂ hb₂ hne x hx⟩
      · simp only [Function.update_of_ne h2]
        exact hb.disjoint b₁ hb₁ b₂ hb₂ hne x hx
  nodup b hbk := by
    by_cases h : b = b₀
    · subst h
      simp only [Function.update_self, List.nodup_cons]
      exact ⟨hfresh b hbk, hb.nodup b hbk⟩
    · simp only [Function.update_of_ne h]
      exact hb.nodup b hbk

/-- 1-based head pointer of a list: `0` for `[]`, `e + 1` for `e :: _`. -/
def headPtr : List ℕ → ℕ
  | [] => 0
  | e :: _ => e + 1

/-- Step lemma for walking a bucket `b` in `LinkedBuckets`: if `cur` is the pointer for a suffix
`rem` of `chains b` and `cur ≠ 0`, then `rem = e :: rem'` with `e = cur - 1 < M` and
`next[e]` is the pointer for `rem'`. -/
theorem LinkedBuckets.walk_step {K M : ℕ} {head next : List ℕ} {chains : ℕ → List ℕ}
    (hb : LinkedBuckets K M head next chains) {b : ℕ} (hbk : b < K)
    {pref rem : List ℕ} {cur : ℕ} (hsplit : chains b = pref ++ rem)
    (hcur : cur = headPtr rem) (hne : cur ≠ 0) :
    ∃ e rem', rem = e :: rem' ∧ cur = e + 1 ∧ e < M ∧
      chains b = (pref ++ [e]) ++ rem' ∧
      next.getD e 0 = headPtr rem' := by
  cases rem with
  | nil => simp [headPtr] at hcur; exact absurd hcur hne
  | cons e rem' =>
    have he_mem : e ∈ chains b := by rw [hsplit]; simp
    have he_lt : e < M := hb.chain_lt b hbk e he_mem
    refine ⟨e, rem', rfl, hcur, he_lt, by rw [hsplit, List.append_assoc, List.singleton_append], ?_⟩
    have := hb.next_eq b hbk pref e rem' hsplit
    cases rem' <;> simpa [headPtr] using this

/-- Exit lemma for walking a bucket `b`: if `cur = 0`, the remaining suffix is `[]` and
`pref = chains b`. -/
theorem LinkedBuckets.walk_done {rem : List ℕ} {cur : ℕ}
    (hcur : cur = headPtr rem) (hz : cur = 0) :
    rem = [] := by
  cases rem with
  | nil => rfl
  | cons e _ => simp [headPtr] at hcur; omega

/-- Sum of chain lengths across all buckets `0 .. K - 1` is at most `M`. -/
theorem LinkedBuckets.sum_lengths_le {K M : ℕ} {head next : List ℕ} {chains : ℕ → List ℕ}
    (hb : LinkedBuckets K M head next chains) :
    ((List.range K).map fun b => (chains b).length).sum ≤ M := by
  have hall_nodup : ((List.range K).flatMap chains).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b hb' => hb.nodup b (List.mem_range.mp hb'), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range]
    intro x hx
    exact hb.disjoint i hi j hj (by omega) x hx
  have hall_lt : ∀ x ∈ (List.range K).flatMap chains, x < M := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨b, hb', hxb⟩ := hx
    exact hb.chain_lt b (List.mem_range.mp hb') x hxb
  have hcard : ((List.range K).flatMap chains).length ≤ M := by
    rw [← List.toFinset_card_of_nodup hall_nodup]
    calc ((List.range K).flatMap chains).toFinset.card
        ≤ (Finset.range M).card :=
          Finset.card_le_card fun x hx => Finset.mem_range.2 (hall_lt x (List.mem_toFinset.1 hx))
      _ = M := Finset.card_range M
  rwa [List.length_flatMap] at hcard

/-! ### Step 2a: Grouping old edges by color -/

/-- The old edges `e ∈ {i, …, m - 1}` of color `j` (for `j ≥ 1`), in increasing input order. -/
def colorChain (m : ℕ) (c : ℕ → ℕ) (i j : ℕ) : List ℕ :=
  if j = 0 then [] else ((List.range m).drop i).filter fun e => decide (c e = j)

theorem colorChain_top (m : ℕ) (c : ℕ → ℕ) : colorChain m c m = fun _ => [] := by
  funext j
  unfold colorChain
  have : (List.range m).drop m = [] := List.drop_eq_nil_of_le (by simp)
  rw [this]; split_ifs <;> rfl

theorem colorChain_zero (m : ℕ) (c : ℕ → ℕ) (j : ℕ) (hj : j ≠ 0) :
    colorChain m c 0 j = (List.range m).filter fun e => decide (c e = j) := by
  simp [colorChain, hj]

theorem colorChain_step_zero {m i : ℕ} {c : ℕ → ℕ} (hi : 0 < i) (him : i ≤ m)
    (hc : c (i - 1) = 0) :
    colorChain m c (i - 1) = colorChain m c i := by
  funext j
  unfold colorChain
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hdrop : (List.range m).drop (i - 1) = (i - 1) :: (List.range m).drop i := by
      have hlt : i - 1 < (List.range m).length := by simp; omega
      rw [← List.cons_getElem_drop_succ (h := hlt)]
      simp [show i - 1 + 1 = i by omega]
    rw [hdrop, List.filter_cons]
    simp [hc, Ne.symm hj]

theorem colorChain_step_pos {m i : ℕ} {c : ℕ → ℕ} (hi : 0 < i) (him : i ≤ m)
    (hc : c (i - 1) ≠ 0) :
    colorChain m c (i - 1) = Function.update (colorChain m c i) (c (i - 1))
      ((i - 1) :: colorChain m c i (c (i - 1))) := by
  funext j
  unfold colorChain
  have hdrop : (List.range m).drop (i - 1) = (i - 1) :: (List.range m).drop i := by
    have hlt : i - 1 < (List.range m).length := by simp; omega
    rw [← List.cons_getElem_drop_succ (h := hlt)]
    simp [show i - 1 + 1 = i by omega]
  by_cases hj : j = c (i - 1)
  · subst hj
    simp only [Function.update_self, hc, ↓reduceIte, hdrop, List.filter_cons, decide_true]
  · simp only [Function.update_of_ne hj]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte, hdrop, List.filter_cons]
      have hne : c (i - 1) ≠ j := Ne.symm hj
      simp [hne]

theorem colorChain_not_mem_pred {m i : ℕ} {c : ℕ → ℕ} (hi : 0 < i) (j : ℕ) :
    i - 1 ∉ colorChain m c i j := by
  unfold colorChain
  split_ifs with hj
  · simp
  · intro hmem
    rw [List.mem_filter] at hmem
    obtain ⟨hdrop, _⟩ := hmem
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hdrop
    rw [List.getElem_drop] at heq
    simp only [List.getElem_range] at heq
    omega

/-- Step 2a: group old edges `0 .. m - 1` by color `1 .. k` (`k < m`) in increasing input order. -/
wram_def starGroupOld (cAddr, m, headAddr, nextAddr) {
  i := m
  while (0 < i) {
    i := i - 1
    col := mem[cAddr + i]
    if (0 < col) {
      old := mem[headAddr + col]
      mem[nextAddr + i] := old
      mem[headAddr + col] := i + 1
    } else {
      skip
    }
  }
  return 0
}

/-- Specification of `starGroupOld`: builds `LinkedBuckets (m + 1) m head next (colorChain m c 0)`
at `headAddr` and `nextAddr`, leaving the input coloring at `cAddr` unchanged. -/
def starGroupOldSpec (w : ℕ) : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (m, k, c) args => ⨆ (cAddr : ℕ) (headAddr : ℕ) (nextAddr : ℕ),
    ⌜args = [cAddr, m, headAddr, nextAddr] ∧
      k < m ∧ (∀ e < m, c e ≤ k) ∧
      headAddr + (m + 1) ≤ 2 ^ w ∧ nextAddr + m ≤ 2 ^ w ∧ m < 2 ^ w⌝ *
    Assn.list cAddr ((List.range m).map c) *
    Assn.free headAddr (m + 1) *
    Assn.free nextAddr m
  post := fun (m, _, c) args _ => ⨆ (cAddr : ℕ) (headAddr : ℕ) (nextAddr : ℕ)
      (head : List ℕ) (next : List ℕ),
    ⌜args = [cAddr, m, headAddr, nextAddr] ∧
      LinkedBuckets (m + 1) m head next (colorChain m c 0)⌝ *
    Assn.list cAddr ((List.range m).map c) *
    Assn.list headAddr head *
    Assn.list nextAddr next

private structure GroupState where
  i : ℕ
  col : ℕ
  old : ℕ
  head : List ℕ
  next : List ℕ

/-- Explicit cost proof for `starGroupOld`. -/
theorem starGroupOld_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some starGroupOld) :
    Meets w p f ((starGroupOldSpec w).withCost fun x _ => 60 * x.1 + 30) := by
  sep_enter ⟨m, k, c⟩ with hk hc hhead hnext hm
  have hclen : ((List.range m).map c).length = m := by simp
  have hfree1 : Assn.free headAddr (m + 1) = Assn.list headAddr (List.replicate (m + 1) 0) := rfl
  have hfree2 : Assn.free nextAddr m = Assn.list nextAddr (List.replicate m 0) := rfl
  sep_apply hfree1
  sep_apply hfree2
  sep_step
  have hinit : LinkedBuckets (m + 1) m (List.replicate (m + 1) 0) (List.replicate m 0)
      (colorChain m c m) := by
    rw [colorChain_top]; exact LinkedBuckets.empty (m + 1) m
  sep_while (fun st : GroupState =>
      (⟨[cAddr, m, headAddr, nextAddr, st.i, st.col, st.old],
        st.i ≤ m ∧ LinkedBuckets (m + 1) m st.head st.next (colorChain m c st.i),
        60 * st.i + 15,
        [Assn.list cAddr ((List.range m).map c), Assn.list headAddr st.head,
         Assn.list nextAddr st.next]⟩ : SInv))
    (fun st => st.i)
    from ⟨m, 0, 0, List.replicate (m + 1) 0, List.replicate m 0⟩
    with ⟨i, col, old, head, next⟩
  · have hhl := hinv_1.head_len
    have hnl := hinv_1.next_len
    have him : i - 1 < m := by omega
    have hcle : c (i - 1) ≤ k := hc (i - 1) him
    sep_step
    sep_step
    have hce_eq : ((List.range m).map c)[i - 1]'(by simp; omega) = c (i - 1) := by simp
    rw [hce_eq] at hcol_1
    sep_step
    · -- col > 0
      subst hcol_1
      have hcol_pos : c (i - 1) ≠ 0 := by omega
      have hcol_lt : c (i - 1) < m + 1 := by omega
      sep_step
      sep_step
      sep_step
      have hnext_lb : LinkedBuckets (m + 1) m (head.set (c (i - 1)) (i - 1 + 1))
          (next.set (i - 1) (head.getD (c (i - 1)) 0)) (colorChain m c (i - 1)) := by
        rw [colorChain_step_pos hcond hinv hcol_pos]
        exact hinv_1.prepend hcol_lt him (fun b _ => colorChain_not_mem_pred hcond b)
      have hold_eq : head[c (i - 1)]'(by omega) = head.getD (c (i - 1)) 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      rw [← hold_eq] at hnext_lb
      sep_exists (⟨i - 1, c (i - 1), head[c (i - 1)]'(by omega),
        head.set (c (i - 1)) (i - 1 + 1), next.set (i - 1) (head[c (i - 1)]'(by omega))⟩ : GroupState)
    · -- col = 0
      have hcol_zero : c (i - 1) = 0 := by omega
      sep_step
      have hsame : LinkedBuckets (m + 1) m head next (colorChain m c (i - 1)) := by
        rw [colorChain_step_zero hcond hinv hcol_zero]; exact hinv_1
      sep_exists (⟨i - 1, col_1, old, head, next⟩ : GroupState)
  · have hi0 : i = 0 := by omega
    subst hi0
    sep_run

end Arboricity.Star
