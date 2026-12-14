module

public import Arboricity.Star.ProgRecoverTails
import Arboricity.Star.OldTrees

/-!
# Star insertion, Step 4b (math): Passes 1 and 2 of color recovery

This file defines the pure functional models of Pass 1 (`pass1Run`) and Pass 2 (`pass2Run`) of
Section 3.5 and proves `pass12_spec`: together, Passes 1 and 2
assign `c e` to every Step 1 edge (`step1Edge H r c t v (c e) = some e`), leave all Step 2 edges
uncolored (`0`), and mark exactly `usedColorsStep1 H k r c t v` in the boolean array `used`.
-/

@[expose] public section

namespace Arboricity.Star

/-- One step of Pass 1 (Section 3.5): if `e` is an old edge (`c e ≠ 0`) that kept its original
tail `v`, give `e` its old color `c e` and mark `c e - 1` in `used`. -/
def pass1Step (c : ℕ → ℕ) (origBuf : List ℕ) (v : ℕ)
    (st : List ℕ × List ℕ) (e : ℕ) : List ℕ × List ℕ :=
  if c e = 0 then st
  else if origBuf.getD e 0 = v then
    (st.1.set e (c e), st.2.set (c e - 1) 1)
  else st

/-- Pass 1 over an edge list `L`. -/
def pass1Run (c : ℕ → ℕ) (origBuf : List ℕ) (v : ℕ)
    (outBuf usedBuf L : List ℕ) : List ℕ × List ℕ :=
  L.foldl (pass1Step c origBuf v) (outBuf, usedBuf)

/-- One step of Pass 2 (Section 3.5): if `e` is an old edge (`c e ≠ 0`) whose old color is
unmarked in `used`, give `e` its old color `c e` and mark `c e - 1` in `used`. -/
def pass2Step (c : ℕ → ℕ) (st : List ℕ × List ℕ) (e : ℕ) : List ℕ × List ℕ :=
  if c e = 0 then st
  else if st.2.getD (c e - 1) 0 = 0 then
    (st.1.set e (c e), st.2.set (c e - 1) 1)
  else st

/-- Pass 2 over an edge list `L`. -/
def pass2Run (c : ℕ → ℕ) (outBuf usedBuf L : List ℕ) : List ℕ × List ℕ :=
  L.foldl (pass2Step c) (outBuf, usedBuf)

theorem pass1Run_take_succ (c : ℕ → ℕ) (origBuf : List ℕ) (v : ℕ)
    (outBuf usedBuf L : List ℕ) {i : ℕ} (hi : i < L.length) :
    pass1Run c origBuf v outBuf usedBuf (L.take (i + 1)) =
      pass1Step c origBuf v (pass1Run c origBuf v outBuf usedBuf (L.take i)) (L.getD i 0) := by
  simp only [pass1Run, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

theorem pass2Run_take_succ (c : ℕ → ℕ) (outBuf usedBuf L : List ℕ) {i : ℕ} (hi : i < L.length) :
    pass2Run c outBuf usedBuf (L.take (i + 1)) =
      pass2Step c (pass2Run c outBuf usedBuf (L.take i)) (L.getD i 0) := by
  simp only [pass2Run, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

theorem length_pass1Run (c : ℕ → ℕ) (origBuf : List ℕ) (v : ℕ)
    (outBuf usedBuf L : List ℕ) :
    (pass1Run c origBuf v outBuf usedBuf L).1.length = outBuf.length ∧
      (pass1Run c origBuf v outBuf usedBuf L).2.length = usedBuf.length := by
  induction L generalizing outBuf usedBuf with
  | nil => simp [pass1Run]
  | cons e es ih =>
    have hcons : pass1Run c origBuf v outBuf usedBuf (e :: es) =
        pass1Run c origBuf v (pass1Step c origBuf v (outBuf, usedBuf) e).1
          (pass1Step c origBuf v (outBuf, usedBuf) e).2 es := rfl
    rw [hcons]
    have hih := ih (pass1Step c origBuf v (outBuf, usedBuf) e).1
      (pass1Step c origBuf v (outBuf, usedBuf) e).2
    refine ⟨hih.1.trans ?_, hih.2.trans ?_⟩
    · unfold pass1Step; split_ifs <;> simp
    · unfold pass1Step; split_ifs <;> simp

theorem length_pass2Run (c : ℕ → ℕ) (outBuf usedBuf L : List ℕ) :
    (pass2Run c outBuf usedBuf L).1.length = outBuf.length ∧
      (pass2Run c outBuf usedBuf L).2.length = usedBuf.length := by
  induction L generalizing outBuf usedBuf with
  | nil => simp [pass2Run]
  | cons e es ih =>
    have hcons : pass2Run c outBuf usedBuf (e :: es) =
        pass2Run c (pass2Step c (outBuf, usedBuf) e).1 (pass2Step c (outBuf, usedBuf) e).2 es := rfl
    rw [hcons]
    have hih := ih (pass2Step c (outBuf, usedBuf) e).1 (pass2Step c (outBuf, usedBuf) e).2
    refine ⟨hih.1.trans ?_, hih.2.trans ?_⟩
    · unfold pass2Step; split_ifs <;> simp
    · unfold pass2Step; split_ifs <;> simp

theorem getD_set_eq {l : List ℕ} {i j x : ℕ} (hi : i < l.length) :
    (l.set i x).getD j 0 = if j = i then x else l.getD j 0 := by
  by_cases h : j = i
  · subst h; simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, Ne.symm h, h]

/-- Predicate that `origBuf` holds `origTail H r c` on all old edges. -/
def IsOrigTailBuf (H : Multigraph) (r : ℕ) (c : ℕ → ℕ) (origBuf : List ℕ) : Prop :=
  origBuf.length = H.m ∧ ∀ e < H.m, ¬ H.IsMeeting {r} e → origBuf.getD e 0 = origTail H r c e

private theorem pass1Run_aux {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {origBuf : List ℕ} (horig : IsOrigTailBuf H r c origBuf)
    {v : ℕ} {P : List ℕ} (hP : ∀ e ∈ P, e < H.m) (hnd : P.Nodup)
    {outBuf usedBuf : List ℕ} (hout : outBuf.length = H.m) (hused : usedBuf.length = k) :
    let res := pass1Run c origBuf v outBuf usedBuf P
    res.1.length = H.m ∧ res.2.length = k ∧
    (∀ e, res.1.getD e 0 =
      if e ∈ P ∧ ¬ H.IsMeeting {r} e ∧ origTail H r c e = v then c e else outBuf.getD e 0) ∧
    (∀ j < k, res.2.getD j 0 =
      if ∃ e ∈ P, ¬ H.IsMeeting {r} e ∧ c e = j + 1 ∧ origTail H r c e = v then 1
      else usedBuf.getD j 0) := by
  induction P generalizing outBuf usedBuf with
  | nil => simp [pass1Run, hout, hused]
  | cons e es ih =>
    have he : e < H.m := hP e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, e' < H.m := fun e' h => hP e' (List.mem_cons_of_mem e h)
    obtain ⟨hne, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : pass1Run c origBuf v outBuf usedBuf (e :: es) =
        pass1Run c origBuf v (pass1Step c origBuf v (outBuf, usedBuf) e).1
          (pass1Step c origBuf v (outBuf, usedBuf) e).2 es := rfl
    dsimp only
    rw [hcons]
    have hstep_len : (pass1Step c origBuf v (outBuf, usedBuf) e).1.length = H.m ∧
        (pass1Step c origBuf v (outBuf, usedBuf) e).2.length = k := by
      unfold pass1Step; split_ifs <;> simp [hout, hused]
    obtain ⟨hl1, hl2, ho, hu⟩ := ih hes hnd_es hstep_len.1 hstep_len.2
    refine ⟨hl1, hl2, ?_, ?_⟩
    · intro e'
      rw [ho e']
      by_cases h1 : e' ∈ es ∧ ¬ H.IsMeeting {r} e' ∧ origTail H r c e' = v
      · have h1' : e' ∈ e :: es ∧ ¬ H.IsMeeting {r} e' ∧ origTail H r c e' = v :=
          ⟨List.mem_cons_of_mem e h1.1, h1.2⟩
        simp only [h1, h1', not_false_eq_true, and_self, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases heq : e' = e
        · rcases heq with rfl
          have hcond : (e' ∈ e' :: es ∧ ¬ H.IsMeeting {r} e' ∧ origTail H r c e' = v) ↔
              (¬ H.IsMeeting {r} e' ∧ origTail H r c e' = v) := by simp
          simp only [hcond]
          unfold pass1Step
          by_cases hce : c e' = 0
          · have hm : H.IsMeeting {r} e' := by
              by_contra hnm; exact ((hc.2 e' he).mpr hnm) hce
            simp only [hce, ↓reduceIte, hm, not_true_eq_false, false_and]
          · have hnm : ¬ H.IsMeeting {r} e' := (hc.2 e' he).mp hce
            have ho_eq : origBuf.getD e' 0 = origTail H r c e' := horig.2 e' he hnm
            simp only [hce, ↓reduceIte, ho_eq, hnm, not_false_eq_true, true_and]
            split_ifs with hot
            · dsimp only; rw [getD_set_eq (by omega)]; simp only [↓reduceIte]
            · rfl
        · have h1' : ¬ (e' ∈ e :: es ∧ ¬ H.IsMeeting {r} e' ∧ origTail H r c e' = v) := by
            rintro ⟨hmem, hrest⟩
            rcases List.mem_cons.mp hmem with rfl | hmem
            · exact heq rfl
            · exact h1 ⟨hmem, hrest⟩
          simp only [h1', ↓reduceIte]
          unfold pass1Step
          split_ifs
          · rfl
          · dsimp only; rw [getD_set_eq (by omega)]; simp only [heq, ↓reduceIte]
          · rfl
    · intro j hj
      rw [hu j hj]
      by_cases h1 : ∃ e' ∈ es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1 ∧ origTail H r c e' = v
      · have h1' : ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1 ∧ origTail H r c e' = v := by
          obtain ⟨e', he', hr⟩ := h1; exact ⟨e', List.mem_cons_of_mem e he', hr⟩
        simp only [h1, h1', ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        unfold pass1Step
        by_cases hce : c e = 0
        · have hm : H.IsMeeting {r} e := by
            by_contra hnm; exact ((hc.2 e he).mpr hnm) hce
          have h1' : ¬ ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1 ∧ origTail H r c e' = v := by
            rintro ⟨e', he', hnm', hc', hot'⟩
            rcases List.mem_cons.mp he' with rfl | he'
            · exact hnm' hm
            · exact h1 ⟨e', he', hnm', hc', hot'⟩
          simp only [hce, ↓reduceIte, h1']
        · have hnm : ¬ H.IsMeeting {r} e := (hc.2 e he).mp hce
          have hce_le : c e ≤ k := hc.1.1 e he
          have ho_eq : origBuf.getD e 0 = origTail H r c e := horig.2 e he hnm
          simp only [hce, ↓reduceIte, ho_eq]
          by_cases hot : origTail H r c e = v
          · simp only [hot, ↓reduceIte]
            rw [getD_set_eq (by omega)]
            by_cases hcj : j = c e - 1
            · have hcj' : c e = j + 1 := by omega
              have h1' : ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1 ∧ origTail H r c e' = v :=
                ⟨e, List.mem_cons_self .., hnm, hcj', hot⟩
              rw [ite_eq_left_iff.mpr fun h => absurd hcj h,
                ite_eq_left_iff.mpr fun h => absurd h1' h]
            · have hcj' : c e ≠ j + 1 := by omega
              have h1' : ¬ ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1 ∧ origTail H r c e' = v := by
                rintro ⟨e', he', hnm', hc', hot'⟩
                rcases List.mem_cons.mp he' with rfl | he'
                · exact hcj' hc'
                · exact h1 ⟨e', he', hnm', hc', hot'⟩
              rw [ite_eq_right_iff.mpr fun h => absurd h hcj,
                ite_eq_right_iff.mpr fun h => absurd h h1']
          · simp only [hot, ↓reduceIte]
            have h1' : ¬ ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1 ∧ origTail H r c e' = v := by
              rintro ⟨e', he', hnm', hc', hot'⟩
              rcases List.mem_cons.mp he' with rfl | he'
              · exact hot hot'
              · exact h1 ⟨e', he', hnm', hc', hot'⟩
            simp only [h1', ↓reduceIte]

private theorem pass2Run_aux {H : Multigraph} {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {P : List ℕ} (hP : ∀ e ∈ P, e < H.m) (hnd : P.Nodup)
    {outBuf usedBuf : List ℕ} (hout : outBuf.length = H.m) (hused : usedBuf.length = k)
    (hbin : ∀ j < k, usedBuf.getD j 0 = 0 ∨ usedBuf.getD j 0 = 1) :
    let res := pass2Run c outBuf usedBuf P
    res.1.length = H.m ∧ res.2.length = k ∧
    (∀ j < k, res.2.getD j 0 =
      if usedBuf.getD j 0 = 1 ∨ ∃ e ∈ P, ¬ H.IsMeeting {r} e ∧ c e = j + 1 then 1 else 0) ∧
    (∀ e, res.1.getD e 0 =
      if ¬ H.IsMeeting {r} e ∧ usedBuf.getD (c e - 1) 0 = 0 ∧
          (P.filter fun e' => ¬ H.IsMeeting {r} e' ∧ c e' = c e).head? = some e
      then c e else outBuf.getD e 0) := by
  induction P generalizing outBuf usedBuf with
  | nil =>
    refine ⟨hout, hused, ?_, ?_⟩
    · intro j hj
      simp only [pass2Run, List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
      rcases hbin j hj with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
    · intro e; simp [pass2Run]
  | cons e es ih =>
    have he : e < H.m := hP e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, e' < H.m := fun e' h => hP e' (List.mem_cons_of_mem e h)
    obtain ⟨hne, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : pass2Run c outBuf usedBuf (e :: es) =
        pass2Run c (pass2Step c (outBuf, usedBuf) e).1 (pass2Step c (outBuf, usedBuf) e).2 es := rfl
    dsimp only
    rw [hcons]
    let st1 := pass2Step c (outBuf, usedBuf) e
    have hst1_len : st1.1.length = H.m ∧ st1.2.length = k := by
      unfold st1 pass2Step; split_ifs <;> simp [hout, hused]
    have hst1_bin : ∀ j < k, st1.2.getD j 0 = 0 ∨ st1.2.getD j 0 = 1 := by
      intro j hj
      unfold st1 pass2Step
      by_cases hce : c e = 0
      · simp only [hce, ↓reduceIte]; exact hbin j hj
      · have hce_le : c e ≤ k := hc.1.1 e he
        simp only [hce, ↓reduceIte]
        split_ifs
        · dsimp only; rw [getD_set_eq (by omega)]
          split_ifs
          · exact Or.inr rfl
          · exact hbin j hj
        · exact hbin j hj
    obtain ⟨hl1, hl2, hu, ho⟩ := ih hes hnd_es hst1_len.1 hst1_len.2 hst1_bin
    refine ⟨hl1, hl2, ?_, ?_⟩
    · intro j hj
      rw [hu j hj]
      have hst1_j : st1.2.getD j 0 = 1 ↔
          usedBuf.getD j 0 = 1 ∨ (¬ H.IsMeeting {r} e ∧ c e = j + 1) := by
        unfold st1 pass2Step
        by_cases hce : c e = 0
        · have hm : H.IsMeeting {r} e := by by_contra hnm; exact ((hc.2 e he).mpr hnm) hce
          simp only [hce, ↓reduceIte, hm, not_true_eq_false, false_and, or_false]
        · have hnm : ¬ H.IsMeeting {r} e := (hc.2 e he).mp hce
          have hce_le : c e ≤ k := hc.1.1 e he
          simp only [hce, ↓reduceIte, hnm, not_false_eq_true, true_and]
          by_cases hu0 : usedBuf.getD (c e - 1) 0 = 0
          · simp only [hu0, ↓reduceIte]
            rw [getD_set_eq (by omega)]
            by_cases hcj : j = c e - 1
            · have hcj' : c e = j + 1 := by omega
              rw [ite_eq_left_iff.mpr fun h => absurd hcj h]
              simp only [hcj', or_true]
            · have hcj' : c e ≠ j + 1 := by omega
              rw [ite_eq_right_iff.mpr fun h => absurd h hcj]
              simp only [hcj', or_false]
          · simp only [hu0, ↓reduceIte]
            rcases hbin (c e - 1) (by omega) with h0 | h1
            · exact absurd h0 hu0
            · by_cases hcj : c e = j + 1
              · have hjeq : j = c e - 1 := by omega
                rw [hjeq, h1]; simp [hcj]
              · simp [hcj]
      have heq_iff : (usedBuf.getD j 0 = 1 ∨ (¬ H.IsMeeting {r} e ∧ c e = j + 1) ∨
          ∃ e' ∈ es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1) ↔
          (usedBuf.getD j 0 = 1 ∨ ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1) := by
        constructor
        · rintro (h | h | ⟨e', he', hr⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_self .., h⟩
          · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hr⟩
        · rintro (h | ⟨e', he', hr⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact Or.inr (Or.inl hr)
            · exact Or.inr (Or.inr ⟨e', he', hr⟩)
      have hfull : (st1.2.getD j 0 = 1 ∨ ∃ e' ∈ es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1) ↔
          (usedBuf.getD j 0 = 1 ∨ ∃ e' ∈ e :: es, ¬ H.IsMeeting {r} e' ∧ c e' = j + 1) := by
        rw [hst1_j, or_assoc]; exact heq_iff
      simp only [hfull]
    · intro e'
      rw [ho e']
      by_cases hce : c e = 0
      · have hm : H.IsMeeting {r} e := by by_contra hnm; exact ((hc.2 e he).mpr hnm) hce
        have hst1_eq : st1 = (outBuf, usedBuf) := by simp [st1, pass2Step, hce]
        rw [hst1_eq]
        simp only [List.filter_cons, hm, not_true_eq_false, false_and, decide_false,
          Bool.false_eq_true, ↓reduceIte]
      · have hnm : ¬ H.IsMeeting {r} e := (hc.2 e he).mp hce
        have hce_le : c e ≤ k := hc.1.1 e he
        by_cases hsame : c e' = c e
        · have hfilt : ((e :: es).filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e').head? = some e := by
            simp only [List.filter_cons, hnm, hsame, not_false_eq_true, and_self, decide_true,
              ↓reduceIte, List.head?_cons]
          rw [hfilt]
          by_cases hu0 : usedBuf.getD (c e - 1) 0 = 0
          · have hst1_eq : st1 = (outBuf.set e (c e), usedBuf.set (c e - 1) 1) := by
              unfold st1 pass2Step; simp only [hce, ↓reduceIte, hu0]
            rw [hst1_eq]
            dsimp only
            have hst1_used : (usedBuf.set (c e - 1) 1).getD (c e' - 1) 0 = 1 := by
              rw [hsame, getD_set_eq (by omega)]; simp only [↓reduceIte]
            simp only [hst1_used, one_ne_zero, false_and, and_false, ↓reduceIte]
            rw [getD_set_eq (by omega)]
            by_cases he'e : e' = e
            · rcases he'e with rfl
              simp only [↓reduceIte, hnm, not_false_eq_true, hu0, and_self]
            · have hne' : ¬ some e = some e' := fun h => he'e (Option.some.inj h).symm
              simp only [he'e, hne', and_false, ↓reduceIte]
          · have hst1_eq : st1 = (outBuf, usedBuf) := by
              unfold st1 pass2Step; simp only [hce, ↓reduceIte, hu0]
            rw [hst1_eq]
            dsimp only
            rw [← hsame] at hu0
            simp only [hu0, false_and, and_false, ↓reduceIte]
        · have hfilt : ((e :: es).filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e') =
              (es.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e') := by
            simp only [List.filter_cons, Ne.symm hsame, and_false, decide_false,
              Bool.false_eq_true, ↓reduceIte]
          rw [hfilt]
          have hne_idx : c e' = 0 ∨ c e' - 1 ≠ c e - 1 := by omega
          by_cases hu0 : usedBuf.getD (c e - 1) 0 = 0
          · have hst1_eq : st1 = (outBuf.set e (c e), usedBuf.set (c e - 1) 1) := by
              unfold st1 pass2Step; simp only [hce, ↓reduceIte, hu0]
            rw [hst1_eq]
            dsimp only
            have he'e : e' ≠ e := fun h => hsame (by rw [h])
            rw [getD_set_eq (l := outBuf) (by omega)]
            simp only [he'e, ↓reduceIte]
            rcases hne_idx with h0 | hne'
            · have hnot : ¬ (¬ H.IsMeeting {r} e' ∧
                  (es.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e').head? = some e') := by
                rintro ⟨hnm', hhd'⟩
                have hmem : e' ∈ es.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e' :=
                  List.mem_of_head? hhd'
                have he'_es := (List.mem_filter.mp hmem).1
                exact ((hc.2 e' (hes e' he'_es)).mpr hnm') h0
              by_cases h1 : ¬ H.IsMeeting {r} e' ∧
                  (usedBuf.set (c e - 1) 1).getD (c e' - 1) 0 = 0 ∧
                  (es.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e').head? = some e'
              · exact absurd ⟨h1.1, h1.2.2⟩ hnot
              · by_cases h2 : ¬ H.IsMeeting {r} e' ∧
                    usedBuf.getD (c e' - 1) 0 = 0 ∧
                    (es.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e').head? = some e'
                · exact absurd ⟨h2.1, h2.2.2⟩ hnot
                · rw [ite_eq_right_iff.mpr fun h => absurd h h1,
                    ite_eq_right_iff.mpr fun h => absurd h h2]
            · rw [getD_set_eq (by omega)]
              rw [ite_eq_right_iff.mpr fun h => absurd h hne']
          · have hst1_eq : st1 = (outBuf, usedBuf) := by
              unfold st1 pass2Step; simp only [hce, ↓reduceIte, hu0]
            rw [hst1_eq]

/-- **Passes 1 and 2 together** match Step 1 of the color recovery rule (`step1Edge` and
`usedColorsStep1`). -/
theorem pass12_spec {H : Multigraph} (hV : H.IsValid) {k r : ℕ} {c : ℕ → ℕ}
    (hc : H.IsColoringOff k c {r}) {t : ℕ → Option ℕ} {origBuf : List ℕ}
    (horig : IsOrigTailBuf H r c origBuf) {v : ℕ}
    {outBuf : List ℕ} (hout : outBuf.length = H.m)
    (hzero : ∀ e ∈ acceptedByTail H t v, outBuf.getD e 0 = 0) :
    let L := acceptedByTail H t v
    let st1 := pass1Run c origBuf v outBuf (List.replicate k 0) L
    let st2 := pass2Run c st1.1 st1.2 L
    st2.1.length = H.m ∧ st2.2.length = k ∧
    (∀ j < k, st2.2.getD j 0 = if j + 1 ∈ usedColorsStep1 H k r c t v then 1 else 0) ∧
    (∀ e, st2.1.getD e 0 =
      if e ∈ L then
        if ¬ H.IsMeeting {r} e ∧ step1Edge H r c t v (c e) = some e then c e else 0
      else outBuf.getD e 0) := by
  intro L st1 st2
  have hL_lt : ∀ e ∈ L, e < H.m := fun e he => List.mem_range.mp (List.mem_filter.mp he).1
  have hL_nd : L.Nodup := List.nodup_range.filter _
  obtain ⟨hl1, hl2, ho1, hu1⟩ :=
    pass1Run_aux hc horig hL_lt hL_nd hout (List.length_replicate (n := k) (a := 0))
  have hbin1 : ∀ j < k, st1.2.getD j 0 = 0 ∨ st1.2.getD j 0 = 1 := by
    intro j hj
    rw [hu1 j hj]
    split_ifs
    · exact Or.inr rfl
    · left; simp [List.getD_eq_getElem?_getD, hj]
  obtain ⟨hl2_1, hl2_2, hu2, ho2⟩ := pass2Run_aux hc hL_lt hL_nd hl1 hl2 hbin1
  have hfilter_eq : ∀ j,
      L.filter (fun e => ¬ H.IsMeeting {r} e ∧ c e = j) =
      (List.range H.m).filter (fun e => ¬ H.IsMeeting {r} e ∧ c e = j ∧ t e = some v) := by
    intro j
    simp only [L, acceptedByTail, List.filter_filter]
    congr 1; funext e
    by_cases h1 : ¬ H.IsMeeting {r} e <;> by_cases h2 : c e = j <;> by_cases h3 : t e = some v <;>
      simp [h1, h2, h3]
  refine ⟨hl2_1, hl2_2, ?_, ?_⟩
  · intro j hj
    rw [hu2 j hj, hu1 j hj]
    have hrep : (List.replicate k 0).getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hrep]
    have hiff :
        ((if ∃ e ∈ L, ¬ H.IsMeeting {r} e ∧ c e = j + 1 ∧ origTail H r c e = v then 1 else 0) = 1 ∨
          ∃ e ∈ L, ¬ H.IsMeeting {r} e ∧ c e = j + 1) ↔
        j + 1 ∈ usedColorsStep1 H k r c t v := by
      simp only [usedColorsStep1, Finset.mem_filter, Finset.mem_Icc,
        show 1 ≤ j + 1 ∧ j + 1 ≤ k by omega, true_and]
      unfold step1Edge
      rw [← hfilter_eq (j + 1)]
      constructor
      · intro h
        have hex : ∃ e ∈ L, ¬ H.IsMeeting {r} e ∧ c e = j + 1 := by
          rcases h with h | h
          · split_ifs at h with h'
            obtain ⟨e, he, hnm, hcj, _⟩ := h'; exact ⟨e, he, hnm, hcj⟩
          · exact h
        obtain ⟨e, he, hnm, hcj⟩ := hex
        have hne : (L.filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j + 1) ≠ [] :=
          List.ne_nil_of_mem (List.mem_filter.mpr ⟨he, by simp [hnm, hcj]⟩)
        cases hf : (L.filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j + 1).find?
            (fun e => origTail H r c e = v) with
        | some _ => simp only [hf, Option.isSome_some]
        | none =>
          cases hhd : (L.filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j + 1).head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hhd) hne
          | some _ => simp only [hf, hhd, Option.isSome_some]
      · intro his
        right
        cases hf : (L.filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j + 1).find?
            (fun e => origTail H r c e = v) with
        | some e =>
          have hmem := List.mem_of_find?_eq_some hf
          have ⟨heL, hcond⟩ := List.mem_filter.mp hmem
          simp only [decide_eq_true_eq] at hcond
          exact ⟨e, heL, hcond⟩
        | none =>
          simp only [hf] at his
          cases hhd : (L.filter fun e => ¬ H.IsMeeting {r} e ∧ c e = j + 1).head? with
          | none => simp only [hhd, Option.isSome_none, Bool.false_eq_true] at his
          | some e =>
            have hmem := List.mem_of_head? hhd
            have ⟨heL, hcond⟩ := List.mem_filter.mp hmem
            simp only [decide_eq_true_eq] at hcond
            exact ⟨e, heL, hcond⟩
    simp only [hiff]
  · intro e
    rw [ho2 e, ho1 e]
    by_cases heL : e ∈ L
    · simp only [heL, ↓reduceIte, true_and]
      rw [hzero e heL]
      have he_lt : e < H.m := hL_lt e heL
      by_cases hnm : ¬ H.IsMeeting {r} e
      · have hce_ne : c e ≠ 0 := (hc.2 e he_lt).mpr hnm
        have hce_le : c e ≤ k := hc.1.1 e he_lt
        have hrep : (List.replicate k 0).getD (c e - 1) 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, show c e - 1 < k by omega]
        rw [hu1 (c e - 1) (by omega), hrep, show c e - 1 + 1 = c e by omega]
        unfold step1Edge
        rw [← hfilter_eq (c e)]
        by_cases hex_orig : ∃ e' ∈ L, ¬ H.IsMeeting {r} e' ∧ c e' = c e ∧ origTail H r c e' = v
        · obtain ⟨e₀, he₀L, hnm₀, hc₀, hot₀⟩ := hex_orig
          have hfind : ∃ e₁, (L.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e).find?
              (fun x => origTail H r c x = v) = some e₁ := by
            by_contra hnone
            cases hf : (L.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e).find?
                (fun x => origTail H r c x = v) with
            | some e₁ => exact hnone ⟨e₁, hf⟩
            | none =>
              have hmem : e₀ ∈ L.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e :=
                List.mem_filter.mpr ⟨he₀L, by simp [hnm₀, hc₀]⟩
              have := List.find?_eq_none.mp hf e₀ hmem
              simp [hot₀] at this
          obtain ⟨e₁, hfind_eq⟩ := hfind
          have hmem₁ := List.mem_of_find?_eq_some hfind_eq
          have hpred₁ := List.find?_some hfind_eq
          simp only [decide_eq_true_eq] at hpred₁
          have ⟨he₁L, hcond₁⟩ := List.mem_filter.mp hmem₁
          simp only [decide_eq_true_eq] at hcond₁
          have he₁_eq : e₁ = e₀ :=
            origTail_unique hV hc ⟨hL_lt e₁ he₁L, hcond₁.1⟩ ⟨hL_lt e₀ he₀L, hnm₀⟩
              (hcond₁.2.trans hc₀.symm) hpred₁ hot₀
          subst he₁_eq
          have hex_p : ∃ e' ∈ L, ¬ H.IsMeeting {r} e' ∧ c e' = c e ∧ origTail H r c e' = v :=
            ⟨e₁, he₀L, hnm₀, hc₀, hot₀⟩
          simp only [hex_p, ↓reduceIte, one_ne_zero, false_and, and_false, hfind_eq, hnm,
            not_false_eq_true, true_and, Option.some.injEq]
          by_cases hot : origTail H r c e = v
          · have he_eq : e = e₁ :=
              origTail_unique hV hc ⟨he_lt, hnm⟩ ⟨hL_lt e₁ he₀L, hnm₀⟩ hc₀.symm hot hot₀
            rw [ite_eq_left_iff.mpr fun h => absurd hot h,
              ite_eq_left_iff.mpr fun h => absurd he_eq.symm h]
          · have he_ne : e₁ ≠ e := fun h => hot (h ▸ hot₀)
            rw [ite_eq_right_iff.mpr fun h => absurd h hot,
              ite_eq_right_iff.mpr fun h => absurd h he_ne]
        · have hnot_hot : origTail H r c e ≠ v := fun h => hex_orig ⟨e, heL, hnm, rfl, h⟩
          have hfind_none : (L.filter fun x => ¬ H.IsMeeting {r} x ∧ c x = c e).find?
              (fun x => origTail H r c x = v) = none := by
            rw [List.find?_eq_none]
            intro x hx
            have ⟨hxL, hcond⟩ := List.mem_filter.mp hx
            simp only [decide_eq_true_eq] at hcond
            simp only [decide_eq_true_eq]
            exact fun h => hex_orig ⟨x, hxL, hcond.1, hcond.2, h⟩
          simp only [hex_orig, ↓reduceIte, hnot_hot, hnm, true_and, hfind_none, and_false]
      · simp only [hnm, false_and, ↓reduceIte]
    · simp only [heL, ↓reduceIte, false_and]
      have hhead_ne : (L.filter fun e' => ¬ H.IsMeeting {r} e' ∧ c e' = c e).head? ≠ some e := by
        intro hh
        exact heL (List.mem_filter.mp (List.mem_of_head? hh)).1
      simp only [hhead_ne, and_false, ↓reduceIte]

end Arboricity.Star
