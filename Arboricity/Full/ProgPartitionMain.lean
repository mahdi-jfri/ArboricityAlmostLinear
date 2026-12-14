module

public import Arboricity.Full.ProgSpec
public import Arboricity.Full.ProgIO
public import Arboricity.Flow.SolveNet
public import Arboricity.Flow.EntryDebt
public import Arboricity.Flow.WordSize
import Mathlib.Tactic.Ring

/-!
# Whole-program driver for Theorem 2 (`PartitionStatement`)

This file builds the entry procedure `partitionEntry` (procedure `0` of Theorem 2's whole program)
and proves that any deterministic module list whose `"partition"` procedure meets
`Arboricity.Full.partitionSpec` (`Arboricity/Full/ProgSpec.lean`) in
`O(n + m · lg k · (lg m)² + 1)` other work and `O(m · lg k · (lg m)²)` flow arcs yields
`PartitionStatement` (`Arboricity/Statement/Main.lean`) via `linkWithFlowSolver` and
`runsTo_of_meets_entryDebt_wordSize`:

* `copyBlock (src, dst, len)`: copies `len` words from `src` into `Assn.block dst cap`
  (`len ≤ cap`), producing `Assn.list dst xs` in `O(len + 1)` time.
* `partitionEntry (readIdx partIdx copyIdx) (inLen)`: unpacks `k :: G.encode` via
  `readPartitionInput`, invokes `"partition"` (`partitionSpec`), copies the resulting answer
  `out` (`G.IsPartitionAnswer k out`) to address `0`, and returns `out.length`.
* `partitionWordConst c' := flowWordConst 8 2 2096 3 c'`: host word-size constant covering the
  input, `partitionSpace c' G.n G.m`, and `(G.n + G.m + 2) ^ 2` for every valid `G` and `k ≥ 1`.
* `partitionEntry_meets` and `partitionStatement_of_partitionSpec`: end-to-end assembly to
  `PartitionStatement`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Full

local instance {a : ℕ} {l : List ℕ} : Affine (Assn.seq a l) := ⟨Assn.noDebt_seq a l⟩
local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-! ### Helper: `copyBlock` -/

/-- Copy `len` words from `src` to `dst`. -/
wram_def copyBlock (src, dst, len) {
  for i in 0 .. len {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- Specification of `copyBlock`: copies `xs` into a scratch block of length `cap ≥ xs.length`
and drops the unused suffix into `gc`, in `O(xs.length + 1)` time. -/
def copyBlockSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, cap) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ xs.length ≤ cap ∧ 1 < 2 ^ w⌝ *
      Assn.list src xs * Assn.block dst cap
  post := fun (xs, _) args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ v = 0⌝ *
      Assn.list src xs * Assn.list dst xs

theorem copyBlock_noRand : copyBlock.NoRand := by
  simp [copyBlock, forRange, forUp, Stmt.NoRand]

private theorem block_eq_iSup_main (a n : ℕ) :
    Assn.block a n = ⨆ ys, ⌜ys.length = n⌝ * Assn.list a ys := rfl

private theorem list_drop_tail_main (a : ℕ) (xs tail : List ℕ) :
    Assn.list a (xs ++ tail) ≤ Assn.list a xs * Assn.gc := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _)

theorem copyBlock_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyBlock) :
    Meets w p f ((copyBlockSpec w).withCost fun x _ => 18 * x.1.length + 16) := by
  sep_enter ⟨xs, cap⟩ with hcap h1
  sep_apply block_eq_iSup_main dst cap
  sep_apply (show Assn.list dst ys = Assn.list dst (xs.take 0 ++ ys.drop 0) by simp)
  sep_for fun i =>
    ⟨[src, dst, xs.length, i], i ≤ xs.length, 8 * (xs.length - i) + 4,
      [Assn.list src xs, Assn.list dst (xs.take i ++ ys.drop i)]⟩
  · sep_run
    exact set_take_append_drop hhi (by omega) rfl
  · rw [List.take_length]
    sep_apply list_drop_tail_main dst xs (ys.drop xs.length)
    sep_run

/-! ### Entry procedure `partitionEntry` -/

/-- Entry procedure `0` of Theorem 2's whole program: unpacks `k :: G.encode` from address `0`,
calls Theorem 2's procedure (`partitionSpec`), copies the answer to address `0`, and returns its
length. -/
wram_def partitionEntry (readIdx partIdx copyIdx : ℕ) (inLen) {
  h1 := readIdx(0, inLen)
  k := mem[inLen]
  n := mem[inLen + 1]
  m := mem[inLen + 2]
  eAddr := inLen + 3
  h2 := partIdx(eAddr, n, m, k, h1)
  outLen := mem[h1]
  r := copyIdx(h1 + 1, 0, outLen)
  return outLen
}

theorem partitionEntry_noRand (readIdx partIdx copyIdx : ℕ) :
    (partitionEntry readIdx partIdx copyIdx).NoRand := by
  simp [partitionEntry, Stmt.NoRand]

/-- Module containing `partitionEntry` (at index `0` when placed first) and `copyBlock`. -/
def partitionEntryMod : Module String := ⟨[
  ("partitionEntry", fun idx => partitionEntry
    (idx "readPartitionInput") (idx "partition") (idx "copyBlock")),
  ("copyBlock", fun _ => copyBlock)
]⟩

theorem partitionEntryMod_noRand : partitionEntryMod.NoRand := by
  unfold partitionEntryMod Module.NoRand
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun _ => partitionEntry_noRand _ _ _
  · exact fun _ => copyBlock_noRand

/-! ### Word-size and memory bounds for `partitionSpace` -/

/-- Host word-size constant `c(c')` for Theorem 2's whole program. -/
def partitionWordConst (c' : ℕ) : ℕ :=
  flowWordConst 8 2 2096 3 c'

theorem one_le_partitionWordConst (c' : ℕ) : 1 ≤ partitionWordConst c' :=
  one_le_flowWordConst 8 2 2096 3 c'

/-- `Star.starSolverSpace c' m` is bounded by `netMemBound c' (12 * (m + 1)) + 2` for all `m, c'`. -/
theorem starSolverSpace_le_netMemBound (c' m : ℕ) :
    Star.starSolverSpace c' m ≤ netMemBound c' (12 * (m + 1)) + 2 := by
  unfold Star.starSolverSpace netMemBound
  have hbase : 2 * (m + 30) ^ 2 ≤ 32 * (12 * (m + 1) + 1) ^ 2 := by
    have h1 : m + 30 ≤ 30 * (m + 1) := by omega
    have h2 : (m + 30) ^ 2 ≤ (30 * (m + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 12 * (m + 1) ≤ 12 * (m + 1) + 1 := by omega
    have h4 : (12 * (m + 1)) ^ 2 ≤ (12 * (m + 1) + 1) ^ 2 := Nat.pow_le_pow_left h3 2
    calc 2 * (m + 30) ^ 2
        ≤ 2 * (30 * (m + 1)) ^ 2 := Nat.mul_le_mul_left 2 h2
      _ = 1800 * (m + 1) ^ 2 := by ring
      _ ≤ 4608 * (m + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ = 32 * (12 * (m + 1)) ^ 2 := by ring
      _ ≤ 32 * (12 * (m + 1) + 1) ^ 2 := Nat.mul_le_mul_left 32 h4
  have hpow := Nat.pow_le_pow_left hbase c'
  omega

/-- Polynomial bound on `partitionSpace c' n m` in terms of `S = n + m + 2` and
`netMemBound c' (12 * (m + 1))`. -/
theorem partitionSpace_le_poly (c' n m : ℕ) :
    3 + 2 * m + partitionSpace c' n m ≤
      2096 * (n + m + 2) ^ 3 + 8 * (n + m + 2) ^ 2 * netMemBound c' (12 * (m + 1)) := by
  set S := n + m + 2
  have hS2 : 2 ≤ S := by omega
  have hS_le_S2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
  have hS2_le_S3 : S ^ 2 ≤ S ^ 3 := by
    calc S ^ 2 = S ^ 2 * 1 := by ring
      _ ≤ S ^ 2 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hS_le_S3 : S ≤ S ^ 3 := le_trans hS_le_S2 hS2_le_S3
  have hlg_le : lg n + 2 ≤ 2 * S := by
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    unfold lg
    have : max 1 (Nat.log 2 n) ≤ n + 1 := max_le (by omega) (by omega)
    omega
  have hmn : m * n ≤ S ^ 2 := by
    calc m * n ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      _ = S ^ 2 := by ring
  have hm_n1 : m * (n + 1) ≤ S ^ 2 := by
    calc m * (n + 1) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      _ = S ^ 2 := by ring
  have hred : Choose.reduceSpace n m m ≤ 50 * S ^ 2 := by
    unfold Choose.reduceSpace Choose.chooseSpace
    omega
  have hstar : Star.starSpace c' (2 * m + 1) m ≤ 89 * S + netMemBound c' (12 * (m + 1)) := by
    unfold Star.starSpace Star.starScratchSpace
    have hs := starSolverSpace_le_netMemBound c' m
    omega
  have hadd : Add.addSpace c' n m n ≤ 434 * S ^ 2 + 2 * S * netMemBound c' (12 * (m + 1)) := by
    unfold Add.addSpace
    have h1 : 2 * n + 1 ≤ 2 * S := by omega
    have h2 : 128 * (n + m + 1) + Star.starSpace c' (2 * m + 1) m ≤
        217 * S + netMemBound c' (12 * (m + 1)) := by omega
    calc (2 * n + 1) * (128 * (n + m + 1) + Star.starSpace c' (2 * m + 1) m)
        ≤ (2 * S) * (217 * S + netMemBound c' (12 * (m + 1))) := Nat.mul_le_mul h1 h2
      _ = 434 * S ^ 2 + 2 * S * netMemBound c' (12 * (m + 1)) := by ring
  have hinner : 2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1) ≤
      1046 * S ^ 2 + 4 * S * netMemBound c' (12 * (m + 1)) := by
    have h4 : 2 * (2 * S * netMemBound c' (12 * (m + 1))) =
        4 * S * netMemBound c' (12 * (m + 1)) := by ring
    omega
  have hpart : partitionSpace c' n m ≤
      2092 * S ^ 3 + 8 * S ^ 2 * netMemBound c' (12 * (m + 1)) := by
    unfold partitionSpace
    calc (lg n + 2) * (2 * Add.addSpace c' n m n + Choose.reduceSpace n m m + 128 * (n + m + 1))
        ≤ (2 * S) * (1046 * S ^ 2 + 4 * S * netMemBound c' (12 * (m + 1))) :=
          Nat.mul_le_mul hlg_le hinner
      _ = 2092 * S ^ 3 + 8 * S ^ 2 * netMemBound c' (12 * (m + 1)) := by ring
  omega

/-- At word size `wordSize (partitionWordConst c') (k :: G.encode)`, the memory and word-size
preconditions of `partitionEntry` hold for every `G` and `k`. -/
theorem partitionEntry_wordSize_fit (c' : ℕ) (G : Multigraph) (k : ℕ) :
    let w := wordSize (partitionWordConst c') (k :: G.encode)
    (k :: G.encode).length + (3 + 2 * G.m) + partitionSpace c' G.n G.m < 2 ^ w ∧
    (G.n + G.m + 2) ^ 2 < 2 ^ w ∧ 3 < 2 ^ w := by
  intro w
  have hS : G.n + G.m + 2 ≤ (k :: G.encode).length + (k :: G.encode).foldr max 0 + 2 :=
    partition_size_le_encode G k
  have hmem := memory_lt_two_pow_wordSize (A := 8) (d := 2) (B := 2096) (e := 3) (c' := c')
    (m := G.m + 1) (calls := 8 * (G.n + G.m + 2) ^ 2) (extra := 2096 * (G.n + G.m + 2) ^ 3)
    (input := k :: G.encode) (by omega)
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hS 2))
    (Nat.mul_le_mul_left 2096 (Nat.pow_le_pow_left hS 3))
  have hpoly := partitionSpace_le_poly c' G.n G.m
  have hsq : (G.n + G.m + 2) ^ 2 ≤ 2096 * (G.n + G.m + 2) ^ 3 := by
    have h1 : (G.n + G.m + 2) ^ 2 ≤ (G.n + G.m + 2) ^ 3 := by
      calc (G.n + G.m + 2) ^ 2 = (G.n + G.m + 2) ^ 2 * 1 := by ring
        _ ≤ (G.n + G.m + 2) ^ 2 * (G.n + G.m + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (G.n + G.m + 2) ^ 3 := by ring
    omega
  have h3 : 3 < (G.n + G.m + 2) ^ 2 := by
    have : 4 ≤ (G.n + G.m + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ G.n + G.m + 2) 2
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold w partitionWordConst; omega
  · unfold w partitionWordConst; omega
  · unfold w partitionWordConst; omega

/-! ### Entry specification and proof for `partitionEntry` -/

/-- Valid input precondition for `partitionEntry` at host word size `w`. -/
def PartitionEntryPre (w c' : ℕ) (input : List ℕ) : Prop :=
  ∃ (G : Multigraph) (k : ℕ), input = k :: G.encode ∧ G.IsValid ∧ 1 ≤ k ∧
    input.length + (3 + 2 * G.m) + partitionSpace c' G.n G.m < 2 ^ w ∧
    (G.n + G.m + 2) ^ 2 < 2 ^ w ∧ 3 < 2 ^ w

/-- Non-flow time budget of `partitionEntry` on `input = k :: G.encode`. -/
noncomputable def partitionEntryBudget (C_w : ℕ) (input : List ℕ) : ℕ :=
  let k := input.getD 0 0
  let n := input.getD 1 0
  let m := input.getD 2 0
  C_w * (n + m * lg k * lg m ^ 2 + 1) + 55 * m + 160

/-- Output predicate for `partitionEntry` matching `PartitionStatement`. -/
def PartitionEntryGood (C : ℕ) (input out : List ℕ) (L : List Network) : Prop :=
  ∀ (G : Multigraph) (k : ℕ), input = k :: G.encode → G.IsValid → 1 ≤ k →
    G.IsPartitionAnswer k out ∧
    (∀ N ∈ L, N.IsAdmissible) ∧
    arcTotal L ≤ C * (G.m * lg k * lg G.m ^ 2)

private theorem isPartitionAnswer_length_le {G : Multigraph} {k : ℕ} {out : List ℕ}
    (hk : 1 ≤ k) (hans : G.IsPartitionAnswer k out) : out.length ≤ 3 + 2 * G.m := by
  rcases hans with ⟨c, _, rfl⟩ | ⟨S, hnd, hV, rfl⟩
  · simp; omega
  · have hle := violating_list_length_le_m hk hnd hV
    simp; omega

private theorem seq_eq_main (a : ℕ) (xs : List ℕ) :
    Assn.seq a xs = (a ↦ xs.length) * Assn.list (a + 1) xs := rfl

/-- `partitionEntry` meets `entryDebtSpec`, given `readPartitionInput`, `partition`
(`partitionSpec`), and `copyBlock`. -/
theorem partitionEntry_meets {w c' Df C C_w : ℕ} {p : Program} {T : Network → ℕ}
    {readIdx partIdx copyIdx : ℕ}
    (hp : p.procs[0]? = some (partitionEntry readIdx partIdx copyIdx))
    (hread : Meets w p readIdx ((readPartitionInputSpec w).withCost fun x _ => 34 * x.2.m + 75))
    (hpart : Meets w p partIdx ((partitionSpec w c' T Df C).withCost fun x _ =>
      C_w * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1)))
    (hcopy : Meets w p copyIdx ((copyBlockSpec w).withCost fun x _ => 18 * x.1.length + 16)) :
    Meets w p 0
      (entryDebtSpec w (PartitionEntryPre w c') (partitionEntryBudget C_w)
        (fun L => Df * flowCost T L) (PartitionEntryGood C)) := by
  sep_enter input with hPre
  rcases hPre with ⟨G, k, rfl, hG, hk1, hSpace, hWord, h3⟩
  have hlen_in : (k :: G.encode).length = 3 + 2 * G.m := partitionInput_length k G
  have h1_lt : 1 < 2 ^ w := by omega
  have h03 : 0 + 3 < 2 ^ w := by omega
  have hread_fit : (k :: G.encode).length + (3 + 2 * G.m) < 2 ^ w := by omega
  have hin3 : (k :: G.encode).length + 3 < 2 ^ w := by omega
  have hpart_fit : (k :: G.encode).length + (3 + 2 * G.m) + partitionSpace c' G.n G.m ≤ 2 ^ w := by
    omega
  have hbud : partitionEntryBudget C_w (k :: G.encode) =
      C_w * (G.n + G.m * lg k * lg G.m ^ 2 + 1) + 55 * G.m + 160 := by
    unfold partitionEntryBudget Multigraph.encode
    rfl
  rw [hbud]
  sep_step from (k, G)
  sep_step; sep_step; sep_step; sep_step
  have hh1_eq : h1 = (k :: G.encode).length + (3 + 2 * G.m) := by
    simp only [List.length_cons]; omega
  subst hh1_eq
  sep_step from (⟨G, k⟩ : PartitionInput) with hh2_lo hh2_hi hans hL_adm hL_arcs
  have hout_le : out.length ≤ 3 + 2 * G.m := isPartitionAnswer_length_le hk1 hans
  have hout_le_m1 : out.length ≤ G.m + 1 := by
    rcases hans with ⟨c, _, rfl⟩ | ⟨S, hnd, hV, rfl⟩
    · simp
    · have := violating_list_length_le_m hk1 hnd hV; simp; omega
  have hh1_plus1 : (k :: G.encode).length + (3 + 2 * G.m) + 1 < 2 ^ w := by omega
  sep_apply seq_eq_main ((k :: G.encode).length + (3 + 2 * G.m)) out
  sep_step
  sep_step from (out, 3 + 2 * G.m)
  sep_step
  sep_exists out, L
  intro G' k' heq _ _
  have hk_eq : k' = k := by
    have := congrArg List.head? heq
    simpa using this.symm
  have hG_eq : G' = G := by
    have htail : G'.encode = G.encode := (List.cons.inj heq).2.symm
    unfold Multigraph.encode at htail
    have hn : G'.n = G.n := (List.cons.inj htail).1
    have hrest := (List.cons.inj (List.cons.inj htail).2).2
    have hedges : G'.edges = G.edges := by
      have hinj : ∀ l₁ l₂ : List (ℕ × ℕ),
          (l₁.flatMap fun e => [e.1, e.2]) = (l₂.flatMap fun e => [e.1, e.2]) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ h
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at h
        | cons a l₁ ih =>
          intro l₂ h
          cases l₂ with
          | nil => simp at h
          | cons b l₂ =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
            simp only at h
            obtain ⟨rfl, rfl, hrest'⟩ := h
            exact congrArg _ (ih l₂ hrest')
      exact hinj G'.edges G.edges hrest
    cases G; cases G'; simp_all
  subst hk_eq hG_eq
  exact ⟨hans, hL_adm, hL_arcs⟩

/-- **From `partitionSpec` to `PartitionStatement`.** Given any list of deterministic modules
`calleeMods` (with unique names, containing `"partition"` and `"readPartitionInput"` and not
`"flowRunner"`) whose linked program `linkWithFlowSolver (partitionEntryMod :: calleeMods) Q`
implements `partitionSpec` at `"partition"` with arc constant `C` and other-work constant `C_w`,
Theorem 2 (`PartitionStatement`) holds. -/
theorem partitionStatement_of_partitionSpec
    (calleeMods : List (Module String))
    (hnd : (linkNames (partitionEntryMod :: calleeMods)).Nodup)
    (hnoRand : ∀ m ∈ calleeMods, m.NoRand)
    (hioMem : ioMod ∈ calleeMods)
    (C C_w : ℕ)
    (hpartMeets : ∀ (Q : Program) (c' : ℕ) (T : Network → ℕ),
      Q.IsDeterministic → SolvesMinCostFlow Q c' T →
      let p := linkWithFlowSolver (partitionEntryMod :: calleeMods) Q
      ∀ w : ℕ,
        Meets w p (linkIndex (partitionEntryMod :: calleeMods) "partition")
          ((partitionSpec w c' T (flowDebtFactor Q) C).withCost fun x _ =>
            C_w * (x.G.n + x.G.m * lg x.k * lg x.G.m ^ 2 + 1))) :
    PartitionStatement := by
  let mods := partitionEntryMod :: calleeMods
  refine ⟨fun Q _ => linkWithFlowSolver mods Q, partitionWordConst,
    max C (C_w + 217), ?_⟩
  intro Q c' hdet
  refine ⟨?_, flowDebtFactor Q, ?_⟩
  · apply linkWithFlowSolver_isDeterministic
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact partitionEntryMod_noRand
    · exact hnoRand m hm'
  · intro T hQ G hG k hk ω
    let p := linkWithFlowSolver mods Q
    let w := wordSize (partitionWordConst c') (k :: G.encode)
    have hp0 : p.procs[0]? = some (partitionEntry
        (linkIndex mods "readPartitionInput")
        (linkIndex mods "partition")
        (linkIndex mods "copyBlock")) :=
      linkWithFlowSolver_proc0 partitionEntryMod calleeMods rfl Q
    have hcopyProc : p.procs[linkIndex mods "copyBlock"]? = some copyBlock := by
      have hpl := linkWithFlowSolver_placed hnd (m := partitionEntryMod)
        (List.mem_cons_self ..) Q
      exact hpl.get (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hreadProc : p.procs[linkIndex mods "readPartitionInput"]? = some readPartitionInput := by
      have hpl := linkWithFlowSolver_placed hnd (m := ioMod)
        (List.mem_cons_of_mem _ hioMem) Q
      exact hpl.get (List.mem_cons_self ..)
    have hEntry : Meets w p 0
        (entryDebtSpec w (PartitionEntryPre w c') (partitionEntryBudget C_w)
          (fun L => flowDebtFactor Q * flowCost T L) (PartitionEntryGood C)) :=
      partitionEntry_meets hp0
        (readPartitionInput_meets hreadProc)
        (hpartMeets Q c' T hdet hQ w)
        (copyBlock_meets hcopyProc)
    have ⟨hFit1, hFit2, hFit3⟩ := partitionEntry_wordSize_fit c' G k
    have hPre : PartitionEntryPre w c' (k :: G.encode) :=
      ⟨G, k, rfl, hG, hk, hFit1, hFit2, hFit3⟩
    obtain ⟨out, cost, L, hrun, hgood, hcost⟩ :=
      runsTo_of_meets_entryDebt_wordSize (one_le_partitionWordConst c') hPre hEntry ω
    obtain ⟨hans, hL_adm, hL_arcs⟩ := hgood G k rfl hG hk
    refine ⟨out, cost, L, hrun, hans, hL_adm, ?_, ?_⟩
    · exact le_trans hL_arcs (Nat.mul_le_mul_right _ (le_max_left C _))
    · have hbud : partitionEntryBudget C_w (k :: G.encode) =
          C_w * (G.n + G.m * lg k * lg G.m ^ 2 + 1) + 55 * G.m + 160 := rfl
      rw [hbud] at hcost
      have hlg : 1 ≤ lg k * lg G.m ^ 2 := by
        have h1 : 1 ≤ lg k := le_max_left 1 _
        have h2 : 1 ≤ lg G.m := le_max_left 1 _
        calc 1 = 1 * (1 * 1) := by ring
          _ ≤ lg k * (lg G.m * lg G.m) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
          _ = lg k * lg G.m ^ 2 := by ring
      have hm_le : G.m ≤ G.m * lg k * lg G.m ^ 2 := by
        calc G.m = G.m * 1 := by ring
          _ ≤ G.m * (lg k * lg G.m ^ 2) := Nat.mul_le_mul_left G.m hlg
          _ = G.m * lg k * lg G.m ^ 2 := by ring
      set X := G.n + G.m * lg k * lg G.m ^ 2 + 1
      have h55 : 55 * G.m + 162 ≤ 217 * X := by omega
      have hC_ge : C_w + 217 ≤ max C (C_w + 217) := le_max_right C _
      have htot : C_w * X + 55 * G.m + 160 + 2 ≤ max C (C_w + 217) * X := by
        calc C_w * X + 55 * G.m + 160 + 2
            ≤ C_w * X + 217 * X := by omega
          _ = (C_w + 217) * X := by ring
          _ ≤ max C (C_w + 217) * X := Nat.mul_le_mul_right X hC_ge
      change cost ≤ max C (C_w + 217) * X + flowDebtFactor Q * flowCost T L
      omega

end Arboricity.Full
