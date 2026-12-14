module

public import Arboricity.Cited.BitLengthProg
public import Arboricity.Cited.EncodeProg
public import Arboricity.Cited.DecodeProg
public import WordRAM.Sep.BridgeRunner
public import WordRAM.Sep.Entry
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# The minimum-cost flow bridge program

This file assembles the complete deterministic WordRAM program `bridgeProgram P_mcf c_mcf` that
solves flow networks in `Arboricity.Network.encode` format by translating them to
`MinCostFlow.Instance.encode`, running `P_mcf` via `WordRAM.runner`, and decoding the resulting
limb-encoded minimum-cost flow back into `(List.range N.arcs.length).map f`.

* `entrySpecOn` and `runsTo_of_meets_entryOn`: general entry theorem for whole-program
  specifications restricted to inputs satisfying a validity predicate `Valid`.
* `bridgeProgram`: links `mainMod`, `bitLengthMod`, `encodeMod`, `decodeMod`, and
  `WordRAM.Std.bitsMod`, followed by `runner P_mcf c_mcf runnerIdx`.
* `bridgeProgram_isDeterministic`: if `P_mcf` is deterministic, so is `bridgeProgram P_mcf c_mcf`.
* `bridgeProgram_runsTo`: given a `RunsTo` guarantee for `P_mcf` on `(toInstance N).encode` within
  `T_mcf` steps, `bridgeProgram P_mcf c_mcf` runs at word size `wordSize (3 * c_mcf + 4) N.encode`
  and returns `(List.range N.arcs.length).map f` for an integral minimum-cost flow `f` of `N`,
  within `bridgeCost P_mcf c_mcf T_mcf N` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Arboricity.Cited

/-! ## Restricted-input entry theorem -/

/-- Specification of procedure `0` for inputs satisfying `Valid input`. -/
def entrySpecOn (w : ℕ) (Valid : List ℕ → Prop) (T : List ℕ → ℕ)
    (Good : List ℕ → List ℕ → Prop) : Spec (List ℕ) where
  pre input args := ⌜args = [input.length] ∧ Valid input⌝ * $ (T input : ℤ) *
    (Assn.list 0 input * Assn.free input.length (2 ^ w - input.length))
  post input _ v := ⨆ out : List ℕ, ⌜v = out.length ∧ Good input out⌝ * Assn.list 0 out

/-- Entry theorem for `entrySpecOn`: if procedure `0` meets `entrySpecOn w Valid T Good`, then
on every valid input of words whose length is a word, the program halts with a `Good` output in at
most `T input + 2` steps. -/
theorem runsTo_of_meets_entryOn {w : ℕ} {p : Program} {Valid : List ℕ → Prop} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} (hp : Meets w p 0 (entrySpecOn w Valid T Good))
    {input : List ℕ} (hvalid : Valid input) (hlen : input.length < 2 ^ w)
    (hwords : ∀ x ∈ input, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T input + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [input.length] = argRegs [input.length]⌝ *
      (entrySpecOn w Valid T Good).pre input [input.length]) h (T input) :=
    Assn.pure_mul_apply.mpr ⟨rfl, Assn.pure_credits_apply.mpr
      ⟨⟨rfl, hvalid⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ :=
    (ht input [input.length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const input.length] + k + 1, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[input.length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
        hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size]
    omega

/-! ## Program definition and linking -/

/-- Entry procedure of the minimum-cost flow bridge: computes `limbWidth`, encodes `toInstance N`,
runs the `MinCostFlow` solver via `runner`, and decodes the flow into `mem[0 .. m - 1]`. -/
wram_def mainBody (compBL : ℕ) (log2 : ℕ) (encInst : ℕ) (runIdx : ℕ) (decFlow : ℕ) (len) {
  z := compBL(0)
  k := log2(z)
  k := k + 1
  base := 1 <<< k
  endPtr := encInst(0, len, k, base)
  inLen := endPtr - len
  nextH := runIdx(len, inLen, endPtr)
  m := mem[1]
  r := decFlow(endPtr + 2, 0, m, base)
  return m
}

/-- The helper modules linked after `mainMod`. -/
def helperMods : List (Module String) :=
  [bitLengthMod, encodeMod, decodeMod, WordRAM.Std.bitsMod]

/-- The procedure index where `runner` is placed. -/
def runnerIdx : ℕ :=
  1 + (linkProcs helperMods).length

/-- The entry module calling the helper procedures and `runner`. -/
def mainMod : Module String :=
  ⟨[("main", fun idx => mainBody (idx "computeBitLength") (idx "log2")
      (idx "encodeInstance") runnerIdx (idx "decodeFlow"))]⟩

/-- All modules before `runner`. -/
def bridgeMods : List (Module String) :=
  mainMod :: helperMods

/-- The linked base program (without `runner`). -/
def bridgeBase : Program :=
  link bridgeMods

/-- The full bridge program wrapping `P_mcf` (at word-size constant `c_mcf`). -/
def bridgeProgram (P_mcf : Program) (c_mcf : ℕ) : Program :=
  ⟨bridgeBase.procs ++ runner P_mcf c_mcf runnerIdx⟩

/-! ## Determinism -/

private theorem relocStmt_noRand {R b : ℕ} {s : Stmt} (h : s.NoRand) :
    (relocStmt R b s).NoRand := by
  induction s with
  | nop => trivial
  | assign _ _ => trivial
  | store _ _ => trivial
  | rand _ => cases h
  | seq s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | cond _ s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | loop _ body ih => exact ih h
  | call _ _ _ => trivial
  | ret _ => trivial

private theorem computeWordSizeStmt_noRand (c a l w W t1 t2 t3 : ℕ) :
    (computeWordSizeStmt c a l w W t1 t2 t3).NoRand := by
  cases c <;> simp [computeWordSizeStmt, Stmt.NoRand]

private theorem copyWordsStmt_noRand (s d l i : ℕ) :
    (copyWordsStmt s d l i).NoRand := by
  simp [copyWordsStmt, Stmt.NoRand]

private theorem runner_noRand {Q : Program} (hQ : Q.IsDeterministic) (c b : ℕ) :
    ∀ s ∈ runner Q c b, s.NoRand := by
  intro s hs
  simp only [runner, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨t, ht, rfl⟩
  · simp only [runnerEntry, Stmt.NoRand, true_and, and_true]
    exact ⟨computeWordSizeStmt_noRand _ _ _ _ _ _ _ _, copyWordsStmt_noRand _ _ _ _⟩
  · exact relocStmt_noRand (hQ t ht)

private theorem mainMod_noRand : mainMod.NoRand := by
  wram_no_rand

private theorem bitsMod_noRand : WordRAM.Std.bitsMod.NoRand := by
  wram_no_rand

/-- If `P_mcf` is deterministic, then `bridgeProgram P_mcf c_mcf` is deterministic. -/
theorem bridgeProgram_isDeterministic {P_mcf : Program} (hdet : P_mcf.IsDeterministic)
    (c_mcf : ℕ) : (bridgeProgram P_mcf c_mcf).IsDeterministic := by
  have hbase : bridgeBase.IsDeterministic := by
    unfold bridgeBase bridgeMods helperMods
    have h1 := mainMod_noRand
    have h2 := bitLengthMod_noRand
    have h3 := encodeMod_noRand
    have h4 := decodeMod_noRand
    have h5 := bitsMod_noRand
    wram_no_rand
  intro s hs
  simp only [bridgeProgram, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact hbase s h1
  · exact runner_noRand hdet c_mcf runnerIdx s h2

/-! ## Placement lemmas -/

private theorem bridgeMods_nodup : (linkNames bridgeMods).Nodup :=
  nodup_of_check (by decide)

private theorem bridgeBase_length : bridgeBase.procs.length = runnerIdx := by
  rfl

private theorem bridgeProgram_placed {m : Module String} (hm : m ∈ bridgeMods)
    (P_mcf : Program) (c_mcf : ℕ) :
    m.Placed (bridgeProgram P_mcf c_mcf) (linkIndex bridgeMods) := by
  have hpl := link_placed bridgeMods_nodup hm
  intro n b hq
  have hget : bridgeBase.procs[linkIndex bridgeMods n]? = some (b (linkIndex bridgeMods)) :=
    hpl.get hq
  have hlt : linkIndex bridgeMods n < bridgeBase.procs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hget
    cases hget
  show (bridgeBase.procs ++ runner P_mcf c_mcf runnerIdx)[linkIndex bridgeMods n]? =
    some (b (linkIndex bridgeMods))
  rw [List.getElem?_append_left hlt]
  exact hget

private theorem bridgeProgram_main (P_mcf : Program) (c_mcf : ℕ) :
    (bridgeProgram P_mcf c_mcf).procs[0]? =
      some (mainBody (linkIndex bridgeMods "computeBitLength")
        (linkIndex bridgeMods "log2") (linkIndex bridgeMods "encodeInstance")
        runnerIdx (linkIndex bridgeMods "decodeFlow")) := by
  have h := (link_hasAt [] helperMods mainMod).head
  have h0 : (0 : ℕ) < bridgeBase.procs.length := by rw [bridgeBase_length]; decide
  show (bridgeBase.procs ++ runner P_mcf c_mcf runnerIdx)[0]? = _
  rw [List.getElem?_append_left h0]
  exact h

private theorem bridgeProgram_runner (P_mcf : Program) (c_mcf : ℕ) :
    (bridgeProgram P_mcf c_mcf).HasAt runnerIdx (runner P_mcf c_mcf runnerIdx) := by
  rw [← bridgeBase_length]
  exact Program.hasAt_append_right (Program.hasAt_self _)

/-! ## Helper lemmas for decoding length and list splitting -/

private theorem digits_length_mono {b x y : ℕ} (hb : 1 < b) (hxy : x ≤ y) :
    (Nat.digits b x).length ≤ (Nat.digits b y).length := by
  rw [Nat.digits_length_le_iff hb]
  exact lt_of_le_of_lt hxy ((Nat.digits_length_le_iff hb y).mp le_rfl)

private theorem encNat_flow_length_le_encode (N : Network) (f : Fin N.arcs.length → ℕ)
    (hcap : ∀ j : Fin N.arcs.length, f j ≤ N.arcs[j.1].capacity) :
    (((List.finRange N.arcs.length).map f).flatMap (encNat (toInstance N).limbWidth)).length ≤
      (toInstance N).encode.length := by
  set k := (toInstance N).limbWidth
  have hk : 1 ≤ k := by have := three_le_toInstance_limbWidth N; omega
  have hb : 1 < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  rw [toInstance_encode_eq]
  simp only [List.length_cons, List.length_append]
  suffices h : (((List.finRange N.arcs.length).map f).flatMap (encNat k)).length ≤
      (N.arcs.flatMap (edgeEncode k)).length by
    dsimp only [k] at h ⊢
    omega
  have hsum_le : ∀ (m : ℕ) (as : List Arc) (hm : m = as.length) (g : Fin m → ℕ),
      (∀ j : Fin m, g j ≤ (as[j.1]'(hm ▸ j.2)).capacity) →
      (((List.finRange m).map g).flatMap (encNat k)).length ≤
        (as.flatMap (edgeEncode k)).length := by
    intro m as hm g hg
    subst hm
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
        List.flatMap_cons, List.length_append]
      have h0 : (encNat k (g 0)).length ≤ (edgeEncode k a).length := by
        have hle : g 0 ≤ a.capacity := hg 0
        have hd := digits_length_mono hb hle
        simp only [encNat_eq, edgeEncode, MinCostFlow.encodeInt, List.length_cons,
          List.length_append, Int.natAbs_natCast]
        omega
      have hrest := ih (fun j => g j.succ) (fun j => by simpa using hg j.succ)
      have hmap_eq : (List.finRange as.length).map (g ∘ Fin.succ) =
          (List.finRange as.length).map (fun j => g j.succ) := rfl
      rw [hmap_eq]
      omega
  exact hsum_le N.arcs.length N.arcs rfl f hcap

private theorem list_split_take_drop (a : ℕ) (l : List ℕ) (m : ℕ) (hm : m ≤ l.length) :
    Assn.list a l = Assn.list a (l.take m) * Assn.list (a + m) (l.drop m) := by
  conv_lhs => rw [← List.take_append_drop m l]
  rw [Assn.list_append, List.length_take_of_le hm]

private theorem seq_cons_eq (a x : ℕ) (xs : List ℕ) :
    Assn.seq a (x :: xs) = (a ↦ (x :: xs).length) * ((a + 1) ↦ x) * Assn.list (a + 2) xs := by
  rw [Assn.seq, Assn.list_cons, show a + 1 + 1 = a + 2 by omega, mul_assoc]

/-! ## Entry cost and main verification theorem -/

/-- Upper bound on the steps of `bridgeProgram P_mcf c_mcf` on network `N`, given an upper bound
`T_mcf` on the steps of `P_mcf` on `(toInstance N).encode`. -/
def bridgeCost (P_mcf : Program) (c_mcf T_mcf : ℕ) (N : Network) : ℕ :=
  60 * (toInstance N).bitLength + 100 * (toInstance N).encode.length +
    runnerScale P_mcf *
      (T_mcf + (toInstance N).encode.length + wordSize c_mcf (toInstance N).encode + 1) + 600

/-- Procedure `0` of `bridgeProgram P_mcf c_mcf` meets `entrySpecOn` for the single network `N`. -/
theorem bridgeProgram_meets_entry {P_mcf : Program} {c_mcf T_mcf : ℕ} (hc : 1 ≤ c_mcf)
    {N : Network} (hfeas : N.IsFeasible)
    (hrun : ∀ ω' : ℕ → Bool, ∃ out cost,
      RunsTo (wordSize c_mcf (toInstance N).encode) P_mcf (toInstance N).encode ω' out cost ∧
        cost ≤ T_mcf ∧ (toInstance N).IsCorrectAnswer out) :
    let w := wordSize (3 * c_mcf + 4) N.encode
    Meets w (bridgeProgram P_mcf c_mcf) 0
      (entrySpecOn w (fun x => x = N.encode) (fun _ => bridgeCost P_mcf c_mcf T_mcf N)
        (fun _ out => ∃ f, N.IsMinCostFlow f ∧ out = (List.range N.arcs.length).map f)) := by
  intro w
  set p := bridgeProgram P_mcf c_mcf
  set idx := linkIndex bridgeMods
  -- Assemble `Meets` hypotheses for every callee
  have hbits_pl := bridgeProgram_placed (m := WordRAM.Std.bitsMod) (by unfold bridgeMods helperMods; wram_module_mem) P_mcf c_mcf
  have hbl_pl := bridgeProgram_placed (m := bitLengthMod) (by unfold bridgeMods helperMods; wram_module_mem) P_mcf c_mcf
  have henc_pl := bridgeProgram_placed (m := encodeMod) (by unfold bridgeMods helperMods; wram_module_mem) P_mcf c_mcf
  have hdec_pl := bridgeProgram_placed (m := decodeMod) (by unfold bridgeMods helperMods; wram_module_mem) P_mcf c_mcf
  have hbitLen : Meets w p (idx "bitLength")
      ((WordRAM.Std.bitLengthSpec w).withCost fun x _ => 12 * Nat.size x + 10) :=
    WordRAM.Std.bitLength_meets (hbits_pl.get (n := "bitLength")
      (b := fun _ => WordRAM.Std.bitLength) (by simp [WordRAM.Std.bitsMod]))
  have hlog2 : Meets w p (idx "log2")
      ((WordRAM.Std.log2Spec w).withCost fun x _ => 12 * Nat.size x + 17) :=
    WordRAM.Std.log2_meets (hbits_pl.get (n := "log2")
      (b := fun idx => WordRAM.Std.log2 (idx "bitLength")) (by simp [WordRAM.Std.bitsMod])) hbitLen
  have harcsBL : Meets w p (idx "arcsBitLength") (arcsBitLengthSpec w) :=
    arcsBitLength_meets (hbl_pl.get (n := "arcsBitLength")
      (b := fun idx => arcsBitLength (idx "log2")) (by simp [bitLengthMod])) hlog2
  have hsupBL : Meets w p (idx "supplyBitLength") (supplyBitLengthSpec w) :=
    supplyBitLength_meets (hbl_pl.get (n := "supplyBitLength")
      (b := fun idx => supplyBitLength (idx "log2")) (by simp [bitLengthMod])) hlog2
  have hcompBL : Meets w p (idx "computeBitLength") (computeBitLengthSpec w) :=
    computeBitLength_meets (hbl_pl.get (n := "computeBitLength")
      (b := fun idx => computeBitLength (idx "log2") (idx "arcsBitLength") (idx "supplyBitLength"))
      (by simp [bitLengthMod])) hlog2 harcsBL hsupBL
  have hwi : Meets w p (idx "writeInt") (writeIntSpec w) :=
    writeInt_meets (henc_pl.get (n := "writeInt") (b := fun _ => writeInt) (by simp [encodeMod]))
  have hea : Meets w p (idx "encodeArcs") (encodeArcsSpec w) :=
    encodeArcs_meets (henc_pl.get (n := "encodeArcs")
      (b := fun idx => encodeArcs (idx "writeInt")) (by simp [encodeMod])) hwi
  have hes : Meets w p (idx "encodeSupply") (encodeSupplySpec w) :=
    encodeSupply_meets (henc_pl.get (n := "encodeSupply")
      (b := fun idx => encodeSupply (idx "writeInt")) (by simp [encodeMod])) hwi
  have hencInst : Meets w p (idx "encodeInstance") (encodeInstanceSpec w) :=
    encodeInstance_meets (henc_pl.get (n := "encodeInstance")
      (b := fun idx => encodeInstance (idx "encodeArcs") (idx "encodeSupply"))
      (by simp [encodeMod])) hea hes
  have hdv : Meets w p (idx "decodeVal") (decodeValSpec w) :=
    decodeVal_meets (hdec_pl.get (n := "decodeVal") (b := fun _ => decodeVal) (by simp [decodeMod]))
  have hdecFlow : Meets w p (idx "decodeFlow") (decodeFlowSpec w) :=
    decodeFlow_meets (hdec_pl.get (n := "decodeFlow")
      (b := fun idx => decodeFlow (idx "decodeVal")) (by simp [decodeMod])) hdv
  have hrunner : Meets w p runnerIdx
      (runnerSpec w c_mcf P_mcf (fun _ => T_mcf) (fun _ out => (toInstance N).IsCorrectAnswer out)) :=
    runner_meets hc (bridgeProgram_runner P_mcf c_mcf)
  have hp : p.procs[0]? = some (mainBody (idx "computeBitLength") (idx "log2")
      (idx "encodeInstance") runnerIdx (idx "decodeFlow")) :=
    bridgeProgram_main P_mcf c_mcf
  -- Enter procedure 0
  sep_enter input with hinput
  subst hinput
  have hroom := wordSize_room hc N
  change N.encode.length + (toInstance N).encode.length +
        2 ^ (wordSize c_mcf (toInstance N).encode + 1) + 2 ≤ 2 ^ w ∧
      2 ^ (toInstance N).limbWidth < 2 ^ w ∧
      (toInstance N).bitLength < 2 ^ w ∧
      16 < 2 ^ w at hroom
  obtain ⟨hroom_mem, hroom_base, hroom_bl, hroom_16⟩ := hroom
  have hk_ge : 3 ≤ (toInstance N).limbWidth := three_le_toInstance_limbWidth N
  have hk_lt : (toInstance N).limbWidth < 2 ^ w :=
    lt_of_lt_of_le Nat.lt_two_pow_self hroom_base.le
  have hlen_in : N.encode.length = 2 + 5 * N.arcs.length + 2 * N.nodes := length_encode N
  have hsz_bl : Nat.size (toInstance N).bitLength ≤ (toInstance N).bitLength := by
    have h1 := size_le_log_two_add_one (toInstance N).bitLength
    have h3 := four_le_toInstance_bitLength N
    have hlt : Nat.log 2 (toInstance N).bitLength < 2 ^ Nat.log 2 (toInstance N).bitLength :=
      Nat.lt_two_pow_self
    have hle : 2 ^ Nat.log 2 (toInstance N).bitLength ≤ (toInstance N).bitLength :=
      Nat.pow_log_le_self 2 (by omega)
    omega
  -- 1. `z := compBL(0)`
  have hpow'_pos : 1 ≤ 2 ^ (wordSize c_mcf (toInstance N).encode + 1) := Nat.one_le_two_pow
  sep_step from (0, N)
  -- 2. `k := log2(z)`
  sep_step from (toInstance N).bitLength
  subst hk
  -- 3. `k := k + 1`
  have hk_eq : Nat.log 2 (toInstance N).bitLength + 1 = (toInstance N).limbWidth := rfl
  have hk1_lt : Nat.log 2 (toInstance N).bitLength + 1 < 2 ^ w := hk_eq ▸ hk_lt
  sep_step
  -- 4. `base := 1 <<< k`
  have hshl : (1 : ℕ) <<< (Nat.log 2 (toInstance N).bitLength + 1) = 2 ^ (toInstance N).limbWidth := by
    rw [hk_eq, Nat.shiftLeft_eq, one_mul]
  have hshl_lt : (1 : ℕ) <<< (Nat.log 2 (toInstance N).bitLength + 1) < 2 ^ w :=
    hshl.symm ▸ hroom_base
  sep_step
  subst hk
  rw [hshl]
  -- 5. `endPtr := encInst(0, len, k, base)`
  have hei_src : 0 + N.encode.length < 2 ^ w := by omega
  have hei_rem : (toInstance N).encode.length ≤ 2 ^ w - N.encode.length := by omega
  have hei_dst : N.encode.length + (toInstance N).encode.length < 2 ^ w := by omega
  sep_step from (⟨0, N.encode.length, N, 2 ^ w - N.encode.length⟩ : EncodeInstanceArg)
  subst hendPtr
  -- 6. `inLen := endPtr - len`
  sep_step
  have hinLen_eq : N.encode.length + (toInstance N).encode.length - N.encode.length =
      (toInstance N).encode.length := by omega
  simp only [hinLen_eq] at hinLen
  subst hinLen
  -- 7. `nextH := runIdx(len, inLen, endPtr)`
  have hsub_free : 2 ^ w - N.encode.length - (toInstance N).encode.length =
      2 ^ w - (N.encode.length + (toInstance N).encode.length) := by omega
  rw [hsub_free]
  sep_step from (N.encode.length, (toInstance N).encode,
      N.encode.length + (toInstance N).encode.length)
  -- Extract the optimal flow `f` from `IsCorrectAnswer`
  have hout_ans : (toInstance N).IsCorrectAnswer out := by assumption
  obtain ⟨f, hf_min, hf_cap, hout_eq⟩ := isCorrectAnswer_gives_minCostFlow hfeas hout_ans
  let vals : List ℕ := (List.finRange N.arcs.length).map f
  have hvals_len : vals.length = N.arcs.length := by simp [vals]
  have hout_vals : out = 1 :: vals.flatMap (encNat (toInstance N).limbWidth) := by
    rw [hout_eq]
    congr 1
    simp only [vals, List.flatMap_map]
    rfl
  have hvals_enc_le : (vals.flatMap (encNat (toInstance N).limbWidth)).length ≤
      (toInstance N).encode.length := encNat_flow_length_le_encode N f hf_cap
  have hw'_gt : (toInstance N).encode.length < 2 ^ wordSize c_mcf (toInstance N).encode :=
    Link.length_lt_two_pow_wordSize hc (toInstance N).encode
  have hpow'_eq : 2 ^ (wordSize c_mcf (toInstance N).encode + 1) =
      2 * 2 ^ wordSize c_mcf (toInstance N).encode := by rw [Nat.pow_succ, Nat.mul_comm]
  have hvals_fit : N.encode.length + (toInstance N).encode.length + 2 +
      (vals.flatMap (encNat (toInstance N).limbWidth)).length < 2 ^ w := by omega
  have hvals_words : ∀ v ∈ vals, v < 2 ^ w := by
    intro v hv
    simp only [vals, List.mem_map] at hv
    obtain ⟨j, -, rfl⟩ := hv
    have hcap_j : f j ≤ N.arcs[j.1].capacity := hf_cap j
    have hmem_enc : N.arcs[j.1].capacity ∈ N.encode := by
      rw [encode_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨N.arcs[j.1], List.getElem_mem j.2, by simp [arcWords]⟩)))
    have hlt_enc : N.arcs[j.1].capacity < 2 ^ w :=
      Link.mem_lt_two_pow_wordSize (by omega) hmem_enc
    omega
  rw [hout_vals]
  sep_apply seq_cons_eq (N.encode.length + (toInstance N).encode.length) 1
    (vals.flatMap (encNat (toInstance N).limbWidth))
  -- 8. `m := mem[1]`
  have hget1 : N.encode[1]'(by omega) = N.arcs.length := by simp [encode_eq]
  sep_step
  simp only [hget1] at hm
  subst hm
  -- 9. Split `N.encode` at `m = N.arcs.length` and call `decFlow`
  sep_apply list_split_take_drop 0 N.encode N.arcs.length (by omega)
  have hdf_old : (N.encode.take N.arcs.length).length = vals.length := by
    rw [List.length_take_of_le (by omega), hvals_len]
  have hdf_k : 1 ≤ (toInstance N).limbWidth := by omega
  have hdf_len : N.arcs.length = vals.length := hvals_len.symm
  sep_step from (⟨N.encode.length + (toInstance N).encode.length + 2, 0, vals,
     N.encode.take N.arcs.length, (toInstance N).limbWidth⟩ : DecodeFlowArg)
  -- 10. `return m`
  have hvals_range : vals = (List.range N.arcs.length).map
      (fun j => if h : j < N.arcs.length then f ⟨j, h⟩ else 0) := by
    refine List.ext_getElem (by simp [vals]) fun i hi _ => ?_
    have hi' : i < N.arcs.length := by simpa [vals] using hi
    simp [vals, hi']
  have hpost_good : ∃ f', N.IsMinCostFlow f' ∧ vals = (List.range N.arcs.length).map f' :=
    ⟨_, hf_min, hvals_range⟩
  sep_apply (show Assn.block
      (N.encode.length + (toInstance N).encode.length + 1 +
        (1 :: vals.flatMap (encNat (toInstance N).limbWidth)).length)
      (2 ^ wordSize c_mcf (toInstance N).encode -
        (1 :: vals.flatMap (encNat (toInstance N).limbWidth)).length) ≤ 1 * Assn.gc by
    rw [one_mul]; exact (Assn.noDebt_block _ _).le_gc)
  sep_step
  unfold bridgeCost
  omega

/-- **Main bridge execution theorem.** On any feasible network `N` for which `P_mcf` halts with
a correct answer on `(toInstance N).encode` within `T_mcf` steps, `bridgeProgram P_mcf c_mcf` halts
at word size `wordSize (3 * c_mcf + 4) N.encode` with `(List.range N.arcs.length).map f` for an
integral minimum-cost flow `f` of `N`, in at most `bridgeCost P_mcf c_mcf T_mcf N + 2` steps. -/
theorem bridgeProgram_runsTo {P_mcf : Program} {c_mcf T_mcf : ℕ} (hc : 1 ≤ c_mcf)
    {N : Network} (hfeas : N.IsFeasible)
    (hrun : ∀ ω' : ℕ → Bool, ∃ out cost,
      RunsTo (wordSize c_mcf (toInstance N).encode) P_mcf (toInstance N).encode ω' out cost ∧
        cost ≤ T_mcf ∧ (toInstance N).IsCorrectAnswer out) (ω : ℕ → Bool) :
    ∃ out cost,
      RunsTo (wordSize (3 * c_mcf + 4) N.encode) (bridgeProgram P_mcf c_mcf) N.encode ω out cost ∧
      cost ≤ bridgeCost P_mcf c_mcf T_mcf N + 2 ∧
      ∃ f, N.IsMinCostFlow f ∧ out = (List.range N.arcs.length).map f := by
  have hc0 : 1 ≤ 3 * c_mcf + 4 := by omega
  obtain ⟨out, cost, hrt, hgood, hcost⟩ :=
    runsTo_of_meets_entryOn (bridgeProgram_meets_entry hc hfeas hrun) rfl
      (Link.length_lt_two_pow_wordSize hc0 N.encode)
      (fun _ hx => Link.mem_lt_two_pow_wordSize hc0 hx) ω
  exact ⟨out, cost, hrt, hcost, hgood⟩

end Arboricity.Cited
