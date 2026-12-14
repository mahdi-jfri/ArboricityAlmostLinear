module

public import Arboricity.Star.ProgStep1
public import Arboricity.Star.ProgNetwork
public import Arboricity.Star.ProgRecoverTails
public import Arboricity.Star.ProgRecoverColor
public import Arboricity.Star.ProgTight
public import Arboricity.Star.Tight
public import WordRAM.Module

/-!
# Star insertion, Theorem 3 (`starInsert`, `theorem_3`, and `starMod`)

This file assembles the complete Word-RAM algorithm for **Theorem 3**
(Section 3.5) and proves its correctness and running-time bounds:

* `starStep45`: composes Steps 4a (`readTailChoice`), 4b (`recoverColors`), and 5 (`findTightSet`)
  using the scratch region `[h + 2m + n + 1, h + 9n + 69m + 7)` left by `starStep23Solve`, writing
  the recovered coloring at `h` and the tight set `S` as a length-prefixed nodup list at `h + m`,
  in `1350 * m + 480 * n + 1400` (`O(n + m + 1)`) steps.
* `starInsert`: dispatches on `m ≤ k` (Step 1, `starStep1`, no flow call) vs. `k < m`
  (`starStep23Solve` followed by `starStep45`, one admissible flow network with at most `8 * m`
  arcs), running in `starCost x = 5000 * (x.H.n + x.H.m + 1)` (`O(n + m + 1)`) other work plus
  the flow solver's debt.
* `starProg_meets`: proves `starInsert` meets `starProgSpec` (exact match with `Defs.lean`).
* `theorem_3`: proves `starInsert` meets `starSpec` (`IsStarAnswer` via `star_correct_large_k` and
  `star_correct_flow`) with explicit numeral cost `starCost` (no `MeetsO` in the statement, so
  the constant is independent of the word size `w`).
* `starMod`, `starMod_noRand`, `starMod_meets`: links all procedures of Steps 1–3 and the top-level
  driver into a deterministic `Module String` ready to be linked with `readTailChoiceMod`,
  `recoverColorMod`, `tightMod`, `arrayMod`, `adjMod`, `bfsMod`, and `solveNetMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Arboricity.Flow

namespace Arboricity.Star

/-! ### Helper lemmas for `IsStarAnswer` and memory bounds -/

private theorem isWalk_color_congr {G : Multigraph} {c₁ c₂ : ℕ → ℕ}
    (h : ∀ e < G.m, c₁ e = c₂ e) {i u v : ℕ} {steps : List (ℕ × ℕ)}
    (hw : G.IsWalk {e | c₁ e = i} u steps v) :
    G.IsWalk {e | c₂ e = i} u steps v := by
  induction hw with
  | nil u => exact .nil u
  | @cons a b w e rest hmem hj _ ih =>
    have hlt : e < G.m := by
      rcases hj with h1 | h1 <;> exact (List.getElem?_eq_some_iff.mp h1).1
    exact .cons (by change c₂ e = i; rw [← h e hlt]; exact hmem) hj ih

private theorem isStarAnswer_congr {G : Multigraph} {k r : ℕ} {c₁ c₂ : ℕ → ℕ} {S₁ S₂ : Finset ℕ}
    (hc : ∀ e < G.m, c₁ e = c₂ e) (hS : S₁ = S₂)
    (hA : G.IsStarAnswer k r c₁ S₁) : G.IsStarAnswer k r c₂ S₂ := by
  subst hS
  have hcolAt : G.coloredAt r c₂ = G.coloredAt r c₁ := by
    unfold Multigraph.coloredAt
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨he, h1, h2⟩ => ⟨he, by rwa [hc e he], h2⟩,
      fun ⟨he, h1, h2⟩ => ⟨he, by rwa [← hc e he], h2⟩⟩
  have hcolIn : G.coloredInside c₂ S₁ = G.coloredInside c₁ S₁ := by
    unfold Multigraph.coloredInside
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨he, h1, h2⟩ => ⟨he, by rwa [hc e he], h2⟩,
      fun ⟨he, h1, h2⟩ => ⟨he, by rwa [← hc e he], h2⟩⟩
  refine {
    colors_off := ⟨⟨fun e he => by rw [← hc e he]; exact hA.colors_off.1.1 e he,
      fun i hi1 hik u steps ⟨hw, h2, hc'⟩ =>
        hA.colors_off.1.2 i hi1 hik u steps
          ⟨isWalk_color_congr (fun e he => (hc e he).symm) hw, h2, hc'⟩⟩,
      fun e he hnm => by rw [← hc e he]; exact hA.colors_off.2 e he hnm⟩
    maximal := fun c'' hc'' => by rw [hcolAt]; exact hA.maximal c'' hc''
    subset := hA.subset
    root_mem := hA.root_mem
    tight := ⟨hA.tight.1, by rw [hcolIn]; exact hA.tight.2⟩
    uncolored_inside := fun e he h0 => hA.uncolored_inside e he (by rwa [hc e he])
    eq_singleton := fun hall => hA.eq_singleton fun e he => by rw [hc e he]; exact hall e he
  }

/-- Bridging lemma: `StarProgResult` implies `IsStarAnswer` via `star_correct_large_k` (when
`m ≤ k`) and `star_correct_flow` (when `k < m`). -/
theorem starProgResult_isStarAnswer {x : StarInput} {c'f : ℕ → ℕ} {sList : List ℕ}
    {L : List Network} (hV : x.H.IsValid) (hr : x.r < x.H.n)
    (hcol : x.H.IsColoringOff x.k x.c {x.r})
    (hres : StarProgResult x c'f sList L) :
    x.H.IsStarAnswer x.k x.r c'f sList.toFinset := by
  rcases hres with ⟨hmk, _, hc, hS⟩ | ⟨_, S, f, _, hf, hc, hS⟩
  · exact isStarAnswer_congr (fun e he => (hc e he).symm) hS.symm
      (star_correct_large_k hV hr hmk)
  · exact isStarAnswer_congr (fun e he => (hc e he).symm) hS.symm
      (star_correct_flow hV hr hcol S hf)

private theorem free_to_block_split {h m n : ℕ} :
    Assn.free h (m + n + 1) ≤ Assn.block h m * Assn.block (h + m) (n + 1) := by
  rw [show m + n + 1 = m + (n + 1) by omega, Assn.free_add]
  have h1 : Assn.free h m ≤ Assn.block h m := Assn.le_iSup_of (List.replicate m 0) (by simp [Assn.free])
  have h2 : Assn.free (h + m) (n + 1) ≤ Assn.block (h + m) (n + 1) :=
    Assn.le_iSup_of (List.replicate (n + 1) 0) (by simp [Assn.free])
  exact Assn.mul_le_mul_of_le h1 h2

private theorem se_edgeCells_mul_free_top {w : ℕ} {p : Program} {names : List String}
    {vals : List ℕ} {c : ℤ} {eAddr cAddr h : ℕ} {l₁ l₂ : List ℕ} {s : Stmt}
    {Q : Outcome → Regs → Assn} (hl : l₁ ≠ []) (hH : h ≤ 2 ^ w)
    (ht : eAddr + l₁.length ≤ h →
      SE w p names vals c [Assn.list eAddr l₁, Assn.list cAddr l₂, Assn.free h (2 ^ w - h)] s Q) :
    SE w p names vals c [Assn.list eAddr l₁, Assn.list cAddr l₂, Assn.free h (2 ^ w - h)] s Q := by
  unfold SE at ht ⊢
  refine Tri.of_wordFact (fun ρ => ?_) ht
  refine ((WordFact.list_mul_free_top hl hH).mul_left
    (⌜ρ = argRegs vals⌝ * $ c * Assn.list cAddr l₂)).of_le ?_
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact le_of_eq (by ac_rfl)

/-! ### Part 1: Steps 4 and 5 composition (`starStep45`) -/

/-- Run Steps 4a (`readTailChoice`), 4b (`recoverColors`), and 5 (`findTightSet`) using the
scratch block `[scrAddr, scrAddr + 8n + 67m + 6)` left by `starStep23Solve`. Writes the new
coloring at `cOutAddr` and the tight set `S` as a length-prefixed nodup list at `sOutAddr`. -/
wram_def starStep45 (readTailsP recoverP tightP : ℕ)
    (eAddr, n, m, r, k, cAddr, origAddr, fAddr, cOutAddr, sOutAddr, scrAddr) {
  actAddr := scrAddr + (n + 1 + m)
  rejAddr := actAddr + (m + 1)
  pairAddr := rejAddr + (m + 1)
  usedAddr := pairAddr + 2 * m
  tightScrAddr := usedAddr + m
  z := readTailsP(eAddr, n, m, r, fAddr, scrAddr, actAddr, rejAddr, pairAddr)
  z := recoverP(scrAddr, scrAddr + n + 1, actAddr, cAddr, origAddr, cOutAddr, usedAddr, m, k)
  z := tightP(eAddr, scrAddr, scrAddr + n + 1, rejAddr, n, m, r, sOutAddr, tightScrAddr)
  return 0
}

/-- Named value for `starStep45`. -/
structure Step45Val where
  H : Multigraph
  r : ℕ
  k : ℕ
  c : ℕ → ℕ
  origBuf : List ℕ
  f : ℕ → ℕ
  a : ℕ

/-- Explicit cost of `starStep45`: `O(n + m + 1)`. -/
def starStep45Cost (n m : ℕ) : ℕ := 1350 * m + 480 * n + 1400

/-- Specification of `starStep45`. -/
def starStep45Spec (w : ℕ) : Spec Step45Val where
  pre v args := ⨆ (eAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ) (fAddr : ℕ)
      (cOutAddr : ℕ) (sOutAddr : ℕ) (scrAddr : ℕ),
    ⌜args = [eAddr, v.H.n, v.H.m, v.r, v.k, cAddr, origAddr, fAddr, cOutAddr, sOutAddr, scrAddr] ∧
      v.H.IsValid ∧ v.r < v.H.n ∧ 1 ≤ v.k ∧ v.k < v.H.m ∧
      v.H.IsColoringOff v.k v.c {v.r} ∧
      IsTailChoice v.H v.k v.r (scanTailChoice v.H v.r v.f) ∧
      IsOrigTailBuf v.H v.r v.c v.origBuf ∧
      2 * v.H.m ≤ v.a ∧
      eAddr + 2 * v.H.m < 2 ^ w ∧
      sOutAddr + v.H.n + 1 < 2 ^ w ∧
      scrAddr + (8 * v.H.n + 67 * v.H.m + 6) < 2 ^ w⌝ *
    Assn.list eAddr (edgeCells v.H.edges) *
    Assn.list cAddr ((List.range v.H.m).map v.c) *
    Assn.list origAddr v.origBuf *
    Assn.list fAddr ((List.range v.a).map v.f) *
    Assn.block cOutAddr v.H.m *
    Assn.block sOutAddr (v.H.n + 1) *
    Assn.block scrAddr (8 * v.H.n + 67 * v.H.m + 6)
  post v args ret := ⨆ (eAddr : ℕ) (cAddr : ℕ) (origAddr : ℕ) (fAddr : ℕ)
      (cOutAddr : ℕ) (sOutAddr : ℕ) (scrAddr : ℕ) (sList : List ℕ),
    ⌜args = [eAddr, v.H.n, v.H.m, v.r, v.k, cAddr, origAddr, fAddr, cOutAddr, sOutAddr, scrAddr] ∧
      ret = 0 ∧
      sList.Nodup ∧
      sList.toFinset = tightSet v.H v.r (scanTailChoice v.H v.r v.f)⌝ *
    Assn.list eAddr (edgeCells v.H.edges) *
    Assn.list cAddr ((List.range v.H.m).map v.c) *
    Assn.list cOutAddr
      ((List.range v.H.m).map (recoverColor v.H v.k v.r v.c (scanTailChoice v.H v.r v.f))) *
    Assn.seq sOutAddr sList

private theorem step45_scratch_split {scrAddr n m k : ℕ} (hkm : k < m) (_hm2 : 2 ≤ m) :
    Assn.block scrAddr (8 * n + 67 * m + 6) =
      Assn.block scrAddr (n + 1 + m) *
      Assn.block (scrAddr + (n + 1 + m)) (m + 1) *
      Assn.block (scrAddr + (n + 1 + m) + (m + 1)) (m + 1) *
      Assn.block (scrAddr + (n + 1 + m) + (m + 1) + (m + 1)) (2 * m) *
      Assn.block (scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m) k *
      Assn.block (scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m + k) (m - k) *
      Assn.block (scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m + m)
        (tightScratchSize n m) *
      Assn.block (scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m + m + tightScratchSize n m)
        (4 * n + 58 * m - 1) := by
  have hsum : 8 * n + 67 * m + 6 =
      (n + 1 + m) + ((m + 1) + ((m + 1) + (2 * m + (k + ((m - k) +
        (tightScratchSize n m + (4 * n + 58 * m - 1))))))) := by
    unfold tightScratchSize; omega
  conv_lhs =>
    rw [hsum,
      Assn.block_add _ (n + 1 + m),
      Assn.block_add _ (m + 1),
      Assn.block_add _ (m + 1),
      Assn.block_add _ (2 * m),
      Assn.block_add _ k,
      Assn.block_add _ (m - k),
      Assn.block_add _ (tightScratchSize n m)]
  have ha1 : scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m + k + (m - k) =
      scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m + m := by omega
  rw [ha1]
  simp only [mul_assoc]

private theorem noDebt_block (a n : ℕ) : Assn.NoDebt (Assn.block a n) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)

private theorem noDebt_seq (a : ℕ) (l : List ℕ) : Assn.NoDebt (Assn.seq a l) :=
  (Assn.noDebt_pointsTo _ _).mul (Assn.noDebt_list _ _)

/-- Explicit cost proof for `starStep45`: `1350 * m + 480 * n + 1400`. -/
theorem starStep45_meets {w : ℕ} {p : Program} {fn readTailsP recoverP tightP : ℕ}
    (hp : p.procs[fn]? = some (starStep45 readTailsP recoverP tightP))
    (hrt : Meets w p readTailsP
      ((readTailChoiceSpec w).withCost fun x _ => readTailChoiceCost x.1.n x.1.m))
    (hrec : Meets w p recoverP
      ((recoverColorsSpec w).withCost fun x _ => recoverColorsCost x.1.H.m))
    (htight : Meets w p tightP
      ((findTightSetSpec w).withCost fun ctx _ => findTightSetCost ctx.H.n ctx.H.m)) :
    Meets w p fn ((starStep45Spec w).withCost fun v _ => starStep45Cost v.H.n v.H.m) := by
  sep_enter v with hV hr hk1 hkm hcol ht horig ha hew hsout hscr
  set n := v.H.n
  set m := v.H.m
  have hm2 : 2 ≤ m := by omega
  have h2w : 2 < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  have hnw : n < 2 ^ w := by omega
  have hmw : m < 2 ^ w := by omega
  sep_apply step45_scratch_split (scrAddr := scrAddr) (n := n) (m := m) (k := v.k) hkm hm2
  -- Compute 5 sub-buffer pointers
  sep_step; subst hactAddr
  sep_step; subst hrejAddr
  sep_step; subst hpairAddr
  sep_step; subst husedAddr
  sep_step; subst htightScrAddr
  -- Call 1: readTailChoice
  have hout_w : scrAddr + n + 1 + m < 2 ^ w := by omega
  have hact_w : scrAddr + (n + 1 + m) + 1 + m < 2 ^ w := by omega
  have hrej_w : scrAddr + (n + 1 + m) + (m + 1) + 1 + m < 2 ^ w := by omega
  have hpair_w : scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m < 2 ^ w := by omega
  sep_step from (v.H, v.r, v.f, v.a)
  -- Call 2: recoverColors
  let ctx : RecoverCtx := ⟨v.H, v.k, v.r, v.c, scanTailChoice v.H v.r v.f⟩
  sep_step from (ctx, v.origBuf)
  -- Call 3: findTightSet
  have hstart_le : start (acceptedByTail v.H (scanTailChoice v.H v.r v.f)) n ≤ m := by
    rw [start_acceptedByTail_eq fun _ hq => scanTailChoice_fst_lt hV hq]
    have := length_acceptedPairs_add_rejectedList v.H (scanTailChoice v.H v.r v.f)
    omega
  have htarg_w : scrAddr + n + 1 + start (acceptedByTail v.H (scanTailChoice v.H v.r v.f)) n < 2 ^ w := by
    omega
  have htscr_w : scrAddr + (n + 1 + m) + (m + 1) + (m + 1) + 2 * m + m +
      tightScratchSize n m < 2 ^ w := by
    unfold tightScratchSize; omega
  let tctx : TightCtx := ⟨v.H, v.k, v.r, scanTailChoice v.H v.r v.f⟩
  sep_step from tctx
  have hS_set : sList.toFinset = tightSet v.H v.r (scanTailChoice v.H v.r v.f) := by assumption
  have hS_nd : sList.Nodup := by assumption
  sep_apply (adj_eq scrAddr (scrAddr + n + 1) n (acceptedByTail v.H (scanTailChoice v.H v.r v.f))).symm
  sep_step
  dsimp only [starStep45Cost, readTailChoiceCost, recoverColorsCost, findTightSetCost, ctx, tctx] at *
  change Assn.NoDebt _
  repeat' first
    | exact Assn.noDebt_credits (by omega)
    | exact Assn.noDebt_list _ _
    | exact noDebt_block _ _
    | exact noDebt_seq _ _
    | apply Assn.NoDebt.mul

/-! ### Part 2: Complete Theorem 3 driver (`starInsert`, `starProg_meets`, `theorem_3`) -/

/-- Complete Theorem 3 algorithm (Section 3.5):
* If `k < m`, run Steps 2–3 + minimum-cost flow (`starStep23Solve`), then Steps 4–5 (`starStep45`),
  returning the heap pointer `h'` after the flow solver.
* If `m ≤ k`, run Step 1 (`starStep1`): assign distinct colors `1, …, m` and `S = {r}`, returning
  `h + m + 2` with no flow call. -/
wram_def starInsert (step1P step23P step45P : ℕ)
    (eAddr, n, m, r, k, cAddr, h) {
  if (k < m) {
    h' := step23P(eAddr, n, m, r, k, cAddr, h)
    z := step45P(eAddr, n, m, r, k, cAddr, h + m + n + 1, h + (9 * n + 69 * m + 7) + 1,
      h, h + m, h + 2 * m + n + 1)
    return h'
  } else {
    h' := step1P(m, r, h)
    return h'
  }
}

/-- Explicit non-flow step bound for Theorem 3 (`O(n + m + 1)`), with numeral constant independent
of the word size `w`, flow solver `Q`, and flow cost `T`. -/
def starCost (x : StarInput) : ℕ := 5000 * (x.H.n + x.H.m + 1)

/-- Program-layer specification proof for `starInsert`: meets `starProgSpec` in `starCost x` other
work plus the flow solver's debt. -/
theorem starProg_meets {w c' D : ℕ} {T : Network → ℕ} {p : Program}
    {fn step1P step23P step45P : ℕ}
    (hp : p.procs[fn]? = some (starInsert step1P step23P step45P))
    (h1 : Meets w p step1P ((starStep1Spec w).withCost fun x _ => 25 * x.1 + 40))
    (h23 : Meets w p step23P
      ((starStep23SolveSpec w c' D T).withCost fun x _ => 3300 * x.H.m + 700))
    (h45 : Meets w p step45P
      ((starStep45Spec w).withCost fun v _ => starStep45Cost v.H.n v.H.m)) :
    Meets w p fn ((starProgSpec w c' T D).withCost fun x _ => starCost x) := by
  sep_enter x with hV hr hk1 hcol hspace hm2
  set n := x.H.n
  set m := x.H.m
  have hscr_lt : h + (9 * n + 69 * m + 7) < 2 ^ w := by
    unfold starSpace starScratchSpace starSolverSpace at hspace; omega
  have hsp_le : h + starSpace c' n m ≤ 2 ^ w := hspace
  sep_step
  · -- Branch 1: `k < m` (Steps 2–5 with one flow call)
    have hkm : x.k < m := hcond
    have hne_edges : edgeCells x.H.edges ≠ [] := by
      intro hnil
      have hlen := length_edgeCells x.H.edges
      rw [hnil, List.length_nil] at hlen
      have hm_eq : x.H.edges.length = m := rfl
      omega
    have hh_le : h ≤ 2 ^ w := by omega
    apply se_edgeCells_mul_free_top hne_edges hh_le
    intro he_le_h
    have hew : eAddr + 2 * m < 2 ^ w := by
      rw [length_edgeCells] at he_le_h
      have hm_eq : x.H.edges.length = m := rfl
      omega
    sep_step from x
    have hvAct : IsActiveVerts x.H x.r vList := by assumption
    have hcnAct : IsActiveColors x.H x.r x.c cnList := by assumption
    have hadm1 : (scanNetwork x.H x.k x.r x.c vList cnList).IsAdmissible := by assumption
    have hf_opt : (scanNetwork x.H x.k x.r x.c vList cnList).IsMinCostFlow f := by assumption
    have harcs_ge : 2 * m ≤ (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length := by assumption
    have harcs_le : (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length ≤ 8 * m := by assumption
    have hh'_lo : h + starScratchSpace n m + 1 +
        (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length ≤ h' := by assumption
    have hh'_hi : h' ≤ h + starSpace c' n m := by assumption
    have hot_l : otBuf.length = m := by assumption
    have hot_spec : ∀ e < m, ¬ x.H.IsMeeting {x.r} e →
        otBuf.getD e 0 = origTail x.H x.r x.c e := by assumption
    let S : StarNetwork x.H x.k x.r x.c := mkStarNetwork (k := x.k) hvAct hcnAct
    have hS_net : S.net = scanNetwork x.H x.k x.r x.c vList cnList := rfl
    have ht_eq : scanTailChoice x.H x.r f = tailChoiceOfFlow S f := rfl
    have ht : IsTailChoice x.H x.k x.r (scanTailChoice x.H x.r f) :=
      (lemma_3_1_part1 hV hcol S hf_opt.1).1
    have horig : IsOrigTailBuf x.H x.r x.c otBuf := ⟨hot_l, hot_spec⟩
    have hsout_w : h + m + n + 1 < 2 ^ w := by omega
    have hscr45_w : h + 2 * m + n + 1 + (8 * n + 67 * m + 6) < 2 ^ w := by omega
    have hfaddr_w : h + (9 * n + 69 * m + 7) + 1 < 2 ^ w := by
      unfold starSpace starScratchSpace starSolverSpace at hspace; omega
    sep_apply (free_to_block_split (h := h) (m := m) (n := n))
    sep_apply (show Assn.list (h + starScratchSpace x.H.n x.H.m + 1)
        ((List.range (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length).map f) =
        Assn.list (h + (9 * n + 69 * m + 7) + 1)
        ((List.range (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length).map f) from rfl)
    let s45Arg : Step45Val :=
      ⟨x.H, x.r, x.k, x.c, otBuf, f, (scanNetwork x.H x.k x.r x.c vList cnList).arcs.length⟩
    sep_step from s45Arg
    have hS_nd : sList.Nodup := by assumption
    have hS_set : sList.toFinset = tightSet x.H x.r (scanTailChoice x.H x.r f) := by assumption
    have hres : StarProgResult x
        (recoverColor x.H x.k x.r x.c (scanTailChoice x.H x.r f)) sList [S.net] :=
      Or.inr ⟨hkm, S, f, rfl, hf_opt, fun _ _ => rfl, hS_set⟩
    have hadm : ∀ N ∈ ([S.net] : List Network), N.IsAdmissible := by
      intro N hN; simp only [List.mem_singleton] at hN; subst hN; exact hadm1
    have hlen : ([S.net] : List Network).length ≤ 1 := by simp
    have harc : arcTotal ([S.net] : List Network) ≤ 8 * m := by
      simpa [arcTotal, hS_net] using harcs_le
    have hh'_lo2 : h + m + 2 ≤ h' := by unfold starScratchSpace at hh'_lo; omega
    have hflow_eq : flowCost T [S.net] = T S.net + S.net.arcs.length := by simp [flowCost]
    sep_step
    sep_exists eAddr, cAddr, h, (recoverColor x.H x.k x.r x.c (scanTailChoice x.H x.r f)), sList, ([S.net] : List Network)
    · dsimp only [starCost, starStep45Cost, s45Arg] at *
      rw [hflow_eq, hS_net]
      omega
  · -- Branch 2: `m ≤ k` (Step 1, no flow call)
    have hmk : m ≤ x.k := by omega
    have hfit1 : h + m + 2 < 2 ^ w := by omega
    have hrw : x.r < 2 ^ w := by omega
    have hsplit : Assn.free h (2 ^ w - h) =
        Assn.free h (m + 2) * Assn.free (h + (m + 2)) (2 ^ w - (h + m + 2)) := by
      have hsum : 2 ^ w - h = (m + 2) + (2 ^ w - (h + m + 2)) := by omega
      conv_lhs => rw [hsum, Assn.free_add]
      rfl
    sep_apply hsplit
    sep_step from (m, x.r, h)
    have haddr_eq : h + (m + 2) = h + m + 2 := by omega
    rw [haddr_eq, ← map_trivialColoring x.H]
    have hres : StarProgResult x (trivialColoring x.H) [x.r] [] :=
      Or.inl ⟨hmk, rfl, fun _ _ => rfl, toFinset_singleton_eq_trivialTightSet x.r⟩
    have hnd : ([x.r] : List ℕ).Nodup := List.nodup_singleton x.r
    have hadm : ∀ N ∈ ([] : List Network), N.IsAdmissible := by simp
    have hlen : ([] : List Network).length ≤ 1 := by simp
    have harc : arcTotal ([] : List Network) ≤ 8 * m := by simp [arcTotal]
    have hhi : h + m + 2 ≤ h + starSpace c' n m := by
      unfold starSpace starScratchSpace starSolverSpace; omega
    sep_step
    sep_exists eAddr, cAddr, h, (trivialColoring x.H), ([x.r] : List ℕ), ([] : List Network)
    · dsimp only [starCost, flowCost]; omega

/-- **Theorem 3** (Section 3):
Given a valid multigraph `H` with `n` vertices and `m` edges, a vertex `r < n`, a positive integer
`k ≥ 1`, and a proper `k`-coloring `c` of `H - r`, `starInsert` computes in `O(n + m + 1)` non-flow
time (`starCost x = 5000 * (n + m + 1)`) and at most one admissible minimum-cost flow network of
at most `8 * m` arcs a coloring `c'` and a tight set `S` satisfying `H.IsStarAnswer k r c' S`. -/
theorem theorem_3 {w c' D : ℕ} {T : Network → ℕ} {p : Program}
    {fn step1P step23P step45P : ℕ}
    (hp : p.procs[fn]? = some (starInsert step1P step23P step45P))
    (h1 : Meets w p step1P ((starStep1Spec w).withCost fun x _ => 25 * x.1 + 40))
    (h23 : Meets w p step23P
      ((starStep23SolveSpec w c' D T).withCost fun x _ => 3300 * x.H.m + 700))
    (h45 : Meets w p step45P
      ((starStep45Spec w).withCost fun v _ => starStep45Cost v.H.n v.H.m)) :
    Meets w p fn ((starSpec w c' T D).withCost fun x _ => starCost x) := by
  have hprog := starProg_meets hp h1 h23 h45
  obtain ⟨body, hproc, ht⟩ := hprog
  refine ⟨body, hproc, fun x args => ?_⟩
  have hwf : ∀ ρ, WordFact w
      (⌜ρ = argRegs args⌝ * (((starSpec w c' T D).withCost fun x _ => starCost x).pre x args))
      (x.H.IsValid ∧ x.r < x.H.n ∧ x.H.IsColoringOff x.k x.c {x.r}) := by
    intro ρ heap c hP _ _ _ _
    obtain ⟨_, hP⟩ := Assn.pure_mul_apply.mp hP
    obtain ⟨_, _, _, _, _, _, _, hpre, _⟩ := Assn.mul_apply.mp hP
    obtain ⟨eAddr, hpre⟩ := (Assn.iSup_apply _ _ _).mp hpre
    obtain ⟨cAddr, hpre⟩ := (Assn.iSup_apply _ _ _).mp hpre
    obtain ⟨h, hpre⟩ := (Assn.iSup_apply _ _ _).mp hpre
    obtain ⟨_, _, _, _, _, _, _, hpre1, _⟩ := Assn.mul_apply.mp hpre
    obtain ⟨_, _, _, _, _, _, _, hpre2, _⟩ := Assn.mul_apply.mp hpre1
    obtain ⟨_, _, _, _, _, _, _, hpre3, _⟩ := Assn.mul_apply.mp hpre2
    exact ⟨hpre3.1.2.1, hpre3.1.2.2.1, hpre3.1.2.2.2.2.1⟩
  refine Tri.of_wordFact hwf fun ⟨hV, hr, hcol⟩ => (ht x args).mono_post fun o _ => ?_
  refine iSup_le fun eAddr => iSup_le fun cAddr => iSup_le fun h =>
    iSup_le fun c'f => iSup_le fun sList => iSup_le fun L => ?_
  refine Assn.le_iSup_of eAddr (Assn.le_iSup_of cAddr (Assn.le_iSup_of h
    (Assn.le_iSup_of c'f (Assn.le_iSup_of sList (Assn.le_iSup_of L ?_)))))
  have hpure : ∀ (P Q : Prop), (P → Q) → (⌜P⌝ : Assn) ≤ ⌜Q⌝ := fun _ _ imp _ _ h =>
    ⟨imp h.1, h.2⟩
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (hpure _ _ ?_) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
  rintro ⟨hargs, hlo, hhi, hres, hnd, hadm, hlen, harc⟩
  exact ⟨hargs, hlo, hhi, starProgResult_isStarAnswer hV hr hcol hres, hnd, hadm, hlen, harc⟩

/-! ### Part 3: Linked `Module String` for Theorem 3 (`starMod`) -/

/-- All procedures of Theorem 3 Steps 1–3 and the top-level driver, by name.
Calls `solveName` (`solveNetMod`), `readTailChoice` (`readTailChoiceMod`),
`recoverColors` (`recoverColorMod`), and `findTightSet` (`tightMod`). -/
def starMod (solveName : String := "solveNet") : Module String :=
  ⟨[("starStep1", fun _ => starStep1),
    ("starGroupOld", fun _ => starGroupOld),
    ("starCompScan", fun _ => starCompScan),
    ("starCompBfs", fun idx => starCompBfs (idx "starCompScan")),
    ("starDirectVisit", fun _ => starDirectVisit),
    ("starDirectScan", fun idx => starDirectScan (idx "starDirectVisit")),
    ("starDirectTree", fun idx => starDirectTree (idx "starDirectScan")),
    ("starAddHalfEdge", fun _ => starAddHalfEdge),
    ("starBuildColorAdj", fun idx => starBuildColorAdj (idx "starAddHalfEdge")),
    ("starFillEdgeCN", fun _ => starFillEdgeCN),
    ("starClearColor", fun _ => starClearColor),
    ("starRootColorComps", fun idx =>
      starRootColorComps (idx "starCompBfs") (idx "starDirectTree")),
    ("starProcessColor", fun idx =>
      starProcessColor (idx "starBuildColorAdj") (idx "starRootColorComps")
        (idx "starFillEdgeCN") (idx "starClearColor")),
    ("starRootAll", fun idx => starRootAll (idx "starProcessColor")),
    ("starAssignVNodes", fun _ => starAssignVNodes),
    ("starWriteEdgeArcs", fun _ => starWriteEdgeArcs),
    ("starWriteColorArcs", fun _ => starWriteColorArcs),
    ("starWriteVertArcs", fun _ => starWriteVertArcs),
    ("starWriteSupplies", fun _ => starWriteSupplies),
    ("starBuildNet", fun idx =>
      starBuildNet (idx "starAssignVNodes") (idx "starWriteEdgeArcs")
        (idx "starWriteColorArcs") (idx "starWriteVertArcs") (idx "starWriteSupplies")),
    ("starStep23Solve", fun idx =>
      starStep23Solve (idx "starGroupOld") (idx "starRootAll")
        (idx "starBuildNet") (idx solveName)),
    ("starStep45", fun idx =>
      starStep45 (idx "readTailChoice") (idx "recoverColors") (idx "findTightSet")),
    ("starInsert", fun idx =>
      starInsert (idx "starStep1") (idx "starStep23Solve") (idx "starStep45"))]⟩

/-- Every procedure in `starMod` is deterministic (`Stmt.NoRand`). -/
theorem starMod_noRand (solveName : String := "solveNet") : (starMod solveName).NoRand := by
  wram_no_rand

/-- In any program placing `starMod`, `readTailChoiceMod`, `recoverColorMod`, `tightMod`,
`arrayMod`, `adjMod`, `bfsMod`, and a `solveNet` procedure meeting `solveNetSpec`,
`starInsert` meets `starSpec` (Theorem 3) with explicit numeral cost `starCost`. -/
theorem starMod_meets {w c' D : ℕ} {T : Network → ℕ} {p : Program} {idx : String → ℕ}
    {solveName : String} (hw : 1 < 2 ^ w)
    (hstar : (starMod solveName).Placed p idx)
    (hrt : readTailChoiceMod.Placed p idx)
    (hrec : recoverColorMod.Placed p idx)
    (htight : tightMod.Placed p idx)
    (ha : arrayMod.Placed p idx)
    (hadj : adjMod.Placed p idx)
    (hbfs : bfsMod.Placed p idx)
    (hsolve : Meets w p (idx solveName) (solveNetSpec w c' D T)) :
    Meets w p (idx "starInsert") ((starSpec w c' T D).withCost fun x _ => starCost x) := by
  have h1 := hstar.get (n := "starStep1") (b := fun _ => starStep1) (by simp [starMod])
  have hgrp := hstar.get (n := "starGroupOld") (b := fun _ => starGroupOld) (by simp [starMod])
  have hcscan := hstar.get (n := "starCompScan") (b := fun _ => starCompScan) (by simp [starMod])
  have hcbfs := hstar.get (n := "starCompBfs")
    (b := fun idx => starCompBfs (idx "starCompScan")) (by simp [starMod])
  have hdvis := hstar.get (n := "starDirectVisit") (b := fun _ => starDirectVisit)
    (by simp [starMod])
  have hdscan := hstar.get (n := "starDirectScan")
    (b := fun idx => starDirectScan (idx "starDirectVisit")) (by simp [starMod])
  have hdtree := hstar.get (n := "starDirectTree")
    (b := fun idx => starDirectTree (idx "starDirectScan")) (by simp [starMod])
  have hahe := hstar.get (n := "starAddHalfEdge") (b := fun _ => starAddHalfEdge)
    (by simp [starMod])
  have hbadj := hstar.get (n := "starBuildColorAdj")
    (b := fun idx => starBuildColorAdj (idx "starAddHalfEdge")) (by simp [starMod])
  have hfcn := hstar.get (n := "starFillEdgeCN") (b := fun _ => starFillEdgeCN)
    (by simp [starMod])
  have hclr := hstar.get (n := "starClearColor") (b := fun _ => starClearColor)
    (by simp [starMod])
  have hrcomp := hstar.get (n := "starRootColorComps")
    (b := fun idx => starRootColorComps (idx "starCompBfs") (idx "starDirectTree"))
    (by simp [starMod])
  have hproc := hstar.get (n := "starProcessColor")
    (b := fun idx => starProcessColor (idx "starBuildColorAdj") (idx "starRootColorComps")
      (idx "starFillEdgeCN") (idx "starClearColor")) (by simp [starMod])
  have hrall := hstar.get (n := "starRootAll")
    (b := fun idx => starRootAll (idx "starProcessColor")) (by simp [starMod])
  have havn := hstar.get (n := "starAssignVNodes") (b := fun _ => starAssignVNodes)
    (by simp [starMod])
  have hwe := hstar.get (n := "starWriteEdgeArcs") (b := fun _ => starWriteEdgeArcs)
    (by simp [starMod])
  have hwc := hstar.get (n := "starWriteColorArcs") (b := fun _ => starWriteColorArcs)
    (by simp [starMod])
  have hwv := hstar.get (n := "starWriteVertArcs") (b := fun _ => starWriteVertArcs)
    (by simp [starMod])
  have hws := hstar.get (n := "starWriteSupplies") (b := fun _ => starWriteSupplies)
    (by simp [starMod])
  have hbnet := hstar.get (n := "starBuildNet")
    (b := fun idx => starBuildNet (idx "starAssignVNodes") (idx "starWriteEdgeArcs")
      (idx "starWriteColorArcs") (idx "starWriteVertArcs") (idx "starWriteSupplies"))
    (by simp [starMod])
  have hs23 := hstar.get (n := "starStep23Solve")
    (b := fun idx => starStep23Solve (idx "starGroupOld") (idx "starRootAll")
      (idx "starBuildNet") (idx solveName)) (by simp [starMod])
  have hs45 := hstar.get (n := "starStep45")
    (b := fun idx => starStep45 (idx "readTailChoice") (idx "recoverColors") (idx "findTightSet"))
    (by simp [starMod])
  have hins := hstar.get (n := "starInsert")
    (b := fun idx => starInsert (idx "starStep1") (idx "starStep23Solve") (idx "starStep45"))
    (by simp [starMod])
  exact theorem_3 hins
    (starStep1_meets h1)
    (starStep23Solve_meets hs23
      (starGroupOld_meets hgrp)
      (starRootAll_meets hrall
        (starProcessColor_meets hproc
          (starBuildColorAdj_meets hbadj (starAddHalfEdge_meets hahe))
          (starRootColorComps_meets hrcomp
            (starCompBfs_meets hcbfs (starCompScan_meets hcscan))
            (starDirectTree_meets hdtree
              (starDirectScan_meets hdscan (starDirectVisit_meets hdvis))))
          (starFillEdgeCN_meets hfcn)
          (starClearColor_meets hclr)))
      (starBuildNet_meets hbnet
        (starAssignVNodes_meets havn)
        (starWriteEdgeArcs_meets hwe)
        (starWriteColorArcs_meets hwc)
        (starWriteVertArcs_meets hwv)
        (starWriteSupplies_meets hws))
      hsolve)
    (starStep45_meets hs45
      (readTailChoiceMod_meets hw hrt ha hadj)
      (recoverColorMod_meets hrec ha)
      (tightMod_meets hw htight ha hadj hbfs))

/-- Complete list of `Module String` modules implementing Theorem 3 (`starInsert`), ready to be
linked with `detRunner Q` via `linkWithFlowSolver`. -/
def starModules : List (Module String) :=
  [starMod "solveNet", readTailChoiceMod, recoverColorMod, tightMod,
   arrayMod, adjMod, bfsMod, solveNetMod "solveNet" "flowRunner"]

theorem starModules_nodup : (linkNames starModules).Nodup := by
  decide

theorem starModules_noRand : ∀ m ∈ starModules, m.NoRand := by
  intro m hm
  simp only [starModules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact starMod_noRand _
  · exact readTailChoiceMod_noRand
  · exact recoverColorMod_noRand
  · exact tightMod_noRand
  · wram_no_rand
  · wram_no_rand
  · wram_no_rand
  · exact solveNetMod_noRand _ _

/-- Linked Word-RAM program for Theorem 3 parameterized by a minimum-cost flow solver `Q`. -/
def starProgram (Q : Program) : Program :=
  linkWithFlowSolver starModules Q

theorem starProgram_isDeterministic (Q : Program) : (starProgram Q).IsDeterministic :=
  linkWithFlowSolver_isDeterministic starModules_noRand Q

/-- End-to-end **Theorem 3** on `starProgram Q` for any deterministic minimum-cost flow solver `Q`
meeting `SolvesMinCostFlow Q c' T` (demonstrating non-vacuity of `starMod_meets` and `theorem_3`,
with explicit word-size-independent cost `starCost`). -/
theorem starProgram_theorem_3 {w c' : ℕ} {Q : Program} {T : Network → ℕ}
    (hw : 1 < 2 ^ w) (hdet : Q.IsDeterministic) (hQ : SolvesMinCostFlow Q c' T) :
    Meets w (starProgram Q) (linkIndex starModules "starInsert")
      ((starSpec w c' T (flowDebtFactor Q)).withCost fun x _ => starCost x) := by
  have hnd := starModules_nodup
  have hnot : "flowRunner" ∉ linkNames starModules := by decide
  exact starMod_meets (solveName := "solveNet") hw
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_placed hnd (by simp [starModules]) Q)
    (linkWithFlowSolver_solveNet_meets hnd (by simp [starModules]) hnot hdet hQ)

end Arboricity.Star
