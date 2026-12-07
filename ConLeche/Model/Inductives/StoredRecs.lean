module

public import ConLeche.Model.Inductives.GenRec
import ConLeche.Model.Install
import ConLeche.Model.BasisCons
import ConLeche.Model.NatEqs
import ConLeche.Model.DivMod
import ConLeche.Model.RecRulesCons
import ConLeche.Model.Cover
import ConLeche.Verify.Extend.Sibs
import ConLeche.Verify.InstallGuards
public import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockInstall
import ConLeche.Model.Rules.OpenKit
import ConLeche.Verify.Level
public import ConLeche.Verify.Inductives.StreamRecsInv
public import ConLeche.Verify.Inductives.BlockSpec
import ConLeche.Verify.Inductives.BlockAccept
import ConLeche.Verify.Rules.Bridge
import ConLeche.Model.Rules.Sound

public section

/-!
# The stored recursors on values (task NOTERM, L5 Block install, sub-lane S)

A block generates its recursors and installs the stream's (the records' types and right-hand
sides) once they agree with the generated ones (`streamRecsCheck`).  The old
`Model/Inductives/StreamRecs{Sem,Swap}.lean` on values:

* **the laws across fresh recursors** (`envLawsS_recsCons`): every law but the fired ι contract
  crosses a list of fresh, unreserved recursors whose rules' constructors are stored — the
  single-cons transports iterated, the table laws along the extension (`EnvExtS`);
* **the stored type** (`RecTyOk.sem`, at a run `storedTy_sem`): graded, its first `mI + 1`
  binders equal to the generated type's along the fits (`TeleEq`, the domains' definitional
  equalities read by the rules soundness), its body there the generated one's, so one value;
* **a stored right-hand side** (`RuleOk.eval`, at a run `storedRhs_sem`): graded and of the
  generated one's value;
* **the comparison environment** (`bareRecs_model`): the generated install's valuation is a model
  of the rule-less generated recursors, where the stream's recursors are compared;
* **the ι contract carried over** (`recRuleLawS_stored`), and **the stage** (`storedRecs_staged`,
  `blockRecStagedS_of` at the stored install).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq TeleEq_cons)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The laws across fresh recursors -/

section Laws

variable {envC : Env} {M : Name → List Nat → V}

/-- The new constants a recursors' extension may cons: fresh distinct recursors, unreserved,
their rules' constructors stored below. -/
@[expose] def FreshRecs (envC : Env) (new : List ConstantInfo) : Prop :=
  (∀ c ∈ new, envC.find? c.name = none) ∧ (new.map (·.name)).Nodup ∧
  (∀ c ∈ new, ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules ∧
    ∀ r ∈ rules, ∃ cvj cnP cnF T, envC.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T)) ∧
  (∀ c ∈ new, ConLeche.reservedRecName c.name = false ∧
    ConLeche.reservedBasisNames.contains c.name = false)

omit [SetTheory V] in
theorem find?_append_of_fresh' {new : List ConstantInfo} {n : Name} {ci : ConstantInfo}
    (hf : envC.find? n = some ci) (hfr : ∀ c ∈ new, envC.find? c.name = none) :
    (⟨new ++ envC.consts, envC.tables⟩ : Env).find? n = some ci := by
  show List.find? _ (_ ++ _) = _
  rw [List.find?_append]
  rw [List.find?_eq_none.mpr fun c hc he => by
    have : c.name = n := by simpa using he
    have h0 := hfr c hc
    rw [this, hf] at h0
    exact nomatch h0]
  exact hf

omit [SetTheory V] in
/-- **A recursors' extension is an extension** (lookups kept, no table added). -/
theorem envExtS_recsCons (hwfC : ConLeche.EnvWF envC) {new : List ConstantInfo}
    (hfr : ∀ c ∈ new, envC.find? c.name = none) :
    EnvExtS envC ⟨new ++ envC.consts, envC.tables⟩ where
  find _ _ hf := find?_append_of_fresh' hf hfr
  table T := by
    unfold Env.findTable?
    cases hT : envC.find? T with
    | some ci => rw [find?_append_of_fresh' hT hfr]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split
      · refine List.find?_eq_none.mpr fun t ht he => ?_
        have hs := (hwfC.tables t ht).1
        rw [show t.structName = T from by simpa using he, hT] at hs
        exact nomatch hs
      · rfl

/-- The laws but the table laws and the fired ι contract, iterated along the conses. -/
theorem lawsS_consList (h : EnvLaws V envC M) :
    ∀ (new : List ConstantInfo), FreshRecs envC new →
      let E : Env := ⟨new ++ envC.consts, envC.tables⟩
      NatHeads E M ∧ NatOps E M ∧ DivMod E M ∧ EqLaw E M ∧ ReduceOps E M ∧
        BasisPinned E M ∧ ConLeche.RecCtorsStored E
  | [], _ => ⟨h.nat_heads, h.nat_ops, h.div_mod, h.eq_law, h.reduce_ops, h.basis_pinned,
      h.rec_ctors⟩
  | c :: rest, ⟨hfr, hnd, hrec, hres⟩ => by
    have hfr' : ∀ c' ∈ rest, envC.find? c'.name = none :=
      fun c' h' => hfr c' (List.mem_cons_of_mem _ h')
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lawsS_consList h rest
      ⟨hfr', (List.nodup_cons.mp hnd).2, fun c' h' => hrec c' (List.mem_cons_of_mem _ h'),
        fun c' h' => hres c' (List.mem_cons_of_mem _ h')⟩
    -- the head is fresh above the rest
    have hfresh : (⟨rest ++ envC.consts, envC.tables⟩ : Env).find? c.name = none := by
      show List.find? _ (_ ++ _) = none
      rw [List.find?_append, List.find?_eq_none.mpr fun c' hc' he => by
        have : c'.name = c.name := by simpa using he
        exact (List.nodup_cons.mp hnd).1
          (by show c.name ∈ _; rw [← this]; exact List.mem_map_of_mem hc')]
      exact hfr c List.mem_cons_self
    have hag : AgreeOn (⟨rest ++ envC.consts, envC.tables⟩ : Env) M M := fun _ _ => rfl
    obtain ⟨hrr, hrb⟩ := hres c List.mem_cons_self
    obtain ⟨cv, mI, rP, isK, rules, hc, hctors⟩ := hrec c List.mem_cons_self
    have hnN := nat_names_of_unreserved hrb
    have hop : c.name ∉ ConLeche.natOpNames ∧ c.name ∉ ConLeche.natDivModNames := by
      simp only [ConLeche.reservedRecName, Bool.or_eq_false_iff] at hrr
      exact ⟨fun h => by simp [h] at hrr, fun h => by simp [h] at hrr⟩
    have hctors' : ∀ cvR mI rP isK rules', c = .recInfo cvR mI rP isK rules' →
        ∀ r ∈ rules', ∃ cvj cnP cnF T, (⟨rest ++ envC.consts, envC.tables⟩ : Env).find?
          (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T) := by
      intro cvR mI' rP' isK' rules' hc' r hr
      rw [hc] at hc'
      cases hc'
      obtain ⟨cvj, cnP, cnF, T, hf⟩ := hctors r hr
      exact ⟨cvj, cnP, cnF, T, find?_append_of_fresh' hf hfr'⟩
    exact ⟨natHeadsS_cons_offNat h1 hag hnN.1 hnN.2.1 hnN.2.2,
      natOpsS_cons_fresh h2 hfresh hag hop.1, divModS_cons_fresh h3 hfresh hag hop.2,
      eqLawS_cons_fresh h4 hag (fun he => by rw [he] at hrb; revert hrb; decide),
      reduceOpsS_cons_fresh h5 hfresh hag (Or.inl fun cv' he => by rw [hc] at he; cases he),
      basisPinnedS_cons_fresh h6 h7 hfresh hag (fun hr => by rw [hrb] at hr; exact nomatch hr),
      ConLeche.RecCtorsStored.cons h7 hfresh hctors'⟩

/-- **The laws across fresh recursors** (see the module docstring), given the fired ι contract. -/
theorem envLawsS_recsCons (hwfC : ConLeche.EnvWF envC) (h : EnvLaws V envC M)
    {new : List ConstantInfo} (hnew : FreshRecs envC new)
    (hrec : RecRules ⟨new ++ envC.consts, envC.tables⟩ M) :
    EnvLaws V ⟨new ++ envC.consts, envC.tables⟩ M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lawsS_consList h new hnew
  have hx := envExtS_recsCons hwfC hnew.1
  exact { proj_ok := fun T tbl hf => ConLeche.TableHead.mono
            (fun _ _ _ hf' => hx.find _ _ hf') (h.proj_ok T tbl (by rw [← hx.table]; exact hf))
          rec_ctors := h7
          nat_heads := h1
          nat_ops := h2
          div_mod := h3
          eq_law := h4
          rec_rules := hrec
          reduce_ops := h5
          tower_ok := fun φ => towerOkS_ext hx hwfC h.proj_ok (fun _ _ => rfl) (h.tower_ok φ)
          basis_pinned := h6 }

end Laws

/-! ## The stored type against the generated one -/

section Types

open ConLeche.Model.Rules (setFList openPisAtFvars_dom openPisAtFvars_sem WD_piDom_of_fit)

variable {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}

/-- **An opened domain at a fit** reads as the telescope's domain there (the domain of the
`k`-th binder, opened at the fit's values). -/
theorem openDom_fit {n : Nat} {X : Expr} {fvsX : List Expr} {rX : Expr}
    (hf : X.hasFvar = false) (hb : X.looseBVarsBounded 0 = true) (hs : (X.stripPis n).isSome = true)
    (hw : WellDenoted M φ σ₀ ρ₀ X) (hopX : ConLeche.openPisAtFvars n X 0 = some (fvsX, rX)) :
    ∀ k, k < n → ∀ zs : List V, zs.length = k → FitsS (evalTele M φ σ₀ k ρ₀ X) zs →
      ∃ D, fvsX[k]? = some (.fvar (0 + k) D) ∧ Frame k D ∧
        FvarsOk M φ (setFList σ₀ 0 zs) D ∧
        WellDenotedTy M φ (setFList σ₀ 0 zs) ρ₀ D ∧
        eval M φ (setFList σ₀ 0 zs) ρ₀ D = eval M φ σ₀ (pushList zs ρ₀) (piDom k X) := by
  intro k hk zs hl hfit
  obtain ⟨fvsk, D, B, hopk, hfvk⟩ := openPisAtFvars_dom n hopX k hk
  have hs1 : (X.stripPis (k + 1)).isSome = true := Rules.stripPis_mono hs (by omega)
  obtain ⟨hfr, hσr, -, -, -, hdomk⟩ := openPisAtFvars_sem k zs σ₀ hopk
    (frame0_of_closed hf hb) (Rules.stripPis_mono hs (by omega)) hl
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hf)) hw hfit
  obtain ⟨hev, hwd⟩ := hdomk hs1 D B rfl
  rw [Nat.zero_add] at hfr
  obtain ⟨hfD, -, -, -, hsD, -⟩ := Rules.Frame.binder (Or.inr rfl) hfr
  have hT := WD_piDom_of_fit k hs1 hw hfit
  refine ⟨D, hfvk, hfD, hσr.of_subset hsD, ⟨(hwd ρ₀).mpr hT.1, ?_⟩, hev ρ₀⟩
  rw [hev ρ₀]; exact hT.2

/-- **Two telescopes with equal domains along the fits are equal along the fits** (`TeleEq`). -/
theorem teleEq_of_doms {σ : Nat → V} :
    ∀ (n : Nat) (ρ : ConLeche.BVarIdx → V) (S G : Expr), (S.stripPis n).isSome = true →
      (G.stripPis n).isSome = true →
      (∀ k, k < n → ∀ zs : List V, zs.length = k → FitsS (evalTele M φ σ k ρ S) zs →
        eval M φ σ (pushList zs ρ) (piDom k S) = eval M φ σ (pushList zs ρ) (piDom k G)) →
      TeleEq (evalTele M φ σ n ρ S) (evalTele M φ σ n ρ G)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, ρ, .forallE A B, .forallE A' B', hS, hG, h => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hS hG
    refine ⟨h 0 (by omega) [] rfl trivial, fun a ha => ?_⟩
    refine teleEq_of_doms n (push a ρ) B B' hS hG fun k hk zs hl hfit => ?_
    exact h (k + 1) (by omega) (a :: zs) (by simp [hl]) (FitsS_cons.mpr ⟨ha, hfit⟩)
  | n + 1, _, .forallE _ _, .bvar _, _, hG, _ | n + 1, _, .forallE _ _, .fvar _ _, _, hG, _
  | n + 1, _, .forallE _ _, .sort _, _, hG, _ | n + 1, _, .forallE _ _, .const _ _, _, hG, _
  | n + 1, _, .forallE _ _, .app _ _, _, hG, _ | n + 1, _, .forallE _ _, .lam _ _, _, hG, _
  | n + 1, _, .forallE _ _, .letE _ _ _, _, hG, _ | n + 1, _, .forallE _ _, .lit _, _, hG, _
  | n + 1, _, .forallE _ _, .proj _ _ _, _, hG, _ => by simp [ConLeche.Expr.stripPis] at hG
  | n + 1, _, .bvar _, _, hS, _, _ | n + 1, _, .fvar _ _, _, hS, _, _
  | n + 1, _, .sort _, _, hS, _, _ | n + 1, _, .const _ _, _, hS, _, _
  | n + 1, _, .app _ _, _, hS, _, _ | n + 1, _, .lam _ _, _, hS, _, _
  | n + 1, _, .letE _ _ _, _, hS, _, _ | n + 1, _, .lit _, _, hS, _, _
  | n + 1, _, .proj _ _ _, _, hS, _, _ => by simp [ConLeche.Expr.stripPis] at hS

/-- **A telescope equal along the fits is equal along the fits at fewer binders.** -/
theorem teleEq_evalTele_le {σ : Nat → V} :
    ∀ (n k : Nat), k ≤ n → ∀ (ρ : ConLeche.BVarIdx → V) (S G : Expr),
      (S.stripPis n).isSome = true → (G.stripPis n).isSome = true →
      TeleEq (evalTele M φ σ n ρ S) (evalTele M φ σ n ρ G) →
      TeleEq (evalTele M φ σ k ρ S) (evalTele M φ σ k ρ G)
  | _, 0, _, _, _, _, _, _, _ => trivial
  | n + 1, k + 1, hk, ρ, .forallE A B, .forallE A' B', hS, hG, h => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hS hG
    obtain ⟨hA, hT⟩ := TeleEq_cons.mp h
    exact ⟨hA, fun a ha => teleEq_evalTele_le n k (by omega) (push a ρ) B B' hS hG (hT a ha)⟩
  | 0, _ + 1, hk, _, _, _, _, _, _ => absurd hk (by omega)
  | n + 1, k + 1, _, _, .forallE _ _, .bvar _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .fvar _ _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .sort _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .const _ _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .app _ _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .lam _ _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .letE _ _ _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .lit _, _, hG, _
  | n + 1, k + 1, _, _, .forallE _ _, .proj _ _ _, _, hG, _ => by
    simp [ConLeche.Expr.stripPis] at hG
  | n + 1, k + 1, _, _, .bvar _, _, hS, _, _ | n + 1, k + 1, _, _, .fvar _ _, _, hS, _, _
  | n + 1, k + 1, _, _, .sort _, _, hS, _, _ | n + 1, k + 1, _, _, .const _ _, _, hS, _, _
  | n + 1, k + 1, _, _, .app _ _, _, hS, _, _ | n + 1, k + 1, _, _, .lam _ _, _, hS, _, _
  | n + 1, k + 1, _, _, .letE _ _ _, _, hS, _, _ | n + 1, k + 1, _, _, .lit _, _, hS, _, _
  | n + 1, k + 1, _, _, .proj _ _ _, _, hS, _, _ => by simp [ConLeche.Expr.stripPis] at hS

/-- **A type, in the model** (`IsType`, read by the rules soundness): graded, a type, at every
valuation placing its leaves. -/
theorem _root_.ConLeche.IsType.sem {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {d : Nat} {e : Expr} (h : ConLeche.IsType envG d e) (hf : Frame d e) (φ : Name → Nat)
    (σ : Nat → V) (hσ : FvarsOk m.M φ σ e) : WellDenotedTy m.M φ σ ρ₀ e := by
  obtain ⟨S, u, hi, hr⟩ := h
  have hin := rulesInputsS_of m hoff φ
  obtain ⟨hfS, hsub, hI⟩ := (Rules.infer_sound m hin hi : Rules.InferSemFull m.M φ d e S) hf
  obtain ⟨hwd, hwS, hm⟩ := hI σ hσ
  have heq := ((Rules.red_sound m hin hr hfS).2.2 σ (hσ.of_subset hsub) hwS.1 hwS.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, IsTy_of_mem_univ hm⟩

/-- **A checked constant's type, in the model** (`ConstOk`): a graded type. -/
theorem _root_.ConLeche.ConstOk.wdTy {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {cv : ConstantVal} (h : ConLeche.ConstOk envG cv) (φ : Name → Nat) :
    WellDenotedTy m.M φ σ₀ ρ₀ cv.type :=
  h.isType.sem m hoff (frame0_of_closed h.noFvar h.closed) φ σ₀
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar h.noFvar))

/-- **Two checked constants' types definitionally equal** (`Rules.DefEq` at depth 0) have one
value. -/
theorem _root_.ConLeche.ConstOk.eval_defEq {envG : Env} (m : EnvModel V envG)
    (hoff : OffBase envG m.M) {a b : ConstantVal} (ha : ConLeche.ConstOk envG a)
    (hb : ConLeche.ConstOk envG b) (hd : ConLeche.Rules.DefEq envG 0 a.type b.type)
    (φ : Name → Nat) : eval m.M φ σ₀ ρ₀ a.type = eval m.M φ σ₀ ρ₀ b.type := by
  have hwa := ha.wdTy m hoff φ
  have hwb := hb.wdTy m hoff φ
  exact Rules.defeq_sound m (rulesInputsS_of m hoff φ) hd (frame0_of_closed ha.noFvar ha.closed)
    (frame0_of_closed hb.noFvar hb.closed) σ₀
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar ha.noFvar))
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hb.noFvar)) hwa.1 hwb.1
    hwa.2.ne_pt hwb.2.ne_pt

/-- **A stream recursor's type against the generated one, in the model** (`RecTyOk`, read by the
rules soundness at a model valued as the base off its names): at every level assignment the
stream type is a graded type, its first `n` binders agree with the generated type's along the
fits, its body after them reads as the generated one's there, and so the two types have one
value. -/
theorem _root_.ConLeche.RecTyOk.sem {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {lps : List Name} {n : Nat} {S G : Expr} (h : ConLeche.RecTyOk envG lps n S G)
    (hGb : G.looseBVarsBounded 0 = true) (hGw : ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ G)
    (φ : Name → Nat) :
    WellDenotedTy m.M φ σ₀ ρ₀ S ∧
      TeleEq (evalTele m.M φ σ₀ n ρ₀ S) (evalTele m.M φ σ₀ n ρ₀ G) ∧
      (∀ zs : List V, FitsS (evalTele m.M φ σ₀ n ρ₀ S) zs →
        eval m.M φ σ₀ (pushList zs ρ₀) (piBody n S) = eval m.M φ σ₀ (pushList zs ρ₀) (piBody n G)) ∧
      eval m.M φ σ₀ ρ₀ S = eval m.M φ σ₀ ρ₀ G := by
  rcases h with rfl | ⟨hSb, hSf, hGf, -, -, hty, sfvs, srest, gfvs, grest, hopS, hopG, hdoms,
    hres⟩
  · exact ⟨hGw φ, TeleEq.refl _, fun _ _ => rfl, rfl⟩
  have hin := rulesInputsS_of m hoff φ
  have hfS := frame0_of_closed hSf hSb
  have hfG := frame0_of_closed hGf hGb
  have hWS : WellDenotedTy m.M φ σ₀ ρ₀ S := hty.sem m hoff hfS φ σ₀
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hSf))
  have hsS := stripPis_of_openPisAtFvars n hopS
  have hsG := stripPis_of_openPisAtFvars n hopG
  have hpin : ∀ i, i < n → ∃ a b, sfvs[i]? = some a ∧ gfvs[i]? = some b ∧
      Rules.DefEqSem m.M φ i a.fvarTypeD b.fvarTypeD := fun i hi => by
    obtain ⟨a, b, ha, hb, hd⟩ := hdoms i hi
    exact ⟨a, b, ha, hb, Rules.defeq_sound m hin hd⟩
  have hiff := fitsS_evalTele_iff_of_sem hSf hSb hsS hWS.1 hGf hGb hsG (hGw φ).1 hopS hopG hpin
  -- the domains agree along the fits
  have hdom : ∀ k, k < n → ∀ zs : List V, zs.length = k →
      FitsS (evalTele m.M φ σ₀ k ρ₀ S) zs →
      eval m.M φ σ₀ (pushList zs ρ₀) (piDom k S) = eval m.M φ σ₀ (pushList zs ρ₀) (piDom k G) := by
    intro k hk zs hl hfit
    obtain ⟨D, hD, hfD, hσD, hwD, hevD⟩ := openDom_fit hSf hSb hsS hWS.1 hopS k hk zs hl hfit
    obtain ⟨D0, hD0, hfD0, hσD0, hwD0, hevD0⟩ := openDom_fit hGf hGb hsG (hGw φ).1 hopG k hk zs hl
      ((hiff k (by omega) zs).mp hfit)
    obtain ⟨a, b, ha, hb, hd⟩ := hpin k hk
    rw [hD] at ha; rw [hD0] at hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    rw [← hevD, ← hevD0]
    exact hd hfD hfD0 _ hσD hσD0 hwD.1 hwD0.1 hwD.2.ne_pt hwD0.2.ne_pt
  have hTE := teleEq_of_doms n ρ₀ S G hsS hsG hdom
  -- the bodies agree along the fits
  have hbody : ∀ zs : List V, FitsS (evalTele m.M φ σ₀ n ρ₀ S) zs →
      eval m.M φ σ₀ (pushList zs ρ₀) (piBody n S) =
        eval m.M φ σ₀ (pushList zs ρ₀) (piBody n G) := by
    intro zs hfit
    have hfitG := hTE.fitsS_iff.mp hfit
    have hl := hfit.length_eq
    obtain ⟨hfr, hσr, -, hev, hwd, -⟩ := openPisAtFvars_sem n zs σ₀ hopS hfS hsS hl
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hSf)) hWS.1 hfit
    obtain ⟨hfr0, hσr0, -, hev0, hwd0, -⟩ := openPisAtFvars_sem n zs σ₀ hopG hfG hsG hl
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hGf)) (hGw φ).1 hfitG
    rw [Nat.zero_add] at hfr hfr0
    have hTS := WDTy_piBody_of_fitC n hsS hWS hfit
    have hTG := WDTy_piBody_of_fitC n hsG (hGw φ) hfitG
    rw [← hev ρ₀, ← hev0 ρ₀]
    exact Rules.defeq_sound m hin hres hfr hfr0 _ hσr hσr0 ((hwd ρ₀).mpr hTS.1)
      ((hwd0 ρ₀).mpr hTG.1) (by rw [hev ρ₀]; exact hTS.2.ne_pt) (by rw [hev0 ρ₀]; exact hTG.2.ne_pt)
  refine ⟨hWS, hTE, hbody, ?_⟩
  rw [eval_piTele n ρ₀ hsS, eval_piTele n ρ₀ hsG]
  exact piTele_congr_tele hTE hbody

/-- **The stored type, in the model** (`recTyCheck` at an environment, read as `RecTyOk`): the
claims of `RecTyOk.sem`, and both types strip `n` binders. -/
theorem storedTy_sem {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {rec : Name} {lps : List Name} {n : Nat} {S G : Expr}
    (hck : ConLeche.recTyCheck (ConLeche.pureOps .verified) (ConLeche.mkFEnv envG) rec lps n
      S G = .ok ())
    (hGb : G.looseBVarsBounded 0 = true) (hGw : ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ G)
    (φ : Name → Nat) :
    WellDenotedTy m.M φ σ₀ ρ₀ S ∧ (S.stripPis n).isSome = true ∧ (G.stripPis n).isSome = true ∧
      TeleEq (evalTele m.M φ σ₀ n ρ₀ S) (evalTele m.M φ σ₀ n ρ₀ G) ∧
      (∀ zs : List V, FitsS (evalTele m.M φ σ₀ n ρ₀ S) zs →
        eval m.M φ σ₀ (pushList zs ρ₀) (piBody n S) = eval m.M φ σ₀ (pushList zs ρ₀) (piBody n G)) ∧
      eval m.M φ σ₀ ρ₀ S = eval m.M φ σ₀ ρ₀ G := by
  obtain ⟨-, -, -, -, -, -, sfvs, srest, gfvs, grest, hopS, hopG, -, -⟩ :=
    ConLeche.recTyCheck_inv hck
  obtain ⟨h1, h2, h3, h4⟩ := (ConLeche.RecTyOk.of_run (.inr hck)).sem m hoff hGb hGw φ
  exact ⟨h1, stripPis_of_openPisAtFvars n hopS, stripPis_of_openPisAtFvars n hopG, h2, h3, h4⟩

/-- **A right-hand side against the generated one, checked** (`RuleOk`'s second case): graded,
and of the generated one's value (both inferred, their types definitionally equal, so both members
of one type, and definitionally equal). -/
theorem ruleChecked_sem {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {s g ts tg : Expr} (hsb : s.looseBVarsBounded 0 = true) (hsf : s.hasFvar = false)
    (hgb : g.looseBVarsBounded 0 = true) (hgf : g.hasFvar = false)
    (hts : ConLeche.Rules.Infer envG .full 0 s ts) (htg : ConLeche.Rules.Infer envG .full 0 g tg)
    (hdT : ConLeche.Rules.DefEq envG 0 ts tg) (hdS : ConLeche.Rules.DefEq envG 0 s g)
    (φ : Name → Nat) :
    WellDenoted m.M φ σ₀ ρ₀ s ∧ eval m.M φ σ₀ ρ₀ s = eval m.M φ σ₀ ρ₀ g := by
  have hin := rulesInputsS_of m hoff φ
  have hfs := frame0_of_closed hsf hsb
  have hfg := frame0_of_closed hgf hgb
  have hσs : FvarsOk m.M φ σ₀ s := fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hsf)
  have hσg : FvarsOk m.M φ σ₀ g := fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hgf)
  obtain ⟨hfts, hlts, hIs⟩ := (Rules.infer_sound m hin hts : Rules.InferSemFull m.M φ 0 s ts) hfs
  obtain ⟨hftg, hltg, hIg⟩ := (Rules.infer_sound m hin htg : Rules.InferSemFull m.M φ 0 g tg) hfg
  obtain ⟨hws, hwts, hms⟩ := hIs σ₀ hσs
  obtain ⟨hwg, hwtg, hmg⟩ := hIg σ₀ hσg
  have hT : eval m.M φ σ₀ ρ₀ ts = eval m.M φ σ₀ ρ₀ tg :=
    Rules.defeq_sound m hin hdT hfts hftg σ₀ (hσs.of_subset hlts) (hσg.of_subset hltg) hwts.1
      hwtg.1 hwts.2.ne_pt hwtg.2.ne_pt
  refine ⟨hws, IsTy.eq_of_ne_pt hwtg.2 (hT ▸ hms) hmg fun h1 h2 => ?_⟩
  exact Rules.defeq_sound m hin hdS hfs hfg σ₀ hσs hσg hws hwg h1 h2

/-- **A stream rule's right-hand side against the generated one, in the model** (`RuleOk`): of
the generated one's value. -/
theorem _root_.ConLeche.RuleOk.eval {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {lps : List Name} {s g : Expr} (h : ConLeche.RuleOk envG lps s g)
    (hgb : g.looseBVarsBounded 0 = true) (φ : Name → Nat) :
    eval m.M φ σ₀ ρ₀ s = eval m.M φ σ₀ ρ₀ g := by
  rcases h with rfl | ⟨hsb, hsf, hgf, -, -, ⟨ts, tg, hts, htg, hdT⟩, hdS⟩
  · rfl
  exact (ruleChecked_sem m hoff hsb hsf hgb hgf hts htg hdT hdS φ).2

/-- **A stored right-hand side, in the model** (`ruleAgree` at an environment): graded and of the
generated one's value (`ruleChecked_sem`). -/
theorem storedRhs_sem {envG : Env} (m : EnvModel V envG) (hoff : OffBase envG m.M)
    {rec ctor : Name} {lps : List Name} {s g : Expr}
    (hck : ConLeche.ruleAgree (ConLeche.pureOps .verified) (ConLeche.mkFEnv envG) rec ctor lps
      s g = .ok ()) (hgb : g.looseBVarsBounded 0 = true) (φ : Name → Nat) :
    WellDenoted m.M φ σ₀ ρ₀ s ∧ eval m.M φ σ₀ ρ₀ s = eval m.M φ σ₀ ρ₀ g := by
  obtain ⟨hsb, hsf, hgf, -, -, ts, tg, hts, htg, hdT, hdS⟩ := ConLeche.ruleAgree_inv hck
  exact ruleChecked_sem m hoff hsb hsf hgb hgf (ConLeche.Rules.inferTypeCore_bridge hts)
    (ConLeche.Rules.inferTypeCore_bridge htg) (ConLeche.Rules.isDefEqCore_bridge hdT)
    (ConLeche.Rules.isDefEqCore_bridge hdS) φ

/-- **Two types with definitionally equal parameter domains** (`ParsDefEq`) have the same fits of
their first `k ≤ n` binders, at a model of the environment the equalities hold at. -/
theorem _root_.ConLeche.ParsDefEq.fitsS {envG : Env} (m : EnvModel V envG)
    (hoff : OffBase envG m.M) {n : Nat} {A B : Expr} (h : ConLeche.ParsDefEq envG n A B)
    (hfA : A.hasFvar = false) (hbA : A.looseBVarsBounded 0 = true)
    (hfB : B.hasFvar = false) (hbB : B.looseBVarsBounded 0 = true) (ψ : Name → Nat)
    (hwA : WellDenoted m.M ψ σ₀ ρ₀ A) (hwB : WellDenoted m.M ψ σ₀ ρ₀ B) :
    ∀ k, k ≤ n → ∀ zs : List V,
      (FitsS (evalTele m.M ψ σ₀ k ρ₀ A) zs ↔ FitsS (evalTele m.M ψ σ₀ k ρ₀ B) zs) := by
  obtain ⟨afvs, arest, bfvs, brest, hopA, hopB, hd⟩ := h
  have hin := rulesInputsS_of m hoff ψ
  exact fitsS_evalTele_iff_of_sem hfA hbA (stripPis_of_openPisAtFvars n hopA) hwA hfB hbB
    (stripPis_of_openPisAtFvars n hopB) hwB hopA hopB fun i hi => by
      obtain ⟨a, b, ha, hb, hab⟩ := hd i hi
      exact ⟨a, b, ha, hb, Rules.defeq_sound m hin hab⟩

end Types

/-! ## The ι contract, carried to the stored recursor -/

section Rules

variable {envG envS : Env} {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The ι contract at the stored type and right-hand side** from the generated one's, at one
model: the constructors' lookups and the families' nonzero tests read alike (`hctor`, `hfam`),
fits of at most `mI + 1` arguments are the same at the two types (`hfits`), the stored
right-hand side is graded and of the generated one's value (`hrhs`). -/
theorem recRuleLawS_stored {n : Name} {cvG : ConstantVal} {T e : Expr} {mI rP : Nat} {isK : Bool}
    {rlG : RecRule}
    (hctor : ∀ c cvj cnP cnF iT, envS.find? c = some (.ctorInfo cvj cnP cnF iT) →
      envG.find? c = some (.ctorInfo cvj cnP cnF iT))
    (hfam : ∀ cvj us, FamNZ envS M φ cvj us → FamNZ envG M φ cvj us)
    (hfits : ∀ us : List Level, us.length = cvG.levelParams.length → ∀ k, k ≤ mI + 1 →
      ∀ xs : List V, FitsS (teleS M φ k (T.instantiateLevelParams cvG.levelParams us)) xs ↔
        FitsS (teleS M φ k (cvG.type.instantiateLevelParams cvG.levelParams us)) xs)
    (hrhs : ∀ us : List Level, us.length = cvG.levelParams.length →
      WellDenoted M φ σ₀ ρ₀ (e.instantiateLevelParams cvG.levelParams us) ∧
        evalS M φ (e.instantiateLevelParams cvG.levelParams us) =
          evalS M φ ((RecRule.rhs rlG).instantiateLevelParams cvG.levelParams us))
    (h : RecRuleLaw envG M φ n cvG mI rP isK rlG) :
    RecRuleLaw envS M φ n { cvG with type := T } mI rP isK { rlG with rhs := e } := by
  obtain ⟨hrP, hmain, hextra, hlev, hfit⟩ := h
  have hN : ∀ us : List Level, us.length = cvG.levelParams.length → ∀ xs : List V,
      FitsS (teleS M φ (mI + 1) (T.instantiateLevelParams cvG.levelParams us)) xs ↔
        FitsS (teleS M φ (mI + 1) (cvG.type.instantiateLevelParams cvG.levelParams us)) xs :=
    fun us hus => hfits us hus (mI + 1) (Nat.le_refl _)
  refine ⟨hrP, fun us hus => ?_, fun us hus => ?_, fun cvj cnP cnF iT hf => hlev cvj cnP cnF iT
    (hctor _ _ _ _ _ hf), fun us hus => ?_⟩
  · -- the ι equation
    obtain ⟨-, hpins, hiota⟩ := hmain us hus
    obtain ⟨hwd, hev⟩ := hrhs us hus
    refine ⟨hwd, fun lvls pins hfr i hi zs hzl hzf => hpins lvls pins hfr i hi zs hzl
      ((hfits us hus rP (by omega) zs).mp hzf), fun cvj cnP cnF iT hf usj xs ys hxl hyl hul hsub
        hsp hpin hft hftj hag => ?_⟩
    obtain ⟨h1, h2⟩ := hiota cvj cnP cnF iT (hctor _ _ _ _ _ hf) usj xs ys hxl hyl hul hsub hsp hpin
      ((hN us hus _).mp hft) hftj hag
    exact ⟨by rw [hev]; exact h1, by rw [hev]; exact h2⟩
  · -- the extra rows
    obtain ⟨hK, hrest⟩ := hextra us hus
    obtain ⟨-, hev⟩ := hrhs us hus
    refine ⟨fun hk => ?_, fun cvj cnP cnF iT hf => ?_⟩
    · obtain ⟨hnf, hKl⟩ := hK hk
      refine ⟨hnf, fun xs a hxl hft => ?_⟩
      obtain ⟨h1, h2⟩ := hKl xs a hxl ((hN us hus _).mp hft)
      exact ⟨by rw [hev]; exact h1, by rw [hev]; exact h2⟩
    obtain ⟨har, hnk⟩ := hrest cvj cnP cnF iT (hctor _ _ _ _ _ hf)
    refine ⟨har, fun hk => ?_⟩
    obtain ⟨hS, hT, hPU⟩ := hnk hk
    refine ⟨fun hnz xs a hxl hft => hS (hfam _ _ hnz) xs a hxl ((hN us hus _).mp hft),
      fun hnz usj husj xs ys hxl hyl hft hftj hsp hne => hT (hfam _ _ hnz) usj husj xs ys hxl hyl
        ((hN us hus _).mp hft) hftj hsp hne, fun usj husj hsub => ?_⟩
    obtain ⟨hP, hU⟩ := hPU usj husj hsub
    exact ⟨fun xs a hxl hft => hP xs a hxl ((hN us hus _).mp hft),
      fun xs ys hxl hyl hft => hU xs ys hxl hyl ((hN us hus _).mp hft)⟩
  · -- the forward typing
    dsimp only
    intro cvj cnP cnF iT hf usj husj hsub xs ps hxl hxf hps
    obtain ⟨h1, h2⟩ := hfit us hus cvj cnP cnF iT (hctor _ _ _ _ _ hf) usj husj hsub xs ps hxl
      ((hfits us hus rP (by omega) xs).mp hxf) hps
    exact ⟨h1, fun fs is hfl hil hfj hpin => (hN us hus _).mpr (h2 fs is hfl hil hfj hpin)⟩

end Rules

/-! ## The recursors' conses, positionally -/

section Conses

/-- The recursor entry the install conses at block position `m` (`consBlockRecsT`'s head). -/
@[expose] def recEntryAt (q : BlockShape) (m : Nat) (t : ConstantVal × TargetMajor × List Expr) :
    ConstantInfo :=
  .recInfo t.1 (q.majorIdxAt m) (q.rulePrefixAt m) (ConLeche.recKExpected q t.2.1)
    (ConLeche.generatedRules (q.rulePrefixAt m) t.2.1 t.2.2)

/-- The entries `consBlockRecsT` conses, in order. -/
@[expose] def recEntries (q : BlockShape) : Nat → List (ConstantVal × TargetMajor × List Expr) →
    List ConstantInfo
  | _, [] => []
  | m, t :: rest => recEntryAt q m t :: recEntries q (m + 1) rest

omit [SetTheory V] in
theorem consBlockRecsT_eq_list (q : BlockShape) :
    ∀ (m : Nat) (L : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      ConLeche.consBlockRecsT q m L env = ⟨(recEntries q m L).reverse ++ env.consts, env.tables⟩
  | _, [], env => by cases env; rfl
  | m, (cv, M, rhss) :: rest, env => by
    simp only [ConLeche.consBlockRecsT, recEntries, List.reverse_cons, List.append_assoc]
    rw [consBlockRecsT_eq_list q (m + 1) rest]
    rfl

omit [SetTheory V] in
theorem recEntries_mem {q : BlockShape} :
    ∀ {m : Nat} {L : List (ConstantVal × TargetMajor × List Expr)} {c : ConstantInfo},
      c ∈ recEntries q m L → ∃ j t, L[j]? = some t ∧ c = recEntryAt q (m + j) t
  | _, [], _, h => nomatch h
  | m, t :: rest, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, t, rfl, rfl⟩
    · obtain ⟨j, t', hj, rfl⟩ := recEntries_mem h
      exact ⟨j + 1, t', by simpa using hj, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩

omit [SetTheory V] in
theorem recEntries_names {q : BlockShape} :
    ∀ (m : Nat) (L : List (ConstantVal × TargetMajor × List Expr)),
      (recEntries q m L).map (·.name) = L.map (·.1.name)
  | _, [] => rfl
  | m, t :: rest => by
    simp only [recEntries, List.map_cons, recEntries_names (m + 1) rest]
    rfl

omit [SetTheory V] in
/-- **A lookup above the recursors' conses**: the one below, or the entry at a position. -/
theorem find?_consBlockRecsT_pos {q : BlockShape} {m : Nat}
    {L : List (ConstantVal × TargetMajor × List Expr)} {env : Env} {n : Name} {ci : ConstantInfo}
    (h : (ConLeche.consBlockRecsT q m L env).find? n = some ci) :
    env.find? n = some ci ∨ ∃ j t, L[j]? = some t ∧ t.1.name = n ∧ ci = recEntryAt q (m + j) t := by
  rw [consBlockRecsT_eq_list] at h
  have h' : List.find? (·.name == n) ((recEntries q m L).reverse ++ env.consts) = some ci := h
  rw [List.find?_append] at h'
  cases hx : (recEntries q m L).reverse.find? (·.name == n) with
  | none => rw [hx] at h'; exact Or.inl h'
  | some x =>
    rw [hx] at h'
    obtain rfl := Option.some.inj h'
    obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some hx))
    have := List.find?_some hx
    simp only [beq_iff_eq] at this
    exact Or.inr ⟨j, t, hj, this, rfl⟩

omit [SetTheory V] in
/-- **The entry at a position** is found at its name, the names distinct and fresh below. -/
theorem find?_consBlockRecsT_at {q : BlockShape} {m : Nat}
    {L : List (ConstantVal × TargetMajor × List Expr)} {env : Env}
    (hnd : (L.map (·.1.name)).Nodup) {j : Nat} {t : ConstantVal × TargetMajor × List Expr}
    (hj : L[j]? = some t) :
    (ConLeche.consBlockRecsT q m L env).find? t.1.name = some (recEntryAt q (m + j) t) := by
  rw [consBlockRecsT_eq_list]
  have hmem : recEntryAt q (m + j) t ∈ (recEntries q m L).reverse := by
    refine List.mem_reverse.mpr ?_
    clear hnd
    induction L generalizing m j with
    | nil => exact nomatch hj
    | cons t' rest ih =>
      cases j with
      | zero => obtain rfl := Option.some.inj hj; exact List.mem_cons_self
      | succ j =>
        have := ih (m := m + 1) (j := j) (by simpa using hj)
        rw [show m + 1 + j = m + (j + 1) by omega] at this
        exact List.mem_cons_of_mem _ this
  have hnd' : ((recEntries q m L).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse, (List.reverse_perm _).nodup_iff, recEntries_names]; exact hnd
  exact find?_append_nodup hnd' hmem env

/-- The rule-less recursor entry the comparison environment conses at block position `m`
(`consBlockRecsBare`'s head). -/
@[expose] def bareEntryAt (q : BlockShape) (m : Nat) (t : ConstantVal × TargetMajor × List Expr) :
    ConstantInfo :=
  .recInfo t.1 (q.majorIdxAt m) (q.rulePrefixAt m) false []

/-- The entries `consBlockRecsBare` conses for a generated family, in order. -/
@[expose] def bareEntries (q : BlockShape) : Nat → List (ConstantVal × TargetMajor × List Expr) →
    List ConstantInfo
  | _, [] => []
  | m, t :: rest => bareEntryAt q m t :: bareEntries q (m + 1) rest

omit [SetTheory V] in
theorem consBlockRecsBare_eq_list (q : BlockShape) :
    ∀ (m : Nat) (L : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      ConLeche.consBlockRecsBare q m (L.map fun t => (t.1, t.2.1.nIdx)) env =
        ⟨(bareEntries q m L).reverse ++ env.consts, env.tables⟩
  | _, [], env => by cases env; rfl
  | m, t :: rest, env => by
    simp only [List.map_cons, ConLeche.consBlockRecsBare, bareEntries, List.reverse_cons,
      List.append_assoc]
    rw [consBlockRecsBare_eq_list q (m + 1) rest]
    rfl

omit [SetTheory V] in
theorem bareEntries_mem {q : BlockShape} :
    ∀ {m : Nat} {L : List (ConstantVal × TargetMajor × List Expr)} {c : ConstantInfo},
      c ∈ bareEntries q m L → ∃ j t, L[j]? = some t ∧ c = bareEntryAt q (m + j) t
  | _, [], _, h => nomatch h
  | m, t :: rest, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, t, rfl, rfl⟩
    · obtain ⟨j, t', hj, rfl⟩ := bareEntries_mem h
      exact ⟨j + 1, t', by simpa using hj, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩

omit [SetTheory V] in
theorem bareEntries_names {q : BlockShape} :
    ∀ (m : Nat) (L : List (ConstantVal × TargetMajor × List Expr)),
      (bareEntries q m L).map (·.name) = L.map (·.1.name)
  | _, [] => rfl
  | m, t :: rest => by
    simp only [bareEntries, List.map_cons, bareEntries_names (m + 1) rest]
    rfl

omit [SetTheory V] in
/-- **A lookup above the rule-less recursors' conses**: the one below, or the entry at a
position. -/
theorem find?_consBlockRecsBare_pos {q : BlockShape} {m : Nat}
    {L : List (ConstantVal × TargetMajor × List Expr)} {env : Env} {n : Name} {ci : ConstantInfo}
    (h : (ConLeche.consBlockRecsBare q m (L.map fun t => (t.1, t.2.1.nIdx)) env).find? n =
      some ci) :
    env.find? n = some ci ∨ ∃ j t, L[j]? = some t ∧ t.1.name = n ∧ ci = bareEntryAt q (m + j) t := by
  rw [consBlockRecsBare_eq_list] at h
  have h' : List.find? (·.name == n) ((bareEntries q m L).reverse ++ env.consts) = some ci := h
  rw [List.find?_append] at h'
  cases hx : (bareEntries q m L).reverse.find? (·.name == n) with
  | none => rw [hx] at h'; exact Or.inl h'
  | some x =>
    rw [hx] at h'
    obtain rfl := Option.some.inj h'
    obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some hx))
    have := List.find?_some hx
    simp only [beq_iff_eq] at this
    exact Or.inr ⟨j, t, hj, this, rfl⟩

omit [SetTheory V] in
/-- **The rule-less entry at a position** is found at its name, the names distinct. -/
theorem find?_consBlockRecsBare_at {q : BlockShape} {m : Nat}
    {L : List (ConstantVal × TargetMajor × List Expr)} {env : Env}
    (hnd : (L.map (·.1.name)).Nodup) {j : Nat} {t : ConstantVal × TargetMajor × List Expr}
    (hj : L[j]? = some t) :
    (ConLeche.consBlockRecsBare q m (L.map fun t => (t.1, t.2.1.nIdx)) env).find? t.1.name =
      some (bareEntryAt q (m + j) t) := by
  rw [consBlockRecsBare_eq_list]
  have hmem : bareEntryAt q (m + j) t ∈ (bareEntries q m L).reverse := by
    refine List.mem_reverse.mpr ?_
    clear hnd
    induction L generalizing m j with
    | nil => exact nomatch hj
    | cons t' rest ih =>
      cases j with
      | zero => obtain rfl := Option.some.inj hj; exact List.mem_cons_self
      | succ j =>
        have := ih (m := m + 1) (j := j) (by simpa using hj)
        rw [show m + 1 + j = m + (j + 1) by omega] at this
        exact List.mem_cons_of_mem _ this
  have hnd' : ((bareEntries q m L).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse, (List.reverse_perm _).nodup_iff, bareEntries_names]; exact hnd
  exact find?_append_nodup hnd' hmem env

end Conses

/-! ## The stored recursors' stage -/

section Stage

omit [SetTheory V] in
theorem assign_map_self_at : ∀ (ps : List Name) (φ : Name → Nat) (p : Name), p ∈ ps →
    Level.assign ps (ps.map φ) p = φ p
  | [], _, _, h => nomatch h
  | q :: ps, φ, p, h => by
    simp only [List.map_cons, Level.assign]
    by_cases hq : q = p
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      exact assign_map_self_at ps φ p
        (by rcases List.mem_cons.mp h with h' | h'; exact absurd h'.symm hq; exact h')

/-- A stored constant's type is graded at every level assignment (its type law at the assignment's
values, read on its own parameters). -/
theorem EnvModel.type_wdTy {env : Env} (m : EnvModel V env) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) (φ : Name → Nat) :
    WellDenotedTy m.M φ σ₀ ρ₀ ci.toConstantVal.type := by
  have hlp := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
  have hφ : ∀ p ∈ ci.toConstantVal.levelParams,
      Level.assign ci.toConstantVal.levelParams (ci.toConstantVal.levelParams.map φ) p = φ p :=
    fun p hp => assign_map_self_at _ φ p hp
  obtain ⟨⟨hwd, hty⟩, -⟩ := m.const_ty n ci hf (ci.toConstantVal.levelParams.map φ) (by simp)
  exact ⟨(WD_congr_φ hφ ρ₀ hlp).mp hwd, by rw [← eval_congr_φ hφ ρ₀ hlp]; exact hty⟩

omit [SetTheory V] in
theorem ctorTypeFamilyS_mono {f g : Name → Option ConstantInfo}
    (h : ∀ T cv caps, f T = some (.indInfo cv caps) → g T = some (.indInfo cv caps))
    {cvj : ConstantVal} {x : ConstantVal × ConLeche.IndCaps} (hx : ctorTypeFamily f cvj = some x) :
    ctorTypeFamily g cvj = some x := by
  unfold ctorTypeFamily at hx ⊢
  split at hx
  · rename_i T us hT
    unfold ConLeche.ctorFamily at hx ⊢
    split at hx
    · rename_i cvT caps hfT
      rw [h T cvT caps hfT]; exact hx
    · exact nomatch hx
  · exact nomatch hx

/-- A generated rule at the record's right-hand sides is one of the record's rules. -/
theorem ne_nil_of_mem_generatedRules {rP : Nat} {M : ConLeche.TargetMajor}
    {rs : List ConLeche.RecRule} {r : ConLeche.RecRule}
    (h : r ∈ ConLeche.generatedRules rP M (rs.map (·.rhs))) : rs ≠ [] := by
  rintro rfl
  cases hm : M.member <;> cases hc : M.ctors <;>
    simp_all [ConLeche.generatedRules, ConLeche.sumRules]

/-- **The comparison environment's model** (the rule-less generated recursors over the
constructors' environment, where the stream's recursors are compared): the generated install's
model `mG`, read at it.  The rule-less records carry no ι contract, every other law crosses the
fresh conses (`envLawsS_recsCons`), and a recursor's type law is the generated one's. -/
theorem bareRecs_model {envC : Env} {q : BlockShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} (mC : EnvModel V envC)
    (mG : EnvModel V (ConLeche.consBlockRecsT q 0 out envC))
    (hoffG : OffBase (ConLeche.consBlockRecsT q 0 out envC) mG.M)
    (hagG : AgreeOn envC mC.M mG.M) (hfr : ∀ g ∈ out, envC.find? g.1.name = none)
    (hnd : (out.map (·.1.name)).Nodup)
    (hnres : ∀ g ∈ out, ConLeche.reservedRecName g.1.name = false)
    (hresB : ∀ g ∈ out, ConLeche.reservedBasisNames.contains g.1.name = false)
    (hwfB : ConLeche.EnvWF
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)) :
    ∃ mB : EnvModel V (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC),
      mB.M = mG.M ∧
        OffBase (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)
          mG.M := by
  have hfrE : ∀ c ∈ (bareEntries q 0 out).reverse, envC.find? c.name = none := by
    intro c hc
    obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp hc)
    exact hfr t (List.mem_of_getElem? hj)
  have hextB : ∀ n ci, envC.find? n = some ci →
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC).find? n =
        some ci := by
    intro n ci hf
    rw [consBlockRecsBare_eq_list]
    exact find?_append_of_fresh' hf hfrE
  have hextG : ∀ n ci, envC.find? n = some ci →
      (ConLeche.consBlockRecsT q 0 out envC).find? n = some ci := by
    intro n ci hf
    rw [consBlockRecsT_eq_list]
    refine find?_append_of_fresh' hf fun c hc => ?_
    obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
    exact hfr t (List.mem_of_getElem? hj)
  have hfindG : ∀ (j : Nat) (g : ConstantVal × TargetMajor × List Expr), out[j]? = some g →
      (ConLeche.consBlockRecsT q 0 out envC).find? g.1.name = some (recEntryAt q j g) := by
    intro j g hg
    have := find?_consBlockRecsT_at (q := q) (m := 0) (env := envC) hnd hg
    rwa [Nat.zero_add] at this
  -- a lookup at the comparison environment is the one below or a rule-less entry
  have hcases : ∀ n ci,
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC).find? n =
        some ci → envC.find? n = some ci ∨ ∃ j g, out[j]? = some g ∧ g.1.name = n ∧
          ci = bareEntryAt q j g := by
    intro n ci hf
    rcases find?_consBlockRecsBare_pos hf with h | ⟨j, t, hj, hn, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, t, hj, hn, by rw [Nat.zero_add]⟩
  -- the laws
  have hfresh : FreshRecs envC (bareEntries q 0 out).reverse := by
    refine ⟨hfrE, ?_, fun c hc => ?_, fun c hc => ?_⟩
    · rw [List.map_reverse, (List.reverse_perm _).nodup_iff, bareEntries_names]; exact hnd
    · obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp hc)
      exact ⟨_, _, _, _, _, rfl, fun r hr => nomatch hr⟩
    · obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp hc)
      exact ⟨hnres t (List.mem_of_getElem? hj), hresB t (List.mem_of_getElem? hj)⟩
  have hxB : EnvExtS envC
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) := by
    rw [consBlockRecsBare_eq_list]; exact envExtS_recsCons mC.wf hfresh.1
  have hrec : RecRules
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) mG.M := by
    intro φ n cv mI rP isK rules hf rl hrl
    rcases hcases _ _ hf with hC | ⟨j, g, -, -, he⟩
    · exact recRuleLawS_ext hxB mC.wf mC.laws.rec_ctors hagG hC hrl
        (mC.laws.rec_rules φ n cv mI rP isK rules hC rl hrl)
    · simp only [bareEntryAt, ConstantInfo.recInfo.injEq] at he
      obtain ⟨-, -, -, -, rfl⟩ := he
      exact nomatch hrl
  have hlaws : EnvLaws V
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) mG.M := by
    rw [consBlockRecsBare_eq_list] at hrec ⊢
    exact envLawsS_recsCons mC.wf (mC.laws.agree mC.wf hagG) hfresh hrec
  refine ⟨⟨hwfB, mG.M, fun n ci hf vals hlen => ?_, fun n cv value hint hf vals => ?_,
    fun n cv nP nF T hf vals hlen => ?_, hlaws, mC.lfpBlocks, fun D hD =>
      LfpOk.transport mC.wf hagG (fun n ci hf _ => hextB n ci hf) (mC.lfp_ok D hD)⟩, rfl,
    fun n hn => hoffG n ?_⟩
  · rcases hcases _ _ hf with hC | ⟨j, g, hg, rfl, rfl⟩
    · exact mG.const_ty n ci (hextG n ci hC) vals hlen
    · exact mG.const_ty g.1.name _ (hfindG j g hg) vals hlen
  · rcases hcases _ _ hf with hC | ⟨j, g, -, -, he⟩
    · exact mG.defn n cv value hint (hextG _ _ hC) vals
    · exact nomatch he
  · rcases hcases _ _ hf with hC | ⟨j, g, -, -, he⟩
    · exact mG.ctor_arity n cv nP nF T (hextG _ _ hC) vals hlen
    · exact nomatch he
  · -- an unstored name at the comparison environment is unstored at the generated install
    cases hG : (ConLeche.consBlockRecsT q 0 out envC).find? n with
    | none => rfl
    | some ci =>
      rcases find?_consBlockRecsT_pos hG with hC | ⟨j, g, hg, rfl, -⟩
      · rw [hextB _ _ hC] at hn; exact nomatch hn
      · rw [find?_consBlockRecsBare_at hnd hg] at hn; exact nomatch hn

/-- **THE STORED RECURSORS' STAGE ON VALUES** (the old `blockRecStagedAt_stored`): from a model
of the generated recursors' environment, valued as the base off its names, agreeing with the
constructors' model and keeping its records, the stage's obligation at the environment holding
the stream's recursors.  The stream's types and rules were compared at the rule-less generated
recursors, read at the same valuation (`bareRecs_model`). -/
theorem storedRecs_staged {envC : Env} {q : BlockShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} (mC : EnvModel V envC)
    (mG : EnvModel V (ConLeche.consBlockRecsT q 0 out envC))
    (hoffG : OffBase (ConLeche.consBlockRecsT q 0 out envC) mG.M)
    (hagG : AgreeOn envC mC.M mG.M)
    (hlen : out.length = q.recs.length) (hfr : ∀ g ∈ out, envC.find? g.1.name = none)
    (hnd : (out.map (·.1.name)).Nodup)
    (hnres : ∀ g ∈ out, ConLeche.reservedRecName g.1.name = false)
    (hresB : ∀ g ∈ out, ConLeche.reservedBasisNames.contains g.1.name = false)
    (hwfB : ConLeche.EnvWF (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC))
    (hS : ConLeche.streamRecsCheck (m := ConLeche.CheckM) (ConLeche.pureOps .verified)
      (ConLeche.mkFEnv (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)) q.recs (q.ruleOut out) = .ok ())
    (hwfS : ConLeche.EnvWF (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC)) :
    BlockRecStaged envC (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC)
      mC := by
  have hLn : (ConLeche.streamRecs q.recs out).map (·.1.name) = out.map (·.1.name) :=
    ConLeche.streamRecs_map_name hlen
  have hndL : ((ConLeche.streamRecs q.recs out).map (·.1.name)).Nodup := by rw [hLn]; exact hnd
  have hfrL : ∀ t ∈ ConLeche.streamRecs q.recs out, envC.find? t.1.name = none := by
    intro t ht
    obtain ⟨g, hg, hgn, -⟩ := ConLeche.mem_streamRecs ht
    rw [hgn]; exact hfr g hg
  -- the lookups below survive the conses
  have hextL : ∀ (L : List (ConstantVal × TargetMajor × List Expr)),
      (∀ t ∈ L, envC.find? t.1.name = none) →
      ∀ n ci, envC.find? n = some ci → (ConLeche.consBlockRecsT q 0 L envC).find? n = some ci := by
    intro L hL n ci hf
    rw [consBlockRecsT_eq_list]
    refine find?_append_of_fresh' hf fun c hc => ?_
    obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
    exact hL t (List.mem_of_getElem? hj)
  have hextS := hextL _ hfrL
  have hextG := hextL out hfr
  -- the comparison environment's model: the generated install's, at the rule-less recursors
  obtain ⟨mB, hMB, hoffB⟩ := bareRecs_model mC mG hoffG hagG hfr hnd hnres hresB hwfB
  rw [← hMB] at hoffB
  have hfindB : ∀ (j : Nat) (g : ConstantVal × TargetMajor × List Expr), out[j]? = some g →
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC).find? g.1.name = some (bareEntryAt q j g) := by
    intro j g hg
    have := find?_consBlockRecsBare_at (q := q) (m := 0) (env := envC) hnd hg
    rwa [Nat.zero_add] at this
  -- the check, position by position (a record with rules was compared with the generated
  -- recursor itself: at a block whose recursors carry no rules, every record carries none)
  obtain ⟨-, hall⟩ := ConLeche.streamRecsCheck_inv hS
  have hpos : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      q.recs[j]? = some rc → out[j]? = some g →
      q.majorIdxAt j = rc.mI ∧ q.rulePrefixAt j = rc.rP ∧
      (rc.cvR.type = g.1.type ∨ ConLeche.recTyCheck (ConLeche.pureOps .verified)
        (ConLeche.mkFEnv (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)) g.1.name g.1.levelParams
        (rc.mI + 1) rc.cvR.type g.1.type = .ok ()) ∧
      (rc.rules ≠ [] → ConLeche.streamRulesCheck (ConLeche.pureOps .verified)
        (ConLeche.mkFEnv (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)) g.1.name g.1.levelParams rc.rP
        rc.rules g.2.2 = .ok ()) := by
    intro j rc g hr hg
    obtain ⟨-, -, hcmp⟩ := ConLeche.streamRecCheck_inv
      (hall j rc _ hr (by rw [ConLeche.ruleOut_getElem?, hg]; rfl))
    obtain ⟨h1, h2⟩ := ConLeche.streamRecCompare_inv hcmp
    dsimp only at h1 h2
    have he1 : (if q.noRules then (g.1, { g.2.1 with ctors := [] }, []) else g).1 = g.1 := by
      split <;> rfl
    rw [he1] at h1 h2
    refine ⟨?_, ?_, h1, fun hne => ?_⟩
    · simp [BlockShape.majorIdxAt, List.getD_eq_getElem?_getD, hr]
    · simp [BlockShape.rulePrefixAt, List.getD_eq_getElem?_getD, hr]
    by_cases hn : q.noRules = true
    · rw [ite_eq_left hn] at h2
      exact absurd (List.eq_nil_of_length_eq_zero (ConLeche.streamRulesCheck_inv h2).1) hne
    · rw [ite_eq_right hn] at h2
      exact h2
  -- a stored lookup is the one below or a stored recursor's
  have hcases : ∀ n ci, (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC).find? n
      = some ci → envC.find? n = some ci ∨ ∃ j rc g, q.recs[j]? = some rc ∧ out[j]? = some g ∧
        g.1.name = n ∧
        ci = recEntryAt q j ({ g.1 with type := rc.cvR.type }, g.2.1, rc.rules.map (·.rhs)) := by
    intro n ci hf
    rcases find?_consBlockRecsT_pos hf with h | ⟨j, t, hj, hn, rfl⟩
    · exact Or.inl h
    · obtain ⟨rc, g, hr, hg, rfl⟩ := ConLeche.streamRecs_getElem? hj
      exact Or.inr ⟨j, rc, g, hr, hg, hn, by rw [Nat.zero_add]⟩
  have hfindG : ∀ (j : Nat) (g : ConstantVal × TargetMajor × List Expr), out[j]? = some g →
      (ConLeche.consBlockRecsT q 0 out envC).find? g.1.name = some (recEntryAt q j g) := by
    intro j g hg
    have := find?_consBlockRecsT_at (q := q) (m := 0) (env := envC) hnd hg
    rwa [Nat.zero_add] at this
  -- the stored entries' constructor lookups and families read as the generated ones'
  have hctorSG : ∀ c cvj cnP cnF iT,
      (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC).find? c =
        some (.ctorInfo cvj cnP cnF iT) →
      (ConLeche.consBlockRecsT q 0 out envC).find? c = some (.ctorInfo cvj cnP cnF iT) := by
    intro c cvj cnP cnF iT hf
    rcases hcases _ _ hf with h | ⟨j, rc, g, -, -, -, he⟩
    · exact hextG _ _ h
    · exact nomatch he
  have hindSG : ∀ T cv caps,
      (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC).find? T =
        some (.indInfo cv caps) →
      (ConLeche.consBlockRecsT q 0 out envC).find? T = some (.indInfo cv caps) := by
    intro T cv caps hf
    rcases hcases _ _ hf with h | ⟨j, rc, g, -, -, -, he⟩
    · exact hextG _ _ h
    · exact nomatch he
  have hfamSG : ∀ φ cvj us,
      FamNZ (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC) mG.M φ cvj us →
      FamNZ (ConLeche.consBlockRecsT q 0 out envC) mG.M φ cvj us := by
    intro φ cvj us ⟨cvT, caps, hfam, hrest⟩
    exact ⟨cvT, caps, ctorTypeFamilyS_mono hindSG hfam, hrest⟩
  -- the stored type, position by position
  have hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      q.recs[j]? = some rc → out[j]? = some g → ∀ φ : Name → Nat,
      WellDenotedTy mG.M φ σ₀ ρ₀ rc.cvR.type ∧
        eval mG.M φ σ₀ ρ₀ rc.cvR.type = eval mG.M φ σ₀ ρ₀ g.1.type := by
    intro j rc g hr hg φ
    have hGw := fun φ => mG.type_wdTy (hfindG j g hg) φ
    rcases (hpos j rc g hr hg).2.2.1 with heq | hck
    · rw [heq]; exact ⟨hGw φ, rfl⟩
    · have hGb := (mG.wf.consts _ (ConLeche.Env.find?_mem (hfindG j g hg))).2.2.2.1
      obtain ⟨hW, -, -, -, -, hev⟩ := storedTy_sem mB hoffB hck hGb
        (fun φ => mB.type_wdTy (hfindB j g hg) φ) φ
      rw [hMB] at hW hev
      exact ⟨hW, hev⟩
  have hrc : ∀ (c : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule),
      (ConLeche.consBlockRecsT q 0 out envC).find? c = some (.recInfo cv mI rP isK rules) →
      ∀ r ∈ rules, ∃ cvj cnP cnF T,
        envC.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T) := by
    intro c cv mI rP isK rules hf r hr
    obtain ⟨cvj, cnP, cnF, T, hc⟩ := mG.laws.rec_ctors c cv mI rP isK rules hf r hr
    rcases find?_consBlockRecsT_pos hc with h | ⟨j, t, -, -, he⟩
    · exact ⟨cvj, cnP, cnF, T, h⟩
    · exact nomatch he
  -- the laws at the stored install
  have hfresh : FreshRecs envC (recEntries q 0 (ConLeche.streamRecs q.recs out)).reverse := by
    refine ⟨fun c hc => ?_, ?_, fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
      exact hfrL t (List.mem_of_getElem? hj)
    · rw [List.map_reverse, (List.reverse_perm _).nodup_iff, recEntries_names]; exact hndL
    · obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
      obtain ⟨rc, g, hr, hg, rfl⟩ := ConLeche.streamRecs_getElem? (by simpa using hj)
      refine ⟨_, _, _, _, _, rfl, fun r hr' => ?_⟩
      obtain ⟨hlr, -⟩ := ConLeche.streamRulesCheck_inv
        ((hpos _ rc g hr hg).2.2.2 (ne_nil_of_mem_generatedRules hr'))
      obtain ⟨-, rG, hrG, -, -, hrlE⟩ := ConLeche.streamRule_corr
        (rhssS := rc.rules.map (·.rhs)) (rhssG := g.2.2) (by rw [List.length_map]; exact hlr) hr'
      rw [hrlE]
      rw [Nat.zero_add] at hrG
      exact hrc _ _ _ _ _ _ (hfindG _ g hg) rG hrG
    · obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
      obtain ⟨g, hg, hgn, -⟩ := ConLeche.mem_streamRecs (List.mem_of_getElem? hj)
      show ConLeche.reservedRecName t.1.name = false ∧
        ConLeche.reservedBasisNames.contains t.1.name = false
      rw [hgn]; exact ⟨hnres g hg, hresB g hg⟩
  have hxS : EnvExtS envC (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC) := by
    rw [consBlockRecsT_eq_list]; exact envExtS_recsCons mC.wf hfresh.1
  -- the ι contract at the stored install
  have hrec : RecRules (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC)
      mG.M := by
    intro φ n cv mI rP isK rules hf rl hrl
    rcases hcases _ _ hf with hC | ⟨j, rc, g, hr, hg, rfl, he⟩
    · exact recRuleLawS_ext hxS mC.wf mC.laws.rec_ctors hagG hC hrl
        (mC.laws.rec_rules φ n cv mI rP isK rules hC rl hrl)
    obtain ⟨hmI, hrP, htyc, hrules'⟩ := hpos j rc g hr hg
    simp only [recEntryAt, ConstantInfo.recInfo.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    have hrules := hrules' (ne_nil_of_mem_generatedRules hrl)
    obtain ⟨hlr, hallr⟩ := ConLeche.streamRulesCheck_inv hrules
    obtain ⟨i, rG, hrG, hiS, hiG, hrlE⟩ := ConLeche.streamRule_corr
      (rhssS := rc.rules.map (·.rhs)) (rhssG := g.2.2) (by rw [List.length_map]; exact hlr) hrl
    have hG := mG.laws.rec_rules φ g.1.name g.1 (q.majorIdxAt j) (q.rulePrefixAt j)
      (ConLeche.recKExpected q g.2.1) _ (hfindG j g hg) rG hrG
    have hGw := fun φ => mG.type_wdTy (hfindG j g hg) φ
    have hGb := (mG.wf.consts _ (ConLeche.Env.find?_mem (hfindG j g hg))).2.2.2.1
    have hwfG := (mG.wf.consts _ (ConLeche.Env.find?_mem (hfindG j g hg))).2.2.2.2.2
      _ _ _ _ _ rfl rG hrG
    rw [hrlE]
    refine recRuleLawS_stored (hctorSG) (hfamSG φ) ?_ ?_ hG
    · -- fits of at most `mI + 1` arguments
      intro us hus k hk xs
      rcases htyc with heq | hck
      · show FitsS (teleS mG.M φ k (rc.cvR.type.instantiateLevelParams _ us)) xs ↔ _
        rw [heq]
      · obtain ⟨-, hsS, hsG, hTE, -, -⟩ := storedTy_sem mB hoffB hck hGb
          (fun φ => mB.type_wdTy (hfindB j g hg) φ) (Level.substFn φ g.1.levelParams us)
        rw [hMB] at hTE
        rw [hmI] at hk
        have hTE' := teleEq_evalTele_le (rc.mI + 1) k hk ρ₀ _ _ hsS hsG hTE
        simp only [teleS]
        rw [evalTele_instLevels, evalTele_instLevels]
        exact hTE'.fitsS_iff
    · -- the stored right-hand side
      intro us hus
      obtain ⟨r, hri, hrr⟩ : ∃ r, rc.rules[i]? = some r ∧ r.rhs = rl.rhs := by
        rw [List.getElem?_map] at hiS
        obtain ⟨r, hr', hrr⟩ := Option.map_eq_some_iff.mp hiS
        exact ⟨r, hr', hrr⟩
      rcases (hallr i r rG.rhs hri hiG).2 with heq | hag
      · rw [← hrr, heq]
        exact ⟨(hG.2.1 us hus).1, rfl⟩
      · have hgb := (hwfG).2.2.2.1
        obtain ⟨hwd, hev⟩ := storedRhs_sem mB hoffB hag hgb (Level.substFn φ g.1.levelParams us)
        rw [hMB] at hwd hev
        rw [← hrr]
        exact ⟨(WD_instLevels _ _ _ _).mpr hwd, by
          simp only [evalS]; rw [eval_instLevels, eval_instLevels]; exact hev⟩
  have hlaws : EnvLaws V (ConLeche.consBlockRecsT q 0 (ConLeche.streamRecs q.recs out) envC)
      mG.M := by
    rw [consBlockRecsT_eq_list] at hrec ⊢
    exact envLawsS_recsCons mC.wf (mC.laws.agree mC.wf hagG) hfresh hrec
  refine blockRecStagedS_of mC hwfS hextS hagG (fun n ci hf hn => ?_) hlaws
    fun D hD => LfpOk.transport mC.wf hagG (fun n ci hf _ => hextS n ci hf) (mC.lfp_ok D hD)
  rcases hcases _ _ hf with hC | ⟨j, rc, g, hr, hg, rfl, rfl⟩
  · rw [hn] at hC; exact nomatch hC
  refine ⟨⟨_, _, _, _, _, rfl⟩, fun vals hvl => ?_⟩
  obtain ⟨⟨-, -⟩, hmem⟩ := mG.const_ty g.1.name _ (hfindG j g hg) vals hvl
  obtain ⟨hW, hev⟩ := hty j rc g hr hg (Level.assign g.1.levelParams vals)
  show WellDenotedTy mG.M (Level.assign g.1.levelParams vals) σ₀ ρ₀ rc.cvR.type ∧
    mG.M g.1.name vals ∈ˢ eval mG.M (Level.assign g.1.levelParams vals) σ₀ ρ₀ rc.cvR.type
  rw [hev]
  exact ⟨hW, hmem⟩

end Stage

end ConLeche.Model
