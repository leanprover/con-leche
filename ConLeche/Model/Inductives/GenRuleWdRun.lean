module

public import ConLeche.Model.Inductives.GenRuleCallRun
public import ConLeche.Model.Inductives.GenRuleDecS
public import ConLeche.Model.Inductives.GenClsRhs
public import ConLeche.Model.Capstone

public section

/-!
# The stored rule's grading at the recursors' model, from the run (task NOTERM, L5 Gen bulk)

The `wd` row of `GenRuleInS` (`GenRecStageRun.lean`): every new rule's right-hand side,
instantiated at the recursor's levels, is graded in the recursors' model.  `WD_classGenRule`
(`GenClsRhs.lean`) at the recursors' model and the recursor's level assignment, with

* the prefix's grading from the stored type's (`wdOpen_of_WDTy_closeTelescope`, `wdOpen_append`),
* the `ih` binders' grading at the constructors' model (`genIhTy_graded`, the claims of
  `checkSound`), carried to the recursors' model (`WD_congr_M_rnf`: the binders name no
  recursor),
* the callees' leaves applied along every `ih` call (`genFam_callFit`: the call typing at a
  field fit, the class live, the family's converse of the split; `RecFamS.leaf_mem`).

The kit: `RNF.abstract1_of`, `RNF.closeTelescope_of` (the forward directions),
`WD_congr_M_rnf`, `evalTele_congr_M_rnf`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassCtor TargetMajor BlockShape NestState GenRecRun ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The kit -/

theorem RNF.abstract1_of {env : Env} (i : Nat) :
    ∀ (e : Expr) (k : Nat), RNF env e → RNF env (e.abstract1 i k) := by
  intro e
  induction e with
  | fvar j T =>
    intro k _
    simp only [Expr.abstract1]
    split
    · rfl
    · exact RNF.fvar j T
  | app f a ihf iha =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ihf iha h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v b iht ihv ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihv ihb h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s j e ih =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ih h ⊢
    exact ⟨h.1, ih k h.2⟩
  | _ => intro k h; exact h

/-- A closed telescope of resolving pieces resolves. -/
theorem RNF.closeTelescope_of {env : Env} :
    ∀ (nds : List Expr) (i : Nat) (b : Expr), (∀ nd ∈ nds, RNF env nd) → RNF env b →
      RNF env (ConLeche.closeTelescope nds i b)
  | [], _, _, _, hb => hb
  | d :: nds, i, b, hn, hb => by
    have h2 := RNF.closeTelescope_of nds (i + 1) b (fun nd h => hn nd (List.mem_cons_of_mem _ h)) hb
    have hd := hn d List.mem_cons_self
    simp only [ConLeche.closeTelescope, RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true]
    exact ⟨hd, RNF.abstract1_of i _ 0 h2⟩

/-- **The invariant reads no annotation either**: a term whose constants resolve, annotations
forgotten, is graded alike in two models agreeing on the environment. -/
theorem WD_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), RNF env e →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M' φ σ ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l =>
    intro ρ h
    exact WD_congr_M hM ρ (by simpa [RNF, eraseFVars, Expr.replaceFVars] using h)
  | app f a ihf iha =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_app, WD_app, ihf ρ h.1, iha ρ h.2, eval_congr_M_rnf hM ρ h.1,
      eval_congr_M_rnf hM ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_lam, WD_lam, iht ρ h.1, eval_congr_M_rnf hM ρ h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)))
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_forallE, WD_forallE, iht ρ h.1, eval_congr_M_rnf hM ρ h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_M_rnf hM _ h.2]
  | letE ty v b _ ihv ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_letE, WD_letE, ihv ρ h.1.2, eval_congr_M_rnf hM ρ h.1.2, ihb _ h.2]
  | proj s i e ih =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_proj, WD_proj, ih ρ h.2, eval_congr_M_rnf hM ρ (e := e) h.2]

/-- A value telescope of a resolving term reads alike in two agreeing models. -/
theorem evalTele_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, RNF env e →
      evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [evalTele]
    rw [eval_congr_M_rnf hM _ h.1]
    congr 1; funext a
    exact evalTele_congr_M_rnf hM n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_M_rnf hM n ρ (e := .bvar 0) (RNF.of_constsResolve rfl)

/-! ## 2. The calls at a field fit -/

section Call

variable {env : Env} {m : EnvModelS V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtClsS V} {hC : C.Ok m.M K}

/-- **Every `ih` call at a field fit fits its callee's telescope** (`genFam_callBack` at a fit of
the declared fields instead of a decoding: the call typing `genCallTy_fit`). -/
theorem genFam_callFit (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC))
    (hwf : ConLeche.EnvWF env) (hW : WhnfClaim env m.M ψ) (hI : InferClaim env m.M ψ)
    {c0 : Nat} {T S : Expr} (hT : ConLeche.classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hinf : ConLeche.inferTypeCore .verified false env 0 T = .ok S) (hTf : T.hasFvar = false)
    (hWT : WellDenotedTy m.M ψ σ₀ ρ₀ T) {c j : Nat} (Rr : GenRuleRunS g rd K c j)
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) {fs : List V}
    (hfs : FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀
      (genCtorAt g rd c j).tyD) fs) :
    ∀ q ∈ genIhdS m.M ψ g rd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
      FitsS ((genFamOf m.M g rd K tys ψ C hC).T q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  intro q hq
  obtain ⟨ht, hcall⟩ := genCallTy_fit hwf hW hI H.hg hT hmot0 hinf hTf hWT Rr xs hxs fs hfs q hq
  refine ⟨ht, fun bs hbs => ?_⟩
  obtain ⟨hisl, hsp, hne⟩ := hcall bs hbs
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨ty, hty⟩ := genTyD (rd := rd) H.hg (H.htys q.t ht)
  obtain ⟨T', hT', hpre⟩ := H.motTy q.t ht
  have hm := genMot_mem H.hg (H.cls_lt q.t ht) hT' hpre hxs hty
  obtain ⟨hfit, hmaj⟩ := fitsS_of_mem_piTele_piV hm hsp hne hisl
  obtain ⟨hty', hsp'⟩ := genMajor_graded H.hg (H.htys q.t ht) (H.cls_lt q.t ht)
    (H.motPos q.t ht) (H.wd q.t ht) hxs hty hfit
  obtain ⟨hl, hids, heq⟩ := genCls_live (H.read q.t ht) hxl (H.guard q.t xs) hfit.length_eq
    hty' hsp'
  simp only [genCi] at heq
  rw [heq] at hmaj
  exact genFam_back H ht hxs hl hids hmaj

end Call

end ConLeche.Model
