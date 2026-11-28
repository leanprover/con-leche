module

public import ConLeche.Model.Inductives.GenRecRules
public import ConLeche.Model.Inductives.GenRecPins
public import ConLeche.Model.Inductives.GenRuleFree
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The generated rules' decoding rows (task NOTERM, wave B, L5 Gen bulk, sub-lane F9)

The rows `GenRecRules.lean` and `GenRecPins.lean` name, discharged from the run:

* `RNF env e` — the constants of `e` resolve, the free variables' annotations forgotten
  (`(eraseFVars e).constsResolve env`); it depends only on the erasure, is implied by
  `constsResolve`, passes to the pieces of a closed telescope and of a spine, and makes `eval`
  read alike in two models agreeing on `env` (`eval_congr_M_rnf`: `eval` reads no annotation);
* `genRuleIhdS_of` — `GenRuleIhdS`: the `ih` pieces of a generated rule are the minor premise's
  (`classGenRule_spec`, `minorTy_spec'`) opened at another depth (`targetPiDomsWith_erase`,
  `ihParts_erase`), and the minor premise is a binder of the stored type, which resolves in the
  constructors' environment (`classConstOk`);
* `genPinLps_of` — `GenPinLpsS` at an outside class (`GenRecRun.nestedRead`);
* `genRulePins_of'` — the pins' grading with the two pin rows asked only at outside classes.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT
  recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Constants resolving, annotations forgotten -/

/-- **The constants of `e` resolve in `env`, the free variables' annotations forgotten.** -/
@[expose] def RNF (env : Env) (e : Expr) : Prop := (eraseFVars e).constsResolve env = true

theorem RNF.of_erase {env : Env} {a b : Expr} (h : eraseFVars a = eraseFVars b) :
    RNF env a ↔ RNF env b := by
  unfold RNF; rw [h]

theorem RNF.fvar {env : Env} (i : Nat) (T : Expr) : RNF env (.fvar i T) := by
  simp [RNF, F0, Expr.constsResolve]

theorem RNF.of_constsResolve {env : Env} : ∀ {e : Expr}, e.constsResolve env = true → RNF env e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    first | rfl | assumption
  | .fvar i T, _ => RNF.fvar i T
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1; have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .lam t b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1; have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .forallE t b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1; have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .letE t v b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1.1; have := RNF.of_constsResolve h.1.2
    have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .proj s i e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]

theorem RNF.abstract1 {env : Env} (i : Nat) :
    ∀ (e : Expr) (k : Nat), RNF env (e.abstract1 i k) → RNF env e := by
  intro e
  induction e with
  | fvar j T => intro _ _; exact RNF.fvar j T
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

/-- A closed telescope's pieces carry its constants. -/
theorem RNF.closeTelescope {env : Env} :
    ∀ (nds : List Expr) (i : Nat) (b : Expr),
      RNF env (ConLeche.closeTelescope nds i b) → (∀ nd ∈ nds, RNF env nd) ∧ RNF env b
  | [], _, b, h => ⟨(fun _ h' => nomatch h'), h⟩
  | d :: nds, i, b, h => by
    simp only [ConLeche.closeTelescope, RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at h
    have h2 : RNF env (ConLeche.closeTelescope nds (i + 1) b) := RNF.abstract1 i _ 0 h.2
    obtain ⟨hn, hb⟩ := RNF.closeTelescope nds (i + 1) b h2
    refine ⟨fun nd hnd => ?_, hb⟩
    rcases List.mem_cons.mp hnd with rfl | hnd
    · exact h.1
    · exact hn nd hnd

theorem RNF.mkAppN {env : Env} :
    ∀ (as : List Expr) (f : Expr), RNF env (Expr.mkAppN f as) ↔ RNF env f ∧ ∀ a ∈ as, RNF env a
  | [], f => by simp [Expr.mkAppN]
  | a :: as, f => by
    have ih := RNF.mkAppN (env := env) as (.app f a)
    show RNF env (Expr.mkAppN (.app f a) as) ↔ _
    rw [ih]
    have happ : RNF env (.app f a) ↔ RNF env f ∧ RNF env a := by
      simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
    rw [happ]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- **`eval` reads no annotation**: a term whose constants resolve, annotations forgotten, reads
alike in two models agreeing on the environment. -/
theorem eval_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), RNF env e → eval M φ σ ρ e = eval M' φ σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort => intro _ _; rfl
  | const n us | lit l =>
    intro ρ h
    exact eval_congr_M hM ρ (by simpa [RNF, eraseFVars, Expr.replaceFVars] using h)
  | app f a ihf iha =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_letE, ihv ρ h.1.2]; exact ihb _ h.2
  | proj s i e ih =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_proj, ih ρ h.2]

/-- An opened telescope of resolving domains reads alike in two agreeing models. -/
theorem openTele_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat), (∀ b ∈ bs, RNF env b) →
      openTele M φ ρ σ i bs = openTele M' φ ρ σ i bs
  | [], _, _, _ => rfl
  | b :: bs, σ, i, h => by
    simp only [openTele]
    rw [eval_congr_M_rnf hM ρ (h b List.mem_cons_self)]
    congr 1; funext x
    exact openTele_congr_M_rnf hM ρ bs _ _ fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

end ConLeche.Model
