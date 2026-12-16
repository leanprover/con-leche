module

public import ConLeche.Semantics.EvalWD
public import ConLeche.SetModel.PiTele

@[expose] public section

/-!
# ∀-telescopes read as `piTele` (task NOTERM, design spike)

A checker term that is an `n`-fold `∀` reads as the set-level telescope function space
`piTele` (`SetModel/PiTele.lean`) of its domains' values (`evalTele`), ending in its body read
under the values (`eval_piTele`).  So a spine fitting a stored type is one `FitsS` fit, and
the facts about applying a member to it are `piTele`'s (`appList_mem`, `spineOk_of_mem`):
`WD_mkAppN_of_fit` is the new form of `wellDenoted_mkAppN_of_fit`
(`Model/Rules/InferSoundKit.lean`), with no `Term` and no `TeleFit` currency.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level LevelParam BVarIdx push)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}
  {σ : Nat → V}

/-- Push a list of values, the first outermost. -/
def pushList : List V → (BVarIdx → V) → BVarIdx → V
  | [], ρ => ρ
  | a :: as, ρ => pushList as (push a ρ)

@[fo_def] theorem DefFrame.pushList_apply {k : Nat} :
    ∀ {n : Nat} {L : (Fin k → V) → List V} {ρ : (Fin k → V) → BVarIdx → V},
      DefList k n L → DefFrame k ρ → DefFrame k fun env => pushList (L env) (ρ env)
  | 0, L, ρ, hL, hρ =>
    ⟨fun i => (hρ.slot i).congr fun env => by
      rw [List.eq_nil_of_length_eq_zero (hL.length env), pushList]⟩
  | n + 1, L, ρ, hL, hρ => by
    let L' : (Fin k → V) → List V := fun env => (L env).tail
    have hL' : DefList k n L' :=
      ⟨fun env => by have := hL.length env; cases h : L env <;> simp_all [L'],
       fun i hi => (hL.getD (i + 1) (Nat.succ_lt_succ hi)).congr fun env => by
         have := hL.length env; cases h : L env with
         | nil => simp [h] at this
         | cons _ _ => simp [L', h]⟩
    have h0 := hL.getD 0 (Nat.zero_lt_succ n)
    have hstep := DefFrame.pushList_apply hL' (DefFrame.push_apply h0 hρ)
    exact ⟨fun i => (hstep.slot i).congr fun env => by
      have := hL.length env
      cases h : L env with
      | nil => simp [h] at this
      | cons a as => simp [L', h, pushList]⟩

/-- The body of the first `n` binders of a ∀-telescope. -/
def piBody : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .forallE _ B => piBody n B
  | _ + 1, e => e

variable (M φ σ) in
/-- **The value telescope of the first `n` binders** of a term, read at `ρ` (junk past the
binders it has; never read there, `eval_piTele` asks for `n` of them). -/
noncomputable def evalTele : (n : Nat) → (BVarIdx → V) → Expr → TeleS V n
  | 0, _, _ => .nil
  | n + 1, ρ, .forallE A B => .cons (eval M φ σ ρ A) fun a => evalTele n (push a ρ) B
  | n + 1, ρ, _ => .cons empty fun _ => evalTele n ρ (.bvar 0)

@[fo_def] theorem DefTeleS.evalTele_apply (M : Name → List Nat → V) (φ : LevelParam → Nat) :
    ∀ {k : Nat} (n : Nat) (e : Expr) {σ : (Fin k → V) → Nat → V} {ρ : (Fin k → V) → BVarIdx → V},
      DefFrame k σ → DefFrame k ρ →
      ConLeche.SetTheory.Tower.DefTeleS k n fun env => evalTele M φ (σ env) n (ρ env) e
  | _, 0, _, _, _, _, _ => trivial
  | _, n + 1, .forallE A B, σ, ρ, hσ, hρ => by
    refine ⟨DefFun.eval_frame M φ A hσ hρ, ?_⟩
    have hσ' : DefFrame (_ + 1) fun v => σ (ftail v) := ⟨fun l => (hσ.slot l).weaken⟩
    have hρ' : DefFrame (_ + 1) fun v => push (v 0) (ρ (ftail v)) :=
      DefFrame.push_apply (DefFun.proj 0) ⟨fun i => (hρ.slot i).weaken⟩
    exact DefTeleS.evalTele_apply M φ n B hσ' hρ'
  | _, n + 1, .bvar _, σ, ρ, hσ, hρ | _, n + 1, .fvar _ _, σ, ρ, hσ, hρ
  | _, n + 1, .sort _, σ, ρ, hσ, hρ | _, n + 1, .const _ _, σ, ρ, hσ, hρ
  | _, n + 1, .app _ _, σ, ρ, hσ, hρ | _, n + 1, .lam _ _, σ, ρ, hσ, hρ
  | _, n + 1, .letE _ _ _, σ, ρ, hσ, hρ | _, n + 1, .lit _, σ, ρ, hσ, hρ
  | _, n + 1, .proj _ _ _, σ, ρ, hσ, hρ => by
    refine ⟨DefFun.empty, ?_⟩
    have hσ' : DefFrame (_ + 1) fun v => σ (ftail v) := ⟨fun l => (hσ.slot l).weaken⟩
    have hρ' : DefFrame (_ + 1) fun v => ρ (ftail v) := ⟨fun i => (hρ.slot i).weaken⟩
    exact DefTeleS.evalTele_apply M φ n (.bvar 0) hσ' hρ'

@[fo_def] theorem DefListFun.eval_pushList (M : Name → List Nat → V) (φ : LevelParam → Nat)
    (e : Expr) :
    ∀ {k n : Nat} {σ : (Fin k → V) → Nat → V} {ρ : (Fin k → V) → BVarIdx → V},
      DefFrame k σ → DefFrame k ρ →
      ConLeche.SetTheory.Tower.DefListFun k n fun env as => eval M φ (σ env) (pushList as (ρ env)) e
  | _, 0, σ, ρ, hσ, hρ => DefFun.eval_frame M φ e hσ hρ
  | _, n + 1, σ, ρ, hσ, hρ => by
    have hσ' : DefFrame (_ + 1) fun v => σ (ftail v) := ⟨fun l => (hσ.slot l).weaken⟩
    have hρ' : DefFrame (_ + 1) fun v => push (v 0) (ρ (ftail v)) :=
      DefFrame.push_apply (DefFun.proj 0) ⟨fun i => (hρ.slot i).weaken⟩
    exact DefListFun.eval_pushList M φ e (n := n) hσ' hρ'

/-- **An `n`-fold ∀ reads as the telescope's function space.** -/
theorem eval_piTele : ∀ (n : Nat) {e : Expr} (ρ : BVarIdx → V), (e.stripPis n).isSome = true →
    eval M φ σ ρ e = piTele (evalTele M φ σ n ρ e) fun as => eval M φ σ (pushList as ρ) (piBody n e)
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, ρ, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [evalTele, piTele_cons, eval_forallE, piBody, pushList]
    congr 1; funext a
    exact eval_piTele n (push a ρ) h

/-- A graded ∀-telescope's domains are types along every fit. -/
theorem teleTy_of_WD : ∀ (n : Nat) {e : Expr} {ρ : BVarIdx → V}, (e.stripPis n).isSome = true →
    WellDenoted M φ σ ρ e → TeleTy (evalTele M φ σ n ρ e)
  | 0, _, _, _, _ => trivial
  | n + 1, .forallE A B, ρ, h, hw => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    rw [WD_forallE] at hw
    exact TeleTy_cons.mpr ⟨hw.2.1, fun a ha => teleTy_of_WD n h (hw.2.2.1 a ha)⟩

/-- A spine's value, as `appList`. -/
theorem eval_mkAppN_appList (ρ : BVarIdx → V) (f : Expr) (as : List Expr) :
    eval M φ σ ρ (Expr.mkAppN f as) = appList (eval M φ σ ρ f) (as.map (eval M φ σ ρ)) := by
  rw [eval_mkAppN, appList, List.foldl_map]

/-- A spine whose application clauses hold on values, of graded parts, is graded. -/
theorem WD_mkAppN_of_spineOk {ρ : BVarIdx → V} : ∀ (as : List Expr) {f : Expr},
    WellDenoted M φ σ ρ f → (∀ x ∈ as, WellDenoted M φ σ ρ x) →
    SpineOk (eval M φ σ ρ f) (as.map (eval M φ σ ρ)) →
    WellDenoted M φ σ ρ (Expr.mkAppN f as)
  | [], _, hf, _, _ => hf
  | a :: as, f, hf, has, hs => by
    obtain ⟨hap, hs'⟩ := hs
    exact WD_mkAppN_of_spineOk as (f := .app f a)
      (by rw [WD_app]; exact ⟨hf, has a List.mem_cons_self, hap⟩)
      (fun x hx => has x (List.mem_cons_of_mem a hx)) hs'

/-- **A member of a stored ∀-telescope applied to a fitting spine** is graded and lies in the
telescope's body at the spine's values (the fit-to-application kit, through `piTele`). -/
theorem WD_mkAppN_of_fit {ρ ρ' : BVarIdx → V} (as : List Expr) {T f : Expr}
    (hpis : (T.stripPis as.length).isSome = true) (hT : WellDenoted M φ σ ρ' T)
    (hf : WellDenoted M φ σ ρ f) (has : ∀ x ∈ as, WellDenoted M φ σ ρ x)
    (hmem : eval M φ σ ρ f ∈ˢ eval M φ σ ρ' T)
    (hfit : FitsS (evalTele M φ σ as.length ρ' T) (as.map (eval M φ σ ρ))) :
    WellDenoted M φ σ ρ (Expr.mkAppN f as) ∧
      eval M φ σ ρ (Expr.mkAppN f as) ∈ˢ
        eval M φ σ (pushList (as.map (eval M φ σ ρ)) ρ') (piBody as.length T) := by
  rw [eval_piTele _ ρ' hpis] at hmem
  refine ⟨WD_mkAppN_of_spineOk as hf has
    (spineOk_of_mem _ hmem (teleTy_of_WD _ hpis hT) hfit), ?_⟩
  rw [eval_mkAppN_appList]
  exact appList_mem _ hmem hfit

/-- **A resolving term's value telescope is the same in two models agreeing on the stored
names** (shared by the rules tier's and the block records' transports). -/
theorem evalTele_congr_M {env : ConLeche.Env} {M M' : Name → List Nat → V}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, e.constsResolve env = true →
      evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [evalTele]
    rw [eval_congr_M hM _ h.1]
    congr 1; funext a
    exact evalTele_congr_M hM n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_M hM n ρ (e := .bvar 0) rfl

/-- **The value telescope of a free-variable-free term** does not read `σ`. -/
theorem evalTele_fvar_irrel (σ σ' : Nat → V) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, e.hasFvar = false →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [evalTele]
    rw [eval_fvar_irrel h.1 σ σ']
    congr 1; funext a
    exact evalTele_fvar_irrel σ σ' n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_fvar_irrel σ σ' n ρ (by rfl)

/-- `evalTele` reads the free-variable valuation only below the term's free variables. -/
theorem evalTele_congr_σ {d : Nat} {σ σ' : Nat → V} (hσ : ∀ l, l < d → σ l = σ' l) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, Expr.fvarsBelow d e →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [evalTele]
    rw [eval_congr_σ hσ ρ h.1]
    congr 1; funext a
    exact evalTele_congr_σ hσ n _ h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_σ hσ n ρ (e := .bvar 0) trivial

theorem evalTele_bvar0 {M M' : Name → List Nat → V} {φ φ' : Name → Nat} {σ σ' : Nat → V} :
    ∀ (n : Nat) (ρ ρ' : BVarIdx → V),
      evalTele M φ σ n ρ (.bvar 0) = evalTele M' φ' σ' n ρ' (.bvar 0)
  | 0, _, _ => rfl
  | n + 1, ρ, ρ' => by
    simp only [evalTele]
    congr 1; funext _; exact evalTele_bvar0 n ρ ρ'

/-- **Level instantiation is a change of level valuation**, telescope-wise. -/
theorem evalTele_instLevels {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (ks : List Name) (us : List Level) :
    ∀ (n : Nat) (e : Expr) (ρ : BVarIdx → V),
      evalTele M φ σ n ρ (e.instantiateLevelParams ks us) =
        evalTele M (Level.substFn φ ks us) σ n ρ e
  | 0, _, _ => rfl
  | n + 1, .forallE A B, ρ => by
    simp only [Expr.instantiateLevelParams, evalTele, eval_instLevels]
    congr 1; funext a; exact evalTele_instLevels ks us n B (push a ρ)
  | n + 1, .bvar _, ρ | n + 1, .fvar _ _, ρ | n + 1, .sort _, ρ | n + 1, .const _ _, ρ
  | n + 1, .app _ _, ρ | n + 1, .lam _ _, ρ | n + 1, .letE _ _ _, ρ | n + 1, .lit _, ρ
  | n + 1, .proj _ _ _, ρ => by
    simp only [Expr.instantiateLevelParams, evalTele]
    congr 1; funext _; exact evalTele_bvar0 n ρ ρ

end ConLeche.Sem
