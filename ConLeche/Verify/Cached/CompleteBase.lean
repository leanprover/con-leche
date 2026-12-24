module

public import ConLeche.Verify.Cached.DiscC1

public section

/-!
# Completeness of the cached core: vocabulary

The converse of the simulation: where the pure core answers, so does the cached one, from any state
that is right.  An exception post `⊥` says that a run answers, neither throwing nor diverging (a
diverging run is an error, `CheckM.bot`).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche.Expr Std.WP
open scoped Lean.Order

/-- The computation answers. -/
@[expose] def Answers {α : Type} (x : CheckM α) : Prop := ∃ v, x = .ok v

@[conleche_grind →] theorem Answers.of_bind {α β : Type} {x : CheckM α} {f : α → CheckM β}
    (h : Answers (x >>= f)) : Answers x := by
  obtain ⟨v, h⟩ := h
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => exact nomatch h

@[conleche_grind =] theorem Answers.error {α : Type} (e : CheckError) :
    Answers (.error e : CheckM α) = False :=
  eq_false fun ⟨_, h⟩ => nomatch h

@[conleche_grind =] theorem Answers.throw {α : Type} (e : CheckError) :
    Answers (throw e : CheckM α) = False := Answers.error e

/-- The invariant of a run without specialised loops. -/
structure COK (eager : Bool) (env : Env) (s : CState) : Prop where
  ok : CSOK .verified eager env s
  plain : s.loops.enabled = false

/-- **The entry points `r` answer where `G` does**, with the same answer. -/
structure Total (eager : Bool) (env : Env) (G : CoreFns) (r : CoreFnsC) : Prop where
  whnfCore : ∀ {c : Bool} {s₀ : CState} {d : Nat} {i : Expr}, COK eager env s₀ →
    Expr.WScoped d i → Answers (G.whnfCore c d i) →
    ⦃fun s => s = s₀⦄ r.whnfCore (.ofCheap c) d i
    ⦃fun v s' => COK eager env s' ∧ G.whnfCore c d i = .ok v ∧ Expr.WScoped d v; ⊥⦄
  whnf : ∀ {s₀ : CState} {d : Nat} {i : Expr}, COK eager env s₀ →
    Expr.WScoped d i → Answers (G.whnf d i) →
    ⦃fun s => s = s₀⦄ r.whnf d i
    ⦃fun v s' => COK eager env s' ∧ G.whnf d i = .ok v ∧ Expr.WScoped d v; ⊥⦄
  infer : ∀ {s₀ : CState} {d : Nat} {i : Expr}, COK eager env s₀ →
    Expr.WScoped d i → Answers (G.infer d i) →
    ⦃fun s => s = s₀⦄ r.infer false d i
    ⦃fun v s' => COK eager env s' ∧ G.infer d i = .ok v ∧ Expr.WScoped d v; ⊥⦄
  inferIO : ∀ {s₀ : CState} {d : Nat} {i : Expr}, COK eager env s₀ →
    Expr.WScoped d i → Answers (G.inferIO d i) →
    ⦃fun s => s = s₀⦄ r.infer true d i
    ⦃fun v s' => COK eager env s' ∧ G.inferIO d i = .ok v ∧ Expr.WScoped d v; ⊥⦄
  defeq : ∀ {s₀ : CState} {d : Nat} {a b : Expr}, COK eager env s₀ →
    Expr.WScoped d a → Expr.WScoped d b → Answers (G.defeq d a b) →
    ⦃fun s => s = s₀⦄ r.defeq d a b
    ⦃fun v s' => COK eager env s' ∧ G.defeq d a b = .ok v; ⊥⦄
  defeqE : ∀ {s₀ : CState} {d : Nat} {a b : Expr}, COK eager env s₀ →
    Expr.WScoped d a → Expr.WScoped d b → Answers (G.defeqE d a b) →
    ⦃fun s => s = s₀⦄ r.defeqE d a b
    ⦃fun v s' => COK eager env s' ∧ G.defeqE d a b = .ok v; ⊥⦄

/-- Filling the tables of pure functions keeps the invariant. -/
theorem COK.fill {eager : Bool} {env : Env} {s s' : CState} (hs : COK eager env s)
    (h : PureFill env s s') : COK eager env s' :=
  ⟨hs.ok.fill h, by rw [h.loops]; exact hs.plain⟩
grind_pattern [conleche_grind] COK.fill => COK eager env s, PureFill env s s'

theorem COK.tables {eager : Bool} {env : Env} {s : CState} (hs : COK eager env s) :
    PureTablesOK env s := hs.ok.tables
grind_pattern [conleche_grind] COK.tables => COK eager env s

section Walks

variable {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC}

theorem defeqArgC_total (ih : Total eager env G r₀) {s₀ : CState} {d : Nat} {a ta ty : Expr}
    (hs : COK eager env s₀) (hwta : Expr.WScoped d ta) (hwty : Expr.WScoped d ty)
    (hG : Answers (defeqArg G d a ta ty)) :
    ⦃fun s => s = s₀⦄ defeqArgI r₀ d a ta ty
    ⦃fun v s' => COK eager env s' ∧ defeqArg G d a ta ty = .ok v; ⊥⦄ := by
  sym only [conleche_grind, defeqArg] =>
    vcgen [defeqArgI.eq_def, ih.defeq hs, ih.defeqE hs] <;> finish

theorem defEqListC_total (ih : Total eager env G r₀) {d : Nat} :
    ∀ {args brgs : List Expr} {s₀ : CState}, COK eager env s₀ →
      AllWS d args → AllWS d brgs → Answers (defEqList G env d args brgs) →
      ⦃fun s => s = s₀⦄ defEqListI r₀ d args brgs
      ⦃fun v s' => COK eager env s' ∧ defEqList G env d args brgs = .ok v; ⊥⦄ := by
  intro args
  induction args with
  | nil =>
    intro brgs
    cases brgs <;> intro _ _ _ _ _ <;>
      sym only [conleche_grind, defEqList] => vcgen [defEqListI.eq_def] <;> finish
  | cons a as ihA =>
    intro brgs
    cases brgs with
    | nil =>
      intro _ _ _ _ _
      sym only [conleche_grind, defEqList] => vcgen [defEqListI.eq_def] <;> finish
    | cons b bs =>
      intro _ _ _ _ _
      sym only [conleche_grind, defEqList.eq_2] =>
        vcgen [defEqListI.eq_def, ih.defeq, ihA] <;> finish

theorem defeqSpineC_total (ih : Total eager env G r₀) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : COK eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Answers (defeqSpine G env d a b)) :
    ⦃fun s => s = s₀⦄ defeqSpineI r₀ d a b
    ⦃fun v s' => COK eager env s' ∧ defeqSpine G env d a b = .ok v; ⊥⦄ := by
  sym only [conleche_grind, defeqSpine] =>
    vcgen [defeqSpineI.eq_def, isEquivListLM_spec (env := env), defEqListC_total ih] <;> finish

theorem ensureSortC_total (ih : Total eager env G r₀) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : COK eager env s₀) (hw : Expr.WScoped d i) (hG : Answers (ensureSort G env d i)) :
    ⦃fun s => s = s₀⦄ ensureSortI r₀ d i
    ⦃fun v s' => COK eager env s' ∧ ensureSort G env d i = .ok v; ⊥⦄ := by
  sym only [conleche_grind, ensureSort] =>
    vcgen [ensureSortI.eq_def, ih.whnf] <;> finish

end Walks

end ConLeche.Cached
