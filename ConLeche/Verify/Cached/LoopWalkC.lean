module

public import ConLeche.Verify.Cached.LoopSpecialiseC
import ConLeche.Verify.InferLemmas

public section

/-!
# The walks inside `whnf`'s loop: major premises and ι

What a function of the loop answers reduces as what it was asked, both unfolded (`OpenLe`,
`MemoLe`).  This file has the relations, the hypothesis on the knot one level down (`LSim`), the
preparation of a major premise and the ι step.
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP

variable {mode : CheckMode} {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat}

/-! ## Closed terms: one depth is every depth -/

theorem _root_.ConLeche.OpenLe.of_core_at (henv : EnvWF env) {nv : Option Nat} {A : Nat → Prop}
    {t q : Expr} (ht : t.looseBVarsBounded 0 = true) (hq : q.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (ws : ∀ d, WScoped d t → WScoped d q)
    (h : whnfCore mode eager env d t = whnfCore mode eager env d q) :
    OpenLe mode eager env nv A t q :=
  .of_closed ht hq ws fun d' hw' args _ _ => by
    refine WhnfLe.of_core_eq ?_ args
    rw [whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB, h,
      whnfCore_depth_inv henv (ws d hw).to_wscopedB (ws d' hw').to_wscopedB]

/-- An answer of the pure `whnfCore` at one depth. -/
theorem _root_.ConLeche.OpenLe.of_whnfCore_at (henv : EnvWF env) {nv : Option Nat} {A : Nat → Prop}
    {t v : Expr} (ht : t.looseBVarsBounded 0 = true) (hv : v.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (h : whnfCore mode eager env d t = .ok v) : OpenLe mode eager env nv A t v :=
  .of_closed ht hv
    (fun d' hw' => whnfCore_WScoped henv
      ((whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h) hw')
    fun d' hw' args _ _ => WhnfLe.of_whnfCore
      ((whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h) args

/-- An answer of the pure `whnf` at one depth: for the term alone. -/
theorem _root_.ConLeche.OpenLe.of_whnf_at (henv : EnvWF env) {nv : Option Nat}
    {t v : Expr} (ht : t.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (h : whnf mode eager env d t = .ok v) :
    OpenLe mode eager env nv (· = 0) t v :=
  .of_closed ht (whnf_looseBVars henv h ht)
    (fun d' hw' => whnf_WScoped henv
      ((whnf_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h) hw')
    fun d' hw' args _ ha => by
      obtain rfl := List.eq_nil_of_length_eq_zero ha
      exact WhnfLe₀.of_whnf ((whnf_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h)

/-- **A closed term's good answer in the loop is the pure one.** -/
theorem _root_.ConLeche.OpenLe.exact {nv : Option Nat} {A : Nat → Prop} (hA : A 0) {t q v : Expr}
    (h : OpenLe mode eager env nv A t q) (ht : t.looseBVarsBounded 0 = true) (hw : WScoped d t)
    (hq : whnf mode eager env d q = .ok v) (hg : goodAnswer env v = true) :
    whnf mode eager env d t = .ok v :=
  h.closed ht hw [] (by simp [InstArgs]) hA v hq hg

/-! ## The relations -/

/-- What a function of the loop answers for `e`. -/
structure LRes (mode : CheckMode) (eager : Bool) (env : Env) (A : Nat → Prop) (e v : Expr)
    (s s' : CState) : Prop where
  step : LStep mode eager env s s'
  memo : MemoLe mode eager env s'.loops.specs s'.loops.natVar A e v

theorem MemoLe.ltm {nv : Option Nat} {A : Nat → Prop} {e v : Expr}
    (h : MemoLe mode eager env S nv A e v) (he : WScoped d (unspec S e)) : LTm S d v :=
  ⟨h.val, h.le.ws d he⟩

theorem LRes.ltm {A : Nat → Prop} {e v : Expr} {s s' : CState} (h : LRes mode eager env A e v s s')
    (he : LTm s.loops.specs d e) : LTm s'.loops.specs d v :=
  h.memo.ltm (he.grow h.step.le).ws

theorem LRes.refl {A : Nat → Prop} {e : Expr} {s : CState} (hs : CSOK mode eager env s)
    (he : SpecOK s.loops.specs e 0) : LRes mode eager env A e e s s :=
  ⟨.refl hs, he, he, .refl _⟩

theorem LRes.trans {A : Nat → Prop} {e e' v : Expr} {s s₁ s' : CState}
    (h₁ : LRes mode eager env A e e' s s₁) (h₂ : LRes mode eager env A e' v s₁ s') :
    LRes mode eager env A e v s s' := by
  refine ⟨h₁.step.trans h₂.step, (h₁.memo.key).grow h₂.step.le, h₂.memo.val, ?_⟩
  have h := (h₁.memo.grow h₂.step.le).le
  rw [← h₂.step.nv] at h
  exact h.trans h₂.memo.le

/-- **The hypothesis on the loop's entry points one level down**, once a recursor is specialised. -/
structure LSim (eager : Bool) (env : Env) (f : Nat) : Prop where
  core : ∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK .verified eager env s → Hot s →
    LTm s.loops.specs d e → whnfCoreI .verified (mkFEnv env) eager f .loops d e s = .ok (v, s') →
    LRes .verified eager env AnyArgs e v s s'
  inn : ∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK .verified eager env s → Hot s →
    LTm s.loops.specs d e → whnfInI .verified (mkFEnv env) eager f d e s = .ok (v, s') →
    LRes .verified eager env (· = 0) e v s s'
  rule : ∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK .verified eager env s → Hot s →
    LTm s.loops.specs d e → whnfRuleI .verified (mkFEnv env) eager f d e s = .ok (v, s') →
    LRes .verified eager env AnyArgs e v s s'

end ConLeche.Cached
