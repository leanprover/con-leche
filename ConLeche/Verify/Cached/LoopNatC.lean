module

public import ConLeche.Verify.Cached.LoopMajorC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.Cached.GuardsC
import ConLeche.Verify.EnvBound

public section

/-!
# The operations on literals inside `whnf`'s loop
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat} {r₀ : CoreFnsC}

theorem litOpsOk_env (h : litOpsOk env.find? = true) : LoopEnv env := by
  unfold litOpsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨fun c hc ci hci => ?_, fun c hc ci hci => ?_, fun ci hci => ?_, ?_⟩
  · have := List.all_eq_true.mp h₁ c hc
    rw [hci] at this
    cases ci with
    | defnInfo cv v h => exact ⟨cv, v, h, rfl⟩
    | _ => exact absurd this Bool.false_ne_true
  · have := List.all_eq_true.mp h₂ c hc
    rw [hci] at this
    cases ci with
    | ctorInfo cv nP nF T => exact ⟨cv, nP, nF, T, rfl, by simpa using this⟩
    | _ => exact absurd this Bool.false_ne_true
  · rw [hci] at h₃
    cases ci with
    | ctorInfo cv nP nF T => exact ⟨cv, nP, nF, T, rfl⟩
    | _ => exact absurd h₃ Bool.false_ne_true
  · cases hz : env.find? natZeroName with
    | none => rw [hz] at h₄; exact absurd h₄ Bool.false_ne_true
    | some ci =>
      rw [hz] at h₄
      cases ci with
      | ctorInfo cv nP nF T => exact ⟨cv, nP, nF, T, rfl⟩
      | _ => exact absurd h₄ Bool.false_ne_true

/-- What the operations on literals read. -/
@[expose] def LitArg (w : Expr) : Prop := (∃ l, w = .lit l) ∨ w = .const natZeroName []

theorem rawNatLit_arg {w : Expr} {k : Nat} (h : rawNatLit? w = some k) : LitArg w := by
  unfold rawNatLit? at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · rename_i c
    by_cases hc : c = natZeroName
    · subst hc; exact .inr rfl
    · simp [hc] at h
  · exact nomatch h

theorem rawByteLit_arg {w : Expr} {k : ByteArray} (h : rawByteLit? w = some k) : LitArg w := by
  unfold rawByteLit? at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact nomatch h

/-- What an operation on literals reads, unfolded. -/
theorem LitArg.unspec {w : Expr} (h : LitArg w) : unspec S w = w := by
  rcases h with ⟨l, rfl⟩ | rfl <;> rfl

theorem LitArg.whnf (hE : LoopEnv env) {w : Expr} (h : LitArg w) :
    whnf (.verified lim) eager env d w = .ok w ∧ goodAnswer env w = true := by
  rcases h with ⟨l, rfl⟩ | rfl
  · refine ⟨?_, rfl⟩
    rw [whnf_unfold]; unfold whnfBody whnfStep; rw [whnfCore_def, whnfCore_unfold]; rfl
  · obtain ⟨cv, nP, nF, T, hz⟩ := hE.zero
    exact ⟨whnf_ctor hE (isCtorApp_iff.mpr ⟨_, _, _, _, _, _, rfl, hz⟩) rfl,
      goodAnswer_ctor rfl hz⟩

/-- An argument that the loop answers with a literal is one at every instance. -/
theorem LitArg.inst (hE : LoopEnv env) {nv : Option Nat} {T w : Expr} (h : LitArg w)
    (hle : OpenLe (.verified lim) eager env nv (· = 0) T w) {d : Nat} {σ : List Expr}
    (hσ : Closing (.verified lim) eager env d nv σ) (hw : WScoped d T)
    (hb : T.looseBVarsBounded σ.length = true) :
    ConLeche.whnf (.verified lim) eager env d (T.instantiateLift σ) = .ok w := by
  have := hle.whnfLe rfl hE hσ hw hb (args := []) (by simp [InstArgs]) rfl
  refine this w ?_ (h.whnf (lim := lim) (eager := eager) (d := d) hE).2
  have hin : w.instantiateLift σ = w := by rcases h with ⟨l, rfl⟩ | rfl <;> rfl
  show ConLeche.whnf _ _ _ _ (w.instantiateLift σ) = _
  rw [hin]; exact (h.whnf (lim := lim) hE).1

/-- Off a specialised recursor's application, reading a literal is reading the unfolded term. -/
theorem rawLit_unspec {w : Expr} (h : SpecOK S w 0) (hn : specNum? w.getAppFn = none) :
    rawNatLit? (unspec S w) = rawNatLit? w ∧ rawByteLit? (unspec S w) = rawByteLit? w := by
  cases w with
  | app f a =>
    have := unspec_spine h hn
    have happ : ∃ f' a', unspec S (.app f a) = .app f' a' := by
      rw [this, getAppArgs, List.map_append, mkAppN_append]; exact ⟨_, _, rfl⟩
    obtain ⟨f', a', h⟩ := happ
    rw [h]; exact ⟨rfl, rfl⟩
  | fvar i ty =>
    simp only [getAppFn] at hn
    have : unspec S (.fvar i ty) = .fvar i ty := by simp [unspec, unspecL, hn, mkAppN]
    rw [this]; exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- What `whnfArgI` answers in the loop. -/
structure ArgOK (lim : Nat) (eager : Bool) (env : Env) (d : Nat) (e w : Expr) (s s' : CState) : Prop where
  step : LStep (.verified lim) eager env s s'
  ok : SpecOK s'.loops.specs w 0
  le : OpenLe (.verified lim) eager env s.loops.natVar (· = 0) (unspec s.loops.specs e) (unspec s'.loops.specs w)
  exact_ : isOpen e = false → specNum? w.getAppFn = none ∧
    whnf (.verified lim) eager env d (unspec s.loops.specs e) = .ok (unspec s'.loops.specs w)

theorem whnfArg_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {e w : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d e)
    (h : whnfArgI (mkFEnv env) r₀ .loops d e s = .ok (w, s')) :
    ArgOK lim eager env d e w s s' := by
  have hE := hs.loops.lits hh
  rw [whnfArgI.eq_def] at h
  simp only [CoreAt.inLoops, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨hr, hfin, -⟩ := il.inn hs hh he h₁
  have hle := hr.memo.le
  rw [unspec_grow hr.step.le he.ok] at hle
  have hwl := hr.ltm he
  -- an answer for a closed argument that is `whnf`'s
  have fin : ∀ hop : isOpen e = false, whnf (.verified lim) eager env d (unspec s₁.loops.specs w₁) =
      .ok (unspec s₁.loops.specs w₁) → goodAnswer env (unspec s₁.loops.specs w₁) = true →
      whnf (.verified lim) eager env d (unspec s.loops.specs e) = .ok (unspec s₁.loops.specs w₁) :=
    fun hop hw hg => hle.exact rfl hE (A := (· = 0)) rfl (he.closed hs.loops hop) he.ws hw hg
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨hr.step, hr.memo.val, hle, fun hop => ?_⟩
    simp only [hop, Bool.or_false, Bool.or_eq_true] at hc
    rcases hc with hc | ha
    · obtain ⟨l, rfl⟩ : ∃ l, w₁ = .lit l := by
        cases w₁ with
        | lit l => exact ⟨l, rfl⟩
        | _ => exact absurd hc Bool.false_ne_true
      have hl : LitArg (.lit l) := .inl ⟨l, rfl⟩
      exact ⟨rfl, fin hop (hl.whnf (lim := lim) hE).1 (hl.whnf (lim := lim) (d := d) (eager := eager) hE).2⟩
    · obtain ⟨hn, hg⟩ := isWhnfAnswer_good hr.memo.val ha
      exact ⟨hn, fin hop (whnf_answer hE hr.memo.val ha (hfin (.inl hop)) hwl.ws) hg⟩
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    replace hc := hc.1
    obtain ⟨out, s₂, h₂, h⟩ := run_bind.mp h
    have he₁ := he.grow hr.step.le
    obtain ⟨rfl, hs₂, hout⟩ := unspecM_run hr.step.ok he₁.ok h₂
    obtain ⟨hst₃, hi, hw⟩ := outsideM_run (Q := fun w =>
        whnf (.verified lim) eager env d (unspec s₁.loops.specs e) = .ok w ∧ WScoped d w) hs₂ (fun S => (il.keeps S).whnf ..)
      (fun s₁ v s₂ hs hr => run_sound (ih.whnf hs he₁.ws) hr) h
    rw [unspec_grow hr.step.le he.ok] at hi
    have hst := hr.step.trans ((LStep.of_out hs₂ hout).trans hst₃)
    refine ⟨hst, SpecOK_WScoped hw 0, ?_, fun _ => ⟨specNum?_WScoped hw.getAppFn, ?_⟩⟩
    · rw [unspec_WScoped hw]
      exact .of_whnf_at henv (he.closed hs.loops hc.2) he.ws hi
    · rw [unspec_WScoped hw]; exact hi

/-! ## The operations -/

theorem run_throw {α : Type} {e : CheckError} {s s' : CState} {a : α} :
    ¬ ((throw e : CheckCM α) s = .ok (a, s')) := fun h => nomatch h

/-- What `reduceNatI` answers in the loop.  A marker can stand for an operation, which is computed after the marker
has unfolded. -/
structure NatOK (lim : Nat) (eager : Bool) (env : Env) (d : Nat) (e : Expr) (o : Option Expr) (s s' : CState) :
    Prop where
  step : LStep (.verified lim) eager env s s'
  value : ∀ r, o = some r → LitOpValue r ∧
    OpenStep (.verified lim) eager env s.loops.natVar (· = 0) (unspec s.loops.specs e) r
  exact_ : isOpen e = false → ¬ MarkHead s.loops.specs e →
    reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec s.loops.specs e) = .ok o

theorem NatOK.none {e : Expr} {s : CState} (hs : CSOK (.verified lim) eager env s)
    (h : ¬ MarkHead s.loops.specs e →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec s.loops.specs e) = .ok none) :
    NatOK lim eager env d e none s s := ⟨.refl hs, fun _ h => (nomatch h), fun _ => h⟩

/-- An operation of one argument.  `P w` is what its answer needs of the argument `w` (the limit
on the size of the literal it computes, `CoreConfig.maxNatSize`): the loop's run has checked it. -/
theorem natUnary {c : Name} (hc : c ∈ litOpNames ∨ c = natSuccName) (hE : LoopEnv env)
    {K : Expr → Option Expr} {P : Expr → Prop}
    (hp : ∀ d t w, whnf (.verified lim) eager env d t = .ok w → P w →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (.app (.const c []) t) =
        .ok (K w))
    (hK : ∀ w r, K w = some r → LitArg w)
    (hu : ∀ (S : Array SpecRec) w, SpecOK S w 0 → specNum? w.getAppFn = none → K (unspec S w) = K w)
    (hPu : ∀ (S : Array SpecRec) w, SpecOK S w 0 → specNum? w.getAppFn = none → P w → P (unspec S w))
    {t w : Expr} {s s' : CState} (h : ArgOK lim eager env d t w s s') (hP : P w) :
    NatOK lim eager env d (.app (.const c []) t) (K w) s s' := by
  refine ⟨h.step, fun r hr => ?_, fun ho _ => ?_⟩
  · have hl := hK w r hr
    refine ⟨?_, ?_⟩
    · refine reduceNat_value (cfg := .verified lim) (r := pureFns (.verified lim) eager env) (env := env) (d := d)
        (e := .app (.const c []) w) ?_
      rw [hp d w w (hl.whnf hE).1 hP, hr]
    · refine .litOp hE (c := c) (us := []) rfl hc ?_ fun d' σ hσ hw hb => ?_
      · refine reduceNat_value (cfg := .verified lim) (r := pureFns (.verified lim) eager env) (env := env) (d := d)
          (e := .app (.const c []) w) ?_
        rw [hp d w w (hl.whnf hE).1 hP, hr]
      · have hle := h.le
        rw [hl.unspec] at hle
        show reduceNat (.verified lim) _ env d' (.app (.const c []) ((unspec s.loops.specs t).instantiateLift σ)) = _
        have hw' : WScoped d' (.app (.const c []) (unspec s.loops.specs t)) := hw
        have hb' : (Expr.app (.const c []) (unspec s.loops.specs t)).looseBVarsBounded σ.length = true := hb
        simp only [WScoped] at hw'
        simp only [looseBVarsBounded, Bool.true_and] at hb'
        rw [hp _ _ w (hl.inst hE hle hσ hw'.2 hb') hP, hr]
  · have ho' : isOpen t = false := by
      rw [isOpen_false] at ho ⊢
      simpa [looseBVarsBounded] using ho
    obtain ⟨hn, hx⟩ := h.exact_ ho'
    show reduceNat (.verified lim) _ env d (.app (.const c []) (unspec s.loops.specs t)) = _
    rw [hp _ _ _ hx (hPu _ w h.ok hn hP), hu _ w h.ok hn]

/-- An operation of two arguments: the first one is no literal. -/
theorem natBinary_none {c : Name}
    {K₁ : Expr → Bool}
    (hp : ∀ d a b w₁, whnf (.verified lim) eager env d a = .ok w₁ → K₁ w₁ = false →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (.app (.app (.const c []) a) b) =
        .ok none)
    (hu₁ : ∀ (S : Array SpecRec) w, SpecOK S w 0 → specNum? w.getAppFn = none → K₁ (unspec S w) = K₁ w)
    {a b w₁ : Expr} {s s₁ : CState} (h₁ : ArgOK lim eager env d a w₁ s s₁) (hw₁ : K₁ w₁ = false) :
    NatOK lim eager env d (.app (.app (.const c []) a) b) none s s₁ := by
  refine ⟨h₁.step, fun _ h => (nomatch h), fun ho _ => ?_⟩
  have ho' : isOpen a = false := by
    rw [isOpen_false] at ho ⊢
    simp only [looseBVarsBounded, Bool.and_eq_true] at ho; exact ho.1.2
  obtain ⟨hn, hx⟩ := h₁.exact_ ho'
  show reduceNat (.verified lim) _ env d (.app (.app (.const c []) (unspec s.loops.specs a)) (unspec s.loops.specs b)) = _
  exact hp _ _ _ _ hx (by rw [hu₁ _ w₁ h₁.ok hn, hw₁])

/-- An operation of two arguments.  `P w₁ w₂` is what its answer needs of the arguments (the limit
on the size of the literal it computes): the loop's run has checked it. -/
theorem natBinary {c : Name} (hc : c ∈ litOpNames) (hE : LoopEnv env)
    {K₁ : Expr → Bool} {K : Expr → Expr → Option Expr} {P : Expr → Expr → Prop}
    (hp : ∀ d a b w₁ w₂, whnf (.verified lim) eager env d a = .ok w₁ → K₁ w₁ = true →
      whnf (.verified lim) eager env d b = .ok w₂ → P w₁ w₂ →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (.app (.app (.const c []) a) b) =
        .ok (K w₁ w₂))
    (hK₁ : ∀ w, K₁ w = true → LitArg w) (hK : ∀ w₁ w₂ r, K w₁ w₂ = some r → LitArg w₂)
    (hu : ∀ (S : Array SpecRec) w₁ w, SpecOK S w 0 → specNum? w.getAppFn = none →
      K w₁ (unspec S w) = K w₁ w)
    (hPu : ∀ (S : Array SpecRec) w₁ w, SpecOK S w 0 → specNum? w.getAppFn = none →
      P w₁ w → P w₁ (unspec S w))
    {a b w₁ w₂ : Expr} {s s₁ s' : CState} (hh : HasSpecs s) (h₁ : ArgOK lim eager env d a w₁ s s₁) (hw₁ : K₁ w₁ = true)
    (hb : SpecOK s.loops.specs b 0) (h₂ : ArgOK lim eager env d b w₂ s₁ s') (hP : P w₁ w₂) :
    NatOK lim eager env d (.app (.app (.const c []) a) b) (K w₁ w₂) s s' := by
  have hl₁ := hK₁ w₁ hw₁
  have hub : unspec s₁.loops.specs b = unspec s.loops.specs b := unspec_grow h₁.step.le hb
  refine ⟨h₁.step.trans h₂.step, fun r hr => ?_, fun ho _ => ?_⟩
  · have hl₂ := hK w₁ w₂ r hr
    have hv : LitOpValue r := by
      refine reduceNat_value (cfg := .verified lim) (r := pureFns (.verified lim) eager env) (env := env) (d := d)
        (e := .app (.app (.const c []) w₁) w₂) ?_
      rw [hp d w₁ w₂ w₁ w₂ (hl₁.whnf hE).1 hw₁ (hl₂.whnf hE).1 hP, hr]
    refine ⟨hv, .litOp hE (c := c) (us := []) rfl (.inl hc) hv fun d' σ hσ hw hb => ?_⟩
    have hle₁ := h₁.le
    have hle₂ := h₂.le
    rw [hl₁.unspec] at hle₁
    rw [hl₂.unspec, hub, h₁.step.nv hh] at hle₂
    have hw' : WScoped d' (.app (.app (.const c []) (unspec s.loops.specs a)) (unspec s.loops.specs b)) := hw
    have hb' : (Expr.app (.app (.const c []) (unspec s.loops.specs a))
      (unspec s.loops.specs b)).looseBVarsBounded σ.length = true := hb
    simp only [WScoped] at hw'
    simp only [looseBVarsBounded, Bool.true_and, Bool.and_eq_true] at hb'
    show reduceNat (.verified lim) _ env d' (.app (.app (.const c []) ((unspec s.loops.specs a).instantiateLift σ))
      ((unspec s.loops.specs b).instantiateLift σ)) = _
    rw [hp _ _ _ w₁ w₂ (hl₁.inst hE hle₁ hσ hw'.1.2 hb'.1) hw₁ (hl₂.inst hE hle₂ hσ hw'.2 hb'.2) hP, hr]
  · rw [isOpen_false] at ho
    simp only [looseBVarsBounded, Bool.and_eq_true] at ho
    obtain ⟨hn₁, hx₁⟩ := h₁.exact_ (isOpen_false.mpr ho.1.2)
    obtain ⟨hn₂, hx₂⟩ := h₂.exact_ (isOpen_false.mpr ho.2)
    show reduceNat (.verified lim) _ env d (.app (.app (.const c []) (unspec s.loops.specs a)) (unspec s.loops.specs b)) = _
    rw [hl₁.unspec] at hx₁
    rw [hub] at hx₂
    rw [hp _ _ _ w₁ _ hx₁ hw₁ hx₂ (hPu _ w₁ w₂ h₂.ok hn₂ hP), hu _ w₁ w₂ h₂.ok hn₂]

theorem run_get_pure {α β : Type} {g : CState → α} {k : α → CheckCM β} {s s' : CState} {b : β} :
    ((do let s ← get; pure (g s)) >>= k) s = .ok (b, s') ↔ k (g s) s = .ok (b, s') := Iff.rfl

/-- The constant at the head of a specialised recursor's application, unfolded. -/
theorem spec_head {l : LoopState} (hl : LoopOK (.verified lim) eager env l) {e : Expr} {i : Nat}
    (hn : specNum? e.getAppFn = some i) {sr : SpecRec} (hi : l.specs[i]? = some sr) (hm : sr.mark = none) {c : Name}
    {us : List Level} (hf : (unspec l.specs e).getAppFn = .const c us) : c = sr.recN := by
  have hw := hl.specs i sr hi hm
  rw [unspec_spec_spine hn hi, sr.term_eq, getAppFn_mkAppN] at hf
  rw [projChain_const _ _ hf, getAppFn_mkAppN, hw.out, instantiateLift_mkAppN, getAppFn_mkAppN] at hf
  injection hf with hf _; exact hf.symm

/-- An application that is no operation. -/
theorem natOther (hE : LoopEnv env) {l : LoopState} (hl : LoopOK (.verified lim) eager env l) {e : Expr} (h : SpecOK l.specs e 0)
    (hm : ¬ MarkHead l.specs e) (hx : ∀ c t, e ≠ .app (.const c []) t) (hy : ∀ c a b, e ≠ .app (.app (.const c []) a) b) :
    reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec l.specs e) = .ok none := by
  cases hn : specNum? e.getAppFn with
  | some i =>
    obtain ⟨sr, hi, -, -⟩ := h.spine hn
    have hm : sr.mark = none := Classical.byContradiction fun h => hm ⟨i, sr, hn, hi, h⟩
    have hw := hl.specs i sr hi hm
    obtain ⟨cv, hc, -, -⟩ := hw.stored
    refine reduceNat_none_of_head fun c us hf => ?_
    obtain rfl := spec_head hl hn hi hm hf
    refine ⟨fun hm => ?_, fun hs => ?_⟩
    · obtain ⟨_, _, _, h⟩ := hE.ops _ hm _ hc; exact nomatch h
    · rw [hs] at hc; obtain ⟨_, _, _, _, h⟩ := hE.succ _ hc; exact nomatch h
  | none =>
    cases hf : e.getAppFn with
    | const c us =>
      have hu := unspec_const h hf
      unfold reduceNat
      split
      · rename_i c' t heq
        rw [heq] at hu
        have hl : e.getAppArgs.length = 1 := by
          have := congrArg List.length hu.2; simpa [getAppArgs] using this.symm
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
        have he := mkAppN_getApp e
        rw [hf, ha] at he
        have hcc : Expr.const c us = .const c' [] := hu.1.symm
        rw [hcc] at he
        exact absurd he.symm (hx _ _)
      · rename_i c' t t' heq
        rw [heq] at hu
        have hl : e.getAppArgs.length = 2 := by
          have := congrArg List.length hu.2; simpa [getAppArgs] using this.symm
        obtain ⟨a, b, ha⟩ : ∃ a b, e.getAppArgs = [a, b] := by
          match h : e.getAppArgs with
          | [a, b] => exact ⟨a, b, rfl⟩
          | [] | [_] | _ :: _ :: _ :: _ => rw [h] at hl; simp at hl
        have he := mkAppN_getApp e
        rw [hf, ha] at he
        have hcc : Expr.const c us = .const c' [] := hu.1.symm
        rw [hcc] at he
        exact absurd he.symm (hy _ _ _)
      · rfl
    | _ =>
      refine reduceNat_none_of_head fun c us hf' => ?_
      rw [unspec_spine h hn, getAppFn_mkAppN, hf] at hf'
      rw [hf] at hn
      first
        | (simp [unspec, unspecL, mkAppN, getAppFn] at hf'; done)
        | (simp [unspec, unspecL, hn, mkAppN, getAppFn] at hf'; done)
        | exact absurd hf (getAppFn_ne_app e _ _)

/-- **The operations on literals inside `whnf`'s loop.** -/
theorem reduceNatLoop_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀)
    {e : Expr} {o : Option Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d e)
    (h : reduceNatI (mkFEnv env) r₀ .loops d e s = .ok (o, s')) :
    NatOK lim eager env d e o s s' := by
  have hE := hs.loops.lits hh
  have harg : ∀ {t w : Expr} {s s' : CState}, CSOK (.verified lim) eager env s → HasSpecs s →
      LTm s.loops.specs d t → whnfArgI (mkFEnv env) r₀ .loops d t s = .ok (w, s') →
      ArgOK lim eager env d t w s s' := fun hs hh he h => whnfArg_run henv ih il hs hh he h
  have other : (∀ c t, e ≠ .app (.const c []) t) → (∀ c a b, e ≠ .app (.app (.const c []) a) b) →
      (pure none : CheckCM (Option Expr)) s = .ok (o, s') → NatOK lim eager env d e o s s' :=
    fun hx hy h => by
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact .none hs fun hm => natOther hE hs.loops he.ok hm hx hy
  rw [reduceNatI.eq_def] at h
  cases e with
  | app f₁ b =>
    cases f₁ with
    | const c us =>
      cases us with
      | cons _ _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h
      | nil =>
        have hb : LTm s.loops.specs d b := ⟨he.ok.2, by
          have := he.ws; rw [unspec_app (by trivial)] at this; simp only [WScoped] at this; exact this.2⟩
        simp only at h
        replace h := run_pure_bind.mp h
        split at h
        · rename_i hc
          rw [mkFEnv_natLit] at hc
          obtain ⟨rfl, hnl⟩ := hc
          obtain ⟨w, s₁, h₁, h⟩ := run_bind.mp h
          replace h := run_pure_bind.mp h
          have hA := harg hs hh hb h₁
          have key := natUnary (c := natSuccName) (.inr rfl) hE
            (K := fun w => (rawNatLit? w).map fun n => .lit (.natVal (n + 1)))
            (P := fun w => ∀ n, rawNatLit? w = some n →
              ¬ natSizeBytes (n + 1) > (CoreConfig.verified lim).maxNatSize)
            (fun d t w hw hP => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_left ⟨rfl, hnl⟩, whnf_def, hw]
              cases hr : rawNatLit? w with
              | none => simp only [Bind.bind, Except.bind, hr]; rfl
              | some n =>
                simp only [Bind.bind, Except.bind, hr]
                rw [ite_eq_right (hP n hr)]; rfl)
            (fun w r h => by
              cases hr : rawNatLit? w with
              | none => rw [hr] at h; exact nomatch h
              | some k => exact rawNatLit_arg hr)
            (fun S w hok hn => by rw [(rawLit_unspec hok hn).1])
            (fun S w hok hn hP n hn' => hP n (by rw [← (rawLit_unspec hok hn).1]; exact hn')) hA
          rw [rawNatLitC?_spec] at h
          cases hr : rawNatLit? w with
          | none =>
            simp only [hr] at h
            obtain ⟨rfl, rfl⟩ := run_pure.mp h
            have key := key (fun n hn => by rw [hr] at hn; exact nomatch hn)
            rw [hr] at key; exact key
          | some k =>
            simp only [hr] at h
            rw [maxNatSizeM] at h
            replace h := run_get_pure.mp h
            split at h
            · obtain ⟨_, _, h, -⟩ := run_bind.mp h; exact absurd h run_throw
            · rename_i hnb
              obtain ⟨rfl, rfl⟩ := run_pure.mp h
              have key := key (fun n hn => by
                rw [hr] at hn; injection hn with hn; subst hn
                rw [← hA.step.ok.limit]; exact hnb)
              rw [hr] at key; exact key
        rename_i hns
        rw [mkFEnv_natLit] at hns
        rw [nameIsC_eq] at h
        split at h
        · rename_i hc
          obtain rfl := of_decide_eq_true hc
          obtain ⟨w, s₁, h₁, h⟩ := run_bind.mp h
          replace h := run_pure_bind.mp h
          have hA := harg hs hh hb h₁
          have key := natUnary (c := byteArraySizeName) (.inl (by decide)) hE
            (K := fun w => (rawByteLit? w).bind fun ba =>
              if byteLitStored env then some (.lit (.natVal ba.size)) else none)
            (P := fun _ => True)
            (fun d t w hw _ => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_right hns, ite_eq_left rfl, whnf_def, hw]
              cases hr : rawByteLit? w <;> simp only [Bind.bind, Except.bind, hr] <;> rfl)
            (fun w r h => by
              cases hr : rawByteLit? w with
              | none => rw [hr] at h; exact nomatch h
              | some k => exact rawByteLit_arg hr)
            (fun S w hok hn => by rw [(rawLit_unspec hok hn).2])
            (fun _ _ _ _ _ => trivial) hA trivial
          cases hr : rawByteLit? w with
          | none =>
            simp only [hr] at h
            obtain ⟨rfl, rfl⟩ := run_pure.mp h
            rw [hr] at key; exact key
          | some k =>
            simp only [hr, mkFEnv_byteLit] at h
            obtain ⟨rfl, rfl⟩ := run_pure.mp h
            rw [hr] at key; exact key
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := run_pure.mp h
          refine .none hs fun _ => ?_
          show reduceNat (.verified lim) _ env d (.app (.const c []) (unspec s.loops.specs b)) = _
          unfold reduceNat
          rw [ite_eq_right hns, ite_eq_right (fun h => hc (by simp [h]))]; rfl
    | app f₂ a =>
      cases f₂ with
      | const c us =>
        cases us with
        | cons _ _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h
        | nil =>
          have hab : LTm s.loops.specs d a ∧ LTm s.loops.specs d b := by
            have hok : SpecOK s.loops.specs (.app (.const c []) a) 0 := ⟨trivial, he.ok.1.2⟩
            have := he.ws
            rw [unspec_app hok, unspec_app (by trivial)] at this
            simp only [WScoped] at this
            exact ⟨⟨he.ok.1.2, this.1.2⟩, ⟨he.ok.2, this.2⟩⟩
          simp only at h
          cases hop : NatBinOp.ofName? c with
          | some op =>
            obtain ⟨hc, hres⟩ := NatBinOp.ofName?_some hop
            have hmem : c ∈ litOpNames := by
              rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                decide
            simp only [hop] at h
            obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
            have hA₁ := harg hs hh hab.1 h₁
            have hp₁ : ∀ d a b w₁, whnf (.verified lim) eager env d a = .ok w₁ →
                (rawNatLit? w₁).isSome = false →
                reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d
                  (.app (.app (.const c []) a) b) = .ok none := fun d a b w₁ hw₁ hs₁ => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_left hc, whnf_def, hw₁]
              cases hr : rawNatLit? w₁ with
              | none => simp only [Bind.bind, Except.bind, hr]; rfl
              | some _ => rw [hr] at hs₁; exact nomatch hs₁
            have hp : ∀ d a b w₁ w₂, whnf (.verified lim) eager env d a = .ok w₁ →
                (rawNatLit? w₁).isSome = true → whnf (.verified lim) eager env d b = .ok w₂ →
                (∀ n₁ n₂, rawNatLit? w₁ = some n₁ → rawNatLit? w₂ = some n₂ →
                  natOpRefusal (CoreConfig.verified lim).maxNatSize op n₁ n₂ = none ∧
                  natResultRefused (CoreConfig.verified lim).maxNatSize op (op.result n₁ n₂) = false) →
                reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d
                  (.app (.app (.const c []) a) b) =
                  .ok ((rawNatLit? w₁).bind fun n₁ => (rawNatLit? w₂).map fun n₂ => op.result n₁ n₂) :=
                fun d a b w₁ w₂ hw₁ hs₁ hw₂ hP => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_left hc, whnf_def, hw₁]
              cases hr₁ : rawNatLit? w₁ with
              | none => rw [hr₁] at hs₁; exact nomatch hs₁
              | some n₁ =>
                simp only [Bind.bind, Except.bind, hr₁]
                rw [whnf_def, hw₂]
                cases hr₂ : rawNatLit? w₂ with
                | none => simp only [hr₂]; rfl
                | some n₂ =>
                  simp only [hr₂]
                  obtain ⟨h₁, h₂⟩ := hP n₁ n₂ hr₁ hr₂
                  have h₁' := (NatBinOp.refusal_eq hop _ n₁ n₂).trans h₁
                  have h₂' : natNameResultRefused (CoreConfig.verified lim).maxNatSize c (op.result n₁ n₂) =
                      false := (NatBinOp.resultRefused_eq hop _ _).trans h₂
                  rw [h₁', hres]
                  simp only
                  rw [ite_eq_right (by simp [h₂'])]; rfl
            replace h := run_pure_bind.mp h
            rw [rawNatLitC?_spec] at h
            cases hr₁ : rawNatLit? w₁ with
            | none =>
              simp only [hr₁] at h
              obtain ⟨rfl, rfl⟩ := run_pure.mp h
              exact natBinary_none (K₁ := fun w => (rawNatLit? w).isSome) hp₁
                (fun S w hok hn => by rw [(rawLit_unspec hok hn).1]) hA₁
                (by rw [hr₁]; rfl)
            | some n₁ =>
              simp only [hr₁] at h
              obtain ⟨w₂, s₂, h₂, h⟩ := run_bind.mp h
              have hA₂ := harg hA₁.step.ok (hA₁.step.hasSpecs hh) (hab.2.grow hA₁.step.le) h₂
              have key := fun hP => natBinary hmem hE (K₁ := fun w => (rawNatLit? w).isSome)
                (K := fun w₁ w₂ => (rawNatLit? w₁).bind fun n₁ => (rawNatLit? w₂).map fun n₂ => op.result n₁ n₂)
                (P := fun w₁ w₂ => ∀ n₁ n₂, rawNatLit? w₁ = some n₁ → rawNatLit? w₂ = some n₂ →
                  natOpRefusal (CoreConfig.verified lim).maxNatSize op n₁ n₂ = none ∧
                  natResultRefused (CoreConfig.verified lim).maxNatSize op (op.result n₁ n₂) = false)
                hp
                (fun w hw => by
                  cases hr : rawNatLit? w with
                  | none => rw [hr] at hw; exact nomatch hw
                  | some k => exact rawNatLit_arg hr)
                (fun w₁ w₂ r hw => by
                  cases hr : rawNatLit? w₂ with
                  | none => simp [hr] at hw
                  | some k => exact rawNatLit_arg hr)
                (fun S w₁ w hok hn => by rw [(rawLit_unspec hok hn).1])
                (fun S w₁ w hok hn hP n₁ n₂ h₁ h₂ => hP n₁ n₂ h₁ (by rw [← (rawLit_unspec hok hn).1]; exact h₂))
                hh hA₁ (by rw [hr₁]; rfl) hab.2.ok hA₂ hP
              replace h := run_pure_bind.mp h
              rw [rawNatLitC?_spec] at h
              cases hr₂ : rawNatLit? w₂ with
              | none =>
                simp only [hr₂] at h
                obtain ⟨rfl, rfl⟩ := run_pure.mp h
                have key := key (fun n₁ n₂ _ h => by rw [hr₂] at h; exact nomatch h)
                simp only [hr₁, Option.bind_some] at key
                rw [hr₂] at key; exact key
              | some n₂ =>
                simp only [hr₂] at h
                rw [maxNatSizeM] at h
                replace h := run_get_pure.mp h
                cases href : natOpRefusal s₂.maxNatSize op n₁ n₂ with
                | some err => simp only [href] at h; exact absurd h run_throw
                | none =>
                  simp only [href] at h
                  replace h := run_pure_bind.mp h
                  split at h
                  · obtain ⟨_, _, h, -⟩ := run_bind.mp h; exact absurd h run_throw
                  · rename_i hnr
                    obtain ⟨rfl, rfl⟩ := run_pure.mp h
                    have hlim : s₂.maxNatSize = (CoreConfig.verified lim).maxNatSize :=
                      hA₂.step.ok.limit
                    have key := key (fun m₁ m₂ h₁ h₂ => by
                      rw [hr₁] at h₁; rw [hr₂] at h₂
                      injection h₁ with h₁; injection h₂ with h₂; subst h₁; subst h₂
                      rw [← hlim]
                      exact ⟨href, by simpa using hnr⟩)
                    simp only [hr₁, hr₂, Option.bind_some, Option.map_some] at key
                    exact key
          | none =>
            have hc := NatBinOp.ofName?_none hop
            simp only [hop, nameIsC_eq] at h
            split at h
            · rename_i hc'
              obtain rfl := of_decide_eq_true hc'
              obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
              have hA₁ := harg hs hh hab.1 h₁
              have hp₁ : ∀ d a b w₁, whnf (.verified lim) eager env d a = .ok w₁ →
                  (rawByteLit? w₁).isSome = false →
                  reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d
                    (.app (.app (.const byteArrayGetAsNatName []) a) b) = .ok none :=
                  fun d a b w₁ hw₁ hs₁ => by
                conv => lhs; unfold reduceNat
                rw [ite_eq_right hc, ite_eq_left rfl, whnf_def, hw₁]
                cases hr : rawByteLit? w₁ with
                | none => simp only [Bind.bind, Except.bind, hr]; rfl
                | some _ => rw [hr] at hs₁; exact nomatch hs₁
              have hp : ∀ d a b w₁ w₂, whnf (.verified lim) eager env d a = .ok w₁ →
                  (rawByteLit? w₁).isSome = true → whnf (.verified lim) eager env d b = .ok w₂ →
                  True →
                  reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d
                    (.app (.app (.const byteArrayGetAsNatName []) a) b) =
                    .ok ((rawByteLit? w₁).bind fun ba => (rawNatLit? w₂).bind fun i =>
                      if byteLitStored env then some (.lit (.natVal (byteGetAsNat ba i))) else none) :=
                  fun d a b w₁ w₂ hw₁ hs₁ hw₂ _ => by
                conv => lhs; unfold reduceNat
                rw [ite_eq_right hc, ite_eq_left rfl, whnf_def, hw₁]
                cases hr₁ : rawByteLit? w₁ with
                | none => rw [hr₁] at hs₁; exact nomatch hs₁
                | some n₁ =>
                  simp only [Bind.bind, Except.bind, hr₁]
                  rw [whnf_def, hw₂]
                  simp only
                  cases rawNatLit? w₂ <;> rfl
              replace h := run_pure_bind.mp h
              cases hr₁ : rawByteLit? w₁ with
              | none =>
                simp only [hr₁] at h
                obtain ⟨rfl, rfl⟩ := run_pure.mp h
                exact natBinary_none (K₁ := fun w => (rawByteLit? w).isSome) hp₁
                  (fun S w hok hn => by rw [(rawLit_unspec hok hn).2]) hA₁
                  (by rw [hr₁]; rfl)
              | some n₁ =>
                simp only [hr₁] at h
                obtain ⟨w₂, s₂, h₂, h⟩ := run_bind.mp h
                have hA₂ := harg hA₁.step.ok (hA₁.step.hasSpecs hh) (hab.2.grow hA₁.step.le) h₂
                have key := natBinary (by decide) hE (K₁ := fun w => (rawByteLit? w).isSome)
                  (K := fun w₁ w₂ => (rawByteLit? w₁).bind fun ba => (rawNatLit? w₂).bind fun i =>
                    if byteLitStored env then some (.lit (.natVal (byteGetAsNat ba i))) else none)
                  (P := fun _ _ => True) hp
                  (fun w hw => by
                    cases hr : rawByteLit? w with
                    | none => rw [hr] at hw; exact nomatch hw
                    | some k => exact rawByteLit_arg hr)
                  (fun w₁ w₂ r hw => by
                    cases hr : rawNatLit? w₂ with
                    | none => simp [hr] at hw
                    | some k => exact rawNatLit_arg hr)
                  (fun S w₁ w hok hn => by rw [(rawLit_unspec hok hn).1])
                  (fun _ _ _ _ _ _ => trivial) hh hA₁ (by rw [hr₁]; rfl)
                  hab.2.ok hA₂ trivial
                simp only [hr₁, Option.bind_some] at key
                replace h := run_pure_bind.mp h
                rw [rawNatLitC?_spec] at h
                cases hr₂ : rawNatLit? w₂ with
                | none =>
                  simp only [hr₂] at h
                  obtain ⟨rfl, rfl⟩ := run_pure.mp h
                  rw [hr₂] at key; exact key
                | some n₂ =>
                  simp only [hr₂, mkFEnv_byteLit] at h
                  obtain ⟨rfl, rfl⟩ := run_pure.mp h
                  rw [hr₂] at key; exact key
            · rename_i hc'
              obtain ⟨rfl, rfl⟩ := run_pure.mp h
              refine .none hs fun _ => ?_
              show reduceNat (.verified lim) _ env d (.app (.app (.const c []) (unspec s.loops.specs a))
                (unspec s.loops.specs b)) = _
              unfold reduceNat
              rw [ite_eq_right hc, ite_eq_right (fun h => hc' (by simp [h]))]; rfl
      | _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h
    | _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h
  | _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h

end ConLeche.Cached
