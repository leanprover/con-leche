module

public import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.InferLemmas

public section

/-!
# The operations on literals inside `whnf`'s loop
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d f : Nat}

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
    whnf .verified eager env d w = .ok w ∧ goodAnswer env w = true := by
  rcases h with ⟨l, rfl⟩ | rfl
  · refine ⟨?_, rfl⟩
    rw [whnf_unfold]; unfold whnfBody whnfStep; rw [whnfCore_def, whnfCore_unfold]; rfl
  · obtain ⟨cv, nP, nF, T, hz⟩ := hE.zero
    exact ⟨whnf_ctor hE (isCtorApp_iff.mpr ⟨_, _, _, _, _, _, rfl, hz⟩) rfl,
      goodAnswer_ctor rfl hz (.inl rfl)⟩

/-- An argument that the loop answers with a literal is one at every instance. -/
theorem LitArg.inst (hE : LoopEnv env) {nv : Option Nat} {T w : Expr} (h : LitArg w)
    (hle : OpenLe .verified eager env nv (· = 0) T w) {d : Nat} {σ : List Expr}
    (hσ : Closing .verified eager env d nv σ) (hw : WScoped d T)
    (hb : T.looseBVarsBounded σ.length = true) :
    ConLeche.whnf .verified eager env d (T.instantiateLift σ) = .ok w := by
  have := hle.le d σ hσ hw hb [] (by simp [InstArgs]) rfl
  refine this w ?_ (h.whnf (eager := eager) (d := d) hE).2
  have hin : w.instantiateLift σ = w := by rcases h with ⟨l, rfl⟩ | rfl <;> rfl
  show ConLeche.whnf _ _ _ _ (w.instantiateLift σ) = _
  rw [hin]; exact (h.whnf hE).1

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

theorem hot_isHotM {s s' : CState} {b : Bool} (hh : Hot s) (h : isHotM .loops s = .ok (b, s')) :
    b = true ∧ s = s' := by
  obtain ⟨rfl, rfl⟩ := run_hasSpecs.mp h
  refine ⟨?_, rfl⟩
  simp only [Bool.not_eq_true', Array.isEmpty_eq_false_iff]; exact hh

/-- What `whnfArgI` answers in the loop. -/
structure ArgOK (eager : Bool) (env : Env) (d : Nat) (e w : Expr) (s s' : CState) : Prop where
  step : LStep .verified eager env s s'
  ok : SpecOK s'.loops.specs w 0
  le : OpenLe .verified eager env s.loops.natVar (· = 0) (unspec s.loops.specs e) (unspec s'.loops.specs w)
  exact_ : isOpen e = false → specNum? w.getAppFn = none ∧
    whnf .verified eager env d (unspec s.loops.specs e) = .ok (unspec s'.loops.specs w)

theorem whnfArg_run (henv : EnvWF env) (ih : SSimC .verified eager env f) (il : LSim eager env f)
    {e w : Expr} {s s' : CState} (hs : CSOK .verified eager env s) (hh : Hot s)
    (he : LTm s.loops.specs d e)
    (h : whnfArgI .verified (mkFEnv env) eager f .loops d e s = .ok (w, s')) :
    ArgOK eager env d e w s s' := by
  have hE := hs.loops.lits hh
  rw [whnfArgI.eq_def] at h
  obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
  rw [whnfAtI.eq_def] at h₁
  obtain ⟨b, s₀, h₀, h₁⟩ := run_bind.mp h₁
  obtain ⟨rfl, rfl⟩ := hot_isHotM hh h₀
  simp only [↓reduceIte] at h₁
  obtain ⟨hr, hfin⟩ := il.inn hs hh he h₁
  have hle := hr.memo.le
  rw [unspec_grow hr.step.le he.ok] at hle
  have hwl := hr.ltm he
  -- an answer for a closed argument that is `whnf`'s
  have fin : ∀ hop : isOpen e = false, whnf .verified eager env d (unspec s₁.loops.specs w₁) =
      .ok (unspec s₁.loops.specs w₁) → goodAnswer env (unspec s₁.loops.specs w₁) = true →
      whnf .verified eager env d (unspec s.loops.specs e) = .ok (unspec s₁.loops.specs w₁) :=
    fun hop hw hg => hle.exact (A := (· = 0)) rfl (he.closed hs.loops hop) he.ws hw hg
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨hr.step, hr.memo.val, hle, fun hop => ?_⟩
    simp only [hop, Bool.or_false] at hc
    obtain ⟨l, rfl⟩ : ∃ l, w₁ = .lit l := by
      cases w₁ with
      | lit l => exact ⟨l, rfl⟩
      | _ => exact absurd hc Bool.false_ne_true
    have hl : LitArg (.lit l) := .inl ⟨l, rfl⟩
    exact ⟨rfl, fin hop (hl.whnf hE).1 (hl.whnf (d := d) (eager := eager) hE).2⟩
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
  obtain ⟨b, s₂, h₂, h⟩ := run_bind.mp h
  have key : s₁ = s₂ ∧ b = isWhnfAnswer (mkFEnv env) w₁ := by
    unfold isAnswerM at h₂
    obtain ⟨b, s₃, h₃, h₂⟩ := run_bind.mp h₂
    obtain ⟨rfl, rfl⟩ := hot_isHotM (hr.step.hot hh) h₃
    obtain ⟨rfl, rfl⟩ := run_pure.mp h₂
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := key
  split at h
  · rename_i ha
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨hr.step, hr.memo.val, hle, fun hop => ?_⟩
    obtain ⟨hn, hg⟩ := isWhnfAnswer_good hr.memo.val ha
    exact ⟨hn, fin hop (whnf_answer hE hr.memo.val ha (hfin (isOpen_false.mp hop)) hwl.ws) hg⟩
  · obtain ⟨out, s₂, h₂, h⟩ := run_bind.mp h
    have he₁ := he.grow hr.step.le
    obtain ⟨rfl, hs₂, hout⟩ := unspecM_run hr.step.ok he₁.ok h₂
    obtain ⟨hst₃, -, hi, hw⟩ := outsideM_run (Q := fun w =>
        whnf .verified eager env d (unspec s₁.loops.specs e) = .ok w ∧ WScoped d w) hs₂
      (fun s₁ v s₂ hs hr => run_spec (ih.whnf_spec hs he₁.ws) hr) h
    rw [unspec_grow hr.step.le he.ok] at hi
    have hst := hr.step.trans ((LStep.of_out hs₂ hout).trans hst₃)
    refine ⟨hst, SpecOK_WScoped hw 0, ?_, fun _ => ⟨specNum?_WScoped hw.getAppFn, ?_⟩⟩
    · rw [unspec_WScoped hw]
      exact .of_whnf_at henv (he.closed hs.loops hc.2) he.ws hi
    · rw [unspec_WScoped hw]; exact hi

/-! ## The operations -/

theorem run_throw {α : Type} {e : CheckError} {s s' : CState} {a : α} :
    ¬ ((throw e : CheckCM α) s = .ok (a, s')) := fun h => nomatch h

/-- What `reduceNatI` answers in the loop. -/
structure NatOK (eager : Bool) (env : Env) (d : Nat) (e : Expr) (o : Option Expr) (s s' : CState) :
    Prop where
  step : LStep .verified eager env s s'
  value : ∀ r, o = some r → LitOpValue r ∧
    OpenLe .verified eager env s.loops.natVar AnyArgs (unspec s.loops.specs e) r
  exact_ : isOpen e = false →
    reduceNat (pureFns .verified eager env) env d (unspec s.loops.specs e) = .ok o

theorem NatOK.none {e : Expr} {s : CState} (hs : CSOK .verified eager env s)
    (h : reduceNat (pureFns .verified eager env) env d (unspec s.loops.specs e) = .ok none) :
    NatOK eager env d e none s s := ⟨.refl hs, fun _ h => (nomatch h), fun _ => h⟩

/-- An operation of one argument. -/
theorem natUnary {c : Name} (hc : c ∈ litOpNames ∨ c = natSuccName) (hE : LoopEnv env)
    {K : Expr → Option Expr}
    (hp : ∀ d t, reduceNat (pureFns .verified eager env) env d (.app (.const c []) t) =
      whnf .verified eager env d t >>= fun w => .ok (K w))
    (hK : ∀ w r, K w = some r → LitArg w)
    (hu : ∀ (S : Array SpecRec) w, SpecOK S w 0 → specNum? w.getAppFn = none → K (unspec S w) = K w)
    {t w : Expr} {s s' : CState} (h : ArgOK eager env d t w s s') :
    NatOK eager env d (.app (.const c []) t) (K w) s s' := by
  refine ⟨h.step, fun r hr => ?_, fun ho => ?_⟩
  · have hl := hK w r hr
    refine ⟨?_, ?_⟩
    · refine reduceNat_value (r := pureFns .verified eager env) (env := env) (d := d)
        (e := .app (.const c []) w) ?_
      rw [hp, (hl.whnf hE).1]
      show Except.ok (K w) = _; rw [hr]
    · refine .litOp hE (c := c) (us := []) rfl hc ?_ fun d' σ hσ hw hb => ?_
      · refine reduceNat_value (r := pureFns .verified eager env) (env := env) (d := d)
          (e := .app (.const c []) w) ?_
        rw [hp, (hl.whnf hE).1]
        show Except.ok (K w) = _; rw [hr]
      · have hle := h.le
        rw [hl.unspec] at hle
        show reduceNat _ env d' (.app (.const c []) ((unspec s.loops.specs t).instantiateLift σ)) = _
        have hw' : WScoped d' (.app (.const c []) (unspec s.loops.specs t)) := hw
        have hb' : (Expr.app (.const c []) (unspec s.loops.specs t)).looseBVarsBounded σ.length = true := hb
        simp only [WScoped] at hw'
        simp only [looseBVarsBounded, Bool.true_and] at hb'
        rw [hp, hl.inst hE hle hσ hw'.2 hb']
        show Except.ok (K w) = _; rw [hr]
  · have ho' : isOpen t = false := by
      rw [isOpen_false] at ho ⊢
      simpa [looseBVarsBounded] using ho
    obtain ⟨hn, hx⟩ := h.exact_ ho'
    show reduceNat _ env d (.app (.const c []) (unspec s.loops.specs t)) = _
    rw [hp, hx]
    show Except.ok (K _) = _
    rw [hu _ w h.ok hn]

/-- An operation of two arguments: the first one is no literal. -/
theorem natBinary_none {c : Name}
    {K₁ : Expr → Bool} {K : Expr → Expr → Option Expr}
    (hp : ∀ d a b, reduceNat (pureFns .verified eager env) env d (.app (.app (.const c []) a) b) =
      whnf .verified eager env d a >>= fun w₁ =>
        if K₁ w₁ then whnf .verified eager env d b >>= fun w₂ => .ok (K w₁ w₂) else .ok none)
    (hu₁ : ∀ (S : Array SpecRec) w, SpecOK S w 0 → specNum? w.getAppFn = none → K₁ (unspec S w) = K₁ w)
    {a b w₁ : Expr} {s s₁ : CState} (h₁ : ArgOK eager env d a w₁ s s₁) (hw₁ : K₁ w₁ = false) :
    NatOK eager env d (.app (.app (.const c []) a) b) none s s₁ := by
  refine ⟨h₁.step, fun _ h => (nomatch h), fun ho => ?_⟩
  have ho' : isOpen a = false := by
    rw [isOpen_false] at ho ⊢
    simp only [looseBVarsBounded, Bool.and_eq_true] at ho; exact ho.1.2
  obtain ⟨hn, hx⟩ := h₁.exact_ ho'
  show reduceNat _ env d (.app (.app (.const c []) (unspec s.loops.specs a)) (unspec s.loops.specs b)) = _
  rw [hp, hx]
  show (if K₁ _ = true then _ else _) = _
  rw [hu₁ _ w₁ h₁.ok hn, hw₁]; rfl

/-- An operation of two arguments. -/
theorem natBinary {c : Name} (hc : c ∈ litOpNames) (hE : LoopEnv env)
    {K₁ : Expr → Bool} {K : Expr → Expr → Option Expr}
    (hp : ∀ d a b, reduceNat (pureFns .verified eager env) env d (.app (.app (.const c []) a) b) =
      whnf .verified eager env d a >>= fun w₁ =>
        if K₁ w₁ then whnf .verified eager env d b >>= fun w₂ => .ok (K w₁ w₂) else .ok none)
    (hK₁ : ∀ w, K₁ w = true → LitArg w) (hK : ∀ w₁ w₂ r, K w₁ w₂ = some r → LitArg w₂)
    (hu : ∀ (S : Array SpecRec) w₁ w, SpecOK S w 0 → specNum? w.getAppFn = none →
      K w₁ (unspec S w) = K w₁ w)
    {a b w₁ w₂ : Expr} {s s₁ s' : CState} (hh : Hot s) (h₁ : ArgOK eager env d a w₁ s s₁) (hw₁ : K₁ w₁ = true)
    (hb : SpecOK s.loops.specs b 0) (h₂ : ArgOK eager env d b w₂ s₁ s') :
    NatOK eager env d (.app (.app (.const c []) a) b) (K w₁ w₂) s s' := by
  have hl₁ := hK₁ w₁ hw₁
  have hub : unspec s₁.loops.specs b = unspec s.loops.specs b := unspec_grow h₁.step.le hb
  refine ⟨h₁.step.trans h₂.step, fun r hr => ?_, fun ho => ?_⟩
  · have hl₂ := hK w₁ w₂ r hr
    have hv : LitOpValue r := by
      refine reduceNat_value (r := pureFns .verified eager env) (env := env) (d := d)
        (e := .app (.app (.const c []) w₁) w₂) ?_
      rw [hp, (hl₁.whnf hE).1]
      show (if K₁ w₁ = true then _ else _) = _
      rw [hw₁, ite_eq_left rfl, (hl₂.whnf hE).1]
      show Except.ok (K w₁ w₂) = _; rw [hr]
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
    show reduceNat _ env d' (.app (.app (.const c []) ((unspec s.loops.specs a).instantiateLift σ))
      ((unspec s.loops.specs b).instantiateLift σ)) = _
    rw [hp, hl₁.inst hE hle₁ hσ hw'.1.2 hb'.1]
    show (if K₁ w₁ = true then _ else _) = _
    rw [hw₁, ite_eq_left rfl, hl₂.inst hE hle₂ hσ hw'.2 hb'.2]
    show Except.ok (K w₁ w₂) = _; rw [hr]
  · rw [isOpen_false] at ho
    simp only [looseBVarsBounded, Bool.and_eq_true] at ho
    obtain ⟨hn₁, hx₁⟩ := h₁.exact_ (isOpen_false.mpr ho.1.2)
    obtain ⟨hn₂, hx₂⟩ := h₂.exact_ (isOpen_false.mpr ho.2)
    show reduceNat _ env d (.app (.app (.const c []) (unspec s.loops.specs a)) (unspec s.loops.specs b)) = _
    rw [hp, hx₁, hl₁.unspec]
    show (if K₁ w₁ = true then _ else _) = _
    rw [hw₁, ite_eq_left rfl, ← hub, hx₂]
    show Except.ok (K w₁ _) = _
    rw [hu _ w₁ w₂ h₂.ok hn₂]

theorem run_get_pure {α β : Type} {g : CState → α} {k : α → CheckCM β} {s s' : CState} {b : β} :
    ((do let s ← get; pure (g s)) >>= k) s = .ok (b, s') ↔ k (g s) s = .ok (b, s') := Iff.rfl

/-- The constant at the head of a specialised recursor's application, unfolded. -/
theorem spec_head {l : LoopState} (hl : LoopOK .verified eager env l) {e : Expr} (h : SpecOK l.specs e 0)
    {i : Nat} (hn : specNum? e.getAppFn = some i) {sr : SpecRec} (hi : l.specs[i]? = some sr) {c : Name}
    {us : List Level} (hf : (unspec l.specs e).getAppFn = .const c us) : c = sr.recN := by
  have hw := hl.specs i sr hi
  have hp : ∀ (ps : List (Name × Nat)) (x : Expr) (c : Name) (us : List Level),
      (projChain ps x).getAppFn = .const c us → projChain ps x = x := fun ps => by
    induction ps with
    | nil => exact fun _ _ _ _ => rfl
    | cons p ps ih =>
      intro x c us h
      have h' := ih (.proj p.1 p.2 x) c us h
      rw [show projChain (p :: ps) x = projChain ps (.proj p.1 p.2 x) from rfl, h'] at h
      exact nomatch h
  rw [unspec_spec_spine hn hi, sr.term_eq, getAppFn_mkAppN] at hf
  rw [hp _ _ _ _ hf, getAppFn_mkAppN, hw.out, instantiateLift_mkAppN, getAppFn_mkAppN] at hf
  injection hf with hf _; exact hf.symm

/-- An application that is no operation. -/
theorem natOther (hE : LoopEnv env) {l : LoopState} (hl : LoopOK .verified eager env l) {e : Expr} (h : SpecOK l.specs e 0)
    (hx : ∀ c t, e ≠ .app (.const c []) t) (hy : ∀ c a b, e ≠ .app (.app (.const c []) a) b) :
    reduceNat (pureFns .verified eager env) env d (unspec l.specs e) = .ok none := by
  cases hn : specNum? e.getAppFn with
  | some i =>
    obtain ⟨sr, hi, -, -⟩ := h.spine hn
    have hw := hl.specs i sr hi
    obtain ⟨cv, hc, -, -⟩ := hw.stored
    refine reduceNat_none_of_head fun c us hf => ?_
    obtain rfl := spec_head hl h hn hi hf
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
theorem reduceNatLoop_run (henv : EnvWF env) (ih : SSimC .verified eager env f) (il : LSim eager env f)
    {e : Expr} {o : Option Expr} {s s' : CState} (hs : CSOK .verified eager env s) (hh : Hot s)
    (he : LTm s.loops.specs d e)
    (h : reduceNatI .verified (mkFEnv env) eager f .loops d e s = .ok (o, s')) :
    NatOK eager env d e o s s' := by
  have hE := hs.loops.lits hh
  have harg : ∀ {t w : Expr} {s s' : CState}, CSOK .verified eager env s → Hot s →
      LTm s.loops.specs d t → whnfArgI .verified (mkFEnv env) eager f .loops d t s = .ok (w, s') →
      ArgOK eager env d t w s s' := fun hs hh he h => whnfArg_run henv ih il hs hh he h
  have other : (∀ c t, e ≠ .app (.const c []) t) → (∀ c a b, e ≠ .app (.app (.const c []) a) b) →
      (pure none : CheckCM (Option Expr)) s = .ok (o, s') → NatOK eager env d e o s s' :=
    fun hx hy h => by
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact .none hs (natOther hE hs.loops he.ok hx hy)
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
            (fun d t => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_left ⟨rfl, hnl⟩, whnf_def]
              congr 1; funext w
              cases rawNatLit? w <;> rfl)
            (fun w r h => by
              cases hr : rawNatLit? w with
              | none => rw [hr] at h; exact nomatch h
              | some k => exact rawNatLit_arg hr)
            (fun S w hok hn => by rw [(rawLit_unspec hok hn).1]) hA
          rw [rawNatLitC?_spec] at h
          cases hr : rawNatLit? w with
          | none =>
            simp only [hr] at h
            obtain ⟨rfl, rfl⟩ := run_pure.mp h
            rw [hr] at key; exact key
          | some k =>
            simp only [hr] at h
            rw [maxNatSizeM] at h
            replace h := run_get_pure.mp h
            split at h
            · obtain ⟨_, _, h, -⟩ := run_bind.mp h; exact absurd h run_throw
            · obtain ⟨rfl, rfl⟩ := run_pure.mp h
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
            (fun d t => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_right hns, ite_eq_left rfl, whnf_def]
              congr 1; funext w
              cases rawByteLit? w <;> rfl)
            (fun w r h => by
              cases hr : rawByteLit? w with
              | none => rw [hr] at h; exact nomatch h
              | some k => exact rawByteLit_arg hr)
            (fun S w hok hn => by rw [(rawLit_unspec hok hn).2]) hA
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
          refine .none hs ?_
          show reduceNat _ env d (.app (.const c []) (unspec s.loops.specs b)) = _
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
            have hp : ∀ d a b, reduceNat (pureFns .verified eager env) env d
                (.app (.app (.const c []) a) b) = whnf .verified eager env d a >>= fun w₁ =>
                  if (rawNatLit? w₁).isSome then whnf .verified eager env d b >>= fun w₂ =>
                    .ok ((rawNatLit? w₁).bind fun n₁ => (rawNatLit? w₂).map fun n₂ => op.result n₁ n₂)
                  else .ok none := fun d a b => by
              conv => lhs; unfold reduceNat
              rw [ite_eq_left hc, whnf_def, whnf_def]
              congr 1; funext w₁
              cases rawNatLit? w₁ with
              | none => rfl
              | some n₁ =>
                show (whnf _ _ _ _ _ >>= _) = (whnf _ _ _ _ _ >>= _)
                congr 1; funext w₂
                cases rawNatLit? w₂ with
                | none => rfl
                | some n₂ => show Except.ok (natOpResult c n₁ n₂) = _; rw [hres]; rfl
            replace h := run_pure_bind.mp h
            rw [rawNatLitC?_spec] at h
            cases hr₁ : rawNatLit? w₁ with
            | none =>
              simp only [hr₁] at h
              obtain ⟨rfl, rfl⟩ := run_pure.mp h
              exact natBinary_none hp (fun S w hok hn => by rw [(rawLit_unspec hok hn).1]) hA₁
                (by rw [hr₁]; rfl)
            | some n₁ =>
              simp only [hr₁] at h
              obtain ⟨w₂, s₂, h₂, h⟩ := run_bind.mp h
              have hA₂ := harg hA₁.step.ok (hA₁.step.hot hh) (hab.2.grow hA₁.step.le) h₂
              have key := natBinary hmem hE hp
                (fun w hw => by
                  cases hr : rawNatLit? w with
                  | none => rw [hr] at hw; exact nomatch hw
                  | some k => exact rawNatLit_arg hr)
                (fun w₁ w₂ r hw => by
                  cases hr : rawNatLit? w₂ with
                  | none => simp [hr] at hw
                  | some k => exact rawNatLit_arg hr)
                (fun S w₁ w hok hn => by rw [(rawLit_unspec hok hn).1]) hh hA₁ (by rw [hr₁]; rfl)
                hab.2.ok hA₂
              simp only [hr₁, Option.bind_some] at key
              replace h := run_pure_bind.mp h
              rw [rawNatLitC?_spec] at h
              cases hr₂ : rawNatLit? w₂ with
              | none =>
                simp only [hr₂] at h
                obtain ⟨rfl, rfl⟩ := run_pure.mp h
                rw [hr₂] at key; exact key
              | some n₂ =>
                simp only [hr₂] at h key
                rw [maxNatSizeM] at h
                replace h := run_get_pure.mp h
                cases href : natOpRefusal s₂.maxNatSize op n₁ n₂ with
                | some err => simp only [href] at h; exact absurd h run_throw
                | none =>
                  simp only [href] at h
                  replace h := run_pure_bind.mp h
                  split at h
                  · obtain ⟨_, _, h, -⟩ := run_bind.mp h; exact absurd h run_throw
                  · obtain ⟨rfl, rfl⟩ := run_pure.mp h
                    exact key
          | none =>
            have hc := NatBinOp.ofName?_none hop
            simp only [hop, nameIsC_eq] at h
            split at h
            · rename_i hc'
              obtain rfl := of_decide_eq_true hc'
              obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
              have hA₁ := harg hs hh hab.1 h₁
              have hp : ∀ d a b, reduceNat (pureFns .verified eager env) env d
                  (.app (.app (.const byteArrayGetAsNatName []) a) b) =
                  whnf .verified eager env d a >>= fun w₁ =>
                    if (rawByteLit? w₁).isSome then whnf .verified eager env d b >>= fun w₂ =>
                      .ok ((rawByteLit? w₁).bind fun ba => (rawNatLit? w₂).bind fun i =>
                        if byteLitStored env then some (.lit (.natVal (byteGetAsNat ba i))) else none)
                    else .ok none := fun d a b => by
                conv => lhs; unfold reduceNat
                rw [ite_eq_right hc, ite_eq_left rfl, whnf_def, whnf_def]
                congr 1; funext w₁
                cases rawByteLit? w₁ with
                | none => rfl
                | some n₁ =>
                  show (whnf _ _ _ _ _ >>= _) = (whnf _ _ _ _ _ >>= _)
                  congr 1; funext w₂
                  cases rawNatLit? w₂ <;> rfl
              replace h := run_pure_bind.mp h
              cases hr₁ : rawByteLit? w₁ with
              | none =>
                simp only [hr₁] at h
                obtain ⟨rfl, rfl⟩ := run_pure.mp h
                exact natBinary_none hp (fun S w hok hn => by rw [(rawLit_unspec hok hn).2]) hA₁
                  (by rw [hr₁]; rfl)
              | some n₁ =>
                simp only [hr₁] at h
                obtain ⟨w₂, s₂, h₂, h⟩ := run_bind.mp h
                have hA₂ := harg hA₁.step.ok (hA₁.step.hot hh) (hab.2.grow hA₁.step.le) h₂
                have key := natBinary (by decide) hE hp
                  (fun w hw => by
                    cases hr : rawByteLit? w with
                    | none => rw [hr] at hw; exact nomatch hw
                    | some k => exact rawByteLit_arg hr)
                  (fun w₁ w₂ r hw => by
                    cases hr : rawNatLit? w₂ with
                    | none => simp [hr] at hw
                    | some k => exact rawNatLit_arg hr)
                  (fun S w₁ w hok hn => by rw [(rawLit_unspec hok hn).1]) hh hA₁ (by rw [hr₁]; rfl)
                  hab.2.ok hA₂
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
              refine .none hs ?_
              show reduceNat _ env d (.app (.app (.const c []) (unspec s.loops.specs a))
                (unspec s.loops.specs b)) = _
              unfold reduceNat
              rw [ite_eq_right hc, ite_eq_right (fun h => hc' (by simp [h]))]; rfl
      | _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h
    | _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h
  | _ => exact other (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h

end ConLeche.Cached
