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
open scoped Lean.Order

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

/-! ## Terms with a constant at the head -/

theorem unspec_const {e : Expr} (h : SpecOK S e 0) {c : Name} {us : List Level}
    (hf : e.getAppFn = .const c us) : (unspec S e).getAppFn = .const c us ∧
      (unspec S e).getAppArgs = e.getAppArgs.map (unspec S) := by
  rw [unspec_spine h (by rw [hf]; rfl), hf]
  exact ⟨by rw [getAppFn_mkAppN]; rfl, by rw [getAppArgs_mkAppN]; simp [unspec, unspecL, mkAppN, getAppArgs]⟩

theorem isNatSuccApp_iff {e : Expr} : e.isNatSuccApp = true ↔
    ∃ t, e = .app (.const natSuccName []) t := by
  constructor
  · intro h
    unfold isNatSuccApp at h
    split at h
    · rename_i c a
      exact ⟨a, by rw [eq_of_beq h]⟩
    · exact nomatch h
  · rintro ⟨t, rfl⟩; simp [isNatSuccApp]

theorem isNatSuccApp_iff_spine {e : Expr} : e.isNatSuccApp = true ↔
    e.getAppFn = .const natSuccName [] ∧ e.getAppArgs.length = 1 := by
  rw [isNatSuccApp_iff]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp h₂
    exact ⟨t, by rw [← mkAppN_getApp e, h₁, ht]; rfl⟩

theorem isNatSuccApp_unspec {e : Expr} (h : SpecOK S e 0) {c : Name} {us : List Level}
    (hf : e.getAppFn = .const c us) : (unspec S e).isNatSuccApp = e.isNatSuccApp := by
  have hu := unspec_const h hf
  rw [Bool.eq_iff_iff, isNatSuccApp_iff_spine, isNatSuccApp_iff_spine, hu.1, hu.2, hf, List.length_map]

theorem isCtorApp_iff {e : Expr} : isCtorApp env e = true ↔ ∃ c us cv nP nF T,
    e.getAppFn = .const c us ∧ env.find? c = some (.ctorInfo cv nP nF T) := by
  unfold isCtorApp
  constructor
  · intro h
    split at h
    · rename_i c us hf
      split at h
      · rename_i hc; exact ⟨_, _, _, _, _, _, hf, hc⟩
      · exact nomatch h
    · exact nomatch h
  · rintro ⟨c, us, cv, nP, nF, T, h₁, h₂⟩; simp [h₁, h₂]

/-- A classified major premise and what it stands for. -/
theorem MajorView.OK.unspec {e : Expr} {cj : Name} {usj : List Level} {cvj : ConstantVal}
    {nP nF : Nat} {T : Name} (hv : (MajorView.ctor e cj usj cvj nP nF T).OK env)
    (h : SpecOK S e 0) : isCtorApp env (unspec S e) = true ∧
      (Cached.unspec S e).isNatSuccApp = e.isNatSuccApp :=
  ⟨isCtorApp_iff.mpr ⟨_, _, _, _, _, _, (unspec_const h hv.1).1, hv.2⟩, isNatSuccApp_unspec h hv.1⟩

theorem ctorViewC_isCtor {e : Expr} (h : (ctorViewC (mkFEnv env) e).isCtor = true) :
    ∃ cj usj cvj nP nF T, ctorViewC (mkFEnv env) e = .ctor e cj usj cvj nP nF T ∧
      (MajorView.ctor e cj usj cvj nP nF T).OK env := by
  have hOK := ctorViewC_OK (env := env) e
  have hx := ctorViewC_expr (mkFEnv env) e
  cases hv : ctorViewC (mkFEnv env) e with
  | stuck e' => rw [hv] at h; exact nomatch h
  | ctor e' cj usj cvj nP nF T =>
    rw [hv] at hx hOK
    obtain rfl : e' = e := hx
    exact ⟨_, _, _, _, _, _, rfl, hOK⟩

/-! ## The successor's field -/

/-- A literal is a field of `Nat.succ`'s rule. -/
theorem _root_.ConLeche.SuccField.lit (hE : LoopEnv env) (l : Literal) :
    SuccField mode eager env d (.lit l) := by
  have hlit : whnf mode eager env d (.lit l) = .ok (.lit l) := by
    rw [whnf_unfold]; unfold whnfBody whnfStep; rw [whnfCore_def, whnfCore_unfold]; rfl
  have hns : ∀ cv mI rP isK rules, env.find? natSuccName ≠ some (.recInfo cv mI rP isK rules) := by
    intro cv mI rP isK rules h
    obtain ⟨_, _, _, _, h'⟩ := hE.succ _ h; exact nomatch h'
  have hud : unfoldDefinition env (.app (.const natSuccName []) (.lit l)) = none := by
    show (match env.find? natSuccName with
      | some (.defnInfo cv value _) => _
      | _ => none) = none
    cases h : env.find? natSuccName with
    | none => rfl
    | some ci => obtain ⟨_, _, _, _, rfl⟩ := hE.succ _ h; rfl
  have hcore : whnfCore mode eager env d (.app (.const natSuccName []) (.lit l)) =
      .ok (.app (.const natSuccName []) (.lit l)) := whnfCore_const rfl hns
  unfold SuccField
  rw [whnf_eq_bind, hcore]
  show ∃ x, (reduceNat (pureFns mode eager env) env d (.app (.const natSuccName []) (.lit l)) >>= _) = _ ∧ _
  by_cases hst : natLitStored env = true
  · have other : (∀ n, l ≠ .natVal n) → ∃ x, (reduceNat (pureFns mode eager env) env d
          (.app (.const natSuccName []) (.lit l)) >>= fun
        | some e₂ => if e₂.isLit then pure e₂ else whnf mode eager env d e₂
        | none =>
          match unfoldDefinition env (.app (.const natSuccName []) (.lit l)) with
          | some e₂ => whnf mode eager env d e₂
          | none => pure (.app (.const natSuccName []) (.lit l))) = .ok x ∧
          litToCtorIfNat env x = .app (.const natSuccName []) (.lit l) := fun hl => by
      have : reduceNat (pureFns mode eager env) env d (.app (.const natSuccName []) (.lit l)) =
          .ok none := by
        unfold reduceNat
        rw [ite_eq_left ⟨rfl, hst⟩, whnf_def, hlit]
        cases l with
        | natVal n => exact absurd rfl (hl n)
        | _ => rfl
      rw [this, hud]
      exact ⟨_, rfl, rfl⟩
    cases l with
    | natVal n =>
      have : reduceNat (pureFns mode eager env) env d (.app (.const natSuccName []) (.lit (.natVal n))) =
          .ok (some (.lit (.natVal (n + 1)))) := by
        unfold reduceNat
        rw [ite_eq_left ⟨rfl, hst⟩, whnf_def, hlit]; rfl
      rw [this]
      exact ⟨_, rfl, by simp [litToCtorIfNat, hst, natLitToConstructor]⟩
    | _ => exact other (fun n h => nomatch h)
  · have : reduceNat (pureFns mode eager env) env d (.app (.const natSuccName []) (.lit l)) =
        .ok none := by
      unfold reduceNat
      rw [ite_eq_right (fun h => hst h.2), ite_eq_right (by decide)]; rfl
    rw [this]
    refine ⟨.app (.const natSuccName []) (.lit l), ?_, rfl⟩
    show (match unfoldDefinition env _ with | some e₂ => _ | none => _) = _
    rw [hud]; rfl

/-- The field of an answer of `whnf`. -/
theorem _root_.ConLeche.SuccField.of_whnf {t f : Expr}
    (h : whnf mode eager env d t = .ok (.app (.const natSuccName []) f)) :
    SuccField mode eager env d f := ⟨_, whnf_idem h, rfl⟩

theorem _root_.ConLeche.SuccField.depth (henv : EnvWF env) {d' : Nat} {f : Expr}
    (h : SuccField mode eager env d f) (hw : WScoped d f) (hw' : WScoped d' f) :
    SuccField mode eager env d' f := by
  obtain ⟨x, h₁, h₂⟩ := h
  refine ⟨x, ?_, h₂⟩
  rw [whnf_depth_inv henv (d₂ := d) (WScoped.to_wscopedB (by simpa [WScoped] using hw'))
    (WScoped.to_wscopedB (by simpa [WScoped] using hw))]
  exact h₁

/-! ## The major premise, on the pure side -/

/-- What the preparation `m` of a major premise `M` in the loop claims, both unfolded. -/
structure PrepLe (eager : Bool) (env : Env) (nv : Option Nat) (n : Name) (isK : Bool)
    (rules : List RecRule) (M m : Expr) : Prop where
  ws : ∀ d, WScoped d M → WScoped d m
  bd : ∀ k, M.looseBVarsBounded k = true → m.looseBVarsBounded k = true
  prep : ∀ d σ, Closing .verified eager env d nv σ → WScoped d M →
    M.looseBVarsBounded σ.length = true →
    prepareMajor .verified (pureFns .verified eager env) env d n isK rules (M.instantiateLift σ) =
      .ok (m.instantiateLift σ)
  /-- the field of `Nat.succ` is one the rule can take for a field -/
  succ : isK = false → majorFirst env rules = true → ∀ t, m = .app (.const natSuccName []) t →
    ∀ d σ, Closing .verified eager env d nv σ → WScoped d M → M.looseBVarsBounded σ.length = true →
      SuccField .verified eager env d (t.instantiateLift σ)

variable {nv : Option Nat} {n : Name} {isK : Bool} {rules : List RecRule}

theorem prepareMajor_looseBVars (henv : EnvWF env) {M m : Expr}
    (h : prepareMajor .verified (pureFns .verified eager env) env d n isK rules M = .ok m)
    (hb : M.looseBVarsBounded 0 = true) : m.looseBVarsBounded 0 = true :=
  prepareMajor_ind h (·.looseBVarsBounded 0 = true)
    (fun h hb => whnf_looseBVars henv h hb)
    (fun hb => litToCtorIfNat_looseBVars hb)
    (fun hs hb => by
      rcases majorToCtor_inv hs with rfl | ⟨-, h, -, -⟩
      · exact hb
      · exact h)
    hb

/-- A closed major premise: one depth is every depth. -/
theorem PrepLe.of_closed (henv : EnvWF env) {M m : Expr} (hM : M.looseBVarsBounded 0 = true)
    (hw : WScoped d M)
    (h : prepareMajor .verified (pureFns .verified eager env) env d n isK rules M = .ok m)
    (hs : isK = false → majorFirst env rules = true → ∀ t, m = .app (.const natSuccName []) t →
      SuccField .verified eager env d t) : PrepLe eager env nv n isK rules M m := by
  have hm := prepareMajor_looseBVars henv h hM
  have hd : ∀ d', WScoped d' M →
      prepareMajor .verified (pureFns .verified eager env) env d' n isK rules M = .ok m := fun d' hw' => by
    rw [prepareMajor_depth_inv henv hw'.to_wscopedB hw.to_wscopedB]; exact h
  have hws : ∀ d', WScoped d' M → WScoped d' m := fun d' hw' =>
    prepareMajor_WScoped (fun h hw => whnf_WScoped henv h hw) (hd d' hw') hw'
  refine ⟨hws, fun k _ => looseBVarsBounded_le hm (Nat.zero_le _), fun d' σ _ hw' _ => ?_,
    fun hk hf t ht d' σ _ hw' _ => ?_⟩
  · rw [instantiateLift_eq_self hM, instantiateLift_eq_self hm]; exact hd d' hw'
  · subst ht
    simp only [looseBVarsBounded, Bool.true_and] at hm
    rw [instantiateLift_eq_self hm]
    exact (hs hk hf t rfl).depth henv (by simpa [WScoped] using hws d hw)
      (by simpa [WScoped] using hws d' hw')

theorem headNormalisedFirst_eq : headNormalisedFirst (mkFEnv env) rules = majorFirst env rules := by
  unfold headNormalisedFirst majorFirst
  simp only [mkFEnv_find_fun, mkFEnv_findTable_fun]
  congr 1

/-! ## The major premise, in the loop -/

theorem run_spec {β : Type} {s₀ s' : CState} {c : CheckCM β} {Q : β → CState → Prop} {v : β}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊤⦄) (hr : c s₀ = .ok (v, s')) : Q v s' :=
  triple_iff_run.mp h v s' hr

theorem majorToCtor_stuck {M m : Expr}
    (h : majorToCtor .verified (pureFns .verified eager env) env d n isK rules M = .ok m)
    (hm : isCtorApp env m = false) : m = M := by
  rcases majorToCtor_inv h with rfl | ⟨-, -, -, rl, cvj, cnP, cnF, tm₀, tm, T, ust, cvT, caps, -, hc, -, -,
    -, -, hr⟩
  · rfl
  · exfalso
    have : isCtorApp env m = true := by
      rcases hr with ⟨-, -, -, rfl, -⟩ | ⟨tbl, ht, -, -, rfl⟩
      · exact isCtorApp_iff.mpr ⟨_, _, _, _, _, _, by rw [getAppFn_mkAppN]; rfl, hc⟩
      · exact isCtorApp_iff.mpr ⟨tbl.ctor, ust, cvj, cnP, cnF, T, by rw [getAppFn_mkAppN]; rfl, by
          rw [(etaRescueTable?_inv ht).2.2.1]; exact hc⟩
    rw [this] at hm; exact nomatch hm

/-- What a function of the loop claims of a classified major premise, prepared from `major`. -/
@[expose] def ViewOK (env : Env) (S : Array SpecRec) (P : Expr → Prop) : MajorView → Prop
  | v@(.ctor m ..) => v.OK env ∧ SpecOK S m 0 ∧ P (unspec S m)
  | .stuck _ => True

variable {f : Nat}

theorem rescueInLoop_run (ih : SSimC .verified eager env f) {major : Expr} {v : MajorView}
    {s s' : CState} (hs : CSOK .verified eager env s) (he : LTm s.loops.specs d major)
    (h : rescueInLoopI .verified (mkFEnv env) eager f d n isK rules major s = .ok (v, s')) :
    LStep .verified eager env s s' ∧ v.OK env ∧ LTm s'.loops.specs d v.expr ∧
      (v.isCtor = false → v.expr = major) ∧
      majorToCtor .verified (pureFns .verified eager env) env d n isK rules
        (unspec s.loops.specs major) = .ok (unspec s'.loops.specs v.expr) := by
  rw [rescueInLoopI.eq_def] at h
  obtain ⟨out, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨v₀, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain ⟨rfl, hs₁, ho⟩ := unspecM_run hs he.ok h₁
  obtain ⟨hst, -, hp, hOK, hw⟩ := outsideM_run (Q := fun v =>
      majorToCtor .verified (pureFns .verified eager env) env d n isK rules
        (unspec s.loops.specs major) = .ok v.expr ∧ v.OK env ∧ WScoped d v.expr) hs₁
    (fun s₁ v s₂ hs hr => run_spec (majorToCtorC_spec ih hs he.ws) hr) h₂
  have hst' := (LStep.of_out hs₁ ho).trans hst
  cases hv : v₀.isCtor with
  | true =>
    simp only [↓reduceIte]
    have := LTm.of_WScoped (S := s₂.loops.specs) hw
    exact ⟨hst', hOK, this, fun (h : v₀.isCtor = false) => (nomatch hv.symm.trans h),
      by rw [unspec_WScoped hw]; exact hp⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hc : isCtorApp env v₀.expr = false := by rw [← MajorView.isCtor_of_OK hOK]; exact hv
    have hM := majorToCtor_stuck hp hc
    refine ⟨hst', ?_, he.grow hst'.le, fun _ => rfl, ?_⟩
    · show isCtorApp env major = false
      rw [hM] at hc
      cases hm : isCtorApp env major with
      | false => rfl
      | true =>
        obtain ⟨c, us, cv, nP, nF, T, hf, hc'⟩ := isCtorApp_iff.mp hm
        rw [isCtorApp_iff.mpr ⟨c, us, cv, nP, nF, T, (unspec_const he.ok hf).1, hc'⟩] at hc
        exact nomatch hc
    · rw [hp, hM]; show _ = Except.ok (unspec _ major); rw [unspec_grow hst'.le he.ok]

theorem litToCtor_unspec {w : Expr} (h : SpecOK S w 0) (hn : specNum? w.getAppFn = none) :
    litToCtorIfNat env (unspec S w) = unspec S (litToCtorIfNat env w) ∧
      SpecOK S (litToCtorIfNat env w) 0 := by
  by_cases hl : ∃ k, w = .lit (.natVal k)
  · obtain ⟨k, rfl⟩ := hl
    have hw : WScoped 0 (litToCtorIfNat env (.lit (.natVal k))) :=
      litToCtorIfNat_WScoped (by simp [WScoped])
    rw [unspec_WScoped hw]
    exact ⟨rfl, SpecOK_WScoped hw 0⟩
  · have hid : ∀ x : Expr, (∀ k, x ≠ .lit (.natVal k)) → litToCtorIfNat env x = x := by
      intro x hx
      unfold litToCtorIfNat
      split
      · exact absurd rfl (hx _)
      · rfl
    rw [hid w fun k hk => hl ⟨k, hk⟩, hid (unspec S w)]
    · exact ⟨rfl, h⟩
    · intro k hk
      cases w with
      | app f a =>
        have := unspec_spine h hn
        rw [hk] at this
        have hlen := congrArg (fun e => e.getAppArgs.length) this
        simp [getAppArgs_mkAppN, getAppArgs] at hlen
      | fvar i ty =>
        have : unspec S (.fvar i ty) = .fvar i ty := by
          simp only [getAppFn] at hn
          simp [unspec, unspecL, hn, mkAppN]
        rw [this] at hk; exact nomatch hk
      | lit l => exact hl ⟨k, hk⟩
      | _ => exact nomatch hk

/-- An answer of the loop that is `whnf`'s is good, unfolded. -/
theorem isWhnfAnswer_good {w : Expr} (h : SpecOK S w 0) (ha : isWhnfAnswer (mkFEnv env) w = true) :
    specNum? w.getAppFn = none ∧ goodAnswer env (unspec S w) = true := by
  have hn : specNum? w.getAppFn = none := by
    cases hf : w.getAppFn with
    | fvar i ty =>
      simp only [isWhnfAnswer, hf, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
      exact ha.2
    | _ => rfl
  refine ⟨hn, ?_⟩
  have hargs : (unspec S w).getAppArgs = (unspec S w.getAppFn).getAppArgs ++ w.getAppArgs.map (unspec S) := by
    conv => lhs; rw [unspec_spine h hn]
    rw [getAppArgs_mkAppN]
  have hfn : (unspec S w).getAppFn = (unspec S w.getAppFn).getAppFn := by
    conv => lhs; rw [unspec_spine h hn]
    rw [getAppFn_mkAppN]
  have hempty : w.getAppArgs.isEmpty = false → ∃ f a, w = .app f a := fun he => by
    cases w with
    | app f a => exact ⟨f, a, rfl⟩
    | _ => simp [getAppArgs] at he
  simp only [isWhnfAnswer, Bool.and_eq_true] at ha
  obtain ⟨ha₁, ha₂⟩ := ha
  unfold goodAnswer appliedLit
  rw [hargs, hfn]
  cases hf : w.getAppFn with
  | app f a => exact absurd hf (getAppFn_ne_app w f a)
  | lit l =>
    simp only [unspec, unspecL, mkAppN, getAppFn, getAppArgs, List.nil_append, Bool.and_true]
    cases he : w.getAppArgs.isEmpty with
    | true => simp [List.isEmpty_iff.mp he]
    | false =>
      obtain ⟨f, a, rfl⟩ := hempty he
      simp [isAppliedLit, hf] at ha₁
  | const c us =>
    simp only [hf, mkFEnv_find?] at ha₂
    simp only [unspec, unspecL, mkAppN, getAppFn, getAppArgs, List.nil_append, Bool.and_eq_true]
    refine ⟨?_, ha₂⟩
    cases he : w.getAppArgs.isEmpty with
    | true => simp [List.isEmpty_iff.mp he]
    | false =>
      obtain ⟨f, a, rfl⟩ := hempty he
      simp only [isAppliedLit, hf] at ha₁
      simp only [Bool.not_eq_true'] at ha₁ ⊢
      simp [ha₁]
  | fvar i ty =>
    rw [hf] at hn
    have : unspec S (.fvar i ty) = .fvar i ty := by simp [unspec, unspecL, hn, mkAppN]
    rw [this]; simp [getAppFn]
  | sort _ | forallE _ _ | lam _ _ => simp [unspec, unspecL, mkAppN, getAppFn]
  | _ => simp [hf] at ha₂

/-- The preparation off K, by its steps. -/
theorem prepareMajor_steps {M E : Expr}
    (h : majorToCtor .verified (pureFns .verified eager env) env d n false rules M = .ok E) :
    (isCtorApp env E = true → E.isNatSuccApp = false →
      prepareMajor .verified (pureFns .verified eager env) env d n false rules M = .ok E) ∧
    (majorIsProof (pureFns .verified eager env) env d rules E = .ok true →
      prepareMajor .verified (pureFns .verified eager env) env d n false rules M = .ok E) ∧
    (majorIsProof (pureFns .verified eager env) env d rules E = .ok false →
      (isCtorApp env E && !E.isNatSuccApp) = false → ∀ x m,
      whnf .verified eager env d E = .ok x →
      majorToCtor .verified (pureFns .verified eager env) env d n false rules (litToCtorIfNat env x) =
        .ok m →
      prepareMajor .verified (pureFns .verified eager env) env d n false rules M = .ok m) := by
  unfold prepareMajor
  simp only [Bool.false_eq_true, ↓reduceIte, h]
  refine ⟨fun h₁ h₂ => ?_, fun h₁ => ?_, fun h₁ h₂ x m h₃ h₄ => ?_⟩
  · show (if (isCtorApp env E && !E.isNatSuccApp) = true then _ else _) = _
    rw [h₁, h₂]; rfl
  · show (if (isCtorApp env E && !E.isNatSuccApp) = true then _ else _) = _
    split
    · rfl
    · rw [h₁]; rfl
  · show (if (isCtorApp env E && !E.isNatSuccApp) = true then _ else _) = _
    rw [h₂, h₁]
    show ((pureFns .verified eager env).whnf d E >>= _) = _
    rw [whnf_def, h₃]; exact h₄

theorem majorIsProof_first {r : CoreFns} {E : Expr} (h : majorFirst env rules = true) :
    majorIsProof r env d rules E = .ok false := by
  unfold majorFirst at h
  simp only [Bool.and_eq_true] at h
  unfold majorIsProof; rw [ite_eq_left h.1]; rfl

/-- The field of what a `whnf` answer is as a constructor application. -/
theorem _root_.ConLeche.SuccField.of_lit (hE : LoopEnv env) {E x t : Expr}
    (h : whnf mode eager env d E = .ok x) (ht : litToCtorIfNat env x = .app (.const natSuccName []) t) :
    SuccField mode eager env d t := by
  unfold litToCtorIfNat at ht
  split at ht
  · split at ht
    · unfold natLitToConstructor at ht
      split at ht
      · exact nomatch ht
      · injection ht with _ ht; subst ht; exact .lit hE _
    · exact nomatch ht
  · subst ht; exact .of_whnf h

theorem openMajorView_run {v v' : MajorView} {s s' : CState}
    (h : openMajorView v s = .ok (v', s')) :
    s = s' ∧ (v' = .stuck v.expr ∨ (v' = v ∧ isOpenCtor s.loops.natVar v.expr = true)) := by
  unfold openMajorView at h
  rw [run_get_bind] at h
  split at h
  · rename_i hc; obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨rfl, .inr ⟨rfl, hc⟩⟩
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨rfl, .inl rfl⟩

/-- The instances of an open constructor application's field. -/
theorem isOpenCtor_succ (hE : LoopEnv env) {nv : Option Nat} {t : Expr} {σ : List Expr}
    (h : isOpenCtor nv (.app (.const natSuccName []) t) = true) (hσ : Closing mode eager env d nv σ)
    (hb : t.looseBVarsBounded σ.length = true) :
    SuccField mode eager env d ((unspec S t).instantiateLift σ) := by
  have : (∃ l, t = .lit l) ∨ ∃ i, t = .bvar i ∧ nv = some i := by
    unfold isOpenCtor at h
    rw [ite_eq_left (by simp [isNatSuccApp])] at h
    cases t with
    | lit l => exact .inl ⟨l, rfl⟩
    | bvar i => exact .inr ⟨i, rfl, by simpa using h⟩
    | _ => exact nomatch h
  rcases this with ⟨l, rfl⟩ | ⟨i, rfl, hi⟩
  · exact .lit hE l
  · simp only [looseBVarsBounded, decide_eq_true_eq] at hb
    have := hσ.nat i σ[i] hi (List.getElem?_eq_getElem hb)
    show SuccField mode eager env d (instantiateLift (.bvar i) σ)
    rw [instantiateLift, ite_eq_right (by omega), dite_eq_left (by simpa using hb)]
    simp only [Nat.sub_zero]
    rwa [liftLooseBVars_eq_self (looseBVarsBounded_le (hσ.closed _ (List.getElem_mem _)) (Nat.zero_le _))]

theorem goodAnswer_ctor {e : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {nP nF : Nat}
    {T : Name} (hf : e.getAppFn = .const c us) (hc : env.find? c = some (.ctorInfo cv nP nF T))
    (h : e.getAppArgs = [] ∨ (c == boolTrueName || c == boolFalseName) = false) :
    goodAnswer env e = true := by
  unfold goodAnswer appliedLit
  rw [hf]
  simp only [hc, Bool.and_true, Bool.not_eq_true']
  rcases h with h | h
  · simp [h]
  · rw [h, Bool.and_false]

theorem isAppliedLit_const {e : Expr} {c : Name} {us : List Level} (hf : e.getAppFn = .const c us)
    (h : isAppliedLit e = false) :
    e.getAppArgs = [] ∨ (c == boolTrueName || c == boolFalseName) = false := by
  cases e with
  | app f a => right; simpa only [isAppliedLit, hf] using h
  | _ => left; rfl

/-- An open constructor application is its own preparation. -/
theorem PrepLe.of_open_ctor {major : Expr} {cj : Name} {usj : List Level}
    {cvj : ConstantVal} {nP nF : Nat} {T : Name}
    (hv : (MajorView.ctor major cj usj cvj nP nF T).OK env) (hok : SpecOK S major 0)
    (hE : LoopEnv env) (hO : isOpenCtor nv major = true)
    (hg : majorFirst env rules = true ∨ isK = true ∨ major.isNatSuccApp = false) :
    PrepLe eager env nv n isK rules (unspec S major) (unspec S major) := by
  have hu := unspec_const hok hv.1
  have hct := (hv.unspec hok).1
  have hsucc : ∀ t, unspec S major = .app (.const natSuccName []) t →
      ∀ d σ, Closing .verified eager env d nv σ → (unspec S major).looseBVarsBounded σ.length = true →
        SuccField .verified eager env d (t.instantiateLift σ) := by
    intro t ht d σ hσ hb
    have hs := (hv.unspec hok).2
    rw [ht] at hs
    obtain ⟨t', rfl⟩ := isNatSuccApp_iff.mp (hs.symm.trans (by simp [isNatSuccApp]))
    rw [unspec_app (by trivial)] at ht hb
    injection ht with _ ht
    subst ht
    simp only [looseBVarsBounded, unspec, unspecL, mkAppN, Bool.true_and] at hb
    refine isOpenCtor_succ hE hO hσ ?_
    have : (∃ l, t' = .lit l) ∨ ∃ i, t' = .bvar i := by
      unfold isOpenCtor at hO
      rw [ite_eq_left (by simp [isNatSuccApp])] at hO
      cases t' with
      | lit l => exact .inl ⟨l, rfl⟩
      | bvar i => exact .inr ⟨i, rfl⟩
      | _ => exact nomatch hO
    rcases this with ⟨l, rfl⟩ | ⟨i, rfl⟩
    · rfl
    · exact hb
  refine ⟨fun _ h => h, fun _ h => h, fun d σ hσ hw hb => ?_, fun _ _ t ht d σ hσ _ hb =>
    hsucc t ht d σ hσ hb⟩
  have hcσ := isCtorApp_instantiateLift hct σ
  have hsσ := isNatSuccApp_instantiateLift hu.1 σ
  cases isK with
  | true => unfold prepareMajor; rw [ite_eq_left rfl]; exact majorToCtor_of_ctor hcσ
  | false =>
    obtain ⟨h₁, -, h₃⟩ := prepareMajor_steps (d := d) (n := n) (rules := rules) (eager := eager)
      (majorToCtor_of_ctor (n := n) hcσ)
    by_cases hs : major.isNatSuccApp = true
    · have hf : majorFirst env rules = true := by
        rcases hg with h | h | h
        · exact h
        · exact nomatch h
        · rw [h] at hs; exact nomatch hs
      obtain ⟨t, ht⟩ := isNatSuccApp_iff.mp ((hv.unspec hok).2.trans hs)
      obtain ⟨x, hx₁, hx₂⟩ := hsucc t ht d σ hσ hb
      have hMσ : (unspec S major).instantiateLift σ =
          .app (.const natSuccName []) (t.instantiateLift σ) := by rw [ht]; rfl
      refine h₃ (majorIsProof_first hf) (by rw [hsσ, (hv.unspec hok).2, hs, hcσ]; rfl) x _
        (by rw [hMσ]; exact hx₁) ?_
      rw [hx₂, ← hMσ]; exact majorToCtor_of_ctor hcσ
    · exact h₁ hcσ (by rw [hsσ, (hv.unspec hok).2]; simpa using hs)

theorem litToCtor_id {w : Expr} (h : ∀ k, w ≠ .lit (.natVal k)) : litToCtorIfNat env w = w := by
  unfold litToCtorIfNat
  split
  · exact absurd rfl (h _)
  · rfl

/-- An open major premise head-normalised first. -/
theorem PrepLe.of_open_whnf (hE : LoopEnv env) {M w : Expr} (hok : SpecOK S w 0)
    (hle : OpenLe .verified eager env nv (· = 0) M (unspec S w)) (hf : majorFirst env rules = true)
    {cj : Name} {usj : List Level} {cvj : ConstantVal} {nP nF : Nat} {T : Name}
    (hv : (MajorView.ctor (litToCtorIfNat env w) cj usj cvj nP nF T).OK env)
    (hO : isOpenCtor nv (litToCtorIfNat env w) = true) :
    SpecOK S (litToCtorIfNat env w) 0 ∧
      PrepLe eager env nv n false rules M (unspec S (litToCtorIfNat env w)) := by
  have hn : specNum? w.getAppFn = none := by
    cases hw : w.getAppFn with
    | fvar i ty =>
      have := hv.1
      rw [litToCtor_id (fun k hk => by rw [hk] at hw; exact nomatch hw), hw] at this
      exact nomatch this
    | _ => rfl
  obtain ⟨hlit, hok'⟩ := litToCtor_unspec (env := env) hok hn
  have hP := PrepLe.of_open_ctor (n := n) (eager := eager) (isK := false) hv hok' hE hO (.inl hf)
  refine ⟨hok', fun d hd => ?_, fun k hk => ?_, fun d σ hσ hd hb => ?_, fun hk hf t ht d σ hσ hd hb =>
    hP.succ hk hf t ht d σ hσ ?_ ?_⟩
  · rw [← hlit]; exact litToCtorIfNat_WScoped (hle.ws d hd)
  · rw [← hlit]; exact litToCtorIfNat_looseBVars (hle.bd k hk)
  rotate_left
  · rw [← hlit]; exact litToCtorIfNat_WScoped (hle.ws d hd)
  · rw [← hlit]; exact litToCtorIfNat_looseBVars (hle.bd _ hb)
  -- the answer of `whnf` at the instance
  suffices h : ∃ x, whnf .verified eager env d ((unspec S w).instantiateLift σ) = .ok x ∧
      goodAnswer env x = true ∧
      litToCtorIfNat env x = (unspec S (litToCtorIfNat env w)).instantiateLift σ by
    obtain ⟨x, h₁, h₂, h₃⟩ := h
    have hM := hle.le d σ hσ hd hb [] (by simp [InstArgs]) rfl x h₁ h₂
    rw [← h₃]
    exact prepareMajor_first hE hf hM (by rw [h₃]; exact isCtorApp_instantiateLift (hv.unspec hok').1 σ)
  by_cases hl : ∃ k, w = .lit (.natVal k)
  · obtain ⟨k, rfl⟩ := hl
    refine ⟨.lit (.natVal k), ?_, rfl, ?_⟩
    · show whnf _ _ _ _ (.lit (.natVal k)) = _
      rw [whnf_unfold]; unfold whnfBody whnfStep; rw [whnfCore_def, whnfCore_unfold]; rfl
    · rw [← hlit]
      have : litToCtorIfNat env (.lit (.natVal k)) = unspec S (litToCtorIfNat env (.lit (.natVal k))) := hlit
      show litToCtorIfNat env (.lit (.natVal k)) = (litToCtorIfNat env (.lit (.natVal k))).instantiateLift σ
      rw [instantiateLift_eq_self (litToCtorIfNat_looseBVars rfl)]
  · have hid := litToCtor_id (env := env) (w := w) (fun k hk => hl ⟨k, hk⟩)
    rw [hid] at hv hO hok' hP ⊢
    have hu := unspec_const hok hv.1
    by_cases hs : w.isNatSuccApp = true
    · obtain ⟨t, ht⟩ := isNatSuccApp_iff.mp ((hv.unspec hok).2.trans hs)
      obtain ⟨x, hx₁, hx₂⟩ := hP.succ rfl hf t ht d σ hσ (hle.ws d hd) (hle.bd _ hb)
      have hMσ : (unspec S w).instantiateLift σ =
          .app (.const natSuccName []) (t.instantiateLift σ) := by rw [ht]; rfl
      refine ⟨x, by rw [hMσ]; exact hx₁, ?_, by rw [hx₂, hMσ]⟩
      by_cases hx : ∃ k, x = .lit (.natVal k)
      · obtain ⟨k, rfl⟩ := hx; rfl
      · rw [litToCtor_id (fun k hk => hx ⟨k, hk⟩)] at hx₂
        subst hx₂
        have hcj : cj = natSuccName := by
          have := hu.1; rw [ht] at this; injection this with h _; exact h.symm
        exact goodAnswer_ctor rfl (hcj ▸ hv.2) (.inr (by decide))
    · have hcσ := isCtorApp_instantiateLift (hv.unspec hok).1 σ
      have hidσ : litToCtorIfNat env ((unspec S w).instantiateLift σ) = (unspec S w).instantiateLift σ :=
        litToCtorIfNat_of_ctor hcσ
      refine ⟨_, whnf_ctor hE hcσ ?_, ?_, hidσ⟩
      · rw [isNatSuccApp_instantiateLift hu.1, (hv.unspec hok).2]; simpa using hs
      · refine goodAnswer_ctor (getAppFn_instantiateLift hu.1 σ 0) hv.2 ?_
        have hna : isAppliedLit w = false := by
          unfold isOpenCtor at hO
          rw [ite_eq_right hs] at hO; simpa using hO
        rcases isAppliedLit_const hv.1 hna with h | h
        · left; rw [getAppArgs_instantiateLift hu.1, hu.2, h]; rfl
        · exact .inr h

end ConLeche.Cached
