module

public import ConLeche.Verify.Cached.LoopSpecialiseC
public import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.Subst
import ConLeche.Verify.EnvBound
import ConLeche.Verify.Deep
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InstSpine
import ConLeche.Verify.Cached.DiscC2
import ConLeche.Verify.InferLemmas

public section

/-!
# The major premise inside `whnf`'s loop

What a function of the loop answers reduces as what it was asked, both unfolded (`OpenLe`,
`MemoLe`).  This file has the relations, the hypothesis on the knot one level down (`LSim`), and
the preparation of a major premise (`prepareInLoop_run`).
-/

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat}

/-! ## Closed terms: one depth is every depth -/

theorem _root_.ConLeche.OpenLe.of_core_at (henv : EnvWF env) {nv : Option Nat} {A : Nat → Prop}
    {t q : Expr} (ht : t.looseBVarsBounded 0 = true) (hq : q.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (ws : ∀ d, WScoped d t → WScoped d q)
    (h : whnfCore cfg eager env d t = whnfCore cfg eager env d q) :
    OpenLe cfg eager env nv A t q :=
  .of_closed ht hq ws fun d' hw' args _ _ => by
    refine WhnfLe.of_core_eq ?_ args
    rw [whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB, h,
      whnfCore_depth_inv henv (ws d hw).to_wscopedB (ws d' hw').to_wscopedB]

/-- An answer of the pure `whnfCore` at one depth. -/
theorem _root_.ConLeche.OpenLe.of_whnfCore_at (henv : EnvWF env) {nv : Option Nat} {A : Nat → Prop}
    {t v : Expr} (ht : t.looseBVarsBounded 0 = true) (hv : v.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (h : whnfCore cfg eager env d t = .ok v) : OpenLe cfg eager env nv A t v :=
  .of_closed ht hv
    (fun _ hw' => whnfCore_WScoped henv
      ((whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h) hw')
    fun _ hw' args _ _ => WhnfLe.of_whnfCore
      ((whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h) args

/-- An answer of the pure `whnf` at one depth: for the term alone. -/
theorem _root_.ConLeche.OpenLe.of_whnf_at (henv : EnvWF env) {nv : Option Nat}
    {t v : Expr} (ht : t.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (h : whnf cfg eager env d t = .ok v) :
    OpenLe cfg eager env nv (· = 0) t v :=
  .of_closed ht (whnf_looseBVars henv h ht)
    (fun d' hw' => whnf_WScoped henv
      ((whnf_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h) hw')
    fun d' hw' args _ ha => by
      obtain rfl := List.eq_nil_of_length_eq_zero ha
      exact WhnfLe₀.of_whnf ((whnf_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h)

/-- **A closed term's good answer in the loop is the pure one.** -/
theorem _root_.ConLeche.OpenLe.exact {nv : Option Nat} {A : Nat → Prop} (hA : A 0) {t q v : Expr}
    (h : OpenLe cfg eager env nv A t q) (ht : t.looseBVarsBounded 0 = true) (hw : WScoped d t)
    (hq : whnf cfg eager env d q = .ok v) (hg : goodAnswer env v = true) :
    whnf cfg eager env d t = .ok v :=
  h.closed ht hw [] (by simp [InstArgs]) hA v hq hg

/-! ## The relations -/

/-- What a function of the loop answers for `e`. -/
structure LRes (cfg : CoreConfig) (eager : Bool) (env : Env) (A : Nat → Prop) (e v : Expr)
    (s s' : CState) : Prop where
  step : LStep cfg eager env s s'
  memo : MemoLe cfg eager env s'.loops.specs s.loops.natVar A e v

theorem MemoLe.ltm {nv : Option Nat} {A : Nat → Prop} {e v : Expr}
    (h : MemoLe cfg eager env S nv A e v) (he : WScoped d (unspec S e)) : LTm S d v :=
  ⟨h.val, h.le.ws d he⟩

theorem LRes.ltm {A : Nat → Prop} {e v : Expr} {s s' : CState} (h : LRes cfg eager env A e v s s')
    (he : LTm s.loops.specs d e) : LTm s'.loops.specs d v :=
  h.memo.ltm (he.grow h.step.le).ws

theorem LRes.refl {A : Nat → Prop} {e : Expr} {s : CState} (hs : CSOK cfg eager env s)
    (he : SpecOK s.loops.specs e 0) : LRes cfg eager env A e e s s :=
  ⟨.refl hs, he, he, .refl _⟩

/-- **The hypothesis on the loop's entry points one level down.**  `whnfCore` also runs before a
recursor is specialised, on closed terms alone, and does what it does outside the loop if none is. -/
structure LSim (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) : Prop where
  core : ∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK (.verified lim) eager env s →
    (Hot s ∨ isOpen e = false) → LTm s.loops.specs d e →
    r₀.whnfCore .loops d e s = .ok (v, s') →
    LRes (.verified lim) eager env AnyArgs e v s s' ∧
      (¬ Hot s' → r₀.whnfCore .full d e s = .ok (v, s'))
  inn : ∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK (.verified lim) eager env s → Hot s →
    LTm s.loops.specs d e → r₀.whnfIn d e s = .ok (v, s') →
    LRes (.verified lim) eager env (· = 0) e v s s' ∧
      (e.looseBVarsBounded 0 = true → FinalOK (.verified lim) eager env s'.loops.specs v)
  rule : ∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK (.verified lim) eager env s → Hot s →
    LTm s.loops.specs d e → r₀.whnfRule d e s = .ok (v, s') →
    LRes (.verified lim) eager env AnyArgs e v s s'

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

/-- A term of the loop is a constructor application where it stands for one. -/
theorem isCtorApp_unspec {l : LoopState} (hl : LoopOK cfg eager env l) {e : Expr}
    (h : SpecOK l.specs e 0) : isCtorApp env (unspec l.specs e) = isCtorApp env e := by
  cases hn : specNum? e.getAppFn with
  | none =>
    have hfn : (unspec l.specs e).getAppFn = (unspec l.specs e.getAppFn).getAppFn := by
      conv => lhs; rw [unspec_spine h hn]
      rw [getAppFn_mkAppN]
    unfold isCtorApp
    rw [hfn]
    cases hf : e.getAppFn with
    | app f a => exact absurd hf (getAppFn_ne_app e f a)
    | fvar i ty =>
      rw [hf] at hn
      have : unspec l.specs (.fvar i ty) = .fvar i ty := by simp [unspec, unspecL, hn, mkAppN]
      rw [this]; rfl
    | _ => rfl
  | some i =>
    obtain ⟨sr, hi, -, -⟩ := h.spine hn
    have hw := hl.specs i sr hi
    obtain ⟨cv, hc, -, -⟩ := hw.stored
    have h₁ : isCtorApp env e = false := by
      unfold isCtorApp
      split
      · rename_i c us hf; rw [hf] at hn; exact nomatch hn
      · rfl
    rw [h₁, unspec_spec_spine hn hi, sr.term_eq]
    unfold isCtorApp
    rw [getAppFn_mkAppN]
    split
    · rename_i c us hf
      rw [projChain_const _ _ hf, getAppFn_mkAppN, hw.out, instantiateLift_mkAppN, getAppFn_mkAppN] at hf
      injection hf with hf _
      subst hf; rw [hc]
    · rfl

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

/-- The refusing conversion of a literal within the limit is its constructor form. -/
theorem natMajorToCtor_succLit {n : Nat} (hst : natLitStored env = true)
    (hb : natSizeBytes (n + 1) ≤ cfg.maxNatSize) :
    natMajorToCtor cfg env (.lit (.natVal (n + 1))) =
      .ok (.app (.const natSuccName []) (.lit (.natVal n))) := by
  unfold natMajorToCtor
  rw [ite_eq_right (fun h => Nat.not_lt.mpr hb h.2)]
  simp [litToCtorIfNat, hst, natLitToConstructor]; rfl

/-- `Nat.succ` of a literal within the limit passes the refusing conversion. -/
theorem natMajorToCtor_succ_pass (l : Literal)
    (h : ∀ n, l = .natVal n → natLitStored env = true → natSizeBytes (n + 1) ≤ cfg.maxNatSize) :
    natMajorToCtor cfg env (.app (.const natSuccName []) (.lit l)) =
      .ok (.app (.const natSuccName []) (.lit l)) := by
  cases l with
  | natVal n =>
    unfold natMajorToCtor
    rw [ite_eq_right (fun hc => Nat.not_lt.mpr (h n rfl hc.2.1) hc.2.2)]; rfl
  | strVal _ | byteArrayVal _ =>
    rw [natMajorToCtor_other cfg (fun n h => by cases h) (fun c n h => by cases h)]; rfl

/-- **`whnf` of `Nat.succ` of a literal, with the literal stored**: the literal it reduces to,
or the refusal. -/
theorem whnf_succ_natLit (hE : LoopEnv env) (hst : natLitStored env = true) (n : Nat) :
    whnf cfg eager env d (.app (.const natSuccName []) (.lit (.natVal n))) =
      if natSizeBytes (n + 1) > cfg.maxNatSize then throw natNumeralTooBig
      else .ok (.lit (.natVal (n + 1))) := by
  have hlit : whnf cfg eager env d (.lit (.natVal n)) = .ok (.lit (.natVal n)) := by
    rw [whnf_unfold]; unfold whnfBody whnfStep; rw [whnfCore_def, whnfCore_unfold]; rfl
  have hns : ∀ cv mI rP isK rules, env.find? natSuccName ≠ some (.recInfo cv mI rP isK rules) := by
    intro cv mI rP isK rules h
    obtain ⟨_, _, _, _, h'⟩ := hE.succ _ h; exact nomatch h'
  have hcore : whnfCore cfg eager env d (.app (.const natSuccName []) (.lit (.natVal n))) =
      .ok (.app (.const natSuccName []) (.lit (.natVal n))) := whnfCore_const rfl hns
  rw [whnf_eq_bind, hcore]
  dsimp only [Bind.bind, Except.bind]
  have : reduceNat cfg (pureFns cfg eager env) env d (.app (.const natSuccName []) (.lit (.natVal n))) =
      (if natSizeBytes (n + 1) > cfg.maxNatSize then throw natNumeralTooBig
        else .ok (some (.lit (.natVal (n + 1))))) := by
    unfold reduceNat
    rw [ite_eq_left ⟨rfl, hst⟩, whnf_def, hlit]
    simp only [Bind.bind, Except.bind, rawNatLit?]; rfl
  rw [this]
  by_cases hb : natSizeBytes (n + 1) > cfg.maxNatSize
  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
  · rw [ite_eq_right hb, ite_eq_right hb]; rfl

/-- An answer `Nat.succ f` of `whnf` passes the refusing conversion. -/
theorem natMajorToCtor_succ_of_whnf (hE : LoopEnv env) {t f : Expr}
    (h : whnf cfg eager env d t = .ok (.app (.const natSuccName []) f)) :
    natMajorToCtor cfg env (.app (.const natSuccName []) f) =
      .ok (.app (.const natSuccName []) f) := by
  by_cases hf : ∃ n, f = .lit (.natVal n)
  · obtain ⟨n, rfl⟩ := hf
    by_cases hst : natLitStored env = true
    · exfalso
      have := whnf_idem h
      rw [whnf_succ_natLit hE hst n] at this
      by_cases hb : natSizeBytes (n + 1) > cfg.maxNatSize
      · rw [ite_eq_left hb] at this; exact nomatch this
      · rw [ite_eq_right hb] at this; exact nomatch this
    · exact natMajorToCtor_succ_pass (.natVal n) fun _ _ h' => absurd h' hst
  · rw [natMajorToCtor_other cfg (fun n h => by cases h)
      (fun c n h => hf ⟨n, by cases h; rfl⟩)]; rfl

/-- A literal is a field of `Nat.succ`'s rule. -/
theorem _root_.ConLeche.SuccField.lit (hE : LoopEnv env) (l : Literal)
    (hl : ∀ n, l = .natVal n → natLitStored env = true → natSizeBytes (n + 1) ≤ cfg.maxNatSize) :
    SuccField cfg eager env d (.lit l) := by
  have hlit : whnf cfg eager env d (.lit l) = .ok (.lit l) := by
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
  have hcore : whnfCore cfg eager env d (.app (.const natSuccName []) (.lit l)) =
      .ok (.app (.const natSuccName []) (.lit l)) := whnfCore_const rfl hns
  unfold SuccField
  rw [whnf_eq_bind, hcore]
  show ∃ x, (reduceNat cfg (pureFns cfg eager env) env d (.app (.const natSuccName []) (.lit l)) >>= _) = _ ∧ _
  by_cases hst : natLitStored env = true
  · have other : (∀ n, l ≠ .natVal n) → ∃ x, (reduceNat cfg (pureFns cfg eager env) env d
          (.app (.const natSuccName []) (.lit l)) >>= fun
        | some e₂ => if e₂.isLit then pure e₂ else whnf cfg eager env d e₂
        | none =>
          match unfoldDefinition env (.app (.const natSuccName []) (.lit l)) with
          | some e₂ => whnf cfg eager env d e₂
          | none => pure (.app (.const natSuccName []) (.lit l))) = .ok x ∧
          natMajorToCtor cfg env x = .ok (.app (.const natSuccName []) (.lit l)) := fun hl => by
      have : reduceNat cfg (pureFns cfg eager env) env d (.app (.const natSuccName []) (.lit l)) =
          .ok none := by
        unfold reduceNat
        rw [ite_eq_left ⟨rfl, hst⟩, whnf_def, hlit]
        cases l with
        | natVal n => exact absurd rfl (hl n)
        | _ => rfl
      rw [this, hud]
      exact ⟨_, rfl, natMajorToCtor_succ_pass l fun n h _ => absurd h (hl n)⟩
    cases l with
    | natVal n =>
      have : reduceNat cfg (pureFns cfg eager env) env d (.app (.const natSuccName []) (.lit (.natVal n))) =
          .ok (some (.lit (.natVal (n + 1)))) := by
        have hb : ¬ natSizeBytes (n + 1) > cfg.maxNatSize := Nat.not_lt.mpr (hl n rfl hst)
        unfold reduceNat
        rw [ite_eq_left ⟨rfl, hst⟩, whnf_def, hlit]
        simp only [Bind.bind, Except.bind, rawNatLit?, hb, ↓reduceIte, pure, Except.pure]
      rw [this]
      exact ⟨_, rfl, natMajorToCtor_succLit hst (hl n rfl hst)⟩
    | _ => exact other (fun n h => nomatch h)
  · have : reduceNat cfg (pureFns cfg eager env) env d (.app (.const natSuccName []) (.lit l)) =
        .ok none := by
      unfold reduceNat
      rw [ite_eq_right (fun h => hst h.2), ite_eq_right (by decide)]; rfl
    rw [this]
    refine ⟨.app (.const natSuccName []) (.lit l), ?_, natMajorToCtor_succ_pass l fun _ _ h => absurd h hst⟩
    show (match unfoldDefinition env _ with | some e₂ => _ | none => _) = _
    rw [hud]; rfl

/-- The field of an answer of `whnf`. -/
theorem _root_.ConLeche.SuccField.of_whnf (hE : LoopEnv env) {t f : Expr}
    (h : whnf cfg eager env d t = .ok (.app (.const natSuccName []) f)) :
    SuccField cfg eager env d f := by
  exact ⟨_, whnf_idem h, natMajorToCtor_succ_of_whnf hE h⟩

theorem _root_.ConLeche.SuccField.depth (henv : EnvWF env) {d' : Nat} {f : Expr}
    (h : SuccField cfg eager env d f) (hw : WScoped d f) (hw' : WScoped d' f) :
    SuccField cfg eager env d' f := by
  obtain ⟨x, h₁, h₂⟩ := h
  refine ⟨x, ?_, h₂⟩
  rw [whnf_depth_inv henv (d₂ := d) (WScoped.to_wscopedB (by simpa [WScoped] using hw'))
    (WScoped.to_wscopedB (by simpa [WScoped] using hw))]
  exact h₁

/-! ## The major premise, on the pure side -/

/-- What the preparation `m` of a major premise `M` in the loop claims, both unfolded. -/
structure PrepLe (lim : Nat) (eager : Bool) (env : Env) (nv : Option Nat) (n : Name) (isK : Bool)
    (rules : List RecRule) (M m : Expr) : Prop where
  ws : ∀ d, WScoped d M → WScoped d m
  bd : ∀ k, M.looseBVarsBounded k = true → m.looseBVarsBounded k = true
  prep : ∀ d σ, Closing (.verified lim) eager env d nv σ → WScoped d M →
    M.looseBVarsBounded σ.length = true →
    prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d n isK rules (M.instantiateLift σ) =
      .ok (m.instantiateLift σ)
  /-- the field of `Nat.succ` is one the rule can take for a field -/
  succ : isK = false → majorFirst env rules = true → ∀ t, m = .app (.const natSuccName []) t →
    ∀ d σ, Closing (.verified lim) eager env d nv σ → WScoped d M → M.looseBVarsBounded σ.length = true →
      SuccField (.verified lim) eager env d (t.instantiateLift σ)

variable {nv : Option Nat} {n : Name} {isK : Bool} {rules : List RecRule}

theorem prepareMajor_looseBVars (henv : EnvWF env) {M m : Expr}
    (h : prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d n isK rules M = .ok m)
    (hb : M.looseBVarsBounded 0 = true) : m.looseBVarsBounded 0 = true :=
  prepareMajor_ind h (·.looseBVarsBounded 0 = true)
    (fun h hb => whnf_looseBVars henv h hb)
    (fun hn hb => natMajorToCtor_ok hn ▸ litToCtorIfNat_looseBVars hb)
    (fun hs hb => by
      rcases majorToCtor_inv hs with rfl | ⟨-, h, -, -⟩
      · exact hb
      · exact h)
    hb

/-- A closed major premise: one depth is every depth. -/
theorem PrepLe.of_closed (henv : EnvWF env) {M m : Expr} (hM : M.looseBVarsBounded 0 = true)
    (hw : WScoped d M)
    (h : prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d n isK rules M = .ok m)
    (hs : isK = false → majorFirst env rules = true → ∀ t, m = .app (.const natSuccName []) t →
      SuccField (.verified lim) eager env d t) : PrepLe lim eager env nv n isK rules M m := by
  have hm := prepareMajor_looseBVars henv h hM
  have hd : ∀ d', WScoped d' M →
      prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d' n isK rules M = .ok m := fun d' hw' => by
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

theorem majorToCtor_stuck {M m : Expr}
    (h : majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n isK rules M = .ok m)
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

variable {r₀ : CoreFnsC}

theorem rescueInLoop_run (ih : SSimC (.verified lim) eager env r₀) {major : Expr} {v : MajorView}
    {s s' : CState} (hs : CSOK (.verified lim) eager env s) (he : LTm s.loops.specs d major)
    (h : rescueInLoopI .verified (mkFEnv env) r₀ d n isK rules major s = .ok (v, s')) :
    LStep (.verified lim) eager env s s' ∧ v.OK env ∧ LTm s'.loops.specs d v.expr ∧
      (major.looseBVarsBounded 0 = true → v.expr.looseBVarsBounded 0 = true) ∧
      majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n isK rules
        (unspec s.loops.specs major) = .ok (unspec s'.loops.specs v.expr) := by
  rw [rescueInLoopI.eq_def] at h
  obtain ⟨out, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨v₀, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain ⟨rfl, hs₁, ho⟩ := unspecM_run hs he.ok h₁
  obtain ⟨hst, -, hp, hOK, hw⟩ := outsideM_run (Q := fun v =>
      majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n isK rules
        (unspec s.loops.specs major) = .ok v.expr ∧ v.OK env ∧ WScoped d v.expr) hs₁
    (fun s₁ v s₂ hs hr => run_spec (majorToCtorC_spec ih hs he.ws) hr) h₂
  have hst' := (LStep.of_out hs₁ ho).trans hst
  cases hv : v₀.isCtor with
  | true =>
    simp only [↓reduceIte]
    have := LTm.of_WScoped (S := s₂.loops.specs) hw
    refine ⟨hst', hOK, this, fun hb => ?_,
      by rw [unspec_WScoped hw]; exact hp⟩
    rcases majorToCtor_inv hp with h | ⟨-, h, -, -⟩
    · rw [h]; exact unspec_bounded hs.loops.outs he.ok hb
    · exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hc : isCtorApp env v₀.expr = false := by rw [← MajorView.isCtor_of_OK hOK]; exact hv
    have hM := majorToCtor_stuck hp hc
    refine ⟨hst', ?_, he.grow hst'.le, fun h => h, ?_⟩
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

/-- **An answer of the loop that is `whnf`'s**, unfolded, is its own. -/
theorem whnf_answer (hE : LoopEnv env) {w : Expr} (h : SpecOK S w 0)
    (ha : isWhnfAnswer (mkFEnv env) w = true) (hF : FinalOK cfg eager env S w)
    (hw : WScoped d (unspec S w)) : whnf cfg eager env d (unspec S w) = .ok (unspec S w) := by
  by_cases hs : w.isNatSuccApp = true
  · exact hF hs d hw
  have hn := (isWhnfAnswer_good h ha).1
  have hu := unspec_spine h hn
  simp only [isWhnfAnswer, Bool.and_eq_true] at ha
  obtain ⟨-, ha₂⟩ := ha
  have fin : ∀ e : Expr, whnfCore cfg eager env d e = .ok e →
      reduceNat cfg (pureFns cfg eager env) env d e = .ok none → unfoldDefinition env e = none →
      whnf cfg eager env d e = .ok e := fun e h₁ h₂ h₃ => by
    rw [whnf_eq_bind, h₁]
    show (reduceNat cfg (pureFns cfg eager env) env d e >>= _) = _
    rw [h₂]
    show (match unfoldDefinition env e with | some e₂ => _ | none => _) = _
    rw [h₃]; rfl
  -- a head that no reduction reads
  have stuck : ∀ (x : Expr), whnfCore cfg eager env d x = .ok x → (∀ ty b, x ≠ .lam ty b) →
      (∀ c us, x.getAppFn ≠ .const c us) → ∀ as, whnf cfg eager env d (mkAppN x as) = .ok (mkAppN x as) :=
    fun x hx hl hc as => by
      have hf : ∀ as c us, (mkAppN x as).getAppFn ≠ .const c us := fun as c us => by
        rw [getAppFn_mkAppN]; exact hc c us
      refine fin _ (whnfCore_spine hx hl as fun as _ _ => iotaRec_none fun c us _ _ _ _ _ h _ =>
        absurd h (hf as c us)) (reduceNat_none_of_head fun c us h => absurd h (hf as c us)) ?_
      unfold unfoldDefinition
      split
      · rename_i c us h; exact absurd h (hf as c us)
      · rfl
  cases hf : w.getAppFn with
  | app f a => exact absurd hf (getAppFn_ne_app w f a)
  | sort u =>
    rw [hu, hf]; exact stuck (.sort u) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
  | lit l =>
    rw [hu, hf]; exact stuck (.lit l) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
  | forallE t b =>
    rw [hu, hf]
    exact stuck (.forallE (unspec S t) (unspec S b)) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h)
      (fun _ _ h => nomatch h) _
  | fvar i ty =>
    rw [hf] at hn
    have : unspec S (.fvar i ty) = .fvar i ty := by simp [unspec, unspecL, hn, mkAppN]
    rw [hu, hf, this]
    exact stuck (.fvar i ty) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
  | lam t b =>
    simp only [hf] at ha₂
    cases w with
    | lam t b =>
      show whnf _ _ _ _ (.lam (unspec S t) (unspec S b)) = .ok (.lam (unspec S t) (unspec S b))
      exact fin _ (by rw [whnfCore_unfold]; rfl) rfl rfl
    | _ => first | exact nomatch ha₂ | exact nomatch hf
  | const c us =>
    simp only [hf, mkFEnv_find?] at ha₂
    have huc := unspec_const h hf
    have hc : ∀ ci, env.find? c = some ci → (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) ∧
        ∀ cv v h, ci ≠ .defnInfo cv v h := fun ci hci => by
      rw [hci] at ha₂
      cases ci <;> first
        | exact absurd ha₂ Bool.false_ne_true
        | exact ⟨fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    have hsome : ∃ ci, env.find? c = some ci := by
      cases h : env.find? c with
      | none => rw [h] at ha₂; exact nomatch ha₂
      | some ci => exact ⟨ci, rfl⟩
    obtain ⟨ci, hci⟩ := hsome
    refine fin _ (whnfCore_const huc.1 fun cv mI rP isK rules h =>
      (hc _ h).1 cv mI rP isK rules rfl) ?_ ?_
    · have hnl : c ∉ litOpNames := fun hl => by
        obtain ⟨cv, v, hh, rfl⟩ := hE.ops c hl ci hci
        exact (hc _ hci).2 cv v hh rfl
      by_cases hsn : c = natSuccName
      · subst hsn
        -- `Nat.succ`, not applied to one argument
        have hns : (unspec S w).isNatSuccApp = false := by
          rw [isNatSuccApp_unspec h hf]; simpa using hs
        unfold reduceNat
        split
        · rename_i c' a heq
          have hc' : c' = natSuccName := by
            have := huc.1; rw [heq] at this; injection this
          subst hc'
          rw [heq] at hns; simp [isNatSuccApp] at hns
        · rename_i c' a b heq
          have hc' : c' = natSuccName := by
            have := huc.1; rw [heq] at this; injection this
          subst hc'
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
        · rfl
      · exact reduceNat_none_of_head fun c' us' h' => by
          rw [huc.1] at h'; injection h' with h' _; subst h'; exact ⟨hnl, hsn⟩
    · unfold unfoldDefinition
      rw [huc.1]
      simp only [hci]
      cases ci with
      | defnInfo cv v hh => exact absurd rfl ((hc _ hci).2 cv v hh)
      | _ => rfl
  | _ => simp [hf] at ha₂

/-- The preparation off K, by its steps. -/
theorem prepareMajor_steps {M E : Expr}
    (h : majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules M = .ok E) :
    (isCtorApp env E = true → E.isNatSuccApp = false →
      prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules M = .ok E) ∧
    (majorIsProof (pureFns (.verified lim) eager env) env d rules E = .ok true →
      prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules M = .ok E) ∧
    (majorIsProof (pureFns (.verified lim) eager env) env d rules E = .ok false →
      (isCtorApp env E && !E.isNatSuccApp) = false → ∀ x x' m,
      whnf (.verified lim) eager env d E = .ok x →
      natMajorToCtor (.verified lim) env x = .ok x' →
      majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules x' =
        .ok m →
      prepareMajor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules M = .ok m) := by
  unfold prepareMajor
  simp only [Bool.false_eq_true, ↓reduceIte, h]
  refine ⟨fun h₁ h₂ => ?_, fun h₁ => ?_, fun h₁ h₂ x x' m h₃ hn h₄ => ?_⟩
  · show (if (isCtorApp env E && !E.isNatSuccApp) = true then _ else _) = _
    rw [h₁, h₂]; rfl
  · show (if (isCtorApp env E && !E.isNatSuccApp) = true then _ else _) = _
    split
    · rfl
    · rw [h₁]; rfl
  · show (if (isCtorApp env E && !E.isNatSuccApp) = true then _ else _) = _
    rw [h₂, h₁]
    show ((pureFns (.verified lim) eager env).whnf d E >>= _) = _
    rw [whnf_def, h₃]
    show (natMajorToCtor (.verified lim) env x >>= _) = _
    rw [hn]; exact h₄

theorem majorIsProof_first {r : CoreFns} {E : Expr} (h : majorFirst env rules = true) :
    majorIsProof r env d rules E = .ok false := by
  unfold majorFirst at h
  simp only [Bool.and_eq_true] at h
  unfold majorIsProof; rw [ite_eq_left h.1]; rfl

/-- A literal the refusing conversion answers is within the limit. -/
theorem natMajorToCtor_bound {m : Nat} {y : Expr} (hst : natLitStored env = true)
    (h : natMajorToCtor cfg env (.lit (.natVal m)) = .ok y) : natSizeBytes m ≤ cfg.maxNatSize := by
  unfold natMajorToCtor at h
  by_cases hc : natSizeBytes m > cfg.maxNatSize
  · rw [ite_eq_left ⟨hst, hc⟩] at h; exact nomatch h
  · exact Nat.not_lt.mp hc

/-- `Nat.succ` of a literal the refusing conversion answers is within the limit. -/
theorem natMajorToCtor_succ_bound {n : Nat} {y : Expr} (hst : natLitStored env = true)
    (h : natMajorToCtor cfg env (.app (.const natSuccName []) (.lit (.natVal n))) = .ok y) :
    natSizeBytes (n + 1) ≤ cfg.maxNatSize := by
  unfold natMajorToCtor at h
  by_cases hc : natSizeBytes (n + 1) > cfg.maxNatSize
  · rw [ite_eq_left ⟨rfl, hst, hc⟩] at h; exact nomatch h
  · exact Nat.not_lt.mp hc

/-- **The literal field of a prepared major premise**, from the conversion having answered. -/
theorem _root_.ConLeche.SuccField.of_conv (hE : LoopEnv env) {w y : Expr} {l : Literal}
    (hn : natMajorToCtor cfg env w = .ok y) (ht : y = .app (.const natSuccName []) (.lit l)) :
    SuccField cfg eager env d (.lit l) := by
  have hy := natMajorToCtor_ok hn
  rw [ht] at hy
  unfold litToCtorIfNat at hy
  split at hy
  · rename_i m
    split at hy
    · rename_i hst
      unfold natLitToConstructor at hy
      split at hy
      · exact nomatch hy
      · injection hy with _ hy; injection hy with hy; subst hy
        exact .lit hE _ fun n hn' hst' => by
          injection hn' with hn'; subst hn'
          exact natMajorToCtor_bound hst' hn
    · exact nomatch hy
  · subst hy
    exact .lit hE _ fun n hn' hst' => by
      subst hn'
      exact natMajorToCtor_succ_bound hst' hn

/-- The field of what a `whnf` answer is as a constructor application, past the (refusing)
conversion of a literal. -/
theorem _root_.ConLeche.SuccField.of_lit (hE : LoopEnv env) {E x x' t : Expr}
    (h : whnf cfg eager env d E = .ok x) (hn : natMajorToCtor cfg env x = .ok x')
    (ht : x' = .app (.const natSuccName []) t) : SuccField cfg eager env d t := by
  have hx := natMajorToCtor_ok hn
  rw [ht] at hx
  unfold litToCtorIfNat at hx
  split at hx
  · rename_i m
    split at hx
    · rename_i hst
      unfold natLitToConstructor at hx
      split at hx
      · exact nomatch hx
      · injection hx with _ hx; subst hx
        refine .lit hE _ fun n hn' hst' => ?_
        injection hn' with hn'; subst hn'
        exact natMajorToCtor_bound hst' hn
    · exact nomatch hx
  · subst hx; exact .of_whnf hE h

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
    (h : isOpenCtor nv (.app (.const natSuccName []) t) = true) (hσ : Closing cfg eager env d nv σ)
    (hb : t.looseBVarsBounded σ.length = true)
    (hl : ∀ l, t = .lit l → SuccField cfg eager env d (.lit l)) :
    SuccField cfg eager env d ((unspec S t).instantiateLift σ) := by
  have : (∃ l, t = .lit l) ∨ ∃ i, t = .bvar i ∧ nv = some i := by
    unfold isOpenCtor at h
    rw [ite_eq_left (by simp [isNatSuccApp])] at h
    cases t with
    | lit l => exact .inl ⟨l, rfl⟩
    | bvar i => exact .inr ⟨i, rfl, by simpa using h⟩
    | _ => exact nomatch h
  rcases this with ⟨l, rfl⟩ | ⟨i, rfl, hi⟩
  · exact hl l rfl
  · simp only [looseBVarsBounded, decide_eq_true_eq] at hb
    have := hσ.nat i σ[i] hi (List.getElem?_eq_getElem hb)
    show SuccField cfg eager env d (instantiateLift (.bvar i) σ)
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
    (hg : majorFirst env rules = true ∨ isK = true ∨ major.isNatSuccApp = false)
    (hl : ∀ l d, major = .app (.const natSuccName []) (.lit l) →
      SuccField (.verified lim) eager env d (.lit l)) :
    PrepLe lim eager env nv n isK rules (unspec S major) (unspec S major) := by
  have hu := unspec_const hok hv.1
  have hct := (hv.unspec hok).1
  have hsucc : ∀ t, unspec S major = .app (.const natSuccName []) t →
      ∀ d σ, Closing (.verified lim) eager env d nv σ → (unspec S major).looseBVarsBounded σ.length = true →
        SuccField (.verified lim) eager env d (t.instantiateLift σ) := by
    intro t ht d σ hσ hb
    have hs := (hv.unspec hok).2
    rw [ht] at hs
    obtain ⟨t', rfl⟩ := isNatSuccApp_iff.mp (hs.symm.trans (by simp [isNatSuccApp]))
    rw [unspec_app (by trivial)] at ht hb
    injection ht with _ ht
    subst ht
    simp only [looseBVarsBounded, unspec, unspecL, mkAppN, Bool.true_and] at hb
    have hl2 : ∀ l, t' = .lit l → SuccField (.verified lim) eager env d (.lit l) :=
      fun l hl' => by subst hl'; exact hl l d rfl
    refine isOpenCtor_succ hE hO hσ ?_ hl2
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
      refine h₃ (majorIsProof_first hf) (by rw [hsσ, (hv.unspec hok).2, hs, hcσ]; rfl) x _ _
        (by rw [hMσ]; exact hx₁) hx₂ ?_
      rw [← hMσ]; exact majorToCtor_of_ctor hcσ
    · exact h₁ hcσ (by rw [hsσ, (hv.unspec hok).2]; simpa using hs)

theorem litToCtor_id {w : Expr} (h : ∀ k, w ≠ .lit (.natVal k)) : litToCtorIfNat env w = w := by
  unfold litToCtorIfNat
  split
  · exact absurd rfl (h _)
  · rfl

/-- A term with no specialised head that unfolds to a literal is the literal. -/
theorem eq_lit_of_unspec {w : Expr} {l : Literal} (hok : SpecOK S w 0)
    (hn : specNum? w.getAppFn = none) (h : unspec S w = .lit l) : w = .lit l := by
  have hu := unspec_spine hok hn
  have ha : (unspec S w).getAppArgs = [] := by rw [h]; rfl
  rw [hu, Expr.getAppArgs_mkAppN] at ha
  have hnil : w.getAppArgs = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp ha).2
  have hw : w = w.getAppFn := by
    have := Expr.mkAppN_getApp w; rw [hnil] at this; exact this.symm
  rw [hnil] at hu
  have hu' : unspec S w = unspec S w.getAppFn := hu
  rw [hu'] at h
  have hna : ∀ (e f a : Expr), e.getAppFn ≠ .app f a := by
    intro e; induction e with
    | app g b ihg _ => exact ihg
    | _ => intro f a h; cases h
  rw [hw]
  cases hx : w.getAppFn with
  | lit l' => rw [hx] at h hn; simp [unspec, unspecL, mkAppN] at h; rw [h]
  | fvar i ty => rw [hx] at h hn; simp [unspec, unspecL, hn, mkAppN] at h
  | app f a => exact absurd hx (hna w f a)
  | _ => rw [hx] at h; simp [unspec, unspecL, mkAppN] at h

/-- A constructor application other than `Nat.succ` passes the refusing conversion. -/
theorem natMajorToCtor_ctor_nsucc {e : Expr} (h : isCtorApp env e = true)
    (hs : e.isNatSuccApp = false) : natMajorToCtor cfg env e = .ok e := by
  unfold natMajorToCtor
  split
  · unfold isCtorApp at h; exact nomatch h
  · rename_i c n
    simp only [Expr.isNatSuccApp, beq_eq_false_iff_ne, ne_eq] at hs
    rw [ite_eq_right (fun hc => hs hc.1)]; rfl
  · rfl

/-- An open major premise head-normalised first. -/
theorem PrepLe.of_open_whnf (hE : LoopEnv env) {M w : Expr} (hok : SpecOK S w 0)
    (hle : OpenLe (.verified lim) eager env nv (· = 0) M (unspec S w)) (hf : majorFirst env rules = true)
    {cj : Name} {usj : List Level} {cvj : ConstantVal} {nP nF : Nat} {T : Name}
    (hv : (MajorView.ctor (litToCtorIfNat env w) cj usj cvj nP nF T).OK env)
    (hO : isOpenCtor nv (litToCtorIfNat env w) = true)
    (hnw : natMajorToCtor (.verified lim) env w = .ok (litToCtorIfNat env w)) :
    SpecOK S (litToCtorIfNat env w) 0 ∧
      PrepLe lim eager env nv n false rules M (unspec S (litToCtorIfNat env w)) := by
  have hn : specNum? w.getAppFn = none := by
    cases hw : w.getAppFn with
    | fvar i ty =>
      have := hv.1
      rw [litToCtor_id (fun k hk => by rw [hk] at hw; exact nomatch hw), hw] at this
      exact nomatch this
    | _ => rfl
  obtain ⟨hlit, hok'⟩ := litToCtor_unspec (env := env) hok hn
  have hP := PrepLe.of_open_ctor (n := n) (eager := eager) (isK := false) hv hok' hE hO (.inl hf)
    (fun l d h => .of_conv hE hnw h)
  refine ⟨hok', fun d hd => ?_, fun k hk => ?_, fun d σ hσ hd hb => ?_, fun hk hf t ht d σ hσ hd hb =>
    hP.succ hk hf t ht d σ hσ ?_ ?_⟩
  · rw [← hlit]; exact litToCtorIfNat_WScoped (hle.ws d hd)
  · rw [← hlit]; exact litToCtorIfNat_looseBVars (hle.bd k hk)
  rotate_left
  · rw [← hlit]; exact litToCtorIfNat_WScoped (hle.ws d hd)
  · rw [← hlit]; exact litToCtorIfNat_looseBVars (hle.bd _ hb)
  -- the answer of `whnf` at the instance
  suffices h : ∃ x, whnf (.verified lim) eager env d ((unspec S w).instantiateLift σ) = .ok x ∧
      goodAnswer env x = true ∧
      litToCtorIfNat env x = (unspec S (litToCtorIfNat env w)).instantiateLift σ ∧
      natMajorToCtor (.verified lim) env x = .ok ((unspec S (litToCtorIfNat env w)).instantiateLift σ) by
    obtain ⟨x, h₁, h₂, h₃, h₄⟩ := h
    have hM := hle.le d σ hσ hd hb [] (by simp [InstArgs]) rfl x h₁ h₂
    rw [← h₃]
    exact prepareMajor_first hE hf hM (by rw [h₃]; exact isCtorApp_instantiateLift (hv.unspec hok').1 σ)
      (by rw [h₃]; exact h₄)
  by_cases hl : ∃ k, w = .lit (.natVal k)
  · obtain ⟨k, rfl⟩ := hl
    have hcl : litToCtorIfNat env (.lit (.natVal k)) =
        (unspec S (litToCtorIfNat env (.lit (.natVal k)))).instantiateLift σ := by
      rw [← hlit]
      show litToCtorIfNat env (.lit (.natVal k)) = (litToCtorIfNat env (.lit (.natVal k))).instantiateLift σ
      rw [instantiateLift_eq_self (litToCtorIfNat_looseBVars rfl)]
    refine ⟨.lit (.natVal k), ?_, rfl, hcl, by rw [← hcl]; exact hnw⟩
    show whnf _ _ _ _ (.lit (.natVal k)) = _
    rw [whnf_unfold]; unfold whnfBody whnfStep; rw [whnfCore_def, whnfCore_unfold]; rfl
  · have hid := litToCtor_id (env := env) (w := w) (fun k hk => hl ⟨k, hk⟩)
    rw [hid] at hv hO hok' hP ⊢
    have hu := unspec_const hok hv.1
    by_cases hs : w.isNatSuccApp = true
    · obtain ⟨t, ht⟩ := isNatSuccApp_iff.mp ((hv.unspec hok).2.trans hs)
      obtain ⟨x, hx₁, hx₂⟩ := hP.succ rfl hf t ht d σ hσ (hle.ws d hd) (hle.bd _ hb)
      have hMσ : (unspec S w).instantiateLift σ =
          .app (.const natSuccName []) (t.instantiateLift σ) := by rw [ht]; rfl
      have hxm := natMajorToCtor_ok hx₂
      refine ⟨x, by rw [hMσ]; exact hx₁, ?_, by rw [← hxm, hMσ], by rw [hMσ]; exact hx₂⟩
      by_cases hx : ∃ k, x = .lit (.natVal k)
      · obtain ⟨k, rfl⟩ := hx; rfl
      · rw [litToCtor_id (fun k hk => hx ⟨k, hk⟩)] at hxm
        subst hxm
        have hcj : cj = natSuccName := by
          have := hu.1; rw [ht] at this; injection this with h _; exact h.symm
        exact goodAnswer_ctor rfl (hcj ▸ hv.2) (.inr (by decide))
    · have hcσ := isCtorApp_instantiateLift (hv.unspec hok).1 σ
      have hidσ : litToCtorIfNat env ((unspec S w).instantiateLift σ) = (unspec S w).instantiateLift σ :=
        litToCtorIfNat_of_ctor hcσ
      have hnsσ : ((unspec S w).instantiateLift σ).isNatSuccApp = false := by
        rw [isNatSuccApp_instantiateLift hu.1, (hv.unspec hok).2]; simpa using hs
      refine ⟨_, whnf_ctor hE hcσ hnsσ, ?_, hidσ, natMajorToCtor_ctor_nsucc hcσ hnsσ⟩
      · refine goodAnswer_ctor (getAppFn_instantiateLift hu.1 σ 0) hv.2 ?_
        have hna : isAppliedLit w = false := by
          unfold isOpenCtor at hO
          rw [ite_eq_right hs] at hO; simpa using hO
        rcases isAppliedLit_const hv.1 hna with h | h
        · left; rw [getAppArgs_instantiateLift hu.1, hu.2, h]; rfl
        · exact .inr h

/-- A view that the loop answers for a closed major premise. -/
theorem viewOK_closed {P : Expr → Prop} {v : MajorView} (hOK : v.OK env)
    (hok : SpecOK S v.expr 0) (h : v.isCtor = true → P (unspec S v.expr)) : ViewOK env S P v := by
  cases v with
  | ctor m => exact ⟨hOK, hok, h rfl⟩
  | stuck => trivial

/-- **The preparation of a major premise inside `whnf`'s loop.** -/
theorem prepareInLoop_run (henv : EnvWF env) (ih : SSimC (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀) {major : Expr} {v : MajorView} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : Hot s) (he : LTm s.loops.specs d major)
    (h : prepareInLoopI .verified (mkFEnv env) r₀ d n isK rules major s = .ok (v, s')) :
    LStep (.verified lim) eager env s s' ∧ ViewOK env s'.loops.specs
      (PrepLe lim eager env s.loops.natVar n isK rules (unspec s.loops.specs major)) v := by
  have hE := hs.loops.lits hh
  rw [prepareInLoopI.eq_def] at h
  simp only [headNormalisedFirst_eq] at h
  replace h := run_pure_bind.mp h
  have hvx := ctorViewC_expr (mkFEnv env) major
  cases hop : isOpen major with
  | true =>
    simp only [hop, ↓reduceIte] at h
    cases hvc : (ctorViewC (mkFEnv env) major).isCtor with
    | true =>
      obtain ⟨cj, usj, cvj, nP, nF, T, hv, hOK⟩ := ctorViewC_isCtor hvc
      simp only [hv, MajorView.isCtor, ↓reduceIte] at h
      split at h
      · rename_i hg
        obtain ⟨rfl, hr⟩ := openMajorView_run h
        refine ⟨.refl hs, ?_⟩
        rcases hr with rfl | ⟨rfl, hO⟩
        · trivial
        · refine ⟨hOK, he.ok, .of_open_ctor hOK he.ok hE hO ?_ ?_⟩
          rotate_left
          · intro l d hm
            rw [hm] at hop
            rw [isOpen_false.mpr (by simp [looseBVarsBounded])] at hop
            exact nomatch hop
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hg
          rcases hg with (hg | hg) | hg
          · exact .inl hg.2
          · exact .inr (.inl hg)
          · exact .inr (.inr hg)
      · obtain ⟨rfl, rfl⟩ := run_pure.mp h
        exact ⟨.refl hs, trivial⟩
    | false =>
      simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
        obtain ⟨rfl, hf⟩ := hf
        obtain ⟨w, s₁, h₁, h⟩ := run_bind.mp h
        obtain ⟨w', s₂, h₂, h⟩ := run_bind.mp h
        have hw := (il.inn hs hh he h₁).1
        obtain ⟨rfl, hnw⟩ := triple_iff_run.mp
          (litToCtorIfNatC_spec (cfg := .verified lim) (eager := eager) (env := env) hw.step.ok w)
          w' _ h₂
        obtain rfl := natMajorToCtor_ok hnw
        obtain ⟨rfl, hr⟩ := openMajorView_run h
        refine ⟨hw.step, ?_⟩
        rcases hr with rfl | ⟨rfl, hO⟩
        · trivial
        · cases hwc : (ctorViewC (mkFEnv env) (litToCtorIfNat env w)).isCtor with
          | false =>
            cases hv' : ctorViewC (mkFEnv env) (litToCtorIfNat env w) with
            | stuck => trivial
            | ctor => rw [hv'] at hwc; exact nomatch hwc
          | true =>
            obtain ⟨cj, usj, cvj, nP, nF, T, hv, hOK⟩ := ctorViewC_isCtor hwc
            rw [hv] at hO ⊢
            have hle := hw.memo.le
            rw [unspec_grow hw.step.le he.ok] at hle
            rw [hw.step.nv hh] at hO
            obtain ⟨h₁, h₂⟩ := PrepLe.of_open_whnf (n := n) (rules := rules) hE hw.memo.val hle hf hOK hO hnw
            exact ⟨hOK, h₁, h₂⟩
      · obtain ⟨rfl, rfl⟩ := run_pure.mp h
        refine ⟨.refl hs, ?_⟩
        cases hv : ctorViewC (mkFEnv env) major with
        | stuck => trivial
        | ctor => rw [hv] at hvc; exact nomatch hvc
  | false =>
    have hcl : (unspec s.loops.specs major).looseBVarsBounded 0 = true :=
      unspec_bounded hs.loops.outs he.ok (isOpen_false.mp hop)
    have hOK₀ := ctorViewC_OK (env := env) major
    simp only [hop, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · -- a constructor application already
      rename_i hg
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hvx] at hg
      obtain ⟨cj, usj, cvj, nP, nF, T, hv, hOK⟩ := ctorViewC_isCtor hg.1
      refine ⟨.refl hs, ?_⟩
      rw [hv]
      refine ⟨hOK, he.ok, .of_closed henv hcl he.ws ?_ ?_⟩
      · have hu := hOK.unspec he.ok
        cases isK with
        | true => unfold prepareMajor; rw [ite_eq_left rfl]; exact majorToCtor_of_ctor hu.1
        | false =>
          exact (prepareMajor_steps (majorToCtor_of_ctor hu.1)).1 hu.1
            (hu.2.trans (by simpa using hg.2))
      · intro hk hf t ht
        have hu := (hOK.unspec he.ok).2
        rw [ht] at hu
        have : major.isNatSuccApp = false := by
          rcases hg.2 with h | h
          · rw [hk] at h; exact nomatch h
          · exact h
        rw [this] at hu; simp [isNatSuccApp] at hu
    rename_i hng
    split at h
    · -- K
      rename_i hk
      subst hk
      obtain ⟨hst, hOK, hl, -, hp⟩ := rescueInLoop_run ih hs he h
      exact ⟨hst, viewOK_closed hOK hl.ok fun _ => .of_closed henv hcl he.ws
        (by unfold prepareMajor; rw [ite_eq_left rfl]; exact hp) (fun h => nomatch h)⟩
    rename_i hk
    obtain rfl : isK = false := by simpa using hk
    -- the rescue of the premise as it is
    obtain ⟨v₁, s₁, h₁, h⟩ := run_bind.mp h
    have key : LStep (.verified lim) eager env s s₁ ∧ v₁.OK env ∧ LTm s₁.loops.specs d v₁.expr ∧
        v₁.expr.looseBVarsBounded 0 = true ∧
        majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules
          (unspec s.loops.specs major) = .ok (unspec s₁.loops.specs v₁.expr) := by
      split at h₁
      · rename_i hg
        obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
        refine ⟨.refl hs, hOK₀, by rw [hvx]; exact he, by rw [hvx]; exact isOpen_false.mp hop, ?_⟩
        rw [hvx]
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hg
        rcases hg with hg | hg
        · obtain ⟨cj, usj, cvj, nP, nF, T, hv, hOK⟩ := ctorViewC_isCtor hg
          exact majorToCtor_of_ctor (hOK.unspec he.ok).1
        · exact majorToCtor_first hg.2
      · obtain ⟨hst, hOK, hl, hb, hp⟩ := rescueInLoop_run ih hs he h₁
        exact ⟨hst, hOK, hl, hb (isOpen_false.mp hop), hp⟩
    obtain ⟨hst₁, hOK₁, hl₁, hb₁, hp₁⟩ := key
    obtain ⟨p₁, p₂, p₃⟩ := prepareMajor_steps hp₁
    -- what a view is, unfolded
    have hview : ∀ {S : Array SpecRec} {v : MajorView}, v.OK env → SpecOK S v.expr 0 → v.isCtor = true →
        isCtorApp env (unspec S v.expr) = true ∧
          (unspec S v.expr).isNatSuccApp = v.expr.isNatSuccApp := by
      intro S v hOK hok hc
      cases v with
      | ctor m => exact hOK.unspec hok
      | stuck => exact nomatch hc
    split at h
    · -- a constructor application, not of `Nat.succ`
      rename_i hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      have hu := hview hOK₁ hl₁.ok hg.1
      refine ⟨hst₁, viewOK_closed hOK₁ hl₁.ok fun _ => .of_closed henv hcl he.ws
        (p₁ hu.1 (hu.2.trans hg.2)) fun _ _ t ht => ?_⟩
      have := hu.2.trans hg.2
      rw [ht] at this; simp [isNatSuccApp] at this
    rename_i hng₁
    obtain ⟨b, s₂, h₂, h⟩ := run_bind.mp h
    have key₂ : LStep (.verified lim) eager env s₁ s₂ ∧ majorIsProof (pureFns (.verified lim) eager env) env d rules
        (unspec s₁.loops.specs v₁.expr) = .ok b ∧ (b = true → majorFirst env rules = false) := by
      split at h₂
      · rename_i hf
        obtain ⟨rfl, rfl⟩ := run_pure.mp h₂
        simp only [Bool.and_eq_true] at hf
        exact ⟨.refl hst₁.ok, majorIsProof_first hf.2, fun h => nomatch h⟩
      · rename_i hf
        obtain ⟨out, s₃, h₃, h₂⟩ := run_bind.mp h₂
        obtain ⟨rfl, hs₃, ho⟩ := unspecM_run hst₁.ok hl₁.ok h₃
        obtain ⟨hst, -, hp⟩ := outsideM_run (Q := fun b => majorIsProof (pureFns (.verified lim) eager env) env d
            rules (unspec s₁.loops.specs v₁.expr) = .ok b) hs₃
          (fun s₁ v s₂ hs hr => run_spec (majorIsProofC_spec ih hs hl₁.ws) hr) h₂
        exact ⟨(LStep.of_out hs₃ ho).trans hst, hp, fun _ => by simpa using hf⟩
    obtain ⟨hst₂, hprf, hb⟩ := key₂
    have hst₁₂ := hst₁.trans hst₂
    have hun : unspec s₂.loops.specs v₁.expr = unspec s₁.loops.specs v₁.expr :=
      unspec_grow hst₂.le hl₁.ok
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact ⟨hst₁₂, viewOK_closed hOK₁ (hl₁.ok.grow hst₂.le) fun _ => .of_closed henv hcl he.ws
        (by rw [hun]; exact p₂ hprf) fun _ hf => by rw [hb rfl] at hf; exact nomatch hf⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w, s₃, h₃, h⟩ := run_bind.mp h
      obtain ⟨hw, hfin⟩ := il.inn hst₁₂.ok (hst₁₂.hot hh) (hl₁.grow hst₂.le) h₃
      have hst₃ := hst₁₂.trans hw.step
      split at h
      · rename_i ha
        obtain ⟨w', s₄, h₄, h⟩ := run_bind.mp h
        obtain ⟨hs₄, hnw⟩ := triple_iff_run.mp
          (litToCtorIfNatC_spec (cfg := .verified lim) (eager := eager) (env := env) hw.step.ok w)
          w' _ h₄
        obtain rfl := hs₄.symm
        obtain rfl := natMajorToCtor_ok hnw
        obtain ⟨hn, hg⟩ := isWhnfAnswer_good hw.memo.val ha
        have hcl₁ : (unspec s₁.loops.specs v₁.expr).looseBVarsBounded 0 = true := by
          rcases majorToCtor_inv hp₁ with h | ⟨-, h, -, -⟩
          · rw [h]; exact hcl
          · exact h
        have hle := hw.memo.le
        rw [unspec_grow (hst₂.trans hw.step).le hl₁.ok] at hle
        have hwl := hw.ltm (hl₁.grow hst₂.le)
        have hx : whnf (.verified lim) eager env d (unspec s₁.loops.specs v₁.expr) =
            .ok (unspec s₃.loops.specs w) :=
          hle.exact (A := (· = 0)) rfl hcl₁ hl₁.ws (whnf_answer hE hw.memo.val ha (hfin hb₁) hwl.ws) hg
        obtain ⟨hlit, hokl⟩ := litToCtor_unspec (env := env) hw.memo.val hn
        have hll : LTm s₃.loops.specs d (litToCtorIfNat env w) :=
          ⟨hokl, by rw [← hlit]; exact litToCtorIfNat_WScoped hwl.ws⟩
        have hng₂ : (isCtorApp env (unspec s₁.loops.specs v₁.expr) &&
            !(unspec s₁.loops.specs v₁.expr).isNatSuccApp) = false := by
          have hcu := isCtorApp_unspec hst₁.ok.loops hl₁.ok
          have hvc := MajorView.isCtor_of_OK hOK₁
          cases hc : v₁.isCtor with
          | false => rw [hcu, ← hvc, hc]; rfl
          | true =>
            rw [(hview hOK₁ hl₁.ok hc).2]
            simp only [hc, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hng₁
            rw [hng₁]; exact Bool.and_false _
        have hvx' := ctorViewC_expr (mkFEnv env) (litToCtorIfNat env w)
        have hOK' := ctorViewC_OK (env := env) (litToCtorIfNat env w)
        have done : ∀ {v : MajorView} {s' : CState}, LStep (.verified lim) eager env s₃ s' → v.OK env →
            SpecOK s'.loops.specs v.expr 0 →
            majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules
              (unspec s₃.loops.specs (litToCtorIfNat env w)) = .ok (unspec s'.loops.specs v.expr) →
            (majorFirst env rules = true →
              unspec s'.loops.specs v.expr = unspec s₃.loops.specs (litToCtorIfNat env w)) →
            LStep (.verified lim) eager env s s' ∧ ViewOK env s'.loops.specs
              (PrepLe lim eager env s.loops.natVar n false rules (unspec s.loops.specs major)) v := by
          intro v s' hst hOK hok hm hfst
          refine ⟨hst₃.trans hst, viewOK_closed hOK hok fun _ => .of_closed henv hcl he.ws
            (p₃ hprf hng₂ _ _ hx (by rw [hlit]; exact hm)) fun _ hf t ht => ?_⟩
          rw [hfst hf, ← hlit] at ht
          exact .of_lit hE hx ht
        replace h := run_pure_bind.mp h
        split at h
        · rename_i hg'
          obtain ⟨rfl, rfl⟩ := run_pure.mp h
          refine done (.refl hw.step.ok) hOK' (by rw [hvx']; exact hokl) ?_ (fun _ => by rw [hvx'])
          rw [hvx']
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hg'
          rcases hg' with hg' | hg'
          · obtain ⟨cj, usj, cvj, nP, nF, T, hv, hOK⟩ := ctorViewC_isCtor hg'
            exact majorToCtor_of_ctor (hOK.unspec hokl).1
          · exact majorToCtor_first hg'.2
        · rename_i hg'
          obtain ⟨hst, hOK, hl, -, hp⟩ := rescueInLoop_run ih hw.step.ok hll h
          exact done hst hOK hl.ok hp fun hf => absurd (by simp [hf]) hg'
      · obtain ⟨rfl, rfl⟩ := run_pure.mp h
        exact ⟨hst₃, trivial⟩

end ConLeche.Cached
