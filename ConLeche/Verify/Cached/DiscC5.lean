module

public import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.Cached.Admissible
public import ConLeche.Verify.LazyLoop

public section

/-!
# Cached body walks, part 5: definitional equality (task #163)

The simulation walks for the definitional-equality pieces
(`quickDefEqI`, `defeqOffsetI`, `tryUnfoldProjAppI`, `lazyDeltaStepI`,
the two lazy-delta loops, `defeqProjPairI`, `defeqStuckI`), `defeqLazyI`
and `defeqBodyI` (`ConLeche/Cached/CoreC.lean`).

Every walk is a `Std.WP` triple proved by `vcgen` and `grind`
(`ConLeche/Verify/Cached/Grind.lean`).  The two-sided dispatches
(`defeqStuck`, `quickDefEq`, `defeqProjPair`) reach `grind` as the pure
side's own per-arm equation lemmas, the fall-through one conditional:
`vcgen` splits the cached `match` and `grind` discharges the
fall-through premises from the arm's hypotheses.

The walks with continuations past a `match` (the binder telescope's step,
the lazy-delta loop, `defeqLazy`, the constructor shortcut of `defeqBody`)
have them named on both sides
(`bindersStepI`/`bindersStepP`, `ldr…I`/`ldr…P`, `body…I`/`body…P`,
`ctor…I`/`ctor…P`), each
block its own triple: a `fun` holding a `match` reaches `grind` as a
lambda it compares by splitting, and the do-notation's matchers are
shared between such lambdas.  The loops' induction hypotheses are named
predicates (`BindersSpec`, `LazySpec`, `LazyProjSpec`), atoms in `grind`'s
context rather than `∀`-facts it instantiates at every state in sight.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche.Expr Std.WP
open scoped Lean.Order
open Lean.Order (admissible_pi admissible_pi_apply)

variable {cfg : CoreConfig} {eager : Bool}

/-! ## The defeq family's vocabulary

The pairs its loops hand on as named scope predicates (`OptLamPairWS`,
`StepPairWS`, `LazyPairWS`), and the head readers' cached twins as
equations. -/

section Vocabulary

variable {env : Env}

/-- Both sides of a pair of binders, opened over the accumulator `vs`
(the domains at the cursor, the bodies one deeper), well scoped where
present. -/
@[expose] def OptBinderPairWS (d : Nat) (vs : List Expr) :
    Option (Expr × Expr × Expr × Expr) → Prop
  | none => True
  | some q =>
    Expr.WScoped d (q.1.instantiateList vs) ∧ Expr.WScoped d (q.2.1.instantiateList vs 1) ∧
      Expr.WScoped d (q.2.2.1.instantiateList vs) ∧ Expr.WScoped d (q.2.2.2.instantiateList vs 1)

@[conleche_grind =] theorem OptBinderPairWS.some_eq (d : Nat) (vs : List Expr)
    (q : Expr × Expr × Expr × Expr) :
    OptBinderPairWS d vs (some q) = (Expr.WScoped d (q.1.instantiateList vs) ∧
      Expr.WScoped d (q.2.1.instantiateList vs 1) ∧ Expr.WScoped d (q.2.2.1.instantiateList vs) ∧
      Expr.WScoped d (q.2.2.2.instantiateList vs 1)) := rfl

theorem wscoped_binderPair? {d : Nat} {lam : Bool} {b₁ b₂ : Expr} {vs : List Expr}
    (h₁ : Expr.WScoped d (b₁.instantiateList vs)) (h₂ : Expr.WScoped d (b₂.instantiateList vs)) :
    OptBinderPairWS d vs (Expr.binderPair? lam b₁ b₂) := by
  cases h : Expr.binderPair? lam b₁ b₂ with
  | none => trivial
  | some q =>
    obtain ⟨t₁, c₁, t₂, c₂⟩ := q
    obtain ⟨rfl, rfl⟩ := Expr.binderPair?_some h
    cases lam <;>
      simp only [Expr.binderOf, instList_lam_eq, instList_forallE_eq, Expr.WScoped] at h₁ h₂ <;>
      exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
grind_pattern [conleche_grind] wscoped_binderPair? =>
  Expr.WScoped d (b₁.instantiateList vs), Expr.WScoped d (b₂.instantiateList vs),
    Expr.binderPair? lam b₁ b₂

theorem wscoped_natPred? {d : Nat} {e : Expr} (h : Expr.WScoped d e) : OptWS d e.natPred? := by
  cases hp : e.natPred? with
  | none => trivial
  | some x => exact natPred?_WScoped hp h
grind_pattern [conleche_grind] wscoped_natPred? => Expr.WScoped d e, e.natPred?

/-- A lazy-delta step's handed-on pair is well scoped. -/
@[expose] def StepPairWS (d : Nat) : DeltaStep → Prop
  | .cont a b => Expr.WScoped d a ∧ Expr.WScoped d b
  | _ => True

@[conleche_grind =] theorem StepPairWS.cont_eq (d : Nat) (a b : Expr) :
    StepPairWS d (.cont a b) = (Expr.WScoped d a ∧ Expr.WScoped d b) := rfl
@[conleche_grind =] theorem StepPairWS.eq_eq (d : Nat) : StepPairWS d .eq = True := rfl
@[conleche_grind =] theorem StepPairWS.diff_eq (d : Nat) : StepPairWS d .diff = True := rfl
@[conleche_grind =] theorem StepPairWS.unknown_eq (d : Nat) : StepPairWS d .unknown = True := rfl

/-- The lazy-delta loop's stuck pair is well scoped. -/
@[expose] def LazyPairWS (d : Nat) : LazyRes → Prop
  | .unknown a b => Expr.WScoped d a ∧ Expr.WScoped d b
  | .verdict _ => True

@[conleche_grind =] theorem LazyPairWS.unknown_eq (d : Nat) (a b : Expr) :
    LazyPairWS d (.unknown a b) = (Expr.WScoped d a ∧ Expr.WScoped d b) := rfl
@[conleche_grind =] theorem LazyPairWS.verdict_eq (d : Nat) (v : Bool) :
    LazyPairWS d (.verdict v) = True := rfl

@[conleche_grind =] theorem unfoldableHeadC_eq (env : Env) (e : Expr) :
    unfoldableHeadC (mkFEnv env) e = unfoldableHead env e := unfoldableHeadC_spec

/-- The old string-literal rule's expansion (task #662) through the index. -/
@[conleche_grind =] theorem strOfListExpandF_mkFEnv (env : Env) (a b : Expr) :
    strOfListExpandF (mkFEnv env) a b = strOfListExpand env a b := by
  rw [strOfListExpandF_eq]

@[conleche_grind =] theorem headHintC_eq (env : Env) (e : Expr) :
    headHintC (mkFEnv env) e = headHint env e := headHintC_spec

@[conleche_grind =] theorem sameConstHeadsC_eq (a b : Expr) :
    sameConstHeadsC a b = sameConstHeads a b := sameConstHeadsC_spec

/-- The constructor shortcut's target reads the same store on both sides
(the spine's length counted, not listed). -/
theorem ctorTargetC_eq (env : Env) (e : Expr) :
    ctorTargetC (mkFEnv env) e = ctorTarget env e := by
  unfold ctorTargetC ctorTarget
  rw [iotaNumArgs_eq_length]
  cases e.hasFvar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    generalize Expr.getAppFn e = h
    cases h <;> try rfl
    rename_i c us
    simp only [mkFEnv_find?]
    generalize env.find? c = ci
    rcases ci with _ | ci <;> rfl
  · rfl

/-- The constructor shortcut's gate reads the same store on both sides. -/
@[conleche_grind =] theorem ctorTargetForC_eq (env : Env) (eager : Bool) (o e : Expr) :
    ctorTargetForC (mkFEnv env) eager o e = ctorTargetFor env eager o e := by
  unfold ctorTargetForC ctorTargetFor
  rw [ctorTargetC_eq]

/-- A normal form's head against a constructor reads the same store on
both sides. -/
@[conleche_grind =] theorem ctorHeadAgainstC_eq (env : Env) (c : Name) (w : Expr) :
    ctorHeadAgainstC (mkFEnv env) c w = ctorHeadAgainst env c w := by
  unfold ctorHeadAgainstC ctorHeadAgainst
  generalize Expr.getAppFn w = h
  cases h <;> try rfl
  rename_i d us
  dsimp only
  split <;> try rfl
  simp only [mkFEnv_find?]
  generalize env.find? d = ci
  rcases ci with _ | ci <;> rfl

end Vocabulary

section Walks

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- The innermost level of the binder-telescope comparison: the
opened bodies, then (for λs at the verified mode) their full-grade
types. -/
theorem defeqBindersInnerC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {lam : Bool}
    {d : Nat}
    {b₁ b₂ : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (h1 : Expr.WScoped (d + 1) b₁)
    (h2 : Expr.WScoped (d + 1) b₂)
    (hG : Tot → Answers (defeqBindersInner (.verified lim) G lam d b₁ b₂)) :
    ⦃fun s => s = s₀⦄ defeqBindersInnerI .verified r₀ lam d b₁ b₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      defeqBindersInner (.verified lim) G lam d b₁ b₂ = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqBindersInner] =>
    vcgen [defeqBindersInnerI.eq_def, ih.defeq, ih.infer] <;> finish

/-- One level's domain comparison. -/
theorem defeqDomainC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat}
    {fvs : Array Expr}
    {ty₁ ty₂ dom₂ : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀)
    (h1 : Expr.WScoped d (ty₁.instantiateList fvs.toList.reverse)) (h2 : Expr.WScoped d dom₂)
    (hG : Tot → Answers ((defeqDomain G d fvs.toList.reverse ty₁ ty₂ dom₂))) :
    ⦃fun s => s = s₀⦄ defeqDomainI r₀ d fvs ty₁ ty₂ dom₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      (defeqDomain G d fvs.toList.reverse ty₁ ty₂ dom₂) = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqDomain] =>
    vcgen [defeqDomainI.eq_def, instListRevM_eq, ih.defeq] <;> finish

/-- The cached innermost level on the bulk-opened bodies (the leaf of
`defeqBindersI`). -/
@[expose] def bindersLeafI (mode : CheckMode) (r₀ : CoreFnsC) (lam : Bool) (d : Nat)
    (fvs : Array Expr) (b₁ b₂ : Expr) : CheckCM Bool := do
  let o₁ ← instListRevM b₁ fvs
  let o₂ ← instListRevM b₂ fvs
  defeqBindersInnerI mode r₀ lam d o₁ o₂

/-- The cached binder-telescope comparison past the domains. -/
@[expose] def bindersStepI (mode : CheckMode) (r₀ : CoreFnsC) (lam : Bool) (n d : Nat)
    (fvs : Array Expr) (b₁ b₂ : Expr) : CheckCM Bool :=
  match Expr.binderPair? lam b₁ b₂ with
  | some q => defeqBindersI mode r₀ lam n (d + 1) fvs q.1 q.2.1 q.2.2.1 q.2.2.2
  | none => bindersLeafI mode r₀ lam d fvs b₁ b₂

theorem defeqBindersI_zero (r₀ : CoreFnsC) (lam : Bool) (d : Nat) (fvs : Array Expr)
    (ty₁ body₁ ty₂ body₂ : Expr) :
    defeqBindersI .verified r₀ lam 0 d fvs ty₁ body₁ ty₂ body₂ = (do
      let dom₂ ← instListRevM ty₂ fvs
      unless ← defeqDomainI r₀ d fvs ty₁ ty₂ dom₂ do return false
      let fvs' ← pure (fvs.push (Expr.fvar d dom₂))
      bindersLeafI .verified r₀ lam d fvs' body₁ body₂ : CheckCM Bool) := by
  rw [defeqBindersI.eq_def]; rfl

/-- `defeqBindersI`'s step (its recursion sits under the binds, past the
`binderPair?` match). -/
theorem defeqBindersI_succ (r₀ : CoreFnsC) (lam : Bool) (n d : Nat) (fvs : Array Expr)
    (ty₁ body₁ ty₂ body₂ : Expr) :
    defeqBindersI .verified r₀ lam (n + 1) d fvs ty₁ body₁ ty₂ body₂ = (do
      let dom₂ ← instListRevM ty₂ fvs
      unless ← defeqDomainI r₀ d fvs ty₁ ty₂ dom₂ do return false
      let fvs' ← pure (fvs.push (Expr.fvar d dom₂))
      bindersStepI .verified r₀ lam n d fvs' body₁ body₂ : CheckCM Bool) := by
  rw [defeqBindersI.eq_def]
  refine congrArg (instListRevM ty₂ fvs >>= ·) (funext fun dom₂ => ?_)
  refine congrArg (defeqDomainI r₀ d fvs ty₁ ty₂ dom₂ >>= ·) (funext fun x => ?_)
  cases x
  · rfl
  · refine congrArg (pure (fvs.push (Expr.fvar d dom₂)) >>= ·) (funext fun fvs' => ?_)
    unfold bindersStepI
    cases Expr.binderPair? lam body₁ body₂ with
    | none => rfl
    | some q => rfl

section PureBinders
variable (r : CoreFns)

/-- The pure innermost level on the bulk-opened bodies. -/
@[expose] def bindersLeafP (cfg : CoreConfig) (lam : Bool) (d : Nat) (fvs : List Expr)
    (b₁ b₂ : Expr) : CheckM Bool :=
  defeqBindersInner cfg r lam d (b₁.instantiateList fvs) (b₂.instantiateList fvs)

/-- The pure binder-telescope comparison past the domains. -/
@[expose] def bindersStepP (cfg : CoreConfig) (lam : Bool) (n d : Nat) (fvs : List Expr)
    (b₁ b₂ : Expr) : CheckM Bool :=
  match Expr.binderPair? lam b₁ b₂ with
  | some q => defeqBinders cfg r lam n (d + 1) fvs q.1 q.2.1 q.2.2.1 q.2.2.2
  | none => bindersLeafP r cfg lam d fvs b₁ b₂

theorem defeqBinders_zero (lam : Bool) (d : Nat) (fvs : List Expr) (ty₁ body₁ ty₂ body₂ : Expr) :
    defeqBinders (.verified lim) r lam 0 d fvs ty₁ body₁ ty₂ body₂ = (do
      unless ← defeqDomain r d fvs ty₁ ty₂ (ty₂.instantiateList fvs) do return false
      bindersLeafP r (.verified lim) lam d (.fvar d (ty₂.instantiateList fvs) :: fvs) body₁ body₂ : CheckM Bool) := by
  rw [defeqBinders.eq_def]
  rfl

theorem defeqBinders_succ (lam : Bool) (n d : Nat) (fvs : List Expr)
    (ty₁ body₁ ty₂ body₂ : Expr) :
    defeqBinders (.verified lim) r lam (n + 1) d fvs ty₁ body₁ ty₂ body₂ = (do
      unless ← defeqDomain r d fvs ty₁ ty₂ (ty₂.instantiateList fvs) do return false
      bindersStepP r (.verified lim) lam n d (.fvar d (ty₂.instantiateList fvs) :: fvs) body₁ body₂ : CheckM Bool) := by
  rw [defeqBinders.eq_def]
  refine congrArg (defeqDomain r d fvs ty₁ ty₂ (ty₂.instantiateList fvs) >>= ·)
    (funext fun x => ?_)
  cases x
  · rfl
  · dsimp only
    unfold bindersStepP
    cases Expr.binderPair? lam body₁ body₂ with
    | none => rfl
    | some q => rfl

end PureBinders

/-- The binder-telescope comparison at descent budget `n` simulates its pure
original (a named predicate, so that the induction hypothesis is an
atom in `grind`'s context).  The scope facts are the level's parts
opened over the accumulator. -/
@[expose] def BindersSpec (Tot : Prop) (lim : Nat) (eager : Bool) (env : Env) (G : CoreFns)
    (r₀ : CoreFnsC) (n : Nat) : Prop :=
  ∀ {lam : Bool} {d : Nat} {fvs : Array Expr} {ty₁ body₁ ty₂ body₂ : Expr} {s₀ : CState},
    CSOK (.verified lim) eager env s₀ →
    Expr.WScoped d (ty₁.instantiateList fvs.toList.reverse) →
    Expr.WScoped d (body₁.instantiateList fvs.toList.reverse 1) →
    Expr.WScoped d (ty₂.instantiateList fvs.toList.reverse) →
    Expr.WScoped d (body₂.instantiateList fvs.toList.reverse 1) →
    (Tot → Answers (defeqBinders (.verified lim) G lam n d fvs.toList.reverse
      ty₁ body₁ ty₂ body₂)) →
    ⦃fun s => s = s₀⦄
      defeqBindersI .verified r₀ lam n d fvs ty₁ body₁ ty₂ body₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      defeqBinders (.verified lim) G lam n d fvs.toList.reverse
        ty₁ body₁ ty₂ body₂ = .ok v; FailsOnly Tot⦄

theorem BindersSpec.triple {n : Nat} (h : BindersSpec Tot lim eager env G r₀ n) {lam : Bool}
    {d : Nat} {fvs : Array Expr} {ty₁ body₁ ty₂ body₂ : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀)
    (h1 : Expr.WScoped d (ty₁.instantiateList fvs.toList.reverse))
    (h2 : Expr.WScoped d (body₁.instantiateList fvs.toList.reverse 1))
    (h3 : Expr.WScoped d (ty₂.instantiateList fvs.toList.reverse))
    (h4 : Expr.WScoped d (body₂.instantiateList fvs.toList.reverse 1))
    (hG : Tot → Answers (defeqBinders (.verified lim) G lam n d fvs.toList.reverse
      ty₁ body₁ ty₂ body₂)) :
    ⦃fun s => s = s₀⦄
      defeqBindersI .verified r₀ lam n d fvs ty₁ body₁ ty₂ body₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      defeqBinders (.verified lim) G lam n d fvs.toList.reverse
        ty₁ body₁ ty₂ body₂ = .ok v; FailsOnly Tot⦄ :=
  h hs h1 h2 h3 h4 hG

theorem bindersLeafC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {lam : Bool} {d : Nat}
    {fvs : Array Expr}
    {b₁ b₂ : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀)
    (h1 : Expr.WScoped (d + 1) (b₁.instantiateList fvs.toList.reverse))
    (h2 : Expr.WScoped (d + 1) (b₂.instantiateList fvs.toList.reverse))
    (hG : Tot → Answers (bindersLeafP G (.verified lim) lam d fvs.toList.reverse b₁ b₂)) :
    ⦃fun s => s = s₀⦄ bindersLeafI .verified r₀ lam d fvs b₁ b₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bindersLeafP G (.verified lim) lam d fvs.toList.reverse b₁ b₂ = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, bindersLeafP] =>
    vcgen [bindersLeafI, instListRevM_eq, defeqBindersInnerC_spec ih] <;> finish

theorem bindersStepC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {n : Nat}
    (hn : BindersSpec Tot lim eager env G r₀ n) {lam : Bool} {d : Nat} {fvs : Array Expr}
    {b₁ b₂ : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀)
    (h1 : Expr.WScoped (d + 1) (b₁.instantiateList fvs.toList.reverse))
    (h2 : Expr.WScoped (d + 1) (b₂.instantiateList fvs.toList.reverse))
    (hG : Tot → Answers (bindersStepP G (.verified lim) lam n d fvs.toList.reverse b₁ b₂)) :
    ⦃fun s => s = s₀⦄ bindersStepI .verified r₀ lam n d fvs b₁ b₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bindersStepP G (.verified lim) lam n d fvs.toList.reverse b₁ b₂ = .ok v;
      FailsOnly Tot⦄ := by
  sym only [conleche_grind, bindersStepP] =>
    vcgen [bindersStepI, bindersLeafC_spec ih, hn.triple] <;> finish

/-- By induction on the descent budget. -/
theorem bindersSpec_all (ih : SSimC Tot (.verified lim) eager env G r₀) (fuel : Nat) :
    BindersSpec Tot lim eager env G r₀ fuel := by
  induction fuel with
  | zero =>
    intro lam d fvs ty₁ body₁ ty₂ body₂ s₀ hs _ _ _ _ _
    sym only [conleche_grind, defeqBinders_zero] =>
      vcgen [defeqBindersI_zero, instListRevM_eq, defeqDomainC_spec ih, bindersLeafC_spec ih] <;>
        finish
  | succ n ihn =>
    intro lam d fvs ty₁ body₁ ty₂ body₂ s₀ hs _ _ _ _ _
    sym only [conleche_grind, defeqBinders_succ] =>
      vcgen [defeqBindersI_succ, instListRevM_eq, defeqDomainC_spec ih, bindersStepC_spec ih ihn]
        <;> finish

/-- The binder-telescope comparison simulates its pure original. -/
theorem defeqBindersC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (fuel : Nat) {lam : Bool}
    {d : Nat}
    {ty₁ body₁ ty₂ body₂ : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀)
    (h1 : Expr.WScoped d ty₁) (h2 : Expr.WScoped d body₁) (h3 : Expr.WScoped d ty₂)
    (h4 : Expr.WScoped d body₂)
    (hG : Tot → Answers (defeqBinders (.verified lim) G lam fuel d [] ty₁ body₁ ty₂ body₂)) :
    ⦃fun s => s = s₀⦄
      defeqBindersI .verified r₀ lam fuel d #[] ty₁ body₁ ty₂ body₂
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      defeqBinders (.verified lim) G lam fuel d [] ty₁ body₁ ty₂ body₂ = .ok v;
      FailsOnly Tot⦄ := by
  have h := BindersSpec.triple (bindersSpec_all ih fuel) (lam := lam) (fvs := #[]) hs
    (by rw [toListRev_empty, Expr.instantiateList_nil]; exact h1)
    (by rw [toListRev_empty, Expr.instantiateList_nil]; exact h2)
    (by rw [toListRev_empty, Expr.instantiateList_nil]; exact h3)
    (by rw [toListRev_empty, Expr.instantiateList_nil]; exact h4)
    (by rw [toListRev_empty]; exact hG)
  rwa [toListRev_empty] at h

/-- The syntactic fast path of `quickDefEq` (the arms' equations carry
it inside their `if`). -/
theorem quickDefEq_self (r : CoreFns) {d : Nat} {a b : Expr} (h : a = b) :
    quickDefEq (.verified lim) r d a b = pure (some true) := by
  subst h; simp [quickDefEq]
grind_pattern [conleche_grind] quickDefEq_self => quickDefEq (.verified lim) r d a b

/-- The easy cases simulate their specification. -/
theorem quickDefEqC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat} {a b : Expr}
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (quickDefEq (.verified lim) G d a b)) :
    ⦃fun s => s = s₀⦄ quickDefEqI .verified r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ quickDefEq (.verified lim) G d a b =
        .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, quickDefEq] =>
    vcgen [quickDefEqI.eq_def, isEquivLM_spec (env := env), defeqBindersC_spec ih bindersFuel] <;>
      finish

/-- Offsets simulate their specification. -/
theorem defeqOffsetC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat} {a b : Expr}
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqOffset G d a b)) :
    ⦃fun s => s = s₀⦄ defeqOffsetI r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ defeqOffset G d a b = .ok v; FailsOnly Tot⦄
        := by
  sym only [conleche_grind, defeqOffset] =>
    vcgen [defeqOffsetI.eq_def, ih.defeq] <;> finish

/-- `try_unfold_proj_app` simulates its specification. -/
theorem tryUnfoldProjAppC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat} {e : Expr}
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers (tryUnfoldProjApp G d e)) :
    ⦃fun s => s = s₀⦄ tryUnfoldProjAppI r₀ d e
    ⦃fun o s' => CSOK (.verified lim) eager env s' ∧ tryUnfoldProjApp G d e = .ok o ∧
      OptWS d o; FailsOnly Tot⦄ := by
  sym only [conleche_grind, tryUnfoldProjApp] =>
    vcgen [tryUnfoldProjAppI.eq_def, ih.whnfCoreFull, ih.whnfCoreCheap] <;> finish

/-- The end of a step simulates its specification. -/
theorem deltaQuickC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat} {a b : Expr}
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (deltaQuick (.verified lim) G d a b)) :
    ⦃fun s => s = s₀⦄ deltaQuickI .verified r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ deltaQuick (.verified lim) G d a b = .ok v
        ∧
      StepPairWS d v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, deltaQuick] =>
    vcgen [deltaQuickI.eq_def, quickDefEqC_spec ih] <;> finish

/-- One lazy-delta step simulates its specification. -/
theorem lazyDeltaStepC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec Tot G)
    (henv : EnvWF env)
    {d : Nat} {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (lazyDeltaStep (.verified lim) G env d a b)) :
    ⦃fun s => s = s₀⦄ lazyDeltaStepI .verified (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ lazyDeltaStep (.verified lim) G env d
        a b = .ok v ∧
      StepPairWS d v; FailsOnly Tot⦄ := by
  by_cases Tot <;>
  sym only [conleche_grind, lazyDeltaStep, → unfoldedBeta_wscoped henv, hgood.beta,
      strOfListExpand_WScoped (d := d)] =>
    vcgen [lazyDeltaStepI.eq_def, tryUnfoldProjAppC_spec ih, deltaQuickC_spec ih,
      ih.whnfCoreFull, ih.whnfCoreCheap, unfoldDefinitionC_spec (env := env),
      defeqSpineC_spec ih] <;> finish

/-- What the lazy-delta loop is to satisfy, of the functions `k` and `f` in the place of the pure
and the cached loop (a named predicate, so that the induction hypothesis is an atom in
`grind`'s context). -/
@[expose] def LazySpec (Tot : Prop) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat)
    (k : Expr → Expr → CheckM LazyRes) (f : Expr → Expr → CheckCM LazyRes) : Prop :=
  ∀ a b {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d a → Expr.WScoped d b →
    (Tot → Answers (k a b)) →
    ⦃fun s => s = s₀⦄ f a b
    ⦃fun v s' => CSOK cfg eager env s' ∧
      k a b = .ok v ∧ LazyPairWS d v; FailsOnly Tot⦄

theorem LazySpec.triple {d : Nat} {k : Expr → Expr → CheckM LazyRes}
    {f : Expr → Expr → CheckCM LazyRes}
    (h : LazySpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (k a b)) :
    ⦃fun s => s = s₀⦄ f a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      k a b = .ok v ∧ LazyPairWS d v;
      FailsOnly Tot⦄ :=
  h a b hs hwa hwb hG

/-! The cached loop's continuations, named as the pure ones are, each
block its own triple (one short bind chain each). -/

/-- Past the step (cached). -/
@[expose] def ldrStepI (f : Expr → Expr → CheckCM LazyRes)
    (a b : Expr) : DeltaStep → CheckCM LazyRes
  | .cont a' b' => f a' b'
  | .eq => pure (.verdict true)
  | .diff => pure (.verdict false)
  | .unknown => pure (.unknown a b)

/-- Past the right literal acceleration (cached). -/
@[expose] def ldrNatBI (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC)
    (f : Expr → Expr → CheckCM LazyRes) (depth : Nat)
    (a b : Expr) : Option Expr → CheckCM LazyRes
  | some b₂ => do
    let v ← r₀.defeq depth a b₂
    pure (.verdict v)
  | none => lazyDeltaStepI mode fe r₀ depth a b >>= ldrStepI f a b

/-- Past the left literal acceleration (cached). -/
@[expose] def ldrNatAI (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC)
    (f : Expr → Expr → CheckCM LazyRes) (depth : Nat)
    (a b : Expr) (fold : Bool) : Option Expr → CheckCM LazyRes
  | some a₂ => do
    let v ← r₀.defeq depth a₂ b
    pure (.verdict v)
  | none =>
    (if fold then reduceNatI fe r₀ .full depth b else pure none) >>= ldrNatBI mode fe r₀ f depth a b

/-- Past the offset check (cached). -/
@[expose] def ldrOffI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC)
    (f : Expr → Expr → CheckCM LazyRes) (depth : Nat)
    (a b : Expr) : Option Bool → CheckCM LazyRes
  | some v => pure (.verdict v)
  | none => do
    let fold ← pure (eager || (!Expr.hasFvar a && !Expr.hasFvar b))
    (if fold then reduceNatI fe r₀ .full depth a else pure none) >>= ldrNatAI mode fe r₀ f depth a b
        fold

theorem ldrStepC_spec {d : Nat} {k : Expr → Expr → CheckM LazyRes}
    {f : Expr → Expr → CheckCM LazyRes}
    (hn : LazySpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) (st : DeltaStep)
    (hst : StepPairWS d st)
    (hG : Tot → Answers (ldrStepP k a b st)) :
    ⦃fun s => s = s₀⦄ ldrStepI f a
        b st
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ldrStepP k a b st = .ok v ∧ LazyPairWS d v;
      FailsOnly Tot⦄ := by
  sym only [conleche_grind, ldrStepP] =>
    vcgen [ldrStepI, hn.triple] <;> finish

theorem ldrNatBC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec Tot G)
    (henv : EnvWF env) {d : Nat}
    {k : Expr → Expr → CheckM LazyRes}
    {f : Expr → Expr → CheckCM LazyRes}
    (hn : LazySpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) (o : Option Expr) (ho : OptWS d o)
    (hG : Tot → Answers (ldrNatBP G env d (.verified lim) k a b o)) :
    ⦃fun s => s = s₀⦄ ldrNatBI .verified (mkFEnv env) r₀ f d a
        b o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ldrNatBP G env d (.verified lim)
        k a b o = .ok v ∧ LazyPairWS d v; FailsOnly Tot⦄ :=
          by
  sym only [conleche_grind, ldrNatBP] =>
    vcgen [ldrNatBI, ih.defeq, lazyDeltaStepC_spec ih hgood henv, ldrStepC_spec hn] <;> finish

theorem ldrNatAC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec Tot G)
    (henv : EnvWF env) {d : Nat}
    {k : Expr → Expr → CheckM LazyRes}
    {f : Expr → Expr → CheckCM LazyRes}
    (hn : LazySpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) (o : Option Expr) (ho : OptWS d o)
    (hG : Tot → Answers (ldrNatAP G env d (.verified lim) eager k a b o)) :
    ⦃fun s => s = s₀⦄ ldrNatAI .verified (mkFEnv env) r₀ f d a b
      (eager || (!Expr.hasFvar a && !Expr.hasFvar b)) o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ldrNatAP G env d (.verified lim) eager
        k a b o = .ok v ∧ LazyPairWS d v; FailsOnly Tot⦄ :=
          by
  sym only [conleche_grind, ldrNatAP] =>
    vcgen [ldrNatAI, ih.defeq, reduceNatC_spec ih, ldrNatBC_spec ih hgood henv hn] <;> finish

theorem ldrOffC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec Tot G)
    (henv : EnvWF env) {d : Nat}
    {k : Expr → Expr → CheckM LazyRes}
    {f : Expr → Expr → CheckCM LazyRes}
    (hn : LazySpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) (o : Option Bool)
    (hG : Tot → Answers (ldrOffP G env d (.verified lim) eager k a b o)) :
    ⦃fun s => s = s₀⦄ ldrOffI .verified (mkFEnv env) eager r₀ f d a b
        o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ldrOffP G env d (.verified lim) eager
        k a b o = .ok v ∧ LazyPairWS d v; FailsOnly Tot⦄ :=
          by
  sym only [conleche_grind, ldrOffP] =>
    vcgen [ldrOffI, reduceNatC_spec ih, ldrNatAC_spec ih hgood henv hn] <;> finish

/-- One round of the lazy-delta loop, before the functions `k` and `f` in the loops' place. -/
theorem ldrRoundC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec Tot G)
    (henv : EnvWF env) {d : Nat}
    {k : Expr → Expr → CheckM LazyRes} {f : Expr → Expr → CheckCM LazyRes}
    (hn : LazySpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqOffset G d a b >>= ldrOffP G env d (.verified lim) eager k a b)) :
    ⦃fun s => s = s₀⦄
      (defeqOffsetI r₀ d a b >>= ldrOffI .verified (mkFEnv env) eager r₀ f d a b)
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      (defeqOffset G d a b >>= ldrOffP G env d (.verified lim) eager k a b) = .ok v ∧
      LazyPairWS d v; FailsOnly Tot⦄ := by
  sym only [conleche_grind] =>
    vcgen [defeqOffsetC_spec ih, ldrOffC_spec ih hgood henv hn] <;> finish

/-- The lazy-delta loop simulates its specification, by fixpoint induction on the cached loop. -/
theorem lazyDeltaReductionC_spec (ih : SSimCSound (.verified lim) eager env r₀) (henv : EnvWF env)
    {d : Nat} :
    LazySpec False (.verified lim) eager env d
      (lazyDeltaReduction (.verified lim) eager (pureFns (.verified lim) eager env) env d)
      (lazyDeltaReductionI .verified (mkFEnv env) eager r₀ d) := by
  refine lazyDeltaReductionI.fixpoint_induct .verified (mkFEnv env) eager r₀ d
    (LazySpec False (.verified lim) eager env d
      (lazyDeltaReduction (.verified lim) eager (pureFns (.verified lim) eager env) env d)) ?_
    fun f ihf a b s₀ hs hwa hwb _ => ?_
  · exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ => admissible_pi _ fun s₀ =>
      admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => CheckCM.admissible_triple_sound s₀ _
  · rw [lazyDeltaReduction_eq]
    exact ldrRoundC_spec ih (GoodRec.pureFns _ _ _ _) henv ihf hs hwa hwb False.elim

/-- **The lazy-delta loop answers where its specification does**, by fixpoint induction on the
specification. -/
theorem lazyDeltaReductionC_total (ih : SSimC True (.verified lim) eager env G r₀) (hgood : GoodRec True G)
    (henv : EnvWF env)
    {d : Nat} :
    LazySpec True (.verified lim) eager env d (lazyDeltaReduction (.verified lim) eager G env d)
      (lazyDeltaReductionI .verified (mkFEnv env) eager r₀ d) := by
  have key := lazyDeltaReduction.fixpoint_induct (.verified lim) eager G env d
    (fun k => ∀ a b v, k a b = .ok v → ∀ {s₀ : CState}, CSOK (.verified lim) eager env s₀ →
      Expr.WScoped d a → Expr.WScoped d b →
      ⦃fun s => s = s₀⦄ lazyDeltaReductionI .verified (mkFEnv env) eager r₀ d a b
      ⦃fun v' s' => CSOK (.verified lim) eager env s' ∧ v = v' ∧ LazyPairWS d v'; FailsOnly True⦄)
    (CheckM.admissible_runs2 _) fun k ihk a b v h s₀ hs hwa hwb => by
      have hn : LazySpec True (.verified lim) eager env d k
          (lazyDeltaReductionI .verified (mkFEnv env) eager r₀ d) := fun a b s₀ hs hwa hwb hG => by
        obtain ⟨v, hv⟩ := hG trivial
        refine triple_total_imp (ihk a b v hv hs hwa hwb) fun v' s' h => ⟨h.1, ?_, h.2.2⟩
        rw [hv, h.2.1]
      have h : (defeqOffset G d a b >>= ldrOffP G env d (.verified lim) eager k a b) = .ok v := h
      rw [lazyDeltaReductionI.eq_def]
      refine triple_total_imp (ldrRoundC_spec ih hgood henv hn hs hwa hwb fun _ => ⟨v, h⟩)
        fun v' s' h' => ⟨h'.1, ?_, h'.2.2⟩
      have := h.symm.trans h'.2.1
      exact Except.ok.inj this
  intro a b s₀ hs hwa hwb hG
  obtain ⟨v, hv⟩ := hG trivial
  refine triple_total_imp (key a b v hv hs hwa hwb) fun v' s' h => ⟨h.1, ?_, h.2.2⟩
  rw [hv, h.2.1]

/-- What the projection loop is to satisfy, of the functions `k` and `f` in the place of the pure
and the cached loop. -/
@[expose] def LazyProjSpec (Tot : Prop) (cfg : CoreConfig) (eager : Bool) (env : Env)
    (d : Nat) (k : Expr → Expr → CheckM Bool) (f : Expr → Expr → CheckCM Bool) : Prop :=
  ∀ a b {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d a → Expr.WScoped d b →
    (Tot → Answers (k a b)) →
    ⦃fun s => s = s₀⦄ f a b
    ⦃fun v s' => CSOK cfg eager env s' ∧ k a b = .ok v; FailsOnly Tot⦄

theorem LazyProjSpec.triple {d : Nat} {k : Expr → Expr → CheckM Bool}
    {f : Expr → Expr → CheckCM Bool}
    (h : LazyProjSpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (k a b)) :
    ⦃fun s => s = s₀⦄ f a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ k a b = .ok v; FailsOnly Tot⦄ :=
  h a b hs hwa hwb hG

/-- One round of the projection loop, before the functions `k` and `f` in the loops' place. -/
theorem ldpRoundC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec Tot G)
    (henv : EnvWF env) {d : Nat}
    {sn : Name} {ip : Nat} {k : Expr → Expr → CheckM Bool} {f : Expr → Expr → CheckCM Bool}
    (hn : LazyProjSpec Tot (.verified lim) eager env d k f) {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (lazyDeltaStep (.verified lim) G env d a b >>=
      ldpStepP G env d (.verified lim) sn ip k a b)) :
    ⦃fun s => s = s₀⦄ (do
      match ← lazyDeltaStepI .verified (mkFEnv env) r₀ d a b with
      | .cont a' b' => f a' b'
      | .eq => pure true
      | .diff | .unknown =>
        match reduceProjCoreF (mkFEnv env) CheckMode.verified.verifiedChecks sn ip a with
        | some x =>
          match reduceProjCoreF (mkFEnv env) CheckMode.verified.verifiedChecks sn ip b with
          | some y => r₀.defeq d x y
          | none => r₀.defeq d a b
        | none => r₀.defeq d a b)
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      (lazyDeltaStep (.verified lim) G env d a b >>=
        ldpStepP G env d (.verified lim) sn ip k a b) = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ldpStepP, reduceProjCoreF_eq (cfg := .verified lim)] =>
    vcgen [lazyDeltaStepC_spec ih hgood henv, ih.defeq, hn.triple] <;> finish

/-- `lazy_delta_proj_reduction` simulates its specification, by fixpoint induction on the cached
loop. -/
theorem lazyDeltaProjReductionC_spec (ih : SSimCSound (.verified lim) eager env r₀)
    (henv : EnvWF env) {d : Nat} {sn : Name} {ip : Nat} :
    LazyProjSpec False (.verified lim) eager env d
      (lazyDeltaProjReduction (.verified lim) (pureFns (.verified lim) eager env) env d sn ip)
      (lazyDeltaProjReductionI .verified (mkFEnv env) r₀ d sn ip) := by
  refine lazyDeltaProjReductionI.fixpoint_induct .verified (mkFEnv env) r₀ d sn ip
    (LazyProjSpec False (.verified lim) eager env d
      (lazyDeltaProjReduction (.verified lim) (pureFns (.verified lim) eager env) env d sn ip)) ?_
    fun f ihf a b s₀ hs hwa hwb _ => ?_
  · exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ => admissible_pi _ fun s₀ =>
      admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => CheckCM.admissible_triple_sound s₀ _
  · rw [lazyDeltaProjReduction_eq]
    exact ldpRoundC_spec ih (GoodRec.pureFns _ _ _ _) henv ihf hs hwa hwb False.elim

/-- **The projection loop answers where its specification does.** -/
theorem lazyDeltaProjReductionC_total (ih : SSimC True (.verified lim) eager env G r₀) (hgood : GoodRec True G)
    (henv : EnvWF env) {d : Nat} {sn : Name} {ip : Nat} :
    LazyProjSpec True (.verified lim) eager env d
      (lazyDeltaProjReduction (.verified lim) G env d sn ip)
      (lazyDeltaProjReductionI .verified (mkFEnv env) r₀ d sn ip) := by
  have key := lazyDeltaProjReduction.fixpoint_induct (.verified lim) G env d sn ip
    (fun k => ∀ a b v, k a b = .ok v → ∀ {s₀ : CState}, CSOK (.verified lim) eager env s₀ →
      Expr.WScoped d a → Expr.WScoped d b →
      ⦃fun s => s = s₀⦄ lazyDeltaProjReductionI .verified (mkFEnv env) r₀ d sn ip a b
      ⦃fun v' s' => CSOK (.verified lim) eager env s' ∧ v = v'; FailsOnly True⦄)
    (CheckM.admissible_runs2 _) fun k ihk a b v h s₀ hs hwa hwb => by
      have hn : LazyProjSpec True (.verified lim) eager env d k
          (lazyDeltaProjReductionI .verified (mkFEnv env) r₀ d sn ip) := fun a b s₀ hs hwa hwb hG => by
        obtain ⟨v, hv⟩ := hG trivial
        refine triple_total_imp (ihk a b v hv hs hwa hwb) fun v' s' h => ⟨h.1, ?_⟩
        rw [hv, h.2]
      have h : (lazyDeltaStep (.verified lim) G env d a b >>=
          ldpStepP G env d (.verified lim) sn ip k a b) = .ok v := by
        rw [← h]; rfl
      rw [lazyDeltaProjReductionI.eq_def]
      refine triple_total_imp (ldpRoundC_spec ih hgood henv hn hs hwa hwb fun _ => ⟨v, h⟩)
        fun v' s' h' => ⟨h'.1, ?_⟩
      exact Except.ok.inj (h.symm.trans h'.2)
  intro a b s₀ hs hwa hwb hG
  obtain ⟨v, hv⟩ := hG trivial
  refine triple_total_imp (key a b v hv hs hwa hwb) fun v' s' h => ⟨h.1, ?_⟩
  rw [hv, h.2]

/-- **The two comparison loops' specifications**, as the walks past them take them. -/
structure LazyLoopSpec (Tot : Prop) (lim : Nat) (eager : Bool) (env : Env) (G : CoreFns)
    (r₀ : CoreFnsC) (d : Nat) : Prop where
  delta : LazySpec Tot (.verified lim) eager env d (lazyDeltaReduction (.verified lim) eager G env d)
    (lazyDeltaReductionI .verified (mkFEnv env) eager r₀ d)
  proj : ∀ {sn : Name} {ip : Nat}, LazyProjSpec Tot (.verified lim) eager env d
    (lazyDeltaProjReduction (.verified lim) G env d sn ip)
    (lazyDeltaProjReductionI .verified (mkFEnv env) r₀ d sn ip)

theorem lazyLoopSpec (ih : SSimCSound (.verified lim) eager env r₀) (henv : EnvWF env) {d : Nat} :
    LazyLoopSpec False lim eager env (pureFns (.verified lim) eager env) r₀ d :=
  ⟨lazyDeltaReductionC_spec ih henv, lazyDeltaProjReductionC_spec ih henv⟩

theorem lazyLoopSpec_total (ih : SSimC True (.verified lim) eager env G r₀) (hgood : GoodRec True G) (henv : EnvWF env)
    {d : Nat} : LazyLoopSpec True lim eager env G r₀ d :=
  ⟨lazyDeltaReductionC_total ih hgood henv, lazyDeltaProjReductionC_total ih hgood henv⟩

/-- The proj/proj check simulates its specification. -/
theorem defeqProjPairC_spec
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqProjPair (.verified lim) G env d a b)) :
    ⦃fun s => s = s₀⦄
      defeqProjPairI .verified (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      defeqProjPair (.verified lim) G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqProjPair] =>
    vcgen [defeqProjPairI.eq_def, hl.proj.triple] <;> finish

/-- The stuck comparison simulates its specification. -/
theorem defeqStuckC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat}
    {a b : Expr}
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqStuck (.verified lim) G env d a b)) :
    ⦃fun s => s = s₀⦄ defeqStuckI .verified (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      defeqStuck (.verified lim) G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqStuck, mkFEnv_strLit, strLitToConstructor_WScoped] =>
    vcgen [defeqStuckI.eq_def, ih.defeq, stuckIrrelC_spec ih henv, etaCertC_spec ih,
      defEqListC_spec ih, isEquivListLM_spec (env := env)] <;> finish

section PureBody

variable (r : CoreFns) (env : Env) (depth : Nat)

/-! The pure body's continuations, named (a `fun` holding a `match`
would reach `grind` as a lambda it compares by splitting). -/

/-- Past the lazy-delta loop's stuck pair: the proj/proj check, the full
`whnfCore` restart and the stuck comparison. -/
@[expose] def bodyTailP (cfg : CoreConfig) (a₁ b₁ : Expr) : CheckM Bool := do
  if ← defeqProjPair cfg r env depth a₁ b₁ then pure true else
  if !a₁.headIsProj && !b₁.headIsProj then defeqStuck cfg r env depth a₁ b₁ else
  let a₂ ← r.whnfCore false depth a₁
  let b₂ ← r.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuck cfg r env depth a₁ b₁
  else r.defeq depth a₂ b₂

/-- The lazy-delta loop's outcome. -/
@[expose] def bodyLazyP (cfg : CoreConfig) : LazyRes → CheckM Bool
  | .verdict v => pure v
  | .unknown a₁ b₁ => bodyTailP r env depth cfg a₁ b₁

/-- Past `quickDefEq` on the cheaply normalized pair. -/
@[expose] def bodyQ2P (cfg : CoreConfig) (eager : Bool) (a' b' : Expr) : Option Bool → CheckM Bool
  | some v => pure v
  | none => lazyDeltaReduction cfg eager r env depth a' b' >>= bodyLazyP r env depth
      cfg

/-- Past proof irrelevance: the cheap normalization and `quickDefEq`. -/
@[expose] def bodyPIP (cfg : CoreConfig) (eager : Bool) (a b : Expr) : CheckM Bool := do
  if ← propIrrel r env depth a b then pure true else
  let a' ← r.whnfCore true depth a
  let b' ← r.whnfCore true depth b
  quickDefEq cfg r depth a' b' >>= bodyQ2P r env depth cfg eager a' b'

/-- Past `quickDefEq` on the unreduced pair. -/
@[expose] def bodyQ1P (cfg : CoreConfig) (eager : Bool) (a b : Expr) : Option Bool → CheckM Bool
  | some v => pure v
  | none => bodyPIP r env depth cfg eager a b

/-- `defeqLazy` with its continuations named. -/
theorem defeqLazy_eq (cfg : CoreConfig) (a b : Expr) :
    defeqLazy cfg eager r env depth a b =
      (quickDefEq cfg r depth a b >>= bodyQ1P r env depth cfg eager a b : CheckM Bool) := by
  rw [defeqLazy.eq_1]; rfl

/-- The constructor shortcut past the right side's normal form `w`. -/
@[expose] def ctorRightP (cfg : CoreConfig) (eager : Bool) (c : Name) (a b w : Expr) : CheckM Bool :=
  match ctorHeadAgainst env c w with
  | some true => defeqLazy cfg eager r env depth w b
  | some false => pure false
  | none => defeqLazy cfg eager r env depth a b

/-- The constructor shortcut past the left side's normal form `w`. -/
@[expose] def ctorLeftP (cfg : CoreConfig) (eager : Bool) (c : Name) (a b w : Expr) : CheckM Bool :=
  match ctorHeadAgainst env c w with
  | some true => defeqLazy cfg eager r env depth a w
  | some false => pure false
  | none => defeqLazy cfg eager r env depth a b

/-- The left side's target. -/
@[expose] def ctorLeftTP (cfg : CoreConfig) (eager : Bool) (a b : Expr) : Option Name → CheckM Bool
  | some c => r.whnf depth b >>= ctorLeftP r env depth cfg eager c a b
  | none => defeqLazy cfg eager r env depth a b

/-- The right side's target. -/
@[expose] def ctorRightTP (cfg : CoreConfig) (eager : Bool) (a b : Expr) : Option Name → CheckM Bool
  | some c => r.whnf depth a >>= ctorRightP r env depth cfg eager c a b
  | none => ctorLeftTP r env depth cfg eager a b (ctorTargetFor env eager b a)

/-- `defeqBody` with its blocks named. -/
theorem defeqBody_eq (cfg : CoreConfig) (a b : Expr) :
    defeqBody cfg eager r env depth a b =
      (if a == b then pure true else
        ctorRightTP r env depth cfg eager a b (ctorTargetFor env eager a b) : CheckM Bool) := by
  rw [defeqBody.eq_1]; rfl

end PureBody

/-! The cached body's continuations, named as the pure ones are, each
block its own triple. -/

/-- Past the lazy-delta loop's stuck pair (cached). -/
@[expose] def bodyTailI (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat)
    (a₁ b₁ : Expr) : CheckCM Bool := do
  if ← defeqProjPairI mode fe r₀ depth a₁ b₁ then pure true else
  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
    defeqStuckI mode fe r₀ depth a₁ b₁ else
  let a₂ ← r₀.whnfCore .full depth a₁
  let b₂ ← r₀.whnfCore .full depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckI mode fe r₀ depth a₁ b₁
  else r₀.defeq depth a₂ b₂

/-- The lazy-delta loop's outcome (cached). -/
@[expose] def bodyLazyI (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) :
    LazyRes → CheckCM Bool
  | .verdict v => pure v
  | .unknown a₁ b₁ => bodyTailI mode fe r₀ depth a₁ b₁

/-- Past `quickDefEq` on the cheaply normalized pair (cached). -/
@[expose] def bodyQ2I (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC) (depth : Nat)
    (a' b' : Expr) : Option Bool → CheckCM Bool
  | some v => pure v
  | none =>
    lazyDeltaReductionI mode fe eager r₀ depth a' b' >>= bodyLazyI mode fe r₀ depth

/-- Past proof irrelevance (cached). -/
@[expose] def bodyPII (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC) (depth : Nat)
    (a b : Expr) : CheckCM Bool := do
  if ← propIrrelI fe r₀ depth a b then pure true else
  let a' ← r₀.whnfCore .cheap depth a
  let b' ← r₀.whnfCore .cheap depth b
  quickDefEqI mode r₀ depth a' b' >>= bodyQ2I mode fe eager r₀ depth a' b'

/-- Past `quickDefEq` on the unreduced pair (cached). -/
@[expose] def bodyQ1I (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC) (depth : Nat)
    (a b : Expr) : Option Bool → CheckCM Bool
  | some v => pure v
  | none => bodyPII mode fe eager r₀ depth a b

/-- `defeqLazyI` with its continuations named. -/
theorem defeqLazyI_eq (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (a b : Expr) :
    defeqLazyI mode fe eager r₀ depth a b =
      (quickDefEqI mode r₀ depth a b >>= bodyQ1I mode fe eager r₀ depth a b :
        CheckCM Bool) := by
  rw [defeqLazyI.eq_def]; rfl

/-- The constructor shortcut past the right side's normal form (cached). -/
@[expose] def ctorRightI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC) (depth : Nat)
    (c : Name) (a b w : Expr) : CheckCM Bool :=
  match ctorHeadAgainstC fe c w with
  | some true => defeqLazyI mode fe eager r₀ depth w b
  | some false => pure false
  | none => defeqLazyI mode fe eager r₀ depth a b

/-- The constructor shortcut past the left side's normal form (cached). -/
@[expose] def ctorLeftI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC) (depth : Nat)
    (c : Name) (a b w : Expr) : CheckCM Bool :=
  match ctorHeadAgainstC fe c w with
  | some true => defeqLazyI mode fe eager r₀ depth a w
  | some false => pure false
  | none => defeqLazyI mode fe eager r₀ depth a b

/-- The left side's target (cached). -/
@[expose] def ctorLeftTI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC) (depth : Nat)
    (a b : Expr) : Option Name → CheckCM Bool
  | some c => r₀.whnf depth b >>= ctorLeftI mode fe eager r₀ depth c a b
  | none => defeqLazyI mode fe eager r₀ depth a b

/-- The right side's target (cached). -/
@[expose] def ctorRightTI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r₀ : CoreFnsC)
    (depth : Nat)
    (a b : Expr) : Option Name → CheckCM Bool
  | some c => r₀.whnf depth a >>= ctorRightI mode fe eager r₀ depth c a b
  | none => ctorLeftTI mode fe eager r₀ depth a b (ctorTargetForC fe eager b a)

/-- `defeqBodyI` with its blocks named. -/
theorem defeqBodyI_eq (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (a b : Expr) :
    defeqBodyI .verified fe eager r₀ depth a b =
      (if a == b then pure true else
        ctorRightTI .verified fe eager r₀ depth a b (ctorTargetForC fe eager a b) : CheckCM Bool) := by
  rw [defeqBodyI.eq_def]; rfl

theorem bodyTailC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (bodyTailP G env d (.verified lim) a b)) :
    ⦃fun s => s = s₀⦄ bodyTailI .verified (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bodyTailP G env d (.verified lim) a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, bodyTailP] =>
    vcgen [bodyTailI, defeqProjPairC_spec hl, defeqStuckC_spec ih henv, ih.whnfCoreFull,
      ih.whnfCoreCheap, ih.defeq] <;> finish

theorem bodyLazyC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d)
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (lr : LazyRes) (hlr : LazyPairWS d lr)
    (hG : Tot → Answers (bodyLazyP G env d (.verified lim) lr)) :
    ⦃fun s => s = s₀⦄ bodyLazyI .verified (mkFEnv env) r₀ d lr
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bodyLazyP G env d (.verified lim) lr = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, bodyLazyP] =>
    vcgen [bodyLazyI, bodyTailC_spec ih henv hl] <;> finish

theorem bodyQ2C_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (o : Option Bool)
    (hG : Tot → Answers (bodyQ2P G env d (.verified lim) eager a b o)) :
    ⦃fun s => s = s₀⦄ bodyQ2I .verified (mkFEnv env) eager r₀ d a b o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bodyQ2P G env d (.verified lim) eager a b o = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, bodyQ2P] =>
    vcgen [bodyQ2I, hl.delta.triple, bodyLazyC_spec ih henv hl] <;> finish

theorem bodyPIC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (bodyPIP G env d (.verified lim) eager a b)) :
    ⦃fun s => s = s₀⦄ bodyPII .verified (mkFEnv env) eager r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bodyPIP G env d (.verified lim) eager a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, bodyPIP] =>
    vcgen [bodyPII, propIrrelC_spec ih, ih.whnfCoreFull, ih.whnfCoreCheap, quickDefEqC_spec ih,
      bodyQ2C_spec ih henv hl] <;> finish

theorem bodyQ1C_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (o : Option Bool)
    (hG : Tot → Answers (bodyQ1P G env d (.verified lim) eager a b o)) :
    ⦃fun s => s = s₀⦄ bodyQ1I .verified (mkFEnv env) eager r₀ d a b o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      bodyQ1P G env d (.verified lim) eager a b o = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, bodyQ1P] =>
    vcgen [bodyQ1I, bodyPIC_spec ih henv hl] <;> finish

/-- The lazy comparison simulates its specification. -/
theorem defeqLazyC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {s₀ : CState}
   
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d)
    {a b : Expr} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqLazy (.verified lim) eager G env d a b)) :
    ⦃fun s => s = s₀⦄ defeqLazyI .verified (mkFEnv env) eager r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ defeqLazy (.verified lim) eager G
        env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqLazy_eq] =>
    vcgen [defeqLazyI_eq, quickDefEqC_spec ih, bodyQ1C_spec ih henv hl] <;> finish

theorem ctorRightC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {c : Name}
    {a b w : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) (hww : Expr.WScoped d w)
    (hG : Tot → Answers (ctorRightP G env d (.verified lim) eager c a b w)) :
    ⦃fun s => s = s₀⦄ ctorRightI .verified (mkFEnv env) eager r₀ d c a b w
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ctorRightP G env d (.verified lim) eager c a b w = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ctorRightP] =>
    vcgen [ctorRightI, defeqLazyC_spec ih henv hl] <;> finish

theorem ctorLeftC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d) {c : Name}
    {a b w : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) (hww : Expr.WScoped d w)
    (hG : Tot → Answers (ctorLeftP G env d (.verified lim) eager c a b w)) :
    ⦃fun s => s = s₀⦄ ctorLeftI .verified (mkFEnv env) eager r₀ d c a b w
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ctorLeftP G env d (.verified lim) eager c a b w = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ctorLeftP] =>
    vcgen [ctorLeftI, defeqLazyC_spec ih henv hl] <;> finish

theorem ctorLeftTC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d)
    {a b : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) (o : Option Name)
    (hG : Tot → Answers (ctorLeftTP G env d (.verified lim) eager a b o)) :
    ⦃fun s => s = s₀⦄ ctorLeftTI .verified (mkFEnv env) eager r₀ d a b o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ctorLeftTP G env d (.verified lim) eager a b o = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ctorLeftTP] =>
    vcgen [ctorLeftTI, ih.whnf, ctorLeftC_spec ih henv hl, defeqLazyC_spec ih henv hl] <;> finish

theorem ctorRightTC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d)
    {a b : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) (o : Option Name)
    (hG : Tot → Answers (ctorRightTP G env d (.verified lim) eager a b o)) :
    ⦃fun s => s = s₀⦄ ctorRightTI .verified (mkFEnv env) eager r₀ d a b o
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      ctorRightTP G env d (.verified lim) eager a b o = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ctorRightTP] =>
    vcgen [ctorRightTI, ih.whnf, ctorRightC_spec ih henv hl, ctorLeftTC_spec ih henv hl] <;> finish

/-- The definitional-equality body simulates its specification. -/
theorem defeqBodyC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env)
    {s₀ : CState}
   
    {d : Nat} (hl : LazyLoopSpec Tot lim eager env G r₀ d)
    {a b : Expr} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqBody (.verified lim) eager G env d a b)) :
    ⦃fun s => s = s₀⦄ defeqBodyI .verified (mkFEnv env) eager r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧ defeqBody (.verified lim) eager G env
        d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqBody_eq] =>
    vcgen [defeqBodyI_eq, ctorRightTC_spec ih henv hl] <;> finish

end Walks

end ConLeche.Cached
