module

public import ConLeche.Verify.Rules.Defs
public import ConLeche.Verify.Rules.DefEqStepInv
import ConLeche.Verify.Rules.Certs
import ConLeche.Verify.Rules.RedBridge
import ConLeche.Rules.Derived
import ConLeche.Verify.InferLemmas

public section

/-!
# The definitional-equality bridge (task #305; lane CHEAPPROJ)

The definitional-equality body over a record whose slots are bridged,
one lemma per piece of the body (`Kernel/Core.lean`), each landing on the
rules:

| piece | rule |
|---|---|
| `a == b` | `DefEq.refl` |
| the constructor shortcut | `DefEq.redL` / `DefEq.redR` + the `defeqLazy` bridge |
| the cheap `whnfCore` of both sides | `DefEq.redBoth` |
| `quickDefEq` (`QuickExit`) | `refl` / `sort` / `forallE` / `lams` |
| `propIrrel` | `propIrrel_bridge` |
| `defeqOffset` | `refl` / `natZero` / `natSucc` / `app` |
| `tryUnfoldProjApp` | the `whnfCore` bridge |
| `lazyDeltaStep` | `Red.strOfList` (the old string-literal rule); `Red.delta` + the `whnfCore` bridge per unfolded side; `defeqSpine_bridge` |
| `lazyDeltaReduction` | literal acceleration `redL`/`redR`; the steps' `Red` chains |
| `lazyDeltaProjReduction` / `defeqProjPair` | `projArg` chains; `DefEq.proj`; `reduceProjCore_bridge` |
| the restart after the full `whnfCore` | `DefEq.redBoth` + the `defeq` bridge |
| `defeqStuck` (`DefeqStuckExit`) | `fvar` / `const` / `spine` / η / `stuckIrrel_bridge` |
-/

namespace ConLeche.Rules

variable {lim : Nat}

variable {μ : CoreConfig} {eager : Bool} {env : Env} {r : CoreFns}

/-- What a binder-telescope comparison establishes: `DefEq` for two
∀-telescopes, `DefEqLams` for two λ-telescopes. -/
@[expose] def BindersRel (env : Env) : Bool → Nat → Expr → Expr → Prop
  | true, d, a, b => DefEqLams env d a b
  | false, d, a, b => DefEq env d a b

/-- A binder node, opened over a variable list, is the node of the
opened parts (the body one cursor deeper). -/
theorem binderOf_instantiateList (lam : Bool) (t b : Expr) (fvs : List Expr) :
    (Expr.binderOf lam t b).instantiateList fvs =
      Expr.binderOf lam (t.instantiateList fvs) (b.instantiateList fvs 1) := by
  cases lam <;> simp [Expr.binderOf, Expr.instantiateList]

/-- **The binder-telescope comparison is `DefEq.forallE` / `DefEqLams`**
(`defeqBinders_inv`, by induction on its descent budget).  At a level
opened over `fvs`, the bulk-opened body at the pushed variable list is
the rules' one-binder opening of the body opened over `fvs`
(`instantiateList_cons`): the innermost level is `DefEq.forallE` over
the bodies' comparison, or `DefEqLams.inner` (the bodies and their
full-grade types); an outer level is `DefEq.forallE` /
`DefEqLams.outer` over the next level's run.  Syntactically equal raw
domains are equal opened. -/
theorem defeqBinders_bridge (hd : DefEqBridge env r.defeq) (hi :
    InferBridge env r.infer) (lam : Bool) :
    ∀ (k : Nat) {d : Nat} {fvs : List Expr} {ty₁ bd₁ ty₂ bd₂ : Expr},
      defeqBinders (.verified lim) r lam k d fvs ty₁ bd₁ ty₂ bd₂ = .ok true →
      BindersRel env lam d ((Expr.binderOf lam ty₁ bd₁).instantiateList fvs)
        ((Expr.binderOf lam ty₂ bd₂).instantiateList fvs)
  | k, d, fvs, ty₁, bd₁, ty₂, bd₂, h => by
    obtain ⟨hdom, hrest⟩ := defeqBinders_inv h
    have hD : DefEq env d (ty₁.instantiateList fvs) (ty₂.instantiateList fvs) := by
      rcases defeqDomain_inv hdom with rfl | h'
      · exact .refl
      · exact hd h'
    have hopen : ∀ b : Expr,
        (b.instantiateList fvs 1).instantiate1 (.fvar d (ty₂.instantiateList fvs)) 0 =
          b.instantiateList (.fvar d (ty₂.instantiateList fvs) :: fvs) :=
      fun b => (Expr.instantiateList_cons _ _ _ _).symm
    rw [binderOf_instantiateList, binderOf_instantiateList]
    rcases hrest with ⟨k', t₁', b₁', t₂', b₂', rfl, hp, hk⟩ | hin
    · have ih := defeqBinders_bridge hd hi lam k' hk
      obtain ⟨rfl, rfl⟩ := Expr.binderPair?_some hp
      cases lam with
      | false =>
        refine DefEq.forallE hD ?_
        rw [hopen, hopen]
        exact ih
      | true =>
        refine DefEqLams.outer hD ?_
        rw [hopen, hopen]
        exact ih
    · obtain ⟨hb, hty⟩ := defeqBindersInner_inv hin
      cases lam with
      | false =>
        refine DefEq.forallE hD ?_
        rw [hopen, hopen]
        exact hd hb
      | true =>
        obtain ⟨t₁, t₂, ht₁, ht₂, ht⟩ := hty rfl
        refine DefEqLams.inner hD ?_ ?_ ?_ (hd ht) <;> simp only [hopen]
        · exact hd hb
        · exact hi ht₁
        · exact hi ht₂

/-- The easy cases' exits are equations. -/
theorem quickExit_bridge (hd : DefEqBridge env r.defeq) (hi :
    InferBridge env r.infer) {d : Nat} {a b : Expr}
    (h : QuickExit (.verified lim) r d a b) : DefEq env d a b := by
  cases h with
  | refl => exact .refl
  | sort hle => exact .sort hle
  | lit => exact .refl
  | forallE hl =>
    have h' := defeqBinders_bridge hd hi false _ hl
    simpa [BindersRel, Expr.binderOf, Expr.instantiateList_nil] using h'
  | lam hl =>
    have h' := defeqBinders_bridge hd hi true _ hl
    exact .lams (by simpa [BindersRel, Expr.binderOf, Expr.instantiateList_nil] using h')

theorem quickDefEq_bridge (hd : DefEqBridge env r.defeq) (hi :
    InferBridge env r.infer) {d : Nat} {a b : Expr}
    (h : quickDefEq (.verified lim) r d a b = .ok (some true)) :
    DefEq env d a b :=
  quickExit_bridge hd hi (quickDefEq_inv h)

/-- `Expr.natPred?`, read back. -/
private theorem natPred?_inv {e x : Expr} (h : e.natPred? = some x) :
    (∃ n, e = .lit (.natVal (n + 1)) ∧ x = .lit (.natVal n)) ∨
    e = .app (.const natSuccName []) x := by
  match e, h with
  | .lit (.natVal (n + 1)), h =>
    simp only [Expr.natPred?, Option.some.injEq] at h
    exact Or.inl ⟨n, rfl, h.symm⟩
  | .app (.const c []) y, h =>
    simp only [Expr.natPred?] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst hc h
      exact Or.inr rfl
    · exact nomatch h

/-- `Expr.isNatZero`, read back. -/
private theorem isNatZero_inv {e : Expr} (h : e.isNatZero = true) :
    e = .lit (.natVal 0) ∨ e = .const natZeroName [] := by
  match e, h with
  | .lit (.natVal 0), _ => exact Or.inl rfl
  | .const c [], h =>
    simp only [Expr.isNatZero, beq_iff_eq] at h
    exact Or.inr (by rw [h])

/-- **Offsets** (`defeqOffset`): two zeros, or a literal successor / a
`Nat.succ` against another, predecessors compared. -/
theorem defeqOffset_bridge (hd : DefEqBridge env r.defeq) {d : Nat} {a b : Expr}
    (h : defeqOffset r d a b = .ok (some true)) :
    DefEq env d a b := by
  simp only [defeqOffset] at h
  split at h
  · next hz =>
    simp only [Bool.and_eq_true] at hz
    rcases isNatZero_inv hz.1 with rfl | rfl <;>
      rcases isNatZero_inv hz.2 with rfl | rfl
    · exact .refl
    · exact .natZero
    · exact .natZeroR
    · exact .refl
  split at h
  · simp [pure, Except.pure] at h
  · rename_i hnl
    split at h
    · rename_i x y hx hy
      simp only [Bind.bind, Except.bind] at h
      cases hde : r.defeq d x y with
      | error err => rw [hde] at h; exact nomatch h
      | ok v =>
      rw [hde] at h
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      have hxy := hd hde
      rcases natPred?_inv hx with ⟨n, rfl, rfl⟩ | rfl <;>
        rcases natPred?_inv hy with ⟨m, rfl, rfl⟩ | rfl
      · simp [Expr.isLit] at hnl
      · exact .natSucc hxy
      · exact .natSuccR hxy
      · exact .app .refl hxy
    · simp [pure, Except.pure] at h

/-- `tryUnfoldProjApp` is the full `whnfCore`. -/
theorem tryUnfoldProjApp_bridge (hwc : WhnfCoreBridge env r.whnfCore) {d : Nat}
    {e e' : Expr}
    (h : tryUnfoldProjApp r d e = .ok (some e')) :
    Red env d e e' := by
  simp only [tryUnfoldProjApp, Bind.bind, Except.bind] at h
  split at h
  · cases hw : r.whnfCore false d e with
    | error err => rw [hw] at h; exact nomatch h
    | ok e₁ =>
    rw [hw] at h
    dsimp only at h
    split at h
    · simp [pure, Except.pure] at h
    · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact hwc hw
  · simp [pure, Except.pure] at h

/-- What a lazy-delta step's outcome says about the pair it started
from: `eq` is an equation, `cont` a pair of reductions. -/
@[expose] def StepSound (env : Env) (d : Nat) (a b : Expr) : DeltaStep → Prop
  | .eq => DefEq env d a b
  | .cont a' b' => Red env d a a' ∧ Red env d b b'
  | .diff => True
  | .unknown => True

/-- The end of a step (`deltaQuick`) on reducts of the pair. -/
private theorem deltaQuick_bridge (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer) {d : Nat}
    {a b x y : Expr} {st : DeltaStep}
    (h : deltaQuick (.verified lim) r d x y = .ok st)
    (hx : Red env d a x) (hy : Red env d b y) : StepSound env d a b st := by
  simp only [deltaQuick, Bind.bind, Except.bind] at h
  cases hq : quickDefEq (.verified lim) r d x y with
  | error err => rw [hq] at h; exact nomatch h
  | ok o =>
  rw [hq] at h
  dsimp only at h
  match o, hq, h with
  | none, _, h =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hx, hy⟩
  | some false, _, h =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    trivial
  | some true, hq, h =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .redBoth hx hy (quickDefEq_bridge hd hi hq)

/-- An unfolding put through the cheap `whnfCore`. -/
private theorem unfold_bridge (hwc : WhnfCoreBridge env r.whnfCore) {d : Nat}
    {a a₂ a₃ : Expr} (hu : unfoldDefinition env a = some a₂)
    (h : r.whnfCore true d a₂ = .ok a₃) : Red env d a a₃ :=
  .trans (.delta hu) (hwc h)

/-- **One lazy-delta step** is sound. -/
theorem lazyDeltaStep_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    {d : Nat} {a b : Expr} {st : DeltaStep}
    (h : lazyDeltaStep (.verified lim) r env d a b = .ok st) :
    StepSound env d a b st := by
  simp only [lazyDeltaStep, Bind.bind, Except.bind] at h
  -- one unfolded side, put through the cheap `whnfCore`, then `deltaQuick`
  have hL : ∀ {a₂ a₃ : Expr}, unfoldDefinition env a = some a₂ →
      r.whnfCore true d a₂ = .ok a₃ →
      deltaQuick (.verified lim) r d a₃ b = .ok st →
      StepSound env d a b st :=
    fun hu hw h => deltaQuick_bridge hd hi h (unfold_bridge hwc hu hw) .refl
  have hR : ∀ {b₂ b₃ : Expr}, unfoldDefinition env b = some b₂ →
      r.whnfCore true d b₂ = .ok b₃ →
      deltaQuick (.verified lim) r d a b₃ = .ok st →
      StepSound env d a b st :=
    fun hu hw h => deltaQuick_bridge hd hi h .refl (unfold_bridge hwc hu hw)
  have hU : (pure DeltaStep.unknown : CheckM DeltaStep) = .ok st →
      StepSound env d a b st := by
    intro h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    trivial
  cases hda : unfoldableHead env a <;> cases hdb : unfoldableHead env b <;>
    rw [hda, hdb] at h <;> dsimp only at h
  · exact hU h
  · -- only `b` unfolds: `a`'s old string-literal expansion, then its projection application
    cases hx : strOfListExpand env a b with
    | some a₂ =>
      rw [hx] at h; dsimp only at h
      obtain ⟨s, _, rfl, _, ho, rfl⟩ := strOfListExpand_some hx
      exact deltaQuick_bridge hd hi h (.strOfList ho) .refl
    | none =>
    rw [hx] at h; dsimp only at h
    cases ht : tryUnfoldProjApp r d a with
    | error err => rw [ht] at h; exact nomatch h
    | ok o =>
    rw [ht] at h
    dsimp only at h
    cases o with
    | some a₂ => exact deltaQuick_bridge hd hi h (tryUnfoldProjApp_bridge hwc ht) .refl
    | none =>
      dsimp only at h
      cases hu : unfoldDefinition env b with
      | none => rw [hu] at h; exact hU h
      | some b₂ =>
        rw [hu] at h; dsimp only at h
        cases hw : r.whnfCore true d b₂ with
        | error err => rw [hw] at h; exact nomatch h
        | ok x => rw [hw] at h; exact hR hu hw h
  · -- only `a` unfolds: `b`'s old string-literal expansion, then its projection application
    cases hx : strOfListExpand env b a with
    | some b₂ =>
      rw [hx] at h; dsimp only at h
      obtain ⟨s, _, rfl, _, ho, rfl⟩ := strOfListExpand_some hx
      exact deltaQuick_bridge hd hi h .refl (.strOfList ho)
    | none =>
    rw [hx] at h; dsimp only at h
    cases ht : tryUnfoldProjApp r d b with
    | error err => rw [ht] at h; exact nomatch h
    | ok o =>
    rw [ht] at h
    dsimp only at h
    cases o with
    | some b₂ => exact deltaQuick_bridge hd hi h .refl (tryUnfoldProjApp_bridge hwc ht)
    | none =>
      dsimp only at h
      cases hu : unfoldDefinition env a with
      | none => rw [hu] at h; exact hU h
      | some a₂ =>
        rw [hu] at h; dsimp only at h
        cases hw : r.whnfCore true d a₂ with
        | error err => rw [hw] at h; exact nomatch h
        | ok x => rw [hw] at h; exact hL hu hw h
  · -- both unfold: the hints decide
    split at h
    · cases hu : unfoldDefinition env a with
      | none => rw [hu] at h; exact hU h
      | some a₂ =>
        rw [hu] at h; dsimp only at h
        cases hw : r.whnfCore true d a₂ with
        | error err => rw [hw] at h; exact nomatch h
        | ok x => rw [hw] at h; exact hL hu hw h
    split at h
    · cases hu : unfoldDefinition env b with
      | none => rw [hu] at h; exact hU h
      | some b₂ =>
        rw [hu] at h; dsimp only at h
        cases hw : r.whnfCore true d b₂ with
        | error err => rw [hw] at h; exact nomatch h
        | ok x => rw [hw] at h; exact hR hu hw h
    cases hsp : (if ReducibilityHint.sameRegular (headHint env a) (headHint env b) &&
        sameConstHeads a b then defeqSpine r env d a b
        else pure false) with
    | error err => rw [hsp] at h; exact nomatch h
    | ok sp =>
    rw [hsp] at h
    dsimp only at h
    cases sp with
    | true =>
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      split at hsp
      · exact defeqSpine_bridge hd hsp
      · exact nomatch hsp
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hua : unfoldDefinition env a with
    | none => rw [hua] at h; exact hU h
    | some a₂ =>
    cases hub : unfoldDefinition env b with
    | none => rw [hua, hub] at h; exact hU h
    | some b₂ =>
    rw [hua, hub] at h
    dsimp only at h
    cases hwa : r.whnfCore true d a₂ with
    | error err => rw [hwa] at h; exact nomatch h
    | ok a₃ =>
    rw [hwa] at h
    dsimp only at h
    cases hwb : r.whnfCore true d b₂ with
    | error err => rw [hwb] at h; exact nomatch h
    | ok b₃ =>
    rw [hwb] at h
    exact deltaQuick_bridge hd hi h (unfold_bridge hwc hua hwa) (unfold_bridge hwc hub hwb)

/-- What the lazy-delta loop's outcome says about the pair it started
from: a `true` verdict is an equation, the stuck pair a pair of
reductions. -/
@[expose] def LazySound (env : Env) (d : Nat) (a b : Expr) : LazyRes → Prop
  | .verdict v => v = true → DefEq env d a b
  | .unknown a₁ b₁ => Red env d a a₁ ∧ Red env d b b₁

/-- **The lazy-delta loop** is sound. -/
theorem lazyDeltaReduction_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hw : WhnfBridge env r.whnf) (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    {d : Nat} {a b : Expr} {st : LazyRes}
    (h : lazyDeltaReduction (.verified lim) eager r env d a b = .ok st) : LazySound env d a b st := by
  refine lazyDeltaReduction.fixpoint_induct (.verified lim) eager r env d
    (fun f => ∀ a b st, f a b = .ok st → LazySound env d a b st)
    (CheckM.admissible_runs2 _) (fun f ih => ?_) a b st h
  · clear h
    intro a b st h
    simp only [Bind.bind, Except.bind] at h
    cases ho : defeqOffset r d a b with
    | error err => rw [ho] at h; exact nomatch h
    | ok o =>
    rw [ho] at h
    dsimp only at h
    cases o with
    | some v =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro hv
      subst hv
      exact defeqOffset_bridge hd ho
    | none =>
    dsimp only at h
    cases hna : (if eager || (!a.hasFvar && !b.hasFvar) then
        reduceNat (.verified lim) r env d a else pure none) with
    | error err => rw [hna] at h; exact nomatch h
    | ok o₁ =>
    rw [hna] at h
    dsimp only at h
    have hred : ∀ {x : Expr} {o : Option Expr} {g : Bool},
        (if g then reduceNat (.verified lim) r env d x else pure none) = .ok o →
        ∀ {x₂ : Expr}, o = some x₂ → Red env d x x₂ := by
      intro x o g hx x₂ ho
      subst ho
      split at hx
      · exact reduceNat_bridge hw hx
      · simp [pure, Except.pure] at hx
    match o₁, hna, h with
    | some a₂, hna, h =>
      dsimp only at h
      cases hde : r.defeq d a₂ b with
      | error err => rw [hde] at h; exact nomatch h
      | ok v =>
      rw [hde] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro hv
      subst hv
      exact .redL (hred hna rfl) (hd hde)
    | none, _, h =>
    dsimp only at h
    cases hnb : (if eager || (!a.hasFvar && !b.hasFvar) then
        reduceNat (.verified lim) r env d b else pure none) with
    | error err => rw [hnb] at h; exact nomatch h
    | ok o₂ =>
    rw [hnb] at h
    dsimp only at h
    match o₂, hnb, h with
    | some b₂, hnb, h =>
      dsimp only at h
      cases hde : r.defeq d a b₂ with
      | error err => rw [hde] at h; exact nomatch h
      | ok v =>
      rw [hde] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro hv
      subst hv
      exact .redR (hred hnb rfl) (hd hde)
    | none, _, h =>
    dsimp only at h
    cases hs : lazyDeltaStep (.verified lim) r env d a b with
    | error err => rw [hs] at h; exact nomatch h
    | ok st =>
    rw [hs] at h
    dsimp only at h
    have hss := lazyDeltaStep_bridge hwc hd hi hs
    cases st with
    | cont a' b' =>
      obtain ⟨ha, hb⟩ := hss
      have ih := ih _ _ _ h
      cases st with
      | verdict v => exact fun hv => .redBoth ha hb (ih hv)
      | unknown a₁ b₁ => exact ⟨.trans ha ih.1, .trans hb ih.2⟩
    | eq =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact fun _ => hss
    | diff =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro hv
      exact nomatch hv
    | unknown =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨.refl, .refl⟩

/-- **`a.i =?= b.i` by the scrutinees** (`lazyDeltaProjReduction`) is
sound. -/
theorem lazyDeltaProjReduction_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    {d : Nat} {sn : Name} {i : Nat} {a b : Expr}
    (h : lazyDeltaProjReduction (.verified lim) r env d sn i a b = .ok true) :
    DefEq env d (.proj sn i a) (.proj sn i b) := by
  refine lazyDeltaProjReduction.fixpoint_induct (.verified lim) r env d sn i
    (fun f => ∀ a b v, f a b = .ok v → v = true → DefEq env d (.proj sn i a) (.proj sn i b))
    (CheckM.admissible_runs2 _) (fun f ih => ?_) a b _ h rfl
  · clear h
    intro a b v h hv
    subst hv
    simp only [Bind.bind, Except.bind] at h
    cases hs : lazyDeltaStep (.verified lim) r env d a b with
    | error err => rw [hs] at h; exact nomatch h
    | ok st =>
    rw [hs] at h
    dsimp only at h
    have hss := lazyDeltaStep_bridge hwc hd hi hs
    cases st
    case cont a' b' =>
      obtain ⟨ha, hb⟩ := hss
      exact .redBoth (.projArg ha) (.projArg hb)
        (ih _ _ _ h rfl)
    case eq => exact .proj hss
    all_goals
      dsimp only at h
      cases hra : reduceProjCore (.verified lim) env sn i a with
      | none => rw [hra] at h; exact .proj (hd h)
      | some x =>
      rw [hra] at h
      dsimp only at h
      cases hrb : reduceProjCore (.verified lim) env sn i b with
      | none => rw [hrb] at h; exact .proj (hd h)
      | some y =>
        rw [hrb] at h
        exact .redBoth (reduceProjCore_bridge hra)
          (reduceProjCore_bridge hrb) (hd h)

/-- The proj/proj check. -/
theorem defeqProjPair_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer) {d : Nat} {a b : Expr}
    (h : defeqProjPair (.verified lim) r env d a b = .ok true) :
    DefEq env d a b := by
  simp only [defeqProjPair] at h
  split at h
  · split at h
    · next hii =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hii
      obtain ⟨rfl, rfl⟩ := hii
      exact lazyDeltaProjReduction_bridge hwc hd hi h
    · simp [pure, Except.pure] at h
  · simp [pure, Except.pure] at h

/-- `recEtaTele` ⇒ `RecEtaTele`: one `step` per binder (`recEtaTele_succ_inv`),
`done` by `iotaRec_bridge` and the typing certificate
(`recEtaTele_zero_inv`). -/
theorem recEtaTele_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO) :
    ∀ (k d : Nat) {f T e : Expr},
      recEtaTele (.verified lim) r env k d f T = .ok (some e) →
      RecEtaTele env d f T e
  | 0, _, _, _, _, h => by
    obtain ⟨hiota, htax⟩ := recEtaTele_zero_inv h
    obtain ⟨te, hte, hde⟩ := htax rfl
    exact .done (iotaRec_bridge hw hd hi hio hiota) (hi hte) (hd hde)
  | k + 1, d, _, _, _, h => by
    obtain ⟨dom, body, e', hwh, hr, rfl⟩ := recEtaTele_succ_inv h
    exact .step (hw hwh) (recEtaTele_bridge hw hd hi hio k (d + 1) hr)

/-- `recEtaCert` ⇒ `DefEq.recEta` (`recEtaCert_inv`). -/
theorem recEtaCert_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO) {d : Nat} {a b : Expr}
    (h : recEtaCert (.verified lim) r env d a b = .ok true) :
    DefEq env d a b := by
  obtain ⟨k, tb, lam, hp, htb, hr, hde⟩ := recEtaCert_inv h
  exact .recEta (ioNeutral_of_recEtaPartial hp) (hio htb)
    (recEtaTele_bridge hw hd hi hio k d hr) (hd hde)

/-- `stuckIrrel` ⇒ one of its six arms (`recEtaCert_bridge` and
`structEtaCert_bridge` twice each — the second of each through `symm`
—, `structUnitCert_bridge`, `proofIrrel_bridge`). -/
theorem stuckIrrel_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b : Expr}
    (h : stuckIrrel (.verified lim) r env d a b = .ok true) :
    DefEq env d a b := by
  simp only [stuckIrrel, Bind.bind, Except.bind] at h
  cases h1 : recEtaCert (.verified lim) r env d a b with
  | error err => rw [h1] at h; exact nomatch h
  | ok r1 =>
  rw [h1] at h
  dsimp only at h
  cases r1 with
  | true => exact recEtaCert_bridge hw hd hi hio h1
  | false =>
  cases h2 : recEtaCert (.verified lim) r env d b a with
  | error err => rw [h2] at h; exact nomatch h
  | ok r2 =>
  rw [h2] at h
  dsimp only at h
  cases r2 with
  | true => exact (recEtaCert_bridge hw hd hi hio h2).symm
  | false =>
  cases h3 : structEtaCert r env d a b with
  | error err => rw [h3] at h; exact nomatch h
  | ok r3 =>
  rw [h3] at h
  dsimp only at h
  cases r3 with
  | true => exact structEtaCert_bridge hw hd hio h3
  | false =>
  cases h4 : structEtaCert r env d b a with
  | error err => rw [h4] at h; exact nomatch h
  | ok r4 =>
  rw [h4] at h
  dsimp only at h
  cases r4 with
  | true => exact .structEtaR (structEtaCert_bridge hw hd hio h4)
  | false =>
  cases h5 : structUnitCert r env d a b with
  | error err => rw [h5] at h; exact nomatch h
  | ok r5 =>
  rw [h5] at h
  dsimp only at h
  cases r5 with
  | true => exact structUnitCert_bridge hw hd hio h5
  | false => exact proofIrrel_bridge hw hio h

/-- The stuck comparison: one rule per exit. -/
theorem defeqStuck_bridge (hw : WhnfBridge env r.whnf) (hd :
    DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO) {d : Nat} {a b : Expr}
    (h : defeqStuck (.verified lim) r env d a b = .ok true) :
    DefEq env d a b := by
  cases defeqStuck_inv h with
  | fallback hs => exact stuckIrrel_bridge hw hd hi hio hs
  | fvar => exact .fvar
  | const hle => exact .const hle
  | spine hhd hls => exact .spine (hd hhd) (defEqList_bridge hd hls)
  | etaL he => exact etaCert_bridge hw hd hi hio he
  | etaR he => exact (etaCert_bridge hw hd hi hio he).symm

/-- **The lazy comparison**, piece by piece. -/
theorem defeqLazy_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO) {d : Nat} {a b : Expr}
    (h : defeqLazy (.verified lim) eager r env d a b = .ok true) :
    DefEq env d a b := by
  rcases defeqLazy_inv h with hq₀ | hpi | ⟨a', b', hwa, hwb, hrest⟩
  · exact quickDefEq_bridge hd hi hq₀
  · exact propIrrel_bridge hw hio hpi
  refine DefEq.redBoth (hwc hwa) (hwc hwb) ?_
  rcases hrest with hq | hl | ⟨a₁, b₁, hl, hpp | hst | ⟨a₂, b₂, hwa₂, hwb₂, hre⟩⟩
  · exact quickDefEq_bridge hd hi hq
  · exact lazyDeltaReduction_bridge hwc hw hd hi hl rfl
  · obtain ⟨ha, hb⟩ := lazyDeltaReduction_bridge hwc hw hd hi hl
    exact .redBoth ha hb (defeqProjPair_bridge hwc hd hi hpp)
  · obtain ⟨ha, hb⟩ := lazyDeltaReduction_bridge hwc hw hd hi hl
    exact .redBoth ha hb (defeqStuck_bridge hw hd hi hio hst)
  · obtain ⟨ha, hb⟩ := lazyDeltaReduction_bridge hwc hw hd hi hl
    exact .redBoth ha hb (.redBoth (hwc hwa₂) (hwc hwb₂) (hd hre))

/-- **The definitional-equality body is bridged**: the syntactic fast
path, the constructor shortcut (a side's head normal form is its reduct)
and the lazy comparison. -/
theorem defeqBody_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO) :
    DefEqBridge env (defeqBody (.verified lim) eager r env) := by
  intro d a b h
  rcases defeqBody_inv h with rfl | ⟨w, hwh, hl⟩ | ⟨w, hwh, hl⟩ | hl
  · exact .refl
  · exact .redL (hw hwh) (defeqLazy_bridge hwc hw hd hi hio hl)
  · exact .redR (hw hwh) (defeqLazy_bridge hwc hw hd hi hio hl)
  · exact defeqLazy_bridge hwc hw hd hi hio hl

end ConLeche.Rules
