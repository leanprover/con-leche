module

public import ConLeche.Verify.EnvExt.Whnf
public import ConLeche.Kernel.Inductives.BlockTail
import ConLeche.Verify.KnotInduct

/-!
# A run does not see an extension of the environment (task #480)

**The knot theorem**: `env₂` extends `env₁`, `e` resolves in `env₁`, and the knot at the
two environments is one run on `e`, at every entry point, and what it returns
resolves in `env₁` (`knot_ext`).  What the knot reads past the term in hand is `StoredFacts`:
every read is of a constant of a resolved term, of a stored term, or of a name such a constant's
record gives.  `reducedFormer_ext` is the consequence for a former: its reduct at an extension is the reduct
at the prefix, syntactically.
-/

@[expose] public section

namespace ConLeche.Verify

open ConLeche

variable {ω : Cmp} {env₁ env₂ : Env} {r₂ r₁ : CoreFns CheckM}

/-- What a lazy-delta step hands on resolves. -/
def DeltaRes (env : Env) : DeltaStep → Prop
  | .cont a b => Res env a ∧ Res env b
  | _ => True

/-- What the lazy-delta loop hands on resolves. -/
def LazyResRes (env : Env) : LazyRes → Prop
  | .unknown a b => Res env a ∧ Res env b
  | _ => True

theorem res_natPred {x e : Expr} (he : Res env₁ e) (h : e.natPred? = some x) : Res env₁ x := by
  cases e with
  | lit l =>
    cases l with
    | natVal n =>
      cases n with
      | zero => exact nomatch h
      | succ k =>
        obtain rfl := Option.some.inj h
        simpa [Res, Expr.constsResolve] using he
    | strVal _ => exact nomatch h
  | app f a =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        simp only [Expr.natPred?] at h
        split at h
        · obtain rfl := Option.some.inj h
          exact (res_app.mp he).2
        · exact nomatch h
      | cons _ _ => simp [Expr.natPred?] at h
    | _ => simp [Expr.natPred?] at h
  | _ => exact nomatch h

theorem res_binderPair {lam : Bool} {a b t₁ b₁ t₂ b₂ : Expr} (ha : Res env₁ a) (hb : Res env₁ b)
    (h : Expr.binderPair? lam a b = some (t₁, b₁, t₂, b₂)) :
    Res env₁ t₁ ∧ Res env₁ b₁ ∧ Res env₁ t₂ ∧ Res env₁ b₂ := by
  cases lam <;> cases a <;> cases b <;>
    simp only [Expr.binderPair?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  · exact ⟨(res_forall.mp ha).1, (res_forall.mp ha).2, (res_forall.mp hb).1, (res_forall.mp hb).2⟩
  · exact ⟨(res_lam.mp ha).1, (res_lam.mp ha).2, (res_lam.mp hb).1, (res_lam.mp hb).2⟩

section Bodies

variable (K : KR ω env₁ r₂ r₁) (d : Nat) (mode : CheckMode)
include K

theorem defeqSpine_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (defeqSpine r₂ env₂ d a b) (defeqSpine r₁ env₁ d a b) := by
  unfold defeqSpine
  cases a.getAppFn with
  | const n us =>
    cases b.getAppFn with
    | const n' us' =>
      dsimp only
      refine Rel.ite (fun _ => ?_) fun _ => Rel.ok trivial
      cases Level.isEquivList us us' with
      | none => exact Rel.ok trivial
      | some v =>
        cases v with
        | false => exact Rel.ok trivial
        | true =>
          exact defEqList_rel K d _ _ (fun x hx => res_getAppArgs ha x (List.mem_reverse.mp hx))
            (fun x hx => res_getAppArgs hb x (List.mem_reverse.mp hx))
    | _ => exact Rel.ok trivial
  | _ => exact Rel.ok trivial

theorem defeqBindersInner_rel (lam : Bool) {b₁ b₂ : Expr} (h₁ : Res env₁ b₁)
    (h₂ : Res env₁ b₂) :
    Rel ω TT (defeqBindersInner mode r₂ lam d b₁ b₂) (defeqBindersInner mode r₁ lam d b₁ b₂) := by
  unfold defeqBindersInner
  refine Rel.bind (K.defeq (d + 1) h₁ h₂) fun v _ => ?_
  refine Rel.iteB v (fun _ => ?_) fun _ => Rel.ok trivial
  dsimp only
  refine Rel.ite (fun _ => ?_) fun _ => Rel.ok trivial
  refine Rel.bind (K.infer (d + 1) h₁) fun t₁ ht₁ => Rel.bind (K.infer (d + 1) h₂) fun t₂ ht₂ =>
    Rel.bind (K.defeq (d + 1) ht₁ ht₂) fun v' _ => ?_
  exact Rel.iteB v' (fun _ => Rel.ok trivial) fun _ => Rel.ok trivial

theorem defeqDomain_rel {fvs : List Expr} {ty₁ ty₂ dom₂ : Expr} (hfv : ∀ v ∈ fvs, Res env₁ v)
    (h₁ : Res env₁ ty₁) (hd : Res env₁ dom₂) :
    Rel ω TT (defeqDomain r₂ d fvs ty₁ ty₂ dom₂) (defeqDomain r₁ d fvs ty₁ ty₂ dom₂) := by
  unfold defeqDomain
  exact Rel.ite (fun _ => Rel.ok trivial) fun _ => K.defeq d (res_instantiateList hfv 0 h₁) hd

omit K in
theorem defeqBinders_rel (K : KR ω env₁ r₂ r₁) (mode : CheckMode) (lam : Bool) :
    ∀ (fuel d : Nat) {fvs : List Expr} {ty₁ body₁ ty₂ body₂ : Expr}, (∀ v ∈ fvs, Res env₁ v) →
      Res env₁ ty₁ → Res env₁ body₁ → Res env₁ ty₂ → Res env₁ body₂ →
      Rel ω TT (defeqBinders mode r₂ lam fuel d fvs ty₁ body₁ ty₂ body₂)
        (defeqBinders mode r₁ lam fuel d fvs ty₁ body₁ ty₂ body₂)
  | fuel, d, fvs, ty₁, body₁, ty₂, body₂, hfv, h₁, hb₁, h₂, hb₂ => by
    unfold defeqBinders
    have hd₂ : Res env₁ (ty₂.instantiateList fvs) := res_instantiateList hfv 0 h₂
    refine Rel.bind (defeqDomain_rel K d hfv h₁ hd₂) fun v _ => ?_
    refine Rel.iteB v (fun _ => ?_) fun _ => Rel.ok trivial
    have hfv' : ∀ v ∈ Expr.fvar d (ty₂.instantiateList fvs) :: fvs, Res env₁ v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact res_fvar.mpr hd₂
      · exact hfv v hv
    have ho₁ := res_instantiateList hfv' 0 hb₁
    have ho₂ := res_instantiateList hfv' 0 hb₂
    dsimp only
    cases fuel with
    | zero => exact defeqBindersInner_rel K d mode lam ho₁ ho₂
    | succ fuel =>
      cases hp : Expr.binderPair? lam body₁ body₂ with
      | none => exact defeqBindersInner_rel K d mode lam ho₁ ho₂
      | some q =>
        obtain ⟨ty₁', body₁', ty₂', body₂'⟩ := q
        dsimp only
        obtain ⟨h₃, h₄, h₅, h₆⟩ := res_binderPair hb₁ hb₂ hp
        exact defeqBinders_rel K mode lam fuel (d + 1) hfv' h₃ h₄ h₅ h₆

theorem quickDefEq_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (quickDefEq mode r₂ d a b) (quickDefEq mode r₁ d a b) := by
  unfold quickDefEq
  refine Rel.ite (fun _ => Rel.ok trivial) fun _ => ?_
  cases a <;> cases b <;> first
    | exact Rel.ok trivial
    | exact Rel.bind Rel.triv fun _ _ => Rel.ok trivial
    | exact Rel.bind (defeqBinders_rel K mode true _ d (fun _ h => nomatch h)
        (res_lam.mp ha).1 (res_lam.mp ha).2 (res_lam.mp hb).1 (res_lam.mp hb).2)
        fun _ _ => Rel.ok trivial
    | exact Rel.bind (defeqBinders_rel K mode false _ d (fun _ h => nomatch h)
        (res_forall.mp ha).1 (res_forall.mp ha).2 (res_forall.mp hb).1 (res_forall.mp hb).2)
        fun _ _ => Rel.ok trivial

theorem defeqOffset_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (defeqOffset r₂ d a b) (defeqOffset r₁ d a b) := by
  unfold defeqOffset
  refine Rel.ite (fun _ => Rel.ok trivial) fun _ => Rel.ite (fun _ => Rel.ok trivial) fun _ => ?_
  cases hpa : a.natPred? with
  | none => exact Rel.ok trivial
  | some x =>
    cases hpb : b.natPred? with
    | none => exact Rel.ok trivial
    | some y =>
      exact Rel.bind (K.defeq d (res_natPred ha hpa) (res_natPred hb hpb)) fun _ _ => Rel.ok trivial

theorem tryUnfoldProjApp_rel {e : Expr} (he : Res env₁ e) :
    Rel ω (ResO env₁) (tryUnfoldProjApp r₂ d e) (tryUnfoldProjApp r₁ d e) := by
  unfold tryUnfoldProjApp
  refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
  refine Rel.bind (K.whnfCore false d he) fun e' he' => ?_
  exact Rel.ite (fun _ => Rel.ok resO_none) fun _ =>
    Rel.ok fun x h => (Option.some.inj h) ▸ he'

theorem deltaQuick_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω (DeltaRes env₁) (deltaQuick mode r₂ d a b) (deltaQuick mode r₁ d a b) := by
  unfold deltaQuick
  refine Rel.bind (quickDefEq_rel K d mode ha hb) fun o _ => ?_
  cases o with
  | none => exact Rel.ok ⟨ha, hb⟩
  | some v => cases v <;> exact Rel.ok trivial

variable (hx : EnvExt env₁ env₂)
include hx

/-- The unfolding of one side, then the cheap normalization and the easy cases. -/
theorem deltaLeft_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω (DeltaRes env₁)
      (match unfoldDefinition env₂ a with
       | some a₂ => do
         let a₃ ← r₂.whnfCore true d a₂
         deltaQuick mode r₂ d a₃ b
       | none => pure .unknown)
      (match unfoldDefinition env₁ a with
       | some a₂ => do
         let a₃ ← r₁.whnfCore true d a₂
         deltaQuick mode r₁ d a₃ b
       | none => pure .unknown) := by
  rw [unfoldDefinition_ext hx ha]
  cases hu : unfoldDefinition env₁ a with
  | none => exact Rel.ok trivial
  | some a₂ =>
    exact Rel.bind (K.whnfCore true d (res_unfoldDefinition hx ha hu)) fun a₃ ha₃ =>
      deltaQuick_rel K d mode ha₃ hb

theorem deltaRight_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω (DeltaRes env₁)
      (match unfoldDefinition env₂ b with
       | some b₂ => do
         let b₃ ← r₂.whnfCore true d b₂
         deltaQuick mode r₂ d a b₃
       | none => pure .unknown)
      (match unfoldDefinition env₁ b with
       | some b₂ => do
         let b₃ ← r₁.whnfCore true d b₂
         deltaQuick mode r₁ d a b₃
       | none => pure .unknown) := by
  rw [unfoldDefinition_ext hx hb]
  cases hu : unfoldDefinition env₁ b with
  | none => exact Rel.ok trivial
  | some b₂ =>
    exact Rel.bind (K.whnfCore true d (res_unfoldDefinition hx hb hu)) fun b₃ hb₃ =>
      deltaQuick_rel K d mode ha hb₃

theorem lazyDeltaStep_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω (DeltaRes env₁) (lazyDeltaStep mode r₂ env₂ d a b) (lazyDeltaStep mode r₁ env₁ d a b) := by
  unfold lazyDeltaStep
  rw [unfoldableHead_ext hx ha, unfoldableHead_ext hx hb]
  cases unfoldableHead env₁ a with
  | false =>
    cases unfoldableHead env₁ b with
    | false => exact Rel.ok trivial
    | true =>
      refine Rel.bind (tryUnfoldProjApp_rel K d ha) fun o ho => ?_
      cases o with
      | some a₂ => exact deltaQuick_rel K d mode (ho _ rfl) hb
      | none => exact deltaRight_rel K d mode hx ha hb
  | true =>
    cases unfoldableHead env₁ b with
    | false =>
      refine Rel.bind (tryUnfoldProjApp_rel K d hb) fun o ho => ?_
      cases o with
      | some b₂ => exact deltaQuick_rel K d mode ha (ho _ rfl)
      | none => exact deltaLeft_rel K d mode hx ha hb
    | true =>
      dsimp only
      rw [headHint_ext hx ha, headHint_ext hx hb]
      refine Rel.ite (fun _ => deltaLeft_rel K d mode hx ha hb) fun _ =>
        Rel.ite (fun _ => deltaRight_rel K d mode hx ha hb) fun _ => ?_
      refine Rel.bind (Q := TT) (Rel.ite (fun _ => defeqSpine_rel K d ha hb)
        fun _ => Rel.ok trivial) fun v _ => ?_
      refine Rel.iteB v (fun _ => Rel.ok trivial) fun _ => ?_
      rw [unfoldDefinition_ext hx ha, unfoldDefinition_ext hx hb]
      cases hua : unfoldDefinition env₁ a with
      | none => exact Rel.ok trivial
      | some a₂ =>
        cases hub : unfoldDefinition env₁ b with
        | none => exact Rel.ok trivial
        | some b₂ =>
          exact Rel.bind (K.whnfCore true d (res_unfoldDefinition hx ha hua)) fun a₃ ha₃ =>
            Rel.bind (K.whnfCore true d (res_unfoldDefinition hx hb hub)) fun b₃ hb₃ =>
              deltaQuick_rel K d mode ha₃ hb₃

omit K hx in
theorem lazyDeltaReduction_rel (K : KR ω env₁ r₂ r₁) (d : Nat) (mode : CheckMode)
    (hx : EnvExt env₁ env₂) (eager : Bool) :
    ∀ (n : Nat) {a b : Expr}, Res env₁ a → Res env₁ b →
      Rel ω (LazyResRes env₁) (lazyDeltaReduction mode eager r₂ env₂ d n a b)
        (lazyDeltaReduction mode eager r₁ env₁ d n a b)
  | 0, _, _, _, _ => Rel.err _
  | n + 1, a, b, ha, hb => by
    simp only [lazyDeltaReduction]
    refine Rel.bind (defeqOffset_rel K d ha hb) fun o _ => ?_
    cases o with
    | some v => exact Rel.ok trivial
    | none =>
      dsimp only
      refine Rel.bind (Q := ResO env₁) (Rel.ite (fun _ => reduceNat_rel K d hx ha)
        fun _ => Rel.ok resO_none) fun o ho => ?_
      cases o with
      | some a₂ =>
        exact Rel.bind (K.defeq d (ho _ rfl) hb) fun _ _ => Rel.ok trivial
      | none =>
        dsimp only
        refine Rel.bind (Q := ResO env₁) (Rel.ite (fun _ => reduceNat_rel K d hx hb)
          fun _ => Rel.ok resO_none) fun o' ho' => ?_
        cases o' with
        | some b₂ =>
          exact Rel.bind (K.defeq d ha (ho' _ rfl)) fun _ _ => Rel.ok trivial
        | none =>
          dsimp only
          refine Rel.bind (lazyDeltaStep_rel K d mode hx ha hb) fun st hst => ?_
          cases st with
          | cont a' b' => exact lazyDeltaReduction_rel K d mode hx eager n hst.1 hst.2
          | eq => exact Rel.ok trivial
          | diff => exact Rel.ok trivial
          | unknown => exact Rel.ok ⟨ha, hb⟩

omit K hx in
theorem lazyDeltaProjReduction_rel (K : KR ω env₁ r₂ r₁) (d : Nat) (mode : CheckMode)
    (hx : EnvExt env₁ env₂) {sn : Name} (i : Nat) (hsn : (env₁.find? sn).isSome = true) :
    ∀ (n : Nat) {a b : Expr}, Res env₁ a → Res env₁ b →
      Rel ω TT (lazyDeltaProjReduction mode r₂ env₂ d sn i n a b)
        (lazyDeltaProjReduction mode r₁ env₁ d sn i n a b)
  | 0, _, _, _, _ => Rel.err _
  | n + 1, a, b, ha, hb => by
    simp only [lazyDeltaProjReduction]
    have htail : Rel ω TT
        (do match ← reduceProjCore mode r₂ env₂ d sn i a with
          | some x =>
            match ← reduceProjCore mode r₂ env₂ d sn i b with
            | some y => r₂.defeq d x y
            | none => r₂.defeq d a b
          | none => r₂.defeq d a b)
        (do match ← reduceProjCore mode r₁ env₁ d sn i a with
          | some x =>
            match ← reduceProjCore mode r₁ env₁ d sn i b with
            | some y => r₁.defeq d x y
            | none => r₁.defeq d a b
          | none => r₁.defeq d a b) := by
      refine Rel.bind (reduceProjCore_rel K d hx mode i hsn ha) fun o ho => ?_
      cases o with
      | none => exact K.defeq d ha hb
      | some x =>
        refine Rel.bind (reduceProjCore_rel K d hx mode i hsn hb) fun o' ho' => ?_
        cases o' with
        | none => exact K.defeq d ha hb
        | some y => exact K.defeq d (ho _ rfl) (ho' _ rfl)
    refine Rel.bind (lazyDeltaStep_rel K d mode hx ha hb) fun st hst => ?_
    cases st with
    | cont a' b' => exact lazyDeltaProjReduction_rel K d mode hx i hsn n hst.1 hst.2
    | eq => exact Rel.ok trivial
    | diff => exact htail
    | unknown => exact htail

theorem defeqProjPair_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (defeqProjPair mode r₂ env₂ d a b) (defeqProjPair mode r₁ env₁ d a b) := by
  unfold defeqProjPair
  cases a <;> cases b <;> first
    | exact Rel.ok trivial
    | exact Rel.ite (fun _ => lazyDeltaProjReduction_rel K d mode hx _ (res_proj.mp ha).1 _
        (res_proj.mp ha).2 (res_proj.mp hb).2) fun _ => Rel.ok trivial

theorem defeqStuck_rel {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (defeqStuck mode r₂ env₂ d a b) (defeqStuck mode r₁ env₁ d a b) := by
  have hst := fun {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) => stuckIrrel_rel K d hx ha hb
  have hlam : ∀ {t body c : Expr} (_ : Res env₁ t) (_ : Res env₁ body) (_ : Res env₁ c),
      Rel ω TT (do
          if ← etaCert mode r₂ env₂ d t body c then pure true
          else stuckIrrel r₂ env₂ d (.lam t body) c)
        (do
          if ← etaCert mode r₁ env₁ d t body c then pure true
          else stuckIrrel r₁ env₁ d (.lam t body) c) := fun ht hbo hc =>
    Rel.bind (etaCert_rel K d mode ht hbo hc) fun v _ =>
      Rel.iteB v (fun _ => Rel.ok trivial) fun _ => hst (res_lam.mpr ⟨ht, hbo⟩) hc
  have hlam' : ∀ {t body c : Expr} (_ : Res env₁ t) (_ : Res env₁ body) (_ : Res env₁ c),
      Rel ω TT (do
          if ← etaCert mode r₂ env₂ d t body c then pure true
          else stuckIrrel r₂ env₂ d c (.lam t body))
        (do
          if ← etaCert mode r₁ env₁ d t body c then pure true
          else stuckIrrel r₁ env₁ d c (.lam t body)) := fun ht hbo hc =>
    Rel.bind (etaCert_rel K d mode ht hbo hc) fun v _ =>
      Rel.iteB v (fun _ => Rel.ok trivial) fun _ => hst hc (res_lam.mpr ⟨ht, hbo⟩)
  unfold defeqStuck
  cases a with
  | lit l =>
    cases b with
    | app f x =>
      cases l with
      | natVal _ => exact hst ha hb
      | strVal st =>
        cases f with
        | const cO usO =>
          dsimp only
          rw [strLit_of_res hx ha]
          exact Rel.ite (fun _ => K.defeq d (res_strLitToConstructor ha) hb) fun _ => hst ha hb
        | _ => exact hst ha hb
    | lam t body => exact hlam' (res_lam.mp hb).1 (res_lam.mp hb).2 ha
    | _ => exact hst ha hb
  | app f x =>
    cases b with
    | lit l =>
      cases l with
      | natVal _ => exact hst ha hb
      | strVal st =>
        cases f with
        | const cO usO =>
          dsimp only
          rw [strLit_of_res hx hb]
          exact Rel.ite (fun _ => K.defeq d ha (res_strLitToConstructor hb)) fun _ => hst ha hb
        | _ => exact hst ha hb
    | app f₂ x₂ =>
      dsimp only
      refine Rel.ite (fun _ => ?_) fun _ => hst ha hb
      refine Rel.bind (K.defeq d (res_getAppFn ha) (res_getAppFn hb)) fun v _ => ?_
      refine Rel.iteB v (fun _ => ?_) fun _ => hst ha hb
      refine Rel.bind (defEqList_rel K d _ _ (res_getAppArgs ha) (res_getAppArgs hb)) fun v' _ => ?_
      exact Rel.iteB v' (fun _ => Rel.ok trivial) fun _ => hst ha hb
    | lam t body => exact hlam' (res_lam.mp hb).1 (res_lam.mp hb).2 ha
    | _ => exact hst ha hb
  | fvar i ty₁ =>
    cases b with
    | fvar j ty₂ => exact Rel.ite (fun _ => Rel.ok trivial) fun _ => hst ha hb
    | lam t body => exact hlam' (res_lam.mp hb).1 (res_lam.mp hb).2 ha
    | _ => exact hst ha hb
  | const n us =>
    cases b with
    | const n' us' =>
      dsimp only
      refine Rel.ite (fun _ => ?_) fun _ => hst ha hb
      refine Rel.bind Rel.triv fun v _ => ?_
      exact Rel.iteB v (fun _ => Rel.ok trivial) fun _ => hst ha hb
    | lam t body => exact hlam' (res_lam.mp hb).1 (res_lam.mp hb).2 ha
    | _ => exact hst ha hb
  | lam t body =>
    exact hlam (res_lam.mp ha).1 (res_lam.mp ha).2 hb
  | _ =>
    cases b with
    | lam t body => exact hlam' (res_lam.mp hb).1 (res_lam.mp hb).2 ha
    | _ => exact hst ha hb

theorem defeqLazy_rel (eager : Bool) {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (defeqLazy mode eager r₂ env₂ d a b) (defeqLazy mode eager r₁ env₁ d a b) := by
  unfold defeqLazy
  refine Rel.bind (quickDefEq_rel K d mode ha hb) fun o _ => ?_
  cases o with
  | some v => exact Rel.ok trivial
  | none =>
    dsimp only
    refine Rel.bind (propIrrel_rel K d hx ha hb) fun p _ => ?_
    refine Rel.iteB p (fun _ => Rel.ok trivial) fun _ => ?_
    refine Rel.bind (K.whnfCore true d ha) fun a' ha' => Rel.bind (K.whnfCore true d hb) fun b' hb' => ?_
    refine Rel.bind (quickDefEq_rel K d mode ha' hb') fun o' _ => ?_
    cases o' with
    | some v => exact Rel.ok trivial
    | none =>
      dsimp only
      refine Rel.bind (lazyDeltaReduction_rel K d mode hx eager _ ha' hb') fun lz hlz => ?_
      cases lz with
      | verdict v => exact Rel.ok trivial
      | unknown a₁ b₁ =>
        obtain ⟨ha₁, hb₁⟩ := hlz
        dsimp only
        refine Rel.bind (defeqProjPair_rel K d mode hx ha₁ hb₁) fun q _ => ?_
        refine Rel.iteB q (fun _ => Rel.ok trivial) fun _ => ?_
        refine Rel.ite (fun _ => defeqStuck_rel K d mode hx ha₁ hb₁) fun _ => ?_
        refine Rel.bind (K.whnfCore false d ha₁) fun a₂ ha₂ =>
          Rel.bind (K.whnfCore false d hb₁) fun b₂ hb₂ => ?_
        exact Rel.ite (fun _ => defeqStuck_rel K d mode hx ha₁ hb₁) fun _ => K.defeq d ha₂ hb₂

theorem defeqBody_rel (eager : Bool) {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel ω TT (defeqBody mode eager r₂ env₂ d a b) (defeqBody mode eager r₁ env₁ d a b) := by
  unfold defeqBody
  refine Rel.ite (fun _ => Rel.ok trivial) fun _ => ?_
  rw [ctorTargetFor_ext hx hb, ctorTargetFor_ext hx ha]
  split
  · refine Rel.bind (K.whnf d ha) fun w hw => ?_
    rw [ctorHeadAgainst_ext hx hw]
    split
    · exact defeqLazy_rel K d mode hx eager hw hb
    · exact Rel.ok trivial
    · exact defeqLazy_rel K d mode hx eager ha hb
  · split
    · refine Rel.bind (K.whnf d hb) fun w hw => ?_
      rw [ctorHeadAgainst_ext hx hw]
      split
      · exact defeqLazy_rel K d mode hx eager ha hw
      · exact Rel.ok trivial
      · exact defeqLazy_rel K d mode hx eager ha hb
    · exact defeqLazy_rel K d mode hx eager ha hb

end Bodies

/-! ## The knot

The knots at the two environments are two least fixed points, so they are related by two
fixpoint inductions, one per environment, each comparing the approximations of its knot with
the other knot in the flat order: below the knot at `env₂` (`knot_ext_ge`, which also gives that
the knot at `env₁` returns resolved terms), and below the knot at `env₁` (`knot_ext_le`).  The
bodies are related at either comparison (`Rel ω`), so both steps are the body lemmas above;
antisymmetry gives the equality. -/

section Knot
open Lean.Order

/-- A true proposition is admissible. -/
theorem admissible_true {α : Sort u} [CCPO α] {C : Prop} (hC : C) : admissible (fun _ : α => C) :=
  (funext fun _ => propext ⟨fun _ => trivial, fun _ => hC⟩ : (fun _ : α => C) = fun _ => True) ▸
    admissible_const_true

/-- A run below a fixed run, its successes satisfying `P`, is admissible. -/
theorem Rel.admissible_ge {α : Type} (P : α → Prop) (g : CheckM α) :
    admissible (fun x => Rel .ge P g x) :=
  admissible_and _ _ (ConLeche.admissible_le g)
    (admissible_pi _ fun y => CheckM.admissible_eq_ok (P y) y)

/-- A run below a fixed run whose successes satisfy `P` is admissible. -/
theorem Rel.admissible_le {α : Type} (P : α → Prop) (g : CheckM α)
    (hg : ∀ y, g = .ok y → P y) : admissible (fun x => Rel .le P x g) :=
  admissible_and _ _ (ConLeche.admissible_le g) (admissible_true hg)

/-- An admissible predicate under a hypothesis is admissible. -/
theorem admissible_imp {α : Sort u} [CCPO α] {p : Prop} {Q : p → α → Prop}
    (h : ∀ hp, admissible (Q hp)) : admissible (fun x => ∀ hp : p, Q hp x) :=
  admissible_pi (fun x hp => Q hp x) h

/-- A slot predicate at a two-argument slot (depth, term), pointwise admissible. -/
theorem admissible_slot2 {γ : Type} (Q : Nat → Expr → CheckM γ → Prop)
    (h : ∀ d e, admissible (Q d e)) :
    admissible (fun f : Nat → Expr → CheckM γ => ∀ d e, Q d e (f d e)) :=
  admissible_pi_apply (P := fun d (g : Expr → CheckM γ) => ∀ e, Q d e (g e))
    fun d => admissible_pi_apply (P := fun e x => Q d e x) (h d)

/-- A slot predicate at a three-argument slot, pointwise admissible. -/
theorem admissible_slot3 {γ C : Type} (Q : Nat → Expr → C → CheckM γ → Prop)
    (h : ∀ d e c, admissible (Q d e c)) :
    admissible (fun f : Nat → Expr → C → CheckM γ => ∀ d e c, Q d e c (f d e c)) :=
  admissible_pi_apply (P := fun d (g : Expr → C → CheckM γ) => ∀ e c, Q d e c (g e c))
    fun d => admissible_pi_apply (P := fun e (g : C → CheckM γ) => ∀ c, Q d e c (g c))
      fun e => admissible_pi_apply (P := fun c x => Q d e c x) (h d e)

/-- Two one-sided comparisons are the same run. -/
theorem Rel.of_le_ge {α : Type} {P : α → Prop} {x₂ x₁ : CheckM α} (h₁ : Rel .le P x₂ x₁)
    (h₂ : Rel .ge P x₂ x₁) : Rel .eq P x₂ x₁ :=
  ⟨PartialOrder.rel_antisymm h₁.1 h₂.1, h₂.2⟩

variable (mode : CheckMode) (hx : EnvExt env₁ env₂)
include hx

/-- **The knot at `env₁` lies below the knot at an extension**, on resolved terms, and returns
resolved terms (fixpoint induction at `env₁`). -/
theorem knot_ext_ge : ∀ eager : Bool,
    KR .ge env₁ (pureFns mode eager env₂) (pureFns mode eager env₁) := by
  have h := knot_induct mode env₁
    (fun eager wc => ∀ d e c, Res env₁ e →
      Rel .ge (Res env₁) (whnfCore mode eager env₂ d e c) (wc d e c))
    (fun eager wh => ∀ d e, Res env₁ e → Rel .ge (Res env₁) (whnf mode eager env₂ d e) (wh d e))
    (fun eager inf => ∀ d e, Res env₁ e →
      Rel .ge (Res env₁) (inferTypeCore mode eager env₂ d e) (inf d e))
    (fun eager io => ∀ d e, Res env₁ e →
      Rel .ge (Res env₁) (inferTypeIO mode eager env₂ d e) (io d e))
    (fun eager dq => ∀ d a b, Res env₁ a → Res env₁ b →
      Rel .ge TT (isDefEqCore mode eager env₂ d a b) (dq d a b))
    (fun eager => admissible_slot3 (fun d e c x => Res env₁ e →
        Rel .ge (Res env₁) (whnfCore mode eager env₂ d e c) x)
      fun _ _ _ => admissible_imp fun _ => Rel.admissible_ge _ _)
    (fun eager => admissible_slot2 (fun d e x => Res env₁ e →
        Rel .ge (Res env₁) (whnf mode eager env₂ d e) x)
      fun _ _ => admissible_imp fun _ => Rel.admissible_ge _ _)
    (fun eager => admissible_slot2 (fun d e x => Res env₁ e →
        Rel .ge (Res env₁) (inferTypeCore mode eager env₂ d e) x)
      fun _ _ => admissible_imp fun _ => Rel.admissible_ge _ _)
    (fun eager => admissible_slot2 (fun d e x => Res env₁ e →
        Rel .ge (Res env₁) (inferTypeIO mode eager env₂ d e) x)
      fun _ _ => admissible_imp fun _ => Rel.admissible_ge _ _)
    (fun eager => admissible_slot3 (fun d a b x => Res env₁ a → Res env₁ b →
        Rel .ge TT (isDefEqCore mode eager env₂ d a b) x)
      fun _ _ _ => admissible_imp fun _ => admissible_imp fun _ => Rel.admissible_ge _ _)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d e c he => by
      have K : KR .ge env₁ (pureFns mode eager env₂) (knotRec wc io dq inf wh eager) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [whnfCore_unfold]
      exact whnfCoreBody_rel K d hx mode c he)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d e he => by
      have K : KR .ge env₁ (pureFns mode eager env₂) (knotRec wc io dq inf wh eager) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [whnf_unfold]
      exact whnfLoop_rel K d hx _ he)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d e he => by
      have K : KR .ge env₁ (pureFns mode eager env₂) (knotRec wc io dq inf wh eager) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [inferTypeCore_unfold]
      exact inferBody_rel K hx d he)
    (fun wc io dq wh hwc hio hdq hwh eager d e he => by
      -- the io body reads the io view: its `infer` slot is the io slot
      have K : KR .ge env₁ (pureFns mode eager env₂).ioView (knotRec wc io dq io wh eager) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hio eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [inferTypeIO_unfold]
      exact inferBodyIO_rel K hx d he)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d a b ha hb => by
      have K : KR .ge env₁ (pureFns mode eager env₂) (knotRec wc io dq inf wh eager) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [isDefEqCore_unfold]
      exact defeqBody_rel K d mode hx eager ha hb)
  intro eager
  obtain ⟨hwc, hwh, hinf, hdq, hio⟩ := h eager
  exact ⟨fun c d _ he => hwc d _ c he, fun d _ he => hwh d _ he, fun d _ he => hinf d _ he,
    fun d _ he => hio d _ he, fun d _ _ ha hb => hdq d _ _ ha hb,
    fun d _ _ ha hb => (h true).2.2.2.1 d _ _ ha hb⟩

/-- **The knot at an extension lies below the knot at `env₁`**, on resolved terms (fixpoint
induction at `env₂`; what the knot at `env₁` returns resolves by `knot_ext_ge`). -/
theorem knot_ext_le : ∀ eager : Bool,
    KR .le env₁ (pureFns mode eager env₂) (pureFns mode eager env₁) := by
  have G := knot_ext_ge mode hx
  have h := knot_induct mode env₂
    (fun eager wc => ∀ d e c, Res env₁ e →
      Rel .le (Res env₁) (wc d e c) (whnfCore mode eager env₁ d e c))
    (fun eager wh => ∀ d e, Res env₁ e → Rel .le (Res env₁) (wh d e) (whnf mode eager env₁ d e))
    (fun eager inf => ∀ d e, Res env₁ e →
      Rel .le (Res env₁) (inf d e) (inferTypeCore mode eager env₁ d e))
    (fun eager io => ∀ d e, Res env₁ e →
      Rel .le (Res env₁) (io d e) (inferTypeIO mode eager env₁ d e))
    (fun eager dq => ∀ d a b, Res env₁ a → Res env₁ b →
      Rel .le TT (dq d a b) (isDefEqCore mode eager env₁ d a b))
    (fun eager => admissible_slot3 (fun d e c x => Res env₁ e →
        Rel .le (Res env₁) x (whnfCore mode eager env₁ d e c))
      fun d _ c => admissible_imp fun he => Rel.admissible_le _ _ ((G eager).whnfCore c d he).2)
    (fun eager => admissible_slot2 (fun d e x => Res env₁ e →
        Rel .le (Res env₁) x (whnf mode eager env₁ d e))
      fun d _ => admissible_imp fun he => Rel.admissible_le _ _ ((G eager).whnf d he).2)
    (fun eager => admissible_slot2 (fun d e x => Res env₁ e →
        Rel .le (Res env₁) x (inferTypeCore mode eager env₁ d e))
      fun d _ => admissible_imp fun he => Rel.admissible_le _ _ ((G eager).infer d he).2)
    (fun eager => admissible_slot2 (fun d e x => Res env₁ e →
        Rel .le (Res env₁) x (inferTypeIO mode eager env₁ d e))
      fun d _ => admissible_imp fun he => Rel.admissible_le _ _ ((G eager).inferIO d he).2)
    (fun eager => admissible_slot3 (fun d a b x => Res env₁ a → Res env₁ b →
        Rel .le TT x (isDefEqCore mode eager env₁ d a b))
      fun _ _ _ => admissible_imp fun _ => admissible_imp fun _ =>
        Rel.admissible_le _ _ fun _ _ => trivial)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d e c he => by
      have K : KR .le env₁ (knotRec wc io dq inf wh eager) (pureFns mode eager env₁) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [whnfCore_unfold]
      exact whnfCoreBody_rel K d hx mode c he)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d e he => by
      have K : KR .le env₁ (knotRec wc io dq inf wh eager) (pureFns mode eager env₁) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [whnf_unfold]
      exact whnfLoop_rel K d hx _ he)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d e he => by
      have K : KR .le env₁ (knotRec wc io dq inf wh eager) (pureFns mode eager env₁) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [inferTypeCore_unfold]
      exact inferBody_rel K hx d he)
    (fun wc io dq wh hwc hio hdq hwh eager d e he => by
      have K : KR .le env₁ (knotRec wc io dq io wh eager) (pureFns mode eager env₁).ioView :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hio eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [inferTypeIO_unfold]
      exact inferBodyIO_rel K hx d he)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager d a b ha hb => by
      have K : KR .le env₁ (knotRec wc io dq inf wh eager) (pureFns mode eager env₁) :=
        ⟨fun c d _ he => hwc eager d _ c he, fun d _ he => hwh eager d _ he,
          fun d _ he => hinf eager d _ he, fun d _ he => hio eager d _ he,
          fun d _ _ ha hb => hdq eager d _ _ ha hb, fun d _ _ ha hb => hdq true d _ _ ha hb⟩
      rw [isDefEqCore_unfold]
      exact defeqBody_rel K d mode hx eager ha hb)
  intro eager
  obtain ⟨hwc, hwh, hinf, hdq, hio⟩ := h eager
  exact ⟨fun c d _ he => hwc d _ c he, fun d _ he => hwh d _ he, fun d _ he => hinf d _ he,
    fun d _ he => hio d _ he, fun d _ _ ha hb => hdq d _ _ ha hb,
    fun d _ _ ha hb => (h true).2.2.2.1 d _ _ ha hb⟩

/-- **The knot theorem.**  At either flag, the knot at an extension is the knot at `env₁` on
terms resolving in `env₁`. -/
theorem knot_ext (eager : Bool) :
    KR .eq env₁ (pureFns mode eager env₂) (pureFns mode eager env₁) :=
  have L := knot_ext_le mode hx eager
  have G := knot_ext_ge mode hx eager
  ⟨fun c d _ he => (L.whnfCore c d he).of_le_ge (G.whnfCore c d he),
    fun d _ he => (L.whnf d he).of_le_ge (G.whnf d he),
    fun d _ he => (L.infer d he).of_le_ge (G.infer d he),
    fun d _ he => (L.inferIO d he).of_le_ge (G.inferIO d he),
    fun d _ _ ha hb => (L.defeq d ha hb).of_le_ge (G.defeq d ha hb),
    fun d _ _ ha hb => (L.defeqE d ha hb).of_le_ge (G.defeqE d ha hb)⟩

end Knot

/-- The telescope walk of a former, at an extension. -/
theorem whnfTelescope_ext (hx : EnvExt env₁ env₂) :
    ∀ (n i : Nat) {e : Expr}, Res env₁ e →
      whnfTelescope (pureOps .verified) env₂ i n e =
        whnfTelescope (pureOps .verified) env₁ i n e
  | 0, i, e, he => by
    unfold whnfTelescope
    obtain ⟨hw, -⟩ := (knot_ext .verified hx false).whnf i he
    have hw' : (pureOps .verified).whnf env₂ i e = (pureOps .verified).whnf env₁ i e := hw
    rw [hw']
  | n + 1, i, e, he => by
    unfold whnfTelescope
    obtain ⟨hw, hP⟩ := (knot_ext .verified hx false).whnf i he
    have hw' : (pureOps .verified).whnf env₂ i e = (pureOps .verified).whnf env₁ i e := hw
    rw [hw']
    cases hr : (pureOps .verified).whnf env₁ i e with
    | error _ => rfl
    | ok w =>
      have hres : Res env₁ w := hP w hr
      cases w with
      | forallE dom body =>
        obtain ⟨hd, hb⟩ := res_forall.mp hres
        have := whnfTelescope_ext hx n (i + 1) (res_open (d := i) hd hb)
        simp only [bind, Except.bind]
        rw [this]
      | _ => rfl

/-- **A former's reduct at an extension is the one at the prefix.** -/
theorem reducedFormer_ext {envB env : Env} (hx : EnvExt envB env)
    {cv : ConstantVal} {n : Nat} {f : ConstantVal} (hr : cv.type.constsResolve envB = true)
    (h : reducedFormer (pureOps .verified) envB cv n = .ok f) :
    reducedFormer (pureOps .verified) env cv n = .ok f := by
  unfold reducedFormer at h ⊢
  rw [whnfTelescope_ext hx n 0 hr]
  exact h

end ConLeche.Verify
