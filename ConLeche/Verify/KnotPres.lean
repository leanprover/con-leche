module

public import ConLeche.Kernel.TypeChecker
import ConLeche.Verify.InferIOLemmas
import ConLeche.Verify.KnotInduct

public section

/-!
# The knot preserves every closed predicate

The syntactic invariants of the checker core — scoping, leaf closure,
bvar closure, "names no member" — are all instances of one fact: the
entry points only *rearrange* their input with a fixed set of
operations (substitution, the application spine, δ, ι, the literal
forms, the inferred-type rules), so a predicate on terms that every one
of those operations preserves is preserved by the whole knot.

A predicate here is a family `P i d e`: the term `e` at binder depth `d`,
at an index `i` the operations keep fixed (the inference rule for `λ`
may move to another index: the leaf closure grows its set by the opened
variable).  `ReduceOps` lists the closure obligations of the reduction
operations, `InferOps` those of the type rules, `MajorKeeps` the
stuck-major rescue's (stated over a record, since the rescue runs the
record's slots).  The body case analyses are done once, here
(`whnfCoreBody_keeps`, `whnfBody_keeps`, `inferBody_keeps`,
`inferBodyIO_keeps`), and one fixpoint induction (`knot_induct_sat`)
lifts them to the knot: `knot_keeps_whnf` for the two reduction slots,
`knot_keeps` for the four term-valued slots.
-/

namespace ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env} {ι : Type} {P : ι → Nat → Expr → Prop}

/-- `f` keeps `P`: a success at a term satisfying `P` satisfies `P`, at the
same index and depth. -/
@[expose] def Keeps (P : ι → Nat → Expr → Prop) (f : Nat → Expr → CheckM Expr) : Prop :=
  ∀ ⦃i d e e'⦄, f d e = .ok e' → P i d e → P i d e'

/-- **The reduction operations preserve `P`.** -/
structure ReduceOps (env : Env) (P : ι → Nat → Expr → Prop) : Prop where
  /-- ζ: the body at the value. -/
  zeta : ∀ {i d t v b}, P i d (.letE t v b) → P i d (b.instantiate1 v)
  appFn : ∀ {i d f a}, P i d (.app f a) → P i d f
  appCongr : ∀ {i d f a f'}, P i d (.app f a) → P i d f' → P i d (.app f' a)
  /-- β: the body at the argument. -/
  beta : ∀ {i d ty b a}, P i d (.app (.lam ty b) a) → P i d (b.instantiate1 a)
  args : ∀ {i d e}, P i d e → ∀ x ∈ e.getAppArgs, P i d x
  /-- ι: a stored rule of the head recursor at the spine's values. -/
  iota : ∀ {i d e c us cv mI rP isK rules} {rl : RecRule} {cnP : Nat} {margs : List Expr},
    P i d e → e.getAppFn = .const c us → env.find? c = some (.recInfo cv mI rP isK rules) →
    rl ∈ rules → e.getAppArgs.length = mI + 1 → margs.length = cnP + rl.nfields →
    (∀ x ∈ e.getAppArgs.take rP ++ margs.drop cnP, P i d x) →
    P i d (rl.iotaReduct cv.levelParams us rP (e.getAppArgs.take rP ++ margs.drop cnP))
  litCtor : ∀ {i d e}, P i d e → P i d (litToCtorIfNat env e)
  /-- The literal projections' reducts (`litProj?`): a byte array literal and a byte array
  literal's field. -/
  byteLit : ∀ {i d} (b : ByteArray), byteLitStored env = true → P i d (.lit (.byteArrayVal b))
  byteData : ∀ {i d} (b : ByteArray), byteLitStored env = true → P i d (byteLitData b)
  projSub : ∀ {i d sn k e}, P i d (.proj sn k e) → P i d e
  /-- The literal acceleration's reducts. -/
  natLit : ∀ {i d} (n : Nat), P i d (.lit (.natVal n))
  boolLit : ∀ {i d} (bn : Name), (bn = boolTrueName ∨ bn = boolFalseName) → P i d (.const bn [])
  /-- δ (the stored value is the family's to vouch for). -/
  delta : ∀ {i d e e₂}, unfoldDefinition env e = some e₂ → P i d e → P i d e₂

/-- **The type rules preserve `P`.** -/
structure InferOps (env : Env) (P : ι → Nat → Expr → Prop) : Prop where
  sort : ∀ {i d} (u : Level), P i d (.sort u)
  fvar : ∀ {i d idx ty}, P i d (.fvar idx ty) → idx < d → P i d ty
  const : ∀ {i d n us ci}, P i d (.const n us) → env.find? n = some ci →
    P i d (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  natType : ∀ {i d}, natLitStored env = true → P i d (.const natName [])
  strType : ∀ {i d}, strLitStored env = true → P i d (.const stringName [])
  byteType : ∀ {i d}, byteLitStored env = true → P i d (.const byteArrayName [])
  /-- The body's type, at the opened body, abstracted again (at any index). -/
  lam : ∀ {i d ty body bt}, P i d (.lam ty body) →
    (∀ j, P j (d + 1) (body.instantiate1 (.fvar d ty)) → P j (d + 1) bt) →
    P i d (.forallE ty (bt.abstract1 d))
  /-- The function's ∀ at the argument. -/
  piInst : ∀ {i d f a ty b}, P i d (.app f a) → P i d (.forallE ty b) → P i d (b.instantiate1 a)
  projType : ∀ {i d sn k pe T us entry} {targs : List Expr}, P i d (.proj sn k pe) →
    env.findProj? T k = some entry → targs.length = entry.numParams →
    (∀ a ∈ targs, P i d a) → P i d (entry.typeAt us targs pe)

/-- The stuck-major rescue keeps `P`, over the record `r`, at a recursor
application satisfying `P`. -/
@[expose] def MajorKeeps (mode : CheckMode) (env : Env) (P : ι → Nat → Expr → Prop)
    (r : CoreFns) : Prop :=
  ∀ ⦃i d e c us cv mI rP isK rules m m'⦄, P i d e → e.getAppFn = .const c us →
    env.find? c = some (.recInfo cv mI rP isK rules) →
    majorToCtor mode r env d c isK rules m = .ok m' → P i d m → P i d m'

/-! ## Conjunction -/

/-- Closure of the reduction operations is closed under conjunction. -/
theorem ReduceOps.and {Q : ι → Nat → Expr → Prop} (hP : ReduceOps env P)
    (hQ : ReduceOps env Q) : ReduceOps env (fun i d e => P i d e ∧ Q i d e) where
  zeta h := ⟨hP.zeta h.1, hQ.zeta h.2⟩
  appFn h := ⟨hP.appFn h.1, hQ.appFn h.2⟩
  appCongr h h' := ⟨hP.appCongr h.1 h'.1, hQ.appCongr h.2 h'.2⟩
  beta h := ⟨hP.beta h.1, hQ.beta h.2⟩
  args h x hx := ⟨hP.args h.1 x hx, hQ.args h.2 x hx⟩
  iota h hfn hfc hrl hlen hml hv := ⟨hP.iota h.1 hfn hfc hrl hlen hml fun x hx => (hv x hx).1,
    hQ.iota h.2 hfn hfc hrl hlen hml fun x hx => (hv x hx).2⟩
  litCtor h := ⟨hP.litCtor h.1, hQ.litCtor h.2⟩
  byteLit b hb := ⟨hP.byteLit b hb, hQ.byteLit b hb⟩
  byteData b hb := ⟨hP.byteData b hb, hQ.byteData b hb⟩
  projSub h := ⟨hP.projSub h.1, hQ.projSub h.2⟩
  natLit n := ⟨hP.natLit n, hQ.natLit n⟩
  boolLit bn h := ⟨hP.boolLit bn h, hQ.boolLit bn h⟩
  delta hu h := ⟨hP.delta hu h.1, hQ.delta hu h.2⟩

/-- A literal projection's reduct satisfies `P`. -/
theorem ReduceOps.litProj (ops : ReduceOps env P) {i d sn k c x}
    (h : litProj? env sn k c = some x) : P i d x := by
  rcases litProj?_inv h with ⟨s, -, -, -, hs, -, rfl⟩ | ⟨b, -, -, -, hb, -, rfl⟩
  · exact ops.byteLit _ (strLitStored_iff.mp hs).1
  · exact ops.byteData b hb

theorem MajorKeeps.and {Q : ι → Nat → Expr → Prop} {r : CoreFns} (hP : MajorKeeps mode env P r)
    (hQ : MajorKeeps mode env Q r) : MajorKeeps mode env (fun i d e => P i d e ∧ Q i d e) r :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ he hfn hfc hs hm =>
    ⟨hP he.1 hfn hfc hs hm.1, hQ he.2 hfn hfc hs hm.2⟩

/-! ## The bodies -/

/-- **One head-normalization step keeps `P`**, over any record whose
`whnfCore` and `whnf` slots and stuck-major rescue keep it. -/
theorem whnfCoreBody_keeps (ops : ReduceOps env P) {r : CoreFns} (hmaj : MajorKeeps mode env P r)
    (ihCore : ∀ c, Keeps P (r.whnfCore c)) (ihLoop : Keeps P r.whnf) (c : Bool) :
    Keeps P (whnfCoreBody mode r env c) := by
  intro i d e e' h hP
  cases e with
  | sort _ | fvar _ _ | forallE _ _ | lam _ _ | const _ _ | lit _ =>
    simp only [whnfCoreBody, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hP
  | bvar _ => simp [whnfCoreBody, throw, throwThe, MonadExceptOf.throw] at h
  | letE _ _ _ => exact ihCore c (whnfCoreBody_letE_inv h) (ops.zeta hP)
  | app f a =>
    obtain ⟨f', hwf, hcase⟩ := whnfCoreBody_app_inv h
    have happ := ops.appCongr hP (ihCore c hwf (ops.appFn hP))
    rcases hcase with ⟨ty, body, rfl, hbeta⟩ | ⟨e'', hio, hwe''⟩ | rfl
    · exact ihCore c hbeta (ops.beta happ)
    · obtain ⟨cn, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP, cnF, induct, rl, hfn, hfc,
        hlen, -, hprep, -, -, hrule, hml, -, rfl⟩ := iotaRec_inv hio
      have hmj : P i d major :=
        prepareMajor_ind hprep (P i d) (fun hw hx => ihLoop hw hx)
          (fun hx => ops.litCtor hx)
          (fun hs hx => hmaj happ hfn hfc hs hx)
          (ops.args happ _ (getD_mem (by omega)))
      refine ihCore c hwe'' (ops.iota happ hfn hfc (List.mem_of_find?_eq_some hrule) hlen hml ?_)
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ops.args happ _ (List.mem_of_mem_take hx)
      · exact ops.args hmj _ (List.mem_of_mem_drop hx)
    · exact happ
  | proj _ _ _ =>
    obtain ⟨e₂, hst, hcase⟩ := whnfCoreBody_proj_inv h
    have h2 : P i d e₂ := by
      rcases hst with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact ihCore true h2 (ops.projSub hP)
      · exact ihLoop h2 (ops.projSub hP)
    rcases hcase with rfl | ⟨m, hr, hm⟩
    · exact hP
    · exact ihCore c hm (reduceProjCore_pres (P i d) (fun hx => ops.args hx)
        (fun hl => ops.litProj hl) hr h2)

/-- **The reduction loop keeps `P`**, over any record whose `whnfCore` slot
does: an induction on the loop's own step budget. -/
theorem whnfBody_keeps (ops : ReduceOps env P) {r : CoreFns}
    (ihCore : ∀ c, Keeps P (r.whnfCore c)) : Keeps P (whnfBody r env) := by
  suffices h : ∀ n, Keeps P (fun d e => whnfLoop r env d n e) from h whnfLoopFuel
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact nomatch h
  | succ n ihN =>
    intro i d e e' h hP
    obtain ⟨e₁, hwc, hcase⟩ := whnfStep_inv h
    have h1 := ihCore false hwc hP
    have hnat : ∀ {e₂}, reduceNat r env d e₁ = .ok (some e₂) → P i d e₂ := fun hrn => by
      rcases reduceNat_inv_bool hrn with ⟨k, rfl⟩ | ⟨bn, rfl, hbn⟩
      · exact ops.natLit k
      · exact ops.boolLit bn hbn
    rcases hcase with ⟨e₂, hrn, ⟨-, rfl⟩ | hcont⟩ | ⟨-, e₂, hu, hcont⟩ | ⟨-, -, rfl⟩
    · exact hnat hrn
    · exact ihN hcont (hnat hrn)
    · exact ihN hcont (ops.delta hu h1)
    · exact h1

/-- **One inference step keeps `P`**, over any record whose `infer` and
`whnf` slots keep it. -/
theorem inferBody_keeps (ops : ReduceOps env P) (iops : InferOps env P) {r : CoreFns}
    (ihInf : Keeps P r.infer) (ihWh : Keeps P r.whnf) : Keeps P (inferBody r env) := by
  intro i d e t h hP
  cases e with
  | bvar _ => simp [inferBody, throw, throwThe, MonadExceptOf.throw] at h
  | sort _ =>
    simp only [inferBody, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ iops.sort _
  | fvar _ _ =>
    simp only [inferBody, pure, Except.pure] at h
    split at h
    · simp only [Except.ok.injEq] at h
      exact h ▸ iops.fvar hP ‹_›
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | const n us =>
    simp only [inferBody, Bind.bind, Except.bind, pure, Except.pure] at h
    revert h
    cases hf : env.find? n with
    | none => intro h; exact nomatch h
    | some ci =>
      intro h
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq] at h
        exact h ▸ iops.const hP hf
      · exact nomatch h
  | lit l =>
    cases l <;> dsimp only [inferBody, pure, Except.pure] at h <;> split at h <;>
      first
      | (simp only [Except.ok.injEq] at h; subst h)
      | simp [throw, throwThe, MonadExceptOf.throw] at h
    · exact iops.natType ‹_›
    · exact iops.strType (Bool.and_eq_true _ _ |>.mp ‹_›).1
    · exact iops.byteType (Bool.and_eq_true _ _ |>.mp ‹_›).1
  | forallE _ _ =>
    obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := inferBody_forall_inv h
    exact iops.sort _
  | lam _ _ =>
    obtain ⟨_, _, _, -, -, hbt, rfl⟩ := inferBody_lam_inv h
    exact iops.lam hP fun _ hx => ihInf hbt hx
  | app _ _ =>
    obtain ⟨_, _, _, htf, hwh, rfl, -⟩ := inferBody_app_inv h
    exact iops.piInst hP (ihWh hwh (ihInf htf (ops.appFn hP)))
  | proj _ _ _ =>
    obtain ⟨_, _, _, _, _, hte, hwt, -, hfp, hlen, -, -, rfl, -⟩ := inferBody_proj_inv h
    exact iops.projType hP hfp hlen (ops.args (ihWh hwt (ihInf hte (ops.projSub hP))))
  | letE _ _ _ =>
    obtain ⟨-, -, -, -, -, -, -, hb⟩ := inferBody_letE_inv h
    exact ihInf hb (ops.zeta hP)

/-- **The io body keeps `P`**, over any record whose `infer` and `whnf`
slots keep it (the io knot runs it over its io view).  Its leaf clauses
are the full body's. -/
theorem inferBodyIO_keeps (ops : ReduceOps env P) (iops : InferOps env P) {r : CoreFns}
    (ihInf : Keeps P r.infer) (ihWh : Keeps P r.whnf) : Keeps P (inferBodyIO r env) := by
  intro i d e t h hP
  cases e with
  | bvar _ => simp [inferBodyIO, throw, throwThe, MonadExceptOf.throw] at h
  | sort u => exact inferBody_keeps ops iops ihInf ihWh (e := .sort u) h hP
  | fvar k ty => exact inferBody_keeps ops iops ihInf ihWh (e := .fvar k ty) h hP
  | const n us => exact inferBody_keeps ops iops ihInf ihWh (e := .const n us) h hP
  | lit l => exact inferBody_keeps ops iops ihInf ihWh (e := .lit l) (by cases l <;> exact h) hP
  | forallE _ _ =>
    obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := inferBodyIO_forall_inv h
    exact iops.sort _
  | lam _ _ =>
    obtain ⟨_, hbt, rfl⟩ := inferBodyIO_lam_inv h
    exact iops.lam hP fun _ hx => ihInf hbt hx
  | app _ _ =>
    obtain ⟨_, _, _, htf, hwh, rfl, -⟩ := inferBodyIO_app_inv h
    exact iops.piInst hP (ihWh hwh (ihInf htf (ops.appFn hP)))
  | proj _ _ _ =>
    obtain ⟨_, _, _, _, _, hte, hwt, -, hfp, hlen, -, -, rfl, -⟩ := inferBodyIO_proj_inv h
    exact iops.projType hP hfp hlen (ops.args (ihWh hwt (ihInf hte (ops.projSub hP))))
  | letE _ _ _ => exact ihInf (inferBodyIO_letE_inv h) (ops.zeta hP)

/-! ## The knot -/

/-- **The reduction slots keep every predicate closed under the reduction
operations** (and the stuck-major rescue over any record whose `whnf`
slot keeps it). -/
theorem knot_keeps_whnf (ops : ReduceOps env P)
    (hmaj : ∀ r, Keeps P r.whnf → MajorKeeps mode env P r) :
    (∀ c, Keeps P (fun d e => whnfCore mode eager env d e c)) ∧ Keeps P (whnf mode eager env) := by
  have h := knot_induct_sat
    (fun _ d e _ e' => ∀ i, P i d e → P i d e') (fun _ d e e' => ∀ i, P i d e → P i d e')
    (fun _ _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ _ => True) mode env
    (fun r _ hr c _ _ _ h i => whnfCoreBody_keeps ops
      (hmaj r fun _ _ _ _ h => hr.1.2.1 _ _ _ h _) (fun c _ _ _ _ h => hr.1.1 c _ _ _ h _)
      (fun _ _ _ _ h => hr.1.2.1 _ _ _ h _) c h)
    (fun _ _ hr _ _ _ h i => whnfBody_keeps ops (fun c _ _ _ _ h => hr.1.1 c _ _ _ h _) h)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) eager
  exact ⟨fun c _ _ _ _ hx => h.1.1 c _ _ _ hx _, fun _ _ _ _ hx => h.1.2.1 _ _ _ hx _⟩

/-- **The knot keeps every closed predicate**: if `P` is closed under the
reduction operations and the type rules (and the stuck-major rescue over
any record whose `whnf` and io slots keep it), the four term-valued
entry points keep it. -/
theorem knot_keeps (ops : ReduceOps env P) (iops : InferOps env P)
    (hmaj : ∀ r, Keeps P r.whnf → Keeps P r.inferIO → MajorKeeps mode env P r) :
    (∀ c, Keeps P (fun d e => whnfCore mode eager env d e c)) ∧ Keeps P (whnf mode eager env) ∧
      Keeps P (inferTypeCore mode eager env) ∧ Keeps P (inferTypeIO mode eager env) := by
  have h := knot_induct_sat
    (fun _ d e _ e' => ∀ i, P i d e → P i d e') (fun _ d e e' => ∀ i, P i d e → P i d e')
    (fun _ d e e' => ∀ i, P i d e → P i d e') (fun _ d e e' => ∀ i, P i d e → P i d e')
    (fun _ _ _ _ _ => True) mode env
    (fun r _ hr c _ _ _ h i => whnfCoreBody_keeps ops
      (hmaj r (fun _ _ _ _ h => hr.1.2.1 _ _ _ h _) (fun _ _ _ _ h => hr.1.2.2.2.2 _ _ _ h _))
      (fun c _ _ _ _ h => hr.1.1 c _ _ _ h _) (fun _ _ _ _ h => hr.1.2.1 _ _ _ h _) c h)
    (fun _ _ hr _ _ _ h i => whnfBody_keeps ops (fun c _ _ _ _ h => hr.1.1 c _ _ _ h _) h)
    (fun _ _ hr _ _ _ h i => inferBody_keeps ops iops (fun _ _ _ _ h => hr.2 _ _ _ h _)
      (fun _ _ _ _ h => hr.1.2.1 _ _ _ h _) h)
    (fun r _ hr _ _ _ h i => inferBodyIO_keeps ops iops (r := r.ioView)
      (fun _ _ _ _ h => hr.2.2.2.2 _ _ _ h _) (fun _ _ _ _ h => hr.2.1 _ _ _ h _) h)
    (fun _ _ _ _ _ _ _ _ => trivial) eager
  exact ⟨fun c _ _ _ _ hx => h.1.1 c _ _ _ hx _, fun _ _ _ _ hx => h.1.2.1 _ _ _ hx _,
    fun _ _ _ _ hx => h.2 _ _ _ hx _, fun _ _ _ _ hx => h.1.2.2.2.2 _ _ _ hx _⟩

end ConLeche
