module

public import ConLeche.Verify.Cached.DiscC1

public section

/-!
# Cached body walks, part 2: the stuck-term certificates (task #163)

Each walk is a `Std.WP` triple whose post names the cached value as the
pure answer (`p = .ok v`), proved by `vcgen` and `grind`
(`ConLeche/Verify/Cached/Grind.lean`; the triple forms of the knot's
entry points and the vocabulary these walks add are in `DiscC1.lean`).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {lim : Nat} {eager : Bool}

section Walks

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- The hoisted `Prop`-branch test (task #168): the fast arms are the
same pure reads on both sides (`mkFEnv_find_fun`). -/
theorem propIrrelC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (propIrrel G env d a b)) :
    ⦃fun s => s = s₀⦄ propIrrelI (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧ propIrrel G env d a b = .ok v;
        FailsOnly Tot⦄ := by
  sym only [conleche_grind, propIrrel, mkFEnv_find_fun, mkFEnv_findTable_fun] =>
    vcgen [propIrrelI.eq_def, ih.inferIO, ih.whnf, isEquivLM_spec (env := env)] <;>
      -- the pure side is nine binds deep, one `CheckM.ok_bind` generation each
      finish (gen := 12)

/-- `proofIrrelI` simulates its pure original. -/
theorem proofIrrelC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (proofIrrel G d a b)) :
    ⦃fun s => s = s₀⦄ proofIrrelI r₀ d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧ proofIrrel G d a b = .ok v; FailsOnly Tot⦄
        := by
  sym only [conleche_grind, proofIrrel] =>
    vcgen [proofIrrelI.eq_def, ih.inferIO, ih.whnf, isEquivLM_spec (env := env)] <;>
      -- the pure side is nine binds deep, one `CheckM.ok_bind` generation each
      finish (gen := 12)

end Walks

section Walks2

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- `etaCertI` simulates its pure original. -/
theorem etaCertC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat} {ty₁ body₁ b : Expr}
    {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwty : Expr.WScoped d ty₁) (hwbody : Expr.WScoped d body₁)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (etaCert (.verified lim) G env d ty₁ body₁ b)) :
    ⦃fun s => s = s₀⦄ etaCertI .verified r₀ d ty₁ body₁ b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
        etaCert (.verified lim) G env d ty₁ body₁ b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, etaCert] =>
    vcgen [etaCertI.eq_def, ih.inferIO, ih.whnf, ih.defeq, ih.infer,
      inst1M_eq] <;>
      -- the verified arm is seven binds deep, one `CheckM.ok_bind` generation each
      finish (gen := 10)

/-- The cached projection-fire check is the spec's (`mkFEnv`). -/
theorem projCertAtF_mkFEnv (env : Env) (v : Bool) (c : Name) (args : List Expr) :
    projCertAtF (mkFEnv env) v c args = projCertAt env v c args := by
  unfold projCertAtF projCertAt projCertF projCert
  rw [mkFEnv_find?]
  split <;> rfl

/-- `isPropTypeI` simulates its pure original. -/
theorem isPropTypeC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {T : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d T)
    (hG : Tot → Answers (isPropType G d T)) :
    ⦃fun s => s = s₀⦄ isPropTypeI r₀ d T
    ⦃fun v s' => CSOK cfg eager env s' ∧
        isPropType G d T = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, isPropType] =>
    vcgen [isPropTypeI.eq_def, ih.inferIO, ih.whnf, isEquivLM_spec (env := env)] <;>
      finish

/-- `majorIsProofI` simulates its pure original: the head-symbol arms
are the same pure reads on both sides (`mkFEnv_find_fun`). -/
theorem majorIsProofC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {rules : List RecRule}
    {m : Expr} {s₀ : CState} (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d m)
    (hG : Tot → Answers (majorIsProof G env d rules m)) :
    ⦃fun s => s = s₀⦄ majorIsProofI (mkFEnv env) r₀ d rules m
    ⦃fun v s' => CSOK cfg eager env s' ∧
        majorIsProof G env d rules m = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, majorIsProof, mkFEnv_find_fun, mkFEnv_findTable_fun] =>
    vcgen [majorIsProofI.eq_def, ih.inferIO,
      isPropTypeC_spec ih] <;> finish

/-- The field loop of the unit-like test simulates its pure original,
given the field test's `ul`)
simulation. -/
theorem unitLikeFieldsC_spec (ih : SSimC Tot cfg eager env G r₀)
    {ul : Nat → Expr → CheckCM Bool} {ul' : Nat → Expr → CheckM Bool}
    (hul : ∀ {d : Nat} {e : Expr} {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d e →
      (Tot → Answers (ul' d e)) →
      ⦃fun s => s = s₀⦄ ul d e
      ⦃fun v s' => CSOK cfg eager env s' ∧ ul' d e = .ok v; FailsOnly Tot⦄) :
    ∀ {n d : Nat} {t : Expr} {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d t →
      (Tot → Answers (unitLikeFields G ul' n d t)) →
      ⦃fun s => s = s₀⦄ unitLikeFieldsI r₀ ul n d t
      ⦃fun v s' => CSOK cfg eager env s' ∧
        unitLikeFields G ul' n d t = .ok v; FailsOnly Tot⦄ := by
  intro n
  induction n with
  | zero =>
    intro d t s₀ hs hw _
    sym only [conleche_grind, unitLikeFields] =>
      vcgen [unitLikeFieldsI.eq_def] <;> finish
  | succ n ihn =>
    intro d t s₀ hs hw _
    cases t with
    | forallE dom body =>
      sym only [conleche_grind, unitLikeFields] =>
        vcgen [unitLikeFieldsI.eq_def, isPropTypeC_spec ih, hul, inst1M_eq, ihn] <;> finish
    | _ =>
      rw [unitLikeFieldsI.eq_def]; simp only [unitLikeFields]
      sym only [conleche_grind] => vcgen <;> finish
/-- The cached shape read is the spec's (`mkFEnv`). -/
theorem unitLikeShapeF_mkFEnv (env : Env) (w : Expr) :
    unitLikeShapeF (mkFEnv env) w = unitLikeShape env w := by
  unfold unitLikeShapeF unitLikeShape unitFieldTele
  simp only [mkFEnv_find?, mkFEnv_findTable?, Expr.getAppArgsC_spec,
    Expr.instLevelParams_spec, Expr.instantiateRev_spec, Option.map_map]
  rfl

/-- The structure arm of the unit-like test simulates its pure
original, given the field test's simulation. -/
theorem unitLikeStructC_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env)
    {ul : Nat → Expr → CheckCM Bool} {ul' : Nat → Expr → CheckM Bool}
    (hul : ∀ {d : Nat} {e : Expr} {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d e →
      (Tot → Answers (ul' d e)) →
      ⦃fun s => s = s₀⦄ ul d e
      ⦃fun v s' => CSOK cfg eager env s' ∧ ul' d e = .ok v; FailsOnly Tot⦄)
    {d : Nat} {w : Expr} {s₀ : CState} (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d w)
    (hG : Tot → Answers (unitLikeStruct G ul' env d w)) :
    ⦃fun s => s = s₀⦄ unitLikeStructI (mkFEnv env) r₀ ul d w
    ⦃fun v s' => CSOK cfg eager env s' ∧
        unitLikeStruct G ul' env d w = .ok v; FailsOnly Tot⦄ := by
  rw [unitLikeStructI.eq_def]; unfold unitLikeStruct
  rw [unitLikeShapeF_mkFEnv]
  cases hsh : unitLikeShape env w with
  | none => sym only [conleche_grind] => vcgen <;> finish
  | some x =>
    obtain ⟨tele, n⟩ := x
    unfold unitLikeStruct at hG; rw [hsh] at hG
    exact unitLikeFieldsC_spec ih hul hs (unitLikeShape_WScoped henv hw hsh) hG

/-- The unit-like test simulates its pure original. -/
theorem unitLikeLoopC_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env) :
    ∀ {fuel d : Nat} {T : Expr} {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d T →
      (Tot → Answers (unitLikeLoop G env fuel d T)) →
      ⦃fun s => s = s₀⦄ unitLikeLoopI (mkFEnv env) r₀ fuel d T
      ⦃fun v s' => CSOK cfg eager env s' ∧
        unitLikeLoop G env fuel d T = .ok v; FailsOnly Tot⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro d T s₀ hs hw _
    sym only [conleche_grind, unitLikeLoop] =>
      vcgen [unitLikeLoopI.eq_def] <;> finish
  | succ fuel ihf =>
    intro d T s₀ hs hw _
    sym only [conleche_grind, unitLikeLoop] =>
      vcgen [unitLikeLoopI.eq_def, ih.whnf, inst1M_eq, ihf, unitLikeStructC_spec ih henv ihf]
        <;> finish
/-- `structUnitCertI` simulates its pure original. -/
theorem structUnitCertC_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env) {d : Nat}
    {a b : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (structUnitCert G env d a b)) :
    ⦃fun s => s = s₀⦄ structUnitCertI (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧
        structUnitCert G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, structUnitCert] =>
    vcgen [structUnitCertI.eq_def, ih.inferIO, ih.whnf, ih.defeq,
      unitLikeLoopC_spec ih henv] <;> finish
end Walks2

section Walks4

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- The cached `.proj` spine (the tower spelling, task #175 W4c). -/
theorem projNodesI_eq (T : Name) (b : Expr) :
    ∀ l : List Nat, projNodesI T b l = pure (projsOf T b l)
  | [] => rfl
  | _ :: rest => by
    simp only [projNodesI, projNodesI_eq T b rest, pure_bind, projsOf_cons]

section PureSeta

variable {r : CoreFns} {d : Nat}

/-- The pure structure-η certificate past its lookups (the constructor
head, its record, the arity, the type's head, its former and its
table). -/
@[expose] def setaBodyP (r : CoreFns) (env : Env) (depth : Nat) (a b wtb : Expr) (c : Name)
    (us : List Level) (cvc : ConstantVal) (T : Name) (us' : List Level) (cvT : ConstantVal)
    (caps : IndCaps) (tbl : ProjTable) : CheckM Bool := do
  if caps.eta = true ∧ tbl.ctor = c ∧
      wtb.getAppArgs.length = tbl.numParams ∧
      us'.length = cvT.levelParams.length ∧
      cvc.levelParams = cvT.levelParams then
    if Level.isEquivList us us' then
      if ← defEqList r env depth (a.getAppArgs.take tbl.numParams) wtb.getAppArgs then
        defEqList r env depth (a.getAppArgs.drop tbl.numParams) (etaProjs T b tbl.numFields)
      else pure false
    else pure false
  else pure false

/-! The pure certificate's arms, one equation each. -/

theorem seta_body {env : Env} {a b wtb : Expr} {c : Name} {us : List Level} {cvc : ConstantVal}
    {cnP cnF : Nat} {cT : Name} {T : Name} {us' : List Level} {cvT : ConstantVal} {caps : IndCaps}
    {tbl : ProjTable} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : wtb.getAppFn = .const T us') (h5 : env.find? T = some (.indInfo cvT caps))
    (h6 : env.findTable? T = some tbl) :
    structEtaCertWith r env d a b wtb = setaBodyP r env d a b wtb c us cvc T us' cvT caps tbl := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; rfl
grind_pattern [conleche_grind] seta_body =>
    structEtaCertWith r env d a b wtb, Expr.const c us, ConstantInfo.ctorInfo cvc cnP cnF cT,
      Expr.const T us', ConstantInfo.indInfo cvT caps, Option.some tbl where
  guard a.getAppFn = .const c us
  guard env.find? c = some (.ctorInfo cvc cnP cnF cT)
  guard wtb.getAppFn = .const T us'
  guard env.find? T = some (.indInfo cvT caps)
  guard env.findTable? T = some tbl

theorem seta_notConst {env : Env} {a b wtb : Expr}
    (h1 : ∀ c us, a.getAppFn = .const c us → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; split
  · exact absurd ‹_› (h1 _ _)
  · rfl

theorem seta_notCtor {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    (h1 : a.getAppFn = .const c us)
    (h2 : ∀ cvc cnP cnF cT, env.find? c = some (.ctorInfo cvc cnP cnF cT) → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1]
grind_pattern [conleche_grind] seta_notCtor => structEtaCertWith r env d a b wtb, Expr.const c us where
  guard a.getAppFn = .const c us

theorem seta_arity {env : Env} {a b wtb : Expr} {c : Name} {us : List Level} {cvc : ConstantVal}
    {cnP cnF : Nat} {cT : Name} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : ¬a.getAppArgs.length = cnP + cnF) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, ↓reduceIte]
grind_pattern [conleche_grind] seta_arity =>
    structEtaCertWith r env d a b wtb, Expr.const c us, ConstantInfo.ctorInfo cvc cnP cnF cT where
  guard a.getAppFn = .const c us
  guard env.find? c = some (.ctorInfo cvc cnP cnF cT)

theorem seta_notConstT {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : ∀ T us', wtb.getAppFn = .const T us' → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, ↓reduceIte]
grind_pattern [conleche_grind] seta_notConstT =>
    structEtaCertWith r env d a b wtb, Expr.const c us, ConstantInfo.ctorInfo cvc cnP cnF cT where
  guard a.getAppFn = .const c us
  guard env.find? c = some (.ctorInfo cvc cnP cnF cT)
  guard a.getAppArgs.length = cnP + cnF

theorem seta_notInd {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} {T : Name} {us' : List Level}
    (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : wtb.getAppFn = .const T us')
    (h5 : ∀ cvT caps, env.find? T = some (.indInfo cvT caps) → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, h4, ↓reduceIte]
grind_pattern [conleche_grind] seta_notInd =>
    structEtaCertWith r env d a b wtb, Expr.const c us, ConstantInfo.ctorInfo cvc cnP cnF cT,
      Expr.const T us' where
  guard a.getAppFn = .const c us
  guard env.find? c = some (.ctorInfo cvc cnP cnF cT)
  guard wtb.getAppFn = .const T us'

theorem seta_noTable {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} {T : Name} {us' : List Level} {cvT : ConstantVal}
    {caps : IndCaps} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : wtb.getAppFn = .const T us') (h5 : env.find? T = some (.indInfo cvT caps))
    (h6 : env.findTable? T = none) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
grind_pattern [conleche_grind] seta_noTable =>
    structEtaCertWith r env d a b wtb, Expr.const c us, ConstantInfo.ctorInfo cvc cnP cnF cT,
      Expr.const T us', ConstantInfo.indInfo cvT caps where
  guard a.getAppFn = .const c us
  guard env.find? c = some (.ctorInfo cvc cnP cnF cT)
  guard wtb.getAppFn = .const T us'
  guard env.find? T = some (.indInfo cvT caps)
  guard env.findTable? T = none

end PureSeta

/-- `structEtaCertWithI` simulates its pure original. -/
theorem structEtaCertWithC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {a b wtb : Expr}
    {s₀ : CState} (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hwwtb : Expr.WScoped d wtb)
    (hG : Tot → Answers (structEtaCertWith G env d a b wtb)) :
    ⦃fun s => s = s₀⦄
      structEtaCertWithI (mkFEnv env) r₀ d a b wtb
    ⦃fun v s' => CSOK cfg eager env s' ∧
        structEtaCertWith G env d a b wtb = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, seta_notConst, setaBodyP] =>
    vcgen [structEtaCertWithI.eq_def, isEquivListLM_spec (env := env), defEqListC_spec ih,
      projNodesI_eq] <;> finish

/-- The partial-constructor gate reads the same store on both sides. -/
theorem etaCtorPartialC_eq (env : Env) (e : Expr) :
    etaCtorPartialC (mkFEnv env) e = etaCtorPartial env e := by
  unfold etaCtorPartialC etaCtorPartial
  simp only [mkFEnv_find?, mkFEnv_findTable?]
  cases e.getAppFn <;> rfl

/-- `structEtaFullI` simulates its pure original. -/
theorem structEtaFullC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (structEtaFull G env d a b)) :
    ⦃fun s => s = s₀⦄ structEtaFullI (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧
        structEtaFull G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, structEtaFull] =>
    vcgen [structEtaFullI.eq_def, ih.inferIO, ih.whnf, structEtaCertWithC_spec ih] <;>
      finish

/-- The η-expansion simulates its pure original. -/
theorem structEtaExpandC_spec (ih : SSimC Tot cfg eager env G r₀) :
    ∀ {k d : Nat} {a b t : Expr} {s₀ : CState}, CSOK cfg eager env s₀ →
      Expr.WScoped d a → Expr.WScoped d b → Expr.WScoped d t →
      (Tot → Answers (structEtaExpand G env k d a b t)) →
      ⦃fun s => s = s₀⦄ structEtaExpandI (mkFEnv env) r₀ k d a b t
      ⦃fun v s' => CSOK cfg eager env s' ∧
        structEtaExpand G env k d a b t = .ok v; FailsOnly Tot⦄ := by
  intro k
  induction k with
  | zero =>
    intro d a b t s₀ hs hwa hwb hwt _
    sym only [conleche_grind, structEtaExpand] =>
      vcgen [structEtaExpandI.eq_def, structEtaFullC_spec ih] <;> finish
  | succ k ihk =>
    intro d a b t s₀ hs hwa hwb hwt _
    cases t with
    | forallE dom body =>
      sym only [conleche_grind, structEtaExpand] =>
        vcgen [structEtaExpandI.eq_def, inst1M_eq, ihk] <;> finish
    | _ =>
      simp only [structEtaExpandI, structEtaExpand]
      sym only [conleche_grind] => vcgen <;> finish

/-- `structEtaCertI` simulates its pure original. -/
theorem structEtaCertC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (structEtaCert G env d a b)) :
    ⦃fun s => s = s₀⦄ structEtaCertI (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧
        structEtaCert G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, structEtaCert, etaCtorPartialC_eq] =>
    vcgen [structEtaCertI.eq_def, structEtaFullC_spec ih, ih.inferIO, ih.defeq,
      structEtaExpandC_spec ih] <;> finish

end Walks4


end ConLeche.Cached
