module

public import ConLeche.Cached.Justify
import ConLeche.Verify.Cached.IndBlockC
import ConLeche.Verify.Cached.KnotCongr
import ConLeche.Verify.Cached.PinOverlay
import ConLeche.Verify.Cached.PinsC
import ConLeche.Verify.Cached.BlockOverlay
import ConLeche.Verify.Cached.WalkersC
import ConLeche.Verify.Cached.IndTailC
import ConLeche.Verify.Cached.IndPositivityC
import ConLeche.Verify.Cached.IndRecC

/-!
# A record's check reads its index only through `find?`

A record's job runs at a view of the stream's index (`FrozenIndex.view`,
`ConLeche/Cached/StreamIndex.lean`): an index with no constants of its own, answering from the frozen
base layer.  For the job's verdict to be the fold's step, the check at the view must BE the check at
the fold's index, push for push.  This file proves it: `checkDeclStepC_twin`: from two indices that
answer alike and carry no overlay (`Twin`), the step fails alike or pushes the same constants onto
each.

Two kinds of lemma, bottom-up through the code:

* **Congruence**: a stage that only READS its index gives the same result at two indices with the
  same `find?`.  The cached operations (`sharedOpsC`) ignore the `Env` argument every operation call
  carries (`EnvFree`), so the environments the stages pass along do not matter either: every
  operation call is normalised to `Env.empty`.
* **Pushes**: a stage that extends its index pushes the same list onto both (`TwinOut`), and the
  indices stay twins.

Nothing here is about the model; it is the checker's own discipline (reads through `find?`, writes
by `push`) made a theorem, and self-contained: it imports the cached checker, `KnotCongr` and
`BlockOverlay`, and nothing from the theory.
-/

public section

namespace ConLeche.Cached

open ConLeche

variable {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]

/-! ## Operations that ignore their environment -/

/-- The operations ignore the `Env` argument of every call. -/
structure EnvFree (ops : CheckerOps m) : Prop where
  inferType : ∀ e, ops.inferType e = ops.inferType Env.empty
  isDefEq : ∀ e, ops.isDefEq e = ops.isDefEq Env.empty
  ensureSort : ∀ e, ops.ensureSort e = ops.ensureSort Env.empty
  whnf : ∀ e, ops.whnf e = ops.whnf Env.empty

theorem sharedOpsC_envFree (cfg : CoreConfig) (fe : FEnv) : EnvFree (sharedOpsC cfg.mode fe) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem sharedOpsRuleR_envFree (cfg : CoreConfig) (fe : FEnv) :
    EnvFree (sharedOpsRuleR cfg.mode fe) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Twin indices -/

/-- **A push answers the pushed name and leaves every other lookup alone.** -/
theorem find?_push {fe : FEnv} (h : fe.ovl = []) (ci : ConstantInfo) (n : Name) :
    (fe.push ci).find? n = if ci.name = n then some ci else fe.find? n := by
  have hov : (fe.push ci).ovl = [] := h
  simp only [FEnv.find?, hov, h, findIn, lookupIn_eq]
  simp only [FEnv.push, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases hn : ci.name = n
  · simp [hn]
  · simp only [hn, ↓reduceIte]

/-- **Two indices that answer alike and grow alike**: the same lookups -- of constants, and of tables
before the constant gate (`FEnv.rawTable?`) -- and no overlay. -/
structure Twin (fe₁ fe₂ : FEnv) : Prop where
  find : fe₁.find? = fe₂.find?
  raw : fe₁.rawTable? = fe₂.rawTable?
  ovl₁ : fe₁.ovl = []
  ovl₂ : fe₂.ovl = []

/-- Twins answer every table lookup alike. -/
theorem Twin.findTable {fe₁ fe₂ : FEnv} (h : Twin fe₁ fe₂) :
    fe₁.findTable? = fe₂.findTable? := by
  funext T
  unfold FEnv.findTable?
  rw [h.find, h.raw]

theorem Twin.push {fe₁ fe₂ : FEnv} (h : Twin fe₁ fe₂) (ci : ConstantInfo) :
    Twin (fe₁.push ci) (fe₂.push ci) := by
  refine ⟨?_, h.raw, h.ovl₁, h.ovl₂⟩
  funext n
  rw [find?_push h.ovl₁, find?_push h.ovl₂, h.find]

theorem Twin.pushTable {fe₁ fe₂ : FEnv} (h : Twin fe₁ fe₂) (t : ProjTable) :
    Twin (fe₁.pushTable t) (fe₂.pushTable t) := by
  refine ⟨h.find, ?_, h.ovl₁, h.ovl₂⟩
  funext T
  rw [FEnv.rawTable?_pushTable, FEnv.rawTable?_pushTable, h.raw]

theorem Twin.pushTables :
    ∀ (Q : List ProjTable) {fe₁ fe₂ : FEnv}, Twin fe₁ fe₂ →
      Twin (FEnv.pushTables Q fe₁) (FEnv.pushTables Q fe₂)
  | [], _, _, h => h
  | t :: Q, _, _, h => Twin.pushTables Q (h.pushTable t)

theorem Twin.pushAll {fe₁ fe₂ : FEnv} (h : Twin fe₁ fe₂) :
    ∀ L : List ConstantInfo, Twin (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂)
  | [] => h
  | ci :: L => Twin.pushAll (h.push ci) L

theorem FEnv.pushAll_append :
    ∀ (L L' : List ConstantInfo) (fe : FEnv),
      FEnv.pushAll L' (FEnv.pushAll L fe) = FEnv.pushAll (L ++ L') fe
  | [], _, _ => rfl
  | ci :: L, L', fe => FEnv.pushAll_append L L' (fe.push ci)

theorem Twin.pushDelta {fe₁ fe₂ : FEnv} (h : Twin fe₁ fe₂) (L : List ConstantInfo)
    (Q : List ProjTable) : Twin (FEnv.pushDelta L Q fe₁) (FEnv.pushDelta L Q fe₂) :=
  Twin.pushTables Q (h.pushAll L)

/-! ## Read-only guards over the index -/

theorem stdAxiomOkF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (cv : ConstantVal) :
    stdAxiomOkF fe₁ cv = stdAxiomOkF fe₂ cv := by
  simp only [stdAxiomOkF, hfe]

theorem trustCompilerOkF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (cv : ConstantVal) : trustCompilerOkF fe₁ cv = trustCompilerOkF fe₂ cv := by
  simp only [trustCompilerOkF, hfe]

theorem reduceElemOkF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (c : Name) :
    reduceElemOkF fe₁ c = reduceElemOkF fe₂ c := by
  simp only [reduceElemOkF, hfe]

theorem ofReduceAxOkF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (cv : ConstantVal) : ofReduceAxOkF fe₁ cv = ofReduceAxOkF fe₂ cv := by
  simp only [ofReduceAxOkF, hfe, reduceElemOkF_congr hfe, reduceStoredOkF_congr hfe]

theorem reducePinGuardF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (c : Name) :
    reducePinGuardF fe₁ c = reducePinGuardF fe₂ c := by
  simp only [reducePinGuardF, constsResolveF_congr hfe]

theorem divModCertGuardF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (c : Name)
    (annVal : Expr) (hyps : List Expr) (eqE proof : Expr) :
    divModCertGuardF fe₁ c annVal hyps eqE proof = divModCertGuardF fe₂ c annVal hyps eqE proof := by
  simp only [divModCertGuardF, constsResolveF_congr hfe]

theorem typePinStoredF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (n : Name) :
    typePinStoredF fe₁ n = typePinStoredF fe₂ n := by
  simp only [typePinStoredF, hfe]

theorem divModPinGuardF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (ps : NatOpPinSet) (c : Name) : divModPinGuardF ps fe₁ c = divModPinGuardF ps fe₂ c := by
  simp only [divModPinGuardF, constsResolveF_congr hfe, hfe, typePinStoredF_congr hfe]

theorem divModCertsGuardF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (ps : NatOpPinSet) (c : Name) (annVal : Expr) :
    divModCertsGuardF ps fe₁ c annVal = divModCertsGuardF ps fe₂ c annVal := by
  simp only [divModCertsGuardF, divModCertGuardF_congr hfe]

/-! ## The declaration checker's mirrors over the index -/

section Mirrors

variable {ops : CheckerOps m}

theorem checkConstantValF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (cv : ConstantVal) {a b c : Bool} :
    checkConstantValF ops fe₁ cv a b c = checkConstantValF ops fe₂ cv a b c := by
  unfold checkConstantValF
  simp only [h.inferType fe₁.env, h.inferType fe₂.env,
    h.ensureSort fe₁.env, h.ensureSort fe₂.env, hfe, constsResolveF_congr hfe,
    FEnv.strLit_congr hfe]

omit [MonadExceptOf CheckError m] in
theorem checkDivModCertsF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (c : Name) (annVal : Expr) :
    ∀ (stmts : List (List Expr × Expr)) (proofs : List Expr),
      checkDivModCertsF ops fe₁ c annVal stmts proofs =
        checkDivModCertsF ops fe₂ c annVal stmts proofs
  | [], [] => rfl
  | (hyps, eqE) :: srest, proof :: prest => by
    have ih := checkDivModCertsF_congr h hfe c annVal srest prest
    unfold checkDivModCertsF
    simp only [h.inferType fe₁.env,
      h.inferType fe₂.env, h.isDefEq fe₁.env, h.isDefEq fe₂.env,
      divModCertGuardF_congr hfe]
    rw [ih]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

omit [MonadExceptOf CheckError m] in
theorem checkTypePinsF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) :
    ∀ (tps : List (Name × Expr)), checkTypePinsF ops fe₁ tps = checkTypePinsF ops fe₂ tps
  | [] => rfl
  | p :: rest => by
    have ih := checkTypePinsF_congr h hfe rest
    unfold checkTypePinsF
    simp only [h.isDefEq fe₁.env, h.isDefEq fe₂.env, typePinStoredF_congr hfe]
    rw [ih]

omit [MonadExceptOf CheckError m] in
theorem checkDivModPinAtF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (c : Name) (value' : Expr) (ps : NatOpPinSet) :
    checkDivModPinAtF ops fe₁ c value' ps = checkDivModPinAtF ops fe₂ c value' ps := by
  unfold checkDivModPinAtF
  simp only [h.isDefEq fe₁.env, h.isDefEq fe₂.env, checkDivModCertsF_congr h hfe,
    checkTypePinsF_congr h hfe]

theorem checkDivModPinLoopF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (c : Name) (value' : Expr) :
    ∀ (pins : List NatOpPinSet) (tried : List String),
      checkDivModPinLoopF ops fe₁ c value' pins tried =
        checkDivModPinLoopF ops fe₂ c value' pins tried
  | [], _ => rfl
  | ps :: rest, tried => by
    unfold checkDivModPinLoopF
    simp only [divModPinGuardF_congr hfe, divModCertsGuardF_congr hfe,
      checkDivModPinAtF_congr h hfe, checkDivModPinLoopF_congr h hfe c value' rest]

theorem checkDivModPinF_congr (h : EnvFree ops) {fe₁ fe₂ fe₁' fe₂' : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (hfe' : fe₁'.find? = fe₂'.find?)
    (pins : List NatOpPinSet) (c : Name) :
    checkDivModPinF ops pins fe₁ fe₁' c = checkDivModPinF ops pins fe₂ fe₂' c := by
  unfold checkDivModPinF
  simp only [divModEnvGuardF_congr hfe', hfe', checkDivModPinLoopF_congr h hfe]

theorem byteOpTowerOkF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) : byteOpTowerOkF fe₁ = byteOpTowerOkF fe₂ := by
  funext c
  unfold byteOpTowerOkF byteFieldOkF structTypeValuedF
  simp only [hfe, findProj?_congr hfe htb]

theorem checkByteOpF_congr (h : EnvFree ops) {fe₁ fe₂ fe₁' fe₂' : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?)
    (hfe' : fe₁'.find? = fe₂'.find?) (c : Name) :
    checkByteOpF ops fe₁ fe₁' c = checkByteOpF ops fe₂ fe₂' c := by
  unfold checkByteOpF
  simp only [byteOpGuardF_congr hfe', byteOpStoredOkF_congr hfe', byteOpTowerOkF_congr hfe htb,
    hfe', h.isDefEq fe₁.env, h.isDefEq fe₂.env]

theorem strCertGuardF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (hyps : List Expr)
    (concl proof : Expr) : strCertGuardF fe₁ hyps concl proof = strCertGuardF fe₂ hyps concl proof := by
  simp only [strCertGuardF, constsResolveF_congr hfe]

omit [MonadExceptOf CheckError m] in
theorem checkStrCertsF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) :
    ∀ (stmts : List (Nat × List Expr × Expr)) (proofs : List Expr),
      checkStrCertsF ops fe₁ stmts proofs = checkStrCertsF ops fe₂ stmts proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (vars, hyps, concl) :: srest, proof :: prest => by
    have ih := checkStrCertsF_congr h hfe srest prest
    unfold checkStrCertsF
    simp only [h.inferType fe₁.env, h.inferType fe₂.env, h.isDefEq fe₁.env, h.isDefEq fe₂.env,
      strCertGuardF_congr hfe, ih]

omit [MonadExceptOf CheckError m] in
theorem checkStrCertsAtF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (ps : NatOpPinSet) : checkStrCertsAtF ops fe₁ ps = checkStrCertsAtF ops fe₂ ps := by
  unfold checkStrCertsAtF utf8EncodeStoredF
  simp only [h.isDefEq fe₁.env, h.isDefEq fe₂.env, checkStrCertsF_congr h hfe,
    checkTypePinsF_congr h hfe, hfe]

theorem checkStrCertLoopF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) :
    ∀ (pins : List NatOpPinSet) (tried : List String),
      checkStrCertLoopF ops fe₁ pins tried = checkStrCertLoopF ops fe₂ pins tried
  | [], _ => rfl
  | ps :: rest, tried => by
    unfold checkStrCertLoopF strPinGuardF
    simp only [strCertGuardF_congr hfe, constsResolveF_congr hfe, hfe, typePinStoredF_congr hfe,
      checkStrCertsAtF_congr h hfe, checkStrCertLoopF_congr h hfe rest]

theorem checkStrCertPinF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (pins : List NatOpPinSet) : checkStrCertPinF ops pins fe₁ = checkStrCertPinF ops pins fe₂ := by
  unfold checkStrCertPinF strCertEnvGuardF byteLitSupportedF natLitSupportedF
  simp only [hfe, checkStrCertLoopF_congr h hfe]

theorem teleCertGuardF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (tys : List Expr)
    (concl proof : Expr) : teleCertGuardF fe₁ tys concl proof = teleCertGuardF fe₂ tys concl proof := by
  simp only [teleCertGuardF, constsResolveF_congr hfe]

omit [MonadExceptOf CheckError m] in
theorem checkTeleCertsF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) :
    ∀ (stmts : List (List Expr × Expr)) (proofs : List Expr),
      checkTeleCertsF ops fe₁ stmts proofs = checkTeleCertsF ops fe₂ stmts proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (tys, concl) :: srest, proof :: prest => by
    have ih := checkTeleCertsF_congr h hfe srest prest
    unfold checkTeleCertsF
    simp only [h.inferType fe₁.env, h.inferType fe₂.env, h.isDefEq fe₁.env, h.isDefEq fe₂.env,
      teleCertGuardF_congr hfe, ih]

omit [MonadExceptOf CheckError m] in
theorem checkOfListCertsAtF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (c : Name) (v : Expr) (ps : NatOpPinSet) :
    checkOfListCertsAtF ops fe₁ c v ps = checkOfListCertsAtF ops fe₂ c v ps := by
  unfold checkOfListCertsAtF utf8EncodeStoredF
  simp only [h.isDefEq fe₁.env, h.isDefEq fe₂.env, checkTeleCertsF_congr h hfe,
    checkTypePinsF_congr h hfe, hfe]

theorem checkOfListLoopF_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (c : Name) (v : Expr) :
    ∀ (pins : List NatOpPinSet) (tried : List String),
      checkOfListLoopF ops fe₁ c v pins tried = checkOfListLoopF ops fe₂ c v pins tried
  | [], _ => rfl
  | ps :: rest, tried => by
    unfold checkOfListLoopF ofListPinGuardF
    simp only [teleCertGuardF_congr hfe, constsResolveF_congr hfe, hfe, typePinStoredF_congr hfe,
      checkOfListCertsAtF_congr h hfe, checkOfListLoopF_congr h hfe c v rest]

theorem charTowerOkF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) : charTowerOkF fe₁ = charTowerOkF fe₂ := by
  unfold charTowerOkF byteFieldOkF structTypeValuedF
  simp only [hfe, findProj?_congr hfe htb]

theorem ofListEnvOkF_congr {fe₁ fe₂ fe₁' fe₂' : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (hfe' : fe₁'.find? = fe₂'.find?) (c : Name) :
    ofListEnvOkF fe₁ fe₁' c = ofListEnvOkF fe₂ fe₂' c := by
  unfold ofListEnvOkF charOfNatEnvGuardF strCertEnvGuardF byteLitSupportedF natLitSupportedF
    strTableOkF
  simp only [hfe, hfe', charTowerOkF_congr hfe htb, findProj?_congr hfe htb]

theorem checkOfListGateF_congr (h : EnvFree ops) {fe₁ fe₂ fe₁' fe₂' : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?)
    (hfe' : fe₁'.find? = fe₂'.find?) (pins : List NatOpPinSet) (c : Name) :
    checkOfListGateF ops pins fe₁ fe₁' c = checkOfListGateF ops pins fe₂ fe₂' c := by
  unfold checkOfListGateF
  simp only [ofListEnvOkF_congr hfe htb hfe', hfe', h.isDefEq fe₁.env, h.isDefEq fe₂.env,
    checkOfListLoopF_congr h hfe]

theorem checkReducePinF_congr (h : EnvFree ops) {fe₁ fe₂ fe₁' fe₂' : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (hfe' : fe₁'.find? = fe₂'.find?) (c : Name) (value : Expr) :
    checkReducePinF ops fe₁ fe₁' c value = checkReducePinF ops fe₂ fe₂' c value := by
  unfold checkReducePinF
  simp only [reduceStoredOkF_congr hfe', reduceElemOkF_congr hfe, reducePinGuardF_congr hfe,
    h.isDefEq fe₁.env, h.isDefEq fe₂.env]

omit [MonadExceptOf CheckError m] in
theorem certifyEqs_envFree (h : EnvFree ops) (env : Env) (d : Nat) (eqs : List (Expr × Expr)) :
    certifyEqs (ops.isDefEq env) d eqs = certifyEqs (ops.isDefEq Env.empty) d eqs := by
  rw [h.isDefEq env]

end Mirrors

/-! ## Two runs, related

`RelRun R x₁ x₂`: from every state the two actions fail with the same
error, or both succeed into the same state with results related by `R`.
The walker below steps through two clauses that are the same but for
their `pure` leaves (after the reads of one have been rewritten into
the other's), which is what a stage looks like at two twin indices. -/

/-- The two runs fail alike or end in the same state with related
results. -/
@[expose] def RelRun {α : Type} (R : α → α → Prop) (x₁ x₂ : CheckCM α) : Prop :=
  ∀ s, (∃ e, x₁ s = .error e ∧ x₂ s = .error e) ∨
    (∃ a₁ a₂ s', x₁ s = .ok (a₁, s') ∧ x₂ s = .ok (a₂, s') ∧ R a₁ a₂)

theorem RelRun.of_eq {α : Type} {x : CheckCM α} : RelRun Eq x x := by
  intro s
  cases h : x s with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok p => exact .inr ⟨p.1, p.1, p.2, rfl, rfl, rfl⟩

theorem RelRun.pure {α : Type} {R : α → α → Prop} {a₁ a₂ : α} (h : R a₁ a₂) :
    RelRun R (Pure.pure a₁) (Pure.pure a₂) :=
  fun s => .inr ⟨a₁, a₂, s, rfl, rfl, h⟩

theorem RelRun.ofThrow {α : Type} {R : α → α → Prop} {e : CheckError} :
    RelRun R (throw e : CheckCM α) (throw e) :=
  fun _ => .inl ⟨e, rfl, rfl⟩

/-- The bind rule: related bound actions, related continuations. -/
theorem RelRun.bind {α β : Type} {R : α → α → Prop} {R' : β → β → Prop}
    {x₁ x₂ : CheckCM α} {k₁ k₂ : α → CheckCM β} (hx : RelRun R x₁ x₂)
    (hk : ∀ a₁ a₂, R a₁ a₂ → RelRun R' (k₁ a₁) (k₂ a₂)) :
    RelRun R' (x₁ >>= k₁) (x₂ >>= k₂) := by
  intro s
  have h₁ : (x₁ >>= k₁) s = (x₁ s).bind (fun v => k₁ v.1 v.2) := rfl
  have h₂ : (x₂ >>= k₂) s = (x₂ s).bind (fun v => k₂ v.1 v.2) := rfl
  rw [h₁, h₂]
  rcases hx s with ⟨e, he₁, he₂⟩ | ⟨a₁, a₂, s', ha₁, ha₂, hR⟩
  · rw [he₁, he₂]; exact .inl ⟨e, rfl, rfl⟩
  · rw [ha₁, ha₂]; exact hk a₁ a₂ hR s'

/-- The bind rule at a shared bound action. -/
theorem RelRun.bind_same {α β : Type} {R' : β → β → Prop}
    {x : CheckCM α} {k₁ k₂ : α → CheckCM β} (hk : ∀ a, RelRun R' (k₁ a) (k₂ a)) :
    RelRun R' (x >>= k₁) (x >>= k₂) :=
  RelRun.bind RelRun.of_eq fun a₁ _a₂ h => h ▸ hk a₁

theorem RelRun.ofThrowBind {α β : Type} {R : β → β → Prop} {e : CheckError}
    {k₁ k₂ : α → CheckCM β} : RelRun R ((throw e : CheckCM α) >>= k₁) (throw e >>= k₂) :=
  fun _ => .inl ⟨e, rfl, rfl⟩

theorem RelRun.ite {α : Type} {R : α → α → Prop} {c : Prop} {d : Decidable c}
    {t₁ t₂ e₁ e₂ : CheckCM α}
    (ht : c → RelRun R t₁ t₂) (he : ¬c → RelRun R e₁ e₂) :
    RelRun R (@ite _ c d t₁ e₁) (@ite _ c d t₂ e₂) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact ht h
  · rw [ite_eq_right h, ite_eq_right h]; exact he h

/-- The clause walker over two runs that differ only in their leaves
(`with_reducible`, as `yields`). -/
syntax "relrun_step" : tactic
macro_rules
  | `(tactic| relrun_step) => `(tactic|
      first
        | with_reducible exact RelRun.ofThrowBind
        | ((with_reducible apply RelRun.bind_same); intro)
        | with_reducible exact RelRun.ofThrow
        | ((with_reducible apply RelRun.ite) <;> intro)
        | ((with_reducible apply RelRun.dite) <;> intro)
        | split)

syntax "relrun" : tactic
macro_rules
  | `(tactic| relrun) =>
      `(tactic| all_goals (first | (relrun_step; relrun) | skip))

/-- Two indices pushed the same constants and installed the same tables
onto twin bases. -/
@[expose] def PushedFrom (fe₁ fe₂ : FEnv) (a₁ a₂ : FEnv) : Prop :=
  ∃ L Q, a₁ = FEnv.pushDelta L Q fe₁ ∧ a₂ = FEnv.pushDelta L Q fe₂

theorem PushedFrom.refl (fe₁ fe₂ : FEnv) : PushedFrom fe₁ fe₂ fe₁ fe₂ := ⟨[], [], rfl, rfl⟩

theorem PushedFrom.push (fe₁ fe₂ : FEnv) (ci : ConstantInfo) :
    PushedFrom fe₁ fe₂ (fe₁.push ci) (fe₂.push ci) := ⟨[ci], [], rfl, rfl⟩

theorem PushedFrom.pushAll (fe₁ fe₂ : FEnv) (L : List ConstantInfo) :
    PushedFrom fe₁ fe₂ (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂) := ⟨L, [], rfl, rfl⟩

theorem PushedFrom.pushTable (fe₁ fe₂ : FEnv) (t : ProjTable) :
    PushedFrom fe₁ fe₂ (fe₁.pushTable t) (fe₂.pushTable t) := ⟨[], [t], rfl, rfl⟩

/-! ## The cached declaration stages -/

section Cached

variable {cfg : CoreConfig}

theorem checkConstantValC_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?)
    (cv : ConstantVal) {a b c : Bool} :
    checkConstantValC cfg.mode fe₁ cv a b c = checkConstantValC cfg.mode fe₂ cv a b c := by
  unfold checkConstantValC
  simp only [knotI_congr hfe htb, constsResolveFC_congr hfe, opSIxC_congr hfe htb, hfe,
    FEnv.strLit_congr hfe]

/-- A definition's value check reads its index only through `find?`. -/
theorem checkDefnValCI_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (cv : ConstantVal)
    (value : Expr) (hint : ReducibilityHint) :
    checkDefnValCI cfg.mode fe₁ cv value hint = checkDefnValCI cfg.mode fe₂ cv value hint := by
  unfold checkDefnValCI
  simp only [knotI_congr hfe htb, constsResolveFC_congr hfe, FEnv.strLit_congr hfe]

/-- A theorem's value check reads its index only through `find?`. -/
theorem checkThmValCI_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (cv : ConstantVal)
    (value : Expr) :
    checkThmValCI cfg.mode fe₁ cv value = checkThmValCI cfg.mode fe₂ cv value := by
  unfold checkThmValCI
  simp only [knotI_congr hfe htb, opSIxC_congr hfe htb, constsResolveFC_congr hfe,
    FEnv.strLit_congr hfe]

/-- An opaque's value check reads its index only through `find?`. -/
theorem checkOpaqueValCI_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (cv : ConstantVal)
    (value : Expr) :
    checkOpaqueValCI cfg.mode fe₁ cv value = checkOpaqueValCI cfg.mode fe₂ cv value := by
  unfold checkOpaqueValCI
  simp only [knotI_congr hfe htb, constsResolveFC_congr hfe, FEnv.strLit_congr hfe]

theorem installBasisDeclF_twin {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (ci : ConstantInfo) :
    RelRun (PushedFrom fe₁ fe₂) (installBasisDeclF fe₁ ci) (installBasisDeclF fe₂ ci) := by
  unfold installBasisDeclF
  simp only [hfe]
  relrun
  all_goals exact RelRun.pure (PushedFrom.push _ _ _)

end Cached

/-! ## Stages that only pass their environment to the operations

Normal forms: at `EnvFree` operations the `Env` argument is irrelevant,
so every such stage is stated equal to its run at `Env.empty`. -/

section EnvNormal

variable {ops : CheckerOps m}

theorem whnfTelescope_env (h : EnvFree ops) (env : Env) :
    ∀ i n e, whnfTelescope ops env i n e = whnfTelescope ops Env.empty i n e
  | i, 0, e => by unfold whnfTelescope; simp only [h.whnf env]
  | i, n + 1, e => by
    unfold whnfTelescope
    simp only [h.whnf env, whnfTelescope_env h env (i + 1) n]

theorem checkStructFieldSortsI_env (h : EnvFree ops) (env : Env) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List Expr) :
    ∀ j, checkStructFieldSortsI ops env isProp large s nP fvs idxArgs j =
      checkStructFieldSortsI ops Env.empty isProp large s nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    have ih := checkStructFieldSortsI_env h env isProp large s nP fvs idxArgs j
    unfold checkStructFieldSortsI
    simp only [h.inferType env, h.ensureSort env]
    rw [ih]

theorem checkAbsCtorSorts_env (h : EnvFree ops) (env : Env) (ctx : NestCtx) :
    ∀ cs os, checkAbsCtorSorts ops env ctx cs os = checkAbsCtorSorts ops Env.empty ctx cs os
  | c :: cs, o :: os => by
    have ih := checkAbsCtorSorts_env h env ctx cs os
    unfold checkAbsCtorSorts
    simp only [checkStructFieldSortsI_env h env]
    rw [ih]
  | [], _ => by unfold checkAbsCtorSorts; rfl
  | _ :: _, [] => by unfold checkAbsCtorSorts; rfl

theorem nestFrameSorts_env (h : EnvFree ops) (env : Env) (sort : Level) (hi : Nat) :
    ∀ cs os, nestFrameSorts ops env sort hi cs os = nestFrameSorts ops Env.empty sort hi cs os
  | c :: cs, o :: os => by
    have ih := nestFrameSorts_env h env sort hi cs os
    unfold nestFrameSorts
    simp only [checkStructFieldSortsI_env h env]
    rw [ih]
  | [], _ => by unfold nestFrameSorts; rfl
  | _ :: _, [] => by unfold nestFrameSorts; rfl

theorem checkAbsCtorSortsAll_env (h : EnvFree ops) (env : Env) (ctx : NestCtx) :
    ∀ css oss, checkAbsCtorSortsAll ops env ctx css oss =
      checkAbsCtorSortsAll ops Env.empty ctx css oss
  | cs :: css, os :: oss => by
    have ih := checkAbsCtorSortsAll_env h env ctx css oss
    unfold checkAbsCtorSortsAll
    simp only [checkAbsCtorSorts_env h env]
    rw [ih]
  | [], _ => by unfold checkAbsCtorSortsAll; rfl
  | _ :: _, [] => by unfold checkAbsCtorSortsAll; rfl

theorem nestCtors_env (h : EnvFree ops) (ctx : NestCtx) (env : Env)
    (rec : Expr → List NestHole → Nat → Nat → Expr → NestState →
      m (NestFieldKind × Expr × NestState))
    (prog : List NestHole) (hi : Nat) (us : List Level) (ds : List Expr) (names : List Name)
    (holes : List Expr) :
    ∀ cs st, nestCtors ctx ops env rec prog hi us ds names holes cs st =
      nestCtors ctx ops Env.empty rec prog hi us ds names holes cs st
  | [], _ => rfl
  | (cv, nF) :: cs, st => by
    unfold nestCtors
    simp only [h.inferType env, h.ensureSort env, nestCtors_env h ctx env rec prog hi us ds names
      holes cs]

theorem familyTelescope_env (h : EnvFree ops) (env : Env) (cv : ConstantVal) (caps : IndCaps) :
    familyTelescope ops env cv caps = familyTelescope ops Env.empty cv caps := by
  simp only [familyTelescope, reducedFormer, whnfTelescope_env h env]

theorem checkSpineAt_env (h : EnvFree ops) (env : Env) (d : Nat) :
    ∀ ds T, checkSpineAt ops env d T ds = checkSpineAt ops Env.empty d T ds
  | [], _ => rfl
  | a :: as, T => by
    unfold checkSpineAt
    split
    · simp only [h.inferType env, h.isDefEq env, checkSpineAt_env h env d as]
    · rfl

theorem familyKeyCheck_env (h : EnvFree ops) (env : Env) (find? : Name → Option ConstantInfo)
    (d : Nat) (c : Name) (us : List Level) (ds : List Expr) :
    familyKeyCheck ops env find? d c us ds = familyKeyCheck ops Env.empty find? d c us ds := by
  unfold familyKeyCheck
  simp only [familyTelescope_env h env, checkSpineAt_env h env]

theorem familyKeyChecks_env (h : EnvFree ops) (env : Env) (find? : Name → Option ConstantInfo)
    (d : Nat) (us : List Level) (ds : List Expr) :
    ∀ cs : List Name,
      familyKeyChecks ops env find? d us ds cs = familyKeyChecks ops Env.empty find? d us ds cs
  | [] => rfl
  | c :: cs => by
    unfold familyKeyChecks
    simp only [familyKeyCheck_env h env, familyKeyChecks_env h env find? d us ds cs]

theorem nestFrame_env (h : EnvFree ops) (ctx : NestCtx) (env : Env)
    (rec : List NestHole → Nat → Nat → Expr → NestState → m (NestFieldKind × Expr × NestState))
    (prog : List NestHole) (hi : Nat) (us : List Level) (ds : List Expr) (nPc : Nat)
    (grp : List (Name × Expr)) (st : NestState) :
    nestFrame ctx ops env rec prog hi us ds nPc grp st =
      nestFrame ctx ops Env.empty rec prog hi us ds nPc grp st := by
  unfold nestFrame
  simp only [familyKeyChecks_env h env, nestCtors_env h ctx env, nestFrameSorts_env h env]

theorem nestInstType_env (h : EnvFree ops) (ctx : NestCtx) (env : Env) (hi : Nat) (key : NestKey) :
    nestInstType ctx ops env hi key = nestInstType ctx ops Env.empty hi key := by
  unfold nestInstType
  simp only [familyTelescope_env h env]

theorem nestGrowGroup_env (h : EnvFree ops) (ctx : NestCtx) (env : Env) (hi : Nat) (us : List Level)
    (ds : List Expr) : ∀ cs grp,
    nestGrowGroup ctx ops env hi us ds cs grp = nestGrowGroup ctx ops Env.empty hi us ds cs grp
  | [], _ => rfl
  | c :: cs, grp => by
    unfold nestGrowGroup
    simp only [nestInstType_env h ctx env, nestGrowGroup_env h ctx env hi us ds cs]

theorem nestContNew_env (h : EnvFree ops) (ctx : NestCtx) (env : Env)
    (rec : List NestHole → Nat → Nat → Expr → NestState → m (NestFieldKind × Expr × NestState))
    (prog : List NestHole) (kb : Nat) (n : Name) (us : List Level) (ds : List Expr) (nPc : Nat)
    (cty : Expr) (st : NestState) :
    nestContNew ctx ops env rec prog kb n us ds nPc cty st =
      nestContNew ctx ops Env.empty rec prog kb n us ds nPc cty st := by
  unfold nestContNew
  simp only [nestFrame_env h ctx env, nestGrowGroup_env h ctx env]

theorem nestContKey_env (h : EnvFree ops) (ctx : NestCtx) (env : Env)
    (rec : List NestHole → Nat → Nat → Expr → NestState → m (NestFieldKind × Expr × NestState))
    (prog : List NestHole) (kb : Nat) (n : Name) (us : List Level) (ds : List Expr) (nPc : Nat)
    (cty : Expr) (st : NestState) :
    nestContKey ctx ops env rec prog kb n us ds nPc cty st =
      nestContKey ctx ops Env.empty rec prog kb n us ds nPc cty st := by
  unfold nestContKey
  simp only [nestContNew_env h ctx env]

theorem nestCont_env (h : EnvFree ops) (ctx : NestCtx) (env : Env)
    (rec : List NestHole → Nat → Nat → Expr → NestState → m (NestFieldKind × Expr × NestState))
    (prog : List NestHole) (kb : Nat) (n : Name) (us : List Level) (args : List Expr)
    (st : NestState) :
    nestCont ctx ops env rec prog kb n us args st =
      nestCont ctx ops Env.empty rec prog kb n us args st := by
  unfold nestCont
  simp only [nestContKey_env h ctx env, nestInstType_env h ctx env]

theorem nestPos_env (h : EnvFree ops) (env : Env) (ctx : NestCtx) :
    ∀ F, nestPos ops env ctx F = nestPos ops Env.empty ctx F
  | 0 => by funext prog dep kb e st; rfl
  | F + 1 => by
    have ih := nestPos_env h env ctx F
    funext prog dep kb e st
    unfold nestPos
    simp only [h.whnf env, nestCont_env h ctx env, ih]

theorem nestRoot_env (h : EnvFree ops) (env : Env) (ctx : NestCtx) (holes : List Expr) :
    ∀ css st, nestRoot ops env ctx holes css st = nestRoot ops Env.empty ctx holes css st
  | [], _ => rfl
  | cs :: css, st => by
    have ih := nestRoot_env h env ctx holes css
    unfold nestRoot
    simp only [nestCtors_env h ctx env, nestPos_env h env ctx, ih]

theorem nestSeeds_env (h : EnvFree ops) (env : Env) (ctx : NestCtx) :
    ∀ ks st, nestSeeds ops env ctx ks st = nestSeeds ops Env.empty ctx ks st
  | [], _ => rfl
  | (key, nPc) :: ks, st => by
    have ih := nestSeeds_env h env ctx ks
    unfold nestSeeds
    simp only [nestContKey_env h ctx env, nestPos_env h env ctx, nestInstType_env h ctx env, ih]

theorem checkBlockPositivity_env (h : EnvFree ops) (env : Env)
    (find? : Name → Option ConstantInfo) (p : BlockShape) :
    checkBlockPositivity ops env find? p =
      checkBlockPositivity ops Env.empty find? p := by
  unfold checkBlockPositivity
  simp only [nestRoot_env h env, checkAbsCtorSortsAll_env h env]

end EnvNormal

/-! ## The recursor stage's reads -/

section RecStage

variable {ops : CheckerOps m}

omit [MonadExceptOf CheckError m] in
theorem targetParamsDefEq_env (h : EnvFree ops) (env : Env) (d : Nat) (absM : Expr → Expr)
    (pfvs : List Expr) :
    ∀ as bs, targetParamsDefEq ops env d absM pfvs as bs =
      targetParamsDefEq ops Env.empty d absM pfvs as bs
  | [], [] => rfl
  | a :: as, b :: bs => by
    have ih := targetParamsDefEq_env h env d absM pfvs as bs
    unfold targetParamsDefEq
    simp only [h.inferType env, h.isDefEq env, ih]
  | [], _ :: _ => by unfold targetParamsDefEq; rfl
  | _ :: _, [] => by unfold targetParamsDefEq; rfl

omit [MonadExceptOf CheckError m] in
theorem targetClassMatch_env (h : EnvFree ops) (env : Env) (p : BlockShape)
    (formerTys pfvs : List Expr) (us : List Level) (ds : List Expr) (lvls : List Level)
    (eds : List Expr) :
    targetClassMatch ops env p formerTys pfvs us ds lvls eds =
      targetClassMatch ops Env.empty p formerTys pfvs us ds lvls eds := by
  unfold targetClassMatch
  simp only [targetParamsDefEq_env h env]

omit [MonadExceptOf CheckError m] in
theorem targetMajorNfs_env (h : EnvFree ops) (env : Env) (p : BlockShape)
    (formerTys pfvs : List Expr) (us : List Level) (ds : List Expr)
    (ctors : List (ConstantVal × Nat)) :
    ∀ es, targetMajorNfs ops env p formerTys pfvs us ds ctors es =
      targetMajorNfs ops Env.empty p formerTys pfvs us ds ctors es
  | [] => rfl
  | e :: es => by
    have ih := targetMajorNfs_env h env p formerTys pfvs us ds ctors es
    unfold targetMajorNfs
    simp only [targetClassMatch_env h env, ih]

omit [MonadExceptOf CheckError m] in
theorem targetPinTys_env (h : EnvFree ops) (env : Env) (d : Nat) :
    ∀ xs, targetPinTys ops env d xs = targetPinTys ops Env.empty d xs
  | [] => rfl
  | x :: xs => by
    have ih := targetPinTys_env h env d xs
    unfold targetPinTys
    simp only [h.inferType env, ih]

theorem targetMajorPins_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (rP : Nat) (M : TargetMajor) :
    targetMajorPins ops fe₁ rP M = targetMajorPins ops fe₂ rP M := by
  unfold targetMajorPins
  simp only [targetPinTys_env h fe₁.env, targetPinTys_env h fe₂.env, hfe,
    familyKeyCheck_env h fe₁.env, familyKeyCheck_env h fe₂.env]

omit [MonadExceptOf CheckError m] in
theorem targetK53_env (h : EnvFree ops) (env : Env) (p : BlockShape) (formerTys : List Expr)
    (Mc : TargetMajor) (tele : List Expr) (majDom f : Expr) :
    targetK53 ops env p formerTys Mc tele majDom f =
      targetK53 ops Env.empty p formerTys Mc tele majDom f := by
  unfold targetK53
  simp only [targetClassMatch_env h env]

theorem classNodesAgree_env (h : EnvFree ops) (env : Env) (p : BlockShape)
    (formerTys : List Expr) (Mc : TargetMajor) (tele : List Expr) (leaf : Expr)
    (fvs : List Expr) (i : Nat) (ctor : Name) :
    ∀ es, classNodesAgree ops env p formerTys Mc tele leaf fvs i ctor es =
      classNodesAgree ops Env.empty p formerTys Mc tele leaf fvs i ctor es
  | [] => rfl
  | e :: es => by
    have ih := classNodesAgree_env h env p formerTys Mc tele leaf fvs i ctor es
    unfold classNodesAgree
    simp only [targetK53_env h env, ih]

theorem classFieldsAgree_env (h : EnvFree ops) (env : Env) (p : BlockShape)
    (formerTys : List Expr) (Ms : List TargetMajor) (fvs : List Expr) (ctor : Name)
    (E : List NestCtorNf) :
    ∀ i ks, classFieldsAgree ops env p formerTys Ms fvs ctor E i ks =
      classFieldsAgree ops Env.empty p formerTys Ms fvs ctor E i ks
  | _, [] => rfl
  | i, .ordinary :: ks => by
    unfold classFieldsAgree
    exact classFieldsAgree_env h env p formerTys Ms fvs ctor E (i + 1) ks
  | i, .recursive t tele :: ks => by
    have ih := classFieldsAgree_env h env p formerTys Ms fvs ctor E (i + 1) ks
    unfold classFieldsAgree
    simp only [classNodesAgree_env h env, ih]

theorem classCtorOf_env (h : EnvFree ops) (env : Env) (p : BlockShape) (formerTys : List Expr)
    (rd : ClassRead) (Ms : List TargetMajor) (c : Nat) (ctor : ConstantVal × Nat) :
    classCtorOf ops env p formerTys rd Ms c ctor = classCtorOf ops Env.empty p formerTys rd Ms c ctor := by
  unfold classCtorOf
  simp only [classFieldsAgree_env h env]

theorem classCtorsOf_env (h : EnvFree ops) (env : Env) (p : BlockShape) (formerTys : List Expr)
    (rd : ClassRead) (Ms : List TargetMajor) (c : Nat) :
    ∀ cs, classCtorsOf ops env p formerTys rd Ms c cs =
      classCtorsOf ops Env.empty p formerTys rd Ms c cs
  | [] => rfl
  | ctor :: cs => by
    have ih := classCtorsOf_env h env p formerTys rd Ms c cs
    unfold classCtorsOf
    simp only [classCtorOf_env h env, ih]

theorem classesCtors_env (h : EnvFree ops) (env : Env) (p : BlockShape) (formerTys : List Expr)
    (rd : ClassRead) (Ms : List TargetMajor) :
    ∀ c Ms', classesCtors ops env p formerTys rd Ms c Ms' =
      classesCtors ops Env.empty p formerTys rd Ms c Ms'
  | _, [] => rfl
  | c, M :: rest => by
    have ih := classesCtors_env h env p formerTys rd Ms (c + 1) rest
    unfold classesCtors
    simp only [classCtorsOf_env h env, ih]

omit [MonadExceptOf CheckError m] in
theorem classesNfs_env (h : EnvFree ops) (env : Env) (p : BlockShape) (formerTys : List Expr)
    (tbl : List NestCtorNf) :
    ∀ Ms, classesNfs ops env p formerTys tbl Ms = classesNfs ops Env.empty p formerTys tbl Ms
  | [] => rfl
  | M :: Ms => by
    have ih := classesNfs_env h env p formerTys tbl Ms
    unfold classesNfs
    simp only [targetMajorNfs_env h env, ih]

theorem targetCtorsOf_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (I : Name) :
    targetCtorsOf fe₁ I = targetCtorsOf fe₂ I := by
  simp only [targetCtorsOf, hfe]

theorem targetOutsideInst_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (I : Name) (us : List Level) (ds : List Expr) :
    targetOutsideInst ops fe₁ I us ds = targetOutsideInst ops fe₂ I us ds := by
  simp only [targetOutsideInst, hfe, familyTelescope_env h fe₁.env, familyTelescope_env h fe₂.env]

theorem targetMajorOf_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (p : BlockShape) (pfvs fvs : List Expr)
    (mty : Expr) :
    targetMajorOf ops fe₁ p pfvs fvs mty = targetMajorOf ops fe₂ p pfvs fvs mty := by
  unfold targetMajorOf
  simp only [targetCtorsOf_congr hfe, targetOutsideInst_congr h hfe]

theorem classMajors_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (p : BlockShape) (pfvs : List Expr) :
    ∀ keys, classMajors ops fe₁ p pfvs keys = classMajors ops fe₂ p pfvs keys
  | [] => rfl
  | key :: keys => by
    have ih := classMajors_congr h hfe p pfvs keys
    unfold classMajors
    simp only [targetMajorOf_congr h hfe, targetMajorPins_congr h hfe, ih]

theorem classNPcOf_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) (p : BlockShape) :
    classNPcOf p fe₁ = classNPcOf p fe₂ := by
  funext I
  simp only [classNPcOf, hfe]

theorem checkBlockClasses_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (p : BlockShape) (params : List Expr) :
    checkBlockClasses ops fe₁ p params =
      checkBlockClasses ops fe₂ p params := by
  unfold checkBlockClasses
  simp only [classNPcOf_congr hfe, classMajors_congr h hfe]

theorem classFormerTy_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (formers : List ConstantVal) (M : TargetMajor) :
    classFormerTy ops fe₁ formers M = classFormerTy ops fe₂ formers M := by
  simp only [classFormerTy, hfe, familyTelescope_env h fe₁.env, familyTelescope_env h fe₂.env]

theorem classFormerTy_congr' (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (formers : List ConstantVal) :
    (classFormerTy ops fe₁ formers : TargetMajor → m Expr) = classFormerTy ops fe₂ formers :=
  funext (classFormerTy_congr h hfe formers)

theorem classConstOk_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (cv : ConstantVal) : classConstOk ops fe₁ cv = classConstOk ops fe₂ cv := by
  unfold classConstOk
  simp only [hfe, constsResolveF_congr hfe, h.inferType fe₁.env, h.inferType fe₂.env,
    h.ensureSort fe₁.env, h.ensureSort fe₂.env]

theorem classRecTyOk_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (g : ClassGen) (k : Nat) (rc : RecShape) (cvRi : ConstantVal) (c : Nat) :
    classRecTyOk ops fe₁ g k rc cvRi c = classRecTyOk ops fe₂ g k rc cvRi c := by
  unfold classRecTyOk classRecTyCheck
  simp only [classConstOk_congr h hfe, h.isDefEq fe₁.env, h.isDefEq fe₂.env]

theorem classRecTysOk_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (g : ClassGen) (k : Nat) :
    ∀ rcs cvs cs, classRecTysOk ops fe₁ g k rcs cvs cs = classRecTysOk ops fe₂ g k rcs cvs cs
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    have ih := classRecTysOk_congr h hfe g k rcs cvs cs
    unfold classRecTysOk
    simp only [classRecTyOk_congr h hfe, ih]
  | [], _, _ => by unfold classRecTysOk; rfl
  | _ :: _, [], _ => by unfold classRecTysOk; rfl
  | _ :: _, _ :: _, [] => by unfold classRecTysOk; rfl

theorem classStreamRecs_congr (h : EnvFree ops) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) :
    ∀ rcs, classStreamRecs ops fe₁ rcs = classStreamRecs ops fe₂ rcs
  | [] => rfl
  | rc :: rcs => by
    have ih := classStreamRecs_congr h hfe rcs
    unfold classStreamRecs
    simp only [checkConstantValF_congr h hfe, ih]

end RecStage

/-! ## The install stages' twins -/

section CStages

variable {cfg : CoreConfig} {fe₁ fe₂ : FEnv}

theorem checkStructDomsAtC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (off : Nat) (fvs doms : Array Expr) :
    ∀ j, checkStructDomsAtC cfg.mode fe₁ off fvs doms j = checkStructDomsAtC cfg.mode fe₂ off fvs doms j
  | 0 => rfl
  | j + 1 => by
    have ih := checkStructDomsAtC_congr hfe htb off fvs doms j
    unfold checkStructDomsAtC
    simp only [knotI_congr hfe htb]
    rw [ih]

theorem checkBlockDomsAtC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (off : Nat) (fvs doms : List Expr) :
    ∀ j, checkBlockDomsAtC cfg.mode fe₁ off fvs doms j = checkBlockDomsAtC cfg.mode fe₂ off fvs doms j
  | 0 => rfl
  | j + 1 => by
    have ih := checkBlockDomsAtC_congr hfe htb off fvs doms j
    unfold checkBlockDomsAtC
    simp only [knotI_congr hfe htb]
    rw [ih]

theorem checkStructFieldSortsC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (isProp large : Bool) (sl : Level) (nP : Nat)
    (fvs : Array Expr) (idxArgs : List Expr) :
    ∀ j, checkStructFieldSortsC cfg.mode fe₁ isProp large sl nP fvs idxArgs j =
      checkStructFieldSortsC cfg.mode fe₂ isProp large sl nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    have ih := checkStructFieldSortsC_congr hfe htb isProp large sl nP fvs idxArgs j
    unfold checkStructFieldSortsC
    simp only [knotI_congr hfe htb]
    rw [ih]

theorem checkStructFieldSortsIC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (isProp large : Bool) (sl : Level) (nP : Nat)
    (fvs idxArgs : List Expr) :
    ∀ j, checkStructFieldSortsIC cfg.mode fe₁ isProp large sl nP fvs idxArgs j =
      checkStructFieldSortsIC cfg.mode fe₂ isProp large sl nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    have ih := checkStructFieldSortsIC_congr hfe htb isProp large sl nP fvs idxArgs j
    unfold checkStructFieldSortsIC
    simp only [knotI_congr hfe htb]
    rw [ih]

theorem checkBlockTeleC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (nP : Nat) (ms : MemberShape) :
    checkBlockTeleC cfg.mode fe₁ nP ms = checkBlockTeleC cfg.mode fe₂ nP ms := by
  unfold checkBlockTeleC
  simp only [checkConstantValC_congr hfe htb]

theorem checkBlockTelesC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (nP : Nat) :
    ∀ ms, checkBlockTelesC cfg.mode fe₁ nP ms = checkBlockTelesC cfg.mode fe₂ nP ms
  | [] => rfl
  | ms :: rest => by
    have ih := checkBlockTelesC_congr hfe htb nP rest
    unfold checkBlockTelesC
    simp only [checkBlockTeleC_congr hfe htb, ih]

theorem checkBlockAgreeC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (nP : Nat) (cvTa0 : ConstantVal) (s0 : Level) :
    ∀ cvs, checkBlockAgreeC cfg.mode fe₁ nP cvTa0 s0 cvs = checkBlockAgreeC cfg.mode fe₂ nP cvTa0 s0 cvs
  | [] => rfl
  | (cvTa, sl) :: rest => by
    have ih := checkBlockAgreeC_congr hfe htb nP cvTa0 s0 rest
    unfold checkBlockAgreeC
    simp only [checkBlockDomsAtC_congr hfe htb, ih]

theorem checkSumCtorC_congr {fe₀₁ fe₀₂ : FEnv} (hfe₀ : fe₀₁.find? = fe₀₂.find?)
    (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?) (T : Name)
    (lps : List Name) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal) (nF : Nat) (cvTa : ConstantVal) :
    checkSumCtorC cfg.mode fe₀₁ fe₁ T lps nP nIdx resSort isProp large cvC nF cvTa =
      checkSumCtorC cfg.mode fe₀₂ fe₂ T lps nP nIdx resSort isProp large cvC nF cvTa := by
  unfold checkSumCtorC
  simp only [checkConstantValC_congr hfe htb, checkStructDomsAtC_congr hfe htb,
    constsResolveFC_congr hfe₀, checkStructFieldSortsC_congr hfe htb]

theorem checkSumCtorsC_congr {fe₀₁ fe₀₂ : FEnv} (hfe₀ : fe₀₁.find? = fe₀₂.find?)
    (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?) (T : Name)
    (lps : List Name) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal) :
    ∀ cs, checkSumCtorsC cfg.mode fe₀₁ fe₁ T lps nP nIdx resSort isProp large cvTa cs =
      checkSumCtorsC cfg.mode fe₀₂ fe₂ T lps nP nIdx resSort isProp large cvTa cs
  | [] => rfl
  | c :: cs => by
    have ih := checkSumCtorsC_congr hfe₀ hfe htb T lps nP nIdx resSort isProp large cvTa cs
    unfold checkSumCtorsC
    simp only [checkSumCtorC_congr hfe₀ hfe htb, ih]

theorem checkBlockCtorsC_congr {fe₀₁ fe₀₂ : FEnv} (hfe₀ : fe₀₁.find? = fe₀₂.find?)
    (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?) (p : BlockShape) :
    ∀ xs, checkBlockCtorsC cfg.mode fe₀₁ fe₁ p xs = checkBlockCtorsC cfg.mode fe₀₂ fe₂ p xs
  | [] => rfl
  | ms :: rest => by
    have ih := checkBlockCtorsC_congr hfe₀ hfe htb p rest
    unfold checkBlockCtorsC
    simp only [checkSumCtorsC_congr hfe₀ hfe htb, ih]

theorem checkBlockIdxSortsC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (p : BlockShape) :
    ∀ xs, checkBlockIdxSortsC cfg.mode fe₁ p xs = checkBlockIdxSortsC cfg.mode fe₂ p xs
  | [] => rfl
  | ms :: rest => by
    have ih := checkBlockIdxSortsC_congr hfe htb p rest
    unfold checkBlockIdxSortsC
    simp only [checkStructFieldSortsIC_congr hfe htb, ih]

theorem checkBlockBoundC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (p : BlockShape) :
    checkBlockBoundC cfg.mode fe₁ p = checkBlockBoundC cfg.mode fe₂ p := by
  unfold checkBlockBoundC
  rw [checkBlockCtorsC_congr hfe hfe htb]

end CStages

/-! ## The pushes, as lists -/

theorem consBlockIndsF_eq_pushAll (p₁ : BlockShape) (isRec : Bool) :
    ∀ (formers : List ConstantVal) (i : Nat) (fe : FEnv),
      ∃ L, consBlockIndsF p₁ isRec formers i fe = FEnv.pushAll L fe ∧
        ∀ fe', consBlockIndsF p₁ isRec formers i fe' = FEnv.pushAll L fe'
  | [], _, _ => ⟨[], rfl, fun _ => rfl⟩
  | cvTa :: rest, i, fe => by
    obtain ⟨L, -, hL⟩ := consBlockIndsF_eq_pushAll p₁ isRec rest (i + 1)
      (fe.push (.indInfo cvTa (blockCapsAt p₁ i isRec)))
    exact ⟨.indInfo cvTa (blockCapsAt p₁ i isRec) :: L, hL _, fun fe' => hL _⟩

theorem consSumCtorsF_eq_pushAll (nP : Nat) (T : Name) :
    ∀ (cs : List (ConstantVal × Nat)),
      ∃ L, ∀ fe, consSumCtorsF nP T cs fe = FEnv.pushAll L fe
  | [] => ⟨[], fun _ => rfl⟩
  | c :: cs => by
    obtain ⟨L, hL⟩ := consSumCtorsF_eq_pushAll nP T cs
    exact ⟨.ctorInfo c.1 nP c.2 T :: L, fun fe => hL _⟩

theorem consBlockCtorsF_eq_pushAll (nP : Nat) :
    ∀ (css : List (Name × List (ConstantVal × Nat))),
      ∃ L, ∀ fe, consBlockCtorsF nP css fe = FEnv.pushAll L fe
  | [] => ⟨[], fun _ => rfl⟩
  | (T, cs) :: css => by
    obtain ⟨L₁, h₁⟩ := consSumCtorsF_eq_pushAll nP T cs
    obtain ⟨L₂, h₂⟩ := consBlockCtorsF_eq_pushAll nP css
    exact ⟨L₁ ++ L₂, fun fe => by
      show consBlockCtorsF nP css (consSumCtorsF nP T cs fe) = _
      rw [h₁, h₂, FEnv.pushAll_append]⟩

/-! ## The rule stage and the recursor stage -/

section Rules

variable {ops : CheckerOps m}

theorem classRuleOk_twin (h : EnvFree ops) {feT₁ feT₂ feR₁ feR₂ : FEnv}
    (hT : Expr.constsResolveF feT₁ = Expr.constsResolveF feT₂)
    (hR : Expr.constsResolveF feR₁ = Expr.constsResolveF feR₂)
    (cvR : ConstantVal) (n : Nat) (gen : Expr) :
    classRuleOk ops feT₁ feR₁ cvR n gen = classRuleOk ops feT₂ feR₂ cvR n gen := by
  unfold classRuleOk classRuleCheck
  simp only [hT, hR, h.inferType feR₁.env, h.inferType feR₂.env]

theorem classRulesOk_twin (h : EnvFree ops) {feT₁ feT₂ feR₁ feR₂ : FEnv}
    (hT : Expr.constsResolveF feT₁ = Expr.constsResolveF feT₂)
    (hR : Expr.constsResolveF feR₁ = Expr.constsResolveF feR₂)
    (g : ClassGen) (recOf : Nat → Option Name) (cvR : ConstantVal) (c : Nat) :
    ∀ xs, classRulesOk ops feT₁ feR₁ g recOf cvR c xs =
      classRulesOk ops feT₂ feR₂ g recOf cvR c xs
  | [] => rfl
  | x :: xs => by
    have ih := classRulesOk_twin h hT hR g recOf cvR c xs
    unfold classRulesOk
    simp only [classRuleOk_twin h hT hR, ih]

theorem classRecsRulesOk_twin (h : EnvFree ops) {feT₁ feT₂ feR₁ feR₂ : FEnv}
    (hT : Expr.constsResolveF feT₁ = Expr.constsResolveF feT₂)
    (hR : Expr.constsResolveF feR₁ = Expr.constsResolveF feR₂)
    (g : ClassGen) (recOf : Nat → Option Name) :
    ∀ cvs cs, classRecsRulesOk ops feT₁ feR₁ g recOf cvs cs =
      classRecsRulesOk ops feT₂ feR₂ g recOf cvs cs
  | cvG :: cvs, c :: cs => by
    have ih := classRecsRulesOk_twin h hT hR g recOf cvs cs
    unfold classRecsRulesOk
    simp only [classRulesOk_twin h hT hR, ih]
  | [], _ => by unfold classRecsRulesOk; rfl
  | _ :: _, [] => by unfold classRecsRulesOk; rfl

theorem recDomsAt_envFree (h : EnvFree ops) (env₁ env₂ : Env) (rec : Name)
    (sfvs gfvs : List Expr) :
    ∀ j k, recDomsAt ops env₁ rec sfvs gfvs j k = recDomsAt ops env₂ rec sfvs gfvs j k
  | _, 0 => rfl
  | j, k + 1 => by
    simp only [recDomsAt, h.isDefEq env₁, h.isDefEq env₂,
      recDomsAt_envFree h env₁ env₂ rec sfvs gfvs (j + 1) k]

theorem recTyOpened_envFree (h : EnvFree ops) (env₁ env₂ : Env) (rec : Name) (n : Nat) :
    ∀ os og, recTyOpened ops env₁ rec n os og = recTyOpened ops env₂ rec n os og
  | some (_, _), some (_, _) => by
    simp only [recTyOpened, h.isDefEq env₁, h.isDefEq env₂, recDomsAt_envFree h env₁ env₂]
  | none, _ => rfl
  | some (_, _), none => rfl

/-- The stored recursors' check (task #431) reads its index through
the constant-resolution gate alone, and through operations that ignore their environment. -/
theorem streamRecsCheck_twin (h : EnvFree ops) {fe₁ fe₂ : FEnv}
    (hR : ∀ e : Expr, e.constsResolveF fe₁ = e.constsResolveF fe₂) :
    ∀ recs out, streamRecsCheck ops fe₁ recs out = streamRecsCheck ops fe₂ recs out
  | [], [] => rfl
  | rc :: rcs, g :: gs => by
    have ih := streamRecsCheck_twin h hR rcs gs
    have hrules : ∀ lps rec rP rs gs', streamRulesCheck ops fe₁ rec lps rP rs gs'
        = streamRulesCheck ops fe₂ rec lps rP rs gs' := by
      intro lps rec rP rs
      induction rs with
      | nil => intro gs'; cases gs' <;> rfl
      | cons r rs ihr =>
        intro gs'
        cases gs' with
        | nil => rfl
        | cons g' gs' =>
          simp only [streamRulesCheck, ruleAgree, hR, h.inferType fe₁.env, h.inferType fe₂.env,
            h.isDefEq fe₁.env, h.isDefEq fe₂.env, ihr]
    simp only [streamRecsCheck, streamRecCheck, streamRecCompare, recTyCheck, ih, hrules, hR,
      h.inferType fe₁.env, h.inferType fe₂.env, h.ensureSort fe₁.env, h.ensureSort fe₂.env,
      recTyOpened_envFree h fe₁.env fe₂.env]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

end Rules

section RecStageC

variable {cfg : CoreConfig}

theorem classFeR_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    Twin (classFeR p Ms cvGs recCls fe₁) (classFeR p Ms cvGs recCls fe₂) := by
  unfold classFeR
  rw [consBlockRecsBareF_eq_pushAll, consBlockRecsBareF_eq_pushAll]
  exact ht.pushAll _

/-- The rule-less recursors' overlays on twin indices answer alike. -/
theorem classFeROvl_find?_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    (classFeROvl p Ms cvGs recCls fe₁).find? = (classFeROvl p Ms cvGs recCls fe₂).find? := by
  rw [classFeROvl_find? ht.ovl₁, classFeROvl_find? ht.ovl₂]
  exact (classFeR_twin ht p Ms cvGs recCls).find

/-- The rule-less recursors' overlays on twin indices answer the table
lookups alike. -/
theorem classFeROvl_findTable?_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    (classFeROvl p Ms cvGs recCls fe₁).findTable? =
      (classFeROvl p Ms cvGs recCls fe₂).findTable? := by
  rw [classFeROvl_findTable? ht.ovl₁, classFeROvl_findTable? ht.ovl₂]
  exact (classFeR_twin ht p Ms cvGs recCls).findTable

/-- **The recursor stage at twin indices is the same stage.** -/
theorem genRecCheckC_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) (p : BlockShape)
    (nestedBit : Bool) (params : List Expr) (tbl : List NestCtorNf) (rd : ClassRead)
    (Ms : List TargetMajor) (block : List ConstantInfo) :
    genRecCheckC cfg.mode fe₁ p nestedBit params tbl rd Ms block =
      genRecCheckC cfg.mode fe₂ p nestedBit params tbl rd Ms block := by
  have hfe := ht.find
  have key : ∀ (Ms' : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat)
      (g : ClassGen) (recOf : Nat → Option Name) ,
      classRecsRulesOk (sharedOpsRuleR cfg (classFeROvl p Ms' cvGs recCls fe₁))
          fe₁ (classFeROvl p Ms' cvGs recCls fe₁) g recOf cvGs recCls
        = classRecsRulesOk (sharedOpsRuleR cfg (classFeROvl p Ms' cvGs recCls fe₂))
          fe₂ (classFeROvl p Ms' cvGs recCls fe₂) g recOf cvGs recCls := by
    intro Ms' cvGs recCls g recOf
    have hR := classFeROvl_find?_twin ht p Ms' cvGs recCls
    have hRt := classFeROvl_findTable?_twin ht p Ms' cvGs recCls
    rw [sharedOpsRuleR_congr cfg hR hRt]
    exact classRecsRulesOk_twin (sharedOpsRuleR_envFree cfg _)
      (funext (constsResolveF_congr hfe)) (funext (constsResolveF_congr hR)) g recOf cvGs recCls
  unfold genRecCheckC
  simp only [classStreamRecsC_eq, classesNfsC_eq, classesCtorsC_eq, classFormerTyC_eq,
    ClassGen.prefixBindersC_eq, classRecTysOkC_eq, classRecsRulesOkC_eq]
  simp only [key, sharedOpsC_congr hfe ht.findTable,
    classStreamRecs_congr (sharedOpsC_envFree cfg fe₂) hfe,
    classesNfs_env (sharedOpsC_envFree cfg fe₂) fe₁.env,
    classesNfs_env (sharedOpsC_envFree cfg fe₂) fe₂.env,
    classesCtors_env (sharedOpsC_envFree cfg fe₂) fe₁.env,
    classesCtors_env (sharedOpsC_envFree cfg fe₂) fe₂.env,
    classFormerTy_congr' (sharedOpsC_envFree cfg fe₂) hfe, classRecTysOk_congr (sharedOpsC_envFree cfg fe₂) hfe]

end RecStageC

/-! ## The block install, push for push -/

section Blocks

variable {cfg : CoreConfig}

/-- Chaining FEnv-producing runs: the second at the first's results. -/
theorem RelRun.bind_push {β : Type} {R' : β → β → Prop} {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    {x₁ x₂ : CheckCM FEnv} {k₁ k₂ : FEnv → CheckCM β}
    (hx : RelRun (PushedFrom fe₁ fe₂) x₁ x₂)
    (hk : ∀ L Q, Twin (FEnv.pushDelta L Q fe₁) (FEnv.pushDelta L Q fe₂) →
      RelRun R' (k₁ (FEnv.pushDelta L Q fe₁)) (k₂ (FEnv.pushDelta L Q fe₂))) :
    RelRun R' (x₁ >>= k₁) (x₂ >>= k₂) :=
  RelRun.bind hx fun _ _ ⟨L, Q, h₁, h₂⟩ => h₁ ▸ h₂ ▸ hk L Q (ht.pushDelta L Q)

theorem checkStructProjTableC_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) (t : ProjTable) :
    checkStructProjTableC t fe₁ = checkStructProjTableC t fe₂ := by
  unfold checkStructProjTableC
  simp only [constsResolveFC_congr ht.find, ht.find, ht.findTable]

theorem checkBlockTablesC_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) :
    ∀ Q : List ProjTable, checkBlockTablesC fe₁ Q = checkBlockTablesC fe₂ Q
  | [] => rfl
  | t :: rest => by
    unfold checkBlockTablesC
    rw [checkBlockTablesC_twin ht rest, checkStructProjTableC_twin ht]

/-- The relation of two block passes: the same pass but for its
environment, which is the same pushes onto the twins. -/
def PassRel (fe₁ fe₂ : FEnv) (q₁ q₂ : BlockPass FEnv) : Prop :=
  ∃ (L : List ConstantInfo) (Q : List ProjTable),
    q₁ = { q₂ with env₁ := FEnv.pushDelta L Q fe₁ } ∧ q₂.env₁ = FEnv.pushDelta L Q fe₂

theorem consBlockIndsF_pushed (p₁ : BlockShape) (isRec : Bool) (formers : List ConstantVal)
    (i : Nat) (fe₁ fe₂ : FEnv) :
    PushedFrom fe₁ fe₂ (consBlockIndsF p₁ isRec formers i fe₁) (consBlockIndsF p₁ isRec formers i fe₂) := by
  obtain ⟨L, hL, hL'⟩ := consBlockIndsF_eq_pushAll p₁ isRec formers i fe₁
  exact ⟨L, [], hL, hL' fe₂⟩

theorem checkBlockIndsC_twin {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (p : BlockShape)
    (isRec : Bool) :
    RelRun (fun a₁ a₂ => PushedFrom fe₁ fe₂ a₁.1 a₂.1 ∧ a₁.2 = a₂.2)
      (checkBlockIndsC cfg.mode fe₁ p isRec) (checkBlockIndsC cfg.mode fe₂ p isRec) := by
  unfold checkBlockIndsC
  simp only [checkBlockTeleC_congr hfe htb, checkBlockTelesC_congr hfe htb,
    checkBlockAgreeC_congr hfe htb]
  relrun
  all_goals exact RelRun.pure ⟨consBlockIndsF_pushed _ _ _ _ _ _, rfl⟩

theorem checkBlockPassS_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    (p₀ : BlockShape) (isRec : Bool) :
    RelRun (PassRel fe₁ fe₂) (checkBlockPassS cfg.mode fe₁ p₀ isRec)
      (checkBlockPassS cfg.mode fe₂ p₀ isRec) := by
  unfold checkBlockPassS
  simp only [checkBlockClassesC_eq, blockNestCtxC_eq, checkBlockPositivityC_eq, nestSeedsC_eq,
    classSeedsC_eq]
  refine RelRun.bind (checkBlockIndsC_twin ht.find ht.findTable p₀ isRec) ?_
  rintro ⟨a₁, p₁⟩ ⟨a₂, p₁'⟩ ⟨⟨L, Q, rfl, rfl⟩, he⟩
  simp only at he
  subst he
  have htL := ht.pushDelta L Q
  have h := sharedOpsC_envFree cfg (FEnv.pushDelta L Q fe₂)
  simp only [sharedOpsC_congr htL.find htL.findTable,
    checkBlockCtorsC_congr htL.find htL.find htL.findTable, htL.find,
    checkBlockClasses_congr h htL.find,
    checkBlockPositivity_env h (FEnv.pushDelta L Q fe₁).env,
    checkBlockPositivity_env h (FEnv.pushDelta L Q fe₂).env,
    nestSeeds_env h (FEnv.pushDelta L Q fe₁).env, nestSeeds_env h (FEnv.pushDelta L Q fe₂).env]
  relrun
  all_goals exact RelRun.pure ⟨L, Q, rfl, rfl⟩

theorem checkBlockTailS_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    (block : List ConstantInfo) {q₁ q₂ : BlockPass FEnv} (hq : PassRel fe₁ fe₂ q₁ q₂)
    (Q₀ : List ProjTable) :
    RelRun Eq (checkBlockTailS cfg.mode block q₁ Q₀) (checkBlockTailS cfg.mode block q₂ Q₀) := by
  obtain ⟨L, Q, rfl, hq₂⟩ := hq
  obtain ⟨env₁, p, kinds, params, rd, cls, tbl⟩ := q₂
  simp only at hq₂
  subst hq₂
  unfold checkBlockTailS
  dsimp only
  simp only [streamRecsCheckC_eq]
  generalize p.ctorGroups = memberCtors
  have htL := ht.pushDelta L Q
  obtain ⟨L₂, hL₂⟩ := consBlockCtorsF_eq_pushAll p.nP memberCtors
  have ht₂ : Twin (consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₁))
      (consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₂)) := by
    rw [hL₂, hL₂]; exact htL.pushAll L₂
  -- the stored recursors' check, at the generated recursors' overlays
  have hO : ∀ X : List ConstantInfo,
      streamRecsCheck
          (sharedOpsC cfg ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₁)).overlay
            X.reverse))
          ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₁)).overlay X.reverse)
        = streamRecsCheck
          (sharedOpsC cfg ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₂)).overlay
            X.reverse))
          ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₂)).overlay X.reverse) := by
    intro X
    have hf : ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₁)).overlay X.reverse).find?
        = ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₂)).overlay X.reverse).find? := by
      rw [find?_overlay_pushAll ht₂.ovl₁, find?_overlay_pushAll ht₂.ovl₂]
      exact (ht₂.pushAll X).find
    have htb : ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₁)).overlay
        X.reverse).findTable?
        = ((consBlockCtorsF p.nP memberCtors (FEnv.pushDelta L Q fe₂)).overlay
          X.reverse).findTable? := by
      rw [findTable?_overlay_pushAll ht₂.ovl₁, findTable?_overlay_pushAll ht₂.ovl₂]
      exact (ht₂.pushAll X).findTable
    funext recs out
    rw [sharedOpsC_congr hf htb]
    exact streamRecsCheck_twin (sharedOpsC_envFree cfg _)
      (constsResolveF_congr hf) recs out
  simp only [htL.findTable, checkBlockBoundC_congr htL.find htL.findTable,
    checkBlockIdxSortsC_congr htL.find htL.findTable, genRecCheckC_twin ht₂, hO]
  rw [hL₂, hL₂, checkBlockTablesC_twin (htL.pushAll L₂)]
  relrun
  all_goals exact RelRun.of_eq

/-- The reduced members read the index through its lookups alone. -/
theorem reduceMemberS_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (nP : Nat) (ms : MemberShape) :
    reduceMemberS cfg.mode fe₁ ms nP = reduceMemberS cfg.mode fe₂ ms nP := by
  have h := sharedOpsC_envFree cfg fe₂
  simp only [reduceMemberS, reducedFormerC_eq, reducedFormer, knotI_congr hfe htb,
    sharedOpsC_congr hfe htb, checkConstantValC_congr hfe htb,
    whnfTelescope_env h fe₁.env, whnfTelescope_env h fe₂.env]

theorem reduceMembersS_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (nP : Nat) :
    ∀ l, reduceMembersS cfg.mode fe₁ nP l = reduceMembersS cfg.mode fe₂ nP l
  | [] => rfl
  | ms :: rest => by
    unfold reduceMembersS
    simp only [reduceMemberS_congr hfe htb, reduceMembersS_congr hfe htb nP rest]

theorem checkBlockKS_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    (block : List ConstantInfo) (p₀ : BlockShape) :
    RelRun (PushedFrom fe₁ fe₂) (checkBlockKS cfg.mode fe₁ block p₀)
      (checkBlockKS cfg.mode fe₂ block p₀) := by
  unfold checkBlockKS
  rw [reduceMembersS_congr (cfg := cfg) ht.find ht.findTable]
  relrun
  all_goals
    exact RelRun.bind (checkBlockPassS_twin ht _ _) fun _ _ hq =>
      RelRun.bind RelRun.of_eq fun Q _ hQ => hQ ▸
        RelRun.bind (checkBlockTailS_twin ht block hq Q) fun _ _ _ => RelRun.pure ⟨_, _, rfl, rfl⟩

end Blocks

/-! ## Every declaration step, push for push -/

section Decls

variable {cfg : CoreConfig} {allow : Bool}

theorem checkQuotRecordC_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂) (k : QuotKind)
    (cv : ConstantVal) :
    RelRun (PushedFrom fe₁ fe₂) (checkQuotRecordC fe₁ k cv) (checkQuotRecordC fe₂ k cv) := by
  unfold checkQuotRecordC
  simp only [ht.find]
  relrun
  all_goals exact installBasisDeclF_twin ht.find _

/-- The block install, push for push at twins. -/
theorem checkIndDeclC_twin {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    (block : List ConstantInfo) (nP : Nat) :
    RelRun (PushedFrom fe₁ fe₂) (checkIndDeclC cfg.mode fe₁ block nP)
      (checkIndDeclC cfg.mode fe₂ block nP) := by
  unfold checkIndDeclC
  relrun
  all_goals first
    | exact checkBlockKS_twin ht block _
    | exact RelRun.ofThrow
    | refine RelRun.bind_push ht (checkBlockKS_twin ht block _) fun L Q ht' => ?_
      rw [ht'.find]
      split
      · exact RelRun.pure ⟨L, Q, rfl, rfl⟩
      · exact RelRun.ofThrow

/-- **A declaration's own checks at twin indices push the same constants onto each, or fail
alike.** -/
theorem checkDeclKindC_twin (pins : List NatOpPinSet) {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    (pd : Declaration) :
    RelRun (PushedFrom fe₁ fe₂) (checkDeclKindC cfg.mode allow pins fe₁ pd)
      (checkDeclKindC cfg.mode allow pins fe₂ pd) := by
  have hfe := ht.find
  have htb := ht.findTable
  cases pd with
  | defnDecl cv value hint =>
    unfold checkDeclKindC
    simp only [checkConstantValC_congr hfe htb]
    refine RelRun.bind_same fun _ => ?_
    -- the same record on both sides, certified against overlays that answer as the twin pushes
    -- do, pushed last
    rw [checkDefnValCI_congr hfe htb]
    refine RelRun.bind_same fun ci => ?_
    have hov : (fe₁.overlay [ci]).find? = (fe₂.overlay [ci]).find? := by
      rw [find?_overlay_push ht.ovl₁, find?_overlay_push ht.ovl₂]
      exact (ht.push ci).find
    have h := sharedOpsC_envFree cfg fe₂
    simp only [natOpGuardF_congr hov, natOpStoredOkF_congr hov,
      checkByteOpF_congr h (fe₁ := fe₁) (fe₂ := fe₂) hfe htb hov, hov,
      sharedOpsC_congr hfe htb, certifyEqs_envFree h fe₁.env, certifyEqs_envFree h fe₂.env,
      checkDivModPinC_eq, checkDivModPinF_congr h hfe hov, checkOfListGateC_eq,
      checkOfListGateF_congr h hfe htb hov]
    relrun
    all_goals exact RelRun.pure (PushedFrom.push _ _ _)
  | thmDecl cv value =>
    unfold checkDeclKindC
    simp only [checkConstantValC_congr hfe htb, checkThmValCI_congr hfe htb]
    refine RelRun.bind_same fun _ => RelRun.bind_same fun ci => ?_
    exact RelRun.pure (PushedFrom.push _ _ _)
  | opaqueDecl cv value =>
    unfold checkDeclKindC
    simp only [checkConstantValC_congr hfe htb]
    refine RelRun.bind_same fun _ => ?_
    rw [checkOpaqueValCI_congr hfe htb]
    refine RelRun.bind_same fun ci => ?_
    have hov : (fe₁.overlay [ci]).find? = (fe₂.overlay [ci]).find? := by
      rw [find?_overlay_push ht.ovl₁, find?_overlay_push ht.ovl₂]
      exact (ht.push ci).find
    have h := sharedOpsC_envFree cfg fe₂
    simp only [sharedOpsC_congr hfe htb, checkReducePinC_eq, checkReducePinF_congr h hfe hov]
    relrun
    all_goals exact RelRun.pure (PushedFrom.push _ _ _)
  | axiomDecl cv =>
    unfold checkDeclKindC checkOtherAxiomC
    simp only [checkConstantValC_congr hfe htb, stdAxiomOkF_congr hfe, trustCompilerOkF_congr hfe,
      ofReduceAxOkF_congr hfe]
    relrun
    all_goals first
      | exact checkQuotRecordC_twin ht _ _
      | exact RelRun.pure (PushedFrom.refl _ _)
      | exact RelRun.pure (PushedFrom.push _ _ _)
  | indDecl block nP =>
    unfold checkDeclKindC
    exact checkIndDeclC_twin ht block nP
  | quotDecl k cv =>
    unfold checkDeclKindC
    exact checkQuotRecordC_twin ht k cv

/-- **Every declaration step at twin indices pushes the same constants
onto each, or fails alike.** -/
theorem checkDeclC_twin (pins : List NatOpPinSet) {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
    (pd : Declaration) :
    RelRun (PushedFrom fe₁ fe₂) (checkDeclC cfg.mode allow pins fe₁ pd) (checkDeclC cfg.mode allow pins fe₂ pd) := by
  unfold checkDeclC strGateBeforeC strGateAfterF
  simp only [checkStrCertPinC_eq, sharedOpsC_congr ht.find ht.findTable,
    checkStrCertPinF_congr (sharedOpsC_envFree cfg fe₂) ht.find]
  refine RelRun.bind_same fun _ => ?_
  refine RelRun.bind_push ht (checkDeclKindC_twin pins ht pd) fun L Q ht' => ?_
  have htab : strGateOkF (FEnv.pushDelta L Q fe₁) = strGateOkF (FEnv.pushDelta L Q fe₂) := by
    unfold strGateOkF strTableOkF FEnv.findProj?
    rw [ht'.findTable, FEnv.strLit_congr ht'.find]
  rw [htab]
  relrun
  all_goals exact RelRun.pure ⟨L, Q, rfl, rfl⟩

theorem checkDeclStepC_twin (pins : List NatOpPinSet) {fe₁ fe₂ : FEnv} (ht : Twin fe₁ fe₂)
   
    (pd : Declaration) :
    RelRun (PushedFrom fe₁ fe₂) (checkDeclStepC cfg.mode allow pins fe₁ pd)
      (checkDeclStepC cfg.mode allow pins fe₂ pd) := by
  unfold checkDeclStepC
  exact RelRun.bind_same fun _ => checkDeclC_twin pins ht pd

/-- The justification reads the input's index through its lookups alone. -/
theorem justifyWhy_congr (J : Solution) {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) (cv : ConstantVal) :
    justifyWhy J fe₁ cv = justifyWhy J fe₂ cv := by
  simp only [justifyWhy, hfe, htb]

/-- **The record check, with a solution or not, at twin indices.** -/
theorem checkRecordC_twin (pins : List NatOpPinSet) (J : Option Solution) {fe₁ fe₂ : FEnv}
    (ht : Twin fe₁ fe₂) (pd : Declaration) :
    RelRun (PushedFrom fe₁ fe₂) (checkRecordC cfg.mode allow pins J fe₁ pd)
      (checkRecordC cfg.mode allow pins J fe₂ pd) := by
  unfold checkRecordC
  split
  · simp only [justifyWhy_congr _ ht.find ht.findTable,
      checkConstantValC_congr ht.find ht.findTable]
    relrun
    all_goals exact RelRun.pure ⟨[_], [], rfl, rfl⟩
  · exact checkDeclStepC_twin pins ht pd

end Decls

end ConLeche.Cached
