module

public import ConLeche.Semantics.DeclRun
public import ConLeche.Kernel.CheckDecl
import ConLeche.Semantics.Bridge.Decl
import ConLeche.Verify.CheckDeclInv
import ConLeche.Verify.ReducePinInv
import ConLeche.Verify.DivModInv

@[expose] public section

/-!
# The **run-only** declaration bridges (task #161 S11a)

Each bridge below inverts one of `checkDecl`'s branches into
`Semantics/DeclRun.lean`'s run record directly: a checker inversion
(`checkConstantVal_inv`, `checkReducePin_inv`, `checkDivModPin_inv`
and the branch's own control-flow inversion), with no derivation on the
path.  `DeclRun`'s family is valuation-free outright, since
`acceptedReads_of` supplies every reading the model wants from the runs.

**What is *not* here**: the `ind` kind.  It stays `DeclRun`'s `Ind`
parameter, supplied at the call site (`checkDeclRun_ofEnvFactsK`,
`Bridge/Sound.lean`).

**A quotient record is `DeclQuotRun` verbatim** (`Bridge/Decl.lean`): its record is
guards-only.  The reserved names' check (`basisNamesOk`) is `DeclRun`'s own conjunct, read off
`checkDecl` beside the declaration's own checks (`checkDecl_inv`).
-/

namespace ConLeche.Semantics

variable {lim : Nat}

open ConLeche.Verify

variable {allow : Bool} {pins : List NatOpPinSet}

/-! ## The shared front doors, run half -/

/-- **`checkConstantVal`, inverted into the run record.**  The
inversion, the two closedness facts beside it, and `ConstantValRun`.
No `EnvFacts`, no valuation. -/
theorem constantValRun_of {env : Env}
    {cv : ConstantVal} {a b c : Bool}
    (h : checkConstantVal (pureOps (.verified lim)) env cv a b c = .ok ()) :
    cv.type.hasFvar = false ∧ cv.type.looseBVarsBounded 0 = true ∧
      ConstantValRun lim env cv cv.type := by
  obtain ⟨hfind, hnd, hlbt, hitf, stype, u, htp,
    htr, hst, hsort⟩ := checkConstantVal_inv h
  exact ⟨hitf, hlbt,
    Option.isNone_iff_eq_none.mpr hfind, hnd, hlbt, hitf,
    rfl, htp, htr, ⟨stype, u, hst, hsort⟩, checkConstantVal_litShapeAt h⟩

/-- **The value front door, run half.**  The premises *are*
`ValueFrontRun`'s conjuncts (task #161 P4 H1), so the run bridge is the
packing. -/
theorem valueFrontRun_of {env : Env}
    {cv : ConstantVal} {value type' value' vtype : Expr}
    (hlbv : value.looseBVarsBounded 0 = true)
    (hivf : value.hasFvar = false)
    (hannv : value' = value)
    (hvp : value'.allLevelParamsDefined cv.levelParams = true)
    (hvr : value'.constsResolve env = true)
    (hvt : inferTypeCore (.verified lim) false env 0 value' = .ok vtype)
    (hde : isDefEqCore (.verified lim) false env 0 vtype type' = .ok true) :
    ValueFrontRun lim env cv value type' value' :=
  ⟨hlbv, hivf, hannv, hvp, hvr, ⟨vtype, hvt, hde⟩⟩

/-! ## The conditional pin packs, run half -/

/-- **`checkReducePin`, run half.**  `checkReducePin_inv`'s output
re-associated: `ReducePinRun` is exactly the inversion minus the
elaborator-drift verdict (`hp1`, which no record carries). -/
theorem reducePinRun_of {env env' : Env}
    {c : Name} {value : Expr}
    (h : checkReducePin (m := CheckM) (pureOps (.verified lim)) env env' c value
      = .ok ()) :
    ReducePinRun lim env env' c value := by
  obtain ⟨hstored, helem, hpg, -, hp2⟩ := checkReducePin_inv h
  exact ⟨hstored, helem, hpg, hp2⟩

/-- **`checkDivModPin`, run half.** -/
theorem divModPinRun_of {env env' : Env}
    {c : Name} {cv0 : ConstantVal} {v : Expr} {hint0 : ReducibilityHint}
    (hstore : env'.find? c = some (.defnInfo cv0 v hint0))
    (h : checkDivModPin (m := CheckM) (pureOps (.verified lim)) pins env env' c
      = .ok ()) :
    DivModPinRun lim env env' c v := by
  obtain ⟨henv, cv', value', hint', hfind, ps, -, hguards, -, hcerts⟩ :=
    checkDivModPin_inv h
  obtain rfl : value' = v := by
    rw [hstore] at hfind
    exact (ConstantInfo.defnInfo.inj (Option.some.inj hfind)).2.1.symm
  obtain ⟨hpin, hcertsG⟩ := by
    simpa only [Bool.and_eq_true] using hguards
  exact ⟨henv, ps, hpin, hcertsG, hcerts⟩

/-- **`checkByteOp`, run half**: the guards, and one run per recurrence at the stored value. -/
theorem byteOpRun_of {env env' : Env}
    {c : Name} {cv0 : ConstantVal} {v : Expr} {hint0 : ReducibilityHint}
    (hstore : env'.find? c = some (.defnInfo cv0 v hint0))
    (h : checkByteOp (m := CheckM) (pureOps (.verified lim)) env env' c = .ok ()) :
    byteOpGuard env' c = true ∧ byteOpStoredOk env' c = true ∧ byteOpTowerOk env c = true ∧
      EqsRun lim env 3 ((byteOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2)) := by
  simp only [checkByteOp, Bind.bind, Except.bind] at h
  by_cases hg : (byteOpGuard env' c && byteOpStoredOk env' c && byteOpTowerOk env c) = true
  · have hg' := hg
    simp only [Bool.and_eq_true] at hg'
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg'
    rw [ite_eq_left hg] at h
    simp only [Pure.pure, Except.pure, hstore] at h
    cases hcert : certifyEqs ((pureOps (.verified lim)).isDefEq env) 3
        ((byteOpEquations 0 c).map fun eq =>
          (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2)) with
    | error e => rw [hcert] at h; exact nomatch h
    | ok b =>
      cases b with
      | false =>
        rw [hcert] at h
        simp [throw, throwThe, MonadExceptOf.throw] at h
      | true => exact ⟨hg1, hg2, hg3, eqsRun_of_certs _ hcert⟩
  · rw [ite_eq_right hg] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## The certificates of the old string-literal rule (task #662) -/

/-- A variant's attempt that succeeded checked its certificates. -/
theorem ofListCertsAt_run {env : Env} {c : Name} {v : Expr} {ps : NatOpPinSet}
    (ha : checkOfListCertsAt (m := CheckM) (pureOps (.verified lim)) env c v ps = .ok true) :
    checkTeleCerts (m := CheckM) (pureOps (.verified lim)) env (ofListCertStmtsAt c v)
      (ofListProofsAt ps c v) = .ok true := by
  simp only [checkOfListCertsAt, Bind.bind, Except.bind] at ha
  cases ht : checkTypePins (m := CheckM) (pureOps (.verified lim)) env (ofListTypePinsOf ps c) with
  | error e => simp only [ht] at ha; exact nomatch ha
  | ok t =>
    simp only [ht] at ha
    cases t with
    | false => simp [Pure.pure, Except.pure] at ha
    | true =>
      simp only [↓reduceIte] at ha
      split at ha
      · cases hp : (pureOps (.verified lim)).isDefEq env 0 (utf8EncodeStored env) ps.ofListPin with
        | error e => simp only [hp] at ha; exact nomatch ha
        | ok q =>
          simp only [hp] at ha
          cases q with
          | false => simp [Pure.pure, Except.pure] at ha
          | true => simpa using ha
      · exact ha

/-- The variant loop accepts only at a variant whose guards passed and whose certificates
checked. -/
theorem ofListLoop_run {env : Env} {c : Name} {v : Expr} :
    ∀ {pss : List NatOpPinSet} {tried : List String},
      checkOfListLoop (m := CheckM) (pureOps (.verified lim)) env c v pss tried = .ok () →
      ∃ ps : NatOpPinSet, ofListPinGuard env c v ps = true ∧
        checkTeleCerts (m := CheckM) (pureOps (.verified lim)) env (ofListCertStmtsAt c v)
          (ofListProofsAt ps c v) = .ok true
  | [], _, h => by simp [checkOfListLoop, throw, throwThe, MonadExceptOf.throw] at h
  | ps :: rest, tried, h => by
    unfold checkOfListLoop at h
    by_cases hg : ofListPinGuard env c v ps = true
    · rw [ite_eq_left hg] at h
      simp only [Bind.bind, Except.bind] at h
      cases ha : checkOfListCertsAt (m := CheckM) (pureOps (.verified lim)) env c v ps with
      | error e => simp only [ha] at h; exact nomatch h
      | ok b =>
        simp only [ha] at h
        cases b with
        | false => exact ofListLoop_run h
        | true => exact ⟨ps, hg, ofListCertsAt_run ha⟩
    · rw [ite_eq_right hg] at h
      exact ofListLoop_run h

/-- **The old string-literal rule's gate, run half**: at `String.ofList` or `Char.ofNat`, the
certificates' run at the stored value. -/
theorem ofListRun_of {env env' : Env} {c : Name} {cv0 : ConstantVal} {v : Expr}
    {hint0 : ReducibilityHint} (hstore : env'.find? c = some (.defnInfo cv0 v hint0))
    (h : checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env env' c = .ok ())
    (hc : ofListGateNames.contains c = true) :
    OfListRun lim env env' c v := by
  unfold checkOfListGate at h
  rw [ite_eq_left hc] at h
  by_cases hg : ofListEnvOk env env' c = true
  · simp only [hg, ↓reduceIte, Bind.bind, Except.bind, hstore] at h
    refine ⟨hg, ofListLoop_run (pss := pins) (tried := []) ?_⟩
    split at h
    · cases hb : (pureOps (.verified lim)).isDefEq env 1 (ofListBytesEq v).1 (ofListBytesEq v).2 with
      | error e => simp only [hb] at h; exact nomatch h
      | ok q =>
        simp only [hb] at h
        cases q with
        | false => simp [throw, throwThe, MonadExceptOf.throw] at h
        | true => simpa using h
    · exact h
  · simp only [hg, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    exact nomatch h

/-! ## The four value/axiom kinds, run half

Each is its branch's control-flow inversion, stopping at the run
record. -/

/-- **`thmDecl`, run half.** -/
theorem declThmRun_of {env env₂ : Env}
    {cv : ConstantVal} {value : Expr}
    (h : checkDeclKind (pureOps (.verified lim)) allow pins env (.thmDecl cv value)
      = .ok env₂) :
    DeclThmRun lim env cv value env₂ := by
  simp only [checkDeclKind, checkThmVal, pureOps_inferType, pureOps_isDefEq, pureOps_ensureSort,
    Bind.bind, Except.bind] at h
  cases hccv : checkConstantVal (pureOps (.verified lim)) env cv with
  | error e => rw [hccv] at h; exact nomatch h
  | ok _ =>
  rw [hccv] at h
  try dsimp only at h
  obtain ⟨-, -, hcv⟩ := constantValRun_of hccv
  simp only [Pure.pure, Except.pure] at h
  cases hst2 : inferTypeCore (.verified lim) false env 0 cv.type with
  | error e => rw [hst2] at h; exact nomatch h
  | ok stype2 =>
  rw [hst2] at h
  try dsimp only at h
  cases hsort2 : ensureSortCore (.verified lim) false env 0 stype2 with
  | error e => rw [hsort2] at h; exact nomatch h
  | ok u2 =>
  rw [hsort2] at h
  try dsimp only at h
  cases hpz : Level.isEquiv u2 Level.zero with
  | false => simp [hpz] at h
  | true =>
  simp only [hpz] at h
  by_cases hlbv : value.looseBVarsBounded 0 = true
  case neg => simp [hlbv] at h
  simp only [hlbv] at h
  by_cases hivf : value.hasFvar = true
  case pos => simp [hivf] at h
  simp only [hivf] at h
  have hivf' : value.hasFvar = false := by
    revert hivf; cases value.hasFvar <;> simp
  by_cases hvp : value.allLevelParamsDefined cv.levelParams = true
  case neg => simp [hvp] at h
  simp only [hvp] at h
  by_cases hvr : value.constsResolve env = true
  case neg => simp [hvr] at h
  simp only [hvr] at h
  cases hvt : inferTypeCore (.verified lim) false env 0 value with
  | error e => rw [hvt] at h; exact nomatch h
  | ok vtype =>
  rw [hvt] at h
  try dsimp only at h
  cases hde : isDefEqCore (.verified lim) false env 0 vtype cv.type with
  | error e => rw [hde] at h; exact nomatch h
  | ok b =>
  rw [hde] at h
  cases b with
  | false => exact nomatch h
  | true =>
  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
  exact ⟨checkConstantVal_opName_false hccv, cv.type, value, hcv, ⟨stype2, u2, hst2, hsort2, hpz⟩,
    valueFrontRun_of hlbv hivf' rfl hvp hvr hvt hde, h.symm⟩

/-- **`axiomDecl`, run half.**  Nothing but stored-data guards happens
past the front door here. -/
theorem declAxiomRun_of {env env₂ : Env}
    {cv : ConstantVal}
    (h : checkDeclKind (pureOps (.verified lim)) allow pins env (.axiomDecl cv) = .ok env₂) :
    DeclAxiomRun lim allow env cv env₂ := by
  simp only [checkDeclKind, Bind.bind, Except.bind] at h
  -- **`Quot.sound`**: compared with the pin before the common checks.
  by_cases hqs : cv.name = quotSoundName
  · rw [ite_eq_left hqs] at h
    exact Or.inl ⟨hqs, declQuotRunOf h⟩
  rw [ite_eq_right hqs] at h
  refine Or.inr ⟨hqs, ?_⟩
  cases hccv : checkConstantVal (pureOps (.verified lim)) env cv false false true with
  | error e => rw [hccv] at h; exact nomatch h
  | ok _ =>
  rw [hccv] at h
  try dsimp only at h
  obtain ⟨-, -, hcv⟩ := constantValRun_of hccv
  refine ⟨cv.type, checkConstantVal_opName_false hccv, hcv, ?_⟩
  by_cases hstd : stdAxiomOk env { cv with type := cv.type } = true
  · rw [ite_eq_left hstd] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl ⟨hstd, h.symm⟩
  rw [ite_eq_right hstd] at h
  by_cases htc : cv.name = trustCompilerName
  · rw [ite_eq_left htc] at h
    by_cases htco : trustCompilerOk env { cv with type := cv.type } = true
    · rw [ite_eq_left htco] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inr (Or.inl ⟨htc, htco, h.symm⟩)
    · rw [ite_eq_right htco] at h
      simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right htc] at h
  by_cases hofr : cv.name = ofReduceNatName ∨ cv.name = ofReduceBoolName
  · rw [ite_eq_left hofr] at h
    by_cases hofro : ofReduceAxOk env { cv with type := cv.type } = true
    · rw [ite_eq_left hofro] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨hofr, hofro, h.symm⟩))
    · rw [ite_eq_right hofro] at h
      simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hofr] at h
  by_cases hpc : cv.name = propextName ∨ cv.name = choiceName
  · rw [ite_eq_left hpc] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hpc] at h
  refine Or.inr (Or.inr (Or.inr ⟨htc, fun hh => hofr (Or.inl hh), fun hh => hofr (Or.inr hh),
    fun hh => hpc (Or.inl hh), fun hh => hpc (Or.inr hh), ?_⟩))
  unfold checkOtherAxiom at h
  cases allow with
  | true =>
    simp only [↓reduceIte] at h
    cases hc : computedName cv.name with
    | true => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact Or.inr ⟨rfl, rfl, h.symm⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases htol : cv.name = sorryAxName
    · rw [ite_eq_left htol] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl ⟨rfl, htol, h.symm⟩
    · rw [ite_eq_right htol] at h
      simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **`opaqueDecl`, run half**, with the compiler-trust pin's run
inversion in place of the pin bridge. -/
theorem declOpaqueRun_of {env env₂ : Env}
    {cv : ConstantVal} {value : Expr}
    (h : checkDeclKind (pureOps (.verified lim)) allow pins env (.opaqueDecl cv value)
      = .ok env₂) :
    DeclOpaqueRun lim env cv value env₂ := by
  simp only [checkDeclKind, checkOpaqueVal, pureOps_inferType, pureOps_isDefEq, Bind.bind, Except.bind] at h
  cases hccv : checkConstantVal (pureOps (.verified lim)) env cv false true with
  | error e => rw [hccv] at h; exact nomatch h
  | ok _ =>
  rw [hccv] at h
  try dsimp only at h
  obtain ⟨-, -, hcv⟩ := constantValRun_of hccv
  simp only [Pure.pure, Except.pure] at h
  by_cases hlbv : value.looseBVarsBounded 0 = true
  case neg => simp [hlbv] at h
  simp only [hlbv] at h
  by_cases hivf : value.hasFvar = true
  case pos => simp [hivf] at h
  simp only [hivf] at h
  have hivf' : value.hasFvar = false := by
    revert hivf; cases value.hasFvar <;> simp
  by_cases hvp : value.allLevelParamsDefined cv.levelParams = true
  case neg => simp [hvp] at h
  simp only [hvp] at h
  by_cases hvr : value.constsResolve env = true
  case neg => simp [hvr] at h
  simp only [hvr] at h
  cases hvt : inferTypeCore (.verified lim) false env 0 value with
  | error e => rw [hvt] at h; exact nomatch h
  | ok vtype =>
  rw [hvt] at h
  try dsimp only at h
  cases hde : isDefEqCore (.verified lim) false env 0 vtype cv.type with
  | error e => rw [hde] at h; exact nomatch h
  | ok b =>
  rw [hde] at h
  cases b with
  | false => exact nomatch h
  | true =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨checkConstantVal_opName_false hccv, cv.type, value, hcv,
    valueFrontRun_of hlbv hivf' rfl hvp hvr hvt hde, ?_, ?_⟩
  · by_cases hro : reduceOpNames.contains cv.name = true
    · rw [ite_eq_left hro] at h
      cases hrpin : checkReducePin (m := CheckM) (pureOps (.verified lim)) env
          ⟨.axiomInfo { cv with type := cv.type } :: env.consts, env.tables⟩ cv.name
          value with
      | error e => rw [hrpin] at h; exact nomatch h
      | ok u =>
        rw [hrpin] at h
        simp only [Except.ok.injEq] at h
        exact h.symm
    · rw [ite_eq_right hro] at h
      simp only [Except.ok.injEq] at h
      exact h.symm
  · intro hro
    rw [ite_eq_left hro] at h
    cases hrpin : checkReducePin (m := CheckM) (pureOps (.verified lim)) env
        ⟨.axiomInfo { cv with type := cv.type } :: env.consts, env.tables⟩ cv.name
        value with
    | error e => rw [hrpin] at h; exact nomatch h
    | ok u =>
      rw [hrpin] at h
      simp only [Except.ok.injEq] at h
      subst h
      exact reducePinRun_of hrpin

/-- **`defnDecl`, run half**, with the two structural-`Nat` pins' run
inversions (`eqsRun_of_certs`, `byteOpRun_of`, `divModPinRun_of`, `ofListRun_of`) in place of the
pin bridges.  The `key` block — the dispatch on the two pin guards — is
pure control flow and names nothing semantic. -/
theorem declDefnRun_of {env env₂ : Env}
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (h : checkDeclKind (pureOps (.verified lim)) allow pins env (.defnDecl cv value hint)
      = .ok env₂) :
    DeclDefnRun lim env cv value hint env₂ := by
  simp only [checkDeclKind, checkDefnVal, pureOps_inferType, pureOps_isDefEq, Bind.bind, Except.bind] at h
  cases hccv : checkConstantVal (pureOps (.verified lim)) env cv true with
  | error e => rw [hccv] at h; exact nomatch h
  | ok _ =>
  rw [hccv] at h
  try dsimp only at h
  obtain ⟨-, -, hcv⟩ := constantValRun_of hccv
  simp only [Pure.pure, Except.pure] at h
  by_cases hlbv : value.looseBVarsBounded 0 = true
  case neg => simp [hlbv] at h
  simp only [hlbv] at h
  by_cases hivf : value.hasFvar = true
  case pos => simp [hivf] at h
  simp only [hivf] at h
  have hivf' : value.hasFvar = false := by
    revert hivf; cases value.hasFvar <;> simp
  by_cases hvp : value.allLevelParamsDefined cv.levelParams = true
  case neg => simp [hvp] at h
  simp only [hvp] at h
  by_cases hvr : value.constsResolve env = true
  case neg => simp [hvr] at h
  simp only [hvr] at h
  cases hvt : inferTypeCore (.verified lim) false env 0 value with
  | error e => rw [hvt] at h; exact nomatch h
  | ok vtype =>
  rw [hvt] at h
  try dsimp only at h
  cases hde : isDefEqCore (.verified lim) false env 0 vtype cv.type with
  | error e => rw [hde] at h; exact nomatch h
  | ok b =>
  rw [hde] at h
  cases b with
  | false => exact nomatch h
  | true =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  -- the environment the two pin blocks run against, and its own lookup
  have hfind2 : (⟨ConstantInfo.defnInfo { cv with type := cv.type } value
        hint :: env.consts, env.tables⟩ : Env).find? cv.name
      = some (.defnInfo { cv with type := cv.type } value hint) := by
    rw [Env.find?_cons]; exact ite_eq_left rfl
  -- **the dispatch, once**: the stored environment and the two packs
  have key : env₂ = ⟨ConstantInfo.defnInfo { cv with type := cv.type }
        value hint :: env.consts, env.tables⟩ ∧
      (natOpNames.contains cv.name = true →
        natOpGuard ⟨ConstantInfo.defnInfo { cv with type := cv.type }
            value hint :: env.consts, env.tables⟩ cv.name = true ∧
        natOpStoredOk
          ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint ::
            env.consts, env.tables⟩ cv.name = true ∧
        certifyEqs ((pureOps (.verified lim)).isDefEq env) 2
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name value eq.1,
             Expr.substConst0 cv.name value eq.2)) = .ok true) ∧
      (byteOpNames.contains cv.name = true →
        checkByteOp (m := CheckM) (pureOps (.verified lim)) env
          ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint ::
            env.consts, env.tables⟩ cv.name = .ok ()) ∧
      (natDivModNames.contains cv.name = true →
        checkDivModPin (m := CheckM) (pureOps (.verified lim)) pins env
          ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint ::
            env.consts, env.tables⟩ cv.name = .ok ()) ∧
      checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env
        ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint ::
          env.consts, env.tables⟩ cv.name = .ok () := by
    by_cases hno : natOpNames.contains cv.name = true
    · rw [ite_eq_left hno] at h
      by_cases hg : (natOpGuard ⟨ConstantInfo.defnInfo
            { cv with type := cv.type } value hint :: env.consts, env.tables⟩ cv.name
          && natOpStoredOk
            ⟨ConstantInfo.defnInfo { cv with type := cv.type } value
              hint :: env.consts, env.tables⟩ cv.name) = true
      · rw [ite_eq_left hg] at h
        rw [hfind2] at h
        dsimp only at h
        cases hcert : certifyEqs ((pureOps (.verified lim)).isDefEq env) 2
            ((natOpEquations 0 cv.name).map fun eq =>
              (Expr.substConst0 cv.name value eq.1,
               Expr.substConst0 cv.name value eq.2)) with
        | error e => rw [hcert] at h; exact nomatch h
        | ok v =>
        rw [hcert] at h
        cases v with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, throw, throwThe,
            MonadExceptOf.throw] at h
          exact nomatch h
        | true =>
        simp only [↓reduceIte] at h
        obtain ⟨hg1, hg2⟩ := Bool.and_eq_true _ _ |>.mp hg
        have hbo : byteOpNames.contains cv.name = false := by
          cases hb : byteOpNames.contains cv.name
          · rfl
          · rw [(natOp_false_of_byteOp hb).1] at hno; exact nomatch hno
        rw [ite_eq_right (by rw [hbo]; decide)] at h
        by_cases hdn : natDivModNames.contains cv.name = true
        · rw [ite_eq_left hdn] at h
          cases hpin : checkDivModPin (m := CheckM) (pureOps (.verified lim)) pins env
              ⟨ConstantInfo.defnInfo { cv with type := cv.type } value
                hint :: env.consts, env.tables⟩ cv.name with
          | error e => rw [hpin] at h; exact nomatch h
          | ok u =>
            rw [hpin] at h
            cases hol : checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env
                ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint :: env.consts, env.tables⟩ cv.name with
            | error e => rw [hol] at h; exact nomatch h
            | ok w =>
              rw [hol] at h
              simp only [Except.ok.injEq] at h
              subst h
              cases w
              exact ⟨rfl, fun _ => ⟨hg1, hg2, rfl⟩,
                fun hc => (by rw [hbo] at hc; exact nomatch hc), fun _ => rfl, rfl⟩
        · rw [ite_eq_right hdn] at h
          cases hol : checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env
              ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint :: env.consts, env.tables⟩ cv.name with
          | error e => rw [hol] at h; exact nomatch h
          | ok w =>
            rw [hol] at h
            simp only [Except.ok.injEq] at h
            subst h
            cases w
            exact ⟨rfl, fun _ => ⟨hg1, hg2, rfl⟩,
              fun hc => (by rw [hbo] at hc; exact nomatch hc), fun hc => absurd hc hdn, rfl⟩
      · rw [ite_eq_right hg] at h
        simp only [throw, throwThe, MonadExceptOf.throw] at h
        exact nomatch h
    · rw [ite_eq_right hno] at h
      by_cases hbo : byteOpNames.contains cv.name = true
      · have hdn := (natOp_false_of_byteOp hbo).2
        rw [ite_eq_left hbo] at h
        cases hb : checkByteOp (m := CheckM) (pureOps (.verified lim)) env
            ⟨ConstantInfo.defnInfo { cv with type := cv.type } value
              hint :: env.consts, env.tables⟩ cv.name with
        | error e => rw [hb] at h; exact nomatch h
        | ok u =>
          rw [hb] at h
          rw [ite_eq_right (by rw [hdn]; decide)] at h
          cases hol : checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env
              ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint :: env.consts, env.tables⟩ cv.name with
          | error e => rw [hol] at h; exact nomatch h
          | ok w =>
            rw [hol] at h
            simp only [Except.ok.injEq] at h
            subst h
            cases w
            exact ⟨rfl, fun hc => absurd hc hno, fun _ => by cases u; first | rfl | exact hb,
              fun hc => (by rw [hdn] at hc; exact nomatch hc), rfl⟩
      rw [ite_eq_right hbo] at h
      by_cases hdn : natDivModNames.contains cv.name = true
      · rw [ite_eq_left hdn] at h
        cases hpin : checkDivModPin (m := CheckM) (pureOps (.verified lim)) pins env
            ⟨ConstantInfo.defnInfo { cv with type := cv.type } value
              hint :: env.consts, env.tables⟩ cv.name with
        | error e => rw [hpin] at h; exact nomatch h
        | ok u =>
          rw [hpin] at h
          cases hol : checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env
              ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint :: env.consts, env.tables⟩ cv.name with
          | error e => rw [hol] at h; exact nomatch h
          | ok w =>
            rw [hol] at h
            simp only [Except.ok.injEq] at h
            subst h
            cases w
            exact ⟨rfl, fun hc => absurd hc hno, fun hc => absurd hc hbo, fun _ => rfl, rfl⟩
      · rw [ite_eq_right hdn] at h
        cases hol : checkOfListGate (m := CheckM) (pureOps (.verified lim)) pins env
            ⟨ConstantInfo.defnInfo { cv with type := cv.type } value hint :: env.consts, env.tables⟩ cv.name with
        | error e => rw [hol] at h; exact nomatch h
        | ok w =>
          rw [hol] at h
          simp only [Except.ok.injEq] at h
          subst h
          cases w
          exact ⟨rfl, fun hc => absurd hc hno, fun hc => absurd hc hbo, fun hc => absurd hc hdn,
            rfl⟩
  obtain ⟨rfl, hnatK, hbyK, hdmK, hofK⟩ := key
  exact ⟨cv.type, value, hcv,
    valueFrontRun_of hlbv hivf' rfl hvp hvr hvt hde,
    rfl,
    fun hc => ⟨(hnatK hc).1, (hnatK hc).2.1,
      eqsRun_of_certs _ (hnatK hc).2.2⟩,
    fun hc => byteOpRun_of (by rw [Env.find?_cons]; exact ite_eq_left rfl) (hbyK hc),
    fun hc => divModPinRun_of
      (by rw [Env.find?_cons]; exact ite_eq_left rfl) (hdmK hc),
    fun hc => (ofListRun_of (by rw [Env.find?_cons]; exact ite_eq_left rfl) hofK
        (by rw [hc]; decide)).stringOfList hc,
    fun hc => (ofListRun_of (by rw [Env.find?_cons]; exact ite_eq_left rfl) hofK
        (by rw [hc]; decide)).charOfNat hc⟩

/-! ## The UTF-8 certificates (task #657) -/

/-- The variant loop accepts only at a variant whose guards passed and whose attempt checked. -/
theorem strCertLoop_run {env : Env} :
    ∀ {pss : List NatOpPinSet} {tried : List String},
      checkStrCertLoop (m := CheckM) (pureOps (.verified lim)) env pss tried = .ok () →
      ∃ ps : NatOpPinSet,
        (strCertStmts.zip ps.stringProofs).all
            (fun p => strCertGuard env p.1.2.1 p.1.2.2 p.2) = true ∧
        checkStrCerts (m := CheckM) (pureOps (.verified lim)) env strCertStmts ps.stringProofs = .ok true
  | [], _, h => by simp [checkStrCertLoop, throw, throwThe, MonadExceptOf.throw] at h
  | ps :: rest, tried, h => by
    unfold checkStrCertLoop at h
    by_cases hg : strPinGuard env ps = true
    · rw [ite_eq_left hg] at h
      simp only [Bind.bind, Except.bind] at h
      cases ha : checkStrCertsAt (m := CheckM) (pureOps (.verified lim)) env ps with
      | error e => simp only [ha] at h; exact nomatch h
      | ok b =>
        simp only [ha] at h
        cases b with
        | false => exact strCertLoop_run h
        | true =>
          refine ⟨ps, by simp only [strPinGuard, Bool.and_eq_true] at hg; exact hg.1.1.1.1.1, ?_⟩
          simp only [checkStrCertsAt, Bind.bind, Except.bind] at ha
          cases ht : checkTypePins (m := CheckM) (pureOps (.verified lim)) env ps.stringTypePins with
          | error e => simp only [ht] at ha; exact nomatch ha
          | ok t =>
            simp only [ht] at ha
            cases t with
            | false => simp [Pure.pure, Except.pure] at ha
            | true =>
              simp only [↓reduceIte] at ha
              cases hp : (pureOps (.verified lim)).isDefEq env 0 (utf8EncodeStored env) ps.stringPin with
              | error e => simp only [hp] at ha; exact nomatch ha
              | ok q =>
                simp only [hp] at ha
                cases q with
                | false => simp [Pure.pure, Except.pure] at ha
                | true => simpa using ha
    · rw [ite_eq_right hg] at h
      exact strCertLoop_run h

/-- The UTF-8 certificates' gate, as its run. -/
theorem strCertRun_of {pins : List NatOpPinSet} {env : Env}
    (h : checkStrCertPin (m := CheckM) (pureOps (.verified lim)) pins env = .ok ()) :
    StrCertRun lim env := by
  unfold checkStrCertPin at h
  by_cases hg : strCertEnvGuard env = true
  · simp only [hg, ↓reduceIte] at h
    exact ⟨hg, strCertLoop_run h⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
      MonadExceptOf.throw, Bind.bind, Except.bind] at h
    exact nomatch h

/-! ## The assembly -/

/-- **The run dispatch** (task #161 S11a).

Five of the six per-kind obligations are **discharged here**, because
their bridges need no carrier at all.  What is left is the `Ind`
premise — `DeclRun`'s own parameter slot.

This theorem's proof term reaches no constructor of
`Red`/`Infer`/`DefEq`: every route into the derivation tier goes
through `Ind`. -/
theorem checkDeclRun_of
    {Ind : List ConstantInfo → Nat → Env → Prop} {env env₂ : Env}
    (hind : ∀ {block : List ConstantInfo} {nP : Nat},
      checkDeclKind (pureOps (.verified lim)) allow pins env (.indDecl block nP) = .ok env₂ →
      Ind block nP env₂)
    {d : Declaration}
    (h : checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env d = .ok env₂) :
    DeclRun lim Ind allow env d env₂ := by
  obtain ⟨h, hnames, hstr⟩ := checkDecl_inv h
  refine ⟨hnames, ?_, fun hs => ⟨strCertRun_of (hstr hs).1, (hstr hs).2⟩⟩
  cases d with
  | defnDecl cv value hint => exact declDefnRun_of h
  | thmDecl cv value => exact declThmRun_of h
  | opaqueDecl cv value => exact declOpaqueRun_of h
  | axiomDecl cv => exact declAxiomRun_of h
  | quotDecl k cv => exact declQuotRunOf h
  | indDecl block nP => exact hind h

end ConLeche.Semantics
