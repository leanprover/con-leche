module

public import ConLeche.Verify.EnvBound
import ConLeche.Kernel.DeclCheck

public section

/-!
# The indexed checker mirrors agree with the generic checker (task #63)

Under `mkFEnv` every `F`-mirror (`ConLeche/Kernel/DeclCheck.lean`,
`FEnv.lean`) *is* its generic counterpart: the mirrors differ only
in pure lookup subterms (`FEnv.find?` for `Env.find?`,
`Expr.constsResolveF` for `Expr.constsResolve`, and the compound
guards built from them), each of which `mkFEnv_find?` rewrites away.
Environment-*extending* mirrors return the pushed
index and are related run-wise by the cached tier's bridge
(`ConLeche/Verify/Cached/BridgeCS4.lean`) — here only the value-level
pieces are proven equal.
-/

namespace ConLeche

/-- `FEnv.find?` under `mkFEnv`, as a function equation. -/
theorem mkFEnv_find?_fun (env : Env) :
    FEnv.find? (mkFEnv env) = env.find? :=
  funext (mkFEnv_find? env)

theorem mkFEnv_env (env : Env) : (mkFEnv env).env = env := rfl

variable {mode : CheckMode}
variable {pins : List NatOpPinSet}

theorem constsResolveF_eq (env : Env) :
    ∀ (e : Expr), e.constsResolveF (mkFEnv env) = e.constsResolve env
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => by
    simp only [Expr.constsResolveF, Expr.constsResolve, mkFEnv_find?]
  | .lit (.strVal _) => by
    simp only [Expr.constsResolveF, Expr.constsResolve, mkFEnv_find?, strLitStoredBy,
      strLitStored, byteLitStoredBy, byteLitStored, natLitStoredBy, natLitStored]
  | .lit (.byteArrayVal _) => by
    simp only [Expr.constsResolveF, Expr.constsResolve, mkFEnv_find?, byteLitStoredBy,
      byteLitStored, natLitStoredBy, natLitStored]
  | .const n _ => by
    simp only [Expr.constsResolveF, Expr.constsResolve, mkFEnv_find?]
  | .fvar _ ty => by
    simp only [Expr.constsResolveF, Expr.constsResolve,
      constsResolveF_eq env ty]
  | .app f a => by
    simp only [Expr.constsResolveF, Expr.constsResolve,
      constsResolveF_eq env f, constsResolveF_eq env a]
  | .lam ty body => by
    simp only [Expr.constsResolveF, Expr.constsResolve,
      constsResolveF_eq env ty, constsResolveF_eq env body]
  | .forallE ty body => by
    simp only [Expr.constsResolveF, Expr.constsResolve,
      constsResolveF_eq env ty, constsResolveF_eq env body]
  | .letE ty val body => by
    simp only [Expr.constsResolveF, Expr.constsResolve,
      constsResolveF_eq env ty, constsResolveF_eq env val,
      constsResolveF_eq env body]
  | .proj s _ e => by
    simp only [Expr.constsResolveF, Expr.constsResolve, mkFEnv_find?,
      constsResolveF_eq env e]

theorem natOpCodF_eq (env : Env) (c : Name) (e : Expr) :
    natOpCodF (mkFEnv env) c e = natOpCod env c e := by
  simp only [natOpCodF, natOpCod, mkFEnv_find?] <;> rfl

theorem natOpTyPinnedF_eq (env : Env) (c : Name) (ty : Expr) :
    natOpTyPinnedF (mkFEnv env) c ty = natOpTyPinned env c ty := by
  simp only [natOpTyPinnedF, natOpTyPinned, natOpCodF_eq] <;> rfl

theorem natOpStoredOkF_eq (env : Env) (n : Name) :
    natOpStoredOkF (mkFEnv env) n = natOpStoredOk env n := by
  simp only [natOpStoredOkF, natOpStoredOk, mkFEnv_find?,
    natOpTyPinnedF_eq] <;> rfl

theorem byteOpStoredOkF_eq (env : Env) (n : Name) :
    byteOpStoredOkF (mkFEnv env) n = byteOpStoredOk env n := by
  simp only [byteOpStoredOkF, byteOpStoredOk, mkFEnv_find?] <;> rfl

theorem byteOpGuardF_eq (env : Env) (c : Name) :
    byteOpGuardF (mkFEnv env) c = byteOpGuard env c := by
  simp only [byteOpGuardF, byteOpGuard, byteArraySupportedF, byteArraySupported,
    natLitSupportedF, natLitSupported, mkFEnv_find?]

theorem byteOpTowerOkF_eq (env : Env) (c : Name) :
    byteOpTowerOkF (mkFEnv env) c = byteOpTowerOk env c := by
  simp only [byteOpTowerOkF, byteOpTowerOk, byteTowerOk, byteFieldOkF, byteFieldOk,
    structTypeValuedF, structTypeValued, mkFEnv_find?, mkFEnv_findProj?] <;> rfl

theorem stdAxiomOkF_eq (env : Env) (cv : ConstantVal) :
    stdAxiomOkF (mkFEnv env) cv = stdAxiomOk env cv := by
  simp only [stdAxiomOkF, stdAxiomOk, mkFEnv_find?] <;> rfl

theorem trustCompilerOkF_eq (env : Env) (cv : ConstantVal) :
    trustCompilerOkF (mkFEnv env) cv = trustCompilerOk env cv := by
  simp only [trustCompilerOkF, trustCompilerOk, mkFEnv_find?] <;> rfl

theorem reduceStoredOkF_eq (env : Env) (c : Name) :
    reduceStoredOkF (mkFEnv env) c = reduceStoredOk env c := by
  simp only [reduceStoredOkF, reduceStoredOk, mkFEnv_find?] <;> rfl

theorem reduceElemOkF_eq (env : Env) (c : Name) :
    reduceElemOkF (mkFEnv env) c = reduceElemOk env c := by
  simp only [reduceElemOkF, reduceElemOk, mkFEnv_find?] <;> rfl

theorem ofReduceAxOkF_eq (env : Env) (cv : ConstantVal) :
    ofReduceAxOkF (mkFEnv env) cv = ofReduceAxOk env cv := by
  simp only [ofReduceAxOkF, ofReduceAxOk, mkFEnv_find?,
    reduceElemOkF_eq, reduceStoredOkF_eq] <;> rfl

theorem reducePinGuardF_eq (env : Env) (c : Name) :
    reducePinGuardF (mkFEnv env) c = reducePinGuard env c := by
  simp only [reducePinGuardF, reducePinGuard, constsResolveF_eq] <;> rfl

theorem divModEnvGuardF_eq (env : Env) (c : Name) :
    divModEnvGuardF (mkFEnv env) c = divModEnvGuard env c := by
  simp only [divModEnvGuardF, divModEnvGuard, mkFEnv_find?,
    natOpGuardF_eq, natOpStoredOkF_eq] <;> rfl

theorem divModCertGuardF_eq (env : Env) (c : Name) (annVal : Expr)
    (hyps : List Expr) (eqE proof : Expr) :
    divModCertGuardF (mkFEnv env) c annVal hyps eqE proof
      = divModCertGuard env c annVal hyps eqE proof := by
  simp only [divModCertGuardF, divModCertGuard, constsResolveF_eq] <;> rfl

theorem typePinStoredF_eq (env : Env) (n : Name) :
    typePinStoredF (mkFEnv env) n = typePinStored env n := by
  simp only [typePinStoredF, typePinStored, mkFEnv_find?]
  cases env.find? n <;> rfl

theorem divModPinGuardF_eq (ps : NatOpPinSet) (env : Env) (c : Name) :
    divModPinGuardF ps (mkFEnv env) c = divModPinGuard ps env c := by
  simp only [divModPinGuardF, divModPinGuard, constsResolveF_eq, mkFEnv_find?,
    typePinStoredF_eq] <;> rfl

theorem divModCertsGuardF_eq (ps : NatOpPinSet) (env : Env) (c : Name)
    (annVal : Expr) :
    divModCertsGuardF ps (mkFEnv env) c annVal
      = divModCertsGuard ps env c annVal := by
  simp only [divModCertsGuardF, divModCertsGuard, divModCertGuardF_eq] <;> rfl

theorem strCertGuardF_eq (env : Env) (hyps : List Expr) (concl proof : Expr) :
    strCertGuardF (mkFEnv env) hyps concl proof = strCertGuard env hyps concl proof := by
  simp only [strCertGuardF, strCertGuard, constsResolveF_eq]

theorem strCertEnvGuardF_eq (env : Env) :
    strCertEnvGuardF (mkFEnv env) = strCertEnvGuard env := by
  simp only [strCertEnvGuardF, strCertEnvGuard, byteLitSupportedF, byteLitSupported,
    natLitSupportedF, natLitSupported, mkFEnv_find?] <;> rfl

theorem utf8EncodeStoredF_eq (env : Env) : utf8EncodeStoredF (mkFEnv env) = utf8EncodeStored env := by
  simp only [utf8EncodeStoredF, utf8EncodeStored, mkFEnv_find?] <;> rfl

theorem strPinGuardF_eq (env : Env) (ps : NatOpPinSet) :
    strPinGuardF (mkFEnv env) ps = strPinGuard env ps := by
  simp only [strPinGuardF, strPinGuard, strCertGuardF_eq, constsResolveF_eq, mkFEnv_find?,
    typePinStoredF_eq]

theorem teleCertGuardF_eq (env : Env) (tys : List Expr) (concl proof : Expr) :
    teleCertGuardF (mkFEnv env) tys concl proof = teleCertGuard env tys concl proof := by
  simp only [teleCertGuardF, teleCertGuard, constsResolveF_eq]

theorem ofListPinGuardF_eq (env : Env) (c : Name) (v : Expr) (ps : NatOpPinSet) :
    ofListPinGuardF (mkFEnv env) c v ps = ofListPinGuard env c v ps := by
  simp only [ofListPinGuardF, ofListPinGuard, teleCertGuardF_eq, constsResolveF_eq,
    mkFEnv_find?, typePinStoredF_eq]

theorem charTowerOkF_eq (env : Env) : charTowerOkF (mkFEnv env) = charTowerOk env := by
  simp only [charTowerOkF, charTowerOk, byteFieldOkF, byteFieldOk,
    structTypeValuedF, structTypeValued, mkFEnv_find?, mkFEnv_findProj?] <;> rfl

theorem ofListEnvOkF_eq (env env2 : Env) (c : Name) :
    ofListEnvOkF (mkFEnv env) (mkFEnv env2) c = ofListEnvOk env env2 c := by
  simp only [ofListEnvOkF, ofListEnvOk, charOfNatEnvGuardF, charOfNatEnvGuard, charTowerOkF_eq,
    strTableOkF_eq, strCertEnvGuardF_eq, natLitSupportedF_eq, mkFEnv_find?]

/-! ## Monadic mirrors (non-extending: plain program equalities) -/

section Monadic

variable {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]

theorem checkConstantValF_eq (ops : CheckerOps m) (env : Env)
    (cv : ConstantVal) {a b c : Bool} :
    checkConstantValF ops (mkFEnv env) cv a b c = checkConstantVal ops env cv a b c := by
  simp only [checkConstantValF, checkConstantVal, mkFEnv_find?,
    constsResolveF_eq, mkFEnv_strLit] <;> rfl

omit [MonadExceptOf CheckError m] in
theorem checkDivModCertsF_eq (ops : CheckerOps m) (env : Env) (c : Name)
    (annVal : Expr) :
    ∀ (stmts : List (List Expr × Expr)) (proofs : List Expr),
      checkDivModCertsF ops (mkFEnv env) c annVal stmts proofs
        = checkDivModCerts ops env c annVal stmts proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | (_, _) :: _, [] => rfl
  | (hyps, eqE) :: srest, proof :: prest => by
    simp only [checkDivModCertsF, checkDivModCerts, divModCertGuardF_eq,
      mkFEnv_env, checkDivModCertsF_eq ops env c annVal srest prest]

omit [MonadExceptOf CheckError m] in
theorem checkTypePinsF_eq (ops : CheckerOps m) (env : Env) :
    ∀ (tps : List (Name × Expr)),
      checkTypePinsF ops (mkFEnv env) tps = checkTypePins ops env tps
  | [] => rfl
  | p :: rest => by
    simp only [checkTypePinsF, checkTypePins, mkFEnv_env, typePinStoredF_eq,
      checkTypePinsF_eq ops env rest]

omit [MonadExceptOf CheckError m] in
theorem checkDivModPinAtF_eq (ops : CheckerOps m) (env : Env) (c : Name)
    (value' : Expr) (ps : NatOpPinSet) :
    checkDivModPinAtF ops (mkFEnv env) c value' ps
      = checkDivModPinAt ops env c value' ps := by
  simp only [checkDivModPinAtF, checkDivModPinAt, mkFEnv_env,
    checkDivModCertsF_eq, checkTypePinsF_eq]

theorem checkDivModPinLoopF_eq (ops : CheckerOps m) (env : Env) (c : Name)
    (value' : Expr) :
    ∀ (pss : List NatOpPinSet) (tried : List String),
      checkDivModPinLoopF ops (mkFEnv env) c value' pss tried
        = checkDivModPinLoop ops env c value' pss tried
  | [], _ => rfl
  | ps :: rest, tried => by
    simp only [checkDivModPinLoopF, checkDivModPinLoop, divModPinGuardF_eq,
      divModCertsGuardF_eq, checkDivModPinAtF_eq,
      checkDivModPinLoopF_eq ops env c value' rest]

theorem checkDivModPinF_eq (ops : CheckerOps m) (env env2 : Env)
    (c : Name) :
    checkDivModPinF ops pins (mkFEnv env) (mkFEnv env2) c
      = checkDivModPin ops pins env env2 c := by
  simp only [checkDivModPinF, checkDivModPin, mkFEnv_find?,
    divModEnvGuardF_eq, checkDivModPinLoopF_eq] <;> rfl

theorem checkByteOpF_eq (ops : CheckerOps m) (env env2 : Env) (c : Name) :
    checkByteOpF ops (mkFEnv env) (mkFEnv env2) c = checkByteOp ops env env2 c := by
  simp only [checkByteOpF, checkByteOp, mkFEnv_find?, mkFEnv_env, byteOpGuardF_eq,
    byteOpStoredOkF_eq, byteOpTowerOkF_eq] <;> rfl

theorem checkReducePinF_eq (ops : CheckerOps m) (env env2 : Env)
    (c : Name) (value : Expr) :
    checkReducePinF ops (mkFEnv env) (mkFEnv env2) c value
      = checkReducePin ops env env2 c value := by
  simp only [checkReducePinF, checkReducePin, mkFEnv_env,
    reduceStoredOkF_eq, reduceElemOkF_eq, reducePinGuardF_eq] <;> rfl

omit [MonadExceptOf CheckError m] in
theorem checkStrCertsF_eq (ops : CheckerOps m) (env : Env) :
    ∀ (stmts : List (Nat × List Expr × Expr)) (proofs : List Expr),
      checkStrCertsF ops (mkFEnv env) stmts proofs = checkStrCerts ops env stmts proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (vars, hyps, concl) :: srest, proof :: prest => by
    simp only [checkStrCertsF, checkStrCerts, strCertGuardF_eq, mkFEnv_env,
      checkStrCertsF_eq ops env srest prest]

omit [MonadExceptOf CheckError m] in
theorem checkStrCertsAtF_eq (ops : CheckerOps m) (env : Env) (ps : NatOpPinSet) :
    checkStrCertsAtF ops (mkFEnv env) ps = checkStrCertsAt ops env ps := by
  simp only [checkStrCertsAtF, checkStrCertsAt, mkFEnv_env, checkStrCertsF_eq, checkTypePinsF_eq,
    utf8EncodeStoredF_eq]

theorem checkStrCertLoopF_eq (ops : CheckerOps m) (env : Env) :
    ∀ (pss : List NatOpPinSet) (tried : List String),
      checkStrCertLoopF ops (mkFEnv env) pss tried = checkStrCertLoop ops env pss tried
  | [], _ => rfl
  | ps :: rest, tried => by
    simp only [checkStrCertLoopF, checkStrCertLoop, strPinGuardF_eq, checkStrCertsAtF_eq,
      checkStrCertLoopF_eq ops env rest]

theorem checkStrCertPinF_eq (ops : CheckerOps m) (env : Env) :
    checkStrCertPinF ops pins (mkFEnv env) = checkStrCertPin ops pins env := by
  simp only [checkStrCertPinF, checkStrCertPin, strCertEnvGuardF_eq, checkStrCertLoopF_eq]

omit [MonadExceptOf CheckError m] in
theorem checkTeleCertsF_eq (ops : CheckerOps m) (env : Env) :
    ∀ (stmts : List (List Expr × Expr)) (proofs : List Expr),
      checkTeleCertsF ops (mkFEnv env) stmts proofs = checkTeleCerts ops env stmts proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (tys, concl) :: srest, proof :: prest => by
    simp only [checkTeleCertsF, checkTeleCerts, teleCertGuardF_eq, mkFEnv_env,
      checkTeleCertsF_eq ops env srest prest]

omit [MonadExceptOf CheckError m] in
theorem checkOfListCertsAtF_eq (ops : CheckerOps m) (env : Env) (c : Name) (v : Expr)
    (ps : NatOpPinSet) :
    checkOfListCertsAtF ops (mkFEnv env) c v ps = checkOfListCertsAt ops env c v ps := by
  simp only [checkOfListCertsAtF, checkOfListCertsAt, mkFEnv_env, checkTeleCertsF_eq,
    checkTypePinsF_eq, utf8EncodeStoredF_eq]

theorem checkOfListLoopF_eq (ops : CheckerOps m) (env : Env) (c : Name) (v : Expr) :
    ∀ (pss : List NatOpPinSet) (tried : List String),
      checkOfListLoopF ops (mkFEnv env) c v pss tried = checkOfListLoop ops env c v pss tried
  | [], _ => rfl
  | ps :: rest, tried => by
    simp only [checkOfListLoopF, checkOfListLoop, ofListPinGuardF_eq, checkOfListCertsAtF_eq,
      checkOfListLoopF_eq ops env c v rest]

theorem checkOfListGateF_eq (ops : CheckerOps m) (env env2 : Env) (c : Name) :
    checkOfListGateF ops pins (mkFEnv env) (mkFEnv env2) c = checkOfListGate ops pins env env2 c := by
  simp only [checkOfListGateF, checkOfListGate, ofListEnvOkF_eq, mkFEnv_find?, mkFEnv_env,
    checkOfListLoopF_eq] <;> rfl

end Monadic

/-! ## Environment-extending mirrors: the push equation

Each extending mirror is its generic counterpart followed by `mkFEnv`
— the pushed index of the cons-extended environment *is* `mkFEnv` of
it.  The monadic `_push` equations that consume it are stated at the
executing monad, in `ConLeche/Verify/Cached/BridgeCSDecl.lean`. -/

theorem push_mkFEnv (env : Env) (ci : ConstantInfo) :
    (mkFEnv env).push ci = mkFEnv ⟨ci :: env.consts, env.tables⟩ :=
  FEnv.ext_parts rfl rfl rfl rfl rfl

end ConLeche
