module

public import ConLeche.Verify.Cached.GuardsC
import ConLeche.Verify.Cached.IndWalksC

public section

/-!
# The cached driver's tables and first twins are the plain ones (tasks #497, #498)

The projection tables the driver builds (`blockTablesC`, over the
memoised `instantiateLiftC`) are the plain `blockTables` by
`blockTablesC_eq`, through `instantiateLiftC_spec` (`OpsC.lean`).
-/

namespace ConLeche.Cached

open ConLeche

/-- **The cached error of an unresolved constant is the specification's.** -/
theorem unresolvedConstsErrorLC_eq : unresolvedConstsErrorLC = unresolvedConstsErrorL := by
  funext strOk where_ e
  simp only [unresolvedConstsErrorLC, unresolvedConstsErrorL, unresolvedConstsError,
    Expr.mentionsAnyConstC_spec]

/-- **The cached constant check is the index mirror at the cached operations**
(task #497): the same steps, the guards' cached walks equal to the plain ones. -/
theorem checkConstantValC_eq (cfg : CoreConfig) (fe : FEnv) (cv : ConstantVal) (a r s : Bool) :
    checkConstantValC cfg.mode fe cv a r s = checkConstantValF (sharedOpsC cfg.mode fe) fe cv a r s := by
  simp only [checkConstantValC, checkConstantValF, Expr.allLevelParamsDefinedC_spec,
    constsResolveFC_spec, unresolvedConstsErrorLC_eq]
  rfl

theorem structProjBodiesGoC_eq (T : Name) : ∀ (vs : List Expr) (k i : Nat) (r : Expr),
    structProjBodiesGoC T vs k i r = structProjBodiesGo T vs k i r
  | _, 0, _, _ => rfl
  | _, _ + 1, _, .bvar _ => rfl
  | _, _ + 1, _, .fvar .. => rfl
  | _, _ + 1, _, .sort _ => rfl
  | _, _ + 1, _, .const .. => rfl
  | _, _ + 1, _, .app .. => rfl
  | _, _ + 1, _, .lam .. => rfl
  | _, _ + 1, _, .letE .. => rfl
  | _, _ + 1, _, .lit _ => rfl
  | _, _ + 1, _, .proj .. => rfl
  | vs, k + 1, i, .forallE fdom body => by
    simp only [structProjBodiesGoC, structProjBodiesGo, Expr.instantiateLiftC_spec]
    rw [structProjBodiesGoC_eq T _ k (i + 1)]

/-- **The cached projection bodies are the plain ones** (task #497). -/
theorem structProjBodiesC_eq (T : Name) (nP nF : Nat) (cty : Expr) :
    structProjBodiesC T nP nF cty = structProjBodies T nP nF cty := by
  unfold structProjBodiesC structProjBodies
  cases cty.stripPis nP with
  | none => rfl
  | some r => simp only [structProjBodiesGoC_eq]

/-- **The cached tables are the plain ones** (task #497). -/
theorem blockTablesC_eq (p : BlockShape) :
    ∀ ms : List MemberShape, blockTablesC p ms = blockTables p ms
  | [] => rfl
  | ms :: rest => by
    simp only [blockTablesC, blockTables, structProjBodiesC_eq, blockTablesC_eq p rest]
    cases ms.structCtor? <;> rfl

theorem declTablesC_eq (pd : Declaration) : declTablesC pd = declTables pd := by
  cases pd with
  | indDecl block nP =>
    simp only [declTablesC, declTables, blockTablesC_eq]
    cases readBlock nP block <;> rfl
  | _ => rfl

/-! ## The twins of the inductive check (task #498) -/

/-- **The cached telescope loop is the specification's at the shared
operations.** -/
theorem whnfTelescopeC_eq (cfg : CoreConfig) (fe : FEnv) :
    ∀ (i n : Nat) (e : Expr),
      whnfTelescopeC cfg.mode fe i n e = whnfTelescope (sharedOpsC cfg.mode fe) fe.env i n e
  | i, 0, e => rfl
  | i, n + 1, e => by
    simp only [whnfTelescopeC, whnfTelescope, Expr.instantiate1C_spec, whnfTelescopeC_eq cfg fe]
    rfl

/-- **The cached reduced former is `reducedFormer` at the shared
operations.** -/
theorem reducedFormerC_eq (cfg : CoreConfig) (fe : FEnv) (cv : ConstantVal) (n : Nat) :
    reducedFormerC cfg.mode fe cv n = reducedFormer (sharedOpsC cfg.mode fe) fe.env cv n := by
  simp only [reducedFormerC, reducedFormer, whnfTelescopeC_eq, Expr.closeTelescopeC_eq]

/-- **The cached family telescope is `familyTelescope` at the shared
operations.** -/
theorem familyTelescopeC_eq (cfg : CoreConfig) (fe : FEnv) (cv : ConstantVal) (caps : IndCaps) :
    familyTelescopeC cfg.mode fe cv caps = familyTelescope (sharedOpsC cfg.mode fe) fe.env cv caps := by
  simp only [familyTelescopeC, familyTelescope, reducedFormerC_eq]

/-- **The cached `is_rec` is `blockIsRec`.** -/
theorem blockIsRecC_eq (p : BlockShape) : blockIsRecC p = blockIsRec p := by
  simp only [blockIsRecC, blockIsRec, Expr.piDomsMentionAnyC_spec]

theorem Expr.dropVarsC_eq : ∀ n : Nat, Expr.dropVarsC n = Expr.dropVars n
  | 0 => rfl
  | n + 1 => funext fun e => by
    simp only [Expr.dropVarsC, Expr.dropVars, Expr.instantiate1C_spec, Expr.dropVarsC_eq n]

theorem recFireC_eq (p : BlockShape) (rc : RecShape) : recFireC p rc = recFire p rc := by
  simp only [recFireC, recFire, Expr.dropVarsC_eq]
  rfl

theorem blockRecsC_eq (p : BlockShape) : ∀ rcs, blockRecsC p rcs = blockRecs p rcs
  | [] => rfl
  | rc :: rest => by simp only [blockRecsC, blockRecs, recFireC_eq, blockRecsC_eq p rest]

theorem blockConstantsC_eq (p : BlockShape) : blockConstantsC p = blockConstants p := by
  simp only [blockConstantsC, blockConstants, blockIsRecC_eq, blockRecsC_eq]

theorem declConstantsC_eq (pd : Declaration) (allow : Bool := false) :
    declConstantsC pd allow = declConstants pd allow := by
  cases pd with
  | indDecl block nP =>
    simp only [declConstantsC, declConstants, blockConstantsC_eq]
    cases readBlock nP block <;> rfl
  | _ => rfl

end ConLeche.Cached
