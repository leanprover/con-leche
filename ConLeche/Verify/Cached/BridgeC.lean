module

import ConLeche.Verify.Cached.PinOverlay
import ConLeche.Verify.Cached.PinsC
import ConLeche.Cached.ParsedC
import ConLeche.Verify.CheckDeclInv
public import ConLeche.Verify.Cached.GenRecC

public section

/-!
# The cached parsed-declaration driver, bridged (task #163)

Each lemma relates a `ParsedC` driver function
(`ConLeche/Cached/ParsedC.lean`, `checkConstantValC` …) to the generic
declaration checker at the pure knot, as a `Std.WP` triple from
any invariant state, proved by `vcgen` and `grind`
(`ConLeche/Verify/Cached/Grind.lean`).

* the syntactic guards are pure `Expr` walks —
  `Expr.looseBVarsBounded`/`Expr.hasFvar`/
  `Expr.allLevelParamsDefined`/`constsResolveFC` — and their agreement
  with the `Expr`-side guards is `ConLeche/Verify/Cached/GuardsC.lean`'s
  `*_spec` family;
* `opSIxC` has no level-readback wrapper (levels are trees): it is the
  shared operation `opS`;
* the pinned arms certify against a one-constant overlay of the index,
  which answers every reader as the pure arm's consed environment.

`Declaration` is one type for both drivers (task #285): the two are
given the same record.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open ConLeche.Expr
open Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}
variable {allow : Bool} {pins : List NatOpPinSet}

section WalksP

variable {env : Env} {s₀ : CState}

/-! ## The knot's entry points

The knot's entry points, with the posts at the
pure operations (`pureOps`) the generic checker functions call:
the parsed driver calls the knot directly, not through `sharedOpsC`. -/

theorem inferK_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ inferI .verified (mkFEnv env) false false d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType env d e = .ok v ∧
      Expr.WScoped d v; ⊤⦄ :=
  opI_spec (lim := lim) henv hs hw

theorem defeqK_spec (henv : EnvWF env) {d : Nat}
    {a b : Expr} (hs : CSOK (.verified lim) false env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ defeqI .verified (mkFEnv env) false d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq env d a b = .ok v; ⊤⦄ :=
  opB_spec (lim := lim) henv hs hwa hwb

/-! ## Parsed-index entry operations -/

/-- Parsed `ensureSort` is the shared operation `opS`. -/
theorem opSIxC_spec (henv : EnvWF env) {d : Nat} {i : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ opSIxC .verified (mkFEnv env) d i
    ⦃fun u s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).ensureSort env d i = .ok u; ⊤⦄ :=
  opS_spec (lim := lim) henv hs hw

/-! ## The parsed-declaration checker functions -/

/-- `checkConstantValC` simulates the generic `checkConstantVal` at the
pure knot; the checked type is well scoped. -/
theorem checkConstantValC_spec (henv : EnvWF env)
    {cv : ConstantVal} {a b c : Bool} (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkConstantValC .verified (mkFEnv env) cv a b c
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ checkConstantVal (pureOps (.verified lim)) env cv a b c = .ok v ∧
      Expr.WScoped 0 cv.type; ⊤⦄ := by
  sym only [conleche_grind, checkConstantVal.eq_1,
      Expr.allLevelParamsDefinedC_spec, constsResolveFC_spec, constsResolveF_eq,
      @wscoped_of_hasFvar_false 0 cv.type] =>
    vcgen [checkConstantValC, inferK_spec (lim := lim) henv hs, opSIxC_spec (lim := lim) henv] <;> finish

/-! ## The pinned arms' overlay

The pinned arms of `checkDeclC` certify against a one-constant overlay
of the index (`FEnv.overlay`); on `mkFEnv env` it answers every reader
as the pure arm's consed environment does (`find?_overlay_push`). -/

theorem find?_overlay_mkFEnv (env : Env) (ci : ConstantInfo) (n : Name) :
    ((mkFEnv env).overlay [ci]).find? n = Env.find? ⟨ci :: env.consts, env.tables⟩ n := by
  rw [find?_overlay_push (fe := mkFEnv env) rfl ci, push_mkFEnv, mkFEnv_find?]

theorem natOpGuardF_overlay (env : Env) (ci : ConstantInfo) (c : Name) :
    natOpGuardF ((mkFEnv env).overlay [ci]) c = natOpGuard ⟨ci :: env.consts, env.tables⟩ c := by
  rw [natOpGuardF_congr (find?_overlay_push (fe := mkFEnv env) rfl ci), push_mkFEnv,
    natOpGuardF_eq]

theorem natOpStoredOkF_overlay (env : Env) (ci : ConstantInfo) (n : Name) :
    natOpStoredOkF ((mkFEnv env).overlay [ci]) n
      = natOpStoredOk ⟨ci :: env.consts, env.tables⟩ n := by
  rw [natOpStoredOkF_congr (find?_overlay_push (fe := mkFEnv env) rfl ci), push_mkFEnv,
    natOpStoredOkF_eq]

theorem checkReducePinF_overlay (ops : CheckerOps CheckCM) (env : Env) (ci : ConstantInfo)
    (c : Name) (value : Expr) :
    checkReducePinF ops (mkFEnv env) ((mkFEnv env).overlay [ci]) c value
      = checkReducePin ops env ⟨ci :: env.consts, env.tables⟩ c value := by
  rw [checkReducePinF_congr2 _ _ (find?_overlay_push (fe := mkFEnv env) rfl ci), push_mkFEnv,
    checkReducePinF_eq]

theorem checkDivModPinF_overlay (ops : CheckerOps CheckCM) (env : Env) (ci : ConstantInfo)
    (c : Name) :
    checkDivModPinF ops pins (mkFEnv env) ((mkFEnv env).overlay [ci]) c
      = checkDivModPin ops pins env ⟨ci :: env.consts, env.tables⟩ c := by
  rw [checkDivModPinF_congr2 _ _ _ (find?_overlay_push (fe := mkFEnv env) rfl ci), push_mkFEnv,
    checkDivModPinF_eq]

/-- The cached reduce-pin check at the arm's overlay (`checkReducePinC_eq`, task #497). -/
theorem checkReducePinC_overlay (mode : CheckMode) (env : Env) (ci : ConstantInfo)
    (c : Name) (value : Expr) :
    checkReducePinC mode (mkFEnv env) ((mkFEnv env).overlay [ci]) c value
      = checkReducePin (sharedOpsC mode (mkFEnv env)) env ⟨ci :: env.consts, env.tables⟩ c value := by
  rw [checkReducePinC_eq, checkReducePinF_overlay]

/-- The cached pin check at the arm's overlay (`checkDivModPinC_eq`, task #497). -/
theorem checkDivModPinC_overlay (mode : CheckMode) (env : Env) (ci : ConstantInfo)
    (c : Name) :
    checkDivModPinC mode pins (mkFEnv env) ((mkFEnv env).overlay [ci]) c
      = checkDivModPin (sharedOpsC mode (mkFEnv env)) pins env ⟨ci :: env.consts, env.tables⟩ c := by
  rw [checkDivModPinC_eq, checkDivModPinF_overlay]

/-- The old string-literal rule's gate through the index, at the arm's overlay (task #662). -/
theorem checkOfListGateF_overlay (ops : CheckerOps CheckCM) (env : Env) (ci : ConstantInfo)
    (c : Name) :
    checkOfListGateF ops pins (mkFEnv env) ((mkFEnv env).overlay [ci]) c
      = checkOfListGate ops pins env ⟨ci :: env.consts, env.tables⟩ c := by
  rw [checkOfListGateF_congr2 _ _ _ (find?_overlay_push (fe := mkFEnv env) rfl ci), push_mkFEnv,
    checkOfListGateF_eq]

/-- The cached gate of the old string-literal rule at the arm's overlay. -/
theorem checkOfListGateC_overlay (mode : CheckMode) (env : Env) (ci : ConstantInfo) (c : Name) :
    checkOfListGateC mode pins (mkFEnv env) ((mkFEnv env).overlay [ci]) c
      = checkOfListGate (sharedOpsC mode (mkFEnv env)) pins env ⟨ci :: env.consts, env.tables⟩ c := by
  rw [checkOfListGateC_eq, checkOfListGateF_overlay]

/-- The structural-`Nat` recurrences at a closed stored value (at the
cached arm's `(mkFEnv env).env`). -/
theorem certifyNatOpEqsS_spec (henv : EnvWF env) {c : Name}
    {v : Expr} (hc : natOpNames.contains c = true) (hvf : v.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ certifyEqs ((sharedOpsC .verified (mkFEnv env)).isDefEq (mkFEnv env).env) 2
      ((natOpEquations 0 c).map fun eq => (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (certifyEqs ((pureOps (.verified lim)).isDefEq env) 2
      ((natOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))) = .ok r; ⊤⦄ := by
  refine certifyEqsS_spec (lim := lim) henv (fun eq heq => ?_) hs
  obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp heq
  obtain ⟨hs1, hs2⟩ := natOpEquations_wscopedB (by simpa using hc) eq₀ heq₀
  exact ⟨wscopedB_substConst0 hvf _ hs1, wscopedB_substConst0 hvf _ hs2⟩

/-- The `Nat.div`/`Nat.mod` pin at the consed environment, whose head
stores the closed value. -/
theorem checkDivModPinConsS_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {ci : ConstantInfo}
    (hci : ci = .defnInfo cv value hint)
    (hc : natDivModNames.contains cv.name = true) (hvf : value.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkDivModPin (sharedOpsC .verified (mkFEnv env)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (checkDivModPin (pureOps (.verified lim)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name) = .ok r; ⊤⦄ := by
  subst hci
  refine checkDivModPinS_spec (lim := lim) henv (List.contains_iff_mem.mp hc) (fun cv' v' h' hf => ?_) hs
  have hself : Env.find? ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
      = some (.defnInfo cv value hint) := Env.find?_cons_self _ _
  rw [hself] at hf
  cases hf
  exact hvf

/-- The old string-literal rule's gate at the consed environment, whose head stores the closed
value. -/
theorem checkOfListGateConsS_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {ci : ConstantInfo}
    (hci : ci = .defnInfo cv value hint) (hvf : value.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkOfListGate (sharedOpsC .verified (mkFEnv env)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (checkOfListGate (pureOps (.verified lim)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name) = .ok r; ⊤⦄ := by
  subst hci
  refine checkOfListGateS_spec (lim := lim) henv (fun cv' v' h' hf => ?_) hs
  have hself : Env.find? ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
      = some (.defnInfo cv value hint) := Env.find?_cons_self _ _
  rw [hself] at hf
  cases hf
  exact hvf

/-- The byte array operations' check through the index, at the arm's overlay. -/
theorem checkByteOpF_overlay (ops : CheckerOps CheckCM) (env : Env) (ci : ConstantInfo) (c : Name) :
    checkByteOpF ops (mkFEnv env) ((mkFEnv env).overlay [ci]) c
      = checkByteOp ops env ⟨ci :: env.consts, env.tables⟩ c := by
  rw [checkByteOpF_congr2 _ _ (find?_overlay_push (fe := mkFEnv env) rfl ci), push_mkFEnv,
    checkByteOpF_eq]

/-- The byte array operation's check at the consed environment, whose head stores the closed
value. -/
theorem checkByteOpConsS_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {ci : ConstantInfo}
    (hci : ci = .defnInfo cv value hint)
    (hc : byteOpNames.contains cv.name = true) (hvf : value.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkByteOp (sharedOpsC .verified (mkFEnv env)) env
      ⟨ci :: env.consts, env.tables⟩ cv.name
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (checkByteOp (pureOps (.verified lim)) env
      ⟨ci :: env.consts, env.tables⟩ cv.name) = .ok r; ⊤⦄ := by
  subst hci
  refine checkByteOpS_spec (lim := lim) henv (List.contains_iff_mem.mp hc) (fun cv' v' h' hf => ?_) hs
  have hself : Env.find? ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
      = some (.defnInfo cv value hint) := Env.find?_cons_self _ _
  rw [hself] at hf
  cases hf
  exact hvf

/-- `checkDefnValCI` simulates the generic `checkDefnVal`: the record it
returns is the definition the pure side conses, its value closed. -/
theorem checkDefnValCI_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (htf : Expr.WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkDefnValCI .verified (mkFEnv env) cv value hint
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkDefnVal (pureOps (.verified lim)) env cv value hint = .ok ⟨v :: env.consts, env.tables⟩ ∧
      v = .defnInfo cv value hint ∧ value.hasFvar = false; ⊤⦄ := by
  sym only [conleche_grind, checkDefnVal.eq_1, Expr.allLevelParamsDefinedC_spec,
      constsResolveFC_spec, constsResolveF_eq, @wscoped_of_hasFvar_false 0 value] =>
    vcgen [checkDefnValCI, inferK_spec (lim := lim) henv hs, defeqK_spec (lim := lim) henv] <;> finish

/-- `checkThmValCI` simulates the generic `checkThmVal`: the record it returns is the statement the
pure side conses. -/
theorem checkThmValCI_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr}
    (htf : Expr.WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkThmValCI .verified (mkFEnv env) cv value
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkThmVal (pureOps (.verified lim)) env cv value = .ok ⟨v :: env.consts, env.tables⟩ ∧
      v = .thmInfo cv; ⊤⦄ := by
  sym only [conleche_grind, checkThmVal.eq_1, Expr.allLevelParamsDefinedC_spec,
      constsResolveFC_spec, constsResolveF_eq, @wscoped_of_hasFvar_false 0 value] =>
    vcgen [checkThmValCI, inferK_spec (lim := lim) henv, opSIxC_spec (lim := lim) henv, defeqK_spec (lim := lim) henv] <;>
      -- `ematch := 6` (the default 5 fails since the pure side became a `CheckM` program):
      -- one E-matching round per pure-side bind (`CheckM.ok_bind`), six binds deep
      finish (ematch := 6)

/-- `checkOpaqueValCI` simulates the generic `checkOpaqueVal`: the
record it returns is the axiom the pure side conses, the value
closed. -/
theorem checkOpaqueValCI_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr}
    (htf : Expr.WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkOpaqueValCI .verified (mkFEnv env) cv value
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkOpaqueVal (pureOps (.verified lim)) env cv value = .ok ⟨v :: env.consts, env.tables⟩ ∧
      v = .axiomInfo cv ∧ value.hasFvar = false; ⊤⦄ := by
  sym only [conleche_grind, checkOpaqueVal.eq_1, Expr.allLevelParamsDefinedC_spec,
      constsResolveFC_spec, constsResolveF_eq, @wscoped_of_hasFvar_false 0 value] =>
    vcgen [checkOpaqueValCI, inferK_spec (lim := lim) henv hs, defeqK_spec (lim := lim) henv] <;> finish

/-! ## The converted declaration -/

/-- A quotient record's install simulates its generic twin: operation-free,
the state is unchanged and the environment is the generic twin's. -/
theorem checkQuotRecordC_spec (hs : CSOK cfg false env s₀) (k : QuotKind) (cv : ConstantVal) :
    ⦃fun s => s = s₀⦄ checkQuotRecordC (mkFEnv env) k cv
    ⦃fun v s' => CSOK cfg false env s' ∧
      (checkQuotRecord (m := CheckM) env k cv) = .ok v.env ∧
      v = mkFEnv v.env; ⊤⦄ := by
  refine triple_iff_run.mpr fun v s' h => ?_
  unfold checkQuotRecordC at h
  rw [mkFEnv_find_fun] at h
  by_cases h1 : quotPinHit k cv = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : quotPredsOk env.find? k = true
    · rw [ite_eq_left h2] at h
      by_cases h4 : quotFormOk env.find? k cv = true
      · rw [ite_eq_left h4, installBasisDeclF_pushC] at h
        by_cases h3 : (env.find? (quotAt k cv).name).isNone = true
        · simp only [installBasisDecl, Option.isNone_iff_eq_none.mp h3] at h
          obtain ⟨rfl, rfl⟩ := pureC_ok h
          refine ⟨hs, ?_, by simp only [mkFEnv_env]⟩
          rw [mkFEnv_env]
          unfold checkQuotRecord
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h4]
          simp [installBasisDecl, Option.isNone_iff_eq_none.mp h3]
          rfl
        · simp only [installBasisDecl, h3] at h
          exact nomatch h
      · rw [ite_eq_right h4] at h
        exact nomatch h
    · rw [ite_eq_right h2] at h
      exact nomatch h
  · rw [ite_eq_right h1] at h
    exact nomatch h

/-- The non-inductive branches of a declaration's own checks, `checkDeclKindC`, simulate the
generic `checkDeclKind` at the pure knot on the same declaration. -/
theorem checkDeclKindC_spec (henv : EnvWF env)
    (hs : CSOK (.verified lim) false env s₀) {pd : Declaration}
    (hnotind : ∀ block nP, pd ≠ .indDecl block nP) :
    ⦃fun s => s = s₀⦄ checkDeclKindC .verified allow pins (mkFEnv env) pd
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkDeclKind (pureOps (.verified lim)) allow pins env pd = .ok v.env ∧
      v = mkFEnv v.env; ⊤⦄ := by
  cases pd with
  | indDecl block nP => exact absurd rfl (hnotind _ _)
  | quotDecl k cv =>
    sym only [conleche_grind, checkDeclKind, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkQuotRecordC_spec hs] <;> finish
  | axiomDecl cv =>
    sym only [conleche_grind, checkDeclKind, checkOtherAxiom, stdAxiomOkF_eq, trustCompilerOkF_eq, ofReduceAxOkF_eq,
        push_mkFEnv, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkOtherAxiomC, checkConstantValC_spec (lim := lim) henv hs,
        checkQuotRecordC_spec hs] <;> finish
  | thmDecl cv value =>
    sym only [conleche_grind, checkDeclKind, push_mkFEnv, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkConstantValC_spec (lim := lim) henv hs, checkThmValCI_spec (lim := lim) henv] <;> finish
  | opaqueDecl cv value =>
    sym only [conleche_grind, checkDeclKind, push_mkFEnv, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkConstantValC_spec (lim := lim) henv hs, checkOpaqueValCI_spec (lim := lim) henv,
        checkReducePinC_overlay, checkReducePinS_spec (lim := lim) henv] <;> finish
  | defnDecl cv value hint =>
    sym only [conleche_grind, checkDeclKind, push_mkFEnv, mkFEnv_env, natOpGuardF_overlay,
        natOpStoredOkF_overlay, find?_overlay_mkFEnv, Env.find?_cons, ConstantInfo.name,
        ConstantInfo.toConstantVal] =>
      vcgen [checkDeclKindC, checkConstantValC_spec (lim := lim) henv hs, checkDefnValCI_spec (lim := lim) henv,
        checkDivModPinC_overlay, certifyNatOpEqsS_spec (lim := lim) henv, checkByteOpF_overlay,
        checkByteOpConsS_spec (lim := lim) henv (cv := cv) (value := value) (hint := hint),
        checkDivModPinConsS_spec (lim := lim) henv (cv := cv) (value := value) (hint := hint),
        checkOfListGateC_overlay,
        checkOfListGateConsS_spec (lim := lim) henv (cv := cv) (value := value) (hint := hint)] <;>
        -- `gen := 9` (the default 8 fails since the `String.ofList` gate, task #662): the pure
        -- side is a chain of six binds, each one E-matching generation deeper than the last
        finish (gen := 9)

/-- One step of the converted-declaration fold: a successful run from a
residue state is reproduced by the pure checker on the same
declaration, and the residue threads to the next step.  The cached
driver has no bracket and no index-range check, so the step is `flushC`
followed by `checkDeclC`: the declaration's own checks, then the reserved names'. -/
theorem checkDeclStepC_run {env : Env} (henv : EnvWF env) {pd : Declaration}
    {s₀ : CState} (hres : DeclStateOK lim s₀) {fe' : FEnv} {s' : CState}
    (h : checkDeclStepC .verified allow pins (mkFEnv env) pd s₀ = .ok (fe', s')) :
    DeclStateOK lim s' ∧ fe' = mkFEnv fe'.env ∧
    checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env pd = .ok fe'.env := by
  unfold checkDeclStepC at h
  obtain ⟨u, s₁, hflush, h⟩ := bindC_ok h
  rw [flushC_run] at hflush
  injection hflush with hflush
  obtain rfl : s₀.flushed = s₁ := congrArg Prod.snd hflush
  have hcsok₀ : CSOK (.verified lim) false env s₀.flushed := flushC_csok hres
  unfold checkDeclC at h
  -- the UTF-8 certificates, at the declaration storing `String` (task #657)
  obtain ⟨ug, sg, hg, h⟩ := bindC_ok h
  have hgate : CSOK (.verified lim) false env sg ∧ (declStoresString pd = true →
      checkStrCertPin (m := CheckM) (pureOps (.verified lim)) pins env = .ok ()) := by
    unfold strGateBeforeC at hg
    by_cases hd : declStoresString pd = true
    · rw [ite_eq_left hd, checkStrCertPinC_eq, checkStrCertPinF_eq] at hg
      obtain ⟨hs', hpure⟩ := triple_iff_run.mp (checkStrCertPinS_spec (lim := lim) henv hcsok₀) ug sg hg
      exact ⟨hs', fun _ => hpure⟩
    · rw [ite_eq_right hd] at hg
      obtain ⟨-, rfl⟩ := pureC_ok hg
      exact ⟨hcsok₀, fun h => absurd h hd⟩
  have hcsok : CSOK (.verified lim) false env sg := hgate.1
  have hresg : DeclStateOK lim sg := hcsok.declState
  obtain ⟨fe₂, s₂, hk, h⟩ := bindC_ok h
  -- the structure's table, at the declaration storing `String`
  obtain ⟨ua, sa, ha, h⟩ := bindC_ok h
  have htab : declStoresString pd = true → strGateOkF fe₂ = true := by
    intro hd
    unfold strGateAfterF at ha
    cases ht : strGateOkF fe₂ with
    | true => rfl
    | false =>
      simp [hd, ht, throw, throwThe, MonadExceptOf.throw, StateT.lift] at ha
      exact nomatch ha
  have hsa : sa = s₂ := by
    unfold strGateAfterF at ha
    split at ha
    · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift] at ha
      exact nomatch ha
    · exact (pureC_ok ha).2.symm
  rw [hsa] at h
  have hb : basisNamesOk pd = true := by
    by_cases hb : basisNamesOk pd = true
    · exact hb
    · simp [hb, throw, throwThe, MonadExceptOf.throw, StateT.bind, bind] at h
      exact nomatch h
  simp only [hb, ↓reduceIte] at h
  obtain ⟨hfe, hst⟩ := pureC_ok h
  rw [← hfe, ← hst]
  suffices hkind : DeclStateOK lim s₂ ∧ fe₂ = mkFEnv fe₂.env ∧
      checkDeclKind (pureOps (.verified lim)) allow pins env pd = .ok fe₂.env by
    obtain ⟨h1, h2, hF⟩ := hkind
    refine ⟨h1, h2, checkDecl_of_kind hF hb fun hd => ⟨hgate.2 hd, ?_⟩⟩
    rw [← strGateOkF_eq, ← h2]
    exact htab hd
  cases pd with
  | indDecl block nP =>
    -- the declared parameter count (task #228) is a guard whose `false`
    -- throws on both sides, so only the passing branch reaches the bridge
    have hd : (if indParamsOk nP block = true then
          (match readBlock nP block with
            | .ok p => do
              let fe' ← checkBlockKS .verified (mkFEnv env) block p
              match blockReadsOkC fe'.find? p with
              | .ok _ => pure fe'
              | .error e => throw e
            | .error e => throw e)
        else throw (CheckError.invalid "number of parameters mismatch"))
        sg = .ok (fe₂, s₂) := hk
    by_cases hok : indParamsOk nP block = true
    · rw [ite_eq_left hok] at hd
      exact checkModeledOrNativeSF_run henv hok hresg hd
    · rw [ite_eq_right hok] at hd
      exact nomatch hd
  | _ =>
    obtain ⟨hs', hF, hmk⟩ := triple_iff_run.mp
      (checkDeclKindC_spec (lim := lim) henv hcsok (fun _ _ h => Declaration.noConfusion h)) fe₂ s₂ hk
    exact ⟨hs'.declState, hmk, hF⟩

end WalksP

end ConLeche.Cached
