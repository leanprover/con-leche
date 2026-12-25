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

variable {env : Env} {s₀ : CState} {Tot : Prop}

/-! ## The knot's entry points

The knot's entry points, with the posts at the
pure operations (`pureOps`) the generic checker functions call:
the parsed driver calls the knot directly, not through `sharedOpsC`. -/

theorem inferK_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).inferType env d e)) :
    ⦃fun s => s = s₀⦄ inferI .verified (mkFEnv env) false false d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType env d e = .ok v ∧
      Expr.WScoped d v; FailsOnly Tot⦄ :=
  opI_spec (lim := lim) henv hs hw hG

theorem defeqK_spec (henv : EnvWF env) {d : Nat}
    {a b : Expr} (hs : CSOK (.verified lim) false env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers ((pureOps (.verified lim)).isDefEq env d a b)) :
    ⦃fun s => s = s₀⦄ defeqI .verified (mkFEnv env) false d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq env d a b = .ok v; FailsOnly Tot⦄ :=
  opB_spec (lim := lim) henv hs hwa hwb hG

/-! ## Parsed-index entry operations -/

/-- Parsed `ensureSort` is the shared operation `opS`. -/
theorem opSIxC_spec (henv : EnvWF env) {d : Nat} {i : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers ((pureOps (.verified lim)).ensureSort env d i)) :
    ⦃fun s => s = s₀⦄ opSIxC .verified (mkFEnv env) d i
    ⦃fun u s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).ensureSort env d i = .ok u; FailsOnly Tot⦄ :=
  opS_spec (lim := lim) henv hs hw hG

/-! ## The parsed-declaration checker functions -/

/-- `checkConstantValC` simulates the generic `checkConstantVal` at the
pure knot; the checked type is well scoped. -/
theorem checkConstantValC_tot (henv : EnvWF env)
    {cv : ConstantVal} {a b c : Bool} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkConstantVal (pureOps (.verified lim)) env cv a b c)) :
    ⦃fun s => s = s₀⦄ checkConstantValC .verified (mkFEnv env) cv a b c
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ checkConstantVal (pureOps (.verified lim)) env cv a b c = .ok v ∧
      Expr.WScoped 0 cv.type; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkConstantVal.eq_1,
      Expr.allLevelParamsDefinedC_spec, constsResolveFC_spec, constsResolveF_eq,
      @wscoped_of_hasFvar_false 0 cv.type] =>
    vcgen [checkConstantValC, inferK_spec (lim := lim) henv hs, opSIxC_spec (lim := lim) henv] <;> finish

/-- `checkConstantValC_tot` without the completeness: the form the soundness users read. -/
theorem checkConstantValC_spec (henv : EnvWF env)
    {cv : ConstantVal} {a b c : Bool} (hs : CSOK (.verified lim) false env s₀) :
    ⦃fun s => s = s₀⦄ checkConstantValC .verified (mkFEnv env) cv a b c
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkConstantVal (pureOps (.verified lim)) env cv a b c = .ok v ∧ Expr.WScoped 0 cv.type; ⊤⦄ :=
  triple_sound (checkConstantValC_tot (lim := lim) henv hs False.elim)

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
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers ((certifyEqs ((pureOps (.verified lim)).isDefEq env) 2 ((natOpEquations 0 c).map fun eq => (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))))) :
    ⦃fun s => s = s₀⦄ certifyEqs ((sharedOpsC .verified (mkFEnv env)).isDefEq (mkFEnv env).env) 2
      ((natOpEquations 0 c).map fun eq => (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (certifyEqs ((pureOps (.verified lim)).isDefEq env) 2
      ((natOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))) = .ok r; FailsOnly Tot⦄ := by
  refine certifyEqsS_spec (lim := lim) henv (fun eq heq => ?_) hs hG
  obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp heq
  obtain ⟨hs1, hs2⟩ := natOpEquations_wscopedB (by simpa using hc) eq₀ heq₀
  exact ⟨wscopedB_substConst0 hvf _ hs1, wscopedB_substConst0 hvf _ hs2⟩

/-- The `Nat.div`/`Nat.mod` pin at the consed environment, whose head
stores the closed value. -/
theorem checkDivModPinConsS_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {ci : ConstantInfo}
    (hci : ci = .defnInfo cv value hint)
    (hc : natDivModNames.contains cv.name = true) (hvf : value.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers ((checkDivModPin (pureOps (.verified lim)) pins env ⟨ci :: env.consts, env.tables⟩ cv.name))) :
    ⦃fun s => s = s₀⦄ checkDivModPin (sharedOpsC .verified (mkFEnv env)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (checkDivModPin (pureOps (.verified lim)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name) = .ok r; FailsOnly Tot⦄ := by
  subst hci
  refine checkDivModPinS_spec (lim := lim) henv (List.contains_iff_mem.mp hc) (fun cv' v' h' hf => ?_) hs hG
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
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers ((checkOfListGate (pureOps (.verified lim)) pins env ⟨ci :: env.consts, env.tables⟩ cv.name))) :
    ⦃fun s => s = s₀⦄ checkOfListGate (sharedOpsC .verified (mkFEnv env)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (checkOfListGate (pureOps (.verified lim)) pins env
      ⟨ci :: env.consts, env.tables⟩ cv.name) = .ok r; FailsOnly Tot⦄ := by
  subst hci
  refine checkOfListGateS_spec (lim := lim) henv (fun cv' v' h' hf => ?_) hs hG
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
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers ((checkByteOp (pureOps (.verified lim)) env ⟨ci :: env.consts, env.tables⟩ cv.name))) :
    ⦃fun s => s = s₀⦄ checkByteOp (sharedOpsC .verified (mkFEnv env)) env
      ⟨ci :: env.consts, env.tables⟩ cv.name
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (checkByteOp (pureOps (.verified lim)) env
      ⟨ci :: env.consts, env.tables⟩ cv.name) = .ok r; FailsOnly Tot⦄ := by
  subst hci
  refine checkByteOpS_spec (lim := lim) henv (List.contains_iff_mem.mp hc) (fun cv' v' h' hf => ?_) hs hG
  have hself : Env.find? ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
      = some (.defnInfo cv value hint) := Env.find?_cons_self _ _
  rw [hself] at hf
  cases hf
  exact hvf

/-- `checkDefnValCI` simulates the generic `checkDefnVal`: the record it
returns is the definition the pure side conses, its value closed. -/
theorem checkDefnValCI_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (htf : Expr.WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkDefnVal (pureOps (.verified lim)) env cv value hint)) :
    ⦃fun s => s = s₀⦄ checkDefnValCI .verified (mkFEnv env) cv value hint
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkDefnVal (pureOps (.verified lim)) env cv value hint = .ok ⟨v :: env.consts, env.tables⟩ ∧
      v = .defnInfo cv value hint ∧ value.hasFvar = false; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkDefnVal.eq_1, Expr.allLevelParamsDefinedC_spec,
      constsResolveFC_spec, constsResolveF_eq, @wscoped_of_hasFvar_false 0 value] =>
    vcgen [checkDefnValCI, inferK_spec (lim := lim) henv hs, defeqK_spec (lim := lim) henv] <;>
      -- `ematch := 6`: the pure side's answer (`hG`) needs one E-matching round per bind, as the
      -- pure side's equation does
      finish (ematch := 6)

/-- `checkThmValCI` simulates the generic `checkThmVal`: the record it returns is the statement the
pure side conses. -/
theorem checkThmValCI_spec (henv : EnvWF env)
    {cv : ConstantVal} {value : Expr}
    (htf : Expr.WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkThmVal (pureOps (.verified lim)) env cv value)) :
    ⦃fun s => s = s₀⦄ checkThmValCI .verified (mkFEnv env) cv value
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkThmVal (pureOps (.verified lim)) env cv value = .ok ⟨v :: env.consts, env.tables⟩ ∧
      v = .thmInfo cv; FailsOnly Tot⦄ := by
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
    (htf : Expr.WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkOpaqueVal (pureOps (.verified lim)) env cv value)) :
    ⦃fun s => s = s₀⦄ checkOpaqueValCI .verified (mkFEnv env) cv value
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkOpaqueVal (pureOps (.verified lim)) env cv value = .ok ⟨v :: env.consts, env.tables⟩ ∧
      v = .axiomInfo cv ∧ value.hasFvar = false; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkOpaqueVal.eq_1, Expr.allLevelParamsDefinedC_spec,
      constsResolveFC_spec, constsResolveF_eq, @wscoped_of_hasFvar_false 0 value] =>
    vcgen [checkOpaqueValCI, inferK_spec (lim := lim) henv hs, defeqK_spec (lim := lim) henv] <;>
      -- `ematch := 6`: the pure side's answer (`hG`) needs one E-matching round per bind, as the
      -- pure side's equation does
      finish (ematch := 6)

/-! ## The converted declaration -/

/-- A quotient record's install simulates its generic twin: operation-free,
the state is unchanged and the environment is the generic twin's. -/
theorem checkQuotRecordC_spec (hs : CSOK cfg false env s₀) (k : QuotKind) (cv : ConstantVal)
    (hG : Tot → Answers ((checkQuotRecord (m := CheckM) env k cv))) :
    ⦃fun s => s = s₀⦄ checkQuotRecordC (mkFEnv env) k cv
    ⦃fun v s' => CSOK cfg false env s' ∧
      (checkQuotRecord (m := CheckM) env k cv) = .ok v.env ∧
      v = mkFEnv v.env; FailsOnly Tot⦄ := by
  refine triple_tot_iff_run.mpr ⟨fun v s' h => ?_, fun e hr ht => ?_⟩
  · unfold checkQuotRecordC at h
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
  · obtain ⟨v, hv⟩ := hG ht
    unfold checkQuotRecordC at hr
    rw [mkFEnv_find_fun] at hr
    unfold checkQuotRecord at hv
    by_cases h1 : quotPinHit k cv = true
    · rw [ite_eq_left h1] at hr hv
      by_cases h2 : quotPredsOk env.find? k = true
      · rw [ite_eq_left h2] at hr hv
        by_cases h4 : quotFormOk env.find? k cv = true
        · rw [ite_eq_left h4, installBasisDeclF_pushC] at hr
          rw [ite_eq_left h4] at hv
          by_cases h3 : (env.find? (quotAt k cv).name).isNone = true
          · simp only [installBasisDecl, Option.isNone_iff_eq_none.mp h3] at hr
            exact nomatch hr
          · simp only [installBasisDecl, h3] at hv
            exact nomatch hv
        · rw [ite_eq_right h4] at hv
          exact nomatch hv
      · rw [ite_eq_right h2] at hv
        exact nomatch hv
    · rw [ite_eq_right h1] at hv
      exact nomatch hv

/-- The non-inductive branches of a declaration's own checks, `checkDeclKindC`, simulate the
generic `checkDeclKind` at the pure knot on the same declaration. -/
theorem checkDeclKindC_spec (henv : EnvWF env)
    (hs : CSOK (.verified lim) false env s₀) {pd : Declaration}
    (hnotind : ∀ block nP, pd ≠ .indDecl block nP)
    (hG : Tot → Answers (checkDeclKind (pureOps (.verified lim)) allow pins env pd)) :
    ⦃fun s => s = s₀⦄ checkDeclKindC .verified allow pins (mkFEnv env) pd
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkDeclKind (pureOps (.verified lim)) allow pins env pd = .ok v.env ∧
      v = mkFEnv v.env; FailsOnly Tot⦄ := by
  cases pd with
  | indDecl block nP => exact absurd rfl (hnotind _ _)
  | quotDecl k cv =>
    sym only [conleche_grind, checkDeclKind, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkQuotRecordC_spec hs] <;> finish
  | axiomDecl cv =>
    sym only [conleche_grind, checkDeclKind, checkOtherAxiom, stdAxiomOkF_eq, trustCompilerOkF_eq, ofReduceAxOkF_eq,
        push_mkFEnv, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkOtherAxiomC, checkConstantValC_tot (lim := lim) henv hs,
        checkQuotRecordC_spec hs] <;> finish
  | thmDecl cv value =>
    sym only [conleche_grind, checkDeclKind, push_mkFEnv, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkConstantValC_tot (lim := lim) henv hs, checkThmValCI_spec (lim := lim) henv] <;> finish
  | opaqueDecl cv value =>
    sym only [conleche_grind, checkDeclKind, push_mkFEnv, mkFEnv_env] =>
      vcgen [checkDeclKindC, checkConstantValC_tot (lim := lim) henv hs, checkOpaqueValCI_spec (lim := lim) henv,
        checkReducePinC_overlay, checkReducePinS_spec (lim := lim) henv] <;> finish
  | defnDecl cv value hint =>
    sym only [conleche_grind, checkDeclKind, push_mkFEnv, mkFEnv_env, natOpGuardF_overlay,
        natOpStoredOkF_overlay, find?_overlay_mkFEnv, Env.find?_cons, ConstantInfo.name,
        ConstantInfo.toConstantVal] =>
      vcgen [checkDeclKindC, checkConstantValC_tot (lim := lim) henv hs, checkDefnValCI_spec (lim := lim) henv,
        checkDivModPinC_overlay, certifyNatOpEqsS_spec (lim := lim) henv, checkByteOpF_overlay,
        checkByteOpConsS_spec (lim := lim) henv (cv := cv) (value := value) (hint := hint),
        checkDivModPinConsS_spec (lim := lim) henv (cv := cv) (value := value) (hint := hint),
        checkOfListGateC_overlay,
        checkOfListGateConsS_spec (lim := lim) henv (cv := cv) (value := value) (hint := hint)] <;>
        -- `gen := 9` (the default 8 fails since the `String.ofList` gate, task #662): the pure
        -- side is a chain of six binds, each one E-matching generation deeper than the last
        finish (gen := 9)

/-- The UTF-8 certificates' gate before the declaration storing `String`, at the cached driver. -/
theorem strGateBeforeC_spec (henv : EnvWF env) {pd : Declaration}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (strGateBefore (m := CheckM) (pureOps (.verified lim)) pins env pd)) :
    ⦃fun s => s = s₀⦄ strGateBeforeC .verified pins (mkFEnv env) pd
    ⦃fun u s' => CSOK (.verified lim) false env s' ∧
      strGateBefore (m := CheckM) (pureOps (.verified lim)) pins env pd = .ok u; FailsOnly Tot⦄ := by
  unfold strGateBeforeC
  unfold strGateBefore at hG
  by_cases hd : declStoresString pd = true
  · rw [ite_eq_left hd] at hG ⊢
    rw [checkStrCertPinC_eq, checkStrCertPinF_eq]
    exact triple_tot_imp (checkStrCertPinS_spec (lim := lim) henv hs hG) fun u _ ⟨h₁, h₂⟩ =>
      ⟨h₁, by unfold strGateBefore; rw [ite_eq_left hd]; exact h₂⟩
  · rw [ite_eq_right hd]
    exact triple_tot_pure ⟨hs, by unfold strGateBefore; rw [ite_eq_right hd]; rfl⟩

/-- The structure's table after the declaration storing `String`: it reads no state. -/
theorem strGateAfterF_spec {fe₂ : FEnv} (hfe : fe₂ = mkFEnv fe₂.env) {pd : Declaration}
    (hG : Tot → Answers (strGateAfter (m := CheckM) fe₂.env pd)) :
    ⦃fun s => s = s₀⦄ strGateAfterF fe₂ pd
    ⦃fun u s' => s' = s₀ ∧ strGateAfter (m := CheckM) fe₂.env pd = .ok u; FailsOnly Tot⦄ := by
  have hok : strGateOkF fe₂ = strGateOk fe₂.env := (congrArg strGateOkF hfe).trans (strGateOkF_eq _)
  unfold strGateAfterF
  unfold strGateAfter at hG
  rw [hok]
  by_cases hc : (declStoresString pd && !strGateOk fe₂.env) = true
  · refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr ht => ?_⟩
    · rw [ite_eq_left hc] at hr; exact nomatch hr
    · obtain ⟨v, hv⟩ := hG ht
      rw [ite_eq_left hc] at hv; exact nomatch hv
  · rw [ite_eq_right hc]
    exact triple_tot_pure ⟨rfl, by unfold strGateAfter; rw [ite_eq_right hc]; rfl⟩

/-- **One record at the cached driver**: from a state that is right, it answers where the pure
`checkDecl` does, with its answer, and the residue threads to the next step.  The cached driver
has no bracket and no index-range check, so the step is `flushC` followed by `checkDeclC`: the
declaration's own checks, then the reserved names'. -/
theorem checkDeclStepC_spec {env : Env} (henv : EnvWF env) {pd : Declaration}
    {s₀ : CState} (hres : DeclStateOK lim s₀)
    (hG : Tot → Answers (checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env pd)) :
    ⦃fun s => s = s₀⦄ checkDeclStepC .verified allow pins (mkFEnv env) pd
    ⦃fun fe' s' => DeclStateOK lim s' ∧ fe' = mkFEnv fe'.env ∧
      checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env pd = .ok fe'.env;
      FailsOnly Tot⦄ := by
  unfold checkDeclStepC
  refine triple_tot_bind flushC_spec fun u s₁ hr hQ => ?_
  obtain rfl := hQ
  have hcsok₀ : CSOK (.verified lim) false env s₀.flushed := flushC_csok hres
  unfold checkDeclC
  unfold checkDecl at hG
  refine triple_tot_bind (strGateBeforeC_spec (lim := lim) henv hcsok₀ (tot_first hG))
    fun ug sg hrg hQg => ?_
  obtain ⟨hcsok, hg⟩ := hQg
  have hG₁ := tot_step hg hG
  have hresg : DeclStateOK lim sg := hcsok.declState
  have hkind : ⦃fun s => s = sg⦄ checkDeclKindC .verified allow pins (mkFEnv env) pd
      ⦃fun fe₂ s₂ => DeclStateOK lim s₂ ∧ fe₂ = mkFEnv fe₂.env ∧
        checkDeclKind (pureOps (.verified lim)) allow pins env pd = .ok fe₂.env; FailsOnly Tot⦄ := by
    have hGk := tot_first hG₁
    cases pd with
    | indDecl block nP =>
      simp only [checkDeclKindC, checkIndDeclC]
      have hd : Tot → Answers (if indParamsOk nP block = true then
          (match readBlock nP block with
            | .ok p => do
              let env' ← checkBlock (pureOps (.verified lim)) env block p
              match blockReadsOk env'.find? p with
              | .ok _ => pure env'
              | .error e => throw e
            | .error e => throw e : CheckM Env)
        else throw (CheckError.invalid "number of parameters mismatch")) := hGk
      by_cases hok : indParamsOk nP block = true
      · rw [ite_eq_left hok]
        exact checkModeledOrNativeSF_spec (lim := lim) (allow := allow) (pins := pins) henv hok hresg hGk
      · refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr ht => ?_⟩
        · rw [ite_eq_right hok] at hr; exact nomatch hr
        · obtain ⟨v, hv⟩ := hd ht
          rw [ite_eq_right hok] at hv; exact nomatch hv
    | _ =>
      exact triple_tot_imp (checkDeclKindC_spec (lim := lim) henv hcsok
        (fun _ _ h => Declaration.noConfusion h) hGk)
        fun _ _ h => ⟨h.1.declState, h.2.2, h.2.1⟩
  refine triple_tot_bind hkind fun fe₂ s₂ hrk hQk => ?_
  obtain ⟨hs₂, hfe, hF⟩ := hQk
  have hG₂ := tot_step hF hG₁
  refine triple_tot_bind (strGateAfterF_spec (s₀ := s₂) hfe (tot_first hG₂)) fun ua sa hra hQa => ?_
  obtain ⟨rfl, ha⟩ := hQa
  have hG₃ := tot_step ha hG₂
  by_cases hb : basisNamesOk pd = true
  · simp only [hb, ↓reduceIte, pure_bind]
    refine triple_tot_pure ⟨hs₂, hfe, ?_⟩
    refine checkDecl_of_kind hF hb fun hd => ⟨?_, ?_⟩
    · unfold strGateBefore at hg
      rw [ite_eq_left hd] at hg
      cases ug; exact hg
    · unfold strGateAfter at ha
      cases hn : strGateOk fe₂.env
      · have : (declStoresString pd && !strGateOk fe₂.env) = true := by simp [hd, hn]
        rw [ite_eq_left this] at ha
        exact nomatch ha
      · rfl
  · refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr ht => ?_⟩
    · simp only [hb] at hr
      exact nomatch hr
    · obtain ⟨v, hv⟩ := hG₃ ht
      simp only [hb] at hv
      exact nomatch hv

/-- One step of the converted-declaration fold: a successful run from a
residue state is reproduced by the pure checker on the same
declaration, and the residue threads to the next step. -/
theorem checkDeclStepC_run {env : Env} (henv : EnvWF env) {pd : Declaration}
    {s₀ : CState} (hres : DeclStateOK lim s₀) {fe' : FEnv} {s' : CState}
    (h : checkDeclStepC .verified allow pins (mkFEnv env) pd s₀ = .ok (fe', s')) :
    DeclStateOK lim s' ∧ fe' = mkFEnv fe'.env ∧
    checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env pd = .ok fe'.env :=
  triple_iff_run.mp (triple_sound (checkDeclStepC_spec (lim := lim) henv hres False.elim)) fe' s' h

/-- **A record the pure checker accepts, the cached one accepts** (the converse of
`checkDeclStepC_run`): from a canonical index of a well-formed environment and a fresh memo
state, the cached step answers, with the canonical index of the pure result. -/
theorem checkDeclStepC_ok {env : Env} (henv : EnvWF env) {pd : Declaration}
    {s₀ : CState} (hres : DeclStateOK lim s₀) {env₁ : Env}
    (h : checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env pd = .ok env₁) :
    ∃ fe' s', checkDeclStepC .verified allow pins (mkFEnv env) pd s₀ = .ok (fe', s') ∧
      DeclStateOK lim s' ∧ fe' = mkFEnv env₁ := by
  obtain ⟨fe', s', hr, hs', hfe, hF⟩ := triple_total_iff_run.mp
    (checkDeclStepC_spec (Tot := True) (lim := lim) (allow := allow) (pins := pins) henv hres
      fun _ => ⟨env₁, h⟩)
  rw [h] at hF
  obtain rfl : env₁ = fe'.env := Except.ok.inj hF
  exact ⟨fe', s', hr, hs', hfe⟩

end WalksP

end ConLeche.Cached
