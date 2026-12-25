module

public import ConLeche.Verify.Cached.BlockRunC
import ConLeche.Verify.Cached.NestPosC
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.RecCheckScope
public import ConLeche.Verify.Inductives.NestedRead
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Cached.KnotCongr

public section

/-!
# The cached recursor stage, bridged: the TARGET check

The recursor stage's class kit (`ConLeche/Kernel/Inductives/RecCheck.lean`:
the class match, a class resolved and its pins, node agreement) at the
cached driver: each operation's simulation by the pure one, the
scoping facts they need, and the cons at the majors
(`pushAll_blockRecInfosTF_mkFEnv`, `envWF_consBlockRecsT`).  The generated stage itself and the cached
uniform install are simulated in `GenRecC.lean`.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open Expr
open Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}

/-! ## 1. Scoping -/

theorem WScoped.default_expr {d : Nat} : WScoped d (default : Expr) :=
  WScoped.of_not_hasFvar (by rfl)

theorem getD_WScoped {d : Nat} {l : List Expr} (h : ∀ x ∈ l, WScoped d x) (i : Nat) :
    WScoped d (l.getD i default) := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => exact WScoped.default_expr
  | some x => exact h x (List.mem_of_getElem? hx)

/-- The frame's holes are scoped past the frame. -/
theorem targetHoles_WScoped {formerTys : List Expr} (hF : ∀ t ∈ formerTys, WScoped 0 t)
    (base : Nat) : ∀ h ∈ targetHoles formerTys base, WScoped (base + formerTys.length) h := by
  intro h hh
  simp only [targetHoles, List.mem_map, List.mem_range] at hh
  obtain ⟨t, ht, rfl⟩ := hh
  simp only [WScoped]
  exact ⟨by omega, ws_of_ws0 (getD_WScoped hF t)⟩

/-! ### The primitive-recursion abstraction's residue -/

/-! ## 2. The stages, simulated -/

section Sims

variable {env : Env} {Tot : Prop}

/-! ### The outside instantiation -/

/-- `familyTelescopeS_spec` at an index's environment. -/
theorem familyTelescopeF_spec (henv : EnvWF env) {cv : ConstantVal} {caps : IndCaps} {s₀ : CState}
    (hcl : cv.type.hasFvar = false) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (familyTelescope (pureOps (.verified lim)) (mkFEnv env).env cv caps)) :
    ⦃fun s => s = s₀⦄ familyTelescope (sharedOpsC .verified (mkFEnv env)) (mkFEnv env).env cv caps
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      familyTelescope (pureOps (.verified lim)) (mkFEnv env).env cv caps = .ok v ∧
      v.hasFvar = false; FailsOnly Tot⦄ := by
  rw [mkFEnv_env] at hG ⊢
  exact familyTelescopeS_spec (lim := lim) henv hcl hs hG

/-- A family an index holds is closed. -/
theorem find_closed (henv : EnvWF env) {I : Name} {cv : ConstantVal} {caps : IndCaps}
    (hf : (mkFEnv env).find? I = some (.indInfo cv caps)) : cv.type.hasFvar = false := by
  rw [mkFEnv_find?] at hf
  exact (henv.consts _ (Env.find?_mem hf)).1

/-- `targetOutsideInst` at the cached driver simulates its pure original. -/
theorem targetOutsideInstS_spec (henv : EnvWF env) {I : Name} {us : List Level} {ds : List Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetOutsideInst (pureOps (.verified lim)) (mkFEnv env) I us ds)) :
    ⦃fun s => s = s₀⦄ targetOutsideInst (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) I us ds
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetOutsideInst (pureOps (.verified lim)) (mkFEnv env) I us ds = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, targetOutsideInst.eq_1, → find_closed henv] =>
    vcgen [targetOutsideInst, familyTelescopeF_spec (lim := lim) henv] <;> finish

/-! ### The class match (`targetClassMatch`) and its three uses -/

theorem targetParamsDefEqS_spec (henv : EnvWF env) {d : Nat}
    {absM : Expr → Expr} (habs : ∀ e, WScoped d e → WScoped d (absM e)) {pfvs : List Expr}
    (hp : ∀ x ∈ pfvs, WScoped d x) :
    ∀ (as bs : List Expr) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (targetParamsDefEq (pureOps (.verified lim)) env d absM pfvs as bs)) →
      ⦃fun s => s = s₀⦄
        targetParamsDefEq (sharedOpsC .verified (mkFEnv env)) env d absM pfvs as bs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        targetParamsDefEq (pureOps (.verified lim)) env d absM pfvs as bs = .ok v; FailsOnly Tot⦄ := by
  intro as
  induction as with
  | nil =>
    intro bs
    cases bs with
    | nil =>
      intro _ _ _
      sym only [conleche_grind, targetParamsDefEq.eq_1, targetParamsDefEq.eq_2, targetParamsDefEq.eq_3] =>
        vcgen [targetParamsDefEq] <;> finish
    | cons _ _ =>
      intro _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [targetParamsDefEq]
      sym only [conleche_grind] => vcgen <;> finish
  | cons a as ih =>
    intro bs
    cases bs with
    | nil =>
      intro _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [targetParamsDefEq]
      sym only [conleche_grind] => vcgen <;> finish
    | cons b bs =>
      intro _ _ _
      sym only [conleche_grind, targetParamsDefEq.eq_2, targetParamsDefEq.eq_1, targetParamsDefEq.eq_3,
          fun a (h : a.fvarB ≤ pfvs.length) =>
            habs _ (targetCanonParams_WScoped hp a (fvarB_le h))] =>
        vcgen [targetParamsDefEq, inferS_spec (lim := lim) henv, defeqS_spec (lim := lim) henv, ih bs] <;> finish

/-- The class match: the class's openers and parameters scoped by the
block's parameters, the formers closed. -/
theorem targetClassMatchS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : ∀ t ∈ formerTys, WScoped 0 t)
    {pfvs ds eds : List Expr} {us lvls : List Level}
    (hp : ∀ x ∈ pfvs, WScoped pfvs.length x) {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetClassMatch (pureOps (.verified lim)) env p formerTys pfvs us ds lvls eds)) :
    ⦃fun s => s = s₀⦄
      targetClassMatch (sharedOpsC .verified (mkFEnv env)) env p formerTys pfvs us ds lvls eds
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetClassMatch (pureOps (.verified lim)) env p formerTys pfvs us ds lvls eds = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, targetClassMatch.eq_1] =>
    vcgen [targetClassMatch, targetParamsDefEqS_spec (lim := lim) henv
      (targetAbs_WScoped (targetHoles_WScoped hformer pfvs.length))
      (fun x hx => (hp x hx).mono (by omega)) ds eds hs] <;> finish

theorem targetMajorNfsS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : ∀ t ∈ formerTys, WScoped 0 t)
    {pfvs ds : List Expr} {us : List Level} {ctors : List (ConstantVal × Nat)}
    (hp : ∀ x ∈ pfvs, WScoped pfvs.length x) :
    ∀ (es : List NestCtorNf) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (targetMajorNfs (pureOps (.verified lim)) env p formerTys pfvs us ds ctors es)) →
      ⦃fun s => s = s₀⦄
        targetMajorNfs (sharedOpsC .verified (mkFEnv env)) env p formerTys pfvs us ds ctors es
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        targetMajorNfs (pureOps (.verified lim)) env p formerTys pfvs us ds ctors es = .ok v; FailsOnly Tot⦄ := by
  intro es
  induction es with
  | nil =>
    intro _ _ _
    sym only [conleche_grind, targetMajorNfs.eq_1, targetMajorNfs.eq_2] => vcgen [targetMajorNfs] <;> finish
  | cons _ es ih =>
    intro _ hs _
    sym only [conleche_grind, targetMajorNfs.eq_2, targetMajorNfs.eq_1] =>
      vcgen [targetMajorNfs, ih hs, targetClassMatchS_spec (lim := lim) henv hformer hp] <;> finish

theorem targetMajorOfS_spec (henv : EnvWF env) {p : BlockShape} {pfvs fvs : List Expr} {mty : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetMajorOf (pureOps (.verified lim)) (mkFEnv env) p pfvs fvs mty)) :
    ⦃fun s => s = s₀⦄ targetMajorOf (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) p pfvs
      fvs mty
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetMajorOf (pureOps (.verified lim)) (mkFEnv env) p pfvs fvs mty = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, targetMajorOf.eq_1, unwrapOr] =>
    vcgen [targetMajorOf, unwrapOr, targetOutsideInstS_spec (lim := lim) henv hs] <;> finish

/-- The pin typing at the cached driver. -/
theorem targetPinTysS_spec (henv : EnvWF env) {d : Nat} :
    ∀ {xs : List Expr}, AllWS d xs → ∀ {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (targetPinTys (pureOps (.verified lim)) env d xs)) →
      ⦃fun s => s = s₀⦄ targetPinTys (sharedOpsC .verified (mkFEnv env)) env d xs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧ targetPinTys (pureOps (.verified lim)) env d xs = .ok v; FailsOnly Tot⦄ :=
          by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, targetPinTys.eq_1, targetPinTys.eq_2] => vcgen [targetPinTys] <;> finish
  | cons _ xs ih =>
    intro _ _ _ _
    sym only [conleche_grind, targetPinTys.eq_2, targetPinTys.eq_1] =>
      vcgen [targetPinTys, inferS_spec (lim := lim) henv, ih] <;>
        finish

/-- `targetMajorPins` at the cached driver: nothing at a member, the
pins and the instantiation typed at an outside major. -/
theorem targetMajorPinsS_spec (henv : EnvWF env) {rP : Nat}
    {M : TargetMajor} (hds : M.member = none → AllWS rP M.ds) {s₀ : CState}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetMajorPins (pureOps (.verified lim)) (mkFEnv env) rP M)) :
    ⦃fun s => s = s₀⦄ targetMajorPins (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rP M
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetMajorPins (pureOps (.verified lim)) (mkFEnv env) rP M = .ok v; FailsOnly Tot⦄ := by
  have hfind : ∀ n ci, (mkFEnv env).find? n = some ci → ci.toConstantVal.type.hasFvar = false := by
    intro n ci hf
    rw [mkFEnv_find?] at hf
    exact (henv.consts _ (Env.find?_mem hf)).1
  simp only [targetMajorPins, mkFEnv_env] at hG ⊢
  sym only [conleche_grind, Option.isNone_iff_eq_none] =>
    vcgen [targetPinTysS_spec (lim := lim) henv, familyKeyCheckS_spec (lim := lim) henv hfind] <;> finish

theorem targetRecPinsS_spec {p : BlockShape} {block : List ConstantInfo} {s₀ : CState}
    (hs : CSOK cfg false env s₀)
    (hG : Tot → Answers ((targetRecPins (m := CheckM) p block))) :
    ⦃fun s => s = s₀⦄ targetRecPins (m := CheckCM) p block
    ⦃fun v s' => CSOK cfg false env s' ∧ (targetRecPins (m := CheckM) p block) = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, targetRecPins.eq_1] => vcgen [targetRecPins] <;> finish

/-- A resolved major's class, scoped by the block's parameters: its
openers and its parameters (what the class match needs). -/
@[expose] def TargetMajScoped (M : TargetMajor) : Prop :=
  (∀ x ∈ M.pfvs, WScoped M.pfvs.length x) ∧ ∀ x ∈ M.ds, WScoped M.pfvs.length x

theorem TargetMajScoped.getD {l : List TargetMajor}
    (h : ∀ M ∈ l, TargetMajScoped M) (i : Nat) : TargetMajScoped (l.getD i default) := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none =>
    refine ⟨fun x hx' => ?_, fun x hx' => ?_⟩ <;> exact nomatch hx'
  | some M => exact h M (List.mem_of_getElem? hx)

theorem targetK53S_spec (henv : EnvWF env) {p : BlockShape}
    {formerTys : List Expr} (hformer : ∀ t ∈ formerTys, WScoped 0 t) {Mc : TargetMajor}
    (hMc : TargetMajScoped Mc) {tele : List Expr} {majDom f : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetK53 (pureOps (.verified lim)) env p formerTys Mc tele majDom f)) :
    ⦃fun s => s = s₀⦄ targetK53 (sharedOpsC .verified (mkFEnv env)) env p formerTys Mc tele majDom f
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetK53 (pureOps (.verified lim)) env p formerTys Mc tele majDom f = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, targetK53.eq_1] =>
    vcgen [targetK53, targetClassMatchS_spec (lim := lim) henv hformer hMc.1 hs] <;> finish

end Sims

/-! ### The rule stage: two environments, one state (`SimG`, `BlockRunC.lean`) -/

/-! ## 3. The assembly -/

/-- The recursors' conses at their majors leave the tables alone. -/
theorem consBlockRecsT_tables (q : BlockShape) :
    ∀ (m : Nat) (out : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      (consBlockRecsT q m out env).tables = env.tables
  | _, [], _ => rfl
  | m, _ :: rest, _ => consBlockRecsT_tables q (m + 1) rest _

/-! ### The cons at the majors

The install conses the checked family with each recursor's rules
at ITS major (`consBlockRecsT`): at an outside major every rule fires
`.nested` at the class's levels and parameters (`auxRuleFire`), and
`EnvWF`'s `.nested` clause is what that datum reads off the generated
type (`NestedRead`, `genStage_nestedRead`). -/

/-- The cached install's pushes of the family's records
(`blockRecInfosTF`) onto a canonical index are the canonical index of
the pure cons. -/
theorem pushAll_blockRecInfosTF_mkFEnv (p : BlockShape) :
    ∀ (m : Nat) (out : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      FEnv.pushAll (blockRecInfosTF p m out) (mkFEnv env)
        = mkFEnv (consBlockRecsT p m out env)
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, env => by
    simp only [blockRecInfosTF, FEnv.pushAll, consBlockRecsT, push_mkFEnv]
    exact pushAll_blockRecInfosTF_mkFEnv p (m + 1) rest _

theorem find?_consBlockRecsT_le {q : BlockShape} :
    ∀ {m : Nat} {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env} (n : Name),
      (env.find? n).isSome = true →
      ((consBlockRecsT q m out env).find? n).isSome = true
  | _, [], _, _, h => h
  | _, _ :: _, env, n, h => by
    simp only [consBlockRecsT]
    refine find?_consBlockRecsT_le n ?_
    rw [Env.find?_cons]
    split <;> simp_all

theorem find?_consBlockRecsT_of_bare {q : BlockShape} :
    ∀ {m : Nat} {out : List (ConstantVal × TargetMajor × List Expr)} {envA envB : Env},
      (∀ n, (envA.find? n).isSome = true → (envB.find? n).isSome = true) →
      ∀ n, ((consBlockRecsBare q m (out.map fun t => (t.1, t.2.1.nIdx)) envA).find? n).isSome
          = true →
        ((consBlockRecsT q m out envB).find? n).isSome = true
  | _, [], _, _, hf, n, h => hf n h
  | m, (cv, M, rhss) :: rest, envA, envB, hf, n, h => by
    simp only [List.map_cons, consBlockRecsBare] at h
    simp only [consBlockRecsT]
    refine find?_consBlockRecsT_of_bare
      (envA := ⟨.recInfo cv (q.majorIdxAt m) (q.rulePrefixAt m) false [] :: envA.consts, envA.tables⟩) ?_ n h
    exact find?_cons_mono rfl hf

theorem mem_consBlockRecsT {q : BlockShape} :
    ∀ {m : Nat} {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env}
      {c : ConstantInfo},
      c ∈ (consBlockRecsT q m out env).consts →
      c ∈ env.consts ∨ ∃ i t, out[i]? = some t ∧
        c = .recInfo t.1 (q.majorIdxAt (m + i)) (q.rulePrefixAt (m + i))
          (recKExpected q t.2.1) (generatedRules (q.rulePrefixAt (m + i)) t.2.1 t.2.2)
  | _, [], _, _, h => Or.inl h
  | m, t0 :: rest, env, c, h => by
    simp only [consBlockRecsT] at h
    rcases mem_consBlockRecsT h with h' | ⟨i, t, ht, hj⟩
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact Or.inr ⟨0, t0, rfl, rfl⟩
      · exact Or.inl h'
    · refine Or.inr ⟨i + 1, t, by simpa using ht, ?_⟩
      rw [show m + (i + 1) = m + 1 + i by omega]
      exact hj

/-- A generated rule is a constructor's with the right-hand side at its position. -/
theorem generatedRules_getElem {rP : Nat} {M : TargetMajor} {rhss : List Expr} {rl : RecRule}
    (h : rl ∈ generatedRules rP M rhss) :
    ∃ (j : Nat) (rhs : Expr) (ctor : ConstantVal × Nat), rhss[j]? = some rhs ∧
      M.ctors[j]? = some ctor ∧ rl.rhs = rhs ∧ rl.nfields = ctor.2 := by
  unfold generatedRules at h
  dsimp only at h
  cases hM : M.member with
  | some _ => rw [hM] at h; exact sumRules_getElem h
  | none =>
    rw [hM] at h
    obtain ⟨rl₀, hrl₀, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, rhs, ctor, h1, h2, h3, h4⟩ := sumRules_getElem hrl₀
    exact ⟨j, rhs, ctor, h1, h2, h3, h4⟩

/-- **The family consed at its majors keeps well-formedness**
(`envWF_consBlockRecs` at the majors): the rules' right-hand
sides as there, and an outside major's `.nested` fire is `auxRuleFire`'s
datum, which reads off the stored type (`hread`, `genStage_nestedRead`). -/
theorem envWF_consBlockRecsT {q : BlockShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env}
    (henv : EnvWF env)
    (hall : ∀ t ∈ out, t.1.type.hasFvar = false ∧
      t.1.type.allLevelParamsDefined t.1.levelParams = true ∧
      t.1.type.constsResolve env = true ∧
      t.1.type.looseBVarsBounded 0 = true ∧
      ∀ rhs ∈ t.2.2, rhs.hasFvar = false ∧
        rhs.allLevelParamsDefined t.1.levelParams = true ∧
        rhs.constsResolve (consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) env)
          = true ∧
        rhs.looseBVarsBounded 0 = true)
    (hread : ∀ i t, out[i]? = some t → t.2.1.member = none →
      NestedRead (·.constsResolve env) t.1.levelParams t.1.type (q.majorIdxAt i)
        (q.rulePrefixAt i) t.2.1.nPc t.2.1.lvls
        (t.2.1.ds.map (Expr.abstractPrefix (q.rulePrefixAt i) 0)))
    (hbinds : ∀ i t, out[i]? = some t → ∀ (j : Nat) (rhs : Expr) (ctor : ConstantVal × Nat),
      t.2.2[j]? = some rhs → t.2.1.ctors[j]? = some ctor →
      q.rulePrefixAt i ≤ q.majorIdxAt i ∧
      (rhs.stripLams (q.rulePrefixAt i + ctor.2)).isSome = true)
    (hlit : ∀ t ∈ out, LitShapeAt t.1) :
    EnvWF (consBlockRecsT q 0 out env) := by
  have hdomEnv : ∀ n, (env.find? n).isSome = true →
      ((consBlockRecsT q 0 out env).find? n).isSome = true :=
    fun n hn => find?_consBlockRecsT_le n hn
  have hdomBare : ∀ n,
      ((consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) env).find? n).isSome
        = true →
      ((consBlockRecsT q 0 out env).find? n).isSome = true :=
    find?_consBlockRecsT_of_bare (fun _ hn => hn)
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun t ht => TableWF.mono hdomEnv
    (henv.tables t (by rw [consBlockRecsT_tables] at ht; exact ht)), fun c hc => ?_,
    fun c hc => ?_, fun c hc => ?_⟩
  rotate_left
  · rcases mem_consBlockRecsT hc with hc' | ⟨i, t, hti, rfl⟩
    · exact henv.shapes c hc'
    · exact hlit t (List.mem_of_getElem? hti) _ rfl
  · rcases mem_consBlockRecsT hc with hc' | ⟨i, t, hti, rfl⟩
    · exact henv.inds c hc'
    · exact IndWF.of_not_ind fun _ _ heq => ConstantInfo.noConfusion heq
  · rcases mem_consBlockRecsT hc with hc' | ⟨i, t, hti, rfl⟩
    · exact henv.ctors c hc'
    · exact CtorWF.of_not_ctor fun _ _ _ _ heq => ConstantInfo.noConfusion heq
  · rcases mem_consBlockRecsT hc with hc' | ⟨i, t, hti, rfl⟩
    · exact henv.rules c hc'
    · intro cvR' mI' rP' isK' rules' heq rl hrl
      injection heq with e1 e2 e3 e5 e4
      subst e2 e3 e4
      rw [Nat.zero_add] at hrl ⊢
      obtain ⟨j, rhs, ctor, hrhs, hctor, h3, h4⟩ := generatedRules_getElem hrl
      rw [h3, h4]
      exact hbinds i t hti j rhs ctor hrhs hctor
  rcases mem_consBlockRecsT hc with hc' | ⟨i, t, hti, rfl⟩
  · exact ConstWF.mono hdomEnv (henv.consts c hc')
  · rw [Nat.zero_add]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall t (List.mem_of_getElem? hti)
    refine structConstWF h1 h2 (Expr.constsResolve_of_find hdomEnv h3) h4
      (fun _ _ _ heq => nomatch heq) ?_
    intro cvR' mI' rP' isK' rules' heq rl hrl
    injection heq with e1 e2 e3 e5 e4
    subst e1 e2 e3 e5 e4
    unfold generatedRules at hrl
    dsimp only at hrl
    cases hM : t.2.1.member with
    | some _ =>
      rw [hM] at hrl
      obtain ⟨hmem, hfire⟩ := sumRules_mem hrl
      obtain ⟨g1, g2, g3, g4⟩ := h5 rl.rhs hmem
      refine ⟨g1, g2, Expr.constsResolve_of_find hdomBare g3, g4, ?_⟩
      intro lvls pins hf
      exact absurd hf (hfire lvls pins)
    | none =>
      rw [hM] at hrl
      obtain ⟨rl₀, hrl₀, rfl⟩ := List.mem_map.mp hrl
      obtain ⟨hmem, -⟩ := sumRules_mem hrl₀
      obtain ⟨g1, g2, g3, g4⟩ := h5 rl₀.rhs hmem
      refine ⟨g1, g2, Expr.constsResolve_of_find hdomBare g3, g4, ?_⟩
      intro lvls pins hf
      simp only [auxRuleFire, RecRuleFire.nested.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨k1, k2, k3, pre, dom, body, D, e1, e2, e3, -⟩ := hread i t hti hM
      refine ⟨k1, k2, fun pin hpin => ?_, pre, dom, body, D, e1, e2, e3, rfl⟩
      obtain ⟨p1, p2, p3, p4⟩ := k3 pin hpin
      exact ⟨p1, p2, Expr.constsResolve_of_find hdomEnv p3, p4⟩

end ConLeche.Cached
