module

public import ConLeche.Verify.Cached.SimCS
import ConLeche.Verify.BridgeWfImp

public section

/-!
# Cached shared-state walks, part 1: the single-environment checker
functions

Each lemma relates a generic declaration-checker function instantiated at the
cached shared operations (`sharedOpsC mode (mkFEnv env)`, state shared
across all operation calls) to the same function at the pure knot
(`(pureOps mode)`) — the invariant `CSOK mode false env` is threaded through
every call, so cache entries created by one call are consumed by later
ones soundly.  The per-site well-scopedness facts mirror the `_wfimp`
walks (`ConLeche/Verify/BridgeWfImp.lean`).

The walks are `Std.WP` triples (`…S_spec`) proved by `vcgen` and `grind`
(`ConLeche/Verify/Cached/Grind.lean`): the cached and the pure side are
the same generic function, so its own equation lemmas unfold the pure
side and the shared operations' triples (`SimCS.lean`) are the callee
specs.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open ConLeche.Expr
open Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}
variable {pins : List NatOpPinSet}

section Walks1

variable {env : Env} {s₀ : CState} {Tot : Prop}

/-- `checkConstantVal` at the cached shared operations simulates the
pure instantiation; the checked constant's type is well-scoped. -/
theorem checkConstantValS_spec (henv : EnvWF env)
    {cv : ConstantVal} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkConstantVal (pureOps (.verified lim)) env cv)) :
    ⦃fun s => s = s₀⦄ checkConstantVal (sharedOpsC .verified (mkFEnv env)) env cv
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ checkConstantVal (pureOps (.verified lim)) env cv = .ok v ∧
      Expr.WScoped 0 cv.type; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkConstantVal.eq_1, @wscoped_of_hasFvar_false 0 cv.type] =>
    vcgen [checkConstantVal, inferS_spec (lim := lim) henv hs, sortS_spec (lim := lim) henv] <;> finish

/-- The identity certificate's variable is scoped at its frame. -/
theorem wscoped_reduceCertVar (c : Name) : Expr.WScoped 1 (reduceCertVar c) := by
  unfold reduceCertVar
  simp only [Expr.WScoped]
  refine ⟨Nat.zero_lt_one, ?_⟩
  unfold reduceElemTy
  split <;> simp only [Expr.WScoped]

/-- `checkReducePin` at the cached shared operations. -/
theorem checkReducePinS_spec (henv : EnvWF env) {env2 : Env}
    {c : Name} {value : Expr} (hvf : value.hasFvar = false) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkReducePin (pureOps (.verified lim)) env env2 c value)) :
    ⦃fun s => s = s₀⦄ checkReducePin (sharedOpsC .verified (mkFEnv env)) env env2 c value
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkReducePin (pureOps (.verified lim)) env env2 c value = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkReducePin.eq_1, reducePinGuard, wscoped_reduceCertVar c,
      wscoped_of_hasFvar_false (d := 0) hvf, wscoped_of_hasFvar_false (d := 1) hvf,
      @wscoped_of_hasFvar_false 0 (reduceDeclPin c)] =>
    vcgen [checkReducePin, defeqS_spec (lim := lim) henv] <;> finish

/-- `certifyEqs` at the cached shared operations. -/
theorem certifyEqsS_spec (henv : EnvWF env) {d : Nat} :
    ∀ {eqs : List (Expr × Expr)},
      (∀ eq ∈ eqs, (eq.1.wscopedB d = true) ∧ (eq.2.wscopedB d = true)) →
      ∀ {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (certifyEqs ((pureOps (.verified lim)).isDefEq env) d eqs)) →
      ⦃fun s => s = s₀⦄ certifyEqs ((sharedOpsC .verified (mkFEnv env)).isDefEq env) d eqs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        certifyEqs ((pureOps (.verified lim)).isDefEq env) d eqs = .ok v; FailsOnly Tot⦄ := by
  intro eqs
  induction eqs with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, certifyEqs.eq_1] => vcgen [certifyEqs] <;> finish
  | cons eq rest ih =>
    intro hsc _ hs _
    sym only [conleche_grind, certifyEqs.eq_2,
        Expr.WScoped.of_wscopedB (hsc eq List.mem_cons_self).1,
        Expr.WScoped.of_wscopedB (hsc eq List.mem_cons_self).2] =>
      vcgen [certifyEqs, defeqS_spec (lim := lim) henv hs,
        ih (fun e he => hsc e (List.mem_cons_of_mem _ he))] <;>
        finish

/-- A certificate's applied proof is scoped at the certificate frame
once its guard holds. -/
theorem divModCertApplied_wscoped {env : Env} {c : Name} {annVal : Expr}
    (hvf : annVal.hasFvar = false) {hyps : List Expr} {eqE proof : Expr}
    (hhyps : ∀ hyp ∈ hyps, hyp.wscopedB 2 = true)
    (hg : divModCertGuard env c annVal hyps eqE proof = true) :
    Expr.WScoped 4 (divModCertApplied (Expr.substConstAll c annVal proof)
      (hyps.map (Expr.substConst0 c annVal))) := by
  unfold divModCertGuard at hg
  simp only [Bool.and_eq_true] at hg
  refine Expr.WScoped.of_wscopedB (divModCertApplied_wscopedB (by simpa using hg.1.1.1.1.2) ?_)
  intro hyp hh
  obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
  exact wscopedB_substConst0 hvf _ (hhyps h₀ hh₀)

/-- `checkDivModCerts` at the cached shared operations. -/
theorem checkDivModCertsS_spec (henv : EnvWF env) {c : Name}
    {annVal : Expr} (hvf : annVal.hasFvar = false) :
    ∀ {stmts : List (List Expr × Expr)} {proofs : List Expr},
      (∀ st ∈ stmts, (∀ hyp ∈ st.1, hyp.wscopedB 2 = true) ∧
        st.2.wscopedB 4 = true) →
      ∀ {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkDivModCerts (pureOps (.verified lim)) env c annVal stmts proofs)) →
      ⦃fun s => s = s₀⦄
        checkDivModCerts (sharedOpsC .verified (mkFEnv env)) env c annVal stmts proofs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkDivModCerts (pureOps (.verified lim)) env c annVal stmts proofs = .ok v; FailsOnly Tot⦄ := by
  intro stmts
  induction stmts with
  | nil =>
    intro proofs
    cases proofs with
    | nil =>
      intro _ _ _ _
      sym only [conleche_grind, checkDivModCerts.eq_1] => vcgen [checkDivModCerts] <;> finish
    | cons _ _ =>
      intro _ _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [checkDivModCerts]
      sym only [conleche_grind] => vcgen <;> finish
  | cons st stmts ih =>
    intro proofs
    cases proofs with
    | nil =>
      intro _ _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [checkDivModCerts]
      sym only [conleche_grind] => vcgen <;> finish
    | cons proof proofs =>
      obtain ⟨hyps, eqE⟩ := st
      intro hsc _ hs _
      sym only [conleche_grind, checkDivModCerts.eq_2,
          divModCertApplied_wscoped hvf (hsc (hyps, eqE) List.mem_cons_self).1,
          Expr.WScoped.of_wscopedB
            (wscopedB_substConst0 hvf _ (hsc (hyps, eqE) List.mem_cons_self).2)] =>
        vcgen [checkDivModCerts, inferS_spec (lim := lim) henv hs, defeqS_spec (lim := lim) henv,
          ih (fun st hst => hsc st (List.mem_cons_of_mem _ hst))] <;> finish

/-- A variant's pin is closed once its guard holds. -/
theorem divModDeclPin_hasFvar {ps : NatOpPinSet} {env : Env} {c : Name} {value' : Expr}
    (h : (divModPinGuard ps env c && divModCertsGuard ps env c value') = true) :
    (divModDeclPin ps c).hasFvar = false := by
  simp only [divModPinGuard, Bool.and_eq_true] at h
  simpa using h.1.1.1.1.2

/-- A variant's type pins and the stored types they are compared with
are closed once its guard holds. -/
theorem divModTypePins_hasFvar {ps : NatOpPinSet} {env : Env} {c : Name} {value' : Expr}
    (h : (divModPinGuard ps env c && divModCertsGuard ps env c value') = true) :
    ∀ p ∈ divModTypePins ps c,
      (typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false := by
  simp only [divModPinGuard, Bool.and_eq_true, List.all_eq_true] at h
  intro p hp
  have hp' := h.1.2 p hp
  simp only [Bool.not_eq_true'] at hp'
  exact ⟨hp'.1.1.1.2, hp'.1.2⟩

/-- The type pins (task #364). -/
theorem checkTypePinsS_spec (henv : EnvWF env) :
    ∀ {tps : List (Name × Expr)},
      (∀ p ∈ tps, (typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false) →
      ∀ {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkTypePins (pureOps (.verified lim)) env tps)) →
      ⦃fun s => s = s₀⦄ checkTypePins (sharedOpsC .verified (mkFEnv env)) env tps
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkTypePins (pureOps (.verified lim)) env tps = .ok v; FailsOnly Tot⦄ := by
  intro tps
  induction tps with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkTypePins.eq_1] => vcgen [checkTypePins] <;> finish
  | cons p rest ih =>
    intro hc _ hs _
    sym only [conleche_grind, checkTypePins.eq_2,
        wscoped_of_hasFvar_false (d := 0) (hc p List.mem_cons_self).1,
        wscoped_of_hasFvar_false (d := 0) (hc p List.mem_cons_self).2] =>
      vcgen [checkTypePins, defeqS_spec (lim := lim) henv hs,
        ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))] <;> finish

/-- One pin variant's attempt. -/
theorem checkDivModPinAtS_spec
    (henv : EnvWF env) {c : Name} (hc : c ∈ natDivModNames)
    {value' : Expr} (hvf : value'.hasFvar = false) {ps : NatOpPinSet}
    (hping : (divModPinGuard ps env c && divModCertsGuard ps env c value') = true)
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkDivModPinAt (pureOps (.verified lim)) env c value' ps)) :
    ⦃fun s => s = s₀⦄ checkDivModPinAt (sharedOpsC .verified (mkFEnv env)) env c value' ps
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkDivModPinAt (pureOps (.verified lim)) env c value' ps = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkDivModPinAt.eq_1, wscoped_of_hasFvar_false (d := 0) hvf,
      wscoped_of_hasFvar_false (d := 0) (divModDeclPin_hasFvar hping)] =>
    vcgen [checkDivModPinAt, defeqS_spec (lim := lim) henv,
      checkTypePinsS_spec (lim := lim) henv (divModTypePins_hasFvar hping),
      checkDivModCertsS_spec (lim := lim) henv hvf (divModCertStmts_wscopedB hc)] <;> finish

/-- The variant loop. -/
theorem checkDivModPinLoopS_spec
    (henv : EnvWF env) {c : Name} (hc : c ∈ natDivModNames) {value' : Expr}
    (hvf : value'.hasFvar = false) :
    ∀ (pss : List NatOpPinSet) (tried : List String) {s₀ : CState},
      CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkDivModPinLoop (pureOps (.verified lim)) env c value' pss tried)) →
      ⦃fun s => s = s₀⦄
        checkDivModPinLoop (sharedOpsC .verified (mkFEnv env)) env c value' pss tried
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkDivModPinLoop (pureOps (.verified lim)) env c value' pss tried = .ok v; FailsOnly Tot⦄ := by
  intro pss
  induction pss with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkDivModPinLoop.eq_1] =>
      vcgen [checkDivModPinLoop] <;> finish
  | cons ps rest ih =>
    intro tried _ hs _
    by_cases hping : (divModPinGuard ps env c && divModCertsGuard ps env c value') = true
    · sym only [conleche_grind, checkDivModPinLoop.eq_2] =>
        vcgen [checkDivModPinLoop, checkDivModPinAtS_spec (lim := lim) henv hc hvf hping,
          ih (tried ++ [divModAttemptReason ps])] <;> finish
    · sym only [conleche_grind, checkDivModPinLoop.eq_2] =>
        vcgen [checkDivModPinLoop, ih
          (tried ++ [s!"{ps.toolchain}: pin or certificate ground constants absent"]) hs] <;>
          finish

/-- `checkDivModPin` at the cached shared operations. -/
theorem checkDivModPinS_spec (henv : EnvWF env) {env2 : Env}
    {c : Name} (hc : c ∈ natDivModNames)
    (hv'f : ∀ cv' v' h', env2.find? c = some (.defnInfo cv' v' h') →
      v'.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkDivModPin (pureOps (.verified lim)) pins env env2 c)) :
    ⦃fun s => s = s₀⦄ checkDivModPin (sharedOpsC .verified (mkFEnv env)) pins env env2 c
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkDivModPin (pureOps (.verified lim)) pins env env2 c = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkDivModPin.eq_1] =>
    vcgen [checkDivModPin, checkDivModPinLoopS_spec (lim := lim) henv hc] <;> finish

/-- The byte array operations' recurrences at a closed value, at the cached shared operations. -/
theorem certifyByteOpEqsS_spec (henv : EnvWF env) {c : Name} (hc : c ∈ byteOpNames)
    {v : Expr} (hvf : v.hasFvar = false) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers ((certifyEqs ((pureOps (.verified lim)).isDefEq env) 3 ((byteOpEquations 0 c).map fun eq => (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))))) :
    ⦃fun s => s = s₀⦄ certifyEqs ((sharedOpsC .verified (mkFEnv env)).isDefEq env) 3
      ((byteOpEquations 0 c).map fun eq => (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧ (certifyEqs ((pureOps (.verified lim)).isDefEq env) 3
      ((byteOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c v eq.1, Expr.substConst0 c v eq.2))) = .ok r; FailsOnly Tot⦄ := by
  refine certifyEqsS_spec (lim := lim) henv (fun eq heq => ?_) hs hG
  obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp heq
  obtain ⟨hs1, hs2⟩ := byteOpEquations_wscopedB hc eq₀ heq₀
  exact ⟨wscopedB_substConst0 hvf _ hs1, wscopedB_substConst0 hvf _ hs2⟩

/-- `checkByteOp` at the cached shared operations, where the stored value is closed. -/
theorem checkByteOpS_spec (henv : EnvWF env) {env2 : Env}
    {c : Name} (hc : c ∈ byteOpNames)
    (hv'f : ∀ cv' v' h', env2.find? c = some (.defnInfo cv' v' h') →
      v'.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkByteOp (pureOps (.verified lim)) env env2 c)) :
    ⦃fun s => s = s₀⦄ checkByteOp (sharedOpsC .verified (mkFEnv env)) env env2 c
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkByteOp (pureOps (.verified lim)) env env2 c = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkByteOp.eq_1] =>
    vcgen [checkByteOp, certifyByteOpEqsS_spec (lim := lim) henv hc] <;> finish

/-! ### The UTF-8 certificates of `String` (task #657) -/

/-- The stored `List.utf8Encode` value the variants' pins are compared with is closed. -/
theorem utf8EncodeStored_hasFvar (henv : EnvWF env) : (utf8EncodeStored env).hasFvar = false := by
  unfold utf8EncodeStored
  split
  · next cv v hint hf =>
    exact ((henv.consts _ (Env.find?_mem hf)).2.2.2.2.1 cv v hint rfl).1
  · rfl

/-- A UTF-8 certificate's applied proof is scoped at the certificate frame once its guard holds. -/
theorem strCertApplied_wscoped {env : Env} {vars : Nat} {hyps : List Expr} {concl proof : Expr}
    (hhyps : ∀ hyp ∈ hyps, hyp.wscopedB 2 = true)
    (hg : strCertGuard env hyps concl proof = true) :
    Expr.WScoped 4 (strCertApplied proof vars hyps) := by
  unfold strCertGuard at hg
  simp only [Bool.and_eq_true] at hg
  exact Expr.WScoped.of_wscopedB (strCertApplied_wscopedB (by simpa using hg.1.1.1.1.2) hhyps)

/-- `checkStrCerts` at the cached shared operations. -/
theorem checkStrCertsS_spec (henv : EnvWF env) :
    ∀ {stmts : List (Nat × List Expr × Expr)} {proofs : List Expr},
      (∀ st ∈ stmts, (∀ hyp ∈ st.2.1, hyp.wscopedB 2 = true) ∧ st.2.2.wscopedB 4 = true) →
      ∀ {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkStrCerts (pureOps (.verified lim)) env stmts proofs)) →
      ⦃fun s => s = s₀⦄ checkStrCerts (sharedOpsC .verified (mkFEnv env)) env stmts proofs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkStrCerts (pureOps (.verified lim)) env stmts proofs = .ok v; FailsOnly Tot⦄ := by
  intro stmts
  induction stmts with
  | nil =>
    intro proofs
    cases proofs with
    | nil =>
      intro _ _ _ _
      sym only [conleche_grind, checkStrCerts.eq_1] => vcgen [checkStrCerts] <;> finish
    | cons _ _ =>
      intro _ _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [checkStrCerts]
      sym only [conleche_grind] => vcgen <;> finish
  | cons st stmts ih =>
    intro proofs
    cases proofs with
    | nil =>
      intro _ _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [checkStrCerts]
      sym only [conleche_grind] => vcgen <;> finish
    | cons proof proofs =>
      obtain ⟨vars, hyps, concl⟩ := st
      intro hsc _ hs _
      sym only [conleche_grind, checkStrCerts.eq_2,
          strCertApplied_wscoped (vars := vars) (hsc (vars, hyps, concl) List.mem_cons_self).1,
          Expr.WScoped.of_wscopedB (hsc (vars, hyps, concl) List.mem_cons_self).2] =>
        vcgen [checkStrCerts, inferS_spec (lim := lim) henv hs, defeqS_spec (lim := lim) henv,
          ih (fun st hst => hsc st (List.mem_cons_of_mem _ hst))] <;> finish

/-- A variant's type pins and the stored types they are compared with are closed once its guard
holds. -/
theorem strTypePins_hasFvar {ps : NatOpPinSet} (h : strPinGuard env ps = true) :
    ∀ p ∈ ps.stringTypePins, (typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false := by
  simp only [strPinGuard, Bool.and_eq_true, List.all_eq_true] at h
  intro p hp
  have hp' := h.1.1.1.1.2 p hp
  simp only [Bool.not_eq_true'] at hp'
  exact ⟨hp'.1.1.1.2, hp'.1.2⟩

/-- A variant's pin is closed once its guard holds. -/
theorem stringPin_hasFvar {ps : NatOpPinSet} (h : strPinGuard env ps = true) :
    ps.stringPin.hasFvar = false := by
  simp only [strPinGuard, Bool.and_eq_true] at h
  simpa using h.1.1.2

/-- One variant's attempt at the UTF-8 certificates. -/
theorem checkStrCertsAtS_spec (henv : EnvWF env) {ps : NatOpPinSet}
    (hping : strPinGuard env ps = true) {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkStrCertsAt (pureOps (.verified lim)) env ps)) :
    ⦃fun s => s = s₀⦄ checkStrCertsAt (sharedOpsC .verified (mkFEnv env)) env ps
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkStrCertsAt (pureOps (.verified lim)) env ps = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkStrCertsAt.eq_1,
      wscoped_of_hasFvar_false (d := 0) (utf8EncodeStored_hasFvar henv),
      wscoped_of_hasFvar_false (d := 0) (stringPin_hasFvar hping)] =>
    vcgen [checkStrCertsAt, defeqS_spec (lim := lim) henv,
      checkTypePinsS_spec (lim := lim) henv (strTypePins_hasFvar hping),
      checkStrCertsS_spec (lim := lim) henv strCertStmts_wscopedB] <;> finish

/-- The UTF-8 certificates' variant loop. -/
theorem checkStrCertLoopS_spec (henv : EnvWF env) :
    ∀ (pss : List NatOpPinSet) (tried : List String) {s₀ : CState},
      CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkStrCertLoop (pureOps (.verified lim)) env pss tried)) →
      ⦃fun s => s = s₀⦄ checkStrCertLoop (sharedOpsC .verified (mkFEnv env)) env pss tried
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkStrCertLoop (pureOps (.verified lim)) env pss tried = .ok v; FailsOnly Tot⦄ := by
  intro pss
  induction pss with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkStrCertLoop.eq_1] =>
      vcgen [checkStrCertLoop] <;> finish
  | cons ps rest ih =>
    intro tried _ hs _
    by_cases hping : strPinGuard env ps = true
    · sym only [conleche_grind, checkStrCertLoop.eq_2] =>
        vcgen [checkStrCertLoop, checkStrCertsAtS_spec (lim := lim) henv hping,
          ih (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])] <;>
          finish
    · sym only [conleche_grind, checkStrCertLoop.eq_2] =>
        vcgen [checkStrCertLoop,
          ih (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"]) hs] <;>
          finish

/-- `checkStrCertPin` at the cached shared operations. -/
theorem checkStrCertPinS_spec (henv : EnvWF env) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkStrCertPin (pureOps (.verified lim)) pins env)) :
    ⦃fun s => s = s₀⦄ checkStrCertPin (sharedOpsC .verified (mkFEnv env)) pins env
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkStrCertPin (pureOps (.verified lim)) pins env = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkStrCertPin.eq_1] =>
    vcgen [checkStrCertPin, checkStrCertLoopS_spec (lim := lim) henv] <;> finish

/-! ### The `String.ofList` certificates (task #662) -/

/-- A telescope certificate's applied proof is scoped at its frame once its guard holds. -/
private theorem teleApplied_wscoped {env : Env} {tys : List Expr} {concl proof : Expr}
    (htys : teleScopedB 0 tys = true) (hg : teleCertGuard env tys concl proof = true) :
    Expr.WScoped tys.length (teleApplied proof 0 tys) := by
  unfold teleCertGuard at hg
  simp only [Bool.and_eq_true] at hg
  exact Expr.WScoped.of_wscopedB (teleApplied_wscopedB tys proof 0
    (wscopedB_of_not_hasFvar (by simpa using hg.1.1.1.1.2)) htys (by omega))

/-- `checkTeleCerts` at the cached shared operations (private: its premise is stated with
`teleScopedB`, which this module imports privately). -/
private theorem checkTeleCertsS_spec (henv : EnvWF env) :
    ∀ {stmts : List (List Expr × Expr)} {proofs : List Expr},
      (∀ st ∈ stmts, teleScopedB 0 st.1 = true ∧ st.2.wscopedB st.1.length = true) →
      ∀ {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkTeleCerts (pureOps (.verified lim)) env stmts proofs)) →
      ⦃fun s => s = s₀⦄ checkTeleCerts (sharedOpsC .verified (mkFEnv env)) env stmts proofs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkTeleCerts (pureOps (.verified lim)) env stmts proofs = .ok v; FailsOnly Tot⦄ := by
  intro stmts
  induction stmts with
  | nil =>
    intro proofs
    cases proofs with
    | nil =>
      intro _ _ _ _
      sym only [conleche_grind, checkTeleCerts.eq_1] => vcgen [checkTeleCerts] <;> finish
    | cons _ _ =>
      intro _ _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [checkTeleCerts]
      sym only [conleche_grind] => vcgen <;> finish
  | cons st stmts ih =>
    intro proofs
    cases proofs with
    | nil =>
      intro _ _ _ _
      -- the catch-all arm's equation is conditional (`vcgen` finds no spec)
      simp only [checkTeleCerts]
      sym only [conleche_grind] => vcgen <;> finish
    | cons proof proofs =>
      obtain ⟨tys, concl⟩ := st
      intro hsc _ hs _
      sym only [conleche_grind, checkTeleCerts.eq_2,
          teleApplied_wscoped (hsc (tys, concl) List.mem_cons_self).1,
          Expr.WScoped.of_wscopedB (hsc (tys, concl) List.mem_cons_self).2] =>
        vcgen [checkTeleCerts, inferS_spec (lim := lim) henv hs, defeqS_spec (lim := lim) henv,
          ih (fun st hst => hsc st (List.mem_cons_of_mem _ hst))] <;> finish

/-- A variant's type pins of `c`'s certificates and the stored types they are compared with are
closed once its guard holds. -/
theorem ofListTypePins_hasFvar {c : Name} {v : Expr} {ps : NatOpPinSet}
    (h : ofListPinGuard env c v ps = true) :
    ∀ p ∈ ofListTypePinsOf ps c, (typePinStored env p.1).hasFvar = false ∧
      p.2.hasFvar = false := by
  simp only [ofListPinGuard, Bool.and_eq_true, List.all_eq_true] at h
  intro p hp
  have hp' := h.1.2 p hp
  simp only [Bool.not_eq_true'] at hp'
  exact ⟨hp'.1.1.1.2, hp'.1.2⟩

/-- A variant's `String.ofList` pin is closed once its guard at `String.ofList` holds. -/
theorem ofListPin_hasFvar {v : Expr} {ps : NatOpPinSet}
    (h : ofListPinGuard env stringOfListName v ps = true) : ps.ofListPin.hasFvar = false := by
  simp only [ofListPinGuard, Bool.and_eq_true, ↓reduceIte] at h
  simpa using h.2.1.1.2

/-- One variant's attempt at `c`'s certificates. -/
theorem checkOfListCertsAtS_spec (henv : EnvWF env) {c : Name} {v : Expr}
    (hvf : v.hasFvar = false) {ps : NatOpPinSet} (hping : ofListPinGuard env c v ps = true)
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkOfListCertsAt (pureOps (.verified lim)) env c v ps)) :
    ⦃fun s => s = s₀⦄ checkOfListCertsAt (sharedOpsC .verified (mkFEnv env)) env c v ps
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧
      checkOfListCertsAt (pureOps (.verified lim)) env c v ps = .ok r; FailsOnly Tot⦄ := by
  by_cases hc : c = stringOfListName
  · subst hc
    sym only [conleche_grind, checkOfListCertsAt.eq_1,
        wscoped_of_hasFvar_false (d := 0) (utf8EncodeStored_hasFvar henv),
        wscoped_of_hasFvar_false (d := 0) (ofListPin_hasFvar hping)] =>
      vcgen [checkOfListCertsAt, defeqS_spec (lim := lim) henv,
        checkTypePinsS_spec (lim := lim) henv (ofListTypePins_hasFvar hping),
        checkTeleCertsS_spec (lim := lim) henv (ofListCertStmtsAt_wscopedB (c := stringOfListName) hvf)] <;>
        finish
  · sym only [conleche_grind, checkOfListCertsAt.eq_1] =>
      vcgen [checkOfListCertsAt,
        checkTypePinsS_spec (lim := lim) henv (ofListTypePins_hasFvar hping),
        checkTeleCertsS_spec (lim := lim) henv (ofListCertStmtsAt_wscopedB (c := c) hvf)] <;> finish

/-- The variant loop of `c`'s certificates. -/
theorem checkOfListLoopS_spec (henv : EnvWF env) {c : Name} {v : Expr}
    (hvf : v.hasFvar = false) :
    ∀ (pss : List NatOpPinSet) (tried : List String) {s₀ : CState},
      CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkOfListLoop (pureOps (.verified lim)) env c v pss tried)) →
      ⦃fun s => s = s₀⦄ checkOfListLoop (sharedOpsC .verified (mkFEnv env)) env c v pss tried
      ⦃fun r s' => CSOK (.verified lim) false env s' ∧
        checkOfListLoop (pureOps (.verified lim)) env c v pss tried = .ok r; FailsOnly Tot⦄ := by
  intro pss
  induction pss with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkOfListLoop.eq_1] =>
      vcgen [checkOfListLoop] <;> finish
  | cons ps rest ih =>
    intro tried _ hs _
    by_cases hping : ofListPinGuard env c v ps = true
    · sym only [conleche_grind, checkOfListLoop.eq_2] =>
        vcgen [checkOfListLoop, checkOfListCertsAtS_spec (lim := lim) henv hvf hping,
          ih (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])] <;>
          finish
    · sym only [conleche_grind, checkOfListLoop.eq_2] =>
        vcgen [checkOfListLoop,
          ih (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"]) hs] <;>
          finish

/-- `String.ofList`'s bytes equation is scoped at depth 1, at a closed value. -/
theorem ofListBytesEq_wscoped {v : Expr} (hvf : v.hasFvar = false) :
    Expr.WScoped 1 (ofListBytesEq v).1 ∧ Expr.WScoped 1 (ofListBytesEq v).2 := by
  have hv : ∀ d, v.wscopedB d = true := fun _ => wscopedB_of_not_hasFvar hvf
  exact ⟨Expr.WScoped.of_wscopedB (by simp [ofListBytesEq, Expr.wscopedB, listCharTy, hv]),
    Expr.WScoped.of_wscopedB (by simp [ofListBytesEq, Expr.wscopedB, listCharTy])⟩

/-- `checkOfListGate` at the cached shared operations, where the stored value is closed. -/
theorem checkOfListGateS_spec (henv : EnvWF env) {env2 : Env} {c : Name}
    (hv'f : ∀ cv' v' h', env2.find? c = some (.defnInfo cv' v' h') → v'.hasFvar = false)
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkOfListGate (pureOps (.verified lim)) pins env env2 c)) :
    ⦃fun s => s = s₀⦄ checkOfListGate (sharedOpsC .verified (mkFEnv env)) pins env env2 c
    ⦃fun r s' => CSOK (.verified lim) false env s' ∧
      checkOfListGate (pureOps (.verified lim)) pins env env2 c = .ok r; FailsOnly Tot⦄ := by
  revert hG
  unfold checkOfListGate
  cases hf : env2.find? c with
  | some ci =>
    cases ci with
    | defnInfo cv' v' h' =>
      intro hG
      have hvf := hv'f _ _ _ hf
      sym only [conleche_grind, (ofListBytesEq_wscoped hvf).1, (ofListBytesEq_wscoped hvf).2] =>
        vcgen [defeqS_spec (lim := lim) henv, checkOfListLoopS_spec (lim := lim) henv hvf] <;> finish
    | _ => intro hG; sym only [conleche_grind] => vcgen <;> finish
  | none => intro hG; sym only [conleche_grind] => vcgen <;> finish

end Walks1

end ConLeche.Cached
