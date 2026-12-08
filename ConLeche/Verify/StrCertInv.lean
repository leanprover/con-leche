module

import ConLeche.Kernel.Checker
public import ConLeche.Verify.Extend.Inversions

public section

/-!
# `V`-free inversion of the UTF-8 certificates' check (task #657)

`checkStrCerts` is a checker walk over `Env`/`Expr`; unpacking a successful run into the
inference and the definitional-equality comparison it performed per certificate, and the guard
it passed, mentions no valuation.  `ConLeche/Model/StrCert.lean` carries the valuation half.
The analogue of `checkDivModCerts_inv` (`Verify/DivModInv.lean`).
-/

namespace ConLeche

variable {mode : CheckMode} {env : Env}

/-- The per-certificate content of a successful run: the guard, the applied proof's inferred
type, and that type definitionally equal to the statement's conclusion, at depth 4. -/
@[expose] def StrCertFacts (mode : CheckMode) (env : Env) (st : Nat × List Expr × Expr)
    (proof : Expr) : Prop :=
  strCertGuard env st.2.1 st.2.2 proof = true ∧
  ∃ tp, inferTypeCore mode false env 4 (strCertApplied proof st.1 st.2.1) = .ok tp ∧
    isDefEqCore mode false env 4 tp st.2.2 = .ok true

/-- Pairwise facts over the certificate statement/proof lists. -/
inductive StrCertRuns (P : (Nat × List Expr × Expr) → Expr → Prop) :
    List (Nat × List Expr × Expr) → List Expr → Prop
  | nil : StrCertRuns P [] []
  | cons {st : Nat × List Expr × Expr} {proof : Expr}
      {srest : List (Nat × List Expr × Expr)} {prest : List Expr} :
      P st proof → StrCertRuns P srest prest → StrCertRuns P (st :: srest) (proof :: prest)

/-- Unpack a successful `checkStrCerts` run, per certificate. -/
theorem checkStrCerts_inv :
    ∀ {stmts : List (Nat × List Expr × Expr)} {proofs : List Expr},
      checkStrCerts (pureOps mode) env stmts proofs = .ok true →
      StrCertRuns (StrCertFacts mode env) stmts proofs
  | [], [], _ => StrCertRuns.nil
  | [], _ :: _, h => by
    simp [checkStrCerts, pure, Except.pure] at h
  | _ :: _, [], h => by
    simp [checkStrCerts, pure, Except.pure] at h
  | (vars, hyps, concl) :: srest, proof :: prest, h => by
    simp only [checkStrCerts, pureOps_inferType, pureOps_isDefEq, Bind.bind,
      Except.bind] at h
    revert h
    split
    case isFalse => intro h; simp [pure, Except.pure] at h
    case isTrue hg =>
      cases hinf : inferTypeCore mode false env 4 (strCertApplied proof vars hyps) with
      | error e => intro h; exact nomatch h
      | ok tp =>
        intro h
        dsimp only at h
        revert h
        cases hde : isDefEqCore mode false env 4 tp concl with
        | error e => intro h; exact nomatch h
        | ok b =>
          cases b with
          | false => intro h; simp [pure, Except.pure] at h
          | true =>
            intro h
            simp only [↓reduceIte] at h
            exact StrCertRuns.cons ⟨hg, tp, hinf, hde⟩ (checkStrCerts_inv h)

/-! ## The telescope certificates (task #662) -/

/-- The per-certificate content of a successful `checkTeleCerts` run: the guard, the applied
proof's inferred type, and that type definitionally equal to the conclusion, at the depth of
the binders. -/
@[expose] def TeleCertFacts (mode : CheckMode) (env : Env) (st : List Expr × Expr)
    (proof : Expr) : Prop :=
  teleCertGuard env st.1 st.2 proof = true ∧
  ∃ tp, inferTypeCore mode false env st.1.length (teleApplied proof 0 st.1) = .ok tp ∧
    isDefEqCore mode false env st.1.length tp st.2 = .ok true

/-- Pairwise facts over the telescope certificates' statement/proof lists. -/
inductive TeleCertRuns (P : (List Expr × Expr) → Expr → Prop) :
    List (List Expr × Expr) → List Expr → Prop
  | nil : TeleCertRuns P [] []
  | cons {st : List Expr × Expr} {proof : Expr} {srest : List (List Expr × Expr)}
      {prest : List Expr} :
      P st proof → TeleCertRuns P srest prest → TeleCertRuns P (st :: srest) (proof :: prest)

/-- Unpack a successful `checkTeleCerts` run, per certificate. -/
theorem checkTeleCerts_inv :
    ∀ {stmts : List (List Expr × Expr)} {proofs : List Expr},
      checkTeleCerts (pureOps mode) env stmts proofs = .ok true →
      TeleCertRuns (TeleCertFacts mode env) stmts proofs
  | [], [], _ => TeleCertRuns.nil
  | [], _ :: _, h => by
    simp [checkTeleCerts, pure, Except.pure] at h
  | _ :: _, [], h => by
    simp [checkTeleCerts, pure, Except.pure] at h
  | (tys, concl) :: srest, proof :: prest, h => by
    simp only [checkTeleCerts, pureOps_inferType, pureOps_isDefEq, Bind.bind,
      Except.bind] at h
    revert h
    split
    case isFalse => intro h; simp [pure, Except.pure] at h
    case isTrue hg =>
      cases hinf : inferTypeCore mode false env tys.length (teleApplied proof 0 tys) with
      | error e => intro h; exact nomatch h
      | ok tp =>
        intro h
        dsimp only at h
        revert h
        cases hde : isDefEqCore mode false env tys.length tp concl with
        | error e => intro h; exact nomatch h
        | ok b =>
          cases b with
          | false => intro h; simp [pure, Except.pure] at h
          | true =>
            intro h
            simp only [↓reduceIte] at h
            exact TeleCertRuns.cons ⟨hg, tp, hinf, hde⟩ (checkTeleCerts_inv h)

end ConLeche
