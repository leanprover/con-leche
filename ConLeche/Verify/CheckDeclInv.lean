module

public import ConLeche.Kernel.CheckDecl

public section

/-!
# A declaration's check, inverted

`checkDecl` runs the kind's own checks (`checkDeclKind`), then the reserved
names' check (`basisNamesOk`).
-/

namespace ConLeche

variable {mode : CheckMode}

/-- **A declaration's check, inverted**: its own checks, then the reserved names'. -/
theorem checkDecl_inv {ops : CheckerOps CheckM} {pins : List NatOpPinSet} {env env₂ : Env}
    {d : Declaration} (h : checkDecl mode ops pins env d = .ok env₂) :
    checkDeclKind ops pins env d = .ok env₂ ∧ basisNamesOk d = true := by
  simp only [checkDecl, Bind.bind, Except.bind] at h
  cases hk : checkDeclKind ops pins env d with
  | error e => rw [hk] at h; exact nomatch h
  | ok env₁ =>
    rw [hk] at h
    by_cases hb : basisNamesOk d = true
    · simp only [hb, ↓reduceIte, Pure.pure, Except.pure,
        Except.ok.injEq] at h
      exact ⟨by rw [h], hb⟩
    · simp [hb, throw, throwThe, MonadExceptOf.throw] at h

/-- **A declaration's check from its parts**: its own checks, then the reserved names'. -/
theorem checkDecl_of_kind {ops : CheckerOps CheckM} {pins : List NatOpPinSet} {env env₂ : Env}
    {d : Declaration} (h : checkDeclKind ops pins env d = .ok env₂) (hb : basisNamesOk d = true) :
    checkDecl mode ops pins env d = .ok env₂ := by
  simp only [checkDecl, Bind.bind, Except.bind, h, hb]
  rfl

end ConLeche
