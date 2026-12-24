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

/-- **A declaration's check, inverted**: at the declaration storing `String`, the UTF-8
certificates in the environment before it; its own checks; at the declaration storing `String`,
the structure's table after it; then the reserved names'. -/
theorem checkDecl_inv {ops : CheckerOps CheckM} {allow : Bool} {pins : List NatOpPinSet} {env env₂ : Env}
    {d : Declaration} (h : checkDecl mode ops allow pins env d = .ok env₂) :
    checkDeclKind ops allow pins env d = .ok env₂ ∧ basisNamesOk d = true ∧
      (declStoresString d = true →
        checkStrCertPin ops pins env = .ok () ∧ strGateOk env₂ = true) := by
  simp only [checkDecl, Bind.bind, Except.bind] at h
  cases hg : strGateBefore ops pins env d with
  | error e => simp only [hg] at h; exact nomatch h
  | ok u =>
  simp only [hg] at h
  cases hk : checkDeclKind ops allow pins env d with
  | error e => simp only [hk] at h; exact nomatch h
  | ok env₁ =>
  simp only [hk] at h
  cases ha : strGateAfter (m := CheckM) env₁ d with
  | error e => simp only [ha] at h; exact nomatch h
  | ok u' =>
  simp only [ha] at h
  by_cases hb : basisNamesOk d = true
  · simp only [hb, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨rfl, hb, fun hs => ⟨?_, ?_⟩⟩
    · simpa [strGateBefore, hs] using hg
    · cases ht : strGateOk env₁ with
      | true => rfl
      | false =>
        simp [strGateAfter, hs, ht, throw, throwThe, MonadExceptOf.throw] at ha
  · simp [hb, throw, throwThe, MonadExceptOf.throw] at h

/-- **A declaration's check from its parts**: its own checks, then the reserved names'. -/
theorem checkDecl_of_kind {ops : CheckerOps CheckM} {allow : Bool} {pins : List NatOpPinSet} {env env₂ : Env}
    {d : Declaration} (h : checkDeclKind ops allow pins env d = .ok env₂) (hb : basisNamesOk d = true)
    (hs : declStoresString d = true →
      checkStrCertPin ops pins env = .ok () ∧ strGateOk env₂ = true) :
    checkDecl mode ops allow pins env d = .ok env₂ := by
  have hg : strGateBefore ops pins env d = .ok () := by
    unfold strGateBefore
    by_cases hd : declStoresString d = true
    · simp only [hd, ↓reduceIte]; exact (hs hd).1
    · simp only [hd]; rfl
  have ha : strGateAfter (m := CheckM) env₂ d = .ok () := by
    unfold strGateAfter
    by_cases hd : declStoresString d = true
    · simp only [hd, (hs hd).2]; rfl
    · simp only [hd, Bool.false_and]; rfl
  simp only [checkDecl, Bind.bind, Except.bind, hg, h, ha, hb]
  rfl

end ConLeche
