module

public import ConLeche.Cached.Decls
public import ConLeche.Kernel.CheckDecls
import ConLeche.Verify.CheckDecls
import ConLeche.Verify.Cached.AxiomRuleC
import ConLeche.Verify.Cached.Cone
import ConLeche.Semantics.DeclWF
public import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.BridgeC
import ConLeche.Verify.CheckerF

public section

/-!
# The cached checker accepts a file exactly when the pure one does

The cached checker (`checkDecls` and `checkChallenge`, `ConLeche/Cached/Decls.lean`) is what the binary
runs; the pure one (`checkDeclsPure` and `checkChallengePure`, `ConLeche/Kernel/CheckDecls.lean`) is its
specification.  In the verified mode they accept the same files, with the same environments, at every
configuration and pin list (`checkDecls_iff`, `checkChallenge_iff`; `checkDeclsWith_iff` for both).  A
comparison needs no hypothesis on the solution's declarations, which neither function checks.

Three facts give this: both check the same declarations (`sideRecordsC_toList`), a run of one is a run of
the other (`DeclsRun.checkRun`, `DeclsRun.of_checkRun`), and the axioms' check has the same answer
(`axiomRule_iff`).  The equivalences for one record (`checkDeclStepC_iff`) and for a list from any
environment (`pureRun_iff_declsRun`) are stated without a solution.
-/

namespace ConLeche.Cached

open ConLeche ConLeche.Semantics

/-- **One record: the cached step answers exactly where the pure `checkDecl` does**, with the
canonical index of the same environment: from the canonical index of a well-formed environment
and a fresh memo state. -/
theorem checkDeclStepC_iff {lim : Nat} {allow : Bool} {pins : List NatOpPinSet}
    {env env₁ : Env} (henv : EnvWF env) {pd : Declaration} {s₀ : CState}
    (hres : DeclStateOK lim s₀) :
    checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env pd = .ok env₁ ↔
      ∃ s', checkDeclStepC .verified allow pins (mkFEnv env) pd s₀ = .ok (mkFEnv env₁, s') := by
  constructor
  · intro h
    obtain ⟨fe', s', hr, -, hfe⟩ := checkDeclStepC_ok henv hres h
    exact ⟨s', hfe ▸ hr⟩
  · rintro ⟨s', h⟩
    obtain ⟨-, -, hF⟩ := checkDeclStepC_run henv hres h
    rwa [mkFEnv_env] at hF

/-- **A list of records: the cached fold accepts exactly when the pure fold does**, from the
canonical index of a well-formed environment, at any position `n`, without a solution and at any
`allowAxioms`: the pure run between two environments is the cached run between their canonical
indexes, and the cached run advances the position by the number of records. -/
theorem pureRun_iff_declsRun {cfg : Config} (hv : cfg.mode = .verified) {pins : List NatOpPinSet}
    {ds : List Declaration} {E E' : Env} (hw : EnvWF E) (n : Nat) :
    PureRun cfg.maxNatSize cfg.allowAxioms pins ds E E' ↔
      DeclsRun cfg pins none ds (n, mkFEnv E) (n + ds.length, mkFEnv E') := by
  constructor
  · intro h
    exact DeclsRun.of_pureRun hv h hw n
  · intro h
    have := (DeclsRun.pureRun hv h (by simp only [mkFEnv_env]) (by rw [mkFEnv_env]; exact hw)).1
    simpa only [mkFEnv_env] using this

/-! ## A whole file -/

/-- **The cached check accepts exactly what the specification accepts**, with the same environment, and
with a solution's environment or none. -/
theorem checkDeclsWith_iff {cfg : Config} (hv : cfg.mode = .verified) {pins : List NatOpPinSet}
    {ds : Array Declaration} {justify : Option Env} {env : Env} :
    checkDeclsWith cfg pins ds justify = .ok env ↔
      checkDeclsPureWith cfg.toCheckConfig pins ds.toList justify = .ok env := by
  rw [checkDeclsPureWith_ok, ← sideRecordsC_toList]
  constructor
  · intro h
    obtain ⟨n, fe, r, hrule, rfl⟩ := checkDecls_run cfg h
    exact ⟨(r.checkRun hv (solutionOfC_ofOption _ _) rfl EnvWF.empty).1, axiomRule_iff.mp hrule⟩
  · intro h
    have := checkDecls_of_run cfg
      (DeclsRun.of_checkRun hv (solutionOfC_ofOption _ _) h.1 EnvWF.empty 0) (axiomRule_iff.mpr h.2)
    rwa [mkFEnv_env] at this

/-- **The checker accepts exactly the files that its specification accepts**, with the same
environment. -/
theorem checkDecls_iff {cfg : Config} (hv : cfg.mode = .verified) {pins : List NatOpPinSet}
    {ds : Array Declaration} {env : Env} :
    checkDecls cfg pins ds = .ok env ↔
      checkDeclsPure cfg.toCheckConfig pins ds.toList = .ok env :=
  checkDeclsWith_iff hv

/-- **The comparison accepts exactly the challenges that its specification accepts**, with the same
environment, for any declarations of a solution. -/
theorem checkChallenge_iff {cfg : Config} (hv : cfg.mode = .verified) {pins : List NatOpPinSet}
    {dsS ds : Array Declaration} {env : Env} :
    checkChallenge cfg pins dsS ds = .ok env ↔
      checkChallengePure cfg.toCheckConfig pins dsS.toList ds.toList = .ok env :=
  checkDeclsWith_iff hv

end ConLeche.Cached
