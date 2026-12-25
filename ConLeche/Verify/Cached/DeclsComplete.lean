module

public import ConLeche.Cached.Decls
public import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.BridgeC
import ConLeche.Verify.CheckerF

public section

/-!
# The cached fold accepts the records exactly when the pure fold does

The cached fold (`DeclsRun`, `ConLeche/Cached/Decls.lean`) is the checker the binary runs; the pure
fold (`PureRun`, `ConLeche/Kernel/CheckDecl.lean`) is its specification.  `DeclsRun.pureRun`
(`PureRun.lean`) says that what the cached fold accepts, the pure one does; `DeclsRun.of_pureRun`
(there) and `checkDeclStepC_ok` (`BridgeC.lean`) are the converse: where the pure fold accepts,
the cached one does, record by record, from a fresh memo state at each.  Here the two are one
statement, for one record and for a list, at every configuration in the verified mode, with or
without `allowAxioms`, without a solution.
-/

namespace ConLeche.Cached

open ConLeche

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

end ConLeche.Cached
