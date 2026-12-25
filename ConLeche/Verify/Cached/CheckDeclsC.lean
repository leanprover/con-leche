module

public import ConLeche.Verify.Cached.PureRun
public import ConLeche.Kernel.CheckDecls
import ConLeche.Verify.CheckDecls
import ConLeche.Verify.Cached.AxiomRuleC
import ConLeche.Semantics.DeclWF

/-!
# What the binary's check accepts, the specification accepts

`checkDeclsWith_pure`, from its three parts: the declarations checked are the same
(`sideRecordsC_toList`), the run over them is one of the specification (`DeclsRun.checkRun`), and the
axioms' check has the same answer (`axiomRule_iff`).
-/

public section

namespace ConLeche.Cached

open ConLeche.Semantics

variable {pins : List NatOpPinSet}

/-- **What the binary's check accepts, the specification accepts**, with the same environment and with
a solution or none.  Everything the theorems say of an accept is said of the specification's. -/
theorem checkDeclsWith_pure {cfg : Config} (hv : cfg.mode = .verified) {ds : Array Declaration}
    {justify : Option Env} {env : Env} (h : checkDeclsWith cfg pins ds justify = .ok env) :
    checkDeclsPureWith cfg.toCheckConfig pins ds.toList justify = .ok env := by
  obtain ⟨n, fe, r, hrule, rfl⟩ := checkDecls_run cfg h
  rw [checkDeclsPureWith_ok, ← sideRecordsC_toList]
  exact ⟨(r.checkRun hv (solutionOfC_ofOption _ _) rfl EnvWF.empty).1, axiomRule_iff.mp hrule⟩

/-- `checkDeclsWith_pure`, without a solution. -/
theorem checkDecls_pure {cfg : Config} (hv : cfg.mode = .verified) {ds : Array Declaration}
    {env : Env} (h : checkDecls cfg pins ds = .ok env) :
    checkDeclsPure cfg.toCheckConfig pins ds.toList = .ok env :=
  checkDeclsWith_pure hv h

/-- `checkDeclsWith_pure`, of the comparison. -/
theorem checkChallenge_pure {cfg : Config} (hv : cfg.mode = .verified) {dsS ds : Array Declaration}
    {env : Env} (h : checkChallenge cfg pins dsS ds = .ok env) :
    checkChallengePure cfg.toCheckConfig pins dsS.toList ds.toList = .ok env :=
  checkDeclsWith_pure hv h

end ConLeche.Cached
