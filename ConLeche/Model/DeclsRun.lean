module

import ConLeche.Cached.Decls
public import ConLeche.Model.Fold
public import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.BridgeC

public section

/-!
# The model along the fold's run

An accepting run of the fold (`DeclsRun`, `ConLeche/Cached/Decls.lean`) from a canonical index whose
environment carries the model carries the model to its end: at each position the model supplies the
well-formedness of the environment the bridge from the executable core takes, the record's check is a
pure `checkDecl` run (`checkDeclStepC_run`), and `declStepS_check` carries the model across it —
given the inductive tier's contract (`IndTier`, `Model/Fold.lean`), until the uniform install is
ported (task NOTERM).

The set theory is a hypothesis although the conclusions of the fold's letters
(`ConLeche/Verify/Cached/MainC.lean`) do not mention it: the model is what supplies that
well-formedness.
-/

namespace ConLeche.Cached

open ConLeche ConLeche.Semantics ConLeche.Model

universe w
variable {V : Type w} [SetTheory V]
variable {pins : List NatOpPinSet}

/-- **One record, with the model**: its check, from a canonical index whose environment carries the
model, leaves the model on the environment it produces and *is* a pure `checkDecl` run. -/
theorem checkDeclStepC_model (hind : IndTier V) {fe fe₁ : FEnv} {pd : Declaration}
    {s s₁ : CState}
    (hfe : fe = mkFEnv fe.env) (hm : FoldInv V fe.env) (hres : CSOKF s)
    (h : checkDeclStepC .verified false pins fe pd s = .ok (fe₁, s₁)) :
    FoldInv V fe₁.env ∧ fe₁ = mkFEnv fe₁.env ∧ CSOKF s₁ ∧
      checkDecl .verified (pureOps .verified) pins fe.env pd = .ok fe₁.env := by
  obtain ⟨m⟩ := hm.nonempty
  have henv : EnvWF fe.env := m.wf
  rw [hfe] at h
  obtain ⟨hres₁, hcanon, hF⟩ := checkDeclStepC_run henv hres h
  exact ⟨declStepS_check hind hm hF, hcanon, hres₁, hF⟩

/-- **The model along the run.** -/
theorem declsRun_model {cfg : Config} (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    (hind : IndTier V) {ds : List Declaration} {p q : Nat × FEnv}
    (hrun : DeclsRun cfg pins none ds p q) :
    p.2 = mkFEnv p.2.env → FoldInv V p.2.env → FoldInv V q.2.env := by
  induction hrun with
  | nil p => exact fun _ hm => hm
  | @cons pd ds p p₁ q hstep rest ih =>
    intro hfe hm
    obtain ⟨fe₁, s₁, rfl, hstepC⟩ := declStep_ok hstep
    rw [hv, ha] at hstepC
    obtain ⟨hm₁, hfe₁, -⟩ := checkDeclStepC_model hind hfe hm (CSOKF.fresh _) hstepC
    exact ih hfe₁ hm₁

end ConLeche.Cached
