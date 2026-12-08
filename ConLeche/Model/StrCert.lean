module

public import ConLeche.Model.Capstone
public import ConLeche.Semantics.DeclRun

public section

/-! TEMPORARY STUB (task #657 WIP): replaced by the certificate proof. -/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Name)

universe w

theorem strValidS_of_certs {V : Type w} [SetTheory V] {env : Env} (m : EnvModel V env)
    (hoff : OffBase env m.M) (hrun : ConLeche.Semantics.StrCertRun env) :
    ∀ s : String, pt ∈ˢ SetTheory.app (m.M ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteLitVal m.M s.toUTF8) := by
  sorry

end ConLeche.Model
