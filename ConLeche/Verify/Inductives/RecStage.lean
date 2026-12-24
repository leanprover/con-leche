module

import ConLeche.Verify.CheckerF
public import ConLeche.Kernel.Inductives.BlockInstall
public import ConLeche.Kernel.Inductives.RecCheck

public section

namespace ConLeche

/-- The rule-less recursors' index at the pure index is the pure one. -/
theorem consBlockRecsBareF_mkFEnv (p : BlockShape) :
    ∀ (m : Nat) (cvRas : List (ConstantVal × Nat)) (env : Env),
      consBlockRecsBareF p m cvRas (mkFEnv env) = mkFEnv (consBlockRecsBare p m cvRas env)
  | _, [], _ => rfl
  | m, (cvRa, nIdx) :: rest, env => by
    simp only [consBlockRecsBareF, consBlockRecsBare, push_mkFEnv]
    exact consBlockRecsBareF_mkFEnv p (m + 1) rest _

end ConLeche
