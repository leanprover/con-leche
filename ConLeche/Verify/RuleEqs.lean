module

public import ConLeche.Kernel.Inductives.IotaRead

@[expose] public section

/-!
# The ι equations an environment stores

Every stored recursor rule's ι equation, read through the rule's constructor (`iotaEq`), and the
list of them (`ruleEqs`).  The bridge to the public statement (`Model/IsModelBridge.lean`) shows
each one holds in an environment model: its two sides have one value at every fit of its binders
(`Model.ruleEq_sides`, `Model/RuleEqsSound.lean`).
-/

namespace ConLeche

/-- **A stored recursor rule's ι equation** (`iotaEqAt`, `ConLeche/Kernel/Inductives/IotaRead.lean`), at the
constructor record the environment stores under the rule's constructor name. -/
def iotaEq (find? : Name → Option ConstantInfo) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) : Option IotaEqn := do
  let .ctorInfo cvj cnP _ _ ← find? rl.ctor | none
  iotaEqAt cvj cnP cv mI rP rl

/-- **The ι equations of an environment**: every stored recursor rule's `iotaEq` (the quotient
eliminators' among them: `Quot.lift` and `Quot.ind` are stored recursors with one rule each),
the recursor read through its name. -/
def ruleEqs (env : Env) : List IotaEqn :=
  env.consts.flatMap fun c => match env.find? c.name with
    | some (.recInfo cv mI rP _ rules) => rules.filterMap (iotaEq env.find? cv mI rP)
    | _ => []

end ConLeche
