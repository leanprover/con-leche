module

public import ConLeche.Model.IsModelBridge
import ConLeche.Model.Copies

public section

/-!
# A constant holds at other level-parameter names (task #619; task NOTERM, L6c)

`ModelOf` reads a constant's level parameters positionally (`Level.assign`), so a constant
whose statement (and, for a definition, value) is a stored constant's at other names of its level
parameters (`RenamedAs`: as many, neither list with a repeat) holds wherever the stored one does
(`modelOf_renamed`): the renamed term at the new names' assignment is the stored one at the stored
names' assignment of the same values (`Model.eval_instLevels_rename`), and the stored constant's
laws hold in every model agreeing with the environment model on the stored names
(`eval_congr_M`, the stored terms resolve by `EnvWF`).

`isModel_of_agree`: the bridge (`isModel_of_envModelS_eqReads`) at such a model, where it reads
`Eq` as equality.
-/

namespace ConLeche

open SetTheory ConLeche.SetModel ConLeche.Sem

universe w

variable {V : Type w} [SetTheory V]

/-- **A constant holds where a stored constant it renames holds** (see the module docstring). -/
theorem modelOf_renamed {env : Env} (m : Model.EnvModelS V env)
    {model : Name → List Nat → V} (hag : AgreeOn env m.M model)
    {ci c : ConstantInfo} (hf : env.find? c.name = some ci)
    (hr : RenamedAs ci c) : ModelOf model c := by
  obtain ⟨hks, hps, hlen, hname, hty, hdef, hrec, -⟩ := hr
  obtain ⟨-, hdefd, hcr, -, hdv, -⟩ := m.wf.consts ci (Env.find?_mem hf)
  intro vals hl
  have hval : model c.name vals = m.M c.name vals := (congrFun (hag c.name (by rw [hf]; rfl)) _).symm
  have hren : ∀ e : Expr, e.allLevelParamsDefined ci.toConstantVal.levelParams = true →
      e.constsResolve env = true →
      Expr.eval model (Level.assign c.toConstantVal.levelParams vals) σ₀ ρ₀
        (e.instantiateLevelParams ci.toConstantVal.levelParams
          (c.toConstantVal.levelParams.map Level.param))
        = Expr.eval m.M (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀ e := by
    intro e hd hres
    rw [Model.eval_instLevels_rename hps hlen hd]
    exact (eval_congr_M hag ρ₀ hres).symm
  refine ⟨?_, ?_⟩
  · have hm := (m.const_ty c.name ci hf vals (hl.trans hlen.symm)).2
    show model c.name vals ∈ˢ Expr.eval model _ σ₀ ρ₀ c.toConstantVal.type
    rw [hval, hty, hren _ hdefd hcr]
    exact hm
  · cases c with
    | defnInfo cv value hint =>
      obtain ⟨cv', v', rfl, hv⟩ := hdef cv value hint rfl
      obtain ⟨-, hvd, hvr, -⟩ := hdv cv' v' hint rfl
      show model cv.name vals = Expr.eval model (Level.assign cv.levelParams vals) σ₀ ρ₀ value
      rw [hv]
      exact hval.trans ((m.defn _ cv' v' hint hf vals).1.trans (hren v' hvd hvr).symm)
    | recInfo cv mI rP isK rules => exact absurd rfl (hrec cv mI rP isK rules)
    | _ => trivial

/-- **The bridge at a model agreeing with an environment model on the stored names**, reading
`Eq` as equality: the input's records hold there. -/
theorem isModel_of_agree {R : ConstantInfo → Prop} {env : Env} (m : Model.EnvModelS V env)
    (hrec : RecordsStored R env) {model : Name → List Nat → V} (hag : AgreeOn env m.M model)
    (heq : EqReads model) : IsModel V model R :=
  isModel_of_envModelS_eqReads
    (m.agree hag (m.laws.agree m.wf hag) fun D hD =>
      Model.LfpOkS.transport m.wf hag (fun _ _ hf _ => hf) (m.lfp_ok D hD))
    heq hrec

end ConLeche
