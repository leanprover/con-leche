module

public import ConLeche.Model.Inductives.GenLic
public import ConLeche.Model.Cover
public import ConLeche.Model.Inductives.GenRunRowsMF
public import ConLeche.Model.Inductives.GenRunRows
public import ConLeche.Model.Inductives.GenRecFit

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT
  recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 2. The inputs -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The block install's records the generated stage reads** (one bundle, each field the
block install's or its coverage's): the block's datum against its member classes, a member
class's constructors, the large-elimination inputs, the class data's
ownership, the post-recursor environment's well-formedness. -/
structure GenBlockRecords
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : Prop where
  /-- the block's datum and its member classes (block install) -/
  link : GenBlockLink mC R.g R.rd out.length DB
  /-- a member class's constructors are its datum's (`genRun_nCtS`, `genRun_ctorId`) -/
  memCtors : GenMemCtors envC R.g R.rd out.length DB
  /-- the large-elimination criterion's inputs (`genLic_run`) -/
  licIn : GenLicIn R mC DB Dc mc cvc
  /-- the post-recursor environment is well formed (the block install) -/
  wf : ConLeche.EnvWF (consBlockRecsT pp 0 out envC)
  /-- the class data are owned records at the constructors' environment (`LfpOwn`: the
  install's coverage `LfpCover`) -/
  own : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c)

end Run

end ConLeche.Model
