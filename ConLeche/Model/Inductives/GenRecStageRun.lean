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

/-! ## 1. The fit with the class live -/

section Fit

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}

/-- **A fitting constructor application lands in a live class's former** (the converse of the
decoding, `TgtCls.dec_of_declared` at the declared fields): at the rule's parameters, its result
indices pinned to the recursor's, it is at a live class (its parameters fit), its indices fit
the class's index telescope and it lies in the class's former. -/
@[expose] def GenFit2DecL (env : Env) (M' : Name → List Nat → V)
    (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
  ∀ (xs ps : List V), xs.length = rP →
    FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsRead M' φ cv cnP us rl xs ps →
  ∀ (fs is : List V), fs.length = RecRule.nfields rl → is.length = mI - rP →
    FitsS (teleS M' φ (ps ++ fs).length (cvj.type.instantiateLevelParams cvj.levelParams usj))
      (ps ++ fs) →
    IotaIndexPin M' φ (cvj.type.instantiateLevelParams cvj.levelParams usj) (ps ++ fs).length
      (ps ++ fs) cnP mI rP (xs ++ is) →
    (Gm (Level.assign cv.levelParams (lv φ us))).C.Live xs c ∧
    FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).C.ids xs c) is ∧
      ctorApp M' φ rl usj (ps ++ fs) ∈ˢ
        appList (Mc (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).member
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c))
          (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)))
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c xs ++ is)

/-- **`RecRuleFit` at a live class**: the recursor fit by the split's converse (`GenBackL`) at
the decoding (`GenFit2DecL`). -/
theorem genRecRuleFitL {Gm : (Name → Nat) → GenFam V Mc K nT} {M' : Name → List Nat → V}
    {env : Env} {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat} {rl : RecRule}
    (hlev : RecRuleLevels env rl) (h1 : GenFit1 env M' φ cv rP rl)
    (hdec : GenFit2DecL env M' Gm φ cv mI rP rl c) (hback : GenBackL M' Gm φ cv mI rP c) :
    RecRuleFit env M' φ cv mI rP rl := by
  refine ⟨hlev, fun us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps => ⟨fun _ _ _ =>
    h1 us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps, fun fs is hfl hil hfit hpin =>
    ?_⟩⟩
  obtain ⟨hlive, his, hx⟩ := hdec us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps fs is
    hfl hil hfit hpin
  exact hback us hus xs is _ hxl hxs hlive his hx

end Fit

/-! ## 2. The inputs -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The block install's records the generated stage reads** (one bundle, each field the
block install's or its coverage's): the block's datum against its member classes, a member
class's constructors, the result indices, the large-elimination inputs, the class data's
ownership, the post-recursor environment's well-formedness. -/
structure GenBlockRecords
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : Prop where
  /-- the block's datum and its member classes (block install) -/
  link : GenBlockLink mC R.g R.rd out.length DB
  /-- a member class's constructors are its datum's (`genRun_nCtS`, `genRun_ctorId`) -/
  memCtors : GenMemCtors envC R.g R.rd out.length DB
  /-- a recorded block's result indices are its stored constructors' conclusion arguments
  (`LfpResIdx`, `GenDeclRun.lean`: the block install, to be added to `LfpCtorReads`) -/
  resIdx : ∀ D ∈ mC.lfpBlocks, LfpResIdx envC mC.M D
  /-- the large-elimination criterion's inputs (`genLic_run`) -/
  licIn : GenLicIn R mC DB Dc mc cvc
  /-- the post-recursor environment is well formed (the block install) -/
  wf : ConLeche.EnvWF (consBlockRecsT pp 0 out envC)
  /-- the class data are owned records at the constructors' environment (`LfpOwn`: the
  install's coverage `LfpCover`) -/
  own : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c)

end Run

end ConLeche.Model
