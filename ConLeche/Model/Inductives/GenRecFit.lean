module

public import ConLeche.Model.Inductives.GenRecExtra
import ConLeche.Model.Inductives.GenClsSem

public section

/-!
# The generated rules' forward fit, on values (task NOTERM, L5 Gen bulk)

Rows of `RecRuleFit` (`Model/Env/Laws.lean`) at a new rule — the last conjunct of
`GenRows.rules` (`GenRecFinal.lean`); on values the fit is about the class the constructor's
application lands in.  `genRecRuleFitL` (`GenRecStageRun.lean`) assembles it from these and the
live-class rows there (`GenFit2DecL`, the converse of the decoding) and in `GenRunRows.lean`
(`GenBackL`, the converse of the family's split):

* `GenFit1` — the rule's parameters fit the constructor's parameter binders (the class live at
  the prefix, `LfpCtorReads`'s parameter clause at the class's parameters, which the rule's
  parameters are);
* `genSpineS_of` — `GenSpine` at a new recursor of a run.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Core

variable {Mc M' : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

/-- **The rule's parameters fit the constructor's parameter binders** (`GenFit1`), at every
fitting prefix. -/
@[expose] def GenFit1 (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (cv : ConstantVal)
    (rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
  ∀ (xs ps : List V), xs.length = rP →
    FitsS (teleS M φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsRead M φ cv cnP us rl xs ps →
    FitsS (teleS M φ ps.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ps

end Core

section Run

open ConLeche (TargetMajor BlockShape ClassGen ClassRead GenRecRun ClassGenScoped NestState
  consBlockRecsT mkFEnv)

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **`GenSpine` at a new recursor of a run**: its stored type's value telescope at every use is
the family's (`genTypeRows`), its prefix and major position the generator's
(`GenRecRun.prefix_eq`). -/
theorem genSpineS_of {Mc : Name → List Nat → V}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) {tys : Nat → Expr}
    (htys : ∀ c, c < out.length → tys c = (out.getD c default).1.type)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls Mc ψ R.g R.rd DB Dc mc cvc).Ok Mc out.length}
    {hCdef : ∀ ψ, (genCls Mc ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules)) :
    GenSpine (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
      (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) φ cv mI rP
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, -⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx]
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, -, -, -, hlpd, hres, -⟩ := ConLeche.classConstOk_inv hok0
  have hfresh := genRun_names_fresh R
  have hag : AgreeOn envC Mc (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS
      out pp) := agreeOn_recConsM hfresh
  have htc : tys c = t.1.type := by rw [htys c hc, List.getD_eq_getElem?_getD, ht]; rfl
  have hgty' : ConLeche.classGenRecTy R.g (genClsOf R.rd c) = some (tys c) := by
    rw [htc, hty]; exact hgty
  obtain ⟨s, hs, hsl⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hpl := genRun_pre_length R hg
  have hmot : genMotPos R.g (genClsOf R.rd c) < R.g.pre.length := by
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs, hpl]; exact Nat.add_lt_add_left hsl _
  have hresT : (tys c).constsResolve envC = true := by rw [htc]; exact hres
  obtain ⟨-, hTE, -⟩ := genTypeRows (hS := hS) hag hg hgty' hmot hresT
  have hmI' : pp.majorIdxAt c = genNT R.g R.rd c := hmI
  refine ⟨hmI', fun us hus => ⟨hrP, fun as => ?_⟩⟩
  have hT := (hTE (Level.assign t.1.levelParams (lv φ us))).fitsS_iff (as := as)
  simp only [teleS]
  rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hmI', ← htc]
  exact hT.symm

end Run

end ConLeche.Model
