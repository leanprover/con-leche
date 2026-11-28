module

public import ConLeche.Model.Inductives.GenRecExtra
import ConLeche.Model.Inductives.BlockReadS
import ConLeche.Model.Inductives.GenClsSem

public section

/-!
# The generated rules' forward fit, on values (task NOTERM, L5 Gen bulk)

`RecRuleFitS` (`Model/Env/LawsS.lean`) at a new rule — the last conjunct of `GenRowsS.rules`
(`GenRecFinal.lean`).  The old files (`GenRecFit`, `GenRecFit1`, `GenRecFit2`,
`GenRecFitBase`, now merged here) read the recursor's and the constructor's types through Term
readings (`blockRecTyAV`, `blockRecCtorTy`, `GenPs`, `GenLv`); on values the fit is about the
class the constructor's application lands in:

* `GenFit1S` — the rule's parameters fit the constructor's parameter binders (the old
  `GenFit1`: the class live at the prefix, `LfpCtorReadsS`'s parameter clause at the class's
  parameters, which the rule's parameters are);
* `GenFit2DecS` — a fitting constructor application at the rule's parameters, its result
  indices pinned to the recursor's, lies in the class's former at the class's parameters and
  those indices, the indices fitting the class's index telescope (the converse of the decoding,
  `TgtClsS.dec_of_declared` at the declared fields);
* `GenBackS` — the converse of the family's split: a fitting prefix, indices fitting the class's
  index telescope and a major in the class's former make a fitting recursor spine (the old
  `GenClsBack`);
* `GenMotLevS` — the stored type's motive level is the family's elimination level (model-free
  reading of `motiveLevel?` at the generated type);
* `genRecRuleFitS` — `RecRuleFitS` from these: the recursor fit by `GenBackS` at the decoding,
  the universe clause from the family's `Good` at the fitting spine (its motive clause, through
  `GenSpineS`'s body).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Core

variable {Mc M' : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFamS V Mc K nT}

/-- **The rule's parameters fit the constructor's parameter binders** (`GenFit1`), at every
fitting prefix. -/
@[expose] def GenFit1S (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (cv : ConstantVal)
    (rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
  ∀ (xs ps : List V), xs.length = rP →
    FitsS (teleS M φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsReadS M φ cv cnP us rl xs ps →
    FitsS (teleS M φ ps.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ps

/-- **A fitting constructor application lands in the class's former** at the class's
parameters and the pinned indices (the converse of the decoding). -/
@[expose] def GenFit2DecS (env : Env) (M' : Name → List Nat → V)
    (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
  ∀ (xs ps : List V), xs.length = rP →
    FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsReadS M' φ cv cnP us rl xs ps →
  ∀ (fs is : List V), fs.length = RecRule.nfields rl → is.length = mI - rP →
    FitsS (teleS M' φ (ps ++ fs).length (cvj.type.instantiateLevelParams cvj.levelParams usj))
      (ps ++ fs) →
    IotaIndexPinS M' φ (cvj.type.instantiateLevelParams cvj.levelParams usj) (ps ++ fs).length
      (ps ++ fs) cnP mI rP (xs ++ is) →
    let G := Gm (Level.assign cv.levelParams (lv φ us))
    FitsS (G.C.ids xs c) is ∧
      ctorApp M' φ rl usj (ps ++ fs) ∈ˢ
        appList (Mc ((G.C.D c).member (G.C.m c)) ((G.C.D c).lps.map (G.C.ψ c))) (G.C.ps c xs ++ is)

/-- **The converse of the family's split** (`GenClsBack`): a fitting prefix, indices fitting the
class's index telescope and a major in the class's former make a fitting recursor spine. -/
@[expose] def GenBackS (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFamS V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    let G := Gm (Level.assign cv.levelParams (lv φ us))
    ∀ (xs is : List V) (x : V), xs.length = rP →
      FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
      FitsS (G.C.ids xs c) is →
      x ∈ˢ appList (Mc ((G.C.D c).member (G.C.m c)) ((G.C.D c).lps.map (G.C.ψ c)))
        (G.C.ps c xs ++ is) →
      FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ is ++ [x])

/-- **The stored type's motive level is the family's elimination level.** -/
@[expose] def GenMotLevS (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (pre idx : List Expr) (rest body : Expr) (u : Level),
    (cv.type.instantiateLevelParams cv.levelParams us).stripPis rP = some (pre, rest) →
    rest.stripPis (mI - rP + 1) = some (idx, body) →
    ConLeche.motiveLevel? pre (mI - rP) body = some u →
    Level.eval φ u = (Gm (Level.assign cv.levelParams (lv φ us))).ℓ

/-- **The universe clause at a fitting recursor spine**: the recursor's body there is the
family's motive at the class's index tuple and the major, which `Good` (the family's split)
puts in the motive universe. -/
theorem genFit_univ (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat}
    (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c) {us : List Level}
    (hus : us.length = cv.levelParams.length) {xs is : List V} {x : V} (hxl : xs.length = rP)
    (hfit : FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
      (xs ++ is ++ [x])) :
    bodyS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us) (xs ++ is ++ [x]) ∈ˢ
      (univ (Gm (Level.assign cv.levelParams (lv φ us))).ℓ : V) := by
  obtain ⟨hrP, hT, hB⟩ := hsp.2 us hus
  have hfT := (hT _).mp hfit
  rw [hB _ hfT]
  obtain ⟨hgood, hl, his, hx⟩ := hS _ c hc (xs ++ is) x hfT
  have hxl' : xs.length = (Gm (Level.assign cv.levelParams (lv φ us))).rP := hrP ▸ hxl
  rw [List.take_left' hxl'] at hgood hl his hx
  rw [List.drop_left' hxl'] at his hx
  obtain ⟨hi, hxm⟩ := TgtClsS.split_of_former (Gm (Level.assign cv.levelParams (lv φ us))).ok hc hl his hx
  have h1 := hgood.1 c hc _ hi x hxm
  rw [GenFamS.F, TgtClsS.projList_tupOf (Gm (Level.assign cv.levelParams (lv φ us))).ok hc hl his] at h1
  have hB' : (Gm (Level.assign cv.levelParams (lv φ us))).B c (xs ++ is ++ [x]) = (Gm (Level.assign cv.levelParams (lv φ us))).mot xs c is x := by
    simp only [GenFamS.B, List.dropLast_concat, List.getLastD_concat, List.take_left' hxl',
      List.drop_left' hxl']
  rw [hB']; exact h1

/-- **`RecRuleFitS` at a new rule** from the class rows. -/
theorem genRecRuleFitS (hS : ∀ ψ, (Gm ψ).Split) {env : Env} {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} {rl : RecRule} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c)
    (hlev : RecRuleLevelsS env rl) (h1 : GenFit1S env M' φ cv rP rl)
    (hdec : GenFit2DecS env M' Gm φ cv mI rP rl c) (hback : GenBackS M' Gm φ cv mI rP c)
    (hmot : GenMotLevS Gm φ cv mI rP) :
    RecRuleFitS env M' φ cv mI rP rl := by
  refine ⟨hlev, fun us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps => ⟨fun _ _ _ =>
    h1 us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps, fun fs is hfl hil hfit hpin =>
    ?_⟩⟩
  obtain ⟨his, hx⟩ := hdec us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps fs is hfl hil
    hfit hpin
  have hR := hback us hus xs is _ hxl hxs his hx
  refine ⟨hR, fun pre idx rest body u h1' h2' h3' => ?_⟩
  rw [hmot us hus pre idx rest body u h1' h2' h3']
  exact genFit_univ hS hc hsp hus hxl hR

end Core

section Run

open ConLeche (TargetMajor BlockShape ClassGen ClassRead GenRecRun ClassGenScoped NestState
  consBlockRecsT mkFEnv)

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **`GenSpineS` at a new recursor of a run**: its stored type's value telescope and body at
every use are the family's (`genTypeRows`), its prefix and major position the generator's
(`GenRecRun.prefix_eq`). -/
theorem genSpineS_of {Mc : Name → List Nat → V}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) {tys : Nat → Expr}
    (htys : ∀ c, c < out.length → tys c = (out.getD c default).1.type)
    {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS Mc ψ R.g R.rd DB Dc mc cvc).Ok Mc out.length}
    {hS : ∀ ψ, (genGmS Mc R.g R.rd out.length tys DB Dc mc cvc hC ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules)) :
    GenSpineS (genRecMS Mc (genGmS Mc R.g R.rd out.length tys DB Dc mc cvc hC) hS out pp)
      (genGmS Mc R.g R.rd out.length tys DB Dc mc cvc hC) φ cv mI rP
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, -⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx]
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, -, -, -, hlpd, hres, -⟩ := ConLeche.classConstOk_inv hok0
  have hfresh := genRun_names_fresh R
  have hag : AgreeOn envC Mc (genRecMS Mc (genGmS Mc R.g R.rd out.length tys DB Dc mc cvc hC) hS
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
  obtain ⟨-, hTE, hB⟩ := genTypeRows (hS := hS) hag hg hgty' hmot hresT
  have hmI' : pp.majorIdxAt c = genNT R.g R.rd c := hmI
  refine ⟨hmI', fun us hus => ⟨hrP, fun as => ?_, fun as has => ?_⟩⟩
  · have hT := (hTE (Level.assign t.1.levelParams (lv φ us))).fitsS_iff (as := as)
    simp only [teleS]
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hmI', ← htc]
    exact hT.symm
  · simp only [bodyS]
    rw [piBody_instLevels, eval_instLevels_assign hus (piBody_allLevelParamsDefined _ hlpd)
      (pushList as ρ₀),
      hmI', ← htc]
    exact (hB _ as has).symm

end Run

end ConLeche.Model
