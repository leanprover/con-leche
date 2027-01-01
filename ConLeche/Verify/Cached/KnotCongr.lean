module

public import ConLeche.Cached.IndPass

public section

/-!
# The knot reads the index only through `find?` and `findTable?`

The cached core only ever asks an `FEnv` questions through
`FEnv.find?` and, at a `.proj` node, `FEnv.findTable?`: every guard,
every stored-constant read and every rule lookup below goes through
those two functions.  This
file proves it, one congruence lemma per `fe`-taking function of
`ConLeche/Kernel/FEnv.lean` and `ConLeche/Cached/*` reachable from the
knot's bodies, bottom-up, landing on `knotI_congr`.

The consumer is the record's job (`ConLeche/Verify/Cached/ViewCongr.lean`): a job checks a record
at a view of the stream's index whose lookups are the fold's index's, so `knotI_congr` says they
run the *same* core.

**Why this is `Verify/Cached`, not `Cached`.**  The driver (`ConLeche/Driver/*`) carries the proof
that the jobs passing is an accept of the fold, and that proof rests on this congruence; the driver
may import `Verify/*` (maintainer's ruling, 2026-10-08), so the file sits where a proof about kernel
functions that needs no model belongs.  It imports only the cached checker — nothing from the theory — and opens a plain
`public section` (it defines nothing for anyone to unfold).
-/

namespace ConLeche.Cached

variable {mode : CheckMode} {eager : Bool} {fe₁ fe₂ : FEnv}

/-! ## The table component (task #362)

A table push touches the table map alone, a constant push the
constant index alone: what the congruences below read off a push. -/

/-- A table install answers its structure's name in the raw table
lookup, and leaves every other raw lookup alone. -/
theorem FEnv.rawTable?_pushTable (fe : FEnv) (t : ProjTable) (T : Name) :
    (fe.pushTable t).rawTable? T = if t.structName = T then some t else fe.rawTable? T := by
  simp only [FEnv.rawTable?, FEnv.pushTable, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases hT : t.structName = T <;> simp [hT]
theorem FEnv.rawTable?_push (fe : FEnv) (ci : ConstantInfo) :
    (fe.push ci).rawTable? = fe.rawTable? := rfl

theorem FEnv.rawTable?_pushAll :
    ∀ (L : List ConstantInfo) (fe : FEnv), (FEnv.pushAll L fe).rawTable? = fe.rawTable?
  | [], _ => rfl
  | ci :: L, fe => (FEnv.rawTable?_pushAll L (fe.push ci)).trans (FEnv.rawTable?_push fe ci)

/-! ## The environment-index guards (`ConLeche/Kernel/FEnv.lean`) -/

/-- `FEnv.findProj?` reads `fe` only through `findTable?`. -/
theorem findProj?_congr (_hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    fe₁.findProj? = fe₂.findProj? := by
  funext T i; unfold FEnv.findProj?; simp only [htb]

theorem strTableOkF_congr (htb : fe₁.findTable? = fe₂.findTable?) :
    strTableOkF fe₁ = strTableOkF fe₂ := by
  unfold strTableOkF FEnv.findProj?; simp only [htb]

/-- The old string-literal rule's guard (task #662) reads `find?` and `String`'s table. -/
theorem ofListOnF_congr (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?) :
    ofListOnF fe₁ = ofListOnF fe₂ := by
  unfold ofListOnF; rw [strTableOkF_congr htb, hfe]

theorem strOfListExpandF_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) : strOfListExpandF fe₁ = strOfListExpandF fe₂ := by
  funext a b; unfold strOfListExpandF; rw [ofListOnF_congr hfe htb]

theorem byteTableOkF_congr (htb : fe₁.findTable? = fe₂.findTable?) :
    byteTableOkF fe₁ = byteTableOkF fe₂ := by
  unfold byteTableOkF FEnv.findProj?; simp only [htb]

/-- `litProjF?` reads `fe` only through `find?` and `findTable?`. -/
theorem litProjF?_congr (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?) :
    litProjF? fe₁ = litProjF? fe₂ := by
  funext sn i c; unfold litProjF?
  simp only [FEnv.strLit_congr hfe, strTableOkF_congr htb, byteTableOkF_congr htb, hfe]

/-! ## The cached guards and stored-constant reads
(`ConLeche/Cached/StateC.lean`) -/


/-- `headHintC` reads `fe` only through `find?`. -/
theorem headHintC_congr (hfe : fe₁.find? = fe₂.find?) :
    headHintC fe₁ = headHintC fe₂ := by
  funext e; unfold headHintC; simp only [hfe]

/-- `unfoldableHeadC` reads `fe` only through `find?`. -/
theorem unfoldableHeadC_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldableHeadC fe₁ = unfoldableHeadC fe₂ := by
  funext e; unfold unfoldableHeadC; simp only [hfe]

/-- `etaCtorShapeC` reads `fe` only through `find?`. -/
theorem etaCtorShapeC_congr (hfe : fe₁.find? = fe₂.find?) :
    etaCtorShapeC fe₁ = etaCtorShapeC fe₂ := by
  funext e; unfold etaCtorShapeC; simp only [hfe]

/-- `ctorTargetC` reads `fe` only through `find?`. -/
theorem ctorTargetC_congr (hfe : fe₁.find? = fe₂.find?) :
    ctorTargetC fe₁ = ctorTargetC fe₂ := by
  funext e; unfold ctorTargetC; simp only [hfe]

/-- `ctorTargetForC` reads `fe` only through `find?`. -/
theorem ctorTargetForC_congr (hfe : fe₁.find? = fe₂.find?) :
    ctorTargetForC fe₁ = ctorTargetForC fe₂ := by
  funext eager o e; unfold ctorTargetForC; simp only [ctorTargetC_congr hfe]

/-- `ctorHeadAgainstC` reads `fe` only through `find?`. -/
theorem ctorHeadAgainstC_congr (hfe : fe₁.find? = fe₂.find?) :
    ctorHeadAgainstC fe₁ = ctorHeadAgainstC fe₂ := by
  funext c w; unfold ctorHeadAgainstC; simp only [hfe]

/-- `constTyAtM` reads `fe` only through `find?`. -/
theorem constTyAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    constTyAtM fe₁ = constTyAtM fe₂ := by
  funext nI n us; unfold constTyAtM; simp only [hfe]

/-- `constValAtM` reads `fe` only through `find?`. -/
theorem constValAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    constValAtM fe₁ = constValAtM fe₂ := by
  funext nI n us; unfold constValAtM; simp only [hfe]

/-- `constBodyAtM` reads `fe` only through `find?`. -/
theorem constBodyAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    constBodyAtM fe₁ = constBodyAtM fe₂ := by
  funext n us j; unfold constBodyAtM; simp only [hfe]

/-- `ruleBodyAtM` reads `fe` only through `find?`. -/
theorem ruleBodyAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    ruleBodyAtM fe₁ = ruleBodyAtM fe₂ := by
  funext cI jI c j us; unfold ruleBodyAtM; simp only [hfe]

/-- The walk's plain descent reads `fe` only through `find?`. -/
theorem constsResolveFP_congr (hfe : fe₁.find? = fe₂.find?) : ∀ e : Expr,
    constsResolveFP fe₁ e = constsResolveFP fe₂ e := by
  intro e
  induction e with
  | bvar i => rw [constsResolveFP, constsResolveFP]
  | sort u => rw [constsResolveFP, constsResolveFP]
  | lit l => cases l <;> simp only [constsResolveFP, hfe]
  | const n us => simp only [constsResolveFP, hfe]
  | fvar idx ty iht => simp only [constsResolveFP, iht]
  | app f a ihf iha => simp only [constsResolveFP, ihf, iha]
  | lam ty body iht ihb => simp only [constsResolveFP, iht, ihb]
  | forallE ty body iht ihb => simp only [constsResolveFP, iht, ihb]
  | letE ty val body iht ihv ihb => simp only [constsResolveFP, iht, ihv, ihb]
  | proj sn i sub ih => simp only [constsResolveFP, hfe, ih]

/-- `constsResolveFC` reads `fe` only through `find?`. -/
theorem constsResolveFC_congr (hfe : fe₁.find? = fe₂.find?) :
    constsResolveFC fe₁ = constsResolveFC fe₂ := by
  funext e
  unfold constsResolveFC
  rw [Expr.resBool_eq, Expr.resBool_eq]
  exact constsResolveFP_congr hfe e

/-! ## The core's readers (`ConLeche/Cached/CoreC.lean`)

Each body takes the entry points as a record, so its congruence is at one record on both sides:
`simp only [f_congr hfe htb]` rewrites a call site inside a larger body.  A body that reads no index
takes none.  The loops and the knot are least fixed points of equal functionals.
-/

/-- `unfoldDefinitionI` reads `fe` only through `find?`. -/
theorem unfoldDefinitionI_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldDefinitionI fe₁ = unfoldDefinitionI fe₂ := by
  funext opn e; unfold unfoldDefinitionI; simp only [hfe, constValAtM_congr hfe, constBodyAtM_congr hfe]

/-- `specRuleBodyM` reads `fe` only through `find?`. -/
theorem specRuleBodyM_congr (hfe : fe₁.find? = fe₂.find?) :
    specRuleBodyM fe₁ = specRuleBodyM fe₂ := by
  funext i sr rl; unfold specRuleBodyM; simp only [ruleBodyAtM_congr hfe]

/-- `refuseBigMajorM` reads `fe` only through `find?`. -/
theorem refuseBigMajorM_congr (hfe : fe₁.find? = fe₂.find?) :
    refuseBigMajorM fe₁ = refuseBigMajorM fe₂ := by
  funext e; unfold refuseBigMajorM; simp only [FEnv.natLit_congr hfe]

/-- `litToCtorIfNatI` reads `fe` only through `find?`. -/
theorem litToCtorIfNatI_congr (hfe : fe₁.find? = fe₂.find?) :
    litToCtorIfNatI fe₁ = litToCtorIfNatI fe₂ := by
  funext e; unfold litToCtorIfNatI; simp only [refuseBigMajorM_congr hfe, FEnv.natLit_congr hfe]

/-- `projCertAtF` reads `fe` only through `find?`. -/
theorem projCertAtF_congr (hfe : fe₁.find? = fe₂.find?) :
    projCertAtF fe₁ = projCertAtF fe₂ := by
  funext verified c args; unfold projCertAtF projCertF
  simp only [hfe]

/-- `etaCtorPartialC` reads `fe` only through `find?` and `findTable?`. -/
theorem etaCtorPartialC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    etaCtorPartialC fe₁ = etaCtorPartialC fe₂ := by
  funext e; unfold etaCtorPartialC; simp only [hfe, htb]

/-- `unitLikeShapeF` reads `fe` only through `find?` and `findTable?`. -/
theorem unitLikeShapeF_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    unitLikeShapeF fe₁ = unitLikeShapeF fe₂ := by
  funext w; unfold unitLikeShapeF; simp only [hfe, htb]

/-- `ctorViewC` reads `fe` only through `find?`. -/
theorem ctorViewC_congr (hfe : fe₁.find? = fe₂.find?) :
    ctorViewC fe₁ = ctorViewC fe₂ := by
  funext e; unfold ctorViewC; simp only [hfe]

/-- `headNormalisedFirst` reads `fe` only through `find?` and `findTable?`. -/
theorem headNormalisedFirst_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    headNormalisedFirst fe₁ = headNormalisedFirst fe₂ := by
  funext rules; unfold headNormalisedFirst; simp only [hfe, htb]

/-- `SpecRec.natVar` reads `fe` only through `find?` and `findTable?`. -/
theorem specNatVar_congr (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?)
    (sr : SpecRec) : sr.natVar fe₁ = sr.natVar fe₂ := by
  funext rl; unfold SpecRec.natVar; rw [headNormalisedFirst_congr hfe htb]

section Bodies

variable {r : CoreFnsC}

/-- `isWhnfAnswer` reads `fe` only through `find?`. -/
theorem isWhnfAnswer_congr (hfe : fe₁.find? = fe₂.find?) :
    isWhnfAnswer fe₁ = isWhnfAnswer fe₂ := by
  funext e; unfold isWhnfAnswer; simp only [hfe]

/-- `whnfArgI` reads `fe` only through `find?`. -/
theorem whnfArgI_congr (hfe : fe₁.find? = fe₂.find?) :
    whnfArgI fe₁ r = whnfArgI fe₂ r := by
  funext at' d e; rw [whnfArgI.eq_def, whnfArgI.eq_def]
  simp only [isWhnfAnswer_congr hfe]

/-- `reduceNatI` reads `fe` only through `find?`. -/
theorem reduceNatI_congr (hfe : fe₁.find? = fe₂.find?) :
    reduceNatI fe₁ r = reduceNatI fe₂ r := by
  funext at' depth e; rw [reduceNatI.eq_def, reduceNatI.eq_def]
  simp only [FEnv.natLit_congr hfe, whnfArgI_congr hfe, hfe]

/-- `propIrrelI` reads `fe` only through `find?` and `findTable?`. -/
theorem propIrrelI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    propIrrelI fe₁ r = propIrrelI fe₂ r := by
  funext depth a b; rw [propIrrelI.eq_def, propIrrelI.eq_def]; simp only [hfe, htb]

/-- `structEtaCertWithI` reads `fe` only through `find?` and `findTable?`. -/
theorem structEtaCertWithI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    structEtaCertWithI fe₁ r = structEtaCertWithI fe₂ r := by
  funext depth a b wtb; rw [structEtaCertWithI.eq_def, structEtaCertWithI.eq_def]
  simp only [hfe, htb]

/-- `structEtaFullI` reads `fe` only through `find?` and `findTable?`. -/
theorem structEtaFullI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    structEtaFullI fe₁ r = structEtaFullI fe₂ r := by
  funext depth a b; rw [structEtaFullI.eq_def, structEtaFullI.eq_def]
  simp only [etaCtorShapeC_congr hfe, structEtaCertWithI_congr hfe htb]

/-- `structEtaExpandI` reads `fe` only through `find?` and `findTable?`. -/
theorem structEtaExpandI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    structEtaExpandI fe₁ r = structEtaExpandI fe₂ r := by
  funext k
  induction k with
  | zero =>
    funext depth a b t; rw [structEtaExpandI.eq_def, structEtaExpandI.eq_def]
    simp only [structEtaFullI_congr hfe htb]
  | succ k ih =>
    funext depth a b t; rw [structEtaExpandI.eq_def, structEtaExpandI.eq_def]
    cases t <;> simp only [ih]

/-- `structEtaCertI` reads `fe` only through `find?` and `findTable?`. -/
theorem structEtaCertI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    structEtaCertI fe₁ r = structEtaCertI fe₂ r := by
  funext depth a b; rw [structEtaCertI.eq_def, structEtaCertI.eq_def]
  simp only [etaCtorShapeC_congr hfe, etaCtorPartialC_congr hfe htb,
    structEtaFullI_congr hfe htb, structEtaExpandI_congr hfe htb]

/-- `unitLikeLoopI` reads `fe` only through `find?` and `findTable?`: by
induction on the loop's fuel, through the structure test and its field
loop at the fuel below. -/
theorem unitLikeLoopI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    unitLikeLoopI fe₁ r = unitLikeLoopI fe₂ r := by
  funext f
  induction f with
  | zero => funext depth t; rw [unitLikeLoopI.eq_def, unitLikeLoopI.eq_def]
  | succ f ih =>
    have hS : unitLikeStructI fe₁ r = unitLikeStructI fe₂ r := by
      funext ul depth w; rw [unitLikeStructI.eq_def, unitLikeStructI.eq_def]
      simp only [unitLikeShapeF_congr hfe htb]
    funext depth t; rw [unitLikeLoopI.eq_def, unitLikeLoopI.eq_def]
    simp only [ih, hS]

/-- `structUnitCertI` reads `fe` only through `find?` and `findTable?`. -/
theorem structUnitCertI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    structUnitCertI fe₁ r = structUnitCertI fe₂ r := by
  funext depth a b; rw [structUnitCertI.eq_def, structUnitCertI.eq_def]
  simp only [unitLikeLoopI_congr hfe htb]

/-- `majorToCtorI` reads `fe` only through `find?` and `findTable?`. -/
theorem majorToCtorI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    majorToCtorI mode fe₁ r = majorToCtorI mode fe₂ r := by
  funext depth recName isK rules major; rw [majorToCtorI.eq_def, majorToCtorI.eq_def]
  simp only [ctorViewC_congr hfe, hfe, htb]

/-- `majorIsProofI` reads `fe` only through `find?` and `findTable?`. -/
theorem majorIsProofI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    majorIsProofI fe₁ r = majorIsProofI fe₂ r := by
  funext depth rules m; rw [majorIsProofI.eq_def, majorIsProofI.eq_def]
  simp only [hfe, htb]

/-- `prepareMajorI` reads `fe` only through `find?` and `findTable?`. -/
theorem prepareMajorI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    prepareMajorI mode fe₁ r = prepareMajorI mode fe₂ r := by
  funext depth recName isK rules major; rw [prepareMajorI.eq_def, prepareMajorI.eq_def]
  simp only [majorToCtorI_congr hfe htb, litToCtorIfNatI_congr hfe,
    majorIsProofI_congr hfe htb]

/-- `rescueInLoopI` reads `fe` only through `find?` and `findTable?`. -/
theorem rescueInLoopI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    rescueInLoopI mode fe₁ r = rescueInLoopI mode fe₂ r := by
  funext depth recName isK rules major; rw [rescueInLoopI.eq_def, rescueInLoopI.eq_def]
  simp only [majorToCtorI_congr hfe htb]

/-- `prepareInLoopI` reads `fe` only through `find?` and `findTable?`. -/
theorem prepareInLoopI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    prepareInLoopI mode fe₁ r = prepareInLoopI mode fe₂ r := by
  funext depth recName isK rules major; rw [prepareInLoopI.eq_def, prepareInLoopI.eq_def]
  simp only [rescueInLoopI_congr hfe htb, litToCtorIfNatI_congr hfe, ctorViewC_congr hfe,
    majorIsProofI_congr hfe htb, headNormalisedFirst_congr hfe htb, isWhnfAnswer_congr hfe]

/-- `iotaRecI` reads `fe` only through `find?` and `findTable?`. -/
theorem iotaRecI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    iotaRecI mode fe₁ r = iotaRecI mode fe₂ r := by
  funext depth c us cv mI rP isK rules e args; rw [iotaRecI.eq_def, iotaRecI.eq_def]
  simp only [hfe, prepareMajorI_congr hfe htb,
    constTyAtM_congr hfe, ruleBodyAtM_congr hfe]

/-- `iotaRecAtI` reads `fe` only through `find?` and `findTable?`. -/
theorem iotaRecAtI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    iotaRecAtI mode fe₁ r = iotaRecAtI mode fe₂ r := by
  funext depth e; rw [iotaRecAtI.eq_def, iotaRecAtI.eq_def]
  simp only [hfe, iotaRecI_congr hfe htb]

/-- `iotaInLoopI` reads `fe` only through `find?` and `findTable?`. -/
theorem iotaInLoopI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    iotaInLoopI mode fe₁ r = iotaInLoopI mode fe₂ r := by
  funext depth c us cv mI rP isK rules e args; rw [iotaInLoopI.eq_def, iotaInLoopI.eq_def]
  simp only [hfe, prepareInLoopI_congr hfe htb, iotaRecAtI_congr hfe htb, ruleBodyAtM_congr hfe]

/-- `iotaAtI` reads `fe` only through `find?` and `findTable?`. -/
theorem iotaAtI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    iotaAtI mode fe₁ r = iotaAtI mode fe₂ r := by
  funext at' depth c us cv mI rP isK rules e args; rw [iotaAtI.eq_def, iotaAtI.eq_def]
  simp only [iotaInLoopI_congr hfe htb, iotaRecI_congr hfe htb]

/-- `normBodyI` reads `fe` only through `find?`. -/
theorem normBodyI_congr (hfe : fe₁.find? = fe₂.find?) :
    normBodyI fe₁ r = normBodyI fe₂ r := by
  funext depth v body; rw [normBodyI.eq_def, normBodyI.eq_def]; simp only [hfe]

/-- `normUnderLamsI` reads `fe` only through `find?`. -/
theorem normUnderLamsI_congr (hfe : fe₁.find? = fe₂.find?) :
    normUnderLamsI fe₁ r = normUnderLamsI fe₂ r := by
  funext depth v n ex e
  induction n generalizing ex e with
  | zero =>
    induction ex generalizing v e with
    | zero => rw [normUnderLamsI.eq_def, normUnderLamsI.eq_def]
    | succ ex ih =>
      rw [normUnderLamsI.eq_def, normUnderLamsI.eq_def]; cases e <;> simp only [normBodyI_congr hfe, ih]
  | succ n ih =>
    rw [normUnderLamsI.eq_def, normUnderLamsI.eq_def]; cases e <;> simp only [ih]

/-- `normRuleI` reads `fe` only through `find?`. -/
theorem normRuleI_congr (hfe : fe₁.find? = fe₂.find?) :
    normRuleI fe₁ r = normRuleI fe₂ r := by
  funext depth key v n body; rw [normRuleI.eq_def, normRuleI.eq_def]
  simp only [normBodyI_congr hfe, normUnderLamsI_congr hfe]

/-- `specRuleRootI` reads `fe` only through `find?` and `findTable?`. -/
theorem specRuleRootI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    specRuleRootI fe₁ r = specRuleRootI fe₂ r := by
  funext depth i sr rl ex; rw [specRuleRootI.eq_def, specRuleRootI.eq_def]
  simp only [specRuleBodyM_congr hfe, normRuleI_congr hfe, specNatVar_congr hfe htb]

/-- `normSpecRuleI` reads `fe` only through `find?` and `findTable?`. -/
theorem normSpecRuleI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    normSpecRuleI fe₁ r = normSpecRuleI fe₂ r := by
  funext depth i sr rl ex; rw [normSpecRuleI.eq_def, normSpecRuleI.eq_def]
  simp only [specRuleRootI_congr hfe htb, normRuleI_congr hfe, specNatVar_congr hfe htb]

/-- `specRuleI` reads `fe` only through `find?` and `findTable?`. -/
theorem specRuleI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    specRuleI fe₁ r = specRuleI fe₂ r := by
  funext depth i sr rl ex; rw [specRuleI.eq_def, specRuleI.eq_def]
  simp only [normSpecRuleI_congr hfe htb, specRuleBodyM_congr hfe]

/-- `loopRuleI` reads `fe` only through `find?` and `findTable?`. -/
theorem loopRuleI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    loopRuleI mode fe₁ r = loopRuleI mode fe₂ r := by
  funext depth sr major; rw [loopRuleI.eq_def, loopRuleI.eq_def]
  simp only [prepareInLoopI_congr hfe htb, refuseBigMajorM_congr hfe, ruleAtAnswer,
    FEnv.natLit_congr hfe]

/-- `specIotaI` reads `fe` only through `find?` and `findTable?`. -/
theorem specIotaI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    specIotaI mode fe₁ r = specIotaI mode fe₂ r := by
  funext depth i args; rw [specIotaI.eq_def, specIotaI.eq_def]
  simp only [loopRuleI_congr hfe htb, specRuleI_congr hfe htb]

/-- `specStepI` reads `fe` only through `find?` and `findTable?`. -/
theorem specStepI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    specStepI mode fe₁ r = specStepI mode fe₂ r := by
  funext depth e; rw [specStepI.eq_def, specStepI.eq_def]; simp only [specIotaI_congr hfe htb]

/-- `loopIotaI` reads `fe` only through `find?` and `findTable?`. -/
theorem loopIotaI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    loopIotaI mode fe₁ r = loopIotaI mode fe₂ r := by
  funext depth c us cv mI rP isK rules e pn args; rw [loopIotaI.eq_def, loopIotaI.eq_def]
  simp only [hfe, specIotaI_congr hfe htb]

/-- `markRuleI` reads `fe` only through `find?`. -/
theorem markRuleI_congr (hfe : fe₁.find? = fe₂.find?) :
    markRuleI fe₁ r = markRuleI fe₂ r := by
  funext depth i k body ex; rw [markRuleI.eq_def, markRuleI.eq_def]
  simp only [normRuleI_congr hfe]

/-- `unfoldMarkI` reads `fe` only through `find?`. -/
theorem unfoldMarkI_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldMarkI fe₁ r = unfoldMarkI fe₂ r := by
  funext depth i opn args; rw [unfoldMarkI.eq_def, unfoldMarkI.eq_def]
  simp only [markRuleI_congr hfe]

/-- `unfoldLoopI` reads `fe` only through `find?`. -/
theorem unfoldLoopI_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldLoopI fe₁ r = unfoldLoopI fe₂ r := by
  funext depth body e; rw [unfoldLoopI.eq_def, unfoldLoopI.eq_def]
  simp only [unfoldMarkI_congr hfe, unfoldDefinitionI_congr hfe]

/-- `recEtaTeleI` reads `fe` only through `find?` and `findTable?`. -/
theorem recEtaTeleI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    recEtaTeleI mode fe₁ r = recEtaTeleI mode fe₂ r := by
  funext k
  induction k with
  | zero =>
    funext depth f T; rw [recEtaTeleI.eq_def, recEtaTeleI.eq_def]
    simp only [iotaRecAtI_congr hfe htb]
  | succ k ih =>
    funext depth f T; rw [recEtaTeleI.eq_def, recEtaTeleI.eq_def]
    simp only [ih]

/-- `recEtaPartialC` reads `fe` only through `find?`. -/
theorem recEtaPartialC_congr (hfe : fe₁.find? = fe₂.find?) :
    recEtaPartialC fe₁ = recEtaPartialC fe₂ := by
  funext e; unfold recEtaPartialC; simp only [hfe]

/-- `recEtaCertI` reads `fe` only through `find?` and `findTable?`. -/
theorem recEtaCertI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    recEtaCertI mode fe₁ r = recEtaCertI mode fe₂ r := by
  funext depth a b; rw [recEtaCertI.eq_def, recEtaCertI.eq_def]
  simp only [recEtaPartialC_congr hfe, recEtaTeleI_congr hfe htb]

/-- `stuckIrrelI` reads `fe` only through `find?` and `findTable?`. -/
theorem stuckIrrelI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    stuckIrrelI mode fe₁ r = stuckIrrelI mode fe₂ r := by
  funext depth a b; rw [stuckIrrelI.eq_def, stuckIrrelI.eq_def]
  simp only [recEtaCertI_congr hfe htb, structEtaCertI_congr hfe htb,
    structUnitCertI_congr hfe htb]

/-- `reduceProjCoreF` reads `fe` only through `find?` and `findTable?`. -/
theorem reduceProjCoreF_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    reduceProjCoreF fe₁ = reduceProjCoreF fe₂ := by
  funext v sn i c; unfold reduceProjCoreF
  simp only [litProjF?_congr hfe htb, findProj?_congr hfe htb, projCertAtF_congr hfe]

/-- `whnfAppI` reads `fe` only through `find?` and `findTable?`. -/
theorem whnfAppI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?)
    (depth : Nat) :
    whnfAppI mode fe₁ r depth = whnfAppI mode fe₂ r depth := by
  funext at' opn v args i
  obtain ⟨n, hn⟩ : ∃ n, n = args.size - i := ⟨_, rfl⟩
  induction n generalizing v i with
  | zero =>
    rw [whnfAppI.eq_def, whnfAppI.eq_def, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    rw [whnfAppI.eq_def, whnfAppI.eq_def]
    by_cases hi : i < args.size
    · rw [dite_eq_left hi, dite_eq_left hi]
      cases v <;> simp only [hfe,
        loopIotaI_congr hfe htb,
        iotaAtI_congr hfe htb, ih _ (i + 1) (by omega)]
    · rw [dite_eq_right hi, dite_eq_right hi]

/-- `keepMajorI` reads `fe` only through `find?` and `findTable?`. -/
theorem keepMajorI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    keepMajorI fe₁ r = keepMajorI fe₂ r := by
  funext depth isK rules pos h args e; rw [keepMajorI.eq_def, keepMajorI.eq_def]
  simp only [ctorViewC_congr hfe, headNormalisedFirst_congr hfe htb]

/-- `whnfStuckI` reads `fe` only through `find?` and `findTable?`. -/
theorem whnfStuckI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    whnfStuckI mode fe₁ r = whnfStuckI mode fe₂ r := by
  funext depth at' hd e; rw [whnfStuckI.eq_def, whnfStuckI.eq_def]
  simp only [hfe, loopIotaI_congr hfe htb, specStepI_congr hfe htb, iotaAtI_congr hfe htb,
    keepMajorI_congr hfe htb]

/-- `ctorField?` reads `fe` only through `find?` and `findTable?`. -/
theorem ctorField?_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) : ctorField? fe₁ = ctorField? fe₂ := by
  funext verified sn i e; rw [ctorField?.eq_def, ctorField?.eq_def]
  simp only [reduceProjCoreF_congr hfe htb]

/-- `resolveProjsM` reads `fe` only through `find?` and `findTable?`. -/
theorem resolveProjsM_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) : resolveProjsM fe₁ = resolveProjsM fe₂ := by
  funext verified e ps
  have hc : ∀ sn i e, ctorField? fe₁ verified sn i e = ctorField? fe₂ verified sn i e := fun _ _ _ => by
    rw [ctorField?_congr hfe htb]
  induction e, ps using resolveProjsM.induct fe₁ verified with
  | case1 sn j b ps ih => rw [resolveProjsM.eq_1, resolveProjsM.eq_1, ih]
  | case2 e he => rw [resolveProjsM.eq_2 _ _ _ he, resolveProjsM.eq_2 _ _ _ he]
  | case3 e sn j ps he ih =>
    rw [resolveProjsM.eq_3 _ _ _ _ _ _ he, resolveProjsM.eq_3 _ _ _ _ _ _ he]
    congr 1; funext o
    split
    · rfl
    split <;> split <;> simp_all

/-- `resolveProjM` reads `fe` only through `find?` and `findTable?`. -/
theorem resolveProjM_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) : resolveProjM fe₁ = resolveProjM fe₂ := by
  funext verified sn j b; rw [resolveProjM.eq_def, resolveProjM.eq_def, resolveProjsM_congr hfe htb]

/-- `projInLoopI` reads `fe` only through `find?` and `findTable?`. -/
theorem projInLoopI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    projInLoopI mode fe₁ r = projInLoopI mode fe₂ r := by
  funext depth sn i pe; rw [projInLoopI.eq_def, projInLoopI.eq_def]
  simp only [reduceProjCoreF_congr hfe htb, isWhnfAnswer_congr hfe,
    resolveProjM_congr hfe htb]

/-- `whnfCoreStepI` reads `fe` only through `find?` and `findTable?`. -/
theorem whnfCoreStepI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    whnfCoreStepI mode fe₁ r = whnfCoreStepI mode fe₂ r := by
  funext at' depth hd e; rw [whnfCoreStepI.eq_def, whnfCoreStepI.eq_def]
  simp only [whnfAppI_congr hfe htb, whnfStuckI_congr hfe htb,
    reduceProjCoreF_congr hfe htb, projInLoopI_congr hfe htb, resolveHeadM.eq_def,
    resolveProjM_congr hfe htb]

/-- `whnfCoreLoopI` reads `fe` only through `find?` and `findTable?`. -/
theorem whnfCoreLoopI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    whnfCoreLoopI mode fe₁ r = whnfCoreLoopI mode fe₂ r := by
  delta whnfCoreLoopI
  simp only [whnfCoreStepI_congr hfe htb]

/-- `whnfCoreBodyI` reads `fe` only through `find?` and `findTable?`. -/
theorem whnfCoreBodyI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    whnfCoreBodyI mode fe₁ r = whnfCoreBodyI mode fe₂ r := by
  funext at' depth e; rw [whnfCoreBodyI.eq_def, whnfCoreBodyI.eq_def]
  simp only [whnfCoreLoopI_congr hfe htb]

/-- `whnfLoopI` reads `fe` only through `find?`. -/
theorem whnfLoopI_congr (hfe : fe₁.find? = fe₂.find?) :
    whnfLoopI fe₁ r = whnfLoopI fe₂ r := by
  delta whnfLoopI
  simp only [reduceNatI_congr hfe, unfoldLoopI_congr hfe, unfoldDefinitionI_congr hfe]

/-- `whnfRuleLoopI` reads `fe` only through `find?`. -/
theorem whnfRuleLoopI_congr (hfe : fe₁.find? = fe₂.find?) :
    whnfRuleLoopI fe₁ r = whnfRuleLoopI fe₂ r := by
  delta whnfRuleLoopI
  simp only [unfoldLoopI_congr hfe]

/-- `whnfBodyI` reads `fe` only through `find?`. -/
theorem whnfBodyI_congr (hfe : fe₁.find? = fe₂.find?) :
    whnfBodyI fe₁ r = whnfBodyI fe₂ r := by
  funext at' depth e; rw [whnfBodyI.eq_def, whnfBodyI.eq_def]; simp only [whnfLoopI_congr hfe]

/-- `whnfEnterI` reads `fe` only through `find?`. -/
theorem whnfEnterI_congr (hfe : fe₁.find? = fe₂.find?) :
    whnfEnterI fe₁ r = whnfEnterI fe₂ r := by
  funext d e; rw [whnfEnterI.eq_def, whnfEnterI.eq_def]; simp only [whnfBodyI_congr hfe]

/-- `whnfTopI` reads `fe` only through `find?`. -/
theorem whnfTopI_congr (hfe : fe₁.find? = fe₂.find?) :
    whnfTopI fe₁ r = whnfTopI fe₂ r := by
  funext d e; rw [whnfTopI.eq_def, whnfTopI.eq_def]
  simp only [whnfEnterI_congr hfe, whnfBodyI_congr hfe, isWhnfAnswer_congr hfe]

/-- `checkProjGuardI` reads `fe` only through `find?`. -/
theorem checkProjGuardI_congr (hfe : fe₁.find? = fe₂.find?) :
    checkProjGuardI fe₁ r = checkProjGuardI fe₂ r := by
  have hprows : checkProjRowsI fe₁ r = checkProjRowsI fe₂ r := by
    funext entry us guardSort; rw [checkProjRowsI.eq_def, checkProjRowsI.eq_def]
    simp only [hfe, constTyAtM_congr hfe]
  funext entry us; rw [checkProjGuardI.eq_def, checkProjGuardI.eq_def]
  simp only [hfe, hprows]

/-- `inferBodyI` reads `fe` only through `find?` and `findTable?`. -/
theorem inferBodyI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    inferBodyI fe₁ r = inferBodyI fe₂ r := by
  funext io depth e; rw [inferBodyI.eq_def, inferBodyI.eq_def]
  simp only [hfe, FEnv.natLit_congr hfe, FEnv.strLit_congr hfe, strTableOkF_congr htb,
    byteTableOkF_congr htb, constTyAtM_congr hfe, findProj?_congr hfe htb, htb,
    checkProjGuardI_congr hfe]

/-- `inferBodyIOI` reads `fe` only through `find?` and `findTable?`. -/
theorem inferBodyIOI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    inferBodyIOI fe₁ r = inferBodyIOI fe₂ r := by
  funext depth e; rw [inferBodyIOI.eq_def, inferBodyIOI.eq_def]
  simp only [inferBodyI_congr hfe htb]

/-- `lazyDeltaStepI` reads `fe` only through `find?` and `findTable?`. -/
theorem lazyDeltaStepI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    lazyDeltaStepI mode fe₁ r = lazyDeltaStepI mode fe₂ r := by
  funext depth a b; rw [lazyDeltaStepI.eq_def, lazyDeltaStepI.eq_def]
  simp only [unfoldableHeadC_congr hfe, unfoldDefinitionI_congr hfe,
    headHintC_congr hfe, strOfListExpandF_congr hfe htb]

/-- `lazyDeltaReductionI` reads `fe` only through `find?` and `findTable?`. -/
theorem lazyDeltaReductionI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    lazyDeltaReductionI mode fe₁ eager r = lazyDeltaReductionI mode fe₂ eager r := by
  delta lazyDeltaReductionI
  simp only [reduceNatI_congr hfe, lazyDeltaStepI_congr hfe htb]

/-- `lazyDeltaProjReductionI` reads `fe` only through `find?` and `findTable?`. -/
theorem lazyDeltaProjReductionI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    lazyDeltaProjReductionI mode fe₁ r = lazyDeltaProjReductionI mode fe₂ r := by
  delta lazyDeltaProjReductionI
  simp only [lazyDeltaStepI_congr hfe htb, reduceProjCoreF_congr hfe htb]

/-- `defeqStuckI` reads `fe` only through `find?` and `findTable?`. -/
theorem defeqStuckI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    defeqStuckI mode fe₁ r = defeqStuckI mode fe₂ r := by
  funext depth a b; rw [defeqStuckI.eq_def, defeqStuckI.eq_def]
  simp only [stuckIrrelI_congr hfe htb]

/-- `defeqLazyI` reads `fe` only through `find?` and `findTable?`. -/
theorem defeqLazyI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    defeqLazyI mode fe₁ eager r = defeqLazyI mode fe₂ eager r := by
  have hpp : defeqProjPairI mode fe₁ r = defeqProjPairI mode fe₂ r := by
    funext depth a b; rw [defeqProjPairI.eq_def, defeqProjPairI.eq_def]
    simp only [lazyDeltaProjReductionI_congr hfe htb]
  funext depth a b; rw [defeqLazyI.eq_def, defeqLazyI.eq_def]
  simp only [propIrrelI_congr hfe htb,
    lazyDeltaReductionI_congr hfe htb, hpp, defeqStuckI_congr hfe htb]

/-- `defeqBodyI` reads `fe` only through `find?` and `findTable?`. -/
theorem defeqBodyI_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    defeqBodyI mode fe₁ eager r = defeqBodyI mode fe₂ eager r := by
  funext depth a b; rw [defeqBodyI.eq_def, defeqBodyI.eq_def]
  simp only [ctorTargetForC_congr hfe, ctorHeadAgainstC_congr hfe, defeqLazyI_congr hfe htb]

end Bodies

/-! ## The knot, and the operation records built on it -/

/-- **The knot reads the index only through `find?` and `findTable?`**:
its entry points, at every tower. -/
theorem knotI_congr (hfe : fe₁.find? = fe₂.find?) (htb : fe₁.findTable? = fe₂.findTable?) :
    whnfCoreI mode fe₁ = whnfCoreI mode fe₂ ∧ whnfI mode fe₁ = whnfI mode fe₂ ∧
      inferI mode fe₁ = inferI mode fe₂ ∧ defeqI mode fe₁ = defeqI mode fe₂ ∧
      cachedFns mode fe₁ = cachedFns mode fe₂ := by
  -- the knots are the least fixed points of equal bodies
  have h : whnfCoreI mode fe₁ = whnfCoreI mode fe₂ ∧ whnfI mode fe₁ = whnfI mode fe₂ ∧
      whnfInI mode fe₁ = whnfInI mode fe₂ ∧ whnfRuleI mode fe₁ = whnfRuleI mode fe₂ ∧
      inferI mode fe₁ = inferI mode fe₂ ∧ defeqI mode fe₁ = defeqI mode fe₂ ∧
      defeqEI mode fe₁ = defeqEI mode fe₂ := by
    delta whnfCoreI whnfI whnfInI whnfRuleI inferI defeqI defeqEI
    delta whnfCoreI.mutual
    simp only [whnfCoreBodyI_congr hfe htb, whnfTopI_congr hfe, whnfBodyI_congr hfe,
      whnfRuleLoopI_congr hfe, inferBodyI_congr hfe htb, inferBodyIOI_congr hfe htb, defeqBodyI_congr hfe htb, and_self]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨h₁, h₂, h₅, h₆, ?_⟩
  funext eager
  simp only [cachedFns, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- `opSIxC` reads `fe` only through `find?` and `findTable?`. -/
theorem opSIxC_congr (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    opSIxC mode fe₁ = opSIxC mode fe₂ := by
  funext d i; unfold opSIxC; simp only [knotI_congr hfe htb]

end ConLeche.Cached
