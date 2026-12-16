module

public import ConLeche.Model.Inductives.GenDeclRun
public import ConLeche.Model.Inductives.GenCallCrestRun
import ConLeche.Model.Inductives.GenClassNodes
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Verify.Inductives.GenRunFacts
import ConLeche.Verify.Inductives.GenRecCons
import ConLeche.Verify.EnvWF

public section

/-!
# The declared constructors resolve, and the class induction at a run (Gen bulk phase 3, H3)

* `genRun_declRnf` — `GenStageInputs.declRnf`: the generator's declared constructor types
  `x.tyD = instPisWith ds (targetCtorAt M ctor)` (`GenRecRun.ctor_decl`) resolve in `envC`, the
  annotations forgotten (`RNF`): the constructor is stored (a member's by `GenMemCtors`, an
  outside class's by its record `TgtOutCls.ctor_at`), so its type resolves (`EnvWF`), and so
  does its level instantiation; the parameters `ds` are the canonical parameters at a member
  class (free variables) and arguments of the stored recursor type's major domain at an outside
  one (`classConstOk`, `RNF.closeTelescope`, `RNF.mkAppN`); `RNF.instPisWith` closes.
* `genRun_ind` — the class induction `GenClassInd` (`GenStageInputs.pres`' consumer) at
  every block: at a block whose classes are all members by `genClsS_classInd_walk` (the
  positivity walk's reading of the declared fields, `GenWalkDomBlk`), at a block with an outside
  class by `genClassIndS_of_list`/`genNodeListS_of_calls` (the node lists,
  `GenNodeListBlk`, which carries the walk's fields' landing `GenNodeFieldLand`; the
  generated calls land by `genNodeCallsS_of_fields`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Resolution, annotations forgotten, under instantiation -/

theorem constsResolve_instantiate1_of {env : Env} {v : Expr}
    (hv : v.constsResolve env = true) :
    ∀ (e : Expr) (k : Nat), e.constsResolve env = true →
      (e.instantiate1 v k).constsResolve env = true := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.instantiate1, Expr.constsResolve]
  case bvar i =>
    split
    · exact hv
    · split <;> simp [Expr.constsResolve]

theorem RNF.instantiate1 {env : Env} {v e : Expr} (hv : RNF env v) (he : RNF env e) (k : Nat) :
    RNF env (e.instantiate1 v k) := by
  unfold RNF at *
  rw [eraseFVars_instantiate1]
  exact constsResolve_instantiate1_of hv _ k he

theorem RNF.instPisWith {env : Env} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, RNF env a) → RNF env e →
      ConLeche.instPisWith as e = some r → RNF env r
  | [], e, r, _, he, h => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, e, r, has, he, h => by
    match e, h with
    | .forallE t b, h =>
      have h' : ConLeche.instPisWith as (b.instantiate1 a) = some r := h
      have hb : RNF env b := by
        simp only [RNF, eraseFVars_forallE, Expr.constsResolve, Bool.and_eq_true] at he
        exact he.2
      exact RNF.instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (RNF.instantiate1 (has a List.mem_cons_self) hb 0) h'

/-! ## 2. `declRnf` -/

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The parameters of recursor `c`'s class resolve** (annotations forgotten): they are
arguments of the major domain of its stored type, which `classConstOk` resolved. -/
theorem genRun_ds_rnf
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {c : Nat} (hc : c < out.length) : ∀ d ∈ (genCi R.g R.rd c).ds, RNF envC d := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, hgty, -, -, hok, -⟩ := R.out_at hc
  have hcl : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  obtain ⟨-, -, -, -, -, hres, -⟩ := ConLeche.classConstOk_inv hok
  have hR : RNF envC gty := RNF.of_constsResolve hres
  unfold ConLeche.classGenRecTy at hgty
  obtain ⟨⟨ifs, maj⟩, hmaj, hgty⟩ := Option.bind_eq_some_iff.mp hgty
  simp only [Option.pure_def, Option.some.injEq] at hgty
  rw [← hgty] at hR
  have hRm : RNF envC maj :=
    (RNF.closeTelescope _ _ _ hR).1 maj (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨-, -, -, -, rfl⟩ := ConLeche.ClassGen.major_inv hmaj
  intro d hd
  rw [genCi, hcl] at hd
  exact ((RNF.mkAppN _ _).mp hRm).2 d (List.mem_append_left _ hd)

/-- **`GenStageInputs.declRnf`**: the generator's declared constructor types resolve in the
constructors' environment, the annotations forgotten. -/
theorem genRun_declRnf
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hM : GenMemCtors envC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) :
    ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      RNF envC (genCtorAt R.g R.rd c j).tyD := by
  intro c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hj]
    rfl
  obtain ⟨ctor, hctor, -, -, hD0⟩ := R.ctor_decl hx
  -- the constructor is stored, so its type resolves
  have hstored : ∃ nP nF iT, envC.find? ctor.1.name = some (.ctorInfo ctor.1 nP nF iT) := by
    cases hm : (genCi R.g R.rd c).member with
    | some t =>
      obtain ⟨-, nP, iT, hf⟩ := (hM c hc t hm).2 j ctor hctor
      exact ⟨nP, ctor.2, iT, hf⟩
    | none =>
      obtain ⟨hrec, -⟩ := O c hc hm
      obtain ⟨-, ⟨iT, hf⟩, -, -, -, -⟩ := hrec.ctor_at hctor
      exact ⟨_, _, iT, (ConLeche.Env.find?_name hf) ▸ hf⟩
  obtain ⟨nP, nF, iT, hf⟩ := hstored
  have hty : ctor.1.type.constsResolve envC = true :=
    (mC.wf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
  have hT0 : RNF envC (ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1) := by
    apply RNF.of_constsResolve
    unfold ConLeche.targetCtorAt
    split
    · exact hty
    · rw [ConLeche.Expr.constsResolve_instantiateLevelParams]; exact hty
  exact RNF.instPisWith (genRun_ds_rnf R hc) hT0 hD0

/-! ## 3. A plain block's field counts -/

/-- **A member class's declared field counts are its datum's.** -/
theorem genRun_nF_member
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (L : GenBlockLink mC R.g R.rd out.length DB)
    (hM : GenMemCtors envC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (ψ : Name → Nat) {c : Nat}
    (hc : c < out.length) (hms : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true)
    {j : Nat} (hj : j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c) :
    (genCtorAt R.g R.rd c j).nF = DB.nF ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j := by
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  obtain ⟨ctor, hctor, -, hnF, -⟩ := R.ctor_decl hx
  obtain ⟨t, hm⟩ : ∃ t, (genCi R.g R.rd c).member = some t := Option.isSome_iff_exists.mp hms
  obtain ⟨h1, -, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
    (mc := mc) (cvc := cvc) hms
  have hmt : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c = t := by
    rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
  simp only [TgtCls.nCt] at hj
  obtain ⟨ht, -⟩ := L.mem c hc t hm
  have hjD : j < DB.nctors t := by rw [h1, hmt] at hj; exact hj
  obtain ⟨cv, iT, hf, -⟩ := lfp_ctor_stored L.hD ht hjD
  obtain ⟨hnm, nP', iT', hf'⟩ := (hM c hc t hm).2 j ctor hctor
  rw [hnm] at hf
  rw [hf] at hf'
  obtain ⟨-, -, hnF', -⟩ : cv = ctor.1 ∧ DB.nP = nP' ∧ DB.nF t j = ctor.2 ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  rw [hmt, hnF, hnF']

/-! ## 4. The block-install premises of the class induction -/

/-- **The positivity walk reads the declared fields as the clause's field domains** at a block
whose classes are all members (the block install: the walk's soundness at the datum entry, the
walked normal form `x.tyN` of each declared field against the canonical crest; `GenWalkDom` at
every level assignment and every fitting prefix). -/
@[expose] def GenWalkDomBlk (mC : EnvModel V envC) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    Prop :=
  (∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true) →
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
    GenWalkDom (genCls mC.M ψ g rd DB Dc mc cvc) K DB ψ (fun xs => xs.take g.nP) g rd
      (genIhd mC.M ψ g rd) xs

/-- **The positivity walk's node lists** at a block with an outside class (the block install:
`checkBlockPositivity_derivM`'s derivation, `BlockPosRun`): at every level assignment and
fitting prefix, a positivity context, the block shape and formers the class match reads, and a
node list with its node facts, the frame tie, the coverage of the live outside classes
(`nodeListFactsS_of`, `nodeFrameTieS_of`, `nodeListCoverS_of_reached` reduce these to the walk's
records), an owner map `own` (one designated owner per hole: the node list's parent pointers),
the derived nodes' monotonicity below their true valuations at the holes' arities and at the
valuations placing their keys (`NodeMonoTy`: the accessibility of the nodes' frame derivations),
the true valuation placing the live derived nodes' keys and the landing of the walk's fields at the
admissible frames of `own` (`GenNodeFieldLand`: the walk's soundness at its recorded normal
forms). -/
@[expose] def GenNodeListBlk (mC : EnvModel V envC) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∃ (ctx : ConLeche.NestCtx) (p : BlockShape) (formerTys : List Expr)
      (ns : List ConLeche.PosTree) (own : Nat → Nat → Nat × Nat),
      NodeListFacts mC ctx ns ∧
      NodeFrameTie envC mC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K ∧
      NodeListCover envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns xs K ∧
      (∀ b, 0 < b → b < ns.length + 1 → nlLive mC ctx DB g.nP ns ψ xs b →
        NodeMonoTy mC ctx DB g.nP ns ψ xs b) ∧
      (∀ b, 0 < b → b < ns.length + 1 → nlLive mC ctx DB g.nP ns ψ xs b →
        NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) (nlVal mC ctx ns ψ xs b)) ∧
      GenNodeFieldLand mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs

/-! ## 5. The class induction at a run -/

/-- **THE CLASS INDUCTION AT A RUN** (`GenClassInd`, the `pres` field's consumer): at a block
whose classes are all members from the walk's field reading (`genClsS_classInd_walk`), at a
block with an outside class from the walk's node lists and their calls' landing
(`genClassIndS_of_list`). -/
theorem genRun_ind
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hg : ConLeche.ClassGenScoped R.g) (L : GenBlockLink mC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtors envC R.g R.rd out.length DB) (hmaj : GenMajNames R.g)
    {ex : List Name} (hcov : LfpCover mC ex)
    (hsel : ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
      Dc c = lfpSel mC DB (R.g.cls.getD (genClsOf R.rd c) default).ind)
    (hW : GenWalkDomBlk mC R.g R.rd out.length DB Dc mc cvc)
    (hN : GenNodeListBlk mC R.g R.rd out.length DB Dc mc cvc) :
    GenClassInd mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef := by
  have hnd := genCtorNamesS_of R hmaj
  by_cases hall : ∀ c, c < out.length →
      (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true
  · intro ψ xs hxs
    exact genClsS_classInd_walk (hC ψ) hall
      (fun c hc j hj => genRuleRunS_of_run R hnd hc (genRun_nCtS R mC hM O ψ c hc j hj)
        (genRun_idxLen R mC.wf hg hnd c hc j (genRun_nCtS R mC hM O ψ c hc j hj)))
      (fun c hc j hj => genRun_nF_member R mC L hM O ψ hc (hall c hc) hj)
      hxs.length_eq (hW hall ψ xs hxs)
  · refine genClassIndS_of_list hcov L.hD (fun c hc hm => (O c hc hm).1) hsel
      (genNodeListS_of_calls hcov L.hD (fun c hc hm => (O c hc hm).1) hsel fun ψ xs hxs => ?_)
    obtain ⟨ctx, p, formerTys, ns, own, hF, hfrT, hcover, hmono, htv, hland⟩ :=
      hN ψ xs hxs
    exact ⟨ctx, p, formerTys, ns, own, hF, hmono, htv, genNodeCallsS_of_fields hland, hfrT,
      hcover⟩

end ConLeche.Model
