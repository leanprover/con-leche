module

public import ConLeche.Model.Inductives.RuleEntry
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.PropWhen
import ConLeche.Verify.EnvWF
import ConLeche.Verify.InferLemmas
import ConLeche.Model.Env.CanonCrest
import ConLeche.SetModel.PiTeleSort
import ConLeche.Semantics.EvalGen

public section

/-!
# The firing laws of the stored rules

`Stored.fireLaw` proves `RecRuleLaw` for every stored rule in the recursors' model: the
install proof (`blockInstall`) needs it for the environment laws.  Its parts: the right-hand
side and the nested pins are well denoted (`RuleAt.instantiate`, `Stored.rulePin`); the ι
equation (`Stored.fired`), once the constructor application decodes as the rule's branch
(`RuleEntry.firingBranch`); the clauses of `RecRuleExtra`, where a K-like rule fires at every
major (`Stored.kRule`), a major of a class outside `Prop` is not the point
(`RuleEntry.nonpoint`, clause (S)), a constructor application can be restated at the comparand
levels and the class's parameters (`RuleEntry.reapply`, (T)), the point decodes only to the
point (`RuleEntry.point`, (P)) and the compared index pin is the full one (`RuleEntry.promote`,
(U)); and the forward typing of `RecRuleFit` (`RuleEntry.firstFit`, `RuleEntry.forward`).
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {M N : Name → List Nat → V} {ψ φ : Name → Nat} {us vs : List Level}
  {xs ps fs ys : List V} {q : I.RuleAt r rl} {cv : ConstantVal} {np : Nat}

section

open RuleEntry

variable (e : RuleEntry lim q M N ψ us (xs.take r.rP) cv np)
  (sound : (I.algebra M (lv ψ us) (xs.take r.rP)).Sound)

/-- A constructor application fitting the constructor's type is the datum's encoding of its
fields. -/
theorem RuleEntry.asInj (ly : ys.length = np + rl.nfields) (levels : lv ψ vs = e.D.lps.map φ)
    (fit : FitsS (teleS N ψ ys.length (cv.type.instantiateLevelParams cv.levelParams vs)) ys) :
    ctorApp N ψ rl vs ys = e.D.inj φ e.t q.j (ys.drop np) := by
  have len : (ys.take np).length = np := by rw [List.length_take]; omega
  have parts := e.fit (fs := ys.drop np) levels len
  rw [List.take_append_drop, ← ly] at parts
  have ⟨hp, hf⟩ := parts.mp fit
  have eq := e.ctor levels hp hf
  rw [List.take_append_drop] at eq
  exact eq

/-- A valid major's indices fit the datum's index telescope at the class's parameters, and the
major is the point exactly when the class's sort is `Prop`. -/
theorem RuleEntry.actualFit {x : V}
    (valid : (I.algebra M (lv ψ us) (xs.take r.rP)).Valid ⟨q.c, xs.drop r.rP, x⟩)
    (sound : (I.algebra M (lv ψ us) (xs.take r.rP)).Sound) :
    FitsS (e.D.ids e.t e.φ (actual q M ψ us xs)) (xs.drop r.rP) ∧
      (x = pt ↔ e.D.w e.φ = 0) := by
  have ⟨j, fs, hj, hf, indices, eq⟩ := e.invert sound valid
  refine ⟨indices.symm ▸ e.indexFit hj hf, ?_⟩
  rw [eq]
  exact ⟨fun h => Classical.byContradiction fun ne => e.ok.1.injNePt _ ne _ _ _ h,
    fun hz => e.ok.1.mkZero _ hz _ _ _⟩

include e sound

/-- **(P)**: at a major that is the point, the constructor application is the point too. -/
theorem RuleEntry.point {x : V} (ly : ys.length = np + rl.nfields) (levels : lv ψ vs = e.D.lps.map e.φ)
    (fit : FitsS (teleS N ψ ys.length (cv.type.instantiateLevelParams cv.levelParams vs)) ys)
    (valid : (I.algebra M (lv ψ us) (xs.take r.rP)).Valid ⟨q.c, xs.drop r.rP, x⟩)
    (eq : x = pt) : ctorApp N ψ rl vs ys = pt := by
  rw [e.asInj ly levels fit]
  exact e.ok.1.mkZero _ ((e.actualFit valid sound).2.mp eq) _ _ _

/-- **(U)**: at a constructor application that is the point, the compared index pin is the full
index pin. -/
theorem RuleEntry.promote (lx : xs.length = r.mI) (ly : ys.length = np + rl.nfields)
    (hv : vs.length = cv.levelParams.length) (levels : lv ψ vs = e.D.lps.map e.φ)
    (fit : FitsS (teleS N ψ ys.length (cv.type.instantiateLevelParams cv.levelParams vs)) ys)
    (params : ParamsAgree N ψ r.cvR us {rl with fire := recFire I.p r} vs xs ys np r.mI r.rP)
    (valid : (I.algebra M (lv ψ us) (xs.take r.rP)).Valid
      ⟨q.c, xs.drop r.rP, ctorApp N ψ rl vs ys⟩)
    (eq : ctorApp N ψ rl vs ys = pt)
    (pin : IotaIndexPinC N ψ (cv.type.instantiateLevelParams cv.levelParams vs)
      ys.length ys np r.mI r.rP xs) :
    IotaIndexPin N ψ (cv.type.instantiateLevelParams cv.levelParams vs) ys.length ys np r.mI r.rP xs := by
  have ⟨split, hf⟩ := e.atPoint lx ly hv levels fit params eq
  have idx := (e.actualFit valid sound).1
  refine promotePin ?_ (e.ok.1.idxOk _ _ e.params _ e.bound).teleTy (e.indexFit e.hj hf) idx lx pin
  conv => lhs; rw [ly, split]
  exact e.readTarget levels hf

/-- **The fired major decodes as the rule's branch**: a valid major that is the constructor
applied to `ys` decodes as branch `q.j` with the fields `ys.drop np`. -/
theorem RuleEntry.firingBranch (lx : xs.length = r.mI) (ly : ys.length = np + rl.nfields)
    (hv : vs.length = cv.levelParams.length) (levels : lv ψ vs = e.D.lps.map e.φ)
    (fit : FitsS (teleS N ψ ys.length (cv.type.instantiateLevelParams cv.levelParams vs)) ys)
    (params : ParamsAgree N ψ r.cvR us {rl with fire := recFire I.p r} vs xs ys np r.mI r.rP)
    (valid : (I.algebra M (lv ψ us) (xs.take r.rP)).Valid
      ⟨q.c, xs.drop r.rP, ctorApp N ψ rl vs ys⟩)
    (pin : ctorApp N ψ rl vs ys = pt → IotaIndexPin N ψ
      (cv.type.instantiateLevelParams cv.levelParams vs) ys.length ys np r.mI r.rP xs) :
    I.Branch M (lv ψ us) (xs.take r.rP) ⟨q.c, xs.drop r.rP, ctorApp N ψ rl vs ys⟩
      q.j (ys.drop np) := by
  have value := e.asInj ly levels fit
  by_cases eq : ctorApp N ψ rl vs ys = pt
  · have ⟨split, hf⟩ := e.atPoint lx ly hv levels fit params eq
    refine e.toSelected.branch.mpr ⟨e.hj, hf, Eq.symm ?_, value⟩
    have len := (e.actualFit valid sound).1.length_eq
    rw [List.length_drop, lx] at len
    refine iotaIndexPin_eq_drop ?_ ((e.indexFit e.hj hf).length_eq.trans len.symm) lx (pin eq)
    conv => lhs; rw [ly, split]
    exact e.readTarget levels hf
  rw [value] at eq valid ⊢
  exact e.recover e.hj (by rw [List.length_drop, ly, e.arity]; omega) sound valid eq

end

section

open RuleEntry

variable (e : RuleEntry lim q M N ψ us (xs.take r.rP) cv np)

/-- The constructor's level values at `vs`, by the datum's level parameters. -/
theorem RuleEntry.assignment (hv : vs.length = cv.levelParams.length) :
    lv ψ vs = e.D.lps.map (Level.substFn ψ cv.levelParams vs) := by
  have ⟨_, _, hf, nd⟩ := e.own.lvlNodup _ e.t.isLt
  have ⟨_, _, hf', lp, _⟩ := e.ok.2.2.1 _ e.t.isLt
  rw [hf, Option.some.injEq, ConstantInfo.indInfo.injEq] at hf'
  rw [← hf'.1] at lp
  rw [lp, ← e.lps] at nd
  rw [← e.lps, substFn_map_params ψ nd hv]

include e in
/-- **(S)**: when the constructor's family is never `Prop` at the comparand levels (`FamNZ`), no
valid major is the point. -/
theorem RuleEntry.nonpoint (S : I.Stored) (wf : EnvWF I.headEnv)
    (sound : (I.algebra M (lv ψ us) (xs.take r.rP)).Sound)
    (nz : FamNZ env₂ N ψ cv (cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us))
    {x : V} (valid : (I.algebra M (lv ψ us) (xs.take r.rP)).Valid ⟨q.c, xs.drop r.rP, x⟩) :
    x ≠ pt := by
  intro eq
  have ⟨fit, zero⟩ := e.actualFit valid sound
  have hw := zero.mp eq
  let cmp := cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us
  have ⟨u, caps, fam, len, nz⟩ := nz
  have ⟨_, found⟩ := e.found
  have ⟨_, _, _, _, h, _, _, strip, _⟩ := e.own.ctorConcl _ e.t.isLt _ e.hj
  rw [found, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h
  rw [← h.1, ← h.2.1, ← h.2.2.1] at strip
  have ⟨former, caps', stored, levels, arity, _, read, ext⟩ := e.ok.2.2.1 _ e.t.isLt
  simp only [ctorTypeFamily, piResult_getAppFn_of_stripPis _ strip, ctorFamily, stored] at fam
  have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj fam)
  subst former caps'
  let φ := Level.substFn ψ u.levelParams cmp
  have vals : lv ψ cmp = e.D.lps.map e.φ := (q.compared (ψ := ψ) e.toClassModel e.hu cv e.lps np).2.trans
    (e.mapped _).symm
  have same : ∀ p ∈ u.levelParams, φ p = e.φ p := by
    rw [← levels] at vals
    unfold lv at vals
    intro p hp
    have assign := assign_map_eval ψ _ _ len.symm p hp
    rw [vals, assign_map_self _ _ p hp] at assign
    exact assign.symm
  have hz : e.D.w φ = 0 := (ext φ _ same).trans hw
  rcases nz with never | ⟨_, w, ne, tower⟩
  · have ⟨_, _, st, cap, _⟩ := e.ok.2.2.2.2.1.1 _ e.t.isLt
    rw [stored, Option.some.injEq, ConstantInfo.indInfo.injEq] at st
    rw [← st.1] at cap
    have held := cap _ hz
    unfold φ at held
    rw [← Level.holds_substPW] at held
    unfold formerNeverZero at never
    change (Level.substPW u.levelParams cmp (formerZ u)).isNever = true at never
    rw [PropWhen.isNever_iff.mp never] at held
    exact nomatch held
  have res := Expr.constsResolve_getAppFn (piBody_constsResolve (e.D.nP + e.D.nF e.t q.j) e.resolved)
  rw [piBody_of_stripPis strip, Expr.getAppFn_mkAppN] at res
  change (I.headEnv.find? (e.D.member e.t)).isSome = true at res
  have ⟨ci, f⟩ := Option.isSome_iff_exists.mp res
  rw [Option.some.inj ((S.keepPushed I.headLayout I.headSub f).symm.trans stored)] at f
  have ⟨_, defn, resolves, _⟩ := wf.consts _ (Env.find?_mem f)
  change u.type.allLevelParamsDefined u.levelParams = true at defn
  change u.type.constsResolve I.headEnv = true at resolves
  have hp := (e.ok.1.parsFit _ e.t.isLt _ _).mpr e.params
  have path := towerPath_of_fits 0 ((FitsS_append _ _ hp.length_eq).mpr ⟨hp, fit⟩)
  rw [piTele_append] at path
  unfold evalS at tower read
  rw [← arity, eval_instLevels, ← eval_congr_M e.ag _ resolves, eval_congr_φ same _ defn, read, hw] at tower
  rw [Nat.add_comm] at tower
  exact ne (path.eq_zero tower)

end

section

open RuleEntry

variable (e : RuleEntry lim q M N ψ us (xs.take r.rP) cv np)

include e in
/-- **(T)**: a constructor application that is not the point equals the constructor at the
comparand levels applied to the class's parameters and the same fields. -/
theorem RuleEntry.reapply (sound : (I.algebra M (lv ψ us) (xs.take r.rP)).Sound)
    (ly : ys.length = np + rl.nfields) (hv : vs.length = cv.levelParams.length)
    (fit : FitsS (teleS N ψ ys.length (cv.type.instantiateLevelParams cv.levelParams vs)) ys)
    (valid : (I.algebra M (lv ψ us) (xs.take r.rP)).Valid
      ⟨q.c, xs.drop r.rP, ctorApp N ψ rl vs ys⟩)
    (ne : ctorApp N ψ rl vs ys ≠ pt) :
    ∃ (vs' : List Level) (zs : List V), vs'.length = cv.levelParams.length ∧
      Level.substFn ψ cv.levelParams vs' = Level.substFn ψ cv.levelParams
        (cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us) ∧
      zs.length = ys.length ∧ zs.drop np = ys.drop np ∧
      FitsS (teleS N ψ zs.length (cv.type.instantiateLevelParams cv.levelParams vs')) zs ∧
      SpineOk (N rl.ctor (lv ψ vs')) zs ∧ ctorApp N ψ rl vs' zs = ctorApp N ψ rl vs ys := by
  let ps := actual q M ψ us xs
  let fs := ys.drop np
  have hp : ps.length = np := e.params.length_eq.trans e.pars
  have hf : fs.length = rl.nfields := by rw [List.length_drop, ly]; omega
  have value := e.asInj ly (e.assignment hv) fit
  have h := valid
  rw [value] at h ne
  have ⟨_, field, _, frame⟩ := e.toSelected.branch.mp
    (e.recover e.hj (hf.trans e.arity.symm) sound h ne)
  let cmp := cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us
  have len : cmp.length = cv.levelParams.length :=
    (q.compared (ψ := ψ) e.toClassModel e.hu cv e.lps np).1.trans (congrArg List.length e.lps.symm)
  have levels := e.atLevels len rfl
  have good := (e.fit levels hp).mpr ⟨e.params, field⟩
  have size : (ps ++ fs).length = np + rl.nfields := by rw [List.length_append, hp, hf]
  exact ⟨cmp, ps ++ fs, len, rfl, size.trans ly.symm, List.drop_left' hp,
    by rw [size]; exact good, e.spine len good, (e.ctor levels e.params field).trans
      (frame.symm.trans value.symm)⟩

variable (a : RuleEntry lim q M N ψ us xs cv np)
include a

/-- The rule's parameters fit the constructor type's parameter binders. -/
theorem RuleEntry.firstFit (hv : lv ψ vs = a.D.lps.map a.φ)
    (read : RuleParamsRead N ψ r.cvR np us {rl with fire := recFire I.p r} xs ps) :
    FitsS (teleS N ψ ps.length (cv.type.instantiateLevelParams cv.levelParams vs)) ps := by
  have args := q.parameters (ψ := ψ) a.scope a.ag a.args a.hu a.hx
  rw [← a.argsCount] at args
  rw [read.1, ruleParamsRead_unique read args]
  exact (a.paramFit hv).mpr a.params

/-- **Forward typing**: the constructor applied to the rule's parameters and fitting fields,
at indices pinned by its type, is a valid major of the class. -/
theorem RuleEntry.forward
    (closed : ∀ b j fs, I.Branch M (lv ψ us) xs b j fs → (I.algebra M (lv ψ us) xs).Valid b)
    (hv : lv ψ vs = a.D.lps.map a.φ)
    (read : RuleParamsRead N ψ r.cvR np us {rl with fire := recFire I.p r} xs ps)
    {is : List V} (hf : fs.length = rl.nfields) (hi : is.length = r.mI - r.rP)
    (fit : FitsS (teleS N ψ (ps ++ fs).length (cv.type.instantiateLevelParams cv.levelParams vs))
      (ps ++ fs))
    (pin : IotaIndexPin N ψ (cv.type.instantiateLevelParams cv.levelParams vs) (ps ++ fs).length
      (ps ++ fs) np r.mI r.rP (xs ++ is)) :
    (I.algebra M (lv ψ us) xs).Valid ⟨q.c, is, ctorApp N ψ rl vs (ps ++ fs)⟩ := by
  have args := q.parameters (ψ := ψ) a.scope a.ag a.args a.hu a.hx
  rw [← a.argsCount] at args
  have lp := read.1
  have eq := ruleParamsRead_unique read args
  subst ps
  rw [List.length_append, lp, hf] at fit pin
  have ⟨_, field⟩ := (a.fit hv lp).mp fit
  rw [a.ctor hv a.params field]
  have branch := a.toSelected.branch.mpr ⟨a.hj, field, rfl, rfl⟩
  have good := closed _ _ _ branch
  have len : (a.target q.j fs).length = r.mI - r.rP := by
    rw [q.major, Nat.add_sub_cancel_left]
    cases good with
    | intro idx _ => exact idx.length_eq
  have lx : (xs ++ is).length = r.mI := by
    rw [List.length_append, a.hx, hi, q.major]
    omega
  have target := iotaIndexPin_eq_drop (a.readTarget hv field) len lx pin
  rw [List.drop_left' a.hx] at target
  rw [← target]
  exact good

end

section

/-- **Every stored rule satisfies its firing law** (`RecRuleLaw`) in the recursors' model, at
every level assignment `ψ`. -/
theorem Stored.fireLaw (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (d : EnvModel V I.bareEnv) (scope : ClassGenScoped I.gen.g)
    (sound : ∀ ls xs, FitsS (I.recPrefix m.M ls) xs → (I.algebra m.M ls xs).Sound)
    (closed : ∀ ls xs, FitsS (I.recPrefix m.M ls) xs → ∀ v j fs,
      I.Branch m.M ls xs v j fs → (I.algebra m.M ls xs).Valid v)
    (hd : d.M = (I.elimination m.M sound).values m.M)
    (q : I.RuleAt r rl) (A : ClassModel env₂ (I.heads m.M) (I.row q.c)) (ψ : Name → Nat) :
    RecRuleLaw env₂ ((I.elimination m.M sound).values m.M) ψ r.cvR.name r.cvR r.mI r.rP r.isK
      {rl with fire := recFire I.p r} := by
  let R := I.elimination m.M sound
  let N := R.values m.M
  have ag := S.headsAgree m R
  have ext : AgreeOn I.headEnv b.M d.M := by rw [hb, hd]; exact ag
  have major := q.major
  have inputs := S.headInputs m off (S.prefixExt m.wf I.headLayout (I.headSub.map _)) b hb
  have entry := fun {us : List Level} {xs : List V}
    (hu : us.length = r.cvR.levelParams.length) (lx : xs.length = r.mI)
    (fit : FitsS (I.recPrefix m.M (lv ψ us)) (xs.take r.rP))
    {cv np nf t} (found : env₂.find? rl.ctor = some (.ctorInfo cv np nf t)) =>
    S.ruleEntry scope b hb (inputs _) fit q A ag hu
      (by rw [List.length_take]; omega) found
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro us hu
    have readRule := q.instantiate d ψ hu
    rw [hd] at readRule
    refine ⟨readRule.1, ?_, ?_⟩
    · intro lvls pins fire i hi zs hz fit
      exact S.rulePin m off R a ha b hb d hd q scope fire i hi hz us fit
    · intro cv np nf t found vs xs ys lx ly lu levels TVj spine pin fit fits params
      have ⟨hp, valid⟩ := (S.firing m scope b hb d q R hd (ψ := ψ) (x := ctorApp N ψ rl vs ys)
        hu lx).mp fit
      have ⟨e⟩ := entry hu lx hp found
      have app := S.fired m scope sound b hb d q hd hu lx (ψ := ψ)
        (x := ctorApp N ψ rl vs ys) (fs := ys.drop np) (by rw [hd]; exact fit)
        (e.firingBranch (sound _ _ hp) lx ly lu (e.atLevels lu levels) fits params valid pin)
      rw [hd] at app
      exact app
  · intro us hu
    refine ⟨S.kRule m scope sound b hb d hd q hu, ?_⟩
    intro cv np nf t found
    refine ⟨(q.shape A found).2.2.2.1, fun _ => ⟨?_, ?_, ?_⟩⟩
    · intro nz xs x lx fit
      have ⟨hp, valid⟩ := (S.firing m scope b hb d q R hd (ψ := ψ) hu lx).mp fit
      have ⟨e⟩ := entry hu lx hp found
      exact e.nonpoint S b.wf (sound _ _ hp) nz valid
    · intro nz vs hv TVj xs ys lx ly fit fits spine ne
      have ⟨hp, valid⟩ := (S.firing m scope b hb d q R hd (ψ := ψ) hu lx).mp fit
      have ⟨e⟩ := entry hu lx hp found
      exact e.reapply (sound _ _ hp) ly hv fits valid ne
    intro vs hv levels
    constructor
    · intro xs x lx fit eq ys fits ly spine
      have ⟨hp, valid⟩ := (S.firing m scope b hb d q R hd (ψ := ψ) hu lx).mp fit
      have ⟨e⟩ := entry hu lx hp found
      exact e.point (sound _ _ hp) ly (e.atLevels hv levels) fits valid eq
    intro xs ys lx ly fit fits spine plain nested pin eq
    have ⟨hp, valid⟩ := (S.firing m scope b hb d q R hd (ψ := ψ) hu lx).mp fit
    have ⟨e⟩ := entry hu lx hp found
    exact e.promote (sound _ _ hp) lx ly hv (e.atLevels hv levels) fits ⟨plain, nested⟩ valid eq (pin eq)
  · refine ⟨fun _ _ _ _ found => (q.shape A found).2.2.2.2, ?_⟩
    intro us hu TV cv np nf t found vs hv levels TVj xs ps lx fit read
    have pre := q.fit b d ext ψ hu (k := r.rP) (by omega) xs
    rw [hb, hd] at pre
    have hp : FitsS (I.recPrefix m.M (lv ψ us)) xs :=
      (FitsS_of_heq q.prefixLen (q.first scope _ _) _).mp (pre.mp fit)
    have ⟨e⟩ := S.ruleEntry scope b hb (inputs _) hp q A ag hu lx found
    have le := e.atLevels hv levels
    refine ⟨fun _ _ _ => e.firstFit le read, ?_⟩
    intro fs is hf hi fits pin
    have valid := e.forward (closed _ _ hp) le read hf hi fits pin
    have len : (xs ++ is).length = r.mI := by rw [List.length_append]; omega
    apply (S.firing m scope b hb d q R hd hu len).mpr
    rw [List.take_left' lx, List.drop_left' lx]
    exact ⟨hp, valid⟩

end

end ConLeche.Model.IndSig lim
