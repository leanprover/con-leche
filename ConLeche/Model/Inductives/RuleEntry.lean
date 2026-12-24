module

public import ConLeche.Model.Inductives.RuleParams
import ConLeche.Verify.InstLevels
import ConLeche.Semantics.EvalGen
import ConLeche.Semantics.EvalTele
import ConLeche.Semantics.BasisTypesEq
import ConLeche.Semantics.EvalLift
import ConLeche.Verify.PropReadInst
import ConLeche.Model.Env.CanonCrest
import ConLeche.Verify.InferLemmas

public section

/-!
# A rule's constructor in its class model

The firing law of a rule (`RecRuleLaw`) speaks about the rule's constructor as `env₂` stores
it: its type at levels `vs`, applied to values `ys`.  `RuleEntry` connects that constructor to
the class model of the rule's class: the constructor's stored declaration, its position in the
datum, and the class's parameters at the prefix (`Stored.ruleEntry` provides one).  The lemmas
read the stored type's telescope as the datum's parameter and field telescopes
(`RuleEntry.fit`), the application as the datum's encoding (`RuleEntry.ctor`) and the type's
indices as the datum's result indices (`RuleEntry.readTarget`).  `RuleEntry.atPoint` handles a
constructor application that is the point (a proof): the law's parameter premise
(`ParamsAgree`) then fixes its parameters to the class's.  `FiringLaws` assembles the law from
these.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {ps : List V} {fs : List V}
  [SetTheory V]

/-- A fit of a telescope of length `a + b` splits into the first `a` binders and the rest at
those values. -/
theorem fitsS_evalTele_add {a b : Nat} {t : Expr} {ρ : BVarIdx → V}
    (strip : (t.stripPis a).isSome = true) (hp : ps.length = a) :
    FitsS (evalTele N ψ σ₀ (a + b) ρ t) (ps ++ fs) ↔
      FitsS (evalTele N ψ σ₀ a ρ t) ps ∧
        FitsS (evalTele N ψ σ₀ b (pushList ps ρ) (piBody a t)) fs := by
  refine ⟨?_, fun h => fitsS_evalTele_append strip h.1 h.2⟩
  induction a generalizing ps t ρ with
  | zero =>
    have eq := List.length_eq_zero_iff.mp hp
    subst ps
    rw [Nat.zero_add]
    exact fun h => ⟨trivial, h⟩
  | succ a ih =>
    obtain ⟨_, _, rfl, hs⟩ := stripPis_succ strip
    cases ps with
    | nil => exact nomatch hp
    | cons x ps =>
      rw [Nat.succ_add]
      intro h
      have ⟨hx, tail⟩ := FitsS_cons.mp h
      have ⟨p, f⟩ := ih hs (Nat.succ.inj hp) tail
      exact ⟨FitsS_cons.mpr ⟨hx, p⟩, f⟩

end

/-- The body of a Π-telescope uses only the level parameters the whole type uses. -/
theorem piBody_allLevelParamsDefined {n : Nat} {t : Expr} {ks : List Name}
    (strip : (t.stripPis n).isSome = true) (h : t.allLevelParamsDefined ks = true) :
    (piBody n t).allLevelParamsDefined ks = true := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_, _, rfl, hs⟩ := stripPis_succ strip
    exact ih hs (Bool.and_eq_true_iff.mp h).2

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {xs : List V} {ys : List V}
  {np : Nat} [SetTheory V]

/-- The index arguments of a constructor type's body, read as values. -/
theorem iota_pinValues {tc head : Expr} {n m p : Nat} {as : List Expr} {zs : List V}
    (body : piBody n tc = Expr.mkAppN head as)
    (count : m = p ∨ as.length = np + (m - p))
    (target : ((piBody n tc).getAppArgs.drop np).map (eval N ψ σ₀ (pushList ys ρ₀)) = zs)
    (len : zs.length = m - p) (lx : xs.length = m) (i : Nat) (hi : i < m - p) :
    eval N ψ σ₀ (pushList ys ρ₀) (as.getD (np + i) default) = zs.getD i empty ∧
      xs.getD (p + i) empty = (xs.drop p).getD i empty := by
  have ha := count.resolve_left (by omega)
  rw [body, Expr.getAppArgs_mkAppN] at target
  have l := congrArg List.length target
  rw [List.length_map, List.length_drop, List.length_append] at l
  have nil : head.getAppArgs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil, List.nil_append] at target
  rw [← target, getD_eq_getElem_of_lt (by omega : np + i < as.length),
    getD_eq_getElem_of_lt (by simp [ha]; omega : i < ((as.drop np).map (eval N ψ σ₀ (pushList ys ρ₀))).length),
    List.getElem_map, List.getElem_drop, getD_eq_getElem_of_lt (by omega : p + i < xs.length),
    getD_eq_getElem_of_lt (by rw [List.length_drop]; omega : i < (xs.drop p).length), List.getElem_drop]
  exact ⟨rfl, rfl⟩

end

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {xs : List V} {ys : List V}
  {np : Nat} [SetTheory V]

/-- Under `IotaIndexPin`, the constructor's result indices are the recursor's index
arguments. -/
theorem iotaIndexPin_eq_drop {tc : Expr} {n m p : Nat} {zs : List V}
    (target : ((piBody n tc).getAppArgs.drop np).map (eval N ψ σ₀ (pushList ys ρ₀)) = zs)
    (len : zs.length = m - p) (lx : xs.length = m)
    (pin : IotaIndexPin N ψ tc n ys np m p xs) :
    zs = xs.drop p := by
  have ⟨_, _, body, count, eq⟩ := pin
  apply List.ext_getElem (by rw [len, List.length_drop, lx])
  intro i hi hj
  have lt := Nat.lt_of_lt_of_eq hi len
  have ⟨a, b⟩ := iota_pinValues body count target len lx i lt
  rw [← getD_eq_getElem_of_lt hi empty, ← getD_eq_getElem_of_lt hj empty, ← a, ← b]
  exact eq i lt

end

section
variable {V : Type w} {rl : RecRule} {N : Name → List Nat → V} {ψ : Name → Nat} {us : List Level}
  {xs : List V} {ps : List V} {fs : List V} {cv : ConstantVal} {np : Nat} [SetTheory V]

/-- `RuleParamsRead` determines the parameters. -/
theorem ruleParamsRead_unique (h : RuleParamsRead N ψ cv np us rl xs ps)
    (g : RuleParamsRead N ψ cv np us rl xs fs) : ps = fs := by
  apply List.ext_getElem (h.1.trans g.1.symm)
  intro i hi hi'
  have k := Nat.lt_of_lt_of_eq hi h.1
  have a := h.2 i k
  have b := g.2 i k
  rw [← getD_eq_getElem_of_lt hi empty, ← getD_eq_getElem_of_lt hi' empty]
  cases he : rl.fire <;> simp only [he] at a b <;> exact a.trans b.symm

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {M N : Name → List Nat → V} {ψ φ : Name → Nat} {us vs : List Level}

section

variable {xs ps fs : List V} {q : I.RuleAt r rl} {cv : ConstantVal} {np : Nat}

/-- **A rule's constructor, read in the class model**: the stored constructor `cv` with `np`
parameters is constructor `q.j` of the class model at the recursor levels `us` and prefix
`xs`, with the facts of its stored declaration. -/
structure RuleEntry (lim : Nat) (q : I.RuleAt r rl) (M N : Name → List Nat → V) (ψ : Name → Nat)
    (us : List Level) (xs : List V) (cv : ConstantVal) (np : Nat) extends
    Selected lim I M (lv ψ us) xs q.c where
  /-- the model `N` the law is stated in agrees with the head model -/
  ag : AgreeOn I.headEnv (I.heads M) N
  hu : us.length = r.cvR.levelParams.length
  hx : xs.length = r.rP
  hj : q.j.val < D.nctors t
  name : D.ctorName t q.j = rl.ctor
  pars : D.nP = np
  argsCount : np = (I.row q.c).nPc
  arity : D.nF t q.j = rl.nfields
  lps : cv.levelParams = D.lps
  strip : (cv.type.stripPis (np + rl.nfields)).isSome = true
  /-- `env₂` stores the constructor with the datum's counts -/
  found : ∃ T, env₂.find? (D.ctorName t q.j) = some (.ctorInfo cv D.nP (D.nF t q.j) T)
  /-- the constructor is declared in the formers' and constructors' environment -/
  present : (I.headEnv.find? rl.ctor).isSome
  defined : cv.type.allLevelParamsDefined cv.levelParams = true
  resolved : cv.type.constsResolve I.headEnv = true
  /-- the constructor's value in `N` inhabits its type at every level instantiation -/
  typed : ∀ vs : List Level, vs.length = cv.levelParams.length →
    let C := cv.type.instantiateLevelParams cv.levelParams vs
    WellDenoted N ψ σ₀ ρ₀ C ∧ N rl.ctor (lv ψ vs) ∈ˢ evalS N ψ C

/-- **Every located rule's constructor has a `RuleEntry`** at a fitting prefix. -/
theorem Stored.ruleEntry (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads M)
    (inputs : Rules.RulesInputs b (I.recAssign (lv ψ us)))
    (fit : FitsS (I.recPrefix M (lv ψ us)) xs) (q : I.RuleAt r rl)
    (A : ClassModel env₂ (I.heads M) (I.row q.c)) (ag : AgreeOn I.headEnv (I.heads M) N)
    (hu : us.length = r.cvR.levelParams.length) (hx : xs.length = r.rP)
    {nf : Nat} {T : Name} (lookup : env₂.find? rl.ctor = some (.ctorInfo cv np nf T)) :
    Nonempty (RuleEntry lim q M N ψ us xs cv np) := by
  have ⟨hp, present⟩ := S.classFit scope b hb inputs fit q.c q.j A (fun _ _ => rfl)
  rw [← q.ctor] at present
  have ⟨_, atHead⟩ := Option.isSome_iff_exists.mp present
  rw [Option.some.inj ((S.keepPushed I.headLayout I.headSub atHead).symm.trans lookup)] at atHead
  have ⟨_, defn, res, _⟩ := b.wf.consts _ (Env.find?_mem atHead)
  change cv.type.allLevelParamsDefined cv.levelParams = true at defn
  change cv.type.constsResolve I.headEnv = true at res
  have hit := I.branchAt q.c q.j
  have ⟨hj, name, pars, arity, levels, _⟩ := A.entries.2 _
    (List.getElem?_eq_some_iff.mp hit).1 _ _ hit
  have ⟨val, args, fields, strip, _⟩ := q.shape A lookup
  rw [← q.ctor] at name
  rw [← val] at levels
  rw [← args] at pars
  rw [← q.arity] at arity
  refine ⟨⟨⟨A, scope, hp⟩, ag, hu, hx, hj, name, pars, args, arity, levels, strip,
    ⟨T, by rw [name, pars, arity, ← fields]; exact lookup⟩, present, defn, res, ?_⟩⟩
  intro vs len
  have ⟨wd, mem⟩ := b.const_at atHead len ψ σ₀ ρ₀
  rw [hb] at wd mem
  change WellDenotedTy _ _ _ _ (cv.type.instantiateLevelParams cv.levelParams vs) at wd
  change I.heads M rl.ctor (lv ψ vs) ∈ˢ
    eval (I.heads M) ψ σ₀ ρ₀ (cv.type.instantiateLevelParams cv.levelParams vs) at mem
  rw [ag _ present, eval_instLevels, eval_congr_M ag _ res, ← eval_instLevels] at mem
  exact ⟨(WD_instLevels _ _ _ _).mpr ((WD_congr_M ag ρ₀ res).mp ((WD_instLevels _ _ _ _).mp wd.1)), mem⟩

open RuleEntry

variable (e : RuleEntry lim q M N ψ us xs cv np)

/-- Levels `vs` that agree with the rule's comparand levels give the class model's level
values. -/
theorem RuleEntry.atLevels (hv : vs.length = cv.levelParams.length)
    (eq : Level.substFn ψ cv.levelParams vs = Level.substFn ψ cv.levelParams
      (cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us)) :
    lv ψ vs = e.D.lps.map e.φ := by
  have ⟨_, _, hf, nd⟩ := e.own.lvlNodup _ e.t.isLt
  have ⟨_, _, hf', lp, _⟩ := e.ok.2.2.1 _ e.t.isLt
  rw [hf, Option.some.injEq, ConstantInfo.indInfo.injEq] at hf'
  rw [← hf'.1] at lp
  rw [lp, ← e.lps] at nd
  have ⟨len, val⟩ := q.compared (ψ := ψ) e.toClassModel e.hu cv e.lps np
  rw [← e.lps] at len
  rw [← substFn_map_params ψ nd hv, eq, substFn_map_params ψ nd len, val]
  exact (e.mapped _).symm

/-- The constructor's instantiated type in `N` has the telescope of its uninstantiated type in
the head model at the class model's assignment `φ`. -/
theorem RuleEntry.tele (hv : lv ψ vs = e.D.lps.map φ) (k : Nat) :
    teleS N ψ k (cv.type.instantiateLevelParams cv.levelParams vs) =
      teleS (I.heads M) φ k cv.type := by
  have len : vs.length = cv.levelParams.length := by simpa [lv, e.lps] using congrArg List.length hv
  unfold teleS
  rw [evalTele_instLevels, ← evalTele_level_congr (assign_map_eval ψ _ _ len) e.defined,
      ← evalTele_congr_M e.ag _ _ e.resolved]
  rw [← e.lps] at hv
  unfold lv at hv
  rw [hv, evalTele_assign _ _ e.defined]

/-- The constructor type's first `np` binders admit the datum's parameters. -/
theorem RuleEntry.paramFit (hv : lv ψ vs = e.D.lps.map φ) :
    FitsS (teleS N ψ np (cv.type.instantiateLevelParams cv.levelParams vs)) ps ↔
      FitsS (e.D.params φ) ps := by
  have ⟨T, found⟩ := e.found
  conv => lhs; rw [e.tele hv, ← e.pars]
  refine ⟨e.ok.2.2.2.2.2.1 _ e.t.isLt _ e.hj _ _ found _ _, ?_⟩
  have ⟨_, _, h, _, _, read, _⟩ := e.ok.2.2.2.1.2 _ e.t.isLt _ e.hj
  rw [found, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h
  rw [← h.1] at read
  exact fun hp => read _ _ hp (stripPis_isSome_le (by rw [e.pars]; omega) e.strip)

include e in
/-- The constructor's application to values fitting its type has a defined spine. -/
theorem RuleEntry.spine (hv : vs.length = cv.levelParams.length) {ys : List V}
    (fit : FitsS (teleS N ψ (np + rl.nfields) (cv.type.instantiateLevelParams cv.levelParams vs)) ys) :
    SpineOk (N rl.ctor (lv ψ vs)) ys := by
  have ⟨wd, mem⟩ := e.typed vs hv
  have strip := Expr.stripPis_instantiateLevelParams_isSome cv.levelParams vs _ e.strip
  unfold evalS at mem
  rw [eval_piTele _ _ strip] at mem
  exact spineOk_of_mem _ mem (teleTy_of_WD _ strip wd) fit

end

section

variable {xs ps fs ys : List V} {q : I.RuleAt r rl} {cv : ConstantVal} {np : Nat}

open RuleEntry

variable (e : RuleEntry lim q M N ψ us xs cv np)

/-- **The constructor type's telescope** admits `ps ++ fs` exactly when `ps` fits the datum's
parameters and `fs` the constructor's fields. -/
theorem RuleEntry.fit (hv : lv ψ vs = e.D.lps.map φ) (hp : ps.length = np) :
    FitsS (teleS N ψ (np + rl.nfields) (cv.type.instantiateLevelParams cv.levelParams vs)) (ps ++ fs) ↔
      FitsS (e.D.params φ) ps ∧
      FitsS (e.D.fields φ e.t q.j ps (e.D.holes φ ps (e.D.carrier φ ps))) fs := by
  have ⟨_, found⟩ := e.found
  have s := stripPis_isSome_le (Nat.le_add_right _ _) e.strip
  have pars := e.paramFit (ps := ps) hv
  rw [e.tele hv] at pars ⊢
  rw [teleS, fitsS_evalTele_add s hp,
      show FitsS (evalTele (I.heads M) φ σ₀ np ρ₀ cv.type) ps ↔ _ from pars]
  refine and_congr_right fun h => ?_
  conv => lhs; rw [← e.pars, ← e.arity]
  exact (e.domain h e.hj found).fitsS_iff

/-- The constructor applied to fitting parameters and fields is the datum's encoding of the
fields. -/
theorem RuleEntry.ctor (hv : lv ψ vs = e.D.lps.map φ)
    (hp : FitsS (e.D.params φ) ps)
    (hf : FitsS (e.D.fields φ e.t q.j ps (e.D.holes φ ps (e.D.carrier φ ps))) fs) :
    ctorApp N ψ rl vs (ps ++ fs) = e.D.inj φ e.t q.j fs := by
  unfold ctorApp
  rw [← e.ag _ e.present, hv, ← e.name]
  exact e.inject hp e.hj hf

/-- The constructor type's indices, read at the class's parameters and fitting fields, are the
datum's result indices. -/
theorem RuleEntry.readTarget (hv : lv ψ vs = e.D.lps.map e.φ)
    (hf : FitsS (e.fields q.j) fs) :
    let ps := I.arguments M (lv ψ us) xs q.c
    let tc := cv.type.instantiateLevelParams cv.levelParams vs
    ((piBody (np + rl.nfields) tc).getAppArgs.drop np).map (eval N ψ σ₀ (pushList (ps ++ fs) ρ₀)) =
      e.target q.j fs := by
  have ⟨T, found⟩ := e.found
  have read := e.ok.2.2.2.2.2.2 _ e.t.isLt _ e.hj _ _ found _ _ _ e.params hf
  have strip := e.strip
  rw [← e.pars, ← e.arity] at strip
  rw [piBody_piBody strip, e.pars, e.arity] at read
  have len : vs.length = cv.levelParams.length := by simpa [lv, e.lps] using congrArg List.length hv
  have defn := piBody_allLevelParamsDefined e.strip e.defined
  have res := piBody_constsResolve (np + rl.nfields) e.resolved
  rw [← e.lps] at hv
  unfold lv at hv
  dsimp only
  rw [piBody_instLevels, Expr.getAppArgs_instantiateLevelParams, ← List.map_drop, List.map_map,
    pushList_append]
  refine Eq.trans ?_ read
  refine List.map_congr_left fun a ha => ?_
  have h := List.mem_of_mem_drop ha
  have params := allLevelParamsDefined_getAppArgs defn a h
  rw [Function.comp_apply, eval_instLevels_assign len params, hv,
    eval_congr_φ (assign_map_self _ _) _ params]
  exact (eval_congr_M e.ag _ (constsResolve_getAppArgs _ res a h)).symm

end

section

variable {xs ps fs ys : List V} {q : I.RuleAt r rl} {cv : ConstantVal} {np : Nat}

/-- Two fits of a telescope of types are equal when they agree wherever neither entry is the
point. -/
theorem sameD {n : Nat} {T : TeleS V n} (ty : TeleTy T) (hp : FitsS T ps) (hf : FitsS T fs)
    (eq : ∀ i, i < n → ps.getD i empty ≠ pt → fs.getD i empty ≠ pt →
      ps.getD i empty = fs.getD i empty) : ps = fs := by
  refine FitsS.eq_of_cond_getD ty hp hf fun i hi => ?_
  have a : i < ps.length := hp.length_eq.symm ▸ hi
  have b : i < fs.length := hf.length_eq.symm ▸ hi
  have h := eq i hi
  rw [getD_eq_getElem_of_lt a, getD_eq_getElem_of_lt b] at h ⊢
  exact h

/-- The index pin compared away from the point (`IotaIndexPinC`) is the full pin
(`IotaIndexPin`) when both index lists fit the same telescope of types. -/
theorem promotePin {tc : Expr} {n m p t : Nat} {zs : List V} {T : TeleS V t}
    (target : ((piBody n tc).getAppArgs.drop np).map (eval N ψ σ₀ (pushList ys ρ₀)) = zs)
    (ty : TeleTy T) (hz : FitsS T zs) (hx : FitsS T (xs.drop p)) (lx : xs.length = m)
    (pin : IotaIndexPinC N ψ tc n ys np m p xs) :
    IotaIndexPin N ψ tc n ys np m p xs := by
  have ⟨_, _, body, count, eq⟩ := pin
  have len := hx.length_eq
  rw [List.length_drop, lx] at len
  have read := iota_pinValues body count target (hz.length_eq.trans len.symm) lx
  have same : zs = xs.drop p := by
    refine sameD ty hz hx fun i hi => ?_
    have lt := Nat.lt_of_lt_of_eq hi len.symm
    have ⟨a, b⟩ := read i lt
    rw [← a, ← b]
    exact eq i lt
  refine ⟨_, _, body, count, fun i hi => ?_⟩
  have ⟨a, b⟩ := read i hi
  rw [a, b, same]

end

section

variable {xs ps fs ys : List V} {q : I.RuleAt r rl} {cv : ConstantVal} {np : Nat}

open RuleEntry

variable (e : RuleEntry lim q M N ψ us (xs.take r.rP) cv np)

/-- The class's parameter arguments at the rule prefix `xs.take r.rP`. -/
noncomputable abbrev RuleEntry.actual (q : I.RuleAt r rl) (M : Name → List Nat → V)
    (ψ : Name → Nat) (us : List Level) (xs : List V) :=
  I.arguments M (lv ψ us) (xs.take r.rP) q.c

/-- **A constructor application at the point**: when it is the point, the law's parameter premise
makes its first `np` values the class's parameters, and the rest fit the constructor's
fields. -/
theorem RuleEntry.atPoint (lx : xs.length = r.mI) (ly : ys.length = np + rl.nfields)
    (hv : vs.length = cv.levelParams.length) (levels : lv ψ vs = e.D.lps.map e.φ)
    (fit : FitsS (teleS N ψ ys.length (cv.type.instantiateLevelParams cv.levelParams vs)) ys)
    (params : ParamsAgree N ψ r.cvR us {rl with fire := recFire I.p r} vs xs ys np r.mI r.rP)
    (ptEq : ctorApp N ψ rl vs ys = pt) :
    ys = actual q M ψ us xs ++ ys.drop np ∧ FitsS (e.fields q.j) (ys.drop np) := by
  have args := q.parameters (ψ := ψ) e.scope e.ag e.args e.hu e.hx
  rw [← e.argsCount] at args
  have len : (ys.take np).length = np := by rw [List.length_take]; omega
  have parts := e.fit (fs := ys.drop np) levels len
  rw [List.take_append_drop, ← ly] at parts
  have ⟨hp, hf⟩ := parts.mp fit
  have wd := (e.typed vs hv).1
  have ty := teleTy_of_WD np (Expr.stripPis_instantiateLevelParams_isSome cv.levelParams vs _
    (stripPis_isSome_le (Nat.le_add_right _ _) e.strip)) wd
  have eq : ys.take np = actual q M ψ us xs := by
    refine sameD ty ((e.paramFit levels).mpr hp) ((e.paramFit levels).mpr e.params) ?_
    intro i hi
    have iy : i < ys.length := by omega
    have ip : i < (ys.take np).length := by omega
    have take : (ys.take np).getD i empty = ys.getD i empty := by
      rw [getD_eq_getElem_of_lt ip, getD_eq_getElem_of_lt iy, List.getElem_take]
    have read := args.2 i hi
    rw [take]
    cases hm : (I.row q.c).member with
    | none =>
      simp only [q.fire, generatedFire, hm, auxRuleFire] at read
      rw [read]
      exact params.2 (I.row q.c).lvls _ (by simp [q.fire, generatedFire, hm, auxRuleFire]) ptEq i hi
    | some t =>
      simp only [q.fire, generatedFire, hm] at read
      have npEq := e.argsCount.trans (memberArgs (I := I) (c := q.c) (by rw [hm]; rfl)).1
      have le := q.nP_le e.scope
      have maj := q.major
      have ix : i < xs.length := by omega
      have ik : i < (xs.take r.rP).length := by rw [e.hx]; omega
      have take' : (xs.take r.rP).getD i empty = xs.getD i empty := by
        rw [getD_eq_getElem_of_lt ik, getD_eq_getElem_of_lt ix, List.getElem_take]
      rw [read, take']
      exact params.1 (by simp [q.fire, generatedFire, hm]) ptEq i hi (by omega)
  refine ⟨by rw [← eq, List.take_append_drop], ?_⟩
  rw [eq] at hf
  exact hf

end

end ConLeche.Model.IndSig lim
