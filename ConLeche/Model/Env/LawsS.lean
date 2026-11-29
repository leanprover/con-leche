module

public import ConLeche.Semantics.EvalKit
public import ConLeche.Semantics.DivModEval
public import ConLeche.Verify.ProjTele
public import ConLeche.Verify.EnvGuards
import ConLeche.Verify.EnvWF
public import ConLeche.SetModel.Tower

public section

/-!
# The environment laws on values (task NOTERM, L2)

`Model/Env/Laws.lean`'s laws restated over the public model `M : Name → List Nat → V` and
`eval` (`ConLeche/IsModel.lean`, `Semantics/Eval*.lean`): no `Term`, no `denote`, no
`interp`, no reading carried (`∃ Ta, denote … = some Ta`), no `TeleFit`/`TeleFitPA`/
`TeleSkipFit`/`SpineFit` currency and no `Sat`.  The rule of the translation, clause by
clause:

* a stored term's reading `denote … φ 0 (T.instantiateLevelParams lps us)` is its value
  `evalS M φ (T.instantiateLevelParams lps us)` (at `σ₀`, `ρ₀`: a stored term is closed and
  free-variable-free), and a constant's leaf `acval c (Level.substFn φ lps us)` is
  `M c (lv φ us)`;
* a spine of readings `xs : List Term` with their gradings is a spine of values
  `xs : List V`; the grading of an application of a leaf to it is the application clauses on
  values (`SpineOk`), the reading of the application is `appList`;
* a fit `TeleFitPA ρ TVa xs rest` of the readings against a stored ∀-telescope is the one fit
  currency `FitsS (teleS M φ n T) xs` (`Semantics/EvalTele.lean`), its residual
  `bodyS M φ n T xs` (the body read under the values); `TeleSkipFit` is a fit of the
  telescope instantiated at the skipped values (`TeleSkipFitS`);
* an open reading at depth `rP` substituted along a prefix (`Term.instRevChain xs vpa` of
  `denote … rP (openRev 0 rP P)`) is `P` read under the prefix pushed (`eval … (pushList xs
  ρ₀) P`: `openRev` sends `bvar i` to `fvar i`, the chain sends `fvar (rP-1-j)` to `xs[j]`);
* `Sat`/`FieldsOkB`/`FieldsBound` of a Term telescope at a frame are `TeleTy`/`TeleIn` of a
  value telescope.

**Positional or per-use.**  `EnvModelS.const_ty`/`defn` are positional (`Level.assign ps
vals`, the shape of the public `ModelOf`).  The laws below keep the old laws' level
quantification — at every `φ` and every use's levels `us` of the right length, reading the
stored terms instantiated at `us` — because their consumers (the ι, projection and η rules)
hold a use's `us` and compare levels by `Level.substFn` (`recFireComparands`).  They still
mention the model only at stored terms and stored names, so environment growth carries them
by `eval_congr_M` (`Expr.constsResolve_instantiateLevelParams`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS projS)
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint IndCaps
  RecRule ProjTable ProjEntry BVarIdx ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Reading stored terms -/

/-- A stored term's value (closed, free-variable-free: read at `σ₀`, `ρ₀`). -/
noncomputable abbrev evalS (M : Name → List Nat → V) (φ : Name → Nat) (e : Expr) : V :=
  eval M φ σ₀ ρ₀ e

/-- A stored type's value telescope of its first `n` binders. -/
noncomputable abbrev teleS (M : Name → List Nat → V) (φ : Name → Nat) (n : Nat)
    (e : Expr) : TeleS V n :=
  evalTele M φ σ₀ n ρ₀ e

/-- A stored type's body past `n` binders, read under the values `xs` (the fit's residual). -/
noncomputable abbrev bodyS (M : Name → List Nat → V) (φ : Name → Nat) (n : Nat)
    (e : Expr) (xs : List V) : V :=
  eval M φ σ₀ (pushList xs ρ₀) (piBody n e)

/-- A use's level values. -/
abbrev lv (φ : Name → Nat) (us : List Level) : List Nat := us.map (Level.eval φ)

/-- The domain of the `(n+1)`-th binder of a telescope (junk past its binders). -/
@[expose] def piDom (n : Nat) (e : Expr) : Expr :=
  match piBody n e with
  | .forallE A _ => A
  | e => e

/-! ## The literal laws -/

/-- **The `Nat`-literal heads** (`NatHeads`): the zero, and the successor in the graph
regime, over the stored `Nat`, a type. -/
@[expose] def NatHeadsS (env : Env) (M : Name → List Nat → V) : Prop :=
  ConLeche.natLitSupported env = true →
    M ConLeche.natZeroName [] ∈ˢ M ConLeche.natName [] ∧
    M ConLeche.natSuccName [] ∈ˢ piR 1 (M ConLeche.natName []) (fun _ => M ConLeche.natName []) ∧
    IsTy (M ConLeche.natName [])

/-- The valuation of the two `Nat` variables the recurrences are stated at (`natOpEquations 0`:
`fvar 0` and `fvar 1`). -/
@[expose] noncomputable def natVars (x y : V) : Nat → V := setF (setF σ₀ 0 x) 1 y

/-- **The structural-`Nat` recurrence law** (`NatOps`): keyed on the stored name, the guard
and the pins kept, and every defining equation an equation of values at every two `Nat`
values. -/
@[expose] def NatOpsS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.natOpNames, ∀ ci, env.find? c = some ci →
    ConLeche.natOpGuard env c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true ∧
    ∀ eq ∈ ConLeche.natOpEquations 0 c, ∀ (φ : Name → Nat) (x y : V),
      x ∈ˢ M ConLeche.natName [] → y ∈ˢ M ConLeche.natName [] →
      eval M φ (natVars x y) ρ₀ eq.1 = eval M φ (natVars x y) ρ₀ eq.2

/-- **The pin-certified WF operations' guarded recurrences** (`DivMod`): the value-generic
`DivModClausesV` at the model's level-free constants. -/
@[expose] def DivModS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.natDivModNames, ∀ ci, env.find? c = some ci →
    ConLeche.natOpGuard env c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true ∧
    ∀ x y : V, x ∈ˢ M ConLeche.natName [] → y ∈ˢ M ConLeche.natName [] →
      ConLeche.Semantics.DivModClausesV V (fun n => M n []) c x y

/-- **The `Eq` law** (`EqLaw`): at the stored `Eq`'s level value `u`, applied to a type of
`Sort u` and two members, `Eq` is the equation's truth value, with its application clauses
(the grading of the spine: `WD_mkAppN_iff`). -/
@[expose] def EqLawS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ (ci : ConstantInfo) (p : Name), env.find? ConLeche.eqName = some ci →
    ci.toConstantVal.levelParams = [p] →
    ∀ (u : Nat) (A a b : V), A ∈ˢ (univ u : V) → a ∈ˢ A → b ∈ˢ A →
      appList (M ConLeche.eqName [u]) [A, a, b] = eqv a b ∧
        SpineOk (M ConLeche.eqName [u]) [A, a, b]

/-- **The compiler-trust opaques are the identity** (`ReduceOps`), at their arity: the
operation and its element type are level-free (the pin), so the law reads them at `[]` (task
NOTERM, L6c: a law at every level list forced the leaf off its arity to be the identity, not
the point where the type is a truth value, so two proofs of one statement at such a name would
not get one value). -/
@[expose] def ReduceOpsS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.reduceOpNames, ∀ cv : ConstantVal,
    env.find? c = some (.axiomInfo cv) →
    ConstantVal.matchesPin cv (ConLeche.reduceOpCvA c) = true →
    (env.find? (ConLeche.reduceElemName c)).isSome = true ∧
    ∀ x : V, x ∈ˢ M (ConLeche.reduceElemName c) [] → SetTheory.app (M c []) x = x

/-! ## The family facts -/

/-- **A graded spine at a family's leaf** (`FamFit`): its application clauses hold and the
application is not the point. -/
@[expose] def FamFitS (L : V) (ts : List V) : Prop :=
  SpineOk L ts ∧ appList L ts ≠ pt

/-- **The family a constructor's type concludes in**, read off the type (`ctorTypeFamily`,
model-free; it moves here from `Laws.lean`). -/
@[expose] def ctorTypeFamilyS (find? : Name → Option ConstantInfo) (cvj : ConstantVal) :
    Option (ConstantVal × IndCaps) :=
  match cvj.type.piResult.getAppFn with
  | .const T _ => ConLeche.ctorFamily find? T
  | _ => none

/-- **What the ι case split's `false` establishes** (`FamNZ`): the family a constructor
concludes in is never `Prop` at the levels `us` — its sort is syntactically never zero, or its
stored type's value is a tower over a universe above `0`. -/
@[expose] def FamNZS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cvj : ConstantVal) (us : List Level) : Prop :=
  ∃ cvT caps, ctorTypeFamilyS env.find? cvj = some (cvT, caps) ∧
    cvT.levelParams.length = us.length ∧
    (ConLeche.formerNeverZero cvT us = true ∨
      (ConLeche.formerResSort cvT.type = none ∨
        ConLeche.reservedBasisNames.contains cvT.name = false) ∧ ∃ w : Nat, w ≠ 0 ∧
        TowerEndsPt (caps.nparams + caps.nIdx)
          (evalS M φ (cvT.type.instantiateLevelParams cvT.levelParams us)) w)

/-- **The η constructor's telescope coherence** (`EtaCoherent`): a member `x` (not the point)
of the family `T` at a graded spine `ts` of parameters gives a spine `fab ts x` fitting the η
constructor `C`'s stored type at `us`. -/
@[expose] def EtaCoherentS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (T C : Name) (us : List Level) (nP : Nat) (fab : List V → V → List V) : Prop :=
  ∀ (cvC : ConstantVal) (nPc nFc : Nat) (iT : Name),
    env.find? C = some (.ctorInfo cvC nPc nFc iT) →
    ∀ (ts : List V) (x : V), ts.length = nP →
      FamFitS (M T (lv φ us)) ts → x ∈ˢ appList (M T (lv φ us)) ts → x ≠ pt →
      FitsS (teleS M φ (fab ts x).length (cvC.type.instantiateLevelParams cvC.levelParams us))
        (fab ts x)

/-! ## The fired ι contract -/

/-- The value of nested pin `i` of a rule under the recursor's rule prefix `zs` (the open
reading `denote … rP (openRev 0 rP pin)` chained along the prefix, `Term.instRevChain`). -/
@[expose] noncomputable def pinVal (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (us : List Level) (pins : List Expr) (i : Nat) (zs : List V) : V :=
  eval M φ σ₀ (pushList zs ρ₀) ((pins.getD i default).instantiateLevelParams cv.levelParams us)

/-- **The constructor residual's index pin** (`IotaIndexPin`): the constructor type's body
past its `n` binders is syntactically a spine whose trailing arguments, read under the
constructor's arguments `ys`, are the recursor's index arguments. -/
@[expose] def IotaIndexPinS (M : Name → List Nat → V) (φ : Name → Nat) (TC : Expr) (n : Nat)
    (ys : List V) (cnP mI rP : Nat) (xs : List V) : Prop :=
  ∃ (H : Expr) (cargs : List Expr), piBody n TC = Expr.mkAppN H cargs ∧
    (mI = rP ∨ cargs.length = cnP + (mI - rP)) ∧
    ∀ i, i < mI - rP →
      eval M φ σ₀ (pushList ys ρ₀) (cargs.getD (cnP + i) default) = xs.getD (rP + i) empty

/-- The index pin compared where neither side is the point (`IotaIndexPinC`). -/
@[expose] def IotaIndexPinCS (M : Name → List Nat → V) (φ : Name → Nat) (TC : Expr) (n : Nat)
    (ys : List V) (cnP mI rP : Nat) (xs : List V) : Prop :=
  ∃ (H : Expr) (cargs : List Expr), piBody n TC = Expr.mkAppN H cargs ∧
    (mI = rP ∨ cargs.length = cnP + (mI - rP)) ∧
    ∀ i, i < mI - rP →
      eval M φ σ₀ (pushList ys ρ₀) (cargs.getD (cnP + i) default) ≠ pt →
      xs.getD (rP + i) empty ≠ pt →
      eval M φ σ₀ (pushList ys ρ₀) (cargs.getD (cnP + i) default) = xs.getD (rP + i) empty

/-- The rule's constructor applied at levels `usj` to the values `ys`. -/
noncomputable abbrev ctorApp (M : Name → List Nat → V) (φ : Name → Nat) (rl : RecRule)
    (usj : List Level) (ys : List V) : V :=
  appList (M (RecRule.ctor rl) (lv φ usj)) ys

/-- The comparand levels of the rule's constructor at the recursor's levels `us`. -/
@[expose] def cmpLevels (rl : RecRule) (cnP : Nat) (cv cvj : ConstantVal) (rP : Nat)
    (us : List Level) : List Level :=
  (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP).1

/-- **A rule's parameters, read in the rule prefix** (`RuleParamsRead`): the values `ps` are
the prefix's leading values, or at a nested rule its pins under the prefix. -/
@[expose] def RuleParamsReadS (M : Name → List Nat → V) (φ : Name → Nat) (cv : ConstantVal)
    (cnP : Nat) (us : List Level) (rl : RecRule) (xs ps : List V) : Prop :=
  ps.length = cnP ∧ ∀ i, i < cnP →
    match RecRule.fire rl with
    | .nested _ pins => ps.getD i empty = pinVal M φ cv us pins i xs
    | _ => ps.getD i empty = xs.getD i empty

/-- **A fit past unchecked leading values** (`TeleSkipFit`): `fs` fits the stored type's
telescope after its first `ps.length` binders, instantiated at `ps`. -/
@[expose] def TeleSkipFitS (M : Name → List Nat → V) (φ : Name → Nat) (T : Expr)
    (ps fs : List V) : Prop :=
  FitsS (evalTele M φ σ₀ fs.length (pushList ps ρ₀) (piBody ps.length T)) fs

/-- **The fired constructor's parameters agree with the recursor's where the constructor
application is the point** (the case-3 parameter comparison the ι step runs, `(U)`'s
antecedents; task NOTERM Gen bulk): at a `.plain` firing the parameters with the prefix's
leading values, at a `.nested` one with the pins under the prefix, wherever neither is the
point.  `RecRuleLawS` takes it as a premise of the ι equation: at a `Prop` class the
constructor's own parameters are otherwise unrelated to the recursor's, and the reduct's
application clauses fail. -/
@[expose] def ParamsAgreeS (M : Name → List Nat → V) (φ : Name → Nat) (cv : ConstantVal)
    (us : List Level) (rl : RecRule) (usj : List Level) (xs ys : List V) (cnP mI rP : Nat) :
    Prop :=
  (RecRule.fire rl = .plain → ctorApp M φ rl usj ys = pt →
    ∀ i, i < cnP → i < mI →
      ys.getD i empty ≠ pt → xs.getD i empty ≠ pt → ys.getD i empty = xs.getD i empty) ∧
  (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ctorApp M φ rl usj ys = pt →
    ∀ i, i < cnP →
      ys.getD i empty ≠ pt → pinVal M φ cv us pins i (xs.take rP) ≠ pt →
      ys.getD i empty = pinVal M φ cv us pins i (xs.take rP))

/-- **The ι case split's environment facts, one rule** (`RecRuleExtra`; see its docstring in
`Laws.lean` for the K/(S)/(T)/(P)/(U) clauses), on values. -/
@[expose] def RecRuleExtraS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    let TV := cv.type.instantiateLevelParams cv.levelParams us
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    -- K
    (isK = true → RecRule.nfields rl = 0 ∧
      ∀ (xs : List V) (a : V), xs.length = mI → FitsS (teleS M φ (mI + 1) TV) (xs ++ [a]) →
        appList (M n (lv φ us)) (xs ++ [a]) = appList (evalS M φ rhs) (xs.take rP) ∧
        SpineOk (evalS M φ rhs) (xs.take rP)) ∧
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    let cmp := cmpLevels rl cnP cv cvj rP us
    -- the constructor's arity
    (cvj.type.stripPis (cnP + RecRule.nfields rl)).isSome = true ∧
    (isK = false →
    -- (S)
    (FamNZS env M φ cvj cmp →
      ∀ (xs : List V) (a : V), xs.length = mI → FitsS (teleS M φ (mI + 1) TV) (xs ++ [a]) →
        a ≠ pt) ∧
    -- (T)
    (FamNZS env M φ cvj cmp →
      ∀ usj : List Level, usj.length = cvj.levelParams.length →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      ∀ (xs ys : List V), xs.length = mI → ys.length = cnP + RecRule.nfields rl →
        FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
        FitsS (teleS M φ ys.length TVj) ys →
        SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
        ctorApp M φ rl usj ys ≠ pt →
        ∃ (usj' : List Level) (ys' : List V),
          usj'.length = cvj.levelParams.length ∧
          Level.substFn φ cvj.levelParams usj' = Level.substFn φ cvj.levelParams cmp ∧
          ys'.length = ys.length ∧ ys'.drop cnP = ys.drop cnP ∧
          FitsS (teleS M φ ys'.length (cvj.type.instantiateLevelParams cvj.levelParams usj'))
            ys' ∧
          SpineOk (M (RecRule.ctor rl) (lv φ usj')) ys' ∧
          ctorApp M φ rl usj' ys' = ctorApp M φ rl usj ys) ∧
    ∀ usj : List Level, usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams cmp →
    let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
    -- (P)
    (∀ (xs : List V) (a : V), xs.length = mI → FitsS (teleS M φ (mI + 1) TV) (xs ++ [a]) →
        a = pt →
      ∀ ys : List V, FitsS (teleS M φ ys.length TVj) ys → ys.length = cnP + RecRule.nfields rl →
        SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys → ctorApp M φ rl usj ys = pt) ∧
    -- (U)
    (∀ (xs ys : List V), xs.length = mI → ys.length = cnP + RecRule.nfields rl →
        FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
        FitsS (teleS M φ ys.length TVj) ys →
        SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
        (RecRule.fire rl = .plain → ctorApp M φ rl usj ys = pt →
          ∀ i, i < cnP → i < mI →
            ys.getD i empty ≠ pt → xs.getD i empty ≠ pt →
            ys.getD i empty = xs.getD i empty) →
        (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ctorApp M φ rl usj ys = pt →
          ∀ i, i < cnP →
            ys.getD i empty ≠ pt → pinVal M φ cv us pins i (xs.take rP) ≠ pt →
            ys.getD i empty = pinVal M φ cv us pins i (xs.take rP)) →
        (ctorApp M φ rl usj ys = pt →
          IotaIndexPinCS M φ TVj ys.length ys cnP mI rP xs) →
        ctorApp M φ rl usj ys = pt →
          IotaIndexPinS M φ TVj ys.length ys cnP mI rP xs))

/-- **A rule's constructor takes the rule's levels** (`RecRuleLevels`, already model-free). -/
@[expose] def RecRuleLevelsS (env : Env) (rl : RecRule) : Prop :=
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ConLeche.recFireLevelCount rl cvj.levelParams = cvj.levelParams.length

/-- **One rule's typing, forward** (`RecRuleFit`), on values. -/
@[expose] def RecRuleFitS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  RecRuleLevelsS env rl ∧
  ∀ us : List Level, us.length = cv.levelParams.length →
  let TV := cv.type.instantiateLevelParams cv.levelParams us
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
      (cmpLevels rl cnP cv cvj rP us) →
  let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
  ∀ (xs ps : List V), xs.length = rP → FitsS (teleS M φ rP TV) xs →
    RuleParamsReadS M φ cv cnP us rl xs ps →
    (∀ fs : List V, fs.length = RecRule.nfields rl → TeleSkipFitS M φ TVj ps fs →
      FitsS (teleS M φ ps.length TVj) ps) ∧
    ∀ (fs is : List V), fs.length = RecRule.nfields rl → is.length = mI - rP →
      FitsS (teleS M φ (ps ++ fs).length TVj) (ps ++ fs) →
      IotaIndexPinS M φ TVj (ps ++ fs).length (ps ++ fs) cnP mI rP (xs ++ is) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ is ++ [ctorApp M φ rl usj (ps ++ fs)]) ∧
        ∀ (pre idx : List Expr) (rest body : Expr) (u : Level),
          TV.stripPis rP = some (pre, rest) →
          rest.stripPis (mI - rP + 1) = some (idx, body) →
          ConLeche.motiveLevel? pre (mI - rP) body = some u →
          bodyS M φ (mI + 1) TV (xs ++ is ++ [ctorApp M φ rl usj (ps ++ fs)]) ∈ˢ
            (univ (Level.eval φ u) : V)

/-- **One rule's fired ι contract** (`RecRuleLaw`), on values: the right-hand side graded, the
nested pins graded under every fitting prefix, and the ι equation with the reduct's
application clauses wherever the recursor's and the constructor's spines fit. -/
@[expose] def RecRuleLawS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rl : RecRule) : Prop :=
  rP ≤ mI ∧
  (∀ us : List Level, us.length = cv.levelParams.length →
    let TV := cv.type.instantiateLevelParams cv.levelParams us
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    WellDenoted M φ σ₀ ρ₀ rhs ∧
    (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i < pins.length →
      ∀ zs : List V, zs.length = rP → FitsS (teleS M φ rP TV) zs →
        WellDenoted M φ σ₀ (pushList zs ρ₀)
          ((pins.getD i default).instantiateLevelParams cv.levelParams us)) ∧
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ (usj : List Level) (xs ys : List V),
      xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (ctorApp M φ rl usj ys = pt → IotaIndexPinS M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      ParamsAgreeS M φ cv us rl usj xs ys cnP mI rP →
      appList (M n (lv φ us)) (xs ++ [ctorApp M φ rl usj ys]) =
          appList (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) ∧
        SpineOk (evalS M φ rhs) (xs.take rP ++ ys.drop cnP))
  ∧ RecRuleExtraS env M φ n cv mI rP isK rl
  ∧ RecRuleFitS env M φ cv mI rP rl

/-- **The fired ι contract, keyed on every stored recursor** (`RecRules`). -/
@[expose] def RecRulesS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), env.find? n = some (.recInfo cv mI rP isK rules) →
    ∀ rl ∈ rules, RecRuleLawS env M φ n cv mI rP isK rl

/-! ## The tower projection law -/

/-- The fabricated η spine: the parameters, then the member's projections. -/
@[expose] noncomputable def etaSpine (nF : Nat) (ts : List V) (x : V) : List V :=
  ts ++ (List.range nF).map fun j => projS (j + 1) x

/-- **The structural-η law of a tower-backed family** (`TowerEtaLaw`). -/
@[expose] def TowerEtaLawS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (T : Name)
    (tbl : ProjTable) : Prop :=
  ∀ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) →
    ∀ us : List Level, us.length = tbl.levelParams.length →
      (∀ (ts : List V) (x : V), ts.length = tbl.numParams →
        FamFitS (M T (lv φ us)) ts → x ∈ˢ appList (M T (lv φ us)) ts →
        x = appList (M tbl.ctor (lv φ us)) (etaSpine tbl.numFields ts x)) ∧
      (capsT.eta = true →
        EtaCoherentS env M φ T tbl.ctor us tbl.numParams (etaSpine tbl.numFields))

/-- **One stored table's law** (`TowerTableLaw`). -/
@[expose] def TowerTableLawS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (T : Name)
    (tbl : ProjTable) : Prop :=
  (∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
    cvT.levelParams = tbl.levelParams) ∧
  TowerEtaLawS env M φ T tbl

/-- **The rows of a projection's guard** (`TowerRowsAt`): the projected field's domain and that
of every earlier field a later one uses lie in `univ u`, along every fit of the constructor
type's telescope. -/
@[expose] def TowerRowsAtS (M : Name → List Nat → V) (φ : Name → Nat) (u : Nat) (cty C : Expr)
    (nP idx : Nat) : Prop :=
  ∀ j, j ≤ idx → (j = idx ∨ ConLeche.structUsedLater cty nP j = true) →
    ∀ zs : List V, FitsS (teleS M φ (nP + j) C) zs →
      eval M φ σ₀ (pushList zs ρ₀) (piDom (nP + j) C) ∈ˢ (univ u : V)

/-- The rows at a use (`RowsAt`): read off the constructor's type at `us`, where it has the
binders. -/
@[expose] def RowsAtS (M : Name → List Nat → V) (φ : Name → Nat) (entry : ProjEntry)
    (us : List Level) (cvC : ConstantVal) (u : Nat) : Prop :=
  ((cvC.type.instantiateLevelParams cvC.levelParams us).stripPis
      (entry.numParams + entry.idx + 1)).isSome = true →
    TowerRowsAtS M φ u cvC.type (cvC.type.instantiateLevelParams cvC.levelParams us)
      entry.numParams entry.idx

/-- **The typing law's premise at a use** (`TowerGuardAt`). -/
@[expose] def TowerGuardAtS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (entry : ProjEntry) (us : List Level) (cvC : ConstantVal) : Prop :=
  (∃ cvT caps s, env.find? entry.structName = some (.indInfo cvT caps) ∧
    ConLeche.formerResSort cvT.type = some s ∧ s.isAlwaysZero = false) ∨
  RowsAtS M φ entry us cvC 0 ∨
  ∃ cvT caps u, env.find? entry.structName = some (.indInfo cvT caps) ∧
    TowerEndsPt (caps.nparams + caps.nIdx)
      (evalS M φ (cvT.type.instantiateLevelParams cvT.levelParams us)) u ∧
    (u ≠ 0 ∨ RowsAtS M φ entry us cvC u)

/-- **One tower-backed entry's projection law** (`TowerEntryLaw`): (A) the typing law — a
member `x` of the family at parameters `vs` projects into the entry's body read under
`vs ++ [x]`, graded (the projection clause `FieldOk`, the body a graded type); (B) the ι law —
the projection of a fitting constructor application, where not the point, is the field. -/
@[expose] def TowerEntryLawS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (T : Name)
    (i : Nat) (entry : ProjEntry) : Prop :=
  entry.structName = T ∧ entry.idx = i ∧ i < entry.numFields ∧
  (∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
    cvT.levelParams = entry.levelParams) ∧
  ∃ (cvC : ConstantVal) (iT : Name),
    env.find? entry.ctor = some (.ctorInfo cvC entry.numParams entry.numFields iT) ∧
    cvC.levelParams = entry.levelParams ∧
    ∀ us : List Level, us.length = entry.levelParams.length →
      let body := entry.body.instantiateLevelParams entry.levelParams us
      -- (A) the typing law
      (∀ (vs : List V) (x : V), vs.length = entry.numParams →
        SpineOk (M T (lv φ us)) vs → appList (M T (lv φ us)) vs ≠ pt →
        x ∈ˢ appList (M T (lv φ us)) vs →
        (TowerGuardAtS env M φ entry us cvC ∨ x ≠ pt) →
        FieldOk (i + 1) x ∧ WellDenotedTy M φ σ₀ (pushList (vs ++ [x]) ρ₀) body ∧
          ConLeche.field (i + 1) x ∈ˢ eval M φ σ₀ (pushList (vs ++ [x]) ρ₀) body) ∧
      -- (B) the ι law
      (∀ ys : List V, ys.length = entry.numParams + entry.numFields →
        SpineOk (M entry.ctor (lv φ us)) ys →
        FitsS (teleS M φ ys.length (cvC.type.instantiateLevelParams cvC.levelParams us)) ys →
        ConLeche.field (i + 1) (appList (M entry.ctor (lv φ us)) ys) ≠ pt →
        ConLeche.field (i + 1) (appList (M entry.ctor (lv φ us)) ys) =
          ys.getD (entry.numParams + i) empty)

/-- **The tower projection law** (`TowerOk`). -/
structure TowerOkS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop where
  table : ∀ (T : Name) (tbl : ProjTable), env.findTable? T = some tbl →
    TowerTableLawS env M φ T tbl
  entry : ∀ (T : Name) (i : Nat) (entry : ProjEntry), env.findProj? T i = some entry →
    TowerEntryLawS env M φ T i entry

end ConLeche.Model
