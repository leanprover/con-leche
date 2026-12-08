module

public import ConLeche.Semantics.EvalKit
public import ConLeche.Semantics.DivModEval
import ConLeche.Verify.ProjTele
public import ConLeche.Verify.EnvGuards
public import ConLeche.Kernel.Install
public import ConLeche.Verify.ByteOpFrag
import ConLeche.Verify.EnvWF
public import ConLeche.SetModel.Tower

public section

/-!
# The environment laws on values (task NOTERM, L2)

The laws an environment model satisfies, over the public model `M : Name → List Nat → V` and
`eval` (`ConLeche/IsModel.lean`, `Semantics/Eval*.lean`).  A stored term is read by its value
`evalS M φ (T.instantiateLevelParams lps us)` (at `σ₀`, `ρ₀`: a stored term is closed and
free-variable-free) and a constant by `M c (lv φ us)`; a spine is a list of values, its
application `appList`, its application clauses `SpineOk`; a fit against a stored ∀-telescope is
`FitsS (teleS M φ n T) xs` (`Semantics/EvalTele.lean`) with residual `bodyS M φ n T xs`; an open
pin at depth `rP` along a prefix `xs` is the pin read under the prefix pushed
(`eval … (pushList xs ρ₀) P`).  (Task NOTERM, L2: these are the old Term-reading laws,
restated clause by clause.)

**Positional or per-use.**  `EnvModel.const_ty`/`defn` are positional (`Level.assign ps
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
@[expose] def NatHeads (env : Env) (M : Name → List Nat → V) : Prop :=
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
@[expose] def NatOps (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.natOpNames, ∀ ci, env.find? c = some ci →
    ConLeche.natOpGuard env c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true ∧
    ∀ eq ∈ ConLeche.natOpEquations 0 c, ∀ (φ : Name → Nat) (x y : V),
      x ∈ˢ M ConLeche.natName [] → y ∈ˢ M ConLeche.natName [] →
      eval M φ (natVars x y) ρ₀ eq.1 = eval M φ (natVars x y) ρ₀ eq.2

/-- The valuation of the three variables the byte array operations' recurrences are stated at
(`byteOpEquations 0`: `fvar 0 : UInt8`, `fvar 1 : List UInt8`, `fvar 2 : Nat`). -/
@[expose] noncomputable def byteVars (x l i : V) : Nat → V := setF (setF (setF σ₀ 0 x) 1 l) 2 i

/-- **The certified byte array operations' recurrence law** (`ByteOps`, lean4#16917): keyed on
the stored name, the names its install guard read stored, its pinned type kept, and every
defining equation an equation of values at every byte, byte list and `Nat` value (the byte list
unread, and unconstrained, by `UInt8.ofNat`'s, whose guard reads no `List`). -/
@[expose] def ByteOps (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.byteOpNames, ∀ ci, env.find? c = some ci →
    (∀ n ∈ ConLeche.byteOpReads c, (env.find? n).isSome = true) ∧
    ConLeche.Verify.byteOpPinnedOk env c = true ∧
    ∀ eq ∈ ConLeche.byteOpEquations 0 c, ∀ (φ : Name → Nat) (x l i : V),
      x ∈ˢ M ConLeche.uint8Name [] →
      (c ≠ ConLeche.uint8OfNatName →
        l ∈ˢ SetTheory.app (M ConLeche.listName [0]) (M ConLeche.uint8Name [])) →
      i ∈ˢ M ConLeche.natName [] →
      eval M φ (byteVars x l i) ρ₀ eq.1 = eval M φ (byteVars x l i) ρ₀ eq.2

/-- **The string literal's law** (`StrLaw`, task #657): where `String` is the structure of
`String.ofByteArray` (`strTableOk`: the table the declaration storing `String` checked), that
declaration's gate held — the string literal's constants stored, `ByteArray.IsValidUTF8` at its
pinned type — and the UTF-8 bytes of every Lean string are valid: the point lies in
`ByteArray.IsValidUTF8`'s value at their byte array literal (the UTF-8 certificates,
`Model/StrCert.lean`). -/
@[expose] def StrLaw (env : Env) (M : Name → List Nat → V) : Prop :=
  ConLeche.strTableOk env = true →
    ConLeche.strLitStored env = true ∧
    ConLeche.isValidUTF8TyOk (env.find? ConLeche.byteArrayIsValidUTF8Name) = true ∧
    ∀ s : String, pt ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteLitVal M s.toUTF8)

/-! ### The old string-literal rule's two laws (task #662)

The rule `Red.strOfList` needs `String.ofList [Char.ofNat c₁, …]` to mean the literal.  That
reads two records, neither a dependency of the other, so the law is two laws, each established
at its own name's install from its own certificates and each reading the model only at its
name and its `ofListFootprint`: `String.ofList` of a list of characters whose code points are a
string's is the string (`StrOfListLaw`), and `Char.ofNat` of a valid code point is a character
of that code point (`CharOfNatLaw`).  `ofListLaw_of` assembles the rule's law. -/

/-- **A character value's code point** (`charCode`'s value, `c.val.toBitVec.toFin.val`): the
four tower fields. -/
@[expose] noncomputable def charCodeV (x : V) : V :=
  ConLeche.field 1 (ConLeche.field 1 (ConLeche.field 1 (ConLeche.field 1 x)))

/-- A list of character values, built by `List.cons.{0} Char` from `List.nil.{0} Char`. -/
@[expose] noncomputable def charListV (M : Name → List Nat → V) (xs : List V) : V :=
  xs.foldr (init := SetTheory.app (M ConLeche.listNilName [0]) (M ConLeche.charName []))
    fun x acc => SetTheory.app (SetTheory.app (SetTheory.app (M ConLeche.listConsName [0])
      (M ConLeche.charName [])) x) acc

/-- Its application clauses. -/
@[expose] def CharListVOk (M : Name → List Nat → V) : List V → Prop
  | [] => AppliesTo (M ConLeche.listNilName [0]) (M ConLeche.charName [])
  | x :: xs =>
    AppliesTo (M ConLeche.listConsName [0]) (M ConLeche.charName []) ∧
    AppliesTo (SetTheory.app (M ConLeche.listConsName [0]) (M ConLeche.charName [])) x ∧
    CharListVOk M xs ∧
    AppliesTo (SetTheory.app (SetTheory.app (M ConLeche.listConsName [0])
      (M ConLeche.charName [])) x) (charListV M xs)

/-- **Character values fitting a list of characters**: one per character, each a character value
whose code point is the character's. -/
@[expose] def CharsFit (M : Name → List Nat → V) : List V → List Char → Prop
  | [], [] => True
  | x :: xs, c :: cs =>
    (x ∈ˢ M ConLeche.charName [] ∧ charCodeV x = natLitVal M c.toNat) ∧ CharsFit M xs cs
  | _, _ => False

/-- **`String.ofList`'s meaning** (valued `f`): on a list of characters whose code points are
the characters of a Lean string `s`, it is graded and means the literal `s`. -/
@[expose] def StrOfListBody (M : Name → List Nat → V) (f : V) : Prop :=
  ∀ (s : String) (xs : List V), CharsFit M xs s.toList →
    CharListVOk M xs ∧ AppliesTo f (charListV M xs) ∧
      SetTheory.app f (charListV M xs) = ConLeche.strLitVal M s

/-- **`Char.ofNat`'s meaning** (valued `g`): at a valid code point `n` it is graded, a
character, and its code point is `n`. -/
@[expose] def CharOfNatBody (M : Name → List Nat → V) (g : V) : Prop :=
  ∀ n : Nat, (n < 0xd800 ∨ 0xdfff < n ∧ n < 0x110000) →
    NatLitOk M n ∧ AppliesTo g (natLitVal M n) ∧
      SetTheory.app g (natLitVal M n) ∈ˢ M ConLeche.charName [] ∧
      charCodeV (SetTheory.app g (natLitVal M n)) = natLitVal M n

/-- **`String.ofList`'s law** (task #662): where it is stored as a level-free definition
`List Char → String`, its certificates' footprint is stored and it means `StrOfListBody`
(`Model/OfListCert.lean`, from its own certificates). -/
@[expose] def StrOfListLaw (env : Env) (M : Name → List Nat → V) : Prop :=
  ConLeche.stringOfListOk (env.find? ConLeche.stringOfListName) = true →
    (∀ d ∈ ConLeche.ofListFootprint ConLeche.stringOfListName, (env.find? d).isSome = true) ∧
    StrOfListBody M (M ConLeche.stringOfListName [])

/-- **`Char.ofNat`'s law** (task #662): where it is stored as a level-free definition
`Nat → Char`, its certificates' footprint is stored and it means `CharOfNatBody`
(`Model/OfListCert.lean`, from its own certificates). -/
@[expose] def CharOfNatLaw (env : Env) (M : Name → List Nat → V) : Prop :=
  ConLeche.charOfNatOk (env.find? ConLeche.charOfNatName) = true →
    (∀ d ∈ ConLeche.ofListFootprint ConLeche.charOfNatName, (env.find? d).isSome = true) ∧
    CharOfNatBody M (M ConLeche.charOfNatName [])

/-- **The pin-certified WF operations' guarded recurrences** (`DivMod`): the value-generic
`DivModClausesV` at the model's level-free constants. -/
@[expose] def DivMod (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.natDivModNames, ∀ ci, env.find? c = some ci →
    ConLeche.natOpGuard env c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true ∧
    ∀ x y : V, x ∈ˢ M ConLeche.natName [] → y ∈ˢ M ConLeche.natName [] →
      ConLeche.Semantics.DivModClausesV V (fun n => M n []) c x y

/-- **The `Eq` law** (`EqLaw`): at the stored `Eq`'s level value `u`, applied to a type of
`Sort u` and two members, `Eq` is the equation's truth value, with its application clauses
(the grading of the spine: `WD_mkAppN_iff`). -/
@[expose] def EqLaw (env : Env) (M : Name → List Nat → V) : Prop :=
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
@[expose] def ReduceOps (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ c ∈ ConLeche.reduceOpNames, ∀ cv : ConstantVal,
    env.find? c = some (.axiomInfo cv) →
    ConstantVal.matchesPin cv (ConLeche.reduceOpCvA c) = true →
    (env.find? (ConLeche.reduceElemName c)).isSome = true ∧
    ∀ x : V, x ∈ˢ M (ConLeche.reduceElemName c) [] → SetTheory.app (M c []) x = x

/-! ## The family facts -/

/-- **A graded spine at a family's leaf** (`FamFit`): its application clauses hold and the
application is not the point. -/
@[expose] def FamFit (L : V) (ts : List V) : Prop :=
  SpineOk L ts ∧ appList L ts ≠ pt

/-- **The family a constructor's type concludes in**, read off the type (`ctorTypeFamily`,
model-free). -/
@[expose] def ctorTypeFamily (find? : Name → Option ConstantInfo) (cvj : ConstantVal) :
    Option (ConstantVal × IndCaps) :=
  match cvj.type.piResult.getAppFn with
  | .const T _ => ConLeche.ctorFamily find? T
  | _ => none

/-- **What the ι case split's `false` establishes** (`FamNZ`): the family a constructor
concludes in is never `Prop` at the levels `us` — its sort is syntactically never zero, or its
stored type's value is a tower over a universe above `0`. -/
@[expose] def FamNZ (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cvj : ConstantVal) (us : List Level) : Prop :=
  ∃ cvT caps, ctorTypeFamily env.find? cvj = some (cvT, caps) ∧
    cvT.levelParams.length = us.length ∧
    (ConLeche.formerNeverZero cvT us = true ∨
      (ConLeche.formerResSort cvT.type = none ∨
        ConLeche.reservedBasisNames.contains cvT.name = false) ∧ ∃ w : Nat, w ≠ 0 ∧
        TowerEndsPt (caps.nparams + caps.nIdx)
          (evalS M φ (cvT.type.instantiateLevelParams cvT.levelParams us)) w)

/-- **The η constructor's telescope coherence** (`EtaCoherent`): a member `x` (not the point)
of the family `T` at a graded spine `ts` of parameters gives a spine `fab ts x` fitting the η
constructor `C`'s stored type at `us`. -/
@[expose] def EtaCoherent (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (T C : Name) (us : List Level) (nP : Nat) (fab : List V → V → List V) : Prop :=
  ∀ (cvC : ConstantVal) (nPc nFc : Nat) (iT : Name),
    env.find? C = some (.ctorInfo cvC nPc nFc iT) →
    ∀ (ts : List V) (x : V), ts.length = nP →
      FamFit (M T (lv φ us)) ts → x ∈ˢ appList (M T (lv φ us)) ts → x ≠ pt →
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
@[expose] def IotaIndexPin (M : Name → List Nat → V) (φ : Name → Nat) (TC : Expr) (n : Nat)
    (ys : List V) (cnP mI rP : Nat) (xs : List V) : Prop :=
  ∃ (H : Expr) (cargs : List Expr), piBody n TC = Expr.mkAppN H cargs ∧
    (mI = rP ∨ cargs.length = cnP + (mI - rP)) ∧
    ∀ i, i < mI - rP →
      eval M φ σ₀ (pushList ys ρ₀) (cargs.getD (cnP + i) default) = xs.getD (rP + i) empty

/-- The index pin compared where neither side is the point (`IotaIndexPinC`). -/
@[expose] def IotaIndexPinC (M : Name → List Nat → V) (φ : Name → Nat) (TC : Expr) (n : Nat)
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
@[expose] def RuleParamsRead (M : Name → List Nat → V) (φ : Name → Nat) (cv : ConstantVal)
    (cnP : Nat) (us : List Level) (rl : RecRule) (xs ps : List V) : Prop :=
  ps.length = cnP ∧ ∀ i, i < cnP →
    match RecRule.fire rl with
    | .nested _ pins => ps.getD i empty = pinVal M φ cv us pins i xs
    | _ => ps.getD i empty = xs.getD i empty

/-- **A fit past unchecked leading values** (`TeleSkipFit`): `fs` fits the stored type's
telescope after its first `ps.length` binders, instantiated at `ps`. -/
@[expose] def TeleSkipFit (M : Name → List Nat → V) (φ : Name → Nat) (T : Expr)
    (ps fs : List V) : Prop :=
  FitsS (evalTele M φ σ₀ fs.length (pushList ps ρ₀) (piBody ps.length T)) fs

/-- **The fired constructor's parameters agree with the recursor's where the constructor
application is the point** (the case-3 parameter comparison the ι step runs, `(U)`'s
antecedents; task NOTERM Gen bulk): at a `.plain` firing the parameters with the prefix's
leading values, at a `.nested` one with the pins under the prefix, wherever neither is the
point.  `RecRuleLaw` takes it as a premise of the ι equation: at a `Prop` class the
constructor's own parameters are otherwise unrelated to the recursor's, and the reduct's
application clauses fail. -/
@[expose] def ParamsAgree (M : Name → List Nat → V) (φ : Name → Nat) (cv : ConstantVal)
    (us : List Level) (rl : RecRule) (usj : List Level) (xs ys : List V) (cnP mI rP : Nat) :
    Prop :=
  (RecRule.fire rl = .plain → ctorApp M φ rl usj ys = pt →
    ∀ i, i < cnP → i < mI →
      ys.getD i empty ≠ pt → xs.getD i empty ≠ pt → ys.getD i empty = xs.getD i empty) ∧
  (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ctorApp M φ rl usj ys = pt →
    ∀ i, i < cnP →
      ys.getD i empty ≠ pt → pinVal M φ cv us pins i (xs.take rP) ≠ pt →
      ys.getD i empty = pinVal M φ cv us pins i (xs.take rP))

/-- **The ι case split's environment facts, one rule** (`RecRuleExtra`): the K, (S), (T),
(P) and (U) clauses, on values. -/
@[expose] def RecRuleExtra (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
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
    (FamNZ env M φ cvj cmp →
      ∀ (xs : List V) (a : V), xs.length = mI → FitsS (teleS M φ (mI + 1) TV) (xs ++ [a]) →
        a ≠ pt) ∧
    -- (T)
    (FamNZ env M φ cvj cmp →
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
          IotaIndexPinC M φ TVj ys.length ys cnP mI rP xs) →
        ctorApp M φ rl usj ys = pt →
          IotaIndexPin M φ TVj ys.length ys cnP mI rP xs))

/-- **A rule's constructor takes the rule's levels** (`RecRuleLevels`, already model-free). -/
@[expose] def RecRuleLevels (env : Env) (rl : RecRule) : Prop :=
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ConLeche.recFireLevelCount rl cvj.levelParams = cvj.levelParams.length

/-- **One rule's typing, forward** (`RecRuleFit`), on values. -/
@[expose] def RecRuleFit (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  RecRuleLevels env rl ∧
  ∀ us : List Level, us.length = cv.levelParams.length →
  let TV := cv.type.instantiateLevelParams cv.levelParams us
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
      (cmpLevels rl cnP cv cvj rP us) →
  let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
  ∀ (xs ps : List V), xs.length = rP → FitsS (teleS M φ rP TV) xs →
    RuleParamsRead M φ cv cnP us rl xs ps →
    (∀ fs : List V, fs.length = RecRule.nfields rl → TeleSkipFit M φ TVj ps fs →
      FitsS (teleS M φ ps.length TVj) ps) ∧
    ∀ (fs is : List V), fs.length = RecRule.nfields rl → is.length = mI - rP →
      FitsS (teleS M φ (ps ++ fs).length TVj) (ps ++ fs) →
      IotaIndexPin M φ TVj (ps ++ fs).length (ps ++ fs) cnP mI rP (xs ++ is) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ is ++ [ctorApp M φ rl usj (ps ++ fs)])

/-- **One rule's fired ι contract** (`RecRuleLaw`), on values: the right-hand side graded, the
nested pins graded under every fitting prefix, and the ι equation with the reduct's
application clauses wherever the recursor's and the constructor's spines fit. -/
@[expose] def RecRuleLaw (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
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
      (ctorApp M φ rl usj ys = pt → IotaIndexPin M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      ParamsAgree M φ cv us rl usj xs ys cnP mI rP →
      appList (M n (lv φ us)) (xs ++ [ctorApp M φ rl usj ys]) =
          appList (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) ∧
        SpineOk (evalS M φ rhs) (xs.take rP ++ ys.drop cnP))
  ∧ RecRuleExtra env M φ n cv mI rP isK rl
  ∧ RecRuleFit env M φ cv mI rP rl

/-- **The fired ι contract, keyed on every stored recursor** (`RecRules`). -/
@[expose] def RecRules (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), env.find? n = some (.recInfo cv mI rP isK rules) →
    ∀ rl ∈ rules, RecRuleLaw env M φ n cv mI rP isK rl

/-! ## The tower projection law -/

/-- The fabricated η spine: the parameters, then the member's projections. -/
@[expose] noncomputable def etaSpine (nF : Nat) (ts : List V) (x : V) : List V :=
  ts ++ (List.range nF).map fun j => projS (j + 1) x

/-- **The structural-η law of a tower-backed family** (`TowerEtaLaw`). -/
@[expose] def TowerEtaLaw (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (T : Name)
    (tbl : ProjTable) : Prop :=
  ∀ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) →
    ∀ us : List Level, us.length = tbl.levelParams.length →
      (∀ (ts : List V) (x : V), ts.length = tbl.numParams →
        FamFit (M T (lv φ us)) ts → x ∈ˢ appList (M T (lv φ us)) ts →
        x = appList (M tbl.ctor (lv φ us)) (etaSpine tbl.numFields ts x)) ∧
      (capsT.eta = true →
        EtaCoherent env M φ T tbl.ctor us tbl.numParams (etaSpine tbl.numFields))

/-- **One stored table's law** (`TowerTableLaw`). -/
@[expose] def TowerTableLaw (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (T : Name)
    (tbl : ProjTable) : Prop :=
  (∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
    cvT.levelParams = tbl.levelParams) ∧
  TowerEtaLaw env M φ T tbl

/-- **The rows of a projection's guard** (`TowerRowsAt`): the projected field's domain and that
of every earlier field a later one uses lie in `univ u`, along every fit of the constructor
type's telescope. -/
@[expose] def TowerRowsAt (M : Name → List Nat → V) (φ : Name → Nat) (u : Nat) (cty C : Expr)
    (nP idx : Nat) : Prop :=
  ∀ j, j ≤ idx → (j = idx ∨ ConLeche.structUsedLater cty nP j = true) →
    ∀ zs : List V, FitsS (teleS M φ (nP + j) C) zs →
      eval M φ σ₀ (pushList zs ρ₀) (piDom (nP + j) C) ∈ˢ (univ u : V)

/-- The rows at a use (`RowsAt`): read off the constructor's type at `us`, where it has the
binders. -/
@[expose] def RowsAt (M : Name → List Nat → V) (φ : Name → Nat) (entry : ProjEntry)
    (us : List Level) (cvC : ConstantVal) (u : Nat) : Prop :=
  ((cvC.type.instantiateLevelParams cvC.levelParams us).stripPis
      (entry.numParams + entry.idx + 1)).isSome = true →
    TowerRowsAt M φ u cvC.type (cvC.type.instantiateLevelParams cvC.levelParams us)
      entry.numParams entry.idx

/-- **The typing law's premise at a use** (`TowerGuardAt`). -/
@[expose] def TowerGuardAt (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (entry : ProjEntry) (us : List Level) (cvC : ConstantVal) : Prop :=
  (∃ cvT caps s, env.find? entry.structName = some (.indInfo cvT caps) ∧
    ConLeche.formerResSort cvT.type = some s ∧ s.isAlwaysZero = false) ∨
  RowsAt M φ entry us cvC 0 ∨
  ∃ cvT caps u, env.find? entry.structName = some (.indInfo cvT caps) ∧
    TowerEndsPt (caps.nparams + caps.nIdx)
      (evalS M φ (cvT.type.instantiateLevelParams cvT.levelParams us)) u ∧
    (u ≠ 0 ∨ RowsAt M φ entry us cvC u)

/-- **One tower-backed entry's projection law** (`TowerEntryLaw`): (A) the typing law — a
member `x` of the family at parameters `vs` projects into the entry's body read under
`vs ++ [x]`, graded (the projection clause `FieldOk`, the body a graded type); (B) the ι law —
the projection of a fitting constructor application, where not the point, is the field. -/
@[expose] def TowerEntryLaw (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (T : Name)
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
        (TowerGuardAt env M φ entry us cvC ∨ x ≠ pt) →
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
structure TowerOk (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop where
  table : ∀ (T : Name) (tbl : ProjTable), env.findTable? T = some tbl →
    TowerTableLaw env M φ T tbl
  entry : ∀ (T : Name) (i : Nat) (entry : ProjEntry), env.findProj? T i = some entry →
    TowerEntryLaw env M φ T i entry

end ConLeche.Model
