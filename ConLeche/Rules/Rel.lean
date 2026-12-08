module

public import ConLeche.Kernel.CoreDefs

@[expose] public section

/-!
# The rules tier: a relational description of the core checker (task #305)

The moves the `.verified` core checker makes, as mutually inductive
relations over the checker's own `Expr`, indexed by the environment and
the opening depth `d` (an `fvar` carries its type, so there is no context
list; a binder opens with `.fvar d ty` at depth `d + 1`, exactly as the
checker does):

* `Red env d e e'` — one relation for `whnfCore` and the `whnf` loop: β,
  ζ, ι with the stuck-major rescues, the projection
  rule, literal acceleration, δ, the two literal expansions, and the
  congruences the bodies recurse through (`appFn`, `projArg`).  `refl`
  and `trans` are constructors: a reduction is a denotation identity,
  so chaining costs nothing semantically, and the checker's loops and
  the major's preparation are chains.
* `DefEq env d a b` — definitional equality.  **No `trans`** (ruling 1):
  every non-leaf rule carries a further `DefEq` premise modelling the
  recursive structure of `isDefEq` — `redL` is "reduce the left side,
  then the continuation is definitionally equal", and with `Red` holding
  δ and the literal steps it is every continuation of the lazy-delta
  loop at once.  `symm` is a constructor; the right-hand variants of
  the one-sided rules are derived (`ConLeche/Rules/Derived.lean`).
* `DefEqLams env d a b` — λ-congruence of two λ-telescopes (task #349):
  domains at every level, the opened bodies' FULL-grade types compared
  at the innermost level only (`inner`/`outer`).
* `DefEqExpand env d a b T` — two sides of one type compared after
  their η-expansion along the type's binders (task #515).
* `RecEtaTele env d f T e` — a side η-expanded along its type and
  reduced, abstracted back to a λ (task #632).
* `UnitLike env d T`, `UnitFields env d tele n` — official's
  `is_unit_like` (task #515): a ∀ with a unit-like codomain, or an η
  family whose fields (possibly none) are propositions or unit-like.
* `Infer env g d e t` — type inference at a grade `g` (`Grade.full` for
  the front door, `Grade.io` for the infer-only lane).  The grade
  propagates to the recursive premises as `CoreFns.ioView` does.  The
  io grade is Lean's `infer_only` (task #346; the fragment's `InferIO`,
  `whitepaper/Fragment/IOGrade.lean`): the application rule runs no
  argument certificate, the λ rule no domain-sort check, the `let` rule
  no check of the value (the `g = .full →` premises).  Its claim is the
  hereditary `IORel`, keyed on the type's syntax, not membership.
* `CertsF env d T args` — `iotaCertsFull`: the full-grade telescope
  certificate of ι's case 3.
* `DefEqList env d as bs` — `defEqList`, pairwise.

**Premise discipline.**  Each rule's premises are the certificates the
`.verified` checker runs at the cited site — the sub-runs (`Infer`,
`DefEq`, `Red`, the list walks) and the Boolean guards that determine
the *shape* of the conclusion (the stored data read, the arity tests,
the level checks).  Pure dispatch guards that only select a branch and
contribute nothing to the conclusion's shape or to soundness are not
premises (the `a == b` fast path, `headIsProj`, `notProofFast`,
`isCtorApp`), so the relation is a superset of the run relation, and
every rule is sound on its own.  No mode index: the relation describes
the `.verified` checker.

**Binders are a domain and a body.**  The λ/∀ nodes the rules mention
are `(type body)`: λ/∀ congruence and inference compare domains and
bodies only, β has no premise, and a telescope walk checks the arity
alone (`teleArityOk`).

Scoping (`WScoped`, `looseBVarsBounded`, `LeavesBounded`, `CtxOk`) and
readability (`denote … = some _`) are NOT part of the inductive;
they are premises of the semantic soundness theorems
(`ConLeche/Model/Rules/*`), whose motives conclude the reduct's and the
inferred type's frame and reading (`Model/Rules/Motive.lean`).

Every rule's docstring cites its checker site in
`ConLeche/Kernel/Core.lean` (`Core.lean:N` below).  The checker is the
source of truth; a premise that reads wrong against the cited body is
a finding.

The bridge `run ⇒ derivation` is `ConLeche/Verify/Rules/*`; the
soundness `derivation ⇒ P currency` is `ConLeche/Model/Rules/*`.  This
module and its siblings under `ConLeche/Rules/` import the checker's
*definitions* (`Kernel/CoreDefs`: the fuel-free, monad-free helpers
the rules name) and never the bodies, the knot's entry points or the
knot — `tests/layering.sh`'s rules clause is the fence.
-/

namespace ConLeche.Rules

/-- The inference grade: `full` is the declaration front door
(`inferBody`, official's `infer_type_core(e, infer_only = false)`),
`io` the infer-only lane (`inferBodyIO`). -/
inductive Grade where
  | full
  | io
  deriving DecidableEq, Repr

/-- The fourteen binary `Nat` operations `reduceNat` accelerates
(`Kernel/Core.lean`; official `reduce_nat`, `type_checker.cpp:639-668`):
the six structural ones and the eight pin-certified WF ones. -/
def natBinOpNames : List Name :=
  [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName] ++
    natDivModNames

mutual

/-- **Reduction**: the head steps of `whnfCore` and the `whnf` loop,
chained. -/
inductive Red (env : Env) : Nat → Expr → Expr → Prop where
  /-- Every `pure e` exit: the value clauses of `whnfCoreBody`
  (`Kernel/Core.lean`), the stuck fallbacks (`:1003`, `:1033-1035`),
  an uncertified redex (`:1001`), `iotaRec = none` (`:1003`), the
  loop's fixpoint (`whnfStep`'s `pure e₁`, `:1088`). -/
  | refl {d : Nat} {e : Expr} : Red env d e e
  /-- The recursive `whnfCore` continuations after β/ι/proj
  (`Core.lean:990`, `:997`, `:1002`, `:1033`), the `whnf` loop
  (`whnfLoop`, `:1091-1095`), and the major's preparation chain
  (`prepareMajor`, `:785-807`). -/
  | trans {d : Nat} {e₁ e₂ e₃ : Expr} :
      Red env d e₁ e₂ → Red env d e₂ e₃ → Red env d e₁ e₃
  /-- Head normalisation inside an application (`whnfCoreBody`'s
  `.app` clause, `Kernel/Core.lean`: `whnfCore f` before the redex
  tests). -/
  | appFn {d : Nat} {f f' a : Expr} :
      Red env d f f' → Red env d (.app f a) (.app f' a)
  /-- Reduction of a projection's scrutinee (`whnfCoreBody`'s `.proj`
  clause, `Kernel/Core.lean`: `whnf pe`). -/
  | projArg {d : Nat} {sn : Name} {i : Nat} {e e' : Expr} :
      Red env d e e' → Red env d (.proj sn i e) (.proj sn i e')
  /-- **β** (`whnfCoreBody`'s `.app` clause, `Kernel/Core.lean`): a λ
  applied reduces to its body at the argument, at every binder, with
  **no certificate** — Lean's own β (`whnf_core`).  Its conditional
  soundness (`Red.beta_sound`, `Model/Rules/RedSound.lean`) needs no
  premise: a reduction claims nothing of a redex that is the point, and
  a redex that is not the point has a λ that is not the point, a graph,
  which determines its domain, so the argument lies in it. -/
  | beta {d : Nat} {ty body a : Expr} :
      Red env d (.app (.lam ty body) a) (body.instantiate1 a)
  /-- **ζ** (official `whnf_core`'s `let` case): a `let` reduces to its
  body at its value, by substitution, with no certificate — the
  substitution is an identity at every valuation (`Red.zeta_sound`,
  `Model/Rules/RedSound.lean`). -/
  | zeta {d : Nat} {ty v body : Expr} :
      Red env d (.letE ty v body) (body.instantiate1 v)
  /-- **δ** (`whnfStep`, `Kernel/Core.lean`; also every unfolding of
  `lazyDeltaStep`): one definition unfolded
  at the head.  A theorem never unfolds (`unfoldDefinition`). -/
  | delta {d : Nat} {e e' : Expr} :
      unfoldDefinition env e = some e' → Red env d e e'
  /-- A `Nat`-literal major converts to constructor form, one layer
  (`prepareMajor`'s `litToCtorIfNat`, `Kernel/Core.lean`). -/
  | natLit {d : Nat} {n : Nat} :
      natLitStored env = true →
      Red env d (.lit (.natVal n)) (natLitToConstructor n)
  /-- **A string literal's projection** (lean4#16917; `litProj?`, `reduceProjCore`,
  `Kernel/Core.lean`): field 0 of `String` at a string literal is the byte array literal of its
  UTF-8 bytes. -/
  | strProj {d : Nat} {s : String} :
      strLitStored env = true → strTableOk env = true →
      Red env d (.proj stringName 0 (.lit (.strVal s))) (.lit (.byteArrayVal s.toUTF8))
  /-- A string literal against a `String.ofList` application: its old constructor form
  (`strOfListExpand`, task #662), where `ofListOn` holds. -/
  | strOfList {d : Nat} {s : String} :
      ofListOn env = true →
      Red env d (.lit (.strVal s)) (strLitOfList s)
  /-- **A byte array literal's projection** (lean4#16917; `litProj?`, `reduceProjCore`,
  `Kernel/Core.lean`): field 0 of `ByteArray` at a byte array literal is its field
  `Array.mk.{0} UInt8 [UInt8.ofNat (lit b₁), …]`. -/
  | byteProj {d : Nat} {b : ByteArray} :
      byteLitStored env = true → byteTableOk env = true →
      Red env d (.proj byteArrayName 0 (.lit (.byteArrayVal b))) (byteLitData b)
  /-- **`Nat.succ` packing** (`reduceNat`, `Kernel/Core.lean`): the
  argument reduces to a literal reading. -/
  | natSucc {d : Nat} {a w : Expr} {n : Nat} :
      natLitStored env = true →
      Red env d a w → rawNatLit? w = some n →
      Red env d (.app (.const natSuccName []) a) (.lit (.natVal (n + 1)))
  /-- **Binary `Nat` acceleration** (`reduceNat`, `Kernel/Core.lean`):
  an operation, by name, on two arguments that reduce to literal readings
  folds to `natOpResult`. -/
  | natOp {d : Nat} {c : Name} {a wa b wb r : Expr} {n₁ n₂ : Nat} :
      c ∈ natBinOpNames →
      Red env d a wa → rawNatLit? wa = some n₁ →
      Red env d b wb → rawNatLit? wb = some n₂ →
      natOpResult c n₁ n₂ = some r →
      Red env d (.app (.app (.const c []) a) b) r
  /-- **`ByteArray.size` on a byte array literal** (`reduceNat`, `Kernel/Core.lean`;
  lean4#16917): the argument reduces to a byte array literal. -/
  | byteSize {d : Nat} {a w : Expr} {b : ByteArray} :
      byteLitStored env = true →
      Red env d a w → rawByteLit? w = some b →
      Red env d (.app (.const byteArraySizeName []) a) (.lit (.natVal b.size))
  /-- **`ByteArray.getAsNat!` on a byte array literal and an index** (`reduceNat`,
  `Kernel/Core.lean`; lean4#16917): the byte at the index as a number, `0` out of bounds. -/
  | byteGet {d : Nat} {a wa i wi : Expr} {b : ByteArray} {n : Nat} :
      byteLitStored env = true →
      Red env d a wa → rawByteLit? wa = some b →
      Red env d i wi → rawNatLit? wi = some n →
      Red env d (.app (.app (.const byteArrayGetAsNatName []) a) i)
        (.lit (.natVal (byteGetAsNat b n)))
  /-- **The structural projection** `proj_i (ctor p⃗ x⃗) ↦ x_i`
  (`whnfCoreBody`'s `.proj` clause, `Kernel/Core.lean`), driven by
  the projection table, with the
  constructor telescope's syntactic arity (`projCertAt`,
  `teleArityOk`). -/
  | proj {d : Nat} {sn : Name} {i : Nat} {e : Expr} {entry : ProjEntry}
      {us : List Level} {cvC : ConstantVal} {nP nF : Nat} {induct : Name} :
      env.findProj? sn i = some entry →
      e.getAppFn = .const entry.ctor us →
      i < entry.numFields →
      e.getAppArgs.length = entry.numParams + entry.numFields →
      us.length = entry.levelParams.length →
      env.find? entry.ctor = some (.ctorInfo cvC nP nF induct) →
      (Expr.peelPis e.getAppArgs.length
        (cvC.type.instantiateLevelParams cvC.levelParams us)).isSome = true →
      Red env d (.proj sn i e) (e.getAppArgs.getD (entry.numParams + i) (.bvar 0))
  /-- **ι** (`iotaRec`, `Kernel/Core.lean`): a stored recursor
  applied to exactly its telescope, whose prepared major (the `Red`
  premise: `prepareMajor`'s whnf / literal / rescue chain) is a
  constructor application with a firing rule; the reduct is the rule's
  right-hand side's body under its `rP + nfields` λs (lean4 PR #10565's
  shape, no β-redex built), the leading arguments and the fields
  substituted.  The recursor
  telescope's syntactic arity over the redex's own spine, and (case 3
  only) the level and parameter comparisons with the rule's comparands,
  the constructor's full-grade telescope certificate and the index
  comparison are the checker's, in its order.

  **The ι case split** (task #342 L10, S5c): `IotaCaseS` at the comparand
  levels is the checker's test, the stored facts first (task #573).  A K rule, and a rule whose
  constructor's family is never `Prop` at the comparand levels (case 2),
  carry no premise about the constructor application; case 3 carries
  all four. -/
  | iota {d : Nat} {e : Expr} {c : Name} {us : List Level} {cv : ConstantVal}
      {mI rP : Nat} {isK : Bool} {rules : List RecRule} {major : Expr} {cj : Name}
      {usj : List Level} {cvj : ConstantVal} {cnP cnF : Nat} {induct : Name} {rl : RecRule}
      {residual : Expr} {c3 : Bool} :
      e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP isK rules) →
      e.getAppArgs.length = mI + 1 →
      us.length = cv.levelParams.length →
      Red env d (e.getAppArgs.getD mI (.bvar 0)) major →
      major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF induct) →
      rules.find? (fun r' => r'.ctor == cj) = some rl →
      major.getAppArgs.length = cnP + rl.nfields →
      IotaCaseS env isK induct (recFireComparands rl cnP cv.levelParams us cvj.levelParams
        e.getAppArgs rP).1 c3 →
      (c3 = true →
        Level.isEquivList usj
          (recFireComparands rl cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).1 = some true) →
      (c3 = true →
        DefEqList env d (major.getAppArgs.take cnP)
          (recFireComparands rl cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).2) →
      (Expr.peelPis e.getAppArgs.length
        (cv.type.instantiateLevelParams cv.levelParams us)).isSome = true →
      (c3 = true →
        CertsF env d (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs) →
      (c3 = true → mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs = some residual) →
      (c3 = true → mI ≠ rP →
        DefEqList env d (residual.getAppArgs.drop cnP)
          ((e.getAppArgs.take mI).drop rP)) →
      Red env d e
        (rl.iotaReduct cv.levelParams us rP (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP))
  /-- **The K rescue** (`majorToCtor`'s K branch, `Kernel/Core.lean`;
  official `to_cnstr_when_K`): at a K-flagged single-rule recursor the
  parameters-only constructor application is fabricated from the
  major's io-inferred, head-normalised type, scope-guarded, type-checked against the
  major's type (official's check; it decides whether the rescue fires; its two `tf`
  premises are not needed for consistency, `Red.rescueK_sound` reads neither, task #552),
  and equated to the major by proof irrelevance.  The last four premises are the major's half of that
  `proofIrrel` run: its io type's io sort reduces to `Prop`, so the
  major is a proof — the point at every valuation, about which a
  reduction claims nothing (task #342 L18). -/
  | rescueK {d : Nat} {major tm tmaj fab tf tp ttp : Expr} {v : Level} {recName : Name}
      {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal}
      {cnP cnF : Nat} {T : Name} {ust : List Level} {cvT : ConstantVal}
      {caps : IndCaps} :
      env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      isK = true →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) →
      env.find? T = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const T ust →
      cvj.levelParams.length = ust.length →
      cnP ≤ tmaj.getAppArgs.length →
      fab = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Infer env .io d fab tf → DefEq env d tmaj tf →
      Infer env .io d major tp → Infer env .io d tp ttp →
      Red env d ttp (.sort v) → Level.isEquiv v .zero = some true →
      Red env d major fab
  /-- **The structure-η rescue** (`majorToCtor`'s η branch,
  `Kernel/Core.lean`; official `to_cnstr_when_structure`): at an
  η-flagged single-rule recursor whose major's type is a never-`Prop`
  instance of the structure, the constructor of the major's
  projections is fabricated and scope-guarded.  No certificate: the
  major is the fabrication by the family's η law, and the fabrication
  is graded by the η constructor's telescope coherence (task #342
  L11b, `EtaCoherent`).  The constructor and the counts are the
  family's projection table's, which the η law is keyed on. -/
  | rescueEta {d : Nat} {major tm tmaj fab : Expr} {recName : Name}
      {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal}
      {cnP cnF : Nat} {T : Name} {ust : List Level} {cvT : ConstantVal}
      {caps : IndCaps} {tbl : ProjTable} :
      env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) →
      env.find? T = some (.indInfo cvT caps) →
      etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const T ust →
      tmaj.getAppArgs.length = tbl.numParams →
      ust.length = cvT.levelParams.length →
      fab = Expr.mkAppN (.const tbl.ctor ust)
        (etaFabArgsE T tmaj.getAppArgs major tbl.numFields) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Red env d major fab
  /-- **The `And` rescue** (`majorToCtor`'s `And` branch,
  `Kernel/Core.lean`; `And` only, by ruling): `And.intro a b
  (.proj And 0 h) (.proj And 1 h)` is fabricated for a stuck proof
  `h`, certified the K branch's way; the last four premises are the
  major's half of the `proofIrrel` run, as in the K branch. -/
  | rescueAnd {d : Nat} {major tm tmaj fab tf tp ttp : Expr} {v : Level} {recName : Name}
      {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal}
      {cnP cnF : Nat} {ust : List Level} {cvT : ConstantVal}
      {caps : IndCaps} :
      env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF andName) →
      env.find? andName = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const andName ust →
      tmaj.getAppArgs.length = cnP →
      cvj.levelParams.length = ust.length →
      andRescueSlots env rl.ctor cnP = true →
      fab = Expr.mkAppN (.const rl.ctor ust)
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Infer env .io d fab tf → DefEq env d tmaj tf →
      Infer env .io d major tp → Infer env .io d tp ttp →
      Red env d ttp (.sort v) → Level.isEquiv v .zero = some true →
      Red env d major fab

/-- **Definitional equality**: the verdict `true` of `isDefEq`.

**There is no `trans` rule, deliberately, and none can be added**
(task #309, the experiment recorded in DESIGN.md).  The relation is
not an equivalence on terms: it is the checker's verdict, and the
checker only ever compares terms that are well-formed *together* — a
fact the rules never state, because well-formedness (scoping, the
readability of the terms, the grading of the reading) is semantic
and may not enter this inductive.  Every rule respects one syntactic
discipline instead: **the subject of each `DefEq` premise is either a
subterm of the conclusion or is produced by an existence-form `Red` /
`Infer` premise** (a reduct, an inferred type), so the soundness proof
(`ConLeche/Model/Rules/Sound.lean`) always has the premise's terms in
hand.  `trans` is the unique rule that would break it: its middle
term comes from nowhere, and with it two rules that are each sound
alone meet — `fvar` compares free variables by index only (their
types are not compared, as the checker does not), while
`proofFast` *reads* a head's stored data to decide "definitely a
proof" — and derive `DefEq env d (.fvar i ty) (.fvar i' ty')` for
every `i`, `i'`, which no model satisfies.  The recursive-structure rules
(`redL`, `natSucc`, `eta`, `structUnit`) are therefore not a
proof-engineering convenience but what keeps the relation sound; the
one chaining that is sound, "reduce, then continue", is `redL`, and
its right-hand and δ variants are derived in `Derived.lean`. -/
inductive DefEq (env : Env) : Nat → Expr → Expr → Prop where
  /-- The syntactic fast paths (`defeqBody`, `quickDefEq`),
  the literal leaf (`:1582`), a same-index `fvar` pair is `fvar`
  below. -/
  | refl {d : Nat} {a : Expr} : DefEq env d a a
  /-- Symmetry.  Not a checker move: the constructor from which every
  right-hand-side variant of a one-sided rule is derived. -/
  | symm {d : Nat} {a b : Expr} : DefEq env d a b → DefEq env d b a
  /-- **Reduce the left side, then continue** — the recursive-structure
  rule (ruling 1).  Covers `whnfCore` of both sides (`Kernel/Core.lean`,
  with `symm`), literal acceleration (`:1517-1529`), every lazy-delta
  continuation (`:1537-1577`), and the string-literal expansion. -/
  | redL {d : Nat} {a a' b : Expr} :
      Red env d a a' → DefEq env d a' b → DefEq env d a b
  /-- Two sorts (`Core.lean:1581`). -/
  | sort {d : Nat} {u v : Level} :
      Level.isEquiv u v = some true → DefEq env d (.sort u) (.sort v)
  /-- Two free variables of the same index (`Kernel/Core.lean`).  The
  carried types are NOT compared, as the checker does not compare them:
  at a well-formed call `CtxOk` pins every opened variable's type, so
  the reading ignores them.  This is one half of why the relation has
  no `trans` (see the inductive's docstring). -/
  | fvar {d i : Nat} {ty₁ ty₂ : Expr} :
      DefEq env d (.fvar i ty₁) (.fvar i ty₂)
  /-- Two constants of the same name at equivalent levels
  (`Kernel/Core.lean`). -/
  | const {d : Nat} {n : Name} {us us' : List Level} :
      Level.isEquivList us us' = some true →
      DefEq env d (.const n us) (.const n us')
  /-- The packed zero against `Nat.zero` (`Kernel/Core.lean`; no
  support guard is read there). -/
  | natZero {d : Nat} : DefEq env d (.lit (.natVal 0)) (.const natZeroName [])
  /-- A packed successor against `Nat.succ x`: unpack one layer and
  continue (`Kernel/Core.lean`). -/
  | natSucc {d : Nat} {k : Nat} {x : Expr} :
      DefEq env d (.lit (.natVal k)) x →
      DefEq env d (.lit (.natVal (k + 1))) (.app (.const natSuccName []) x)
  /-- ∀-congruence (`quickDefEq`, `Kernel/Core.lean`): domains, then
  bodies opened with the RIGHT domain, and nothing else.  A ∀'s value
  is a function of its domain's and its fibres' values, and both are
  types, never the point, so the premises' claims apply everywhere. -/
  | forallE {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr} :
      DefEq env d ty₁ ty₂ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      DefEq env d (.forallE ty₁ body₁) (.forallE ty₂ body₂)
  /-- **λ-congruence** (`quickDefEq`'s two-λ arm, `Kernel/Core.lean`):
  the two λ-telescopes compared level by level, the bodies' types at
  the innermost level only (`DefEqLams`). -/
  | lams {d : Nat} {a b : Expr} : DefEqLams env d a b → DefEq env d a b
  /-- Per-node application congruence.  The checker's spine-wise
  congruence (`Kernel/Core.lean`) and the same-head short-circuit
  (`defeqSpine`, `:1426-1458`) are derived from it
  (`DefEq.spine`, `DefEq.constSpine`). -/
  | app {d : Nat} {f₁ a₁ f₂ a₂ : Expr} :
      DefEq env d f₁ f₂ → DefEq env d a₁ a₂ →
      DefEq env d (.app f₁ a₁) (.app f₂ a₂)
  /-- Projection congruence at the same table slot (`Kernel/Core.lean`). -/
  | proj {d : Nat} {s : Name} {i : Nat} {e₁ e₂ : Expr} :
      DefEq env d e₁ e₂ → DefEq env d (.proj s i e₁) (.proj s i e₂)
  /-- **η** (`etaCert`, `Kernel/Core.lean`, at the one-sided λ arm):
  `b`'s io-inferred type head-normalises to a ∀ whose domain is
  definitionally equal to the λ's, the body is pointwise `b` applied,
  and — **typed**, as λ-congruence's innermost level is (task #344) —
  the λ's opened body's FULL-grade type is definitionally equal to the
  ∀'s opened body, so that the λ's body and `b` applied lie in one type
  (the fragment's `DefEq.eta`).  The checker meets `b` in weak-head
  normal form and not a λ, so its head is no λ and no `let`
  (`Expr.ioNeutral`, the checker's guard): `b`'s io claim, where `b` is
  not the point, is then a membership (task #342 L18); against a
  λ-headed `b` η with an io-inferred type is unsound (the fragment's
  `eta_lam_io_unsound`). -/
  | eta {d : Nat} {ty₁ body₁ b tb ty₂ B t₁ : Expr} :
      b.ioNeutral = true →
      Infer env .io d b tb → Red env d tb (.forallE ty₂ B) →
      DefEq env d ty₂ ty₁ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₁))
        (.app b (.fvar d ty₁)) →
      Infer env .full (d + 1) (body₁.instantiate1 (.fvar d ty₁)) t₁ →
      DefEq env (d + 1) t₁ (B.instantiate1 (.fvar d ty₁)) →
      DefEq env d (.lam ty₁ body₁) b
  /-- **The `isProofFast` yes-arm** (`propIrrel`, `Kernel/Core.lean`):
  both heads' stored data say "a proposition at every valuation"
  (`prf_of_isProofFast`). -/
  | proofFast {d : Nat} {a b : Expr} :
      isProofFast env.find? env.findTable? a = true →
        isProofFast env.find? env.findTable? b = true →
      DefEq env d a b
  /-- **Proof irrelevance** (`propIrrel`'s slow arm, `Kernel/Core.lean`,
  and `proofIrrel`'s `Prop` arm): both sides' io-inferred types have
  io-inferred sort `Prop`, as official `is_def_eq_proof_irrel`.  The
  two types are never compared — every proof is the point.  At the io
  grade the hereditary claim needs the type's syntactic sort: a ∀ whose
  sort is `Prop` has a body whose sort is `Prop` (the fragment's
  `eq_pt_of_IORel_prop`). -/
  | proofIrrel {d : Nat} {a ta tta b tb ttb : Expr} {u v : Level} :
      Infer env .io d a ta → Infer env .io d ta tta →
      Red env d tta (.sort u) → Level.isEquiv u .zero = some true →
      Infer env .io d b tb → Infer env .io d tb ttb →
      Red env d ttb (.sort v) → Level.isEquiv v .zero = some true →
      DefEq env d a b
  /-- **Structure η** (`structEtaCert` → `structEtaCertWith`,
  `Kernel/Core.lean`): `a` is a fully applied constructor of an
  η-capable stored structure, its projection table's constructor, `b`'s
  io-inferred type head-normalises to that structure at agreeing levels
  and the table's parameter count, the parameters agree pairwise, and
  every field is the corresponding projection of `b`.
  The type application is not certified: the type is a type, so its
  spine fits the former's telescope (task #342 L11b). -/
  | structEta {d : Nat} {a b tb wtb : Expr} {c : Name} {us : List Level}
      {cvc : ConstantVal} {cnP cnF : Nat} {cT T : Name} {us' : List Level}
      {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable} :
      Infer env .io d b tb → Red env d tb wtb →
      a.getAppFn = .const c us →
      env.find? c = some (.ctorInfo cvc cnP cnF cT) →
      a.getAppArgs.length = cnP + cnF →
      wtb.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      env.findTable? T = some tbl →
      caps.eta = true → tbl.ctor = c →
      wtb.getAppArgs.length = tbl.numParams →
      us'.length = cvT.levelParams.length →
      cvc.levelParams = cvT.levelParams →
      Level.isEquivList us us' = some true →
      DefEqList env d (a.getAppArgs.take tbl.numParams) wtb.getAppArgs →
      DefEqList env d (a.getAppArgs.drop tbl.numParams)
        (etaProjs T b tbl.numFields) →
      DefEq env d a b
  /-- **Unit-likeness** (`structUnitCert`, `Kernel/Core.lean`; official's
  `is_def_eq_unit_like`): `a`'s io-inferred type head-normalises to a
  unit-like type (`UnitLike`) and `b`'s to a definitionally equal one.  A
  side whose reduced type is a ∀ is neutral (the checker's guard), so
  that its io claim, where it is not the point, is a membership (task
  #342 L18). -/
  | unitLike {d : Nat} {a ta wta b tb wtb : Expr} :
      Infer env .io d a ta → Red env d ta wta →
      (wta.isForallE = true → a.ioNeutral = true) →
      UnitLike env d wta →
      Infer env .io d b tb → Red env d tb wtb →
      (wtb.isForallE = true → b.ioNeutral = true) →
      DefEq env d wta wtb →
      DefEq env d a b
  /-- **η of a partially applied constructor** (`structEtaCert`'s
  partial arm, `Kernel/Core.lean`; official's `try_eta_struct_core`):
  two neutral sides whose io-inferred types are definitionally equal,
  compared after the η-expansion along the first side's type
  (`DefEqExpand`).  The constructor is the checker's business: the
  rule holds of any two neutral sides. -/
  | etaExpand {d : Nat} {a ta b tb : Expr} :
      a.ioNeutral = true → b.ioNeutral = true →
      Infer env .io d a ta → Infer env .io d b tb →
      DefEq env d tb ta →
      DefEqExpand env d a b ta →
      DefEq env d a b
  /-- **Recursor η** (`recEtaCert`, `Kernel/Core.lean`; official's
  `try_eta_expansion_core` since lean4#15374): a neutral side `b` (the
  checker's `b` is a partially applied recursor), η-expanded along its
  io-inferred type and ι-reduced (`RecEtaTele`) to a λ, against which
  `a` is definitionally equal.  The recursor and the K / η gate are the
  checker's business: the rule holds of any neutral side. -/
  | recEta {d : Nat} {a b tb lam : Expr} :
      b.ioNeutral = true →
      Infer env .io d b tb →
      RecEtaTele env d b tb lam →
      DefEq env d a lam →
      DefEq env d a b

/-- **The η-expansion of a side along its type, reduced**
(`recEtaTele`, `Kernel/Core.lean`): along the type's binders, each
reached by reduction, the side is applied to a fresh variable; the full
application reduces (`done`: the checker's ι step) to a term whose
FULL-grade type is definitionally equal to the codomain at the
variables, and the result is that reduct abstracted over the variables
(`step`: `λ dom. e`, `e` closed over the variable by `abstract1`).  The
type comparison puts the reduct and the application in one type, so
that the two are both the point or neither. -/
inductive RecEtaTele (env : Env) : Nat → Expr → Expr → Expr → Prop where
  | done {d : Nat} {f T e te : Expr} :
      Red env d f e → Infer env .full d e te → DefEq env d te T →
      RecEtaTele env d f T e
  | step {d : Nat} {f T dom body e : Expr} :
      Red env d T (.forallE dom body) →
      RecEtaTele env (d + 1) (.app f (.fvar d dom)) (body.instantiate1 (.fvar d dom)) e →
      RecEtaTele env d f T (.lam dom (e.abstract1 d))

/-- **The η-expansion of two sides of one type** (`structEtaExpand`,
`Kernel/Core.lean`): along the type's syntactic ∀ binders both sides are
applied to a fresh variable, and the full applications are compared.
No type is compared: two members of one ∀ applied to one member of its
domain are members of one fibre. -/
inductive DefEqExpand (env : Env) : Nat → Expr → Expr → Expr → Prop where
  | done {d : Nat} {a b T : Expr} : DefEq env d a b → DefEqExpand env d a b T
  | step {d : Nat} {a b dom body : Expr} :
      DefEqExpand env (d + 1) (.app a (.fvar d dom)) (.app b (.fvar d dom))
        (body.instantiate1 (.fvar d dom)) →
      DefEqExpand env d a b (.forallE dom body)

/-- **A unit-like type** (`unitLikeLoop`, `Kernel/Core.lean`; official's
`is_unit_like`): its reduct is a ∀ whose opened codomain is unit-like, or
an instance of a stored η family whose constructor's fields, at the
instance's parameters, are propositions or unit-like (`UnitFields`; a
fieldless family has none); the shape is read off the stored records
(`unitLikeShape`). -/
inductive UnitLike (env : Env) : Nat → Expr → Prop where
  | pi {d : Nat} {T dom body : Expr} :
      Red env d T (.forallE dom body) →
      UnitLike env (d + 1) (body.instantiate1 (.fvar d dom)) →
      UnitLike env d T
  | struct {d n : Nat} {T w tele : Expr} :
      Red env d T w → unitLikeShape env w = some (tele, n) →
      UnitFields env d tele n → UnitLike env d T

/-- **The fields of a unit-like instance** (`unitLikeFields`,
`Kernel/Core.lean`): each of the first `n` binders of the telescope has
a type that is a proposition (its io-inferred type reduces to a sort
equivalent to `Prop`, official's `is_prop`) or unit-like, the binder
opened at a fresh variable before the next. -/
inductive UnitFields (env : Env) : Nat → Expr → Nat → Prop where
  | nil {d : Nat} {tele : Expr} : UnitFields env d tele 0
  | prop {d n : Nat} {dom body tt : Expr} {u : Level} :
      Infer env .io d dom tt → Red env d tt (.sort u) →
      Level.isEquiv u .zero = some true →
      UnitFields env (d + 1) (body.instantiate1 (.fvar d dom)) n →
      UnitFields env d (.forallE dom body) (n + 1)
  | unit {d n : Nat} {dom body : Expr} :
      UnitLike env d dom →
      UnitFields env (d + 1) (body.instantiate1 (.fvar d dom)) n →
      UnitFields env d (.forallE dom body) (n + 1)

/-- **λ-telescope congruence, typed at the innermost level only**
(task #349; the fragment's `DefEqLams`).  Two λ-telescopes are compared
level by level: the domains at every level, the opened bodies' FULL-grade
types only where the comparison stops descending through two λs — where
the checker's `Expr.binderPair?` fails (`defeqBinders`, `Kernel/Core.lean`).

*Why the outer levels need no type comparison.*  The type comparison is
what makes λ-congruence's claim **unconditional** — `DefEq`'s claim says
nothing where a side is the point, and two bodies in one type are both
the point or neither — and an unconditional equality of the bodies at
every value of the variable is an equality of the λs, with no type at
all; so the claim propagates outward through any number of levels.

*Unequal depth, and reduction between levels.*  The descent continues
only through two **syntactic** λs (`outer`'s premise is this relation
itself, which has no reduction rule).  Where one body is not a λ — the
comparison ends in η or any other rule, possibly after δ or whnf steps —
that level is the innermost one (`inner`), and its bodies' types are
inferred and compared at the full grade.  Syntactically equal λs
(`refl`) are equal outright. -/
inductive DefEqLams (env : Env) : Nat → Expr → Expr → Prop where
  /-- Syntactically equal sides (the checker's `a == b` fast path). -/
  | refl {d : Nat} {a : Expr} : DefEqLams env d a a
  /-- The innermost level: domains, bodies opened with the RIGHT
  domain, and the opened bodies' full-grade types. -/
  | inner {d : Nat} {ty₁ body₁ ty₂ body₂ t₁ t₂ : Expr} :
      DefEq env d ty₁ ty₂ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      Infer env .full (d + 1) (body₁.instantiate1 (.fvar d ty₂)) t₁ →
      Infer env .full (d + 1) (body₂.instantiate1 (.fvar d ty₂)) t₂ →
      DefEq env (d + 1) t₁ t₂ →
      DefEqLams env d (.lam ty₁ body₁) (.lam ty₂ body₂)
  /-- An outer level: the domains, and the opened bodies by this
  relation — no inference, no type comparison. -/
  | outer {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr} :
      DefEq env d ty₁ ty₂ →
      DefEqLams env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      DefEqLams env d (.lam ty₁ body₁) (.lam ty₂ body₂)

/-- **Type inference** at a grade. -/
inductive Infer (env : Env) : Grade → Nat → Expr → Expr → Prop where
  /-- `Core.lean:1114` / `:1294`. -/
  | sort {g : Grade} {d : Nat} {u : Level} :
      Infer env g d (.sort u) (.sort (.succ u))
  /-- `Kernel/Core.lean` / `:1295-1297`: an opened variable's stored
  type, at the leaf scope check. -/
  | fvar {g : Grade} {d idx : Nat} {ty : Expr} :
      idx < d → Infer env g d (.fvar idx ty) ty
  /-- `Kernel/Core.lean` / `:1298-1309`: a stored constant at the right
  level arity. -/
  | const {g : Grade} {d : Nat} {n : Name} {us : List Level}
      {ci : ConstantInfo} :
      env.find? n = some ci →
      us.length = ci.toConstantVal.levelParams.length →
      Infer env g d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us)
  /-- `Kernel/Core.lean` / `:1310-1312`. -/
  | natLit {g : Grade} {d n : Nat} :
      natLitStored env = true →
      Infer env g d (.lit (.natVal n)) (.const natName [])
  /-- `Kernel/Core.lean` / `:1313-1316`. -/
  | strLit {g : Grade} {d : Nat} {s : String} :
      strLitStored env = true → strTableOk env = true →
      Infer env g d (.lit (.strVal s)) (.const stringName [])
  /-- `Kernel/Core.lean`: a byte array literal is a `ByteArray` (lean4#16917). -/
  | byteLit {g : Grade} {d : Nat} {b : ByteArray} :
      byteLitStored env = true → byteTableOk env = true →
      Infer env g d (.lit (.byteArrayVal b)) (.const byteArrayName [])
  /-- **∀-formation** (`Kernel/Core.lean`): the domain's type reduces to
  a sort, the opened body's type reduces to a sort; Lean's own rule. -/
  | forallE {g : Grade} {d : Nat} {ty body s bs : Expr} {u v : Level}
      :
      Infer env g d ty s → Red env d s (.sort u) →
      Infer env g (d + 1) (body.instantiate1 (.fvar d ty)) bs →
      Red env (d + 1) bs (.sort v) →
      Infer env g d (.forallE ty body) (.sort (.imax u v))
  /-- **λ** (`Kernel/Core.lean`): at the full grade the domain's type
  reduces to a sort (`g = .full →`: official's `infer_lambda` skips it
  at `infer_only`); the opened body is inferred at the grade, and the
  result is the ∀ of its type — Lean's own rule.  The body type's sort
  is not computed: an inferred type is a type, and the λ's value is
  read off its body's values, not off a sort.  The `s u` witnesses are
  junk where their premise is vacuous. -/
  | lam {g : Grade} {d : Nat} {ty body s bt : Expr} {u : Level}
      :
      (g = .full → Infer env .full d ty s) →
      (g = .full → Red env d s (.sort u)) →
      Infer env g (d + 1) (body.instantiate1 (.fvar d ty)) bt →
      Infer env g d (.lam ty body) (.forallE ty (bt.abstract1 d))
  /-- **`let`** (official `infer_let`, by substitution as nanoda's: no
  let-variable).  At the full grade the type's type reduces to a sort
  and the value's full-grade type is definitionally equal to the type;
  the io grade runs neither check (`g = .full →`), as official's
  `infer_only` (ruling R-C, revised).  The body is inferred at its
  value.  The witnesses `s u tv` are junk where their premise is
  vacuous. -/
  | letE {g : Grade} {d : Nat} {ty v body s tv t : Expr} {u : Level} :
      (g = .full → Infer env .full d ty s) →
      (g = .full → Red env d s (.sort u)) →
      (g = .full → Infer env .full d v tv) →
      (g = .full → DefEq env d tv ty) →
      Infer env g d (body.instantiate1 v) t →
      Infer env g d (.letE ty v body) t
  /-- **Application** (`Kernel/Core.lean`): the head's type reduces to
  a ∀, and the result is its body at the argument.  At the full grade
  the argument's full-grade type is definitionally equal to the domain;
  the io grade infers nothing of the argument (`g = .full →`), as
  official's `infer_only`: where the head is not the point it is a
  graph, and a graph determines its domain, which is therefore the
  application slot's (the hereditary claim `IORel`, task #346).  The
  witness `ta` is junk where its premise is vacuous. -/
  | app {g : Grade} {d : Nat} {f a tf ty body ta : Expr} :
      Infer env g d f tf → Red env d tf (.forallE ty body) →
      (g = .full → Infer env .full d a ta) →
      (g = .full → DefEq env d ta ty) →
      Infer env g d (.app f a) (body.instantiate1 a)
  /-- **Projection** (`Kernel/Core.lean` / `:1373-1409`): the
  scrutinee's type reduces to an application of the node's own
  structure with a table entry at the right arities, the `Prop`
  restriction holds, and the type is the entry's body at the spine
  and the subject. -/
  | proj {g : Grade} {d : Nat} {sn : Name} {i : Nat} {pe tpe te : Expr}
      {us : List Level} {entry : ProjEntry} :
      Infer env g d pe tpe → Red env d tpe te →
      te.getAppFn = .const sn us →
      env.findProj? sn i = some entry →
      te.getAppArgs.length = entry.numParams →
      us.length = entry.levelParams.length →
      ProjGuard env entry us →
      Infer env g d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe)

/-- **Official's walk to a family's sort** (`formerSortLoop`): the binders, each
reached by reduction, and then a sort. -/
inductive FormerSort (env : Env) : Nat → Nat → Expr → Level → Prop where
  | sort {d : Nat} {e : Expr} {s : Level} :
      Red env d e (.sort s) → FormerSort env d 0 e s
  | pi {d n : Nat} {e dom b : Expr} {s : Level} :
      Red env d e (.forallE dom b) →
      FormerSort env (d + 1) n (b.instantiate1 (.fvar d dom)) s →
      FormerSort env d (n + 1) e s

/-- **The ι case split's verdict** (`iotaCase3At`): `true`, the checked case,
needs no reason; `false` needs a K rule or a family whose sort is never zero at
`us`, read off its type (`never`) or walked at this environment (`walk`). -/
inductive IotaCase (env : Env) : Bool → Name → List Level → Bool → Prop where
  | three {isK : Bool} {induct : Name} {us : List Level} : IotaCase env isK induct us true
  | k {induct : Name} {us : List Level} : IotaCase env true induct us false
  | never {induct : Name} {cvT : ConstantVal} {caps : IndCaps} {us : List Level} :
      ctorFamily env.find? induct = some (cvT, caps) →
      cvT.levelParams.length = us.length →
      formerNeverZero cvT us = true →
      IotaCase env false induct us false
  | walk {induct : Name} {cvT : ConstantVal} {caps : IndCaps} {us : List Level} {s : Level} :
      ctorFamily env.find? induct = some (cvT, caps) →
      cvT.levelParams.length = us.length →
      formerResSort cvT.type = none →
      FormerSort env 0 (caps.nparams + caps.nIdx)
        (cvT.type.instantiateLevelParams cvT.levelParams us) s →
      (Level.zeronessOf s).isNever = true →
      IotaCase env false induct us false

/-- **The ι case split's verdict, at the stored facts first** (`iotaCaseAt`): `false` where
the records say so (`iotaNoCert`: a K rule, or a constructor's family recorded as never zero at
the comparand levels' count), or the verdict at the use (`IotaCase`). -/
inductive IotaCaseS (env : Env) : Bool → Name → List Level → Bool → Prop where
  | stored {isK : Bool} {induct : Name} {us : List Level} :
      iotaNoCert env.find? isK induct us.length = true → IotaCaseS env isK induct us false
  | use {isK : Bool} {induct : Name} {us : List Level} {c3 : Bool} :
      IotaCase env isK induct us c3 → IotaCaseS env isK induct us c3

/-- **The rows of a projection's guard** (`checkGuardRows`,
`Kernel/Core.lean`; official `infer_proj`'s `is_prop`): each row's term
has, at the io grade, a type reducing to a sort that is zero wherever `guardSort` is. -/
inductive GuardRows (env : Env) : Level → List (Nat × Expr) → Prop where
  | nil {guardSort : Level} : GuardRows env guardSort []
  | row {guardSort : Level} {d : Nat} {dom t : Expr} {u : Level} {rest : List (Nat × Expr)} :
      Infer env .io d dom t → Red env d t (.sort u) →
      Level.zeroWhereZero guardSort u = true →
      GuardRows env guardSort rest → GuardRows env guardSort ((d, dom) :: rest)

/-- **A projection's guard at a use** (`checkProjGuard`), by the structure's stored
type: a sort that is not `Prop` asks nothing, `Prop` asks for propositions; a
reduction to a sort asks nothing where it is never zero, else asks each row to vanish
with it. -/
inductive ProjGuard (env : Env) : ProjEntry → List Level → Prop where
  | notProp {entry : ProjEntry} {us : List Level} {cvT : ConstantVal} {caps : IndCaps} {s : Level} :
      env.find? entry.structName = some (.indInfo cvT caps) →
      formerResSort cvT.type = some s → s.isAlwaysZero = false → ProjGuard env entry us
  | prop {entry : ProjEntry} {us : List Level} {cvT : ConstantVal} {caps : IndCaps} {s : Level} {rows : List (Nat × Expr)} :
      env.find? entry.structName = some (.indInfo cvT caps) →
      formerResSort cvT.type = some s → s.isAlwaysZero = true →
      projGuardRows env.find? entry us = some rows → GuardRows env .zero rows →
      ProjGuard env entry us
  | never {entry : ProjEntry} {us : List Level} {cvT : ConstantVal} {caps : IndCaps} {s : Level} :
      env.find? entry.structName = some (.indInfo cvT caps) →
      formerResSort cvT.type = none →
      FormerSort env 0 (caps.nparams + caps.nIdx)
        (cvT.type.instantiateLevelParams cvT.levelParams us) s →
      (Level.zeronessOf s).isNever = true → ProjGuard env entry us
  | mayVanish {entry : ProjEntry} {us : List Level} {cvT : ConstantVal} {caps : IndCaps} {s : Level} {rows : List (Nat × Expr)} :
      env.find? entry.structName = some (.indInfo cvT caps) →
      formerResSort cvT.type = none →
      FormerSort env 0 (caps.nparams + caps.nIdx)
        (cvT.type.instantiateLevelParams cvT.levelParams us) s →
      (Level.zeronessOf s).isNever = false →
      projGuardRows env.find? entry us = some rows → GuardRows env s rows →
      ProjGuard env entry us

/-- **The full-grade telescope certificate** (`iotaCertsFull`,
`Kernel/Core.lean`; ι's case 3, task #342 L10): each argument's
FULL-grade type is definitionally equal to its binder domain, the
domains instantiated along the spine; no slot is skipped. -/
inductive CertsF (env : Env) : Nat → Expr → List Expr → Prop where
  | nil {d : Nat} {T : Expr} : CertsF env d T []
  | cert {d : Nat} {ty body arg ta : Expr} {rest : List Expr} :
      Infer env .full d arg ta → DefEq env d ta ty →
      CertsF env d (body.instantiate1 arg) rest →
      CertsF env d (.forallE ty body) (arg :: rest)

/-- **Pairwise definitional equality** (`defEqList`, `Kernel/Core.lean`). -/
inductive DefEqList (env : Env) : Nat → List Expr → List Expr → Prop where
  | nil {d : Nat} : DefEqList env d [] []
  | cons {d : Nat} {a b : Expr} {as bs : List Expr} :
      DefEq env d a b → DefEqList env d as bs →
      DefEqList env d (a :: as) (b :: bs)

end

end ConLeche.Rules
