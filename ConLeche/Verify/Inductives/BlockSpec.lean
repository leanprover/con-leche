module

public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.StreamRecsInv
public import ConLeche.Rules.Rel
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.CheckerF
public import ConLeche.Verify.Inductives.BlockIx
public import ConLeche.Verify.Inductives.GenRecCons
public import ConLeche.Verify.Inductives.BlockAccSyn
public import ConLeche.Verify.Inductives.WalkTele
public import ConLeche.Verify.Inductives.GenWalkFacts
public import ConLeche.Verify.Inductives.GenWalkSyn

public section

/-!
# An accepted inductive block, declaratively (task #646)

`BlockSpec` is what an accepted block IS, in the generator's walked form: the block at its
telescopes (`p`: parameters, level parameters, the members' former and constructor records,
the stream's recursor records, the elimination flag), the generator's class data (`g`:
`ClassGen`, per class its constructors with declared type `tyD`, walked telescope `tyN` and
field kinds), the class of each stream recursor (`recCls`), the generated recursor constants
(`cvGs`) and the generated rules (`out`).  The environments of the install are functions of it
(`BlockSpec.env₁`, `envC`, `installed`).

`SpecWF env s` collects, once, the facts about such a block that the run establishes and the
proofs read: the records' level parameters and names, the stage environments' well-formedness,
the constructors' shape, the recursor types (each stream type checked and definitionally equal
to the generated one), the generator's scoping, the elimination and layout, the member classes,
and the stream's comparison with the generated recursors.  The acceptance theorem
(`RunView.specWF`, `accept`: `Verify/Inductives/BlockAccept`) proves it for every accepted
block; DESIGN task #646 lists the fields still to come.

The statement is about kernel functions and syntax, with no model: `Verify/*`.
-/

namespace ConLeche

/-- **An accepted inductive block, declaratively** (see the module docstring). -/
structure BlockSpec where
  /-- the block at its telescopes, as the formers' check completed it -/
  p : BlockShape
  /-- the formers' recursion flag (their capabilities) -/
  isRec : Bool
  /-- the generator's class data, in walked form -/
  g : ClassGen
  /-- the class of each stream recursor, in stream order -/
  recCls : List Nat
  /-- the generated recursor constants (the stream's names and levels, the generated types) -/
  cvGs : List ConstantVal
  /-- the generated family: per recursor its constant, major and rule right-hand sides -/
  out : List (ConstantVal × TargetMajor × List Expr)

namespace BlockSpec

/-- The environment with the block's formers (the stream's declared records). -/
@[expose] def env₁ (s : BlockSpec) (env : Env) : Env :=
  consBlockInds s.p s.isRec (s.p.members.map (·.declared)) 0 env

/-- The environment with the formers and the constructors. -/
@[expose] def envC (s : BlockSpec) (env : Env) : Env :=
  consBlockCtors s.p.nP s.p.ctorGroups (s.env₁ env)

/-- The installed environment: the stream's recursors over the constructors, then the
projection tables `Q`. -/
@[expose] def installed (s : BlockSpec) (env : Env) (Q : List ProjTable) : Env :=
  (consBlockRecsT s.p 0 (streamRecs s.p.recs s.out) (s.envC env)).pushDelta [] Q

/-- The environment of the rule comparisons: the constructors and the generated recursors
without their rules (`consBlockRecsBare`). -/
@[expose] def envR (s : BlockSpec) (env : Env) : Env :=
  consBlockRecsBare s.p 0 (s.out.map fun t => (t.1, t.2.1.nIdx)) (s.envC env)

/-- **Class `c` calls class `t`**: a constructor of `c` has a recursive field into `t`, so its
generated rule's induction hypothesis applies `t`'s recursor. -/
@[expose] def Calls (s : BlockSpec) (c t : Nat) : Prop :=
  ∃ x ∈ s.g.ctors.getD c [], ∃ i tele, i < x.nF ∧ x.kinds.getD i .ordinary = .recursive t tele

/-- **The reached classes**: the member classes, and every class a reached class calls.  An
auxiliary class no member reaches is an occurrence nothing eliminates (whnf erased it, or no
field uses it): its recursor may be missing (official accepts such a stream,
`corner_recpos_missing_unreached`), and no field of the block mentions it. -/
inductive Reached (s : BlockSpec) : Nat → Prop
  | member {c t : Nat} : c < s.g.cls.length → (s.g.cls.getD c default).member = some t →
      Reached s c
  | call {c t : Nat} : Reached s c → s.Calls c t → Reached s t

/-- **The spec reads the recognised block `p₀`** (`readBlock`'s): its parameter count, declared
formers, constructors and stream recursors are `p₀`'s. -/
structure Of (s : BlockSpec) (p₀ : BlockShape) : Prop where
  nP : s.p.nP = p₀.nP
  declared : s.p.members.map (·.declared) = p₀.members.map (·.declared)
  allCtors : s.p.allCtors = p₀.allCtors
  recs : s.p.recs = p₀.recs

end BlockSpec

/-! ## The checks, in the rules tier

The declarative readings of the kernel's checks the block's run passes, over the rules tier's
relations (`ConLeche/Rules/*`: `Infer`, `Red`, `DefEq`); the bridges
(`Verify/Rules/Bridge.lean`) prove them of the runs (`Verify/Inductives/BlockAccept`). -/

/-- **A type**: its inferred type reduces to a sort (`inferType`, then `ensureSort`). -/
@[expose] def IsType (env : Env) (d : Nat) (e : Expr) : Prop :=
  ∃ S u, Rules.Infer env .full d e S ∧ Rules.Red env d S (.sort u)

/-- **A constant's record, checked** (`checkConstantVal`, `classConstOk`): fresh, with distinct
level parameters, its type closed, at its level parameters, resolving, and a type. -/
structure ConstOk (env : Env) (cv : ConstantVal) : Prop where
  fresh : env.find? cv.name = none
  lpsNodup : Name.nodup cv.levelParams = true
  closed : cv.type.looseBVarsBounded 0 = true
  noFvar : cv.type.hasFvar = false
  lpsDef : cv.type.allLevelParamsDefined cv.levelParams = true
  resolves : cv.type.constsResolve env = true
  isType : IsType env 0 cv.type

/-- **A stream recursor's type against the generated one** (`recTyCheck`): the generated one, or
closed, at the record's level parameters `lps`, resolving, a type, and, both opened `n` binders
deep, domain by domain and in the residue definitionally equal to it. -/
@[expose] def RecTyOk (env : Env) (lps : List Name) (n : Nat) (s g : Expr) : Prop :=
  s = g ∨ (s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    s.allLevelParamsDefined lps = true ∧ s.constsResolve env = true ∧ IsType env 0 s ∧
    ∃ sfvs srest gfvs grest, openPisAtFvars n s 0 = some (sfvs, srest) ∧
      openPisAtFvars n g 0 = some (gfvs, grest) ∧
      (∀ i < n, ∃ a b, sfvs[i]? = some a ∧ gfvs[i]? = some b ∧
        Rules.DefEq env i a.fvarTypeD b.fvarTypeD) ∧
      Rules.DefEq env n srest grest)

/-- **Two types' first `n` binders, domain by domain definitionally equal**: both opened `n`
binders deep at free variables, the `i`-th domains definitionally equal at depth `i`. -/
@[expose] def ParsDefEq (env : Env) (n : Nat) (A B : Expr) : Prop :=
  ∃ afvs arest bfvs brest, openPisAtFvars n A 0 = some (afvs, arest) ∧
    openPisAtFvars n B 0 = some (bfvs, brest) ∧
    ∀ i < n, ∃ a b, afvs[i]? = some a ∧ bfvs[i]? = some b ∧
      Rules.DefEq env i a.fvarTypeD b.fvarTypeD

/-- **A stream rule's right-hand side against the generated one** (`ruleAgree`): the generated
one, or closed, at the record's level parameters `lps`, resolving, both typed at definitionally
equal types, and definitionally equal to it. -/
@[expose] def RuleOk (env : Env) (lps : List Name) (s g : Expr) : Prop :=
  s = g ∨ (s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    s.allLevelParamsDefined lps = true ∧ s.constsResolve env = true ∧
    (∃ ts tg, Rules.Infer env .full 0 s ts ∧ Rules.Infer env .full 0 g tg ∧
      Rules.DefEq env 0 ts tg) ∧
    Rules.DefEq env 0 s g)

/-- Either way the rule's right-hand side is definitionally equal to the generated one. -/
theorem RuleOk.defEq {env : Env} {lps : List Name} {s g : Expr} (h : RuleOk env lps s g) :
    Rules.DefEq env 0 s g := by
  rcases h with rfl | ⟨-, -, -, -, -, -, h⟩
  · exact .refl
  · exact h

/-- **A stream recursor against the generated one** `o` (`streamRecCheck`): its type fires where
the generated one does, its type is the generated one's (`RecTyOk`), one rule per generated
constructor, in order, each naming it with its field count, binding the rule prefix and the
fields, and agreeing with the generated right-hand side (`RuleOk`). -/
structure StreamRecOk (env : Env) (rc : RecShape) (o : ConstantVal × TargetMajor × List Expr) :
    Prop where
  nested : streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire o.2.1 rc.rP) = true
  ty : RecTyOk env o.1.levelParams (rc.mI + 1) rc.cvR.type o.1.type
  nCtors : rc.rules.length = o.2.1.ctors.length
  nRules : rc.rules.length = o.2.2.length
  rule : ∀ (j : Nat) (r : RecRule) (c : ConstantVal × Nat) (gr : Expr),
    rc.rules[j]? = some r → o.2.1.ctors[j]? = some c → o.2.2[j]? = some gr →
    r.ctor = c.1.name ∧ r.nfields = c.2 ∧ (r.rhs.stripLams (rc.rP + r.nfields)).isSome = true ∧
    RuleOk env o.1.levelParams r.rhs gr

/-- **Constructor `j` of member `i`, walked** (the positivity walk's facts, declaratively): the
member holes and the constructor's crest exist (its type, the parameters at the canonical
variables, every member application at its hole: `Model.rootCrest`); the crest is a type at the
holes' depth; its `ct.2` fields walk to `nds` with rest `cur` (`WalkTele`), the outputs
resolving; the walked fields are types (`sorts`). -/
structure CtorWalk (env₁ : Env) (p : BlockShape) (i j : Nat) (ct : ConstantVal × Nat)
    (nds : List Expr) (cur : Expr) : Prop where
  holes : nestHoles (Model.rootCtx p env₁) = some (Model.rootHoles p env₁)
  crest : nestCrest p.memberNames (p.lps.map .param) (Model.rootFvs p) (Model.rootHoles p env₁)
    ct.1.type = some (Model.rootCrest p env₁ i j)
  isType : ∃ ty u, Rules.Infer env₁ .full (p.nP + p.k) (Model.rootCrest p env₁ i j) ty ∧
    Rules.Red env₁ (p.nP + p.k) ty (.sort u)
  walk : WalkTele env₁ (p.nP + p.k) ct.2 (Model.rootCrest p env₁ i j) nds cur
  resolves : ∀ nd ∈ nds, nd.constsResolve env₁ = true
  /-- the walked telescope's fields, opened at their walked domains, are types (the typing
  lemma's input, `checkAbsCtorSorts`): each domain infers to a type reducing to a sort, below the
  block's universe when the block is not a proposition -/
  sorts : ∃ fvs rest, openPisAtFvars ct.2 (closeTelescope nds (p.nP + p.k) cur) (p.nP + p.k) =
      some (fvs, rest) ∧
    ∀ i, i < ct.2 → ∃ fv ty u, fvs[i]? = some fv ∧
      Rules.Infer env₁ .full (p.nP + p.k + i) fv.fvarTypeD ty ∧
      Rules.Red env₁ (p.nP + p.k + i) ty (.sort u) ∧
      ((Level.isEquiv p.resSort .zero == some true) = false → Level.leq u p.resSort = some true)
  /-- U4 (the walk's check, official's "non valid occurrence"): no later output and not the rest
  name a field whose output names a hole or a member -/
  u4 : ∀ l nd, nds[l]? = some nd → nd.nestOcc p.memberNames p.nP (p.nP + p.k) = true →
    structUsedLater (closeTelescope nds (p.nP + p.k) cur) 0 l = false
  /-- the walked telescope names only the block's level parameters -/
  lps : (closeTelescope nds (p.nP + p.k) cur).allLevelParamsDefined p.lps = true
  /-- official's "invalid return type" on the walked rest: headed by a hole, its arguments name
  no hole and no member -/
  res : nestResHead cur = true ∧
    cur.getAppArgs.all (fun a => !a.nestOcc p.memberNames p.nP (p.nP + p.k)) = true

/-- **What the run establishes about an accepted block**, stated once (see the module
docstring; DESIGN task #646 lists the fields still to come). -/
structure SpecWF (env : Env) (s : BlockSpec) : Prop where
  /-- every former and constructor record carries the block's level parameters -/
  lps : ∀ ms ∈ s.p.members, ms.cvT.levelParams = s.p.lps
  ctorLps : ∀ c ∈ s.p.allCtors, c.1.levelParams = s.p.lps
  /-- the names are distinct and unreserved -/
  nodup : s.p.memberNames.Nodup
  nodupC : (s.p.allCtors.map (·.1.name)).Nodup
  unresM : ∀ ms ∈ s.p.members, reservedBasisNames.contains ms.cvT.name = false
  unresC : ∀ c ∈ s.p.allCtors, reservedBasisNames.contains c.1.name = false
  unresR : ∀ rc ∈ s.p.recs, reservedBasisNames.contains rc.cvR.name = false
  /-- no former or constructor takes a certified operation's name -/
  opM : ∀ ms ∈ s.p.members, natOpName ms.cvT.name = false
  opC : ∀ c ∈ s.p.allCtors, natOpName c.1.name = false
  /-- the stage environments are well formed -/
  wf₁ : EnvWF (s.env₁ env)
  wfC : EnvWF (s.envC env)
  /-- member `c`'s former: checked at the pre-block environment, past the parameters and its
  indices a sort, the block's result sort -/
  former : ∀ (c : Nat) (ms : MemberShape), s.p.members[c]? = some ms →
    ConstOk env ms.cvT ∧ ∃ (u : Level) (bs : List Expr),
      ms.cvT.type.stripPis (s.p.nP + ms.nIdx) = some (bs, .sort u) ∧
      ∀ ψ : Name → Nat, u.eval ψ = s.p.resSort.eval ψ
  /-- a member's declared former (what is installed): the checked former's name and level
  parameters, checked at the pre-block environment, its type definitionally the checked one -/
  declared : ∀ ms ∈ s.p.members, ms.declared.name = ms.cvT.name ∧
    ms.declared.levelParams = ms.cvT.levelParams ∧ ConstOk env ms.declared ∧
    Rules.DefEq env 0 ms.declared.type ms.cvT.type
  /-- the members' parameter domains are member 0's (official's parameter agreement) -/
  formerPars : ∀ (j : Nat) (ms : MemberShape), s.p.members[j + 1]? = some ms →
    ParsDefEq env s.p.nP ms.cvT.type (s.p.members.getD 0 default).cvT.type
  /-- a constructor's parameter domains are its member's -/
  ctorPars : ∀ ms ∈ s.p.members, ∀ ct ∈ ms.ctors,
    ParsDefEq (s.env₁ env) s.p.nP ct.1.type ms.cvT.type
  /-- constructor `j` of member `c`: checked at the formers' environment, and past its
  parameters and fields an application of its member at the block's levels and the parameter
  variables -/
  ctor : ∀ (c j : Nat) (ms : MemberShape) (ct : ConstantVal × Nat),
    s.p.members[c]? = some ms → ms.ctors[j]? = some ct →
    ConstOk (s.env₁ env) ct.1 ∧
    ∃ bs es, ct.1.type.stripPis (s.p.nP + ct.2)
      = some (bs, Expr.mkAppN (.const ms.cvT.name (s.p.lps.map .param))
          (structPsAt ct.2 s.p.nP ++ es))
  /-- the constructors' environment stores each constructor as such, under its member -/
  ctorFind : ∀ ms ∈ s.p.members, ∀ ct ∈ ms.ctors,
    (s.envC env).find? ct.1.name = some (.ctorInfo ct.1 s.p.nP ct.2 ms.cvT.name)
  /-- the generator reads the block's parameter count, and its parameters are the canonical ones:
  member 0's first parameters, opened at free variables -/
  gnP : s.g.nP = s.p.nP
  params : ∃ rest, openPisAtFvars s.p.nP (s.p.members.getD 0 default).cvT.type 0 =
    some (s.g.params, rest)
  /-- every stream recursor: its class `c`, its generated constant (the record's name and levels
  at the class's generated type, checked at the constructors' environment), the record's target,
  rule prefix and major index the class's, and the stream's type definitionally equal to the
  generated one -/
  recsLen : s.cvGs.length = s.p.recs.length
  recTy : ∀ (i : Nat) (rc : RecShape), s.p.recs[i]? = some rc →
    ∃ c gty, s.recCls[i]? = some c ∧ classGenRecTy s.g c = some gty ∧
      s.cvGs[i]? = some { rc.cvR with type := gty } ∧
      rc.tgt = (s.g.cls.getD c default).member.getD s.p.k ∧
      rc.rP = s.g.nP + s.g.slots.length ∧ rc.mI = rc.rP + (s.g.cls.getD c default).nIdx ∧
      ConstOk (s.envC env) { rc.cvR with type := gty } ∧
      Rules.DefEq (s.envC env) 0 rc.cvR.type gty
  /-- the generated family: recursor `i`'s entry is its generated constant at its class, with
  one generated right-hand side per constructor of the class (`classGenRule` at the
  recursor's levels), closed -/
  outAt : ∀ (i c : Nat) (cvG : ConstantVal), s.recCls[i]? = some c → s.cvGs[i]? = some cvG →
    ∃ rhss, s.out[i]? = some (cvG, s.g.cls.getD c default, rhss) ∧
      rhss.length = (s.g.ctors.getD c []).length ∧
      ∀ (j : Nat) (x : ClassCtor), (s.g.ctors.getD c [])[j]? = some x →
        ∃ rhs, rhss[j]? = some rhs ∧
          classGenRule s.g (classRecOf s.recCls s.cvGs) (cvG.levelParams.map .param) c x
            = some rhs ∧
          rhs.looseBVarsBounded 0 = true ∧ rhs.hasFvar = false
  /-- the stream's recursor records are checked at the constructors' environment -/
  recChecked : ∀ rc ∈ s.p.recs, ConstOk (s.envC env) rc.cvR
  /-- the generator's inputs are scoped (parameters, class data, walked and declared telescopes,
  the shared prefix) -/
  genScoped : ClassGenScoped s.g
  /-- a member class is its member at the block's levels and the generator's parameters, its
  former type the member's -/
  memberCls : ∀ (cls t : Nat), (s.g.cls.getD cls default).member = some t →
    ∃ ms, s.p.members[t]? = some ms ∧ s.g.cls.getD cls default =
      ({ ind := s.p.memberNames.getD t Name.anonymous, lvls := s.p.lps.map Level.param,
         ds := s.g.params, nPc := s.p.nP, nIdx := ms.nIdx, ctors := ms.ctors,
         member := some t, nfs := (s.g.cls.getD cls default).nfs, pfvs := s.g.params } :
        TargetMajor) ∧
      s.g.formerTys.getD cls default = ms.cvT.type
  /-- a class's generator constructors are its constructors, position by position: the same
  constant and field count, the declared type the constant's at the class's parameters, and a
  minor premise slot of its own -/
  ctorsLen : s.g.ctors.length = s.g.cls.length
  classCtors : ∀ c, c < s.g.cls.length →
    (s.g.ctors.getD c []).length = (s.g.cls.getD c default).ctors.length ∧
      ∀ (j : Nat) (ctor : ConstantVal × Nat), (s.g.cls.getD c default).ctors[j]? = some ctor →
        ∃ x : ClassCtor, (s.g.ctors.getD c [])[j]? = some x ∧ x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
          instPisWith (s.g.cls.getD c default).ds
            (targetCtorAt (s.g.cls.getD c default) ctor.1) = some x.tyD ∧
          ∃ (sl : Nat) (ihs : List (Nat × Nat)),
            s.g.slots[sl]? = some (ClassSlot.minor c ctor.1.name ihs)
  /-- an outside class names a stored family of the formers' environment, at its level count -/
  outFamily : ∀ (c : Nat) (M : TargetMajor), s.g.cls[c]? = some M → M.member = none →
    ∃ cv caps, (s.env₁ env).find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length
  /-- one recursor per member: member `T` is eliminated by a stream recursor named `T.rec` -/
  recOwn : ∀ t, t < s.p.k → ∃ rc ∈ s.p.recs, rc.tgt = t ∧
    rc.cvR.name = (s.p.memberNames.getD t .anonymous).str "rec"
  /-- one class per member -/
  memberCov : ∀ t, t < s.p.k → (s.g.cls.filter (·.member == some t)).length = 1
  /-- the elimination: at least one member, and the motive's level the block's elimination
  level (large only where official allows it) -/
  hk : 0 < s.p.k
  elim : s.g.elim = structElimLevel s.p.elim s.p.large
  /-- the layout: no minor premise beyond the classes' constructors -/
  minors : (s.g.slots.filter ClassSlot.isMinor).length = (s.g.ctors.map List.length).sum
  /-- the motives: one motive slot per class, and one at every stream recursor's class -/
  motivesLen : (ClassRead.classes ⟨s.g.slots, []⟩).length = s.g.cls.length
  recMotive : ∀ c ∈ s.recCls, ∃ sl, ClassRead.motiveSlot ⟨s.g.slots, []⟩ c = some sl
  /-- one generated recursor per stream recursor; each stream recursor carries the generated
  one's K flag (a flag comparison: `recKExpected` reads the block and the class), and agrees
  with it at the rule-less generated recursors (`StreamRecOk`), as compared
  (`BlockShape.ruleOut`: at a block whose recursors carry no rules, the generated ones without
  their rules) -/
  outLen : s.out.length = s.p.recs.length
  kFlags : ∀ (i : Nat) (rc : RecShape) (o : ConstantVal × TargetMajor × List Expr),
    s.p.recs[i]? = some rc → s.out[i]? = some o → rc.isK = recKExpected s.p o.2.1
  recs : ∀ (i : Nat) (rc : RecShape) (o : ConstantVal × TargetMajor × List Expr),
    s.p.recs[i]? = some rc → (s.p.ruleOut s.out)[i]? = some o → StreamRecOk (s.envR env) rc o
  /-- the comparison environment: well formed, the stream's recursor names distinct and not
  reserved for generated recursors, the generated right-hand sides resolving there -/
  wfR : EnvWF (s.envR env)
  recNodup : (s.p.recs.map (·.cvR.name)).Nodup
  /-- the stream recursors share the level parameters `recLps` (the block's and, at a large
  block, the motive's universe) -/
  recLps : ∀ rc ∈ s.p.recs, rc.cvR.levelParams = ConLeche.recLps s.p
  recUnres : ∀ rc ∈ s.p.recs, reservedRecName rc.cvR.name = false
  outResolves : ∀ o ∈ s.out, ∀ rhs ∈ o.2.2, rhs.constsResolve (s.envR env) = true
  /-- the literal support stored at the formers' environment was stored before the block (no
  member carries a literal's name) -/
  litOff : strLitStored (s.env₁ env) = true → strLitStored env = true
  /-- constructor `j` of member `i` is walked (`CtorWalk`), and a class of member `i` reads, as
  constructor `j`'s walked telescope, the walk's outputs closed over the rest, the member holes
  read back as the members at the parameters; its field `l` is ordinary exactly where the walk's
  output names no hole and no member, and recursive at a member class exactly with the walk's
  recursive shape landing at that member, the class's telescope the shape's `∀`s -/
  walked : ∀ (i j : Nat) (ms : MemberShape) (ct : ConstantVal × Nat),
    s.p.members[i]? = some ms → ms.ctors[j]? = some ct →
    ∃ nds cur, CtorWalk (s.env₁ env) s.p i j ct nds cur ∧
      ∀ t x, (s.g.cls.getD t default).member = some i → (s.g.ctors.getD t [])[j]? = some x →
        x.tyN = (closeTelescope nds (s.p.nP + s.p.k) cur).replaceFVars
          (nestHoleImg (Model.rootCtx s.p (s.env₁ env)) []) ∧
        (∀ l nd, nds[l]? = some nd → (x.kinds.getD l .ordinary = .ordinary ↔
          nd.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false)) ∧
        ∀ l nd t' tele, nds[l]? = some nd → x.kinds.getD l .ordinary = .recursive t' tele →
          (s.g.cls.getD t' default).member.isSome = true →
          ∃ t, (s.g.cls.getD t' default).member = some t ∧
            WalkRecShape (Model.rootCtx s.p (s.env₁ env)) (s.p.nP + s.p.k) (s.p.nP + s.p.k + l)
              t nd ∧ nd.piArity = tele

/-! ## Consequences -/

/-- **A stored constant consed again**: a constant of a well-formed environment that is neither a
definition nor a recursor keeps any well-formed environment its type resolves at well formed. -/
theorem EnvWF.cons_of_mem {E env' : Env} (hE : EnvWF E) {c : ConstantInfo} (hc : c ∈ E.consts)
    (hd : ∀ cv v h, c ≠ .defnInfo cv v h) (hr : ∀ cv mI rP isK rules, c ≠ .recInfo cv mI rP isK rules)
    (henv : EnvWF env') (hres : c.toConstantVal.type.constsResolve env' = true) :
    EnvWF ⟨c :: env'.consts, env'.tables⟩ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hE.consts c hc
  refine EnvWF.cons (hE.shapes c hc) henv ⟨h1, h2, Expr.constsResolve_mono hres, h4,
    fun cv v hh he => absurd he (hd cv v hh), fun cv mI rP isK rules he => absurd he (hr cv mI rP isK rules)⟩
    (hE.inds c hc) (hE.ctors c hc) (hE.rules c hc)

/-- **The installed environment stores each constructor as such**, under its member (the
recursors' names are fresh at the constructors' environment; the tables store no constant). -/
theorem SpecWF.ctorFind_installed {env : Env} {s : BlockSpec} (h : SpecWF env s)
    (Q : List ProjTable) {ms : MemberShape} {ct : ConstantVal × Nat} (hms : ms ∈ s.p.members)
    (hct : ct ∈ ms.ctors) :
    (s.installed env Q).find? ct.1.name = some (.ctorInfo ct.1 s.p.nP ct.2 ms.cvT.name) := by
  have hC := h.ctorFind ms hms ct hct
  have hpush : ∀ E : Env, (E.pushDelta [] Q).find? ct.1.name = E.find? ct.1.name := fun E => by
    simp [Env.pushDelta, Env.find?]
  rw [BlockSpec.installed, hpush, find?_consBlockRecsT_of_not_mem, hC]
  intro t ht heq
  obtain ⟨g, hg, hname, -, -⟩ := mem_streamRecs ht
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
  have hi' : i < s.p.recs.length := by rw [← h.outLen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨rc, hrc⟩ : ∃ rc, s.p.recs[i]? = some rc := ⟨_, List.getElem?_eq_getElem hi'⟩
  obtain ⟨c, gty, hc, -, hcv, -⟩ := h.recTy i rc hrc
  obtain ⟨rhss, hout, -⟩ := h.outAt i c _ hc hcv
  rw [hi] at hout
  cases hout
  have hfresh := (h.recChecked rc (List.mem_of_getElem? hrc)).fresh
  rw [← heq, hname] at hC
  rw [hC] at hfresh
  exact nomatch hfresh

/-- **A former's type is at the block's level parameters.** -/
theorem SpecWF.formerLvls {env : Env} {s : BlockSpec} (h : SpecWF env s) {ms : MemberShape}
    (hms : ms ∈ s.p.members) : ms.cvT.type.allLevelParamsDefined s.p.lps = true := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hms
  rw [← h.lps ms hms]
  exact (h.former c ms hc).1.lpsDef

/-- **Member `c`'s former, checked**: its type resolves at the pre-block environment, is closed
at the block's level parameters, and past the parameters and its indices is the block's sort. -/
theorem SpecWF.formerFacts {env : Env} {s : BlockSpec} (h : SpecWF env s) {c : Nat}
    (hc : c < s.p.k) :
    (blkMem s.p c).cvT.type.constsResolve env = true ∧
      (blkMem s.p c).cvT.type.hasFvar = false ∧
      (blkMem s.p c).cvT.type.looseBVarsBounded 0 = true ∧
      (blkMem s.p c).cvT.type.allLevelParamsDefined s.p.lps = true ∧
      (∃ (u : Level) (bs : List Expr),
        (blkMem s.p c).cvT.type.stripPis (s.p.nP + (blkMem s.p c).nIdx) = some (bs, .sort u) ∧
        ∀ ψ : Name → Nat, u.eval ψ = s.p.resSort.eval ψ) := by
  have hm := blkMem_getElem? hc
  obtain ⟨hok, u, bs, hst, hu⟩ := h.former c _ hm
  refine ⟨hok.resolves, hok.noFvar, hok.closed, ?_, u, bs, hst, hu⟩
  rw [← h.lps _ (List.mem_of_getElem? hm)]
  exact hok.lpsDef

/-- **Each generated recursor is its stream recursor's record at the generated type**, checked
at the constructors' environment, its type definitionally equal to the stream's. -/
theorem SpecWF.outRec {env : Env} {s : BlockSpec} (h : SpecWF env s) {i : Nat} {rc : RecShape}
    {o : ConstantVal × TargetMajor × List Expr} (hr : s.p.recs[i]? = some rc)
    (ho : s.out[i]? = some o) :
    (∃ gty, o.1 = { rc.cvR with type := gty }) ∧ ConstOk (s.envC env) o.1 ∧
      Rules.DefEq (s.envC env) 0 rc.cvR.type o.1.type := by
  obtain ⟨c, gty, hc, -, hcv, -, -, -, hok, hd⟩ := h.recTy i rc hr
  obtain ⟨rhss, hout, -⟩ := h.outAt i c _ hc hcv
  obtain rfl := Option.some.inj (ho.symm.trans hout)
  exact ⟨⟨gty, rfl⟩, hok, hd⟩

/-- A generated recursor sits at a stream recursor's position. -/
theorem SpecWF.outIdx {env : Env} {s : BlockSpec} (h : SpecWF env s)
    {o : ConstantVal × TargetMajor × List Expr} (ho : o ∈ s.out) :
    ∃ (i : Nat) (rc : RecShape), s.p.recs[i]? = some rc ∧ s.out[i]? = some o := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
  have hil : i < s.p.recs.length := by
    rw [← h.outLen]; exact (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨i, _, List.getElem?_eq_getElem hil, hi⟩

/-- The generated recursors carry the stream recursors' names, in order. -/
theorem SpecWF.outNames {env : Env} {s : BlockSpec} (h : SpecWF env s) :
    s.out.map (·.1.name) = s.p.recs.map (·.cvR.name) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases hr : s.p.recs[i]? with
  | none =>
    have : s.out[i]? = none := by
      rw [List.getElem?_eq_none_iff] at hr ⊢; rw [h.outLen]; exact hr
    rw [this]; rfl
  | some rc =>
    obtain ⟨o, ho⟩ : ∃ o, s.out[i]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by rw [h.outLen]; exact (List.getElem?_eq_some_iff.mp hr).1)⟩
    obtain ⟨⟨gty, hg⟩, -⟩ := h.outRec hr ho
    rw [ho]; simp only [Option.map_some, hg]

/-- **The generated right-hand sides are closed.** -/
theorem SpecWF.outClosed {env : Env} {s : BlockSpec} (h : SpecWF env s) :
    ∀ o ∈ s.out, ∀ rhs ∈ o.2.2, rhs.looseBVarsBounded 0 = true ∧ rhs.hasFvar = false := by
  intro o ho rhs hrhs
  obtain ⟨i, rc, hr, hi⟩ := h.outIdx ho
  obtain ⟨c, gty, hc, -, hcv, -⟩ := h.recTy i rc hr
  obtain ⟨rhss, hout, hlen, hall⟩ := h.outAt i c _ hc hcv
  obtain rfl := Option.some.inj (hi.symm.trans hout)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hrhs
  obtain ⟨x, hx⟩ : ∃ x, (s.g.ctors.getD c [])[j]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1)⟩
  obtain ⟨rhs', hr', -, hcl, hfv⟩ := hall j x hx
  obtain rfl := Option.some.inj (hj.symm.trans hr')
  exact ⟨hcl, hfv⟩

/-- **A stream recursor against its generated one**, at a block whose recursors carry rules. -/
theorem SpecWF.recsOk {env : Env} {s : BlockSpec} (h : SpecWF env s) (hnr : s.p.noRules = false)
    {i : Nat} {rc : RecShape} {o : ConstantVal × TargetMajor × List Expr}
    (hi : s.p.recs[i]? = some rc) (ho : s.out[i]? = some o) : StreamRecOk (s.envR env) rc o :=
  h.recs i rc o hi (by rw [ruleOut_getElem?, ho, hnr]; rfl)

/-- **A stream recursor with a rule against its generated one**: a block whose recursors carry
no rules has none. -/
theorem SpecWF.recsOk_of_rule {env : Env} {s : BlockSpec} (h : SpecWF env s)
    {i : Nat} {rc : RecShape} {o : ConstantVal × TargetMajor × List Expr}
    (hi : s.p.recs[i]? = some rc) (ho : s.out[i]? = some o) {j : Nat} {r : RecRule}
    (hj : rc.rules[j]? = some r) : StreamRecOk (s.envR env) rc o := by
  cases hnr : s.p.noRules
  · exact h.recsOk hnr hi ho
  · have R := h.recs i rc (o.1, { o.2.1 with ctors := [] }, []) hi
      (by rw [ruleOut_getElem?, ho, hnr]; rfl)
    have := R.nRules
    simp only [List.length_nil, List.length_eq_zero_iff] at this
    rw [this] at hj; exact nomatch hj

/-- **A stream recursor's type against its generated one's** (the comparison drops rules only). -/
theorem SpecWF.recsTy {env : Env} {s : BlockSpec} (h : SpecWF env s)
    {i : Nat} {rc : RecShape} {o : ConstantVal × TargetMajor × List Expr}
    (hi : s.p.recs[i]? = some rc) (ho : s.out[i]? = some o) :
    RecTyOk (s.envR env) o.1.levelParams (rc.mI + 1) rc.cvR.type o.1.type := by
  cases hnr : s.p.noRules
  · exact (h.recsOk hnr hi ho).ty
  · exact (h.recs i rc (o.1, { o.2.1 with ctors := [] }, []) hi
      (by rw [ruleOut_getElem?, ho, hnr]; rfl)).ty

/-- **The stream rules' right-hand sides are closed** (each is the generated one, closed, or
checked closed). -/
theorem SpecWF.rhsClosed {env : Env} {s : BlockSpec} (h : SpecWF env s) :
    ∀ rc ∈ s.p.recs, ∀ rl ∈ rc.rules, rl.rhs.looseBVarsBounded 0 = true := by
  intro rc hrc rl hrl
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hrc
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hrl
  obtain ⟨c, gty, hc, -, hcv, -⟩ := h.recTy i rc hi
  obtain ⟨rhss, hout, hlen, hall⟩ := h.outAt i c _ hc hcv
  have R := h.recsOk_of_rule hi hout hj
  have hjl : j < rc.rules.length := (List.getElem?_eq_some_iff.mp hj).1
  have h1 := R.nCtors
  have h2 := R.nRules
  obtain ⟨x, hx⟩ : ∃ x, (s.g.cls.getD c default).ctors[j]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by simp only at h1; omega)⟩
  obtain ⟨gr, hgr⟩ : ∃ gr, rhss[j]? = some gr :=
    ⟨_, List.getElem?_eq_getElem (by simp only at h2; omega)⟩
  obtain ⟨-, -, -, hok⟩ := R.rule j rl x gr hj hx hgr
  rcases hok with heq | ⟨hcl, -⟩
  · obtain ⟨xc, hxc⟩ : ∃ xc, (s.g.ctors.getD c [])[j]? = some xc :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hgr).1)⟩
    obtain ⟨rhs, hr, -, hcl, -⟩ := hall j xc hxc
    rw [hgr] at hr
    cases hr
    rw [heq]; exact hcl
  · exact hcl

/-- **A generated rule calls the recursor of every class its recursive fields go into.** -/
theorem classGenRule_recOf {g : ClassGen} {recOf : Nat → Option Name} {rlvls : List Level}
    {c : Nat} {x : ClassCtor} {rhs : Expr} (h : classGenRule g recOf rlvls c x = some rhs)
    {i t tele : Nat} (hi : i < x.nF) (hk : x.kinds.getD i .ordinary = .recursive t tele) :
    (recOf t).isSome = true := by
  unfold classGenRule at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ihs, hihs, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho⟩ := option_filterMapM_all hihs i (List.mem_range.mpr hi)
  simp only [hk] at ho
  cases hr : recOf t with
  | none => simp [hr] at ho
  | some r => rfl

/-- A list whose filter has one element has one index satisfying the filter. -/
theorem filter_length_one_index {α : Type} {P : α → Bool} :
    ∀ {l : List α}, (l.filter P).length = 1 → ∀ {i j : Nat} {a b : α},
      l[i]? = some a → l[j]? = some b → P a = true → P b = true → i = j
  | [], _, _, _, _, _, hi, _, _, _ => nomatch hi
  | y :: l, h, i, j, a, b, hi, hj, ha, hb => by
    by_cases hy : P y = true
    · rw [List.filter_cons_of_pos hy, List.length_cons] at h
      have h0 : l.filter P = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hno : ∀ k z, l[k]? = some z → P z = false := fun k z hz => by
        have := List.filter_eq_nil_iff.mp h0 z (List.mem_of_getElem? hz)
        simpa using this
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => rw [hno j b hj] at hb; exact nomatch hb
      | succ i => rw [hno i a hi] at ha; exact nomatch ha
    · rw [List.filter_cons_of_neg hy] at h
      cases i with
      | zero => cases hi; exact absurd ha hy
      | succ i =>
        cases j with
        | zero => cases hj; exact absurd hb hy
        | succ j => exact congrArg (· + 1) (filter_length_one_index h hi hj ha hb)

/-- **A class with a recursor**: stream recursor `i` is at class `c` (`classRecOf` finds one). -/
theorem classRecOf_isSome {recCls : List Nat} {cvGs : List ConstantVal} {i c : Nat}
    (hi : i < cvGs.length) (hc : recCls[i]? = some c) : (classRecOf recCls cvGs c).isSome = true := by
  unfold classRecOf
  rw [Option.isSome_map, List.find?_isSome]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, hc]
  simp

/-- **A class's recursor is a stream recursor at the class.** -/
theorem classRecOf_some {recCls : List Nat} {cvGs : List ConstantVal} {c : Nat}
    (h : (classRecOf recCls cvGs c).isSome = true) :
    ∃ i, i < cvGs.length ∧ recCls.getD i 0 = c := by
  unfold classRecOf at h
  rw [Option.isSome_map, List.find?_isSome] at h
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i, List.mem_range.mp hi, by simpa using he⟩

/-- **Every member class has a recursor**: each member is eliminated by a stream recursor
(`recOwn`), whose class is a class of that member (`recTy`), the only one (`memberCov`). -/
theorem SpecWF.memberRec {env : Env} {s : BlockSpec} (h : SpecWF env s) {c t : Nat}
    (hc : c < s.g.cls.length) (hm : (s.g.cls.getD c default).member = some t) :
    (classRecOf s.recCls s.cvGs c).isSome = true := by
  have hmem : (s.g.cls[c]'hc).member = some t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at hm; exact hm
  have ht : t < s.p.k := by
    obtain ⟨ms, hms, -⟩ := h.memberCls c t hm
    exact (List.getElem?_eq_some_iff.mp hms).1
  obtain ⟨rc, hrc, htgt, -⟩ := h.recOwn t ht
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hrc
  obtain ⟨c', gty, hc', -, hcv, htg, -⟩ := h.recTy i rc hi
  have hil : i < s.cvGs.length := (List.getElem?_eq_some_iff.mp hcv).1
  have hm' : (s.g.cls.getD c' default).member = some t := by
    cases hmc : (s.g.cls.getD c' default).member with
    | none => rw [hmc] at htg; simp only [Option.getD_none] at htg; omega
    | some t' => rw [hmc] at htg; simp only [Option.getD_some] at htg; rw [← htg, htgt]
  have hc'l : c' < s.g.cls.length := by
    apply Classical.byContradiction; intro hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm'
    exact nomatch hm'
  have hm'' : (s.g.cls[c']'hc'l).member = some t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc'l] at hm'; exact hm'
  obtain rfl : c = c' := filter_length_one_index (P := (·.member == some t)) (h.memberCov t ht)
    (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hc'l) (by simp [hmem])
    (by simp [hm''])
  exact classRecOf_isSome hil hc'

/-- **Every reached class has a recursor**: a member class by `memberRec`; a class a reached
class `c` calls, because `c`'s generated rules (`outAt`) apply its recursor. -/
theorem SpecWF.reachedRec {env : Env} {s : BlockSpec} (h : SpecWF env s) {t : Nat}
    (hr : s.Reached t) : (classRecOf s.recCls s.cvGs t).isSome = true := by
  induction hr with
  | member hc hm => exact h.memberRec hc hm
  | call _ hcall ih =>
    obtain ⟨i, hi, hci⟩ := classRecOf_some ih
    obtain ⟨x, hx, j, tele, hj, hk⟩ := hcall
    have hil : i < s.p.recs.length := h.recsLen ▸ hi
    obtain ⟨c', gty, hc', -, hcv, -⟩ := h.recTy i _ (List.getElem?_eq_getElem hil)
    rw [List.getD_eq_getElem?_getD, hc'] at hci
    simp only [Option.getD_some] at hci
    subst hci
    obtain ⟨rhss, -, -, hall⟩ := h.outAt i _ _ hc' hcv
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    obtain ⟨rhs, -, hrule, -⟩ := hall n x hn
    exact classGenRule_recOf hrule hj hk

/-- **The recursor the generated rules call at a class** (`classRecOf`): a stream recursor `r` at
that class, under that name, with its generated type and generated row. -/
theorem SpecWF.recCall {env : Env} {s : BlockSpec} (h : SpecWF env s) {t : Nat} {n : Name}
    (hn : classRecOf s.recCls s.cvGs t = some n) :
    ∃ (r : Nat) (rc : RecShape) (gty : Expr) (o : ConstantVal × TargetMajor × List Expr),
      s.recCls[r]? = some t ∧ s.p.recs[r]? = some rc ∧ rc.cvR.name = n ∧
      classGenRecTy s.g t = some gty ∧ s.cvGs[r]? = some { rc.cvR with type := gty } ∧
      s.out[r]? = some o ∧ o.1 = { rc.cvR with type := gty } := by
  unfold classRecOf at hn
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hn
  have hrl : r < s.cvGs.length := List.mem_range.mp (List.mem_of_find?_eq_some hr)
  have hrt : s.recCls.getD r 0 = t := by simpa using List.find?_some hr
  have hil : r < s.p.recs.length := h.recsLen ▸ hrl
  obtain ⟨c, gty, hc, hgty, hcv, -⟩ := h.recTy r _ (List.getElem?_eq_getElem hil)
  rw [List.getD_eq_getElem?_getD, hc, Option.getD_some] at hrt
  subst hrt
  obtain ⟨rhss, ho, -⟩ := h.outAt r c _ hc hcv
  refine ⟨r, _, gty, _, hc, List.getElem?_eq_getElem hil, ?_, hgty, hcv, ho, rfl⟩
  rw [← he, List.getD_eq_getElem?_getD, hcv]
  rfl

/-- **A recursor's rule `j` is its class's constructor `j`, and the stored rule is the generated
one**: stream recursor `r` at class `t` carries, for the class's `j`-th generator constructor `x`, a
rule naming `x` with `x`'s field count, and the family stores at that position the generated rule
at the recursor's own levels. -/
theorem SpecWF.ruleAt {env : Env} {s : BlockSpec} (h : SpecWF env s) (hnr : s.p.noRules = false)
    {r t : Nat} {rc : RecShape} {o : ConstantVal × TargetMajor × List Expr}
    (hr : s.p.recs[r]? = some rc) (ho : s.out[r]? = some o) (hc : s.recCls[r]? = some t)
    {j : Nat} {x : ClassCtor} (hx : (s.g.ctors.getD t [])[j]? = some x) :
    ∃ (rl : RecRule) (gen : Expr) (ctor : ConstantVal × Nat), rc.rules[j]? = some rl ∧
      rl.ctor = x.cv.name ∧ rl.nfields = x.nF ∧ o.2.2[j]? = some gen ∧
      classGenRule s.g (classRecOf s.recCls s.cvGs) (o.1.levelParams.map .param) t x = some gen ∧
      t < s.g.cls.length ∧ (s.g.cls.getD t default).ctors[j]? = some ctor ∧ x.cv = ctor.1 ∧
      x.nF = ctor.2 ∧
      instPisWith (s.g.cls.getD t default).ds
        (targetCtorAt (s.g.cls.getD t default) ctor.1) = some x.tyD := by
  obtain ⟨c, gty, hc', -, hcv, -⟩ := h.recTy r rc hr
  obtain rfl : c = t := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨rhss, ho', -, hall⟩ := h.outAt r c _ hc' hcv
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  have ht : c < s.g.cls.length := by
    rw [← h.ctorsLen]
    apply Classical.byContradiction; intro hn
    have hnone : s.g.ctors[c]? = none := List.getElem?_eq_none (by omega)
    rw [List.getD_eq_getElem?_getD, hnone] at hx
    exact nomatch hx
  obtain ⟨hl, hall2⟩ := h.classCtors c ht
  have hjl : j < (s.g.cls.getD c default).ctors.length := hl ▸ (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x', hx', hxc, hxn, hD, -⟩ := hall2 j _ (List.getElem?_eq_getElem hjl)
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  obtain ⟨gen, hgen, hcg, -⟩ := hall j x' hx
  have S := h.recsOk hnr hr ho
  have hrl : j < rc.rules.length := by rw [S.nCtors]; exact hjl
  obtain ⟨h1, h2, -⟩ := S.rule j _ _ gen (List.getElem?_eq_getElem hrl)
    (List.getElem?_eq_getElem hjl) hgen
  exact ⟨_, gen, _, List.getElem?_eq_getElem hrl, by rw [h1, hxc], by rw [h2, hxn], hgen, hcg, ht,
    List.getElem?_eq_getElem hjl, hxc, hxn, hD⟩

/-! ## The recursor stage's comparisons, kept (moved from `Unique/RecTy`, task #643) -/

local syntax "close_throw" term : tactic
local macro_rules
  | `(tactic| close_throw $h:term) =>
    `(tactic| first
        | exact nomatch $h
        | exact absurd $h (by
            simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            exact fun hh => nomatch hh))

/-- **`classRecTyOk`, inverted, with the comparison**: the stored constant is the record's at the
generated type, checked, and the stream's checked type is definitionally equal to it. -/
theorem classRecTyOk_defeq {mode : CheckMode} {fe : FEnv} {g : ClassGen} {k : Nat}
    {rc : RecShape} {cvRi : ConstantVal} {c : Nat} {cvG : ConstantVal}
    (h : classRecTyOk (pureOps mode) fe g k rc cvRi c = .ok cvG) :
    classConstOk (pureOps mode) fe cvG = .ok () ∧
      isDefEqCore mode false fe.env 0 cvRi.type cvG.type = .ok true := by
  unfold classRecTyOk at h
  simp only at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [ite_eq_right h1] at h; close_throw h
  rw [ite_eq_left h1] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + (g.cls.getD c default).nIdx)
    = true
  case neg => rw [ite_eq_right h2] at h; close_throw h
  rw [ite_eq_left h2] at h
  obtain ⟨gty, -, h⟩ := exceptBind_ok h
  obtain ⟨u, hchk, h⟩ := exceptBind_ok h
  unfold classRecTyCheck at hchk
  obtain ⟨u', hcvOk, hchk⟩ := exceptBind_ok hchk
  obtain ⟨b, hb', hchk⟩ := exceptBind_ok hchk
  by_cases hb : b = true
  case neg => rw [ite_eq_right hb] at hchk; close_throw hchk
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h hb
  cases u'
  exact ⟨hcvOk, hb'⟩

/-- **`classRecTysOk`, inverted, with the comparisons**: per recursor record, its class, its
generated constant, the install's run facts, and the comparison of the paired stream type. -/
theorem classRecTysOk_defeq {mode : CheckMode} {fe : FEnv} {g : ClassGen} {k : Nat} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal} {cls : List Nat} {cvGs : List ConstantVal},
      classRecTysOk (pureOps mode) fe g k recs cvs cls = .ok cvGs →
      ∀ (i : Nat) (rc : RecShape) (cv : ConstantVal), recs[i]? = some rc → cvs[i]? = some cv →
        ∃ c cvG, cls[i]? = some c ∧ cvGs[i]? = some cvG ∧
          Nonempty (ClassRecTyRun mode fe g k rc c cvG) ∧
          isDefEqCore mode false fe.env 0 cv.type cvG.type = .ok true
  | [], _, _, _, _ => fun _ _ _ h => nomatch h
  | rc :: rcs, cv :: cvs, c :: cs, cvGs, h => by
    unfold classRecTysOk at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro i rc' cv' hi hci
    cases i with
    | zero =>
      obtain rfl : rc = rc' := by simpa using hi
      obtain rfl : cv = cv' := by simpa using hci
      exact ⟨c, x, rfl, rfl, classRecTyOk_run hx, (classRecTyOk_defeq hx).2⟩
    | succ i => simpa using classRecTysOk_defeq hxs i rc' cv' (by simpa using hi) (by simpa using hci)
  | _ :: _, [], _, cvGs, h => by
    simp [classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, _ :: _, [], cvGs, h => by
    simp [classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h

/-- **`classStreamRecs`, inverted**: the stream's recursor constants, each checked. -/
theorem classStreamRecs_checked {mode : CheckMode} {env : Env} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal},
      classStreamRecs (pureOps mode) (mkFEnv env) recs = .ok cvs →
      cvs = recs.map (·.cvR) ∧
        ∀ rc ∈ recs, ∃ a b c, checkConstantVal (pureOps mode) env rc.cvR a b c = .ok ()
  | [], cvs, h => by
    simp only [classStreamRecs, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨h.symm, fun _ h => nomatch h⟩
  | rc :: rcs, cvs, h => by
    unfold classStreamRecs at h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases u
    obtain ⟨hl, hall⟩ := classStreamRecs_checked hxs
    refine ⟨by rw [hl]; rfl, fun rc' hrc' => ?_⟩
    rcases List.mem_cons.mp hrc' with rfl | hm
    · rw [checkConstantValF_eq] at hu
      exact ⟨_, _, _, hu⟩
    · exact hall rc' hm

end ConLeche
