module

public import ConLeche.Cached.StateC

@[expose] public section

/-!
# Partial evaluation of loops: the syntactic part

A proof by reflection makes the kernel run a program, and a program's loop is a recursor that
fires again and again at one prefix: the same parameters, motives and minor premises, a new major
premise each time.  The core specialises such a recursor to its prefix
(`--loop-partial-evaluation`):

* **The trigger.**  An ι step records the induction hypotheses its reduct contains
  (`markHypsM`).  Reducing one of them is the second round of a loop, and under `whnf` it fires
  through the prefix's *specialised recursor* (`SpecRec`, `loopIotaI`).
* **The rules.**  A specialised recursor's rule for a constructor is the stored rule at the
  prefix, with its induction hypotheses folded back into the specialised recursor
  (`specRuleBodyM`) and head-normalised, once, over loose bound variables for the
  constructor's fields.  The recursors that get stuck in it are specialised in turn
  (`specialiseM`), each kept on its major premise as that has been reduced (`keepMajorI`).
* **Projections.**  Compiled structural recursion evaluates to a pair of the result and all earlier
  ones, and a recursive call is a projection of one, `(R n).1.2` or, at a constructor with more recursive
  fields, `⟨R a, R b⟩.1.1`.  Such a chain is resolved without evaluating a pair (`resolveProjsM`), to a
  recursor specialised to the projections too (`foldProjsM`).
* **When a rule is normalised.**  At its second firing at the prefix, where the plain ι step that has
  produced the loop's hypothesis counts as one (`LoopState.fired`): a rule that fires once, as a
  loop's exit often does, would not repay it.  Until then a rule fires as it is stored, at the prefix and
  with its induction hypotheses folded (`specRuleI`).
* **Markers.**  An argument of a normalised rule that is not evaluated yet is replaced by a marker, a constant
  that stands for it, applied to its variables (`markM`).  The term behind a marker is normalised when it is first
  evaluated (`markRuleI`), and its own unevaluated arguments become markers in turn.  So is a λ-expression that is
  passed on, in a rule or by the term that enters a loop (`markEntryM`).

**Only inside `whnf`.**  The rules are normalised with δ, so a firing can answer past the point
where the lazy δ comparison wants to stop: a sum on a 32-bit literal, say, evaluated to a
constructor term and then peeled in unary.  `whnf` unfolds that far anyway, so loops run
specialised in its loop alone, on memos of their own (`LoopState.coreC`, `LoopState.whnfC`).

The terms that stand for the specialised recursors (`specConst`) stay there too.  A term that
leaves the loop, as `whnf`'s answer or for the inference and comparison of a major premise's
rescue, has every one of them unfolded (`unspecM`).

The functions of the knot (`loopIotaI`, `specRuleI`, `markRuleI`) and `resolveProjsM` are in
`ConLeche/Cached/CoreC.lean`.
-/

namespace ConLeche.Cached

open ConLeche

/-! ## Open values

The normalisation of a rule or definition body reduces a term with loose bound variables in
place.  A substitution under binders then has to lift the values it puts there.  Closed values,
all there are outside such a normalisation, need no lifting and take the plain walks. -/

/-- `e` has a loose bound variable (the cached bound). -/
@[inline] def isOpen (e : Expr) : Bool := e.bvarB != 0

/-- `Expr.instantiateRevRange` at values that may be open (`opn`: one of them may be). -/
@[inline] def instRevRangeAt (opn : Bool) (t : Expr) (args : Array Expr) (s i : Nat) : Expr :=
  if opn then Expr.instantiateLiftC t (args.extract s i).toList.reverse
  else Expr.instantiateRevRange t args s i

/-! ## The specialised recursors' constants -/

/-- The number the specialised recursors are counted from: the range of a free variable from here on
does not fit a term's cached word (`satRange`), which marks the terms that mention one
(`mentionsSpec`). -/
def specBase : Nat := 32768

/-- **The constant of the specialised recursor number `i`**: a free variable that is typed by a free
variable of the same index.  A variable's type mentions earlier variables only, so this one occurs
in no term the rest of the checker works on, whatever the input: it is well scoped at no depth. -/
def specConst (i : Nat) : Expr :=
  .fvar (specBase + i) (.fvar (specBase + i) (.sort .zero))

/-- The number of a specialised recursor's constant. -/
def specNum? : Expr → Option Nat
  | .fvar i (.fvar j _) => if i == j && specBase ≤ i then some (i - specBase) else none
  | _ => none

/-- Can `e` mention a specialised recursor?  (Read off the cached word; a term under more than
32766 binders can answer `true` as well.) -/
@[inline] def mentionsSpec (e : Expr) : Bool := e.fvarBRaw == satRange

/-- Update the declaration's loops, taken out of the state for the update. -/
@[inline] def modifyLoops (f : LoopState → LoopState) : CheckCM Unit :=
  modify fun s =>
    let l := s.loops
    let s := { s with loops := {} }
    { s with loops := f l }

/-- The declaration has specialised a recursor. -/
@[inline] def hasSpecsM : CheckCM Bool := do
  pure !(← get).loops.specs.isEmpty

/-- The specialised recursor a spine is headed by; none at a marker. -/
def specHeadM (e : Expr) : CheckCM (Option (Nat × SpecRec)) := do
  match specNum? (Expr.getAppFn e) with
  | some i =>
    match (← get).loops.specs[i]? with
    | some sr => pure (if sr.mark.isSome then none else some (i, sr))
    | none => pure none
  | none => pure none

/-! ## Unfolding one -/

/-- The projections `ps` of `e`, innermost first. -/
def projChain (ps : List (Name × Nat)) (e : Expr) : Expr :=
  ps.foldl (fun e (p : Name × Nat) => .proj p.1 p.2 e) e

/-- The number of arguments the constant of `sr` always has: its parameters, and where it stands for
projections of the recursor's result all up to the major premise. -/
def SpecRec.need (sr : SpecRec) : Nat := if sr.projs.isEmpty then sr.k else sr.majorPos + 1

/-- `R args`, for `R` the constant of `sr`, as the recursor's application. -/
def SpecRec.unfold (sr : SpecRec) (args : Array Expr) : Expr :=
  let f := if sr.k = 0 then sr.out else instRevRangeAt (args.any isOpen) sr.out args 0 sr.k
  let m := sr.majorPos + 1
  mkAppRange (projChain sr.projs (mkAppRange f args sr.k m))
    args m args.size

/-- Record that `e` unfolds to `r`, in both directions. -/
@[inline] def recordOut (e : Expr) (r : Option Expr)
    (m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr) :
    Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr :=
  let (o, i) := m
  (o.insert e r, match r with | some r => i.insert r e | none => i)

/-- The answer for `e`, memoized. -/
@[inline] def memoOut (e : Expr)
    (x : StateM (Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr) (Option Expr)) :
    StateM (Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr) (Option Expr) := do
  match (← get).1[e]? with
  | some r => pure r
  | none =>
    let r ← x
    modify (recordOut e r)
    pure r

/-- Unfold every specialised recursor in the spine `e args` (each argument with the fact that it
has changed); `none` where there is none, so that a term without one stays the same object.  The
memo is the declaration's (`LoopState.outC`): equal terms leave the loop as one object.  A spine's
entry is its topmost node. -/
def unspecGo (specs : Array SpecRec) (e : Expr) (args : List (Expr × Bool)) :
    StateM (Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr) (Option Expr) :=
  if !mentionsSpec e then pure (spine none) else
  match e with
  | .app f a =>
    if args.isEmpty then memoOut e do
      let a' ← unspecGo specs a []
      unspecGo specs f [(a'.getD a, a'.isSome)]
    else do
      let a' ← unspecGo specs a []
      unspecGo specs f ((a'.getD a, a'.isSome) :: args)
  | .fvar .. =>
    match (specNum? e).bind (specs[·]?) with
    | some sr => pure (some (sr.unfold (args.map (·.1)).toArray))
    | none => pure (spine none)
  | .bvar _ | .sort _ | .lit _ | .const .. => pure (spine none)
  | .lam t b => do
    let r ← memoOut e do
      let t' ← unspecGo specs t []
      let b' ← unspecGo specs b []
      pure (if t'.isNone && b'.isNone then none else some (Expr.lam (t'.getD t) (b'.getD b)))
    pure (spine r)
  | .forallE t b => do
    let r ← memoOut e do
      let t' ← unspecGo specs t []
      let b' ← unspecGo specs b []
      pure (if t'.isNone && b'.isNone then none else some (Expr.forallE (t'.getD t) (b'.getD b)))
    pure (spine r)
  | .letE t v b => do
    let r ← memoOut e do
      let t' ← unspecGo specs t []
      let v' ← unspecGo specs v []
      let b' ← unspecGo specs b []
      pure (if t'.isNone && v'.isNone && b'.isNone then none
        else some (Expr.letE (t'.getD t) (v'.getD v) (b'.getD b)))
    pure (spine r)
  | .proj sn i b => do
    let r ← memoOut e do
      let b' ← unspecGo specs b []
      pure (b'.map (Expr.proj sn i ·))
    pure (spine r)
where
  /-- The head's answer applied to the arguments. -/
  spine (r : Option Expr) : Option Expr :=
    if r.isNone && args.all (!·.2) then none
    else some (Expr.mkAppN (r.getD e) (args.map (·.1)))

/-- **A term that leaves `whnf`'s loop** mentions no specialised recursor: each one unfolded. -/
def unspecM (e : Expr) : CheckCM Expr := do
  if (← get).loops.specs.isEmpty then return e
  modifyGet fun s =>
    let l := s.loops
    let s := { s with loops := {} }
    let (o, i) := (l.outC, l.inC)
    let l := { l with outC := {}, inC := {} }
    let (r, o, i) := (unspecGo l.specs e []).run (o, i)
    (r.getD e, { s with loops := { l with outC := o, inC := i } })

/-- A term that enters `whnf`'s loop, as the loop knows it if it came from there, and the loop's
answer for it if it has one. -/
def enterLoopM (e : Expr) : CheckCM (Expr × Option Expr) := do
  let l := (← get).loops
  let e := (l.inC[e]?).getD e
  pure (e, l.whnfC[e]?)

/-- The closed term `e` of the loop as it was called there before it left, if it mentions no specialised
constant and has left before. -/
@[inline] def knownAsM (e : Expr) : CheckCM (Option Expr) := do
  if isOpen e || mentionsSpec e then pure none else pure (← get).loops.inC[e]?

/-- `x` as part of the normalisation of a body in which `v` is the field of the rule for
`Nat.succ`, on memos of its own for the open terms: what the loops know of a body's variables means
something for that body only.  All their other tables stay, and keep what `x` adds to them. -/
@[inline] def inBodyM {α : Type} (v : Option Nat) (x : CheckCM α) : CheckCM α := do
  let (c, w, v₀) ← modifyGet fun s =>
    let l := s.loops
    let s := { s with loops := {} }
    ((l.openCoreC, l.openWhnfC, l.natVar),
      { s with loops := { l with openCoreC := {}, openWhnfC := {}, natVar := v } })
  let r ← x
  modifyLoops fun l => { l with openCoreC := c, openWhnfC := w, natVar := v₀ }
  pure r

/-- **Leave the loop for `x`**: the core outside of it, on terms that are unfolded, and in no body.
The recursors specialised so far, their rules and the memos of the closed terms serve `x` too, whose
`whnf` enters loops again.  It only adds recursors, so a term of the loop stands for the same after
`x` as before. -/
@[inline] def outsideM {α : Type} (x : CheckCM α) : CheckCM α := inBodyM none x

/-! ## Making one -/

/-- At least two rules. -/
@[inline] def twoRules : List RecRule → Bool
  | _ :: _ :: _ => true
  | _ => false

/-- The number of parameters of the constructor of the first rule. -/
def ctorParams (find? : Name → Option ConstantInfo) : List RecRule → Nat
  | rl :: _ =>
    match find? rl.ctor with
    | some (.ctorInfo _ nP _ _) => nP
    | _ => 0
  | [] => 0

/-- Are the rules those for `Nat.zero` and `Nat.succ`, in this order?  (`nP`: the number of parameters
of their constructors.) -/
def isNatRules (nP : Nat) : List RecRule → Bool
  | rz :: rs :: _ =>
    nameIsC rz.ctor natZeroName && nameIsC rs.ctor natSuccName && nP == 0 && rz.nfields == 0 &&
      rs.nfields == 1
  | _ => false

/-- A recursor whose every rule fires without a certificate, at the levels `us`, and whose rules'
constructors have the same number of parameters (`SpecRec.nP`). -/
def specialisable (find? : Name → Option ConstantInfo) (cv : ConstantVal) (us : List Level)
    (mI rP : Nat) (isK : Bool) (rules : List RecRule) : Bool :=
  us.length == cv.levelParams.length && rP ≤ mI && (Expr.peelPis (mI + 1) cv.type).isSome &&
  rules.all fun rl =>
    match find? rl.ctor with
    | some (.ctorInfo cvj nP _ induct) =>
      nP == ctorParams find? rules &&
        iotaNoCert find? isK induct (recFireLevelCount rl cvj.levelParams)
    | _ => false

/-- The constants the core computes with are what it takes them for, where they are stored: the
operations on literals definitions, the truth values constructors without fields, and `Nat.succ` a
constructor; and `Nat.zero` is stored, as a constructor.  Loops are specialised only
then.  (Every operation is checked at its declaration; a type former or a constructor could take
its name.) -/
def litOpsOk (find? : Name → Option ConstantInfo) : Bool :=
  [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName,
    natGcdName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
    byteArraySizeName, byteArrayGetAsNatName].all (fun c =>
      match find? c with
      | none | some (.defnInfo ..) => true
      | _ => false) &&
  [boolTrueName, boolFalseName].all (fun c =>
    match find? c with
    | none => true
    | some (.ctorInfo cv ..) => !cv.type.isForallE
    | _ => false) &&
  (match find? natSuccName with
  | none | some (.ctorInfo ..) => true
  | _ => false) &&
  find? natZeroName matches some (.ctorInfo ..)

/-- Add the loose bound variables of `e` at binder depth `d` to a set, as indices at depth `0`
(a memoised walk). -/
def looseBVarsGo (e : Expr) (d : Nat) :
    StateM (Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit) Unit := do
  if e.bvarB ≤ d then pure ()
  else if (← get).1.contains (e, d) then pure ()
  else
    match e with
    | .bvar j => modify fun (v, r) => (v, r.insert (j - d) ())
    | .app f a => do
      looseBVarsGo f d; looseBVarsGo a d
      modify fun (v, r) => (v.insert (e, d) (), r)
    | .lam t b | .forallE t b => do
      looseBVarsGo t d; looseBVarsGo b (d + 1)
      modify fun (v, r) => (v.insert (e, d) (), r)
    | .letE t v b => do
      looseBVarsGo t d; looseBVarsGo v d; looseBVarsGo b (d + 1)
      modify fun (v, r) => (v.insert (e, d) (), r)
    | .proj _ _ b => looseBVarsGo b d
    | _ => pure ()

/-- The loose bound variables of a prefix, outermost (largest) first. -/
def prefixBVars (pre : List Expr) : List Nat :=
  let n := pre.foldl (fun n a => max n a.bvarB) 0
  if n = 0 then [] else
  let ((), _, r) := (pre.forM (looseBVarsGo · 0)).run ({}, {})
  (List.range n).reverse.filter r.contains

/-- The variables `ps` renumbered: at index `ps[q]` the `q`-th parameter `#(k - 1 - q)`, for `k` of
them. -/
def renumber (ps : List Nat) : List Expr :=
  let vs := ps.zipIdx.foldl (fun vs (j, q) => vs.set! j (.mkBvar (ps.length - 1 - q)))
    (Array.replicate (ps.foldl max 0 + 1) (Expr.mkBvar 0))
  vs.toList

/-- Record a specialised recursor under the next number (`ix`: its entry in an index). -/
def newSpecM (sr : Nat → SpecRec) (ix : Nat → LoopState → LoopState) : CheckCM Nat := do
  let i := (← get).loops.specs.size
  modifyLoops fun l => ix i { l with specs := l.specs.push (sr i) }
  pure i

/-- The arguments `pre` with their loose bound variables renumbered as parameters, and these variables,
the parameters' values here. -/
def abstractVars (pre : Array Expr) : List Nat × Array Expr :=
  -- one variable that is `#0` already
  if pre.all (·.bvarB ≤ 1) then (if pre.any isOpen then [0] else [], pre) else
  let ps := prefixBVars pre.toList
  if ps.isEmpty then (ps, pre) else
    let vs := renumber ps
    (ps, pre.map (Expr.instantiateLiftC · vs))

/-- The specialised recursor of `c.{us} pre`, made on first use: its number, and the bound
variables that are its parameters' values here.  A prefix that is known with its specialised constants
unfolded is the same recursor's. -/
def getSpecM (c : Name) (us : List Level) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule) (nP : Nat) (pre : Array Expr) : CheckCM (Nat × List Nat) := do
  let (ps, pre) := abstractVars pre
  let k := ps.length
  let key := mkAppRange (.const c us) pre 0 pre.size
  match (← get).loops.specIx[(key, k)]? with
  | some i => pure (i, ps)
  | none => do
    let out ← unspecM key
    match (← get).loops.specIx[(out, k)]? with
    | some i => do
      modifyLoops fun l => { l with specIx := l.specIx.insert (key, k) i }
      pure (i, ps)
    | none => do
      let i ← newSpecM (fun i =>
          { recN := c, us, k, pre, out, mI, rP, isK, rules, nP, isNat := isNatRules nP rules, root := i })
        (fun i l => { l with specIx := (l.specIx.insert (key, k) i).insertIfNew (out, k) i })
      pure (i, ps)

/-- The projection `(sn, j)` of the specialised recursor number `i`, made on first use. -/
def getProjSpecM (i : Nat) (sr : SpecRec) (sn : Name) (j : Nat) : CheckCM Nat := do
  match (← get).loops.projIx[(i, sn, j)]? with
  | some i' => pure i'
  | none =>
    let i' ← newSpecM (fun _ => { sr with projs := sr.projs ++ [(sn, j)] })
      (fun i' l => { l with projIx := l.projIx.insert (i, sn, j) i' })
    pure i'

/-- The specialised recursor number `i`, projected by `projs`. -/
def getProjSpecsM (i : Nat) : List (Name × Nat) → CheckCM Nat
  | [] => pure i
  | (sn, j) :: projs => do
    match (← get).loops.specs[i]? with
    | some sr => getProjSpecsM (← getProjSpecM i sr sn j) projs
    | none => throw (.internal "getProjSpecsM: no such specialised recursor")

/-- **Projections folded into the loop**: `(R p⃗ i⃗ x).j`, with `R` a specialised recursor, is
the projected recursor's application `R_j p⃗ i⃗ x`, and so for more projections (`ps`, innermost first).  A
loop over a tuple of which one component is demanded, as compiled structural recursion is (`brecOn`), then
computes that component only. -/
def foldProjsM (b : Expr) (sn : Name) (j : Nat) (ps : List (Name × Nat)) : CheckCM (Option Expr) := do
  match ← specHeadM b with
  | some (i, sr) =>
    let args := getAppArgsArr b
    if args.size == sr.majorPos + 1 then
      let i' ← getProjSpecsM (← getProjSpecM i sr sn j) ps
      pure (some (mkAppRange (specConst i') args 0 args.size))
    else pure none
  | none => pure none

/-! ## Specialising a normalised body -/

/-- `n` λs around `b`.  Their domains are never read: the λs only bind the rule's variables, and
every use applies them all. -/
def closeLams : Nat → Expr → Expr
  | 0, b => b
  | n + 1, b => closeLams n (.lam (.sort .zero) b)

/-- The number of leading λs. -/
def lamCount : Expr → Nat
  | .lam _ b => lamCount b + 1
  | _ => 0

/-- `v` with the body under its `k` leading λs replaced by `w`. -/
def withLamBody : Nat → Expr → Expr → Expr
  | k + 1, .lam ty b, w => .lam ty (withLamBody k b w)
  | _, _, w => w

/-- The rule of the specialised recursor number `i` (`sr`, without projections) for the constructor
of `rl`, before normalisation: the stored rule's body at the prefix, with the specialised recursor
at its parameters for the induction hypotheses' prefix (the variable `ruleBodyAtM` binds outside
the prefix).  Its loose bound variables are the constructor's fields, then the parameters. -/
def specRuleBodyM (fe : FEnv) (i : Nat) (sr : SpecRec) (rl : RecRule) : CheckCM Expr := do
  let body ← ruleBodyAtM fe sr.recN rl.ctor sr.recN rl.ctor sr.us
  let R := (List.range sr.k).foldl (fun f q => Expr.app f (.mkBvar (sr.k - 1 - q)))
    (specConst i)
  pure (Expr.instantiateLiftC body (sr.pre.toList.reverse ++ [R]) rl.nfields)

/-- Record that the rule for `cj` of the specialised recursor number `i` has fired. -/
@[inline] def markFiredM (i : Nat) (cj : Name) : CheckCM Unit :=
  modifyLoops fun l => { l with fired := l.fired.insert (i, cj) () }

/-- The recursor `c.{us}` at the prefix `pre`, projected (`projs`) and applied to `args[s:]`, as its
specialised recursor's application. -/
def specAppM (c : Name) (us : List Level) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule) (nP : Nat) (pre : Array Expr) (projs : List (Name × Nat)) (args : Array Expr)
    (s : Nat) : CheckCM Expr := do
  let (i, ps) ← getSpecM c us mI rP isK rules nP pre
  let i ← getProjSpecsM i projs
  let f := ps.foldl (fun f j => Expr.app f (.mkBvar j)) (specConst i)
  pure (mkAppRange f args s args.size)

mutual

/-- **Specialise what a head-normalised body is stuck on**: the recursor at its head, through
projections and major premises, becomes its specialised recursor. -/
def specialiseM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  match Expr.getAppFn e with
  | .proj .. => specialiseHeadM find? e
  | .const c us => do
    let args := getAppArgsArr e
    match find? c with
    | some (.recInfo cv mI rP isK rules) =>
      if mI < args.size && specialisable find? cv us mI rP isK rules then do
        let major ← specialiseArgM find? e (args.size - 1 - mI)
        specAppM c us mI rP isK rules (ctorParams find? rules) (args.extract 0 rP) [] (args.set! mI major) rP
      else pure e
    | _ => pure e
  | .fvar .. => do
    match ← specHeadM e with
    | some (_, sr) =>
      let args := getAppArgsArr e
      -- one with a parameter that is no variable here is specialised to its value too
      if sr.majorPos < args.size &&
          (args.extract 0 sr.k).any (fun a => !(a matches .bvar _)) then do
        let major ← specialiseArgM find? e (args.size - 1 - sr.majorPos)
        specAppM sr.recN sr.us sr.mI sr.rP sr.isK sr.rules sr.nP
          (sr.pre.map (instRevRangeAt (args.any isOpen) · args 0 sr.k)) sr.projs
          (args.set! sr.majorPos major) sr.k
      else pure e
    | none => pure e
  | _ => pure e
termination_by (sizeOf e, 1)

/-- The argument at position `n` from the end of the spine `e`, specialised. -/
def specialiseArgM (find? : Name → Option ConstantInfo) (e : Expr) (n : Nat) : CheckCM Expr := do
  match e, n with
  | .app _ a, 0 => specialiseM find? a
  | .app f _, n + 1 => specialiseArgM find? f n
  | e, _ => pure e
termination_by (sizeOf e, 0)

/-- The spine `e` with the projection at its head specialised. -/
def specialiseHeadM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  match e with
  | .app f a => pure (.app (← specialiseHeadM find? f) a)
  | .proj sn j b => do
    let b ← specialiseM find? b
    pure ((← foldProjsM b sn j []).getD (.proj sn j b))
  | e => pure e
termination_by (sizeOf e, 0)

end

/-! ## The hypotheses -/

/-- Record `a` where it is an induction hypothesis, from the rule for `cj`: headed by the recursor
`c`; with loose bound variables too, in the normalisation of a body. -/
@[inline] def markHypM (c cj : Name) (a : Expr) : CheckCM Unit :=
  match Expr.getAppFn a with
  | .const c' _ =>
    if c' == c then modifyLoops fun l => { l with hyps := l.hyps.insert a cj }
    else pure ()
  | _ => pure ()

/-- The walk of `markHypsM` along the spine. -/
def markHypsGo (c cj : Name) : Expr → CheckCM Unit
  | .app f a => do markHypM c cj a; markHypsGo c cj f
  | _ => pure ()

/-- Record the induction hypotheses among the arguments of an ι step's reduct, from the rule for `cj`:
the ones headed by the recursor `c`. -/
@[inline] def markHypsM (c cj : Name) (e : Expr) : CheckCM Unit := do
  if (← get).loops.enabled then markHypsGo c cj e

/-- `x`, where an ι step has produced an induction hypothesis; `none` elsewhere, at the cost of
the test alone (`x` is a function so that its arguments are computed only where it runs). -/
@[inline] def ifHypsM {α : Type} (x : Unit → CheckCM (Option α)) : CheckCM (Option α) := do
  if (← get).loops.hyps.isEmpty then pure none else x ()

/-- The variable that is the field, in a rule for `Nat.succ` (`openMajorView`): the innermost one,
where the major premise has been head-normalised (`first`). -/
def ruleNatVar (first : Bool) (ctor : Name) : Option Nat :=
  if first && ctor == natSuccName then some 0 else none

/-- The number of arguments of an operation the core computes on literals. -/
def litOpArity? (c : Name) : Option Nat :=
  if (NatBinOp.ofName? c).isSome || nameIsC c byteArrayGetAsNatName then some 2
  else if nameIsC c byteArraySizeName then some 1
  else none

/-- An operation the core computes on literals, `c` applied to `nargs` arguments, that is not to be
unfolded: an argument is a variable (`opn`) or missing, and can be a literal later.  At the head of a
body (`body`), which will be applied to further arguments or not, one at its number of arguments is
left alone too: only its instance is computed, or unfolded. -/
def isPendingLitOp (body opn : Bool) (c : Name) (nargs : Nat) : Bool :=
  match litOpArity? c with
  | some n => opn || nargs < n || body && nargs == n
  | none => false

/-! ## Markers -/

/-- The number of the marker of the term `body` with `k` parameters, made on first use.  Equal terms have
one marker. -/
def getMarkM (body : Expr) (k : Nat) : CheckCM Nat := do
  match (← get).loops.markIx[(body, k)]? with
  | some i => pure i
  | none => do
    let out ← unspecM body
    newSpecM
      (fun i => { recN := .anonymous, us := [], k, pre := #[], out, mI := 0, rP := 0, isK := false, rules := [],
                  nP := 0, isNat := false, root := i, mark := some body })
      (fun i l => { l with markIx := l.markIx.insert (body, k) i })

/-- **The marker of the term `e`**: a constant that stands for `e`, with its loose bound variables as
parameters, applied to these variables. -/
def markM (e : Expr) : CheckCM Expr := do
  let (ps, pre) := abstractVars #[e]
  let i ← getMarkM (spineArg pre 0) ps.length
  pure (ps.foldl (fun f j => Expr.app f (.mkBvar j)) (specConst i))

/-- A term that does not wait for its evaluation: an application of a variable or of a specialised constant,
or a chain of projections of one, which takes no step before the variable has a value, or is a step of a loop. -/
def isDirect : Expr → Bool
  | .bvar _ | .fvar .. => true
  | .app f _ => isDirect f
  | .proj _ _ b => isDirect b
  | _ => false

/-- An application that stays in a rule, with its arguments marked: one that is direct, or whose head is
a constructor or a type former, so that it is its own weak head normal form. -/
def keepsHead (find? : Name → Option ConstantInfo) (e : Expr) : Bool :=
  match Expr.getAppFn e with
  | .const c _ =>
    match find? c with
    | some (.ctorInfo ..) | some (.indInfo ..) => true
    | _ => false
  | h => isDirect h

/-- Is `e` a λ-expression with something to prepare under its λs?  Not where its body is a variable, a value or an
application that stays in a rule (`keepsHead`): `λ i h. P i (lt_succ_of_lt h)` hands its arguments on. -/
def isCode (find? : Name → Option ConstantInfo) : Expr → Bool
  | .lam _ b =>
    match b with
    | .lam .. => isCode find? b
    | .app .. | .proj .. => !keepsHead find? b
    | .letE .. => true
    | _ => false
  | _ => false

/-- `e = f a` with `f` and `a` replaced; the same object where they are the same. -/
@[inline] def updApp (e f a f' a' : Expr) : Expr := if f' == f && a' == a then e else .app f' a'

/-- `e = b.j` with `b` replaced; the same object where it is the same. -/
@[inline] def updProj (e : Expr) (sn : Name) (j : Nat) (b b' : Expr) : Expr :=
  if b' == b then e else .proj sn j b'

/-- `x`, memoized in `LoopState.markC`. -/
@[inline] def memoMark (e : Expr) (x : CheckCM Expr) : CheckCM Expr := do
  match (← get).loops.markC[e]? with
  | some r => pure r
  | none => do
    let r ← x
    modifyLoops fun l => { l with markC := l.markC.insert e r }
    pure r

mutual

/-- **An argument of a prepared rule, which is not evaluated yet**: a marker for it (`markM`), so that what is
in it is prepared when, and if, it is evaluated.  A term without variables of the rule stays, being evaluated
once and then found in the memo; and so does what is a weak head normal form, with the fields of a
constructor application treated alike. -/
def markArgM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  if !isOpen e then pure e else
  match e with
  | .lam .. => if isCode find? e then markM e else pure e
  | .app f a => memoMark e do
    if keepsHead find? f then pure (updApp e f a (← markArgsM find? f) (← markArgM find? a))
    else markM e
  | .proj sn j b => if isDirect b then pure (updProj e sn j b (← markArgM find? b)) else markM e
  | .letE .. => markM e
  | _ => pure e
termination_by (sizeOf e, 1)

/-- The spine `e` with its arguments marked. -/
def markArgsM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  match e with
  | .app f a => pure (updApp e f a (← markArgsM find? f) (← markArgM find? a))
  | .proj sn j b => pure (updProj e sn j b (← markArgM find? b))
  | e => pure e
termination_by (sizeOf e, 0)

end

mutual

/-- **Mark what is not evaluated in a head-normalised body**: the arguments, but not what the head is stuck on
(`markForcedM`). -/
def markBodyM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  match Expr.getAppFn e with
  | .proj .. => markSpineM find? e none
  | .const c _ =>
    match find? c with
    | some (.recInfo _ mI _ _ _) =>
      let n := iotaNumArgs e 0
      markSpineM find? e (if mI < n then some (n - 1 - mI) else none)
    | _ => markSpineM find? e none
  | .fvar .. => do
    match ← specHeadM e with
    | some (_, sr) =>
      let n := iotaNumArgs e 0
      markSpineM find? e (if sr.majorPos < n then some (n - 1 - sr.majorPos) else none)
    | none => markSpineM find? e none
  | _ => markSpineM find? e none
termination_by (sizeOf e, 2)

/-- What a head is stuck on: a head normal form as a body, any other term as an argument. -/
def markForcedM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  match Expr.getAppFn e with
  | .const c _ =>
    match find? c with
    | some (.defnInfo ..) => if (litOpArity? c).isSome then markBodyM find? e else markArgM find? e
    | _ => markBodyM find? e
  | .lam .. | .letE .. => markArgM find? e
  | _ => markBodyM find? e
termination_by (sizeOf e, 3)

/-- The spine `e` with its arguments marked; the one at position `n` from the end is what the head is stuck on. -/
def markSpineM (find? : Name → Option ConstantInfo) (e : Expr) (n : Option Nat) : CheckCM Expr := do
  match e with
  | .app f a => do
    let a' ← if n == some 0 then markForcedM find? a else markArgM find? a
    let f' ← markSpineM find? f (match n with | some (n + 1) => some n | _ => none)
    pure (updApp e f a f' a')
  | .proj sn j b => pure (updProj e sn j b (← markForcedM find? b))
  | e => pure e
termination_by (sizeOf e, 1)

end

/-- **Mark what is not evaluated in a body that is stored.**  The memo is for this walk only: a body with a
second reference to its nodes would be instantiated as a term that shares them, with a table each time. -/
def markStoredM (find? : Name → Option ConstantInfo) (e : Expr) : CheckCM Expr := do
  let r ← markBodyM find? e
  unless (← get).loops.markC.isEmpty do modifyLoops fun l => { l with markC := {} }
  pure r

/-- A marker for each closed λ-expression in a list that has something to prepare. -/
def markCodeM (find? : Name → Option ConstantInfo) : List Expr → CheckCM (List Expr)
  | [] => pure []
  | a :: as => do
    let a ← if isCode find? a && !isOpen a then markM a else pure a
    pure (a :: (← markCodeM find? as))

/-- The arguments `args[s:]` with which a loop is entered: a closed λ-expression among them is code that the
loop runs, and gets a marker. -/
def markEntryM (find? : Name → Option ConstantInfo) (args : Array Expr) (s : Nat) : CheckCM (Array Expr) := do
  let args ← pure (args.extract s args.size)
  if args.any (isCode find?) then pure (← markCodeM find? args.toList).toArray else pure args

end ConLeche.Cached
