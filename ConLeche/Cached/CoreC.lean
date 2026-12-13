module

public import ConLeche.Cached.StateC

@[expose] public section

/-!
# The cached checker core

The core over the computed-field representation: `whnfCore`, `whnf`,
`infer`, `inferIO` and `defeq`, each memoized in `CState`; a
syntactic read is the operation itself (task #198).

See DESIGN.md, "The cached checker".

**One body, two modes.**  Every body below is a template
over `mode : CheckMode`, and the knot (the mutual block of the bodies
and the entry points `whnfCoreI`, `whnfI`, `inferI`, `defeqI`, `defeqEI`)
runs them at a mode.  The verified core is this knot at `.verified`;
the trusted core is this same knot at `.trusted` — there is no second
implementation: what
the trusted mode omits is exactly what `mode.verifiedChecks` gates
here: group A (the η body-type comparison, the λ/λ body-type
comparison, the projection certificate) and the
certificate families (every `certAtI` site), and
nothing else (DESIGN.md, "CORET
RETIRED").  Every read is a `match` on the two-constructor enum
(`ConLeche/Kernel/Env.lean`), so at either literal mode it reduces by
`rfl`, with no branch left.
-/

namespace ConLeche.Cached

open ConLeche

variable {m : Type → Type}

/-! ## The helper twins outside the knot -/

/-- Twin of `unfoldDefinition` (monadic: the unfolded value is read
through the `(name, levels)` cache).  Like the spec, a theorem never
unfolds. -/
def unfoldDefinitionI (fe : FEnv) (e : Expr) : CheckCM (Option Expr) := do
  match Expr.getAppFn e with
  | .const n us => do
    let nm ← pure n
    match fe.find? nm with
    | some (.defnInfo cv _ _) =>
      if us.length = cv.levelParams.length then do
        let v ← constValAtM fe n nm us
        let args ← pure (Expr.getAppArgsC e)
        let r ← mkAppNM v args
        pure (some r)
      else pure none
    | _ => pure none
  | _ => pure none

/-- Twin of `litToCtorIfNat`. -/
def litToCtorIfNatI (fe : FEnv) (e : Expr) : CheckCM Expr := do
  match e with
  | .lit (.natVal n) =>
    if fe.natLit then pure (natLitToConstructor n)
    else pure e
  | _ => pure e

/-! ### The certificate-family switch (the twin's retirement, 2026-09-06)

The certificate families — the task-#76 skip list: work the
reference kernel does not run and only the soundness proof consumes —
are gated by `CheckMode.verifiedChecks` (`ConLeche/Kernel/Env.lean`).
Every such certificate below is spelled through the wrapper here, so
the list of `certAtI` sites **is** the
list of what the trusted core omits beyond group A.  At `.verified`
the mode function is `true`, so `certAtI .verified c` is `c` by `rfl`
(`certAtI_verified`); the simulation tower
(`ConLeche/Verify/Cached/*`), stated at `.verified`, sees through the
wrapper by `certAtI_verified` — the
spec bodies (`ConLeche/Kernel/Core.lean`) gate the same sites directly
(`if mode.verifiedChecks then … else pure true`, `majorToCtor`'s
K/`And` proof-irrelevance checks and `iotaRec`'s case-3 decision), not
through this named wrapper, since `Kernel/*` cannot import `Cached/*`
(the layering fence). -/

/-- Run the certificate `c` when the mode runs the certificate
families; otherwise it is `true` without running. -/
@[inline] def certAtI (mode : CheckMode) (c : CheckCM Bool) : CheckCM Bool :=
  if mode.verifiedChecks then c else pure true

/-- … and at the two modes the wrapper is the certificate or the
constant `true`, by `rfl`. -/
@[simp] theorem certAtI_verified (c : CheckCM Bool) :
    certAtI .verified c = c := rfl

/-- The `.proj T i b` spine (the tower spelling, task #175
W4c). -/
def projNodesI (T : Name) (b : Expr) : List Nat → CheckCM (List Expr)
  | [] => pure []
  | i :: rest => do
    let r ← pure (Expr.proj T i b)
    let rs ← projNodesI T b rest
    pure (r :: rs)

/-- Twin of `unitLikeShape` (pure: the index's reads and the cached
operation-free instantiations). -/
def unitLikeShapeF (fe : FEnv) (w : Expr) : Option (Expr × Nat) :=
  match Expr.getAppFn w with
  | .const S us =>
    match fe.find? S with
    | some (.indInfo cvS caps) =>
      if caps.eta = true ∧ us.length = cvS.levelParams.length then
        match fe.findTable? S with
        | some tbl =>
          if (Expr.getAppArgsC w).length = tbl.numParams then
            match fe.find? tbl.ctor with
            | some (.ctorInfo cvC _ _ _) =>
              (Expr.peelPis tbl.numParams (Expr.instLevelParams cvC.levelParams us cvC.type)).map
                fun body =>
                  (Expr.instantiateRev body (Expr.getAppArgsC w).toArray 0, tbl.numFields)
            | _ => none
          else none
        | none => none
      else none
    | _ => none
  | _ => none

/-- The nested-rule pin instantiations (structural recursion;
the spec side is `(recFireComparands …).2`'s `List.map`). -/
def pinArgsI (lps : List Name) (us : List Level) (args : List Expr)
    (t : Nat) : List Expr → CheckCM (List Expr)
  | [] => pure []
  | p :: ps => do
    let praw ← pure p
    let pi ← instLevelParamsM lps us praw
    let r ← instSpineM args t pi
    let rs ← pinArgsI lps us args t ps
    pure (r :: rs)

/-- The length of an application spine, without building its argument
list. -/
def iotaNumArgs : Expr → Nat → Nat
  | .app f _, n => iotaNumArgs f (n + 1)
  | _, n => n

/-- Twin of `ctorTarget` (the spine's length counted, not listed). -/
def ctorTargetC (fe : FEnv) (e : Expr) : Option Name :=
  if Expr.hasFvar e then none else
  match Expr.getAppFn e with
  | .const c _ =>
    match fe.find? c with
    | some (.ctorInfo _ cnP cnF T) =>
      if T != natName && iotaNumArgs e 0 == cnP + cnF then
        match fe.find? T with
        | some (.indInfo _ caps) => if caps.neverZero && !caps.eta then some c else none
        | _ => none
      else none
    | _ => none
  | _ => none

/-- Twin of `ctorTargetFor`. -/
def ctorTargetForC (fe : FEnv) (eager : Bool) (o e : Expr) : Option Name :=
  if eager || !Expr.hasFvar o then ctorTargetC fe e else none

/-- Twin of `ctorHeadAgainst`. -/
def ctorHeadAgainstC (fe : FEnv) (c : Name) (w : Expr) : Option Bool :=
  match Expr.getAppFn w with
  | .const d _ =>
    if d == c then some true else
    match fe.find? d with
    | some (.ctorInfo ..) => some false
    | _ => none
  | _ => none

/-- Fill `acc` from position `i` down with the arguments of the spine `e`,
innermost first (`getAppArgsArr`). -/
def getAppArgsArrGo : Expr → Nat → Array Expr → Array Expr
  | .app f a, i + 1, acc => getAppArgsArrGo f i (acc.set! i a)
  | _, _, acc => acc

/-- **The arguments of an application spine, as an array** (outermost
last), written into an array of the spine's length from the back: no
list is built. -/
@[inline] def getAppArgsArr (e : Expr) : Array Expr :=
  getAppArgsArrGo e (iotaNumArgs e 0) (Array.replicate (iotaNumArgs e 0) e)

/-- The spine argument at position `i` (a placeholder past the end). -/
def spineArg (args : Array Expr) (i : Nat) : Expr := args.getD i (Expr.mkBvar 0)

/-- **`f` applied to the arguments `args[i:j]`**, the range read in
place. -/
def mkAppRange (f : Expr) (args : Array Expr) (i j : Nat) : Expr :=
  if h : i < j ∧ i < args.size then mkAppRange (.app f args[i]) args (i + 1) j else f
termination_by j - i

/-- `acc` with the arguments `args[i:j]` pushed, the range read in place. -/
def pushRange (acc : Array Expr) (args : Array Expr) (i j : Nat) : Array Expr :=
  if h : i < j ∧ i < args.size then pushRange (acc.push args[i]) args (i + 1) j else acc
termination_by j - i

/-- **The values an ι reduct substitutes for the rule's binders**: the
recursor's leading arguments `args[0:p]`, then the constructor's fields
`margs[q:]`, in one array of exactly that capacity (`instantiateRev`'s
order: the last field is substituted for `bvar 0`). -/
@[inline] def iotaVals (args : Array Expr) (p : Nat) (margs : Array Expr) (q : Nat) :
    Array Expr :=
  pushRange (pushRange (Array.emptyWithCapacity (p + (margs.size - q))) args 0 p)
    margs q margs.size

/-- A spine head that is its own head normal form and not a lambda: the
heads `whnfCoreEasy` answers with themselves, but a lambda. -/
def isStuckHeadC : Expr → Bool
  | .sort _ | .fvar .. | .forallE .. | .const .. | .lit _ | .bvar _ => true
  | _ => false

/-- **A major premise as the ι step reads it**: a spine headed by a
stored constructor, with the constructor's name, levels and record
(found once, where the major is classified, and handed down to the rule's
firing), or any other term. -/
inductive MajorView where
  | ctor (e : Expr) (cj : Name) (usj : List Level) (cvj : ConstantVal) (nP nF : Nat)
      (induct : Name)
  | stuck (e : Expr)

/-- The classified term. -/
def MajorView.expr : MajorView → Expr
  | .ctor e .. => e
  | .stuck e => e

/-- Is the term headed by a stored constructor? -/
def MajorView.isCtor : MajorView → Bool
  | .ctor .. => true
  | .stuck _ => false

/-- `isCtorApp` through the index, keeping what the lookup found. -/
def ctorViewC (fe : FEnv) (e : Expr) : MajorView :=
  match Expr.getAppFn e with
  | .const cj usj =>
    match fe.find? cj with
    | some (.ctorInfo cvj nP nF induct) => .ctor e cj usj cvj nP nF induct
    | _ => .stuck e
  | _ => .stuck e

/-- Twin of `projCert`, through the index. -/
def projCertF (fe : FEnv) (c : Name) (args : List Expr) : Bool :=
  match fe.find? c with
  | some (.ctorInfo cvC _ _ _) => teleArityOk cvC.type args
  | _ => false

/-- Twin of `projCertAt`. -/
def projCertAtF (fe : FEnv) (verified : Bool) (c : Name) (args : List Expr) :
    Bool :=
  if verified then projCertF fe c args else true

/-- Twin of `reduceProjCore`. -/
def reduceProjCoreF (fe : FEnv) (verified : Bool) (sn : Name) (i : Nat) (c : Expr) :
    Option Expr :=
  match litProjF? fe sn i c with
  | some e => some e
  | none =>
    match fe.findProj? sn i with
    | some entry =>
      match Expr.getAppFn c with
      | .const k us =>
        let args := Expr.getAppArgsC c
        if k == entry.ctor ∧ i < entry.numFields ∧
            args.length = entry.numParams + entry.numFields ∧
            us.length = entry.levelParams.length then
          -- task #100 de-gating / task #175 W6 / `projCertAt`: see the
          -- spec `reduceProjCore`
          if projCertAtF fe verified k args then
            some (args.getD (entry.numParams + i) (Expr.mkBvar 0))
          else none
        else none
      | _ => none
    | none => none

/-- Rebuild loop of `inferLamsI`: fold the stack (innermost binder
first, `j` its binder level relative to the ambient depth `d`).  The
intermediate `∀`-node inferences of the chained body are
value-determined by the peel phase's domain sorts and the leaf phase's
body-type sort and cannot fail. -/
def inferLamsOutI (d : Nat) :
    List Expr → Nat → Expr → CheckCM Expr
  | [], _j, cur => pure cur
  | tyo :: rest, j, cur => do
    let tyAbs ← abstractRangeM tyo d j
    let node ← pure (Expr.forallE tyAbs cur)
    inferLamsOutI d rest (j - 1) node

/-- Rebuild loop of `inferPisI`: fold the accumulated domain sorts by
`imax`, innermost binder first — exactly the chained `∀`-rule's result
value.  The fold reads no per-node datum: a `Level`-keyed lookup here
would miss at every step (a node's key `.imax u v` is new each time),
and a walk down the growing right spine is `O(k²)` in the telescope
depth `k` (task #272, GitHub issue #9: it was 90 % of the check phase
on a ∀ chain of 40 000 binders). -/
def inferPisOutI : List Level → Level → CheckCM Level
  | [], v => pure v
  | u :: rest, v => do
    let v' ← pure (.imax u v)
    inferPisOutI rest v'

/-- **`whnfCore`'s easy cases** (official `whnf_core`, "handle easy
cases"): the kinds that are their own head normal form
(`whnfCoreStepI`'s `.done e` arm).  The loop returns them before the
memo, at every step: no lookup, no insert.  A free variable is never a
let-variable here (lets are ζ-reduced by instantiation), so it is easy,
as official's non-let `FVar`. -/
@[inline] def whnfCoreEasy : Expr → Bool
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => true
  | _ => false

/-- **A `whnfCore` memo key**: a term of an arm official `whnf_core`
stores (`src/kernel/type_checker.cpp`, `whnf_core`: the `Proj`, `Let`
and `App` cases, the insert after the `switch`) — a projection, a
let-expression, or an application whose head is not its own head normal
form.  An application with a stuck head (`isStuckHeadC`) is official's
`f == f0` arm, the ι step or the stuck answer, which `return`s before
the insert: it is never stored, so the loop does not look it up.  `h`
is the term's spine head (`Expr.getAppFn`), computed once per step. -/
@[inline] def whnfCoreKeyC (h : Expr) : Expr → Bool
  | .app _ _ => !isStuckHeadC h
  | .proj .. | .letE .. => true
  | _ => false

/-- A key whose step ended the chain with `v` is stored, but for an
application answered by itself: its head normalized to itself (a stuck
projection), official's `f == f0` arm again.  A stuck
projection is stored (official's `Proj` case stores `r = e`).  `key` is
`whnfCoreKeyC` of `e`. -/
@[inline] def whnfCoreStoresDone (key : Bool) (e v : Expr) : Bool :=
  match e with
  | .app .. => key && !(v == e)
  | _ => key

/-- **A step the two modes take alike**: a let-expression, or an
application whose head is a lambda or stuck; neither normalizes a
projection or a head that could contain one.  A chain of such steps
answers the same in the cheap mode as in the full one
(`whnfCoreStepW_cheap`), so the full mode's loop also stores its keys
in the cheap mode's memo.  `h` is the term's spine head. -/
@[inline] def whnfCoreCheapSafeC (h : Expr) : Expr → Bool
  | .app _ _ =>
    match h with
    | .lam .. => true
    | h => isStuckHeadC h
  | .letE .. => true
  | _ => false

/-- The cached state after a finished chain: its keys `pend` map to the
answer `v` in the full mode's memo, and those of them whose chain the
cheap mode takes alike (`pendC`) in the cheap mode's memo.  Each map is
taken out of the state before the inserts (`memoEI`'s linearity). -/
@[inline] def storeChain (st : CState) (pend pendC : List Expr) (v : Expr) : CState :=
  let mp := st.whnfCoreC
  let st := { st with whnfCoreC := ∅ }
  let st := { st with whnfCoreC := pend.foldl (fun m k => m.insert k v) mp }
  let mc := st.whnfCoreCheapC
  let st := { st with whnfCoreCheapC := ∅ }
  { st with whnfCoreCheapC := pendC.foldl (fun m k => m.insert k v) mc }

/-- The pending keys past a step on `e`: `e` joins them where it is
stored (`b`). -/
@[inline] def pushKey (b : Bool) (e : Expr) (pend : List Expr) : List Expr :=
  if b then e :: pend else pend

/-- The cheap mode's pending keys past a step on `e`: kept, and joined by
`e` where it is stored (`b`), past a step the two modes take alike
(`safe`, `whnfCoreCheapSafeC`); dropped past any other. -/
@[inline] def pushCheapKey (safe b : Bool) (e : Expr) (pendC : List Expr) : List Expr :=
  if safe then pushKey b e pendC else []

/-- Store a finished chain (`storeChain`): the cheap mode stores nothing
(official stores only when not cheap), and a chain without keys has
nothing to store. -/
@[inline] def storeChainI (cheap : Bool) (pend pendC : List Expr) (v : Expr) : CheckCM Unit :=
  if cheap || pend.isEmpty then pure () else modify fun st => storeChain st pend pendC v

/-- The `whnfCore` memo of a mode: the full mode reads `whnfCoreC`, the
cheap mode `whnfCoreCheapC` (see `whnfCoreLoopI`). -/
@[inline] def whnfCoreLookupI (cheap : Bool) (e : Expr) : CheckCM (Option Expr) := do
  let st ← get
  if cheap then pure st.whnfCoreCheapC[e]? else pure st.whnfCoreC[e]?

/-- **`whnf`'s easy cases** (official `whnf`, "Do not cache easy
cases"): sorts, free variables, Π-types and literals, which neither
head-normalize, reduce as literals nor unfold.  A constant or a
lambda-expression still goes through the memo, as in official `whnf`. -/
@[inline] def whnfEasy : Expr → Bool
  | .sort _ | .fvar .. | .forallE .. | .lit _ => true
  | _ => false

/-- Memoize a unary entry point under its node (`O(1)` key).

`@[inline]`: after
inlining the getter/setter lambdas beta-reduce away and the memo probe
compiles into the record field's own closure.  A compiler attribute
only — the term the proofs unfold is unchanged. -/
@[inline] def memoEI (tag : String) (get' : CState → Std.HashMap Expr Expr)
    (set' : CState → Std.HashMap Expr Expr → CState)
    (f : Nat → Expr → CheckCM Expr) : Nat → Expr → CheckCM Expr :=
  fun d e => do
    match (get' (← get))[e]? with
    | some r => pure r
    | none =>
      let r ← f d e
      modify fun st =>
          let mp := get' st
        let st := set' st ∅
        set' st (mp.insert e r)
      pure r

/-- Memoize the definitional-equality entry point under the
index pair (`@[inline]` as `memoEI`). -/
@[inline] def memoBI (f : Nat → Expr → Expr → CheckCM Bool) :
    Nat → Expr → Expr → CheckCM Bool :=
  fun d a b => do
    match (← get).defeqC[(a, b)]? with
    | some r => pure r
    | none =>
      let r ← f d a b
      modify fun st =>
        let mp := st.defeqC
        let st := { st with defeqC := ∅ }
        { st with defeqC := mp.insert (a, b) r }
      pure r

/-! ## The knot

The cached core is one block of mutually recursive functions: the five
entry points (`whnfCoreI`, `whnfI`, `inferI`, `defeqI`, `defeqEI`, at
the end of the block), each memoized in `CState`, and the bodies and
helpers they run.  Every function of the block takes the knot's
address: the mode and the environment index (the section's variables),
the tower flag `eager` and the knot level `lv`.  An entry point at
`lv + 1` runs its body at `lv`; a helper calls the entry points at its
own level; at level `0` every entry point is out of fuel.  The checker
enters at `checkFuel`.  Nothing is built per call: no record, no
closure (task #558; until then the level below was a record of six
closures, built at every memo miss).

Termination is lexicographic: the knot level, then the helper's place
in the block (an entry point is `0`; a helper calls only helpers above
it and the entry points), then the helper's own loop measure.  The
compiled code is the plain recursion.

**The knot takes the mode** (task #185).  `.verified` is the verified
core the capstones are stated about, and `.trusted` is the trusted core
`--trusted` runs — the same functions at the other mode.  The
mode-parametric simulation tower (`ConLeche/Verify/Cached/*`) is
general in the mode where it holds at both, and stated at `.verified`
where it needs the certificate families. -/

/-- Lift the loose bound variables at or above `c` by `amt` (memoised;
the identity at `amt = 0`). -/
partial def liftGoO (amt : Nat) (e : Expr) (c : Nat) :
    StateM (Std.HashMap (Expr × Nat) Expr) Expr := do
  if amt == 0 || e.bvarB ≤ c then return e
  if let some r := (← get)[(e, c)]? then return r
  let r ← match e with
    | .bvar i => pure (if i ≥ c then Expr.bvar (i + amt) else e)
    | .app f a => do pure (.app (← liftGoO amt f c) (← liftGoO amt a c))
    | .lam t b => do pure (.lam (← liftGoO amt t c) (← liftGoO amt b (c + 1)))
    | .forallE t b => do pure (.forallE (← liftGoO amt t c) (← liftGoO amt b (c + 1)))
    | .letE t v b => do pure (.letE (← liftGoO amt t c) (← liftGoO amt v c) (← liftGoO amt b (c + 1)))
    | .proj sn i b => do pure (.proj sn i (← liftGoO amt b c))
    | _ => pure e
  modify (·.insert (e, c) r)
  return r

/-- `instantiateLiftC` (bound variable `d + j` becomes `vs[j]` lifted by
`d`), each value lifted once per depth, closed values and depth `0`
untouched; the walk memoised on `(node, depth)`. -/
partial def instLiftGoO (vs : Array Expr) (e : Expr) (d : Nat) :
    StateM (Std.HashMap (Expr × Nat) Expr × Std.HashMap (Nat × Nat) Expr) Expr := do
  if e.bvarB ≤ d then return e
  if let some r := (← get).1[(e, d)]? then return r
  let r ← match e with
    | .bvar i =>
      if i < d then pure e
      else if h : i - d < vs.size then
        let v := vs[i - d]
        if d == 0 || v.bvarB == 0 then pure v
        else match (← get).2[(i - d, d)]? with
          | some w => pure w
          | none =>
            let w := (liftGoO d v 0).run' {}
            modify fun (m, l) => (m, l.insert (i - d, d) w)
            pure w
      else pure (Expr.bvar (i - vs.size))
    | .app f a => do pure (.app (← instLiftGoO vs f d) (← instLiftGoO vs a d))
    | .lam t b => do pure (.lam (← instLiftGoO vs t d) (← instLiftGoO vs b (d + 1)))
    | .forallE t b => do pure (.forallE (← instLiftGoO vs t d) (← instLiftGoO vs b (d + 1)))
    | .letE t v b => do pure (.letE (← instLiftGoO vs t d) (← instLiftGoO vs v d) (← instLiftGoO vs b (d + 1)))
    | .proj sn i b => do pure (.proj sn i (← instLiftGoO vs b d))
    | _ => pure e
  modify fun (m, l) => (m.insert (e, d) r, l)
  return r

/-- The spike's lifting substitution (`instantiateLiftC`'s semantics). -/
def instLiftO (e : Expr) (vs : List Expr) : Expr :=
  if e.bvarB == 0 then e else Expr.instantiateLiftC e vs

/-- No argument in `args[s:i]` has a loose bound variable. -/
def rangeClosedC (args : Array Expr) (s : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => if i < s then true else
      ((args[i]?.map (·.bvarB == 0)).getD true) && rangeClosedC args s i

/-- `instantiateRevRange`, lifting open values. -/
def instRevRangeO (t : Expr) (args : Array Expr) (s i : Nat) : Expr :=
  if rangeClosedC args s (min i args.size) then Expr.instantiateRevRange t args s i
  else instLiftO t ((args.extract s i).toList.reverse)

/-- `instantiateRev`, lifting open values. -/
@[inline] def instRevO (t : Expr) (vs : Array Expr) : Expr := instRevRangeO t vs 0 vs.size

/-- `instantiate1`, lifting an open value. -/
@[inline] def inst1O (b v : Expr) : Expr :=
  if v.bvarB == 0 then Expr.instantiate1C b v else instLiftO b [v]

/-! ## Task #666 spike: head-normalised bodies and specialised recursors

Outside the knot: the syntactic parts.  A definition's body is opened
at free variables under its leading λs; a stuck recursor application in
a head-normalised body is replaced by a *specialised recursor*, a
synthetic constant (`specName`) whose record lives in the declaration's
state (`CState.specs`). -/

/-- Open the leading λs of `e` (at most `fuel`) at the free variables
`depth + i`: the variables, their types and the body. -/
def openLamsC (depth skip : Nat) : Nat → Expr → Array Expr → Array Expr →
    Array Expr × Array Expr × Expr
  | fuel + 1, .lam ty b, fvs, doms =>
    let tyo := Expr.instantiateRev ty fvs
    openLamsC depth skip fuel b (fvs.push (.fvar (depth + (fvs.size - skip)) tyo)) (doms.push tyo)
  | _, e, fvs, doms => (fvs, doms, Expr.instantiateRev e fvs)

/-- The free-variable base of the abstract normalisations: a variable
at or above it was opened by one, so the memo entries they make are
apart from the ordinary ones, and `depth ≥ prepBase` says the
reduction is abstract. -/
def prepBase : Nat := 16384

/-- Where an abstract normalisation opens its binders. -/
@[inline] def prepDepth (depth : Nat) : Nat := if depth < prepBase then prepBase else depth

/-- A constant the core computes on literals: never δ-unfolded in an
abstract normalisation, where its arguments are variables that will be
literals at the use. -/
def accelHeadC (e : Expr) : Bool :=
  match Expr.getAppFn e with
  | .const c _ => (NatBinOp.ofName? c).isSome || nameIsC c byteArraySizeName ||
      nameIsC c byteArrayGetAsNatName
  | _ => false

/-- A body cheap `whnfCore` leaves as it is: its head is a variable, a
sort, a literal, a binder, or a constant that is not a recursor. -/
def headInertC (fe : FEnv) (b : Expr) : Bool :=
  match Expr.getAppFn b with
  | .bvar _ | .fvar .. | .sort _ | .lit _ | .forallE .. => true
  | .lam .. => match b with | .app .. => false | _ => true
  | .const c _ =>
    match fe.find? c with
    | some (.recInfo ..) => false
    | _ => true
  | _ => false

/-- The number of leading λs. -/
def lamCountC : Expr → Nat
  | .lam _ b => lamCountC b + 1
  | _ => 0

/-- Open a `closeTelescope`-style list of domains at `depth`. -/
def openDomsC (depth : Nat) : List Expr → Array Expr → Array Expr → Array Expr × Array Expr
  | [], fvs, doms => (fvs, doms)
  | d :: ds, fvs, doms =>
    let tyo := Expr.instantiateRev d fvs
    openDomsC depth ds (fvs.push (.fvar (depth + fvs.size) tyo)) (doms.push tyo)

/-- The ∀-body under `n` syntactic binders. -/
def piBodyC : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .forallE _ b => piBodyC n b
  | _ + 1, _ => none

/-- A recursor whose every rule fires without a certificate (so a
specialised firing needs none either). -/
def specOkF (fe : FEnv) (cv : ConstantVal) (us : List Level) (mI : Nat) (isK : Bool)
    (rules : List RecRule) : Bool :=
  us.length == cv.levelParams.length && (Expr.peelPis (mI + 1) cv.type).isSome &&
  rules.all fun rl =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj _ _ induct) =>
      iotaNoCert fe.find? isK induct (recFireLevelCount rl cvj.levelParams)
    | _ => false

/-- The free variables at or above `depth` occurring in `e` (memoised walk). -/
partial def fvarsAboveGo (depth : Nat) (e : Expr) :
    StateM (Std.HashMap Expr Unit × Std.HashMap Nat Unit) Unit := do
  if e.fvarB ≤ depth then return
  if (← get).1.contains e then return
  modify fun (v, r) => (v.insert e (), r)
  match e with
  | .fvar i ty => do
    modify fun (v, r) => (v, r.insert i ())
    fvarsAboveGo depth ty
  | .app f a => do fvarsAboveGo depth f; fvarsAboveGo depth a
  | .lam t b | .forallE t b => do fvarsAboveGo depth t; fvarsAboveGo depth b
  | .letE t v b => do fvarsAboveGo depth t; fvarsAboveGo depth v; fvarsAboveGo depth b
  | .proj _ _ b => fvarsAboveGo depth b
  | _ => pure ()

/-- Replace the free variables of the map (memoised walk). -/
partial def renameFvarsGo (depth : Nat) (m : Std.HashMap Nat Expr) (e : Expr) :
    StateM (Std.HashMap Expr Expr) Expr := do
  if e.fvarB ≤ depth then return e
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .fvar i ty => do
      match m[i]? with
      | some x => pure x
      | none => pure (.fvar i (← renameFvarsGo depth m ty))
    | .app f a => do pure (.app (← renameFvarsGo depth m f) (← renameFvarsGo depth m a))
    | .lam t b => do pure (.lam (← renameFvarsGo depth m t) (← renameFvarsGo depth m b))
    | .forallE t b => do pure (.forallE (← renameFvarsGo depth m t) (← renameFvarsGo depth m b))
    | .letE t v b => do
      pure (.letE (← renameFvarsGo depth m t) (← renameFvarsGo depth m v) (← renameFvarsGo depth m b))
    | .proj sn i b => do pure (.proj sn i (← renameFvarsGo depth m b))
    | _ => pure e
  modify (·.insert e r)
  return r

/-- The positions among `k` binders at `depth` that `pre` mentions,
closed downwards under the binders' types `doms`. -/
def selectBindersC (depth k : Nat) (pre doms : Array Expr) : Array Nat := Id.run do
  let ((), (_, occ0)) := (pre.forM (fvarsAboveGo depth)).run ({}, {})
  let mut occ := occ0
  let mut j := k
  for _ in [0:k] do
    j := j - 1
    if occ.contains (depth + j) then
      let ((), (_, o2)) := (fvarsAboveGo depth (doms[j]?.getD (.sort .zero))).run ({}, occ)
      occ := o2
  return (Array.range k).filter (fun j => occ.contains (depth + j))

/-- The specialised recursor of `c.{us} pre` over the binders
`fvs` (types `doms`) opened at `depth`, made on first use: its
parameters are the binders the prefix mentions, closed under the
binders' types, renamed to the fresh range above `fvs`.  Answers its
number and the positions of its parameters among `fvs`. -/
def getSpecM (fe : FEnv) (c : Name) (us : List Level) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule) (pre : Array Expr) (depth : Nat) (fvs doms : Array Expr) :
    CheckCM (Option (Nat × Array Nat)) := do
  let k := fvs.size
  let sel := selectBindersC depth k pre doms
  let s := sel.size
  let D := depth + k
  -- rename the selected binders to `D ..< D + s`
  let (m, doms') := Id.run do
    let mut m : Std.HashMap Nat Expr := {}
    let mut doms' : Array Expr := #[]
    for p in [0:s] do
      let jj := sel[p]!
      let (ty', _) := (renameFvarsGo depth m (doms[jj]?.getD (.sort .zero))).run {}
      doms' := doms'.push ty'
      m := m.insert (depth + jj) (.fvar (D + p) ty')
    return (m, doms')
  let (pre', _) := (pre.mapM (renameFvarsGo depth m)).run {}
  let key := Expr.abstractRangeC (Expr.mkAppN (.const c us) pre'.toList) D s
  match (← get).specKey[(s, key)]? with
  | some i =>
    if (← prepModeM) &&& 16 != 0 then dbgTrace s!"s {i}" fun _ => pure ()
    pure (some (i, sel))
  | none =>
    if (← prepModeM) &&& 16 != 0 then dbgTrace s!"S {(← get).specs.size}" fun _ => pure ()
    let recTy ← constTyAtM fe c c us
    match piBodyC rP recTy with
    | none => pure none
    | some rest =>
      let rest := Expr.instantiateRev rest pre'
      let ds := doms'.toList
      let ty := Expr.closeTelescopeC ds D rest
      let sr : SpecRec :=
        { recN := c, us, k := s, doms := ds.mapIdx fun j d => Expr.abstractRangeC d D j,
          prefixAbs := pre'.map (Expr.abstractRangeC · D s), ty, mI, rP, isK, rules }
      let i ← modifyGet fun st =>
        let i := st.specs.size
        (i, { st with specs := st.specs.push sr, specKey := st.specKey.insert (s, key) i })
      pure (some (i, sel))

/-- Replace each stuck recursor application at the head of `s` (through
projections and majors) by its specialised recursor. -/
def specializeM (fe : FEnv) (depth : Nat) (fvs doms : Array Expr) : Nat → Expr → CheckCM Expr
  | 0, s => pure s
  | n + 1, s =>
    match s with
    | .proj sn i b => do
      let b' ← specializeM fe depth fvs doms n b
      pure (.proj sn i b')
    | _ =>
      match Expr.getAppFn s with
      | .const c us =>
        match fe.find? c with
        | some (.recInfo cv mI rP isK rules) => do
          let args := getAppArgsArr s
          if args.size ≥ mI + 1 && specOkF fe cv us mI isK rules then
            match ← getSpecM fe c us mI rP isK rules (args.extract 0 rP) depth fvs doms with
            | some (i, sel) =>
              let major' ← specializeM fe depth fvs doms n args[mI]!
              let xs := sel.map (fvs[·]!)
              let rest := (args.extract rP args.size).set! (mI - rP) major'
              pure (Expr.mkAppN (Expr.mkAppN (.const (specName i) []) xs.toList) rest.toList)
            | none => pure s
          else pure s
        | _ => pure s
      | _ => pure s

/-- A specialised recursor's application turned back into the
recursor's. -/
partial def unspecM (fe : FEnv) (e : Expr) : CheckCM (Option Expr) := do
  match Expr.getAppFn e with
  | .const n _ =>
    match fe.find? n, specId? n with
    | none, some i =>
      match (← get).specs[i]? with
      | some { projOf := some (base, sn, j), k, mI, rP, .. } =>
        let args := getAppArgsArr e
        let m := k + (mI - rP) + 1
        if m ≤ args.size then
          -- the base turned back too: a projection of a specialised
          -- recursor would fold again at demand
          let inner := mkAppRange (.const (specName base) []) args 0 m
          let inner' := ((← unspecM fe inner).getD inner)
          pure (some (mkAppRange (.proj sn j inner') args m args.size))
        else pure none
      | some sr =>
        let args := getAppArgsArr e
        if sr.k ≤ args.size then
          let pre := sr.prefixAbs.map (instRevRangeO · args 0 sr.k)
          pure (some (mkAppRange (Expr.mkAppN (.const sr.recN sr.us) pre.toList) args sr.k args.size))
        else pure none
      | none => pure none
    | _, _ => pure none
  | _ => pure none

/-- Fold the induction hypotheses `c.{us} pre rest` of an opened rule
body into `R xs rest` (memoised walk). -/
partial def foldSpecGo (c : Name) (us : List Level) (pre : Array Expr) (R : Expr)
    (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if pre.any (· == e) then return e
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app f a => do
      let h := Expr.getAppFn e
      let args := getAppArgsArr e
      let folded? :=
        match h with
        | .const c' us' =>
          if c' == c && us' == us && args.size ≥ pre.size &&
              (List.range pre.size).all (fun j => args[j]! == pre[j]!) then true else false
        | _ => false
      if folded? then do
        let mut rest := #[]
        for j in [pre.size:args.size] do
          rest := rest.push (← foldSpecGo c us pre R args[j]!)
        pure (Expr.mkAppN R rest.toList)
      else do
        let f' ← foldSpecGo c us pre R f
        let a' ← foldSpecGo c us pre R a
        pure (.app f' a')
    | .lam t b => do pure (.lam (← foldSpecGo c us pre R t) (← foldSpecGo c us pre R b))
    | .forallE t b => do pure (.forallE (← foldSpecGo c us pre R t) (← foldSpecGo c us pre R b))
    | .letE t v b => do
      pure (.letE (← foldSpecGo c us pre R t) (← foldSpecGo c us pre R v) (← foldSpecGo c us pre R b))
    | .proj sn i b => do pure (.proj sn i (← foldSpecGo c us pre R b))
    | _ => pure e
  modify (·.insert e r)
  return r

/-- `e` without its last `n` arguments. -/
def appFnNC : Nat → Expr → Expr
  | n + 1, .app f _ => appFnNC n f
  | _, e => e

/-- Whether `e` mentions the constant `c` (a rule's right-hand side:
small, walked plainly). -/
def mentionsConstC (c : Name) : Expr → Bool
  | .const c' _ => c' == c
  | .app f a => mentionsConstC c f || mentionsConstC c a
  | .lam t b | .forallE t b => mentionsConstC c t || mentionsConstC c b
  | .letE t v b => mentionsConstC c t || mentionsConstC c v || mentionsConstC c b
  | .proj _ _ b => mentionsConstC c b
  | _ => false

/-- Task #666 spike: the definitions applied in `e` (memoised walk). -/
partial def calleesGo (fe : FEnv) (e : Expr) :
    StateM (Std.HashMap Expr Unit × Std.HashMap Name Unit) Unit := do
  match e with
  | .bvar _ | .fvar .. | .sort _ | .lit _ => return
  | .const c _ =>
    match fe.find? c with
    | some (.defnInfo ..) => modify fun (v, r) => (v, r.insert c ())
    | _ => pure ()
    return
  | _ => pure ()
  if (← get).1.contains e then return
  modify fun (v, r) => (v.insert e (), r)
  match e with
  | .app f a => do calleesGo fe f; calleesGo fe a
  | .lam t b | .forallE t b => do calleesGo fe t; calleesGo fe b
  | .letE t v b => do calleesGo fe t; calleesGo fe v; calleesGo fe b
  | .proj _ _ b => calleesGo fe b
  | _ => pure ()

/-- Task #666 spike, bit 536870912: mark the definitions applied in a hot
body as hot. -/
def markHotM (fe : FEnv) (e : Expr) : CheckCM Unit := do
  if (← prepModeM) &&& 536870912 == 0 then return
  let ((), (_, cs)) := (calleesGo fe e).run ({}, {})
  if (← prepModeM) &&& 268435456 != 0 then
    let old := (← get).hotC
    for (c, _) in cs do
      if !old.contains c then dbgTrace s!"HOT {c}" fun _ => pure ()
  -- bit 128: a hot definition without λs (an instance, a constant) is
  -- evaluated once and then cached, so its preparation is moot: the
  -- definitions in its value become hot instead, transitively
  let mut cs := cs
  if (← prepModeM) &&& 128 != 0 then
    let old := (← get).hotC
    let mut work : Array Name := cs.fold (fun a c _ => if old.contains c then a else a.push c) #[]
    while work.size > 0 do
      let c := work.back!
      work := work.pop
      match fe.find? c with
      | some (.defnInfo _ v _) =>
        if lamCountC v == 0 then
          let ((), (_, cs2)) := (calleesGo fe v).run ({}, {})
          for (c2, _) in cs2 do
            if !cs.contains c2 && !old.contains c2 then
              cs := cs.insert c2 ()
              work := work.push c2
      | _ => pure ()
  modify fun s => { s with hotC := cs.fold (fun m c _ => m.insert c ()) s.hotC }

/-- A dotted rendering of a name (traces). -/
def nameStrC : Name → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p s => nameStrC p ++ "." ++ s
  | .num p k => nameStrC p ++ "." ++ toString k

/-- A compact rendering of a term (traces): `#i` bound variables,
`x<i>` free ones, `R<i>` specialised recursors; cut after `fuel` nodes. -/
partial def ppC (fuel : Nat) (e : Expr) : StateM Nat String := do
  let n ← get
  if n ≥ fuel then return "…"
  set (n + 1)
  match e with
  | .bvar i => pure s!"#{i}"
  | .fvar i _ => pure s!"x{i}"
  | .sort _ => pure "Sort"
  | .const c _ => pure (match specId? c with | some i => s!"R{i}" | none => nameStrC c)
  | .app .. =>
    let args := getAppArgsArr e
    let mut out ← ppC fuel (Expr.getAppFn e)
    for a in args do out := out ++ " " ++ (← ppC fuel a)
    pure s!"({out})"
  | .lam _ b => pure s!"(λ {← ppC fuel b})"
  | .forallE t b => pure s!"(∀ {← ppC fuel t}, {← ppC fuel b})"
  | .letE _ v b => pure s!"(let {← ppC fuel v}; {← ppC fuel b})"
  | .lit (.natVal k) => pure (toString k)
  | .lit _ => pure "lit"
  | .proj _ i b => pure s!"{← ppC fuel b}.{i}"

/-- `ppC` with a budget of 400 nodes. -/
def ppS (e : Expr) : String := (ppC 400 e).run' 0

/-- Task #666 spike, bit 16777216: in a peeled rule body (prefix `rP`
outside, `nf` fields inside), replace each hypothesis' prefix
`c₀.{…} #p₁ … #p_rP` by the variable bound outside the prefix. -/
partial def foldRecPrefixGo (c₀ : Name) (rP nf : Nat) (e : Expr) (c : Nat) :
    StateM (Std.HashMap (Expr × Nat) Expr) Expr := do
  if e.bvarB ≤ c then return e
  if let some r := (← get)[(e, c)]? then return r
  let r ← match e with
    | .app f a => do
      let args := getAppArgsArr e
      let isIH :=
        match Expr.getAppFn e with
        | .const c' _ =>
          c' == c₀ && args.size ≥ rP &&
            (List.range rP).all fun i =>
              match args[i]! with
              | .bvar j => j == c + nf + rP - 1 - i
              | _ => false
        | _ => false
      if isIH then do
        let mut rest := #[]
        for j in [rP:args.size] do
          rest := rest.push (← foldRecPrefixGo c₀ rP nf args[j]! c)
        pure (Expr.mkAppN (.bvar (c + nf + rP)) rest.toList)
      else do pure (.app (← foldRecPrefixGo c₀ rP nf f c) (← foldRecPrefixGo c₀ rP nf a c))
    | .lam t b => do pure (.lam (← foldRecPrefixGo c₀ rP nf t c) (← foldRecPrefixGo c₀ rP nf b (c + 1)))
    | .forallE t b => do pure (.forallE (← foldRecPrefixGo c₀ rP nf t c) (← foldRecPrefixGo c₀ rP nf b (c + 1)))
    | .letE t v b => do
      pure (.letE (← foldRecPrefixGo c₀ rP nf t c) (← foldRecPrefixGo c₀ rP nf v c) (← foldRecPrefixGo c₀ rP nf b (c + 1)))
    | .proj sn i b => do pure (.proj sn i (← foldRecPrefixGo c₀ rP nf b c))
    | _ => pure e
  modify (·.insert (e, c) r)
  return r

/-! ### Task #666 spike: reduction of open terms (mode bit 8192)

The prepared bodies are reduced in place, under their λs, with the
binders as loose bound variables.  The core's substitutions assume
closed values; where a value is open they lift it (`instantiateLiftC`). -/

/-- `v`'s body under its `k` leading λs replaced by `w`. -/
def withLamBodyC : Nat → Expr → Expr → Expr
  | k + 1, .lam ty b, w => .lam ty (withLamBodyC k b w)
  | _, _, w => w

/-- λs with the domains `doms` (outermost first) around `w`. -/
def mkLamsC (doms : List Expr) (w : Expr) : Expr := doms.foldr (fun d acc => .lam d acc) w

/-- The loose bound variables of `e` at binder depth `c`, as top-level
indices (memoised walk). -/
partial def looseBVarsGo (e : Expr) (c : Nat) :
    StateM (Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit) Unit := do
  if e.bvarB ≤ c then return
  if (← get).1.contains (e, c) then return
  modify fun (v, r) => (v.insert (e, c) (), r)
  match e with
  | .bvar j => modify fun (v, r) => (v, r.insert (j - c) ())
  | .app f a => do looseBVarsGo f c; looseBVarsGo a c
  | .lam t b | .forallE t b => do looseBVarsGo t c; looseBVarsGo b (c + 1)
  | .letE t v b => do looseBVarsGo t c; looseBVarsGo v c; looseBVarsGo b (c + 1)
  | .proj _ _ b => looseBVarsGo b c
  | _ => pure ()

/-- The top-level loose bound variables of `e`. -/
def looseBVarsC (e : Expr) : Std.HashMap Nat Unit :=
  ((looseBVarsGo e 0).run ({}, {})).2.2

/-- The specialised recursor of `c.{us} pre`, `pre` open over `k`
binders (λ-telescope domains `doms`, outermost first): its parameters
are the binders the prefix mentions, closed under their domains,
renumbered.  Answers its number and the parameters' positions. -/
def getSpecO (fe : FEnv) (c : Name) (us : List Level) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule) (pre : Array Expr) (k : Nat) (doms : Array Expr) :
    CheckCM (Option (Nat × Array Nat)) := do
  let occ0 := pre.foldl (fun acc p => (looseBVarsC p).fold (fun a j _ => if j < k then a.insert (k - 1 - j) () else a) acc) ({} : Std.HashMap Nat Unit)
  let occ := Id.run do
    let mut occ := occ0
    let mut p := k
    for _ in [0:k] do
      p := p - 1
      if occ.contains p then
        for (m, _) in looseBVarsC (doms[p]?.getD (.sort .zero)) do
          if m < p then occ := occ.insert (p - 1 - m) ()
    return occ
  let sel := (Array.range k).filter (occ.contains ·)
  let s := sel.size
  let qOf : Std.HashMap Nat Nat := (sel.zipIdx).foldl (fun m (p, q) => m.insert p q) {}
  let dummy : Expr := .sort .zero
  -- top bvar j is binder k-1-j
  let vsTop : List Expr := (List.range k).map fun j =>
    match qOf[k - 1 - j]? with
    | some q => .bvar (s - 1 - q)
    | none => dummy
  let pre' := pre.map (instLiftO · vsTop)
  let key := Expr.mkAppN (.const c us) pre'.toList
  match (← get).specKey[(s, key)]? with
  | some i => pure (some (i, sel))
  | none =>
    let recTy ← constTyAtM fe c c us
    match piBodyC rP recTy with
    | none => pure none
    | some rest0 =>
      let rest1 := instLiftO rest0 pre.toList.reverse
      let rest2 := instLiftO rest1 vsTop
      let doms' : Array Expr := sel.zipIdx.map fun (p, q) =>
        let vsP : List Expr := (List.range p).map fun m =>
          match qOf[p - 1 - m]? with
          | some q'' => .bvar (q - 1 - q'')
          | none => dummy
        instLiftO (doms[p]?.getD dummy) vsP
      let ty := doms'.foldr (fun d acc => .forallE d acc) rest2
      let sr : SpecRec :=
        { recN := c, us, k := s, doms := doms'.toList, prefixAbs := pre', ty, mI, rP, isK, rules }
      if (← prepModeM) &&& 1048576 != 0 then
        dbgTrace s!"SPEC R{(← get).specs.size} := {nameStrC c} with {s} parameters, prefix {pre'.toList.map ppS}" fun _ => pure ()
      let i ← modifyGet fun st =>
        let i := st.specs.size
        (i, { st with specs := st.specs.push sr, specKey := st.specKey.insert (s, key) i })
      pure (some (i, sel))

/-- Task #666 spike, bit 33554432: the recursor `(base args).i` (made on
first use). -/
def getProjSpecM (base : Nat) (sn : Name) (i : Nat) : CheckCM (Option Nat) := do
  match (← get).projSpecKey[(base, i)]? with
  | some j => pure (some j)
  | none =>
    match (← get).specs[base]? with
    | none => pure none
    | some sr =>
      let sr' := { sr with projOf := some (base, sn, i), tyMade := false }
      let j ← modifyGet fun st =>
        let j := st.specs.size
        (j, { st with specs := st.specs.push sr', projSpecKey := st.projSpecKey.insert (base, i) j })
      if (← prepModeM) &&& 1048576 != 0 then
        dbgTrace s!"SPEC R{j} := (R{base} …).{i}" fun _ => pure ()
      pure (some j)

/-- Task #666 spike, bit 33554432: `(R args).i` with `R` a specialised
recursor applied to exactly its parameters, indices and major becomes
`R_i args`. -/
def fuseProjM (sn : Name) (i : Nat) (b : Expr) : CheckCM (Option Expr) := do
  if (← prepModeM) &&& 33554432 == 0 then return none
  -- nothing to fold in a declaration that has made no specialised recursor
  if (← get).specs.size == 0 then return none
  match Expr.getAppFn b with
  | .const c _ =>
    match specId? c with
    | some base =>
      match (← get).specs[base]? with
      | some sr =>
        let args := getAppArgsArr b
        if args.size == sr.k + (sr.mI - sr.rP) + 1 then
          match ← getProjSpecM base sn i with
          | some j => return some (Expr.mkAppN (.const (specName j) []) args.toList)
          | none => return none
        else return none
      | none => return none
    | none => return none
  | _ => return none

/-- Task #666 spike, bit 33554432: refold `(R args).j` to `R_j args`
everywhere in a prepared body (memoised walk). -/
partial def refoldProjGo (e : Expr) : StateT (Std.HashMap Expr Expr) CheckCM Expr := do
  -- no cutoff on closed subterms: δ inlines calls whose major is a
  -- literal (fuel), `(R 999999).0`; the memo is the declaration's
  -- (`CState.refoldC`), so a shared subterm is walked once
  let diag := false
  match e with
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _ => return e
  | _ => pure ()
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .proj sn i b => do
      let b' ← refoldProjGo b
      match ← (fuseProjM sn i b' : CheckCM _) with
      | some f =>
        if diag && e.bvarB == 0 then
          dbgTrace s!"CLOSEDFUSE {ppS e}" fun _ => pure ()
        pure f
      | none => pure (.proj sn i b')
    | .app f a => do pure (.app (← refoldProjGo f) (← refoldProjGo a))
    | .lam t b => do pure (.lam (← refoldProjGo t) (← refoldProjGo b))
    | .forallE t b => do pure (.forallE (← refoldProjGo t) (← refoldProjGo b))
    | .letE t v b => do pure (.letE (← refoldProjGo t) (← refoldProjGo v) (← refoldProjGo b))
    | _ => pure e
  modify (·.insert e r)
  return r

/-- `refoldProjGo` from an empty memo, where bit 33554432 is set. -/
def refoldProjM (e : Expr) : CheckCM Expr := do
  if (← prepModeM) &&& 33554432 == 0 then return e
  -- bit 67108864: no walk, the projection step folds at demand
  if (← prepModeM) &&& 67108864 != 0 then return e
  let memo ← modifyGet fun s => (s.refoldC, { s with refoldC := {} })
  let (r, memo) ← (refoldProjGo e).run memo
  modify fun s => { s with refoldC := memo }
  return r

/-- `specializeM` on an open body over `k` binders (domains `doms`). -/
def specializeO (fe : FEnv) (k : Nat) (doms : Array Expr) : Nat → Expr → CheckCM Expr
  | 0, s => pure s
  | n + 1, s =>
    match s with
    | .proj sn i b => do
      let b' ← specializeO fe k doms n b
      match ← fuseProjM sn i b' with
      | some f => pure f
      | none => pure (.proj sn i b')
    | _ =>
      match Expr.getAppFn s with
      | .proj sn i b => do
        -- an application headed by a projection: its structure
        let b' ← specializeO fe k doms n b
        let h ← match ← fuseProjM sn i b' with
          | some f => pure f
          | none => pure (.proj sn i b')
        pure (Expr.mkAppN h (getAppArgsArr s).toList)
      | .const c us =>
        match fe.find? c with
        | some (.recInfo cv mI rP isK rules) => do
          let args := getAppArgsArr s
          if args.size ≥ mI + 1 && specOkF fe cv us mI isK rules then
            match ← getSpecO fe c us mI rP isK rules (args.extract 0 rP) k doms with
            | some (i, sel) =>
              let major' ← specializeO fe k doms n args[mI]!
              let xs := sel.map fun p => Expr.bvar (k - 1 - p)
              let rest := (args.extract rP args.size).set! (mI - rP) major'
              pure (Expr.mkAppN (Expr.mkAppN (.const (specName i) []) xs.toList) rest.toList)
            | none => pure s
          else pure s
        | none => do
          -- bit 2097152: a specialised recursor some of whose parameters
          -- are closed is specialised again at them
          match specId? c with
          | some i =>
            if (← prepModeM) &&& 2097152 != 0 then
              match (← get).specs[i]? with
              | some sr =>
                let args := getAppArgsArr s
                if (← prepModeM) &&& 1048576 != 0 then
                  dbgTrace s!"RESPEC? R{i} k={sr.k} nargs={args.size} closed={(args.extract 0 sr.k).toList.map (·.bvarB == 0)}" fun _ => pure ()
                if sr.k > 0 && sr.k ≤ args.size &&
                    (args.extract 0 sr.k).any (fun a => match a with | .bvar _ => false | _ => true) then
                  match ← unspecM fe s with
                  | some u => specializeO fe k doms n u
                  | none => pure s
                else pure s
              | none => pure s
            else pure s
          | none => pure s
        | _ => pure s
      | _ => pure s

/-- Task #666 spike (diagnostic): every specialised recursor in `e`
turned back into its recursor's application, recursively. -/
partial def deepUnspecGo (fe : FEnv) (e : Expr) : StateT (Std.HashMap Expr Expr) CheckCM Expr := do
  match e with
  | .bvar _ | .fvar .. | .sort _ | .lit _ | .const .. => do
    match ← (unspecM fe e : CheckCM _) with
    | some u => if u == e then pure e else deepUnspecGo fe u
    | none => pure e
  | _ => do
    if let some r := (← get)[e]? then return r
    let r ← match e with
      | .app .. => do
        match ← (unspecM fe e : CheckCM _) with
        | some u => deepUnspecGo fe u
        | none =>
          match e with
          | .app f a => pure (.app (← deepUnspecGo fe f) (← deepUnspecGo fe a))
          | _ => pure e
      | .lam t b => do pure (.lam (← deepUnspecGo fe t) (← deepUnspecGo fe b))
      | .forallE t b => do pure (.forallE (← deepUnspecGo fe t) (← deepUnspecGo fe b))
      | .letE t v b => do pure (.letE (← deepUnspecGo fe t) (← deepUnspecGo fe v) (← deepUnspecGo fe b))
      | .proj sn i b => do pure (.proj sn i (← deepUnspecGo fe b))
      | _ => pure e
    modify (·.insert e r)
    return r

/-- Task #666 spike: whether `e` mentions a specialised recursor
(memoised walk). -/
partial def hasSpecGo (e : Expr) : StateM (Std.HashMap Expr Bool) Bool := do
  match e with
  | .const c _ => return (specId? c).isSome
  | .bvar _ | .fvar .. | .sort _ | .lit _ => return false
  | _ => pure ()
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app f a => do pure ((← hasSpecGo f) || (← hasSpecGo a))
    | .lam t b | .forallE t b => do pure ((← hasSpecGo t) || (← hasSpecGo b))
    | .letE t v b => do pure ((← hasSpecGo t) || (← hasSpecGo v) || (← hasSpecGo b))
    | .proj _ _ b => hasSpecGo b
    | _ => pure false
  modify (·.insert e r)
  return r

/-- Fold the induction hypotheses of a raw rule body: under `c` binders
of `peeled` (the rule's right-hand side past its `rP` prefix λs), an
application `c₀.{us} #(c+rP-1) … #c rest` becomes `R #params rest`, the
`s` parameters bound outside the prefix. -/
partial def foldOGo (c₀ : Name) (us : List Level) (rP s : Nat) (R : Name) (e : Expr) (c : Nat) :
    StateM (Std.HashMap (Expr × Nat) Expr) Expr := do
  if e.bvarB ≤ c then return e
  if let some r := (← get)[(e, c)]? then return r
  let r ← match e with
    | .app f a => do
      let args := getAppArgsArr e
      let isIH :=
        match Expr.getAppFn e with
        | .const c' us' =>
          c' == c₀ && us' == us && args.size ≥ rP &&
            (List.range rP).all fun i =>
              match args[i]! with
              | .bvar j => j == c + rP - 1 - i
              | _ => false
        | _ => false
      if isIH then do
        let mut rest := #[]
        for j in [rP:args.size] do
          rest := rest.push (← foldOGo c₀ us rP s R args[j]! c)
        let ps := (List.range s).map fun q => Expr.bvar (c + rP + s - 1 - q)
        pure (Expr.mkAppN (Expr.mkAppN (.const R []) ps) rest.toList)
      else do pure (.app (← foldOGo c₀ us rP s R f c) (← foldOGo c₀ us rP s R a c))
    | .lam t b => do pure (.lam (← foldOGo c₀ us rP s R t c) (← foldOGo c₀ us rP s R b (c + 1)))
    | .forallE t b => do pure (.forallE (← foldOGo c₀ us rP s R t c) (← foldOGo c₀ us rP s R b (c + 1)))
    | .letE t v b => do
      pure (.letE (← foldOGo c₀ us rP s R t c) (← foldOGo c₀ us rP s R v c) (← foldOGo c₀ us rP s R b (c + 1)))
    | .proj sn i b => do pure (.proj sn i (← foldOGo c₀ us rP s R b c))
    | _ => pure e
  modify (·.insert (e, c) r)
  return r

/-- The λ domains of the first `n` binders of `e`, and the body. -/
def lamDomsC : Nat → Expr → Array Expr → Array Expr × Expr
  | n + 1, .lam ty b, acc => lamDomsC n b (acc.push ty)
  | _, e, acc => (acc, e)

/- Every read of the mode below is one of the `CheckMode` functions of
`ConLeche/Kernel/Env.lean`, each a `match` on the enum.  The ι cone
(`majorToCtorI` → `prepareMajorI` → `iotaRecI`) reads the mode through
`certAtI`. -/
section Knot

variable (mode : CheckMode) (fe : FEnv)

-- Both limits count per command, and the block is one command of 68
-- definitions (each alone is far below the defaults): the heartbeats for
-- their elaboration, the recursion depth for the termination proofs over
-- the 68-way packed argument of the well-founded fixpoint.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
mutual

/-- Twin of `reduceNat`. -/
def reduceNatI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM (Option Expr) := do
  match e with
  | .app f₁ b =>
    match f₁ with
    | .const c us =>
      match us with
      | _ :: _ => pure none
      | [] => do
        let cn ← pure c
        if cn = natSuccName ∧ fe.natLit then do
          let w ← whnfI eager lv depth b
          match ← pure (rawNatLitC? w) with
          | some n => do
            let maxNatSize ← maxNatSizeM
            if natSizeBytes (n + 1) > maxNatSize then throw natNumeralTooBig
            let r ← pure (Expr.lit (.natVal (n + 1)))
            pure (some r)
          | none => pure none
        else if nameIsC cn byteArraySizeName then do
          let w ← whnfI eager lv depth b
          match ← pure (rawByteLit? w) with
          | some ba =>
            pure (if byteLitStoredBy fe.find? then some (Expr.lit (.natVal ba.size)) else none)
          | none => pure none
        else pure none
    | .app f₂ a =>
      match f₂ with
      | .const c us =>
        match us with
        | _ :: _ => pure none
        | [] => do
          -- the operation found once (`NatBinOp.ofName?`)
          match NatBinOp.ofName? c with
          | some op => do
            -- first argument first; the second only behind a literal
            -- (official `reduce_bin_nat_op`; the spec's D15 note)
            let w₁ ← whnfI eager lv depth a
            match ← pure (rawNatLitC? w₁) with
            | some n₁ => do
              let w₂ ← whnfI eager lv depth b
              match ← pure (rawNatLitC? w₂) with
              | some n₂ => do
                -- the maximum `Nat` size (official `reduce_pow`,
                -- `reduce_shiftLeft`, `reduce_bin_nat_op`): refused
                -- before computing, or by the computed result's size
                let maxNatSize ← maxNatSizeM
                match natOpRefusal maxNatSize op n₁ n₂ with
                | some err => throw err
                | none =>
                  let x ← pure (op.result n₁ n₂)
                  if natResultRefused maxNatSize op x then throw natNumeralTooBig
                  pure (some x)
              | none => pure none
            | none => pure none
          | none =>
            if nameIsC c byteArrayGetAsNatName then do
              let w₁ ← whnfI eager lv depth a
              match ← pure (rawByteLit? w₁) with
              | some ba => do
                let w₂ ← whnfI eager lv depth b
                match ← pure (rawNatLitC? w₂) with
                | some i =>
                  pure (if byteLitStoredBy fe.find? then
                    some (Expr.lit (.natVal (byteGetAsNat ba i))) else none)
                | none => pure none
              | none => pure none
            else pure none
      | _ => pure none
    | _ => pure none
  | _ => pure none
termination_by (lv, 1, 0, 0)

/-- Twin of `iotaCertsFull` (task #342 L10, ι's case 3), in bulk form:
the consumed arguments are kept in an accumulator and substituted into
each binder's *domain* (small) instead of instantiating the whole
residual telescope per argument; a raw `bvar` body substitutes the
accumulator and re-enters.  Every slot is certified, its argument
inferred at the FULL grade. -/
def iotaCertsFullIAux (eager : Bool) (lv : Nat) (depth : Nat) :
    Expr → List Expr → List Expr → CheckCM Bool
  | _, _, [] => pure true
  | ty, acc, arg :: rest => do
    match ty with
    | .forallE dom body => do
        let dom' ← instListM dom acc
        let ta ← inferI eager lv false depth arg
        if ← defeqI eager lv depth ta dom' then
          iotaCertsFullIAux eager lv depth body (arg :: acc) rest
        else pure false
    | .bvar _ =>
      match acc with
      | [] => pure false
      | _ :: _ => do
        let ty' ← instListM ty acc
        iotaCertsFullIAux eager lv depth ty' [] (arg :: rest)
    | _ => pure false
termination_by _ acc args => (lv, 2, 2 * args.length + acc.length, 0)

/-- Twin of `iotaCertsFull`, at the empty accumulator. -/
def iotaCertsFullI (eager : Bool) (lv : Nat) (depth : Nat)
    (ty : Expr) (args : List Expr) : CheckCM Bool :=
  iotaCertsFullIAux eager lv depth ty [] args
termination_by (lv, 3, 0, 0)

/-- Twin of `defEqList`. -/
def defEqListI (eager : Bool) (lv : Nat) (depth : Nat) :
    List Expr → List Expr → CheckCM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← defeqI eager lv depth a b then
      defEqListI eager lv depth as bs
    else pure false
  | _, _ => pure false
termination_by as _ => (lv, 4, as.length, 0)

/-- Twin of `iotaIndexOk` (the canonical-index comparison, only where
the recursor has indices). -/
def iotaIndexOkI (eager : Bool) (lv : Nat) (depth : Nat) (mI rP cnP : Nat)
    (tyCtor : Expr) (margs idx : List Expr) : CheckCM Bool :=
  if mI = rP then pure true
  else do
    match ← piResidualM tyCtor margs with
    | some residual => do
      let resArgs ← pure (Expr.getAppArgsC residual)
      defEqListI eager lv depth (resArgs.drop cnP) idx
    | none => pure false
termination_by (lv, 5, 0, 0)

/-- Twin of `defeqSpine`. -/
def defeqSpineI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  match Expr.getAppFn a with
  | .const n us =>
    match Expr.getAppFn b with
    | .const n' us' => do
      let aargs ← pure (Expr.getAppArgsC a)
      let bargs ← pure (Expr.getAppArgsC b)
      if n = n' ∧ aargs.length = bargs.length then
        match ← isEquivListLM us us' with
        -- last to first, as the spec (official `is_def_eq_args`)
        | some true => defEqListI eager lv depth aargs.reverse bargs.reverse
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false
termination_by (lv, 6, 0, 0)

/-- Twin of `proofIrrel`. -/
def proofIrrelI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let ta ← inferI eager lv true depth a
  let tta ← inferI eager lv true depth ta
  let wtta ← whnfI eager lv depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← liftFueled "level comparison" (← isEquivLM uT z)
    let tb ← inferI eager lv true depth b
    let ttb ← inferI eager lv true depth tb
    let wttb ← whnfI eager lv depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← liftFueled "level comparison" (← isEquivLM vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false
termination_by (lv, 7, 0, 0)

/-- Twin of `propIrrel` (task #168): the hoisted `Prop`-branch test
with both head-symbol arms.  Ungated since 2026-09-06 — the readers
run in both modes, so this body takes no `CheckMode` at all. -/
def propIrrelI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  if notProofFast fe.find? fe.findTable? a || notProofFast fe.find? fe.findTable? b then
    pure false
  else if isProofFast fe.find? fe.findTable? a && isProofFast fe.find? fe.findTable? b then
    pure true
  else
  let ta ← inferI eager lv true depth a
  let tta ← inferI eager lv true depth ta
  let wtta ← whnfI eager lv depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← liftFueled "level comparison" (← isEquivLM uT z)
    let tb ← inferI eager lv true depth b
    let ttb ← inferI eager lv true depth tb
    let wttb ← whnfI eager lv depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← liftFueled "level comparison" (← isEquivLM vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false
termination_by (lv, 8, 0, 0)

/-- Twin of `structEtaCertWith`. -/
def structEtaCertWithI (eager : Bool) (lv : Nat) (depth : Nat)
    (a b wtb : Expr) : CheckCM Bool := do
  match Expr.getAppFn a with
  | .const c us => do
    let cn ← pure c
    match fe.find? cn with
    | some (.ctorInfo cvc cnP cnF _) => do
      let aargs ← pure (Expr.getAppArgsC a)
      if aargs.length = cnP + cnF then
        match Expr.getAppFn wtb with
        | .const T us' => do
          let Tn ← pure T
          match fe.find? Tn with
          | some (.indInfo cvT caps) => do
            match fe.findTable? Tn with
            | some tbl => do
              let targs ← pure (Expr.getAppArgsC wtb)
              if caps.eta = true ∧ tbl.ctor = cn ∧
                  targs.length = tbl.numParams ∧
                  us'.length = cvT.levelParams.length ∧
                  cvc.levelParams = cvT.levelParams then do
                if ← liftFueled "level comparison"
                    (← isEquivListLM us us') then do
                  -- no type-application certificate (task #342 L11b)
                  if ← defEqListI eager lv depth
                      (aargs.take tbl.numParams) targs then do
                    let projs ← projNodesI T b (List.range tbl.numFields)
                    defEqListI eager lv depth (aargs.drop tbl.numParams) projs
                  else pure false
                else pure false
              else pure false
            | none => pure false
          | _ => pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false
termination_by (lv, 9, 0, 0)

/-- Twin of `structEtaFull`. -/
def structEtaFullI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  -- the constructor-shape gate first (D13), as in the spec
  let sh ← pure (etaCtorShapeC fe a)
  if sh then
    let tb ← inferI eager lv true depth b
    let wtb ← whnfI eager lv depth tb
    structEtaCertWithI eager lv depth a b wtb
  else pure false
termination_by (lv, 10, 0, 0)

/-- Twin of `structEtaExpand`. -/
def structEtaExpandI (eager : Bool) (lv : Nat) :
    Nat → Nat → Expr → Expr → Expr → CheckCM Bool
  | 0, depth, a, b, _ => structEtaFullI eager lv depth a b
  | k + 1, depth, a, b, .forallE dom body => do
    let fv ← pure (Expr.fvar depth dom)
    let body' ← inst1M body fv
    structEtaExpandI eager lv k (depth + 1) (.app a fv) (.app b fv) body'
  | _ + 1, _, _, _, _ => pure false
termination_by k _ _ _ _ => (lv, 11, k, 0)

/-- Twin of `structEtaCert`. -/
def structEtaCertI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let sh ← pure (etaCtorShapeC fe a)
  if sh then structEtaFullI eager lv depth a b else
  match etaCtorPartialC fe a with
  | some k =>
    if !b.ioNeutral then pure false else
    let ta ← inferI eager lv true depth a
    let tb ← inferI eager lv true depth b
    if ← defeqI eager lv depth tb ta then structEtaExpandI eager lv k depth a b ta
    else pure false
  | none => pure false
termination_by (lv, 12, 0, 0)

/-- Twin of `isPropType`. -/
def isPropTypeI (eager : Bool) (lv : Nat) (depth : Nat) (T : Expr) : CheckCM Bool := do
  let tt ← inferI eager lv true depth T
  let w ← whnfI eager lv depth tt
  match w with
  | .sort u => do
    let z ← pure .zero
    liftFueled "level comparison" (← isEquivLM u z)
  | _ => pure false
termination_by (lv, 13, 0, 0)

/-- Twin of `majorIsProof`. -/
def majorIsProofI (eager : Bool) (lv : Nat) (depth : Nat) (rules : List RecRule) (m : Expr) :
    CheckCM Bool := do
  if rulesNeverZero fe.find? rules then pure false
  else if notProofFast fe.find? fe.findTable? m then pure false
  else if isProofFast fe.find? fe.findTable? m then pure true
  else do
    let t ← inferI eager lv true depth m
    isPropTypeI eager lv depth t
termination_by (lv, 13, 1, 0)

/-- Twin of `unitLikeFields`, the field test `unitLikeLoopI` at the
loop's remaining fuel `ulf`. -/
def unitLikeFieldsI (eager : Bool) (lv : Nat) (ulf : Nat) :
    Nat → Nat → Expr → CheckCM Bool
  | 0, _, _ => pure true
  | n + 1, depth, .forallE dom body => do
    if ← isPropTypeI eager lv depth dom then do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeFieldsI eager lv ulf n (depth + 1) body'
    else if ← unitLikeLoopI eager lv ulf depth dom then do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeFieldsI eager lv ulf n (depth + 1) body'
    else pure false
  | _ + 1, _, _ => pure false
termination_by n _ _ => (lv, 16, 2 * ulf, n + 1)

/-- Twin of `unitLikeStruct`. -/
def unitLikeStructI (eager : Bool) (lv : Nat) (ulf : Nat)
    (depth : Nat) (w : Expr) : CheckCM Bool :=
  match unitLikeShapeF fe w with
  | some (tele, n) => unitLikeFieldsI eager lv ulf n depth tele
  | none => pure false
termination_by (lv, 16, 2 * ulf + 1, 0)

/-- Twin of `unitLikeLoop`. -/
def unitLikeLoopI (eager : Bool) (lv : Nat) : Nat → Nat → Expr → CheckCM Bool
  | 0, _, _ => pure false
  | fuel + 1, depth, T => do
    let w ← whnfI eager lv depth T
    match w with
    | .forallE dom body => do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeLoopI eager lv fuel (depth + 1) body'
    | _ => unitLikeStructI eager lv fuel depth w
termination_by f _ _ => (lv, 16, 2 * f, 0)

/-- Twin of `structUnitCert`. -/
def structUnitCertI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let ta ← inferI eager lv true depth a
  let wta ← whnfI eager lv depth ta
  if wta.isForallE && !a.ioNeutral then pure false else
  if ← unitLikeLoopI eager lv unitLikeFuel depth wta then
    let tb ← inferI eager lv true depth b
    let wtb ← whnfI eager lv depth tb
    if wtb.isForallE && !b.ioNeutral then pure false else
    defeqI eager lv depth wta wtb
  else pure false
termination_by (lv, 17, 0, 0)

/-- Twin of `etaCert` (the λ's pieces come pre-destructured, as in the
spec). -/
def etaCertI (eager : Bool) (lv : Nat) (depth : Nat)
    (ty₁ body₁ : Expr) (b : Expr) :
    CheckCM Bool := do
  if !b.ioNeutral then pure false else
  let tb ← inferI eager lv true depth b
  let wtb ← whnfI eager lv depth tb
  match wtb with
  | .forallE ty₂ cod₂ => do
    if ← defeqI eager lv depth ty₂ ty₁ then do
      let fv ← pure (Expr.fvar depth ty₁)
      let b₁ ← inst1M body₁ fv
      let ba ← pure (Expr.app b fv)
      unless ← defeqI eager lv (depth + 1) b₁ ba do return false
      -- the η check (task #342, T2; see `etaCert`): the λ body's
      -- full-grade type is the ∀'s codomain at the variable
      if mode.verifiedChecks then do
        let t₁ ← inferI eager lv false (depth + 1) b₁
        let t₂ ← inst1M cod₂ fv
        unless ← defeqI eager lv (depth + 1) t₁ t₂ do return false
      pure true
    else pure false
  | _ => pure false
termination_by (lv, 18, 0, 0)

/-- Twin of `formerSortLoop`, through the shared instantiation. -/
def formerSortLoopI (eager : Bool) (lv : Nat) : Nat → Nat → Expr → CheckCM (Option Level)
  | d, 0, e => do
    let w ← whnfI eager lv d e
    match w with
    | .sort s => pure (some s)
    | _ => pure none
  | d, n + 1, e => do
    let w ← whnfI eager lv d e
    match w with
    | .forallE dom b => do
      let b' ← inst1M b (.fvar d dom)
      formerSortLoopI eager lv (d + 1) n b'
    | _ => pure none
termination_by _ n _ => (lv, 20, n, 0)

/-- Twin of `formerNeverZeroAt`. -/
def formerNeverZeroI (eager : Bool) (lv : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM Bool :=
  match formerResSort cvT.type with
  | some _ => pure (formerNeverZero cvT us)
  | none => do
    let ty ← instLevelParamsM cvT.levelParams us cvT.type
    let o ← formerSortLoopI eager lv 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => pure (Level.zeronessOf s).isNever
    | none => pure false
termination_by (lv, 21, 0, 0)

/-- Twin of `familyNeverZeroAt`. -/
def familyNeverZeroI (eager : Bool) (lv : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM Bool :=
  if caps.neverZero then pure true else formerNeverZeroI eager lv cvT caps us
termination_by (lv, 21, 1, 0)

/-- Twin of `iotaCase3At`. -/
def iotaCase3I (eager : Bool) (lv : Nat) (find? : Name → Option ConstantInfo) (isK : Bool)
    (induct : Name) (us : List Level) : CheckCM Bool :=
  if isK then pure false else
  match ctorFamily find? induct with
  | some (cvT, caps) =>
    if cvT.levelParams.length == us.length then do
      let nz ← formerNeverZeroI eager lv cvT caps us
      pure !nz
    else pure true
  | none => pure true
termination_by (lv, 22, 0, 0)

/-- Twin of `majorToCtor`, answering with the result classified
(`MajorView`): the major's own classification where it is a constructor
application, the fabricated spine's where a rescue fires, and `.stuck
major` where none does. -/
def majorToCtorI (eager : Bool) (lv : Nat) (depth : Nat)
    (_recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    CheckCM MajorView := do
  let v ← pure (ctorViewC fe major)
  if v.isCtor then pure v else
  match rules with
  | [rl] =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj cnP _cnF T) =>
      match fe.find? T with
      | some (.indInfo cvT caps) =>
        if isK = true then do
          let tmaj₀ ← inferI eager lv true depth major
          let tmaj ← whnfI eager lv depth tmaj₀
          match Expr.getAppFn tmaj with
          | .const T' ust =>
            if (← pure (T' == T)) ∧ cvj.levelParams.length = ust.length then do
              let margs ← pure (Expr.getAppArgsC tmaj)
              if cnP ≤ margs.length then do
                let ctorI ← pure rl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs.take cnP)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then do
                  -- official `to_cnstr_when_K` fabrication type
                  -- check (arena bad/098_ruleKbad) — runs in both
                  -- modes; `proofIrrelI`, a certificate family
                  -- (official stops at the type check), is off at
                  -- `.trusted`
                  let tfab ← inferI eager lv true depth fab
                  if ← defeqI eager lv depth tmaj tfab then
                    if ← certAtI mode (proofIrrelI eager lv depth fab major) then
                      pure (ctorViewC fe fab)
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)
        else match etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps with
        | some tbl => do
          let tmaj₀ ← inferI eager lv true depth major
          let tmaj ← whnfI eager lv depth tmaj₀
          match Expr.getAppFn tmaj with
          | .const T' ust => do
            let margs ← pure (Expr.getAppArgsC tmaj)
            let ustL ← pure ust
            -- instantiated non-Prop guard, as in the spec body
            -- `majorToCtor` (task #61); the counts are the table's
            if (← pure (T' == T)) ∧ margs.length = tbl.numParams ∧
                ust.length = cvT.levelParams.length then do
              if ← familyNeverZeroI eager lv cvT caps ustL then do
                let TI ← pure T
                let projs ← projNodesI TI major (List.range tbl.numFields)
                let ctorI ← pure tbl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs ++ projs)
                -- no certificate on the fabricated spine (task #342 L11b)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then
                  pure (ctorViewC fe fab)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)
        | none =>
          if T = andName then do
            -- the `And`-only rescue, as in the spec body
            let tmaj₀ ← inferI eager lv true depth major
            let tmaj ← whnfI eager lv depth tmaj₀
            match Expr.getAppFn tmaj with
            | .const T' ust => do
              let margs ← pure (Expr.getAppArgsC tmaj)
              if (← pure (T' == T)) ∧ margs.length = cnP ∧
                  cvj.levelParams.length = ust.length ∧
                  fe.andRescueSlotsF rl.ctor cnP = true then do
                let TI ← pure T
                let projs ← projNodesI TI major [0, 1]
                let ctorI ← pure rl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs ++ projs)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then do
                  let tfab ← inferI eager lv true depth fab
                  if ← defeqI eager lv depth tmaj tfab then
                    if ← certAtI mode (proofIrrelI eager lv depth fab major) then
                      pure (ctorViewC fe fab)
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            | _ => pure (.stuck major)
          else pure (.stuck major)
      | _ => pure (.stuck major)
    | _ => pure (.stuck major)
  | _ => pure (.stuck major)
termination_by (lv, 23, 0, 0)

/-- Twin of `prepareMajor`: the major's preparation (K rescue on the
raw major; task #334 — no `whnf` either way after it: if it produced a
constructor, only the literal conversion follows; if it failed, the
major is left exactly as it is; elsewhere the structure rescues on the
raw major first (lean4#15351, task #342 R2; a `String` or byte array literal too), and only
if they produce no constructor, or `Nat.succ x` (task #582), whnf, `Nat` literal, rescue — not for a proof major,
task #658).  The K flag is the single rule's
record's flag, as in the spec. -/
def prepareMajorI (eager : Bool) (lv : Nat) (depth : Nat)
    (recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    CheckCM MajorView := do
  -- task #666 spike: an open major (an abstract normalisation): no
  -- rescue (they ask for its type); head-normalised only where the
  -- family is never a proposition
  if major.bvarB > 0 then do
    let v0 := ctorViewC fe major
    if v0.isCtor then return v0
    else if rulesNeverZero fe.find? rules then do
      let w ← whnfI eager lv depth major
      let w ← litToCtorIfNatI fe w
      return ctorViewC fe w
    else return v0
  -- on the K side the spec's literal conversion of a constructor
  -- application is the identity
  if isK then majorToCtorI eager lv depth recName isK rules major
  else do
    let vE ← majorToCtorI eager lv depth recName isK rules major
    if vE.isCtor && !vE.expr.isNatSuccApp then pure vE
    else if ← majorIsProofI eager lv depth rules vE.expr then pure vE
    else do
      let major₀ ← whnfI eager lv depth vE.expr
      let major₁ ← litToCtorIfNatI fe major₀
      majorToCtorI eager lv depth recName isK rules major₁
termination_by (lv, 26, 0, 0)

/-- Twin of `iotaRec`, at the stored recursor `c` (its record `cv mI rP isK
rules`, found by the caller, at the levels `us`, which the caller has
checked against the record) on the array spine `args`, at least `mI + 1`
long: the ι step at the redex `c.{us} args[0:mI+1]`.  Nothing of the
redex is rebuilt: the reduct is the rule's right-hand side applied to two
ranges, the recursor's leading arguments and the constructor's fields. -/
def iotaRecI (eager : Bool) (lv : Nat) (depth : Nat) (c : Name) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (args : Array Expr)
    (pnode : Expr) : CheckCM (Option Expr) := do
  -- checker change #9 (twin of `Core.lean`'s `iotaRec`): the recursor's
  -- level arity is guarded (by the caller) before the rule's RHS is
  -- instantiated
  if (Expr.peelPis (mI + 1) cv.type).isSome = true then do
    match ← prepareMajorI eager lv depth c isK rules (spineArg args mI) with
    | .ctor major cj usj cvj cnP _ induct =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl => do
        let margs ← pure (getAppArgsArr major)
        if margs.size = cnP + rl.nfields then do
          -- ONE certificate family (task #342 L10, S5c; official's
          -- `inductive_reduce_rec` checks nothing of the major's
          -- constructor), so the whole block is what `.trusted`
          -- omits: at a case-3 redex — not K, the constructor's
          -- family may be `Prop` at the comparand levels (plain: the
          -- recursor's levels; nested: the stored major-domain
          -- instantiation) — the constructor's levels and parameters
          -- against the comparands (the parameter comparands, plain:
          -- the recursor's leading arguments; nested: the stored
          -- pins at them), the constructor telescope at the FULL
          -- grade and the canonical-index comparison (which exists
          -- only where indices do — the spec's `iotaRec`).  The
          -- recursor's spine is never certified (task #349); the
          -- types are looked up only where a certificate consumes
          -- them (DESIGN.md, "CORET RETIRED", inversion 22).  The
          -- certificates read lists: they are made only here, at a
          -- case-3 redex.
          if ← certAtI mode (do
            -- case 2 by the stored facts: no comparand is computed
            if iotaNoCert fe.find? isK induct (recFireLevelCount rl cvj.levelParams) then
              pure true
            else if !(rangeClosedC args 0 (mI + 1)) || major.bvarB > 0 then pure false
            else do
              let cmpLvls : List Level ←
                match rl.fire with
                | .nested lvls _ => substLevelTreesM cv.levelParams us lvls
                | .plain =>
                  substLevelTreesM cv.levelParams us
                    (cvj.levelParams.map Level.param)
                | .levels lvls => substLevelTreesM cv.levelParams us lvls
              if ← iotaCase3I eager lv fe.find? isK induct cmpLvls then do
                let oL ← isEquivListLM usj cmpLvls
                if ← liftFueled "level comparison" oL then do
                  let argsL ← pure (args.toList.take (mI + 1))
                  let margsL ← pure margs.toList
                  let cmpArgs : List Expr ←
                    match rl.fire with
                    | .nested _ pins =>
                      pinArgsI cv.levelParams us (argsL.take rP) (rP - 1) pins
                    | .plain => pure (argsL.take cnP)
                    | .levels _ => pure (argsL.take cnP)
                  if ← defEqListI eager lv depth (margsL.take cnP) cmpArgs then do
                    let tyCtor ← constTyAtM fe cj cj usj
                    if ← iotaCertsFullI eager lv depth tyCtor margsL then
                      iotaIndexOkI eager lv depth mI rP cnP tyCtor
                        margsL ((argsL.take mI).drop rP)
                    else pure false
                  else pure false
                else pure false
              else pure true) then do
            -- lean4 PR #10565's ι step: the rule's body under its
            -- binders (the per-declaration memo), one substitution
            -- from the spine, no β-redex
            if (← prepModeM) &&& 64 != 0 then dbgTrace s!"iota {repr c}" fun _ => pure ()
            let body ← ruleBodyAtM fe c cj c cj us
            let red ← if (← prepModeM) &&& 16777216 != 0 && rP ≤ mI + 1 then do
                -- the hypotheses' prefix is the redex's own prefix node
                let bx ← match (← get).ruleBodyXC[(c, cj, us)]? with
                  | some b => pure b
                  | none => do
                    let b := (foldRecPrefixGo c rP rl.nfields body 0).run' {}
                    modify fun s => { s with ruleBodyXC := s.ruleBodyXC.insert (c, cj, us) b }
                    pure b
                pure (instRevO bx (pushRange (pushRange ((Array.emptyWithCapacity (rP + 1 + (margs.size - cnP))).push pnode) args 0 rP) margs cnP margs.size))
              else pure (instRevO body (iotaVals args (min rP (mI + 1)) margs cnP))
            if (← prepModeM) &&& 131072 != 0 then
              -- mark the reduct's induction hypotheses (spine arguments
              -- headed by this recursor)
              for a in getAppArgsArr red do
                match Expr.getAppFn a with
                | .const c' _ =>
                  if c' == c && a.bvarB == 0 then
                    modify fun s => { s with jitMarked := s.jitMarked.insert a () }
                | _ => pure ()
            pure (some red)
          else pure none
        else pure none
      | none => pure none
    | .stuck _ => pure none
  else pure none
termination_by (lv, 27, 0, 0)

/-- The ι step at a spine `e` (the dispatch of `iotaRec`): a stored
recursor at its own number of levels, applied to exactly `mI + 1`
arguments, as `whnfAppI` tries it. -/
def iotaRecAtI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM (Option Expr) :=
  match Expr.getAppFn e with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP isK rules) =>
      if iotaNumArgs e 0 = mI + 1 ∧ us.length = cv.levelParams.length then
        iotaRecI eager lv depth c us cv mI rP isK rules (getAppArgsArr e) (appFnNC (iotaNumArgs e 0 - rP) e)
      else pure none
    | _ => pure none
  | _ => pure none
termination_by (lv, 27, 1, 0)

/-- Task #666 spike, bit 4194304: normalise under the leading λs of a
prepared body (open terms; the spine applies them when the body is
used), specialising what gets stuck under them. -/
def underLamsI (eager : Bool) (lv : Nat) (depth : Nat) (cheap : Bool) :
    Nat → Array Expr → Expr → CheckCM Expr
  | 0, _, w => pure w
  | fuel + 1, doms, w =>
    match w with
    | .lam ty b => do
      let b' ← if cheap then whnfCoreI eager lv true depth b else whnfI eager lv depth b
      let doms' := doms.push ty
      let b' ← if (← prepModeM) &&& 2 != 0 then specializeO fe doms'.size doms' 8 b' else pure b'
      let b' ← refoldProjM b'
      let b' ← underLamsI eager lv depth cheap fuel doms' b'
      pure (.lam ty b')
    | _ => pure w
termination_by f _ _ => (lv, 23, f, 0)

/-- Task #666 spike: the rule body of the specialised recursor `i` for
the constructor of `rl`, over its binders and the constructor's fields:
the stored rule at the prefix, its induction hypotheses folded into the
specialised recursor, head-normalised (unless mode bit 8) and its stuck
recursors specialised in turn.  Made on first use, per declaration. -/
def specRhsI (eager : Bool) (lv : Nat) (depth : Nat) (i : Nat) (sr : SpecRec)
    (rl : RecRule) (ex : Nat := 0) (pf : Nat := 16) : CheckCM Expr := do
  -- bit 8388608: made directly for the demand `ex` (the cache's only entry)
  let direct := (← prepModeM) &&& 8388608 != 0
  if direct then
    if let some b := (← get).specAppC[(i, rl.ctor, ex)]? then return b
  match (← get).specRhsC[(i, rl.ctor)]? with
  | some b => pure b
  | none =>
    match fe.find? sr.recN with
    | some (.recInfo cv _ _ _ _) => do
      if let some (base, sn, j) := sr.projOf then
        -- the base's rule body (demand 0), projected, normalised; its
        -- `(R t).j'` are refolded by the specialisation pass
        match (← get).specs[base]? with
        | none => throw (.internal "specRhsI: no base")
        | some srb =>
          let bb ← match pf with
            | 0 => throw (.internal "specRhsI: projection chain too deep")
            | pf' + 1 => specRhsI eager lv depth base srb rl 0 pf'
          let nb := sr.k + rl.nfields
          let (doms, inner) := lamDomsC nb bb #[]
          let raw := Expr.proj sn j inner
          modify fun s => { s with specRhsC := s.specRhsC.insert (i, rl.ctor) (mkLamsC doms.toList raw) }
          let pm ← prepModeM
          let w ← if pm &&& 32 != 0 then whnfCoreI eager lv true depth raw else whnfI eager lv depth raw
          let w ← specializeO fe nb doms 8 w
          let w ← refoldProjM w
          if pm &&& 1048576 != 0 then
            dbgTrace s!"RULE R{i} {nameStrC rl.ctor} (= R{base}.{j}): {ppS w}" fun _ => pure ()
          let b := mkLamsC doms.toList w
          modify fun s => { s with specRhsC := s.specRhsC.insert (i, rl.ctor) b }
          return b
      if (← prepModeM) &&& 8192 != 0 then
        let rhs ← instLevelParamsM cv.levelParams sr.us rl.rhs
        let peeled := Expr.lamBody sr.rP rhs
        let folded := (foldOGo sr.recN sr.us sr.rP sr.k (specName i) peeled 0).run' {}
        let L := instLiftO folded sr.prefixAbs.toList.reverse
        let (fdoms, body) := lamDomsC rl.nfields L #[]
        let allDoms := sr.doms ++ fdoms.toList
        modify fun s => { s with specRhsC := s.specRhsC.insert (i, rl.ctor) (mkLamsC allDoms body) }
        let pm ← prepModeM
        if pm &&& 16 != 0 then dbgTrace s!"H {i} {hash rl.ctor}" fun _ => pure ()
        let w ← if pm &&& 8 != 0 then pure body
          else if pm &&& 32 != 0 then whnfCoreI eager lv true depth body
          else if pm &&& 524288 != 0 then do
            -- bit 524288: a rule body of a loop gets full δ
            modify fun s => { s with maxNatSize := s.maxNatSize - 65536 * (if s.maxNatSize % 131072 ≥ 65536 then 1 else 0) }
            let w ← whnfI eager lv depth body
            modify fun s => { s with maxNatSize := s.maxNatSize + 65536 * (if pm &&& 65536 != 0 then 1 else 0) }
            pure w
          else whnfI eager lv depth body
        let w ← if pm &&& 2 != 0 then specializeO fe allDoms.length allDoms.toArray 8 w else pure w
        let w ← refoldProjM w
        markHotM fe w
        let w ← if direct && ex > 0 then underLamsI eager lv depth (pm &&& 32 != 0) ex allDoms.toArray w
          else pure w
        if pm &&& 1048576 != 0 then
          dbgTrace s!"RULE R{i} {nameStrC rl.ctor} ({sr.k} params, {fdoms.size} fields, demand {ex}): {ppS w}" fun _ => pure ()
        let b := mkLamsC allDoms w
        if direct then
          modify fun s => { s with specRhsC := s.specRhsC.erase (i, rl.ctor),
                                   specAppC := s.specAppC.insert (i, rl.ctor, ex) b }
        else
          modify fun s => { s with specRhsC := s.specRhsC.insert (i, rl.ctor) b }
        return b
      let depth := prepDepth depth
      let (xs, xdoms) := openDomsC depth sr.doms #[] #[]
      let pre := sr.prefixAbs.map (Expr.instantiateRev · xs)
      let rhs ← instLevelParamsM cv.levelParams sr.us rl.rhs
      let inner := Expr.lamBody sr.rP rhs
      let (vals, fdoms, body) := openLamsC (depth + sr.k) pre.size rl.nfields inner pre #[]
      let fields := vals.extract pre.size vals.size
      let bvs := xs ++ fields
      let R := Expr.mkAppN (.const (specName i) []) xs.toList
      let folded := (foldSpecGo sr.recN sr.us pre R body).run' {}
      let nb := sr.k + fields.size
      -- the folded body first: a firing during its own normalisation reads it
      let allDoms := (xdoms ++ fdoms).toList
      modify fun s => { s with specRhsC := s.specRhsC.insert (i, rl.ctor) (Expr.closeLamsC allDoms depth folded) }
      let pm ← prepModeM
      if pm &&& 16 != 0 then dbgTrace s!"H {i} {hash rl.ctor}" fun _ => pure ()
      let w ← if pm &&& 8 != 0 then pure folded
        else if pm &&& 32 != 0 then whnfCoreI eager lv true (depth + nb) folded
        else whnfI eager lv (depth + nb) folded
      let w ← if pm &&& 2 != 0 then specializeM fe depth bvs (xdoms ++ fdoms) 8 w else pure w
      let b := Expr.closeLamsC allDoms depth w
      modify fun s => { s with specRhsC := s.specRhsC.insert (i, rl.ctor) b }
      pure b
    | _ => throw (.internal "specRhsI: not a recursor")
termination_by (lv, 27, 5, pf)

/-- Task #666 spike: the ι step of the specialised recursor `i` on the
spine `args` (its binders, indices, major, extra arguments): the major
prepared as the recursor's own, the rule body at the binders and fields,
the extra arguments applied. -/
def specIotaI (eager : Bool) (lv : Nat) (depth : Nat) (i : Nat) (args : Array Expr) :
    CheckCM (Option Expr) := do
  match (← get).specs[i]? with
  | none => pure none
  | some sr =>
    let majPos := sr.k + (sr.mI - sr.rP)
    if h : majPos < args.size then
      match ← prepareMajorI eager lv depth sr.recN sr.isK sr.rules args[majPos] with
      | .ctor major cj _ _ cnP _ _ =>
        match sr.rules.find? (fun r' => r'.ctor == cj) with
        | some rl =>
          let margs := getAppArgsArr major
          if margs.size = cnP + rl.nfields then do
            if (← prepModeM) &&& 16 != 0 then dbgTrace s!"F {i} {hash cj}" fun _ => pure ()
            let ex := args.size - (majPos + 1)
            let direct := (← prepModeM) &&& 8388608 != 0
            let body ← specRhsI eager lv depth i sr rl (if direct && (← prepModeM) &&& 4194304 != 0 then ex else 0)
            let vals := args.extract 0 sr.k ++ margs.extract cnP margs.size
            -- bit 4194304: the demand of the spine's extra arguments
            let body ← if !direct && (← prepModeM) &&& 4194304 != 0 && ex > 0 then
                match (← get).specAppC[(i, rl.ctor, ex)]? with
                | some b => pure b
                | none => do
                  let nb := vals.size
                  let (doms, inner) := lamDomsC nb body #[]
                  match inner with
                  | .lam .. =>
                    let inner' ← underLamsI eager lv depth ((← prepModeM) &&& 32 != 0) ex doms inner
                    if (← prepModeM) &&& 1048576 != 0 then
                      dbgTrace s!"RULE R{i} {nameStrC rl.ctor} applied to {ex}: {ppS inner'}" fun _ => pure ()
                    let b := mkLamsC doms.toList inner'
                    modify fun s => { s with specAppC := s.specAppC.insert (i, rl.ctor, ex) b }
                    pure b
                  | _ =>
                    modify fun s => { s with specAppC := s.specAppC.insert (i, rl.ctor, ex) body }
                    pure body
              else pure body
            let red := if (← prepModeM) &&& 256 != 0 then Expr.mkAppN body vals.toList
              else instRevO (Expr.lamBody vals.size body) vals
            -- bit 2^30 (diagnostic): compare with the plain ι step of the
            -- same redex
            if (← prepModeM) &&& 1073741824 != 0 && sr.projOf.isNone then
              match ← unspecM fe (mkAppRange (.const (specName i) []) args 0 (majPos + 1)) with
              | some u =>
                match fe.find? sr.recN with
                | some (.recInfo cv mI rP isK rules) =>
                  let uargs := getAppArgsArr u
                  modify fun s => { s with maxNatSize := s.maxNatSize - 1073741824 }
                  let pl ← iotaRecI eager lv depth sr.recN sr.us cv mI rP isK rules uargs (appFnNC (mI + 1 - rP) u)
                  modify fun s => { s with maxNatSize := s.maxNatSize + 1073741824 }
                  match pl with
                  | some plain =>
                    -- no nested validation
                    modify fun s => { s with maxNatSize := s.maxNatSize - 1073741824 }
                    let ok ← defeqI eager lv depth red plain
                    modify fun s => { s with maxNatSize := s.maxNatSize + 1073741824 }
                    if !ok then
                      dbgTrace s!"BADFIRE R{i} {nameStrC cj} prefix {sr.prefixAbs.toList.map ppS}\n  major {ppS major}\n  spec  {ppS red}\n  plain {ppS plain}" fun _ => pure ()
                  | none => dbgTrace s!"BADFIRE-PLAIN-STUCK R{i}" fun _ => pure ()
                | _ => pure ()
              | none => pure ()
            pure (some (mkAppRange red args (majPos + 1) args.size))
          else pure none
        | none => pure none
      | .stuck _ => pure none
    else pure none
termination_by (lv, 28, 0, 0)

/-- Task #666 spike, bit 131072 (JIT ι): the ι step at `c.{us} args`
whose prefix (parameters, motives, minors; closed) was seen at an
earlier ι step of the declaration — the redex is a hypothesis of that
step, the computation loops — fires through the prefix's specialised
recursor; a first sighting is only recorded. -/
def jitIotaI (eager : Bool) (lv : Nat) (depth : Nat) (c : Name) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (args : Array Expr)
    (node : Expr) : CheckCM (Option Expr) := do
  let pm ← prepModeM
  if pm &&& 131072 == 0 || args.size < mI + 1 then return none
  let pre := args.extract 0 rP
  if !(pre.all (·.bvarB == 0)) || !specOkF fe cv us mI isK rules then return none
  let _ := (c, us, pre)
  if (← get).jitMarked.contains node then
    match ← getSpecO fe c us mI rP isK rules pre 0 #[] with
    | some (i, _) => specIotaI eager lv depth i (args.extract rP (mI + 1))
    | none => return none
  else return none
termination_by (lv, 28, 1, 0)

/-- Task #666 spike: the body of the definition `n` at `us` under its
`k` leading λs, head-normalised (`whnf`) at free variables and its stuck
recursors specialised (mode bit 2); made on first use, per declaration. -/
def prepBodyI (eager : Bool) (lv : Nat) (depth : Nat) (n : Name) (us : List Level)
    (v : Expr) : CheckCM (Nat × Expr × Expr) := do
  match (← get).prepC[(⟨n, us⟩ : NLK)]? with
  | some r => pure r
  | none =>
    let pm0 ← prepModeM
    let k0 := lamCountC v
    if pm0 &&& 4096 != 0 || (pm0 &&& 2048 != 0 && pm0 &&& 32 != 0 && headInertC fe (Expr.lamBody k0 v)) then
      let r := (k0, v, Expr.lamBody k0 v)
      modify fun s => { s with prepC := s.prepC.insert (⟨n, us⟩ : NLK) r }
      return r
    if pm0 &&& 8192 != 0 then
      let body := Expr.lamBody k0 v
      modify fun s => { s with prepC := s.prepC.insert (⟨n, us⟩ : NLK) (k0, v, body) }
      if pm0 &&& 16 != 0 then dbgTrace s!"P {hash n} {hash us}" fun _ => pure ()
      let w ← if pm0 &&& 32 != 0 then whnfCoreI eager lv true depth body
        else whnfI eager lv depth body
      let (doms, _) := lamDomsC k0 v #[]
      let w ← if pm0 &&& 2 != 0 then specializeO fe k0 doms 8 w else pure w
      markHotM fe w
      if pm0 &&& 1048576 != 0 then
        dbgTrace s!"PREP {nameStrC n} ({k0} params): {ppS w}" fun _ => pure ()
      let r := (k0, withLamBodyC k0 v w, w)
      modify fun s => { s with prepC := s.prepC.insert (⟨n, us⟩ : NLK) r }
      return r
    let depth := prepDepth depth
    let (fvs, doms, body) := openLamsC depth 0 (lamCountC v) v #[] #[]
    let k := fvs.size
    -- the plain body first: an unfolding during its own normalisation reads it
    modify fun s => { s with prepC := s.prepC.insert (⟨n, us⟩ : NLK) (k, v, Expr.lamBody k v) }
    let pm ← prepModeM
    if pm &&& 16 != 0 then dbgTrace s!"P {hash n} {hash us}" fun _ => pure ()
    let w ← if pm &&& 32 != 0 then whnfCoreI eager lv true (depth + k) body
      else whnfI eager lv (depth + k) body

    let w ← if pm &&& 2 != 0 then specializeM fe depth fvs doms 8 w else pure w
    let r := (k, Expr.closeLamsC doms.toList depth w, Expr.abstractRangeC w depth k)
    modify fun s => { s with prepC := s.prepC.insert (⟨n, us⟩ : NLK) r }
    pure r
termination_by (lv, 24, 0, 0)

/-- Task #666 spike, bit 16384: the body of `n` at `us` opened once at
free variables, head-normalised, and kept so (no abstraction): a use
replaces the variables (`replaceFVarsC`). -/
def prepBodyF (eager : Bool) (lv : Nat) (depth : Nat) (n : Name) (us : List Level)
    (v : Expr) : CheckCM (Nat × Nat × Expr) := do
  match (← get).prepF[(⟨n, us⟩ : NLK)]? with
  | some r => pure r
  | none =>
    let pm ← prepModeM
    let k0 := lamCountC v
    let base := prepDepth depth
    let (fvs, doms, body) := openLamsC base 0 k0 v #[] #[]
    modify fun s => { s with prepF := s.prepF.insert (⟨n, us⟩ : NLK) (k0, base, body) }
    if pm &&& 16 != 0 then dbgTrace s!"P {hash n} {hash us}" fun _ => pure ()
    let w ← if pm &&& 32 != 0 then whnfCoreI eager lv true (base + k0) body
      else whnfI eager lv (base + k0) body
    let w ← if pm &&& 2 != 0 then specializeM fe base fvs doms 8 w else pure w
    let r := (k0, base, w)
    modify fun s => { s with prepF := s.prepF.insert (⟨n, us⟩ : NLK) r }
    pure r
termination_by (lv, 24, 1, 0)

/-- Task #666 spike: count a use of a prepared body (traced at 1, 2, 5,
10, 100 uses in the declaration). -/
def countUseM (pm : Nat) (n : Name) (us : List Level) : CheckCM Unit := do
  if pm &&& 16 != 0 then
    let c ← modifyGet fun s =>
      let c := (s.prepUseC[(⟨n, us⟩ : NLK)]?.getD 0) + 1
      (c, { s with prepUseC := s.prepUseC.insert (⟨n, us⟩ : NLK) c })
    if c == 1 || c == 2 || c == 5 || c == 10 || c == 100 then
      dbgTrace s!"Q {c}" fun _ => pure ()

/-- Task #666 spike: δ through the head-normalised body, where the mode
has `bit` and the spine supplies all the leading λs. -/
def unfoldPrepI (eager : Bool) (lv : Nat) (depth : Nat) (bit : Nat) (e : Expr) :
    CheckCM (Option Expr) := do
  let pm ← prepModeM
  let abstract := prepBase < e.fvarB || (pm &&& 8192 != 0 && e.bvarB > 0)
  -- bit 65536: an abstract normalisation unfolds only `abbrev`-hinted definitions
  if abstract && pm &&& 65536 != 0 && !(match headHintC fe e with | .abbrev => true | _ => false) then
    pure none else
  if abstract && pm &&& 16 != 0 then
    match Expr.getAppFn e with
    | .const n _ => dbgTrace s!"D {repr (headHintC fe e)} {nameStrC n}" fun _ => pure ()
    | _ => pure ()
  -- the literal-computed operations are never unfolded inside an abstract
  -- normalisation, whatever the preparation mode (JIT rule bodies too)
  if abstract && accelHeadC e then return none
  -- bit 536870912: prepare at δ only a hot definition
  let pm ← if pm &&& 536870912 != 0 && (pm &&& bit) != 0 then
      match Expr.getAppFn e with
      | .const n _ =>
        if (← get).hotC.contains n then pure pm
        else
          -- bit 268435456 (diagnostic): a δ left unprepared
          if pm &&& 268435456 != 0 then
            dbgTrace s!"COLD {bit} {nameStrC n} {abstract}" fun _ => pure ()
          pure (pm - bit)
      | _ => pure (pm - bit)
    else pure pm
  if pm &&& bit == 0 then
    -- bit 32768: the lazy-δ sites substitute the raw body directly
    if bit == 4 && pm &&& 32768 != 0 then
      match Expr.getAppFn e with
      | .const n us =>
        match fe.find? n with
        | some (.defnInfo cv _ _) =>
          if us.length = cv.levelParams.length then do
            let v ← constValAtM fe n n us
            let args := getAppArgsArr e
            let k := lamCountC v
            if k ≤ args.size then
              pure (some (mkAppRange (instRevRangeO (Expr.lamBody k v) args 0 k) args k args.size))
            else unfoldDefinitionI fe e
          else pure none
        | _ => pure none
      | _ => pure none
    else unfoldDefinitionI fe e else
  if abstract && accelHeadC e then pure none else
  match Expr.getAppFn e with
  | .const n us =>
    match fe.find? n with
    | some (.defnInfo cv _ _) =>
      if us.length = cv.levelParams.length then do
        let args := getAppArgsArr e
        if pm &&& 16384 != 0 then
          let useF := fun (r : Nat × Nat × Expr) =>
            let (k, base, w) := r
            mkAppRange (Expr.replaceFVarsC (fun i => if base ≤ i ∧ i < base + k then args[i - base]? else none) w)
              args k args.size
          match (← get).prepF[(⟨n, us⟩ : NLK)]? with
          | some r =>
            if r.1 ≤ args.size then do countUseM pm n us; return some (useF r)
            else return (← unfoldDefinitionI fe e)
          | none =>
            let v ← constValAtM fe n n us
            if lamCountC v ≤ args.size then do
              countUseM pm n us
              let r ← prepBodyF eager lv depth n us v
              return some (useF r)
            else return (← unfoldDefinitionI fe e)
        let useD := fun (r : Nat × Expr × Expr) => do
          let (k, lam, body) := r
          -- bit 4194304: the demand of the spine's extra arguments
          let e := args.size - k
          let body ← if pm &&& 4194304 != 0 && e > 0 && (match body with | .lam .. => true | _ => false) then
              match (← get).prepAppC[((⟨n, us⟩ : NLK), e)]? with
              | some b => pure b
              | none => do
                let (doms, _) := lamDomsC k lam #[]
                let b ← underLamsI eager lv depth (pm &&& 32 != 0) e doms body
                modify fun s => { s with prepAppC := s.prepAppC.insert ((⟨n, us⟩ : NLK), e) b }
                pure b
            else pure body
          if pm &&& 512 != 0 then pure (mkAppRange (withLamBodyC k lam body) args 0 args.size)
          else pure (mkAppRange (instRevRangeO body args 0 k) args k args.size)
        if pm &&& 8388608 != 0 then
          -- bit 8388608: one body per demand, made directly
          let k ← match (← get).prepKC[(⟨n, us⟩ : NLK)]? with
            | some k => pure k
            | none => do
              let v ← constValAtM fe n n us
              let k := lamCountC v
              modify fun s => { s with prepKC := s.prepKC.insert (⟨n, us⟩ : NLK) k }
              pure k
          if k > args.size then return (← unfoldDefinitionI fe e)
          let dem := if pm &&& 4194304 != 0 then args.size - k else 0
          let r ← match (← get).prepDemC[((⟨n, us⟩ : NLK), dem)]? with
            | some r => pure r
            | none => do
              let had := (← get).prepC.contains (⟨n, us⟩ : NLK)
              let v ← constValAtM fe n n us
              let (k', lam, body) ← prepBodyI eager lv depth n us v
              let body ← if dem > 0 && (match body with | .lam .. => true | _ => false) then do
                  let (doms, _) := lamDomsC k' lam #[]
                  underLamsI eager lv depth (pm &&& 32 != 0) dem doms body
                else pure body
              let r := (k', withLamBodyC k' lam body, body)
              modify fun s => { s with prepDemC := s.prepDemC.insert ((⟨n, us⟩ : NLK), dem) r,
                                       prepC := if had then s.prepC else s.prepC.erase (⟨n, us⟩ : NLK) }
              pure r
          let (k', lam, body) := r
          if pm &&& 512 != 0 then return some (mkAppRange lam args 0 args.size)
          else return some (mkAppRange (instRevRangeO body args 0 k') args k' args.size)
        match (← get).prepC[(⟨n, us⟩ : NLK)]? with
        | some r =>
          if r.1 ≤ args.size then do
            countUseM pm n us
            pure (some (← useD r))
          else unfoldDefinitionI fe e
        | none =>
          let v ← constValAtM fe n n us
          let k := lamCountC v
          if k ≤ args.size then do
            -- bit 262144: prepare on the second unfolding in the declaration
            if pm &&& 262144 != 0 then
              let c ← modifyGet fun s =>
                let c := (s.jitUseC[(⟨n, us⟩ : NLK)]?.getD 0) + 1
                (c, { s with jitUseC := s.jitUseC.insert (⟨n, us⟩ : NLK) c })
              if c < 2 then
                return some (mkAppRange (instRevRangeO (Expr.lamBody k v) args 0 k) args k args.size)
            countUseM pm n us
            let r ← prepBodyI eager lv depth n us v
            pure (some (← useD r))
          else unfoldDefinitionI fe e
      else pure none
    | _ => pure none
  | _ => pure none
termination_by (lv, 25, 0, 0)

/-- Twin of `recEtaTele`. -/
def recEtaTeleI (eager : Bool) (lv : Nat) :
    Nat → Nat → Expr → Expr → CheckCM (Option Expr)
  | 0, depth, f, T => do
    match ← iotaRecAtI eager lv depth f with
    | some e =>
      -- the typing certificate (task #632; see `recEtaTele`)
      if mode.verifiedChecks then do
        let te ← inferI eager lv false depth e
        if ← defeqI eager lv depth te T then pure (some e)
        else pure none
      else pure (some e)
    | none => pure none
  | k + 1, depth, f, T => do
    let w ← whnfI eager lv depth T
    match w with
    | .forallE dom body => do
      let fv ← pure (Expr.fvar depth dom)
      let body' ← inst1M body fv
      match ← recEtaTeleI eager lv k (depth + 1) (.app f fv) body' with
      | some e => do
        let eAbs ← abstract1M e depth
        pure (some (Expr.lam dom eAbs))
      | none => pure none
    | _ => pure none
termination_by k _ _ _ => (lv, 27, k + 2, 0)

/-- Twin of `recEtaCert`. -/
def recEtaCertI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  if !a.ioNeutral then pure false else
  match recEtaPartialC fe b with
  | some k => do
    let tb ← inferI eager lv true depth b
    match ← recEtaTeleI eager lv k depth b tb with
    | some lam => defeqI eager lv depth a lam
    | none => pure false
  | none => pure false
termination_by (lv, 28, 1, 0)

/-- Twin of `stuckIrrel`. -/
def stuckIrrelI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  if ← recEtaCertI eager lv depth a b then pure true
  else if ← recEtaCertI eager lv depth b a then pure true
  else if ← structEtaCertI eager lv depth a b then pure true
  else if ← structEtaCertI eager lv depth b a then pure true
  else if ← structUnitCertI eager lv depth a b then pure true
  else proofIrrelI eager lv depth a b
termination_by (lv, 28, 2, 0)

/-- Peel loop of `whnfAppI`: `t` is the raw (unsubstituted) lambda body
after the binders consumed so far, their arguments the spine range
`args[s:i]` (innermost last), `args[i:]` the spine left.  The body is
substituted once, when peeling stops, straight from the spine
(`instantiateRevRange`: bound variable `j` is `args[i - 1 - j]`, official
`whnf_core`'s `instantiate(binding_body(f), m, args.data() + (num_args -
m))`), and applied to the arguments left over.  The substitution is
not memoised across calls (`instantiateRevRange`, not `instListM`), as
official's `instantiate` keeps no cache across calls: a β redex's
arguments, an ι reduct's above all, rarely repeat, so a memo entry is a
miss and an insert nearly every time (task #572). -/
def betaPeelI (eager : Bool) (lv : Nat) (depth : Nat)
    (t : Expr) (s : Nat) (args : @& Array Expr) (i : Nat) : CheckCM WhnfStep :=
  if _hi : i < args.size then
    match t with
    | .lam _ body =>
        -- Task #342 S0: uniform β (see `whnfAppI`)
        betaPeelI eager lv depth body s args (i + 1)
    | _ => do
      let e' ← pure (instRevRangeO t args s i)
      pure (.cont (mkAppRange e' args i args.size))
  else do
    let e' ← pure (instRevRangeO t args s i)
    pure (.cont e')
termination_by (lv, 29, args.size - i, 0)

/-- Bulk-beta argument loop (task #50): consume the application spine
`args[i:]` against the whnf'd head `v`.  A lambda head enters the peel
loop (first binder inline, which keeps the argument count decreasing);
other heads try iota with one more argument and otherwise accumulate a
stuck application — the per-level `whnfCoreBody` app clauses, with the
chained per-argument `instantiate1` of the beta path replaced by one
bulk substitution per peeled group (`ConLeche/Verify/BetaSpine.lean`
proves the identification).  A fired ι hands the loop its reduct
applied to the rest of the spine (`WhnfStep.cont`, task #342 R2): the
loop, not a nested call, continues with it. -/
def whnfAppI (eager : Bool) (lv : Nat) (depth : Nat)
    (v : Expr) (args : Array Expr) (i : Nat) : CheckCM WhnfStep :=
  if hi : i < args.size then
    match v with
    | .lam _ body =>
        -- Task #342 S0: uniform β, no certificate, at every λ
        betaPeelI eager lv depth body i args (i + 1)
    | _ => do
      let fa ← pure (Expr.app v args[i])
      -- the ι step is tried only where it can fire: a stored recursor
      -- at its own number of levels, applied to exactly `mI + 1`
      -- arguments
      match Expr.getAppFn fa with
      | .const c us =>
        match fe.find? c with
        | some (.recInfo cv mI rP isK rules) =>
          if iotaNumArgs fa 0 = mI + 1 ∧ us.length = cv.levelParams.length then do
            let faArgs := getAppArgsArr fa
            match ← (do match ← jitIotaI eager lv depth c us cv mI rP isK rules faArgs fa with
                        | some r => pure (some r)
                        | none => iotaRecI eager lv depth c us cv mI rP isK rules faArgs (appFnNC (mI + 1 - rP) fa)) with
            | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
            | none => whnfAppI eager lv depth fa args (i + 1)
          else whnfAppI eager lv depth fa args (i + 1)
        | none =>
          match specId? c with
          | some j => do
            match ← specIotaI eager lv depth j (getAppArgsArr fa) with
            | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
            | none => whnfAppI eager lv depth fa args (i + 1)
          | none => whnfAppI eager lv depth fa args (i + 1)
        | _ => whnfAppI eager lv depth fa args (i + 1)
      | _ => whnfAppI eager lv depth fa args (i + 1)
  else pure (.done v)
termination_by (lv, 30, args.size - i, 0)

/-- A spine `e` whose head `h` is its own head normal form and not a
lambda (official `whnf_core`'s `f == f0` arm,
`src/kernel/type_checker.cpp:525-536`): the ι step, tried once, at the
one prefix where it can fire (a stored recursor at its own number of
levels: the prefix of `mI + 1` arguments), on the spine's argument array,
and otherwise the input itself, with nothing rebuilt.  The recursor's
record is looked up here, once, and handed to the ι step. -/
def whnfStuckI (eager : Bool) (lv : Nat) (depth : Nat) (h e : Expr) :
    CheckCM WhnfStep := do
  match h with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP isK rules) =>
      if us.length = cv.levelParams.length ∧ mI + 1 ≤ iotaNumArgs e 0 then do
        let args ← pure (getAppArgsArr e)
        match ← (do match ← jitIotaI eager lv depth c us cv mI rP isK rules args (appFnNC (args.size - (mI + 1)) e) with
                    | some r => pure (some r)
                    | none => iotaRecI eager lv depth c us cv mI rP isK rules args (appFnNC (args.size - rP) e)) with
        | some e'' => pure (.cont (mkAppRange e'' args (mI + 1) args.size))
        | none => pure (.done e)
      else pure (.done e)
    | none =>
      match specId? c with
      | some i => do
        match ← specIotaI eager lv depth i (getAppArgsArr e) with
        | some e'' => pure (.cont e'')
        | none => pure (.done e)
      | none => pure (.done e)
    | _ => pure (.done e)
  | _ => pure (.done e)
termination_by (lv, 30, 0, 0)

/-- One head-normalization step of `whnfCoreBody` (beta, iota,
projection), returning the head normal form or the term to continue
with; `cheap` is the official `cheap_proj` flag (see `whnfCoreBody`).
Only the spine head's normalization stays a knot call (genuine
nesting, bounded by the term's depth); every *reduction* step is
iteration, so a chain does not charge the shared recursion-depth
budget per step (task #106: a `Nat.brecOn` grind would exhaust `checkFuel`).
`whnfCoreLoopI` continues with the step's result by a tail call; it
passes the term's spine head `h` (`Expr.getAppFn e`), which it computes
once per step for its memo policy as well. -/
def whnfCoreStepI (eager : Bool) (lv : Nat) (cheap : Bool) (depth : Nat)
    (h e : Expr) : CheckCM WhnfStep := do
    match e with
    | .sort _ | .fvar .. | .forallE ..
    | .lam .. | .const .. | .lit _ => pure (.done e)
    | .app _ _ => do
      -- `h` is the spine head, computed by the loop
      -- a head that is its own head normal form: the spine is stuck but
      -- for ι, and is answered by itself
      if isStuckHeadC h then whnfStuckI eager lv depth h e
      else do
        -- Bulk beta (task #50): normalize the spine head once and run
        -- the argument loop over the whole spine, batching consecutive
        -- lambda binders into one substitution.
        let args ← pure (getAppArgsArr e)
        -- task #666 spike, bit 67108864: a projection head that folds
        -- keeps its spine (the firing sees the whole demand)
        let folded ← if (← prepModeM) &&& 67108864 != 0 then
            match h with
            | .proj sn i pe => fuseProjM sn i pe
            | _ => pure none
          else pure none
        match folded with
        | some f => pure (.cont (Expr.mkAppN f args.toList))
        | none =>
        let v ← whnfCoreI eager lv cheap depth h
        whnfAppI eager lv depth v args 0
    | .proj sn i pe => do
      -- task #666 spike, bit 67108864: a projection of a specialised
      -- recursor applied exactly is its projected recursor (fold at
      -- demand)
      if (← prepModeM) &&& 67108864 != 0 then
        if let some f ← fuseProjM sn i pe then return .cont f
      -- the scrutinee by `whnf`, or by the cheap `whnfCore` in the
      -- cheap mode; stuck: the input itself, scrutinee as it was (see
      -- `whnfCoreBody`)
      let c ← if cheap then whnfCoreI eager lv true depth pe else whnfI eager lv depth pe
      match reduceProjCoreF fe mode.verifiedChecks sn i c with
      | some m' => pure (.cont m')
      | none =>
        -- task #666 spike, bit 2097152: in an abstract normalisation a
        -- stuck projection keeps its normalised structure
        if (← prepModeM) &&& 2097152 != 0 && (e.bvarB > 0 || prepBase < e.fvarB) then
          pure (.done (.proj sn i c))
        else pure (.done e)
    | .letE _ v b => do
      -- Task #342 S0: ζ, Lean's way (lets are stored as Lean stores them)
      if v.bvarB > 0 then pure (.done e) else pure (.cont (inst1O b v))
    | .bvar _ => pure (.done e)
termination_by (lv, 31, 0, 0)

/-- Iterate `whnfCoreStepI` on its own step budget, with official
`whnf_core`'s memo policy (`src/kernel/type_checker.cpp`, `whnf_core`).
Official recurses: every call on a term that is not easy looks the term
up, and after the recursive call on its reduct returns, stores the
answer for the β, projection, ζ and head-reduced arms, but not for the
ι and stuck arms (`f == f0`), and only when not in a cheap mode.  The
loop follows it iteratively: every step looks its term up
(`whnfCoreKeyC`: a term no arm stores is not looked up), a hit ends the
chain, and the keys of the steps taken so far (`pend`) wait for the
chain's answer, stored at its end (`storeChainI`).  The continuation
is a self tail call, compiled to a jump (task #342 R2): a reduction
chain of any length runs in constant native stack, and a
non-terminating one runs until the external timeout.

**The cheap mode.**  Official has one memo, read in both modes and
written only by the full one; a cheap query can so be answered by a
full answer, which the cheap specification need not compute (a
projection whose scrutinee needs δ).  Here the cheap mode reads its
own memo, `whnfCoreCheapC`, and stores nothing, as official; the full
mode writes there the keys whose chain from the key on takes no step
the two modes take differently (`whnfCoreCheapSafeC`; `pendC`, emptied
at any other step and at a hit). -/
def whnfCoreLoopI (eager : Bool) (lv : Nat) (cheap : Bool) (depth : Nat) :
    Nat → List Expr → List Expr → Expr → CheckCM Expr
  | 0, _, _, _ => throw (.internal "fuel exhausted: whnfCore loop")
  | n + 1, pend, pendC, e => do
    if whnfCoreEasy e then
      storeChainI cheap pend pendC e
      pure e
    else
      let h := Expr.getAppFn e
      let key := whnfCoreKeyC h e && (n + 1 == whnfCoreLoopFuel || (← prepModeM) &&& 1024 == 0)
      match ← (if key then whnfCoreLookupI cheap e else pure none) with
      | some r =>
        storeChainI cheap pend [] r
        pure r
      | none =>
        let safe := whnfCoreCheapSafeC h e
        match ← whnfCoreStepI eager lv cheap depth h e with
        | .done v =>
          let st := !cheap && whnfCoreStoresDone key e v
          storeChainI cheap (pushKey st e pend) (pushCheapKey safe st e pendC) v
          pure v
        | .cont e' =>
          let st := !cheap && key
          whnfCoreLoopI eager lv cheap depth n (pushKey st e pend) (pushCheapKey safe st e pendC) e'
termination_by n _ _ _ => (lv, 32, n, 0)

/-- Twin of `whnfCoreBody`: the head-normalization loop at its own step
budget, with no key pending. -/
def whnfCoreBodyI (eager : Bool) (lv : Nat) : Bool → Nat → Expr → CheckCM Expr :=
  fun cheap depth e => whnfCoreLoopI eager lv cheap depth whnfCoreLoopFuel [] [] e
termination_by (lv, 33, 0, 0)

/-- Twin of `defeqArg`: an `eagerReduce _ _` argument's type is
compared in the eager tower. -/
def defeqArgI (eager : Bool) (lv : Nat) (depth : Nat) (a ta ty : Expr) : CheckCM Bool :=
  if Expr.isEagerReduce a then defeqEI eager lv depth ta ty else defeqI eager lv depth ta ty
termination_by (lv, 34, 0, 0)

/-- Application-inference spine loop (task #50): walk the raw
Π-telescope against the arguments with deferred substitution — each
argument's certificate substitutes only its *domain*; the codomain is
substituted once per peeled group.  A non-syntactic telescope step
substitutes and normalizes, exactly like the chained `inferBody`
recursion (`ConLeche/Verify/BetaSpine.lean` proves the
identification). -/
def inferSpineI (eager : Bool) (lv : Nat) (io : Bool) (depth : Nat) :
    Expr → Array Expr → List Expr → CheckCM Expr
  | ty, acc, [] => instListRevM ty acc
  | ty, acc, a :: rest => do
    match ty with
    | .forallE dom body => do
      -- the per-argument check, unconditional at the full grade, as
      -- in the spec body `inferBody`
      let dom' ← instListRevM dom acc
      let ta ← inferI eager lv io depth a
      unless ← defeqArgI eager lv depth a ta dom' do
        dbgTrace s!"MISMATCH1 arg={ppS a}\n  has type {ppS ta}\n  expected {ppS dom'}" fun _ => pure ()
        throw (.invalid "application type mismatch")
      inferSpineI eager lv io depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevM ty acc
      let w ← whnfI eager lv depth ty'
      match w with
      | .forallE dom body => do
        let ta ← inferI eager lv io depth a
        unless ← defeqArgI eager lv depth a ta dom do
          dbgTrace s!"MISMATCH2" fun _ => pure ()
          let ta' ← (deepUnspecGo fe ta).run' {}
          let dom' ← (deepUnspecGo fe dom).run' {}
          let ok ← defeqArgI eager lv depth a ta' dom'
          dbgTrace s!"RETRY after deep unspec: {ok}; changed {!(ta' == ta)} {!(dom' == dom)}" fun _ => pure ()
          throw (.invalid "application type mismatch")
        inferSpineI eager lv io depth body #[a] rest
      | _ => throw (.invalid "function expected")
termination_by _ _ args => (lv, 35, args.length, 0)

/-- **The io-grade spine walk**: `inferBodyIO`'s app clause
(`ConLeche/Kernel/Core.lean`) in the bulk telescope form — official's
`infer_only`: the function's type is walked through the arguments with
no argument inference and no domain comparison (task #342).  A
syntactic `.forallE` is its own whnf; anything else is instantiated and
whnf'd before the next step. -/
def inferSpineIOI (eager : Bool) (lv : Nat) (depth : Nat) :
    Expr → Array Expr → List Expr → CheckCM Expr
  | ty, acc, [] => instListRevM ty acc
  | ty, acc, a :: rest => do
    match ty with
    | .forallE _ body => do
      inferSpineIOI eager lv depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevM ty acc
      let w ← whnfI eager lv depth ty'
      match w with
      | .forallE _ body => do
        inferSpineIOI eager lv depth body #[a] rest
      | _ => throw (.invalid "function expected")
termination_by _ _ args => (lv, 36, args.length, 0)

/-- Twin of `whnfLoop`, each step `whnfStep`'s: the continuation of a
step is the loop's own tail call, which the compiler turns into a jump,
so a δ chain of any length runs in constant native stack (task #342 R2:
a non-terminating δ chain — Coquand's paradox — runs until the external
timeout instead of overflowing the stack). -/
def whnfLoopI (eager : Bool) (lv : Nat) (depth : Nat) :
    Nat → Expr → CheckCM Expr
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    let e₁ ← whnfCoreI eager lv false depth e
    match ← reduceNatI eager lv depth e₁ with
    -- a computed literal is the answer (official `whnf`: `if (auto v =
    -- reduce_nat(t)) return *v;`); a `Bool` constructor goes on (see
    -- `whnfStep`)
    | some e₂ => if e₂.isLit then pure e₂ else whnfLoopI eager lv depth n e₂
    | none =>
      match ← unfoldPrepI eager lv depth 1 e₁ with
      | some e₂ => whnfLoopI eager lv depth n e₂
      | none => pure e₁
termination_by n _ => (lv, 37, n, 0)

/-- Twin of `whnfBody`. -/
def whnfBodyI (eager : Bool) (lv : Nat) : Nat → Expr → CheckCM Expr :=
  fun depth e => whnfLoopI eager lv depth whnfLoopFuel e
termination_by (lv, 38, 0, 0)

/-- Twin of `ensureSort` (returns the level; no readback needed). -/
def ensureSortI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) : CheckCM Level := do
  let w ← whnfI eager lv depth e
  match w with
  | .sort u => pure u
  | _ => throw (.invalid "expected a sort")
termination_by (lv, 39, 0, 0)

/-- Twin of `checkGuardRows`. -/
def checkGuardRowsI (eager : Bool) (lv : Nat) (guardSort : Level) :
    List (Nat × Expr) → CheckCM Unit
  | [] => pure ()
  | (d, dom) :: rest => do
    let t ← inferI eager lv true d dom
    let w ← whnfI eager lv d t
    match w with
    | .sort u =>
      unless Level.zeroWhereZero guardSort u do
        throw (.invalid "projection from a propositional structure must be a proposition")
      checkGuardRowsI eager lv guardSort rest
    | _ => throw (.invalid "expected a sort")
termination_by rows => (lv, 40, rows.length, 0)

/-- Twin of `projGuardSort`. -/
def projGuardSortI (eager : Bool) (lv : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM (Option Level) :=
  match formerResSort cvT.type with
  | some s => pure (if s.isAlwaysZero then some .zero else none)
  | none => do
    let ty ← instLevelParamsM cvT.levelParams us cvT.type
    let o ← formerSortLoopI eager lv 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => pure (if (Level.zeronessOf s).isNever then none else some s)
    | none => throw (.invalid "projection from a structure whose type reaches no sort")
termination_by (lv, 41, 0, 0)

/-- The rows of a projection's guard, against the sort they answer to. -/
def checkProjRowsI (eager : Bool) (lv : Nat) (entry : ProjEntry)
    (us : List Level) (guardSort : Level) : CheckCM Unit :=
  match fe.find? entry.ctor with
  | some _ => do
    let cty ← constTyAtM fe entry.ctor entry.ctor us
    match projGuardRowsC entry.numParams entry.idx cty with
    | some rows => checkGuardRowsI eager lv guardSort rows
    | none =>
      throw (.invalid "projection from a propositional structure must be a proposition")
  | none =>
    throw (.invalid "projection from a propositional structure must be a proposition")
termination_by (lv, 42, 0, 0)

/-- Twin of `checkProjGuard`: the constructor's type at the use's levels
through the per-declaration memo (`constTyAtM`), then its rows
(`projGuardRowsC`: the parameters opened in one pass, the field
telescope read before it is rebuilt). -/
def checkProjGuardI (eager : Bool) (lv : Nat) (entry : ProjEntry)
    (us : List Level) : CheckCM Unit := do
  match fe.find? entry.structName with
  | some (.indInfo cvT caps) => do
    let b? ← projGuardSortI eager lv cvT caps us
    match b? with
    | none => pure ()
    | some guardSort => checkProjRowsI eager lv entry us guardSort
  | _ => throw (.invalid "projection from a propositional structure must be a proposition")

/- ### Binder-telescope loops (task #72)

The official-kernel discipline (lean4lean's `inferLambda`/`inferForall`
loops): peel a whole binder telescope accumulating opened free
variables, substituting only each binder's *domain* on the way in
(domains are small; `instListM` against the accumulator), infer the
leaf once on the bulk-opened body, then rebuild with one
`abstractRange` per domain and one over the leaf.  Each loop replays
exactly the per-binder checks of the chained recursion, in order; the
value-level identification with the chained spec bodies is
`ConLeche/Verify/BinderLoop.lean` (`Verify/Cached/BinderLoopC.lean` relates the loops to
their pure mirrors, and `_sound` theorems reproduce a mirror run
in the original one-binder-at-a-time body at some fuel).
The peel fuel is semantically transparent: on exhaustion the leaf phase hands
the residual binder chain back to the knot, which is exactly the
chained spec's next step. -/
termination_by (lv, 43, 0, 0)

/-- Leaf phase of `inferLamsI`: bulk-open the residual body, infer it,
then rebuild outward.

Task #152: at the verified modes the chain's body type is
sort-checked here — the spec's codomain check (`inferBody`'s `.lam`
clause), which fires at the innermost binder of a λ-chain, i.e.
exactly when the peel stops on a non-λ residual.  The guard is the
same one the spec uses, on the same term. -/
def inferLamsLeafI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) (t : Expr) (k : Nat)
    (fvs : Array Expr) (stk : List Expr) : CheckCM Expr := do
  let ob ← instListRevM t fvs
  let bt ← inferI eager lv io (d + k) ob
  let cur ← abstractRangeM bt d k
  inferLamsOutI d stk (k - 1) cur
termination_by (lv, 44, 0, 0)

/-- λ-telescope inference loop (task #72; used by `inferBodyI`'s and
`inferBodyIOI`'s lam cases): peel the raw λ-chain, checking each opened
domain to be a type on the way in.  `k` counts the opened binders
(`≥ 1`: the caller peels the first binder inline), `fvs` their free
variables innermost-first. -/
def inferLamsI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) :
    Nat → Expr → Nat → Array Expr → List Expr → CheckCM Expr
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .lam ty body => do
      let tyo ← instListRevM ty fvs
      let tty ← inferI eager lv io (d + k) tyo
      let wtty ← whnfI eager lv (d + k) tty
      match wtty with
      | .sort _ => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferLamsI eager lv io d fuel body (k + 1) (fvs.push fv)
          (tyo :: stk)
      | _ => throw (.invalid "expected a sort")
    | _ => inferLamsLeafI eager lv io d t k fvs stk
  | 0, t, k, fvs, stk => inferLamsLeafI eager lv io d t k fvs stk
termination_by f _ _ _ _ => (lv, 45, f, 0)

/-- Leaf phase of `inferPisI`: bulk-open the residual body, infer its
sort, then fold the domain sorts outward. -/
def inferPisLeafI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) (t : Expr) (k : Nat)
    (fvs : Array Expr) (stk : List Level) : CheckCM Expr := do
  let ob ← instListRevM t fvs
  let bt ← inferI eager lv io (d + k) ob
  let wbt ← whnfI eager lv (d + k) bt
  match wbt with
  | .sort v => do
    let iv ← inferPisOutI stk v
    pure (Expr.sort iv)
  | _ => throw (.invalid "expected a sort")
termination_by (lv, 46, 0, 0)

/-- ∀-telescope inference loop (task #100 stage 6: the `∀`-rule infers
its codomain sort): peel the raw
∀-chain, checking each opened domain to be a type on the way in and
accumulating its sort, infer the bulk-opened leaf's sort once, and
fold `imax` outward. -/
def inferPisI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) :
    Nat → Expr → Nat → Array Expr → List Level →
      CheckCM Expr
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .forallE ty body => do
      let tyo ← instListRevM ty fvs
      let tty ← inferI eager lv io (d + k) tyo
      let wtty ← whnfI eager lv (d + k) tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferPisI eager lv io d fuel body (k + 1) (fvs.push fv)
          (u :: stk)
      | _ => throw (.invalid "expected a sort")
    | _ => inferPisLeafI eager lv io d t k fvs stk
  | 0, t, k, fvs, stk => inferPisLeafI eager lv io d t k fvs stk
termination_by f _ _ _ _ => (lv, 47, f, 0)

/-- Twin of `inferBody`. -/
def inferBodyI (eager : Bool) (lv : Nat) (io : Bool) : Nat → Expr → CheckCM Expr :=
  fun depth e => do
    match e with
    | .sort u => do
      let su ← pure (.succ u)
      pure (Expr.sort su)
    | .fvar idx ty =>
      if idx < depth then pure ty
      else throw (.invalid "free variable out of scope")
    | .const n us => do
      let nm ← pure n
      match fe.find? nm with
      | none =>
        match specId? nm with
        | some i =>
          match (← get).specs[i]? with
          | some sr =>
            if sr.tyMade then pure sr.ty else
            match sr.projOf, (← get).specs[sr.projOf.map (·.1) |>.getD 0]? with
            | some (base, sn, j), some srb => do
              let m := srb.k + (srb.mI - srb.rP) + 1
              let d := prepDepth depth
              match openPisAtFvarsC m srb.ty d with
              | some (fvs, _) =>
                let t ← inferI eager lv false (d + m) (.proj sn j (Expr.mkAppN (.const (specName base) []) fvs))
                let doms := fvs.map fun fv => match fv with | .fvar _ ty => ty | _ => fv
                let ty := Expr.closeTelescopeC doms d t
                modify fun st => { st with specs := st.specs.set! i { sr with ty, tyMade := true } }
                pure ty
              | none => throw (.internal "projected recursor: no telescope")
            | _, _ => throw (unknownConstError nm)
          | none => throw (unknownConstError nm)
        | none => throw (unknownConstError nm)
      | some ci =>
        let cv := ci.toConstantVal
        unless us.length = cv.levelParams.length do
          throw (.invalid s!"incorrect number of universe levels for {nm}")
        constTyAtM fe n nm us
    | .lit (.natVal n) => do
      if fe.natLit then do
        -- a numeral entering the checker is bounded by `maxNatSize` too
        -- (official `infer_lit`)
        let maxNatSize ← maxNatSizeM
        if natSizeBytes n > maxNatSize then throw natNumeralTooBig
        let ni ← pure natName
        pure (Expr.const ni [])
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) => do
      if fe.strLit && strTableOkF fe then do
        let si ← pure stringName
        pure (Expr.const si [])
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .lit (.byteArrayVal _) => do
      if byteLitStoredBy fe.find? && byteTableOkF fe then do
        let bi ← pure byteArrayName
        pure (Expr.const bi [])
      else throw (.notImplemented
        "byte array literals before the ByteArray support declarations, or with a ByteArray \
          that is not the structure ByteArray.mk (data : Array UInt8)")
    | .forallE ty body => do
      -- Binder-telescope loop (task #72 discipline; the codomain sort
      -- is inferred).
      let tty ← inferI eager lv io depth ty
      let wtty ← whnfI eager lv depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelM
        inferPisI eager lv io depth fuel body 1 #[fv] [u]
      | _ => throw (.invalid "expected a sort")
    | .lam ty body => do
      let tty ← inferI eager lv io depth ty
      let wtty ← whnfI eager lv depth tty
      match wtty with
      | .sort _ => do
        -- Binder-telescope loop (task #72): peel the whole λ-chain,
        -- open in bulk, rebuild with `abstractRange`.
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelM
        inferLamsI eager lv io depth fuel body 1 #[fv] [ty]
      | _ => throw (.invalid "expected a sort")
    | .app _ _ => do
      -- Bulk telescope consumption (task #50): infer the spine head
      -- once and walk its Π-telescope against the whole spine.
      let h ← pure (Expr.getAppFn e)
      let args ← pure (Expr.getAppArgsC e)
      let tf ← inferI eager lv io depth h
      inferSpineI eager lv io depth tf #[] args
    | .proj sn i pe => do
      let tpe ← inferI eager lv io depth pe
      let te ← whnfI eager lv depth tpe
      match Expr.getAppFn te with
      | .const T us => do
        let Tn ← pure T
        match fe.findProj? Tn i with
        | some entry => do
          let targs ← pure (Expr.getAppArgsC te)
          -- the node names the subject type's head, at its arity
          -- (official `infer_proj`)
          unless T = sn do
            throw (.invalid "invalid projection: the node names another structure")
          unless targs.length = entry.numParams do
            throw (.invalid "projection parameter mismatch")
          if us.length = entry.levelParams.length then do
            -- the official `infer_proj` restriction, as in the spec body
            checkProjGuardI eager lv entry us
            -- the body at the arguments and the subject, as in the
            -- spec body (task #175 S1) — through the memoized,
            -- sharing-preserving `Expr` instantiations
            -- (`ProjEntry.typeAtI`; the spec's `typeAt` is a tree walk
            -- that copied the subject and the parameters — the affine
            -- frontier's out-of-memory, DESIGN.md "The affine frontier")
            pure (entry.typeAtI us targs pe)
          else throw (.notImplemented "projection without a native entry")
        | none =>
          throw (projMissError fe.find? (fe.findTable? Tn).isSome Tn sn i
            (Expr.getAppArgsC te).length)
      | _ => throw (.invalid "invalid projection: not a structure-like type, or no such field")
    | .letE ty v b => do
      -- official `infer_let`: the `let`'s type is a type, the value's
      -- type matches it, then the body with the value substituted —
      -- the ζ reduct, as Lean's kernel infers it
      let tty ← inferI eager lv io depth ty
      let _ ← ensureSortI eager lv depth tty
      let tv ← inferI eager lv io depth v
      unless ← defeqI eager lv depth tv ty do
        throw (.invalid "let value type mismatch")
      let ob ← inst1M b v
      inferI eager lv io depth ob
    | .bvar _ =>
      throw (.notImplemented "inferType beyond the supported fragment")
termination_by (lv, 48, 0, 0)

/-- **The io-grade inference body** (task #172 B4): `inferBodyI` with
the application, ∀, λ and `let` clauses changed — the spine walk is
`inferSpineIOI` (no argument check), the binder clauses are chained
(the λ's runs no domain-sort check) and the `let` clause checks
neither the type nor the value, as `inferBodyIO` does.  Every other
view dispatches to `inferBodyI`'s own clause.
Recursion grade: every inference here is the io entry point one level
down (`inferI … true`), and the clauses it shares with `inferBodyI` run
there at `io := true` — the grade propagates exactly as official's
`infer_only` does. -/
def inferBodyIOI (eager : Bool) (lv : Nat) : Nat → Expr → CheckCM Expr :=
  fun depth e => do
    match e with
    | .app _ _ => do
      let h ← pure (Expr.getAppFn e)
      let args ← pure (Expr.getAppArgsC e)
      let tf ← inferI eager lv true depth h
      inferSpineIOI eager lv depth tf #[] args
    | .forallE ty body => do
      -- the pure io ∀ clause, **chained** (deliberately not the
      -- task-#72 telescope loop: the loops are the front door's
      -- optimization, and looping the io lane would owe the whole
      -- loop-identification walk family a second, io-graded instance
      -- for a lane whose subjects are internal re-inferences —
      -- recorded in the B4 seal as a measured-need follow-up)
      let tty ← inferI eager lv true depth ty
      let wtty ← whnfI eager lv depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let ob ← inst1M body fv
        let bt ← inferI eager lv true (depth + 1) ob
        let v ← ensureSortI eager lv (depth + 1) bt
        let iu ← pure (.imax u v)
        pure (Expr.sort iu)
      | _ => throw (.invalid "expected a sort")
    | .lam ty body => do
      -- the pure io λ clause, chained; no domain-sort run (task #168
      -- stage 2, as in the spec)
      let fv ← pure (Expr.fvar depth ty)
      let ob ← inst1M body fv
      let bt ← inferI eager lv true (depth + 1) ob
      let bAbs ← abstract1M bt depth
      pure (Expr.forallE ty bAbs)
    | .letE _ v b => do
      -- official `infer_let` at `infer_only`: the body at its value,
      -- no check of the type or the value (task #342 R-C)
      let ob ← inst1M b v
      inferI eager lv true depth ob
    | _ => inferBodyI eager lv true depth e
termination_by (lv, 49, 0, 0)

/-- Twin of `defeqBindersInner`. -/
def defeqBindersInnerI (eager : Bool) (lv : Nat) (lam : Bool) (depth : Nat) (b₁ b₂ : Expr) :
    CheckCM Bool := do
  unless ← defeqI eager lv (depth + 1) b₁ b₂ do return false
  if lam && mode.verifiedChecks then do
    let t₁ ← inferI eager lv false (depth + 1) b₁
    let t₂ ← inferI eager lv false (depth + 1) b₂
    unless ← defeqI eager lv (depth + 1) t₁ t₂ do return false
  pure true
termination_by (lv, 51, 0, 0)

/-- Twin of `defeqDomain`. -/
def defeqDomainI (eager : Bool) (lv : Nat) (depth : Nat) (fvs : Array Expr) (ty₁ ty₂ dom₂ : Expr) :
    CheckCM Bool :=
  if ty₁ == ty₂ then pure true else do
    let dom₁ ← instListRevM ty₁ fvs
    defeqI eager lv depth dom₁ dom₂
termination_by (lv, 52, 0, 0)

/-- Twin of `defeqBinders`: the variables so far are an `Array`,
outermost first (the spec's list reversed), so that each opening is
one `instantiateRev` walk over it. -/
def defeqBindersI (eager : Bool) (lv : Nat) (lam : Bool) :
    Nat → Nat → Array Expr → Expr → Expr → Expr → Expr → CheckCM Bool
  | fuel, depth, fvs, ty₁, body₁, ty₂, body₂ => do
    let dom₂ ← instListRevM ty₂ fvs
    unless ← defeqDomainI eager lv depth fvs ty₁ ty₂ dom₂ do return false
    let fvs' ← pure (fvs.push (Expr.fvar depth dom₂))
    match fuel, Expr.binderPair? lam body₁ body₂ with
    | fuel + 1, some (ty₁', body₁', ty₂', body₂') =>
      defeqBindersI eager lv lam fuel (depth + 1) fvs' ty₁' body₁' ty₂' body₂'
    | _, _ => do
      let b₁ ← instListRevM body₁ fvs'
      let b₂ ← instListRevM body₂ fvs'
      defeqBindersInnerI eager lv lam depth b₁ b₂
termination_by f _ _ _ _ _ _ => (lv, 53, f, 0)

/-- Twin of `quickDefEq`. -/
def quickDefEqI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM (Option Bool) :=
  if a == b then pure (some true) else
  match a, b with
  | .sort u, .sort v => do
    let ok ← liftFueled "level comparison" (← isEquivLM u v)
    pure (some ok)
  | .lit l₁, .lit l₂ => pure (some (l₁ == l₂))
  | .forallE ty₁ body₁, .forallE ty₂ body₂ => do
    let ok ← defeqBindersI eager lv false bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | .lam ty₁ body₁, .lam ty₂ body₂ => do
    let ok ← defeqBindersI eager lv true bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | _, _ => pure none
termination_by (lv, 54, 0, 0)

/-- Twin of `defeqOffset`. -/
def defeqOffsetI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM (Option Bool) :=
  if a.isNatZero && b.isNatZero then pure (some true) else
  if a.isLit && b.isLit then pure none else
  match a.natPred?, b.natPred? with
  | some x, some y => do
    let ok ← defeqI eager lv depth x y
    pure (some ok)
  | _, _ => pure none
termination_by (lv, 55, 0, 0)

/-- Twin of `tryUnfoldProjApp`. -/
def tryUnfoldProjAppI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM (Option Expr) :=
  if Expr.headIsProj e then do
    let e' ← whnfCoreI eager lv false depth e
    if e' == e then pure none else pure (some e')
  else pure none
termination_by (lv, 56, 0, 0)

/-- Twin of `deltaQuick`. -/
def deltaQuickI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) : CheckCM DeltaStep := do
  match ← quickDefEqI eager lv depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)
termination_by (lv, 57, 0, 0)

/-- Twin of `lazyDeltaStep`. -/
def lazyDeltaStepI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM DeltaStep := do
  match ← pure (unfoldableHeadC fe a), ← pure (unfoldableHeadC fe b) with
  | false, false => pure .unknown
  | true, false =>
    match ← pure (strOfListExpandF fe b a) with
    | some b₂ => deltaQuickI eager lv depth a b₂
    | none =>
    match ← tryUnfoldProjAppI eager lv depth b with
    | some b₂ => deltaQuickI eager lv depth a b₂
    | none =>
      match ← unfoldPrepI eager lv depth 4 a with
      | some a₂ => do
        let a₃ ← whnfCoreI eager lv true depth a₂
        deltaQuickI eager lv depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← pure (strOfListExpandF fe a b) with
    | some a₂ => deltaQuickI eager lv depth a₂ b
    | none =>
    match ← tryUnfoldProjAppI eager lv depth a with
    | some a₂ => deltaQuickI eager lv depth a₂ b
    | none =>
      match ← unfoldPrepI eager lv depth 4 b with
      | some b₂ => do
        let b₃ ← whnfCoreI eager lv true depth b₂
        deltaQuickI eager lv depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← pure (headHintC fe a)
    let hb ← pure (headHintC fe b)
    if ReducibilityHint.lt hb ha then
      match ← unfoldPrepI eager lv depth 4 a with
      | some a₂ => do
        let a₃ ← whnfCoreI eager lv true depth a₂
        deltaQuickI eager lv depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldPrepI eager lv depth 4 b with
      | some b₂ => do
        let b₃ ← whnfCoreI eager lv true depth b₂
        deltaQuickI eager lv depth a b₃
      | none => pure .unknown
    else if ← (if ReducibilityHint.sameRegular ha hb &&
        (← pure (sameConstHeadsC a b)) then
        defeqSpineI eager lv depth a b else pure false) then pure .eq
    else
      match ← unfoldPrepI eager lv depth 4 a, ← unfoldPrepI eager lv depth 4 b with
      | some a₂, some b₂ => do
        let a₃ ← whnfCoreI eager lv true depth a₂
        let b₃ ← whnfCoreI eager lv true depth b₂
        deltaQuickI eager lv depth a₃ b₃
      | _, _ => pure .unknown
termination_by (lv, 58, 0, 0)

/-- Twin of `lazyDeltaReduction`. -/
def lazyDeltaReductionI (eager : Bool) (lv : Nat) (depth : Nat) :
    Nat → Expr → Expr → CheckCM LazyRes
  | 0, _, _ => throw (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b => do
    match ← defeqOffsetI eager lv depth a b with
    | some v => pure (.verdict v)
    | none =>
    -- the eager flag (task #353) folds with free variables present
    let fold ← pure (eager || (!Expr.hasFvar a && !Expr.hasFvar b))
    match ← (if fold then reduceNatI eager lv depth a else pure none) with
    | some a₂ => do
      let v ← defeqI eager lv depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatI eager lv depth b else pure none) with
    | some b₂ => do
      let v ← defeqI eager lv depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStepI eager lv depth a b with
    | .cont a' b' => lazyDeltaReductionI eager lv depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)
termination_by n _ _ => (lv, 59, n, 0)

/-- Twin of `lazyDeltaProjReduction`. -/
def lazyDeltaProjReductionI (eager : Bool) (lv : Nat) (depth : Nat)
    (sn : Name) (i : Nat) : Nat → Expr → Expr → CheckCM Bool
  | 0, _, _ => throw (.internal "fuel exhausted: lazy delta projection loop")
  | n + 1, a, b => do
    match ← lazyDeltaStepI eager lv depth a b with
    | .cont a' b' => lazyDeltaProjReductionI eager lv depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match reduceProjCoreF fe mode.verifiedChecks sn i a with
      | some x =>
        match reduceProjCoreF fe mode.verifiedChecks sn i b with
        | some y => defeqI eager lv depth x y
        | none => defeqI eager lv depth a b
      | none => defeqI eager lv depth a b
termination_by n _ _ => (lv, 60, n, 0)

/-- Twin of `defeqProjPair`. -/
def defeqProjPairI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionI eager lv depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false
termination_by (lv, 61, 0, 0)

/-- Twin of `defeqStuck`. -/
def defeqStuckI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  -- task #666 spike: a specialised recursor against anything else is
  -- compared as the recursor's application
  let ua ← unspecM fe a
  let ub ← unspecM fe b
  if ua.isSome || ub.isSome then
    if (← prepModeM) &&& 16 != 0 then dbgTrace s!"unspec {ua.isSome} {ub.isSome} {Expr.getAppFn a == Expr.getAppFn b}" fun _ => pure ()
    if Expr.getAppFn a == Expr.getAppFn b then
      let as₁ := Expr.getAppArgsC a
      let as₂ := Expr.getAppArgsC b
      if as₁.length = as₂.length then
        if ← defEqListI eager lv depth as₁ as₂ then return true
    return ← defeqI eager lv depth (ua.getD a) (ub.getD b)
  match a, b with
  | .fvar i _, .fvar j _ =>
    if i == j then pure true
    else stuckIrrelI eager lv depth a b
  | .const n us, .const n' us' =>
    if n = n' then do
      if ← liftFueled "level comparison" (← isEquivListLM us us') then
        pure true
      else stuckIrrelI eager lv depth a b
    else stuckIrrelI eager lv depth a b
  | .app _f₁ _a₁, .app _f₂ _a₂ => do
    -- spine-wise congruence, as in the spec (official `is_def_eq_app`)
    let as₁ ← pure (Expr.getAppArgsC a)
    let as₂ ← pure (Expr.getAppArgsC b)
    if as₁.length = as₂.length then do
      let h₁ ← pure (Expr.getAppFn a)
      let h₂ ← pure (Expr.getAppFn b)
      if ← defeqI eager lv depth h₁ h₂ then do
        if ← defEqListI eager lv depth as₁ as₂ then pure true
        else stuckIrrelI eager lv depth a b
      else stuckIrrelI eager lv depth a b
    else stuckIrrelI eager lv depth a b
  | .lam ty₁ body₁, _ => do
    if ← etaCertI eager lv depth ty₁ body₁ b then pure true
    else stuckIrrelI eager lv depth a b
  | _, .lam ty₂ body₂ => do
    if ← etaCertI eager lv depth ty₂ body₂ a then pure true
    else stuckIrrelI eager lv depth a b
  | _, _ => stuckIrrelI eager lv depth a b
termination_by (lv, 62, 0, 0)

/-- Twin of `defeqLazy`. -/
def defeqLazyI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) : CheckCM Bool := do
  match ← quickDefEqI eager lv depth a b with
  | some v => pure v
  | none =>
  -- task #333: proof irrelevance before any head normalization
  if ← propIrrelI eager lv depth a b then pure true else
  let a' ← whnfCoreI eager lv true depth a
  let b' ← whnfCoreI eager lv true depth b
  match ← quickDefEqI eager lv depth a' b' with
  | some v => pure v
  | none =>
  match ← lazyDeltaReductionI eager lv depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairI eager lv depth a₁ b₁ then pure true else
  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
    defeqStuckI eager lv depth a₁ b₁ else
  let a₂ ← whnfCoreI eager lv false depth a₁
  let b₂ ← whnfCoreI eager lv false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckI eager lv depth a₁ b₁
  else defeqI eager lv depth a₂ b₂
termination_by (lv, 63, 0, 0)

/-- Twin of `defeqBody`. -/
def defeqBodyI (eager : Bool) (lv : Nat) : Nat → Expr → Expr → CheckCM Bool :=
  fun depth a b => do
    let r ← defeqBody0I eager lv depth a b
    -- task #666 spike: a specialised recursor never decides "not equal":
    -- a failure with one somewhere is compared again, every one turned back
    if r || (← prepModeM) &&& 2 == 0 then return r
    -- no walk in a declaration that has made no specialised recursor
    if (← get).specs.size == 0 then return false
    if (hasSpecGo a).run' {} || (hasSpecGo b).run' {} then
      let a' ← (deepUnspecGo fe a).run' {}
      let b' ← (deepUnspecGo fe b).run' {}
      return ← defeqI eager lv depth a' b'
    return false
termination_by (lv, 65, 0, 0)

/-- Twin of `defeqBody` (the comparison proper). -/
def defeqBody0I (eager : Bool) (lv : Nat) : Nat → Expr → Expr → CheckCM Bool :=
  fun depth a b => do
    if a == b then pure true else
    match ctorTargetForC fe eager a b with
    | some c =>
      let w ← whnfI eager lv depth a
      match ctorHeadAgainstC fe c w with
      | some true => defeqLazyI eager lv depth w b
      | some false => pure false
      | none => defeqLazyI eager lv depth a b
    | none =>
    match ctorTargetForC fe eager b a with
    | some c =>
      let w ← whnfI eager lv depth b
      match ctorHeadAgainstC fe c w with
      | some true => defeqLazyI eager lv depth a w
      | some false => pure false
      | none => defeqLazyI eager lv depth a b
    | none => defeqLazyI eager lv depth a b
termination_by (lv, 64, 0, 0)

/-- **The whnfCore entry point** at knot level `lv`: the loop, which
looks its terms up in the mode's memo (`whnfCoreLoopI`). -/
def whnfCoreI (eager : Bool) : Nat → Bool → Nat → Expr → CheckCM Expr
  | 0, _, _, _ => throw (.internal "fuel exhausted: whnfCore")
  | lv + 1, c, d, e => whnfCoreBodyI eager lv c d e
termination_by lv _ _ _ => (lv, 0, 0, 0)

/-- **The whnf entry point**; its easy cases (`whnfEasy`) return before
the memo, as official: each computed literal would otherwise become a
`lit ↦ lit` entry (task #549: 14.5 GB of keys on CFSG's C20). -/
def whnfI (eager : Bool) : Nat → Nat → Expr → CheckCM Expr
  | 0, _, _ => throw (.internal "fuel exhausted: whnf")
  | lv + 1, d, e =>
    if whnfEasy e then pure e
    else memoEI "whnf" (·.whnfC) (fun st mp => { st with whnfC := mp })
      (fun d e => whnfBodyI eager lv d e) d e
termination_by lv _ _ => (lv, 0, 0, 0)

/-- **The inference entry point**, at the full grade (`io := false`) or
at the io grade (`io := true`, task #170 / #172 B4, task #346:
official's `infer_only`).  The io body runs under its OWN memo
(`CState.inferIOC` — the task-#170 memo ruling: a hit in the io memo
never serves a full-infer query). -/
def inferI (eager : Bool) : Nat → Bool → Nat → Expr → CheckCM Expr
  | 0, _, _, _ => throw (.internal "fuel exhausted: infer")
  | lv + 1, io, d, e =>
    if io then
      memoEI "inferIO" (·.inferIOC) (fun st mp => { st with inferIOC := mp })
        (fun d e => inferBodyIOI eager lv d e) d e
    else memoEI "infer" (·.inferC) (fun st mp => { st with inferC := mp })
      (fun d e => inferBodyI eager lv false d e) d e
termination_by lv _ _ _ => (lv, 0, 0, 0)

/-- **The definitional-equality entry point**, in the tower `eager`. -/
def defeqI (eager : Bool) : Nat → Nat → Expr → Expr → CheckCM Bool
  | 0, _, _, _ => throw (.internal "fuel exhausted: defeq")
  | lv + 1, d, a, b => memoBI (fun d a b => defeqBodyI eager lv d a b) d a b
termination_by lv _ _ _ => (lv, 0, 0, 0)

/-- **The eager entry point** (task #353): the comparison in the eager
tower — the bodies at `eager := true` one level down — on its own memos,
kept in the state between eager comparisons (`withEagerMemos`, task #361:
an eager entry never serves a plain query). -/
def defeqEI (eager : Bool) : Nat → Nat → Expr → Expr → CheckCM Bool
  | 0, _, _, _ => throw (.internal "fuel exhausted: defeq")
  | lv + 1, d, a, b =>
    withEagerMemos eager (memoBI (fun d a b => defeqBodyI true lv d a b) d a b)
termination_by lv _ _ _ => (lv, 0, 0, 0)
end

end Knot

end ConLeche.Cached
