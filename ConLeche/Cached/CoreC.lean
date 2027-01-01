module

public import ConLeche.Cached.CoreOrderC
meta import ConLeche.Kernel.RecordMono

@[expose] public section

/-!
# The cached checker core

The core over the computed-field representation: `whnfCore`, `whnf`,
`infer`, `inferIO` and `defeq`, each memoized in `CState`; a
syntactic read is the operation itself (task #198).

See DESIGN.md, "The cached checker".

**One body, two modes.**  Every body below is a template
over `mode : CheckMode` and the record of the entry points
(`CoreFnsC`), and the knot (the entry points `whnfCoreI`, `whnfI`,
`inferI`, `defeqI`, `defeqEI`, tied to their bodies) runs them at a
mode.  The verified core is this knot at `.verified`;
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

/-- Twin of `Expr.headBeta`. -/
def headBetaC (e : Expr) : Expr :=
  let v := Expr.getAppFn e
  let args := getAppArgsArr e
  let j := min v.leadingLams args.size
  if j = 0 then e
  else mkAppRange (Expr.instantiateRevRange (v.lamBody j) args 0 j) args j args.size

/-- `Expr.headBeta` at `r`, a definition's value `v` applied to arguments where there are no β steps at `v`'s
own leading `fun`s: `r`, but where `v` is itself a redex.  With `opn` a redex is left as it is. -/
def headRedexC (opn : Bool) (v r : Expr) : Expr :=
  match v with
  | .app .. => if opn then r else headBetaC r
  | _ => r

/-- Twin of `unfoldDefinition` followed by `Expr.headBeta`, the β steps that `whnfCore` takes first at its
answer: a definition whose value has `k` leading `fun`s, applied to `m` arguments, is unfolded with the β
steps at `j = min k m` of them taken at once, as official's `unfold_app` does (lean4#17724).  The levels are
instantiated only in the body under those `j` (lean4#17725), read through the `(name, levels, j)` cache;
without a β step the value is read through the `(name, levels)` one.
`opn`: `e` may have loose bound variables, as part of a loop's rule; then a prefix that has one is left
unreduced, since the bulk substitution takes closed arguments.  Like the spec, a theorem never unfolds. -/
def unfoldDefinitionI (fe : FEnv) (opn : Bool) (e : Expr) : CheckCM (Option Expr) := do
  match Expr.getAppFn e with
  | .const n us => do
    let nm ← pure n
    match fe.find? nm with
    | some (.defnInfo cv v₀ _) =>
      if us.length = cv.levelParams.length then do
        let m ← pure (iotaNumArgs e 0)
        let j ← pure (min v₀.leadingLams m)
        if j = 0 then do
          let v ← constValAtM fe n nm us
          let args ← pure (Expr.getAppArgsC e)
          let r ← mkAppNM v args
          pure (some (headRedexC opn v r))
        else if opn && isOpen (Expr.dropArgs (m - j) e) then do
          let v ← constValAtM fe n nm us
          let args ← pure (Expr.getAppArgsC e)
          let r ← mkAppNM v args
          pure (some r)
        else do
          let b ← constBodyAtM fe n us j
          let args ← pure (getAppArgsArr e)
          let r ← pure (Expr.instantiateRevRange b args 0 j)
          pure (some (if m = j then r else mkAppRange r args j m))
      else pure none
    | _ => pure none
  | _ => pure none

/-- **The refusal of a `Nat` literal over the maximum size as a major premise** (`natMajorToCtor`):
wherever one is taken for a constructor application, in the plain path and in the loops. -/
@[inline] def refuseBigMajorM (fe : FEnv) (e : Expr) : CheckCM Unit := do
  match e with
  | .lit (.natVal n) =>
    if fe.natLit then do
      let maxNatSize ← maxNatSizeM
      if natSizeBytes n > maxNatSize then throw natNumeralTooBig
  | _ => pure ()

/-- Twin of `natMajorToCtor`: `litToCtorIfNat`, refusing a literal over the maximum size. -/
def litToCtorIfNatI (fe : FEnv) (e : Expr) : CheckCM Expr := do
  refuseBigMajorM fe e
  match e with
  | .lit (.natVal n) => if fe.natLit then pure (natLitToConstructor n) else pure e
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
K proof-irrelevance check and `iotaRec`'s case-3 decision), not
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

/-- **The values an ι reduct substitutes for the folded rule body's
binders** (`ruleBodyAtM`, task #670): the redex's prefix node `pn` for
the variable bound outside the prefix, then the recursor's leading
arguments `args[0:p]` and the constructor's fields `margs[q:]`, in one
array of exactly that capacity (`instantiateRev`'s order: the last field
is substituted for `bvar 0`). -/
@[inline] def iotaValsAt (pn : Expr) (args : Array Expr) (p : Nat) (margs : Array Expr)
    (q : Nat) : Array Expr :=
  pushRange (pushRange ((Array.emptyWithCapacity (p + 1 + (margs.size - q))).push pn) args 0 p)
    margs q margs.size

/-- A spine head that is its own head normal form and not a lambda: the
heads `whnfCoreEasy` answers with themselves, but a lambda. -/
def isStuckHeadC : Expr → Bool
  | .sort _ | .fvar .. | .forallE .. | .const .. | .lit _ => true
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

/-- **The major premises that are head-normalised first**: those of a family that is never a
proposition (so no major premise is a proof) and no structure (so none is rescued by its
projections). -/
def headNormalisedFirst (fe : FEnv) (rules : List RecRule) : Bool :=
  rulesNeverZero fe.find? rules &&
  match rules with
  | [rl] =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj _ _ T) =>
      match fe.find? T with
      | some (.indInfo cvT caps) =>
        (etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps).isNone
      | _ => true
    | _ => true
  | _ => true

/-- A literal or a truth value, applied to arguments.  No well-typed term is one.  The value of an
operation on literals is not good for the operation's application to further arguments, so the
loops read nothing off such a term. -/
def isAppliedLit : Expr → Bool
  | e@(.app ..) =>
    match Expr.getAppFn e with
    | .lit _ => true
    | .const c _ => c == boolTrueName || c == boolFalseName
    | _ => false
  | _ => false

/-- **Can an open constructor application `e` be a major premise as it stands?**  `Nat.succ t` has the
field `t` only where `t` is a literal, or known to be a field already (the variable `nv`,
`LoopState.natVar`).  `Nat.succ (1 + 1)` head-normalises to the literal `3`, so its field is `2`, not
`1 + 1`: the ι step waits for the instance. -/
def isOpenCtor (nv : Option Nat) (e : Expr) : Bool :=
  if e.isNatSuccApp then
    match e with
    | .app _ (.lit _) => true
    | .app _ (.bvar i) => nv == some i
    | _ => false
  else !isAppliedLit e

/-- The view of an open major premise (`isOpenCtor`). -/
def openMajorView (v : MajorView) : CheckCM MajorView := do
  if isOpenCtor (← get).loops.natVar v.expr then pure v else pure (.stuck v.expr)

/-- The variable of `openMajorView` in the rule `rl` of a specialised recursor. -/
def SpecRec.natVar (sr : SpecRec) (fe : FEnv) (rl : RecRule) : Option Nat :=
  ruleNatVar (!sr.isK && headNormalisedFirst fe sr.rules) rl.ctor

/-- Is `e`, an answer of `whnf`'s loop, `whnf`'s answer?  It is not where it is stuck on a major
premise, a projection's scrutinee or an operation the loop leaves alone (`isPendingLitOp`): the
loops keep what they have reduced a premise to, `whnf` answers with the term as it was. -/
def isWhnfAnswer (fe : FEnv) (e : Expr) : Bool :=
  let h := Expr.getAppFn e
  !isAppliedLit e &&
  match h with
  | .sort _ | .forallE .. | .lit _ => true
  | .lam .. => (e matches .lam ..)
  | .fvar .. => (specNum? h).isNone
  | .const c _ =>
    match fe.find? c with
    | some (.recInfo ..) | some (.defnInfo ..) | none => false
    | some _ => true
  | _ => false

/-- Do the loops run specialised for `at'`?  Until a recursor is specialised, `.loops` does what
`.full` does, but that it looks for a loop. -/
@[inline] def hasSpecsAtM (at' : CoreAt) : CheckCM Bool :=
  if at'.inLoops then hasSpecsM else pure false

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

/-- The field that the projection `(sn, i)` of the application `e` is, where `e` is a constructor
application; not of `Nat.succ`, which may stand for a literal (`isOpenCtor`). -/
def ctorField? (fe : FEnv) (verified : Bool) (sn : Name) (i : Nat) (e : Expr) : Option Expr :=
  match e with
  | .app .. => if e.isNatSuccApp then none else reduceProjCoreF fe verified sn i e
  | _ => none

theorem ctorField?_lt {fe : FEnv} {verified : Bool} {sn : Name} {i : Nat} {e m : Expr}
    (h : ctorField? fe verified sn i e = some m) : sizeOf m < sizeOf e := by
  unfold ctorField? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [reduceProjCoreF, litProjF?] at h
  repeat split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  rename_i entry _ _ _ _ _ hc _
  have hl := Nat.add_lt_add_left hc.2.1 entry.numParams
  rw [← hc.2.2.1] at hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  exact (Expr.sizeOf_getAppArgsAccC _ [] (List.getElem_mem hl)).resolve_left (by simp)

/-- **The projections `ps` (innermost first) of `e`, where the syntax alone resolves them**: of a
constructor application the field, of a specialised recursor its projection (`foldProjsM`).  A compiled
recursive function reaches a recursive call through such a chain, `(R n).1.2` or `⟨R a, R b⟩.1.1`, and
evaluating what is under a projection would compute all of the pair. -/
def resolveProjsM (fe : FEnv) (verified : Bool) (e : Expr) (ps : List (Name × Nat)) :
    CheckCM (Option Expr) :=
  match e, ps with
  | .proj sn j b, ps => resolveProjsM fe verified b ((sn, j) :: ps)
  | e, [] => pure (some e)
  | e, (sn, j) :: ps => do
    match ← foldProjsM e sn j ps with
    | some f => pure (some f)
    | none =>
      match _h : ctorField? fe verified sn j e with
      | some m => resolveProjsM fe verified m ps
      | none => pure none
termination_by sizeOf e
decreasing_by
  · simp
    omega
  · exact ctorField?_lt _h

/-- The projection `(sn, j)` of `b` in `whnf`'s loop, where the syntax alone resolves it
(`resolveProjsM`).  One projection of a constructor application is left to the evaluation of the scrutinee,
which finds nothing to do: most scrutinees are of a type class's instance, and the memo knows them. -/
def resolveProjM (fe : FEnv) (verified : Bool) (sn : Name) (j : Nat) (b : Expr) :
    CheckCM (Option Expr) :=
  match b with
  | .proj .. => resolveProjsM fe verified b [(sn, j)]
  | b => foldProjsM b sn j []

/-- `resolveProjM` at a spine's head (`none` where it is no projection). -/
def resolveHeadM (fe : FEnv) (verified : Bool) (h : Expr) : CheckCM (Option Expr) :=
  match h with
  | .proj sn j b => resolveProjM fe verified sn j b
  | _ => pure none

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
taken out of the state before the inserts (`memoEI`'s linearity).  Not inlined: at the call the
state has been read, and a state that is taken apart there is not reused. -/
@[noinline] def storeChain (st : CState) (pend pendC : List Expr) (v : Expr) : CState :=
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

/-- Store an answer of `whnfCore` inside `whnf`'s loop. -/
@[inline] def LoopState.storeCore (l : LoopState) (k v : Expr) : LoopState :=
  if isOpen k then
    let m := l.openCoreC
    let l := { l with openCoreC := {} }
    { l with openCoreC := m.insert k v }
  else
    let m := l.coreC
    let l := { l with coreC := {} }
    { l with coreC := m.insert k v }

/-- Store an answer of `whnf` inside its loop. -/
@[inline] def LoopState.storeWhnf (l : LoopState) (k v : Expr) : LoopState :=
  if isOpen k then
    let m := l.openWhnfC
    let l := { l with openWhnfC := {} }
    { l with openWhnfC := m.insert k v }
  else
    let m := l.whnfC
    let l := { l with whnfC := {} }
    { l with whnfC := m.insert k v }

/-- Store a finished chain (`storeChain`): the cheap mode stores nothing
(official stores only when not cheap), and a chain without keys has
nothing to store. -/
@[inline] def storeChainI (at' : CoreAt) (pend pendC : List Expr) (v : Expr) : CheckCM Unit :=
  if at'.isCheap || pend.isEmpty then pure () else do
    if ← hasSpecsAtM at' then modifyLoops fun l => pend.foldl (fun l k => l.storeCore k v) l
    else modify fun st => storeChain st pend pendC v

/-- The `whnfCore` memo of a mode: the full mode reads `whnfCoreC`, the
cheap mode `whnfCoreCheapC` (see `whnfCoreLoopI`).  The loops read their own memos, and then the full
mode's, where no term mentions a specialised recursor. -/
@[inline] def whnfCoreLookupI (at' : CoreAt) (e : Expr) : CheckCM (Option Expr) := do
  let st ← get
  if at'.isCheap then pure st.whnfCoreCheapC[e]?
  else if at'.inLoops && !st.loops.specs.isEmpty then
    if isOpen e then pure st.loops.openCoreC[e]? else
    match st.loops.coreC[e]? with
    | some r => pure (some r)
    | none => pure (if mentionsSpec e then none else st.whnfCoreC[e]?)
  else pure st.whnfCoreC[e]?

/-- **`whnf`'s easy cases**: sorts, free variables, Π-types, literals and
lambda-expressions, which neither head-normalize, reduce as literals nor
unfold, so each is its own answer and an entry for it in the memo would
be useless.  Official `whnf` ("Do not cache easy cases") has all of these
but the lambda-expression, which it stores.  A constant goes through the
memo: it can unfold. -/
@[inline] def whnfEasy : Expr → Bool
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .lit _ => true
  | _ => false

/-- The memo of `whnfInI`. -/
@[inline] def lookupInM (e : Expr) : CheckCM (Option Expr) := do
  let st ← get
  if isOpen e then pure st.loops.openWhnfC[e]?
  else match st.loops.whnfC[e]? with
    | some r => pure (some r)
    | none => pure (if mentionsSpec e then none else st.whnfC[e]?)

/-- Store an answer of `whnfInI`. -/
@[inline] def storeInM (e r : Expr) : CheckCM Unit := modify fun st =>
  let l := st.loops
  let st := { st with loops := {} }
  { st with loops := l.storeWhnf e r }

/-- Memoize a unary entry point under its node (`O(1)` key).

`@[inline]`: after
inlining the getter/setter lambdas beta-reduce away and the memo probe
compiles into the record field's own closure.  A compiler attribute
only — the term the proofs unfold is unchanged. -/
@[inline] def memoEI (get' : CState → Std.HashMap Expr Expr)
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

/-! ## The bodies

The bodies of the entry points and the helpers they run, over the record `r` of the entry points
(`CoreFnsC`).  Each is an ordinary definition: a helper that recurses does so on its data, but for
the four loops (`whnfCoreLoopI`, `whnfLoopI`, `lazyDeltaReductionI`, `lazyDeltaProjReductionI`),
which are least fixed points.  All are `@[specialize]`: the knot below runs its own instance of
them, with direct calls in the place of the record. -/

/-- `whnf` of an argument of an operation computed on literals.  Whether the argument is a literal
decides whether the operation is unfolded, so inside `whnf`'s loop, where the answer for a closed
argument is not `whnf`'s (`isWhnfAnswer`), `whnf` is asked. -/
@[specialize] def whnfArgI (fe : FEnv) (r : CoreFnsC) (at' : CoreAt) (d : Nat)
    (e : Expr) : CheckCM Expr := do
  if !at'.inLoops then r.whnf d e
  else do
    let w ← r.whnfIn d e
    if w.isLit || isOpen e || isWhnfAnswer fe w then pure w
    else do
      let out ← unspecM e
      outsideM (r.whnf d out)

/-- Twin of `reduceNat`. -/
@[specialize] def reduceNatI (fe : FEnv) (r : CoreFnsC) (at' : CoreAt) (depth : Nat) (e : Expr) :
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
          let w ← whnfArgI fe r at' depth b
          match ← pure (rawNatLitC? w) with
          | some n => do
            let maxNatSize ← maxNatSizeM
            if natSizeBytes (n + 1) > maxNatSize then throw natNumeralTooBig
            let r ← pure (Expr.lit (.natVal (n + 1)))
            pure (some r)
          | none => pure none
        else if nameIsC cn byteArraySizeName then do
          let w ← whnfArgI fe r at' depth b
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
            let w₁ ← whnfArgI fe r at' depth a
            match ← pure (rawNatLitC? w₁) with
            | some n₁ => do
              let w₂ ← whnfArgI fe r at' depth b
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
              let w₁ ← whnfArgI fe r at' depth a
              match ← pure (rawByteLit? w₁) with
              | some ba => do
                let w₂ ← whnfArgI fe r at' depth b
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

/-- Twin of `iotaCertsFull` (task #342 L10, ι's case 3), in bulk form:
the consumed arguments are kept in an accumulator and substituted into
each binder's *domain* (small) instead of instantiating the whole
residual telescope per argument; a raw `bvar` body substitutes the
accumulator and re-enters.  Every slot is certified, its argument
inferred at the FULL grade. -/
@[specialize] def iotaCertsFullIAux (r : CoreFnsC) (depth : Nat) :
    Expr → List Expr → List Expr → CheckCM Bool
  | _, _, [] => pure true
  | ty, acc, arg :: rest => do
    match ty with
    | .forallE dom body => do
        let dom' ← instListM dom acc
        let ta ← r.infer false depth arg
        if ← r.defeq depth ta dom' then
          iotaCertsFullIAux r depth body (arg :: acc) rest
        else pure false
    | .bvar _ =>
      match acc with
      | [] => pure false
      | _ :: _ => do
        let ty' ← instListM ty acc
        iotaCertsFullIAux r depth ty' [] (arg :: rest)
    | _ => pure false
termination_by _ acc args => 2 * args.length + acc.length

/-- Twin of `iotaCertsFull`, at the empty accumulator. -/
@[specialize] def iotaCertsFullI (r : CoreFnsC) (depth : Nat)
    (ty : Expr) (args : List Expr) : CheckCM Bool :=
  iotaCertsFullIAux r depth ty [] args

/-- Twin of `defEqList`. -/
@[specialize] def defEqListI (r : CoreFnsC) (depth : Nat) :
    List Expr → List Expr → CheckCM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← r.defeq depth a b then
      defEqListI r depth as bs
    else pure false
  | _, _ => pure false

/-- Twin of `iotaIndexOk` (the canonical-index comparison, only where
the recursor has indices). -/
@[specialize] def iotaIndexOkI (r : CoreFnsC) (depth : Nat) (mI rP cnP : Nat)
    (tyCtor : Expr) (margs idx : List Expr) : CheckCM Bool :=
  if mI = rP then pure true
  else do
    match ← piResidualM tyCtor margs with
    | some residual => do
      let resArgs ← pure (Expr.getAppArgsC residual)
      defEqListI r depth (resArgs.drop cnP) idx
    | none => pure false

/-- Twin of `defeqSpine`. -/
@[specialize] def defeqSpineI (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  match Expr.getAppFn a with
  | .const n us =>
    match Expr.getAppFn b with
    | .const n' us' => do
      let aargs ← pure (Expr.getAppArgsC a)
      let bargs ← pure (Expr.getAppArgsC b)
      if n = n' ∧ aargs.length = bargs.length then
        if ← isEquivListLM us us' then
          -- last to first, as the spec (official `is_def_eq_args`)
          defEqListI r depth aargs.reverse bargs.reverse
        else pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- Twin of `proofIrrel`. -/
@[specialize] def proofIrrelI (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let ta ← r.infer true depth a
  let tta ← r.infer true depth ta
  let wtta ← r.whnf depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← isEquivLM uT z
    let tb ← r.infer true depth b
    let ttb ← r.infer true depth tb
    let wttb ← r.whnf depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← isEquivLM vT z
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

/-- Twin of `propIrrel` (task #168): the hoisted `Prop`-branch test
with both head-symbol arms.  Ungated since 2026-09-06 — the readers
run in both modes, so this body takes no `CheckMode` at all. -/
@[specialize] def propIrrelI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  if notProofFast fe.find? fe.findTable? a || notProofFast fe.find? fe.findTable? b then
    pure false
  else if isProofFast fe.find? fe.findTable? a && isProofFast fe.find? fe.findTable? b then
    pure true
  else
  let ta ← r.infer true depth a
  let tta ← r.infer true depth ta
  let wtta ← r.whnf depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← isEquivLM uT z
    let tb ← r.infer true depth b
    let ttb ← r.infer true depth tb
    let wttb ← r.whnf depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← isEquivLM vT z
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

/-- Twin of `structEtaCertWith`. -/
@[specialize] def structEtaCertWithI (fe : FEnv) (r : CoreFnsC) (depth : Nat)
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
                if ← isEquivListLM us us' then do
                  -- no type-application certificate (task #342 L11b)
                  if ← defEqListI r depth
                      (aargs.take tbl.numParams) targs then do
                    let projs ← projNodesI T b (List.range tbl.numFields)
                    defEqListI r depth (aargs.drop tbl.numParams) projs
                  else pure false
                else pure false
              else pure false
            | none => pure false
          | _ => pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- Twin of `structEtaFull`. -/
@[specialize] def structEtaFullI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  -- the constructor-shape gate first (D13), as in the spec
  let sh ← pure (etaCtorShapeC fe a)
  if sh then
    let tb ← r.infer true depth b
    let wtb ← r.whnf depth tb
    structEtaCertWithI fe r depth a b wtb
  else pure false

/-- Twin of `structEtaExpand`. -/
@[specialize] def structEtaExpandI (fe : FEnv) (r : CoreFnsC) :
    Nat → Nat → Expr → Expr → Expr → CheckCM Bool
  | 0, depth, a, b, _ => structEtaFullI fe r depth a b
  | k + 1, depth, a, b, .forallE dom body => do
    let fv ← pure (Expr.fvar depth dom)
    let body' ← inst1M body fv
    structEtaExpandI fe r k (depth + 1) (.app a fv) (.app b fv) body'
  | _ + 1, _, _, _, _ => pure false

/-- Twin of `structEtaCert`. -/
@[specialize] def structEtaCertI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let sh ← pure (etaCtorShapeC fe a)
  if sh then structEtaFullI fe r depth a b else
  match etaCtorPartialC fe a with
  | some k =>
    if !b.ioNeutral then pure false else
    let ta ← r.infer true depth a
    let tb ← r.infer true depth b
    if ← r.defeq depth tb ta then structEtaExpandI fe r k depth a b ta
    else pure false
  | none => pure false

/-- Twin of `isPropType`. -/
@[specialize] def isPropTypeI (r : CoreFnsC) (depth : Nat) (T : Expr) : CheckCM Bool := do
  let tt ← r.infer true depth T
  let w ← r.whnf depth tt
  match w with
  | .sort u => do
    let z ← pure .zero
    isEquivLM u z
  | _ => pure false

/-- Twin of `majorIsProof`. -/
@[specialize] def majorIsProofI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (rules : List RecRule)
    (m : Expr) :
    CheckCM Bool := do
  if rulesNeverZero fe.find? rules then pure false
  else if notProofFast fe.find? fe.findTable? m then pure false
  else if isProofFast fe.find? fe.findTable? m then pure true
  else do
    let t ← r.infer true depth m
    isPropTypeI r depth t

/-- Twin of `unitLikeFields`, `ul` the test of a field's type
(`unitLikeLoopI` at the loop's remaining fuel). -/
@[specialize] def unitLikeFieldsI (r : CoreFnsC) (ul : Nat → Expr → CheckCM Bool) :
    Nat → Nat → Expr → CheckCM Bool
  | 0, _, _ => pure true
  | n + 1, depth, .forallE dom body => do
    if ← isPropTypeI r depth dom then do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeFieldsI r ul n (depth + 1) body'
    else if ← ul depth dom then do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeFieldsI r ul n (depth + 1) body'
    else pure false
  | _ + 1, _, _ => pure false

/-- Twin of `unitLikeStruct`. -/
@[specialize] def unitLikeStructI (fe : FEnv) (r : CoreFnsC) (ul : Nat → Expr → CheckCM Bool)
    (depth : Nat) (w : Expr) : CheckCM Bool :=
  match unitLikeShapeF fe w with
  | some (tele, n) => unitLikeFieldsI r ul n depth tele
  | none => pure false

/-- Twin of `unitLikeLoop`. -/
@[specialize] def unitLikeLoopI (fe : FEnv) (r : CoreFnsC) : Nat → Nat → Expr → CheckCM Bool
  | 0, _, _ => pure false
  | fuel + 1, depth, T => do
    let w ← r.whnf depth T
    match w with
    | .forallE dom body => do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeLoopI fe r fuel (depth + 1) body'
    | _ => unitLikeStructI fe r (unitLikeLoopI fe r fuel) depth w

/-- Twin of `structUnitCert`. -/
@[specialize] def structUnitCertI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let ta ← r.infer true depth a
  let wta ← r.whnf depth ta
  if wta.isForallE && !a.ioNeutral then pure false else
  if ← unitLikeLoopI fe r unitLikeFuel depth wta then
    let tb ← r.infer true depth b
    let wtb ← r.whnf depth tb
    if wtb.isForallE && !b.ioNeutral then pure false else
    r.defeq depth wta wtb
  else pure false

/-- Twin of `etaCert` (the λ's pieces come pre-destructured, as in the
spec). -/
@[specialize] def etaCertI (mode : CheckMode) (r : CoreFnsC) (depth : Nat)
    (ty₁ body₁ : Expr) (b : Expr) :
    CheckCM Bool := do
  if !b.ioNeutral then pure false else
  let tb ← r.infer true depth b
  let wtb ← r.whnf depth tb
  match wtb with
  | .forallE ty₂ cod₂ => do
    if ← r.defeq depth ty₂ ty₁ then do
      let fv ← pure (Expr.fvar depth ty₁)
      let b₁ ← inst1M body₁ fv
      let ba ← pure (Expr.app b fv)
      unless ← r.defeq (depth + 1) b₁ ba do return false
      -- the η check (task #342, T2; see `etaCert`): the λ body's
      -- full-grade type is the ∀'s codomain at the variable
      if mode.verifiedChecks then do
        let t₁ ← r.infer false (depth + 1) b₁
        let t₂ ← inst1M cod₂ fv
        unless ← r.defeq (depth + 1) t₁ t₂ do return false
      pure true
    else pure false
  | _ => pure false

/-- Twin of `formerSortLoop`, through the shared instantiation. -/
@[specialize] def formerSortLoopI (r : CoreFnsC) : Nat → Nat → Expr → CheckCM (Option Level)
  | d, 0, e => do
    let w ← r.whnf d e
    match w with
    | .sort s => pure (some s)
    | _ => pure none
  | d, n + 1, e => do
    let w ← r.whnf d e
    match w with
    | .forallE dom b => do
      let b' ← inst1M b (.fvar d dom)
      formerSortLoopI r (d + 1) n b'
    | _ => pure none

/-- Twin of `formerNeverZeroAt`. -/
@[specialize] def formerNeverZeroI (r : CoreFnsC) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM Bool :=
  match formerResSort cvT.type with
  | some _ => pure (formerNeverZero cvT us)
  | none => do
    let ty ← instLevelParamsM cvT.levelParams us cvT.type
    let o ← formerSortLoopI r 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => pure (Level.zeronessOf s).isNever
    | none => pure false

/-- Twin of `iotaCase3At`. -/
@[specialize] def iotaCase3I (r : CoreFnsC) (find? : Name → Option ConstantInfo) (isK : Bool)
    (induct : Name) (us : List Level) : CheckCM Bool :=
  if isK then pure false else
  match ctorFamily find? induct with
  | some (cvT, caps) =>
    if cvT.levelParams.length == us.length then do
      let nz ← formerNeverZeroI r cvT caps us
      pure !nz
    else pure true
  | none => pure true

/-- Twin of `majorToCtor`, answering with the result classified
(`MajorView`): the major's own classification where it is a constructor
application, the fabricated spine's where a rescue fires, and `.stuck
major` where none does. -/
@[specialize] def majorToCtorI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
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
          let tmaj₀ ← r.infer true depth major
          let tmaj ← r.whnf depth tmaj₀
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
                  let tfab ← r.infer true depth fab
                  if ← r.defeq depth tmaj tfab then
                    if ← certAtI mode (proofIrrelI r depth fab major) then
                      pure (ctorViewC fe fab)
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)
        else match etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps with
        | some tbl => do
          let tmaj₀ ← r.infer true depth major
          let tmaj ← r.whnf depth tmaj₀
          match Expr.getAppFn tmaj with
          | .const T' ust => do
            let margs ← pure (Expr.getAppArgsC tmaj)
            -- the family at any instance, as in the spec body
            -- `majorToCtor`; the counts are the table's
            if (← pure (T' == T)) ∧ margs.length = tbl.numParams ∧
                ust.length = cvT.levelParams.length then do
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
          | _ => pure (.stuck major)
        | none => pure (.stuck major)
      | _ => pure (.stuck major)
    | _ => pure (.stuck major)
  | _ => pure (.stuck major)

/-- Twin of `prepareMajor`: the major's preparation (K rescue on the
raw major; task #334 — no `whnf` either way after it: if it produced a
constructor, only the literal conversion follows; if it failed, the
major is left exactly as it is; elsewhere the structure rescues on the
raw major first (lean4#15351, task #342 R2; a `String` or byte array literal too), and only
if they produce no constructor, or `Nat.succ x` (task #582), whnf, `Nat` literal, rescue — not for a proof major,
task #658).  The K flag is the single rule's
record's flag, as in the spec. -/
@[specialize] def prepareMajorI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    CheckCM MajorView := do
  -- on the K side the spec's literal conversion of a constructor
  -- application is the identity
  if isK then majorToCtorI mode fe r depth recName isK rules major
  else do
    let vE ← majorToCtorI mode fe r depth recName isK rules major
    if vE.isCtor && !vE.expr.isNatSuccApp then pure vE
    else if ← majorIsProofI fe r depth rules vE.expr then pure vE
    else do
      let major₀ ← r.whnf depth vE.expr
      let major₁ ← litToCtorIfNatI fe major₀
      majorToCtorI mode fe r depth recName isK rules major₁

/-- Twin of `iotaRec`, at the stored recursor `c` (its record `cv mI rP isK
rules`, found by the caller, at the levels `us`, which the caller has
checked against the record) on the spine `e`, `c.{us}` applied to the
array `args`, at least `mI + 1` long: the ι step at the redex
`c.{us} args[0:mI+1]`.  Nothing of the redex is rebuilt: the reduct is
the rule's right-hand side applied to the redex's prefix node
`c.{us} args[0:rP]` (taken from `e` by pointer; the induction
hypotheses' prefix, task #670) and two ranges, the recursor's leading
arguments and the constructor's fields. -/
@[specialize] def iotaRecI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat) (c : Name)
    (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (e : Expr)
    (args : Array Expr) : CheckCM (Option Expr) := do
  -- checker change #9 (twin of `Core.lean`'s `iotaRec`): the recursor's
  -- level arity is guarded (by the caller) before the rule's RHS is
  -- instantiated
  if (Expr.peelPis (mI + 1) cv.type).isSome = true then do
    match ← prepareMajorI mode fe r depth c isK rules (spineArg args mI) with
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
            else do
              let cmpLvls : List Level ←
                match rl.fire with
                | .nested lvls _ => substLevelTreesM cv.levelParams us lvls
                | .plain =>
                  substLevelTreesM cv.levelParams us
                    (cvj.levelParams.map Level.param)
                | .levels lvls => substLevelTreesM cv.levelParams us lvls
              if ← iotaCase3I r fe.find? isK induct cmpLvls then do
                if ← isEquivListLM usj cmpLvls then do
                  let argsL ← pure (args.toList.take (mI + 1))
                  let margsL ← pure margs.toList
                  let cmpArgs : List Expr ←
                    match rl.fire with
                    | .nested _ pins =>
                      pinArgsI cv.levelParams us (argsL.take rP) (rP - 1) pins
                    | .plain => pure (argsL.take cnP)
                    | .levels _ => pure (argsL.take cnP)
                  if ← defEqListI r depth (margsL.take cnP) cmpArgs then do
                    let tyCtor ← constTyAtM fe cj cj usj
                    if ← iotaCertsFullI r depth tyCtor margsL then
                      iotaIndexOkI r depth mI rP cnP tyCtor
                        margsL ((argsL.take mI).drop rP)
                    else pure false
                  else pure false
                else pure false
              else pure true) then do
            -- lean4 PR #10565's ι step: the rule's body under its
            -- binders (the per-declaration memo), one substitution
            -- from the spine, no β-redex; the hypotheses' prefix is
            -- the redex's own prefix node (task #670)
            let pn ← pure (Expr.dropArgs (args.size - rP) e)
            if pn.looseBVarsBounded 0 then do
              let body ← ruleBodyAtM fe c cj c cj us
              let red ← pure (Expr.instantiateRev body (iotaValsAt pn args rP margs cnP))
              markHypsM c cj red
              pure (some red)
            else do
              -- a prefix with a loose bound variable (no term the
              -- checker builds has one): the substitution reaches
              -- into the values, so the body is the rule's own
              let body ← instLevelParamsM cv.levelParams us (rl.rhs.lamBody (rP + rl.nfields))
              pure (some (Expr.instantiateRev body (iotaVals args (min rP (mI + 1)) margs cnP)))
          else pure none
        else pure none
      | none => pure none
    | .stuck _ => pure none
  else pure none

/-- The ι step at a spine `e` (the dispatch of `iotaRec`): a stored
recursor at its own number of levels, applied to exactly `mI + 1`
arguments, as `whnfAppI` tries it. -/
@[specialize] def iotaRecAtI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (e : Expr) :
    CheckCM (Option Expr) :=
  match Expr.getAppFn e with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP isK rules) =>
      if iotaNumArgs e 0 = mI + 1 ∧ us.length = cv.levelParams.length then
        iotaRecI mode fe r depth c us cv mI rP isK rules e (getAppArgsArr e)
      else pure none
    | _ => pure none
  | _ => pure none

/-! ### Loops (`ConLeche/Cached/LoopSpec.lean`) -/

/-- The rescue of a major premise (`majorToCtorI`) for a closed term of `whnf`'s loop: on the term
that it stands for, whose type is asked for. -/
@[specialize] def rescueInLoopI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (recName : Name) (isK : Bool)
    (rules : List RecRule) (major : Expr) : CheckCM MajorView := do
  let out ← unspecM major
  let v ← outsideM (majorToCtorI mode fe r depth recName isK rules out)
  pure (if v.isCtor then v else .stuck major)

/-- **The preparation of a major premise inside `whnf`'s loop** (`prepareMajorI`).

One with loose bound variables (the normalisation of a loop's rule) is not rescued, nor asked
whether it is a proof, both of which would ask for its type, and is head-normalised only where every
instance is, before anything else (`headNormalisedFirst`).  A closed one is prepared as `prepareMajorI` does, `whnf` being the
loop's: where the loop's answer is not `whnf`'s (`isWhnfAnswer`), nothing is read off it. -/
@[specialize] def prepareInLoopI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (recName : Name) (isK : Bool)
    (rules : List RecRule) (major : Expr) : CheckCM MajorView := do
  let v ← pure (ctorViewC fe major)
  let first := !isK && headNormalisedFirst fe rules
  if isOpen major then
    if v.isCtor then
      if first || isK || !major.isNatSuccApp then openMajorView v else pure (.stuck major)
    else if first then do
      let w ← r.whnfIn depth major
      let w ← litToCtorIfNatI fe w
      openMajorView (ctorViewC fe w)
    else pure v
  else if v.isCtor && (isK || !v.expr.isNatSuccApp) then pure v
  else if isK then rescueInLoopI mode fe r depth recName isK rules major
  else do
    let v ← (if v.isCtor || first then pure v
      else rescueInLoopI mode fe r depth recName isK rules major)
    if v.isCtor && !v.expr.isNatSuccApp then pure v
    else if ← (if first then pure false else do
        let out ← unspecM v.expr
        outsideM (majorIsProofI fe r depth rules out))
      then pure v
    else do
      let w ← r.whnfIn depth v.expr
      if isWhnfAnswer fe w then
        let w ← litToCtorIfNatI fe w
        let v ← pure (ctorViewC fe w)
        if v.isCtor || first then pure v else rescueInLoopI mode fe r depth recName isK rules w
      else pure (.stuck w)

/-- **The ι step inside `whnf`'s loop**, once a recursor is specialised (`iotaRecI`): with loose
bound variables, only where the rule needs no certificate (the certificates infer types); where it
needs one, the step of the term that the redex stands for. -/
@[specialize] def iotaInLoopI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (c : Name) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (e : Expr)
    (args : Array Expr) : CheckCM (Option Expr) := do
  if (Expr.peelPis (mI + 1) cv.type).isSome then
    match ← prepareInLoopI mode fe r depth c isK rules (spineArg args mI) with
    | .ctor major cj _ cvj cnP _ induct =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl => do
        let margs ← pure (getAppArgsArr major)
        if margs.size = cnP + rl.nfields then
          if iotaNoCert fe.find? isK induct (recFireLevelCount rl cvj.levelParams) then do
            let pn ← pure (Expr.dropArgs (args.size - rP) e)
            let body ← ruleBodyAtM fe c cj c cj us
            let vs ← pure (iotaValsAt pn args rP margs cnP)
            let red ← pure (instRevRangeAt (isOpen e) body vs 0 vs.size)
            markHypsM c cj red
            pure (some red)
          else if isOpen e then pure none
          else do
            let out ← unspecM (Expr.dropArgs (args.size - (mI + 1)) e)
            outsideM (iotaRecAtI mode fe r depth out)
        else pure none
      | none => pure none
    | .stuck _ => pure none
  else pure none

/-- The ι step for `at'`: the loop's own once a recursor is specialised. -/
@[specialize] def iotaAtI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (at' : CoreAt)
    (depth : Nat) (c : Name) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (e : Expr)
    (args : Array Expr) : CheckCM (Option Expr) := do
  if ← hasSpecsAtM at' then iotaInLoopI mode fe r depth c us cv mI rP isK rules e args
  else iotaRecI mode fe r depth c us cv mI rP isK rules e args

/-- Head-normalise a body that is stored (`whnfRuleLoopI`), and specialise what is stuck in it.  `v` is the field of
the rule for `Nat.succ`, if that is what the body is. -/
@[specialize] def normBodyI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (v : Option Nat)
    (body : Expr) :
    CheckCM Expr := do
  let w ← inBodyM v (r.whnfRule depth body)
  let w ← specialiseM fe.find? w
  markStoredM fe.find? w

/-- Normalise a λ-closed body under its first `n` λs: the body itself has been, but the λs it
begins with have not, and `ex` more of them will be applied. -/
@[specialize] def normUnderLamsI (fe : FEnv) (r : CoreFnsC) (depth : Nat) :
    Option Nat → Nat → Nat → Expr → CheckCM Expr
  | v, n + 1, ex, .lam ty b => do pure (.lam ty (← normUnderLamsI fe r depth v n ex b))
  | v, 0, ex + 1, .lam ty b => do
    let v := v.map (· + 1)
    let b ← normBodyI fe r depth v b
    pure (.lam ty (← normUnderLamsI fe r depth v 0 ex b))
  | _, _, _, b => pure b

/-- Normalise the body `body` of a rule and store it, λ-closed over `n` variables: head-normalised,
and under as many of its own λs as there are further arguments.  The raw body is stored first: a
firing during its own normalisation reads that. -/
@[specialize] def normRuleI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (key : Nat × Name × Nat)
    (v : Option Nat)
    (n : Nat) (body : Expr) : CheckCM Expr := do
  modifyLoops fun l => { l with ruleC := l.ruleC.insert key (closeLams n body) }
  let w ← normBodyI fe r depth v body
  let b ← normUnderLamsI fe r depth v n key.2.2 (closeLams n w)
  modifyLoops fun l => { l with ruleC := l.ruleC.insert key b }
  pure b

/-- The rule of the specialised recursor number `i` (`sr`, without projections) for the constructor
of `rl`, λ-closed over its parameters and the constructor's fields, where its result is applied to
`ex` arguments.  Made on first use: the recursor's stored rule at the prefix, its induction
hypotheses folded, normalised. -/
@[specialize] def specRuleRootI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (i : Nat) (sr : SpecRec)
    (rl : RecRule) (ex : Nat) : CheckCM Expr := do
  match (← get).loops.ruleC[(i, rl.ctor, ex)]? with
  | some b => pure b
  | none =>
    let body ← specRuleBodyM fe i sr rl
    normRuleI fe r depth (i, rl.ctor, ex) (sr.natVar fe rl) (sr.k + rl.nfields) body

/-- The normalised rule of a specialised recursor (`specRuleRootI`): one that stands for projections has
the rule of the recursor without them (`SpecRec.root`), projected. -/
@[specialize] def normSpecRuleI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (i : Nat) (sr : SpecRec)
    (rl : RecRule)
    (ex : Nat) : CheckCM Expr := do
  match sr.projs, (← get).loops.specs[sr.root]? with
  | _ :: _, some root => do
    match (← get).loops.ruleC[(i, rl.ctor, ex)]? with
    | some b => pure b
    | none => do
      let n := sr.k + rl.nfields
      let b ← specRuleRootI fe r depth sr.root root rl 0
      let body := projChain sr.projs (b.lamBody n)
      normRuleI fe r depth (i, rl.ctor, ex) (sr.natVar fe rl) n body
  | _, _ => specRuleRootI fe r depth i sr rl ex

/-- **The rule of a specialised recursor that fires**: normalised (`normSpecRuleI`) from its second
firing on, the first time as it is stored (`specRuleBodyM`). -/
@[specialize] def specRuleI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (i : Nat) (sr : SpecRec)
    (rl : RecRule)
    (ex : Nat) : CheckCM Expr := do
  let l := (← get).loops
  match l.ruleC[(i, rl.ctor, ex)]? with
  | some b => pure b
  | none =>
  if l.fired.contains (sr.root, rl.ctor) then normSpecRuleI fe r depth i sr rl ex
  else do
    let body ← specRuleBodyM fe sr.root sr rl
    markFiredM sr.root rl.ctor
    pure (closeLams (sr.k + rl.nfields) (projChain sr.projs body))

/-- **The rule that the major premise `m` fires**, and the arguments of its constructor: the rule
named by the head of `m`, where `m` has as many arguments as the constructor (`SpecRec.nP`).  The
constructor itself is not looked up.  `Nat.succ` has its one field, which the rule can take for a field
(`SpecRec.natVar`). -/
def ruleAtMajor (sr : SpecRec) (m : Expr) : Option (RecRule × Array Expr) :=
  match Expr.getAppFn m with
  | .const cj _ =>
    match sr.rules.find? (fun r' => nameIsC r'.ctor cj) with
    | some rl =>
      let margs := getAppArgsArr m
      if margs.size = sr.nP + rl.nfields ∧
          (!nameIsC cj natSuccName || m.isNatSuccApp && rl.nfields == 1) then some (rl, margs)
      else none
    | none => none
  | _ => none

/-- `ruleAtMajor` at the literal `n`, as `Nat.zero` or `Nat.succ` of a literal, which is not built where
the rules are `Nat`'s (`SpecRec.isNat`). -/
def ruleAtNat (sr : SpecRec) (n : Nat) : Option (RecRule × Array Expr) :=
  match sr.isNat, sr.rules, n with
  | true, rz :: _, 0 => some (rz, #[])
  | true, _ :: rs :: _, k + 1 => some (rs, #[.lit (.natVal k)])
  | _, _, _ => ruleAtMajor sr (natLitToConstructor n)

/-- `ruleAtMajor` at an answer of `whnf`'s loop: none at an applied truth value (`isAppliedLit`). -/
def ruleAtAnswer (fe : FEnv) (sr : SpecRec) (w : Expr) : Option (RecRule × Array Expr) :=
  match w with
  | .lit (.natVal n) => if fe.natLit then ruleAtNat sr n else none
  | _ =>
    match ruleAtMajor sr w with
    | some (rl, margs) => if margs.isEmpty || !isAppliedLit w then some (rl, margs) else none
    | none => none

/-- **The rule that a specialised recursor fires at `major`**, and the arguments of the constructor.
At two rules (no major premise is a proof, and none is rescued: `rulesNeverZero`) a closed major
premise is head-normalised, unless it is a constructor application already, and its head names the
rule.  Elsewhere it is prepared as the recursor's own. -/
@[specialize] def loopRuleI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (sr : SpecRec) (major : Expr) : CheckCM (Option (RecRule × Array Expr)) := do
  if !sr.isK && twoRules sr.rules && !isOpen major then
    match (if major.isNatSuccApp then none else ruleAtMajor sr major) with
    | some r => pure (some r)
    | none => do
      let w ← r.whnfIn depth major
      refuseBigMajorM fe w
      pure (ruleAtAnswer fe sr w)
  else
    match ← prepareInLoopI mode fe r depth sr.recN sr.isK sr.rules major with
    | .ctor m .. => pure (ruleAtMajor sr m)
    | .stuck _ => pure none

/-- **The ι step of a specialised recursor**, number `i`, on the arguments `args` (parameters,
indices, major premise and any more): the major premise prepared as the recursor's own, then the
rule at the parameters and the fields.  The reduct is a β-redex: the memo of `whnfCore`
(`whnfCoreLoopI`) then finds the reduct of an equal firing. -/
@[specialize] def specIotaI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat) (i : Nat)
    (args : Array Expr) :
    CheckCM (Option Expr) := do
  match (← get).loops.specs[i]? with
  | none => pure none
  | some sr =>
    if sr.mark.isNone && sr.majorPos < args.size then
      match ← loopRuleI mode fe r depth sr (spineArg args sr.majorPos) with
      | some (rl, margs) => do
        let b ← specRuleI fe r depth i sr rl (args.size - (sr.majorPos + 1))
        let f := mkAppRange (mkAppRange b args 0 sr.k) margs sr.nP margs.size
        pure (some (mkAppRange f args (sr.majorPos + 1) args.size))
      | none => pure none
    else pure none

/-- The ι step at a spine headed by a specialised recursor (`none` at any other). -/
@[specialize] def specStepI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (e : Expr) : CheckCM (Option Expr) :=
  match specNum? (Expr.getAppFn e) with
  | some i => specIotaI mode fe r depth i (getAppArgsArr e)
  | none => pure none

/-- **The second round of a loop**: the redex `e = c.{us} args[:mI + 1]`, applied to the rest of `args`,
fires through the recursor specialised to its prefix `pn`, where there is one already, or where an
earlier ι step has produced `e` as an induction hypothesis, by a rule that has so fired once at the
prefix.  In the normalisation of a rule `e` can have loose bound variables; the prefix's are then the
recursor's parameters. -/
@[specialize] def loopIotaI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat) (c : Name)
    (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule)
    (e pn : Expr) (args : Array Expr) : CheckCM (Option Expr) := do
  let l := (← get).loops
  match l.specIx[(pn, 0)]? with
  | some i => specIotaI mode fe r depth i (← markEntryM fe.find? args rP)
  | none =>
    match l.hyps[e]? with
    | none => pure none
    | some cj =>
    if (l.specs.isEmpty && !litOpsOk fe.find?) || !specialisable fe.find? cv us mI rP isK rules then
      pure none
    else do
      let (i, ps) ← getSpecM c us mI rP isK rules (ctorParams fe.find? rules) (args.extract 0 rP)
      markFiredM i cj
      specIotaI mode fe r depth i ((ps.map Expr.mkBvar).toArray ++ (← markEntryM fe.find? args rP))

/-- The term `body` behind the marker number `i` with `k` parameters, where the marker is applied to `ex`
arguments beyond these: normalised, and λ-closed over the parameters.  Made on first use. -/
@[specialize] def markRuleI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (i k : Nat) (body : Expr) (ex : Nat) :
    CheckCM Expr := do
  match (← get).loops.ruleC[(i, Name.anonymous, ex)]? with
  | some b => pure b
  | none => normRuleI fe r depth (i, Name.anonymous, ex) none k body

/-- The marker number `i` at the arguments `args` unfolds to what it stands for, normalised (`none` at a
specialised recursor).  `opn`: an argument may have loose bound variables. -/
@[specialize] def unfoldMarkI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (i : Nat) (opn : Bool) (args : Array Expr) :
    CheckCM (Option Expr) := do
  match (← get).loops.specs[i]? with
  | some sr =>
    match sr.mark with
    | some body =>
      if sr.k ≤ args.size then do
        let b ← markRuleI fe r depth i sr.k body (args.size - sr.k)
        pure (some (mkAppRange (instRevRangeAt opn (b.lamBody sr.k) args 0 sr.k) args sr.k args.size))
      else pure none
    | none => pure none
  | none => pure none

/-- **δ in `whnf`** (`unfoldDefinitionI`), and at a marker.  An operation the core computes on literals is left
alone until its arguments are there, at the head of a body (`body`) also where they are (`isPendingLitOp`). -/
@[specialize] def unfoldLoopI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (body : Bool) (e : Expr) : CheckCM
    (Option Expr) := do
  match Expr.getAppFn e with
  | .const n _ =>
    if isPendingLitOp body (isOpen e) n (iotaNumArgs e 0) then pure none
    else unfoldDefinitionI fe (isOpen e) e
  | h@(.fvar ..) =>
    match specNum? h with
    | some i => unfoldMarkI fe r depth i (isOpen e) (getAppArgsArr e)
    | none => pure none
  | _ => pure none

/-- Twin of `recEtaTele`. -/
@[specialize] def recEtaTeleI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) :
    Nat → Nat → Expr → Expr → CheckCM (Option Expr)
  | 0, depth, f, T => do
    match ← iotaRecAtI mode fe r depth f with
    | some e =>
      -- the typing certificate (task #632; see `recEtaTele`)
      if mode.verifiedChecks then do
        let te ← r.infer false depth e
        if ← r.defeq depth te T then pure (some e)
        else pure none
      else pure (some e)
    | none => pure none
  | k + 1, depth, f, T => do
    let w ← r.whnf depth T
    match w with
    | .forallE dom body => do
      let fv ← pure (Expr.fvar depth dom)
      let body' ← inst1M body fv
      match ← recEtaTeleI mode fe r k (depth + 1) (.app f fv) body' with
      | some e => do
        let eAbs ← abstract1M e depth
        pure (some (Expr.lam dom eAbs))
      | none => pure none
    | _ => pure none

/-- Twin of `recEtaCert`. -/
@[specialize] def recEtaCertI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (a b : Expr) :
    CheckCM Bool := do
  if !a.ioNeutral then pure false else
  match recEtaPartialC fe b with
  | some k => do
    let tb ← r.infer true depth b
    match ← recEtaTeleI mode fe r k depth b tb with
    | some lam => r.defeq depth a lam
    | none => pure false
  | none => pure false

/-- Twin of `stuckIrrel`. -/
@[specialize] def stuckIrrelI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (a b : Expr) :
    CheckCM Bool := do
  if ← recEtaCertI mode fe r depth a b then pure true
  else if ← recEtaCertI mode fe r depth b a then pure true
  else if ← structEtaCertI fe r depth a b then pure true
  else if ← structEtaCertI fe r depth b a then pure true
  else if ← structUnitCertI fe r depth a b then pure true
  else proofIrrelI r depth a b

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
def betaPeelI (depth : Nat) (opn : Bool)
    (t : Expr) (s : Nat) (args : @& Array Expr) (i : Nat) : CheckCM WhnfStep :=
  if _hi : i < args.size then
    match t with
    | .lam _ body =>
        -- Task #342 S0: uniform β (see `whnfAppI`)
        betaPeelI depth opn body s args (i + 1)
    | _ => do
      let e' ← pure (instRevRangeAt opn t args s i)
      pure (.cont (mkAppRange e' args i args.size))
  else do
    let e' ← pure (instRevRangeAt opn t args s i)
    pure (.cont e')
termination_by args.size - i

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
@[specialize] def whnfAppI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (at' : CoreAt) (opn : Bool)
    (v : Expr) (args : Array Expr) (i : Nat) : CheckCM WhnfStep :=
  if hi : i < args.size then
    match v with
    | .lam _ body =>
        -- Task #342 S0: uniform β, no certificate, at every λ
        betaPeelI depth opn body i args (i + 1)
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
            let faArgs ← pure (getAppArgsArr fa)
            match ← (if at'.inLoops then ifHypsM (fun _ => loopIotaI mode fe r depth c us cv mI rP isK
                  rules fa (Expr.dropArgs (mI + 1 - rP) fa) (pushRange faArgs args (i + 1) args.size))
                else pure none) with
            | some e'' => pure (.cont e'')
            | none =>
            match ← iotaAtI mode fe r at' depth c us cv mI rP isK rules fa faArgs with
            | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
            | none => whnfAppI mode fe r depth at' opn fa args (i + 1)
          else whnfAppI mode fe r depth at' opn fa args (i + 1)
        | _ => whnfAppI mode fe r depth at' opn fa args (i + 1)
      | _ => whnfAppI mode fe r depth at' opn fa args (i + 1)
  else pure (.done v)
termination_by args.size - i

/-- **The answer for the spine `e = h args` that is stuck on its major premise**, the argument `pos`,
in the normalisation of a body: the premise is stored as it has been reduced (`prepareInLoopI`), not to be
reduced again in every round.  Its normal form is read from the memo.  Only where every instance
head-normalises the premise before anything else (`headNormalisedFirst`).

Not where it has come down to a projection, as `Array.toList a` does to `a.1`: that saves the unfolding of
an accessor, and the memo has the instance of the accessor's application, which the rest of the program
asks for, but not of the projection.  The value would be evaluated a second time. -/
@[specialize] def keepMajorI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (isK : Bool)
    (rules : List RecRule) (pos : Nat) (h : Expr) (args : Array Expr) (e : Expr) : CheckCM Expr := do
  let major := spineArg args pos
  if pos < args.size && isOpen major && !isK && !(ctorViewC fe major).isCtor && headNormalisedFirst fe rules then
    let w ← r.whnfIn depth major
    pure (if w matches .proj .. then e else mkAppRange h (args.set! pos w) 0 args.size)
  else pure e

/-- A spine `e` whose head `h` is its own head normal form and not a
lambda (official `whnf_core`'s `f == f0` arm,
`src/kernel/type_checker.cpp:525-536`): the ι step, tried once, at the
one prefix where it can fire (a stored recursor at its own number of
levels: the prefix of `mI + 1` arguments), on the spine's argument array,
and otherwise the input itself, with nothing rebuilt but for the major
premise in a loop's rule (`keepMajorI`).  The recursor's
record is looked up here, once, and handed to the ι step. -/
@[specialize] def whnfStuckI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (at' : CoreAt) (h e : Expr) :
    CheckCM WhnfStep := do
  match h with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP isK rules) =>
      if us.length = cv.levelParams.length ∧ mI + 1 ≤ iotaNumArgs e 0 then do
        let args ← pure (getAppArgsArr e)
        match ← (if at'.inLoops then ifHypsM (fun _ => loopIotaI mode fe r depth c us cv mI rP isK rules
              (Expr.dropArgs (args.size - (mI + 1)) e) (Expr.dropArgs (args.size - rP) e) args)
            else pure none) with
        | some e'' => pure (.cont e'')
        | none =>
        match ← iotaAtI mode fe r at' depth c us cv mI rP isK rules e args with
        | some e'' => pure (.cont (mkAppRange e'' args (mI + 1) args.size))
        | none =>
          -- in a loop's rule, a recursor that will be specialised
          if at'.inLoops && isOpen e && specialisable fe.find? cv us mI rP isK rules then do
            pure (.done (← keepMajorI fe r depth isK rules mI h args e))
          else pure (.done e)
      else pure (.done e)
    | _ => pure (.done e)
  | .fvar .. =>
    if !at'.inLoops then pure (.done e) else do
    match ← specStepI mode fe r depth e with
    | some e'' => pure (.cont e'')
    | none =>
      match ← specHeadM e with
      | some (_, sr) => do
        pure (.done (← keepMajorI fe r depth sr.isK sr.rules sr.majorPos h (getAppArgsArr e) e))
      | none => pure (.done e)
  | _ => pure (.done e)

/-- **The projection inside `whnf`'s loop**, once a recursor is specialised: resolved
(`resolveProjM`), or fired on the loop's answer for the scrutinee.  Not on `Nat.succ` of a term with a
variable, which is no answer (`openMajorView`).  In the normalisation of a loop's rule a stuck one
keeps the normalised scrutinee: the recursor it is stuck on is specialised. -/
@[specialize] def projInLoopI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (sn : Name) (i : Nat) (pe : Expr) :
    CheckCM WhnfStep := do
  match ← resolveProjM fe mode.verifiedChecks sn i pe with
  | some f => pure (.cont f)
  | none =>
    let c ← r.whnfIn depth pe
    match (if isOpen pe then if c.isNatSuccApp then none else reduceProjCoreF fe mode.verifiedChecks sn i c
        else if isWhnfAnswer fe c then reduceProjCoreF fe mode.verifiedChecks sn i c else none) with
    | some m' => pure (.cont m')
    | none => pure (.done (.proj sn i (if isOpen pe then c else pe)))

/-- One head-normalization step of `whnfCoreBody` (beta, iota,
projection), returning the head normal form or the term to continue
with; `at'` says who asks (`CoreAt`): loops run specialised only under
`whnf`, and at `.cheap` a projection's scrutinee is not unfolded
(official's `cheap_proj` flag, see `whnfCoreBody`).
Only the spine head's normalization stays a knot call (genuine
nesting, bounded by the term's depth); every *reduction* step is
iteration, so a chain takes no native stack (task #106).
`whnfCoreLoopI` continues with the step's result by a tail call; it
passes the term's spine head `h` (`Expr.getAppFn e`), which it computes
once per step for its memo policy as well. -/
@[specialize] def whnfCoreStepI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (at' : CoreAt)
    (depth : Nat)
    (h e : Expr) : CheckCM WhnfStep := do
    match e with
    | .sort _ | .fvar .. | .forallE ..
    | .lam .. | .const .. | .lit _ => pure (.done e)
    | .app _ _ => do
      -- `h` is the spine head, computed by the loop
      -- a head that is its own head normal form: the spine is stuck but
      -- for ι, and is answered by itself
      if isStuckHeadC h then whnfStuckI mode fe r depth at' h e
      else do
        -- Bulk beta (task #50): normalize the spine head once and run
        -- the argument loop over the whole spine, batching consecutive
        -- lambda binders into one substitution.
        let args ← pure (getAppArgsArr e)
        if ← hasSpecsAtM at' then
          -- a projection head that is resolved keeps its spine: a
          -- loop's firing sees all its arguments
          match ← resolveHeadM fe mode.verifiedChecks h with
          | some f => pure (.cont (mkAppRange f args 0 args.size))
          | none => do
            let v ← r.whnfCore at' depth h
            -- a loop fires on its whole spine
            if (specNum? (Expr.getAppFn v)).isSome then
              whnfStuckI mode fe r depth at' (Expr.getAppFn v) (mkAppRange v args 0 args.size)
            else whnfAppI mode fe r depth at' (isOpen e) v args 0
        else do
          let v ← r.whnfCore at' depth h
          whnfAppI mode fe r depth at' false v args 0
    | .proj sn i pe =>
      if ← hasSpecsAtM at' then projInLoopI mode fe r depth sn i pe
      else do
        -- the scrutinee by `whnf`, or by the cheap `whnfCore` in the
        -- cheap mode; stuck: the input itself, scrutinee as it was (see
        -- `whnfCoreBody`)
        let c ← if at'.isCheap then r.whnfCore at' depth pe else r.whnf depth pe
        match reduceProjCoreF fe mode.verifiedChecks sn i c with
        | some m' => pure (.cont m')
        | none => pure (.done e)
    | .letE _ v b => do
      -- Task #342 S0: ζ, Lean's way (lets are stored as Lean stores
      -- them); in a loop's rule the value can have loose bound variables
      if ← (if isOpen v then hasSpecsAtM at' else pure false) then
        pure (.cont (Expr.instantiateLiftC b [v]))
      else do
        let e' ← inst1M b v
        pure (.cont e')
    | .bvar _ => do
      if ← hasSpecsAtM at' then pure (.done e)
      else throw (.notImplemented "whnf beyond the supported fragment")

/-- Iterate `whnfCoreStepI`, with official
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
@[specialize] def whnfCoreLoopI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (at' : CoreAt)
    (depth : Nat)
    (pend pendC : List Expr) (e : Expr) : CheckCM Expr := do
    if whnfCoreEasy e then
      storeChainI at' pend pendC e
      pure e
    else
      let h := Expr.getAppFn e
      let key := whnfCoreKeyC h e
      match ← (if key then whnfCoreLookupI at' e else pure none) with
      | some r =>
        storeChainI at' pend [] r
        pure r
      | none =>
        let safe := whnfCoreCheapSafeC h e
        match ← whnfCoreStepI mode fe r at' depth h e with
        | .done v =>
          let st := !at'.isCheap && whnfCoreStoresDone key e v
          storeChainI at' (pushKey st e pend) (pushCheapKey safe st e pendC) v
          pure v
        | .cont e' =>
          let st := !at'.isCheap && key
          whnfCoreLoopI mode fe r at' depth (pushKey st e pend) (pushCheapKey safe st e pendC) e'
partial_fixpoint

/-- Twin of `whnfCoreBody`: the head-normalization loop, with no key pending. -/
@[specialize] def whnfCoreBodyI (mode : CheckMode) (fe : FEnv)
    (r : CoreFnsC) : CoreAt → Nat → Expr → CheckCM Expr :=
  fun at' depth e => whnfCoreLoopI mode fe r at' depth [] [] e

/-- Twin of `defeqArg`: an `eagerReduce _ _` argument's type is
compared in the eager tower. -/
@[specialize] def defeqArgI (r : CoreFnsC) (depth : Nat) (a ta ty : Expr) : CheckCM Bool :=
  if Expr.isEagerReduce a then r.defeqE depth ta ty else r.defeq depth ta ty

/-- Application-inference spine loop (task #50): walk the raw
Π-telescope against the arguments with deferred substitution — each
argument's certificate substitutes only its *domain*; the codomain is
substituted once per peeled group.  A non-syntactic telescope step
substitutes and normalizes, exactly like the chained `inferBody`
recursion (`ConLeche/Verify/BetaSpine.lean` proves the
identification). -/
@[specialize] def inferSpineI (r : CoreFnsC) (io : Bool) (depth : Nat) :
    Expr → Array Expr → List Expr → CheckCM Expr
  | ty, acc, [] => instListRevM ty acc
  | ty, acc, a :: rest => do
    match ty with
    | .forallE dom body => do
      -- the per-argument check, unconditional at the full grade, as
      -- in the spec body `inferBody`
      let dom' ← instListRevM dom acc
      let ta ← r.infer io depth a
      unless ← defeqArgI r depth a ta dom' do
        throw (.invalid "application type mismatch")
      inferSpineI r io depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevM ty acc
      let w ← r.whnf depth ty'
      match w with
      | .forallE dom body => do
        let ta ← r.infer io depth a
        unless ← defeqArgI r depth a ta dom do
          throw (.invalid "application type mismatch")
        inferSpineI r io depth body #[a] rest
      | _ => throw (.invalid "function expected")

/-- **The io-grade spine walk**: `inferBodyIO`'s app clause
(`ConLeche/Kernel/Core.lean`) in the bulk telescope form — official's
`infer_only`: the function's type is walked through the arguments with
no argument inference and no domain comparison (task #342).  A
syntactic `.forallE` is its own whnf; anything else is instantiated and
whnf'd before the next step. -/
@[specialize] def inferSpineIOI (r : CoreFnsC) (depth : Nat) :
    Expr → Array Expr → List Expr → CheckCM Expr
  | ty, acc, [] => instListRevM ty acc
  | ty, acc, a :: rest => do
    match ty with
    | .forallE _ body => do
      inferSpineIOI r depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevM ty acc
      let w ← r.whnf depth ty'
      match w with
      | .forallE _ body => do
        inferSpineIOI r depth body #[a] rest
      | _ => throw (.invalid "function expected")

/-- `whnfBody`'s steps (`whnfStep`), iterated: the continuation of a
step is the loop's own tail call, which the compiler turns into a jump,
so a δ chain of any length runs in constant native stack (task #342 R2:
a non-terminating δ chain — Coquand's paradox — runs until the external
timeout instead of overflowing the stack). -/
@[specialize] def whnfLoopI (fe : FEnv) (r : CoreFnsC) (at' : CoreAt) (depth : Nat)
    (e : Expr) : CheckCM Expr := do
    let e₁ ← r.whnfCore at' depth e
    match ← reduceNatI fe r (if ← hasSpecsAtM at' then .loops else .full) depth e₁ with
    -- a computed literal is the answer (official `whnf`: `if (auto v =
    -- reduce_nat(t)) return *v;`); a `Bool` constructor goes on (see
    -- `whnfStep`)
    | some e₂ =>
      if e₂.isLit then pure e₂ else whnfLoopI fe r at' depth e₂
    | none =>
      match ← (do if ← hasSpecsAtM at' then unfoldLoopI fe r depth false e₁ else unfoldDefinitionI fe false e₁) with
      | some e₂ => whnfLoopI fe r at' depth e₂
      | none => pure e₁
partial_fixpoint

/-- **`whnf`'s loop on a body** that is stored: the rule of a specialised recursor or the value of a
marker, reached with any number of further arguments, which the loop cannot see.  Its steps
are those that do not depend on them.  β, ζ, ι, a projection and δ are the same at a longer spine;
an operation on literals is not, being computed at its own number of arguments and unfolded at more, so
at the head of a body it is left alone.  (Not elsewhere: an operand, a major premise and a projection's
scrutinee are whole terms, which `whnfInI` reduces.) -/
@[specialize] def whnfRuleLoopI (fe : FEnv) (r : CoreFnsC) (depth : Nat) (e : Expr) : CheckCM Expr := do
  let e₁ ← r.whnfCore .loops depth e
  match ← unfoldLoopI fe r depth true e₁ with
  | some e₂ => whnfRuleLoopI fe r depth e₂
  | none => pure e₁
partial_fixpoint

/-- Twin of `whnfBody`: the reduction loop. -/
@[specialize] def whnfBodyI (fe : FEnv) (r : CoreFnsC) (at' : CoreAt) : Nat → Expr → CheckCM Expr :=
  fun depth e => whnfLoopI fe r at' depth e

/-- The loop's answer for a term from outside: as the loop knows it, if it came from there. -/
@[specialize] def whnfEnterI (fe : FEnv) (r : CoreFnsC) (d : Nat) (e : Expr) : CheckCM Expr := do
  if !(← hasSpecsM) then whnfBodyI fe r .loops d e
  else do
    let (e', r?) ← enterLoopM e
    match r? with
    | some r => pure r
    | none => whnfBodyI fe r .loops d e'

/-- **`whnf` of a term outside the loop**: on the loop's own memos, and with them its answer, once a
recursor is specialised.  An answer that is not `whnf`'s (`isWhnfAnswer`) is computed again without
specialisation; one that is leaves the loop (`unspecM`).  A term with a loose bound variable (none
that the checker builds) does not enter the loop, where such a term is part of a body.  Nor does any
where the configuration does not evaluate loops partially (`LoopState.enabled`). -/
@[specialize] def whnfTopI (fe : FEnv) (r : CoreFnsC) (d : Nat) (e : Expr) : CheckCM Expr := do
  if isOpen e || !(← get).loops.enabled then whnfBodyI fe r .full d e
  else do
    let w ← whnfEnterI fe r d e
    if !(← hasSpecsM) then pure w
    else if isWhnfAnswer fe w then unspecM w
    else whnfBodyI fe r .full d e

/-- Twin of `ensureSort` (returns the level; no readback needed). -/
@[specialize] def ensureSortI (r : CoreFnsC) (depth : Nat) (e : Expr) : CheckCM Level := do
  let w ← r.whnf depth e
  match w with
  | .sort u => pure u
  | _ => throw (.invalid "expected a sort")

/-- Twin of `checkGuardRows`. -/
@[specialize] def checkGuardRowsI (r : CoreFnsC) (guardSort : Level) :
    List (Nat × Expr) → CheckCM Unit
  | [] => pure ()
  | (d, dom) :: rest => do
    let t ← r.infer true d dom
    let w ← r.whnf d t
    match w with
    | .sort u =>
      unless Level.zeroWhereZero guardSort u do
        throw (.invalid "projection from a propositional structure must be a proposition")
      checkGuardRowsI r guardSort rest
    | _ => throw (.invalid "expected a sort")

/-- Twin of `projGuardSort`. -/
@[specialize] def projGuardSortI (r : CoreFnsC) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM (Option Level) :=
  match formerResSort cvT.type with
  | some s => pure (if s.isAlwaysZero then some .zero else none)
  | none => do
    let ty ← instLevelParamsM cvT.levelParams us cvT.type
    let o ← formerSortLoopI r 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => pure (if (Level.zeronessOf s).isNever then none else some s)
    | none => throw (.invalid "projection from a structure whose type reaches no sort")

/-- The rows of a projection's guard, against the sort they answer to. -/
@[specialize] def checkProjRowsI (fe : FEnv) (r : CoreFnsC) (entry : ProjEntry)
    (us : List Level) (guardSort : Level) : CheckCM Unit :=
  match fe.find? entry.ctor with
  | some _ => do
    let cty ← constTyAtM fe entry.ctor entry.ctor us
    match projGuardRowsC entry.numParams entry.idx cty with
    | some rows => checkGuardRowsI r guardSort rows
    | none =>
      throw (.invalid "projection from a propositional structure must be a proposition")
  | none =>
    throw (.invalid "projection from a propositional structure must be a proposition")

/-- Twin of `checkProjGuard`: the constructor's type at the use's levels
through the per-declaration memo (`constTyAtM`), then its rows
(`projGuardRowsC`: the parameters opened in one pass, the field
telescope read before it is rebuilt). -/
@[specialize] def checkProjGuardI (fe : FEnv) (r : CoreFnsC) (entry : ProjEntry)
    (us : List Level) : CheckCM Unit := do
  match fe.find? entry.structName with
  | some (.indInfo cvT caps) => do
    let b? ← projGuardSortI r cvT caps us
    match b? with
    | none => pure ()
    | some guardSort => checkProjRowsI fe r entry us guardSort
  | _ => throw (.invalid "projection from a propositional structure must be a proposition")


/-! ### Binder-telescope loops (task #72)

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
in the original one-binder-at-a-time body).
The peel fuel is semantically transparent: on exhaustion the leaf phase hands
the residual binder chain back to the knot, which is exactly the
chained spec's next step. -/

/-- Leaf phase of `inferLamsI`: bulk-open the residual body, infer it,
then rebuild outward.

Task #152: at the verified modes the chain's body type is
sort-checked here — the spec's codomain check (`inferBody`'s `.lam`
clause), which fires at the innermost binder of a λ-chain, i.e.
exactly when the peel stops on a non-λ residual.  The guard is the
same one the spec uses, on the same term. -/
@[specialize] def inferLamsLeafI (r : CoreFnsC) (io : Bool) (d : Nat) (t : Expr) (k : Nat)
    (fvs : Array Expr) (stk : List Expr) : CheckCM Expr := do
  let ob ← instListRevM t fvs
  let bt ← r.infer io (d + k) ob
  let cur ← abstractRangeM bt d k
  inferLamsOutI d stk (k - 1) cur

/-- λ-telescope inference loop (task #72; used by `inferBodyI`'s and
`inferBodyIOI`'s lam cases): peel the raw λ-chain, checking each opened
domain to be a type on the way in.  `k` counts the opened binders
(`≥ 1`: the caller peels the first binder inline), `fvs` their free
variables innermost-first. -/
@[specialize] def inferLamsI (r : CoreFnsC) (io : Bool) (d : Nat) :
    Nat → Expr → Nat → Array Expr → List Expr → CheckCM Expr
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .lam ty body => do
      let tyo ← instListRevM ty fvs
      let tty ← r.infer io (d + k) tyo
      let wtty ← r.whnf (d + k) tty
      match wtty with
      | .sort _ => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferLamsI r io d fuel body (k + 1) (fvs.push fv)
          (tyo :: stk)
      | _ => throw (.invalid "expected a sort")
    | _ => inferLamsLeafI r io d t k fvs stk
  | 0, t, k, fvs, stk => inferLamsLeafI r io d t k fvs stk

/-- Leaf phase of `inferPisI`: bulk-open the residual body, infer its
sort, then fold the domain sorts outward. -/
@[specialize] def inferPisLeafI (r : CoreFnsC) (io : Bool) (d : Nat) (t : Expr) (k : Nat)
    (fvs : Array Expr) (stk : List Level) : CheckCM Expr := do
  let ob ← instListRevM t fvs
  let bt ← r.infer io (d + k) ob
  let wbt ← r.whnf (d + k) bt
  match wbt with
  | .sort v => do
    let iv ← inferPisOutI stk v
    pure (Expr.sort iv)
  | _ => throw (.invalid "expected a sort")

/-- ∀-telescope inference loop (task #100 stage 6: the `∀`-rule infers
its codomain sort): peel the raw
∀-chain, checking each opened domain to be a type on the way in and
accumulating its sort, infer the bulk-opened leaf's sort once, and
fold `imax` outward. -/
@[specialize] def inferPisI (r : CoreFnsC) (io : Bool) (d : Nat) :
    Nat → Expr → Nat → Array Expr → List Level →
      CheckCM Expr
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .forallE ty body => do
      let tyo ← instListRevM ty fvs
      let tty ← r.infer io (d + k) tyo
      let wtty ← r.whnf (d + k) tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferPisI r io d fuel body (k + 1) (fvs.push fv)
          (u :: stk)
      | _ => throw (.invalid "expected a sort")
    | _ => inferPisLeafI r io d t k fvs stk
  | 0, t, k, fvs, stk => inferPisLeafI r io d t k fvs stk

/-- Twin of `inferBody`. -/
@[specialize] def inferBodyI (fe : FEnv) (r : CoreFnsC) (io : Bool) : Nat → Expr → CheckCM Expr :=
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
      let tty ← r.infer io depth ty
      let wtty ← r.whnf depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelM
        inferPisI r io depth fuel body 1 #[fv] [u]
      | _ => throw (.invalid "expected a sort")
    | .lam ty body => do
      let tty ← r.infer io depth ty
      let wtty ← r.whnf depth tty
      match wtty with
      | .sort _ => do
        -- Binder-telescope loop (task #72): peel the whole λ-chain,
        -- open in bulk, rebuild with `abstractRange`.
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelM
        inferLamsI r io depth fuel body 1 #[fv] [ty]
      | _ => throw (.invalid "expected a sort")
    | .app _ _ => do
      -- Bulk telescope consumption (task #50): infer the spine head
      -- once and walk its Π-telescope against the whole spine.
      let h ← pure (Expr.getAppFn e)
      let args ← pure (Expr.getAppArgsC e)
      let tf ← r.infer io depth h
      inferSpineI r io depth tf #[] args
    | .proj sn i pe => do
      let tpe ← r.infer io depth pe
      let te ← r.whnf depth tpe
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
            checkProjGuardI fe r entry us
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
      let tty ← r.infer io depth ty
      let _ ← ensureSortI r depth tty
      let tv ← r.infer io depth v
      unless ← r.defeq depth tv ty do
        throw (.invalid "let value type mismatch")
      let ob ← inst1M b v
      r.infer io depth ob
    | .bvar _ =>
      throw (.notImplemented "inferType beyond the supported fragment")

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
@[specialize] def inferBodyIOI (fe : FEnv) (r : CoreFnsC) : Nat → Expr → CheckCM Expr :=
  fun depth e => do
    match e with
    | .app _ _ => do
      let h ← pure (Expr.getAppFn e)
      let args ← pure (Expr.getAppArgsC e)
      let tf ← r.infer true depth h
      inferSpineIOI r depth tf #[] args
    | .forallE ty body => do
      -- the pure io ∀ clause, **chained** (deliberately not the
      -- task-#72 telescope loop: the loops are the front door's
      -- optimization, and looping the io lane would owe the whole
      -- loop-identification walk family a second, io-graded instance
      -- for a lane whose subjects are internal re-inferences —
      -- recorded in the B4 seal as a measured-need follow-up)
      let tty ← r.infer true depth ty
      let wtty ← r.whnf depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let ob ← inst1M body fv
        let bt ← r.infer true (depth + 1) ob
        let v ← ensureSortI r (depth + 1) bt
        let iu ← pure (.imax u v)
        pure (Expr.sort iu)
      | _ => throw (.invalid "expected a sort")
    | .lam ty body => do
      -- the pure io λ clause, chained; no domain-sort run (task #168
      -- stage 2, as in the spec)
      let fv ← pure (Expr.fvar depth ty)
      let ob ← inst1M body fv
      let bt ← r.infer true (depth + 1) ob
      let bAbs ← abstract1M bt depth
      pure (Expr.forallE ty bAbs)
    | .letE _ v b => do
      -- official `infer_let` at `infer_only`: the body at its value,
      -- no check of the type or the value (task #342 R-C)
      let ob ← inst1M b v
      r.infer true depth ob
    | _ => inferBodyI fe r true depth e

/-- Twin of `defeqBindersInner`. -/
@[specialize] def defeqBindersInnerI (mode : CheckMode) (r : CoreFnsC) (lam : Bool) (depth : Nat)
    (b₁ b₂ : Expr) :
    CheckCM Bool := do
  unless ← r.defeq (depth + 1) b₁ b₂ do return false
  if lam && mode.verifiedChecks then do
    let t₁ ← r.infer false (depth + 1) b₁
    let t₂ ← r.infer false (depth + 1) b₂
    unless ← r.defeq (depth + 1) t₁ t₂ do return false
  pure true

/-- Twin of `defeqDomain`. -/
@[specialize] def defeqDomainI (r : CoreFnsC) (depth : Nat) (fvs : Array Expr)
    (ty₁ ty₂ dom₂ : Expr) :
    CheckCM Bool :=
  if ty₁ == ty₂ then pure true else do
    let dom₁ ← instListRevM ty₁ fvs
    r.defeq depth dom₁ dom₂

/-- Twin of `defeqBinders`: the variables so far are an `Array`,
outermost first (the spec's list reversed), so that each opening is
one `instantiateRev` walk over it. -/
@[specialize] def defeqBindersI (mode : CheckMode) (r : CoreFnsC) (lam : Bool) :
    Nat → Nat → Array Expr → Expr → Expr → Expr → Expr → CheckCM Bool
  | fuel, depth, fvs, ty₁, body₁, ty₂, body₂ => do
    let dom₂ ← instListRevM ty₂ fvs
    unless ← defeqDomainI r depth fvs ty₁ ty₂ dom₂ do return false
    let fvs' ← pure (fvs.push (Expr.fvar depth dom₂))
    match fuel, Expr.binderPair? lam body₁ body₂ with
    | fuel + 1, some (ty₁', body₁', ty₂', body₂') =>
      defeqBindersI mode r lam fuel (depth + 1) fvs' ty₁' body₁' ty₂' body₂'
    | _, _ => do
      let b₁ ← instListRevM body₁ fvs'
      let b₂ ← instListRevM body₂ fvs'
      defeqBindersInnerI mode r lam depth b₁ b₂

/-- Twin of `quickDefEq`. -/
@[specialize] def quickDefEqI (mode : CheckMode) (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM (Option Bool) :=
  if a == b then pure (some true) else
  match a, b with
  | .sort u, .sort v => do
    let ok ← isEquivLM u v
    pure (some ok)
  | .lit l₁, .lit l₂ => pure (some (l₁ == l₂))
  | .forallE ty₁ body₁, .forallE ty₂ body₂ => do
    let ok ← defeqBindersI mode r false bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | .lam ty₁ body₁, .lam ty₂ body₂ => do
    let ok ← defeqBindersI mode r true bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | _, _ => pure none

/-- Twin of `defeqOffset`. -/
@[specialize] def defeqOffsetI (r : CoreFnsC) (depth : Nat) (a b : Expr) :
    CheckCM (Option Bool) :=
  if a.isNatZero && b.isNatZero then pure (some true) else
  if a.isLit && b.isLit then pure none else
  match a.natPred?, b.natPred? with
  | some x, some y => do
    let ok ← r.defeq depth x y
    pure (some ok)
  | _, _ => pure none

/-- Twin of `tryUnfoldProjApp`. -/
@[specialize] def tryUnfoldProjAppI (r : CoreFnsC) (depth : Nat) (e : Expr) :
    CheckCM (Option Expr) :=
  if Expr.headIsProj e then do
    let e' ← r.whnfCore .full depth e
    if e' == e then pure none else pure (some e')
  else pure none

/-- Twin of `deltaQuick`. -/
@[specialize] def deltaQuickI (mode : CheckMode) (r : CoreFnsC) (depth : Nat)
    (a b : Expr) : CheckCM DeltaStep := do
  match ← quickDefEqI mode r depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)

/-- Twin of `lazyDeltaStep`. -/
@[specialize] def lazyDeltaStepI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (a b : Expr) :
    CheckCM DeltaStep := do
  match ← pure (unfoldableHeadC fe a), ← pure (unfoldableHeadC fe b) with
  | false, false => pure .unknown
  | true, false =>
    match ← pure (strOfListExpandF fe b a) with
    | some b₂ => deltaQuickI mode r depth a b₂
    | none =>
    match ← tryUnfoldProjAppI r depth b with
    | some b₂ => deltaQuickI mode r depth a b₂
    | none =>
      match ← unfoldDefinitionI fe false a with
      | some a₂ => do
        let a₃ ← r.whnfCore .cheap depth a₂
        deltaQuickI mode r depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← pure (strOfListExpandF fe a b) with
    | some a₂ => deltaQuickI mode r depth a₂ b
    | none =>
    match ← tryUnfoldProjAppI r depth a with
    | some a₂ => deltaQuickI mode r depth a₂ b
    | none =>
      match ← unfoldDefinitionI fe false b with
      | some b₂ => do
        let b₃ ← r.whnfCore .cheap depth b₂
        deltaQuickI mode r depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← pure (headHintC fe a)
    let hb ← pure (headHintC fe b)
    if ReducibilityHint.lt hb ha then
      match ← unfoldDefinitionI fe false a with
      | some a₂ => do
        let a₃ ← r.whnfCore .cheap depth a₂
        deltaQuickI mode r depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldDefinitionI fe false b with
      | some b₂ => do
        let b₃ ← r.whnfCore .cheap depth b₂
        deltaQuickI mode r depth a b₃
      | none => pure .unknown
    else if ← (if ReducibilityHint.sameRegular ha hb &&
        (← pure (sameConstHeadsC a b)) then
        defeqSpineI r depth a b else pure false) then pure .eq
    else
      match ← unfoldDefinitionI fe false a, ← unfoldDefinitionI fe false b with
      | some a₂, some b₂ => do
        let a₃ ← r.whnfCore .cheap depth a₂
        let b₃ ← r.whnfCore .cheap depth b₂
        deltaQuickI mode r depth a₃ b₃
      | _, _ => pure .unknown

/-- Twin of `lazyDeltaReduction`. -/
@[specialize] def lazyDeltaReductionI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r : CoreFnsC)
    (depth : Nat)
    (a b : Expr) : CheckCM LazyRes := do
    match ← defeqOffsetI r depth a b with
    | some v => pure (.verdict v)
    | none =>
    -- the eager flag (task #353) folds with free variables present
    let fold ← pure (eager || (!Expr.hasFvar a && !Expr.hasFvar b))
    match ← (if fold then reduceNatI fe r .full depth a else pure none) with
    | some a₂ => do
      let v ← r.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatI fe r .full depth b else pure none) with
    | some b₂ => do
      let v ← r.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStepI mode fe r depth a b with
    | .cont a' b' => lazyDeltaReductionI mode fe eager r depth a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)
partial_fixpoint

/-- Twin of `lazyDeltaProjReduction`. -/
@[specialize] def lazyDeltaProjReductionI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC)
    (depth : Nat)
    (sn : Name) (i : Nat) (a b : Expr) : CheckCM Bool := do
    match ← lazyDeltaStepI mode fe r depth a b with
    | .cont a' b' => lazyDeltaProjReductionI mode fe r depth sn i a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match reduceProjCoreF fe mode.verifiedChecks sn i a with
      | some x =>
        match reduceProjCoreF fe mode.verifiedChecks sn i b with
        | some y => r.defeq depth x y
        | none => r.defeq depth a b
      | none => r.defeq depth a b
partial_fixpoint

/-- Twin of `defeqProjPair`. -/
@[specialize] def defeqProjPairI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (a b : Expr) :
    CheckCM Bool :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionI mode fe r depth s₁ i₁ e₁ e₂
    else pure false
  | _, _ => pure false

/-- Twin of `defeqStuck`. -/
@[specialize] def defeqStuckI (mode : CheckMode) (fe : FEnv) (r : CoreFnsC) (depth : Nat)
    (a b : Expr) :
    CheckCM Bool :=
  match a, b with
  | .fvar i _, .fvar j _ =>
    if i == j then pure true
    else stuckIrrelI mode fe r depth a b
  | .const n us, .const n' us' =>
    if n = n' then do
      if ← isEquivListLM us us' then
        pure true
      else stuckIrrelI mode fe r depth a b
    else stuckIrrelI mode fe r depth a b
  | .app _f₁ _a₁, .app _f₂ _a₂ => do
    -- spine-wise congruence, as in the spec (official `is_def_eq_app`)
    let as₁ ← pure (Expr.getAppArgsC a)
    let as₂ ← pure (Expr.getAppArgsC b)
    if as₁.length = as₂.length then do
      let h₁ ← pure (Expr.getAppFn a)
      let h₂ ← pure (Expr.getAppFn b)
      if ← r.defeq depth h₁ h₂ then do
        if ← defEqListI r depth as₁ as₂ then pure true
        else stuckIrrelI mode fe r depth a b
      else stuckIrrelI mode fe r depth a b
    else stuckIrrelI mode fe r depth a b
  | .lam ty₁ body₁, _ => do
    if ← etaCertI mode r depth ty₁ body₁ b then pure true
    else stuckIrrelI mode fe r depth a b
  | _, .lam ty₂ body₂ => do
    if ← etaCertI mode r depth ty₂ body₂ a then pure true
    else stuckIrrelI mode fe r depth a b
  | _, _ => stuckIrrelI mode fe r depth a b

/-- Twin of `defeqLazy`. -/
@[specialize] def defeqLazyI (mode : CheckMode) (fe : FEnv) (eager : Bool) (r : CoreFnsC)
    (depth : Nat) (a b : Expr) : CheckCM Bool := do
  match ← quickDefEqI mode r depth a b with
  | some v => pure v
  | none =>
  -- task #333: proof irrelevance before any head normalization
  if ← propIrrelI fe r depth a b then pure true else
  let a' ← r.whnfCore .cheap depth a
  let b' ← r.whnfCore .cheap depth b
  match ← quickDefEqI mode r depth a' b' with
  | some v => pure v
  | none =>
  match ← lazyDeltaReductionI mode fe eager r depth a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairI mode fe r depth a₁ b₁ then pure true else
  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
    defeqStuckI mode fe r depth a₁ b₁ else
  let a₂ ← r.whnfCore .full depth a₁
  let b₂ ← r.whnfCore .full depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckI mode fe r depth a₁ b₁
  else r.defeq depth a₂ b₂

/-- Twin of `defeqBody`. -/
@[specialize] def defeqBodyI (mode : CheckMode) (fe : FEnv) (eager : Bool)
    (r : CoreFnsC) : Nat → Expr → Expr → CheckCM Bool :=
  fun depth a b => do
    if a == b then pure true else
    match ctorTargetForC fe eager a b with
    | some c =>
      let w ← r.whnf depth a
      match ctorHeadAgainstC fe c w with
      | some true => defeqLazyI mode fe eager r depth w b
      | some false => pure false
      | none => defeqLazyI mode fe eager r depth a b
    | none =>
    match ctorTargetForC fe eager b a with
    | some c =>
      let w ← r.whnf depth b
      match ctorHeadAgainstC fe c w with
      | some true => defeqLazyI mode fe eager r depth a w
      | some false => pure false
      | none => defeqLazyI mode fe eager r depth a b
    | none => defeqLazyI mode fe eager r depth a b

/-! ## The bodies are monotone in the record -/

section
open Lean.Order

attribute [record_monotone] whnfArgI reduceNatI

@[partial_fixpoint_monotone]
theorem certAtI.monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode) (c : γ → CheckCM Bool)
    (hc : monotone c) : monotone (fun x => certAtI mode (c x)) := by
  unfold certAtI
  repeat' (first | assumption | monotonicity)

/-! A recursion on a measure: the monotonicity is an induction on it. -/

theorem iotaCertsFullIAux.record_monotone_aux {γ : Sort u} [PartialOrder γ] (r : γ → CoreFnsC)
    (hr : monotone r) (depth : Nat) : ∀ (n : Nat) (ty : Expr) (acc args : List Expr),
    2 * args.length + acc.length ≤ n →
    monotone (fun x => iotaCertsFullIAux (r x) depth ty acc args)
  | n, ty, acc, [], _ => by
    unfold iotaCertsFullIAux
    exact monotone_const _
  | 0, _, _, _ :: _, h => by simp at h
  | n + 1, ty, acc, arg :: rest, h => by
    unfold iotaCertsFullIAux
    have ih := iotaCertsFullIAux.record_monotone_aux r hr depth n
    repeat' (first
      | assumption
      | (refine ih _ _ _ ?_; simp only [List.length_cons, List.length_nil] at h ⊢; omega)
      | monotonicity)

@[partial_fixpoint_monotone]
theorem iotaCertsFullIAux.record_monotone {γ : Sort u} [PartialOrder γ] (r : γ → CoreFnsC)
    (hr : monotone r) (depth : Nat) (ty : Expr) (acc args : List Expr) :
    monotone (fun x => iotaCertsFullIAux (r x) depth ty acc args) :=
  record_monotone_aux r hr depth _ ty acc args (Nat.le_refl _)

attribute [record_monotone]
  iotaCertsFullI defEqListI iotaIndexOkI defeqSpineI proofIrrelI propIrrelI structEtaCertWithI
  structEtaFullI structEtaExpandI structEtaCertI isPropTypeI majorIsProofI unitLikeFieldsI
  unitLikeStructI unitLikeLoopI structUnitCertI etaCertI formerSortLoopI formerNeverZeroI
  iotaCase3I majorToCtorI prepareMajorI iotaRecI iotaRecAtI rescueInLoopI prepareInLoopI
  iotaInLoopI iotaAtI normBodyI

theorem normUnderLamsI.record_monotone_aux {γ : Sort u} [PartialOrder γ] (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) : ∀ (m : Nat) (v : Option Nat) (n ex : Nat)
    (e : Expr), n + ex ≤ m → monotone (fun x => normUnderLamsI fe (r x) depth v n ex e) := by
  intro m
  induction m with
  | zero =>
    intro v n ex e h
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ ex = 0 := by omega
    unfold normUnderLamsI
    exact monotone_const _
  | succ m ih =>
    intro v n ex e h
    unfold normUnderLamsI
    repeat' (first | assumption | (refine ih _ _ _ _ ?_; omega) | monotonicity)

@[partial_fixpoint_monotone]
theorem normUnderLamsI.record_monotone {γ : Sort u} [PartialOrder γ] (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) (v : Option Nat) (n ex : Nat) (e : Expr) :
    monotone (fun x => normUnderLamsI fe (r x) depth v n ex e) :=
  record_monotone_aux fe r hr depth _ v n ex e (Nat.le_refl _)

attribute [record_monotone]
  normRuleI specRuleRootI normSpecRuleI specRuleI loopRuleI specIotaI
  specStepI loopIotaI markRuleI unfoldMarkI unfoldLoopI recEtaTeleI recEtaCertI stuckIrrelI

theorem whnfAppI.record_monotone_aux {γ : Sort u} [PartialOrder γ] (mode : CheckMode) (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) (at' : CoreAt) (opn : Bool)
    (args : Array Expr) : ∀ (n i : Nat) (v : Expr), args.size - i ≤ n →
    monotone (fun x => whnfAppI mode fe (r x) depth at' opn v args i) := by
  intro n
  induction n with
  | zero =>
    intro i v h
    unfold whnfAppI
    rw [funext fun x => dite_eq_right (by omega)]
    exact monotone_const _
  | succ n ih =>
    intro i v h
    unfold whnfAppI
    repeat' (first | assumption | (refine ih _ _ ?_; omega) | monotonicity)

@[partial_fixpoint_monotone]
theorem whnfAppI.record_monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode) (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) (at' : CoreAt) (opn : Bool) (v : Expr)
    (args : Array Expr) (i : Nat) :
    monotone (fun x => whnfAppI mode fe (r x) depth at' opn v args i) :=
  record_monotone_aux mode fe r hr depth at' opn args _ i v (Nat.le_refl _)

attribute [record_monotone] keepMajorI whnfStuckI projInLoopI whnfCoreStepI

/-! The loops are least fixed points themselves, so their monotonicity in the record is a
fixpoint induction. -/

@[partial_fixpoint_monotone]
theorem whnfCoreLoopI.record_monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode) (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (at' : CoreAt) (depth : Nat) (pend pendC : List Expr)
    (e : Expr) : monotone (fun x => whnfCoreLoopI mode fe (r x) at' depth pend pendC e) := by
  intro x y hxy
  refine whnfCoreLoopI.fixpoint_induct mode fe (r x) at' depth
    (fun f => f ⊑ whnfCoreLoopI mode fe (r y) at' depth)
    (admissible_le _) (fun f hf pend pendC e => ?_) pend pendC e
  rw [whnfCoreLoopI.eq_def mode fe (r y)]
  dsimp only
  split
  · exact PartialOrder.rel_refl
  refine CheckCM.bind_le PartialOrder.rel_refl fun o => ?_
  cases o with
  | some r => exact PartialOrder.rel_refl
  | none =>
  refine CheckCM.bind_le (whnfCoreStepI.record_monotone _ mode fe r hr at' depth _ e _ _ hxy)
    fun st => ?_
  cases st with
  | done v => exact PartialOrder.rel_refl
  | cont e' => exact hf _ _ _

attribute [record_monotone]
  whnfCoreBodyI defeqArgI inferSpineI inferSpineIOI

@[partial_fixpoint_monotone]
theorem whnfLoopI.record_monotone {γ : Sort u} [PartialOrder γ] (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (at' : CoreAt) (depth : Nat) (e : Expr) :
    monotone (fun x => whnfLoopI fe (r x) at' depth e) := by
  intro x y hxy
  refine whnfLoopI.fixpoint_induct fe (r x) at' depth
    (fun f => f ⊑ whnfLoopI fe (r y) at' depth)
    (admissible_le _) (fun f hf e => ?_) e
  rw [whnfLoopI.eq_def fe (r y)]
  refine CheckCM.bind_le (CoreFnsC.monotone_whnfCore r hr at' depth e _ _ hxy) fun e₁ => ?_
  refine CheckCM.bind_le PartialOrder.rel_refl fun spd => ?_
  refine CheckCM.bind_le (reduceNatI.record_monotone _ fe r hr _ depth e₁ _ _ hxy) fun o => ?_
  cases o with
  | some e₂ =>
    dsimp only
    split
    · exact PartialOrder.rel_refl
    · exact hf e₂
  | none =>
  refine CheckCM.bind_le (CheckCM.bind_le PartialOrder.rel_refl fun spd => ?_) fun o => ?_
  · split
    · exact unfoldLoopI.record_monotone _ fe r hr depth false e₁ _ _ hxy
    · exact PartialOrder.rel_refl
  cases o with
  | some e₂ => exact hf e₂
  | none => exact PartialOrder.rel_refl

@[partial_fixpoint_monotone]
theorem whnfRuleLoopI.record_monotone {γ : Sort u} [PartialOrder γ] (fe : FEnv)
    (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) (e : Expr) :
    monotone (fun x => whnfRuleLoopI fe (r x) depth e) := by
  intro x y hxy
  refine whnfRuleLoopI.fixpoint_induct fe (r x) depth
    (fun f => f ⊑ whnfRuleLoopI fe (r y) depth)
    (admissible_le _) (fun f hf e => ?_) e
  rw [whnfRuleLoopI.eq_def fe (r y)]
  refine CheckCM.bind_le (CoreFnsC.monotone_whnfCore r hr .loops depth e _ _ hxy) fun e₁ => ?_
  refine CheckCM.bind_le (unfoldLoopI.record_monotone _ fe r hr depth true e₁ _ _ hxy) fun o => ?_
  cases o with
  | some e₂ => exact hf e₂
  | none => exact PartialOrder.rel_refl

attribute [record_monotone]
  whnfBodyI whnfEnterI whnfTopI ensureSortI checkGuardRowsI projGuardSortI checkProjRowsI
  checkProjGuardI inferLamsLeafI inferLamsI inferPisLeafI inferPisI inferBodyI inferBodyIOI
  defeqBindersInnerI defeqDomainI defeqBindersI quickDefEqI defeqOffsetI tryUnfoldProjAppI
  deltaQuickI lazyDeltaStepI

@[partial_fixpoint_monotone]
theorem lazyDeltaReductionI.record_monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode)
    (fe : FEnv) (eager : Bool) (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) (a b : Expr) :
    monotone (fun x => lazyDeltaReductionI mode fe eager (r x) depth a b) := by
  intro x y hxy
  refine lazyDeltaReductionI.fixpoint_induct mode fe eager (r x) depth
    (fun f => f ⊑ lazyDeltaReductionI mode fe eager (r y) depth)
    (admissible_le _) (fun f hf a b => ?_) a b
  rw [lazyDeltaReductionI.eq_def mode fe eager (r y)]
  have hn (fold : Bool) (e) : (if fold then reduceNatI fe (r x) .full depth e else pure none) ⊑
      (if fold then reduceNatI fe (r y) .full depth e else pure none) := by
    split
    · exact reduceNatI.record_monotone _ fe r hr .full depth e _ _ hxy
    · exact PartialOrder.rel_refl
  refine CheckCM.bind_le (defeqOffsetI.record_monotone _ r hr depth a b _ _ hxy) fun o => ?_
  cases o with
  | some v => exact PartialOrder.rel_refl
  | none =>
  refine CheckCM.bind_le PartialOrder.rel_refl fun fold => ?_
  refine CheckCM.bind_le (hn fold a) fun o => ?_
  cases o with
  | some a₂ =>
    exact CheckCM.bind_le (CoreFnsC.monotone_defeq r hr depth a₂ b _ _ hxy)
      fun _ => PartialOrder.rel_refl
  | none =>
  refine CheckCM.bind_le (hn fold b) fun o => ?_
  cases o with
  | some b₂ =>
    exact CheckCM.bind_le (CoreFnsC.monotone_defeq r hr depth a b₂ _ _ hxy)
      fun _ => PartialOrder.rel_refl
  | none =>
  refine CheckCM.bind_le (lazyDeltaStepI.record_monotone _ mode fe r hr depth a b _ _ hxy)
    fun st => ?_
  cases st with
  | cont a' b' => exact hf a' b'
  | _ => exact PartialOrder.rel_refl

@[partial_fixpoint_monotone]
theorem lazyDeltaProjReductionI.record_monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode)
    (fe : FEnv) (r : γ → CoreFnsC) (hr : monotone r) (depth : Nat) (sn : Name) (i : Nat)
    (a b : Expr) :
    monotone (fun x => lazyDeltaProjReductionI mode fe (r x) depth sn i a b) := by
  intro x y hxy
  refine lazyDeltaProjReductionI.fixpoint_induct mode fe (r x) depth sn i
    (fun f => f ⊑ lazyDeltaProjReductionI mode fe (r y) depth sn i)
    (admissible_le _) (fun f hf a b => ?_) a b
  rw [lazyDeltaProjReductionI.eq_def mode fe (r y)]
  have hd (a b) := CoreFnsC.monotone_defeq r hr depth a b _ _ hxy
  refine CheckCM.bind_le (lazyDeltaStepI.record_monotone _ mode fe r hr depth a b _ _ hxy)
    fun st => ?_
  cases st with
  | cont a' b' => exact hf a' b'
  | eq => exact PartialOrder.rel_refl
  | _ =>
    dsimp only
    split
    · split <;> exact hd _ _
    · exact hd _ _

attribute [record_monotone] defeqProjPairI defeqStuckI defeqLazyI defeqBodyI

/-! The memo wrappers. -/

@[partial_fixpoint_monotone]
theorem memoEI.monotone {γ : Sort u} [PartialOrder γ] (get' : CState → Std.HashMap Expr Expr)
    (set' : CState → Std.HashMap Expr Expr → CState) (f : γ → Nat → Expr → CheckCM Expr)
    (d : Nat) (e : Expr) (hf : ∀ d e, monotone fun x => f x d e) :
    monotone (fun x => memoEI get' set' (f x) d e) := by
  unfold memoEI
  repeat' (first | apply hf | monotonicity)

@[partial_fixpoint_monotone]
theorem memoBI.monotone {γ : Sort u} [PartialOrder γ] (f : γ → Nat → Expr → Expr → CheckCM Bool)
    (d : Nat) (a b : Expr) (hf : ∀ d a b, monotone fun x => f x d a b) :
    monotone (fun x => memoBI (f x) d a b) := by
  unfold memoBI
  repeat' (first | apply hf | monotonicity)

end

/-! ## The knot

The five entry points (`whnfCoreI`, `whnfI`, `inferI`, `defeqI`, `defeqEI`) and the two inside
`whnf`'s loop (`whnfInI`, `whnfRuleI`), each memoized in `CState`: one least fixed point
(`partial_fixpoint`, in the order of `ConLeche/Cached/CoreOrderC.lean`), as the pure knot.  An
entry point answers, throws or diverges: there is no step budget and no recursion budget.  The
recursion is native, as in the official kernel, so what bounds its depth is the stack: every
checker thread has the Lean runtime's default 1 GiB, a level of the knot costs about 1 KB of it,
and a deeper recursion aborts (exit 134), an error and never an accept.

**The knot takes the mode** (task #185).  `.verified` is the verified
core the capstones are stated about, and `.trusted` is the trusted core
`--trusted` runs — the same functions at the other mode. -/

section Knot

variable (mode : CheckMode) (fe : FEnv)

mutual

/-- **The whnfCore entry point**: the loop, which looks its terms up in
the mode's memo (`whnfCoreLoopI`). -/
def whnfCoreI (eager : Bool) (c : CoreAt) (d : Nat) (e : Expr) : CheckCM Expr :=
  whnfCoreBodyI mode fe
    { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
          whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
          defeqE := defeqEI eager } c d e
partial_fixpoint

/-- **The whnf entry point**; its easy cases (`whnfEasy`) return before
the memo: each computed literal would otherwise become a
`lit ↦ lit` entry (task #549: 14.5 GB of keys on CFSG's C20). -/
def whnfI (eager : Bool) (d : Nat) (e : Expr) : CheckCM Expr :=
  if whnfEasy e then pure e
  else memoEI (·.whnfC) (fun st mp => { st with whnfC := mp })
    (whnfTopI fe
      { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
          whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
          defeqE := defeqEI eager }) d e
partial_fixpoint

/-- **`whnf` inside its own loop**, once a recursor is specialised: the answer can mention
specialised recursors.  Its easy cases are `whnf`'s (`whnfEasy`), with loose bound variables too: a
lambda-expression in a loop's rule is its own answer as it stands.  A term that has left the loop
before is asked for under the name it had there (`knownAsM`), which the memo knows. -/
def whnfInI (eager : Bool) (d : Nat) (e : Expr) : CheckCM Expr :=
  if whnfEasy e then pure e
  else do
    match ← lookupInM e with
    | some r => pure r
    | none =>
      let r ← match ← knownAsM e with
        | some e' => whnfInI eager d e'
        | none =>
          whnfBodyI fe
            { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
              whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
              defeqE := defeqEI eager } .loops d e
      storeInM e r
      pure r
partial_fixpoint

/-- `whnf`'s loop on a body that is stored (`whnfRuleLoopI`), past the memo: `whnf`'s answers there are
good as they stand, not for a term applied to further arguments, as the instances of a body are.  With
no memo to keep them from, the easy cases (`whnfEasy`) are not tested here: the loop answers them in its
first step. -/
def whnfRuleI (eager : Bool) (d : Nat) (e : Expr) : CheckCM Expr :=
  whnfRuleLoopI fe
    { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
          whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
          defeqE := defeqEI eager } d e
partial_fixpoint

/-- **The inference entry point**, at the full grade (`io := false`) or
at the io grade (`io := true`, task #170 / #172 B4, task #346:
official's `infer_only`).  The io body runs under its OWN memo
(`CState.inferIOC` — the task-#170 memo ruling: a hit in the io memo
never serves a full-infer query). -/
def inferI (eager io : Bool) (d : Nat) (e : Expr) : CheckCM Expr :=
  if io then
    memoEI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
      (inferBodyIOI fe
        { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
          whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
          defeqE := defeqEI eager }) d e
  else memoEI (·.inferC) (fun st mp => { st with inferC := mp })
    (inferBodyI fe
      { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
          whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
          defeqE := defeqEI eager } false) d e
partial_fixpoint

/-- **The definitional-equality entry point**, in the tower `eager`. -/
def defeqI (eager : Bool) (d : Nat) (a b : Expr) : CheckCM Bool :=
  memoBI (defeqBodyI mode fe eager
    { whnfCore := whnfCoreI eager, whnf := whnfI eager, whnfIn := whnfInI eager,
          whnfRule := whnfRuleI eager, infer := inferI eager, defeq := defeqI eager,
          defeqE := defeqEI eager }) d a b
partial_fixpoint

/-- **The eager entry point** (task #353): the comparison in the eager
tower, on its own memos,
kept in the state between eager comparisons (`withEagerMemos`, task #361:
an eager entry never serves a plain query). -/
def defeqEI (eager : Bool) (d : Nat) (a b : Expr) : CheckCM Bool :=
  withEagerMemos eager (defeqI true d a b)
partial_fixpoint

end

/-- The cached core as a record. -/
@[instance_reducible, inline] def cachedFns (eager : Bool) : CoreFnsC :=
  { whnfCore := whnfCoreI mode fe eager, whnf := whnfI mode fe eager,
    whnfIn := whnfInI mode fe eager, whnfRule := whnfRuleI mode fe eager,
    infer := inferI mode fe eager, defeq := defeqI mode fe eager,
    defeqE := defeqEI mode fe eager }

end Knot

end ConLeche.Cached
