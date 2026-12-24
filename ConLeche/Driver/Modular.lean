module

public import ConLeche.Driver.Tables
public import ConLeche.Driver.CompareModule

@[expose] public section

/-!
# The one-process mode: every module of a closure checked as its worker checks it

`con-leche --olean --modular --search-path=DIRS -- ROOT` checks every module of `ROOT`'s import
closure on its own, as the worker (`checkModuleG`, `ConLeche/Driver/Worker.lean`) checks it, in
one process (DESIGN #460 §3, ruling 8):

1. **The graph** (`graphOf`, `ConLeche/Driver/Graph.lean`): the closure's headers read, its
   import graph checked acyclic, every import resolved, as `--check-graph` does; the roots of
   its modules resolved there once, for every later read.
2. **The tables, read once** (`readModTable`, on the parallel map): every module of the closure
   located (`findModule`), and its two parts' name positions (`readPartNamesAt`, the private and
   the exported level); its imports are the graph's.  The tables are marked persistent before
   any worker thread starts.
3. **Every module, its worker's steps** (`checkModuleG` at `alone := false`), on the worker map
   (`CheckerIO.parMapWorkers`, one module claimed at a time), its reads answered from the tables
   (`ModTables.reads`): a module's imports and name positions from them, a view's files read at
   the location found once; a read the tables do not hold is the search path's.  Each module's
   own checks run on one thread; nothing a module builds is marked persistent, so it is freed
   with the module.
With `--compare` (`sol`: the solution `S` of the challenge `root`, tasks #608 and #619), the
graph is the closure of the challenge and its solution (`Graph.cmpExtra`: the solution added to the
challenge's header, `import all`), every module's table holds its header's imports, and the
challenge's step is the compare worker's (`checkCmpModuleG`): the worker of `root` with the
solution loaded whole.  Every module is read through the solution's lookup `sp` (the trusted path,
then the search path); with `--trusted-search-path`, the challenge's closure is first walked
through the trusted path alone (`pre`, `chalWalk`), and a module of it only the search path holds
is invalid input.

4. **The verdict**: a line per module (the worker's, naming the module), then the run's: exit 0
   exactly when every module's worker step answered 0; otherwise the code of the first module,
   in the graph's order, that did not.

Since the reads refine the search path's (`ConLeche/Verify/Driver/Shared.lean`), what an exit 0
of the worker at a module establishes (`WorkerAccepted`) holds of every module of a run that
exits 0 (`ConLeche/Verify/Driver/Modular.lean`).
-/

namespace ConLeche.Driver

open ConLeche ConLeche.Frontend.Olean

/-- **A module's table**: located, its two parts' name positions read; its imports the graph's. -/
def readModTable {μ : Type → Type} [CheckerIO μ] (sp : Roots) (e : Graph.Node) :
    μ (Except CheckError ModTable) := do
  match ← findModule sp e.1 with
  | .error err => pure (.error err)
  | .ok loc =>
    match ← readPartNamesAt sp.oleanVersion loc (e.1, .private) with
    | .error err => pure (.error err)
    | .ok priv =>
      match ← readPartNamesAt sp.oleanVersion loc (e.1, .exported) with
      | .error err => pure (.error err)
      | .ok expo => pure (.ok { name := e.1, loc, imports := some e.2, priv := some priv,
                                expo := some expo })

/-- One module's code: its worker's steps over the tables; at a compared challenge (`cmp`: the
challenge and its solution), the compare worker's. -/
def stepCode {μ : Type → Type} [CheckerIO μ] (sp : Roots) (T : ModTables)
    (cmp : Option (Name × Name)) (cfg : Cached.Config) (m : Name) : μ UInt8 :=
  match cmp with
  | some (C, S) =>
    if m == C then checkCmpModuleG (T.reads sp) sp C S (pure none) cfg .off 1 false
    else checkModuleG (T.reads sp) sp m cfg .off 1 false
  | none => checkModuleG (T.reads sp) sp m cfg .off 1 false

/-- One module of the run, with its code. -/
def modularStep {μ : Type → Type} [CheckerIO μ] (sp : Roots) (T : ModTables)
    (cmp : Option (Name × Name)) (cfg : Cached.Config)
    (_ : Unit) (m : Name) : μ (Unit × Except Empty (Name × UInt8)) := do
  let c ← stepCode sp T cmp cfg m
  pure ((), .ok (m, c))

/-- The imports a compared run adds: the solution's to the challenge's header. -/
def modExtra (root : Name) : Option Name → Name → Array ImportRec
  | some S => Graph.cmpExtra root S
  | none => fun _ => #[]

/-- A node of the graph with its header's imports (the added ones dropped). -/
def headerNode (extra : Name → Array ImportRec) (e : Graph.Node) : Graph.Node :=
  (e.1, e.2.extract 0 (e.2.size - (extra e.1).size))

/-- **Does a module of the run declare a non-standard axiom** (`axiomNote`), read off its private
part's name positions; a compared challenge's are its holes, but for `sorryAx`. -/
def ModTables.nonStdAxioms (T : ModTables) (chal : Option Name) : Bool :=
  T.mods.any fun t => (t.priv.map (·.consts.any fun q =>
    q.tag == 0 && !q.skipped && Cached.nonStdAxiomName q.name &&
      (chal != some t.name || q.name == sorryAxName))).getD false

/-- **The one-process mode**, generic in the IO class (see the module docstring). -/
def checkModularG {μ : Type → Type} [CheckerIO μ] (sp : Roots) (root : Name)
    (sol : Option Name) (pre : μ (Option CheckError)) (cfg : Cached.Config)
    (pace : Pace) (jobs : Nat) : μ UInt8 := do
  let t0 ← clockMs
  let modeTag := cfg.tag
  let say (line : String) : μ Unit := do
    if pace.on then
      let now ← clockMs
      diagLine s!"con-leche: modular: {line} t={ConLeche.Cached.msSecs (now - t0)}s"
  match ← Graph.graphOf sp [root] jobs (modExtra root sol) with
  | .error e =>
    diagLine s!"con-leche: graph: {e}"
    return e.exitCode
  | .ok (C, sp) =>
    say s!"graph: acyclic, {C.size} modules"
    match ← pre with
    | some e =>
      diagLine s!"con-leche: graph: {e} ({modeTag})"
      return e.exitCode
    | none =>
    match ← CheckerIO.parMapExcept jobs (readModTable sp)
        (C.toList.map (headerNode (modExtra root sol))) with
    | .error e =>
      diagLine s!"con-leche: {e} ({modeTag})"
      return e.exitCode
    | .ok ts =>
      let T := ModTables.ofArray ts.toArray
      CheckerIO.liftIO (markShared T)
      say s!"tables read: {T.mods.size} modules, \
        {T.mods.foldl (fun n t => n + (t.priv.map (·.consts.size)).getD 0) 0} names"
      let (_, res) ← CheckerIO.parMapWorkers jobs (fun _ => ())
        (modularStep sp T (sol.map (root, ·)) cfg)
        (C.toList.map (·.1))
      match res with
      | .error e => nomatch e
      | .ok rs =>
        say "done"
        match rs.find? (·.2 != 0) with
        | none =>
          let note := Cached.axiomNote cfg (T.nonStdAxioms (sol.map fun _ => root))
          outLine s!"con-leche: accepted {rs.length} modules{note} ({modeTag})"
          return 0
        | some (m, c) =>
          diagLine s!"con-leche: {(rs.filter (·.2 != 0)).length} of {rs.length} modules not \
            accepted; the first in the graph's order: {m} ({modeTag})"
          return c

end ConLeche.Driver
