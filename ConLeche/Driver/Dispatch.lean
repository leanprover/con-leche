module

public import ConLeche.Driver.Modular
public import ConLeche.Driver.Schedule
public import ConLeche.Driver.CompareJson

/-!
# What a run does, by its request, generic in the IO class (task #424)

`runArgs` (`ConLeche/Driver/Cli.lean`) reads its arguments into a request (`Req`): a
lean4export stream, the import closure of root modules from their `.olean` files, one module
checked alone against its context (`checkModuleG`, `ConLeche/Driver/Worker.lean`), or the
closure's import graph alone (`Graph.checkGraphG`, `ConLeche/Driver/Graph.lean`).  `runReq` runs the request's driver,
`checkMainG`, generic in the IO class: the binary runs it at `IO`
(`ConLeche/Driver/Cli.lean`, `Main.lean`), and `runArgs_accept`
(`ConLeche/Verify/Driver/Main.lean`) is about the whole run in the
model, at the arguments `-- <file>`.
-/

@[expose] public section

namespace ConLeche.Driver

open ConLeche

/-- **A run's request**: the driver and its configuration. -/
inductive Req where
  /-- a lean4export stream (`checkMainG` on `.ndjson`) -/
  | stream (file : String) (cfg : Cached.Config) (pace : Pace) (jobs : Nat)
  /-- the import closure of root modules (`checkMainG` on `.oleans`) -/
  | oleans (searchPath : List System.FilePath) (roots : Array Name)
      (constants : Option (Array Name)) (cfg : Cached.Config) (pace : Pace)
      (jobs : Nat)
  /-- the import graph of root modules' closure (`Graph.checkGraphG`); `cmp`: the solution, the
  root a challenge whose header it is added to (`cmpExtra`, task #608), the challenge's closure
  read through the trusted path (`trusted`, none: the search path) -/
  | graph (trusted searchPath : List System.FilePath) (roots : List Name) (jobs : Nat)
      (cmp : Option Name)
  /-- every module of a closure, each against its context, in one process (`checkModularG`);
  `sol`: the solution of the root, a challenge compared with it (task #608) -/
  | modular (trusted searchPath : List System.FilePath) (root : Name) (sol : Option Name)
      (cfg : Cached.Config) (pace : Pace) (jobs : Nat)
  /-- every module of a closure, one worker process each (`scheduleG`, outside the theorem);
  `jobsGiven`: `--jobs` was given; `stackKb`: the workers' stack size, KiB -/
  | schedule (trusted searchPath : List System.FilePath) (root : Name) (cmp : Option Name)
      (opts : List String) (cfg : Cached.Config) (pace : Pace) (jobs : Nat)
      (jobsGiven : Bool) (stackKb : Option Nat)
  /-- a challenge and its solution, compared, and the solution's closure checked
  (`compareG`) -/
  | compare (r : CmpReq) (cfg : Cached.Config) (pace : Pace) (jobs : Nat)
  /-- two lean4export files, a challenge and its solution, compared, and the solution's file
  checked (`compareJsonG`) -/
  | compareJson (r : JCmpReq) (cfg : Cached.Config) (pace : Pace) (jobs : Nat)
  /-- one module against its context (`checkModuleG`), read through the trusted path, then the
  search path (`trusted` none: the search path alone) -/
  | module (trusted searchPath : List System.FilePath) (m : Name) (cfg : Cached.Config) (pace : Pace) (jobs : Nat)
  /-- a challenge against its solution, as one module of a modular run (`checkCmpModuleG`,
  task #608) -/
  | cmpModule (trusted searchPath : List System.FilePath) (c s : Name) (cfg : Cached.Config) (pace : Pace) (jobs : Nat)

/-- **A request run** by its driver; `ov`: the Lean version every `.olean` file is read as
(`--olean-version`; none: each header's), which only the reads of a module's files use. -/
def runReq {μ : Type → Type} [CheckerIO μ] (ov : Option String) : Req → μ UInt8
  | .stream file cfg pace jobs => checkMainG (.ndjson file) cfg pace jobs
  | .oleans sp roots cs cfg pace jobs =>
    checkMainG (.oleans { path := sp, oleanVersion := ov } roots cs) cfg pace jobs
  | .graph tp sp roots jobs cmp =>
    match cmp, roots with
    | some s, [c] => checkGraphCmpG ⟨c, s, tp, sp, none, ov⟩ jobs
    | _, _ => Graph.checkGraphG { path := sp, oleanVersion := ov } roots jobs
  | .modular _ sp root none cfg pace jobs =>
    checkModularG { path := sp, oleanVersion := ov } root none (pure none) cfg pace
      jobs
  | .modular tp sp root (some s) cfg pace jobs =>
    let r : CmpReq := ⟨root, s, tp, sp, none, ov⟩
    checkModularG r.solRoots root (some s) (chalWalk r jobs) cfg pace jobs
  | .schedule tp sp root cmp opts cfg pace jobs jobsGiven stackKb =>
    scheduleG tp sp ov root cmp opts cfg pace jobs jobsGiven stackKb
  | .compare r cfg pace jobs => compareG r cfg pace jobs
  | .compareJson r cfg pace jobs => compareJsonG r cfg pace jobs
  | .module tp sp m cfg pace jobs => do
    let (R, T) ← workerTables (⟨m, m, tp, sp, none, ov⟩ : CmpReq).solRoots m
    checkModuleG (T.reads R) R m cfg pace jobs
  | .cmpModule tp sp c s cfg pace jobs => do
    let r : CmpReq := ⟨c, s, tp, sp, none, ov⟩
    let (R, T) ← workerTables r.solRoots c #[Graph.solutionImport s]
    checkCmpModuleG (T.reads R) R c s (chalWalk r jobs) cfg pace jobs

end ConLeche.Driver
