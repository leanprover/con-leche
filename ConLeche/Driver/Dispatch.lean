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
  | stream (file : String) (mode : CheckMode) (maxNatSize : Nat) (pace : Pace) (jobs : Nat)
  /-- the import closure of root modules (`checkMainG` on `.oleans`) -/
  | oleans (searchPath : List System.FilePath) (roots : Array Name)
      (constants : Option (Array Name)) (mode : CheckMode) (maxNatSize : Nat) (pace : Pace)
      (jobs : Nat)
  /-- the import graph of root modules' closure (`Graph.checkGraphG`); `cmp`: the solution, the
  root a challenge whose header it is added to (`cmpExtra`, task #608), the challenge's closure
  read through the trusted path (`trusted`, none: the search path) -/
  | graph (trusted searchPath : List System.FilePath) (roots : List Name) (jobs : Nat)
      (cmp : Option Name)
  /-- every module of a closure, each against its context, in one process (`checkModularG`);
  `sol`: the solution of the root, a challenge compared with it (task #608) -/
  | modular (trusted searchPath : List System.FilePath) (root : Name) (sol : Option Name)
      (mode : CheckMode) (maxNatSize : Nat) (pace : Pace) (jobs : Nat)
  /-- every module of a closure, one worker process each (`scheduleG`, outside the theorem);
  `jobsGiven`: `--jobs` was given; `stackKb`: the workers' stack size, KiB -/
  | schedule (trusted searchPath : List System.FilePath) (root : Name) (cmp : Option Name)
      (opts : List String) (mode : CheckMode) (maxNatSize : Nat) (pace : Pace) (jobs : Nat)
      (jobsGiven : Bool) (stackKb : Option Nat)
  /-- a challenge and its solution, compared, and the solution's closure checked
  (`compareG`) -/
  | compare (r : CmpReq) (mode : CheckMode) (maxNatSize : Nat) (pace : Pace) (jobs : Nat)
  /-- two lean4export files, a challenge and its solution, compared, and the solution's file
  checked (`compareJsonG`) -/
  | compareJson (r : JCmpReq) (mode : CheckMode) (maxNatSize : Nat) (pace : Pace) (jobs : Nat)
  /-- one module against its context (`checkModuleG`), read through the trusted path, then the
  search path (`trusted` none: the search path alone) -/
  | module (trusted searchPath : List System.FilePath) (m : Name) (mode : CheckMode)
      (maxNatSize : Nat) (pace : Pace) (jobs : Nat)
  /-- a challenge against its solution, as one module of a modular run (`checkCmpModuleG`,
  task #608) -/
  | cmpModule (trusted searchPath : List System.FilePath) (c s : Name) (mode : CheckMode)
      (maxNatSize : Nat) (pace : Pace) (jobs : Nat)

/-- **A request run** by its driver; `ov`: the Lean version every `.olean` file is read as
(`--olean-version`; none: each header's), which only the reads of a module's files use. -/
def runReq {μ : Type → Type} [CheckerIO μ] (ov : Option String) : Req → μ UInt8
  | .stream file mode maxNatSize pace jobs => checkMainG (.ndjson file) mode maxNatSize pace jobs
  | .oleans sp roots cs mode maxNatSize pace jobs =>
    checkMainG (.oleans { path := sp, oleanVersion := ov } roots cs) mode maxNatSize pace jobs
  | .graph tp sp roots jobs cmp =>
    match cmp, roots with
    | some s, [c] => checkGraphCmpG ⟨c, s, tp, sp, none, ov⟩ jobs
    | _, _ => Graph.checkGraphG { path := sp, oleanVersion := ov } roots jobs
  | .modular _ sp root none mode maxNatSize pace jobs =>
    checkModularG { path := sp, oleanVersion := ov } root none (pure none) mode maxNatSize pace
      jobs
  | .modular tp sp root (some s) mode maxNatSize pace jobs =>
    let r : CmpReq := ⟨root, s, tp, sp, none, ov⟩
    checkModularG r.solRoots root (some s) (chalWalk r jobs) mode maxNatSize pace jobs
  | .schedule tp sp root cmp opts mode maxNatSize pace jobs jobsGiven stackKb =>
    scheduleG tp sp ov root cmp opts mode maxNatSize pace jobs jobsGiven stackKb
  | .compare r mode maxNatSize pace jobs => compareG r mode maxNatSize pace jobs
  | .compareJson r mode maxNatSize pace jobs => compareJsonG r mode maxNatSize pace jobs
  | .module tp sp m mode maxNatSize pace jobs => do
    let (R, T) ← workerTables (⟨m, m, tp, sp, none, ov⟩ : CmpReq).solRoots m
    checkModuleG (T.reads R) R m mode maxNatSize pace jobs
  | .cmpModule tp sp c s mode maxNatSize pace jobs => do
    let r : CmpReq := ⟨c, s, tp, sp, none, ov⟩
    let (R, T) ← workerTables r.solRoots c #[Graph.solutionImport s]
    checkCmpModuleG (T.reads R) R c s (chalWalk r jobs) mode maxNatSize pace jobs

end ConLeche.Driver
