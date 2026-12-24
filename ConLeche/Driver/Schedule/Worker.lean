module

public import ConLeche.Cached.Config

@[expose] public section

/-!
# The scheduler's workers: what con-leche is to it

A job of the scheduler is a worker process, `con-leche --olean --module --jobs=T` of the binary
itself on one module (`workerArgs`; the module last, spelled by `spell`, which is also how the
scheduler finds the worker in `/proc`).  This module holds what is particular to that worker,
all of it pure:

* **its command line** (`workerArgs`) and its stack size (`stackEnv`, `stackUsed`), and the
  commands a user runs to check a closure without
  the scheduler (`commandLines`, `--schedule-commands`), shell-quoted (`shellQuote`);
* **what it printed** (`workerStats`, `reportedPeak`): its declarations (stdout's `accepted N
  declarations`), its parse and check phases (the `stats: phases:` line), its check pool's busy
  time and its slowest single check (the pool's `stats:` line and `slowest checks:`, printed only
  for a check of at least 10 s), and its own
  peak resident set (`stats: peak RSS`);
* **its verdict** (`exitVerdict`): its exit code (0 accept, 1 reject, 2 decline, 3 error), or
  what ended it otherwise (DESIGN #569): `Child.tryWait` returns 128 + the signal for a signalled
  child and a worker's own codes are 0 to 3, so a code above 128 is the signal `c - 128`.
  `stack` is SIGABRT with `Stack overflow detected` on the worker's stderr (Lean's
  `segv_handler`: the declaration needs a larger stack, `--worker-stack-size`, which the
  scheduler passes as the worker's `LEAN_STACK_SIZE_KB`, `stackEnv`; the finish line adds the hint); `oom-kill` is SIGKILL while the `oom_kill` counter of the
  nearest cgroup with a memory limit (`memory.events`, found through `/proc/self/cgroup`) rose
  since the last look; any other signal reads `signal 11 (SIGSEGV)` (the number alone for an
  unnamed one), and a code between 4 and 128 `exit N`.  The scheduler's own verdicts are
  `timeout` and `memory`.
-/

namespace ConLeche.Driver.Schedule

open ConLeche

/-- A component in `«»`. -/
def spellComp (c : String) : String := "«" ++ c ++ "»"

/-- A module's name as the command line spells it, each component escaped.  It reads back as
the module where the module is a `safeModName`, as every module the scheduler checks is
(`parseModName_spell`, `ConLeche/Verify/Driver/Spell.lean`). -/
def spell : Name → String
  | .anonymous => ""
  | .str .anonymous s => spellComp s
  | .str p s => spell p ++ "." ++ spellComp s
  | .num .anonymous n => spellComp (toString n)
  | .num p n => spell p ++ "." ++ spellComp (toString n)

/-- **The flags of a lookup**: `--search-path=D`, or with trusted directories `T`,
`--trusted-search-path=T --search-path=D` (each colon-separated). -/
def pathArgs (trusted dirs : String) : Array String :=
  if trusted.isEmpty then #["--search-path=" ++ dirs]
  else #["--trusted-search-path=" ++ trusted, "--search-path=" ++ dirs]

/-- The configuration's flags, as the workers get them. -/
def configArgs (cfg : ConLeche.Cached.Config) : Array String :=
  #[cfg.mode.flag, s!"--max-nat-size={cfg.maxNatSize}"] ++
    (if cfg.loopPartialEval then #[] else #["--no-loop-partial-evaluation"]) ++
    if cfg.allowAxioms then #["--allow-axioms"] else #[]

/-- The configuration as the log records it: the flags the workers get. -/
def configText (cfg : ConLeche.Cached.Config) : String := " ".intercalate (configArgs cfg).toList

/-- **A worker's arguments** at module `m`: `--olean --module`, `--jobs=T` where `jobs` is
`some T`, the configuration's flags (`configArgs`), the lookup's flags `paths` (`pathArgs`), then `--` and
`spell m` last. -/
def workerArgs (cfg : ConLeche.Cached.Config) (paths : Array String) (jobs : Option Nat)
    (m : Name) : Array String :=
  #["--olean", "--module"] ++ (match jobs with | some t => #[s!"--jobs={t}"] | none => #[]) ++
    configArgs cfg ++ paths ++ #["--", spell m]

/-- **The compare worker's arguments** at challenge `c` and solution `s` (tasks #608, #619):
`--olean --module --compare`, as `workerArgs`, then `--`, `spell c` and `spell s`. -/
def cmpWorkerArgs (cfg : ConLeche.Cached.Config) (paths : Array String)
    (jobs : Option Nat) (c s : Name) : Array String :=
  #["--olean", "--module", "--compare"] ++
    (match jobs with | some t => #[s!"--jobs={t}"] | none => #[]) ++
    configArgs cfg ++ paths ++ #["--", spell c, spell s]

/-- A word as a POSIX shell reads it back: as it is where it is not empty and holds only
letters, digits and `_-./=:,+@%`, else in single quotes, a `'` in it as `'\''`. -/
def shellQuote (s : String) : String :=
  let plain (c : Char) : Bool :=
    c.isAlphanum && c.toNat < 128 || "_-./=:,+@%".contains c
  if !s.isEmpty && s.all plain then s
  else "'" ++ "'\\''".intercalate (s.splitOn "'") ++ "'"

/-- A memory size in KiB: a number with a unit, `K`, `M`, `G` or `T` (KiB, MiB, GiB, TiB; the
lower-case letters too): `512M`, `40G`.  No unit is no size: a bare number could as well mean
bytes as MiB. -/
def parseSize (v : String) : Option Nat :=
  let unit : Option Nat := match v.back with
    | 'K' | 'k' => some 1
    | 'M' | 'm' => some 1024
    | 'G' | 'g' => some (1024 * 1024)
    | 'T' | 't' => some (1024 * 1024 * 1024)
    | _ => none
  match unit, (v.dropEnd 1).toString.toNat? with
  | some u, some n => some (n * u)
  | _, _ => none

/-- **The workers' stack size** (`--worker-stack-size`, KiB) as the change to a worker's
environment (`SpawnArgs.env`): `LEAN_STACK_SIZE_KB` set to it, which Lean's runtime reads at the
start for every thread's stack; nothing without the flag (the worker inherits the scheduler's
environment unchanged). -/
def stackEnv (stackKb : Option Nat) : Array (String × Option String) :=
  match stackKb with
  | some k => #[("LEAN_STACK_SIZE_KB", some (toString k))]
  | none => #[]

/-- **The stack size a worker runs at**, as the log records it (`verdictLine`'s last field) and
the `stack` verdict's retry rule compares it: the flag's KiB where `--worker-stack-size` is given,
else the `LEAN_STACK_SIZE_KB` the worker inherits (`inherited`, the scheduler's own), `-` where
that is unset (Lean's default). -/
def stackUsed (stackKb : Option Nat) (inherited : Option String) : String :=
  match stackKb with
  | some k => toString k
  | none => inherited.getD "-"

/-- **The commands that check a closure** (`--schedule-commands`), one line each, shell-quoted:
the graph check of `root` (`app --check-graph PATHS -- root`, `paths` the lookup's flags), then
one worker per module of `mods`, in the order given (`workerArgs` at each), each prefixed with
`LEAN_STACK_SIZE_KB=K ` where the workers' stack size `stackKb` (KiB) is given, the setting
`stackEnv` makes for the scheduler's own workers. -/
def commandLines (app : String) (paths : Array String) (root : Name) (cmp : Option Name)
    (mods : List Name) (args : Name → Array String) (stackKb : Option Nat := none) :
    List String :=
  let line (ws : Array String) : String := " ".intercalate (ws.toList.map shellQuote)
  let env := match stackKb with
    | some k => s!"LEAN_STACK_SIZE_KB={k} "
    | none => ""
  line (match cmp with
    | none => #[app, "--check-graph"] ++ paths ++ #["--", spell root]
    | some s => #[app, "--check-graph", "--compare"] ++ paths ++ #["--", spell root,
        spell s]) ::
    mods.map fun m => env ++ line (#[app] ++ args m)

/-- The usual signals' names. -/
def signalName (n : Nat) : Option String :=
  match n with
  | 1 => some "SIGHUP" | 2 => some "SIGINT" | 3 => some "SIGQUIT" | 4 => some "SIGILL"
  | 6 => some "SIGABRT" | 7 => some "SIGBUS" | 8 => some "SIGFPE" | 9 => some "SIGKILL"
  | 11 => some "SIGSEGV" | 13 => some "SIGPIPE" | 15 => some "SIGTERM"
  | _ => none

/-- **A worker's verdict** from its exit code `c` (`Child.tryWait`: 128 + the signal for a signalled
child), its stderr `diag`, and whether the cgroup's OOM-kill counter rose (read only for SIGKILL):
`0` to `3` as they are; above 128 `stack` (SIGABRT and `Stack overflow detected`), `oom-kill`
(SIGKILL and a rise), else `signal N (NAME)`; `exit N` between. -/
def exitVerdict (c : Nat) (diag : String) (oom : Bool) : String :=
  if c ≤ 3 then toString c
  else if c ≤ 128 then s!"exit {c}"
  else
    let s := c - 128
    if s == 6 && (diag.splitOn "Stack overflow detected").length > 1 then "stack"
    else if s == 9 && oom then "oom-kill"
    else match signalName s with
      | some n => s!"signal {s} ({n})"
      | none => s!"signal {s}"

/-- A size in KiB as `X.YZ GiB`, rounded down to 0.01 GiB (the worker's own format, `peakRss`). -/
def gibText (kib : Nat) : String :=
  let x := kib * 100 / 1048576
  s!"{x / 100}.{(x % 100) / 10}{x % 10} GiB"

/-- The peak a worker reported on its stderr (`con-leche: stats: peak RSS X.YZ GiB`, from
`peakRss`, exact to 0.01 GiB) in KiB, rounded up to the next KiB so `gibText` shows it again;
`none` where the worker wrote no such line (killed or crashed). -/
def reportedPeak (msg : String) : Option Nat :=
  let key := "con-leche: stats: peak RSS "
  (msg.splitOn "\n").findSome? fun l =>
    if l.startsWith key then
      match ((l.drop key.length).toString.splitOn " ").head?.map (·.splitOn ".") with
      | some [a, b] =>
        match a.toNat?, b.toNat? with
        | some a, some b => if b < 100
            then some ((a * 100 + b) * 1048576 / 100 + 1) else none
        | _, _ => none
      | _ => none
    else none

/-- Seconds as a worker prints them (`1.234s`, `0.3s`, `12.0`), in ms; `none` where it is no such
number. -/
def secsMs (s : String) : Option Nat :=
  let s := if s.endsWith "s" then (s.dropEnd 1).toString else s
  match s.splitOn "." with
  | [a] => a.toNat?.map (· * 1000)
  | [a, b] =>
    match a.toNat?, (String.ofList ((b.toList ++ ['0', '0', '0']).take 3)).toNat? with
    | some a, some f => if b.length ≤ 3 && b.all Char.isDigit then some (a * 1000 + f) else none
    | _, _ => none
  | _ => none

/-- What a finished worker printed of its work (each `none` where it printed nothing): its own
declarations (stdout, `con-leche: accepted N declarations`), its parse and check phases (ms,
`con-leche: stats: phases: parse P (index I), check C`), its check pool's busy time and its slowest
single check (ms, the pool's `con-leche: stats: check …: … busy B …` and `con-leche: stats:
slowest checks: D …` lines; the latter only where a check took at least 10 s), and in a run that
allows axioms whether it declares non-standard ones (stdout's accept line, `axiomNote`). -/
structure WorkerStats where
  decls : Option Nat := none
  parse : Option Nat := none
  check : Option Nat := none
  busy : Option Nat := none
  slowest : Option Nat := none
  axioms : Option Bool := none

/-- `workerStats` read from a worker's stdout `out` and stderr `diag`. -/
def workerStats (out diag : String) : WorkerStats := Id.run do
  let words (l : String) : Array String :=
    ((l.splitOn " ").filter (· != "")).toArray
  let mut s : WorkerStats := {}
  for l in out.splitOn "\n" do
    if l.startsWith "con-leche: accepted " then
      s := { s with decls := (words l)[2]?.bind String.toNat?,
                    axioms := if l.contains Cached.axiomsWith then some true
                      else if l.contains Cached.axiomsWithout then some false else none }
  for l in diag.splitOn "\n" do
    let ws := words l
    if l.startsWith "con-leche: stats: phases: " then
      s := { s with parse := ws[4]?.bind secsMs, check := ws[8]?.bind secsMs }
    else if l.startsWith "con-leche: stats: slowest checks: " then
      s := { s with slowest := some ((ws[4]?.bind secsMs).getD 0) }
    else if l.startsWith "con-leche: stats: check" then
      match ws.findIdx? (· == "busy") with
      | some i => s := { s with busy := ws[i + 1]?.bind secsMs }
      | none => pure ()
  return s

/-- The lines of a worker's stderr the scheduler passes on (for a verdict other than 0): all but
the empty ones and its statistics. -/
def passedOn (msg : String) : List String :=
  (msg.splitOn "\n").filter fun l => l != "" && !l.startsWith "con-leche: stats:"

/-- The hint after a `stack` verdict: the stack size `stackKb` the worker ran at (`stackUsed`:
KiB, or `-` for Lean's default). -/
def stackHint (m : Name) (stackKb : String) : String :=
  let now := if stackKb == "-" then "Lean's default" else s!"{stackKb} KiB"
  s!"con-leche: schedule: {m}: the worker overflowed its stack; rerun with a \
    larger --worker-stack-size (now {now}; a resumed run retries it once the size \
    differs)"

end ConLeche.Driver.Schedule
