module

public import ConLeche.Frontend.Paths

@[expose] public section

/-!
# The checker's file reads, as a type class with a model (task #450)

The driver's reads of the files are written against `CheckerIO m`, a
monad with the few file operations the checker needs, instead of
against `IO`; everything else the driver does at the runtime — output,
diagnostics, the clock, the persistent mark,
and every thread (the rounds parse's owners, the check pool) — is an `IO` action handed to the class's one escape,
`CheckerIO.liftIO`.  The same code runs at two instances:

* **`IO`** (`instCheckerIOIO`): the binary.  Each file operation is the
  runtime's own call (`System.FilePath.pathExists`, `System.FilePath.isDir`,
  `IO.FS.realPath`, `IO.FS.readBinFile`, a file's metadata, and a file handle,
  `IO.FS.Handle.mk` and `IO.FS.Handle.read`), and `liftIO` is the
  identity.
* **`ModelIO`**: a model, a NON-DETERMINISM monad over a file system
  snapshot `FS` (an absolute path for every path that names something, and
  at each absolute path a real path, whether it is a directory, and bytes for
  a regular file, by its real path) and
  the open handles `HS`
  (each a file's bytes and the position of its next read): an action is
  the set of its possible outcomes, a value or an exception and the
  handles after it, from the snapshot and the handles before it.  The
  file operations' outcomes are determined by the snapshot and the
  handles (an exception where the snapshot has no such file, its value
  not specified); `liftIO a` may have EVERY outcome, any value of its
  type or any exception, and leaves the handles as they were.  The model
  is reasoned about, not executed.

**What is proved, and what is trusted.**  The theorems
(`Driver.runArgs_accept`, `Driver.runArgs_olean_accept`,
`ConLeche.main_no_False`, `ConLeche.main_oleans_no_False`)
say: every outcome of `Driver.runArgs` in the model that is the exit code
0 implies the statement.  The binary's `main` is `enableAbortOnNonlinear`,
then the same generic `runArgs` at `IO`, then the flush and the exit with
the code it returned; those few lines are read, not proved, and the
theorems cover `runArgs`.  The code is computed by the generic code and returned outside `liftIO`
(were it `liftIO`'s result, the model would allow any).  A run of the
binary that exits 0 is one of the model's outcomes, with that code, if

1. the binary's file operations give the model's answers on one
   snapshot of the files during the run — the same value where the
   model has one, an exception where the model's outcome is one —
   including a handle's reads, which must return the model's slices: a
   read of `n` bytes is the next `n` bytes of the file, fewer only at its
   end (`IO.FS.Handle.read` is the C library's `fread`, which reads until
   it has them or the file ends); and the parallel map's threads
   (`parMapIO`) must give the sequential map's answer, which holds when
   the elements' actions only read files and compute, as `parMapIO`'s
   docstring argues, each reading only the handles it opened itself (the
   folds below open theirs and let none out); and the worker map's threads
   (`parMapWorkersIO`) likewise, each thread's state going only through
   its own elements' actions, which is all the model says of it;
2. the actions passed to `liftIO` do not change what the file operations
   see (none of them writes a file: they print, read the clock and
   `/proc/self/status`, start and join threads, and compute), and do not
   end the process with exit code 0.  An abnormal or nonzero end under
   `liftIO` (a panic's `abort()`, status 134) is harmless: that run has
   no exit 0 to explain.  What the code does today is stricter, and
   `tests/trust-surface.sh` checks it textually: `IO.Process.exit` is
   only in `main`, outside `runArgs`, last with the code `runArgs`
   returned and, before `runArgs` starts, with 3 if the abort variables
   cannot be set.  One request's `liftIO` action does more, and no theorem
   is about it: the scheduler (`--schedule`, `ConLeche/Driver/Schedule.lean`)
   starts worker processes of this binary, kills its own children, and
   appends to its log, a file no check reads; its exit code is that
   action's answer.  `tests/trust-surface.sh` confines processes, kills and
   file writes to `ConLeche/Driver/Schedule/Run.lean`; and
3. Lean's compiler and runtime run the code as written.

**Paths: the real files are a snapshot.**  Assumption (1) asks for one snapshot whose
answers are the binary's.  The snapshot answers by absolute path (`FS.abs`), with one law
(`FS.abs_joinName`): a safe name (`safeName`, `ConLeche/Frontend/Paths.lean`) appended to a
path with a `/` (`joinName`) is appended to its absolute path, whatever the path is.  The real
file system is such a snapshot because POSIX resolves a path from left to right: each name is
looked up in the directory its prefix names (POSIX.1-2024, XBD §4.16, pathname resolution), and
a safe name, which is not `.` or `..` and holds no `/`, names an entry of that directory.  So
take, for a path `q/c` with `c` a safe name, `abs` of `q` with `c` appended; for any other path
(a `..`-path, one ending in `.` or `/` or an unsafe name, a single name), the physical path of
what it names (no `.`, `..` or symbolic link in it), none where it names nothing; and for the
empty path the root (`/c` is the empty path with `c` appended).  Physical paths hold no `..`, so
a key formed this way never clashes with one naming another entry: at every absolute path the
snapshot answers what the runtime answers for that path, and for every path the binary asks
about, what the runtime answers for it.  The one exception is the empty path itself, which the
runtime does not resolve and the snapshot takes for the root; the binary asks about it only by
opening or reading it as a file (an empty command-line file), which fails on both, as the root
is no regular file (`searchPathOf` drops empty search-path entries).  A symbolic link is not
modelled: one in a search-path directory is an entry of that directory.

**Several processes.**  A statement about several runs of the binary (the import graph check,
`--check-graph`, and the per-module checks of the modules it numbers) is about each run's
outcomes on ONE snapshot: it assumes (1) to (3) of every run, with one snapshot for all of them,
that is, the files the runs read do not change between the first run's start and the last run's
end.  Nothing more is assumed of how the runs are started or scheduled (by hand, from the list
`--schedule-commands` prints, or by the scheduler `--schedule`): the statement is a composition
of what each run's exit 0 says, and no run reads another's result.  The one-process mode (`--modular`) is one run, and needs no more
than (1) to (3).

The argument is then plain: the generic code is the same at both
instances; at every file operation the binary's answer is, by (1) and
(2), the model's; at every `liftIO` the binary's answer is SOME value or
exception, and the model allows every one.  So, by induction along the
run, a run of the binary that reaches the exit with 0 has one of the
model's outcomes, and what is proved about all of those holds of it.  Where the driver needs a fact
about a `liftIO` result (the fold's accept), the result's type carries
it (`{ env // checkDecls … = .ok env }`), so every outcome the model
allows carries it too.

**Reading a file in pieces** is ordinary code over the class, not an
operation of it: `foldReads` steps through the reads of a handle in
order, `foldChunks` (the serial parse) and `foldWindows` (the rounds
parse: the reads cut at their last newlines, taken a window at a time)
are folds over it.  In the model they are folds over the snapshot's
bytes cut as the reads cut them (`ConLeche/Verify/Frontend/ModelIO.lean`).
-/

namespace ConLeche

/-! ## The sequential map with a stop -/

/-- **The sequential map with a stop**: `f` on the list in order, up to the
first `.error`, which is the result. -/
def mapExcept {m : Type → Type} [Monad m] {α β ε : Type} (f : α → m (Except ε β)) :
    List α → m (Except ε (List β))
  | [] => pure (.ok [])
  | x :: xs => do
    match ← f x with
    | .error e => pure (.error e)
    | .ok b =>
      match ← mapExcept f xs with
      | .error e => pure (.error e)
      | .ok bs => pure (.ok (b :: bs))

/-! ## Reading a stream: the cuts -/

/-- The last newline of `b` below `i`. -/
def lastNewlineBelow (b : @& ByteArray) : Nat → Option Nat
  | 0 => none
  | i + 1 => if b.get! i == 10 then some i else lastNewlineBelow b i

/-- **One read, cut at its last newline** (the windows' chunks): the
chunk of whole lines the read completes, with the bytes carried from
the reads before it in front, if the read holds a newline; and the
bytes after the last newline, carried into the next read (all of them,
the carried bytes and the read, when it holds none). -/
@[inline] def cutRead (pending buf0 : ByteArray) : Option ByteArray × ByteArray :=
  match lastNewlineBelow buf0 buf0.size with
  | none => (none, pending ++ buf0)
  | some k =>
    (some (if pending.isEmpty then buf0.extract 0 (k + 1)
      else pending ++ buf0.extract 0 (k + 1)), buf0.extract (k + 1) buf0.size)

/-- **The checker's file reads** (task #450): what the driver's reads of
the files need, and the escape `liftIO` for everything else.
`MonadExceptOf IO.Error`: an operation may fail, as the runtime's
does. -/
class CheckerIO (m : Type → Type) extends Monad m, MonadExceptOf IO.Error m where
  /-- whether the path names something (a file, a directory) -/
  pathExists : System.FilePath → m Bool
  /-- whether the path names a directory (through symbolic links) -/
  isDir : System.FilePath → m Bool
  /-- the path with every symbolic link resolved, absolute; throws where
  the path names nothing -/
  realPath : System.FilePath → m System.FilePath
  /-- a regular file's bytes; throws where there is none -/
  readBinFile : System.FilePath → m ByteArray
  /-- an open file: what `openRead` gives and `read` takes -/
  Handle : Type
  /-- **a regular file, opened for reading** at its start; throws where
  the path names none -/
  openRead : System.FilePath → m Handle
  /-- **the next bytes of an open file**: `n` of them, fewer at the end of
  the file (none there) -/
  read : Handle → (n : USize) → m ByteArray
  /-- the size of a regular file in bytes; throws where the path names
  none -/
  fileSize : System.FilePath → m Nat
  /-- **the parallel map with a stop**: the result is `mapExcept`'s, the
  first failure in the list's order the one returned, whatever the
  threads' interleaving (`jobs` is at most how many elements are in
  flight).  It is an operation because the elements' actions read files:
  an `IO` thread doing that cannot go through `liftIO`, whose model says
  nothing about it. -/
  parMapExcept : {α β ε : Type} → (jobs : Nat) → (α → m (Except ε β)) → List α →
    m (Except ε (List β))
  /-- **the parallel map with workers**: each worker has a state of its own, from `init`
  and its index, that goes through its elements in the order it claims them; the result
  is `mapExcept`'s, the first failure in the list's order the one returned, each element
  acted on at a state some worker can reach (`WorkerReach`), and beside it the workers'
  last states.  It claims one element at a time, so that a long element holds up one
  worker only, and is an operation for `parMapExcept`'s reason. -/
  parMapWorkers : {σ α β ε : Type} → (jobs : Nat) → (Nat → σ) →
    (σ → α → m (σ × Except ε β)) → List α → m (List σ × Except ε (List β))
  /-- **the escape**: an `IO` action that performs none of the operations
  above — output, diagnostics, the clock, threads; in the model, any
  outcome at all.  An explicit method on purpose: there is no
  `MonadLift IO m` instance, so `IO` is never lifted implicitly by a
  `←`, and every unverified call site spells `CheckerIO.liftIO` (the
  boundary stays visible and greppable). -/
  liftIO : {α : Type} → IO α → m α

/-! ## Reading a file in pieces: ordinary code over the class -/

/-- **The reads of a file, in order**: `rd` once for each of
`off = 0, csz, 2·csz, …` below `size`, each read handed to `step` with
the state, up to the first `.error`, which is the result; after the last
read, `fin` of the state.  No read at `csz = 0`.  The state is a plain
argument, so that it stays uniquely referenced across the step
(task #78). -/
@[specialize] def foldReads {m : Type → Type} [Monad m] {σ ρ : Type} (rd : m ByteArray)
    (csz size : Nat) (step : σ → ByteArray → m (Except ρ σ)) (fin : σ → m ρ)
    (off : Nat) (s : σ) : m ρ :=
  if _h : 0 < csz ∧ off < size then do
    match ← step s (← rd) with
    | .error r => pure r
    | .ok s => foldReads rd csz size step fin (min (off + csz) size) s
  else fin s
termination_by size - off
decreasing_by omega

/-- **The serial fold over a file's bytes**: `step` on every read of
`csz` bytes in order, from `init`, up to its first `.error`, which is
the result; at the end of the file, `fin` of the state.  The file's
size is read first: a path that names no regular file fails there.  The
file is opened here and read by no one else. -/
@[inline] def foldChunks {m : Type → Type} [CheckerIO m] {σ ρ : Type} (p : System.FilePath)
    (csz : USize) (init : σ) (step : σ → ByteArray → Except ρ σ) (fin : σ → ρ) : m ρ := do
  let size ← CheckerIO.fileSize p
  let h ← CheckerIO.openRead p
  foldReads (CheckerIO.read h csz) csz.toNat size
    (fun s c => pure (step s c)) (fun s => pure (fin s)) 0 init

/-- The windows' fold state: the caller's state, the last full window
not yet stepped, the chunks gathered for the next window, the bytes
after the last newline read. -/
abbrev WinBuf (σ : Type) := σ × Option (Array ByteArray) × Array ByteArray × ByteArray

/-- One read of the windows' fold: cut at its last newline (`cutRead`),
its chunk, if any, gathered; when `w` chunks are gathered they are the
next full window, and the full window before it is stepped, handed this
one as the window to come. -/
@[inline] def winRead {m : Type → Type} [Monad m] {σ ρ : Type} (w : Nat)
    (step : σ → Array ByteArray → m (Array ByteArray) → m (Except ρ σ)) :
    WinBuf σ → ByteArray → m (Except ρ (WinBuf σ))
  | (s, prev, acc, pending), r =>
    match cutRead pending r with
    | (none, p) => pure (.ok (s, prev, acc, p))
    | (some c, p) =>
      let acc := acc.push c
      if w ≤ acc.size then
        match prev with
        | none => pure (.ok (s, some acc, #[], p))
        | some pw => do
          match ← step s pw (pure acc) with
          | .error r => pure (.error r)
          | .ok s => pure (.ok (s, some acc, #[], p))
      else pure (.ok (s, prev, acc, p))

/-- The last chunks gathered, a window of their own unless there are
none, stepped as the last window. -/
@[inline] def winLast {m : Type → Type} [Monad m] {σ ρ : Type}
    (step : σ → Array ByteArray → m (Array ByteArray) → m (Except ρ σ))
    (fin : σ → ByteArray → ρ) (s : σ) (acc : Array ByteArray) (pending : ByteArray) : m ρ :=
  if acc.isEmpty then pure (fin s pending)
  else do
    match ← step s acc (pure #[]) with
    | .error r => pure r
    | .ok s => pure (fin s pending)

/-- The windows' fold's end: the full window not yet stepped, handed the
last chunks as the window to come, then those. -/
@[inline] def winEnd {m : Type → Type} [Monad m] {σ ρ : Type}
    (step : σ → Array ByteArray → m (Array ByteArray) → m (Except ρ σ))
    (fin : σ → ByteArray → ρ) : WinBuf σ → m ρ
  | (s, none, acc, pending) => winLast step fin s acc pending
  | (s, some pw, acc, pending) => do
    match ← step s pw (pure acc) with
    | .error r => pure r
    | .ok s => winLast step fin s acc pending

/-- **The fold over a file's windows**: the file read in reads of `csz`
bytes, each cut at its last newline (`cutRead`), and the chunks of whole
lines taken `w` at a time; `step` on every window in order, handed
besides the next window to come (an empty array after the last), up to
its first `.error`; at the end, `fin` of the state and the bytes after
the file's last newline.  Sequential: a window is stepped once the next
one has been read.  No window at `w = 0`.  The file is opened here and
read by no one else. -/
@[inline] def foldWindows {m : Type → Type} [CheckerIO m] {σ ρ : Type} (p : System.FilePath)
    (csz : USize) (w : Nat) (init : σ)
    (step : σ → Array ByteArray → m (Array ByteArray) → m (Except ρ σ))
    (fin : σ → ByteArray → ρ) : m ρ := do
  let size ← CheckerIO.fileSize p
  if w = 0 then return fin init .empty
  let h ← CheckerIO.openRead p
  foldReads (CheckerIO.read h csz) csz.toNat size
    (winRead w step) (winEnd step fin) 0 (init, none, #[], .empty)

/-! ## The model -/

/-- **A file system snapshot.**  Every path has an absolute path (`abs`), a list of names, or
none where it names nothing, and what the snapshot says of a path it says of its absolute path:
its real path (`realAt`), whether it is a directory (`dirAt`), and a regular file's bytes, by
its real path (`bytes`).  The one law (`abs_joinName`) is what appending a safe name does: the
absolute path of `d/c` is `d`'s with `c` appended, whatever `d` is (with `..` in it, or a
trailing `/`).  Nothing else relates paths: the absolute path of a `..`-path, or of a path not
ending in a safe name, is arbitrary, and a directory's answer says nothing of the paths below
it, so what the checker concludes from one (where a module's root is, task #511) it concludes
by definition. -/
structure FS where
  /-- the absolute path of a path, `none` where it names nothing -/
  abs : System.FilePath → Option (List String)
  /-- **the law**: a safe name appended to a path is appended to its absolute path -/
  abs_joinName : ∀ p c, safeName c = true → abs (joinName p c) = (abs p).map (· ++ [c])
  /-- the real path of what an absolute path names, `none` where nothing is -/
  realAt : List String → Option System.FilePath
  /-- whether an absolute path names a directory -/
  dirAt : List String → Bool
  /-- a regular file's bytes, by its real path; `none` for a directory or
  anything else that is not a readable regular file -/
  bytes : System.FilePath → Option ByteArray

/-- The real path at an absolute path. -/
def FS.realOf (fs : FS) (a : Option (List String)) : Option System.FilePath := a.bind fs.realAt

/-- Whether an absolute path names a directory. -/
def FS.dirOf (fs : FS) (a : Option (List String)) : Bool := a.any fs.dirAt

/-- A regular file's bytes at an absolute path. -/
def FS.fileOf (fs : FS) (a : Option (List String)) : Option ByteArray :=
  (fs.realOf a).bind fs.bytes

/-- The real path of a path that names something. -/
def FS.real (fs : FS) (p : System.FilePath) : Option System.FilePath := fs.realOf (fs.abs p)

/-- Whether a path names a directory. -/
def FS.dir (fs : FS) (p : System.FilePath) : Bool := fs.dirOf (fs.abs p)

/-- A regular file's bytes by any path to it. -/
def FS.file (fs : FS) (p : System.FilePath) : Option ByteArray := fs.fileOf (fs.abs p)

/-- **The model's open handles**: each a file's bytes and the position of
its next read; a handle is its index. -/
abbrev HS := Array (ByteArray × Nat)

/-- **The model's monad**: an action is the set of its possible
outcomes on a snapshot from the open handles before it — a value or an
exception, and the open handles after it.  A run that does not end has
no outcome (no loop of the driver needs one: they all terminate). -/
def ModelIO (α : Type) : Type := FS → HS → Except IO.Error α → HS → Prop

instance : Monad ModelIO where
  pure a := fun _ hs o hs' => o = .ok a ∧ hs' = hs
  bind x f := fun fs hs o hs'' => (∃ a hs', x fs hs (.ok a) hs' ∧ f a fs hs' o hs'') ∨
    (∃ e, o = .error e ∧ x fs hs (.error e) hs'')

instance : MonadExceptOf IO.Error ModelIO where
  throw e := fun _ hs o hs' => o = .error e ∧ hs' = hs
  tryCatch x h := fun fs hs o hs' => (∃ a, o = .ok a ∧ x fs hs (.ok a) hs') ∨
    (∃ e hs₁, x fs hs (.error e) hs₁ ∧ h e fs hs₁ o hs')

/-- **`v` is a value the action can give**: a value outcome of it, from
some open handles to some.  What the specifications of the `.olean`
reads say of an action whose answer does not depend on the handles. -/
def ModelIO.CanGive {α : Type} (x : ModelIO α) (fs : FS) (v : α) : Prop :=
  ∃ hs hs', x fs hs (.ok v) hs'

/-- An outcome determined by a snapshot's answer: the value where there
is one, some exception where there is none. -/
def ModelIO.answer {α : Type} : Option α → Except IO.Error α → Prop
  | some a, o => o = .ok a
  | none, o => ∃ e, o = .error e

/-- A determined outcome: the answer, and the open handles `hs₁` after
it. -/
def ModelIO.ret {α : Type} (a : Option α) (hs₁ : HS) : Except IO.Error α → HS → Prop :=
  fun o hs' => ModelIO.answer a o ∧ hs' = hs₁

/-- **The states a worker of the worker map can be in**: where it starts, and what an
element's action leaves.  This is all the model says of them, so that what the map
concludes of its elements holds at every state the threads can make. -/
inductive WorkerReach {σ α β ε : Type} (init : Nat → σ) (f : σ → α → ModelIO (σ × Except ε β))
    (fs : FS) : σ → Prop where
  | init (w : Nat) : WorkerReach init f fs (init w)
  | step {s s' : σ} {x : α} {r : Except ε β} {hs hs' : HS} : WorkerReach init f fs s →
      f s x fs hs (.ok (s', r)) hs' → WorkerReach init f fs s'

/-- An element of the worker map: its action at a state some worker can reach. -/
def workerElem {σ α β ε : Type} (init : Nat → σ) (f : σ → α → ModelIO (σ × Except ε β)) (x : α) :
    ModelIO (Except ε β) := fun fs hs o hs' =>
  ∃ s, WorkerReach init f fs s ∧
    match o with
    | .ok r => ∃ s', f s x fs hs (.ok (s', r)) hs'
    | .error e => f s x fs hs (.error e) hs'

/-- **The model of the worker map**: the sequential map of `workerElem`, and states some
worker can reach. -/
def workerMap {σ α β ε : Type} (init : Nat → σ) (f : σ → α → ModelIO (σ × Except ε β))
    (xs : List α) : ModelIO (List σ × Except ε (List β)) := fun fs hs o hs' =>
  match o with
  | .ok (ss, r) => (∀ s ∈ ss, WorkerReach init f fs s) ∧
      mapExcept (workerElem init f) xs fs hs (.ok r) hs'
  | .error e => mapExcept (workerElem init f) xs fs hs (.error e) hs'

/-- The model's open: a new handle, at the file's start. -/
def ModelIO.openRead (p : System.FilePath) : ModelIO Nat := fun fs hs =>
  match fs.file p with
  | some b => ModelIO.ret (some hs.size) (hs.push (b, 0))
  | none => ModelIO.ret none hs

/-- The model's read: the slice of the file from the handle's position,
`n` bytes long or up to the end of the file, and the position moved past
it. -/
def ModelIO.read (h : Nat) (n : USize) : ModelIO ByteArray := fun _ hs =>
  match hs[h]? with
  | some (b, pos) =>
    ModelIO.ret (some (b.extract pos (min (pos + n.toNat) b.size)))
      (hs.set! h (b, min (pos + n.toNat) b.size))
  | none => ModelIO.ret none hs

/-- **The model**: every file operation is determined by the snapshot and
the open handles; a read is the slice of the file's bytes from the
handle's position, cut at the end of the file (`min (pos + n) b.size`);
`liftIO` may have any outcome and leaves the handles as they were. -/
instance : CheckerIO ModelIO where
  pathExists p := fun fs hs => ModelIO.ret (some (fs.real p).isSome) hs
  isDir p := fun fs hs => ModelIO.ret (some (fs.dir p)) hs
  realPath p := fun fs hs => ModelIO.ret (fs.real p) hs
  readBinFile p := fun fs hs => ModelIO.ret (fs.file p) hs
  Handle := Nat
  openRead p := ModelIO.openRead p
  read h n := ModelIO.read h n
  fileSize p := fun fs hs => ModelIO.ret ((fs.file p).map (·.size)) hs
  parMapExcept _ f xs := mapExcept f xs
  parMapWorkers _ init f xs := workerMap init f xs
  liftIO _ := fun _ hs _ hs' => hs' = hs

/-! ## The binary's instance -/

/-- **A regular file, opened for reading, at `IO`**: the metadata says it
is one (a directory opens, and fails only at its first read), then the
runtime's handle. -/
def openReadIO (p : System.FilePath) : IO IO.FS.Handle := do
  let md ← System.FilePath.metadata p
  if md.type == .file then IO.FS.Handle.mk p .read
  else throw (.inappropriateType (some p.toString) 21 "not a regular file")

/-- One share of `parMapIO`: the elements at the given indices in order,
up to the first failure, which is returned with its index (`.error`: an
exception, `.ok`: an `.error` value). -/
def parShare {α β ε : Type} (f : α → IO (Except ε β)) (xs : Array α) :
    List Nat → Array β → IO (Array β × Option (Nat × Except IO.Error ε))
  | [], acc => pure (acc, none)
  | i :: is, acc => do
    match xs[i]? with
    | none => parShare f xs is acc
    | some x =>
      match ← (f x).toBaseIO with
      | .error ioe => pure (acc, some (i, .error ioe))
      | .ok (.error e) => pure (acc, some (i, .ok e))
      | .ok (.ok b) => parShare f xs is (acc.push b)

/-- **The parallel map with a stop, on threads**: at one job the
sequential map itself; above, the elements dealt round-robin to
`min jobs n` dedicated threads, each running its share in order up to
its first failure.  The result is the sequential map's: the first
failure in the list's order is the least index any share stopped at
(every element before it is in a share that stopped later, or not at
all, so it succeeded), and without one the shares' results put back in
order (element `i` is element `i / w` of share `i % w`).  An
exception at that index is thrown again. -/
def parMapIO {α β ε : Type} (jobs : Nat) (f : α → IO (Except ε β)) (xs : List α) :
    IO (Except ε (List β)) := do
  if jobs ≤ 1 || xs.length ≤ 1 then return ← mapExcept f xs
  let arr := xs.toArray
  let w := min jobs arr.size
  let tasks ← (List.range w).toArray.mapM fun k =>
    IO.asTask (prio := .dedicated)
      (parShare f arr ((List.range arr.size).filter (· % w == k)) #[])
  let mut parts : Array (Array β) := Array.mkEmpty w
  let mut first : Option (Nat × Except IO.Error ε) := none
  for t in tasks do
    let (bs, stop) ← IO.ofExcept (← IO.wait t)
    parts := parts.push bs
    if let some (i, e) := stop then
      first := match first with
        | some (j, e') => if j < i then some (j, e') else some (i, e)
        | none => some (i, e)
  match first with
  | some (_, .error ioe) => throw ioe
  | some (_, .ok e) => return .error e
  | none =>
    return .ok ((List.range arr.size).filterMap fun i => (parts[i % w]?).bind (·[i / w]?))

/-- The first failure of two, by index. -/
def firstStop {ε : Type} : Option (Nat × Except IO.Error ε) → Nat × Except IO.Error ε →
    Option (Nat × Except IO.Error ε)
  | some (j, e'), (i, e) => if j < i then some (j, e') else some (i, e)
  | none, x => some x

/-- One worker of `parMapWorkersIO`: claim ONE element off the shared counter, act on it,
repeat until the counter is past the elements or past a failure (`limit`, which a failure
lowers to its index): every element below the first failure was claimed before it, by the
worker that finishes it.  The fuel is exact: every claim advances the counter. -/
def parWorker {σ α β ε : Type} (f : σ → α → IO (σ × Except ε β)) (xs : Array α)
    (next limit : IO.Ref Nat) (init : σ) : Nat → σ → Array (Nat × β) →
      Option (Nat × Except IO.Error ε) →
      IO (σ × Array (Nat × β) × Option (Nat × Except IO.Error ε))
  | 0, s, acc, stop => pure (s, acc, stop)
  | fuel + 1, s, acc, stop => do
    let i ← next.modifyGet fun a => (a, a + 1)
    match xs[i]? with
    | none => pure (s, acc, stop)
    | some x =>
      if i < (← limit.get) then
        match ← (f s x).toBaseIO with
        | .error ioe =>
          limit.modify (min · i)
          parWorker f xs next limit init fuel init acc (firstStop stop (i, .error ioe))
        | .ok (s, .error e) =>
          limit.modify (min · i)
          parWorker f xs next limit init fuel s acc (firstStop stop (i, .ok e))
        | .ok (s, .ok b) => parWorker f xs next limit init fuel s (acc.push (i, b)) stop
      else pure (s, acc, stop)

/-- **The worker map, on threads**: `max 1 (min jobs n)` dedicated threads, always a thread
of its own for each, whatever the count (the elements' allocations come out of the
running thread's heap).  The result is the sequential map's, by `parMapIO`'s argument: the
first failure in the list's order is the least index any worker stopped at, and every
element before it finished.  A thread's state goes through its own elements alone. -/
def parMapWorkersIO {σ α β ε : Type} (jobs : Nat) (init : Nat → σ) (f : σ → α → IO (σ × Except ε β))
    (xs : List α) : IO (List σ × Except ε (List β)) := do
  let arr := xs.toArray
  let w := max 1 (min jobs arr.size)
  let next ← IO.mkRef 0
  let limit ← IO.mkRef arr.size
  let tasks ← (List.range w).toArray.mapM fun k =>
    IO.asTask (prio := .dedicated)
      (parWorker f arr next limit (init k) (arr.size + 1) (init k) #[] none)
  let mut states : List σ := []
  let mut tab : Array (Option β) := Array.replicate arr.size none
  let mut first : Option (Nat × Except IO.Error ε) := none
  for t in tasks do
    let (s, bs, stop) ← IO.ofExcept (← IO.wait t)
    states := s :: states
    tab := bs.foldl (fun tab (k, b) => tab.set! k (some b)) tab
    if let some x := stop then
      first := firstStop first x
  match first with
  | some (_, .error ioe) => throw ioe
  | some (_, .ok e) => return (states, .error e)
  | none => return (states, .ok (tab.toList.filterMap id))

/-- **The binary's instance**: the runtime's calls; `liftIO` the identity. -/
instance instCheckerIOIO : CheckerIO IO where
  pathExists p := p.pathExists
  isDir p := p.isDir
  realPath p := IO.FS.realPath p
  readBinFile p := IO.FS.readBinFile p
  Handle := IO.FS.Handle
  openRead p := openReadIO p
  read h n := h.read n
  fileSize p := do
    let md ← System.FilePath.metadata p
    if md.type == .file then pure md.byteSize.toNat
    else throw (.inappropriateType (some p.toString) 21 "not a regular file")
  parMapExcept jobs f xs := parMapIO jobs f xs
  parMapWorkers jobs init f xs := parMapWorkersIO jobs init f xs
  liftIO a := a

end ConLeche
