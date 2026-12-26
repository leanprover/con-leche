module

public import ConLeche.Verify.Frontend.ModelIO
public import ConLeche.Driver.Cli
/- The tests below are EVALUATED, so the constants they name have to be
reachable from meta code too; a module needed at both levels is imported
twice. -/
meta import ConLeche.Verify.Frontend.ModelIO
meta import ConLeche.Driver.Cli

public section

/-!
# The binary's file operations against the model (tasks #424, #450)

The trust assumption of `ConLeche/Frontend/CheckerIO.lean` is that the
binary's file operations give the model's answers on a snapshot of the
files.  Here the snapshot of a few committed fixtures (`tests/e2e`), a
directory and a path that names nothing is taken with the runtime's
calls, and every operation of the binary's instance is compared with
the model's answer on it — the instance's definitions restated as data
(`model*`, each the model by `rfl`): a handle's reads in sequence, of
sizes that end inside, at and past the end of each file and read on
after it, the size, the bytes, existence, being a directory and the real path.  The folds over a
file's reads are compared with what the model's folds are
(`foldChunks_model`, `foldWindows_model`): the reads `readsFrom` and the
windows `windowsOf` of the snapshot's bytes.  The binary's exit codes
are the end-to-end fixtures' (`tests/e2e-expected.txt`), and a FIFO as
the input is `tests/arena.sh`'s.
-/

namespace ConLecheTests.CheckerIOTests

open ConLeche

/-- The names of a path's characters, cut at every `/` (`cur` the name so far). -/
def keyGo : List Char → List Char → List String
  | [], cur => [String.ofList cur]
  | c :: cs, cur => if c == '/' then String.ofList cur :: keyGo cs [] else keyGo cs (cur ++ [c])

/-- **A path as its names**, cut at every `/`, nothing dropped: the snapshot's absolute paths.
Two paths have the same names only where they are the same string, so every answer of the
runtime is one of the snapshot's, and a safe name appended to a path is appended to its
names (`keyOf_joinName`): the model's law holds of it. -/
def keyOf (p : System.FilePath) : List String := keyGo p.toString.toList []

theorem keyGo_append (l c : List Char) : ∀ cur, keyGo (l ++ '/' :: c) cur = keyGo l cur ++ keyGo c [] := by
  induction l with
  | nil => intro cur; simp [keyGo]
  | cons x xs ih =>
    intro cur
    simp only [List.cons_append, keyGo]
    split <;> simp [ih]

theorem keyGo_name : ∀ (c cur : List Char), '/' ∉ c → keyGo c cur = [String.ofList (cur ++ c)]
  | [], cur, _ => by simp [keyGo]
  | x :: xs, cur, h => by
    simp only [List.mem_cons, not_or] at h
    have hx : (x == '/') = false := by simpa using Ne.symm h.1
    simp only [keyGo, hx, Bool.false_eq_true, ite_false]
    rw [keyGo_name xs _ h.2]
    simp

theorem keyOf_joinName (p : System.FilePath) (c : String) (hc : safeName c = true) :
    keyOf (joinName p c) = keyOf p ++ [c] := by
  have hs : '/' ∉ c.toList := by
    intro h
    simp only [safeName, Bool.and_eq_true] at hc
    have := List.all_eq_true.mp hc.1.1.1.2 _ h
    simp [nameChar] at this
  simp only [keyOf, joinName, String.toList_append]
  have : ("/" : String).toList = ['/'] := by decide
  rw [this, List.append_assoc, List.singleton_append, keyGo_append, keyGo_name _ _ hs]
  simp

/-- **The snapshot of some files**, taken now: each path's real path,
whether it is a directory, and each regular file's bytes by its real
path; a path that names nothing has none.  Its absolute paths are the paths' names
(`keyOf`). -/
def snapshot (paths : List System.FilePath) : IO FS := do
  let mut real : Array (List String × System.FilePath) := #[]
  let mut dirs : Array (List String) := #[]
  let mut bytes : Array (System.FilePath × ByteArray) := #[]
  for p in paths do
    if ← p.pathExists then
      let r ← IO.FS.realPath p
      real := real.push (keyOf p, r)
      if ← p.isDir then dirs := dirs.push (keyOf p)
      else bytes := bytes.push (r, ← IO.FS.readBinFile p)
  let reals := real
  let ds := dirs
  let files := bytes
  return { abs := fun q => some (keyOf q),
           abs_joinName := fun p c hc => by simp [keyOf_joinName p c hc],
           realAt := fun k => (reals.find? (·.1 == k)).map (·.2),
           dirAt := fun k => ds.contains k,
           bytes := fun r => (files.find? (·.1 == r)).map (·.2) }

/-! ## The model's answers, as data -/

def modelPathExists (fs : FS) (p : System.FilePath) : Option Bool := some (fs.real p).isSome
def modelIsDir (fs : FS) (p : System.FilePath) : Option Bool := some (fs.dir p)
def modelRealPath (fs : FS) (p : System.FilePath) : Option System.FilePath := fs.real p
def modelReadBinFile (fs : FS) (p : System.FilePath) : Option ByteArray := fs.file p
def modelFileSize (fs : FS) (p : System.FilePath) : Option Nat := (fs.file p).map (·.size)
/-- The reads of a handle from the position `pos`, of the sizes `ns` in turn. -/
def modelReadsFrom (b : ByteArray) : Nat → List USize → List ByteArray
  | _, [] => []
  | pos, n :: ns =>
    b.extract pos (min (pos + n.toNat) b.size) :: modelReadsFrom b (min (pos + n.toNat) b.size) ns
/-- A file opened and read, `ns` bytes at a time. -/
def modelReads (fs : FS) (p : System.FilePath) (ns : List USize) : Option (List ByteArray) :=
  (fs.file p).map fun b => modelReadsFrom b 0 ns

example (fs : FS) (hs : HS) (p : System.FilePath) :
    (CheckerIO.pathExists p : ModelIO _) fs hs = ModelIO.ret (modelPathExists fs p) hs := rfl
example (fs : FS) (hs : HS) (p : System.FilePath) :
    (CheckerIO.isDir p : ModelIO _) fs hs = ModelIO.ret (modelIsDir fs p) hs := rfl
example (fs : FS) (hs : HS) (p : System.FilePath) :
    (CheckerIO.realPath p : ModelIO _) fs hs = ModelIO.ret (modelRealPath fs p) hs := rfl
example (fs : FS) (hs : HS) (p : System.FilePath) :
    (CheckerIO.readBinFile p : ModelIO _) fs hs = ModelIO.ret (modelReadBinFile fs p) hs := rfl
example (fs : FS) (hs : HS) (p : System.FilePath) :
    (CheckerIO.fileSize p : ModelIO _) fs hs = ModelIO.ret (modelFileSize fs p) hs := rfl
example (fs : FS) (hs : HS) (p : System.FilePath) (b : ByteArray) (hb : fs.file p = some b) :
    (CheckerIO.openRead p : ModelIO _) fs hs = ModelIO.ret (some hs.size) (hs.push (b, 0)) :=
  ModelIO.openRead_at hb hs
example (fs : FS) (hs : HS) (h pos : Nat) (b : ByteArray) (hh : hs[h]? = some (b, pos))
    (n : USize) :
    (CheckerIO.read (m := ModelIO) h n) fs hs =
      ModelIO.ret ((modelReadsFrom b pos [n]).head?)
        (hs.set! h (b, min (pos + n.toNat) b.size)) :=
  ModelIO.read_at hh n fs

/-- A model's answer, rendered: the value, or an exception (its value is
not compared, as the trust assumption has it). -/
def render {α : Type} (show_ : α → String) : Option α → String
  | some a => show_ a
  | none => "IO error"

/-- The binary's outcome, rendered as the model's is. -/
def renderIO {α : Type} (show_ : α → String) (x : IO α) : IO String := do
  match ← x.toBaseIO with
  | .ok a => pure (show_ a)
  | .error _ => pure "IO error"

def same (what a b : String) : IO Unit :=
  unless a == b do throw (IO.userError s!"{what}: the model and the binary differ:\n{a}\n{b}")

/-- The windows' fold with a recording step, in the model: each window's
chunk sizes and the size of the window handed to it as the next, then
the tail's size (what `ModelIO.foldWins` over `windowsOf` returns for
the step below). -/
def recordWins : List (Array ByteArray) → ByteArray → List (List Nat)
  | [], tail => [[tail.size]]
  | w :: ws, tail => [w.toList.map (·.size), [(ws.headD #[]).size]] ++ recordWins ws tail

def fixtures : List String :=
  ["tests/e2e/and_rec_def.ndjson", "tests/e2e/final_line_no_newline.ndjson",
   "tests/e2e/nat_ops.ndjson", "tests/e2e/malformed_midstream.ndjson",
   "tests/e2e/str_lit_declined.ndjson", "tests/e2e/nat_add_wrong.ndjson"]

#eval show IO Unit from do
  let missing := "tests/e2e/no_such_file.ndjson"
  let dir := "tests/e2e"
  let paths : List System.FilePath := (fixtures ++ [missing, dir]).map (⟨·⟩)
  let fs ← snapshot paths
  -- the file operations, against the model's answers
  for p in paths do
    same s!"pathExists {p}" (← renderIO toString (CheckerIO.pathExists p))
      (render toString (modelPathExists fs p))
    same s!"isDir {p}" (← renderIO toString (CheckerIO.isDir p))
      (render toString (modelIsDir fs p))
    same s!"realPath {p}" (← renderIO toString (CheckerIO.realPath p))
      (render toString (modelRealPath fs p))
    same s!"readBinFile {p}" (← renderIO (toString ·.toList) (CheckerIO.readBinFile p))
      (render (toString ·.toList) (modelReadBinFile fs p))
    same s!"fileSize {p}" (← renderIO toString (CheckerIO.fileSize p))
      (render toString (modelFileSize fs p))
    -- a handle's reads in sequence: ending inside, at and past the end,
    -- and on after it (a read buffer is the size asked for: the folds
    -- ask for at most 4 MiB)
    let size := (modelFileSize fs p).getD 0
    for ns in [[], [0, 0], [1, 1, 1], [5, 7, 100, 4096], [65536, 1], [size.toUSize - 3, 10, 10],
        [size.toUSize, 1], [size.toUSize + 1, 5], [size.toUSize - 1, 1, 1]] do
      same s!"reads {p} {ns}"
        (← renderIO (fun (a : Array ByteArray) => toString (a.toList.map (·.toList)))
          (do let h ← CheckerIO.openRead (m := IO) p; ns.toArray.mapM (CheckerIO.read h)))
        (render (fun (l : List ByteArray) => toString (l.map (·.toList))) (modelReads fs p ns))
  -- the folds over a file's reads: every read in order (`readsFrom`),
  -- and every window with the one handed to it as the next (`windowsOf`)
  let chunkStep (acc : List (List UInt8)) (c : ByteArray) :
      Except (List (List UInt8)) (List (List UInt8)) := .ok (acc ++ [c.toList])
  let winStep (acc : List (List Nat)) (w : Array ByteArray)
      (nxt : IO (Array ByteArray)) : IO (Except (List (List Nat)) (List (List Nat))) := do
    let n ← nxt
    pure (.ok (acc ++ [w.toList.map (·.size), [n.size]]))
  for p in paths do
    for csz in [1, 7, 64, 4096] do
      same s!"foldChunks {p} {csz}"
        (← renderIO toString (foldChunks p csz.toUSize [] chunkStep id : IO _))
        (render toString ((modelReadBinFile fs p).map fun b =>
          (readsFrom csz b 0).map (·.toList)))
      for w in [0, 1, 3] do
        same s!"foldWindows {p} {csz} {w}"
          (← renderIO toString (foldWindows p csz.toUSize w [] winStep
            (fun acc t => acc ++ [[t.size]]) : IO _))
          (render toString ((modelReadBinFile fs p).map fun b =>
            recordWins (windowsOf csz.toUSize w b).1 (windowsOf csz.toUSize w b).2))

/-! ## The command line (`--`): after it, everything is a file -/

example : (ConLeche.Driver.parseArgs ["--", "--help"] {}).files = #["--help"] := by
  simp [ConLeche.Driver.parseArgs, ConLeche.Driver.Args.closed]
#guard (ConLeche.Driver.parseArgs ["--", "-weird-name.ndjson"] {}).files == #["-weird-name.ndjson"]
#guard (ConLeche.Driver.parseArgs ["--", "-weird-name.ndjson"] {}).bad.isNone
#guard (ConLeche.Driver.parseArgs ["--jobs=2", "--", "--trusted", "--"] {}).files ==
  #["--trusted", "--"]
#guard (ConLeche.Driver.parseArgs ["--jobs=2", "--", "--trusted"] {}).jobs == some 2
#guard !ConLeche.Driver.helpWanted ["--", "--help"]
#guard ConLeche.Driver.helpWanted ["--help", "--", "x"]
#guard ConLeche.Driver.helpWanted ["x", "--help"]
-- The help fits a terminal, and names every flag `parseArgs` takes. It is
-- deliberately short: one line per option, details in OVERVIEW.md §0, no
-- explanations or measurements. Do not raise the line budget to fit prose;
-- a new option takes one line, and the budget grows by that line.
#guard (ConLeche.Driver.helpText.splitOn "\n").all (·.length ≤ 80)
#guard (ConLeche.Driver.helpText.splitOn "\n").length ≤ 52
#guard ["--verified", "--trusted", "--jobs=", "--max-nat-size=", "--progress", "--help",
    "--olean", "--search-path=", "--constant=", "--schedule", "--worker-stack-size=",
    "--olean-version=", "--[no-]loop-partial-evaluation", "--[no-]allow-axioms"].all
  (ConLeche.Driver.helpText.contains ·)
-- `--worker-stack-size=SIZE` (DESIGN #620): a size with a unit, in KiB, only with `--schedule`
#guard (ConLeche.Driver.parseArgs ["--olean", "--schedule", "--worker-stack-size=8G", "--", "M"]
  {}).workerStack == some 8388608
#guard (ConLeche.Driver.parseArgs ["--worker-stack-size=8G", "--schedule", "--", "M"]
  {}).bad.isNone
#guard (ConLeche.Driver.parseArgs ["--schedule", "--worker-stack-size=8388608", "--", "M"]
  {}).bad.isSome
#guard (ConLeche.Driver.parseArgs ["--schedule", "--worker-stack-size=0G", "--", "M"]
  {}).bad.isSome
#guard (ConLeche.Driver.parseArgs ["--olean", "--worker-stack-size=8G", "--", "M"]
  {}).bad == some "--worker-stack-size takes --schedule"
#guard (ConLeche.Driver.parseArgs ["--olean", "--worker-stack-size=8G", "M"]
  {}).bad == some "--worker-stack-size takes --schedule"

/-! ## The partial evaluation of loops (`--[no-]loop-partial-evaluation`) -/

#guard (ConLeche.Driver.parseArgs ["--", "f"] {}).config.loopPartialEval
#guard !(ConLeche.Driver.parseArgs ["--no-loop-partial-evaluation", "--", "f"] {}).config.loopPartialEval
#guard (ConLeche.Driver.parseArgs ["--no-loop-partial-evaluation", "--loop-partial-evaluation",
  "--", "f"] {}).config.loopPartialEval

/-! ## Non-standard axioms (`--[no-]allow-axioms`, task #683): off by default, the last flag
wins, and the verdict lines and the workers' arguments name it -/

#guard !(ConLeche.Driver.parseArgs ["--", "f"] {}).config.allowAxioms
#guard (ConLeche.Driver.parseArgs ["--allow-axioms", "--", "f"] {}).config.allowAxioms
#guard !(ConLeche.Driver.parseArgs ["--allow-axioms", "--no-allow-axioms", "--", "f"]
  {}).config.allowAxioms
#guard (ConLeche.Driver.parseArgs ["--", "f"] {}).config.tag == "--verified"
#guard (ConLeche.Driver.parseArgs ["--allow-axioms", "--", "f"] {}).config.tag
  == "--verified --allow-axioms"
#guard (ConLeche.Driver.parseArgs ["--allow-axioms", "--trusted", "--", "f"] {}).config.tag
  == "--trusted --allow-axioms"
-- an accept line says whether there are any, only where the run allows them
#guard ConLeche.Cached.axiomNote {} true == ""
#guard ConLeche.Cached.axiomNote { allowAxioms := true } true == ", with non-standard axioms"
#guard ConLeche.Cached.axiomNote { allowAxioms := true } false == ", without non-standard axioms"

/-! ## The maximum `Nat` size (`--max-nat-size`, `natOpRefusal`; official lean4#14849) -/

#guard (ConLeche.Driver.parseArgs ["--", "f"] {}).config.maxNatSize == 134217728
#guard (ConLeche.Driver.parseArgs ["--max-nat-size=16", "--", "f"] {}).config.maxNatSize == 16
#guard (ConLeche.Driver.parseArgs ["--max-nat-size=lots", "--", "f"] {}).bad.isSome
-- the official size measure: a word for a scalar, 8 bytes per started 64 bits
#guard [0, 1, 2 ^ 63, 2 ^ 64 - 1].all (ConLeche.natSizeBytes · == 8)
#guard ConLeche.natSizeBytes (2 ^ 64) == 16
#guard ConLeche.natSizeBytes (2 ^ 128) == 24
-- `2 ^ k` at the default maximum size: 8 bytes per unit of the exponent, so `2 ^ 2^24` and no further
#guard (ConLeche.Cached.natOpRefusal 134217728 .pow 2 16777216).isNone
#guard (ConLeche.Cached.natOpRefusal 134217728 .pow 2 16777217).isSome
-- a base `≤ 1` at any 32-bit exponent; a larger exponent never
#guard (ConLeche.Cached.natOpRefusal 134217728 .pow 1 4294967295).isNone
#guard (ConLeche.Cached.natOpRefusal 134217728 .pow 0 4294967295).isNone
#guard (ConLeche.Cached.natOpRefusal 134217728 .pow 1 4294967296).isSome
-- `a <<< b`: `0` shifts freely; otherwise size + b / 8 + 1 within the maximum size, b in 32 bits
#guard (ConLeche.Cached.natOpRefusal 0 .shiftLeft 0 (2 ^ 40)).isNone
#guard (ConLeche.Cached.natOpRefusal 134217728 .shiftLeft 1 1073741759).isNone
#guard (ConLeche.Cached.natOpRefusal 134217728 .shiftLeft 1 1073741760).isSome
#guard (ConLeche.Cached.natOpRefusal 134217728 .shiftLeft 1 4294967296).isSome
-- add/sub/mul are measured after computing; the others are not refused
#guard ConLeche.Cached.natResultRefused 16 .mul (.lit (.natVal (2 ^ 128)))
#guard !ConLeche.Cached.natResultRefused 16 .mul (.lit (.natVal (2 ^ 64)))
#guard !ConLeche.Cached.natResultRefused 16 .div (.lit (.natVal (2 ^ 128)))

-- the binary operation is found from its name (`NatBinOp.ofName?`), each of the fourteen,
-- and no other name
#guard [ConLeche.natAddName, ConLeche.natSubName, ConLeche.natMulName, ConLeche.natPowName,
    ConLeche.natBeqName, ConLeche.natBleName, ConLeche.natDivName, ConLeche.natModName,
    ConLeche.natGcdName, ConLeche.natLandName, ConLeche.natLorName, ConLeche.natXorName,
    ConLeche.natShiftLeftName, ConLeche.natShiftRightName].all fun n =>
  ((ConLeche.Cached.NatBinOp.ofName? n).map (·.name)) == some n
#guard (ConLeche.Cached.NatBinOp.ofName? ConLeche.natSuccName).isNone
#guard (ConLeche.Cached.NatBinOp.ofName? ConLeche.natPredName).isNone
#guard (ConLeche.Cached.NatBinOp.ofName? (ConLeche.natName.str "addd")).isNone
-- A `Nat` literal major premise over the maximum size is refused where it is converted to a
-- constructor, by the specification (`natMajorToCtor`) and by the cached twin, at the limit
-- and one word above it; `Nat.succ` of a literal still within it is the one below.
section MajorConversion

open ConLeche ConLeche.Cached

private def ax (n : Name) : ConstantInfo := .axiomInfo ⟨n, [], .sort .zero⟩

/-- an environment that stores the literal support -/
private def litEnv : Env := ⟨[ax natName, ax natZeroName, ax natSuccName], []⟩

private def isErr {α : Type} : Except CheckError α → Bool
  | .error _ => true
  | .ok _ => false

private def lit (n : Nat) : Expr := .lit (.natVal n)

private def cachedConv (limit : Nat) (n : Nat) : Except CheckError Expr :=
  (litToCtorIfNatI (mkFEnv litEnv) (lit n)).run' (CState.init { maxNatSize := limit })

-- the specification
#guard !isErr (natMajorToCtor { maxNatSize := 16 } litEnv (lit (2 ^ 64)))
#guard isErr (natMajorToCtor { maxNatSize := 8 } litEnv (lit (2 ^ 64)))
#guard !isErr (natMajorToCtor { maxNatSize := 8 } litEnv (lit (2 ^ 64 - 1)))
-- the refusal is the specification's `natNumeralTooBig`
#guard match natMajorToCtor { maxNatSize := 8 } litEnv (lit (2 ^ 64)) with
  | .error (.invalid m) => (match natNumeralTooBig with | .invalid m' => m == m' | _ => false)
  | _ => false
-- without the literal support the literal stays as it is
#guard !isErr (natMajorToCtor { maxNatSize := 8 } Env.empty (lit (2 ^ 64)))
-- anything else passes through
#guard !isErr (natMajorToCtor { maxNatSize := 0 } litEnv (.const natZeroName []))

-- the cached twin refuses at the same places, and answers what the specification answers
#guard !isErr (cachedConv 16 (2 ^ 64))
#guard isErr (cachedConv 8 (2 ^ 64))
#guard !isErr (cachedConv 8 (2 ^ 64 - 1))
#guard [0, 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 130].all fun n =>
  [8, 16, 24, 134217728].all fun limit =>
    (match cachedConv limit n, natMajorToCtor { maxNatSize := limit } litEnv (lit n) with
     | .ok a, .ok b => a == b
     | .error _, .error _ => true
     | _, _ => false)

-- the fast path of a loop (`loopRuleI`): a specialised recursor with the rules of `Nat`, a major
-- premise that is no constructor, and an answer of `whnf` that is a literal.  The literal is
-- refused over the limit, and fires the rule at it
private def natRules : List RecRule :=
  [⟨natZeroName, 0, .plain, .sort .zero⟩, ⟨natSuccName, 1, .plain, .sort .zero⟩]

private def natSpec : SpecRec :=
  { recN := natName.str "rec", us := [], k := 0, pre := #[], out := .const (natName.str "rec") [], mI := 0, rP := 0,
    isK := false, rules := natRules, nP := 0, isNat := true, root := 0 }

/-- the stub knot: `whnf` answers the literal `n` -/
@[instance_reducible] private def litStub (n : Nat) : CoreFnsC :=
  ⟨fun _ _ e => pure e, fun _ e => pure e, fun _ _ => pure (lit n), fun _ e => pure e,
    fun _ _ e => pure e, fun _ a _ => pure (a == a), fun _ a _ => pure (a == a)⟩

private def cachedRule (limit : Nat) (n : Nat) : Except CheckError (Option (RecRule × Array Expr)) :=
  (loopRuleI .verified (mkFEnv litEnv) (litStub n) 0 natSpec (.const (natName.str "x") [])).run'
    (CState.init { maxNatSize := limit })

#guard match cachedRule 8 (2 ^ 64 - 1) with | .ok (some _) => true | _ => false
#guard isErr (cachedRule 8 (2 ^ 64))
#guard match cachedRule 16 (2 ^ 64) with | .ok (some _) => true | _ => false
-- the refusal on its own
#guard isErr ((refuseBigMajorM (mkFEnv litEnv) (lit (2 ^ 64))).run' (CState.init { maxNatSize := 8 }))
#guard !isErr ((refuseBigMajorM (mkFEnv litEnv) (lit (2 ^ 64 - 1))).run'
  (CState.init { maxNatSize := 8 }))

end MajorConversion

-- An operation on literals at the head of a loop's rule (`whnfRuleLoopI`, task #690).  The loop's
-- result, `Nat.mul P 0` with `P` an operation that is refused, is applied to an argument: the spine has
-- three arguments, so the operation is unfolded and `P` never computed.  The specialised loop answers as
-- the plain one and the specification do, also where the loop is met in the head of the spine alone.
section LoopRuleFurther

open ConLeche ConLeche.Cached

private def nat : Expr := .const natName []
private def app (f : Expr) (as : List Expr) : Expr := as.foldl .app f
private def num (n : Nat) : Expr := .lit (.natVal n)
private def natRec (z s m : Expr) : Expr :=
  app (.const (natName.str "rec") [.succ .zero]) [.lam nat nat, z, .lam nat (.lam nat s), m]

/-- the basis of `Nat`, never a proposition as an install finds it (a loop over it is specialised only
then), and a `Nat.mul` by recursion on its second argument -/
private def mulEnv : Env :=
  let basis := natBasis.map fun
    | .indInfo cv caps => .indInfo cv { caps with neverZero := true }
    | c => c
  ⟨.defnInfo ⟨natMulName, [], .forallE nat (.forallE nat nat)⟩
    (.lam nat (.lam nat (natRec (.const natZeroName []) (.bvar 0) (.bvar 0)))) .abbrev :: basis, []⟩

private def refused : Expr := app (.const natPowName []) [num 2, num (2 ^ 40)]

/-- a loop of three rounds that returns `z`, applied to `args` -/
private def loopAt (z : Expr) (args : List Expr) : Expr := app (natRec z (.bvar 0) (num 3)) args

/-- `whnf` of `e` with the loops specialised or not, and whether one was. -/
private def cached (on : Bool) (e : Expr) : Except CheckError (Expr × Bool) :=
  (do return (← whnfI .verified (mkFEnv mulEnv) false 0 e, !(← get).loops.specs.isEmpty) : CheckCM _).run'
    (CState.init { loopPartialEval := on })

private def answers (e v : Expr) : Bool :=
  (match whnf {} false mulEnv 0 e with | .ok w => w == v | .error _ => false) &&
    [false, true].all fun on =>
      match cached on e with | .ok (w, spec) => w == v && spec == on | .error _ => false

private def refuses (e : Expr) : Bool :=
  (match whnf {} false mulEnv 0 e with | .ok _ => false | .error _ => true) &&
    [false, true].all fun on => match cached on e with | .ok _ => false | .error _ => true

#guard answers (loopAt (num 5) []) (num 5)
#guard answers (loopAt (app (.const natMulName []) [refused, num 0]) [num 7])
  (.app (.const natZeroName []) (num 7))
#guard answers (.app (.letE nat (num 1) (loopAt (app (.const natMulName []) [refused, num 0]) [])) (num 7))
  (.app (.const natZeroName []) (num 7))
-- without the further argument the operation is computed, and refused, by all three
#guard refuses (loopAt (app (.const natMulName []) [refused, num 0]) [])

/-- For each `n` in turn, in one state: the loop applied to `n` answers `0 n`, and whether its exit is then
stored normalised. -/
private def exitNormalised (ns : List Nat) : CheckCM (List (Bool × Bool)) :=
  ns.mapM fun n => do
    let e := loopAt (app (.const natMulName []) [refused, num 0]) [num n]
    let w ← whnfI .verified (mkFEnv mulEnv) false 0 e
    let l := (← get).loops
    pure (w == .app (.const natZeroName []) (num n), l.ruleC.contains (0, natZeroName, 1))

-- the exit fires once in each run of the loop: as it is stored the first time, normalised the second.
-- The runs above end at the first, so this is the one that reads the normalised operation.
#guard match (exitNormalised [7, 8]).run' (CState.init {}) with
  | .ok r => r == [(true, false), (true, true)]
  | .error _ => false

end LoopRuleFurther

/-- No flag: the verified mode. -/
example : (ConLeche.Driver.parseArgs ["--", "x"] {}).config.mode = .verified := by
  simp [ConLeche.Driver.parseArgs, ConLeche.Driver.Args.closed]

end ConLecheTests.CheckerIOTests
