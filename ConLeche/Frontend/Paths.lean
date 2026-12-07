module

@[expose] public section

/-!
# Paths: one name appended to a directory, and the names that may be

The checker forms every path it reads below a search-path directory by appending names to
that directory, one at a time, with a `/` in between (`joinName`).  It never asks the
runtime to join paths (`System.FilePath./` replaces the directory by an absolute second
operand), and it appends only a safe name (`safeName`): one that names an entry of the
directory it is looked up in, whatever that directory is.  The file-system model's one law
(`FS.abs_joinName`, `ConLeche/Frontend/CheckerIO.lean`) is about such an append.
-/

namespace ConLeche

/-- **A character a safe name may hold**: an ASCII letter or digit, `_`, `'`, `!`, or `.`. -/
def nameChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
    c == '_' || c == '\'' || c == '!' || c == '.'

/-- **A Windows device name** (`CON`, `PRN`, `AUX`, `NUL`, `COM1` to `COM9`, `LPT1` to `LPT9`),
in any case, as the part of a name before its first `.`: Windows opens the device for such a
name in every directory.  (`CONIN$` and `CONOUT$` hold a `$`, which no safe name holds.) -/
def deviceName (cs : List Char) : Bool :=
  match (cs.takeWhile (· != '.')).map Char.toUpper with
  | ['C', 'O', 'N'] | ['P', 'R', 'N'] | ['A', 'U', 'X'] | ['N', 'U', 'L'] => true
  | ['C', 'O', 'M', d] | ['L', 'P', 'T', d] => '1' ≤ d && d ≤ '9'
  | _ => false

/-- **A safe name**: 1 to 255 characters (POSIX's `NAME_MAX` on Linux), each a `nameChar`, the
first and the last not `.`, and not a Windows device name (`deviceName`).  It holds no `/` and
no `\`, is neither `.` nor `..` nor hidden, and does not end in a `.` (which Windows drops), so
it names an entry of the directory it is looked up in, and no two safe names that differ name
the same entry on a case-sensitive file system. -/
def safeName (c : String) : Bool :=
  let cs := c.toList
  1 ≤ cs.length && cs.length ≤ 255 && cs.all nameChar && cs.head? != some '.' &&
    cs.getLast? != some '.' && !deviceName cs

/-- **A safe component of a module name**: a safe name of at most 200 characters, so that the
name of each of the module's files (`M.olean`, `M.olean.server`, `M.olean.private`) is a safe
name too. -/
def safeComp (c : String) : Bool :=
  safeName c && c.toList.length ≤ 200

/-- **One name appended to a path**, with a `/` in between, whatever the path is (a search-path
directory is used as given: relative or absolute, with `..` or a trailing `/`). -/
def joinName (d : System.FilePath) (c : String) : System.FilePath :=
  ⟨d.toString ++ "/" ++ c⟩

end ConLeche
