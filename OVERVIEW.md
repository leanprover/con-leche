# ConLeche: an overview of the proof

> **This document was written by an AI agent** (Claude, working with
> the maintainer), in contrast to [`README.md`](./README.md), which is
> human-written and states the main theorem and its corollary in the
> maintainer's own words, with its own links into the source.
> This one is a guided tour of the verification, from the binary that
> runs to the set-theoretic assumption it rests on, with links into the
> source on `master`.

## 0. Using the checker

`con-leche` checks the declarations of a Lean development, as the Lean
kernel does, and reports one verdict. It reads either an export file in
[`lean4export`](https://github.com/leanprover/lean4export)'s NDJSON
format, or compiled modules from their `.olean` files.

Only a run that exits with code 0 in the default mode (`--verified`),
and without `--allow-axioms`, carries the guarantee of
[§1](#1-what-is-proved). With `--allow-axioms`, a conditional guarantee
holds for some runs ([§8](#what-an-accept-with-allowed-axioms-shows)).

### Building

```
lake build con-leche
```

The binary is `.lake/build/bin/con-leche`. Lake takes the Lean toolchain
from the `lean-toolchain` file.

### Quick start

Check an export file:

```
con-leche Init.ndjson
```

Check a module and everything it imports, from `.olean` files:

```
con-leche --olean --search-path="$(lean --print-libdir)" Init
```

In a Lake project, after `lake build`, check a module of the project:

```
con-leche --olean --search-path="$(lake env printenv LEAN_PATH)" MyProject
```

On success, the last line of the output is the verdict, and the exit
code is 0:

```
con-leche: accepted 12 declarations (--verified)
```

`con-leche --help` prints every invocation form and option
([`helpText` in `ConLeche/Driver/Cli.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Driver/Cli.lean#L131)).

### Command-line rules

* An option's value follows an `=`: `--jobs=4`, not `--jobs 4`.
* Options and arguments can come in any order.
* `--` ends the options. Every argument after it is a file or module
  name, even if it starts with `-`.
* A usage error (an unknown option, a bad value, options that do not go
  together) exits with code 3 before the checker reads any input.
* Every setting is a command-line option. The checker has no
  configuration file.

### Input: a `lean4export` file

```
con-leche [OPTIONS] [--] FILE.ndjson
```

The run takes exactly one file and checks every declaration in it. The
checker reads the file once, front to back, and writes no temporary
files.

### Input: `.olean` files

```
con-leche [OPTIONS] --olean --search-path=DIRS [--] MODULE...
```

The run reads the named modules (`Init`, `Mathlib`) and all modules they
import, and checks every constant in them as one development. You do
not need `lean4export`. [§2](#the-olean-reader) describes the reader.

* `--olean`: read the arguments as module names, not as a file.
* `--search-path=DIRS`: the directories that hold the `.olean` files,
  separated by `:`, as in `LEAN_PATH`. Required. You can repeat the
  option; the lists add up. In a Lake project, take the search path
  from Lake: `--search-path="$(lake env printenv LEAN_PATH)"` covers the
  project, its dependencies and the toolchain (build the project
  first). For the toolchain's own modules alone, use
  `--search-path="$(lean --print-libdir)"`.
* `--constant=NAME`: check only the constant `NAME` and everything it
  mentions, not the whole import closure. Use it to check one theorem
  quickly. You can repeat the option. A name that the closure does not
  hold is an error (exit 3).
* `--olean-version=VERSION`: read every `.olean` file as Lean `VERSION`
  wrote it (`4.37.0`, `4.37.0-rc1`, `4.38.0-nightly-2026-12-03`), in place
  of the version its header names. It only says how to read the files,
  and the headers normally say it. A file whose format version is not
  the one `VERSION` writes is an error (exit 3): format 2 before 4.37.0
  and before nightly-2026-11-18, format 4 before 4.38.0 and before
  nightly-2026-12-09, format 5 otherwise. It also goes with
  `--check-graph`.

The checker finds a module as Lean does. It looks for the module's root
(the first component of its name) as a directory `Root/` or a file
`Root.olean` in the search path, and expects all files of the module in
that directory. It is stricter than Lean in one point: a root that two
different directories of the search path hold is an error (exit 3).
Listing the same directory twice is not.

In a module or constant name, write a component in `«»` to have it taken
literally, dots included: `Challenge.«12.34».«5»`. In a `--constant`
name, an unescaped component of digits is a number, as in
`_private.M.0.foo`.

Each component of a module name names a file or a directory, so it must
be a safe name: 1 to 200 ASCII letters, digits, `_`, `'`, `!` and `.`,
neither starting nor ending with `.`, and not a Windows device name
(`CON`, `PRN`, `AUX`, `NUL`, `COM1` to `COM9`, `LPT1` to `LPT9`, in any
case, before the first `.`). A module name with another component, or
with a number as a component, is invalid input (exit 1), on the command
line and in an import. This excludes `/`, `\`, `.`, `..` and the empty
component, so a module's files are always below the search-path
directory that holds its root.

The reader reads `.olean` format versions 2, 4 and 5 and declines a file
of another version (exit 2). It takes a module's constants from the
`constants` array of its module data. It does not read the prefix trees
over the constant names that Lean v4.37 and later store beside them,
although Lean's import looks constants up in those trees.

The header's Lean version string says how an inductive type is stored.
Format 2, and format 4 from a release or release candidate below 4.38.0
or a nightly before 2026-12-03, store no feature flags. Any other
version, including one the reader cannot parse, is read in the newest
layout, with the flags. Format 2 has no flags and format 5 always has
them, whatever the version says.

A `Nat` of 2^63 or more is stored as a big number:

* Formats 2 and 4 store it as a GMP number. The reader reads only files
  of a Lean built with GMP, and declines others (exit 2).
* Format 5 stores the number's 64-bit digits, least significant first.
  The number must be in the normal form that Lean computes with: a
  whole number of digits, the last one not zero, and a value of 2^63 or
  more. A number in another form is malformed input (exit 3). This
  includes most numbers from the nightlies of 2026-12-09 and 2026-12-10,
  which store 32-bit digits.

### General options

* `--verified` (default): check in the mode that the soundness theorem
  covers.
* `--trusted`: skip the checks that only the soundness proof needs. The
  run is faster, but the theorem does not cover it
  ([§9](#9-what-the-theorem-does-not-cover)). Use it for debugging
  only. The verdict line names the mode, so a log cannot pass a trusted
  run for a verified one.
* `--jobs=N`: the number of worker threads. Default: one per hardware
  thread. The verdict, and the declaration that a rejection names, do
  not depend on `N`. Each worker thread reserves about 1 GiB of address
  space; if you run under an address-space limit (`ulimit -v`), lower
  `N`, or the run aborts at start with `failed to create thread`.
* `--max-nat-size=N`: the largest `Nat` numeral, in bytes, that the
  checker takes in or computes. A declaration that needs a larger one
  is rejected. Default: 134217728 (128 MiB), the default of the official
  kernel's `LEAN_NAT_MAX_SIZE` ([§6](#6-the-nat-operations)).
* `--loop-partial-evaluation` (default), `--no-loop-partial-evaluation`:
  specialise recursors that fire repeatedly at the same parameters,
  motives and minor premises ([§3](#recursor-reduction)). This speeds up
  proofs by reflection. The verdict should be the same either way; the
  second form helps to isolate a problem or a slow declaration.
* `--allow-axioms`: accept every well-formed axiom, whatever it states,
  `sorryAx` included ([§8](#8-axioms)). Use it when something else
  checks which axioms are allowed, for example a comparator; ConLeche
  does not in this mode. What such a run shows of a declaration depends
  on the axioms behind it
  ([§8](#what-an-accept-with-allowed-axioms-shows)). Its
  verdict line names the option after the mode, and says whether the
  checked input declares non-standard axioms, but not which:
  `accepted 14 declarations, with non-standard axioms (--verified --allow-axioms)`.
  Default: off (`--no-allow-axioms`).
* `--progress[=PACE]`: report progress on stderr. `PACE` is `N` (a line
  every `N` declarations), `P%` (a line per `P` percent of each phase)
  or `Ss` (a line when a declaration finishes and `S` seconds have
  passed since the last line). Without a value, the checker prints
  every declaration with its name. Default: no progress lines. The
  option changes neither the verdict nor what the theorem covers.
* `--help`: print the help text and exit with code 0.

### Comparing a challenge with a solution

`--compare` takes two developments. The *challenge* states definitions
and theorems and can leave holes. The *solution* fills them. A hole is
an axiom of the challenge (other than Lean's standard axioms) or a
declaration whose value uses `sorry`. The checker accepts a hole as an
axiom of its statement if the solution has a constant of the same name
and the same type (up to the names of universe level parameters), and
everything that the type mentions is the same in both. The run checks
the solution in full, and everything in the challenge that is not a
hole. [§1](#1-what-is-proved) ("A challenge and its solution") states
what an accepting run proves.

* `--compare CHALLENGE.ndjson SOLUTION.ndjson`: compare two
  `lean4export` files.
* `--olean --compare --search-path=DIRS CHALLENGE SOLUTION`: compare
  two modules, each with its import closure. With `--constant=NAME`
  (a declaration of `CHALLENGE` itself), the run checks only `NAME` and
  what it mentions.
* `--compare` together with `--check-graph`, `--olean --module`,
  `--olean --modular` or `--olean --schedule` (see
  [Checking module by module](#checking-module-by-module)): the same
  comparison, module by module. The challenge is one more module of a modular run
  over both import closures. `--constant` is a usage error here.
* `--trusted-search-path=DIRS` (with `--olean` or `--check-graph`): the
  directories of the challenge. The challenge and everything it imports
  must be in `DIRS`, and the checker reads them from there only. It
  looks for the solution's modules in `DIRS` first, then in
  `--search-path`. Use it when you do not trust the solution's
  directories: the solution then cannot replace a module that the
  challenge imports. Without the option, the checker reads both through
  `--search-path`. The option also goes with `--olean --module` alone:
  the module's closure is then looked up in `DIRS` first.

An accepting run prints the verdict and one line per justified hole:

```
con-leche: accepted 300 declarations, 3 axioms justified by the solution S.ndjson (101 declarations accepted) (--verified)
con-leche: def big justified by the solution
con-leche: theorem big_lt justified by the solution
con-leche: axiom ax justified by the solution
```

A hole that the solution does not justify is a rejection (exit 1), with
the reason. This is so with `--allow-axioms` too: the option only lets the
solution fill a hole with an axiom, or with `sorry`. In a challenge, `sorry`
is a hole and nothing else: a declaration that uses it in its type but not in
its value is declined, with the option or without it. (With the option, the
modular modes accept it if the solution declares the same.)

### Checking module by module

By default, an `--olean` run loads the whole import closure into one
environment. The modular modes check each module on its own, against
what it reads of the modules it imports. Use them to limit memory, to
isolate modules from each other, or to spread the work over several
processes or machines.

The modular guarantee ([§1](#1-what-is-proved), "Modular checking")
needs two things, on the same unchanged set of files: the import graph
check exits 0, and the `--module` run of every module in the closure
exits 0.

* `--check-graph --search-path=DIRS MODULE...`: read only the headers of
  the modules' import closure. Check that the import graph has no cycle
  and that every import is on the search path. This mode does not take
  `--olean`.
* `--olean --module --search-path=DIRS MODULE`: check the declarations
  of the one module `MODULE`, and no others.
* `--olean --schedule --search-path=DIRS MODULE`: check every module of
  `MODULE`'s import closure. The run does the graph check, then starts
  one `--module` process per module. This is the usual way to check a
  whole development module by module. No theorem is about the scheduler
  itself: it only starts the runs and reports their exit codes. It
  declines a closure with a module whose name has no command-line
  spelling (a name component that is empty, a number or holds `»`);
  check such a closure with `--modular`.
* `--olean --modular --search-path=DIRS MODULE`: check every module of
  `MODULE`'s import closure as `--module` does, in one process. It does
  much more work than the default `--olean` run and has no process
  isolation. Prefer the default run or `--schedule`.

The modular modes reject a module that exports a `partial` definition
when a Lean release before v4.34.0 built it: those releases export the
definition as a safe axiom (lean4#14609).

The three `--olean` modes take exactly one module and no `--constant`.

#### Scheduler options

These options go with `--olean --schedule`. Each of them also selects
the scheduler, so `--schedule` itself can be left out.

* `--jobs=N`: here, the thread budget of the whole run. The threads of
  all running workers add up to at most `N`.
* `--schedule-memory=SIZE`: a hard limit on the memory of all running
  workers together. `SIZE` needs a unit: `512M`, `47G` (`K`, `M`, `G` or
  `T`). The scheduler starts workers so that they fit. If the workers
  pass the limit, it kills the youngest ones and runs them again later.
  Default: no limit.
* `--schedule-timeout=S`: a time limit per worker, in seconds. Default:
  none.
* `--schedule-log=FILE`: append each finished module to `FILE`. If you
  start the run again with the same log, it continues where it stopped.
  A logged verdict counts only for a run with the same `--verified` or
  `--trusted`, `--max-nat-size` and `--allow-axioms`.
* `--schedule-order=shuffled|graph`: the order in which the modules
  start. `shuffled` (default) is a fixed order from a hash of the module
  names; `graph` is the order of the import graph.
* `--worker-stack-size=SIZE`: the thread stack size of the workers,
  with a unit (`8G`). Use it when a worker's verdict is `stack` (a stack
  overflow). Default: the workers inherit `LEAN_STACK_SIZE_KB` from the
  environment.
* `--schedule-commands`: start nothing. Print the commands that check
  the closure, one per line and quoted for a shell: the `--check-graph`
  run, then one `--module` run per module. Use it to run the checks with
  your own job system. All of them must exit 0.
* `--progress=N` or `--progress=Ss`: print a line on stderr after `N`
  milliseconds (at least one second) or `S` seconds without output. A
  percentage is a usage error here.

The scheduler prints one line per finished module on stdout: a status
part in brackets (modules finished, workers and threads running, memory
in use, estimated time left), then the module's time, its peak memory,
`FAILED` with the verdict if the module was not accepted, and the
module's name. It prints statistics on
stderr at the end. On `SIGINT` or `SIGTERM` it kills its workers, prints
the statistics and exits with code 130 or 143.
[§2](#2-from-the-binary-to-the-theorem) ("Every module of a closure")
describes the scheduler and the format of the log.

### Exit codes

The exit code is the verdict. The codes follow the convention of the
Lean kernel arena
([the exit-code mapping in `ConLeche/Driver/CheckMain.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Driver/CheckMain.lean#L38)).

| exit | verdict | meaning |
|---|---|---|
| 0 | accepted | Every declaration checked. |
| 1 | rejected | A declaration is invalid: for example a type error, a bad inductive type, or a proof of the wrong statement. Or the export does not follow its format: a line is not JSON or not one of the format's records, it uses an index that no earlier line defines, or a string in it is not Unicode text (§14). |
| 2 | declined | The checker found a feature that it does not support, and says which. It claims nothing about the input. |
| 3 | error | Bad usage, missing or unreadable input, a malformed `.olean` file, or an internal failure. |

* A rejection says something about the input. A decline says something
  about the checker.
* A modular run (`--modular`, `--schedule`) that does not accept every
  module exits with the code of the first such module in the order of
  the import graph.
* An internal panic, or running out of memory, is not a verdict. The
  process aborts with `SIGABRT`, which a shell reports as status 134.
  An abort can write a core dump; for a large run, switch core dumps
  off first (`ulimit -c 0`).

## 1. What is proved

For each covered way of running the binary, ConLeche proves the same
guarantee: any input the checker accepts has a model in every set
theory. This section explains what a model is, which theorem covers each
run, and what the theorems assume. Later sections explain the proofs.

### The main theorem

The theorems in this section express this guarantee in several forms.
The run theorems are in `ConLeche/MainTheorem.lean`;
`ConLeche/Challenge.lean` states them without proofs and explains every
name in their statements.

> **Main theorem.** Let `V` be any model of the `SetTheory` interface
> (§7). If the checker accepts an input, the input has a model in `V`:
> a set for each constant at each list of universe level values. Each
> constant's set belongs to the set denoted by its type, each definition's
> set equals the set denoted by its value, and each recursor rule's ι
> equation holds.

Every theorem proved by the input is therefore true in the model: the
theorem is a constant, and its interpretation belongs to the set denoted
by its statement. In particular, an input that declares `False` as Lean
does contains no constant of type `False`.

### What a model is

The definitions that give the theorem its meaning are in one module,
`ConLeche/IsModel.lean`, written to be read from top to bottom. They
refer only to the constants in the input, not to the environment that
the checker builds.

A model is a function `model : Name → List Nat → V`. It gives the set
that a constant denotes at the values of its universe level parameters.
[`IsModel V model C`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L237-L238)
says that `model` satisfies every constant in the set `C`. It satisfies
a constant `c`
([`ModelOf`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L225-L226))
if, at every list of level values, one per level parameter of `c`:

* `model c.name vals` is a member of what the type of `c` denotes;
* if `c` is a definition, `model c.name vals` equals the set denoted
  by its value;
* if `c` is a recursor, each of its rules holds (`RuleHolds`).

The conditions for `c` use its own record, without consulting the
records of other constants. The order of the constants therefore does
not matter. If two constants have the same
name, the model's interpretation of that name must satisfy both sets of
conditions.

#### The constants of a declaration

For a list of declarations `ds`, the set `C` is
`(· ∈ constantsOf ds)`. Each declaration contributes these constants
([`Declaration.constants`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L174-L182)):

| Declaration | Constants |
|---|---|
| Axiom | Its statement. `sorryAx` contributes nothing. |
| Definition | Its statement and its value. If the value uses `sorry`: the axiom of its statement. |
| Theorem | Its statement. The proof is not read. |
| `opaque` | The axiom of its statement. The value is not read. |
| Inductive block | Its type formers, constructors and recursors, each on its own. |
| Quotient constant, `Quot.sound` | The quotient package's constant of that kind. `Quot.lift` and `Quot.ind` carry their ι rule. |

For `.olean` input, `C` is the set of constants of the modules that
the run reads (`ConLeche/OleanInput.lean`); "Modular checking" below
names its parts.

#### Recursor rules

A recursor's rule holds
([`RuleHolds`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L212-L216))
if the two sides of its ι equation denote the same set at all values of
the equation's binders. The ι equation (`iotaEqOf`) consists of these
binders and two sides: the recursor applied to a constructor, and the
rule's right-hand side. The binders are the recursor's parameters,
motives and minor premises, followed by the constructor's fields. Each
value is a member of the set that its binder's type denotes at the
values before it
([`ForallBinders`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L194-L198)).

The equation is constructed from the recursor's own type, without
looking up a constructor. The checker accepts a recursor only when this
construction agrees with the one obtained through its constructor (§14).

### How a term denotes a set

[`Expr.eval model φ σ ρ e`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L138-L139)
is the set that the term `e` denotes, where `φ` gives a natural number
to every universe parameter, `σ` a set to every free variable (by its
level) and `ρ` a set to every bound variable. It
is a total function on the checker's own terms, with one equation per
syntax form:

| Term | Denotation |
|---|---|
| Bound variable | Its value in `ρ`. |
| Free variable | Its value in `σ`. |
| `Sort u` | The types at level `u` of the universe chain. Level 0 is the set of truth values. |
| Constant `c.{us}` | `model c` at the values of `us`. |
| Application | The value of the function's graph at the argument. |
| `∀` | The set of dependent function graphs over its domain. If the body denotes a truth value at every value of the domain: a truth value. |
| Lambda-expression | The graph of its body over its domain. If the body denotes the proof point at every value of the domain: the proof point. |
| `let` | Its body at its value. |
| Projection | A component of the pair chain that the structure value denotes. |
| `Nat` or byte array literal | What its constructor form denotes. |
| String literal | `String.ofByteArray` applied to its UTF-8 bytes' byte array literal and the proof point. |

Propositions denote subsets of a one-element set, whose element is the
proof point. This interpretation incorporates proof irrelevance and
impredicativity; it does not consult typing information.

A string literal's meaning lies in `String` because its bytes are valid
UTF-8 in the model: the declaration that stores `String` checks six
certificates, theorems stating that the empty byte list is valid and
that one character's encoding in front of a valid list keeps it valid.

The model's clauses read the input's terms at `σ₀`, where every free
variable is the empty set; the input's terms have no free variables.
Some terms denote junk; for example, a projection out of something that
is not a structure value. The theorems concern only well-formed closed
terms in the input, so these junk values do not affect their
conclusions.

### `False` and `Eq` get their meaning from their declarations

The interpretation treats no constant specially: `False` and `Eq` denote
whatever the model gives them. Their own declarations fix that meaning.

* Where `C` declares `False.rec` as the prelude does
  (`DeclaresFalse`), `False` denotes the empty set
  ([`IsModel.false_empty` in `ConLeche/Semantics/IsModelBasis.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Semantics/IsModelBasis.lean#L45)).
* Where `C` declares `Eq`, `Eq.refl` and `Eq.rec` as the prelude does
  (`DeclaresEq`), `@Eq A a b` denotes the truth value of `a = b`
  (`IsModel.eq_eqv` in the same file).

The checker accepts a stream that declares `False` or `Eq` only if it
declares them as the prelude does. An accepted stream that contains a
constant of type `False` therefore declares the prelude's `False`
([`checkDecls_declaresFalse_of_constant` in `ConLeche/Semantics/NoFalse.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Semantics/NoFalse.lean#L43-L48)).
That constant would be a member of the empty set, so an accepted
stream contains no such constant.

### The theorems about a run

Each theorem is about `Driver.runArgs`, which is all of the binary's
`main` except its plumbing, at one fixed argument list. The hypothesis
[`ModelIO.CanGive (Driver.runArgs args) fs 0`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/CheckerIO.lean#L371)
says that exit code 0 is a possible outcome on the snapshot `fs` of
the files, in the model `ModelIO` of the file operations. That a real
run of the binary is one of the model's outcomes is assumed, not
proved; §2 states the assumption.

| Run | Theorem | What has a model |
|---|---|---|
| `-- <file>` | `main_json_model` | The records parsed from the file. |
| `--compare -- <c> <s>` | `main_compare_json_model` | The records parsed from the challenge file `c`. |
| `--olean --search-path=<dirs> -- <root>` | `main_oleans` | The constants of `root` and of every module it imports. |
| `--olean --compare … -- <c> <s>` | `main_compare_model` | The constants of the challenge's closure. |
| `--check-graph` and `--olean --module`, or `--olean --modular` | `main_modular`, `main_modular_one` | Each module's constants, one model per module. |
| The same with `--compare` | `main_modular_compare`, `main_modular_compare_one` | Each module's constants in the challenge's closure. |

The argument lists are exactly those of the statements. A theorem says
nothing about a run with another flag. No theorem covers `--trusted`:
with no mode flag, the run is in the verified mode.

The `.olean` theorems also conclude that every module of the closure
has its view (`Olean.ViewOf`): its files on the snapshot decode by the
specification (`decodeModuleSpec`). The constants of a module are read
off its view, so this conclusion excludes a module whose files do not
decode, which would otherwise count as a module without constants. The
modular theorems say the same of every part that a module of the
closure loads (`Olean.PartOf`, at the level `Olean.Loads` gives).

The first row, in full:

```lean
open Frontend in
theorem main_json_model (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)
```

If exit 0 is possible on a snapshot where the file contains the bytes
`b`, then `b` parses, and the parsed records have a model.

### No accepted file declares a theorem of type `False`

[Theorem `main_no_False`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L56-L58)
is the consistency corollary for a lean4export file: no exit 0 of
`-- <file>` is possible on a snapshot where the file is a
`jsonWithTheoremFalse` file.

[`jsonWithTheoremFalse`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Accepts.lean#L53-L63)
describes the file as text. The file contains four lines in the
exporter's own shapes, in this order, with any text before, between
and after them:

1. a name entry for `False`;
2. an expression entry for the constant `False`;
3. a name entry for the theorem's own name;
4. a theorem record whose type is that expression.

This describes one way a file can contain a theorem of type `False`;
it does not cover every proof of `False` that a file can contain. Because
the predicate describes the bytes, the corollary applies directly to the
file without assumptions about how the parser handles those lines.

### The checking function

Every run calls one function on parsed declarations,
[`checkDecls`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Cached/Decls.lean#L100-L102).
It checks every declaration of `ds` in order, each against the
environment of the declarations before it. It accepts no axiom other
than the built-in ones, unless its configuration allows axioms (§8). The main theorem for this function is
[`model_exists` in `ConLeche/Model/PureChecker.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/PureChecker.lean#L42-L47):

```lean
theorem model_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    (pins : List NatOpPinSet)
    (ds : Array Declaration)
    (accepted : (checkDecls cfg pins ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList)
```

The theorem holds for every configuration in the verified mode that does
not allow axioms, and for every pin list, so consistency does not depend
on them:

* `cfg` is the checker's configuration
  ([`Config`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Cached/Config.lean#L22-L25)):
  the pure checker's configuration
  ([`CheckConfig`](./ConLeche/Kernel/Env.lean)) and `loopPartialEval`,
  whether loops are partially evaluated (§3). A `CheckConfig` has the
  mode (§3); `maxNatSize`, the largest `Nat` numeral, in bytes, that
  the checker takes in or computes (§6), where a larger numeral only
  makes it reject; and `allowAxioms`, whether it accepts non-standard
  axioms (§8).
* `pins` is the list of pinned `Nat.div`/`Nat.mod` variants that the
  checker tries when a stream declares these operations (§6). The
  binary runs at `natOpPinSets`.

A second theorem describes how the accepted declarations are stored.
[`checkDecls_consts` in `ConLeche/Model/StreamConsts.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/StreamConsts.lean#L216-L222)
says that if `checkDecls` accepts `ds`, then every definition, theorem and
opaque of `ds`, and every axiom other than `sorryAx` and `Quot.sound`
([`Declaration.Declares`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/StreamConsts.lean#L86-L92)),
has a constant with the same name in the returned environment, with the
record's own level parameters and type. The members of an inductive
block are outside this claim: the checker may store a type former's
telescope in weak head normal form.

### A challenge and its solution

A comparison checks a challenge whose holes a solution fills (§0). A
hole is an axiom of the challenge other than the standard ones, or a
declaration whose value uses `sorry`; the model treats it as an axiom
with that statement. The theorems are about the challenge's input alone.

For two lean4export files,
[`main_compare_json_model`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L64-L67)
says that if `--compare -- <c> <s>` can exit 0, the run read the file
`c`, the file parses, and its records have a model. The corresponding
theorem for the checking functions is
[`solution_model_exists`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Solution.lean#L132-L138):
if `checkDecls` accepts the solution's records, and
[`checkChallenge`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Cached/Decls.lean#L108-L110)
accepts the challenge's records with them, the challenge's records
have a model.

For `.olean` files,
[`main_compare_model`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L93-L102)
is about `--olean --compare --trusted-search-path=<T> --search-path=<D> -- <c> <s>`.
The challenge's directories are `T`, or `D` if `T` names none
(`Driver.trustedOr`). If the run can exit 0 on a snapshot, then on
every snapshot that agrees with it below the challenge's directories,
every module of the closure of the challenge module, read through
those directories, has its view, and the closure has a model. [`FS.AgreeUnder`](ConLeche/Frontend/Olean/Snapshot.lean)
says that two snapshots give the same answers at every absolute path
below the directories; it mentions no module, so the theorem says that
the closure's files are below the challenge's directories.

The solution justifies a hole
([`Solution.justifies`](./ConLeche/Kernel/Justify.lean)) if it has a
constant of that name with the same statement, and if every constant
that the statement reads, directly or through other constants, is the
same in the challenge and in the solution. Names of universe parameters
may differ, and a hole of the challenge matches the solution's constant
with its statement.

The solution's files are not in the conclusion. The challenge's
directories alone fix what the challenge means, and the solution only
justifies the holes: at each hole, the challenge's model takes the
value that the solution's constant has in the solution's model.

Because the conclusion is a model, it excludes a challenge that states
something false and leaves its proof as a hole. In a closure that
declares `Nat` and `Eq` as Lean does, a challenge with
`def f : Nat := 3` and a hole `t : f = 5` has no model, whatever the
solution contains.

### Modular checking

A development can be checked one module at a time (§0). The theorems
then give one model per module, and the models agree on what the
modules see of each other.

[Theorem `main_modular`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L119-L135)
has two hypotheses, on one snapshot `fs`:

* `--check-graph --search-path=<dirs> -- <root>` can exit 0;
* for every module of the headers' closure of `root`
  (`Olean.HdrClosure`),
  `--olean --module --search-path=<dirs> -- <module>` can exit 0.

It concludes that every module of the closure of `root` has its view,
that every part a module of it loads decodes, and that there is a
family `model : Name → (Name → List Nat → V)` with two properties:

* for every module `m` of the closure of `root` (`Olean.InClosure`),
  `model m` is a model of the constants of `m`
  (`Olean.moduleConstants`: those of its private part, which is the
  whole module);
* if `m` sees the name `n` as the module `m'`'s (`Olean.Sees`), then
  `model m n = model m' n`.

A module `m` sees `n` as `m'`'s if the header of `m` loads a part of
`m'` that contains a constant named `n`. The loaded part is the private
part where some path of imports loads `m'` whole, else the exported
part (`Olean.Loads`).

[`main_modular_one`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L141-L154)
gives the same family from one exit 0 of
`--olean --modular --search-path=<dirs> -- <root>`.

#### A modular comparison

[`main_modular_compare`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L163-L183)
combines modular checking with comparison. Its hypotheses are the
commands that `--schedule-commands --compare -- <c> <s>` prints, each with
`--trusted-search-path=<T> --search-path=<D>`, on one snapshot:

* the graph check, `--check-graph --compare`;
* `--olean --module` at every module of the headers' closure of `C`
  and `S`, except `C`;
* the compare worker at `C`, `--olean --module --compare`.

On every snapshot that agrees with that one under the challenge's
directories, it gives the conclusions of `main_modular` for the closure
of `C`. The constants of `C` include its holes, each as the axiom of its
statement. `main_modular_compare_one` gives the same from one exit 0
of `--olean --modular --compare`.

[`main_modular_compare_no_False`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L209-L224)
adds, under the same hypotheses, that the private part of `C` contains no
constant of type `False`, including a hole `x : False`. The family
alone does not give this: the compare worker reads `C` with the
solution loaded whole, so `C` may see `False` through `S` only, which
is outside the family.

#### The theorem over modules

The run theorems rest on a theorem about a sequence of modules
`dev : Nat → Module`,
[`modular_isModel` in `ConLeche/Model/Modular/IsModel.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Modular/IsModel.lean#L51-L57).
If every module up to `i` passes the local checks (`LocalOk`,
`ConLeche/Modular.lean`), then every such module has a model of its
own constants. Its model assigns each name in its context the value
assigned by the module from which it reads that name.

### The axioms of the proofs

The theorems use Lean's three standard axioms, `propext`,
`Classical.choice` and `Quot.sound`, and no other. The
[axiom pin in `tests/ConLecheTests/Axioms.lean`](https://github.com/leanprover/con-leche/blob/master/tests/ConLecheTests/Axioms.lean#L140-L144)
checks this with `#print axioms` guards under `lake test` (§8).

## 2. From the binary to the theorem

This section traces the path from a binary run to the model theorem in
§1. It also explains how the `.olean` reader and modular runs fit into
that path.

### The driver and its IO model

The driver parses the arguments, reads the input, and runs the checker.
Its file operations use [`CheckerIO`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/CheckerIO.lean#L163),
which also provides an escape, `liftIO`, for actions such as output and
threading. The executable uses the `IO` instance of this interface.

The proofs use [`ModelIO`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/CheckerIO.lean#L356),
where an action describes possible outcomes on a snapshot of the files
and a state of open handles. File operations answer according to the
snapshot; `liftIO` may return any value or exception without changing the
open handles. Results needed by the proof, such as the result of a
parallel checking phase, carry evidence of their relation to the serial
checker.

A snapshot answers by absolute path. Its one law, `FS.abs_joinName`, is
that appending a safe name to a path with a `/`
([`joinName`](ConLeche/Frontend/Paths.lean)) appends that name to the
path's absolute path. The reader forms every path this way, from a
search-path directory as given, and the module-name check makes every
appended name safe. POSIX resolves a path from left to right, looking
each name up in the directory its prefix names, so the real file system
is a snapshot in this sense: the `CheckerIO` docstring gives the
absolute paths that make it one.

The connection to a real binary run is assumed, not proved: its file
operations must agree with one snapshot, including reads through open
handles; actions passed to `liftIO` must not change what those operations
see or end the process with exit 0; and Lean's compiler and runtime must
execute the code as written. Under those assumptions, an exit 0 of the
binary is an outcome covered by the IO model.

For the default lean4export invocation,
[`runArgs_accept`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Driver/Main.lean#L409-L413)
connects exit 0 in the model to parsing the snapshot's bytes and
acceptance by the declaration fold. The run theorems in §1 give the
corresponding statements for the covered argument lists.

### Parsing and checking declarations

The stream parser produces declaration records for the checker. Its
parallel path processes windows of lines and falls back to serial parsing
when necessary; the result of each window carries evidence that it
advances the serial parse. Thus
[`checkMainG_ndjson_accept`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Driver/CheckMain.lean#L484-L489)
relates an accepted stream run to parsing the file as a whole and
accepting its records.

Each line of the stream is read by the line scanner
[`scanLineFwd`](ConLeche/Frontend/Scan/Scanner.lean), which decodes the
line's bytes into a record in one pass. Its specification has two
stages: the line is a JSON text by the grammar of
[`JsonText`](ConLeche/Json/Text.lean) (RFC 8259 with integer numbers
only), and the format schema
[`decodeLine`](ConLeche/Verify/Scan/Spec/Schema.lean) turns the text's
value into a record. The schema describes each object kind as a list of
fields: the key, how its value is read, and whether the key may be
missing. A line is an object of one of the line kinds, such as an index
key with a payload. The grammar is unambiguous
([`jsonText_det`](ConLeche/Verify/Scan/Main.lean)), and
[`scanLineFwd_ok_iff`](ConLeche/Verify/Scan/Main.lean) states that the
scanner returns a record exactly when the line meets both stages, and
returns that record:

```lean
theorem scanLineFwd_ok_iff (b : ByteArray) (i : USize) (r : LineRec) (j : USize) :
    scanLineFwd b i = .ok r j ↔
      (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = some r) ∧ j = nextLine b i
```

A line that fails either stage makes the export invalid, and the checker
rejects it (exit 1).

[`ConLeche/Verify/Scan/Main.lean`](ConLeche/Verify/Scan/Main.lean)
states these theorems from the specification alone: the JSON value and
grammar (`ConLeche/Json/`), the schema, and the cutting of a stream into
lines ([`lineAt`, `nextLine`](ConLeche/Verify/Scan/Spec/Line.lean)). The
proofs are in `ConLeche/Verify/Scan/Proof/`. The scanner and its record
types import nothing but `Init` and `Std`; the specification and the
proofs import them.

The driver can check records in parallel. It first builds an index of the
records, then checks each record against a view that exposes only earlier
declarations. Results are collected in record order. If all jobs pass, and
with `--allow-axioms` the check of what the checker computes with (§8) does,
[`checkDecls_of_jobs`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Cached/StreamIndex.lean#L531-L537)
gives acceptance by the sequential fold `checkDecls`.

### From the fold to a model

The proof connects the executable checker to the model in stages:

* An acceptance of `checkDecls` gives a chain of accepting declaration
  steps, [`DeclsRun`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Cached/Decls.lean#L51-L52).
* The cached checker uses memoization. Its verified accepting steps
  correspond to steps of the memo-free checker in
  `ConLeche/Kernel/`.
* The model proof carries its environment invariant along the run
  ([`pureRun_model`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Fold.lean#L1006-L1009)).
  In particular, [`checkDecls_sound`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Cached/MainC.lean#L47-L49)
  gives a model for an environment accepted in verified mode, without
  `--allow-axioms`.
* `ConLeche/Semantics/` proves the laws of the evaluation over the
  set-theory interface; `ConLeche/SetModel/` supplies the set
  constructions for inductive types. The invariant's model of the
  environment is a model of the input as stated in §1.

The [layering gate](https://github.com/leanprover/con-leche/blob/master/tests/layering.sh#L1-L3)
checks the import boundaries between implementation and proof modules.

### The `.olean` reader

The `.olean` reader translates module constants into the declaration
records used by the same checker. For a closure run it reads the named
modules and their imports, merges their constants, and emits records
from the selected constants and their dependencies. The reader validates
the objects it decodes and declines unsupported format versions.

Every string the reader decodes, whether a name component or a string
literal, must be valid UTF-8
([`Region.strAt`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/Olean/Region.lean#L541-L549)).
A module whose read fails only at such a string is invalid input, and the
checker rejects it; any other failed read is malformed input.

A module can have exported, server, and private views. The reader's
view specification and the executable reads are related by proofs in
`ConLeche/Verify/Frontend/Olean/`. A module's home check also checks
that its views agree, and decodes its exported view in full. The
closure run reads private views; a theorem's value is left in the file
until its declaration is checked
([`readValue`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/Olean/Records.lean#L172-L173)).
A value that no check reads, such as the copy of a theorem that the
merge drops or a compared challenge's hole, is read once before the
checks (`readOtherValues`), so every view the run loads decodes in
full. The acceptance theorem for a closure run accounts for the records
with their theorem values filled in.

### Checking one module

A module worker checks a module against a context built from the
constants its records need. [`checkModuleG`](ConLeche/Driver/Worker.lean)
checks the module's views and loaded names, constructs and validates the
context, then checks the module's own records against it. Imported
statements can be used without checking imported proofs again in that
worker.

The worker's acceptance theorem describes its own run. The modular proof
relates the context records to the workers that checked their source
modules, so that their models agree on the constants visible between
modules (§1).

### Every module of a closure

Modular checking combines an import graph check with a worker for each
module in the closure. The graph check validates an ordering in which
imports precede their importers. `--olean --modular` runs the checks in
one process; `--olean --schedule` starts separate module workers. The
scheduler's result is based on the workers' exit codes, while the modular
theorem composes the graph and worker results on one snapshot. See §0 for
commands and scheduler options.

### Comparing a challenge and a solution

Comparison checks the solution and uses it to justify the challenge's
holes (§1). For lean4export files and ordinary `.olean` comparison, the
solution is checked first, then the challenge is checked with the
solution's environment. A hole must have a matching name and statement,
and the constants its statement depends on must agree across the two
environments. The `.olean` comparison reads the challenge through the
trusted search path and the solution through the trusted path followed by
the ordinary search path.

Modular comparison instead adds the solution to the challenge worker's
imports. The worker checks challenge records against that context and
compares records whose names are already loaded. The graph and the other
module workers check the combined closure; §1 states the resulting
model guarantee.

`ConLeche/Challenge.lean` states the binary's main theorems with holes
for functions of the implementation. `comparator.json` identifies the
targets for `lake comparator`, and the self-check also compares the
challenge with `ConLeche/MainTheorem.lean` using ConLeche itself.

## 3. The checker

The checker infers types, reduces terms and compares them for definitional
equality. It follows the shape of Lean's kernel, with the differences
described below and in §14.

### Checking modes

The checker has two [modes](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L55):

* `--verified` is the default and is covered by the soundness theorem.
* `--trusted` omits checks used for the soundness proof that the official
  kernel does not make. It is outside the theorem.

Both modes use the same core. Verified mode includes extra checks on lambda
expressions and certificates for some reduction steps; the proof uses their
results.

### Reduction and definitional equality

The checker reduces terms to weak-head normal form and uses reduction to
compare terms for definitional equality. `whnfCore` performs β, ζ, ι,
projection and quotient reduction; [`whnf`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Core.lean#L1134)
also unfolds definitions and reduces supported `Nat` operations on literals.
Theorems are opaque: reduction never unfolds their values.

The cached checker unfolds a definition's application and takes the β steps
at the leading lambda-expressions of its value, one per argument, in one
substitution
([`unfoldDefinitionI`](./ConLeche/Cached/CoreC.lean)). It instantiates the
definition's universe levels only in the body that remains after those β
steps. `whnfCore` takes the same β steps first at the plain unfolding, so
both checkers reach the same normal forms.

[Definitional equality](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Core.lean#L1804-L1822)
uses lazy unfolding, function and structure η, proof irrelevance, and the
inductive type's flags for unit-likeness and K-like reduction. A recursor of a
K-like or η type, applied to fewer arguments than its major premise needs, is
η-expanded and ι-reduced
([`recEtaCert`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Core.lean#L965)). It tries easy
cases and proof irrelevance before head-normalizing the terms. For certain
fully applied constructors of non-propositional types, it can head-normalize
the other term immediately to compare constructor heads.

Universe levels are compared through a canonical normal form
([`Level.norm`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Level.lean#L277)). A level is the
maximum of its pieces. A piece is a constant, or a parameter plus a
constant, and it has a guard, a set of parameters: the piece counts only
where every parameter of its guard is nonzero, and is `0` elsewhere. The
normal form maps each guard and parameter to the largest constant met for
it, and it keeps only the pieces that no other piece dominates. Two levels
have equal normal forms exactly when they are equal at every assignment of
their parameters
([`Level.norm_eq_iff`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Level.lean#L1409)).

The normal form is computed once per level node, so a level that shares
subterms costs as many steps as it has distinct nodes. One level is at
most another at every assignment exactly when every piece of the first is
dominated by a single piece of the second. Before the normal form, both
comparisons try a cheaper reading
([`Level.flat`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Level.lean#L365)):
the level as the maximum of parameters, constants and `imax`-terms, each
plus an offset. It settles most comparisons, and it can only answer that
two levels are equal or ordered. Both comparisons are sound and
complete
([`Level.leq_iff`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Level.lean#L847),
[`Level.isEquiv_iff`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Level.lean#L1507)).

### Recursor reduction

A recursor normally reduces when its major premise reduces to a constructor.
The checker can also construct a suitable major premise from its type or
projections before reducing it. This rescue applies to K-like recursors and
eligible structures. A major premise that is a proof is never reduced: if
no rescue turns it into a constructor application, the recursor does not
reduce. A string or byte array literal is a value of a structure, so a
recursor on it is reduced by the same structure rescue.

A string or byte array literal reduces only under a projection
([`litProj?`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L536-L545)).
Field 0 of a string literal is the byte array literal of its UTF-8 bytes,
and field 0 of a byte array literal is `Array.mk [UInt8.ofNat b₁, …]`.
Field 1 of a string literal is a proof and does not reduce.

Older toolchains prove string facts about `String.ofList [c₁, …]`. When lazy unfolding
compares a string literal with an application of `String.ofList`, the checker replaces the
literal by `String.ofList [Char.ofNat c₁, …]` before either side unfolds
([`strOfListExpand`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L485-L488)),
so the two character lists are compared directly. The model justifies this by certificates
checked at the declarations of `String.ofList` and `Char.ofNat` (§14).

The structure rescue applies to every instance of a structure with η,
including an instance that is a proposition. A stuck proof `h` of `And a b`
is replaced by `And.intro a b h.1 h.2`, so `And.rec` reduces even when `h`
is an opaque theorem.

A recursor that fires repeatedly on its own induction hypotheses is a
loop. When head normalization reduces an induction hypothesis that an
earlier step produced, the checker specialises the recursor to its
parameters, motives and minor premises
([`LoopSpec.lean`](./ConLeche/Cached/LoopSpec.lean)). The first time a
rule fires, the checker uses it as it stands; the step that produced the
induction hypothesis counts as a firing. The second time, it normalizes the
rule, unfolding definitions, and then reuses the result for every further
step of the loop. The checker does this only within `whnf`, which unfolds
definitions anyway. Lazy unfolding compares the original recursors.

Normalizing a rule reduces only its head. An argument that the rule passes
on, such as the sum `a + x` for an accumulator, stays unevaluated. The
checker puts a *marker* in its place: a constant that stands for the
argument, applied to the variables that the argument mentions
([`markM`](./ConLeche/Cached/LoopSpec.lean)). When a marker is first
evaluated, the checker normalizes the argument in the same way as a rule,
and reuses the result whenever the marker is evaluated again. A
lambda-expression that a rule passes on, or with which a loop is entered,
gets a marker if its body contains something to reduce.

The pure checker does not specialise recursors, so this mechanism needs no
place in the model. [`whnfTopC_spec`](./ConLeche/Verify/Cached/LoopWhnfC.lean)
proves that every answer of the cached `whnf` is an answer of the pure one.
Inside `whnf`, a constant that no input can contain stands for a specialised
recursor or is a marker. Before a term leaves `whnf`, the checker replaces
each such constant by what it stands for: the original recursor at its
parameters, motives and minor premises, or the marked argument. The central
lemma, [`RawFire.fire`](./ConLeche/Verify/Cached/LoopInv.lean), says that
applying the normalized rule has the same result as applying the original
one and then normalizing. For a marker, [`OpenRel.inst`](./ConLeche/Verify/OpenLe.lean)
says the same of its argument.

### Type inference

The checker uses full inference for a declaration's own terms and
[infer-only inference](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Core.lean#L1329)
for terms encountered during reduction and equality checking. Infer-only
inference skips checks on application arguments, lambda domains, and
let-expression types and values. Verified mode also compares the types of
opened lambda bodies when comparing lambda expressions and during η
comparison, and the type of the reduct with the expected type when it
η-expands a partially applied recursor.

### Recursion and caching

The pure checker's mutually recursive entry points are a least fixed
point ([`partial_fixpoint`](./ConLeche/Kernel/TypeChecker.lean)): a run
either answers or does not terminate. Proofs reason about its answers with
the unfolding equations and by fixpoint induction
([`knot_induct_sat`](./ConLeche/Verify/KnotInduct.lean)), whose
monotonicity side conditions are derived per body by the
`@[record_monotone]` attribute. The two loops of the comparison,
[`lazyDeltaReduction`](./ConLeche/Kernel/Core.lean) and
`lazyDeltaProjReduction`, are least fixed points of their own.

The cached checker adds memoization. Its entry points
([`CoreC.lean`](./ConLeche/Cached/CoreC.lean)) and its reduction loops are
least fixed points in the same way. [`checkDeclStepC_run`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Cached/BridgeC.lean#L515)
relates a successful verified cached declaration check to a successful pure
check. For each entry point the converse is proved too: where the pure one
answers, the cached one gives the same answer
([`ssimC_complete`](./ConLeche/Verify/Cached/Complete.lean)).

The pure checker specifies the check of a whole file as well
([`CheckDecls.lean`](./ConLeche/Kernel/CheckDecls.lean)). `checkDeclsPure`
checks every declaration in order and, where axioms are allowed, applies
the rule for them (§8). `checkChallengePure` also takes the solution's
declarations and lets them justify the challenge's holes (§1).

In the verified mode, the cached functions accept the same files as the
pure ones, with the same environment:
[`checkDecls_iff`](./ConLeche/Verify/Cached/DeclsComplete.lean) states this
for `checkDecls`, and `checkChallenge_iff` for `checkChallenge`, whatever
the solution's declarations are. The cached checker thus differs from the
pure one only in how it represents data and avoids repeated work. The
theorems about accepted files (§1) are proved from the pure functions.

## 4. The proof idea

The proof connects successful checker runs to the set model of §1.
It establishes semantic guarantees directly, without a syntactic typing
judgement or an accepted-implies-derivable theorem.

### One evaluation

The proof reads the checker's own expressions with the function of the
statement, [`Expr.eval`](https://github.com/leanprover/con-leche/blob/master/ConLeche/IsModel.lean#L138-L139) (§1). There is
no second term language and no partial reading: every expression,
well typed or not, has a value.

An open expression is evaluated at a valuation `σ` of its free variables,
indexed by de Bruijn level. Opening a binder at a fresh free variable and
evaluating at a valuation that gives that variable the value `x` is the
same as evaluating the body with `x` pushed onto the bound variables
([`eval_open`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Semantics/Eval.lean#L370-L372)). The other laws
of `Expr.eval` that the proof uses, for substitution, universe
instantiation and environment growth, are in the same module.

### The semantic invariant

[`WellDenoted`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Semantics/EvalWD.lean#L142-L161)
records the conditions the evaluation needs, recursively through an
expression. For example, a binder's domain must evaluate to a type, and
an application must apply either the proof point or a function graph to
a member of its domain.
[`FvarsOk`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Semantics/EvalWD.lean#L654-L655)
asks of a valuation that each free variable's value lies in the value of
each of its type annotations; it is how the claims speak about a local
context.

The environment model
[`EnvModel`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Env/EnvModel.lean#L76-L105)
gives a set to each constant and list of universe level values, as an
`IsModel` model does. It records that each stored constant belongs to the
value of its type, that each definition equals the value of its body, the
laws of the pinned basis declarations and of recursor reduction, and the
least-fixed-point records of the installed inductive blocks.

### Claims about the checker

The proof states semantic claims for successful reduction, equality
checking and inference, at every valuation of the free variables that
satisfies `FvarsOk`, subject to scoping assumptions. The
[claim definitions](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Claims.lean#L35-L63)
give the precise conditions:

* Reduction preserves the value and `WellDenoted` when the original
  expression does not evaluate to the proof point.
* If definitional equality succeeds, the values are equal wherever
  neither is the proof point.
* Full type inference returns a type whose value contains the
  expression's value.

The point condition still gives equality when comparing types, since a
type is not the proof point. It also gives equality between two members
of the same type: either both are the point or neither is.

Infer-only mode has a weaker, recursive guarantee,
[`IORel`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Rules/IORel.lean#L52-L78).
The expression's value is the point, belongs to its inferred type, or, when that
type is syntactically a Π-type, is a graph whose applications
satisfy the same guarantee at the Π-type's body. This weaker claim
accommodates checks that infer-only mode omits.

### From checker runs to claims

The proof factors the checker claims through a relational description
of its operations. The
[relations](https://github.com/leanprover/con-leche/blob/master/ConLeche/Rules/Rel.lean#L18-L47)
describe reduction, definitional equality, inference and auxiliary
checks on the checker's expressions. Their rules capture the checks
needed for soundness while leaving dispatch details out.

The argument has three steps:

1. The [bridge](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Rules/Bridge.lean#L34-L39)
   turns a successful checker run into a derivation of the corresponding
   relation.
2. The [soundness proof](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Rules/Sound.lean#L51-L52)
   proves the semantic conclusion by induction on the derivation, using
   laws of the environment.
3. [Recomposition](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Rules/Recompose.lean#L31-L35)
   combines the bridge and soundness to establish the checker claims.

The proof does not need Π-injectivity. For an application, inference
reduces the function's type to a syntactic Π-type; the value
of that type supplies the function-space property needed for the
application. The argument uses accepted definitional equality to prove
equality of values, not the converse.

### From claims to declarations

The declaration checker uses these claims to extend the environment
model. For a definition or theorem, it checks the value against the
stated type; inference and definitional equality justify membership in
the type's value. The declaration step also covers inductive
installs (§5) and the Nat operations (§6).

## 5. Inductive types

The checker installs inductive declarations as blocks, including mutual and
nested blocks. It checks the input records and generates recursors against
which to compare the recursors supplied by the stream.

### The installer

The installer checks type formers, constructors, positivity and recursors
before adding a block to the environment
([`checkBlock` in `ConLeche/Kernel/Inductives/BlockTail.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/BlockTail.lean#L169)).
It supports parameters and indices, recursive and function-valued recursive
fields, and nested occurrences such as `List T`. Blocks may be in `Prop` or
`Type`. The checks include uniform application of parameters, universe bounds
and elimination restrictions.

For a nested occurrence, the positivity check examines the stored
constructors of the container at the actual instantiation. It records their
normal forms for recursor generation and the model
([`checkBlockPositivity` in `ConLeche/Kernel/Inductives/BlockInstall.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/BlockInstall.lean#L284)).
The official kernel instead transforms nested declarations into an auxiliary
mutual block.

The checker generates recursor types and rules from the checked constructors
([`genRecCheck` in `ConLeche/Kernel/Inductives/GenRec.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/GenRec.lean#L552)).
It compares the stream's recursors with the generated ones, including their
rules, and installs the stream's records when they agree
([`streamRecsCheck` in `ConLeche/Kernel/Inductives/StreamRecs.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/StreamRecs.lean#L192)).
The comparison sees the generated recursors without their rules, so the
block's own recursors do not reduce in it: a stream rule that matches the
generated one only after a reduction by its own recursor is rejected.
The input must contain recursor records; the official kernel generates its own.
The checker also verifies that the recursors' minor premises describe the
constructors as required by the theorem's ι equations
([`blockReadsOk` in `ConLeche/Kernel/Inductives/IotaRead.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/IotaRead.lean#L202)).

A type former may be declared at a type that reduces to a telescope, such as
`def MyType := Type` followed by `inductive S : MyType`. The environment keeps
the declared type; the checks use its reduced telescope
([`familyTelescope` in `ConLeche/Kernel/Inductives/Positivity.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/Positivity.lean#L99)).
Some such declarations are declined, including a `Bool` former at a
definition. A nested occurrence is rejected if its container or a member of the
container's block is def-headed and is absent from the families shown
syntactically in the block's constructor types.

### Feature flags

An inductive type's record may declare the feature flags `isImpredicative`,
`isK`, `hasProjections`, `hasEta` and `hasLargeElim`. The checker takes them as
inputs and rejects a block whose declaration does not allow them
([`blockFlagsCheck` in `ConLeche/Kernel/Inductives/StreamRecs.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/StreamRecs.lean#L263)):

* `isImpredicative` and `hasLargeElim` agree across the block;
  `isImpredicative` holds only at a proposition.
* `hasLargeElim` matches the eliminator of the recursor records. It requires
  a block that is not impredicative and either has a sort that is never zero,
  or is a single type with no constructor, or has one constructor with
  `hasEta` or `isK`.
* `isK` holds only at the first type of a single-type block that is a
  proposition with one constructor without fields.
* `hasProjections` requires one constructor, no index and a type that is not
  impredicative; `hasEta` requires `hasProjections` and a block that is not
  recursive.

A flag that is off withdraws its feature. Without `hasProjections` a type has
no projection table, so its projections are rejected; without `hasEta` it has
no structure η and is not unit-like; without `isK` it has no K-like reduction;
without `hasLargeElim` the recursors have no rules, and a recursor record with
rules is rejected. A proposition that is neither impredicative nor large
eliminating must have propositions as fields.

Nested occurrences are checked against the flags the official kernel's
auxiliary types would get: a nested proposition with one constructor without
fields is rejected, an impredicative block may not nest a type with
projections, and in a proposition whose fields must be propositions, so must
the fields of a nested container's constructors
([`nestFrameSorts` in `ConLeche/Kernel/Inductives/Positivity.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/Positivity.lean#L793)).

A block whose records declare no flags is checked at flags derived from its
declaration
([`derivedFlags` in `ConLeche/Kernel/Inductives/BlockShape.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Inductives/BlockShape.lean#L155)):
impredicative exactly at a proposition, K-like under the conditions above,
projections and η where the type is structure-like (η only in a block that is
not recursive), and the eliminator its recursor records declare. Its large
eliminator is allowed by the per-field criterion of §14, and a small
eliminator keeps its rules. The records' `isReflexive` key is optional: when
present, its value must be a boolean, and is then dropped.

### Pinned declarations

The checker reserves the declarations of `Eq`, `Nat`, `Empty` and `False`.
Their blocks pass through the ordinary installer, but must also match their
pins up to the names of universe parameters; other declarations cannot take
the reserved names
([`basisNamesOk` in `ConLeche/Kernel/Basis.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Basis.lean#L142-L149)).
The pins support the model's interpretation of these types and the checker's
handling of numeric literals and `Nat` operations (§6). The declarations of
`False` and `Eq` also determine their meanings in any model as described in §1.

`Quot` is a kernel primitive, not an inductive type. Its records, including
`Quot.sound`, must match their pins; the quotient eliminators and their
reduction rule are primitive as well (§8)
([`quotPinHit` in `ConLeche/Kernel/Basis.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Basis.lean#L203-L204)).
`Quot` and `Quot.sound` have two forms: `Quot` at `Sort u` with `Quot.sound`'s
equation in `Eq.{u}`, or at `Sort (max 1 u)` with `Eq.{max 1 u}`, in which a
quotient of a proposition is a type. The checker stores the form a record
declares, so proof irrelevance applies to quotients of propositions only in
the first form. A `Quot.sound` in a different form from the stored `Quot` is
rejected
([`quotFormOk`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Basis.lean#L229)). The model builds
the quotient at the level of `Quot`'s declared sort.

### The model of a block

The model gives an installed block's type formers and constructors sets
built from the set constructions of `ConLeche/SetModel/` at the values of the
stored types: a constructor is a tagged tuple of its fields, abstracted over
its telescope. The model interprets an inductive block using a least fixed
point of families indexed by the types' indices. For mutual blocks it uses a
least fixed tuple of families; nested fields use the container's own fixed
point. The positivity check supports the accessibility argument that places
the fixed point in the universe
([`closed_of_acc` in `ConLeche/SetModel/Access.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetModel/Access.lean#L224)).

A recursor's graph is an inductive relation of Lean, the metalanguage. It
relates a call (a class of the block, its indices and a major premise) to the
values the recursor's rules allow there
([`Algebra.Eval` in `ConLeche/SetModel/Recursor.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetModel/Recursor.lean#L101-L104)).
The rules' typing, the block's induction principle and one condition on sorts
(two decodings of a major are equal, or the motive's value there has at most
one member) make this relation give exactly one value at each call whose
indices and major fit
([`Algebra.Sound.functional`](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetModel/Recursor.lean#L158-L159) and
[`Algebra.Sound.total`](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetModel/Recursor.lean#L172)), and the
recursor denotes that value.
The model construction for an installed block is proved by
[`blockInstall` in `ConLeche/Model/Inductives/Install.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/Inductives/Install.lean#L30-L35).

## 6. The Nat operations

ConLeche reduces certain `Nat` operations on literals using Lean's `Nat`
implementation. It checks the definitions and certificates needed to justify
this fast path.

### Structural operations

The checker certifies the recurrence equations for `Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.pow`, `Nat.beq` and `Nat.ble`. It also certifies `Nat.pred`,
which is used by `Nat.sub` but has no literal fast path of its own. The
[operation list](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L717-L725)
identifies the certified names.

When checking a definition at one of those names, the checker verifies its
expected type and checks its recurrence equations by definitional equality.
It performs the equation checks before storing the operation, so the operation's
own fast path cannot justify them. A definition that fails these checks is
declined. The model proof derives the literal results
from the certified equations
([`natOpsS_install`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/NatEqs.lean#L519)).

### Well-founded operations

The checker also accelerates `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`,
`Nat.lor`, `Nat.xor`, `Nat.shiftLeft` and `Nat.shiftRight`. For these
operations it embeds definitions and certificate proofs from supported Lean
toolchains ([`NatOpPins.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/NatOpPins.lean#L1-L16)).

To accept a definition, the checker must match it by definitional equality to
a pinned definition, match the relevant pinned types, and check the associated
certificate proofs. The certificates characterize the operation using
`Nat.ble`; the model proof uses their checked statements to justify literal
reduction ([`divModS_install`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/DivModCert.lean#L843)).
The soundness theorem is parameterized by the list of pins.

### Byte array operations

The checker computes `ByteArray.size` on a byte array literal and
`ByteArray.getAsNat!` on a byte array literal and a `Nat` literal, as the
official kernel does (lean4#16917); `getAsNat!` gives `0` past the
literal's end. Both are certified like the structural operations
([`checkByteOp`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Checker.lean#L120-L130)): the
definition's type is pinned, and its recurrence equations over the
constructor form `ByteArray.mk (Array.mk l)` hold by definitional equality
before it is stored
([`byteOpEquations`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L1087-L1107)).
The equation for the first byte `x` gives its number `x.toBitVec.toFin.val`, read
through the projections of `UInt8`, `BitVec` and `Fin`.

`UInt8.ofNat`, which builds a literal's bytes, is certified the same way:
`(UInt8.ofNat n).toBitVec.toFin.val` is `Nat.mod n 256` by definitional
equality. Together the two equations give the number of each byte of a
literal. The model proof derives the literal results from them
([`byteOpsS_install`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Model/ByteEqs.lean#L474)).

The certification reads the declarations its equations name, such as
`ByteArray.mk`, `Array.mk`, `List.cons` and `Nat.mod`, with their expected
types
([`byteOpGuard`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L1138-L1144)),
and the projection tables of `UInt8`, `BitVec` and `Fin`: the first field of
each is a `BitVec`, a `Fin` and a `Nat` respectively
([`byteTowerOk`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L1189-L1192)).
Each operation reads only declarations it depends on.

### Bool and declaration order

The comparisons return `Bool` constructors, and the well-founded operations'
certificates use `Nat.ble`. The checker therefore requires `Bool` and its
constructors to have the expected types before accepting the relevant
operations ([`natOpGuard`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L961-L988),
[`natOpCod`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/CoreDefs.lean#L1020-L1027)).
`Bool` is installed from the stream like other inductive blocks; it is not
pinned.

The built-in prelude holds the four pinned inductive blocks and `Bool`;
quotient records come only from the stream. Before checking
declarations, the frontend puts the built-in prelude first,
using the stream's own declarations where available, and moves the structural
operations needed by certificates ahead of the corresponding well-founded
operations ([`preparePrelude`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/Prepare.lean#L167-L174)).
The prepared records are a permutation of the stream's records together with
any missing prelude records
([`preparePrelude_perm`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Verify/Frontend/Prepare.lean#L171-L176)).

### Maximum numeral size

The checker rejects numerals and certain computed results above a byte limit,
defaulting to 128 MiB and configurable with `--max-nat-size`. Size is measured
in 8-byte units, with a minimum of 8 bytes. The checker tests literals when
inferring their types, and tests results of `Nat.succ`, `Nat.add`, `Nat.sub`
and `Nat.mul` after computing them.

For `Nat.pow` and `Nat.shiftLeft`, the checker can refuse an operation before
computing its result based on its operands. It also refuses an exponent that
does not fit in 32 bits, and a shift count that does not fit in 32 bits when
the shifted value is nonzero
([`natOpRefusal`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Cached/StateC.lean#L326-L337)).
A refusal rejects the declaration.

## 7. The set-theory assumption

The soundness theorem assumes a set theory in which to construct a model
of the accepted declarations. This section describes that assumption and
its relation to a consistency analysis of Lean.

### The interface

The [`SetTheory` class](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetTheory/Core.lean#L95-L133)
specifies membership, extensionality, pairing, union, power set,
regularity and replacement for arbitrary Lean functions. It also assumes
an ω-chain of Grothendieck universes, each a member of the next; the
[`IsTGUniverse` predicate](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetTheory/Core.lean#L89-L93)
states universehood in Tarski's form with transitivity.

Infinity is derived from the interface, and choice comes from Lean's
meta-logic. The derived set operations are in `ConLeche/SetTheory/Derive/*`.

### The bridge and relative consistency

The separate `bridge/lean4lean-model` package relates the interface to
Carneiro's consistency analysis of Lean. Its theorem
[`carneiro_implies_conleche`](https://github.com/leanprover/con-leche/blob/master/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L200-L202)
constructs a `SetTheory` instance on Mathlib's `ZFSet` from a strictly
increasing ω-sequence of inaccessible cardinals, the hypothesis used in
that analysis. The main ConLeche libraries do not depend on Mathlib.

The consistency result is relative to the existence of a `SetTheory`
instance: under that assumption, an accepted input with Lean's `False`
declaration cannot also declare a constant of type `False` (§1). The
Lean proof does not establish the existence of such an instance without
an additional assumption, so it does not prove Lean's own consistency
unconditionally.

## 8. Axioms

This section describes which axiom declarations the checker accepts and
how it handles compiler-trust declarations.

### Standard axioms and `sorryAx`

The checker accepts `propext` and `Classical.choice` after checking their
[pinned types and prerequisite inductive shapes](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/StdAxioms.lean#L173-L202).
Both are true in the set model: `propext` by extensionality of
propositions and `Classical.choice` by choice. `Quot.sound` belongs to
the pinned `Quot` block.

The checker checks a `sorryAx` declaration for well-formedness but
installs nothing for it. A declaration that uses `sorryAx` after the
input has declared it is declined. If no earlier declaration of the input
declares `sorryAx`, the use is rejected, as the use of any unknown constant
is. A declaration of another kind at that name is rejected. In ordinary
checking, other non-standard axioms are declined; comparison mode can
accept a challenge axiom justified by the solution (§1).

### Allowing axioms

With `--allow-axioms`, the checker accepts every well-formed axiom and
treats it as an opaque constant whose value it does not know. An axiom can
state anything, `False` included, and can stand for data. `sorryAx` is one
of these axioms: the checker installs it, and declarations can use it. An
axiom whose type is ill-formed is still rejected.

An accept says that every declaration checks against the axioms the input
declares. Whether those axioms are acceptable is for the caller to decide.

The option does not cover the names whose constants the checker computes
with. A declaration at one of these names must pass the checks that certify
the computation (§6), and an axiom has no value to check:

* the certified `Nat` and byte array operations, `String.ofList` and
  `Char.ofNat` (rejected);
* `Lean.reduceNat` and `Lean.reduceBool` (rejected);
* `String` (declined).

An axiom at the name of a pinned basis declaration (`Nat`, `Eq`, `False`,
`Empty`, `Quot` and their constructors and recursors) is refused as well. So
is a pinned axiom, standard or compiler-trust, whose type differs from the
pin.

What the checker computes with must not rest on an axiom of the input
either. If a declaration at one of these names depends on a non-standard
axiom, or if one that the certificates of these operations use does, the run
is declined, and the message names the operation and the axiom
([`axiomRule`](ConLeche/Cached/AxiomRule.lean)). The check looks at the whole
input, wherever the axiom is declared. The modular modes do not make it.

The pure checker states the rule with a closure
([`axiomBehind`](ConLeche/Kernel/AxiomRule.lean)): it collects the names that
these checks read, then the names that the declarations of those names mention,
and so on. None of the collected names may be a non-standard axiom. The cached
checker visits each constant once and gives the same answer
([`axiomRule_iff`](ConLeche/Verify/Cached/AxiomRuleC.lean)).

### What an accept with allowed axioms shows

An axiom can be false, so an accepted input need not have a model as a
whole. The theorems for `--allow-axioms` are about each declaration and the
axioms it depends on, which are those that Lean's `#print axioms` lists.

* **One input.**
  [`IsModelWithAxioms`](ConLeche/IsModelWithAxioms.lean) says that a
  declaration holds in the model if the type of every non-standard axiom it
  depends on is non-empty there. Every input that `checkDecls` accepts has such a
  model
  ([`isModelWithAxioms_exists`](ConLeche/Model/PureChecker.lean)). The
  theorems about runs are
  [`json_isModelWithAxioms`](ConLeche/Model/IsModelJson.lean) for
  `--allow-axioms -- <file>` and
  [`oleans_isModelWithAxioms`](ConLeche/Model/IsModelOlean.lean) for
  `--allow-axioms --olean --search-path=<dirs> -- <root>`.
* **A challenge and its solution.**
  [`IsModelOfSolved`](ConLeche/IsModelOfSolved.lean) says that a declaration of
  the challenge holds if the axioms behind the holes it depends on have
  non-empty types in the solution's model.
  The theorems about runs are
  [`compare_json_isModelOfSolved`](ConLeche/Model/IsModelCompare.lean) for
  `--allow-axioms --compare -- <c> <s>` and
  [`compare_oleans_isModelOfSolved`](ConLeche/Model/IsModelCompareOlean.lean)
  for `--allow-axioms --olean --compare --trusted-search-path=<T>
  --search-path=<D> -- <c> <s>`.

No theorem covers `--allow-axioms` with the modular modes.

An axiom assumes only that its type is non-empty. For the theorem,
`axiom n : T` therefore says as much as an axiom `h : Nonempty T` followed by
`opaque n : T := Classical.choice h`
([`satisfiable_nonempty`](ConLeche/Semantics/IsModelBasis.lean)): of the value
of `n`, only its membership in `T` is claimed. A later axiom that describes
this value can be false in the model. After `axiom n : Nat` and
`axiom h : n = 5`, nothing is claimed about what uses `h`. Declare an axiom
together with its property instead, as an element of a subtype:
`axiom n : {n : Nat // n = 5}`.

The type of `sorryAx` is empty in
every model, so nothing is claimed about a declaration that uses it.

The proof needs that a declaration checks alike in the whole environment and
in the part of it that rests on true axioms only.
[`checkDecl_local`](ConLeche/Verify/Locality/Record.lean) shows this for every
kind of declaration: the verdict depends on what the declaration mentions, and
on nothing else in the environment. Its documentation lists what a certified
operation reads besides.

### Compiler-trust declarations

The checker handles the [compiler-trust family](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/TrustAxioms.lean#L9-L39)
using pinned declarations:

* `Lean.trustCompiler` is installed as an opaque with value `True.intro`.
* `Lean.reduceNat` and `Lean.reduceBool` are checked as opaques, with
  their values checked for definitional equality to the identity function.
* `Lean.ofReduceNat` and `Lean.ofReduceBool` are accepted with pinned
  types only after the corresponding reduce operation has been installed.
  Their statements are true in the model because that operation is the
  identity.

### Native evaluation

Axioms generated by `native_decide`, `decide +native` and `bv_decide`
are declined in ordinary checking, and accepted like other axioms with
`--allow-axioms`. The diagnostic identifies the tactic
from the generated axiom's name. ConLeche does not run native code or
run a decision procedure to establish the proof.

## 9. What the theorem does not cover

The soundness theorem has limits at the input, runtime and command-line
boundaries. This section describes those limits and points to the covered
runs in §1.

### Input interpretation

For lean4export input, the theorem describes the parsed declaration records.
Which record a line yields is specified by the JSON grammar and the format
schema (§2); the proofs do not show that the schema gives each field the
meaning lean4export intends, or that the decoder preserves the meaning of
the export file.
[`preparePrelude_perm`](ConLeche/Verify/Frontend/Prepare.lean) shows that
preparation retains every parsed record unchanged and adds only prelude
records; the fold checks the resulting declarations (§5 and §6).

For `.olean` input, the theorem uses ConLeche's
[`decodeModuleSpec`](ConLeche/Frontend/Olean/View.lean). Agreement with
Lean's loader is tested on `Init` by `tests/olean-compare.sh`, not proved.
The ordinary `--olean` closure run reads private views without comparing a
module's views, so its theorem does not describe the exported view seen by
an importing module. A module home check compares the views (§2).

### Runtime assumptions

The connection between a real run and the IO model is assumed (§2): file
operations must agree with one snapshot, `liftIO` actions must not change
what those operations see or terminate the process with exit code 0, and
Lean's compiler and runtime must execute the code as written. A theorem
composing several runs assumes the same snapshot for all of them.

The checker also uses the Lean runtime's hash of `Nat` literals, a C
function; the proof assumes it behaves as a function of the number. The boundary is described
in [`CheckerIO`](ConLeche/Frontend/CheckerIO.lean), and
`tests/trust-surface.sh` checks parts of it textually.

### Runs and results

The run theorems cover the exact argument forms listed in §1, and with
`--allow-axioms` those listed in §8. They do not
cover `--trusted` or the scheduler's own result (`--schedule`); the modular
theorem instead composes the graph check and module worker results (§2).
A decline or rejection carries no soundness claim.

The soundness proof does cover the checker's deliberate acceptances beyond
the official kernel. §14 lists those and the other departures.

## 10. Naming conventions

Names in the checker and its proofs use recurring markers for variants and
well-formedness conditions.

| Marker | Meaning | Example |
|---|---|---|
| `C` | A cached-checker counterpart of a pure definition | [`checkDeclC`](./ConLeche/Cached/ParsedC.lean) |
| `I` | A variant that also handles an inductive family's index arguments | [`checkStructFieldSortsI`](./ConLeche/Kernel/Inductives/SumInstall.lean) |
| `F` | A definition over `FEnv`, an environment with a lookup index | [`natLitSupportedF`](./ConLeche/Kernel/FEnv.lean) |
| `D` | The direct parser or a function over its output | [`parseExportD`](./ConLeche/Frontend/ExportC.lean) |
| `WF` | Well-formedness | `EnvWF`, `BlockWF` |
| `_pure`, `_cached` | Theorems about the pure fold and the cached fold, respectively | [`no_proof_of_False_pure`](./ConLeche/Model/Fold.lean), [`no_proof_of_False_cached`](./ConLeche/Verify/Cached/MainC.lean) |

### Module visibility

The module headers distinguish exposed implementation bodies from proof
interfaces. Checker files use `@[expose] public section` so the proofs can
unfold their definitions. The set-theory interface, set
constructions, and semantics likewise expose their bodies. Model and
verification files use `public section`, exposing statements while keeping
proof bodies private.

## 11. Module map

This map points to the checker, its soundness proof, and supporting tools.

### Running and checking

These modules turn input files into declarations and check them.

| Location | Contents |
|---|---|
| [Main.lean](./Main.lean), [ConLeche/Driver/](./ConLeche/Driver/) | The binary entry point, command-line interface, IO driver, modular checking, scheduling, and comparison. |
| [ConLeche/Frontend/](./ConLeche/Frontend/) | The lean4export line scanner and the parse state, `.olean` reader, input preparation, and IO interface; `Paths.lean`, the safe names and how a path is formed. |
| [ConLeche/Kernel/](./ConLeche/Kernel/) | The pure checker specification, including expression checking, declaration installation, inductive types, and pinned declarations. |
| [ConLeche/Cached/](./ConLeche/Cached/) | The cached checker used by the binary, including declaration checking and stream indexing. |
| [ConLeche/PinGen/](./ConLeche/PinGen/), [pins/](./pins/) | Generation of the Nat operation pins and certificates, and their committed output. |

### Semantics and proofs

These modules define the model and connect it to accepted checker runs.

| Location | Contents |
|---|---|
| [ConLeche/SetTheory/](./ConLeche/SetTheory/), [ConLeche/SetModel/](./ConLeche/SetModel/) | The set-theory interface and the set constructions used in the model: telescope functions, tuple towers, tagged sums, least fixed points; and a recursor given by its rules, with the theorem that they determine it. |
| [ConLeche/IsModel.lean](./ConLeche/IsModel.lean) | The semantics of declaration streams. |
| [ConLeche/Semantics/](./ConLeche/Semantics/) | The laws of `Expr.eval`, the semantic invariant, and facts about models of declarations. |
| [ConLeche/Rules/](./ConLeche/Rules/), [ConLeche/Verify/Rules/](./ConLeche/Verify/Rules/) | Relational rules for the core checker and proofs connecting checker runs to those rules. |
| [ConLeche/Json/](./ConLeche/Json/) | JSON values and the JSON grammar as a relation between bytes and values. |
| [ConLeche/Verify/](./ConLeche/Verify/) | Proofs about checker functions, the cached implementation, input parsing (the line scanner's specification, its main theorems and their proofs are in `Verify/Scan/`), and driver runs. |
| [ConLeche/Model/](./ConLeche/Model/) | Soundness of the rules and declaration checking, construction of models, and proofs for modular checks and comparisons. |
| [ConLeche/Modular.lean](./ConLeche/Modular.lean), [ConLeche/Modular/](./ConLeche/Modular/) | The modular checking conditions and the theorem over an abstract interface of models. |
| [ConLeche/Accepts.lean](./ConLeche/Accepts.lean), [ConLeche/MainTheorem.lean](./ConLeche/MainTheorem.lean) | The file-level statement used for `False` and the main theorems about accepted runs. |
| [ConLeche/Challenge.lean](./ConLeche/Challenge.lean) | The theorem statements with checker functions and proofs left as holes, used by `scripts/selfcheck.sh`. |

### Supporting files

These directories contain the set-theory bridge, tests, and development tools.

| Location | Contents |
|---|---|
| [bridge/lean4lean-model/](./bridge/lean4lean-model/) | The Mathlib bridge instantiating the set-theory interface. |
| [tests/](./tests/) | Lean tests, fixtures, expectations, and gate scripts. |
| [scripts/](./scripts/) | Fixture generators, performance and stream tools. |

## 12. Gates

The test gates check the project's boundaries, proof dependencies, and
checker behavior. CI runs `lake test` and the standard battery,
`tests/arena.sh`.

### Boundaries and proof dependencies

These gates check what the checker and its proofs depend on:

- `tests/layering.sh` enforces import boundaries between the implementation,
  theory, driver, and `.olean` reader, and keeps the line scanner free of
  its specification and proofs.
- `tests/trust-surface.sh` scans for compiler escapes and checks restrictions
  on runtime IO. It also pins the build file and native sources by content.
- `tests/plain-reach.sh` checks the specification-tier declarations reachable
  from the compiled `main` against a list of permitted declarations and their
  reasons. `tests/binary-link.sh` checks that the binary links no module of
  the `Lean` package, and that the compiler specialised the cached core to its
  entry points.
- `lake test` builds the test library, including the axiom pins for the
  proofs. The standard battery also builds that library and checks that the
  generated pin dump is current.

### Checker tests

The standard battery checks verdicts and behavior across input formats and
execution modes:

- The arena tutorial and end-to-end fixtures have pinned verdicts; the suites
  also run in trusted mode and with different worker counts.
- `tests/challenge.sh` checks that the challenge builds with only its expected
  `sorry` warnings. `scripts/selfcheck.sh` compares the challenge with the
  solution using both `.olean` files and exported JSON, and checks the
  justified names against `comparator.json`.
- `tests/olean.sh` checks committed and corrupted `.olean` fixtures, while
  `tests/olean-compare.sh` compares the reader's records for `Init` with the
  exporter's records.
- Other fixtures check command-line behavior, output sanitization, and shared
  expressions.

### Documentation checks

The documentation gates keep quoted declarations and source links current.
`tests/quote-gate.sh` compares declaration-headed Lean quotes with their
source. `tests/overview-links.sh` checks relative link targets and compares
cited source lines in `OVERVIEW.md` and `README.md` with
`tests/overview-links-expected.txt`.

When a citation moves or its source changes, re-read the citing text and fix
it if needed, then run `tests/overview-links.sh --update`.

## 13. What the environment stores beyond Lean's

The checker's [`Env`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L511-L514)
stores constants and projection tables derived from declarations. Some stored
information corresponds to Lean's environment; other information is computed
from the declarations to support checking.

### Information about inductives and recursors

The environment records information about inductive families, constructors
and recursors alongside their types
([`IndCaps`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L237-L272) and
[`ConstantInfo`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L338-L360)).

| Entry | Stored information |
|---|---|
| Inductive family | Its block members, parameter and index counts, constructors, whether it has structure η (structure-like, in a block that is not recursive, and `hasEta` where the record declares flags), and a flag indicating that its result sort is never zero at any universe instantiation. |
| Constructor | Its family name and its parameter and field counts. |
| Recursor | Its major premise's argument position, the length of the argument prefix used by its rules, its K flag and its rules. |

A [`RecRule`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L168-L174)
stores the constructor, field count and right-hand side, as Lean's rule does.
It also stores a [firing mode](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L152-L155): ordinary, nested, or the level instantiation used
by a quotient eliminator. The installer derives the mode for inductive rules
from the recursor declaration
([`recFire`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Install.lean#L38-L50)).

### Projection tables

A [`ProjTable`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Env.lean#L302-L313)
stores the constructor and the result-type body of each field projection of a
structure-like member, or, where the record declares flags, of a member with
`hasProjections`. The installer derives the table from the constructor type
([`blockTables`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Install.lean#L60-L69)).
Lean's kernel instead computes projection types from the constructor type when
needed. For a projection from a propositional structure, the checker verifies
the required proposition restrictions at the use, rather than storing them
([`checkProjGuard`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Core.lean#L1182-L1192)).

### Lookup indexes and omitted values

[`FEnv`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/FEnv.lean#L203-L228)
adds lookup indexes and flags for whether `Nat` and string literals can be
read. The indexes support lookup over the same environment data.

The checker stores less than Lean for some declarations: it keeps a theorem
without its value and stores an opaque constant as an axiom
([`declConstants`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Kernel/Install.lean#L80-L93)).

## 14. Where the checker departs from the official kernel

ConLeche follows the shape of Lean's kernel, but differs in conversion,
accepted declarations and module checking. This section summarizes the
differences; §3, §5, §6 and §8 describe the relevant checks.

### Conversion and elimination

ConLeche uses the following conversion and elimination rules:

* Proofs are compared by their types before either is reduced, so a proof
  without a normal form need not stop the comparison (§3).
* Theorems are opaque: their values are never unfolded (§3).
* A recursor's major premise is rescued from its type or projections before
  reduction; as in the official kernel, a major premise that is a proof is
  never reduced (§3). The structure rescue applies at every instance of a
  structure with η, as in lean4#16595; the released kernel skips instances
  that are propositions.
* The checker has a wider notion of unit-likeness, including function spaces
  into unit-like types and structures whose fields are propositions or
  unit-like types (§3).
* A partially applied recursor of a K-like or η type is η-expanded and
  ι-reduced, as in lean4#15374 (§3).
* A recursor's major premise that is a `Nat` literal over the maximum numeral
  size is refused where it is converted to a constructor application (§6); the
  official kernel does not test the size there, but inference refuses such a
  literal first.
* An input whose inductive types declare the feature flags is checked at them,
  so `Acc` and other recursive predicates have only a small eliminator there
  (§5). Without flags, the features are derived from the declarations.
* An input that declares `Quot` at `Sort (max 1 u)` has quotients of
  propositions as types, as in lean4#15023 (§5).
* Universe levels are compared semantically and completely. Official v4.37.0
  can reject levels that are equal at every assignment, such as
  `max (imax (u+1) u) 1` and `max (max (imax (u+1) u) 1) (u+1)`; from v4.38.0
  its comparison is complete as well (lean4#15198).
* Without declared feature flags, a non-nested block with one family and one constructor, whose result sort
  can be zero, can have a large eliminator; the released kernel gives it a
  small eliminator. For a `Prop` family, each field must be a proof or a
  result index; otherwise each field's sort must be at most the result sort.
* When proof irrelevance does not establish equality, the checker continues
  the comparison; the official kernel can stop with failure.
* Opaque theorems and the order of recursor reduction can make conversion
  incomplete: the checker can reject a declaration that Lean accepts by
  reducing a proof (§3).
* A recursor that loops is specialised to its parameters, motives and minor
  premises, and its rules and their arguments are normalized once (§3). This changes the cost of
  a reduction, not its result. The option `--no-loop-partial-evaluation` turns
  it off.
* The head normal form of a lambda-expression is not stored in a memo: the
  expression is its own head normal form. The result is the same.
* When one side is a closed, fully applied constructor of a type that is
  never a proposition, has no η law and is not `Nat`, the other side is
  head-normalized at once. The official kernel does this only for
  `Bool.true` (§3).

The soundness proof covers the checker's acceptances beyond the official
kernel.

### Restrictions on declarations

ConLeche checks declarations against requirements needed by its model and
its treatment of input records:

* In ordinary checking, non-standard axioms, uses of `sorryAx`, and proofs
  by `native_decide` or `bv_decide` are declined, subject to the exceptions
  in §8. `--allow-axioms` accepts them, except at the names the checker
  computes with, and declines an input whose axioms these constants depend on.
* Well-founded `Nat` operations are accelerated only when their definitions
  match supported pins; a stream matching none is declined. The official
  kernel accelerates by name (§6).
* The pinned basis declarations must have the expected shapes (§5).
* Declarations at names read by literals must have the expected level
  parameters and types.
* `Bool` must have the expected types where `Nat` operations require it (§6).
* Inductive blocks must include recursor records; the official kernel
  generates its own (§5).
* A recursor's minor premise may consume a constructor field annotation only
  when it is stored as the identity on its type, in a rule at the recursor's
  own parameters whose types match the constructor's up to that consumption.
  The official kernel consumes `optParam`, `autoParam`, `outParam` and
  `semiOutParam` by name.
* Declarations at `Lean.reduceBool` and `Lean.reduceNat` must be opaque
  constants, and `sorryAx` must be an axiom (§8).
* The structural `Nat` operations' fast path is certified at install, and a
  definition that fails the certification is declined; the official kernel
  trusts the fast path by name (§6).
* The byte array operations' fast path and `UInt8.ofNat` are certified the
  same way. A declaration at one of these names, as at a structural `Nat`
  operation's, must be a definition; any other kind is rejected (§6).
* `String` must be the structure of `String.ofByteArray` with fields
  `toByteArray : ByteArray` and `isValidUTF8 : toByteArray.IsValidUTF8`,
  declared after the byte array literal's constants, and the toolchain's
  UTF-8 certificates must check at its declaration; otherwise the
  declaration is declined. The official kernel reduces a string literal's
  projection at `String` by name and checks nothing about `String`.
* A string literal is compared with an application of `String.ofList` by
  rewriting the literal to `String.ofList [Char.ofNat c₁, …]` before lazy unfolding
  unfolds `String.ofList`. Official v4.36 tries this comparison only after lazy
  unfolding, and lean4#16917 does not try it at all.
* A declaration at `String.ofList` or `Char.ofNat` must be a definition whose
  certificates check at its declaration: `String.ofList` must give a character
  list's UTF-8 bytes, and `Char.ofNat` must keep a valid code point. A
  definition that fails is declined, and any other kind is rejected. The
  official kernel checks nothing about these names.
* A byte array literal is declined unless `ByteArray` is the structure of
  `ByteArray.mk` with the field `data : Array UInt8`. The official kernel
  reduces a byte array literal's projection at `ByteArray` by name.
* With declared feature flags, a nested occurrence of a proposition with one
  constructor without fields is rejected even where that type is declared
  without `isK`; the official kernel rejects it only where it is declared
  with `isK`. The checker does not store a type's flags (§5).
* A nested block is checked through its containers at their concrete
  instantiations, without an auxiliary mutual block (§5).
* The stream's recursors are installed after comparison with the generated
  recursors; the official kernel installs its own (§5).

### Reading the export

A string in the export, whether a string literal or a name component,
must denote a sequence of Unicode scalar values. Bytes that are not
UTF-8, and a `\u` escape of a surrogate that is not one half of a pair,
make the export invalid, and the checker rejects it. The official
kernel's reader replaces either with U+FFFD, so it can take two different
literals to be equal.

A big number in an `.olean` file of format 5 that is not in normal form
(§0) makes the file malformed. Lean loads such a file, and its runtime
then gives the number another value than its digits say: a scalar is never
equal to a big number, and a leading zero digit changes comparisons.

### Modular checking

Modular checking validates the `.olean` views and imported contexts instead
of trusting the files (§2):

* A module is rejected if its context gives a name it reads a different
  meaning from the module it reads it from. Lean accepts such name capture.
* A module's three parts must agree, its context records must satisfy their
  syntactic clauses, and context records that read each other are rejected.
  The official kernel trusts imported files.
* A module that a Lean release before v4.34.0 built, exporting a `partial`
  definition, is rejected: its exported part states the definition as a safe
  axiom (lean4#14609). Lean accepts the files.
* The constants of a module are read from its `constants` array, not from
  the prefix trees over their names that Lean v4.37 and later store beside
  it. Lean's import looks constants up in the trees, so a crafted file can
  make Lean see other constants than the checker checks.
* Each loaded copy of a name has its statement checked as its own module
  reads it; copies whose statements have different meanings are rejected.
  Lean compares the statements as expressions and can accept such copies.
* A module's imports are read from the start of its `M.olean`, where Lean's
  compactor writes them, and a module whose root names an imports array
  elsewhere in the file is declined. Lean reads the imports wherever the root
  points.
* A module's private and exported views must decode in full where a run
  reads the module whole (a closure run, or the module's own worker). This
  includes every theorem's value, also one that no check reads: the copy of
  a theorem that the merge drops, or a compared challenge's hole. Under
  `--constant`, only the checked values are read. A view that does not
  decode is an error; Lean maps the files and never reads such a value.
* A module name whose components are not all safe names (§0) is
  rejected, on the command line and in an import. Lean resolves such a
  name to a path, which can lie outside the search path or name another
  module's file.

### Checks used by the proof

Verified mode performs checks that the soundness proof uses and the official
kernel does not make:

* It checks the full-grade types of opened bodies in lambda comparisons and
  η, the type of the reduct at the η of a partially applied recursor, and proof irrelevance between the major and the constructor application
  in K-like rescues (§3).
* It performs three additional checks in the inductive installer:
  * For a `Type` block, the fields of each constructor's positivity normal
    form have sorts bounded by the family's sort with members replaced by
    variables.
  * Each constructor type with its block members replaced by variables
    type-checks in their context.
  * At every recorded normal form of a constructor, each recursive field
    agrees with the reference form's telescope, head and indices, and with
    the class of its inductive hypothesis.

Trusted mode omits checks used only by the proof and is outside the soundness
theorem.
