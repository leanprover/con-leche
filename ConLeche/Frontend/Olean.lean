module

public import ConLeche.Frontend.Olean.Records
public import ConLeche.Frontend.Olean.Index
public import ConLeche.Frontend.Olean.Group
public import ConLeche.Frontend.Olean.Present
public import ConLeche.Frontend.Olean.Snapshot

@[expose] public section

/-!
# Reading `.olean` files: the public interface

**Import this module.**  Outside `ConLeche/Frontend/Olean/` and its proofs
`ConLeche/Verify/Frontend/Olean/`, nothing imports the tree's other modules
(`tests/layering.sh`) but `ConLeche/Frontend/Olean/Snapshot.lean`: the specification's notions
over a snapshot (`ViewOf`, `InClosure`, `HdrClosure`, `Loads`, `FS.AgreeUnder`), which the main
theorems' statements import without the reader's upper layers.  The names below are the interface; everything else the
tree declares (`moduleSkel`, `parseAt`, `runPasses`, `sGo`, `rootAt`, `findModule`,
`readPart`, `readImportsAt`, ...) is public only because checker code
is exposed and its proofs unfold it: a definition an exposed definition mentions
cannot be `private`.  It is not an interface, and may change at will.

**Files.**  `Part.ofBytes path bytes : Except CheckError Part` validates one file
(`headerOk` its header alone); `ModFiles` holds a module's (`M.olean`, and the two others where a view needs
them).  A view is named by its level, `OLeanLevel`: `.exported`, `.server`, `.private`.

**Views.**

| name | theorem (`ConLeche/Verify/Frontend/Olean/`) |
|---|---|
| `decodeModuleSpec f level : Option ModDecoded`, not executable | the definition of a valid view |
| `parseView f level : Option ModDecoded` | `parseView_eq_spec` |
| `parseAllViews f : Option AllViews`, each object once | `parseAllViews_eq` |
| `checkViews m f l : Except CheckError (Array Expo)`, over the load `l` | the parts against each other, a home's check (a mismatch exit 1) |

**Reads of a part of a view.**

| name | theorem: where the view parses, the read returns its part |
|---|---|
| `readNamePositions f level : Option NamePositions` | `readNamePositions_of_view` |
| `readEntry f level c : Option (CEntryF Name Expr)` | `readEntry_of_view` |
| `readStmts f level cs : Option (List ConstantVal)` | `readStmts_of_view` |
| `readEntries f level cs : Option (List (CEntryF Name Expr))`, one memo | `readEntries_of_view`; `readEntries_eq` (each `readEntry`, on every input) |
| `readKinds f level cs : Option (List (CKindF Name Unit))`, no expression | |
| `importsPre bytes : Option (Array ImportRec)`, on a prefix of `M.olean`, every import's module name a `safeModName` | `importsPre_extract`, `importsPre_prefix`, `importsPre_safe` |

**Through the IO class** (`CheckerIO`), by module name along a search path (`Roots`: the
search path with the roots a run resolved, each once; a `SearchPath` is one with none).

| name | theorem (in the model, on a snapshot) |
|---|---|
| `parseModName string : Option Name`, a `safeModName` only | `parseModName_safe` |
| `modDir d m`, `modFile d m ext : System.FilePath`: `m`'s components appended to `d` (`joinName`) | `under_modFile`: below `d` at a `safeModName` |
| `readFiles sp m level : μ (Except CheckError ModFiles)`: `findModule`, then `readFilesAt loc m level` | `readFiles_ok`, `readFiles_of_all`; through resolved roots, `readFiles_sub`, `readFiles_rev` |
| `readView sp m level : μ (Except CheckError ModDecoded)` | `readView_of_all` |
| `OleanReads μ`: a worker's reads of the files (a module's imports, a view's files, a part's name positions); `OleanReads.ofPath sp` on the search path | |
| `homeOf m f : Except CheckError (Loaded × Array Expo)`: a module's home off its private part's files, `loadAt`, then `checkViews`, then the exported part parsed whole (`parseView`) | `WorkerAccepted.parts` |
| `readAllViews sp m : μ (Except CheckError (AllViews × Array Expo))`, for the tools | `readView_of_all` |
| `moduleImports sp m : μ (Except CheckError (Array ImportRec))` | `moduleImports_of_view` |

**The import closure.**

| name | theorem |
|---|---|
| `closureOrder sp roots : μ (Except CheckError (Array Name × Roots))` | `closureOrder_ok`: holds the roots, each module after its imports; the roots it resolved read off the snapshot |
| `loadClosure sp n roots jobs : μ (Except CheckError (Array Loaded × Roots))`, a theorem's value left in the file | `loadAt_spec`, through `readOleansAt_ok` |
| `mergeAll ls : Except CheckError Merged` | `mergeAll_ok`: every constant stands in the merge |
| `blocksOk mg : Except CheckError Unit` | `blocksOk_good`: the stored constants' blocks agree |
| `emitAll mg rs : Emit`, `declsOf em` | `emitAll_spec`, `emitAll_covers` (visited means declared), `declsOf_thm`, `declsOf_from` |
| `readOleansAt R roots constants jobs pace lenient homes : μ (Except (CheckError × Nat) OleanRead)`, a theorem's value a reference | `readOleansAt_ok`, `readOleansAt_thm`, `readOleansAt_filled` |
| `readValue sp values c code : μ (ValueCache × Except CheckError Expr)`, what a reference stands for | `readOleansAt_filled`, `checkMainG_oleans_accept` |
| `readOtherValues sp values c checked codes : μ (Except CheckError Unit)`, the values no check of `checked` reads | `readOtherValues_spec`; with the checks', `readOleansAt_views` |
| `readOleansFull sp roots constants jobs : μ (Except (CheckError × Nat) (Array Declaration))`, with every value read, for the tools that compare records | |

**A worker's reads** (one module `M`, against what Lean loads for it).

| name | theorem |
|---|---|
| `headerFixpoint imps isModule imports : μ (Except CheckError HeaderLoads)`: every module Lean's `importModulesCore` loads for a header, in its order, with the part (`LoadFlags.level`) | none needed: a presentation decides only whether a verdict is Lean's |
| `pubClosures ld : Array ModSet`: each loaded module's public-import closure | |
| `workerReads rd m jobs : μ (Except CheckError WorkerReads)`: the fixpoint, the name index of the loaded parts (`nameIndexOf`), Lean's clash rule (`clashOk`, by `subsumesF`) over every loaded name and freshness (`freshOk`), each a reject | |
| `groupRecord mg n : Except CheckError Declaration`: one inductive group's record, validated as `blocksOk` validates a block; `readGroup` gathers it from one part | `groupRecord_from`, `groupRecord_valid` |

Here `roots` are the modules the closure starts from, and `constants` the constants the
records start from (`none`: every constant of the closure), as lean4export's arguments after
`--` do.

Where a view parses, the other reads succeed and return their part of it.  Not the
converse, on purpose: a read looks only at what it needs, and a reader may rely on a
file only through a full parse of it.
-/
