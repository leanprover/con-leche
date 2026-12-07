module

public import ConLeche.Frontend.Olean.Spec

@[expose] public section

/-!
# Reading `.olean` files: a module's imports from the start of its file

**A performance shortcut.**  Lean takes a module's imports from the root
`ModuleData` the header names (`CompactedRegion.read`, then
`ModuleData.imports`, `importModulesCore` in `src/Lean/Environment.lean`).
That root is the last object of the file, so reading it means reading the
whole file, and the import graph of a CFSG-scale closure (`--check-graph`),
and every worker's walk over its imports, would read every module's file
whole.  Instead the imports are read off the start of `M.olean`, relying on
how Lean's compactor lays a file out: it copies a constructor's fields depth
first in field order (`insert_constructor`, `src/runtime/compact.cpp`), and
the imports are the root's first field, so their names, the `Import`
objects and the imports array are the file's first objects, from
`dataStart` on, the array the first array object.  The read walks the
objects from `dataStart` (`hdrWalk`; a constructor's size is its header's
`m_cs_sz`, a string's its `m_size` past its 32-byte header, each rounded up
to a word, as `object_compactor::alloc` lays them out) to the first array,
and decodes it in the region of the bytes up to its end (`importsPre`).  The
result is a function of that prefix alone (`importsPre_extract`,
`ConLeche/Verify/Frontend/Olean/Reads.lean`).

**It is a partial read, checked by the full one.**  Every full read of a
module (`decodeModuleSpec` and the parsers proved to be it, the load
`loadAt`) checks that the root's imports field points at the array the walk
finds (`importsAtStart`), and declines a file laid out otherwise
(`viewError`): a layout Lean's compactor does not write, where the shortcut
would read other imports than Lean.  Every module of a run is read in full
somewhere (`--olean` loads every module of the closure; in a modular run,
each module's own worker), so in a run that accepts, every read of the
start of a file found the root's imports.  `--check-graph` reads the starts
alone: its graph is Lean's where the modules' full reads accept.
-/

namespace ConLeche.Frontend.Olean

open ConLeche

/-- The outcome of the walk to the imports array: its location and the
end of its element pointers; the walk ran off the bytes given; or an
object the import section does not hold. -/
inductive HdrWalk where
  | found (c e : Nat)
  | short
  | bad
  deriving Inhabited, BEq

/-- An object size rounded up to a word. -/
def wordUp (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The bytes an object of the import section takes at location `g`: a
string its `m_size` past its 32-byte header, a constructor or a bignum
its header's `m_cs_sz`, rounded up to a word. -/
def hdrAdv (b : ByteArray) (g : Nat) : Nat :=
  wordUp (if (rdU8 b (g + 7)).toNat == tagString then 32 + (rdU64 b (g + 8)).toNat
    else (rdU8 b (g + 4)).toNat + 256 * (rdU8 b (g + 5)).toNat)

/-- **The walk to the imports array** from location `g`: every object
up to the first array is a constructor (a name, an `Import`), a string
or a bignum, laid end to end; each read is inside the bytes. -/
def hdrWalk (b : ByteArray) (g : Nat) : HdrWalk :=
  if _h : g + 16 ≤ b.size then
    if (rdU8 b (g + 7)).toNat = tagArray then
      if g + 24 + 8 * (rdU64 b (g + 8)).toNat ≤ b.size then
        .found g (g + 24 + 8 * (rdU64 b (g + 8)).toNat)
      else .short
    else if (rdU8 b (g + 7)).toNat ≤ 243 ∨ (rdU8 b (g + 7)).toNat = tagString ∨
        (rdU8 b (g + 7)).toNat = tagMPZ then
      if _hs : 8 ≤ hdrAdv b g then hdrWalk b (g + hdrAdv b g) else .bad
    else .bad
  else .short
termination_by b.size - g
decreasing_by omega

/-- The imports array at location `c` of a region, decoded. -/
def importsIn (r : Region) (c : Nat) : Option (Array ImportRec) := do
  unless r.tag c == tagArray do none
  let n := (rdU64 r.bytes (c + 8)).toNat
  unless c + 24 + 8 * n ≤ r.fileEnd c do none
  let imps ← r.objArrayGo c (c + 24) n 0 (Array.mkEmpty n)
  imps.mapM fun i => importSkel r i >>= ImportF.mapM (nameP r)

/-- **A module's imports from the start of its exported file**: the walk
to the imports array, and the array decoded in the region of the bytes
up to its end (the base address from the header). -/
def importsPre (b : ByteArray) : Option (Array ImportRec) :=
  match hdrWalk b dataStart with
  | .found c e =>
    let pre := b.extract 0 e
    importsIn (Region.single ⟨rdU64 pre 80, pre⟩) c
  | _ => none

/-- **The imports array is where the shortcut looks for it**: the root `ModuleData` of
`M.olean`, in that file's region, has its imports field pointing at the array the walk
from the file's start finds. -/
def importsAtStart (ex : Part) : Bool :=
  let r := Region.single ex
  match hdrWalk ex.bytes dataStart, r.loc ex.moduleDataAddr with
  | .found c _, some g => r.isCtor g 0 5 && r.loc (r.fld g 0) == some c
  | _, _ => false

end ConLeche.Frontend.Olean
