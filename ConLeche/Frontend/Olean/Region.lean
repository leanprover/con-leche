module

public import ConLeche.Kernel.Error
public import ConLeche.Kernel.Name

@[expose] public section

/-!
# Reading `.olean` files: the byte region

An `.olean` file is a *compacted region*: the Lean runtime's object
graph of the module's `ModuleData`, written by `CompactedRegion.save`
(`src/runtime/compact.cpp`, `src/library/module.cpp` of the toolchain)
with every pointer an absolute address in the address range the file
was laid out at.  A module of the module system has three such files —
`X.olean` (the exported level), `X.olean.server` and `X.olean.private`
— written by ONE compactor in sequence, so they form one address space:
each file starts at its header's `base_addr`, the later files at higher
addresses, and an object of a later file may point into an earlier one.

**Nothing in the files is trusted.**  The files are read into memory
(`IO.FS.readBinFile`; no mapping, no unsafe cast) and laid end to end
in one byte array, the module's *region*; an address stands for a
*location* in it (`Region.loc`), and every object the reader visits is
located, bounds-checked and read field by field from the bytes; a
cached field the runtime keeps beside the data (`Name`'s hash, `Level`'s
and `Expr`'s data words) is never read.  What comes out is the checker's
own values, then its own `Declaration` records, which the fold checks
like any other — the main theorem `ConLeche.model_exists` is stated for
every record array, so it holds whatever the files contain.

The layouts this file reads (format versions 2, 4 and 5, `olean_header`
and `saveModuleData` in `src/library/module.cpp`):

* bytes `0..5` the marker `olean`, byte `5` the format version (`2`, `4`
  or `5`), byte `6` the flags (in versions 2 and 4, bit 0: bignums in GMP
  layout, which the reader insists on; in version 5 no flag has a
  meaning), bytes `7..40` the Lean version string, `40..80` the build
  githash, `80..88` the base address — all little-endian;
* version 2: bytes `88..96` the root pointer (`object_compactor::operator()`
  reserves the root slot first), then the objects, to the end of the file;
* version 4: bytes `88..96` the data's size, then the data — the root
  pointer at `96..104`, then the objects — then the closure tables: the
  number of closure offsets (a 32-bit word), the offsets, the number of
  libraries (a 32-bit word), the libraries.  An `.olean` holds no
  closure, so both numbers are `0`: the tables are the file's last eight
  bytes, all zero (`Part.ofBytes` insists).  Its `ModuleData` has seven
  pointer fields, five in version 2 (`Region.rootFields`), and its
  `InductiveVal`s one of two layouts, which the header's Lean version
  string says (`flagsLayout`);
* version 5 (lean4 #16240): framed as version 4, its `InductiveVal`s in
  the newest layout, and a big `Nat` a byte array instead of a GMP
  number (`Region.bigAt`);
* an object is the 8-byte header `lean_object` (`m_rc : int32`,
  `m_cs_sz : uint16`, `m_other : uint8`, `m_tag : uint8`) followed by
  its payload; a constructor object (tag at most 243) has `m_other`
  pointer fields, then its scalar area.

**The compactor writes children before parents** (`insert_constructor`
computes its fields' offsets before copying the object itself, and a
max-sharing hit reuses an earlier copy), so every pointer of a
well-formed region points to an object at an *earlier location*.  The
reader insists on it for every pointer it follows (`Region.down`): it is
what makes the reading a well-founded recursion
(`ConLeche/Frontend/Olean/Spec.lean`) and lets the fast decoder build
bottom-up (`ConLeche/Frontend/Olean/Fast.lean`).

Everything here is shared by the specification and the fast decoder:
both read objects through these functions.
-/

namespace ConLeche.Frontend.Olean

/-! ## Little-endian reads

Total: past the end they read `0`.  Every caller checks the extent of
what it reads first, so the default is never observed; it keeps the
reads free of a panic path (`LEAN_ABORT_ON_PANIC` is set in every run). -/

@[inline] def rdU8 (b : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] def rdU32 (b : @& ByteArray) (i : Nat) : UInt32 :=
  (rdU8 b i).toUInt32 ||| ((rdU8 b (i + 1)).toUInt32 <<< 8) |||
  ((rdU8 b (i + 2)).toUInt32 <<< 16) ||| ((rdU8 b (i + 3)).toUInt32 <<< 24)

/-- One bounds check for the eight bytes. -/
@[inline] def rdU64 (b : @& ByteArray) (i : Nat) : UInt64 :=
  if h : i + 8 ≤ b.size then
    (b[i]'(by omega)).toUInt64 ||| ((b[i + 1]'(by omega)).toUInt64 <<< 8) |||
    ((b[i + 2]'(by omega)).toUInt64 <<< 16) ||| ((b[i + 3]'(by omega)).toUInt64 <<< 24) |||
    ((b[i + 4]'(by omega)).toUInt64 <<< 32) ||| ((b[i + 5]'(by omega)).toUInt64 <<< 40) |||
    ((b[i + 6]'(by omega)).toUInt64 <<< 48) ||| ((b[i + 7]'(by omega)).toUInt64 <<< 56)
  else 0

/-! ## The layout of `InductiveVal`

`InductiveVal`'s scalar bytes have two layouts with the same object size:
`isRec isUnsafe isReflexive`, and, since lean4 #16595, `isRec isUnsafe
isImpredicative isK hasProjections hasEta hasLargeElim`.  Nothing in the
object tells them apart, so the header decides: the format version and
the Lean version string (bytes `7..40`, NUL-padded).  Maintainer ruling
(2026-12-07, task #655): format 2 has the old layout; format 4 has the
old layout when the version string is a release or release candidate
below 4.38.0 (`4.37.0`, `4.37.0-rc1`) or a nightly dated before
2026-12-03 (`4.38.0-nightly-2026-12-02`; nightly-2026-12-03 is the first
with lean4 #16595), and the newest layout otherwise, a version string
that says nothing included. -/

/-- **The Lean version string of a header**: bytes `7..40` up to the
first NUL; the empty string where they are not UTF-8. -/
def headerVersion (b : ByteArray) : String :=
  (String.fromUTF8? ⟨((b.extract 7 40).data.toList.takeWhile (· != 0)).toArray⟩).getD ""

/-- A nonempty string of decimal digits, read. -/
def decNat? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

/-- `major.minor.patch`, each a decimal number. -/
def versionTriple? (s : String) : Option (Nat × Nat × Nat) :=
  match s.splitOn "." with
  | [a, b, c] => do pure (← decNat? a, ← decNat? b, ← decNat? c)
  | _ => none

/-- A version triple below `major.minor.0`. -/
def versionBelow (s : String) (major minor : Nat) : Bool :=
  match versionTriple? s with
  | some (a, b, _) => a < major || (a == major && b < minor)
  | none => false

/-- `YYYY-MM-DD` before the date `limit` (`YYYYMMDD`), every part a decimal number of its
width. -/
def dateBefore (y m d limit : String) : Bool :=
  y.length == 4 && m.length == 2 && d.length == 2 &&
    (decNat? y).isSome && (decNat? m).isSome && (decNat? d).isSome &&
    decide (y ++ m ++ d < limit)

/-- **A Lean version built before a change**: a release (`4.37.1`) or a release candidate
(`4.37.0-rc1`) below `major.minor.0`, or a nightly (`4.38.0-nightly-2026-12-02`) dated before
`date` (`YYYYMMDD`).  Any other string, one that says nothing included, is not: unknown means
latest. -/
def builtBefore (v : String) (major minor : Nat) (date : String) : Bool :=
  match v.splitOn "-" with
  | [x] => versionBelow x major minor
  | [x, rc] => rc.startsWith "rc" && (decNat? (rc.drop 2).toString).isSome &&
      versionBelow x major minor
  | [x, "nightly", y, m, d] => (versionTriple? x).isSome && dateBefore y m d date
  | _ => false

/-- **A format-4 header of Lean's old `InductiveVal` layout**: built before lean4 #16595
(releases and release candidates below 4.38.0, nightlies before 2026-12-03). -/
def oldIndLayoutV4 (v : String) : Bool := builtBefore v 4 38 "20261203"

/-- **The `.olean` format version a Lean version writes** (tasks #659, #665): 2 before lean4
#16214 (releases and release candidates below 4.37.0, nightlies before 2026-11-18; v4.37.0-rc1
and nightly-2026-11-18 are the first with it), 4 before lean4 #16240 (releases and release
candidates below 4.38.0, nightlies before 2026-12-09, the first with it), 5 otherwise.
`--olean-version` reads only files of this format. -/
def formatOfVersion (v : String) : UInt8 :=
  if builtBefore v 4 37 "20261118" then 2 else if builtBefore v 4 38 "20261209" then 4 else 5

/-- **A Lean version string as a header names it** (`--olean-version`'s values):
`MAJOR.MINOR.PATCH`, optionally followed by `-` and a suffix of printable
ASCII without spaces, 32 bytes at most (the header's field, its NUL
excluded). -/
def versionString? (v : String) : Bool :=
  let parts : List String := v.splitOn "-"
  decide (v.utf8ByteSize ≤ 32) && v.all (fun c => decide (32 < c.val ∧ c.val < 127)) &&
    (versionTriple? (parts.headD "")).isSome && parts.tail.all (fun p => !p.isEmpty)

/-- **Whether a file's `InductiveVal`s carry the five feature flags**,
from its format version and its header's Lean version string: always in
format 5, whose first writer (nightly-2026-12-09) postdates lean4 #16595. -/
def flagsLayout (ver : UInt8) (v : String) : Bool :=
  ver == 5 || (ver == 4 && !oldIndLayoutV4 v)

/-! ## The files of one module -/

/-- One file of a module: its bytes, the address its byte `0` stands
for (the header's `base_addr`), and whether its `InductiveVal`s carry
the feature flags (`flagsLayout`). -/
structure Part where
  base : UInt64
  bytes : ByteArray
  flags : Bool

/-- The size of the header, `olean_header`. -/
def headerSize : Nat := 88

/-- **A framed format version**: 4 and 5 frame the data (its size after
the header, the closure tables after it); 2 does not. -/
@[inline] def framed (ver : UInt8) : Bool := ver == 4 || ver == 5

/-- **The root slot** of a file: where the pointer to its `ModuleData`
is, right after the header in version 2, after the header and the
data's size in versions 4 and 5.  A function of the version byte alone, so of
every prefix of the file that holds it (the header read's,
`ConLeche/Frontend/Olean/Header.lean`). -/
def rootSlot (b : @& ByteArray) : Nat := if framed (rdU8 b 5) then headerSize + 8 else headerSize

/-- The byte offset of the first object: the root slot, then the objects. -/
def dataStart (b : @& ByteArray) : Nat := rootSlot b + 8

/-- **The end of a file's objects**: in versions 4 and 5 the data's size past
its start, in version 2 the end of the file.  Never past the bytes
given: on a prefix of a file (the header read's) the objects end with
the prefix. -/
def dataEnd (b : @& ByteArray) : Nat :=
  if framed (rdU8 b 5) then min b.size (headerSize + 8 + (rdU64 b headerSize).toNat) else b.size

/-- **The checks of a file's header**, those that hold of every prefix
of it holding the header and its first word (`Part.ofBytes`'s, but for
the extent of the data).  A truncated file, a wrong marker or a size
that is not a whole number of words is malformed input (`.internal`,
exit 3); a well-formed header of another format version or bignum
encoding is a positive decline (`.notImplemented`): the file is an
`.olean`, of a kind this reader does not read.  The toolchain the
header names (bytes `7..80`) is not looked at: the format version is
what says how a file is laid out.  **The one check of a header against
`--olean-version`** (`ov`, tasks #659, #660): every read of an `.olean`
file, whole (`Part.ofBytes`) or its start (the header read), checks that
the version given writes the file's format version (`formatOfVersion`);
otherwise an error (exit 3) naming both. -/
def headerOk (ov : Option String) (path : String) (b : ByteArray) : Except CheckError Unit := do
  unless b.size ≥ headerSize + 8 do
    throw (.internal s!"{path}: truncated: {b.size} bytes, an .olean header and its first word \
      are {headerSize + 8}")
  unless b.extract 0 5 == "olean".toUTF8 do
    throw (.internal s!"{path}: not an .olean file: the first bytes are \
      {Display.str (String.fromUTF8? (b.extract 0 5) |>.getD "?")}, expected `olean`")
  let ver := rdU8 b 5
  unless ver == 2 || framed ver do
    throw (.notImplemented s!"{path}: .olean format version {ver} (this reader reads versions \
      2, 4 and 5)")
  unless ov.all (fun v => ver == formatOfVersion v) do
    throw (.internal s!"{path}: .olean format version {ver}, but --olean-version={ov.getD ""} \
      writes format version {formatOfVersion (ov.getD "")}")
  unless ver == 5 || rdU8 b 6 &&& 1 == 1 do
    throw (.notImplemented s!"{path}: .olean with non-GMP bignums")
  unless b.size % 8 == 0 do
    throw (.internal s!"{path}: not a whole number of words")
  let base := rdU64 b 80
  unless base % 8 == 0 && base.toNat + b.size < 2 ^ 64 do
    throw (.internal s!"{path}: bad base address")

/-- **A whole file, validated**, its `InductiveVal` layout decided by
`flagsLayout` from the format version and the header's Lean version
string, or `ov` in its place where given (`--olean-version`): its
header (`headerOk`, which checks it against `ov`), and in versions
4 and 5 the extent of its data: the data's size must leave exactly the eight
zero bytes of empty closure tables at the end of the file.  Anything
else there (a size that does not fit, closure offsets, libraries) is
malformed input: an `.olean` holds no closure. -/
def Part.ofBytes (ov : Option String) (path : String) (b : ByteArray) : Except CheckError Part := do
  headerOk ov path b
  if framed (rdU8 b 5) then
    unless dataEnd b + 8 == b.size do
      throw (.internal s!"{path}: the data's size {rdU64 b headerSize} does not match the \
        file's {b.size} bytes")
    unless rdU64 b (b.size - 8) == 0 do
      throw (.internal s!"{path}: closure tables after the data (an .olean holds no closure)")
  pure ⟨rdU64 b 80, b, flagsLayout (rdU8 b 5) (ov.getD (headerVersion b))⟩

/-- The address of a file's `ModuleData` (the root slot's). -/
def Part.moduleDataAddr (p : @& Part) : UInt64 := rdU64 p.bytes (rootSlot p.bytes)

/-! ## The region -/

/-- One file inside the region: the address its byte `0` stands for,
the location of its byte `0` in the region, the offsets of its first
object and of the end of its objects (`dataStart`, `dataEnd`), its
format version, and whether its `InductiveVal`s carry the feature flags
(`Part.flags`). -/
structure Seg where
  base : UInt64
  off : Nat
  lo : Nat
  size : Nat
  ver : UInt8
  flags : Bool

/-- **The address space of one module**: its files laid end to end in
`bytes`, in the order they were written, and where each one is.  `lossyStrings` is off in
every read; a failed read is read once more with it on (`Region.lossy`), to say whether a
string that is not UTF-8 is what failed it (`undecodableAs`). -/
structure Region where
  bytes : ByteArray
  segs : Array Seg
  lossyStrings : Bool

/-- A file inside the region, at location `off`. -/
def Part.seg (p : Part) (off : Nat) : Seg :=
  ⟨p.base, off, dataStart p.bytes, dataEnd p.bytes, rdU8 p.bytes 5, p.flags⟩

/-- The region of one file. -/
def Region.single (p : Part) : Region := ⟨p.bytes, #[p.seg 0], false⟩

/-- The same region, a string object whose bytes are not UTF-8 read as a placeholder string
(`Region.strAt`): the diagnosis of a failed read, never a read whose result is used. -/
def Region.lossy (r : Region) : Region := { r with lossyStrings := true }

/-- The files do not overlap, in increasing address order. -/
def partsOrdered : List Part → Bool
  | a :: b :: t => decide (a.base.toNat + a.bytes.size ≤ b.base.toNat) && partsOrdered (b :: t)
  | _ => true

/-- The region of a module's files.  The files must not overlap and
must come in increasing address order, as one compactor writes them. -/
def Region.ofParts (ps : Array Part) : Except CheckError Region := do
  unless partsOrdered ps.toList do
    throw (.internal "the .olean files of a module overlap")
  if h : ps.size = 1 then return Region.single ps[0]
  let total := ps.foldl (fun n p => n + p.bytes.size) 0
  let (bytes, segs) := ps.foldl (fun (b, ss) p =>
    (b ++ p.bytes, ss.push (p.seg b.size)))
    (ByteArray.emptyWithCapacity total, #[])
  pure ⟨bytes, segs, false⟩

/-- **The scalar test**: a Lean value that is not a pointer (a small
`Nat`, a nullary constructor) is stored as `(n <<< 1) ||| 1`. -/
@[inline] def isScalar (v : UInt64) : Bool := v &&& 1 == 1

/-- The value of a boxed scalar. -/
@[inline] def unbox (v : UInt64) : Nat := (v >>> 1).toNat

/-- `Region.loc`'s search, from the last file (most objects of a
module-system module are in its private part, the last one); `0` when
no file holds an object at the address. -/
def Region.locGo (r : @& Region) (a : UInt64) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if h : i < r.segs.size then
      let s := r.segs[i]
      if s.base ≤ a && (a - s.base).toNat < s.size then
        let o := (a - s.base).toNat
        if (s.off + o) % 8 == 0 && s.lo ≤ o && o + 8 ≤ s.size then s.off + o
        else 0
      else r.locGo a i
    else 0

/-- **The location of the object at an address**: the address must fall
among the objects of one of the module's files, past its root slot,
with room for the object header before the end of its objects, at a location that is a multiple of 8 (every file's base address
and size are, `Part.ofBytes`, so this is the address's alignment).  A scalar is
no address.  Locations are never `0` (the header comes first). -/
@[inline] def Region.loc (r : @& Region) (a : UInt64) : Option Nat :=
  if isScalar a then none else
  let g := r.locGo a r.segs.size
  if g == 0 then none else some g

/-- `Region.fileEnd`'s search. -/
def Region.endGo (r : @& Region) (g : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if h : i < r.segs.size then
      let s := r.segs[i]
      if s.off ≤ g && g < s.off + s.size then s.off + s.size else r.endGo g i
    else 0

/-- **The end of the objects of the file a location is in**: an object's
bytes must lie inside its file's objects. -/
@[inline] def Region.fileEnd (r : @& Region) (g : Nat) : Nat := r.endGo g r.segs.size

/-- `Region.segAt`'s search. -/
def Region.segGo (r : @& Region) (g : Nat) : Nat → Option Seg
  | 0 => none
  | i + 1 =>
    if h : i < r.segs.size then
      let s := r.segs[i]
      if s.off ≤ g && g < s.off + s.size then some s else r.segGo g i
    else none

/-- **The file whose objects hold a location.** -/
@[inline] def Region.segAt (r : @& Region) (g : Nat) : Option Seg := r.segGo g r.segs.size

/-- **Whether the `InductiveVal` at a location carries the feature flags**:
its file's layout (`Part.flags`). -/
@[inline] def Region.flagsAt (r : @& Region) (g : Nat) : Bool :=
  match r.segAt g with
  | some s => s.flags
  | none => false

/-- **The pointer fields of a `ModuleData` at a location**: five in format 2
(`imports constNames constants extraConstNames entries`), seven in formats 4 and 5,
whose `ModuleData` adds the prefix trees over the constant names
(`constTrie?`, `extraConstTrie?`, lean4 #14362, which precedes format 4).
The reader takes a module's constants from `constants` and does not read
the trees, which Lean's import looks constants up in (maintainer ruling,
2026-12-07, task #655). -/
@[inline] def Region.rootFields (r : @& Region) (g : Nat) : Nat :=
  match r.segAt g with
  | some s => if framed s.ver then 7 else 5
  | none => 5

/-- **A pointer the object at `g` holds**, followed: the location of the
object it points to, which must lie below `g`. -/
@[inline] def Region.down (r : @& Region) (g : Nat) (v : UInt64) : Option Nat :=
  match r.loc v with
  | some c => if c < g then some c else none
  | none => none

theorem Region.down_lt {r : Region} {g c : Nat} {v : UInt64} (h : r.down g v = some c) :
    c < g := by
  unfold Region.down at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- A pointer field the reader does not follow yet: a scalar, or a
pointer to an object below `g`. -/
@[inline] def Region.okPtr (r : @& Region) (g : Nat) (v : UInt64) : Bool :=
  isScalar v || (r.down g v).isSome

/-! ## Objects -/

/-- The header's tag byte. -/
@[inline] def Region.tag (r : @& Region) (g : Nat) : Nat := (rdU8 r.bytes (g + 7)).toNat

/-- The header's `m_other` byte: a constructor object's pointer-field count. -/
@[inline] def Region.nobjs (r : @& Region) (g : Nat) : Nat := (rdU8 r.bytes (g + 6)).toNat

/-- A constructor object's pointer fields lie inside its file. -/
@[inline] def Region.fits (r : @& Region) (g : Nat) : Bool :=
  g + 8 + 8 * r.nobjs g ≤ r.fileEnd g

/-- **A constructor's pointer field** `i`. -/
@[inline] def Region.fld (r : @& Region) (g i : Nat) : UInt64 := rdU64 r.bytes (g + 8 + 8 * i)

/-- A pointer field, checked (`okPtr`) and returned as it is. -/
@[inline] def Region.ptrFld (r : @& Region) (g i : Nat) : Option UInt64 :=
  let v := r.fld g i
  if r.okPtr g v then some v else none

/-- A one-byte scalar field of a constructor: byte `k` of the scalar
area after the pointer fields (word-size scalars first, then the
narrower ones in declaration order — the compiler's layout). -/
@[inline] def Region.u8 (r : @& Region) (g k : Nat) : Option UInt8 :=
  let i := g + 8 + 8 * r.nobjs g + k
  if i < r.fileEnd g then some (rdU8 r.bytes i) else none

/-- A four-byte scalar field at byte `k` of the scalar area. -/
@[inline] def Region.u32 (r : @& Region) (g k : Nat) : Option UInt32 :=
  let i := g + 8 + 8 * r.nobjs g + k
  if i + 4 ≤ r.fileEnd g then some (rdU32 r.bytes i) else none

/-- A one-byte `Bool` scalar. -/
@[inline] def Region.bool (r : @& Region) (g k : Nat) : Option Bool :=
  match r.u8 g k with
  | some 0 => some false
  | some 1 => some true
  | _ => none

/-- A constructor of tag `t` with `n` pointer fields, inside its file. -/
@[inline] def Region.isCtor (r : @& Region) (g t n : Nat) : Bool :=
  r.tag g == t && r.nobjs g == n && r.fits g

/-! ## The runtime's own object kinds -/

def tagArray : Nat := 246
def tagScalarArray : Nat := 248
def tagString : Nat := 249
def tagMPZ : Nat := 250

/-- A few limbs of a bignum, most significant first into the
accumulator: `limbsFold b lo i acc` is `acc * 2 ^ (64 * i)` plus the
value of the `i` limbs at `lo`. -/
def limbsFold (b : @& ByteArray) (lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => limbsFold b lo i (acc * 2 ^ 64 + (rdU64 b (lo + 8 * i)).toNat)

/-- **The value of the `n` limbs at `lo`** (least significant first), by
halves (task #395): the low half plus the high half shifted past it.
The fold alone (`limbsFold`) multiplies a growing accumulator once per
limb — quadratic in the literal's length, minutes for the
million-limb literals of certificate modules — while each level of the
halving is a shift and an addition, linear in the length, so the whole
is `O(n log n)`. -/
def limbs (b : @& ByteArray) (lo n : Nat) : Nat :=
  if n ≤ 16 then limbsFold b lo n 0
  else
    let k := n / 2
    limbs b lo k + (limbs b (lo + 8 * k) (n - k) <<< (64 * k))
termination_by n
decreasing_by all_goals omega

/-- **A bignum object** at location `c`, the address `v` pointing at it
(`mpz_object`: the header, `int _mp_alloc`, `int _mp_size`, the limb
pointer — which the compactor points at the limbs right after the
object — then the 64-bit limbs, least significant first). -/
def Region.mpzAt (r : @& Region) (c : Nat) (v : UInt64) : Option Nat :=
  if r.tag c == tagMPZ then
    let size := rdU32 r.bytes (c + 12)
    let n := size.toNat
    if size < 2 ^ 31 && rdU64 r.bytes (c + 16) == v + 24 && c + 24 + 8 * n ≤ r.fileEnd c then
      some (limbs r.bytes (c + 24) n)
    else none
  else none

/-- **A big `Nat` of format 5** at location `c` (lean4 #16240 and #17053:
the bytes of the number's `BigNat`, `Init.Data.Nat.Big`): a scalar array
of one-byte elements (`Region.bytesAt`'s object) whose size is a positive
multiple of 8, the number's 64-bit digits, least significant first, in
normal form: the last digit not zero, and the number at least `2 ^ 63`,
the least that is not a scalar (`LEAN_MAX_SMALL_NAT` is `2 ^ 63 - 1`).
Lean's runtime computes with big numbers in that form only (a scalar is
never equal to a big number, `lean_nat_big_eq`), so an object in another
form would mean another number to Lean: it is not read.  (The nightlies
between lean4 #16240 and #17053, 2026-12-09 and 2026-12-10, wrote 32-bit
digits; a number of an odd count of them is not read, one of an even
count has the bytes of its 64-bit form.) -/
def Region.bigAt (r : @& Region) (c : Nat) : Option Nat :=
  if r.tag c == tagScalarArray && r.nobjs c == 1 then
    let sz := (rdU64 r.bytes (c + 8)).toNat
    if 8 ≤ sz && sz % 8 == 0 && c + 24 + sz ≤ r.fileEnd c &&
        rdU64 r.bytes (c + 16 + sz) != 0 then
      let n := limbs r.bytes (c + 24) (sz / 8)
      if 2 ^ 63 ≤ n then some n else none
    else none
  else none

/-- **A `Nat` the object at `g` holds**: a boxed scalar, or a bignum
object below `g`, in its file's format: a byte array in format 5
(`Region.bigAt`), a GMP number before (`Region.mpzAt`). -/
@[inline] def Region.natP (r : @& Region) (g : Nat) (v : UInt64) : Option Nat :=
  if isScalar v then some (unbox v)
  else match r.down g v with
    | some c =>
      match r.segAt c with
      | some s => if s.ver == 5 then r.bigAt c else r.mpzAt c v
      | none => none
    | none => none

/-- **A string object** at location `c` (`lean_string_object`: the
header, `m_size` — the byte length with the terminating NUL —
`m_capacity`, `m_length`, the bytes), which must be valid UTF-8 (`String.fromUTF8?`: no
overlong form, no surrogate, nothing above U+10FFFF, no truncated sequence).  In a lossy
region (`Region.lossy`, the diagnosis of a failed read) bytes that are not UTF-8 read as a
placeholder naming the object. -/
def Region.strAt (r : @& Region) (c : Nat) : Option String :=
  if r.tag c == tagString then
    let sz := (rdU64 r.bytes (c + 8)).toNat
    if 1 ≤ sz && c + 32 + sz ≤ r.fileEnd c && rdU8 r.bytes (c + 32 + sz - 1) == 0 then
      match String.fromUTF8? (r.bytes.extract (c + 32) (c + 32 + sz - 1)) with
      | some s => some s
      | none => if r.lossyStrings then some s!"<not UTF-8: object {c}>" else none
    else none
  else none

/-- **A byte array object** at location `c` (`lean_sarray_object` of one-byte elements: the
header, whose `m_other` byte is the element size 1, `m_size`, `m_capacity`, the bytes). -/
def Region.bytesAt (r : @& Region) (c : Nat) : Option ByteArray :=
  if r.tag c == tagScalarArray && r.nobjs c == 1 then
    let sz := (rdU64 r.bytes (c + 8)).toNat
    if c + 24 + sz ≤ r.fileEnd c then some (r.bytes.extract (c + 24) (c + 24 + sz))
    else none
  else none

/-- **A `ByteArray` the object at `g` holds.** -/
@[inline] def Region.bytesP (r : @& Region) (g : Nat) (v : UInt64) : Option ByteArray :=
  match r.down g v with
  | some c => r.bytesAt c
  | none => none

/-- **A `String` the object at `g` holds.** -/
@[inline] def Region.strP (r : @& Region) (g : Nat) (v : UInt64) : Option String :=
  match r.down g v with
  | some c => r.strAt c
  | none => none

/-- `Region.objArray`'s loop over the elements. -/
def Region.objArrayGo (r : @& Region) (c lo n : Nat) (i : Nat) (acc : Array Nat) :
    Option (Array Nat) :=
  if i < n then
    match r.down c (rdU64 r.bytes (lo + 8 * i)) with
    | some e => r.objArrayGo c lo n (i + 1) (acc.push e)
    | none => none
  else some acc
termination_by n - i

/-- **An `Array` of objects the object at `g` holds**
(`lean_array_object`: the header, `m_size`, `m_capacity`, the element
pointers): the elements' locations, each below the array. -/
def Region.objArray (r : @& Region) (g : Nat) (v : UInt64) : Option (Array Nat) :=
  match r.down g v with
  | some c =>
    if r.tag c == tagArray then
      let n := (rdU64 r.bytes (c + 8)).toNat
      if c + 24 + 8 * n ≤ r.fileEnd c then r.objArrayGo c (c + 24) n 0 (Array.mkEmpty n)
      else none
    else none
  | none => none

/-- `Region.list`'s walk over the cells: `[]` is the scalar `0`,
`a :: as` the constructor `1` with two fields. -/
def Region.listGo (r : @& Region) (c : Nat) (acc : Array UInt64) : Option (Array UInt64) :=
  if r.isCtor c 1 2 then
    match r.ptrFld c 0 with
    | some hd =>
      let tl := r.fld c 1
      if tl == 1 then some (acc.push hd)
      else match _h : r.down c tl with
        | some c' => r.listGo c' (acc.push hd)
        | none => none
    | none => none
  else none
termination_by c
decreasing_by exact Region.down_lt _h

/-- **A `List` the object at `g` holds**: its elements, each a scalar
or a pointer below its cell (`okPtr`). -/
def Region.list (r : @& Region) (g : Nat) (v : UInt64) : Option (Array UInt64) :=
  if v == 1 then some #[]
  else match r.down g v with
    | some c => r.listGo c #[]
    | none => none

end ConLeche.Frontend.Olean
