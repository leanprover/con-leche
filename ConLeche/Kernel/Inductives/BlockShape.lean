module

public import ConLeche.Kernel.Inductives.Positivity

@[expose] public section

/-!
# The k-ary block: the record and the recogniser
(read by the inductive installer)

`BlockShape` is the shape the inductive installer reads a block into,
at ANY number `k` of mutually recursive members: the members with
their own index counts, constructors and recursors, the shared
parameter count, the shared elimination level and result sort.

**The route takes every block `readBlock` reads**, at any number
of members, nested blocks included; a block it cannot read is an invalid
input, rejected with the reason `readBlock` gives.

The three pieces:

* **the record** (`MemberShape`/`BlockShape`/`BlockShape`) with the
  `complete`/`withSort` projections the proofs' `generalize` dance
  needs;
* **the reader** (`blockSplit`, `blockCounts`, `readBlock`) — official's `add_inductive` reads the type formers,
  the constructors and the parameter count and GENERATES the recursors,
  so nothing the recursor records claim is a condition of recognition:
  the recursor stage pins them (`targetRecPins`) and stores the
  generated recursors (`genRecCheck`), the records' types compared,
  their rules never read;
* **positivity** lives in its own module
  (`ConLeche/Kernel/Inductives/Positivity.lean`) and runs at
  install (`checkBlockPositivity`); the record carries no field kinds.

The constructors are assigned to members by their result head
(`ctorMember?`), official's own reading: a constructor belongs to the
type its result names.  A head that is no member of the block leaves
the constructor in member 0's group, where the install rejects it with
official's message ("invalid return type", `structCtorResidOk`); a
grouping that is not monotone in block order contradicts the generated
recursors' minor order and is rejected by the recursor check's pin
(`targetRecPins`, "constructor grouping").
-/

-- the `simp only` sets below are written for robustness against the
-- normal forms of the two sides, and several entries fire on one side only
set_option linter.unusedSimpArgs false

namespace ConLeche

/-! ## The record -/

/-- One member of a block: its type former, its own index count and
its constructors (member-local, in block order).

**The member carries no recursor**: recursor NAMES are the stream's
business, a member may carry any
number of them (zero included), and a recursor is assigned to its
member by its MAJOR premise, not by its name — so the recursors are a
list of their own (`RecShape`, `BlockShape.recs`). -/
structure MemberShape where
  /-- the member's type former at its telescope, what the block's check reads (`reduceMember`) -/
  cvT : ConstantVal
  /-- the member's type former as the stream declares it, what is installed -/
  declared : ConstantVal
  /-- the member's index count -/
  nIdx : Nat
  /-- the member's constructors in block order, each with its field count -/
  ctors : List (ConstantVal × Nat)
  deriving Repr, Inhabited

/-- **One recursor of a block, as the stream carries it**.  Its NAME is the
stream's business — nothing here is
compared with `T.rec` — and what makes it a recursor of member `tgt`
is its MAJOR premise, read off its type at the record's own `mI`. -/
structure RecShape where
  /-- the recursor's constant (name, level parameters, type) -/
  cvR : ConstantVal
  /-- **the recursor record's own rule prefix** (`recInfo`'s `rP`): the
  number of binders the recursor's type has before its INDEX binders —
  the parameters, then the stretch official fills with the motives and
  the minor premises, which the installer never looks inside.  Read
  off the record: a motive is a parameter like any other.  A rule's λ-prefix
  is `rP + nF`. -/
  rP : Nat
  /-- **the recursor record's own major-premise index** (`recInfo`'s
  `mI`): the binder its MAJOR sits at, read off the record too. -/
  mI : Nat
  /-- **the member its MAJOR names** (`recTargetOf`, read syntactically
  by the recogniser).  `k` — no member at all — is the nested block's
  auxiliary recursor, whose major is a CONTAINER: the recursor stage
  resolves it as an outside major (`targetMajorOf`). -/
  tgt : Nat
  /-- the recursor's rules as exported (constructor, field count,
  right-hand side; the install-computed fields at their parse
  placeholders), in the record's order: what the install stores, the checks having compared them
  with the generated ones (`streamRecsCheck`) -/
  rules : List RecRule
  /-- the recursor record's K flag (official's `is_k`): what is installed;
  the job checks it (`streamRecCheck`) -/
  isK : Bool := false
  deriving Repr, Inhabited

/-- A structure-like member's constructor: its only one, at no index. -/
def MemberShape.structCtor? (ms : MemberShape) : Option (ConstantVal × Nat) :=
  match ms.ctors with
  | [c] => if ms.nIdx == 0 then some c else none
  | _ => none

/-- The pieces of a recognised block at any number of members: the
members, the recursors, the SHARED parameter count, elimination level
parameter and result sort (official requires the parameters to agree
definitionally and the result sorts to be equivalent —
`check_inductive_types`, and one elimination level for all the
recursors, which is D-d). -/
structure BlockShape where
  /-- the members in block order -/
  members : List MemberShape
  /-- the block's recursors, in the order the stream exports them (any
  number, assigned to their members by their majors) -/
  recs : List RecShape
  /-- the shared parameter count -/
  nP : Nat
  /-- the recursors' fresh elimination level parameter (`large` only;
  `.anonymous` for a small eliminator) -/
  elim : Name
  /-- the result sort (member 0's; the others are `Level.isEquiv` to it) -/
  resSort : Level
  /-- large eliminator (a fresh elimination level parameter in front) -/
  large : Bool
  /-- the result sort is provably `Prop` -/
  isProp : Bool
  /-- **the feature flags the members' records declare** (lean4export 3.2.0), in member
  order: `none` when no record carries them, the block then checked at the derived ones
  (`BlockShape.flagsAt`) -/
  flags : Option (List IndFlags) := none
  deriving Repr, Inhabited

/-! ## The feature flags

Every block is checked at its members' feature flags (lean4 PR #16595): the ones its records
declare, validated (`blockFlagsCheck`, `ConLeche/Kernel/Inductives/StreamRecs.lean`), or, at a
block whose records carry none, the ones the official kernel computed from the declaration
before the flags were inputs (`derivedFlags`).  A flag that is off withdraws its feature:
structure η and unit-likeness (`hasEta`), the projection table (`hasProjections`), the K-like
reduction (`isK`), the recursors' rules (`hasLargeElim`); `isImpredicative` is what exempts a
field's sort from the bound by the block's sort.  Everything here is read off the records and
the block's sort, which is final after the formers' stage (`withSort`); nothing is inferred or
compared for it. -/

/-- **The flags of a block without declared ones**, member `i`'s: what the official kernel
computed from the declaration before the flags were inputs.  `hasEta` is the structure-like
shape; the capability takes official's `is_rec` beside it (`blockCapsAt`), as the validation of
a declared `hasEta` does. -/
def BlockShape.derivedFlags (p : BlockShape) (i : Nat) : IndFlags :=
  let ms := p.members.getD i default
  let structLike := ms.ctors.length == 1 && ms.nIdx == 0
  { isImpredicative := p.isProp
    isK := p.members.length == 1 && p.isProp && (match ms.ctors with | [c] => c.2 == 0 | _ => false)
    hasProjections := structLike
    hasEta := structLike
    hasLargeElim := p.large }

/-- **Member `i`'s feature flags**: its declared ones, or the derived ones at a block without. -/
def BlockShape.flagsAt (p : BlockShape) (i : Nat) : IndFlags :=
  match p.flags with
  | some fl => fl.getD i default
  | none => p.derivedFlags i

/-- **The block's recursors carry no rules**: a block with declared flags and without a large
eliminator, whose recursors eliminate into `Prop` only (its records must carry none,
`streamKCheck`).  Read off the records' eliminator (`large`), which a declared `hasLargeElim`
must equal (`blockFlagsCheck`).  A block without declared flags keeps its small eliminator's
rules, checked against the generated ones, as before the flags. -/
def BlockShape.noRules (p : BlockShape) : Bool :=
  p.flags.isSome && !p.large

/-- **A proposition whose fields take the ordinary universe bound**: a `Prop` block that is not
`isImpredicative` and has no large eliminator.  Official bounds a field's sort by the result
sort unless the block is impredicative, so its fields must be propositions; the constructors'
stage, which exempts every proposition, is run again at the bound (`checkBlockTail`).  With a
large eliminator the stage's per-field criterion is that bound already: `hasLargeElim` at a
possible `Prop` needs `hasEta` (no index, so no index escape) or `isK` (no field).  A block
without declared flags is impredicative exactly when it is a proposition. -/
def BlockShape.boundedProp (p : BlockShape) : Bool :=
  p.isProp && !p.large && !(p.flagsAt 0).isImpredicative

/-- **May member `i` have projections?** Its `hasProjections`. -/
def BlockShape.projAllowed (p : BlockShape) (i : Nat) : Bool :=
  (p.flagsAt i).hasProjections

/-- The members from position `i` on that may have projections (`projAllowed`). -/
def projMembersFrom (p : BlockShape) : Nat → List MemberShape → List MemberShape
  | _, [] => []
  | i, ms :: rest =>
    if p.projAllowed i then ms :: projMembersFrom p (i + 1) rest else projMembersFrom p (i + 1) rest

/-- **The members that may have projections**: the `hasProjections` ones.  The projection
tables are read off these. -/
def BlockShape.projMembers (p : BlockShape) : List MemberShape :=
  projMembersFrom p 0 p.members

/-- The members' formers, at the telescopes the check reads, in block order. -/
def BlockShape.formers (p : BlockShape) : List ConstantVal := p.members.map (·.cvT)

/-- The members' constructors, per member, as declared. -/
def BlockShape.memberCtors (p : BlockShape) : List (List (ConstantVal × Nat)) :=
  p.members.map (·.ctors)

/-- The constructors grouped by member, each group under its member's name: what the install
conses (`consBlockCtors`), the name becoming each constructor's `induct`. -/
def BlockShape.ctorGroups (p : BlockShape) : List (Name × List (ConstantVal × Nat)) :=
  p.members.map fun ms => (ms.cvT.name, ms.ctors)

/-- The constructors of a list of members, counted (a recursion, not a
`foldl`, so that ONE member's count is `n + 0` and reduces). -/
def numCtorsOf : List MemberShape → Nat
  | [] => 0
  | ms :: rest => ms.ctors.length + numCtorsOf rest

namespace BlockShape

/-- The number of members. -/
def k (p : BlockShape) : Nat := p.members.length
/-- The number of constructors of the whole block. -/
def numCtors (p : BlockShape) : Nat := numCtorsOf p.members
/-- The members' names, in block order (the positivity walk's `names`). -/
def memberNames (p : BlockShape) : List Name := p.members.map (·.cvT.name)
/-- The members' index counts, in block order. -/
def nIdxs (p : BlockShape) : List Nat := p.members.map (·.nIdx)
/-- The block's level parameters (member 0's; every member carries
them — the recogniser checks it). -/
def lps (p : BlockShape) : List Name :=
  (p.members.head?.map (·.cvT.levelParams)).getD []
/-- The constructors of the whole block, in block order. -/
def allCtors (p : BlockShape) : List (ConstantVal × Nat) :=
  (p.members.map (·.ctors)).flatten
/-- **The member recursor `r` belongs to, as the INSTALL uses it.**

It is the target the recogniser read off the MAJOR (`RecShape.tgt`). -/
def recTgtAt (p : BlockShape) (r : Nat) : Nat :=
  (p.recs.getD r default).tgt

/-- **Recursor `r`'s rule prefix, as the INSTALL uses it.**

It is the RECORD's (`RecShape.rP`): the motive-free check never
derives the sum, it reads it and requires only `nP ≤ rP` (no
motive-count floor). -/
def rulePrefixAt (p : BlockShape) (r : Nat) : Nat :=
  (p.recs.getD r default).rP

/-- Recursor `r`'s major-premise index, at the same reading — the
RECORD's (`RecShape.mI`). -/
def majorIdxAt (p : BlockShape) (r : Nat) : Nat :=
  (p.recs.getD r default).mI

/-- The record completed with the former stage's result sort (task
#195 at k members: the sort is read off member 0's checked telescope,
the other members' being `Level.isEquiv` to it). -/
def withSort (p : BlockShape) (s : Level) : BlockShape :=
  { p with resSort := s, isProp := Level.isEquiv s .zero == some true }

@[simp] theorem withSort_members (p : BlockShape) (s : Level) :
    (p.withSort s).members = p.members := rfl
@[simp] theorem withSort_recs (p : BlockShape) (s : Level) :
    (p.withSort s).recs = p.recs := rfl
@[simp] theorem withSort_nP (p : BlockShape) (s : Level) : (p.withSort s).nP = p.nP := rfl
@[simp] theorem withSort_elim (p : BlockShape) (s : Level) : (p.withSort s).elim = p.elim := rfl
@[simp] theorem withSort_resSort (p : BlockShape) (s : Level) :
    (p.withSort s).resSort = s := rfl
@[simp] theorem withSort_large (p : BlockShape) (s : Level) :
    (p.withSort s).large = p.large := rfl
@[simp] theorem withSort_isProp (p : BlockShape) (s : Level) :
    (p.withSort s).isProp = (Level.isEquiv s .zero == some true) := rfl
@[simp] theorem withSort_k (p : BlockShape) (s : Level) : (p.withSort s).k = p.k := rfl
@[simp] theorem withSort_numCtors (p : BlockShape) (s : Level) :
    (p.withSort s).numCtors = p.numCtors := rfl
@[simp] theorem withSort_memberNames (p : BlockShape) (s : Level) :
    (p.withSort s).memberNames = p.memberNames := rfl
@[simp] theorem withSort_nIdxs (p : BlockShape) (s : Level) :
    (p.withSort s).nIdxs = p.nIdxs := rfl
@[simp] theorem withSort_lps (p : BlockShape) (s : Level) : (p.withSort s).lps = p.lps := rfl
@[simp] theorem withSort_allCtors (p : BlockShape) (s : Level) :
    (p.withSort s).allCtors = p.allCtors := rfl

end BlockShape

/-! ## Recognition

The block's members after the type formers: the constructors, then the
closing recursors.  Nothing is refused by COUNT here: a
block with any number of formers splits. -/

/-- The closing recursors. -/
def blockSplitRecs : List ConstantInfo →
    Option (List (ConstantVal × Nat × Nat × Bool × List RecRule))
  | [] => some []
  | .recInfo cvR mI rP isK rules :: rest =>
    (blockSplitRecs rest).map fun rs => (cvR, mI, rP, isK, rules) :: rs
  | _ => none

/-- The constructors, then the recursors. -/
def blockSplitCtors : List ConstantInfo →
    Option (List (ConstantVal × Nat × Nat) × List (ConstantVal × Nat × Nat × Bool × List RecRule))
  | .ctorInfo cvC nP nF _ :: rest =>
    (blockSplitCtors rest).map fun q => ((cvC, nP, nF) :: q.1, q.2)
  | rest => (blockSplitRecs rest).map fun rs => ([], rs)

/-- The type formers, the constructors and the recursors. -/
def blockSplit : List ConstantInfo →
    Option (List ConstantVal × List (ConstantVal × Nat × Nat) ×
      List (ConstantVal × Nat × Nat × Bool × List RecRule))
  | .indInfo cvT _ :: rest =>
    (blockSplit rest).map fun q => (cvT :: q.1, q.2)
  | rest => (blockSplitCtors rest).map fun q => ([], q.1, q.2)

/-- **The member a recursor's MAJOR names** (recursor NAMES are the
stream's business, and what makes a recursor this member's is its major
premise).

Strip the `mI` binders the record claims off the stored type; the next
binder is the MAJOR, and its domain's head constant is read against
the block's member names.  `names.length` — no member — when the type
does not have those binders, when the major's domain heads something
else, or when it heads a constant outside the block: a NESTED block's
auxiliary recursors are exactly that (their majors are the containers
official's auxiliary block carries, not the block's own members). -/
def recTargetOf (names : List Name) (mI : Nat) (ty : Expr) : Nat :=
  match ty.stripPis mI with
  | some (_, .forallE dom _) =>
    (match dom.getAppFn with
     | .const n _ => names.findIdx? (· == n)
     | _ => none).getD names.length
  | _ => names.length

/-- **One member's parameter and index counts**, read as official
reads them: `nP` is the count the
DECLARATION carries and `nIdx` is what is left of the member's
Π-telescope once those binders are peeled.  At a former declared AT A
DEFINITION (task #195) the syntactic telescope is not the one official
walks and a recursor record's argument sums are the only reading
available — with `nP + k + N` the rule prefix at k members; `r` is
then the sums of a recursor whose MAJOR names this member, and `none`
when there is none.  `nR` is the block's recursor count: at a NESTED
block (`nR > k`, official's auxiliary recursors ride along) the prefix
also carries one motive per auxiliary recursor and the auxiliary
constructors' minors, whose number the block does not record — there
the prefix is only bounded below (the former's own
telescope is checked by the check's whnf loop at the count read
here, so a wrong claim is rejected there).  `r` carries the recursor's
name for the error. -/
def blockCounts (nPd k nC nR : Nat) (cvT : ConstantVal) (r : Option (Name × Nat × Nat)) :
    Except CheckError (Nat × Nat) :=
  match cvT.type.piBinders with
  | (bs, .sort _) =>
    if nPd ≤ bs.length then .ok (nPd, bs.length - nPd)
    else .error (.invalid s!"inductive type {cvT.name} declares {nPd} parameters, \
      but its type has {bs.length} binders")
  | _ =>
    match r with
    | none => .error (.invalid s!"no recursor of the block eliminates {cvT.name}")
    | some (rn, mI, rP) =>
      if rP < nC + k || mI < rP then .error (recCountsError rn cvT.name k nC nPd)
      else if rP - (nC + k) == nPd then .ok (nPd, mI - rP)
      else if k < nR && nPd + nR + nC ≤ rP then .ok (nPd, mI - rP)
      else .error (recCountsError rn cvT.name k nC nPd)
where
  /-- A recursor whose argument counts do not fit the block. -/
  recCountsError (rn T : Name) (k nC nPd : Nat) : CheckError :=
    .invalid s!"the argument counts of recursor {rn} do not fit the block of {T} \
      ({k} inductive types, {nC} constructors, {nPd} parameters)"

/-- The member a constructor belongs to: the one its RESULT names
(official's own reading — `check_constructors` checks each constructor
against the type its result heads). -/
def ctorMember? (names : List Name) (lps : List Name) (nP : Nat)
    (c : ConstantVal × Nat) : Option Nat :=
  match c.1.type.stripPis (nP + c.2) with
  | some (_, cbody) => memberIdxAt? names (lps.map .param) cbody.getAppFn
  | none => none

/-- **The constructors grouped by member**, in block order.

At ONE member the assignment is forced and nothing is read: the
constructor's result head is official's "invalid return type" check,
thrown by the constructor stage (`structCtorResidOk`,
`ConLeche/Kernel/Inductives/SumInstall.lean`).  At two or more members the
group is read off the result head; a
constructor whose head is no member of the block stays in NO group and
is caught by the recursor check's pin (`targetRecPins`, "constructor
grouping") — a `.invalid`, as official's is. -/
def blockGroups (names : List Name) (lps : List Name) (nP k : Nat)
    (cs : List (ConstantVal × Nat)) : List (List (ConstantVal × Nat)) :=
  if k == 1 then [cs]
  else (List.range k).map fun m => cs.filter fun c => ctorMember? names lps nP c == some m

/-- **The recursor records' level-parameter pin** (task #220 at k
members, per RECURSOR): official
generates ONE elimination level parameter for the whole block, so
every recursor carries the block's own level parameters with that one
in front at the large eliminator. -/
def blockRecLpsOk (p : BlockShape) : Bool :=
  p.recs.all fun rc =>
    if p.large then rc.cvR.levelParams == p.elim :: p.lps
    else rc.cvR.levelParams == p.lps

/-- **One recursor per member, under the member's name** ("no red
tutorial tests — a simple recursor-NAME conformance check").  The
recursors whose major is a member (`own`, by `RecShape.tgt`) are `k`,
and every member `T_m` has a recursor named `T_m.rec` among them whose
major is `T_m`: official generates each member's recursor and compares
the stream's `T_m.rec` with it, so a recursor under another member's
name, a second eliminator of one member, or a member without one is
rejected.  By counting, the `own` recursors are exactly these `k`
(distinct majors), so their names are the set `{T_m.rec}`.

`none` when the check passes, else the plain message. -/
def blockRecOwnError? (p : BlockShape) : Option String :=
  let own := p.recs.filter fun rc => rc.tgt < p.k
  if own.length != p.k then
    some s!"the block's recursors eliminate its {p.k} inductive types {own.length} times; \
      each needs exactly one recursor"
  else
    (List.range p.k).findSome? fun m =>
      let T := p.memberNames.getD m .anonymous
      match own.find? (·.cvR.name == T.str "rec") with
      | none => some s!"the block has no recursor {T.str "rec"}"
      | some rc =>
        if rc.tgt == m then none
        else some s!"the recursor {T.str "rec"} eliminates \
          {p.memberNames.getD rc.tgt .anonymous}, not {T}"

/-- **No recursor takes a name the environment's own guards look up**
(`reservedRecName`, `ConLeche/Kernel/CoreDefs.lean`): a basis pin, a
literal-guard slot or a certified `Nat` operation.  Implied by
`blockRecOwnError?` for every block a reasonable stream writes — the
guards' names do not end in `rec` — but checked in its own right,
because it is the fact the MODEL consumes (the literal guards are
congruent across the recursors' cons) and nothing about it should
depend on the conformance check's exact shape. -/
def blockRecNamesUnreserved (p : BlockShape) : Bool :=
  p.recs.all fun rc => reservedRecName rc.cvR.name == false

/-- **The members' index counts**, one `blockCounts` per member off
the member's OWN former telescope — and, at a def-headed former (task
#195) where there is no telescope to read, off the argument sums of a
recursor whose MAJOR names that member.  The first member that cannot be
counted gives the error. -/
def blockMemberCounts (nPd k nC : Nat) (names : List Name)
    (rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)) :
    Nat → List ConstantVal → Except CheckError (List Nat)
  | _, [] => .ok []
  | m, cvT :: ts =>
    let r := (rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map
      fun q => (q.1.name, q.2.1, q.2.2.1)
    match blockCounts nPd k nC rs.length cvT r with
    | .ok c => (blockMemberCounts nPd k nC names rs (m + 1) ts).map fun ns => c.2 :: ns
    | .error e => .error e

/-- The flags of the leading type records, in order. -/
def blockFlagRecs : List ConstantInfo → List (Option IndFlags)
  | .indInfo _ caps :: rest => caps.flags :: blockFlagRecs rest
  | _ => []

/-- **The block's declared feature flags**: every type record's, when all carry them;
`none` otherwise.  The frontend rejects a block where some records carry them and others do
not, so the fold never sees one. -/
def blockFlagsOf (block : List ConstantInfo) : Option (List IndFlags) :=
  (blockFlagRecs block).mapM id

/-- **Read a declared inductive block's shape**: the members with their counts, the shared
parameter count, the result sort read off member 0 (or the placeholder
the install replaces, task #195) and which eliminator the recursor
records claim.  Nothing of the recursor records is pinned here (the
recursor check and the conformance check throw on them) — the
arrangement of task #220, so that a block whose
recursor record is a stub is REJECTED by its own type and constructors.
A block that cannot be read is an invalid input, and the error says why:
records out of order, no inductive type, no recursor record, a member
whose counts cannot be read (`blockMemberCounts`), or types and
constructors whose universe or parameter declarations disagree. -/
def readBlockShape (nPd : Nat) (block : List ConstantInfo) : Except CheckError BlockShape :=
  let head := (block.head?.map (·.name)).getD .anonymous
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    match cvTs, rs with
    | cvT0 :: _, (cvR0, _, _, _) :: _ =>
      let lps := cvT0.levelParams
      let names := cvTs.map (·.name)
      let k := cvTs.length
      match blockMemberCounts nPd k cs.length names rs 0 cvTs with
      | .error e => .error e
      | .ok nIdxs =>
        let nP := nPd
        match cvTs.find? (fun c => c.levelParams != lps) with
        | some c => .error (.invalid s!"inductive type {c.name} declares universe parameters \
            {c.levelParams}, but {cvT0.name} declares {lps}")
        | none =>
        match cs.find? (fun c => c.2.1 != nP) with
        | some c => .error (.invalid s!"constructor {c.1.name} declares {c.2.1} parameters, \
            but the block declares {nP}")
        | none =>
        match cs.find? (fun c => c.1.levelParams != lps) with
        | some c =>
          let owner := if k == 1 then s!"its type {cvT0.name} declares"
            else "the block's inductive types declare"
          .error (.invalid s!"constructor {c.1.name} declares universe parameters \
            {c.1.levelParams}, but {owner} {lps}")
        | none =>
          -- the result sort: member 0's, read off its declared type when
          -- that is a syntactic telescope ending in a sort; otherwise
          -- (task #195) a PLACEHOLDER the check's whnf loop replaces
          let s : Level := match cvT0.type.stripPis (nP + nIdxs.headD 0) with
            | some (_, .sort s) => s
            | _ => .zero
          let isProp := Level.isEquiv s .zero == some true
          let ctors : List (ConstantVal × Nat) :=
            cs.map fun (c : ConstantVal × Nat × Nat) => (c.1, c.2.2)
          let groups := blockGroups names lps nP k ctors
          let members := ((cvTs.zip nIdxs).zip groups).map
            fun (a : (ConstantVal × Nat) × List (ConstantVal × Nat)) =>
              (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape)
          -- **the recursors, in the stream's own order**, each with the
          -- member its MAJOR names (`recTargetOf`)
          let recsL := rs.map
            fun (r : ConstantVal × Nat × Nat × Bool × List RecRule) =>
              (⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type,
                r.2.2.2.2, r.2.2.2.1⟩ : RecShape)
          -- WHICH ELIMINATOR the recursors are: the LARGE one carries a
          -- fresh elimination level parameter in front of the block's.
          -- Read off member 0's; the others are `blockRecLpsOk`'s, thrown
          -- at the recursor stage
          let large? : Option Name :=
            match cvR0.levelParams with
            | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
            | [] => none
          match large? with
          | some elim => .ok ⟨members, recsL, nP, elim, s, true, isProp, none⟩
          | none => .ok ⟨members, recsL, nP, .anonymous, s, false, isProp, none⟩
    | [], _ => .error (.invalid s!"inductive block {head} declares no inductive type")
    | _ :: _, [] => .error (.invalid s!"inductive block {head} carries no recursor records; \
        the input must carry the recursors of every inductive block")
  | none => .error (.invalid s!"inductive block {head}: its records are not the inductive \
      types, then the constructors, then the recursors")

/-- **Read a declared inductive block**: its shape (`readBlockShape`) and the feature flags its
type records declare (`blockFlagsOf`). -/
def readBlock (nPd : Nat) (block : List ConstantInfo) : Except CheckError BlockShape :=
  (readBlockShape nPd block).map ({ · with flags := blockFlagsOf block })

end ConLeche
