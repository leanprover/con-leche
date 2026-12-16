module

public import ConLeche.Kernel.Expr
public import ConLeche.Kernel.PropWhen
public import Std.Data.ExtHashMap

@[expose] public section

/-!
# Level operations

Substitution, the zero-ness readings, and the universe level
comparison: `leq` and `isEquiv` decide `≤` and `=` of levels at every
assignment of their parameters, through the guarded normal form
(`norm`, tasks #677, #678), which is canonical.  Both are total and
complete: soundness and completeness against `Level.eval` are proved in
`ConLeche.Verify.Level`.
-/

namespace ConLeche.Level

/-- Substitute level parameters: `subst ks vs l` replaces `param k` by the
corresponding `v`.  Unlisted parameters remain. -/
def subst (ks : List Name) (vs : List Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (subst ks vs l)
  | .max l r => .max (subst ks vs l) (subst ks vs r)
  | .imax l r => .imax (subst ks vs l) (subst ks vs r)
  | .param n => go ks vs n
where
  go : List Name → List Level → Name → Level
  | k :: ks, v :: vs, n => if k = n then v else go ks vs n
  | _, _, n => .param n

/-- Are all parameters of `l` among `params`? -/
def allParamsDefined (params : List Name) : Level → Bool
  | .zero => true
  | .succ l => allParamsDefined params l
  | .max l r | .imax l r => allParamsDefined params l && allParamsDefined params r
  | .param n => params.contains n

/-- Is this level provably nonzero at every parameter assignment
(official kernel `is_never_zero`)?  Syntactic and incomplete, exactly
as the reference: `succ` is, `max` if either side is, `imax` if the
right side is; `zero` and `param` are not. -/
def isNeverZero : Level → Bool
  | .zero => false
  | .param _ => false
  | .succ _ => true
  | .max l r => isNeverZero l || isNeverZero r
  | .imax _ r => isNeverZero r

/-! ## Comparison (tasks #677, #678)

A level is compared through its *guarded normal form* (`NF`): a map
from keys to offsets, whose pieces' maximum the level is, at every
assignment.  A key is a guard, a set of parameters that must all be
nonzero for the piece to count, and optionally a parameter `x`: the
key `(g, none)` with offset `k` is the constant `k` where `g` is
nonzero (and `0` elsewhere), the key `(g, some x)` with offset `k` is
`x + k` where `x` and `g` are nonzero.  Each key holds the largest
offset met for it, so `max u u` has the pieces of `u`, once.

The normal form is built bottom-up (`normGo`), one level node at a
time, and memoised per `max`/`imax` node (`Memo`, keyed by the level:
hash and pointer first), so a level shared within a level is
normalised once.  `succ` shifts every offset; `max` merges; `imax u v`
is `0` where `v` is, so it is `v`'s pieces together with `u`'s pieces
under each condition under which `v` is nonzero (`NF.conds`: a
constant piece under its guard, a parameter piece under its guard and
its parameter; a condition that contains another is dropped).  An
`imax` chain `imax u (imax v w)` is read as `imax (max u v) w` (equal
at every assignment), so a chain of `n` binders costs `n` steps.

`l ≤ r` holds at every assignment exactly when every piece of `l` is
dominated by one piece of `r` (`pieceLe`: a weaker or equal guard, the
same parameter, a larger offset).  The completeness proof
(`ConLeche.Verify.Level`) chooses, per piece of `l`, the assignment
that sets the guard to `1` (and the piece's parameter to a value larger
than every constant of `r`).

The normal form is canonical (`norm`, `Verify.Level.norm_eq_iff`):
a guard is a list sorted by `nameLt` without duplicates (a parameter
piece's parameter is not in it), and `NF.minimize` drops every piece
dominated by a piece at another key; two such maps of levels equal at
every assignment are equal, as `Std.ExtHashMap`s.  `isEquiv` compares
them.  The algorithm and proof follow the separation argument of Géran
("A Canonical Form for Universe Levels in Impredicative Type Theory"),
as ported to Lean by Lean4Lean (Mario Carneiro) and lean4#15198 (Arthur
Adjedj).

`leq` and `isEquiv` run three stages: syntactic equality, the cheap
reading `flat` (sound, incomplete, linear in the level's distinct
`max` children), and the normal forms. -/

/-- The structural order of names (anonymous, then strings, then
numbers; prefix first). -/
def nameCmp : Name → Name → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .str p s, .str q t => (nameCmp p q).then (compare s t)
  | .str .., .num .. => .lt
  | .num .., .str .. => .gt
  | .num p n, .num q m => (nameCmp p q).then (compare n m)

/-- The order of a guard's names: the cached hash first, the structure
on a collision. -/
def nameLt (a b : Name) : Bool :=
  a.hashData < b.hashData || (a.hashData == b.hashData && nameCmp a b == .lt)

/-- The union of two guards, each sorted by `nameLt` without
duplicates; so is the result. -/
def guardUnion : List Name → List Name → List Name
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys =>
    if x == y then x :: guardUnion xs ys
    else if nameLt x y then x :: guardUnion xs (y :: ys)
    else y :: guardUnion (x :: xs) ys

/-- Every name of `a` occurs in `b`. -/
def subsetNames (a b : List Name) : Bool := a.all b.contains

/-- A piece's key: its guard, a sorted list of parameters without
duplicates, and its parameter, if any (not in the guard). -/
abbrev Key := List Name × Option Name

/-- A guarded normal form: every key with the largest offset met for
it.  A constant key's offset is never `0`. -/
abbrev NF := Std.HashMap Key Nat

/-- The empty normal form.  Two buckets: most normal forms have one to
three pieces, and `{}` has sixteen buckets, each one visited by every
`fold`, `map`, `filter` and `all`. -/
def NF.empty : NF := Std.HashMap.emptyWithCapacity 2

/-- Add a piece, keeping the larger offset at a key already present. -/
@[inline] def NF.insertMax (m : NF) (key : Key) (k : Nat) : NF :=
  m.alter key fun
    | none => some k
    | some k' => some (Nat.max k' k)

/-- The pieces of both: the normal form of `max`. -/
def NF.union (a b : NF) : NF := b.fold (fun acc key k => NF.insertMax acc key k) a

/-- The normal form of `l + s` from that of `l` (`s ≥ 1`): every offset
`+ s`, and the constant `s` (where a piece's guard fails, `l + s` is
still `s`). -/
def NF.shift (m : NF) (s : Nat) : NF :=
  NF.insertMax (m.map fun _ k => k + s) ([], none) s

/-- A key with the condition `c` added to its guard. -/
def extKey (c : List Name) : Key → Key
  | (g, none) => (guardUnion c g, none)
  | (g, some y) => ((guardUnion c g).erase y, some y)

/-- Add the pieces of `u`, each under the condition `c` too. -/
def NF.extend (c : List Name) (u acc : NF) : NF :=
  u.fold (fun acc key k => NF.insertMax acc (extKey c key) k) acc

/-- Add a condition to a list of conditions, unless one of them is
contained in it; drop those that contain it. -/
def addCond (c : List Name) (cs : List (List Name)) : List (List Name) :=
  if cs.any (subsetNames · c) then cs else c :: cs.filter (!subsetNames c ·)

/-- The condition under which a piece is nonzero (none for a constant
`0`). -/
def condOf : Key → Nat → Option (List Name)
  | (g, none), k => if k = 0 then none else some g
  | (g, some x), _ => some (guardUnion [x] g)

/-- Add the condition of a piece. -/
def addCondOf (cs : List (List Name)) (key : Key) (k : Nat) : List (List Name) :=
  match condOf key k with
  | some c => addCond c cs
  | none => cs

/-- Conditions under which `v` is nonzero, one of which holds wherever
it is. -/
def NF.conds (v : NF) : List (List Name) := v.fold addCondOf []

/-- The normal form of `imax u v` from those of `u` and `v`. -/
def NF.imax (u v : NF) : NF := (NF.conds v).foldl (fun acc c => NF.extend c u acc) v

/-- A level without `max` and `imax`: a parameter or `0`, plus a
constant.  Most levels a checker compares are of this form; two of them
compare without a normal form (`simpleView`). -/
def isSimple : Level → Bool
  | .zero | .param _ => true
  | .succ u => isSimple u
  | .max .. | .imax .. => false

/-- The normal forms of the `max`/`imax` nodes met so far (those with a
`max` or `imax` below them: the others cost less than a memo probe). -/
abbrev Memo := Std.HashMap Level NF

/-- The empty memo (two buckets, as `NF.empty`). -/
def Memo.empty : Memo := Std.HashMap.emptyWithCapacity 2

/-- The normal form of `l` (`pre = none`), or of `imax u l` where `pre
= some a` and `a` is the normal form of `u`.  The second reads an
`imax` chain `imax u (imax v w)` as `imax (max u v) w`. -/
def normGo (l : Level) (pre : Option NF) (memo : Memo) : NF × Memo :=
  match pre with
  | some a =>
    match _hl : l with
    | .imax v w =>
      let (b, memo) := normGo v none memo
      normGo w (some (NF.union a b)) memo
    | _ =>
      let (b, memo) := normGo l none memo
      (NF.imax a b, memo)
  | none =>
    match l with
    | .zero => (NF.empty, memo)
    | .param x => (NF.insertMax NF.empty ([], some x) 0, memo)
    | .succ u =>
      let (a, memo) := normGo u none memo
      (NF.shift a 1, memo)
    | .max u v =>
      if isSimple u && isSimple v then
        let (a, memo) := normGo u none memo
        let (b, memo) := normGo v none memo
        (NF.union a b, memo)
      else
      match memo[l]? with
      | some r => (r, memo)
      | none =>
        let (a, memo) := normGo u none memo
        let (b, memo) := normGo v none memo
        let r := NF.union a b
        (r, memo.insert l r)
    | .imax u v =>
      if isSimple u && isSimple v then
        let (a, memo) := normGo u none memo
        normGo v (some a) memo
      else
      match memo[l]? with
      | some r => (r, memo)
      | none =>
        let (a, memo) := normGo u none memo
        let (r, memo) := normGo v (some a) memo
        (r, memo.insert l r)
termination_by 2 * sizeOf l + pre.elim 0 (fun _ => 1)
decreasing_by all_goals (subst_vars; simp only [Option.elim, Level.succ.sizeOf_spec,
  Level.max.sizeOf_spec, Level.imax.sizeOf_spec]; omega)

/-- Domination of one piece by another: wherever the first counts, the
second counts and is at least as large. -/
def pieceLe : Key → Nat → Key → Nat → Bool
  | (g, none), k, (h, none), m => k ≤ m && subsetNames h g
  | (g, none), k, (h, some y), m => k ≤ m + 1 && g.contains y && subsetNames h g
  | (_, some _), _, (_, none), _ => false
  | (g, some x), k, (h, some y), m => x == y && k ≤ m && subsetNames h (x :: g)

/-- No piece of `m` at another key dominates the piece `key`, `k`. -/
def NF.undominated (m : NF) (key : Key) (k : Nat) : Bool :=
  !m.any fun key' k' => key' != key && pieceLe key k key' k'

/-- Drop every piece dominated by a piece at another key (Géran's
minimisation).  Which pieces stay depends on the map's contents only,
not on the order of their insertion.  Usually none is dominated: then
the map itself, without a copy. -/
def NF.minimize (m : NF) : NF :=
  if m.all (NF.undominated m) then m else m.filter (NF.undominated m)

/-- A canonical normal form: equal exactly for levels that are equal at
every assignment (`Verify.Level.norm_eq_iff`). -/
abbrev CNF := Std.ExtHashMap Key Nat

/-- The canonical form of a normal form: its undominated pieces, as an
extensional map. -/
def NF.canon (m : NF) : CNF := ⟨⟨Quotient.mk _ (NF.minimize m).inner⟩⟩

/-- The canonical normal form of a level. -/
def norm (l : Level) : CNF := NF.canon (normGo l none Memo.empty).1

/-- Every piece of `a` is dominated by a piece of `b`. -/
def normLe (a b : NF) : Bool := a.all fun key k => b.any fun key' m => pieceLe key k key' m

/-- Certainly nonzero under *every* level assignment (`succ`-headed
somewhere along every `max`, and along the `imax` right spine).
Conservative: `false` does not mean "can be zero". -/
def isNonZero : Level → Bool
  | .zero => false
  | .succ _ => true
  | .max a b => a.isNonZero || b.isNonZero
  | .imax _ b => b.isNonZero
  | .param _ => false

/-- The zero-ness datum of a level (task #161): the exact reading of
`{φ | eval φ l = 0}`.  `ConLeche.Verify.PropWhen` proves
`(zeronessOf l).holds φ = (eval φ l == 0)`.  Case notes: a `max` is
zero iff both sides are (`inter`); an `imax` is zero iff its right
side is (`eval (imax a b) = if eval b = 0 then 0 else max …`). -/
def zeronessOf : Level → PropWhen
  | .zero => .ifAllZero []
  | .succ _ => .never
  | .param n => .ifAllZero [n]
  | .max a b => (zeronessOf a).inter (zeronessOf b)
  | .imax _ b => zeronessOf b

/-- A level that is zero at every valuation (official's `is_zero` after
normalising): its zero-ness datum needs no parameter to vanish. -/
def isAlwaysZero (s : Level) : Bool :=
  match zeronessOf s with
  | .ifAllZero [] => true
  | _ => false

/-- A simple level as its parameter (none for `0`) and its constant. -/
def simpleView : Level → Option Name × Nat
  | .succ u => let (x, k) := simpleView u; (x, k + 1)
  | .param x => (some x, 0)
  | _ => (none, 0)

/-- `≤` of simple levels at every assignment: `k ≤ m` and `k ≤ y + m`
when `k ≤ m`; `x + k ≤ y + m` when `x = y` and `k ≤ m`. -/
def simpleLe (l r : Level) : Bool :=
  match simpleView l, simpleView r with
  | (none, k), (_, m) => k ≤ m
  | (some _, _), (none, _) => false
  | (some x, k), (some y, m) => x == y && k ≤ m

/-! ### The cheap stage

Before the normal form, both comparisons try a cheap one, as official
does (lean4#15198 keeps its earlier normalisation in front of the
canonical form): `flat` reads a level as the maximum of `b + k` with
`b` a parameter, `0` or an `imax`, merged by base and ordered by the
base's hash (`max` of equal children is read once, so a `max x x`
tower costs its depth).  It is not complete; it only answers `true`. -/

/-- A level as the maximum of offset bases `b + k`. -/
abbrev Flat := List (Level × Nat)

/-- Add `b + k`: at an equal base the larger offset, else before the
first base of a larger hash. -/
def flatIns (e : Level × Nat) : Flat → Flat
  | [] => [e]
  | f :: fs =>
    if e.1 == f.1 then (f.1, Nat.max f.2 e.2) :: fs
    else if e.1.hashData < f.1.hashData then e :: f :: fs
    else f :: flatIns e fs

/-- The pieces of both. -/
def flatUnion (a b : Flat) : Flat := b.foldl (fun acc e => flatIns e acc) a

/-- Drop the constants when another piece has an offset at least as
large. -/
def flatPrune (fs : Flat) : Flat :=
  let c := fs.foldl (fun c e => if e.1 == .zero then Nat.max c e.2 else c) 0
  if fs.any (fun e => !(e.1 == .zero) && decide (c ≤ e.2)) then
    fs.filter (fun e => !(e.1 == .zero))
  else fs

/-- `l + 1` from `l`. -/
def flatSucc (fs : Flat) : Flat :=
  if fs.isEmpty then [(.zero, 1)] else fs.map fun e => (e.1, e.2 + 1)

/-- `b + k` as a level. -/
def addOffset (b : Level) : Nat → Level
  | 0 => b
  | k + 1 => .succ (addOffset b k)

/-- The maximum as a level. -/
def flatToLevel : Flat → Level
  | [] => .zero
  | [(b, k)] => addOffset b k
  | (b, k) :: fs => .max (addOffset b k) (flatToLevel fs)

/-- The cheap reading of a level.  `imax u v` is `max u v` where `v` has
a piece with an offset, `0` where `v` has no piece, `v` where `u` has
none, `u` where both read alike, and else an `imax` base. -/
def flat : Level → Flat
  | .zero => []
  | .param x => [(.param x, 0)]
  | .succ u => flatSucc (flat u)
  | .max a b => if a == b then flat a else flatPrune (flatUnion (flat a) (flat b))
  | .imax a b =>
    let fb := flat b
    if fb.any (fun e => e.2 != 0) then flatPrune (flatUnion (flat a) fb)
    else if fb.isEmpty then []
    else
      let fa := flat a
      if fa.isEmpty then fb
      else if fa == fb then fa
      else [(.imax (flatToLevel fa) (flatToLevel fb), 0)]

/-- Every piece of `a` is below a piece of `b`: the same base with a
larger offset, or a constant below an offset. -/
def flatLe (a b : Flat) : Bool :=
  a.all fun e => b.any fun f => (e.1 == f.1 || e.1 == .zero) && decide (e.2 ≤ f.2)

/-! ### The decisions -/

/-- `≤` through the normal forms (simple levels directly). -/
def leqNF (l r : Level) : Bool :=
  if isSimple l && isSimple r then simpleLe l r else
    (let (a, memo) := normGo l none Memo.empty; normLe a (normGo r none memo).1)

/-- Decide `l ≤ r` at every assignment (complete: `Verify.Level.leq_iff`).
Syntactic equality first, pointer- and hash-first (official `is_geq`'s
`u == v` disjunct), then the cheap stage, then the normal forms. -/
def leq (l r : Level) : Bool :=
  l == r || flatLe (flat l) (flat r) || leqNF l r

/-- `=` through the canonical forms.  Against `0` (the proposition test)
the zero-ness datum decides (`isAlwaysZero`, official `is_zero`); two
simple levels are equal at every assignment only if they are equal.
One memo serves both sides. -/
def isEquivNF (l r : Level) : Bool :=
  match r with
  | .zero => isAlwaysZero l
  | _ => !(isSimple l && isSimple r) && (let (a, memo) := normGo l none Memo.empty
    NF.canon a == NF.canon (normGo r none memo).1)

/-- Decide `l = r` at every assignment (complete:
`Verify.Level.isEquiv_iff`).  Syntactic equality first, pointer- and
hash-first (official `is_equivalent`'s `lhs == rhs`, `level.cpp`): on a
shared level one pointer compare; then the cheap stage; then the
canonical forms. -/
def isEquiv (l r : Level) : Bool :=
  l == r || flat l == flat r || isEquivNF l r

/-- Decide pointwise equality of two level lists (`false` on length
mismatch). -/
def isEquivList : List Level → List Level → Bool
  | [], [] => true
  | l :: ls, r :: rs => isEquiv l r && isEquivList ls rs
  | _, _ => false

/-- Is `u` zero at every valuation at which `s` is?  Exact: `s` is zero exactly where
its datum's parameters are, and so is `u`, so the implication holds exactly when `u`'s
parameters are among `s`'s, or `s` is never zero. -/
def zeroWhereZero (s u : Level) : Bool :=
  match zeronessOf s, zeronessOf u with
  | .never, _ => true
  | .ifAllZero _, .never => false
  | .ifAllZero ps, .ifAllZero qs => qs.all ps.contains

/-- Push a level-parameter substitution through a zero-ness datum
(task #161): each parameter becomes its replacement's datum,
intersected — `Z(subst ks vs l)` is exactly
`substPW ks vs (zeronessOf l)` (`Verify.PropWhen.zeronessOf_subst`). -/
def substPW (ks : List Name) (vs : List Level) (pw : PropWhen) :
    PropWhen :=
  pw.bindZ fun n => zeronessOf (subst.go ks vs n)

end ConLeche.Level

namespace ConLeche

/-- No duplicates in a list of names. -/
def Name.nodup : List Name → Bool
  | [] => true
  | n :: ns => !ns.contains n && Name.nodup ns

/-- Substitute level parameters throughout an expression (sorts and
constant level arguments). -/
def Expr.instantiateLevelParams (ks : List Name) (us : List Level) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar idx (ty.instantiateLevelParams ks us)
  | .sort u => .sort (Level.subst ks us u)
  | .const n vs => .const n (vs.map (Level.subst ks us))
  | .app f a => .app (f.instantiateLevelParams ks us) (a.instantiateLevelParams ks us)
  | .lam ty body =>
    .lam (ty.instantiateLevelParams ks us) (body.instantiateLevelParams ks us)
  | .forallE ty body =>
    .forallE (ty.instantiateLevelParams ks us) (body.instantiateLevelParams ks us)
  | .letE ty val body => .letE (ty.instantiateLevelParams ks us)
      (val.instantiateLevelParams ks us) (body.instantiateLevelParams ks us)
  | .lit l => .lit l
  | .proj s i e => .proj s i (e.instantiateLevelParams ks us)

/-- Are all level parameters occurring in `e` among `params`?  Binder
prop-ness data included (task #161): their parameters are level
parameters of the term — `instantiateLevelParams` substitutes into
them, and its composition law needs them covered exactly as it needs
the levels'. -/
def Expr.allLevelParamsDefined (params : List Name) : Expr → Bool
  | .bvar _ => true
  | .fvar _ t => t.allLevelParamsDefined params
  | .sort u => u.allParamsDefined params
  | .const _ us => us.all (Level.allParamsDefined params)
  | .app f a => f.allLevelParamsDefined params && a.allLevelParamsDefined params
  | .lam t b | .forallE t b =>
    t.allLevelParamsDefined params && b.allLevelParamsDefined params
  | .letE t v b => t.allLevelParamsDefined params && v.allLevelParamsDefined params
      && b.allLevelParamsDefined params
  | .lit _ => true
  | .proj _ _ e => e.allLevelParamsDefined params

end ConLeche

namespace ConLeche.Level

/-- **The value of a level** under an assignment of its parameters (what `IsModel` reads a
universe level as; the checker never evaluates one). -/
def eval (φ : Name → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval φ l + 1
  | .max l r => Max.max (eval φ l) (eval φ r)
  | .imax l r => if eval φ r = 0 then 0 else Max.max (eval φ l) (eval φ r)
  | .param n => φ n

end ConLeche.Level
