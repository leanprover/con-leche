module

public import ConLeche.Kernel.Expr
public import ConLeche.Kernel.PropWhen

@[expose] public section

/-!
# Level operations

Substitution, the zero-ness readings, and the universe level
comparison: `leq` and `isEquiv` decide `≤` and `=` of levels at every
assignment of their parameters, through the guarded normal form
(`norm`, task #677).  Both are total and complete: soundness and
completeness against `Level.eval` are proved in `ConLeche.Verify.Level`.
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

/-! ## Comparison (task #677)

A level is compared through its *guarded normal form*: a list of
`Guarded` pieces whose maximum it is, at every assignment.  A piece
carries a guard, a list of parameters that must all be nonzero for the
piece to count, and is either a constant `k` or a parameter `x` plus
`k` (then `x` itself is part of the guard).  `imax u v` is distributed
until its right side is a parameter `x`, which splits it: zero (the
`imax` is `0`) or positive (`x` joins the guard of everything in `u`).

`l ≤ r` holds at every assignment exactly when every piece of `l` is
dominated by one piece of `r` (`Guarded.le`: a weaker or equal guard,
the same parameter, a larger offset).  The completeness proof
(`ConLeche.Verify.Level`) chooses, per piece of `l`, the assignment
that sets the guard to `1` (and the piece's parameter to a value larger
than every constant of `r`).  The algorithm and proof follow the
separation argument of Géran ("A Canonical Form for Universe Levels in
Impredicative Type Theory"), as ported to Lean by Lean4Lean (Mario
Carneiro) and lean4#15198 (Arthur Adjedj), but without the canonical
map: the comparison needs no canonicity, so the normal form is a
plain list, with neither sorting nor subsumption. -/

/-- A piece of a level's guarded normal form. -/
inductive Guarded where
  /-- `k`, where every parameter of the guard is nonzero; else `0`. -/
  | const (guard : List Name) (k : Nat)
  /-- `x + k`, where `x` and every parameter of the guard are nonzero;
  else `0`. -/
  | var (guard : List Name) (x : Name) (k : Nat)

/-- Every name of `a` occurs in `b`. -/
def subsetNames (a b : List Name) : Bool := a.all b.contains

/-- Add the constant piece `k` at `guard` (nothing for `k = 0`). -/
def addConst (guard : List Name) (k : Nat) (acc : List Guarded) : List Guarded :=
  if k = 0 then acc else .const guard k :: acc

/-- Add `x` to a guard. -/
def addGuard (x : Name) (guard : List Name) : List Name :=
  if guard.contains x then guard else x :: guard

/-- The termination measure of `normAux`: an `imax`'s right side weighs
double, so that `imax u (imax v w)` may become `imax (max u v) w`. -/
def normWeight : Level → Nat
  | .zero | .param _ => 0
  | .succ u => normWeight u + 1
  | .max u v => normWeight u + normWeight v + 1
  | .imax u v => normWeight u + 2 * normWeight v + 1

/-- Prepend the pieces of `l + k` at `guard` to `acc`.  An `imax` chain
`imax u (imax v w)` is read as `imax (max u v) w` (equal at every
assignment), so a chain of `n` binders costs `n` steps; only a `max` on
the right of an `imax` copies its left side. -/
def normAux : Level → List Name → Nat → List Guarded → List Guarded
  | .zero, g, k, acc => addConst g k acc
  | .succ u, g, k, acc => normAux u g (k + 1) acc
  | .max u v, g, k, acc => normAux v g k (normAux u g k acc)
  | .param x, g, k, acc => .var g x k :: addConst g k acc
  | .imax _ .zero, g, k, acc => addConst g k acc
  | .imax u (.succ v), g, k, acc => normAux v g (k + 1) (normAux u g k acc)
  | .imax u (.max v w), g, k, acc => normAux (.imax u w) g k (normAux (.imax u v) g k acc)
  | .imax u (.imax v w), g, k, acc => normAux (.imax (.max u v) w) g k acc
  | .imax u (.param x), g, k, acc => normAux u (addGuard x g) k (.var g x k :: addConst g k acc)
termination_by l => normWeight l
decreasing_by all_goals simp only [normWeight]; omega

/-- The guarded normal form of a level. -/
def norm (l : Level) : List Guarded := normAux l [] 0 []

/-- Domination of one piece by another: wherever the first counts, the
second counts and is at least as large. -/
def Guarded.le : Guarded → Guarded → Bool
  | .const g k, .const h m => k ≤ m && subsetNames h g
  | .const g k, .var h y m => k ≤ m + 1 && g.contains y && subsetNames h g
  | .var _ _ _, .const _ _ => false
  | .var g x k, .var h y m => x == y && k ≤ m && subsetNames h (x :: g)

/-- Every piece of `a` is dominated by a piece of `b`. -/
def normLe (a b : List Guarded) : Bool := a.all fun t => b.any t.le

/-- Decide `l ≤ r` at every assignment (complete: `Verify.Level.leq_iff`).
Syntactic equality first, pointer- and hash-first (official `is_geq`'s
`u == v` disjunct). -/
def leq (l r : Level) : Bool := l == r || normLe (norm l) (norm r)

/-- Decide `l = r` at every assignment (complete:
`Verify.Level.isEquiv_iff`).  Syntactic equality first, pointer- and
hash-first (official `is_equivalent`'s `lhs == rhs`, `level.cpp`): on a
shared level one pointer compare. -/
def isEquiv (l r : Level) : Bool :=
  l == r || (let a := norm l; let b := norm r; normLe a b && normLe b a)

/-- Decide pointwise equality of two level lists (`false` on length
mismatch). -/
def isEquivList : List Level → List Level → Bool
  | [], [] => true
  | l :: ls, r :: rs => isEquiv l r && isEquivList ls rs
  | _, _ => false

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
