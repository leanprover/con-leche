module

public import ConLeche.Verify.RuleEqs
public import ConLeche.Kernel.Basis.Eq
public import ConLeche.Kernel.Basis.Quot
meta import ConLeche.Verify.RuleEqs
meta import ConLeche.Kernel.Basis.Eq
meta import ConLeche.Kernel.Basis.Quot

public section

/-!
# The recursor rules as equations

`iotaEq` builds a recursor rule's ι equation: its binders (the rule prefix,
then the fields) and its two sides.  The `#guard`s pin it on the pinned
`Eq.rec` (an indexed family: the index comes from `Eq.refl`'s conclusion),
`Quot.lift` and `Quot.ind` (the quotient eliminators are stored recursors)
and a two-constructor enumeration `T`.  What the equations are for — in
every model, the enumeration's constructors are different sets — is
`IsModelTest.T_a_ne_T_b` (`IsModelTests.lean`), over the public `IsModel`,
whose rules are read off the recursor's own type (`iotaEqOf`).
-/

namespace ConLeche.IotaEqTest

open BasisDSL

/-- Looking up the pinned `Eq` and `Quot` blocks. -/
def basisFind (n : Name) : Option ConstantInfo :=
  (eqBasis ++ quotBasis).find? (·.name == n)

/-- An equation's binders and sides, comparable. -/
def eqnParts (e : IotaEqn) : List Expr × Expr × Expr := (e.binders, e.lhs, e.rhs)

/-- The first rule's equation of a stored recursor, as its parts. -/
def firstEq (find? : Name → Option ConstantInfo) : ConstantInfo → Option (List Expr × Expr × Expr)
  | .recInfo cv mI rP _ (rl :: _) => (iotaEq find? cv mI rP rl).map eqnParts
  | _ => none

/-- A rule's right-hand side. -/
def firstRhs : ConstantInfo → Expr
  | .recInfo _ _ _ _ (rl :: _) => rl.rhs
  | _ => default

/- `Eq.rec`: `∀ α a motive refl, Eq.rec α a motive refl a (Eq.refl α a) = rhs α a motive refl`
— the index `a` is the second argument of `Eq.refl`'s conclusion `Eq α a a`. -/
#guard firstEq basisFind eqRecA == some (
  [srt u, bv 0, eqRecMotive, ap2 (bv 0) (bv 1) (ap2 (cnst eqReflName [u]) (bv 2) (bv 1))],
  Expr.mkAppN (cnst (eqName.str "rec") [u1, u])
    [bv 3, bv 2, bv 1, bv 0, bv 2, ap2 (cnst eqReflName [u]) (bv 3) (bv 2)],
  Expr.mkAppN (firstRhs eqRecA) [bv 3, bv 2, bv 1, bv 0])

/- `Quot.lift`: `∀ α r β f h a, Quot.lift f h (Quot.mk r a) = rhs α r β f h a`. -/
#guard firstEq basisFind quotLiftA == some (
  [srt u, quotRel, srt v, quotLiftF, quotLiftH, bv 4],
  Expr.mkAppN (cnst quotLiftName [u, v])
    [bv 5, bv 4, bv 3, bv 2, bv 1, ap3 (cnst quotMkName [u]) (bv 5) (bv 4) (bv 0)],
  Expr.mkAppN (firstRhs quotLiftA) [bv 5, bv 4, bv 3, bv 2, bv 1, bv 0])

/- `Quot.ind`: `∀ α r β mk a, Quot.ind mk (Quot.mk r a) = rhs α r β mk a`. -/
#guard firstEq basisFind quotIndA == some (
  [srt u, quotRel, quotIndMotive, quotIndMk, bv 3],
  Expr.mkAppN (cnst quotIndName [u])
    [bv 4, bv 3, bv 2, bv 1, ap3 (cnst quotMkName [u]) (bv 4) (bv 3) (bv 0)],
  Expr.mkAppN (firstRhs quotIndA) [bv 4, bv 3, bv 2, bv 1, bv 0])

/-! ### `inductive T | a | b` -/

/-- `T`. -/
@[expose] def tN : Name := bn "T"
/-- `T.a`. -/
@[expose] def taN : Name := tN.str "a"
/-- `T.b`. -/
@[expose] def tbN : Name := tN.str "b"
/-- `T.rec`. -/
@[expose] def trecN : Name := tN.str "rec"

/-- The motive's domain: `T → Sort u`. -/
@[expose] def tMotive : Expr := piA (cnst tN) (srt u)

/-- The minors' domains, in the motive's context. -/
@[expose] def tMinA : Expr := .app (bv 0) (cnst taN)
/-- The second minor's domain, in the motive's and the first minor's context. -/
@[expose] def tMinB : Expr := .app (bv 1) (cnst tbN)

/-- `T.a : T`. -/
@[expose] def taCV : ConstantVal := ⟨taN, [], cnst tN⟩
/-- `T.b : T`. -/
@[expose] def tbCV : ConstantVal := ⟨tbN, [], cnst tN⟩

/-- `T.rec.{u} : (motive : T → Sort u) → motive T.a → motive T.b → (t : T) → motive t`. -/
@[expose] def trecCV : ConstantVal :=
  ⟨trecN, [uN], pi "motive" tMotive <| pi "a" tMinA <| pi "b" tMinB <|
    pi "t" (cnst tN) (.app (bv 3) (bv 0))⟩

/-- The rule for `T.a`: the first minor. -/
@[expose] def ruleA : RecRule := rule taN 0 (lm "motive" tMotive <| lm "a" tMinA <| lm "b" tMinB <| bv 1)
/-- The rule for `T.b`: the second minor. -/
@[expose] def ruleB : RecRule := rule tbN 0 (lm "motive" tMotive <| lm "a" tMinA <| lm "b" tMinB <| bv 0)

/-- The equation of the rule for the constructor `c` with right-hand side `r`. -/
@[expose] def tEq (c : Name) (r : Expr) : IotaEqn :=
  ⟨[tMotive, tMinA, tMinB], Expr.mkAppN (cnst trecN [u]) [bv 2, bv 1, bv 0, cnst c],
    Expr.mkAppN r [bv 2, bv 1, bv 0]⟩

/-- A lookup holding only the two constructors. -/
def tFind (n : Name) : Option ConstantInfo :=
  [ConstantInfo.ctorInfo taCV 0 0 tN, .ctorInfo tbCV 0 0 tN].find? (·.name == n)

#guard (iotaEq tFind trecCV 3 3 ruleA).map eqnParts == some (eqnParts (tEq taN ruleA.rhs))
#guard (iotaEq tFind trecCV 3 3 ruleB).map eqnParts == some (eqnParts (tEq tbN ruleB.rhs))

theorem iotaEq_ruleA {find? : Name → Option ConstantInfo}
    (h : find? taN = some (.ctorInfo taCV 0 0 tN)) :
    iotaEq find? trecCV 3 3 ruleA = some (tEq taN ruleA.rhs) := by
  unfold iotaEq; rw [show ruleA.ctor = taN from rfl, h]; rfl

theorem iotaEq_ruleB {find? : Name → Option ConstantInfo}
    (h : find? tbN = some (.ctorInfo tbCV 0 0 tN)) :
    iotaEq find? trecCV 3 3 ruleB = some (tEq tbN ruleB.rhs) := by
  unfold iotaEq; rw [show ruleB.ctor = tbN from rfl, h]; rfl

end ConLeche.IotaEqTest
