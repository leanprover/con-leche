module

import ConLeche.Verify.Leaves
public import ConLeche.Verify.InstallGuards
public import ConLeche.Kernel.Checker

@[expose] public section

/-!
# The per-declaration RUN records (task #148 T2)

The V-free records `checkDecl`'s per-kind checks produce: the `Nat`
recurrences' runs, a quotient record, and the push chain a pinned basis
block's install reads as.  Every one is a
statement about the CHECKER — `isDefEqCore … = .ok true` — and
mentions no relation and no valuation.

**Statement conventions**: the mode is `.verified`.
-/

namespace ConLeche.Semantics

variable {lim : Nat}

open ConLeche.Verify

/-- The certified operations' recurrences' **checker runs** (task #161 P4
H1, extended to the literal tier): `certifyEqs`'s verdict at depth `d` is the
conjunction of one `isDefEqCore` run per equation
(`ops.isDefEq env d eq.1 eq.2` under `pureOps .verified`, i.e.
`isDefEqCore` at depth `d`), so the recorded form is the
checker's literal output, one run per equation.  The model's
establishment route consumes these runs through `DefEqClaim`. -/
def EqsRun (lim : Nat) (env : Env) (d : Nat) (eqs : List (Expr × Expr)) : Prop :=
  ∀ eq ∈ eqs, isDefEqCore (.verified lim) false env d eq.1 eq.2 = .ok true

/-- **Constants pushed one by one, each under a fresh name**: what a pinned basis block's install
is, read off its block run (`Model/Fold.lean`). -/
def BasisInstallRun (env : Env) : List ConstantInfo → Env → Prop
  | [], env₂ => env₂ = env
  | ci :: rest, env₂ =>
    (env.find? ci.name).isNone = true ∧
    BasisInstallRun ⟨ci :: env.consts, env.tables⟩ rest env₂

/-- A quotient record: the comparison with its slot's pin, the slots it
needs stored, the agreement of `Quot.sound`'s form with the stored `Quot`'s, and the slot's
constant stored. -/
def DeclQuotRun (env : Env) (k : QuotKind) (cv : ConstantVal) (env₂ : Env) : Prop :=
  quotPinHit k cv = true ∧ quotPredsOk env.find? k = true ∧
    quotFormOk env.find? k cv = true ∧
    (env.find? (quotAt k cv).name).isNone = true ∧
    env₂ = ⟨quotAt k cv :: env.consts, env.tables⟩

end ConLeche.Semantics
