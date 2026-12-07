module

public import ConLeche.Model.Rules.Motive
import ConLeche.Verify.EnvGuards

public section

/-!
# The environment-level inputs of the soundness, on values (task NOTERM, wave B)

`Model/Rules/Inputs.lean`'s `RulesInputs`, over `EnvModel`.  Every law the old structure
copied out of `EnvModelM` (`ConstType`, `NatHeads`, `AcvalDefnInst`, `TowerOk`, `RecRules`) is
now a field of the model itself (`EnvModel.const_ty`, `defn`, `laws`), read where it is used;
what stays an input is what the model does not carry:

* `nat_kinds` — the basis's literal kinds (model-free; the old `m.basis_pinned.natKinds`,
  `EnvModel` has no basis pin yet, RECIPE deviation 3);
* `nat_op`, `nat_op_head` — the binary acceleration's row and head, proved from `NatOps`/
  `DivMod` by the literal tier (`Model/NatStep.lean`, L4).

The successor row (`NatSuccRow`) is gone: `natLitVal M (n + 1)` is `app (M succ []) (natLitVal
M n)` by definition, so the step is `eval`'s own clause.

**The two literal rows have no storedness premise.**  The old ones read "the head reads, so
its name is stored" off `denote`; `eval` is total, so a rule firing on an unstored operation
name must still be sound.  The rows are therefore stated where the redex (resp. the head) is
not the point; their producer either has the name stored (the old content) or reads an
unstored name as the point (the fold's model at the names it has not installed).
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ρ₀)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V]

/-- **The binary acceleration's semantic row**: an operation applied to two literal readings,
graded and not the point, is `natOpResult`, which is graded. -/
@[expose] def NatOpRow (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {c : Name} {wa wb r : Expr} {n₁ n₂ : Nat},
    c ∈ natBinOpNames →
    ConLeche.rawNatLit? wa = some n₁ → ConLeche.rawNatLit? wb = some n₂ →
    ConLeche.natOpResult c n₁ n₂ = some r →
    ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ (.app (.app (.const c []) wa) wb) →
      eval M φ σ ρ₀ (.app (.app (.const c []) wa) wb) ≠ pt →
      WellDenoted M φ σ ρ₀ r ∧ eval M φ σ ρ₀ (.app (.app (.const c []) wa) wb) = eval M φ σ ρ₀ r

/-- **The binary acceleration's head**: an operation's value, where it is not the point, is
a function on `Nat` of a function on `Nat`, and the literal basis is supported. -/
@[expose] def NatOpHead (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ {c : Name}, c ∈ natBinOpNames → M c [] ≠ pt →
    ConLeche.natLitSupported env = true ∧
    ∃ (b₁ b₂ : Nat) (X : V),
      M c [] ∈ˢ piR b₁ (M ConLeche.natName []) (fun _ => piR b₂ (M ConLeche.natName []) fun _ => X)

/-- **The byte array operations' semantic row** (lean4#16917): where the literal's support is
stored with its pinned types, an operation that is not the point is a function of the pinned
type, and on a literal (and a numeral) it is the computed value. -/
@[expose] def ByteOpRow (env : Env) (M : Name → List Nat → V) : Prop :=
  ConLeche.byteLitSupported env = true →
    (M ConLeche.byteArraySizeName [] ≠ pt →
      M ConLeche.byteArraySizeName [] ∈ˢ
        piV (M ConLeche.byteArrayName []) (fun _ => M ConLeche.natName []) ∧
      ∀ b : ByteArray, SetTheory.app (M ConLeche.byteArraySizeName []) (ConLeche.byteLitVal M b) =
        ConLeche.natLitVal M b.size) ∧
    (M ConLeche.byteArrayGetAsNatName [] ≠ pt →
      M ConLeche.byteArrayGetAsNatName [] ∈ˢ
        piV (M ConLeche.byteArrayName []) (fun _ =>
          piV (M ConLeche.natName []) fun _ => M ConLeche.natName []) ∧
      ∀ (b : ByteArray) (n : Nat), SetTheory.app (SetTheory.app
        (M ConLeche.byteArrayGetAsNatName []) (ConLeche.byteLitVal M b)) (ConLeche.natLitVal M n) =
          ConLeche.natLitVal M (ConLeche.byteGetAsNat b n))

/-- **The environment-level inputs of the rules soundness**, at one `(env, m, φ)`. -/
structure RulesInputs {env : Env} (m : EnvModel V env) (φ : Name → Nat) : Prop where
  /-- the basis's literal kinds (model-free) -/
  nat_kinds : ConLeche.NatKinds env
  /-- literal tier: the binary operations -/
  nat_op : NatOpRow m.M φ
  /-- literal tier: the binary operations' heads, over `Nat` -/
  nat_op_head : NatOpHead env m.M
  /-- literal tier: the byte array operations -/
  byte_op : ByteOpRow env m.M

theorem RulesInputs.natLitSupported {env : Env} {m : EnvModel V env} {φ : Name → Nat}
    (hin : RulesInputs m φ) (h : ConLeche.natLitStored env = true) :
    ConLeche.natLitSupported env = true :=
  ConLeche.natLitSupported_of_stored m.wf hin.nat_kinds h

theorem RulesInputs.strLitSupported {env : Env} {m : EnvModel V env} {φ : Name → Nat}
    (hin : RulesInputs m φ) (h : ConLeche.strLitStored env = true) :
    ConLeche.strLitSupported env = true :=
  ConLeche.strLitSupported_of_stored m.wf hin.nat_kinds h

theorem RulesInputs.byteLitSupported {env : Env} {m : EnvModel V env} {φ : Name → Nat}
    (hin : RulesInputs m φ) (h : ConLeche.byteLitStored env = true) :
    ConLeche.byteLitSupported env = true :=
  ConLeche.byteLitSupported_of_stored m.wf hin.nat_kinds h

end ConLeche.Model.Rules
