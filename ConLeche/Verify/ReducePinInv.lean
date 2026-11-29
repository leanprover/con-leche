module

import ConLeche.Verify.EnvGuards
public import ConLeche.Kernel.Checker
import ConLeche.Verify.Extend.Inversions
public import ConLeche.Verify.NatOpFrag

public section

/-!
# The compiler-trust opaque pin, inverted (V-free)

`checkReducePin`'s inversion and the element type's shape.

The inversion records **all** of the run's data — both guards and both
`isDefEq` verdicts.
-/

namespace ConLeche.Verify

variable {mode : CheckMode}

/-! ## The walk

`checkReducePin` is four nested guards and two `isDefEq`s; only the
second `isDefEq` is consumed here.  The first (`valA ≡ pin`) is the
*elaborator-drift* gate — it exists so a toolchain change surfaces as a
decline rather than silently — and the bridge needs nothing from it,
which is the expected shape: a gate that protects the *checker's* other
guarantees leaves the derivation layer alone. -/

/-- Inversion of the compiler-trust pin: the identity certificate. -/
theorem checkReducePin_inv {env env2 : Env} {c : Name} {value : Expr}
    (h : checkReducePin (pureOps mode) env env2 c value = .ok ()) :
    reduceStoredOk env2 c = true ∧ reduceElemOk env c = true ∧
    reducePinGuard env c = true ∧
      -- the pin side: the `DefEq` against the pin
      isDefEqCore mode false env 0 value (reduceDeclPin c) = .ok true ∧
      isDefEqCore mode false env 1 (.app value (reduceCertVar c))
        (reduceCertVar c) = .ok true := by
  simp only [checkReducePin, pureOps_isDefEq,
    Bind.bind, Except.bind] at h
  by_cases hg : (reduceStoredOk env2 c && reduceElemOk env c) = true
  case neg => rw [ite_eq_right hg] at h; exact nomatch h
  rw [ite_eq_left hg] at h
  by_cases hpg : reducePinGuard env c = true
  case neg => rw [ite_eq_right hpg] at h; exact nomatch h
  rw [ite_eq_left hpg] at h
  obtain ⟨hstored, helem⟩ := by simpa only [Bool.and_eq_true] using hg
  refine ⟨hstored, helem, hpg, ?_⟩
  cases hp1 : isDefEqCore mode false env 0 value (reduceDeclPin c) with
  | error e => rw [hp1] at h; exact nomatch h
  | ok b1 =>
  rw [hp1] at h
  cases b1 with
  | false => simp [throw, throwThe, MonadExceptOf.throw] at h
  | true =>
  simp only [ite_true] at h
  cases hp2 : isDefEqCore mode false env 1 (.app value (reduceCertVar c))
      (reduceCertVar c) with
  | error e => rw [hp2] at h; exact nomatch h
  | ok b2 =>
  rw [hp2] at h
  cases b2 with
  | false => simp [throw, throwThe, MonadExceptOf.throw] at h
  | true => exact ⟨by first | rfl | exact hp1, by first | rfl | exact hp2⟩

end ConLeche.Verify
