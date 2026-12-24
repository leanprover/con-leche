module
public import ConLeche.Verify.Cached.CompleteBase
public section

/-! The `Nat` operations in both directions, the refusal of a large numeral a named exception
(spike, task #690). -/

set_option experimental.vcgen true
namespace ConLeche.Cached.Refuse
open ConLeche.Expr Std.WP
open scoped Lean.Order

/-- The refusal of a `Nat` numeral over the maximum size. -/
inductive NatRefusal : CheckError → Prop
  | big : NatRefusal natNumeralTooBig
  | op {m op a b e} (h : natOpRefusal m op a b = some e) : NatRefusal e

@[expose] def FailsOnly (T : Prop) : CheckError → Prop := fun e => T → NatRefusal e
theorem failsOnly_eq (T : Prop) (e : CheckError) : FailsOnly T e = (T → NatRefusal e) := rfl
theorem NatRefusal.of_op {m op a b e} (h : natOpRefusal m op a b = some e) : NatRefusal e := .op h
grind_pattern NatRefusal.of_op => natOpRefusal m op a b, some e

variable {T : Prop} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC}

theorem reduceNatC_both (ih : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK .verified eager env s₀ →
    Expr.WScoped d i → (T → Answers (G.whnf d i)) →
    ⦃fun s => s = s₀⦄ r₀.whnf d i
    ⦃fun v s' => CSOK .verified eager env s' ∧ G.whnf d i = .ok v ∧ Expr.WScoped d v; FailsOnly T⦄)
    {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK .verified eager env s₀) (hw : Expr.WScoped d i)
    (hG : T → Answers (reduceNat G env d i)) :
    ⦃fun s => s = s₀⦄ reduceNatI (mkFEnv env) r₀ .full d i
    ⦃fun o s' => CSOK .verified eager env s' ∧ reduceNat G env d i = .ok o ∧ OptWS d o; FailsOnly T⦄ := by
  have hwa : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK .verified eager env s₀ →
      Expr.WScoped d i → (T → Answers (G.whnf d i)) →
      ⦃fun s => s = s₀⦄ whnfArgI (mkFEnv env) r₀ .full d i
      ⦃fun v s' => CSOK .verified eager env s' ∧ G.whnf d i = .ok v ∧ Expr.WScoped d v; FailsOnly T⦄ :=
    fun h₁ h₂ h₃ => by rw [whnfArgI.eq_def, CoreAt.full_inLoops]; exact ih h₁ h₂ h₃
  sym only [conleche_grind, reduceNat_nested, reduceNat.eq_1, reduceNat.eq_2,
      mkFEnv_natLit, rawNatLitC?_spec, nameIsC_eq, mkFEnv_byteLit, failsOnly_eq, NatRefusal.big,
      NatRefusal.of_op] =>
    vcgen [reduceNatI.eq_def, maxNatSizeM, hwa] <;> finish
end ConLeche.Cached.Refuse
