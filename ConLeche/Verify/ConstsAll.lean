module

public import ConLeche.Kernel.CoreDefs

@[expose] public section

/-!
# Every name an expression mentions

`Expr.constsAll p e`: every name `e` mentions satisfies `p`, its constants, its projections'
structures and the constants its literals stand for (what `Expr.constsResolve` asks stored).
-/

namespace ConLeche

/-- **Every name an expression reads satisfies `p`**: `constsResolve` with a predicate in place of
the lookup (a literal reads its support names, a projection its structure). -/
def Expr.constsAll (p : Name → Prop) : Expr → Prop
  | .bvar _ | .sort _ => True
  | .lit (.natVal _) => p natName ∧ p natZeroName ∧ p natSuccName
  | .lit (.strVal _) =>
    p natName ∧ p natZeroName ∧ p natSuccName ∧ p byteArrayName ∧ p byteArrayMkName ∧
      p arrayName ∧ p arrayMkName ∧ p uint8Name ∧ p uint8OfNatName ∧ p listName ∧
      p listNilName ∧ p listConsName ∧ p stringName ∧ p stringOfByteArrayName
  | .lit (.byteArrayVal _) =>
    p natName ∧ p natZeroName ∧ p natSuccName ∧ p byteArrayName ∧ p byteArrayMkName ∧
      p arrayName ∧ p arrayMkName ∧ p uint8Name ∧ p uint8OfNatName ∧ p listName ∧
      p listNilName ∧ p listConsName
  | .const n _ => p n
  | .fvar _ ty => Expr.constsAll p ty
  | .app f a => Expr.constsAll p f ∧ Expr.constsAll p a
  | .lam ty body | .forallE ty body => Expr.constsAll p ty ∧ Expr.constsAll p body
  | .letE ty val body => Expr.constsAll p ty ∧ Expr.constsAll p val ∧ Expr.constsAll p body
  | .proj s _ e => p s ∧ Expr.constsAll p e

theorem Expr.constsAll_mono {p q : Name → Prop} (h : ∀ n, p n → q n) :
    ∀ {e : Expr}, Expr.constsAll p e → Expr.constsAll q e := by
  intro e
  induction e with
  | bvar _ => exact fun _ => trivial
  | sort _ => exact fun _ => trivial
  | const n _ => exact h n
  | lit l =>
    cases l with
    | natVal _ => exact fun ⟨a, b, c⟩ => ⟨h _ a, h _ b, h _ c⟩
    | strVal _ =>
      exact fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ =>
        ⟨h _ a1, h _ a2, h _ a3, h _ a4, h _ a5, h _ a6, h _ a7, h _ a8, h _ a9, h _ a10,
          h _ a11, h _ a12, h _ a13, h _ a14⟩
    | byteArrayVal _ =>
      exact fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ =>
        ⟨h _ a1, h _ a2, h _ a3, h _ a4, h _ a5, h _ a6, h _ a7, h _ a8, h _ a9, h _ a10,
          h _ a11, h _ a12⟩
  | fvar _ _ ih => exact ih
  | app _ _ ihf iha => exact fun ⟨a, b⟩ => ⟨ihf a, iha b⟩
  | lam _ _ ih1 ih2 => exact fun ⟨a, b⟩ => ⟨ih1 a, ih2 b⟩
  | forallE _ _ ih1 ih2 => exact fun ⟨a, b⟩ => ⟨ih1 a, ih2 b⟩
  | letE _ _ _ ih1 ih2 ih3 => exact fun ⟨a, b, c⟩ => ⟨ih1 a, ih2 b, ih3 c⟩
  | proj _ _ _ ih => exact fun ⟨a, b⟩ => ⟨h _ a, ih b⟩

/-- `constsResolve` is `constsAll` at "stored". -/
theorem Expr.constsResolve_iff (R : Env) :
    ∀ {e : Expr}, e.constsResolve R = true ↔
      Expr.constsAll (fun n => (R.find? n).isSome = true) e := by
  intro e
  induction e with
  | bvar _ => simp [Expr.constsResolve, Expr.constsAll]
  | sort _ => simp [Expr.constsResolve, Expr.constsAll]
  | const n _ => simp [Expr.constsResolve, Expr.constsAll]
  | lit l =>
    cases l <;> simp [Expr.constsResolve, Expr.constsAll, and_assoc,
      strLitStored, byteLitStored, natLitStored]
  | fvar _ _ ih => simp only [Expr.constsResolve, Expr.constsAll]; exact ih
  | app _ _ ihf iha =>
    simp only [Expr.constsResolve, Expr.constsAll, Bool.and_eq_true]; rw [ihf, iha]
  | lam _ _ ih1 ih2 =>
    simp only [Expr.constsResolve, Expr.constsAll, Bool.and_eq_true]; rw [ih1, ih2]
  | forallE _ _ ih1 ih2 =>
    simp only [Expr.constsResolve, Expr.constsAll, Bool.and_eq_true]; rw [ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.constsResolve, Expr.constsAll, Bool.and_eq_true]
    rw [ih1, ih2, ih3, and_assoc]
  | proj _ _ _ ih =>
    simp only [Expr.constsResolve, Expr.constsAll, Bool.and_eq_true]; rw [ih]

theorem Expr.constsAll_and {p q : Name → Prop} :
    ∀ {e : Expr}, Expr.constsAll p e → Expr.constsAll q e → Expr.constsAll (fun n => p n ∧ q n) e := by
  intro e
  induction e with
  | bvar _ => exact fun _ _ => trivial
  | sort _ => exact fun _ _ => trivial
  | const n _ => exact fun a b => ⟨a, b⟩
  | lit l =>
    cases l with
    | natVal _ => exact fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
    | strVal _ =>
      exact fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
          ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ =>
        ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩,
          ⟨a9, b9⟩, ⟨a10, b10⟩, ⟨a11, b11⟩, ⟨a12, b12⟩, ⟨a13, b13⟩, ⟨a14, b14⟩⟩
    | byteArrayVal _ =>
      exact fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
          ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ =>
        ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩,
          ⟨a9, b9⟩, ⟨a10, b10⟩, ⟨a11, b11⟩, ⟨a12, b12⟩⟩
  | fvar _ _ ih => exact ih
  | app _ _ ihf iha => exact fun ⟨a, b⟩ ⟨c, d⟩ => ⟨ihf a c, iha b d⟩
  | lam _ _ ih1 ih2 => exact fun ⟨a, b⟩ ⟨c, d⟩ => ⟨ih1 a c, ih2 b d⟩
  | forallE _ _ ih1 ih2 => exact fun ⟨a, b⟩ ⟨c, d⟩ => ⟨ih1 a c, ih2 b d⟩
  | letE _ _ _ ih1 ih2 ih3 => exact fun ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨ih1 a d, ih2 b e, ih3 c f⟩
  | proj _ _ _ ih => exact fun ⟨a, b⟩ ⟨c, d⟩ => ⟨⟨a, c⟩, ih b d⟩

end ConLeche
