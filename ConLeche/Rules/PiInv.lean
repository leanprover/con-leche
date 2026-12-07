module

public import ConLeche.Rules.Rel
import ConLeche.Rules.Rigid
import ConLeche.Verify.Level

@[expose] public section

/-!
# Two `∀`s definitionally equal: their domains and bodies are (tasks #647, #653)

The inversion of a `DefEq` derivation between two `∀`s (`DefEq.forallE_inv`).  It peels `refl`,
`symm` and `redL` (no reduction fires on a `∀`: `Red.rigid`) down to `forallE`; every other rule
needs a head a `∀` is not (a sort, variable, constant, literal, λ, application or projection), a
proof (a `∀`'s type is a sort, and a sort's type is never `Prop`; `isProofFast` answers "never"
at a `∀`), a structure instance or a unit-like type (a `∀`'s type is a sort, which is neither),
or ends in another comparison of the same two sides (`etaExpand`, whose expansion runs along the
first side's type, a sort, and so has no step; `recEta`, whose expansion of the second side runs
along that side's type, a sort, and so is that side).  The bodies are opened at one variable
whose type is one of the two domains: `symm` swaps the side whose domain `forallE` opens with.
-/

namespace ConLeche.Rules

variable {env : Env}

/-- A sort's successor is never equivalent to `Prop`. -/
theorem Level.isEquiv_succ_zero {u : Level} : Level.isEquiv (.succ u) .zero ≠ some true := by
  intro h
  have := ConLeche.Level.isEquiv_sound h (fun _ => 0)
  simp [ConLeche.Level.eval] at this

/-- A `∀`'s io-inferred type's io-inferred type never reduces to `Prop`. -/
private theorem forallE_not_proof {d : Nat} {A B ta tta : Expr} {u : Level}
    (h₁ : Infer env .io d (.forallE A B) ta) (h₂ : Infer env .io d ta tta)
    (h₃ : Red env d tta (.sort u)) (h₄ : Level.isEquiv u .zero = some true) : False := by
  obtain ⟨v, rfl⟩ := Infer.sort_of_rigid h₁ trivial
  cases h₂
  have := Red.rigid h₃ trivial
  simp only [Expr.sort.injEq] at this
  subst this
  exact Level.isEquiv_succ_zero h₄

/-- A `∀`'s io-inferred type, reduced, is a sort. -/
private theorem forallE_type_red {d : Nat} {A B ta wta : Expr}
    (h₁ : Infer env .io d (.forallE A B) ta) (h₂ : Red env d ta wta) : ∃ v, wta = .sort v := by
  obtain ⟨v, rfl⟩ := Infer.sort_of_rigid h₁ trivial
  exact ⟨v, Red.rigid h₂ trivial⟩

/-- A sort is not unit-like. -/
private theorem unitLike_sort {d : Nat} {v : Level} (h : UnitLike env d (.sort v)) : False := by
  cases h with
  | pi hr => exact nomatch Red.rigid hr trivial
  | struct hr hs =>
    have := Red.rigid hr trivial
    subst this
    simp [unitLikeShape, Expr.getAppFn] at hs

/-- The recursor-η expansion of a rigid side along a sort has no step: it is the side itself. -/
private theorem recEtaTele_sort {d : Nat} {f e : Expr} {v : Level}
    (h : RecEtaTele env d f (.sort v) e) (hf : IsRigid f) : e = f := by
  cases h with
  | done hr _ _ => exact Red.rigid hr hf
  | step hr _ => exact nomatch Red.rigid hr trivial

/-- The inversion's conclusion. -/
def ForallInv (env : Env) (d : Nat) (ty₁ body₁ ty₂ body₂ : Expr) : Prop :=
  DefEq env d ty₁ ty₂ ∧ ∃ T, (T = ty₁ ∨ T = ty₂) ∧
    DefEq env (d + 1) (body₁.instantiate1 (.fvar d T)) (body₂.instantiate1 (.fvar d T))

theorem ForallInv.symm {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr}
    (h : ForallInv env d ty₁ body₁ ty₂ body₂) : ForallInv env d ty₂ body₂ ty₁ body₁ := by
  obtain ⟨h₁, T, hT, h₂⟩ := h
  exact ⟨.symm h₁, T, hT.symm, .symm h₂⟩

/-- The inversion's motive: where both sides are `∀`s, `ForallInv`. -/
def PiPair (env : Env) (d : Nat) : Expr → Expr → Prop
  | .forallE ty₁ body₁, .forallE ty₂ body₂ => ForallInv env d ty₁ body₁ ty₂ body₂
  | _, _ => True

theorem PiPair.symm {d : Nat} {a b : Expr} (h : PiPair env d a b) : PiPair env d b a := by
  cases a <;> cases b <;> first | trivial | exact ForallInv.symm h

mutual

private theorem defEq_piPair : ∀ {d : Nat} {a b : Expr}, DefEq env d a b → PiPair env d a b
  | _, a, _, .refl => by
    cases a <;> first | trivial | exact ⟨.refl, _, .inr rfl, .refl⟩
  | _, _, _, .symm h => (defEq_piPair h).symm
  | _, a, _, .redL hr h =>
    have ih := defEq_piPair h
    by
    cases a <;> first | trivial | skip
    have := Red.rigid hr trivial
    subst this
    exact ih
  | _, _, _, .sort _ => trivial
  | _, _, _, .fvar => trivial
  | _, _, _, .const _ => trivial
  | _, _, _, .natZero => trivial
  | _, _, _, .natSucc _ => trivial
  | _, _, _, .forallE h₁ h₂ => ⟨h₁, _, .inr rfl, h₂⟩
  | _, a, b, .lams h => by
    cases a <;> first | trivial | skip
    cases h
    exact ⟨.refl, _, .inr rfl, .refl⟩
  | _, _, _, .app _ _ => trivial
  | _, _, _, .proj _ => trivial
  | _, _, _, .eta .. => trivial
  | _, a, _, .proofFast hp _ => by
    cases a <;> first | trivial | simp [isProofFast, proofPW, headProofPW, PropWhen.isProp] at hp
  | _, a, _, .proofIrrel h₁ h₂ h₃ h₄ .. => by
    cases a <;> first | trivial | exact (forallE_not_proof h₁ h₂ h₃ h₄).elim
  | _, a, _, .structEta _ _ hfn .. => by
    cases a <;> first | trivial | exact absurd hfn (IsRigid.not_const (e := .forallE _ _) trivial)
  | _, a, _, .unitLike h₁ h₂ _ hu .. => by
    cases a <;> first | trivial | skip
    obtain ⟨v, rfl⟩ := forallE_type_red h₁ h₂
    exact (unitLike_sort hu).elim
  | _, a, _, .etaExpand _ _ h₁ _ _ hx =>
    have ih := defEqExpand_piPair hx
    by
    cases a <;> first | trivial | skip
    obtain ⟨v, rfl⟩ := Infer.sort_of_rigid h₁ trivial
    exact ih rfl
  | _, a, b, .recEta _ h₁ ht h =>
    have ih := defEq_piPair h
    by
    cases a <;> cases b <;> first | trivial | skip
    obtain ⟨v, rfl⟩ := Infer.sort_of_rigid h₁ trivial
    rw [recEtaTele_sort ht trivial] at ih
    exact ih

/-- An expansion along a type that is not a `∀` has no step: it is a comparison of the two
sides. -/
private theorem defEqExpand_piPair : ∀ {d : Nat} {a b T : Expr},
    DefEqExpand env d a b T → T.isForallE = false → PiPair env d a b
  | _, _, _, _, .done h, _ => defEq_piPair h
  | _, _, _, _, .step _, hT => nomatch hT

end

/-- **Two `∀`s definitionally equal**: their domains are, and their bodies are, opened at one
variable typed by one of the two domains. -/
theorem DefEq.forallE_inv {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr}
    (h : DefEq env d (.forallE ty₁ body₁) (.forallE ty₂ body₂)) :
    DefEq env d ty₁ ty₂ ∧ ∃ T, (T = ty₁ ∨ T = ty₂) ∧
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d T)) (body₂.instantiate1 (.fvar d T)) :=
  defEq_piPair h

end ConLeche.Rules
