module

public import ConLeche.Model.Capstone

public section

/-!
# Every proof is the point (task NOTERM, L6c)

The invariant behind agreement by proof irrelevance (`ConLeche.Modular.Agree.proof`,
`Agree.thm`; the old `Modular.ProofLeaves`, on values): a stored theorem's type is a truth value
at every level values of its arity (`SemPropType`), and a stored definition, theorem or axiom
whose type is one is the point at EVERY level values.  The first half is the theorem record's
check (`semPropTypeS_of_prop`); the second holds of the leaves the fold chooses: a theorem's and
an axiom's are the point where the type is a truth value (`harvestThm`, `axiomLeaf`), and a
definition's or opaque constant's is its value's value, read positionally, so off its arity it is
its value at the arity's values (`valueLeafS_arity`).

Off its arity a constant's value is junk the laws do not read, but two copies of one name in two
modules must agree as functions of the level values (the modular theorem's family); hence "at
every level values".  The invariant is a property of the values at the stored names, so it
carries along every agreement that keeps the stored constants (`ProofLeaves.step`).
-/

namespace ConLeche.Model

variable {lim : Nat}
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **Every proof is the point**, at the names satisfying `P` (see the module docstring). -/
structure ProofLeavesOn (P : Name → Prop) (env : Env) (M : Name → List Nat → V) : Prop where
  /-- a stored theorem's type is a truth value -/
  thm : ∀ n cv, P n → env.find? n = some (.thmInfo cv) → SemPropType M cv.levelParams cv.type
  /-- a stored definition, theorem or axiom whose type is a truth value is the point -/
  prf : ∀ n ci, P n → env.find? n = some ci → ci.isStmtKind = true →
    SemPropType M ci.toConstantVal.levelParams ci.toConstantVal.type → M n = fun _ => pt

/-- **Every proof is the point**, at every stored name. -/
abbrev ProofLeaves (env : Env) (M : Name → List Nat → V) : Prop :=
  ProofLeavesOn (fun _ => True) env M

theorem ProofLeaves.empty (M : Name → List Nat → V) : ProofLeaves Env.empty M where
  thm n _ _ h := by rw [show Env.empty.find? n = none from rfl] at h; exact nomatch h
  prf n _ _ h := by rw [show Env.empty.find? n = none from rfl] at h; exact nomatch h

/-- **A truth-value type reads alike** in two models agreeing where it resolves. -/
theorem semPropTypeS_congr {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {ty : Expr} (hr : ty.constsResolve env = true) (ps : List Name) :
    SemPropType M ps ty ↔ SemPropType M' ps ty := by
  unfold SemPropType
  exact forall_congr' fun vals => by rw [eval_congr_M hM ρ₀ hr]

/-- **A step keeps every proof the point**: the earlier names keep their constants and values,
and the new ones are the step's. -/
theorem ProofLeaves.step {env env₂ : Env} {M M' : Name → List Nat → V}
    (h : ProofLeaves env M) (hwf : ConLeche.EnvWF env)
    (hext : ∀ n ci, env.find? n = some ci → env₂.find? n = some ci) (hM : AgreeOn env M M')
    (hnew : ProofLeavesOn (fun n => env.find? n = none) env₂ M') : ProofLeaves env₂ M' := by
  have hold : ∀ {n ci ci'}, env.find? n = some ci → env₂.find? n = some ci' → ci' = ci ∧
      ci.toConstantVal.type.constsResolve env = true := fun hf hf₂ => by
    rw [hext _ _ hf] at hf₂
    exact ⟨(Option.some.inj hf₂).symm, (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1⟩
  refine ⟨fun n cv _ hf => ?_, fun n ci _ hf hk hs => ?_⟩
  · cases hn : env.find? n with
    | none => exact hnew.thm n cv hn hf
    | some ci =>
      obtain ⟨rfl, hr⟩ := hold hn hf
      exact (semPropTypeS_congr hM hr _).mp (h.thm n cv trivial hn)
  · cases hn : env.find? n with
    | none => exact hnew.prf n ci hn hf hk hs
    | some ci₀ =>
      obtain ⟨rfl, hr⟩ := hold hn hf
      have hns : (env.find? n).isSome = true := by rw [hn]; rfl
      rw [← hM n hns]
      exact h.prf n _ trivial hn hk ((semPropTypeS_congr hM hr _).mpr hs)

/-- **Every proof is the point in every model agreeing on the stored names.** -/
theorem ProofLeaves.agree {env : Env} {M M' : Name → List Nat → V} (h : ProofLeaves env M)
    (hwf : ConLeche.EnvWF env) (hM : AgreeOn env M M') : ProofLeaves env M' :=
  h.step hwf (fun _ _ hf => hf) hM
    { thm := fun n _ hn hf => by rw [hn] at hf; exact nomatch hf
      prf := fun n _ hn hf => by rw [hn] at hf; exact nomatch hf }

/-- **The checker's prop test, on values**: at a model valued as the base off the stored names
(so that the claims hold, `checkSound`), a closed type the checker infers to be a proposition is a
truth value at every level assignment. -/
theorem semPropTypeS_of_prop {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    {ty : Expr} (hf : ty.hasFvar = false) (hb : ty.looseBVarsBounded 0 = true)
    (hrun : ConLeche.Semantics.PropTypeRun lim env ty) (ps : List Name) :
    SemPropType m.M ps ty := by
  obtain ⟨stype, u, hst, hens, hiso⟩ := hrun
  intro vals _
  have hT := sortRow (harvestClaims (lim := lim) m hoff (Level.assign ps vals)) m.wf hst hens hf hb
  rw [ConLeche.Level.isEquiv_sound hiso, show Level.eval _ Level.zero = 0 from rfl,
    univ_zero] at hT
  exact hT.2

/-- **The prop test at any model**: re-valued off the stored names, the model reads a type that
resolves alike. -/
theorem semPropTypeS_of_prop' {env : Env} (m : EnvModel V env)
    {ty : Expr} (hf : ty.hasFvar = false) (hb : ty.looseBVarsBounded 0 = true)
    (hr : ty.constsResolve env = true)
    (hrun : ConLeche.Semantics.PropTypeRun lim env ty) (ps : List Name) :
    SemPropType m.M ps ty :=
  (semPropTypeS_congr m.normalize_agree hr ps).mpr
    (semPropTypeS_of_prop m.normalize m.normalize_offBase hf hb hrun ps)

/-- **A value read positionally, off its arity**: at any level values it is its value at the
values the assignment gives its own parameters (the value's parameters are among them). -/
theorem valueLeafS_arity {M : Name → List Nat → V} {ps : List Name} {value : Expr}
    (hp : value.allLevelParamsDefined ps = true) (vals : List Nat) :
    valueLeaf M ps value vals = valueLeaf M ps value (ps.map (Level.assign ps vals)) := by
  unfold valueLeaf
  exact eval_congr_φ (fun p hp' => (assign_map_self (Level.assign ps vals) ps p hp').symm) ρ₀ hp

/-- **A value whose type is a truth value is the point at every level values.** -/
theorem valueLeafS_pt_all {M : Name → List Nat → V} {ps : List Name} {value : Expr}
    (hp : value.allLevelParamsDefined ps = true)
    (hpt : ∀ vals : List Nat, vals.length = ps.length → valueLeaf M ps value vals = pt) :
    valueLeaf M ps value = fun _ => pt := by
  funext vals
  rw [valueLeafS_arity hp vals]
  exact hpt _ (by simp)

end ConLeche.Model
