module

public import ConLeche.Semantics.EvalKit
public import ConLeche.SetModel.BasisTypesEq
public import ConLeche.Kernel.Basis.Eq
public import ConLeche.Kernel.Basis.Quot

@[expose] public section

/-!
# The pinned `Eq` and `Quot` types, evaluated (task NOTERM, L4; RECIPE §5.2 (h))

One `eval` lemma per pinned stored type: at any valuation, the stored type evaluates to its
set-level type space (`SetModel/BasisTypesEq.lean`), given what the model holds at the
constants the type mentions — `Eq` as the equation's truth value on its domains (`EqAt`, the
shape of `EqLawS`), `Quot`/`Quot.mk` as their pinned values.  One `WD_*` lemma each grades
the stored type.  They replace the `denote_*_type` readings, the `*_reading_eq`/`*Ty_interp`
identities and the `*Ty_wellDenoted` gradings of `Model/BasisEq` and `Model/BasisQuot`.
-/

namespace ConLeche.Sem
open SetTheory ConLeche.SetModel
open ConLeche (Expr Name Level ConstantInfo BVarIdx push eqName eqReflName quotName quotMkName
  eqA eqReflA eqRecA quotA quotMkA quotLiftA quotIndA quotSoundA)
open ConLeche.BasisDSL (uN vN u1N)

universe w

variable {V : Type w} [SetTheory V]

/-- **`Eq` at level `u` is the equation's truth value** on its domains, with its application
clauses (`EqLawS`'s clause at one level). -/
def EqAt (M : Name → List Nat → V) (u : Nat) : Prop :=
  ∀ (A a b : V), A ∈ˢ (univ u : V) → a ∈ˢ A → b ∈ˢ A →
    appList (M eqName [u]) [A, a, b] = eqv a b ∧ SpineOk (M eqName [u]) [A, a, b]

theorem EqAt.app₃ {M : Name → List Nat → V} {u : Nat} (h : EqAt M u) {A a b : V}
    (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    app (app (app (M eqName [u]) A) a) b = eqv a b :=
  (h A a b hA ha hb).1

/-- The three application clauses of an `Eq` spine. -/
theorem EqAt.applies {M : Name → List Nat → V} {u : Nat} (h : EqAt M u) {A a b : V}
    (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    AppliesTo (M eqName [u]) A ∧ AppliesTo (app (M eqName [u]) A) a ∧
      AppliesTo (app (app (M eqName [u]) A) a) b := by
  obtain ⟨-, h1, h2, h3, -⟩ := h A a b hA ha hb
  exact ⟨h1, h2, h3⟩

/-- The `Eq` block's own leaf satisfies `EqAt`. -/
theorem eqAt_of_val {M : Name → List Nat → V} {u : Nat} (h : M eqName [u] = eqValS V u) :
    EqAt M u := by
  intro A a b hA ha hb
  rw [h]
  exact ⟨eqValS_app₃ V hA ha hb, eqValS_spineOk V hA ha hb⟩

/-- **A graded `Eq` spine**: an application of the stored `Eq` to a type of `Sort u` and two
members is graded and evaluates to their equation's truth value. -/
theorem WD_eqSpine {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
    {l : Level} {A a b : Expr} (h : EqAt M (Level.eval φ l))
    (hA : eval M φ σ ρ A ∈ˢ (univ (Level.eval φ l) : V))
    (ha : eval M φ σ ρ a ∈ˢ eval M φ σ ρ A) (hb : eval M φ σ ρ b ∈ˢ eval M φ σ ρ A)
    (hwA : WellDenoted M φ σ ρ A) (hwa : WellDenoted M φ σ ρ a)
    (hwb : WellDenoted M φ σ ρ b) :
    WellDenoted M φ σ ρ (.app (.app (.app (.const eqName [l]) A) a) b) ∧
      eval M φ σ ρ (.app (.app (.app (.const eqName [l]) A) a) b) =
        eqv (eval M φ σ ρ a) (eval M φ σ ρ b) := by
  obtain ⟨h1, h2, h3⟩ := h.applies hA ha hb
  refine ⟨⟨⟨⟨trivial, hwA, h1⟩, hwa, h2⟩, hwb, h3⟩, ?_⟩
  simp only [eval_app, eval_const, List.map_cons, List.map_nil]
  exact h.app₃ hA ha hb

/-- `WD_eqSpine` at three bound variables. -/
theorem WD_eqSpine_bv {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} {l : Level} {i j k : Nat} (h : EqAt M (Level.eval φ l))
    (hA : ρ i ∈ˢ (univ (Level.eval φ l) : V)) (ha : ρ j ∈ˢ ρ i) (hb : ρ k ∈ˢ ρ i) :
    WellDenoted M φ σ ρ (.app (.app (.app (.const eqName [l]) (.bvar i)) (.bvar j)) (.bvar k)) ∧
      IsTy (eval M φ σ ρ
        (.app (.app (.app (.const eqName [l]) (.bvar i)) (.bvar j)) (.bvar k))) := by
  obtain ⟨hw, he⟩ := WD_eqSpine (σ := σ) (A := .bvar i) (a := .bvar j) (b := .bvar k) h hA ha hb
    trivial trivial trivial
  exact ⟨hw, by rw [he]; exact IsTy_eqv _ _⟩

/-! ## `Eq` -/

theorem eval_eqA_type (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) : eval M φ σ ρ eqA.toConstantVal.type = eqTyV V (φ uN) := by rfl

theorem WD_eqA_type (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) : WellDenotedTy M φ σ ρ eqA.toConstantVal.type :=
  ⟨⟨trivial, IsTy_univ _, fun _ hA => ⟨trivial, IsTy_of_mem_univ hA, fun _ _ =>
    ⟨trivial, IsTy_of_mem_univ hA, fun _ _ => trivial, fun _ _ => IsTy_univ _⟩,
    fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩, IsTy_piV⟩

theorem eval_eqReflA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (h : EqAt M (φ uN)) :
    eval M φ σ ρ eqReflA.toConstantVal.type = eqReflTyV V (φ uN) :=
  piV_congr fun _ hA => piV_congr fun _ ha => h.app₃ hA ha ha

theorem WD_eqReflA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (h : EqAt M (φ uN)) : WellDenotedTy M φ σ ρ eqReflA.toConstantVal.type := by
  refine ⟨⟨trivial, IsTy_univ _, fun A hA => ⟨trivial, IsTy_of_mem_univ hA, fun a ha => ?_,
    fun _ _ => ?_⟩, fun _ _ => IsTy_piV⟩, IsTy_piV⟩
  · exact (WD_eqSpine_bv (ρ := push a (push A ρ)) (l := .param uN) (i := 1) (j := 0) (k := 0)
      h hA ha ha).1
  · rename_i a ha
    exact (WD_eqSpine_bv (ρ := push a (push A ρ)) (l := .param uN) (i := 1) (j := 0) (k := 0)
      (σ := σ) h hA ha ha).2

/-- The `Eq.rec` motive domain at `α`, `a`, evaluated. -/
theorem eval_eqRecMotive {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (h : EqAt M (φ uN)) {A a : V} (hA : A ∈ˢ (univ (φ uN) : V)) (ha : a ∈ˢ A)
    (ρ : BVarIdx → V) :
    eval M φ σ (push a (push A ρ)) ConLeche.eqRecMotive = eqRecMotiveSpace V (φ u1N) A a :=
  piV_congr fun b hb => by
    show piV (app (app (app (M eqName [φ uN]) A) a) b) _ = _
    rw [h.app₃ hA ha hb]
    rfl

theorem eval_eqRecA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (h : EqAt M (φ uN)) (hR : M eqReflName [φ uN] = pt) :
    eval M φ σ ρ eqRecA.toConstantVal.type = eqRecTyV V (φ u1N) (φ uN) := by
  refine piV_congr fun A hA => piV_congr fun a ha => ?_
  show piV (eval M φ σ (push a (push A ρ)) ConLeche.eqRecMotive) _ = _
  rw [eval_eqRecMotive h hA ha]
  refine piV_congr fun mot _ => ?_
  show piV (app (app mot a) (app (app (M eqReflName [φ uN]) A) a)) _ = _
  rw [hR, app_pt, app_pt]
  refine piV_congr fun _ _ => piV_congr fun b hb => ?_
  show piV (app (app (app (M eqName [φ uN]) A) a) b) _ = _
  rw [h.app₃ hA ha hb]
  rfl

theorem WD_eqRecA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (h : EqAt M (φ uN)) (hR : M eqReflName [φ uN] = pt) :
    WellDenotedTy M φ σ ρ eqRecA.toConstantVal.type := by
  refine ⟨⟨trivial, IsTy_univ _, fun A hA => ⟨trivial, IsTy_of_mem_univ hA, fun a ha => ?_,
    fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩, (by rw [eval_eqRecA_type σ ρ h hR]; exact IsTy_piV)⟩
  have hmotE := eval_eqRecMotive (σ := σ) h hA ha ρ
  -- the motive domain
  have hwm : WellDenoted M φ σ (push a (push A ρ)) ConLeche.eqRecMotive :=
    ⟨trivial, IsTy_of_mem_univ hA, fun b hb =>
      have hs := WD_eqSpine_bv (ρ := push b (push a (push A ρ))) (l := .param uN) (i := 2)
        (j := 1) (k := 0) (σ := σ) h hA ha hb
      ⟨hs.1, hs.2, fun _ _ => trivial, fun _ _ => IsTy_univ _⟩,
      fun _ _ => IsTy_piV⟩
  refine ⟨hwm, (by rw [hmotE]; exact IsTy_piV), fun mot hm => ?_, fun _ _ => IsTy_piV⟩
  rw [hmotE] at hm
  have hm' := hm
  unfold eqRecMotiveSpace at hm'
  have hma : AppliesTo mot a := appliesTo_of_mem_piV hm' (IsTy_of_mem_univ hA) ha
  have hR2 : app (app (M eqReflName [φ uN]) A) a = pt := by rw [hR, app_pt, app_pt]
  have hma1 := app_mem_piV hm' ha
  have hmaR : app (app mot a) pt ∈ˢ (univ (φ u1N) : V) := app_mem_piV hma1 (pt_mem_eqv_self a)
  refine ⟨⟨⟨trivial, trivial, hma⟩, ⟨⟨trivial, trivial, (by show AppliesTo (M eqReflName [φ uN]) A; rw [hR]; exact appliesTo_pt _)⟩,
      trivial, (by
        show AppliesTo (app (M eqReflName [φ uN]) A) a; rw [hR, app_pt]; exact appliesTo_pt _)⟩, ?_⟩, ?_, fun r _ => ?_,
      fun _ _ => IsTy_piV⟩
  · show AppliesTo (app mot a) (app (app (M eqReflName [φ uN]) A) a)
    rw [hR2]
    exact appliesTo_of_mem_piV hma1 (IsTy_eqv _ _) (pt_mem_eqv_self a)
  · show IsTy (app (app mot a) (app (app (M eqReflName [φ uN]) A) a))
    rw [hR2]; exact IsTy_of_mem_univ hmaR
  · refine ⟨trivial, IsTy_of_mem_univ hA, fun b hb => ?_, fun _ _ => IsTy_piV⟩
    have hEb : app (app (app (M eqName [φ uN]) A) a) b = eqv a b := h.app₃ hA ha hb
    have hs := WD_eqSpine_bv (ρ := push b (push r (push mot (push a (push A ρ))))) (l := .param uN)
      (i := 4) (j := 3) (k := 0) (σ := σ) h hA ha hb
    refine ⟨hs.1, hs.2, fun t ht => ?_, fun t ht => ?_⟩
    · change t ∈ˢ app (app (app (M eqName [φ uN]) A) a) b at ht
      rw [hEb] at ht
      exact ⟨⟨trivial, trivial, appliesTo_of_mem_piV hm' (IsTy_of_mem_univ hA) hb⟩, trivial,
        appliesTo_of_mem_piV (B := fun _ => (univ (φ u1N) : V)) (app_mem_piV hm' hb)
          (IsTy_eqv _ _) ht⟩
    · change t ∈ˢ app (app (app (M eqName [φ uN]) A) a) b at ht
      rw [hEb] at ht
      exact IsTy_eqRecMotive V hm hb ht

end ConLeche.Sem
