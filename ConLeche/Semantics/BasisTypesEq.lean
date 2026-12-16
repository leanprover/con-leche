module

public import ConLeche.Semantics.EvalKit
public import ConLeche.SetModel.BasisTypesEq
import ConLeche.Kernel.Basis.Eq
import ConLeche.Kernel.Basis.Quot
public import ConLeche.Semantics.BasisRules

@[expose] public section

/-!
# The pinned `Eq` and `Quot` types, evaluated (task NOTERM, L4; RECIPE §5.2 (h))

One `eval` lemma per pinned stored type: at any valuation, the stored type evaluates to its
set-level type space (`SetModel/BasisTypesEq.lean`), given what the model holds at the
constants the type mentions — `Eq` as the equation's truth value on its domains (`EqAt`, the
shape of `EqLaw`), `Quot`/`Quot.mk` as their pinned values, built at the stored `Quot`'s
construction level (`qcl b`, `b` its form).  One `WD_*` lemma each grades
the stored type.  They replace the `denote_*_type` readings, the `*_reading_eq`/`*Ty_interp`
identities and the `*Ty_wellDenoted` gradings of `Model/BasisEq` and `Model/BasisQuot`.
-/

namespace ConLeche.Sem
open SetTheory ConLeche.SetModel
open ConLeche (Expr Name Level ConstantInfo BVarIdx push eqName eqReflName quotName quotMkName
  eqA eqReflA eqRecA quotAOf quotMkA quotLiftA quotIndA quotSoundAOf quotSortOf)
open ConLeche.BasisDSL (uN vN u1N)
open ConLeche.SetTheory.Tower (FitsS)

universe w

variable {V : Type w} [SetTheory V]

theorem isTy_of_eq {x y : V} (h : x = y) (hy : IsTy y) : IsTy x := h ▸ hy

theorem mem_of_eq {x X Y : V} (h : X = Y) (hx : x ∈ˢ X) : x ∈ˢ Y := h ▸ hx

/-- **`Eq` at level `u` is the equation's truth value** on its domains, with its application
clauses (`EqLaw`'s clause at one level). -/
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
theorem eqAt_of_val {M : Name → List Nat → V} {u : Nat} (h : M eqName [u] = eqVal V u) :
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

/-! ## Level instantiation inside a telescope (general; candidate for `Semantics/EvalTele`) -/

theorem piBody_instLevels (ks : List Name) (us : List Level) :
    ∀ (n : Nat) (e : Expr),
      piBody n (e.instantiateLevelParams ks us) = (piBody n e).instantiateLevelParams ks us
  | 0, _ => rfl
  | n + 1, .forallE A B => by
    simp only [Expr.instantiateLevelParams, piBody]; exact piBody_instLevels ks us n B
  | n + 1, .bvar _ | n + 1, .fvar _ _ | n + 1, .sort _ | n + 1, .const _ _
  | n + 1, .app _ _ | n + 1, .lam _ _ | n + 1, .letE _ _ _ | n + 1, .lit _
  | n + 1, .proj _ _ _ => by simp only [Expr.instantiateLevelParams, piBody]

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
  simp only [eqRecA, ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi, BasisDSL.ap2,
    BasisDSL.ap3, BasisDSL.cnst, BasisDSL.srt, BasisDSL.bv, BasisDSL.u, eval_forallE,
    eval_sort, eval_bvar, Level.eval, push, eqRecTyV]
  refine piV_congr fun A hA => piV_congr fun a ha => ?_
  refine piV_ext (eval_eqRecMotive h hA ha ρ) fun mot _ => ?_
  refine piV_ext (by simp only [eval_app, eval_bvar, eval_const, List.map_cons, List.map_nil,
      Level.eval, push]; rw [show φ BasisDSL.uN = φ uN from rfl, hR, app_pt, app_pt]) fun _ _ => ?_
  refine piV_congr fun b hb => ?_
  refine piV_ext ?_ fun _ _ => by simp only [eval_app, eval_bvar, push]
  simp only [eval_app, eval_bvar, eval_const, List.map_cons, List.map_nil, Level.eval, push]
  exact h.app₃ hA ha hb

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

/-! ### `Eq.rec`'s stored rule -/

theorem WD_eqRecMotive {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (h : EqAt M (φ uN)) {A a : V} (hA : A ∈ˢ (univ (φ uN) : V)) (ha : a ∈ˢ A)
    (ρ : BVarIdx → V) : WellDenoted M φ σ (push a (push A ρ)) ConLeche.eqRecMotive :=
  ⟨trivial, IsTy_of_mem_univ hA, fun b hb =>
    have hs := WD_eqSpine_bv (ρ := push b (push a (push A ρ))) (l := .param uN) (i := 2)
      (j := 1) (k := 0) (σ := σ) h hA ha hb
    ⟨hs.1, hs.2, fun _ _ => trivial, fun _ _ => IsTy_univ _⟩,
    fun _ _ => IsTy_piV⟩

/-- The minor premise's domain `motive a (Eq.refl α a)`, graded and evaluated. -/
theorem WD_eqRecMinor {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (hR : M eqReflName [φ uN] = pt) {A a mot : V} (hA : A ∈ˢ (univ (φ uN) : V)) (ha : a ∈ˢ A)
    (hm : mot ∈ˢ eqRecMotiveSpace V (φ u1N) A a) (ρ : BVarIdx → V) :
    WellDenoted M φ σ (push mot (push a (push A ρ)))
        (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const eqReflName [.param uN]) (.bvar 2))
          (.bvar 1))) ∧
      eval M φ σ (push mot (push a (push A ρ)))
        (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const eqReflName [.param uN]) (.bvar 2))
          (.bvar 1))) = app (app mot a) pt := by
  have hm' := hm
  unfold eqRecMotiveSpace at hm'
  have hma1 := app_mem_piV hm' ha
  have hR2 : app (app (M eqReflName [φ uN]) A) a = pt := by rw [hR, app_pt, app_pt]
  refine ⟨⟨⟨trivial, trivial, appliesTo_of_mem_piV hm' (IsTy_of_mem_univ hA) ha⟩,
    ⟨⟨trivial, trivial, (by show AppliesTo (M eqReflName [φ uN]) A; rw [hR]; exact appliesTo_pt _)⟩,
      trivial, (by
        show AppliesTo (app (M eqReflName [φ uN]) A) a; rw [hR, app_pt]; exact appliesTo_pt _)⟩,
    ?_⟩, ?_⟩
  · show AppliesTo (app mot a) (app (app (M eqReflName [φ uN]) A) a)
    rw [hR2]
    exact appliesTo_of_mem_piV hma1 (IsTy_eqv _ _) (pt_mem_eqv_self a)
  · show app (app mot a) (app (app (M eqReflName [φ uN]) A) a) = _
    rw [hR2]

/-- **`Eq.rec`'s rule's right-hand side, evaluated** (at any valuation). -/
theorem eval_eqRecRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (h : EqAt M (φ uN)) (hR : M eqReflName [φ uN] = pt) :
    eval M φ σ ρ ConLeche.Semantics.eqRecRule.rhs = eqRecRhs V (φ u1N) (φ uN) := by
  simp only [ConLeche.Semantics.eqRecRule, eval_lam, eval_sort, Level.eval, eval_bvar, push,
    eqRecRhs]
  refine lamV_congr fun A hA => lamV_congr fun a ha => ?_
  refine lamV_ext (eval_eqRecMotive h hA ha ρ) fun mot hm => ?_
  exact lamV_ext (WD_eqRecMinor (σ := σ) hR hA ha (mem_of_eq (eval_eqRecMotive h hA ha ρ) hm) ρ).2
    fun _ _ => rfl

theorem WD_eqRecRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (h : EqAt M (φ uN)) (hR : M eqReflName [φ uN] = pt) :
    WellDenoted M φ σ ρ ConLeche.Semantics.eqRecRule.rhs := by
  refine ⟨trivial, IsTy_univ _, fun A hA => ⟨trivial, IsTy_of_mem_univ hA, fun a ha =>
    ⟨WD_eqRecMotive h hA ha ρ, isTy_of_eq (eval_eqRecMotive h hA ha ρ) IsTy_piV,
      fun mot hm => ?_⟩⟩⟩
  replace hm := mem_of_eq (eval_eqRecMotive h hA ha ρ) hm
  have hw := WD_eqRecMinor (σ := σ) hR hA ha hm ρ
  have hm' := hm
  unfold eqRecMotiveSpace at hm'
  have hma1 := app_mem_piV hm' ha
  exact ⟨hw.1, isTy_of_eq hw.2 (IsTy_of_mem_univ (app_mem_piV hma1 (pt_mem_eqv_self a))),
    fun _ _ => trivial⟩

/-- **A fit of `Eq.rec`'s first four binders.** -/
theorem fitsS_eqRec4 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} (h : EqAt M (φ uN)) (hR : M eqReflName [φ uN] = pt) {A a mot r : V} :
    FitsS (evalTele M φ σ 4 ρ eqRecA.toConstantVal.type) [A, a, mot, r] ↔
      A ∈ˢ (univ (φ uN) : V) ∧ a ∈ˢ A ∧ mot ∈ˢ eqRecMotiveSpace V (φ u1N) A a ∧
        r ∈ˢ app (app mot a) pt := by
  constructor
  · rintro ⟨f1, f2, f3, f4, -⟩
    have f3' : mot ∈ˢ eqRecMotiveSpace V (φ u1N) A a := by
      rw [← eval_eqRecMotive (σ := σ) (ρ := ρ) h f1 f2]; exact f3
    refine ⟨f1, f2, f3', ?_⟩
    rw [← (WD_eqRecMinor (σ := σ) hR f1 f2 f3' ρ).2]; exact f4
  · rintro ⟨f1, f2, f3, f4⟩
    refine ⟨f1, f2, ?_, ?_, trivial⟩
    · rw [eval_eqRecMotive (σ := σ) (ρ := ρ) h f1 f2]; exact f3
    · show r ∈ˢ eval M φ σ (push mot (push a (push A ρ)))
        (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const eqReflName [.param uN]) (.bvar 2))
          (.bvar 1)))
      rw [(WD_eqRecMinor (σ := σ) hR f1 f2 f3 ρ).2]; exact f4

/-- **A fit of `Eq.rec`'s six binders.** -/
theorem fitsS_eqRec6 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} (h : EqAt M (φ uN)) (hR : M eqReflName [φ uN] = pt)
    {A a mot r b t : V} :
    FitsS (evalTele M φ σ 6 ρ eqRecA.toConstantVal.type) [A, a, mot, r, b, t] ↔
      (A ∈ˢ (univ (φ uN) : V) ∧ a ∈ˢ A ∧ mot ∈ˢ eqRecMotiveSpace V (φ u1N) A a ∧
        r ∈ˢ app (app mot a) pt) ∧ b ∈ˢ A ∧ t ∈ˢ eqv a b := by
  constructor
  · rintro ⟨f1, f2, f3, f4, f5, f6, -⟩
    refine ⟨(fitsS_eqRec4 (σ := σ) (ρ := ρ) h hR).mp ⟨f1, f2, f3, f4, trivial⟩, f5, ?_⟩
    change t ∈ˢ app (app (app (M eqName [φ uN]) A) a) b at f6
    rwa [h.app₃ f1 f2 f5] at f6
  · rintro ⟨h4, f5, f6⟩
    obtain ⟨f1, f2, f3, f4, -⟩ := (fitsS_eqRec4 (σ := σ) (ρ := ρ) h hR).mpr h4
    refine ⟨f1, f2, f3, f4, f5, ?_, trivial⟩
    show t ∈ˢ app (app (app (M eqName [φ uN]) A) a) b
    rw [h.app₃ f1 f2 f5]; exact f6

/-- The six-binder body of `Eq.rec`'s type: the motive at the index and the major. -/
theorem eval_eqRec_body {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} {A a mot r b t : V} :
    eval M φ σ (pushList [A, a, mot, r, b, t] ρ) (piBody 6 eqRecA.toConstantVal.type) =
      app (app mot b) t := rfl

/-! ## `Quot`

The quotient constants' values build the quotient at the stored `Quot`'s construction level
`qcl lf u`, `lf` the form it is stored in (`quotSortOf`). -/

variable {lf : Bool}

/-- The quotient's result level, evaluated. -/
theorem eval_quotSortOf (φ : Name → Nat) (lf : Bool) :
    Level.eval φ (quotSortOf lf) = qcl lf (φ uN) := by
  cases lf <;> rfl

theorem quotSet_mem_univ_qcl {u : Nat} {A R : V} (hA : A ∈ˢ (univ u : V)) :
    quotSet (qcl lf u) A R ∈ˢ (univ (qcl lf u) : V) :=
  quotSet_mem_univ (univ_mono (le_qcl lf u) _ hA)


/-- **A graded `Quot` spine** over two bound variables. -/
theorem WD_quotSpine_bv {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} {l : Level} {c : Nat} {i j : Nat} (huc : Level.eval φ l ≤ c)
    (hQ : M quotName [Level.eval φ l] = quotV V (Level.eval φ l) c)
    (hA : ρ i ∈ˢ (univ (Level.eval φ l) : V)) (hR : ρ j ∈ˢ relSpace V (ρ i)) :
    WellDenoted M φ σ ρ (.app (.app (.const quotName [l]) (.bvar i)) (.bvar j)) ∧
      eval M φ σ ρ (.app (.app (.const quotName [l]) (.bvar i)) (.bvar j)) =
        quotSet c (ρ i) (ρ j) := by
  have h0 := quotV_mem V huc
  unfold quotTyV at h0
  have h1 := app_mem_piV h0 hA
  refine ⟨⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩, ?_⟩
  · show AppliesTo (M quotName [Level.eval φ l]) (ρ i)
    rw [hQ]; exact appliesTo_of_mem_piV h0 (IsTy_univ _) hA
  · show AppliesTo (app (M quotName [Level.eval φ l]) (ρ i)) (ρ j)
    rw [hQ]; exact appliesTo_of_mem_piV h1 (IsTy_relSpace V _) hR
  · show app (app (M quotName [Level.eval φ l]) (ρ i)) (ρ j) = _
    rw [hQ, quotV_app V hA hR]

/-- **A graded `Quot.mk` spine** over three bound variables. -/
theorem WD_quotMkSpine_bv {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} {l : Level} {c : Nat} {i j k : Nat} (huc : Level.eval φ l ≤ c)
    (hMk : M quotMkName [Level.eval φ l] = quotMkV V (Level.eval φ l) c)
    (hA : ρ i ∈ˢ (univ (Level.eval φ l) : V)) (hR : ρ j ∈ˢ relSpace V (ρ i))
    (ha : ρ k ∈ˢ ρ i) :
    WellDenoted M φ σ ρ
        (.app (.app (.app (.const quotMkName [l]) (.bvar i)) (.bvar j)) (.bvar k)) ∧
      eval M φ σ ρ (.app (.app (.app (.const quotMkName [l]) (.bvar i)) (.bvar j)) (.bvar k)) =
        quotClass c (ρ i) (ρ j) (ρ k) := by
  have h0 := quotMkV_mem V huc
  unfold quotMkTyV at h0
  have h1 := app_mem_piV h0 hA
  have h2 := app_mem_piV h1 hR
  refine ⟨⟨⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩, trivial, ?_⟩, ?_⟩
  · show AppliesTo (M quotMkName [Level.eval φ l]) (ρ i)
    rw [hMk]; exact appliesTo_of_mem_piV h0 (IsTy_univ _) hA
  · show AppliesTo (app (M quotMkName [Level.eval φ l]) (ρ i)) (ρ j)
    rw [hMk]; exact appliesTo_of_mem_piV h1 (IsTy_relSpace V _) hR
  · show AppliesTo (app (app (M quotMkName [Level.eval φ l]) (ρ i)) (ρ j)) (ρ k)
    rw [hMk]; exact appliesTo_of_mem_piV h2 (IsTy_of_mem_univ hA) ha
  · show app (app (app (M quotMkName [Level.eval φ l]) (ρ i)) (ρ j)) (ρ k) = _
    rw [hMk, quotMkV_app V hA hR ha]

/-- The relation slot's grading at `α : Sort u`. -/
theorem WD_quotRel {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
    {A : V} (hA : IsTy A) : WellDenoted M φ σ (push A ρ) ConLeche.quotRel :=
  ⟨trivial, hA, fun _ _ => ⟨trivial, hA, fun _ _ => trivial, fun _ _ => IsTy_univ _⟩,
    fun _ _ => IsTy_piV⟩

theorem eval_quotA_type (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (lf : Bool) :
    eval M φ σ ρ (quotAOf lf).toConstantVal.type = quotTyV V (φ uN) (qcl lf (φ uN)) := by
  cases lf <;> rfl

theorem WD_quotA_type (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (lf : Bool) : WellDenotedTy M φ σ ρ (quotAOf lf).toConstantVal.type := by
  cases lf <;>
  exact ⟨⟨trivial, IsTy_univ _, fun _ hA => ⟨WD_quotRel (IsTy_of_mem_univ hA), IsTy_piV,
    fun _ _ => trivial, fun _ _ => IsTy_univ _⟩, fun _ _ => IsTy_piV⟩, IsTy_piV⟩

theorem eval_quotMkA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) :
    eval M φ σ ρ quotMkA.toConstantVal.type = quotMkTyV V (φ uN) (qcl lf (φ uN)) :=
  piV_congr fun A hA => piV_congr fun R hR => piV_congr fun a _ =>
    (WD_quotSpine_bv (σ := σ) (ρ := push a (push R (push A ρ))) (l := .param uN) (i := 2)
      (j := 1) (le_qcl lf _) hQ hA hR).2

theorem WD_quotMkA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) :
    WellDenotedTy M φ σ ρ quotMkA.toConstantVal.type := by
  refine ⟨⟨trivial, IsTy_univ _, fun A hA => ⟨WD_quotRel (IsTy_of_mem_univ hA), IsTy_piV,
    fun R hR => ⟨trivial, IsTy_of_mem_univ hA, fun a _ => ?_, fun a _ => ?_⟩,
    fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩, IsTy_piV⟩
  all_goals
    have hs := WD_quotSpine_bv (σ := σ) (ρ := push a (push R (push A ρ))) (l := .param uN)
      (i := 2) (j := 1) (le_qcl lf _) hQ hA hR
  · exact hs.1
  · exact isTy_of_eq hs.2 (IsTy_of_mem_univ (quotSet_mem_univ_qcl hA))

/-- `Quot.lift`'s coherence slot at `α r β f`, evaluated. -/
theorem eval_quotLiftH {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (h : EqAt M (φ vN)) {ρ : BVarIdx → V} {A R B f : V} (hB : B ∈ˢ (univ (φ vN) : V))
    (hf : f ∈ˢ piV A fun _ => B) :
    eval M φ σ (push f (push B (push R (push A ρ)))) ConLeche.quotLiftH =
      quotInvSpace V A R f :=
  piV_congr fun _ ha => piV_congr fun _ hb => piV_congr fun _ _ =>
    h.app₃ hB (app_mem_piV hf ha) (app_mem_piV hf hb)

theorem eval_quotLiftA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) (h : EqAt M (φ vN)) :
    eval M φ σ ρ quotLiftA.toConstantVal.type = quotLiftTyV V (φ uN) (φ vN) (qcl lf (φ uN)) := by
  simp only [quotLiftA, ConstantInfo.toConstantVal, ConLeche.quotRel, BasisDSL.piI, BasisDSL.pi,
    BasisDSL.ap2, BasisDSL.cnst, BasisDSL.srt, BasisDSL.bv, BasisDSL.u, BasisDSL.v, eval_forallE,
    eval_sort, Level.eval, eval_bvar, push, quotLiftTyV, relSpace]
  refine piV_congr fun A hA => piV_congr fun R hR => piV_congr fun B hB =>
    piV_congr fun f hf => ?_
  refine piV_ext (eval_quotLiftH (A := A) h hB hf) fun x _ => ?_
  exact piV_ext (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3)
    (ρ := push x (push f (push B (push R (push A ρ))))) (le_qcl lf _) hQ hA hR).2
    fun _ _ => rfl

theorem WD_quotLiftA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) (h : EqAt M (φ vN)) :
    WellDenotedTy M φ σ ρ quotLiftA.toConstantVal.type := by
  refine ⟨⟨trivial, IsTy_univ _, fun A hA => ⟨WD_quotRel (IsTy_of_mem_univ hA), IsTy_piV,
    fun R hR => ⟨trivial, IsTy_univ _, fun B hB => ⟨?_, IsTy_piV, fun f hf => ?_,
      fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩,
    (by rw [eval_quotLiftA_type σ ρ hQ h]; exact IsTy_piV)⟩
  · exact ⟨trivial, IsTy_of_mem_univ hA, fun _ _ => trivial, fun _ _ => IsTy_of_mem_univ hB⟩
  have hHE := eval_quotLiftH (σ := σ) (ρ := ρ) (A := A) (R := R) h hB hf
  have hwH : WellDenoted M φ σ (push f (push B (push R (push A ρ)))) ConLeche.quotLiftH := by
    refine ⟨trivial, IsTy_of_mem_univ hA, fun a ha => ⟨trivial, IsTy_of_mem_univ hA,
      fun b hb => ?_, fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩
    have hR' : R ∈ˢ piV A fun _ => piV A fun _ => (univ 0 : V) := hR
    have hRa := app_mem_piV hR' ha
    have hRab : app (app R a) b ∈ˢ (univ 0 : V) := app_mem_piV hRa hb
    have hfa : AppliesTo f a := appliesTo_of_mem_piV hf (IsTy_of_mem_univ hA) ha
    have hfb : AppliesTo f b := appliesTo_of_mem_piV hf (IsTy_of_mem_univ hA) hb
    refine ⟨⟨⟨trivial, trivial, appliesTo_of_mem_piV hR' (IsTy_of_mem_univ hA) ha⟩, trivial,
      appliesTo_of_mem_piV hRa (IsTy_of_mem_univ hA) hb⟩, IsTy_of_mem_univ hRab,
      fun w _ => ?_, fun w _ => ?_⟩
    · exact (WD_eqSpine (σ := σ) (ρ := push w (push b (push a (push f (push B (push R
        (push A ρ))))))) (l := .param vN) (A := .bvar 4) (a := .app (.bvar 3) (.bvar 2))
        (b := .app (.bvar 3) (.bvar 1)) h hB (app_mem_piV hf ha) (app_mem_piV hf hb) trivial
        ⟨trivial, trivial, hfa⟩ ⟨trivial, trivial, hfb⟩).1
    · exact isTy_of_eq (WD_eqSpine (σ := σ) (ρ := push w (push b (push a (push f (push B
        (push R (push A ρ))))))) (l := .param vN) (A := .bvar 4) (a := .app (.bvar 3) (.bvar 2))
        (b := .app (.bvar 3) (.bvar 1)) h hB (app_mem_piV hf ha) (app_mem_piV hf hb) trivial
        ⟨trivial, trivial, hfa⟩ ⟨trivial, trivial, hfb⟩).2 (IsTy_eqv _ _)
  refine ⟨hwH, (isTy_of_eq hHE IsTy_piV), fun x _ => ?_, fun _ _ => IsTy_piV⟩
  have hs := WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3)
    (ρ := push x (push f (push B (push R (push A ρ))))) (le_qcl lf _) hQ hA hR
  exact ⟨hs.1, isTy_of_eq hs.2 (IsTy_of_mem_univ (quotSet_mem_univ_qcl hA)),
    fun _ _ => trivial, fun _ _ => IsTy_of_mem_univ hB⟩

/-- `Quot.ind`'s motive slot at `α r`, evaluated. -/
theorem eval_quotIndMotive {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) {ρ : BVarIdx → V} {A R : V}
    (hA : A ∈ˢ (univ (φ uN) : V)) (hR : R ∈ˢ relSpace V A) :
    eval M φ σ (push R (push A ρ)) ConLeche.quotIndMotive = quotIndMotiveSpace V (qcl lf (φ uN)) A R := by
  show piV (eval M φ σ (push R (push A ρ))
    (.app (.app (.const quotName [.param uN]) (.bvar 1)) (.bvar 0))) _ = _
  rw [(WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 1) (j := 0) (ρ := push R (push A ρ))
    (le_qcl lf _) hQ hA hR).2]
  rfl

/-- `Quot.ind`'s minor slot at `α r β`, evaluated. -/
theorem eval_quotIndMk {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) {ρ : BVarIdx → V} {A R β : V}
    (hA : A ∈ˢ (univ (φ uN) : V)) (hR : R ∈ˢ relSpace V A) :
    eval M φ σ (push β (push R (push A ρ))) ConLeche.quotIndMk =
      piV A fun a => app β (quotClass (qcl lf (φ uN)) A R a) :=
  piV_congr fun a ha => by
    show app β (eval M φ σ (push a (push β (push R (push A ρ))))
      (.app (.app (.app (.const quotMkName [.param uN]) (.bvar 3)) (.bvar 2)) (.bvar 0))) = _
    rw [(WD_quotMkSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2) (k := 0)
      (ρ := push a (push β (push R (push A ρ)))) (le_qcl lf _) hMk hA hR ha).2]
    rfl

theorem eval_quotIndA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) :
    eval M φ σ ρ quotIndA.toConstantVal.type = quotIndTyV V (φ uN) (qcl lf (φ uN)) := by
  simp only [quotIndA, ConstantInfo.toConstantVal, ConLeche.quotRel, BasisDSL.piI, BasisDSL.pi,
    BasisDSL.ap2, BasisDSL.cnst, BasisDSL.srt, BasisDSL.bv, BasisDSL.u, eval_forallE, eval_sort,
    Level.eval, quotIndTyV, relSpace]
  refine piV_congr fun A hA => piV_congr fun R hR => ?_
  refine piV_ext (eval_quotIndMotive hQ hA hR) fun β _ => ?_
  refine piV_ext (eval_quotIndMk hMk hA hR) fun mi _ => ?_
  exact piV_ext (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2)
    (ρ := push mi (push β (push R (push A ρ)))) (le_qcl lf _) hQ hA hR).2
    fun _ _ => by simp only [eval_app, eval_bvar, push]

theorem WD_quotIndA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) :
    WellDenotedTy M φ σ ρ quotIndA.toConstantVal.type := by
  refine ⟨⟨trivial, IsTy_univ _, fun A hA => ⟨WD_quotRel (IsTy_of_mem_univ hA), IsTy_piV,
    fun R hR => ?_, fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩,
    (by rw [eval_quotIndA_type σ ρ hQ hMk]; exact IsTy_piV)⟩
  have hmE := eval_quotIndMotive (σ := σ) (ρ := ρ) hQ hA hR
  have hsQ := WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 1) (j := 0)
    (ρ := push R (push A ρ)) (le_qcl lf _) hQ hA hR
  have hwm : WellDenoted M φ σ (push R (push A ρ)) ConLeche.quotIndMotive :=
    ⟨hsQ.1, isTy_of_eq hsQ.2 (IsTy_of_mem_univ (quotSet_mem_univ_qcl hA)),
      fun _ _ => trivial, fun _ _ => IsTy_univ _⟩
  refine ⟨hwm, (isTy_of_eq hmE IsTy_piV), fun β hβ => ?_, fun _ _ => IsTy_piV⟩
  rw [hmE] at hβ
  have hβ' : β ∈ˢ piV (quotSet (qcl lf (φ uN)) A R) fun _ => (univ 0 : V) := hβ
  have hiE := eval_quotIndMk (σ := σ) (ρ := ρ) (β := β) hMk hA hR
  have hwi : WellDenoted M φ σ (push β (push R (push A ρ))) ConLeche.quotIndMk := by
    refine ⟨trivial, IsTy_of_mem_univ hA, fun a ha => ?_, fun a ha => ?_⟩
    all_goals
      have hs := WD_quotMkSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2) (k := 0)
        (ρ := push a (push β (push R (push A ρ)))) (le_qcl lf _) hMk hA hR ha
      have hc : quotClass (qcl lf (φ uN)) A R a ∈ˢ quotSet (qcl lf (φ uN)) A R := quotClass_mem ha
    · refine ⟨trivial, hs.1, ?_⟩
      show AppliesTo β (eval M φ σ (push a (push β (push R (push A ρ))))
        (.app (.app (.app (.const quotMkName [.param uN]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
      rw [hs.2]; exact appliesTo_of_mem_piV hβ' (IsTy_of_mem_univ (quotSet_mem_univ_qcl hA)) hc
    · show IsTy (app β (eval M φ σ (push a (push β (push R (push A ρ))))
        (.app (.app (.app (.const quotMkName [.param uN]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
      rw [hs.2]; exact IsTy_of_mem_univ (app_mem_piV hβ' hc)
  refine ⟨hwi, (isTy_of_eq hiE IsTy_piV), fun mi _ => ?_, fun _ _ => IsTy_piV⟩
  have hs := WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2)
    (ρ := push mi (push β (push R (push A ρ)))) (le_qcl lf _) hQ hA hR
  refine ⟨hs.1, isTy_of_eq hs.2 (IsTy_of_mem_univ (quotSet_mem_univ_qcl hA)),
    fun q hq => ?_, fun q hq => ?_⟩
  all_goals
    change q ∈ˢ eval M φ σ (push mi (push β (push R (push A ρ))))
      (.app (.app (.const quotName [.param uN]) (.bvar 3)) (.bvar 2)) at hq
    rw [hs.2] at hq
  · exact ⟨trivial, trivial, appliesTo_of_mem_piV hβ' (IsTy_of_mem_univ (quotSet_mem_univ_qcl hA)) hq⟩
  · exact IsTy_of_mem_univ (app_mem_piV hβ' hq)

theorem eval_quotSoundA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) (h : EqAt M (qcl lf (φ uN))) :
    eval M φ σ ρ (quotSoundAOf lf).toConstantVal.type = quotSoundTyV V (φ uN) (qcl lf (φ uN)) :=
  piV_congr fun A hA => piV_congr fun R hR => piV_congr fun a ha => piV_congr fun b hb =>
    piV_congr fun w _ => by
      let ρ' := push w (push b (push a (push R (push A ρ))))
      show app (app (app (M eqName [Level.eval φ (quotSortOf lf)]) (eval M φ σ ρ'
          (.app (.app (.const quotName [.param uN]) (.bvar 4)) (.bvar 3))))
        (eval M φ σ ρ'
          (.app (.app (.app (.const quotMkName [.param uN]) (.bvar 4)) (.bvar 3)) (.bvar 2))))
        (eval M φ σ ρ'
          (.app (.app (.app (.const quotMkName [.param uN]) (.bvar 4)) (.bvar 3)) (.bvar 1))) = _
      rw [(WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3) (ρ := ρ') (le_qcl lf _) hQ hA hR).2,
        (WD_quotMkSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3) (k := 2) (ρ := ρ') (le_qcl lf _) hMk hA
          hR ha).2,
        (WD_quotMkSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3) (k := 1) (ρ := ρ') (le_qcl lf _) hMk hA
          hR hb).2]
      rw [eval_quotSortOf]
      exact h.app₃ (quotSet_mem_univ_qcl hA) (quotClass_mem ha) (quotClass_mem hb)

theorem WD_quotSoundA_type {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    (ρ : BVarIdx → V) (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) (h : EqAt M (qcl lf (φ uN))) :
    WellDenotedTy M φ σ ρ (quotSoundAOf lf).toConstantVal.type := by
  refine ⟨⟨trivial, IsTy_univ _, fun A hA => ⟨WD_quotRel (IsTy_of_mem_univ hA), IsTy_piV,
    fun R hR => ⟨trivial, IsTy_of_mem_univ hA, fun a ha => ⟨trivial, IsTy_of_mem_univ hA,
      fun b hb => ?_, fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩, fun _ _ => IsTy_piV⟩,
    fun _ _ => IsTy_piV⟩, (by rw [eval_quotSoundA_type σ ρ hQ hMk h]; exact IsTy_piV)⟩
  have hR' : R ∈ˢ piV A fun _ => piV A fun _ => (univ 0 : V) := hR
  have hRa := app_mem_piV hR' ha
  have hRab : app (app R a) b ∈ˢ (univ 0 : V) := app_mem_piV hRa hb
  refine ⟨⟨⟨trivial, trivial, appliesTo_of_mem_piV hR' (IsTy_of_mem_univ hA) ha⟩, trivial,
    appliesTo_of_mem_piV hRa (IsTy_of_mem_univ hA) hb⟩, IsTy_of_mem_univ hRab,
    fun w _ => ?_, fun w _ => ?_⟩
  all_goals
    have hsQ := WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3)
      (ρ := push w (push b (push a (push R (push A ρ))))) (le_qcl lf _) hQ hA hR
    have hsa := WD_quotMkSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3) (k := 2)
      (ρ := push w (push b (push a (push R (push A ρ))))) (le_qcl lf _) hMk hA hR ha
    have hsb := WD_quotMkSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3) (k := 1)
      (ρ := push w (push b (push a (push R (push A ρ))))) (le_qcl lf _) hMk hA hR hb
    have hE := WD_eqSpine (σ := σ) (l := quotSortOf lf) (by rw [eval_quotSortOf]; exact h)
      (by rw [hsQ.2, eval_quotSortOf]; exact quotSet_mem_univ_qcl hA)
      (by rw [hsQ.2, hsa.2]; exact quotClass_mem ha) (by rw [hsQ.2, hsb.2]; exact quotClass_mem hb)
      hsQ.1 hsa.1 hsb.1
  · exact hE.1
  · exact isTy_of_eq hE.2 (IsTy_eqv _ _)

end ConLeche.Sem
