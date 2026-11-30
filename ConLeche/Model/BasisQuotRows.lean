module

public import ConLeche.Model.BasisEq
import ConLeche.Verify.PropWhen

public section

/-!
# The `Quot` recursors' rule laws on values (task NOTERM, L4)

`Model/BasisQuot.lean`'s `quotIndLaw`/`quotIndExtra`/`quotIndFit` and
`quotLiftLaw`/`quotLiftExtra`/`quotLiftFit` on values.  Both rules fire `Quot.mk` (a `.levels`
rule, not K), whose family `Quot.{u} α r : Sort u` is `Prop` exactly at `u = 0`:

* the case split's (S) and (P) read the major's domain, the quotient at the recursor's level and
  parameters (`strict_quotSet` above `Prop`; at `Prop` the class is the point);
* (T) re-expresses a fired class at the recursor's parameters
  (`quotClass_of_mem_quotSet_pos`), (U) is the trivial index pin (no indices);
* the forward typing's major is the class of the field, its motive at it a proposition
  (`Quot.ind`) or the codomain (`Quot.lift`);
* the fired equality is `pt = pt` for `Quot.ind` (every member of a proposition is the point)
  and `f a = f a` for `Quot.lift` (`quotLiftV`'s representative, `app_eq_of_quotClass_eq`).

The stored `Quot` and `Quot.mk` are read at whatever names they are stored at
(`quotA.atLps [q]`, `quotMkA.atLps [x]`), their values off `basis_pinned`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule eqName quotName quotMkName
  quotLiftName quotIndName quotAOf quotMkA quotLiftA quotIndA ρ₀ σ₀ pinnedInfo)
open ConLeche.BasisDSL (uN vN)
open ConLeche.Semantics (quotIndRule quotLiftRule)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env} {lf : Bool}

/-! ## Small kit -/

theorem appList_pt' : ∀ xs : List V, appList (pt : V) xs = pt
  | [] => rfl
  | x :: xs => by rw [appList_cons, app_pt]; exact appList_pt' xs

theorem spineOk_pt : ∀ xs : List V, SpineOk (pt : V) xs
  | [] => trivial
  | x :: xs => ⟨appliesTo_pt x, by rw [app_pt]; exact spineOk_pt xs⟩

theorem substFn_one' (φ : Name → Nat) (x : Name) (l : Level) :
    Level.substFn φ [x] [l] x = l.eval φ := by
  simp [Level.substFn]

/-- A stored `Quot` is a copy of its pin in one of its forms, at one parameter. -/
theorem quotStored {M : Name → List Nat → V} (hB : BasisPinned env M)
    (h : (env.find? quotName).isSome = true) :
    ∃ lf q, env.find? quotName = some ((quotAOf lf).atLps [q]) := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨lf, ⟨he, -, hl⟩, -⟩ := hB quotName ci hf (by decide)
  have hl' : ci.toConstantVal.levelParams.length = 1 := by rw [hl]; cases lf <;> rfl
  match hq : ci.toConstantVal.levelParams, hl' with
  | [q], _ =>
    refine ⟨lf, q, ?_⟩
    rw [hf, he, hq]
    cases lf <;> rfl

/-- A stored `Quot.mk` is a copy of its pin, at one parameter. -/
theorem quotMkStored {M : Name → List Nat → V} (hB : BasisPinned env M)
    (h : (env.find? quotMkName).isSome = true) :
    ∃ x, env.find? quotMkName = some (quotMkA.atLps [x]) := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨he, -, hl⟩ := hB.copy hf (by decide) (by decide) (by decide)
  have hl' : ci.toConstantVal.levelParams.length = 1 := hl
  match hq : ci.toConstantVal.levelParams, hl' with
  | [q], _ =>
    refine ⟨q, ?_⟩
    rw [hf, he, hq]
    rfl

/-! ## The fits -/

/-- **A fit of `Quot.mk`'s three binders.** -/
theorem fitsS_quotMk3 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} {A R a : V} :
    FitsS (evalTele M φ σ 3 ρ quotMkA.toConstantVal.type) [A, R, a] ↔
      A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ a ∈ˢ A := by
  constructor
  · rintro ⟨f1, f2, f3, -⟩
    exact ⟨f1, f2, f3⟩
  · rintro ⟨f1, f2, f3⟩
    exact ⟨f1, f2, f3, trivial⟩

theorem fitsS_quotMk2 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} {A R : V} :
    FitsS (evalTele M φ σ 2 ρ quotMkA.toConstantVal.type) [A, R] ↔
      A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A := by
  constructor
  · rintro ⟨f1, f2, -⟩
    exact ⟨f1, f2⟩
  · rintro ⟨f1, f2⟩
    exact ⟨f1, f2, trivial⟩

/-- A copy of `Quot.mk` at the names `[x]`, instantiated at `[l]`: its telescope is the pin's at
the level `l`. -/
theorem evalTele_quotMkCopy {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (x : Name) (l : Level) (n : Nat) :
    evalTele M φ σ n ρ ((quotMkA.atLps [x]).toConstantVal.type.instantiateLevelParams
        (quotMkA.atLps [x]).toConstantVal.levelParams [l]) =
      evalTele M (Level.substFn (Level.substFn φ [x] [l]) [uN] [.param x]) σ n ρ
        quotMkA.toConstantVal.type := by
  rw [evalTele_instLevels]
  exact evalTele_instLevels _ _ n _ ρ

theorem quotMkCopy_lev (φ : Name → Nat) (x : Name) (l : Level) :
    Level.substFn (Level.substFn φ [x] [l]) [uN] [.param x] uN = l.eval φ := by
  simp [Level.substFn, Level.eval]

/-- **A fit of a stored `Quot.mk`'s three binders**, at its level `l`. -/
theorem fitsS_quotMkCopy3 {M : Name → List Nat → V} {φ : Name → Nat} (x : Name) (l : Level) {A R a : V} :
    FitsS (teleS M φ 3 ((quotMkA.atLps [x]).toConstantVal.type.instantiateLevelParams
        (quotMkA.atLps [x]).toConstantVal.levelParams [l])) [A, R, a] ↔
      A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧ a ∈ˢ A := by
  show FitsS (evalTele M φ σ₀ 3 ρ₀ _) _ ↔ _
  rw [evalTele_quotMkCopy, fitsS_quotMk3, quotMkCopy_lev]

theorem fitsS_quotMkCopy2 {M : Name → List Nat → V} {φ : Name → Nat}
    (x : Name) (l : Level) {A R : V} :
    FitsS (teleS M φ 2 ((quotMkA.atLps [x]).toConstantVal.type.instantiateLevelParams
        (quotMkA.atLps [x]).toConstantVal.levelParams [l])) [A, R] ↔
      A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A := by
  show FitsS (evalTele M φ σ₀ 2 ρ₀ _) _ ↔ _
  rw [evalTele_quotMkCopy, fitsS_quotMk2, quotMkCopy_lev]

/-- **A fit of `Quot.ind`'s first four binders.** -/
theorem fitsS_quotInd4 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) {A R β mk : V} :
    FitsS (evalTele M φ σ 4 ρ quotIndA.toConstantVal.type) [A, R, β, mk] ↔
      A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ β ∈ˢ quotIndMotiveSpace V (qcl lf (φ uN)) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (qcl lf (φ uN)) A R a) := by
  constructor
  · rintro ⟨f1, f2, f3, f4, -⟩
    refine ⟨f1, f2, ?_, ?_⟩
    · rw [← eval_quotIndMotive (σ := σ) (ρ := ρ) hQ f1 f2]; exact f3
    · rw [← eval_quotIndMk (σ := σ) (ρ := ρ) (β := β) hMk f1 f2]; exact f4
  · rintro ⟨f1, f2, f3, f4⟩
    refine ⟨f1, f2, ?_, ?_, trivial⟩
    · show β ∈ˢ eval M φ σ (push R (push A ρ)) ConLeche.quotIndMotive
      rw [eval_quotIndMotive hQ f1 f2]; exact f3
    · show mk ∈ˢ eval M φ σ (push β (push R (push A ρ))) ConLeche.quotIndMk
      rw [eval_quotIndMk hMk f1 f2]; exact f4

/-- **A fit of `Quot.ind`'s five binders**: the major lies in the quotient. -/
theorem fitsS_quotInd5 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) {A R β mk q : V} :
    FitsS (evalTele M φ σ 5 ρ quotIndA.toConstantVal.type) [A, R, β, mk, q] ↔
      (A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ β ∈ˢ quotIndMotiveSpace V (qcl lf (φ uN)) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (qcl lf (φ uN)) A R a)) ∧ q ∈ˢ quotSet (qcl lf (φ uN)) A R := by
  constructor
  · rintro ⟨f1, f2, f3, f4, f5, -⟩
    refine ⟨(fitsS_quotInd4 (σ := σ) (ρ := ρ) hQ hMk).mp ⟨f1, f2, f3, f4, trivial⟩, ?_⟩
    exact mem_of_eq (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2)
      (ρ := push mk (push β (push R (push A ρ)))) (le_qcl lf _) hQ f1 f2).2 f5
  · rintro ⟨h4, f5⟩
    obtain ⟨f1, f2, f3, f4, -⟩ := (fitsS_quotInd4 (σ := σ) (ρ := ρ) hQ hMk).mpr h4
    refine ⟨f1, f2, f3, f4, ?_, trivial⟩
    exact mem_of_eq (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2)
      (ρ := push mk (push β (push R (push A ρ)))) (le_qcl lf _) hQ f1 f2).2.symm f5

/-! ## The case split's facts at `Quot.mk` -/

/-- The family a stored constructor concludes in is stored there. -/
theorem ctorTypeFamilyS_find {f : Name → Option ConstantInfo} {cvj cvT : ConstantVal}
    {caps : ConLeche.IndCaps} (h : ctorTypeFamily f cvj = some (cvT, caps)) :
    ∃ T us, cvj.type.piResult.getAppFn = .const T us ∧ f T = some (.indInfo cvT caps) := by
  unfold ctorTypeFamily ConLeche.ctorFamily at h
  split at h
  · next T us hh =>
    split at h
    · next hf =>
      cases Option.some.inj h
      exact ⟨T, us, hh, hf⟩
    · exact nomatch h
  · exact nomatch h

/-- **The ι case split at `Quot.mk`**: the quotient is not a proposition (in the lifted form never;
in the released one the stored `Quot`'s zero-ness datum is its level's). -/
theorem quotMk_neverProp {M : Name → List Nat → V} {q x : Name}
    (hQ : env.find? quotName = some ((quotAOf lf).atLps [q])) {usj : List Level} {φ : Name → Nat}
    (h : FamNZ env M φ (quotMkA.atLps [x]).toConstantVal usj) :
    qcl lf (Level.substFn φ [x] usj x) ≠ 0 := by
  cases lf
  case true => exact qcl_true_ne_zero _
  show Level.substFn φ [x] usj x ≠ 0
  obtain ⟨cvT, caps, hq, hlp, hz⟩ : ∃ cvT caps,
      (quotAOf false).atLps [q] = .indInfo cvT caps ∧ cvT.levelParams = [q] ∧
        ConLeche.formerZ cvT = .ifAllZero [q] := ⟨_, _, rfl, rfl, rfl⟩
  have hfn : ((quotMkA.atLps [x]).toConstantVal.type.piResult).getAppFn
      = .const quotName [.param x] := by rfl
  rw [hq] at hQ
  obtain ⟨cvT', caps', hfam, hl, hc⟩ := h
  obtain ⟨T, us', hhead, hfT⟩ := ctorTypeFamilyS_find hfam
  rw [hfn] at hhead
  obtain ⟨rfl, -⟩ := Expr.const.inj hhead
  rw [hQ] at hfT
  obtain ⟨rfl, rfl⟩ : cvT = cvT' ∧ caps = caps' := by
    injection hfT with h'; injection h' with a b; exact ⟨a, b⟩
  have hnv : ConLeche.formerNeverZero cvT usj = true := by
    refine hc.resolve_right fun ⟨hn, _⟩ => ?_
    cases hq
    rcases hn with hn | hn
    · exact nomatch hn
    · exact nomatch hn
  have hlen : ([q] : List Name).length = usj.length := by
    rw [hlp] at hl
    simpa using hl
  unfold ConLeche.formerNeverZero at hnv
  rw [hlp, hz] at hnv
  have hh : (Level.substPW [q] usj (ConLeche.PropWhen.ifAllZero [q])).holds φ = false := by
    generalize Level.substPW [q] usj (ConLeche.PropWhen.ifAllZero [q]) = pw at hnv ⊢
    cases pw with
    | never => rfl
    | ifAllZero ps => exact nomatch hnv
  rw [ConLeche.Level.holds_substPW] at hh
  match usj, hlen with
  | [l], _ =>
    intro h0
    have h0' : Level.substFn φ [q] [l] q = 0 := by
      rw [substFn_one']; rw [substFn_one'] at h0; exact h0
    simp [h0'] at hh

/-- `Quot.mk` at `Prop` is the point. -/
theorem quotMkV_zero : quotMkV V 0 0 = pt :=
  lamV_eq_pt fun _ hA => lamV_eq_pt fun _ _ => lamV_eq_pt fun _ ha =>
    mem_univ_zero (quotSet_mem_univ hA) (quotClass_mem ha)

/-- **(T) at `Quot.mk`**: a fired class at the constructor's level `u'`, not the point, lying in
the quotient at the recursor's level `u ≠ 0` and parameters, is the class there of its
representative. -/
theorem quotRuleT_of {u u' : Nat} (hu : u ≠ 0) {A R y1 y2 y3 : V}
    (g1 : y1 ∈ˢ (univ u' : V)) (g3 : y3 ∈ˢ y1)
    (hmem : quotClass u' y1 y2 y3 ∈ˢ quotSet u A R) (hne : quotClass u' y1 y2 y3 ≠ pt) :
    y3 ∈ˢ A ∧ quotClass u A R y3 = quotClass u' y1 y2 y3 := by
  have hu' : u' ≠ 0 := by
    rintro rfl; apply hne; unfold quotClass; rw [ite_eq_left rfl]
  obtain ⟨hy3, hcls⟩ := quotClass_of_mem_quotSet_pos hu hu' g3 hmem
  exact ⟨hy3, hcls.symm⟩

/-- `Quot.mk`'s application clauses over its domains. -/
theorem spineOk_quotMkV {u c : Nat} (huc : u ≤ c) {A R a : V} (hA : A ∈ˢ (univ u : V))
    (hR : R ∈ˢ relSpace V A) (ha : a ∈ˢ A) : SpineOk (quotMkV V u c) [A, R, a] := by
  have h0 := quotMkV_mem V huc
  unfold quotMkTyV at h0
  have h1 := app_mem_piV h0 hA
  have h2 := app_mem_piV h1 hR
  exact ⟨appliesTo_of_mem_piV h0 (IsTy_univ _) hA, appliesTo_of_mem_piV h1 (IsTy_relSpace V _) hR,
    appliesTo_of_mem_piV h2 (IsTy_of_mem_univ hA) ha, trivial⟩

/-- The comparand level of a `Quot.mk` rule at the recursor's levels. -/
theorem eval_subst_uN (φ : Name → Nat) (us : List Level) (l : Level) (hus : us = [l]) :
    (Level.subst [uN] us (.param uN)).eval φ = l.eval φ := by
  subst hus; simp [Level.eval_subst, Level.substFn, Level.eval]

/-! ## `Quot.ind` -/

/-- A fit of `Quot.ind`'s stored type at the levels `[l]`, its first four binders. -/
theorem fitsS_quotIndTV4 {M : Name → List Nat → V} {φ : Name → Nat}
    (hQ : ∀ u, M quotName [u] = quotV V u (qcl lf u)) (hMk : ∀ u, M quotMkName [u] = quotMkV V u (qcl lf u))
    (l : Level) {A R β mk : V} :
    FitsS (teleS M φ 4 (quotIndA.toConstantVal.type.instantiateLevelParams
        quotIndA.toConstantVal.levelParams [l])) [A, R, β, mk] ↔
      A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧
        β ∈ˢ quotIndMotiveSpace V (qcl lf (l.eval φ)) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (qcl lf (l.eval φ)) A R a) := by
  show FitsS (evalTele M φ σ₀ 4 ρ₀ _) _ ↔ _
  rw [evalTele_instLevels, fitsS_quotInd4 (hQ _) (hMk _)]
  simp only [show quotIndA.toConstantVal.levelParams = [uN] from rfl, substFn_one']

theorem fitsS_quotIndTV5 {M : Name → List Nat → V} {φ : Name → Nat}
    (hQ : ∀ u, M quotName [u] = quotV V u (qcl lf u)) (hMk : ∀ u, M quotMkName [u] = quotMkV V u (qcl lf u))
    (l : Level) {A R β mk a : V} :
    FitsS (teleS M φ 5 (quotIndA.toConstantVal.type.instantiateLevelParams
        quotIndA.toConstantVal.levelParams [l])) [A, R, β, mk, a] ↔
      (A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧
        β ∈ˢ quotIndMotiveSpace V (qcl lf (l.eval φ)) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (qcl lf (l.eval φ)) A R a)) ∧
        a ∈ˢ quotSet (qcl lf (l.eval φ)) A R := by
  show FitsS (evalTele M φ σ₀ 5 ρ₀ _) _ ↔ _
  rw [evalTele_instLevels, fitsS_quotInd5 (hQ _) (hMk _)]
  simp only [show quotIndA.toConstantVal.levelParams = [uN] from rfl, substFn_one']

/-- `Quot.ind`'s rule's right-hand side is the point: every value it returns is a member of a
proposition. -/
theorem eval_quotIndRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) :
    eval M φ σ ρ quotIndRule.rhs = pt := by
  refine lamV_eq_pt fun A hA => lamV_eq_pt fun R hR => lamV_eq_pt fun β hβ =>
    lamV_eq_pt fun mk hmk => lamV_eq_pt fun a ha => ?_
  change β ∈ˢ eval M φ σ (push R (push A ρ)) ConLeche.quotIndMotive at hβ
  rw [eval_quotIndMotive hQ hA hR] at hβ
  unfold quotIndMotiveSpace at hβ
  change mk ∈ˢ eval M φ σ (push β (push R (push A ρ))) ConLeche.quotIndMk at hmk
  rw [eval_quotIndMk hMk hA hR] at hmk
  change a ∈ˢ A at ha
  show app mk a = pt
  exact mem_univ_zero (app_mem_piV hβ (quotClass_mem ha)) (app_mem_piV hmk ha)

/-- `Quot.ind`'s rule's right-hand side is graded. -/
theorem WD_quotIndRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN)))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN) (qcl lf (φ uN))) :
    WellDenoted M φ σ ρ quotIndRule.rhs := by
  have hT := (WD_quotIndA_type σ ρ hQ hMk).1
  refine ⟨trivial, IsTy_univ _, fun A hA => ?_⟩
  have hT1 := hT.2.2.1 A hA
  refine ⟨hT1.1, hT1.2.1, fun R hR => ?_⟩
  have hT2 := hT1.2.2.1 R hR
  refine ⟨hT2.1, hT2.2.1, fun β hβ => ?_⟩
  have hT3 := hT2.2.2.1 β hβ
  refine ⟨hT3.1, hT3.2.1, fun mk hmk => ⟨trivial, IsTy_of_mem_univ hA, fun a ha => ?_⟩⟩
  change β ∈ˢ eval M φ σ (push R (push A ρ)) ConLeche.quotIndMotive at hβ
  rw [eval_quotIndMotive hQ hA hR] at hβ
  unfold quotIndMotiveSpace at hβ
  change mk ∈ˢ eval M φ σ (push β (push R (push A ρ))) ConLeche.quotIndMk at hmk
  rw [eval_quotIndMk hMk hA hR] at hmk
  change a ∈ˢ A at ha
  exact ⟨trivial, trivial, appliesTo_of_mem_piV hmk (IsTy_of_mem_univ hA) ha⟩

/-- **`Quot.ind`'s rule law on values** (`quotIndLaw`, `quotIndExtra`, `quotIndFit`). -/
theorem quotIndLaw {M : Name → List Nat → V} {q x : Name}
    (hQ : ∀ u, M quotName [u] = quotV V u (qcl lf u)) (hMk : ∀ u, M quotMkName [u] = quotMkV V u (qcl lf u))
    (hInd : ∀ vals, M quotIndName vals = pt)
    (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q]))
    (hfM : env.find? quotMkName = some (quotMkA.atLps [x])) (φ : Name → Nat) :
    RecRuleLaw env M φ quotIndName quotIndA.toConstantVal 4 4 false quotIndRule := by
  have hlen1 : ∀ us : List Level, us.length = quotIndA.toConstantVal.levelParams.length →
      ∃ l, us = [l] := fun us h => match us, h with | [a], _ => ⟨a, rfl⟩
  have hctor : ∀ {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name},
      env.find? (RecRule.ctor quotIndRule) = some (.ctorInfo cvj cnP cnF iT) →
      cvj = (quotMkA.atLps [x]).toConstantVal ∧ cnP = 2 ∧ cnF = 1 := fun hfj => by
    rw [show RecRule.ctor quotIndRule = quotMkName from rfl, hfM] at hfj
    injection Option.some.inj hfj with a1 a2 a3 _
    exact ⟨a1.symm, a2.symm, a3.symm⟩
  -- the constructor's level is the recursor's
  have hcmp : ∀ (l : Level) (usj : List Level),
      Level.substFn φ (quotMkA.atLps [x]).toConstantVal.levelParams usj =
        Level.substFn φ (quotMkA.atLps [x]).toConstantVal.levelParams
          (cmpLevels quotIndRule 2 quotIndA.toConstantVal (quotMkA.atLps [x]).toConstantVal 4
            [l]) →
      ∀ lj, usj = [lj] → lj.eval φ = l.eval φ := by
    intro l usj hlev lj hj
    have h := congrFun hlev x
    subst hj
    simp only [show (quotMkA.atLps [x]).toConstantVal.levelParams = [x] from rfl, substFn_one',
      cmpLevels, ConLeche.recFireComparands, quotIndRule, List.map_cons, List.map_nil] at h
    rw [h]
    simp [Level.eval_subst, Level.substFn, Level.eval,
      show quotIndA.toConstantVal.levelParams = [uN] from rfl]
  have hmkApp : ∀ (lj : Level) {y1 y2 y3 : V}, y1 ∈ˢ (univ (lj.eval φ) : V) →
      y2 ∈ˢ relSpace V y1 → y3 ∈ˢ y1 →
      ctorApp M φ quotIndRule [lj] [y1, y2, y3] = quotClass (qcl lf (lj.eval φ)) y1 y2 y3 := by
    intro lj y1 y2 y3 g1 g2 g3
    show appList (M quotMkName [lj.eval φ]) [y1, y2, y3] = _
    rw [hMk]; exact quotMkV_app V g1 g2 g3
  refine ⟨Nat.le_refl 4, fun us hus => ?_, fun us hus => ?_, ⟨fun cvj cnP cnF iT hfj => ?_,
    fun us hus => ?_⟩⟩
  · -- the fired equality: both sides are the point
    obtain ⟨l, rfl⟩ := hlen1 us hus
    dsimp only
    have hr : evalS M φ (quotIndRule.rhs.instantiateLevelParams
        quotIndA.toConstantVal.levelParams [l]) = pt := by
      rw [evalS, eval_instLevels]; exact eval_quotIndRule_rhs (hQ _) (hMk _)
    refine ⟨?_, fun _ _ h => by simp [quotIndRule] at h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    · rw [WD_instLevels]; exact WD_quotIndRule_rhs (hQ _) (hMk _)
    · rw [hInd, hr, appList_pt', appList_pt']; exact ⟨rfl, spineOk_pt _⟩
  · -- the case split
    obtain ⟨l, rfl⟩ := hlen1 us hus
    dsimp only
    refine ⟨fun h => (nomatch h), fun cvj cnP cnF iT hfj => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := hctor hfj
    have hcl : Level.substFn φ [x] (cmpLevels quotIndRule 2 quotIndA.toConstantVal
        (quotMkA.atLps [x]).toConstantVal 4 [l]) x = l.eval φ := by
      rw [show cmpLevels quotIndRule 2 quotIndA.toConstantVal (quotMkA.atLps [x]).toConstantVal 4
        [l] = [Level.subst [uN] [l] (.param uN)] from rfl, substFn_one']
      simp [Level.eval_subst, Level.substFn, Level.eval]
    have hfit5 : ∀ (xs : List V) (a : V), xs.length = 4 →
        FitsS (teleS M φ (4 + 1) (quotIndA.toConstantVal.type.instantiateLevelParams
          quotIndA.toConstantVal.levelParams [l])) (xs ++ [a]) →
        ∃ A R β mi, xs = [A, R, β, mi] ∧ ((A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧
          β ∈ˢ quotIndMotiveSpace V (qcl lf (l.eval φ)) A R ∧
          mi ∈ˢ piV A fun a => app β (quotClass (qcl lf (l.eval φ)) A R a)) ∧
          a ∈ˢ quotSet (qcl lf (l.eval φ)) A R) := by
      intro xs a hxl hfit
      match xs, hxl with
      | [A, R, β, mi], _ =>
        exact ⟨A, R, β, mi, rfl, (fitsS_quotIndTV5 hQ hMk l).mp hfit⟩
    refine ⟨rfl, fun _ => ⟨?_, ?_, fun usj husj hlev => ⟨?_, ?_⟩⟩⟩
    · -- (S): above `Prop` the major is not the point
      intro hnz xs a hxl hfit
      have hu : qcl lf (l.eval φ) ≠ 0 := fun h0 => quotMk_neverProp hfQ hnz (by rw [hcl]; exact h0)
      obtain ⟨A, R, β, mi, rfl, -, f5⟩ := hfit5 xs a hxl hfit
      exact fun ha => (strict_quotSet hu A R).2 (ha ▸ f5)
    · -- (T): a fired class is the class at the recursor's parameters
      intro hnz usj husj xs ys hxl hyl hfit hfitC _ hne
      have hu : qcl lf (l.eval φ) ≠ 0 := fun h0 => quotMk_neverProp hfQ hnz (by rw [hcl]; exact h0)
      obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
      obtain ⟨y1, y2, y3, rfl⟩ : ∃ a b c, ys = [a, b, c] :=
        match ys, hyl with | [a, b, c], _ => ⟨a, b, c, rfl⟩
      obtain ⟨g1, g2, g3⟩ := (fitsS_quotMkCopy3 x lj).mp hfitC
      obtain ⟨A, R, β, mi, rfl, ⟨f1, f2, -, -⟩, f5⟩ := hfit5 xs _ hxl hfit
      rw [hmkApp lj g1 g2 g3] at f5 hne
      obtain ⟨hy3, hcls⟩ := quotRuleT_of hu (univ_mono (le_qcl lf _) _ g1) g3 f5 hne
      have hl' : (Level.subst [uN] [l] (.param uN)).eval φ = l.eval φ := by
        simp [Level.eval_subst, Level.substFn, Level.eval]
      refine ⟨[Level.subst [uN] [l] (.param uN)], [A, R, y3], rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · exact (fitsS_quotMkCopy3 x _).mpr ⟨by rw [hl']; exact f1, f2, hy3⟩
      · show SpineOk (M quotMkName [(Level.subst [uN] [l] (.param uN)).eval φ]) [A, R, y3]
        rw [hMk, hl']; exact spineOk_quotMkV (le_qcl lf _) f1 f2 hy3
      · rw [hmkApp _ (by rw [hl']; exact f1) f2 hy3, hl', hcls, hmkApp lj g1 g2 g3]
    · -- (P): at `Prop` the constructor's application is the point
      intro xs a hxl hfit ha ys hfitC hyl _
      obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
      obtain ⟨A, R, β, mi, rfl, -, f5⟩ := hfit5 xs a hxl hfit
      have h0 : qcl lf (l.eval φ) = 0 := Classical.byContradiction fun hne =>
        (strict_quotSet hne A R).2 (ha ▸ f5)
      have hj : lj.eval φ = l.eval φ := hcmp l _ hlev lj rfl
      show appList (M quotMkName [lj.eval φ]) ys = pt
      rw [hMk, hj, h0, eq_zero_of_qcl h0, quotMkV_zero, appList_pt']
    · intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨_, [], rfl, Or.inl rfl, fun i hi => absurd hi (by omega)⟩
  · obtain ⟨rfl, -, -⟩ := hctor hfj
    rfl
  · -- the forward typing
    obtain ⟨l, rfl⟩ := hlen1 us hus
    dsimp only
    intro cvj cnP cnF iT hfj usj husj hlev xs ps hxl hxfit hrp
    obtain ⟨rfl, rfl, rfl⟩ := hctor hfj
    obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
    have hj : lj.eval φ = l.eval φ := hcmp l _ hlev lj rfl
    obtain ⟨A, R, β, mi, rfl⟩ : ∃ a b c d, xs = [a, b, c, d] :=
      match xs, hxl with | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
    obtain ⟨f1, f2, f3, f4⟩ := (fitsS_quotIndTV4 hQ hMk l).mp hxfit
    obtain ⟨hpl, hpr⟩ := hrp
    obtain ⟨p1, p2, rfl⟩ : ∃ p q, ps = [p, q] := match ps, hpl with | [p, q], _ => ⟨p, q, rfl⟩
    have hp1 : p1 = A := hpr 0 (by decide)
    have hp2 : p2 = R := hpr 1 (by decide)
    subst hp1 hp2
    refine ⟨fun _ _ _ => (fitsS_quotMkCopy2 x lj).mpr ⟨by rw [hj]; exact f1, f2⟩,
      fun fs is hfl hil hfit _ => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, fs = [a] := match fs, hfl with | [a], _ => ⟨a, rfl⟩
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero hil
    obtain ⟨-, -, ha⟩ := (fitsS_quotMkCopy3 x lj).mp hfit
    have hcls : ctorApp M φ quotIndRule [lj] ([p1, p2] ++ [a]) = quotClass (qcl lf (l.eval φ)) p1 p2 a := by
      rw [← hj]; exact hmkApp lj (by rw [hj]; exact f1) f2 ha
    rw [hcls]
    refine ⟨(fitsS_quotIndTV5 hQ hMk l).mpr ⟨⟨f1, f2, f3, f4⟩, quotClass_mem ha⟩,
      fun pre idx rest body u hpre hbody hu => ?_⟩
    simp only [quotIndA, ConstantInfo.toConstantVal, ConLeche.quotIndMotive, ConLeche.quotIndMk,
      ConLeche.quotRel, ConLeche.BasisDSL.piI, ConLeche.BasisDSL.pi, ConLeche.BasisDSL.piA,
      ConLeche.BasisDSL.srt, ConLeche.BasisDSL.bv, ConLeche.BasisDSL.ap2, ConLeche.BasisDSL.ap3,
      ConLeche.BasisDSL.cnst, ConLeche.BasisDSL.prop, ConLeche.BasisDSL.u,
      Expr.instantiateLevelParams, Expr.stripPis, Option.map, Option.some.injEq,
      Prod.mk.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    simp only [Expr.stripPis, Option.map] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    simp [ConLeche.motiveLevel?, Expr.getAppFn, Expr.piResult] at hu
    subst hu
    show eval M φ σ₀ (pushList _ ρ₀) (piBody 5 (quotIndA.toConstantVal.type.instantiateLevelParams
      quotIndA.toConstantVal.levelParams [l])) ∈ˢ _
    rw [piBody_instLevels, eval_instLevels]
    show app β (quotClass (qcl lf (l.eval φ)) p1 p2 a) ∈ˢ _
    unfold quotIndMotiveSpace at f3
    exact app_mem_piV f3 (quotClass_mem ha)

/-! ## `Quot.lift` -/

theorem substFn_uv (φ : Name → Nat) (l₁ l₂ : Level) :
    Level.substFn φ [uN, vN] [l₁, l₂] uN = l₁.eval φ ∧
      Level.substFn φ [uN, vN] [l₁, l₂] vN = l₂.eval φ := by
  have hne : uN ≠ vN := by decide
  simp [Level.substFn, hne]

/-- **A fit of `Quot.lift`'s first five binders.** -/
theorem fitsS_quotLift5 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hE : EqAt M (φ vN)) {A R B f h : V} :
    FitsS (evalTele M φ σ 5 ρ quotLiftA.toConstantVal.type) [A, R, B, f, h] ↔
      A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ B ∈ˢ (univ (φ vN) : V) ∧
        f ∈ˢ (piV A fun _ => B) ∧ h ∈ˢ quotInvSpace V A R f := by
  constructor
  · rintro ⟨f1, f2, f3, f4, f5, -⟩
    exact ⟨f1, f2, f3, f4, mem_of_eq (eval_quotLiftH (σ := σ) (ρ := ρ) (A := A) (R := R) hE f3 f4)
      f5⟩
  · rintro ⟨f1, f2, f3, f4, f5⟩
    exact ⟨f1, f2, f3, f4, mem_of_eq (eval_quotLiftH (σ := σ) (ρ := ρ) (A := A) (R := R) hE f3
      f4).symm f5, trivial⟩

/-- **A fit of `Quot.lift`'s six binders**: the major lies in the quotient. -/
theorem fitsS_quotLift6 {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) (hE : EqAt M (φ vN))
    {A R B f h q : V} :
    FitsS (evalTele M φ σ 6 ρ quotLiftA.toConstantVal.type) [A, R, B, f, h, q] ↔
      (A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ B ∈ˢ (univ (φ vN) : V) ∧
        f ∈ˢ (piV A fun _ => B) ∧ h ∈ˢ quotInvSpace V A R f) ∧ q ∈ˢ quotSet (qcl lf (φ uN)) A R := by
  constructor
  · rintro ⟨f1, f2, f3, f4, f5, f6, -⟩
    refine ⟨(fitsS_quotLift5 (σ := σ) (ρ := ρ) hE).mp ⟨f1, f2, f3, f4, f5, trivial⟩, ?_⟩
    exact mem_of_eq (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3)
      (ρ := push h (push f (push B (push R (push A ρ))))) (le_qcl lf _) hQ f1 f2).2 f6
  · rintro ⟨h5, f6⟩
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := (fitsS_quotLift5 (σ := σ) (ρ := ρ) hE).mpr h5
    refine ⟨f1, f2, f3, f4, f5, ?_, trivial⟩
    exact mem_of_eq (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 4) (j := 3)
      (ρ := push h (push f (push B (push R (push A ρ))))) (le_qcl lf _) hQ f1 f2).2.symm f6

theorem fitsS_quotLiftTV5 {M : Name → List Nat → V} {φ : Name → Nat}
    (hE : ∀ u, EqAt M u) (l₁ l₂ : Level) {A R B f h : V} :
    FitsS (teleS M φ 5 (quotLiftA.toConstantVal.type.instantiateLevelParams
        quotLiftA.toConstantVal.levelParams [l₁, l₂])) [A, R, B, f, h] ↔
      A ∈ˢ (univ (l₁.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧ B ∈ˢ (univ (l₂.eval φ) : V) ∧
        f ∈ˢ (piV A fun _ => B) ∧ h ∈ˢ quotInvSpace V A R f := by
  show FitsS (evalTele M φ σ₀ 5 ρ₀ _) _ ↔ _
  rw [evalTele_instLevels, fitsS_quotLift5 (hE _)]
  obtain ⟨h1, h2⟩ := substFn_uv φ l₁ l₂
  simp only [show quotLiftA.toConstantVal.levelParams = [uN, vN] from rfl, h1, h2]

theorem fitsS_quotLiftTV6 {M : Name → List Nat → V} {φ : Name → Nat}
    (hQ : ∀ u, M quotName [u] = quotV V u (qcl lf u)) (hE : ∀ u, EqAt M u) (l₁ l₂ : Level)
    {A R B f h q : V} :
    FitsS (teleS M φ 6 (quotLiftA.toConstantVal.type.instantiateLevelParams
        quotLiftA.toConstantVal.levelParams [l₁, l₂])) [A, R, B, f, h, q] ↔
      (A ∈ˢ (univ (l₁.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧ B ∈ˢ (univ (l₂.eval φ) : V) ∧
        f ∈ˢ (piV A fun _ => B) ∧ h ∈ˢ quotInvSpace V A R f) ∧
        q ∈ˢ quotSet (qcl lf (l₁.eval φ)) A R := by
  show FitsS (evalTele M φ σ₀ 6 ρ₀ _) _ ↔ _
  rw [evalTele_instLevels, fitsS_quotLift6 (hQ _) (hE _)]
  obtain ⟨h1, h2⟩ := substFn_uv φ l₁ l₂
  simp only [show quotLiftA.toConstantVal.levelParams = [uN, vN] from rfl, h1, h2]

/-- `Quot.lift`'s stored rule's right-hand side, `λ α r β f h a, f a`, as a set. -/
@[expose] noncomputable def quotLiftRhs (V : Type w) [SetTheory V] (u v : Nat) : V :=
  lamV (univ u) fun A => lamV (relSpace V A) fun R => lamV (univ v) fun B =>
    lamV (piV A fun _ => B) fun f => lamV (quotInvSpace V A R f) fun _ => lamV A fun a => app f a

theorem eval_quotLiftRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hE : EqAt M (φ vN)) :
    eval M φ σ ρ quotLiftRule.rhs = quotLiftRhs V (φ uN) (φ vN) :=
  lamV_congr fun A _ => lamV_congr fun R _ => lamV_congr fun B hB => lamV_congr fun f hf => by
    show lamV (eval M φ σ (push f (push B (push R (push A ρ)))) ConLeche.quotLiftH) _ = _
    rw [eval_quotLiftH (A := A) (R := R) hE hB hf]
    rfl

theorem quotLiftRhsS_app {u v : Nat} {A R B f h a : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A) (hB : B ∈ˢ (univ v : V))
    (hf : f ∈ˢ piV A fun _ => B) (hh : h ∈ˢ quotInvSpace V A R f) (ha : a ∈ˢ A) :
    appList (quotLiftRhs V u v) [A, R, B, f, h, a] = app f a := by
  simp only [appList_cons, appList_nil, quotLiftRhs]
  rw [app_lamV hA, app_lamV hR, app_lamV hB, app_lamV hf, app_lamV hh, app_lamV ha]

theorem quotLiftRhsS_spineOk {u v : Nat} {A R B f h a : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A) (hB : B ∈ˢ (univ v : V))
    (hf : f ∈ˢ piV A fun _ => B) (hh : h ∈ˢ quotInvSpace V A R f) (ha : a ∈ˢ A) :
    SpineOk (quotLiftRhs V u v) [A, R, B, f, h, a] := by
  have h0 : quotLiftRhs V u v ∈ˢ piV (univ u) fun A => piV (relSpace V A) fun R =>
      piV (univ v) fun B => piV (piV A fun _ => B) fun f => piV (quotInvSpace V A R f) fun _ =>
        piV A fun _ => B :=
    lamV_mem (fun _ _ => lamV_mem (fun _ _ => lamV_mem (fun B hB => lamV_mem (fun f hf =>
      lamV_mem (fun _ _ => lamV_mem (fun a ha => app_mem_piV hf ha)
        fun _ _ => IsTy_of_mem_univ hB) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV)
      fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  have h1 := app_mem_piV h0 hA
  have h2 := app_mem_piV h1 hR
  have h3 := app_mem_piV h2 hB
  have h4 := app_mem_piV h3 hf
  have h5 := app_mem_piV h4 hh
  exact ⟨appliesTo_of_mem_piV h0 (IsTy_univ _) hA, appliesTo_of_mem_piV h1 (IsTy_relSpace V _) hR,
    appliesTo_of_mem_piV h2 (IsTy_univ _) hB, appliesTo_of_mem_piV h3 IsTy_piV hf,
    appliesTo_of_mem_piV h4 IsTy_piV hh, appliesTo_of_mem_piV h5 (IsTy_of_mem_univ hA) ha, trivial⟩

/-- `Quot.lift`'s rule's right-hand side is graded. -/
theorem WD_quotLiftRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN) (qcl lf (φ uN))) (hE : EqAt M (φ vN)) :
    WellDenoted M φ σ ρ quotLiftRule.rhs := by
  have hT := (WD_quotLiftA_type σ ρ hQ hE).1
  refine ⟨trivial, IsTy_univ _, fun A hA => ?_⟩
  have hT1 := hT.2.2.1 A hA
  refine ⟨hT1.1, hT1.2.1, fun R hR => ?_⟩
  have hT2 := hT1.2.2.1 R hR
  refine ⟨hT2.1, hT2.2.1, fun B hB => ?_⟩
  have hT3 := hT2.2.2.1 B hB
  refine ⟨hT3.1, hT3.2.1, fun f hf => ?_⟩
  have hT4 := hT3.2.2.1 f hf
  change f ∈ˢ piV A (fun _ => B) at hf
  change A ∈ˢ (univ (φ uN) : V) at hA
  exact ⟨hT4.1, hT4.2.1, fun _ _ => ⟨trivial, IsTy_of_mem_univ hA, fun a ha =>
    ⟨trivial, trivial, appliesTo_of_mem_piV hf (IsTy_of_mem_univ hA) ha⟩⟩⟩

/-- **`Quot.lift` fires against a class** (`quotLiftV_app`, the representative, and the
coherence slot). -/
theorem quotLiftV_fired {u v c : Nat} (huc : u ≤ c) {A R B f h a : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A) (hB : B ∈ˢ (univ v : V))
    (hf : f ∈ˢ piV A fun _ => B) (hh : h ∈ˢ quotInvSpace V A R f) (ha : a ∈ˢ A) :
    appList (quotLiftV V u v c) [A, R, B, f, h, quotClass c A R a] = app f a := by
  simp only [appList_cons, appList_nil]
  rw [quotLiftV_app V hA hR hB hf hh, quotLiftR_app V (quotClass_mem ha)]
  obtain ⟨hrep, hcls⟩ := qrep_spec (u := c) (R := R) (quotClass_mem (u := c) ha)
  exact app_eq_of_quotClass_eq (univ_mono huc _ hA) hrep ha (quotInv_of_mem V hh) hcls.symm

/-- **`Quot.lift`'s rule law on values** (`quotLiftLaw`, `quotLiftExtra`, `quotLiftFit`). -/
theorem quotLiftLaw {M : Name → List Nat → V} {q x : Name}
    (hQ : ∀ u, M quotName [u] = quotV V u (qcl lf u)) (hMk : ∀ u, M quotMkName [u] = quotMkV V u (qcl lf u))
    (hE : ∀ u, EqAt M u) (hL : ∀ u v, M quotLiftName [u, v] = quotLiftV V u v (qcl lf u))
    (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q]))
    (hfM : env.find? quotMkName = some (quotMkA.atLps [x])) (φ : Name → Nat) :
    RecRuleLaw env M φ quotLiftName quotLiftA.toConstantVal 5 5 false quotLiftRule := by
  have hlen2 : ∀ us : List Level, us.length = quotLiftA.toConstantVal.levelParams.length →
      ∃ l₁ l₂, us = [l₁, l₂] := fun us h => match us, h with | [a, b], _ => ⟨a, b, rfl⟩
  have hctor : ∀ {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name},
      env.find? (RecRule.ctor quotLiftRule) = some (.ctorInfo cvj cnP cnF iT) →
      cvj = (quotMkA.atLps [x]).toConstantVal ∧ cnP = 2 ∧ cnF = 1 := fun hfj => by
    rw [show RecRule.ctor quotLiftRule = quotMkName from rfl, hfM] at hfj
    injection Option.some.inj hfj with a1 a2 a3 _
    exact ⟨a1.symm, a2.symm, a3.symm⟩
  have hcl : ∀ l₁ l₂ : Level, Level.substFn φ [x] (cmpLevels quotLiftRule 2
      quotLiftA.toConstantVal (quotMkA.atLps [x]).toConstantVal 5 [l₁, l₂]) x = l₁.eval φ := by
    intro l₁ l₂
    rw [show cmpLevels quotLiftRule 2 quotLiftA.toConstantVal (quotMkA.atLps [x]).toConstantVal 5
      [l₁, l₂] = [Level.subst [uN, vN] [l₁, l₂] (.param uN)] from rfl, substFn_one',
      Level.eval_subst]
    exact (substFn_uv φ l₁ l₂).1
  have hcmp : ∀ (l₁ l₂ : Level) (usj : List Level),
      Level.substFn φ (quotMkA.atLps [x]).toConstantVal.levelParams usj =
        Level.substFn φ (quotMkA.atLps [x]).toConstantVal.levelParams
          (cmpLevels quotLiftRule 2 quotLiftA.toConstantVal (quotMkA.atLps [x]).toConstantVal 5
            [l₁, l₂]) →
      ∀ lj, usj = [lj] → lj.eval φ = l₁.eval φ := by
    intro l₁ l₂ usj hlev lj hj
    have h := congrFun hlev x
    subst hj
    rw [show (quotMkA.atLps [x]).toConstantVal.levelParams = [x] from rfl, substFn_one'] at h
    rw [h]; exact hcl l₁ l₂
  have hmkApp : ∀ (lj : Level) {y1 y2 y3 : V}, y1 ∈ˢ (univ (lj.eval φ) : V) →
      y2 ∈ˢ relSpace V y1 → y3 ∈ˢ y1 →
      ctorApp M φ quotLiftRule [lj] [y1, y2, y3] = quotClass (qcl lf (lj.eval φ)) y1 y2 y3 := by
    intro lj y1 y2 y3 g1 g2 g3
    show appList (M quotMkName [lj.eval φ]) [y1, y2, y3] = _
    rw [hMk]; exact quotMkV_app V g1 g2 g3
  have hfit6 : ∀ (l₁ l₂ : Level) (xs : List V) (a : V), xs.length = 5 →
      FitsS (teleS M φ (5 + 1) (quotLiftA.toConstantVal.type.instantiateLevelParams
        quotLiftA.toConstantVal.levelParams [l₁, l₂])) (xs ++ [a]) →
      ∃ A R B f h, xs = [A, R, B, f, h] ∧ ((A ∈ˢ (univ (l₁.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧
        B ∈ˢ (univ (l₂.eval φ) : V) ∧ f ∈ˢ (piV A fun _ => B) ∧ h ∈ˢ quotInvSpace V A R f) ∧
        a ∈ˢ quotSet (qcl lf (l₁.eval φ)) A R) := by
    intro l₁ l₂ xs a hxl hfit
    match xs, hxl with
    | [A, R, B, f, h], _ => exact ⟨A, R, B, f, h, rfl, (fitsS_quotLiftTV6 hQ hE l₁ l₂).mp hfit⟩
  refine ⟨Nat.le_refl 5, fun us hus => ?_, fun us hus => ?_, ⟨fun cvj cnP cnF iT hfj => ?_,
    fun us hus => ?_⟩⟩
  · -- the fired equality
    obtain ⟨l₁, l₂, rfl⟩ := hlen2 us hus
    dsimp only
    obtain ⟨hu1, hu2⟩ := substFn_uv φ l₁ l₂
    have hr : evalS M φ (quotLiftRule.rhs.instantiateLevelParams
        quotLiftA.toConstantVal.levelParams [l₁, l₂]) = quotLiftRhs V (l₁.eval φ) (l₂.eval φ) := by
      rw [evalS, eval_instLevels, eval_quotLiftRule_rhs (hE _),
        show quotLiftA.toConstantVal.levelParams = [uN, vN] from rfl, hu1, hu2]
    refine ⟨?_, fun _ _ h => by simp [quotLiftRule] at h, ?_⟩
    · rw [WD_instLevels]
      have hEψ := hE (Level.substFn φ [uN, vN] [l₁, l₂] vN)
      exact WD_quotLiftRule_rhs (hQ _) hEψ
    intro cvj cnP cnF iT hfj usj xs ys hxl hyl husj hlev _ _ hfit hfitC
    obtain ⟨rfl, rfl, rfl⟩ := hctor hfj
    obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
    have hj : lj.eval φ = l₁.eval φ := hcmp l₁ l₂ _ hlev lj rfl
    obtain ⟨y1, y2, y3, rfl⟩ : ∃ a b c, ys = [a, b, c] :=
      match ys, hyl with | [a, b, c], _ => ⟨a, b, c, rfl⟩
    obtain ⟨g1, g2, g3⟩ := (fitsS_quotMkCopy3 x lj).mp hfitC
    obtain ⟨A, R, B, f, h, rfl, ⟨f1, f2, f3, f4, f5⟩, f6⟩ := hfit6 l₁ l₂ xs _ hxl hfit
    rw [hmkApp lj g1 g2 g3, hj] at f6
    rw [hj] at g1
    obtain ⟨hy3, hcls⟩ := quotClass_of_mem_quotSet (univ_mono (le_qcl lf _) _ f1)
      (univ_mono (le_qcl lf _) _ g1) g3 f6
    rw [hr, hmkApp lj (by rw [hj]; exact g1) g2 g3, hj, hcls]
    intro _
    show appList (M quotLiftName [l₁.eval φ, l₂.eval φ]) [A, R, B, f, h, _] =
        appList _ [A, R, B, f, h, y3] ∧ SpineOk _ [A, R, B, f, h, y3]
    rw [hL, quotLiftV_fired (le_qcl lf _) f1 f2 f3 f4 f5 hy3, quotLiftRhsS_app f1 f2 f3 f4 f5 hy3]
    exact ⟨rfl, quotLiftRhsS_spineOk f1 f2 f3 f4 f5 hy3⟩
  · -- the case split
    obtain ⟨l₁, l₂, rfl⟩ := hlen2 us hus
    dsimp only
    refine ⟨fun h => (nomatch h), fun cvj cnP cnF iT hfj => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := hctor hfj
    refine ⟨rfl, fun _ => ⟨?_, ?_, fun usj husj hlev => ⟨?_, ?_⟩⟩⟩
    · -- (S)
      intro hnz xs a hxl hfit
      have hu : qcl lf (l₁.eval φ) ≠ 0 := fun h0 => quotMk_neverProp hfQ hnz (by rw [hcl l₁ l₂]; exact h0)
      obtain ⟨A, R, B, f, h, rfl, -, f6⟩ := hfit6 l₁ l₂ xs a hxl hfit
      exact fun ha => (strict_quotSet hu A R).2 (ha ▸ f6)
    · -- (T)
      intro hnz usj husj xs ys hxl hyl hfit hfitC _ hne
      have hu : qcl lf (l₁.eval φ) ≠ 0 := fun h0 => quotMk_neverProp hfQ hnz (by rw [hcl l₁ l₂]; exact h0)
      obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
      obtain ⟨y1, y2, y3, rfl⟩ : ∃ a b c, ys = [a, b, c] :=
        match ys, hyl with | [a, b, c], _ => ⟨a, b, c, rfl⟩
      obtain ⟨g1, g2, g3⟩ := (fitsS_quotMkCopy3 x lj).mp hfitC
      obtain ⟨A, R, B, f, h, rfl, ⟨f1, f2, -, -, -⟩, f6⟩ := hfit6 l₁ l₂ xs _ hxl hfit
      rw [hmkApp lj g1 g2 g3] at f6 hne
      obtain ⟨hy3, hcls⟩ := quotRuleT_of hu (univ_mono (le_qcl lf _) _ g1) g3 f6 hne
      have hl' : (Level.subst [uN, vN] [l₁, l₂] (.param uN)).eval φ = l₁.eval φ := by
        rw [Level.eval_subst]; exact (substFn_uv φ l₁ l₂).1
      refine ⟨[Level.subst [uN, vN] [l₁, l₂] (.param uN)], [A, R, y3], rfl, rfl, rfl, rfl, ?_, ?_,
        ?_⟩
      · exact (fitsS_quotMkCopy3 x _).mpr ⟨by rw [hl']; exact f1, f2, hy3⟩
      · show SpineOk (M quotMkName [(Level.subst [uN, vN] [l₁, l₂] (.param uN)).eval φ]) [A, R, y3]
        rw [hMk, hl']; exact spineOk_quotMkV (le_qcl lf _) f1 f2 hy3
      · rw [hmkApp _ (by rw [hl']; exact f1) f2 hy3, hl', hcls, hmkApp lj g1 g2 g3]
    · -- (P)
      intro xs a hxl hfit ha ys hfitC hyl _
      obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
      obtain ⟨A, R, B, f, h, rfl, -, f6⟩ := hfit6 l₁ l₂ xs a hxl hfit
      have h0 : qcl lf (l₁.eval φ) = 0 := Classical.byContradiction fun hne =>
        (strict_quotSet hne A R).2 (ha ▸ f6)
      have hj : lj.eval φ = l₁.eval φ := hcmp l₁ l₂ _ hlev lj rfl
      show appList (M quotMkName [lj.eval φ]) ys = pt
      rw [hMk, hj, h0, eq_zero_of_qcl h0, quotMkV_zero, appList_pt']
    · intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨_, [], rfl, Or.inl rfl, fun i hi => absurd hi (by omega)⟩
  · obtain ⟨rfl, -, -⟩ := hctor hfj
    rfl
  · -- the forward typing
    obtain ⟨l₁, l₂, rfl⟩ := hlen2 us hus
    dsimp only
    intro cvj cnP cnF iT hfj usj husj hlev xs ps hxl hxfit hrp
    obtain ⟨rfl, rfl, rfl⟩ := hctor hfj
    obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
    have hj : lj.eval φ = l₁.eval φ := hcmp l₁ l₂ _ hlev lj rfl
    obtain ⟨A, R, B, f, h, rfl⟩ : ∃ a b c d e, xs = [a, b, c, d, e] :=
      match xs, hxl with | [a, b, c, d, e], _ => ⟨a, b, c, d, e, rfl⟩
    obtain ⟨f1, f2, f3, f4, f5⟩ := (fitsS_quotLiftTV5 hE l₁ l₂).mp hxfit
    obtain ⟨hpl, hpr⟩ := hrp
    obtain ⟨p1, p2, rfl⟩ : ∃ p q, ps = [p, q] := match ps, hpl with | [p, q], _ => ⟨p, q, rfl⟩
    have hp1 : p1 = A := hpr 0 (by decide)
    have hp2 : p2 = R := hpr 1 (by decide)
    subst hp1 hp2
    refine ⟨fun _ _ _ => (fitsS_quotMkCopy2 x lj).mpr ⟨by rw [hj]; exact f1, f2⟩,
      fun fs is hfl hil hfit _ => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, fs = [a] := match fs, hfl with | [a], _ => ⟨a, rfl⟩
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero hil
    obtain ⟨-, -, ha⟩ := (fitsS_quotMkCopy3 x lj).mp hfit
    have hcls : ctorApp M φ quotLiftRule [lj] ([p1, p2] ++ [a]) =
        quotClass (qcl lf (l₁.eval φ)) p1 p2 a := by
      rw [← hj]; exact hmkApp lj (by rw [hj]; exact f1) f2 ha
    rw [hcls]
    refine ⟨(fitsS_quotLiftTV6 hQ hE l₁ l₂).mpr ⟨⟨f1, f2, f3, f4, f5⟩, quotClass_mem ha⟩,
      fun pre idx rest body u hpre hbody hu => ?_⟩
    simp only [quotLiftA, ConstantInfo.toConstantVal, ConLeche.quotLiftF, ConLeche.quotLiftH,
      ConLeche.quotRel, ConLeche.BasisDSL.piI, ConLeche.BasisDSL.pi, ConLeche.BasisDSL.piA,
      ConLeche.BasisDSL.srt, ConLeche.BasisDSL.bv, ConLeche.BasisDSL.ap2, ConLeche.BasisDSL.ap3,
      ConLeche.BasisDSL.cnst, ConLeche.BasisDSL.prop, ConLeche.BasisDSL.u, ConLeche.BasisDSL.v,
      Expr.instantiateLevelParams, Expr.stripPis, Option.map, Option.some.injEq,
      Prod.mk.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    simp only [Expr.stripPis, Option.map] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    simp [ConLeche.motiveLevel?, Expr.getAppFn, Expr.piResult] at hu
    subst hu
    show eval M φ σ₀ (pushList _ ρ₀) (piBody 6 (quotLiftA.toConstantVal.type.instantiateLevelParams
      quotLiftA.toConstantVal.levelParams [l₁, l₂])) ∈ˢ _
    rw [piBody_instLevels, eval_instLevels, Level.eval_subst]
    show B ∈ˢ (univ (Level.substFn φ [uN, vN] [l₁, l₂] vN) : V)
    rw [(substFn_uv φ l₁ l₂).2]
    exact f3

end ConLeche.Model
