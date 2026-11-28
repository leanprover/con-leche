module

public import ConLeche.Model.BasisEqS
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
  quotLiftName quotIndName quotA quotMkA quotLiftA quotIndA ρ₀ σ₀ pinnedInfo)
open ConLeche.BasisDSL (uN vN)
open ConLeche.Semantics (quotIndRule quotLiftRule)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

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

/-- A stored `Quot` is a copy of its pin, at one parameter. -/
theorem quotStoredS {M : Name → List Nat → V} (hB : BasisPinnedS env M)
    (h : (env.find? quotName).isSome = true) :
    ∃ q, env.find? quotName = some (quotA.atLps [q]) := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨he, -, hl⟩ := (hB quotName ci hf (by decide)).1
  have hl' : ci.toConstantVal.levelParams.length = 1 := hl
  match hq : ci.toConstantVal.levelParams, hl' with
  | [q], _ =>
    refine ⟨q, ?_⟩
    rw [hf, he, hq]
    rfl

/-- A stored `Quot.mk` is a copy of its pin, at one parameter. -/
theorem quotMkStoredS {M : Name → List Nat → V} (hB : BasisPinnedS env M)
    (h : (env.find? quotMkName).isSome = true) :
    ∃ x, env.find? quotMkName = some (quotMkA.atLps [x]) := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨he, -, hl⟩ := (hB quotMkName ci hf (by decide)).1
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
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN)) {A R β mk : V} :
    FitsS (evalTele M φ σ 4 ρ quotIndA.toConstantVal.type) [A, R, β, mk] ↔
      A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ β ∈ˢ quotIndMotiveSpace V (φ uN) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (φ uN) A R a) := by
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
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN)) {A R β mk q : V} :
    FitsS (evalTele M φ σ 5 ρ quotIndA.toConstantVal.type) [A, R, β, mk, q] ↔
      (A ∈ˢ (univ (φ uN) : V) ∧ R ∈ˢ relSpace V A ∧ β ∈ˢ quotIndMotiveSpace V (φ uN) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (φ uN) A R a)) ∧ q ∈ˢ quotSet (φ uN) A R := by
  constructor
  · rintro ⟨f1, f2, f3, f4, f5, -⟩
    refine ⟨(fitsS_quotInd4 (σ := σ) (ρ := ρ) hQ hMk).mp ⟨f1, f2, f3, f4, trivial⟩, ?_⟩
    exact mem_of_eq (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2)
      (ρ := push mk (push β (push R (push A ρ)))) hQ f1 f2).2 f5
  · rintro ⟨h4, f5⟩
    obtain ⟨f1, f2, f3, f4, -⟩ := (fitsS_quotInd4 (σ := σ) (ρ := ρ) hQ hMk).mpr h4
    refine ⟨f1, f2, f3, f4, ?_, trivial⟩
    exact mem_of_eq (WD_quotSpine_bv (σ := σ) (l := .param uN) (i := 3) (j := 2)
      (ρ := push mk (push β (push R (push A ρ)))) hQ f1 f2).2.symm f5

/-! ## The case split's facts at `Quot.mk` -/

/-- The family a stored constructor concludes in is stored there. -/
theorem ctorTypeFamilyS_find {f : Name → Option ConstantInfo} {cvj cvT : ConstantVal}
    {caps : ConLeche.IndCaps} (h : ctorTypeFamilyS f cvj = some (cvT, caps)) :
    ∃ T us, cvj.type.piResult.getAppFn = .const T us ∧ f T = some (.indInfo cvT caps) := by
  unfold ctorTypeFamilyS ConLeche.ctorFamily at h
  split at h
  · next T us hh =>
    split at h
    · next hf =>
      cases Option.some.inj h
      exact ⟨T, us, hh, hf⟩
    · exact nomatch h
  · exact nomatch h

/-- **The ι case split at `Quot.mk`**: the constructor's level is not zero (the stored `Quot`'s
zero-ness datum is its level's). -/
theorem quotMk_neverPropS {M : Name → List Nat → V} {q x : Name}
    (hQ : env.find? quotName = some (quotA.atLps [q])) {usj : List Level} {φ : Name → Nat}
    (h : FamNZS env M φ (quotMkA.atLps [x]).toConstantVal usj) :
    Level.substFn φ [x] usj x ≠ 0 := by
  obtain ⟨cvT, caps, hq, hlp, hz⟩ : ∃ cvT caps,
      quotA.atLps [q] = .indInfo cvT caps ∧ cvT.levelParams = [q] ∧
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
theorem quotMkV_zero : quotMkV V 0 = pt :=
  lamV_eq_pt fun _ hA => lamV_eq_pt fun _ _ => lamV_eq_pt fun _ ha =>
    mem_univ_zero (quotSet_mem_univ hA) (quotClass_mem ha)

/-- **(T) at `Quot.mk`**: a fired class at the constructor's level `u'`, not the point, lying in
the quotient at the recursor's level `u ≠ 0` and parameters, is the class there of its
representative. -/
theorem quotRuleT_ofS {u u' : Nat} (hu : u ≠ 0) {A R y1 y2 y3 : V}
    (g1 : y1 ∈ˢ (univ u' : V)) (g3 : y3 ∈ˢ y1)
    (hmem : quotClass u' y1 y2 y3 ∈ˢ quotSet u A R) (hne : quotClass u' y1 y2 y3 ≠ pt) :
    y3 ∈ˢ A ∧ quotClass u A R y3 = quotClass u' y1 y2 y3 := by
  have hu' : u' ≠ 0 := by
    rintro rfl; apply hne; unfold quotClass; rw [ite_eq_left rfl]
  obtain ⟨hy3, hcls⟩ := quotClass_of_mem_quotSet_pos hu hu' g3 hmem
  exact ⟨hy3, hcls.symm⟩

/-- `Quot.mk`'s application clauses over its domains. -/
theorem spineOk_quotMkV {u : Nat} {A R a : V} (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A)
    (ha : a ∈ˢ A) : SpineOk (quotMkV V u) [A, R, a] := by
  have h0 := quotMkV_mem V u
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
    (hQ : ∀ u, M quotName [u] = quotV V u) (hMk : ∀ u, M quotMkName [u] = quotMkV V u)
    (l : Level) {A R β mk : V} :
    FitsS (teleS M φ 4 (quotIndA.toConstantVal.type.instantiateLevelParams
        quotIndA.toConstantVal.levelParams [l])) [A, R, β, mk] ↔
      A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧
        β ∈ˢ quotIndMotiveSpace V (l.eval φ) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (l.eval φ) A R a) := by
  show FitsS (evalTele M φ σ₀ 4 ρ₀ _) _ ↔ _
  rw [evalTele_instLevels, fitsS_quotInd4 (hQ _) (hMk _)]
  simp only [show quotIndA.toConstantVal.levelParams = [uN] from rfl, substFn_one']

theorem fitsS_quotIndTV5 {M : Name → List Nat → V} {φ : Name → Nat}
    (hQ : ∀ u, M quotName [u] = quotV V u) (hMk : ∀ u, M quotMkName [u] = quotMkV V u)
    (l : Level) {A R β mk a : V} :
    FitsS (teleS M φ 5 (quotIndA.toConstantVal.type.instantiateLevelParams
        quotIndA.toConstantVal.levelParams [l])) [A, R, β, mk, a] ↔
      (A ∈ˢ (univ (l.eval φ) : V) ∧ R ∈ˢ relSpace V A ∧
        β ∈ˢ quotIndMotiveSpace V (l.eval φ) A R ∧
        mk ∈ˢ piV A fun a => app β (quotClass (l.eval φ) A R a)) ∧
        a ∈ˢ quotSet (l.eval φ) A R := by
  show FitsS (evalTele M φ σ₀ 5 ρ₀ _) _ ↔ _
  rw [evalTele_instLevels, fitsS_quotInd5 (hQ _) (hMk _)]
  simp only [show quotIndA.toConstantVal.levelParams = [uN] from rfl, substFn_one']

/-- `Quot.ind`'s rule's right-hand side is the point: every value it returns is a member of a
proposition. -/
theorem eval_quotIndRule_rhs {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN)) :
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
    {ρ : ConLeche.BVarIdx → V} (hQ : M quotName [φ uN] = quotV V (φ uN))
    (hMk : M quotMkName [φ uN] = quotMkV V (φ uN)) :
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
theorem quotIndLawS {M : Name → List Nat → V} {q x : Name}
    (hQ : ∀ u, M quotName [u] = quotV V u) (hMk : ∀ u, M quotMkName [u] = quotMkV V u)
    (hInd : ∀ vals, M quotIndName vals = pt)
    (hfQ : env.find? quotName = some (quotA.atLps [q]))
    (hfM : env.find? quotMkName = some (quotMkA.atLps [x])) (φ : Name → Nat) :
    RecRuleLawS env M φ quotIndName quotIndA.toConstantVal 4 4 false quotIndRule := by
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
      ctorApp M φ quotIndRule [lj] [y1, y2, y3] = quotClass (lj.eval φ) y1 y2 y3 := by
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
    refine ⟨?_, fun _ _ h => by simp [quotIndRule] at h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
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
          β ∈ˢ quotIndMotiveSpace V (l.eval φ) A R ∧
          mi ∈ˢ piV A fun a => app β (quotClass (l.eval φ) A R a)) ∧
          a ∈ˢ quotSet (l.eval φ) A R) := by
      intro xs a hxl hfit
      match xs, hxl with
      | [A, R, β, mi], _ =>
        exact ⟨A, R, β, mi, rfl, (fitsS_quotIndTV5 hQ hMk l).mp hfit⟩
    refine ⟨rfl, fun _ => ⟨?_, ?_, fun usj husj hlev => ⟨?_, ?_⟩⟩⟩
    · -- (S): above `Prop` the major is not the point
      intro hnz xs a hxl hfit
      have hu : l.eval φ ≠ 0 := fun h0 => quotMk_neverPropS hfQ hnz (hcl.trans h0)
      obtain ⟨A, R, β, mi, rfl, -, f5⟩ := hfit5 xs a hxl hfit
      exact fun ha => (strict_quotSet hu A R).2 (ha ▸ f5)
    · -- (T): a fired class is the class at the recursor's parameters
      intro hnz usj husj xs ys hxl hyl hfit hfitC _ hne
      have hu : l.eval φ ≠ 0 := fun h0 => quotMk_neverPropS hfQ hnz (hcl.trans h0)
      obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
      obtain ⟨y1, y2, y3, rfl⟩ : ∃ a b c, ys = [a, b, c] :=
        match ys, hyl with | [a, b, c], _ => ⟨a, b, c, rfl⟩
      obtain ⟨g1, g2, g3⟩ := (fitsS_quotMkCopy3 x lj).mp hfitC
      obtain ⟨A, R, β, mi, rfl, ⟨f1, f2, -, -⟩, f5⟩ := hfit5 xs _ hxl hfit
      rw [hmkApp lj g1 g2 g3] at f5 hne
      obtain ⟨hy3, hcls⟩ := quotRuleT_ofS hu g1 g3 f5 hne
      have hl' : (Level.subst [uN] [l] (.param uN)).eval φ = l.eval φ := by
        simp [Level.eval_subst, Level.substFn, Level.eval]
      refine ⟨[Level.subst [uN] [l] (.param uN)], [A, R, y3], rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · exact (fitsS_quotMkCopy3 x _).mpr ⟨by rw [hl']; exact f1, f2, hy3⟩
      · show SpineOk (M quotMkName [(Level.subst [uN] [l] (.param uN)).eval φ]) [A, R, y3]
        rw [hMk, hl']; exact spineOk_quotMkV f1 f2 hy3
      · rw [hmkApp _ (by rw [hl']; exact f1) f2 hy3, hl', hcls, hmkApp lj g1 g2 g3]
    · -- (P): at `Prop` the constructor's application is the point
      intro xs a hxl hfit ha ys hfitC hyl _
      obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
      obtain ⟨A, R, β, mi, rfl, -, f5⟩ := hfit5 xs a hxl hfit
      have h0 : l.eval φ = 0 := Classical.byContradiction fun hne =>
        (strict_quotSet hne A R).2 (ha ▸ f5)
      have hj : lj.eval φ = 0 := (hcmp l _ hlev lj rfl).trans h0
      show appList (M quotMkName [lj.eval φ]) ys = pt
      rw [hMk, hj, quotMkV_zero, appList_pt']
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
    have hcls : ctorApp M φ quotIndRule [lj] ([p1, p2] ++ [a]) = quotClass (l.eval φ) p1 p2 a := by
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
    show app β (quotClass (l.eval φ) p1 p2 a) ∈ˢ _
    unfold quotIndMotiveSpace at f3
    exact app_mem_piV f3 (quotClass_mem ha)

end ConLeche.Model
