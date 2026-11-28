module

public import ConLeche.Model.BasisStepS
public import ConLeche.Semantics.BasisTypesS
public import ConLeche.Semantics.BasisRules

public section

/-!
# `Nat.rec`'s two fired ι contracts on values (task NOTERM, L4)

`Model/BasisBlocks.lean`'s `natRecZeroLaw`/`natRecSuccLaw` (with `natRecExtra` and
`natRecZeroFit`/`natRecSuccFit`) on values: at a model valuing `Nat`, its constructors and
`Nat.rec` by their pins (`ω`, `natzero`, `natSuccV`, `natRecV u`), each stored rule of
`Nat.rec` satisfies `RecRuleLawS`.

The recursor's instantiated type reads as the telescope `motive, zero, succ, t` over
`natMotiveSpace u`, `motive 0`, `natStepSpace motive`, `ω` with body `motive t`
(`natRecTele`): a level instantiation is a change of level valuation on telescopes too
(`evalTele_instLevels`).  The ι equations are `natrec_zero`/`natrec_succ` through
`natRecV_app`; `ω` holds no point, which settles (S) and (P); the constructors have no level
parameters and no indices, which settles (T) and (U).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level LevelParam BVarIdx ConstantInfo ConstantVal RecRule ρ₀ σ₀
  push natI natZeroA natSuccA natRecA natName natZeroName natSuccName)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Semantics (natRecZeroRule natRecSuccRule natRecA_eq)
open ConLeche.BasisDSL (uN)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Level instantiation on telescopes -/

theorem evalTele_instLevels {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    (ks : List Name) (us : List Level) :
    ∀ (n : Nat) (ρ : BVarIdx → V) (e : Expr),
      evalTele M φ σ n ρ (e.instantiateLevelParams ks us) =
        evalTele M (Level.substFn φ ks us) σ n ρ e
  | 0, _, _ => rfl
  | n + 1, ρ, e => by
    cases e with
    | forallE A B =>
      simp only [Expr.instantiateLevelParams, evalTele, eval_instLevels]
      congr 1; funext a; exact evalTele_instLevels ks us n _ B
    | _ =>
      simp only [Expr.instantiateLevelParams, evalTele]
      congr 1; funext _; exact evalTele_instLevels ks us n ρ (.bvar 0)

theorem piBody_instLevels (ks : List Name) (us : List Level) :
    ∀ (n : Nat) (e : Expr),
      piBody n (e.instantiateLevelParams ks us) = (piBody n e).instantiateLevelParams ks us
  | 0, _ => rfl
  | n + 1, e => by
    cases e with
    | forallE A B => simp only [Expr.instantiateLevelParams, piBody]; exact piBody_instLevels ks us n B
    | _ => simp only [Expr.instantiateLevelParams, piBody]

/-! ## The recursor's telescope -/

section
variable {M : Name → List Nat → V}

theorem natRecA_type_eq : natRecA.toConstantVal.type =
    .forallE (.forallE (.const natName []) (.sort (.param uN)))
      (.forallE (.app (.bvar 0) (.const natZeroName []))
        (.forallE (.forallE (.const natName []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
          (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))))) := rfl

/-- **`Nat.rec`'s telescope**, at a model valuing `Nat` and its constructors. -/
theorem natRecTele (hN : M natName [] = omega) (hZ : M natZeroName [] = natzero)
    (hS : M natSuccName [] = natSuccV V) (φ : LevelParam → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) :
    evalTele M φ σ 4 ρ natRecA.toConstantVal.type =
      .cons (natMotiveSpace V (φ uN)) fun a => .cons (app a natzero) fun _ =>
        .cons (natStepSpace V a) fun _ => .cons omega fun _ => .nil := by
  rw [natRecA_type_eq]
  simp only [evalTele, eval_forallE, eval_app, eval_bvar, eval_const, eval_sort, push,
    List.map_nil, hN, hZ, hS, Level.eval]
  congr 1; funext a; congr 1; funext b; congr 1
  · exact natStepSpace_eq_app V a

theorem natRecTele3 (hN : M natName [] = omega) (hZ : M natZeroName [] = natzero)
    (hS : M natSuccName [] = natSuccV V) (φ : LevelParam → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) :
    evalTele M φ σ 3 ρ natRecA.toConstantVal.type =
      .cons (natMotiveSpace V (φ uN)) fun a => .cons (app a natzero) fun _ =>
        .cons (natStepSpace V a) fun _ => .nil := by
  rw [natRecA_type_eq]
  simp only [evalTele, eval_forallE, eval_app, eval_bvar, eval_const, eval_sort, push,
    List.map_nil, hN, hZ, hS, Level.eval]
  congr 1; funext a; congr 1; funext b; congr 1
  · exact natStepSpace_eq_app V a

theorem natRecBody (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V) (a b c d : V) :
    eval M φ σ (pushList [a, b, c, d] ρ) (piBody 4 natRecA.toConstantVal.type) = app a d := rfl

/-- The fits of `Nat.rec`'s full telescope. -/
theorem natRec_fits4 {u : Nat} {xs : List V} :
    FitsS (TeleS.cons (natMotiveSpace V u) fun a => .cons (app a natzero) fun _ =>
        .cons (natStepSpace V a) fun _ => .cons omega fun _ => .nil) xs ↔
      ∃ a b c d, xs = [a, b, c, d] ∧ a ∈ˢ natMotiveSpace V u ∧ b ∈ˢ app a natzero ∧
        c ∈ˢ natStepSpace V a ∧ d ∈ˢ (omega : V) := by
  constructor
  · intro h
    match xs, h with
    | [a, b, c, d], ⟨ha, hb, hc, hd, _⟩ => exact ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
  · rintro ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
    exact ⟨ha, hb, hc, hd, trivial⟩

theorem natRec_fits3 {u : Nat} {xs : List V} :
    FitsS (TeleS.cons (natMotiveSpace V u) fun a => .cons (app a natzero) fun _ =>
        .cons (natStepSpace V a) fun _ => .nil) xs ↔
      ∃ a b c, xs = [a, b, c] ∧ a ∈ˢ natMotiveSpace V u ∧ b ∈ˢ app a natzero ∧
        c ∈ˢ natStepSpace V a := by
  constructor
  · intro h
    match xs, h with
    | [a, b, c], ⟨ha, hb, hc, _⟩ => exact ⟨a, b, c, rfl, ha, hb, hc⟩
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    exact ⟨ha, hb, hc, trivial⟩

end

/-! ## The right-hand sides -/

section Rhs
variable {M : Name → List Nat → V} (hNv : M natName [] = omega) (hZv : M natZeroName [] = natzero)
  (hSv : M natSuccName [] = natSuccV V)
  (hRv : ∀ vals, M (natName.str "rec") vals = natRecV V (vals.getD 0 0))

theorem natSuccA_type_eq :
    natSuccA.toConstantVal.type = .forallE (.const natName []) (.const natName []) := rfl

include hNv hZv hSv in
theorem eval_natRecZeroRhs (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V) :
    eval M φ σ ρ natRecZeroRule.rhs =
      lamV (natMotiveSpace V (φ uN)) fun a => lamV (app a natzero) fun b =>
        lamV (natStepSpace V a) fun _ => b := by
  simp only [natRecZeroRule, eval_lam, eval_forallE, eval_app, eval_bvar, eval_const,
    eval_sort, push, List.map_nil, hNv, hZv, hSv, Level.eval, natStepSpace_eq_app]
  rfl

include hNv hZv hSv hRv in
theorem eval_natRecSuccRhs (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V) :
    eval M φ σ ρ natRecSuccRule.rhs =
      lamV (natMotiveSpace V (φ uN)) fun a => lamV (app a natzero) fun b =>
        lamV (natStepSpace V a) fun c => lamV omega fun n =>
          app (app c n) (app (app (app (app (natRecV V (φ uN)) a) b) c) n) := by
  simp only [natRecSuccRule, eval_lam, eval_forallE, eval_app, eval_bvar, eval_const,
    eval_sort, push, List.map_cons, List.map_nil, hNv, hZv, hSv, hRv, Level.eval,
    natStepSpace_eq_app, List.getD_cons_zero]
  rfl

include hNv hZv hSv in
/-- The grading of the rule prefix's three binders, read off the recursor's type. -/
theorem WD_natRecPrefix (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V)
    {b₃ : Expr}
    (h : WellDenoted M φ σ ρ natRecA.toConstantVal.type)
    (hb : ∀ a, a ∈ˢ natMotiveSpace V (φ uN) → ∀ z, z ∈ˢ app a natzero →
      ∀ s, s ∈ˢ natStepSpace V a → WellDenoted M φ σ (push s (push z (push a ρ))) b₃) :
    WellDenoted M φ σ ρ (.lam (.forallE (.const natName []) (.sort (.param uN)))
      (.lam (.app (.bvar 0) (.const natZeroName []))
        (.lam (.forallE (.const natName []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) b₃))) := by
  rw [natRecA_type_eq, WD_forallE] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  have e1 : eval M φ σ ρ (.forallE (.const natName []) (.sort (.param uN))) =
      natMotiveSpace V (φ uN) := by simp [hNv, natMotiveSpace, Level.eval]
  rw [WD_lam]
  refine ⟨h1, h2, fun a ha => ?_⟩
  rw [e1] at ha
  have h3a := h3 a (by rw [e1]; exact ha)
  rw [WD_forallE] at h3a
  obtain ⟨g1, g2, g3, -⟩ := h3a
  rw [WD_lam]
  refine ⟨g1, g2, fun z hz => ?_⟩
  have hz' : z ∈ˢ app a natzero := by simpa [hZv, push] using hz
  have h3z := g3 z hz
  rw [WD_forallE] at h3z
  obtain ⟨k1, k2, -, -⟩ := h3z
  rw [WD_lam]
  refine ⟨k1, k2, fun s hs => hb a ha z hz' s ?_⟩
  have : eval M φ σ (push z (push a ρ)) (.forallE (.const natName []) (.forallE
      (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) =
      natStepSpace V a := by
    simp only [eval_forallE, eval_app, eval_bvar, eval_const, push, List.map_nil, hNv, hSv]
    exact natStepSpace_eq_app V a
  rwa [this] at hs

include hNv hZv hSv in
theorem WD_natRecZeroRhs (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V) :
    WellDenoted M φ σ ρ natRecZeroRule.rhs :=
  WD_natRecPrefix hNv hZv hSv φ σ ρ
    (WD_natRecA_type hNv hZv hSv) fun _ _ _ _ _ _ => by simp

include hNv hZv hSv hRv in
theorem WD_natRecSuccRhs (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V) :
    WellDenoted M φ σ ρ natRecSuccRule.rhs := by
  refine WD_natRecPrefix hNv hZv hSv φ σ ρ
    (WD_natRecA_type hNv hZv hSv) fun a ha z hz s hs => ?_
  rw [WD_lam]
  simp only [eval_const, List.map_nil, hNv]
  refine ⟨by simp, IsTy_omega, fun n hn => ?_⟩
  have hR := natRecV_mem V (φ uN)
  have h1 := app_mem_piV hR ha
  have h2 := app_mem_piV h1 hz
  have h3 := app_mem_piV h2 hs
  have hMz : IsTy (app a natzero) := IsTy_of_mem_univ (natMotive_apply V ha natzero_mem)
  have hsn := app_mem_piV (B := fun k => piV (app a k) fun _ => app a (natsucc k)) hs hn
  have hrec : app (app (app (app (natRecV V (φ uN)) a) z) s) n ∈ˢ app a n :=
    app_mem_piV h3 hn
  rw [WD_app]
  refine ⟨?_, ?_, ?_⟩
  · rw [WD_app]
    exact ⟨by simp, by simp, by
      simpa [push] using appliesTo_of_mem_piV hs IsTy_omega hn⟩
  · simp only [WD_app, eval_app, eval_bvar, eval_const, push, List.map_cons, List.map_nil,
      hRv, Level.eval, List.getD_cons_zero, WD_bvar, WD_const, true_and]
    exact ⟨⟨⟨appliesTo_of_mem_piV hR IsTy_piV ha, appliesTo_of_mem_piV h1 hMz hz⟩,
      appliesTo_of_mem_piV h2 IsTy_piV hs⟩, appliesTo_of_mem_piV h3 IsTy_omega hn⟩
  · simp only [eval_app, eval_bvar, eval_const, push, List.map_cons, List.map_nil,
      hRv, Level.eval, List.getD_cons_zero]
    exact appliesTo_of_mem_piV hsn (IsTy_of_mem_univ (natMotive_apply V ha hn)) hrec

end Rhs

/-! ## The rows -/

section Rows
variable {env : Env} {M : Name → List Nat → V}
  (hZ : env.find? natZeroName = some natZeroA) (hS : env.find? natSuccName = some natSuccA)
  (hNv : M natName [] = omega) (hZv : M natZeroName [] = natzero)
  (hSv : M natSuccName [] = natSuccV V)
  (hRv : ∀ vals, M (natName.str "rec") vals = natRecV V (vals.getD 0 0))

theorem natRecA_lps : natRecA.toConstantVal.levelParams = [uN] := rfl

include hNv hZv hSv in
theorem natRecTele4At (φ : LevelParam → Nat) (l : Level) :
    teleS M φ 4 (natRecA.toConstantVal.type.instantiateLevelParams [uN] [l]) =
      .cons (natMotiveSpace V (Level.eval φ l)) fun a => .cons (app a natzero) fun _ =>
        .cons (natStepSpace V a) fun _ => .cons omega fun _ => .nil := by
  rw [teleS, evalTele_instLevels, natRecTele hNv hZv hSv]
  simp [Level.substFn]

include hNv hZv hSv in
theorem natRecTele3At (φ : LevelParam → Nat) (l : Level) :
    teleS M φ 3 (natRecA.toConstantVal.type.instantiateLevelParams [uN] [l]) =
      .cons (natMotiveSpace V (Level.eval φ l)) fun a => .cons (app a natzero) fun _ =>
        .cons (natStepSpace V a) fun _ => .nil := by
  rw [teleS, evalTele_instLevels, natRecTele3 hNv hZv hSv]
  simp [Level.substFn]

theorem natRecBodyAt (φ : LevelParam → Nat) (l : Level) (a b c d : V) :
    bodyS M φ 4 (natRecA.toConstantVal.type.instantiateLevelParams [uN] [l]) [a, b, c, d] =
      app a d := by
  rw [bodyS, piBody_instLevels, eval_instLevels]; rfl

/-- The motive's sort in `Nat.rec`'s stored type is `Sort u`. -/
theorem natRec_motiveLevel (l : Level) {pre idx : List Expr} {rest body : Expr} {u : Level}
    (hpre : (natRecA.toConstantVal.type.instantiateLevelParams [uN] [l]).stripPis 3 =
      some (pre, rest))
    (hbody : rest.stripPis (3 - 3 + 1) = some (idx, body))
    (hu : ConLeche.motiveLevel? pre (3 - 3) body = some u) (φ : LevelParam → Nat) :
    Level.eval φ u = Level.eval φ l := by
  rw [natRecA_type_eq] at hpre
  simp only [Expr.instantiateLevelParams, Expr.stripPis, Option.map, Option.some.injEq,
    Prod.mk.injEq] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  simp only [Expr.stripPis, Option.map] at hbody
  obtain ⟨rfl, rfl⟩ := hbody
  simp [ConLeche.motiveLevel?, Expr.getAppFn, Expr.piResult] at hu
  rw [← hu]; simp [Level.subst, Level.subst.go]

/-- A one-element level list. -/
theorem lvls_one {us : List Level} (h : us.length = 1) : ∃ l, us = [l] := by
  match us, h with
  | [l], _ => exact ⟨l, rfl⟩

include hNv hZv hSv in
theorem natRec_fit4At (φ : LevelParam → Nat) (l : Level) (xs : List V) (d : V)
    (hl : xs.length = 3)
    (h : FitsS (teleS M φ (3 + 1) (natRecA.toConstantVal.type.instantiateLevelParams [uN] [l]))
      (xs ++ [d])) : ∃ a b c, xs = [a, b, c] ∧ a ∈ˢ natMotiveSpace V (Level.eval φ l) ∧
        b ∈ˢ app a natzero ∧ c ∈ˢ natStepSpace V a ∧ d ∈ˢ (omega : V) := by
  rw [natRecTele4At hNv hZv hSv] at h
  obtain ⟨a, b, c, d', he, ha, hb, hc, hd⟩ := natRec_fits4.mp h
  match xs, hl, he with
  | [a₁, b₁, c₁], _, he =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, rfl, ha, hb, hc, hd⟩

include hZ hNv hZv hSv hRv in
/-- **`Nat.rec`'s `zero` row.** -/
theorem natRecZeroRowS (φ : LevelParam → Nat) :
    RecRuleLawS (env.consC natRecA) M φ natRecA.name natRecA.toConstantVal 3 3 false
      natRecZeroRule := by
  have hZ' : (env.consC natRecA).find? natZeroName = some natZeroA := by
    rw [find?_consC_ne (by decide)]; exact hZ
  have hcv : ∀ {cvj cnP cnF iT}, (env.consC natRecA).find? (RecRule.ctor natRecZeroRule) =
      some (.ctorInfo cvj cnP cnF iT) → cvj = natZeroA.toConstantVal ∧ cnP = 0 := by
    intro cvj cnP cnF iT h
    rw [show RecRule.ctor natRecZeroRule = natZeroName from rfl, hZ'] at h
    injection h with h; injection h with h1 h2
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨Nat.le_refl 3, fun us hus => ?_, fun us hus => ?_, ⟨fun _ _ _ _ _ => rfl, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := lvls_one hus
    dsimp only
    simp only [natRecA_lps]
    refine ⟨?_, fun _ _ h => absurd h (by simp [natRecZeroRule]), ?_⟩
    · rw [WD_instLevels]; exact WD_natRecZeroRhs hNv hZv hSv _ _ _
    intro cvj cnP cnF iT hfj usj xs ys hxl hyl husj _ _ _ hfR _
    obtain ⟨rfl, rfl⟩ := hcv hfj
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hyl
    obtain rfl : usj = [] := List.eq_nil_of_length_eq_zero husj
    have hc0 : ctorApp M φ natRecZeroRule [] [] = natzero := hZv
    rw [hc0] at hfR ⊢
    obtain ⟨a, b, c, rfl, ha, hb, hc, -⟩ := natRec_fit4At hNv hZv hSv φ l xs natzero hxl hfR
    have hrhs : evalS M φ (natRecZeroRule.rhs.instantiateLevelParams [uN] [l]) =
        lamV (natMotiveSpace V (Level.eval φ l)) fun a => lamV (app a natzero) fun b =>
          lamV (natStepSpace V a) fun _ => b := by
      rw [evalS, eval_instLevels, eval_natRecZeroRhs hNv hZv hSv]
      simp [Level.substFn]
    rw [hrhs]
    simp only [lv, List.map_cons, List.map_nil, show natRecA.name = natName.str "rec" from rfl,
      hRv, List.getD_cons_zero, List.take,
      List.drop, List.append_nil, List.cons_append, List.nil_append, appList, List.foldl]
    have hMz : IsTy (app a natzero) := IsTy_of_mem_univ (natMotive_apply V ha natzero_mem)
    refine ⟨?_, ?_⟩
    · rw [natRecV_app V ha hb hc natzero_mem, natrec_zero, app_lamV ha, app_lamV hb,
        app_lamV hc]
    · refine ⟨appliesTo_lamV IsTy_piV ha, ?_⟩
      rw [app_lamV ha]
      refine ⟨appliesTo_lamV hMz hb, ?_⟩
      rw [app_lamV hb]
      exact ⟨appliesTo_lamV IsTy_piV hc, trivial⟩
  · obtain ⟨l, rfl⟩ := lvls_one hus
    dsimp only
    rw [natRecA_lps]
    refine ⟨fun h => (nomatch h), fun cvj cnP cnF iT hfj => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcv hfj
    refine ⟨rfl, ?_⟩
    intro _
    refine ⟨fun _ xs a hxl hf => ?_, fun _ usj husj => ?_, fun usj _ _ => ?_⟩
    rotate_left
    · exact fun xs ys _ _ _ hfC hsp _ =>
        ⟨usj, ys, husj, by funext _; rfl, rfl, rfl, hfC, hsp, rfl⟩
    · refine ⟨fun xs a hxl hf hpt => ?_, fun xs ys _ _ _ _ _ _ _ _ _ =>
        ⟨_, [], rfl, Or.inl rfl, fun i hi => absurd hi (by omega)⟩⟩
      obtain ⟨-, -, -, -, -, -, -, ha⟩ := natRec_fit4At hNv hZv hSv φ l xs a hxl hf
      rw [hpt] at ha; exact absurd ha pt_not_mem_omega
    · obtain ⟨-, -, -, -, -, -, -, ha⟩ := natRec_fit4At hNv hZv hSv φ l xs a hxl hf
      rintro rfl; exact pt_not_mem_omega ha
  · intro us hus
    obtain ⟨l, rfl⟩ := lvls_one hus
    dsimp only
    intro cvj cnP cnF iT hfj usj husj _
    obtain ⟨rfl, rfl⟩ := hcv hfj
    obtain rfl : usj = [] := List.eq_nil_of_length_eq_zero husj
    simp only [natRecA_lps]
    intro xs ps hxl hxf hps
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hps.1
    refine ⟨fun _ _ _ => trivial, fun fs is hfl hil _ _ => ?_⟩
    obtain rfl : fs = [] := List.eq_nil_of_length_eq_zero hfl
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero hil
    have hc0 : ctorApp M φ natRecZeroRule [] ([] ++ []) = natzero := hZv
    rw [hc0]
    rw [natRecTele3At hNv hZv hSv] at hxf
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := natRec_fits3.mp hxf
    refine ⟨?_, fun pre idx rest body u hpre hbody hu => ?_⟩
    · rw [natRecTele4At hNv hZv hSv]
      exact natRec_fits4.mpr ⟨a, b, c, natzero, rfl, ha, hb, hc, natzero_mem⟩
    · rw [List.append_nil, show [a, b, c] ++ [natzero] = [a, b, c, (natzero : V)] from rfl,
        natRecBodyAt, natRec_motiveLevel l hpre hbody hu]
      exact natMotive_apply V ha natzero_mem

theorem natSuccA_lps : natSuccA.toConstantVal.levelParams = [] := rfl

include hNv in
theorem natSuccTele1 (φ : LevelParam → Nat) :
    teleS M φ 1 (natSuccA.toConstantVal.type.instantiateLevelParams [] []) =
      .cons omega fun _ => .nil := by
  rw [natSuccA_type_eq]
  simp only [Expr.instantiateLevelParams, List.map_nil, teleS, evalTele, eval_const, hNv]

include hNv in
theorem natSucc_fit1 (φ : LevelParam → Nat) {ys : List V} {k : Nat} (hk : k = 1)
    (h : FitsS (teleS M φ k (natSuccA.toConstantVal.type.instantiateLevelParams
      natSuccA.toConstantVal.levelParams [])) ys) :
    ∃ n, ys = [n] ∧ n ∈ˢ (omega : V) := by
  subst hk
  rw [natSuccA_lps, natSuccTele1 hNv] at h
  match ys, h with
  | [n], ⟨hn, _⟩ => exact ⟨n, rfl, hn⟩

include hS hNv hZv hSv hRv in
/-- **`Nat.rec`'s `succ` row** — the right-hand side mentions the recursor itself. -/
theorem natRecSuccRowS (φ : LevelParam → Nat) :
    RecRuleLawS (env.consC natRecA) M φ natRecA.name natRecA.toConstantVal 3 3 false
      natRecSuccRule := by
  have hS' : (env.consC natRecA).find? natSuccName = some natSuccA := by
    rw [find?_consC_ne (by decide)]; exact hS
  have hcv : ∀ {cvj cnP cnF iT}, (env.consC natRecA).find? (RecRule.ctor natRecSuccRule) =
      some (.ctorInfo cvj cnP cnF iT) → cvj = natSuccA.toConstantVal ∧ cnP = 0 := by
    intro cvj cnP cnF iT h
    rw [show RecRule.ctor natRecSuccRule = natSuccName from rfl, hS'] at h
    injection h with h; injection h with h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hc1 : ∀ n, n ∈ˢ (omega : V) → ctorApp M φ natRecSuccRule [] [n] = natsucc n := by
    intro n hn
    show app (M natSuccName []) n = _
    rw [hSv, natSuccV_app V hn]
  refine ⟨Nat.le_refl 3, fun us hus => ?_, fun us hus => ?_, ⟨fun _ _ _ _ _ => rfl, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := lvls_one hus
    dsimp only
    simp only [natRecA_lps]
    refine ⟨?_, fun _ _ h => absurd h (by simp [natRecSuccRule]), ?_⟩
    · rw [WD_instLevels]; exact WD_natRecSuccRhs hNv hZv hSv hRv _ _ _
    intro cvj cnP cnF iT hfj usj xs ys hxl hyl husj _ _ _ hfR hfC
    obtain ⟨rfl, rfl⟩ := hcv hfj
    obtain rfl : usj = [] := List.eq_nil_of_length_eq_zero husj
    obtain ⟨n, rfl, hn⟩ := natSucc_fit1 hNv φ (hyl.trans (by rfl)) hfC
    rw [hc1 n hn] at hfR ⊢
    obtain ⟨a, b, c, rfl, ha, hb, hc, -⟩ :=
      natRec_fit4At hNv hZv hSv φ l xs (natsucc n) hxl hfR
    have hrhs : evalS M φ (natRecSuccRule.rhs.instantiateLevelParams [uN] [l]) =
        lamV (natMotiveSpace V (Level.eval φ l)) fun a => lamV (app a natzero) fun b =>
          lamV (natStepSpace V a) fun c => lamV omega fun n =>
            app (app c n) (app (app (app (app (natRecV V (Level.eval φ l)) a) b) c) n) := by
      rw [evalS, eval_instLevels, eval_natRecSuccRhs hNv hZv hSv hRv]
      simp [Level.substFn]
    rw [hrhs]
    simp only [lv, List.map_cons, List.map_nil, show natRecA.name = natName.str "rec" from rfl,
      hRv, List.getD_cons_zero, List.take, List.drop, List.cons_append, List.nil_append,
      appList, List.foldl]
    have hMz : IsTy (app a natzero) := IsTy_of_mem_univ (natMotive_apply V ha natzero_mem)
    refine ⟨?_, ?_⟩
    · rw [natRecV_app V ha hb hc (natsucc_mem hn), natrec_succ _ _ hn, app_lamV ha, app_lamV hb,
        app_lamV hc, app_lamV hn, natRecV_app V ha hb hc hn]
    · refine ⟨appliesTo_lamV IsTy_piV ha, ?_⟩
      rw [app_lamV ha]
      refine ⟨appliesTo_lamV hMz hb, ?_⟩
      rw [app_lamV hb]
      refine ⟨appliesTo_lamV IsTy_piV hc, ?_⟩
      rw [app_lamV hc]
      exact ⟨appliesTo_lamV IsTy_omega hn, trivial⟩
  · obtain ⟨l, rfl⟩ := lvls_one hus
    dsimp only
    rw [natRecA_lps]
    refine ⟨fun h => (nomatch h), fun cvj cnP cnF iT hfj => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcv hfj
    refine ⟨rfl, ?_⟩
    intro _
    refine ⟨fun _ xs a hxl hf => ?_, fun _ usj husj => ?_, fun usj _ _ => ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, ha⟩ := natRec_fit4At hNv hZv hSv φ l xs a hxl hf
      rintro rfl; exact pt_not_mem_omega ha
    · exact fun xs ys _ _ _ hfC hsp _ =>
        ⟨usj, ys, husj, by funext _; rfl, rfl, rfl, hfC, hsp, rfl⟩
    · refine ⟨fun xs a hxl hf hpt => ?_, fun xs ys _ _ _ _ _ _ _ _ _ =>
        ⟨_, [], rfl, Or.inl rfl, fun i hi => absurd hi (by omega)⟩⟩
      obtain ⟨-, -, -, -, -, -, -, ha⟩ := natRec_fit4At hNv hZv hSv φ l xs a hxl hf
      rw [hpt] at ha; exact absurd ha pt_not_mem_omega
  · intro us hus
    obtain ⟨l, rfl⟩ := lvls_one hus
    dsimp only
    intro cvj cnP cnF iT hfj usj husj _
    obtain ⟨rfl, rfl⟩ := hcv hfj
    obtain rfl : usj = [] := List.eq_nil_of_length_eq_zero husj
    simp only [natRecA_lps]
    intro xs ps hxl hxf hps
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hps.1
    refine ⟨fun _ _ _ => trivial, fun fs is hfl hil hfit _ => ?_⟩
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero hil
    simp only [List.nil_append] at hfit ⊢
    obtain ⟨n, rfl, hn⟩ := natSucc_fit1 hNv φ hfl hfit
    rw [hc1 n hn]
    rw [natRecTele3At hNv hZv hSv] at hxf
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := natRec_fits3.mp hxf
    refine ⟨?_, fun pre idx rest body u hpre hbody hu => ?_⟩
    · rw [natRecTele4At hNv hZv hSv]
      exact natRec_fits4.mpr ⟨a, b, c, natsucc n, rfl, ha, hb, hc, natsucc_mem hn⟩
    · rw [List.append_nil, show [a, b, c] ++ [natsucc n] = [a, b, c, natsucc n] from rfl,
        natRecBodyAt, natRec_motiveLevel l hpre hbody hu]
      exact natMotive_apply V ha (natsucc_mem hn)

include hZ hS hNv hZv hSv hRv in
/-- **`Nat.rec`'s rows**, both stored rules, in the shape `EnvModelS.consNatRec` asks. -/
theorem natRecRowsS (φ : LevelParam → Nat) :
    ∀ cv mI rP isK rules, natRecA = .recInfo cv mI rP isK rules →
      ∀ rl ∈ rules, RecRuleLawS (env.consC natRecA) M φ natRecA.name cv mI rP isK rl := by
  intro cv mI rP isK rules h rl hrl
  rw [natRecA_eq] at h
  injection h with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rcases List.mem_cons.mp hrl with rfl | hr'
  · exact natRecZeroRowS hZ hNv hZv hSv hRv φ
  · rcases List.mem_cons.mp hr' with rfl | hr''
    · exact natRecSuccRowS hS hNv hZv hSv hRv φ
    · exact nomatch hr''

end Rows

end ConLeche.Model
