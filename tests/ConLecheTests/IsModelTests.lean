module

public import ConLeche.IsModel
public import ConLeche.Semantics.IsModelBasis
public import ConLecheTests.IotaEqTests

public section

/-!
# What a model of a stream says (task #617)

Two demonstrations over the public notion `IsModel` (`ConLeche/IsModel.lean`), read off the
stream's own records, with nothing of the environment the checker builds:

* `T_a_ne_T_b`: in every model of a stream holding `inductive T | a | b` with its recursor,
  `T.a` and `T.b` are different sets.  The recursor's two rules hold (`RuleHolds`, read off
  `T.rec`'s own type); at the motive `fun _ => Prop` and the minors `False` (`∅`) and `True`
  (`{pt}`) they make `T.rec` send `T.a` to `∅` and `T.b` to `{pt}`.
* `no_model`: no model of a stream that also holds `def f : T := T.a`, the prelude's `Eq` and
  the hole `t : f = T.b` (an axiom of its statement) exists: `f` is what its value denotes, `Eq`
  is equality (`IsModel.eq_eqv`), so the hole's type is `eqv ⟦T.a⟧ ⟦T.b⟧`, which is empty.  The fixtures
  `CmpHomeA`/`CmpHomeC` use `def f : Nat := 3` and `t : f = 5`; the argument is the same, with
  `Nat.rec`'s rules in place of `T.rec`'s.
-/

namespace ConLeche.IsModelTest

open BasisDSL SetTheory ConLeche.SetModel ConLeche.IotaEqTest

universe w
variable {V : Type w} [SetTheory V]

/-! ### The attack's constants (task #613)

The shape of the `CmpHomeA`/`CmpHomeC` fixtures: a module defines `f` without exposing its body,
and the challenge imports it and has a hole whose statement contradicts `f`'s value.  A solution
that redeclares `f` with another value, or any other solution, must not be accepted. -/

/-- `f`. -/
@[expose] def fN : Name := bn "f"
/-- The hole `t`. -/
@[expose] def holeN : Name := bn "t"
/-- `f : T`. -/
@[expose] def fCV : ConstantVal := ⟨fN, [], cnst tN⟩
/-- The level `1`: `T : Type`. -/
@[expose] def l1 : Level := .succ .zero
/-- `@Eq.{1} T f T.b`. -/
@[expose] def holeTy : Expr := ap3 (cnst eqName [l1]) (cnst tN) (cnst fN) (cnst tbN)
/-- The hole's statement, `t : f = T.b`. -/
@[expose] def holeCV : ConstantVal := ⟨holeN, [], holeTy⟩

/-- `T : Type`. -/
@[expose] def tCV : ConstantVal := ⟨tN, [], srt (.succ .zero)⟩

/-- The block `inductive T | a | b` with its recursor, as a stream carries it. -/
@[expose] def tBlock : List ConstantInfo :=
  [.indInfo tCV {}, .ctorInfo taCV 0 0 tN, .ctorInfo tbCV 0 0 tN,
    .recInfo trecCV 3 3 false [ruleA, ruleB]]

/-- The block's declaration. -/
@[expose] def tDecl : Declaration := .indDecl tBlock 0

/-- The block's records are its constants: the recursor's major is `T`, a type former of the
block, so its rules fire `.plain`, as they are written. -/
theorem tDecl_records : tDecl.constants = tBlock := by rfl

/-- The rules' equations read off `T.rec`'s own type: its minor premises `motive T.a` and
`motive T.b`, by position. -/
theorem iotaEqOf_ruleA : iotaEqOf trecCV 3 3 0 ruleA = some (tEq taN ruleA.rhs) := by rfl

theorem iotaEqOf_ruleB : iotaEqOf trecCV 3 3 1 ruleB = some (tEq tbN ruleB.rhs) := by rfl

/-- The level assignment `T.rec.{1}` is read at. -/
abbrev φ1 : LevelParam → Nat := Level.assign [uN] [1]

/-- **In every model of a stream holding `T`, `T.a` and `T.b` are different sets.** -/
theorem T_a_ne_T_b {ds : List Declaration} {model : Name → List Nat → V}
    (h : IsModel V model (· ∈ constantsOf ds)) (hT : tDecl ∈ ds) :
    model taN [] ≠ model tbN [] := by
  intro hab
  have hrec : ∀ c ∈ tBlock, ModelOf model c := fun c hc =>
    h c (List.mem_flatMap.2 ⟨tDecl, hT, by rw [tDecl_records]; exact hc⟩)
  -- the constructors
  have hTa : model taN [] ∈ˢ model tN [] :=
    (hrec (.ctorInfo taCV 0 0 tN) (by simp [tBlock]) [] rfl).1
  have hTb : model tbN [] ∈ˢ model tN [] :=
    (hrec (.ctorInfo tbCV 0 0 tN) (by simp [tBlock]) [] rfl).1
  -- the rules, at the motive `fun _ => Prop` and the minors `∅` and `{pt}`
  obtain ⟨-, hrules⟩ := hrec (.recInfo trecCV 3 3 false [ruleA, ruleB]) (by simp [tBlock]) [1] rfl
  let m : V := lamV (model tN []) fun _ => univ 0
  have hm : m ∈ˢ piV (model tN []) (fun _ => (univ 1 : V)) :=
    lamV_mem (fun _ _ => univ_mem_univ 0) (fun _ _ => IsTy_of_mem_univ (univ_mem_univ 1))
  have hmc : ∀ c, c ∈ˢ model tN [] → app m c = univ 0 := fun c hc => app_lamV hc
  have hmA : (empty : V) ∈ˢ app m (model taN []) := by rw [hmc _ hTa]; exact empty_mem_univ 0
  have hmB : (unitSet : V) ∈ˢ app m (model tbN []) := by rw [hmc _ hTb]; exact unitSet_mem_univ 0
  -- a rule's equation there: `T.rec` at the constructor is the selected minor
  have hrm : m ∈ˢ Expr.eval model φ1 σ₀ ρ₀ tMotive := by
    simp only [tMotive, piA, srt, cnst, u, eval_forallE, eval_const, eval_sort, List.map_nil,
      Level.eval, φ1, Level.assign, ite_true]
    exact hm
  have hrmA : (empty : V) ∈ˢ Expr.eval model φ1 σ₀ (push m ρ₀) tMinA := by
    simp only [tMinA, bv, cnst, eval_app, eval_bvar, eval_const, push, List.map_nil]
    exact hmA
  have hrmB : (unitSet : V) ∈ˢ Expr.eval model φ1 σ₀ (push empty (push m ρ₀)) tMinB := by
    simp only [tMinB, bv, cnst, eval_app, eval_bvar, eval_const, push, List.map_nil]
    exact hmB
  have hrm' : m ∈ˢ Expr.eval model φ1 σ₀ (push unitSet (push empty (push m ρ₀))) tMotive := by
    simp only [tMotive, piA, srt, cnst, u, eval_forallE, eval_const, eval_sort, List.map_nil,
      Level.eval, φ1, Level.assign, ite_true]
    exact hm
  have hrmA' : (empty : V) ∈ˢ
      Expr.eval model φ1 σ₀ (push m (push unitSet (push empty (push m ρ₀)))) tMinA := by
    simp only [tMinA, bv, cnst, eval_app, eval_bvar, eval_const, push, List.map_nil]
    exact hmA
  have hrmB' : (unitSet : V) ∈ˢ
      Expr.eval model φ1 σ₀ (push empty (push m (push unitSet (push empty (push m ρ₀))))) tMinB := by
    simp only [tMinB, bv, cnst, eval_app, eval_bvar, eval_const, push, List.map_nil]
    exact hmB
  have hrStep : ∀ body : Expr,
      app (app (app (Expr.eval model φ1 σ₀ (push unitSet (push empty (push m ρ₀)))
          (lm "motive" tMotive <| lm "a" tMinA <| lm "b" tMinB <| body))
        m) empty) unitSet =
      Expr.eval model φ1 σ₀
        (push unitSet (push empty (push m (push unitSet (push empty (push m ρ₀)))))) body := by
    intro body
    simp only [lm]
    rw [eval_lam, app_lamV hrm', eval_lam, app_lamV hrmA', eval_lam, app_lamV hrmB']
  have ha : Expr.eval model φ1 σ₀ (push unitSet (push empty (push m ρ₀))) (tEq taN ruleA.rhs).lhs =
      Expr.eval model φ1 σ₀ (push unitSet (push empty (push m ρ₀))) (tEq taN ruleA.rhs).rhs :=
    hrules 0 ruleA rfl _ iotaEqOf_ruleA m hrm empty hrmA unitSet hrmB
  have hb : Expr.eval model φ1 σ₀ (push unitSet (push empty (push m ρ₀))) (tEq tbN ruleB.rhs).lhs =
      Expr.eval model φ1 σ₀ (push unitSet (push empty (push m ρ₀))) (tEq tbN ruleB.rhs).rhs :=
    hrules 1 ruleB rfl _ iotaEqOf_ruleB m hrm empty hrmA unitSet hrmB
  have hφu : Level.eval φ1 u = 1 := rfl
  simp only [tEq, Expr.mkAppN, cnst, bv, eval_app, eval_const, eval_bvar, push, List.map_cons,
    List.map_nil, hφu] at ha hb
  rw [ruleA, rule, hrStep] at ha
  rw [ruleB, rule, hrStep] at hb
  simp only [bv, eval_bvar, push] at ha hb
  rw [hab, hb] at ha
  exact not_mem_empty _ (ha ▸ pt_mem_unitSet)

/-- **No model of the attack's stream**: `T`, `Eq`, `def f : T := T.a` and the hole
`t : f = T.b`.  `f` is `T.a`, `Eq` is equality, so the hole's type is `eqv ⟦T.a⟧ ⟦T.b⟧`, empty
by `T_a_ne_T_b`. -/
theorem no_model {ds : List Declaration} {model : Name → List Nat → V}
    (h : IsModel V model (· ∈ constantsOf ds)) (hT : tDecl ∈ ds) (hE : DeclaresEq (· ∈ constantsOf ds)) {hint : ReducibilityHint}
    (hf : Declaration.defnDecl fCV (cnst taN) hint ∈ ds)
    (ht : Declaration.axiomDecl holeCV ∈ ds) : False := by
  have hTm : model tN [] ∈ˢ (univ 1 : V) :=
    (h (.indInfo tCV {}) (List.mem_flatMap.2 ⟨tDecl, hT, by rw [tDecl_records]; simp [tBlock]⟩) [] rfl).1
  have hTb : model tbN [] ∈ˢ model tN [] :=
    (h (.ctorInfo tbCV 0 0 tN) (List.mem_flatMap.2 ⟨tDecl, hT, by rw [tDecl_records]; simp [tBlock]⟩) [] rfl).1
  -- `f` is what its value denotes
  have hfr : ConstantInfo.defnInfo fCV (cnst taN) hint ∈ (Declaration.defnDecl fCV (cnst taN) hint).constants := by
    simp only [Declaration.constants]
    rw [ite_eq_right (by decide)]
    exact List.mem_singleton_self _
  obtain ⟨hfm, hfv⟩ := h _ (List.mem_flatMap.2 ⟨_, hf, hfr⟩) [] rfl
  change model fN [] ∈ˢ model tN [] at hfm
  change model fN [] = model taN [] at hfv
  -- the hole's type is the truth value of `f = T.b`
  have hhr : ConstantInfo.axiomInfo holeCV ∈ (Declaration.axiomDecl holeCV).constants := by
    simp only [Declaration.constants]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    exact List.mem_singleton_self _
  have hh := (h _ (List.mem_flatMap.2 ⟨_, ht, hhr⟩) [] rfl).1
  change model holeN [] ∈ˢ app (app (app (model eqName [1]) (model tN [])) (model fN []))
    (model tbN []) at hh
  rw [IsModel.eq_eqv h hE hTm hfm hTb] at hh
  exact T_a_ne_T_b h hT (hfv.symm.trans (eq_of_mem_eqv hh))

end ConLeche.IsModelTest
