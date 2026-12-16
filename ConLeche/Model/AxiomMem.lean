module

public import ConLeche.Verify.StdAxiomPin
public import ConLeche.Model.Env.EnvModel
import ConLeche.SetModel.Truth

public section

/-!
# The pinned axioms' memberships on values (task NOTERM, L4; port of `Model/AxiomMem.lean`)

The standard axioms' forcing arguments at the model's values.  `matchesPin` is plain equality,
so a pinned axiom's stored type, and its stored companions' (`Iff`, `Iff.rec`, …), are the
pins' on the nose (the shape lemmas below).  A stored companion's value inhabits its stored
type's value (`EnvModel.const_ty`), and the type's value is computed by `eval`'s clauses, so
elimination is `app_mem_piV` and the motive's β is `app_lamV`.  There is no reading to
compute, no closedness and no leaf grading.

The minor is not built positively: see `iff_forces_eqV` (`Classical.byContradiction` on
`A = B` makes the minor's binders vacuous, so the stored `Iff.intro` never appears).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀ uN eqName iffName
  iffIntroName iffRecName iffRecA propextA propextName nonemptyName nonemptyIntroName
  nonemptyRecName nonemptyA nonemptyIntroA nonemptyRecA choiceA choiceName)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The pinned shapes -/

/-- The stored `Iff.rec`'s shape. -/
theorem iffRec_type_eq {ty : Expr} (h : ty = iffRecA.toConstantVal.type) :
    ty = .forallE (.sort .zero)
        (.forallE (.sort .zero)
          (.forallE
            (.forallE
              (.app (.app (.const iffName []) (.bvar 1)) (.bvar 0))
              (.sort (.param uN)))
            (.forallE
              (.forallE (.forallE (.bvar 2) (.bvar 2))
                (.forallE (.forallE (.bvar 2) (.bvar 4))
                  (.app (.bvar 2)
                    (.app (.app (.app (.app (.const iffIntroName [])
                      (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)))))
              (.forallE
                (.app (.app (.const iffName []) (.bvar 3)) (.bvar 2))
                (.app (.bvar 2) (.bvar 0)))))) := by
  simp only [iffRecA, ConstantInfo.toConstantVal] at h
  subst h
  rfl

/-- `propext`'s pinned type. -/
theorem propext_type_eq {ty : Expr} (h : ty = propextA.type) :
    ty = .forallE (.sort .zero)
        (.forallE (.sort .zero)
          (.forallE
            (.app (.app (.const iffName []) (.bvar 1)) (.bvar 0))
            (.app (.app (.app (.const eqName [.succ .zero])
                (.sort .zero)) (.bvar 2)) (.bvar 1)))) := by
  simp only [propextA] at h
  subst h
  rfl

/-- The stored `Nonempty`'s shape. -/
theorem nonempty_type_eq {ty : Expr} (h : ty = nonemptyA.toConstantVal.type) :
    ty = .forallE (.sort (.param uN)) (.sort .zero) := by
  simp only [nonemptyA, ConstantInfo.toConstantVal] at h
  subst h
  rfl

/-- The stored `Nonempty.intro`'s shape. -/
theorem nonemptyIntro_type_eq {ty : Expr} (h : ty = nonemptyIntroA.toConstantVal.type) :
    ty = .forallE (.sort (.param uN))
      (.forallE (.bvar 0) (.app (.const nonemptyName [.param uN]) (.bvar 1))) := by
  simp only [nonemptyIntroA, ConstantInfo.toConstantVal] at h
  subst h
  rfl

/-- The stored `Nonempty.rec`'s shape. -/
theorem nonemptyRec_type_eq {ty : Expr} (h : ty = nonemptyRecA.toConstantVal.type) :
    ty = .forallE (.sort (.param uN))
        (.forallE
          (.forallE (.app (.const nonemptyName [.param uN]) (.bvar 0)) (.sort .zero))
          (.forallE
            (.forallE (.bvar 1)
              (.app (.bvar 1)
                (.app (.app (.const nonemptyIntroName [.param uN]) (.bvar 2)) (.bvar 0))))
            (.forallE
              (.app (.const nonemptyName [.param uN]) (.bvar 2))
              (.app (.bvar 2) (.bvar 0))))) := by
  simp only [nonemptyRecA, ConstantInfo.toConstantVal] at h
  subst h
  rfl

/-- `Classical.choice`'s pinned type. -/
theorem choice_type_eq {ty : Expr} (h : ty = choiceA.type) :
    ty = .forallE (.sort (.param uN))
        (.forallE (.app (.const nonemptyName [.param uN]) (.bvar 0)) (.bvar 1)) := by
  simp only [choiceA] at h
  subst h
  rfl

/-- The one-parameter assignment at its parameter. -/
theorem assign_uN (u : Nat) : Level.assign [uN] [u] uN = u := by simp [Level.assign]

/-! ## `Iff` forces equality -/

/-- **A member of `Iff A B` identifies the propositions `A` and `B`.**  The stored `Iff.rec`
at the level `0`, the constantly-`eqv A B` motive, and a vacuous minor. -/
theorem iff_forces_eqV (m : EnvModel V env)
    {cvIr : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List ConLeche.RecRule}
    (hfIr : env.find? iffRecName = some (.recInfo cvIr mI rP isK rules))
    (hlpIr : cvIr.levelParams = iffRecA.toConstantVal.levelParams)
    (htyIr : cvIr.type = iffRecA.toConstantVal.type)
    {A B w : V} (hA : A ∈ˢ (univ 0 : V)) (hB : B ∈ˢ (univ 0 : V))
    (hw : w ∈ˢ app (app (m.M iffName []) A) B) : A = B := by
  refine Classical.byContradiction fun hne => ?_
  have hmem : m.M iffRecName [0] ∈ˢ
      eval m.M (Level.assign cvIr.levelParams [0]) σ₀ ρ₀ cvIr.type :=
    (m.const_ty _ _ hfIr [0] (by show [0].length = cvIr.levelParams.length; rw [hlpIr]; rfl)).2
  rw [iffRec_type_eq htyIr, hlpIr] at hmem
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval, show iffRecA.toConstantVal.levelParams = [uN] from rfl, assign_uN] at hmem
  let I := app (app (m.M iffName []) A) B
  let Mo : V := lamV I fun _ => eqv A B
  have hMo : Mo ∈ˢ piV I fun _ => (univ 0 : V) :=
    lamV_mem (fun _ _ => eqv_mem_univ A B) fun _ _ => IsTy_univ 0
  let Mi : V := lamV (piV A fun _ => B) fun _ => lamV (piV B fun _ => A) fun _ => pt
  have h1 := app_mem_piV hmem hA
  have h2 := app_mem_piV h1 hB
  have h3 := app_mem_piV h2 hMo
  have hMi : Mi ∈ˢ piV (piV A fun _ => B) fun f => piV (piV B fun _ => A) fun g =>
      app Mo (app (app (app (app (m.M iffIntroName []) A) B) f) g) := by
    refine lamV_mem (fun x hx => ?_) fun _ _ => IsTy_piV
    exact lamV_mem (fun y hy => absurd (prop_eq_of_impls hA hB hx hy) hne)
      fun y hy => absurd (prop_eq_of_impls hA hB hx hy) hne
  have h4 := app_mem_piV h3 hMi
  have h5 := app_mem_piV h4 hw
  rw [show app Mo w = eqv A B from app_lamV hw] at h5
  exact hne (eq_of_mem_eqv h5)

/-! ## `propext` -/

/-- **`propext`'s canonical proof inhabits its stored type's value**, at every level
assignment.  Every fibre is a truth value; the innermost is the `Eq` spine, whose value is
`eq_law`'s, and `iff_forces_eqV` supplies the equation. -/
theorem propext_memV (m : EnvModel V env) {cv : ConstantVal}
    (hok : ConLeche.stdAxiomOk env cv = true) (hn : cv.name = propextName)
    (φ : Name → Nat) : (pt : V) ∈ˢ eval m.M φ σ₀ ρ₀ cv.type := by
  obtain ⟨hEq, -, -, ⟨cvIr, mI, rP, isK, rules, hfIr, hlpIr, htyIr⟩, hApin⟩ :=
    ConLeche.Verify.iff_shapes hok hn
  have hApinT : cv.type = propextA.type := by
    simp only [ConstantVal.matchesPin, Bool.and_eq_true, beq_iff_eq] at hApin
    exact hApin.2
  obtain ⟨ciE, hfE, hlE⟩ := m.laws.basis_pinned.eqStored hEq
  have hQ : ∀ A B : V, A ∈ˢ (univ 0 : V) → B ∈ˢ (univ 0 : V) →
      app (app (app (m.M eqName [1]) (univ 0)) A) B = eqv A B := fun A B hA hB =>
    (m.laws.eq_law ciE _ hfE hlE 1 (univ 0) A B (univ_mem_univ 0) hA hB).1
  rw [propext_type_eq hApinT]
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval]
  refine pt_mem_piV_truth fun A hA =>
    ⟨piV_mem_univZero_of fun B hB => piV_mem_univZero_of fun w hw => ?_,
     pt_mem_piV_truth fun B hB =>
      ⟨piV_mem_univZero_of fun w hw => ?_, pt_mem_piV_truth fun w hw => ⟨?_, ?_⟩⟩⟩
  all_goals rw [hQ A B hA hB]
  any_goals exact eqv_mem_univZero A B
  rw [iff_forces_eqV m hfIr hlpIr htyIr hA hB hw]
  exact pt_mem_eqv_self B

/-! ## The stored `Nonempty` family -/

/-- The value of `Nonempty A` is a truth value. -/
theorem nonempty_app_memV (m : EnvModel V env)
    {cvN : ConstantVal} {capsN : ConLeche.IndCaps}
    (hfN : env.find? nonemptyName = some (.indInfo cvN capsN))
    (hlpN : cvN.levelParams = nonemptyA.toConstantVal.levelParams)
    (htyN : cvN.type = nonemptyA.toConstantVal.type)
    {u : Nat} {A : V} (hA : A ∈ˢ (univ u : V)) :
    app (m.M nonemptyName [u]) A ∈ˢ (univ 0 : V) := by
  have hmem : m.M nonemptyName [u] ∈ˢ
      eval m.M (Level.assign cvN.levelParams [u]) σ₀ ρ₀ cvN.type :=
    (m.const_ty _ _ hfN [u] (by show [u].length = cvN.levelParams.length; rw [hlpN]; rfl)).2
  rw [nonempty_type_eq htyN, hlpN] at hmem
  simp only [eval_forallE, eval_sort, Level.eval,
    show nonemptyA.toConstantVal.levelParams = [uN] from rfl, assign_uN] at hmem
  exact app_mem_piV hmem hA

/-- The value of `Nonempty.intro A a` inhabits `Nonempty A`. -/
theorem nonemptyIntro_app_memV (m : EnvModel V env)
    {cvNi : ConstantVal} {Ti : Name}
    (hfNi : env.find? nonemptyIntroName = some (.ctorInfo cvNi 1 1 Ti))
    (hlpNi : cvNi.levelParams = nonemptyIntroA.toConstantVal.levelParams)
    (htyNi : cvNi.type = nonemptyIntroA.toConstantVal.type)
    {u : Nat} {A a : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A) :
    app (app (m.M nonemptyIntroName [u]) A) a ∈ˢ app (m.M nonemptyName [u]) A := by
  have hmem : m.M nonemptyIntroName [u] ∈ˢ
      eval m.M (Level.assign cvNi.levelParams [u]) σ₀ ρ₀ cvNi.type :=
    (m.const_ty _ _ hfNi [u]
      (by show [u].length = cvNi.levelParams.length; rw [hlpNi]; rfl)).2
  rw [nonemptyIntro_type_eq htyNi, hlpNi] at hmem
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval, show nonemptyIntroA.toConstantVal.levelParams = [uN] from rfl,
    assign_uN] at hmem
  have h1 := app_mem_piV hmem hA
  exact app_mem_piV h1 ha

/-- **A member of `Nonempty A` forces `A` inhabited**: the stored `Nonempty.rec` at the
constantly-`∅` motive, whose minor is vacuous over an empty `A`. -/
theorem nonempty_forcesV (m : EnvModel V env)
    {cvNr : ConstantVal} {mI rP : Nat} {isK : Bool} {rulesN : List ConLeche.RecRule}
    (hfNr : env.find? nonemptyRecName = some (.recInfo cvNr mI rP isK rulesN))
    (hlpNr : cvNr.levelParams = nonemptyRecA.toConstantVal.levelParams)
    (htyNr : cvNr.type = nonemptyRecA.toConstantVal.type)
    {u : Nat} {A h : V} (hA : A ∈ˢ (univ u : V))
    (hh : h ∈ˢ app (m.M nonemptyName [u]) A) : ∃ x, x ∈ˢ A := by
  refine Classical.byContradiction fun hno => ?_
  have hmem : m.M nonemptyRecName [u] ∈ˢ
      eval m.M (Level.assign cvNr.levelParams [u]) σ₀ ρ₀ cvNr.type :=
    (m.const_ty _ _ hfNr [u]
      (by show [u].length = cvNr.levelParams.length; rw [hlpNr]; rfl)).2
  rw [nonemptyRec_type_eq htyNr, hlpNr] at hmem
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval, show nonemptyRecA.toConstantVal.levelParams = [uN] from rfl,
    assign_uN] at hmem
  let N := app (m.M nonemptyName [u]) A
  let Mo : V := lamV N fun _ => (empty : V)
  have hMo : Mo ∈ˢ piV N fun _ => (univ 0 : V) :=
    lamV_mem (fun _ _ => empty_mem_univ 0) fun _ _ => IsTy_univ 0
  have h1 := app_mem_piV hmem hA
  have h2 := app_mem_piV h1 hMo
  have hMi : (lamV A fun _ => (empty : V)) ∈ˢ
      piV A fun a => app Mo (app (app (m.M nonemptyIntroName [u]) A) a) :=
    lamV_mem (fun v hv => absurd ⟨v, hv⟩ hno) fun v hv => absurd ⟨v, hv⟩ hno
  have h3 := app_mem_piV h2 hMi
  have h4 := app_mem_piV h3 hh
  rw [show app Mo h = empty from app_lamV hh] at h4
  exact not_mem_empty _ h4

/-- **The two domains agree**: the layer's `¬¬A` and the stored `Nonempty A` are
propositions with the same inhabitation. -/
theorem dneg_eq_nonemptyV (m : EnvModel V env)
    {cvN : ConstantVal} {capsN : ConLeche.IndCaps}
    {cvNi cvNr : ConstantVal} {Ti : Name} {mI rP : Nat} {isK : Bool}
    {rulesN : List ConLeche.RecRule}
    (hfN : env.find? nonemptyName = some (.indInfo cvN capsN))
    (hlpN : cvN.levelParams = nonemptyA.toConstantVal.levelParams)
    (htyN : cvN.type = nonemptyA.toConstantVal.type)
    (hfNi : env.find? nonemptyIntroName = some (.ctorInfo cvNi 1 1 Ti))
    (hlpNi : cvNi.levelParams = nonemptyIntroA.toConstantVal.levelParams)
    (htyNi : cvNi.type = nonemptyIntroA.toConstantVal.type)
    (hfNr : env.find? nonemptyRecName = some (.recInfo cvNr mI rP isK rulesN))
    (hlpNr : cvNr.levelParams = nonemptyRecA.toConstantVal.levelParams)
    (htyNr : cvNr.type = nonemptyRecA.toConstantVal.type)
    {u : Nat} {A : V} (hA : A ∈ˢ (univ u : V)) :
    dnegSpace V A = app (m.M nonemptyName [u]) A := by
  have hNE := nonempty_app_memV m hfN hlpN htyN hA
  have hdn : dnegSpace V A ∈ˢ (univ 0 : V) := by
    rw [univ_zero, dnegSpace]; exact piR_zero_mem_univZero
  refine prop_ext hdn hNE (fun hpt => ?_) (fun hpt => ?_)
  · obtain ⟨x, hx⟩ := exists_mem_of_dneg V hpt
    have hi := nonemptyIntro_app_memV m hfNi hlpNi htyNi hA hx
    rwa [mem_univ_zero hNE hi] at hi
  · obtain ⟨x, hx⟩ := nonempty_forcesV m hfNr hlpNr htyNr hA hpt
    rw [dnegSpace]
    exact pt_mem_piR_zero fun g hg =>
      absurd (app_mem_piR hg hx (fun _ _ _ => univ_zero (V := V) ▸ empty_mem_univ 0))
        (not_mem_empty _)

/-! ## `Classical.choice` -/

/-- **`Classical.choice`'s value inhabits its stored type's value** at every level
assignment: `dneg_eq_nonemptyV` identifies the witness's double-negation domain with the
stored `Nonempty`. -/
theorem choice_memV (m : EnvModel V env) {cv : ConstantVal}
    (hok : ConLeche.stdAxiomOk env cv = true) (hn : cv.name = choiceName)
    (φ : Name → Nat) : choiceV V (φ uN) ∈ˢ eval m.M φ σ₀ ρ₀ cv.type := by
  obtain ⟨⟨cvN, capsN, hfN, hlpN, htyN⟩, ⟨cvNi, _, hfNi, hlpNi, htyNi⟩,
    ⟨cvNr, mI, rP, isK, rulesN, hfNr, hlpNr, htyNr⟩, hApin⟩ :=
    ConLeche.Verify.nonempty_shapes hok hn
  have hApinT : cv.type = choiceA.type := by
    simp only [ConstantVal.matchesPin, Bool.and_eq_true, beq_iff_eq] at hApin
    exact hApin.2
  rw [choice_type_eq hApinT, eval_forallE, eval_sort, Level.eval, choiceV]
  refine lamV_mem (fun A hA => ?_) fun _ _ => IsTy_piV
  rw [eval_forallE]
  have hdom : eval m.M φ σ₀ (push A ρ₀) (.app (.const nonemptyName [.param uN]) (.bvar 0)) =
      dnegSpace V A := by
    simp only [eval_app, eval_const, eval_bvar, push, List.map, Level.eval]
    exact (dneg_eq_nonemptyV m hfN hlpN htyN hfNi hlpNi htyNi hfNr hlpNr htyNr hA).symm
  rw [piV_ext (B' := fun _ => A) hdom (fun _ _ => by simp only [eval_bvar, push])]
  exact lamV_mem (fun _ hh => app_univChoiceFn_mem hA (exists_mem_of_dneg V hh))
    fun _ _ => IsTy_of_mem_univ hA

end ConLeche.Model
