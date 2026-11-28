module

public import ConLeche.Model.AxiomMemS
public import ConLeche.Model.AxiomReduceS
public import ConLeche.Model.BasisConsS

public section

/-!
# The pin tier on values (task NOTERM, L4; port of `Model/AxiomPin.lean`)

`DeclAxiomRun`'s pinned branches: what each owes the cons step is a **leaf** `A : List Nat → V`
(the axiom's value at its level values) and its **membership** in the stored type's value
(`LeafMemS`).  The stored type's grading is the type run's (the inference claim, which the
harvest holds); `constTyS_of_leafMem` combines the two into the new constant's type law at the
grown model `MWith M c₀.name A`, which `EnvModelS.consS` consumes.  The tolerated skip stores
nothing and owes nothing.

| branch | leaf | membership |
|---|---|---|
| `Lean.trustCompiler` | the stored `True.intro`'s value | `True.intro`'s own type law |
| `propext` | `pt` | `propext_memV` |
| `Classical.choice` | `choiceV u` | `choice_memV` |
| `ofReduceNat`/`ofReduceBool` | `pt` | `ofReduce_memV` |

Where the harvest installs the canonical proof instead (a type the checker finds to be a
proposition), `pt` inhabits the type because the leaf does (`mem_univ_zero`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀ uN choiceA)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-- **A leaf inhabits a stored type** at every level values of its arity. -/
@[expose] def LeafMemS (M : Name → List Nat → V) (cv : ConstantVal) (A : List Nat → V) :
    Prop :=
  ∀ vals : List Nat, vals.length = cv.levelParams.length →
    A vals ∈ˢ eval M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type

/-- **The new constant's type law**, from its leaf's membership and its type's grading at the
prefix model (the type resolves in the prefix, so it reads alike in the grown model). -/
theorem constTyS_of_leafMem {M : Name → List Nat → V} {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none) {A : List Nat → V}
    (hcr : c₀.toConstantVal.type.constsResolve env = true)
    (hwd : ∀ vals : List Nat, vals.length = c₀.toConstantVal.levelParams.length →
      WellDenotedTy M (Level.assign c₀.toConstantVal.levelParams vals) σ₀ ρ₀
        c₀.toConstantVal.type)
    (hmem : LeafMemS M c₀.toConstantVal A) : ConstTyS (MWith M c₀.name A) c₀ := by
  have hag := agreeOn_MWith (M := M) A hfresh
  intro vals hl
  obtain ⟨hw, hty⟩ := hwd vals hl
  refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hw, ?_⟩, ?_⟩
  · rw [← eval_congr_M hag ρ₀ hcr]; exact hty
  · rw [← eval_congr_M hag ρ₀ hcr, MWith_self]; exact hmem vals hl

/-! ## The branches' memberships -/

/-- **`Lean.trustCompiler`**: the pin fixes the type to the stored `True`, so the stored
`True.intro`'s value inhabits it (its own type law). -/
theorem trustCompiler_leafMem (m : EnvModelS V env) {cv : ConstantVal}
    (hok : ConLeche.trustCompilerOk env cv = true) :
    LeafMemS m.M cv (fun _ => m.M ConLeche.trueIntroName []) := by
  have hokc := hok
  simp only [ConLeche.trustCompilerOk, Bool.and_eq_true] at hokc
  obtain ⟨⟨-, hTi⟩, hA⟩ := hokc
  cases hfTi : env.find? ConLeche.trueIntroName with
  | none => rw [hfTi] at hTi; exact nomatch hTi
  | some ciTi =>
  rw [hfTi] at hTi
  obtain ⟨hlpTi, htyTi⟩ : ciTi.toConstantVal.levelParams = [] ∧
      ciTi.toConstantVal.type = .const ConLeche.trueName [] := by
    cases ciTi with
    | ctorInfo cvTi nP nF =>
      match nP, nF, hTi with
      | 0, 0, hTi =>
        simp only [ConstantVal.matchesPin, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hTi
        exact ⟨hTi.1.2, hTi.2⟩
    | _ => exact nomatch hTi
  have htyA : cv.type = .const ConLeche.trueName [] := by
    simp only [ConstantVal.matchesPin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
    exact hA.2
  intro vals _
  have h := (m.const_ty _ _ hfTi [] (by rw [hlpTi]; rfl)).2
  rw [htyTi] at h
  rw [htyA]
  exact h

/-- **`propext`**: the canonical proof. -/
theorem propext_leafMem (m : EnvModelS V env) {cv : ConstantVal}
    (hok : ConLeche.stdAxiomOk env cv = true) (hn : cv.name = ConLeche.propextName) :
    LeafMemS m.M cv (fun _ => pt) :=
  fun _ _ => propext_memV m hok hn _

/-- **`Classical.choice`**: the layer's choice function at the one level value. -/
theorem choice_leafMem (m : EnvModelS V env) {cv : ConstantVal}
    (hok : ConLeche.stdAxiomOk env cv = true) (hn : cv.name = ConLeche.choiceName) :
    LeafMemS m.M cv (fun vals => choiceV V (vals.getD 0 0)) := by
  obtain ⟨-, -, -, hApin⟩ := ConLeche.Verify.nonempty_shapes hok hn
  have hlp : cv.levelParams = [uN] := by
    rw [(ConLeche.Verify.matchesPin_invT hApin).2]; rfl
  intro vals hl
  rw [hlp] at hl
  match vals, hl with
  | [u], _ =>
    have h := choice_memV m hok hn (Level.assign cv.levelParams [u])
    rw [hlp, assign_uN] at h
    rw [hlp]
    exact h

/-- **`ofReduceNat`/`ofReduceBool`**: the canonical proof. -/
theorem ofReduce_leafMem (m : EnvModelS V env) {cv : ConstantVal}
    (hok : ConLeche.ofReduceAxOk env cv = true)
    (hor : cv.name = ConLeche.ofReduceNatName ∨ cv.name = ConLeche.ofReduceBoolName) :
    LeafMemS m.M cv (fun _ => pt) :=
  fun _ _ => ofReduce_memV m hok hor _

/-- **The standard-axiom branch's leaf**: `pt` at `propext`, `choiceV` at `choice`. -/
@[expose] noncomputable def stdAxiomLeaf (n : Name) : List Nat → V :=
  if n = ConLeche.propextName then fun _ => pt else fun vals => choiceV V (vals.getD 0 0)

/-- **The standard-axiom branch's membership.** -/
theorem stdAxiom_leafMem (m : EnvModelS V env) {cv : ConstantVal}
    (hok : ConLeche.stdAxiomOk env cv = true) :
    LeafMemS m.M cv (stdAxiomLeaf cv.name) := by
  by_cases hn : cv.name = ConLeche.propextName
  · rw [stdAxiomLeaf, ite_eq_left hn]; exact propext_leafMem m hok hn
  · by_cases hn2 : cv.name = ConLeche.choiceName
    · rw [stdAxiomLeaf, ite_eq_right hn]; exact choice_leafMem m hok hn2
    · exfalso
      unfold ConLeche.stdAxiomOk at hok
      rw [ite_eq_right hn, ite_eq_right hn2] at hok
      exact nomatch hok

end ConLeche.Model
