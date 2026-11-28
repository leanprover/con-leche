module

public import ConLeche.Model.Install
public import ConLeche.Model.HarvestS
public import ConLeche.Model.NatStepS
public import ConLeche.Model.RulesS.Recompose

public section

/-!
# The capstone's business end and the claims at an environment, on values (task NOTERM, L6a)

Two deliverables:

* **the business end** (`no_constant_of_Empty`, `no_constant_of_False`): an environment model
  stores no constant of type `Empty` (or `False`).  The constant's type law (`const_ty`) puts
  its value in the value of `.const Empty []`, which is `M Empty []`; the stored `Empty` is a
  copy of its pin (`basis_pinned`), valued `∅` (`pinnedValS`).
* **the claims at an environment** (`checkSound`): the rules tier's environment inputs
  (`RulesS.RulesInputsS`) are the model's own laws plus the literal tier's rows
  (`natOpRowS_of`, `natOpHeadS_of`, L4), which hold where an unstored operation is the point
  (`OffBase`, `Model/Install.lean`); then `RulesS.checkSoundAtP5` (L3) gives the five claims.
  `harvestClaims`, `defEqClaimV`, `inferClaimV` restate them in the shapes the harvest and the
  literal installs consume (L4's names, overnight decision 2).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The rules tier's inputs -/

/-- An operation the binary row fires on is not `Eq`. -/
theorem natBinOp_ne_eq {c : Name} (hc : c ∈ ConLeche.Rules.natBinOpNames) :
    c ≠ ConLeche.eqName := by
  rintro rfl; revert hc; decide

/-- **The rules tier's environment inputs**, at a model valued as the base off the stored
names: the binary row and head of the literal tier at a stored operation (L4), and the point at
an unstored one. -/
theorem rulesInputsS_of (m : EnvModelS V env) (hoff : OffBase env m.M) (φ : Name → Nat) :
    RulesS.RulesInputsS m φ where
  nat_kinds := m.laws.basis_pinned.natKinds
  nat_op := by
    intro c wa wb r n₁ n₂ hc h₁ h₂ hr σ hg hne
    cases hs : (env.find? c).isSome with
    | true => exact natOpRowS_of m φ hc hs h₁ h₂ hr hg
    | false =>
      have hpt := hoff.pt (Option.not_isSome_iff_eq_none.mp (by simp [hs]))
        (natBinOp_ne_eq hc) []
      exact absurd (by simp only [eval_app, eval_const, List.map_nil, hpt, app_pt]) hne
  nat_op_head := by
    intro c hc hne
    cases hs : (env.find? c).isSome with
    | true => exact natOpHeadS_of m hc hs
    | false =>
      exact absurd (hoff.pt (Option.not_isSome_iff_eq_none.mp (by simp [hs]))
        (natBinOp_ne_eq hc) []) hne

/-! ## The claims -/

/-- **The five claims at an environment** (`RulesS.checkSoundAtP5`). -/
theorem checkSound (m : EnvModelS V env) (hoff : OffBase env m.M) (φ : Name → Nat) :
    WhnfCoreClaim env m.M φ ∧ WhnfClaim env m.M φ ∧ DefEqClaim env m.M φ ∧
      InferClaim env m.M φ ∧ InferClaimIO env m.M φ :=
  RulesS.checkSoundAtP5 m (rulesInputsS_of m hoff φ)

/-- The claims in the harvest's shape (`HarvestClaims`). -/
theorem harvestClaims (m : EnvModelS V env) (hoff : OffBase env m.M) (φ : Name → Nat) :
    HarvestClaims env m.M φ :=
  ⟨(checkSound m hoff φ).2.1, (checkSound m hoff φ).2.2.1, (checkSound m hoff φ).2.2.2.1⟩

/-- The definitional-equality claim in the literal installs' shape (`DefEqClaimV`). -/
theorem defEqClaimV (m : EnvModelS V env) (hoff : OffBase env m.M) (φ : Name → Nat) :
    DefEqClaimV env m.M φ :=
  (checkSound m hoff φ).2.2.1

/-- The inference claim in the literal installs' shape (`InferClaimV`). -/
theorem inferClaimV (m : EnvModelS V env) (hoff : OffBase env m.M) (φ : Name → Nat) :
    InferClaimV env m.M φ :=
  (checkSound m hoff φ).2.2.2.1

/-! ## The business end -/

/-- **The empty-pin argument, at any pinned name**: no stored constant's type is a reserved
constant without level parameters whose pinned value is `∅`.  The `Empty` and `False`
capstones are its two instances. -/
theorem no_constant_of_emptyPin (m : EnvModelS V env) {n : Name}
    (hres : ConLeche.reservedBasisNames.contains n = true)
    (hlps : (ConLeche.pinnedInfo n).toConstantVal.levelParams = [])
    (hpin : pinnedValS (V := V) n [] = some SetTheory.empty)
    {c : ConstantInfo} (hself : env.find? c.name = some c)
    (hty : c.toConstantVal.type = .const n []) : False := by
  obtain ⟨-, -, hcr, -, -⟩ := m.wf.consts c (ConLeche.Env.find?_mem hself)
  rw [hty] at hcr
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp (show (env.find? n).isSome = true from hcr)
  obtain ⟨hcopy, -, hval⟩ := m.laws.basis_pinned n ci hf hres
  have hM : m.M n [] = SetTheory.empty :=
    hval [] _ (by rw [hcopy.2.2, hlps]; rfl) hpin
  have hmem := (m.const_ty c.name c hself (c.toConstantVal.levelParams.map fun _ => 0)
    (by simp)).2
  rw [hty, eval_const, List.map_nil, hM] at hmem
  exact not_mem_empty _ hmem

/-- **The capstone's business end**: an environment model stores no constant of type
`Empty`. -/
theorem no_constant_of_Empty (m : EnvModelS V env) {c : ConstantInfo}
    (hself : env.find? c.name = some c)
    (hty : c.toConstantVal.type = .const ConLeche.emptyName []) : False :=
  no_constant_of_emptyPin m (by decide) (by decide) (by simp +decide [pinnedValS]) hself hty

/-- **The capstone's business end, about `False`.** -/
theorem no_constant_of_False (m : EnvModelS V env) {c : ConstantInfo}
    (hself : env.find? c.name = some c)
    (hty : c.toConstantVal.type = .const ConLeche.falseName []) : False :=
  no_constant_of_emptyPin m (by decide) (by decide) (by simp +decide [pinnedValS]) hself hty

end ConLeche.Model
