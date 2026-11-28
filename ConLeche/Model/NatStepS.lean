module

public import ConLeche.Model.NatWfS
public import ConLeche.Rules.Rel

public section

/-!
# The literal tier's semantic rows on values (task NOTERM, L4; port of `Model/NatStep.lean`)

`Model/Rules/Inputs.lean`'s `NatSuccRow`, `NatOpRow` and `NatOpHead`, restated without a
reading: the subject's grading is a premise on `Sem.WellDenoted`, and the conclusion is the
reduct's grading and the equality of the two values, at every free-variable and bound-variable
valuation.  The rules tier (`Model/RulesS`, L3) reads them in `Red.natSucc_sound`/
`Red.natOp_sound`; the three theorems below prove them for every `EnvModelS`.

What went: `denote_rawNatLit`, `denote_head` and the `denote_app_inv` inversions — `eval` is
total and reads a literal argument as its numeral directly (`eval_rawNatLit`).  What stays: the
fourteen-way case split, and each operation's closed form (`Model/NatSemS.lean`,
`Model/NatWfS.lean`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo natLitVal natName natZeroName natSuccName
  boolTrueName boolFalseName natLitSupported natOpResult)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The rows -/

/-- **The successor acceleration's semantic row**: at a literal argument, `Nat.succ` applied to
it is the next literal, graded. -/
@[expose] def NatSuccRowS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {σ : Nat → V} {ρ : Nat → V} {w : Expr} {n : Nat},
    natLitSupported env = true → ConLeche.rawNatLit? w = some n →
    WellDenoted M φ σ ρ (.app (.const natSuccName []) w) →
    WellDenoted M φ σ ρ (.lit (.natVal (n + 1))) ∧
      eval M φ σ ρ (.app (.const natSuccName []) w) = eval M φ σ ρ (.lit (.natVal (n + 1)))

/-- **The binary acceleration's semantic row**: a stored operation on two literal arguments is
its `natOpResult`, graded. -/
@[expose] def NatOpRowS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {σ : Nat → V} {ρ : Nat → V} {c : Name} {wa wb r : Expr} {n₁ n₂ : Nat},
    c ∈ ConLeche.Rules.natBinOpNames → (env.find? c).isSome = true →
    ConLeche.rawNatLit? wa = some n₁ → ConLeche.rawNatLit? wb = some n₂ →
    natOpResult c n₁ n₂ = some r →
    WellDenoted M φ σ ρ (.app (.app (.const c []) wa) wb) →
    WellDenoted M φ σ ρ r ∧ eval M φ σ ρ (.app (.app (.const c []) wa) wb) = eval M φ σ ρ r

/-- **The binary acceleration's head**: a stored operation the rule fires on is a member of a
function space over the stored `Nat` of a function space over it, and the literal basis is
stored.  `Red.natOp_sound` reads the domains off it. -/
@[expose] def NatOpHeadS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ {c : Name}, c ∈ ConLeche.Rules.natBinOpNames → (env.find? c).isSome = true →
    natLitSupported env = true ∧
    ∃ (b₁ b₂ : Nat) (X : V),
      M c [] ∈ˢ piR b₁ (M natName []) (fun _ => piR b₂ (M natName []) (fun _ => X))

/-! ## The pieces the rows read -/

/-- Whatever `rawNatLit?` accepts reads as the numeral it reports. -/
theorem eval_rawNatLit (M : Name → List Nat → V) (φ : Name → Nat) (σ ρ : Nat → V) {a : Expr}
    {n : Nat} (h : ConLeche.rawNatLit? a = some n) : eval M φ σ ρ a = natLitVal M n := by
  match a, h with
  | .lit (.natVal k), h =>
    obtain rfl : k = n := Option.some.inj h
    rfl
  | .const c [], h =>
    simp only [ConLeche.rawNatLit?] at h
    split at h
    · next hc =>
      subst hc
      obtain rfl : (0 : Nat) = n := Option.some.inj h
      rfl
    · exact nomatch h

/-- The pinned binary type's syntactic shape (the `natOpTyPinned` else-branch, unpacked; the
model-free half of `Model/NatEqs.lean`'s `natOpTyPinned_shape_bin`, here only its codomain's
shape). -/
theorem natOpTyPinned_binS {env' : Env} {c : Name} {ty : Expr}
    (hnu : ¬(c = ConLeche.natPredName))
    (h : ConLeche.natOpTyPinned env' c ty = true) :
    ∃ codN, ty = .forallE (.const natName []) (.forallE (.const natName []) (.const codN [])) := by
  unfold ConLeche.natOpTyPinned at h
  split at h
  · next hc => exact absurd hc hnu
  · split at h
    · next a dom b dom2 body =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hcod⟩ := h
      unfold ConLeche.natOpCod at hcod
      split at hcod
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcod
        exact ⟨_, by rw [hcod.1]⟩
      · simp only [beq_iff_eq] at hcod
        exact ⟨_, by rw [hcod]⟩
    · exact nomatch h

/-- The fourteen operations the binary row fires on. -/
theorem natBinOp_cases {c : Name} (hc : c ∈ ConLeche.Rules.natBinOpNames) :
    c = ConLeche.natAddName ∨ c = ConLeche.natSubName ∨
      c = ConLeche.natMulName ∨ c = ConLeche.natPowName ∨
      c = ConLeche.natBeqName ∨ c = ConLeche.natBleName ∨
      c = ConLeche.natDivName ∨ c = ConLeche.natModName ∨
      c = ConLeche.natGcdName ∨ c = ConLeche.natLandName ∨
      c = ConLeche.natLorName ∨ c = ConLeche.natXorName ∨
      c = ConLeche.natShiftLeftName ∨ c = ConLeche.natShiftRightName := by
  simpa [ConLeche.Rules.natBinOpNames, ConLeche.natDivModNames] using hc

theorem natBinOp_mem {c : Name} (hc : c ∈ ConLeche.Rules.natBinOpNames) :
    c ∈ ConLeche.natOpNames ∨ c ∈ ConLeche.natDivModNames := by
  rcases natBinOp_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl (by decide)
    | exact Or.inr (by decide)

/-- A stored certified operation's guard and pins (`natOpGuardLaw_of`), off `nat_ops`/
`div_mod`. -/
theorem natOpGuardS (m : EnvModelS V env) {c : Name}
    (hc : c ∈ ConLeche.natOpNames ∨ c ∈ ConLeche.natDivModNames) {ci : ConstantInfo}
    (hf : env.find? c = some ci) :
    ConLeche.natOpGuard env c = true ∧
      (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true := by
  rcases hc with hm | hm
  · exact ⟨(m.laws.nat_ops c hm ci hf).1, (m.laws.nat_ops c hm ci hf).2.1⟩
  · exact ⟨(m.laws.div_mod c hm ci hf).1, (m.laws.div_mod c hm ci hf).2.1⟩

/-! ## The rows, proved -/

/-- **`NatSuccRowS`, proved**: the application reads as the packed numeral; the numeral's
grading is the literal heads'. -/
theorem natSuccRowS_of (m : EnvModelS V env) (φ : Name → Nat) : NatSuccRowS env m.M φ := by
  intro σ ρ w n hnat hraw _
  refine ⟨(natLitS_facts m.laws.nat_heads hnat (n + 1)).1, ?_⟩
  rw [eval_app, eval_rawNatLit m.M φ σ ρ hraw]
  rfl

/-- **`NatOpRowS`, proved**: the operation's closed form on numerals (`natOpS_*`) computes the
value of `natOpResult`; a literal reduct is graded by the literal heads, a `Bool` constructor
trivially. -/
theorem natOpRowS_of (m : EnvModelS V env) (φ : Name → Nat) : NatOpRowS env m.M φ := by
  intro σ ρ c wa wb r n₁ n₂ hc hst hrawa hrawb hres _
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hst
  have hnat := (ConLeche.natOpGuard_inv (natOpGuardS m (natBinOp_mem hc) hf).1).1
  have hops := m.laws.nat_ops
  have hnh := m.laws.nat_heads
  have hdm := m.laws.div_mod
  have hval : eval m.M φ σ ρ (.app (.app (.const c []) wa) wb) =
      app (app (m.M c []) (natLitVal m.M n₁)) (natLitVal m.M n₂) := by
    rw [eval_app, eval_app, eval_rawNatLit m.M φ σ ρ hrawa, eval_rawNatLit m.M φ σ ρ hrawb]
    rfl
  rw [hval]
  have close : ∀ K : Nat, r = .lit (.natVal K) →
      app (app (m.M c []) (natLitVal m.M n₁)) (natLitVal m.M n₂) = natLitVal m.M K →
      WellDenoted m.M φ σ ρ r ∧
        app (app (m.M c []) (natLitVal m.M n₁)) (natLitVal m.M n₂) = eval m.M φ σ ρ r := by
    rintro K rfl hop
    exact ⟨(natLitS_facts hnh hnat K).1, hop⟩
  have closeB : ∀ bn : Name, r = .const bn [] →
      app (app (m.M c []) (natLitVal m.M n₁)) (natLitVal m.M n₂) = m.M bn [] →
      WellDenoted m.M φ σ ρ r ∧
        app (app (m.M c []) (natLitVal m.M n₁)) (natLitVal m.M n₂) = eval m.M φ σ ρ r := by
    rintro bn rfl hop
    exact ⟨trivial, hop⟩
  rcases natBinOp_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact close _ (by simpa +decide [natOpResult] using hres.symm) (natOpS_add hops hnh hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm) (natOpS_sub hops hnh hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm) (natOpS_mul hops hnh hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm) (natOpS_pow hops hnh hf n₁ n₂)
  · exact closeB _ (by simpa +decide [natOpResult] using hres.symm) (natOpS_beq hops hnh hf n₁ n₂)
  · exact closeB _ (by simpa +decide [natOpResult] using hres.symm) (natOpS_ble hops hnh hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_div hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_mod hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_gcd hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_land hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_lor hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_xor hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_shiftLeft hops hnh hdm hf n₁ n₂)
  · exact close _ (by simpa +decide [natOpResult] using hres.symm)
      (natOpS_shiftRight hops hnh hdm hf n₁ n₂)

/-- **`NatOpHeadS`, proved**: the operation's pinned type is `Nat → Nat → cod` with `cod` a
level-free constant, and its value inhabits that type's value (`const_ty`), a two-step function
space over the stored `Nat`. -/
theorem natOpHeadS_of (m : EnvModelS V env) : NatOpHeadS env m.M := by
  intro c hc hst
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hst
  have hmemN := natBinOp_mem hc
  obtain ⟨hguard, hpins⟩ := natOpGuardS m hmemN hf
  have hnp : ¬(c = ConLeche.natPredName) := by
    rcases natBinOp_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨codN, hty⟩ :=
    natOpTyPinned_binS hnp (ConLeche.natOpTyPinned_of_deps hmemN hpins hf)
  obtain ⟨_, hfc, hlpc⟩ := ConLeche.natOpDepsOk_inv hpins c (ConLeche.mem_natOpDeps_self hmemN)
  rw [hf] at hfc
  obtain rfl := Option.some.inj hfc
  refine ⟨(ConLeche.natOpGuard_inv hguard).1, ?_⟩
  have hmem := (m.const_ty c ci hf [] (by rw [hlpc]; rfl)).2
  rw [hty] at hmem
  simp only [eval_forallE, eval_const, List.map_nil] at hmem
  unfold piV at hmem
  exact ⟨_, _, _, hmem⟩

end ConLeche.Model
