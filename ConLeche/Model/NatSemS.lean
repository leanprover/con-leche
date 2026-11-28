module

public import ConLeche.Model.Env.EnvModelS

public section

/-!
# The numeral transports on values (task NOTERM, L4; port of `Model/NatSem.lean`)

The stored structural `Nat` operations' closed forms on numerals: from the recurrence law
`NatOpsS` (`Model/Env/LawsS.lean`, the run-certificate product of `Model/NatEqsS.lean`), the
value of a stored operation applied to the numerals `natLitVal M a`, `natLitVal M b` is the
numeral of the result.

The old file read each recurrence through `denote` at the two-slot context, then collapsed the
readings by `acval_interp_closed`.  On values a recurrence is already a value equation: an
equation side is evaluated at `natVars x y` (the two `Nat` variables), and `simp` over the
operation's `natOpEquations` row gives the clauses as equations between applications of the
model's constants (`natClausesS`).  The meta-inductions are the old ones.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo natLitVal ρ₀ σ₀ natName natZeroName
  natSuccName boolTrueName boolFalseName)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env} {M : Name → List Nat → V}

/-! ## The numerals -/

theorem natLitVal_succ (M : Name → List Nat → V) (n : Nat) :
    natLitVal M (n + 1) = app (M natSuccName []) (natLitVal M n) := rfl

theorem natLitVal_zero (M : Name → List Nat → V) : natLitVal M 0 = M natZeroName [] := rfl

/-- **Numerals are graded members of the stored `Nat`** (the `Nat`-literal heads, through the
eval kit's `natLit_facts`). -/
theorem natLitS_facts (hnh : NatHeadsS env M) (hs : ConLeche.natLitSupported env = true)
    (n : Nat) : NatLitOk M n ∧ natLitVal M n ∈ˢ M natName [] :=
  let ⟨hz, hsc, hN⟩ := hnh hs
  natLit_facts hz hsc hN n

theorem natLitS_mem (hnh : NatHeadsS env M) (hs : ConLeche.natLitSupported env = true)
    (n : Nat) : natLitVal M n ∈ˢ M natName [] :=
  (natLitS_facts hnh hs n).2

/-! ## The clauses at values -/

/-- **A certified operation's recurrences at two `Nat` values** (`natEq_value`). -/
theorem natClausesS (hops : NatOpsS env M) {c : Name} (hc : c ∈ ConLeche.natOpNames)
    {ci : ConstantInfo} (hf : env.find? c = some ci) {x y : V}
    (hx : x ∈ˢ M natName []) (hy : y ∈ˢ M natName []) :
    ∀ eq ∈ ConLeche.natOpEquations 0 c,
      eval M (fun _ => 0) (natVars x y) ρ₀ eq.1 = eval M (fun _ => 0) (natVars x y) ρ₀ eq.2 :=
  fun eq heq => (hops c hc ci hf).2.2 eq heq _ x y hx hy

/-- A stored operation's guard gives the literal guard. -/
theorem natLitSupported_of_ops (hops : NatOpsS env M) {c : Name} (hc : c ∈ ConLeche.natOpNames)
    {ci : ConstantInfo} (hf : env.find? c = some ci) : ConLeche.natLitSupported env = true :=
  (ConLeche.natOpGuard_inv (hops c hc ci hf).1).1

/-- A stored operation's dependency is stored. -/
theorem natDep_of_ops (hops : NatOpsS env M) {c : Name} (hc : c ∈ ConLeche.natOpNames)
    {ci : ConstantInfo} (hf : env.find? c = some ci) {n : Name}
    (hn : n ∈ ConLeche.natOpDeps c) : ∃ ci', env.find? n = some ci' :=
  let ⟨ci', h, _⟩ := ConLeche.natOpDepsOk_inv (hops c hc ci hf).2.1 n hn
  ⟨ci', h⟩

/-! ## The structural operations on numerals -/

/-- `Nat.pred` on numerals. -/
theorem natOpS_pred (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natPredName = some ci) (a : Nat) :
    app (M ConLeche.natPredName []) (natLitVal M a) = natLitVal M (a - 1) := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  have hcl : ∀ x, x ∈ˢ M natName [] →
      app (M ConLeche.natPredName []) (M natZeroName []) = M natZeroName [] ∧
      app (M ConLeche.natPredName []) (app (M natSuccName []) x) = x := fun x hx => by
    have h := natClausesS hops (by decide) hf hx hx
    simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  match a with
  | 0 => exact (hcl _ (hN 0)).1
  | a + 1 => rw [natLitVal_succ, (hcl _ (hN a)).2]; rfl

/-- `Nat.add` on numerals. -/
theorem natOpS_add (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natAddName = some ci) (a b : Nat) :
    app (app (M ConLeche.natAddName []) (natLitVal M a)) (natLitVal M b) =
      natLitVal M (a + b) := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  have hcl : ∀ x y, x ∈ˢ M natName [] → y ∈ˢ M natName [] →
      app (app (M ConLeche.natAddName []) x) (M natZeroName []) = x ∧
      app (app (M ConLeche.natAddName []) x) (app (M natSuccName []) y) =
        app (M natSuccName []) (app (app (M ConLeche.natAddName []) x) y) :=
    fun x y hx hy => by
      have h := natClausesS hops (by decide) hf hx hy
      simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  induction b with
  | zero => exact (hcl _ _ (hN a) (hN 0)).1
  | succ b ih => rw [natLitVal_succ, (hcl _ _ (hN a) (hN b)).2, ih]; rfl

/-- `Nat.sub` on numerals (its successor clause reads `pred`'s closed form). -/
theorem natOpS_sub (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natSubName = some ci) (a b : Nat) :
    app (app (M ConLeche.natSubName []) (natLitVal M a)) (natLitVal M b) =
      natLitVal M (a - b) := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  obtain ⟨cip, hfp⟩ := natDep_of_ops hops (by decide) hf (n := ConLeche.natPredName) (by decide)
  have hcl : ∀ x y, x ∈ˢ M natName [] → y ∈ˢ M natName [] →
      app (app (M ConLeche.natSubName []) x) (M natZeroName []) = x ∧
      app (app (M ConLeche.natSubName []) x) (app (M natSuccName []) y) =
        app (M ConLeche.natPredName []) (app (app (M ConLeche.natSubName []) x) y) :=
    fun x y hx hy => by
      have h := natClausesS hops (by decide) hf hx hy
      simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  induction b with
  | zero => exact (hcl _ _ (hN a) (hN 0)).1
  | succ b ih =>
    rw [natLitVal_succ, (hcl _ _ (hN a) (hN b)).2, ih, natOpS_pred hops hnh hfp]
    rfl

/-- `Nat.mul` on numerals (its successor clause reads `add`'s closed form). -/
theorem natOpS_mul (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natMulName = some ci) (a b : Nat) :
    app (app (M ConLeche.natMulName []) (natLitVal M a)) (natLitVal M b) =
      natLitVal M (a * b) := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  obtain ⟨cia, hfa⟩ := natDep_of_ops hops (by decide) hf (n := ConLeche.natAddName) (by decide)
  have hcl : ∀ x y, x ∈ˢ M natName [] → y ∈ˢ M natName [] →
      app (app (M ConLeche.natMulName []) x) (M natZeroName []) = M natZeroName [] ∧
      app (app (M ConLeche.natMulName []) x) (app (M natSuccName []) y) =
        app (app (M ConLeche.natAddName []) (app (app (M ConLeche.natMulName []) x) y)) x :=
    fun x y hx hy => by
      have h := natClausesS hops (by decide) hf hx hy
      simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  induction b with
  | zero => exact (hcl _ _ (hN a) (hN 0)).1
  | succ b ih =>
    rw [natLitVal_succ, (hcl _ _ (hN a) (hN b)).2, ih, natOpS_add hops hnh hfa, Nat.mul_succ]

/-- `Nat.pow` on numerals (its successor clause reads `mul`'s closed form). -/
theorem natOpS_pow (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natPowName = some ci) (a b : Nat) :
    app (app (M ConLeche.natPowName []) (natLitVal M a)) (natLitVal M b) =
      natLitVal M (a ^ b) := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  obtain ⟨cim, hfm⟩ := natDep_of_ops hops (by decide) hf (n := ConLeche.natMulName) (by decide)
  have hcl : ∀ x y, x ∈ˢ M natName [] → y ∈ˢ M natName [] →
      app (app (M ConLeche.natPowName []) x) (M natZeroName []) =
        app (M natSuccName []) (M natZeroName []) ∧
      app (app (M ConLeche.natPowName []) x) (app (M natSuccName []) y) =
        app (app (M ConLeche.natMulName []) (app (app (M ConLeche.natPowName []) x) y)) x :=
    fun x y hx hy => by
      have h := natClausesS hops (by decide) hf hx hy
      simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  induction b with
  | zero => exact (hcl _ _ (hN a) (hN 0)).1
  | succ b ih =>
    rw [natLitVal_succ, (hcl _ _ (hN a) (hN b)).2, ih, natOpS_mul hops hnh hfm, Nat.pow_succ]

/-- `Nat.beq` on numerals: the stored `Bool` constructor of the comparison. -/
theorem natOpS_beq (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natBeqName = some ci) (a b : Nat) :
    app (app (M ConLeche.natBeqName []) (natLitVal M a)) (natLitVal M b) =
      M (if a = b then boolTrueName else boolFalseName) [] := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  have hcl : ∀ x y, x ∈ˢ M natName [] → y ∈ˢ M natName [] →
      app (app (M ConLeche.natBeqName []) (M natZeroName [])) (M natZeroName []) =
        M boolTrueName [] ∧
      app (app (M ConLeche.natBeqName []) (M natZeroName [])) (app (M natSuccName []) y) =
        M boolFalseName [] ∧
      app (app (M ConLeche.natBeqName []) (app (M natSuccName []) x)) (M natZeroName []) =
        M boolFalseName [] ∧
      app (app (M ConLeche.natBeqName []) (app (M natSuccName []) x))
          (app (M natSuccName []) y) =
        app (app (M ConLeche.natBeqName []) x) y :=
    fun x y hx hy => by
      have h := natClausesS hops (by decide) hf hx hy
      simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  induction a generalizing b with
  | zero =>
    match b with
    | 0 => exact (hcl _ _ (hN 0) (hN 0)).1
    | b + 1 =>
      rw [natLitVal_succ, natLitVal_zero, (hcl _ _ (hN 0) (hN b)).2.1, ite_eq_right (by omega)]
  | succ a ih =>
    match b with
    | 0 =>
      rw [natLitVal_succ, natLitVal_zero, (hcl _ _ (hN a) (hN 0)).2.2.1, ite_eq_right (by omega)]
    | b + 1 =>
      rw [natLitVal_succ, natLitVal_succ, (hcl _ _ (hN a) (hN b)).2.2.2, ih b]
      simp only [Nat.add_right_cancel_iff]

/-- `Nat.ble` on numerals. -/
theorem natOpS_ble (hops : NatOpsS env M) (hnh : NatHeadsS env M) {ci : ConstantInfo}
    (hf : env.find? ConLeche.natBleName = some ci) (a b : Nat) :
    app (app (M ConLeche.natBleName []) (natLitVal M a)) (natLitVal M b) =
      M (if a ≤ b then boolTrueName else boolFalseName) [] := by
  have hs := natLitSupported_of_ops hops (by decide) hf
  have hN := natLitS_mem hnh hs
  have hcl : ∀ x y, x ∈ˢ M natName [] → y ∈ˢ M natName [] →
      app (app (M ConLeche.natBleName []) (M natZeroName [])) y = M boolTrueName [] ∧
      app (app (M ConLeche.natBleName []) (app (M natSuccName []) x)) (M natZeroName []) =
        M boolFalseName [] ∧
      app (app (M ConLeche.natBleName []) (app (M natSuccName []) x))
          (app (M natSuccName []) y) =
        app (app (M ConLeche.natBleName []) x) y :=
    fun x y hx hy => by
      have h := natClausesS hops (by decide) hf hx hy
      simpa +decide [ConLeche.natOpEquations, natVars, setF] using h
  induction a generalizing b with
  | zero =>
    rw [natLitVal_zero, (hcl _ _ (hN 0) (hN b)).1, ite_eq_left (Nat.zero_le b)]
  | succ a ih =>
    match b with
    | 0 =>
      rw [natLitVal_succ, natLitVal_zero, (hcl _ _ (hN a) (hN 0)).2.1, ite_eq_right (by omega)]
    | b + 1 =>
      rw [natLitVal_succ, natLitVal_succ, (hcl _ _ (hN a) (hN b)).2.2, ih b]
      simp only [Nat.add_le_add_iff_right]

end ConLeche.Model
