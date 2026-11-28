module

public import ConLeche.Model.NatSemS
import ConLeche.PinGen.Certs

public section

/-!
# The WF-recursive `Nat` operations on numerals on values (task NOTERM, L4; port of
`Model/NatWf.lean`)

Meta-level strong inductions on values: the `ble`-guarded clauses of `DivModS` (the
value-generic `DivModClausesV` at the model's level-free constants `fun n => M n []`) drive
the recursion, the guards are computed by `natOpS_ble`, the steps by the structural
operations' closed forms (`Model/NatSemS.lean`), and the bit-operation recurrences are the pin
generator's own certificate theorems (`PinGen.*Cert`), reused verbatim.  The proofs are the old
ones with the readings replaced by the model's values.
-/

namespace ConLeche.Model
open ConLeche.Semantics (DivModClausesV divModClausesV_divmod)
open ConLeche.SetModel SetTheory
open ConLeche (Env Name ConstantInfo natLitVal)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env} {M : Name → List Nat → V}

/-! ## The small numerals, unfolded -/

theorem natLitVal_one (M : Name → List Nat → V) :
    natLitVal M 1 = SetTheory.app (M ConLeche.natSuccName []) (M ConLeche.natZeroName []) := rfl

theorem natLitVal_two (M : Name → List Nat → V) :
    natLitVal M 2 = SetTheory.app (M ConLeche.natSuccName [])
      (SetTheory.app (M ConLeche.natSuccName []) (M ConLeche.natZeroName [])) := rfl

/-! ## The clause dispatch, unpacked per operation

Each lemma below is `DivModClausesV`'s branch for one operation, read
at the model's level-free constants.  `divModClausesV_divmod`
(`Semantics/DivModEval.lean`) is already valuation-generic and is reused for
`Nat.div`/`Nat.mod`. -/

section Unpack

/-- `Nat.gcd`'s two clauses. -/
theorem divModClausesS_gcd {x y : V}
    (h : DivModClausesV V (fun n => M n [])
      ConLeche.natGcdName x y) :
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolTrueName [] →
      SetTheory.app (SetTheory.app
          (M ConLeche.natGcdName []) x) y
        = SetTheory.app (SetTheory.app
            (M ConLeche.natGcdName [])
            (SetTheory.app (SetTheory.app
              (M ConLeche.natModName []) y) x)) x) ∧
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolFalseName [] →
      SetTheory.app (SetTheory.app
        (M ConLeche.natGcdName []) x) y = y) := by
  rw [natLitVal_one]
  simpa +decide only [DivModClausesV, ite_false, ite_true] using h

/-- `Nat.shiftLeft`'s two clauses. -/
theorem divModClausesS_shiftLeft {x y : V}
    (h : DivModClausesV V (fun n => M n [])
      ConLeche.natShiftLeftName x y) :
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) y
      = M ConLeche.boolTrueName [] →
      SetTheory.app (SetTheory.app
          (M ConLeche.natShiftLeftName []) x) y
        = SetTheory.app (SetTheory.app
            (M ConLeche.natShiftLeftName [])
            (SetTheory.app (SetTheory.app
              (M ConLeche.natMulName [])
              (natLitVal M 2)) x))
            (SetTheory.app (SetTheory.app
              (M ConLeche.natSubName []) y)
              (natLitVal M 1))) ∧
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) y
      = M ConLeche.boolFalseName [] →
      SetTheory.app (SetTheory.app
        (M ConLeche.natShiftLeftName []) x) y = x) := by
  rw [natLitVal_one, natLitVal_two]
  simpa +decide only [DivModClausesV, ite_false, ite_true] using h

/-- `Nat.shiftRight`'s two clauses. -/
theorem divModClausesS_shiftRight {x y : V}
    (h : DivModClausesV V (fun n => M n [])
      ConLeche.natShiftRightName x y) :
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) y
      = M ConLeche.boolTrueName [] →
      SetTheory.app (SetTheory.app
          (M ConLeche.natShiftRightName []) x) y
        = SetTheory.app (SetTheory.app
            (M ConLeche.natDivName [])
            (SetTheory.app (SetTheory.app
              (M ConLeche.natShiftRightName []) x)
              (SetTheory.app (SetTheory.app
                (M ConLeche.natSubName []) y)
                (natLitVal M 1))))
            (natLitVal M 2)) ∧
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) y
      = M ConLeche.boolFalseName [] →
      SetTheory.app (SetTheory.app
        (M ConLeche.natShiftRightName []) x) y
        = x) := by
  rw [natLitVal_one, natLitVal_two]
  simpa +decide only [DivModClausesV, ite_false, ite_true] using h

/-- `Nat.land`'s two clauses. -/
theorem divModClausesS_land {x y : V}
    (h : DivModClausesV V (fun n => M n [])
      ConLeche.natLandName x y) :
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolTrueName [] →
      SetTheory.app (SetTheory.app
          (M ConLeche.natLandName []) x) y
        = SetTheory.app (SetTheory.app
            (M ConLeche.natAddName [])
            (SetTheory.app (SetTheory.app
              (M ConLeche.natMulName [])
              (natLitVal M 2))
              (SetTheory.app (SetTheory.app
                (M ConLeche.natLandName [])
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natDivName []) x)
                  (natLitVal M 2)))
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natDivName []) y)
                  (natLitVal M 2)))))
            (SetTheory.app (SetTheory.app
              (M ConLeche.natMulName [])
              (SetTheory.app (SetTheory.app
                (M ConLeche.natModName []) x)
                (natLitVal M 2)))
              (SetTheory.app (SetTheory.app
                (M ConLeche.natModName []) y)
                (natLitVal M 2)))) ∧
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolFalseName [] →
      SetTheory.app (SetTheory.app
        (M ConLeche.natLandName []) x) y
        = M ConLeche.natZeroName []) := by
  rw [natLitVal_one, natLitVal_two]
  simpa +decide only [DivModClausesV, ite_false, ite_true] using h

/-- `Nat.lor`'s two clauses. -/
theorem divModClausesS_lor {x y : V}
    (h : DivModClausesV V (fun n => M n [])
      ConLeche.natLorName x y) :
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolTrueName [] →
      SetTheory.app (SetTheory.app
          (M ConLeche.natLorName []) x) y
        = SetTheory.app (SetTheory.app
            (M ConLeche.natAddName [])
            (SetTheory.app (SetTheory.app
              (M ConLeche.natMulName [])
              (natLitVal M 2))
              (SetTheory.app (SetTheory.app
                (M ConLeche.natLorName [])
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natDivName []) x)
                  (natLitVal M 2)))
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natDivName []) y)
                  (natLitVal M 2)))))
            (SetTheory.app (SetTheory.app
              (M ConLeche.natSubName [])
              (SetTheory.app (SetTheory.app
                (M ConLeche.natAddName [])
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natModName []) x)
                  (natLitVal M 2)))
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natModName []) y)
                  (natLitVal M 2))))
              (SetTheory.app (SetTheory.app
                (M ConLeche.natMulName [])
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natModName []) x)
                  (natLitVal M 2)))
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natModName []) y)
                  (natLitVal M 2))))) ∧
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolFalseName [] →
      SetTheory.app (SetTheory.app
        (M ConLeche.natLorName []) x) y = y) := by
  rw [natLitVal_one, natLitVal_two]
  simpa +decide only [DivModClausesV, ite_false, ite_true] using h

/-- `Nat.xor`'s two clauses. -/
theorem divModClausesS_xor {x y : V}
    (h : DivModClausesV V (fun n => M n [])
      ConLeche.natXorName x y) :
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolTrueName [] →
      SetTheory.app (SetTheory.app
          (M ConLeche.natXorName []) x) y
        = SetTheory.app (SetTheory.app
            (M ConLeche.natAddName [])
            (SetTheory.app (SetTheory.app
              (M ConLeche.natMulName [])
              (natLitVal M 2))
              (SetTheory.app (SetTheory.app
                (M ConLeche.natXorName [])
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natDivName []) x)
                  (natLitVal M 2)))
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natDivName []) y)
                  (natLitVal M 2)))))
            (SetTheory.app (SetTheory.app
              (M ConLeche.natModName [])
              (SetTheory.app (SetTheory.app
                (M ConLeche.natAddName [])
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natModName []) x)
                  (natLitVal M 2)))
                (SetTheory.app (SetTheory.app
                  (M ConLeche.natModName []) y)
                  (natLitVal M 2))))
              (natLitVal M 2))) ∧
    (SetTheory.app (SetTheory.app
        (M ConLeche.natBleName [])
        (natLitVal M 1)) x
      = M ConLeche.boolFalseName [] →
      SetTheory.app (SetTheory.app
        (M ConLeche.natXorName []) x) y = y) := by
  rw [natLitVal_one, natLitVal_two]
  simpa +decide only [DivModClausesV, ite_false, ite_true] using h

end Unpack

/-! ## The per-operation strong inductions -/

/-- The common induction for `Nat.div` and `Nat.mod` (they share their
guards and their step argument) . -/
theorem natOpS_divmod (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M) {c : Name}
    (hc : c = ConLeche.natDivName ∨ c = ConLeche.natModName)
    {ci : ConstantInfo}
    (hf : env.find? c = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app (M c [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M
          (if c = ConLeche.natDivName then a / b else a % b) := by
  have hcmem : c ∈ ConLeche.natDivModNames := by
    rcases hc with rfl | rfl <;> decide
  obtain ⟨hg, hpins, hclauses⟩ := hdm c hcmem ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  have hdepmem : ConLeche.natSubName ∈ ConLeche.natOpDeps c ∧
      ConLeche.natBleName ∈ ConLeche.natOpDeps c := by
    rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩
  obtain ⟨_, hfsu, -⟩ := hdeps ConLeche.natSubName hdepmem.1
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName hdepmem.2
  intro a b
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have hamem := natLitS_mem hnh hs a
    have hbmem := natLitS_mem hnh hs b
    obtain ⟨hrec, hgt, hzero⟩ :=
      divModClausesV_divmod hc (hclauses _ _ hamem hbmem)
    by_cases hb0 : b = 0
    · subst hb0
      -- `ble 1 0` is `false`: the second base clause fires
      have h1 : SetTheory.app (SetTheory.app
          (M ConLeche.natBleName [])
          (SetTheory.app (M ConLeche.natSuccName [])
            (M ConLeche.natZeroName [])))
          (natLitVal M 0)
          = M ConLeche.boolFalseName [] := by
        have h := natOpS_ble hops hnh hfbl 1 0
        rw [natLitVal_one] at h
        rw [h, ite_eq_right (by omega)]
      rw [hzero h1]
      rcases hc with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.div_zero]
        rfl
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), Nat.mod_zero]
    · by_cases hba : b ≤ a
      · have h1 : SetTheory.app (SetTheory.app
            (M ConLeche.natBleName [])
            (natLitVal M b))
            (natLitVal M a)
            = M ConLeche.boolTrueName [] := by
          rw [natOpS_ble hops hnh hfbl b a, ite_eq_left hba]
        have h2 : SetTheory.app (SetTheory.app
            (M ConLeche.natBleName [])
            (SetTheory.app (M ConLeche.natSuccName [])
              (M ConLeche.natZeroName [])))
            (natLitVal M b)
            = M ConLeche.boolTrueName [] := by
          have h := natOpS_ble hops hnh hfbl 1 b
          rw [natLitVal_one] at h
          rw [h, ite_eq_left (by omega)]
        have hsub : SetTheory.app (SetTheory.app
            (M ConLeche.natSubName [])
            (natLitVal M a))
            (natLitVal M b)
            = natLitVal M ((a - b)) :=
          natOpS_sub hops hnh hfsu a b
        have hlt : a - b < a := Nat.sub_lt (by omega) (by omega)
        have hih := ih (a - b) hlt
        rw [hrec h1 h2, hsub, hih]
        by_cases hcd : c = ConLeche.natDivName
        · subst hcd
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
          have hd : a / b = (a - b) / b + 1 := by
            rw [Nat.div_eq_ite a b, ite_eq_left ⟨by omega, hba⟩]
          rw [hd]
          rfl
        · rw [ite_eq_right hcd, ite_eq_right hcd, ite_eq_right hcd]
          have hmo : a % b = (a - b) % b := Nat.mod_eq_sub_mod hba
          rw [hmo]
      · have h1 : SetTheory.app (SetTheory.app
            (M ConLeche.natBleName [])
            (natLitVal M b))
            (natLitVal M a)
            = M ConLeche.boolFalseName [] := by
          rw [natOpS_ble hops hnh hfbl b a, ite_eq_right hba]
        rw [hgt h1]
        have hab : a < b := by omega
        by_cases hcd : c = ConLeche.natDivName
        · subst hcd
          rw [ite_eq_left rfl, ite_eq_left rfl, Nat.div_eq_of_lt hab]
          rfl
        · rw [ite_eq_right hcd, ite_eq_right hcd, Nat.mod_eq_of_lt hab]

/-- `Nat.div` on numerals. -/
theorem natOpS_div (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natDivName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natDivName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((a / b)) := by
  intro a b
  have h := natOpS_divmod hops hnh hdm (Or.inl rfl) hf a b
  rwa [ite_eq_left rfl] at h

/-- `Nat.mod` on numerals. -/
theorem natOpS_mod (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natModName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natModName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((a % b)) := by
  intro a b
  have h := natOpS_divmod hops hnh hdm (Or.inr rfl) hf a b
  rwa [ite_eq_right (by decide)] at h

/-- `Nat.gcd` on numerals. -/
theorem natOpS_gcd (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natGcdName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natGcdName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.gcd a b)) := by
  obtain ⟨hg, hpins, hclauses⟩ := hdm ConLeche.natGcdName (by decide) ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName (by decide)
  obtain ⟨_, hfmo, -⟩ := hdeps ConLeche.natModName (by decide)
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    obtain ⟨hrec, hbase⟩ := divModClausesS_gcd
      (hclauses _ _ (natLitS_mem hnh hs a)
        (natLitS_mem hnh hs b))
    by_cases ha0 : a = 0
    · subst ha0
      have h1 := natOpS_ble hops hnh hfbl 1 0
      rw [ite_eq_right (by omega)] at h1
      rw [hbase h1, Nat.gcd_zero_left]
    · have h1 := natOpS_ble hops hnh hfbl 1 a
      rw [hrec (by rw [h1, ite_eq_left (by omega)]),
        natOpS_mod hops hnh hdm hfmo b a,
        ih (b % a) (Nat.mod_lt _ (by omega)) a, Nat.gcd_rec a b]

/-- `Nat.shiftLeft` on numerals. -/
theorem natOpS_shiftLeft (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natShiftLeftName
      = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natShiftLeftName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.shiftLeft a b)) := by
  obtain ⟨hg, hpins, hclauses⟩ :=
    hdm ConLeche.natShiftLeftName (by decide) ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName (by decide)
  obtain ⟨_, hfsu, -⟩ := hdeps ConLeche.natSubName (by decide)
  obtain ⟨_, hfmu, -⟩ := hdeps ConLeche.natMulName (by decide)
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    obtain ⟨hrec, hbase⟩ := divModClausesS_shiftLeft
      (hclauses _ _ (natLitS_mem hnh hs a)
        (natLitS_mem hnh hs b))
    by_cases hb0 : b = 0
    · subst hb0
      have h1 := natOpS_ble hops hnh hfbl 1 0
      rw [ite_eq_right (by omega)] at h1
      rw [hbase h1]
      exact rfl
    · have h1 := natOpS_ble hops hnh hfbl 1 b
      rw [ite_eq_left (by omega)] at h1
      rw [hrec h1, natOpS_mul hops hnh hfmu 2 a,
        natOpS_sub hops hnh hfsu b 1,
        ih (b - 1) (by omega) (2 * a)]
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rfl

/-- `Nat.shiftRight` on numerals. -/
theorem natOpS_shiftRight (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natShiftRightName
      = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natShiftRightName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.shiftRight a b)) := by
  obtain ⟨hg, hpins, hclauses⟩ :=
    hdm ConLeche.natShiftRightName (by decide) ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName (by decide)
  obtain ⟨_, hfsu, -⟩ := hdeps ConLeche.natSubName (by decide)
  obtain ⟨_, hfdi, -⟩ := hdeps ConLeche.natDivName (by decide)
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    obtain ⟨hrec, hbase⟩ := divModClausesS_shiftRight
      (hclauses _ _ (natLitS_mem hnh hs a)
        (natLitS_mem hnh hs b))
    by_cases hb0 : b = 0
    · subst hb0
      have h1 := natOpS_ble hops hnh hfbl 1 0
      rw [ite_eq_right (by omega)] at h1
      rw [hbase h1]
      exact rfl
    · have h1 := natOpS_ble hops hnh hfbl 1 b
      rw [ite_eq_left (by omega)] at h1
      rw [hrec h1, natOpS_sub hops hnh hfsu b 1,
        ih (b - 1) (by omega) a,
        natOpS_div hops hnh hdm hfdi (Nat.shiftRight a (b - 1)) 2]
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rfl

/-- `Nat.land` on numerals. -/
theorem natOpS_land (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natLandName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natLandName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.land a b)) := by
  obtain ⟨hg, hpins, hclauses⟩ :=
    hdm ConLeche.natLandName (by decide) ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName (by decide)
  obtain ⟨_, hfad, -⟩ := hdeps ConLeche.natAddName (by decide)
  obtain ⟨_, hfmu, -⟩ := hdeps ConLeche.natMulName (by decide)
  obtain ⟨_, hfdi, -⟩ := hdeps ConLeche.natDivName (by decide)
  obtain ⟨_, hfmo, -⟩ := hdeps ConLeche.natModName (by decide)
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    obtain ⟨hrec, hbase⟩ := divModClausesS_land
      (hclauses _ _ (natLitS_mem hnh hs a)
        (natLitS_mem hnh hs b))
    by_cases ha0 : a = 0
    · subst ha0
      have h1 := natOpS_ble hops hnh hfbl 1 0
      rw [ite_eq_right (by omega)] at h1
      rw [hbase h1, show Nat.land 0 b = 0 from PinGen.landBaseCert 0 b rfl]
      exact rfl
    · have h1 := natOpS_ble hops hnh hfbl 1 a
      rw [ite_eq_left (by omega)] at h1
      rw [hrec h1, natOpS_div hops hnh hdm hfdi a 2,
        natOpS_div hops hnh hdm hfdi b 2,
        ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2),
        natOpS_mul hops hnh hfmu 2 (Nat.land (a / 2) (b / 2)),
        natOpS_mod hops hnh hdm hfmo a 2,
        natOpS_mod hops hnh hdm hfmo b 2,
        natOpS_mul hops hnh hfmu (a % 2) (b % 2),
        natOpS_add hops hnh hfad
          (2 * Nat.land (a / 2) (b / 2)) _,
        show Nat.land a b = 2 * Nat.land (a / 2) (b / 2) + _ from
          PinGen.landRecCert a b
            (Nat.ble_eq_true_of_le (by omega : 1 ≤ a))]
      exact rfl

/-- `Nat.lor` on numerals. -/
theorem natOpS_lor (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natLorName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natLorName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.lor a b)) := by
  obtain ⟨hg, hpins, hclauses⟩ :=
    hdm ConLeche.natLorName (by decide) ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName (by decide)
  obtain ⟨_, hfad, -⟩ := hdeps ConLeche.natAddName (by decide)
  obtain ⟨_, hfmu, -⟩ := hdeps ConLeche.natMulName (by decide)
  obtain ⟨_, hfdi, -⟩ := hdeps ConLeche.natDivName (by decide)
  obtain ⟨_, hfmo, -⟩ := hdeps ConLeche.natModName (by decide)
  obtain ⟨_, hfsu, -⟩ := hdeps ConLeche.natSubName (by decide)
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    obtain ⟨hrec, hbase⟩ := divModClausesS_lor
      (hclauses _ _ (natLitS_mem hnh hs a)
        (natLitS_mem hnh hs b))
    by_cases ha0 : a = 0
    · subst ha0
      have h1 := natOpS_ble hops hnh hfbl 1 0
      rw [ite_eq_right (by omega)] at h1
      rw [hbase h1, show Nat.lor 0 b = b from PinGen.lorBaseCert 0 b rfl]
    · have h1 := natOpS_ble hops hnh hfbl 1 a
      rw [ite_eq_left (by omega)] at h1
      rw [hrec h1, natOpS_div hops hnh hdm hfdi a 2,
        natOpS_div hops hnh hdm hfdi b 2,
        ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2),
        natOpS_mul hops hnh hfmu 2 (Nat.lor (a / 2) (b / 2)),
        natOpS_mod hops hnh hdm hfmo a 2,
        natOpS_mod hops hnh hdm hfmo b 2,
        natOpS_add hops hnh hfad (a % 2) (b % 2),
        natOpS_mul hops hnh hfmu (a % 2) (b % 2),
        natOpS_sub hops hnh hfsu (a % 2 + b % 2)
          (a % 2 * (b % 2)),
        natOpS_add hops hnh hfad
          (2 * Nat.lor (a / 2) (b / 2)) _,
        show Nat.lor a b = 2 * Nat.lor (a / 2) (b / 2) + _ from
          PinGen.lorRecCert a b
            (Nat.ble_eq_true_of_le (by omega : 1 ≤ a))]
      exact rfl

/-- `Nat.xor` on numerals. -/
theorem natOpS_xor (hops : NatOpsS env M) (hnh : NatHeadsS env M)
    (hdm : DivModS env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natXorName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natXorName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.xor a b)) := by
  obtain ⟨hg, hpins, hclauses⟩ :=
    hdm ConLeche.natXorName (by decide) ci hf
  obtain ⟨hs, -, -⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  obtain ⟨_, hfbl, -⟩ := hdeps ConLeche.natBleName (by decide)
  obtain ⟨_, hfad, -⟩ := hdeps ConLeche.natAddName (by decide)
  obtain ⟨_, hfmu, -⟩ := hdeps ConLeche.natMulName (by decide)
  obtain ⟨_, hfdi, -⟩ := hdeps ConLeche.natDivName (by decide)
  obtain ⟨_, hfmo, -⟩ := hdeps ConLeche.natModName (by decide)
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    obtain ⟨hrec, hbase⟩ := divModClausesS_xor
      (hclauses _ _ (natLitS_mem hnh hs a)
        (natLitS_mem hnh hs b))
    by_cases ha0 : a = 0
    · subst ha0
      have h1 := natOpS_ble hops hnh hfbl 1 0
      rw [ite_eq_right (by omega)] at h1
      rw [hbase h1, show Nat.xor 0 b = b from PinGen.xorBaseCert 0 b rfl]
    · have h1 := natOpS_ble hops hnh hfbl 1 a
      rw [ite_eq_left (by omega)] at h1
      rw [hrec h1, natOpS_div hops hnh hdm hfdi a 2,
        natOpS_div hops hnh hdm hfdi b 2,
        ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2),
        natOpS_mul hops hnh hfmu 2 (Nat.xor (a / 2) (b / 2)),
        natOpS_mod hops hnh hdm hfmo a 2,
        natOpS_mod hops hnh hdm hfmo b 2,
        natOpS_add hops hnh hfad (a % 2) (b % 2),
        natOpS_mod hops hnh hdm hfmo (a % 2 + b % 2) 2,
        natOpS_add hops hnh hfad
          (2 * Nat.xor (a / 2) (b / 2)) _,
        show Nat.xor a b = 2 * Nat.xor (a / 2) (b / 2) + _ from
          PinGen.xorRecCert a b
            (Nat.ble_eq_true_of_le (by omega : 1 ≤ a))]
      exact rfl

end ConLeche.Model
