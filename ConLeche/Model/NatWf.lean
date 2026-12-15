module

public import ConLeche.Model.NatSem
import ConLeche.PinGen.Certs

public section

/-!
# The WF-recursive `Nat` operations on numerals on values (task NOTERM, L4; port of
`Model/NatWf.lean`)

Meta-level strong inductions on values: the `ble`-guarded clauses of `DivMod` (the
value-generic `DivModClausesV` at the model's level-free constants `fun n => M n []`) drive
the recursion, the guards are computed by `natOpS_ble`, the steps by the structural
operations' closed forms (`Model/NatSem.lean`), and the bit-operation recurrences are the pin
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

/-! ## The per-operation strong inductions -/

/-- The common induction for `Nat.div` and `Nat.mod` (they share their
guards and their step argument) . -/
theorem natOpS_divmod (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M) {c : Name}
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
  have ⟨hg, hpins, hclauses⟩ := hdm c hcmem ci hf
  have ⟨hs, _, _⟩ := ConLeche.natOpGuard_inv hg
  have hdeps := ConLeche.natOpDepsOk_inv hpins
  have hdepmem : ConLeche.natSubName ∈ ConLeche.natOpDeps c ∧
      ConLeche.natBleName ∈ ConLeche.natOpDeps c := by
    rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have ⟨_, hfsu, _⟩ := hdeps ConLeche.natSubName hdepmem.1
  have ⟨_, hfbl, _⟩ := hdeps ConLeche.natBleName hdepmem.2
  intro a b
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have ⟨hrec, hgt, hzero⟩ := divModClausesV_divmod hc
      (hclauses _ _ (natLitS_mem hnh hs a) (natLitS_mem hnh hs b))
    rw [← natLitVal_one, natOpS_ble hops hnh hfbl] at hzero
    by_cases hb0 : b = 0
    · subst b
      -- `ble 1 0` is `false`: the second base clause fires
      rw [hzero rfl]
      rcases hc with rfl | rfl <;> simp +decide [Nat.div_zero, Nat.mod_zero] <;> rfl
    · by_cases hba : b ≤ a
      · rw [← natLitVal_one, natOpS_ble hops hnh hfbl, natOpS_ble hops hnh hfbl,
          ite_eq_left hba, ite_eq_left (by omega : 1 ≤ b)] at hrec
        rw [hrec rfl rfl, natOpS_sub hops hnh hfsu,
          ih (a - b) (Nat.sub_lt (by omega) (by omega))]
        by_cases hd : c = ConLeche.natDivName
        · simp only [ite_eq_left hd]
          rw [Nat.div_eq_ite a b, ite_eq_left ⟨by omega, hba⟩]
          rfl
        · simp only [ite_eq_right hd, Nat.mod_eq_sub_mod hba]
      · rw [natOpS_ble hops hnh hfbl, ite_eq_right hba] at hgt
        have hab : a < b := by omega
        rw [hgt rfl, Nat.div_eq_of_lt hab, Nat.mod_eq_of_lt hab]
        split <;> rfl

/-- `Nat.div` on numerals. -/
theorem natOpS_div (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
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
theorem natOpS_mod (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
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
theorem natOpS_gcd (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natGcdName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natGcdName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.gcd a b)) := by
  have ⟨hg, hpins, clauses⟩ := hdm _ (by decide) _ hf
  have ⟨hs, _, _⟩ := ConLeche.natOpGuard_inv hg
  have deps := ConLeche.natOpDepsOk_inv hpins
  have ⟨_, ble, _⟩ := deps ConLeche.natBleName (by decide)
  have ⟨_, mod, _⟩ := deps ConLeche.natModName (by decide)
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    have h := clauses _ _ (natLitS_mem hnh hs a) (natLitS_mem hnh hs b)
    simp +decide only [DivModClausesV, ite_false, ite_true] at h
    rw [← natLitVal_one, natOpS_ble hops hnh ble] at h
    by_cases ha : a = 0
    · subst a
      rw [h.2 rfl, Nat.gcd_zero_left]
    · rw [h.1 (by rw [ite_eq_left (by omega : 1 ≤ a)]), natOpS_mod hops hnh hdm mod,
        ih (b % a) (Nat.mod_lt _ (by omega)) a, Nat.gcd_rec a b]

/-- `Nat.shiftLeft` on numerals. -/
theorem natOpS_shiftLeft (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natShiftLeftName
      = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natShiftLeftName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.shiftLeft a b)) := by
  have ⟨hg, hpins, clauses⟩ := hdm _ (by decide) _ hf
  have ⟨hs, _, _⟩ := ConLeche.natOpGuard_inv hg
  have deps := ConLeche.natOpDepsOk_inv hpins
  have ⟨_, ble, _⟩ := deps ConLeche.natBleName (by decide)
  have ⟨_, sub, _⟩ := deps ConLeche.natSubName (by decide)
  have ⟨_, op, _⟩ := deps ConLeche.natMulName (by decide)
  have laws := fun a b => clauses _ _ (natLitS_mem hnh hs a) (natLitS_mem hnh hs b)
  simp +decide only [DivModClausesV, ite_false, ite_true] at laws
  intro a b
  induction b generalizing a with
  | zero => exact (laws a 0).2 ((natOpS_ble hops hnh ble 1 0).trans rfl)
  | succ b ih =>
    have h := (laws a (b + 1)).1
    rw [← natLitVal_two, ← natLitVal_one, natOpS_ble hops hnh ble,
      ite_eq_left (by omega : 1 ≤ b + 1)] at h
    rw [h rfl, natOpS_sub hops hnh sub, Nat.add_sub_cancel, natOpS_mul hops hnh op, ih]
    rfl

/-- `Nat.shiftRight` on numerals. -/
theorem natOpS_shiftRight (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natShiftRightName
      = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natShiftRightName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.shiftRight a b)) := by
  have ⟨hg, hpins, clauses⟩ := hdm _ (by decide) _ hf
  have ⟨hs, _, _⟩ := ConLeche.natOpGuard_inv hg
  have deps := ConLeche.natOpDepsOk_inv hpins
  have ⟨_, ble, _⟩ := deps ConLeche.natBleName (by decide)
  have ⟨_, sub, _⟩ := deps ConLeche.natSubName (by decide)
  have ⟨_, op, _⟩ := deps ConLeche.natDivName (by decide)
  have laws := fun a b => clauses _ _ (natLitS_mem hnh hs a) (natLitS_mem hnh hs b)
  simp +decide only [DivModClausesV, ite_false, ite_true] at laws
  intro a b
  induction b generalizing a with
  | zero => exact (laws a 0).2 ((natOpS_ble hops hnh ble 1 0).trans rfl)
  | succ b ih =>
    have h := (laws a (b + 1)).1
    rw [← natLitVal_two, ← natLitVal_one, natOpS_ble hops hnh ble,
      ite_eq_left (by omega : 1 ≤ b + 1)] at h
    rw [h rfl, natOpS_sub hops hnh sub, Nat.add_sub_cancel, ih, natOpS_div hops hnh hdm op]
    rfl

local macro "bitwise_numerals " hops:ident hnh:ident hdm:ident hf:ident
    base:ident step:ident "[" extra:ident* "]" : tactic => `(tactic| (
  have ⟨hg, pins, clauses⟩ := $hdm _ (by decide) _ $hf
  have ⟨hs, _, _⟩ := ConLeche.natOpGuard_inv hg
  have deps := ConLeche.natOpDepsOk_inv pins
  have ⟨_, ble, _⟩ := deps ConLeche.natBleName (by decide)
  have ⟨_, add, _⟩ := deps ConLeche.natAddName (by decide)
  have ⟨_, mul, _⟩ := deps ConLeche.natMulName (by decide)
  have ⟨_, div, _⟩ := deps ConLeche.natDivName (by decide)
  have ⟨_, mod, _⟩ := deps ConLeche.natModName (by decide)
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    have h := clauses _ _ (natLitS_mem $hnh hs a) (natLitS_mem $hnh hs b)
    simp +decide only [DivModClausesV, ite_false, ite_true] at h
    rw [← natLitVal_two, ← natLitVal_one, natOpS_ble $hops $hnh ble] at h
    by_cases ha : a = 0
    · subst a
      rw [h.2 rfl, $base 0 b rfl] <;> rfl
    · have hp : 1 ≤ a := by omega
      rw [h.1 (by rw [ite_eq_left hp]), $step a b (Nat.ble_eq_true_of_le hp)]
      have recEq := ih (a / 2) (Nat.div_lt_self hp (by decide)) (b / 2)
      simp only [natOpS_div $hops $hnh $hdm div, natOpS_mod $hops $hnh $hdm mod,
        recEq, natOpS_mul $hops $hnh mul, natOpS_add $hops $hnh add, $[($extra)],*]
      rfl))

/-- `Nat.land` on numerals. -/
theorem natOpS_land (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natLandName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natLandName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.land a b)) := by
  bitwise_numerals hops hnh hdm hf PinGen.landBaseCert PinGen.landRecCert []

/-- `Nat.lor` on numerals. -/
theorem natOpS_lor (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natLorName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natLorName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.lor a b)) := by
  have ⟨_, deps, _⟩ := hdm _ (by decide) _ hf
  have ⟨_, sub, _⟩ := ConLeche.natOpDepsOk_inv deps ConLeche.natSubName (by decide)
  have hsub := natOpS_sub hops hnh sub
  bitwise_numerals hops hnh hdm hf PinGen.lorBaseCert PinGen.lorRecCert [hsub]

/-- `Nat.xor` on numerals. -/
theorem natOpS_xor (hops : NatOps env M) (hnh : NatHeads env M)
    (hdm : DivMod env M)
    {ci : ConstantInfo}
    (hf : env.find? ConLeche.natXorName = some ci) :
    ∀ a b : Nat,
      SetTheory.app (SetTheory.app
          (M ConLeche.natXorName [])
          (natLitVal M a))
        (natLitVal M b)
      = natLitVal M ((Nat.xor a b)) := by
  bitwise_numerals hops hnh hdm hf PinGen.xorBaseCert PinGen.xorRecCert []

end ConLeche.Model
