module

public import ConLeche.Model.BasisConsS
public import ConLeche.Semantics.DivModEval

public section

/-!
# The WF-recursive `Nat` operations' guarded clauses on values (task NOTERM, L4)

The value form of `Model/DivMod.lean`.  `DivModS` (`Model/Env/LawsS.lean`) states
`DivModClausesV` at the model's level-free constants `fun n => M n []`, so the law is a pure
value fact over finitely many stored names:

* `divModClausesV_congr` — the clauses read the valuation only at `dmValNames c` (model-free;
  moved here from `Model/DivMod.lean`, which imports this file);
* `divModS_cons_fresh` — preservation across a fresh cons that is no WF operation: every name
  the clauses read is stored (`dmValNames_stored`), so the agreement moves none of them;
* `eqLawS_cons_valueKind` — the `Eq` law at a value-kind cons, with no freshness premise
  (the `eq_law`/`reduce_ops` transports at a fresh cons are `Model/BasisConsS`'s).

The establishment at the operation's own install is `Model/DivModCertS.lean`.
-/

namespace ConLeche.Model
open ConLeche.Semantics
open ConLeche.Sem ConLeche.SetModel SetTheory

open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal
  ReducibilityHint natOpGuard natLitSupported)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The names a clause block reads -/

/-- Every head a `DivModClausesV` block can mention: the frame's `Nat`
and its two constructors, the two `Bool` constructors, the guard's
`Nat.ble`, the operation itself, and its recurrence dependencies.
(`natBleName` is in `natOpDeps c` for every WF-recursive `c`, but it is
listed here too so the congruence's users need not know that.) -/
@[expose] def dmValNames (c : Name) : List Name :=
  ConLeche.natName :: ConLeche.boolTrueName :: ConLeche.boolFalseName ::
    ConLeche.natZeroName :: ConLeche.natSuccName :: ConLeche.natBleName ::
    c :: ConLeche.natOpDeps c

-- The nine branches sit at different depths of `DivModClausesV`'s
-- `if`-chain, so `if_true` fires in one of them and `if_false` in the
-- rest.
set_option linter.unusedSimpArgs false in
/-- **The clauses read the valuation only at `dmValNames`.**  Proved
per operation: with `c` concrete the `if`-chain reduces to one branch,
and that branch's heads are exactly the ones supplied. -/
theorem divModClausesV_congr {val val' : Name → V} {c : Name} {x y : V}
    (hc : c ∈ ConLeche.natDivModNames)
    (h : ∀ n ∈ dmValNames c, val n = val' n) :
    DivModClausesV V val c x y ↔ DivModClausesV V val' c x y := by
  have hT := h ConLeche.boolTrueName (by simp [dmValNames])
  have hF := h ConLeche.boolFalseName (by simp [dmValNames])
  have hZ := h ConLeche.natZeroName (by simp [dmValNames])
  have hS := h ConLeche.natSuccName (by simp [dmValNames])
  have hB := h ConLeche.natBleName (by simp [dmValNames])
  rcases (show c = ConLeche.natDivName ∨ c = ConLeche.natModName ∨
      c = ConLeche.natGcdName ∨ c = ConLeche.natLandName ∨
      c = ConLeche.natLorName ∨ c = ConLeche.natXorName ∨
      c = ConLeche.natShiftLeftName ∨ c = ConLeche.natShiftRightName
      from by
    simpa [ConLeche.natDivModNames] using hc) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc' := h ConLeche.natDivName (by decide)
    have hSub := h ConLeche.natSubName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hSub]
  · have hc' := h ConLeche.natModName (by decide)
    have hSub := h ConLeche.natSubName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hSub]
  · have hc' := h ConLeche.natGcdName (by decide)
    have hMod := h ConLeche.natModName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hMod]
  · have hc' := h ConLeche.natLandName (by decide)
    have hAdd := h ConLeche.natAddName (by decide)
    have hMul := h ConLeche.natMulName (by decide)
    have hDiv := h ConLeche.natDivName (by decide)
    have hMod := h ConLeche.natModName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hAdd,
      hMul, hDiv, hMod]
  · have hc' := h ConLeche.natLorName (by decide)
    have hAdd := h ConLeche.natAddName (by decide)
    have hSub := h ConLeche.natSubName (by decide)
    have hMul := h ConLeche.natMulName (by decide)
    have hDiv := h ConLeche.natDivName (by decide)
    have hMod := h ConLeche.natModName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hAdd,
      hSub, hMul, hDiv, hMod]
  · have hc' := h ConLeche.natXorName (by decide)
    have hAdd := h ConLeche.natAddName (by decide)
    have hMul := h ConLeche.natMulName (by decide)
    have hDiv := h ConLeche.natDivName (by decide)
    have hMod := h ConLeche.natModName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hAdd,
      hMul, hDiv, hMod]
  · have hc' := h ConLeche.natShiftLeftName (by decide)
    have hSub := h ConLeche.natSubName (by decide)
    have hMul := h ConLeche.natMulName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hSub,
      hMul]
  · have hc' := h ConLeche.natShiftRightName (by decide)
    have hSub := h ConLeche.natSubName (by decide)
    have hDiv := h ConLeche.natDivName (by decide)
    simp +decide only [DivModClausesV, ite_false, ite_true, hT, hF, hZ, hS, hB, hc', hSub,
      hDiv]

/-! ## Every mentioned head is stored -/

/-- **The guard stores every head the clauses read.**  `natOpGuard`'s
inversion supplies the numeral heads (`natLitSupported`), the
dependencies, and — because a WF-recursive name is in the `Bool`
branch of the guard — the two `Bool` constructors; the operation
itself is stored by hypothesis. -/
theorem dmValNames_stored {c : Name} (hc : c ∈ ConLeche.natDivModNames)
    (hg : natOpGuard env c = true) (hcs : (env.find? c).isSome = true) :
    ∀ n ∈ dmValNames c, (env.find? n).isSome = true := by
  obtain ⟨hs, hdeps, hbool⟩ := ConLeche.natOpGuard_inv hg
  obtain ⟨⟨ciT, hfT, -⟩, ⟨ciF, hfF, -⟩⟩ :=
    hbool (Or.inr (Or.inr (by simpa using hc)))
  obtain ⟨cvN, caps, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN, hfZ, hfS, -⟩ :=
    ConLeche.natLitSupported_inv hs
  have hble : ConLeche.natBleName ∈ ConLeche.natOpDeps c := by
    rcases (show c = ConLeche.natDivName ∨ c = ConLeche.natModName ∨
        c = ConLeche.natGcdName ∨ c = ConLeche.natLandName ∨
        c = ConLeche.natLorName ∨ c = ConLeche.natXorName ∨
        c = ConLeche.natShiftLeftName ∨ c = ConLeche.natShiftRightName
        from by
      simpa [ConLeche.natDivModNames] using hc) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro n hn
  simp only [dmValNames, List.mem_cons] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
  · simp [hfN]
  · simp [hfT]
  · simp [hfF]
  · simp [hfZ]
  · simp [hfS]
  · exact hdeps _ hble
  · exact hcs
  · exact hdeps n hn

/-! ## Preservation across a fresh cons -/

/-- **One WF operation's entry at a fresh cons** that is not it: the guard and pins by
`natOpGuard_cons`/`natOpDepsOk_cons`, the clauses by `divModClausesV_congr` at the stored
heads, which the agreement does not move. -/
theorem divModS_entry_cons {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : DivModS env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    {c : Name} (hcN : c ∈ ConLeche.natDivModNames) (hne : c₀.name ≠ c) {ci : ConstantInfo}
    (hf₂ : (env.consC c₀).find? c = some ci) :
    natOpGuard (env.consC c₀) c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk (env.consC c₀)) = true ∧
    ∀ x y : V, x ∈ˢ M' ConLeche.natName [] → y ∈ˢ M' ConLeche.natName [] →
      DivModClausesV V (fun n => M' n []) c x y := by
  rw [find?_consC_ne hne] at hf₂
  obtain ⟨hg, hpin, hclauses⟩ := h c hcN ci hf₂
  have hstored := dmValNames_stored hcN hg (by simp [hf₂])
  have hmove : ∀ n ∈ dmValNames c, M n = M' n := fun n hn => hag n (hstored n hn)
  have hnat : M ConLeche.natName = M' ConLeche.natName := hmove _ (by simp [dmValNames])
  refine ⟨ConLeche.Verify.natOpGuard_cons hfresh hg,
    ConLeche.Verify.natOpDepsOk_cons hfresh hpin, fun x y hx hy => ?_⟩
  rw [← hnat] at hx hy
  exact (divModClausesV_congr hcN (fun n hn => by rw [hmove n hn])).mp (hclauses x y hx hy)

/-- **`DivModS` at a fresh cons that is no WF operation.** -/
theorem divModS_cons_fresh {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : DivModS env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    (hnothead : c₀.name ∉ ConLeche.natDivModNames) :
    DivModS (env.consC c₀) M' := fun c hcN _ hf₂ =>
  divModS_entry_cons h hfresh hag hcN (by rintro rfl; exact hnothead hcN) hf₂

/-- **`EqLawS` at a value-kind cons**, with no freshness premise: `Eq`'s pin is an `indInfo`,
so a non-inductive cons named `Eq` makes the law's premise false (`basis_pinned` at the
extension). -/
theorem eqLawS_cons_valueKind {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : EqLawS env M) (hag : AgreeOn env M M')
    (hbp : BasisPinnedS (env.consC c₀) M')
    (hnotind : ∀ cv caps, c₀ ≠ .indInfo cv caps) :
    EqLawS (env.consC c₀) M' := by
  by_cases hn : c₀.name = ConLeche.eqName
  · intro ci _ hfind _
    exfalso
    have hf' := hfind
    rw [ConLeche.Env.find?_cons, ite_eq_left hn] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨hc, -, -⟩ := (hbp ConLeche.eqName c₀ hfind (by decide)).1
    generalize c₀.toConstantVal.levelParams = ps at hc
    exact hnotind _ _ hc
  · exact eqLawS_cons_fresh h hag hn

end ConLeche.Model
