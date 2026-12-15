module

public import ConLeche.Model.Inductives.GenRecExtra
import ConLeche.Model.Inductives.CtorCrest
public import ConLeche.Model.Inductives.GenRecRules

public section

/-!
# The generated rules' forward fit, on values (task NOTERM, L5 Gen bulk)

* `genSpineS_of` — `GenSpine` at a new recursor of a run.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Run

open ConLeche (TargetMajor BlockShape ClassGen ClassRead GenRecRun ClassGenScoped NestState
  consBlockRecsT mkFEnv)

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **`GenSpine` at a new recursor of a run**: its stored type's value telescope at every use is
the family's (`genTypeRows`), its prefix and major position the generator's
(`GenRecRun.prefix_eq`). -/
theorem genSpineS_of {Mc : Name → List Nat → V}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) {tys : Nat → Expr}
    (htys : ∀ c, c < out.length → tys c = (out.getD c default).1.type)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls Mc ψ R.g R.rd DB Dc mc cvc).Ok Mc out.length}
    {hS : ∀ ψ, (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules)) :
    GenSpine (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC) hS out pp)
      (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC) φ cv mI rP
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, -⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx]
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, -, -, -, hlpd, hres, -⟩ := ConLeche.classConstOk_inv hok0
  have hfresh := genRun_names_fresh R
  have hag : AgreeOn envC Mc (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC) hS
      out pp) := agreeOn_recConsM hfresh
  have htc : tys c = t.1.type := by rw [htys c hc, List.getD_eq_getElem?_getD, ht]; rfl
  have hmI' : pp.majorIdxAt c = genNT R.g R.rd c := hmI
  refine ⟨hmI', fun us hus => ⟨hrP, fun as => ?_⟩⟩
  simp only [teleS]
  rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hmI', ← evalTele_congr_M hag _ ρ₀ hres, ← htc]
  exact Iff.rfl

end Run

end ConLeche.Model
