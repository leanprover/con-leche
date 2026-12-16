module

public import ConLeche.Model.Inductives.GenRecAssembly
import ConLeche.Semantics.EvalGen
import ConLeche.Model.RecRulesCons

public section

/-!
# The generated recursors' type rows (task NOTERM, wave B, L5 Gen bulk F1)

The reading half of `GenRows.types` (`GenRecFinal.lean`): a new recursor's stored type is the
generated one (`classGenRecTy` at its class), so at the family `genFamOf` — whose telescope IS
the stored type's value telescope and whose body is the prefix's motive slot applied — the
type has the family's binders (`stripPis`), its value telescope at the recursors' model is the
family's (`TeleEq`, by `evalTele_congr_M`: the stored type resolves in the constructors'
environment, where the two models agree), and its body is the family's (`evalTele_classGenRecTy`).

`genTypeRows` takes the stored type `tys c`, its generation and its resolution as premises; the
model-free conjuncts of `types` (the name, the position, the level parameters, the `recInfo`
shape) and its grading conjunct are other rows.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ClassGen ClassGenScoped ClassRead classGenRecTy ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The type rows of a generated recursor** at the family `genFamOf`: the stored type
`tys c` has the family's binders, its value telescope at the recursors' model `M'` (agreeing
with `Mc` on the constructors' environment, where the type resolves) is the family's, and so is
its body. -/
theorem genTypeRows {envC : Env} {Mc M' : Name → List Nat → V} (hag : AgreeOn envC Mc M')
    {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead} {K : Nat} {tys : Nat → Expr}
    {C : (Name → Nat) → TgtCls V} {hC : ∀ ψ, (C ψ).Ok Mc K}
    {hCdef : ∀ ψ, (C ψ).Def g.pre.length K}
    {hS : ∀ ψ, (genFamOf Mc g rd K tys ψ (C ψ) (hC ψ) (hCdef ψ)).Split} {c : Nat}
    (hT : classGenRecTy g (genClsOf rd c) = some (tys c))
    (hmot : genMotPos g (genClsOf rd c) < g.pre.length)
    (hres : (tys c).constsResolve envC = true) :
    ((tys c).stripPis (genNT g rd c + 1)).isSome = true ∧
    (∀ ψ : Name → Nat,
      TeleEq (((genFamOf Mc g rd K tys ψ (C ψ) (hC ψ) (hCdef ψ)).fam (hS ψ)).T c)
        (evalTele M' ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c))) ∧
    ∀ (ψ : Name → Nat) (as : List V),
      FitsS (((genFamOf Mc g rd K tys ψ (C ψ) (hC ψ) (hCdef ψ)).fam (hS ψ)).T c) as →
      ((genFamOf Mc g rd K tys ψ (C ψ) (hC ψ) (hCdef ψ)).fam (hS ψ)).B c as =
        eval M' ψ σ₀ (pushList as ρ₀) (piBody (genNT g rd c + 1) (tys c)) := by
  obtain ⟨-, -, -, -, hs, -, -⟩ := evalTele_classGenRecTy (M := Mc) (φ := fun _ => 0) hg hT hmot
    σ₀ ρ₀
  refine ⟨hs, fun ψ => ?_, fun ψ as hfit => ?_⟩
  · show TeleEq (evalTele Mc ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c)) _
    rw [evalTele_congr_M hag _ ρ₀ hres]
    exact TeleEq.refl _
  · obtain ⟨-, -, -, -, -, -, hB⟩ := evalTele_classGenRecTy (M := Mc) (φ := ψ) hg hT hmot σ₀ ρ₀
    have hl : as.length = genNT g rd c + 1 := hfit.length_eq
    rw [← eval_congr_M hag _ (constsResolve_piBody _ hres),
      show genNT g rd c + 1 = g.pre.length + (g.cls.getD (genClsOf rd c) default).nIdx + 1
        from rfl, hB as hl]
    have heq := hfit.eq_dropLast
    have hL : as.dropLast.length = g.pre.length + genNIdx g rd c := by
      rw [List.length_dropLast, hl]; rfl
    show appList ((as.dropLast.take g.pre.length).getD (genMotPos g (genClsOf rd c)) empty)
        (as.dropLast.drop g.pre.length ++ [as.getLastD pt]) = _
    have h2 : appList (as.getD (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ (genClsOf rd c)).getD 0)
          empty) (as.drop g.pre.length) =
        appList ((as.dropLast ++ [as.getLastD pt]).getD
          (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ (genClsOf rd c)).getD 0) empty)
          ((as.dropLast ++ [as.getLastD pt]).drop g.pre.length) := by rw [← heq]
    rw [h2, List.drop_append_of_le_length (by omega)]
    congr 1
    show _ = (as.dropLast ++ [as.getLastD pt]).getD (genMotPos g (genClsOf rd c)) empty
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hmot, ↓reduceIte,
      List.getElem?_append_left (show genMotPos g (genClsOf rd c) < as.dropLast.length by omega)]

end ConLeche.Model
