module

public import ConLeche.Model.Inductives.GenRuleSyn
public import ConLeche.Semantics.EvalGen

public section

/-!
# The stored generated rule on values (task NOTERM, wave B, L5 Gen bulk F1)

-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor classGenRule
  closeLams ScB ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- `genMinorSlot` is the generator's slot search. -/
theorem genMinorSlot_eq (g : ClassGen) (rd : ClassRead) (c j : Nat) :
    genMinorSlot g rd c j = (genSlotOf g (genClsOf rd c) (genCtorAt g rd c j).cv.name).getD 0 :=
  rfl

/-- An `ih` λ of the generated rule is scoped at the rule frame, and closes as `eval_closeLams`
asks. -/
theorem ih_scoped {g : ClassGen} (hg : ClassGenScoped g) {x : ClassCtor} {fvs ws : List Expr}
    (hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty)
    {q : Nat × Nat × Nat} (hq : q.1 < x.nF) (hw : ScB (g.pre.length + x.nF) (ws.getD q.1 default))
    {r : Name} {rlvls : List Level} {xs idx : List Expr}
    (hparts : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx)) :
    CloseOk closeLams (g.pre.length + x.nF) (xs.map g.binder)
      (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
        [Expr.mkAppN (fvs.getD q.1 default) xs])) ∧
    ScB (g.pre.length + x.nF) (closeLams (xs.map g.binder) (g.pre.length + x.nF)
      (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
        [Expr.mkAppN (fvs.getD q.1 default) xs]))) := by
  obtain ⟨hxl, hxs, hidx⟩ := ConLeche.ClassGen.ihParts_scoped hw (Nat.le_refl _) hparts
  have hbs : ∀ (k : Nat) (nd : Expr), (xs.map g.binder)[k]? = some nd →
      ScB (g.pre.length + x.nF + k) nd := by
    intro k nd hk
    rw [List.getElem?_map] at hk
    cases hx : xs[k]? with
    | none => rw [hx] at hk; exact nomatch hk
    | some y =>
      rw [hx] at hk
      obtain rfl := (Option.some.inj hk).symm
      obtain ⟨ty, hye, hty⟩ := hxs k y hx
      exact ScB.binder g hye hty
  have hbody : ScB (g.pre.length + x.nF + (xs.map g.binder).length)
      (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
        [Expr.mkAppN (fvs.getD q.1 default) xs])) := by
    rw [List.length_map, hxl]
    refine ScB.mkAppN (ScB.const _ _ _) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨T, hT, hTs⟩ := genPvars_scoped hg k _ (List.getElem?_eq_getElem hk)
        rw [hT]
        have := genPvars_length g
        exact ScB.fvar (by omega) hTs
      · exact hidx a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      obtain ⟨ty, hf, hty⟩ := hfvs q.1 hq
      rw [hf]
      refine ScB.mkAppN (ScB.fvar (by omega) hty) fun b hb => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨ty', hye, hty'⟩ := hxs k _ (List.getElem?_eq_getElem hk)
      rw [hye]
      exact ScB.fvar (by omega) hty'
  exact ⟨closeOk_closeLams_of_scoped hbs hbody, ScB.of_closeLams hbs hbody⟩

/-- **A λ-telescope applies along a fit** of a telescope of types. -/
theorem spineOk_lamTele {n : Nat} (T : TeleS V n) {g : List V → V} {as : List V}
    (hT : TeleTy T) (h : FitsS T as) : SpineOk (lamTele T g) as := by
  induction T generalizing as g with
  | nil => cases as with
    | nil => trivial
    | cons => nomatch h
  | cons A T ih =>
    cases as with
    | nil => nomatch h
    | cons a as =>
      have ⟨ha, hfit⟩ := FitsS_cons.mp h
      have ⟨hA, hT'⟩ := TeleTy_cons.mp hT
      rw [lamTele_cons]
      refine ⟨appliesTo_lamV hA ha, ?_⟩
      rw [app_lamV ha]
      exact ih a (hT' a ha) hfit

end ConLeche.Model
