module

import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Verify.IndFrame
import ConLeche.Semantics.EvalGen
public import ConLeche.Model.Inductives.GenRecAssembly

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Expr Name ConstantVal ClassGen ClassRead ClassCtor ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The applied field of an `ih` -/

/-- The frame's valuation reads the decoding's field `i` at its level `rP + i`. -/
theorem setFs_frame_field {xs fs : List V} {i D : Nat} (hD : xs.length + i < D)
    (hi : i < fs.length) (as : List V) :
    setFs (setFs σ₀ 0 (xs ++ fs)) D as (xs.length + i) = fs.getD i empty := by
  rw [setFs_lt as hD]
  have h := setFs_at (xs ++ fs) (σ := (σ₀ : Nat → V)) (i := 0) (k := xs.length + i)
    (by simp; omega)
  rw [Nat.zero_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- **An `ih`'s applied field is the decoding's field applied** along the `ih` telescope: the
`ih` of the recursive field `r = (i, t, tele)` applies the field variable `fvar (rP + i)` to the
`ih` binders `fvar (rP + nF + k)`, read at the frame's values. -/
theorem genIhdS_x {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen} {rd : ClassRead}
    {xs fs : List V} {c j : Nat} {x : ClassCtor} (hxe : genCtorAt g rd c j = x)
    {fvs : List Expr} {res : Expr}
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    (hxl : xs.length = g.pre.length) (hfl : fs.length = x.nF)
    {l : Nat} {r : Nat × Nat × Nat} (hr : x.recs[l]? = some r) {q : GenIh V}
    (hq : (genIhd M φ g rd xs c j fs)[l]? = some q) :
    ∀ as, as.length = q.n → q.x as = appList (fs.getD r.1 empty) as := by
  subst hxe
  unfold genIhd at hq
  rw [List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hq
  subst hq
  have hi : r.1 < (genCtorAt g rd c j).nF := ClassCtor.recs_lt (List.mem_of_getElem? hr)
  have hfvl := ConLeche.Verify.openPisAtFvars_length _ hop
  obtain ⟨ty, hfv⟩ := ConLeche.openPisAtFvars_index _ _ _ hop r.1 (fvs.getD r.1 default)
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
  intro as has
  simp only [genRecField, GenRecField.read, genW, genFvs, hop, Option.map_some, Option.getD_some] at has ⊢
  generalize hP : g.ihParts r.2.1 r.2.2
    (((ConLeche.targetPiDomsWith fvs (genCtorAt g rd c j).tyN).getD []).getD r.1 default)
    (g.pre.length + (genCtorAt g rd c j).nF) = P
  -- the `ih` binders are the frame's next free variables
  have hbs : ∀ (k : Nat) (y : Expr), (P.getD ([], [])).1[k]? = some y →
      ∃ ty, y = .fvar (g.pre.length + (genCtorAt g rd c j).nF + k) ty := by
    cases P with
    | none => intro k y hk; exact nomatch hk
    | some p =>
      obtain ⟨bs, idx⟩ := p
      unfold ClassGen.ihParts at hP
      obtain ⟨⟨ys, leaf⟩, hop2, hP⟩ := Option.bind_eq_some_iff.mp hP
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, -⟩ := hP
      exact ConLeche.openPisAtFvars_index _ _ _ hop2
  rw [eval_mkAppN, ← List.foldl_map (g := fun v (a : V) => app v a), hfv, eval_fvar]
  have hlen : ((P.getD ([], [])).1).length = as.length := by
    rw [has, hP, List.length_map]
  rw [eval_fvars_setFsAt _ _ hbs (by omega), hlen, List.take_length, ← hxl,
    setFs_frame_field (by omega) (by omega)]
  rfl

end ConLeche.Model
