module

public import ConLeche.Model.Inductives.WalkField
import ConLeche.Verify.LooseBVar
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Inductives.Arguments
import ConLeche.Semantics.EvalKit
import ConLeche.Model.Rules.Motive
import ConLeche.Model.Rules.OpenKit
import ConLeche.Model.Rules.IotaSound
import ConLeche.Verify.Inductives.Occurrences

public section

/-!
# The fields of a walked telescope

The positivity derivation walks a constructor's field telescope one field at a time (the
`tele` judgment).  `walkTele` reads field `i` off the derivation: its walked field
(`FieldRead`, WalkField.lean), and that at a fit `fs` of the telescope the field's type,
opened with the earlier fields at the levels `base + j ..`, is placed, well denoted and
contains `fs[i]`.  `nestOcc_later_field_false` reads U4 (`structUsedLater`): no later field's normal form
mentions a non-ordinary field.  `walkLift` and the recursors' field induction
(`InductFieldRec.lean`) use both.
-/

namespace ConLeche.Model

variable {lim : Nat}

universe u

section
open Sem SetModel SetTheory Tower
variable {E : Env} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree} {base : Nat} {n : Nat}
  {j : Nat} {e : Expr} {res : Expr} {ks : List NestFieldKind} {nds : List Expr}

/-- The walk records one normal form per field, and the telescope has `n` binders. -/
theorem posD_tele_length (h : PosD (pureOps (.verified lim)) E ctx (.tele prog base n j e ks nds res) ts) :
    nds.length = n ∧ (e.stripPis n).isSome = true := by
  induction n generalizing j e ks nds ts with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases h with
    | teleCons _ tail =>
      have ⟨len, strip⟩ := ih tail
      exact ⟨congrArg Nat.succ len, by
        simp only [Expr.stripPis, Option.isSome_map]
        exact stripPis_isSome_of_inst_fvar _ _ _ strip⟩

end

section
open Sem SetModel SetTheory Tower
variable {V : Type u} {M : Name → List Nat → V} {ψ : Name → Nat} {n : Nat} {i : Nat} {e : Expr}
  [SetTheory V]

/-- A fit's field `i` lies in the `i`-th domain, read at the earlier fields. -/
theorem fitsS_evalTele_mem {σ : Nat → V} {ρ : BVarIdx → V} {fs : List V}
    (strip : (e.stripPis n).isSome = true) (hi : i < n)
    (fit : FitsS (evalTele M ψ σ n ρ e) fs) :
    fs.getD i empty ∈ˢ eval M ψ σ (pushList (fs.take i) ρ) (piDom i e) := by
  induction n generalizing ρ fs e i with
  | zero => omega
  | succ n ih =>
    obtain ⟨_, b, rfl, sh⟩ := stripPis_succ strip
    cases fs with
    | nil => exact fit.elim
    | cons x xs =>
      cases i with
      | zero => exact fit.1
      | succ i =>
        exact ih (e := b) (i := i) (ρ := push x ρ) (fs := xs) sh (Nat.lt_of_succ_lt_succ hi) fit.2

end

section
open Sem

/-- Binder `j` of a closed spine that the rest does not use (`structUsedLater`) is mentioned by
no later domain. -/
theorem structUsedLater_nestOcc {bs : List Expr} {d i j : Nat} {e t : Expr}
    (h : structUsedLater (closeTelescope bs d t) 0 j = false)
    (lt : j < i) (he : bs[i]? = some e) : e.nestOcc [] (d + j) (d + j + 1) = false := by
  induction j generalizing d bs i with
  | zero =>
    cases bs with
    | nil => exact nomatch he
    | cons b bs =>
      simp only [structUsedLater, closeTelescope, Nat.zero_add, Expr.stripPis, Option.map_some,
        Expr.hasLooseBVarB_eq] at h
      cases i with
      | zero => omega
      | succ i => exact nestOcc_closeTelescope_domain (Nat.lt_succ_self _) (Expr.nestOcc_of_abstract1_closed _ d 0 h) he
  | succ j ih =>
    cases bs with
    | nil => exact nomatch he
    | cons b bs =>
      cases i with
      | zero => omega
      | succ i =>
        have len := (List.getElem?_eq_some_iff.mp (show bs[i]? = some e from he)).1
        have ⟨⟨pre, r⟩, strip⟩ := Option.isSome_iff_exists.mp
          (stripPis_isSome_le (by omega : j + 1 ≤ bs.length) (stripPis_closeTelescope bs (d + 1) t))
        have ⟨_, sub⟩ := stripPis_abstract1 _ d 0 strip
        simp only [structUsedLater, closeTelescope, Nat.zero_add, Expr.stripPis, sub, Option.map_some,
          Expr.hasLooseBVarB_eq] at h
        rw [show d + (j + 1) = d + 1 + j by omega]
        apply ih (bs := bs) (i := i) _ (by omega) he
        simp only [structUsedLater, Nat.zero_add, strip, Expr.hasLooseBVarB_eq]
        exact Expr.hasLooseBVar_of_abstract1 _ _ _ _ h

end

section
open Sem

/-- **U4, read**: at a non-ordinary field `j`, no later field's normal form mentions the level
`d + j`. -/
theorem nestOcc_later_field_false {n d j i : Nat} {ks : List NestFieldKind} {nds : List Expr} {e t : Expr}
    {k : NestFieldKind} (len : nds.length = n)
    (u4 : ((List.range n).any fun j => ks.getD j .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds d t) 0 j) = false)
    (lt : j < i) (hk : ks[j]? = some k) (ne : k ≠ .ordinary) (he : nds[i]? = some e) :
    e.nestOcc [] (d + j) (d + j + 1) = false := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  apply structUsedLater_nestOcc (t := t) _ lt he
  have unused := List.any_eq_false.mp u4 j (List.mem_range.mpr (by omega))
  simpa [List.getD_eq_getElem?_getD, hk, ne] using unused

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim

section
open Sem SetModel SetTheory Tower

universe u
variable {V : Type u} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {ψ : Name → Nat} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {base n j i : Nat} {e res : Expr} {ks : List NestFieldKind} {nds : List Expr}

/-- Field `i`, read at a fit of the first `i` fields: its walked field, and its opened type
reads as the telescope's `i`-th domain. -/
theorem walkPrefix (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    (h : PosD (pureOps (.verified lim)) E ctx (.tele prog base n j e ks nds res) ts)
    (fr : Frame (base + j) e) (hi : i < n) :
    ∃ a k nd us, ks[i]? = some k ∧ nds[i]? = some nd ∧ (∀ t ∈ us, t ∈ ts) ∧
      FieldRead lim E M ψ ctx prog us (base + j + i) a k nd ∧
      ∀ {σ fs}, FvarsOk M ψ σ e → WellDenotedTy M ψ σ ρ₀ e →
        FitsS (evalTele M ψ σ i ρ₀ e) fs →
        let τ := setFs σ (base + j) fs
        FvarsOk M ψ τ a ∧ WellDenotedTy M ψ τ ρ₀ a ∧
          eval M ψ τ ρ₀ a = eval M ψ σ (pushList fs ρ₀) (piDom i e) := by
  induction i generalizing n j e ks nds ts with
  | zero =>
    cases h with
    | teleNil => omega
    | @teleCons _ _ n _ a b _ _ _ _ _ _ _ dom tail =>
      have ⟨fa, _, _, _, sa, _⟩ := Rules.Frame.binder (.inr rfl) fr
      refine ⟨a, _, _, _, rfl, rfl, fun _ ht => List.mem_append_left _ ht,
        fieldRead wf claims dom fa, fun {σ fs} ok wd fit => ?_⟩
      rw [List.length_eq_zero_iff.mp fit.length_eq]
      exact ⟨ok.of_subset sa, (WD_forallE_hoist wd.1).1, rfl⟩
  | succ i ih =>
    cases h with
    | teleNil => omega
    | @teleCons _ _ n _ a b _ _ _ _ _ _ _ dom tail =>
        have ⟨fa, wb, bb, lb, sa, sb⟩ := Rules.Frame.binder (.inr rfl) fr
        have ⟨v, k, nd, us, hk, hd, sub, read, step⟩ :=
          ih tail (Rules.Frame.open fa wb bb lb) (Nat.lt_of_succ_lt_succ hi)
        refine ⟨v, k, nd, us, hk, hd, fun _ ht => List.mem_append_right _ (sub _ ht),
          by rw [show base + j + (i + 1) = base + (j + 1) + i by omega]; exact read, ?_⟩
        intro σ fs ok wd fit
        cases fs with
        | nil => exact fit.elim
        | cons x xs =>
          have ⟨da, db⟩ := WD_forallE_hoist wd.1
          have str := stripPis_isSome_of_inst_fvar _ _ _ (posD_tele_length tail).2
          have hxs : FitsS (evalTele M ψ σ i (push x ρ₀) b) xs := fit.2
          have len : xs.length = i := FitsS.length_eq hxs
          have tele := (evalTele_open (M := M) (φ := ψ) (σ := σ) (dom := a)
            x i 0 ρ₀ wb.fvarsBelow (Rules.stripPis_mono str (by omega))).1
          rw [instE_zero] at tele
          have ⟨valid, den, eq⟩ := step
            (FvarsOk.open (ok.of_subset sa) (ok.of_subset sb) fa.1 wb fit.1 da)
            ⟨(WD_open wb.fvarsBelow x _).mpr (db x fit.1).1,
              by rw [eval_open wb.fvarsBelow]; exact (db x fit.1).2⟩ (tele.symm ▸ hxs)
          refine ⟨valid, den, eq.trans ?_⟩
          rw [Rules.piDom_instantiate1 _ _ _ (Rules.stripPis_mono str (by omega)),
            Nat.zero_add, eval_instantiate1 (by simp [Expr.looseBVarsBounded] :
              (Expr.fvar (base + j) a).looseBVarsBounded 0 = true), eval_fvar, setF_same,
            pushList, pushList_push, len]
          exact eval_congr_σ (fun _ hl => setF_lt _ hl) _ (Rules.fvarsBelow_piDom _ wb.fvarsBelow)

/-- **Field `i` of a walked telescope**: its kind `k`, its normal form `nd` and its walked field
(`FieldRead`); and at every fit `fs` of the telescope, the opened field type `a` is placed and
well denoted at the valuation with the earlier fields at the levels `base + j ..`, and
contains `fs[i]`. -/
theorem walkTele (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    (h : PosD (pureOps (.verified lim)) E ctx (.tele prog base n j e ks nds res) ts)
    (fr : Frame (base + j) e) (hi : i < n) :
    ∃ a k nd us, ks[i]? = some k ∧ nds[i]? = some nd ∧ (∀ t ∈ us, t ∈ ts) ∧
      FieldRead lim E M ψ ctx prog us (base + j + i) a k nd ∧
      ∀ {σ fs}, FvarsOk M ψ σ e → WellDenotedTy M ψ σ ρ₀ e →
        FitsS (evalTele M ψ σ n ρ₀ e) fs →
        let τ := setFs σ (base + j) (fs.take i)
        FvarsOk M ψ τ a ∧ WellDenotedTy M ψ τ ρ₀ a ∧ fs.getD i empty ∈ˢ eval M ψ τ ρ₀ a := by
  have ⟨a, k, nd, us, hk, hd, sub, read, step⟩ := walkPrefix wf claims h fr hi
  refine ⟨a, k, nd, us, hk, hd, sub, read, fun ok wd fit => ?_⟩
  have ⟨fv, dw, eq⟩ := step ok wd (Rules.fitsS_evalTele_take _ _ _ (Nat.le_of_lt hi) fit)
  exact ⟨fv, dw, eq.symm ▸ fitsS_evalTele_mem (posD_tele_length h).2 hi fit⟩

end

section
open Sem

end
end ConLeche.Model.IndSig lim
