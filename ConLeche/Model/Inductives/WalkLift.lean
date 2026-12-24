module

public import ConLeche.Model.Inductives.WalkSlot
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.OpenKit
import ConLeche.Semantics.EvalGen

public section

/-!
# A constructor's fit is accessible, from its fields

`walkLift` turns the derivation of one constructor telescope (the `tele` judgment, opened at
the hole bound `ctx.hiAt prog.length`) into supports of the telescope's fits along a support
relation `R`.  Its premise is a support of each field's reading along `PrefixRel`: `R` with
the earlier fields at common values.  The resulting bound reads only the parameters (by U4,
`prefixInv`), and the result indices are equal at related valuations (`posD_tele_target_eval`).
`Stored.support` (Support.lean) uses it at the block's own constructors,
`constructorSupport` (SupportConstructors.lean) at a container frame's.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {ctx : NestCtx} {prog : List NestHole} [SetTheory V]

/-- Placing fields above the holes changes no admissible item's holding. -/
theorem supportHolds_setFs {σ : Nat → V} {o : Occ V} (adm : SupportAdm ctx prog o) (fs : List V) :
    supportHolds (setFs σ (ctx.hiAt prog.length) fs) o ↔ supportHolds σ o := by
  cases adm with
  | intro lookup _ =>
    unfold supportHolds
    rw [setFs_lt _ (nestHoleAt_some lookup).2]

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V} {ψ : Name → Nat}
  {u n : Nat} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {R : SupportFrames V} {e res : Expr} {ks : List NestFieldKind} {nds : List Expr}

/-- **The telescope is safe along `R`**: at every valuation of the relation it is placed and well
denoted, and at a `Type`-valued level its domains lie in the universe `u`. -/
structure WalkSafe (u : Nat) (R : SupportFrames V) (M : Name → List Nat → V)
    (ψ : Name → Nat) (n : Nat) (e : Expr) : Prop where
  read : ∀ σ, R σ σ → FvarsOk M ψ σ e ∧ WellDenotedTy M ψ σ ρ₀ e
  small : ∀ σ, R σ σ → u ≠ 0 → TeleIn u (evalTele M ψ σ n ρ₀ e)

/-- `R` with the first `i` fields at a common value list `fs`, placed at the levels `d ..`; `fs`
fits the telescope's first `i` fields on both sides. -/
inductive PrefixRel (M : Name → List Nat → V) (ψ : Name → Nat) (R : SupportFrames V)
    (e : Expr) (d i : Nat) : SupportFrames V where
  | intro {σ τ fs} : R σ τ → FitsS (evalTele M ψ σ i ρ₀ e) fs →
    FitsS (evalTele M ψ τ i ρ₀ e) fs → PrefixRel M ψ R e d i (setFs σ d fs) (setFs τ d fs)

/-- `PrefixRel` is a support relation. -/
theorem prefixRel (rel : SupportRel u ctx prog R) (i : Nat) :
    SupportRel u ctx prog (PrefixRel M ψ R e (ctx.hiAt prog.length) i) := by
  constructor
  · intro _ _ h l hl
    cases h with
    | @intro σ τ fs r _ _ =>
      let d := ctx.hiAt prog.length
      by_cases lo : l < d
      · rw [setFs_lt _ lo, setFs_lt _ lo, rel.agree _ _ r _ hl]
      by_cases hi : d + fs.length ≤ l
      · rw [setFs_ge _ hi, setFs_ge _ hi, rel.agree _ _ r _ hl]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
      rw [setFs_at _ (by omega), setFs_at _ (by omega)]
  · intro _ _ h
    cases h with | intro r x y => exact .intro (rel.symm _ _ r) y x
  · intro _ _ h
    cases h with | intro r x _ => exact .intro (rel.refl _ _ r) x x
  intro hu _ _ h o adm
  cases h with
  | intro r _ _ =>
    have ptAdm : SupportAdm ctx prog (o.1, o.2.1, (pt : V)) := by
      cases adm with | intro a b => exact .intro a b
    rw [supportHolds_setFs ptAdm]
    exact rel.free hu _ _ r o adm

/-- **A walked telescope's fit is accessible**: given a support of every field's reading along
`PrefixRel`, with a bound that reads only `SupportDepends` of the field's normal form, there
is a small bound `A` that reads only the parameters such that every fit `fs` at a valuation
`σ` of `R` has a support under `A σ`; at every related `τ` holding it, `fs` is a fit and the
result indices are equal. -/
theorem walkLift (wf : EnvWF E) (claims : HarvestClaims lim E M ψ) (rel : SupportRel u ctx prog R)
    (tele : PosD (pureOps (.verified lim)) E ctx (.tele prog (ctx.hiAt prog.length) n 0 e ks nds res) ts)
    (fr : Frame (ctx.hiAt prog.length) e) (safe : WalkSafe u R M ψ n e)
    (u4 : ((List.range n).any fun j => ks.getD j .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds (ctx.hiAt prog.length) res) 0 j) = false)
    (free : res.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true)
    (fields : ∀ i, i < n → ∀ a k nd us, (∀ t ∈ us, t ∈ ts) →
      FieldRead lim E M ψ ctx prog us (ctx.hiAt prog.length + i) a k nd →
      let Q := PrefixRel M ψ R e (ctx.hiAt prog.length) i
      SupportRel u ctx prog Q → (∀ σ, Q σ σ → FvarsOk M ψ σ a ∧ WellDenotedTy M ψ σ ρ₀ a) →
      (∀ σ, Q σ σ → u ≠ 0 → eval M ψ σ ρ₀ a ∈ˢ univ u) →
      ∃ A, SupportOn u ctx prog Q A (fun σ => eval M ψ σ ρ₀ a) ∧
        InvOnF (SupportDepends ctx prog nd) A) :
    ∃ A, InvOnF (· < ctx.nP) A ∧ (∀ σ, SmallAt u (A σ)) ∧
      ∀ σ, R σ σ → ∀ fs, FitsS (evalTele M ψ σ n ρ₀ e) fs →
        ∃ (B : V) (g : V → Occ V), B ⊆ˢ A σ ∧
          (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
          ∀ τ, R σ τ → (∀ b, b ∈ˢ B → supportHolds τ (g b)) →
            FitsS (evalTele M ψ τ n ρ₀ e) fs ∧
            (piBody n e).getAppArgs.map (eval M ψ σ (pushList fs ρ₀)) =
              (piBody n e).getAppArgs.map (eval M ψ τ (pushList fs ρ₀)) := by
  classical
  let d := ctx.hiAt prog.length
  let ord := fun l => ks.getD l .ordinary == .ordinary
  have ⟨len, strip⟩ := posD_tele_length tele
  have slots := fun (i : Nat) (hi : i < n) => walkPrefix wf claims tele fr hi
  have data : ∀ i, i < n → ∃ (a nd : Expr) (A : (Nat → V) → V),
      nds[i]? = some nd ∧ ScB (d + i) nd ∧
      (ord i = true → nd.nestOcc ctx.names ctx.nP d = false) ∧
      SupportOn u ctx prog (PrefixRel M ψ R e d i) A (fun σ => eval M ψ σ ρ₀ a) ∧
      InvOnF (SupportDepends ctx prog nd) A ∧
      ∀ σ, R σ σ → ∀ fs, FitsS (evalTele M ψ σ i ρ₀ e) fs →
        eval M ψ (setFs σ d fs) ρ₀ nd = eval M ψ (setFs σ d fs) ρ₀ a ∧
        eval M ψ (setFs σ d fs) ρ₀ a = eval M ψ σ (pushList fs ρ₀) (piDom i e) := by
    intro i hi
    have ⟨a, k, nd, us, hk, hd, sub, read, step⟩ := slots i hi
    have ⟨sc, no, eq⟩ := read.normal
    have readAt := fun σ h fs (fit : FitsS (evalTele M ψ σ i ρ₀ e) fs) =>
      step (safe.read σ h).1 (safe.read σ h).2 fit
    have q := fields i hi a k nd us sub read (prefixRel rel i)
    have rq : ∀ σ τ, PrefixRel M ψ R e d i σ τ →
        (FvarsOk M ψ σ a ∧ WellDenotedTy M ψ σ ρ₀ a) ∧ (u ≠ 0 → eval M ψ σ ρ₀ a ∈ˢ univ u) := by
      intro _ _ h
      cases h with
      | intro r fit _ =>
        have ⟨fv, wd, val⟩ := readAt _ (rel.refl _ _ r) _ fit
        refine ⟨⟨fv, wd⟩, fun hu => ?_⟩
        simp only [Nat.add_zero] at val
        unfold d
        rw [val]
        exact teleIn_domain strip hi (safe.small _ (rel.refl _ _ r) hu) fit
    have ⟨A, support, inv⟩ := q (fun σ h => (rq σ σ h).1) (fun σ h => (rq σ σ h).2)
    refine ⟨a, nd, A, hd, sc, fun ho => no ?_, support, inv, fun σ h fs fit => ?_⟩
    · simpa [ord, List.getD_eq_getElem?_getD, hk] using ho
    have ⟨fv, wd, val⟩ := readAt σ h fs fit
    exact ⟨eq fv wd, val⟩
  let A := fun i => if h : i < n then (data i h).choose_spec.choose_spec.choose else fun _ => empty
  let F := fun (σ : Nat → V) i fs (_ : List V) => A i (setFs σ d fs)
  let D := fun (σ : Nat → V) i fs (_ : List V) => eval M ψ (setFs σ d fs) ρ₀ (nds.getD i default)
  let bound := fun σ => teleBound u ord (F σ) (D σ) [] 0 n []
  refine ⟨fun σ => bound (paramPart ctx.nP σ), fun σ τ ag => congrArg bound ?_,
    fun _ hu => teleBoundS_mem hu _ _ _ _ _ _ _, ?_⟩
  · funext l
    unfold paramPart
    split
    · exact ag _ (by assumption)
    rfl
  intro σ hσ fs fit
  let μ := paramPart ctx.nP σ
  suffices ∃ (B : V) (g : V → Occ V), B ⊆ˢ bound μ ∧
      (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
      ∀ τ, R σ τ → (∀ b, b ∈ˢ B → supportHolds τ (g b)) → FitsS (evalTele M ψ τ n ρ₀ e) fs by
    have ⟨B, g, sub, ok, lift⟩ := this
    exact ⟨B, g, sub, ok, fun τ r held => ⟨lift τ r held,
      posD_tele_target_eval tele fr.1 free (rel.agree _ _ r) fs fit.length_eq⟩⟩
  refine support_collect (F μ) (D μ) ord fit.length_eq ?_
  intro i hi pre agr
  have ⟨hd, sc, no, onA, inv, val⟩ := (data i hi).choose_spec.choose_spec.choose_spec
  have prefit := Rules.fitsS_evalTele_take i n _ (Nat.le_of_lt hi) fit
  have atPre : PrefixRel M ψ R e d i (setFs σ d (fs.take i)) (setFs σ d (fs.take i)) :=
    .intro hσ prefit prefit
  have ⟨normal, eq⟩ := val _ hσ _ prefit
  have norm : eval M ψ (setFs σ d (fs.take i)) ρ₀ (data i hi).choose ∈ˢ univ u ∨ u = 0 := by
    by_cases hu : u = 0
    · exact .inr hu
    rw [eq]
    exact .inl (teleIn_domain strip hi (safe.small _ hσ hu) prefit)
  have small : SmallAt u (eval M ψ (setFs σ d (fs.take i)) ρ₀ (data i hi).choose) :=
    fun hu => mem_tg_of_mem_univ (norm.resolve_right hu)
  have mem := fitsS_evalTele_mem strip hi fit
  rw [← eq] at mem
  unfold F A
  rw [dite_eq_left hi, ← prefixInv (σ := σ) len hi hd sc u4 fit.length_eq agr inv]
  refine ⟨onA.small _ atPre, fun ho => ?_, ?_⟩
  · unfold D
    rw [List.getD_eq_getElem?_getD, hd, Option.getD_some, ← prefixInv (σ := σ)
      len hi hd sc u4 fit.length_eq agr (supportDepends_inv (M := M) (ψ := ψ) (no ho)), normal]
    exact ⟨small, mem⟩
  have ⟨B, g, sub, ok, lift⟩ := onA.transfer _ atPre _ mem
    (fun hu => (tg_isTGUniverse hu).transitive (small hu) mem)
  refine ⟨B, g, sub, fun b hb => ⟨(ok b hb).1,
    (supportHolds_setFs (ok b hb).1 _).mp (ok b hb).2⟩, fun τ r held pf => ?_⟩
  have here := lift _ (.intro r prefit pf)
    (fun b hb => (supportHolds_setFs (ok b hb).1 _).mpr (held b hb))
  rw [(val _ (rel.refl _ _ (rel.symm _ _ r)) _ pf).2] at here
  have lt : i < fs.length := fit.length_eq.symm ▸ hi
  rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some]
  apply fitsS_evalTele_snoc strip hi pf
  simpa [List.getD_eq_getElem?_getD, lt] using here

end ConLeche.Model.IndSig lim
