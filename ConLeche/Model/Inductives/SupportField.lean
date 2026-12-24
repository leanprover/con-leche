module

public import ConLeche.Model.Inductives.SupportPi
import ConLeche.Model.Inductives.WalkSlot
import ConLeche.Model.Inductives.WalkBound
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.Occurrences

public section

/-!
# A walked field's reading is accessible

`supportReading` gives the reading of a walked field (`FieldRead`, WalkField.lean) a support
along a support relation, with a bound that reads only `SupportDepends` of the field's normal
form.  The domains are handled by the Π-type rule (`supportOn_spine`, `SupportOn.pi`); a leaf
free of members and holes takes the empty bound; a hole leaf takes a one-element bound, its
element being its own support item (`supportOn_hole`).  A nested container leaf is a premise:
`supportField` (SupportNested.lean) supplies it.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetTheory SetModel Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {u : Nat} {ctx : NestCtx}
  {prog : List NestHole} {R : SupportFrames V} {e : Expr} [SetTheory V]

/-- **A hole leaf is accessible** with a one-element bound: an element of the hole applied to
hole-free indices is supported by the item it forms. -/
theorem supportOn_hole (h : SupportRel u ctx prog R) {i : Nat} {t : Expr} {h0 : NestHole}
    (hd : e.getAppFn = .fvar i t) (hole : nestHoleAt ctx prog i = some h0)
    (len : e.getAppArgs.length = h0.nIdx)
    (free : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    SupportOn u ctx prog R (fun _ => unitSet) (fun σ => eval M ψ σ ρ₀ e) := by
  let vs := fun σ : Nat → V => e.getAppArgs.map (eval M ψ σ ρ₀)
  have read : ∀ σ, eval M ψ σ ρ₀ e = appList (σ i) (vs σ) := by
    intro σ
    conv => lhs; rw [← Expr.mkAppN_getApp e, hd, eval_mkAppN_appList, eval_fvar]
  have eq : ∀ σ τ, R σ τ → vs σ = vs τ := fun σ τ hr =>
    List.map_congr_left fun a ha => eval_nestOcc_congr (free _ ha) (h.agree _ _ hr) _
  have adm (σ : Nat → V) (x : V) : SupportAdm ctx prog (i, vs σ, x) :=
    .intro hole (by simpa [vs] using len)
  refine ⟨?_, fun _ _ _ => unitSet_mem_tg _, ?_⟩
  · intro nz σ τ hr
    rw [read σ, read τ]
    exact iff_of_false (h.free nz _ _ hr _ (adm σ pt)) (h.free nz _ _ (h.symm _ _ hr) _ (adm τ pt))
  · intro σ hr x hx _
    rw [read σ] at hx
    exact ⟨unitSet, fun _ => (i, vs σ, x), fun _ h => h,
      fun _ _ => ⟨adm σ x, hx⟩, fun τ hr held => by
        rw [read τ, ← eq σ τ hr]
        exact held pt pt_mem_unitSet⟩

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {u : Nat} {d : Nat} {ctx : NestCtx}
  {prog : List NestHole} {R : SupportFrames V} {b : Expr} [SetTheory V]

/-- **A spine of domains free of members and holes is accessible** when its leaf is, along
every support relation; the bound reads only `SupportDepends` of the closed spine. -/
theorem supportOn_spine {bs : List Expr} {w : Expr}
    (free : ∀ b ∈ bs, b.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (high : ctx.hiAt prog.length ≤ d) (rel : SupportRel u ctx prog R)
    (ok : ∀ σ, R σ σ → ∀ xs, FitsS (openTele M ψ ρ₀ σ d bs) xs →
      FvarsOk M ψ (setFs σ d xs) w ∧ WellDenotedTy M ψ (setFs σ d xs) ρ₀ w)
    (leaf : ∀ {Q : SupportFrames V}, SupportRel u ctx prog Q →
      (∀ σ, Q σ σ → FvarsOk M ψ σ w ∧ WellDenotedTy M ψ σ ρ₀ w) →
      ∃ A, SupportOn u ctx prog Q A (fun σ => eval M ψ σ ρ₀ w) ∧
        InvOnF (SupportDepends ctx prog w) A) :
    ∃ A, SupportOn u ctx prog R A (fun σ =>
      piTele (openTele M ψ ρ₀ σ d bs) fun xs => eval M ψ (setFs σ d xs) ρ₀ w) ∧
      InvOnF (SupportDepends ctx prog (closeTelescope bs d w)) A := by
  induction bs generalizing R d with
  | nil => exact leaf rel (fun σ hr => ok σ hr [] trivial)
  | cons a as ih =>
    let D := fun σ => eval M ψ σ ρ₀ a
    have iso : ∀ σ τ, R σ τ → D σ = D τ := fun σ τ hr =>
      eval_nestOcc_congr (free _ List.mem_cons_self) (rel.agree _ _ hr) _
    have Q := rel.under (D := D) high
    have op' : ∀ σ τ, SupportUnder R d D σ τ → ∀ xs,
        FitsS (openTele M ψ ρ₀ σ (d + 1) as) xs →
        FvarsOk M ψ (setFs σ (d + 1) xs) w ∧ WellDenotedTy M ψ (setFs σ (d + 1) xs) ρ₀ w := by
      intro σ τ hr xs fit
      cases hr with
      | intro h hx _ => exact ok _ (rel.refl _ _ h) (_ :: xs) ⟨hx, fit⟩
    have op := fun σ => op' σ σ
    have ⟨A, tail, dep⟩ := ih (fun _ hx => free _ (.tail _ hx)) (by omega) Q op
    have wd : ∀ σ, R σ σ → ∀ x, x ∈ˢ D σ →
        IsTy (piTele (openTele M ψ ρ₀ (setF σ d x) (d + 1) as) fun xs =>
          eval M ψ (setFs (setF σ d x) (d + 1) xs) ρ₀ w) :=
      fun σ hr x hx => IsTy_piTele _ fun xs fit => (op _ (.intro hr hx hx) xs fit).2.2
    have dom := supportDepends_inv (M := M) (ψ := ψ) (prog := prog) (free _ List.mem_cons_self)
    refine ⟨supportPiBound u d D A, SupportOn.pi rel high iso tail wd, ?_⟩
    refine supportPiBound_dep (fun σ τ eq => dom _ _ (fun i h => eq i
      (h.imp_right fun ⟨lo, occ⟩ => ⟨lo, by simp [closeTelescope, Expr.nestOcc, occ]⟩))) ?_
    intro σ τ eq
    refine dep _ _ fun i h => ?_
    rcases h with lt | ⟨lo, occ⟩
    · exact eq i (Or.inr (Or.inl lt))
    by_cases he : i = d
    · exact eq i (Or.inl he)
    exact eq i (Or.inr (Or.inr ⟨lo, by
      simp [closeTelescope, Expr.nestOcc, nestOcc_abstract1_level he _ 0 occ]⟩))

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {ψ : Name → Nat} {u d : Nat} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {R : SupportFrames V} {e b : Expr}

/-- Accessibility moves to a reading equal at every valuation of the relation. -/
theorem SupportOn.changeRead {A f g : (Nat → V) → V} (h : SupportOn u ctx prog R A f)
    (rel : SupportRel u ctx prog R) (eq : ∀ σ, R σ σ → f σ = g σ) :
    SupportOn u ctx prog R A g where
  point := fun nz σ τ hr => by
    rw [← eq σ (rel.refl _ _ hr), ← eq τ (rel.refl _ _ (rel.symm _ _ hr))]
    exact h.point nz _ _ hr
  small := h.small
  transfer := fun σ hr x hx sm => by
    rw [← eq σ hr] at hx
    have ⟨B, g, sb, mem, lift⟩ := h.transfer σ hr x hx sm
    exact ⟨B, g, sb, mem, fun τ hr' held =>
      eq τ (rel.refl _ _ (rel.symm _ _ hr')) ▸ lift τ hr' held⟩

/-- **A walked field's reading is accessible**, given that its nested container leaf is. -/
theorem supportReading {k : NestFieldKind} {nd : Expr}
    (field : FieldRead lim E M ψ ctx prog ts d e k nd)
    (high : ctx.hiAt prog.length ≤ d) (rel : SupportRel u ctx prog R)
    (ok : ∀ σ, R σ σ → FvarsOk M ψ σ e ∧ WellDenotedTy M ψ σ ρ₀ e)
    (nested : ∀ {b z dep} {Q : SupportFrames V}, FieldLeaf lim E ctx prog ts b (.nested z) → Frame dep b →
      SupportRel u ctx prog Q →
      (∀ σ, Q σ σ → FvarsOk M ψ σ b ∧ WellDenotedTy M ψ σ ρ₀ b) →
      ∃ A, SupportOn u ctx prog Q A (fun σ => eval M ψ σ ρ₀ b) ∧ InvOnF (SupportDepends ctx prog b) A) :
    ∃ A, SupportOn u ctx prog R A (fun σ => eval M ψ σ ρ₀ e) ∧ InvOnF (SupportDepends ctx prog nd) A := by
  cases field with
  | @intro bs w free leaf binders fr read =>
    have ⟨A, h, dep⟩ := supportOn_spine free high rel
      (fun σ h xs fit => ((read (ok σ h).1 (ok σ h).2).2 xs fit)) (w := w) ?_
    · exact ⟨A, SupportOn.changeRead h rel fun σ hr => ((read (ok σ hr).1 (ok σ hr).2).1).symm, dep⟩
    intro Q q h
    cases leaf with
    | ordinary free =>
      exact ⟨fun _ => empty, SupportOn.constant (fun σ τ hr => eval_nestOcc_congr free (q.agree _ _ hr) _),
        fun _ _ _ => rfl⟩
    | hole _ hd hole len free => exact ⟨fun _ => unitSet, supportOn_hole q hd hole len free, fun _ _ _ => rfl⟩
    | @nested z n us np ni cs cty grp anc kids hd hn hq hc len inst free ha keys mem node run =>
      exact nested (z := z) (.nested hd hn hq hc len inst free ha keys mem node run) fr q h

end ConLeche.Model.IndSig lim
