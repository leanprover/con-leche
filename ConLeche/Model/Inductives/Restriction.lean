module

public import ConLeche.Model.Inductives.ClassStep
public import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.BlockAcc

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name Expr Level Env NestCtx NestHole PosD pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env} {m : EnvModel V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatum V}
  {ψ : Name → Nat} {σ τ : Nat → V}

structure HoleExtension (ctx : NestCtx) (prog : List NestHole) (ψ : Name → Nat)
    (σ τ : Nat → V) : Prop where
  agree : ∀ l, ¬ (ctx.nP ≤ l ∧ l < ctx.hiAt prog.length) → σ l = τ l
  grow : ∀ o, AdmS (HoleQ ctx prog) o → HoldsF σ o → HoldsF τ o
  free : ctx.sort.eval ψ ≠ 0 → ∀ i as, HoleQ ctx prog i as.length → ¬ pt ∈ˢ appList (τ i) as

theorem HoleExtension.rel (h : HoleExtension ctx prog ψ σ τ) :
    HoleRelA (ctx.sort.eval ψ) ctx prog (fun v => v = σ ∨ v = τ)
      (fun u v => (u = σ ∨ u = τ) ∧ (v = σ ∨ v = τ)) where
  dom _ _ h := h
  agree := by
    rintro u v ⟨rfl | rfl, rfl | rfl⟩ l hl
    · rfl
    · exact h.agree l hl
    · exact (h.agree l hl).symm
    · rfl
  symm _ _ h := h.symm
  ptFree := by
    rintro hw u v ⟨rfl | rfl, _⟩ i as ha hm
    · exact h.free hw i as ha (h.grow (i, as, pt) ha hm)
    · exact h.free hw i as ha hm
  lrefl _ _ h := ⟨h.1, h.1⟩

theorem FrameAt.restriction (F : FrameAt m ctx prog us ds grp D)
    (hoff : OffBase env m.M) {kids : List ConLeche.PosTree}
    (walk : PosD (pureOps .verified) env ctx (.frame prog us ds grp) kids)
    (h : HoleExtension ctx prog ψ σ τ)
    (hs : ∀ x ∈ ds, FvarsOk m.M ψ σ x ∧ WellDenoted m.M ψ σ ρ₀ x)
    (ht : ∀ x ∈ ds, FvarsOk m.M ψ τ x ∧ WellDenoted m.M ψ τ ρ₀ x)
    (ks : FitsS (D.params (keyLv D ψ us)) (keyVals m.M ψ ds σ))
    (kt : FitsS (D.params (keyLv D ψ us)) (keyVals m.M ψ ds τ)) :
    ClassStep.Restriction D (keyLv D ψ us) (keyVals m.M ψ ds τ) (keyVals m.M ψ ds σ) := by
  cases walk with
  | frame ne head cont nd inst blk mates ctors keys fields =>
  have read : FrameReadS m ψ (ctx.sort.eval ψ) ctx :=
    frameReadS_of m hoff ψ (ctx.sort.eval ψ) ctx
  have ⟨a, ha, ea⟩ := F.head
  have ⟨_, eq, acc⟩ := read ne head cont nd inst blk mates ctors keys fields
    (posD_acc (frameStepS_of read) (redSoundS_of m hoff ψ) fields)
    ⟨F.cov, rfl⟩ D F.hD a ha ea F.hul F.hlenP F.key h.rel (by
      rintro v (rfl | rfl)
      · exact hs
      · exact ht)
  have group : ∀ c, c < D.N → InGrp D grp c := by
    intro c hc
    rw [(F.cov.block D F.hD).wid] at hc
    exact ⟨hc, (F.grp_iff _).mpr (F.member_mem hc)⟩
  have same := eq σ τ ⟨⟨.inl rfl, .inr rfl⟩, ks, kt⟩
  refine ⟨ks, kt, fun c hc => same c (group c hc), ?_⟩
  intro Y hY le c hc i hi j fs hf
  have ⟨_, _, _, sup⟩ := acc c j (group c hc) hf.1
  have ⟨B, g, _, items, carry⟩ := sup σ τ Y ⟨⟨.inl rfl, .inr rfl⟩, ks, kt⟩ hY i hi fs
    ((m.lfp_ok D F.hD).1.fitsMono _ _ ks Y _ hY
      (fun b hb => by unfold mixT; rw [ite_eq_left (group b hb)]; exact hY b hb)
      (fun b hb => by unfold mixT; rw [ite_eq_left (group b hb)]; exact fun _ _ => Subset.refl _)
      c hc i j fs hf)
  have hh := carry τ (D.carrier (keyLv D ψ us) (keyVals m.M ψ ds τ))
    ⟨⟨.inl rfl, .inr rfl⟩, ks, kt⟩ (lfpTuple_mem _ _ _ _) fun z hz => by
    have hz' := items z hz
    revert hz'
    unfold GrpItem
    cases g z with
    | inl o => exact fun ⟨ho, hy⟩ => ⟨ho, h.grow o ho hy⟩
    | inr o =>
      intro ⟨hg, hb, hr, hy⟩
      exact ⟨hg, hb, by rw [← same _ hg]; exact hr, le _ hb _ hr _ hy⟩
  rwa [mixT_self] at hh

end ConLeche.Model
