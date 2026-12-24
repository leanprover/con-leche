module

public import ConLeche.Verify.Cached.LoopNatC
import ConLeche.Verify.InferLemmas

public section

/-!
# The rules of the specialised recursors, and the hot definitions

Making a rule (`specRuleI`) or the value of a hot definition (`hotValueI`) keeps the invariant: what
is stored reduces as the stored rule at the prefix, or as the stored value (`RuleOK`, `HotOK`).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d f : Nat}

/-! ## Normalising a body -/

theorem inBodyM_run {v : Option Nat} {x : CheckCM Expr} {r : Expr} {s s' : CState}
    (hs : CSOK .verified eager env s) (hh : Hot s) (h : inBodyM v x s = .ok (r, s')) :
    ∃ s₁ s₂, CSOK .verified eager env s₁ ∧ s₁.loops.specs = s.loops.specs ∧ s₁.loops.natVar = v ∧
      x s₁ = .ok (r, s₂) ∧ (CSOK .verified eager env s₂ → SpecsLe s₁.loops.specs s₂.loops.specs →
        LStep .verified eager env s s' ∧ s'.loops.specs = s₂.loops.specs) := by
  unfold inBodyM at h
  obtain ⟨⟨c, w, v₀⟩, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨r₂, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨u, s₃, h₃, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain rfl := run_modifyLoops.mp h₃
  have h₁' : ((s.loops.openCoreC, s.loops.openWhnfC, s.loops.natVar),
      { s with loops := { s.loops with openCoreC := {}, openWhnfC := {}, natVar := v } }) =
      ((c, w, v₀), s₁) := Except.ok.inj h₁
  injection h₁' with hc hs₁
  injection hc with hc hw
  injection hw with hw hv
  subst hc hw hv
  have hl := hs.loops
  refine ⟨s₁, s₂, ?_, by rw [← hs₁], by rw [← hs₁], h₂, fun hs₂ hle => ⟨⟨?_, ?_, rfl⟩, rfl⟩⟩
  · rw [← hs₁]
    refine hs.setLoops ⟨hl.lits, hl.specs, hl.hyps, hl.specIx, hl.projIx, hl.ruleC, hl.hotC, hl.coreC,
      hl.whnfC, ?_, ?_, hl.outC, hl.inC⟩ <;> (intros; simp_all)
  · have hl₂ := hs₂.loops
    have hle' : SpecsLe s.loops.specs s₂.loops.specs := by rw [← hs₁] at hle; exact hle
    exact hs₂.setLoops ⟨hl₂.lits, hl₂.specs, hl₂.hyps, hl₂.specIx, hl₂.projIx, hl₂.ruleC, hl₂.hotC,
      hl₂.coreC, hl₂.whnfC, fun k v h => (hl.openCoreC k v h).grow hle',
      fun k v h => (hl.openWhnfC k v h).grow hle', hl₂.outC, hl₂.inC⟩
  · rw [← hs₁] at hle; exact hle

theorem markHotM_run {find? : Name → Option ConstantInfo} {e : Expr} {u : Unit} {s s' : CState}
    (hs : CSOK .verified eager env s) (h : markHotM find? e s = .ok (u, s')) :
    LStep .verified eager env s s' ∧ s'.loops.specs = s.loops.specs := by
  unfold markHotM at h
  obtain rfl := run_modifyLoops.mp h
  have hl := hs.loops
  exact ⟨⟨hs.setLoops ⟨hl.lits, hl.specs, hl.hyps, hl.specIx, hl.projIx, hl.ruleC, hl.hotC, hl.coreC,
    hl.whnfC, hl.openCoreC, hl.openWhnfC, hl.outC, hl.inC⟩, .refl _, rfl⟩, rfl⟩

/-- What the normalisation of a body answers: `v` is the variable that is `Nat.succ`'s field. -/
structure BodyOK (eager : Bool) (env : Env) (v : Option Nat) (A : Nat → Prop) (e w : Expr)
    (s s' : CState) : Prop where
  step : LStep .verified eager env s s'
  ok : SpecOK s'.loops.specs w 0
  le : OpenLe .verified eager env v A (unspec s.loops.specs e) (unspec s'.loops.specs w)

theorem BodyOK.ltm {v : Option Nat} {A : Nat → Prop} {e w : Expr} {s s' : CState}
    (h : BodyOK eager env v A e w s s') (he : LTm s.loops.specs d e) : LTm s'.loops.specs d w :=
  ⟨h.ok, h.le.ws d he.ws⟩

theorem normBody_run (il : LSim eager env f) {v : Option Nat} {body w : Expr} {s s' : CState}
    (hs : CSOK .verified eager env s) (hh : Hot s) (he : LTm s.loops.specs d body)
    (h : normBodyI .verified (mkFEnv env) eager f d v body s = .ok (w, s')) :
    BodyOK eager env v AnyArgs body w s s' := by
  have hE := hs.loops.lits hh
  rw [normBodyI.eq_def] at h
  obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨w₂, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨u, s₃, h₃, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain ⟨t₁, t₂, ht₁, hsp, hnv, hx, hfin⟩ := inBodyM_run hs hh h₁
  have he₁ : LTm t₁.loops.specs d body := by rw [hsp]; exact he
  have hr := il.rule ht₁ (by unfold Hot; rw [hsp]; exact hh) he₁ hx
  obtain ⟨hst₁, hs₁⟩ := hfin hr.step.ok hr.step.le
  have hw₁ : LTm s₁.loops.specs d w₁ := by rw [hs₁]; exact hr.ltm he₁
  rw [mkFEnv_find_fun] at h₂
  obtain ⟨hst₂, hsame⟩ := (specialise_run hE _).1 w₁ w₂ s₁ s₂ (Nat.le_refl _) hst₁.ok hw₁ h₂
  obtain ⟨hst₃, hs₃⟩ := markHotM_run hst₂.ok h₃
  have hle := hr.memo.le
  rw [unspec_grow hr.step.le he₁.ok, hsp, hr.step.nv, hnv, ← hs₁] at hle
  refine ⟨hst₁.trans (hst₂.trans hst₃), by rw [hs₃]; exact hsame.ok, ?_⟩
  rw [hs₃, hsame.eq]; exact hle

theorem BodyOK.refl {v : Option Nat} {A : Nat → Prop} {e : Expr} {s : CState}
    (hs : CSOK .verified eager env s) (he : SpecOK s.loops.specs e 0) : BodyOK eager env v A e e s s :=
  ⟨.refl hs, he, .refl _⟩

theorem normUnderLams₀_run (il : LSim eager env f) : ∀ (ex : Nat) (v : Option Nat) (e : Expr)
    {w : Expr} {s s' : CState}, CSOK .verified eager env s → Hot s → LTm s.loops.specs d e →
    normUnderLamsI .verified (mkFEnv env) eager f d v 0 ex e s = .ok (w, s') →
    BodyOK eager env v (ex ≤ ·) e w s s'
  | 0, v, e, w, s, s', hs, hh, he, h => by
    rw [normUnderLamsI.eq_def] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact .refl hs he.ok
  | ex + 1, v, e, w, s, s', hs, hh, he, h => by
    rw [normUnderLamsI.eq_def] at h
    cases e with
    | lam ty b =>
      simp only at h
      obtain ⟨b₁, s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨b₂, s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      have hws : WScoped d (.lam (unspec s.loops.specs ty) (unspec s.loops.specs b)) := he.ws
      simp only [WScoped] at hws
      have hb : LTm s.loops.specs d b := ⟨he.ok.2, hws.2⟩
      have hr₁ := normBody_run il hs hh hb h₁
      have hr₂ := normUnderLams₀_run il ex _ b₁ hr₁.step.ok (hr₁.step.hot hh) (hr₁.ltm hb) h₂
      have hst := hr₁.step.trans hr₂.step
      refine ⟨hst, ⟨he.ok.1.grow hst.le, hr₂.ok⟩, ?_⟩
      show OpenLe _ _ _ _ _ (.lam (unspec s.loops.specs ty) (unspec s.loops.specs b))
        (.lam (unspec s₂.loops.specs ty) (unspec s₂.loops.specs b₂))
      rw [unspec_grow hst.le he.ok.1]
      exact .lam _ ((hr₁.le.weaken fun _ _ => trivial).trans hr₂.le)
    | _ => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .refl hs he.ok

theorem closeLams_succ : ∀ (n : Nat) (w : Expr),
    closeLams (n + 1) w = .lam (.sort .zero) (closeLams n w)
  | 0, _ => rfl
  | n + 1, w => by
    show closeLams (n + 1) (.lam (.sort .zero) w) = _
    rw [closeLams_succ n]; rfl

/-- The λs over the parameters and the fields stay. -/
theorem normUnderLams_close {v : Option Nat} {ex : Nat} : ∀ (n : Nat) (w : Expr) {r : Expr}
    {s s' : CState},
    normUnderLamsI .verified (mkFEnv env) eager f d v n ex (closeLams n w) s = .ok (r, s') →
    ∃ w', normUnderLamsI .verified (mkFEnv env) eager f d v 0 ex w s = .ok (w', s') ∧
      r = closeLams n w'
  | 0, w, r, s, s', h => ⟨r, h, rfl⟩
  | n + 1, w, r, s, s', h => by
    rw [closeLams_succ, normUnderLamsI.eq_def] at h
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨w', h₂, rfl⟩ := normUnderLams_close n w h₁
    exact ⟨w', h₂, (closeLams_succ n w').symm⟩

theorem normUnderLams_with {v : Option Nat} {ex : Nat} : ∀ (n : Nat) (e w : Expr) {r : Expr}
    {s s' : CState}, n = lamCount e →
    normUnderLamsI .verified (mkFEnv env) eager f d v n ex (withLamBody n e w) s = .ok (r, s') →
    ∃ w', normUnderLamsI .verified (mkFEnv env) eager f d v 0 ex w s = .ok (w', s') ∧
      r = withLamBody n e w'
  | 0, e, w, r, s, s', _, h => by
    have hw : ∀ w, withLamBody 0 e w = w := fun w => by cases e <;> rfl
    rw [hw] at h; exact ⟨r, h, (hw r).symm⟩
  | n + 1, e, w, r, s, s', hn, h => by
    cases e with
    | lam ty b =>
      rw [withLamBody, normUnderLamsI.eq_def] at h
      obtain ⟨b', s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨w', h₂, rfl⟩ := normUnderLams_with n b w (by simp only [lamCount] at hn; omega) h₁
      exact ⟨w', h₂, rfl⟩
    | _ => exact nomatch hn

end ConLeche.Cached
