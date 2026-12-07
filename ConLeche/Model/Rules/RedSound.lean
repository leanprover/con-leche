module

public import ConLeche.Model.Rules.Motive
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.StrLitExpr
import ConLeche.Verify.ByteLitExpr
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.InstList

public section

/-!
# The reduction rules' soundness over `eval` (task NOTERM, design spike)

The ι-free rules of `Model/Rules/RedSound.lean` — `refl`, `trans`, the two congruences, β,
the β-spine, ζ, δ and the two literal expansions — at the motive `RedSem` of
`Model/Rules/Motive.lean`.  Each rule is its semantic content and its frame, nothing else:
no reading to invert (`denote_app_inv`, `denote_lam_inv`, …), no reading of the reduct to
construct (`denote_beta`, `denote_unfoldDefinition`, `denote_natLitToConstructor`), no
closedness of leaves (`acval_closed`, `acval_inst_self`), no context to thread.
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ρ₀)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## Refl, trans, and the two congruences -/

theorem Red.refl_soundU {d : Nat} {e : Expr} : RedSemU M φ d e e :=
  fun hf => ⟨hf, fun _ hl => hl, fun _ _ hg => ⟨hg, rfl⟩⟩

theorem Red.refl_sound {d : Nat} {e : Expr} : RedSem M φ d e e := Red.refl_soundU.cond

theorem Red.trans_sound {d : Nat} {e₁ e₂ e₃ : Expr}
    (h₁ : RedSem M φ d e₁ e₂) (h₂ : RedSem M φ d e₂ e₃) : RedSem M φ d e₁ e₃ := by
  intro hf
  obtain ⟨hf₂, hsub₂, hs₂⟩ := h₁ hf
  obtain ⟨hf₃, hsub₃, hs₃⟩ := h₂ hf₂
  refine ⟨hf₃, LeavesSub.trans hsub₃ hsub₂, fun σ hσ hg hne => ?_⟩
  obtain ⟨hg₂, heq₂⟩ := hs₂ σ hσ hg hne
  obtain ⟨hg₃, heq₃⟩ := hs₃ σ (hσ.of_subset hsub₂) hg₂ (heq₂ ▸ hne)
  exact ⟨hg₃, heq₂.trans heq₃⟩

/-- Head reduction under an application: the argument rides along.  The application is not
the point, so its head is not (`app_pt`). -/
theorem Red.appFn_sound {d : Nat} {f f' a : Expr}
    (hf : RedSem M φ d f f') : RedSem M φ d (.app f a) (.app f' a) := by
  intro hfr
  obtain ⟨hff', hsubf, hsf⟩ := hf (Frame.app hfr).1
  obtain ⟨hfr', hsub'⟩ := Frame.app_fn hfr hff' hsubf
  refine ⟨hfr', hsub', fun σ hσ hg hne => ?_⟩
  rw [WD_app] at hg
  have hnf : eval M φ σ ρ₀ f ≠ pt := fun h => hne (by rw [eval_app, h, app_pt])
  obtain ⟨hgf', heqf⟩ := hsf σ (hσ.of_subset LeavesSub.app_fn) hg.1 hnf
  refine ⟨?_, by rw [eval_app, eval_app, heqf]⟩
  rw [WD_app, ← heqf]
  exact ⟨hgf', hg.2⟩

/-- The `.proj` clause's scrutinee reduction.  A field of the point is the point
(`field_pt`), so a projection that is not the point has a scrutinee that is not. -/
theorem Red.projArg_sound {d : Nat} {sn : Name} {i : Nat} {e e' : Expr}
    (he : RedSem M φ d e e') : RedSem M φ d (.proj sn i e) (.proj sn i e') := by
  intro hf
  obtain ⟨hws, hb, hLb⟩ := hf
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded] at hb
  have hsube : LeavesSub e (.proj sn i e) := fun l hl => by simpa [Expr.fvarLeaves] using hl
  obtain ⟨⟨hw', hb', hL'⟩, hsub, hs⟩ := he ⟨hws, hb, fun l hl => hLb l (hsube l hl)⟩
  refine ⟨⟨by simp only [Expr.WScoped]; exact hw',
      by simp only [Expr.looseBVarsBounded]; exact hb',
      fun l hl => hL' l (by simpa [Expr.fvarLeaves] using hl)⟩,
    fun l hl => hsube l (hsub l (by simpa [Expr.fvarLeaves] using hl)), fun σ hσ hg hne => ?_⟩
  rw [WD_proj] at hg ⊢
  have hnv : eval M φ σ ρ₀ e ≠ pt := fun h => hne (by rw [eval_proj, h, field_pt])
  obtain ⟨hg', heq⟩ := hs σ (hσ.of_subset hsube) hg.1 hnv
  exact ⟨⟨hg', heq ▸ hg.2⟩, by rw [eval_proj, eval_proj, heq]⟩

/-! ## β -/

/-- **β, with no certificate.**  A redex that is not the point has a λ that is not the point,
a graph whose domain the application clause fixes (`WD_beta`); the reduct is the body at the
argument's value (`eval_inst0`, `WD_inst0`). -/
theorem Red.beta_sound {d : Nat} {ty body a : Expr} :
    RedSem M φ d (.app (.lam ty body) a) (body.instantiate1 a) := by
  intro hf
  obtain ⟨hfl, hfa⟩ := Frame.app hf
  obtain ⟨-, hwb, hbb, hLb, -, hsb⟩ := Frame.binder (Or.inl rfl) hfl
  obtain ⟨hfr, hsubr⟩ := Frame.inst hwb hbb hLb hfa
  refine ⟨hfr, fun l hl => ?_, fun σ _ hg hne => ?_⟩
  · rcases hsubr l hl with h | h
    · exact LeavesSub.app_fn l (hsb l h)
    · exact LeavesSub.app_arg l h
  obtain ⟨-, hwa, hwb', heq⟩ := WD_beta hg hne
  exact ⟨(WD_inst0 hfa.2.1 body hwa).mpr hwb', by rw [heq, eval_inst0 hfa.2.1]⟩

/-- A reduction of the head is one of the whole spine. -/
theorem Red.appSpine_sound {d : Nat} {f f' : Expr} (hf : RedSem M φ d f f') :
    ∀ (as : List Expr), RedSem M φ d (Expr.mkAppN f as) (Expr.mkAppN f' as) := by
  intro as
  induction as generalizing f f' with
  | nil => exact hf
  | cons a as ih => exact ih (Red.appFn_sound hf)

/-- **The β steps of a λ-telescope applied to as many values**: one `Red.beta_sound` per value
(verbatim the old proof: it never read a reading). -/
theorem Red.betaSpine_sound {d : Nat} :
    ∀ (vals : List Expr) {f b : Expr} {bs : List Expr},
      f.stripLams vals.length = some (bs, b) →
      RedSem M φ d (Expr.mkAppN f vals) (b.instantiateList vals.reverse)
  | [], f, b, bs, h => by
    simp only [List.length_nil, Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [List.reverse_nil, Expr.instantiateList_nil]
    exact Red.refl_sound
  | v :: vs, f, b, bs, h => by
    match f, h with
    | .lam ty body, h =>
      simp only [List.length_cons, Expr.stripLams] at h
      cases hs : body.stripLams vs.length with
      | none => rw [hs] at h; exact nomatch h
      | some p =>
        rw [hs] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨bs', hbs'⟩ := Expr.stripLams_instantiate1 v 0 (bs := p.1) (b := p.2) (by rw [hs])
        rw [Nat.zero_add] at hbs'
        have hstep := Red.appSpine_sound (M := M) (φ := φ) (d := d)
          (Red.beta_sound (ty := ty) (body := body) (a := v)) vs
        refine Red.trans_sound hstep ?_
        rw [List.reverse_cons, Expr.instantiateList_append_one, Nat.zero_add,
          List.length_reverse]
        exact Red.betaSpine_sound vs hbs'

/-! ## ζ, δ and the literal expansions: no claim read -/

/-- The ζ-reduct's frame and leaves. -/
theorem Frame.zeta {d : Nat} {ty v body : Expr} (hf : Frame d (.letE ty v body)) :
    Frame d v ∧ LeavesSub v (.letE ty v body) ∧
      Frame d (body.instantiate1 v) ∧ LeavesSub (body.instantiate1 v) (.letE ty v body) := by
  obtain ⟨hws, hb, hLb⟩ := hf
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  have hsv : LeavesSub v (.letE ty v body) := fun l hl => by simp [Expr.fvarLeaves, hl]
  have hsb : LeavesSub body (.letE ty v body) := fun l hl => by simp [Expr.fvarLeaves, hl]
  have hfv : Frame d v := ⟨hws.2.1, hb.1.2, fun l hl => hLb l (hsv l hl)⟩
  obtain ⟨hfr, hsubr⟩ := Frame.inst hws.2.2 hb.2 (fun l hl => hLb l (hsb l hl)) hfv
  exact ⟨hfv, hsv, hfr, fun l hl => (hsubr l hl).elim (hsb l) (hsv l)⟩

/-- **ζ**: a `let` and its reduct have one value at every valuation (`eval_zeta`), and with
the value graded the reduct is graded (`WD_zeta`). -/
theorem Red.zeta_soundU {d : Nat} {ty v body : Expr} :
    RedSemU M φ d (.letE ty v body) (body.instantiate1 v) := by
  intro hf
  obtain ⟨hfv, -, hfr, hsub⟩ := Frame.zeta hf
  exact ⟨hfr, hsub, fun σ _ hg =>
    ⟨((WD_zeta hfv.2.1).mp hg).2, eval_zeta hfv.2.1 ρ₀⟩⟩

theorem Red.zeta_sound {d : Nat} {ty v body : Expr} :
    RedSem M φ d (.letE ty v body) (body.instantiate1 v) := Red.zeta_soundU.cond

/-- **δ**: the unfolded head is the stored definition's value at the use's levels
(`EnvModel.defn_at`), and a spine's grading and value depend on its head only through the
head's (`WD_mkAppN_head`). -/
theorem Red.delta_soundU {env : Env} (m : EnvModel V env) {d : Nat} {e e' : Expr}
    (h : ConLeche.unfoldDefinition env e = some e') : RedSemU m.M φ d e e' := by
  intro hf
  refine ⟨⟨ConLeche.unfoldDefinition_WScoped m.wf h hf.1,
      ConLeche.unfoldDefinition_looseBVars m.wf h hf.2.1,
      fun l hl => hf.2.2 l (ConLeche.unfoldDefinition_fvarLeaves m.wf h l hl)⟩,
    fun l hl => ConLeche.unfoldDefinition_fvarLeaves m.wf h l hl, fun σ _ hg => ?_⟩
  unfold ConLeche.unfoldDefinition at h
  split at h
  · next n us hfn =>
    split at h
    · next cv value hint hfind =>
      split at h
      · next hlen =>
        obtain rfl := (Option.some.inj h).symm
        have he : e = Expr.mkAppN (.const n us) e.getAppArgs := by
          rw [← hfn]; exact (ConLeche.Expr.mkAppN_getApp e).symm
        obtain ⟨heq, hwv⟩ := m.defn_at hfind hlen φ σ ρ₀
        have hr := WD_mkAppN_head e.getAppArgs heq hwv (he ▸ hg)
        rwa [← he] at hr
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem Red.delta_sound {env : Env} (m : EnvModel V env) {d : Nat} {e e' : Expr}
    (h : ConLeche.unfoldDefinition env e = some e') : RedSem m.M φ d e e' :=
  (Red.delta_soundU m h).cond

/-- A literal's constructor form: the same value and grading (`eval_natLitToConstructor`,
`WD_natLitToConstructor`); no environment fact is read. -/
theorem Red.natLit_soundU {d n : Nat} :
    RedSemU M φ d (.lit (.natVal n)) (ConLeche.natLitToConstructor n) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (ConLeche.natLitToConstructor_fvarLeaves n)
    (ConLeche.natLitToConstructor_WScoped n) (ConLeche.natLitToConstructor_looseBVars n)
  exact ⟨hfr, hsub _, fun σ _ hg =>
    ⟨(WD_natLitToConstructor M φ σ ρ₀ n).mpr hg, (eval_natLitToConstructor M φ σ ρ₀ n).symm⟩⟩

theorem Red.strLit_soundU {d : Nat} {s : String} :
    RedSemU M φ d (.lit (.strVal s)) (ConLeche.strLitToConstructor s) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (ConLeche.strLitToConstructor_fvarLeaves s)
    (ConLeche.strLitToConstructor_WScoped s d) (ConLeche.strLitToConstructor_looseBVars s 0)
  exact ⟨hfr, hsub _, fun σ _ hg =>
    ⟨(WD_strLitToConstructor M φ σ ρ₀ s).mpr hg, (eval_strLitToConstructor M φ σ ρ₀ s).symm⟩⟩

theorem Red.byteLit_soundU {d : Nat} {b : ByteArray} :
    RedSemU M φ d (.lit (.byteArrayVal b)) (ConLeche.byteLitToConstructor b) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (ConLeche.byteLitToConstructor_fvarLeaves b)
    (ConLeche.byteLitToConstructor_WScoped b d) (ConLeche.byteLitToConstructor_looseBVars b 0)
  exact ⟨hfr, hsub _, fun σ _ hg =>
    ⟨(WD_byteLitToConstructor M φ σ ρ₀ b).mpr hg, (eval_byteLitToConstructor M φ σ ρ₀ b).symm⟩⟩

end ConLeche.Model.Rules
