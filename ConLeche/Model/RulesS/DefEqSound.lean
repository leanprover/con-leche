module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Verify.EnvWF
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Model.RulesS.CertsSound
import ConLeche.Rules.Rigid

public section

/-!
# The definitional-equality rules over `eval` (task NOTERM, wave B)

`Model/Rules/DefEqSound.lean` (with the proof-irrelevance steps of `DefEqSoundKit.lean`) on
values.  Each rule is its semantic content: the atoms are `eval`'s clauses; the congruences
compare parts that are not the point ("not pt" sources: (1) the subject is a type, (2) a part
of a non-point application/projection is not the point, (3) two members of one type are both
the point or neither, `IsTy.eq_of_ne_pt`); λ-congruence and η open the binder at a value of the
domain (`setF σ d x`, `FvarsOk.open`) and read the body back under it (`eval_open`).  Structure
η reads the family's η and coherence laws (`TowerEtaLawS`) and compares two fits of one
telescope of types (`FitsS.eq_of_cond`).
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ProjTable IndCaps BVarIdx push ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## The atoms -/

theorem DefEq.refl_soundU {d : Nat} {a : Expr} : DefEqSemU M φ d a a :=
  fun _ _ _ _ _ _ _ => rfl

theorem DefEq.sort_soundU {d : Nat} {u v : Level} (h : Level.isEquiv u v = some true) :
    DefEqSemU M φ d (.sort u) (.sort v) := fun _ _ _ _ _ _ _ => by
  simp only [eval_sort, ConLeche.Level.isEquiv_sound h φ]

theorem DefEq.fvar_soundU {d i : Nat} {ty₁ ty₂ : Expr} :
    DefEqSemU M φ d (.fvar i ty₁) (.fvar i ty₂) := fun _ _ _ _ _ _ _ => rfl

theorem DefEq.const_soundU {d : Nat} {n : Name} {us us' : List Level}
    (h : Level.isEquivList us us' = some true) :
    DefEqSemU M φ d (.const n us) (.const n us') := fun _ _ _ _ _ _ _ => by
  simp only [eval_const, lv_eq_of_isEquivList h φ]

theorem DefEq.natZero_soundU {d : Nat} :
    DefEqSemU M φ d (.lit (.natVal 0)) (.const ConLeche.natZeroName []) :=
  fun _ _ _ _ _ _ _ => rfl

theorem DefEq.refl_sound {d : Nat} {a : Expr} : DefEqSem M φ d a a := DefEq.refl_soundU.cond

theorem DefEq.sort_sound {d : Nat} {u v : Level} (h : Level.isEquiv u v = some true) :
    DefEqSem M φ d (.sort u) (.sort v) := (DefEq.sort_soundU h).cond

theorem DefEq.fvar_sound {d i : Nat} {ty₁ ty₂ : Expr} :
    DefEqSem M φ d (.fvar i ty₁) (.fvar i ty₂) := DefEq.fvar_soundU.cond

theorem DefEq.const_sound {d : Nat} {n : Name} {us us' : List Level}
    (h : Level.isEquivList us us' = some true) :
    DefEqSem M φ d (.const n us) (.const n us') := (DefEq.const_soundU h).cond

theorem DefEq.natZero_sound {d : Nat} :
    DefEqSem M φ d (.lit (.natVal 0)) (.const ConLeche.natZeroName []) :=
  DefEq.natZero_soundU.cond

/-! ## The structural rules -/

theorem DefEq.symm_sound {d : Nat} {a b : Expr} (h : DefEqSem M φ d a b) :
    DefEqSem M φ d b a := fun hfb hfa σ hσb hσa hwb hwa hnb hna =>
  (h hfa hfb σ hσa hσb hwa hwb hna hnb).symm

/-- The recursive-structure rule: the reduct is graded and equal to the subject where the
subject is not the point, so the continuation's claim applies. -/
theorem DefEq.redL_sound {d : Nat} {a a' b : Expr}
    (ha : RedSem M φ d a a') (hb : DefEqSem M φ d a' b) : DefEqSem M φ d a b := by
  intro hfa hfb σ hσa hσb hwa hwb hna hnb
  obtain ⟨hfa', hsub, hs⟩ := ha hfa
  obtain ⟨hwa', heq⟩ := hs σ hσa hwa hna
  rw [heq] at hna ⊢
  exact hb hfa' hfb σ (hσa.of_subset hsub) hσb hwa' hwb hna hnb

/-- **Two values a non-point function applies to lie in one type** (its graph's domain,
`graph_dom_unique`): they are equal where neither is the point. -/
theorem eq_of_appliesTo {f a b : V} (hf : f ≠ pt) (ha : AppliesTo f a) (hb : AppliesTo f b)
    (h : a ≠ pt → b ≠ pt → a = b) : a = b := by
  obtain ⟨F₁, A₁, hg₁, hT₁, hm₁⟩ := ha.resolve_left hf
  obtain ⟨F₂, A₂, hg₂, -, hm₂⟩ := hb.resolve_left hf
  have hA : A₁ = A₂ := graph_dom_unique (hg₁.symm.trans hg₂)
  rw [← hA] at hm₂
  exact hT₁.eq_of_ne_pt hm₁ hm₂ h

/-- The packed successor: the two arguments of the successor (not the point, the redex being
not) lie in its graph's domain, so they are equal where neither is the point. -/
theorem DefEq.natSucc_sound {d : Nat} {k : Nat} {x : Expr}
    (h : DefEqSem M φ d (.lit (.natVal k)) x) :
    DefEqSem M φ d (.lit (.natVal (k + 1))) (.app (.const ConLeche.natSuccName []) x) := by
  intro hfa hfb σ hσa hσb hwa hwb hna _
  rw [WD_app] at hwb
  obtain ⟨-, hwx, hapx⟩ := hwb
  simp only [WD_natLit, NatLitOk] at hwa
  obtain ⟨hwk, hapk⟩ := hwa
  simp only [eval_natLit, natLitVal] at hna
  have hsne : M ConLeche.natSuccName [] ≠ pt := fun h0 => hna (by rw [h0, app_pt])
  simp only [eval_app, eval_const, List.map_nil] at hapx ⊢
  obtain ⟨hfk, -⟩ := frame_atom (d := d) (e := .lit (.natVal k)) (by simp [Expr.fvarLeaves])
    (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  have heq := eq_of_appliesTo hsne hapk hapx fun h₁ h₂ =>
    h hfk (Frame.app hfb).2 σ (FvarsOk.of_nil (by simp [Expr.fvarLeaves]))
      (hσb.of_subset LeavesSub.app_arg) (by simpa using hwk) hwx h₁ h₂
  show SetTheory.app _ (natLitVal M k) = _
  rw [heq]

/-- Π-congruence: both sides are types, so the domains and every fibre are never the point. -/
theorem DefEq.forallE_sound {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr}
    (hty : DefEqSem M φ d ty₁ ty₂)
    (hbody : DefEqSem M φ (d + 1) (body₁.instantiate1 (.fvar d ty₂))
      (body₂.instantiate1 (.fvar d ty₂))) :
    DefEqSem M φ d (.forallE ty₁ body₁) (.forallE ty₂ body₂) := by
  intro hfa hfb σ hσa hσb hwa hwb _ _
  obtain ⟨hfty₁, hwb₁, hbb₁, hLb₁, hsty₁, hsb₁⟩ := Frame.binder (Or.inr rfl) hfa
  obtain ⟨hfty₂, hwb₂, hbb₂, hLb₂, hsty₂, hsb₂⟩ := Frame.binder (Or.inr rfl) hfb
  rw [WD_forallE] at hwa hwb
  obtain ⟨hwty₁, hIty₁, hwbody₁, hIbody₁⟩ := hwa
  obtain ⟨hwty₂, hIty₂, hwbody₂, hIbody₂⟩ := hwb
  have hdom := hty hfty₁ hfty₂ σ (hσa.of_subset hsty₁) (hσb.of_subset hsty₂) hwty₁ hwty₂
    hIty₁.ne_pt hIty₂.ne_pt
  refine eval_forallE_congr hdom fun x hx => ?_
  have hx₂ : x ∈ˢ eval M φ σ ρ₀ ty₂ := hdom ▸ hx
  have h := hbody (Frame.open hfty₂ hwb₁ hbb₁ hLb₁) (Frame.open hfty₂ hwb₂ hbb₂ hLb₂) (setF σ d x)
    (FvarsOk.open (hσb.of_subset hsty₂) (hσa.of_subset hsb₁) hfty₂.1 hwb₁ hx₂ ⟨hwty₂, hIty₂⟩)
    (FvarsOk.open (hσb.of_subset hsty₂) (hσb.of_subset hsb₂) hfty₂.1 hwb₂ hx₂ ⟨hwty₂, hIty₂⟩)
    ((WD_open hwb₁.fvarsBelow x ρ₀).mpr (hwbody₁ x hx))
    ((WD_open hwb₂.fvarsBelow x ρ₀).mpr (hwbody₂ x hx₂))
    (by rw [eval_open hwb₁.fvarsBelow]; exact (hIbody₁ x hx).ne_pt)
    (by rw [eval_open hwb₂.fvarsBelow]; exact (hIbody₂ x hx₂).ne_pt)
  rwa [eval_open hwb₁.fvarsBelow, eval_open hwb₂.fvarsBelow] at h

/-- Application congruence: the heads of two non-point applications are not the point, so
they are equal; their application clauses put the arguments in one type. -/
theorem DefEq.app_sound {d : Nat} {f₁ a₁ f₂ a₂ : Expr}
    (hf : DefEqSem M φ d f₁ f₂) (ha : DefEqSem M φ d a₁ a₂) :
    DefEqSem M φ d (.app f₁ a₁) (.app f₂ a₂) := by
  intro hfa hfb σ hσa hσb hwa hwb hna hnb
  rw [WD_app] at hwa hwb
  obtain ⟨hwf₁, hwa₁, hap₁⟩ := hwa
  obtain ⟨hwf₂, hwa₂, hap₂⟩ := hwb
  simp only [eval_app] at hna hnb ⊢
  have hn₁ : eval M φ σ ρ₀ f₁ ≠ pt := fun h => hna (by rw [h, app_pt])
  have hn₂ : eval M φ σ ρ₀ f₂ ≠ pt := fun h => hnb (by rw [h, app_pt])
  have heF := hf (Frame.app hfa).1 (Frame.app hfb).1 σ (hσa.of_subset LeavesSub.app_fn)
    (hσb.of_subset LeavesSub.app_fn) hwf₁ hwf₂ hn₁ hn₂
  rw [← heF] at hap₂ ⊢
  rw [eq_of_appliesTo hn₁ hap₁ hap₂ fun h₁ h₂ =>
    ha (Frame.app hfa).2 (Frame.app hfb).2 σ (hσa.of_subset LeavesSub.app_arg)
      (hσb.of_subset LeavesSub.app_arg) hwa₁ hwa₂ h₁ h₂]

/-- The frames of a projection's scrutinee. -/
theorem Frame.proj {d : Nat} {s : Name} {i : Nat} {e : Expr} (h : Frame d (.proj s i e)) :
    Frame d e ∧ LeavesSub e (.proj s i e) := by
  obtain ⟨hws, hb, hLb⟩ := h
  have hsub : LeavesSub e (.proj s i e) := fun l hl => by simpa [Expr.fvarLeaves] using hl
  exact ⟨⟨by simpa [Expr.WScoped] using hws, by simpa [Expr.looseBVarsBounded] using hb,
    fun l hl => hLb l (hsub l hl)⟩, hsub⟩

/-- Congruence under a projection: a projection of the point is the point. -/
theorem DefEq.proj_sound {d : Nat} {s : Name} {i : Nat} {e₁ e₂ : Expr}
    (h : DefEqSem M φ d e₁ e₂) : DefEqSem M φ d (.proj s i e₁) (.proj s i e₂) := by
  intro hfa hfb σ hσa hσb hwa hwb hna hnb
  obtain ⟨hf₁, hs₁⟩ := Frame.proj hfa
  obtain ⟨hf₂, hs₂⟩ := Frame.proj hfb
  rw [WD_proj] at hwa hwb
  simp only [eval_proj] at hna hnb ⊢
  have hn₁ : eval M φ σ ρ₀ e₁ ≠ pt := fun h => hna (by rw [h, field_pt])
  have hn₂ : eval M φ σ ρ₀ e₂ ≠ pt := fun h => hnb (by rw [h, field_pt])
  rw [h hf₁ hf₂ σ (hσa.of_subset hs₁) (hσb.of_subset hs₂) hwa.1 hwb.1 hn₁ hn₂]

/-! ## Proof irrelevance at the io grade -/

/-- The member half: a member of a type whose type reduces to a sort evaluating to zero is the
point. -/
theorem propPt_of_mem {env : Env} {d : Nat} {T tt : Expr} {w : Level}
    (hsem : InferSemIO M φ d T tt) (hrs : RedSem M φ d tt (.sort w))
    (hr : Red env d tt (.sort w)) (hw0 : w.eval φ = 0) (hfT : Frame d T)
    (σ : Nat → V) (v : V) (hσ : FvarsOk M φ σ T) (hm : IOMem M φ σ ρ₀ T v) : v = pt := by
  obtain ⟨hwT, hvm⟩ := hm
  obtain ⟨hftt, hsub, hrow⟩ := hsem hfT
  rcases (hrow σ hσ hwT.1).1 with h | h | h
  · exact absurd h hwT.2.ne_pt
  · obtain ⟨hwtt, hTm⟩ := h
    obtain ⟨-, -, hs⟩ := hrs hftt
    obtain ⟨-, heq⟩ := hs σ (hσ.of_subset hsub) hwtt.1 hwtt.2.ne_pt
    rw [heq, eval_sort, hw0] at hTm
    exact mem_univ_zero hTm hvm
  · obtain ⟨_, _, rfl⟩ := h.forallE
    exact nomatch Red.rigid hr trivial

/-- At a type that is not a ∀ the io claim is the point or a member. -/
theorem propPt_of_not_forallE {env : Env} {d : Nat} {T tt : Expr} {w : Level}
    (hsem : InferSemIO M φ d T tt) (hrs : RedSem M φ d tt (.sort w))
    (hr : Red env d tt (.sort w)) (hw0 : w.eval φ = 0)
    (hnf : ∀ ty body, T ≠ .forallE ty body) : PropPt M φ d T := by
  intro hfT σ v hσ h
  rcases h.of_not_forallE hnf with h | h
  · exact h
  · exact propPt_of_mem hsem hrs hr hw0 hfT σ v hσ h

/-- At a ∀: the member half as above; the hereditary half is the point at its witness by the
body's claim (opened at the witness, `IORel_open`), a contradiction. -/
theorem propPt_forallE {env : Env} {d : Nat} {ty body tt : Expr} {w : Level}
    (hsem : InferSemIO M φ d (.forallE ty body) tt) (hrs : RedSem M φ d tt (.sort w))
    (hr : Red env d tt (.sort w)) (hw0 : w.eval φ = 0)
    (hbody : PropPt M φ (d + 1) (body.instantiate1 (.fvar d ty))) :
    PropPt M φ d (.forallE ty body) := by
  intro hfT σ v hσ h
  rcases h with h | h | h
  · exact h
  · exact propPt_of_mem hsem hrs hr hw0 hfT σ v hσ h
  · rw [IOHered_forallE] at h
    obtain ⟨hwT, -, ⟨x₀, hx₀, hne⟩, hall⟩ := h
    obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfT
    refine absurd (hbody (Frame.open hfty hwb hbb hLb) (setF σ d x₀) _
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx₀ hwT) ?_) hne
    have h := hall x₀ hx₀
    rw [← instE_zero] at h
    exact (IORel_open body 0 ρ₀ _ hwb.fvarsBelow).mpr h

/-- A ∀'s sort `imax u v` reducing to a sort that evaluates to zero: `v` evaluates to zero. -/
theorem eval_zero_of_red_imax {env : Env} {d : Nat} {u v w : Level}
    (hr : Red env d (.sort (.imax u v)) (.sort w)) (hw0 : w.eval φ = 0) :
    v.eval φ = 0 := by
  have h := Red.rigid hr trivial
  injection h with h
  subst h
  revert hw0
  simp only [Level.eval]
  split
  · next h => exact fun _ => h
  · next h => exact fun h' => absurd (Nat.max_eq_zero_iff.mp h').2 h

/-- **Proof irrelevance at the io grade**: the left side is the point, vacuous at the
conditional motive. -/
theorem DefEq.proofIrrel_sound {d : Nat} {a ta b : Expr}
    (hta : InferSemIO M φ d a ta) (hpt : PropPt M φ d ta) : DefEqSem M φ d a b := by
  intro hfa _ σ hσa _ hwa _ hna _
  obtain ⟨hfta, hsub, hrow⟩ := hta hfa
  exact absurd (hpt hfta σ _ (hσa.of_subset hsub) (hrow σ hσa hwa).1) hna

/-! ## λ-congruence and η -/

theorem DefEqLams.refl_sound {d : Nat} {a : Expr} : DefEqLamsSem M φ d a a :=
  DefEq.refl_soundU

/-- **The innermost level**: the two opened bodies lie in one type at every value of the
variable — their full-grade types are types, compared equal — so they are both the point or
neither, and where neither the bodies' conditional claim makes them equal. -/
theorem DefEqLams.inner_sound {d : Nat} {ty₁ body₁ ty₂ body₂ t₁ t₂ : Expr}
    (hty : DefEqSem M φ d ty₁ ty₂)
    (hbody : DefEqSem M φ (d + 1) (body₁.instantiate1 (.fvar d ty₂))
      (body₂.instantiate1 (.fvar d ty₂)))
    (ht₁ : InferSemFull M φ (d + 1) (body₁.instantiate1 (.fvar d ty₂)) t₁)
    (ht₂ : InferSemFull M φ (d + 1) (body₂.instantiate1 (.fvar d ty₂)) t₂)
    (ht : DefEqSem M φ (d + 1) t₁ t₂) :
    DefEqLamsSem M φ d (.lam ty₁ body₁) (.lam ty₂ body₂) := by
  intro hfa hfb σ hσa hσb hwa hwb
  obtain ⟨hfty₁, hwb₁, hbb₁, hLb₁, hsty₁, hsb₁⟩ := Frame.binder (Or.inl rfl) hfa
  obtain ⟨hfty₂, hwb₂, hbb₂, hLb₂, hsty₂, hsb₂⟩ := Frame.binder (Or.inl rfl) hfb
  rw [WD_lam] at hwa hwb
  obtain ⟨hwty₁, hIty₁, -⟩ := hwa
  obtain ⟨hwty₂, hIty₂, -⟩ := hwb
  have hdom := hty hfty₁ hfty₂ σ (hσa.of_subset hsty₁) (hσb.of_subset hsty₂) hwty₁ hwty₂
    hIty₁.ne_pt hIty₂.ne_pt
  refine eval_lam_congr hdom fun x hx => ?_
  have hx₂ : x ∈ˢ eval M φ σ ρ₀ ty₂ := hdom ▸ hx
  have hf₁ := Frame.open hfty₂ hwb₁ hbb₁ hLb₁
  have hf₂ := Frame.open hfty₂ hwb₂ hbb₂ hLb₂
  have hσ₁ := FvarsOk.open (hσb.of_subset hsty₂) (hσa.of_subset hsb₁) hfty₂.1 hwb₁ hx₂
    ⟨hwty₂, hIty₂⟩
  have hσ₂ := FvarsOk.open (hσb.of_subset hsty₂) (hσb.of_subset hsb₂) hfty₂.1 hwb₂ hx₂
    ⟨hwty₂, hIty₂⟩
  obtain ⟨hft₁, hsub₁, hrow₁⟩ := ht₁ hf₁
  obtain ⟨hft₂, hsub₂, hrow₂⟩ := ht₂ hf₂
  obtain ⟨hw₁, hT₁, hm₁⟩ := hrow₁ _ hσ₁
  obtain ⟨hw₂, hT₂, hm₂⟩ := hrow₂ _ hσ₂
  have heT := ht hft₁ hft₂ _ (hσ₁.of_subset hsub₁) (hσ₂.of_subset hsub₂) hT₁.1 hT₂.1
    hT₁.2.ne_pt hT₂.2.ne_pt
  rw [heT] at hm₁
  have h := IsTy.eq_of_ne_pt hT₂.2 hm₁ hm₂ fun hn₁ hn₂ =>
    hbody hf₁ hf₂ _ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂
  rwa [eval_open hwb₁.fvarsBelow, eval_open hwb₂.fvarsBelow] at h

/-- **An outer level needs no type**: the bodies are equal at every value of the variable,
unconditionally, so the λs are. -/
theorem DefEqLams.outer_sound {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr}
    (hty : DefEqSem M φ d ty₁ ty₂)
    (hbody : DefEqLamsSem M φ (d + 1) (body₁.instantiate1 (.fvar d ty₂))
      (body₂.instantiate1 (.fvar d ty₂))) :
    DefEqLamsSem M φ d (.lam ty₁ body₁) (.lam ty₂ body₂) := by
  intro hfa hfb σ hσa hσb hwa hwb
  obtain ⟨hfty₁, hwb₁, hbb₁, hLb₁, hsty₁, hsb₁⟩ := Frame.binder (Or.inl rfl) hfa
  obtain ⟨hfty₂, hwb₂, hbb₂, hLb₂, hsty₂, hsb₂⟩ := Frame.binder (Or.inl rfl) hfb
  rw [WD_lam] at hwa hwb
  obtain ⟨hwty₁, hIty₁, hwbody₁⟩ := hwa
  obtain ⟨hwty₂, hIty₂, hwbody₂⟩ := hwb
  have hdom := hty hfty₁ hfty₂ σ (hσa.of_subset hsty₁) (hσb.of_subset hsty₂) hwty₁ hwty₂
    hIty₁.ne_pt hIty₂.ne_pt
  refine eval_lam_congr hdom fun x hx => ?_
  have hx₂ : x ∈ˢ eval M φ σ ρ₀ ty₂ := hdom ▸ hx
  have h := hbody (Frame.open hfty₂ hwb₁ hbb₁ hLb₁) (Frame.open hfty₂ hwb₂ hbb₂ hLb₂) (setF σ d x)
    (FvarsOk.open (hσb.of_subset hsty₂) (hσa.of_subset hsb₁) hfty₂.1 hwb₁ hx₂ ⟨hwty₂, hIty₂⟩)
    (FvarsOk.open (hσb.of_subset hsty₂) (hσb.of_subset hsb₂) hfty₂.1 hwb₂ hx₂ ⟨hwty₂, hIty₂⟩)
    ((WD_open hwb₁.fvarsBelow x ρ₀).mpr (hwbody₁ x hx))
    ((WD_open hwb₂.fvarsBelow x ρ₀).mpr (hwbody₂ x hx₂))
  rwa [eval_open hwb₁.fvarsBelow, eval_open hwb₂.fvarsBelow] at h

/-- λ-congruence: the telescopes' unconditional claim, weakened. -/
theorem DefEq.lams_sound {d : Nat} {a b : Expr} (h : DefEqLamsSem M φ d a b) :
    DefEqSem M φ d a b := h.cond

/-- **η, typed**: at every value of the variable the λ's opened body and `b` applied lie in
one type — the body's full-grade type is the ∀'s fibre, a type — so they are both the point or
neither, and where neither the body's conditional claim makes them equal; a member of a
function space whose fibres are types is the abstraction of its applications (`lamV_eta`).
`b` is atom-headed (`Expr.ioNeutral`), so where it is not the point its io claim is a
membership. -/
theorem DefEq.eta_sound {d : Nat} {ty₁ body₁ b tb ty₂ B t₁ : Expr}
    (hneu : b.ioNeutral = true)
    (htb : InferSemIO M φ d b tb) (hwtb : RedSem M φ d tb (.forallE ty₂ B))
    (hty : DefEqSem M φ d ty₂ ty₁)
    (hbody : DefEqSem M φ (d + 1) (body₁.instantiate1 (.fvar d ty₁))
      (.app b (.fvar d ty₁)))
    (ht₁ : InferSemFull M φ (d + 1) (body₁.instantiate1 (.fvar d ty₁)) t₁)
    (htB : DefEqSem M φ (d + 1) t₁ (B.instantiate1 (.fvar d ty₁))) :
    DefEqSem M φ d (.lam ty₁ body₁) b := by
  intro hfa hfb σ hσa hσb hwa hwb _ hnb
  obtain ⟨hfty, hwb₁, hbb₁, hLb₁, hsty, hsb₁⟩ := Frame.binder (Or.inl rfl) hfa
  rw [WD_lam] at hwa
  obtain ⟨hwty, hIty, -⟩ := hwa
  have hT : WellDenotedTy M φ σ ρ₀ ty₁ := ⟨hwty, hIty⟩
  obtain ⟨hftb, hsubtb, hX⟩ := htb hfb
  obtain ⟨hokTb, hmemB0⟩ : IOMem M φ σ ρ₀ tb (eval M φ σ ρ₀ b) := by
    rcases (hX σ hσb hwb).2 hneu with h | h
    · exact absurd h hnb
    · exact h
  obtain ⟨hfW, hsubW, hY⟩ := hwtb hftb
  obtain ⟨hokW, heqW⟩ := hY σ (hσb.of_subset hsubtb) hokTb.1 hokTb.2.ne_pt
  rw [WD_forallE] at hokW
  obtain ⟨hwty₂, hIty₂, hwB, hIB⟩ := hokW
  obtain ⟨hfty₂, hwB', hbB, hLB, hsty₂, hsB⟩ := Frame.binder (Or.inr rfl) hfW
  have hσW := hσb.of_subset (LeavesSub.trans hsubW hsubtb)
  have hdom := hty hfty₂ hfty σ (hσW.of_subset hsty₂) (hσa.of_subset hsty) hwty₂ hwty
    hIty₂.ne_pt hIty.ne_pt
  have hmem : eval M φ σ ρ₀ b ∈ˢ piV (eval M φ σ ρ₀ ty₂)
      (fun x => eval M φ σ (push x ρ₀) B) := by
    rw [heqW, eval_forallE] at hmemB0; exact hmemB0
  have hbfb : Expr.fvarsBelow d b := hfb.1.fvarsBelow
  have hpt : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty₁ →
      eval M φ σ (push x ρ₀) body₁ = SetTheory.app (eval M φ σ ρ₀ b) x := by
    intro x hx
    have hx₂ : x ∈ˢ eval M φ σ ρ₀ ty₂ := hdom ▸ hx
    have hag : ∀ l, l < d → setF σ d x l = σ l := fun l hl => setF_lt x hl
    have hfopen := Frame.open hfty hwb₁ hbb₁ hLb₁
    have hσopen := FvarsOk.open (hσa.of_subset hsty) (hσa.of_subset hsb₁) hfty.1 hwb₁ hx hT
    -- `b` applied to the new variable
    have hfapp : Frame (d + 1) (.app b (.fvar d ty₁)) := by
      refine ⟨?_, by simp [Expr.looseBVarsBounded, hfb.2.1], fun l hl => ?_⟩
      · simp only [Expr.WScoped]
        exact ⟨Expr.WScoped.mono (by omega) hfb.1, by omega, Expr.WScoped.mono (by omega) hfty.1⟩
      · rw [ConLeche.Expr.fvarLeaves] at hl
        rcases List.mem_append.mp hl with h2 | h2
        · exact hfb.2.2 l h2
        · rw [ConLeche.Expr.fvarLeaves] at h2
          rcases List.mem_cons.mp h2 with rfl | h3
          · exact hfty.2.1
          · exact hfty.2.2 l h3
    have hσapp : FvarsOk M φ (setF σ d x) (.app b (.fvar d ty₁)) := by
      intro l hl
      rw [ConLeche.Expr.fvarLeaves] at hl
      rcases List.mem_append.mp hl with h2 | h2
      · exact FvarsOk.congr_below hag hfb.1 hσb l h2
      · rw [ConLeche.Expr.fvarLeaves] at h2
        rcases List.mem_cons.mp h2 with rfl | h3
        · refine ⟨?_, ?_, ?_⟩
          · show setF σ d x d ∈ˢ _
            rw [setF_same, eval_congr_σ hag _ hfty.1.fvarsBelow]; exact hx
          · exact (WD_congr_σ hag _ hfty.1.fvarsBelow).mpr hwty
          · rw [eval_congr_σ hag _ hfty.1.fvarsBelow]; exact hIty
        · exact FvarsOk.congr_below hag hfty.1 (hσa.of_subset hsty) l h3
    have hevapp : eval M φ (setF σ d x) ρ₀ (.app b (.fvar d ty₁)) =
        SetTheory.app (eval M φ σ ρ₀ b) x := by
      rw [eval_app, eval_fvar, setF_same, eval_congr_σ hag _ hbfb]
    have hwapp : WellDenoted M φ (setF σ d x) ρ₀ (.app b (.fvar d ty₁)) := by
      rw [WD_app]
      refine ⟨(WD_congr_σ hag _ hbfb).mpr hwb, by simp, ?_⟩
      rw [eval_fvar, setF_same, eval_congr_σ hag _ hbfb]
      exact appliesTo_of_mem_piV hmem hIty₂ hx₂
    obtain ⟨hft₁, hsub₁, hrow₁⟩ := ht₁ hfopen
    obtain ⟨hw₁, hT₁, hm₁⟩ := hrow₁ _ hσopen
    have hfB := Frame.open hfty hwB' hbB hLB
    have hσB := FvarsOk.open (hσa.of_subset hsty) (hσW.of_subset hsB) hfty.1 hwB' hx hT
    have hwdB : WellDenoted M φ (setF σ d x) ρ₀ (B.instantiate1 (.fvar d ty₁)) :=
      (WD_open hwB'.fvarsBelow x ρ₀).mpr (hwB x hx₂)
    have hIB' : IsTy (eval M φ (setF σ d x) ρ₀ (B.instantiate1 (.fvar d ty₁))) := by
      rw [eval_open hwB'.fvarsBelow]; exact hIB x hx₂
    have heT := htB hft₁ hfB _ (hσopen.of_subset hsub₁) hσB hT₁.1 hwdB hT₁.2.ne_pt hIB'.ne_pt
    rw [heT] at hm₁
    have hm₂ : eval M φ (setF σ d x) ρ₀ (.app b (.fvar d ty₁)) ∈ˢ
        eval M φ (setF σ d x) ρ₀ (B.instantiate1 (.fvar d ty₁)) := by
      rw [hevapp, eval_open hwB'.fvarsBelow]
      exact app_mem_piV hmem hx₂
    have h := IsTy.eq_of_ne_pt hIB' hm₁ hm₂ fun hn₁ hn₂ =>
      hbody hfopen hfapp _ hσopen hσapp hw₁ hwapp hn₁ hn₂
    rwa [eval_open hwb₁.fvarsBelow, hevapp] at h
  rw [eval_lam, lamV_congr hpt, ← hdom]
  exact lamV_eta hmem fun x hx => hIB x hx

/-! ## Structure η -/

/-- **Structure η at the conditional motive.**  Neither side is the point.  The stuck side's
type is a type, so its reduct is graded and equal; it is the family at its parameters, so the
η law makes the stuck side the table's constructor at the parameters and the stuck side's
projections, and the coherence law fits that spine to the constructor's telescope.  The
constructor side's spine fits the same telescope (`fit_of_spine`).  The telescope's domains are
types, so the two comparisons, conditional on the point, make the spines equal
(`FitsS.eq_of_cond`). -/
theorem DefEq.structEta_sound {env : Env} (m : EnvModelS V env) {d : Nat}
    {a b tb wtb : Expr} {c : Name} {us : List Level} {cvc : ConstantVal}
    {cnP cnF : Nat} {cT T : Name} {us' : List Level} {cvT : ConstantVal}
    {caps : IndCaps} {tbl : ProjTable}
    (htb : InferSemIO m.M φ d b tb) (hwtb : RedSem m.M φ d tb wtb)
    (hwtbr : Red env d tb wtb)
    (hhead : a.getAppFn = .const c us)
    (hctor : env.find? c = some (.ctorInfo cvc cnP cnF cT))
    (_hlen : a.getAppArgs.length = cnP + cnF)
    (hthead : wtb.getAppFn = .const T us')
    (hind : env.find? T = some (.indInfo cvT caps))
    (htbl : env.findTable? T = some tbl)
    (heta : caps.eta = true) (hetaCtor : tbl.ctor = c)
    (htlen : wtb.getAppArgs.length = tbl.numParams)
    (hlv : us'.length = cvT.levelParams.length)
    (hlps : cvc.levelParams = cvT.levelParams)
    (hus : Level.isEquivList us us' = some true)
    (hparams : DefEqListSem m.M φ d (a.getAppArgs.take tbl.numParams) wtb.getAppArgs)
    (hfields : DefEqListSem m.M φ d (a.getAppArgs.drop tbl.numParams)
      (ConLeche.etaProjs T b tbl.numFields)) :
    DefEqSem m.M φ d a b := by
  intro hfa hfb σ hσa hσb hwa hwb hneA hneB
  -- the stuck side's type, reduced: the family at its parameters, holding `b`
  obtain ⟨hftb, hsubtb, hX⟩ := htb hfb
  obtain ⟨hokTb, hmemB0⟩ := IORel.mem_of_red (hX σ hσb hwb).1 hneB hwtbr
    (not_forallE_of_getAppFn hthead)
  obtain ⟨hfW, hsubW, hY⟩ := hwtb hftb
  obtain ⟨hokW, heqW⟩ := hY σ (hσb.of_subset hsubtb) hokTb.1 hokTb.2.ne_pt
  have hσW := hσb.of_subset (LeavesSub.trans hsubW hsubtb)
  have hmemB : eval m.M φ σ ρ₀ b ∈ˢ eval m.M φ σ ρ₀ wtb := heqW ▸ hmemB0
  have hneW : eval m.M φ σ ρ₀ wtb ≠ pt := heqW ▸ hokTb.2.ne_pt
  have hwe : wtb = Expr.mkAppN (.const T us') wtb.getAppArgs := by
    rw [← hthead]; exact (ConLeche.Expr.mkAppN_getApp wtb).symm
  have hae : a = Expr.mkAppN (.const c us) a.getAppArgs := by
    rw [← hhead]; exact (ConLeche.Expr.mkAppN_getApp a).symm
  have hevW : eval m.M φ σ ρ₀ wtb =
      appList (m.M T (lv φ us')) (wtb.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const T us') wtb.getAppArgs
    rw [← hwe, eval_const] at h; exact h
  have hevA : eval m.M φ σ ρ₀ a =
      appList (m.M c (lv φ us)) (a.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const c us) a.getAppArgs
    rw [← hae, eval_const] at h; exact h
  have hokW' := hokW
  rw [hwe, WD_mkAppN_iff] at hokW'
  obtain ⟨-, hwtargs, hspW⟩ := hokW'
  rw [eval_const] at hspW
  have hwa' := hwa
  rw [hae, WD_mkAppN_iff] at hwa'
  obtain ⟨-, hwaargs, hspA⟩ := hwa'
  rw [eval_const] at hspA
  obtain ⟨tvs, htvs⟩ : ∃ l, l = wtb.getAppArgs.map (eval m.M φ σ ρ₀) := ⟨_, rfl⟩
  obtain ⟨avs, havs⟩ : ∃ l, l = a.getAppArgs.map (eval m.M φ σ ρ₀) := ⟨_, rfl⟩
  rw [← htvs] at hevW hspW
  rw [← havs] at hevA hspA
  have hfam : FamFitS (m.M T (lv φ us')) tvs := ⟨hspW, hevW ▸ hneW⟩
  have hlenT : tvs.length = tbl.numParams := by rw [htvs, List.length_map, htlen]
  -- the η and coherence laws
  obtain ⟨⟨cvT', capsT', hfT', hlpsT'⟩, hetaL⟩ := (m.laws.tower_ok φ).table T tbl htbl
  obtain ⟨rfl, rfl⟩ : cvT = cvT' ∧ caps = capsT' := by
    rw [hind] at hfT'
    exact ConstantInfo.indInfo.inj (Option.some.inj hfT')
  obtain ⟨hlaw, hcoh⟩ := hetaL cvT caps hind us' (by rw [← hlpsT']; exact hlv)
  have hmemFam : eval m.M φ σ ρ₀ b ∈ˢ appList (m.M T (lv φ us')) tvs := hevW ▸ hmemB
  have hb := hlaw tvs _ hlenT hfam hmemFam
  have hfitC := hcoh heta cvc cnP cnF cT (by rw [hetaCtor]; exact hctor) tvs _ hlenT hfam
    hmemFam hneB
  -- the constructor side's spine fits the constructor's telescope
  have hψ : lv φ us = lv φ us' := lv_eq_of_isEquivList hus φ
  have hlvc : us'.length =
      (ConstantInfo.ctorInfo cvc cnP cnF cT).toConstantVal.levelParams.length := by
    show us'.length = cvc.levelParams.length
    rw [hlps]; exact hlv
  obtain ⟨hwTC, hmemC⟩ := m.const_at hctor hlvc φ σ ρ₀
  rw [eval_const] at hmemC
  obtain ⟨hnfC, -⟩ := storedType_closed m.wf hctor us'
  have hlenA : avs.length = (etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ b)).length := by
    have h1 := hparams.1
    have h2 := hfields.1
    rw [List.length_take, htlen] at h1
    simp only [ConLeche.etaProjs, List.length_map, List.length_range] at h2
    simp only [havs, etaSpine, List.length_append, List.length_map, List.length_range, hlenT]
    rw [List.length_drop] at h2
    omega
  have hfitC' : FitsS (evalTele m.M φ σ avs.length ρ₀
      (cvc.type.instantiateLevelParams cvc.levelParams us'))
      (etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ b)) := by
    rw [hlenA, evalTele_fvar_irrel σ σ₀ _ _ (e := cvc.type.instantiateLevelParams
      cvc.levelParams us') hnfC]
    exact hfitC
  have hstrip := stripPis_of_fitsS _ ρ₀ hfitC'
  have hneA' : appList (m.M c (lv φ us')) avs ≠ pt := by rw [← hψ, ← hevA]; exact hneA
  have hψ' : us.map (Level.eval φ) = us'.map (Level.eval φ) := hψ
  obtain ⟨hfitA, -⟩ := fit_of_spine avs hstrip hwTC.1 hmemC (by rw [← hψ']; exact hspA) hneA'
  -- the two comparisons, conditional on the point
  have hspineA := Frame.spine hfa
  have hspineW := Frame.spine hfW
  have htk := hparams.2
    (fun x hx => (hspineA x (List.mem_of_mem_take hx)).1)
    (fun x hx => (hspineW x hx).1) σ
    (fun x hx => hσa.of_subset (hspineA x (List.mem_of_mem_take hx)).2)
    (fun x hx => hσW.of_subset (hspineW x hx).2)
    (fun x hx => hwaargs x (List.mem_of_mem_take hx)) hwtargs
  rw [← htvs] at htk
  have hprojs : ∀ x ∈ ConLeche.etaProjs T b tbl.numFields, ∃ j, j < tbl.numFields ∧
      x = .proj T j b := by
    intro x hx
    simp only [ConLeche.etaProjs, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, hj, rfl⟩
  have hdr := hfields.2
    (fun x hx => (hspineA x (List.mem_of_mem_drop hx)).1)
    (fun x hx => by
      obtain ⟨j, -, rfl⟩ := hprojs x hx
      exact (Frame.proj (s := T) (i := j) ⟨by simpa [Expr.WScoped] using hfb.1,
        by simpa [Expr.looseBVarsBounded] using hfb.2.1,
        fun l hl => hfb.2.2 l (by simpa [Expr.fvarLeaves] using hl)⟩).1 |> fun _ =>
        ⟨by simpa [Expr.WScoped] using hfb.1, by simpa [Expr.looseBVarsBounded] using hfb.2.1,
          fun l hl => hfb.2.2 l (by simpa [Expr.fvarLeaves] using hl)⟩)
    σ (fun x hx => hσa.of_subset (hspineA x (List.mem_of_mem_drop hx)).2)
    (fun x hx => by
      obtain ⟨j, -, rfl⟩ := hprojs x hx
      exact hσb.of_subset fun l hl => by simpa [Expr.fvarLeaves] using hl)
    (fun x hx => hwaargs x (List.mem_of_mem_drop hx))
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := hprojs x hx
      rw [WD_proj]
      refine ⟨hwb, ?_⟩
      obtain ⟨-, -, -, ⟨cvTj, capsTj, hfTj, hlpsTj⟩, cvCj, iTj, -, -, hlawj⟩ :=
        (m.laws.tower_ok φ).entry T j (tbl.entry j) (ConLeche.Env.findProj?_of_table htbl hj)
      rw [hind] at hfTj
      obtain ⟨hcvTj, -⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfTj)
      rw [← hcvTj] at hlpsTj
      obtain ⟨hA, -⟩ := hlawj us' (by rw [← hlpsTj]; exact hlv)
      exact (hA tvs _ (by rw [hlenT]; rfl) hspW (hevW ▸ hneW) hmemFam (Or.inr hneB)).1)
  have hprojv : (ConLeche.etaProjs T b tbl.numFields).map (eval m.M φ σ ρ₀) =
      (List.range tbl.numFields).map fun j =>
        ConLeche.SetTheory.Tower.projS (j + 1) (eval m.M φ σ ρ₀ b) := by
    simp only [ConLeche.etaProjs, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, eval_proj, field_eq_projS]
  have htkLen : ((a.getAppArgs.take tbl.numParams).map (eval m.M φ σ ρ₀)).length = tvs.length := by
    rw [List.length_map, hparams.1, htvs, List.length_map]
  have hspine : avs = etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ b) := by
    refine FitsS.eq_of_cond (teleTy_of_WD _ hstrip hwTC.1) hfitA hfitC' fun p hp => ?_
    rw [havs, ← List.take_append_drop tbl.numParams a.getAppArgs, List.map_append, etaSpine,
      ← hprojv, List.zip_append htkLen] at hp
    rcases List.mem_append.mp hp with hp' | hp'
    · exact htk p hp'
    · exact hdr p hp'
  rw [hevA, hψ, hspine, ← hetaCtor]
  exact hb.symm

end ConLeche.Model.RulesS
