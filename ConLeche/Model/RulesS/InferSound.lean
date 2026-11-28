module

public import ConLeche.Model.RulesS.Motive
import ConLeche.Verify.InferLemmas
import ConLeche.Model.RulesS.RedSound
import ConLeche.Verify.InstLevels

public section

/-!
# The inference rules' soundness over `eval`, at the full grade (task NOTERM, design spike)

The core clauses of `Model/Rules/InferSound.lean` — `sort`, `fvar`, `const`, `∀`, `λ`,
application and `let` — at the motive `InferSemFull` of `Model/RulesS/Motive.lean`.  The
binder rules show the opening discipline: a value `x` of the domain is placed at level `d` of
the free-variable valuation (`setF σ d x`, `FvarsOk.open`), the opened body's claim is read
back under `x` pushed (`eval_open`, `WD_open`), and the λ rule's type closes the body's type
again (`eval_abstract1`, `WD_abstract1`).  No reading is inverted or constructed, and no
context list is built (`CtxOkS.openS`, `Sat_cons`, `LeavesGr.open` are gone).
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ρ₀)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The sort fact**: a subject whose inferred type reduces to `.sort u` is graded and lies in
the universe, at every valuation placing its leaves.  The inferred type is a type, so not the
point, so the reduction's claim applies. -/
theorem sortSem_of {d : Nat} {e s : Expr} {u : Level}
    (hs : InferSemFull M φ d e s) (hu : RedSem M φ d s (.sort u)) (hfe : Frame d e) :
    ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e ∈ˢ (univ (u.eval φ) : V) := by
  obtain ⟨hfs, hsub, hrow⟩ := hs hfe
  obtain ⟨-, -, hred⟩ := hu hfs
  intro σ hσ
  obtain ⟨hge, hgs, hm⟩ := hrow σ hσ
  have heq := (hred σ (hσ.of_subset hsub) hgs.1 hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hge, hm⟩

/-- A sort has the successor sort. -/
theorem Infer.sort_sound {d : Nat} {u : Level} :
    InferSemFull M φ d (.sort u) (.sort (.succ u)) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (e := .sort (.succ u))
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped])
    (by simp [Expr.looseBVarsBounded])
  exact ⟨hfr, hsub _, fun σ _ => ⟨by simp, ⟨by simp, IsTy_univ _⟩, univ_mem_univ _⟩⟩

/-- A free variable: its leaf's placement. -/
theorem Infer.fvar_sound {d idx : Nat} {ty : Expr} (h : idx < d) :
    InferSemFull M φ d (.fvar idx ty) ty := by
  intro hf
  obtain ⟨hws, -, hLb⟩ := hf
  have hleaf : (idx, ty) ∈ (Expr.fvar idx ty).fvarLeaves := by simp [Expr.fvarLeaves]
  have hmem : LeavesSub ty (.fvar idx ty) := fun l hl => by
    rw [Expr.fvarLeaves]; exact List.mem_cons_of_mem _ hl
  simp only [Expr.WScoped] at hws
  refine ⟨⟨hws.2.mono (by omega), hLb _ hleaf, fun l hl => hLb l (hmem l hl)⟩, hmem,
    fun σ hσ => ?_⟩
  obtain ⟨hx, hT⟩ := hσ _ hleaf
  exact ⟨by simp, hT, hx⟩

/-- A stored constant: its type law (`EnvModelS.const_at`). -/
theorem Infer.const_sound {env : Env} (m : EnvModelS V env) {d : Nat} {n : Name}
    {us : List Level} {ci : ConLeche.ConstantInfo} (hf : env.find? n = some ci)
    (hus : us.length = ci.toConstantVal.levelParams.length) :
    InferSemFull m.M φ d (.const n us)
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  intro _
  obtain ⟨htc, -, -, htb, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  have hnf : (ci.toConstantVal.type.instantiateLevelParams
      ci.toConstantVal.levelParams us).hasFvar = false := by
    rw [ConLeche.Expr.hasFvar_instantiateLevelParams]; exact htc
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnf)
    (ConLeche.Expr.WScoped.of_not_hasFvar hnf)
    (by rw [ConLeche.Expr.looseBVarsBounded_instantiateLevelParams]; exact htb)
  exact ⟨hfr, hsub _, fun σ _ => ⟨by simp, m.const_at hf hus φ σ ρ₀⟩⟩

/-- **A ∀-type**: the domain's and the opened body's sort facts.  At a value `x` of the domain
the opened body is read at `setF σ d x`, which is the body under `x` (`eval_open`). -/
theorem Infer.forallE_sound {d : Nat} {ty body s bs : Expr} {u v : Level}
    (hs : InferSemFull M φ d ty s) (hu : RedSem M φ d s (.sort u))
    (hbs : InferSemFull M φ (d + 1) (body.instantiate1 (.fvar d ty)) bs)
    (hv : RedSem M φ (d + 1) bs (.sort v)) :
    InferSemFull M φ d (.forallE ty body) (.sort (.imax u v)) := by
  intro hfr
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfr
  obtain ⟨hres, hsubr⟩ := frame_atom (d := d) (e := .sort (.imax u v)) (by simp [Expr.fvarLeaves])
    (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  refine ⟨hres, hsubr _, fun σ hσ => ?_⟩
  have hdom := sortSem_of hs hu hfty σ (hσ.of_subset hsty)
  have hdomTy : WellDenotedTy M φ σ ρ₀ ty := ⟨hdom.1, IsTy_of_mem_univ hdom.2⟩
  have hcod : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty →
      WellDenoted M φ σ (push x ρ₀) body ∧
        eval M φ σ (push x ρ₀) body ∈ˢ (univ (v.eval φ) : V) := by
    intro x hx
    have h := sortSem_of hbs hv (Frame.open hfty hwb hbb hLb) (setF σ d x)
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx hdomTy)
    rw [WD_open hwb.fvarsBelow, eval_open hwb.fvarsBelow] at h
    exact h
  refine ⟨?_, ⟨by simp, IsTy_univ _⟩, ?_⟩
  · rw [WD_forallE]
    exact ⟨hdom.1, hdomTy.2, fun x hx => (hcod x hx).1, fun x hx => IsTy_of_mem_univ (hcod x hx).2⟩
  · rw [eval_forallE, eval_sort]
    exact piV_mem_univ hdom.2 fun x hx => (hcod x hx).2

/-- **A λ**: the body's inferred types are types, so the abstraction lies in their function
space (`lamV_mem`); the ∀-type closes the body's type at level `d` (`eval_abstract1`). -/
theorem Infer.lam_sound {d : Nat} {ty body s bt : Expr} {u : Level}
    (hs : InferSemFull M φ d ty s) (hu : RedSem M φ d s (.sort u))
    (hbt : InferSemFull M φ (d + 1) (body.instantiate1 (.fvar d ty)) bt) :
    InferSemFull M φ d (.lam ty body) (.forallE ty (bt.abstract1 d)) := by
  intro hfr
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hfr
  have hLfr := hfr.2.2
  obtain ⟨hws, hb, -⟩ := hfr
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  obtain ⟨⟨hwbt, hbtb, hLbt⟩, hbtsub, hrowB⟩ := hbt (Frame.open hfty hwb hbb hLb)
  -- the closing round trip's side condition: the body type's leaves at level `d` are `ty`
  have hleaf : Expr.LeafCond d ty (body.instantiate1 (.fvar d ty)) := by
    intro l hl hd
    rcases ConLeche.Expr.fvarLeaves_instantiate1 body 0 hl with h2 | h2
    · exact absurd hd (by have := ConLeche.Expr.fvarLeaves_lt_of_wscoped hws.2 l h2; omega)
    · rw [Expr.fvarLeaves] at h2
      rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · exact absurd hd (by have := ConLeche.Expr.fvarLeaves_lt_of_wscoped hws.1 l h3; omega)
  have hcons : Expr.fvarConsistent d ty bt :=
    Expr.fvarConsistent_of_leafCond bt (fun l hl => hleaf l (hbtsub l hl))
  -- the conclusion's frame and leaves (as the old proof)
  have hsubT : LeavesSub (.forallE ty (bt.abstract1 d)) (.lam ty body) := by
    intro l hl
    simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with h2 | h2
    · exact Or.inl h2
    · obtain ⟨hlbt, hlne⟩ := ConLeche.Expr.fvarLeaves_abstract1_ne bt 0 hwbt l h2
      rcases ConLeche.Expr.fvarLeaves_instantiate1 body 0 (hbtsub l hlbt) with h3 | h3
      · exact Or.inr h3
      · rw [Expr.fvarLeaves] at h3
        rcases List.mem_cons.mp h3 with rfl | h4
        · exact absurd rfl hlne
        · exact Or.inl h4
  refine ⟨⟨by simp only [Expr.WScoped]; exact ⟨hws.1, ConLeche.WScoped.abstract1 0 hwbt⟩,
      by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
         exact ⟨hb.1, ConLeche.looseBVarsBounded_abstract1 bt 0 hbtb⟩,
      fun l hl => hLfr l (hsubT l hl)⟩, hsubT, fun σ hσ => ?_⟩
  have hdom := sortSem_of hs hu hfty σ (hσ.of_subset hsty)
  have hT : WellDenotedTy M φ σ ρ₀ ty := ⟨hdom.1, IsTy_of_mem_univ hdom.2⟩
  -- the opened body at every value of the domain, read back under the value
  have hrow : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty →
      WellDenoted M φ σ (push x ρ₀) body ∧
        WellDenotedTy M φ σ (push x ρ₀) (bt.abstract1 d) ∧
        eval M φ σ (push x ρ₀) body ∈ˢ eval M φ σ (push x ρ₀) (bt.abstract1 d) := by
    intro x hx
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hrowB (setF σ d x)
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx hT)
    rw [WD_open hwb.fvarsBelow] at h1
    rw [eval_open hwb.fvarsBelow] at h4
    rw [← WD_abstract1 hcons hbtb hwbt] at h2
    rw [← eval_abstract1 hcons hbtb hwbt] at h3 h4
    exact ⟨h1, ⟨h2, h3⟩, h4⟩
  refine ⟨?_, ⟨?_, IsTy_piV⟩, ?_⟩
  · rw [WD_lam]; exact ⟨hT.1, hT.2, fun x hx => (hrow x hx).1⟩
  · rw [WD_forallE]
    exact ⟨hT.1, hT.2, fun x hx => (hrow x hx).2.1.1, fun x hx => (hrow x hx).2.1.2⟩
  · rw [eval_lam, eval_forallE]
    exact lamV_mem (fun x hx => (hrow x hx).2.2) (fun x hx => (hrow x hx).2.1.2)

/-- **An application, certified**: the head's type reduces to a ∀ whose domain the argument's
type equals (both are types, so neither is the point); the result type is the ∀'s body at the
argument (`eval_inst0`). -/
theorem Infer.app_sound {d : Nat} {f a tf ty body ta : Expr}
    (htf : InferSemFull M φ d f tf) (hw : RedSem M φ d tf (.forallE ty body))
    (hta : InferSemFull M φ d a ta) (hd : DefEqSem M φ d ta ty) :
    InferSemFull M φ d (.app f a) (body.instantiate1 a) := by
  intro hfr
  obtain ⟨hff, hfa⟩ := Frame.app hfr
  obtain ⟨htff, htfsub, hrowF⟩ := htf hff
  obtain ⟨hpif, hpisub, hredf⟩ := hw htff
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hpif
  obtain ⟨htaf, htasub, hrowA⟩ := hta hfa
  obtain ⟨hres, hsubr⟩ := Frame.inst hwb hbb hLb hfa
  have hpiF : LeavesSub (.forallE ty body) (.app f a) :=
    LeavesSub.trans hpisub (LeavesSub.trans htfsub LeavesSub.app_fn)
  refine ⟨hres, fun l hl => (hsubr l hl).elim (fun h => hpiF l (hsb l h))
    (LeavesSub.app_arg l), fun σ hσ => ?_⟩
  obtain ⟨hgf, hgtf, hmf⟩ := hrowF σ (hσ.of_subset LeavesSub.app_fn)
  obtain ⟨hgpi, heqpi⟩ := hredf σ (hσ.of_subset (LeavesSub.trans htfsub LeavesSub.app_fn))
    hgtf.1 hgtf.2.ne_pt
  obtain ⟨hgty, hTty, hgbody, hTbody⟩ := (WD_forallE M φ σ ρ₀ ty body) ▸ hgpi
  obtain ⟨hga, hgta, hma⟩ := hrowA σ (hσ.of_subset LeavesSub.app_arg)
  have hdom : eval M φ σ ρ₀ ta = eval M φ σ ρ₀ ty :=
    hd htaf hfty σ (hσ.of_subset (LeavesSub.trans htasub LeavesSub.app_arg))
      (hσ.of_subset (LeavesSub.trans hsty hpiF)) hgta.1 hgty hgta.2.ne_pt hTty.ne_pt
  rw [hdom] at hma
  rw [heqpi, eval_forallE] at hmf
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [WD_app]; exact ⟨hgf, hga, appliesTo_of_mem_piV hmf hTty hma⟩
  · rw [WD_inst0 hfa.2.1 body hga]; exact hgbody _ hma
  · rw [eval_inst0 hfa.2.1]; exact hTbody _ hma
  · rw [eval_app, eval_inst0 hfa.2.1]; exact app_mem_piV hmf hma

/-- **`let`, by substitution**: the body's claim at its value is the `let`'s (`eval_zeta`,
`WD_zeta`); the value's grading is its own inference's. -/
theorem Infer.letE_sound {d : Nat} {ty v body tv t : Expr}
    (htv : InferSemFull M φ d v tv) (hb : InferSemFull M φ d (body.instantiate1 v) t) :
    InferSemFull M φ d (.letE ty v body) t := by
  intro hfr
  obtain ⟨hfv, hsv, hfr', hsub⟩ := Frame.zeta hfr
  obtain ⟨hft, htsub, hrow⟩ := hb hfr'
  refine ⟨hft, LeavesSub.trans htsub hsub, fun σ hσ => ?_⟩
  obtain ⟨hgv, -, -⟩ := (htv hfv).2.2 σ (hσ.of_subset hsv)
  obtain ⟨hge, hgt, hmem⟩ := hrow σ (hσ.of_subset hsub)
  exact ⟨(WD_zeta hfv.2.1).mpr ⟨hgv, hge⟩, hgt, by rw [eval_zeta hfv.2.1]; exact hmem⟩

end ConLeche.Model.RulesS
