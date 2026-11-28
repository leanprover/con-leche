module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Model.RulesS.InferSound
import ConLeche.Model.RulesS.RedSound
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstSpine
import ConLeche.Rules.Rigid

public section

/-!
# The inference rules at both grades over `eval` (task NOTERM, wave B)

The rest of `Model/Rules/InferSound.lean`: the grade dispatch (`InferSemFull.toSem`,
`InferSem.of_uniform`), the sort fact at a grade, the `∀`, λ, application and `let` rules at the
io grade (the hereditary `IORelN`), the `Nat` literal, and the projection at both grades (the
tower law's typing clause, `TowerEntryLawS` (A)).  The full-grade binder rules are the spike's
(`Model/RulesS/InferSound.lean`).
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo ProjEntry BVarIdx push ρ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## The grade kit -/

/-- Establishment implies consumption. -/
theorem InferSemFull.toIO {d : Nat} {e t : Expr} (h : InferSemFull M φ d e t) :
    InferSemIO M φ d e t := fun hf =>
  let ⟨hft, hsub, hrow⟩ := h hf
  ⟨hft, hsub, fun σ hσ _ => IORelN.of_mem (hrow σ hσ).2.1 (hrow σ hσ).2.2⟩

/-- A rule that establishes is sound at either grade. -/
theorem InferSemFull.toSem {g : Grade} {d : Nat} {e t : Expr} (h : InferSemFull M φ d e t) :
    InferSem M φ g d e t := by
  cases g with
  | full => exact h
  | io => exact h.toIO

/-- **The uniform shape** builds the motive at either grade: at the io grade the subject's
grading is a premise. -/
theorem InferSem.of_uniform {g : Grade} {d : Nat} {e t : Expr}
    (h : Frame d e → Frame d t ∧ LeavesSub t e ∧
      ∀ σ : Nat → V, FvarsOk M φ σ e → (g = .io → WellDenoted M φ σ ρ₀ e) →
        WellDenoted M φ σ ρ₀ e ∧ WellDenotedTy M φ σ ρ₀ t ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ t) :
    InferSem M φ g d e t := by
  cases g with
  | full =>
    intro hf
    obtain ⟨hft, hsub, hrow⟩ := h hf
    exact ⟨hft, hsub, fun σ hσ => hrow σ hσ (fun hg => nomatch hg)⟩
  | io =>
    intro hf
    obtain ⟨hft, hsub, hrow⟩ := h hf
    exact ⟨hft, hsub, fun σ hσ hg =>
      IORelN.of_mem (hrow σ hσ fun _ => hg).2.1 (hrow σ hσ fun _ => hg).2.2⟩

/-- **The sort fact at a grade**: a subject whose inferred type reduces to `.sort u` lies in
the universe.  At the io grade the subject is a type (a premise), so its claim is not the
point, and a sort is no `∀` (`Red.rigid`), so the claim is a membership. -/
theorem sortSem_ofG {env : Env} {g : Grade} {d : Nat} {e s : Expr} {u : Level}
    (hs : InferSem M φ g d e s) (hu : RedSem M φ d s (.sort u))
    (hur : g = .io → Red env d s (.sort u)) (hfe : Frame d e) :
    ∀ σ : Nat → V, FvarsOk M φ σ e → (g = .io → WellDenotedTy M φ σ ρ₀ e) →
      WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e ∈ˢ (univ (u.eval φ) : V) := by
  cases g with
  | full => exact fun σ hσ _ => sortSem_of hs hu hfe σ hσ
  | io =>
    obtain ⟨hfs, hsub, hrow⟩ := hs hfe
    obtain ⟨-, -, hred⟩ := hu hfs
    intro σ hσ hty
    have hty := hty rfl
    rcases (hrow σ hσ hty.1).1 with h | h | h
    · exact absurd h hty.2.ne_pt
    · obtain ⟨hgs, hm⟩ := h
      have heq := (hred σ (hσ.of_subset hsub) hgs.1 hgs.2.ne_pt).2
      rw [heq, eval_sort] at hm
      exact ⟨hty.1, hm⟩
    · obtain ⟨_, _, rfl⟩ := h.forallE
      exact nomatch Red.rigid (hur rfl) trivial

/-! ## `∀` and `let` at a grade -/

/-- **A ∀-type at a grade**: the domain's and the opened body's sort facts. -/
theorem Infer.forallE_soundG {env : Env} {g : Grade} {d : Nat} {ty body s bs : Expr}
    {u v : Level}
    (hs : InferSem M φ g d ty s) (hu : RedSem M φ d s (.sort u))
    (hur : g = .io → Red env d s (.sort u))
    (hbs : InferSem M φ g (d + 1) (body.instantiate1 (.fvar d ty)) bs)
    (hv : RedSem M φ (d + 1) bs (.sort v))
    (hvr : g = .io → Red env (d + 1) bs (.sort v)) :
    InferSem M φ g d (.forallE ty body) (.sort (.imax u v)) := by
  refine InferSem.of_uniform fun hfr => ?_
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfr
  obtain ⟨hres, hsubr⟩ := frame_atom (d := d) (e := .sort (.imax u v))
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  refine ⟨hres, hsubr _, fun σ hσ hgr => ?_⟩
  have hgr' : g = .io → WellDenoted M φ σ ρ₀ ty ∧ IsTy (eval M φ σ ρ₀ ty) ∧
      (∀ x, x ∈ˢ eval M φ σ ρ₀ ty → WellDenoted M φ σ (push x ρ₀) body) ∧
      (∀ x, x ∈ˢ eval M φ σ ρ₀ ty → IsTy (eval M φ σ (push x ρ₀) body)) := fun hg => by
    have h := hgr hg
    rw [WD_forallE] at h
    exact h
  have hdom := sortSem_ofG hs hu hur hfty σ (hσ.of_subset hsty)
    (fun hg => ⟨(hgr' hg).1, (hgr' hg).2.1⟩)
  have hdomTy : WellDenotedTy M φ σ ρ₀ ty := ⟨hdom.1, IsTy_of_mem_univ hdom.2⟩
  have hcod : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty →
      WellDenoted M φ σ (push x ρ₀) body ∧
        eval M φ σ (push x ρ₀) body ∈ˢ (univ (v.eval φ) : V) := by
    intro x hx
    have h := sortSem_ofG hbs hv hvr (Frame.open hfty hwb hbb hLb) (setF σ d x)
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx hdomTy)
      (fun hg => by
        rw [WellDenotedTy, WD_open hwb.fvarsBelow, eval_open hwb.fvarsBelow]
        exact ⟨(hgr' hg).2.2.1 x hx, (hgr' hg).2.2.2 x hx⟩)
    rw [WD_open hwb.fvarsBelow, eval_open hwb.fvarsBelow] at h
    exact h
  refine ⟨?_, ⟨by simp, IsTy_univ _⟩, ?_⟩
  · rw [WD_forallE]
    exact ⟨hdom.1, hdomTy.2, fun x hx => (hcod x hx).1,
      fun x hx => IsTy_of_mem_univ (hcod x hx).2⟩
  · rw [eval_forallE, eval_sort]
    exact piV_mem_univ hdom.2 fun x hx => (hcod x hx).2

/-- **`let` at a grade, by substitution**: the value's grading is the subject's at the io
grade and the value's own inference at the full grade. -/
theorem Infer.letE_soundG {g : Grade} {d : Nat} {ty v body tv t : Expr}
    (htv : g = .full → InferSemFull M φ d v tv)
    (hb : InferSem M φ g d (body.instantiate1 v) t) :
    InferSem M φ g d (.letE ty v body) t := by
  cases g with
  | full => exact Infer.letE_sound (htv rfl) hb
  | io =>
    intro hfr
    obtain ⟨hfv, -, hfr', hsub⟩ := Frame.zeta hfr
    obtain ⟨hft, htsub, hrow⟩ := hb hfr'
    refine ⟨hft, LeavesSub.trans htsub hsub, fun σ hσ hgr => ?_⟩
    have h := hrow σ (hσ.of_subset hsub) ((WD_zeta hfv.2.1).mp hgr).2
    rw [eval_zeta hfv.2.1]
    exact ⟨h.1, fun h' => by simp [ConLeche.Expr.ioNeutral, ConLeche.Expr.getAppFn] at h'⟩

/-! ## λ at the io grade -/

/-- **A λ at the io grade**: no domain check.  Where every body value is the point, so is the
abstraction; otherwise it is the graph of its body values over its domain, and its every
application satisfies the body's claim: the hereditary claim at the ∀ of the body's type. -/
theorem Infer.lam_soundIO {d : Nat} {ty body bt : Expr}
    (hbt : InferSemIO M φ (d + 1) (body.instantiate1 (.fvar d ty)) bt) :
    InferSemIO M φ d (.lam ty body) (.forallE ty (bt.abstract1 d)) := by
  intro hfr
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hfr
  have hLfr := hfr.2.2
  obtain ⟨hws, hb, -⟩ := hfr
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  obtain ⟨⟨hwbt, hbtb, -⟩, hbtsub, hrowB⟩ := hbt (Frame.open hfty hwb hbb hLb)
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
  have hround : (bt.abstract1 d).instantiate1 (.fvar d ty) = bt :=
    ConLeche.abstract1_instantiate1 bt 0 hcons hbtb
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
  have hwabs : Expr.WScoped d (bt.abstract1 d) := ConLeche.WScoped.abstract1 0 hwbt
  refine ⟨⟨by simp only [Expr.WScoped]; exact ⟨hws.1, hwabs⟩,
      by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
         exact ⟨hb.1, ConLeche.looseBVarsBounded_abstract1 bt 0 hbtb⟩,
      fun l hl => hLfr l (hsubT l hl)⟩, hsubT, fun σ hσ hgr => ?_⟩
  rw [WD_lam] at hgr
  obtain ⟨hwty, hIty, hwbody⟩ := hgr
  have hT : WellDenotedTy M φ σ ρ₀ ty := ⟨hwty, hIty⟩
  have hrow : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty →
      IORel M φ σ (push x ρ₀) (bt.abstract1 d) (eval M φ σ (push x ρ₀) body) := by
    intro x hx
    have h := (hrowB (setF σ d x)
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx hT)
      ((WD_open hwb.fvarsBelow x ρ₀).mpr (hwbody x hx))).1
    rw [eval_open hwb.fvarsBelow, ← hround] at h
    have h' := (IORel_open (bt.abstract1 d) 0 ρ₀ _ hwabs.fvarsBelow).mp h
    rwa [instE_zero] at h'
  refine ⟨?_, fun h => by simp [ConLeche.Expr.ioNeutral, ConLeche.Expr.getAppFn] at h⟩
  rw [eval_lam]
  by_cases hall : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty → eval M φ σ (push x ρ₀) body = pt
  · exact Or.inl (lamV_eq_pt hall)
  obtain ⟨x₀, hx₀, hx₀'⟩ :
      ∃ x, x ∈ˢ eval M φ σ ρ₀ ty ∧ eval M φ σ (push x ρ₀) body ≠ pt :=
    Classical.byContradiction fun hn => hall fun x hx =>
      Classical.byContradiction fun hx' => hn ⟨x, hx, hx'⟩
  rw [lamV_eq_graph (lamV_ne_pt_of hx₀ hx₀')]
  refine Or.inr (Or.inr ?_)
  rw [IOHered_forallE]
  refine ⟨hT, ⟨_, rfl⟩, ⟨x₀, hx₀, by rw [app_graph hx₀]; exact hx₀'⟩, fun x hx => ?_⟩
  rw [app_graph hx]
  exact hrow x hx

/-- A λ, at either grade. -/
theorem Infer.lam_soundG {g : Grade} {d : Nat} {ty body s bt : Expr} {u : Level}
    (hs : g = .full → InferSemFull M φ d ty s)
    (hu : g = .full → RedSem M φ d s (.sort u))
    (hbt : InferSem M φ g (d + 1) (body.instantiate1 (.fvar d ty)) bt) :
    InferSem M φ g d (.lam ty body) (.forallE ty (bt.abstract1 d)) := by
  cases g with
  | full => exact Infer.lam_sound (hs rfl) (hu rfl) hbt
  | io => exact Infer.lam_soundIO hbt

/-! ## The application at the io grade -/

/-- **The io grade's application, uncertified** (Lean's `infer_only`).  Where the head is the
point, so is the application.  Where it is a member of its type, the argument lies in the ∀'s
domain by the application clause; where its claim is hereditary, the type is syntactically the
∀ (`Red.rigid`) and the claim under the argument's value is the claim at the instantiated
body (`IORel_inst0`). -/
theorem Infer.app_soundIO {env : Env} {d : Nat} {f a tf ty body : Expr}
    (htf : InferSemIO M φ d f tf) (hw : RedSem M φ d tf (.forallE ty body))
    (hwr : Red env d tf (.forallE ty body)) :
    InferSemIO M φ d (.app f a) (body.instantiate1 a) := by
  intro hfr
  obtain ⟨hff, hfa⟩ := Frame.app hfr
  obtain ⟨htff, htfsub, hrowF⟩ := htf hff
  obtain ⟨hpif, hpisub, hredf⟩ := hw htff
  obtain ⟨-, hwb, hbb, hLb, -, hsb⟩ := Frame.binder (Or.inr rfl) hpif
  obtain ⟨hres, hsubr⟩ := Frame.inst hwb hbb hLb hfa
  have hpiF : LeavesSub (.forallE ty body) (.app f a) :=
    LeavesSub.trans hpisub (LeavesSub.trans htfsub LeavesSub.app_fn)
  refine ⟨hres, fun l hl => (hsubr l hl).elim (fun h => hpiF l (hsb l h))
    (LeavesSub.app_arg l), fun σ hσ hge => ?_⟩
  rw [WD_app] at hge
  obtain ⟨hokf, hoka, hap⟩ := hge
  rw [eval_app]
  by_cases hfp : eval M φ σ ρ₀ f = pt
  · rw [hfp, app_pt]; exact IORelN.pt
  obtain ⟨hrelF, hneuF⟩ := hrowF σ (hσ.of_subset LeavesSub.app_fn) hokf
  by_cases hm : IOMem M φ σ ρ₀ tf (eval M φ σ ρ₀ f)
  · obtain ⟨hgtf, hmf⟩ := hm
    obtain ⟨hgpi, heqpi⟩ := hredf σ (hσ.of_subset (LeavesSub.trans htfsub LeavesSub.app_fn))
      hgtf.1 hgtf.2.ne_pt
    obtain ⟨-, hTty, hgbody, hTbody⟩ := (WD_forallE M φ σ ρ₀ ty body) ▸ hgpi
    rw [heqpi, eval_forallE] at hmf
    have ha2 : eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ ty := hap.mem (mem_piSet_of_mem_piV hmf hfp)
    refine IORelN.of_mem ⟨?_, ?_⟩ ?_
    · rw [WD_inst0 hfa.2.1 body hoka]; exact hgbody _ ha2
    · rw [eval_inst0 hfa.2.1]; exact hTbody _ ha2
    · rw [eval_inst0 hfa.2.1]; exact app_mem_piV hmf ha2
  rcases hrelF with h | h | h
  · exact absurd h hfp
  · exact absurd h hm
  · refine ⟨?_, fun hneu => ?_⟩
    · obtain ⟨ty', body', rfl⟩ := h.forallE
      have heq := Red.rigid hwr trivial
      injection heq with hty hbody
      subst hty hbody
      rw [IOHered_forallE] at h
      obtain ⟨-, ⟨F, hF⟩, -, hall⟩ := h
      have ha2 : eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ ty := by
        rw [hF] at hap; exact (appliesTo_graph.mp hap).2
      exact IORel_inst0 hfa.2.1 (fun ρ => (WD_closed hfa.2.1 ρ ρ₀).mpr hoka) (hall _ ha2)
    · have hfneu : f.ioNeutral = true := by
        simpa [ConLeche.Expr.ioNeutral, ConLeche.Expr.getAppFn] using hneu
      rcases hneuF hfneu with h' | h'
      · exact absurd h' hfp
      · exact absurd h' hm

/-- **An application** at either grade: the full grade's certificate, or the io grade's none. -/
theorem Infer.app_soundG {env : Env} {g : Grade} {d : Nat} {f a tf ty body ta : Expr}
    (htf : InferSem M φ g d f tf) (hw : RedSem M φ d tf (.forallE ty body))
    (hwr : g = .io → Red env d tf (.forallE ty body))
    (hta : g = .full → InferSemFull M φ d a ta)
    (hd : g = .full → DefEqSem M φ d ta ty) :
    InferSem M φ g d (.app f a) (body.instantiate1 a) := by
  cases g with
  | full => exact Infer.app_sound htf hw (hta rfl) (hd rfl)
  | io => exact Infer.app_soundIO htf hw (hwr rfl)

/-! ## The `Nat` literal -/

/-- A `Nat` literal: `NatHeadsS`. -/
theorem Infer.natLit_sound {env : Env} (m : EnvModelS V env) {d n : Nat}
    (h : ConLeche.natLitSupported env = true) :
    InferSemFull m.M φ d (.lit (.natVal n)) (.const ConLeche.natName []) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (e := .const ConLeche.natName [])
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  obtain ⟨hz, hs, hN⟩ := m.laws.nat_heads h
  obtain ⟨hok, hm⟩ := natLit_facts hz hs hN n
  exact ⟨hfr, hsub _, fun σ _ => ⟨by simpa using hok, ⟨by simp, by simpa using hN⟩,
    by simpa using hm⟩⟩

/-! ## The projection -/

omit [SetTheory V] in
/-- `instEList` at depth `0` is a pushed list (reversed). -/
theorem instEList_zero_eq : ∀ (xs : List V) (ρ : BVarIdx → V),
    instEList 0 xs ρ = pushList xs.reverse ρ
  | [], ρ => by rw [instEList_nil]; rfl
  | x :: xs, ρ => by
    have hpl : ∀ (as bs : List V) (ρ : BVarIdx → V),
        pushList (as ++ bs) ρ = pushList bs (pushList as ρ) := by
      intro as; induction as with
      | nil => intro _ _; rfl
      | cons a as ih => intro bs ρ; exact ih bs (push a ρ)
    rw [List.reverse_cons, hpl, ← instEList_zero_eq xs ρ]
    funext i
    show instEList 0 (x :: xs) ρ i = push x (instEList 0 xs ρ) i
    cases i with
    | zero => simp [instEList, push]
    | succ i =>
      simp only [instEList, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons, push]
      by_cases h : i < xs.length
      · have h' : i + 1 < xs.length + 1 := by omega
        simp [h, h']
      · have h' : ¬ i + 1 < xs.length + 1 := by omega
        simp only [h, h', ↓reduceDIte]
        congr 1; rw [Nat.add_sub_add_right]

/-- **The projection's returned type, on values**: the entry body under the parameters and
the scrutinee. -/
theorem eval_typeAt {env : Env} (hwf : ConLeche.EnvWF env) {sn : Name} {i : Nat}
    {entry : ProjEntry} (hent : env.findProj? sn i = some entry) (us : List Level)
    {targs : List Expr} {pe : Expr} (hargs : ∀ a ∈ targs, a.looseBVarsBounded 0 = true)
    (hpe : pe.looseBVarsBounded 0 = true) (σ : Nat → V) :
    eval M φ σ ρ₀ (entry.typeAt us targs pe) =
        eval M φ σ₀ (pushList (targs.map (eval M φ σ ρ₀) ++ [eval M φ σ ρ₀ pe]) ρ₀)
          (entry.body.instantiateLevelParams entry.levelParams us) ∧
      (WellDenoted M φ σ ρ₀ pe → (∀ a ∈ targs, WellDenoted M φ σ ρ₀ a) →
        (WellDenoted M φ σ ρ₀ (entry.typeAt us targs pe) ↔
          WellDenoted M φ σ₀ (pushList (targs.map (eval M φ σ ρ₀) ++ [eval M φ σ ρ₀ pe]) ρ₀)
            (entry.body.instantiateLevelParams entry.levelParams us))) := by
  have hnf := ConLeche.projEntry_body_hasFvar hwf hent us
  have hcl : ∀ v ∈ pe :: targs.reverse, v.looseBVarsBounded 0 = true := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hpe
    · exact hargs v (List.mem_reverse.mp hv)
  have hrev : ((pe :: targs.reverse).map (eval M φ σ ρ₀)).reverse =
      targs.map (eval M φ σ ρ₀) ++ [eval M φ σ ρ₀ pe] := by
    simp [List.map_reverse]
  unfold ProjEntry.typeAt
  refine ⟨?_, fun hwpe hwargs => ?_⟩
  · rw [eval_instantiateList _ hcl, instEList_zero_eq, hrev, eval_fvar_irrel hnf σ σ₀]
  · rw [WD_instantiateList _ hcl _ _ _ (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hwpe
      · exact hwargs v (List.mem_reverse.mp hv)), instEList_zero_eq, hrev,
      WD_fvar_irrel hnf σ σ₀]

/-- The projection's frame and leaves (model-free, as the old proof). -/
theorem Frame.typeAt {env : Env} (hwf : ConLeche.EnvWF env) {d : Nat} {sn : Name} {i : Nat}
    {entry : ProjEntry} (hent : env.findProj? sn i = some entry) (us : List Level)
    {te pe : Expr} (hlen : te.getAppArgs.length = entry.numParams) (hte : Frame d te)
    (hpe : Frame d pe) :
    Frame d (entry.typeAt us te.getAppArgs pe) ∧
      ∀ l ∈ (entry.typeAt us te.getAppArgs pe).fvarLeaves,
        l ∈ te.fvarLeaves ∨ l ∈ pe.fvarLeaves := by
  have hleaves : ∀ l ∈ (entry.typeAt us te.getAppArgs pe).fvarLeaves,
      l ∈ te.fvarLeaves ∨ l ∈ pe.fvarLeaves := by
    intro l hl
    rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe] at hl
    rcases ConLeche.fvarLeaves_instSpine _ hl with hty | ⟨a, ha, hla⟩
    · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar
        (ConLeche.projEntry_body_hasFvar hwf hent us)] at hty
      exact nomatch hty
    · rcases List.mem_append.mp ha with ha | ha
      · exact Or.inl (ConLeche.fvarLeaves_getAppArgs ha l hla)
      · rcases List.mem_singleton.mp ha with rfl
        exact Or.inr hla
  refine ⟨⟨ConLeche.projEntry_typeAt_WScoped hwf hent us hlen
      (fun a ha => hte.1.getAppArgs a ha) hpe.1,
    ConLeche.projEntry_typeAt_looseBVars hwf hent us hlen
      (fun a ha => ConLeche.looseBVarsBounded_getAppArgs hte.2.1 a ha) hpe.2.1,
    fun l hl => (hleaves l hl).elim (hte.2.2 l) (hpe.2.2 l)⟩, hleaves⟩

/-- **The projection's typing at a valuation**: a scrutinee that is a member of its type,
which reduces to the structure's application, projects into the returned type (the tower
law's typing clause, `TowerEntryLawS` (A)). -/
theorem proj_typing {env : Env} (m : EnvModelS V env) {sn : Name} {i : Nat}
    {pe te : Expr} {us : List Level} {entry : ProjEntry}
    (hhead : te.getAppFn = .const sn us)
    (hent : env.findProj? sn i = some entry)
    (hlen : te.getAppArgs.length = entry.numParams)
    (hus : us.length = entry.levelParams.length)
    (hg : ProjGuardSem env m.M φ entry us) (σ : Nat → V)
    (hbte : te.looseBVarsBounded 0 = true) (hbpe : pe.looseBVarsBounded 0 = true)
    (hwte : WellDenoted m.M φ σ ρ₀ te) (hTte : IsTy (eval m.M φ σ ρ₀ te))
    (hwpe : WellDenoted m.M φ σ ρ₀ pe) (hmem : eval m.M φ σ ρ₀ pe ∈ˢ eval m.M φ σ ρ₀ te) :
    WellDenoted m.M φ σ ρ₀ (.proj sn i pe) ∧
      WellDenotedTy m.M φ σ ρ₀ (entry.typeAt us te.getAppArgs pe) ∧
      eval m.M φ σ ρ₀ (.proj sn i pe) ∈ˢ eval m.M φ σ ρ₀ (entry.typeAt us te.getAppArgs pe) := by
  obtain ⟨hsn, -, -, ⟨cvT, capsT, hfT, hlpsT⟩, cvC, cT, hfC, hlpsC, hlaw⟩ :=
    (m.laws.tower_ok φ).entry sn i entry hent
  have hguard : TowerGuardAtS env m.M φ entry us cvC :=
    hg _ _ _ _ hfC (by rw [hlpsC]; exact hus) (fun cvT' caps' hT' => by
      rw [hsn, hfT] at hT'
      obtain rfl : cvT = cvT' := by
        injection hT' with h'; injection h' with a b
      rw [hlpsT]; exact hus)
  obtain ⟨hA, -⟩ := hlaw us hus
  have he₃ : te = Expr.mkAppN (.const sn us) te.getAppArgs := by
    rw [← hhead]; exact (ConLeche.Expr.mkAppN_getApp te).symm
  have hev : eval m.M φ σ ρ₀ te =
      appList (m.M sn (lv φ us)) (te.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const sn us) te.getAppArgs
    rw [← he₃, eval_const] at h
    exact h
  have hwte' := hwte
  rw [he₃, WD_mkAppN_iff] at hwte'
  obtain ⟨-, hwargs, hsp⟩ := hwte'
  rw [eval_const] at hsp
  rw [hev] at hTte hmem
  have hargsb : ∀ a ∈ te.getAppArgs, a.looseBVarsBounded 0 = true :=
    fun a ha => ConLeche.looseBVarsBounded_getAppArgs hbte a ha
  obtain ⟨hfok, hTy, hfm⟩ := hA _ _ (by rw [List.length_map, hlen]) hsp
    hTte.ne_pt hmem (Or.inl hguard)
  obtain ⟨hevT, hwdT⟩ := eval_typeAt (M := m.M) (φ := φ) m.wf hent us hargsb hbpe σ
  refine ⟨by rw [WD_proj]; exact ⟨hwpe, hfok⟩, ⟨(hwdT hwpe hwargs).mpr hTy.1, ?_⟩, ?_⟩
  · rw [hevT]; exact hTy.2
  · rw [hevT, eval_proj]; exact hfm

/-- A projection at the full grade. -/
theorem Infer.proj_soundFull {env : Env} (m : EnvModelS V env) {d : Nat}
    {sn : Name} {i : Nat} {pe tpe te : Expr} {us : List Level} {entry : ProjEntry}
    (htpe : InferSemFull m.M φ d pe tpe) (hte : RedSem m.M φ d tpe te)
    (hhead : te.getAppFn = .const sn us)
    (hent : env.findProj? sn i = some entry)
    (hlen : te.getAppArgs.length = entry.numParams)
    (hus : us.length = entry.levelParams.length)
    (hg : ProjGuardSem env m.M φ entry us) :
    InferSemFull m.M φ d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe) := by
  intro hfr
  obtain ⟨hws, hb, hLb⟩ := hfr
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded] at hb
  have hsube : LeavesSub pe (.proj sn i pe) := fun l hl => by simpa [Expr.fvarLeaves] using hl
  have hfpe : Frame d pe := ⟨hws, hb, fun l hl => hLb l (hsube l hl)⟩
  obtain ⟨htpef, htpesub, hrowP⟩ := htpe hfpe
  obtain ⟨htef, htesub, hredT⟩ := hte htpef
  obtain ⟨hfT, hleaves⟩ := Frame.typeAt m.wf hent us hlen htef hfpe
  refine ⟨hfT, fun l hl => hsube l ((hleaves l hl).elim
    (fun h => htpesub l (htesub l h)) id), fun σ hσ => ?_⟩
  obtain ⟨hokPe, hokTpe, hmemPe⟩ := hrowP σ (hσ.of_subset hsube)
  obtain ⟨hokTe, heqTe⟩ := hredT σ (hσ.of_subset (LeavesSub.trans htpesub hsube))
    hokTpe.1 hokTpe.2.ne_pt
  exact proj_typing m hhead hent hlen hus hg σ htef.2.1 hb hokTe (heqTe ▸ hokTpe.2) hokPe
    (heqTe ▸ hmemPe)

/-- A projection at the io grade: a projection of the point is the point (`field_pt`); a
member scrutinee gets the typing clause; the scrutinee's claim is not hereditary, its type
reducing to the structure's application, which no ∀ does (`Red.rigid`). -/
theorem Infer.proj_soundIO {env : Env} (m : EnvModelS V env) {d : Nat}
    {sn : Name} {i : Nat} {pe tpe te : Expr} {us : List Level} {entry : ProjEntry}
    (htpe : InferSemIO m.M φ d pe tpe) (hte : RedSem m.M φ d tpe te)
    (hter : Red env d tpe te)
    (hhead : te.getAppFn = .const sn us)
    (hent : env.findProj? sn i = some entry)
    (hlen : te.getAppArgs.length = entry.numParams)
    (hus : us.length = entry.levelParams.length)
    (hg : ProjGuardSem env m.M φ entry us) :
    InferSemIO m.M φ d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe) := by
  intro hfr
  obtain ⟨hws, hb, hLb⟩ := hfr
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded] at hb
  have hsube : LeavesSub pe (.proj sn i pe) := fun l hl => by simpa [Expr.fvarLeaves] using hl
  have hfpe : Frame d pe := ⟨hws, hb, fun l hl => hLb l (hsube l hl)⟩
  obtain ⟨htpef, htpesub, hrowP⟩ := htpe hfpe
  obtain ⟨htef, htesub, hredT⟩ := hte htpef
  obtain ⟨hfT, hleaves⟩ := Frame.typeAt m.wf hent us hlen htef hfpe
  refine ⟨hfT, fun l hl => hsube l ((hleaves l hl).elim
    (fun h => htpesub l (htesub l h)) id), fun σ hσ hgr => ?_⟩
  have hokPe : WellDenoted m.M φ σ ρ₀ pe := by rw [WD_proj] at hgr; exact hgr.1
  rcases (hrowP σ (hσ.of_subset hsube) hokPe).1 with h | h | h
  · rw [eval_proj, h, field_pt]; exact IORelN.pt
  · obtain ⟨hokTpe, hmemPe⟩ := h
    obtain ⟨hokTe, heqTe⟩ := hredT σ (hσ.of_subset (LeavesSub.trans htpesub hsube))
      hokTpe.1 hokTpe.2.ne_pt
    obtain ⟨-, hT, hm⟩ := proj_typing m hhead hent hlen hus hg σ htef.2.1 hb hokTe
      (heqTe ▸ hokTpe.2) hokPe (heqTe ▸ hmemPe)
    exact IORelN.of_mem hT hm
  · obtain ⟨_, _, rfl⟩ := h.forallE
    exact absurd (Red.rigid hter trivial ▸ hhead)
      (IsRigid.not_const (e := .forallE _ _) trivial)

/-- A projection, at either grade. -/
theorem Infer.proj_soundG {env : Env} (m : EnvModelS V env) {g : Grade} {d : Nat}
    {sn : Name} {i : Nat} {pe tpe te : Expr} {us : List Level} {entry : ProjEntry}
    (htpe : InferSem m.M φ g d pe tpe) (hte : RedSem m.M φ d tpe te)
    (hter : g = .io → Red env d tpe te)
    (hhead : te.getAppFn = .const sn us)
    (hent : env.findProj? sn i = some entry)
    (hlen : te.getAppArgs.length = entry.numParams)
    (hus : us.length = entry.levelParams.length)
    (hg : ProjGuardSem env m.M φ entry us) :
    InferSem m.M φ g d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe) := by
  cases g with
  | full => exact Infer.proj_soundFull m htpe hte hhead hent hlen hus hg
  | io => exact Infer.proj_soundIO m htpe hte (hter rfl) hhead hent hlen hus hg

end ConLeche.Model.RulesS
