module

public import ConLeche.Model.Inductives.NestPosAccS
public import ConLeche.Model.Inductives.NestPosOut
public import ConLeche.Verify.Abstract

public section

/-!
# What a walked term's reading reads, by level (task NOTERM, L5 Cont/Pos)

The level form of the occurrence facts the positivity derivation's induction reads
(`NestPosMono.denote_noBVar_of_nestOcc`, `NestPosAcc.noBVar_not_mentNH`, `mentNH_body`).  There
a reading was a `Term` and "reads no hole position" was `NoBVar` of its de Bruijn indices; here
the reading is `evalF M φ e` (`NestPosAccS.lean`), a function of the level-indexed frame, and
`eval` reads the frame only at the levels of the free variables `e` mentions (`nestOcc [] l (l +
1)`; annotations are read by neither):

* `eval_congr_ment`: two frames agreeing at the mentioned levels read alike;
* `invOnF_of_nestOcc`: a term with no occurrence in `[lo, hi)` reads no level there, so it is
  hole-free along a relation agreeing off the holes (`constOnF_of_nestOcc`) — the Π domain's and
  a hole's arguments' readings;
* `mentPS_forallE_dom`, `mentPS_forallE_body`: the bound bookkeeping of a Π (the old
  `noBVar_not_mentNH` and `mentNH_body`): the domain reads only levels the Π's output mentions,
  the body's output's mentions are the Π's plus the bound level;
* `eval_abstract1'`: closing a binder without the annotation-consistency premise (`eval` does not
  read annotations, `eval_erasedEqP`);
* the output's leaf bookkeeping (`OutMentS`), syntactic, copied from `NestPosAcc.lean`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name NestCtx NestHole ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Mentioned levels -/

/-- **`eval` reads the frame only at the mentioned levels.** -/
theorem eval_congr_ment {M : Name → List Nat → V} {φ : Name → Nat} {σ σ' : Nat → V} :
    ∀ (e : Expr) (ρ : Nat → V), (∀ l, e.nestOcc [] l (l + 1) = true → σ l = σ' l) →
      eval M φ σ ρ e = eval M φ σ' ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro ρ _; rfl
  | lit l => intro ρ _; cases l <;> rfl
  | fvar l ty =>
    intro ρ h
    exact h l (by simp [Expr.nestOcc])
  | app f a ihf iha =>
    intro ρ h
    simp only [eval_app]
    rw [ihf ρ fun l hl => h l (by simp [Expr.nestOcc, hl]),
      iha ρ fun l hl => h l (by simp [Expr.nestOcc, hl])]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [eval_lam]
    rw [iht ρ fun l hl => h l (by simp [Expr.nestOcc, hl])]
    congr 1
    funext x
    exact ihb _ fun l hl => h l (by simp [Expr.nestOcc, hl])
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [eval_forallE]
    rw [iht ρ fun l hl => h l (by simp [Expr.nestOcc, hl])]
    congr 1
    funext x
    exact ihb _ fun l hl => h l (by simp [Expr.nestOcc, hl])
  | letE t v b iht ihv ihb =>
    intro ρ h
    simp only [eval_letE]
    rw [ihv ρ fun l hl => h l (by simp [Expr.nestOcc, hl])]
    exact ihb _ fun l hl => h l (by simp [Expr.nestOcc, hl])
  | proj s i e ih =>
    intro ρ h
    simp only [eval_proj]
    rw [ih ρ fun l hl => h l (by simp [Expr.nestOcc, hl])]

/-- **A mentioned level in a range is an occurrence there.** -/
theorem nestOcc_of_ment {names : List Name} {lo hi l : Nat} (hlo : lo ≤ l) (hhi : l < hi) :
    ∀ e : Expr, e.nestOcc [] l (l + 1) = true → e.nestOcc names lo hi = true := by
  intro e
  induction e with
  | bvar | sort | lit => intro h; simp [Expr.nestOcc] at h
  | const => intro h; simp [Expr.nestOcc] at h
  | fvar i ty =>
    intro h
    simp only [Expr.nestOcc, decide_eq_true_eq] at h ⊢
    omega
  | app f a ihf iha =>
    intro h; simp only [Expr.nestOcc, Bool.or_eq_true] at h ⊢
    exact h.imp ihf iha
  | lam t b iht ihb =>
    intro h; simp only [Expr.nestOcc, Bool.or_eq_true] at h ⊢
    exact h.imp iht ihb
  | forallE t b iht ihb =>
    intro h; simp only [Expr.nestOcc, Bool.or_eq_true] at h ⊢
    exact h.imp iht ihb
  | letE t v b iht ihv ihb =>
    intro h; simp only [Expr.nestOcc, Bool.or_eq_true] at h ⊢
    exact h.imp (fun h => h.imp iht ihv) ihb
  | proj s i e ih =>
    intro h; simp only [Expr.nestOcc] at h ⊢
    exact ih h

/-- **A term with no occurrence in `[lo, hi)` reads no level there.** -/
theorem invOnF_of_nestOcc {M : Name → List Nat → V} {φ : Name → Nat} {names : List Name}
    {lo hi : Nat} {e : Expr} (h : e.nestOcc names lo hi = false) :
    InvOnF (fun l => ¬ (lo ≤ l ∧ l < hi)) (evalF M φ e) := by
  intro σ σ' hag
  refine eval_congr_ment e ρ₀ fun l hl => hag l fun ⟨h1, h2⟩ => ?_
  rw [nestOcc_of_ment h1 h2 e hl] at h
  exact Bool.noConfusion h

/-- **A hole-free term is hole-free along a relation agreeing off the holes.** -/
theorem constOnF_of_nestOcc {M : Name → List Nat → V} {φ : Name → Nat} {names : List Name}
    {lo hi : Nat} {R : FrameRelS V} (hR : R.AgreesOff (fun l => lo ≤ l ∧ l < hi)) {e : Expr}
    (h : e.nestOcc names lo hi = false) : ConstOnF R (evalF M φ e) :=
  ConstOnF.of_invOnF hR (invOnF_of_nestOcc h)

/-! ## The Π bound's bookkeeping -/

/-- **The domain of a Π reads only levels its output mentions** (no hole: the domain is
hole-free), the old `noBVar_not_mentNH`. -/
theorem invOnF_forallE_dom {M : Name → List Nat → V} {φ : Name → Nat} {names : List Name}
    {lo hi : Nat} {a nb : Expr} (ha : a.nestOcc names lo hi = false) :
    InvOnF (MentPS lo hi (.forallE a nb)) (evalF M φ a) := by
  intro σ σ' hag
  refine eval_congr_ment a ρ₀ fun l hl => hag l (Or.inl ⟨?_, fun ⟨h1, h2⟩ => ?_⟩)
  · simp [Expr.nestOcc, hl]
  · rw [nestOcc_of_ment h1 h2 a hl] at ha
    exact Bool.noConfusion ha

/-- **The body's output, one level down, mentions the Π's plus the bound level** (the old
`mentNH_body`/`mentP_body`). -/
theorem mentPS_forallE_body {lo hi dep : Nat} {a nb : Expr} :
    ∀ l, MentPS lo hi nb l → l = dep ∨ MentPS lo hi (.forallE a (nb.abstract1 dep)) l := by
  intro l hl
  by_cases hld : l = dep
  · exact Or.inl hld
  refine Or.inr ?_
  rcases hl with ⟨hm, hh⟩ | hp
  · refine Or.inl ⟨?_, hh⟩
    simp only [Expr.nestOcc, Bool.or_eq_true]
    refine Or.inr ?_
    rw [nestOcc_abstract1 (by omega) nb 0]
    exact hm
  · exact Or.inr hp

/-! ## Closing a binder, annotations erased -/

/-- `eval` ignores what erasure ignores. -/
theorem eval_erasedEqP {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (a b : Expr) (ρ : Nat → V), Expr.ErasedEq a b → eval M φ σ ρ a = eval M φ σ ρ b := by
  intro a
  induction a with
  | bvar i => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_app]; rw [ihf _ ρ h.1, iha _ ρ h.2]
  | lam t c iht ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_lam]; rw [iht _ ρ h.1]
    congr 1; funext x; exact ihc _ _ h.2
  | forallE t c iht ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_forallE]; rw [iht _ ρ h.1]
    congr 1; funext x; exact ihc _ _ h.2
  | letE t v c iht ihv ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_letE]; rw [ihv _ ρ h.2.1]; exact ihc _ _ h.2.2
  | proj s i e ih =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    simp only [eval_proj]; rw [ih _ ρ h]

/-- **Closing a binder** with no annotation premise: `eval` does not read annotations. -/
theorem eval_abstract1' {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {d : Nat}
    {e : Expr} (hb : e.looseBVarsBounded 0 = true) (hw : Expr.WScoped (d + 1) e) (x : V)
    (ρ : Nat → V) :
    eval M φ σ (push x ρ) (e.abstract1 d) = eval M φ (setF σ d x) ρ e := by
  rw [← eval_open (ty := .sort .zero) (ConLeche.WScoped.abstract1 0 hw).fvarsBelow x ρ]
  exact eval_erasedEqP _ _ ρ (erasedEq_abstract1_instantiate1 e 0 hb)

/-- The grading ignores what erasure ignores. -/
theorem WD_erasedEqP {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (a b : Expr) (ρ : Nat → V), Expr.ErasedEq a b →
      (WellDenoted M φ σ ρ a ↔ WellDenoted M φ σ ρ b) := by
  intro a
  induction a with
  | bvar i => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_app, WD_app, ihf _ ρ h.1, iha _ ρ h.2, eval_erasedEqP _ _ ρ h.1,
      eval_erasedEqP _ _ ρ h.2]
  | lam t c iht ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_lam, WD_lam, iht _ ρ h.1, eval_erasedEqP _ _ ρ h.1]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => ihc _ _ h.2
  | forallE t c iht ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_forallE, WD_forallE, iht _ ρ h.1, eval_erasedEqP _ _ ρ h.1]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr
      (forall_congr' fun x => imp_congr_right fun _ => ihc _ _ h.2)
      (forall_congr' fun x => imp_congr_right fun _ => ?_)
    rw [eval_erasedEqP _ _ _ h.2]
  | letE t v c iht ihv ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_letE, WD_letE, ihv _ ρ h.2.1, eval_erasedEqP _ _ ρ h.2.1]
    exact and_congr_right fun _ => ihc _ _ h.2.2
  | proj s i e ih =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [WD_proj, WD_proj, ih _ ρ h, eval_erasedEqP _ _ ρ h]

/-- **Closing a binder**, for the grading, with no annotation premise. -/
theorem WD_abstract1' {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {d : Nat}
    {e : Expr} (hb : e.looseBVarsBounded 0 = true) (hw : Expr.WScoped (d + 1) e) (x : V)
    (ρ : Nat → V) :
    WellDenoted M φ σ (push x ρ) (e.abstract1 d) ↔ WellDenoted M φ (setF σ d x) ρ e := by
  rw [← WD_open (ty := .sort .zero) (ConLeche.WScoped.abstract1 0 hw).fvarsBelow x ρ]
  exact WD_erasedEqP _ _ ρ (erasedEq_abstract1_instantiate1 e 0 hb)

/-! ## The output's leaves (syntactic) -/

/-- No leaf at `q`: no occurrence in `[q, q + 1)`. -/
theorem nestOcc_nil_of_leaves' {q : Nat} :
    ∀ (e : Expr), (∀ z ∈ e.fvarLeaves, z.1 ≠ q) → e.nestOcc [] q (q + 1) = false := by
  intro e
  induction e with
  | bvar _ => intro _; rfl
  | sort _ => intro _; rfl
  | lit _ => intro _; rfl
  | const n _ => intro _; simp [Expr.nestOcc]
  | fvar i ty _ =>
    intro h
    have := h (i, ty) (by simp [Expr.fvarLeaves])
    simp only [Expr.nestOcc, decide_eq_false_iff_not]
    omega
  | app f a ihf iha =>
    intro h
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨ihf fun z hz => h z (by simp [Expr.fvarLeaves, hz]),
      iha fun z hz => h z (by simp [Expr.fvarLeaves, hz])⟩
  | lam ty b iht ihb =>
    intro h
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht fun z hz => h z (by simp [Expr.fvarLeaves, hz]),
      ihb fun z hz => h z (by simp [Expr.fvarLeaves, hz])⟩
  | forallE ty b iht ihb =>
    intro h
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht fun z hz => h z (by simp [Expr.fvarLeaves, hz]),
      ihb fun z hz => h z (by simp [Expr.fvarLeaves, hz])⟩
  | letE t v b iht ihv ihb =>
    intro h
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨iht fun z hz => h z (by simp [Expr.fvarLeaves, hz]),
      ihv fun z hz => h z (by simp [Expr.fvarLeaves, hz])⟩,
      ihb fun z hz => h z (by simp [Expr.fvarLeaves, hz])⟩
  | proj _ _ e ihe =>
    intro h
    simp only [Expr.nestOcc]
    exact ihe fun z hz => h z (by simp [Expr.fvarLeaves, hz])

/-- An occurrence in `[q, q + 1)` is a leaf at `q`. -/
theorem leaf_of_nestOcc' {q : Nat} {e : Expr} (h : e.nestOcc [] q (q + 1) = true) :
    ∃ l ∈ e.fvarLeaves, l.1 = q := by
  refine Classical.byContradiction fun hn => ?_
  rw [nestOcc_nil_of_leaves' e fun z hz hq => hn ⟨z, hz, hq⟩] at h
  exact Bool.false_ne_true h

/-- **The output mentions only the input's leaves** (below the depth). -/
@[expose] def OutMentS (dep : Nat) (e nf : Expr) : Prop :=
  ∀ q, q < dep → nf.nestOcc [] q (q + 1) = true → ∃ l ∈ e.fvarLeaves, l.1 = q

theorem outMentS_self (dep : Nat) (e : Expr) : OutMentS dep e e :=
  fun _ _ h => leaf_of_nestOcc' h

theorem OutMentS.trans {dep : Nat} {e w nf : Expr} (h : OutMentS dep w nf)
    (hsub : LeavesSub w e) : OutMentS dep e nf := by
  intro q hq ho
  obtain ⟨l, hl, rfl⟩ := h q hq ho
  exact ⟨l, hsub l hl, rfl⟩

/-- **A Π's output mentions only its input's leaves**, from its body's one level down. -/
theorem OutMentS.forallE {dep : Nat} {a b nb : Expr}
    (hb : OutMentS (dep + 1) (b.instantiate1 (.fvar dep a)) nb) :
    OutMentS dep (.forallE a b) (.forallE a (nb.abstract1 dep)) := by
  intro q hq ho
  simp only [ConLeche.Expr.nestOcc, Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · obtain ⟨l, hl, rfl⟩ := leaf_of_nestOcc' ho
    exact ⟨l, by simp [Expr.fvarLeaves, hl], rfl⟩
  · rw [nestOcc_abstract1 (by omega) nb 0] at ho
    obtain ⟨l, hl, hlq⟩ := hb q (by omega) ho
    rcases ConLeche.Expr.fvarLeaves_instantiate1 b 0 hl with hl' | hl'
    · exact ⟨l, by simp [Expr.fvarLeaves, hl'], hlq⟩
    · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · simp at hlq; omega
      · exact ⟨l, by simp [Expr.fvarLeaves, hl'], hlq⟩

end ConLeche.Model
