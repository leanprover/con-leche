module

public import ConLeche.Model.Rules.Motive
import ConLeche.Model.Rules.OpenKit
import ConLeche.Verify.Abstract

public section

/-!
# The soundness of recursor η (task #632)

The η-expansion of a partially applied recursor, ι-reduced (official's
`eta_expand_iota_reduce_recursor`, lean4#15374), at the conditional motive.

* **The expansion is the side** (`RecEtaTele`): along a ∀ the result is `λ dom. e`, `e` the
  expansion of the side applied to the fresh variable, abstracted back over it; at every value
  `x` of the domain `e` has the application's value (`setF σ d x`, `eval_open`), so the
  abstraction is the abstraction of the side's applications, which is the side (`lamV_eta`).
  At the full application the result is the reduct, a member of a type the comparison makes
  the application's: both are the point or neither (`IsTy.eq_of_ne_pt`), and where neither is,
  the reduction equates them.
* **The rule** (`DefEq.recEta`): a neutral side that is not the point is a member of its
  io-inferred type, so it is its expansion, which is not the point either, and the comparison
  with the other side equates them.
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name push ρ₀)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- The full application: the reduct, typed in the application's type. -/
theorem RecEtaTele.done_sound {d : Nat} {f T e te : Expr}
    (hr : RedSem M φ d f e) (hi : InferSemFull M φ d e te) (hd : DefEqSem M φ d te T) :
    RecEtaTeleSem M φ d f T e := by
  intro hff hfT
  obtain ⟨hfe, hsube, hY⟩ := hr hff
  obtain ⟨hfte, hsubte, hZ⟩ := hi hfe
  refine ⟨hfe, fun l hl => Or.inl (hsube l hl), fun σ hσf hσT hwf hokT hm => ?_⟩
  have hσe : FvarsOk M φ σ e := hσf.of_subset hsube
  obtain ⟨hwe, hokte, hme⟩ := hZ σ hσe
  have heq : eval M φ σ ρ₀ te = eval M φ σ ρ₀ T :=
    hd hfte hfT σ (hσe.of_subset hsubte) hσT hokte.1 hokT.1 hokte.2.ne_pt hokT.2.ne_pt
  exact ⟨hwe, IsTy.eq_of_ne_pt hokT.2 (heq ▸ hme) hm fun _ hnf => (hY σ hσf hwf hnf).2.symm⟩

/-- One binder: the abstraction of the opened expansion, which at every value of the variable
is the side's application. -/
theorem RecEtaTele.step_sound {d : Nat} {f T dom body e : Expr}
    (hr : RedSem M φ d T (.forallE dom body))
    (ih : RecEtaTeleSem M φ (d + 1) (.app f (.fvar d dom))
      (body.instantiate1 (.fvar d dom)) e) :
    RecEtaTeleSem M φ d f T (.lam dom (e.abstract1 d)) := by
  intro hff hfT
  obtain ⟨hfW, hsubW, hY⟩ := hr hfT
  obtain ⟨hfd, hwB, hbB, hLB, hsd, hsB⟩ := Frame.binder (Or.inr rfl) hfW
  have hfapp : Frame (d + 1) (.app f (.fvar d dom)) := by
    refine ⟨?_, by simp [Expr.looseBVarsBounded, hff.2.1], fun l hl => ?_⟩
    · simp only [Expr.WScoped]
      exact ⟨Expr.WScoped.mono (by omega) hff.1, by omega, Expr.WScoped.mono (by omega) hfd.1⟩
    · rw [ConLeche.Expr.fvarLeaves] at hl
      rcases List.mem_append.mp hl with h2 | h2
      · exact hff.2.2 l h2
      · rw [ConLeche.Expr.fvarLeaves] at h2
        rcases List.mem_cons.mp h2 with rfl | h3
        · exact hfd.2.1
        · exact hfd.2.2 l h3
  obtain ⟨hfe, hsube, hE⟩ := ih hfapp (Frame.open hfd hwB hbB hLB)
  -- the leaves of the opened side and type: at level `d` only the new variable
  have hleaf : Expr.LeafCond d dom e := by
    intro l hl hd
    rcases hsube l hl with h2 | h2
    · simp only [Expr.fvarLeaves, List.mem_append, List.mem_cons] at h2
      rcases h2 with h3 | rfl | h3
      · exact absurd hd (by have := ConLeche.Expr.fvarLeaves_lt_of_wscoped hff.1 l h3; omega)
      · rfl
      · exact absurd hd (by have := ConLeche.Expr.fvarLeaves_lt_of_wscoped hfd.1 l h3; omega)
    · rcases ConLeche.Expr.fvarLeaves_instantiate1 body 0 h2 with h3 | h3
      · exact absurd hd (by have := ConLeche.Expr.fvarLeaves_lt_of_wscoped hwB l h3; omega)
      · simp only [Expr.fvarLeaves, List.mem_cons] at h3
        rcases h3 with rfl | h4
        · rfl
        · exact absurd hd (by have := ConLeche.Expr.fvarLeaves_lt_of_wscoped hfd.1 l h4; omega)
  have hround : (e.abstract1 d).instantiate1 (.fvar d dom) = e :=
    ConLeche.abstract1_instantiate1 e 0 (Expr.fvarConsistent_of_leafCond e hleaf) hfe.2.1
  -- every leaf of the result is the side's or its type's
  have hsubL : ∀ l ∈ (Expr.lam dom (e.abstract1 d)).fvarLeaves,
      l ∈ f.fvarLeaves ∨ l ∈ T.fvarLeaves := by
    intro l hl
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with h2 | h2
    · exact Or.inr (hsubW l (hsd l h2))
    · obtain ⟨hle, hne⟩ := ConLeche.Expr.fvarLeaves_abstract1_ne e 0 hfe.1 l h2
      rcases hsube l hle with h3 | h3
      · simp only [Expr.fvarLeaves, List.mem_append, List.mem_cons] at h3
        rcases h3 with h4 | rfl | h4
        · exact Or.inl h4
        · exact absurd rfl hne
        · exact Or.inr (hsubW l (hsd l h4))
      · rcases ConLeche.Expr.fvarLeaves_instantiate1 body 0 h3 with h4 | h4
        · exact Or.inr (hsubW l (hsB l h4))
        · simp only [Expr.fvarLeaves, List.mem_cons] at h4
          rcases h4 with rfl | h5
          · exact absurd rfl hne
          · exact Or.inr (hsubW l (hsd l h5))
  have hwabs : Expr.WScoped d (e.abstract1 d) := ConLeche.WScoped.abstract1 0 hfe.1
  have hframe : Frame d (.lam dom (e.abstract1 d)) := by
    refine ⟨?_, ?_, fun l hl => ?_⟩
    · simp only [Expr.WScoped]
      exact ⟨hfd.1, hwabs⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hfd.2.1, ConLeche.looseBVarsBounded_abstract1 e 0 hfe.2.1⟩
    · rcases hsubL l hl with h2 | h2
      · exact hff.2.2 l h2
      · exact hfT.2.2 l h2
  refine ⟨hframe, hsubL, fun σ hσf hσT hwf hokT hm => ?_⟩
  obtain ⟨hokW, heqW⟩ := hY σ hσT hokT.1 hokT.2.ne_pt
  rw [WD_forallE] at hokW
  obtain ⟨hwd, hId, hwBv, hIB⟩ := hokW
  have hT : WellDenotedTy M φ σ ρ₀ dom := ⟨hwd, hId⟩
  have hσW := hσT.of_subset hsubW
  have hmem : eval M φ σ ρ₀ f ∈ˢ piV (eval M φ σ ρ₀ dom)
      (fun x => eval M φ σ (push x ρ₀) body) := by
    rw [heqW, eval_forallE] at hm; exact hm
  have hbff : Expr.fvarsBelow d f := hff.1.fvarsBelow
  -- at every value of the domain, the result's body is the side's application
  have hrow : ∀ x, x ∈ˢ eval M φ σ ρ₀ dom →
      WellDenoted M φ σ (push x ρ₀) (e.abstract1 d) ∧
        eval M φ σ (push x ρ₀) (e.abstract1 d) = SetTheory.app (eval M φ σ ρ₀ f) x := by
    intro x hx
    have hag : ∀ l, l < d → setF σ d x l = σ l := fun l hl => setF_lt x hl
    have hσapp : FvarsOk M φ (setF σ d x) (.app f (.fvar d dom)) := by
      intro l hl
      rw [ConLeche.Expr.fvarLeaves] at hl
      rcases List.mem_append.mp hl with h2 | h2
      · exact FvarsOk.congr_below hag hff.1 hσf l h2
      · rw [ConLeche.Expr.fvarLeaves] at h2
        rcases List.mem_cons.mp h2 with rfl | h3
        · refine ⟨?_, ?_, ?_⟩
          · show setF σ d x d ∈ˢ _
            rw [setF_same, eval_congr_σ hag _ hfd.1.fvarsBelow]; exact hx
          · exact (WD_congr_σ hag _ hfd.1.fvarsBelow).mpr hwd
          · rw [eval_congr_σ hag _ hfd.1.fvarsBelow]; exact hId
        · exact FvarsOk.congr_below hag hfd.1 (hσW.of_subset hsd) l h3
    have hσB := FvarsOk.open (hσW.of_subset hsd) (hσW.of_subset hsB) hfd.1 hwB hx hT
    have hevapp : eval M φ (setF σ d x) ρ₀ (.app f (.fvar d dom)) =
        SetTheory.app (eval M φ σ ρ₀ f) x := by
      rw [eval_app, eval_fvar, setF_same, eval_congr_σ hag _ hbff]
    have hwapp : WellDenoted M φ (setF σ d x) ρ₀ (.app f (.fvar d dom)) := by
      rw [WD_app]
      refine ⟨(WD_congr_σ hag _ hbff).mpr hwf, by simp, ?_⟩
      rw [eval_fvar, setF_same, eval_congr_σ hag _ hbff]
      exact appliesTo_of_mem_piV hmem hId hx
    have hokB : WellDenotedTy M φ (setF σ d x) ρ₀ (body.instantiate1 (.fvar d dom)) :=
      ⟨(WD_open hwB.fvarsBelow x ρ₀).mpr (hwBv x hx),
        by rw [eval_open hwB.fvarsBelow]; exact hIB x hx⟩
    have hmB : eval M φ (setF σ d x) ρ₀ (.app f (.fvar d dom)) ∈ˢ
        eval M φ (setF σ d x) ρ₀ (body.instantiate1 (.fvar d dom)) := by
      rw [hevapp, eval_open hwB.fvarsBelow]
      exact app_mem_piV hmem hx
    obtain ⟨hwe, hee⟩ := hE (setF σ d x) hσapp hσB hwapp hokB hmB
    rw [← hround] at hwe hee
    exact ⟨(WD_open hwabs.fvarsBelow x ρ₀).mp hwe, by rw [← eval_open hwabs.fvarsBelow, hee, hevapp]⟩
  refine ⟨?_, ?_⟩
  · rw [WD_lam]
    exact ⟨hwd, hId, fun x hx => (hrow x hx).1⟩
  · rw [eval_lam, lamV_congr (fun x hx => (hrow x hx).2)]
    exact lamV_eta hmem fun x hx => hIB x hx

/-- **Recursor η**: a neutral side that is not the point is a member of its io-inferred type,
hence its expansion, which the comparison equates with the other side. -/
theorem DefEq.recEta_sound {d : Nat} {a b tb lam : Expr}
    (hneu : b.ioNeutral = true) (htb : InferSemIO M φ d b tb)
    (hx : RecEtaTeleSem M φ d b tb lam) (hd : DefEqSem M φ d a lam) :
    DefEqSem M φ d a b := by
  intro hfa hfb σ hσa hσb hwa hwb hna hnb
  obtain ⟨hftb, hsubtb, hX⟩ := htb hfb
  obtain ⟨hokTb, hmemB⟩ : IOMem M φ σ ρ₀ tb (eval M φ σ ρ₀ b) := by
    rcases (hX σ hσb hwb).2 hneu with h | h
    · exact absurd h hnb
    · exact h
  obtain ⟨hfl, hsubl, hL⟩ := hx hfb hftb
  have hσtb := hσb.of_subset hsubtb
  have hσl : FvarsOk M φ σ lam := fun l hl => (hsubl l hl).elim (hσb l) (hσtb l)
  obtain ⟨hwl, heql⟩ := hL σ hσb hσtb hwb hokTb hmemB
  rw [hd hfa hfl σ hσa hσl hwa hwl hna (heql ▸ hnb), heql]

end ConLeche.Model.Rules
