module

public import ConLeche.Model.Inductives.GenClsRhs
public import ConLeche.Model.ClaimsS
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Deep
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Model.Inductives.NestPosOut

public section

/-!
# The rule frame's terms, graded by the stored type's inference (task NOTERM, wave B, L5 Gen
bulk F11)

The value-level home of the old `GenClsFrame.lean`: an `ih` binder type of the generated rule
frame is a graded type at every fit of the frame (`genIhTy_graded`, `GenClsRhs`'s `hihTy`).
The minor premise's own grading does not reach it (a `WDOpen` reaches a domain only past
members of the earlier ones, which may be empty); the stored recursor type's INFERENCE does:

* `infer_openPis_dom` — a successful inference of a telescope infers each opened domain at its
  depth, and reduces its type to a sort;
* `sortRowAt` — an inferred domain at depth `d`, framed and with its leaves placed, is graded
  and lies in its sort (the claims);
* `eval_erasedEq` / `WD_erasedEq` — `eval` and the invariant read no annotation, so they agree
  on erasure-equal terms (the reopened stored type is the generator's pieces up to erasure,
  `open_of_erasedEq_closeTelescope`);
* `genIhTy_graded` — the stored type opened at its minor slot (inferred there, then by depth
  invariance `inferTypeCore_depth_inv` at the rule prefix), the minor domain opened at the
  rule prefix to its `ih` binder: inferred, its leaves the prefix's and the fields' openers,
  placed by the frame's fit (`FitsS_openTele_mem`) and graded by the stored type's grading
  (`wdOpen_dom_at`) and the minor domain's (its fields come first).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor
  classGenRule classGenRecTy closeTelescope ScB openPisAtFvars inferTypeCore whnf ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Erasure invariance -/

section Erase

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **`eval` reads no annotation.** -/
theorem eval_erasedEq (σ : Nat → V) :
    ∀ {a b : Expr}, Expr.ErasedEq a b → ∀ ρ : BVarIdx → V, eval M φ σ ρ a = eval M φ σ ρ b := by
  intro a
  induction a with
  | bvar i => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_app, ihf h.1 ρ, iha h.2 ρ]
  | lam ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_lam, iht h.1 ρ]
    congr 1; funext x; exact ihb h.2 _
  | forallE ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_forallE, iht h.1 ρ]
    congr 1; funext x; exact ihb h.2 _
  | letE ty v bd iht ihv ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_letE, ihv h.2.1 ρ]
    exact ihb h.2.2 _
  | proj s i e ihe =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    simp only [eval_proj, ihe h ρ]

/-- **The invariant reads no annotation.** -/
theorem WD_erasedEq (σ : Nat → V) :
    ∀ {a b : Expr}, Expr.ErasedEq a b → ∀ ρ : BVarIdx → V,
      (WellDenoted M φ σ ρ a ↔ WellDenoted M φ σ ρ b) := by
  intro a
  induction a with
  | bvar i => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_app, WD_app, ihf h.1 ρ, iha h.2 ρ, eval_erasedEq σ h.1 ρ, eval_erasedEq σ h.2 ρ]
  | lam ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_lam, WD_lam, iht h.1 ρ, eval_erasedEq σ h.1 ρ]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb h.2 _)))
  | forallE ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_forallE, WD_forallE, iht h.1 ρ, eval_erasedEq σ h.1 ρ]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl (ihb h.2 _))
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_erasedEq σ h.2 _]
  | letE ty v bd iht ihv ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_letE, WD_letE, ihv h.2.1 ρ, eval_erasedEq σ h.2.1 ρ]
    exact and_congr Iff.rfl (ihb h.2.2 _)
  | proj s i e ihe =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [WD_proj, WD_proj, ihe h ρ, eval_erasedEq σ h ρ]

theorem WDTy_erasedEq (σ : Nat → V) {a b : Expr} (h : Expr.ErasedEq a b) (ρ : BVarIdx → V) :
    WellDenotedTy M φ σ ρ a ↔ WellDenotedTy M φ σ ρ b := by
  unfold WellDenotedTy
  rw [WD_erasedEq σ h ρ, eval_erasedEq σ h ρ]

end Erase

/-- Erasure keeps the free-variable bound. -/
theorem fvarsBelow_of_erasedEq {d : Nat} :
    ∀ {a b : Expr}, Expr.ErasedEq a b → Expr.fvarsBelow d b → Expr.fvarsBelow d a := by
  intro a
  induction a with
  | bvar | sort | const | lit => intro b _ _; simp [Expr.fvarsBelow]
  | fvar i ty => intro b h hb; cases b <;> simp_all [Expr.ErasedEq, Expr.fvarsBelow]
  | app f a ihf iha =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨ihf h.1 hb.1, iha h.2 hb.2⟩
  | lam ty bd iht ihb =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨iht h.1 hb.1, ihb h.2 hb.2⟩
  | forallE ty bd iht ihb =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨iht h.1 hb.1, ihb h.2 hb.2⟩
  | letE ty v bd iht ihv ihb =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨iht h.1 hb.1, ihv h.2.1 hb.2.1, ihb h.2.2 hb.2.2⟩
  | proj s i e ihe =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ihe h.2.2 hb

/-- Every leaf of a scoped term whose top-level variables lie below `d` lies below `d`
(annotations are scoped at their own variable). -/
theorem fvarLeaves_lt_of_fvarsBelow {d : Nat} :
    ∀ {e : Expr} {D : Nat}, Expr.fvarsBelow d e → Expr.WScoped D e →
      ∀ l ∈ e.fvarLeaves, l.1 < d := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro D _ _ l hl; simp [Expr.fvarLeaves] at hl
  | fvar i ty ih =>
    intro D hb hw l hl
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    simp only [Expr.fvarsBelow] at hb
    rw [Expr.WScoped] at hw
    rcases hl with rfl | hl
    · exact hb
    · exact Nat.lt_trans (Expr.fvarLeaves_lt_of_wscoped hw.2 l hl) hb
  | app f a ihf iha =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf hb.1 hw.1 l hl
    · exact iha hb.2 hw.2 l hl
  | lam ty bd iht ihb =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht hb.1 hw.1 l hl
    · exact ihb hb.2 hw.2 l hl
  | forallE ty bd iht ihb =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht hb.1 hw.1 l hl
    · exact ihb hb.2 hw.2 l hl
  | letE ty v bd iht ihv ihb =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht hb.1 hw.1 l hl
    · exact ihv hb.2.1 hw.2.1 l hl
    · exact ihb hb.2.2 hw.2.2 l hl
  | proj s i e ihe =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves] at hl
    exact ihe hb hw l hl

/-! ## 2. Inference along an opened telescope -/

/-- **A successful inference of a telescope infers every opened domain** at its depth, its type
reducing to a sort. -/
theorem infer_openPis_dom {env : Env} :
    ∀ (n : Nat) {d : Nat} {e s : Expr} {fvs : List Expr} {o : Expr},
      openPisAtFvars n e d = some (fvs, o) →
      inferTypeCore .verified false env d e = .ok s →
      ∀ k, k < n → ∃ t u, inferTypeCore .verified false env (d + k)
          (fvs.getD k default).fvarTypeD = .ok t ∧
        whnf .verified false env (d + k) t = .ok (.sort u)
  | 0, _, _, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, d, e, s, fvs, o, hop, hinf, k, hk => by
    match e, hop with
    | .forallE ty bd, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, -⟩ := hop
        cases k with
        | zero =>
          have h := hinf
          rw [ConLeche.inferTypeCore_forallE_eq] at h
          obtain ⟨tty, htty, h⟩ := exceptBind_ok h
          obtain ⟨w0, hw0, h⟩ := exceptBind_ok h
          cases w0 with
          | sort u => exact ⟨tty, u, by simpa [Expr.fvarTypeD] using htty, by simpa using hw0⟩
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
        | succ k =>
          obtain ⟨-, -, bt₁, hbt₁, -, -⟩ := inferTypeCore_forallE_peel hinf
          obtain ⟨t, u, ht, hu⟩ := infer_openPis_dom n hop' hbt₁ k (by omega)
          refine ⟨t, u, ?_, ?_⟩
          · rw [show d + (k + 1) = d + 1 + k by omega]; simpa using ht
          · rw [show d + (k + 1) = d + 1 + k by omega]; exact hu
      · exact nomatch hop
    | .bvar _, hop | .fvar _ _, hop | .sort _, hop | .const _ _, hop | .app _ _, hop
    | .lam _ _, hop | .letE _ _ _, hop | .lit _, hop | .proj _ _ _, hop =>
      simp [openPisAtFvars] at hop

/-! ## 3. The sort row at a depth -/

/-- **An inferred type at depth `d`**, framed, its leaves placed, its inferred type reducing to
a sort: graded, a member of that sort's universe. -/
theorem sortRowAt {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} (hW : WhnfClaim env M φ) (hI : InferClaim env M φ)
    {d : Nat} {e t : Expr} {u : Level}
    (hinf : inferTypeCore .verified false env d e = .ok t)
    (hw : whnf .verified false env d t = .ok (.sort u)) (hf : Frame d e)
    {σ : Nat → V} (hσ : FvarsOk M φ σ e) :
    WellDenotedTy M φ σ ρ₀ e := by
  obtain ⟨hwd, hgt, hm⟩ := hI hinf hf σ hσ
  have hsub : ∀ l ∈ t.fvarLeaves, l ∈ e.fvarLeaves :=
    ConLeche.inferTypeCore_fvarLeaves hwf hinf hf.1
  have hft : Frame d t :=
    ⟨ConLeche.inferTypeCore_WScoped hwf hinf hf.1,
      ConLeche.inferTypeCore_looseBVars hwf hinf hf.1 hf.2.1 hf.2.2,
      fun l hl => hf.2.2 l (hsub l hl)⟩
  have heq := (hW hw hft σ (fun l hl => hσ l (hsub l hl)) hgt.1 hgt.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, IsTy_of_mem_univ hm⟩

end ConLeche.Model
