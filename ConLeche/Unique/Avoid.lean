module

public import ConLeche.Semantics.EvalClose
public import ConLeche.Kernel.Inductives.GenRec

public section

/-!
# Terms that skip a range of free variables (task #643)

The generated recursor's prefix is the parameters `0 ..< nP`, then the motive and minor slots
`nP ..< pre.length`; a constructor's fields are opened past it.  What the presentation reads of
a constructor (field telescope, result indices, `ih` data) mentions the parameters and the
fields, never a slot.  `Avoid lo hi e`: no reachable `fvar` of `e` lies in `[lo, hi)`
(annotations not descended into, as `fvarsBelow`).  Its laws: implied by `fvarsBelow lo`,
kept by `instantiate1`, `getAppArgs`, `mkAppN`, by opening a telescope past `hi`
(`openPisAtFvars`), by `targetPiDomsWith` and `ihParts`; and `eval` reads such a term alike at
two valuations that agree off the range (`eval_congr_avoid`, `openTele_congr_avoid`).
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel
open ConLeche (Expr Name)

/-- No reachable `fvar` index in `[lo, hi)`. -/
@[expose] def Avoid (lo hi : Nat) : Expr → Prop
  | .bvar _ | .sort _ | .const .. | .lit _ => True
  | .fvar idx _ => idx < lo ∨ hi ≤ idx
  | .app f a => Avoid lo hi f ∧ Avoid lo hi a
  | .lam ty body | .forallE ty body => Avoid lo hi ty ∧ Avoid lo hi body
  | .letE ty val body => Avoid lo hi ty ∧ Avoid lo hi val ∧ Avoid lo hi body
  | .proj _ _ e => Avoid lo hi e

/-- An opened variable that skips the range, and whose binder does. -/
@[expose] def AvoidF (lo hi : Nat) (x : Expr) : Prop :=
  Avoid lo hi x ∧ Avoid lo hi x.fvarTypeD

namespace Avoid

variable {lo hi : Nat}

theorem of_fvarsBelow : ∀ {e : Expr}, e.fvarsBelow lo → Avoid lo hi e := by
  intro e
  induction e <;> simp_all [Expr.fvarsBelow, Avoid]

theorem instantiate1 {v : Expr} (hv : Avoid lo hi v) :
    ∀ {e : Expr} (k : Nat), Avoid lo hi e → Avoid lo hi (e.instantiate1 v k) := by
  intro e
  induction e <;> intro k he <;> simp_all [Expr.instantiate1, Avoid]
  case bvar i =>
    split
    · exact hv
    · split <;> simp [Avoid]

theorem getAppArgs : ∀ (e : Expr), Avoid lo hi e → ∀ a ∈ e.getAppArgs, Avoid lo hi a
  | .app f a, h, b, hb => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact getAppArgs f h.1 b hb
    · exact h.2
  | .bvar _, _, _, hb | .fvar _ _, _, _, hb | .sort _, _, _, hb | .const _ _, _, _, hb
  | .lam _ _, _, _, hb | .forallE _ _, _, _, hb | .letE _ _ _, _, _, hb | .lit _, _, _, hb
  | .proj _ _ _, _, _, hb => by simp [Expr.getAppArgs] at hb

theorem mkAppN : ∀ (as : List Expr) (f : Expr), Avoid lo hi f → (∀ a ∈ as, Avoid lo hi a) →
    Avoid lo hi (Expr.mkAppN f as)
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => mkAppN as (.app f a) ⟨hf, ha a List.mem_cons_self⟩
      fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-- **Opening a telescope past the range** keeps it skipped: the opened variables (and their
binders) and the body. -/
theorem openPisAtFvars : ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {body : Expr},
    ConLeche.openPisAtFvars n e d = some (fvs, body) → hi ≤ d → Avoid lo hi e →
      (∀ x ∈ fvs, AvoidF lo hi x) ∧ Avoid lo hi body
  | 0, e, d, fvs, body, h, _, he => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, he⟩
  | n + 1, .forallE dom b, d, fvs, body, h, hd, he => by
    simp only [ConLeche.openPisAtFvars] at h
    cases hrec : ConLeche.openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some p =>
      obtain ⟨fvs', e⟩ := p
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv : Avoid lo hi (.fvar d dom) := Or.inr hd
      obtain ⟨h1, h2⟩ := openPisAtFvars n hrec (by omega) (instantiate1 hv 0 he.2)
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hv, he.1⟩
      · exact h1 x hx
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by simp [ConLeche.openPisAtFvars] at h

theorem targetPiDomsWith : ∀ {xs : List Expr} {e : Expr} {ws : List Expr},
    ConLeche.targetPiDomsWith xs e = some ws → (∀ x ∈ xs, Avoid lo hi x) → Avoid lo hi e →
      ∀ w ∈ ws, Avoid lo hi w
  | [], _, ws, h, _, _ => by
    simp only [ConLeche.targetPiDomsWith, Option.some.injEq] at h; subst h; simp
  | x :: xs, .forallE d b, ws, h, hx, he => by
    simp only [ConLeche.targetPiDomsWith] at h
    cases hr : ConLeche.targetPiDomsWith xs (b.instantiate1 x) with
    | none => rw [hr] at h; exact nomatch h
    | some ws' =>
      rw [hr] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      subst h
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact he.1
      · exact targetPiDomsWith hr (fun y hy => hx y (List.mem_cons_of_mem _ hy))
          (instantiate1 (hx x List.mem_cons_self) 0 he.2) w hw
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _ _, _, h, _, _
  | _ :: _, .sort _, _, h, _, _ | _ :: _, .const _ _, _, h, _, _
  | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _, _, h, _, _
  | _ :: _, .letE _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _
  | _ :: _, .proj _ _ _, _, h, _, _ => by simp [ConLeche.targetPiDomsWith] at h

theorem ihParts {g : ConLeche.ClassGen} {t tele : Nat} {w : Expr} {d : Nat}
    {bs idx : List Expr} (h : g.ihParts t tele w d = some (bs, idx)) (hd : hi ≤ d)
    (hw : Avoid lo hi w) : (∀ x ∈ bs, AvoidF lo hi x) ∧ ∀ a ∈ idx, Avoid lo hi a := by
  unfold ConLeche.ClassGen.ihParts at h
  cases ho : ConLeche.openPisAtFvars tele w d with
  | none => rw [ho] at h; exact nomatch h
  | some p =>
    obtain ⟨xs, leaf⟩ := p
    rw [ho] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := openPisAtFvars tele ho hd hw
    exact ⟨h1, fun a ha => getAppArgs leaf h2 a (List.mem_of_mem_drop ha)⟩

end Avoid

/-! ## Reading a skipping term -/

section Eval

variable {V : Type _} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- Two valuations that agree off `[lo, hi)`. -/
@[expose] def AgreeOff (lo hi : Nat) (σ σ' : Nat → V) : Prop :=
  ∀ l, (l < lo ∨ hi ≤ l) → σ l = σ' l

omit [SetTheory V] in
theorem AgreeOff.set1 {lo hi : Nat} {σ σ' : Nat → V} (h : AgreeOff lo hi σ σ') (i : Nat)
    (x : V) : AgreeOff lo hi (ConLeche.Sem.setF σ i x) (ConLeche.Sem.setF σ' i x) := by
  intro l hl
  unfold ConLeche.Sem.setF
  split
  · rfl
  · exact h l hl

omit [SetTheory V] in
theorem AgreeOff.setMany {lo hi : Nat} {σ σ' : Nat → V} (h : AgreeOff lo hi σ σ') :
    ∀ (i : Nat) (as : List V), AgreeOff lo hi (ConLeche.Sem.setFs σ i as)
      (ConLeche.Sem.setFs σ' i as)
  | _, [] => h
  | i, a :: as => by
    simp only [setFs_cons]
    exact AgreeOff.setMany (h.set1 i a) (i + 1) as

theorem eval_congr_avoid {lo hi : Nat} {σ σ' : Nat → V} (hσ : AgreeOff lo hi σ σ') :
    ∀ {e : Expr} (ρ : ConLeche.BVarIdx → V), Avoid lo hi e →
      eval M φ σ ρ e = eval M φ σ' ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro ρ _; rfl
  | lit l => intro ρ _; cases l <;> rfl
  | fvar l ty => intro ρ h; exact hσ l h
  | app f a ihf iha => intro ρ h; simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h; simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb => intro ρ h; simp only [eval_letE, ihv ρ h.2.1]; exact ihb _ h.2.2
  | proj s i e ih => intro ρ h; simp only [eval_proj, ih ρ h]

/-- **An opened telescope whose binders skip the range** reads alike at two valuations that
agree off it, when opened past it. -/
theorem openTele_congr_avoid {lo hi : Nat} (ρ : ConLeche.BVarIdx → V) :
    ∀ (bs : List Expr) {σ σ' : Nat → V} {i : Nat}, AgreeOff lo hi σ σ' → hi ≤ i →
      (∀ b ∈ bs, Avoid lo hi b) → openTele M φ ρ σ i bs = openTele M φ ρ σ' i bs
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, σ, σ', i, hσ, hi', hb => by
    simp only [openTele]
    rw [eval_congr_avoid hσ ρ (hb b List.mem_cons_self)]
    congr 1; funext x
    exact openTele_congr_avoid ρ bs (hσ.set1 i x) (by omega)
      fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')

end Eval

end ConLeche.Unique
