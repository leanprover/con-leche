module

public import ConLeche.Model.RulesS.Inputs
import ConLeche.Verify.InferLemmas

public section

/-!
# The rule tier's small kit over `eval` (task NOTERM, wave B)

What the old `Model/Rules/RedSoundKit.lean` kept that is not reading plumbing: the spine's
frames, a stored (closed, free-variable-free) term's frame and placement, the literal
readings, and the argument of an application that is not the point.
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level BVarIdx push ρ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- The spine's arguments' frames and leaf inclusions. -/
theorem Frame.spine {d : Nat} {a : Expr} (hf : Frame d a) :
    ∀ x ∈ a.getAppArgs, Frame d x ∧ LeavesSub x a := fun x hx =>
  ⟨⟨hf.1.getAppArgs x hx, ConLeche.looseBVarsBounded_getAppArgs hf.2.1 x hx,
      fun l hl => hf.2.2 l (ConLeche.fvarLeaves_getAppArgs hx l hl)⟩,
    fun l hl => ConLeche.fvarLeaves_getAppArgs hx l hl⟩

/-- A term with no leaf is placed at every valuation. -/
theorem FvarsOk.of_nil {σ : Nat → V} {e : Expr} (h : e.fvarLeaves = []) : FvarsOk M φ σ e :=
  fun l hl => by rw [h] at hl; exact nomatch hl

/-- A free-variable-free closed term: framed at every depth, a subterm of everything, placed
at every valuation. -/
theorem frame_closed {d : Nat} {e : Expr} {σ : Nat → V} (hnf : e.hasFvar = false)
    (hb : e.looseBVarsBounded 0 = true) :
    Frame d e ∧ (∀ x : Expr, LeavesSub e x) ∧ FvarsOk M φ σ e := by
  have h := ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnf
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) h (ConLeche.Expr.WScoped.of_not_hasFvar hnf) hb
  exact ⟨hfr, hsub, FvarsOk.of_nil h⟩

/-- A stored constant's instantiated type is free-variable-free and closed. -/
theorem storedType_closed {env : Env} (hwf : ConLeche.EnvWF env) {n : Name}
    {ci : ConLeche.ConstantInfo} (hf : env.find? n = some ci) (us : List Level) :
    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us).hasFvar
        = false ∧
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
        us).looseBVarsBounded 0 = true := by
  obtain ⟨htc, -, -, htb, -⟩ := hwf.consts _ (ConLeche.Env.find?_mem hf)
  exact ⟨by rw [ConLeche.Expr.hasFvar_instantiateLevelParams]; exact htc,
    by rw [ConLeche.Expr.looseBVarsBounded_instantiateLevelParams]; exact htb⟩

/-- **The value telescope of a free-variable-free term** does not read `σ`. -/
theorem evalTele_fvar_irrel (σ σ' : Nat → V) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, e.hasFvar = false →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [evalTele]
    rw [eval_fvar_irrel h.1 σ σ']
    congr 1; funext a
    exact evalTele_fvar_irrel σ σ' n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_fvar_irrel σ σ' n ρ (by rfl)

/-- The value telescope reads `σ` only below the scope. -/
theorem evalTele_congr_σ {σ σ' : Nat → V} {d : Nat} (hag : ∀ l, l < d → σ l = σ' l) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, Expr.fvarsBelow d e →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [evalTele]
    rw [eval_congr_σ hag _ h.1]
    congr 1; funext a
    exact evalTele_congr_σ hag n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_σ hag n ρ trivial

/-- A fit of a value telescope of the first `n` binders needs `n` syntactic binders (past
them the telescope is the empty domain). -/
theorem stripPis_of_fitsS {σ : Nat → V} : ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}
    {xs : List V}, FitsS (evalTele M φ σ n ρ e) xs → (e.stripPis n).isSome = true
  | 0, _, _, _, _ => by simp [Expr.stripPis]
  | n + 1, ρ, .forallE A B, x :: xs, h => by
    simp only [Expr.stripPis, Option.isSome_map]
    exact stripPis_of_fitsS n (push x ρ) h.2
  | n + 1, _, .forallE _ _, [], h => nomatch h
  | n + 1, _, .bvar _, xs, h | n + 1, _, .fvar _ _, xs, h | n + 1, _, .sort _, xs, h
  | n + 1, _, .const _ _, xs, h | n + 1, _, .app _ _, xs, h | n + 1, _, .lam _ _, xs, h
  | n + 1, _, .letE _ _ _, xs, h | n + 1, _, .lit _, xs, h | n + 1, _, .proj _ _ _, xs, h => by
    cases xs with
    | nil => exact nomatch h
    | cons x xs => exact absurd h.1 (not_mem_empty x)

/-- The model's projection `field` is the tower's `projS`. -/
theorem field_eq_projS : ∀ (i : Nat) (x : V), ConLeche.field i x =
    ConLeche.SetTheory.Tower.projS i x
  | 0, _ => rfl
  | i + 1, x => field_eq_projS i (ssnd x)

/-- Equivalent level lists read alike. -/
theorem lv_eq_of_isEquivList : ∀ {us us' : List Level},
    ConLeche.Level.isEquivList us us' = some true → ∀ φ : Name → Nat,
    us.map (Level.eval φ) = us'.map (Level.eval φ)
  | [], [], _, _ => rfl
  | u :: us, v :: vs, h, φ => by
    have hb : ∀ {x y : Option Bool},
        (do if ← x then y else pure false : Option Bool) = some true →
        x = some true ∧ y = some true := by
      intro x y h
      cases x with
      | none => simp_all [Bind.bind, Option.bind]
      | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]
    obtain ⟨h1, h2⟩ := hb (by simpa [ConLeche.Level.isEquivList] using h)
    simp only [List.map_cons, ConLeche.Level.isEquiv_sound h1 φ, lv_eq_of_isEquivList h2 φ]
  | [], _ :: _, h, _ => by simp [ConLeche.Level.isEquivList] at h
  | _ :: _, [], h, _ => by simp [ConLeche.Level.isEquivList] at h

/-- A fit read at an equal binder count. -/
theorem fitsS_evalTele_congr {σ : Nat → V} {n n' : Nat} (h : n = n') {ρ : BVarIdx → V}
    {e : Expr} {xs : List V} (hf : FitsS (evalTele M φ σ n ρ e) xs) :
    FitsS (evalTele M φ σ n' ρ e) xs := by
  subst h; exact hf

/-! ## Literal readings -/

/-- A literal reading (`rawNatLit?`'s two shapes) is the literal's value. -/
theorem eval_rawNatLit {σ : Nat → V} {ρ : BVarIdx → V} {w : Expr} {n : Nat}
    (hn : ConLeche.rawNatLit? w = some n) : eval M φ σ ρ w = natLitVal M n := by
  match w, hn with
  | .lit (.natVal k), hn =>
    obtain rfl : k = n := Option.some.inj hn
    rfl
  | .const c [], hn =>
    simp only [ConLeche.rawNatLit?] at hn
    split at hn
    · next hc =>
      subst hc
      obtain rfl : (0 : Nat) = n := Option.some.inj hn
      rfl
    · exact nomatch hn

/-- A literal reading's grading is the literal's. -/
theorem WD_rawNatLit {σ : Nat → V} {ρ : BVarIdx → V} {w : Expr} {n : Nat}
    (hn : ConLeche.rawNatLit? w = some n) : WellDenoted M φ σ ρ w ↔ NatLitOk M n := by
  match w, hn with
  | .lit (.natVal k), hn =>
    obtain rfl : k = n := Option.some.inj hn
    simp
  | .const c [], hn =>
    simp only [ConLeche.rawNatLit?] at hn
    split at hn
    · obtain rfl : (0 : Nat) = n := Option.some.inj hn
      simp [NatLitOk]
    · exact nomatch hn

/-- **A literal reading is graded and lies in `Nat`** (`NatHeadsS`). -/
theorem rawNatLit_facts {env : Env} (hh : NatHeadsS env M)
    (hsup : ConLeche.natLitSupported env = true) {w : Expr} {n : Nat}
    (hn : ConLeche.rawNatLit? w = some n) (σ : Nat → V) (ρ : BVarIdx → V) :
    WellDenoted M φ σ ρ w ∧ eval M φ σ ρ w ∈ˢ M ConLeche.natName [] := by
  obtain ⟨hz, hs, hN⟩ := hh hsup
  obtain ⟨hok, hm⟩ := natLit_facts hz hs hN n
  exact ⟨(WD_rawNatLit hn).mpr hok, by rw [eval_rawNatLit hn]; exact hm⟩

/-- **The argument of an application that is not the point lies in its head's domain**: the
head is not the point (`app_pt`), so it is read at a positive kind, where its application
clause reads the argument off the graph (`AppliesTo.mem`). -/
theorem arg_mem_of_head {f a : V} {b : Nat} {N : V} {Y : V → V} (hap : AppliesTo f a)
    (hne : SetTheory.app f a ≠ pt) (hf : f ∈ˢ piR b N Y) : a ∈ˢ N := by
  have hfne : f ≠ pt := fun h => hne (by rw [h, app_pt])
  have hb : b ≠ 0 := fun h => hfne (eq_pt_of_mem_piR_zero (h ▸ hf))
  rw [piR_pos hb] at hf
  exact hap.mem hf

end ConLeche.Model.RulesS
