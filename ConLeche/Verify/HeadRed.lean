module

public import ConLeche.Verify.Halts
public import ConLeche.Verify.WhnfLe
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.KnotInduct

public section

/-!
# Head reduction as a relation

What `whnf` does with a term, one step at a time (`Step`).  β at the head of the spine is kept apart
(`Adm`): a loop writes a fired rule as the λ-closed body at its values, which is no reduct of the redex,
but its contraction is.  All other steps (`WRed`) are ζ, ι and the projections at the head of the spine
(`HeadRed`, whatever the arguments after it), δ and the operations on literals of the whole term.  A
projection's scrutinee may be reduced in place, which `whnf` does not do and its loops do.

* `Meets t q`: `t` reduces as `q` does, up to β steps from `q`.  Then `t` has `q`'s good answers
  (`Meets.whnfLe`), and `q` stops where `t` does (`Stops.meets`).
* `Prog t q` says so of a `q` that is closer to the end: there is a step that is no β, or `q` is a β step
  from `t`.  The loops' steps make progress in this sense (`Reach`: or do nothing), and where `t` stops,
  progress comes to an end (`Stops.acc`).
* A term *stops* (`Stops`) where every reduction from it ends and `whnf`'s nested runs answer at every
  term on the way.  Where `whnf`'s body answers, its term stops (`stops_of_body`).
-/

namespace ConLeche
open Expr
open Lean.Order

mutual

/-- A step at the head of a spine, but β. -/
inductive HeadRed (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | zeta (ty v b : Expr) : HeadRed cfg eager env d (.letE ty v b) (b.instantiate1 v)
  | iota {e r : Expr} (h : iotaRec cfg (pureFns cfg eager env) env d e = .ok (some r)) :
      HeadRed cfg eager env d e r
  | proj {sn : Name} {i : Nat} {pe c m : Expr} (h : whnf cfg eager env d pe = .ok c)
      (hr : reduceProjCore cfg env sn i c = some m) : HeadRed cfg eager env d (.proj sn i pe) m
  | projArg (hE : LoopEnv env) (sn : Name) (i : Nat) {pe pe' : Expr} (h : WRed cfg eager env d pe pe') :
      HeadRed cfg eager env d (.proj sn i pe) (.proj sn i pe')
  | app {f f' : Expr} (h : HeadRed cfg eager env d f f') (a : Expr) :
      HeadRed cfg eager env d (.app f a) (.app f' a)

/-- A step of a whole term, but β. -/
inductive WRed (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | head {e e' : Expr} (h : HeadRed cfg eager env d e e') : WRed cfg eager env d e e'
  | delta {e e' : Expr} (h : unfoldDefinition env e = some e')
      (hn : reduceNat cfg (pureFns cfg eager env) env d e = .ok none) : WRed cfg eager env d e e'
  | nat {e r : Expr} (hc : whnfCore cfg eager env d e = .ok e)
      (h : reduceNat cfg (pureFns cfg eager env) env d e = .ok (some r)) : WRed cfg eager env d e r

end

/-- One β step at the head, through projections.  `hw`: what the projection fires with is not lost. -/
inductive Adm (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | beta (ty b a : Expr) : Adm cfg eager env d (.app (.lam ty b) a) (b.instantiate1 a)
  | app {f f' : Expr} (h : Adm cfg eager env d f f') (a : Expr) :
      Adm cfg eager env d (.app f a) (.app f' a)
  | projArg (hE : LoopEnv env) {sn : Name} {i : Nat} {pe pe' : Expr} (h : Adm cfg eager env d pe pe')
      (hw : ∀ c m, whnf cfg eager env d pe = .ok c → reduceProjCore cfg env sn i c = some m →
        whnf cfg eager env d pe' = .ok c) :
      Adm cfg eager env d (.proj sn i pe) (.proj sn i pe')

/-- Any number of them. -/
inductive Adms (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | refl (e : Expr) : Adms cfg eager env d e e
  | step {e e' e'' : Expr} (h : Adm cfg eager env d e e') (h' : Adms cfg eager env d e' e'') :
      Adms cfg eager env d e e''

/-- A step. -/
@[expose] def Step (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e e' : Expr) : Prop :=
  Adm cfg eager env d e e' ∨ WRed cfg eager env d e e'

/-- Any number of steps. -/
inductive WReds (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | refl (e : Expr) : WReds cfg eager env d e e
  | step {e e' e'' : Expr} (h : Step cfg eager env d e e') (h' : WReds cfg eager env d e' e'') :
      WReds cfg eager env d e e''

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {d : Nat}

theorem WReds.trans {e e' e'' : Expr} (h : WReds cfg eager env d e e')
    (h' : WReds cfg eager env d e' e'') : WReds cfg eager env d e e'' := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem WReds.single {e e' : Expr} (h : WRed cfg eager env d e e') : WReds cfg eager env d e e' :=
  .step (.inr h) (.refl _)

theorem HeadRed.mkAppN {e e' : Expr} (h : HeadRed cfg eager env d e e') :
    ∀ args : List Expr, HeadRed cfg eager env d (mkAppN e args) (mkAppN e' args)
  | [] => h
  | a :: args => HeadRed.mkAppN (h.app a) args

private theorem ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    ((Except.ok a : CheckM α) >>= f) = f a := rfl

/-- An ι-redex is headed by a stored recursor, applied up to its major premise. -/
theorem iotaRec_redex {r : CoreFns} {e v : Expr} (h : iotaRec cfg r env d e = .ok (some v)) :
    ∃ c us cv mI rP isK rules, e.getAppFn = .const c us ∧
      env.find? c = some (.recInfo cv mI rP isK rules) ∧ e.getAppArgs.length = mI + 1 :=
  Classical.byContradiction fun hn => by
    rw [iotaRec_none fun c us cv mI rP isK rules hf hc hl =>
      hn ⟨c, us, cv, mI, rP, isK, rules, hf, hc, hl⟩] at h
    exact nomatch h

theorem iotaRec_none_of_head {r : CoreFns} {e : Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) :
    iotaRec cfg r env d e = .ok none :=
  iotaRec_none fun c us _ _ _ _ _ hf _ => absurd hf (h c us)

/-- A projection's head normalisation, by its scrutinee's `whnf`. -/
theorem whnfCore_proj (sn : Name) (i : Nat) (pe : Expr) :
    whnfCore cfg eager env d (.proj sn i pe) = whnf cfg eager env d pe >>= fun c =>
      match reduceProjCore cfg env sn i c with
      | some m => whnfCore cfg eager env d m
      | none => pure (.proj sn i pe) := by
  rw [whnfCore_unfold]; rfl

private theorem bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Backwards: good answers -/

/-- What an operation on literals reduces to answers itself, or goes on. -/
theorem WhnfLe₀.nat {e r : Expr} (hc : whnfCore cfg eager env d e = .ok e)
    (h : reduceNat cfg (pureFns cfg eager env) env d e = .ok (some r)) :
    WhnfLe₀ cfg eager env d e r := fun v hv _ => by
  rw [whnf_eq_bind, hc, ok_bind, h, ok_bind]
  show (if r.isLit = true then _ else _) = _
  split
  · rename_i hl
    cases r with
    | lit l =>
      rw [whnf_unfold] at hv; unfold whnfBody whnfStep at hv
      rw [whnfCore_def, whnfCore_unfold] at hv; exact hv
    | _ => exact absurd hl Bool.false_ne_true
  · exact hv

mutual

theorem HeadRed.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr} :
    HeadRed cfg eager env d e e' → WhnfLe cfg eager env d e e'
  | .zeta ty v b => .of_core_eq (by rw [whnfCore_unfold]; rfl)
  | .iota h => by
      obtain ⟨c, us, cv, mI, rP, isK, rules, hf, hc, hl⟩ := iotaRec_redex h
      exact .of_core_eq (whnfCore_iota hf hc hl h)
  | .proj h hr => .of_core_eq (by rw [whnfCore_proj, h, ok_bind, hr])
  | .projArg _ sn i h => .projArg hμ hE (WRed.whnfLe hμ hE h) sn i
  | .app h a => (HeadRed.whnfLe hμ hE h).app [a]

theorem WRed.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr} :
    WRed cfg eager env d e e' → WhnfLe₀ cfg eager env d e e'
  | .head h => (HeadRed.whnfLe hμ hE h).zero
  | .delta h hn => .delta h hn
  | .nat hc h => .nat hc h

end

/-- A β step keeps good answers too. -/
theorem Adm.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : Adm cfg eager env d e e') : WhnfLe cfg eager env d e e' := by
  induction h with
  | beta ty b a => exact .of_core_eq (by
      rw [whnfCore_unfold (e := .app (.lam ty b) a), whnfCoreBody_app, whnfCore_def, whnfCore_lam]; rfl)
  | app _ a ih => exact ih.app [a]
  | projArg _ _ _ ih => exact .projArg hμ hE ih.zero _ _

/-- The other way round, a β step takes nothing away. -/
theorem Adm.whnfGe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : Adm cfg eager env d e e') : WhnfLe cfg eager env d e' e := by
  induction h with
  | beta ty b a => exact .of_core_eq (by
      rw [whnfCore_unfold (e := .app (.lam ty b) a), whnfCoreBody_app, whnfCore_def, whnfCore_lam]; rfl)
  | app _ a ih => exact ih.app [a]
  | projArg _ _ _ ih => exact .projArg hμ hE ih.zero _ _

/-- **Backwards**: a good answer of a reduct is the term's. -/
theorem WReds.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : WReds cfg eager env d e e') : WhnfLe₀ cfg eager env d e e' := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    exact (h.elim (fun h => (h.whnfLe hμ hE).zero) fun h => h.whnfLe hμ hE).trans ih

/-! ## β at the head -/

theorem Adms.trans {e e' e'' : Expr} (h : Adms cfg eager env d e e')
    (h' : Adms cfg eager env d e' e'') : Adms cfg eager env d e e'' := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem Adm.mkAppN {e e' : Expr} (h : Adm cfg eager env d e e') :
    ∀ args : List Expr, Adm cfg eager env d (Expr.mkAppN e args) (Expr.mkAppN e' args)
  | [] => h
  | a :: args => Adm.mkAppN (h.app a) args

theorem Adms.mkAppN {e e' : Expr} (h : Adms cfg eager env d e e') (args : List Expr) :
    Adms cfg eager env d (Expr.mkAppN e args) (Expr.mkAppN e' args) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (h.mkAppN args) ih

theorem Adms.reds {e e' : Expr} (h : Adms cfg eager env d e e') : WReds cfg eager env d e e' := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.inl h) ih

/-- The head of what has such a step is no constant. -/
theorem Adm.head {e e' : Expr} (h : Adm cfg eager env d e e') : ∀ c us, e.getAppFn ≠ .const c us := by
  induction h with
  | beta => exact fun _ _ h => nomatch h
  | app _ _ ih => exact ih
  | projArg => exact fun _ _ h => nomatch h

theorem Adm.det {e e₁ : Expr} (h : Adm cfg eager env d e e₁) :
    ∀ {e₂ : Expr}, Adm cfg eager env d e e₂ → e₁ = e₂ := by
  induction h with
  | beta =>
    intro e₂ h
    cases h with
    | beta => rfl
    | app h => cases h
  | app h _ ih =>
    intro e₂ h'
    cases h' with
    | beta => cases h
    | app h' => rw [ih h']
  | projArg _ _ _ ih =>
    intro e₂ h'
    cases h' with
    | projArg _ h' => rw [ih h']

/-- Of two terms on one chain, one is before the other. -/
theorem Adms.total {e x : Expr} (h : Adms cfg eager env d e x) :
    ∀ {y : Expr}, Adms cfg eager env d e y → Adms cfg eager env d x y ∨ Adms cfg eager env d y x := by
  induction h with
  | refl => exact .inl
  | step h h' ih =>
    intro y hy
    cases hy with
    | refl => exact .inr (.step h h')
    | step hy hys => cases h.det hy; exact ih hys

/-- What has a β step at its head has no other step but at its head. -/
theorem Adm.headRed {e e' z : Expr} (h : Adm cfg eager env d e e') (hz : WRed cfg eager env d e z) :
    HeadRed cfg eager env d e z := by
  cases hz with
  | head hz => exact hz
  | delta hz => obtain ⟨k, us, _, _, _, hf, _⟩ := unfoldDefinition_head hz; exact absurd hf (h.head k us)
  | nat _ hz =>
    by_cases hc : ∀ c us, e.getAppFn = .const c us → c ∉ litOpNames ∧ c ≠ natSuccName
    · rw [reduceNat_none_of_head hc] at hz; exact nomatch hz
    · exact absurd (fun c us hf => absurd hf (h.head c us)) hc

/-- **Any other step can wait** for a β step at the head. -/
theorem Adm.commute {e e' : Expr} (h : Adm cfg eager env d e e') :
    ∀ {z : Expr}, WRed cfg eager env d e z → HeadRed cfg eager env d e' z := by
  induction h with
  | beta ty b a =>
    intro z hz
    cases (Adm.beta ty b a).headRed hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
    | app h =>
      cases h with
      | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
  | @app f f' h a ih =>
    intro z hz
    cases (h.app a).headRed hz with
    | iota hi => rw [iotaRec_none_of_head (h.app a).head] at hi; exact nomatch hi
    | app hf => exact .app (ih (.head hf)) a
  | @projArg hE sn i pe pe' h hw ih =>
    intro z hz
    cases (Adm.projArg hE h hw).headRed hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
    | proj hc hr => exact .proj (hw _ _ hc hr) hr
    | projArg _ _ _ hs => exact .projArg hE _ _ (.head (ih hs))

theorem Adms.commute {e x z : Expr} (h : Adms cfg eager env d e x) (hz : WRed cfg eager env d e z) :
    WRed cfg eager env d x z := by
  induction h with
  | refl => exact hz
  | step h _ ih => exact ih (.head (h.commute hz))

/-! ## Reduction up to β -/

/-- **`t` reduces as `q`** does: to a term that `q` is β steps from. -/
@[expose] def Meets (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  ∃ x, WReds cfg eager env d t x ∧ Adms cfg eager env d q x

/-- There is a step that is no β on the way. -/
@[expose] def Strict (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  ∃ y y' x, Adms cfg eager env d t y ∧ WRed cfg eager env d y y' ∧ WReds cfg eager env d y' x ∧
    Adms cfg eager env d q x

/-- **Progress from `t` to `q`**: a step that is no β, or β steps alone. -/
@[expose] def Prog (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  Strict cfg eager env d t q ∨ ∃ t', Adm cfg eager env d t t' ∧ Adms cfg eager env d t' q

/-- Progress, or nothing. -/
@[expose] def Reach (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  t = q ∨ Prog cfg eager env d t q

theorem Prog.reach {t q : Expr} (h : Prog cfg eager env d t q) : Reach cfg eager env d t q := .inr h

theorem Strict.prog {t q : Expr} (h : Strict cfg eager env d t q) : Prog cfg eager env d t q := .inl h

theorem Strict.single {t q : Expr} (h : WRed cfg eager env d t q) : Strict cfg eager env d t q :=
  ⟨t, q, q, .refl _, h, .refl _, .refl _⟩

theorem Reach.refl (t : Expr) : Reach cfg eager env d t t := .inl rfl

theorem Adms.reach {t q : Expr} (h : Adms cfg eager env d t q) : Reach cfg eager env d t q := by
  cases h with
  | refl => exact .refl _
  | step h h' => exact .inr (.inr ⟨_, h, h'⟩)

/-- Progress is one or the other. -/
theorem Prog.cases_reach {t q : Expr} (h : Reach cfg eager env d t q) :
    Strict cfg eager env d t q ∨ Adms cfg eager env d t q := by
  rcases h with rfl | h | ⟨t', h, h'⟩
  · exact .inr (.refl _)
  · exact .inl h
  · exact .inr (.step h h')

theorem Adms.strict {t q r : Expr} (h₁ : Adms cfg eager env d t q) (h₂ : Strict cfg eager env d q r) :
    Strict cfg eager env d t r := by
  obtain ⟨y, y', x, h, hr, hs, hx⟩ := h₂
  exact ⟨y, y', x, h₁.trans h, hr, hs, hx⟩

theorem Strict.adms {t q r : Expr} (h₁ : Strict cfg eager env d t q) (h₂ : Adms cfg eager env d q r) :
    Strict cfg eager env d t r := by
  obtain ⟨y, y', x, h, hr, hs, hx⟩ := h₁
  rcases hx.total h₂ with hx | hx
  · exact ⟨y, y', r, h, hr, hs.trans hx.reds, .refl _⟩
  · exact ⟨y, y', x, h, hr, hs, hx⟩

theorem Strict.trans {t q r : Expr} (h₁ : Strict cfg eager env d t q) (h₂ : Strict cfg eager env d q r) :
    Strict cfg eager env d t r := by
  obtain ⟨y, y', x, h, hr, hs, hx⟩ := h₁
  obtain ⟨z, z', w, hz, hr', hs', hw⟩ := h₂
  refine ⟨y, y', w, h, hr, hs.trans ?_, hw⟩
  rcases hx.total hz with hx | hx
  · exact hx.reds.trans (.step (.inr hr') hs')
  · exact .step (.inr (hx.commute hr')) hs'

/-- `q` may be written with more β steps to go. -/
theorem Strict.expand {t q r : Expr} (h : Strict cfg eager env d t q) (hr : Adms cfg eager env d r q) :
    Strict cfg eager env d t r := by
  obtain ⟨y, y', x, h, hy, hs, hx⟩ := h
  exact ⟨y, y', x, h, hy, hs, hr.trans hx⟩

theorem Reach.trans {t q r : Expr} (h₁ : Reach cfg eager env d t q) (h₂ : Reach cfg eager env d q r) :
    Reach cfg eager env d t r := by
  rcases Prog.cases_reach h₁ with h₁ | h₁ <;> rcases Prog.cases_reach h₂ with h₂ | h₂
  · exact .inr (.inl (h₁.trans h₂))
  · exact .inr (.inl (h₁.adms h₂))
  · exact .inr (.inl (h₁.strict h₂))
  · exact (h₁.trans h₂).reach

theorem Reach.strict {t q r : Expr} (h₁ : Reach cfg eager env d t q) (h₂ : Strict cfg eager env d q r) :
    Strict cfg eager env d t r := by
  rcases Prog.cases_reach h₁ with h₁ | h₁
  · exact h₁.trans h₂
  · exact h₁.strict h₂

theorem Strict.reach {t q r : Expr} (h₁ : Strict cfg eager env d t q) (h₂ : Reach cfg eager env d q r) :
    Strict cfg eager env d t r := by
  rcases Prog.cases_reach h₂ with h₂ | h₂
  · exact h₁.trans h₂
  · exact h₁.adms h₂

theorem Reach.prog {t q r : Expr} (h₁ : Reach cfg eager env d t q) (h₂ : Prog cfg eager env d q r) :
    Prog cfg eager env d t r := by
  rcases h₂ with h₂ | ⟨q', h₂, h₂'⟩
  · exact .inl (h₁.strict h₂)
  · rcases Prog.cases_reach h₁ with h₁ | h₁
    · exact .inl (h₁.adms (.step h₂ h₂'))
    · cases h₁ with
      | refl => exact .inr ⟨q', h₂, h₂'⟩
      | step h h' => exact .inr ⟨_, h, h'.trans (.step h₂ h₂')⟩

theorem Prog.trans_reach {t q r : Expr} (h₁ : Prog cfg eager env d t q) (h₂ : Reach cfg eager env d q r) :
    Prog cfg eager env d t r := by
  rcases h₁ with h₁ | ⟨t', h, h'⟩
  · exact .inl (h₁.reach h₂)
  · rcases Prog.cases_reach h₂ with h₂ | h₂
    · exact .inl (Adms.strict (.step h h') h₂)
    · exact .inr ⟨t', h, h'.trans h₂⟩

theorem Reach.of_reds {t q : Expr} (h : WReds cfg eager env d t q) : Reach cfg eager env d t q := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    exact Reach.trans (h.elim (fun h => .inr (.inr ⟨_, h, .refl _⟩)) fun h => .inr (.inl (.single h))) ih

theorem Reach.meets {t q : Expr} (h : Reach cfg eager env d t q) : Meets cfg eager env d t q := by
  rcases Prog.cases_reach h with ⟨y, y', x, h, hr, hs, hx⟩ | h
  · exact ⟨x, h.reds.trans (.step (.inr hr) hs), hx⟩
  · exact ⟨q, h.reds, .refl _⟩

theorem Meets.refl (t : Expr) : Meets cfg eager env d t t := ⟨t, .refl _, .refl _⟩

/-- A β chain and a reduction from the same term. -/
theorem Adms.meets {e x : Expr} (h : Adms cfg eager env d e x) :
    ∀ {z : Expr}, WReds cfg eager env d e z → Adms cfg eager env d z x ∨ WReds cfg eager env d x z := by
  induction h with
  | refl => exact .inr
  | @step e e' x h h' ih =>
    intro z hz
    cases hz with
    | refl => exact .inl (.step h h')
    | step hz hzs =>
      rcases hz with hz | hz
      · cases h.det hz; exact ih hzs
      · exact ih (.step (.inr (.head (h.commute hz))) hzs)

theorem Meets.trans {t q r : Expr} (h₁ : Meets cfg eager env d t q) (h₂ : Meets cfg eager env d q r) :
    Meets cfg eager env d t r := by
  obtain ⟨x, h₁, hx⟩ := h₁
  obtain ⟨y, h₂, hy⟩ := h₂
  rcases hx.meets h₂ with h | h
  · exact ⟨x, h₁, hy.trans h⟩
  · exact ⟨y, h₁.trans h, hy⟩

theorem Meets.expand {t q r : Expr} (h : Meets cfg eager env d t q) (hr : Adms cfg eager env d r q) :
    Meets cfg eager env d t r := by
  obtain ⟨x, h, hx⟩ := h
  exact ⟨x, h, hr.trans hx⟩

theorem Strict.meets {t q r : Expr} (h₁ : Strict cfg eager env d t q) (h₂ : Meets cfg eager env d q r) :
    Strict cfg eager env d t r := by
  obtain ⟨x, h₂, hx⟩ := h₂
  exact (h₁.reach (.of_reds h₂)).expand hx

/-- **A good answer of `q` is `t`'s.** -/
theorem Meets.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : Meets cfg eager env d t q) : WhnfLe₀ cfg eager env d t q := by
  obtain ⟨x, h, hx⟩ := h
  refine (h.whnfLe hμ hE).trans ?_
  clear h
  induction hx with
  | refl => exact .refl _
  | step h _ ih => exact ih.trans (h.whnfGe hμ hE).zero

theorem Reach.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : Reach cfg eager env d t q) : WhnfLe₀ cfg eager env d t q := h.meets.whnfLe hμ hE

/-! ### A projection's scrutinee -/

theorem Adms.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {q x : Expr}
    (h : Adms cfg eager env d q x) (sn : Name) (i : Nat) (args : List Expr) :
    Adms cfg eager env d (Expr.mkAppN (.proj sn i q) args) (Expr.mkAppN (.proj sn i x) args) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    exact .step ((Adm.projArg hE h fun c m hc hr =>
      (h.whnfGe hμ hE).zero c hc (reduceProjCore_good hμ hE hr)).mkAppN args) ih

theorem WRed.projArg (hE : LoopEnv env) {t q : Expr} (h : WRed cfg eager env d t q) (sn : Name) (i : Nat)
    (args : List Expr) :
    WRed cfg eager env d (Expr.mkAppN (.proj sn i t) args) (Expr.mkAppN (.proj sn i q) args) :=
  .head ((HeadRed.projArg hE sn i h).mkAppN args)

theorem WReds.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : WReds cfg eager env d t q) (sn : Name) (i : Nat) (args : List Expr) :
    WReds cfg eager env d (Expr.mkAppN (.proj sn i t) args) (Expr.mkAppN (.proj sn i q) args) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    rcases h with h | h
    · exact (Adms.projArg hμ hE (.step h (.refl _)) sn i args).reds.trans ih
    · exact .step (.inr (h.projArg hE sn i args)) ih

theorem Meets.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : Meets cfg eager env d t q) (sn : Name) (i : Nat) (args : List Expr) :
    Meets cfg eager env d (Expr.mkAppN (.proj sn i t) args) (Expr.mkAppN (.proj sn i q) args) := by
  obtain ⟨x, h, hx⟩ := h
  exact ⟨_, h.projArg hμ hE sn i args, hx.projArg hμ hE sn i args⟩

theorem Strict.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : Strict cfg eager env d t q) (sn : Name) (i : Nat) (args : List Expr) :
    Strict cfg eager env d (Expr.mkAppN (.proj sn i t) args) (Expr.mkAppN (.proj sn i q) args) := by
  obtain ⟨y, y', x, h, hr, hs, hx⟩ := h
  exact ⟨_, _, _, h.projArg hμ hE sn i args, hr.projArg hE sn i args, hs.projArg hμ hE sn i args,
    hx.projArg hμ hE sn i args⟩

theorem Reach.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : Reach cfg eager env d t q) (sn : Name) (i : Nat) (args : List Expr) :
    Reach cfg eager env d (Expr.mkAppN (.proj sn i t) args) (Expr.mkAppN (.proj sn i q) args) := by
  rcases Prog.cases_reach h with h | h
  · exact .inr (.inl (h.projArg hμ hE sn i args))
  · exact (h.projArg hμ hE sn i args).reach

/-! ## The runs of `whnfCore` and `whnf` are reductions -/

/-- **`whnfCore` reduces the head of any spine.** -/
theorem reds_of_whnfCore {e v : Expr} (h : whnfCore cfg eager env d e = .ok v) (args : List Expr) :
    WReds cfg eager env d (Expr.mkAppN e args) (Expr.mkAppN v args) := by
  have key := knot_induct_le cfg env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → c = false → ∀ args : List Expr,
      WReds cfg eager env d (Expr.mkAppN e args) (Expr.mkAppN v args))
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => CheckM.admissible_runs3 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun wc io dq inf wh ih _ _ _ _ hle eager d e c v h hc args => by
      subst hc
      have hle := hle eager
      change whnfCoreBody cfg _ env false d e = .ok v at h
      cases e with
      | bvar => exact nomatch h
      | letE ty w b =>
        exact .step (.inr (.head ((HeadRed.zeta ty w b).mkAppN args)))
          (ih eager _ _ _ _ (whnfCoreBody_letE_inv h) rfl args)
      | app f a =>
        obtain ⟨f', hf, h⟩ := whnfCoreBody_app_inv h
        refine (ih eager _ _ _ _ hf rfl (a :: args)).trans ?_
        rcases h with ⟨ty, b, rfl, h⟩ | ⟨e'', hi, h⟩ | rfl
        · exact .step (.inl ((Adm.beta ty b a).mkAppN args)) (ih eager _ _ _ _ h rfl args)
        · have hi := CheckM.ok_of_le
            (iotaRec.record_monotone _ cfg id Lean.Order.monotone_id env d (.app f' a) _ _ hle) hi
          simp only [id] at hi
          exact .step (.inr (.head ((HeadRed.iota hi).mkAppN args))) (ih eager _ _ _ _ h rfl args)
        · exact .refl _
      | proj sn i pe =>
        obtain ⟨c, hst, rfl | ⟨m, hr, hk⟩⟩ := whnfCoreBody_proj_inv h
        · exact .refl _
        · have hst := hst.resolve_left fun h => nomatch h.1
          exact .step (.inr (.head ((HeadRed.proj (CheckM.ok_of_le (hle.2.1 _ _) hst.2) hr).mkAppN args)))
            (ih eager _ _ _ _ hk rfl args)
      | _ => obtain rfl := Except.ok.inj h; exact .refl _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).1 _ _ _ _ h rfl args

/-- **`whnf` reduces the term.** -/
theorem reds_of_whnf {e v : Expr} (h : whnf cfg eager env d e = .ok v) : WReds cfg eager env d e v := by
  have key := knot_induct_le cfg env
    (fun _ _ => True) (fun eager wh => ∀ d e v, wh d e = .ok v → WReds cfg eager env d e v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun wc io dq inf wh _ _ _ _ ih hle eager d e v h => by
      have hle := hle eager
      obtain ⟨e₁, hwc, hcase⟩ := whnfStep_inv h
      have hwc := CheckM.ok_of_le (hle.1 _ _ _) hwc
      refine (reds_of_whnfCore hwc []).trans ?_
      have hn : ∀ o, reduceNat cfg _ env d e₁ = .ok o →
          reduceNat cfg (pureFns cfg eager env) env d e₁ = .ok o := fun o h => CheckM.ok_of_le
        (reduceNat.record_monotone _ cfg id Lean.Order.monotone_id env d e₁ _ _ hle) h
      rcases hcase with ⟨e₂, h₂, ⟨-, rfl⟩ | hk⟩ | ⟨h₂, e₂, hu, hk⟩ | ⟨-, -, rfl⟩
      · exact .single (.nat (whnfCore_idem hwc) (hn _ h₂))
      · exact .step (.inr (.nat (whnfCore_idem hwc) (hn _ h₂))) (ih eager _ _ _ hk)
      · exact .step (.inr (.delta hu (hn _ h₂))) (ih eager _ _ _ hk)
      · exact .refl _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).2.1 _ _ _ h

private theorem whnfCoreBody_proj_cases {r : CoreFns} {sn : Name} {i : Nat} {pe v : Expr}
    (h : whnfCoreBody cfg r env false d (.proj sn i pe) = .ok v) : ∃ c, r.whnf d pe = .ok c ∧
      ((∃ m, reduceProjCore cfg env sn i c = some m ∧ r.whnfCore false d m = .ok v) ∨
        reduceProjCore cfg env sn i c = none ∧ v = .proj sn i pe) := by
  have h : (r.whnf d pe >>= fun c =>
      match reduceProjCore cfg env sn i c with
      | some m => r.whnfCore false d m
      | none => pure (.proj sn i pe)) = .ok v := h
  obtain ⟨c, hc, h⟩ := bind_ok h
  refine ⟨c, hc, ?_⟩
  cases hr : reduceProjCore cfg env sn i c with
  | some m => rw [hr] at h; exact .inl ⟨m, rfl, h⟩
  | none => rw [hr] at h; cases h; exact .inr ⟨rfl, rfl⟩

/-- **`whnfCore`'s answer is a head normal form.** -/
theorem headNF_of_whnfCore {e v : Expr} (h : whnfCore cfg eager env d e = .ok v) :
    HeadNF cfg (pureFns cfg eager env) env false d v := by
  have key := knot_induct_le cfg env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → c = false → HeadNF cfg (pureFns cfg eager env) env false d v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => CheckM.admissible_runs3 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun wc io dq inf wh ih _ _ _ _ hle eager d e c v h hc => by
      subst hc
      have hle := hle eager
      change whnfCoreBody cfg _ env false d e = .ok v at h
      cases e with
      | bvar => exact nomatch h
      | letE ty w b => exact ih eager _ _ _ _ (whnfCoreBody_letE_inv h) rfl
      | app f a =>
        rw [whnfCoreBody_app] at h
        obtain ⟨f', hf, h⟩ := bind_ok h
        unfold appStep at h
        split at h
        · exact ih eager _ _ _ _ h rfl
        · rename_i hl
          obtain ⟨o, ho, h⟩ := bind_ok h
          have hi := CheckM.ok_of_le
            (iotaRec.record_monotone _ cfg id Lean.Order.monotone_id env d (.app f' a) _ _ hle) ho
          cases o with
          | some r => exact ih eager _ _ _ _ h rfl
          | none => cases h; exact .app (ih eager _ _ _ _ hf rfl) hl hi
      | proj sn i pe =>
        obtain ⟨c, hw, ⟨m, -, hk⟩ | ⟨hr, rfl⟩⟩ := whnfCoreBody_proj_cases h
        · exact ih eager _ _ _ _ hk rfl
        · have hw : (pureFns cfg eager env).whnf d pe = .ok c := CheckM.ok_of_le (hle.2.1 _ _) hw
          exact .proj (by simpa using hw) hr
      | sort => cases h; exact .sort _
      | fvar => cases h; exact .fvar _ _
      | forallE => cases h; exact .forallE _ _
      | lam => cases h; exact .lam _ _
      | const => cases h; exact .const _ _
      | lit => cases h; exact .lit _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).1 _ _ _ _ h rfl

/-- The ι step at a head normal form's prefixes. -/
theorem HeadNF.iota {G : CoreFns} {v : Expr} (h : HeadNF cfg G env false d v) : ∀ p as, v = Expr.mkAppN p as →
    iotaRec cfg G env d p = .ok none := by
  have key : ∀ (as : List Expr) (p v : Expr), HeadNF cfg G env false d v → v = Expr.mkAppN p as →
      HeadNF cfg G env false d p := by
    intro as
    induction as with
    | nil => intro p v h he; rwa [he] at h
    | cons a as ih =>
      intro p v h he
      have := ih (.app p a) v h he
      cases this with | app hf _ _ => exact hf
  intro p as he
  cases key as p v h he with
  | app _ _ hi => exact hi
  | const n us => exact iotaRec_none fun _ _ _ _ _ _ _ _ _ hl => by simp [getAppArgs] at hl
  | _ => exact iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp

/-! ## The steps from a spine -/

/-- A step from a spine is one of its function, or ι at a longer prefix. -/
theorem HeadRed.spine_inv : ∀ {as : List Expr} {f z : Expr}, HeadRed cfg eager env d (Expr.mkAppN f as) z →
    (∃ f', HeadRed cfg eager env d f f' ∧ z = Expr.mkAppN f' as) ∨
    ∃ as₁ as₂ r, as₁ ≠ [] ∧ as = as₁ ++ as₂ ∧
      iotaRec cfg (pureFns cfg eager env) env d (Expr.mkAppN f as₁) = .ok (some r) ∧
      z = Expr.mkAppN r as₂
  | [], f, z, h => .inl ⟨z, h, rfl⟩
  | a :: as, f, z, h => by
    rcases HeadRed.spine_inv (as := as) (f := .app f a) h with ⟨g, hg, rfl⟩ | ⟨as₁, as₂, r, _, rfl, hr, rfl⟩
    · cases hg with
      | iota h => exact .inr ⟨[a], as, _, by simp, rfl, h, rfl⟩
      | app hf => exact .inl ⟨_, hf, rfl⟩
    · exact .inr ⟨a :: as₁, as₂, r, by simp, rfl, hr, rfl⟩

/-- A β step from a spine is one of its function, or β at its first argument. -/
theorem Adm.spine_inv : ∀ {as : List Expr} {f z : Expr}, Adm cfg eager env d (Expr.mkAppN f as) z →
    (∃ f', Adm cfg eager env d f f' ∧ z = Expr.mkAppN f' as) ∨
    ∃ ty b a rest, f = .lam ty b ∧ as = a :: rest ∧ z = Expr.mkAppN (b.instantiate1 a) rest
  | [], f, z, h => .inl ⟨z, h, rfl⟩
  | a :: as, f, z, h => by
    rcases Adm.spine_inv (as := as) (f := .app f a) h with ⟨g, hg, rfl⟩ | ⟨_, _, _, _, h, _⟩
    · cases hg with
      | beta ty b => exact .inr ⟨ty, b, a, as, rfl, rfl, rfl⟩
      | app hf => exact .inl ⟨_, hf, rfl⟩
    · exact nomatch h

/-- What unfolds, and what is computed on literals, is headed by a constant. -/
theorem reduceNat_head {r : CoreFns} {e v : Expr} (h : reduceNat cfg r env d e = .ok (some v)) :
    ∃ c us, e.getAppFn = .const c us ∧ (c ∈ litOpNames ∨ c = natSuccName) := by
  by_cases hc : ∀ c us, e.getAppFn = .const c us → c ∉ litOpNames ∧ c ≠ natSuccName
  · rw [reduceNat_none_of_head hc] at h; exact nomatch h
  · simp only [Classical.not_forall] at hc
    obtain ⟨c, us, hf, hc⟩ := hc
    refine ⟨c, us, hf, ?_⟩
    by_cases hm : c ∈ litOpNames
    · exact .inl hm
    · exact .inr (Classical.byContradiction fun h => hc ⟨hm, h⟩)

/-! ## Forwards: termination -/

/-- The nested runs of `whnf` at `e` answer: at every prefix of the spine the ι step, for the whole
term, where no ι step fires, the operation on literals, and at a projection a term that its scrutinee is
a reduct of. -/
structure Local (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    Prop where
  iota : ∀ p as, e = Expr.mkAppN p as → ∃ o, iotaRec cfg G env d p = .ok o
  nat : (∀ p as, e = Expr.mkAppN p as → iotaRec cfg (pureFns cfg eager env) env d p = .ok none) →
    ∃ o, reduceNat cfg G env d e = .ok o
  proj : ∀ sn i pe as, e = Expr.mkAppN (.proj sn i pe) as →
    ∃ pe₀ c, G.whnf d pe₀ = .ok c ∧ Meets cfg eager env d pe₀ pe

/-- **Every reduction from `e` ends**, and the nested runs answer at every term on the way. -/
inductive Stops (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Prop
  | intro {e : Expr} (h : Local G cfg eager env d e)
      (h' : ∀ e', Step cfg eager env d e e' → Stops G cfg eager env d e') : Stops G cfg eager env d e

variable {G : CoreFns}

theorem Stops.here {e : Expr} (h : Stops G cfg eager env d e) : Local G cfg eager env d e := by
  cases h with | intro h _ => exact h

theorem Stops.next {e e' : Expr} (h : Stops G cfg eager env d e) (hr : Step cfg eager env d e e') :
    Stops G cfg eager env d e' := by
  cases h with | intro _ h => exact h _ hr

theorem Stops.reds {e e' : Expr} (h : Stops G cfg eager env d e) (hr : WReds cfg eager env d e e') :
    Stops G cfg eager env d e' := by
  induction hr with
  | refl => exact h
  | step hr _ ih => exact ih (h.next hr)

/-- A spine whose head is no constant and no projection: only its own steps matter. -/
theorem Stops.of_head {f : Expr} {as : List Expr} (hc : ∀ c us, (Expr.mkAppN f as).getAppFn ≠ .const c us)
    (hp : ∀ sn i pe, (Expr.mkAppN f as).getAppFn ≠ .proj sn i pe)
    (h : ∀ z, HeadRed cfg eager env d (Expr.mkAppN f as) z → Stops G cfg eager env d z)
    (hβ : ∀ z, Adm cfg eager env d (Expr.mkAppN f as) z → Stops G cfg eager env d z) :
    Stops G cfg eager env d (Expr.mkAppN f as) := by
  refine .intro ⟨fun p bs he => ⟨none, iotaRec_none_of_head fun c us hf => ?_⟩, fun _ => ⟨none, ?_⟩,
    fun sn i pe bs he => ?_⟩ fun z hz => ?_
  · exact hc c us (by rw [he, getAppFn_mkAppN]; exact hf)
  · exact reduceNat_none_of_head fun c us hf => absurd hf (hc c us)
  · exact absurd (by rw [he, getAppFn_mkAppN]; rfl) (hp sn i pe)
  · rcases hz with hz | hz
    · exact hβ z hz
    cases hz with
    | head hz => exact h z hz
    | delta hz => obtain ⟨k, us, _, _, _, hf, _⟩ := unfoldDefinition_head hz; exact absurd hf (hc k us)
    | nat _ hz => obtain ⟨k, us, hf, _⟩ := reduceNat_head hz; exact absurd hf (hc k us)

private theorem ok_of_le {α : Type} {x y : CheckM α} (h : x ⊑ y) {v : α} (hx : x = .ok v) :
    y = .ok v := by
  cases h with
  | bot => exact nomatch hx
  | refl => exact hx

private theorem idMono : monotone (fun r : CoreFns => r) := fun _ _ h => h

private theorem iota_le {G G' : CoreFns} (hle : G ⊑ G') {e : Expr} {o : Option Expr}
    (h : iotaRec cfg G env d e = .ok o) : iotaRec cfg G' env d e = .ok o :=
  ok_of_le (iotaRec.record_monotone _ cfg _ idMono env d e _ _ hle) h

private theorem nat_le {G G' : CoreFns} (hle : G ⊑ G') {e : Expr} {o : Option Expr}
    (h : reduceNat cfg G env d e = .ok o) : reduceNat cfg G' env d e = .ok o :=
  ok_of_le (reduceNat.record_monotone _ cfg _ idMono env d e _ _ hle) h

private theorem whnf_le {G G' : CoreFns} (hle : G ⊑ G') {e v : Expr} (h : G.whnf d e = .ok v) :
    G'.whnf d e = .ok v := ok_of_le (CoreFns.monotone_whnf_app _ idMono d e _ _ hle) h

/-- **A projection stops** where its scrutinee does and what it fires with does. -/
theorem Stops.proj (hμ : cfg.mode.verifiedChecks = true)
    (hle : G ⊑ pureFns cfg eager env) {sn : Name} {i : Nat} {pe₀ w : Expr} {as : List Expr}
    (hw : G.whnf d pe₀ = .ok w)
    (hm : ∀ m, reduceProjCore cfg env sn i w = some m → Stops G cfg eager env d (Expr.mkAppN m as))
    {pe : Expr} (hs : Stops G cfg eager env d pe) (hr : pe = pe₀ ∨ LoopEnv env ∧ Meets cfg eager env d pe₀ pe) :
    Stops G cfg eager env d (Expr.mkAppN (.proj sn i pe) as) := by
  induction hs with
  | @intro pe _ _ ih =>
  have hf : (Expr.mkAppN (.proj sn i pe) as).getAppFn = .proj sn i pe := by rw [getAppFn_mkAppN]; rfl
  have hr' : Meets cfg eager env d pe₀ pe := hr.elim (fun h => h ▸ .refl _) (·.2)
  refine .intro ⟨fun p bs he => ⟨none, iotaRec_none_of_head fun c us hp => ?_⟩, fun _ => ⟨none, ?_⟩,
    fun sn' i' pe' bs he => ⟨pe₀, w, hw, ?_⟩⟩ fun z hz => ?_
  · rw [he, getAppFn_mkAppN, hp] at hf; exact nomatch hf
  · exact reduceNat_none_of_head fun c us hp => by rw [hf] at hp; exact nomatch hp
  · rw [he, getAppFn_mkAppN] at hf
    injection hf with _ _ h
    exact h ▸ hr'
  · rcases hz with hz | hz
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h, _⟩
      · cases hf' with
        | projArg hE h => exact ih _ (.inl h) (.inr ⟨hE, hr'.trans ⟨_, .step (.inl h) (.refl _), .refl _⟩⟩)
      · exact nomatch h
    cases hz with
    | head hz =>
      rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩
      · cases hf' with
        | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
        | @proj _ _ _ c _ hc hp =>
          have hw₀ : whnf cfg eager env d pe₀ = .ok w := whnf_le hle hw
          have : whnf cfg eager env d pe₀ = .ok c := by
            rcases hr with rfl | ⟨hE, hr⟩
            · exact hc
            · exact hr.whnfLe hμ hE _ hc (reduceProjCore_good hμ hE hp)
          rw [hw₀] at this
          cases this
          exact hm _ hp
        | projArg hE _ _ h => exact ih _ (.inr h) (.inr ⟨hE, hr'.trans ⟨_, .single h, .refl _⟩⟩)
      · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
        exact nomatch h
    | delta hz => obtain ⟨k, us, _, _, _, hp, _⟩ := unfoldDefinition_head hz; rw [hf] at hp; exact nomatch hp
    | nat _ hz => obtain ⟨k, us, hp, _⟩ := reduceNat_head hz; rw [hf] at hp; exact nomatch hp

/-- What stops after a β step stops before it. -/
theorem Stops.adm {e e' : Expr} (h : Adm cfg eager env d e e') (hs : Stops G cfg eager env d e') :
    Stops G cfg eager env d e := by
  refine .intro ⟨fun p as he => ⟨none, iotaRec_none_of_head fun c us hp => ?_⟩,
    fun _ => ⟨none, reduceNat_none_of_head fun c us hf => absurd hf (h.head c us)⟩, fun sn i pe as he => ?_⟩
    fun z hz => ?_
  · exact h.head c us (by rw [he, getAppFn_mkAppN, hp])
  · subst he
    rcases h.spine_inv with ⟨f', hf, rfl⟩ | ⟨_, _, _, _, h, _⟩
    · cases hf with
      | projArg _ h' =>
        obtain ⟨pe₀, c, hc, hm⟩ := hs.here.proj _ _ _ _ rfl
        exact ⟨pe₀, c, hc, hm.expand (.step h' (.refl _))⟩
    · exact nomatch h
  · rcases hz with hz | hz
    · cases h.det hz; exact hs
    · exact hs.next (.inr (.head (h.commute hz)))

/-- **What a term that stops reduces as stops.** -/
theorem Stops.meets {t q : Expr} (h : Stops G cfg eager env d t) (hr : Meets cfg eager env d t q) :
    Stops G cfg eager env d q := by
  obtain ⟨x, hr, hx⟩ := hr
  have h := h.reds hr
  clear hr
  induction hx with
  | refl => exact h
  | step h' _ ih => exact .adm h' (ih h)

/-- **Progress comes to an end** where the term stops. -/
theorem Stops.acc {e : Expr} (h : Stops G cfg eager env d e) :
    Acc (fun q t => Prog cfg eager env d t q) e := by
  -- at every term on a β chain to a reduct
  suffices H : ∀ x, Stops G cfg eager env d x → ∀ y, WReds cfg eager env d x y →
      ∀ q, Adms cfg eager env d q y → Acc (fun q t => Prog cfg eager env d t q) q from
    H e h e (.refl _) e (.refl _)
  intro x hx
  induction hx with
  | @intro x _ _ ih =>
  intro y hy q hq
  -- past the first step: the induction hypothesis
  have later : ∀ {z u q' : Expr}, Step cfg eager env d x z → WReds cfg eager env d z u →
      Adms cfg eager env d q' u → Acc (fun q t => Prog cfg eager env d t q) q' :=
    fun hz hu hq' => ih _ hz _ hu _ hq'
  cases hy with
  | step hz hy => exact later hz hy hq
  | refl =>
    induction hq with
    | refl q =>
      refine .intro _ fun q' h => ?_
      rcases h with ⟨z, z', u, hz, hr, hu, hq'⟩ | ⟨t', h, h'⟩
      · cases hz with
        | refl => exact later (.inr hr) hu hq'
        | step hz hz' => exact later (.inl hz) (hz'.reds.trans (.step (.inr hr) hu)) hq'
      · exact later (.inl h) h'.reds (.refl _)
    | @step q q₁ x hq hq₁ ihq =>
      have ihq := ihq ‹_› ‹_› ih later
      refine .intro _ fun q' h => ?_
      rcases h with ⟨z, z', u, hz, hr, hu, hq'⟩ | ⟨t', h, h'⟩
      · rcases (Adms.step hq hq₁).total hz with hx | hx
        · cases hx with
          | refl => exact later (.inr hr) hu hq'
          | step hz hz' => exact later (.inl hz) (hz'.reds.trans (.step (.inr hr) hu)) hq'
        · exact later (.inr (hx.commute hr)) hu hq'
      · cases hq.det h
        cases h' with
        | refl => exact ihq
        | step h h' => exact ihq.inv (.inr ⟨_, h, h'⟩)

/-- `whnfCore`'s answer `v` for `e`, for the reduction: whatever the arguments, `e` applied to them
stops where `v` does. -/
structure CoreStops (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat)
    (e v : Expr) : Prop where
  nf : HeadNF cfg G env false d v
  /-- a scrutinee it is stuck on stops -/
  scrut : ∀ sn i pe, v.getAppFn = .proj sn i pe → Stops G cfg eager env d pe
  stops : ∀ as, Stops G cfg eager env d (Expr.mkAppN v as) → Stops G cfg eager env d (Expr.mkAppN e as)

/-- **An ι-redex stops** where its reduct does. -/
theorem Stops.iota (hle : G ⊑ pureFns cfg eager env) {e r : Expr} {as : List Expr}
    (h : iotaRec cfg G env d e = .ok (some r)) (hs : Stops G cfg eager env d (Expr.mkAppN r as)) :
    Stops G cfg eager env d (Expr.mkAppN e as) := by
  obtain ⟨c, us, cv, mI, rP, isK, rules, hf, hc, hl⟩ := iotaRec_redex h
  -- at any other length the ι step does not fire
  have other : ∀ (r : CoreFns) (p : Expr), p.getAppFn = .const c us → p.getAppArgs.length ≠ mI + 1 →
      iotaRec cfg r env d p = .ok none := fun r p hp hn =>
    iotaRec_none fun c' us' cv' mI' rP' isK' rules' hf' hc' => by
      rw [hp] at hf'; injection hf' with h₁ _
      rw [← h₁, hc] at hc'; injection Option.some.inj hc' with _ h₂
      rw [← h₂]; exact hn
  have hfs : ∀ p bs, Expr.mkAppN e as = Expr.mkAppN p bs → p.getAppFn = .const c us := fun p bs he => by
    have := congrArg getAppFn he
    rw [getAppFn_mkAppN, getAppFn_mkAppN, hf] at this; exact this.symm
  -- a prefix of `e`'s length is `e`
  have hpe : ∀ p bs, Expr.mkAppN e as = Expr.mkAppN p bs → p.getAppArgs.length = mI + 1 →
      p = e ∧ bs = as := fun p bs he hp => by
    have := congrArg getAppArgs he
    rw [getAppArgs_mkAppN, getAppArgs_mkAppN] at this
    obtain ⟨h₁, h₂⟩ := List.append_inj this (by rw [hl, hp])
    refine ⟨?_, h₂.symm⟩
    rw [← mkAppN_getApp p, ← mkAppN_getApp e, h₁, hfs p bs he, hf]
  have hfire := iota_le hle h
  refine .intro ⟨fun p bs he => ?_, fun hn => ?_, fun sn i pe bs he => ?_⟩ fun z hz => ?_
  · by_cases hp : p.getAppArgs.length = mI + 1
    · rw [(hpe p bs he hp).1]; exact ⟨_, h⟩
    · exact ⟨none, other G p (hfs p bs he) hp⟩
  · rw [hn e as rfl] at hfire; exact nomatch hfire
  · exact nomatch hfs _ bs he
  · rcases hz with hz | hz
    · exact absurd (by rw [getAppFn_mkAppN, hf]) (hz.head c us)
    cases hz with
    | head hz =>
      have key : ∀ {t z : Expr}, HeadRed cfg eager env d t z → ∀ bs, Expr.mkAppN e as = Expr.mkAppN t bs →
          Expr.mkAppN z bs = Expr.mkAppN r as := by
        intro t
        induction t with
        | app f a ihf _ =>
          intro z hz bs he
          cases hz with
          | iota hi =>
            by_cases hp : (Expr.app f a).getAppArgs.length = mI + 1
            · obtain ⟨h₁, h₂⟩ := hpe _ bs he hp
              rw [h₁, iota_le hle h] at hi
              cases hi; rw [h₂]
            · rw [other _ _ (hfs _ bs he) hp] at hi; exact nomatch hi
          | app hf' => exact ihf hf' (a :: bs) he
        | const n vs =>
          intro z hz bs he
          cases hz with
          | iota hi =>
            by_cases hp : (Expr.const n vs).getAppArgs.length = mI + 1
            · simp [getAppArgs] at hp
            · rw [other _ _ (hfs _ bs he) hp] at hi; exact nomatch hi
        | _ => intro z _ bs he; exact nomatch hfs _ bs he
      have := key hz [] rfl
      rw [show Expr.mkAppN z [] = z from rfl] at this
      exact this ▸ hs
    | delta hz =>
      obtain ⟨k, us', cv', v, hint, hp, hk⟩ := unfoldDefinition_head hz
      rw [getAppFn_mkAppN, hf] at hp; injection hp with h₁ _
      rw [← h₁, hc] at hk; exact nomatch hk
    | nat hc _ => rw [(headNF_of_whnfCore hc).iota e as rfl] at hfire; exact nomatch hfire

/-- **Where `whnfCore`'s body answers, its term stops where the answer does**, whatever the arguments. -/
theorem coreStops_of_body (hμ : cfg.mode.verifiedChecks = true)
    (hle : G ⊑ pureFns cfg eager env) {G' : CoreFns} (hle' : G' ⊑ G)
    (hC : ∀ {d e v}, G'.whnfCore false d e = .ok v → CoreStops G cfg eager env d e v)
    (hW : ∀ {d e v}, G'.whnf d e = .ok v → Stops G cfg eager env d e) {e v : Expr}
    (h : whnfCoreBody cfg G' env false d e = .ok v) : CoreStops G cfg eager env d e v := by
  cases e with
  | bvar => exact nomatch h
  | app f a =>
    rw [whnfCoreBody_app] at h
    obtain ⟨f', hf, h⟩ := bind_ok h
    have hf := hC hf
    unfold appStep at h
    split at h
    · rename_i ty b _
      have hb := hC h
      refine ⟨hb.nf, hb.scrut, fun as hs => hf.stops (a :: as) ?_⟩
      refine .of_head (f := .lam ty b) (as := a :: as) (fun c us h => ?_) (fun sn i pe h => ?_)
        (fun z hz => ?_) fun z hz => ?_
      · rw [getAppFn_mkAppN] at h; exact nomatch h
      · rw [getAppFn_mkAppN] at h; exact nomatch h
      · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩
        · cases hf' with
          | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
        · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
          exact nomatch h
      · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h₁, h₂, rfl⟩
        · cases hf'
        · cases h₁; cases h₂; exact hb.stops as hs
    · rename_i hl
      obtain ⟨o, ho, h⟩ := bind_ok h
      have ho := iota_le hle' ho
      cases o with
      | some r =>
        have hr := hC h
        exact ⟨hr.nf, hr.scrut, fun as hs => hf.stops (a :: as) (.iota (e := .app f' a) hle ho (hr.stops as hs))⟩
      | none =>
        cases h
        exact ⟨.app hf.nf hl ho, hf.scrut, fun as hs => hf.stops (a :: as) hs⟩
  | letE ty w b =>
    have hb := hC (e := b.instantiate1 w) h
    refine ⟨hb.nf, hb.scrut, fun as hs => .of_head (fun c us h => ?_) (fun sn i pe h => ?_) (fun z hz => ?_)
      fun z hz => ?_⟩
    · rw [getAppFn_mkAppN] at h; exact nomatch h
    · rw [getAppFn_mkAppN] at h; exact nomatch h
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩
      · cases hf' with
        | zeta => exact hb.stops as hs
        | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
      · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
        exact nomatch h
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h₁, _⟩
      · cases hf'
      · exact nomatch h₁
  | proj sn i pe =>
    have h : (G'.whnf d pe >>= fun c =>
        match reduceProjCore cfg env sn i c with
        | some m => G'.whnfCore false d m
        | none => pure (.proj sn i pe)) = .ok v := h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have hs := hW hw
    have hw := whnf_le hle' hw
    cases hr : reduceProjCore cfg env sn i w with
    | some m =>
      rw [hr] at h
      have hm := hC (e := m) h
      exact ⟨hm.nf, hm.scrut, fun as h' => .proj hμ hle hw
        (fun m' hm' => by rw [hr] at hm'; cases hm'; exact hm.stops as h') hs (.inl rfl)⟩
    | none =>
      rw [hr] at h
      cases h
      exact ⟨.proj (by simpa using hw) hr, fun _ _ _ h => by cases h; exact hs, fun _ h => h⟩
  | sort => cases h; exact ⟨.sort _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | fvar => cases h; exact ⟨.fvar _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | forallE => cases h; exact ⟨.forallE _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | lam => cases h; exact ⟨.lam _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | const => cases h; exact ⟨.const _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | lit => cases h; exact ⟨.lit _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩

/-- A head normal form takes no step at its head but in a stuck projection's scrutinee. -/
theorem HeadNF.headRed (hle : G ⊑ pureFns cfg eager env) {v z : Expr} (h : HeadNF cfg G env false d v)
    (hz : HeadRed cfg eager env d v z) : ∃ sn i pe, v.getAppFn = .proj sn i pe := by
  induction h generalizing z with
  | app hf hl hi ih =>
    cases hz with
    | iota h => rw [iota_le hle hi] at h; exact nomatch h
    | app h => exact ih h
  | @proj sn i pe => exact ⟨sn, i, pe, rfl⟩
  | const n us =>
    cases hz with
    | iota h =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := iotaRec_redex h; simp [getAppArgs] at hl
  | _ =>
    cases hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h

/-- Nor has it a β step but there. -/
theorem HeadNF.adm {v z : Expr} (h : HeadNF cfg G env false d v) (hz : Adm cfg eager env d v z) :
    ∃ sn i pe, v.getAppFn = .proj sn i pe := by
  induction h generalizing z with
  | app hf hl hi ih =>
    cases hz with
    | beta ty b => exact absurd rfl (hl ty b)
    | app h => exact ih h
  | @proj sn i pe => exact ⟨sn, i, pe, rfl⟩
  | _ => cases hz

/-- A term that is stuck but for a constant's unfolding or an operation on literals. -/
theorem Stops.lit (l : Literal) : Stops G cfg eager env d (.lit l) :=
  .of_head (f := .lit l) (as := []) (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun z hz => by
    cases hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [Expr.mkAppN, getAppFn] at hp] at h; exact nomatch h)
    fun z hz => by cases hz

/-- **Where `whnf`'s body answers, its term stops.** -/
theorem stops_of_body (hμ : cfg.mode.verifiedChecks = true)
    (hle : G ⊑ pureFns cfg eager env) {G' : CoreFns} (hle' : G' ⊑ G)
    (hC : ∀ {d e v}, G'.whnfCore false d e = .ok v → CoreStops G cfg eager env d e v)
    (hW : ∀ {d e v}, G'.whnf d e = .ok v → Stops G cfg eager env d e) {e v : Expr}
    (h : whnfBody cfg G' env d e = .ok v) : Stops G cfg eager env d e := by
  unfold whnfBody whnfStep at h
  obtain ⟨e₁, h₁, h⟩ := bind_ok h
  obtain ⟨o, h₂, h⟩ := bind_ok h
  have hc := hC h₁
  have ho := nat_le hle' h₂
  refine hc.stops [] ?_
  show Stops G cfg eager env d e₁
  by_cases hp : ∃ sn i pe, e₁.getAppFn = .proj sn i pe
  · -- a stuck projection
    obtain ⟨sn, i, pe, hf⟩ := hp
    have : HeadNF cfg G env false d e₁.getAppFn := hc.nf.head.2
    rw [hf] at this
    cases this with
    | proj hw hr =>
      rw [← mkAppN_getApp e₁, hf]
      exact .proj hμ hle (by simpa using hw) (fun m hm => by rw [hr] at hm; exact nomatch hm)
        (hc.scrut sn i pe hf) (.inl rfl)
  refine .intro ⟨fun p as he => ⟨none, hc.nf.iota p as he⟩, fun _ => ⟨o, ho⟩, fun sn i pe as he => ?_⟩ fun z hz => ?_
  · exact absurd ⟨sn, i, pe, by rw [he, getAppFn_mkAppN]; rfl⟩ hp
  · rcases hz with hz | hz
    · exact absurd (hc.nf.adm hz) hp
    cases hz with
    | head hz => exact absurd (hc.nf.headRed hle hz) hp
    | delta hz hn =>
      rw [nat_le hle ho] at hn
      cases hn
      dsimp only at h
      rw [hz] at h
      exact hW h
    | nat _ hn =>
      rw [nat_le hle ho] at hn
      cases hn
      dsimp only at h
      split at h
      · rename_i hl
        cases z with
        | lit l => exact .lit l
        | _ => exact absurd hl Bool.false_ne_true
      · exact hW h

end ConLeche
