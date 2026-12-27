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
projection's scrutinee may be reduced in place, and so may a major premise that the recursor head-normalises
first (`MajorAt`); `whnf` does neither, its loops do.

* `Meets t q`: `t` reduces as `q` does, up to β steps from `q`.  Then `t` has `q`'s good answers
  (`Meets.whnfLe`), and `q` stops where `t` does (`Stops.meets`).
* `Prog t q` says so of a `q` that is closer to the end: there is a step that is no β, or `q` has fewer β steps
  to go to a common reduct.  The loops' steps make progress in this sense, or are no further from the end
  (`Reach`), and where `t` stops, progress comes to an end (`Stops.acc`).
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
  | majorArg (hE : LoopEnv env) {f : Expr} (hf : MajorAt env f) {pe pe' : Expr}
      (h : WRed cfg eager env d pe pe') : HeadRed cfg eager env d (.app f pe) (.app f pe')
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

/-- One β step at the head, through projections and major premises.  `hw`: what the projection fires with,
or the ι step's reduct, is not lost. -/
inductive Adm (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | beta (ty b a : Expr) : Adm cfg eager env d (.app (.lam ty b) a) (b.instantiate1 a)
  | app {f f' : Expr} (h : Adm cfg eager env d f f') (a : Expr) :
      Adm cfg eager env d (.app f a) (.app f' a)
  | projArg (hE : LoopEnv env) {sn : Name} {i : Nat} {pe pe' : Expr} (h : Adm cfg eager env d pe pe')
      (hw : ∀ c m, whnf cfg eager env d pe = .ok c → reduceProjCore cfg env sn i c = some m →
        whnf cfg eager env d pe' = .ok c) :
      Adm cfg eager env d (.proj sn i pe) (.proj sn i pe')
  | majorArg (hE : LoopEnv env) {f : Expr} (hf : MajorAt env f) {pe pe' : Expr}
      (h : Adm cfg eager env d pe pe')
      (hw : ∀ r, iotaRec cfg (pureFns cfg eager env) env d (.app f pe) = .ok (some r) →
        iotaRec cfg (pureFns cfg eager env) env d (.app f pe') = .ok (some r)) :
      Adm cfg eager env d (.app f pe) (.app f pe')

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
  | .projArg _ sn i h => .projArg hμ (WRed.whnfLe hμ hE h) sn i
  | .app h a => (HeadRed.whnfLe hμ hE h).app [a]
  | .majorArg _ hf h => .majorArg hE hf (WRed.whnfLe hμ hE h)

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
  | projArg _ _ _ ih => exact .projArg hμ ih.zero _ _
  | majorArg _ hf _ _ ih => exact .majorArg hE hf ih.zero

/-- The other way round, a β step takes nothing away. -/
theorem Adm.whnfGe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : Adm cfg eager env d e e') : WhnfLe cfg eager env d e' e := by
  induction h with
  | beta ty b a => exact .of_core_eq (by
      rw [whnfCore_unfold (e := .app (.lam ty b) a), whnfCoreBody_app, whnfCore_def, whnfCore_lam]; rfl)
  | app _ a ih => exact ih.app [a]
  | projArg _ _ _ ih => exact .projArg hμ ih.zero _ _
  | majorArg _ hf _ _ ih => exact .majorArg hE hf ih.zero

/-- **Backwards**: a good answer of a reduct is the term's. -/
theorem WReds.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : WReds cfg eager env d e e') : WhnfLe₀ cfg eager env d e e' := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    exact (h.elim (fun h => (h.whnfLe hμ hE).zero) fun h => h.whnfLe hμ hE).trans ih

/-- β steps take nothing away. -/
theorem Adms.whnfGe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : Adms cfg eager env d e e') : WhnfLe₀ cfg eager env d e' e := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact ih.trans (h.whnfGe hμ hE).zero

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

/-- What has such a step is headed by a constant only where it is stuck on a major premise. -/
theorem Adm.head_const {e e' : Expr} (h : Adm cfg eager env d e e') : ∀ {c us}, e.getAppFn = .const c us →
    LoopEnv env ∧ ∃ cv mI rP rules, env.find? c = some (.recInfo cv mI rP false rules) ∧
      mI < e.getAppArgs.length := by
  induction h with
  | beta => exact fun h => nomatch h
  | app _ _ ih =>
    intro c us hf
    obtain ⟨hE, cv, mI, rP, rules, hc, hl⟩ := ih hf
    exact ⟨hE, cv, mI, rP, rules, hc, by simp [getAppArgs]; omega⟩
  | projArg => exact fun h => nomatch h
  | majorArg hE hf =>
    intro c us hf'
    obtain ⟨c', us', cv, mI, rP, rules, hfn, hc, hl, _⟩ := hf
    simp only [getAppFn, hfn] at hf'
    injection hf' with h₁ _
    subst h₁
    exact ⟨hE, cv, mI, rP, rules, hc, by simp [getAppArgs, hl]⟩

/-- It keeps such a head. -/
theorem Adm.keeps_head {e e' : Expr} (h : Adm cfg eager env d e e') : ∀ {c us}, e.getAppFn = .const c us →
    e'.getAppFn = e.getAppFn := by
  induction h with
  | beta => exact fun h => nomatch h
  | app _ _ ih => exact fun h => ih h
  | projArg => exact fun h => nomatch h
  | majorArg => exact fun _ => rfl

/-- Before its major premise a recursor has no such step. -/
theorem MajorAt.noAdm {f g : Expr} (hf : MajorAt env f) : ¬ Adm cfg eager env d f g := fun h => by
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, _⟩ := hf
  obtain ⟨-, _, _, _, _, hc', hl'⟩ := h.head_const hfn
  rw [hc] at hc'
  injection Option.some.inj hc' with _ h₂
  omega

/-- What has such a step is no operation on literals. -/
theorem Adm.head_op {e e' : Expr} (h : Adm cfg eager env d e e') : ∀ c us, e.getAppFn = .const c us →
    c ∉ litOpNames ∧ c ≠ natSuccName := fun c us hf => by
  obtain ⟨hE, _, _, _, _, hc, -⟩ := h.head_const hf
  refine ⟨fun hm => ?_, ?_⟩
  · obtain ⟨_, _, _, h⟩ := hE.ops c hm _ hc; exact nomatch h
  · rintro rfl
    obtain ⟨_, _, _, _, h⟩ := hE.succ _ hc; exact nomatch h

/-- Nor does it unfold. -/
theorem Adm.no_delta {e e' z : Expr} (h : Adm cfg eager env d e e') : unfoldDefinition env e ≠ some z := fun hz => by
  obtain ⟨k, us, _, _, _, hf, hk⟩ := unfoldDefinition_head hz
  obtain ⟨-, _, _, _, _, hc, -⟩ := h.head_const hf
  rw [hc] at hk; exact nomatch hk

/-- Where a function has such a step, one more argument makes no ι-redex. -/
theorem Adm.iota_none {r : CoreFns} {f f' : Expr} (h : Adm cfg eager env d f f') (a : Expr) :
    iotaRec cfg r env d (.app f a) = .ok none :=
  iotaRec_none fun c us cv mI rP isK rules hf hc => by
    obtain ⟨-, _, _, _, _, hc', hl⟩ := h.head_const hf
    rw [hc] at hc'
    injection Option.some.inj hc' with _ h₂
    simp only [getAppArgs, List.length_append, List.length_singleton]
    omega

theorem Adm.det {e e₁ : Expr} (h : Adm cfg eager env d e e₁) :
    ∀ {e₂ : Expr}, Adm cfg eager env d e e₂ → e₁ = e₂ := by
  induction h with
  | beta =>
    intro e₂ h
    cases h with
    | beta => rfl
    | app h => cases h
    | majorArg _ hf => exact absurd rfl (hf.noLam _ _)
  | app h _ ih =>
    intro e₂ h'
    cases h' with
    | beta => cases h
    | app h' => rw [ih h']
    | majorArg _ hf => exact absurd h hf.noAdm
  | projArg _ _ _ ih =>
    intro e₂ h'
    cases h' with
    | projArg _ h' => rw [ih h']
  | majorArg _ hf _ _ ih =>
    intro e₂ h'
    cases h' with
    | beta => exact absurd rfl (hf.noLam _ _)
    | app h' => exact absurd h' hf.noAdm
    | majorArg _ _ h' => rw [ih h']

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
  | delta hz => exact absurd hz h.no_delta
  | nat _ hz => rw [reduceNat_none_of_head h.head_op] at hz; exact nomatch hz

/-- A step at the head of a constant's spine is a recursor's, with its major premise. -/
theorem HeadRed.head_rec {c : Name} {us : List Level} : ∀ {t z : Expr}, HeadRed cfg eager env d t z →
    t.getAppFn = .const c us → ∃ cv mI rP isK rules, env.find? c = some (.recInfo cv mI rP isK rules) ∧
      mI < t.getAppArgs.length := by
  intro t
  induction t with
  | app f a ihf _ =>
    intro z hz hf
    cases hz with
    | iota h =>
      obtain ⟨c', us', cv', mI', rP', isK', rules', hf', hc', hl'⟩ := iotaRec_redex h
      rw [hf] at hf'; injection hf' with h₁ _
      exact ⟨_, _, _, _, _, h₁ ▸ hc', by omega⟩
    | app h =>
      obtain ⟨cv, mI, rP, isK, rules, hc, hl⟩ := ihf h hf
      exact ⟨_, _, _, _, _, hc, by simp only [getAppArgs, List.length_append, List.length_singleton]; omega⟩
    | majorArg _ hf' =>
      obtain ⟨c', us', cv', mI', rP', rules', hfn', hc', hl', _⟩ := hf'
      simp only [getAppFn, hfn'] at hf; injection hf with h₁ _
      exact ⟨_, _, _, _, _, h₁ ▸ hc', by simp [getAppArgs, hl']⟩
  | const k vs =>
    intro z hz hf
    cases hz with
    | iota h => obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := iotaRec_redex h; simp [getAppArgs] at h
  | _ => intro z _ hf; exact nomatch hf

/-- Before its major premise a recursor has no step at all. -/
theorem MajorAt.noHead {f g : Expr} (hf : MajorAt env f) : ¬ HeadRed cfg eager env d f g := fun h => by
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, _⟩ := hf
  obtain ⟨_, _, _, _, _, hc', hl'⟩ := h.head_rec hfn
  rw [hc] at hc'
  injection Option.some.inj hc' with _ h₂
  omega

/-- The recursor of a longer spine is not before its major premise again. -/
theorem MajorAt.not_longer {f pe : Expr} (hf : MajorAt env f) (as : List Expr) :
    ¬ MajorAt env (Expr.mkAppN (.app f pe) as) := fun h => by
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, _⟩ := hf
  obtain ⟨c', us', cv', mI', rP', rules', hfn', hc', hl', _⟩ := h
  rw [getAppFn_mkAppN] at hfn'
  simp only [getAppFn, hfn] at hfn'
  injection hfn' with h₁ _
  rw [← h₁, hc] at hc'
  injection Option.some.inj hc' with _ h₂
  rw [getAppArgs_mkAppN] at hl'
  simp only [getAppArgs, List.length_append, List.length_singleton] at hl'
  omega

/-- No ι step at a spine that is still short of its major premise. -/
theorem MajorAt.iota_none {r : CoreFns} {p : Expr} {as : List Expr} (h : MajorAt env (Expr.mkAppN p as)) :
    iotaRec cfg r env d p = .ok none := iotaRec_none fun c us cv mI rP isK rules hp hc => by
  obtain ⟨c', us', cv', mI', rP', rules', hfn', hc', hl', _⟩ := h
  rw [getAppFn_mkAppN, hp] at hfn'
  injection hfn' with h₁ _
  rw [← h₁, hc] at hc'
  injection Option.some.inj hc' with _ h₂
  rw [getAppArgs_mkAppN, List.length_append] at hl'
  omega

/-- A spine that is a recursor's, short of its major premise, is headed by a constant. -/
theorem MajorAt.head {p : Expr} {as : List Expr} (h : MajorAt env (Expr.mkAppN p as)) :
    ∃ c us, p.getAppFn = .const c us := by
  obtain ⟨c', us', _, _, _, _, hfn', _⟩ := h
  rw [getAppFn_mkAppN] at hfn'; exact ⟨_, _, hfn'⟩

/-- Such a step is at a major premise, or at no ι-redex. -/
theorem Adm.at_major {p p' : Expr} (h : Adm cfg eager env d p p') :
    (∃ f pe pe', p = .app f pe ∧ p' = .app f pe' ∧ LoopEnv env ∧ MajorAt env f ∧ Adm cfg eager env d pe pe') ∨
      ∀ r, iotaRec cfg r env d p = .ok none := by
  cases h with
  | beta => exact .inr fun _ => iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp
  | app h a => exact .inr fun _ => h.iota_none a
  | projArg => exact .inr fun _ => iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp
  | majorArg hE hf h => exact .inl ⟨_, _, _, rfl, rfl, hE, hf, h⟩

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
    | majorArg _ hf => exact absurd rfl (hf.noLam _ _)
  | @app f f' h a ih =>
    intro z hz
    cases (h.app a).headRed hz with
    | iota hi => rw [h.iota_none] at hi; exact nomatch hi
    | app hf => exact .app (ih (.head hf)) a
    | majorArg _ hf => exact absurd h hf.noAdm
  | @projArg hE sn i pe pe' h hw ih =>
    intro z hz
    cases (Adm.projArg hE h hw).headRed hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
    | proj hc hr => exact .proj (hw _ _ hc hr) hr
    | projArg _ _ _ hs => exact .projArg hE _ _ (.head (ih hs))
  | @majorArg hE f hf pe pe' h hw ih =>
    intro z hz
    cases (Adm.majorArg hE hf h hw).headRed hz with
    | iota h => exact .iota (hw _ h)
    | app h => exact absurd h hf.noHead
    | majorArg _ _ hs => exact .majorArg hE hf (.head (ih hs))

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

/-- `n` β steps at the head. -/
@[expose] def AdmsN (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Nat → Expr → Expr → Prop
  | 0, e, x => e = x
  | n + 1, e, x => ∃ e', Adm cfg eager env d e e' ∧ AdmsN cfg eager env d n e' x

/-- `t` and `q` are `n` and `m` β steps from a common reduct. -/
@[expose] def Joins (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (n m : Nat) (t q : Expr) : Prop :=
  ∃ x, AdmsN cfg eager env d n t x ∧ AdmsN cfg eager env d m q x

/-- **Progress from `t` to `q`**: a step that is no β, or β steps alone, of which `q` has fewer to go.  (`q` need
not be a reduct of `t`: a body that is normalised under a λ is not one of the body.) -/
@[expose] def Prog (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  Strict cfg eager env d t q ∨ ∃ n m, m < n ∧ Joins cfg eager env d n m t q

/-- Progress, or no fewer steps to go. -/
@[expose] def Reach (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  Strict cfg eager env d t q ∨ ∃ n m, m ≤ n ∧ Joins cfg eager env d n m t q

theorem AdmsN.adms : ∀ {n : Nat} {t x : Expr}, AdmsN cfg eager env d n t x → Adms cfg eager env d t x
  | 0, _, _, h => by cases h; exact .refl _
  | _ + 1, _, _, ⟨_, h, h'⟩ => .step h h'.adms

theorem Adms.count {t x : Expr} (h : Adms cfg eager env d t x) : ∃ n, AdmsN cfg eager env d n t x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step h _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, _, h, ih⟩

theorem AdmsN.trans : ∀ {n m : Nat} {t x y : Expr}, AdmsN cfg eager env d n t x →
    AdmsN cfg eager env d m x y → AdmsN cfg eager env d (n + m) t y
  | 0, m, _, _, _, h, h' => by cases h; rw [Nat.zero_add]; exact h'
  | n + 1, m, _, _, _, ⟨_, h, h₁⟩, h' => by
    rw [Nat.succ_add]; exact ⟨_, h, h₁.trans h'⟩

/-- Two β chains from one term: one goes on where the other ends. -/
theorem AdmsN.total : ∀ {n m : Nat} {e x y : Expr}, AdmsN cfg eager env d n e x →
    AdmsN cfg eager env d m e y → (∃ j, m = n + j ∧ AdmsN cfg eager env d j x y) ∨
      ∃ j, n = m + j ∧ AdmsN cfg eager env d j y x
  | 0, m, _, _, _, h, h' => by cases h; exact .inl ⟨m, by omega, h'⟩
  | n + 1, 0, _, _, _, h, h' => by cases h'; exact .inr ⟨n + 1, by omega, h⟩
  | n + 1, m + 1, _, _, _, ⟨_, h, h₁⟩, ⟨_, h', h₂⟩ => by
    cases h.det h'
    rcases h₁.total h₂ with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · exact .inl ⟨j, by omega, h⟩
    · exact .inr ⟨j, by omega, h⟩

/-- The steps saved add up. -/
theorem Joins.trans {n m n' m' : Nat} {t q r : Expr} (h₁ : Joins cfg eager env d n m t q)
    (h₂ : Joins cfg eager env d n' m' q r) :
    ∃ a b, a + m + m' = b + n + n' ∧ Joins cfg eager env d a b t r := by
  obtain ⟨x, ht, hq⟩ := h₁
  obtain ⟨y, hq', hr⟩ := h₂
  rcases hq.total hq' with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
  · exact ⟨n + j, m', by omega, y, ht.trans h, hr⟩
  · exact ⟨n, m' + j, by omega, x, ht, hr.trans h⟩

theorem Joins.meets {n m : Nat} {t q : Expr} (h : Joins cfg eager env d n m t q) : Meets cfg eager env d t q := by
  obtain ⟨x, h₁, h₂⟩ := h
  exact ⟨x, h₁.adms.reds, h₂.adms⟩

/-- Both sides, one β step before. -/
theorem Joins.step {n m : Nat} {t t' q q' : Expr} (ht : Adm cfg eager env d t t') (hq : Adm cfg eager env d q q')
    (h : Joins cfg eager env d n m t' q') : Joins cfg eager env d (n + 1) (m + 1) t q := by
  obtain ⟨x, h₁, h₂⟩ := h
  exact ⟨x, ⟨_, ht, h₁⟩, ⟨_, hq, h₂⟩⟩

theorem Prog.reach {t q : Expr} (h : Prog cfg eager env d t q) : Reach cfg eager env d t q :=
  h.imp id fun ⟨n, m, h, h'⟩ => ⟨n, m, Nat.le_of_lt h, h'⟩

theorem Strict.prog {t q : Expr} (h : Strict cfg eager env d t q) : Prog cfg eager env d t q := .inl h

/-- What is no progress has as many steps to go. -/
theorem Reach.cases {t q : Expr} (h : Reach cfg eager env d t q) :
    Prog cfg eager env d t q ∨ ∃ n, Joins cfg eager env d n n t q := by
  rcases h with h | ⟨n, m, hle, h⟩
  · exact .inl (.inl h)
  · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact .inl (.inr ⟨n, m, hlt, h⟩)
    · exact .inr ⟨m, h⟩

theorem Strict.single {t q : Expr} (h : WRed cfg eager env d t q) : Strict cfg eager env d t q :=
  ⟨t, q, q, .refl _, h, .refl _, .refl _⟩

theorem Reach.refl (t : Expr) : Reach cfg eager env d t t := .inr ⟨0, 0, Nat.le_refl _, t, rfl, rfl⟩

theorem Adms.reach {t q : Expr} (h : Adms cfg eager env d t q) : Reach cfg eager env d t q := by
  obtain ⟨n, h⟩ := h.count
  exact .inr ⟨n, 0, Nat.zero_le _, q, h, rfl⟩

/-- β steps are progress. -/
theorem Adm.prog {t t' q : Expr} (h : Adm cfg eager env d t t') (h' : Adms cfg eager env d t' q) :
    Prog cfg eager env d t q := by
  obtain ⟨n, h'⟩ := h'.count
  exact .inr ⟨n + 1, 0, Nat.succ_pos _, q, ⟨_, h, h'⟩, rfl⟩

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

theorem Joins.strict {n m : Nat} {t q r : Expr} (h₁ : Joins cfg eager env d n m t q)
    (h₂ : Strict cfg eager env d q r) : Strict cfg eager env d t r := by
  obtain ⟨x, ht, hq⟩ := h₁
  obtain ⟨y, y', w, hy, hr, hs, hw⟩ := h₂
  rcases hq.adms.total hy with h | h
  · exact ⟨y, y', w, ht.adms.trans h, hr, hs, hw⟩
  · exact ⟨x, y', w, ht.adms, h.commute hr, hs, hw⟩

theorem Strict.joins {n m : Nat} {t q r : Expr} (h₁ : Strict cfg eager env d t q)
    (h₂ : Joins cfg eager env d n m q r) : Strict cfg eager env d t r := by
  obtain ⟨x, hq, hr⟩ := h₂
  exact (h₁.adms hq.adms).expand hr.adms

theorem Reach.trans {t q r : Expr} (h₁ : Reach cfg eager env d t q) (h₂ : Reach cfg eager env d q r) :
    Reach cfg eager env d t r := by
  rcases h₁ with h₁ | ⟨n, m, hle, h₁⟩ <;> rcases h₂ with h₂ | ⟨n', m', hle', h₂⟩
  · exact .inl (h₁.trans h₂)
  · exact .inl (h₁.joins h₂)
  · exact .inl (h₁.strict h₂)
  · obtain ⟨a, b, hab, h⟩ := h₁.trans h₂
    exact .inr ⟨a, b, by omega, h⟩

theorem Reach.strict {t q r : Expr} (h₁ : Reach cfg eager env d t q) (h₂ : Strict cfg eager env d q r) :
    Strict cfg eager env d t r := by
  rcases h₁ with h₁ | ⟨_, _, _, h₁⟩
  · exact h₁.trans h₂
  · exact h₁.strict h₂

theorem Strict.reach {t q r : Expr} (h₁ : Strict cfg eager env d t q) (h₂ : Reach cfg eager env d q r) :
    Strict cfg eager env d t r := by
  rcases h₂ with h₂ | ⟨_, _, _, h₂⟩
  · exact h₁.trans h₂
  · exact h₁.joins h₂

theorem Reach.prog {t q r : Expr} (h₁ : Reach cfg eager env d t q) (h₂ : Prog cfg eager env d q r) :
    Prog cfg eager env d t r := by
  rcases h₂ with h₂ | ⟨n', m', hlt, h₂⟩
  · exact .inl (h₁.strict h₂)
  · rcases h₁ with h₁ | ⟨n, m, hle, h₁⟩
    · exact .inl (h₁.joins h₂)
    · obtain ⟨a, b, hab, h⟩ := h₁.trans h₂
      exact .inr ⟨a, b, by omega, h⟩

theorem Prog.trans_reach {t q r : Expr} (h₁ : Prog cfg eager env d t q) (h₂ : Reach cfg eager env d q r) :
    Prog cfg eager env d t r := by
  rcases h₁ with h₁ | ⟨n, m, hlt, h₁⟩
  · exact .inl (h₁.reach h₂)
  · rcases h₂ with h₂ | ⟨n', m', hle, h₂⟩
    · exact .inl (h₁.strict h₂)
    · obtain ⟨a, b, hab, h⟩ := h₁.trans h₂
      exact .inr ⟨a, b, by omega, h⟩

/-- Both sides, one β step before. -/
theorem Reach.step {t t' q q' : Expr} (ht : Adm cfg eager env d t t') (hq : Adm cfg eager env d q q')
    (h : Reach cfg eager env d t' q') : Reach cfg eager env d t q := by
  rcases h with h | ⟨n, m, hle, h⟩
  · exact .inl ((Adms.strict (.step ht (.refl _)) h).expand (.step hq (.refl _)))
  · exact .inr ⟨n + 1, m + 1, Nat.succ_le_succ hle, h.step ht hq⟩

theorem Reach.of_reds {t q : Expr} (h : WReds cfg eager env d t q) : Reach cfg eager env d t q := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    exact Reach.trans (h.elim (fun h => (Adm.prog h (.refl _)).reach) fun h => .inl (.single h)) ih

theorem Reach.meets {t q : Expr} (h : Reach cfg eager env d t q) : Meets cfg eager env d t q := by
  rcases h with ⟨y, y', x, h, hr, hs, hx⟩ | ⟨_, _, _, h⟩
  · exact ⟨x, h.reds.trans (.step (.inr hr) hs), hx⟩
  · exact h.meets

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

/-! ### A projection's scrutinee, a recursor's major premise -/

/-- **`C` is a place whose term is reduced**: a step of a term is one of `C` of it. -/
structure InPlace (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (C : Expr → Expr) : Prop where
  adm : ∀ {t q}, Adm cfg eager env d t q → Adm cfg eager env d (C t) (C q)
  red : ∀ {t q}, WRed cfg eager env d t q → WRed cfg eager env d (C t) (C q)

theorem InPlace.proj (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) (sn : Name) (i : Nat)
    (args : List Expr) : InPlace cfg eager env d fun t => Expr.mkAppN (.proj sn i t) args :=
  ⟨fun h => (Adm.projArg hE h fun c _ hc hr =>
      (h.whnfGe hμ hE).zero c hc (reduceProjCore_good hμ hr)).mkAppN args,
    fun h => .head ((HeadRed.projArg hE sn i h).mkAppN args)⟩

theorem InPlace.major (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {f : Expr} (hf : MajorAt env f)
    (args : List Expr) : InPlace cfg eager env d fun t => Expr.mkAppN (.app f t) args :=
  ⟨fun h => (Adm.majorArg hE hf h fun _ hi => iotaRec_major hE hf (h.whnfGe hμ hE).zero hi).mkAppN args,
    fun h => .head ((HeadRed.majorArg hE hf h).mkAppN args)⟩

variable {C : Expr → Expr}

theorem InPlace.adms (hC : InPlace cfg eager env d C) {q x : Expr} (h : Adms cfg eager env d q x) :
    Adms cfg eager env d (C q) (C x) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hC.adm h) ih

theorem InPlace.reds (hC : InPlace cfg eager env d C) {t q : Expr} (h : WReds cfg eager env d t q) :
    WReds cfg eager env d (C t) (C q) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (h.imp hC.adm hC.red) ih

theorem InPlace.meets (hC : InPlace cfg eager env d C) {t q : Expr} (h : Meets cfg eager env d t q) :
    Meets cfg eager env d (C t) (C q) := by
  obtain ⟨x, h, hx⟩ := h
  exact ⟨_, hC.reds h, hC.adms hx⟩

theorem InPlace.strict (hC : InPlace cfg eager env d C) {t q : Expr} (h : Strict cfg eager env d t q) :
    Strict cfg eager env d (C t) (C q) := by
  obtain ⟨y, y', x, h, hr, hs, hx⟩ := h
  exact ⟨_, _, _, hC.adms h, hC.red hr, hC.reds hs, hC.adms hx⟩

theorem InPlace.admsN (hC : InPlace cfg eager env d C) : ∀ {n : Nat} {t x : Expr}, AdmsN cfg eager env d n t x →
    AdmsN cfg eager env d n (C t) (C x)
  | 0, _, _, h => congrArg C h
  | _ + 1, _, _, ⟨_, h, h'⟩ => ⟨_, hC.adm h, hC.admsN h'⟩

theorem InPlace.reach (hC : InPlace cfg eager env d C) {t q : Expr} (h : Reach cfg eager env d t q) :
    Reach cfg eager env d (C t) (C q) :=
  h.imp hC.strict fun ⟨n, m, hle, x, h₁, h₂⟩ => ⟨n, m, hle, C x, hC.admsN h₁, hC.admsN h₂⟩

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

/-- A step from a spine is one of its function, ι at a longer prefix, or one of a major premise. -/
theorem HeadRed.spine_inv : ∀ {as : List Expr} {f z : Expr}, HeadRed cfg eager env d (Expr.mkAppN f as) z →
    (∃ f', HeadRed cfg eager env d f f' ∧ z = Expr.mkAppN f' as) ∨
    (∃ as₁ as₂ r, as₁ ≠ [] ∧ as = as₁ ++ as₂ ∧
      iotaRec cfg (pureFns cfg eager env) env d (Expr.mkAppN f as₁) = .ok (some r) ∧
      z = Expr.mkAppN r as₂) ∨
    ∃ as₁, MajorAt env (Expr.mkAppN f as₁)
  | [], f, z, h => .inl ⟨z, h, rfl⟩
  | a :: as, f, z, h => by
    rcases HeadRed.spine_inv (as := as) (f := .app f a) h with
      ⟨g, hg, rfl⟩ | ⟨as₁, as₂, r, _, rfl, hr, rfl⟩ | ⟨as₁, h⟩
    · cases hg with
      | iota h => exact .inr (.inl ⟨[a], as, _, by simp, rfl, h, rfl⟩)
      | app hf => exact .inl ⟨_, hf, rfl⟩
      | majorArg _ hf => exact .inr (.inr ⟨[], hf⟩)
    · exact .inr (.inl ⟨a :: as₁, as₂, r, by simp, rfl, hr, rfl⟩)
    · exact .inr (.inr ⟨a :: as₁, h⟩)

/-- A β step from a spine is one of its function, β at its first argument, or one of a major premise. -/
theorem Adm.spine_inv : ∀ {as : List Expr} {f z : Expr}, Adm cfg eager env d (Expr.mkAppN f as) z →
    (∃ f', Adm cfg eager env d f f' ∧ z = Expr.mkAppN f' as) ∨
    (∃ ty b a rest, f = .lam ty b ∧ as = a :: rest ∧ z = Expr.mkAppN (b.instantiate1 a) rest) ∨
    ∃ as₁, MajorAt env (Expr.mkAppN f as₁)
  | [], f, z, h => .inl ⟨z, h, rfl⟩
  | a :: as, f, z, h => by
    rcases Adm.spine_inv (as := as) (f := .app f a) h with ⟨g, hg, rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨as₁, h⟩
    · cases hg with
      | beta ty b => exact .inr (.inl ⟨ty, b, a, as, rfl, rfl, rfl⟩)
      | app hf => exact .inl ⟨_, hf, rfl⟩
      | majorArg _ hf => exact .inr (.inr ⟨[], hf⟩)
    · exact nomatch h
    · exact .inr (.inr ⟨a :: as₁, h⟩)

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

/-- A constructor application, but of `Nat.succ` to one argument: `whnf`'s answer for itself, and a major
premise that the specification does not head-normalise. -/
@[expose] def Leaf (env : Env) (M : Expr) : Prop := isCtorApp env M = true ∧ M.isNatSuccApp = false

/-- `e` is β steps from a constructor application. -/
@[expose] def ToLeaf (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e : Expr) : Prop :=
  ∃ m, Adms cfg eager env d e m ∧ Leaf env m

/-- The specification prepares a major premise that `e` is a reduct of, where major premises are
head-normalised first: a constructor application, or a term whose `whnf` it asks for. -/
@[expose] def MajorAns (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e : Expr) : Prop :=
  ToLeaf cfg eager env d e ∨ ∃ pe₀ x y, G.whnf d pe₀ = .ok x ∧ natMajorToCtor cfg env x = .ok y ∧
    Meets cfg eager env d pe₀ e

/-- The nested runs of `whnf` at `e` answer: at every prefix of the spine the ι step, or the preparation of
a term that the major premise is a reduct of; for the whole term, where no ι step fires, the operation on
literals; and at a projection a term that its scrutinee is a reduct of. -/
structure Local (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    Prop where
  iota : ∀ p as, e = Expr.mkAppN p as → (∃ o, iotaRec cfg G env d p = .ok o) ∨
    ∃ f pe, p = .app f pe ∧ MajorAt env f ∧ MajorAns G cfg eager env d pe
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
  refine .intro ⟨fun p bs he => .inl ⟨none, iotaRec_none_of_head fun c us hf => ?_⟩, fun _ => ⟨none, ?_⟩,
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
  refine .intro ⟨fun p bs he => .inl ⟨none, iotaRec_none_of_head fun c us hp => ?_⟩, fun _ => ⟨none, ?_⟩,
    fun sn' i' pe' bs he => ⟨pe₀, w, hw, ?_⟩⟩ fun z hz => ?_
  · rw [he, getAppFn_mkAppN, hp] at hf; exact nomatch hf
  · exact reduceNat_none_of_head fun c us hp => by rw [hf] at hp; exact nomatch hp
  · rw [he, getAppFn_mkAppN] at hf
    injection hf with _ _ h
    exact h ▸ hr'
  · rcases hz with hz | hz
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, h⟩
      · cases hf' with
        | projArg hE h => exact ih _ (.inl h) (.inr ⟨hE, hr'.trans ⟨_, .step (.inl h) (.refl _), .refl _⟩⟩)
      · exact nomatch h
      · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
    cases hz with
    | head hz =>
      rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩ | ⟨_, h⟩
      rotate_right
      · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
      · cases hf' with
        | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
        | @proj _ _ _ c _ hc hp =>
          have hw₀ : whnf cfg eager env d pe₀ = .ok w := whnf_le hle hw
          have : whnf cfg eager env d pe₀ = .ok c := by
            rcases hr with rfl | ⟨hE, hr⟩
            · exact hc
            · exact hr.whnfLe hμ hE _ hc (reduceProjCore_good hμ hp)
          rw [hw₀] at this
          cases this
          exact hm _ hp
        | projArg hE _ _ h => exact ih _ (.inr h) (.inr ⟨hE, hr'.trans ⟨_, .single h, .refl _⟩⟩)
      · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
        exact nomatch h
    | delta hz => obtain ⟨k, us, _, _, _, hp, _⟩ := unfoldDefinition_head hz; rw [hf] at hp; exact nomatch hp
    | nat _ hz => obtain ⟨k, us, hp, _⟩ := reduceNat_head hz; rw [hf] at hp; exact nomatch hp

/-- A constructor application takes no step. -/
theorem Leaf.noStep (hE : LoopEnv env) {M z : Expr} (hM : Leaf env M) : ¬ Step cfg eager env d M z := by
  obtain ⟨hM, hs⟩ := hM
  have hr := reduceNat_ctor (cfg := cfg) (d := d) (r := pureFns cfg eager env) hE hM hs
  unfold isCtorApp at hM
  split at hM
  rotate_left
  · exact nomatch hM
  rename_i c us hf
  split at hM
  rotate_left
  · exact nomatch hM
  rename_i hc
  rintro (h | h)
  · obtain ⟨-, _, _, _, _, hc', -⟩ := h.head_const hf
    rw [hc] at hc'; exact nomatch hc'
  · cases h with
    | head h =>
      obtain ⟨_, _, _, _, _, hc', -⟩ := h.head_rec hf
      rw [hc] at hc'; exact nomatch hc'
    | delta h =>
      obtain ⟨k, _, _, _, _, hk, hd⟩ := unfoldDefinition_head h
      rw [hf] at hk; injection hk with hk _
      rw [← hk, hc] at hd; exact nomatch hd
    | nat _ h => rw [hr] at h; exact nomatch h

theorem Leaf.toLeaf {M : Expr} (hM : Leaf env M) : ToLeaf cfg eager env d M := ⟨M, .refl _, hM⟩

theorem ToLeaf.adm {t q : Expr} (h : Adm cfg eager env d t q) (hq : ToLeaf cfg eager env d q) :
    ToLeaf cfg eager env d t := by
  obtain ⟨m, hm, hl⟩ := hq; exact ⟨m, .step h hm, hl⟩

/-- Such a term takes β steps alone. -/
theorem ToLeaf.noRed (hE : LoopEnv env) {t z : Expr} (ht : ToLeaf cfg eager env d t) : ¬ WRed cfg eager env d t z :=
  fun h => by
  obtain ⟨m, hm, hl⟩ := ht; exact hl.noStep hE (.inr (hm.commute h))

theorem ToLeaf.step (hE : LoopEnv env) {t z : Expr} (ht : ToLeaf cfg eager env d t) (h : Step cfg eager env d t z) :
    ToLeaf cfg eager env d z := by
  rcases h with h | h
  · obtain ⟨m, hm, hl⟩ := ht
    cases hm with
    | refl => exact absurd (.inl h) (hl.noStep hE)
    | step h' hm => cases h.det h'; exact ⟨m, hm, hl⟩
  · exact absurd h (ht.noRed hE)

theorem ToLeaf.meets (hE : LoopEnv env) {t q : Expr} (ht : ToLeaf cfg eager env d t)
    (h : Meets cfg eager env d t q) : ToLeaf cfg eager env d q := by
  obtain ⟨x, hr, hx⟩ := h
  have hx' : ToLeaf cfg eager env d x := by
    clear hx
    induction hr with
    | refl => exact ht
    | step h _ ih => exact ih (ht.step hE h)
  clear hr
  induction hx with
  | refl => exact hx'
  | step h _ ih => exact .adm h (ih hx')

theorem MajorAns.meets (hE : LoopEnv env) {t q : Expr} (h : MajorAns G cfg eager env d t)
    (hr : Meets cfg eager env d t q) : MajorAns G cfg eager env d q :=
  h.imp (·.meets hE hr) fun ⟨pe₀, x, y, h₁, h₂, h₃⟩ => ⟨pe₀, x, y, h₁, h₂, h₃.trans hr⟩

theorem MajorAns.adm {t q : Expr} (h : Adm cfg eager env d t q) (hq : MajorAns G cfg eager env d q) :
    MajorAns G cfg eager env d t :=
  hq.imp (.adm h) fun ⟨pe₀, x, y, h₁, h₂, h₃⟩ => ⟨pe₀, x, y, h₁, h₂, h₃.expand (.step h (.refl _))⟩

/-- Where the ι step answers, the major premise is prepared. -/
theorem MajorAns.of_iota {f pe : Expr} {o : Option Expr} (hf : MajorAt env f)
    (h : iotaRec cfg G env d (.app f pe) = .ok o) : MajorAns G cfg eager env d pe := by
  obtain ⟨n, rules, hm, -, hp⟩ := iotaRec_congr_major (cfg := cfg) hf G d
  obtain ⟨m, hp, -⟩ := hp _ _ h
  rcases prepareMajor_first_inv hp hm with ⟨h₁, h₂, -⟩ | ⟨x, hx, hy⟩
  · exact .inl (Leaf.toLeaf ⟨h₁, h₂⟩)
  · exact .inr ⟨pe, x, m, hx, hy, .refl _⟩

/-- What stops after a β step stops before it. -/
theorem Stops.adm {e e' : Expr} (h : Adm cfg eager env d e e') (hs : Stops G cfg eager env d e') :
    Stops G cfg eager env d e := by
  refine .intro ⟨fun p as he => ?_, fun _ => ⟨none, reduceNat_none_of_head h.head_op⟩, fun sn i pe as he => ?_⟩
    fun z hz => ?_
  · subst he
    rcases h.spine_inv with ⟨p', hp, rfl⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, h⟩
    · rcases hp.at_major with ⟨f, pe, pe', rfl, rfl, hE, hf, h'⟩ | h
      · refine .inr ⟨f, pe, rfl, hf, .adm h' ?_⟩
        rcases hs.here.iota _ as rfl with ⟨o, ho⟩ | ⟨f₁, pe₁, he, -, ha⟩
        · exact .of_iota hf ho
        · cases he; exact ha
      · exact .inl ⟨none, h G⟩
    · exact .inl ⟨none, iotaRec_none_of_head fun _ _ h => nomatch h⟩
    · exact .inl ⟨none, h.iota_none⟩
  · subst he
    rcases h.spine_inv with ⟨f', hf, rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, h⟩
    · cases hf with
      | projArg _ h' =>
        obtain ⟨pe₀, c, hc, hm⟩ := hs.here.proj _ _ _ _ rfl
        exact ⟨pe₀, c, hc, hm.expand (.step h' (.refl _))⟩
    · exact nomatch h
    · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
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
    -- by the number of β steps to `x`
    replace hq := hq.count
    obtain ⟨c, hq⟩ := hq
    induction c using Nat.strongRecOn generalizing q with
    | ind c ihc =>
    refine .intro _ fun q' h => ?_
    rcases h with ⟨z, z', u, hz, hr, hu, hq'⟩ | ⟨n, m, hlt, z, hz, hq'⟩
    · rcases hq.adms.total hz with hx | hx
      · cases hx with
        | refl => exact later (.inr hr) hu hq'
        | step hz hz' => exact later (.inl hz) (hz'.reds.trans (.step (.inr hr) hu)) hq'
      · exact later (.inr (hx.commute hr)) hu hq'
    · rcases hq.total hz with ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩
      · cases j with
        | zero => cases hx; exact ihc m (by omega) q' hq'
        | succ j => obtain ⟨_, h, h'⟩ := hx; exact later (.inl h) h'.adms.reds hq'.adms
      · exact ihc (m + j) (by omega) q' (hq'.trans hx)

/-- `whnfCore`'s answer `v` for `e`, for the reduction: whatever the arguments, `e` applied to them
stops where `v` does. -/
structure CoreStops (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat)
    (e v : Expr) : Prop where
  nf : HeadNF cfg G env false d v
  /-- a scrutinee it is stuck on stops -/
  scrut : ∀ sn i pe, v.getAppFn = .proj sn i pe → Stops G cfg eager env d pe
  stops : ∀ as, Stops G cfg eager env d (Expr.mkAppN v as) → Stops G cfg eager env d (Expr.mkAppN e as)
  /-- a major premise it is stuck on stops -/
  major : ∀ f pe as, v = Expr.mkAppN (.app f pe) as → MajorAt env f → LoopEnv env → Stops G cfg eager env d pe

/-- A constructor application stops. -/
theorem Leaf.stops (hE : LoopEnv env) {M : Expr} (hM : Leaf env M) : Stops G cfg eager env d M := by
  have hc := hM.1
  unfold isCtorApp at hc
  split at hc
  rotate_left
  · exact nomatch hc
  rename_i c us hf
  split at hc
  rotate_left
  · exact nomatch hc
  rename_i hc
  refine .intro ⟨fun p as hp => .inl ⟨none, iotaRec_none fun c' us' cv' mI rP isK rules hf' hc' => ?_⟩,
    fun _ => ⟨none, reduceNat_ctor hE hM.1 hM.2⟩, fun sn i pe as hp => ?_⟩ fun z h => absurd h (hM.noStep hE)
  · rw [hp, getAppFn_mkAppN, hf'] at hf; injection hf with h _
    subst h; rw [hc] at hc'; exact nomatch hc'
  · rw [hp, getAppFn_mkAppN] at hf; exact nomatch hf

theorem ToLeaf.stops (hE : LoopEnv env) {M : Expr} (hM : ToLeaf cfg eager env d M) :
    Stops G cfg eager env d M := by
  obtain ⟨m, hm, hl⟩ := hM
  induction hm with
  | refl => exact hl.stops hE
  | step h _ ih => exact .adm h (ih hl)

/-- One step from a recursor with its major premise `pe`, whose other parts stop. -/
theorem Stops.major_step {f pe : Expr} {as : List Expr} (hf : MajorAt env f)
    (ha : (∃ o, iotaRec cfg G env d (.app f pe) = .ok o) ∨ MajorAns G cfg eager env d pe)
    (hi : ∀ r, iotaRec cfg (pureFns cfg eager env) env d (.app f pe) = .ok (some r) →
      Stops G cfg eager env d (Expr.mkAppN r as))
    (hn : (∀ p bs, Expr.mkAppN (.app f pe) as = Expr.mkAppN p bs →
      iotaRec cfg (pureFns cfg eager env) env d p = .ok none) →
      ∃ o, reduceNat cfg G env d (Expr.mkAppN (.app f pe) as) = .ok o)
    (hnat : ∀ r, whnfCore cfg eager env d (Expr.mkAppN (.app f pe) as) = .ok (Expr.mkAppN (.app f pe) as) →
      reduceNat cfg (pureFns cfg eager env) env d (Expr.mkAppN (.app f pe) as) = .ok (some r) →
        Stops G cfg eager env d r)
    (next : ∀ pe', LoopEnv env → Step cfg eager env d pe pe' →
      Stops G cfg eager env d (Expr.mkAppN (.app f pe') as)) :
    Stops G cfg eager env d (Expr.mkAppN (.app f pe) as) := by
  have hf₀ := hf
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, _⟩ := hf₀
  have hfs : ∀ p bs, Expr.mkAppN (.app f pe) as = Expr.mkAppN p bs → p.getAppFn = .const c us := fun p bs he => by
    have := congrArg getAppFn he
    rw [getAppFn_mkAppN, getAppFn_mkAppN] at this
    simp only [getAppFn, hfn] at this; exact this.symm
  -- at any other length the ι step does not fire
  have other : ∀ (r : CoreFns) (p : Expr), p.getAppFn = .const c us → p.getAppArgs.length ≠ mI + 1 →
      iotaRec cfg r env d p = .ok none := fun r p hp hn =>
    iotaRec_none fun c' us' cv' mI' rP' isK' rules' hf' hc' => by
      rw [hp] at hf'; injection hf' with h₁ _
      rw [← h₁, hc] at hc'; injection Option.some.inj hc' with _ h₂
      rw [← h₂]; exact hn
  refine .intro ⟨fun p bs he => ?_, hn, fun sn i pe' bs he => nomatch hfs _ bs he⟩ fun z hz => ?_
  · by_cases hp : p.getAppArgs.length = mI + 1
    · -- the prefix is the recursor with its major premise
      have h₁ := congrArg getAppArgs he
      rw [getAppArgs_mkAppN, getAppArgs_mkAppN] at h₁
      obtain ⟨h₁, -⟩ := List.append_inj h₁ (by simp [getAppArgs, hl, hp])
      have hpe : p = .app f pe := by
        rw [← mkAppN_getApp p, ← mkAppN_getApp (.app f pe), h₁, hfs p bs he]; simp only [getAppFn, hfn]
      subst hpe
      exact ha.imp id fun h => ⟨f, pe, rfl, hf, h⟩
    · exact .inl ⟨none, other G p (hfs p bs he) hp⟩
  rcases hz with hz | hz
  · rcases hz.spine_inv with ⟨g, hg, rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, h⟩
    · cases hg with
      | beta => exact absurd rfl (hf.noLam _ _)
      | app h => exact absurd h hf.noAdm
      | majorArg hE _ h => exact next _ hE (.inl h)
    · exact nomatch h
    · exact absurd h (hf.not_longer _)
  cases hz with
  | head hz =>
    rcases hz.spine_inv with ⟨g, hg, rfl⟩ | ⟨as₁, as₂, r, has, _, h, _⟩ | ⟨_, h⟩
    · cases hg with
      | iota h => exact hi _ h
      | app h => exact absurd h hf.noHead
      | majorArg hE _ h => exact next _ hE (.inr h)
    · rw [other _ _ (by rw [getAppFn_mkAppN]; simpa only [getAppFn] using hfn) (by
        have := List.length_pos_iff.mpr has
        rw [getAppArgs_mkAppN]; simp only [getAppArgs, List.length_append, List.length_singleton, hl]; omega)] at h
      exact nomatch h
    · exact absurd h (hf.not_longer _)
  | delta hz =>
    obtain ⟨k, us', cv', v, hint, hp, hk⟩ := unfoldDefinition_head hz
    rw [hfs _ [] rfl] at hp; injection hp with h₁ _
    rw [← h₁, hc] at hk; exact nomatch hk
  | nat hc h => exact hnat _ hc h

/-- **A recursor with its major premise stops** where the specification's ι step answers, its reduct stops,
and the major premise does. -/
theorem Stops.major (hμ : cfg.mode.verifiedChecks = true) {f pe₀ : Expr} {as : List Expr} (hf : MajorAt env f)
    (h₀ : ∃ o, iotaRec cfg G env d (.app f pe₀) = .ok o)
    (hi : ∀ r, iotaRec cfg (pureFns cfg eager env) env d (.app f pe₀) = .ok (some r) →
      Stops G cfg eager env d (Expr.mkAppN r as))
    (hn : (∀ p bs, Expr.mkAppN (.app f pe₀) as = Expr.mkAppN p bs →
      iotaRec cfg (pureFns cfg eager env) env d p = .ok none) →
      ∃ o, reduceNat cfg G env d (Expr.mkAppN (.app f pe₀) as) = .ok o)
    (hnat : ∀ r, whnfCore cfg eager env d (Expr.mkAppN (.app f pe₀) as) = .ok (Expr.mkAppN (.app f pe₀) as) →
      reduceNat cfg (pureFns cfg eager env) env d (Expr.mkAppN (.app f pe₀) as) = .ok (some r) →
        Stops G cfg eager env d r)
    (hs : LoopEnv env → Stops G cfg eager env d pe₀) :
    Stops G cfg eager env d (Expr.mkAppN (.app f pe₀) as) := by
  by_cases hE : LoopEnv env
  rotate_left
  · exact .major_step hf (.inl h₀) hi hn hnat fun _ h => absurd h hE
  obtain ⟨o, h₀⟩ := h₀
  have ha₀ : MajorAns G cfg eager env d pe₀ := .of_iota hf h₀
  -- no operation on literals is a recursor
  have hop : ∀ (r : CoreFns) (pe : Expr), reduceNat cfg r env d (Expr.mkAppN (.app f pe) as) = .ok none :=
    fun r pe => reduceNat_none_of_head fun c' us' hf' => by
      obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, _⟩ := hf
      rw [getAppFn_mkAppN] at hf'
      simp only [getAppFn, hfn] at hf'; injection hf' with h₁ _
      subst h₁
      refine ⟨fun hm => ?_, ?_⟩
      · obtain ⟨_, _, _, h⟩ := hE.ops c hm _ hc; exact nomatch h
      · rintro rfl
        obtain ⟨_, _, _, _, h⟩ := hE.succ _ hc; exact nomatch h
  suffices H : ∀ pe, Stops G cfg eager env d pe → Meets cfg eager env d pe₀ pe →
      Stops G cfg eager env d (Expr.mkAppN (.app f pe) as) from H pe₀ (hs hE) (.refl _)
  intro pe hs
  induction hs with
  | @intro pe _ _ ih =>
  intro hr
  refine .major_step hf (.inr (ha₀.meets hE hr)) (fun r h => hi r ?_) (fun _ => ⟨none, hop _ _⟩)
    (fun r _ h => by rw [hop] at h; exact nomatch h) fun pe' _ h => ih _ h (hr.trans ⟨_, .step h (.refl _), .refl _⟩)
  exact iotaRec_major hE hf (hr.whnfLe hμ hE) h

/-- **An ι-redex stops** where its reduct does, and its major premise. -/
theorem Stops.iota (hμ : cfg.mode.verifiedChecks = true) (hle : G ⊑ pureFns cfg eager env) {e r : Expr}
    {as : List Expr} (h : iotaRec cfg G env d e = .ok (some r)) (hs : Stops G cfg eager env d (Expr.mkAppN r as))
    (hm : ∀ f pe, e = .app f pe → MajorAt env f → LoopEnv env → Stops G cfg eager env d pe) :
    Stops G cfg eager env d (Expr.mkAppN e as) := by
  have hfire := iota_le hle h
  have hno : ¬ ∀ p bs, Expr.mkAppN e as = Expr.mkAppN p bs →
      iotaRec cfg (pureFns cfg eager env) env d p = .ok none := fun hn => by
    rw [hn e as rfl] at hfire; exact nomatch hfire
  have hnat : ∀ z, whnfCore cfg eager env d (Expr.mkAppN e as) ≠ .ok z ∨ z ≠ Expr.mkAppN e as := fun z =>
    Classical.or_iff_not_imp_left.mpr fun hc hz => hno fun p bs hp =>
      (headNF_of_whnfCore (hz ▸ Classical.not_not.mp hc)).iota p bs hp
  by_cases hmaj : ∃ f pe, e = .app f pe ∧ MajorAt env f
  · obtain ⟨f, pe, rfl, hf⟩ := hmaj
    refine .major hμ hf ⟨_, h⟩ (fun r' h' => ?_) (fun hn => absurd hn hno)
      (fun _ hc _ => absurd hc ((hnat _).resolve_right fun h => h rfl)) (hm f pe rfl hf)
    rw [hfire] at h'; cases h'; exact hs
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
  have hlong : ∀ as₁, ¬ MajorAt env (Expr.mkAppN e as₁) := fun as₁ h => by
    obtain ⟨c', us', cv', mI', rP', rules', hfn', hc', hl', _⟩ := h
    rw [getAppFn_mkAppN, hf] at hfn'; injection hfn' with h₁ _
    rw [← h₁, hc] at hc'; injection Option.some.inj hc' with _ h₂
    rw [getAppArgs_mkAppN, List.length_append] at hl'; omega
  refine .intro ⟨fun p bs he => .inl ?_, fun hn => absurd hn hno, fun sn i pe bs he => nomatch hfs _ bs he⟩
    fun z hz => ?_
  · by_cases hp : p.getAppArgs.length = mI + 1
    · have h₁ := congrArg getAppArgs he
      rw [getAppArgs_mkAppN, getAppArgs_mkAppN] at h₁
      obtain ⟨h₁, -⟩ := List.append_inj h₁ (by rw [hl, hp])
      rw [← mkAppN_getApp p, ← h₁, hfs p bs he, ← hf, mkAppN_getApp]; exact ⟨_, h⟩
    · exact ⟨none, other G p (hfs p bs he) hp⟩
  rcases hz with hz | hz
  · rcases hz.spine_inv with ⟨g, hg, rfl⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, h⟩
    · rcases hg.at_major with ⟨f, pe, _, rfl, _, _, h, _⟩ | h
      · exact absurd ⟨f, pe, rfl, h⟩ hmaj
      · rw [h] at hfire; exact nomatch hfire
    · exact nomatch hf
    · exact absurd h (hlong _)
  cases hz with
  | head hz =>
    rcases hz.spine_inv with ⟨g, hg, rfl⟩ | ⟨as₁, as₂, r', has, _, h', _⟩ | ⟨_, h⟩
    · cases hg with
      | iota h' => rw [hfire] at h'; cases h'; exact hs
      | app h' =>
        obtain ⟨_, _, _, _, _, hc', hl'⟩ := h'.head_rec hf
        rw [hc] at hc'; injection Option.some.inj hc' with _ h₂
        simp only [getAppArgs, List.length_append, List.length_singleton] at hl
        omega
      | majorArg _ h' => exact absurd ⟨_, _, rfl, h'⟩ hmaj
      | _ => exact nomatch hf
    · rw [other _ _ (by rw [getAppFn_mkAppN]; exact hf) (by
        have := List.length_pos_iff.mpr has
        rw [getAppArgs_mkAppN, List.length_append, hl]; omega)] at h'
      exact nomatch h'
    · exact absurd h (hlong _)
  | delta hz =>
    obtain ⟨k, us', cv', v, hint, hp, hk⟩ := unfoldDefinition_head hz
    rw [getAppFn_mkAppN, hf] at hp; injection hp with h₁ _
    rw [← h₁, hc] at hk; exact nomatch hk
  | nat hc _ => exact absurd hc ((hnat _).resolve_right fun h => h rfl)

/-- Nothing but a recursor's spine is stuck on a major premise. -/
theorem no_major {v : Expr} (hv : ∀ c us, v.getAppFn ≠ .const c us) {P : Expr → Prop} :
    ∀ f pe as, v = Expr.mkAppN (.app f pe) as → MajorAt env f → LoopEnv env → P pe := fun f pe as h hf _ => by
  obtain ⟨c, us, _, _, _, _, hfn, _⟩ := hf
  refine absurd ?_ (hv c us)
  rw [h, getAppFn_mkAppN]; exact hfn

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
    -- the major premise, where the ι step is asked for
    have hm : ∀ {o}, iotaRec cfg G' env d (.app f' a) = .ok o → MajorAt env f' → LoopEnv env →
        Stops G cfg eager env d a := fun {o} hi hf hE => by
      obtain ⟨n, rules, hm, -, hp⟩ := iotaRec_congr_major (cfg := cfg) hf G' d
      obtain ⟨m, hp, -⟩ := hp _ _ hi
      rcases prepareMajor_first_inv hp hm with ⟨h₁, h₂, -⟩ | ⟨x, hx, -⟩
      · exact Leaf.stops hE ⟨h₁, h₂⟩
      · exact hW hx
    unfold appStep at h
    split at h
    · rename_i ty b _
      have hb := hC h
      refine ⟨hb.nf, hb.scrut, fun as hs => hf.stops (a :: as) ?_, hb.major⟩
      refine .of_head (f := .lam ty b) (as := a :: as) (fun c us h => ?_) (fun sn i pe h => ?_)
        (fun z hz => ?_) fun z hz => ?_
      · rw [getAppFn_mkAppN] at h; exact nomatch h
      · rw [getAppFn_mkAppN] at h; exact nomatch h
      · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩ | ⟨_, h⟩
        rotate_right
        · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
        · cases hf' with
          | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
        · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
          exact nomatch h
      · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h₁, h₂, rfl⟩ | ⟨_, h⟩
        · cases hf'
        · cases h₁; cases h₂; exact hb.stops as hs
        · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
    · rename_i hl
      obtain ⟨o, ho, h⟩ := bind_ok h
      have hm := hm ho
      have ho := iota_le hle' ho
      cases o with
      | some r =>
        have hr := hC h
        exact ⟨hr.nf, hr.scrut, fun as hs => hf.stops (a :: as) (.iota (e := .app f' a) hμ hle ho
          (hr.stops as hs) fun f pe h => by cases h; exact hm), hr.major⟩
      | none =>
        cases h
        refine ⟨.app hf.nf hl ho, hf.scrut, fun as hs => hf.stops (a :: as) hs, fun f pe as he => ?_⟩
        rcases List.eq_nil_or_concat as with rfl | ⟨bs, b, rfl⟩
        · cases he; exact hm
        · rw [List.concat_eq_append, Expr.mkAppN_append] at he
          cases he; exact hf.major f pe bs rfl
  | letE ty w b =>
    have hb := hC (e := b.instantiate1 w) h
    refine ⟨hb.nf, hb.scrut, fun as hs => .of_head (fun c us h => ?_) (fun sn i pe h => ?_) (fun z hz => ?_)
      fun z hz => ?_, hb.major⟩
    · rw [getAppFn_mkAppN] at h; exact nomatch h
    · rw [getAppFn_mkAppN] at h; exact nomatch h
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩ | ⟨_, h⟩
      rotate_right
      · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
      · cases hf' with
        | zeta => exact hb.stops as hs
        | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
      · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
        exact nomatch h
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h₁, _⟩ | ⟨_, h⟩
      · cases hf'
      · exact nomatch h₁
      · obtain ⟨_, _, h⟩ := h.head; exact nomatch h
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
        (fun m' hm' => by rw [hr] at hm'; cases hm'; exact hm.stops as h') hs (.inl rfl), hm.major⟩
    | none =>
      rw [hr] at h
      cases h
      exact ⟨.proj (by simpa using hw) hr, fun _ _ _ h => by cases h; exact hs, fun _ h => h,
        no_major (by simp [getAppFn])⟩
  | sort => cases h; exact ⟨.sort _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h,
      no_major (by simp [getAppFn])⟩
  | fvar => cases h; exact ⟨.fvar _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h,
      no_major (by simp [getAppFn])⟩
  | forallE => cases h; exact ⟨.forallE _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h,
      no_major (by simp [getAppFn])⟩
  | lam => cases h; exact ⟨.lam _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h,
      no_major (by simp [getAppFn])⟩
  | const =>
    cases h
    refine ⟨.const _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h, fun f pe as h => ?_⟩
    have := congrArg getAppArgs h
    rw [getAppArgs_mkAppN] at this
    simp [getAppArgs] at this
  | lit => cases h; exact ⟨.lit _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h,
      no_major (by simp [getAppFn])⟩

/-- What a head normal form is stuck on, where that can be reduced in place. -/
@[expose] def StuckOn (env : Env) (v : Expr) : Prop :=
  (∃ sn i pe, v.getAppFn = .proj sn i pe) ∨ ∃ f pe as, v = Expr.mkAppN (.app f pe) as ∧ MajorAt env f

theorem StuckOn.app {v : Expr} (h : StuckOn env v) (a : Expr) : StuckOn env (.app v a) :=
  h.imp id fun ⟨f, pe, as, h, hf⟩ => ⟨f, pe, as ++ [a], by rw [h, Expr.mkAppN_append]; rfl, hf⟩

/-- A head normal form takes no step at its head but in place. -/
theorem HeadNF.headRed (hle : G ⊑ pureFns cfg eager env) {v z : Expr} (h : HeadNF cfg G env false d v)
    (hz : HeadRed cfg eager env d v z) : StuckOn env v := by
  induction h generalizing z with
  | app hf hl hi ih =>
    cases hz with
    | iota h => rw [iota_le hle hi] at h; exact nomatch h
    | app h => exact (ih h).app _
    | majorArg _ hf => exact .inr ⟨_, _, [], rfl, hf⟩
  | @proj sn i pe => exact .inl ⟨sn, i, pe, rfl⟩
  | const n us =>
    cases hz with
    | iota h =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := iotaRec_redex h; simp [getAppArgs] at hl
  | _ =>
    cases hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h

/-- Nor has it a β step but there. -/
theorem HeadNF.adm {v z : Expr} (h : HeadNF cfg G env false d v) (hz : Adm cfg eager env d v z) :
    StuckOn env v := by
  induction h generalizing z with
  | app hf hl hi ih =>
    cases hz with
    | beta ty b => exact absurd rfl (hl ty b)
    | app h => exact (ih h).app _
    | majorArg _ hf => exact .inr ⟨_, _, [], rfl, hf⟩
  | @proj sn i pe => exact .inl ⟨sn, i, pe, rfl⟩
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
  -- the operation on literals, computed
  have hN : ∀ r, reduceNat cfg (pureFns cfg eager env) env d e₁ = .ok (some r) → Stops G cfg eager env d r := by
    intro r hr
    rw [nat_le hle ho] at hr
    cases hr
    dsimp only at h
    split at h
    · rename_i hl
      cases r with
      | lit l => exact .lit l
      | _ => exact absurd hl Bool.false_ne_true
    · exact hW h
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
  by_cases hm : ∃ f pe as, e₁ = Expr.mkAppN (.app f pe) as ∧ MajorAt env f
  · -- a recursor stuck on its major premise
    obtain ⟨f, pe, as, rfl, hf⟩ := hm
    have hi := hc.nf.iota _ as rfl
    exact .major hμ hf ⟨_, hi⟩ (fun r hr => by rw [iota_le hle hi] at hr; exact nomatch hr) (fun _ => ⟨o, ho⟩)
      (fun r _ hr => hN r hr) (hc.major f pe as rfl hf)
  have hst : ¬ StuckOn env e₁ := fun h => h.elim hp hm
  refine .intro ⟨fun p as he => .inl ⟨none, hc.nf.iota p as he⟩, fun _ => ⟨o, ho⟩, fun sn i pe as he => ?_⟩ fun z hz => ?_
  · exact absurd ⟨sn, i, pe, by rw [he, getAppFn_mkAppN]; rfl⟩ hp
  · rcases hz with hz | hz
    · exact absurd (hc.nf.adm hz) hst
    cases hz with
    | head hz => exact absurd (hc.nf.headRed hle hz) hst
    | delta hz hn =>
      rw [nat_le hle ho] at hn
      cases hn
      dsimp only at h
      rw [hz] at h
      exact hW h
    | nat _ hn => exact hN z hn

end ConLeche
