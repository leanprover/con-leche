module

public import ConLeche.Verify.Cached.LoopAnsColdC
public import ConLeche.Verify.Cached.LoopWhnfC
import ConLeche.Verify.Cached.DiscC5
import ConLeche.Verify.Cached.KnotC
import ConLeche.Verify.Cached.LoopAnsLoopC
import ConLeche.Verify.InferLemmas

public section

/-!
# The cached core answers where the pure one does

The converse of the simulation `ssimC`: from every state that is right, an entry point of the cached
core answers wherever the pure entry point does (`ssimC_complete`); by `ssimC` with the same answer.
So neither the memos nor the bulk steps of the cached loops lose an answer.

The walks (`DiscC1.lean`–`DiscC5.lean`) are over a record `G` of answers.  Here `G` is the pure core
restricted to the runs that the cached core answers too (`Common`).  The pure core is a least fixed
point, so it is below every record that its bodies do not lead out of: it is enough that each body,
run over the restricted record, answers only where the cached core does.  Where the cached core takes
a whole chain of steps at once, the record to induct on (`CommonS`) also says that the chain ends
(`Halts`, `WhnfHalts`, `InferOK`).

`whnf` runs its loops specialised, which take other steps than the plain loop.  That they answer rests on
the fact that where `whnf` answers, *every* reduction from the term comes to an end (`Stops`), and that
their steps are reductions of the closed instances of their terms (`good_of_stops`).
-/

namespace ConLeche.Cached

open ConLeche.Expr Std.WP
open Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env}

/-! ## A computation restricted to a condition on its answering -/

open Classical in
/-- `x`, but where it answers and `p` does not hold: there it diverges. -/
noncomputable def gate {α : Type} (x : CheckM α) (p : Prop) : CheckM α :=
  if Answers x → p then x else CheckM.bot

theorem gate_le {α : Type} (x : CheckM α) (p : Prop) : gate x p ⊑ x := by
  unfold gate; split
  · exact PartialOrder.rel_refl
  · exact .bot

theorem gate_ok {α : Type} {x : CheckM α} {p : Prop} {v : α} : gate x p = .ok v ↔ x = .ok v ∧ p := by
  unfold gate
  constructor
  · intro h
    by_cases hp : Answers x → p
    · rw [ite_eq_left hp] at h; exact ⟨h, hp ⟨v, h⟩⟩
    · rw [ite_eq_right hp] at h; exact nomatch h
  · intro ⟨h, hp⟩
    rw [ite_eq_left fun _ => hp]; exact h

theorem le_gate {α : Type} {x y : CheckM α} {p : Prop} (h : y ⊑ x) (hp : ∀ v, y = .ok v → p) :
    y ⊑ gate x p := by
  cases h with
  | bot => exact .bot
  | refl =>
    unfold gate
    rw [ite_eq_left fun ⟨v, hv⟩ => hp v hv]

theorem gate_mono {α : Type} {x : CheckM α} {p q : Prop} (h : p → q) : gate x p ⊑ gate x q :=
  le_gate (gate_le x p) fun _ hv => h (gate_ok.mp hv).2

private theorem ok_of_le {α : Type} {x y : CheckM α} (h : x ⊑ y) {v : α} (hx : x = .ok v) :
    y = .ok v := by
  cases h with
  | bot => exact nomatch hx
  | refl => exact hx

private theorem idMono : monotone (fun r : CoreFns => r) := fun _ _ h => h

/-! ## The runs that both cores answer -/

/-- The computation answers from every state that is right. -/
@[expose] def Runs (lim : Nat) (eager : Bool) (env : Env) {α : Type} (x : CheckCM α) : Prop :=
  ∀ s, CSOK (.verified lim) eager env s → ∃ r, x s = .ok r

/-- `e'` is `e` after any number of rounds of the β steps at the head (`Expr.headBeta`). -/
inductive HeadBetas : Expr → Expr → Prop
  | refl (e : Expr) : HeadBetas e e
  | step {e e' : Expr} (h : HeadBetas e.headBeta e') : HeadBetas e e'

/-- Only an application has β steps at its head. -/
theorem HeadBetas.eq_self {e e' : Expr} (h : HeadBetas e e') (he : e.getAppArgs = []) : e' = e := by
  induction h with
  | refl => rfl
  | step _ ih => rw [Expr.headBeta_eq_self he] at ih; exact ih he

/-- **The pure core, restricted to the runs that the cached core answers**, its loops included: where
`whnf` answers, they answer at all the term reduces as; and where `whnfCore` does, before a recursor is
specialised.  `whnfCore` is to answer past the β steps at the head too, any number of them: the cached core
goes on there after unfolding a definition (`unfoldedBeta`), and that it answers at the term itself, where it
may have found a memo entry, does not say so.  Any number, so that the record's answers are closed under
these steps (`GoodRec.common`). -/
noncomputable def Common (lim : Nat) (eager : Bool) (env : Env) : CoreFns where
  whnfCore c d e := gate ((pureFns (.verified lim) eager env).whnfCore c d e)
    (∀ e', HeadBetas e e' →
      (WScoped d e' → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).whnfCore (.ofCheap c) d e')) ∧
      (c = false → ColdAns lim eager env (cachedFns .verified (mkFEnv env) eager) d e'))
  whnf d e := gate ((pureFns (.verified lim) eager env).whnf d e)
    ((WScoped d e → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).whnf d e)) ∧
      ∀ z, Meets (.verified lim) eager env d e z →
        Good lim eager env (cachedFns .verified (mkFEnv env) eager) d z)
  infer d e := gate ((pureFns (.verified lim) eager env).infer d e)
    (WScoped d e → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).infer false d e))
  defeq d a b := gate ((pureFns (.verified lim) eager env).defeq d a b)
    (WScoped d a → WScoped d b → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).defeq d a b))
  defeqE d a b := gate ((pureFns (.verified lim) eager env).defeqE d a b)
    (WScoped d a → WScoped d b → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).defeqE d a b))
  inferIO d e := gate ((pureFns (.verified lim) eager env).inferIO d e)
    (WScoped d e → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).infer true d e))

theorem Common.le : Common lim eager env ⊑ pureFns (.verified lim) eager env :=
  ⟨fun _ _ _ => gate_le _ _, fun _ _ => gate_le _ _, fun _ _ => gate_le _ _, fun _ _ _ => gate_le _ _,
    fun _ _ _ => gate_le _ _, fun _ _ => gate_le _ _⟩

/-- The cached core answers where the restricted record does: that is how it is made. -/
theorem ssimC_common (henv : EnvWF env) :
    SSimC True (.verified lim) eager env (Common lim eager env)
      (cachedFns .verified (mkFEnv env) eager) := by
  have h := ssimC (lim := lim) (eager := eager) env henv
  constructor
  · intro c s₀ d i hs hw hG
    obtain ⟨v, hv⟩ := hG trivial
    have hv' := gate_ok.mp hv
    obtain ⟨⟨r, s'⟩, hr⟩ := (hv'.2 i (.refl i)).1 hw s₀ hs
    obtain ⟨h₁, h₂, h₃⟩ := run_spec (h.whnfCore hs hw False.elim) hr
    exact triple_total_iff_run.mpr ⟨r, s', hr, h₁, gate_ok.mpr ⟨h₂, hv'.2⟩, h₃⟩
  · intro s₀ d i hs hw hG
    obtain ⟨v, hv⟩ := hG trivial
    have hv' := gate_ok.mp hv
    obtain ⟨⟨r, s'⟩, hr⟩ := hv'.2.1 hw s₀ hs
    obtain ⟨h₁, h₂, h₃⟩ := run_spec (h.whnf hs hw False.elim) hr
    exact triple_total_iff_run.mpr ⟨r, s', hr, h₁, gate_ok.mpr ⟨h₂, hv'.2⟩, h₃⟩
  · intro s₀ d i hs hw hG
    obtain ⟨v, hv⟩ := hG trivial
    have hv' := gate_ok.mp hv
    obtain ⟨⟨r, s'⟩, hr⟩ := hv'.2 hw s₀ hs
    obtain ⟨h₁, h₂, h₃⟩ := run_spec (h.infer hs hw False.elim) hr
    exact triple_total_iff_run.mpr ⟨r, s', hr, h₁, gate_ok.mpr ⟨h₂, hv'.2⟩, h₃⟩
  · intro s₀ d a b hs hwa hwb hG
    obtain ⟨v, hv⟩ := hG trivial
    have hv' := gate_ok.mp hv
    obtain ⟨⟨r, s'⟩, hr⟩ := hv'.2 hwa hwb s₀ hs
    obtain ⟨h₁, h₂⟩ := run_spec (h.defeq hs hwa hwb False.elim) hr
    exact triple_total_iff_run.mpr ⟨r, s', hr, h₁, gate_ok.mpr ⟨h₂, hv'.2⟩⟩
  · intro s₀ d a b hs hwa hwb hG
    obtain ⟨v, hv⟩ := hG trivial
    have hv' := gate_ok.mp hv
    obtain ⟨⟨r, s'⟩, hr⟩ := hv'.2 hwa hwb s₀ hs
    obtain ⟨h₁, h₂⟩ := run_spec (h.defeqE hs hwa hwb False.elim) hr
    exact triple_total_iff_run.mpr ⟨r, s', hr, h₁, gate_ok.mpr ⟨h₂, hv'.2⟩⟩
  · intro s₀ d i hs hw hG
    obtain ⟨v, hv⟩ := hG trivial
    have hv' := gate_ok.mp hv
    obtain ⟨⟨r, s'⟩, hr⟩ := hv'.2 hw s₀ hs
    obtain ⟨h₁, h₂, h₃⟩ := run_spec (h.inferIO hs hw False.elim) hr
    exact triple_total_iff_run.mpr ⟨r, s', hr, h₁, gate_ok.mpr ⟨h₂, hv'.2⟩, h₃⟩

/-! ## The entry points answer where their bodies do -/

/-- An entry point is its body over the cached core. -/
theorem cachedFns_eq (mode : CheckMode) (fe : FEnv) (eager : Bool) :
    cachedFns mode fe eager =
      { stepFns mode fe eager (cachedFns mode fe eager) (cachedFns mode fe true) with
        whnfRule := (cachedFns mode fe eager).whnfRule } := by
  unfold cachedFns stepFns
  congr 1
  · funext c d e; rw [whnfCoreI.eq_def]; rfl
  · funext d e; rw [whnfI.eq_def]; rfl
  · funext d e; rw [whnfInI.eq_def]; rfl
  · funext io d e; rw [inferI.eq_def]; rfl
  · funext d a b; rw [defeqI.eq_def]; rfl
  · funext d a b; rw [defeqEI.eq_def]; rfl

private theorem storeBind_ok {α : Type} {x : CheckCM α} {g : α → CState → CState} {s s' : CState}
    {r : α} (h : x s = .ok (r, s')) :
    (x >>= fun r => modify (g r) >>= fun _ => pure r) s = .ok (r, g r s') :=
  run_bind.mpr ⟨r, s', h, rfl⟩

theorem memoEI_runs {get' : CState → Std.HashMap Expr Expr}
    {set' : CState → Std.HashMap Expr Expr → CState} {f : Nat → Expr → CheckCM Expr} {d : Nat}
    {e : Expr} (h : Runs lim eager env (f d e)) : Runs lim eager env (memoEI get' set' f d e) := by
  intro s hs
  obtain ⟨⟨r, s'⟩, hr⟩ := h s hs
  show ∃ r, (match (get' s)[e]? with
    | some r => pure r
    | none => f d e >>= fun r => modify (fun st =>
        set' (set' st ∅) ((get' st).insert e r)) >>= fun _ => pure r : CheckCM Expr) s = .ok r
  cases (get' s)[e]? with
  | some x => exact ⟨(x, s), rfl⟩
  | none => exact ⟨_, storeBind_ok hr⟩

theorem memoBI_runs {f : Nat → Expr → Expr → CheckCM Bool} {d : Nat} {a b : Expr}
    (h : Runs lim eager env (f d a b)) : Runs lim eager env (memoBI f d a b) := by
  intro s hs
  obtain ⟨⟨r, s'⟩, hr⟩ := h s hs
  show ∃ r, (match s.defeqC[(a, b)]? with
    | some r => pure r
    | none => f d a b >>= fun r => modify (fun st =>
        { st with defeqC := st.defeqC.insert (a, b) r }) >>= fun _ => pure r : CheckCM Bool) s = .ok r
  cases s.defeqC[(a, b)]? with
  | some x => exact ⟨(x, s), rfl⟩
  | none => exact ⟨_, storeBind_ok hr⟩

theorem withEagerMemos_runs {α : Type} {x : CheckCM α} (h : Runs lim true env x) :
    Runs lim eager env (withEagerMemos eager x) := by
  intro s hs
  obtain ⟨⟨r, s'⟩, hr⟩ := h _ hs.enterEager
  exact ⟨(r, _), run_bind.mpr ⟨_, _, rfl, run_bind.mpr ⟨r, s', hr, rfl⟩⟩⟩

/-! ## The loops -/

private theorem storeChainI_ok (c : Bool) (pend pendC : List Expr) (v : Expr) (s : CState) :
    ∃ s', storeChainI (.ofCheap c) pend pendC v s = .ok ((), s') := by
  unfold storeChainI
  split
  · exact ⟨s, rfl⟩
  · rw [hasSpecsAtM_plain (CoreAt.ofCheap_inLoops c)]; exact ⟨_, rfl⟩

private theorem whnfCoreLookupI_ok (c : Bool) (e : Expr) (s : CState) :
    ∃ o, whnfCoreLookupI (.ofCheap c) e s = .ok (o, s) := by
  cases c
  · exact ⟨s.whnfCoreC[e]?, rfl⟩
  · exact ⟨s.whnfCoreCheapC[e]?, rfl⟩

/-- **The cached head-normalisation loop answers where its steps come to an end.** -/
theorem whnfCoreLoop_runs (henv : EnvWF env) {G : CoreFns} {r₀ : CoreFnsC}
    (ih : SSimC True (.verified lim) eager env G r₀) (hgood : GoodRec True G) {c : Bool} {d : Nat}
    {e : Expr} (h : Halts (.verified lim) G env c d e) : ∀ (pend pendC : List Expr), WScoped d e →
      Runs lim eager env
        (whnfCoreLoopI .verified (mkFEnv env) r₀ (.ofCheap c) d pend pendC e) := by
  -- one round, at the outcome `st` of the step
  have round : ∀ {e : Expr} {st : WhnfStep}, whnfCoreStepW (.verified lim) G env c d e = .ok st →
      (∀ e', st = .cont e' → ∀ (pend pendC : List Expr), WScoped d e' → Runs lim eager env
        (whnfCoreLoopI .verified (mkFEnv env) r₀ (.ofCheap c) d pend pendC e')) →
      ∀ (pend pendC : List Expr), WScoped d e → Runs lim eager env
        (whnfCoreLoopI .verified (mkFEnv env) r₀ (.ofCheap c) d pend pendC e) := by
    intro e st hst hk pend pendC hw s hs
    rw [whnfCoreLoopI.eq_def]
    dsimp only
    split
    · obtain ⟨s', h'⟩ := storeChainI_ok c pend pendC e s
      exact ⟨(e, s'), run_bind.mpr ⟨(), s', h', rfl⟩⟩
    have hl : ∃ o, (if whnfCoreKeyC e.getAppFn e then whnfCoreLookupI (.ofCheap c) e else pure none) s =
        .ok (o, s) := by
      split
      · exact whnfCoreLookupI_ok c e s
      · exact ⟨none, rfl⟩
    obtain ⟨o, ho⟩ := hl
    cases o with
    | some r =>
      obtain ⟨s', h'⟩ := storeChainI_ok c pend [] r s
      exact ⟨(r, s'), run_bind.mpr ⟨_, _, ho, run_bind.mpr ⟨(), s', h', rfl⟩⟩⟩
    | none =>
      obtain ⟨st', s₁, h₁, hs₁, h₂, h₃⟩ := triple_total_iff_run.mp
        (whnfCoreStepC_spec ih hgood henv (c := c) hs hw rfl fun _ => ⟨st, hst⟩)
      rw [hst] at h₂
      cases h₂
      cases st with
      | done v =>
        obtain ⟨s', h'⟩ := storeChainI_ok c (pushKey (!(CoreAt.ofCheap c).isCheap &&
          whnfCoreStoresDone (whnfCoreKeyC e.getAppFn e) e v) e pend)
          (pushCheapKey (whnfCoreCheapSafeC e.getAppFn e) (!(CoreAt.ofCheap c).isCheap &&
            whnfCoreStoresDone (whnfCoreKeyC e.getAppFn e) e v) e pendC) v s₁
        exact ⟨(v, s'), run_bind.mpr ⟨_, _, ho, run_bind.mpr ⟨_, _, h₁,
          run_bind.mpr ⟨(), s', h', rfl⟩⟩⟩⟩
      | cont e' =>
        obtain ⟨r, hr⟩ := hk e' rfl _ _ h₃ s₁ hs₁
        exact ⟨r, run_bind.mpr ⟨_, _, ho, run_bind.mpr ⟨_, _, h₁, hr⟩⟩⟩
  induction h with
  | done h => exact round h fun e' h => nomatch h
  | cont h _ ih => exact round h fun e' h => by cases h; exact ih

/-- **`whnf`'s plain loop answers where its steps come to an end.** -/
theorem whnfLoop_runs (henv : EnvWF env) {G : CoreFns} {r₀ : CoreFnsC}
    (ih : SSimC True (.verified lim) eager env G r₀) (hgood : GoodRec True G) {d : Nat} {e : Expr}
    (h : WhnfHalts (.verified lim) G env d e) (hw : WScoped d e) :
    Runs lim eager env (whnfLoopI (mkFEnv env) r₀ .full d e) := by
  -- the loop goes on at an unfolding with the β steps at its head taken
  suffices H : ∀ e', e' = e ∨ e' = e.headBeta → WScoped d e' →
      Runs lim eager env (whnfLoopI (mkFEnv env) r₀ .full d e') from H e (.inl rfl) hw
  clear hw
  induction h with
  | @intro e₀ e₁ o h₁ h₂ _ ihn =>
    intro e hβ hw s hs
    replace h₁ : G.whnfCore false d e = .ok e₁ := by
      rcases hβ with rfl | rfl
      · exact h₁
      · exact (hgood.beta fun _ => ⟨_, h₁⟩).trans h₁
    rw [whnfLoopI_full]
    obtain ⟨e₁', s₁, hr₁, hs₁, hv₁, hw₁⟩ := triple_total_iff_run.mp
      (ih.whnfCore (c := false) hs hw fun _ => ⟨_, h₁⟩)
    rw [h₁] at hv₁; cases hv₁
    obtain ⟨o', s₂, hr₂, hs₂, hv₂, hw₂⟩ := triple_total_iff_run.mp
      (reduceNatC_spec ih hs₁ hw₁ fun _ => ⟨_, h₂⟩)
    rw [h₂] at hv₂; cases hv₂
    cases o with
    | some e₂ =>
      by_cases hl : e₂.isLit = true
      · exact ⟨(e₂, s₂), run_bind.mpr ⟨_, _, hr₁, run_bind.mpr ⟨_, _, hr₂, by
          dsimp only; rw [ite_eq_left hl]; rfl⟩⟩⟩
      · obtain ⟨r, hr⟩ := ihn e₂ (by simp [whnfNext, hl]) e₂ (.inl rfl) hw₂ s₂ hs₂
        exact ⟨r, run_bind.mpr ⟨_, _, hr₁, run_bind.mpr ⟨_, _, hr₂, by
          dsimp only; rw [ite_eq_right hl]; exact hr⟩⟩⟩
    | none =>
      obtain ⟨o, s₃, hr₃, hf, ho⟩ := triple_bot_iff_run.mp (unfoldDefinitionC_spec hs₂.tables e₁)
      cases o with
      | some e₂ =>
        obtain ⟨e₂', hu, rfl⟩ := unfoldedBeta_some ho.symm
        obtain ⟨r, hr⟩ := ihn e₂' hu _ (.inr rfl) (unfoldDefinition_WScoped henv hu hw₁).headBeta s₃
          (hs₂.fill hf)
        exact ⟨r, run_bind.mpr ⟨_, _, hr₁, run_bind.mpr ⟨_, _, hr₂, run_bind.mpr ⟨_, _, hr₃, hr⟩⟩⟩⟩
      | none =>
        exact ⟨(e₁, s₃), run_bind.mpr ⟨_, _, hr₁, run_bind.mpr ⟨_, _, hr₂,
          run_bind.mpr ⟨_, _, hr₃, rfl⟩⟩⟩⟩

/-! ## The record of the induction -/

/-- **The loops' setting.** -/
theorem ctx_common (henv : EnvWF env) :
    Ctx lim eager env (Common lim eager env) (cachedFns .verified (mkFEnv env) eager) where
  henv := henv
  total := ssimC_common henv
  sound := ssimC env henv
  loops := lsimC env henv
  le := Common.le
  inner h := (gate_ok.mp h).2.2
  cold h := ((gate_ok.mp h).2 _ (.refl _)).2 rfl
  core_eq d e := by conv => lhs; rw [cachedFns_eq]
                    rfl
  rule_eq d e := by
    show whnfRuleI .verified (mkFEnv env) eager d e = _
    rw [whnfRuleI.eq_def]; rfl
  inn_eq d e := by conv => lhs; rw [cachedFns_eq]
                   rfl

/-- A term that the head-normalisation loop answers at once is its own answer in the record. -/
theorem common_easy {c : Bool} {d : Nat} {h : Expr} (hc : whnfCoreEasy h = true) :
    (Common lim eager env).whnfCore c d h = .ok h := by
  refine gate_ok.mpr ⟨?_, fun e' he => ?_⟩
  · rw [whnfCore_def, whnfCore_unfold]
    cases h <;> first | rfl | exact nomatch hc
  obtain rfl := he.eq_self (by cases h <;> first | rfl | exact nomatch hc)
  refine ⟨fun _ s _ => ?_, fun _ s _ _ _ _ _ _ _ pend pendC => ?_⟩
  · rw [cachedFns_eq]
    show ∃ r, whnfCoreLoopI .verified (mkFEnv env) _ (.ofCheap c) d [] [] _ s = .ok r
    rw [whnfCoreLoopI.eq_def]
    dsimp only
    rw [ite_eq_left hc]
    obtain ⟨s', h'⟩ := storeChainI_ok c [] [] _ s
    exact ⟨(_, s'), run_bind.mpr ⟨(), s', h', rfl⟩⟩
  · rw [whnfCoreLoopI.eq_def]
    dsimp only
    rw [ite_eq_left hc]
    exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _

theorem GoodRec.common : GoodRec True (Common lim eager env) where
  stuckHead {c d h} hh := common_easy (by cases h <;> first | rfl | exact nomatch hh)
  beta {c d e} ha := by
    obtain ⟨v, hv⟩ := ha trivial
    obtain ⟨hp, hg⟩ := gate_ok.mp hv
    rw [hv]
    exact gate_ok.mpr ⟨(whnfCore_headBeta e).trans hp, fun e' h => hg e' (.step h)⟩

theorem piWhnf_common (henv : EnvWF env) : PiWhnf (Common lim eager env) := fun d ty b =>
  gate_ok.mpr ⟨whnf_forallE d ty b, fun _ s _ => by rw [cachedFns_eq]; exact ⟨(_, s), rfl⟩, fun z hz => by
    refine good_of_stops (ctx_common henv) (Stops.meets (G := Common lim eager env) (.of_head (f := .forallE ty b) (as := [])
      (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun z hz => ?_) fun z hz => by cases hz) hz)
    cases hz with
    | iota h =>
      rw [iotaRec_none_of_head fun c us hp => by simp [Expr.mkAppN, getAppFn] at hp] at h; exact nomatch h⟩

/-- A spine step over a smaller record is one over a greater one. -/
theorem whnfAppW_le {cfg : CoreConfig} {G G' : CoreFns} (hle : G ⊑ G') {d : Nat} :
    ∀ {xs : List Expr} {v : Expr} {st : WhnfStep}, whnfAppW cfg G env d v xs = .ok st →
      whnfAppW cfg G' env d v xs = .ok st
  | [], v, st, h => by rw [whnfAppW_nil] at h ⊢; exact h
  | a :: xs, v, st, h => by
    by_cases hl : ∃ ty b, v = Expr.lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [whnfAppW_lam] at h ⊢
      have beta : ∀ (xs : List Expr) (t : Expr) (acc : List Expr),
          betaPeelW cfg G env d t acc xs = betaPeelW cfg G' env d t acc xs := by
        intro xs
        induction xs with
        | nil => intro t acc; rw [betaPeelW_nil, betaPeelW_nil]
        | cons a xs ih =>
          intro t acc
          by_cases hl : ∃ ty b, t = Expr.lam ty b
          · obtain ⟨ty, b, rfl⟩ := hl; rw [betaPeelW_lam, betaPeelW_lam, ih]
          · rw [betaPeelW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩),
              betaPeelW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩)]
      rw [← beta]; exact h
    · rw [whnfAppW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩)] at h ⊢
      cases ho : iotaRec cfg G env d (.app v a) with
      | error e => rw [ho] at h; exact nomatch h
      | ok o =>
        rw [ho] at h
        have ho' : iotaRec cfg G' env d (.app v a) = .ok o :=
          ok_of_le (iotaRec.record_monotone _ cfg _ idMono env d _ _ _ hle) ho
        rw [ho']
        cases o with
        | some e => exact h
        | none => exact whnfAppW_le hle (xs := xs) (v := .app v a) h

theorem whnfCoreStepW_le {cfg : CoreConfig} {G G' : CoreFns} (hle : G ⊑ G') {c : Bool} {d : Nat}
    {e : Expr} {st : WhnfStep} (h : whnfCoreStepW cfg G env c d e = .ok st) :
    whnfCoreStepW cfg G' env c d e = .ok st := by
  cases e with
  | app f a =>
    rw [whnfCoreStepW] at h ⊢
    cases hv : G.whnfCore c d (Expr.app f a).getAppFn with
    | error e => rw [hv] at h; exact nomatch h
    | ok v =>
      rw [hv] at h
      have hv' : G'.whnfCore c d (Expr.app f a).getAppFn = .ok v :=
        ok_of_le (CoreFns.monotone_whnfCore_app _ idMono c d _ _ _ hle) hv
      rw [hv']
      exact whnfAppW_le hle h
  | proj sn i pe =>
    cases c with
    | true =>
      simp only [whnfCoreStepW, ↓reduceIte] at h ⊢
      cases hv : G.whnfCore true d pe with
      | error e => rw [hv] at h; exact nomatch h
      | ok v =>
        rw [hv] at h
        have hv' : G'.whnfCore true d pe = .ok v :=
          ok_of_le (CoreFns.monotone_whnfCore_app _ idMono true d _ _ _ hle) hv
        rw [hv']; exact h
    | false =>
      simp only [whnfCoreStepW, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hv : G.whnf d pe with
      | error e => rw [hv] at h; exact nomatch h
      | ok v =>
        rw [hv] at h
        have hv' : G'.whnf d pe = .ok v :=
          ok_of_le (CoreFns.monotone_whnf_app _ idMono d _ _ _ hle) hv
        rw [hv']; exact h
  | _ => exact h

/-- Where the loop halts, the pure `whnfCore` answers. -/
theorem _root_.ConLeche.Halts.pure {G : CoreFns} (hle : G ⊑ pureFns (.verified lim) eager env) {c : Bool} {d : Nat}
    {e : Expr} (h : Halts (.verified lim) G env c d e) :
    ∃ v, whnfCore (.verified lim) eager env d e c = .ok v := by
  induction h with
  | done h => exact ⟨_, whnfCore_of_stepW_done (whnfCoreStepW_le hle h)⟩
  | cont h _ ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v, whnfCore_of_stepW_cont (whnfCoreStepW_le hle h) hv⟩

/-- `whnfCore` is in the record where the plain loop halts. -/
theorem common_core (henv : EnvWF env) {c : Bool} {d : Nat} {e : Expr}
    (h : Halts (.verified lim) (Common lim eager env) env c d e) : ∀ e', HeadBetas e e' →
    (WScoped d e' → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).whnfCore (.ofCheap c) d e')) ∧
      (c = false → ColdAns lim eager env (cachedFns .verified (mkFEnv env) eager) d e') := by
  intro e' he
  replace h : Halts (.verified lim) (Common lim eager env) env c d e' := by
    induction he with
    | refl => exact h
    | step _ ih => exact ih (h.headBeta fun _ _ => common_easy rfl)
  refine ⟨fun hw => ?_, fun hc => ?_⟩
  · rw [cachedFns_eq]
    exact whnfCoreLoop_runs henv (ssimC_common henv) GoodRec.common h [] [] hw
  · subst hc
    exact coldCore_ans (ctx_common henv) GoodRec.common h

theorem haltsRec_common (henv : EnvWF env) :
    HaltsRec (.verified lim) (Common lim eager env) eager env where
  le := Common.le
  core {c d e} h := by
    obtain ⟨v, hv⟩ := h.pure Common.le
    exact ⟨v, gate_ok.mpr ⟨hv, common_core henv h⟩⟩

/-- **The record of the induction**: the runs that both cores answer, whose chains of steps end; and
where `whnf` answers, so does every reduction from the term. -/
noncomputable def CommonS (lim : Nat) (eager : Bool) (env : Env) : CoreFns where
  whnfCore c d e := gate ((pureFns (.verified lim) eager env).whnfCore c d e)
    (∀ v, (pureFns (.verified lim) eager env).whnfCore c d e = .ok v →
      Reaches (.verified lim) (Common lim eager env) env c d e v ∧
        (c = false → CoreStops (Common lim eager env) (.verified lim) eager env d e v))
  whnf d e := gate ((pureFns (.verified lim) eager env).whnf d e)
    (WhnfHalts (.verified lim) (Common lim eager env) env d e ∧
      Stops (Common lim eager env) (.verified lim) eager env d e)
  infer d e := gate ((pureFns (.verified lim) eager env).infer d e)
    ((WScoped d e → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).infer false d e)) ∧
      ∀ t, (pureFns (.verified lim) eager env).infer d e = .ok t → InferOK (Common lim eager env) d e t)
  defeq := (Common lim eager env).defeq
  defeqE := (Common lim eager env).defeqE
  inferIO d e := gate ((pureFns (.verified lim) eager env).inferIO d e)
    ((WScoped d e → Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).infer true d e)) ∧
      ∀ t, (pureFns (.verified lim) eager env).inferIO d e = .ok t → InfersIO (Common lim eager env) d e t)

/-- **`whnf` answers**, its loops run specialised, where the steps of its plain loop come to an end and
so does every reduction. -/
theorem whnf_runs (henv : EnvWF env) {d : Nat} {e : Expr}
    (h : WhnfHalts (.verified lim) (Common lim eager env) env d e)
    (hS : Stops (Common lim eager env) (.verified lim) eager env d e) (hw : WScoped d e) :
    Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).whnf d e) := by
  rw [cachedFns_eq]
  show Runs lim eager env (if whnfEasy e then pure e else memoEI _ _ _ d e)
  split
  · exact fun s _ => ⟨(e, s), rfl⟩
  refine memoEI_runs fun s hs => ?_
  have plain : ∀ {s : CState}, CSOK (.verified lim) eager env s →
      Ans (whnfBodyI (mkFEnv env) (cachedFns .verified (mkFEnv env) eager) .full d e) s := fun hs => by
    obtain ⟨⟨r, s'⟩, h⟩ := whnfLoop_runs henv (ssimC_common henv) GoodRec.common h hw _ hs
    exact ⟨r, s', by rw [whnfBodyI.eq_def]; exact h⟩
  suffices h : Ans (whnfTopI (mkFEnv env) (cachedFns .verified (mkFEnv env) eager) d e) s by
    obtain ⟨r, s', h⟩ := h; exact ⟨(r, s'), h⟩
  rw [whnfTopI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact plain hs
  rename_i hc
  have ho : isOpen e = false := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc; exact hc.1
  have hb := isOpen_false.mp ho
  have C := ctx_common (lim := lim) (eager := eager) henv
  refine Ans.bind ?_ fun r s₁ h₁ => ?_
  · -- into the loop
    rw [whnfEnterI.eq_def]
    refine Ans.step (x := hasSpecsM) (s₁ := s) (a := !s.loops.specs.isEmpty) rfl ?_
    split
    · rename_i hn
      have hn : ¬ HasSpecs s := by
        simp only [Bool.not_not, Array.isEmpty_iff] at hn; exact fun h => h hn
      rw [whnfBodyI.eq_def]
      exact coldWhnf_ans C GoodRec.common h hS hw hb hs hn
    · rename_i hn
      have hh : HasSpecs s := by
        simp only [Bool.not_not, Array.isEmpty_iff] at hn; exact hn
      obtain ⟨⟨e', o⟩, s₂, h₂⟩ := enterLoopM_ans e s
      obtain ⟨rfl, hok, hu, -⟩ := enterLoop_run hs hw h₂
      refine Ans.step h₂ ?_
      cases o with
      | some r => exact .pure _ _
      | none =>
        dsimp only
        rw [whnfBodyI.eq_def]
        have he' : LTm s.loops.specs d e' := ⟨hok, by rw [hu]; exact hw⟩
        have hz := Inst.of_closed (lim := lim) (eager := eager) (env := env) (d := d) (s := s) (e := e')
          (by rw [hu]; exact hb)
        rw [hu] at hz
        exact (good_of_stops C hS _ (.refl _)).loop hs hh he' hz
  · refine Ans.step (x := hasSpecsM) (s₁ := s₁) (a := !s₁.loops.specs.isEmpty) rfl ?_
    split
    · exact .pure _ _
    split
    · exact unspecM_ans _ _
    · obtain ⟨_, _, _, hr, -⟩ := whnfEnter_run C.sound C.loops henv hs hw ho h₁
      exact plain hr.step.ok

theorem CommonS.le (henv : EnvWF env) : CommonS lim eager env ⊑ Common lim eager env := by
  refine ⟨fun c d e => ?_, fun d e => ?_, fun d e => gate_mono And.left,
    fun _ _ _ => PartialOrder.rel_refl, fun _ _ _ => PartialOrder.rel_refl,
    fun d e => gate_mono And.left⟩
  · refine le_gate (gate_le _ _) fun v hv => ?_
    obtain ⟨hv, hr⟩ := gate_ok.mp hv
    have hr := (hr v hv).1
    exact common_core henv (hr.halts [] (hr.nf.halts (haltsRec_common henv)))
  · exact gate_mono fun h => ⟨whnf_runs henv h.1 h.2, fun z hz =>
      good_of_stops (ctx_common henv) (h.2.meets hz)⟩

/-! ## The bodies do not lead out of the record -/

section Bodies

variable (henv : EnvWF env)
include henv

omit henv in
private theorem coreStopsS {d : Nat} {e v : Expr} (h : (CommonS lim eager env).whnfCore false d e = .ok v) :
    CoreStops (Common lim eager env) (.verified lim) eager env d e v :=
  ((gate_ok.mp h).2 v (gate_ok.mp h).1).2 rfl

omit henv in
private theorem stopsS {d : Nat} {e v : Expr} (h : (CommonS lim eager env).whnf d e = .ok v) :
    Stops (Common lim eager env) (.verified lim) eager env d e := (gate_ok.mp h).2.2

private theorem lePure : CommonS lim eager env ⊑ pureFns (.verified lim) eager env :=
  PartialOrder.rel_trans (CommonS.le henv) Common.le

theorem whnfCoreBody_le (c : Bool) (d : Nat) (e : Expr) :
    whnfCoreBody (.verified lim) (CommonS lim eager env) env c d e ⊑
      (CommonS lim eager env).whnfCore c d e := by
  have hb := whnfCoreBody.record_monotone _ (.verified lim) _ idMono env c d e _ _
    (lePure (lim := lim) (eager := eager) henv)
  have hu : whnfCoreBody (.verified lim) (pureFns (.verified lim) eager env) env c d e =
      (pureFns (.verified lim) eager env).whnfCore c d e := (whnfCore_unfold env d e).symm
  refine le_gate (hu ▸ hb) fun v hv v' hv' => ?_
  have hv₂ := hu.symm.trans (ok_of_le hb hv)
  rw [hv'] at hv₂
  cases hv₂
  refine ⟨reaches_of_body (haltsRec_common henv) (CommonS.le henv)
    (fun h => ((gate_ok.mp h).2 _ (gate_ok.mp h).1).1) hv, fun hc => ?_⟩
  subst hc
  exact coreStops_of_body rfl Common.le (CommonS.le henv) coreStopsS stopsS hv

theorem whnfBody_le (d : Nat) (e : Expr) :
    whnfBody (.verified lim) (CommonS lim eager env) env d e ⊑ (CommonS lim eager env).whnf d e := by
  have hb := whnfBody.record_monotone _ (.verified lim) _ idMono env d e _ _
    (lePure (lim := lim) (eager := eager) henv)
  have hu : whnfBody (.verified lim) (pureFns (.verified lim) eager env) env d e =
      (pureFns (.verified lim) eager env).whnf d e := (whnf_unfold env d e).symm
  refine le_gate (hu ▸ hb) fun v hv => ⟨?_, stops_of_body rfl Common.le (CommonS.le henv) coreStopsS
    stopsS hv⟩
  unfold whnfBody whnfStep at hv
  obtain ⟨e₁, h₁, hv⟩ := bind_okB hv
  obtain ⟨o, h₂, hv⟩ := bind_okB hv
  refine .intro (e₁ := e₁) (o := o)
    (ok_of_le (CoreFns.monotone_whnfCore_app _ idMono _ _ _ _ _ (CommonS.le henv)) h₁)
    (ok_of_le (reduceNat.record_monotone _ (.verified lim) _ idMono env d e₁ _ _
      (CommonS.le henv)) h₂) fun e₂ hn => ?_
  cases o with
  | some e' =>
    simp only [whnfNext] at hn
    split at hn
    · exact nomatch hn
    · rename_i hl
      cases hn
      dsimp only at hv
      rw [ite_eq_right hl] at hv
      exact (gate_ok.mp hv).2.1
  | none =>
    simp only [whnfNext] at hn
    dsimp only at hv
    rw [hn] at hv
    exact (gate_ok.mp hv).2.1

theorem inferBody_le (d : Nat) (e : Expr) :
    inferBody (.verified lim) (CommonS lim eager env) env d e ⊑ (CommonS lim eager env).infer d e := by
  have hb := inferBody.record_monotone _ (.verified lim) _ idMono env d e _ _
    (lePure (lim := lim) (eager := eager) henv)
  have hu : inferBody (.verified lim) (pureFns (.verified lim) eager env) env d e =
      (pureFns (.verified lim) eager env).infer d e := (inferTypeCore_unfold env d e).symm
  have hG' : ∀ {d e t}, (CommonS lim eager env).infer d e = .ok t →
      InferOK (Common lim eager env) d e t := fun h => (gate_ok.mp h).2.2 _ (gate_ok.mp h).1
  refine le_gate (hu ▸ hb) fun t ht => ?_
  have hp : (pureFns (.verified lim) eager env).infer d e = .ok t := hu.symm.trans (ok_of_le hb ht)
  have hr : WScoped d e →
      Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).infer false d e) := by
    intro hw
    obtain ⟨r, hr⟩ := inferBodyW_answers (fuel := peelFuel) (piWhnf_common henv) (CommonS.le henv) hG' ht
    rw [cachedFns_eq]
    show Runs lim eager env ((stepFns .verified (mkFEnv env) eager
      (cachedFns .verified (mkFEnv env) eager) (cachedFns .verified (mkFEnv env) true)).infer false d e)
    rw [stepFns_infer, ite_eq_right (by decide)]
    refine memoEI_runs fun s hs => ?_
    obtain ⟨v, s', h, -⟩ := triple_total_iff_run.mp
      (inferBodyWC_spec (ssimC_common henv) henv hs hw fun _ => ⟨r, hr⟩)
    exact ⟨_, h⟩
  refine ⟨hr, fun t' ht' => ?_⟩
  rw [hp] at ht'
  cases ht'
  exact inferOK_of_body (piWhnf_common henv) (CommonS.le henv) hG' ht (gate_ok.mpr ⟨hp, hr⟩)

theorem inferBodyIO_le (d : Nat) (e : Expr) :
    inferBodyIO (.verified lim) (CommonS lim eager env).ioView env d e ⊑
      (CommonS lim eager env).inferIO d e := by
  have hb := inferBodyIO.record_monotone _ (.verified lim) _ (CoreFns.monotone_ioView _ idMono) env d e
    _ _ (lePure (lim := lim) (eager := eager) henv)
  have hu : inferBodyIO (.verified lim) (pureFns (.verified lim) eager env).ioView env d e =
      (pureFns (.verified lim) eager env).inferIO d e := (inferTypeIO_unfold env d e).symm
  have hG' : ∀ {d e t}, (CommonS lim eager env).inferIO d e = .ok t →
      InfersIO (Common lim eager env) d e t := fun h => (gate_ok.mp h).2.2 _ (gate_ok.mp h).1
  refine le_gate (hu ▸ hb) fun t ht => ?_
  have hp : (pureFns (.verified lim) eager env).inferIO d e = .ok t := hu.symm.trans (ok_of_le hb ht)
  have hr : WScoped d e →
      Runs lim eager env ((cachedFns .verified (mkFEnv env) eager).infer true d e) := by
    intro hw
    obtain ⟨r, hr⟩ := inferBodyIOW_answers (piWhnf_common henv) (CommonS.le henv) hG' ht
    rw [cachedFns_eq]
    show Runs lim eager env ((stepFns .verified (mkFEnv env) eager
      (cachedFns .verified (mkFEnv env) eager) (cachedFns .verified (mkFEnv env) true)).infer true d e)
    rw [stepFns_infer, ite_eq_left rfl]
    refine memoEI_runs fun s hs => ?_
    obtain ⟨v, s', h, -⟩ := triple_total_iff_run.mp
      (inferBodyIOWC_spec (ssimC_common henv) henv hs hw fun _ => ⟨r, hr⟩)
    exact ⟨_, h⟩
  refine ⟨hr, fun t' ht' => ?_⟩
  rw [hp] at ht'
  cases ht'
  exact infersIO_of_body (piWhnf_common henv) (CommonS.le henv) hG' ht (gate_ok.mpr ⟨hp, hr⟩)

theorem defeqBody_le (d : Nat) (a b : Expr) :
    defeqBody (.verified lim) eager (CommonS lim eager env) env d a b ⊑
      (CommonS lim eager env).defeq d a b := by
  have hb := defeqBody.record_monotone _ (.verified lim) eager _ idMono env d a b _ _
    (lePure (lim := lim) (eager := eager) henv)
  have hu : defeqBody (.verified lim) eager (pureFns (.verified lim) eager env) env d a b =
      (pureFns (.verified lim) eager env).defeq d a b := (isDefEqCore_unfold env d a b).symm
  refine le_gate (hu ▸ hb) fun v hv hwa hwb => ?_
  have hv := ok_of_le (defeqBody.record_monotone _ (.verified lim) eager _ idMono env d a b _ _
    (CommonS.le henv)) hv
  rw [cachedFns_eq]
  refine memoBI_runs fun s hs => ?_
  obtain ⟨v, s', h, -⟩ := triple_total_iff_run.mp
    (defeqBodyC_spec (ssimC_common henv) henv (lazyLoopSpec_total (ssimC_common henv) GoodRec.common henv) hs hwa hwb
      fun _ => ⟨v, hv⟩)
  exact ⟨_, h⟩

omit henv in
/-- The eager slot of either tower: the eager tower's comparison, on its own memos. -/
theorem defeqE_le (d : Nat) (a b : Expr) :
    (CommonS lim true env).defeq d a b ⊑ (CommonS lim eager env).defeqE d a b := by
  refine gate_mono fun h hwa hwb => ?_
  rw [cachedFns_eq]
  exact withEagerMemos_runs (h hwa hwb)

/-- **The pure core is within the record.** -/
theorem pure_le_commonS : ∀ eager, pureFns (.verified lim) eager env ⊑ CommonS lim eager env := by
  -- a record of approximations of the five entry points, in the tower `eager`
  have pack : ∀ {f₁ : Bool → Nat → Expr → Bool → CheckM Expr} {f₂ f₄ f₅ : Bool → Nat → Expr → CheckM Expr}
      {f₃ : Bool → Nat → Expr → Expr → CheckM Bool},
      (∀ eager d e c, f₁ eager d e c ⊑ (CommonS lim eager env).whnfCore c d e) →
      (∀ eager d e, f₂ eager d e ⊑ (CommonS lim eager env).inferIO d e) →
      (∀ eager d a b, f₃ eager d a b ⊑ (CommonS lim eager env).defeq d a b) →
      (∀ eager d e, f₄ eager d e ⊑ (CommonS lim eager env).infer d e) →
      (∀ eager d e, f₅ eager d e ⊑ (CommonS lim eager env).whnf d e) → ∀ eager,
      ({ whnfCore := fun c d e => f₁ eager d e c, whnf := f₅ eager, infer := f₄ eager,
         defeq := f₃ eager, defeqE := f₃ true, inferIO := f₂ eager } : CoreFns) ⊑ CommonS lim eager env :=
    fun h₁ h₂ h₃ h₄ h₅ eager => ⟨fun c d e => h₁ eager d e c, h₅ eager, h₄ eager, h₃ eager,
      fun d a b => PartialOrder.rel_trans (h₃ true d a b) (defeqE_le d a b), h₂ eager⟩
  have h := whnfCore.mutual_fixpoint_induct (.verified lim) env
    (fun f => ∀ eager d e c, f eager d e c ⊑ (CommonS lim eager env).whnfCore c d e)
    (fun f => ∀ eager d e, f eager d e ⊑ (CommonS lim eager env).inferIO d e)
    (fun f => ∀ eager d a b, f eager d a b ⊑ (CommonS lim eager env).defeq d a b)
    (fun f => ∀ eager d e, f eager d e ⊑ (CommonS lim eager env).infer d e)
    (fun f => ∀ eager d e, f eager d e ⊑ (CommonS lim eager env).whnf d e)
    (admissible_le (fun eager d e c => (CommonS lim eager env).whnfCore c d e))
    (admissible_le (fun eager d e => (CommonS lim eager env).inferIO d e))
    (admissible_le (fun eager d a b => (CommonS lim eager env).defeq d a b))
    (admissible_le (fun eager d e => (CommonS lim eager env).infer d e))
    (admissible_le (fun eager d e => (CommonS lim eager env).whnf d e))
    (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ eager d e c => PartialOrder.rel_trans
      (whnfCoreBody.record_monotone _ (.verified lim) _ idMono env c d e _ _ (pack h₁ h₂ h₃ h₄ h₅ eager))
      (whnfCoreBody_le henv c d e))
    (fun _ _ _ _ h₁ h₂ h₃ h₅ eager d e => PartialOrder.rel_trans
      (inferBodyIO.record_monotone _ (.verified lim) _ idMono env d e _ (CommonS lim eager env).ioView
        ⟨fun c d e => h₁ eager d e c, h₅ eager, h₂ eager, h₃ eager,
          fun d a b => PartialOrder.rel_trans (h₃ true d a b) (defeqE_le d a b), h₂ eager⟩)
      (inferBodyIO_le henv d e))
    (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ eager d a b => PartialOrder.rel_trans
      (defeqBody.record_monotone _ (.verified lim) eager _ idMono env d a b _ _ (pack h₁ h₂ h₃ h₄ h₅ eager))
      (defeqBody_le henv d a b))
    (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ eager d e => PartialOrder.rel_trans
      (inferBody.record_monotone _ (.verified lim) _ idMono env d e _ _ (pack h₁ h₂ h₃ h₄ h₅ eager))
      (inferBody_le henv d e))
    (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ eager d e => PartialOrder.rel_trans
      (whnfBody.record_monotone _ (.verified lim) _ idMono env d e _ _ (pack h₁ h₂ h₃ h₄ h₅ eager))
      (whnfBody_le henv d e))
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact pack h₁ h₂ h₃ h₄ h₅

/-- **The cached core answers where the pure core does**, with the same answer, from every state
that is right. -/
theorem ssimC_complete : SSimC True (.verified lim) eager env (pureFns (.verified lim) eager env)
    (cachedFns .verified (mkFEnv env) eager) := by
  have h : pureFns (.verified lim) eager env = Common lim eager env :=
    PartialOrder.rel_antisymm
      (PartialOrder.rel_trans (pure_le_commonS henv eager) (CommonS.le henv)) Common.le
  rw [h]
  exact ssimC_common henv

end Bodies

end ConLeche.Cached
