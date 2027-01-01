module

public import ConLeche.Verify.Cached.DiscC4
public import ConLeche.Verify.Cached.LoopAnsC
import ConLeche.Verify.Cached.LoopAnsLoopC
import ConLeche.Verify.Cached.LoopAnsRuleC
import ConLeche.Verify.Cached.LoopAnsRunC
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.LoopWhnfC
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops answer from the start

Before a recursor is specialised, `whnf`'s loop runs on closed terms and does what the plain loop does,
until a step specialises one.  The steps of the plain loop are given (`Halts`, `WhnfHalts`); from the state
in which a recursor is specialised on, `good_of_stops` takes over.
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- What `whnf`'s loop goes on with, from the head normal form `e₁` and the answer `o` of the
operations on literals. -/
@[expose] def whnfNext (env : Env) (e₁ : Expr) : Option Expr → Option Expr
  | some e₂ => if e₂.isLit then none else some e₂
  | none => unfoldDefinition env e₁

/-- The steps of `whnf`'s plain loop from `e` come to an end. -/
inductive WhnfHalts (cfg : CoreConfig) (G : CoreFns) (env : Env) (d : Nat) : Expr → Prop
  | intro {e e₁ : Expr} {o : Option Expr} (h₁ : G.whnfCore false d e = .ok e₁)
      (h₂ : reduceNat cfg G env d e₁ = .ok o)
      (h₃ : ∀ e₂, whnfNext env e₁ o = some e₂ → WhnfHalts cfg G env d e₂) : WhnfHalts cfg G env d e

theorem Ctx.leaf (C : Ctx lim eager env G r₀) (hE : LoopEnv env) {M : Expr} (hM : ToLeaf (.verified lim) eager env d M) :
    WAns lim eager env r₀ d M := good_of_stops C (hM.stops hE) M (.refl _)

/-! ## The ι steps of a run -/

theorem whnfAppW_iota {cfg : CoreConfig} : ∀ {xs : List Expr} {v : Expr} {st : WhnfStep},
    whnfAppW cfg G env d v xs = .ok st → ∀ (as rest : List Expr), as ++ rest = xs → as ≠ [] →
    ∀ {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule},
      v.getAppFn = .const c us → env.find? c = some (.recInfo cv mI rP isK rules) →
      (mkAppN v as).getAppArgs.length = mI + 1 → ∃ o, iotaRec cfg G env d (mkAppN v as) = .ok o
  | [], _, _, _, as, rest, he, hne, _, _, _, _, _, _, _, _, _, _ => absurd (List.append_eq_nil_iff.mp he).1 hne
  | a :: xs, v, st, h, as, rest, he, hne, c, us, cv, mI, rP, isK, rules, hf, hc, hl => by
    cases as with
    | nil => exact absurd rfl hne
    | cons b as =>
    injection he with h₁ h₂
    subst h₁
    have hnl : ∀ ty body, v ≠ .lam ty body := fun ty body h => by rw [h] at hf; exact nomatch hf
    rw [whnfAppW_ne_lam _ _ _ hnl] at h
    obtain ⟨o, ho, h⟩ := exceptBind_ok h
    cases as with
    | nil => exact ⟨o, ho⟩
    | cons a' as =>
      have hn : iotaRec cfg G env d (.app v b) = .ok none := by
        refine iotaRec_none fun c' us' cv' mI' rP' isK' rules' hf' hc' hl' => ?_
        have hf' : v.getAppFn = .const c' us' := hf'
        rw [hf] at hf'
        injection hf' with hcc _
        subst hcc
        rw [hc] at hc'
        injection Option.some.inj hc' with _ hmm
        subst hmm
        rw [getAppArgs_mkAppN] at hl
        simp only [getAppArgs, List.length_append, List.length_cons, List.length_nil] at hl hl'
        omega
      rw [hn] at ho
      cases ho
      exact whnfAppW_iota (v := .app v b) h (a' :: as) rest h₂ (by simp) hf hc hl

/-- The specification's run over the spine `v xs` covers the redexes longer than `v`. -/
theorem iotaAt_of_run {v : Expr} {xs args : List Expr} {st : WhnfStep}
    (h : whnfAppW (.verified lim) G env d v xs = .ok st) :
    IotaAt lim eager env G False d v.getAppArgs.length (v.getAppArgs.length + xs.length) (mkAppN (mkAppN v xs) args) := by
  intro t rest c us cv mI rP isK rules hz hf hc hl hn hm
  have h₁ := congrArg getAppFn hz
  have h₂ := congrArg getAppArgs hz
  rw [getAppFn_mkAppN, getAppFn_mkAppN, getAppFn_mkAppN, hf] at h₁
  rw [getAppArgs_mkAppN, getAppArgs_mkAppN, getAppArgs_mkAppN, List.append_assoc] at h₂
  -- the redex is `v` applied to a part of `xs`
  have ht : t = mkAppN v (xs.take (mI + 1 - v.getAppArgs.length)) := by
    have h₃ := congrArg (List.take (mI + 1)) h₂
    rw [List.take_left' hl, List.take_append, List.take_of_length_le (by omega), List.take_append_of_le_length
      (by omega)] at h₃
    have hv : v = mkAppN (.const c us) v.getAppArgs := by rw [← h₁, mkAppN_getApp]
    have ht : t = mkAppN (.const c us) t.getAppArgs := by rw [← hf, mkAppN_getApp]
    rw [ht, ← h₃, mkAppN_append, ← hv]
  have hne : xs.take (mI + 1 - v.getAppArgs.length) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega
  rw [ht] at hl ⊢
  exact .inl <| whnfAppW_iota h _ (xs.drop _) (List.take_append_drop ..) hne h₁ hc hl

/-! ## `whnfCore` -/

/-- What the start of a loop knows of the term `e`, applied to `args`. -/
structure Cold (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (s : CState) (e : Expr)
    (args : List Expr) : Prop where
  ok : CSOK (.verified lim) eager env s
  cold : ¬ HasSpecs s
  ws : WScoped d e
  closed : e.looseBVarsBounded 0 = true
  inst' : InstArgs d args
  good : ∀ z, Meets (.verified lim) eager env d (mkAppN e args) z → Good lim eager env r₀ d z

section Cold

variable {s : CState} {e : Expr} {args : List Expr}

theorem Cold.ltm (h : Cold lim eager env r₀ d s e args) : LTm s.loops.specs d e := .of_WScoped h.ws

theorem Cold.inLoop (h : Cold lim eager env r₀ d s e args) : InLoop s e := .inr (isOpen_false.mpr h.closed)

theorem Cold.inst (h : Cold lim eager env r₀ d s e args) :
    Inst lim eager env d s [] e args (mkAppN e args) := by
  have hu : unspec s.loops.specs e = e := unspec_WScoped h.ws
  exact ⟨⟨by simp [ClosedVals], by simp, by simp⟩, by rw [hu]; exact h.closed, h.inst', by
    rw [hu, instantiateLift_eq_self h.closed]⟩

theorem Cold.H (h : Cold lim eager env r₀ d s e args) :
    ∀ z', Strict (.verified lim) eager env d (mkAppN e args) z' → Good lim eager env r₀ d z' :=
  fun z' h' => h.good z' h'.prog.reach.meets

theorem Cold.leaf (C : Ctx lim eager env G r₀) (z : Expr) :
    LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M := fun hE _ _ hM => C.leaf hE hM

/-- **One step answers** where the plain loop's does. -/
theorem coldStep_ans (C : Ctx lim eager env G r₀) (hgood : GoodRec True G) (hc : Cold lim eager env r₀ d s e args)
    {st : WhnfStep} (hW : whnfCoreStepW (.verified lim) G env false d e = .ok st) :
    Ans (whnfCoreStepI .verified (mkFEnv env) r₀ .loops d e.getAppFn e) s := by
  have hf : (!s.loops.specs.isEmpty) = false := by have := hc.cold; simpa [HasSpecs] using this
  rw [whnfCoreStepI.eq_def]
  cases e with
  | sort | fvar | forallE | lam | const | lit => exact .pure _ _
  | app g a =>
    rw [whnfCoreStepW] at hW
    obtain ⟨v₀, hv₀, hW'⟩ := exceptBind_ok hW
    clear hW
    have hW := hW'
    clear hW'
    dsimp only
    split
    · rename_i hst
      have hself := hgood.stuckHead (c := false) (d := d) (h := (Expr.app g a).getAppFn) hst
      rw [hself] at hv₀
      cases hv₀
      refine whnfStuck_ans C (n := 0) (m := (Expr.app g a).getAppArgs.length) False.elim ?_ rfl (Nat.le_refl _)
        (fun h => absurd h hc.cold) hc.H (Cold.leaf C _) hc.ok hc.inLoop hc.ltm hc.inst
      have hz : (Expr.app g a).getAppFn.getAppArgs = [] := by
        cases hf : (Expr.app g a).getAppFn <;> first | rfl | (rw [hf] at hst; exact nomatch hst)
      have := iotaAt_of_run (eager := eager) (args := args) hW
      rwa [hz, List.length_nil, Nat.zero_add, mkAppN_getApp] at this
    refine Ans.step (x := pure _) rfl (Ans.step (hasSpecsAtM_loops_eq s) ?_)
    rw [ite_eq_right (by rw [hf]; decide)]
    have heq : Expr.app g a = mkAppN (Expr.app g a).getAppFn (getAppArgsArr (Expr.app g a)).toList := by
      rw [getAppArgsArr_toList, mkAppN_getApp]
    rw [← getAppArgsArr_toList] at hW
    generalize (Expr.app g a).getAppFn = h at *
    generalize getAppArgsArr (Expr.app g a) = A at *
    generalize Expr.app g a = e at *
    subst heq
    have hw := WScoped_mkAppN_iff.mp hc.ws
    have hb := bounded_mkAppN_iff.mp hc.closed
    have hAi : InstArgs d A.toList := fun a ha => ⟨hw.2 a ha, hb.2 a ha⟩
    refine Ans.bind ?_ fun v s₁ h₁ => ?_
    · rw [C.core_eq]
      exact C.cold hv₀ hc.ok hc.cold hw.1 hb.1 (hAi.append hc.inst')
        (by rw [mkAppN_append]; exact hc.good) _ _
    have hlh : LTm s.loops.specs d h := .of_WScoped hw.1
    obtain ⟨hr, hfull⟩ := C.loops.core hc.ok (.inr (isOpen_false.mpr hb.1)) hlh h₁
    have hoka : ∀ a ∈ A.toList, SpecOK s.loops.specs a 0 := fun a ha => SpecOK_WScoped (hw.2 a ha) 0
    have ha := hr.app hlh.ok hoka
    have hlv := ha.ltm hc.ltm
    have hin := ha.inLoop hc.ok hc.ltm.ok hc.inLoop
    obtain ⟨σ₁, z₁, hz₁, hm⟩ := hc.inst.res ha hc.ok hc.inLoop hc.ltm trivial
    have hG₁ := hc.good z₁ hm.meets
    have hopn : false = false → ∀ a ∈ A.toList, a.looseBVarsBounded 0 = true := fun _ => hb.2
    by_cases spd : HasSpecs s₁
    · exact (hG₁ _ (.refl _)).app hr.step.ok spd hr.memo.val hlv hz₁ hopn
    · -- the plain run
      obtain ⟨-, hg, hwv⟩ := run_spec (C.total.whnfCore (c := false) hc.ok hw.1 fun _ => ⟨v₀, hv₀⟩) (hfull spd)
      rw [hv₀] at hg
      cases hg
      have hzeq : z₁ = mkAppN (mkAppN v₀ A.toList) args := by
        have hcl := hlv.closed hr.step.ok.loops (hin.resolve_left spd)
        rw [hz₁.eq_closed hcl, unspec_cold spd]
      refine whnfApp_ans C (n := v₀.getAppArgs.length) (m := v₀.getAppArgs.length + A.toList.length)
        (by rw [hzeq]; exact iotaAt_of_run hW) (fun z' h => hc.good z' (hm.meets.trans h.prog.reach.meets))
        (Cold.leaf C _) _ 0 v₀ rfl hr.step.ok False.elim (by rw [List.drop_zero]; exact hin) hr.memo.val
        (by rw [List.drop_zero]; exact hlv) (by unfold Inst; rw [List.drop_zero]; exact hz₁) (Nat.le_refl _)
        (by simp)
  | proj sn i pe =>
    dsimp only
    refine Ans.step (hasSpecsAtM_loops_eq s) ?_
    rw [ite_eq_right (by rw [hf]; decide)]
    simp only [whnfCoreStepW, Bool.false_eq_true, ↓reduceIte] at hW
    obtain ⟨c, hg, -⟩ := exceptBind_ok hW
    have hwp : WScoped d pe := by have := hc.ws; simpa [WScoped] using this
    refine Ans.bind (.of_total (C.total.whnf hc.ok hwp fun _ => ⟨c, hg⟩)) fun c s₁ _ => ?_
    split <;> exact .pure _ _
  | letE t v b =>
    dsimp only
    refine Ans.bind (by split; exact hasSpecsAtM_ans _ _; exact .pure _ _) fun x s₁ _ => ?_
    split
    · exact .pure _ _
    · rw [inst1M_eq]; exact Ans.step (x := pure _) rfl (.pure _ _)
  | bvar i => have := hc.closed; simp [looseBVarsBounded] at this

end Cold

/-- **`whnfCore` at the start of a loop answers** where the plain loop's steps come to an end. -/
theorem coldCore_ans (C : Ctx lim eager env G r₀) (hgood : GoodRec True G) {e : Expr}
    (h : Halts (.verified lim) G env false d e) : ColdAns lim eager env r₀ d e := by
  -- one round, at the outcome `st` of the plain step
  have round : ∀ {e : Expr} {st : WhnfStep}, whnfCoreStepW (.verified lim) G env false d e = .ok st →
      (∀ e', st = .cont e' → ColdAns lim eager env r₀ d e') → ColdAns lim eager env r₀ d e := by
    intro e st hW hk s args hs hcold hw hb hi hG pend pendC
    have hc : Cold lim eager env r₀ d s e args := ⟨hs, hcold, hw, hb, hi, hG⟩
    rw [whnfCoreLoopI.eq_def]
    dsimp only
    split
    · exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _
    obtain ⟨o, ho⟩ : ∃ o, (if whnfCoreKeyC e.getAppFn e then whnfCoreLookupI .loops e else pure none :
        CheckCM (Option Expr)) s = .ok (o, s) := by
      split
      · exact whnfCoreLookupI_eq _ _ _
      · exact ⟨none, rfl⟩
    refine Ans.step ho ?_
    cases o with
    | some r => exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _
    | none =>
    dsimp only
    refine (coldStep_ans C hgood hc hW).bind fun r s₁ h₂ => ?_
    have hO := whnfCoreStep_run C.henv C.sound C.loops hs hc.inLoop hc.ltm h₂
    cases r with
    | done v => exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _
    | cont e' =>
      dsimp only
      have hl := hO.res.ltm hc.ltm
      -- the instance to go on with
      obtain ⟨σ', z', hz', hm⟩ : ∃ σ' z', Inst lim eager env d s₁ σ' e' args z' ∧
          Meets (.verified lim) eager env d (mkAppN e args) z' := by
        obtain ⟨σ', z', hz', hm⟩ := hc.inst.res hO.res hs hc.inLoop hc.ltm trivial
        exact ⟨σ', z', hz', hm.meets⟩
      by_cases spd : HasSpecs s₁
      · exact (hG z' hm _ (.refl _)).core hO.res.step.ok spd hl hz' _ _
      · have hrun := hO.full spd
        obtain ⟨-, hW', hw'⟩ := run_spec (whnfCoreStepC_spec C.total hgood C.henv (c := false) hs hw rfl
          fun _ => ⟨st, hW⟩) hrun
        rw [hW] at hW'
        cases hW'
        have hcl : (unspec s₁.loops.specs e').looseBVarsBounded 0 = true := hl.closed hO.res.step.ok.loops
          ((hO.res.inLoop hs hc.ltm.ok hc.inLoop).resolve_left spd)
        have hu := unspec_cold spd e'
        have hzeq := hz'.eq_closed hcl
        rw [hu] at hzeq hcl
        subst hzeq
        exact hk e' rfl hO.res.step.ok spd hw' hcl hi (fun z h => hG z (hm.trans h)) _ _
  induction h with
  | done h => exact round h fun e' h => nomatch h
  | cont h _ ih => exact round h fun e' h => by cases h; exact ih

/-! ## `whnf` -/

/-- **`whnf`'s loop answers from the start**, where the plain loop's steps come to an end. -/
theorem coldWhnf_ans (C : Ctx lim eager env G r₀) (hgood : GoodRec True G) {e : Expr}
    (h : WhnfHalts (.verified lim) G env d e) :
    Stops G (.verified lim) eager env d e → WScoped d e → e.looseBVarsBounded 0 = true →
    ∀ {s : CState}, CSOK (.verified lim) eager env s → ¬ HasSpecs s →
    Ans (whnfLoopI (mkFEnv env) r₀ .loops d e) s := by
  -- the loop goes on at an unfolding with the β steps at its head taken
  suffices H : ∀ e', e' = e ∨ e' = e.headBeta → Stops G (.verified lim) eager env d e' → WScoped d e' →
      e'.looseBVarsBounded 0 = true → ∀ {s : CState}, CSOK (.verified lim) eager env s → ¬ HasSpecs s →
      Ans (whnfLoopI (mkFEnv env) r₀ .loops d e') s from H e (.inl rfl)
  induction h with
  | @intro e₀ e₁ o h₁ h₂ h₃ ih =>
  intro e hβ hS hw hb s hs hcold
  replace h₁ : G.whnfCore false d e = .ok e₁ := by
    rcases hβ with rfl | rfl
    · exact h₁
    · exact (hgood.beta fun _ => ⟨_, h₁⟩).trans h₁
  have hG : ∀ z, Meets (.verified lim) eager env d (mkAppN e []) z → Good lim eager env r₀ d z :=
    fun z h => good_of_stops C (hS.meets h)
  have hc : Cold lim eager env r₀ d s e [] := ⟨hs, hcold, hw, hb, by simp [InstArgs], hG⟩
  rw [whnfLoopI.eq_def]
  refine Ans.bind (by rw [C.core_eq]; exact C.cold h₁ hs hcold hw hb hc.inst' hG _ _) fun e₁' s₁ hr₁ => ?_
  obtain ⟨hr, hfull⟩ := C.loops.core hs hc.inLoop hc.ltm hr₁
  have hl₁ := hr.ltm hc.ltm
  obtain ⟨σ₁, z₁, hz₁, hm⟩ := hc.inst.res hr hs hc.inLoop hc.ltm trivial
  by_cases spd : HasSpecs s₁
  · -- a recursor is specialised
    have hG₁ : ∀ z', Meets (.verified lim) eager env d z₁ z' → WAns lim eager env r₀ d z' :=
      fun z' h => hG z' (hm.meets.trans h) _ (.refl _)
    exact loopRound_ans C (hS.meets hm.meets) (fun z' h => hG₁ z' h.reach.meets) hr.step.ok spd hl₁ hz₁
      (fun _ _ _ _ _ hs hh hb _ hz => (hG₁ _ (.refl _)).rule hs hh hb hz)
      fun hs hh he hz h _ => (hG₁ _ h.meets).loop hs hh he hz
  have hcl₁ := hl₁.closed hr.step.ok.loops ((hr.inLoop hs hc.ltm.ok hc.inLoop).resolve_left spd)
  have hzeq := hz₁.eq_closed hcl₁
  have hw₁ := hl₁.ws
  rw [unspec_cold spd] at hzeq hcl₁ hw₁
  obtain ⟨-, hg, -⟩ := run_spec (C.total.whnfCore (c := false) hs hw fun _ => ⟨e₁, h₁⟩) (hfull spd)
  rw [h₁] at hg
  have hg := Except.ok.inj hg
  clear hfull hr₁
  subst e₁'
  replace hzeq : z₁ = e₁ := hzeq
  subst z₁
  replace hm : Reach (.verified lim) eager env d e e₁ := hm
  have hS₁ := hS.meets hm.meets
  have hcold' : ∀ {s : CState}, ¬ HasSpecs s → (!s.loops.specs.isEmpty) = false := fun h => by simpa [HasSpecs] using h
  refine Ans.step (hasSpecsAtM_loops_eq s₁) ?_
  rw [ite_eq_right (by rw [hcold' spd]; decide)]
  obtain ⟨o', s₂, hr₂, hs₂, hg₂, hwo⟩ := triple_total_iff_run.mp
    (reduceNatC_spec C.total hr.step.ok hw₁ fun _ => ⟨o, h₂⟩)
  rw [h₂] at hg₂
  cases hg₂
  refine Ans.step hr₂ ?_
  have hcore : whnfCore (.verified lim) eager env d e₁ = .ok e₁ :=
    whnfCore_idem (ok_le (CoreFns.monotone_whnfCore_app _ (fun _ _ h => h) false d e _ _ C.le) h₁)
  have hp₂ : reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d e₁ = .ok o :=
    ok_le (reduceNat.record_monotone _ (.verified lim) _ (fun _ _ h => h) env d e₁ _ _ C.le) h₂
  have hst₂ := LStep.of_cold spd hs₂
  -- a step to the closed term `e₂`, in either phase
  have next : ∀ {e₂' e₂ : Expr} {s₃ : CState}, whnfNext env e₁ o = some e₂' → e₂ = e₂' ∨ e₂ = e₂'.headBeta →
      Reach (.verified lim) eager env d e₁ e₂ →
      WScoped d e₂ → e₂.looseBVarsBounded 0 = true → CSOK (.verified lim) eager env s₃ →
      Ans (whnfLoopI (mkFEnv env) r₀ .loops d e₂) s₃ := by
    intro e₂' e₂ s₃ hn hβ₂ hred hw₂ hb₂ hs₃
    have hm₂ : Meets (.verified lim) eager env d e e₂ := hm.meets.trans hred.meets
    by_cases spd₃ : HasSpecs s₃
    · refine (hG e₂ hm₂ _ (.refl _)).loop (σ := []) hs₃ spd₃ (.of_WScoped hw₂) ?_
      have hu : unspec s₃.loops.specs e₂ = e₂ := unspec_WScoped hw₂
      exact ⟨⟨by simp [ClosedVals], by simp, by simp⟩, by rw [hu]; exact hb₂, by simp [InstArgs], by
        rw [hu, instantiateLift_eq_self hb₂]; rfl⟩
    · exact ih e₂' hn e₂ hβ₂ (hS.meets hm₂) hw₂ hb₂ hs₃ spd₃
  cases o with
  | some e₂ =>
    dsimp only
    split
    · exact .pure _ _
    rename_i hl
    have hb₂ : e₂.looseBVarsBounded 0 = true := by
      rcases reduceNat_value hp₂ with ⟨l, rfl⟩ | rfl | rfl <;> rfl
    exact next (by simp [whnfNext, hl]) (.inl rfl) (Strict.single (.nat hcore hp₂)).prog.reach hwo hb₂ hs₂
  | none =>
    dsimp only
    refine Ans.bind (x := do
          if ← hasSpecsAtM .loops then unfoldLoopI (mkFEnv env) r₀ d false e₁
          else unfoldDefinitionI (mkFEnv env) false e₁) ?_ fun o₂ s₃ hr₃ => ?_
    all_goals by_cases spd₂ : HasSpecs s₂
    · -- the argument of an operation has specialised one
      refine Ans.step (hasSpecsAtM_loops_eq s₂) ?_
      rw [ite_eq_left (by simpa [HasSpecs] using spd₂)]
      refine unfoldLoop_ans (z := e₁) (σ := []) (args := []) C hs₂ spd₂ (.of_WScoped hw₁) ?_
        (fun h => absurd h (not_markHead_WScoped hw₁)) fun z' h => hG z' (hm.meets.trans h.reach.meets) _ (.refl _)
      have hu : unspec s₂.loops.specs e₁ = e₁ := unspec_WScoped hw₁
      exact ⟨⟨by simp [ClosedVals], by simp, by simp⟩, by rw [hu]; exact hcl₁, by simp [InstArgs], by
        rw [hu, instantiateLift_eq_self hcl₁]; rfl⟩
    · refine Ans.step (hasSpecsAtM_loops_eq s₂) ?_
      rw [ite_eq_right (by rw [hcold' spd₂]; decide)]
      exact .of_triple (unfoldDefinitionC_spec hs₂.tables e₁)
    · obtain ⟨b, s₂', hb₂, hr₃⟩ := run_bind.mp hr₃
      obtain ⟨rfl, hbt⟩ := hasSpecsAtM_loops hb₂
      rw [ite_eq_left (hbt.mpr spd₂)] at hr₃
      have hlw : LTm s₂.loops.specs d e₁ := .of_WScoped hw₁
      have hu : unspec s₂.loops.specs e₁ = e₁ := unspec_WScoped hw₁
      have hC := unfoldLoop_run C.henv C.loops hs₂ spd₂ hlw
        (fun _ _ _ => by rw [hu]; exact hp₂) hr₃
      cases o₂ with
      | none => exact .pure _ _
      | some e₂ =>
        have hz : Inst lim eager env d s₂ [] e₁ [] e₁ :=
          ⟨⟨by simp [ClosedVals], by simp, by simp⟩, by rw [hu]; exact hcl₁, by simp [InstArgs], by
            rw [hu, instantiateLift_eq_self hcl₁]; rfl⟩
        obtain ⟨hl₂, σ₂, z₂, hz₂, hr₂, -⟩ := hC.inst hs₂ spd₂ hlw hz
        exact (hG z₂ (hm.meets.trans hr₂.meets) _ (.refl _)).loop hC.step.ok (hC.step.hasSpecs spd₂) hl₂ hz₂
    · obtain ⟨b, s₂', hb₂, hr₃⟩ := run_bind.mp hr₃
      obtain ⟨rfl, hbt⟩ := hasSpecsAtM_loops hb₂
      rw [ite_eq_right (fun h => spd₂ (hbt.mp h))] at hr₃
      obtain ⟨hf₃, hu⟩ := run_spec (unfoldDefinitionC_spec hs₂.tables e₁) hr₃
      cases o₂ with
      | none => exact .pure _ _
      | some e₂ =>
        obtain ⟨e₂', hu', rfl⟩ := unfoldedBeta_some hu.symm
        have hw₂ := unfoldDefinition_WScoped C.henv hu' hw₁
        have hb₂ := unfoldDefinition_looseBVars C.henv hu' hcl₁
        have hle : OpenLe (.verified lim) eager env none AnyArgs e₂' e₂'.headBeta := .headBeta (.of_closed hb₂)
        exact next hu' (.inr rfl) ((Strict.single (.delta hu' hp₂)).prog.reach.trans
          (hle.closed hb₂ hw₂ [] (by simp [InstArgs]) trivial)) hw₂.headBeta (hle.bd 0 hb₂)
          (hs₂.fill hf₃)

end ConLeche.Cached
