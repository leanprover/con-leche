module

public import ConLeche.Verify.Cached.LoopRuleC
import ConLeche.Verify.InferLemmas

public section

/-!
# `whnfCore` inside `whnf`'s loop

Every step and the loop itself answer a term that reduces as what they were asked (`LRes`), and do
what they do outside the loops where no recursor is specialised at the end.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d f : Nat}

/-! ## The relation, along a chain -/

/-- The terms the loops run on: any, once a recursor is specialised, closed ones before. -/
@[expose] def InLoop (s : CState) (e : Expr) : Prop := Hot s ∨ isOpen e = false

theorem LRes.of {A : Nat → Prop} {e v : Expr} {s s' : CState} (hst : LStep .verified eager env s s')
    (he : SpecOK s.loops.specs e 0) (hv : SpecOK s'.loops.specs v 0)
    (hle : OpenLe .verified eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v)) :
    LRes .verified eager env A e v s s' :=
  ⟨hst, he.grow hst.le, hv, by rw [unspec_grow hst.le he]; exact hle⟩

theorem LRes.le' {A : Nat → Prop} {e v : Expr} {s s' : CState} (h : LRes .verified eager env A e v s s')
    (he : SpecOK s.loops.specs e 0) :
    OpenLe .verified eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v) := by
  have := h.memo.le; rwa [unspec_grow h.step.le he] at this

theorem ContOK.res {e r : Expr} {s s' : CState} (h : ContOK eager env e (some r) s s')
    (he : SpecOK s.loops.specs e 0) : LRes .verified eager env AnyArgs e r s s' :=
  .of h.1 he (h.2 r rfl).1 (h.2 r rfl).2

theorem LRes.inLoop {A : Nat → Prop} {e v : Expr} {s s' : CState}
    (h : LRes .verified eager env A e v s s') (hs : CSOK .verified eager env s)
    (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) : InLoop s' v := by
  rcases hh with hh | ho
  · exact .inl (h.step.hot hh)
  · refine .inr (isOpen_false.mpr (bounded_of_unspec h.step.ok.loops.fulls h.memo.val ?_))
    exact (h.le' he).bd 0 (unspec_bounded hs.loops.outs he (isOpen_false.mp ho))

theorem LRes.trans {A : Nat → Prop} {e e' v : Expr} {s s₁ s' : CState}
    (h₁ : LRes .verified eager env A e e' s s₁) (h₂ : LRes .verified eager env A e' v s₁ s')
    (hs : CSOK .verified eager env s) (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) :
    LRes .verified eager env A e v s s' := by
  refine .of (h₁.step.trans h₂.step) he h₂.memo.val ((h₁.le' he).trans ?_)
  have h := h₂.le' h₁.memo.val
  rcases hh with hh | ho
  · rwa [h₁.step.nv hh] at h
  · exact h.nv_closed ((h₁.le' he).bd 0 (unspec_bounded hs.loops.outs he (isOpen_false.mp ho)))

/-- A step, applied to further arguments. -/
theorem LRes.app {e v : Expr} {s s' : CState} (h : LRes .verified eager env AnyArgs e v s s')
    (he : SpecOK s.loops.specs e 0) {as : List Expr} (has : ∀ a ∈ as, SpecOK s.loops.specs a 0) :
    LRes .verified eager env AnyArgs (mkAppN e as) (mkAppN v as) s s' := by
  refine .of h.step (SpecOK_mkAppN.mpr ⟨he.mono (Nat.zero_le _), has⟩)
    (SpecOK_mkAppN.mpr ⟨h.memo.val.mono (Nat.zero_le _), fun a ha => (has a ha).grow h.step.le⟩) ?_
  rw [unspec_mkAppN he, unspec_mkAppN h.memo.val, unspec_map_grow h.step.le has]
  exact (h.le' he).app fun _ _ => trivial

theorem LTm.mkAppN_inv (hF : OutsFull S) {e : Expr} {as : List Expr} (he : SpecOK S e 0)
    (h : LTm S d (mkAppN e as)) : LTm S d e ∧ ∀ a ∈ as, LTm S d a := by
  have hok := SpecOK_mkAppN.mp h.ok
  have hw := h.ws
  rw [unspec_mkAppN he, WScoped_mkAppN_iff] at hw
  exact ⟨⟨he, hw.1⟩, fun a ha => ⟨hok.2 a ha, hw.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩⟩

theorem isOpen_mkAppN {e : Expr} {as : List Expr} (h : isOpen (mkAppN e as) = false) :
    isOpen e = false ∧ ∀ a ∈ as, isOpen a = false := by
  rw [isOpen_false, bounded_mkAppN_iff] at h
  exact ⟨isOpen_false.mpr h.1, fun a ha => isOpen_false.mpr (h.2 a ha)⟩

/-! ## β -/

/-- Unfolding keeps λs. -/
theorem unspec_ne_lam {l : LoopState} (hl : LoopOK .verified eager env l) {t : Expr}
    (h : SpecOK l.specs t 0) (hn : ∀ ty b, t ≠ .lam ty b) : ∀ ty b, unspec l.specs t ≠ .lam ty b := by
  intro ty b heq
  cases hs : specNum? t.getAppFn with
  | some i =>
    obtain ⟨sr, hi, -, -⟩ := h.spine hs
    have hf := congrArg getAppFn heq
    rw [unspec_spec_spine hs hi, sr.term_eq, getAppFn_mkAppN] at hf
    have hw := hl.specs i sr hi
    have hp : ∀ (ps : List (Name × Nat)) (x : Expr), (∀ ty b, x.getAppFn ≠ .lam ty b) →
        ∀ ty b, (projChain ps x).getAppFn ≠ .lam ty b := fun ps => by
      induction ps with
      | nil => exact fun _ h => h
      | cons p ps ih => exact fun x _ => ih (.proj p.1 p.2 x) fun _ _ h => nomatch h
    refine hp _ _ (fun ty b h => ?_) ty b hf
    rw [getAppFn_mkAppN, hw.out, instantiateLift_mkAppN, getAppFn_mkAppN] at h
    exact nomatch h
  | none =>
    cases t with
    | lam ty b => exact hn ty b rfl
    | app f a =>
      have := unspec_spine h hs
      rw [getAppArgs, List.map_append, mkAppN_append] at this
      rw [this] at heq; exact nomatch heq
    | fvar i ty' =>
      simp only [getAppFn] at hs
      have : unspec l.specs (.fvar i ty') = .fvar i ty' := by simp [unspec, unspecL, hs, mkAppN]
      rw [this] at heq; exact nomatch heq
    | _ => exact nomatch heq

theorem peelBeta_unspec {l : LoopState} (hl : LoopOK .verified eager env l) : ∀ {as : List Expr} {t : Expr}
    {acc : List Expr}, SpecOK l.specs t 0 → (∀ a ∈ acc, SpecOK l.specs a 0) →
    (∀ a ∈ as, SpecOK l.specs a 0) → SpecOK l.specs (peelBeta t acc as) 0 ∧
      unspec l.specs (peelBeta t acc as) =
        peelBeta (unspec l.specs t) (acc.map (unspec l.specs)) (as.map (unspec l.specs))
  | [], t, acc, ht, hacc, _ => by
    rw [peelBeta_nil, List.map_nil, peelBeta_nil]
    exact ⟨.instantiateLift hacc 0 ht, unspec_instantiateLift hl.outs hacc 0 ht⟩
  | a :: as, t, acc, ht, hacc, has => by
    by_cases hlam : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hlam
      exact peelBeta_unspec hl (as := as) (t := b) (acc := a :: acc) ht.2 (by simp_all) (by simp_all)
    · have hn : ∀ ty b, t ≠ .lam ty b := fun ty b h => hlam ⟨ty, b, h⟩
      have hi := SpecOK.instantiateLift hacc 0 ht
      rw [peelBeta_ne_lam hn, peelBeta_ne_lam (unspec_ne_lam hl ht hn)]
      exact ⟨SpecOK_mkAppN.mpr ⟨hi.mono (Nat.zero_le _), has⟩, by
        rw [unspec_mkAppN hi, unspec_instantiateLift hl.outs hacc 0 ht]⟩

theorem extract_toList (args : Array Expr) (i j : Nat) :
    (args.extract i j).toList = (args.toList.take j).drop i := by
  rw [Array.toList_extract, List.extract_eq_take_drop, List.drop_take]

theorem instRevRangeAt_eq' {opn : Bool} {t : Expr} {args : Array Expr} {i j : Nat}
    (h : opn = false → ∀ a ∈ args.toList, a.looseBVarsBounded 0 = true) :
    instRevRangeAt opn t args i j = t.instantiateLift ((args.toList.take j).drop i).reverse := by
  unfold instRevRangeAt
  split
  · rw [instantiateLiftC_spec, extract_toList]
  · rename_i ho
    rw [instantiateRevRange_spec, extract_toList, instantiateLift_eq_instantiateList]
    exact fun v hv => h (by simpa using ho) v
      (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp hv)))

theorem betaPeel_run {opn : Bool} {args : Array Expr}
    (hcl : opn = false → ∀ a ∈ args.toList, a.looseBVarsBounded 0 = true) {i₀ : Nat} : ∀ (n i : Nat)
    (t : Expr) {r : WhnfStep} {s s' : CState}, args.size - i = n → i₀ ≤ i → i ≤ args.size →
    betaPeelI .verified (mkFEnv env) eager f d opn t i₀ args i s = .ok (r, s') →
    s = s' ∧ r = .cont (peelBeta t ((args.toList.take i).drop i₀).reverse (args.toList.drop i)) := by
  intro n
  induction n with
  | zero =>
    intro i t r s s' hn h₀ hi h
    rw [betaPeelI.eq_def, dite_eq_right (by omega)] at h
    replace h := run_pure_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    rw [List.drop_of_length_le (l := args.toList) (by simp; omega), peelBeta_nil, instRevRangeAt_eq' hcl]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro i t r s s' hn h₀ hi h
    have hlt : i < args.size := by omega
    have hdrop : args.toList.drop i = args[i] :: args.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp
    rw [betaPeelI.eq_def, dite_eq_left hlt] at h
    have hstop : (∀ ty b, t ≠ .lam ty b) →
        (do let e' ← pure (instRevRangeAt opn t args i₀ i)
            pure (.cont (mkAppRange e' args i args.size)) : CheckCM WhnfStep) s = .ok (r, s') →
        s = s' ∧ r = .cont (peelBeta t ((args.toList.take i).drop i₀).reverse (args.toList.drop i)) := by
      intro hl h
      replace h := run_pure_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      rw [peelBeta_ne_lam hl, instRevRangeAt_eq' hcl, mkAppRange_size]
      exact ⟨rfl, rfl⟩
    cases t with
    | lam ty b =>
      obtain ⟨rfl, rfl⟩ := ih (i + 1) b (by omega) (by omega) (by omega) h
      refine ⟨rfl, ?_⟩
      rw [hdrop, peelBeta]
      congr 2
      rw [List.take_succ_eq_append_getElem (by simpa using hlt), List.drop_append_of_le_length
        (by simp; omega), List.reverse_append]
      simp
    | _ => exact hstop (fun _ _ h => nomatch h) h

/-! ## Before a recursor is specialised -/

theorem unspecL_empty : ∀ (e : Expr) (as : List Expr), unspecL #[] e as = mkAppN e as := by
  intro e
  induction e with
  | app f a ihf iha => intro as; rw [unspecL, ihf, iha]; rfl
  | fvar i ty =>
    intro as
    simp only [unspecL]
    cases specNum? (.fvar i ty) <;> simp
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ => intro as; simp only [unspecL, ih₁, ih₂, mkAppN]
  | letE t v b ih₁ ih₂ ih₃ => intro as; simp only [unspecL, ih₁, ih₂, ih₃, mkAppN]
  | proj sn i b ih => intro as; simp only [unspecL, ih, mkAppN]
  | _ => intro as; rfl

theorem unspec_cold {s : CState} (h : ¬ Hot s) (e : Expr) : unspec s.loops.specs e = e := by
  rw [Classical.not_not.mp h]; exact unspecL_empty e []

theorem LStep.of_cold {s s' : CState} (h : ¬ Hot s) (hs' : CSOK .verified eager env s') :
    LStep .verified eager env s s' :=
  ⟨hs', fun j sr hj => by rw [Classical.not_not.mp h] at hj; exact (nomatch hj), fun hh => absurd hh h⟩

/-! ## Steps -/

/-- The term of a step. -/
@[expose] def stepTerm : WhnfStep → Expr
  | .done v => v
  | .cont e => e

theorem ifHyps_run {α : Type} {x : CheckCM (Option α)} {o : Option α} {s s' : CState}
    (h : ifHypsM x s = .ok (o, s')) : (o = none ∧ s = s') ∨ x s = .ok (o, s') := by
  unfold ifHypsM at h
  replace h := run_get_bind.mp h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .inl ⟨rfl, rfl⟩
  · exact .inr h

theorem isHotM_loops {s s' : CState} {b : Bool} (h : isHotM .loops s = .ok (b, s')) :
    s = s' ∧ (b = true ↔ Hot s) := by
  obtain ⟨rfl, rfl⟩ := run_hasSpecs.mp h
  refine ⟨rfl, ?_⟩
  simp only [Bool.not_eq_true', Array.isEmpty_eq_false_iff]; exact Iff.rfl

/-- What an attempt at an ι step answers for the redex `e`, and outside the loops where it leaves no
recursor specialised. -/
structure TryOK (eager : Bool) (env : Env) (e : Expr) (o : Option Expr) (full : Prop) (s s' : CState) :
    Prop where
  step : LStep .verified eager env s s'
  res : ∀ r, o = some r → LRes .verified eager env AnyArgs e r s s'
  full : ¬ Hot s' → full

/-- The ι step at the redex `e₀ = c.{us} args[:mI + 1]`. -/
theorem iotaAt_run (henv : EnvWF env) (ih : SSimC .verified eager env f) (il : LSim eager env f)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hus : us.length = cv.levelParams.length)
    {args : Array Expr} (hk : mI + 1 ≤ args.size) {o : Option Expr} {s s' : CState}
    (hs : CSOK .verified eager env s) (hh : InLoop s (mkAppN (.const c us) args.toList))
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (h : iotaAtI .verified (mkFEnv env) eager f .loops d c us cv mI rP isK rules
      (mkAppN (.const c us) args.toList) args s = .ok (o, s')) :
    TryOK eager env (mkAppN (.const c us) (args.toList.take (mI + 1))) o
      (iotaAtI .verified (mkFEnv env) eager f .full d c us cv mI rP isK rules
        (mkAppN (.const c us) args.toList) args s = .ok (o, s')) s s' := by
  rw [iotaAtI.eq_def] at h
  obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, hb⟩ := isHotM_loops h₁
  split at h
  · rename_i hbt
    have hh := hb.mp hbt
    obtain ⟨hst, hr⟩ := iotaInLoop_run henv ih il hc hus hk hs hh he h
    exact ⟨hst, hr, fun hn => absurd (hst.hot hh) hn⟩
  · rename_i hbf
    have hnh : ¬ Hot s := fun h => hbf (hb.mpr h)
    have ho : isOpen (mkAppN (.const c us) args.toList) = false := hh.resolve_left hnh
    obtain ⟨-, hargs⟩ := he.mkAppN_inv hs.loops.fulls (e := .const c us) trivial
    obtain ⟨hs', hi, hw⟩ := run_spec (iotaRecC_spec ih henv hs hc hus hk
      (fun a ha => by have := (hargs a ha).ws; rwa [unspec_cold hnh] at this) rfl) h
    have hst := LStep.of_cold hnh hs'
    refine ⟨hst, ?_, fun _ => ?_⟩
    · rintro r rfl
      have hw : WScoped d r := hw
      have ho₀ := (isOpen_mkAppN ho).2
      refine .of hst (SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (hargs a (List.mem_of_mem_take ha)).ok⟩)
        (SpecOK_WScoped hw 0) ?_
      rw [unspec_WScoped hw, unspec_cold hnh]
      refine .of_iotaRec henv (bounded_mkAppN_iff.mpr ⟨rfl, fun a ha =>
        isOpen_false.mp (ho₀ a (List.mem_of_mem_take ha))⟩) (WScoped_mkAppN_iff.mpr
          ⟨by simp [WScoped], fun a ha => ?_⟩) hi
      have := (hargs a (List.mem_of_mem_take ha)).ws
      rwa [unspec_cold hnh] at this
    · rw [iotaAtI.eq_def]; exact h

/-- What a step of the loop answers for `e`, and outside the loops where it leaves no recursor
specialised. -/
structure StepOK (eager : Bool) (env : Env) (e : Expr) (r : WhnfStep) (full : Prop) (s s' : CState) :
    Prop where
  res : LRes .verified eager env AnyArgs e (stepTerm r) s s'
  full : ¬ Hot s' → full

/-- The two attempts at the ι step of the redex at the front of the spine `c.{us} args`: the loop's
own, then the recursor's. -/
theorem iotaBoth_run (henv : EnvWF env) (ih : SSimC .verified eager env f) (il : LSim eager env f)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hus : us.length = cv.levelParams.length)
    {pre args : Array Expr} {rest pn : List Expr} (hpn : rP ≤ mI → pn = args.toList.take rP) (hpre : args.toList.take (mI + 1) = pre.toList.take (mI + 1))
    (hk : mI + 1 ≤ pre.size) (hk' : mI + 1 ≤ args.size)
    (hrest : args.toList.drop (mI + 1) = rest) {K : Option Expr → CheckCM WhnfStep}
    {r : WhnfStep} {s s' : CState} (hs : CSOK .verified eager env s)
    (hh : InLoop s (mkAppN (.const c us) args.toList))
    (hh' : InLoop s (mkAppN (.const c us) pre.toList) )
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (he' : LTm s.loops.specs d (mkAppN (.const c us) pre.toList))
    (h : (do
        match ← ifHypsM (loopIotaI .verified (mkFEnv env) eager f d c us cv mI rP isK rules
          (mkAppN (.const c us) (args.toList.take (mI + 1))) (mkAppN (.const c us) pn)
          args) with
        | some e'' => (pure (.cont e'') : CheckCM WhnfStep)
        | none =>
          let o ← iotaAtI .verified (mkFEnv env) eager f .loops d c us cv mI rP isK rules
            (mkAppN (.const c us) pre.toList) pre
          K o) s = .ok (r, s')) :
    StepOK eager env (mkAppN (.const c us) args.toList) r False s s' ∨
      ∃ o s₁, K o s₁ = .ok (r, s') ∧ LStep .verified eager env s s₁ ∧
        (∀ x, o = some x → LRes .verified eager env AnyArgs (mkAppN (.const c us) args.toList)
          (mkAppN x rest) s s₁) ∧
        (¬ Hot s₁ → iotaAtI .verified (mkFEnv env) eager f .full d c us cv mI rP isK rules
          (mkAppN (.const c us) pre.toList) pre s = .ok (o, s₁)) := by
  obtain ⟨o₁, s₁, h₁, h⟩ := run_bind.mp h
  have key : ContOK eager env (mkAppN (.const c us) args.toList) o₁ s s₁ ∧
      (¬ Hot s₁ → o₁ = none ∧ s = s₁) := by
    rcases ifHyps_run h₁ with ⟨rfl, rfl⟩ | h₁
    · exact ⟨.none (.refl hs), fun _ => ⟨rfl, rfl⟩⟩
    · exact loopIota_run henv ih il hc hk' hs hh he hpn h₁
  obtain ⟨hC, hcold⟩ := key
  cases o₁ with
  | some e'' =>
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact .inl ⟨hC.res he.ok, fun hn => nomatch (hcold hn).1⟩
  | none =>
    right
    obtain ⟨o, s₂, h₂, h⟩ := run_bind.mp h
    have hst := hC.1
    have hh₁ : InLoop s₁ (mkAppN (.const c us) pre.toList) := by
      rcases hh' with hh' | ho
      · exact .inl (hst.hot hh')
      · exact .inr ho
    have hT := iotaAt_run henv ih il hc hus hk hst.ok hh₁ (he'.grow hst.le) h₂
    refine ⟨o, s₂, h, hst.trans hT.step, fun x hx => ?_, fun hn => ?_⟩
    · have hsplit : mkAppN (.const c us) args.toList =
          mkAppN (mkAppN (.const c us) (pre.toList.take (mI + 1))) rest := by
        rw [← mkAppN_append, ← hpre, ← hrest, List.take_append_drop]
      have hargs := (he.mkAppN_inv hs.loops.fulls (e := .const c us) trivial).2
      have hok₀ : SpecOK s.loops.specs (mkAppN (.const c us) (pre.toList.take (mI + 1))) 0 := by
        rw [← hpre]
        exact SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (hargs a (List.mem_of_mem_take ha)).ok⟩
      have hokr : ∀ a ∈ rest, SpecOK s.loops.specs a 0 := fun a ha => by
        rw [← hrest] at ha; exact (hargs a (List.mem_of_mem_drop ha)).ok
      rw [hsplit]
      refine LRes.app ?_ hok₀ hokr
      have hr := hT.res x hx
      refine .of (hst.trans hT.step) hok₀ hr.memo.val ?_
      have hle := hr.le' (hok₀.grow hst.le)
      rw [unspec_grow hst.le hok₀] at hle
      rcases hh' with hh' | ho
      · rwa [hst.nv hh'] at hle
      · refine hle.nv_closed (unspec_bounded hs.loops.outs hok₀ ?_)
        exact bounded_mkAppN_iff.mpr ⟨rfl, fun a ha =>
          isOpen_false.mp ((isOpen_mkAppN ho).2 a (List.mem_of_mem_take ha))⟩
    · obtain ⟨-, rfl⟩ := hcold fun h => hn (hT.step.hot h)
      exact hT.full hn

theorem mkAppN_const_getApp {e : Expr} {c : Name} {us : List Level} (hf : e.getAppFn = .const c us) :
    e = mkAppN (.const c us) (getAppArgsArr e).toList := by
  rw [getAppArgsArr_toList, ← hf, mkAppN_getApp]

theorem StepOK.done {e : Expr} {s : CState} {full : Prop} (hs : CSOK .verified eager env s)
    (he : SpecOK s.loops.specs e 0) (hf : full) : StepOK eager env e (.done e) full s s :=
  ⟨.of (.refl hs) he he (.refl _), fun _ => hf⟩

/-- **The argument loop.** -/
theorem whnfApp_run (henv : EnvWF env) (ih : SSimC .verified eager env f) (il : LSim eager env f)
    {opn : Bool} {args : Array Expr} (hcl : opn = false → ∀ a ∈ args.toList, a.looseBVarsBounded 0 = true) :
    ∀ (n i : Nat) (v : Expr) {r : WhnfStep} {s s' : CState}, args.size - i = n →
    CSOK .verified eager env s → InLoop s (mkAppN v (args.toList.drop i)) → SpecOK s.loops.specs v 0 →
    LTm s.loops.specs d (mkAppN v (args.toList.drop i)) →
    whnfAppI .verified (mkFEnv env) eager f d .loops opn v args i s = .ok (r, s') →
    StepOK eager env (mkAppN v (args.toList.drop i)) r
      (whnfAppI .verified (mkFEnv env) eager f d .full opn v args i s = .ok (r, s')) s s' := by
  intro n
  induction n with
  | zero =>
    intro i v r s s' hn hs hh hv he h
    have hdrop : args.toList.drop i = [] := List.drop_of_length_le (by simp; omega)
    rw [whnfAppI.eq_def, dite_eq_right (by omega)] at h
    have hf : whnfAppI .verified (mkFEnv env) eager f d .full opn v args i s = .ok (r, s') := by
      rw [whnfAppI.eq_def, dite_eq_right (by omega)]; exact h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    rw [hdrop] at he ⊢
    exact .done hs he.ok hf
  | succ n ihn =>
    intro i v r s s' hn hs hh hv he h
    have hlt : i < args.size := by omega
    have hdrop : args.toList.drop i = args[i] :: args.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp
    rw [whnfAppI.eq_def, dite_eq_left hlt] at h
    by_cases hl : ∃ ty b, v = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      obtain ⟨rfl, hr⟩ := betaPeel_run hcl _ (i + 1) b rfl (by omega) (by omega) h
      have hargs := (he.mkAppN_inv hs.loops.fulls hv).2
      have hpb : peelBeta b ((args.toList.take (i + 1)).drop i).reverse (args.toList.drop (i + 1)) =
          peelBeta (.lam ty b) [] (args.toList.drop i) := by
        rw [hdrop, peelBeta, List.take_succ_eq_append_getElem (by simpa using hlt),
          List.drop_append_of_le_length (by simp; omega), List.reverse_append]
        simp
      rw [hpb] at hr
      have hp := peelBeta_unspec hs.loops (as := args.toList.drop i) (acc := []) hv (by simp)
        fun a ha => (hargs a ha).ok
      refine ⟨.of (.refl hs) he.ok (by rw [hr]; exact hp.1) ?_, fun _ => ?_⟩
      · rw [hr]
        show OpenLe _ _ _ _ _ _ (unspec s.loops.specs (peelBeta _ _ _))
        rw [hp.2, unspec_mkAppN hv]; exact .beta _ _
      · rw [whnfAppI.eq_def, dite_eq_left hlt]; exact h
    have hstep : ∀ at', whnfAppI .verified (mkFEnv env) eager f d at' opn v args i = (do
        let fa ← pure (Expr.app v args[i])
        match Expr.getAppFn fa with
        | .const c us =>
          match (mkFEnv env).find? c with
          | some (.recInfo cv mI rP isK rules) =>
            if iotaNumArgs fa 0 = mI + 1 ∧ us.length = cv.levelParams.length then do
              let faArgs ← pure (getAppArgsArr fa)
              match ← (if at'.inLoops then ifHypsM (loopIotaI .verified (mkFEnv env) eager f d c us cv mI rP isK
                    rules fa (Expr.dropArgs (mI + 1 - rP) fa) (pushRange faArgs args (i + 1) args.size))
                  else pure none) with
              | some e'' => pure (.cont e'')
              | none =>
              match ← iotaAtI .verified (mkFEnv env) eager f at' d c us cv mI rP isK rules fa faArgs with
              | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
              | none => whnfAppI .verified (mkFEnv env) eager f d at' opn fa args (i + 1)
            else whnfAppI .verified (mkFEnv env) eager f d at' opn fa args (i + 1)
          | _ => whnfAppI .verified (mkFEnv env) eager f d at' opn fa args (i + 1)
        | _ => whnfAppI .verified (mkFEnv env) eager f d at' opn fa args (i + 1)) := by
      intro at'
      rw [whnfAppI.eq_def, dite_eq_left hlt]
      cases v with
      | lam ty b => exact absurd ⟨ty, b, rfl⟩ hl
      | _ => rfl
    have h : whnfAppI .verified (mkFEnv env) eager f d .loops opn v args i s = .ok (r, s') := by
      rw [whnfAppI.eq_def, dite_eq_left hlt]; exact h
    rw [hstep] at h ⊢
    replace h := run_pure_bind.mp h
    have hfa : SpecOK s.loops.specs (.app v args[i]) 0 := by
      have := SpecOK_mkAppN.mp he.ok
      exact ⟨hv.mono (Nat.zero_le _), this.2 _ (by rw [hdrop]; exact .head _)⟩
    have heq : mkAppN v (args.toList.drop i) = mkAppN (.app v args[i]) (args.toList.drop (i + 1)) := by
      rw [hdrop]; rfl
    rw [heq] at hh he ⊢
    -- one more argument
    have next : ∀ {s₁ : CState}, LStep .verified eager env s s₁ →
        whnfAppI .verified (mkFEnv env) eager f d .loops opn (.app v args[i]) args (i + 1) s₁ = .ok (r, s') →
        LRes .verified eager env AnyArgs (mkAppN (.app v args[i]) (args.toList.drop (i + 1))) (stepTerm r)
            s s' ∧ LStep .verified eager env s₁ s' ∧ (¬ Hot s' →
          whnfAppI .verified (mkFEnv env) eager f d .full opn (.app v args[i]) args (i + 1) s₁ =
            .ok (r, s')) := by
      intro s₁ hst h
      have hh₁ : InLoop s₁ (mkAppN (.app v args[i]) (args.toList.drop (i + 1))) := hh.imp hst.hot id
      obtain ⟨hr, hf⟩ := ihn (i + 1) _ (by omega) hst.ok hh₁ (hfa.grow hst.le) (he.grow hst.le) h
      refine ⟨.of (hst.trans hr.step) he.ok hr.memo.val ?_, hr.step, hf⟩
      have hle := hr.le' (he.ok.grow hst.le)
      rw [unspec_grow hst.le he.ok] at hle
      rcases hh with hh | ho
      · rwa [hst.nv hh] at hle
      · exact hle.nv_closed (he.closed hs.loops ho)
    cases hf : (Expr.app v args[i]).getAppFn with
    | const c us =>
      simp only [hf] at h
      cases hc : (mkFEnv env).find? c with
      | none =>
        simp only [hc] at h
        exact ⟨(next (.refl hs) h).1, fun hn => run_pure_bind.mpr (by
          simp only [hf, hc]; exact (next (.refl hs) h).2.2 hn)⟩
      | some ci =>
      cases ci with
      | recInfo cv mI rP isK rules =>
        simp only [hc] at h
        split at h
        · rename_i hcond
          obtain ⟨hnum, hus⟩ := hcond
          have hc' : env.find? c = some (.recInfo cv mI rP isK rules) := by rwa [mkFEnv_find?] at hc
          replace h := run_pure_bind.mp h
          have hAs : (getAppArgsArr (.app v args[i])).size = mI + 1 := by
            rw [getAppArgsArr_size, ← iotaNumArgs_eq_length]; exact hnum
          have hfaeq := mkAppN_const_getApp hf
          generalize hA : getAppArgsArr (.app v args[i]) = A at *
          have hP : (pushRange A args (i + 1) args.size).toList = A.toList ++ args.toList.drop (i + 1) := by
            rw [pushRange_toList, List.take_of_length_le (by simp)]
          have hAl : A.toList.length = mI + 1 := by simpa using hAs
          have hwhole : mkAppN (.const c us) (pushRange A args (i + 1) args.size).toList =
              mkAppN (.app v args[i]) (args.toList.drop (i + 1)) := by
            rw [hP, mkAppN_append, ← hfaeq]
          have hpre : (pushRange A args (i + 1) args.size).toList.take (mI + 1) =
              A.toList.take (mI + 1) := by
            rw [hP, List.take_append_of_le_length (by omega)]
          have hfa' : Expr.app v args[i] =
              mkAppN (.const c us) ((pushRange A args (i + 1) args.size).toList.take (mI + 1)) := by
            rw [hpre, List.take_of_length_le (by omega)]; exact hfaeq
          have hdn : dropArgs (mI + 1 - rP) (.app v args[i]) = mkAppN (.const c us) (A.toList.take rP) := by
            conv => lhs; rw [hfaeq, ← hAs]
            exact dropArgs_mkAppN ..
          rw [← hwhole] at hh he
          have hB := iotaBoth_run henv ih il hc' hus (pre := A)
            (args := pushRange A args (i + 1) args.size) (rest := args.toList.drop (i + 1))
            (pn := A.toList.take rP)
            (K := fun o => match o with
              | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
              | none => whnfAppI .verified (mkFEnv env) eager f d .loops opn (.app v args[i]) args (i + 1))
            (r := r) (s' := s')
            (fun hle => by rw [hP, List.take_append_of_le_length (by omega)]) hpre (by omega)
            (by rw [← Array.length_toList, hP, List.length_append]; omega)
            (by rw [hP, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl)
            hs hh (by rw [← hfaeq]; exact hh.imp id fun h => by rw [hwhole] at h; exact (isOpen_mkAppN h).1)
            he (by rw [← hfaeq]; rw [hwhole] at he; exact (he.mkAppN_inv hs.loops.fulls hfa).1)
            (by rw [← hfa', ← hfaeq, ← hdn]; exact h)
          rw [hwhole] at hB hh he
          rcases hB with hB | ⟨o, s₁, hK, hst, hx, hfull⟩
          · exact ⟨hB.res, fun hn => (hB.full hn).elim⟩
          rw [← hfaeq] at hfull
          cases o with
          | some x =>
            obtain ⟨rfl, rfl⟩ := run_pure.mp hK
            refine ⟨?_, fun hn => ?_⟩
            · show LRes _ _ _ _ _ (mkAppRange x args (i + 1) args.size) _ _
              rw [mkAppRange_size]; exact hx x rfl
            · refine run_pure_bind.mpr ?_
              simp only [hf, hc]
              rw [ite_eq_left ⟨hnum, hus⟩]
              refine run_pure_bind.mpr ?_
              rw [hA]
              exact run_bind.mpr ⟨none, s, rfl, run_bind.mpr ⟨some x, s₁, hfull hn, rfl⟩⟩
          | none =>
            obtain ⟨hr, hst', hfl⟩ := next hst hK
            refine ⟨hr, fun hn => ?_⟩
            refine run_pure_bind.mpr ?_
            simp only [hf, hc]
            rw [ite_eq_left ⟨hnum, hus⟩]
            refine run_pure_bind.mpr ?_
            rw [hA]
            exact run_bind.mpr ⟨none, s, rfl,
              run_bind.mpr ⟨none, s₁, hfull fun h => hn (hst'.hot h), hfl hn⟩⟩
        · rename_i hcond
          exact ⟨(next (.refl hs) h).1, fun hn => run_pure_bind.mpr (by
            simp only [hf, hc]; rw [ite_eq_right hcond]; exact (next (.refl hs) h).2.2 hn)⟩
      | _ =>
        simp only [hc] at h
        exact ⟨(next (.refl hs) h).1, fun hn => run_pure_bind.mpr (by
          simp only [hf, hc]; exact (next (.refl hs) h).2.2 hn)⟩
    | _ =>
      simp only [hf] at h
      exact ⟨(next (.refl hs) h).1, fun hn => run_pure_bind.mpr (by
        simp only [hf]; exact (next (.refl hs) h).2.2 hn)⟩

end ConLeche.Cached
