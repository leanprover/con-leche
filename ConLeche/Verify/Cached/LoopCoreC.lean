module

public import ConLeche.Verify.Cached.LoopRuleC
import ConLeche.Verify.Cached.Admissible
import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.Cached.LoopNatC
import ConLeche.Verify.Cached.LoopIotaC
import Std.Data.HashMap.Lemmas
import ConLeche.Verify.EnvBound
import ConLeche.Verify.Deep
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.InferLemmas

public section

/-!
# `whnfCore` inside `whnf`'s loop

Every step and the loop itself answer a term that reduces as what they were asked (`LRes`), and do
what they do outside the loops where no recursor is specialised at the end.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche Expr Std.WP
open scoped Lean.Order
open Lean.Order (admissible_pi admissible_pi_apply)

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat} {r₀ : CoreFnsC}

/-! ## The relation, along a chain -/

/-- The terms the loops run on: any, once a recursor is specialised, closed ones before. -/
@[expose] def InLoop (s : CState) (e : Expr) : Prop := HasSpecs s ∨ isOpen e = false

theorem LRes.of {A : Nat → Prop} {e v : Expr} {s s' : CState} (hst : LStep (.verified lim) eager env s s')
    (he : SpecOK s.loops.specs e 0) (hv : SpecOK s'.loops.specs v 0)
    (hle : OpenLe (.verified lim) eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v))
    (hm : MarkHead s'.loops.specs v → v = e ∨
      OpenProg (.verified lim) eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v)) :
    LRes (.verified lim) eager env A e v s s' :=
  ⟨hst, he.grow hst.le, hv, by rw [unspec_grow hst.le he]; exact hle, by rw [unspec_grow hst.le he]; exact hm⟩

theorem LRes.mark {A : Nat → Prop} {e v : Expr} {s s' : CState} (h : LRes (.verified lim) eager env A e v s s')
    (he : SpecOK s.loops.specs e 0) (hm : MarkHead s'.loops.specs v) : v = e ∨
      OpenProg (.verified lim) eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v) := by
  have := h.memo.mark hm; rwa [unspec_grow h.step.le he] at this

theorem LRes.le' {A : Nat → Prop} {e v : Expr} {s s' : CState} (h : LRes (.verified lim) eager env A e v s s')
    (he : SpecOK s.loops.specs e 0) :
    OpenLe (.verified lim) eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v) := by
  have := h.memo.le; rwa [unspec_grow h.step.le he] at this

theorem ContOK.prog {e r : Expr} {s s' : CState} (h : ContOK lim eager env e (some r) s s')
    (he : SpecOK s.loops.specs e 0) : LProg (.verified lim) eager env e r s s' :=
  .of h.1 he (h.2 r rfl).1 (h.2 r rfl).2.prog

theorem ContOK.res {e r : Expr} {s s' : CState} (h : ContOK lim eager env e (some r) s s')
    (he : SpecOK s.loops.specs e 0) : LRes (.verified lim) eager env AnyArgs e r s s' := (h.prog he).res

theorem LRes.inLoop {A : Nat → Prop} {e v : Expr} {s s' : CState}
    (h : LRes (.verified lim) eager env A e v s s') (hs : CSOK (.verified lim) eager env s)
    (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) : InLoop s' v := by
  rcases hh with hh | ho
  · exact .inl (h.step.hasSpecs hh)
  · refine .inr (isOpen_false.mpr (bounded_of_unspec h.step.ok.loops.fulls h.memo.val ?_))
    exact (h.le' he).bd 0 (unspec_bounded hs.loops.outs he (isOpen_false.mp ho))

theorem LRes.trans {A : Nat → Prop} {e e' v : Expr} {s s₁ s' : CState}
    (h₁ : LRes (.verified lim) eager env A e e' s s₁) (h₂ : LRes (.verified lim) eager env A e' v s₁ s')
    (hs : CSOK (.verified lim) eager env s) (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) :
    LRes (.verified lim) eager env A e v s s' := by
  have nv : ∀ {R : Nat → Expr → Expr → Prop} {q : Expr},
      OpenRel R (.verified lim) eager env s₁.loops.natVar A (unspec s₁.loops.specs e') q →
      OpenRel R (.verified lim) eager env s.loops.natVar A (unspec s₁.loops.specs e') q := fun h => by
    rcases hh with hh | ho
    · rwa [h₁.step.nv hh] at h
    · exact h.nv_closed ((h₁.le' he).bd 0 (unspec_bounded hs.loops.outs he (isOpen_false.mp ho)))
  refine .of (h₁.step.trans h₂.step) he h₂.memo.val ((h₁.le' he).trans (nv (h₂.le' h₁.memo.val))) fun hm => ?_
  rcases h₂.mark h₁.memo.val hm with rfl | hp
  · rw [unspec_grow h₂.step.le h₁.memo.val]
    exact h₁.mark he (hm.of_grow h₂.step.le h₁.memo.val)
  · exact .inr ((h₁.le' he).trans_prog (nv hp))

theorem LRes.trans_prog {e e' v : Expr} {s s₁ s' : CState}
    (h₁ : LRes (.verified lim) eager env AnyArgs e e' s s₁) (h₂ : LProg (.verified lim) eager env e' v s₁ s')
    (hs : CSOK (.verified lim) eager env s) (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) :
    LProg (.verified lim) eager env e v s s' := by
  refine ⟨h₁.trans h₂.res hs he hh, (h₁.le' he).trans_prog ?_⟩
  have h := h₂.prog
  rcases hh with hh | ho
  · rwa [h₁.step.nv hh] at h
  · exact h.nv_closed ((h₁.le' he).bd 0 (unspec_bounded hs.loops.outs he (isOpen_false.mp ho)))

/-- A step, applied to further arguments. -/
theorem LProg.app {e v : Expr} {s s' : CState} (h : LProg (.verified lim) eager env e v s s')
    (he : SpecOK s.loops.specs e 0) {as : List Expr} (has : ∀ a ∈ as, SpecOK s.loops.specs a 0) :
    LProg (.verified lim) eager env (mkAppN e as) (mkAppN v as) s s' := by
  refine .of h.res.step (SpecOK_mkAppN.mpr ⟨he.mono (Nat.zero_le _), has⟩)
    (SpecOK_mkAppN.mpr ⟨h.res.memo.val.mono (Nat.zero_le _), fun a ha => (has a ha).grow h.res.step.le⟩) ?_
  rw [unspec_mkAppN he, unspec_mkAppN h.res.memo.val, unspec_map_grow h.res.step.le has]
  exact h.prog.app fun _ _ => trivial

theorem LRes.app {e v : Expr} {s s' : CState} (h : LRes (.verified lim) eager env AnyArgs e v s s')
    (he : SpecOK s.loops.specs e 0) {as : List Expr} (has : ∀ a ∈ as, SpecOK s.loops.specs a 0) :
    LRes (.verified lim) eager env AnyArgs (mkAppN e as) (mkAppN v as) s s' := by
  have hu : unspec s'.loops.specs (mkAppN v as) =
      mkAppN (unspec s'.loops.specs v) (as.map (unspec s.loops.specs)) := by
    rw [unspec_mkAppN h.memo.val, unspec_map_grow h.step.le has]
  refine .of h.step (SpecOK_mkAppN.mpr ⟨he.mono (Nat.zero_le _), has⟩)
    (SpecOK_mkAppN.mpr ⟨h.memo.val.mono (Nat.zero_le _), fun a ha => (has a ha).grow h.step.le⟩) ?_ fun hm => ?_
  · rw [unspec_mkAppN he, hu]
    exact (h.le' he).app fun _ _ => trivial
  · rw [unspec_mkAppN he, hu]
    exact (h.mark he (MarkHead.mkAppN.mp hm)).imp (by rintro rfl; rfl) (·.app fun _ _ => trivial)

theorem LTm.mkAppN_inv {e : Expr} {as : List Expr} (he : SpecOK S e 0)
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

/-- Unfolding keeps leading λs. -/
theorem _root_.ConLeche.HasLams.unspec : ∀ {k : Nat} {t : Expr}, HasLams k t →
    HasLams k (unspec S t) ∧ (Cached.unspec S t).lamBody k = Cached.unspec S (t.lamBody k)
  | 0, t, _ => by
    have h0 : ∀ e : Expr, e.lamBody 0 = e := fun e => by cases e <;> rfl
    exact ⟨trivial, by rw [h0, h0]⟩
  | k + 1, .lam ty b, h => HasLams.unspec (k := k) (t := b) h

theorem _root_.ConLeche.HasLams.specOK : ∀ {k : Nat} {t : Expr}, HasLams k t → SpecOK S t 0 → SpecOK S (t.lamBody k) 0
  | 0, t, _, h => by
    have h0 : t.lamBody 0 = t := by cases t <;> rfl
    rwa [h0]
  | k + 1, .lam ty b, h, ht => HasLams.specOK (k := k) (t := b) h ht.2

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
    betaPeelI d opn t i₀ args i s = .ok (r, s') →
    s = s' ∧ ∃ k, HasLams k t ∧ i + k ≤ args.size ∧
      r = .cont (mkAppN ((t.lamBody k).instantiateLift ((args.toList.take (i + k)).drop i₀).reverse)
        (args.toList.drop (i + k))) := by
  have h0 : ∀ e : Expr, e.lamBody 0 = e := fun e => by cases e <;> rfl
  intro n
  induction n with
  | zero =>
    intro i t r s s' hn h₀ hi h
    rw [betaPeelI.eq_def, dite_eq_right (by omega)] at h
    replace h := run_pure_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨rfl, 0, trivial, by omega, ?_⟩
    rw [h0, Nat.add_zero, List.drop_of_length_le (l := args.toList) (by simp; omega), instRevRangeAt_eq' hcl]
    rfl
  | succ n ih =>
    intro i t r s s' hn h₀ hi h
    have hlt : i < args.size := by omega
    rw [betaPeelI.eq_def, dite_eq_left hlt] at h
    have hstop : (do
          let e' ← pure (instRevRangeAt opn t args i₀ i)
          pure (.cont (mkAppRange e' args i args.size)) : CheckCM WhnfStep) s = .ok (r, s') →
        s = s' ∧ ∃ k, HasLams k t ∧ i + k ≤ args.size ∧
          r = .cont (mkAppN ((t.lamBody k).instantiateLift ((args.toList.take (i + k)).drop i₀).reverse)
            (args.toList.drop (i + k))) := by
      intro h
      replace h := run_pure_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      refine ⟨rfl, 0, trivial, by omega, ?_⟩
      rw [h0, Nat.add_zero, instRevRangeAt_eq' hcl, mkAppRange_size]
    cases t with
    | lam ty b =>
      obtain ⟨rfl, k, hk, hle, rfl⟩ := ih (i + 1) b (by omega) (by omega) (by omega) h
      refine ⟨rfl, k + 1, hk, by omega, ?_⟩
      rw [show i + (k + 1) = i + 1 + k by omega]; rfl
    | _ => exact hstop h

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

theorem unspec_cold {s : CState} (h : ¬ HasSpecs s) (e : Expr) : unspec s.loops.specs e = e := by
  rw [Classical.not_not.mp h]; exact unspecL_empty e []

theorem LStep.of_cold {s s' : CState} (h : ¬ HasSpecs s) (hs' : CSOK (.verified lim) eager env s') :
    LStep (.verified lim) eager env s s' :=
  ⟨hs', fun j sr hj => by rw [Classical.not_not.mp h] at hj; exact (nomatch hj), fun hh => absurd hh h⟩

/-! ## Steps -/

/-- The term of a step. -/
@[expose] def stepTerm : WhnfStep → Expr
  | .done v => v
  | .cont e => e

theorem ifHyps_run {α : Type} {x : Unit → CheckCM (Option α)} {o : Option α} {s s' : CState}
    (h : ifHypsM x s = .ok (o, s')) : (o = none ∧ s = s') ∨ x () s = .ok (o, s') := by
  unfold ifHypsM at h
  replace h := run_get_bind.mp h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .inl ⟨rfl, rfl⟩
  · exact .inr h

theorem hasSpecsAtM_loops {s s' : CState} {b : Bool} (h : hasSpecsAtM .loops s = .ok (b, s')) :
    s = s' ∧ (b = true ↔ HasSpecs s) := by
  obtain ⟨rfl, rfl⟩ := run_hasSpecs.mp h
  refine ⟨rfl, ?_⟩
  simp only [Bool.not_eq_true', Array.isEmpty_eq_false_iff]; exact Iff.rfl

/-- What an attempt at an ι step answers for the redex `e`, and outside the loops where it leaves no
recursor specialised. -/
structure TryOK (lim : Nat) (eager : Bool) (env : Env) (e : Expr) (o : Option Expr) (full : Prop) (s s' : CState) :
    Prop where
  step : LStep (.verified lim) eager env s s'
  res : ∀ r, o = some r → LProg (.verified lim) eager env e r s s'
  full : ¬ HasSpecs s' → full

/-- The ι step at the redex `e₀ = c.{us} args[:mI + 1]`. -/
theorem iotaAt_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hus : us.length = cv.levelParams.length)
    {args : Array Expr} (hk : mI + 1 ≤ args.size) {o : Option Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : InLoop s (mkAppN (.const c us) args.toList))
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (h : iotaAtI .verified (mkFEnv env) r₀ .loops d c us cv mI rP isK rules
      (mkAppN (.const c us) args.toList) args s = .ok (o, s')) :
    TryOK lim eager env (mkAppN (.const c us) (args.toList.take (mI + 1))) o
      (iotaAtI .verified (mkFEnv env) r₀ .full d c us cv mI rP isK rules
        (mkAppN (.const c us) args.toList) args s = .ok (o, s')) s s' := by
  rw [iotaAtI.eq_def] at h
  obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
  split at h
  · rename_i hbt
    have hh := hb.mp hbt
    obtain ⟨hst, hr⟩ := iotaInLoop_run henv ih il hc hus hk hs hh he h
    exact ⟨hst, hr, fun hn => absurd (hst.hasSpecs hh) hn⟩
  · rename_i hbf
    have hnh : ¬ HasSpecs s := fun h => hbf (hb.mpr h)
    have ho : isOpen (mkAppN (.const c us) args.toList) = false := hh.resolve_left hnh
    obtain ⟨-, hargs⟩ := he.mkAppN_inv (e := .const c us) trivial
    obtain ⟨hs', hi, hw⟩ := run_sound (iotaRecC_spec ih henv hs hc hus hk
      (fun a ha => by have := (hargs a ha).ws; rwa [unspec_cold hnh] at this) rfl) h
    have hst := LStep.of_cold hnh hs'
    refine ⟨hst, ?_, fun _ => ?_⟩
    · rintro r rfl
      have hw : WScoped d r := hw
      have ho₀ := (isOpen_mkAppN ho).2
      refine LProg.of hst (SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (hargs a (List.mem_of_mem_take ha)).ok⟩)
        (SpecOK_WScoped hw 0) ?_
      rw [unspec_WScoped hw, unspec_cold hnh]
      refine (OpenStep.of_iotaRec henv (bounded_mkAppN_iff.mpr ⟨rfl, fun a ha =>
        isOpen_false.mp (ho₀ a (List.mem_of_mem_take ha))⟩) (WScoped_mkAppN_iff.mpr
          ⟨by simp [WScoped], fun a ha => ?_⟩) hi).prog
      have := (hargs a (List.mem_of_mem_take ha)).ws
      rwa [unspec_cold hnh] at this
    · rw [iotaAtI.eq_def]; exact h

/-- What a step of the loop answers for `e`, and outside the loops where it leaves no recursor
specialised.  A term to go on with is further on; or (`fold`) it is the same term, written with a
specialised recursor for a projection, and smaller. -/
structure StepOK (lim : Nat) (eager : Bool) (env : Env) (fold : Prop) (e : Expr) (r : WhnfStep) (full : Prop)
    (s s' : CState) : Prop where
  res : LRes (.verified lim) eager env AnyArgs e (stepTerm r) s s'
  prog : ∀ e', r = .cont e' → LProg (.verified lim) eager env e e' s s' ∨
    fold ∧ unspec s'.loops.specs e' = unspec s.loops.specs e ∧ headSize e' < headSize e
  full : ¬ HasSpecs s' → full

/-- A step from a later state. -/
theorem LRes.wait {A : Nat → Prop} {e : Expr} {s s₁ : CState} (hst : LStep (.verified lim) eager env s s₁)
    (he : SpecOK s.loops.specs e 0) : LRes (.verified lim) eager env A e e s s₁ :=
  .of hst he (he.grow hst.le) (by rw [unspec_grow hst.le he]; exact .refl _) fun _ => .inl rfl

/-- A step from what `whnfCore` answers at the head. -/
theorem StepOK.trans {e e' : Expr} {r : WhnfStep} {s s₁ s' : CState} {full full' fold : Prop}
    (h₁ : LRes (.verified lim) eager env AnyArgs e e' s s₁) (h : StepOK lim eager env False e' r full s₁ s')
    (hs : CSOK (.verified lim) eager env s) (he : SpecOK s.loops.specs e 0) (hh : InLoop s e)
    (hf : ¬ HasSpecs s' → full') : StepOK lim eager env fold e r full' s s' :=
  ⟨h₁.trans h.res hs he hh, fun e' hr => .inl
    (h₁.trans_prog ((h.prog e' hr).resolve_right fun h => h.1) hs he hh), hf⟩

theorem StepOK.after {e : Expr} {r : WhnfStep} {s s₁ s' : CState} {full full' : Prop}
    (h : StepOK lim eager env False e r full s₁ s') (hst : LStep (.verified lim) eager env s s₁)
    (hs : CSOK (.verified lim) eager env s) (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) (hf : full') :
    StepOK lim eager env False e r full' s s' := h.trans (.wait hst he) hs he hh fun _ => hf

/-- The two attempts at the ι step of the redex at the front of the spine `c.{us} args`: the loop's
own, then the recursor's. -/
theorem iotaBoth_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hus : us.length = cv.levelParams.length)
    {pre args : Array Expr} {rest pn : List Expr} (hpn : rP ≤ mI → pn = args.toList.take rP) (hpre : args.toList.take (mI + 1) = pre.toList.take (mI + 1))
    (hk : mI + 1 ≤ pre.size) (hk' : mI + 1 ≤ args.size)
    (hrest : args.toList.drop (mI + 1) = rest) {K : Option Expr → CheckCM WhnfStep}
    {r : WhnfStep} {s s' : CState} (hs : CSOK (.verified lim) eager env s)
    (hh : InLoop s (mkAppN (.const c us) args.toList))
    (hh' : InLoop s (mkAppN (.const c us) pre.toList) )
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (he' : LTm s.loops.specs d (mkAppN (.const c us) pre.toList))
    (h : (do
        match ← ifHypsM (fun _ => loopIotaI .verified (mkFEnv env) r₀ d c us cv mI rP isK rules
          (mkAppN (.const c us) (args.toList.take (mI + 1))) (mkAppN (.const c us) pn)
          args) with
        | some e'' => (pure (.cont e'') : CheckCM WhnfStep)
        | none =>
          let o ← iotaAtI .verified (mkFEnv env) r₀ .loops d c us cv mI rP isK rules
            (mkAppN (.const c us) pre.toList) pre
          K o) s = .ok (r, s')) :
    StepOK lim eager env False (mkAppN (.const c us) args.toList) r False s s' ∨
      ∃ o s₁, K o s₁ = .ok (r, s') ∧ LStep (.verified lim) eager env s s₁ ∧
        (∀ x, o = some x → LProg (.verified lim) eager env (mkAppN (.const c us) args.toList)
          (mkAppN x rest) s s₁) ∧
        (¬ HasSpecs s₁ → iotaAtI .verified (mkFEnv env) r₀ .full d c us cv mI rP isK rules
          (mkAppN (.const c us) pre.toList) pre s = .ok (o, s₁)) := by
  obtain ⟨o₁, s₁, h₁, h⟩ := run_bind.mp h
  have key : ContOK lim eager env (mkAppN (.const c us) args.toList) o₁ s s₁ ∧
      (¬ HasSpecs s₁ → o₁ = none ∧ s = s₁) := by
    rcases ifHyps_run h₁ with ⟨rfl, rfl⟩ | h₁
    · exact ⟨.none (.refl hs), fun _ => ⟨rfl, rfl⟩⟩
    · exact loopIota_run henv ih il hc hk' hs hh he hpn h₁
  obtain ⟨hC, hcold⟩ := key
  cases o₁ with
  | some e'' =>
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact .inl ⟨hC.res he.ok, fun _ h => by cases h; exact .inl (hC.prog he.ok), fun hn => nomatch (hcold hn).1⟩
  | none =>
    right
    obtain ⟨o, s₂, h₂, h⟩ := run_bind.mp h
    have hst := hC.1
    have hh₁ : InLoop s₁ (mkAppN (.const c us) pre.toList) := by
      rcases hh' with hh' | ho
      · exact .inl (hst.hasSpecs hh')
      · exact .inr ho
    have hT := iotaAt_run henv ih il hc hus hk hst.ok hh₁ (he'.grow hst.le) h₂
    refine ⟨o, s₂, h, hst.trans hT.step, fun x hx => ?_, fun hn => ?_⟩
    · have hsplit : mkAppN (.const c us) args.toList =
          mkAppN (mkAppN (.const c us) (pre.toList.take (mI + 1))) rest := by
        rw [← mkAppN_append, ← hpre, ← hrest, List.take_append_drop]
      have hargs := (he.mkAppN_inv (e := .const c us) trivial).2
      have hok₀ : SpecOK s.loops.specs (mkAppN (.const c us) (pre.toList.take (mI + 1))) 0 := by
        rw [← hpre]
        exact SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (hargs a (List.mem_of_mem_take ha)).ok⟩
      have hokr : ∀ a ∈ rest, SpecOK s.loops.specs a 0 := fun a ha => by
        rw [← hrest] at ha; exact (hargs a (List.mem_of_mem_drop ha)).ok
      rw [hsplit]
      refine LProg.app ?_ hok₀ hokr
      have hr := hT.res x hx
      refine .of (hst.trans hT.step) hok₀ hr.res.memo.val ?_
      have hle := hr.prog
      rw [unspec_grow hst.le hok₀] at hle
      rcases hh' with hh' | ho
      · rwa [hst.nv hh'] at hle
      · refine hle.nv_closed (unspec_bounded hs.loops.outs hok₀ ?_)
        exact bounded_mkAppN_iff.mpr ⟨rfl, fun a ha =>
          isOpen_false.mp ((isOpen_mkAppN ho).2 a (List.mem_of_mem_take ha))⟩
    · obtain ⟨-, rfl⟩ := hcold fun h => hn (hT.step.hasSpecs h)
      exact hT.full hn

theorem mkAppN_const_getApp {e : Expr} {c : Name} {us : List Level} (hf : e.getAppFn = .const c us) :
    e = mkAppN (.const c us) (getAppArgsArr e).toList := by
  rw [getAppArgsArr_toList, ← hf, mkAppN_getApp]

theorem StepOK.done {e : Expr} {s : CState} {full : Prop} (hs : CSOK (.verified lim) eager env s)
    (he : SpecOK s.loops.specs e 0) (hf : full) {fold : Prop} : StepOK lim eager env fold e (.done e) full s s :=
  ⟨.refl hs he, (fun _ h => nomatch h), fun _ => hf⟩

/-- **The argument loop.** -/
theorem whnfApp_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {opn : Bool} {args : Array Expr} (hcl : opn = false → ∀ a ∈ args.toList, a.looseBVarsBounded 0 = true) :
    ∀ (n i : Nat) (v : Expr) {r : WhnfStep} {s s' : CState}, args.size - i = n →
    CSOK (.verified lim) eager env s → InLoop s (mkAppN v (args.toList.drop i)) → SpecOK s.loops.specs v 0 →
    LTm s.loops.specs d (mkAppN v (args.toList.drop i)) →
    whnfAppI .verified (mkFEnv env) r₀ d .loops opn v args i s = .ok (r, s') →
    StepOK lim eager env False (mkAppN v (args.toList.drop i)) r
      (whnfAppI .verified (mkFEnv env) r₀ d .full opn v args i s = .ok (r, s')) s s' := by
  intro n
  induction n with
  | zero =>
    intro i v r s s' hn hs hh hv he h
    have hdrop : args.toList.drop i = [] := List.drop_of_length_le (by simp; omega)
    rw [whnfAppI.eq_def, dite_eq_right (by omega)] at h
    have hf : whnfAppI .verified (mkFEnv env) r₀ d .full opn v args i s = .ok (r, s') := by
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
      obtain ⟨rfl, k, hk, hle, hr⟩ := betaPeel_run hcl _ (i + 1) b rfl (by omega) (by omega) h
      have hargs := (he.mkAppN_inv hv).2
      have hl : HasLams (k + 1) (Expr.lam ty b) := hk
      have hlen : k + 1 ≤ (args.toList.drop i).length := by rw [List.length_drop, Array.length_toList]; omega
      have hr : stepTerm r = mkAppN (((Expr.lam ty b).lamBody (k + 1)).instantiateLift
          ((args.toList.drop i).take (k + 1)).reverse) ((args.toList.drop i).drop (k + 1)) := by
        rw [hr, List.drop_drop, List.take_drop, show i + (k + 1) = i + 1 + k by omega]; rfl
      have hvals : ∀ a ∈ ((args.toList.drop i).take (k + 1)).reverse, SpecOK s.loops.specs a 0 := fun a ha =>
        (hargs a (List.mem_of_mem_take (List.mem_reverse.mp ha))).ok
      have hb := SpecOK.instantiateLift hvals 0 (hl.specOK hv)
      have hP : LProg (.verified lim) eager env (mkAppN (.lam ty b) (args.toList.drop i)) (stepTerm r) s s := by
        refine .of (.refl hs) he.ok (by rw [hr]; exact SpecOK_mkAppN.mpr ⟨hb.mono (Nat.zero_le _), fun a ha =>
          (hargs a (List.mem_of_mem_drop ha)).ok⟩) ?_
        rw [hr, unspec_mkAppN hb, unspec_instantiateLift hs.loops.outs hvals 0 (hl.specOK hv), unspec_mkAppN hv,
          ← hl.unspec.2, List.map_reverse]
        simp only [List.map_take, List.map_drop]
        exact .beta hl.unspec.1 (by simpa using hlen)
      refine ⟨hP.res, fun _ h => by subst h; exact .inl hP, fun _ => ?_⟩
      · rw [whnfAppI.eq_def, dite_eq_left hlt]; exact h
    have hstep : ∀ at', whnfAppI .verified (mkFEnv env) r₀ d at' opn v args i = (do
        let fa ← pure (Expr.app v args[i])
        match Expr.getAppFn fa with
        | .const c us =>
          match (mkFEnv env).find? c with
          | some (.recInfo cv mI rP isK rules) =>
            if iotaNumArgs fa 0 = mI + 1 ∧ us.length = cv.levelParams.length then do
              let faArgs ← pure (getAppArgsArr fa)
              match ← (if at'.inLoops then ifHypsM (fun _ => loopIotaI .verified (mkFEnv env) r₀ d c us cv mI rP isK
                    rules fa (Expr.dropArgs (mI + 1 - rP) fa) (pushRange faArgs args (i + 1) args.size))
                  else pure none) with
              | some e'' => pure (.cont e'')
              | none =>
              match ← iotaAtI .verified (mkFEnv env) r₀ at' d c us cv mI rP isK rules fa faArgs with
              | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
              | none => whnfAppI .verified (mkFEnv env) r₀ d at' opn fa args (i + 1)
            else whnfAppI .verified (mkFEnv env) r₀ d at' opn fa args (i + 1)
          | _ => whnfAppI .verified (mkFEnv env) r₀ d at' opn fa args (i + 1)
        | _ => whnfAppI .verified (mkFEnv env) r₀ d at' opn fa args (i + 1)) := by
      intro at'
      rw [whnfAppI.eq_def, dite_eq_left hlt]
      cases v with
      | lam ty b => exact absurd ⟨ty, b, rfl⟩ hl
      | _ => rfl
    have h : whnfAppI .verified (mkFEnv env) r₀ d .loops opn v args i s = .ok (r, s') := by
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
    have next : ∀ {s₁ : CState}, LStep (.verified lim) eager env s s₁ →
        whnfAppI .verified (mkFEnv env) r₀ d .loops opn (.app v args[i]) args (i + 1) s₁ = .ok (r, s') →
        StepOK lim eager env False (mkAppN (.app v args[i]) (args.toList.drop (i + 1))) r True s s' ∧
          LStep (.verified lim) eager env s₁ s' ∧ (¬ HasSpecs s' →
          whnfAppI .verified (mkFEnv env) r₀ d .full opn (.app v args[i]) args (i + 1) s₁ =
            .ok (r, s')) := by
      intro s₁ hst h
      have hh₁ : InLoop s₁ (mkAppN (.app v args[i]) (args.toList.drop (i + 1))) := hh.imp hst.hasSpecs id
      have hr := ihn (i + 1) _ (by omega) hst.ok hh₁ (hfa.grow hst.le) (he.grow hst.le) h
      exact ⟨hr.after hst hs he.ok hh trivial, hr.res.step, hr.full⟩
    cases hf : (Expr.app v args[i]).getAppFn with
    | const c us =>
      simp only [hf] at h
      cases hc : (mkFEnv env).find? c with
      | none =>
        simp only [hc] at h
        exact ⟨(next (.refl hs) h).1.res, (next (.refl hs) h).1.prog, fun hn => run_pure_bind.mpr (by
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
              | none => whnfAppI .verified (mkFEnv env) r₀ d .loops opn (.app v args[i]) args (i + 1))
            (r := r) (s' := s')
            (fun hle => by rw [hP, List.take_append_of_le_length (by omega)]) hpre (by omega)
            (by rw [← Array.length_toList, hP, List.length_append]; omega)
            (by rw [hP, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl)
            hs hh (by rw [← hfaeq]; exact hh.imp id fun h => by rw [hwhole] at h; exact (isOpen_mkAppN h).1)
            he (by rw [← hfaeq]; rw [hwhole] at he; exact (he.mkAppN_inv hfa).1)
            (by rw [← hfa', ← hfaeq, ← hdn]; exact h)
          rw [hwhole] at hB hh he
          rcases hB with hB | ⟨o, s₁, hK, hst, hx, hfull⟩
          · exact ⟨hB.res, hB.prog, fun hn => (hB.full hn).elim⟩
          rw [← hfaeq] at hfull
          cases o with
          | some x =>
            obtain ⟨rfl, rfl⟩ := run_pure.mp hK
            have hP : LProg (.verified lim) eager env (mkAppN (.app v args[i]) (args.toList.drop (i + 1)))
                (mkAppRange x args (i + 1) args.size) s s₁ := by rw [mkAppRange_size]; exact hx x rfl
            refine ⟨hP.res, fun _ h => by cases h; exact .inl hP, fun hn => ?_⟩
            · refine run_pure_bind.mpr ?_
              simp only [hf, hc]
              rw [ite_eq_left ⟨hnum, hus⟩]
              refine run_pure_bind.mpr ?_
              rw [hA]
              exact run_bind.mpr ⟨none, s, rfl, run_bind.mpr ⟨some x, s₁, hfull hn, rfl⟩⟩
          | none =>
            obtain ⟨hr, hst', hfl⟩ := next hst hK
            refine ⟨hr.res, hr.prog, fun hn => ?_⟩
            refine run_pure_bind.mpr ?_
            simp only [hf, hc]
            rw [ite_eq_left ⟨hnum, hus⟩]
            refine run_pure_bind.mpr ?_
            rw [hA]
            exact run_bind.mpr ⟨none, s, rfl,
              run_bind.mpr ⟨none, s₁, hfull fun h => hn (hst'.hasSpecs h), hfl hn⟩⟩
        · rename_i hcond
          exact ⟨(next (.refl hs) h).1.res, (next (.refl hs) h).1.prog, fun hn => run_pure_bind.mpr (by
            simp only [hf, hc]; rw [ite_eq_right hcond]; exact (next (.refl hs) h).2.2 hn)⟩
      | _ =>
        simp only [hc] at h
        exact ⟨(next (.refl hs) h).1.res, (next (.refl hs) h).1.prog, fun hn => run_pure_bind.mpr (by
          simp only [hf, hc]; exact (next (.refl hs) h).2.2 hn)⟩
    | _ =>
      simp only [hf] at h
      exact ⟨(next (.refl hs) h).1.res, (next (.refl hs) h).1.prog, fun hn => run_pure_bind.mpr (by
        simp only [hf]; exact (next (.refl hs) h).2.2 hn)⟩

/-! ## The spine, stuck but for ι -/

/-- A step of the pure `whnfCore` outside the loops, of a closed term. -/
theorem LProg.of_head_cold {e v : Expr} {s s' : CState} (hn : ¬ HasSpecs s)
    (hs' : CSOK (.verified lim) eager env s') (he : LTm s.loops.specs d e) (ho : isOpen e = false)
    (hw : WScoped d v) (hb : v.looseBVarsBounded 0 = true) (hws : ∀ d, WScoped d e → WScoped d v)
    (h : ∀ d, WScoped d e → HeadRed (.verified lim) eager env d e v) :
    LProg (.verified lim) eager env e v s s' := by
  refine .of (.of_cold hn hs') he.ok (SpecOK_WScoped hw 0) ?_
  rw [unspec_cold hn, unspec_WScoped hw]
  exact (OpenStep.of_head_at (isOpen_false.mp ho) hb hws h).prog

/-- **Keeping the reduced major premise**, `U as` being the spine `h as` unfolded. -/
theorem keepMajor_run (il : LSim lim eager env r₀) {isK : Bool} {rules : List RecRule} {pos : Nat}
    {h e r : Expr} {args : Array Expr} {U : List Expr → Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e) (he : SpecOK s.loops.specs e 0)
    (heq : e = mkAppN h args.toList) (hnm : ¬ MarkHead s.loops.specs e) (hargs : ∀ a ∈ args.toList, LTm s.loops.specs d a)
    (hU : ∀ {s₁ : CState}, LStep (.verified lim) eager env s s₁ → ∀ as : List Expr,
      unspec s₁.loops.specs (mkAppN h as) = U (as.map (unspec s₁.loops.specs)))
    (hle : isK = false → majorFirst env rules = true → LoopEnv env → ∀ {l r : List Expr} {m w : Expr},
      l.length = pos → OpenLe (.verified lim) eager env s.loops.natVar (· = 0) m w →
        OpenLe (.verified lim) eager env s.loops.natVar AnyArgs (U (l ++ m :: r)) (U (l ++ w :: r)))
    (hr : keepMajorI (mkFEnv env) r₀ d isK rules pos h args e s = .ok (r, s')) :
    LRes (.verified lim) eager env AnyArgs e r s s' ∧ (isOpen e = false → r = e ∧ s' = s) := by
  rw [keepMajorI.eq_def] at hr
  dsimp only at hr
  split at hr
  rotate_left
  · obtain ⟨rfl, rfl⟩ := run_pure.mp hr; exact ⟨.refl hs he, fun _ => ⟨rfl, rfl⟩⟩
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', headNormalisedFirst_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpos, ho⟩, hk⟩, -⟩, hf⟩ := hc
  have hposl : pos < args.toList.length := by simpa using hpos
  have hmq : spineArg args pos = args.toList[pos] := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos]; simp
  have hm : spineArg args pos ∈ args.toList := by rw [hmq]; exact List.getElem_mem _
  have hoe : isOpen e = true := by
    cases h : isOpen e with
    | true => rfl
    | false =>
      have := (isOpen_mkAppN (heq ▸ h)).2 _ hm
      rw [this] at ho; exact nomatch ho
  have hspd : HasSpecs s := hh.resolve_right fun h => by rw [hoe] at h; exact nomatch h
  obtain ⟨w, s₁, h₁, hr⟩ := run_bind.mp hr
  obtain ⟨rfl, rfl⟩ := run_pure.mp hr
  have hw := (il.inn hs hspd (hargs _ hm) h₁).1
  refine ⟨?_, fun h => by rw [hoe] at h; exact nomatch h⟩
  split
  · rw [ite_eq_left rfl]; exact .wait hw.step he
  rw [ite_eq_right (by decide)]
  have hsplit : args.toList = args.toList.take pos ++ spineArg args pos :: args.toList.drop (pos + 1) := by
    rw [hmq, ← List.drop_eq_getElem_cons hposl, List.take_append_drop]
  have hset : (args.set! pos w).toList = args.toList.take pos ++ w :: args.toList.drop (pos + 1) := by
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop,
      ite_eq_left hposl]
  have hsz : args.size = (args.set! pos w).size := by simp [Array.set!_eq_setIfInBounds]
  rw [hsz, mkAppRange_size, List.drop_zero, hset]
  have hl : ∀ a ∈ args.toList.take pos, SpecOK s.loops.specs a 0 := fun a ha => (hargs a (List.mem_of_mem_take ha)).ok
  have hrt : ∀ a ∈ args.toList.drop (pos + 1), SpecOK s.loops.specs a 0 := fun a ha =>
    (hargs a (List.mem_of_mem_drop ha)).ok
  have hh₀ : SpecOK s.loops.specs h (args.toList.length + 0) := (SpecOK_mkAppN.mp (heq ▸ he)).1
  refine .of hw.step he (SpecOK_mkAppN.mpr ⟨?_, fun a ha => ?_⟩) ?_ fun hm => absurd ?_ hnm
  · have : (args.toList.take pos ++ w :: args.toList.drop (pos + 1)).length = args.toList.length := by
      rw [← hset]; simp [Array.set!_eq_setIfInBounds]
    rw [this]; exact hh₀.grow hw.step.le
  · rcases List.mem_append.mp ha with ha | ha
    · exact (hl a ha).grow hw.step.le
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hw.memo.val
      · exact (hrt a ha).grow hw.step.le
  · have hue : unspec s.loops.specs e = U ((args.toList.take pos).map (unspec s.loops.specs) ++
        unspec s.loops.specs (spineArg args pos) :: (args.toList.drop (pos + 1)).map (unspec s.loops.specs)) := by
      rw [← List.map_cons, ← List.map_append, ← hsplit, heq, hU (.refl hs)]
    rw [hue, hU hw.step, List.map_append, List.map_cons, unspec_map_grow hw.step.le hl,
      unspec_map_grow hw.step.le hrt]
    exact hle hk hf (hs.loops.lits hspd) (by rw [List.length_map, List.length_take]; omega) (hw.le' (hargs _ hm).ok)
  · refine MarkHead.of_grow hw.step.le he ?_
    rw [MarkHead.mkAppN] at hm; rw [heq, MarkHead.mkAppN]; exact hm

/-- A recursor's own major premise. -/
theorem OpenLe.recMajor {c : Name} {us : List Level} {mI rP nP : Nat} {rules : List RecRule}
    (hfs : SpecFacts env c us mI rP false rules nP) (hf : majorFirst env rules = true) (hE : LoopEnv env)
    {nv : Option Nat} {f m w : Expr} (hfn : f.getAppFn = .const c us) (hl : f.getAppArgs.length = mI)
    (h : OpenLe (.verified lim) eager env nv (· = 0) m w) :
    OpenLe (.verified lim) eager env nv AnyArgs (.app f m) (.app f w) := by
  obtain ⟨cv, hc, hus, hpi⟩ := hfs.stored
  refine .majorArg rfl hE ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, hus, hpi, hfs.le, hf, fun rl hrl => ?_⟩ h
  obtain ⟨cvj, nF, T, h⟩ := hfs.noCert rl hrl
  exact ⟨cvj, _, nF, T, h⟩

theorem OpenLe.projs (hE : LoopEnv env) {nv : Option Nat} : ∀ (ps : List (Name × Nat))
    {t q : Expr}, OpenLe (.verified lim) eager env nv AnyArgs t q →
      OpenLe (.verified lim) eager env nv AnyArgs (projChain ps t) (projChain ps q)
  | [], _, _, h => h
  | p :: ps, _, _, h => OpenLe.projs hE ps (.projArg rfl hE (h.weaken fun _ _ => trivial) p.1 p.2)

/-- A specialised recursor's. -/
theorem OpenLe.specMajor {S : Array SpecRec} {sr : SpecRec} (hw : SpecWF env S sr) (hk : sr.isK = false)
    (hf : majorFirst env sr.rules = true) (hE : LoopEnv env) {nv : Option Nat} {l r : List Expr} {m w : Expr}
    (hl : l.length = sr.majorPos) (h : OpenLe (.verified lim) eager env nv (· = 0) m w) :
    OpenLe (.verified lim) eager env nv AnyArgs (sr.term (l ++ m :: r)) (sr.term (l ++ w :: r)) := by
  have hkm : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  have hterm : ∀ x, sr.term (l ++ x :: r) = mkAppN (projChain sr.projs
      (.app (mkAppN (sr.out.instantiateLift (l.take sr.k).reverse) (l.drop sr.k)) x)) r := fun x => by
    have h₁ : ((l ++ x :: r).drop sr.k).take (sr.majorPos + 1 - sr.k) = l.drop sr.k ++ [x] := by
      rw [List.drop_append_of_le_length (by omega), List.take_append,
        List.take_of_length_le (l := l.drop sr.k) (by rw [List.length_drop]; omega),
        show sr.majorPos + 1 - sr.k - (l.drop sr.k).length = 1 by rw [List.length_drop]; omega]
      rfl
    have h₂ : (l ++ x :: r).drop (sr.majorPos + 1) = r := by
      rw [List.drop_append, List.drop_of_length_le (by omega), show sr.majorPos + 1 - l.length = 1 by omega]; rfl
    rw [SpecRec.term_eq, List.take_append_of_le_length (by omega), h₁, h₂, mkAppN_append]
    rfl
  have hfs : SpecFacts env sr.recN sr.us sr.mI sr.rP false sr.rules sr.nP := hk ▸ ⟨hw.stored, hw.le, hw.noCert⟩
  rw [hterm, hterm]
  refine (OpenLe.projs hE sr.projs (OpenLe.recMajor hfs hf hE ?_ ?_ h)).app
    fun _ _ => trivial
  · rw [getAppFn_mkAppN, hw.out, instantiateLift_mkAppN, getAppFn_mkAppN]; rfl
  · have hP := hw.size
    have hle := hw.le
    rw [getAppArgs_mkAppN, hw.out, instantiateLift_mkAppN, getAppArgs_mkAppN]
    simp only [instantiateLift, getAppArgs, List.nil_append, List.length_append, List.length_map, List.length_drop,
      Array.length_toList, hP, hl]
    unfold SpecRec.majorPos
    omega

theorem whnfStuck_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀)
    {e : Expr} {r : WhnfStep} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e)
    (he : LTm s.loops.specs d e)
    (h : whnfStuckI .verified (mkFEnv env) r₀ d .loops e.getAppFn e s = .ok (r, s')) :
    StepOK lim eager env False e r
      (whnfStuckI .verified (mkFEnv env) r₀ d .full e.getAppFn e s = .ok (r, s')) s s' := by
  have done : ∀ {full : Prop}, (pure (.done e) : CheckCM WhnfStep) s = .ok (r, s') →
      ((pure (.done e) : CheckCM WhnfStep) s = .ok (r, s') → full) → StepOK lim eager env False e r full s s' :=
    fun h hf => by
      have := hf h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .done hs he.ok this
  rw [whnfStuckI.eq_def] at h ⊢
  cases hf : e.getAppFn with
  | const c us =>
    simp only [hf] at h ⊢
    cases hc : (mkFEnv env).find? c with
    | none => simp only [hc] at h ⊢; exact done h id
    | some ci =>
    cases ci with
    | recInfo cv mI rP isK rules =>
      simp only [hc] at h ⊢
      split at h
      rotate_left
      · rename_i hcond; rw [ite_eq_right hcond]; exact done h id
      rename_i hcond
      rw [ite_eq_left hcond]
      obtain ⟨hus, hk⟩ := hcond
      have hc' : env.find? c = some (.recInfo cv mI rP isK rules) := by rwa [mkFEnv_find?] at hc
      replace h := run_pure_bind.mp h
      have hsz : mI + 1 ≤ (getAppArgsArr e).size := by
        rw [getAppArgsArr_size, ← iotaNumArgs_eq_length]; exact hk
      have heq := mkAppN_const_getApp hf
      generalize hA : getAppArgsArr e = A at *
      have hd : ∀ m, dropArgs (A.size - m) e = mkAppN (.const c us) (A.toList.take m) := fun m => by
        conv => lhs; rw [heq]
        exact dropArgs_mkAppN ..
      rw [hd, hd] at h
      rw [heq] at hh he
      have hB := iotaBoth_run henv ih il hc' hus (pre := A) (args := A) (rest := A.toList.drop (mI + 1))
        (pn := A.toList.take rP)
        (K := fun o => match o with
          | some e'' => pure (.cont (mkAppRange e'' A (mI + 1) A.size))
          | none =>
            if CoreAt.loops.inLoops && isOpen e && specialisable (mkFEnv env).find? cv us mI rP isK rules then do
              pure (.done (← keepMajorI (mkFEnv env) r₀ d isK rules mI (.const c us) A e))
            else pure (.done e))
        (r := r) (s' := s') (fun _ => rfl) rfl hsz hsz rfl hs hh hh he he (by rw [← heq]; exact h)
      rw [← heq] at hB hh he
      rcases hB with hB | ⟨o, s₁, hK, hst, hx, hfull⟩
      · exact ⟨hB.res, hB.prog, fun hn => (hB.full hn).elim⟩
      cases o with
      | some x =>
        obtain ⟨rfl, rfl⟩ := run_pure.mp hK
        have hP : LProg (.verified lim) eager env e (mkAppRange x A (mI + 1) A.size) s s₁ := by
          rw [mkAppRange_size]; exact hx x rfl
        exact ⟨hP.res, fun _ h => by cases h; exact .inl hP, fun hn => run_pure_bind.mpr
          (run_bind.mpr ⟨none, s, rfl, run_bind.mpr ⟨some x, s₁, hfull hn, rfl⟩⟩)⟩
      | none =>
        have hh₁ : InLoop s₁ e := hh.imp hst.hasSpecs id
        have closed : ∀ {r s'}, (pure (.done e) : CheckCM WhnfStep) s₁ = .ok (r, s') →
            StepOK lim eager env False e r
              (whnfStuckI .verified (mkFEnv env) r₀ d .full (.const c us) e s = .ok (r, s')) s s' := by
          intro r s' hK
          obtain ⟨rfl, rfl⟩ := run_pure.mp hK
          refine ⟨.wait hst he.ok, (fun _ h => nomatch h), fun hn => ?_⟩
          rw [whnfStuckI.eq_def]
          simp only [hc]
          rw [ite_eq_left ⟨hus, hk⟩]
          refine run_pure_bind.mpr (run_bind.mpr ⟨none, s, rfl, run_bind.mpr ⟨none, s₁, by rw [hA]; exact hfull hn, rfl⟩⟩)
        dsimp only at hK
        split at hK
        rotate_left
        · have := closed hK
          rw [whnfStuckI.eq_def] at this
          simp only [hc] at this
          rwa [ite_eq_left ⟨hus, hk⟩, hA] at this
        rename_i hg
        simp only [Bool.and_eq_true] at hg
        obtain ⟨⟨-, hop⟩, hsp⟩ := hg
        obtain ⟨r', s₂, hK', h'⟩ := run_bind.mp hK
        obtain ⟨rfl, rfl⟩ := run_pure.mp h'
        have he₁ := he.grow hst.le
        have hargs : ∀ a ∈ A.toList, LTm s₁.loops.specs d a := ((heq ▸ he₁).mkAppN_inv (e := .const c us) trivial).2
        have hk := keepMajor_run (U := fun as => mkAppN (.const c us) as) il hst.ok hh₁ he₁.ok heq
          (not_markHead (by rw [hf]; rfl)) hargs
          (fun _ as => unspec_mkAppN (by trivial) as) (fun hk hf hE {l r m w} hl hle => by
            subst hk
            rw [mkFEnv_find_fun] at hsp
            have := OpenLe.recMajor (f := mkAppN (.const c us) l) (specialisable_facts hc' hsp) hf hE
              (by rw [getAppFn_mkAppN]; rfl) (by rw [getAppArgs_mkAppN]; simpa [getAppArgs] using hl) hle
            have := this.app (as := r) (B := AnyArgs) fun _ _ => trivial
            rwa [mkAppN_append, mkAppN_append]) hK'
        refine ⟨(LRes.wait hst he.ok).trans hk.1 hs he.ok hh, (fun _ h => nomatch h), fun hn => ?_⟩
        rcases hh₁ with h | h
        · exact absurd (hk.1.step.hasSpecs h) hn
        · rw [hop] at h; exact nomatch h
    | _ => simp only [hc] at h ⊢; exact done h id
  | fvar i ty =>
    simp only [hf] at h ⊢
    simp only [CoreAt.inLoops, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, s₁, h₁, h⟩ := run_bind.mp h
    have hC := specStep_run henv ih il hs he h₁
    have hcold : ¬ HasSpecs s → o = none ∧ s = s₁ := fun hn => by
      rw [specStepI.eq_def] at h₁
      cases hs' : specNum? e.getAppFn with
      | some i =>
        obtain ⟨sr, hi, -⟩ := he.ok.spine hs'
        rw [Classical.not_not.mp hn] at hi; exact nomatch hi
      | none =>
        simp only [hs'] at h₁
        obtain ⟨rfl, rfl⟩ := run_pure.mp h₁; exact ⟨rfl, rfl⟩
    cases o with
    | some x =>
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact ⟨hC.res he.ok, fun _ h => by cases h; exact .inl (hC.prog he.ok), fun hn => nomatch (hcold fun h => hn (hC.1.hasSpecs h)).1⟩
    | none =>
      dsimp only at h
      obtain ⟨p, s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, hsp⟩ := specHeadM_run h₂
      have hst := hC.1
      cases p with
      | none =>
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        refine ⟨.wait hst he.ok, (fun _ h => nomatch h), fun hn => ?_⟩
        obtain ⟨-, rfl⟩ := hcold fun h => hn (hst.hasSpecs h)
        rfl
      | some p =>
        obtain ⟨j, sr⟩ := p
        obtain ⟨hn, hi, hm⟩ := hsp j sr rfl
        have hspd : HasSpecs s₁ := fun h => by rw [h] at hi; exact nomatch hi
        obtain ⟨r', s₂, hK, h'⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h'
        have he₁ := he.grow hst.le
        have hw := hst.ok.loops.specs j sr hi hm
        have heq : e = mkAppN (.fvar i ty) (getAppArgsArr e).toList := by
          rw [getAppArgsArr_toList, ← hf, mkAppN_getApp]
        have noMark : ¬ MarkHead s₁.loops.specs e := by
          rintro ⟨i', sr', hn', hi', hm'⟩
          rw [hn] at hn'; obtain rfl := Option.some.inj hn'
          rw [hi] at hi'; obtain rfl := Option.some.inj hi'
          exact hm' hm
        have hargs : ∀ a ∈ (getAppArgsArr e).toList, LTm s₁.loops.specs d a := by
          rw [getAppArgsArr_toList]; exact he₁.args hst.ok.loops.fulls
        refine (fun hk => ⟨(LRes.wait hst he.ok).trans hk hs he.ok hh, (fun _ h => nomatch h), fun hn =>
          absurd (hk.step.hasSpecs hspd) hn⟩ : LRes (.verified lim) eager env AnyArgs e r' s₁ s₂ → _) ?_
        exact (keepMajor_run (U := sr.term) il hst.ok (.inl hspd) he₁.ok heq noMark hargs
          (fun hst' as => by
            have := unspec_spec_spine (e := mkAppN (.fvar i ty) as)
              (by rw [getAppFn_mkAppN]; rw [hf] at hn; exact hn) (hst'.le j sr hi)
            rw [this, getAppArgs_mkAppN]; rfl)
          (fun hk hf' hE {_ _ _ _} hl hle => OpenLe.specMajor hw hk hf' hE hl hle) hK).1
  | _ => simp only [hf] at h ⊢; exact done h id

/-! ## Projections -/

theorem reduceProjCore_unspec {sn : Name} {i : Nat} {c m : Expr} (hok : SpecOK S c 0)
    (h : reduceProjCore (.verified lim) env sn i c = some m) :
    reduceProjCore (.verified lim) env sn i (unspec S c) = some (unspec S m) ∧ SpecOK S m 0 := by
  rcases reduceProjCore_inv h with hl | ⟨us, entry, hf, hp, hi, hlen, hus, hm, hcert⟩
  · have hm := litProj?_closed hl
    have hw : WScoped 0 m := WScoped.of_not_hasFvar hm.1
    rw [unspec_WScoped hw]
    have hc : unspec S c = c := by
      rcases litProj?_inv hl with ⟨s, rfl, -⟩ | ⟨b, rfl, -⟩ <;> rfl
    rw [hc]; exact ⟨h, SpecOK_WScoped hw 0⟩
  · have hu := unspec_const hok hf
    have hmem : m ∈ c.getAppArgs := by rw [hm]; exact getD_mem (by omega)
    refine ⟨?_, (hok.head (by rw [hf]; rfl)).2 m hmem⟩
    have hnl : litProj? env sn i (unspec S c) = none := by
      unfold litProj?
      split
      · rename_i heq; rw [heq] at hu; exact nomatch hu.1
      · rename_i heq; rw [heq] at hu; exact nomatch hu.1
      · rfl
    unfold reduceProjCore
    rw [hnl]
    simp only [hp, hu.1, hu.2, List.length_map]
    rw [ite_eq_left ⟨trivial, hi, hlen, hus⟩]
    have hcert' : projCertAt env CheckMode.verified.verifiedChecks entry.ctor
        (c.getAppArgs.map (unspec S)) = true := by
      unfold projCertAt projCert teleArityOk at hcert ⊢
      simpa only [List.length_map] using hcert
    rw [ite_eq_left hcert', hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    rfl

theorem proj_ws {sn : Name} {i : Nat} {pe : Expr} {d : Nat} (h : WScoped d (.proj sn i pe)) :
    WScoped d pe := by simpa [WScoped] using h

theorem reduceProjCore_bounded {sn : Name} {i : Nat} {c m : Expr}
    (h : reduceProjCore (.verified lim) env sn i c = some m) {k : Nat} (hb : c.looseBVarsBounded k = true) :
    m.looseBVarsBounded k = true :=
  reduceProjCore_pres (·.looseBVarsBounded k = true)
    (fun {x} hx => by rw [← mkAppN_getApp x, bounded_mkAppN_iff] at hx; exact hx.2)
    (fun hl => (litProj?_closed hl).2.1 k) h hb

/-- What resolving a projection `e` answers: a term that stands for the same, is shallower and has no marker at its
head, or one further on. -/
structure ResolveOK (lim : Nat) (eager : Bool) (env : Env) (e f : Expr) (s s' : CState) : Prop where
  ok : SpecOK s'.loops.specs f 0
  prog : (unspec s'.loops.specs f = unspec s.loops.specs e ∧ headSize f < headSize e ∧ ¬ MarkHead s'.loops.specs f) ∨
    OpenProg (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs e)
      (unspec s'.loops.specs f)

theorem ResolveOK.res {e f : Expr} {s s' : CState} (h : ResolveOK lim eager env e f s s')
    (hst : LStep (.verified lim) eager env s s') (he : SpecOK s.loops.specs e 0) :
    LRes (.verified lim) eager env AnyArgs e f s s' :=
  .of hst he h.ok (h.prog.elim (fun h => by rw [h.1]; exact .refl _) (·.toLe)) fun hm =>
    .inr (h.prog.resolve_left fun h => h.2.2 hm)

theorem ctorField_step (hE : LoopEnv env) {nv : Option Nat} {S : Array SpecRec} {sn : Name} {j : Nat}
    {e m : Expr} (he : SpecOK S e 0) (h : ctorField? (mkFEnv env) true sn j e = some m) :
    SpecOK S m 0 ∧ OpenStep (.verified lim) eager env nv AnyArgs (.proj sn j (unspec S e)) (unspec S m) := by
  unfold ctorField? at h
  split at h
  rotate_left
  · exact nomatch h
  split at h
  · exact nomatch h
  rename_i hns
  rw [show true = (CoreConfig.verified lim).mode.verifiedChecks from rfl, reduceProjCoreF_eq] at h
  obtain ⟨hum, hokm⟩ := reduceProjCore_unspec he h
  refine ⟨hokm, .projFire rfl hE hum ?_⟩
  rcases reduceProjCore_inv h with hl | ⟨us, entry, hf, -⟩
  · rcases litProj?_inv hl with ⟨s, hl, -⟩ | ⟨b, hl, -⟩ <;> exact nomatch hl
  · rw [isNatSuccApp_unspec he hf]; simpa using hns

theorem OpenStep.projs (hE : LoopEnv env) {nv : Option Nat} : ∀ (ps : List (Name × Nat))
    {t q : Expr}, OpenStep (.verified lim) eager env nv AnyArgs t q →
      OpenStep (.verified lim) eager env nv AnyArgs (projChain ps t) (projChain ps q)
  | [], _, _, h => h
  | p :: ps, _, _, h => OpenStep.projs hE ps (.projArg rfl hE (h.weaken fun _ _ => trivial) p.1 p.2)

theorem headSize_projChain : ∀ (ps : List (Name × Nat)) (e : Expr),
    headSize (projChain ps e) = headSize e + ps.length
  | [], _ => rfl
  | p :: ps, e => (headSize_projChain ps (.proj p.1 p.2 e)).trans (by simp [headSize]; omega)

/-- **What the syntax resolves of the projections `ps` of `e`.** -/
theorem resolveProjsM_run (hE : LoopEnv env) (e : Expr) (ps : List (Name × Nat)) :
    ∀ {o : Option Expr} {s s' : CState}, CSOK (.verified lim) eager env s → HasSpecs s → SpecOK s.loops.specs e 0 →
      resolveProjsM (mkFEnv env) true e ps s = .ok (o, s') →
      LStep (.verified lim) eager env s s' ∧ ∀ f, o = some f →
        (ps = [] ∧ f = e ∧ s' = s) ∨ ResolveOK lim eager env (projChain ps e) f s s' := by
  induction e, ps using resolveProjsM.induct (mkFEnv env) true with
  | case1 sn j b ps ih =>
    intro o s s' hs hh he h
    rw [resolveProjsM.eq_1] at h
    obtain ⟨hst, hr⟩ := ih hs hh he h
    exact ⟨hst, fun f hf => .inr ((hr f hf).resolve_left fun h => nomatch h.1)⟩
  | case2 e he' =>
    intro o s s' hs hh he h
    rw [resolveProjsM.eq_2 _ _ _ he'] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨.refl hs, fun f hf => .inl ⟨rfl, (Option.some.inj hf).symm, rfl⟩⟩
  | case3 e sn j ps he' ih =>
    intro o s s' hs hh he h
    rw [resolveProjsM_cons he'] at h
    obtain ⟨o₁, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨hst₁, hf₁⟩ := foldProjsM_run hs hE he h₁
    have hu := (projChain_unspec ((sn, j) :: ps) he).2
    cases o₁ with
    | some f =>
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨hok, hfu, hlt, hnm⟩ := hf₁ f rfl
      refine ⟨hst₁, fun f' hf => .inr ?_⟩
      obtain rfl := Option.some.inj hf
      refine ⟨hok, .inl ⟨hfu.trans hu.symm, ?_, hnm⟩⟩
      rw [headSize_projChain, List.length_cons]
      simp only [headSize] at hlt
      omega
    | none =>
      dsimp only at h
      cases hm : ctorField? (mkFEnv env) true sn j e with
      | none =>
        rw [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨hst₁, fun _ h => nomatch h⟩
      | some m =>
      rw [hm] at h
      have he₁ := he.grow hst₁.le
      obtain ⟨hokm, hstep⟩ := ctorField_step (lim := lim) (eager := eager) (nv := s.loops.natVar) hE he₁ hm
      rw [unspec_grow hst₁.le he] at hstep
      obtain ⟨hst₂, hr⟩ := ih m hm hst₁.ok (hst₁.hasSpecs hh) hokm h
      refine ⟨hst₁.trans hst₂, fun f hf => .inr ?_⟩
      have hstep := OpenStep.projs hE ps hstep
      have hstep : OpenStep (.verified lim) eager env s.loops.natVar AnyArgs
          (unspec s.loops.specs (projChain ((sn, j) :: ps) e)) (projChain ps (unspec s₁.loops.specs m)) := by
        rw [hu]; exact hstep
      rcases hr f hf with ⟨rfl, rfl, rfl⟩ | hr
      · exact ⟨hokm, .inr hstep.prog⟩
      · refine ⟨hr.ok, .inr ?_⟩
        rcases hr.prog with ⟨hfu, -⟩ | hp
        · rw [hfu, (projChain_unspec ps hokm).2]; exact hstep.prog
        · rw [(projChain_unspec ps hokm).2, hst₁.nv hh] at hp
          exact (hstep.trans_le hp.toLe).prog

theorem resolveProjM_run (hE : LoopEnv env) {sn : Name} {j : Nat} {b : Expr} {o : Option Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hb : SpecOK s.loops.specs b 0)
    (h : resolveProjM (mkFEnv env) true sn j b s = .ok (o, s')) : LStep (.verified lim) eager env s s' ∧
      ∀ f, o = some f → ResolveOK lim eager env (.proj sn j b) f s s' := by
  unfold resolveProjM at h
  split at h
  · obtain ⟨hst, hr⟩ := resolveProjsM_run hE _ _ hs hh hb h
    exact ⟨hst, fun f hf => (hr f hf).resolve_left fun h => nomatch h.1⟩
  · obtain ⟨hst, hr⟩ := foldProjsM_run hs hE hb h
    refine ⟨hst, fun f hf => ?_⟩
    obtain ⟨hok, hu, hlt⟩ := hr f hf
    exact ⟨hok, .inl ⟨hu, hlt⟩⟩

theorem projInLoop_run (henv : EnvWF env) (il : LSim lim eager env r₀) {sn : Name} {i : Nat} {pe : Expr}
    {r : WhnfStep} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d (.proj sn i pe))
    (h : projInLoopI .verified (mkFEnv env) r₀ d sn i pe s = .ok (r, s')) :
    StepOK lim eager env True (.proj sn i pe) r False s s' := by
  have hE := hs.loops.lits hh
  have hpe : LTm s.loops.specs d pe := ⟨he.ok, by
    have := he.ws; simpa [unspec, unspecL, mkAppN, WScoped] using this⟩
  rw [projInLoopI.eq_def] at h
  obtain ⟨o, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨hst₁, hf⟩ := resolveProjM_run hE hs hh hpe.ok h₁
  cases o with
  | some x =>
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    have hx := hf x rfl
    refine ⟨hx.res hst₁ he.ok, fun _ h => ?_, fun hn => hn (hst₁.hasSpecs hh)⟩
    cases h
    exact hx.prog.symm.imp (LProg.of hst₁ he.ok hx.ok) fun h => ⟨trivial, h.1, h.2.1⟩
  | none =>
    simp only at h
    obtain ⟨c, s₂, h₂, h⟩ := run_bind.mp h
    obtain ⟨hr, hfin, -⟩ := il.inn hst₁.ok (hst₁.hasSpecs hh) (hpe.grow hst₁.le) h₂
    have hst := hst₁.trans hr.step
    have hcl := hr.ltm (hpe.grow hst₁.le)
    have hle := hr.le' (hpe.grow hst₁.le).ok
    rw [unspec_grow hst₁.le hpe.ok, hst₁.nv hh] at hle
    have hparg : OpenLe (.verified lim) eager env s.loops.natVar AnyArgs (.proj sn i (unspec s.loops.specs pe))
        (.proj sn i (unspec s₂.loops.specs c)) := .projArg rfl hE hle sn i
    have cont : ∀ {m : Expr} {s₂ : CState}, LProg (.verified lim) eager env (.proj sn i pe) m s s₂ →
        StepOK lim eager env True (.proj sn i pe) (.cont m) False s s₂ := fun h =>
      ⟨h.res, fun _ h' => by cases h'; exact .inl h, fun hn => hn (h.res.step.hasSpecs hh)⟩
    have done : ∀ {m : Expr}, LRes (.verified lim) eager env AnyArgs (.proj sn i pe) m s s₂ →
        StepOK lim eager env True (.proj sn i pe) (.done m) False s s₂ := fun h =>
      ⟨h, (fun _ h' => nomatch h'), fun hn => hn (h.step.hasSpecs hh)⟩
    rw [reduceProjCoreF_eq (cfg := .verified lim)] at h
    cases ho : isOpen pe with
    | true =>
      simp only [ho, ↓reduceIte] at h
      cases hm : (if c.isNatSuccApp = true then none else reduceProjCore (.verified lim) env sn i c) with
      | some m =>
        simp only [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        split at hm
        · exact nomatch hm
        rename_i hns
        obtain ⟨hum, hokm⟩ := reduceProjCore_unspec hcl.ok hm
        refine cont (.of hst he.ok hokm (hparg.trans_prog (OpenStep.projFire rfl hE hum ?_).prog))
        rcases reduceProjCore_inv hm with hl | ⟨us, entry, hf, -⟩
        · rcases litProj?_inv hl with ⟨s, rfl, -⟩ | ⟨b, rfl, -⟩ <;> rfl
        · rw [isNatSuccApp_unspec hcl.ok hf]; simpa using hns
      | none =>
        simp only [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        exact done (.of hst he.ok hcl.ok hparg fun hm => absurd hm (not_markHead rfl))
    | false =>
      simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : (if isWhnfAnswer (mkFEnv env) c = true then reduceProjCore (.verified lim) env sn i c
          else none) with
      | some m =>
        simp only [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        split at hm
        rotate_left
        · exact nomatch hm
        rename_i ha
        obtain ⟨hum, hokm⟩ := reduceProjCore_unspec hcl.ok hm
        have hpc := hpe.closed hs.loops ho
        have hw := hle.exact rfl hE (A := (· = 0)) rfl hpc hpe.ws
          (whnf_answer hE hcl.ok ha (hfin (.inl ho)) hcl.ws) (isWhnfAnswer_good hcl.ok ha).2
        have hbc := hle.bd 0 hpc
        refine cont <| .of hst he.ok hokm (OpenStep.prog <| .of_head_at hpc (reduceProjCore_bounded hum hbc)
          (fun d' hd' => ?_) fun d' hd' => .proj (.trans
            (whnf_depth_inv henv (proj_ws hd').to_wscopedB hpe.ws.to_wscopedB) hw) hum)
        have : WScoped d' (unspec s₂.loops.specs c) := hle.ws d' (by
          simpa [unspec, unspecL, mkAppN, WScoped] using hd')
        exact reduceProjCore_pres (WScoped d') (fun hx => hx.getAppArgs)
          (fun hl => WScoped.of_not_hasFvar (litProj?_closed hl).1) hum this
      | none =>
        simp only [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        exact done (.wait hst he.ok)

/-! ## One step -/

theorem instantiate1_closed {b v : Expr} (hv : v.looseBVarsBounded 0 = true) :
    b.instantiate1 v = b.instantiateLift [v] := by
  rw [instantiateLift_eq_instantiateList (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv)]
  exact (instList_single ..).symm

theorem resolveHead_run {h : Expr} {o : Option Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s)
    (hE : LoopEnv env) (hh : HasSpecs s) (hok : SpecOK s.loops.specs h 0)
    (hr : resolveHeadM (mkFEnv env) true h s = .ok (o, s')) :
    LStep (.verified lim) eager env s s' ∧ ∀ x, o = some x → ResolveOK lim eager env h x s s' := by
  cases h with
  | proj sn j b => exact resolveProjM_run hE hs hh (b := b) hok hr
  | _ => obtain ⟨rfl, rfl⟩ := run_pure.mp hr; exact ⟨.refl hs, fun _ h => nomatch h⟩

theorem whnfCoreStep_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀)
    {e : Expr} {r : WhnfStep} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e)
    (he : LTm s.loops.specs d e)
    (h : whnfCoreStepI .verified (mkFEnv env) r₀ .loops d e.getAppFn e s = .ok (r, s')) :
    StepOK lim eager env True e r
      (whnfCoreStepI .verified (mkFEnv env) r₀ .full d e.getAppFn e s = .ok (r, s')) s s' := by
  have done : ∀ {full : Prop}, (pure (.done e) : CheckCM WhnfStep) s = .ok (r, s') →
      ((pure (.done e) : CheckCM WhnfStep) s = .ok (r, s') → full) → StepOK lim eager env True e r full s s' :=
    fun h hf => by
      have := hf h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .done hs he.ok this
  rw [whnfCoreStepI.eq_def] at h ⊢
  cases e with
  | sort | fvar | forallE | lam | const | lit => exact done h id
  | app g a =>
    suffices key : ∀ e, InLoop s e → LTm s.loops.specs d e →
        (if isStuckHeadC e.getAppFn then
          whnfStuckI .verified (mkFEnv env) r₀ d .loops e.getAppFn e
        else do
          let args ← pure (getAppArgsArr e)
          if ← hasSpecsAtM .loops then
            match ← resolveHeadM (mkFEnv env) CheckMode.verified.verifiedChecks e.getAppFn with
            | some f => pure (.cont (mkAppRange f args 0 args.size))
            | none => do
              let v ← r₀.whnfCore .loops d e.getAppFn
              if (specNum? (Expr.getAppFn v)).isSome then
                whnfStuckI .verified (mkFEnv env) r₀ d .loops (Expr.getAppFn v) (mkAppRange v args 0 args.size)
              else whnfAppI .verified (mkFEnv env) r₀ d .loops (isOpen e) v args 0
          else do
            let v ← r₀.whnfCore .loops d e.getAppFn
            whnfAppI .verified (mkFEnv env) r₀ d .loops false v args 0 : CheckCM WhnfStep) s = .ok (r, s') →
        StepOK lim eager env True e r ((if isStuckHeadC e.getAppFn then
          whnfStuckI .verified (mkFEnv env) r₀ d .full e.getAppFn e
        else do
          let args ← pure (getAppArgsArr e)
          if ← hasSpecsAtM .full then
            match ← resolveHeadM (mkFEnv env) CheckMode.verified.verifiedChecks e.getAppFn with
            | some f => pure (.cont (mkAppRange f args 0 args.size))
            | none => do
              let v ← r₀.whnfCore .full d e.getAppFn
              if (specNum? (Expr.getAppFn v)).isSome then
                whnfStuckI .verified (mkFEnv env) r₀ d .full (Expr.getAppFn v) (mkAppRange v args 0 args.size)
              else whnfAppI .verified (mkFEnv env) r₀ d .full (isOpen e) v args 0
          else do
            let v ← r₀.whnfCore .full d e.getAppFn
            whnfAppI .verified (mkFEnv env) r₀ d .full false v args 0 : CheckCM WhnfStep) s = .ok (r, s')) s s' from key _ hh he h
    clear h done he hh
    intro e hh he h
    split at h
    · rename_i hst
      rw [ite_eq_left hst]
      exact (whnfStuck_run henv ih il hs hh he h).trans (.refl hs he.ok) hs he.ok hh
        (whnfStuck_run henv ih il hs hh he h).full
    rename_i hst
    rw [ite_eq_right hst]
    have hn : specNum? e.getAppFn = none := by
      cases hf : e.getAppFn with
      | fvar i ty => rw [hf] at hst; exact absurd rfl hst
      | _ => rfl
    obtain ⟨hokh, hokargs⟩ := he.ok.head hn
    have heq : e = mkAppN e.getAppFn (getAppArgsArr e).toList := by
      rw [getAppArgsArr_toList, mkAppN_getApp]
    have hoka : ∀ a ∈ (getAppArgsArr e).toList, SpecOK s.loops.specs a 0 := by
      rw [getAppArgsArr_toList]; exact hokargs
    have hl := (LTm.mkAppN_inv hokh (heq ▸ he)).1
    have hhh : InLoop s e.getAppFn := hh.imp id fun ho => (isOpen_mkAppN (heq ▸ ho)).1
    replace h := run_pure_bind.mp h
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
    -- past the head's normalisation
    have after : ∀ {s₁ : CState} {v : Expr}, LRes (.verified lim) eager env AnyArgs e.getAppFn v s s₁ →
        LRes (.verified lim) eager env AnyArgs e (mkAppN v (getAppArgsArr e).toList) s s₁ := fun hr => by
      have := hr.app hokh hoka
      rwa [← heq] at this
    split at h
    · rename_i hbt
      have hspd := hb.mp hbt
      have hE := hs.loops.lits hspd
      suffices h : StepOK lim eager env True e r True s s' from
        ⟨h.res, h.prog, fun hn => absurd (h.res.step.hasSpecs hspd) hn⟩
      obtain ⟨o, s₁, h₂, h⟩ := run_bind.mp h
      obtain ⟨hst₁, hf⟩ := resolveHead_run hs hE hspd hokh h₂
      cases o with
      | some x =>
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        have hx := hf x rfl
        have hr := hx.res hst₁ hokh
        rw [mkAppRange_size, List.drop_zero]
        refine ⟨after hr, fun _ h => ?_, fun _ => trivial⟩
        cases h
        rcases hx.prog with ⟨hu, hlt⟩ | hp
        rotate_left
        · have := (LProg.of hst₁ hokh hx.ok hp).app hokh hoka
          rw [← heq] at this
          exact .inl this
        refine .inr ⟨trivial, ?_, ?_⟩
        · conv => rhs; rw [heq]
          rw [unspec_mkAppN hokh, unspec_mkAppN hr.memo.val, unspec_map_grow hst₁.le hoka, hu]
        · conv => rhs; rw [heq]
          exact headSize_mkAppN_lt hlt.1 _
      | none =>
        simp only at h
        obtain ⟨v, s₂, h₃, h⟩ := run_bind.mp h
        have hr := (il.core hst₁.ok (.inl (hst₁.hasSpecs hspd)) (hl.grow hst₁.le) h₃).1
        have hr' : LRes (.verified lim) eager env AnyArgs e.getAppFn v s s₂ :=
          (LRes.wait hst₁ hokh).trans hr hs hokh (.inl hspd)
        have ha := after hr'
        have hin := ha.inLoop hs he.ok hh
        have hlv := ha.ltm he
        split at h
        · rw [mkAppRange_size, List.drop_zero] at h
          have hgf : v.getAppFn = (mkAppN v (getAppArgsArr e).toList).getAppFn := by rw [getAppFn_mkAppN]
          rw [hgf] at h
          exact (whnfStuck_run henv ih il ha.step.ok hin hlv h).trans ha hs he.ok hh fun _ => trivial
        · have := whnfApp_run henv ih il (opn := isOpen e) (args := getAppArgsArr e)
            (fun ho a ha => isOpen_false.mp ((isOpen_mkAppN (heq ▸ ho)).2 a ha)) _ 0 v rfl ha.step.ok
            (by rw [List.drop_zero]; exact hin) hr.memo.val (by rw [List.drop_zero]; exact hlv) h
          rw [List.drop_zero] at this
          exact this.trans ha hs he.ok hh fun _ => trivial
    · rename_i hbf
      have hnh : ¬ HasSpecs s := fun h => hbf (hb.mpr h)
      have ho := hh.resolve_left hnh
      obtain ⟨v, s₂, h₃, h⟩ := run_bind.mp h
      obtain ⟨hr, hfull₁⟩ := il.core hs hhh hl h₃
      have ha := after hr
      have hin := ha.inLoop hs he.ok hh
      have hlv := ha.ltm he
      have := whnfApp_run henv ih il (opn := false) (args := getAppArgsArr e)
        (fun _ a ha => isOpen_false.mp ((isOpen_mkAppN (heq ▸ ho)).2 a ha)) _ 0 v rfl ha.step.ok
        (by rw [List.drop_zero]; exact hin) hr.memo.val (by rw [List.drop_zero]; exact hlv) h
      rw [List.drop_zero] at this
      refine this.trans ha hs he.ok hh fun hn => ?_
      exact run_pure_bind.mpr (run_bind.mpr ⟨false, s, rfl,
        run_bind.mpr ⟨v, s₂, hfull₁ fun h => hn (this.res.step.hasSpecs h), this.full hn⟩⟩)
  | proj sn i pe =>
    simp only at h ⊢
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
    split at h
    · rename_i hbt
      have hspd := hb.mp hbt
      have := projInLoop_run henv il hs hspd he h
      exact ⟨this.res, this.prog, fun hn => (this.full hn).elim⟩
    · rename_i hbf
      have hnh : ¬ HasSpecs s := fun h => hbf (hb.mpr h)
      have ho := hh.resolve_left hnh
      have hw := he.ws
      rw [unspec_cold hnh] at hw
      have hwp : WScoped d pe := by simpa [WScoped] using hw
      have hbp : pe.looseBVarsBounded 0 = true := by
        have := isOpen_false.mp ho; simpa [looseBVarsBounded] using this
      obtain ⟨c, s₁, h₁, h⟩ := run_bind.mp h
      have h₁' : r₀.whnf d pe s = .ok (c, s₁) := h₁
      obtain ⟨hs₁, hc, hwc⟩ := run_sound (ih.whnf hs hwp) h₁'
      rw [whnf_def] at hc
      rw [reduceProjCoreF_eq (cfg := .verified lim)] at h
      cases hm : reduceProjCore (.verified lim) env sn i c with
      | some m =>
        simp only [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        have hP : LProg (.verified lim) eager env (.proj sn i pe) m s s₁ := by
          refine .of_head_cold hnh hs₁ he ho ?_ ?_ (fun d' hd' => ?_) (fun d' hd' => .proj (.trans
            (whnf_depth_inv henv (proj_ws hd').to_wscopedB hwp.to_wscopedB) hc) hm)
          · exact reduceProjCore_pres (WScoped d) (fun hx => hx.getAppArgs)
              (fun hl => WScoped.of_not_hasFvar (litProj?_closed hl).1) hm hwc
          · exact reduceProjCore_bounded hm (whnf_looseBVars henv hc hbp)
          · have hw' : WScoped d' pe := by simpa [WScoped] using hd'
            have hc' : whnf (.verified lim) eager env d' pe = .ok c := by
              rw [whnf_depth_inv henv hw'.to_wscopedB hwp.to_wscopedB]; exact hc
            exact reduceProjCore_pres (WScoped d') (fun hx => hx.getAppArgs)
              (fun hl => WScoped.of_not_hasFvar (litProj?_closed hl).1) hm (whnf_WScoped henv hc' hw')
        exact ⟨hP.res, fun _ h => by cases h; exact .inl hP, fun _ =>
          run_bind.mpr ⟨false, s, rfl, run_bind.mpr ⟨c, s₁, h₁', by
            rw [reduceProjCoreF_eq (cfg := .verified lim)]; simp only [hm]; rfl⟩⟩⟩
      | none =>
        simp only [hm] at h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        exact ⟨.wait (.of_cold hnh hs₁) he.ok, (fun _ h => nomatch h), fun _ =>
          run_bind.mpr ⟨false, s, rfl, run_bind.mpr ⟨c, s₁, h₁', by
            rw [reduceProjCoreF_eq (cfg := .verified lim)]; simp only [hm]; rfl⟩⟩⟩
  | letE t v b =>
    simp only at h ⊢
    obtain ⟨x, s₁, h₁, h⟩ := run_bind.mp h
    have hws : WScoped d (.letE (unspec s.loops.specs t) (unspec s.loops.specs v) (unspec s.loops.specs b)) :=
      he.ws
    have hvok : ∀ x ∈ [v], SpecOK s.loops.specs x 0 := fun x hx => by
      rw [List.mem_singleton.mp hx]; exact he.ok.2.1
    have hP : LProg (.verified lim) eager env (.letE t v b) (b.instantiateLift [v]) s s := by
      refine .of (.refl hs) he.ok (.instantiateLift hvok 0 he.ok.2.2) ?_
      rw [unspec_instantiateLift hs.loops.outs hvok 0 he.ok.2.2]
      exact (OpenStep.zeta _ _ _).prog
    cases ho : isOpen v with
    | true =>
      simp only [ho, ↓reduceIte] at h₁
      obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
      split at h
      · rename_i hbt
        have hspd := hb.mp hbt
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        rw [instantiateLiftC_spec]
        exact ⟨hP.res, fun _ h => by cases h; exact .inl hP, fun hn => absurd hspd hn⟩
      · rename_i hbf
        have hnh : ¬ HasSpecs s := fun h => hbf (hb.mpr h)
        have := isOpen_false.mp (hh.resolve_left hnh)
        simp only [looseBVarsBounded, Bool.and_eq_true] at this
        rw [isOpen_false.mpr this.1.2] at ho; exact nomatch ho
    | false =>
      simp only [ho, Bool.false_eq_true, ↓reduceIte] at h₁
      obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hbv := isOpen_false.mp ho
      obtain ⟨e', s₁, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      have hrun := h₂
      rw [inst1M_eq] at h₂
      obtain ⟨rfl, rfl⟩ := run_pure.mp h₂
      rw [← instantiate1_closed hbv] at hP
      exact ⟨hP.res, fun _ h => by cases h; exact .inl hP, fun _ => run_bind.mpr ⟨false, s, rfl,
        run_bind.mpr ⟨_, s, hrun, rfl⟩⟩⟩
  | bvar i =>
    simp only at h ⊢
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
    split at h
    · rename_i hbt
      have hspd := hb.mp hbt
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact ⟨.refl hs he.ok, (fun _ h => nomatch h), fun hn => absurd hspd hn⟩
    · exact absurd h run_throw

/-! ## The loop -/

/-- A key that waits for the answer of the chain, now at `e`. -/
structure KeyOK (lim : Nat) (eager : Bool) (env : Env) (e : Expr) (s : CState) (k : Expr) : Prop where
  ok : SpecOK s.loops.specs k 0
  inLoop : InLoop s k
  le : OpenLe (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs k) (unspec s.loops.specs e)
  mark : MarkHead s.loops.specs e → e = k ∨
    OpenProg (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs k) (unspec s.loops.specs e)

theorem KeyOK.self {e : Expr} {s : CState} (he : SpecOK s.loops.specs e 0) (hh : InLoop s e) :
    KeyOK lim eager env e s e := ⟨he, hh, .refl _, fun _ => .inl rfl⟩

theorem KeyOK.step {e e' k : Expr} {s s' : CState} (hk : KeyOK lim eager env e s k)
    (hs : CSOK (.verified lim) eager env s) (he : SpecOK s.loops.specs e 0)
    (h : LRes (.verified lim) eager env AnyArgs e e' s s') : KeyOK lim eager env e' s' k := by
  have nv : ∀ {R : Nat → Expr → Expr → Prop} {q : Expr},
      OpenRel R (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs k) q →
      OpenRel R (.verified lim) eager env s'.loops.natVar AnyArgs (unspec s'.loops.specs k) q := fun h' => by
    rw [unspec_grow h.step.le hk.ok]
    rcases hk.inLoop with hh | ho
    · rwa [h.step.nv hh]
    · exact h'.nv_closed (unspec_bounded hs.loops.outs hk.ok (isOpen_false.mp ho))
  refine ⟨hk.ok.grow h.step.le, hk.inLoop.imp h.step.hasSpecs id, nv (hk.le.trans (h.le' he)), fun hm => ?_⟩
  rcases h.mark he hm with rfl | hp
  · rw [unspec_grow h.step.le he]
    exact (hk.mark (hm.of_grow h.step.le he)).imp id nv
  · exact .inr (nv (hk.le.trans_prog hp))

theorem MemoLe.nv_closed {nv nv' : Option Nat} {A : Nat → Prop} {k v : Expr}
    (h : MemoLe (.verified lim) eager env S nv A k v) (hc : (unspec S k).looseBVarsBounded 0 = true) :
    MemoLe (.verified lim) eager env S nv' A k v :=
  ⟨h.key, h.val, h.le.nv_closed hc, fun hm => (h.mark hm).imp id (·.nv_closed hc)⟩

theorem LoopOK.storeCore {l : LoopState} (hl : LoopOK (.verified lim) eager env l) {k v : Expr}
    (h : MemoLe (.verified lim) eager env l.specs l.natVar AnyArgs k v) :
    LoopOK (.verified lim) eager env (l.storeCore k v) := by
  unfold LoopState.storeCore
  split
  · refine { hl with openCoreC := fun k' v' h' => ?_ }
    simp only [Std.HashMap.getElem?_insert] at h'
    split at h'
    · rename_i heq
      obtain rfl := eq_of_beq heq
      obtain rfl := Option.some.inj h'
      exact h
    · exact hl.openCoreC k' v' h'
  · rename_i ho
    have hc := isOpen_false.mp (by simpa using ho)
    refine { hl with coreC := fun k' v' h' => ?_ }
    simp only [Std.HashMap.getElem?_insert] at h'
    split at h'
    · rename_i heq
      obtain rfl := eq_of_beq heq
      obtain rfl := Option.some.inj h'
      exact ⟨hc, h.nv_closed (unspec_bounded hl.outs h.key hc)⟩
    · exact hl.coreC k' v' h'

theorem LoopOK.storePend {v : Expr} : ∀ (pend : List Expr) {l : LoopState}, LoopOK (.verified lim) eager env l →
    (∀ k ∈ pend, MemoLe (.verified lim) eager env l.specs l.natVar AnyArgs k v) →
    LoopOK (.verified lim) eager env (pend.foldl (fun l k => l.storeCore k v) l) ∧
      (pend.foldl (fun l k => l.storeCore k v) l).specs = l.specs ∧
      (pend.foldl (fun l k => l.storeCore k v) l).natVar = l.natVar
  | [], l, hl, _ => ⟨hl, rfl, rfl⟩
  | k :: pend, l, hl, h => by
    obtain ⟨h₁, h₂⟩ := storeCore_specs l k v
    obtain ⟨h₃, h₄, h₅⟩ := LoopOK.storePend pend (l := l.storeCore k v)
      (hl.storeCore (h k (.head _))) fun k' hk' => by rw [h₁, h₂]; exact h k' (.tail _ hk')
    exact ⟨h₃, h₄.trans h₁, h₅.trans h₂⟩

/-- Storing the keys of a chain where no recursor is specialised. -/
theorem storeChain_cold {pend pendC : List Expr} {v : Expr} {u : Unit} {s s' : CState} (hn : ¬ HasSpecs s)
    (h : storeChainI .loops pend pendC v s = .ok (u, s')) :
    storeChainI .full pend pendC v s = .ok (u, s') ∧ ¬ HasSpecs s' := by
  unfold storeChainI at h ⊢
  cases hp : pend.isEmpty with
  | true =>
    simp only [hp, Bool.or_true, ↓reduceIte] at h ⊢
    obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨rfl, hn⟩
  | false =>
    simp only [hp, CoreAt.isCheap, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
    rw [ite_eq_right (fun h => hn (hb.mp h))] at h
    refine ⟨run_bind.mpr ⟨false, s, rfl, h⟩, ?_⟩
    have h' := Except.ok.inj h
    injection h' with _ h'
    rw [← h']; exact hn

/-- Storing the keys of a chain that has ended with `v`. -/
theorem storeChain_run {pend pendC : List Expr} {v : Expr} {u : Unit} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hv : SpecOK s.loops.specs v 0)
    (hp : ∀ k ∈ pend, KeyOK lim eager env v s k) (h : storeChainI .loops pend pendC v s = .ok (u, s')) :
    LStep (.verified lim) eager env s s' ∧ s'.loops.specs = s.loops.specs := by
  unfold storeChainI at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, rfl⟩
  obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
  rw [ite_eq_left (hb.mpr hh)] at h
  obtain rfl := run_modifyLoops.mp h
  obtain ⟨h₁, h₂, h₃⟩ := LoopOK.storePend pend hs.loops fun k hk => ⟨(hp k hk).ok, hv, (hp k hk).le, (hp k hk).mark⟩
  exact ⟨⟨hs.setLoops h₁, by show SpecsLe _ _; rw [h₂]; exact .refl _, fun _ => h₃⟩, h₂⟩

/-- **`whnfCore`'s loop inside `whnf`'s.** -/
theorem whnfCoreLoop_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀) :
    ∀ (pend pendC : List Expr) (e : Expr) {v : Expr} {s s' : CState},
    CSOK (.verified lim) eager env s → InLoop s e → LTm s.loops.specs d e →
    (∀ k ∈ pend, KeyOK lim eager env e s k) →
    whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d pend pendC e s = .ok (v, s') →
    (HasSpecs s' → LRes (.verified lim) eager env AnyArgs e v s s') ∧
      (¬ HasSpecs s' → ¬ HasSpecs s ∧
        whnfCoreLoopI .verified (mkFEnv env) r₀ .full d pend pendC e s = .ok (v, s')) := by
    -- the run outside the loops is the finished loop's, so the claim is admissible
    refine whnfCoreLoopI.fixpoint_induct .verified (mkFEnv env) r₀ .loops d
      (fun f => ∀ pend pendC e {v s s'}, CSOK (.verified lim) eager env s → InLoop s e →
        LTm s.loops.specs d e → (∀ k ∈ pend, KeyOK lim eager env e s k) →
        f pend pendC e s = .ok (v, s') →
        (HasSpecs s' → LRes (.verified lim) eager env AnyArgs e v s s') ∧
          (¬ HasSpecs s' → ¬ HasSpecs s ∧
            whnfCoreLoopI .verified (mkFEnv env) r₀ .full d pend pendC e s = .ok (v, s'))) ?_ ?_
    · exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
        admissible_pi_apply _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
        admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
        admissible_pi _ fun _ => admissible_pi _ fun _ => CheckCM.admissible_run _ _ _
    intro f ihf pend pendC e v s s' hs hh he hp h
    rw [whnfCoreLoopI.eq_def]
    simp only at h ⊢
    split at h
    · -- an easy case
      rename_i heasy
      rw [ite_eq_left heasy]
      obtain ⟨u, s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      by_cases spd : HasSpecs s
      · obtain ⟨hst, hsp⟩ := storeChain_run hs spd he.ok hp h₁
        exact ⟨fun _ => .of hst he.ok (he.ok.grow hst.le) (by rw [hsp]; exact .refl _) fun _ => .inl rfl,
          fun hn => absurd (hst.hasSpecs spd) hn⟩
      · obtain ⟨h₂, h₃⟩ := storeChain_cold spd h₁
        exact ⟨fun h => absurd h h₃, fun _ => ⟨spd, run_bind.mpr ⟨u, s₁, h₂, rfl⟩⟩⟩
    rename_i heasy
    rw [ite_eq_right heasy]
    obtain ⟨o, s₁, h₁, h⟩ := run_bind.mp h
    -- the memo
    have hlook : s = s₁ ∧ (¬ HasSpecs s → (if whnfCoreKeyC e.getAppFn e then whnfCoreLookupI .full e else pure none) s =
        .ok (o, s₁)) ∧ (HasSpecs s → ∀ x, o = some x → LRes (.verified lim) eager env AnyArgs e x s s) := by
      split at h₁
      rotate_left
      · rename_i hk
        obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
        exact ⟨rfl, fun _ => by rw [ite_eq_right hk]; rfl, fun _ _ h => nomatch h⟩
      rename_i hk
      rw [ite_eq_left hk]
      unfold whnfCoreLookupI at h₁
      replace h₁ := run_get_bind.mp h₁
      by_cases spd : HasSpecs s
      · have hne : s.loops.specs.isEmpty = false := Array.isEmpty_eq_false_iff.mpr spd
        simp only [CoreAt.inLoops, CoreAt.isCheap, hne, Bool.not_false, Bool.and_self, ↓reduceIte,
          Bool.false_eq_true] at h₁
        split at h₁
        · obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
          refine ⟨rfl, fun hn => absurd spd hn, fun _ x hx => ⟨.refl hs, ?_⟩⟩
          exact hs.loops.openCoreC e x hx
        · rename_i ho
          have hcl := isOpen_false.mp (by simpa using ho)
          have hucl := unspec_bounded hs.loops.outs he.ok hcl
          cases hm : s.loops.coreC[e]? with
          | some x =>
            simp only [hm] at h₁
            obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
            refine ⟨rfl, fun hn => absurd spd hn, fun _ y hy => ⟨.refl hs, ?_⟩⟩
            obtain rfl := Option.some.inj hy
            have := (hs.loops.coreC e x hm).2
            exact this.nv_closed hucl
          | none =>
            simp only [hm] at h₁
            obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
            refine ⟨rfl, fun hn => absurd spd hn, fun _ x hx => ?_⟩
            split at hx
            · exact nomatch hx
            rename_i hms
            have hself : unspec s.loops.specs e = e := unspecL_of_not_mentions (by simpa using hms) []
            have hw := he.ws
            rw [hself] at hw
            have hrun := hs.whnfCore_hit hx hw
            rw [whnfCore_def] at hrun
            have hwx := whnfCore_WScoped henv hrun hw
            refine .of (.refl hs) he.ok (SpecOK_WScoped hwx 0) ?_ fun hm =>
              absurd hm (not_markHead (specNum?_WScoped hwx.getAppFn))
            rw [hself, unspec_WScoped hwx]
            exact .of_whnfCore_at henv hcl (whnfCore_looseBVars henv hrun hcl) hw hrun
      · have hem : s.loops.specs.isEmpty = true := by rw [Classical.not_not.mp spd]; rfl
        simp only [CoreAt.inLoops, CoreAt.isCheap, hem, Bool.not_true, Bool.and_false, ↓reduceIte,
          Bool.false_eq_true] at h₁
        have h₂ := h₁
        obtain ⟨-, rfl⟩ := run_pure.mp h₁
        exact ⟨rfl, fun _ => run_get_bind.mpr h₂, fun h => absurd h spd⟩
    obtain ⟨rfl, hcold, hspd⟩ := hlook
    cases o with
    | some x =>
      simp only at h
      obtain ⟨u, s₁, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      by_cases spd : HasSpecs s
      · have hr := hspd spd x rfl
        obtain ⟨hst, hsp⟩ := storeChain_run hs spd hr.memo.val (fun k hk => (hp k hk).step hs he.ok hr) h₂
        refine ⟨fun _ => .of hst he.ok (hr.memo.val.grow hst.le) ?_ ?_, fun hn => absurd (hst.hasSpecs spd) hn⟩
        · rw [hsp]; exact hr.le' he.ok
        · rw [hsp]; exact hr.mark he.ok
      · have hc := hcold spd
        have hst := storeChain_cold spd h₂
        exact ⟨fun h => absurd h hst.2, fun _ => ⟨spd, run_bind.mpr ⟨some x, s, hc, by
          simp only; exact run_bind.mpr ⟨u, s₁, hst.1, rfl⟩⟩⟩⟩
    | none =>
      simp only at h
      obtain ⟨r, s₁, h₂, h⟩ := run_bind.mp h
      have hS := whnfCoreStep_run henv ih il hs hh he h₂
      have hin := hS.res.inLoop hs he.ok hh
      have hl := hS.res.ltm he
      have hpush : ∀ b, ∀ k ∈ pushKey b e pend, KeyOK lim eager env (stepTerm r) s₁ k := by
        intro b k hk
        unfold pushKey at hk
        split at hk
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact (KeyOK.self he.ok hh).step hs he.ok hS.res
          · exact (hp k hk).step hs he.ok hS.res
        · exact (hp k hk).step hs he.ok hS.res
      cases r with
      | done w =>
        simp only at h
        obtain ⟨u, s₂, h₃, h⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        by_cases spd : HasSpecs s₁
        · obtain ⟨hst, hsp⟩ := storeChain_run hS.res.step.ok spd hS.res.memo.val (hpush _) h₃
          refine ⟨fun _ => .of (hS.res.step.trans hst) he.ok (hS.res.memo.val.grow hst.le) ?_ ?_,
            fun hn => absurd (hst.hasSpecs spd) hn⟩
          · rw [hsp]; exact hS.res.le' he.ok
          · rw [hsp]; exact hS.res.mark he.ok
        · obtain ⟨h₄, h₅⟩ := storeChain_cold spd h₃
          have hn₀ : ¬ HasSpecs s := fun h => spd (hS.res.step.hasSpecs h)
          exact ⟨fun h => absurd h h₅, fun _ => ⟨hn₀, run_bind.mpr ⟨none, s, hcold hn₀,
            run_bind.mpr ⟨.done w, s₁, hS.full spd, run_bind.mpr ⟨u, s₂, h₄, rfl⟩⟩⟩⟩⟩
      | cont w =>
        simp only at h
        obtain ⟨h₄, h₅⟩ := ihf _ _ w hS.res.step.ok hin hl (hpush _) h
        refine ⟨fun hh' => hS.res.trans (h₄ hh') hs he.ok hh, fun hn => ?_⟩
        obtain ⟨hn₁, h₆⟩ := h₅ hn
        have hn₀ : ¬ HasSpecs s := fun h => hn₁ (hS.res.step.hasSpecs h)
        exact ⟨hn₀, run_bind.mpr ⟨none, s, hcold hn₀, run_bind.mpr ⟨.cont w, s₁, hS.full hn₁, h₆⟩⟩⟩

/-- **`whnfCore` inside `whnf`'s loop.** -/
theorem whnfCoreLoops_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀)
    {e v : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e)
    (he : LTm s.loops.specs d e)
    (h : whnfCoreBodyI .verified (mkFEnv env) r₀ .loops d e s = .ok (v, s')) :
    LRes (.verified lim) eager env AnyArgs e v s s' ∧
      (¬ HasSpecs s' → whnfCoreBodyI .verified (mkFEnv env) r₀ .full d e s = .ok (v, s')) := by
  simp only [whnfCoreBodyI.eq_def] at h ⊢
  obtain ⟨h₁, h₂⟩ := whnfCoreLoop_run henv ih il [] [] e hs hh he (by simp) h
  refine ⟨?_, fun hn => (h₂ hn).2⟩
  by_cases hh' : HasSpecs s'
  · exact h₁ hh'
  · -- outside the loops: the plain simulation
    obtain ⟨hn, hrun⟩ := h₂ hh'
    have ho := hh.resolve_left hn
    have hw := he.ws
    rw [unspec_cold hn] at hw
    have hrun' : whnfCoreBodyI .verified (mkFEnv env) r₀ (.ofCheap false) d e s = .ok (v, s') := by
      rw [whnfCoreBodyI.eq_def]; exact hrun
    obtain ⟨hs', hc, hwv⟩ := run_spec (whnfCoreBodyC_spec ih henv false hs hw) hrun'
    have hc : whnfCore (.verified lim) eager env d e = .ok v := hc
    have hbe := isOpen_false.mp ho
    refine .of (.of_cold hn hs') he.ok (SpecOK_WScoped hwv 0) ?_ fun hm =>
      absurd hm (not_markHead (specNum?_WScoped hwv.getAppFn))
    rw [unspec_cold hn, unspec_WScoped hwv]
    exact .of_whnfCore_at henv hbe (whnfCore_looseBVars henv hc hbe) hw hc

end ConLeche.Cached
