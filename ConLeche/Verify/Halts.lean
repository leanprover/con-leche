module

public import ConLeche.Verify.BetaSpine
import ConLeche.Kernel.CoreOrder
import ConLeche.Verify.InferLemmas

public section

/-!
# The head-normalisation loop halts where `whnfCore` answers

`whnfCore` recurses argument by argument; the cached loop takes a whole spine at each step
(`whnfCoreStepW`).  Here: over any record `G` of answers, where `whnfCore`'s body answers, the loop's
steps come to an end.  `Halts` is that, and the statement that goes through an induction on the pure
knot is about spines (`Reaches`): where `e` reaches `v`, the loop halts on `e` applied to any
arguments on which it halts for `v`.
-/

namespace ConLeche
open Expr
open Lean.Order

/-- The loop's steps from `e` come to an end. -/
inductive Halts (cfg : CoreConfig) (G : CoreFns) (env : Env) (c : Bool) (d : Nat) : Expr → Prop
  | done {e v : Expr} (h : whnfCoreStepW cfg G env c d e = .ok (.done v)) :
      Halts cfg G env c d e
  | cont {e e' : Expr} (h : whnfCoreStepW cfg G env c d e = .ok (.cont e'))
      (h' : Halts cfg G env c d e') : Halts cfg G env c d e

/-- The loop halts after this step. -/
@[expose] def StepHalts (cfg : CoreConfig) (G : CoreFns) (env : Env) (c : Bool) (d : Nat) : WhnfStep → Prop
  | .done _ => True
  | .cont e => Halts cfg G env c d e

/-- **A head normal form**, as `whnfCore` builds one: an application's function is one, and its ι
step does not fire; nor does a projection. -/
inductive HeadNF (cfg : CoreConfig) (G : CoreFns) (env : Env) (c : Bool) (d : Nat) : Expr → Prop
  | sort (u) : HeadNF cfg G env c d (.sort u)
  | fvar (i ty) : HeadNF cfg G env c d (.fvar i ty)
  | forallE (ty b) : HeadNF cfg G env c d (.forallE ty b)
  | lam (ty b) : HeadNF cfg G env c d (.lam ty b)
  | const (n us) : HeadNF cfg G env c d (.const n us)
  | lit (l) : HeadNF cfg G env c d (.lit l)
  | app {f a : Expr} (hf : HeadNF cfg G env c d f) (hl : ∀ ty b, f ≠ .lam ty b)
      (hi : iotaRec cfg G env d (.app f a) = .ok none) : HeadNF cfg G env c d (.app f a)
  | proj {sn : Name} {i : Nat} {pe w : Expr}
      (hw : (if c then G.whnfCore true d pe else G.whnf d pe) = .ok w)
      (hr : reduceProjCore cfg env sn i w = none) : HeadNF cfg G env c d (.proj sn i pe)

/-- `e` reaches the head normal form `v`: whatever the arguments, the loop halts on `e` applied to
them where it halts on `v` applied to them. -/
structure Reaches (cfg : CoreConfig) (G : CoreFns) (env : Env) (c : Bool) (d : Nat) (e v : Expr) : Prop where
  nf : HeadNF cfg G env c d v
  halts : ∀ args, Halts cfg G env c d (mkAppN v args) → Halts cfg G env c d (mkAppN e args)

section
variable {cfg : CoreConfig} {G : CoreFns} {env : Env} {c : Bool} {d : Nat}

private theorem bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    ((Except.ok a : CheckM α) >>= f) = f a := rfl

theorem Halts.of_step {e : Expr} {st : WhnfStep}
    (h : whnfCoreStepW cfg G env c d e = .ok st) (hs : StepHalts cfg G env c d st) :
    Halts cfg G env c d e := by
  cases st with
  | done v => exact .done h
  | cont e' => exact .cont h hs

theorem Halts.step {e : Expr} (h : Halts cfg G env c d e) :
    ∃ st, whnfCoreStepW cfg G env c d e = .ok st ∧ StepHalts cfg G env c d st := by
  cases h with
  | done h => exact ⟨_, h, trivial⟩
  | cont h h' => exact ⟨_, h, h'⟩

private theorem ok_of_le {α : Type} {x y : CheckM α} (h : x ⊑ y) {v : α} (hx : x = .ok v) :
    y = .ok v := by
  cases h with
  | bot => exact nomatch hx
  | refl => exact hx

private theorem idMono : monotone (fun r : CoreFns => r) := fun _ _ h => h

/-- What the argument asks of the record: its answers are the pure core's, and `whnfCore` answers
where the loop halts. -/
structure HaltsRec (cfg : CoreConfig) (G : CoreFns) (eager : Bool) (env : Env) : Prop where
  le : G ⊑ pureFns cfg eager env
  core : ∀ {c d e}, Halts cfg G env c d e → ∃ v, G.whnfCore c d e = .ok v

variable {eager : Bool}

theorem HaltsRec.val (hG : HaltsRec cfg G eager env) {e v : Expr} (h : G.whnfCore c d e = .ok v) :
    whnfCore cfg eager env d e c = .ok v :=
  ok_of_le (CoreFns.monotone_whnfCore_app _ idMono c d e _ _ hG.le) h

theorem HaltsRec.whnfVal (hG : HaltsRec cfg G eager env) {e v : Expr} (h : G.whnf d e = .ok v) :
    whnf cfg eager env d e = .ok v :=
  ok_of_le (CoreFns.monotone_whnf_app _ idMono d e _ _ hG.le) h

theorem HaltsRec.iotaVal (hG : HaltsRec cfg G eager env) {e : Expr} {o : Option Expr}
    (h : iotaRec cfg G env d e = .ok o) :
    iotaRec cfg (pureFns cfg eager env) env d e = .ok o :=
  ok_of_le (iotaRec.record_monotone _ cfg _ idMono env d e _ _ hG.le) h

/-- A head normal form is its own `whnfCore`. -/
theorem HeadNF.self (hG : HaltsRec cfg G eager env) {v : Expr} (h : HeadNF cfg G env c d v) :
    whnfCore cfg eager env d v c = .ok v := by
  induction h with
  | @app f a hf hl hi ih =>
    rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, ih, ok_bind]
    unfold appStep
    split
    · exact absurd rfl (hl _ _)
    · rw [hG.iotaVal hi, ok_bind]; rfl
  | proj hw hr =>
    rw [whnfCore_unfold]
    cases c with
    | true =>
      simp only [↓reduceIte] at hw
      simp only [whnfCoreBody, whnfCore_def, ↓reduceIte]
      rw [hG.val hw, ok_bind, hr]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      simp only [whnfCoreBody, whnf_def, Bool.false_eq_true, ↓reduceIte]
      rw [hG.whnfVal hw, ok_bind, hr]; rfl
  | _ => rw [whnfCore_unfold]; rfl

private theorem stepW_proj (sn : Name) (i : Nat) (pe : Expr) :
    whnfCoreStepW cfg G env c d (.proj sn i pe) =
      (if c then G.whnfCore true d pe else G.whnf d pe) >>= fun w =>
        match reduceProjCore cfg env sn i w with
        | some m => pure (.cont m)
        | none => pure (.done (.proj sn i pe)) := by
  cases c <;> rfl

private theorem body_proj (sn : Name) (i : Nat) (pe : Expr) :
    whnfCoreBody cfg G env c d (.proj sn i pe) =
      (if c then G.whnfCore true d pe else G.whnf d pe) >>= fun w =>
        match reduceProjCore cfg env sn i w with
        | some m => G.whnfCore c d m
        | none => pure (.proj sn i pe) := by
  cases c <;> rfl

/-- The head of a head normal form, on which the loop stops at once. -/
theorem HeadNF.head {v : Expr} (h : HeadNF cfg G env c d v) :
    Halts cfg G env c d v.getAppFn ∧ HeadNF cfg G env c d v.getAppFn := by
  induction h with
  | app hf hl hi ih => exact ih
  | @proj sn i pe w hw hr =>
    refine ⟨.done (v := .proj sn i pe) ?_, .proj hw hr⟩
    show whnfCoreStepW cfg G env c d (.proj sn i pe) = _
    rw [stepW_proj, hw, ok_bind, hr]; rfl
  | sort => exact ⟨.done rfl, .sort _⟩
  | fvar => exact ⟨.done rfl, .fvar _ _⟩
  | forallE => exact ⟨.done rfl, .forallE _ _⟩
  | lam => exact ⟨.done rfl, .lam _ _⟩
  | const => exact ⟨.done rfl, .const _ _⟩
  | lit => exact ⟨.done rfl, .lit _⟩

theorem HeadNF.headVal (hG : HaltsRec cfg G eager env) {v : Expr} (h : HeadNF cfg G env c d v) :
    G.whnfCore c d v.getAppFn = .ok v.getAppFn := by
  obtain ⟨w, hw⟩ := hG.core h.head.1
  have := hG.val hw
  rw [h.head.2.self hG] at this
  cases this
  exact hw

/-- The spine loop passes over a head normal form's own arguments. -/
theorem HeadNF.whnfAppW {v : Expr} (h : HeadNF cfg G env c d v) (args : List Expr) :
    whnfAppW cfg G env d v.getAppFn (v.getAppArgs ++ args) = whnfAppW cfg G env d v args := by
  induction h generalizing args with
  | @app f a hf hl hi ih =>
    rw [getAppFn, getAppArgs, List.append_assoc, ih, List.singleton_append,
      whnfAppW_ne_lam _ _ _ hl, hi, ok_bind]
  | _ => rfl

private theorem stepW_mkAppN {h : Expr} (hh : h.getAppFn = h ∧ h.getAppArgs = []) {args : List Expr}
    (ha : args ≠ []) :
    whnfCoreStepW cfg G env c d (mkAppN h args) =
      G.whnfCore c d h >>= fun v => ConLeche.whnfAppW cfg G env d v args := by
  have h1 : (mkAppN h args).getAppFn = h := by rw [getAppFn_mkAppN, hh.1]
  have h2 : (mkAppN h args).getAppArgs = args := by rw [getAppArgs_mkAppN, hh.2]; rfl
  cases hm : mkAppN h args with
  | app f a => rw [whnfCoreStepW, ← hm, h1, h2]
  | _ =>
    rw [hm] at h2
    exact absurd h2.symm ha

/-- The step on a head normal form applied to arguments is the spine loop at it. -/
theorem HeadNF.step (hG : HaltsRec cfg G eager env) {v : Expr} (h : HeadNF cfg G env c d v)
    {args : List Expr} (ha : args ≠ []) :
    whnfCoreStepW cfg G env c d (mkAppN v args) = ConLeche.whnfAppW cfg G env d v args := by
  have hne : v.getAppArgs ++ args ≠ [] := by simp [ha]
  have hh : v.getAppFn.getAppFn = v.getAppFn ∧ v.getAppFn.getAppArgs = [] := by
    clear hG h hne
    induction v with
    | app f a ih _ => exact ih
    | _ => exact ⟨rfl, rfl⟩
  have := stepW_mkAppN (cfg := cfg) (G := G) (env := env) (c := c) (d := d) hh hne
  rw [Expr.mkAppN_append, mkAppN_getApp, h.headVal hG, ok_bind, h.whnfAppW] at this
  exact this

/-- A head normal form: the loop halts. -/
theorem HeadNF.halts (hG : HaltsRec cfg G eager env) {v : Expr} (h : HeadNF cfg G env c d v) :
    Halts cfg G env c d v := by
  cases h with
  | @app f a hf hl hi =>
    have := hf.step hG (args := [a]) (by simp)
    rw [whnfAppW_ne_lam _ _ _ hl, hi, ok_bind, whnfAppW_nil] at this
    exact .done this
  | proj hw hr => exact (HeadNF.proj hw hr).head.1
  | _ => exact .done rfl

/-! ### β -/

private theorem lam_step (hG : HaltsRec cfg G eager env) (ty body a : Expr) (rest : List Expr) :
    whnfCoreStepW cfg G env c d (mkAppN (.lam ty body) (a :: rest)) =
      betaPeelW cfg G env d body [a] rest := by
  rw [(HeadNF.lam ty body).step hG (by simp), whnfAppW_lam]

private theorem betaPeelW_cont (t : Expr) (acc args : List Expr) :
    ∃ x, betaPeelW cfg G env d t acc args = .ok (.cont x) := by
  induction args generalizing t acc with
  | nil => exact ⟨_, betaPeelW_nil ..⟩
  | cons a args ih =>
    by_cases hl : ∃ ty b, t = Expr.lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [betaPeelW_lam]; exact ih ..
    · exact ⟨_, betaPeelW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩) ..⟩

/-- The bulk β step and the steps binder by binder halt alike. -/
private theorem beta_iff (hG : HaltsRec cfg G eager env) : ∀ (args : List Expr) (t : Expr)
    (acc : List Expr) (x : Expr), betaPeelW cfg G env d t acc args = .ok (.cont x) →
    (Halts cfg G env c d (mkAppN (t.instantiateList acc) args) ↔ Halts cfg G env c d x)
  | [], t, acc, x, h => by
    rw [betaPeelW_nil] at h
    cases h; exact Iff.rfl
  | b :: rest, t, acc, x, h => by
    by_cases hl : ∃ ty b, t = Expr.lam ty b
    · obtain ⟨ty, B, rfl⟩ := hl
      rw [betaPeelW_lam] at h
      have h1 := beta_iff hG rest B (b :: acc) x h
      -- the step on the instantiated lambda-expression
      obtain ⟨y, hy⟩ := betaPeelW_cont (G := G) (env := env) (d := d) (B.instantiateList acc 1) [b] rest
      have h2 := beta_iff hG rest _ _ y hy
      rw [instList_single, ← instList_cons0] at h2
      have h3 := lam_step (c := c) (d := d) hG (ty.instantiateList acc) (B.instantiateList acc 1) b rest
      rw [hy, ← instList_lam] at h3
      refine Iff.trans ⟨fun h => ?_, fun h => .cont h3 h⟩ (h2.symm.trans h1)
      obtain ⟨st, hst, hh⟩ := h.step
      rw [h3] at hst; cases hst; exact hh
    · rw [betaPeelW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩)] at h
      cases h; exact Iff.rfl

theorem Halts.beta (hG : HaltsRec cfg G eager env) {ty body a : Expr} {args : List Expr}
    (h : Halts cfg G env c d (mkAppN (body.instantiate1 a) args)) :
    Halts cfg G env c d (mkAppN (.lam ty body) (a :: args)) := by
  obtain ⟨x, hx⟩ := betaPeelW_cont (G := G) (env := env) (d := d) body [a] args
  refine .cont ((lam_step hG ..).trans hx) ((beta_iff hG args body [a] x hx).mp ?_)
  rw [instList_single]; exact h

/-- The bulk β step takes all the leading λs that have an argument. -/
private theorem betaPeelW_min : ∀ (xs : List Expr) (t : Expr) (acc : List Expr),
    betaPeelW cfg G env d t acc xs = .ok (.cont (mkAppN
      ((t.lamBody (min t.leadingLams xs.length)).instantiateList
        ((xs.take (min t.leadingLams xs.length)).reverse ++ acc))
      (xs.drop (min t.leadingLams xs.length))))
  | [], t, acc => by
    have h0 : t.lamBody 0 = t := by cases t <;> rfl
    rw [betaPeelW_nil, List.length_nil, Nat.min_zero, h0]; rfl
  | a :: xs, t, acc => by
    by_cases hl : ∃ ty b, t = Expr.lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [betaPeelW_lam, betaPeelW_min xs b (a :: acc)]
      simp [leadingLams, lamBody, Nat.succ_min_succ]
    · have h' : t.leadingLams = 0 ∧ t.lamBody 0 = t := by
        cases t <;> first | exact ⟨rfl, rfl⟩ | exact absurd ⟨_, _, rfl⟩ hl
      rw [betaPeelW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩), h'.1, Nat.zero_min, h'.2]; rfl

/-- **The β steps at the head are the loop's next step**: where the loop halts, it halts past them.
Of the record this asks only that a λ is its own head normal form. -/
theorem Halts.headBeta (hlam : ∀ ty b, G.whnfCore c d (.lam ty b) = .ok (.lam ty b)) {e : Expr}
    (hh : Halts cfg G env c d e) : Halts cfg G env c d e.headBeta := by
  unfold Expr.headBeta
  dsimp only
  split
  · exact hh
  rename_i hk
  obtain ⟨ty, b, hv⟩ : ∃ ty b, e.getAppFn = Expr.lam ty b := by
    cases hv : e.getAppFn <;> first | exact ⟨_, _, rfl⟩ | exact absurd (by rw [hv]; exact Nat.zero_min _) hk
  rw [← mkAppN_getApp e] at hh
  generalize e.getAppArgs = as at *
  rw [hv] at hh hk ⊢
  cases as with
  | nil => exact absurd (Nat.min_zero _) hk
  | cons a as =>
    have hs := stepW_mkAppN (cfg := cfg) (G := G) (env := env) (c := c) (d := d)
      (h := .lam ty b) ⟨rfl, rfl⟩ (args := a :: as) (by simp)
    rw [hlam, ok_bind, whnfAppW_lam, betaPeelW_min as b [a]] at hs
    obtain ⟨st, hst, hh⟩ := hh.step
    rw [hs] at hst
    cases hst
    simpa [leadingLams, lamBody, Nat.succ_min_succ, StepHalts] using hh

/-! ### The body -/

/-- A head that is no application, applied to arguments. -/
private theorem Halts.of_head (hG : HaltsRec cfg G eager env) {e v : Expr}
    (he : e.getAppFn = e ∧ e.getAppArgs = []) (hv : whnfCore cfg eager env d e c = .ok v)
    (hnf : HeadNF cfg G env c d v) (hh : Halts cfg G env c d e) {args : List Expr}
    (h : Halts cfg G env c d (mkAppN v args)) : Halts cfg G env c d (mkAppN e args) := by
  by_cases ha : args = []
  · subst ha; exact hh
  obtain ⟨w, hw⟩ := hG.core hh
  have := hG.val hw
  rw [hv] at this; cases this
  obtain ⟨st, hst, hs⟩ := h.step
  rw [hnf.step hG ha] at hst
  exact .of_step (by rw [stepW_mkAppN he ha, hw, ok_bind, hst]) hs

/-- **Where `whnfCore`'s body answers, its term reaches the answer**, if the record's `whnfCore`
answers do. -/
theorem reaches_of_body (hG : HaltsRec cfg G eager env) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {c d e v}, G'.whnfCore c d e = .ok v → Reaches cfg G env c d e v) {e v : Expr}
    (h : whnfCoreBody cfg G' env c d e = .ok v) : Reaches cfg G env c d e v := by
  have hval : whnfCore cfg eager env d e c = .ok v := by
    rw [whnfCore_unfold]
    exact ok_of_le (whnfCoreBody.record_monotone _ cfg _ idMono env c d e _ _
      (PartialOrder.rel_trans hle hG.le)) h
  cases e with
  | bvar => exact nomatch h
  | app f a =>
    simp only [whnfCoreBody] at h
    obtain ⟨f', hf', h⟩ := bind_ok h
    have hf := hG' hf'
    split at h
    · rename_i ty body
      have hb := hG' h
      exact ⟨hb.nf, fun args ha => hf.halts (a :: args) (.beta hG (hb.halts args ha))⟩
    · rename_i hl
      have hl : ∀ ty b, f' ≠ .lam ty b := hl
      obtain ⟨o, ho, h⟩ := bind_ok h
      have hio : iotaRec cfg G env d (.app f' a) = .ok o :=
        ok_of_le (iotaRec.record_monotone _ cfg _ idMono env d _ _ _ hle) ho
      cases o with
      | some e'' =>
        have hb := hG' h
        refine ⟨hb.nf, fun args ha => hf.halts (a :: args) (.cont ?_ (hb.halts args ha))⟩
        rw [hf.nf.step hG (by simp), whnfAppW_ne_lam _ _ _ hl, hio, ok_bind]; rfl
      | none =>
        cases h
        exact ⟨.app hf.nf hl hio, fun args ha => hf.halts (a :: args) ha⟩
  | letE ty w b =>
    have hb := hG' (e := b.instantiate1 w) h
    exact ⟨hb.nf, fun args ha => .of_head hG ⟨rfl, rfl⟩ hval hb.nf
      (.cont rfl (hb.halts [] (hb.nf.halts hG))) ha⟩
  | proj sn i pe =>
    rw [body_proj] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have hw : (if c then G.whnfCore true d pe else G.whnf d pe) = .ok w := by
      cases c with
      | true => exact ok_of_le (CoreFns.monotone_whnfCore_app _ idMono true d pe _ _ hle) hw
      | false => exact ok_of_le (CoreFns.monotone_whnf_app _ idMono d pe _ _ hle) hw
    cases hr : reduceProjCore cfg env sn i w with
    | some m =>
      rw [hr] at h
      have hb := hG' (e := m) h
      refine ⟨hb.nf, fun args ha => .of_head hG ⟨rfl, rfl⟩ hval hb.nf
        (.cont ?_ (hb.halts [] (hb.nf.halts hG))) ha⟩
      rw [stepW_proj, hw, ok_bind, hr]; rfl
    | none =>
      rw [hr] at h
      cases h
      exact ⟨.proj hw hr, fun _ ha => ha⟩
  | sort => cases h; exact ⟨.sort _, fun _ ha => ha⟩
  | fvar => cases h; exact ⟨.fvar _ _, fun _ ha => ha⟩
  | forallE => cases h; exact ⟨.forallE _ _, fun _ ha => ha⟩
  | lam => cases h; exact ⟨.lam _ _, fun _ ha => ha⟩
  | const => cases h; exact ⟨.const _ _, fun _ ha => ha⟩
  | lit => cases h; exact ⟨.lit _, fun _ ha => ha⟩

end

end ConLeche
