module

public import ConLeche.Kernel.TypeChecker
import ConLeche.Verify.BetaSpine
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstSpine
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.KnotInduct
import ConLeche.Verify.ExceptBind

public section

/-!
# When one term reduces as another: `WhnfLe`

`WhnfLe t q`: applied to any arguments, `t` has the answer of `q` under `whnf`, where `q` has one
that is good (`goodAnswer`).  This is what the partial evaluation of loops
(`ConLeche/Cached/LoopSpec.lean`) rests on: normalising the body of a rule once, and then
instantiating it, answers as instantiating the body does.  The pure core has no such step, so the
fact is about the pure core alone, and it is proved here:

* a step of `whnfCore` keeps the runs themselves (`whnfCore_mkAppN`, `whnf_of_core_eq`);
* `whnfCore`'s and `whnf`'s answers answer themselves (`whnfCore_idem`, `whnf_idem`);
* `WhnfLe` is a preorder, closed under application by its definition, and under projection
  (`WhnfLe.projArg`) and the major premise of a recursor (`iotaRec_of_major`).

*Good* leaves out the answers that are stuck on a major premise, a scrutinee or an unknown
constant: there `whnf` answers with the term as it was, which head-normalising it first changes.
-/

namespace ConLeche

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {d : Nat}

open Expr

/-- An answer of `whnf` that is not stuck: a sort, a `∀`, a λ, a literal, or a variable, a
constructor, a type former, an axiom, a theorem at the head of a spine. -/
@[expose] def goodAnswer (env : Env) (v : Expr) : Bool :=
  match v.getAppFn with
  | .sort _ | .forallE .. | .lam .. | .lit _ | .fvar .. => true
  | .const c _ =>
    match env.find? c with
    | some (.recInfo ..) | some (.defnInfo ..) | none => false
    | some _ => true
  | _ => false

/-- `t` has `q`'s good answers under `whnf`. -/
@[expose] def WhnfLe₀ (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  ∀ v, whnf cfg eager env d q = .ok v → goodAnswer env v = true → whnf cfg eager env d t = .ok v

/-- `t` has `q`'s good answers under `whnf`, applied to any arguments. -/
@[expose] def WhnfLe (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  ∀ args : List Expr, WhnfLe₀ cfg eager env d (mkAppN t args) (mkAppN q args)

theorem WhnfLe₀.refl (t : Expr) : WhnfLe₀ cfg eager env d t t := fun _ h _ => h

theorem WhnfLe₀.trans {t q r : Expr} (h₁ : WhnfLe₀ cfg eager env d t q)
    (h₂ : WhnfLe₀ cfg eager env d q r) : WhnfLe₀ cfg eager env d t r :=
  fun v h hg => h₁ v (h₂ v h hg) hg

theorem WhnfLe.zero {t q : Expr} (h : WhnfLe cfg eager env d t q) :
    WhnfLe₀ cfg eager env d t q := h []

theorem WhnfLe.app {t q : Expr} (h : WhnfLe cfg eager env d t q) (args : List Expr) :
    WhnfLe cfg eager env d (mkAppN t args) (mkAppN q args) := fun as => by
  rw [← Expr.mkAppN_append, ← Expr.mkAppN_append]; exact h _

/-! ## `whnf` reads a term through `whnfCore` -/

/-- `whnf`, by its first head normalisation. -/
theorem whnf_eq_bind (e : Expr) :
    whnf cfg eager env d e = whnfCore cfg eager env d e >>= fun e₁ =>
      reduceNat cfg (pureFns cfg eager env) env d e₁ >>= fun
        | some e₂ => if e₂.isLit then pure e₂ else whnf cfg eager env d e₂
        | none =>
          match unfoldDefinition env e₁ with
          | some e₂ => whnf cfg eager env d e₂
          | none => pure e₁ := by
  rw [whnf_unfold]; rfl

/-- **Terms with the same `whnfCore` have the same `whnf`.** -/
theorem whnf_of_core_eq {t q : Expr}
    (h : whnfCore cfg eager env d t = whnfCore cfg eager env d q) :
    whnf cfg eager env d t = whnf cfg eager env d q := by
  rw [whnf_eq_bind, h, ← whnf_eq_bind]

/-- Terms with the same `whnfCore` reduce alike, applied to any arguments. -/
theorem WhnfLe.of_core_eq {t q : Expr}
    (h : whnfCore cfg eager env d t = whnfCore cfg eager env d q) :
    WhnfLe cfg eager env d t q := fun args v hv _ => by
  rw [whnf_of_core_eq (whnfCore_mkAppN h args)]; exact hv

/-! ## Answers answer themselves -/

private theorem ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    ((Except.ok a : CheckM α) >>= f) = f a := rfl

private theorem appStep_ne_lam {r : CoreFns} {k : Expr → CheckM Expr} {w a : Expr}
    (hl : ∀ ty b, w ≠ .lam ty b) :
    appStep cfg r env d k w a = iotaRec cfg r env d (.app w a) >>= fun
      | some e'' => k e''
      | none => pure (.app w a) := by
  unfold appStep
  split
  · exact absurd rfl (hl _ _)
  · rfl

/-- **`whnfCore`'s answer is its own head normal form.** -/
theorem whnfCore_idem {e v : Expr} {c : Bool} (h : whnfCore cfg eager env d e c = .ok v) :
    whnfCore cfg eager env d v c = .ok v := by
  have key := knot_induct_le cfg env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → whnfCore cfg eager env d v c = .ok v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => CheckM.admissible_runs3 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun wc io dq inf wh ih _ _ _ _ hle eager d e c v h => by
      have hle := hle eager
      change whnfCoreBody cfg _ env c d e = .ok v at h
      cases e with
      | bvar => exact nomatch h
      | letE _ _ _ => exact ih eager _ _ _ _ (whnfCoreBody_letE_inv h)
      | app f a =>
        rw [whnfCoreBody_app] at h
        obtain ⟨f', hf, h⟩ := exceptBind_ok h
        have hf' := ih eager _ _ _ _ hf
        by_cases hl : ∃ ty b, f' = .lam ty b
        · obtain ⟨ty, b, rfl⟩ := hl
          exact ih eager _ _ _ _ h
        · rw [appStep_ne_lam (fun ty b h => hl ⟨ty, b, h⟩)] at h
          obtain ⟨_ | e'', hi, h⟩ := exceptBind_ok h
          · obtain rfl := Except.ok.inj h
            have hi := CheckM.ok_of_le
              (iotaRec.record_monotone _ cfg id Lean.Order.monotone_id env d (.app f' a) _ _ hle) hi
            simp only [id] at hi
            rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hf', ok_bind,
              appStep_ne_lam (fun ty b h => hl ⟨ty, b, h⟩), hi, ok_bind]
            rfl
          · exact ih eager _ _ _ _ h
      | proj sn i pe =>
        obtain ⟨e₂, hst, rfl | ⟨m, -, hk⟩⟩ := whnfCoreBody_proj_inv h
        · -- a stuck projection is its own answer, and the scrutinee's run is the knot's
          have h' := CheckM.ok_of_le (whnfCoreBody.record_monotone _ cfg id Lean.Order.monotone_id
            env c d (.proj sn i pe) _ _ hle) h
          rw [whnfCore_unfold]; exact h'
        · exact ih eager _ _ _ _ hk
      | _ => obtain rfl := Except.ok.inj h; rw [whnfCore_unfold]; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).1 _ _ _ _ h

/-- **`whnf`'s answer is its own weak head normal form.** -/
theorem whnf_idem {e v : Expr} (h : whnf cfg eager env d e = .ok v) :
    whnf cfg eager env d v = .ok v := by
  have key := knot_induct_le cfg env
    (fun _ _ => True) (fun eager wh => ∀ d e v, wh d e = .ok v → whnf cfg eager env d v = .ok v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun wc io dq inf wh _ _ _ _ ih hle eager d e v h => by
      obtain ⟨e₁, hwc, hcase⟩ := whnfStep_inv h
      rcases hcase with ⟨e₂, -, ⟨hl, rfl⟩ | hk⟩ | ⟨-, e₂, -, hk⟩ | ⟨hn, hu, rfl⟩
      · cases v <;> first
          | exact absurd hl Bool.false_ne_true
          | (rw [whnf_eq_bind, whnfCore_unfold]; rfl)
      · exact ih eager _ _ _ hk
      · exact ih eager _ _ _ hk
      · have hn := CheckM.ok_of_le
          (reduceNat.record_monotone _ cfg id Lean.Order.monotone_id env d v _ _ (hle eager)) hn
        rw [whnf_eq_bind, whnfCore_idem (CheckM.ok_of_le ((hle eager).1 _ _ _) hwc), ok_bind]
        simp only [id] at hn
        rw [hn, ok_bind, hu]; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).2.1 _ _ _ h

/-! ## Spines that do not reduce -/

/-- No ι step fires where the head is no recursor, or is applied past its major premise. -/
theorem iotaRec_none {r : CoreFns} {e : Expr}
    (h : ∀ c us cv mI rP isK rules, e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP isK rules) → e.getAppArgs.length ≠ mI + 1) :
    iotaRec cfg r env d e = .ok none := by
  unfold iotaRec
  split
  · rename_i c us hf
    split
    · rename_i cv mI rP isK rules hc
      rw [ite_eq_right (fun hh => h c us cv mI rP isK rules hf hc hh.1)]; rfl
    · rfl
  · rfl

/-- **A head normal form, applied to arguments none of whose prefixes is an ι-redex, is head
normal.** -/
theorem whnfCore_spine {v : Expr} {c : Bool} (hv : whnfCore cfg eager env d v c = .ok v)
    (hl : ∀ ty b, v ≠ .lam ty b) : ∀ (args : List Expr),
    (∀ as, as ≠ [] → as <+: args →
      iotaRec cfg (pureFns cfg eager env) env d (mkAppN v as) = .ok none) →
    whnfCore cfg eager env d (mkAppN v args) c = .ok (mkAppN v args)
  | [], _ => hv
  | a :: args, h => by
    refine whnfCore_spine (v := .app v a) ?_ (fun _ _ h => nomatch h) args (fun as _ hp => ?_)
    · rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hv, ok_bind, appStep_ne_lam hl,
        show Expr.app v a = mkAppN v [a] from rfl, h [a] (by simp) (by simp), ok_bind]; rfl
    · exact h (a :: as) (by simp) (by simpa using hp)

theorem whnfCore_ok_of_mkAppN {f v : Expr} {c : Bool} : ∀ {args : List Expr},
    whnfCore cfg eager env d (mkAppN f args) c = .ok v → ∃ w, whnfCore cfg eager env d f c = .ok w
  | [], h => ⟨v, h⟩
  | a :: args, h => by
    obtain ⟨w, hw⟩ := whnfCore_ok_of_mkAppN (f := .app f a) h
    rw [whnfCore_unfold] at hw
    obtain ⟨f', hf, -⟩ := whnfCoreBody_app_inv hw
    exact ⟨f', hf⟩

/-- `whnf` answers only what `whnfCore` answers. -/
theorem whnfCore_ok_of_whnf {e v : Expr} (h : whnf cfg eager env d e = .ok v) :
    ∃ w, whnfCore cfg eager env d e = .ok w := by
  rw [whnf_eq_bind] at h
  obtain ⟨w, hw, -⟩ := exceptBind_ok h
  exact ⟨w, hw⟩

/-! ## The operations computed on literals -/

/-- The operations `reduceNat` computes on literals, `Nat.succ` aside. -/
@[expose] def litOpNames : List Name :=
  [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName,
    natGcdName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
    byteArraySizeName, byteArrayGetAsNatName]

/-- **What the loops need of the environment**: the operations are definitions, where they are
stored, the truth values constructors without fields, and `Nat.succ` a constructor. -/
structure LoopEnv (env : Env) : Prop where
  ops : ∀ c ∈ litOpNames, ∀ ci, env.find? c = some ci → ∃ cv v h, ci = .defnInfo cv v h
  bools : ∀ c ∈ [boolTrueName, boolFalseName], ∀ ci, env.find? c = some ci →
    ∃ cv nP nF T, ci = .ctorInfo cv nP nF T ∧ cv.type.isForallE = false
  succ : ∀ ci, env.find? natSuccName = some ci → ∃ cv nP nF T, ci = .ctorInfo cv nP nF T
  zero : ∃ cv nP nF T, env.find? natZeroName = some (.ctorInfo cv nP nF T)

/-- `reduceNat` reads a spine of one or two arguments, headed by an operation or `Nat.succ`. -/
theorem reduceNat_none_of_head {r : CoreFns} {e : Expr}
    (h : ∀ c us, e.getAppFn = .const c us → c ∉ litOpNames ∧ c ≠ natSuccName) :
    reduceNat cfg r env d e = .ok none := by
  unfold reduceNat
  split
  · rename_i c a
    obtain ⟨h₁, h₂⟩ := h c [] rfl
    simp only [litOpNames, List.mem_cons, not_or] at h₁
    simp [h₂, h₁, pure, Except.pure]
  · rename_i c a b
    obtain ⟨h₁, h₂⟩ := h c [] rfl
    simp only [litOpNames, List.mem_cons, not_or] at h₁
    simp [h₁, pure, Except.pure]
  · rfl

/-- `reduceNat` reads no longer spine. -/
theorem reduceNat_none_of_args {r : CoreFns} {e : Expr} (h : 2 < e.getAppArgs.length) :
    reduceNat cfg r env d e = .ok none := by
  unfold reduceNat
  split
  · simp [getAppArgs] at h
  · simp [getAppArgs] at h
  · rfl

/-! ## δ -/

/-- A spine headed by a constant that is no recursor is head normal but for δ. -/
theorem whnfCore_const {e : Expr} {k : Name} {us : List Level} {c : Bool}
    (hf : e.getAppFn = .const k us)
    (hk : ∀ cv mI rP isK rules, env.find? k ≠ some (.recInfo cv mI rP isK rules)) :
    whnfCore cfg eager env d e c = .ok e := by
  have h := whnfCore_spine (cfg := cfg) (eager := eager) (env := env) (d := d) (c := c)
    (v := .const k us) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) e.getAppArgs
    (fun as _ _ => iotaRec_none fun c' us' cv mI rP isK rules hf' hc => by
      rw [getAppFn_mkAppN] at hf'
      injection hf' with h₁ _
      exact absurd (h₁ ▸ hc) (hk _ _ _ _ _))
  rwa [← hf, mkAppN_getApp] at h

theorem unfoldDefinition_mkAppN {e e₂ : Expr} (h : unfoldDefinition env e = some e₂)
    (args : List Expr) : unfoldDefinition env (mkAppN e args) = some (mkAppN e₂ args) := by
  unfold unfoldDefinition at h ⊢
  rw [getAppFn_mkAppN]
  split at h
  · split at h
    · split at h
      · rename_i hl
        obtain rfl := Option.some.inj h
        simp only [hl, ↓reduceIte, getAppArgs_mkAppN, mkAppN_append]
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- What unfolds is headed by a stored definition. -/
theorem unfoldDefinition_head {e e₂ : Expr} (h : unfoldDefinition env e = some e₂) :
    ∃ k us cv v hint, e.getAppFn = .const k us ∧ env.find? k = some (.defnInfo cv v hint) := by
  unfold unfoldDefinition at h
  split at h
  · split at h
    · exact ⟨_, _, _, _, _, by assumption, by assumption⟩
    · exact nomatch h
  · exact nomatch h

/-- **δ**: a term reduces as its unfolding, where it is no operation on literals; `hn` is what is
left to show of one. -/
theorem WhnfLe₀.delta {e e₂ : Expr} (h : unfoldDefinition env e = some e₂)
    (hn : reduceNat cfg (pureFns cfg eager env) env d e = .ok none) :
    WhnfLe₀ cfg eager env d e e₂ := fun v hv _ => by
  obtain ⟨k, us, cv, val, hint, hf, hk⟩ := unfoldDefinition_head h
  rw [whnf_eq_bind, whnfCore_const hf (by simp [hk]), ok_bind, hn, ok_bind, h]
  exact hv

/-! ## Projection -/

theorem peelPis_not_forallE {ty : Expr} {k : Nat} (h : ty.isForallE = false) :
    ty.peelPis (k + 1) = none := by
  cases ty <;> first | rfl | exact nomatch h

/-- What a projection reduces is a good answer. -/
theorem reduceProjCore_good (hμ : cfg.mode.verifiedChecks = true) {sn : Name} {i : Nat} {c m : Expr}
    (h : reduceProjCore cfg env sn i c = some m) : goodAnswer env c = true := by
  unfold reduceProjCore at h
  split at h
  · rename_i hl
    unfold litProj? at hl
    split at hl
    · simp [goodAnswer, getAppFn]
    · simp [goodAnswer, getAppFn]
    · exact nomatch hl
  · split at h
    · split at h
      · rename_i k us hf
        dsimp only at h
        split at h
        · split at h
          · rename_i hc
            rw [projCertAt, ite_eq_left hμ, projCert] at hc
            split at hc
            · rename_i cv nP nF T hk
              unfold goodAnswer
              rw [hf]
              dsimp only
              rw [hk]
            · exact nomatch hc
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h

/-- **A projection's scrutinee**: where the scrutinee reduces as `q`, the projection does. -/
theorem WhnfLe.projArg (hμ : cfg.mode.verifiedChecks = true) {t q : Expr}
    (h : WhnfLe₀ cfg eager env d t q) (sn : Name) (i : Nat) :
    WhnfLe cfg eager env d (.proj sn i t) (.proj sn i q) := fun args v hv hg => by
  have key : ∀ e, whnfCore cfg eager env d (.proj sn i e) = whnf cfg eager env d e >>= fun c =>
      match reduceProjCore cfg env sn i c with
      | some m' => whnfCore cfg eager env d m'
      | none => pure (.proj sn i e) := fun e => by rw [whnfCore_unfold]; rfl
  obtain ⟨w, hw⟩ := whnfCore_ok_of_whnf hv
  obtain ⟨p, hp⟩ := whnfCore_ok_of_mkAppN hw
  have hp' := hp
  rw [key] at hp
  obtain ⟨c, hc, hp⟩ := exceptBind_ok hp
  cases hr : reduceProjCore cfg env sn i c with
  | some m =>
    have ht := h c hc (reduceProjCore_good hμ hr)
    rw [whnf_of_core_eq (whnfCore_mkAppN (g := .proj sn i q) _ args), hv]
    rw [key, key, hc, ht, ok_bind, ok_bind, hr]
  | none =>
    -- the projection is stuck, and so is the answer
    exfalso
    rw [hr] at hp
    obtain rfl := Except.ok.inj hp
    have hcore := whnfCore_spine (cfg := cfg) (eager := eager) (env := env) hp'
      (fun _ _ h => nomatch h) args (fun as _ _ => iotaRec_none fun c' us' _ _ _ _ _ hf _ => by
        rw [getAppFn_mkAppN] at hf; exact nomatch hf)
    rw [whnf_eq_bind, hcore, ok_bind, reduceNat_none_of_head (fun c us hf => by
      rw [getAppFn_mkAppN] at hf; exact nomatch hf), ok_bind] at hv
    have hu : unfoldDefinition env (mkAppN (.proj sn i q) args) = none := by
      unfold unfoldDefinition; rw [getAppFn_mkAppN]; rfl
    rw [hu] at hv
    obtain rfl := Except.ok.inj hv
    unfold goodAnswer at hg
    rw [getAppFn_mkAppN] at hg
    simp [getAppFn] at hg

/-! ## ι -/

/-- **The rules whose major premise is head-normalised before anything is read off it**: the
family is never a proposition (so no major premise is a proof) and no structure (so none is
rescued by its projections). -/
@[expose] def majorFirst (env : Env) (rules : List RecRule) : Bool :=
  rulesNeverZero env.find? rules &&
  match rules with
  | [rl] =>
    match env.find? rl.ctor with
    | some (.ctorInfo cvj _ _ T) =>
      match env.find? T with
      | some (.indInfo cvT caps) =>
        (etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps).isNone
      | _ => true
    | _ => true
  | _ => true

theorem majorToCtor_of_ctor {r : CoreFns} {n : Name} {isK : Bool} {rules : List RecRule} {m : Expr}
    (h : isCtorApp env m = true) : majorToCtor cfg r env d n isK rules m = .ok m := by
  unfold majorToCtor; rw [ite_eq_left h]; rfl

theorem majorToCtor_first {r : CoreFns} {n : Name} {rules : List RecRule} {m : Expr}
    (h : majorFirst env rules = true) : majorToCtor cfg r env d n false rules m = .ok m := by
  unfold majorToCtor majorFirst at *
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split
  · rfl
  · split
    · dsimp only at h
      split
      · rename_i hc; rw [hc] at h; dsimp only at h
        split
        · rename_i hT
          rw [hT] at h
          simp only [Option.isNone_iff_eq_none] at h
          simp only [Bool.false_eq_true, ↓reduceIte, h]; rfl
        · rfl
      · rfl
    · rfl

/-- No operation on literals is a constructor application that is no `Nat.succ x`. -/
theorem reduceNat_ctor (hE : LoopEnv env) {r : CoreFns} {m : Expr} (h : isCtorApp env m = true)
    (hs : m.isNatSuccApp = false) : reduceNat cfg r env d m = .ok none := by
  unfold isCtorApp at h
  split at h
  · rename_i c us hf
    split at h
    · rename_i cv nP nF T hc
      have hno : c ∉ litOpNames := fun hm => by
        obtain ⟨_, _, _, h⟩ := hE.ops c hm _ hc; exact nomatch h
      unfold reduceNat
      split
      · rename_i c' a
        have hcc : c' = c := by simp only [getAppFn, Expr.const.injEq] at hf; exact hf.1
        simp only [isNatSuccApp, beq_eq_false_iff_ne, ne_eq] at hs
        simp only [litOpNames, List.mem_cons, not_or] at hno
        rw [hcc] at hs
        simp [hcc, hs, hno, pure, Except.pure]
      · rename_i c' a b
        have hcc : c' = c := by simp only [getAppFn, Expr.const.injEq] at hf; exact hf.1
        simp only [litOpNames, List.mem_cons, not_or] at hno
        simp [hcc, hno, pure, Except.pure]
      · rfl
    · exact nomatch h
  · exact nomatch h

/-- `whnf` of a constructor application that is no `Nat.succ x` is the term itself. -/
theorem whnf_ctor (hE : LoopEnv env) {m : Expr} (h : isCtorApp env m = true)
    (hs : m.isNatSuccApp = false) : whnf cfg eager env d m = .ok m := by
  have hred := reduceNat_ctor (cfg := cfg) (d := d) hE (r := pureFns cfg eager env) h hs
  unfold isCtorApp at h
  split at h
  · rename_i c us hf
    split at h
    · rename_i cv nP nF T hc
      rw [whnf_eq_bind, whnfCore_const hf (by simp [hc]), ok_bind, hred, ok_bind]
      have hu : unfoldDefinition env m = none := by unfold unfoldDefinition; rw [hf]; simp only [hc]
      rw [hu]; rfl
    · exact nomatch h
  · exact nomatch h

/-- The constructor form of a literal answer. -/
theorem litToCtorIfNat_of_ctor {m : Expr} (h : isCtorApp env m = true) :
    litToCtorIfNat env m = m := by
  unfold isCtorApp at h
  unfold litToCtorIfNat
  split
  · exact nomatch h
  · rfl

/-- **The major premise of a rule that head-normalises it first**: the constructor form of its
`whnf`. -/
theorem prepareMajor_first (hE : LoopEnv env) {n : Name} {rules : List RecRule} {s x : Expr}
    (h : majorFirst env rules = true) (hx : whnf cfg eager env d s = .ok x)
    (hc : isCtorApp env (litToCtorIfNat env x) = true)
    (hn : natMajorToCtor cfg env x = .ok (litToCtorIfNat env x)) :
    prepareMajor cfg (pureFns cfg eager env) env d n false rules s =
      .ok (litToCtorIfNat env x) := by
  have hp : majorIsProof (pureFns cfg eager env) env d rules s = .ok false := by
    unfold majorIsProof
    unfold majorFirst at h
    simp only [Bool.and_eq_true] at h
    rw [ite_eq_left h.1]; rfl
  unfold prepareMajor
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [majorToCtor_first h, ok_bind]
  split
  · rename_i hs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
    rw [whnf_ctor hE hs.1 hs.2] at hx
    obtain rfl := Except.ok.inj hx
    rw [litToCtorIfNat_of_ctor hs.1]; rfl
  · rw [hp, ok_bind]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [whnf_def, hx, ok_bind]
    rw [hn, ok_bind]
    exact majorToCtor_of_ctor hc

/-- **An ι step that needs no certificate**, from its major premise's preparation. -/
theorem iotaRec_fire {r : CoreFns} {e m : Expr} {c cj : Name} {us usj : List Level}
    {cv cvj : ConstantVal} {mI rP cnP cnF : Nat} {isK : Bool} {rules : List RecRule} {T : Name}
    {rl : RecRule} (hf : e.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hlen : e.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length) (hpi : (Expr.peelPis (mI + 1) cv.type).isSome = true)
    (hm : prepareMajor cfg r env d c isK rules (e.getAppArgs.getD mI (.bvar 0)) = .ok m)
    (hmf : m.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (hrl : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hml : m.getAppArgs.length = cnP + rl.nfields)
    (hno : iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true) :
    iotaRec cfg r env d e = .ok (some (rl.iotaReduct cv.levelParams us rP
      (e.getAppArgs.take rP ++ m.getAppArgs.drop cnP))) := by
  have hcase : iotaCaseAt r.whnf env.find? isK T (recFireComparands rl cnP cv.levelParams us
      cvj.levelParams e.getAppArgs rP).1 = .ok false := by
    unfold iotaCaseAt
    rw [recFireComparands_fst_length, ite_eq_left hno]; rfl
  unfold iotaRec
  rw [hf]; dsimp only
  rw [hc]; dsimp only
  rw [ite_eq_left ⟨hlen, hus, hpi⟩, hm, ok_bind, hmf]; dsimp only
  rw [hcj]; dsimp only
  rw [hrl]; dsimp only
  rw [ite_eq_left hml, hcase]
  cases cfg.mode.verifiedChecks <;> rfl

/-- `whnfCore` takes an ι step at the head of a spine. -/
theorem whnfCore_iota {e red : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (hf : e.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hlen : e.getAppArgs.length = mI + 1)
    (h : iotaRec cfg (pureFns cfg eager env) env d e = .ok (some red)) :
    whnfCore cfg eager env d e = whnfCore cfg eager env d red := by
  cases e with
  | app f a =>
    simp only [getAppFn, getAppArgs, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at hf hlen
    have hcore : whnfCore cfg eager env d f = .ok f := by
      have := whnfCore_spine (cfg := cfg) (eager := eager) (env := env) (d := d) (c := false)
        (v := .const c us) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) f.getAppArgs
        (fun as _ hp => iotaRec_none fun c' us' cv' mI' rP' isK' rules' hf' hc' => by
          rw [getAppFn_mkAppN] at hf'
          injection hf' with h₁ _
          rw [← h₁, hc] at hc'
          injection Option.some.inj hc' with _ h₂
          rw [getAppArgs_mkAppN]
          have := hp.length_le
          simp only [getAppArgs, List.nil_append]
          omega)
      rwa [← hf, mkAppN_getApp] at this
    rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hcore, ok_bind,
      appStep_ne_lam (fun ty b h => by rw [h] at hf; exact nomatch hf), h, ok_bind]
    rfl
  | _ => simp [getAppArgs] at hlen

/-! ## A major premise in place

The normalisation of a loop's rule keeps the major premise that a recursor is stuck on as it has reduced
it.  Where the recursor head-normalises its major premises first, that changes no answer. -/

/-- **An argument of `f` is a major premise that is head-normalised first**, of a recursor whose rules
fire without a certificate. -/
@[expose] def MajorAt (env : Env) (f : Expr) : Prop :=
  ∃ c us cv mI rP rules, f.getAppFn = .const c us ∧
    env.find? c = some (.recInfo cv mI rP false rules) ∧ f.getAppArgs.length = mI ∧
    us.length = cv.levelParams.length ∧ (Expr.peelPis (mI + 1) cv.type).isSome = true ∧ rP ≤ mI ∧
    majorFirst env rules = true ∧
    ∀ rl ∈ rules, ∃ cvj nP nF T, env.find? rl.ctor = some (.ctorInfo cvj nP nF T) ∧
      iotaNoCert env.find? false T (recFireLevelCount rl cvj.levelParams) = true

/-- What preparing such a major premise answers, and from what. -/
theorem prepareMajor_first_inv {r : CoreFns} {n : Name} {rules : List RecRule} {M m : Expr}
    (h : prepareMajor cfg r env d n false rules M = .ok m) (hf : majorFirst env rules = true) :
    (isCtorApp env M = true ∧ M.isNatSuccApp = false ∧ m = M) ∨
      ∃ x, r.whnf d M = .ok x ∧ natMajorToCtor cfg env x = .ok m := by
  unfold prepareMajor at h
  rw [ite_eq_right (by decide)] at h
  obtain ⟨E, h₁, h⟩ := exceptBind_ok h
  rw [majorToCtor_first hf] at h₁
  cases h₁
  by_cases hl : isCtorApp env M = true ∧ M.isNatSuccApp = false
  · rw [ite_eq_left (by simpa using hl)] at h
    cases h
    exact .inl ⟨hl.1, hl.2, rfl⟩
  right
  rw [ite_eq_right (by simpa using hl)] at h
  obtain ⟨b, h₂, h⟩ := exceptBind_ok h
  have hp : majorIsProof r env d rules M = .ok false := by
    unfold majorIsProof
    unfold majorFirst at hf
    simp only [Bool.and_eq_true] at hf
    rw [ite_eq_left hf.1]; rfl
  rw [hp] at h₂
  cases h₂
  rw [ite_eq_right (by decide)] at h
  obtain ⟨x, hx, h⟩ := exceptBind_ok h
  obtain ⟨y, hy, h⟩ := exceptBind_ok h
  rw [majorToCtor_first hf] at h
  cases h
  exact ⟨x, hx, hy⟩

/-- The ι step reads such a major premise through its preparation alone. -/
theorem iotaRec_congr_major {f : Expr} (hf : MajorAt env f) (r : CoreFns) (d : Nat) :
    ∃ n rules, majorFirst env rules = true ∧
      (∀ M M', prepareMajor cfg r env d n false rules M = prepareMajor cfg r env d n false rules M' →
        iotaRec cfg r env d (.app f M) = iotaRec cfg r env d (.app f M')) ∧
      ∀ M o, iotaRec cfg r env d (.app f M) = .ok o →
        ∃ m, prepareMajor cfg r env d n false rules M = .ok m ∧ (o ≠ none → isCtorApp env m = true) := by
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, hus, hpi, hrP, hm, hno⟩ := hf
  have hmaj : ∀ M, (f.getAppArgs ++ [M]).getD mI (.bvar 0) = M := fun M => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have ht : ∀ M n, n ≤ mI → (f.getAppArgs ++ [M]).take n = f.getAppArgs.take n := fun M n hn =>
    List.take_append_of_le_length (by omega)
  refine ⟨c, rules, hm, fun M M' h => ?_, fun M o h => ?_⟩
  · unfold iotaRec
    simp only [getAppFn, getAppArgs, hfn, hc, hmaj, h, List.length_append, List.length_singleton,
      ht M rP hrP, ht M' rP hrP]
    split
    rotate_left
    · rfl
    congr 1; funext m
    split
    rotate_left
    · rfl
    split
    rotate_left
    · rfl
    rename_i cj _ _ _ cvj nP _ T hcj
    split
    rotate_left
    · rfl
    rename_i rl hrl
    split
    rotate_left
    · rfl
    -- no certificate, so the comparands are not read
    obtain ⟨_, _, _, _, hk, hnc⟩ := hno rl (List.mem_of_find?_eq_some hrl)
    have hcj' : rl.ctor = cj := by simpa using List.find?_some hrl
    rw [hcj', hcj] at hk
    cases hk
    have hcase : ∀ as, iotaCaseAt r.whnf env.find? false T (recFireComparands rl nP cv.levelParams us
        cvj.levelParams as rP).1 = .ok false := fun as => by
      unfold iotaCaseAt
      rw [recFireComparands_fst_length, ite_eq_left hnc]; rfl
    rw [hcase, hcase]
    rfl
  · unfold iotaRec at h
    simp only [getAppFn, getAppArgs, hfn, hc, hmaj] at h
    rw [ite_eq_left ⟨by simp [hl], hus, hpi⟩] at h
    obtain ⟨m, hp, h⟩ := exceptBind_ok h
    refine ⟨m, hp, fun ho => ?_⟩
    unfold isCtorApp
    split at h
    · rename_i hf'
      rw [hf']; dsimp only
      split at h
      · rename_i hk; rw [hk]
      · cases h; exact absurd rfl ho
    · cases h; exact absurd rfl ho

/-- **The ι step answers alike** where the major premise reduces as another. -/
theorem iotaRec_major (hE : LoopEnv env) {f pe pe' v : Expr} (hf : MajorAt env f)
    (h : WhnfLe₀ cfg eager env d pe pe')
    (hi : iotaRec cfg (pureFns cfg eager env) env d (.app f pe') = .ok (some v)) :
    iotaRec cfg (pureFns cfg eager env) env d (.app f pe) = .ok (some v) := by
  obtain ⟨n, rules, hm, hcongr, hctor⟩ := iotaRec_congr_major (cfg := cfg) hf (pureFns cfg eager env) d
  obtain ⟨m, hp, hc⟩ := hctor _ _ hi
  replace hc := hc (by simp)
  suffices hx : ∃ x, whnf cfg eager env d pe' = .ok x ∧ natMajorToCtor cfg env x = .ok m by
    obtain ⟨x, hx, hy⟩ := hx
    obtain rfl := natMajorToCtor_ok hy
    have hg : goodAnswer env x = true := by
      by_cases hl : ∃ k, x = .lit (.natVal k)
      · obtain ⟨k, rfl⟩ := hl; rfl
      · have hxm : litToCtorIfNat env x = x := by
          unfold litToCtorIfNat; split
          · exact absurd ⟨_, rfl⟩ hl
          · rfl
        rw [hxm] at hc
        unfold isCtorApp at hc
        unfold goodAnswer
        split at hc
        · rename_i hf'; rw [hf']; dsimp only
          split at hc
          · rename_i hk; rw [hk]
          · exact nomatch hc
        · exact nomatch hc
    rw [hcongr pe pe' ((prepareMajor_first hE hm (h x hx hg) hc hy).trans hp.symm)]; exact hi
  rcases prepareMajor_first_inv hp hm with ⟨h₁, h₂, rfl⟩ | hx
  · refine ⟨_, whnf_ctor hE h₁ h₂, natMajorToCtor_other _ fun n hn => ?_⟩
    rw [hn] at h₁; exact nomatch h₁
  · exact hx

theorem MajorAt.noLam {f : Expr} (hf : MajorAt env f) : ∀ ty b, f ≠ .lam ty b := by
  obtain ⟨c, us, _, _, _, _, hfn, _⟩ := hf
  rintro ty b rfl; exact nomatch hfn

/-- `whnfCore` at such a major premise: the ι step, or nothing. -/
theorem whnfCore_majorAt {f : Expr} (hf : MajorAt env f) (M : Expr) :
    whnfCore cfg eager env d (.app f M) =
      iotaRec cfg (pureFns cfg eager env) env d (.app f M) >>= fun
        | some v => whnfCore cfg eager env d v
        | none => pure (.app f M) := by
  have hl := hf.noLam
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hlen, _⟩ := hf
  have hcore : whnfCore cfg eager env d f = .ok f := by
    have := whnfCore_spine (cfg := cfg) (eager := eager) (env := env) (d := d) (c := false)
      (v := .const c us) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) f.getAppArgs
      (fun as _ hp => iotaRec_none fun c' us' cv' mI' rP' isK' rules' hf' hc' => by
        rw [getAppFn_mkAppN] at hf'
        injection hf' with h₁ _
        rw [← h₁, hc] at hc'
        injection Option.some.inj hc' with _ h₂
        rw [getAppArgs_mkAppN]
        have := hp.length_le
        simp only [getAppArgs, List.nil_append]
        omega)
    rwa [← hfn, mkAppN_getApp] at this
  rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hcore, ok_bind, appStep_ne_lam hl]
  rfl

/-- **A major premise in place**: where it reduces as another, the recursor's application does. -/
theorem WhnfLe.majorArg (hE : LoopEnv env) {f pe pe' : Expr} (hf : MajorAt env f)
    (h : WhnfLe₀ cfg eager env d pe pe') : WhnfLe cfg eager env d (.app f pe) (.app f pe') :=
  fun args v hv hg => by
  obtain ⟨w, hw⟩ := whnfCore_ok_of_whnf hv
  obtain ⟨p, hp⟩ := whnfCore_ok_of_mkAppN hw
  have hp' := hp
  rw [whnfCore_majorAt hf] at hp
  obtain ⟨o, ho, hp⟩ := exceptBind_ok hp
  cases o with
  | some r =>
    refine WhnfLe.of_core_eq ?_ args v hv hg
    rw [whnfCore_majorAt hf, whnfCore_majorAt hf, ho, iotaRec_major hE hf h ho]
    rfl
  | none =>
    -- the recursor is stuck, and so is the answer
    exfalso
    cases hp
    obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hlen, _⟩ := hf
    have hfn' : ∀ as, (mkAppN (.app f pe') as).getAppFn = .const c us := fun as => by
      rw [getAppFn_mkAppN]; exact hfn
    have hcore := whnfCore_spine (cfg := cfg) (eager := eager) (env := env) hp'
      (fun _ _ h => nomatch h) args (fun as has _ => iotaRec_none fun c' us' cv' mI' _ _ _ hf' hc' => by
        rw [hfn'] at hf'
        injection hf' with h₁ _
        rw [← h₁, hc] at hc'
        injection Option.some.inj hc' with _ h₂
        rw [getAppArgs_mkAppN, getAppArgs, List.length_append, List.length_append]
        have := List.length_pos_iff.mpr has
        simp only [List.length_singleton]
        omega)
    have hno : c ∉ litOpNames ∧ c ≠ natSuccName := by
      refine ⟨fun hm => ?_, ?_⟩
      · obtain ⟨_, _, _, h⟩ := hE.ops c hm _ hc; exact nomatch h
      · rintro rfl
        obtain ⟨_, _, _, _, h⟩ := hE.succ _ hc; exact nomatch h
    rw [whnf_eq_bind, hcore, ok_bind, reduceNat_none_of_head (fun c' us' hf' => by
      rw [hfn'] at hf'; injection hf' with h₁ _; exact h₁ ▸ hno), ok_bind] at hv
    have hu : unfoldDefinition env (mkAppN (.app f pe') args) = none := by
      unfold unfoldDefinition; rw [hfn']; simp only [hc]
    rw [hu] at hv
    cases hv
    unfold goodAnswer at hg
    rw [hfn'] at hg
    simp [hc] at hg

end ConLeche
