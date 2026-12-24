module

public import ConLeche.Verify.BetaSpine
public import ConLeche.Verify.KnotInduct
import ConLeche.Verify.InferLemmas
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

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}

open Expr

/-- A literal or a truth value, applied to arguments: no well-typed term, and what an operation on
literals reduces to where its application to further arguments does not (`WhnfLe.litOp`). -/
@[expose] def appliedLit (v : Expr) : Bool :=
  !v.getAppArgs.isEmpty &&
  match v.getAppFn with
  | .lit _ => true
  | .const c _ => c == boolTrueName || c == boolFalseName
  | _ => false

/-- An answer of `whnf` that is not stuck: a sort, a `∀`, a λ, a literal, or a variable, a
constructor, a type former, an axiom, a theorem at the head of a spine; but not a literal or a truth
value that is applied (`appliedLit`). -/
@[expose] def goodAnswer (env : Env) (v : Expr) : Bool :=
  !appliedLit v &&
  match v.getAppFn with
  | .sort _ | .forallE .. | .lam .. | .lit _ | .fvar .. => true
  | .const c _ =>
    match env.find? c with
    | some (.recInfo ..) | some (.defnInfo ..) | none => false
    | some _ => true
  | _ => false

/-- `t` has `q`'s good answers under `whnf`. -/
@[expose] def WhnfLe₀ (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  ∀ v, whnf mode eager env d q = .ok v → goodAnswer env v = true → whnf mode eager env d t = .ok v

/-- `t` has `q`'s good answers under `whnf`, applied to any arguments. -/
@[expose] def WhnfLe (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (t q : Expr) : Prop :=
  ∀ args : List Expr, WhnfLe₀ mode eager env d (mkAppN t args) (mkAppN q args)

theorem WhnfLe₀.refl (t : Expr) : WhnfLe₀ mode eager env d t t := fun _ h _ => h

theorem WhnfLe₀.trans {t q r : Expr} (h₁ : WhnfLe₀ mode eager env d t q)
    (h₂ : WhnfLe₀ mode eager env d q r) : WhnfLe₀ mode eager env d t r :=
  fun v h hg => h₁ v (h₂ v h hg) hg

theorem WhnfLe.refl (t : Expr) : WhnfLe mode eager env d t t := fun _ => .refl _

theorem WhnfLe.trans {t q r : Expr} (h₁ : WhnfLe mode eager env d t q)
    (h₂ : WhnfLe mode eager env d q r) : WhnfLe mode eager env d t r :=
  fun args => (h₁ args).trans (h₂ args)

theorem WhnfLe.zero {t q : Expr} (h : WhnfLe mode eager env d t q) :
    WhnfLe₀ mode eager env d t q := h []

theorem WhnfLe.app {t q : Expr} (h : WhnfLe mode eager env d t q) (args : List Expr) :
    WhnfLe mode eager env d (mkAppN t args) (mkAppN q args) := fun as => by
  rw [← Expr.mkAppN_append, ← Expr.mkAppN_append]; exact h _

/-! ## `whnf` reads a term through `whnfCore` -/

/-- `whnf`, by its first head normalisation. -/
theorem whnf_eq_bind (e : Expr) :
    whnf mode eager env d e = whnfCore mode eager env d e >>= fun e₁ =>
      reduceNat (pureFns mode eager env) env d e₁ >>= fun
        | some e₂ => if e₂.isLit then pure e₂ else whnf mode eager env d e₂
        | none =>
          match unfoldDefinition env e₁ with
          | some e₂ => whnf mode eager env d e₂
          | none => pure e₁ := by
  rw [whnf_unfold]; rfl

/-- **Terms with the same `whnfCore` have the same `whnf`.** -/
theorem whnf_of_core_eq {t q : Expr}
    (h : whnfCore mode eager env d t = whnfCore mode eager env d q) :
    whnf mode eager env d t = whnf mode eager env d q := by
  rw [whnf_eq_bind, h, ← whnf_eq_bind]

/-- Terms with the same `whnfCore` reduce alike, applied to any arguments. -/
theorem WhnfLe.of_core_eq {t q : Expr}
    (h : whnfCore mode eager env d t = whnfCore mode eager env d q) :
    WhnfLe mode eager env d t q := fun args v hv _ => by
  rw [whnf_of_core_eq (whnfCore_mkAppN h args)]; exact hv

/-! ## Answers answer themselves -/

private theorem ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    ((Except.ok a : CheckM α) >>= f) = f a := rfl

private theorem appStep_ne_lam {r : CoreFns} {k : Expr → CheckM Expr} {w a : Expr}
    (hl : ∀ ty b, w ≠ .lam ty b) :
    appStep mode r env d k w a = iotaRec mode r env d (.app w a) >>= fun
      | some e'' => k e''
      | none => pure (.app w a) := by
  unfold appStep
  split
  · exact absurd rfl (hl _ _)
  · rfl

/-- **`whnfCore`'s answer is its own head normal form.** -/
theorem whnfCore_idem {e v : Expr} {c : Bool} (h : whnfCore mode eager env d e c = .ok v) :
    whnfCore mode eager env d v c = .ok v := by
  have key := knot_induct_le mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → whnfCore mode eager env d v c = .ok v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => CheckM.admissible_runs3 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun wc io dq inf wh ih _ _ _ _ hle eager d e c v h => by
      have hle := hle eager
      change whnfCoreBody mode _ env c d e = .ok v at h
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
              (iotaRec.record_monotone _ mode id Lean.Order.monotone_id env d (.app f' a) _ _ hle) hi
            simp only [id] at hi
            rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hf', ok_bind,
              appStep_ne_lam (fun ty b h => hl ⟨ty, b, h⟩), hi, ok_bind]
            rfl
          · exact ih eager _ _ _ _ h
      | proj sn i pe =>
        obtain ⟨e₂, hst, rfl | ⟨m, -, hk⟩⟩ := whnfCoreBody_proj_inv h
        · -- a stuck projection is its own answer, and the scrutinee's run is the knot's
          have h' := CheckM.ok_of_le (whnfCoreBody.record_monotone _ mode id Lean.Order.monotone_id
            env c d (.proj sn i pe) _ _ hle) h
          rw [whnfCore_unfold]; exact h'
        · exact ih eager _ _ _ _ hk
      | _ => obtain rfl := Except.ok.inj h; rw [whnfCore_unfold]; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).1 _ _ _ _ h

/-- `whnf`'s answer is its own `whnfCore`: it is one, or a literal. -/
theorem whnfCore_of_whnf {e v : Expr} (h : whnf mode eager env d e = .ok v) :
    whnfCore mode eager env d v = .ok v := by
  have key := knot_induct_le mode env
    (fun _ _ => True) (fun eager wh => ∀ d e v, wh d e = .ok v → whnfCore mode eager env d v = .ok v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => Lean.Order.admissible_const_true) (fun _ => Lean.Order.admissible_const_true)
    (fun _ => Lean.Order.admissible_const_true)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun wc io dq inf wh _ _ _ _ ih hle eager d e v h => by
      obtain ⟨e₁, hwc, hcase⟩ := whnfStep_inv h
      rcases hcase with ⟨e₂, -, ⟨hl, rfl⟩ | hk⟩ | ⟨-, e₂, -, hk⟩ | ⟨-, -, rfl⟩
      · cases v <;> first | exact absurd hl Bool.false_ne_true | (rw [whnfCore_unfold]; rfl)
      · exact ih eager _ _ _ hk
      · exact ih eager _ _ _ hk
      · exact whnfCore_idem (CheckM.ok_of_le ((hle eager).1 _ _ _) hwc))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).2.1 _ _ _ h

/-- **`whnf`'s answer is its own weak head normal form.** -/
theorem whnf_idem {e v : Expr} (h : whnf mode eager env d e = .ok v) :
    whnf mode eager env d v = .ok v := by
  have key := knot_induct_le mode env
    (fun _ _ => True) (fun eager wh => ∀ d e v, wh d e = .ok v → whnf mode eager env d v = .ok v)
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
          (reduceNat.record_monotone _ id Lean.Order.monotone_id env d v _ _ (hle eager)) hn
        rw [whnf_eq_bind, whnfCore_idem (CheckM.ok_of_le ((hle eager).1 _ _ _) hwc), ok_bind]
        simp only [id] at hn
        rw [hn, ok_bind, hu]; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  exact (key eager).2.1 _ _ _ h

/-- **`whnf`'s answer** is `WhnfLe₀`-above the term. -/
theorem WhnfLe₀.of_whnf {t v : Expr} (h : whnf mode eager env d t = .ok v) :
    WhnfLe₀ mode eager env d t v := fun w hw _ => by
  rw [whnf_idem h] at hw; exact Except.ok.inj hw ▸ h

/-- **`whnfCore`'s answer** is `WhnfLe`-above the term. -/
theorem WhnfLe.of_whnfCore {t v : Expr} (h : whnfCore mode eager env d t = .ok v) :
    WhnfLe mode eager env d t v := .of_core_eq (h.trans (whnfCore_idem h).symm)

/-! ## Spines that do not reduce -/

/-- No ι step fires where the head is no recursor, or is applied past its major premise. -/
theorem iotaRec_none {r : CoreFns} {e : Expr}
    (h : ∀ c us cv mI rP isK rules, e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP isK rules) → e.getAppArgs.length ≠ mI + 1) :
    iotaRec mode r env d e = .ok none := by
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
theorem whnfCore_spine {v : Expr} {c : Bool} (hv : whnfCore mode eager env d v c = .ok v)
    (hl : ∀ ty b, v ≠ .lam ty b) : ∀ (args : List Expr),
    (∀ as, as ≠ [] → as <+: args →
      iotaRec mode (pureFns mode eager env) env d (mkAppN v as) = .ok none) →
    whnfCore mode eager env d (mkAppN v args) c = .ok (mkAppN v args)
  | [], _ => hv
  | a :: args, h => by
    refine whnfCore_spine (v := .app v a) ?_ (fun _ _ h => nomatch h) args (fun as _ hp => ?_)
    · rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hv, ok_bind, appStep_ne_lam hl,
        show Expr.app v a = mkAppN v [a] from rfl, h [a] (by simp) (by simp), ok_bind]; rfl
    · exact h (a :: as) (by simp) (by simpa using hp)

theorem whnfCore_ok_of_mkAppN {f v : Expr} {c : Bool} : ∀ {args : List Expr},
    whnfCore mode eager env d (mkAppN f args) c = .ok v → ∃ w, whnfCore mode eager env d f c = .ok w
  | [], h => ⟨v, h⟩
  | a :: args, h => by
    obtain ⟨w, hw⟩ := whnfCore_ok_of_mkAppN (f := .app f a) h
    rw [whnfCore_unfold] at hw
    obtain ⟨f', hf, -⟩ := whnfCoreBody_app_inv hw
    exact ⟨f', hf⟩

/-- `whnf` answers only what `whnfCore` answers. -/
theorem whnfCore_ok_of_whnf {e v : Expr} (h : whnf mode eager env d e = .ok v) :
    ∃ w, whnfCore mode eager env d e = .ok w := by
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
    reduceNat r env d e = .ok none := by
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
    reduceNat r env d e = .ok none := by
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
    whnfCore mode eager env d e c = .ok e := by
  have h := whnfCore_spine (mode := mode) (eager := eager) (env := env) (d := d) (c := c)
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
    (hn : reduceNat (pureFns mode eager env) env d e = .ok none) :
    WhnfLe₀ mode eager env d e e₂ := fun v hv _ => by
  obtain ⟨k, us, cv, val, hint, hf, hk⟩ := unfoldDefinition_head h
  rw [whnf_eq_bind, whnfCore_const hf (by simp [hk]), ok_bind, hn, ok_bind, h]
  exact hv

theorem WhnfLe.delta {e e₂ : Expr} (h : unfoldDefinition env e = some e₂)
    (hn : ∀ args, reduceNat (pureFns mode eager env) env d (mkAppN e args) = .ok none) :
    WhnfLe mode eager env d e e₂ := fun args =>
  .delta (unfoldDefinition_mkAppN h args) (hn args)

/-! ## Projection -/

theorem peelPis_not_forallE {ty : Expr} {k : Nat} (h : ty.isForallE = false) :
    ty.peelPis (k + 1) = none := by
  cases ty <;> first | rfl | exact nomatch h

/-- What a projection reduces is a good answer. -/
theorem reduceProjCore_good (hμ : mode.verifiedChecks = true) (hE : LoopEnv env) {sn : Name} {i : Nat} {c m : Expr}
    (h : reduceProjCore mode env sn i c = some m) : goodAnswer env c = true := by
  unfold reduceProjCore at h
  split at h
  · rename_i hl
    unfold litProj? at hl
    split at hl
    · simp [goodAnswer, appliedLit, getAppFn, getAppArgs]
    · simp [goodAnswer, appliedLit, getAppFn, getAppArgs]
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
              have hb : appliedLit c = false := by
                unfold appliedLit
                rw [hf]
                cases ha : c.getAppArgs with
                | nil => rfl
                | cons a as =>
                  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
                    beq_eq_false_iff_ne, ne_eq]
                  have key : ∀ b ∈ [boolTrueName, boolFalseName], ¬ k = b := by
                    rintro b hb rfl
                    obtain ⟨cv', _, _, _, h₁, h₂⟩ := hE.bools _ hb _ hk
                    injection h₁ with h₁
                    subst h₁
                    rw [ha] at hc
                    rw [teleArityOk, List.length_cons, peelPis_not_forallE h₂] at hc
                    exact nomatch hc
                  exact ⟨key _ (by simp), key _ (by simp)⟩
              unfold goodAnswer
              rw [hb, hf]
              dsimp only
              rw [hk]; rfl
            · exact nomatch hc
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h

/-- **A projection's scrutinee**: where the scrutinee reduces as `q`, the projection does. -/
theorem WhnfLe.projArg (hμ : mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : WhnfLe₀ mode eager env d t q) (sn : Name) (i : Nat) :
    WhnfLe mode eager env d (.proj sn i t) (.proj sn i q) := fun args v hv hg => by
  have key : ∀ e, whnfCore mode eager env d (.proj sn i e) = whnf mode eager env d e >>= fun c =>
      match reduceProjCore mode env sn i c with
      | some m' => whnfCore mode eager env d m'
      | none => pure (.proj sn i e) := fun e => by rw [whnfCore_unfold]; rfl
  obtain ⟨w, hw⟩ := whnfCore_ok_of_whnf hv
  obtain ⟨p, hp⟩ := whnfCore_ok_of_mkAppN hw
  have hp' := hp
  rw [key] at hp
  obtain ⟨c, hc, hp⟩ := exceptBind_ok hp
  cases hr : reduceProjCore mode env sn i c with
  | some m =>
    have ht := h c hc (reduceProjCore_good hμ hE hr)
    rw [whnf_of_core_eq (whnfCore_mkAppN (g := .proj sn i q) _ args), hv]
    rw [key, key, hc, ht, ok_bind, ok_bind, hr]
  | none =>
    -- the projection is stuck, and so is the answer
    exfalso
    rw [hr] at hp
    obtain rfl := Except.ok.inj hp
    have hcore := whnfCore_spine (mode := mode) (eager := eager) (env := env) hp'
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
    (h : isCtorApp env m = true) : majorToCtor mode r env d n isK rules m = .ok m := by
  unfold majorToCtor; rw [ite_eq_left h]; rfl

theorem majorToCtor_first {r : CoreFns} {n : Name} {rules : List RecRule} {m : Expr}
    (h : majorFirst env rules = true) : majorToCtor mode r env d n false rules m = .ok m := by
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

/-- `whnf` of a constructor application that is no `Nat.succ x` is the term itself. -/
theorem whnf_ctor (hE : LoopEnv env) {m : Expr} (h : isCtorApp env m = true)
    (hs : m.isNatSuccApp = false) : whnf mode eager env d m = .ok m := by
  unfold isCtorApp at h
  split at h
  · rename_i c us hf
    split at h
    · rename_i cv nP nF T hc
      have hno : c ∉ litOpNames := fun hm => by
        obtain ⟨_, _, _, h⟩ := hE.ops c hm _ hc; exact nomatch h
      have hred : reduceNat (pureFns mode eager env) env d m = .ok none := by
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
    (h : majorFirst env rules = true) (hx : whnf mode eager env d s = .ok x)
    (hc : isCtorApp env (litToCtorIfNat env x) = true) :
    prepareMajor mode (pureFns mode eager env) env d n false rules s =
      .ok (litToCtorIfNat env x) := by
  have hp : majorIsProof (pureFns mode eager env) env d rules s = .ok false := by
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
    exact majorToCtor_of_ctor hc

/-- **An ι step that needs no certificate**, from its major premise's preparation. -/
theorem iotaRec_fire {r : CoreFns} {e m : Expr} {c cj : Name} {us usj : List Level}
    {cv cvj : ConstantVal} {mI rP cnP cnF : Nat} {isK : Bool} {rules : List RecRule} {T : Name}
    {rl : RecRule} (hf : e.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hlen : e.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length) (hpi : (Expr.peelPis (mI + 1) cv.type).isSome = true)
    (hm : prepareMajor mode r env d c isK rules (e.getAppArgs.getD mI (.bvar 0)) = .ok m)
    (hmf : m.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (hrl : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hml : m.getAppArgs.length = cnP + rl.nfields)
    (hno : iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true) :
    iotaRec mode r env d e = .ok (some (rl.iotaReduct cv.levelParams us rP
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
  cases mode.verifiedChecks <;> rfl

/-- `whnfCore` takes an ι step at the head of a spine. -/
theorem whnfCore_iota {e red : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (hf : e.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hlen : e.getAppArgs.length = mI + 1)
    (h : iotaRec mode (pureFns mode eager env) env d e = .ok (some red)) :
    whnfCore mode eager env d e = whnfCore mode eager env d red := by
  cases e with
  | app f a =>
    simp only [getAppFn, getAppArgs, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at hf hlen
    have hcore : whnfCore mode eager env d f = .ok f := by
      have := whnfCore_spine (mode := mode) (eager := eager) (env := env) (d := d) (c := false)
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

end ConLeche
