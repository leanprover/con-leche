module

import ConLeche.Verify.Cached.DiscC5
public import ConLeche.Verify.Cached.LoopWhnfC
import ConLeche.Verify.Cached.Grind
import ConLeche.Verify.Cached.Admissible

public section

/-!
# The cached knot: memo wrappers and the conditional simulation

`SSimCSound mode eager env r₀` (task #163; `SSimC` at `Tot := False` and the pure record,
declared in `ConLeche/Verify/Cached/DiscC1.lean`): every entry point of the record `r₀`
(`r₀.whnf`, …) simulates the
corresponding pure entry point on well-scoped inputs.  This module
proves the *memo-wrapper step*: from the per-body simulation walks over
`r₀` (`ConLeche/Verify/Cached/DiscC4-5.lean`), each entry point's body over `r₀`
(`stepFns`) simulates too — a cache hit consumes the backed `CSOK` clause at the query
key (an *erasure-function* of the key, so it yields the pure run at the
query's erasure directly), a miss runs the body walk and re-inserts the
result in the depth-universal form via the `Expr`-side depth-invariance
theorems (`ConLeche/Verify/Deep.lean`).  `ssimC` then ties the two by
fixpoint induction.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool}

/-! ## The memo-wrapper steps -/

section Wrappers

variable {env : Env} {r₀ rE : CoreFnsC}

/-! ### The whnfCore entry point

The memos are the loop's (`whnfCoreLoopI`, `whnfCoreLoopC_spec`): the
entry point runs the body one level down, which answers the chained
`whnfCore` itself (`whnfCoreBodyC_spec`). -/

/-- The whnfCore entry point simulates the pure whnfCore. -/
theorem whnfCoreI_spec
    (hbody : ∀ c, BodySpec cfg eager env
      (whnfCoreBodyI cfg.mode (mkFEnv env) r₀ (.ofCheap c))
      (fun d i => (pureFns cfg eager env).whnfCore c d i))
    {c : Bool} {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK cfg eager env s₀)
    (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ (stepFns cfg.mode (mkFEnv env) eager r₀ rE).whnfCore (.ofCheap c) d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ (pureFns cfg eager env).whnfCore c d i = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  rw [stepFns_whnfCore]
  sym only [conleche_grind] =>
    vcgen [BodySpec.triple (hbody c)] <;> finish

/-! ### The whnf memo, by `vcgen` and `grind`

A hit reads the backed `CSOK.whnfC` clause at the query (`CSOK.whnf_hit`);
a miss runs the body and inserts its answer, backed by the knot's unfolding
and the depth-invariant run (`CSOK.whnf_insert`, `whnf_eq_body`); an easy
case returns before the memo (`whnfEasy`, `whnf_easy`). -/

/-- An easy case is its own whnf answer: it head-normalizes to itself,
is no literal operation and does not unfold. -/
theorem whnf_easy {d : Nat} {i : Expr} (h : whnfEasy i = true) :
    (pureFns cfg eager env).whnf d i = .ok i := by
  rw [whnf_def, whnf_unfold]
  unfold whnfBody whnfStep
  rw [whnfCore_def, whnfCore_unfold]
  cases i <;> first | rfl | exact nomatch h
grind_pattern [conleche_grind] whnf_easy => (pureFns cfg eager env).whnf d i

/-- A whnf memo hit answers the pure whnf. -/
theorem CSOK.whnf_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.whnfC[i]? = some r) (hw : Expr.WScoped d i) :
    (pureFns cfg eager env).whnf d i = .ok r := by
  exact hs.plain.whnfC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.whnf_hit =>
  CSOK cfg eager env s, s.whnfC[i]?, some r, (pureFns cfg eager env).whnf d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the slot term above. -/
theorem CSOK.whnf_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.whnfC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact whnf_WScoped henv (hs.plain.whnfC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.whnf_hit_ws =>
  CSOK cfg eager env s, s.whnfC[i]?, Expr.WScoped d r

/-- The whnf slot is its body (the knot's unfolding, `whnf_unfold`), keyed by
both terms: the memo wrapper's body answer and its whnf goal. -/
theorem whnf_eq_body (d : Nat) (i : Expr) :
    (pureFns cfg eager env).whnf d i = whnfBody cfg (pureFns cfg eager env) env d i :=
  whnf_unfold env d i
grind_pattern [conleche_grind] whnf_eq_body =>
  whnfBody cfg (pureFns cfg eager env) env d i, (pureFns cfg eager env).whnf d i

/-- Inserting a body answer into the whnf memo keeps the invariant: the
entry is backed at every depth the key is scoped at. -/
theorem CSOK.whnf_insert (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hw : Expr.WScoped d i)
    (h : whnfBody cfg (pureFns cfg eager env) env d i = .ok r) :
    CSOK cfg eager env { s with whnfC := s.whnfC.insert i r } := by
  exact { hs with plain := { hs.plain with
    whnfC := HashMap.insert_backed hs.plain.whnfC fun d' hd' => by
      rw [whnf_depth_inv henv hd' hw.to_wscopedB, whnf_unfold]; exact h } }

/-- The whnf memo wrapper simulates the pure whnf one unfolding
on from its body.  `CSOK.whnf_insert` is in the `sym` list instantiated at
`henv`: its pattern is the inserted state, which every miss builds. -/
theorem memoEI_whnf_spec (henv : EnvWF env)
    (hbody : BodySpec cfg eager env (whnfTopI (mkFEnv env) r₀)
      (whnfBody cfg (pureFns cfg eager env) env))
    {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ (stepFns cfg.mode (mkFEnv env) eager r₀ rE).whnf d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ (pureFns cfg eager env).whnf d i = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  rw [stepFns_whnf]
  sym only [conleche_grind, CSOK.whnf_insert henv] =>
    vcgen [memoEI, hbody.triple] <;> finish

/-! ### The infer memo -/

/-- An infer memo hit answers the pure infer. -/
theorem CSOK.infer_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.inferC[i]? = some r) (hw : Expr.WScoped d i) :
    (pureFns cfg eager env).infer d i = .ok r := by
  exact hs.plain.inferC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.infer_hit =>
  CSOK cfg eager env s, s.inferC[i]?, some r, (pureFns cfg eager env).infer d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the slot term above. -/
theorem CSOK.infer_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.inferC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact inferTypeCore_WScoped henv (hs.plain.inferC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.infer_hit_ws =>
  CSOK cfg eager env s, s.inferC[i]?, Expr.WScoped d r

/-- The infer slot is its body (`inferTypeCore_unfold`). -/
theorem infer_eq_body (d : Nat) (i : Expr) :
    (pureFns cfg eager env).infer d i = inferBody cfg (pureFns cfg eager env) env d i :=
  inferTypeCore_unfold env d i
grind_pattern [conleche_grind] infer_eq_body =>
  inferBody cfg (pureFns cfg eager env) env d i, (pureFns cfg eager env).infer d i

theorem CSOK.infer_insert (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hw : Expr.WScoped d i)
    (h : inferBody cfg (pureFns cfg eager env) env d i = .ok r) :
    CSOK cfg eager env { s with inferC := s.inferC.insert i r } := by
  exact { hs with plain := { hs.plain with
    inferC := HashMap.insert_backed hs.plain.inferC fun d' hd' => by
      rw [inferTypeCore_depth_inv henv hd' hw.to_wscopedB, inferTypeCore_unfold]; exact h } }

/-- The infer memo wrapper simulates the pure infer one unfolding
on from its body. -/
theorem memoEI_infer_spec (henv : EnvWF env)
    (hbody : BodySpec cfg eager env (inferBodyI (mkFEnv env) r₀ false)
      (inferBody cfg (pureFns cfg eager env) env))
    {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ (stepFns cfg.mode (mkFEnv env) eager r₀ rE).infer false d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ (pureFns cfg eager env).infer d i = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  rw [stepFns_infer]
  sym only [conleche_grind, CSOK.infer_insert henv] =>
    vcgen [memoEI, hbody.triple] <;> finish

/-! ### The io memo (task #172 B4)

The slot is the io body under its own memo (`CState.inferIOC`); a hit
consumes the io clause — the weaker one — and a miss re-inserts in
depth-universal form through `inferTypeIO_depth_inv`. -/

/-- An io memo hit answers the pure io slot. -/
theorem CSOK.inferIO_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.inferIOC[i]? = some r) (hw : Expr.WScoped d i) :
    (pureFns cfg eager env).inferIO d i = .ok r := by
  exact hs.plain.inferIOC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.inferIO_hit =>
  CSOK cfg eager env s, s.inferIOC[i]?, some r, (pureFns cfg eager env).inferIO d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the slot term above. -/
theorem CSOK.inferIO_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.inferIOC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact inferTypeIO_WScoped henv (hs.plain.inferIOC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.inferIO_hit_ws =>
  CSOK cfg eager env s, s.inferIOC[i]?, Expr.WScoped d r

/-- The io slot is the io body over the knot's io view (`inferTypeIO_unfold`). -/
theorem inferIO_eq_body (d : Nat) (i : Expr) :
    (pureFns cfg eager env).inferIO d i =
      inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env d i :=
  inferTypeIO_unfold env d i
grind_pattern [conleche_grind] inferIO_eq_body =>
  inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env d i,
  (pureFns cfg eager env).inferIO d i

theorem CSOK.inferIO_insert (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hw : Expr.WScoped d i)
    (h : inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env d i = .ok r) :
    CSOK cfg eager env { s with inferIOC := s.inferIOC.insert i r } := by
  exact { hs with plain := { hs.plain with
    inferIOC := HashMap.insert_backed hs.plain.inferIOC fun d' hd' => by
      rw [inferTypeIO_depth_inv henv hd' hw.to_wscopedB, inferTypeIO_unfold]; exact h } }

/-- The io memo wrapper simulates the pure io slot one unfolding
on from its body. -/
theorem memoEI_inferIO_spec (henv : EnvWF env)
    (hbody : BodySpec cfg eager env
      (inferBodyIOI (mkFEnv env) r₀)
      (inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env))
    {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ (stepFns cfg.mode (mkFEnv env) eager r₀ rE).infer true d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ (pureFns cfg eager env).inferIO d i = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  rw [stepFns_infer]
  sym only [conleche_grind, CSOK.inferIO_insert henv] =>
    vcgen [memoEI, hbody.triple] <;> finish

/-! ### The defeq memo -/

/-- A defeq memo hit answers the pure defeq. -/
theorem CSOK.defeq_hit {s : CState} {d : Nat} {a b : Expr} {r : Bool}
    (hs : CSOK cfg eager env s) (hl : s.defeqC[(a, b)]? = some r) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) :
    (pureFns cfg eager env).defeq d a b = .ok r := by
  exact hs.plain.defeqC a b r hl d hwa.to_wscopedB hwb.to_wscopedB
grind_pattern [conleche_grind] CSOK.defeq_hit =>
  CSOK cfg eager env s, s.defeqC[(a, b)]?, some r, (pureFns cfg eager env).defeq d a b

/-- The defeq slot is its body (`isDefEqCore_unfold`). -/
theorem defeq_eq_body (d : Nat) (a b : Expr) :
    (pureFns cfg eager env).defeq d a b = defeqBody cfg eager (pureFns cfg eager env) env d a b :=
  isDefEqCore_unfold env d a b
grind_pattern [conleche_grind] defeq_eq_body =>
  defeqBody cfg eager (pureFns cfg eager env) env d a b, (pureFns cfg eager env).defeq d a b

theorem CSOK.defeq_insert (henv : EnvWF env) {s : CState} {d : Nat} {a b : Expr} {r : Bool}
    (hs : CSOK cfg eager env s) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (h : defeqBody cfg eager (pureFns cfg eager env) env d a b = .ok r) :
    CSOK cfg eager env { s with defeqC := s.defeqC.insert (a, b) r } := by
  -- the clause is curried in the key pair
  exact { hs with plain := { hs.plain with
    defeqC := fun a' b' r' => HashMap.insert_backed
      (P := fun (k : Expr × Expr) r => ∀ d, k.1.wscopedB d = true → k.2.wscopedB d = true →
        isDefEqCore cfg eager env d k.1 k.2 = .ok r)
      (fun k v => hs.plain.defeqC k.1 k.2 v) (fun d' hda' hdb' => by
        rw [isDefEqCore_depth_inv henv hda' hdb' hwa.to_wscopedB hwb.to_wscopedB,
          isDefEqCore_unfold]
        exact h) (a', b') r' } }

/-- The defeq memo wrapper simulates the pure defeq one unfolding
on from its body. -/
theorem memoBI_defeq_spec (henv : EnvWF env)
    (hbody : BodySpecB cfg eager env (defeqBodyI cfg.mode (mkFEnv env) eager r₀)
      (defeqBody cfg eager (pureFns cfg eager env) env))
    {s₀ : CState} {d : Nat} {a b : Expr} (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ (stepFns cfg.mode (mkFEnv env) eager r₀ rE).defeq d a b
    ⦃fun r s' => CSOK cfg eager env s' ∧ (pureFns cfg eager env).defeq d a b = .ok r; ⊤⦄ := by
  rw [stepFns_defeq]
  sym only [conleche_grind, CSOK.defeq_insert henv] =>
    vcgen [memoBI, hbody.triple] <;> finish

end Wrappers

/-! ## The knot induction -/

/-! ### The simulation at run level

The fields of `SSimCSound` as the run-level simulations `SimC` (the knot's motives speak of
runs, `SimCEff.lean`). -/

section Sim

variable {lim : Nat} {eager : Bool} {env : Env} {r₀ : CoreFnsC}

theorem SSimC.whnfCore_sim (ih : SSimCSound (.verified lim) eager env r₀) {c : Bool} {s₀ : CState}
    {d : Nat} {i e : Expr} (hs : CSOK (.verified lim) eager env s₀) (hr : RelC i e)
    (hw : Expr.WScoped d e) :
    SimC (.verified lim) eager env s₀ (RelEC d) (r₀.whnfCore (.ofCheap c) d i)
      ((pureFns (.verified lim) eager env).whnfCore c d e) := by
  obtain rfl := hr
  exact SimC.of_triple relEC_diag (triple_sound (ih.whnfCore hs hw False.elim))

theorem SSimC.whnf_sim (ih : SSimCSound (.verified lim) eager env r₀) {s₀ : CState} {d : Nat}
    {i e : Expr} (hs : CSOK (.verified lim) eager env s₀) (hr : RelC i e) (hw : Expr.WScoped d e) :
    SimC (.verified lim) eager env s₀ (RelEC d) (r₀.whnf d i)
      ((pureFns (.verified lim) eager env).whnf d e) := by
  obtain rfl := hr
  exact SimC.of_triple relEC_diag (triple_sound (ih.whnf hs hw False.elim))

theorem SSimC.infer_sim (ih : SSimCSound (.verified lim) eager env r₀) {s₀ : CState} {d : Nat}
    {i e : Expr} (hs : CSOK (.verified lim) eager env s₀) (hr : RelC i e) (hw : Expr.WScoped d e) :
    SimC (.verified lim) eager env s₀ (RelEC d) (r₀.infer false d i)
      ((pureFns (.verified lim) eager env).infer d e) := by
  obtain rfl := hr
  exact SimC.of_triple relEC_diag (triple_sound (ih.infer hs hw False.elim))

theorem SSimC.inferIO_sim (ih : SSimCSound (.verified lim) eager env r₀) {s₀ : CState} {d : Nat}
    {i e : Expr} (hs : CSOK (.verified lim) eager env s₀) (hr : RelC i e) (hw : Expr.WScoped d e) :
    SimC (.verified lim) eager env s₀ (RelEC d) (r₀.infer true d i)
      ((pureFns (.verified lim) eager env).inferIO d e) := by
  obtain rfl := hr
  exact SimC.of_triple relEC_diag (triple_sound (ih.inferIO hs hw False.elim))

theorem SSimC.defeq_sim (ih : SSimCSound (.verified lim) eager env r₀) {s₀ : CState} {d : Nat}
    {i j a b : Expr} (hs : CSOK (.verified lim) eager env s₀) (hi : RelC i a) (hj : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC (.verified lim) eager env s₀ RelVC (r₀.defeq d i j)
      ((pureFns (.verified lim) eager env).defeq d a b) := by
  obtain rfl := hi
  obtain rfl := hj
  exact SimC.of_tripleVC (triple_sound (ih.defeq hs hwa hwb False.elim))

theorem SSimC.defeqE_sim (ih : SSimCSound (.verified lim) eager env r₀) {s₀ : CState} {d : Nat}
    {i j a b : Expr} (hs : CSOK (.verified lim) eager env s₀) (hi : RelC i a) (hj : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC (.verified lim) eager env s₀ RelVC (r₀.defeqE d i j)
      ((pureFns (.verified lim) eager env).defeqE d a b) := by
  obtain rfl := hi
  obtain rfl := hj
  exact SimC.of_tripleVC (triple_sound (ih.defeqE hs hwa hwb False.elim))

end Sim

/-- **One unfolding of the knot keeps the simulation**: at the entry points `r₀` of a tower, and
those of the eager one (`rE`), it holds of the bodies over them. -/
theorem SSimC.step {env : Env} {r₀ rE : CoreFnsC} (henv : EnvWF env)
    (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    (ihE : SSimCSound (.verified lim) true env rE) :
    SSimCSound (.verified lim) eager env (stepFns .verified (mkFEnv env) eager r₀ rE) where
  whnfCore hs hw _ := triple_of_top (whnfCoreI_spec (whnfCoreBodyC_spec ih henv) hs hw)
  whnf hs hw _ := triple_of_top (memoEI_whnf_spec henv (whnfTopC_spec ih il henv) hs hw)
  infer hs hw _ := triple_of_top (memoEI_infer_spec henv (inferBodyC_spec ih henv) hs hw)
  defeq hs hwa hwb _ := triple_of_top (memoBI_defeq_spec henv
    (fun hs hwa hwb => triple_sound
      (defeqBodyC_spec ih henv (lazyLoopSpec ih henv) hs hwa hwb False.elim))
    hs hwa hwb)
  -- the eager slot (task #353): the eager tower's memoized `defeq`
  -- on the eager tower's memos (task #361); its pure side has the
  -- eager tower's runs (`defeqE_def`)
  defeqE {s₀ d a b} hs hwa hwb _ := by
    show ⦃fun s => s = s₀⦄ withEagerMemos eager (rE.defeq d a b)
      ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
        (pureFns (.verified lim) true env).defeq d a b = .ok v; FailsOnly False⦄
    exact triple_of_top (SimC.eagerMemos (cfg := .verified lim) (env := env) hs
      (fun hs₁ => ihE.defeq_sim hs₁ rfl rfl hwa hwb)).tripleVC
  -- the io slot (task #172 B4): the io body at every mode, in both
  -- knots
  inferIO hs hw _ :=
    triple_of_top (memoEI_inferIO_spec henv (inferBodyIOC_spec ih henv) hs hw)

/-! ### What the induction claims of each entry point

In both towers.  Each claim speaks of the runs that answer, so it is admissible. -/

section Motives

variable (env : Env)

/-- `whnfCore`: the simulation, and what it does inside `whnf`'s loop.  The last clause sets one run
of the function against another run of it, which a greater function has too. -/
def CoreP (lim : Nat) (f : Bool → CoreAt → Nat → Expr → CheckCM Expr) : Prop := ∀ eager,
  (∀ {c : Bool} {s₀ : CState} {d : Nat} {i e : Expr}, CSOK (.verified lim) eager env s₀ → RelC i e →
    Expr.WScoped d e → SimC (.verified lim) eager env s₀ (RelEC d) (f eager (.ofCheap c) d i)
      ((pureFns (.verified lim) eager env).whnfCore c d e)) ∧
  (∀ {s s' : CState} {d : Nat} {e v : Expr}, CSOK (.verified lim) eager env s →
    (HasSpecs s ∨ isOpen e = false) → LTm s.loops.specs d e → f eager .loops d e s = .ok (v, s') →
    LRes (.verified lim) eager env AnyArgs e v s s' ∧ (¬ HasSpecs s' → f eager .full d e s = .ok (v, s')))
def WhnfP (lim : Nat) (f : Bool → Nat → Expr → CheckCM Expr) : Prop := ∀ eager {s₀ : CState} {d : Nat}
  {i e : Expr}, CSOK (.verified lim) eager env s₀ → RelC i e → Expr.WScoped d e →
  SimC (.verified lim) eager env s₀ (RelEC d) (f eager d i) ((pureFns (.verified lim) eager env).whnf d e)
def InP (lim : Nat) (f : Bool → Nat → Expr → CheckCM Expr) : Prop := ∀ eager {s s' : CState} {d : Nat}
  {e v : Expr}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
  f eager d e s = .ok (v, s') → LRes (.verified lim) eager env (· = 0) e v s s' ∧
    (isOpen e = false ∨ isOpen v = false → FinalOK (.verified lim) eager env s'.loops.specs v) ∧
    (MarkHead s'.loops.specs v → v = e ∧ whnfEasy e = true)
def RuleP (lim : Nat) (f : Bool → Nat → Expr → CheckCM Expr) : Prop := ∀ eager {s s' : CState} {d : Nat}
  {e v : Expr}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
  f eager d e s = .ok (v, s') → LRes (.verified lim) eager env AnyArgs e v s s' ∧
    ¬ MarkHead s'.loops.specs v
def InferP (lim : Nat) (f : Bool → Bool → Nat → Expr → CheckCM Expr) : Prop := ∀ eager,
  (∀ {s₀ : CState} {d : Nat} {i e : Expr}, CSOK (.verified lim) eager env s₀ → RelC i e →
    Expr.WScoped d e → SimC (.verified lim) eager env s₀ (RelEC d) (f eager false d i)
      ((pureFns (.verified lim) eager env).infer d e)) ∧
  (∀ {s₀ : CState} {d : Nat} {i e : Expr}, CSOK (.verified lim) eager env s₀ → RelC i e →
    Expr.WScoped d e → SimC (.verified lim) eager env s₀ (RelEC d) (f eager true d i)
      ((pureFns (.verified lim) eager env).inferIO d e))
def DefeqP (lim : Nat) (f : Bool → Nat → Expr → Expr → CheckCM Bool) : Prop := ∀ eager {s₀ : CState} {d : Nat}
  {i j a b : Expr}, CSOK (.verified lim) eager env s₀ → RelC i a → RelC j b → Expr.WScoped d a →
  Expr.WScoped d b → SimC (.verified lim) eager env s₀ RelVC (f eager d i j)
    ((pureFns (.verified lim) eager env).defeq d a b)
def DefeqEP (lim : Nat) (f : Bool → Nat → Expr → Expr → CheckCM Bool) : Prop := ∀ eager {s₀ : CState} {d : Nat}
  {i j a b : Expr}, CSOK (.verified lim) eager env s₀ → RelC i a → RelC j b → Expr.WScoped d a →
  Expr.WScoped d b → SimC (.verified lim) eager env s₀ RelVC (f eager d i j)
    ((pureFns (.verified lim) eager env).defeqE d a b)

variable {env}

open Lean.Order

theorem CoreP.admissible : admissible (CoreP env lim) := by
  refine admissible_pi _ fun eager => admissible_and _ _ ?_ ?_
  · repeat' refine admissible_pi _ fun _ => ?_
    exact admissible_at4 _ _ _ _ _ _ (CheckM.admissible_eq_ok _ _)
  · refine admissible_pi _ fun s => admissible_pi _ fun s' => admissible_pi _ fun d =>
      admissible_pi _ fun e => admissible_pi _ fun v => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => admissible_pi _ fun _ => ?_
    exact admissible_run_up (fun f : Bool → CoreAt → Nat → Expr → CheckCM Expr => f eager .loops d e s)
      (fun P hP => admissible_at4 _ _ _ _ _ P hP) _ _
      fun f g hfg h => ⟨h.1, fun hn => CheckM.ok_of_le (hfg eager .full d e s) (h.2 hn)⟩
theorem WhnfP.admissible : admissible (WhnfP env lim) := by
  unfold WhnfP
  repeat' refine admissible_pi _ fun _ => ?_
  exact admissible_at3 _ _ _ _ _ (CheckM.admissible_eq_ok _ _)
theorem InP.admissible : admissible (InP env lim) := by
  unfold InP
  repeat' refine admissible_pi _ fun _ => ?_
  exact admissible_at3 _ _ _ _ _ (CheckM.admissible_eq_ok _ _)
theorem RuleP.admissible : admissible (RuleP env lim) := by
  unfold RuleP
  repeat' refine admissible_pi _ fun _ => ?_
  exact admissible_at3 _ _ _ _ _ (CheckM.admissible_eq_ok _ _)
theorem DefeqP.admissible : admissible (DefeqP env lim) := by
  unfold DefeqP
  repeat' refine admissible_pi _ fun _ => ?_
  exact admissible_at4 _ _ _ _ _ _ (CheckM.admissible_eq_ok _ _)
theorem DefeqEP.admissible : admissible (DefeqEP env lim) := by
  unfold DefeqEP
  repeat' refine admissible_pi _ fun _ => ?_
  exact admissible_at4 _ _ _ _ _ _ (CheckM.admissible_eq_ok _ _)
theorem InferP.admissible : admissible (InferP env lim) := by
  refine admissible_pi _ fun eager => admissible_and _ _ ?_ ?_ <;>
  · repeat' refine admissible_pi _ fun _ => ?_
    exact admissible_at4 _ _ _ _ _ _ (CheckM.admissible_eq_ok _ _)

end Motives

open Lean.Order in
/-- **The cached knot simulates the pure knot**, in both towers, and its entry points inside
`whnf`'s loop do what they claim (`LSim`).  By fixpoint induction: every clause speaks of an entry
point's answers, so it holds of the least fixed point where one unfolding (`SSimC.step`, `LSim.step`)
keeps it. -/
private theorem ssimC_all (env : Env) (henv : EnvWF env) :
    ∀ eager, SSimCSound (.verified lim) eager env (cachedFns .verified (mkFEnv env) eager) ∧
      LSim lim eager env (cachedFns .verified (mkFEnv env) eager) := by
  -- beside its claim every entry point keeps the specialised recursors
  let K₃ {A B C α : Type} (f : A → B → C → CheckCM α) : Prop := ∀ S a b c, Keeps S (f a b c)
  let K₄ {A B C D α : Type} (f : A → B → C → D → CheckCM α) : Prop := ∀ S a b c d, Keeps S (f a b c d)
  have hK₃ {A B C α : Type} : admissible (K₃ (A := A) (B := B) (C := C) (α := α)) :=
    admissible_pi _ fun _ => admissible_keeps3
  have hK₄ {A B C D α : Type} : admissible (K₄ (A := A) (B := B) (C := C) (D := D) (α := α)) :=
    admissible_pi _ fun _ => admissible_keeps4
  -- the hypotheses on the seven entry points are the two records at each tower
  have pack : ∀ {f₁ f₂ f₃ f₄ f₅ f₆ f₇}, CoreP env lim f₁ ∧ K₄ f₁ → DefeqEP env lim f₂ ∧ K₄ f₂ →
      DefeqP env lim f₃ ∧ K₄ f₃ → InferP env lim f₄ ∧ K₄ f₄ → RuleP env lim f₅ ∧ K₃ f₅ →
      InP env lim f₆ ∧ K₃ f₆ → WhnfP env lim f₇ ∧ K₃ f₇ → ∀ eager,
      SSimCSound (.verified lim) eager env ⟨f₁ eager, f₇ eager, f₆ eager, f₅ eager, f₄ eager, f₃ eager, f₂ eager⟩ ∧
      LSim lim eager env ⟨f₁ eager, f₇ eager, f₆ eager, f₅ eager, f₄ eager, f₃ eager, f₂ eager⟩ :=
    fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ eager =>
      ⟨{ whnfCore := fun hs hw _ => triple_of_top (((h₁.1 eager).1 hs rfl hw).triple relEC_inv)
         whnf := fun hs hw _ => triple_of_top ((h₇.1 eager hs rfl hw).triple relEC_inv)
         infer := fun hs hw _ => triple_of_top (((h₄.1 eager).1 hs rfl hw).triple relEC_inv)
         defeq := fun hs hwa hwb _ => triple_of_top (h₃.1 eager hs rfl rfl hwa hwb).tripleVC
         defeqE := fun hs hwa hwb _ => triple_of_top (h₂.1 eager hs rfl rfl hwa hwb).tripleVC
         inferIO := fun hs hw _ => triple_of_top (((h₄.1 eager).2 hs rfl hw).triple relEC_inv) },
       { core := (h₁.1 eager).2, inn := h₆.1 eager, rule := h₅.1 eager
         keeps := fun S => ⟨h₁.2 S eager, h₇.2 S eager, h₆.2 S eager, h₅.2 S eager, h₄.2 S eager,
           h₃.2 S eager, h₂.2 S eager⟩ }⟩
  -- one unfolding of the knot, at each tower
  have step : ∀ {f₁ f₂ f₃ f₄ f₅ f₆ f₇}, CoreP env lim f₁ ∧ K₄ f₁ → DefeqEP env lim f₂ ∧ K₄ f₂ →
      DefeqP env lim f₃ ∧ K₄ f₃ → InferP env lim f₄ ∧ K₄ f₄ → RuleP env lim f₅ ∧ K₃ f₅ →
      InP env lim f₆ ∧ K₃ f₆ → WhnfP env lim f₇ ∧ K₃ f₇ → ∀ eager,
      let r₀ (eager) : CoreFnsC :=
        ⟨f₁ eager, f₇ eager, f₆ eager, f₅ eager, f₄ eager, f₃ eager, f₂ eager⟩
      SSimCSound (.verified lim) eager env (stepFns .verified (mkFEnv env) eager (r₀ eager) (r₀ true)) ∧
      LSim lim eager env (stepFns .verified (mkFEnv env) eager (r₀ eager) (r₀ true)) :=
    fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ eager =>
      have h := pack h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨SSimC.step henv (h eager).1 (h eager).2 (h true).1,
        LSim.step henv (h eager).1 (h eager).2 (h true).2.keeps⟩
  have h := whnfCoreI.mutual_fixpoint_induct .verified (mkFEnv env)
    (fun f => CoreP env lim f ∧ K₄ f) (fun f => DefeqEP env lim f ∧ K₄ f)
    (fun f => DefeqP env lim f ∧ K₄ f) (fun f => InferP env lim f ∧ K₄ f)
    (fun f => RuleP env lim f ∧ K₃ f) (fun f => InP env lim f ∧ K₃ f) (fun f => WhnfP env lim f ∧ K₃ f)
    (admissible_and _ _ CoreP.admissible hK₄) (admissible_and _ _ DefeqEP.admissible hK₄)
    (admissible_and _ _ DefeqP.admissible hK₄) (admissible_and _ _ InferP.admissible hK₄)
    (admissible_and _ _ RuleP.admissible hK₃) (admissible_and _ _ InP.admissible hK₃)
    (admissible_and _ _ WhnfP.admissible hK₃)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      have h := step h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨fun eager => ⟨(h eager).1.whnfCore_sim, (h eager).2.core⟩,
        fun S eager => ((h eager).2.keeps S).whnfCore⟩)
    -- the eager slot (task #353): the eager tower's memoized `defeq`
    -- on the eager tower's memos (task #361)
    (fun _ h₃ =>
      ⟨fun eager _ _ _ _ _ _ hs hda hdb hwa hwb =>
        SimC.eagerMemos hs (fun hs₁ => h₃.1 true hs₁ hda hdb hwa hwb),
        fun S _ _ _ _ => withEagerMemos_keeps S fun _ => h₃.2 S true _ _ _⟩)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      have h := step h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨fun eager => (h eager).1.defeq_sim, fun S eager => ((h eager).2.keeps S).defeq⟩)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      have h := step h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨fun eager => ⟨(h eager).1.infer_sim, (h eager).1.inferIO_sim⟩,
        fun S eager => ((h eager).2.keeps S).infer⟩)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      have h := step h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨fun eager => (h eager).2.rule, fun S eager => ((h eager).2.keeps S).whnfRule⟩)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      have h := step h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨fun eager => (h eager).2.inn, fun S eager => ((h eager).2.keeps S).whnfIn⟩)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      have h := step h₁ h₂ h₃ h₄ h₅ h₆ h₇
      ⟨fun eager => (h eager).1.whnf_sim, fun S eager => ((h eager).2.keeps S).whnf⟩)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact pack h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- The cached knot simulates the pure knot. -/
theorem ssimC (env : Env) (henv : EnvWF env) :
    SSimCSound (.verified lim) eager env (cachedFns .verified (mkFEnv env) eager) :=
  (ssimC_all env henv eager).1

/-- The loops' entry points of the cached knot reduce as the specification. -/
theorem lsimC (env : Env) (henv : EnvWF env) :
    LSim lim eager env (cachedFns .verified (mkFEnv env) eager) := (ssimC_all env henv eager).2

end ConLeche.Cached
