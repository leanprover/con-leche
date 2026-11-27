module

public import ConLeche.Verify.Cached.DiscC5
import ConLeche.Verify.Cached.Grind

public section

/-!
# The cached knot: memo wrappers and the conditional simulation

`SSimC mode eager env f` (task #163; declared in
`ConLeche/Verify/Cached/DiscC1.lean`): at fuel `f`, every cached entry point
(`whnfI mode (mkFEnv env) eager f`, …) simulates the
corresponding fueled family on well-scoped inputs.  This module
proves the *memo-wrapper step*: from per-body simulation walks at fuel
`f` (`ConLeche/Verify/Cached/DiscC4-5.lean`), each entry point simulates
at `f + 1` — a cache hit consumes the backed `CSOK` clause at the query
key (an *erasure-function* of the key, so it yields the pure run at the
query's erasure directly), a miss runs the body walk and re-inserts the
result in the depth-universal form via the `Expr`-side depth-invariance
theorems (`ConLeche/Verify/Deep.lean`).  `ssimC` then ties the two by
fuel induction.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche
open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool}

/-! ## The memo-wrapper steps -/

section Wrappers

variable {env : Env} {f : Nat}

/-! ### The whnfCore entry point

The memos are the loop's (`whnfCoreLoopI`, `whnfCoreLoopC_spec`): the
entry point runs the body one level down, which answers the chained
`whnfCore` itself (`whnfCoreBodyC_spec`). -/

/-- The whnfCore entry point simulates the fueled whnfCore. -/
theorem whnfCoreI_spec
    (hbody : ∀ c, BodySpec mode eager env
      (whnfCoreBodyI mode (mkFEnv env) eager f c)
      (fun d i => (pureFns mode eager env).whnfCore c d i))
    {c : Bool} {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK mode eager env s₀)
    (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ whnfCoreI mode (mkFEnv env) eager (f + 1) c d i
    ⦃fun r s' => CSOK mode eager env s' ∧ ((pureFns mode eager env).whnfCore c d i) = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  sym only [conleche_grind] =>
    vcgen [whnfCoreI.eq_def, BodySpec.triple (hbody c)] <;> finish

/-! ### The whnf memo, by `vcgen` and `grind`

A hit reads the backed `CSOK.whnfC` clause at the query (`CSOK.whnf_hit`);
a miss runs the body and inserts its answer, backed one fuel up by the
depth-invariant run (`CSOK.whnf_insert`, `Runs.whnf_of_body`); an easy
case returns before the memo (`whnfEasy`, `Runs.whnf_easy`). -/

/-- An easy case is its own whnf answer: it head-normalizes to itself,
is no literal operation and does not unfold. -/
theorem whnf_easy {d : Nat} {i : Expr} (h : whnfEasy i = true) :
    (pureFns mode eager env).whnf d i = .ok i := by
  obtain ⟨n, hn⟩ := whnfLoopFuel_succ
  rw [whnf_def, whnf_unfold]
  show whnfLoop (pureFns mode eager env) env d whnfLoopFuel i = .ok i
  rw [hn]
  show whnfStep (pureFns mode eager env) env d _ i = _
  unfold whnfStep
  rw [whnfCore_def, whnfCore_unfold]
  cases i <;> first | rfl | exact nomatch h
grind_pattern [conleche_grind] whnf_easy => (pureFns mode eager env).whnf d i

/-- A whnf memo hit answers the fueled whnf. -/
theorem CSOK.whnf_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hl : s.whnfC[i]? = some r) (hw : Expr.WScoped d i) :
    ((pureFns mode eager env).whnf d i) = .ok r := by
  exact hs.whnfC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.whnf_hit =>
  CSOK mode eager env s, s.whnfC[i]?, some r, (pureFns mode eager env).whnf d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the `Runs` term above. -/
theorem CSOK.whnf_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hl : s.whnfC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact whnf_WScoped henv (hs.whnfC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.whnf_hit_ws =>
  CSOK mode eager env s, s.whnfC[i]?, Expr.WScoped d r

/-- The whnf slot is its body (the knot's unfolding, `whnf_unfold`), keyed by
both terms: the memo wrapper's body answer and its whnf goal. -/
theorem whnf_eq_body (d : Nat) (i : Expr) :
    (pureFns mode eager env).whnf d i = whnfBody (pureFns mode eager env) env d i :=
  whnf_unfold env d i
grind_pattern [conleche_grind] whnf_eq_body =>
  whnfBody (pureFns mode eager env) env d i, (pureFns mode eager env).whnf d i

/-- Inserting a body answer into the whnf memo keeps the invariant: the
entry is backed one fuel up at every depth the key is scoped at. -/
theorem CSOK.whnf_insert (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hw : Expr.WScoped d i)
    (h : (whnfBody (pureFns mode eager env) env d i) = .ok r) :
    CSOK mode eager env { s with whnfC := s.whnfC.insert i r } := by
  exact { hs with
    whnfC := HashMap.insert_backed hs.whnfC fun d' hd' => by
      rw [whnf_depth_inv henv hd' hw.to_wscopedB, whnf_unfold]; exact h }

/-- The whnf memo wrapper simulates the fueled whnf at one fuel more
than its body.  `CSOK.whnf_insert` is in the `sym` list instantiated at
`henv`: its pattern is the inserted state, which every miss builds. -/
theorem memoEI_whnf_spec (henv : EnvWF env)
    (hbody : BodySpec mode eager env (whnfBodyI mode (mkFEnv env) eager f)
      (whnfBody (pureFns mode eager env) env))
    {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ whnfI mode (mkFEnv env) eager (f + 1) d i
    ⦃fun r s' => CSOK mode eager env s' ∧ ((pureFns mode eager env).whnf d i) = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  sym only [conleche_grind, CSOK.whnf_insert henv] =>
    vcgen [whnfI.eq_def, memoEI, hbody.triple] <;> finish

/-! ### The infer memo -/

/-- An infer memo hit answers the fueled infer. -/
theorem CSOK.infer_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hl : s.inferC[i]? = some r) (hw : Expr.WScoped d i) :
    ((pureFns mode eager env).infer d i) = .ok r := by
  exact hs.inferC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.infer_hit =>
  CSOK mode eager env s, s.inferC[i]?, some r, (pureFns mode eager env).infer d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the `Runs` term above. -/
theorem CSOK.infer_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hl : s.inferC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact inferTypeCore_WScoped henv (hs.inferC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.infer_hit_ws =>
  CSOK mode eager env s, s.inferC[i]?, Expr.WScoped d r

/-- The infer slot is its body (`inferTypeCore_unfold`). -/
theorem infer_eq_body (d : Nat) (i : Expr) :
    (pureFns mode eager env).infer d i = inferBody (pureFns mode eager env) env d i :=
  inferTypeCore_unfold env d i
grind_pattern [conleche_grind] infer_eq_body =>
  inferBody (pureFns mode eager env) env d i, (pureFns mode eager env).infer d i

theorem CSOK.infer_insert (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hw : Expr.WScoped d i)
    (h : (inferBody (pureFns mode eager env) env d i) = .ok r) :
    CSOK mode eager env { s with inferC := s.inferC.insert i r } := by
  exact { hs with
    inferC := HashMap.insert_backed hs.inferC fun d' hd' => by
      rw [inferTypeCore_depth_inv henv hd' hw.to_wscopedB, inferTypeCore_unfold]; exact h }

/-- The infer memo wrapper simulates the fueled infer at one fuel more
than its body. -/
theorem memoEI_infer_spec (henv : EnvWF env)
    (hbody : BodySpec mode eager env (inferBodyI mode (mkFEnv env) eager f false)
      (inferBody (pureFns mode eager env) env))
    {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ inferI mode (mkFEnv env) eager (f + 1) false d i
    ⦃fun r s' => CSOK mode eager env s' ∧ ((pureFns mode eager env).infer d i) = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  sym only [conleche_grind, CSOK.infer_insert henv] =>
    vcgen [inferI.eq_def, memoEI, hbody.triple] <;> finish

/-! ### The io memo (task #172 B4)

The slot is the io body under its own memo (`CState.inferIOC`); a hit
consumes the io clause — the weaker one — and a miss re-inserts in
depth-universal form through `inferTypeIO_depth_inv`. -/

/-- An io memo hit answers the fueled io slot. -/
theorem CSOK.inferIO_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hl : s.inferIOC[i]? = some r) (hw : Expr.WScoped d i) :
    ((pureFns mode eager env).inferIO d i) = .ok r := by
  exact hs.inferIOC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.inferIO_hit =>
  CSOK mode eager env s, s.inferIOC[i]?, some r, (pureFns mode eager env).inferIO d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the `Runs` term above. -/
theorem CSOK.inferIO_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hl : s.inferIOC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact inferTypeIO_WScoped henv (hs.inferIOC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.inferIO_hit_ws =>
  CSOK mode eager env s, s.inferIOC[i]?, Expr.WScoped d r

/-- The io slot is the io body over the knot's io view (`inferTypeIO_unfold`). -/
theorem inferIO_eq_body (d : Nat) (i : Expr) :
    (pureFns mode eager env).inferIO d i =
      inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env d i :=
  inferTypeIO_unfold env d i
grind_pattern [conleche_grind] inferIO_eq_body =>
  inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env d i,
  (pureFns mode eager env).inferIO d i

theorem CSOK.inferIO_insert (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK mode eager env s) (hw : Expr.WScoped d i)
    (h : (inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env d i) = .ok r) :
    CSOK mode eager env { s with inferIOC := s.inferIOC.insert i r } := by
  exact { hs with
    inferIOC := HashMap.insert_backed hs.inferIOC fun d' hd' => by
      rw [inferTypeIO_depth_inv henv hd' hw.to_wscopedB, inferTypeIO_unfold]; exact h }

/-- The io memo wrapper simulates the fueled io slot at one fuel more
than its body. -/
theorem memoEI_inferIO_spec (henv : EnvWF env)
    (hbody : BodySpec mode eager env
      (inferBodyIOI mode (mkFEnv env) eager f)
      (inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env))
    {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ inferI mode (mkFEnv env) eager (f + 1) true d i
    ⦃fun r s' => CSOK mode eager env s' ∧ ((pureFns mode eager env).inferIO d i) = .ok r ∧
      Expr.WScoped d r; ⊤⦄ := by
  sym only [conleche_grind, CSOK.inferIO_insert henv] =>
    vcgen [inferI.eq_def, memoEI, hbody.triple] <;> finish

/-! ### The defeq memo -/

/-- A defeq memo hit answers the fueled defeq. -/
theorem CSOK.defeq_hit {s : CState} {d : Nat} {a b : Expr} {r : Bool}
    (hs : CSOK mode eager env s) (hl : s.defeqC[(a, b)]? = some r) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) :
    ((pureFns mode eager env).defeq d a b) = .ok r := by
  exact hs.defeqC a b r hl d hwa.to_wscopedB hwb.to_wscopedB
grind_pattern [conleche_grind] CSOK.defeq_hit =>
  CSOK mode eager env s, s.defeqC[(a, b)]?, some r, (pureFns mode eager env).defeq d a b

/-- The defeq slot is its body (`isDefEqCore_unfold`). -/
theorem defeq_eq_body (d : Nat) (a b : Expr) :
    (pureFns mode eager env).defeq d a b = defeqBody mode eager (pureFns mode eager env) env d a b :=
  isDefEqCore_unfold env d a b
grind_pattern [conleche_grind] defeq_eq_body =>
  defeqBody mode eager (pureFns mode eager env) env d a b, (pureFns mode eager env).defeq d a b

theorem CSOK.defeq_insert (henv : EnvWF env) {s : CState} {d : Nat} {a b : Expr} {r : Bool}
    (hs : CSOK mode eager env s) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (h : (defeqBody mode eager (pureFns mode eager env) env d a b) = .ok r) :
    CSOK mode eager env { s with defeqC := s.defeqC.insert (a, b) r } := by
  -- the clause is curried in the key pair
  exact { hs with
    defeqC := fun a' b' r' => HashMap.insert_backed
      (P := fun k r => ∀ d, k.1.wscopedB d = true → k.2.wscopedB d = true →
        isDefEqCore mode eager env d k.1 k.2 = .ok r)
      (fun k v => hs.defeqC k.1 k.2 v) (fun d' hda' hdb' => by
        rw [isDefEqCore_depth_inv henv hda' hdb' hwa.to_wscopedB hwb.to_wscopedB,
          isDefEqCore_unfold]
        exact h) (a', b') r' }

/-- The defeq memo wrapper simulates the fueled defeq at one fuel more
than its body. -/
theorem memoBI_defeq_spec (henv : EnvWF env)
    (hbody : BodySpecB mode eager env (defeqBodyI mode (mkFEnv env) eager f)
      (defeqBody mode eager (pureFns mode eager env) env))
    {s₀ : CState} {d : Nat} {a b : Expr} (hs : CSOK mode eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ defeqI mode (mkFEnv env) eager (f + 1) d a b
    ⦃fun r s' => CSOK mode eager env s' ∧ ((pureFns mode eager env).defeq d a b) = .ok r; ⊤⦄ := by
  sym only [conleche_grind, CSOK.defeq_insert henv] =>
    vcgen [defeqI.eq_def, memoBI, hbody.triple] <;> finish

end Wrappers

/-! ## The knot induction -/

private theorem ssimC_all (env : Env) (henv : EnvWF env) :
    ∀ (f : Nat) (eager : Bool), SSimC .verified eager env f
  | 0, _ => ssimC_zero env
  | f + 1, eager =>
    { whnfCore := fun hs hden hw => by
        obtain rfl := hden
        exact SimC.of_triple relEC_diag (whnfCoreI_spec
          (whnfCoreBodyC_spec (ssimC_all env henv f eager) henv)
          hs hw)
      whnf := fun hs hden hw => by
        obtain rfl := hden
        exact SimC.of_triple relEC_diag (memoEI_whnf_spec henv
          (whnfBodyC_spec (ssimC_all env henv f eager) henv) hs hw)
      infer := fun hs hden hw => by
        obtain rfl := hden
        exact SimC.of_triple relEC_diag (memoEI_infer_spec henv
          (inferBodyC_spec (ssimC_all env henv f eager) henv) hs hw)
      defeq := fun hs hdena hdenb hwa hwb => by
        obtain rfl := hdena
        obtain rfl := hdenb
        exact SimC.of_tripleVC (memoBI_defeq_spec henv
          (fun hs hwa hwb => defeqBodyC_spec (ssimC_all env henv f eager) henv hs hwa hwb)
          hs hwa hwb)
      -- the eager slot (task #353): the eager tower's memoized `defeq`
      -- on the eager tower's memos (task #361); its fueled side has the
      -- eager tower's runs (`defeqE_def`)
      defeqE := fun {s₀ d i j a b} hs hdena hdenb hwa hwb => by
        -- the eager slot is the eager tower's defeq (`defeqE_def`, by definition)
        show SimC .verified eager env s₀ RelVC _ ((pureFns .verified true env).defeq d a b)
        have hE : defeqEI .verified (mkFEnv env) eager (f + 1) d i j =
            withEagerMemos eager (defeqI .verified (mkFEnv env) true (f + 1) d i j) := by
          rw [defeqEI.eq_def, defeqI.eq_def]
        rw [hE]
        obtain rfl := hdena
        obtain rfl := hdenb
        exact SimC.eagerMemos hs (fun hs₁ => SimC.of_tripleVC (memoBI_defeq_spec henv
          (fun hs hwa hwb =>
            defeqBodyC_spec (ssimC_all env henv f true) henv hs hwa hwb)
          hs₁ hwa hwb))
      -- the io slot (task #172 B4): the io body at every mode, in both
      -- knots
      inferIO := fun hs hden hw => by
        obtain rfl := hden
        exact SimC.of_triple relEC_diag (memoEI_inferIO_spec henv
          (inferBodyIOC_spec (ssimC_all env henv f eager) henv) hs hw) }

/-- The cached knot simulates the fueled families at
every fuel.  The wrapper steps tie each entry point at `f + 1` to the
body walks at `f`, which consume the simulation at `f` as their
induction hypothesis — at the knot's flag and, for the eager slot, at
`eager := true` (task #353), so the induction runs over both flags. -/
theorem ssimC (env : Env) (henv : EnvWF env) (f : Nat) :
    SSimC .verified eager env f :=
  ssimC_all env henv f eager

end ConLeche.Cached
