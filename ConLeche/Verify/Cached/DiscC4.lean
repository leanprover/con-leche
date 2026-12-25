module

import ConLeche.Verify.Cached.Admissible
public import ConLeche.Verify.Cached.BinderLoopC
import ConLeche.Verify.BetaSpine
import ConLeche.Verify.Cached.IndWalksC
import ConLeche.Verify.LooseBVar
public import ConLeche.Verify.ProjGuard

public section

/-!
# Cached body walks, part 4: head normalization and the whnf loop

Simulation walks (task #163) for the cached `reduceProjCoreI`,
`whnfAppI`/`betaPeelI`, `whnfCoreStepI`/`whnfCoreLoopI`/`whnfCoreBodyI`,
`whnfLoopI`/`whnfBodyI`, `inferSpineI`/`inferSpineIOI` and
`inferBodyI`/`inferBodyIOI` (`ConLeche/Cached/CoreC.lean`) against the
pure comparands.  Every walk is a `Std.WP` triple proved by
`vcgen` and `grind` (`ConLeche/Verify/Cached/Grind.lean`); the bodies
are stated as `BodySpec`s, which the knot (`KnotC.lean`) consumes.

The loops are unfolded by their own `eq_def` in the `vcgen` list (the
generated per-arm equations of their inner `match` are conditional, which
`vcgen` skips); the pure mirrors' own equation lemmas go into the `sym`
list.  The bodies' `Expr` dispatch is one level deep, so the pure
bodies are unfolded as they are (one equation per constructor); where the
cached body walks a loop the chained specification does not
(`whnfCoreBody`'s head-normalization loop, `inferBody`'s spine), a
guarded answer bridge (`whnfCore_of_cont`, `inferBody_app`,
`inferBodyIO_app`) carries the loop's answer to the body's.

In `inferBodyI` the binder-telescope peel fuel is the constant
`peelFuelM`, opaque to the binder-loop tails, which quantify over the
fuel.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche.Expr Std.WP
open Lean.Order (admissible_pi admissible_pi_apply)
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool}

section Walks

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-! ### The stuck spine

`whnfStuckI` answers a spine whose head is its own head normal form (`isStuckHeadC`) with
the ι step at the one prefix where it can fire, and otherwise with the input.  The
specification mirror `whnfAppW` tries ι at every prefix and rebuilds the spine;
`whnfAppW_stuck` reads it the stuck arm's way, prefix by prefix: everywhere but at the ι
target the ι step answers `none` (`iotaRec_none_of_target`). -/

private theorem isStuckHeadC_getAppFn {h : Expr} (hh : isStuckHeadC h = true) :
    h.getAppFn = h := by
  cases h <;> first | rfl | exact nomatch hh

private theorem isStuckHeadC_getAppArgs {h : Expr} (hh : isStuckHeadC h = true) :
    h.getAppArgs = [] := by
  cases h <;> first | rfl | exact nomatch hh

private theorem ne_lam_of_getAppFn {v h : Expr} (hv : v.getAppFn = h)
    (hh : isStuckHeadC h = true) : ∀ ty b, v ≠ .lam ty b := by
  rintro ty b rfl
  simp [Expr.getAppFn] at hv
  subst hv
  exact nomatch hh

/-- The ι target of a spine head: the spine length `mI + 1` at which the ι step can
fire, where the head is a stored recursor at its own number of levels. -/
def iotaTarget (env : Env) (h : Expr) : Option Nat :=
  match h with
  | .const c us =>
    match env.find? c with
    | some (.recInfo cv mI _ _ _) =>
      if us.length = cv.levelParams.length then some (mI + 1) else none
    | _ => none
  | _ => none

/-! The ι target's arms, one equation each. -/

theorem iotaTarget_rec {h : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (h0 : h = .const c us)
    (h1 : env.find? c = some (.recInfo cv mI rP isK rules)) (h2 : us.length = cv.levelParams.length) :
    iotaTarget env h = some (mI + 1) := by
  subst h0; simp only [iotaTarget, h1, h2, ↓reduceIte]
grind_pattern [conleche_grind] iotaTarget_rec =>
    iotaTarget env h, Expr.const c us, ConstantInfo.recInfo cv mI rP isK rules where
  guard h = .const c us
  guard env.find? c = some (.recInfo cv mI rP isK rules)

theorem iotaTarget_lvl {h : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (h0 : h = .const c us)
    (h1 : env.find? c = some (.recInfo cv mI rP isK rules)) (h2 : ¬ us.length = cv.levelParams.length) :
    iotaTarget env h = none := by
  subst h0; simp only [iotaTarget, h1, h2, ↓reduceIte]
grind_pattern [conleche_grind] iotaTarget_lvl =>
    iotaTarget env h, Expr.const c us, ConstantInfo.recInfo cv mI rP isK rules where
  guard h = .const c us
  guard env.find? c = some (.recInfo cv mI rP isK rules)

theorem iotaTarget_notrec {h : Expr} {c : Name} {us : List Level} (h0 : h = .const c us)
    (h1 : ∀ cv mI rP isK rules, env.find? c = some (.recInfo cv mI rP isK rules) → False) :
    iotaTarget env h = none := by
  subst h0
  cases hf : env.find? c with
  | none => simp only [iotaTarget, hf]
  | some ci =>
    cases ci <;> first | exact (h1 _ _ _ _ _ hf).elim | simp only [iotaTarget, hf]
grind_pattern [conleche_grind] iotaTarget_notrec => iotaTarget env h, Expr.const c us where
  guard h = .const c us

theorem iotaTarget_notconst {h : Expr} (h0 : ∀ c us, h = .const c us → False) :
    iotaTarget env h = none := by
  cases h with
  | const c us => exact (h0 c us rfl).elim
  | _ => rfl

private theorem iotaTarget_pos {h : Expr} {k : Nat}
    (hk : iotaTarget env h = some k) : 0 < k := by
  unfold iotaTarget at hk
  split at hk
  · split at hk
    · split at hk
      · cases hk; omega
      · cases hk
    · cases hk
  · cases hk

/-- Away from its target the ι step answers `none`. -/
private theorem iotaRec_none_of_target {d : Nat} {x h : Expr} (hx : x.getAppFn = h)
    (ht : iotaTarget env h ≠ some x.getAppArgs.length) :
    iotaRec (.verified lim) G env d x = pure none := by
  rw [iotaRec_eq]
  split
  · next c us hfn =>
    split
    · next cv mI rP isK rules hfc =>
      rw [ite_eq_right]
      rintro ⟨hlen, hlvl, -⟩
      apply ht
      rw [← hx, hfn]
      simp [iotaTarget, hfc, hlvl, hlen]
    · rfl
  · rfl

/-- What the stuck arm answers off its ι target. -/
@[expose] def whnfStuckTail (h : Expr) (L : List Expr) (k : Nat) : Option Expr → CheckM WhnfStep
  | some e'' => pure (.cont (Expr.mkAppN e'' (L.drop k)))
  | none => pure (.done (Expr.mkAppN h L))

@[conleche_grind =] theorem whnfStuckTail_some (h : Expr) (L : List Expr) (k : Nat) (e'' : Expr) :
    whnfStuckTail h L k (some e'') = pure (.cont (Expr.mkAppN e'' (L.drop k))) := rfl

@[conleche_grind =] theorem whnfStuckTail_none (h : Expr) (L : List Expr) (k : Nat) :
    whnfStuckTail h L k none = pure (.done (Expr.mkAppN h L)) := rfl

/-- Away from the ι target the spine loop only rebuilds the spine. -/
private theorem whnfAppW_noIota {d : Nat} {h : Expr} (hh : isStuckHeadC h = true) :
    ∀ (args : List Expr) (v : Expr), v.getAppFn = h →
      (∀ k, iotaTarget env h = some k →
        k ≤ v.getAppArgs.length ∨ v.getAppArgs.length + args.length < k) →
      whnfAppW (.verified lim) G env d v args =
        pure (.done (Expr.mkAppN v args))
  | [], v, _, _ => by rw [whnfAppW_nil]; rfl
  | a :: rest, v, hv, hk => by
    rw [whnfAppW_ne_lam _ _ _ (ne_lam_of_getAppFn hv hh)]
    have hlen : (Expr.app v a).getAppArgs.length = v.getAppArgs.length + 1 := by
      simp [Expr.getAppArgs]
    rw [iotaRec_none_of_target (show (Expr.app v a).getAppFn = h from hv) ?_,
      CheckM.pure_bind]
    · refine whnfAppW_noIota hh rest (.app v a) hv ?_
      intro k hk'
      rw [hlen]
      rcases hk k hk' with h₁ | h₁
      · left; omega
      · right; simp only [List.length_cons] at h₁; omega
    · intro heq
      rw [hlen] at heq
      rcases hk _ heq with h₁ | h₁ <;> (try simp only [List.length_cons] at h₁) <;> omega

/-- Up to the ι target the spine loop tries ι there once, and then only rebuilds. -/
private theorem whnfAppW_iota {d : Nat} {h : Expr} (hh : isStuckHeadC h = true) {k : Nat}
    (htk : iotaTarget env h = some k) :
    ∀ (args : List Expr) (v : Expr), v.getAppFn = h →
      v.getAppArgs.length < k → k ≤ v.getAppArgs.length + args.length →
      whnfAppW (.verified lim) G env d v args =
        (iotaRec (.verified lim) G env d
            (Expr.mkAppN v (args.take (k - v.getAppArgs.length))) >>=
          fun o => match o with
            | some e'' => pure (.cont (Expr.mkAppN e'' (args.drop (k - v.getAppArgs.length))))
            | none => pure (.done (Expr.mkAppN v args)))
  | [], v, _, h₁, h₂ => by simp only [List.length_nil] at h₂; omega
  | a :: rest, v, hv, h₁, h₂ => by
    have hnum : (Expr.app v a).getAppArgs.length = v.getAppArgs.length + 1 := by
      simp [Expr.getAppArgs]
    rw [whnfAppW_ne_lam _ _ _ (ne_lam_of_getAppFn hv hh)]
    by_cases hat : k = v.getAppArgs.length + 1
    · have hkm : k - v.getAppArgs.length = 1 := by omega
      rw [hkm]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      show _ = (iotaRec (.verified lim) G env d (.app v a) >>= _)
      congr 1
      funext o
      cases o with
      | some e'' => rfl
      | none =>
        refine whnfAppW_noIota hh rest (.app v a) hv ?_
        intro k' hk'
        rw [htk] at hk'; cases hk'
        left; omega
    · rw [iotaRec_none_of_target (show (Expr.app v a).getAppFn = h from hv)
        (by rw [htk, hnum]; intro h'; cases h'; omega), CheckM.pure_bind]
      have hkm : k - v.getAppArgs.length = (k - (Expr.app v a).getAppArgs.length) + 1 := by
        rw [hnum]; omega
      rw [whnfAppW_iota hh htk rest (.app v a) hv (by omega)
        (by simp only [List.length_cons] at h₂; omega), hkm]
      rfl

/-- **The spine loop at a stuck head**, read the stuck arm's way: the ι step at its target
prefix, and otherwise the spine itself. -/
theorem whnfAppW_stuck {d : Nat} {h : Expr} (hh : isStuckHeadC h = true) (L : List Expr) :
    whnfAppW (.verified lim) G env d h L =
      match iotaTarget env h with
      | some k =>
        if k ≤ L.length then
          iotaRec (.verified lim) G env d (Expr.mkAppN h (L.take k)) >>=
            whnfStuckTail h L k
        else pure (.done (Expr.mkAppN h L))
      | none => pure (.done (Expr.mkAppN h L)) := by
  have h0 := isStuckHeadC_getAppArgs hh
  have hfn := isStuckHeadC_getAppFn hh
  cases htk : iotaTarget env h with
  | none =>
    refine whnfAppW_noIota hh L h hfn ?_
    intro k hk; rw [htk] at hk; cases hk
  | some k =>
    dsimp only
    by_cases hkn : k ≤ L.length
    · rw [ite_eq_left hkn, whnfAppW_iota hh htk L h hfn (by rw [h0]; exact iotaTarget_pos htk)
        (by rw [h0]; simpa using hkn), h0]
      simp only [List.length_nil, Nat.sub_zero]
      congr 1
    · rw [ite_eq_right hkn]
      refine whnfAppW_noIota hh L h hfn ?_
      intro k' hk'; rw [htk] at hk'; cases hk'
      right; rw [h0]; simp only [List.length_nil]; omega

/-- A range from `k` to the end is the suffix past `k`. -/
@[conleche_grind =] theorem mkAppRange_rest (f : Expr) (A : Array Expr) (k : Nat) :
    mkAppRange f A k A.size = Expr.mkAppN f (A.toList.drop k) := by
  rw [mkAppRange_eq, show A.toList.take A.size = A.toList from List.take_of_length_le (by simp)]

theorem getAppFn_getAppFn' (e : Expr) : e.getAppFn.getAppFn = e.getAppFn := by
  induction e with
  | app f a ih _ => simpa [Expr.getAppFn] using ih
  | _ => rfl

theorem toList_drop_of_lt {A : Array Expr} {i : Nat} (h : i < A.size) :
    A.toList.drop i = A[i] :: A.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

theorem toList_drop_of_ge {A : Array Expr} {i : Nat} (h : ¬ i < A.size) :
    A.toList.drop i = [] := by
  apply List.drop_eq_nil_of_le; simp; omega

/-- The peeled range `A[s:i+1]`, innermost first: one more argument in
front of `A[s:i]`. -/
theorem extract_rev_succ {A : Array Expr} {s i : Nat} (hs : s ≤ i) (h : i < A.size) :
    (A.extract s (i + 1)).toList.reverse = A[i] :: (A.extract s i).toList.reverse := by
  rw [← List.reverse_concat, Array.toList_extract, Array.toList_extract]
  congr 1
  simp only [List.extract_eq_take_drop]
  rw [show i + 1 - s = (i - s) + 1 by omega, List.take_add_one]
  simp [List.getElem?_drop, show s + (i - s) = i by omega, h]

/-- The one-argument range `A[i:i+1]`. -/
theorem extract_rev_single {A : Array Expr} {i : Nat} (h : i < A.size) :
    (A.extract i (i + 1)).toList.reverse = [A[i]] := by
  rw [extract_rev_succ (Nat.le_refl i) h]
  simp

theorem allWS_getAppArgs_app {d : Nat} {v a : Expr} (hv : Expr.WScoped d v)
    (ha : Expr.WScoped d a) : AllWS d (Expr.app v a).getAppArgs :=
  allWS_getAppArgs (by rw [wscoped_app_eq]; exact ⟨hv, ha⟩)
grind_pattern [conleche_grind] allWS_getAppArgs_app =>
  Expr.WScoped d v, Expr.WScoped d a, (Expr.app v a).getAppArgs

theorem AllWS.getElem {d : Nat} {A : Array Expr} (h : AllWS d A.toList) {i : Nat}
    (hi : i < A.size) : Expr.WScoped d A[i] :=
  h _ (by simp)
grind_pattern [conleche_grind] AllWS.getElem => AllWS d A.toList, A[i]

/-- The projection rule's twin is its specification. -/
theorem reduceProjCoreF_eq (sn : Name) (ip : Nat) (i : Expr) :
    reduceProjCoreF (mkFEnv env) cfg.mode.verifiedChecks sn ip i = reduceProjCore cfg env sn ip i := by
  unfold reduceProjCoreF reduceProjCore
  simp only [litProjF?_eq, mkFEnv_findProj?, getAppArgsC_spec, projCertAtF_mkFEnv, beq_iff_eq,
    Expr.mkBvar_eq]
  cases litProj? env sn ip i with
  | some _ => rfl
  | none =>
    cases env.findProj? sn ip with
    | none => rfl
    | some entry => cases i.getAppFn <;> first | rfl | (dsimp only; split <;> simp_all)

/-- The projection rule's reduct is in scope. -/
theorem reduceProjCore_OptWS {d : Nat} {sn : Name} {ip : Nat} {i : Expr}
    (hw : Expr.WScoped d i) : OptWS d (reduceProjCore cfg env sn ip i) := by
  cases h : reduceProjCore cfg env sn ip i with
  | none => trivial
  | some m =>
    exact reduceProjCore_pres (Expr.WScoped d) (fun hx => hx.getAppArgs)
      (fun hl => Expr.WScoped.of_not_hasFvar (litProj?_closed hl).1) h hw
grind_pattern [conleche_grind] reduceProjCore_OptWS =>
  reduceProjCore cfg env sn ip i, Expr.WScoped d i

/-! ### The argument loop, by `vcgen` and `grind`

Each walk below is `sym only [conleche_grind, …] => vcgen […] <;> finish`
(`ConLeche/Verify/Cached/Grind.lean`).  The cached loops match their
head on `.lam`, and the equation compiler states their `a :: rest` step
as one equation per arm, the fall-through one conditional, which `vcgen`
skips; the unconditional `eq_def` unfolds them instead (`whnfAppI`'s by
`rw` before `sym`).
`vcgen` splits the `match`
and hands each arm its fall-through hypothesis; the pure mirrors'
own equation lemmas (`betaPeelW.eq_*`, `whnfAppW.eq_*`, the fall-through
one included) go into the `sym` list, and `grind` discharges the
fall-through premise from the arm's hypothesis. -/

/-- The peel step's scope: a binder peeled off a well-scoped
instantiated lambda, instantiated with one more well-scoped argument. -/
theorem wscoped_peel {d : Nat} {ty body a : Expr} {acc : List Expr}
    (hw : Expr.WScoped d ((Expr.lam ty body).instantiateList acc)) (ha : Expr.WScoped d a) :
    Expr.WScoped d (body.instantiateList (a :: acc)) := by
  rw [instList_lam, Expr.WScoped] at hw
  rw [Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1_gen ha 0 hw.2
grind_pattern [conleche_grind] wscoped_peel =>
  Expr.WScoped d ((Expr.lam ty body).instantiateList acc), body.instantiateList (a :: acc)

theorem instRevRangeAt_closed (t : Expr) (args : Array Expr) (s i : Nat) :
    instRevRangeAt false t args s i = Expr.instantiateRevRange t args s i := rfl

/-- The ι step outside the loops is `iotaRecI`. -/
theorem iotaAtC_spec (ih : SSimC Tot (.verified lim) eager env G r₀)
    (henv : EnvWF env) (ch : Bool) {d : Nat} {c : Name} {us : List Level} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rules : List RecRule} {args : Array Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hfc : env.find? c = some (.recInfo cv mI rP isK rules))
    (hlvl : us.length = cv.levelParams.length) (hk : mI + 1 ≤ args.size)
    (hw : AllWS d args.toList) {e : Expr} (he : e = Expr.mkAppN (.const c us) args.toList)
    (hG : Tot → Answers (iotaRec (.verified lim) G env d
      (Expr.mkAppN (.const c us) (args.toList.take (mI + 1))))) :
    ⦃fun s => s = s₀⦄
      iotaAtI .verified (mkFEnv env) r₀ (.ofCheap ch) d c us cv mI rP isK rules e args
    ⦃fun o s' => CSOK (.verified lim) eager env s' ∧
      (iotaRec (.verified lim) G env d
        (Expr.mkAppN (.const c us) (args.toList.take (mI + 1)))) = .ok o ∧
      OptWS d o; FailsOnly Tot⦄ := by
  rw [iotaAtI.eq_def, isHotM_plain (CoreAt.ofCheap_inLoops ch)]
  exact iotaRecC_spec ih henv hs hfc hlvl hk hw he hG

/-- The peel loop simulates its pure mirror: the peeled range
`args[j:i]` is the mirror's accumulator, innermost first. -/
theorem betaPeelC_spec {d : Nat} :
    ∀ (n : Nat) {args : Array Expr} {j i : Nat} {t : Expr} {s₀ : CState},
      args.size - i = n → j ≤ i →
      Expr.WScoped d (t.instantiateList (args.extract j i).toList.reverse) →
      AllWS d args.toList →
      ⦃fun s => s = s₀⦄ betaPeelI d false t j args i
      ⦃fun v s' => s' = s₀ ∧
          betaPeelW cfg G env d t
            (args.extract j i).toList.reverse (args.toList.drop i) = .ok v ∧
          StepWS d v; ⊥⦄ := by
  intro n
  induction n with
  | zero =>
    intro args j i t s₀ hn _ _ _
    sym only [conleche_grind, betaPeelW.eq_1, instRevRangeAt_closed, Expr.instantiateRevRange_spec,
        toList_drop_of_ge (A := args) (i := i) (by omega)] =>
      vcgen [betaPeelI.eq_def] <;> finish
  | succ n ihr =>
    intro args j i t s₀ hn hj _ _
    sym only [conleche_grind, betaPeelW.eq_2, betaPeelW.eq_3, instRevRangeAt_closed,
        Expr.instantiateRevRange_spec,
        toList_drop_of_lt (A := args) (i := i) (by omega),
        extract_rev_succ (A := args) (s := j) (i := i) hj (by omega)] =>
      vcgen [betaPeelI.eq_def, ihr (args := args) (j := j) (i := i + 1) (by omega) (by omega)] <;>
        finish

/-- The bulk-beta argument loop simulates its pure mirror. -/
theorem whnfAppC_spec (ih : SSimC Tot (.verified lim) eager env G r₀)
    (henv : EnvWF env) (ch : Bool) {d : Nat} :
    ∀ (n : Nat) {args : Array Expr} {i : Nat} {v : Expr} {s₀ : CState},
      args.size - i = n → CSOK (.verified lim) eager env s₀ →
      Expr.WScoped d v → AllWS d args.toList →
      (Tot → Answers (whnfAppW (.verified lim) G env d v (args.toList.drop i))) →
      ⦃fun s => s = s₀⦄ whnfAppI .verified (mkFEnv env) r₀ d (.ofCheap ch) false v args i
      ⦃fun w s' => CSOK (.verified lim) eager env s' ∧
          whnfAppW (.verified lim) G env d v (args.toList.drop i) = .ok w ∧
          StepWS d w; FailsOnly Tot⦄ := by
  intro n
  induction n with
  | zero =>
    intro args i v s₀ hn _ _ _ _
    sym only [conleche_grind, whnfAppW.eq_1, toList_drop_of_ge (A := args) (i := i) (by omega)] =>
      vcgen [whnfAppI.eq_def] <;> finish
  | succ n ihr =>
    intro args i _ _ hn _ _ _ _
    rw [whnfAppI.eq_def]
    simp only [CoreAt.ofCheap_inLoops, Bool.false_eq_true, ↓reduceIte]
    sym only [conleche_grind, whnfAppW.eq_2, whnfAppW.eq_3,
        toList_drop_of_lt (A := args) (i := i) (by omega),
        getAppFn_getAppFn', iotaNumArgs_eq_length, List.take_length, iotaRec_notconst,
        Expr.mkAppN_getApp, extract_rev_single (A := args) (i := i) (by omega)] =>
      vcgen [iotaAtC_spec ih henv ch,
        betaPeelC_spec (cfg := (.verified lim)) (G := G) (env := env) n (args := args) (j := i)
          (i := i + 1) (by omega) (by omega),
        ihr (args := args) (i := i + 1) (by omega)] <;> finish

/-- A stuck head is its own head normal form. -/
theorem whnfCore_stuckHead {c : Bool} {d : Nat} {h : Expr} (hh : isStuckHeadC h = true) :
    (pureFns cfg eager env).whnfCore c d h = .ok h := by
  rw [whnfCore_def, whnfCore_unfold]
  cases h <;> first | rfl | exact nomatch hh

/-- **What a walk reads of the pure entry points `G` beyond their answers**: the facts of
`pureFns` that the walks over a general record take as hypotheses (`GoodRec.pureFns` is the
instance the simulation uses). -/
structure GoodRec (G : CoreFns) : Prop where
  /-- a stuck head is its own head normal form -/
  stuckHead : ∀ {c : Bool} {d : Nat} {h : Expr}, isStuckHeadC h = true → G.whnfCore c d h = .ok h

theorem GoodRec.pureFns (cfg : CoreConfig) (eager : Bool) (env : Env) :
    GoodRec (pureFns cfg eager env) := ⟨whnfCore_stuckHead⟩

/-- The stuck arm simulates the mirror's application step: the head is its own head
normal form, and the spine loop at it is the stuck arm's reading (`whnfAppW_stuck`). -/
theorem whnfStuckC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec G)
    (henv : EnvWF env) (ch : Bool) {c : Bool} {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d i)
    (hh : isStuckHeadC i.getAppFn = true)
    (hG : Tot → Answers (G.whnfCore c d i.getAppFn >>= fun v =>
      whnfAppW (.verified lim) G env d v i.getAppArgs)) :
    ⦃fun s => s = s₀⦄
      whnfStuckI .verified (mkFEnv env) r₀ d (.ofCheap ch)
        i.getAppFn i
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      (G.whnfCore c d i.getAppFn >>= fun v =>
        whnfAppW (.verified lim) G env d v i.getAppArgs) = .ok v ∧
      StepWS d v; FailsOnly Tot⦄ := by
  have hfn := isStuckHeadC_getAppFn hh
  have hwa : AllWS d i.getAppArgs := allWS_getAppArgs hw
  rw [whnfStuckI.eq_def]
  simp only [CoreAt.ofCheap_inLoops, Bool.false_eq_true, ↓reduceIte]
  sym only [conleche_grind, hgood.stuckHead hh, whnfAppW_stuck (d := d) hh,
      iotaNumArgs_eq_length, Expr.mkAppN_getApp, iotaTarget_notconst] =>
    vcgen [iotaAtC_spec ih henv ch] <;> finish

/-! ### Recursor η (task #632)

The ι step at a spine (`iotaRecAtI`, the dispatch of `iotaRec`), the reduced
η-expansion (`recEtaTeleI`, by induction on the missing arguments; the result's
scope by the abstraction's, `wscoped_abstract1`, which the λ
inference reads too), the certificate and the stuck
fallback it opens. -/

/-- Abstracting away the top variable lowers the scope bound. -/
theorem wscoped_abstract1 {d : Nat} {e : Expr} (k : Nat) (h : Expr.WScoped (d + 1) e) :
    Expr.WScoped d (e.abstract1 d k) :=
  ConLeche.WScoped.abstract1 k h
grind_pattern [conleche_grind] wscoped_abstract1 => Expr.WScoped (d + 1) e, e.abstract1 d k

/-- The recursor-η gate reads the same store on both sides. -/
theorem recEtaPartialC_eq (env : Env) (e : Expr) :
    recEtaPartialC (mkFEnv env) e = recEtaPartial env e := by
  unfold recEtaPartialC recEtaPartial
  simp only [mkFEnv_find?, mkFEnv_find_fun]
  cases e.getAppFn <;> rfl

/-- The ι step at a spine simulates `iotaRec`. -/
theorem iotaRecAtC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env) {d : Nat}
    {e : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers (iotaRec (.verified lim) G env d e)) :
    ⦃fun s => s = s₀⦄ iotaRecAtI .verified (mkFEnv env) r₀ d e
    ⦃fun o s' => CSOK (.verified lim) eager env s' ∧
      iotaRec (.verified lim) G env d e = .ok o ∧ OptWS d o; FailsOnly Tot⦄ := by
  have hwa : AllWS d e.getAppArgs := allWS_getAppArgs hw
  sym only [conleche_grind, iotaNumArgs_eq_length, Expr.mkAppN_getApp, List.take_length,
      iotaRec_notconst] =>
    vcgen [iotaRecAtI.eq_def, iotaRecC_spec ih henv] <;> finish

/-- The reduced η-expansion simulates its pure original. -/
theorem recEtaTeleC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env) :
    ∀ {k d : Nat} {g T : Expr} {s₀ : CState}, CSOK (.verified lim) eager env s₀ →
      Expr.WScoped d g → Expr.WScoped d T →
      (Tot → Answers (recEtaTele (.verified lim) G env k d g T)) →
      ⦃fun s => s = s₀⦄ recEtaTeleI .verified (mkFEnv env) r₀ k d g T
      ⦃fun o s' => CSOK (.verified lim) eager env s' ∧
        recEtaTele (.verified lim) G env k d g T = .ok o ∧ OptWS d o; FailsOnly Tot⦄ := by
  intro k
  induction k with
  | zero =>
    intro d g T s₀ hs hwg hwT _
    sym only [conleche_grind, recEtaTele, CheckMode.verifiedChecks] =>
      vcgen [recEtaTeleI.eq_def, iotaRecAtC_spec ih henv, ih.infer, ih.defeq] <;>
        finish
  | succ k ihk =>
    intro d g T s₀ hs hwg hwT _
    sym only [conleche_grind, recEtaTele] =>
      vcgen [recEtaTeleI.eq_def, ih.whnf, inst1M_eq, abstract1M_eq, ihk] <;> finish

/-- `recEtaCertI` simulates its pure original. -/
theorem recEtaCertC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env) {d : Nat}
    {a b : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (recEtaCert (.verified lim) G env d a b)) :
    ⦃fun s => s = s₀⦄ recEtaCertI .verified (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
        recEtaCert (.verified lim) G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, recEtaCert, recEtaPartialC_eq] =>
    vcgen [recEtaCertI.eq_def, ih.inferIO, recEtaTeleC_spec ih henv, ih.defeq] <;>
      finish

/-- `stuckIrrelI` simulates its pure original. -/
theorem stuckIrrelC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (henv : EnvWF env) {d : Nat}
    {a b : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (stuckIrrel (.verified lim) G env d a b)) :
    ⦃fun s => s = s₀⦄ stuckIrrelI .verified (mkFEnv env) r₀ d a b
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
        stuckIrrel (.verified lim) G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, stuckIrrel] =>
    vcgen [stuckIrrelI.eq_def, recEtaCertC_spec ih henv, structEtaCertC_spec ih,
      structUnitCertC_spec ih henv, proofIrrelC_spec ih] <;> finish

/-- One head-normalization step simulates its pure mirror.  The head is a
variable with its equation `hh`: the loop passes its `have h := i.getAppFn`,
which `vcgen` introduces as a local, and `finish` discharges `hh` there. -/
theorem whnfCoreStepC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) (hgood : GoodRec G)
    (henv : EnvWF env) {c : Bool} {d : Nat} {h i : Expr} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀)
    (hw : Expr.WScoped d i) (hh : h = i.getAppFn)
    (hG : Tot → Answers (whnfCoreStepW (.verified lim) G env c d i)) :
    ⦃fun s => s = s₀⦄
      whnfCoreStepI .verified (mkFEnv env) r₀ (.ofCheap c) d h i
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      whnfCoreStepW (.verified lim) G env c d i = .ok v ∧ StepWS d v; FailsOnly Tot⦄ := by
  subst hh
  sym only [conleche_grind, whnfCoreStepW, List.drop_zero, reduceProjCoreF_eq (cfg := .verified lim)] =>
    vcgen [whnfCoreStepI.eq_def, isHotM_ofCheap_spec c, inst1M_eq, ih.whnfCore, ih.whnf,
      whnfAppC_spec ih henv c _ (Nat.sub_zero _), whnfStuckC_spec (c := c) ih hgood henv c] <;> finish

/-! ### The head-normalization loop and its memo policy

The cached loop (`whnfCoreLoopI`) looks every key up and stores the
keys of a chain at its end.  Its answer is stated against the chained
`whnfCore` directly: a hit is the backed `CSOK` clause, an answering
step is `whnfCore_of_stepW_done` and a continuing one
`whnfCore_of_stepW_cont`.  The keys waiting for the answer satisfy
`PendOK`: each answers what the current term answers. -/

/-- An easy case is its own whnfCore answer (`whnfCoreBody`'s value arms). -/
theorem whnfCore_easy {c : Bool} {d : Nat} {i : Expr} (h : whnfCoreEasy i = true) :
    (pureFns cfg eager env).whnfCore c d i = .ok i := by
  rw [whnfCore_def, whnfCore_unfold]
  cases i <;> first | rfl | exact nomatch h
grind_pattern [conleche_grind] whnfCore_easy =>
  (pureFns cfg eager env).whnfCore c d i

/-- A full whnfCore memo hit answers the pure whnfCore. -/
theorem CSOK.whnfCore_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.whnfCoreC[i]? = some r) (hw : Expr.WScoped d i) :
    (pureFns cfg eager env).whnfCore false d i = .ok r := by
  exact hs.plain.whnfCoreC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.whnfCore_hit =>
  CSOK cfg eager env s, s.whnfCoreC[i]?, some r, (pureFns cfg eager env).whnfCore false d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the slot term above. -/
theorem CSOK.whnfCore_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.whnfCoreC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact whnfCore_WScoped henv (hs.plain.whnfCoreC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.whnfCore_hit_ws =>
  CSOK cfg eager env s, s.whnfCoreC[i]?, Expr.WScoped d r

/-- A cheap whnfCore memo hit answers the pure cheap whnfCore. -/
theorem CSOK.whnfCoreCheap_hit {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.whnfCoreCheapC[i]? = some r) (hw : Expr.WScoped d i) :
    (pureFns cfg eager env).whnfCore true d i = .ok r := by
  exact hs.plain.whnfCoreCheapC i r hl d hw.to_wscopedB
grind_pattern [conleche_grind] CSOK.whnfCoreCheap_hit =>
  CSOK cfg eager env s, s.whnfCoreCheapC[i]?, some r,
  (pureFns cfg eager env).whnfCore true d i

/-- The answer of that hit is well scoped.  A lemma of its own, with its
own trigger: `vcgen` proves a post's conjuncts one at a time, and the
`WScoped` goal does not mention the slot term above. -/
theorem CSOK.whnfCoreCheap_hit_ws (henv : EnvWF env) {s : CState} {d : Nat} {i r : Expr}
    (hs : CSOK cfg eager env s) (hl : s.whnfCoreCheapC[i]? = some r) (hw : Expr.WScoped d i) :
    Expr.WScoped d r := by
  exact whnfCore_WScoped henv (hs.plain.whnfCoreCheapC i r hl d hw.to_wscopedB) hw
grind_pattern [conleche_grind] CSOK.whnfCoreCheap_hit_ws =>
  CSOK cfg eager env s, s.whnfCoreCheapC[i]?, Expr.WScoped d r

/-- A continuing step: the term answers what its continuation answers. -/
theorem whnfCore_of_cont {c : Bool} {d : Nat} {e e' v : Expr}
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.cont e'))
    (hk : (pureFns cfg eager env).whnfCore c d e' = .ok v) :
    (pureFns cfg eager env).whnfCore c d e = .ok v := by
  exact whnfCore_of_stepW_cont hs hk
grind_pattern [conleche_grind] whnfCore_of_cont =>
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.cont e', @Except.ok CheckError Expr v

/-- An answering step: its answer is the term's. -/
theorem whnfCore_of_done {c : Bool} {d : Nat} {e v : Expr}
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.done v)) :
    (pureFns cfg eager env).whnfCore c d e = .ok v := by
  exact whnfCore_of_stepW_done hs
grind_pattern [conleche_grind] whnfCore_of_done =>
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.done v,
  (pureFns cfg eager env).whnfCore c d e

/-- A lambda or a stuck head is its own head normal form in both modes. -/
private theorem whnfCore_cheapHead {c : Bool} {d : Nat} {h : Expr}
    (hh : (match h with | .lam .. => true | h => isStuckHeadC h) = true) :
    (pureFns cfg eager env).whnfCore true d h = (pureFns cfg eager env).whnfCore c d h := by
  rw [whnfCore_def, whnfCore_def, whnfCore_unfold, whnfCore_unfold]
  cases h <;> first | rfl | exact nomatch hh

/-- A step the two modes take alike (`whnfCoreCheapSafeC`) is the same step
in the cheap mode. -/
theorem whnfCoreStepW_cheap {c : Bool} {d : Nat} {e : Expr}
    (h : whnfCoreCheapSafeC e.getAppFn e = true) :
    whnfCoreStepW cfg (pureFns cfg eager env) env true d e
      = whnfCoreStepW cfg (pureFns cfg eager env) env c d e := by
  cases e with
  | app f a =>
    simp only [whnfCoreStepW]
    rw [whnfCore_cheapHead (c := c) h]
  | letE _ _ _ => rfl
  | _ => exact nomatch h

/-- The keys pending in the loop: each, well scoped, answers what `e`
answers (in the mode `c`). -/
@[expose] def PendOK (cfg : CoreConfig) (eager : Bool) (env : Env) (c : Bool) (d : Nat)
    (pend : List Expr) (e : Expr) : Prop :=
  ∀ k ∈ pend, Expr.WScoped d k ∧ ∀ v, (pureFns cfg eager env).whnfCore c d e = .ok v →
    (pureFns cfg eager env).whnfCore c d k = .ok v

@[conleche_grind] theorem PendOK.nil {c : Bool} {d : Nat} {e : Expr} :
    PendOK cfg eager env c d [] e := by
  intro k hk; exact nomatch hk

/-- The term itself joins its pending keys. -/
theorem PendOK.self {c : Bool} {d : Nat} {pend : List Expr} {e : Expr}
    (hp : PendOK cfg eager env c d pend e) (hw : Expr.WScoped d e) :
    PendOK cfg eager env c d (e :: pend) e := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨hw, fun _ h => h⟩
  · exact hp k hk
grind_pattern [conleche_grind] PendOK.self =>
  PendOK cfg eager env c d pend e, PendOK cfg eager env c d (e :: pend) e

/-- Past a continuing step, the pending keys answer what the
continuation answers. -/
theorem PendOK.cont {c : Bool} {d : Nat} {pend : List Expr} {e e' : Expr}
    (hp : PendOK cfg eager env c d pend e)
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.cont e')) :
    PendOK cfg eager env c d pend e' :=
  fun k hk => ⟨(hp k hk).1, fun _ h => (hp k hk).2 _ (whnfCore_of_cont hs h)⟩
grind_pattern [conleche_grind] PendOK.cont =>
  PendOK cfg eager env c d pend e,
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.cont e',
  PendOK cfg eager env c d pend e'

/-- The cheap-mode keys past a step the two modes take alike. -/
theorem PendOK.contCheap {c : Bool} {d : Nat} {pend : List Expr} {e e' : Expr}
    (hp : PendOK cfg eager env true d pend e) (hsafe : whnfCoreCheapSafeC e.getAppFn e = true)
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.cont e')) :
    PendOK cfg eager env true d pend e' := by
  rw [← whnfCoreStepW_cheap hsafe] at hs
  exact PendOK.cont hp hs
grind_pattern [conleche_grind] PendOK.contCheap =>
  PendOK cfg eager env true d pend e,
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.cont e',
  PendOK cfg eager env true d pend e'

/-- An answering step the two modes take alike answers the cheap mode too. -/
theorem whnfCore_of_doneCheap {c : Bool} {d : Nat} {e v : Expr}
    (hsafe : whnfCoreCheapSafeC e.getAppFn e = true)
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.done v)) :
    (pureFns cfg eager env).whnfCore true d e = .ok v := by
  rw [← whnfCoreStepW_cheap hsafe] at hs
  exact whnfCore_of_done hs
grind_pattern [conleche_grind] whnfCore_of_doneCheap =>
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.done v,
  (pureFns cfg eager env).whnfCore true d e

/-- A memo whose entries are backed keeps them so under inserting
backed keys, one answer for all. -/
private theorem foldl_insert_backed {P : Expr → Expr → Prop} {v : Expr} :
    ∀ {pend : List Expr} {m : Std.HashMap Expr Expr}, (∀ k w, m[k]? = some w → P k w) →
      (∀ k ∈ pend, P k v) →
      ∀ k w, (pend.foldl (fun m k => m.insert k v) m)[k]? = some w → P k w
  | [], _, hm, _ => hm
  | k :: rest, _, hm, hp =>
    foldl_insert_backed (pend := rest) (HashMap.insert_backed hm (hp k (.head _)))
      (fun k' hk' => hp k' (.tail _ hk'))

/-- A pending key, answered by `v` at `e`, is a backed memo entry. -/
private theorem PendOK.backed (henv : EnvWF env) {c : Bool} {d : Nat} {pend : List Expr}
    {e v : Expr} (hp : PendOK cfg eager env c d pend e)
    (hv : (pureFns cfg eager env).whnfCore c d e = .ok v) :
    ∀ k ∈ pend, ∀ d', (Expr.wscopedB d' k) = true →
      whnfCore cfg eager env d' k c = .ok v := by
  intro k hk d' hd'
  obtain ⟨hw, hrun⟩ := hp k hk
  rw [whnfCore_depth_inv henv hd' hw.to_wscopedB]
  exact hrun v hv

/-- A finished chain's store keeps the invariant: its full keys answer
`v` in the full mode, its cheap keys in the cheap mode. -/
theorem CSOK.chainStored (henv : EnvWF env) {s : CState} {d : Nat} {pend pendC : List Expr}
    {e v : Expr} (hs : CSOK cfg eager env s)
    (hp : PendOK cfg eager env false d pend e)
    (hv : (pureFns cfg eager env).whnfCore false d e = .ok v)
    (hpc : PendOK cfg eager env true d pendC e)
    (hvc : (pureFns cfg eager env).whnfCore true d e = .ok v) :
    CSOK cfg eager env (storeChain s pend pendC v) :=
  { hs with plain := { hs.plain with
    whnfCoreC := foldl_insert_backed hs.plain.whnfCoreC (hp.backed henv hv)
    whnfCoreCheapC := foldl_insert_backed hs.plain.whnfCoreCheapC (hpc.backed henv hvc) } }
grind_pattern [conleche_grind] CSOK.chainStored =>
  CSOK cfg eager env s, PendOK cfg eager env false d pend e,
  PendOK cfg eager env true d pendC e, storeChain s pend pendC v

/-- A store with no cheap keys (the chain took a step the modes take
differently, or ended at a hit). -/
theorem CSOK.chainStored_nil (henv : EnvWF env) {s : CState} {d : Nat} {pend : List Expr}
    {e v : Expr} (hs : CSOK cfg eager env s)
    (hp : PendOK cfg eager env false d pend e)
    (hv : (pureFns cfg eager env).whnfCore false d e = .ok v) :
    CSOK cfg eager env (storeChain s pend [] v) :=
  { hs with plain := { hs.plain with
    whnfCoreC := foldl_insert_backed hs.plain.whnfCoreC (hp.backed henv hv) } }
grind_pattern [conleche_grind] CSOK.chainStored_nil =>
  CSOK cfg eager env s, PendOK cfg eager env false d pend e, storeChain s pend [] v

/-- The loop's continuing arm: the keys it passes on, the term joining
them where it is stored, answer what the continuation answers. -/
theorem PendOK.push {b : Bool} {c : Bool} {d : Nat} {pend : List Expr}
    {e e' : Expr} (hp : PendOK cfg eager env c d pend e) (hw : Expr.WScoped d e)
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.cont e')) :
    PendOK cfg eager env c d (pushKey b e pend) e' := by
  unfold pushKey
  split
  · exact PendOK.cont (hp.self hw) hs
  · exact PendOK.cont hp hs
grind_pattern [conleche_grind] PendOK.push =>
  PendOK cfg eager env c d (pushKey b e pend) e',
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.cont e'

/-- The loop's continuing arm, cheap keys: kept past a step the two
modes take alike, dropped past any other. -/
theorem PendOK.pushCheap {b : Bool} {c : Bool} {d : Nat} {pend : List Expr}
    {e e' : Expr} (hp : PendOK cfg eager env true d pend e) (hw : Expr.WScoped d e)
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.cont e')) :
    PendOK cfg eager env true d (pushCheapKey (whnfCoreCheapSafeC e.getAppFn e) b e pend) e' := by
  unfold pushCheapKey pushKey
  split
  · rename_i hsafe
    split
    · exact PendOK.contCheap (hp.self hw) hsafe hs
    · exact PendOK.contCheap hp hsafe hs
  · exact PendOK.nil
grind_pattern [conleche_grind] PendOK.pushCheap =>
  PendOK cfg eager env true d (pushCheapKey (whnfCoreCheapSafeC e.getAppFn e) b e pend) e',
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.cont e'

/-- The loop's answering arm in the full mode: the chain's keys, the term
joining them where it is stored, stored with the answer. -/
theorem CSOK.chainStoredDone (henv : EnvWF env) {b c : Bool} {s : CState}
    {d : Nat} {pend pendC : List Expr} {e v : Expr} (hs : CSOK cfg eager env s)
    (hc : c = false)
    (hp : PendOK cfg eager env c d pend e) (hpc : PendOK cfg eager env true d pendC e)
    (hw : Expr.WScoped d e)
    (hst : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.done v)) :
    CSOK cfg eager env (storeChain s (pushKey b e pend) (pushCheapKey (whnfCoreCheapSafeC e.getAppFn e) b e pendC) v) := by
  subst hc
  have hv := whnfCore_of_done hst
  have hp' : PendOK cfg eager env false d (pushKey b e pend) e := by
    unfold pushKey
    split
    · exact hp.self hw
    · exact hp
  unfold pushCheapKey
  split
  · rename_i hsafe
    have hvc := whnfCore_of_doneCheap hsafe hst
    refine CSOK.chainStored henv hs hp' hv ?_ hvc
    unfold pushKey
    split
    · exact hpc.self hw
    · exact hpc
  · exact CSOK.chainStored_nil henv hs hp' hv
grind_pattern [conleche_grind] CSOK.chainStoredDone =>
  storeChain s (pushKey b e pend) (pushCheapKey (whnfCoreCheapSafeC e.getAppFn e) b e pendC) v,
  whnfCoreStepW cfg (pureFns cfg eager env) env c d e, WhnfStep.done v

/-- The head-normalization *loop* answers the chained `whnfCore` of its
term, by fixpoint induction; a step's
outcome is the same on both sides, a continuation re-enters the loop
(task #342 R2), and the memo is looked up at every key and written with
the chain's keys at its end. -/
theorem whnfCoreLoopC_spec (ih : SSimCSound (.verified lim) eager env r₀)
    (henv : EnvWF env) {c : Bool} {d : Nat} :
    ∀ (pend pendC : List Expr) (i : Expr) {s₀ : CState}, CSOK (.verified lim) eager env s₀ →
      Expr.WScoped d i → PendOK (.verified lim) eager env c d pend i →
      PendOK (.verified lim) eager env true d pendC i →
      ⦃fun s => s = s₀⦄
        whnfCoreLoopI .verified (mkFEnv env) r₀ (.ofCheap c) d pend pendC i
      ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
        (pureFns (.verified lim) eager env).whnfCore c d i = .ok v ∧
        Expr.WScoped d v; ⊤⦄ := by
  refine whnfCoreLoopI.fixpoint_induct .verified (mkFEnv env) r₀ (.ofCheap c) d
    (fun f => ∀ pend pendC i {s₀}, CSOK (.verified lim) eager env s₀ → Expr.WScoped d i →
      PendOK (.verified lim) eager env c d pend i → PendOK (.verified lim) eager env true d pendC i →
      ⦃fun s => s = s₀⦄ f pend pendC i ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
        (pureFns (.verified lim) eager env).whnfCore c d i = .ok v ∧ Expr.WScoped d v; ⊤⦄)
    ?_ fun f ihf pend pendC i s₀ hs hw hp hpc => ?_
  · exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
      admissible_pi _ fun s₀ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => admissible_pi _ fun _ => CheckCM.admissible_triple s₀ _
  · sym only [conleche_grind, CSOK.chainStored henv, CSOK.chainStored_nil henv,
        CSOK.chainStoredDone henv, CSOK.whnfCore_hit, CSOK.whnfCore_hit_ws henv,
        CSOK.whnfCoreCheap_hit, CSOK.whnfCoreCheap_hit_ws henv] =>
      vcgen [storeChainI, isHotM_ofCheap_spec c, whnfCoreLookupI,
        whnfCoreStepC_spec ih (GoodRec.pureFns _ _ _) henv, ihf] <;> finish

/-- The cached head-normalization body answers the chained `whnfCore`:
the loop with no key pending. -/
theorem whnfCoreBodyC_spec (ih : SSimCSound (.verified lim) eager env r₀)
    (henv : EnvWF env) (c : Bool) :
    BodySpec (.verified lim) eager env (whnfCoreBodyI .verified (mkFEnv env) r₀ (.ofCheap c))
      (fun d i => (pureFns (.verified lim) eager env).whnfCore c d i) := by
  intro s₀ d i hs hw
  sym only [conleche_grind] =>
    vcgen [whnfCoreBodyI.eq_def, whnfCoreLoopC_spec ih henv] <;> finish

end Walks

section Walks2

variable {env : Env} {r₀ : CoreFnsC}

/-- One step of the pure `whnf`, its continuation read as the body again: what
one iteration of the cached loop computes. -/
theorem whnfBody_step (d : Nat) (e : Expr) :
    whnfBody cfg (pureFns cfg eager env) env d e =
      whnfStep cfg (pureFns cfg eager env) env d (whnfBody cfg (pureFns cfg eager env) env d) e := by
  have h : (pureFns cfg eager env).whnf d = whnfBody cfg (pureFns cfg eager env) env d :=
    funext fun e => whnf_unfold env d e
  show whnfStep cfg _ env d ((pureFns cfg eager env).whnf d) e = _
  rw [h]

/-- `whnf`'s loop outside the loops that run specialised. -/
theorem whnfLoopI_full {fe : FEnv} {d : Nat} {e : Expr} :
    whnfLoopI fe r₀ .full d e = (do
      let e₁ ← r₀.whnfCore .full d e
      match ← reduceNatI fe r₀ .full d e₁ with
      | some e₂ => if e₂.isLit then pure e₂ else whnfLoopI fe r₀ .full d e₂
      | none =>
        match ← unfoldDefinitionI fe e₁ with
        | some e₂ => whnfLoopI fe r₀ .full d e₂
        | none => pure e₁) := by
  rw [whnfLoopI.eq_def]; rfl

/-- The reduction loop simulates the chained `whnf`, by fixpoint induction. -/
theorem whnfLoopC_spec (ih : SSimCSound cfg eager env r₀) (henv : EnvWF env) {d : Nat} :
    ∀ (i : Expr) {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d i →
      ⦃fun s => s = s₀⦄ whnfLoopI (mkFEnv env) r₀ .full d i
      ⦃fun v s' => CSOK cfg eager env s' ∧
        whnfBody cfg (pureFns cfg eager env) env d i = .ok v ∧ Expr.WScoped d v; ⊤⦄ := by
  refine whnfLoopI.fixpoint_induct (mkFEnv env) r₀ .full d
    (fun f => ∀ i {s₀}, CSOK cfg eager env s₀ → Expr.WScoped d i →
      ⦃fun s => s = s₀⦄ f i ⦃fun v s' => CSOK cfg eager env s' ∧
        whnfBody cfg (pureFns cfg eager env) env d i = .ok v ∧ Expr.WScoped d v; ⊤⦄)
    ?_ fun f ihf i s₀ hs hw => ?_
  · exact admissible_pi_apply _ fun _ => admissible_pi _ fun s₀ => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => CheckCM.admissible_triple s₀ _
  · -- outside the loops that run specialised
    simp only [show isHotM .full = pure false from rfl, pure_bind, Bool.false_eq_true, ite_false]
    sym only [conleche_grind, whnfBody_step d i, whnfStep, unfoldDefinition_WScoped henv] =>
      vcgen [ih.whnfCoreFull, reduceNatC_spec ih, unfoldDefinitionC_spec (env := env), ihf] <;>
        finish

theorem whnfBodyC_spec (ih : SSimCSound cfg eager env r₀) (henv : EnvWF env) :
    BodySpec cfg eager env (whnfBodyI (mkFEnv env) r₀ .full)
      (whnfBody cfg (pureFns cfg eager env) env) := by
  intro s₀ d i hs hw
  sym only [conleche_grind] =>
    vcgen [whnfBodyI.eq_def, whnfLoopC_spec ih henv] <;> finish

end Walks2

section Walks3

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-! ### The io view's entry points

The io-grade walks call the knot's io entry point (`inferI … true`); their
pure side runs on `CoreFns.ioView` of the pure knot, read through
`CoreFns.ioView_*`, so the specs whose pure side is at the view are
restated here. -/

theorem ensureSortIOC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (ensureSort (CoreFns.ioView G) env d i)) :
    ⦃fun s => s = s₀⦄ ensureSortI r₀ d i
    ⦃fun v s' => CSOK cfg eager env s' ∧
      ensureSort (CoreFns.ioView G) env d i = .ok v; FailsOnly Tot⦄ :=
  ensureSortC_spec ih hs hw hG

theorem CoreFns.ioView_whnf (r : CoreFns) (d : Nat) (e : Expr) :
    (CoreFns.ioView r).whnf d e = r.whnf d e := rfl

theorem CoreFns.ioView_infer (r : CoreFns) (d : Nat) (e : Expr) :
    (CoreFns.ioView r).infer d e = r.inferIO d e := rfl

/-! ### The inference spine loops

As for the argument loop: the cached loops by their `eq_def`, the pure
mirrors' own equation lemmas in the `sym` list. -/

/-- The application-inference spine loop simulates its pure mirror. -/
theorem inferSpineC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} :
    ∀ {args : List Expr} {ty : Expr} {acc : Array Expr} {s₀ : CState}, CSOK cfg eager env s₀ →
      Expr.WScoped d (ty.instantiateList acc.toList.reverse) → AllWS d args →
      (Tot → Answers (inferSpine G d ty acc.toList.reverse args)) →
      ⦃fun s => s = s₀⦄ inferSpineI r₀ false d ty acc args
      ⦃fun v s' => CSOK cfg eager env s' ∧
        inferSpine G d ty acc.toList.reverse args = .ok v ∧
        Expr.WScoped d v; FailsOnly Tot⦄ := by
  intro args
  induction args with
  | nil =>
    intro _ _ _ hs _ _ _
    sym only [conleche_grind, inferSpine.eq_1] =>
      vcgen [inferSpineI.eq_def, instListRevM_eq] <;> finish
  | cons _ rest ihr =>
    intro _ _ _ _ _ _ _
    sym only [conleche_grind, inferSpine.eq_2, inferSpine.eq_3, toListRev_singleton] =>
      vcgen [inferSpineI.eq_def, instListRevM_eq, ih.infer, ih.whnf, defeqArgC_spec ih,
        ihr] <;> finish

/-- The io-grade spine loop simulates its pure mirror. -/
theorem inferSpineIOC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} :
    ∀ {args : List Expr} {ty : Expr} {acc : Array Expr} {s₀ : CState}, CSOK cfg eager env s₀ →
      Expr.WScoped d (ty.instantiateList acc.toList.reverse) → AllWS d args →
      (Tot → Answers (inferSpineIO G d ty acc.toList.reverse args)) →
      ⦃fun s => s = s₀⦄
        inferSpineIOI r₀ d ty acc
            args
      ⦃fun v s' => CSOK cfg eager env s' ∧
        inferSpineIO G d ty acc.toList.reverse args = .ok v ∧
        Expr.WScoped d v; FailsOnly Tot⦄ := by
  intro args
  induction args with
  | nil =>
    intro _ _ _ hs _ _ _
    sym only [conleche_grind, inferSpineIO.eq_1] =>
      vcgen [inferSpineIOI.eq_def, instListRevM_eq] <;> finish
  | cons _ rest ihr =>
    intro _ _ _ _ _ _ _
    sym only [conleche_grind, inferSpineIO.eq_2, inferSpineIO.eq_3, toListRev_singleton] =>
      vcgen [inferSpineIOI.eq_def, instListRevM_eq, ih.whnf, ihr] <;> finish

/-! ### The inference bodies -/

/-- A free variable's type is scoped at the variable's depth, so at any
depth above it. -/
theorem wscoped_fvar_ty {d idx : Nat} {ty : Expr} (h : Expr.WScoped d (.fvar idx ty)) :
    Expr.WScoped d ty := by
  rw [Expr.WScoped] at h
  exact Expr.WScoped.mono (Nat.le_of_lt h.1) h.2
grind_pattern [conleche_grind] wscoped_fvar_ty => Expr.WScoped d (.fvar idx ty)

/-- A stored constant's type is closed. -/
theorem EnvWF.constTy_closed (henv : EnvWF env) {n : Name} {ci : ConstantInfo}
    (h : env.find? n = some ci) : ci.toConstantVal.type.hasFvar = false :=
  (henv.consts _ (Env.find?_mem h)).1

/-- A projection's type is well scoped at its subject's scope. -/
theorem wscoped_typeAt (henv : EnvWF env) {T : Name} {i : Nat} {entry : ProjEntry}
    (hf : env.findProj? T i = some entry) (us : List Level) {d : Nat} {targs : List Expr}
    (hlen : targs.length = entry.numParams) {pe : Expr} (hargs : AllWS d targs)
    (hpe : Expr.WScoped d pe) : Expr.WScoped d (entry.typeAt us targs pe) :=
  projEntry_typeAt_WScoped henv hf us hlen hargs hpe

/-- The cached spine walk's answer is the chained application clause's
(`inferSpine_sound_body`). -/
theorem inferBody_app {d : Nat} {g a tf v : Expr}
    (h₁ : (pureFns cfg eager env).infer d (Expr.app g a).getAppFn = .ok tf)
    (h₂ : inferSpine (pureFns cfg eager env) d tf [] (Expr.app g a).getAppArgs = .ok v) :
    inferBody cfg (pureFns cfg eager env) env d (.app g a) = .ok v := by
  exact inferSpine_sound_body d g a v (by rw [h₁]; exact h₂)
grind_pattern [conleche_grind] inferBody_app =>
  inferSpine (pureFns cfg eager env) d tf [] (Expr.app g a).getAppArgs, @Except.ok CheckError Expr v,
  inferBody cfg (pureFns cfg eager env) env d (.app g a)

/-- The ∀-telescope loop against `inferBody`'s ∀ tail, as a triple. -/
theorem inferPisC_tail_spec (ih : SSimCSound cfg eager env r₀) {d fuel : Nat} {b ty : Expr} {u : Level}
    {s₀ : CState} (hs : CSOK cfg eager env s₀) (hwty : Expr.WScoped d ty)
    (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ inferPisI r₀ false d fuel b 1 #[.fvar d ty] [u]
    ⦃fun r s' => CSOK cfg eager env s' ∧
      (do
        let v ← ensureSort (pureFns cfg eager env) env (d + 1)
          (← (pureFns cfg eager env).infer (d + 1) (b.instantiate1 (.fvar d ty)))
        pure (Expr.sort (.imax u v))) = .ok r ∧ Expr.WScoped d r; ⊤⦄ :=
  (inferPisC_tail_sim ih hs rfl rfl rfl hwty hwb).triple relEC_inv

/-- The λ-telescope loop against `inferBody`'s λ tail, as a triple. -/
theorem inferLamsC_tail_spec (ih : SSimCSound cfg eager env r₀) (henv : EnvWF env) {d fuel : Nat}
    {b ty : Expr} {s₀ : CState} (hs : CSOK cfg eager env s₀) (hwty : Expr.WScoped d ty)
    (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ inferLamsI r₀ false d fuel b 1 #[.fvar d ty] [ty]
    ⦃fun r s' => CSOK cfg eager env s' ∧
      (do
        let bt ← (pureFns cfg eager env).infer (d + 1) (b.instantiate1 (.fvar d ty))
        pure (Expr.forallE ty (bt.abstract1 d))) = .ok r ∧ Expr.WScoped d r; ⊤⦄ :=
  (inferLamsC_tail_sim ih henv hs rfl rfl rfl hwty hwb).triple relEC_inv

/-- The rows of a projection's guard simulate their pure original. -/
theorem checkGuardRowsC_spec (ih : SSimC Tot cfg eager env G r₀) (guardSort : Level) :
    ∀ {rows : List (Nat × Expr)} {s₀ : CState}, CSOK cfg eager env s₀ → GuardRowsWS rows →
      (Tot → Answers (checkGuardRows G.inferIO G.whnf guardSort rows)) →
      ⦃fun s => s = s₀⦄ checkGuardRowsI r₀
        guardSort rows
      ⦃fun v s' => CSOK cfg eager env s' ∧
        checkGuardRows G.inferIO G.whnf guardSort rows = .ok v; FailsOnly Tot⦄ := by
  intro rows
  induction rows with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkGuardRows] =>
      vcgen [checkGuardRowsI.eq_def] <;> finish
  | cons p rest ihr =>
    obtain ⟨d, dom⟩ := p
    intro s₀ hs hw _
    have hd := hw.head
    have hr := hw.tail
    sym only [conleche_grind, checkGuardRows] =>
      vcgen [checkGuardRowsI.eq_def, ih.inferIO, ih.whnf, ihr] <;> finish

/-- What a projection's rows lie under simulates its pure original. -/
theorem projGuardSortC_spec (ih : SSimC Tot cfg eager env G r₀) {cvT : ConstantVal} {caps : IndCaps}
    {us : List Level} {s₀ : CState} (hcl : cvT.type.hasFvar = false)
    (hs : CSOK cfg eager env s₀)
    (hG : Tot → Answers (projGuardSort G.whnf cvT caps us)) :
    ⦃fun s => s = s₀⦄ projGuardSortI r₀ cvT caps us
    ⦃fun v s' => CSOK cfg eager env s' ∧
      projGuardSort G.whnf cvT caps us = .ok v; FailsOnly Tot⦄ := by
  have hw : Expr.WScoped 0 (cvT.type.instantiateLevelParams cvT.levelParams us) :=
    Expr.WScoped.of_not_hasFvar (by rw [hasFvar_instantiateLevelParams]; exact hcl)
  sym only [conleche_grind, projGuardSort] =>
    vcgen [projGuardSortI.eq_def, instLevelParamsM_eq, formerSortLoopC_spec ih] <;> finish

/-- The cached guard rows are the kernel's (task #497). -/
theorem projGuardRowsGoC_eq :
    ∀ (k d : Nat) (e : Expr), projGuardRowsGoC k d e = projGuardRowsGo k d e
  | 0, _, .forallE .. => rfl
  | k + 1, d, .forallE dom body => by
    simp only [projGuardRowsGoC, projGuardRowsGo, hasLooseBVarBC_spec,
      Expr.instantiate1C_spec, projGuardRowsGoC_eq k (d + 1)]
    split <;> rfl
  | 0, _, .bvar _ | 0, _, .fvar .. | 0, _, .sort _ | 0, _, .const .. | 0, _, .app ..
  | 0, _, .lam .. | 0, _, .letE .. | 0, _, .lit _ | 0, _, .proj .. => rfl
  | _ + 1, _, .bvar _ | _ + 1, _, .fvar .. | _ + 1, _, .sort _ | _ + 1, _, .const ..
  | _ + 1, _, .app .. | _ + 1, _, .lam .. | _ + 1, _, .letE .. | _ + 1, _, .lit _
  | _ + 1, _, .proj .. => rfl

/-! ### The guard's fast case (task #498, L7)

`projGuardRowsC` reads the raw field telescope through `projGuardFastC`
before it rebuilds it.  Where the fast case answers, no field before the
projected one is mentioned after it, so the specification's loop steps
over every one of them and its one row is the projected field's domain
(`projGuardFastC_rows`). -/

/-- A window the reference answers `false` for holds no loose variable. -/
theorem Expr.hasLooseBVarInP_false :
    ∀ (e : Expr) {w d i : Nat}, Expr.hasLooseBVarInP w e d = false → d ≤ i → i < d + w →
      e.hasLooseBVar i = false := by
  have cut : ∀ (e : Expr) {d i : Nat}, e.bvarB ≤ d → d ≤ i → e.hasLooseBVar i = false :=
    fun e d i h hi => Expr.hasLooseBVar_eq_false_of_bound e i (by rw [← Expr.bvarB_eq]; omega)
  intro e
  induction e with
  | bvar k =>
    intro w d i h hd hw
    by_cases hc : (Expr.bvar k).bvarB ≤ d
    · exact cut _ hc hd
    · rw [Expr.hasLooseBVarInP.eq_def] at h
      simp only [hc, ite_false, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]
      omega
  | fvar _ _ _ => intro _ _ _ _ _ _; rfl
  | sort _ => intro _ _ _ _ _ _; rfl
  | const _ _ => intro _ _ _ _ _ _; rfl
  | lit _ => intro _ _ _ _ _ _; rfl
  | app f a ihf iha =>
    intro w d i h hd hw
    by_cases hc : (Expr.app f a).bvarB ≤ d
    · exact cut _ hc hd
    · rw [Expr.hasLooseBVarInP.eq_def] at h
      simp only [hc, ite_false, Bool.or_eq_false_iff] at h
      simp only [Expr.hasLooseBVar, ihf h.1 hd hw, iha h.2 hd hw, Bool.or_false]
  | lam ty b iht ihb =>
    intro w d i h hd hw
    by_cases hc : (Expr.lam ty b).bvarB ≤ d
    · exact cut _ hc hd
    · rw [Expr.hasLooseBVarInP.eq_def] at h
      simp only [hc, ite_false, Bool.or_eq_false_iff] at h
      simp only [Expr.hasLooseBVar, iht h.1 hd hw, ihb (i := i + 1) h.2 (by omega) (by omega), Bool.or_false]
  | forallE ty b iht ihb =>
    intro w d i h hd hw
    by_cases hc : (Expr.forallE ty b).bvarB ≤ d
    · exact cut _ hc hd
    · rw [Expr.hasLooseBVarInP.eq_def] at h
      simp only [hc, ite_false, Bool.or_eq_false_iff] at h
      simp only [Expr.hasLooseBVar, iht h.1 hd hw, ihb (i := i + 1) h.2 (by omega) (by omega), Bool.or_false]
  | letE t v b iht ihv ihb =>
    intro w d i h hd hw
    by_cases hc : (Expr.letE t v b).bvarB ≤ d
    · exact cut _ hc hd
    · rw [Expr.hasLooseBVarInP.eq_def] at h
      simp only [hc, ite_false, Bool.or_eq_false_iff] at h
      simp only [Expr.hasLooseBVar, iht h.1.1 hd hw, ihv h.1.2 hd hw,
        ihb (i := i + 1) h.2 (by omega) (by omega), Bool.or_false]
  | proj sn ix s ih =>
    intro w d i h hd hw
    by_cases hc : (Expr.proj sn ix s).bvarB ≤ d
    · exact cut _ hc hd
    · rw [Expr.hasLooseBVarInP.eq_def] at h
      simp only [hc, ite_false] at h
      simp only [Expr.hasLooseBVar, ih h hd hw]

/-- The empty window holds nothing. -/
theorem Expr.hasLooseBVarInP_zero : ∀ (e : Expr) (d : Nat), Expr.hasLooseBVarInP 0 e d = false := by
  intro e
  induction e with
  | bvar k =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]
    split
    · rfl
    · simp only [Nat.add_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  | fvar _ _ _ | sort _ | const _ _ | lit _ =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]; split <;> rfl
  | app f a ihf iha =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]; split
    · rfl
    · simp only [ihf, iha, Bool.or_false]
  | lam ty b iht ihb =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]; split
    · rfl
    · simp only [iht, ihb, Bool.or_false]
  | forallE ty b iht ihb =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]; split
    · rfl
    · simp only [iht, ihb, Bool.or_false]
  | letE t v b iht ihv ihb =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]; split
    · rfl
    · simp only [iht, ihv, ihb, Bool.or_false]
  | proj _ _ s ih =>
    intro d; rw [Expr.hasLooseBVarInP.eq_def]; split
    · rfl
    · simp only [ih]

/-- The cached window query is its reference. -/
theorem Expr.hasLooseBVarInC_spec {d w : Nat} {e : Expr} :
    Expr.hasLooseBVarInC d w e = Expr.hasLooseBVarInP w e d := by
  unfold Expr.hasLooseBVarInC
  split
  · next hw => subst hw; exact (Expr.hasLooseBVarInP_zero e d).symm
  · split
    · next h => exact (Expr.hasLooseBVarInP_cut h).symm
    · rw [Expr.resBool_eq]

/-- Substituting free variables at and above `off` leaves an index below
it occurring as it did. -/
theorem Expr.hasLooseBVar_instantiateList_fvars_lt :
    ∀ (acc : List Expr), (∀ a ∈ acc, ∃ k t, a = .fvar k t) →
      ∀ (e : Expr) {off i : Nat}, i < off →
        (e.instantiateList acc off).hasLooseBVar i = e.hasLooseBVar i
  | [], _, e, off, _, _ => by rw [Expr.instantiateList_nil]
  | v :: vs, hacc, e, off, i, hi => by
    obtain ⟨k, t, rfl⟩ := hacc v (List.mem_cons_self ..)
    rw [Expr.instantiateList_cons,
      Expr.hasLooseBVar_instantiate1_lt (v := .fvar k t) rfl _ hi,
      Expr.hasLooseBVar_instantiateList_fvars_lt vs
        (fun a ha => hacc a (List.mem_cons_of_mem _ ha)) e (by omega)]

/-- Where the fast case answers, the telescope mentions no field before
the window's top. -/
theorem projGuardFastC_below :
    ∀ (k j : Nat) (e : Expr) {dom : Expr}, projGuardFastC k j e = some dom →
      ∀ i, i < j → e.hasLooseBVar i = false
  | 0, j, .forallE dom' b, dom, h, i, hi => by
    simp only [projGuardFastC] at h
    split at h
    · exact nomatch h
    · next hc =>
      rw [Bool.not_eq_true, Expr.hasLooseBVarInC_spec] at hc
      exact Expr.hasLooseBVarInP_false _ hc (Nat.zero_le i) (by omega)
  | k + 1, j, .forallE dom0 body, dom, h, i, hi => by
    simp only [projGuardFastC] at h
    split at h
    · exact nomatch h
    · next hc =>
      rw [Bool.not_eq_true, Expr.hasLooseBVarInC_spec] at hc
      simp only [Expr.hasLooseBVar,
        Expr.hasLooseBVarInP_false _ hc (Nat.zero_le i) (by omega),
        projGuardFastC_below k (j + 1) body h (i + 1) (by omega), Bool.or_false]
  | 0, _, .bvar _, _, h, _, _ | 0, _, .fvar .., _, h, _, _ | 0, _, .sort _, _, h, _, _
  | 0, _, .const .., _, h, _, _ | 0, _, .app .., _, h, _, _ | 0, _, .lam .., _, h, _, _
  | 0, _, .letE .., _, h, _, _ | 0, _, .lit _, _, h, _, _ | 0, _, .proj .., _, h, _, _
  | _ + 1, _, .bvar _, _, h, _, _ | _ + 1, _, .fvar .., _, h, _, _
  | _ + 1, _, .sort _, _, h, _, _ | _ + 1, _, .const .., _, h, _, _
  | _ + 1, _, .app .., _, h, _, _ | _ + 1, _, .lam .., _, h, _, _
  | _ + 1, _, .letE .., _, h, _, _ | _ + 1, _, .lit _, _, h, _, _
  | _ + 1, _, .proj .., _, h, _, _ => by simp [projGuardFastC] at h

/-- **The fast case is the loop's answer**: over the telescope with the
parameters substituted, the specification steps over every field before
the projected one and returns its domain as the one row. -/
theorem projGuardFastC_rows {acc : List Expr} (hacc : ∀ a ∈ acc, ∃ k t, a = .fvar k t) :
    ∀ (k j d : Nat) (e : Expr) {dom : Expr}, projGuardFastC k j e = some dom →
      projGuardRowsGo k d (e.instantiateList acc j)
        = some [(d + k, dom.instantiateList acc (j + k))]
  | 0, j, d, .forallE dom' b, dom, h => by
    have hd : dom' = dom := by
      simp only [projGuardFastC] at h
      split at h
      · exact nomatch h
      · exact Option.some.inj h
    subst hd
    rw [Expr.instantiateList]
    rfl
  | k + 1, j, d, .forallE dom0 body, dom, h => by
    have hb : projGuardFastC k (j + 1) body = some dom := by
      simp only [projGuardFastC] at h
      split at h
      · exact nomatch h
      · exact h
    have hu : (body.instantiateList acc (j + 1)).hasLooseBVarB 0 = false := by
      rw [Expr.hasLooseBVarB_eq,
        Expr.hasLooseBVar_instantiateList_fvars_lt acc hacc body (by omega)]
      exact projGuardFastC_below k (j + 1) body hb 0 (by omega)
    rw [Expr.instantiateList]
    have e1 : d + 1 + k = d + (k + 1) := by omega
    have e2 : j + 1 + k = j + (k + 1) := by omega
    simp only [projGuardRowsGo, hu, Bool.false_eq_true, ite_false,
      projGuardFastC_rows hacc k (j + 1) (d + 1) body hb, e1, e2]
  | 0, _, _, .bvar _, _, h | 0, _, _, .fvar .., _, h | 0, _, _, .sort _, _, h
  | 0, _, _, .const .., _, h | 0, _, _, .app .., _, h | 0, _, _, .lam .., _, h
  | 0, _, _, .letE .., _, h | 0, _, _, .lit _, _, h | 0, _, _, .proj .., _, h
  | _ + 1, _, _, .bvar _, _, h | _ + 1, _, _, .fvar .., _, h
  | _ + 1, _, _, .sort _, _, h | _ + 1, _, _, .const .., _, h
  | _ + 1, _, _, .app .., _, h | _ + 1, _, _, .lam .., _, h
  | _ + 1, _, _, .letE .., _, h | _ + 1, _, _, .lit _, _, h
  | _ + 1, _, _, .proj .., _, h => by simp [projGuardFastC] at h

/-- The cached rows where the parameters do not open: none. -/
theorem projGuardRowsC_none {nP idx : Nat} {cty : Expr}
    (h : openPisAtFvars nP cty 0 = none) : projGuardRowsC nP idx cty = none := by
  unfold projGuardRowsC
  cases hraw : openPisRawGoC [] nP cty 0 with
  | none => rfl
  | some p =>
    obtain ⟨fvs, acc, r⟩ := p
    have ho := openPisAtFvarsC_eq nP cty 0
    simp only [openPisAtFvarsC, openPisAtFvarsGoC, hraw, h] at ho
    exact nomatch ho

/-- The cached rows where the parameters open: the loop over the opened
residual. -/
theorem projGuardRowsC_some {nP idx : Nat} {cty r : Expr} {fvs : List Expr}
    (h : openPisAtFvars nP cty 0 = some (fvs, r)) :
    projGuardRowsC nP idx cty = projGuardRowsGo idx nP r := by
  unfold projGuardRowsC
  cases hraw : openPisRawGoC [] nP cty 0 with
  | none =>
    have ho := openPisAtFvarsC_eq nP cty 0
    simp only [openPisAtFvarsC, openPisAtFvarsGoC, hraw, h] at ho
    exact nomatch ho
  | some p =>
    obtain ⟨fvs', acc, R⟩ := p
    have ho := openPisAtFvarsC_eq nP cty 0
    simp only [openPisAtFvarsC, openPisAtFvarsGoC, hraw, h, Expr.instantiateListC_spec,
      Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨-, rfl⟩ := ho
    have hacc := openPisRawGoC_fvars [] nP cty 0 (by simp) hraw
    simp only
    split
    · next dom hf =>
      rw [Expr.instantiateListC_spec, projGuardFastC_rows hacc idx 0 nP R hf, Nat.zero_add]
    · rw [Expr.instantiateListC_spec, projGuardRowsGoC_eq]

/-- The rows at a guardSort simulate their pure original. -/
theorem projRowsC_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env)
    {entry : ProjEntry} {us : List Level} {guardSort : Level} {s₀ : CState}
    (hs : CSOK cfg eager env s₀)
    (hG : Tot → Answers ((match projGuardRows env.find? entry us with | some rows => checkGuardRows G.inferIO G.whnf guardSort rows | none => throw (.invalid "projection from a propositional structure must be a proposition") : CheckM _))) :
    ⦃fun s => s = s₀⦄ checkProjRowsI (mkFEnv env) r₀
      entry us guardSort
    ⦃fun v s' => CSOK cfg eager env s' ∧
      (match projGuardRows env.find? entry us with
        | some rows => checkGuardRows G.inferIO
            G.whnf guardSort rows
        | none => throw (.invalid "projection from a propositional structure must be a proposition")
        : CheckM _) = .ok v; FailsOnly Tot⦄ := by
  cases hc : env.find? entry.ctor with
  | none =>
    have hp : projGuardRows env.find? entry us = none := by
      simp only [projGuardRows, hc]
    sym only [conleche_grind, constTyOf, Option.isSome_some] =>
      vcgen [checkProjRowsI.eq_def, constTyAtM_spec (env := env), checkGuardRowsC_spec ih] <;>
        finish
  | some ci =>
    cases ho : openPisAtFvars entry.numParams
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) 0 with
    | none =>
      have hp : projGuardRows env.find? entry us = none := by
        simp only [projGuardRows, hc, ho]
      have hr := projGuardRowsC_none (idx := entry.idx) ho
      sym only [conleche_grind, constTyOf, Option.isSome_some] =>
        vcgen [checkProjRowsI.eq_def, constTyAtM_spec (env := env), checkGuardRowsC_spec ih] <;>
          finish
    | some p =>
      obtain ⟨fvsP, r⟩ := p
      have hr := projGuardRowsC_some (idx := entry.idx) ho
      cases hg : projGuardRowsGo entry.idx entry.numParams r with
      | none =>
        have hp : projGuardRows env.find? entry us = none := by
          simp only [projGuardRows, hc, ho, hg]
        sym only [conleche_grind, constTyOf, Option.isSome_some] =>
          vcgen [checkProjRowsI.eq_def, constTyAtM_spec (env := env), checkGuardRowsC_spec ih] <;>
            finish
      | some rows =>
        have hp : projGuardRows env.find? entry us = some rows := by
          simp only [projGuardRows, hc, ho, hg]
        have hws : GuardRowsWS rows :=
          projGuardRows_ws (fun ci' hc' => (henv.consts _ (Env.find?_mem hc')).1) hp
        sym only [conleche_grind, constTyOf, Option.isSome_some] =>
          vcgen [checkProjRowsI.eq_def, constTyAtM_spec (env := env), checkGuardRowsC_spec ih] <;>
            finish

/-- A projection's guard simulates its pure original. -/
theorem checkProjGuardC_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env)
    {entry : ProjEntry} {us : List Level} {s₀ : CState} (hs : CSOK cfg eager env s₀)
    (hG : Tot → Answers (checkProjGuard G.inferIO G.whnf env entry us)) :
    ⦃fun s => s = s₀⦄ checkProjGuardI (mkFEnv env) r₀
      entry us
    ⦃fun v s' => CSOK cfg eager env s' ∧
      checkProjGuard G.inferIO
        G.whnf env entry us = .ok v; FailsOnly Tot⦄ := by
  unfold checkProjGuardI
  unfold checkProjGuard at hG ⊢
  simp only [mkFEnv_find_fun]
  rcases hT : env.find? entry.structName with _ | ci
  · simp only [hT] at hG ⊢
    sym only [conleche_grind] => vcgen <;> finish
  · cases ci with
    | indInfo cvT caps =>
      have hcl : cvT.type.hasFvar = false := (henv.consts _ (Env.find?_mem hT)).1
      simp only [hT] at hG ⊢
      sym only [conleche_grind] =>
        vcgen [projGuardSortC_spec ih hcl, projRowsC_spec ih henv] <;> finish
    | _ =>
      all_goals
        simp only [hT] at hG ⊢
        sym only [conleche_grind] => vcgen <;> finish

/-- `checkProjGuardC_spec` at the io views the io body runs it at. -/
theorem checkProjGuardC_specIO (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env)
    {entry : ProjEntry} {us : List Level} {s₀ : CState} (hs : CSOK cfg eager env s₀)
    (hG : Tot → Answers (checkProjGuard (CoreFns.ioView G).infer (CoreFns.ioView G).whnf env entry us)) :
    ⦃fun s => s = s₀⦄ checkProjGuardI (mkFEnv env) r₀
      entry us
    ⦃fun v s' => CSOK cfg eager env s' ∧
      checkProjGuard (CoreFns.ioView G).infer
        (CoreFns.ioView G).whnf env entry us = .ok v; FailsOnly Tot⦄ :=
  checkProjGuardC_spec ih henv hs hG

/-- The cached inference body simulates the specification body; the
application clause through the spine walk and `inferSpine_sound_body`. -/
theorem inferBodyC_spec (ih : SSimCSound cfg eager env r₀) (henv : EnvWF env) :
    BodySpec cfg eager env (inferBodyI (mkFEnv env) r₀ false)
      (inferBody cfg (pureFns cfg eager env) env) := by
  intro s₀ d i hs hw
  sym only [conleche_grind, inferBody, mkFEnv_natLit, mkFEnv_strLit, strTableOkF_eq, mkFEnv_byteLit, byteTableOkF_eq,
      mkFEnv_findProj?, constTyOf, ProjEntry.typeAtI_eq,
      toListRev_empty, Option.isSome_some, EnvWF.constTy_closed henv, wscoped_typeAt henv] =>
    vcgen [inferBodyI.eq_def, peelFuelM, maxNatSizeM, inst1M_eq, ih.infer, ih.whnf,
      ih.defeq, ensureSortC_spec ih, constTyAtM_spec (env := env), inferSpineC_spec ih,
      inferPisC_tail_spec ih, inferLamsC_tail_spec ih henv, checkProjGuardC_spec ih henv] <;> finish

/-- The cached io spine walk's answer is the io application clause's
(`inferSpineIO_sound_body`). -/
theorem inferBodyIO_app {d : Nat} {g a tf v : Expr}
    (h₁ : (pureFns cfg eager env).inferIO d (Expr.app g a).getAppFn = .ok tf)
    (h₂ : inferSpineIO (pureFns cfg eager env) d tf [] (Expr.app g a).getAppArgs = .ok v) :
    inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env d (.app g a) = .ok v := by
  exact inferSpineIO_sound_body d g a v (by rw [h₁]; exact h₂)
grind_pattern [conleche_grind] inferBodyIO_app =>
  inferSpineIO (pureFns cfg eager env) d tf [] (Expr.app g a).getAppArgs, @Except.ok CheckError Expr v,
  inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env d (.app g a)

/-- The io inference body's walk (task #172 B4).  The leaf and `proj`
arms are `inferBodyI`'s at the io view; the binder and `letE` arms are
the io lane's own chained clauses; the application arm is the io spine
walk (`inferSpineIOI`, no argument check) with
`inferSpineIO_sound_body`. -/
theorem inferBodyIOC_spec (ih : SSimCSound cfg eager env r₀) (henv : EnvWF env) :
    BodySpec cfg eager env
      (inferBodyIOI (mkFEnv env) r₀)
      (inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env) := by
  intro s₀ d i hs hw
  sym only [conleche_grind, inferBodyIO, CoreFns.ioView_infer, CoreFns.ioView_whnf,
      mkFEnv_natLit, mkFEnv_strLit, strTableOkF_eq, mkFEnv_byteLit, byteTableOkF_eq, mkFEnv_findProj?, constTyOf,
      ProjEntry.typeAtI_eq, toListRev_empty, Option.isSome_some,
      EnvWF.constTy_closed henv, wscoped_typeAt henv] =>
    vcgen [inferBodyIOI.eq_def, inferBodyI.eq_def, maxNatSizeM, abstract1M_eq,
      ensureSortIOC_spec ih, inst1M_eq, ih.inferIO, ih.whnf,
      constTyAtM_spec (env := env), inferSpineIOC_spec ih, checkProjGuardC_specIO ih henv] <;>
        finish

end Walks3

end ConLeche.Cached
