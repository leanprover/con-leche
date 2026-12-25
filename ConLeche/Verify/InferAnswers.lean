module

public import ConLeche.Verify.BinderLoop
public import ConLeche.Kernel.CoreOrder
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops of inference answer where `infer` does

`inferBody` types an application argument by argument, the cached loop the whole spine at once
(`inferSpine`).  Over any record `G` of answers, where the body answers, so does the walk.  As for
`whnfCore` (`Reaches`), the statement that goes through the induction on the pure knot speaks of any
further arguments (`Infers`).
-/

namespace ConLeche
open Expr
open Lean.Order

/-- The walk of the type `t` over `args` answers. -/
@[expose] def Walks (G : CoreFns) (d : Nat) (t : Expr) (acc args : List Expr) : Prop :=
  ∃ r, inferSpine G d t acc args = .ok r

/-- `e` has type `t`: its head has a type, whose walk over the arguments of `e` and any more answers
where the walk of `t` over those does. -/
@[expose] def Infers (G : CoreFns) (d : Nat) (e t : Expr) : Prop :=
  ∃ th, G.infer d e.getAppFn = .ok th ∧
    ∀ args, Walks G d t [] args → Walks G d th [] (e.getAppArgs ++ args)

section
variable {cfg : CoreConfig} {G : CoreFns} {env : Env} {d : Nat}

private theorem bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    ((Except.ok a : CheckM α) >>= f) = f a := rfl

private theorem ok_of_le {α : Type} {x y : CheckM α} (h : x ⊑ y) {v : α} (hx : x = .ok v) :
    y = .ok v := by
  cases h with
  | bot => exact nomatch hx
  | refl => exact hx

private theorem idMono : monotone (fun r : CoreFns => r) := fun _ _ h => h

/-- What the argument asks of the record: a Π-type is its own `whnf`. -/
@[expose] def PiWhnf (G : CoreFns) : Prop := ∀ d ty b, G.whnf d (.forallE ty b) = .ok (.forallE ty b)

/-- Pending arguments substituted now or later: the walk is the same. -/
theorem inferSpine_inst (hpi : PiWhnf G) : ∀ (args : List Expr) (t : Expr) (acc : List Expr),
    inferSpine G d (t.instantiateList acc) [] args = inferSpine G d t acc args
  | [], t, acc => by rw [inferSpine_nil, inferSpine_nil, instantiateList_nil]
  | a :: rest, t, acc => by
    by_cases ht : ∃ dom b, t = Expr.forallE dom b
    · obtain ⟨dom, b, rfl⟩ := ht
      rw [instList_forallE, inferSpine_pi, inferSpine_pi]
      unfold inferSpinePi
      rw [instantiateList_nil, ← inferSpine_inst hpi rest (b.instantiateList acc 1) [a],
        instList_single, ← instList_cons0, inferSpine_inst hpi rest b (a :: acc)]
    · rw [inferSpine_ne_pi _ _ (fun dom b h => ht ⟨dom, b, h⟩)]
      unfold inferSpineWhnf
      by_cases hi : ∃ dom b, t.instantiateList acc = Expr.forallE dom b
      · obtain ⟨dom, b, hi⟩ := hi
        rw [hi, inferSpine_pi, hpi, ok_bind]
        unfold inferSpinePi
        rw [instantiateList_nil]
      · rw [inferSpine_ne_pi _ _ (fun dom b h => hi ⟨dom, b, h⟩)]
        unfold inferSpineWhnf
        rw [instantiateList_nil]

/-- **Where `infer`'s body answers at an application, the spine is typed**, if the record's `infer`
answers at the function are of that kind. -/
theorem infers_app (hpi : PiWhnf G) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {d e t}, G'.infer d e = .ok t → Infers G d e t) {f a t : Expr}
    (h : inferBody cfg G' env d (.app f a) = .ok t) : Infers G d (.app f a) t := by
  simp only [inferBody] at h
  obtain ⟨tf, hf, h⟩ := bind_ok h
  obtain ⟨w, hw, h⟩ := bind_ok h
  obtain ⟨th, hth, hs⟩ := hG' hf
  cases w with
  | forallE dom body =>
    obtain ⟨ta, hta, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    cases b with
    | false => exact nomatch h
    | true =>
    cases h
    have hw : G.whnf d tf = _ := ok_of_le (CoreFns.monotone_whnf_app _ idMono d tf _ _ hle) hw
    have hta : G.infer d a = _ := ok_of_le (CoreFns.monotone_infer_app _ idMono d a _ _ hle) hta
    have hb : defeqArg G d a ta dom = _ := ok_of_le (defeqArg.record_monotone _ _ idMono d a ta dom _ _ hle) hb
    refine ⟨th, hth, fun args ⟨r, hr⟩ => ?_⟩
    rw [getAppArgs, List.append_assoc]
    refine hs (a :: args) ⟨r, ?_⟩
    rw [← instList_single, inferSpine_inst hpi] at hr
    by_cases hp : ∃ dom b, tf = Expr.forallE dom b
    · obtain ⟨dom', b', rfl⟩ := hp
      rw [hpi] at hw
      cases hw
      rw [inferSpine_pi, inferSpinePi, instantiateList_nil, hta, ok_bind, hb, ok_bind]
      exact hr
    · rw [inferSpine_ne_pi _ _ (fun dom b h => hp ⟨dom, b, h⟩), inferSpineWhnf, instantiateList_nil,
        hw, ok_bind]
      simp only [hta, ok_bind, hb]
      exact hr
  | _ => exact nomatch h

/-- The walk the cached loop runs at an application answers. -/
theorem Infers.walks {e t : Expr} (h : Infers G d e t) :
    ∃ r, (G.infer d e.getAppFn >>= fun th => inferSpine G d th [] e.getAppArgs) = .ok r := by
  obtain ⟨th, hth, hs⟩ := h
  obtain ⟨r, hr⟩ := hs [] ⟨_, inferSpine_nil ..⟩
  rw [List.append_nil] at hr
  exact ⟨r, by rw [hth, ok_bind, hr]⟩

/-! ## The binder telescopes

`inferBody` types a telescope binder by binder, the cached loops peel it (`inferLams`, `inferPis`)
and type what is left once.  The statement for the induction speaks of every way in which the loop
can have come to the opened term `e`. -/

/-- The λ-loop answers wherever it has come to `e`, at depth `m`. -/
@[expose] def LamsAnswer (G : CoreFns) (m : Nat) (e : Expr) : Prop :=
  ∀ d k fuel t fvs stk, d + k = m → t.instantiateList fvs = e →
    ∃ r, inferLams G d fuel t k fvs stk = .ok r

/-- The ∀-loop answers wherever it has come to `e`, at depth `m`, if the type `t` of `e` is a sort. -/
@[expose] def PisAnswer (G : CoreFns) (m : Nat) (e ty : Expr) : Prop :=
  (∃ v, G.whnf m ty = .ok (.sort v)) → ∀ d k fuel t fvs stk, d + k = m →
    t.instantiateList fvs = e → ∃ r, inferPis G d fuel t k fvs stk = .ok r

private theorem inferLamsOut_ok (d : Nat) : ∀ (stk : List Expr) (j : Nat) (cur : Expr),
    ∃ r, inferLamsOut d stk j cur = .ok r
  | [], _, _ => ⟨_, rfl⟩
  | _ :: rest, _, _ => inferLamsOut_ok d rest _ _

private theorem inferPisOut_ok : ∀ (stk : List Level) (v : Level), ∃ r, inferPisOut stk v = .ok r
  | [], _ => ⟨_, rfl⟩
  | _ :: rest, _ => inferPisOut_ok rest _

private theorem inferLamsLeaf_ok {m : Nat} {e ty : Expr} (he : G.infer m e = .ok ty)
    {d k : Nat} {t : Expr} {fvs stk : List Expr} (hm : d + k = m) (ht : t.instantiateList fvs = e) :
    ∃ r, inferLamsLeaf G d t k fvs stk = .ok r := by
  subst hm ht
  obtain ⟨r, hr⟩ := inferLamsOut_ok d stk (k - 1) (ty.abstractRange d k)
  exact ⟨r, by unfold inferLamsLeaf; rw [he, ok_bind, hr]⟩

private theorem inferPisLeaf_ok {m : Nat} {e ty : Expr} (he : G.infer m e = .ok ty) {v : Level}
    (hv : G.whnf m ty = .ok (.sort v)) {d k : Nat} {t : Expr} {fvs : List Expr} {stk : List Level}
    (hm : d + k = m) (ht : t.instantiateList fvs = e) :
    ∃ r, inferPisLeaf G d t k fvs stk = .ok r := by
  subst hm ht
  obtain ⟨r, hr⟩ := inferPisOut_ok stk v
  exact ⟨.sort r, by unfold inferPisLeaf; rw [he, ok_bind, hv, ok_bind]; simp only [hr, ok_bind]; rfl⟩

/-- **Where `infer`'s body answers, so does the λ-loop.** -/
theorem lamsAnswer_of_body {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {m e t}, G'.infer m e = .ok t → LamsAnswer G m e) {m : Nat} {e ty : Expr}
    (he : G.infer m e = .ok ty) {ty' : Expr} (h : inferBody cfg G' env m e = .ok ty') :
    LamsAnswer G m e := by
  intro d k fuel t fvs stk hm ht
  cases fuel with
  | zero => exact inferLamsLeaf_ok he hm ht
  | succ fuel =>
    by_cases hl : ∃ dom b, t = Expr.lam dom b
    · obtain ⟨dom, b, rfl⟩ := hl
      rw [instList_lam] at ht
      subst hm ht
      simp only [inferBody] at h
      obtain ⟨tty, htty, h⟩ := bind_ok h
      obtain ⟨w, hw, h⟩ := bind_ok h
      cases w with
      | sort u =>
        obtain ⟨bt, hbt, -⟩ := bind_ok h
        have htty : G.infer (d + k) (dom.instantiateList fvs) = _ :=
          ok_of_le (CoreFns.monotone_infer_app _ idMono _ _ _ _ hle) htty
        have hw : G.whnf (d + k) tty = _ :=
          ok_of_le (CoreFns.monotone_whnf_app _ idMono _ _ _ _ hle) hw
        rw [inferLams_succ_lam, htty, ok_bind, hw, ok_bind]
        exact hG' hbt d (k + 1) fuel b _ _ rfl (instList_cons0 ..)
      | _ => exact nomatch h
    · rw [inferLams_succ_ne_lam _ (fun dom b h => hl ⟨dom, b, h⟩)]
      exact inferLamsLeaf_ok he hm ht

/-- **Where `infer`'s body answers, so does the ∀-loop.** -/
theorem pisAnswer_of_body {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {m e t}, G'.infer m e = .ok t → PisAnswer G m e t) {m : Nat} {e ty : Expr}
    (he : G.infer m e = .ok ty) (h : inferBody cfg G' env m e = .ok ty) : PisAnswer G m e ty := by
  intro ⟨v, hv⟩ d k fuel t fvs stk hm ht
  cases fuel with
  | zero => exact inferPisLeaf_ok he hv hm ht
  | succ fuel =>
    by_cases hl : ∃ dom b, t = Expr.forallE dom b
    · obtain ⟨dom, b, rfl⟩ := hl
      rw [instList_forallE] at ht
      subst hm ht
      simp only [inferBody] at h
      obtain ⟨tty, htty, h⟩ := bind_ok h
      obtain ⟨w, hw, h⟩ := bind_ok h
      cases w with
      | sort u =>
        obtain ⟨bt, hbt, h⟩ := bind_ok h
        obtain ⟨v', hv', -⟩ := bind_ok h
        have htty : G.infer (d + k) (dom.instantiateList fvs) = _ :=
          ok_of_le (CoreFns.monotone_infer_app _ idMono _ _ _ _ hle) htty
        have hw : G.whnf (d + k) tty = _ :=
          ok_of_le (CoreFns.monotone_whnf_app _ idMono _ _ _ _ hle) hw
        have hs : ∃ v, G.whnf (d + k + 1) bt = .ok (.sort v) := by
          unfold ensureSort at hv'
          obtain ⟨x, hx, hv'⟩ := bind_ok hv'
          cases x with
          | sort v =>
            exact ⟨v, ok_of_le (CoreFns.monotone_whnf_app _ idMono _ _ _ _ hle) hx⟩
          | _ => exact nomatch hv'
        rw [inferPis_succ_pi, htty, ok_bind, hw, ok_bind]
        exact hG' hbt hs d (k + 1) fuel b _ _ rfl (instList_cons0 ..)
      | _ => exact nomatch h
    · rw [inferPis_succ_ne_pi _ (fun dom b h => hl ⟨dom, b, h⟩)]
      exact inferPisLeaf_ok he hv hm ht

/-! ## The bodies, loop by loop -/

/-- `inferBody` with its loops: an application by the walk along its spine, a telescope by its loop
(`fuel` is the loop's peel budget). -/
@[expose] def inferBodyW (cfg : CoreConfig) (G : CoreFns) (env : Env) (fuel d : Nat) :
    Expr → CheckM Expr
  | .app f a => do
    let tf ← G.infer d (Expr.app f a).getAppFn
    inferSpine G d tf [] (Expr.app f a).getAppArgs
  | .lam ty b => do
    let tty ← G.infer d ty
    match ← G.whnf d tty with
    | .sort _ => inferLams G d fuel b 1 [.fvar d ty] [ty]
    | _ => throw (.invalid "expected a sort")
  | .forallE ty b => do
    let tty ← G.infer d ty
    match ← G.whnf d tty with
    | .sort u => inferPis G d fuel b 1 [.fvar d ty] [u]
    | _ => throw (.invalid "expected a sort")
  | e => inferBody cfg G env d e

/-- What `infer`'s answers over `G` are, for the loops. -/
structure InferOK (G : CoreFns) (d : Nat) (e t : Expr) : Prop where
  infers : Infers G d e t
  lams : LamsAnswer G d e
  pis : PisAnswer G d e t

/-- **Where `infer`'s body answers, so does the body with its loops.** -/
theorem inferBodyW_answers (hpi : PiWhnf G) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {d e t}, G'.infer d e = .ok t → InferOK G d e t) {fuel : Nat} {e t : Expr}
    (h : inferBody cfg G' env d e = .ok t) : ∃ r, inferBodyW cfg G env fuel d e = .ok r := by
  have other : ∃ r, inferBody cfg G env d e = .ok r :=
    ⟨t, ok_of_le (inferBody.record_monotone _ cfg _ idMono env d e _ _ hle) h⟩
  cases e with
  | app f a => exact (infers_app hpi hle (fun h => (hG' h).infers) h).walks
  | lam ty b =>
    simp only [inferBody] at h
    obtain ⟨tty, htty, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases w with
    | sort u =>
      obtain ⟨bt, hbt, -⟩ := bind_ok h
      have htty : G.infer d ty = _ := ok_of_le (CoreFns.monotone_infer_app _ idMono _ _ _ _ hle) htty
      have hw : G.whnf d tty = _ := ok_of_le (CoreFns.monotone_whnf_app _ idMono _ _ _ _ hle) hw
      simp only [inferBodyW, htty, hw, ok_bind]
      exact (hG' hbt).lams d 1 fuel b _ _ rfl (instList_single ..)
    | _ => exact nomatch h
  | forallE ty b =>
    simp only [inferBody] at h
    obtain ⟨tty, htty, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases w with
    | sort u =>
      obtain ⟨bt, hbt, h⟩ := bind_ok h
      obtain ⟨v', hv', -⟩ := bind_ok h
      have htty : G.infer d ty = _ := ok_of_le (CoreFns.monotone_infer_app _ idMono _ _ _ _ hle) htty
      have hw : G.whnf d tty = _ := ok_of_le (CoreFns.monotone_whnf_app _ idMono _ _ _ _ hle) hw
      simp only [inferBodyW, htty, hw, ok_bind]
      refine (hG' hbt).pis ?_ d 1 fuel b _ _ rfl (instList_single ..)
      unfold ensureSort at hv'
      obtain ⟨x, hx, hv'⟩ := bind_ok hv'
      cases x with
      | sort v => exact ⟨v, ok_of_le (CoreFns.monotone_whnf_app _ idMono _ _ _ _ hle) hx⟩
      | _ => exact nomatch hv'
    | _ => exact nomatch h
  | _ => exact other

/-- **An answer of `infer`'s body is one for the loops**, where `infer` itself answers. -/
theorem inferOK_of_body (hpi : PiWhnf G) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {d e t}, G'.infer d e = .ok t → InferOK G d e t) {e t : Expr}
    (h : inferBody cfg G' env d e = .ok t) (he : G.infer d e = .ok t) : InferOK G d e t := by
  refine ⟨?_, lamsAnswer_of_body hle (fun h => (hG' h).lams) he h,
    pisAnswer_of_body hle (fun h => (hG' h).pis) he h⟩
  by_cases ha : ∃ f a, e = Expr.app f a
  · obtain ⟨f, a, rfl⟩ := ha
    exact infers_app hpi hle (fun h => (hG' h).infers) h
  · have hh : e.getAppFn = e ∧ e.getAppArgs = [] := by
      cases e with
      | app f a => exact absurd ⟨f, a, rfl⟩ ha
      | _ => exact ⟨rfl, rfl⟩
    exact ⟨t, by rw [hh.1]; exact he, fun args h => by rw [hh.2]; exact h⟩

/-- **The body with its loops answers what `infer`'s body does**, over the pure core. -/
theorem inferBodyW_sound {eager : Bool} {fuel : Nat} {e t : Expr}
    (h : inferBodyW cfg (pureFns cfg eager env) env fuel d e = .ok t) :
    inferBody cfg (pureFns cfg eager env) env d e = .ok t := by
  cases e with
  | app f a => exact inferSpine_sound_body d f a t h
  | lam ty b =>
    simp only [inferBodyW] at h
    obtain ⟨tty, htty, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases w with
    | sort u =>
      simp only [inferBody, htty, hw, ok_bind]
      have := inferLams_sound fuel b 1 [.fvar d ty] [ty] t rfl h
      rw [instList_single] at this
      exact this
    | _ => exact nomatch h
  | forallE ty b =>
    simp only [inferBodyW] at h
    obtain ⟨tty, htty, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases w with
    | sort u =>
      simp only [inferBody, htty, hw, ok_bind]
      have := inferPis_sound fuel b 1 [.fvar d ty] [u] t rfl (Nat.le_refl 1) h
      rw [instList_single] at this
      exact this
    | _ => exact nomatch h
  | _ => exact h

/-! ## The io grade -/

/-- Pending arguments substituted now or later: the io walk is the same. -/
theorem inferSpineIO_inst (hpi : PiWhnf G) : ∀ (args : List Expr) (t : Expr) (acc : List Expr),
    inferSpineIO G d (t.instantiateList acc) [] args = inferSpineIO G d t acc args
  | [], t, acc => by rw [inferSpineIO_nil, inferSpineIO_nil, instantiateList_nil]
  | a :: rest, t, acc => by
    by_cases ht : ∃ dom b, t = Expr.forallE dom b
    · obtain ⟨dom, b, rfl⟩ := ht
      rw [instList_forallE, inferSpineIO_pi, inferSpineIO_pi]
      unfold inferSpineIOPi
      rw [← inferSpineIO_inst hpi rest (b.instantiateList acc 1) [a],
        instList_single, ← instList_cons0, inferSpineIO_inst hpi rest b (a :: acc)]
    · rw [inferSpineIO_ne_pi _ _ (fun dom b h => ht ⟨dom, b, h⟩)]
      by_cases hi : ∃ dom b, t.instantiateList acc = Expr.forallE dom b
      · obtain ⟨dom, b, hi⟩ := hi
        rw [hi, inferSpineIO_pi, inferSpineIOWhnf, hi, hpi, ok_bind]
        rfl
      · rw [inferSpineIO_ne_pi _ _ (fun dom b h => hi ⟨dom, b, h⟩)]
        simp only [inferSpineIOWhnf, instantiateList_nil]

/-- `Infers` at the io grade. -/
@[expose] def InfersIO (G : CoreFns) (d : Nat) (e t : Expr) : Prop :=
  ∃ th, G.inferIO d e.getAppFn = .ok th ∧
    ∀ args, (∃ r, inferSpineIO G d t [] args = .ok r) →
      ∃ r, inferSpineIO G d th [] (e.getAppArgs ++ args) = .ok r

/-- `inferBodyIO` with its loop. -/
@[expose] def inferBodyIOW (cfg : CoreConfig) (G : CoreFns) (env : Env) (d : Nat) :
    Expr → CheckM Expr
  | .app f a => do
    let tf ← G.inferIO d (Expr.app f a).getAppFn
    inferSpineIO G d tf [] (Expr.app f a).getAppArgs
  | e => inferBodyIO cfg G.ioView env d e

theorem infersIO_app (hpi : PiWhnf G) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {d e t}, G'.inferIO d e = .ok t → InfersIO G d e t) {f a t : Expr}
    (h : inferBodyIO cfg G'.ioView env d (.app f a) = .ok t) : InfersIO G d (.app f a) t := by
  simp only [inferBodyIO] at h
  obtain ⟨tf, hf, h⟩ := bind_ok h
  obtain ⟨w, hw, h⟩ := bind_ok h
  obtain ⟨th, hth, hs⟩ := hG' hf
  cases w with
  | forallE dom body =>
    cases h
    have hw : G.whnf d tf = _ := ok_of_le (CoreFns.monotone_whnf_app _ idMono d tf _ _ hle) hw
    refine ⟨th, hth, fun args ⟨r, hr⟩ => ?_⟩
    rw [getAppArgs, List.append_assoc]
    refine hs (a :: args) ⟨r, ?_⟩
    rw [← instList_single, inferSpineIO_inst hpi] at hr
    by_cases hp : ∃ dom b, tf = Expr.forallE dom b
    · obtain ⟨dom', b', rfl⟩ := hp
      rw [hpi] at hw
      cases hw
      rw [inferSpineIO_pi]; exact hr
    · rw [inferSpineIO_ne_pi _ _ (fun dom b h => hp ⟨dom, b, h⟩)]
      simp only [inferSpineIOWhnf, instantiateList_nil, hw, ok_bind]
      exact hr
  | _ => exact nomatch h

theorem inferBodyIOW_answers (hpi : PiWhnf G) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {d e t}, G'.inferIO d e = .ok t → InfersIO G d e t) {e t : Expr}
    (h : inferBodyIO cfg G'.ioView env d e = .ok t) : ∃ r, inferBodyIOW cfg G env d e = .ok r := by
  have other : ∃ r, inferBodyIO cfg G.ioView env d e = .ok r :=
    ⟨t, ok_of_le (inferBodyIO.record_monotone _ cfg _ (CoreFns.monotone_ioView _ idMono) env d e
      _ _ hle) h⟩
  cases e with
  | app f a =>
    obtain ⟨th, hth, hs⟩ := infersIO_app hpi hle hG' h
    obtain ⟨r, hr⟩ := hs [] ⟨_, inferSpineIO_nil ..⟩
    rw [List.append_nil] at hr
    exact ⟨r, by simp only [inferBodyIOW, hth, ok_bind, hr]⟩
  | _ => exact other

theorem infersIO_of_body (hpi : PiWhnf G) {G' : CoreFns} (hle : G' ⊑ G)
    (hG' : ∀ {d e t}, G'.inferIO d e = .ok t → InfersIO G d e t) {e t : Expr}
    (h : inferBodyIO cfg G'.ioView env d e = .ok t) (he : G.inferIO d e = .ok t) :
    InfersIO G d e t := by
  by_cases ha : ∃ f a, e = Expr.app f a
  · obtain ⟨f, a, rfl⟩ := ha
    exact infersIO_app hpi hle hG' h
  · have hh : e.getAppFn = e ∧ e.getAppArgs = [] := by
      cases e with
      | app f a => exact absurd ⟨f, a, rfl⟩ ha
      | _ => exact ⟨rfl, rfl⟩
    exact ⟨t, by rw [hh.1]; exact he, fun args h => by rw [hh.2]; exact h⟩

theorem inferBodyIOW_sound {eager : Bool} {e t : Expr}
    (h : inferBodyIOW cfg (pureFns cfg eager env) env d e = .ok t) :
    inferBodyIO cfg (pureFns cfg eager env).ioView env d e = .ok t := by
  cases e with
  | app f a => exact inferSpineIO_sound_body d f a t h
  | _ => exact h

end

end ConLeche
