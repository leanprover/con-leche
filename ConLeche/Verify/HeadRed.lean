module

public import ConLeche.Verify.Halts
public import ConLeche.Verify.WhnfLe
import ConLeche.Verify.InferLemmas

public section

/-!
# Head reduction as a relation

What `whnf` does with a term, one step at a time (`WRed`): β, ζ, ι and the projections at the head of
the spine (`HeadRed`, whatever the arguments after it), δ and the operations on literals of the whole
term.  A projection's scrutinee may be reduced in place, which `whnf` does not do and its loops do.

Two facts carry the loops' proofs:

* **backwards** a good answer is kept (`WReds.whnfLe`): where the reduct has one, so has the term;
* **forwards** termination is kept, by definition: a term *stops* (`Stops`) where every reduction
  from it ends and `whnf`'s nested runs answer at every term on the way.  Where `whnf`'s body answers,
  its term stops (`stops_of_body`).
-/

namespace ConLeche
open Expr
open Lean.Order

mutual

/-- A step at the head of a spine. -/
inductive HeadRed (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | beta (ty b a : Expr) : HeadRed cfg eager env d (.app (.lam ty b) a) (b.instantiate1 a)
  | zeta (ty v b : Expr) : HeadRed cfg eager env d (.letE ty v b) (b.instantiate1 v)
  | iota {e r : Expr} (h : iotaRec cfg (pureFns cfg eager env) env d e = .ok (some r)) :
      HeadRed cfg eager env d e r
  | proj {sn : Name} {i : Nat} {pe c m : Expr} (h : whnf cfg eager env d pe = .ok c)
      (hr : reduceProjCore cfg env sn i c = some m) : HeadRed cfg eager env d (.proj sn i pe) m
  | projArg (sn : Name) (i : Nat) {pe pe' : Expr} (h : WRed cfg eager env d pe pe') :
      HeadRed cfg eager env d (.proj sn i pe) (.proj sn i pe')
  | app {f f' : Expr} (h : HeadRed cfg eager env d f f') (a : Expr) :
      HeadRed cfg eager env d (.app f a) (.app f' a)

/-- A step of a whole term. -/
inductive WRed (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | head {e e' : Expr} (h : HeadRed cfg eager env d e e') : WRed cfg eager env d e e'
  | delta {e e' : Expr} (h : unfoldDefinition env e = some e')
      (hn : reduceNat cfg (pureFns cfg eager env) env d e = .ok none) : WRed cfg eager env d e e'
  | nat {e r : Expr} (hc : whnfCore cfg eager env d e = .ok e)
      (h : reduceNat cfg (pureFns cfg eager env) env d e = .ok (some r)) : WRed cfg eager env d e r

end

/-- Any number of steps. -/
inductive WReds (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Expr → Prop
  | refl (e : Expr) : WReds cfg eager env d e e
  | step {e e' e'' : Expr} (h : WRed cfg eager env d e e') (h' : WReds cfg eager env d e' e'') :
      WReds cfg eager env d e e''

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {d : Nat}

theorem WReds.trans {e e' e'' : Expr} (h : WReds cfg eager env d e e')
    (h' : WReds cfg eager env d e' e'') : WReds cfg eager env d e e'' := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem WReds.single {e e' : Expr} (h : WRed cfg eager env d e e') : WReds cfg eager env d e e' :=
  .step h (.refl _)

theorem HeadRed.mkAppN {e e' : Expr} (h : HeadRed cfg eager env d e e') :
    ∀ args : List Expr, HeadRed cfg eager env d (mkAppN e args) (mkAppN e' args)
  | [] => h
  | a :: args => HeadRed.mkAppN (h.app a) args

private theorem ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    ((Except.ok a : CheckM α) >>= f) = f a := rfl

/-- An ι-redex is headed by a stored recursor, applied up to its major premise. -/
theorem iotaRec_redex {r : CoreFns} {e v : Expr} (h : iotaRec cfg r env d e = .ok (some v)) :
    ∃ c us cv mI rP isK rules, e.getAppFn = .const c us ∧
      env.find? c = some (.recInfo cv mI rP isK rules) ∧ e.getAppArgs.length = mI + 1 :=
  Classical.byContradiction fun hn => by
    rw [iotaRec_none fun c us cv mI rP isK rules hf hc hl =>
      hn ⟨c, us, cv, mI, rP, isK, rules, hf, hc, hl⟩] at h
    exact nomatch h

theorem iotaRec_none_of_head {r : CoreFns} {e : Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) :
    iotaRec cfg r env d e = .ok none :=
  iotaRec_none fun c us _ _ _ _ _ hf _ => absurd hf (h c us)

/-- A projection's head normalisation, by its scrutinee's `whnf`. -/
theorem whnfCore_proj (sn : Name) (i : Nat) (pe : Expr) :
    whnfCore cfg eager env d (.proj sn i pe) = whnf cfg eager env d pe >>= fun c =>
      match reduceProjCore cfg env sn i c with
      | some m => whnfCore cfg eager env d m
      | none => pure (.proj sn i pe) := by
  rw [whnfCore_unfold]; rfl

private theorem bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Backwards: good answers -/

/-- What an operation on literals reduces to answers itself, or goes on. -/
theorem WhnfLe₀.nat {e r : Expr} (hc : whnfCore cfg eager env d e = .ok e)
    (h : reduceNat cfg (pureFns cfg eager env) env d e = .ok (some r)) :
    WhnfLe₀ cfg eager env d e r := fun v hv _ => by
  rw [whnf_eq_bind, hc, ok_bind, h, ok_bind]
  show (if r.isLit = true then _ else _) = _
  split
  · rename_i hl
    cases r with
    | lit l =>
      rw [whnf_unfold] at hv; unfold whnfBody whnfStep at hv
      rw [whnfCore_def, whnfCore_unfold] at hv; exact hv
    | _ => exact absurd hl Bool.false_ne_true
  · exact hv

mutual

theorem HeadRed.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr} :
    HeadRed cfg eager env d e e' → WhnfLe cfg eager env d e e'
  | .beta ty b a => .of_core_eq (by
      rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, whnfCore_lam]; rfl)
  | .zeta ty v b => .of_core_eq (by rw [whnfCore_unfold]; rfl)
  | .iota h => by
      obtain ⟨c, us, cv, mI, rP, isK, rules, hf, hc, hl⟩ := iotaRec_redex h
      exact .of_core_eq (whnfCore_iota hf hc hl h)
  | .proj h hr => .of_core_eq (by rw [whnfCore_proj, h, ok_bind, hr])
  | .projArg sn i h => .projArg hμ hE (WRed.whnfLe hμ hE h) sn i
  | .app h a => (HeadRed.whnfLe hμ hE h).app [a]

theorem WRed.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr} :
    WRed cfg eager env d e e' → WhnfLe₀ cfg eager env d e e'
  | .head h => (HeadRed.whnfLe hμ hE h).zero
  | .delta h hn => .delta h hn
  | .nat hc h => .nat hc h

end

/-- **Backwards**: a good answer of a reduct is the term's. -/
theorem WReds.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {e e' : Expr}
    (h : WReds cfg eager env d e e') : WhnfLe₀ cfg eager env d e e' := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact (h.whnfLe hμ hE).trans ih

/-! ## The steps from a spine -/

/-- A step from a spine is one of its function, or β or ι at a longer prefix. -/
theorem HeadRed.spine_inv : ∀ {as : List Expr} {f z : Expr}, HeadRed cfg eager env d (Expr.mkAppN f as) z →
    (∃ f', HeadRed cfg eager env d f f' ∧ z = Expr.mkAppN f' as) ∨
    (∃ ty b a rest, f = .lam ty b ∧ as = a :: rest ∧ z = Expr.mkAppN (b.instantiate1 a) rest) ∨
    ∃ as₁ as₂ r, as₁ ≠ [] ∧ as = as₁ ++ as₂ ∧
      iotaRec cfg (pureFns cfg eager env) env d (Expr.mkAppN f as₁) = .ok (some r) ∧
      z = Expr.mkAppN r as₂
  | [], f, z, h => .inl ⟨z, h, rfl⟩
  | a :: as, f, z, h => by
    rcases HeadRed.spine_inv (as := as) (f := .app f a) h with ⟨g, hg, rfl⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨as₁, as₂, r, _, rfl, hr, rfl⟩
    · cases hg with
      | beta ty b => exact .inr (.inl ⟨ty, b, a, as, rfl, rfl, rfl⟩)
      | iota h => exact .inr (.inr ⟨[a], as, _, by simp, rfl, h, rfl⟩)
      | app hf => exact .inl ⟨_, hf, rfl⟩
    · exact nomatch h
    · exact .inr (.inr ⟨a :: as₁, as₂, r, by simp, rfl, hr, rfl⟩)

/-- What unfolds, and what is computed on literals, is headed by a constant. -/
theorem reduceNat_head {r : CoreFns} {e v : Expr} (h : reduceNat cfg r env d e = .ok (some v)) :
    ∃ c us, e.getAppFn = .const c us ∧ (c ∈ litOpNames ∨ c = natSuccName) := by
  by_cases hc : ∀ c us, e.getAppFn = .const c us → c ∉ litOpNames ∧ c ≠ natSuccName
  · rw [reduceNat_none_of_head hc] at h; exact nomatch h
  · simp only [Classical.not_forall] at hc
    obtain ⟨c, us, hf, hc⟩ := hc
    refine ⟨c, us, hf, ?_⟩
    by_cases hm : c ∈ litOpNames
    · exact .inl hm
    · exact .inr (Classical.byContradiction fun h => hc ⟨hm, h⟩)

/-! ## Forwards: termination -/

/-- The nested runs of `whnf` at `e` answer: at every prefix of the spine the ι step, for the whole
term the operation on literals, and at a projection a term that its scrutinee is a reduct of. -/
structure Local (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    Prop where
  iota : ∀ p as, e = Expr.mkAppN p as → ∃ o, iotaRec cfg G env d p = .ok o
  nat : ∃ o, reduceNat cfg G env d e = .ok o
  proj : ∀ sn i pe as, e = Expr.mkAppN (.proj sn i pe) as →
    ∃ pe₀ c, G.whnf d pe₀ = .ok c ∧ WReds cfg eager env d pe₀ pe

/-- **Every reduction from `e` ends**, and the nested runs answer at every term on the way. -/
inductive Stops (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) : Expr → Prop
  | intro {e : Expr} (h : Local G cfg eager env d e)
      (h' : ∀ e', WRed cfg eager env d e e' → Stops G cfg eager env d e') : Stops G cfg eager env d e

variable {G : CoreFns}

theorem Stops.here {e : Expr} (h : Stops G cfg eager env d e) : Local G cfg eager env d e := by
  cases h with | intro h _ => exact h

theorem Stops.next {e e' : Expr} (h : Stops G cfg eager env d e) (hr : WRed cfg eager env d e e') :
    Stops G cfg eager env d e' := by
  cases h with | intro _ h => exact h _ hr

theorem Stops.reds {e e' : Expr} (h : Stops G cfg eager env d e) (hr : WReds cfg eager env d e e') :
    Stops G cfg eager env d e' := by
  induction hr with
  | refl => exact h
  | step hr _ ih => exact ih (h.next hr)

/-- A spine whose head is no constant and no projection: only its own steps matter. -/
theorem Stops.of_head {f : Expr} {as : List Expr} (hc : ∀ c us, (Expr.mkAppN f as).getAppFn ≠ .const c us)
    (hp : ∀ sn i pe, (Expr.mkAppN f as).getAppFn ≠ .proj sn i pe)
    (h : ∀ z, HeadRed cfg eager env d (Expr.mkAppN f as) z → Stops G cfg eager env d z) :
    Stops G cfg eager env d (Expr.mkAppN f as) := by
  refine .intro ⟨fun p bs he => ⟨none, iotaRec_none_of_head fun c us hf => ?_⟩, ⟨none, ?_⟩,
    fun sn i pe bs he => ?_⟩ fun z hz => ?_
  · exact hc c us (by rw [he, getAppFn_mkAppN]; exact hf)
  · exact reduceNat_none_of_head fun c us hf => absurd hf (hc c us)
  · exact absurd (by rw [he, getAppFn_mkAppN]; rfl) (hp sn i pe)
  · cases hz with
    | head hz => exact h z hz
    | delta hz => obtain ⟨k, us, _, _, _, hf, _⟩ := unfoldDefinition_head hz; exact absurd hf (hc k us)
    | nat _ hz => obtain ⟨k, us, hf, _⟩ := reduceNat_head hz; exact absurd hf (hc k us)

private theorem ok_of_le {α : Type} {x y : CheckM α} (h : x ⊑ y) {v : α} (hx : x = .ok v) :
    y = .ok v := by
  cases h with
  | bot => exact nomatch hx
  | refl => exact hx

private theorem idMono : monotone (fun r : CoreFns => r) := fun _ _ h => h

private theorem iota_le {G G' : CoreFns} (hle : G ⊑ G') {e : Expr} {o : Option Expr}
    (h : iotaRec cfg G env d e = .ok o) : iotaRec cfg G' env d e = .ok o :=
  ok_of_le (iotaRec.record_monotone _ cfg _ idMono env d e _ _ hle) h

private theorem nat_le {G G' : CoreFns} (hle : G ⊑ G') {e : Expr} {o : Option Expr}
    (h : reduceNat cfg G env d e = .ok o) : reduceNat cfg G' env d e = .ok o :=
  ok_of_le (reduceNat.record_monotone _ cfg _ idMono env d e _ _ hle) h

private theorem whnf_le {G G' : CoreFns} (hle : G ⊑ G') {e v : Expr} (h : G.whnf d e = .ok v) :
    G'.whnf d e = .ok v := ok_of_le (CoreFns.monotone_whnf_app _ idMono d e _ _ hle) h

/-- **A projection stops** where its scrutinee does and what it fires with does. -/
theorem Stops.proj (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env)
    (hle : G ⊑ pureFns cfg eager env) {sn : Name} {i : Nat} {pe₀ w : Expr} {as : List Expr}
    (hw : G.whnf d pe₀ = .ok w)
    (hm : ∀ m, reduceProjCore cfg env sn i w = some m → Stops G cfg eager env d (Expr.mkAppN m as))
    {pe : Expr} (hs : Stops G cfg eager env d pe) (hr : WReds cfg eager env d pe₀ pe) :
    Stops G cfg eager env d (Expr.mkAppN (.proj sn i pe) as) := by
  induction hs with
  | @intro pe _ _ ih =>
  have hf : (Expr.mkAppN (.proj sn i pe) as).getAppFn = .proj sn i pe := by rw [getAppFn_mkAppN]; rfl
  refine .intro ⟨fun p bs he => ⟨none, iotaRec_none_of_head fun c us hp => ?_⟩, ⟨none, ?_⟩,
    fun sn' i' pe' bs he => ⟨pe₀, w, hw, ?_⟩⟩ fun z hz => ?_
  · rw [he, getAppFn_mkAppN, hp] at hf; exact nomatch hf
  · exact reduceNat_none_of_head fun c us hp => by rw [hf] at hp; exact nomatch hp
  · rw [he, getAppFn_mkAppN] at hf
    injection hf with _ _ h
    exact h ▸ hr
  · cases hz with
    | head hz =>
      rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨as₁, as₂, r, _, _, h, _⟩
      · cases hf' with
        | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
        | proj hc hp =>
          have := hr.whnfLe hμ hE _ hc (reduceProjCore_good hμ hE hp)
          rw [show whnf cfg eager env d pe₀ = .ok w from whnf_le hle hw] at this
          cases this
          exact hm _ hp
        | projArg _ _ h => exact ih _ h (hr.trans (.single h))
      · exact nomatch h
      · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
        exact nomatch h
    | delta hz => obtain ⟨k, us, _, _, _, hp, _⟩ := unfoldDefinition_head hz; rw [hf] at hp; exact nomatch hp
    | nat _ hz => obtain ⟨k, us, hp, _⟩ := reduceNat_head hz; rw [hf] at hp; exact nomatch hp

/-- `whnfCore`'s answer `v` for `e`, for the reduction: whatever the arguments, `e` applied to them
stops where `v` does. -/
structure CoreStops (G : CoreFns) (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat)
    (e v : Expr) : Prop where
  nf : HeadNF cfg G env false d v
  /-- a scrutinee it is stuck on stops -/
  scrut : ∀ sn i pe, v.getAppFn = .proj sn i pe → Stops G cfg eager env d pe
  stops : ∀ as, Stops G cfg eager env d (Expr.mkAppN v as) → Stops G cfg eager env d (Expr.mkAppN e as)

/-- **An ι-redex stops** where its reduct does. -/
theorem Stops.iota (hE : LoopEnv env) (hle : G ⊑ pureFns cfg eager env) {e r : Expr} {as : List Expr}
    (h : iotaRec cfg G env d e = .ok (some r)) (hs : Stops G cfg eager env d (Expr.mkAppN r as)) :
    Stops G cfg eager env d (Expr.mkAppN e as) := by
  obtain ⟨c, us, cv, mI, rP, isK, rules, hf, hc, hl⟩ := iotaRec_redex h
  -- at any other length the ι step does not fire
  have other : ∀ (r : CoreFns) (p : Expr), p.getAppFn = .const c us → p.getAppArgs.length ≠ mI + 1 →
      iotaRec cfg r env d p = .ok none := fun r p hp hn =>
    iotaRec_none fun c' us' cv' mI' rP' isK' rules' hf' hc' => by
      rw [hp] at hf'; injection hf' with h₁ _
      rw [← h₁, hc] at hc'; injection Option.some.inj hc' with _ h₂
      rw [← h₂]; exact hn
  have hfs : ∀ p bs, Expr.mkAppN e as = Expr.mkAppN p bs → p.getAppFn = .const c us := fun p bs he => by
    have := congrArg getAppFn he
    rw [getAppFn_mkAppN, getAppFn_mkAppN, hf] at this; exact this.symm
  -- a prefix of `e`'s length is `e`
  have hpe : ∀ p bs, Expr.mkAppN e as = Expr.mkAppN p bs → p.getAppArgs.length = mI + 1 →
      p = e ∧ bs = as := fun p bs he hp => by
    have := congrArg getAppArgs he
    rw [getAppArgs_mkAppN, getAppArgs_mkAppN] at this
    obtain ⟨h₁, h₂⟩ := List.append_inj this (by rw [hl, hp])
    refine ⟨?_, h₂.symm⟩
    rw [← mkAppN_getApp p, ← mkAppN_getApp e, h₁, hfs p bs he, hf]
  have hnat : ∀ r : CoreFns, reduceNat cfg r env d (Expr.mkAppN e as) = .ok none := fun r =>
    reduceNat_none_of_head fun c' us' hf' => by
      rw [getAppFn_mkAppN, hf] at hf'; injection hf' with h₁ _
      subst h₁
      refine ⟨fun hm => ?_, fun hs => ?_⟩
      · obtain ⟨_, _, _, h⟩ := hE.ops _ hm _ hc; exact nomatch h
      · subst hs; obtain ⟨_, _, _, _, h⟩ := hE.succ _ hc; exact nomatch h
  refine .intro ⟨fun p bs he => ?_, ⟨none, hnat G⟩, fun sn i pe bs he => ?_⟩ fun z hz => ?_
  · by_cases hp : p.getAppArgs.length = mI + 1
    · rw [(hpe p bs he hp).1]; exact ⟨_, h⟩
    · exact ⟨none, other G p (hfs p bs he) hp⟩
  · exact nomatch hfs _ bs he
  · cases hz with
    | head hz =>
      have key : ∀ {t z : Expr}, HeadRed cfg eager env d t z → ∀ bs, Expr.mkAppN e as = Expr.mkAppN t bs →
          Expr.mkAppN z bs = Expr.mkAppN r as := by
        intro t
        induction t with
        | app f a ihf _ =>
          intro z hz bs he
          cases hz with
          | beta => exact nomatch hfs _ bs he
          | iota hi =>
            by_cases hp : (Expr.app f a).getAppArgs.length = mI + 1
            · obtain ⟨h₁, h₂⟩ := hpe _ bs he hp
              rw [h₁, iota_le hle h] at hi
              cases hi; rw [h₂]
            · rw [other _ _ (hfs _ bs he) hp] at hi; exact nomatch hi
          | app hf' => exact ihf hf' (a :: bs) he
        | const n vs =>
          intro z hz bs he
          cases hz with
          | iota hi =>
            by_cases hp : (Expr.const n vs).getAppArgs.length = mI + 1
            · simp [getAppArgs] at hp
            · rw [other _ _ (hfs _ bs he) hp] at hi; exact nomatch hi
        | _ => intro z _ bs he; exact nomatch hfs _ bs he
      have := key hz [] rfl
      rw [show Expr.mkAppN z [] = z from rfl] at this
      exact this ▸ hs
    | delta hz =>
      obtain ⟨k, us', cv', v, hint, hp, hk⟩ := unfoldDefinition_head hz
      rw [getAppFn_mkAppN, hf] at hp; injection hp with h₁ _
      rw [← h₁, hc] at hk; exact nomatch hk
    | nat _ hz => rw [hnat] at hz; exact nomatch hz

/-- **Where `whnfCore`'s body answers, its term stops where the answer does**, whatever the arguments. -/
theorem coreStops_of_body (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env)
    (hle : G ⊑ pureFns cfg eager env) {G' : CoreFns} (hle' : G' ⊑ G)
    (hC : ∀ {d e v}, G'.whnfCore false d e = .ok v → CoreStops G cfg eager env d e v)
    (hW : ∀ {d e v}, G'.whnf d e = .ok v → Stops G cfg eager env d e) {e v : Expr}
    (h : whnfCoreBody cfg G' env false d e = .ok v) : CoreStops G cfg eager env d e v := by
  cases e with
  | bvar => exact nomatch h
  | app f a =>
    rw [whnfCoreBody_app] at h
    obtain ⟨f', hf, h⟩ := bind_ok h
    have hf := hC hf
    unfold appStep at h
    split at h
    · rename_i ty b _
      have hb := hC h
      refine ⟨hb.nf, hb.scrut, fun as hs => hf.stops (a :: as) ?_⟩
      refine .of_head (f := .lam ty b) (as := a :: as) (fun c us h => ?_) (fun sn i pe h => ?_) fun z hz => ?_
      · rw [getAppFn_mkAppN] at h; exact nomatch h
      · rw [getAppFn_mkAppN] at h; exact nomatch h
      · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h₁, h₂, rfl⟩ | ⟨as₁, as₂, r, _, _, h, _⟩
        · cases hf' with
          | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
        · cases h₁; cases h₂; exact hb.stops as hs
        · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
          exact nomatch h
    · rename_i hl
      obtain ⟨o, ho, h⟩ := bind_ok h
      have ho := iota_le hle' ho
      cases o with
      | some r =>
        have hr := hC h
        exact ⟨hr.nf, hr.scrut, fun as hs => hf.stops (a :: as) (.iota (e := .app f' a) hE hle ho (hr.stops as hs))⟩
      | none =>
        cases h
        exact ⟨.app hf.nf hl ho, hf.scrut, fun as hs => hf.stops (a :: as) hs⟩
  | letE ty w b =>
    have hb := hC (e := b.instantiate1 w) h
    refine ⟨hb.nf, hb.scrut, fun as hs => .of_head (fun c us h => ?_) (fun sn i pe h => ?_) fun z hz => ?_⟩
    · rw [getAppFn_mkAppN] at h; exact nomatch h
    · rw [getAppFn_mkAppN] at h; exact nomatch h
    · rcases hz.spine_inv with ⟨f', hf', rfl⟩ | ⟨_, _, _, _, h₁, _⟩ | ⟨as₁, as₂, r, _, _, h, _⟩
      · cases hf' with
        | zeta => exact hb.stops as hs
        | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h
      · exact nomatch h₁
      · rw [iotaRec_none_of_head fun c us hp => by rw [getAppFn_mkAppN] at hp; exact nomatch hp] at h
        exact nomatch h
  | proj sn i pe =>
    have h : (G'.whnf d pe >>= fun c =>
        match reduceProjCore cfg env sn i c with
        | some m => G'.whnfCore false d m
        | none => pure (.proj sn i pe)) = .ok v := h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have hs := hW hw
    have hw := whnf_le hle' hw
    cases hr : reduceProjCore cfg env sn i w with
    | some m =>
      rw [hr] at h
      have hm := hC (e := m) h
      exact ⟨hm.nf, hm.scrut, fun as h' => .proj hμ hE hle hw
        (fun m' hm' => by rw [hr] at hm'; cases hm'; exact hm.stops as h') hs (.refl _)⟩
    | none =>
      rw [hr] at h
      cases h
      exact ⟨.proj (by simpa using hw) hr, fun _ _ _ h => by cases h; exact hs, fun _ h => h⟩
  | sort => cases h; exact ⟨.sort _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | fvar => cases h; exact ⟨.fvar _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | forallE => cases h; exact ⟨.forallE _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | lam => cases h; exact ⟨.lam _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | const => cases h; exact ⟨.const _ _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩
  | lit => cases h; exact ⟨.lit _, fun _ _ _ h => by simp [getAppFn] at h, fun _ h => h⟩

/-- A head normal form takes no step at its head but in a stuck projection's scrutinee. -/
theorem HeadNF.headRed (hle : G ⊑ pureFns cfg eager env) {v z : Expr} (h : HeadNF cfg G env false d v)
    (hz : HeadRed cfg eager env d v z) : ∃ sn i pe, v.getAppFn = .proj sn i pe := by
  induction h generalizing z with
  | app hf hl hi ih =>
    cases hz with
    | beta ty b => exact absurd rfl (hl ty b)
    | iota h => rw [iota_le hle hi] at h; exact nomatch h
    | app h => exact ih h
  | @proj sn i pe => exact ⟨sn, i, pe, rfl⟩
  | const n us =>
    cases hz with
    | iota h =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := iotaRec_redex h; simp [getAppArgs] at hl
  | _ =>
    cases hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp] at h; exact nomatch h

/-- The ι step at a head normal form's prefixes. -/
theorem HeadNF.iota {v : Expr} (h : HeadNF cfg G env false d v) : ∀ p as, v = Expr.mkAppN p as →
    ∃ o, iotaRec cfg G env d p = .ok o := by
  have key : ∀ (as : List Expr) (p v : Expr), HeadNF cfg G env false d v → v = Expr.mkAppN p as →
      HeadNF cfg G env false d p := by
    intro as
    induction as with
    | nil => intro p v h he; rwa [he] at h
    | cons a as ih =>
      intro p v h he
      have := ih (.app p a) v h he
      cases this with | app hf _ _ => exact hf
  intro p as he
  cases key as p v h he with
  | app _ _ hi => exact ⟨_, hi⟩
  | const n us => exact ⟨none, iotaRec_none fun _ _ _ _ _ _ _ _ _ hl => by simp [getAppArgs] at hl⟩
  | _ => exact ⟨none, iotaRec_none_of_head fun c us hp => by simp [getAppFn] at hp⟩

/-- A term that is stuck but for a constant's unfolding or an operation on literals. -/
theorem Stops.lit (l : Literal) : Stops G cfg eager env d (.lit l) :=
  .of_head (f := .lit l) (as := []) (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) fun z hz => by
    cases hz with
    | iota h => rw [iotaRec_none_of_head fun c us hp => by simp [Expr.mkAppN, getAppFn] at hp] at h; exact nomatch h

/-- **Where `whnf`'s body answers, its term stops.** -/
theorem stops_of_body (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env)
    (hle : G ⊑ pureFns cfg eager env) {G' : CoreFns} (hle' : G' ⊑ G)
    (hC : ∀ {d e v}, G'.whnfCore false d e = .ok v → CoreStops G cfg eager env d e v)
    (hW : ∀ {d e v}, G'.whnf d e = .ok v → Stops G cfg eager env d e) {e v : Expr}
    (h : whnfBody cfg G' env d e = .ok v) : Stops G cfg eager env d e := by
  unfold whnfBody whnfStep at h
  obtain ⟨e₁, h₁, h⟩ := bind_ok h
  obtain ⟨o, h₂, h⟩ := bind_ok h
  have hc := hC h₁
  have ho := nat_le hle' h₂
  refine hc.stops [] ?_
  show Stops G cfg eager env d e₁
  by_cases hp : ∃ sn i pe, e₁.getAppFn = .proj sn i pe
  · -- a stuck projection
    obtain ⟨sn, i, pe, hf⟩ := hp
    have : HeadNF cfg G env false d e₁.getAppFn := hc.nf.head.2
    rw [hf] at this
    cases this with
    | proj hw hr =>
      rw [← mkAppN_getApp e₁, hf]
      exact .proj hμ hE hle (by simpa using hw) (fun m hm => by rw [hr] at hm; exact nomatch hm)
        (hc.scrut sn i pe hf) (.refl _)
  refine .intro ⟨hc.nf.iota, ⟨o, ho⟩, fun sn i pe as he => ?_⟩ fun z hz => ?_
  · exact absurd ⟨sn, i, pe, by rw [he, getAppFn_mkAppN]; rfl⟩ hp
  · cases hz with
    | head hz => exact absurd (hc.nf.headRed hle hz) hp
    | delta hz hn =>
      rw [nat_le hle ho] at hn
      cases hn
      dsimp only at h
      rw [hz] at h
      exact hW h
    | nat _ hn =>
      rw [nat_le hle ho] at hn
      cases hn
      dsimp only at h
      split at h
      · rename_i hl
        cases z with
        | lit l => exact .lit l
        | _ => exact absurd hl Bool.false_ne_true
      · exact hW h

end ConLeche
