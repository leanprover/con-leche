module

public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.WhnfLe
public import ConLeche.Verify.InstLift
import ConLeche.Verify.BetaSpine
import ConLeche.Verify.InstSpine
import ConLeche.Verify.InferLemmas

public section

/-!
# Reducing a term with loose bound variables: `OpenLe`

The partial evaluation of loops head-normalises the body of a rule or a definition once, over
loose bound variables, and instantiates the result at every use.  `OpenLe t q` says that this is
right: every closed instance of `t` reduces as the same instance of `q` (`WhnfLe`).  A closed term
is its own instance, so the same relation serves the loops' closed terms.

* `nv` is the variable that stands for the field of the rule for `Nat.succ`: its instances are
  fields of a prepared major premise (`SuccField`), so `Nat.succ` of it needs no `whnf`.
* `A` says to how many arguments the terms may be applied.

This file proves the relation of the loops' steps: β (`OpenLe.beta`), ζ, δ, an operation on
literals, a projection's scrutinee and its firing, and the congruences.  ι is in
`ConLeche/Verify/Cached/LoopInv.lean`, with the rules.
-/

namespace ConLeche

open Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {d : Nat}

/-- `f` is the field of a prepared major premise `Nat.succ f`: preparing it again changes nothing
(the conversion of the `whnf` answer, which refuses a literal over the limit, answers `Nat.succ f`). -/
@[expose] def SuccField (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (f : Expr) : Prop :=
  ∃ x, whnf cfg eager env d (.app (.const natSuccName []) f) = .ok x ∧
    natMajorToCtor cfg env x = .ok (.app (.const natSuccName []) f)

/-- The values that close a body whose field of the rule for `Nat.succ` is `nv`. -/
structure Closing (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (nv : Option Nat)
    (σ : List Expr) : Prop where
  closed : ClosedVals σ
  ws : ∀ v ∈ σ, WScoped d v
  nat : ∀ j f, nv = some j → σ[j]? = some f → SuccField cfg eager env d f

/-- Arguments of a closed instance: closed and well scoped. -/
@[expose] def InstArgs (d : Nat) (args : List Expr) : Prop :=
  ∀ a ∈ args, WScoped d a ∧ a.looseBVarsBounded 0 = true

/-- **Every closed instance of `t`, applied to as many arguments as `A` allows, reduces as `q`'s.** -/
structure OpenLe (cfg : CoreConfig) (eager : Bool) (env : Env) (nv : Option Nat) (A : Nat → Prop)
    (t q : Expr) : Prop where
  ws : ∀ d, WScoped d t → WScoped d q
  bd : ∀ k, t.looseBVarsBounded k = true → q.looseBVarsBounded k = true
  le : ∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
    ∀ args, InstArgs d args → A args.length →
      WhnfLe₀ cfg eager env d (mkAppN (t.instantiateLift σ) args) (mkAppN (q.instantiateLift σ) args)

/-- Any number of arguments. -/
@[expose] def AnyArgs : Nat → Prop := fun _ => True

variable {nv : Option Nat} {A B : Nat → Prop}

theorem OpenLe.refl (t : Expr) : OpenLe cfg eager env nv A t t :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ _ _ _ _ _ _ => .refl _⟩

theorem OpenLe.trans {t q r : Expr} (h₁ : OpenLe cfg eager env nv A t q)
    (h₂ : OpenLe cfg eager env nv A q r) : OpenLe cfg eager env nv A t r :=
  ⟨fun d h => h₂.ws d (h₁.ws d h), fun k h => h₂.bd k (h₁.bd k h), fun d σ hσ hw hb args hi ha =>
    (h₁.le d σ hσ hw hb args hi ha).trans (h₂.le d σ hσ (h₁.ws d hw) (h₁.bd _ hb) args hi ha)⟩

/-- `trans`, where the second step rests on what `t` says of its parts (`q` need not mention them). -/
theorem OpenLe.trans' {t q r : Expr} (h₁ : OpenLe cfg eager env nv A t q)
    (h₂ : (∀ d, WScoped d t → WScoped d r) ∧
      (∀ k, t.looseBVarsBounded k = true → r.looseBVarsBounded k = true) ∧
      (∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
        ∀ args, InstArgs d args → A args.length →
          WhnfLe₀ cfg eager env d (mkAppN (q.instantiateLift σ) args)
            (mkAppN (r.instantiateLift σ) args))) :
    OpenLe cfg eager env nv A t r :=
  ⟨h₂.1, h₂.2.1, fun d σ hσ hw hb args hi ha =>
    (h₁.le d σ hσ hw hb args hi ha).trans (h₂.2.2 d σ hσ hw hb args hi ha)⟩

theorem OpenLe.weaken {t q : Expr} (h : OpenLe cfg eager env nv A t q) (hB : ∀ n, B n → A n) :
    OpenLe cfg eager env nv B t q :=
  ⟨h.ws, h.bd, fun d σ hσ hw hb args hi ha => h.le d σ hσ hw hb args hi (hB _ ha)⟩

/-- From an equation of `whnfCore` at every instance. -/
theorem OpenLe.of_core {t q : Expr} (ws : ∀ d, WScoped d t → WScoped d q)
    (bd : ∀ k, t.looseBVarsBounded k = true → q.looseBVarsBounded k = true)
    (h : ∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
      whnfCore cfg eager env d (t.instantiateLift σ) = whnfCore cfg eager env d (q.instantiateLift σ)) :
    OpenLe cfg eager env nv A t q :=
  ⟨ws, bd, fun d σ hσ hw hb args _ _ => WhnfLe.of_core_eq (h d σ hσ hw hb) args⟩

/-- A closed term's instances are itself. -/
theorem OpenLe.closed {t q : Expr} (h : OpenLe cfg eager env nv A t q) (ht : t.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (args : List Expr) (hi : InstArgs d args) (ha : A args.length) :
    WhnfLe₀ cfg eager env d (mkAppN t args) (mkAppN q args) := by
  have := h.le d [] ⟨by simp [ClosedVals], by simp, by simp⟩ hw ht args hi ha
  rwa [instantiateLift_eq_self ht, instantiateLift_eq_self (h.bd 0 ht)] at this

/-- A relation of closed terms at every depth they are scoped at. -/
theorem OpenLe.of_closed {t q : Expr} (ht : t.looseBVarsBounded 0 = true)
    (hq : q.looseBVarsBounded 0 = true) (ws : ∀ d, WScoped d t → WScoped d q)
    (h : ∀ d, WScoped d t → ∀ args, InstArgs d args → A args.length →
      WhnfLe₀ cfg eager env d (mkAppN t args) (mkAppN q args)) :
    OpenLe cfg eager env nv A t q :=
  ⟨ws, fun _ _ => looseBVarsBounded_le hq (Nat.zero_le _), fun d σ _ hw _ args hi ha => by
    rw [instantiateLift_eq_self ht, instantiateLift_eq_self hq]; exact h d hw args hi ha⟩

/-- For a closed term the variable that is `Nat.succ`'s field does not matter. -/
theorem OpenLe.nv_closed {nv' : Option Nat} {t q : Expr} (h : OpenLe cfg eager env nv A t q)
    (ht : t.looseBVarsBounded 0 = true) : OpenLe cfg eager env nv' A t q :=
  .of_closed ht (h.bd 0 ht) h.ws fun _ hw args hi ha => h.closed ht hw args hi ha

/-- The instances of the arguments of a bounded spine are closed. -/
theorem Closing.inst_closed {σ : List Expr} (hσ : Closing cfg eager env d nv σ) {a : Expr}
    (ha : a.looseBVarsBounded σ.length = true) : (a.instantiateLift σ).looseBVarsBounded 0 = true := by
  have := looseBVarsBounded_instantiateLift hσ.closed a 0 0 (by simpa using ha)
  simpa using this

theorem Closing.inst_args {σ : List Expr} (hσ : Closing cfg eager env d nv σ) {as : List Expr}
    (hw : ∀ a ∈ as, WScoped d a) (hb : ∀ a ∈ as, a.looseBVarsBounded σ.length = true) :
    InstArgs d (as.map (instantiateLift · σ)) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact ⟨(WScoped_instantiateLift hσ.ws a 0).mpr (hw a ha), hσ.inst_closed (hb a ha)⟩

theorem InstArgs.append {as bs : List Expr} (h₁ : InstArgs d as) (h₂ : InstArgs d bs) :
    InstArgs d (as ++ bs) := fun a ha =>
  (List.mem_append.mp ha).elim (h₁ a) (h₂ a)

/-- **More arguments.** -/
theorem OpenLe.app {t q : Expr} {as : List Expr} (h : OpenLe cfg eager env nv A t q)
    (hB : ∀ n, B n → A (as.length + n)) :
    OpenLe cfg eager env nv B (mkAppN t as) (mkAppN q as) where
  ws d hw := by
    rw [WScoped_mkAppN_iff] at hw ⊢; exact ⟨h.ws d hw.1, hw.2⟩
  bd k hb := by
    rw [bounded_mkAppN_iff] at hb ⊢; exact ⟨h.bd k hb.1, hb.2⟩
  le d σ hσ hw hb args hi ha := by
    rw [WScoped_mkAppN_iff] at hw
    rw [bounded_mkAppN_iff] at hb
    have := h.le d σ hσ hw.1 hb.1 (as.map (instantiateLift · σ) ++ args)
      ((hσ.inst_args hw.2 hb.2).append hi)
      (by rw [List.length_append, List.length_map]; exact hB _ ha)
    rwa [mkAppN_append, mkAppN_append, ← instantiateLift_mkAppN, ← instantiateLift_mkAppN] at this

/-! ## β -/

/-- The term `t as` with its leading λs' variables instantiated at once, `acc` (innermost first)
being the arguments met so far: what the core's β does with a spine. -/
@[expose] def peelBeta : Expr → List Expr → List Expr → Expr
  | .lam _ b, acc, a :: as => peelBeta b (a :: acc) as
  | t, acc, as => mkAppN (t.instantiateLift acc) as

theorem peelBeta_nil (t : Expr) (acc : List Expr) :
    peelBeta t acc [] = t.instantiateLift acc := by cases t <;> rfl

theorem peelBeta_ne_lam {t : Expr} (h : ∀ ty b, t ≠ .lam ty b) (acc as : List Expr) :
    peelBeta t acc as = mkAppN (t.instantiateLift acc) as := by
  cases t <;> first | rfl | exact absurd rfl (h _ _)

theorem peelBeta_instantiateLift {σ : List Expr} (hσ : ClosedVals σ) : ∀ (as : List Expr) (t : Expr)
    (acc : List Expr), (peelBeta t acc as).instantiateLift σ =
      peelBeta t (acc.map (instantiateLift · σ) ++ σ) (as.map (instantiateLift · σ))
  | [], t, acc => by
    rw [peelBeta_nil, List.map_nil, peelBeta_nil, instantiateLift_instantiateLift hσ]
  | a :: as, t, acc => by
    by_cases hl : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      exact peelBeta_instantiateLift hσ as b (a :: acc)
    · have hl : ∀ ty b, t ≠ .lam ty b := fun ty b h => hl ⟨ty, b, h⟩
      rw [peelBeta_ne_lam hl, peelBeta_ne_lam hl, instantiateLift_mkAppN,
        instantiateLift_instantiateLift hσ]

theorem peelBeta_WScoped : ∀ {as : List Expr} {t : Expr} {acc : List Expr}, WScoped d t →
    (∀ a ∈ acc, WScoped d a) → (∀ a ∈ as, WScoped d a) → WScoped d (peelBeta t acc as)
  | [], t, acc, ht, hacc, _ => by
    rw [peelBeta_nil]; exact (WScoped_instantiateLift hacc t 0).mpr ht
  | a :: as, t, acc, ht, hacc, has => by
    by_cases hl : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      simp only [WScoped] at ht
      exact peelBeta_WScoped (as := as) ht.2 (by simp_all) (by simp_all)
    · rw [peelBeta_ne_lam (fun ty b h => hl ⟨ty, b, h⟩), WScoped_mkAppN_iff]
      exact ⟨(WScoped_instantiateLift hacc t 0).mpr ht, has⟩

theorem peelBeta_bounded {k : Nat} : ∀ {as : List Expr} {t : Expr} {acc : List Expr},
    t.looseBVarsBounded (acc.length + k) = true → (∀ a ∈ acc, a.looseBVarsBounded k = true) →
    (∀ a ∈ as, a.looseBVarsBounded k = true) → (peelBeta t acc as).looseBVarsBounded k = true
  | [], t, acc, ht, hacc, _ => by
    rw [peelBeta_nil]
    have := looseBVarsBounded_instantiateLift_open hacc t 0 (by rwa [Nat.zero_add])
    rwa [Nat.zero_add] at this
  | a :: as, t, acc, ht, hacc, has => by
    by_cases hl : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      simp only [looseBVarsBounded, Bool.and_eq_true] at ht
      exact peelBeta_bounded (as := as)
        (by rw [List.length_cons, show acc.length + 1 + k = acc.length + k + 1 by omega]; exact ht.2)
        (by simp_all) (by simp_all)
    · rw [peelBeta_ne_lam (fun ty b h => hl ⟨ty, b, h⟩), bounded_mkAppN_iff]
      have := looseBVarsBounded_instantiateLift_open hacc t 0 (by rwa [Nat.zero_add])
      exact ⟨by rwa [Nat.zero_add] at this, has⟩

/-- One β step of a closed instance. -/
theorem whnfCore_beta_inst {σ : List Expr} (hσ : ClosedVals σ) {a : Expr}
    (ha : a.looseBVarsBounded 0 = true) (ty b : Expr) (as : List Expr) :
    whnfCore cfg eager env d (mkAppN ((Expr.lam ty b).instantiateLift σ) (a :: as)) =
      whnfCore cfg eager env d (mkAppN (b.instantiateLift (a :: σ)) as) := by
  rw [Expr.mkAppN]
  refine whnfCore_mkAppN ?_ as
  have hv : ClosedVals (a :: σ) := by simp_all [ClosedVals]
  rw [instantiateLift_eq_instantiateList hσ, instantiateLift_eq_instantiateList hv, instList_lam,
    instList_cons0, whnfCore_unfold, whnfCoreBody_app, whnfCore_def, whnfCore_lam]
  rfl

theorem whnfCore_peelBeta : ∀ {as : List Expr} {t : Expr} {σ : List Expr}, ClosedVals σ →
    ClosedVals as → whnfCore cfg eager env d (mkAppN (t.instantiateLift σ) as) =
      whnfCore cfg eager env d (peelBeta t σ as)
  | [], t, σ, _, _ => by rw [peelBeta_nil]; rfl
  | a :: as, t, σ, hσ, has => by
    by_cases hl : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [whnfCore_beta_inst hσ (has a (by simp))]
      exact whnfCore_peelBeta (as := as) (by simp_all [ClosedVals]) (by simp_all [ClosedVals])
    · rw [peelBeta_ne_lam (fun ty b h => hl ⟨ty, b, h⟩)]

/-- **β**, over a whole spine. -/
theorem OpenLe.beta (t : Expr) (as : List Expr) :
    OpenLe cfg eager env nv A (mkAppN t as) (peelBeta t [] as) := by
  refine .of_core (fun d hw => ?_) (fun k hb => ?_) (fun d σ hσ hw hb => ?_)
  · rw [WScoped_mkAppN_iff] at hw; exact peelBeta_WScoped hw.1 (by simp) hw.2
  · rw [bounded_mkAppN_iff] at hb
    exact peelBeta_bounded (by simpa using hb.1) (by simp) hb.2
  · rw [bounded_mkAppN_iff] at hb
    rw [instantiateLift_mkAppN, peelBeta_instantiateLift hσ.closed, List.map_nil, List.nil_append]
    refine whnfCore_peelBeta hσ.closed fun a ha => ?_
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact hσ.inst_closed (hb.2 a' ha')

/-- **ζ**, at a closed value. -/
theorem OpenLe.zeta (ty : Expr) {v : Expr} (hv : v.looseBVarsBounded 0 = true) (b : Expr) :
    OpenLe cfg eager env nv A (.letE ty v b) (b.instantiate1 v) := by
  have hv1 : ClosedVals [v] := by simpa [ClosedVals] using hv
  have e1 : ∀ b : Expr, b.instantiate1 v = b.instantiateLift [v] := fun b => by
    rw [instantiateLift_eq_instantiateList hv1, instList_single]
  refine .of_core (fun d hw => ?_) (fun k hb => ?_) (fun d σ hσ hw hb => ?_)
  · simp only [WScoped] at hw
    rw [e1]; exact (WScoped_instantiateLift (by simpa using hw.2.1) b 0).mpr hw.2.2
  · simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    rw [e1]
    have := looseBVarsBounded_instantiateLift hv1 b k 0
      (by rw [show 0 + [v].length + k = k + 1 by simp; omega]; exact hb.2)
    rwa [Nat.zero_add] at this
  · have hcons : ClosedVals (v :: σ) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hσ.closed x hx
    rw [e1, instantiateLift_instantiateLift hσ.closed, List.map_cons, List.map_nil,
      instantiateLift_eq_self hv, List.singleton_append, whnfCore_unfold]
    simp only [instantiateLift, instantiateLift_eq_self hv]
    show whnfCore cfg eager env d _ = _
    rw [instantiateLift_eq_instantiateList hσ.closed, instantiateLift_eq_instantiateList hcons,
      instList_cons0]

/-- `t` begins with `k` λs. -/
@[expose] def HasLams : Nat → Expr → Prop
  | 0, _ => True
  | k + 1, .lam _ b => HasLams k b
  | _ + 1, _ => False

/-- β at exactly `k` λs of a closed instance. -/
theorem whnfCore_betaN : ∀ {k : Nat} {as : List Expr} {t : Expr} {σ : List Expr}, HasLams k t →
    k ≤ as.length → ClosedVals σ → ClosedVals as →
    whnfCore cfg eager env d (mkAppN (t.instantiateLift σ) as) =
      whnfCore cfg eager env d
        (mkAppN ((t.lamBody k).instantiateLift ((as.take k).reverse ++ σ)) (as.drop k))
  | 0, as, t, σ, _, _, _, _ => by
    have : t.lamBody 0 = t := by cases t <;> rfl
    simp [this]
  | k + 1, a :: as, .lam ty b, σ, h, hk, hσ, has => by
    rw [whnfCore_beta_inst hσ (has a (by simp)),
      whnfCore_betaN (k := k) (as := as) (t := b) h (by simpa using hk) (by simp_all [ClosedVals])
        (by simp_all [ClosedVals])]
    simp [Expr.lamBody]

theorem HasLams.lamBody_bounded : ∀ {k : Nat} {t : Expr} {n : Nat}, HasLams k t →
    t.looseBVarsBounded n = true → (t.lamBody k).looseBVarsBounded (n + k) = true
  | 0, t, n, _, hb => by
    have : t.lamBody 0 = t := by cases t <;> rfl
    rwa [this]
  | k + 1, .lam ty b, n, h, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have := HasLams.lamBody_bounded (k := k) (t := b) h hb.2
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

theorem HasLams.lamBody_WScoped : ∀ {k : Nat} {t : Expr}, HasLams k t → WScoped d t →
    WScoped d (t.lamBody k)
  | 0, t, _, hb => by
    have : t.lamBody 0 = t := by cases t <;> rfl
    rwa [this]
  | k + 1, .lam ty b, h, hb => by
    simp only [WScoped] at hb
    exact HasLams.lamBody_WScoped (k := k) (t := b) h hb.2

/-- **A normalised body at arguments.**  `t` begins with `k` λs, `w` is `t`'s body, normalised; `t`
at the arguments `as` reduces as `w` with the first `k` of them substituted, applied to the rest.
`hn`: where `w`'s variable `nv'` is the field of the rule for `Nat.succ`, the argument for it is
one. -/
theorem OpenLe.betaInst {nv' : Option Nat} {k : Nat} {t w : Expr} {as : List Expr}
    (hl : HasLams k t) (h : OpenLe cfg eager env nv' A (t.lamBody k) w) (hk : k ≤ as.length)
    (ht : t.looseBVarsBounded 0 = true) (hB : ∀ n, B n → A (as.length - k + n))
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d (Expr.mkAppN t as) →
      (∀ a ∈ as, a.looseBVarsBounded σ.length = true) → ∀ j a, nv' = some j →
      (as.take k).reverse[j]? = some a → SuccField cfg eager env d (a.instantiateLift σ)) :
    OpenLe cfg eager env nv B (Expr.mkAppN t as)
      (Expr.mkAppN (w.instantiateLift (as.take k).reverse) (as.drop k)) := by
  have hbb : (t.lamBody k).looseBVarsBounded k = true := by simpa using hl.lamBody_bounded ht
  refine ⟨fun d hw => ?_, fun j hb => ?_, fun d σ hσ hw hb args hi ha => ?_⟩
  · rw [WScoped_mkAppN_iff] at hw ⊢
    refine ⟨(WScoped_instantiateLift (fun v hv => ?_) w 0).mpr (h.ws d (hl.lamBody_WScoped hw.1)),
      fun a ha => hw.2 a (List.mem_of_mem_drop ha)⟩
    exact hw.2 v (List.mem_of_mem_take (List.mem_reverse.mp hv))
  · rw [bounded_mkAppN_iff] at hb ⊢
    refine ⟨?_, fun a ha => hb.2 a (List.mem_of_mem_drop ha)⟩
    have := looseBVarsBounded_instantiateLift_open (k := j) (vs := (as.take k).reverse)
      (fun v hv => hb.2 v (List.mem_of_mem_take (List.mem_reverse.mp hv))) w 0
      (looseBVarsBounded_le (h.bd k hbb) (by simp; omega))
    rwa [Nat.zero_add] at this
  · have hw' := hw
    rw [WScoped_mkAppN_iff] at hw
    rw [bounded_mkAppN_iff] at hb
    have hcl : ∀ a ∈ as, (a.instantiateLift σ).looseBVarsBounded 0 = true :=
      fun a ha => hσ.inst_closed (hb.2 a ha)
    have hasc : ClosedVals (as.map (instantiateLift · σ)) := fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hcl a ha
    -- the values that close the body
    have hρ : Closing cfg eager env d nv' ((as.map (instantiateLift · σ)).take k).reverse := by
      refine ⟨fun x hx => hasc x (List.mem_of_mem_take (List.mem_reverse.mp hx)), fun x hx => ?_,
        fun j f hj hf => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take (List.mem_reverse.mp hx))
        exact (WScoped_instantiateLift hσ.ws a 0).mpr (hw.2 a ha)
      · rw [← List.map_take, ← List.map_reverse, List.getElem?_map] at hf
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hf
        exact hn d σ hσ hw' hb.2 j a hj ha
    have hlen : ((as.map (instantiateLift · σ)).take k).reverse.length = k := by
      simp [Nat.min_eq_left hk]
    have key := h.le d _ hρ (hl.lamBody_WScoped hw.1) (by rw [hlen]; exact hbb)
      ((as.map (instantiateLift · σ)).drop k ++ args)
      (InstArgs.append (fun a ha => hσ.inst_args hw.2 hb.2 a (List.mem_of_mem_drop ha)) hi) (by
        rw [List.length_append, List.length_drop, List.length_map]; exact hB _ ha)
    rw [Expr.mkAppN_append, Expr.mkAppN_append] at key
    -- both sides are the bodies at those values
    have hL := whnfCore_betaN (cfg := cfg) (eager := eager) (env := env) (d := d) (k := k)
      (as := as.map (instantiateLift · σ)) (t := t) (σ := []) hl (by simpa using hk)
      (by simp [ClosedVals]) hasc
    rw [instantiateLift_eq_self ht, List.append_nil] at hL
    have hR : (Expr.mkAppN (w.instantiateLift (as.take k).reverse) (as.drop k)).instantiateLift σ =
        Expr.mkAppN (w.instantiateLift ((as.map (instantiateLift · σ)).take k).reverse)
          ((as.map (instantiateLift · σ)).drop k) := by
      rw [instantiateLift_mkAppN, instantiateLift_instantiateLift hσ.closed, List.map_drop,
        ← List.map_take, ← List.map_reverse]
      congr 1
      exact instantiateLift_append (looseBVarsBounded_le (h.bd k hbb) (by simp; omega))
    intro v hv hg
    rw [instantiateLift_mkAppN, instantiateLift_eq_self ht, whnf_of_core_eq (whnfCore_mkAppN hL args)]
    rw [hR] at hv
    exact key v hv hg

/-- **A stored rule.**  Where `e` reduces as the raw body at the values `vals`, applied to `rest`,
it reduces as the λ-closed normalised body `t` at `vals` and `rest`. -/
theorem OpenLe.toRule {nv' : Option Nat} {k : Nat} {e raw t : Expr} {vals rest : List Expr}
    (he : OpenLe cfg eager env nv B e (Expr.mkAppN (raw.instantiateLift vals.reverse) rest))
    (hl : HasLams k t) (h : OpenLe cfg eager env nv' A raw (t.lamBody k)) (hk : vals.length = k)
    (ht : t.looseBVarsBounded 0 = true) (htw : ∀ d, WScoped d e → WScoped d raw ∧ WScoped d t)
    (hraw : raw.looseBVarsBounded k = true) (hB : ∀ n, B n → A (rest.length + n))
    (hbd : ∀ j, e.looseBVarsBounded j = true → ∀ v ∈ vals ++ rest, v.looseBVarsBounded j = true)
    (hws : ∀ d, WScoped d e → ∀ v ∈ vals ++ rest, WScoped d v)
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d e → e.looseBVarsBounded σ.length = true →
      ∀ j a, nv' = some j → vals.reverse[j]? = some a →
      SuccField cfg eager env d (a.instantiateLift σ)) :
    OpenLe cfg eager env nv B e (Expr.mkAppN t (vals ++ rest)) := by
  refine he.trans' ⟨fun d hw => ?_, fun j hb => ?_, fun d σ hσ hw hb args hi ha => ?_⟩
  · exact WScoped_mkAppN_iff.mpr ⟨(htw d hw).2, hws d hw⟩
  · exact bounded_mkAppN_iff.mpr ⟨looseBVarsBounded_le ht (Nat.zero_le _), hbd j hb⟩
  · have hargs := hσ.inst_args (hws d hw) (hbd _ hb)
    rw [List.map_append] at hargs
    have hvals : InstArgs d (vals.map (instantiateLift · σ)) :=
      fun a ha => hargs a (List.mem_append_left _ ha)
    have hrest : InstArgs d (rest.map (instantiateLift · σ)) :=
      fun a ha => hargs a (List.mem_append_right _ ha)
    have hρ : Closing cfg eager env d nv' (vals.map (instantiateLift · σ)).reverse := by
      refine ⟨fun x hx => (hvals x (List.mem_reverse.mp hx)).2,
        fun x hx => (hvals x (List.mem_reverse.mp hx)).1, fun j f hj hf => ?_⟩
      rw [← List.map_reverse, List.getElem?_map] at hf
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact hn d σ hσ hw hb j a hj ha
    have hlen : (vals.map (instantiateLift · σ)).reverse.length = k := by simp [hk]
    have key := h.le d _ hρ (htw d hw).1 (by rw [hlen]; exact hraw)
      (rest.map (instantiateLift · σ) ++ args) (hrest.append hi)
      (by rw [List.length_append, List.length_map]; exact hB _ ha)
    have hβ := whnfCore_betaN (cfg := cfg) (eager := eager) (env := env) (d := d) (k := k)
      (as := vals.map (instantiateLift · σ) ++ rest.map (instantiateLift · σ)) (t := t) (σ := []) hl
      (by simp [hk]) (by simp [ClosedVals]) (fun a ha => (hargs a ha).2)
    have h1 : (vals.map (instantiateLift · σ)).length = k := by simp [hk]
    rw [instantiateLift_eq_self ht, List.append_nil, List.take_left' h1, List.drop_left' h1] at hβ
    have hL : (Expr.mkAppN (raw.instantiateLift vals.reverse) rest).instantiateLift σ =
        Expr.mkAppN (raw.instantiateLift (vals.map (instantiateLift · σ)).reverse)
          (rest.map (instantiateLift · σ)) := by
      rw [instantiateLift_mkAppN, instantiateLift_instantiateLift hσ.closed, ← List.map_reverse]
      congr 1
      exact instantiateLift_append (looseBVarsBounded_le hraw (by simp [hk]))
    intro v hv hg
    rw [instantiateLift_mkAppN, instantiateLift_eq_self ht, List.map_append,
      whnf_of_core_eq (whnfCore_mkAppN hβ args)] at hv
    rw [hL, ← Expr.mkAppN_append]
    rw [← Expr.mkAppN_append] at hv
    exact key v hv hg

/-- **Under a λ** that will be applied. -/
theorem OpenLe.lam (ty : Expr) {b b' : Expr} {m : Nat}
    (h : OpenLe cfg eager env (nv.map (· + 1)) (m ≤ ·) b b') :
    OpenLe cfg eager env nv (m + 1 ≤ ·) (.lam ty b) (.lam ty b') := by
  refine ⟨fun d hw => ?_, fun k hb => ?_, fun d σ hσ hw hb args hi ha => ?_⟩
  · simp only [WScoped] at hw ⊢; exact ⟨hw.1, h.ws d hw.2⟩
  · simp only [looseBVarsBounded, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, h.bd _ hb.2⟩
  · cases args with
    | nil => simp at ha
    | cons a as =>
      obtain ⟨haw, hac⟩ := hi a (by simp)
      simp only [WScoped] at hw
      simp only [looseBVarsBounded, Bool.and_eq_true] at hb
      have hρ : Closing cfg eager env d (nv.map (· + 1)) (a :: σ) := by
        refine ⟨?_, ?_, fun j f hj hf => ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hac
          · exact hσ.closed x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact haw
          · exact hσ.ws x hx
        · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hj
          exact hσ.nat i f hi (by simpa using hf)
      intro v hv hg
      rw [whnf_of_core_eq (whnfCore_beta_inst hσ.closed hac ty b as)]
      rw [whnf_of_core_eq (whnfCore_beta_inst hσ.closed hac ty b' as)] at hv
      exact h.le d _ hρ hw.2 (by simpa using hb.2) as (fun x hx => hi x (by simp [hx]))
        (by simpa using ha) v hv hg

/-! ## Spines under a substitution -/

theorem getAppFn_instantiateLift {e : Expr} {k : Name} {us : List Level} (h : e.getAppFn = .const k us)
    (σ : List Expr) (c : Nat) : (e.instantiateLift σ c).getAppFn = .const k us := by
  rw [← mkAppN_getApp e, h, instantiateLift_mkAppN, getAppFn_mkAppN]; rfl

theorem getAppArgs_instantiateLift {e : Expr} {k : Name} {us : List Level}
    (h : e.getAppFn = .const k us) (σ : List Expr) (c : Nat) :
    (e.instantiateLift σ c).getAppArgs = e.getAppArgs.map (instantiateLift · σ c) := by
  conv => lhs; rw [← mkAppN_getApp e, h, instantiateLift_mkAppN, getAppArgs_mkAppN]
  simp [instantiateLift, getAppArgs]

/-! ## δ -/

theorem unfoldDefinition_instantiateLift (henv : EnvWF env) {e e₂ : Expr}
    (h : unfoldDefinition env e = some e₂) (σ : List Expr) :
    unfoldDefinition env (e.instantiateLift σ) = some (e₂.instantiateLift σ) := by
  obtain ⟨k, us, cv, v, hint, hf, hk, rfl⟩ := unfoldDefinition_inv h
  have hl : us.length = cv.levelParams.length := by
    unfold unfoldDefinition at h
    rw [hf] at h; dsimp only at h
    rw [hk] at h; dsimp only at h
    split at h
    · assumption
    · exact nomatch h
  unfold unfoldDefinition
  rw [getAppFn_instantiateLift hf]; dsimp only
  rw [hk]; dsimp only
  rw [ite_eq_left hl, getAppArgs_instantiateLift hf, instantiateLift_mkAppN,
    instantiateLift_eq_self (unfoldDefinition_value_wf henv hk us).2]

theorem unfoldDefinition_bounded (henv : EnvWF env) {e e₂ : Expr}
    (h : unfoldDefinition env e = some e₂) {k : Nat} (hb : e.looseBVarsBounded k = true) :
    e₂.looseBVarsBounded k = true := by
  obtain ⟨c, us, cv, v, hint, hf, hk, rfl⟩ := unfoldDefinition_inv h
  rw [← mkAppN_getApp e, bounded_mkAppN_iff] at hb
  rw [bounded_mkAppN_iff]
  exact ⟨looseBVarsBounded_le (unfoldDefinition_value_wf henv hk us).2 (Nat.zero_le _), hb.2⟩

/-- **δ**, where the term is no operation on literals (`hn`: at any instance and arguments). -/
theorem OpenLe.delta (henv : EnvWF env) {e e₂ : Expr} (h : unfoldDefinition env e = some e₂)
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d e → ∀ args,
      reduceNat cfg (pureFns cfg eager env) env d (Expr.mkAppN (e.instantiateLift σ) args) = .ok none) :
    OpenLe cfg eager env nv A e e₂ :=
  ⟨fun _ => unfoldDefinition_WScoped henv h, fun _ => unfoldDefinition_bounded henv h,
    fun d σ hσ hw _ args _ _ =>
      WhnfLe.delta (unfoldDefinition_instantiateLift henv h σ) (hn d σ hσ hw) args⟩

/-! ## Operations on literals -/

/-- What an operation on literals gives. -/
@[expose] def LitOpValue (r : Expr) : Prop :=
  (∃ l, r = .lit l) ∨ r = .const boolTrueName [] ∨ r = .const boolFalseName []

/-- A literal or a truth value applied to arguments is no good answer. -/
theorem LitOpValue.not_good (hE : LoopEnv env) {r : Expr} (hr : LitOpValue r) {a : Expr}
    {as : List Expr} {v : Expr} (h : whnf cfg eager env d (Expr.mkAppN r (a :: as)) = .ok v) :
    goodAnswer env v = false := by
  have happ : appliedLit (Expr.mkAppN r (a :: as)) = true := by
    unfold appliedLit
    rw [getAppArgs_mkAppN, getAppFn_mkAppN]
    rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> simp [getAppFn, getAppArgs]
  have hself : whnf cfg eager env d (Expr.mkAppN r (a :: as)) = .ok (Expr.mkAppN r (a :: as)) := by
    have hb : ∀ c ∈ [boolTrueName, boolFalseName], r = .const c [] →
        whnf cfg eager env d (Expr.mkAppN r (a :: as)) = .ok (Expr.mkAppN r (a :: as)) := by
      rintro c hc rfl
      have hf : (Expr.mkAppN (.const c []) (a :: as)).getAppFn = .const c [] := by
        rw [getAppFn_mkAppN]; rfl
      have hne : c ∉ litOpNames ∧ c ≠ natSuccName := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide
      rw [whnf_eq_bind, whnfCore_const hf (fun _ _ _ _ _ hk => by
        obtain ⟨_, _, _, _, h, _⟩ := hE.bools c hc _ hk; exact nomatch h)]
      show reduceNat cfg _ env d _ >>= _ = _
      rw [reduceNat_none_of_head (fun c' us' hf' => by
        rw [hf] at hf'; injection hf' with h₁ _; exact h₁ ▸ hne)]
      have hu : unfoldDefinition env (Expr.mkAppN (.const c []) (a :: as)) = none := by
        unfold unfoldDefinition
        rw [hf]; dsimp only
        split
        · rename_i hk
          obtain ⟨_, _, _, _, h, _⟩ := hE.bools c hc _ hk; exact nomatch h
        · rfl
      show (match unfoldDefinition env _ with | some e₂ => _ | none => _) = _
      rw [hu]; rfl
    rcases hr with ⟨l, rfl⟩ | rfl | rfl
    · have hcore := whnfCore_spine (cfg := cfg) (eager := eager) (env := env) (d := d) (c := false)
        (v := .lit l) (by rw [whnfCore_unfold]; rfl) (fun _ _ h => nomatch h) (a :: as)
        (fun bs _ _ => iotaRec_none fun c' us' _ _ _ _ _ hf _ => by
          rw [getAppFn_mkAppN] at hf; exact nomatch hf)
      rw [whnf_eq_bind, hcore]
      show reduceNat cfg _ env d _ >>= _ = _
      rw [reduceNat_none_of_head (fun c' us' hf' => by
        rw [getAppFn_mkAppN] at hf'; exact nomatch hf')]
      have hu : unfoldDefinition env (Expr.mkAppN (.lit l) (a :: as)) = none := by
        unfold unfoldDefinition; rw [getAppFn_mkAppN]; rfl
      show (match unfoldDefinition env _ with | some e₂ => _ | none => _) = _
      rw [hu]; rfl
    · exact hb _ (by simp) rfl
    · exact hb _ (by simp) rfl
  rw [hself] at h
  obtain rfl := Except.ok.inj h
  simp [goodAnswer, happ]

/-- What `reduceNat` answers. -/
theorem reduceNat_value {r : CoreFns} {e v : Expr} (h : reduceNat cfg r env d e = .ok (some v)) :
    LitOpValue v := by
  rcases reduceNat_inv_bool h with ⟨n, rfl⟩ | ⟨b, rfl, hb⟩
  · exact .inl ⟨_, rfl⟩
  · rcases hb with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- **An operation on literals**, or `Nat.succ` on one, that has a value at every instance. -/
theorem OpenLe.litOp (hE : LoopEnv env) {e r : Expr} {c : Name} {us : List Level}
    (hf : e.getAppFn = .const c us) (hc : c ∈ litOpNames ∨ c = natSuccName) (hr : LitOpValue r)
    (h : ∀ d σ, Closing cfg eager env d nv σ → WScoped d e → e.looseBVarsBounded σ.length = true →
      reduceNat cfg (pureFns cfg eager env) env d (e.instantiateLift σ) = .ok (some r)) :
    OpenLe cfg eager env nv A e r := by
  have hrs : ∀ σ, r.instantiateLift σ = r := fun σ => by rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> rfl
  refine ⟨fun d _ => ?_, fun k _ => ?_, fun d σ hσ hw hb args _ _ v hv hg => ?_⟩
  · rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> simp [WScoped]
  · rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> rfl
  · rw [hrs] at hv
    cases args with
    | cons a as => exact absurd hg (by rw [hr.not_good hE hv]; exact Bool.false_ne_true)
    | nil =>
      have hk : ∀ cv mI rP isK rules, env.find? c ≠ some (.recInfo cv mI rP isK rules) := by
        intro cv mI rP isK rules hk
        rcases hc with hc | rfl
        · obtain ⟨_, _, _, h⟩ := hE.ops c hc _ hk; exact nomatch h
        · obtain ⟨_, _, _, _, h⟩ := hE.succ _ hk; exact nomatch h
      show whnf cfg eager env d (e.instantiateLift σ) = .ok v
      rw [whnf_eq_bind, whnfCore_const (getAppFn_instantiateLift hf σ 0) hk]
      show reduceNat cfg _ env d _ >>= _ = _
      rw [h d σ hσ hw hb]
      show (if r.isLit then pure r else whnf cfg eager env d r) = _
      split
      · rename_i hl
        rcases hr with ⟨l, rfl⟩ | rfl | rfl
        · have : whnf cfg eager env d (.lit l) = .ok (.lit l) := by
            rw [whnf_eq_bind, whnfCore_unfold]; rfl
          rw [show Expr.mkAppN (.lit l) [] = .lit l from rfl, this] at hv
          exact hv
        · exact nomatch hl
        · exact nomatch hl
      · exact hv

/-! ## Projection -/

/-- **A projection's scrutinee.** -/
theorem OpenLe.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : OpenLe cfg eager env nv (· = 0) t q) (sn : Name) (i : Nat) :
    OpenLe cfg eager env nv A (.proj sn i t) (.proj sn i q) :=
  ⟨fun d hw => by simp only [WScoped] at hw ⊢; exact h.ws d hw,
    fun k hb => by simp only [looseBVarsBounded] at hb ⊢; exact h.bd k hb,
    fun d σ hσ hw hb args _ _ => by
      simp only [WScoped] at hw
      simp only [looseBVarsBounded] at hb
      exact WhnfLe.projArg hμ hE (h.le d σ hσ hw hb [] (by simp [InstArgs]) rfl) sn i args⟩

theorem isNatSuccApp_instantiateLift {e : Expr} {k : Name} {us : List Level}
    (h : e.getAppFn = .const k us) (σ : List Expr) :
    (e.instantiateLift σ).isNatSuccApp = e.isNatSuccApp := by
  unfold isNatSuccApp
  cases e with
  | app f a =>
    cases f with
    | bvar | lam | forallE | letE | proj | sort | lit | fvar => exact nomatch h
    | const c us =>
      cases us <;> simp only [instantiateLift]
    | app f b => simp only [instantiateLift]
  | bvar => exact nomatch h
  | _ => rfl

theorem isCtorApp_instantiateLift {e : Expr} (h : isCtorApp env e = true) (σ : List Expr) :
    isCtorApp env (e.instantiateLift σ) = true := by
  unfold isCtorApp at h ⊢
  split at h
  · rename_i c us hf
    rw [getAppFn_instantiateLift hf]; exact h
  · exact nomatch h

/-- **A projection fires** on a constructor application (no `Nat.succ x`, which can be the literal
`x + 1`) or a literal. -/
theorem OpenLe.projFire (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {sn : Name} {i : Nat}
    {c m : Expr} (h : reduceProjCore cfg env sn i c = some m) (hs : c.isNatSuccApp = false) :
    OpenLe cfg eager env nv A (.proj sn i c) m := by
  -- what is left to show at an instance
  have fire : ∀ {σ : List Expr} {d : Nat},
      whnf cfg eager env d (c.instantiateLift σ) = .ok (c.instantiateLift σ) →
      reduceProjCore cfg env sn i (c.instantiateLift σ) = some (m.instantiateLift σ) →
      whnfCore cfg eager env d ((Expr.proj sn i c).instantiateLift σ) =
        whnfCore cfg eager env d (m.instantiateLift σ) := by
    intro σ d hw hr
    rw [show (Expr.proj sn i c).instantiateLift σ = .proj sn i (c.instantiateLift σ) from rfl,
      whnfCore_unfold]
    show whnf cfg eager env d _ >>= _ = _
    rw [hw]
    show (match reduceProjCore cfg env sn i _ with | some m' => _ | none => _) = _
    rw [hr]; rfl
  rcases reduceProjCore_inv h with hl | ⟨us, entry, hf, hp, hi, hlen, hus, hm, hcert⟩
  · -- a literal
    have hm := litProj?_closed hl
    refine .of_core (fun d _ => WScoped.of_not_hasFvar hm.1) (fun k _ => hm.2.1 k)
      (fun d σ _ _ _ => fire ?_ ?_)
    · rcases litProj?_inv hl with ⟨s, rfl, -⟩ | ⟨b, rfl, -⟩ <;>
        exact (by rw [whnf_eq_bind, whnfCore_unfold] : whnf cfg eager env d (.lit _) = _)
    · rw [instantiateLift_eq_self (hm.2.1 0)]
      rcases litProj?_inv hl with ⟨s, rfl, -⟩ | ⟨b, rfl, -⟩ <;> exact h
  · -- a constructor application
    have hctor : isCtorApp env c = true := by
      rw [projCertAt, ite_eq_left hμ, projCert] at hcert
      unfold isCtorApp
      rw [hf]; dsimp only
      split at hcert
      · rename_i hk; rw [hk]
      · exact nomatch hcert
    have hmem : m ∈ c.getAppArgs := by rw [hm]; exact getD_mem (by omega)
    refine .of_core (fun d hw => ?_) (fun k hb => ?_) (fun d σ _ _ _ => fire ?_ ?_)
    · simp only [WScoped] at hw; exact hw.getAppArgs m hmem
    · simp only [looseBVarsBounded] at hb
      rw [← mkAppN_getApp c, bounded_mkAppN_iff] at hb; exact hb.2 m hmem
    · exact whnf_ctor hE (isCtorApp_instantiateLift hctor σ)
        (by rw [isNatSuccApp_instantiateLift hf]; exact hs)
    · have hf' := getAppFn_instantiateLift hf σ 0
      have hl' : litProj? env sn i (c.instantiateLift σ) = none := by
        cases hx : c.instantiateLift σ <;> first | rfl | (rw [hx] at hf'; exact nomatch hf')
      unfold reduceProjCore
      rw [hl']; dsimp only
      rw [hp]; dsimp only
      rw [hf']; dsimp only
      have hargs := getAppArgs_instantiateLift hf σ 0
      have hcert' : projCertAt env cfg.mode.verifiedChecks entry.ctor (c.instantiateLift σ).getAppArgs
          = true := by
        rw [projCertAt, ite_eq_left hμ, projCert] at hcert ⊢
        split at hcert
        · rw [teleArityOk, hargs, List.length_map]; exact hcert
        · exact nomatch hcert
      rw [ite_eq_left ⟨rfl, hi, by rw [hargs, List.length_map]; exact hlen, hus⟩, ite_eq_left hcert',
        hargs, hm]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show entry.numParams + i < c.getAppArgs.length by omega)]
      rfl

end ConLeche
