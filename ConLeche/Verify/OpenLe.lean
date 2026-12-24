module

public import ConLeche.Verify.WhnfLe
public import ConLeche.Verify.InstLift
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

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}

/-- `f` is the field of a prepared major premise `Nat.succ f`: preparing it again changes nothing. -/
@[expose] def SuccField (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (f : Expr) : Prop :=
  ∃ x, whnf mode eager env d (.app (.const natSuccName []) f) = .ok x ∧
    litToCtorIfNat env x = .app (.const natSuccName []) f

/-- The values that close a body whose field of the rule for `Nat.succ` is `nv`. -/
structure Closing (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (nv : Option Nat)
    (σ : List Expr) : Prop where
  closed : ClosedVals σ
  ws : ∀ v ∈ σ, WScoped d v
  nat : ∀ j f, nv = some j → σ[j]? = some f → SuccField mode eager env d f

/-- **Every closed instance of `t`, applied to as many arguments as `A` allows, reduces as `q`'s.** -/
structure OpenLe (mode : CheckMode) (eager : Bool) (env : Env) (nv : Option Nat) (A : Nat → Prop)
    (t q : Expr) : Prop where
  ws : ∀ d, WScoped d t → WScoped d q
  bd : ∀ k, t.looseBVarsBounded k = true → q.looseBVarsBounded k = true
  le : ∀ d σ, Closing mode eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
    ∀ args, A args.length →
      WhnfLe₀ mode eager env d (mkAppN (t.instantiateLift σ) args) (mkAppN (q.instantiateLift σ) args)

/-- Any number of arguments. -/
@[expose] def AnyArgs : Nat → Prop := fun _ => True

variable {nv : Option Nat} {A B : Nat → Prop}

theorem OpenLe.refl (t : Expr) : OpenLe mode eager env nv A t t :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ _ _ _ _ _ => .refl _⟩

theorem OpenLe.trans {t q r : Expr} (h₁ : OpenLe mode eager env nv A t q)
    (h₂ : OpenLe mode eager env nv A q r) : OpenLe mode eager env nv A t r :=
  ⟨fun d h => h₂.ws d (h₁.ws d h), fun k h => h₂.bd k (h₁.bd k h), fun d σ hσ hw hb args ha =>
    (h₁.le d σ hσ hw hb args ha).trans (h₂.le d σ hσ (h₁.ws d hw) (h₁.bd _ hb) args ha)⟩

theorem OpenLe.weaken {t q : Expr} (h : OpenLe mode eager env nv A t q) (hB : ∀ n, B n → A n) :
    OpenLe mode eager env nv B t q :=
  ⟨h.ws, h.bd, fun d σ hσ hw hb args ha => h.le d σ hσ hw hb args (hB _ ha)⟩

/-- From an equation of `whnfCore` at every instance. -/
theorem OpenLe.of_core {t q : Expr} (ws : ∀ d, WScoped d t → WScoped d q)
    (bd : ∀ k, t.looseBVarsBounded k = true → q.looseBVarsBounded k = true)
    (h : ∀ d σ, Closing mode eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
      whnfCore mode eager env d (t.instantiateLift σ) = whnfCore mode eager env d (q.instantiateLift σ)) :
    OpenLe mode eager env nv A t q :=
  ⟨ws, bd, fun d σ hσ hw hb args _ => WhnfLe.of_core_eq (h d σ hσ hw hb) args⟩

/-- A closed term's instances are itself. -/
theorem OpenLe.closed {t q : Expr} (h : OpenLe mode eager env nv A t q) (ht : t.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (args : List Expr) (ha : A args.length) :
    WhnfLe₀ mode eager env d (mkAppN t args) (mkAppN q args) := by
  have := h.le d [] ⟨by simp [ClosedVals], by simp, by simp⟩ hw ht args ha
  rwa [instantiateLift_eq_self ht, instantiateLift_eq_self (h.bd 0 ht)] at this

/-- A relation of closed terms at every depth they are scoped at. -/
theorem OpenLe.of_closed {t q : Expr} (ht : t.looseBVarsBounded 0 = true)
    (hq : q.looseBVarsBounded 0 = true) (ws : ∀ d, WScoped d t → WScoped d q)
    (h : ∀ d, WScoped d t → ∀ args, A args.length →
      WhnfLe₀ mode eager env d (mkAppN t args) (mkAppN q args)) :
    OpenLe mode eager env nv A t q :=
  ⟨ws, fun _ _ => looseBVarsBounded_le hq (Nat.zero_le _), fun d σ _ hw _ args ha => by
    rw [instantiateLift_eq_self ht, instantiateLift_eq_self hq]; exact h d hw args ha⟩

/-- **More arguments.** -/
theorem OpenLe.app {t q : Expr} {as : List Expr} (h : OpenLe mode eager env nv A t q)
    (hB : ∀ n, B n → A (as.length + n)) :
    OpenLe mode eager env nv B (mkAppN t as) (mkAppN q as) where
  ws d hw := by
    rw [WScoped_mkAppN_iff] at hw ⊢; exact ⟨h.ws d hw.1, hw.2⟩
  bd k hb := by
    rw [looseBVarsBounded_mkAppN] at hb ⊢; exact ⟨h.bd k hb.1, hb.2⟩
  le d σ hσ hw hb args ha := by
    rw [WScoped_mkAppN_iff] at hw
    rw [looseBVarsBounded_mkAppN] at hb
    have := h.le d σ hσ hw.1 hb.1 (as.map (instantiateLift · σ) ++ args)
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
    · rw [peelBeta_ne_lam (fun ty b h => hl ⟨ty, b, h⟩), looseBVarsBounded_mkAppN]
      have := looseBVarsBounded_instantiateLift_open hacc t 0 (by rwa [Nat.zero_add])
      exact ⟨by rwa [Nat.zero_add] at this, has⟩

/-- One β step of a closed instance. -/
theorem whnfCore_beta_inst {σ : List Expr} (hσ : ClosedVals σ) {a : Expr}
    (ha : a.looseBVarsBounded 0 = true) (ty b : Expr) (as : List Expr) :
    whnfCore mode eager env d (mkAppN ((Expr.lam ty b).instantiateLift σ) (a :: as)) =
      whnfCore mode eager env d (mkAppN (b.instantiateLift (a :: σ)) as) := by
  rw [Expr.mkAppN]
  refine whnfCore_mkAppN ?_ as
  have hv : ClosedVals (a :: σ) := by simp_all [ClosedVals]
  rw [instantiateLift_eq_instantiateList hσ, instantiateLift_eq_instantiateList hv, instList_lam,
    instList_cons0, whnfCore_unfold, whnfCoreBody_app, whnfCore_def, whnfCore_lam]
  rfl

theorem whnfCore_peelBeta : ∀ {as : List Expr} {t : Expr} {σ : List Expr}, ClosedVals σ →
    ClosedVals as → whnfCore mode eager env d (mkAppN (t.instantiateLift σ) as) =
      whnfCore mode eager env d (peelBeta t σ as)
  | [], t, σ, _, _ => by rw [peelBeta_nil]; rfl
  | a :: as, t, σ, hσ, has => by
    by_cases hl : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [whnfCore_beta_inst hσ (has a (by simp))]
      exact whnfCore_peelBeta (as := as) (by simp_all [ClosedVals]) (by simp_all [ClosedVals])
    · rw [peelBeta_ne_lam (fun ty b h => hl ⟨ty, b, h⟩)]

/-- The instances of the arguments of a bounded spine are closed. -/
theorem Closing.inst_closed {σ : List Expr} (hσ : Closing mode eager env d nv σ) {a : Expr}
    (ha : a.looseBVarsBounded σ.length = true) : (a.instantiateLift σ).looseBVarsBounded 0 = true := by
  have := looseBVarsBounded_instantiateLift hσ.closed a 0 0 (by simpa using ha)
  simpa using this

/-- **β**, over a whole spine. -/
theorem OpenLe.beta (t : Expr) (as : List Expr) :
    OpenLe mode eager env nv A (mkAppN t as) (peelBeta t [] as) := by
  refine .of_core (fun d hw => ?_) (fun k hb => ?_) (fun d σ hσ hw hb => ?_)
  · rw [WScoped_mkAppN_iff] at hw; exact peelBeta_WScoped hw.1 (by simp) hw.2
  · rw [looseBVarsBounded_mkAppN] at hb
    exact peelBeta_bounded (by simpa using hb.1) (by simp) hb.2
  · rw [looseBVarsBounded_mkAppN] at hb
    rw [instantiateLift_mkAppN, peelBeta_instantiateLift hσ.closed, List.map_nil, List.nil_append]
    refine whnfCore_peelBeta hσ.closed fun a ha => ?_
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact hσ.inst_closed (hb.2 a' ha')

/-- **ζ**, at a closed value. -/
theorem OpenLe.zeta (ty : Expr) {v : Expr} (hv : v.looseBVarsBounded 0 = true) (b : Expr) :
    OpenLe mode eager env nv A (.letE ty v b) (b.instantiate1 v) := by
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
    show whnfCore mode eager env d _ = _
    rw [instantiateLift_eq_instantiateList hσ.closed, instantiateLift_eq_instantiateList hcons,
      instList_cons0]

end ConLeche
