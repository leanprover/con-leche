module

public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.HeadRed
public import ConLeche.Verify.InstLift
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstSpine

public section

/-!
# Reducing a term with loose bound variables: `OpenLe`

The partial evaluation of loops head-normalises the body of a rule or a definition once, over
loose bound variables, and instantiates the result at every use.  `OpenLe t q` says that this is
right: every closed instance of `t` reduces as the same instance of `q` (`Reach`).  So `t`'s instances
have `q`'s good answers (`OpenLe.whnfLe`), and `q`'s stop where `t`'s do.  A closed term is its own
instance, so the same relation serves the loops' closed terms.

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

/-- Every closed instance of `t`, applied to as many arguments as `A` allows, is related by `R` to
`q`'s. -/
structure OpenRel (R : Nat → Expr → Expr → Prop) (cfg : CoreConfig) (eager : Bool) (env : Env)
    (nv : Option Nat) (A : Nat → Prop) (t q : Expr) : Prop where
  ws : ∀ d, WScoped d t → WScoped d q
  bd : ∀ k, t.looseBVarsBounded k = true → q.looseBVarsBounded k = true
  le : ∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
    ∀ args, InstArgs d args → A args.length →
      R d (mkAppN (t.instantiateLift σ) args) (mkAppN (q.instantiateLift σ) args)

/-- **Every closed instance of `t`, applied to as many arguments as `A` allows, reduces as `q`'s.** -/
abbrev OpenLe (cfg : CoreConfig) (eager : Bool) (env : Env) : Option Nat → (Nat → Prop) → Expr → Expr → Prop :=
  OpenRel (Reach cfg eager env) cfg eager env

/-- As `OpenLe`, with a step on the way that is no β. -/
abbrev OpenStep (cfg : CoreConfig) (eager : Bool) (env : Env) : Option Nat → (Nat → Prop) → Expr → Expr → Prop :=
  OpenRel (Strict cfg eager env) cfg eager env

/-- As `OpenLe`, with a step on the way. -/
abbrev OpenProg (cfg : CoreConfig) (eager : Bool) (env : Env) : Option Nat → (Nat → Prop) → Expr → Expr → Prop :=
  OpenRel (Prog cfg eager env) cfg eager env

/-- As `OpenLe`, up to β steps from `q`: what is stored under λs. -/
abbrev OpenMeets (cfg : CoreConfig) (eager : Bool) (env : Env) : Option Nat → (Nat → Prop) → Expr → Expr → Prop :=
  OpenRel (Meets cfg eager env) cfg eager env

/-- Any number of arguments. -/
@[expose] def AnyArgs : Nat → Prop := fun _ => True

variable {nv : Option Nat} {A B : Nat → Prop}

theorem OpenRel.mono {R R' : Nat → Expr → Expr → Prop} {nv : Option Nat} {A : Nat → Prop} {t q : Expr}
    (h : OpenRel R cfg eager env nv A t q) (hR : ∀ d t q, R d t q → R' d t q) :
    OpenRel R' cfg eager env nv A t q :=
  ⟨h.ws, h.bd, fun d σ hσ hw hb args hi ha => hR _ _ _ (h.le d σ hσ hw hb args hi ha)⟩

theorem OpenStep.prog {t q : Expr} (h : OpenStep cfg eager env nv A t q) : OpenProg cfg eager env nv A t q :=
  h.mono fun _ _ _ => .inl

theorem OpenProg.toLe {t q : Expr} (h : OpenProg cfg eager env nv A t q) : OpenLe cfg eager env nv A t q :=
  h.mono fun _ _ _ => .inr

theorem OpenStep.toLe {t q : Expr} (h : OpenStep cfg eager env nv A t q) : OpenLe cfg eager env nv A t q :=
  h.prog.toLe

theorem OpenLe.meets {t q : Expr} (h : OpenLe cfg eager env nv A t q) : OpenMeets cfg eager env nv A t q :=
  h.mono fun _ _ _ => Reach.meets

theorem OpenMeets.trans {t q r : Expr} (h₁ : OpenMeets cfg eager env nv A t q)
    (h₂ : OpenMeets cfg eager env nv A q r) : OpenMeets cfg eager env nv A t r :=
  ⟨fun d h => h₂.ws d (h₁.ws d h), fun k h => h₂.bd k (h₁.bd k h), fun d σ hσ hw hb args hi ha =>
    (h₁.le d σ hσ hw hb args hi ha).trans (h₂.le d σ hσ (h₁.ws d hw) (h₁.bd _ hb) args hi ha)⟩

theorem OpenLe.refl (t : Expr) : OpenLe cfg eager env nv A t t :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ _ _ _ _ _ _ => .refl _⟩

theorem OpenLe.trans {t q r : Expr} (h₁ : OpenLe cfg eager env nv A t q)
    (h₂ : OpenLe cfg eager env nv A q r) : OpenLe cfg eager env nv A t r :=
  ⟨fun d h => h₂.ws d (h₁.ws d h), fun k h => h₂.bd k (h₁.bd k h), fun d σ hσ hw hb args hi ha =>
    (h₁.le d σ hσ hw hb args hi ha).trans (h₂.le d σ hσ (h₁.ws d hw) (h₁.bd _ hb) args hi ha)⟩

theorem OpenLe.trans_prog {t q r : Expr} (h₁ : OpenLe cfg eager env nv A t q)
    (h₂ : OpenProg cfg eager env nv A q r) : OpenProg cfg eager env nv A t r :=
  ⟨fun d h => h₂.ws d (h₁.ws d h), fun k h => h₂.bd k (h₁.bd k h), fun d σ hσ hw hb args hi ha =>
    (h₁.le d σ hσ hw hb args hi ha).prog (h₂.le d σ hσ (h₁.ws d hw) (h₁.bd _ hb) args hi ha)⟩

/-- `trans`, where the second step rests on what `t` says of its parts (`q` need not mention them). -/
theorem OpenStep.trans' {t q r : Expr} (h₁ : OpenStep cfg eager env nv A t q)
    (h₂ : (∀ d, WScoped d t → WScoped d r) ∧
      (∀ k, t.looseBVarsBounded k = true → r.looseBVarsBounded k = true) ∧
      (∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
        ∀ args, InstArgs d args → A args.length →
          Meets cfg eager env d (mkAppN (q.instantiateLift σ) args)
            (mkAppN (r.instantiateLift σ) args))) :
    OpenStep cfg eager env nv A t r :=
  ⟨h₂.1, h₂.2.1, fun d σ hσ hw hb args hi ha =>
    (h₁.le d σ hσ hw hb args hi ha).meets (h₂.2.2 d σ hσ hw hb args hi ha)⟩

theorem OpenStep.trans_meets {t q r : Expr} (h₁ : OpenStep cfg eager env nv A t q)
    (h₂ : OpenMeets cfg eager env nv A q r) : OpenStep cfg eager env nv A t r :=
  h₁.trans' ⟨fun d h => h₂.ws d (h₁.ws d h), fun k h => h₂.bd k (h₁.bd k h),
    fun d σ hσ hw hb => h₂.le d σ hσ (h₁.ws d hw) (h₁.bd _ hb)⟩

theorem OpenRel.weaken {R : Nat → Expr → Expr → Prop} {t q : Expr} (h : OpenRel R cfg eager env nv A t q)
    (hB : ∀ n, B n → A n) :
    OpenRel R cfg eager env nv B t q :=
  ⟨h.ws, h.bd, fun d σ hσ hw hb args hi ha => h.le d σ hσ hw hb args hi (hB _ ha)⟩

/-- From a step at the head of every instance. -/
theorem OpenStep.of_head {t q : Expr} (ws : ∀ d, WScoped d t → WScoped d q)
    (bd : ∀ k, t.looseBVarsBounded k = true → q.looseBVarsBounded k = true)
    (h : ∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
      HeadRed cfg eager env d (t.instantiateLift σ) (q.instantiateLift σ)) :
    OpenStep cfg eager env nv A t q :=
  ⟨ws, bd, fun d σ hσ hw hb args _ _ => (.single (.head ((h d σ hσ hw hb).mkAppN args)))⟩

/-- **A good answer of `q`'s instances is `t`'s.** -/
theorem OpenLe.whnfLe (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : OpenLe cfg eager env nv A t q) {σ : List Expr} (hσ : Closing cfg eager env d nv σ)
    (hw : WScoped d t) (hb : t.looseBVarsBounded σ.length = true) {args : List Expr}
    (hi : InstArgs d args) (ha : A args.length) :
    WhnfLe₀ cfg eager env d (mkAppN (t.instantiateLift σ) args) (mkAppN (q.instantiateLift σ) args) :=
  (h.le d σ hσ hw hb args hi ha).whnfLe hμ hE

/-- A closed term's instances are itself. -/
theorem OpenRel.closed {R : Nat → Expr → Expr → Prop} {t q : Expr} (h : OpenRel R cfg eager env nv A t q) (ht : t.looseBVarsBounded 0 = true)
    (hw : WScoped d t) (args : List Expr) (hi : InstArgs d args) (ha : A args.length) :
    R d (mkAppN t args) (mkAppN q args) := by
  have := h.le d [] ⟨by simp [ClosedVals], by simp, by simp⟩ hw ht args hi ha
  rwa [instantiateLift_eq_self ht, instantiateLift_eq_self (h.bd 0 ht)] at this

/-- A relation of closed terms at every depth they are scoped at. -/
theorem OpenRel.of_closed {R : Nat → Expr → Expr → Prop} {t q : Expr} (ht : t.looseBVarsBounded 0 = true)
    (hq : q.looseBVarsBounded 0 = true) (ws : ∀ d, WScoped d t → WScoped d q)
    (h : ∀ d, WScoped d t → ∀ args, InstArgs d args → A args.length →
      R d (mkAppN t args) (mkAppN q args)) :
    OpenRel R cfg eager env nv A t q :=
  ⟨ws, fun _ _ => looseBVarsBounded_le hq (Nat.zero_le _), fun d σ _ hw _ args hi ha => by
    rw [instantiateLift_eq_self ht, instantiateLift_eq_self hq]; exact h d hw args hi ha⟩

/-- For a closed term the variable that is `Nat.succ`'s field does not matter. -/
theorem OpenRel.nv_closed {R : Nat → Expr → Expr → Prop} {nv' : Option Nat} {t q : Expr} (h : OpenRel R cfg eager env nv A t q)
    (ht : t.looseBVarsBounded 0 = true) : OpenRel R cfg eager env nv' A t q :=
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

/-- One more value: that of a λ's variable. -/
theorem Closing.cons {σ : List Expr} (hσ : Closing cfg eager env d nv σ) {a : Expr} (haw : WScoped d a)
    (hac : a.looseBVarsBounded 0 = true) : Closing cfg eager env d (nv.map (· + 1)) (a :: σ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun j f hj hf => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hac
    · exact hσ.closed x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact haw
    · exact hσ.ws x hx
  · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact hσ.nat i f hi (by simpa using hf)

theorem InstArgs.append {as bs : List Expr} (h₁ : InstArgs d as) (h₂ : InstArgs d bs) :
    InstArgs d (as ++ bs) := fun a ha =>
  (List.mem_append.mp ha).elim (h₁ a) (h₂ a)

/-- **More arguments.** -/
theorem OpenRel.app {R : Nat → Expr → Expr → Prop} {t q : Expr} {as : List Expr} (h : OpenRel R cfg eager env nv A t q)
    (hB : ∀ n, B n → A (as.length + n)) :
    OpenRel R cfg eager env nv B (mkAppN t as) (mkAppN q as) where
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
theorem adm_beta_inst {σ : List Expr} (hσ : ClosedVals σ) {a : Expr}
    (ha : a.looseBVarsBounded 0 = true) (ty b : Expr) (as : List Expr) :
    Adm cfg eager env d (mkAppN ((Expr.lam ty b).instantiateLift σ) (a :: as))
      (mkAppN (b.instantiateLift (a :: σ)) as) := by
  have hv : ClosedVals (a :: σ) := by simp_all [ClosedVals]
  rw [Expr.mkAppN, instantiateLift_eq_instantiateList hσ, instantiateLift_eq_instantiateList hv,
    instList_lam, instList_cons0]
  exact (Adm.beta _ _ _).mkAppN as

theorem adms_peelBeta : ∀ {as : List Expr} {t : Expr} {σ : List Expr}, ClosedVals σ →
    ClosedVals as → Adms cfg eager env d (mkAppN (t.instantiateLift σ) as) (peelBeta t σ as)
  | [], t, σ, _, _ => by rw [peelBeta_nil]; exact .refl _
  | a :: as, t, σ, hσ, has => by
    by_cases hl : ∃ ty b, t = .lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      exact .step (adm_beta_inst hσ (has a (by simp)) ty b as)
        (adms_peelBeta (as := as) (by simp_all [ClosedVals]) (by simp_all [ClosedVals]))
    · rw [peelBeta_ne_lam (fun ty b h => hl ⟨ty, b, h⟩)]; exact .refl _

/-- **β**, over a whole spine. -/
theorem OpenLe.beta (t : Expr) (as : List Expr) :
    OpenLe cfg eager env nv A (mkAppN t as) (peelBeta t [] as) := by
  refine ⟨fun d hw => ?_, fun k hb => ?_, fun d σ hσ hw hb args _ _ => ?_⟩
  · rw [WScoped_mkAppN_iff] at hw; exact peelBeta_WScoped hw.1 (by simp) hw.2
  · rw [bounded_mkAppN_iff] at hb
    exact peelBeta_bounded (by simpa using hb.1) (by simp) hb.2
  · rw [bounded_mkAppN_iff] at hb
    rw [instantiateLift_mkAppN, peelBeta_instantiateLift hσ.closed, List.map_nil, List.nil_append]
    refine .of_reds (((adms_peelBeta hσ.closed fun a ha => ?_).mkAppN args).reds)
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact hσ.inst_closed (hb.2 a' ha')

/-- With a λ and an argument, that is progress. -/
theorem OpenProg.beta (ty b a : Expr) (as : List Expr) :
    OpenProg cfg eager env nv A (mkAppN (.lam ty b) (a :: as)) (peelBeta (.lam ty b) [] (a :: as)) := by
  refine ⟨(OpenLe.beta (nv := nv) (A := A) (cfg := cfg) (eager := eager) (env := env) _ _).ws,
    (OpenLe.beta (nv := nv) (A := A) (cfg := cfg) (eager := eager) (env := env) _ _).bd,
    fun d σ hσ hw hb args _ _ => ?_⟩
  rw [bounded_mkAppN_iff] at hb
  have hcl : ClosedVals ((a :: as).map (instantiateLift · σ)) := fun x hx => by
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hx
    exact hσ.inst_closed (hb.2 a' ha')
  rw [instantiateLift_mkAppN, peelBeta_instantiateLift hσ.closed, List.map_nil, List.nil_append]
  refine .inr ⟨_, (adm_beta_inst hσ.closed (hcl _ (List.mem_cons_self ..)) ty b _).mkAppN args, ?_⟩
  exact (adms_peelBeta (as := as.map (instantiateLift · σ)) (t := b) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hcl _ (List.mem_cons_self ..)
    · exact hσ.closed x hx) fun x hx => hcl x (List.mem_cons_of_mem _ hx)).mkAppN args

/-- **ζ**, at a value that may have loose bound variables. -/
theorem OpenStep.zeta (ty v b : Expr) :
    OpenStep cfg eager env nv A (.letE ty v b) (b.instantiateLift [v]) := by
  refine .of_head (fun d hw => ?_) (fun k hb => ?_) (fun d σ hσ hw hb => ?_)
  · simp only [WScoped] at hw
    exact (WScoped_instantiateLift (by simpa using hw.2.1) b 0).mpr hw.2.2
  · simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    rw [← peelBeta_nil]
    exact peelBeta_bounded (as := []) (by simpa [Nat.add_comm] using hb.2) (by simpa using hb.1.2) (by simp)
  · simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have hcons : ClosedVals (v.instantiateLift σ :: σ) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hσ.inst_closed hb.1.2
      · exact hσ.closed x hx
    rw [instantiateLift_instantiateLift hσ.closed, List.map_cons, List.map_nil,
      List.singleton_append, instantiateLift_eq_instantiateList hcons, instList_cons0]
    simp only [instantiateLift]
    rw [← instantiateLift_eq_instantiateList hσ.closed]
    exact .zeta _ _ _

/-- `t` begins with `k` λs. -/
@[expose] def HasLams : Nat → Expr → Prop
  | 0, _ => True
  | k + 1, .lam _ b => HasLams k b
  | _ + 1, _ => False

/-- β at exactly `k` λs of a closed instance. -/
theorem adms_betaN : ∀ {k : Nat} {as : List Expr} {t : Expr} {σ : List Expr}, HasLams k t →
    k ≤ as.length → ClosedVals σ → ClosedVals as →
    Adms cfg eager env d (mkAppN (t.instantiateLift σ) as)
      (mkAppN ((t.lamBody k).instantiateLift ((as.take k).reverse ++ σ)) (as.drop k))
  | 0, as, t, σ, _, _, _, _ => by
    have : t.lamBody 0 = t := by cases t <;> rfl
    simpa [this] using Adms.refl _
  | k + 1, a :: as, .lam ty b, σ, h, hk, hσ, has => by
    refine .step (adm_beta_inst hσ (has a (by simp)) ty b as) ?_
    have := adms_betaN (k := k) (as := as) (t := b) (σ := a :: σ) h (by simpa using hk) (by simp_all [ClosedVals]) (by simp_all [ClosedVals])
    simpa [Expr.lamBody] using this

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
theorem OpenMeets.betaInst {nv' : Option Nat} {k : Nat} {t w : Expr} {as : List Expr}
    (hl : HasLams k t) (h : OpenMeets cfg eager env nv' A (t.lamBody k) w) (hk : k ≤ as.length)
    (ht : t.looseBVarsBounded 0 = true) (hB : ∀ n, B n → A (as.length - k + n))
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d (Expr.mkAppN t as) →
      (∀ a ∈ as, a.looseBVarsBounded σ.length = true) → ∀ j a, nv' = some j →
      (as.take k).reverse[j]? = some a → SuccField cfg eager env d (a.instantiateLift σ)) :
    OpenMeets cfg eager env nv B (Expr.mkAppN t as)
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
    have hL := adms_betaN (cfg := cfg) (eager := eager) (env := env) (d := d) (k := k)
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
    rw [instantiateLift_mkAppN, instantiateLift_eq_self ht, hR]
    exact Meets.trans ⟨_, (hL.mkAppN args).reds, .refl _⟩ key

/-- **A stored rule.**  Where `e` reduces as the raw body at the values `vals`, applied to `rest`,
it reduces as the λ-closed normalised body `t` at `vals` and `rest`. -/
theorem OpenStep.toRule {nv' : Option Nat} {k : Nat} {e raw t : Expr} {vals rest : List Expr}
    (he : OpenStep cfg eager env nv B e (Expr.mkAppN (raw.instantiateLift vals.reverse) rest))
    (hl : HasLams k t) (h : OpenMeets cfg eager env nv' A raw (t.lamBody k)) (hk : vals.length = k)
    (ht : t.looseBVarsBounded 0 = true) (htw : ∀ d, WScoped d e → WScoped d raw ∧ WScoped d t)
    (hraw : raw.looseBVarsBounded k = true) (hB : ∀ n, B n → A (rest.length + n))
    (hbd : ∀ j, e.looseBVarsBounded j = true → ∀ v ∈ vals ++ rest, v.looseBVarsBounded j = true)
    (hws : ∀ d, WScoped d e → ∀ v ∈ vals ++ rest, WScoped d v)
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d e → e.looseBVarsBounded σ.length = true →
      ∀ j a, nv' = some j → vals.reverse[j]? = some a →
      SuccField cfg eager env d (a.instantiateLift σ)) :
    OpenStep cfg eager env nv B e (Expr.mkAppN t (vals ++ rest)) := by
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
    have hβ := adms_betaN (cfg := cfg) (eager := eager) (env := env) (d := d) (k := k)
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
    rw [hL, instantiateLift_mkAppN, instantiateLift_eq_self ht, List.map_append, ← Expr.mkAppN_append]
    refine key.expand ?_
    have := hβ.mkAppN args
    rwa [← Expr.mkAppN_append (as := rest.map (instantiateLift · σ))] at this

/-- **Under a λ** that will be applied. -/
theorem OpenMeets.lam (ty : Expr) {b b' : Expr} {m : Nat}
    (h : OpenMeets cfg eager env (nv.map (· + 1)) (m ≤ ·) b b') :
    OpenMeets cfg eager env nv (m + 1 ≤ ·) (.lam ty b) (.lam ty b') := by
  refine ⟨fun d hw => ?_, fun k hb => ?_, fun d σ hσ hw hb args hi ha => ?_⟩
  · simp only [WScoped] at hw ⊢; exact ⟨hw.1, h.ws d hw.2⟩
  · simp only [looseBVarsBounded, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, h.bd _ hb.2⟩
  · cases args with
    | nil => simp at ha
    | cons a as =>
      obtain ⟨haw, hac⟩ := hi a (by simp)
      simp only [WScoped] at hw
      simp only [looseBVarsBounded, Bool.and_eq_true] at hb
      have hρ := hσ.cons haw hac
      exact Meets.trans ⟨_, .step (.inl (adm_beta_inst hσ.closed hac ty b as)) (.refl _), .refl _⟩
        ((h.le d _ hρ hw.2 (by simpa using hb.2) as (fun x hx => hi x (by simp [hx]))
          (by simpa using ha)).expand (.step (adm_beta_inst hσ.closed hac ty b' as) (.refl _)))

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
theorem OpenStep.delta (henv : EnvWF env) {e e₂ : Expr} (h : unfoldDefinition env e = some e₂)
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d e → ∀ args,
      reduceNat cfg (pureFns cfg eager env) env d (Expr.mkAppN (e.instantiateLift σ) args) = .ok none) :
    OpenStep cfg eager env nv A e e₂ :=
  ⟨fun _ => unfoldDefinition_WScoped henv h, fun _ => unfoldDefinition_bounded henv h,
    fun d σ hσ hw _ args _ _ => (.single
      (.delta (unfoldDefinition_mkAppN (unfoldDefinition_instantiateLift henv h σ) args)
        (hn d σ hσ hw args)))⟩

/-! ## Operations on literals -/

/-- What an operation on literals gives. -/
@[expose] def LitOpValue (r : Expr) : Prop :=
  (∃ l, r = .lit l) ∨ r = .const boolTrueName [] ∨ r = .const boolFalseName []

/-- What `reduceNat` answers. -/
theorem reduceNat_value {r : CoreFns} {e v : Expr} (h : reduceNat cfg r env d e = .ok (some v)) :
    LitOpValue v := by
  rcases reduceNat_inv_bool h with ⟨n, rfl⟩ | ⟨b, rfl, hb⟩
  · exact .inl ⟨_, rfl⟩
  · rcases hb with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- **An operation on literals**, or `Nat.succ` on one, that has a value at every instance. -/
theorem OpenStep.litOp (hE : LoopEnv env) {e r : Expr} {c : Name} {us : List Level}
    (hf : e.getAppFn = .const c us) (hc : c ∈ litOpNames ∨ c = natSuccName) (hr : LitOpValue r)
    (h : ∀ d σ, Closing cfg eager env d nv σ → WScoped d e → e.looseBVarsBounded σ.length = true →
      reduceNat cfg (pureFns cfg eager env) env d (e.instantiateLift σ) = .ok (some r)) :
    OpenStep cfg eager env nv (· = 0) e r := by
  have hrs : ∀ σ, r.instantiateLift σ = r := fun σ => by rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> rfl
  refine ⟨fun d _ => ?_, fun k _ => ?_, fun d σ hσ hw hb args _ ha => ?_⟩
  · rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> simp [WScoped]
  · rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> rfl
  · obtain rfl := List.eq_nil_of_length_eq_zero ha
    have hk : ∀ cv mI rP isK rules, env.find? c ≠ some (.recInfo cv mI rP isK rules) := by
      intro cv mI rP isK rules hk
      rcases hc with hc | rfl
      · obtain ⟨_, _, _, h⟩ := hE.ops c hc _ hk; exact nomatch h
      · obtain ⟨_, _, _, _, h⟩ := hE.succ _ hk; exact nomatch h
    rw [hrs]
    exact (.single (.nat (whnfCore_const (getAppFn_instantiateLift hf σ 0) hk) (h d σ hσ hw hb)))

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
      exact (InPlace.proj hμ hE sn i args).reach (h.le d σ hσ hw hb [] (by simp [InstArgs]) rfl)⟩

theorem OpenStep.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : OpenStep cfg eager env nv (· = 0) t q) (sn : Name) (i : Nat) :
    OpenStep cfg eager env nv A (.proj sn i t) (.proj sn i q) :=
  ⟨fun d hw => by simp only [WScoped] at hw ⊢; exact h.ws d hw,
    fun k hb => by simp only [looseBVarsBounded] at hb ⊢; exact h.bd k hb,
    fun d σ hσ hw hb args _ _ => by
      simp only [WScoped] at hw
      simp only [looseBVarsBounded] at hb
      exact (InPlace.proj hμ hE sn i args).strict (h.le d σ hσ hw hb [] (by simp [InstArgs]) rfl)⟩

theorem OpenMeets.projArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {t q : Expr}
    (h : OpenMeets cfg eager env nv (· = 0) t q) (sn : Name) (i : Nat) :
    OpenMeets cfg eager env nv A (.proj sn i t) (.proj sn i q) :=
  ⟨fun d hw => by simp only [WScoped] at hw ⊢; exact h.ws d hw,
    fun k hb => by simp only [looseBVarsBounded] at hb ⊢; exact h.bd k hb,
    fun d σ hσ hw hb args _ _ => by
      simp only [WScoped] at hw
      simp only [looseBVarsBounded] at hb
      exact (InPlace.proj hμ hE sn i args).meets (h.le d σ hσ hw hb [] (by simp [InstArgs]) rfl)⟩

theorem MajorAt.instantiateLift {f : Expr} (hf : MajorAt env f) (σ : List Expr) :
    MajorAt env (f.instantiateLift σ) := by
  obtain ⟨c, us, cv, mI, rP, rules, hfn, hc, hl, h⟩ := hf
  exact ⟨c, us, cv, mI, rP, rules, getAppFn_instantiateLift hfn σ 0, hc, by
    rw [getAppArgs_instantiateLift hfn, List.length_map, hl], h⟩

/-- **A major premise.** -/
theorem OpenLe.majorArg (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {f t q : Expr}
    (hf : MajorAt env f) (h : OpenLe cfg eager env nv (· = 0) t q) :
    OpenLe cfg eager env nv A (.app f t) (.app f q) :=
  ⟨fun d hw => by simp only [WScoped] at hw ⊢; exact ⟨hw.1, h.ws d hw.2⟩,
    fun k hb => by
      simp only [looseBVarsBounded, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, h.bd k hb.2⟩,
    fun d σ hσ hw hb args _ _ => by
      simp only [WScoped] at hw
      simp only [looseBVarsBounded, Bool.and_eq_true] at hb
      exact (InPlace.major hμ hE (hf.instantiateLift σ) args).reach
        (h.le d σ hσ hw.2 hb.2 [] (by simp [InstArgs]) rfl)⟩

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
theorem OpenStep.projFire (hμ : cfg.mode.verifiedChecks = true) (hE : LoopEnv env) {sn : Name} {i : Nat}
    {c m : Expr} (h : reduceProjCore cfg env sn i c = some m) (hs : c.isNatSuccApp = false) :
    OpenStep cfg eager env nv A (.proj sn i c) m := by
  -- what is left to show at an instance
  have fire : ∀ {σ : List Expr} {d : Nat},
      whnf cfg eager env d (c.instantiateLift σ) = .ok (c.instantiateLift σ) →
      reduceProjCore cfg env sn i (c.instantiateLift σ) = some (m.instantiateLift σ) →
      HeadRed cfg eager env d ((Expr.proj sn i c).instantiateLift σ) (m.instantiateLift σ) :=
    fun hw hr => .proj hw hr
  rcases reduceProjCore_inv h with hl | ⟨us, entry, hf, hp, hi, hlen, hus, hm, hcert⟩
  · -- a literal
    have hm := litProj?_closed hl
    refine .of_head (fun d _ => WScoped.of_not_hasFvar hm.1) (fun k _ => hm.2.1 k)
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
    refine .of_head (fun d hw => ?_) (fun k hb => ?_) (fun d σ _ _ _ => fire ?_ ?_)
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
