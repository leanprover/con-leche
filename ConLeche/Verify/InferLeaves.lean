module

public import ConLeche.Verify.KnotPres
public import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Leaves
import ConLeche.Verify.Subst
import ConLeche.Verify.Abstract

import ConLeche.Verify.IotaReduct
public section

/-!
# Leaf-closure and loose-bvar preservation for `whnf` and `inferTypeCore`

Reduction and inference only ever *copy* material from the input (delta
unfoldings are closed), so their outputs' free-variable leaves are a
subset of the input's — which transports every leaf-closure condition
(`LeavesBounded`, `LeafCond`) for free.  Loose-bvar bounds
are threaded via `LeavesBounded` (the `fvar` rule jumps into the
annotation).
-/

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

open Expr in
/-- `instPisAt` residual leaves come from the telescope or the
arguments (task #175 wiring W2c: the tower-entry residual's leaves). -/
theorem instPisAt_fvarLeaves :
    ∀ (args : List Expr) (ty : Expr) {doms : List Expr} {res : Expr},
      Expr.instPisAt args ty = some (doms, res) →
      ∀ l, l ∈ res.fvarLeaves →
        l ∈ ty.fvarLeaves ∨ ∃ a ∈ args, l ∈ a.fvarLeaves
  | [], ty, doms, res, h, l, hl => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl hl
  | a :: as, ty, doms, res, h, l, hl => by
    cases ty with
    | forallE dom body =>
      simp only [Expr.instPisAt] at h
      revert h
      cases hrec : Expr.instPisAt as (body.instantiate1 a) with
      | none => intro h; exact nomatch h
      | some p =>
        obtain ⟨ds, rest⟩ := p
        intro h
        simp only [Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases instPisAt_fvarLeaves as _ hrec l hl with hty | ⟨a', ha', hla⟩
        · rcases fvarLeaves_instantiate1 body 0 hty with hb | hb
          · refine Or.inl ?_
            simp only [Expr.fvarLeaves, List.mem_append]
            exact Or.inr hb
          · exact Or.inr ⟨a, List.mem_cons_self, hb⟩
        · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', hla⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _
    | letE _ _ _ | lit _ | proj _ _ _ => exact nomatch h

open Expr in
/-- Peeling a `∀`-telescope along scoped arguments preserves
well-scopedness. -/

theorem piResidual_WScoped {d : Nat} :
    ∀ {as : List Expr} {t res : Expr}, piResidual t as = some res →
      WScoped d t → (∀ x ∈ as, WScoped d x) → WScoped d res
  | [], t, res, h, hw, _ => by
    simp only [piResidual, Option.some.injEq] at h
    exact h ▸ hw
  | a :: as, t, res, h, hw, has => by
    match t, h with
    | .forallE ty body, h =>
      have hw' : WScoped d ty ∧ WScoped d body := by
        simpa only [WScoped] using hw
      have h' : piResidual (body.instantiate1 a) as = some res := h
      exact piResidual_WScoped h'
        (WScoped.instantiate1_gen (has a (List.mem_cons_self ..)) 0 hw'.2)
        (fun x hx => has x (List.mem_cons_of_mem _ hx))

open Expr

/-- Every leaf annotation is bvar-closed. -/
@[expose] def Expr.LeavesBounded (e : Expr) : Prop :=
  ∀ l ∈ e.fvarLeaves, Expr.looseBVarsBounded 0 l.2 = true

/-- The per-index leaf condition backing `fvarConsistent`. -/
@[expose] def Expr.LeafCond (d : Nat) (ty : Expr) (e : Expr) : Prop :=
  ∀ l ∈ e.fvarLeaves, l.1 = d → l.2 = ty

theorem Expr.fvarConsistent_of_leafCond {d : Nat} {ty : Expr} :
    ∀ (e : Expr), Expr.LeafCond d ty e → fvarConsistent d ty e := by
  intro e
  induction e with
  | fvar idx ty' ih =>
    intro hc
    simp only [fvarConsistent]
    intro hd
    exact hc (idx, ty') (by simp [fvarLeaves]) hd
  | app f a ihf iha =>
    intro hc
    exact ⟨ihf (fun l hl => hc l (by simp [fvarLeaves, hl])),
      iha (fun l hl => hc l (by simp [fvarLeaves, hl]))⟩
  | lam ty' body ihty ihbody =>
    intro hc
    exact ⟨ihty (fun l hl => hc l (by simp [fvarLeaves, hl])),
      ihbody (fun l hl => hc l (by simp [fvarLeaves, hl]))⟩
  | forallE ty' body ihty ihbody =>
    intro hc
    exact ⟨ihty (fun l hl => hc l (by simp [fvarLeaves, hl])),
      ihbody (fun l hl => hc l (by simp [fvarLeaves, hl]))⟩
  | letE ty' val body ihty ihval ihbody =>
    intro hc
    exact ⟨ihty (fun l hl => hc l (by simp [fvarLeaves, hl])),
      ihval (fun l hl => hc l (by simp [fvarLeaves, hl])),
      ihbody (fun l hl => hc l (by simp [fvarLeaves, hl]))⟩
  | proj s i e ih =>
    intro hc
    exact ih (fun l hl => hc l (by simp [fvarLeaves, hl]))
  | _ => intro _; simp [fvarConsistent]

/-- Abstraction removes exactly the index-`d` leaves (for scoped terms). -/
theorem Expr.fvarLeaves_abstract1_ne {D : Nat} :
    ∀ (e : Expr) (k : Nat), WScoped (D + 1) e →
      ∀ l ∈ (e.abstract1 D k).fvarLeaves, l ∈ e.fvarLeaves ∧ l.1 ≠ D := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro k hw l hl
    simp only [WScoped] at hw
    simp only [abstract1] at hl
    split at hl
    · simp [fvarLeaves] at hl
    · next hne =>
      simp only [fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨by simp [fvarLeaves], hne⟩
      · obtain ⟨hlt, -⟩ := WScoped_leaves ty hw.2 l hl
        exact ⟨by simp [fvarLeaves, hl], by omega⟩
  | app f a ihf iha =>
    intro k hw l hl
    simp only [WScoped] at hw
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · obtain ⟨h1, h2⟩ := ihf k hw.1 l hl
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := iha k hw.2 l hl
      exact ⟨Or.inr h1, h2⟩
  | lam ty body ihty ihbody =>
    intro k hw l hl
    simp only [WScoped] at hw
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · obtain ⟨h1, h2⟩ := ihty k hw.1 l hl
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := ihbody (k + 1) hw.2 l hl
      exact ⟨Or.inr h1, h2⟩
  | forallE ty body ihty ihbody =>
    intro k hw l hl
    simp only [WScoped] at hw
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · obtain ⟨h1, h2⟩ := ihty k hw.1 l hl
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := ihbody (k + 1) hw.2 l hl
      exact ⟨Or.inr h1, h2⟩
  | letE ty val body ihty ihval ihbody =>
    intro k hw l hl
    simp only [WScoped] at hw
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with (hl | hl) | hl
    · obtain ⟨h1, h2⟩ := ihty k hw.1 l hl
      exact ⟨Or.inl (Or.inl h1), h2⟩
    · obtain ⟨h1, h2⟩ := ihval k hw.2.1 l hl
      exact ⟨Or.inl (Or.inr h1), h2⟩
    · obtain ⟨h1, h2⟩ := ihbody (k + 1) hw.2.2 l hl
      exact ⟨Or.inr h1, h2⟩
  | proj s i e ih =>
    intro k hw l hl
    simp only [WScoped] at hw
    simp only [abstract1, fvarLeaves] at hl ⊢
    exact ih k hw l hl
  | bvar i => intro k _ l hl; simp [abstract1, fvarLeaves] at hl
  | sort u => intro k _ l hl; simp [abstract1, fvarLeaves] at hl
  | const n us => intro k _ l hl; simp [abstract1, fvarLeaves] at hl
  | lit ll => intro k _ l hl; simp [abstract1, fvarLeaves] at hl

theorem Expr.LeavesBounded.of_not_hasFvar {e : Expr} (h : e.hasFvar = false) :
    Expr.LeavesBounded e := by
  intro l hl
  rw [fvarLeaves_eq_nil_of_not_hasFvar h] at hl
  cases hl

theorem fvarLeaves_getAppArgs :
    ∀ {e x : Expr}, x ∈ e.getAppArgs → ∀ l ∈ x.fvarLeaves, l ∈ e.fvarLeaves := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro x hx l hl
    simp only [getAppArgs, List.mem_append, List.mem_singleton] at hx
    simp only [fvarLeaves, List.mem_append]
    rcases hx with hx | rfl
    · exact Or.inl (ihf hx l hl)
    · exact Or.inr hl
  | _ => intro x hx; simp [getAppArgs] at hx

theorem looseBVarsBounded_mkAppN {k : Nat} : ∀ {xs : List Expr} {f : Expr},
    f.looseBVarsBounded k = true → (∀ x ∈ xs, x.looseBVarsBounded k = true) →
    (Expr.mkAppN f xs).looseBVarsBounded k = true := by
  intro xs
  induction xs with
  | nil => intro f hf _; exact hf
  | cons x xs ih =>
    intro f hf hxs
    simp only [Expr.mkAppN]
    refine ih ?_ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hf, hxs x List.mem_cons_self⟩

theorem fvarLeaves_mkAppN : ∀ {xs : List Expr} {f : Expr}
    {l : Nat × Expr},
    l ∈ (Expr.mkAppN f xs).fvarLeaves →
    l ∈ f.fvarLeaves ∨ ∃ x, x ∈ xs ∧ l ∈ x.fvarLeaves := by
  intro xs
  induction xs with
  | nil => intro f l hl; exact Or.inl hl
  | cons x xs ih =>
    intro f l hl
    simp only [Expr.mkAppN] at hl
    rcases ih hl with hl' | ⟨y, hy, hly⟩
    · simp only [fvarLeaves, List.mem_append] at hl'
      rcases hl' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self, h⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hly⟩

/-! ## Preservation through `whnf` -/

/-- The constructor form of a literal has no leaves. -/
theorem natLitToConstructor_fvarLeaves (n : Nat) :
    (natLitToConstructor n).fvarLeaves = [] := by
  cases n <;> simp [natLitToConstructor, Expr.fvarLeaves]

/-- The constructor form of a literal has no loose bvars. -/
theorem natLitToConstructor_looseBVars (n : Nat) {k : Nat} :
    (natLitToConstructor n).looseBVarsBounded k = true := by
  cases n <;> simp [natLitToConstructor, Expr.looseBVarsBounded]

/-- The literal-major conversion only shrinks the leaf closure. -/
theorem litToCtorIfNat_fvarLeaves {env : Env} {e : Expr} :
    ∀ l ∈ (litToCtorIfNat env e).fvarLeaves, l ∈ e.fvarLeaves := by
  intro l hl
  match e, hl with
  | .lit (.natVal n), hl =>
    rw [litToCtorIfNat] at hl
    split at hl
    · rw [natLitToConstructor_fvarLeaves] at hl
      cases hl
    · exact hl
  | .lit (.strVal _), hl | .lit (.byteArrayVal _), hl => exact hl
  | .bvar _, hl | .fvar _ _, hl | .sort _, hl | .const _ _, hl
  | .app _ _, hl | .lam _ _, hl | .forallE _ _, hl
  | .letE _ _ _, hl | .proj _ _ _, hl => exact hl

/-- The literal-major conversion preserves the bvar bound. -/
theorem litToCtorIfNat_looseBVars {env : Env} {e : Expr} {k : Nat}
    (hb : e.looseBVarsBounded k = true) :
    (litToCtorIfNat env e).looseBVarsBounded k = true := by
  match e with
  | .lit (.natVal n) =>
    rw [litToCtorIfNat]
    split
    · exact natLitToConstructor_looseBVars n
    · exact hb
  | .lit (.strVal _) | .lit (.byteArrayVal _) => exact hb
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ =>
    exact hb

/-- Unfolding a definition at the head only shrinks the leaf
closure. -/
theorem unfoldDefinition_fvarLeaves {env : Env} (henv : EnvWF env)
    {e e₂ : Expr} (h : unfoldDefinition env e = some e₂) :
    ∀ l ∈ e₂.fvarLeaves, l ∈ e.fvarLeaves := by
  obtain ⟨_, us, _, _, _, -, hf, rfl⟩ := unfoldDefinition_inv h
  intro l hl
  rcases fvarLeaves_mkAppN hl with hl' | ⟨x, hx, hlx⟩
  · rw [fvarLeaves_eq_nil_of_not_hasFvar (unfoldDefinition_value_wf henv hf us).1] at hl'
    cases hl'
  · exact fvarLeaves_getAppArgs hx l hlx

/-- Unfolding a definition at the head preserves the bvar bound. -/
theorem unfoldDefinition_looseBVars {env : Env} (henv : EnvWF env)
    {e e₂ : Expr} (h : unfoldDefinition env e = some e₂)
    (hb : e.looseBVarsBounded 0 = true) :
    e₂.looseBVarsBounded 0 = true := by
  obtain ⟨_, us, _, _, _, -, hf, rfl⟩ := unfoldDefinition_inv h
  exact looseBVarsBounded_mkAppN (unfoldDefinition_value_wf henv hf us).2
    (looseBVarsBounded_getAppArgs hb)

/-! ## The families' closure obligations

Scoping, the leaf closure and the bvar bound are each closed under the
operations of the knot (`ConLeche/Verify/KnotPres.lean`); the knot-level
preservation theorems below are `knot_keeps_whnf`/`knot_keeps` at them. -/

section Families

variable {env : Env} {ι : Type}

/-- A stored rule's right-hand side is fvar-free and bvar-closed. -/
theorem recRule_rhs_wf (henv : EnvWF env) {c : Name} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hfc : env.find? c = some (.recInfo cv mI rP isK rules)) (hrl : rl ∈ rules) :
    rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧ rP ≤ mI := by
  obtain ⟨-, -, -, -, -, hrules⟩ := henv.consts _ (Env.find?_mem hfc)
  obtain ⟨hf, -, -, hb, -⟩ := hrules cv mI rP isK rules rfl rl hrl
  exact ⟨hf, hb, (henv.rules _ (Env.find?_mem hfc) cv mI rP isK rules rfl rl hrl).1⟩

/-- A stored constant's instantiated type is fvar-free and bvar-closed. -/
theorem constType_wf (henv : EnvWF env) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) (us : List Level) :
    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us).hasFvar
      = false ∧
    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
      us).looseBVarsBounded 0 = true := by
  obtain ⟨htc, -, -, htb, -⟩ := henv.consts _ (Env.find?_mem hf)
  rw [hasFvar_instantiateLevelParams, looseBVarsBounded_instantiateLevelParams]
  exact ⟨htc, htb⟩

/-- Abstraction only drops leaves. -/
theorem Expr.fvarLeaves_abstract1_sub {D : Nat} {l : Nat × Expr} :
    ∀ (e : Expr) (k : Nat), l ∈ (e.abstract1 D k).fvarLeaves → l ∈ e.fvarLeaves := by
  intro e
  induction e with
  | fvar idx ty => intro k hl; simp only [abstract1] at hl; split at hl <;> simp_all [fvarLeaves]
  | app _ _ ihf iha =>
    intro k hl
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    exact hl.imp (ihf k) (iha k)
  | lam _ _ iht ihb | forallE _ _ iht ihb =>
    intro k hl
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    exact hl.imp (iht k) (ihb (k + 1))
  | letE _ _ _ iht ihv ihb =>
    intro k hl
    simp only [abstract1, fvarLeaves, List.mem_append] at hl ⊢
    exact hl.imp (Or.imp (iht k) (ihv k)) (ihb (k + 1))
  | proj _ _ _ ih => intro k hl; simp only [abstract1, fvarLeaves] at hl ⊢; exact ih k hl
  | bvar _ | sort _ | const _ _ | lit _ => intro k hl; simp [abstract1, fvarLeaves] at hl

/-- The leaves of an instantiation are the body's or the value's. -/
theorem leaves_instantiate1 {S : Nat × Expr → Prop} {b a : Expr} (k : Nat)
    (hb : ∀ l ∈ b.fvarLeaves, S l) (ha : ∀ l ∈ a.fvarLeaves, S l) :
    ∀ l ∈ (b.instantiate1 a k).fvarLeaves, S l :=
  fun l hl => (fvarLeaves_instantiate1 b k hl).elim (hb l) (ha l)

/-- The leaves of a projection's type are the spine's or the subject's. -/
theorem leaves_typeAt (henv : EnvWF env) {S : Nat × Expr → Prop} {T : Name} {k : Nat}
    {entry : ProjEntry} (hfp : env.findProj? T k = some entry) (us : List Level)
    {targs : List Expr} (hlen : targs.length = entry.numParams) {pe : Expr}
    (hargs : ∀ a ∈ targs, ∀ l ∈ a.fvarLeaves, S l) (hpe : ∀ l ∈ pe.fvarLeaves, S l) :
    ∀ l ∈ (entry.typeAt us targs pe).fvarLeaves, S l := by
  intro l hl
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe] at hl
  rcases fvarLeaves_instSpine _ hl with hty | ⟨a, ha, hla⟩
  · rw [fvarLeaves_eq_nil_of_not_hasFvar (projEntry_body_hasFvar henv hfp us)] at hty
    exact nomatch hty
  · rcases List.mem_append.mp ha with ha | ha
    · exact hargs a ha l hla
    · rcases List.mem_singleton.mp ha with rfl
      exact hpe l hla

theorem wscoped_reduceOps (henv : EnvWF env) :
    ReduceOps env (fun (_ : ι) d e => WScoped d e) where
  zeta h := by simp only [WScoped] at h; exact WScoped.instantiate1_gen h.2.1 0 h.2.2
  appFn h := by simp only [WScoped] at h; exact h.1
  appCongr h hf := by simp only [WScoped] at h ⊢; exact ⟨hf, h.2⟩
  beta h := by simp only [WScoped] at h; exact WScoped.instantiate1_gen h.2 0 h.1.2
  args h := h.getAppArgs
  iota _ _ hfc hrl _ _ hv := RecRule.iotaReduct_WScoped (recRule_rhs_wf henv hfc hrl).1 hv
  litCtor h := litToCtorIfNat_WScoped h
  strCtor s _ := strLitToConstructor_WScoped s _
  byteCtor b _ := byteLitToConstructor_WScoped b _
  projSub h := by simpa [WScoped] using h
  natLit _ := by simp [WScoped]
  boolLit _ _ := by simp [WScoped]
  delta hu h := unfoldDefinition_WScoped henv hu h

theorem leaves_reduceOps (henv : EnvWF env) (S : ι → Nat × Expr → Prop) :
    ReduceOps env (fun i _ e => ∀ l ∈ e.fvarLeaves, S i l) where
  zeta h := leaves_instantiate1 0 (fun l hl => h l (by simp [fvarLeaves, hl]))
    (fun l hl => h l (by simp [fvarLeaves, hl]))
  appFn h l hl := h l (by simp [fvarLeaves, hl])
  appCongr h hf l hl := by
    simp only [fvarLeaves, List.mem_append] at hl
    exact hl.elim (hf l) fun hl => h l (by simp [fvarLeaves, hl])
  beta h := leaves_instantiate1 0 (fun l hl => h l (by simp [fvarLeaves, hl]))
    (fun l hl => h l (by simp [fvarLeaves, hl]))
  args h _ hx l hl := h l (fvarLeaves_getAppArgs hx l hl)
  iota _ _ hfc hrl _ _ hv l hl := by
    obtain ⟨x, hx, hlx⟩ := RecRule.fvarLeaves_iotaReduct (recRule_rhs_wf henv hfc hrl).1 hl
    exact hv x hx l hlx
  litCtor h l hl := h l (litToCtorIfNat_fvarLeaves l hl)
  strCtor s _ l hl := by rw [strLitToConstructor_fvarLeaves] at hl; cases hl
  byteCtor b _ l hl := by rw [byteLitToConstructor_fvarLeaves] at hl; cases hl
  projSub h l hl := h l (by simpa [fvarLeaves] using hl)
  natLit _ l hl := by simp [fvarLeaves] at hl
  boolLit _ _ l hl := by simp [fvarLeaves] at hl
  delta hu h l hl := h l (unfoldDefinition_fvarLeaves henv hu l hl)

theorem looseBVars_reduceOps (henv : EnvWF env) :
    ReduceOps env (fun (_ : ι) _ e => e.looseBVarsBounded 0 = true) where
  zeta h := by
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    exact looseBVarsBounded_instantiate1_gen h.1.2 h.2
  appFn h := by simp only [looseBVarsBounded, Bool.and_eq_true] at h; exact h.1
  appCongr h hf := by
    simp only [looseBVarsBounded, Bool.and_eq_true] at h ⊢; exact ⟨hf, h.2⟩
  beta h := by
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    exact looseBVarsBounded_instantiate1_gen h.2 h.1.2
  args h := looseBVarsBounded_getAppArgs h
  iota _ _ hfc hrl hlen hml hv := by
    obtain ⟨-, hb, hle⟩ := recRule_rhs_wf henv hfc hrl
    exact RecRule.iotaReduct_closed hb (iotaVals_length (by rw [hlen]; omega) hml) hv
  litCtor h := litToCtorIfNat_looseBVars h
  strCtor s _ := strLitToConstructor_looseBVars s 0
  byteCtor b _ := byteLitToConstructor_looseBVars b 0
  projSub h := by simpa [looseBVarsBounded] using h
  natLit _ := by simp [looseBVarsBounded]
  boolLit _ _ := by simp [looseBVarsBounded]
  delta hu h := unfoldDefinition_looseBVars henv hu h

/-- The stuck-major rescue checks its fabrication's scope, bvar bound
and leaves at run time (`majorToCtor_inv`). -/
theorem wscoped_major {r : CoreFns} : MajorKeeps mode env (fun (_ : ι) d e => WScoped d e) r :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hm => by
    rcases majorToCtor_inv hs with rfl | h
    · exact hm
    · exact WScoped.of_wscopedB h.1

theorem leaves_major (S : ι → Nat × Expr → Prop) {r : CoreFns} :
    MajorKeeps mode env (fun i _ e => ∀ l ∈ e.fvarLeaves, S i l) r :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hm => by
    rcases majorToCtor_inv hs with rfl | h
    · exact hm
    · exact fun l hl => hm l (by simpa using List.all_eq_true.mp h.2.2.1 l hl)

theorem looseBVars_major {r : CoreFns} :
    MajorKeeps mode env (fun (_ : ι) _ e => e.looseBVarsBounded 0 = true) r :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hm => by
    rcases majorToCtor_inv hs with rfl | h
    · exact hm
    · exact h.2.1

/-- Scoped at `d`, with every leaf in `S`. -/
abbrev ScopedIn (S : Nat × Expr → Prop) (d : Nat) (e : Expr) : Prop :=
  WScoped d e ∧ ∀ l ∈ e.fvarLeaves, S l

theorem scopedIn_inferOps (henv : EnvWF env) : InferOps env ScopedIn where
  sort _ := ⟨by simp [WScoped], by simp [fvarLeaves]⟩
  fvar h hlt := by
    obtain ⟨hw, hL⟩ := h
    simp only [WScoped] at hw
    exact ⟨hw.2.mono (by omega), fun l hl => hL l (by simp [fvarLeaves, hl])⟩
  const _ hf := ⟨WScoped.of_not_hasFvar (constType_wf henv hf _).1, fun l hl => by
    rw [fvarLeaves_eq_nil_of_not_hasFvar (constType_wf henv hf _).1] at hl; cases hl⟩
  natType _ := ⟨by simp [WScoped], by simp [fvarLeaves]⟩
  strType _ := ⟨by simp [WScoped], by simp [fvarLeaves]⟩
  byteType _ := ⟨by simp [WScoped], by simp [fvarLeaves]⟩
  lam {S d ty body bt} h ih := by
    obtain ⟨hw, hL⟩ := h
    simp only [WScoped] at hw
    obtain ⟨hwbt, hLbt⟩ := ih (fun l => S l ∨ l = (d, ty)) ⟨hw.1.instantiate1 0 hw.2,
      leaves_instantiate1 0 (fun l hl => .inl (hL l (by simp [fvarLeaves, hl]))) fun l hl => by
        simp only [fvarLeaves, List.mem_cons] at hl
        exact hl.elim .inr fun hl => .inl (hL l (by simp [fvarLeaves, hl]))⟩
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [WScoped]; exact ⟨hw.1, WScoped.abstract1 0 hwbt⟩
    simp only [fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hL l (by simp [fvarLeaves, hl])
    · obtain ⟨hlbt, hne⟩ := fvarLeaves_abstract1_ne bt 0 hwbt l hl
      exact (hLbt l hlbt).resolve_right fun h => hne (by rw [h])
  piInst h hpi := by
    obtain ⟨hw, hL⟩ := h
    obtain ⟨hwpi, hLpi⟩ := hpi
    simp only [WScoped] at hw hwpi
    exact ⟨WScoped.instantiate1_gen hw.2 0 hwpi.2,
      leaves_instantiate1 0 (fun l hl => hLpi l (by simp [fvarLeaves, hl]))
        (fun l hl => hL l (by simp [fvarLeaves, hl]))⟩
  projType h hfp hlen hargs :=
    ⟨projEntry_typeAt_WScoped henv hfp _ hlen (fun a ha => (hargs a ha).1)
      (by simpa [WScoped] using h.1),
     leaves_typeAt henv hfp _ hlen (fun a ha => (hargs a ha).2)
      (fun l hl => h.2 l (by simpa [fvarLeaves] using hl))⟩

/-- Bvar-closed, with every leaf annotation bvar-closed. -/
abbrev BVarClosed (_ : Unit) (_ : Nat) (e : Expr) : Prop :=
  e.looseBVarsBounded 0 = true ∧ Expr.LeavesBounded e

theorem bvarClosed_inferOps (henv : EnvWF env) : InferOps env BVarClosed where
  sort _ := ⟨by simp [looseBVarsBounded], fun l hl => by simp [fvarLeaves] at hl⟩
  fvar {_ _ idx ty} h _ :=
    ⟨h.2 (idx, ty) (by simp [fvarLeaves]), fun l hl => h.2 l (by simp [fvarLeaves, hl])⟩
  const _ hf := ⟨(constType_wf henv hf _).2, .of_not_hasFvar (constType_wf henv hf _).1⟩
  natType _ := ⟨by simp [looseBVarsBounded], fun l hl => by simp [fvarLeaves] at hl⟩
  strType _ := ⟨by simp [looseBVarsBounded], fun l hl => by simp [fvarLeaves] at hl⟩
  byteType _ := ⟨by simp [looseBVarsBounded], fun l hl => by simp [fvarLeaves] at hl⟩
  lam {_ d ty body bt} h ih := by
    obtain ⟨hb, hL⟩ := h
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    obtain ⟨hbbt, hLbt⟩ := ih () ⟨looseBVarsBounded_instantiate1 body 0 hb.2,
      leaves_instantiate1 0 (fun l hl => hL l (by simp [fvarLeaves, hl])) fun l hl => by
        simp only [fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hb.1
        · exact hL l (by simp [fvarLeaves, hl])⟩
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hb.1, looseBVarsBounded_abstract1 bt 0 hbbt⟩
    simp only [fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hL l (by simp [fvarLeaves, hl])
    · exact hLbt l (Expr.fvarLeaves_abstract1_sub bt 0 hl)
  piInst h hpi := by
    obtain ⟨hb, hL⟩ := h
    obtain ⟨hbpi, hLpi⟩ := hpi
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb hbpi
    exact ⟨looseBVarsBounded_instantiate1_gen hb.2 hbpi.2,
      leaves_instantiate1 0 (fun l hl => hLpi l (by simp [fvarLeaves, hl]))
        (fun l hl => hL l (by simp [fvarLeaves, hl]))⟩
  projType h hfp hlen hargs :=
    ⟨projEntry_typeAt_looseBVars henv hfp _ hlen (fun a ha => (hargs a ha).1)
      (by simpa [looseBVarsBounded] using h.1),
     leaves_typeAt henv hfp _ hlen (fun a ha => (hargs a ha).2)
      (fun l hl => h.2 l (by simpa [fvarLeaves] using hl))⟩

end Families

/-! ## The knot -/

theorem scopedIn_knot {env : Env} (henv : EnvWF env) :
    (∀ c, Keeps ScopedIn (fun d e => whnfCore mode eager env d e c)) ∧
      Keeps ScopedIn (whnf mode eager env) ∧ Keeps ScopedIn (inferTypeCore mode eager env) ∧
      Keeps ScopedIn (inferTypeIO mode eager env) :=
  knot_keeps ((wscoped_reduceOps henv).and (leaves_reduceOps henv id)) (scopedIn_inferOps henv)
    fun _ _ _ => wscoped_major.and (leaves_major id)

/-- Head normalization and the reduction loop preserve
well-scopedness. -/
theorem whnfPres_WScoped {env : Env} (henv : EnvWF env) :
    (∀ {c : Bool} {d : Nat} {e e' : Expr}, whnfCore mode eager env d e c = .ok e' →
      WScoped d e → WScoped d e') ∧
    (∀ {d : Nat} {e e' : Expr}, whnf mode eager env d e = .ok e' →
      WScoped d e → WScoped d e') :=
  ⟨fun h hw => ((scopedIn_knot henv).1 _ h (i := fun _ => True) ⟨hw, fun _ _ => trivial⟩).1,
   fun h hw => ((scopedIn_knot henv).2.1 h (i := fun _ => True) ⟨hw, fun _ _ => trivial⟩).1⟩

/-- Head normalization preserves well-scopedness. -/
theorem whnfCore_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e e' : Expr} {c : Bool}
    (h : whnfCore mode eager env d e c = .ok e') (hw : WScoped d e) : WScoped d e' :=
  (whnfPres_WScoped henv).1 h hw

/-- The reduction loop preserves well-scopedness. -/
theorem whnf_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e e' : Expr}
    (h : whnf mode eager env d e = .ok e' ) (hw : WScoped d e) : WScoped d e' :=
  (whnfPres_WScoped henv).2 h hw

theorem inferTypeCore_WScoped {env : Env} (henv : EnvWF env) :
    ∀ {d : Nat} {e t : Expr},
      inferTypeCore mode eager env d e = .ok t → WScoped d e → WScoped d t :=
  fun h hw => ((scopedIn_knot henv).2.2.1 h (i := fun _ => True) ⟨hw, fun _ _ => trivial⟩).1

/-- The knot's io slot preserves scoping. -/
theorem inferTypeIO_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e t : Expr}
    (h : inferTypeIO mode eager env d e = .ok t) (hw : WScoped d e) :
    WScoped d t :=
  ((scopedIn_knot henv).2.2.2 h (i := fun _ => True) ⟨hw, fun _ _ => trivial⟩).1

/-- The reduction loop only shrinks the leaf closure. -/
theorem whnf_fvarLeaves {env : Env} (henv : EnvWF env)
    {d : Nat} {e e' : Expr}
    (h : whnf mode eager env d e = .ok e') :
    ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves :=
  (knot_keeps_whnf (leaves_reduceOps henv id) fun _ _ => leaves_major id).2 h
    (i := (· ∈ e.fvarLeaves)) fun _ hl => hl

/-- The reduction loop preserves the bvar bound. -/
theorem whnf_looseBVars {env : Env} (henv : EnvWF env)
    {d : Nat} {e e' : Expr}
    (h : whnf mode eager env d e = .ok e')
    (hb : e.looseBVarsBounded 0 = true) : e'.looseBVarsBounded 0 = true :=
  (knot_keeps_whnf (ι := Unit) (looseBVars_reduceOps henv) fun _ _ => looseBVars_major).2 h
    (i := ()) hb

theorem inferTypeCore_fvarLeaves {env : Env} (henv : EnvWF env) :
    ∀ {d : Nat} {e t : Expr},
      inferTypeCore mode eager env d e = .ok t → WScoped d e →
          ∀ l ∈ t.fvarLeaves, l ∈ e.fvarLeaves :=
  fun h hw => ((scopedIn_knot henv).2.2.1 h (i := (· ∈ _)) ⟨hw, fun _ hl => hl⟩).2

theorem inferTypeCore_looseBVars {env : Env} (henv : EnvWF env) :
    ∀ {d : Nat} {e t : Expr},
      inferTypeCore mode eager env d e = .ok t → WScoped d e → e.looseBVarsBounded 0 = true →
          Expr.LeavesBounded e → t.looseBVarsBounded 0 = true :=
  fun h _ hb hL => ((knot_keeps ((looseBVars_reduceOps henv).and
    (leaves_reduceOps henv fun _ l => l.2.looseBVarsBounded 0 = true)) (bvarClosed_inferOps henv)
    fun _ _ _ => looseBVars_major.and (leaves_major _)).2.2.1 h (i := ()) ⟨hb, hL⟩).1

end ConLeche
