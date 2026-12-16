module

public import ConLeche.IsModel
public import ConLeche.SetModel.DefTactic
public import ConLeche.Verify.Level
public import ConLeche.Verify.Abstract

@[expose] public section

/-!
# The laws of `eval`, the one semantics of checker terms (task NOTERM)

`eval M φ σ ρ e` (the public `Expr.eval`, `ConLeche/IsModel.lean`; `eval` is its alias in
`ConLeche.Sem`) is the set the checker's own `Expr` denotes:

* `M : Name → List Nat → V` gives every constant a set at every list of level values,
  positionally — the public statement's `model` (`ConLeche/IsModel.lean`), not a per-assignment
  valuation: a constant's clause reads no environment;
* `φ : LevelParam → Nat` evaluates the universe parameters in scope;
* `σ : Nat → V` gives every free variable a set, **by its level** (the checker's `fvar idx`
  is the binder opened at depth `idx`), so no free variable is ever shifted;
* `ρ : BVarIdx → V` gives the loose bound variables a set (under binders).

The public statement reads stored terms at `σ₀` (every free variable `∅`); on a term without
free variables every valuation reads alike (`eval_fvar_irrel`).

The laws below are the semantic substitution metatheory the whole model tier needs, one per
`Expr` operation the checker applies: instantiation (`eval_instantiate1`, `eval_inst0`),
opening a binder at a free variable (`eval_open`), closing it again (`eval_abstract1`), level
instantiation (`eval_instLevels`), and the four congruences (`ρ` below the loose bound,
`σ` below the scope, `φ` on the declared parameters, `M` on the resolved constants: the
environment-growth lemma).
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche (Expr Name Level LevelParam BVarIdx push field natLitVal strLitVal byteLitVal Env)

universe w

section Valuations
variable {V : Type w}

/-! ## Valuations -/

/-- The bound-variable transformation matching `Expr.instantiate1 · v k`: below `k`
unchanged, at `k` the substituted value, above `k` one down. -/
def instE (k : Nat) (x : V) (ρ : Nat → V) : Nat → V :=
  fun i => if i < k then ρ i else if i = k then x else ρ (i - 1)

theorem instE_zero (x : V) (ρ : Nat → V) : instE 0 x ρ = push x ρ := by
  funext i; cases i <;> simp [instE, push]

theorem push_instE (x : V) (k : Nat) (y : V) (ρ : Nat → V) :
    push x (instE k y ρ) = instE (k + 1) y (push x ρ) := by
  funext i
  cases i with
  | zero => simp [instE, push]
  | succ j =>
    simp only [push, instE]
    by_cases h : j < k
    · simp [h]
    · by_cases h2 : j = k
      · simp [h2]
      · have : j - 1 + 1 = j := by omega
        simp only [h, ↓reduceIte, h2, show ¬ (j + 1 < k + 1) by omega,
          show ¬ (j + 1 = k + 1) by omega]
        cases j with
        | zero => omega
        | succ j' => rfl

/-- A free-variable valuation with level `d` set to `x`: what opening a binder at depth `d`
does. -/
def setF (σ : Nat → V) (d : Nat) (x : V) : Nat → V :=
  fun l => if l = d then x else σ l

@[simp] theorem setF_same (σ : Nat → V) (d : Nat) (x : V) : setF σ d x d = x := by
  simp [setF]

theorem setF_lt {σ : Nat → V} {d l : Nat} (x : V) (h : l < d) : setF σ d x l = σ l := by
  simp [setF, Nat.ne_of_lt h]

end Valuations

variable {V : Type w} [SetTheory V]

/-! ## The semantics

The definition is the public statement's own, `Expr.eval` (`ConLeche/IsModel.lean`); `eval`
names it here (an alias, not a second definition). -/

export ConLeche.Expr (eval)

/-! ## First-order definability rules for `eval` and frame combinators -/

attribute [fo_def] ConLeche.DefFun.field_apply

@[fo_def] theorem DefFrame.push_apply {k : Nat} {X : (Fin k → V) → V}
    {ρ : (Fin k → V) → BVarIdx → V} (hX : DefFun k X) (hρ : DefFrame k ρ) :
    DefFrame k fun env => push (X env) (ρ env) :=
  ⟨ConLeche.defFun_push hX hρ.slot⟩

@[fo_def] theorem DefFrame.setF_apply {k : Nat} (d : Nat)
    {σ : (Fin k → V) → Nat → V} {X : (Fin k → V) → V}
    (hσ : DefFrame k σ) (hX : DefFun k X) :
    DefFrame k fun env => setF (σ env) d (X env) :=
  ⟨fun l => by
    by_cases h : l = d
    · subst h; exact hX.congr fun env => (setF_same _ _ _).symm
    · exact (hσ.slot l).congr fun env => by simp [setF, h]⟩

@[fo_def] theorem DefFrame.instE_apply {k : Nat} (j : Nat)
    {X : (Fin k → V) → V} {ρ : (Fin k → V) → Nat → V}
    (hX : DefFun k X) (hρ : DefFrame k ρ) :
    DefFrame k fun env => instE j (X env) (ρ env) :=
  ⟨fun i => by
    by_cases h1 : i < j
    · exact (hρ.slot i).congr fun env => by simp [instE, h1]
    · by_cases h2 : i = j
      · subst h2; exact hX.congr fun env => by simp [instE, h1]
      · exact (hρ.slot (i - 1)).congr fun env => by simp [instE, h1, h2]⟩

@[fo_def] theorem DefFrame.σ₀_const {k : Nat} : DefFrame (V := V) k fun _ => ConLeche.σ₀ :=
  DefFrame.const ConLeche.σ₀

@[fo_def] theorem DefFrame.ρ₀_const {k : Nat} : DefFrame (V := V) k fun _ => ConLeche.ρ₀ :=
  DefFrame.const ConLeche.ρ₀

@[fo_def] theorem DefFun.eval_frame {k : Nat} (M : Name → List Nat → V) (φ : LevelParam → Nat)
    {σs : (Fin k → V) → Nat → V} {ρs : (Fin k → V) → BVarIdx → V} (e : Expr)
    (hσ : DefFrame k σs) (hρ : DefFrame k ρs) :
    DefFun k fun env => eval M φ (σs env) (ρs env) e :=
  ConLeche.defFun_eval_apply M φ hσ.slot hρ.slot e

section Clauses
variable (M : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V)

@[simp] theorem eval_bvar (i : Nat) : eval M φ σ ρ (.bvar i) = ρ i := rfl
@[simp] theorem eval_fvar (l : Nat) (ty : Expr) : eval M φ σ ρ (.fvar l ty) = σ l := rfl
@[simp] theorem eval_sort (u : Level) : eval M φ σ ρ (.sort u) = univ (Level.eval φ u) := rfl
@[simp] theorem eval_const (n : Name) (us : List Level) :
    eval M φ σ ρ (.const n us) = M n (us.map (Level.eval φ)) := rfl
@[simp] theorem eval_app (f a : Expr) :
    eval M φ σ ρ (.app f a) = SetTheory.app (eval M φ σ ρ f) (eval M φ σ ρ a) := rfl
@[simp] theorem eval_lam (ty b : Expr) :
    eval M φ σ ρ (.lam ty b) = lamV (eval M φ σ ρ ty) fun x => eval M φ σ (push x ρ) b :=
  ConLeche.eval_lam M φ σ ρ ty b
@[simp] theorem eval_forallE (ty b : Expr) :
    eval M φ σ ρ (.forallE ty b) = piV (eval M φ σ ρ ty) fun x => eval M φ σ (push x ρ) b :=
  ConLeche.eval_forallE M φ σ ρ ty b
@[simp] theorem eval_letE (ty v b : Expr) :
    eval M φ σ ρ (.letE ty v b) = eval M φ σ (push (eval M φ σ ρ v) ρ) b :=
  ConLeche.eval_letE M φ σ ρ ty v b
@[simp] theorem eval_natLit (n : Nat) : eval M φ σ ρ (.lit (.natVal n)) = natLitVal M n := rfl
@[simp] theorem eval_strLit (s : String) : eval M φ σ ρ (.lit (.strVal s)) = strLitVal M s :=
  rfl
@[simp] theorem eval_byteLit (b : ByteArray) :
    eval M φ σ ρ (.lit (.byteArrayVal b)) = byteLitVal M b := rfl
@[simp] theorem eval_proj (s : Name) (i : Nat) (e : Expr) :
    eval M φ σ ρ (.proj s i e) = field (i + 1) (eval M φ σ ρ e) := rfl

/-- A spine's value is the values applied in order. -/
theorem eval_mkAppN : ∀ (f : Expr) (as : List Expr),
    eval M φ σ ρ (Expr.mkAppN f as) = as.foldl (fun v a => app v (eval M φ σ ρ a)) (eval M φ σ ρ f)
  | _, [] => rfl
  | f, a :: as => eval_mkAppN (.app f a) as

/-- A literal's constructor form reads as the literal. -/
theorem eval_natLitToConstructor (n : Nat) :
    eval M φ σ ρ (ConLeche.natLitToConstructor n) = eval M φ σ ρ (.lit (.natVal n)) := by
  cases n <;> rfl

theorem eval_byteLitToConstructor (b : ByteArray) :
    eval M φ σ ρ (ConLeche.byteLitToConstructor b) = eval M φ σ ρ (.lit (.byteArrayVal b)) := by
  simp only [ConLeche.byteLitToConstructor, ConLeche.byteLitData, eval_app, eval_const,
    eval_byteLit, List.map_cons, List.map_nil, Level.eval]
  unfold byteLitVal
  congr 2
  induction b.data.toList with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, eval_app, eval_const, eval_natLit, List.map_cons, List.map_nil,
      Level.eval, ih]

/-- A string literal's constructor form reads as `String.ofByteArray` of its bytes and the
literal's own second field. -/
theorem eval_strLitToConstructor (s : String) :
    eval M φ σ ρ (ConLeche.strLitToConstructor s) =
      SetTheory.app (SetTheory.app (M ConLeche.stringOfByteArrayName []) (byteLitVal M s.toUTF8))
        (field 2 (strLitVal M s)) := rfl

/-- A string literal's constructor form reads as the literal where the literal's second field
is the point. -/
theorem eval_strLitToConstructor_of_field {s : String} (h : field 2 (strLitVal M s) = pt) :
    eval M φ σ ρ (ConLeche.strLitToConstructor s) = eval M φ σ ρ (.lit (.strVal s)) := by
  rw [eval_strLitToConstructor, h]; rfl

end Clauses

/-! ## The congruences -/

section Congr
variable {M : Name → List Nat → V} {φ : LevelParam → Nat}

/-- **The free variables are read only below the scope.** -/
theorem eval_congr_σ {d : Nat} {σ σ' : Nat → V} (hσ : ∀ l, l < d → σ l = σ' l) :
    ∀ {e : Expr} (ρ : BVarIdx → V), Expr.fvarsBelow d e → eval M φ σ ρ e = eval M φ σ' ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro ρ _; rfl
  | lit l => intro ρ _; cases l <;> rfl
  | fvar l ty => intro ρ h; exact hσ l h
  | app f a ihf iha => intro ρ h; simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h; simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb => intro ρ h; simp only [eval_letE, ihv ρ h.2.1]; exact ihb _ h.2.2
  | proj s i e ih => intro ρ h; simp only [eval_proj, ih ρ h]

/-- **A term without free variables reads alike at every free-variable valuation.** -/
theorem eval_fvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V)
    (ρ : BVarIdx → V) : eval M φ σ ρ e = eval M φ σ' ρ e := by
  have hb : Expr.fvarsBelow 0 e := by
    induction e <;> simp_all [Expr.hasFvar, Expr.fvarsBelow]
  exact eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) ρ hb

/-- **The bound variables are read only below the loose bound.** -/
theorem eval_congr_ρ {σ : Nat → V} :
    ∀ {e : Expr} {k : Nat} {ρ ρ' : BVarIdx → V}, e.looseBVarsBounded k = true →
      (∀ i, i < k → ρ i = ρ' i) → eval M φ σ ρ e = eval M φ σ ρ' e := by
  intro e
  induction e with
  | bvar i => intro k ρ ρ' h hρ; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
              exact hρ i h
  | fvar | sort | const => intro _ _ _ _ _; rfl
  | lit l => intro _ _ _ _ _; cases l <;> rfl
  | app f a ihf iha =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [eval_app, ihf h.1 hρ, iha h.2 hρ]
  | lam ty b iht ihb =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [eval_lam, iht h.1 hρ]; congr 1; funext x
    exact ihb h.2 fun i hi => by
      cases i with
      | zero => rfl
      | succ j => exact hρ j (by omega)
  | forallE ty b iht ihb =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [eval_forallE, iht h.1 hρ]; congr 1; funext x
    exact ihb h.2 fun i hi => by
      cases i with
      | zero => rfl
      | succ j => exact hρ j (by omega)
  | letE ty v b _ ihv ihb =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [eval_letE, ihv h.1.2 hρ]
    exact ihb h.2 fun i hi => by
      cases i with
      | zero => rfl
      | succ j => exact hρ j (by omega)
  | proj s i e ih =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded] at h
    simp only [eval_proj, ih h hρ]

/-- A closed term reads alike at every bound-variable valuation. -/
theorem eval_closed {σ : Nat → V} {e : Expr} (h : e.looseBVarsBounded 0 = true)
    (ρ ρ' : BVarIdx → V) : eval M φ σ ρ e = eval M φ σ ρ' e :=
  eval_congr_ρ h fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- **The level parameters are read only at the declared ones.** -/
theorem eval_congr_φ {ps : List Name} {φ' : LevelParam → Nat} (hφ : ∀ p ∈ ps, φ p = φ' p)
    {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), e.allLevelParamsDefined ps = true →
      eval M φ σ ρ e = eval M φ' σ ρ e := by
  intro e
  induction e with
  | bvar | fvar => intro _ _; rfl
  | lit l => intro _ _; cases l <;> rfl
  | sort u => intro ρ h; simp only [eval_sort, Level.eval_ext h hφ]
  | const n us =>
    intro ρ h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [eval_const]
    congr 1
    exact List.map_congr_left fun u hu => Level.eval_ext (h u hu) hφ
  | app f a ihf iha =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [eval_letE, ihv ρ h.1.2]; exact ihb _ h.2
  | proj s i e ih => intro ρ h; simp only [Expr.allLevelParamsDefined] at h
                     simp only [eval_proj, ih ρ h]

/-- **Two models agreeing on the constants an environment stores.** -/
def AgreeOn (env : Env) (M M' : Name → List Nat → V) : Prop :=
  ∀ n, (env.find? n).isSome = true → M n = M' n

/-- **Environment growth**: a term whose constants resolve reads alike in any two models
agreeing on the stored constants (the fragment's `interp_spec`; it replaces the
transport of `denote` along environment extensions). -/
theorem eval_congr_M {env : Env} {M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), e.constsResolve env = true →
      eval M φ σ ρ e = eval M' φ σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort => intro _ _; rfl
  | const n us => intro ρ h; simp only [ConLeche.Expr.constsResolve] at h
                  simp only [eval_const, hM n h]
  | lit l =>
    intro ρ h
    have hz : M ConLeche.natZeroName = M' ConLeche.natZeroName := hM _ (by
      cases l <;> simp_all [ConLeche.Expr.constsResolve, ConLeche.strLitStored_iff,
        ConLeche.byteLitStored_iff])
    have hs : M ConLeche.natSuccName = M' ConLeche.natSuccName := hM _ (by
      cases l <;> simp_all [ConLeche.Expr.constsResolve, ConLeche.strLitStored_iff,
        ConLeche.byteLitStored_iff])
    have hnat : ∀ n, natLitVal M n = natLitVal M' n := by
      intro n; induction n with
      | zero => simp [natLitVal, hz]
      | succ n ih => simp [natLitVal, hs, ih]
    cases l with
    | natVal n => exact hnat n
    | strVal s =>
      obtain ⟨hb, -, hO⟩ := ConLeche.strLitStored_iff.mp
        (by simpa [ConLeche.Expr.constsResolve] using h)
      obtain ⟨-, -, -, -, hBM, -, hAM, hU, hUO, -, hLN, hLC⟩ := ConLeche.byteLitStored_iff.mp hb
      simp only [eval_strLit, strLitVal, byteLitVal, hnat, hM _ hO, hM _ hBM, hM _ hAM, hM _ hU,
        hM _ hUO, hM _ hLN, hM _ hLC]
    | byteArrayVal b =>
      obtain ⟨-, -, -, -, hBM, -, hAM, hU, hUO, -, hLN, hLC⟩ :=
        ConLeche.byteLitStored_iff.mp (by simpa [ConLeche.Expr.constsResolve] using h)
      simp only [eval_byteLit, byteLitVal, hnat, hM _ hBM, hM _ hAM, hM _ hU, hM _ hUO,
        hM _ hLN, hM _ hLC]
  | app f a ihf iha =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_letE, ihv ρ h.1.2]; exact ihb _ h.2
  | proj s i e ih =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_proj, ih ρ h.2]

end Congr

/-! ## The substitution laws -/

section Subst
variable {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}

/-- **Instantiation is a bound-variable update** (the substituted term closed, as every
term the checker substitutes is: an `fvar`, an argument, a `let` value). -/
theorem eval_instantiate1 {v : Expr} (hv : v.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V),
      eval M φ σ ρ (e.instantiate1 v k) = eval M φ σ (instE k (eval M φ σ ρ v) ρ) e := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ
    by_cases h1 : i = k
    · subst h1; simp [Expr.instantiate1, instE]
    · by_cases h2 : i > k
      · simp [Expr.instantiate1, instE, h1, h2, show ¬ i < k by omega]
      · simp [Expr.instantiate1, instE, h1, h2, show i < k by omega]
  | fvar | sort | const => intro _ _; rfl
  | lit l => intro _ _; cases l <;> rfl
  | app f a ihf iha => intro k ρ; simp only [Expr.instantiate1, eval_app, ihf, iha]
  | lam ty b iht ihb =>
    intro k ρ
    simp only [Expr.instantiate1, eval_lam, iht]; congr 1; funext x
    rw [ihb, push_instE, eval_closed hv (push x ρ) ρ]
  | forallE ty b iht ihb =>
    intro k ρ
    simp only [Expr.instantiate1, eval_forallE, iht]; congr 1; funext x
    rw [ihb, push_instE, eval_closed hv (push x ρ) ρ]
  | letE ty w b _ ihw ihb =>
    intro k ρ
    simp only [Expr.instantiate1, eval_letE, ihw]
    rw [ihb, push_instE, eval_closed hv (push _ ρ) ρ]
  | proj s i e ih => intro k ρ; simp only [Expr.instantiate1, eval_proj, ih]

/-- **β/ζ substitution**: substituting for the innermost bound variable is pushing its
value. -/
theorem eval_inst0 {v : Expr} (hv : v.looseBVarsBounded 0 = true) (e : Expr)
    (ρ : BVarIdx → V) :
    eval M φ σ ρ (e.instantiate1 v) = eval M φ σ (push (eval M φ σ ρ v) ρ) e := by
  rw [eval_instantiate1 hv e 0 ρ, instE_zero]

/-- **Opening a binder at a free variable**: the body opened with `fvar d` reads, at a
valuation setting level `d` to `x`, as the body under `x` pushed — for a body scoped
below `d`. -/
theorem eval_open {d : Nat} {ty e : Expr} (he : Expr.fvarsBelow d e) (x : V)
    (ρ : BVarIdx → V) :
    eval M φ (setF σ d x) ρ (e.instantiate1 (.fvar d ty)) = eval M φ σ (push x ρ) e := by
  rw [eval_inst0 (by simp [Expr.looseBVarsBounded]) e ρ, eval_fvar, setF_same]
  exact (eval_congr_σ (fun l hl => setF_lt x hl) _ he)

/-- **Closing a binder**: abstracting `fvar d` out of a body scoped below `d + 1` and
reading it under `x` pushed is reading the body at `x` for level `d`. -/
theorem eval_abstract1 {d : Nat} {ty e : Expr} (hc : Expr.fvarConsistent d ty e)
    (hb : e.looseBVarsBounded 0 = true) (hw : Expr.WScoped (d + 1) e) (x : V)
    (ρ : BVarIdx → V) :
    eval M φ σ (push x ρ) (e.abstract1 d) = eval M φ (setF σ d x) ρ e := by
  have hround := ConLeche.abstract1_instantiate1 (ty := ty) e 0 hc hb
  rw [← eval_open (ty := ty) (ConLeche.WScoped.abstract1 0 hw).fvarsBelow x ρ, hround]

/-- **Level instantiation is a change of level valuation.** -/
theorem eval_instLevels (ks : List Name) (us : List Level) :
    ∀ (e : Expr) (ρ : BVarIdx → V),
      eval M φ σ ρ (e.instantiateLevelParams ks us) = eval M (Level.substFn φ ks us) σ ρ e := by
  intro e
  induction e with
  | bvar | fvar => intro _; rfl
  | lit l => intro _; cases l <;> rfl
  | sort u => intro ρ; simp [Expr.instantiateLevelParams, Level.eval_subst]
  | const n vs =>
    intro ρ
    simp only [Expr.instantiateLevelParams, eval_const, List.map_map]
    congr 1
    exact List.map_congr_left fun u _ => Level.eval_subst φ ks us u
  | app f a ihf iha => intro ρ; simp only [Expr.instantiateLevelParams, eval_app, ihf, iha]
  | lam ty b iht ihb =>
    intro ρ; simp only [Expr.instantiateLevelParams, eval_lam, iht]; congr 1; funext x; exact ihb _
  | forallE ty b iht ihb =>
    intro ρ; simp only [Expr.instantiateLevelParams, eval_forallE, iht]; congr 1; funext x
    exact ihb _
  | letE ty v b _ ihv ihb =>
    intro ρ; simp only [Expr.instantiateLevelParams, eval_letE, ihv]; exact ihb _
  | proj s i e ih => intro ρ; simp only [Expr.instantiateLevelParams, eval_proj, ih]

end Subst

/-! ## Positional level values -/

/-- On a constant's own parameters, the positional assignment of the evaluated levels is the
substitution's. -/
theorem assign_map_eval (φ : LevelParam → Nat) :
    ∀ (ps : List Name) (us : List Level), us.length = ps.length → ∀ p ∈ ps,
      Level.assign ps (us.map (Level.eval φ)) p = Level.substFn φ ps us p
  | [], _, _, p, hp => nomatch hp
  | q :: ps, [], h, _, _ => nomatch h
  | q :: ps, u :: us, h, p, hp => by
    simp only [List.map_cons, Level.assign, Level.substFn]
    by_cases hq : q = p
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      exact assign_map_eval φ ps us (by simpa using h) p
        (by rcases List.mem_cons.mp hp with h' | h'; exact absurd h'.symm hq; exact h')

/-- **The positional assignment reads its own parameters back** (distinct parameters). -/
theorem map_assign_self : ∀ {ps : List Name} {vals : List Nat}, ps.Nodup →
    vals.length = ps.length → ps.map (Level.assign ps vals) = vals
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, hnd, hl => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, Level.assign, ↓reduceIte, List.cons.injEq, true_and]
    refine Eq.trans (List.map_congr_left fun q hq => ?_) (map_assign_self hnd'.2 (by simpa using hl))
    have : p ≠ q := fun h => hnd'.1 (h ▸ hq)
    simp [this]

/-- **A stored term at a constant's levels**: the term instantiated at `us` reads as the term
at the positional assignment of `us`'s values — what the environment model states
(`EnvModel`, at `Level.assign ps vals`) is what a use site reads (at `instantiateLevelParams`). -/
theorem eval_instLevels_assign {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {ps : List Name} {us : List Level} (hlen : us.length = ps.length) {e : Expr}
    (hps : e.allLevelParamsDefined ps = true) (ρ : BVarIdx → V) :
    eval M φ σ ρ (e.instantiateLevelParams ps us)
      = eval M (Level.assign ps (us.map (Level.eval φ))) σ ρ e := by
  rw [eval_instLevels]
  exact eval_congr_φ (fun p hp => (assign_map_eval φ ps us hlen p hp).symm) ρ hps

end ConLeche.Sem
