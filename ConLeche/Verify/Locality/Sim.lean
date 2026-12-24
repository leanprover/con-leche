module

public import ConLeche.Verify.Locality.Terms

@[expose] public section

/-!
# Two runs that succeed alike

`SimR R x₂ x₁`: both runs succeed, with results related by `R`, or both fail.  Which error a failing
run reports is not compared: the message at an unresolved constant may ask the environment for the
string literals' constants, which the term need not mention.  `Sim P` is the case of one result,
which has `P`.

The operations of the pure checker are related at two environments that agree on `N`, at terms that
mention names of `N` only (`inferType_sim`, `isDefEq_sim`, `whnf_sim`, `ensureSort_sim`), by the knot
theorem.  `sim` takes the steps a check's shape determines.
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche

/-- **Both runs succeed, with related results, or both fail.** -/
def SimR {α β : Type} (R : α → β → Prop) : CheckM α → CheckM β → Prop
  | .ok a, .ok b => R a b
  | .error _, .error _ => True
  | _, _ => False

/-- **Both runs succeed with one result, which has `P`, or both fail.** -/
abbrev Sim {α : Type} (P : α → Prop) : CheckM α → CheckM α → Prop :=
  SimR fun a b => a = b ∧ P b

section Rules

variable {α β γ δ : Type} {P : α → Prop} {R : γ → δ → Prop}

theorem Rel.sim {x₂ x₁ : CheckM α} (h : Rel P x₂ x₁) : Sim P x₂ x₁ := by
  obtain ⟨rfl, h⟩ := h
  cases hx : x₂ with
  | error e => trivial
  | ok a => exact ⟨rfl, h a hx⟩

theorem SimR.pure {c : γ} {d : δ} (h : R c d) : SimR R (Pure.pure c) (Pure.pure d) := h

theorem Sim.pure {a : α} (h : P a) : Sim P (Pure.pure a) (Pure.pure a) := ⟨rfl, h⟩

theorem Sim.unit : Sim TT (Pure.pure () : CheckM Unit) (Pure.pure ()) := ⟨rfl, trivial⟩

theorem SimR.err {e₂ e₁ : CheckError} : SimR R (throw e₂) (throw e₁) := trivial

/-- A failure, whatever follows. -/
theorem SimR.errBind {e₂ e₁ : CheckError} {k₂ : α → CheckM γ} {k₁ : β → CheckM δ} :
    SimR R (throw e₂ >>= k₂) (throw e₁ >>= k₁) := trivial

/-- One run at both environments. -/
theorem Sim.self {x : CheckM α} (h : ∀ a, x = .ok a → P a) : Sim P x x :=
  Rel.sim ⟨rfl, h⟩

theorem Sim.unwrap {o : Option α} {e : CheckError} : Sim (fun a => o = some a) (unwrapOr (m := CheckM) o e)
    (unwrapOr o e) := by
  cases o with
  | none => trivial
  | some a => exact ⟨rfl, rfl⟩

theorem SimR.bindR {S : α → β → Prop} {x₂ : CheckM α} {x₁ : CheckM β} {k₂ : α → CheckM γ}
    {k₁ : β → CheckM δ} (hx : SimR S x₂ x₁) (hk : ∀ a b, S a b → SimR R (k₂ a) (k₁ b)) :
    SimR R (x₂ >>= k₂) (x₁ >>= k₁) := by
  cases x₂ <;> cases x₁
  · trivial
  · exact hx.elim
  · exact hx.elim
  · exact hk _ _ hx

theorem SimR.bind {x₂ x₁ : CheckM α} {k₂ : α → CheckM γ} {k₁ : α → CheckM δ} (hx : Sim P x₂ x₁)
    (hk : ∀ a, P a → SimR R (k₂ a) (k₁ a)) : SimR R (x₂ >>= k₂) (x₁ >>= k₁) :=
  SimR.bindR hx fun _ b ⟨h, hP⟩ => h ▸ hk b hP

theorem SimR.ite {c : Prop} [Decidable c] {t₂ f₂ : CheckM γ} {t₁ f₁ : CheckM δ}
    (ht : c → SimR R t₂ t₁) (hf : ¬ c → SimR R f₂ f₁) :
    SimR R (if c then t₂ else f₂) (if c then t₁ else f₁) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

/-- A guard that passes on. -/
theorem SimR.guardT {c : Prop} [Decidable c] {e₂ e₁ : CheckError} {k₂ : Unit → CheckM γ}
    {k₁ : Unit → CheckM δ} (h : c → SimR R (k₂ ()) (k₁ ())) :
    SimR R ((if c then Pure.pure () else throw e₂) >>= k₂)
      ((if c then Pure.pure () else throw e₁) >>= k₁) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h hc
  · simp only [hc, ↓reduceIte]; trivial

/-- A guard that stops. -/
theorem SimR.guardF {c : Prop} [Decidable c] {e₂ e₁ : CheckError} {k₂ : Unit → CheckM γ}
    {k₁ : Unit → CheckM δ} (h : ¬ c → SimR R (k₂ ()) (k₁ ())) :
    SimR R ((if c then throw e₂ else Pure.pure ()) >>= k₂)
      ((if c then throw e₁ else Pure.pure ()) >>= k₁) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; trivial
  · simp only [hc, ↓reduceIte]; exact h hc

theorem SimR.mono {S : γ → δ → Prop} {x₂ : CheckM γ} {x₁ : CheckM δ} (h : SimR R x₂ x₁)
    (hRS : ∀ a b, R a b → S a b) : SimR S x₂ x₁ := by
  cases x₂ <;> cases x₁
  · trivial
  · exact h.elim
  · exact h.elim
  · exact hRS _ _ h

theorem Sim.triv {x₂ x₁ : CheckM α} (h : Sim P x₂ x₁) : Sim TT x₂ x₁ :=
  SimR.mono h fun _ _ h => ⟨h.1, trivial⟩

/-- A success of one run is a success of the other. -/
theorem SimR.ok_left {x₂ : CheckM γ} {x₁ : CheckM δ} (h : SimR R x₂ x₁) {c : γ} (hc : x₂ = .ok c) :
    ∃ d, x₁ = .ok d ∧ R c d := by
  subst hc
  cases x₁ with
  | error _ => exact h.elim
  | ok d => exact ⟨d, rfl, h⟩

theorem SimR.ok_right {x₂ : CheckM γ} {x₁ : CheckM δ} (h : SimR R x₂ x₁) {d : δ} (hd : x₁ = .ok d) :
    ∃ c, x₂ = .ok c ∧ R c d := by
  subst hd
  cases x₂ with
  | error _ => exact h.elim
  | ok c => exact ⟨c, rfl, h⟩

/-- A walk over a list. -/
theorem Sim.mapM {f₂ f₁ : γ → CheckM α} : ∀ {l : List γ}, (∀ c ∈ l, Sim P (f₂ c) (f₁ c)) →
    Sim (fun r => ∀ a ∈ r, P a) (l.mapM f₂) (l.mapM f₁)
  | [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | c :: l, h => by
    rw [List.mapM_cons, List.mapM_cons]
    refine SimR.bind (h c List.mem_cons_self) fun a ha => ?_
    refine SimR.bind (Sim.mapM fun c hc => h c (List.mem_cons_of_mem _ hc)) fun r hr => ?_
    refine Sim.pure fun b hb => ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hr b hb

end Rules

/-- The steps the shape of a check determines: a failure on both sides, a guard, a value unwrapped,
a trivial success. -/
macro "sim" : tactic => `(tactic| repeat' first
  | exact SimR.err
  | exact Sim.unit
  | refine SimR.ite (fun _ => ?_) (fun _ => ?_)
  | refine SimR.bind Sim.unwrap (fun _ _ => ?_)
  | refine SimR.guardT (fun _ => ?_)
  | refine SimR.guardF (fun _ => ?_))

/-! ## The operations -/

section Ops

variable {N : Name → Prop} {env₁ env₂ : Env} (hx : Agree N env₁ env₂)
include hx

theorem inferType_sim (d : Nat) {e : Expr} (he : Sc N e) :
    Sim (Sc N) ((pureOps (.verified lim)).inferType env₂ d e) ((pureOps (.verified lim)).inferType env₁ d e) :=
  ((knot_ext (.verified lim) hx false).infer d he).sim

theorem isDefEq_sim (d : Nat) {a b : Expr} (ha : Sc N a) (hb : Sc N b) :
    Sim TT ((pureOps (.verified lim)).isDefEq env₂ d a b) ((pureOps (.verified lim)).isDefEq env₁ d a b) :=
  ((knot_ext (.verified lim) hx false).defeq d ha hb).sim

theorem whnf_sim (d : Nat) {e : Expr} (he : Sc N e) :
    Sim (Sc N) ((pureOps (.verified lim)).whnf env₂ d e) ((pureOps (.verified lim)).whnf env₁ d e) :=
  ((knot_ext (.verified lim) hx false).whnf d he).sim

theorem ensureSort_sim (d : Nat) {e : Expr} (he : Sc N e) :
    Sim TT ((pureOps (.verified lim)).ensureSort env₂ d e) ((pureOps (.verified lim)).ensureSort env₁ d e) :=
  (ensureSort_rel (env₂ := env₂) (env₁ := env₁) (knot_ext (.verified lim) hx false) d he).sim

/-- A term's constants resolve in both environments or in neither. -/
theorem constsResolve_ext {e : Expr} (he : Sc N e) : e.constsResolve env₂ = e.constsResolve env₁ := by
  rw [Bool.eq_iff_iff, Expr.constsResolve_iff, Expr.constsResolve_iff]
  exact ⟨fun h => Expr.constsAll_mono (fun n hn => by rw [← hx.find hn.2]; exact hn.1)
      (Expr.constsAll_and h he),
    fun h => Expr.constsAll_mono (fun n hn => by rw [hx.find hn.2]; exact hn.1)
      (Expr.constsAll_and h he)⟩

/-- **The checks common to all declarations.** -/
theorem checkConstantVal_sim {cv : ConstantVal} (a b c : Bool) (hn : N cv.name)
    (ht : Sc N cv.type) :
    Sim TT (checkConstantVal (pureOps (.verified lim)) env₂ cv a b c)
      (checkConstantVal (pureOps (.verified lim)) env₁ cv a b c) := by
  unfold checkConstantVal
  rw [hx.find hn, constsResolve_ext hx ht]
  sim
  all_goals
    refine SimR.bind (inferType_sim hx 0 ht) fun s hs => ?_
    exact SimR.bind (ensureSort_sim hx 0 hs) fun _ _ => Sim.unit

end Ops

end ConLeche.Verify
