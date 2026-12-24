module

public import ConLeche.Verify.Shift

public section

/-!
# Substitution facts

Erasure-equality (`ErasedEq`: structural equality up to `fvar` types,
reflexive, symmetric, transitive, and preserved by `instantiate1`), the
sequence instantiation `instSeq` and its congruence under erasure, and
how `instantiate1` acts on `stripPis` decompositions and on
application spines (`mkAppN`).
-/

namespace ConLeche.Expr

/-- Instantiation preserves a `∀`-telescope's arity. -/
theorem stripPis_instantiate1_isSome {v : Expr} :
    ∀ (k : Nat) {e : Expr} (j : Nat), (e.stripPis k).isSome →
      ((e.instantiate1 v j).stripPis k).isSome := by
  intro k
  induction k with
  | zero => intro e j _; simp [stripPis]
  | succ k ih =>
    intro e j h
    match e, h with
    | .forallE ty body, h =>
      simp only [instantiate1, stripPis, Option.isSome_map] at h ⊢
      exact ih (j + 1) h

/-- A strip of `n` binders yields `n` binders. -/
theorem stripPis_length {n : Nat} {e va : Expr} {xs : List Expr}
    (h : e.stripPis n = some (xs, va)) : xs.length = n := by
  induction n generalizing e xs va with
  | zero =>
    simp only [stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ n ih =>
    cases e <;> simp only [stripPis, reduceCtorEq] at h
    have ⟨q, hr, eq⟩ := Option.map_eq_some_iff.mp h
    have ⟨bs, r⟩ := q
    simp only [Prod.mk.injEq] at eq
    rw [← eq.1, List.length_cons, ih hr]

/-- Structural equality up to `fvar` types — exactly what the
interpretation never reads. -/
@[expose] def ErasedEq : Expr → Expr → Prop
  | .bvar i, .bvar j => i = j
  | .fvar i _, .fvar j _ => i = j
  | .sort u, .sort v => u = v
  | .const n us, .const n' us' => n = n' ∧ us = us'
  | .app f a, .app g b => ErasedEq f g ∧ ErasedEq a b
  | .lam ty b, .lam ty' b' =>
    ErasedEq ty ty' ∧ ErasedEq b b'
  | .forallE ty b, .forallE ty' b' =>
    ErasedEq ty ty' ∧ ErasedEq b b'
  | .letE ty v b, .letE ty' v' b' =>
    ErasedEq ty ty' ∧ ErasedEq v v' ∧ ErasedEq b b'
  | .lit l, .lit l' => l = l'
  | .proj s i e, .proj s' i' e' => s = s' ∧ i = i' ∧ ErasedEq e e'
  | _, _ => False

theorem ErasedEq.rfl : ∀ (e : Expr), ErasedEq e e := by
  intro e
  induction e <;> simp_all [ErasedEq]

theorem ErasedEq.instantiate1 :
    ∀ {e e' v v' : Expr} {k : Nat}, ErasedEq e e' → ErasedEq v v' →
      ErasedEq (e.instantiate1 v k) (e'.instantiate1 v' k) := by
  intro e
  induction e with
  | bvar i =>
    intro e' v v' k he hv
    match e', he with
    | .bvar j, he =>
      obtain rfl : i = j := he
      simp only [Expr.instantiate1]
      split
      · exact hv
      · split <;> simp [ErasedEq]
  | _ =>
    intro e' v v' k he hv
    cases e' <;> simp only [ErasedEq] at he <;> grind [ErasedEq, Expr.instantiate1]

/-- Lifting a bvar-closed expression is the identity. -/
theorem liftLooseBVars_eq_self {k : Nat} :
    ∀ {e : Expr} {c : Nat}, e.looseBVarsBounded c = true →
      e.liftLooseBVars k c = e := by
  intro e
  induction e with
  | bvar i =>
    intro c hb
    simp only [looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [liftLooseBVars]
    rw [ite_eq_right (by omega)]
  | _ =>
    intro c hb
    simp_all [looseBVarsBounded, liftLooseBVars]

/-- Instantiation distributes over a `∀`-telescope's decomposition:
each domain is instantiated at its depth-shifted index, the body at
the telescope's arity. -/
theorem stripPis_instantiate1_eq {v : Expr} :
    ∀ (k : Nat) {e : Expr} {bs bs' : List Expr}
      {body body' : Expr} (j : Nat),
      e.stripPis k = some (bs, body) →
      (e.instantiate1 v j).stripPis k = some (bs', body') →
      body' = body.instantiate1 v (j + k) ∧
      ∀ (i : Nat) (b b' : Expr),
        bs[i]? = some b → bs'[i]? = some b' →
        b' = b.instantiate1 v (j + i) := by
  intro k
  induction k with
  | zero =>
    intro e bs bs' body body' j h1 h2
    simp only [stripPis, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, fun i b b' hb _ => by simp at hb⟩
  | succ k ih =>
    intro e bs bs' body body' j h1 h2
    match e, h1 with
    | .forallE d b, h1 =>
      simp only [instantiate1, stripPis] at h1 h2
      cases hs1 : b.stripPis k with
      | none => rw [hs1] at h1; exact nomatch h1
      | some p1 =>
      cases hs2 : (b.instantiate1 v (j + 1)).stripPis k with
      | none => rw [hs2] at h2; exact nomatch h2
      | some p2 =>
      rw [hs1] at h1
      rw [hs2] at h2
      simp only [Option.map_some, Option.some.injEq] at h1 h2
      obtain ⟨hb1, hbody1⟩ : d :: p1.1 = bs ∧ p1.2 = body := by
        cases h1; exact ⟨rfl, rfl⟩
      obtain ⟨hb2, hbody2⟩ :
          d.instantiate1 v j :: p2.1 = bs' ∧ p2.2 = body' := by
        cases h2; exact ⟨rfl, rfl⟩
      subst hb1 hbody1 hb2 hbody2
      obtain ⟨hbody, hdoms⟩ := ih (j + 1) hs1 hs2
      refine ⟨by rw [hbody]; congr 1; omega, ?_⟩
      intro i bb bb' hbb hbb'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hbb hbb'
        subst hbb hbb'
        simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at hbb hbb'
        rw [hdoms i bb bb' hbb hbb']
        congr 1
        omega

/-- Instantiation distributes over an application spine. -/
theorem mkAppN_instantiate1 {v : Expr} :
    ∀ (args : List Expr) (h : Expr) (k : Nat),
      (Expr.mkAppN h args).instantiate1 v k =
        Expr.mkAppN (h.instantiate1 v k) (args.map (·.instantiate1 v k)) := by
  intro args
  induction args with
  | nil => intro h k; rfl
  | cons a args ih =>
    intro h k
    show (Expr.mkAppN (.app h a) args).instantiate1 v k = _
    rw [ih]
    rfl

/-- Erasure-equality is symmetric. -/
theorem ErasedEq.symm : ∀ {e₁ e₂ : Expr}, ErasedEq e₁ e₂ → ErasedEq e₂ e₁
  | .bvar _, .bvar _, h => Eq.symm h
  | .fvar _ _, .fvar _ _, h => Eq.symm h
  | .sort _, .sort _, h => Eq.symm h
  | .const _ _, .const _ _, h => ⟨Eq.symm h.1, Eq.symm h.2⟩
  | .app _ _, .app _ _, h => ⟨ErasedEq.symm h.1, ErasedEq.symm h.2⟩
  | .lam _ _, .lam _ _, h =>
    ⟨ErasedEq.symm h.1, ErasedEq.symm h.2⟩
  | .forallE _ _, .forallE _ _, h =>
    ⟨ErasedEq.symm h.1, ErasedEq.symm h.2⟩
  | .letE _ _ _, .letE _ _ _, h =>
    ⟨ErasedEq.symm h.1, ErasedEq.symm h.2.1, ErasedEq.symm h.2.2⟩
  | .lit _, .lit _, h => Eq.symm h
  | .proj _ _ _, .proj _ _ _, h =>
    ⟨Eq.symm h.1, Eq.symm h.2.1, ErasedEq.symm h.2.2⟩

/-- Erasure-equality is transitive. -/
theorem ErasedEq.trans :
    ∀ {e₁ e₂ e₃ : Expr}, ErasedEq e₁ e₂ → ErasedEq e₂ e₃ → ErasedEq e₁ e₃ := by
  intro e₁ e₂ e₃ h g
  induction e₂ generalizing e₁ e₃ <;>
    cases e₁ <;> simp only [ErasedEq] at h <;>
    cases e₃ <;> simp only [ErasedEq] at g ⊢ <;> grind

/-- Instantiate a sequence of arguments at descending indices (the
per-domain effect of peeling a telescope). -/
@[expose] def instSeq : List Expr → Nat → Expr → Expr
  | [], _, e => e
  | a :: as, t, e => instSeq as (t - 1) (e.instantiate1 a t)

/-- `instSeq` congruence under erasure (arguments erased to
themselves). -/
theorem instSeq_erasedEq :
    ∀ (args : List Expr) (t : Nat) {X Y : Expr}, ErasedEq X Y →
      ErasedEq (instSeq args t X) (instSeq args t Y) := by
  intro args
  induction args with
  | nil => intro t X Y h; exact h
  | cons a as ih =>
    intro t X Y h
    exact ih (t - 1) (ErasedEq.instantiate1 h (ErasedEq.rfl a))

/-! ### `instantiate1`, constructor by constructor

`denote` opens every binder with `instantiate1` at cut `0`, so a basis
type's computation walks it once per node.  Unfolding the definition
leaves a decidable `if` at each `bvar`; these equations let `simp` take
the step without ever producing one. -/

@[simp] theorem instantiate1_bvar (i : Nat) (v : Expr) (d : Nat) :
    (Expr.bvar i).instantiate1 v d =
      if i = d then v else if i > d then .bvar (i - 1) else .bvar i := rfl
@[simp] theorem instantiate1_sort (u : Level) (v : Expr) (d : Nat) :
    (Expr.sort u).instantiate1 v d = .sort u := rfl
@[simp] theorem instantiate1_fvar (i : Nat) (ty v : Expr)
    (d : Nat) : (Expr.fvar i ty).instantiate1 v d = .fvar i ty := rfl
end ConLeche.Expr
