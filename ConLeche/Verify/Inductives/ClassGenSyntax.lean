module

public import ConLeche.Verify.Subst

public section

/-!
# Generated telescopes, as syntax

The generated recursor stage (`Kernel/Inductives/GenRec.lean`) stores
the generated recursor type as generated (`classConstOk`): a
`closeTelescope` over the shared prefix, the class's index binders and
its major, of a PLAIN body (a variable applied to variables).  What its
readings need, as pure syntax:

* **the shared prefix stays shared** (`SameDoms`): two telescopes with
  the same first `n` domains keep them equal through `abstract1` and
  `instantiate1`, and open to the same variables;
* **a motive's type keeps its shape** (`EndsInSort`): `∀ …, Sort u`
  survives erasure and the de Bruijn operations.
-/

namespace ConLeche

variable {mode : CheckMode}

open Expr

/-! ## The same first domains -/

/-! ## Plain bodies -/

/-! ## A motive's type: `∀ …, Sort u` -/

/-- `m` leading `∀`-binders, then `Sort u`. -/
@[expose] def EndsInSort : Nat → Level → Expr → Prop
  | 0, u, e => e = .sort u
  | m + 1, u, .forallE _ b => EndsInSort m u b
  | _ + 1, _, _ => False

theorem EndsInSort.of_erasedEq {u : Level} :
    ∀ (m : Nat) {e e' : Expr}, Expr.ErasedEq e e' → EndsInSort m u e' → EndsInSort m u e
  | 0, e, e', he, h => by
    simp only [EndsInSort] at h ⊢
    subst h
    match e, he with
    | .sort v, he => rw [show v = u from he]
  | m + 1, e, e', he, h => by
    match e', h with
    | .forallE A' b', h =>
      match e, he with
      | .forallE A b, he => exact EndsInSort.of_erasedEq m he.2 h
      | .bvar _, he | .fvar _ _, he | .sort _, he | .const _ _, he | .app _ _, he
      | .lam _ _, he | .letE _ _ _, he | .lit _, he | .proj _ _ _, he => exact he.elim
    | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _, h
    | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => exact h.elim

theorem EndsInSort.abstract1 {u : Level} {d : Nat} :
    ∀ (m : Nat) {e : Expr} (k : Nat), EndsInSort m u e → EndsInSort m u (e.abstract1 d k)
  | 0, e, k, h => by
    simp only [EndsInSort] at h ⊢
    subst h; rfl
  | m + 1, .forallE A b, k, h => EndsInSort.abstract1 m (k + 1) h

theorem EndsInSort.instantiate1' {u : Level} {v : Expr} :
    ∀ (m : Nat) {e : Expr} (k : Nat), EndsInSort m u e → EndsInSort m u (e.instantiate1 v k)
  | 0, e, k, h => by
    simp only [EndsInSort] at h ⊢
    subst h; rfl
  | m + 1, .forallE A b, k, h => EndsInSort.instantiate1' m (k + 1) h

end ConLeche
