module

import ConLeche.SetTheory.DefTactic
public import ConLeche.SetTheory.Derive.LfpTuple

@[expose] public section

/-!
# Typed first-order parameter contexts (`DefCtx`)

`DefCtx V α` witnesses a definitional bijection between a structured parameter
type `α` (built from `V`, `Fin n → V`, and products `α × β`) and a flat tuple
`Fin (DefCtx.arity α) → V`.  Because `V` is an `outParam`, Lean infers `V`
automatically from `α` even inside `DefRelCtx` (whose codomain is `Prop`).

`DefFunCtx` and `DefRelCtx` package `DefFun` / `DefRel` over any `DefCtx V α`
so parametric definability hypotheses (such as `Adm : V → (Fin n → V) → Prop`,
`Dec : (Fin k → V) → V → V → Prop`, or `Φ : (Fin N → V) → (Fin d → V) → V`)
can be stated over natural product types instead of hand-packed `v 0` / `ftail`
/ `ftake` / `fdrop` tuples.

`fo_def` handles `DefFunCtx` / `DefRelCtx` both as goals and as hypotheses
via `DefFunCtx.comp` / `DefRelCtx.comp` and the `@[fo_def]` rules for
`DefCtx.encode`.
-/

namespace ConLeche.SetTheory

universe u

/-- A finite first-order parameter context over `V`, canonically encoded as
`Fin arity → V`.  `V` is an `outParam` so `DefRelCtx` infers `V` from `α`. -/
class DefCtx (V : outParam (Type u)) (α : Type u) where
  arity : Nat
  encode : α → (Fin arity → V)
  decode : (Fin arity → V) → α
  encode_decode : ∀ v : Fin arity → V, encode (decode v) = v
  decode_encode : ∀ a : α, decode (encode a) = a

private theorem fappend_ftake_fdrop {V : Type u} {k p : Nat} (v : Fin (k + p) → V) :
    fappend (ftake v) (fdrop v) = v := by
  funext i
  unfold fappend ftake fdrop
  split
  · rfl
  · next h =>
    congr 1
    apply Fin.ext
    dsimp
    omega

instance instDefCtxVal (V : Type u) : DefCtx V V where
  arity := 1
  encode x _ := x
  decode v := v 0
  encode_decode v := funext fun ⟨i, hi⟩ => by
    have : i = 0 := by omega
    subst this; rfl
  decode_encode _ := rfl

instance instDefCtxFin (V : Type u) (n : Nat) : DefCtx V (Fin n → V) where
  arity := n
  encode xs := xs
  decode v := v
  encode_decode _ := rfl
  decode_encode _ := rfl

instance instDefCtxProd (V : Type u) (α β : Type u) [DefCtx V α] [DefCtx V β] :
    DefCtx V (α × β) where
  arity := DefCtx.arity α + DefCtx.arity β
  encode p := fappend (DefCtx.encode p.1) (DefCtx.encode p.2)
  decode v := (DefCtx.decode (ftake v), DefCtx.decode (fdrop v))
  encode_decode v := by
    dsimp only
    rw [DefCtx.encode_decode, DefCtx.encode_decode, fappend_ftake_fdrop]
  decode_encode p := by
    cases p with
    | mk a b =>
      dsimp only
      rw [ftake_fappend, fdrop_fappend, DefCtx.decode_encode, DefCtx.decode_encode]

variable {V : Type u} [SetTheory V]

/-- First-order definability of a function `F : α → V` over a structured
parameter context `α`. -/
def DefFunCtx {α : Type u} [DefCtx V α] (F : α → V) : Prop :=
  DefFun (DefCtx.arity α) fun v => F (DefCtx.decode v)

/-- First-order definability of a relation `R : α → Prop` over a structured
parameter context `α`. -/
def DefRelCtx {α : Type u} [DefCtx V α] (R : α → Prop) : Prop :=
  DefRel (DefCtx.arity α) fun v => R (DefCtx.decode v)

theorem DefFunCtx.congr {α : Type u} [DefCtx V α] {F G : α → V}
    (hF : DefFunCtx F) (h : ∀ a, F a = G a) : DefFunCtx G :=
  DefFun.congr hF fun v => h (DefCtx.decode v)

theorem DefRelCtx.congr {α : Type u} [DefCtx V α] {R S : α → Prop}
    (hR : DefRelCtx R) (h : ∀ a, R a ↔ S a) : DefRelCtx S :=
  DefRel.congr hR fun v => h (DefCtx.decode v)

/-- Compose a `DefFunCtx` function with a `k`-parameterized context map `T`. -/
theorem DefFunCtx.comp {α : Type u} [DefCtx V α] {k : Nat}
    {F : α → V} {T : (Fin k → V) → α}
    (hF : DefFunCtx F)
    (hT : ∀ i : Fin (DefCtx.arity α), DefFun k fun env => DefCtx.encode (T env) i) :
    DefFun k fun env => F (T env) :=
  (DefFun.comp_tuple hF hT).congr fun env => by rw [DefCtx.decode_encode]

/-- Compose a `DefRelCtx` relation with a `k`-parameterized context map `T`. -/
theorem DefRelCtx.comp {α : Type u} [DefCtx V α] {k : Nat}
    {R : α → Prop} {T : (Fin k → V) → α}
    (hR : DefRelCtx R)
    (hT : ∀ i : Fin (DefCtx.arity α), DefFun k fun env => DefCtx.encode (T env) i) :
    DefRel k fun env => R (T env) :=
  (DefRel.comp_tuple hR hT).congr fun env => by rw [DefCtx.decode_encode]

/-! ### `@[fo_def]` rules for `DefCtx.encode` -/

@[fo_def] theorem DefFun.defCtx_encode_decode_apply {α : Type u} [DefCtx V α] {k : Nat}
    {T : (Fin k → V) → Fin (DefCtx.arity α) → V}
    (hT : ∀ j : Fin (DefCtx.arity α), DefFun k fun env => T env j)
    (i : Fin (DefCtx.arity α)) :
    DefFun k fun env => DefCtx.encode (DefCtx.decode (T env) : α) i :=
  (hT i).congr fun env => by rw [DefCtx.encode_decode]

@[fo_def] theorem DefFun.defCtx_encode_val {k : Nat} {X : (Fin k → V) → V}
    (hX : DefFun k X) (i : Fin 1) :
    DefFun k fun env => DefCtx.encode (X env) i :=
  hX

@[fo_def] theorem DefFun.defCtx_encode_fin {k n : Nat} {T : (Fin k → V) → Fin n → V}
    (hT : ∀ j : Fin n, DefFun k fun env => T env j) (i : Fin n) :
    DefFun k fun env => DefCtx.encode (T env) i :=
  hT i

@[fo_def] theorem DefFun.defCtx_encode_prod {k : Nat} {α β : Type u} [DefCtx V α] [DefCtx V β]
    {A : (Fin k → V) → α} {B : (Fin k → V) → β}
    (hA : ∀ i : Fin (DefCtx.arity α), DefFun k fun env => DefCtx.encode (A env) i)
    (hB : ∀ j : Fin (DefCtx.arity β), DefFun k fun env => DefCtx.encode (B env) j)
    (idx : Fin (DefCtx.arity α + DefCtx.arity β)) :
    DefFun k fun env => DefCtx.encode (A env, B env) idx := by
  change DefFun k fun env => fappend (DefCtx.encode (A env)) (DefCtx.encode (B env)) idx
  unfold fappend
  split
  · exact hA _
  · exact hB _

end ConLeche.SetTheory
