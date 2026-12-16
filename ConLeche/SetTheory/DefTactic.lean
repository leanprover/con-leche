module

public meta import Lean
public import ConLeche.SetTheory.DefAttr
public import ConLeche.SetTheory.Basic
public import ConLeche.SetTheory.Derive.Sigma

/-!
# Deterministic `Lean.Meta` first-order definability tactic (`fo_def`)

Provides:
* Compositional bridge lemmas (`DefRel.comp1`..`comp3`, `comp_tuple`, `comp_fcons*`,
  `ite_dec`, `dite_const`, `let_val`, `listForall`/`listExists`, `getElem?_forall*`,
  `option_exists`).
* First-order definable frames (`DefFrame`) and fixed-length lists (`DefList`) with
  `@[fo_def]` rules so `fo_def` handles `consList`/`prepend`/`List.map`/`List.ofFn`/
  `++`/`take`/`drop`/`dropLast`/`foldl app` automatically.
* A compact, syntax-directed `Lean.Meta` elaborator for `fo_def` shadowing the pure-`Init`
  macro in `Definable.lean` via `(priority := high)` outside `Challenge`'s `Lean`-free closure.

All `Lean.*` imports are `meta import` only; every proof term is kernel-checked.
-/

public section

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ### Compositional bridge lemmas for `fo_def` -/

theorem DefRel.comp1 {k : Nat} {P : V → Prop} {A : (Fin k → V) → V}
    (hP : DefRel 1 fun v => P (v 0)) (hA : DefFun k A) :
    DefRel k fun env => P (A env) :=
  (hP.comp fun _ => hA).congr fun _ => Iff.rfl

theorem DefRel.comp2 {k : Nat} {P : V → V → Prop} {A B : (Fin k → V) → V}
    (hP : DefRel 2 fun v => P (v 0) (v 1)) (hA : DefFun k A) (hB : DefFun k B) :
    DefRel k fun env => P (A env) (B env) :=
  (hP.comp (Gs := fun | ⟨0, _⟩ => A | ⟨1, _⟩ => B) fun
    | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB).congr fun _ => Iff.rfl

theorem DefRel.comp3 {k : Nat} {P : V → V → V → Prop} {A B C : (Fin k → V) → V}
    (hP : DefRel 3 fun v => P (v 0) (v 1) (v 2))
    (hA : DefFun k A) (hB : DefFun k B) (hC : DefFun k C) :
    DefRel k fun env => P (A env) (B env) (C env) :=
  (hP.comp (Gs := fun | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C) fun
    | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC).congr fun _ => Iff.rfl

theorem DefRel.comp_tuple {m k : Nat} {R : (Fin m → V) → Prop}
    {T : (Fin k → V) → (Fin m → V)}
    (hR : DefRel m R) (hT : ∀ i : Fin m, DefFun k fun env => T env i) :
    DefRel k fun env => R (T env) :=
  hR.comp (Gs := fun i env => T env i) hT

theorem DefFun.comp_tuple {m k : Nat} {F : (Fin m → V) → V}
    {T : (Fin k → V) → (Fin m → V)}
    (hF : DefFun m F) (hT : ∀ i : Fin m, DefFun k fun env => T env i) :
    DefFun k fun env => F (T env) :=
  hF.comp (Gs := fun i env => T env i) hT

theorem DefRel.comp_fcons_curry {n k : Nat} {R : V → (Fin n → V) → Prop}
    {G : (Fin k → V) → V} {T : (Fin k → V) → (Fin n → V)}
    (hR : DefRel (n + 1) fun v => R (v 0) (ftail v))
    (hG : DefFun k G) (hT : ∀ i : Fin n, DefFun k fun env => T env i) :
    DefRel k fun env => R (G env) (T env) :=
  (hR.comp (Gs := fun | ⟨0, _⟩ => G | ⟨i + 1, hi⟩ => fun env => T env ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
    fun | ⟨0, _⟩ => hG | ⟨i + 1, hi⟩ => hT ⟨i, Nat.lt_of_succ_lt_succ hi⟩).congr fun _ => Iff.rfl

theorem DefFun.comp_fcons_curry {n k : Nat} {F : V → (Fin n → V) → V}
    {G : (Fin k → V) → V} {T : (Fin k → V) → (Fin n → V)}
    (hF : DefFun (n + 1) fun v => F (v 0) (ftail v))
    (hG : DefFun k G) (hT : ∀ i : Fin n, DefFun k fun env => T env i) :
    DefFun k fun env => F (G env) (T env) :=
  (hF.comp (Gs := fun | ⟨0, _⟩ => G | ⟨i + 1, hi⟩ => fun env => T env ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
    fun | ⟨0, _⟩ => hG | ⟨i + 1, hi⟩ => hT ⟨i, Nat.lt_of_succ_lt_succ hi⟩).congr fun _ => rfl

theorem DefRel.comp_fcons2_curry {n k : Nat} {R : V → V → (Fin n → V) → Prop}
    {G0 G1 : (Fin k → V) → V} {T : (Fin k → V) → (Fin n → V)}
    (hR : DefRel (n + 2) fun v => R (v 0) (v 1) (ftail (ftail v)))
    (hG0 : DefFun k G0) (hG1 : DefFun k G1) (hT : ∀ i : Fin n, DefFun k fun env => T env i) :
    DefRel k fun env => R (G0 env) (G1 env) (T env) :=
  let Gs : Fin (n + 2) → (Fin k → V) → V
    | ⟨0, _⟩ => G0
    | ⟨1, _⟩ => G1
    | ⟨i + 2, hi⟩ => fun env => T env ⟨i, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
  let hGs : ∀ j, DefFun k (Gs j)
    | ⟨0, _⟩ => hG0
    | ⟨1, _⟩ => hG1
    | ⟨i + 2, hi⟩ => hT ⟨i, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
  (hR.comp hGs).congr fun _ => Iff.rfl

theorem DefFun.comp_fcons2_curry {n k : Nat} {F : V → V → (Fin n → V) → V}
    {G0 G1 : (Fin k → V) → V} {T : (Fin k → V) → (Fin n → V)}
    (hF : DefFun (n + 2) fun v => F (v 0) (v 1) (ftail (ftail v)))
    (hG0 : DefFun k G0) (hG1 : DefFun k G1) (hT : ∀ i : Fin n, DefFun k fun env => T env i) :
    DefFun k fun env => F (G0 env) (G1 env) (T env) :=
  let Gs : Fin (n + 2) → (Fin k → V) → V
    | ⟨0, _⟩ => G0
    | ⟨1, _⟩ => G1
    | ⟨i + 2, hi⟩ => fun env => T env ⟨i, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
  let hGs : ∀ j, DefFun k (Gs j)
    | ⟨0, _⟩ => hG0
    | ⟨1, _⟩ => hG1
    | ⟨i + 2, hi⟩ => hT ⟨i, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
  (hF.comp hGs).congr fun _ => rfl

theorem DefRel.let_val {k : Nat} {A : (Fin k → V) → V} {R : V → (Fin k → V) → Prop}
    (hA : DefFun k A) (hR : DefRel (k + 1) fun v => R (v 0) (ftail v)) :
    DefRel k fun env => R (A env) env :=
  DefRel.comp_fcons_curry hR hA DefFun.proj

theorem DefFun.let_val {k : Nat} {A : (Fin k → V) → V} {F : V → (Fin k → V) → V}
    (hA : DefFun k A) (hF : DefFun (k + 1) fun v => F (v 0) (ftail v)) :
    DefFun k fun env => F (A env) env :=
  DefFun.comp_fcons_curry hF hA DefFun.proj

theorem DefFun.uniqueChoice_dec {k : Nat} {R : V → (Fin k → V) → Prop}
    {d : ∀ env, Decidable (ExistsUnique fun y => R y env)}
    (hR : DefRel (k + 1) fun v => R (v 0) (ftail v)) :
    DefFun k fun env =>
      @_root_.dite V (ExistsUnique fun y => R y env) (d env)
        (fun h => Classical.choose h) (fun _ => SetTheory.empty) :=
  (DefFun.uniqueChoice_curry hR).congr fun env => by
    by_cases h : ExistsUnique fun y => R y env <;> simp [h]

theorem DefFun.dite_const {k : Nat} {P : Prop} {d : Decidable P}
    {F : P → (Fin k → V) → V} {G : ¬ P → (Fin k → V) → V}
    (hF : ∀ hp : P, DefFun k (F hp)) (hG : ∀ hnp : ¬ P, DefFun k (G hnp)) :
    DefFun k fun env => @_root_.dite V P d (fun h => F h env) (fun h => G h env) := by
  by_cases hp : P
  · exact (hF hp).congr fun _ => by simp [hp]
  · exact (hG hp).congr fun _ => by simp [hp]

theorem DefRel.dite_const {k : Nat} {P : Prop} {d : Decidable P}
    {Q : P → (Fin k → V) → Prop} {R : ¬ P → (Fin k → V) → Prop}
    (hQ : ∀ hp : P, DefRel k (Q hp)) (hR : ∀ hnp : ¬ P, DefRel k (R hnp)) :
    DefRel k fun env => @_root_.dite Prop P d (fun h => Q h env) (fun h => R h env) := by
  by_cases hp : P
  · exact (hQ hp).congr fun _ => by simp [hp]
  · exact (hR hp).congr fun _ => by simp [hp]

theorem DefFun.ite_const {k : Nat} {P : Prop} {d : Decidable P}
    {F G : (Fin k → V) → V}
    (hF : P → DefFun k F) (hG : ¬ P → DefFun k G) :
    DefFun k fun env => @_root_.ite V P d (F env) (G env) := by
  by_cases hp : P
  · exact (hF hp).congr fun _ => by simp [hp]
  · exact (hG hp).congr fun _ => by simp [hp]

theorem DefRel.ite_const {k : Nat} {P : Prop} {d : Decidable P}
    {Q R : (Fin k → V) → Prop}
    (hQ : P → DefRel k Q) (hR : ¬ P → DefRel k R) :
    DefRel k fun env => @_root_.ite Prop P d (Q env) (R env) := by
  by_cases hp : P
  · exact (hQ hp).congr fun _ => by simp [hp]
  · exact (hR hp).congr fun _ => by simp [hp]

theorem DefRel.and_const_left {k : Nat} {P : Prop} {Q : (Fin k → V) → Prop}
    (hQ : P → DefRel k Q) : DefRel k fun env => P ∧ Q env := by
  by_cases hp : P
  · exact (hQ hp).congr fun _ => by simp [hp]
  · exact DefRel.false.congr fun _ => by simp [hp]

theorem DefRel.and_const_right {k : Nat} {P : (Fin k → V) → Prop} {Q : Prop}
    (hP : Q → DefRel k P) : DefRel k fun env => P env ∧ Q := by
  by_cases hq : Q
  · exact (hP hq).congr fun _ => by simp [hq]
  · exact DefRel.false.congr fun _ => by simp [hq]

theorem DefRel.imp_const_left {k : Nat} {P : Prop} {Q : (Fin k → V) → Prop}
    (hQ : P → DefRel k Q) : DefRel k fun env => P → Q env := by
  by_cases hp : P
  · exact (hQ hp).congr fun _ => by simp [hp]
  · exact DefRel.true.congr fun _ => by simp [hp]

theorem DefRel.depFinExists_lt {k : Nat} (n : Nat)
    {P : (i : Nat) → i < n → (Fin k → V) → Prop}
    (hP : ∀ i (hi : i < n), DefRel k (P i hi)) :
    DefRel k fun env => ∃ i, ∃ hi : i < n, P i hi env :=
  (DefRel.finExists fun i : Fin n => hP i.val i.isLt).congr fun _ =>
    ⟨fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem DefRel.depFinForall_lt {k : Nat} (n : Nat)
    {P : (i : Nat) → i < n → (Fin k → V) → Prop}
    (hP : ∀ i (hi : i < n), DefRel k (P i hi)) :
    DefRel k fun env => ∀ i (hi : i < n), P i hi env :=
  (DefRel.finForall fun i : Fin n => hP i.val i.isLt).congr fun _ =>
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

theorem DefFun.option_casesOn {α : Type _} {k : Nat} (o : Option α)
    {F0 : (Fin k → V) → V} {F1 : α → (Fin k → V) → V}
    (h0 : o = none → DefFun k F0) (h1 : ∀ a, o = some a → DefFun k (F1 a)) :
    DefFun k fun env => Option.casesOn (motive := fun _ => V) o (F0 env) (fun a => F1 a env) := by
  cases o with
  | none => exact h0 rfl
  | some a => exact h1 a rfl

theorem DefRel.option_casesOn {α : Type _} {k : Nat} (o : Option α)
    {R0 : (Fin k → V) → Prop} {R1 : α → (Fin k → V) → Prop}
    (h0 : o = none → DefRel k R0) (h1 : ∀ a, o = some a → DefRel k (R1 a)) :
    DefRel k fun env => Option.casesOn (motive := fun _ => Prop) o (R0 env) (fun a => R1 a env) := by
  cases o with
  | none => exact h0 rfl
  | some a => exact h1 a rfl

theorem DefFun.bool_casesOn {k : Nat} (b : Bool)
    {F0 F1 : (Fin k → V) → V}
    (h0 : b = Bool.false → DefFun k F0) (h1 : b = Bool.true → DefFun k F1) :
    DefFun k fun env => Bool.casesOn (motive := fun _ => V) b (F0 env) (F1 env) := by
  cases b with
  | false => exact h0 rfl
  | true => exact h1 rfl

theorem DefRel.bool_casesOn {k : Nat} (b : Bool)
    {R0 R1 : (Fin k → V) → Prop}
    (h0 : b = Bool.false → DefRel k R0) (h1 : b = Bool.true → DefRel k R1) :
    DefRel k fun env => Bool.casesOn (motive := fun _ => Prop) b (R0 env) (R1 env) := by
  cases b with
  | false => exact h0 rfl
  | true => exact h1 rfl

@[fo_def] theorem DefFun.fcons_apply {k n : Nat}
    {A : (Fin k → V) → V} {T : (Fin k → V) → (Fin n → V)}
    (hA : DefFun k A) (hT : ∀ j : Fin n, DefFun k fun env => T env j) (i : Fin (n + 1)) :
    DefFun k fun env => fcons (A env) (T env) i := by
  rcases i with ⟨_ | j, hi⟩
  · exact hA
  · exact hT ⟨j, Nat.lt_of_succ_lt_succ hi⟩

theorem DefRel.listForall {α : Type _} {k : Nat} :
    ∀ (l : List α) {R : α → (Fin k → V) → Prop},
      (∀ x ∈ l, DefRel k (R x)) → DefRel k fun env => ∀ x ∈ l, R x env
  | [], _, _ => (DefRel.true (V := V)).congr fun _ => by simp
  | a :: l, _, hR =>
    ((hR a (by simp)).and (DefRel.listForall l fun x hx => hR x (by simp [hx]))).congr fun _ => by simp

theorem DefRel.listExists {α : Type _} {k : Nat} :
    ∀ (l : List α) {R : α → (Fin k → V) → Prop},
      (∀ x ∈ l, DefRel k (R x)) → DefRel k fun env => ∃ x ∈ l, R x env
  | [], _, _ => (DefRel.false (V := V)).congr fun _ => by simp
  | a :: l, _, hR =>
    ((hR a (by simp)).or (DefRel.listExists l fun x hx => hR x (by simp [hx]))).congr fun _ => by simp

theorem DefRel.getElem?_forall1 {α : Type _} {k : Nat} (o : Option α)
    {P : α → (Fin k → V) → Prop} (hP : ∀ a, o = some a → DefRel k (P a)) :
    DefRel k fun env => ∀ a, o = some a → P a env := by
  cases o with
  | none => exact DefRel.true.congr fun _ => by simp
  | some a => exact (hP a rfl).congr fun _ => by simp

theorem DefRel.getElem?_forall {α : Type _} {k : Nat} (l : List α)
    {P : Nat → α → (Fin k → V) → Prop}
    (hP : ∀ (i : Nat) (a : α), l[i]? = some a → DefRel k (P i a)) :
    DefRel k fun env => ∀ (i : Nat) (a : α), l[i]? = some a → P i a env :=
  (DefRel.finForall_lt (n := l.length) fun i _ =>
    DefRel.getElem?_forall1 l[i]? fun a ha => hP i a ha).congr fun _ =>
    ⟨fun h i a ha => h i (List.getElem?_eq_some_iff.mp ha).1 a ha, fun h i _ a ha => h i a ha⟩

theorem DefRel.option_exists {α : Type _} {k : Nat} (o : Option α)
    {P : α → (Fin k → V) → Prop} (hP : ∀ a, o = some a → DefRel k (P a)) :
    DefRel k fun env => ∃ a, o = some a ∧ P a env := by
  cases o with
  | none => exact DefRel.false.congr fun _ => by simp
  | some a => exact (hP a rfl).congr fun _ => by simp

theorem DefFun.proj_eq {k : Nat} {F : (Fin k → V) → V} (i : Fin k)
    (h : ∀ env, env i = F env) : DefFun k F :=
  (DefFun.proj i).congr h

/-! ### First-order definable frames (`DefFrame`) and fixed-length lists (`DefList`) -/

/-- A `k`-parameterized frame `ρ : (Fin k → V) → Nat → V` is first-order definable if
every slot `i : Nat` is `DefFun k (fun env => ρ env i)`. -/
structure DefFrame (k : Nat) (ρ : (Fin k → V) → Nat → V) : Prop where
  slot : ∀ i : Nat, DefFun k fun env => ρ env i

theorem DefFrame.const {k : Nat} (ρ : Nat → V) : DefFrame k fun _ => ρ :=
  ⟨fun i => DefFun.const (ρ i)⟩

theorem DefFrame.at {k : Nat} {ρ : (Fin k → V) → Nat → V} (hρ : DefFrame k ρ) (i : Nat) :
    DefFun k fun env => ρ env i := hρ.slot i

theorem DefFrame.comp_tuple {m k : Nat} {ρ : (Fin m → V) → Nat → V}
    {T : (Fin k → V) → (Fin m → V)}
    (hρ : DefFrame m ρ) (hT : ∀ i : Fin m, DefFun k fun env => T env i) :
    DefFrame k fun env => ρ (T env) :=
  ⟨fun j => DefFun.comp_tuple (hρ.slot j) hT⟩

/-- A `k`-parameterized fixed-length list `L : (Fin k → V) → List V` is first-order
definable of length `n` if every `(L env).length = n` and each element `i < n` is `DefFun k`. -/
structure DefList (k n : Nat) (L : (Fin k → V) → List V) : Prop where
  length : ∀ env, (L env).length = n
  getD : ∀ i, i < n → DefFun k fun env => (L env).getD i empty

theorem DefList.const {k : Nat} (xs : List V) : DefList k xs.length fun _ => xs :=
  ⟨fun _ => rfl, fun _ _ => DefFun.const _⟩

@[fo_def] theorem DefList.nil {k : Nat} : DefList (V := V) k 0 fun _ => [] :=
  DefList.const []

@[fo_def] theorem DefList.cons {k n : Nat} {A : (Fin k → V) → V} {L : (Fin k → V) → List V}
    (hA : DefFun k A) (hL : DefList k n L) :
    DefList k (n + 1) fun env => A env :: L env :=
  ⟨fun env => by simp [hL.1 env], fun
    | 0, _ => hA
    | i + 1, hi => hL.2 i (Nat.lt_of_succ_lt_succ hi)⟩

@[fo_def] theorem DefList.append {k n1 n2 : Nat} {L1 L2 : (Fin k → V) → List V}
    (h1 : DefList k n1 L1) (h2 : DefList k n2 L2) :
    DefList k (n1 + n2) fun env => L1 env ++ L2 env := by
  refine ⟨fun env => by simp [h1.1 env, h2.1 env], fun i hi => ?_⟩
  by_cases hi1 : i < n1
  · exact (h1.2 i hi1).congr fun env => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h1.1 env]; exact hi1)]
  · exact (h2.2 (i - n1) (by omega)).congr fun env => by
      have hle : (L1 env).length ≤ i := by rw [h1.1 env]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, h1.1 env]

@[fo_def] theorem DefList.ofFn {k n : Nat} {As : (Fin k → V) → Fin n → V}
    (hAs : ∀ i : Fin n, DefFun k fun env => As env i) :
    DefList k n fun env => List.ofFn (As env) :=
  ⟨fun _ => List.length_ofFn, fun i hi =>
    (hAs ⟨i, hi⟩).congr fun env => by simp [List.getD_eq_getElem?_getD, hi]⟩

@[fo_def] theorem DefList.take {k n : Nat} (m : Nat) {L : (Fin k → V) → List V}
    (hL : DefList k n L) : DefList k (min m n) fun env => (L env).take m :=
  ⟨fun env => by simp [hL.1 env], fun i hi =>
    (hL.2 i (by omega)).congr fun env => by
      simp [List.getD_eq_getElem?_getD, show i < m by omega]⟩

@[fo_def] theorem DefList.drop {k n : Nat} (m : Nat) {L : (Fin k → V) → List V}
    (hL : DefList k n L) : DefList k (n - m) fun env => (L env).drop m :=
  ⟨fun env => by simp [hL.1 env], fun i hi =>
    (hL.2 (m + i) (by omega)).congr fun env => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]⟩

@[fo_def] theorem DefList.dropLast {k n : Nat} {L : (Fin k → V) → List V}
    (hL : DefList k n L) : DefList k (n - 1) fun env => (L env).dropLast :=
  ⟨fun env => by simp [hL.1 env], fun i hi =>
    (hL.2 i (by omega)).congr fun env => by
      have h1 : i < (L env).dropLast.length := by rw [List.length_dropLast, hL.1 env]; omega
      have h2 : i < (L env).length := by rw [hL.1 env]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]⟩

@[fo_def] theorem DefList.reverse {k n : Nat} {L : (Fin k → V) → List V}
    (hL : DefList k n L) : DefList k n fun env => (L env).reverse :=
  ⟨fun env => by simp [hL.1 env], fun i hi =>
    (hL.2 (n - 1 - i) (by omega)).congr fun env => by
      have h1 : i < (L env).reverse.length := by rw [List.length_reverse, hL.1 env]; exact hi
      have h2 : n - 1 - i < (L env).length := by rw [hL.1 env]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some, List.getElem_reverse, hL.1 env]⟩

@[fo_def] theorem DefList.replicate {k : Nat} (n : Nat) {A : (Fin k → V) → V}
    (hA : DefFun k A) : DefList k n fun env => List.replicate n (A env) :=
  ⟨fun _ => List.length_replicate, fun i hi =>
    hA.congr fun env => by
      simp [List.getD_eq_getElem?_getD, hi]⟩

@[fo_def] theorem DefList.map {α : Type _} {k : Nat} (l : List α)
    {F : α → (Fin k → V) → V} (hF : ∀ x ∈ l, DefFun k (F x)) :
    DefList k l.length fun env => l.map (fun x => F x env) :=
  ⟨fun _ => by simp, fun i hi =>
    (hF l[i] (List.getElem_mem hi)).congr fun env => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩

@[fo_def] theorem DefList.map_range {k : Nat} (n : Nat)
    {F : Nat → (Fin k → V) → V} (hF : ∀ i, i < n → DefFun k (F i)) :
    DefList k n fun env => (List.range n).map (fun i => F i env) := by
  have h := DefList.map (List.range n) fun i hi => hF i (List.mem_range.mp hi)
  rwa [List.length_range] at h

@[fo_def] theorem DefFun.list_getD_apply {k n : Nat} (i : Nat)
    {L : (Fin k → V) → List V} {D : (Fin k → V) → V}
    (hL : DefList k n L) (hD : DefFun k D) :
    DefFun k fun env => (L env).getD i (D env) := by
  by_cases hi : i < n
  · exact (hL.2 i hi).congr fun env => by
      have hlt : i < (L env).length := by rw [hL.1 env]; exact hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  · exact hD.congr fun env => by
      have hge : (L env).length ≤ i := by rw [hL.1 env]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

@[fo_def] theorem DefFun.list_getElem_apply {k n : Nat} (i : Nat)
    {L : (Fin k → V) → List V} (hL : DefList k n L)
    (hi : ∀ env, i < (L env).length) :
    DefFun k fun env => (L env)[i]'(hi env) :=
  (hL.2 i (by have := hi (fun _ => SetTheory.empty); rwa [hL.1] at this)).congr fun env => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi env)]

@[fo_def] theorem DefFun.foldl_app_list {k : Nat} :
    ∀ {n : Nat} {F : (Fin k → V) → V} {L : (Fin k → V) → List V},
      DefFun k F → DefList k n L → DefFun k fun env => (L env).foldl app (F env)
  | 0, _, L, hF, hL => hF.congr fun env => by
      rw [List.eq_nil_of_length_eq_zero (hL.1 env)]; rfl
  | n + 1, F, L, hF, hL =>
    (DefFun.foldl_app_list (n := n) (F := fun env => app (F env) ((L env).getD 0 SetTheory.empty))
      (L := fun env => (L env).drop 1)
      (DefFun.app_apply hF (hL.2 0 (Nat.zero_lt_succ n)))
      (DefList.drop 1 hL)).congr fun env => by
        cases h : L env with
        | nil => have := hL.1 env; simp [h] at this
        | cons a as => simp

end ConLeche.SetTheory

end

/-! ### Deterministic `MetaM` engine -/

public meta section

namespace ConLeche.SetTheory.DefTactic

open Lean Meta Elab Tactic

/-- Extra user-supplied hints passed via `fo_def [h1, h2, myDef]`. -/
structure FoDefCtx where
  extraFunConsts : Array Name := #[]
  extraRelConsts : Array Name := #[]
  extraFrameConsts : Array Name := #[]
  extraListConsts : Array Name := #[]
  extraWrapConsts : Array Name := #[]
  extraFun : Array Expr := #[]
  extraRel : Array Expr := #[]
  extraFrame : Array Expr := #[]
  extraList : Array Expr := #[]
  extraWrap : Array Expr := #[]
  unfoldConsts : Array Name := #[]
  maxDepth : Nat := 80
  deriving Inhabited

/-- Try to normalize `ftail`/`ftake`/`fdrop`/`fcons` around `env` to `env idx`. -/
private partial def reduceEnvAccess (envId : FVarId) (e : Expr) : MetaM (Option Expr) := do
  let e := cleanHead e
  let .app fn idx := e | return none
  let fn := cleanHead fn
  if fn == .fvar envId then
    return if !idx.containsFVar envId then some idx else none
  let some c := fn.getAppFn.constName? | return none
  if c == ``ConLeche.ftail || c == `ConLeche.SetTheory.ftake || c == `ConLeche.SetTheory.fdrop then
    if let some fn' ← unfoldDefinition? fn then
      return ← reduceEnvAccess envId (cleanHead (.app fn' idx))
    if let some e' ← unfoldDefinition? e then
      return ← reduceEnvAccess envId e'
  if c == ``ConLeche.fcons then
    let fargs := fn.getAppArgs
    if fargs.size == 4 then
      let idxW ← whnfR idx
      if idxW.isAppOfArity ``OfNat.ofNat 3 || idxW.isAppOfArity ``Fin.mk 2 then
        if (← getNatValue? (← mkAppM ``Fin.val #[idx])) == some 0 then
          return ← reduceEnvAccess envId fargs[2]!
      if idxW.isAppOfArity ``Fin.succ 2 then
        return ← reduceEnvAccess envId (.app fargs[3]! idxW.getAppArgs[1]!)
      if let .reduced e' ← reduceMatcher? e then
        if e' != e then return ← reduceEnvAccess envId e'
  return none

private def tryApply (mvarId : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try return some (← mvarId.apply e)
  catch _ => restoreState s; return none

private def abstractSlots (envId : FVarId) (slots : Array (Expr × Expr)) (body : Expr) :
    MetaM (Option Expr) := do
  let mut cur := body
  for (pat, fvar) in slots do
    cur := (← kabstract cur pat).instantiate1 fvar
  return if cur.containsFVar envId then none else some cur

private def mkAppOptWithMVars (declName : Name) (optArgs : Array (Option Expr)) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels declName
  let (mvars, _, _) ← forallMetaTelescopeReducing (← inferType c) (some optArgs.size)
  if mvars.size < optArgs.size then
    throwError "mkAppOptWithMVars: {declName} has only {mvars.size} args, expected {optArgs.size}"
  for i in [:optArgs.size] do
    if let some e := optArgs[i]! then
      if !(← isDefEq mvars[i]! e) then
        throwError "mkAppOptWithMVars: argument {i} of {declName} mismatch"
  return mkAppN c mvars

private def splitNatAdd? (e : Expr) : Option (Expr × Expr) :=
  let e := cleanHead e
  if e.isAppOfArity ``HAdd.hAdd 6 then some (e.getAppArgs[4]!, e.getAppArgs[5]!)
  else if e.isAppOfArity ``Nat.add 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else if e.isAppOfArity ``Nat.succ 1 then some (e.getAppArgs[0]!, mkNatLit 1)
  else none

private def unassignedMVars (mvars : Array Expr) : MetaM (List MVarId) := do
  let mut extra : List MVarId := []
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then extra := extra ++ [mv.mvarId!]
  return extra

/-- Abstract `n` fixed slots `v 0, ..., v (n-1)` from `fnExpr` via `kabstract`. -/
private def abstractFinSlots (vType kExpr fnExpr : Expr) (n : Nat) : MetaM (Option Expr) := do
  let finK ← mkAppM ``Fin #[kExpr]
  let rec go (rem idx : Nat) (vVar : Expr) (fvars : Array Expr) (slots : Array (Expr × Expr))
      (body : Expr) : MetaM (Option Expr) := do
    match rem with
    | 0 =>
      let some b' ← abstractSlots vVar.fvarId! slots body | return none
      return some (← mkLambdaFVars fvars b')
    | rem' + 1 =>
      withLocalDeclD (Name.mkSimple s!"x{idx}") vType fun xi => do
        let pi := Expr.app vVar (← mkNumeral finK idx)
        go rem' (idx + 1) vVar (fvars.push xi) (slots.push (pi, xi)) body
  withLocalDeclD `v (← mkArrow finK vType) fun vVar => do
    let body := match fnExpr with | .lam _ _ b _ => b.instantiate1 vVar | _ => .app fnExpr vVar
    go n 0 vVar #[] #[] body

/-- Apply a bridge (`comp1`..`comp3`, `comp_fcons*`, `comp_fappend_curry`, `comp_tuple`) to `cand`. -/
private def tryApplyBridged (mvarId : MVarId) (bname : Name) (cand : Expr)
    (absKind : Nat := 0) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType cand)
    let candApp := mkAppN cand mvars
    let cargs := (← whnfR concl).getAppArgs
    if cargs.size < 4 then restoreState s; return none
    let (vType, stInst, kExpr, fnExpr) := (cargs[0]!, cargs[1]!, cargs[2]!, cleanHead cargs[3]!)
    let appBody (vVar : Expr) := match fnExpr with | .lam _ _ b _ => b.instantiate1 vVar | _ => .app fnExpr vVar
    let bridged ←
      match absKind with
      | 1 | 2 | 3 => do
        let some absFn ← abstractFinSlots vType kExpr fnExpr absKind | do restoreState s; return none
        let mut optArgs : Array (Option Expr) := #[some vType, some stInst, none, some absFn]
        for _ in [:absKind] do optArgs := optArgs.push none
        mkAppOptWithMVars bname (optArgs.push (some candApp))
      | 4 => do
        let some (nExpr, oneExpr) := splitNatAdd? kExpr | do restoreState s; return none
        if (← getNatValue? oneExpr) != some 1 then restoreState s; return none
        let finK ← mkAppM ``Fin #[kExpr]
        let vecTy ← mkArrow (← mkAppM ``Fin #[nExpr]) vType
        let absFn? ← withLocalDeclD `v (← mkArrow finK vType) fun vVar =>
          withLocalDeclD `x vType fun xVar => withLocalDeclD `xs vecTy fun xsVar => do
            let p0 := Expr.app vVar (← mkNumeral finK 0)
            let pTail ← mkAppOptM ``ConLeche.ftail #[some vType, some nExpr, some vVar]
            let some b' ← abstractSlots vVar.fvarId! #[(pTail, xsVar), (p0, xVar)] (appBody vVar) | return none
            return some (← mkLambdaFVars #[xVar, xsVar] b')
        let some absFn := absFn? | do restoreState s; return none
        mkAppOptWithMVars bname #[some vType, some stInst, some nExpr, none, some absFn, none, none, some candApp]
      | 5 => do
        let some (nExpr, dExpr) := splitNatAdd? kExpr | do restoreState s; return none
        let finK ← mkAppM ``Fin #[kExpr]
        let ty1 ← mkArrow (← mkAppM ``Fin #[nExpr]) vType
        let ty2 ← mkArrow (← mkAppM ``Fin #[dExpr]) vType
        let absFn? ← withLocalDeclD `v (← mkArrow finK vType) fun vVar =>
          withLocalDeclD `xs ty1 fun xsVar => withLocalDeclD `ys ty2 fun ysVar => do
            let pTake ← mkAppOptM `ConLeche.SetTheory.ftake #[some vType, some nExpr, some dExpr, some vVar]
            let pDrop ← mkAppOptM `ConLeche.SetTheory.fdrop #[some vType, some nExpr, some dExpr, some vVar]
            let some b' ← abstractSlots vVar.fvarId! #[(pTake, xsVar), (pDrop, ysVar)] (appBody vVar) | return none
            return some (← mkLambdaFVars #[xsVar, ysVar] b')
        let some absFn := absFn? | do restoreState s; return none
        mkAppOptWithMVars bname #[some vType, some stInst, some nExpr, some dExpr, none, some absFn, none, none, some candApp]
      | 6 => do
        let nExpr? : Option Expr ←
          match splitNatAdd? kExpr with
          | some (a, b) =>
            if (← getNatValue? b) == some 2 then pure (some a)
            else if (← getNatValue? b) == some 1 then
              match splitNatAdd? a with
              | some (a', b') => pure (if (← getNatValue? b') == some 1 then some a' else none)
              | none => pure none
            else pure none
          | none => pure none
        let some nExpr := nExpr? | do restoreState s; return none
        let finK ← mkAppM ``Fin #[kExpr]
        let vecTy ← mkArrow (← mkAppM ``Fin #[nExpr]) vType
        let nPlus1 ← mkAppM ``HAdd.hAdd #[nExpr, mkNatLit 1]
        let absFn? ← withLocalDeclD `v (← mkArrow finK vType) fun vVar =>
          withLocalDeclD `x0 vType fun x0Var => withLocalDeclD `x1 vType fun x1Var =>
          withLocalDeclD `xs vecTy fun xsVar => do
            let p0 := Expr.app vVar (← mkNumeral finK 0)
            let p1 := Expr.app vVar (← mkNumeral finK 1)
            let pTail1 ← mkAppOptM ``ConLeche.ftail #[some vType, some nPlus1, some vVar]
            let pTail2 ← mkAppOptM ``ConLeche.ftail #[some vType, some nExpr, some pTail1]
            let some b' ← abstractSlots vVar.fvarId! #[(pTail2, xsVar), (p1, x1Var), (p0, x0Var)] (appBody vVar) | return none
            return some (← mkLambdaFVars #[x0Var, x1Var, xsVar] b')
        let some absFn := absFn? | do restoreState s; return none
        mkAppOptWithMVars bname #[some vType, some stInst, some nExpr, none, some absFn, none, none, none, some candApp]
      | _ =>
        mkAppOptWithMVars bname #[some vType, some stInst, some kExpr, none, some fnExpr, none, some candApp]
    let gs ← mvarId.apply bridged
    return some (gs ++ (← unassignedMVars mvars))
  catch _ => restoreState s; return none

private def reduceProdProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    let sub := cleanHead sub
    if let .fvar fid := sub.getAppFn then
      if let some val := (← fid.getDecl).value? then
        return .visit (cleanHead (mkAppN val sub.getAppArgs))
    return .continue) (post := fun sub => do
    let sub := cleanHead sub
    let fn := sub.getAppFn
    let args := sub.getAppArgs
    if let .proj ``Prod idx s := fn then
      let s := cleanHead s
      if s.isAppOfArity ``Prod.mk 4 then
        return .done (cleanHead (mkAppN s.getAppArgs[2 + idx]! args))
    if (fn.isConstOf ``Prod.fst || fn.isConstOf ``Prod.snd) && args.size ≥ 3 then
      let s := cleanHead args[2]!
      if s.isAppOfArity ``Prod.mk 4 then
        let projVal := s.getAppArgs[if fn.isConstOf ``Prod.fst then 2 else 3]!
        return .done (cleanHead (mkAppN projVal (args.extract 3 args.size)))
    if let .reduced sub' ← reduceMatcher? sub then
      if sub' != sub then return .done (cleanHead sub')
    return .done sub)

private partial def expandDefCtx (vType ctxTy : Expr) :
    MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let ctxTyW ← whnfR ctxTy
  if ctxTyW.isAppOfArity ``PUnit 0 then
    return some (mkNatLit 0, fun _ => pure (mkConst ``PUnit.unit ctxTyW.getAppFn.constLevels!))
  if ← isDefEq ctxTyW vType then
    return some (mkNatLit 1, fun v => do
      return Expr.app v (← mkNumeral (← mkAppM ``Fin #[mkNatLit 1]) 0))
  if let .forallE _ dom cod _ := ctxTyW then
    if !cod.hasLooseBVars && dom.isAppOfArity ``Fin 1 then
      if ← isDefEq cod vType then
        return some (dom.getAppArgs[0]!, pure)
  if ctxTyW.isAppOfArity ``Prod 2 then
    let some (ka, decA) ← expandDefCtx vType ctxTyW.getAppArgs[0]! | return none
    let some (kb, decB) ← expandDefCtx vType ctxTyW.getAppArgs[1]! | return none
    return some (← mkAppM ``HAdd.hAdd #[ka, kb], fun v => do
      let ea ← decA (← mkAppOptM `ConLeche.SetTheory.ftake #[some vType, some ka, some kb, some v])
      let eb ← decB (← mkAppOptM `ConLeche.SetTheory.fdrop #[some vType, some ka, some kb, some v])
      mkAppM ``Prod.mk #[ea, eb])
  return none

private partial def mkCtxTupleFun (envTy ctxTy : Expr) : MetaM Expr := do
  let ctxTyW ← whnfR ctxTy
  if ctxTyW.isAppOfArity ``PUnit 0 then
    return Expr.lam `env envTy (mkConst ``PUnit.unit ctxTyW.getAppFn.constLevels!) .default
  if ctxTyW.isAppOfArity ``Prod 2 then
    let fa ← mkCtxTupleFun envTy ctxTyW.getAppArgs[0]!
    let fb ← mkCtxTupleFun envTy ctxTyW.getAppArgs[1]!
    return ← withLocalDeclD `env envTy fun envVar => do
      mkLambdaFVars #[envVar] (← mkAppM ``Prod.mk #[cleanHead (.app fa envVar), cleanHead (.app fb envVar)])
  mkFreshExprMVar (← mkArrow envTy ctxTy)

private def tryApplyBridgedCtx (mvarId : MVarId) (isFun : Bool) (cand : Expr) :
    MetaM (Option (List MVarId)) := do
  let bname := if isFun then `ConLeche.SetTheory.DefFunCtx.comp else `ConLeche.SetTheory.DefRelCtx.comp
  if !(← getEnv).contains bname then return none
  let s ← saveState
  try
    let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType cand)
    let conclW ← whnfR concl
    let wantC := if isFun then `ConLeche.SetTheory.DefFunCtx else `ConLeche.SetTheory.DefRelCtx
    let cargs := conclW.getAppArgs
    if !conclW.isAppOf wantC || cargs.size < 5 then restoreState s; return none
    let gargs := (← whnfR (← instantiateMVars (← mvarId.getType))).getAppArgs
    if gargs.size < 4 then restoreState s; return none
    let envTy ← mkArrow (← mkAppM ``Fin #[gargs[2]!]) cargs[0]!
    let tFun ← mkCtxTupleFun envTy cargs[2]!
    let bridged ← mkAppOptWithMVars bname
      #[some cargs[0]!, some cargs[1]!, some cargs[2]!, some cargs[3]!, some gargs[2]!,
        some (cleanHead cargs[4]!), some tFun, some (mkAppN cand mvars)]
    let gs ← mvarId.apply bridged
    return some (gs ++ (← unassignedMVars mvars))
  catch _ => restoreState s; return none

private def tryDischargeSideGoal (mvarId : MVarId) : MetaM Bool := do
  if ← mvarId.isAssigned then return true
  mvarId.withContext do
    for act in [
      (do if ← mvarId.assumptionCore then return true else return false),
      (do mvarId.refl; return true),
      (do let (_, m') ← mvarId.intros; m'.assumptionCore)
    ] do
      let s ← saveState
      try
        if ← act then return true
        restoreState s
      catch _ => restoreState s
    let tyW ← whnfR (← instantiateMVars (← mvarId.getType))
    if tyW.isAppOf ``LT.lt || tyW.isAppOf ``LE.le || tyW.isAppOf ``Eq || tyW.isAppOf ``Ne then
      let s ← saveState
      try
        Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList mvarId {}
        if ← mvarId.isAssigned then return true
        restoreState s
      catch _ => restoreState s
    return false

private def isDefGoal (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let some c := (← whnfR body).getAppFn.constName? | return false
    return c == ``ConLeche.SetTheory.DefFun || c == ``ConLeche.SetTheory.DefRel
        || c == ``ConLeche.SetTheory.DefPred
        || c == `ConLeche.SetTheory.DefFunCtx || c == `ConLeche.SetTheory.DefRelCtx
        || c == ``ConLeche.SetTheory.DefFrame || c == ``ConLeche.SetTheory.DefList
        || c == `ConLeche.SetTheory.DefTupleOp || c == `ConLeche.Model.DefHoleFn
        || c == `ConLeche.Semantics.DefBound
        || c == `ConLeche.SetTheory.Tower.DefTeleS
        || c == `ConLeche.SetTheory.Tower.DefListFun
        || c == `ConLeche.SetTheory.Tower.DefListTeleS
        || c == ``And || c == ``True
        || c == ``ConLeche.SetTheory.HasImage || c == ``ConLeche.SetTheory.HasSep
        || c == ``ConLeche.SetTheory.HasGraph || c == ``ConLeche.SetTheory.HasSigmaPairs
        || c == ``ConLeche.SetTheory.DefFunOn || c == ``ConLeche.SetTheory.DefPredOn

private def tryApplyDefCandidate (mvarId : MVarId) (kind : RuleKind) (cand : Expr) :
    MetaM (Option (List MVarId)) := do
  let cand ←
    if kind == .defFun && (← whnfR (← inferType cand)).isAppOf ``DefFrame then
      mkAppM ``DefFrame.at #[cand]
    else pure cand
  if let some gs ← tryApply mvarId cand then return some gs
  if kind == .defFrame then
    if let some gs ← tryApplyBridged mvarId ``ConLeche.SetTheory.DefFrame.comp_tuple cand then
      return some gs
    return none
  if kind != .defFun && kind != .defRel then return none
  let isFun := kind == .defFun
  if let some gs ← tryApplyBridgedCtx mvarId isFun cand then return some gs
  let (kNat?, usesT2, usesT, usesTD) ← forallTelescopeReducing (← inferType cand) fun _ body => do
    let args := (← whnfR body).getAppArgs
    if args.size < 4 then return (none, false, false, false)
    let kNat? ← getNatValue? args[2]!
    let (u2, u1, uTD) ← lambdaTelescope args[3]! fun xs fb => do
      if xs.isEmpty then return (false, false, false)
      return (fb.find? (fun e => e.isAppOf ``ConLeche.ftail && e.getAppArgs.any (·.isAppOf ``ConLeche.ftail)) |>.isSome,
              fb.find? (·.isConstOf ``ConLeche.ftail) |>.isSome,
              (fb.find? (·.isConstOf `ConLeche.SetTheory.ftake) |>.isSome)
                || (fb.find? (·.isConstOf `ConLeche.SetTheory.fdrop) |>.isSome))
    return (kNat?, u2, u1, uTD)
  let bridgeInfo? : Option (Name × Nat) :=
    match isFun, kNat? with
    | true, some 1 => some (``DefFun.comp1, 1) | true, some 2 => some (``DefFun.comp2, 2)
    | true, some 3 => some (``DefFun.comp3, 3) | false, some 1 => some (``DefRel.comp1, 1)
    | false, some 2 => some (``DefRel.comp2, 2) | false, some 3 => some (``DefRel.comp3, 3)
    | _, _ => none
  if let some (bn, ak) := bridgeInfo? then
    if let some gs ← tryApplyBridged mvarId bn cand ak then return some gs
  if usesT2 then
    let bn := if isFun then ``DefFun.comp_fcons2_curry else ``DefRel.comp_fcons2_curry
    if let some gs ← tryApplyBridged mvarId bn cand 6 then return some gs
  if usesT then
    let bn := if isFun then ``DefFun.comp_fcons_curry else ``DefRel.comp_fcons_curry
    if let some gs ← tryApplyBridged mvarId bn cand 4 then return some gs
  if usesTD then
    let bn := if isFun then `ConLeche.SetTheory.DefFun.comp_fappend_curry else `ConLeche.SetTheory.DefRel.comp_fappend_curry
    if (← getEnv).contains bn then
      if let some gs ← tryApplyBridged mvarId bn cand 5 then return some gs
  let tname := if isFun then ``DefFun.comp_tuple else ``DefRel.comp_tuple
  tryApplyBridged mvarId tname cand

private def matchingLocalHyps (kind : RuleKind) (headConst? : Option Name) : MetaM (Array Expr) := do
  let mut matched := #[]
  let mut generic := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if let some (rkind, hc) ← classifyRuleType ldecl.type then
      if (rkind == kind || (rkind == .defFrame && kind == .defFun)) && headConst? == some hc then
        matched := matched.push ldecl.toExpr
    else
      let ok ← forallTelescopeReducing ldecl.type fun _ body => do
        let some c := (← whnfR body).getAppFn.constName? | return false
        return match kind with
        | .defFun => c == ``DefFun || c == `ConLeche.SetTheory.DefFunCtx || c == ``DefFrame
        | .defRel => c == ``DefRel || c == `ConLeche.SetTheory.DefRelCtx
        | .defFrame => c == ``DefFrame
        | .defList => c == ``DefList
        | .wrapper => false
      if ok then generic := generic.push ldecl.toExpr
  return matched.reverse ++ generic.reverse

/-- Unfold a local `let`, user-requested `unfoldConsts`, or `@[reducible]` head inside `fnExpr`. -/
private def tryUnfoldBodyHead (ctx : FoDefCtx) (fnExpr : Expr) : MetaM (Option Expr) := do
  let .lam n d b bi := fnExpr | return none
  withLocalDecl n bi d fun envVar => do
    let body := cleanHead (b.instantiate1 envVar)
    let bfn := body.getAppFn
    let body'? ←
      match bfn with
      | .fvar fid =>
        let ldecl ← fid.getDecl
        if let some val := ldecl.value? then pure (some (cleanHead (mkAppN val body.getAppArgs)))
        else pure none
      | .const cname _ =>
        if ctx.unfoldConsts.contains cname || (← isReducible cname) then
          pure ((← unfoldDefinition? body).map cleanHead)
        else pure none
      | _ => pure none
    let some body' := body'? | return none
    if body' != body then return some (← mkLambdaFVars #[envVar] body') else return none

private def zetaReduceFn (fnExpr : Expr) : MetaM Expr :=
  lambdaTelescope fnExpr fun xs b => do
    let b' := match cleanHead b with | .letE _ _ v body _ => body.instantiate1 v | other => other
    mkLambdaFVars xs b'

mutual

/-- Try `applyFn` and recursively discharge all subgoals; roll back state on any failure. -/
partial def tryAndSolve (ctx : FoDefCtx) (depth : Nat)
    (applyFn : MetaM (Option (List MVarId))) : MetaM Bool := do
  let s ← saveState
  if let some gs ← applyFn then
    try solveSubgoals ctx depth gs; return true
    catch _ => restoreState s; return false
  restoreState s
  return false

/-- Apply a builtin constant (if present in the environment) and solve subgoals atomically. -/
partial def applyBuiltin (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId) (name : Name) :
    MetaM Bool := do
  if !(← getEnv).contains name then return false
  tryAndSolve ctx depth (do tryApply mvarId (← mkConstWithFreshMVarLevels name))

/-- Shared candidate-search + head/body unfolding tail for `DefFun`, `DefRel`, `DefFrame`, `DefList`. -/
partial def tryCandidatesAndUnfold (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId)
    (kind : RuleKind) (ty : Expr) (argIdx : Nat) (fnExpr : Expr) (headConst? : Option Name) :
    MetaM Unit := do
  let env ← getEnv
  let st := foDefExt.getState env
  let (extraConsts, extraExprs, ruleMap) :=
    match kind with
    | .defFun => (ctx.extraFunConsts, ctx.extraFun, st.funRules)
    | .defRel => (ctx.extraRelConsts, ctx.extraRel, st.relRules)
    | .defFrame => (ctx.extraFrameConsts, ctx.extraFrame, st.frameRules)
    | .defList => (ctx.extraListConsts, ctx.extraList, st.listRules)
    | .wrapper => (ctx.extraWrapConsts, ctx.extraWrap, st.wrapRules)
  for decl in extraConsts do
    if ← tryAndSolve ctx depth (do tryApplyDefCandidate mvarId kind (← mkConstWithFreshMVarLevels decl)) then return
  for e in extraExprs do
    if ← tryAndSolve ctx depth (tryApplyDefCandidate mvarId kind e) then return
  for h in (← matchingLocalHyps kind headConst?) do
    if ← tryAndSolve ctx depth (tryApplyDefCandidate mvarId kind h) then return
  if let some hc := headConst? then
    for decl in (ruleMap.getD hc #[]).reverse do
      if !env.contains decl then continue
      if ← tryAndSolve ctx depth (do tryApplyDefCandidate mvarId kind (← mkConstWithFreshMVarLevels decl)) then return
  if let some f' ← tryUnfoldBodyHead ctx fnExpr then
    let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! argIdx f')
    solveGoal ctx depth (← mvarId.change ty')
    return
  if !fnExpr.isLambda then
    if let some f' ← unfoldDefinition? fnExpr then
      let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! argIdx f')
      solveGoal ctx depth (← mvarId.change ty')
      return
  if kind == .defFrame then
    if ← applyBuiltin ctx depth mvarId ``DefFrame.mk then return
  let headMsg := match headConst? with | some hc => s!" (head `{hc}`)" | none => ""
  throwError "fo_def: could not prove `{repr kind}`{headMsg}. Register an `@[fo_def]` lemma or pass it via `fo_def [lemma]`:\n{mvarId}"

/-- Main recursive entry point for any FO-definability goal. -/
partial def solveGoal (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId) : MetaM Unit := do
  if ← mvarId.isAssigned then return
  if depth == 0 then throwError "fo_def: maximum recursion depth reached on goal:\n{mvarId}"
  mvarId.withContext do
    let tyW ← whnfR (← instantiateMVars (← mvarId.getType))
    if tyW.isForall then
      let (_, mvarId') ← mvarId.intro1
      solveGoal ctx (depth - 1) mvarId'
      return
    let some c := tyW.getAppFn.constName?
      | throwError "fo_def: unexpected goal (not DefFun / DefRel / DefFrame / DefList / Has*):\n{mvarId}"
    if ← mvarId.assumptionCore then return
    if c == ``True then
      mvarId.assign (mkConst ``True.intro); return
    if c == ``And then
      if ← applyBuiltin ctx (depth - 1) mvarId ``And.intro then return
      throwError "fo_def: could not prove conjunction goal:\n{mvarId}"
    if c == ``DefFun then solveDefFun ctx (depth - 1) mvarId
    else if c == ``DefRel then solveDefRel ctx (depth - 1) mvarId
    else if c == ``DefFrame then solveDefFrameOrList ctx (depth - 1) mvarId true
    else if c == ``DefList then solveDefFrameOrList ctx (depth - 1) mvarId false
    else if c == `ConLeche.SetTheory.Tower.DefTeleS
         || c == `ConLeche.SetTheory.Tower.DefListFun
         || c == `ConLeche.SetTheory.Tower.DefListTeleS then
      for decl in ctx.extraWrapConsts do
        if ← applyBuiltin ctx (depth - 1) mvarId decl then return
      for e in ctx.extraWrap do
        if ← tryAndSolve ctx (depth - 1) (tryApply mvarId e) then return
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ok ← forallTelescopeReducing ldecl.type fun _ body =>
          return (← whnfR body).getAppFn.constName? == some c
        if ok then
          if ← tryAndSolve ctx (depth - 1) (tryApply mvarId ldecl.toExpr) then return
      let env ← getEnv
      for decl in (foDefExt.getState env).wrapRules.getD c #[] |>.reverse do
        if ← applyBuiltin ctx (depth - 1) mvarId decl then return
      if let some ty' ← unfoldDefinition? tyW then
        solveGoal ctx (depth - 1) (← mvarId.change ty'); return
      throwError "fo_def: could not prove `{c}` goal:\n{mvarId}"
    else if c == `ConLeche.SetTheory.DefFunCtx || c == `ConLeche.SetTheory.DefRelCtx then
      let isFun := c == `ConLeche.SetTheory.DefFunCtx
      let args := tyW.getAppArgs
      if args.size ≥ 5 then
        if let some (kExpr, decFn) ← expandDefCtx args[0]! args[2]! then
          let envTy ← mkArrow (← mkAppM ``Fin #[kExpr]) args[0]!
          let newF ← withLocalDeclD `v envTy fun vVar => do
            let red ← reduceProdProjs (cleanHead (.app (cleanHead args[4]!) (← decFn vVar)))
            mkLambdaFVars #[vVar] red
          let tgtC := if isFun then ``DefFun else ``DefRel
          let newTy ← mkAppOptM tgtC #[some args[0]!, some args[1]!, some kExpr, some newF]
          let mvarId' ← mvarId.change newTy
          if isFun then solveDefFun ctx (depth - 1) mvarId' else solveDefRel ctx (depth - 1) mvarId'
          return
      if let some ty' ← unfoldDefinition? tyW then
        solveGoal ctx (depth - 1) (← mvarId.change ty'); return
      throwError "fo_def: cannot unfold `Def*Ctx` goal:\n{mvarId}"
    else if c == ``HasImage || c == ``HasSep || c == ``HasGraph || c == ``HasSigmaPairs
         || c == ``DefFunOn || c == ``DefPredOn then
      solveWrapper ctx (depth - 1) mvarId c
    else
      if ← tryDischargeSideGoal mvarId then return
      if let some ty' ← unfoldDefinition? tyW then
        solveGoal ctx (depth - 1) (← mvarId.change ty'); return
      throwError "fo_def: cannot solve goal:\n{mvarId}"

partial def solveSubgoals (ctx : FoDefCtx) (depth : Nat) (gs : List MVarId) : MetaM Unit := do
  for g in gs do
    if ← g.isAssigned then continue
    g.withContext do
      let gty ← instantiateMVars (← g.getType)
      if ← isDefGoal gty then solveGoal ctx depth g
      else if ← tryDischargeSideGoal g then pure ()
      else solveGoal ctx depth g

partial def solveWrapper (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId) (c : Name) : MetaM Unit := do
  for decl in ctx.extraWrapConsts do
    if ← applyBuiltin ctx depth mvarId decl then return
  for e in ctx.extraWrap do
    if ← tryAndSolve ctx depth (tryApply mvarId e) then return
  let env ← getEnv
  for decl in (foDefExt.getState env).wrapRules.getD c #[] |>.reverse do
    if ← applyBuiltin ctx depth mvarId decl then return
  let bridge : Name :=
    if c == ``HasImage then ``hasImage_of_defFun1
    else if c == ``HasSep then ``hasSep_of_defPred
    else if c == ``HasGraph then ``hasGraph_of_defFun1
    else if c == ``HasSigmaPairs then ``hasSigmaPairs_of_defFun1
    else if c == ``DefFunOn then ``DefFunOn.of_defFun1
    else ``DefPredOn.of_defPred
  solveSubgoals ctx depth (← mvarId.apply (← mkConstWithFreshMVarLevels bridge))

partial def solveDefFrameOrList (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId)
    (isFrame : Bool) : MetaM Unit := do
  let ty ← whnfR (← instantiateMVars (← mvarId.getType))
  let args := ty.getAppArgs
  let argIdx := if isFrame then 3 else 4
  if args.size ≤ argIdx then throwError "fo_def: malformed DefFrame/DefList goal:\n{mvarId}"
  let fnExpr := cleanHead args[argIdx]!
  let (hasEnv, headConst?) ←
    withLocalDeclD `env (← mkArrow (← mkAppM ``Fin #[args[2]!]) args[0]!) fun envVar => do
      let body := cleanHead (match fnExpr with | .lam _ _ b _ => b.instantiate1 envVar | _ => .app fnExpr envVar)
      if !body.containsFVar envVar.fvarId! then return (false, none)
      return (true, body.getAppFn.constName?)
  if !hasEnv then
    let constLem := if isFrame then ``DefFrame.const else ``DefList.const
    if ← applyBuiltin ctx depth mvarId constLem then return
  let kind := if isFrame then RuleKind.defFrame else RuleKind.defList
  tryCandidatesAndUnfold ctx depth mvarId kind ty argIdx fnExpr headConst?

partial def solveDefFun (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId) : MetaM Unit := do
  let ty ← whnfR (← instantiateMVars (← mvarId.getType))
  let args := ty.getAppArgs
  if args.size < 4 then throwError "fo_def: malformed DefFun goal:\n{mvarId}"
  let (vType, stInst, kExpr, fExpr) := (args[0]!, args[1]!, args[2]!, cleanHead args[3]!)
  let (hasEnv, headConst?, envProjIdx?, letDep?, builtin?, isPad?) ←
    withLocalDeclD `env (← mkArrow (← mkAppM ``Fin #[kExpr]) vType) fun envVar => do
      let body := cleanHead (match fExpr with | .lam _ _ b _ => b.instantiate1 envVar | _ => .app fExpr envVar)
      let envId := envVar.fvarId!
      if !body.containsFVar envId then return (false, none, none, none, none, false)
      if let some idx ← reduceEnvAccess envId body then return (true, none, some idx, none, none, false)
      if let .letE _ t v _ _ := body then
        return (true, none, none, some ((← isDefEq t vType) && v.containsFVar envId), none, false)
      let bfn := body.getAppFn
      let bargs := body.getAppArgs
      if bfn.isConstOf ``ite && bargs.size == 5 then
        if !bargs[1]!.containsFVar envId && !bargs[2]!.containsFVar envId then
          return (true, some ``ite, none, none, some ``DefFun.ite_const, false)
        return (true, some ``ite, none, none, some ``DefFun.ite_dec, false)
      if bfn.isConstOf ``dite && bargs.size == 5 then
        if !bargs[1]!.containsFVar envId then
          return (true, some ``dite, none, none, some ``DefFun.dite_const, false)
        if (← whnfR bargs[1]!).isAppOf ``ConLeche.ExistsUnique then
          return (true, some ``dite, none, none, some ``DefFun.uniqueChoice_dec, false)
      if bfn.isConstOf ``Option.casesOn && bargs.size == 5 && !bargs[2]!.containsFVar envId then
        return (true, some ``Option.casesOn, none, none, some ``DefFun.option_casesOn, false)
      if bfn.isConstOf ``Bool.casesOn && bargs.size == 4 && !bargs[1]!.containsFVar envId then
        return (true, some ``Bool.casesOn, none, none, some ``DefFun.bool_casesOn, false)
      let hc? := bfn.constName?
      return (true, hc?, none, none, none, hc? == some `ConLeche.SetTheory.padTuple)
  if !hasEnv then
    if ← applyBuiltin ctx depth mvarId ``DefFun.const then return
  if let some idx := envProjIdx? then
    let s ← saveState
    try
      let gs ← mvarId.apply (← mkAppOptM ``DefFun.proj #[some vType, some stInst, some kExpr, some idx])
      if gs.isEmpty then return
      restoreState s
    catch _ => restoreState s
    let s ← saveState
    try
      let gs ← mvarId.apply (← mkAppOptM ``DefFun.proj_eq #[some vType, some stInst, some kExpr, none, some idx])
      if let [gEq] := gs then (← gEq.intro1).2.refl; return
      restoreState s
    catch _ => restoreState s
  if let some isDepV := letDep? then
    if isDepV then
      if ← applyBuiltin ctx depth mvarId ``DefFun.let_val then return
    let ty' := mkAppN ty.getAppFn (args.set! 3 (← zetaReduceFn fExpr))
    solveDefFun ctx depth (← mvarId.change ty'); return
  if let some bn := builtin? then
    if ← applyBuiltin ctx depth mvarId bn then return
  if isPad? then
    for bn in #[`ConLeche.SetTheory.DefFun.padTuple_apply,
                `ConLeche.SetTheory.DefFun.padTuple_lt_apply,
                `ConLeche.SetTheory.DefFun.padTuple_ge_apply] do
      if ← applyBuiltin ctx depth mvarId bn then return
  tryCandidatesAndUnfold ctx depth mvarId .defFun ty 3 fExpr headConst?

partial def solveDefRel (ctx : FoDefCtx) (depth : Nat) (mvarId : MVarId) : MetaM Unit := do
  let ty ← whnfR (← instantiateMVars (← mvarId.getType))
  let args := ty.getAppArgs
  if args.size < 4 then throwError "fo_def: malformed DefRel goal:\n{mvarId}"
  let (vType, kExpr, rExpr) := (args[0]!, args[2]!, cleanHead args[3]!)
  let (hasEnv, letDep?, builtin?, headConst?) ←
    withLocalDeclD `env (← mkArrow (← mkAppM ``Fin #[kExpr]) vType) fun envVar => do
      let body := cleanHead (match rExpr with | .lam _ _ b _ => b.instantiate1 envVar | _ => .app rExpr envVar)
      let envId := envVar.fvarId!
      if !body.containsFVar envId then return (false, none, none, none)
      if let .letE _ t v _ _ := body then
        return (true, some ((← isDefEq t vType) && v.containsFVar envId), none, none)
      if let .forallE _ dom b _ := body then
        if !b.hasLooseBVars then
          if ← isProp dom then
            if !dom.containsFVar envId then return (true, none, some ``DefRel.imp_const_left, none)
            return (true, none, some ``DefRel.imp, none)
        if ← isDefEq dom vType then return (true, none, some ``DefRel.forall_curry, none)
        if dom.isAppOfArity ``Fin 1 then return (true, none, some ``DefRel.finForall, none)
        if dom.isConstOf ``Nat then
          if let .forallE _ hdom b' _ := b then
            if hdom.isAppOf ``LT.lt then
              if b'.hasLooseBVars then return (true, none, some ``DefRel.depFinForall_lt, none)
              return (true, none, some ``DefRel.finForall_lt, none)
          if let .forallE _ _ (.forallE _ hdom _ _) _ := b then
            if hdom.isAppOfArity ``Eq 3 && hdom.getAppArgs[2]!.isAppOf ``Option.some then
              return (true, none, some ``DefRel.getElem?_forall, none)
        if dom.isAppOfArity ``List 1 then
          if ← isDefEq dom.getAppArgs[0]! vType then
            if let .forallE _ hdom _ _ := b then
              if hdom.isAppOfArity ``Eq 3 && hdom.getAppArgs[1]!.isAppOf ``List.length then
                return (true, none, some `ConLeche.SetTheory.DefRel.forall_list_len, none)
              if hdom.isAppOf `ConLeche.Semantics.SpineFit then
                return (true, none, some `ConLeche.Semantics.DefRel.forall_spineFit_imp, none)
              if hdom.isAppOf `ConLeche.SetTheory.Tower.FitsS then
                return (true, none, some `ConLeche.SetTheory.Tower.DefRel.forall_fitsS_imp, none)
        if let .forallE _ fd ft _ := dom then
          if !ft.hasLooseBVars && fd.isAppOfArity ``Fin 1 then
            if ← isDefEq ft vType then
              return (true, none, some `ConLeche.SetTheory.DefRel.forall_fin_curry, none)
        if let .forallE _ hdom _ _ := b then
          if hdom.isAppOf ``Membership.mem then return (true, none, some ``DefRel.listForall, none)
          if hdom.isAppOfArity ``Eq 3 && hdom.getAppArgs[2]!.isAppOf ``Option.some then
            return (true, none, some ``DefRel.getElem?_forall1, none)
      let bfn := body.getAppFn
      let bargs := body.getAppArgs
      let some hc := bfn.constName? | return (true, none, none, none)
      let isArg0V (n : Nat) : MetaM Bool :=
        if bargs.size == n then isDefEq bargs[0]! vType else pure false
      let bn? : Option Name ←
        if hc == ``Not then pure (some ``DefRel.not)
        else if hc == ``And && bargs.size == 2 then
          if !bargs[0]!.containsFVar envId then pure (some ``DefRel.and_const_left)
          else if !bargs[1]!.containsFVar envId then pure (some ``DefRel.and_const_right)
          else pure (some ``DefRel.and)
        else if hc == ``Or then pure (some ``DefRel.or)
        else if hc == ``Iff then pure (some ``DefRel.iff)
        else if hc == ``ConLeche.SetTheory.Mem then pure (some ``DefRel.mem_apply)
        else if hc == ``ConLeche.SetTheory.Subset then pure (some ``DefRel.subset_apply)
        else if hc == ``Eq && (← isArg0V 3) then pure (some ``DefRel.eq_apply)
        else if hc == ``Ne && (← isArg0V 3) then pure (some ``DefRel.ne_apply)
        else if hc == ``ite && bargs.size == 5 then
          if !bargs[1]!.containsFVar envId && !bargs[2]!.containsFVar envId then
            pure (some ``DefRel.ite_const)
          else pure (some ``DefRel.ite_dec)
        else if hc == ``dite && bargs.size == 5 && !bargs[1]!.containsFVar envId then pure (some ``DefRel.dite_const)
        else if hc == ``Option.casesOn && bargs.size == 5 && !bargs[2]!.containsFVar envId then
          pure (some ``DefRel.option_casesOn)
        else if hc == ``Bool.casesOn && bargs.size == 4 && !bargs[1]!.containsFVar envId then
          pure (some ``DefRel.bool_casesOn)
        else if hc == ``ConLeche.ExistsUnique && (← isArg0V 2) then
          pure (some ``DefRel.existsUnique_curry)
        else if hc == ``Exists && bargs.size == 2 then
          let dom := bargs[0]!
          let eb? := match bargs[1]! with | .lam _ _ eb _ => some (cleanHead eb) | _ => none
          if ← isDefEq dom vType then pure (some ``DefRel.exists_curry)
          else if dom.isAppOfArity ``Fin 1 then pure (some ``DefRel.finExists)
          else if dom.isConstOf ``Nat && eb?.any (fun eb => eb.isAppOfArity ``And 2 && eb.getAppArgs[0]!.isAppOf ``LT.lt) then
            pure (some ``DefRel.finExists_lt)
          else if dom.isConstOf ``Nat && eb?.any (fun eb => eb.isAppOfArity ``Exists 2 && eb.getAppArgs[0]!.isAppOf ``LT.lt) then
            pure (some ``DefRel.depFinExists_lt)
          else if dom.isAppOfArity ``List 1 then
            if ← isDefEq dom.getAppArgs[0]! vType then
              if eb?.any (fun eb => eb.isAppOfArity ``And 2 && eb.getAppArgs[0]!.isAppOfArity ``Eq 3 && eb.getAppArgs[0]!.getAppArgs[1]!.isAppOf ``List.length) then
                pure (some `ConLeche.SetTheory.DefRel.exists_list_len)
              else if eb?.any (fun eb => eb.isAppOfArity ``And 2 && eb.getAppArgs[0]!.isAppOf `ConLeche.Semantics.SpineFit) then
                pure (some `ConLeche.Semantics.DefRel.exists_spineFit_and)
              else if eb?.any (fun eb => eb.isAppOf `ConLeche.Semantics.SpineFit) then
                pure (some `ConLeche.Semantics.DefRel.exists_spineFit_frame)
              else if eb?.any (fun eb => eb.isAppOfArity ``And 2 && eb.getAppArgs[0]!.isAppOf `ConLeche.SetTheory.Tower.FitsS) then
                pure (some `ConLeche.SetTheory.Tower.DefRel.exists_fitsS_and)
              else if eb?.any (fun eb => eb.isAppOf `ConLeche.SetTheory.Tower.FitsS) then
                pure (some `ConLeche.SetTheory.Tower.DefRel.exists_fitsS)
              else pure none
            else pure none
          else if let .forallE _ fd ft _ := dom then
            if !ft.hasLooseBVars && fd.isAppOfArity ``Fin 1 then
              if ← isDefEq ft vType then pure (some `ConLeche.SetTheory.DefRel.exists_fin_curry)
              else pure none
            else pure none
          else if eb?.any (fun eb => eb.isAppOfArity ``And 2 && eb.getAppArgs[0]!.isAppOf ``Membership.mem) then
            pure (some ``DefRel.listExists)
          else if eb?.any (fun eb => eb.isAppOfArity ``And 2 && eb.getAppArgs[0]!.isAppOfArity ``Eq 3 && eb.getAppArgs[0]!.getAppArgs[2]!.isAppOf ``Option.some) then
            pure (some ``DefRel.option_exists)
          else pure none
        else pure none
      return (true, none, bn?, some hc)
  if !hasEnv then
    if ← applyBuiltin ctx depth mvarId ``DefRel.constProp then return
  if let some isDepV := letDep? then
    if isDepV then
      if ← applyBuiltin ctx depth mvarId ``DefRel.let_val then return
    let ty' := mkAppN ty.getAppFn (args.set! 3 (← zetaReduceFn rExpr))
    solveDefRel ctx depth (← mvarId.change ty'); return
  if let some bn := builtin? then
    if ← applyBuiltin ctx depth mvarId bn then return
  tryCandidatesAndUnfold ctx depth mvarId .defRel ty 3 rExpr headConst?

end

/-- Classify a hint type into a `RuleKind` (falling back to conclusion head check). -/
private def hintKind? (ty : Expr) : MetaM (Option RuleKind) := do
  if let some (rk, _) ← classifyRuleType ty then return some rk
  forallTelescopeReducing ty fun _ body => do
    let b ← whnfR body
    if b.isAppOf ``DefFun || b.isAppOf `ConLeche.SetTheory.DefFunCtx then return some .defFun
    if b.isAppOf ``DefRel || b.isAppOf `ConLeche.SetTheory.DefRelCtx then return some .defRel
    if b.isAppOf ``DefFrame then return some .defFrame
    if b.isAppOf ``DefList then return some .defList
    if b.isAppOf `ConLeche.SetTheory.Tower.DefTeleS
       || b.isAppOf `ConLeche.SetTheory.Tower.DefListFun
       || b.isAppOf `ConLeche.SetTheory.Tower.DefListTeleS then return some .wrapper
    return none

def buildFoDefCtx (terms : Array (TSyntax `term)) : TacticM FoDefCtx := do
  let mut ctx : FoDefCtx := {}
  for stx in terms do
    let mut handled := false
    if stx.raw.isIdent && ((← getLCtx).findFromUserName? stx.raw.getId).isNone then
      try
        let cname ← realizeGlobalConstNoOverloadWithInfo stx
        let info ← getConstInfo cname
        if !(← isProp info.type) then
          ctx := { ctx with unfoldConsts := ctx.unfoldConsts.push cname }
        else
          ctx := match ← hintKind? info.type with
            | some .defFun => { ctx with extraFunConsts := ctx.extraFunConsts.push cname }
            | some .defRel => { ctx with extraRelConsts := ctx.extraRelConsts.push cname }
            | some .defFrame => { ctx with extraFrameConsts := ctx.extraFrameConsts.push cname }
            | some .defList => { ctx with extraListConsts := ctx.extraListConsts.push cname }
            | some .wrapper => { ctx with extraWrapConsts := ctx.extraWrapConsts.push cname }
            | none => { ctx with
                extraFunConsts := ctx.extraFunConsts.push cname
                extraRelConsts := ctx.extraRelConsts.push cname
                extraFrameConsts := ctx.extraFrameConsts.push cname
                extraListConsts := ctx.extraListConsts.push cname
                extraWrapConsts := ctx.extraWrapConsts.push cname }
        handled := true
      catch _ => pure ()
    if handled then continue
    let e ← elabTerm stx none
    ctx := match ← hintKind? (← inferType e) with
      | some .defFun => { ctx with extraFun := ctx.extraFun.push e }
      | some .defRel => { ctx with extraRel := ctx.extraRel.push e }
      | some .defFrame => { ctx with extraFrame := ctx.extraFrame.push e }
      | some .defList => { ctx with extraList := ctx.extraList.push e }
      | some .wrapper => { ctx with extraWrap := ctx.extraWrap.push e }
      | none => { ctx with
          extraFun := ctx.extraFun.push e, extraRel := ctx.extraRel.push e,
          extraFrame := ctx.extraFrame.push e, extraList := ctx.extraList.push e,
          extraWrap := ctx.extraWrap.push e }
  return ctx

end ConLeche.SetTheory.DefTactic

end

/-! ### High-priority `fo_def` tactic syntax & core `@[fo_def]` registrations -/

public section

open Lean Elab Tactic ConLeche.SetTheory.DefTactic in
private meta def runFoDef (terms : Array (TSyntax `term)) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let s ← saveState
    try
      let ctx ← buildFoDefCtx terms
      solveGoal ctx ctx.maxDepth mvarId
      replaceMainGoal []
    catch e => restoreState s; throw e

open Lean Elab Tactic ConLeche.SetTheory.DefTactic in
elab "fo_def_meta" : tactic => runFoDef #[]

open Lean Elab Tactic ConLeche.SetTheory.DefTactic in
elab "fo_def_meta" " [" ts:term,* "]" : tactic => runFoDef ts.getElems

/-- Macro override redirecting `Definable.lean`'s `fo_def` syntax
(including inside `autoParam`s) to the deterministic `Lean.Meta` engine. -/
macro_rules
  | `(tactic| fo_def) => `(tactic| fo_def_meta)
  | `(tactic| fo_def [$ts,*]) => `(tactic| fo_def_meta [$ts,*])

attribute [fo_def]
  ConLeche.SetTheory.DefFun.empty ConLeche.SetTheory.DefFun.upair_apply
  ConLeche.SetTheory.DefFun.sUnion_apply ConLeche.SetTheory.DefFun.power_apply
  ConLeche.SetTheory.DefFun.image_apply_curry ConLeche.SetTheory.hasImage_empty
  ConLeche.SetTheory.DefFun.sing_apply ConLeche.SetTheory.DefFun.binUnion_apply
  ConLeche.SetTheory.DefFun.kpair_apply ConLeche.SetTheory.DefFun.ptTag
  ConLeche.SetTheory.DefFun.pt ConLeche.SetTheory.DefFun.unitSet
  ConLeche.SetTheory.DefFun.univZero ConLeche.SetTheory.DefFun.truthVal_apply
  ConLeche.SetTheory.DefFun.eqv_apply ConLeche.SetTheory.DefFun.sep_apply_curry
  ConLeche.SetTheory.hasSep_empty ConLeche.SetTheory.DefFun.vsucc_apply
  ConLeche.SetTheory.DefFun.omega_const ConLeche.SetTheory.DefFun.graph_apply_curry
  ConLeche.SetTheory.DefFun.app_apply ConLeche.SetTheory.DefFun.sigmaPairs_apply_curry
  ConLeche.SetTheory.DefFun.prod_apply ConLeche.SetTheory.DefFun.piSet_apply_curry
  ConLeche.SetTheory.hasGraph_empty ConLeche.SetTheory.hasGraph_app
  ConLeche.SetTheory.hasSigmaPairs_empty ConLeche.SetTheory.hasSigmaPairs_const
  ConLeche.SetTheory.DefFun.spair_apply ConLeche.SetTheory.DefFun.sfst_apply
  ConLeche.SetTheory.DefFun.ssnd_apply ConLeche.SetTheory.DefFun.sigmaSet_apply_curry
  ConLeche.SetTheory.DefFun.unitSetAt_const ConLeche.SetTheory.DefFun.unitAt_const
  ConLeche.SetTheory.DefFun.omegaRec_apply ConLeche.SetTheory.DefFun.natrec_apply
  ConLeche.SetTheory.DefFun.tg_const ConLeche.SetTheory.DefRel.strict_apply
  ConLeche.SetTheory.DefRel.isTy_apply ConLeche.SetTheory.DefFun.strictU_const
  ConLeche.SetTheory.DefFun.tyU_const ConLeche.SetTheory.DefFun.univ_const
  ConLeche.SetTheory.DefFun.univChoiceFn_const ConLeche.SetTheory.DefFun.natzero
  ConLeche.SetTheory.DefFun.natsucc_apply ConLeche.SetTheory.DefFun.fcons_apply

end
