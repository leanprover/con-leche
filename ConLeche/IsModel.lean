module

public import ConLeche.Kernel.Inductives.IotaEq
public import ConLeche.Kernel.Basis
public import ConLeche.SetModel.Ops
public import ConLeche.SetTheory.Derive.Sigma

@[expose] public section

/-!
# What a model of a declaration stream is

This module is the *statement* half of the main theorem: what it means for a set-theoretic
`model` to be a model of the declarations `ds` the checker reads.  It reads the INPUT: every
clause below is about one constant of `ds`, as the stream carries it, and nothing here looks at
the environment the checker builds.  It is written to be read top to bottom in one sitting —
the reading `Expr.eval` of a term as a set, the recursors' rules as equations read off their
own types (`RuleHolds`), one clause per constant (`ModelOf`), and the definition `IsModel` — and
it imports nothing from the proof tiers.  The main theorems are stated in `ConLeche/Challenge.lean`
(with `sorry`) and proved in `ConLeche/MainTheorem.lean`.

## The model

A model is one function `model : Name → List Nat → V`: the set a constant denotes, given the
values of its universe levels, positionally.  `IsModel V model C` says: every constant of `C`
holds in `model` (`ModelOf model c`), where `C : ConstantInfo → Prop` is a set of constants, as
its membership predicate; of a stream `ds` it is `(· ∈ constantsOf ds)`, every constant of every
declaration (record) of `ds`.  It is pointwise: `ModelOf model c` reads the constant `c` and
nothing else — not even a recursor's constructors, as a recursor's rules are read off its own
type.  So the order of the constants does not matter, a constant listed twice is one, and a name
two constants declare must satisfy both clauses.  The `.olean` input is such a set too: the
constants of the closure's views (`ConLeche/OleanInput.lean`).

## The reading

`Expr.eval model φ σ ρ e` is the set the checker term `e` denotes, when `φ` assigns a natural
to every universe parameter (`LevelParam`, a name), `σ` a set to every free variable (by its
level) and `ρ` a set to every de Bruijn index (`BVarIdx`).  It is a total function by structural recursion, one equation per syntax form:

* a constant `c.{us}` denotes `model c` at the values of `us`;
* `Sort u` denotes `univ (Level.eval φ u)`, the types at that level;
* application is the value of a graph at a point (`app`);
* a `∀` denotes the set of dependent function graphs over its domain (`piV`) — or a truth
  value, where its body denotes a truth value on the whole domain; a `λ` denotes the graph of
  its body over its domain (`lamV`) — or the canonical proof `pt`, where its body denotes `pt`
  on the whole domain.  The regime is read off the values, classically, so propositions are
  subsets of a one-element set: proof irrelevance and impredicativity are built into the
  reading, and no typing is consulted;
* a `let` denotes its body at its value;
* a projection `.proj T i e` denotes field `i + 1` of the pair chain `e` denotes (a structure
  value is a right-nested chain whose first component is the constructor's tag);
* a `Nat` or byte array literal denotes what its constructor form (`natLitToConstructor`,
  `byteLitToConstructor`) denotes; a string literal denotes `String.ofByteArray` of its UTF-8
  bytes' byte array literal and the canonical proof (its constructor form `strLitToConstructor`
  reads that proof back as the literal's second field).

A free variable `fvar l` denotes `σ l`; the clauses read the stored terms, which have none, at
`σ₀` (every free variable `∅`).  Some terms denote junk: a projection out of something
that is not a structure value denotes whatever that pair chain's component is, and a constant
used at the wrong number of levels reads the first values.  That is harmless: the checker
stores only closed, well-formed terms, and the theorems speak of nothing else.

**Why a total function on the checker's `Expr`.**  `Expr.eval` reads the input's own terms,
directly, in a dozen lines, and it is the one reading of the whole development: the proofs
state their facts about this same function (its laws are in `ConLeche/Semantics/Eval*.lean`),
with no second semantics and no translation in between.  Being total, it keeps the proofs'
bookkeeping out of the statement: what a term needs for its value to be the one the checker's
typing promises (the invariant `Sem.WellDenoted`) is a predicate of the proofs, not a premise
of the reading.  Because the set theory is strictly first-order, `lamV` and `piV` ask that the
body's graph is a set, and the recursion (`Expr.evalDef`) carries a first-order definition of
each value (`DefFun`).

## The set theory

`SetTheory V` (`ConLeche/SetTheory/Core.lean`) is membership `∈ˢ` with extensionality,
pairing, union, power set, regularity, first-order replacement, choice, and an ω-chain of
Grothendieck universes.
The reading uses these derived sets (`ConLeche/SetTheory/Derive/*`): `empty`; the pair with its
projections `sfst`/`ssnd`; `app f a`, the value of a graph at a point (`app pt _ = pt`); the
proof point `pt`, the truth values `truthVal p` (`{pt}` if `p`, `∅` otherwise) and
`eqv a b = truthVal (a = b)`; and `univ n`, the types at level `n`: `univ 0` is the set of
truth values.
-/

namespace ConLeche

open SetTheory ConLeche.SetModel

universe w

/-- A universe parameter: a name. -/
abbrev LevelParam := Name

/-- A de Bruijn index: the number of binders between a variable's
occurrence and its binder. -/
abbrev BVarIdx := Nat

variable {V : Type w} [SetTheory V]

/-- Extend a variable environment: the innermost binder gets `x`, every
other index moves up by one. -/
def push (x : V) (ρ : BVarIdx → V) : BVarIdx → V
  | 0 => x
  | i + 1 => ρ i

/-- Component `i` of a right-nested pair chain `⟨x₀, ⟨x₁, ⟨x₂, …⟩⟩⟩`. -/
noncomputable def field : Nat → V → V
  | 0, p => sfst p
  | i + 1, p => field i (ssnd p)

/-- **A declaration's level parameters at values**: the `i`-th parameter gets the `i`-th value
(the first occurrence wins), any other name `0`. -/
def Level.assign : List LevelParam → List Nat → LevelParam → Nat
  | p :: ps, v :: vs, n => if p = n then v else Level.assign ps vs n
  | _, _, _ => 0

/-! ## The reading -/

/-- What the literal `n` denotes: `Nat.zero`, or `Nat.succ` applied to `n - 1`'s. -/
noncomputable def natLitVal (model : Name → List Nat → V) : Nat → V
  | 0 => model natZeroName []
  | n + 1 => app (model natSuccName []) (natLitVal model n)

/-- What a byte array literal denotes (lean4#16917): `ByteArray.mk` of `Array.mk UInt8` of its
bytes' list, each byte `UInt8.ofNat` of its value (`byteLitToConstructor`). -/
noncomputable def byteLitVal (model : Name → List Nat → V) (b : ByteArray) : V :=
  app (model byteArrayMkName []) <|
    app (app (model arrayMkName [0]) (model uint8Name [])) <|
      b.data.toList.foldr
        (init := app (model listNilName [0]) (model uint8Name []))
        fun x acc =>
          app (app (app (model listConsName [0]) (model uint8Name []))
            (app (model uint8OfNatName []) (natLitVal model x.toNat))) acc

/-- What a string literal denotes (lean4#16917): `String.ofByteArray` of its UTF-8 bytes' byte
array literal and the proof point (its constructor form `strLitToConstructor` puts the literal's
own second field there, which is the point: the field is a proof). -/
noncomputable def strLitVal (model : Name → List Nat → V) (s : String) : V :=
  app (app (model stringOfByteArrayName []) (byteLitVal model s.toUTF8)) pt

/-- `field i` preserves first-order definability. -/
theorem DefFun.field_apply {k : Nat} : ∀ (i : Nat) {P : (Fin k → V) → V},
    DefFun k P → DefFun k fun env => field i (P env)
  | 0, _, hP => DefFun.sfst_apply hP
  | i + 1, _, hP => DefFun.field_apply i (DefFun.ssnd_apply hP)

/-- Pushing a definable value onto a definable de Bruijn environment preserves definability. -/
theorem defFun_push {k : Nat} {F : (Fin k → V) → V} {ρs : (Fin k → V) → BVarIdx → V}
    (hF : DefFun k F) (hρ : ∀ i, DefFun k fun env => ρs env i) :
    ∀ i, DefFun k fun env => push (F env) (ρs env) i
  | 0 => hF
  | i + 1 => hρ i

theorem defFun1_fcons {d : Nat} {F : (Fin (d + 1) → V) → V}
    (hF : DefFun (d + 1) F) (xs : Fin d → V) :
    DefFun 1 fun v => F (fcons (v 0) xs) := by
  let Gs : Fin (d + 1) → (Fin 1 → V) → V
    | ⟨0, _⟩ => fun v => v 0
    | ⟨i + 1, h⟩ => fun _ => xs ⟨i, Nat.lt_of_succ_lt_succ h⟩
  have hGs : ∀ j : Fin (d + 1), DefFun 1 (Gs j) := by
    rintro ⟨j, hj⟩
    cases j with
    | zero => exact DefFun.proj 0
    | succ j => exact DefFun.const (xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  refine (DefFun.comp hF hGs).congr fun v => ?_
  congr 1
  funext ⟨j, hj⟩
  cases j with
  | zero => rfl
  | succ j => rfl

/-- Proof-carrying worker for `Expr.eval`: evaluates `e` under `k`-parameterized free- and
bound-variable valuations `σs` and `ρs`, paired with a `DefFun k` witness. -/
noncomputable def Expr.evalDef (model : Name → List Nat → V) (φ : LevelParam → Nat) :
    (k : Nat) →
    (σs : (Fin k → V) → Nat → V) → (∀ l, DefFun k fun env => σs env l) →
    (ρs : (Fin k → V) → BVarIdx → V) → (∀ i, DefFun k fun env => ρs env i) →
    Expr → { f : (Fin k → V) → V // DefFun k f }
  | _, _, _, ρs, hρ, .bvar i => ⟨fun env => ρs env i, hρ i⟩
  | _, σs, hσ, _, _, .fvar l _ => ⟨fun env => σs env l, hσ l⟩
  | _, _, _, _, _, .sort u => ⟨fun _ => univ (Level.eval φ u), DefFun.const _⟩
  | _, _, _, _, _, .const n us => ⟨fun _ => model n (us.map (Level.eval φ)), DefFun.const _⟩
  | k, σs, hσ, ρs, hρ, .app f a =>
    let f' := Expr.evalDef model φ k σs hσ ρs hρ f
    let a' := Expr.evalDef model φ k σs hσ ρs hρ a
    ⟨fun env => SetTheory.app (f'.1 env) (a'.1 env), DefFun.app_apply f'.2 a'.2⟩
  | k, σs, hσ, ρs, hρ, .lam ty body =>
    let ty' := Expr.evalDef model φ k σs hσ ρs hρ ty
    let body' := Expr.evalDef model φ (k + 1)
      (fun env => σs (ftail env)) (fun l => (hσ l).weaken)
      (fun env => push (env 0) (ρs (ftail env))) (defFun_push (DefFun.proj 0) fun i => (hρ i).weaken)
      body
    ⟨fun env => lamV (ty'.1 env) (fun x => body'.1 (fcons x env))
        (hasGraph_of_defFun1 (defFun1_fcons body'.2 env)),
      DefFun.lamV_apply body'.2 ty'.2⟩
  | k, σs, hσ, ρs, hρ, .forallE ty body =>
    let ty' := Expr.evalDef model φ k σs hσ ρs hρ ty
    let body' := Expr.evalDef model φ (k + 1)
      (fun env => σs (ftail env)) (fun l => (hσ l).weaken)
      (fun env => push (env 0) (ρs (ftail env))) (defFun_push (DefFun.proj 0) fun i => (hρ i).weaken)
      body
    ⟨fun env => piV (ty'.1 env) (fun x => body'.1 (fcons x env))
        (hasSigmaPairs_of_defFun1 (defFun1_fcons body'.2 env)),
      DefFun.piV_apply ty'.2 body'.2⟩
  | k, σs, hσ, ρs, hρ, .letE _ v body =>
    let v' := Expr.evalDef model φ k σs hσ ρs hρ v
    Expr.evalDef model φ k σs hσ (fun env => push (v'.1 env) (ρs env))
      (defFun_push v'.2 hρ) body
  | _, _, _, _, _, .lit (.natVal n) => ⟨fun _ => natLitVal model n, DefFun.const _⟩
  | _, _, _, _, _, .lit (.strVal s) => ⟨fun _ => strLitVal model s, DefFun.const _⟩
  | _, _, _, _, _, .lit (.byteArrayVal b) => ⟨fun _ => byteLitVal model b, DefFun.const _⟩
  | k, σs, hσ, ρs, hρ, .proj _ i e =>
    let e' := Expr.evalDef model φ k σs hσ ρs hρ e
    ⟨fun env => field (i + 1) (e'.1 env), DefFun.field_apply (i + 1) e'.2⟩

theorem evalDef_eq_at (model : Name → List Nat → V) (φ : LevelParam → Nat) :
    ∀ (e : Expr) {k₁ k₂ : Nat}
      {σs₁ : (Fin k₁ → V) → Nat → V} {hσ₁ : ∀ l, DefFun k₁ fun env => σs₁ env l}
      {ρs₁ : (Fin k₁ → V) → BVarIdx → V} {hρ₁ : ∀ i, DefFun k₁ fun env => ρs₁ env i}
      {σs₂ : (Fin k₂ → V) → Nat → V} {hσ₂ : ∀ l, DefFun k₂ fun env => σs₂ env l}
      {ρs₂ : (Fin k₂ → V) → BVarIdx → V} {hρ₂ : ∀ i, DefFun k₂ fun env => ρs₂ env i}
      {env₁ : Fin k₁ → V} {env₂ : Fin k₂ → V},
      (∀ l, σs₁ env₁ l = σs₂ env₂ l) → (∀ i, ρs₁ env₁ i = ρs₂ env₂ i) →
      (Expr.evalDef model φ k₁ σs₁ hσ₁ ρs₁ hρ₁ e).1 env₁ =
        (Expr.evalDef model φ k₂ σs₂ hσ₂ ρs₂ hρ₂ e).1 env₂
  | .bvar i, _, _, _, _, _, _, _, _, _, _, _, _, _, hρ => hρ i
  | .fvar l _, _, _, _, _, _, _, _, _, _, _, _, _, hσ, _ => hσ l
  | .sort _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .app f a, _, _, _, _, _, _, _, _, _, _, _, _, hσ, hρ => by
    simp only [Expr.evalDef]
    rw [evalDef_eq_at model φ f hσ hρ, evalDef_eq_at model φ a hσ hρ]
  | .lam ty body, _, _, _, _, _, _, _, _, _, _, _, _, hσ, hρ => by
    simp only [Expr.evalDef]
    refine lamV_ext (evalDef_eq_at model φ ty hσ hρ) fun x _ => ?_
    exact evalDef_eq_at model φ body hσ fun
      | 0 => rfl
      | i + 1 => hρ i
  | .forallE ty body, _, _, _, _, _, _, _, _, _, _, _, _, hσ, hρ => by
    simp only [Expr.evalDef]
    refine piV_ext (evalDef_eq_at model φ ty hσ hρ) fun x _ => ?_
    exact evalDef_eq_at model φ body hσ fun
      | 0 => rfl
      | i + 1 => hρ i
  | .letE _ v body, _, _, _, _, _, _, _, _, _, _, _, _, hσ, hρ => by
    simp only [Expr.evalDef]
    refine evalDef_eq_at model φ body hσ fun
      | 0 => evalDef_eq_at model φ v hσ hρ
      | i + 1 => hρ i
  | .lit (.natVal _), _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .lit (.strVal _), _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .lit (.byteArrayVal _), _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .proj _ i e, _, _, _, _, _, _, _, _, _, _, _, _, hσ, hρ => by
    simp only [Expr.evalDef]
    rw [evalDef_eq_at model φ e hσ hρ]

/-- **The set a term denotes**: see the module docstring. -/
noncomputable def Expr.eval (model : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (e : Expr) : V :=
  (Expr.evalDef model φ 0 (fun _ => σ) (fun _ => DefFun.const _) (fun _ => ρ)
    (fun _ => DefFun.const _) e).1 Fin.elim0

theorem defFun_eval_apply (model : Name → List Nat → V) (φ : LevelParam → Nat)
    {k : Nat} {σs : (Fin k → V) → Nat → V} (hσ : ∀ l, DefFun k fun env => σs env l)
    {ρs : (Fin k → V) → BVarIdx → V} (hρ : ∀ i, DefFun k fun env => ρs env i)
    (e : Expr) :
    DefFun k fun env => Expr.eval model φ (σs env) (ρs env) e :=
  (Expr.evalDef model φ k σs hσ ρs hρ e).2.congr fun _ =>
    evalDef_eq_at model φ e (fun _ => rfl) (fun _ => rfl)

theorem hasGraph_eval (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (A : V) (body : Expr) :
    HasGraph A fun x => Expr.eval model φ σ (push x ρ) body :=
  hasGraph_of_defFun1 <|
    defFun_eval_apply model φ (k := 1) (σs := fun _ => σ) (fun _ => DefFun.const _)
      (ρs := fun env => push (env 0) ρ)
      (defFun_push (DefFun.proj 0) fun _ => DefFun.const _) body

theorem hasSigmaPairs_eval (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (A : V) (body : Expr) :
    HasSigmaPairs A fun x => Expr.eval model φ σ (push x ρ) body :=
  hasSigmaPairs_of_defFun1 <|
    defFun_eval_apply model φ (k := 1) (σs := fun _ => σ) (fun _ => DefFun.const _)
      (ρs := fun env => push (env 0) ρ)
      (defFun_push (DefFun.proj 0) fun _ => DefFun.const _) body

@[simp] theorem eval_bvar (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (i : BVarIdx) :
    Expr.eval model φ σ ρ (.bvar i) = ρ i := rfl

@[simp] theorem eval_fvar (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (l : Nat) (ty : Expr) :
    Expr.eval model φ σ ρ (.fvar l ty) = σ l := rfl

@[simp] theorem eval_sort (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (u : Level) :
    Expr.eval model φ σ ρ (.sort u) = univ (Level.eval φ u) := rfl

@[simp] theorem eval_const (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (n : Name) (us : List Level) :
    Expr.eval model φ σ ρ (.const n us) = model n (us.map (Level.eval φ)) := rfl

@[simp] theorem eval_app (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (f a : Expr) :
    Expr.eval model φ σ ρ (.app f a) =
      SetTheory.app (Expr.eval model φ σ ρ f) (Expr.eval model φ σ ρ a) := rfl

@[simp] theorem eval_lam (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (ty body : Expr) :
    Expr.eval model φ σ ρ (.lam ty body) =
      lamV (Expr.eval model φ σ ρ ty) (fun x => Expr.eval model φ σ (push x ρ) body)
        (hasGraph_eval model φ σ ρ (Expr.eval model φ σ ρ ty) body) := by
  simp only [Expr.eval, Expr.evalDef]
  refine lamV_congr fun x _ => ?_
  exact evalDef_eq_at model φ body (fun _ => rfl) (fun | 0 => rfl | _ + 1 => rfl)

@[simp] theorem eval_forallE (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (ty body : Expr) :
    Expr.eval model φ σ ρ (.forallE ty body) =
      piV (Expr.eval model φ σ ρ ty) (fun x => Expr.eval model φ σ (push x ρ) body)
        (hasSigmaPairs_eval model φ σ ρ (Expr.eval model φ σ ρ ty) body) := by
  simp only [Expr.eval, Expr.evalDef]
  refine piV_congr fun x _ => ?_
  exact evalDef_eq_at model φ body (fun _ => rfl) (fun | 0 => rfl | _ + 1 => rfl)

@[simp] theorem eval_letE (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (ty v body : Expr) :
    Expr.eval model φ σ ρ (.letE ty v body) =
      Expr.eval model φ σ (push (Expr.eval model φ σ ρ v) ρ) body := by
  simp only [Expr.eval, Expr.evalDef]
  exact evalDef_eq_at model φ body (fun _ => rfl) (fun _ => rfl)

@[simp] theorem eval_lit_nat (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (n : Nat) :
    Expr.eval model φ σ ρ (.lit (.natVal n)) = natLitVal model n := rfl

@[simp] theorem eval_lit_str (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (s : String) :
    Expr.eval model φ σ ρ (.lit (.strVal s)) = strLitVal model s := rfl

@[simp] theorem eval_lit_byte (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (b : ByteArray) :
    Expr.eval model φ σ ρ (.lit (.byteArrayVal b)) = byteLitVal model b := rfl

@[simp] theorem eval_proj (model : Name → List Nat → V) (φ : LevelParam → Nat)
    (σ : Nat → V) (ρ : BVarIdx → V) (T : Name) (i : Nat) (e : Expr) :
    Expr.eval model φ σ ρ (.proj T i e) = field (i + 1) (Expr.eval model φ σ ρ e) := rfl

/-- The variable environment a closed term is read at (it reads none of it). -/
noncomputable def ρ₀ : BVarIdx → V := fun _ => empty

/-- The free-variable valuation a stored term is read at (it has no free variable). -/
noncomputable def σ₀ : Nat → V := fun _ => empty

/-- **The constants a declaration (a record of the input) contributes to the model's clauses.**

* An axiom is its statement.  `sorryAx`, the hole, contributes nothing: a hole is read where it
  is used, as the axiom of the statement it fills.
* A definition is its statement and its value — unless the value uses a hole: then it is read
  as an axiom of its statement.
* A theorem and an `opaque` are their statements: the value is never read, so an opaque
  constant stays free.
* An inductive block is its constants: type formers, constructors and recursors, each read on
  its own.
* A quotient constant, and the axiom `Quot.sound`, are the quotient package's constant at the
  record's level-parameter names (`quotAt`): `Quot.lift` and `Quot.ind` carry their ι rule
  there. -/
def Declaration.constants : Declaration → List ConstantInfo
  | .axiomDecl cv =>
    if cv.name = quotSoundName then [quotAt .sound cv]
    else if cv.name = sorryAxName then []
    else [.axiomInfo cv]
  | .defnDecl cv v hint => if usesSorry v then [.axiomInfo cv] else [.defnInfo cv v hint]
  | .thmDecl cv _ => [.thmInfo cv]
  | .opaqueDecl cv _ => [.axiomInfo cv]
  | .quotDecl k cv => [quotAt k cv]
  | .indDecl block _ => block

/-! ## The clauses -/

/-- **The constants of the declarations `ds`**: every constant of every one of them, in order. -/
def constantsOf (ds : List Declaration) : List ConstantInfo := ds.flatMap Declaration.constants

/-- **For all values of the binders `ds`**, read at `ρ`: `P` holds at every variable environment
that pushes one value per binder, each a member of what its binder's type denotes at the values
before it. -/
def ForallBinders (V : Type w) [SetTheory V] (model : Name → List Nat → V) (φ : LevelParam → Nat) :
    List Expr → (BVarIdx → V) → ((BVarIdx → V) → Prop) → Prop
  | [], ρ, P => P ρ
  | d :: ds, ρ, P =>
    ∀ x, x ∈ˢ Expr.eval model φ σ₀ ρ d → ForallBinders V model φ ds (push x ρ) P

/-- **A recursor's rule `i` holds** at the level assignment `φ`: the two sides of its ι equation,
read off the recursor's own type (`iotaEqOf`, `ConLeche/Kernel/Inductives/IotaEq.lean`), denote
the same set at all values of its binders.  The rule `i` reads the `i`-th minor premise of the
motive the recursor's type applies:

    ∀ (prefix) (fields), rec prefix idx (C.{us} params fields) = rhs prefix fields

where `prefix` are the recursor's first `rP` binders, `fields` the minor premise's first
`nfields` binders (its induction hypotheses are not quantified), `idx` its conclusion's index
arguments, `C` the rule's constructor at the levels `us` and the parameters `params` of the major
premise's type, and `rhs` the rule's right-hand side.  Nothing else is read: no constructor
constant, no firing mode. -/
def RuleHolds (V : Type w) [SetTheory V] (model : Name → List Nat → V)
    (φ : LevelParam → Nat) (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) : Prop :=
  ∀ eqn, iotaEqOf cv mI rP i rl = some eqn →
    ForallBinders V model φ eqn.binders ρ₀ fun ρ =>
      Expr.eval model φ σ₀ ρ eqn.lhs = Expr.eval model φ σ₀ ρ eqn.rhs

/-- **The constant `c` holds in `model`**: at every list of level values `vals`, one per level
parameter, read through `φ := Level.assign ps vals`,

* the constant is a member of what its type denotes;
* a definition is what its value denotes;
* every rule of a recursor holds (`RuleHolds`), by its position.

It reads `c` alone. -/
def ModelOf {V : Type w} [SetTheory V] (model : Name → List Nat → V) (c : ConstantInfo) : Prop :=
  ∀ vals : List Nat, vals.length = c.toConstantVal.levelParams.length →
    let φ := Level.assign c.toConstantVal.levelParams vals
    model c.name vals ∈ˢ Expr.eval model φ σ₀ ρ₀ c.toConstantVal.type ∧
    match c with
    | .defnInfo _ value _ => model c.name vals = Expr.eval model φ σ₀ ρ₀ value
    | .recInfo cv mI rP _ rules => ∀ i rl, rules[i]? = some rl → RuleHolds V model φ cv mI rP i rl
    | _ => True

/-- **`model` is a model of the constants `C`**: every one of them holds, each on its own
(`ModelOf`).  Of a declaration stream `ds`, it is a model of `(· ∈ constantsOf ds)`. -/
def IsModel (V : Type w) [SetTheory V] (model : Name → List Nat → V)
    (C : ConstantInfo → Prop) : Prop :=
  ∀ c, C c → ModelOf model c

/-! ## The prelude's `False` and `Eq`

Nothing above treats `False` or `Eq` specially: `False` is whatever `model` makes it, and so is
`Eq`.  What makes them mean the empty proposition and equality is their declarations, through
their own clauses: `False.rec`'s membership forces `⟦False⟧ = ∅`, and `Eq.refl` with `Eq.rec`
force `⟦@Eq A a b⟧ = eqv a b` (`IsModel.false_empty`, `IsModel.eq_eqv`,
`ConLeche/Semantics/IsModelBasis.lean`).  These are the constants the prelude declares them
with, as a stream carries them (at any level-parameter names); the checker accepts a stream
declaring `False` or `Eq` only with them. -/

/-- A constant's type. -/
abbrev ConstantInfo.type (c : ConstantInfo) : Expr := c.toConstantVal.type

/-- `C` has a constant `n` at the level parameters `ps` with the type `T`. -/
def HasConstant (C : ConstantInfo → Prop) (n : Name) (ps : List LevelParam) (T : Expr) : Prop :=
  ∃ c, C c ∧ c.toConstantVal = ⟨n, ps, T⟩

/-- `False.rec.{u} : (motive : False → Sort u) → (t : False) → motive t`. -/
def falseRecType (u : Level) : Expr :=
  .forallE (.forallE (.const falseName []) (.sort u)) <|
    .forallE (.const falseName []) (.app (.bvar 1) (.bvar 0))

/-- `Eq.{u} : {α : Sort u} → α → α → Prop`. -/
def eqType (u : Level) : Expr :=
  .forallE (.sort u) <| .forallE (.bvar 0) <| .forallE (.bvar 1) (.sort .zero)

/-- `@Eq.{u} α a b`, under binders where `α`, `a`, `b` are the given terms. -/
def eqApp (u : Level) (α a b : Expr) : Expr :=
  .app (.app (.app (.const eqName [u]) α) a) b

/-- `Eq.refl.{u} : ∀ {α : Sort u} (a : α), @Eq α a a`. -/
def eqReflType (u : Level) : Expr :=
  .forallE (.sort u) <| .forallE (.bvar 0) (eqApp u (.bvar 1) (.bvar 0) (.bvar 0))

/-- `Eq.rec.{u_1, u} : ∀ {α : Sort u} {a : α} {motive : (b : α) → a = b → Sort u_1},
motive a (Eq.refl a) → ∀ {b : α} (t : a = b), motive b t`. -/
def eqRecType (u₁ u : Level) : Expr :=
  .forallE (.sort u) <|
  .forallE (.bvar 0) <|
  .forallE (.forallE (.bvar 1) (.forallE (eqApp u (.bvar 2) (.bvar 1) (.bvar 0)) (.sort u₁))) <|
  .forallE (.app (.app (.bvar 0) (.bvar 1))
    (.app (.app (.const eqReflName [u]) (.bvar 2)) (.bvar 1))) <|
  .forallE (.bvar 3) <|
  .forallE (eqApp u (.bvar 4) (.bvar 3) (.bvar 0)) <|
  .app (.app (.bvar 3) (.bvar 1)) (.bvar 0)

/-- **`C` declares the prelude's `False`**: its eliminator, at some level-parameter name. -/
def DeclaresFalse (C : ConstantInfo → Prop) : Prop :=
  ∃ p, HasConstant C (falseName.str "rec") [p] (falseRecType (.param p))

/-- **`C` declares the prelude's `Eq`**: the type former, `Eq.refl` and `Eq.rec`, each at
some (distinct) level-parameter names. -/
def DeclaresEq (C : ConstantInfo → Prop) : Prop :=
  (∃ p, HasConstant C eqName [p] (eqType (.param p))) ∧
  (∃ p, HasConstant C eqReflName [p] (eqReflType (.param p))) ∧
  (∃ p₁ p, p₁ ≠ p ∧ HasConstant C (eqName.str "rec") [p₁, p] (eqRecType (.param p₁) (.param p)))

end ConLeche
