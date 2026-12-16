module

public import ConLeche.Semantics.Eval
public import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Leaves

@[expose] public section

/-!
# `WellDenoted` on `Expr`, `FvarsOk`, and the frame (task NOTERM, design spike)

The model's invariant, stated on the checker's own terms over `eval` (`Semantics/Eval.lean`),
with the clauses of the `Term` invariant it replaces (`Semantics/WellDenoted.lean`):

* an application's function applies to its argument (`AppliesTo`);
* a λ's domain is a type and the body is well-denoted at every value of the domain;
* a ∀'s domain is a type and the body is well-denoted and a type at every value of the domain;
* a `let` has its value well-denoted, and its body well-denoted at the value (its type is not
  read);
* a projection `.proj T i e`: the subject is well-denoted, and the pair chain is a Σ-member at
  every one of the `i + 2` steps the field reading `field (i + 1)` takes (`FieldOk`) — exactly
  the `fst ∘ snd^(i+1)` clauses the `Term` reading `projNV (i + 1)` had;
* a literal: its constructor form's application clauses, on values (`NatLitOk`, `StrLitOk`,
  `ByteLitOk`);
* variables (bound and free), sorts and constants: nothing.

The context discipline is `FvarsOk M φ σ e`: every free-variable leaf `(l, ty)` of `e` — its
annotations included — has its value `σ l` in what its annotation denotes, and the annotation
is a graded type.  It replaces `CtxOk`/`CtxOkS`/`LeavesGr`/`Sat`/`Δa`: free variables are read
by level, so there is no context list and no index shift.  A checker that compares free
variables by level alone may meet two annotations of one level; `FvarsOk` asks `σ l` to lie
in each, as `CtxOk` does.

`Frame d e` (the three scoping facts every claim carries) and `LeavesSub` are the rules
tier's, restated here model-free.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche (Expr Name Level LevelParam BVarIdx push field natLitVal strLitVal byteLitVal Env ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The value-level clauses -/

/-- A Σ-member at some pair of levels, its base a type at the first. -/
def SigmaOk (X : V) : Prop :=
  ∃ u v A Bf, ∃ hS : HasSigmaPairs A Bf,
    X ∈ˢ sigmaSet (Nat.max u v) A Bf hS ∧ A ∈ˢ univ u ∧ ∀ x, x ∈ˢ A → Bf x ∈ˢ univ v

/-- The pair chain read by `field i` is a Σ-member at every step. -/
def FieldOk : Nat → V → Prop
  | 0, p => SigmaOk p
  | i + 1, p => SigmaOk p ∧ FieldOk i (ssnd p)

/-- A `Nat` literal's constructor form is well-formed: `Nat.succ` applies at every step. -/
def NatLitOk (M : Name → List Nat → V) : Nat → Prop
  | 0 => True
  | n + 1 => NatLitOk M n ∧ AppliesTo (M ConLeche.natSuccName []) (natLitVal M n)

/-- The byte list of a byte array literal, as a value. -/
noncomputable def byteListVal (M : Name → List Nat → V) (xs : List UInt8) : V :=
  xs.foldr (init := app (M ConLeche.listNilName [0]) (M ConLeche.uint8Name []))
    fun x acc =>
      app (app (app (M ConLeche.listConsName [0]) (M ConLeche.uint8Name []))
        (app (M ConLeche.uint8OfNatName []) (natLitVal M x.toNat))) acc

theorem byteListVal_cons (M : Name → List Nat → V) (x : UInt8) (xs : List UInt8) :
    byteListVal M (x :: xs) =
      app (app (app (M ConLeche.listConsName [0]) (M ConLeche.uint8Name []))
        (app (M ConLeche.uint8OfNatName []) (natLitVal M x.toNat))) (byteListVal M xs) := rfl

theorem byteLitVal_eq (M : Name → List Nat → V) (b : ByteArray) :
    byteLitVal M b = app (M ConLeche.byteArrayMkName [])
      (app (app (M ConLeche.arrayMkName [0]) (M ConLeche.uint8Name [])) (byteListVal M b.data.toList)) :=
  rfl

/-- The byte list's application clauses. -/
def ByteListOk (M : Name → List Nat → V) : List UInt8 → Prop
  | [] => AppliesTo (M ConLeche.listNilName [0]) (M ConLeche.uint8Name [])
  | x :: xs =>
    (AppliesTo (M ConLeche.listConsName [0]) (M ConLeche.uint8Name []) ∧
      (NatLitOk M x.toNat ∧ AppliesTo (M ConLeche.uint8OfNatName []) (natLitVal M x.toNat)) ∧
      AppliesTo (app (M ConLeche.listConsName [0]) (M ConLeche.uint8Name []))
        (app (M ConLeche.uint8OfNatName []) (natLitVal M x.toNat))) ∧
    ByteListOk M xs ∧
    AppliesTo (app (app (M ConLeche.listConsName [0]) (M ConLeche.uint8Name []))
        (app (M ConLeche.uint8OfNatName []) (natLitVal M x.toNat))) (byteListVal M xs)

/-- A byte array literal's constructor form is well-formed. -/
def ByteLitOk (M : Name → List Nat → V) (b : ByteArray) : Prop :=
  (AppliesTo (M ConLeche.arrayMkName [0]) (M ConLeche.uint8Name []) ∧ ByteListOk M b.data.toList ∧
    AppliesTo (app (M ConLeche.arrayMkName [0]) (M ConLeche.uint8Name []))
      (byteListVal M b.data.toList)) ∧
  AppliesTo (M ConLeche.byteArrayMkName [])
    (app (app (M ConLeche.arrayMkName [0]) (M ConLeche.uint8Name [])) (byteListVal M b.data.toList))

theorem strLitVal_eq (M : Name → List Nat → V) (s : String) :
    strLitVal M s =
      app (app (M ConLeche.stringOfByteArrayName []) (byteLitVal M s.toUTF8)) pt := rfl

/-- A string literal's meaning is well-formed: its bytes' byte array literal, and
`String.ofByteArray` applies to it and then to the point. -/
def StrLitOk (M : Name → List Nat → V) (s : String) : Prop :=
  ByteLitOk M s.toUTF8 ∧ AppliesTo (M ConLeche.stringOfByteArrayName []) (byteLitVal M s.toUTF8) ∧
    AppliesTo (app (M ConLeche.stringOfByteArrayName []) (byteLitVal M s.toUTF8)) pt

/-- The character list of a string literal's old constructor form (`strLitOfList`, task #662),
as a value. -/
noncomputable def charListVal (M : Name → List Nat → V) (cs : List Char) : V :=
  cs.foldr (init := app (M ConLeche.listNilName [0]) (M ConLeche.charName []))
    fun c acc =>
      app (app (app (M ConLeche.listConsName [0]) (M ConLeche.charName []))
        (app (M ConLeche.charOfNatName []) (natLitVal M c.toNat))) acc

theorem charListVal_cons (M : Name → List Nat → V) (c : Char) (cs : List Char) :
    charListVal M (c :: cs) =
      app (app (app (M ConLeche.listConsName [0]) (M ConLeche.charName []))
        (app (M ConLeche.charOfNatName []) (natLitVal M c.toNat))) (charListVal M cs) := rfl

/-- The character list's application clauses. -/
def CharListOk (M : Name → List Nat → V) : List Char → Prop
  | [] => AppliesTo (M ConLeche.listNilName [0]) (M ConLeche.charName [])
  | c :: cs =>
    (AppliesTo (M ConLeche.listConsName [0]) (M ConLeche.charName []) ∧
      (NatLitOk M c.toNat ∧ AppliesTo (M ConLeche.charOfNatName []) (natLitVal M c.toNat)) ∧
      AppliesTo (app (M ConLeche.listConsName [0]) (M ConLeche.charName []))
        (app (M ConLeche.charOfNatName []) (natLitVal M c.toNat))) ∧
    CharListOk M cs ∧
    AppliesTo (app (app (M ConLeche.listConsName [0]) (M ConLeche.charName []))
        (app (M ConLeche.charOfNatName []) (natLitVal M c.toNat))) (charListVal M cs)

/-- The old constructor form of a string literal is well-formed. -/
def StrOfListOk (M : Name → List Nat → V) (s : String) : Prop :=
  CharListOk M s.toList ∧ AppliesTo (M ConLeche.stringOfListName []) (charListVal M s.toList)

/-! ## The invariant -/

/-- **The semantic invariant on checker terms** (see the module docstring). -/
def WellDenoted (M : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V) :
    (BVarIdx → V) → Expr → Prop
  | ρ, .forallE A B =>
    WellDenoted M φ σ ρ A ∧ IsTy (eval M φ σ ρ A) ∧
    (∀ x, x ∈ˢ eval M φ σ ρ A → WellDenoted M φ σ (push x ρ) B) ∧
    (∀ x, x ∈ˢ eval M φ σ ρ A → IsTy (eval M φ σ (push x ρ) B))
  | ρ, .lam A b =>
    WellDenoted M φ σ ρ A ∧ IsTy (eval M φ σ ρ A) ∧
    (∀ x, x ∈ˢ eval M φ σ ρ A → WellDenoted M φ σ (push x ρ) b)
  | ρ, .app f a =>
    WellDenoted M φ σ ρ f ∧ WellDenoted M φ σ ρ a ∧ AppliesTo (eval M φ σ ρ f) (eval M φ σ ρ a)
  | ρ, .letE _ v b => WellDenoted M φ σ ρ v ∧ WellDenoted M φ σ (push (eval M φ σ ρ v) ρ) b
  | ρ, .proj _ i e => WellDenoted M φ σ ρ e ∧ FieldOk (i + 1) (eval M φ σ ρ e)
  | _, .lit (.natVal n) => NatLitOk M n
  | _, .lit (.strVal s) => StrLitOk M s
  | _, .lit (.byteArrayVal b) => ByteLitOk M b
  | _, .bvar _ => True
  | _, .fvar _ _ => True
  | _, .sort _ => True
  | _, .const _ _ => True

/-- **A graded type**: well-denoted, and its value a type. -/
def WellDenotedTy (M : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (e : Expr) : Prop :=
  WellDenoted M φ σ ρ e ∧ IsTy (eval M φ σ ρ e)

section Clauses
variable (M : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V)

@[simp] theorem WD_bvar (i : Nat) : WellDenoted M φ σ ρ (.bvar i) = True := by
  rw [WellDenoted]
@[simp] theorem WD_fvar (l : Nat) (ty : Expr) : WellDenoted M φ σ ρ (.fvar l ty) = True := by
  rw [WellDenoted]
@[simp] theorem WD_sort (u : Level) : WellDenoted M φ σ ρ (.sort u) = True := by
  rw [WellDenoted]
@[simp] theorem WD_const (n : Name) (us : List Level) :
    WellDenoted M φ σ ρ (.const n us) = True := by rw [WellDenoted]
theorem WD_app (f a : Expr) :
    WellDenoted M φ σ ρ (.app f a) =
      (WellDenoted M φ σ ρ f ∧ WellDenoted M φ σ ρ a ∧
        AppliesTo (eval M φ σ ρ f) (eval M φ σ ρ a)) := by rw [WellDenoted]
theorem WD_lam (A b : Expr) :
    WellDenoted M φ σ ρ (.lam A b) =
      (WellDenoted M φ σ ρ A ∧ IsTy (eval M φ σ ρ A) ∧
        ∀ x, x ∈ˢ eval M φ σ ρ A → WellDenoted M φ σ (push x ρ) b) := by rw [WellDenoted]
theorem WD_forallE (A B : Expr) :
    WellDenoted M φ σ ρ (.forallE A B) =
      (WellDenoted M φ σ ρ A ∧ IsTy (eval M φ σ ρ A) ∧
        (∀ x, x ∈ˢ eval M φ σ ρ A → WellDenoted M φ σ (push x ρ) B) ∧
        (∀ x, x ∈ˢ eval M φ σ ρ A → IsTy (eval M φ σ (push x ρ) B))) := by rw [WellDenoted]
theorem WD_letE (T v b : Expr) :
    WellDenoted M φ σ ρ (.letE T v b) =
      (WellDenoted M φ σ ρ v ∧ WellDenoted M φ σ (push (eval M φ σ ρ v) ρ) b) := by
  rw [WellDenoted]
theorem WD_proj (s : Name) (i : Nat) (e : Expr) :
    WellDenoted M φ σ ρ (.proj s i e) =
      (WellDenoted M φ σ ρ e ∧ FieldOk (i + 1) (eval M φ σ ρ e)) := by rw [WellDenoted]
@[simp] theorem WD_natLit (n : Nat) : WellDenoted M φ σ ρ (.lit (.natVal n)) = NatLitOk M n := by
  rw [WellDenoted]
@[simp] theorem WD_strLit (s : String) :
    WellDenoted M φ σ ρ (.lit (.strVal s)) = StrLitOk M s := by rw [WellDenoted]
@[simp] theorem WD_byteLit (b : ByteArray) :
    WellDenoted M φ σ ρ (.lit (.byteArrayVal b)) = ByteLitOk M b := by rw [WellDenoted]

/-- A literal's constructor form is well-denoted exactly when the literal is. -/
theorem WD_natLitToConstructor (n : Nat) :
    WellDenoted M φ σ ρ (ConLeche.natLitToConstructor n) ↔
      WellDenoted M φ σ ρ (.lit (.natVal n)) := by
  cases n with
  | zero => simp [ConLeche.natLitToConstructor, NatLitOk]
  | succ n => simp [ConLeche.natLitToConstructor, NatLitOk, WD_app]

/-- A string literal's constructor form is well-formed when its bytes are, `String.ofByteArray`
applies to them, the literal is well-formed with a second field, and the application applies to
that field. -/
theorem WD_strLitToConstructor (s : String) :
    WellDenoted M φ σ ρ (ConLeche.strLitToConstructor s) ↔
      (ByteLitOk M s.toUTF8 ∧
        AppliesTo (M ConLeche.stringOfByteArrayName []) (byteLitVal M s.toUTF8)) ∧
      (StrLitOk M s ∧ FieldOk 2 (strLitVal M s)) ∧
      AppliesTo (app (M ConLeche.stringOfByteArrayName []) (byteLitVal M s.toUTF8))
        (ConLeche.field 2 (strLitVal M s)) := by
  simp only [ConLeche.strLitToConstructor, WD_app, WD_const, true_and, eval_const, eval_app,
    eval_byteLit, eval_proj, eval_strLit, WD_byteLit, List.map_nil]
  rfl

/-- The old constructor form's grading and value (task #662). -/
theorem WD_strLitOfList (s : String) :
    (WellDenoted M φ σ ρ (ConLeche.strLitOfList s) ↔ StrOfListOk M s) ∧
      eval M φ σ ρ (ConLeche.strLitOfList s) =
        app (M ConLeche.stringOfListName []) (charListVal M s.toList) := by
  have hl : ∀ cs : List Char,
      (WellDenoted M φ σ ρ (cs.foldr
          (init := .app (.const ConLeche.listNilName [.zero]) (.const ConLeche.charName []))
          fun c e => .app (.app (.app (.const ConLeche.listConsName [.zero])
            (.const ConLeche.charName []))
            (.app (.const ConLeche.charOfNatName []) (.lit (.natVal c.toNat)))) e) ↔
        CharListOk M cs) ∧
      eval M φ σ ρ (cs.foldr
          (init := .app (.const ConLeche.listNilName [.zero]) (.const ConLeche.charName []))
          fun c e => .app (.app (.app (.const ConLeche.listConsName [.zero])
            (.const ConLeche.charName []))
            (.app (.const ConLeche.charOfNatName []) (.lit (.natVal c.toNat)))) e)
        = charListVal M cs := by
    intro cs
    induction cs with
    | nil => simp [WD_app, CharListOk, charListVal, Level.eval]
    | cons c cs ih =>
      simp only [List.foldr_cons, WD_app, WD_const, true_and, WD_natLit, eval_app, eval_const,
        eval_natLit, ih.1, ih.2]
      refine ⟨?_, rfl⟩
      simp only [CharListOk, List.map_cons, List.map_nil, Level.eval]
  simp only [ConLeche.strLitOfList, WD_app, WD_const, true_and, (hl _).1, eval_const,
    eval_app, (hl _).2, StrOfListOk, List.map_nil]

theorem WD_byteLitToConstructor (b : ByteArray) :
    WellDenoted M φ σ ρ (ConLeche.byteLitToConstructor b) ↔
      WellDenoted M φ σ ρ (.lit (.byteArrayVal b)) := by
  have hl : ∀ xs : List UInt8,
      (WellDenoted M φ σ ρ (xs.foldr
          (init := .app (.const ConLeche.listNilName [.zero]) (.const ConLeche.uint8Name []))
          fun x e => .app (.app (.app (.const ConLeche.listConsName [.zero])
            (.const ConLeche.uint8Name []))
            (.app (.const ConLeche.uint8OfNatName []) (.lit (.natVal x.toNat)))) e) ↔
        ByteListOk M xs) ∧
      eval M φ σ ρ (xs.foldr
          (init := .app (.const ConLeche.listNilName [.zero]) (.const ConLeche.uint8Name []))
          fun x e => .app (.app (.app (.const ConLeche.listConsName [.zero])
            (.const ConLeche.uint8Name []))
            (.app (.const ConLeche.uint8OfNatName []) (.lit (.natVal x.toNat)))) e)
        = byteListVal M xs := by
    intro xs
    induction xs with
    | nil => simp [WD_app, ByteListOk, byteListVal, Level.eval]
    | cons x xs ih =>
      simp only [List.foldr_cons, WD_app, WD_const, true_and, WD_natLit, eval_app, eval_const,
        eval_natLit, ih.1, ih.2]
      refine ⟨?_, rfl⟩
      simp only [ByteListOk, List.map_cons, List.map_nil, Level.eval]
  simp only [ConLeche.byteLitToConstructor, ConLeche.byteLitData, WD_app, WD_const, true_and,
    (hl _).1, eval_const,
    eval_app, (hl _).2, WD_byteLit, ByteLitOk, List.map_cons, List.map_nil, Level.eval]

end Clauses

/-- **The graded β step** at a redex that is not the point: the λ is not the point, so it is a
graph, whose domain the application clause fixes; β is `app_lamV` and the reduct is graded. -/
theorem WD_beta {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} {A b a : Expr}
    (h : WellDenoted M φ σ ρ (.app (.lam A b) a))
    (hne : eval M φ σ ρ (.app (.lam A b) a) ≠ pt) :
    eval M φ σ ρ a ∈ˢ eval M φ σ ρ A ∧
    WellDenoted M φ σ ρ a ∧ WellDenoted M φ σ (push (eval M φ σ ρ a) ρ) b ∧
    eval M φ σ ρ (.app (.lam A b) a) = eval M φ σ (push (eval M φ σ ρ a) ρ) b := by
  rw [WD_app, WD_lam] at h
  obtain ⟨⟨-, -, hbody⟩, ha, hap⟩ := h
  have hlne : eval M φ σ ρ (.lam A b) ≠ pt := by
    intro h0; apply hne; rw [eval_app, h0, app_pt]
  have hgraph : eval M φ σ ρ (.lam A b) =
      graph (fun x => eval M φ σ (push x ρ) b) (eval M φ σ ρ A) := by
    rw [eval_lam] at hlne ⊢; exact lamV_eq_graph hlne
  have haA : eval M φ σ ρ a ∈ˢ eval M φ σ ρ A := by
    rw [hgraph] at hap; exact (appliesTo_graph.mp hap).2
  refine ⟨haA, ha, hbody _ haA, ?_⟩
  rw [eval_app, eval_lam, app_lamV haA]

/-! ## The congruences

One per `eval` congruence, each by the same induction. -/

section Congr
variable {M : Name → List Nat → V} {φ : LevelParam → Nat}

theorem WD_congr_σ {d : Nat} {σ σ' : Nat → V} (hσ : ∀ l, l < d → σ l = σ' l) :
    ∀ {e : Expr} (ρ : BVarIdx → V), Expr.fvarsBelow d e →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M φ σ' ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l => intro _ _; cases l <;> simp
  | app f a ihf iha =>
    intro ρ h
    rw [WD_app, WD_app, ihf ρ h.1, iha ρ h.2, eval_congr_σ hσ ρ h.1, eval_congr_σ hσ ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h
    rw [WD_lam, WD_lam, iht ρ h.1, eval_congr_σ hσ ρ h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)))
  | forallE ty b iht ihb =>
    intro ρ h
    rw [WD_forallE, WD_forallE, iht ρ h.1, eval_congr_σ hσ ρ h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_σ hσ _ h.2]
  | letE ty v b _ ihv ihb =>
    intro ρ h
    rw [WD_letE, WD_letE, ihv ρ h.2.1, eval_congr_σ hσ ρ h.2.1, ihb _ h.2.2]
  | proj s i e ih =>
    intro ρ h
    rw [WD_proj, WD_proj, ih ρ h, eval_congr_σ hσ ρ (e := e) h]

theorem WD_fvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V) (ρ : BVarIdx → V) :
    WellDenoted M φ σ ρ e ↔ WellDenoted M φ σ' ρ e := by
  have hb : Expr.fvarsBelow 0 e := by
    induction e <;> simp_all [Expr.hasFvar, Expr.fvarsBelow]
  exact WD_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) ρ hb

theorem WD_congr_ρ {σ : Nat → V} :
    ∀ {e : Expr} {k : Nat} {ρ ρ' : BVarIdx → V}, e.looseBVarsBounded k = true →
      (∀ i, i < k → ρ i = ρ' i) → (WellDenoted M φ σ ρ e ↔ WellDenoted M φ σ ρ' e) := by
  have hpush : ∀ {k : Nat} {ρ ρ' : BVarIdx → V}, (∀ i, i < k → ρ i = ρ' i) →
      ∀ x i, i < k + 1 → push x ρ i = push x ρ' i := by
    intro k ρ ρ' hρ x i hi
    cases i with
    | zero => rfl
    | succ j => exact hρ j (by omega)
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _ _ _ _; simp
  | lit l => intro _ _ _ _ _; cases l <;> simp
  | app f a ihf iha =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    rw [WD_app, WD_app, ihf h.1 hρ, iha h.2 hρ, eval_congr_ρ h.1 hρ, eval_congr_ρ h.2 hρ]
  | lam ty b iht ihb =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    rw [WD_lam, WD_lam, iht h.1 hρ, eval_congr_ρ h.1 hρ]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb h.2 (hpush hρ x))))
  | forallE ty b iht ihb =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    rw [WD_forallE, WD_forallE, iht h.1 hρ, eval_congr_ρ h.1 hρ]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb h.2 (hpush hρ x))) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_ρ h.2 (hpush hρ x)]
  | letE ty v b _ ihv ihb =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    rw [WD_letE, WD_letE, ihv h.1.2 hρ, eval_congr_ρ h.1.2 hρ, ihb h.2 (hpush hρ _)]
  | proj s i e ih =>
    intro k ρ ρ' h hρ
    simp only [Expr.looseBVarsBounded] at h
    rw [WD_proj, WD_proj, ih h hρ, eval_congr_ρ (e := e) h hρ]

theorem WD_closed {σ : Nat → V} {e : Expr} (h : e.looseBVarsBounded 0 = true)
    (ρ ρ' : BVarIdx → V) : WellDenoted M φ σ ρ e ↔ WellDenoted M φ σ ρ' e :=
  WD_congr_ρ h fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem WD_congr_φ {ps : List Name} {φ' : LevelParam → Nat} (hφ : ∀ p ∈ ps, φ p = φ' p)
    {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), e.allLevelParamsDefined ps = true →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M φ' σ ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l => intro _ _; cases l <;> simp
  | app f a ihf iha =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    rw [WD_app, WD_app, ihf ρ h.1, iha ρ h.2, eval_congr_φ hφ ρ h.1, eval_congr_φ hφ ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    rw [WD_lam, WD_lam, iht ρ h.1, eval_congr_φ hφ ρ h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)))
  | forallE ty b iht ihb =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    rw [WD_forallE, WD_forallE, iht ρ h.1, eval_congr_φ hφ ρ h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_φ hφ _ h.2]
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    rw [WD_letE, WD_letE, ihv ρ h.1.2, eval_congr_φ hφ ρ h.1.2, ihb _ h.2]
  | proj s i e ih =>
    intro ρ h; simp only [Expr.allLevelParamsDefined] at h
    rw [WD_proj, WD_proj, ih ρ h, eval_congr_φ hφ ρ (e := e) h]

end Congr

/-! ## The substitution laws -/

section Subst
variable {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}

/-- **Truthfulness through instantiation** (the substituted term closed and graded). -/
theorem WD_instantiate1 {v : Expr} (hv : v.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V), WellDenoted M φ σ ρ v →
      (WellDenoted M φ σ ρ (e.instantiate1 v k) ↔
        WellDenoted M φ σ (instE k (eval M φ σ ρ v) ρ) e) := by
  have hv' : ∀ (ρ ρ' : BVarIdx → V), WellDenoted M φ σ ρ v → WellDenoted M φ σ ρ' v :=
    fun ρ ρ' h => (WD_closed hv ρ ρ').mp h
  intro e
  induction e with
  | bvar i =>
    intro k ρ hwv
    by_cases h1 : i = k
    · subst h1; simp [Expr.instantiate1, hwv]
    · by_cases h2 : i > k
      · simp [Expr.instantiate1, h1, h2]
      · simp [Expr.instantiate1, h1, h2]
  | fvar | sort | const => intro _ _ _; simp [Expr.instantiate1]
  | lit l => intro _ _ _; cases l <;> simp [Expr.instantiate1]
  | app f a ihf iha =>
    intro k ρ hwv
    simp only [Expr.instantiate1]
    rw [WD_app, WD_app, ihf k ρ hwv, iha k ρ hwv, eval_instantiate1 hv, eval_instantiate1 hv]
  | lam ty b iht ihb =>
    intro k ρ hwv
    simp only [Expr.instantiate1]
    rw [WD_lam, WD_lam, iht k ρ hwv, eval_instantiate1 hv]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [ihb (k + 1) (push x ρ) (hv' _ _ hwv), push_instE, eval_closed hv (push x ρ) ρ]
  | forallE ty b iht ihb =>
    intro k ρ hwv
    simp only [Expr.instantiate1]
    rw [WD_forallE, WD_forallE, iht k ρ hwv, eval_instantiate1 hv]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · rw [ihb (k + 1) (push x ρ) (hv' _ _ hwv), push_instE, eval_closed hv (push x ρ) ρ]
    · rw [eval_instantiate1 hv, push_instE, eval_closed hv (push x ρ) ρ]
  | letE ty w b _ ihw ihb =>
    intro k ρ hwv
    simp only [Expr.instantiate1]
    rw [WD_letE, WD_letE, ihw k ρ hwv, eval_instantiate1 hv,
      ihb (k + 1) _ (hv' _ _ hwv), push_instE, eval_closed hv (push _ ρ) ρ]
  | proj s i e ih =>
    intro k ρ hwv
    simp only [Expr.instantiate1]
    rw [WD_proj, WD_proj, ih k ρ hwv, eval_instantiate1 hv]

/-- Substitution at the outermost binder — the β/ζ transport form. -/
theorem WD_inst0 {v : Expr} (hv : v.looseBVarsBounded 0 = true) (e : Expr) {ρ : BVarIdx → V}
    (hwv : WellDenoted M φ σ ρ v) :
    WellDenoted M φ σ ρ (e.instantiate1 v) ↔
      WellDenoted M φ σ (push (eval M φ σ ρ v) ρ) e := by
  rw [WD_instantiate1 hv e 0 ρ hwv, instE_zero]

/-- **Opening a binder at a free variable**, for the invariant. -/
theorem WD_open {d : Nat} {ty e : Expr} (he : Expr.fvarsBelow d e) (x : V) (ρ : BVarIdx → V) :
    WellDenoted M φ (setF σ d x) ρ (e.instantiate1 (.fvar d ty)) ↔
      WellDenoted M φ σ (push x ρ) e := by
  rw [WD_inst0 (by simp [Expr.looseBVarsBounded]) e (by simp), eval_fvar, setF_same]
  exact (WD_congr_σ (fun l hl => setF_lt x hl) _ he)

/-- **Closing a binder**, for the invariant. -/
theorem WD_abstract1 {d : Nat} {ty e : Expr} (hc : Expr.fvarConsistent d ty e)
    (hb : e.looseBVarsBounded 0 = true) (hw : Expr.WScoped (d + 1) e) (x : V)
    (ρ : BVarIdx → V) :
    WellDenoted M φ σ (push x ρ) (e.abstract1 d) ↔ WellDenoted M φ (setF σ d x) ρ e := by
  have hround := ConLeche.abstract1_instantiate1 (ty := ty) e 0 hc hb
  rw [← WD_open (ty := ty) (ConLeche.WScoped.abstract1 0 hw).fvarsBelow x ρ, hround]

/-- **ζ is an identity**, at every valuation (no binder, so no regime). -/
theorem eval_zeta {T v b : Expr} (hv : v.looseBVarsBounded 0 = true) (ρ : BVarIdx → V) :
    eval M φ σ ρ (.letE T v b) = eval M φ σ ρ (b.instantiate1 v) := by
  rw [eval_letE, eval_inst0 hv]

theorem WD_zeta {T v b : Expr} (hv : v.looseBVarsBounded 0 = true) {ρ : BVarIdx → V} :
    WellDenoted M φ σ ρ (.letE T v b) ↔
      WellDenoted M φ σ ρ v ∧ WellDenoted M φ σ ρ (b.instantiate1 v) := by
  rw [WD_letE]
  exact ⟨fun h => ⟨h.1, (WD_inst0 hv b h.1).mpr h.2⟩,
    fun h => ⟨h.1, (WD_inst0 hv b h.1).mp h.2⟩⟩

/-- **Level instantiation**, for the invariant. -/
theorem WD_instLevels {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    (ks : List Name) (us : List Level) :
    ∀ (e : Expr) (ρ : BVarIdx → V),
      WellDenoted M φ σ ρ (e.instantiateLevelParams ks us) ↔
        WellDenoted M (Level.substFn φ ks us) σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _; simp [Expr.instantiateLevelParams]
  | lit l => intro _; cases l <;> simp [Expr.instantiateLevelParams]
  | app f a ihf iha =>
    intro ρ; simp only [Expr.instantiateLevelParams]
    rw [WD_app, WD_app, ihf, iha, eval_instLevels, eval_instLevels]
  | lam ty b iht ihb =>
    intro ρ; simp only [Expr.instantiateLevelParams]
    rw [WD_lam, WD_lam, iht, eval_instLevels]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _)))
  | forallE ty b iht ihb =>
    intro ρ; simp only [Expr.instantiateLevelParams]
    rw [WD_forallE, WD_forallE, iht, eval_instLevels]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_instLevels]
  | letE ty v b _ ihv ihb =>
    intro ρ; simp only [Expr.instantiateLevelParams]
    rw [WD_letE, WD_letE, ihv, eval_instLevels, ihb]
  | proj s i e ih =>
    intro ρ; simp only [Expr.instantiateLevelParams]
    rw [WD_proj, WD_proj, ih, eval_instLevels]

/-- A stored term at a constant's levels, for the invariant (`eval_instLevels_assign`). -/
theorem WD_instLevels_assign {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {ps : List Name} {us : List Level} (hlen : us.length = ps.length) {e : Expr}
    (hps : e.allLevelParamsDefined ps = true) (ρ : BVarIdx → V) :
    WellDenoted M φ σ ρ (e.instantiateLevelParams ps us)
      ↔ WellDenoted M (Level.assign ps (us.map (Level.eval φ))) σ ρ e := by
  rw [WD_instLevels]
  exact WD_congr_φ (fun p hp => (assign_map_eval φ ps us hlen p hp).symm) ρ hps

/-- The literal clauses read the model at the literal's constants only. -/
theorem natLitOk_congr {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    (hz : (env.find? ConLeche.natZeroName).isSome = true)
    (hs : (env.find? ConLeche.natSuccName).isSome = true) (n : Nat) :
    (NatLitOk M n ↔ NatLitOk M' n) ∧ natLitVal M n = natLitVal M' n := by
  induction n with
  | zero => simp [NatLitOk, natLitVal, hM _ hz]
  | succ n ih => simp [NatLitOk, natLitVal, hM _ hs, ih.1, ih.2]

/-- A byte array literal's clauses and value, across models agreeing on its constants. -/
theorem byteLitOk_congr {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    (h : ConLeche.byteLitStored env = true) (b : ByteArray) :
    (ByteLitOk M b ↔ ByteLitOk M' b) ∧ byteLitVal M b = byteLitVal M' b := by
  obtain ⟨-, hZ, hS, -, hBM, -, hAM, hU, hUO, -, hLN, hLC⟩ := ConLeche.byteLitStored_iff.mp h
  have hn := natLitOk_congr hM hZ hS
  have hbl : ∀ xs : List UInt8, (ByteListOk M xs ↔ ByteListOk M' xs) ∧
      byteListVal M xs = byteListVal M' xs := by
    intro xs
    induction xs with
    | nil => simp [ByteListOk, byteListVal, hM _ hU, hM _ hLN]
    | cons x xs ih =>
      simp only [ByteListOk, byteListVal_cons, hM _ hLC, hM _ hU, hM _ hUO,
        (hn x.toNat).1, (hn x.toNat).2, ih.1, ih.2]
      simp
  refine ⟨?_, ?_⟩
  · simp only [ByteLitOk, (hbl _).1, (hbl _).2, hM _ hBM, hM _ hAM, hM _ hU]
  · rw [byteLitVal_eq, byteLitVal_eq, (hbl _).2, hM _ hBM, hM _ hAM, hM _ hU]

/-- **Environment growth**, for the invariant. -/
theorem WD_congr_M {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {φ : LevelParam → Nat} {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), e.constsResolve env = true →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M' φ σ ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l =>
    intro ρ h
    cases l with
    | natVal n =>
      simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
      simpa using (natLitOk_congr hM h.1.2 h.2 n).1
    | strVal s =>
      obtain ⟨hb, -, hO⟩ := ConLeche.strLitStored_iff.mp
        (by simpa [ConLeche.Expr.constsResolve] using h)
      obtain ⟨h1, h2⟩ := byteLitOk_congr hM hb s.toUTF8
      simp only [WD_strLit, StrLitOk, h1, h2, hM _ hO]
    | byteArrayVal b =>
      exact (byteLitOk_congr hM (by simpa [ConLeche.Expr.constsResolve] using h) b).1
  | app f a ihf iha =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_app, WD_app, ihf ρ h.1, iha ρ h.2, eval_congr_M hM ρ h.1, eval_congr_M hM ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_lam, WD_lam, iht ρ h.1, eval_congr_M hM ρ h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)))
  | forallE ty b iht ihb =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_forallE, WD_forallE, iht ρ h.1, eval_congr_M hM ρ h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_M hM _ h.2]
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_letE, WD_letE, ihv ρ h.1.2, eval_congr_M hM ρ h.1.2, ihb _ h.2]
  | proj s i e ih =>
    intro ρ h; simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_proj, WD_proj, ih ρ h.2, eval_congr_M hM ρ (e := e) h.2]

/-! ## Spines and fields -/

/-- **A spine's grading depends on its head only through the head's grading and value**:
it transfers along an equal-valued graded head (δ's and the head congruences' shape). -/
theorem WD_mkAppN_head {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {ρ : BVarIdx → V} :
    ∀ (as : List Expr) {f f' : Expr}, eval M φ σ ρ f = eval M φ σ ρ f' →
      WellDenoted M φ σ ρ f' → WellDenoted M φ σ ρ (Expr.mkAppN f as) →
      WellDenoted M φ σ ρ (Expr.mkAppN f' as) ∧
        eval M φ σ ρ (Expr.mkAppN f as) = eval M φ σ ρ (Expr.mkAppN f' as)
  | [], _, _, heq, hf', _ => ⟨hf', heq⟩
  | a :: as, f, f', heq, hf', h => by
    have hrec := WD_mkAppN_head (M := M) (φ := φ) (σ := σ) (ρ := ρ) as
      (f := .app f a) (f' := .app f' a) (by rw [eval_app, eval_app, heq])
    have hsub : ∀ (g : Expr) (bs : List Expr), WellDenoted M φ σ ρ (Expr.mkAppN g bs) →
        WellDenoted M φ σ ρ g := by
      intro g bs
      induction bs generalizing g with
      | nil => exact id
      | cons b bs ih => intro hg; exact ((WD_app M φ σ ρ g b) ▸ ih _ hg).1
    have hfa : WellDenoted M φ σ ρ (.app f a) := hsub _ as h
    rw [WD_app] at hfa
    exact hrec (by rw [WD_app, ← heq]; exact ⟨hf', hfa.2⟩) h

/-- A field of the point is the point. -/
theorem field_pt : ∀ i : Nat, field i (pt : V) = pt
  | 0 => sfst_pt
  | i + 1 => by simp only [field, ssnd_pt]; exact field_pt i

end Subst

/-! ## The context discipline and the frame -/

/-- **The free variables are well-placed at `σ`**: every leaf's value lies in what its
annotation denotes, and the annotation is a graded type (see the module docstring). -/
def FvarsOk (M : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V) (e : Expr) : Prop :=
  ∀ l ∈ e.fvarLeaves, σ l.1 ∈ˢ eval M φ σ ρ₀ l.2 ∧ WellDenotedTy M φ σ ρ₀ l.2

/-- A subject's syntactic frame — the three scoping premises every claim carries. -/
def Frame (d : Nat) (e : Expr) : Prop :=
  Expr.WScoped d e ∧ e.looseBVarsBounded 0 = true ∧ Expr.LeavesBounded e

/-- No new free-variable leaf. -/
def LeavesSub (e' e : Expr) : Prop :=
  ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves

theorem FvarsOk.of_subset {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {e e' : Expr} (h : FvarsOk M φ σ e) (hs : LeavesSub e' e) : FvarsOk M φ σ e' :=
  fun l hl => h l (hs l hl)

/-- **Opening a binder keeps the discipline**: at a value `x` of the (graded) domain, the
opened body's leaves are placed at the valuation setting level `d` to `x`.  Every old leaf
sits below `d`, and so does every annotation (`WScoped_leaves`), so their reading does not
see level `d`. -/
theorem FvarsOk.open {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {d : Nat} {ty body : Expr} (hty : FvarsOk M φ σ ty) (hbody : FvarsOk M φ σ body)
    (hwty : Expr.WScoped d ty) (hwb : Expr.WScoped d body)
    {x : V} (hx : x ∈ˢ eval M φ σ ρ₀ ty) (hT : WellDenotedTy M φ σ ρ₀ ty) :
    FvarsOk M φ (setF σ d x) (body.instantiate1 (.fvar d ty)) := by
  -- an old leaf: below `d`, its annotation scoped below it
  have hold : ∀ {e : Expr}, Expr.WScoped d e → FvarsOk M φ σ e → ∀ l ∈ e.fvarLeaves,
      setF σ d x l.1 ∈ˢ eval M φ (setF σ d x) ρ₀ l.2 ∧
        WellDenotedTy M φ (setF σ d x) ρ₀ l.2 := by
    intro e hw hok l hl
    obtain ⟨hlt, hwl⟩ := Expr.WScoped_leaves e hw l hl
    have hfb : Expr.fvarsBelow d l.2 := (hwl.mono (Nat.le_of_lt hlt)).fvarsBelow
    have hag : ∀ k, k < d → setF σ d x k = σ k := fun k hk => setF_lt x hk
    obtain ⟨hm, hwd, hty'⟩ := hok l hl
    refine ⟨?_, ?_, ?_⟩
    · rw [setF_lt x hlt, eval_congr_σ hag _ hfb]; exact hm
    · exact (WD_congr_σ hag _ hfb).mpr hwd
    · rw [eval_congr_σ hag _ hfb]; exact hty'
  intro l hl
  rcases Expr.fvarLeaves_instantiate1 body 0 hl with h2 | h2
  · exact hold hwb hbody l h2
  · rw [Expr.fvarLeaves] at h2
    rcases List.mem_cons.mp h2 with rfl | h3
    · have hfb : Expr.fvarsBelow d ty := hwty.fvarsBelow
      have hag : ∀ k, k < d → setF σ d x k = σ k := fun k hk => setF_lt x hk
      refine ⟨?_, ?_, ?_⟩
      · rw [setF_same, eval_congr_σ hag _ hfb]; exact hx
      · exact (WD_congr_σ hag _ hfb).mpr hT.1
      · rw [eval_congr_σ hag _ hfb]; exact hT.2
    · exact hold hwty hty l h3

end ConLeche.Sem
