module

public import ConLeche.OleanInput
public import ConLeche.IsModelWithAxioms

@[expose] public section

/-!
# What a constant of an `.olean` file depends on

`IsModelWithAxioms` (`ConLeche/IsModelWithAxioms.lean`) for the constants an import closure holds
(`ClosureEntry`).  An `.olean` file stores constants, not declarations, and two modules may each hold a
theorem of one name with two proofs.  So a constant depends on an axiom (`EntryAxiomOf`)

* through what it mentions (`CEntryF.mentions`): in its type, its value (the proof of a theorem
  included) and a recursor's rules; an inductive type mentions its constructors and the types declared
  with it, a constructor its type, a recursor the types it is declared with;
* and, a name standing for all constants of that name in the closure, through every other constant of
  its name; an inductive type through its recursors.

`EntriesModelOfSolved` is `IsModelOfSolved` (`ConLeche/IsModelOfSolved.lean`) for a challenge and its
solution in `.olean` files.
-/

namespace ConLeche.Frontend.Olean

open ConLeche

/-- **`e` is a constant of a module of the closure of `roots`**, as its file has it. -/
def ClosureEntry (sp : Roots) (fs : FS) (roots : Array Name) (e : CEntryF Name Expr) : Prop :=
  ∃ m d, InClosure sp fs roots m ∧ ViewOf sp fs m d ∧ e ∈ d.constants

/-- **The names the constant `e` mentions.** -/
def CEntryF.mentions (e : CEntryF Name Expr) : List Name :=
  e.type.readNames ++
    match e.kind with
    | .defn v _ _ | .thm v _ | .opaq v _ => v.readNames
    | .induct _ _ all ctors .. => all ++ ctors
    | .ctor ind .. => [ind]
    | .recur all _ _ _ _ rules .. => all ++ rules.flatMap fun r => r.1 :: r.2.2.readNames
    | _ => []

/-- `r` is a recursor declared with the type `e`. -/
def CEntryF.RecursorOf (r e : CEntryF Name Expr) : Prop :=
  ∃ all np ni nmo nmi rules k iu, r.kind = .recur all np ni nmo nmi rules k iu ∧ e.name ∈ all

/-- **The constant `e` depends on the non-standard axiom `a`**, among the constants `C`: it is that
axiom, or a constant it mentions, one of its name, or one of its recursors depends on it. -/
inductive EntryAxiomOf (C : CEntryF Name Expr → Prop) : CEntryF Name Expr → ConstantVal → Prop
  | self {e u} : e.kind = .ax u → standardAxioms.contains e.name = false → EntryAxiomOf C e e.cv
  | mention {e e' a} : C e' → e'.name ∈ e.mentions ∨ e'.name = e.name ∨ e'.RecursorOf e →
      EntryAxiomOf C e' a → EntryAxiomOf C e a

/-- **A constant whose value uses `sorry`, read as the axiom of its statement** (`Declaration.asHole`). -/
def CEntryF.asHole (e : CEntryF Name Expr) : CEntryF Name Expr :=
  match e.kind with
  | .defn v _ _ | .thm v _ | .opaq v _ =>
    if usesSorry v && !(standardAxioms.contains e.name || e.name == sorryAxName) then
      { e with kind := .ax false }
    else e
  | _ => e

/-- **The constant `e` of the challenge `C` depends on the hole `h`.** -/
def EntryHoleOf (C : CEntryF Name Expr → Prop) (e : CEntryF Name Expr) (h : ConstantVal) : Prop :=
  EntryAxiomOf (fun x => ∃ c, C c ∧ c.asHole = x) e.asHole h

end ConLeche.Frontend.Olean

namespace ConLeche

open SetTheory Frontend.Olean

universe w

/-- **`model` is a model of the constants `C` of `.olean` files, as far as their axioms allow**: each
one holds whose non-standard axioms all have non-empty types in `model`. -/
def EntriesModelWithAxioms (V : Type w) [SetTheory V] (model : Name → List Nat → V)
    (C : CEntryF Name Expr → Prop) : Prop :=
  ∀ e, C e → (∀ a, EntryAxiomOf C e a → Satisfiable model a) →
    ∀ c ∈ entryConstants e, ModelOf model c

/-- **`model` is a model of the constants `C` of a challenge, as far as the axioms of the solution's
constants `S` allow**, which `modelS` interprets. -/
def EntriesModelOfSolved (V : Type w) [SetTheory V] (modelS model : Name → List Nat → V)
    (S C : CEntryF Name Expr → Prop) : Prop :=
  ∀ e, C e →
    (∀ h, EntryHoleOf C e h → ∀ s, S s → s.name = h.name → ∀ a, EntryAxiomOf S s a →
      Satisfiable modelS a) →
    ∀ c ∈ entryConstants e, ModelOf model c

end ConLeche
