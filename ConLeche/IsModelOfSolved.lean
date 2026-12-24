module

public import ConLeche.IsModelWithAxioms

@[expose] public section

/-!
# What a model of a challenge is, where the solution may use axioms of its own

A challenge leaves holes, and a solution fills them.  With `--allow-axioms` the solution may declare any
axiom, and what a declaration of the challenge is worth depends on the axioms the solution fills its
holes with: `IsModelOfSolved V modelS model S C` says that every declaration of the challenge `C` holds
in `model`, if the axioms behind the holes it depends on have non-empty types in the solution's model
`modelS`, a model of the solution `S` as far as its own axioms allow (`IsModelWithAxioms V modelS S`).

* **A hole** is a declaration whose value uses `sorry`, or a non-standard axiom.  It is read as the axiom
  of its statement (`Declaration.asHole`), so that what a declaration depends on (`AxiomOf`) is the holes
  it needs.
* **The axioms behind a hole** are those the solution's declaration of the same name depends on.
* Of a declaration that uses `sorry` otherwise, in its type say, nothing is claimed.

What the challenge's holes say is not a condition: that is what the solution shows.
-/

namespace ConLeche

open SetTheory

universe w

/-- **A declaration whose value uses `sorry`, read as the axiom of its statement.**  One that takes the
name of a standard axiom stays as it is. -/
def Declaration.asHole : Declaration → Declaration
  | d@(.defnDecl cv v _) | d@(.thmDecl cv v) | d@(.opaqueDecl cv v) =>
    if usesSorry v && !(standardAxioms.contains cv.name || cv.name == sorryAxName) then .axiomDecl cv
    else d
  | d => d

/-- **The declaration `d` of the challenge `C` depends on the hole `h`.** -/
def HoleOf (C : Declaration → Prop) (d : Declaration) (h : ConstantVal) : Prop :=
  AxiomOf (fun e => ∃ c, C c ∧ c.asHole = e) d.asHole h

/-- **`model` is a model of the challenge `C`, as far as the axioms of the solution `S` allow**, which
`modelS` interprets. -/
def IsModelOfSolved (V : Type w) [SetTheory V] (modelS model : Name → List Nat → V)
    (S C : Declaration → Prop) : Prop :=
  ∀ d, C d →
    (∀ h, HoleOf C d h → h.name ≠ sorryAxName ∧
      ∀ s, S s → h.name ∈ s.names → ∀ a, AxiomOf S s a → Satisfiable modelS a) →
    ∀ c ∈ d.constants, ModelOf model c

/-! ## A solution with no axioms of its own -/

/-- **Where the solution declares no axioms but the standard ones**, every declaration of the challenge
holds that uses no `sorry` but in a hole. -/
theorem IsModelOfSolved.of_no_axioms {V : Type w} [SetTheory V] {modelS model : Name → List Nat → V}
    {S C : Declaration → Prop} (h : IsModelOfSolved V modelS model S C)
    (hS : ∀ s, S s → nonStdAxioms [s] = []) {d : Declaration} (hd : C d)
    (hs : ∀ a, HoleOf C d a → a.name ≠ sorryAxName) : ∀ c ∈ d.constants, ModelOf model c :=
  h d hd fun a ha => ⟨hs a ha, fun s hs _ b hb => by
    obtain ⟨d', hd', hb'⟩ := hb.declared hs
    rw [hS d' hd'] at hb'
    exact nomatch hb'⟩

end ConLeche
