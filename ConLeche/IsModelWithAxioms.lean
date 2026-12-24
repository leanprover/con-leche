module

public import ConLeche.IsModel
public import ConLeche.Modular

@[expose] public section

/-!
# What a model is, where the input declares axioms of its own

With `--allow-axioms` the checker accepts any axiom, and says nothing about whether it holds.  What
such a run shows of a declaration is conditional on the axioms the declaration depends on:
`IsModelWithAxioms V model D` says that every declaration of `D` holds in `model` as `IsModel` says
it (`ModelOf`), if the type of every non-standard axiom it depends on is non-empty in `model`.

* **Depends on** (`AxiomOf`) is what `#print axioms` lists: through every constant a declaration
  mentions, the proof of a theorem included, whatever the order of the declarations.  An axiom
  nothing uses, `sorryAx` above all, says nothing about any other declaration.
* **An axiom assumes that its type is non-empty, and nothing else.**  For data, `axiom n : T` says as
  much here as `axiom h : Nonempty T` followed by `opaque n : T := Classical.choice h`: the condition is
  the same (`satisfiable_nonempty`, `ConLeche/Semantics/IsModelBasis.lean`), and of the value of `n`, as
  of any opaque constant, only its membership in `T` is claimed (`ModelOf`).
* So the model chooses the value, and a later axiom that describes it may be false: of `axiom n : Nat`
  and `axiom h : n = 5`, nothing is claimed of what uses `h`.  An axiom with a property is better
  declared at a subtype, `axiom n : {n : Nat // n = 5}`.
* The type of `sorryAx` is empty in every model of `Bool`, so nothing is claimed of a declaration
  that uses it.

`D` is a set of declarations, as its membership predicate; of a file `ds` it is `(· ∈ ds)`.
-/

namespace ConLeche

open SetTheory

universe w

/-- **The axioms the checker justifies**: Lean's three, and those of its compiler, which the
checker accepts at their usual statements only. -/
def standardAxioms : List Name :=
  [propextName, choiceName, quotSoundName, trustCompilerName, ofReduceNatName, ofReduceBoolName]

/-- **The other axioms of the declarations `ds`**, `sorryAx` among them. -/
def nonStdAxioms (ds : List Declaration) : List ConstantVal :=
  ds.filterMap fun
    | .axiomDecl cv => if standardAxioms.contains cv.name then none else some cv
    | _ => none

/-- **The type of `cv` is non-empty in `model`**, at all values of its level parameters. -/
def Satisfiable {V : Type w} [SetTheory V] (model : Name → List Nat → V) (cv : ConstantVal) :
    Prop :=
  ∀ vals : List Nat, vals.length = cv.levelParams.length →
    ∃ x, x ∈ˢ Expr.eval model (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type

/-- The names a constant of an inductive block mentions: its type's, and a recursor's rules'.  A
type's constructors are constants of its block. -/
def ConstantInfo.mentions (c : ConstantInfo) : List Name :=
  c.type.readNames ++
    match c with
    | .recInfo _ _ _ _ rules => rules.flatMap fun r => r.ctor :: r.rhs.readNames
    | _ => []

/-- **The names a declaration mentions**: in its type, and in its value, the proof of a theorem
included; an inductive block's in all its constants. -/
def Declaration.mentions : Declaration → List Name
  | .axiomDecl cv | .quotDecl _ cv => cv.type.readNames
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v => cv.type.readNames ++ v.readNames
  | .indDecl block _ => block.flatMap ConstantInfo.mentions

/-- **The declaration `d` depends on the non-standard axiom `a`**: it is that axiom, or it mentions
a constant whose declaration, one of `D`, depends on it. -/
inductive AxiomOf (D : Declaration → Prop) : Declaration → ConstantVal → Prop
  | self {d a} : a ∈ nonStdAxioms [d] → AxiomOf D d a
  | mention {d d' a} : D d' → (∃ n ∈ d.mentions, n ∈ d'.names) → AxiomOf D d' a → AxiomOf D d a

/-- **`model` is a model of the declarations `D`, as far as their axioms allow**: every one holds
whose non-standard axioms all have non-empty types in `model`. -/
def IsModelWithAxioms (V : Type w) [SetTheory V] (model : Name → List Nat → V)
    (D : Declaration → Prop) : Prop :=
  ∀ d, D d → (∀ a, AxiomOf D d a → Satisfiable model a) → ∀ c ∈ d.constants, ModelOf model c

/-! ## Equivalent readings -/

section Readings

variable {V : Type w} [SetTheory V] {model : Name → List Nat → V} {D : Declaration → Prop}

/-- An axiom a declaration of `D` depends on is one of `D`. -/
theorem AxiomOf.declared {d : Declaration} {a : ConstantVal} (h : AxiomOf D d a) (hd : D d) :
    ∃ d', D d' ∧ a ∈ nonStdAxioms [d'] := by
  induction h with
  | self ha => exact ⟨_, hd, ha⟩
  | mention hd' _ _ ih => exact ih hd'

/-- **A dependence is one among fewer declarations**, where no declaration left out depends on an
axiom. -/
theorem AxiomOf.restrict {D' : Declaration → Prop} (hout : ∀ d, D' d → ¬ D d → ∀ a, ¬ AxiomOf D' d a)
    {d : Declaration} {a : ConstantVal} (h : AxiomOf D' d a) : D d → AxiomOf D d a := by
  induction h with
  | self ha => exact fun _ => .self ha
  | @mention d d' a hd' hm ha ih =>
    intro _
    by_cases hD : D d'
    · exact .mention hD hm (ih hD)
    · exact absurd ha (hout d' hd' hD a)

/-- **Every declaration holds, or it depends on an axiom whose type is empty.** -/
theorem isModelWithAxioms_iff_or : IsModelWithAxioms V model D ↔
    ∀ d, D d → (∀ c ∈ d.constants, ModelOf model c) ∨ ∃ a, AxiomOf D d a ∧ ¬ Satisfiable model a := by
  refine forall₂_congr fun d _ => ⟨fun h => ?_, ?_⟩
  · by_cases hs : ∀ a, AxiomOf D d a → Satisfiable model a
    · exact .inl (h hs)
    · simp only [Classical.not_forall] at hs
      obtain ⟨a, ha, hn⟩ := hs
      exact .inr ⟨a, ha, hn⟩
  · rintro (h | ⟨a, ha, hn⟩) hs
    · exact h
    · exact absurd (hs a ha) hn

/-- **Where nothing is assumed, it is `IsModel`**: where every declaration that contributes a
constant depends on satisfiable axioms only.  `sorryAx` contributes none, so that a file may
declare it. -/
theorem isModelWithAxioms_iff
    (h : ∀ d, D d → d.constants ≠ [] → ∀ a, AxiomOf D d a → Satisfiable model a) :
    IsModelWithAxioms V model D ↔ IsModel V model fun c => ∃ d, D d ∧ c ∈ d.constants := by
  constructor
  · rintro hM c ⟨d, hd, hc⟩
    exact hM d hd (h d hd (List.ne_nil_of_mem hc)) c hc
  · exact fun hM d hd _ c hc => hM c ⟨d, hd, hc⟩

/-- **Of a file whose non-standard axioms are all satisfiable**, in particular of one that has
none, it is `IsModel`. -/
theorem isModelWithAxioms_iff_of_satisfiable {ds : List Declaration}
    (h : ∀ a ∈ nonStdAxioms ds, Satisfiable model a) :
    IsModelWithAxioms V model (· ∈ ds) ↔ IsModel V model (· ∈ constantsOf ds) := by
  rw [isModelWithAxioms_iff fun d hd _ a ha => ?_]
  · simp only [constantsOf, List.mem_flatMap]
  · obtain ⟨d', hd', hm⟩ := ha.declared hd
    refine h a ?_
    unfold nonStdAxioms at hm ⊢
    simp only [List.mem_filterMap, List.mem_singleton] at hm ⊢
    obtain ⟨_, rfl, hm⟩ := hm
    exact ⟨_, hd', hm⟩

/-- **The set `S` of declarations of `D` is closed**: with a declaration it has every one that
declares a constant the declaration mentions. -/
def ClosedPart (D S : Declaration → Prop) : Prop :=
  (∀ d, S d → D d) ∧
    ∀ d d', S d → D d' → (∃ n ∈ d.mentions, n ∈ d'.names) → S d'

/-- **By closed parts of the input**, with no transitive closure: every closed part whose
non-standard axioms are all satisfiable holds. -/
theorem isModelWithAxioms_iff_closed : IsModelWithAxioms V model D ↔
    ∀ S, ClosedPart D S → (∀ d, S d → ∀ a ∈ nonStdAxioms [d], Satisfiable model a) →
      ∀ d, S d → ∀ c ∈ d.constants, ModelOf model c := by
  constructor
  · intro hM S hS hsat d hd
    refine hM d (hS.1 d hd) fun a ha => ?_
    clear hM
    induction ha with
    | self ha => exact hsat _ hd _ ha
    | mention hd' hn _ ih => exact ih (hS.2 _ _ hd hd' hn)
  · intro h d hd hsat
    exact h (fun d => D d ∧ ∀ a, AxiomOf D d a → Satisfiable model a)
      ⟨fun _ h => h.1, fun _ _ h hd' hn => ⟨hd', fun a ha => h.2 a (.mention hd' hn ha)⟩⟩
      (fun _ h a ha => h.2 a (.self ha)) d ⟨hd, hsat⟩

end Readings

end ConLeche
