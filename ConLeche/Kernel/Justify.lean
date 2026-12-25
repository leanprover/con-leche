module

public import ConLeche.Kernel.AxiomRule

@[expose] public section

/-!
# Axioms justified by a solution

A file may declare more axioms than the standard ones when a **solution** justifies them: a
second file, checked as usual, whose environment holds a constant of the same name and the
same type.  Holes and axioms are one concept: a definition, theorem or opaque constant whose
value uses `sorryAx` is the axiom of its statement (`sideRecord` makes it the axiom record; the
checker reads a theorem and an axiom alike, neither unfolds).

**The rule** (`Solution.justifies`).  An axiom `cv` of the input, at the environment `E`, is
justified by the solution when

* the solution has a constant of `cv`'s name whose statement is `cv` up to a positional renaming of
  the level parameters (`sameStatement`), of any kind; and
* everything `cv`'s type reads, and what that reads in turn (`Solution.follows`), is the same
  constant in both environments (`Solution.shares`): the solution's constant, or the statement of a
  solution definition, theorem or axiom, up to the names of its level parameters (`refines`), with
  the same projection table.

So the input's model can take the solution model's value for the axiom: the two models agree on
everything its type reads.  The built-in axioms and the placeholder `sorryAx` keep their own check.

The binary's version is `ConLeche/Cached/Justify.lean`; it accepts what this one accepts
(`justifyWhy_iff`, `ConLeche/Verify/Cached/Cone.lean`).
-/

namespace ConLeche

/-! ## Which declarations offer a statement -/

/-- **A definition, theorem or opaque constant whose value uses a hole is the axiom of its
statement**, where a solution may justify it (`IsModel` reads it so: `Declaration.records` reads
such a definition, every theorem and every opaque constant by its statement).  A declaration at a
built-in axiom's name keeps its own check. -/
def sideRecord : Declaration → Declaration
  | d@(.defnDecl cv v _) | d@(.thmDecl cv v) | d@(.opaqueDecl cv v) =>
    if !builtinAxiomName cv.name && Expr.mentionsAnyConst [sorryAxName] v then .axiomDecl cv
    else d
  | d => d

/-- **The declarations a run checks**: the input's, and with a solution every one whose value
uses a hole as the axiom of its statement. -/
def sideRecords : Option Env → List Declaration → List Declaration
  | none, ds => ds
  | some _, ds => ds.map sideRecord

/-- **The statement a declaration offers to a solution**: an axiom's, other than a built-in one (one
whose value uses a hole is an axiom by then, `sideRecord`), and not at a name whose
constant the checker computes with (`computedName`). -/
def justifiable : Declaration → Option ConstantVal
  | .axiomDecl cv =>
    if builtinAxiomName cv.name || computedName cv.name then none else some cv
  | _ => none

/-! ## The comparison -/

/-- Two lists of level-parameter names a renaming relates: as many, neither with a repeat. -/
def levelsRenaming (ps ps' : List Name) : Bool :=
  ps.length == ps'.length && decide ps.Nodup && decide ps'.Nodup

/-- **The input's statement `cv` is the solution's `cv'`**, up to the names of the level
parameters. -/
def sameStatement (cv cv' : ConstantVal) : Bool :=
  decide (cv' = cv) ||
    levelsRenaming cv.levelParams cv'.levelParams && decide (cv'.atLps cv.levelParams = cv)

/-- **The input's constant `ci` is a copy of the solution's `ci'`**: the same, or, for a definition,
theorem or axiom at a name no pin reserves, the solution's at the input's level-parameter names.  A
constant of an inductive block is copied as it is: ι reads a recursor's rules and its constructors
at their own names, and a block's constants share its level-parameter names. -/
def copyOf (ci' ci : ConstantInfo) : Bool :=
  let ps := ci.toConstantVal.levelParams
  decide (ci' = ci) ||
    ci'.isStmtKind && !reservedBasisNames.contains ci'.toConstantVal.name &&
      levelsRenaming ci'.toConstantVal.levelParams ps && decide (ci'.atLps ps = ci)

/-- **The input's constant refines the solution's**: a copy of it, or a copy of the statement of a
solution definition, theorem or axiom, but not at a compiler-trust operation's name, whose
constant the checker computes with and reads only as itself. -/
def refines (ci ci' : ConstantInfo) : Bool :=
  copyOf ci' ci ||
    match ci with
    | .axiomInfo _ => ci'.isStmtKind && !reduceOpNames.contains ci'.toConstantVal.name &&
      copyOf (.axiomInfo ci'.toConstantVal) ci
    | _ => false

/-- **The solution of an input**: the solution's environment, and the input's declarations, which say
what the input declares in one block. -/
structure Solution where
  /-- The solution's environment. -/
  env : Env
  /-- The input's declarations. -/
  input : List Declaration

/-- The solution a run over `ds` reads. -/
def solutionOf (justify : Option Env) (ds : List Declaration) : Option Solution :=
  justify.map fun e => ⟨e, ds⟩

/-- The names the input declares in one block with `n`. -/
def Solution.mates (S : Solution) (n : Name) : List Name :=
  S.input.flatMap fun
    | .indDecl block _ => if (block.map (·.name)).contains n then block.map (·.name) else []
    | _ => []

/-- **What the justification follows from a constant**: what its laws read, a type former's
constructors and its block's recursors (`T.rec` at every member), its mates in the input, and
what its projection table reads.  So a block is shared whole or not at all. -/
def Solution.entryNeeds (S : Solution) (findT : Name → Option ProjTable) (ci : ConstantInfo) :
    List Name :=
  ci.needs ++
    (match ci with
      | .indInfo _ caps => caps.ctors ++ caps.all.map (·.str "rec")
      | _ => []) ++
    S.mates ci.toConstantVal.name ++
    (match findT ci.toConstantVal.name with
      | some t => t.needs
      | none => [])

/-- What the justification follows from the name `n` in the input's environment `E`. -/
def Solution.follows (S : Solution) (E : Env) (n : Name) : List Name :=
  match E.find? n with
  | some ci => S.entryNeeds E.findTable? ci
  | none => []

/-- **The input and the solution share the constant `n`**: the input's refines the solution's, with
the same projection table. -/
def Solution.shares (S : Solution) (E : Env) (n : Name) : Bool :=
  match E.find? n, S.env.find? n with
  | some ci, some ci' => refines ci ci' && decide (E.findTable? n = S.env.findTable? n)
  | _, _ => false

/-- **The solution justifies the statement `cv`** at the input's environment `E`: it has a constant
of the name with this statement, and shares everything the type reads, and what that reads in
turn. -/
def Solution.justifies (S : Solution) (E : Env) (cv : ConstantVal) : Bool :=
  match S.env.find? cv.name with
  | none => false
  | some c => sameStatement cv c.toConstantVal &&
      (closeNames (S.follows E) E.consts.length cv.type.needs).all (S.shares E)

end ConLeche
