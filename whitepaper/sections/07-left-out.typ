#import "../lib.typ": *

= What we left out <sec:left-out>

The fragment of §2–§4 is the real checker with everything removed that
does not change the shape of the argument. This section lists what was
removed, each with a short account of what the real proof does about
it and links to the code. Then it describes where the real proof's
architecture differs from the fragment's on the features they share.

== Dropped features

#left-out[Projections][Lean's primitive projection `e.i`, the `i`-th
field of a structure value `e`. For every inductive type with one
constructor and no index the checker stores #src("ConLeche/Kernel/Install.lean", 63, 70)[a
projection table], the fields' types read off the constructor. The
real checker #src("ConLeche/Rules/Rel.lean", 195, 210)[reduces a projection of a
constructor application to that field] and #src("ConLeche/Rules/Rel.lean", 706, 714)[infers its type from
the table]\; in the model a structure value is the tagged tuple of
@sec:ext-eta and a projection reads a component, which
#src("ConLeche/Model/Inductives/BlockTables.lean", 201, 207)[the
install of the table] establishes
(#src("ConLeche/Model/Inductives/StructTower.lean", 235, 238)[its typing law]
and #src("ConLeche/Model/Inductives/StructTower.lean", 265, 266)[its ι law]).]

#left-out[Mutual inductive types][Several types declared together,
each constructor free to mention any of them. The real checker
checks such a block the same way as a single type, with
a tuple of operators, one per type of the block, and each type's
family is a component of their #src("ConLeche/SetTheory/Derive/LfpTuple.lean", 9, 13)[simultaneous
least fixed point]. The argument is the one for a single type, with
more indices, so this document skips it.]

#left-out[Nat and String literals, and the fast Nat path][Numerals and
strings are terms of their own; the checker expands a numeral to its
constructor form when reduction needs it
(#src("ConLeche/Rules/Rel.lean", 151, 153)[natLit]), reduces a string's
first field to its bytes (#src("ConLeche/Rules/Rel.lean", 157, 159)[strProj]) and folds #src("ConLeche/Rules/Rel.lean", 168, 171)[`Nat.succ`] and #src("ConLeche/Rules/Rel.lean", 175, 180)[the
binary `Nat` operations] on literals with machine arithmetic. The folding is sound only for
the operations as the toolchain defines them, so the checker compares
each stream's definition against #src("ConLeche/Kernel/NatOpPins.lean", 8, 21)[a pinned copy] and the model
#src("ConLeche/Model/NatEqs.lean", 533, 536)[establishes the operations' recurrences] from that comparison.]

#left-out[Quotients][`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and the
axiom `Quot.sound` have #src("ConLeche/Kernel/Basis/Quot.lean", 8, 14)[a built-in pin] and are modelled by #src("ConLeche/SetTheory/Derive/Quot.lean", 141, 143)[the
set-theoretic quotient of a set by a relation], for which the pinned
constants are #src("ConLeche/Model/BasisQuot.lean", 211, 215)[shown to be members of their types].]

#left-out[Pinned blocks][In the fragment `False` is whatever empty
proposition the stream declares. The real checker has hand-written
copies of the toolchain's `Eq`, `Nat`, `Empty`, `False` and the quotient
`Quot`
(#src("ConLeche/Kernel/Basis/False.lean", 37, 39)[`False`, for instance],
#src("ConLeche/Kernel/Basis/Builder.lean", 8, 17)[the builder]). A
stream block that carries a pin's names is checked and stored like any
other block, and then
#src("ConLeche/Kernel/Basis.lean", 142, 149)[compared with the pin]
up to the universe parameters it declares; a block that disagrees, or
any other declaration that takes a pinned name, is rejected. A
quotient record stores its pin, at the universe parameters it
declares, and one that disagrees with the pin is declined. The main
theorem names neither `False` nor `Eq`: their declarations' own
clauses make them the empty set and equality in every model. The pins
let a corollary read those clauses off a stream that declares the
names.]

#left-out[Axioms][The fragment has none outside the holes of
@sec:compare, which a solution fills. Checked on its own, the real
checker accepts exactly Lean's three standard axioms: `propext` and `Classical.choice`,
each #src("ConLeche/Kernel/StdAxioms.lean", 8, 15)[pinned to the toolchain's statement] and each #src("ConLeche/Model/AxiomMem.lean", 280, 282)[true in the
model] (`propext` by the extensionality of truth values, `choice` by
the set theory's axiom of choice), and `Quot.sound` as
part of the pinned `Quot` block above. Any other axiom record declines
the stream, with two tolerated exceptions: a declared but unused
`sorryAx` installs nothing, and Lean's deprecated compiler-trust axioms are
accepted as pinned definitions of their own types.]

#left-out[Opaques][The fragment has definitions and theorems
(@sec:modular), the latter stored as their statements. The real
checker never unfolds a theorem or an opaque: #src("ConLeche/Rules/Rel.lean", 145, 148)[only a definition
unfolds].]

#left-out[Structure η and unit-likeness][The checker has
#src("ConLeche/Rules/Rel.lean", 453, 456)[structure η] and
#src("ConLeche/Rules/Rel.lean", 551, 551)[unit-likeness] as Lean has them;
@sec:ext-eta and @sec:ext-unit derive both from extensionality.]

#left-out[Recursors on stuck structure values][A recursor whose major
premise `h` has a structure type but does not reduce to a constructor
#src("ConLeche/Rules/Rel.lean", 307, 323)[fires on the constructor applied to `h`'s projections],
built from `h`'s type. This holds also when `h` is a proof, for example an
opaque theorem proving `A ∧ B`, which then reduces as `And.intro h.1 h.2`.]

#left-out[Memo tables, recursion budgets, the executable checker and its
bridge theorem][In the fragment the relations are the checker. The real
checker is a program, connected to the relations by further theorems
(@sec:differs).]

#left-out[The parallel check][#src("ConLeche/Cached/Decls.lean", 76, 77)[The fold] checks the declarations
one by one, each against the environment of those before it. The
executable instead builds
#src("ConLeche/Cached/StreamIndex.lean", 65, 65)[one index of the whole stream] from the declarations alone
and checks them in parallel, each against the index's view of the
declarations before it\;
#src("ConLeche/Verify/Cached/StreamIndex.lean", 526, 530)[every check passing is an accept of the fold],
which is what the one-declaration-at-a-time argument of §3 and §4 needs.]

== How the real proof differs from the fragment <sec:differs>

The differences run from the terms outwards: how variables and terms
are represented, how the relations are organised, how the executable
checker is connected to them, how the main theorem is stated, and what
surrounds the declaration fold.

*Free variables carry their types.* The paper uses named variables and a
context. The real checker keeps no context at all. When it opens a binder it
substitutes a free variable that carries its own type,
#src("ConLeche/Kernel/Expr.lean", 452, 454)[`fvar idx type`], identified by the depth at which it was opened\; so a variable is never
looked up, the relations are indexed by the opening depth in place of a
context, and two free variables are #src("ConLeche/Rules/Rel.lean", 366, 367)[compared by depth alone]. Stored types are closed
terms.

*One evaluation, on the checker's terms.* The real proof interprets the
checker's own terms.
`Expr.eval`, the function the main theorem is stated over (below), is
the paper's interpretation on the full syntax: on the fragment's terms
the two agree clause by clause. Beside the
model and the level valuation it takes two valuations of variables:
one of the de Bruijn indices under binders, as in the paper, and one
of the free variables, #src("ConLeche/Semantics/Eval.lean", 20, 21)[by the depth at which each was opened].
So opening a binder at a value only sets that valuation at one depth,
and no variable is ever shifted; a stored term, having no free
variable, reads alike at every valuation. The
#src("ConLeche/Semantics/EvalWD.lean", 113, 115)[semantic invariant] is
the paper's on the same terms, with clauses for projections and
literals. In place of a satisfied context, the claims ask that
#src("ConLeche/Semantics/EvalWD.lean", 595, 598)[every free variable's value lies in what its own type annotation denotes]
(#src("ConLeche/Model/Claims.lean", 53, 57)[the inference claim], for instance).

*Six relations, and a mode index.* Beside reduction,
definitional equality and inference the real description has three
more: #src("ConLeche/Rules/Rel.lean", 784, 793)[the certification of an argument spine against
a binder telescope] (the certified case of $iota$),
#src("ConLeche/Rules/Rel.lean", 795, 800)[pairwise definitional equality], and
#src("ConLeche/Rules/Rel.lean", 573, 612)[the congruence of two lambda telescopes]
(@sec:tax). A rule with a premise about a list or a telescope needs a
relation of its own in a mutual block; the paper inlines them into the
rules that use them. Inference also carries a
mode index, for `infer_only` (@sec:io), which the fragment
states as a relation of its own.

*The bridge and the recomposition.* Because the real checker is a
program, its proof has three parts where the paper has one. #src("ConLeche/Verify/Rules/Bridge.lean", 32, 37)[The bridge] turns an accepting
run into a derivation. The core's mutually recursive functions are a
least fixed point, and the bridge is one fixpoint induction over them in
which each step of the checker lands on one rule. #src("ConLeche/Model/Rules/Sound.lean", 44, 45)[The soundness] is the paper's
induction: one structural induction over the six relations, each case a
lemma about one rule, never mentioning the implementation. #src("ConLeche/Model/Rules/Recompose.lean", 46, 49)[The
recomposition] puts them together, claim by claim. It bridges the run,
applies the soundness, and hands the result to the declaration fold.

*The statement over `Expr.eval`.* The main theorem is stated over
#src("ConLeche/IsModel.lean", 430, 431)[`IsModel`], a notion of model of the
input stream itself: a model gives every constant a set at
the values of its universe levels, and every constant of every declaration holds in it, each
on its own. Its
terms are read by #src("ConLeche/IsModel.lean", 258, 259)[`Expr.eval`], a total
function on the checker's own terms with one equation per syntax form. A constant is a
member of what its type denotes, a definition is what its value denotes, and every recursor
rule's ι equation holds.

#src("ConLeche/Kernel/Inductives/IotaEq.lean", 108, 108)[The ι equation]
is read off the recursor's own type, as an equation under binders between the recursor applied
to a constructor and the rule's right-hand side, and its two sides denote the same set at all
values of the binders. The rule's minor
premise gives the fields and the indices, its major premise's type the constructor's levels and
parameters\; no constructor is looked up. The checker accepts a recursor only where this
reading is the one through its constructors, up to equivalent levels and the type annotations
the official kernel consumes, which mean the identity on a type by their own definitions. So a
constant behind an import
still means what its declaration says. Nothing is fixed by name: `False` is empty and `Eq`
is equality because of their declarations' own clauses, and the checker accepts a stream
declaring them only as the prelude does, which the corollaries use.

The proofs' own model is of the environment the checker builds:
#src("ConLeche/Model/Env/EnvModel.lean", 72, 91)[an assignment of the same shape], read by the same
`Expr.eval`, with laws about the stored constants. Since the checker stores every record
as the stream carries it,
#src("ConLeche/Model/IsModelBridge.lean", 256, 257)[the bridge] reads the input's clauses off
those laws, a recursor's rules through the stored rules they agree with. The paper's theorem
has the same shape over the fragment's terms (@def:input-model), with the rules of the
fragment's generated recursors read off their types; its proofs' model is of the environment
too (§3), and the step from one to the other is the proof of @thm:accepted-model.

*The cached checker and its simulation.* The core the executable runs is #src("ConLeche/Cached/CoreC.lean", 8, 11)[a
copy of the pure one] over a term representation that carries a
precomputed hash in every node, with memo tables for reduction,
equality and inference. #src("ConLeche/Verify/Cached/SimC.lean", 10, 15)[A simulation proof] shows
that every successful run of the cached core is a successful run of the
pure core, with the memo tables' invariant
preserved\; the main
theorem #src("ConLeche/Verify/Cached/MainC.lean", 43, 46)[composes it with the fold's soundness].

*Modular checking.* In the fragment, a module's context, its imported
views, and the module each context name is read from are given, and
the local checks of @sec:mod-local say what they must satisfy.
con-leche states
#src("ConLeche/Modular.lean", 217, 235)[the same checks] over its own
records. A context there is a list of the records its imports present,
in an order in which every record reads only itself and earlier
records. con-leche proves #src("ConLeche/Modular/Generic.lean", 278, 279)[the theorem]
over the interface of @sec:mod-iface, and its instance for con-leche's
models gives #src("ConLeche/Model/Modular/IsModel.lean", 65, 71)[the modular
theorem]. The executable computes a module's context from the `.olean`
files and checks the module's own records against it, one module per
run, and
#src("ConLeche/Verify/Driver/Routes.lean", 346, 347)[the runs at every module
of an import closure together give the local checks].

Over the files themselves,
#src("ConLeche/MainTheorem.lean", 121, 137)[the modular theorem] gives one model per module
of the closure, each a model of its module's constants as the `.olean` files hold them, and a
name a module sees as another module's (its header loads a part of that module holding a
constant of that name: `Sees`, over `Loads`, Lean's import lattice) has the value that
module's model gives it. A name a module never reads is seen from one module only, because
every name two loaded modules store is read into the context and checked there: two copies
of one name with different statements would make this agreement false. The fragment's
@thm:mod-input is the same statement, with seeing read off the imported views. A module's model
has no constant of type `False` where the module declares the prelude's `False` or sees it as a
module that does, since `False` then denotes the empty set.

*The frontend.* Between the export file and the declaration fold sit
a decoder and one transformation of the decoded list,
#src("ConLeche/Frontend/Prepare.lean", 172, 173)[`preparePrelude`].
It moves the declarations of a built-in copy of the toolchain's
prelude (`Eq`, `Nat`, `Bool` and their kin) to the front, the stream's
own record where it has one and the copy's where it has none, and it
moves the structural `Nat` operations that a pinned `Nat` operation is
defined from ahead of it.
#src("ConLeche/Verify/Frontend/Prepare.lean", 174, 175)[A theorem
states that it does nothing else]: the fold's input is a permutation
of the decoded list plus records of the built-in prelude, and nothing
is rewritten or generated. No theorem relates the decoded list to the
meaning of the export file: that the decoder preserves meaning is
established by review, not by proof. The fragment has no
frontend: its stream is its environment.
