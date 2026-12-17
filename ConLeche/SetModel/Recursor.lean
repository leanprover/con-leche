module

public import ConLeche.SetModel.PiTele

public section

/-!
# The abstract recursor

A recursor family over an inductive block, presented by its rules alone, and the theorem that
the rules determine it.  An `Algebra` names, for every class `c` of the family, the index
telescope and the majors at each index, the motive and the minor premises, and which
constructor and fields a major decodes as (`ctor`), with the recursive calls each field makes
(`RecField`).  Nothing here mentions `Expr`: the block's instance is
`IndSig.algebra` (`Model/Inductives/Generation.lean`), read off the generated recursor.

The recursor's graph is the inductive relation `Algebra.Eval`: the rules read as closure
conditions.  `Algebra.Sound` collects what the rules must satisfy for the graph to be a total
function on the valid calls; `Sound.value` picks the value, and `Sound.iota` is the ι law the
checker's rules need.
-/

namespace ConLeche.SetModel
open SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {k : Nat}

/-- A recursor call: the class, the index arguments and the major premise. -/
structure Call (V : Type w) (k : Nat) where
  cls : Fin k
  indices : List V
  major : V

/-- A recursive field among the constructor fields `fs`: the field at `slot`, a function of
`arity` arguments ranging over `args`, whose value at the arguments `xs` is a major of class
`cls` at the indices `indices xs`. -/
structure RecField (V : Type w) (k : Nat) (fs : List V) where
  slot : Fin fs.length
  cls : Fin k
  arity : Nat
  args : TeleS V arity
  indices : List V → List V

namespace RecField

variable {fs : List V} (r : RecField V k fs)

/-- The recursive call the field makes at the arguments `xs`. -/
@[expose] noncomputable def call (xs : List V) : Call V k :=
  ⟨r.cls, r.indices xs, appList (fs.get r.slot) xs⟩

/-- The induction hypothesis passed to the minor premise: the function from the field's
arguments to the recursor's value `f` at the call. -/
@[expose] noncomputable def hypothesis (f : Call V k → V) : V :=
  lamTele r.args fun xs => f (r.call xs)

/-- Applying the induction hypothesis to fitting arguments gives the value at the call. -/
theorem beta (f : Call V k → V) {xs : List V} (hx : FitsS r.args xs) :
    appList (r.hypothesis f) xs = f (r.call xs) := appList_lamTele _ hx

end RecField

/-- **A recursor family over `k` classes, by its rules.**  At class `c`: the index telescope
`indices c` (of `count c` binders), the set of majors `major c xs` at the indices `xs`, the
motive `motive c` and the minor premises `minor c j`.  `ctor a j fs` says that the major of the
call `a` decodes as constructor `j` with fields `fs`; `fields c j fs` lists the recursive
fields among `fs`.  The right-hand side of the rule for constructor `j` is the minor premise
applied to the fields and the induction hypotheses (`step`). -/
structure Algebra (V : Type w) (k : Nat) where
  count : Fin k → Nat
  indices : (c : Fin k) → TeleS V (count c)
  major : Fin k → List V → V
  motive : Fin k → V
  minor : Fin k → Nat → V
  fields : Fin k → Nat → (fs : List V) → List (RecField V k fs)
  ctor : Call V k → Nat → List V → Prop

namespace Algebra

variable (A : Algebra V k)

/-- A call is valid when its indices fit the index telescope and its major is a member of
the majors at those indices. -/
inductive Valid : Call V k → Prop where
  | intro {c xs x} : FitsS (A.indices c) xs → x ∈ˢ A.major c xs → Valid ⟨c, xs, x⟩

/-- The motive at the call: the type the recursor's value at `a` must inhabit. -/
@[expose] noncomputable def result (a : Call V k) : V :=
  appList (A.motive a.cls) (a.indices ++ [a.major])

/-- The rule's right-hand side: the minor premise `j` applied to the fields `fs` and to the
induction hypotheses read off `f`. -/
@[expose] noncomputable def step (c : Fin k) (j : Nat) (fs : List V) (f : Call V k → V) : V :=
  appList (A.minor c j) (fs ++ (A.fields c j fs).map fun r => r.hypothesis f)

/-- **The recursor's graph**: `Eval a v` when `a` decodes as constructor `j` with fields `fs`
and `v` is the rule's right-hand side at some `f` that is a value of the graph at every
recursive call.  The rules read as closure conditions on a relation; nothing in the definition
says the relation is a function. -/
inductive Eval : Call V k → V → Prop where
  | intro {a j fs} (f : Call V k → V) : A.ctor a j fs →
      (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → Eval (r.call xs) (f (r.call xs))) →
      Eval a (A.step a.cls j fs f)

/-- **What makes the rules determine the recursor.**  The recursor is the unique value the
rules determine: under these five facts the graph `Eval` has exactly one value at every valid
call (`Sound.total`, `Sound.functional`), and the selected value satisfies the ι law
(`Sound.iota`).

Existence needs the typing of the rules: the motive is a type (`target`), recursive calls are
valid (`child`), and the right-hand side inhabits the motive when the hypotheses do (`minor`).
The induction is the block's own (`induction`): the only fact asked of the carriers.

Uniqueness needs one sort-dependent fact, `unique`: two decodings of the same major are equal,
or the motive is a subsingleton.  This is official's `elim_only_at_universe_zero`, and the
block discharges it three ways with nothing else changing (`Stored.branchUnique`):

* at a `Prop` motive (small elimination), the motive is a truth value;
* at a positive universe level, the encoding of a constructor and its fields is injective, so
  the decoding is unique;
* at a block in `Prop` that eliminates into any sort (one constructor whose fields are proofs
  or indices), every major is the point, and the fields are a function of the indices
  (`fieldsDetermined`), so the decoding is unique again.

The negative control is a two-constructor proposition with a large motive: two decodings of
the point, a motive that is not a subsingleton, and two values in the graph; the checker's
elimination guard (`blockLargeElimAllowed`) rejects exactly that block. -/
structure Sound : Prop where
  /-- The motive at every valid call is a type. -/
  target : ∀ a, A.Valid a → IsTy (A.result a)
  /-- Every recursive call of a decoded major is valid. -/
  child : ∀ a j fs, A.ctor a j fs →
    ∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → A.Valid (r.call xs)
  /-- The rule's right-hand side inhabits the motive whenever the induction hypotheses
  inhabit the motive at the recursive calls. -/
  minor : ∀ a j fs, A.ctor a j fs → ∀ f : Call V k → V,
    (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs →
      f (r.call xs) ∈ˢ A.result (r.call xs)) → A.step a.cls j fs f ∈ˢ A.result a
  /-- Two decodings of the same major are equal, or the motive is a subsingleton. -/
  unique : ∀ a j fs j' fs', A.ctor a j fs → A.ctor a j' fs' →
    (j = j' ∧ fs = fs') ∨ ∀ x y, x ∈ˢ A.result a → y ∈ˢ A.result a → x = y
  /-- Induction over the valid calls along the recursive calls of their decodings. -/
  induction : ∀ P : Call V k → Prop,
    (∀ a j fs, A.ctor a j fs →
      (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → P (r.call xs)) → P a) →
    ∀ a, A.Valid a → P a

variable {A} (h : A.Sound)
include h

/-- Every value of the graph inhabits the motive. -/
theorem Sound.mem {a : Call V k} {v : V} (e : A.Eval a v) : v ∈ˢ A.result a := by
  induction e with
  | intro f hc _ ih => exact h.minor _ _ _ hc f ih

/-- **The graph is functional**: by `unique`, two values at the same call are equal. -/
theorem Sound.functional {a : Call V k} {v : V} (e : A.Eval a v) :
    ∀ {w}, A.Eval a w → v = w := by
  induction e with
  | @intro a j fs f hc children ih =>
    intro w other
    cases other with
    | @intro _ j' fs' g hc' children' =>
      rcases h.unique a j fs j' fs' hc hc' with ⟨rfl, rfl⟩ | sub
      · unfold step
        refine congrArg (fun ys => appList _ (fs ++ ys)) (List.map_congr_left fun r hr => ?_)
        exact lamTele_congr r.args fun xs hx => ih r hr xs hx (children' r hr xs hx)
      · exact sub _ _ (h.mem (.intro f hc children)) (h.mem (.intro g hc' children'))

/-- **The graph is total** on the valid calls, by `induction`. -/
theorem Sound.total (a : Call V k) (ha : A.Valid a) : ∃ v, A.Eval a v := by
  classical
  refine h.induction (fun b => ∃ v, A.Eval b v) (fun b j fs hc ih => ?_) a ha
  let f := fun x => if hx : ∃ v, A.Eval x v then Classical.choose hx else empty
  refine ⟨_, .intro f hc fun r hr xs hx => ?_⟩
  have ex := ih r hr xs hx
  unfold f
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

/-- The recursor: the graph's value at a valid call (by choice from `Sound.total`), `empty`
elsewhere. -/
noncomputable def Sound.value (a : Call V k) : V := by
  classical
  exact if ha : A.Valid a then Classical.choose (h.total a ha) else empty

/-- The recursor's value is in the graph. -/
theorem Sound.eval (a : Call V k) (ha : A.Valid a) : A.Eval a (h.value a) := by
  unfold value
  rw [dite_eq_left ha]
  exact Classical.choose_spec (h.total a ha)

/-- **The ι law**: at a major decoded as constructor `j` with fields `fs`, the recursor is the
rule's right-hand side with the recursor itself as the induction hypotheses. -/
theorem Sound.iota {a : Call V k} {j : Nat} {fs : List V} (ha : A.Valid a)
    (hc : A.ctor a j fs) : h.value a = A.step a.cls j fs h.value :=
  h.functional (h.eval a ha)
    (.intro h.value hc fun r hr xs hx => h.eval _ (h.child _ _ _ hc r hr xs hx))

/-- The recursor of class `c` as a set-theoretic function of the indices and the major. -/
noncomputable def Sound.leaf (c : Fin k) : V :=
  lamTele (A.indices c) fun xs => lamV (A.major c xs) fun x => h.value ⟨c, xs, x⟩

/-- The recursor of class `c` inhabits its type: the dependent function space over the indices
and the major into the motive. -/
theorem Sound.leaf_mem (c : Fin k) :
    h.leaf c ∈ˢ piTele (A.indices c) fun xs => piV (A.major c xs) fun x =>
      A.result ⟨c, xs, x⟩ :=
  lamTele_mem _ (fun _ hx => lamV_mem
    (fun _ hm => h.mem (h.eval _ (.intro hx hm)))
    (fun _ hm => h.target _ (.intro hx hm))) fun _ _ => IsTy_piV

/-- Applying the recursor of class `c` to fitting indices and a major gives its value. -/
theorem Sound.apply {c : Fin k} {xs : List V} {x : V}
    (hx : FitsS (A.indices c) xs) (hm : x ∈ˢ A.major c xs) :
    appList (h.leaf c) (xs ++ [x]) = h.value ⟨c, xs, x⟩ := by
  unfold leaf
  rw [appList_append, appList_lamTele _ hx, appList_cons, appList_nil, app_lamV hm]

end Algebra
end ConLeche.SetModel
