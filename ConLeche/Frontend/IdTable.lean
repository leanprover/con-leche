module

public import Std.Data.HashMap.Basic
/- The laws of `IdTable` below are proved here, beside the structure (the
Std.HashMap pattern: the representation carries its own verification). -/
import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
# The stream-index tables

`IdTable`, the stream-index-keyed table the parse state uses for
names, levels and expressions.  lean4export emits ids densely and in
order, and a dense `Array` serves them without hashing; the sparse
overflow map keeps the hand-written arena fixtures with gaps and
out-of-order ids working (`_tmp/arena-tests/good/sparse-name-index`,
`level-index-out-of-order`).
-/

namespace ConLeche.Frontend

/-! ## The stream-index tables

`IdTable` is the partial map from stream indices the parse state keeps
for names, levels and expressions.  lean4export emits ids densely and
in increasing order, so the common insert is a push onto the dense
array — O(1), no hashing, and in place while the table is unshared
(which the state discipline of `ExportC.lean` keeps it).  A gap or an
out-of-order id goes to the sparse overflow map, which is what keeps
the hand-written arena fixtures working; the map is otherwise never
touched. -/

/-- A stream-index-keyed partial map: dense prefix, sparse overflow. -/
structure IdTable (α : Type) where
  dense : Array α := #[]
  sparse : Std.HashMap Nat α := {}

/-- The value at a stream index, dense array first. -/
@[inline] def IdTable.get? (t : @& IdTable α) (i : Nat) : Option α :=
  if h : i < t.dense.size then some t.dense[i] else t.sparse[i]?

/-- Bind a stream index.  The dense case is a push; a rebinding below
the frontier overwrites; anything beyond the frontier goes sparse.
`t` is mentioned once per expression so the array stays unshared and
the push is in place. -/
def IdTable.insert (t : IdTable α) (i : Nat) (x : α) : IdTable α :=
  if i == t.dense.size then { t with dense := t.dense.push x }
  else if h : i < t.dense.size then { t with dense := t.dense.set i x h }
  else { t with sparse := t.sparse.insert i x }

/-- A table with index 0 bound (the implicit `Name.anonymous` /
`Level.zero` of the format). -/
def IdTable.singleton (x : α) : IdTable α := { dense := #[x] }

/-- Is the index bound?  The parse asks before every insert (task #290:
lean4export writes every index once, and a stream that rebinds one is
malformed — a bound entry never changes, which is what lets a theorem
about the file read an entry off the line that bound it).  The common
case — the index is the dense frontier and nothing is sparse — costs
the two comparisons and no hashing. -/
def IdTable.bound (t : @& IdTable α) (i : Nat) : Bool :=
  if i < t.dense.size then true
  else if t.sparse.isEmpty then false
  else t.sparse.contains i

/-- **Mark the table linear** (task #331): the identity
(`IdTable.markLinear_eq`), which at run time sets the runtime's
linearity bit on both arrays, so that a copy of either — a push while a
second reference to the table is alive — panics instead of silently
copying.  To be
applied where a table is created at run time, never on a closed term
(the rounds parse marks its own arrays: `round0`, `roundR`). -/
@[never_extract, noinline]
def IdTable.markLinear (t : IdTable α) : IdTable α :=
  { dense := t.dense.markLinear, sparse := t.sparse.markLinear }

/-! ### The table is its naive map

`get?` is the abstraction of the dense-plus-sparse table to the partial
map it represents, and these three laws say the operations are the
naive map's — a function from stream indices, rebound one index at a
time.  Nothing about the dense frontier or the overflow map is visible
through `get?`, and these are the only facts the semantic layer uses
about the table (task #261). -/

theorem IdTable.get?_singleton (x : α) (i : Nat) :
    (IdTable.singleton x).get? i = if i = 0 then some x else none := by
  simp [IdTable.get?, IdTable.singleton]

theorem IdTable.get?_insert (t : IdTable α) (i : Nat) (x : α) (j : Nat) :
    (t.insert i x).get? j = if j = i then some x else t.get? j := by
  unfold IdTable.insert
  by_cases hi : i = t.dense.size
  · subst hi
    simp only [BEq.rfl, ↓reduceIte, IdTable.get?, Array.size_push]
    by_cases hj : j < t.dense.size + 1
    · rw [dite_eq_left hj, Array.getElem_push]
      by_cases hj' : j < t.dense.size
      · simp [hj', Nat.ne_of_lt hj']
      · have : j = t.dense.size := by omega
        simp [this]
    · have h1 : j ≠ t.dense.size := by omega
      have h2 : ¬ j < t.dense.size := by omega
      simp [hj, h1, h2]
  · have hne : (i == t.dense.size) = false := by simp [hi]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : i < t.dense.size
    · simp only [hlt, ↓reduceDIte, IdTable.get?, Array.size_set]
      by_cases hj : j < t.dense.size
      · simp only [hj, ↓reduceDIte, Array.getElem_set]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      · have : j ≠ i := by omega
        simp [hj, this]
    · simp only [hlt, ↓reduceDIte, IdTable.get?]
      by_cases hj : j < t.dense.size
      · have : j ≠ i := by omega
        simp [hj, this]
      · rw [dite_eq_right hj, dite_eq_right hj, Std.HashMap.getElem?_insert]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]

/-- `bound` is `get?` answering: the sparse map's emptiness test is
only a shortcut. -/
theorem IdTable.bound_eq (t : IdTable α) (i : Nat) : t.bound i = (t.get? i).isSome := by
  unfold IdTable.bound IdTable.get?
  by_cases hi : i < t.dense.size
  · simp [hi]
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    by_cases he : t.sparse.isEmpty
    · simp only [he, ↓reduceIte]
      simp [Std.HashMap.getElem?_of_isEmpty he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact Std.HashMap.contains_eq_isSome_getElem?

end ConLeche.Frontend
