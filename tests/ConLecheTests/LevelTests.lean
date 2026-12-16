module

public import ConLeche.Verify.Level
/- The `#guard`s are EVALUATED, so the module is needed at the meta level too. -/
meta import ConLeche.Kernel.Level

public section

/-!
# The level comparison

`Level.isEquiv` and `Level.leq` are complete (`Level.isEquiv_iff`, `Level.leq_iff`).  The
checks below are lean4#15198's test (`tests/elab/levelEquiv.lean`, the complete comparison
official adopted in v4.38.0), the pair from the Zulip thread (lean4lean › Universes) that
official v4.37.0 and the earlier comparison here did not identify, and a few `≤` cases.
-/

namespace ConLecheTests.LevelTests

open ConLeche ConLeche.Level

private def p (s : String) : Level := .param (.str .anonymous s)
private def n : Nat → Level
  | 0 => .zero
  | k + 1 => .succ (n k)
private def plus (l : Level) : Nat → Level
  | 0 => l
  | k + 1 => .succ (plus l k)

private def a := p "a"
private def b := p "b"
private def c := p "c"
private def u := p "u"
private def v := p "v"

-- lean4#15198, `tests/elab/levelEquiv.lean`
#guard isEquiv (.max a b) (.max b a)
#guard isEquiv (.max (n 0) a) a
#guard !isEquiv (.max (n 1) a) a
#guard isEquiv (.imax (n 0) a) a
#guard isEquiv (.imax (n 1) a) a
#guard isEquiv (.imax a (n 0)) (n 0)
#guard isEquiv (.imax a (.imax b c)) (.imax (.max a b) c)
#guard isEquiv (.max (plus a 2) (plus a 3)) (plus a 3)
#guard isEquiv (.max (plus a 2) (.max b (plus a 3))) (.max (plus a 3) b)
#guard !isEquiv (.max (plus a 2) (.max b (plus a 3))) (plus a 3)
#guard isEquiv (.max u (.imax u v)) (.max u v)
#guard isEquiv (.imax (.max u v) v) (.imax u v)
#guard isEquiv (.imax u u) u
#guard isEquiv (.imax u (.imax v v)) (.imax u v)
#guard !isEquiv u v
#guard !isEquiv (plus u 3) (plus u 5)
#guard isEquiv (.imax (.imax u v) (.imax u v)) (.imax u v)
#guard isEquiv (.max (.imax u v) (.max u v)) (.max u v)
#guard isEquiv (.imax u (.max u v)) (.max u v)
#guard isEquiv (.imax (.max u v) u) (.imax v u)

-- The Zulip pair: `U = max (imax (u+1) u) 1` and `V = max U (u+1)` are equal; official
-- v4.37.0 does not identify them.
private def U := Level.max (.imax (.succ u) u) (n 1)
#guard isEquiv (.max U (.succ u)) U
#guard leq (.succ u) (.max (n 1) (.imax (.succ u) u))
#guard isEquiv (.max (.succ u) (n 1)) (.max (n 1) (.imax (.succ u) u))

-- `≤`
#guard leq .zero u
#guard !leq (n 1) u
#guard leq (n 1) (.succ u)
#guard !leq (.succ u) (.imax (.succ u) u)
#guard leq (.imax u v) (.max u v)
#guard !leq (.max u v) (.imax u v)
#guard leq (.imax a (.imax b c)) (.max a (.max b c))
#guard !leq (n 2) (.max (.imax (n 2) a) (.succ a))
#guard leq (n 2) (.max (n 1) (.succ (.succ a)))

-- The canonical form (task #678): duplicates merge, dominated pieces go, the order of
-- the pieces does not matter.
#guard norm (.max u (.max u u)) == norm u
#guard norm (.max (.max a b) c) == norm (.max c (.max b a))
#guard norm (.max (plus a 2) (plus a 3)) == norm (plus a 3)
#guard norm (.max u (.imax u v)) == norm (.max u v)
#guard norm (.imax a (.imax b c)) == norm (.imax (.max b a) c)
#guard norm (.max (.succ u) (n 1)) == norm (.max (n 1) (.imax (.succ u) u))
#guard !(norm (.max (n 1) a) == norm a)
#guard !(norm u == norm v)

-- Lists: pointwise, `false` on a length mismatch.
#guard isEquivList [.max a b, .imax u u] [.max b a, u]
#guard !isEquivList [a] [a, a]

/-- info: 'ConLeche.Level.isEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConLeche.Level.isEquiv_iff

/-- info: 'ConLeche.Level.norm_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConLeche.Level.norm_eq_iff

end ConLecheTests.LevelTests
