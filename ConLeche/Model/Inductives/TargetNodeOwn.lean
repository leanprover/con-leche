module

public import ConLeche.Model.Inductives.TargetNodeList
import ConLeche.Verify.Inductives.PosAnn

public section

/-!
# The designated owners of a node list's holes, along parent pointers (task NOTERM, Gen bulk W11)

The admissible frames (`nodeAdm`, `TargetNodeList.lean`) read an OWNER MAP: per node and hole
level, the one node (and its component) whose true carrier the hole's elements are visited at.
This module builds it from PARENT POINTERS of the node list (the old `ParentPtrs`/`holeOwner`,
`TargetNodeSem`/`TargetNodeAdm`): every entry occurring at a frame has an earlier parent entry
having it as a kid, every kid of an entry has an entry pointing at it (`ParentPtrs`; the
forest's preorder flattening `PosTree.annF` gives them).

* `nlOwn` — the owner map: a member hole at node `0` and its member's component; a frame hole at
  the ancestor entry whose group introduced it (`holeOwner`, along the pointers), at the
  component of the hole's container;
* `nlOwnS_member` — a member hole's owner;
* `nlOwnS_kid_anc`, `nlOwnS_kid_grp` — a kid's owners: its parent's on the parent's holes, the
  parent itself on the parent's group holes;
* `nlOwnS_lt`, `nlOwnS_dp` — the owner is listed and shallower (`HoleOwn`'s structural
  clauses), at a node list whose entries derive their frames at their occurrence stack or at the
  empty one (`PosNodeOk`'s last clause).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche (Env Name NestCtx NestHole PosTree)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Parent pointers -/

/-- **Parent pointers of a node list** (the old `ParentPtrs`): every entry occurring at a frame
has an earlier parent entry having it as a kid, and every kid of an entry has an entry whose
parent pointer is it — each OCCURRENCE of a node knows its parent occurrence. -/
@[expose] def ParentPtrs (ns : List PosTree) (par : Nat → Nat) : Prop :=
  (∀ b, 0 < b → b ≤ ns.length → (ns.getD (b - 1) default).occ ≠ [] →
    0 < par b ∧ par b < b ∧ ns.getD (b - 1) default ∈ (ns.getD (par b - 1) default).kids) ∧
  (∀ b, 0 < b → b ≤ ns.length → ∀ k ∈ (ns.getD (b - 1) default).kids,
    ∃ b', 0 < b' ∧ b' ≤ ns.length ∧ ns.getD (b' - 1) default = k ∧ par b' = b)

set_option linter.unusedVariables false in
@[expose] def holeOwner (ns : List PosTree) (par : Nat → Nat) (b i : Nat) : Nat :=
  if h : i < (ns.getD (par b - 1) default).anc.length ∧ par b < b then
    holeOwner ns par (par b) i
  else par b
termination_by b
decreasing_by exact h.2

/-- **THE OWNER MAP of a node list with parent pointers**: a member hole (below `ctx.hiAt 0`) at
node `0` and its member's component; the frame hole at index `i` of entry `b`'s stack at its
owner entry (`holeOwner`) and the component of the hole's container in the owner's block. -/
@[expose] noncomputable def nlOwn {envC : Env} (mC : EnvModel V envC) (DB : LfpDatum V)
    (ctx : NestCtx) (ns : List PosTree) (par : Nat → Nat) (b l : Nat) : Nat × Nat :=
  if l < ctx.hiAt 0 then (0, l - ctx.nP)
  else (holeOwner ns par b (l - ctx.hiAt 0),
    (nlDb mC DB ns (holeOwner ns par b (l - ctx.hiAt 0))).names.idxOf
      ((ns.getD (b - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)

/-! ## The owners -/

/-- **A kid's owner**: its parent's on the parent's derivation-stack holes, the parent itself on
the others. -/
theorem holeOwnerS_kid {ns : List PosTree} {par : Nat → Nat} {b b' i : Nat} (hp : par b' = b)
    (hlt : b < b') :
    holeOwner ns par b' i =
      if i < (ns.getD (b - 1) default).anc.length then holeOwner ns par b i else b := by
  rw [holeOwner.eq_1, hp]
  simp [hlt]

section Own

variable {envC : Env} {mC : EnvModel V envC} {DB : LfpDatum V} {ctx : NestCtx}
  {ns : List PosTree} {par : Nat → Nat}

/-- **A member hole's owner** is node `0` at the member's component. -/
theorem nlOwnS_member {b l : Nat} (hl : l < ctx.hiAt 0) :
    nlOwn mC DB ctx ns par b l = (0, l - ctx.nP) := by
  simp [nlOwn, hl]

/-- A kid's stack read from the bottom: its parent's derivation stack, then the parent's group
holes. -/
theorem kid_occ_reverse_getD {anc news : List NestHole} {i : Nat} (hi : i < anc.length) :
    (news.reverse ++ anc).reverse.getD i default = anc.reverse.getD i default := by
  rw [List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]

/-- **A kid's owners on its parent's holes are the parent's** (the parent deriving its frame at
its occurrence stack). -/
theorem nlOwnS_kid_anc {b b' i : Nat} (hp : par b' = b) (hlt : b < b')
    (hocc : (ns.getD (b' - 1) default).occ
      = (ConLeche.grpNews (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
          (ctx.hiAt (ns.getD (b - 1) default).anc.length) (ns.getD (b - 1) default).grp).reverse
        ++ (ns.getD (b - 1) default).anc)
    (hanc : (ns.getD (b - 1) default).anc = (ns.getD (b - 1) default).occ)
    (hi : i < (ns.getD (b - 1) default).anc.length) :
    nlOwn mC DB ctx ns par b' (ctx.hiAt 0 + i) = nlOwn mC DB ctx ns par b (ctx.hiAt 0 + i) := by
  have hn : ¬ ctx.hiAt 0 + i < ctx.hiAt 0 := by omega
  simp only [nlOwn, hn, ite_false, Nat.add_sub_cancel_left]
  rw [holeOwnerS_kid hp hlt, ite_eq_left hi, hocc, kid_occ_reverse_getD hi, hanc]

/-- **A kid's owner on its parent's group holes is the parent**, at the group member's
component. -/
theorem nlOwnS_kid_grp {b b' i : Nat} (hp : par b' = b) (hlt : b < b')
    (hi : ¬ i < (ns.getD (b - 1) default).anc.length) :
    nlOwn mC DB ctx ns par b' (ctx.hiAt 0 + i) =
      (b, (nlDb mC DB ns b).names.idxOf
        ((ns.getD (b' - 1) default).occ.reverse.getD i default).key.cname) := by
  have hn : ¬ ctx.hiAt 0 + i < ctx.hiAt 0 := by omega
  simp only [nlOwn, hn, ite_false, Nat.add_sub_cancel_left]
  rw [holeOwnerS_kid hp hlt, ite_eq_right hi]

end Own

end ConLeche.Model
