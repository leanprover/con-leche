module

public import ConLeche.Verify.Inductives.PosDeriv

public section

/-!
# The positivity derivation's nodes

The derivation `PosD` is indexed by the forest of its NODES (`PosTree`):
every container instance it meets, with its instantiation, the frames
at its occurrence (its ancestor chain), the frames its frame is derived
under, its reached group and the nodes of its frame (its children).
The nested recursor's classes are these nodes (one depth per class
cannot order a class visited at two nesting depths; the visits'
NESTING can).

This file states what the index means:

* `PosTree.nodes`/`PosTree.forest`: every node of a tree / a forest,
  the tree first (preorder) — a finite list;
* `PosTree.height`: the tree order is well founded; a child's height is
  below its parent's (`PosTree.height_kid`);
The tie of a recursor major (and a call's callee) to a node is the
node's `key` in the WALK's representation: `C.{lvls} ds`, the
parameters `ds` over the canonical parameter variables `ctx.params`
(`fvar 0 … fvar (nP - 1)`), member `t` as the hole `fvar (nP + t)`, and
the `i`-th hole of the frame stack `occ` (innermost last in
`occ.reverse`) as `fvar (ctx.hiAt 0 + i)`.
-/

namespace ConLeche

/-- The frames the node's own frame is derived under. -/
@[expose] def PosTree.anc : PosTree → List NestHole
  | .node _ anc _ _ _ => anc

/-- The node's instantiation. -/
@[expose] def PosTree.key : PosTree → NestKey
  | .node _ _ key _ _ => key

/-- The node's reached group. -/
@[expose] def PosTree.grp : PosTree → List (Name × Expr)
  | .node _ _ _ grp _ => grp

/-- The nodes of the node's frame. -/
@[expose] def PosTree.kids : PosTree → List PosTree
  | .node _ _ _ _ kids => kids

mutual
/-- Every node of a tree, the root first. -/
@[expose] def PosTree.nodes : PosTree → List PosTree
  | t@(.node _ _ _ _ kids) => t :: PosTree.forest kids
/-- Every node of a forest. -/
@[expose] def PosTree.forest : List PosTree → List PosTree
  | [] => []
  | t :: ts => t.nodes ++ PosTree.forest ts
end

mutual
/-- A tree's height (a leaf node has height 1). -/
@[expose] def PosTree.height : PosTree → Nat
  | .node _ _ _ _ kids => PosTree.forestHeight kids + 1
/-- A forest's height (the empty forest's is 0). -/
@[expose] def PosTree.forestHeight : List PosTree → Nat
  | [] => 0
  | t :: ts => max t.height (PosTree.forestHeight ts)
end

theorem PosTree.height_le_forestHeight : ∀ {ts : List PosTree} {t : PosTree}, t ∈ ts →
    t.height ≤ PosTree.forestHeight ts
  | _ :: _, _, .head _ => by simp only [PosTree.forestHeight]; omega
  | _ :: ts, t, .tail _ h => by
    have := PosTree.height_le_forestHeight (ts := ts) h
    simp only [PosTree.forestHeight]; omega

/-- **The tree order is well founded**: a child is lower than its parent. -/
theorem PosTree.height_kid {t k : PosTree} (hk : k ∈ t.kids) : k.height < t.height := by
  cases t with
  | node occ anc key grp kids =>
    have := PosTree.height_le_forestHeight (ts := kids) hk
    simp only [PosTree.height]; omega

theorem PosTree.mem_forest_append {ts ts' : List PosTree} {t : PosTree} :
    t ∈ PosTree.forest (ts ++ ts') ↔ t ∈ PosTree.forest ts ∨ t ∈ PosTree.forest ts' := by
  induction ts with
  | nil => simp [PosTree.forest]
  | cons x xs ih => simp [PosTree.forest, ih, or_assoc]

theorem PosTree.mem_nodes {t u : PosTree} :
    u ∈ t.nodes ↔ u = t ∨ u ∈ PosTree.forest t.kids := by
  cases t with
  | node occ anc key grp kids => simp [PosTree.nodes, PosTree.kids]

theorem PosTree.mem_forest_cons {t : PosTree} {ts : List PosTree} {u : PosTree} :
    u ∈ PosTree.forest (t :: ts) ↔ u ∈ t.nodes ∨ u ∈ PosTree.forest ts := by
  simp [PosTree.forest]

end ConLeche
