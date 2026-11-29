module

public import ConLeche.Model.Inductives.TargetNodeList
import ConLeche.Verify.Inductives.PosAnn

public section

/-!
# The designated owners of a node list's holes, along parent pointers (task NOTERM, Gen bulk W11)

The admissible frames (`nodeAdmS`, `TargetNodeList.lean`) read an OWNER MAP: per node and hole
level, the one node (and its component) whose true carrier the hole's elements are visited at.
This module builds it from PARENT POINTERS of the node list (the old `ParentPtrs`/`holeOwner`,
`TargetNodeSem`/`TargetNodeAdm`): every entry occurring at a frame has an earlier parent entry
having it as a kid, every kid of an entry has an entry pointing at it (`ParentPtrsS`; the
forest's preorder flattening `PosTree.annF` gives them).

* `nlOwnS` — the owner map: a member hole at node `0` and its member's component; a frame hole at
  the ancestor entry whose group introduced it (`holeOwnerS`, along the pointers), at the
  component of the hole's container;
* `nlOwnS_member` — a member hole's owner;
* `nlOwnS_kid_anc`, `nlOwnS_kid_grp` — a kid's owners: its parent's on the parent's holes, the
  parent itself on the parent's group holes;
* `nlOwnS_lt`, `nlOwnS_dp` — the owner is listed and shallower (`HoleOwnS`'s structural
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
@[expose] def ParentPtrsS (ns : List PosTree) (par : Nat → Nat) : Prop :=
  (∀ b, 0 < b → b ≤ ns.length → (ns.getD (b - 1) default).occ ≠ [] →
    0 < par b ∧ par b < b ∧ ns.getD (b - 1) default ∈ (ns.getD (par b - 1) default).kids) ∧
  (∀ b, 0 < b → b ≤ ns.length → ∀ k ∈ (ns.getD (b - 1) default).kids,
    ∃ b', 0 < b' ∧ b' ≤ ns.length ∧ ns.getD (b' - 1) default = k ∧ par b' = b)

/-- **The owner of frame-hole index `i` of entry `b`**, along the parent pointers `par`: the
parent if the hole is in the parent's group, else the parent's owner of it (fuel `f`; each step
goes to an earlier entry). -/
@[expose] def holeOwnerF (ns : List PosTree) (par : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, b, i =>
    if i < (ns.getD (par b - 1) default).anc.length ∧ par b < b then holeOwnerF ns par f (par b) i
    else par b

/-- The owner, at enough fuel. -/
@[expose] def holeOwnerS (ns : List PosTree) (par : Nat → Nat) (b i : Nat) : Nat :=
  holeOwnerF ns par (b + 1) b i

/-- **THE OWNER MAP of a node list with parent pointers**: a member hole (below `ctx.hiAt 0`) at
node `0` and its member's component; the frame hole at index `i` of entry `b`'s stack at its
owner entry (`holeOwnerS`) and the component of the hole's container in the owner's block. -/
@[expose] noncomputable def nlOwnS {envC : Env} (mC : EnvModelS V envC) (DB : LfpDatumS V)
    (ctx : NestCtx) (ns : List PosTree) (par : Nat → Nat) (b l : Nat) : Nat × Nat :=
  if l < ctx.hiAt 0 then (0, l - ctx.nP)
  else (holeOwnerS ns par b (l - ctx.hiAt 0),
    (nlDbS mC DB ns (holeOwnerS ns par b (l - ctx.hiAt 0))).names.idxOf
      ((ns.getD (b - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)

/-! ## The owners -/

theorem holeOwnerF_fuel {ns : List PosTree} {par : Nat → Nat} :
    ∀ (f f' b i : Nat), b < f → b < f' → holeOwnerF ns par f b i = holeOwnerF ns par f' b i
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, f' + 1, b, i, hf, hf' => by
    simp only [holeOwnerF]
    split
    · rename_i h
      exact holeOwnerF_fuel f f' (par b) i (by omega) (by omega)
    · rfl

/-- **A kid's owner**: its parent's on the parent's derivation-stack holes, the parent itself on
the others. -/
theorem holeOwnerS_kid {ns : List PosTree} {par : Nat → Nat} {b b' i : Nat} (hp : par b' = b)
    (hlt : b < b') :
    holeOwnerS ns par b' i =
      if i < (ns.getD (b - 1) default).anc.length then holeOwnerS ns par b i else b := by
  unfold holeOwnerS
  rw [holeOwnerF.eq_2]
  subst hp
  by_cases hi : i < (ns.getD (par b' - 1) default).anc.length
  · rw [ite_eq_left ⟨hi, hlt⟩, ite_eq_left hi]
    exact holeOwnerF_fuel _ _ _ _ (by omega) (by omega)
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi]

section Own

variable {envC : Env} {mC : EnvModelS V envC} {DB : LfpDatumS V} {ctx : NestCtx}
  {ns : List PosTree} {par : Nat → Nat}

/-- **A member hole's owner** is node `0` at the member's component. -/
theorem nlOwnS_member {b l : Nat} (hl : l < ctx.hiAt 0) :
    nlOwnS mC DB ctx ns par b l = (0, l - ctx.nP) := by
  simp [nlOwnS, hl]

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
    nlOwnS mC DB ctx ns par b' (ctx.hiAt 0 + i) = nlOwnS mC DB ctx ns par b (ctx.hiAt 0 + i) := by
  have hn : ¬ ctx.hiAt 0 + i < ctx.hiAt 0 := by omega
  simp only [nlOwnS, hn, ite_false, Nat.add_sub_cancel_left]
  rw [holeOwnerS_kid hp hlt, ite_eq_left hi, hocc, kid_occ_reverse_getD hi, hanc]

/-- **A kid's owner on its parent's group holes is the parent**, at the group member's
component. -/
theorem nlOwnS_kid_grp {b b' i : Nat} (hp : par b' = b) (hlt : b < b')
    (hi : ¬ i < (ns.getD (b - 1) default).anc.length) :
    nlOwnS mC DB ctx ns par b' (ctx.hiAt 0 + i) =
      (b, (nlDbS mC DB ns b).names.idxOf
        ((ns.getD (b' - 1) default).occ.reverse.getD i default).key.cname) := by
  have hn : ¬ ctx.hiAt 0 + i < ctx.hiAt 0 := by omega
  simp only [nlOwnS, hn, ite_false, Nat.add_sub_cancel_left]
  rw [holeOwnerS_kid hp hlt, ite_eq_right hi]

/-! ## The owner is listed and shallower -/

theorem height_le_nlDd {t : PosTree} (ht : t ∈ ns) : t.height + 2 ≤ nlDd ns := by
  unfold nlDd
  exact Nat.add_le_add_right (le_foldr_max (List.mem_map_of_mem ht)) 2

/-- A listed entry is deeper than node `0`. -/
theorem nlDp_zero_lt {b : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) : nlDp ns 0 < nlDp ns b := by
  have := height_le_nlDd (getD_mem_of_lt h0 hb)
  have := PosTree.height_pos (ns.getD (b - 1) default)
  simp only [nlDp, Nat.pos_iff_ne_zero.mp h0, ite_true, ite_false]
  omega

/-- A parent entry is shallower than its kid. -/
theorem nlDp_par_lt {b b' : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (h0' : 0 < b')
    (_hb' : b' ≤ ns.length) (hk : ns.getD (b' - 1) default ∈ (ns.getD (b - 1) default).kids) :
    nlDp ns b < nlDp ns b' := by
  have := height_le_nlDd (getD_mem_of_lt h0 hb)
  have := PosTree.height_kid hk
  simp only [nlDp, Nat.pos_iff_ne_zero.mp h0, Nat.pos_iff_ne_zero.mp h0', ite_false]
  omega

/-- **A frame hole's owner entry is listed, and shallower** — at a node list with parent
pointers whose entries derive their frames at their occurrence stack or at the empty one. -/
theorem holeOwnerS_lt (hPP : ParentPtrsS ns par)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = []) :
    ∀ (b : Nat), 0 < b → b ≤ ns.length → ∀ i, i < (ns.getD (b - 1) default).occ.length →
      0 < holeOwnerS ns par b i ∧ holeOwnerS ns par b i ≤ ns.length ∧
        nlDp ns (holeOwnerS ns par b i) < nlDp ns b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro h0 hb i hi
    have hne : (ns.getD (b - 1) default).occ ≠ [] := by
      intro h; rw [h] at hi; exact Nat.not_lt_zero _ hi
    obtain ⟨hp0, hpb, hk⟩ := hPP.1 b h0 hb hne
    have hdp := nlDp_par_lt hp0 (by omega) h0 hb hk
    unfold holeOwnerS
    rw [holeOwnerF.eq_2]
    split
    · rename_i hc
      have hpm := getD_mem_of_lt hp0 (Nat.le_trans (Nat.le_of_lt hpb) hb)
      have hi' : i < (ns.getD (par b - 1) default).occ.length := by
        rcases hanc _ hpm with he | he
        · rw [← he]; exact hc.1
        · rw [he] at hc; exact absurd hc.1 (Nat.not_lt_zero _)
      have h := ih (par b) hpb hp0 (by omega) i hi'
      unfold holeOwnerS at h
      rw [holeOwnerF_fuel b (par b + 1) (par b) i (by omega) (by omega)]
      exact ⟨h.1, h.2.1, Nat.lt_trans h.2.2 hdp⟩
    · exact ⟨hp0, by omega, hdp⟩

/-- **The owner of a hole of a listed entry is listed** (`HoleOwnS`'s first clause). -/
theorem nlOwnS_lt (hPP : ParentPtrsS ns par) (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b l : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (hl : nlHole ctx ns b l) :
    (nlOwnS mC DB ctx ns par b l).1 < ns.length + 1 := by
  unfold nlOwnS
  split
  · exact Nat.succ_pos _
  · rename_i hm
    have hi : l - ctx.hiAt 0 < (ns.getD (b - 1) default).occ.length := by
      have := hl.2; simp only [NestCtx.hiAt] at this hm ⊢; omega
    have := (holeOwnerS_lt hPP hanc b h0 hb _ hi).2.1
    exact Nat.lt_succ_of_le this

/-- **The owner of a hole of a listed entry is shallower** (`HoleOwnS`'s second clause). -/
theorem nlOwnS_dp (hPP : ParentPtrsS ns par) (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b l : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (hl : nlHole ctx ns b l) :
    nlDp ns (nlOwnS mC DB ctx ns par b l).1 < nlDp ns b := by
  unfold nlOwnS
  split
  · exact nlDp_zero_lt h0 hb
  · rename_i hm
    have hi : l - ctx.hiAt 0 < (ns.getD (b - 1) default).occ.length := by
      have := hl.2; simp only [NestCtx.hiAt] at this hm ⊢; omega
    exact (holeOwnerS_lt hPP hanc b h0 hb _ hi).2.2

end Own

end ConLeche.Model
