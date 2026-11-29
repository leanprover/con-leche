module

public import ConLeche.Model.Inductives.TargetNodeOwn
public import ConLeche.Model.Inductives.TargetNodeTie
import ConLeche.Model.Inductives.TargetNodeRb

public section

/-!
# A frame hole's designated owner, along the parent pointers (task NOTERM, Gen bulk X6)

`holeOwner_chain`: at a listed entry `b` and a frame-hole index `i` of its stack, the designated
owner `o = holeOwnerS ns par b i` has a kid `b''` (an entry whose parent pointer is `o`) at whose
stack the hole is one of `o`'s group holes, and the hole reads the same at `b` and at `b''`: the
same stack entry, the same read-back image (so the same true value).  The chain walks up the
parent pointers while the hole lies in the parent's derivation stack (`holeOwnerS_kid`), each
step a kid's stack being its parent's group holes on top of the parent's stack (`PosNodeOk`'s
kid clause).
-/

namespace ConLeche.Model
open ConLeche (NestCtx NestHole PosTree)

universe w

variable {ns : List PosTree} {par : Nat → Nat}

/-- **A frame hole's owner and the kid seeing it as a group hole** (see the module
docstring). -/
theorem holeOwner_chain {ctx : NestCtx} (hPP : ParentPtrsS ns par)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    (hokid : ∀ t ∈ ns, ∀ k ∈ t.kids,
      k.occ = (ConLeche.grpNews t.key.lvls t.key.ds (ctx.hiAt t.anc.length) t.grp).reverse
        ++ t.anc) :
    ∀ (b : Nat), 0 < b → b ≤ ns.length → ∀ i, i < (ns.getD (b - 1) default).occ.length →
      ∃ b'', 0 < b'' ∧ b'' ≤ ns.length ∧ par b'' = holeOwnerS ns par b i ∧
        holeOwnerS ns par b i < b'' ∧ 0 < holeOwnerS ns par b i ∧
        ns.getD (b'' - 1) default ∈ (ns.getD (holeOwnerS ns par b i - 1) default).kids ∧
        ¬ i < (ns.getD (holeOwnerS ns par b i - 1) default).anc.length ∧
        i < (ns.getD (b'' - 1) default).occ.length ∧
        ConLeche.nestHoleImg ctx (ns.getD (b - 1) default).occ (ctx.hiAt 0 + i) =
          ConLeche.nestHoleImg ctx (ns.getD (b'' - 1) default).occ (ctx.hiAt 0 + i) ∧
        (ns.getD (b - 1) default).occ.reverse.getD i default =
          (ns.getD (b'' - 1) default).occ.reverse.getD i default := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro h0 hb i hi
    have hne : (ns.getD (b - 1) default).occ ≠ [] := by
      intro h; rw [h] at hi; exact Nat.not_lt_zero _ hi
    obtain ⟨hp0, hpb, hk⟩ := hPP.1 b h0 hb hne
    have hpm := getD_mem_of_lt hp0 (Nat.le_trans (Nat.le_of_lt hpb) hb)
    have hocc := hokid _ hpm _ hk
    rw [holeOwnerS_kid rfl hpb]
    by_cases hc : i < (ns.getD (par b - 1) default).anc.length
    · rw [ite_eq_left hc]
      have hao : (ns.getD (par b - 1) default).anc = (ns.getD (par b - 1) default).occ := by
        rcases hanc _ hpm with he | he
        · exact he
        · rw [he] at hc; exact absurd hc (Nat.not_lt_zero _)
      have hi' : i < (ns.getD (par b - 1) default).occ.length := by rw [← hao]; exact hc
      obtain ⟨b'', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        ih (par b) hpb hp0 (by omega) i hi'
      refine ⟨b'', h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
      · rw [← h9, hocc, nestHoleImg_append _ _ (by simp only [NestCtx.hiAt]; omega), hao]
      · rw [← h10, hocc, kid_occ_reverse_getD hc, hao]
    · rw [ite_eq_right hc]
      exact ⟨b, h0, hb, rfl, hpb, hp0, hk, hc, hi, rfl, rfl⟩

end ConLeche.Model
