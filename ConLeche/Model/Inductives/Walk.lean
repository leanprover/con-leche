module

public import ConLeche.Model.Inductives.HeadContext
public import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.CheckerF
import ConLeche.Model.Env.CanonCrest

@[expose] public section

namespace ConLeche.Model.IndSig

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig env block raw env₂)

theorem rootCtx :
    I.gen.ctx = I.p.nestCtx I.gen.ctx.params I.E.find? ∧
      nestHoles I.gen.ctx = some I.gen.holes ∧
      ∃ cv r, I.p.formers.head? = some cv ∧
        openPisAtFvars I.p.nP cv.type 0 = some (I.gen.ctx.params, r) := by
  have h := I.gen.hctx
  rw [mkFEnv_find?_fun] at h
  have ⟨cv, vs, r, head, op, eq, holes⟩ := blockNestCtx_inv h
  exact ⟨by rw [eq]; rfl, holes, cv, r, head, by rw [eq]; exact op⟩

theorem walkData :
    (∀ (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length), ∃ ts,
      MemberCtorD (pureOps .verified) I.E I.gen.ctx I.p.members[i.val].ctors[j.val].2
        (I.ctor i j).opened ((I.kinds.getD i []).getD j []) ((I.nfs.getD i []).getD j default) ts ∧
      TreeRec (pureOps .verified) I.E I.gen.ctx I.pos.ctorNfs.toList ts) ∧
    CtorsRecRoot (pureOps .verified) I.E I.gen.ctx I.gen.holes I.pos.ctorNfs.toList I.p.memberCtors ∧
    DerivCache (pureOps .verified) I.E I.gen.ctx I.pos := by
  have ⟨eq, holes, cv, r, head, op⟩ := I.rootCtx
  have ⟨v, ps, b, hs, hv, hp, hh, go⟩ := checkBlockPositivity_deriv I.positive
  obtain rfl := Option.some.inj (hv.symm.trans head)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans op))
  rw [← eq] at hh go
  obtain rfl := Option.some.inj (hh.symm.trans holes)
  have ⟨ctors, recorded, cache⟩ := go
    (fun _ _ hc _ hj => I.levels _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? hc, hj⟩))
  refine ⟨?_, recorded, cache⟩
  intro i j
  have hm : I.p.memberCtors[i.val]? = some I.p.members[i.val].ctors := by
    rw [BlockShape.memberCtors, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl
  have ⟨a, ks, ts, he, derived, hk, ht⟩ := ctors _ _ hm _ _ (List.getElem?_eq_getElem j.isLt)
  have names : I.gen.ctx.names = I.p.memberNames := by rw [eq]; rfl
  rw [names] at he
  rw [hk, ← Option.some.inj (he.symm.trans (I.ctor i j).opening)]
  exact ⟨ts, derived, ht⟩

open Sem SetTheory

universe w
variable {V : Type w} [SetTheory V] {I}

theorem Stored.walkCover (S : I.Stored) (m : EnvModel V env) (cover : LfpCover m [])
    (a : EnvModel V I.E) (eq : a.lfpBlocks = m.lfpBlocks) : LfpCover a I.gen.ctx.names := by
  rw [I.rootCtx.1]
  change LfpCover a I.p.memberNames
  have ext := S.formersExt m.wf
  refine cover.ext eq ext.find ?_ ?_ ?_
  · intro n cv caps hf hn _
    rcases I.atFormers hf with old | ⟨i, he⟩
    · exact ⟨old, List.not_mem_nil⟩
    have name := Env.find?_name hf
    rw [he] at name
    change I.p.members[i.val].declared.name = n at name
    rw [← name, ← (I.memberAt i).name] at hn
    exact absurd (List.mem_map_of_mem (List.getElem_mem i.isLt)) hn
  · intro n hn
    obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact .inr (S.freshMember ⟨i, hi⟩)
  · intro C hc _ _
    have ⟨_, hf⟩ := Option.isSome_iff_exists.mp hc
    refine nestContainer_congr ((ext.find _ _ hf).trans hf.symm) fun n => ?_
    unfold ctorLook
    cases e : env.find? n with
    | some ci => rw [ext.find _ _ e]
    | none =>
      cases h : I.E.find? n with
      | none => rfl
      | some ci =>
        rcases I.atFormers h with old | ⟨_, rfl⟩
        · rw [e] at old; exact nomatch old
        rfl

end ConLeche.Model.IndSig
