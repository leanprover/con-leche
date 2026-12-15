module

public import ConLeche.Model.Inductives.ClassMembers
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Env.BlockLfpTup
import ConLeche.Model.Env.CanonCrest
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.InstLevels

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestFieldKind PosTree NestState NestCtorNf pureOps ρ₀)
open ConLeche.Verify (Res)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {tbl : List NestCtorNf} {ihd : Nat → Nat → List V → List (GenIh V)}
  {pos : NestState} {D : LfpDatum V} {ps : List V} {M : Name → List Nat → V}
  {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
  {sortsss : List (List (List Level))} {isorts : List (List Level)}

theorem Derivation.induct (A : J.Derivation m tbl ihd) (seeds : J.Seeds env pos tbl)
    (ctx : J.ctx = rootCtx J.p env) (run : RootRun env J.p kinds nfs pos)
    (ctors : ConLeche.BlockCtorsRun .verified env env J.p J.p.members sortsss)
    (B : J.Members D ps) (eq : D = (BlockData.ofRun M J.p isorts).toLfp)
    (off : AgreeOff env J.p.memberNames M m.M)
    (base : ∀ a ∈ J.ctx.params ++ rootHoles J.p env, Expr.LeavesBounded a ∧ Res env a ∧
      FvarsOk m.M J.ψ (rootVal D J.ψ ps (D.carrier J.ψ ps)) a)
    (dom : ∀ b, b < J.p.k → ∀ j, j < (blkMem J.p b).ctors.length →
      FrameDom m.M J.ψ (holeFrames (BlockData.ofRun M J.p isorts) J.ψ ps) (rootCrest J.p env b j)) :
    ∀ c, c < J.K → ∀ i, i ∈ˢ J.C.Is J.xs c → ∀ x, x ∈ˢ app (J.C.Cr J.xs c) i → J.P c i x := by
  have ⟨⟨rest, op⟩, holes, all, record, _⟩ := checkBlockPositivity_derivS run.wf run.run
    run.formerFvar run.ctorFvar run.ctorLps
  have stack := fun {Y} => B.stack (Y := Y) eq ctx seeds
  have full : InTupleSpace (D.w J.ψ) D.N (D.idx J.ψ ps) (D.carrier J.ψ ps) := lfpTuple_mem _ _ _ _
  have nd : J.p.memberNames.Nodup := by rw [eq] at B; exact B.names
  have root : ClassStep.Holds J.C J.K J.xs J.P J.Member (D.carrier J.ψ ps) := by
    refine A.step.induce B.cl B.instanceAt (.self B.cl B.fit) ?_ A.ok
    intro Y hY le ih c hc live atc i hi j fs hf ht
    have S := stack hY le ih
    have ⟨hd, hv, hp⟩ := B.instanceAt.identify c hc live atc
    have ⟨hb, _, _, matchC⟩ := B.identify c hc atc
    rw [TgtCls.fit, hd, hv, hp] at ht
    have hj := hf.1
    have len : fs.length = D.nF (J.C.m c) j := hf.2.1.length_eq
    rw [eq] at hb hj
    have ⟨ts, hcst, ⟨nds, cur, walk, _⟩, _, _, _, _, tr⟩ := all _ hb j hj
    have ⟨a, _, canon, blk, free, strip, _, _, erase, fr, _⟩ := rootCtor_facts ctors run nd hb hj
    have entry := record _ _ (memberCtors_blk hb) _ (blkCtor_mem hj) _ _ nds cur ts
      (by rw [run.ctorLps _ hb _ hj, show (rootCtx J.p env).lps = J.p.lps from rfl,
        Expr.instantiateLevelParams_self]; exact hcst) walk
    have rct := (ConLeche.checkConstantVal_typeWF (ctorRun_at ctors hb hj).1).2.2.1
    have res := crestRes (ds := rootFvs J.p)
      (fun x hx => (base x (List.mem_append_left _ (by rw [ctx]; exact hx))).2.1)
      (fun x hx => (base x (List.mem_append_right _ hx)).2.1) rct hcst
    have read : ∀ X, FitsS (D.fields J.ψ (J.C.m c) j ps (D.holes J.ψ ps X)) fs →
        FitsS (evalTele m.M J.ψ (rootVal D J.ψ ps X) (blkCtor J.p (J.C.m c) j).2 ρ₀
          (rootCrest J.p env (J.C.m c) j)) fs := by
      intro X fit
      have pl : ps.length = J.p.nP := by rw [eq] at B; exact B.fit.length_eq
      have hl : (D.holes J.ψ ps X).length = J.p.k := by rw [LfpDatum.holes_length, eq]; rfl
      rw [rootVal, show D.nP = J.p.nP by rw [eq]; rfl, show D.k = J.p.k by rw [eq]; rfl,
        ← crestVal_eq_blockFrame pl hl, evalTele_erasedEq _ _ _ _ erase,
        ← evalTele_congr_off off _ _ (nestCanonCrest_constsResolve rct canon) free, ← blk]
      rw [eq] at fit ⊢
      exact fit
    have nf : fs.length = (blkCtor J.p (J.C.m c) j).2 := by rw [eq] at len; exact len
    have st : ((rootCrest J.p env (J.C.m c) j).stripPis (blkCtor J.p (J.C.m c) j).2).isSome = true := by
      rw [stripPis_isSome_erasedEq _ erase]; exact strip
    have hctx : J.ctx.hiAt ([] : List ConLeche.NestHole).length = J.p.nP + J.p.k := by
      rw [ctx]; exact rootCtx_hiAt _ _
    refine A.trace.constructor (ts := ts) (nds := nds) (cur := cur) (ks := (kinds.getD (J.C.m c) []).getD j [])
      A.keys S trivial hc (by rw [TgtCls.nCt, hd]; exact hf.1) (by rw [hd]; exact len)
      (seeds.sub _ entry) ?_ ?_ ?_ ?_ ?_ res (preserves A.facts) ?_ (dom _ hb _ hj) ?_
    · rw [hd, eq]; rfl
    · change J.Matches c _ (ClassCalls.readArgs (rootCtx J.p env) [] (rootCtx J.p env).params)
      rw [readArgs, ConLeche.params_readback (ConLeche.nestRootOk_of_open
        (ctx := rootCtx J.p env) op)]
      rw [ctx, eq] at matchC
      exact matchC
    · rw [ctx]; rfl
    · rw [ctx, nf]; exact posD_walk walk
    · rw [hctx]; exact fr
    · intro t h r
      have ok := ConLeche.posD_nodes walk t (PosTree.mem_forest_of_mem h)
      have occ : t.occ = [] := ConLeche.posD_top walk t h
      rw [← ctx] at ok tr
      exact A.visit ok (by rw [occ]; trivial) (fun u hu => (tr u
        (PosTree.mem_forest_iff.mpr ⟨t, h, hu⟩)).mono seeds.sub) r
    intro l hl
    rw [hctx]
    have frame : ∀ X, InTupleSpace (D.w J.ψ) D.N (D.idx J.ψ ps) X →
        holeFrames (BlockData.ofRun M J.p isorts) J.ψ ps (rootVal D J.ψ ps X) := by
      rw [eq]
      exact fun X hX => ⟨X, hX, rfl⟩
    have ⟨ch, mem⟩ := chain st fr.1.fvarsBelow (frame Y hY) (read Y hf.2.1) l (nf ▸ hl)
    exact ⟨ch, (chain st fr.1.fvarsBelow (frame _ full) (read _ ht.2.1) l (nf ▸ hl)).1, mem⟩
  intro c hc i hi x hx
  cases hm : (J.major c).member with
  | none =>
    rw [← ctx] at holes
    exact A.outside seeds (stack full (fun _ _ _ _ => Subset.refl _) root) holes base hc hm hi x hx
  | some b =>
    have mem : J.Member c := by rw [Member, hm]; rfl
    have live := TgtCls.live_of_mem_Is hi
    have ⟨hd, hv, hp⟩ := B.instanceAt.identify c hc live mem
    rw [TgtCls.Cr, hd, hv, hp] at hx
    exact root c hc live mem i hi x hx

end ConLeche.Model.ClassCalls
