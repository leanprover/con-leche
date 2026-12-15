module

public import ConLeche.Model.Inductives.ClassVisit
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockHoleRead
import ConLeche.Model.Inductives.BlockEvalKit
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Verify.Inductives.HoleBack
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Semantics.Inductives.BlockConsFind

public section

namespace ConLeche.Model
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo BlockShape GenRecRun TargetMajor
  NestCtx NestHole NestState NestKey PosTree NestFieldKind nestHoleImg nestSeedOf pureOps mkFEnv)

private theorem readSeed {ctx : NestCtx} {holes : List Expr} (hh : ConLeche.nestHoles ctx = some holes)
    (par : ∀ i, i < ctx.nP → ∃ ty, ctx.params[i]? = some (.fvar i ty))
    (len : ctx.params.length = ctx.nP) {I : Name} {us : List Level} {ds : List Expr} {nPc : Nat}
    (below : ∀ x ∈ ds, x.fvarsBelow ctx.nP)
    (sc : ∀ y ∈ (nestSeedOf ctx holes I us ds nPc).1.ds, Expr.WScoped (ctx.hiAt 0) y) :
    ConLeche.ErasedEqs ds (ClassCalls.readArgs ctx [] (nestSeedOf ctx holes I us ds nPc).1.ds) := by
  let s := fun i => (nestHoleImg ctx [] i).getD (.fvar i (.sort .zero))
  have idx : ∀ i a, ConLeche.nestKeyMap ctx.params holes i = some a → ∃ ty, a = .fvar i ty := by
    intro i a he
    unfold ConLeche.nestKeyMap at he
    rw [len] at he
    split at he
    · rename_i h
      have ⟨ty, hp⟩ := par i h
      exact ⟨ty, Option.some.inj (he.symm.trans hp)⟩
    have lt := (List.getElem?_eq_some_iff.mp he).1
    rw [ConLeche.nestHoles_length hh] at lt
    have ⟨_, ty, _, _, ht⟩ := ConLeche.nestHoles_getElem? hh lt
    rw [show ctx.nP + (i - ctx.nP) = i by omega] at ht
    exact ⟨ty, Option.some.inj (he.symm.trans ht)⟩
  have eq : ∀ i, i < ctx.hiAt 0 → ∀ ty,
      Expr.ErasedEq ((nestHoleImg ctx [] i).getD (.fvar i ty)) (s i) := by
    intro i _ ty
    unfold s
    cases nestHoleImg ctx [] i with
    | some a => exact Expr.ErasedEq.rfl _
    | none => rfl
  rw [ConLeche.gk_erasedEqs_iff, ClassCalls.readArgs, nestSeedOf, List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => Expr.eraseFVarTys_eq_iff.mpr (Expr.ErasedEq.symm ?_)
  let y := x.replaceApps (ConLeche.nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP
  have hy := sc _ (List.mem_map_of_mem (f := fun z : Expr =>
    (z.replaceApps (ConLeche.nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVars
      (ConLeche.nestKeyMap ctx.params holes)) hx)
  refine (Expr.replaceFVars_erasedEq_substFvars (D := 0) eq _ hy.fvarsBelow).trans
    ((Expr.ErasedEq.substFvars (replaceFVars_erasedEq_idx idx y)).trans ?_)
  refine Expr.substFvars_replaceApps_erasedEq (by simp [NestCtx.hiAt])
    (fun i hi => ⟨.sort .zero, by simp [s, ConLeche.nestHoleImg_lt_nP hi]⟩) ?_ x (below x hx)
  intro m hm args al vars
  simp only [s, nestHoleImg, ite_eq_left (show ctx.nP ≤ ctx.nP + m ∧ ctx.nP + m < ctx.hiAt 0
    by unfold NestCtx.hiAt; omega), Nat.add_sub_cancel_left, Option.getD_some]
  refine erasedEq_mkAppN (Expr.ErasedEq.rfl _) (len.trans al.symm) fun i a b ha hb => ?_
  have ⟨_, hp⟩ := par i (len ▸ (List.getElem?_eq_some_iff.mp ha).1)
  obtain ⟨_, rfl⟩ := vars i b hb
  rw [Option.some.inj (ha.symm.trans hp)]
  rfl

variable {env envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
  {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}

theorem genRoot (R : GenRecRun .verified (mkFEnv env) env (mkFEnv envC) p nb pos block out) :
    R.ctx = rootCtx p env ∧ R.holes = rootHoles p env ∧ 0 < p.k := by
  have ⟨cv, rest, head, op, ctx, holes⟩ := ConLeche.genRun_ctx R
  simp only [BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at head
  obtain ⟨ms, hm, rfl⟩ := head
  have mem : blkMem p 0 = ms := by
    rw [blkMem, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hm]; rfl
  have fv : rootFvs p = R.ctx.params := by simp [rootFvs, rootOpen, mem, op]
  have eq : R.ctx = rootCtx p env := by rw [rootCtx, fv]; exact ctx
  refine ⟨eq, by simp [rootHoles, ← eq, holes], ?_⟩
  exact (List.getElem?_eq_some_iff.mp (List.head?_eq_getElem?.symm.trans hm)).1


variable {sortsss : List (List (List Level))}
  (R : GenRecRun .verified (mkFEnv env) env
    (mkFEnv (ConLeche.consBlockCtors p.nP p.ctorGroups env)) p nb pos block out)

private theorem outsideSeed (ctors : ConLeche.BlockCtorsRun .verified env env p p.members sortsss)
    (ctx : ConLeche.NestCtxOk R.ctx) (hg : ConLeche.ClassGenScoped R.g)
    {M : TargetMajor} (hm : M ∈ R.Ms₀) (outM : M.member = none) :
    M.ind ∉ p.memberNames ∧ M.pfvs = R.ctx.params ∧
    (∀ x ∈ M.ds, x.bvarB = 0 ∧ x.fvarB ≤ p.nP) ∧
    ConLeche.SeedOk R.ctx (nestSeedOf R.ctx R.holes M.ind M.lvls M.ds M.nPc) := by
  have ⟨_, _, _, _, eq, holes⟩ := ConLeche.genRun_ctx R
  have ⟨len, np⟩ := R.ctx_params_length
  have par := R.ctx_params_scb hg
  have ws := ConLeche.nestHoles_ok ctx (fun y hy => (par y hy).1) holes
  have ⟨i, hi⟩ := List.getElem?_of_mem hm
  have lt : i < R.keys.length := R.majors.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have ⟨M', hM, ⟨C⟩⟩ := R.majors.2 _ _ (List.getElem?_eq_getElem lt)
  obtain rfl := Option.some.inj (hM.symm.trans hi)
  cases C.major with
  | member => exact nomatch outM
  | outside I us nPc nIdx cs sI _ fi nq ct dl sc _ inst _ =>
    have off : I ∉ p.memberNames := by
      intro h
      have := List.findIdx?_eq_none_iff.mp fi _ h
      simp at this
    refine ⟨off, rfl, sc, ?_⟩
    have ⟨_, _, hf⟩ := targetOutsideInst_find inst
    rw [ConLeche.mkFEnv_find?] at hf
    have hf' := ConLeche.Semantics.consBlockCtors_find?_indInfo hf
    rw [targetCtorsOf_mkFEnv, nestContainer_blockCtors ctors off (by rw [hf']; rfl),
      ← nestContainer_ctx (ctx := R.ctx) (fun n => by rw [eq]; rfl)] at ct
    have args := ConLeche.nestSeedOf_ds (I := I) (us := us) (nPc := nPc) holes
      (len.trans np.symm) (fun x hx => Expr.fvarB_le (np.symm ▸ (sc x hx).2))
    have closed := ConLeche.nestSeedOf_closed (I := I) (us := us) (nPc := nPc) holes
      (fun a ha => by
        have ⟨l, hl⟩ := List.getElem?_of_mem ha
        have ⟨ty, he, _⟩ := hg.params l a hl
        exact ⟨l, ty, he⟩) (fun x hx => Expr.bvarB_le (Nat.le_of_eq (sc x hx).1))
    have scope := fun x hx => (args x hx).2 (fun y hy => (ws y hy).1)
      (fun y hy => Expr.WScoped.mono (by simp [NestCtx.hiAt]) (par y hy).1)
    refine ⟨by change R.ctx.names.contains I = false; rw [eq]; simpa [BlockShape.nestCtx] using off,
      nq, ⟨_, ct⟩, by simp only [nestSeedOf, List.length_map, dl],
      fun x hx => ⟨?_, scope x hx⟩, fun x hx => ⟨?_, ?_⟩⟩
    · intro hs hh
      obtain rfl := Option.some.inj (hh.symm.trans holes)
      exact (args x hx).1
    · have := Expr.looseBVarsBounded_iff.mp (closed x hx)
      rw [Expr.bvarB_eq]; omega
    · rw [Expr.fvarB_eq]
      exact Expr.fvarsBelow_iff.mp (scope x hx).fvarsBelow


open ConLeche.SetTheory SetTheory
universe w
variable {V : Type w} [SetTheory V]

structure ClassCalls.Seeds (J : ClassCalls V) (env : Env) (pos : NestState)
    (tbl : List ConLeche.NestCtorNf) : Prop where
  sub : ∀ e ∈ pos.ctorNfs.toList, e ∈ tbl
  outside : ∀ c, c < J.K → (J.major c).member = none →
    (J.major c).ind ∉ J.p.memberNames ∧ ∃ t : PosTree,
      t.occ = [] ∧ ConLeche.PosNodeOk (pureOps .verified) env J.ctx t ∧
      (∀ x ∈ t.key.ds, ConLeche.SeedLeaves J.ctx x) ∧
      (∀ u ∈ t.nodes, ConLeche.FrameRec (pureOps .verified) env J.ctx tbl
        u.anc u.key.lvls u.key.ds u.grp) ∧
      J.AtGroup t.occ t.key.lvls t.key.ds t.grp c

theorem genSeeds (ctors : ConLeche.BlockCtorsRun .verified env env p p.members sortsss)
    (run : RootRun env p kinds nfs pos) (hg : ConLeche.ClassGenScoped R.g)
    (mC : EnvModel V (ConLeche.consBlockCtors p.nP p.ctorGroups env))
    (DB : LfpDatum V) (ψ : Name → Nat) (xs : List V) (Q : Nat → V → V → Prop) :
    (genCalls R mC DB ψ xs Q).Seeds env pos R.st.ctorNfs.toList := by
  have ⟨_, _, _, op, eq, hh⟩ := ConLeche.genRun_ctx R
  have ⟨_, _, _, _, cache⟩ := checkBlockPositivity_derivS run.wf run.run run.formerFvar
    run.ctorFvar run.ctorLps
  rw [← (genRoot R).1] at cache
  have ctx : ConLeche.NestCtxOk R.ctx := by
    rw [eq]; exact (ConLeche.nestCtx_ok_of_envWF run.wf p R.ctx.params run.formerFvar).1
  have ⟨len, np⟩ := R.ctx_params_length
  conv at op => lhs; arg 1; rw [← np]
  have ok := fun {M} (hm : M ∈ R.Ms₀) => outsideSeed R ctors ctx hg hm
  have ⟨_, seeds, l, ext⟩ := ConLeche.nestSeeds_deriv ctx (ConLeche.nestRootOk_of_open op)
    (fun _ _ _ hw => ConLeche.whnf_WScoped run.wf hw) _ _ _ R.hst (by
      intro s hs
      obtain ⟨M, hm, ho, rfl⟩ := ConLeche.Cached.mem_classSeeds hs
      exact (ok hm ho).2.2.2) cache
  refine ⟨fun e he => by rw [ext]; exact List.mem_append_left _ he, ?_⟩
  intro c hc ho
  have ⟨ml, table⟩ := ConLeche.classesNfs_run R.hMs
  have lt : genClsOf R.rd c < R.Ms₀.length := by
    rw [← ml]
    exact genRun_cls_lt R (by simpa [ConLeche.tgtRs] using (show c < out.length from hc))
  let M := R.Ms₀[genClsOf R.rd c]
  have hm : M ∈ R.Ms₀ := List.getElem_mem _
  have ⟨nfs, he, _⟩ := table _ _ (List.getElem?_eq_getElem lt)
  have ci : (genCalls R mC DB ψ xs Q).major c = { M with nfs := nfs } := by
    change R.Ms.getD _ default = _
    rw [List.getD_eq_getElem?_getD, he]; rfl
  rw [ci] at ho
  have ⟨off, pf, sc, sok⟩ := ok hm ho
  have mem : nestSeedOf R.ctx R.holes M.ind M.lvls M.ds M.nPc ∈
      ConLeche.classSeeds R.ctx R.holes R.Ms₀ :=
    List.mem_filterMap.mpr ⟨M, hm, by simp [show M.member = none from ho]⟩
  have ⟨grp, ts, hd, memG, tr⟩ := seeds _ mem
  refine ⟨?_, _, rfl, ConLeche.posD_nodes hd _ (PosTree.mem_forest_of_mem List.mem_cons_self),
    fun x hx => (sok.2.2.2.2.1 x hx).1, fun u hu => tr u (PosTree.mem_forest_cons.mpr (.inl hu)),
    ?_, ?_⟩
  · rw [ci]; exact off
  · rw [ci]; exact memG
  unfold ClassCalls.Matches
  rw [ci]
  refine ConLeche.targetClassMatch_self (fun x hx => ⟨(sc x hx).1, ?_⟩)
    (readSeed hh ?_ (len.trans np.symm) (fun x hx => Expr.fvarB_le (np.symm ▸ (sc x hx).2))
      (fun x hx => (sok.2.2.2.2.1 x hx).2))
  · change x.fvarB ≤ M.pfvs.length
    rw [pf, len]; exact (sc x hx).2
  · intro i hi
    have hi' : i < R.ctx.params.length := by omega
    have ⟨ty, ex, _⟩ := hg.params i _ (List.getElem?_eq_getElem hi')
    exact ⟨ty, (List.getElem?_eq_getElem hi').trans (congrArg some ex)⟩

end ConLeche.Model
