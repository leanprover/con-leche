module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.PosNodes
import ConLeche.Verify.IndFrame
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.Erase
public import ConLeche.Model.Inductives.PosDerivTie
import ConLeche.Model.Inductives.TargetClass
public import ConLeche.Model.Inductives.TargetNodeList

public section

/-!
# The generated stage's classes (lane GENREC-B2; model-free remainder)

* the run's classes per recursor (`genOut_cls`, `genTgtMajor`): a stored
  recursor's major is its class's checked major (`classMajors`) with its table entries
  (`classesNfs`); the class seeds (`mem_classSeeds'`, `classSeeds_mem'`); a class run's member
  and outside shapes.

* `genOutsideClass_reachedNode` (model-free): every stored recursor's outside class is a seed
  of the positivity walk, so a reached node of its seed's derivation, matching it
  (`NodeMajor`); `nodeListCoverS_of_reached` — `NodeListCover` at a node list holding those
  nodes.

The node list over the table (`genRecCtx_nodes`) is the dynamic node route's, not ported.
-/

namespace ConLeche.Model
open ConLeche.Verify

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape BlockShape TargetMajor
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassKey ClassSlot ClassMajorRun NestCtx
  NestCtorNf NestFieldKind NestState pureOps mkFEnv)

/-! ## The pre-pass's classes -/

theorem motiveSlot_lt_classes {slots : List ClassSlot} {c s : Nat}
    (h : ClassRead.motiveSlot ⟨slots, []⟩ c = some s) :
    c < (ClassRead.classes ⟨slots, []⟩).length := by
  have hlt : c < ((List.range slots.length).filter fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false).length :=
    (List.getElem?_eq_some_iff.mp h).1
  suffices e : ((List.range slots.length).filter fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false).length
      = (ClassRead.classes ⟨slots, []⟩).length by omega
  simp only [ClassRead.classes]
  clear h hlt
  generalize hn : slots.length = n
  induction n generalizing slots with
  | zero => rw [List.length_eq_zero_iff.mp hn]; rfl
  | succ n ih =>
    obtain ⟨l, a, rfl⟩ : ∃ l a, slots = l ++ [a] := by
      refine ⟨slots.dropLast, slots.getLast (List.ne_nil_of_length_pos (by omega)), ?_⟩
      exact (List.dropLast_concat_getLast _).symm
    have hl : l.length = n := by simpa using hn
    rw [List.range_succ, List.filter_append, List.length_append, List.filterMap_append,
      List.length_append]
    have hl' : ((List.range n).filter fun s =>
        match (l ++ [a])[s]? with | some (.motive _) => true | _ => false)
        = (List.range n).filter fun s =>
          match l[s]? with | some (.motive _) => true | _ => false := by
      refine List.filter_congr fun s hs => ?_
      rw [List.getElem?_append_left (by rw [hl]; exact List.mem_range.mp hs)]
    rw [hl', ih hl]
    congr 1
    simp only [List.filter_cons, List.filter_nil]
    rw [List.getElem?_append_right (by omega), show n - l.length = 0 by omega]
    cases a <;> rfl

/-! ## The seeds -/

theorem mem_classSeeds' {ctx : NestCtx} {holes : List Expr} {Ms : List TargetMajor}
    {s : ConLeche.NestKey × Nat} (h : s ∈ ConLeche.classSeeds ctx holes Ms) :
    ∃ M ∈ Ms, M.member = none ∧ s = ConLeche.nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc := by
  simp only [ConLeche.classSeeds, List.mem_filterMap] at h
  obtain ⟨M, hM, hs⟩ := h
  split at hs
  · rename_i hn
    exact ⟨M, hM, Option.isNone_iff_eq_none.mp hn, (Option.some.inj hs).symm⟩
  · exact nomatch hs

theorem classSeeds_mem' {ctx : NestCtx} {holes : List Expr} {Ms : List TargetMajor}
    {M : TargetMajor} (hM : M ∈ Ms) (hMo : M.member = none) :
    ConLeche.nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc ∈ ConLeche.classSeeds ctx holes Ms := by
  simp only [ConLeche.classSeeds, List.mem_filterMap]
  exact ⟨M, hM, by simp [hMo]⟩

/-- **An outside class, checked as a major**: `TargetMajorRun`'s outside
arm (`TargetTyEntry.outside_of`'s shape). -/
theorem _root_.ConLeche.ClassMajorRun.outside_of {mode : CheckMode} {fe : FEnv} {p : BlockShape} {pfvs : List Expr} {key : ClassKey}
    {M : TargetMajor} (C : ClassMajorRun mode fe p pfvs key M)
    (hM : M.member = none) :
    ∃ sI, p.memberNames.findIdx? (· == M.ind) = none ∧ M.ind ≠ ConLeche.quotName ∧
      ConLeche.targetCtorsOf fe M.ind = some (M.nPc, M.ctors) ∧ M.ds.length = M.nPc ∧
      (∀ x ∈ M.ds, x.bvarB = 0 ∧ x.fvarB ≤ p.nP) ∧
      ConLeche.targetOutsideInst (pureOps mode) fe M.ind M.lvls M.ds = .ok (M.nIdx, sI) ∧
      M.pfvs = pfvs := by
  obtain ⟨major, -⟩ := C
  cases major with
  | member => exact nomatch hM
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hl hsc _ hinst hs =>
    exact ⟨sI, ht, hnq, hct, hl, hsc, hinst, rfl⟩

/-- A class's parameter openers are the run's canonical parameters. -/
theorem _root_.ConLeche.ClassMajorRun.pfvs_eq {mode : CheckMode} {fe : FEnv} {p : BlockShape} {pfvs : List Expr} {key : ClassKey}
    {M : TargetMajor} (C : ClassMajorRun mode fe p pfvs key M) : M.pfvs = pfvs := by
  obtain ⟨major, -⟩ := C
  cases major <;> rfl

section Run

variable {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool}
  {pos : NestState} {formers : List ConstantVal} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- A stored recursor's class has a motive: it indexes the run's classes. -/
theorem genRecCls_lt
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) {i c : Nat} (hc : R.rd.recCls[i]? = some c) :
    c < R.stage.Ms.length ∧ R.stage.Ms.length = R.Ms₀.length ∧ R.Ms₀.length = R.rd.classes.length := by
  obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive R.hrd c (List.mem_of_getElem? hc)
  have h1 := motiveSlot_lt_classes hs
  have hl0 := (R.majors).1
  rw [R.keys_length] at hl0
  have hl1 := (ConLeche.classesNfs_run R.stage.hMs).1
  have e : (ClassRead.classes ⟨R.rd.slots, []⟩) = R.rd.classes := rfl
  rw [e] at h1
  exact ⟨by omega, hl1, hl0⟩

theorem genOut_cls
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) {i : Nat} (hi : i < out.length) :
    ∃ rc cls cvG rhss M₀ nfs, p.recs[i]? = some rc ∧ R.rd.recCls[i]? = some cls ∧
      cls < R.stage.Ms.length ∧ R.Ms₀[cls]? = some M₀ ∧
      R.stage.Ms[cls]? = some { M₀ with nfs := nfs } ∧
      out[i]? = some (cvG, { M₀ with nfs := nfs }, rhss) ∧
      Nonempty (ConLeche.ClassRecTyRun .verified (mkFEnv envC) R.g p.k rc cls cvG) ∧
      Nonempty (ClassMajorRun .verified (mkFEnv envC) p R.ctx.params
        (R.keys.getD cls default) M₀) ∧
      ConLeche.targetMajorNfs (pureOps .verified) envC p (p.formers.map (·.type))
        M₀.pfvs M₀.lvls M₀.ds M₀.ctors R.st.ctorNfs.toList = .ok nfs := by
  have hlenO := (ConLeche.classRecsRulesOk_run R.stage.hrules).1
  have hlenG := (ConLeche.classRecTysOk_run R.stage.hcvGs).1
  have hir : i < p.recs.length := by omega
  obtain ⟨rc, hrc⟩ : ∃ rc, p.recs[i]? = some rc := ⟨_, List.getElem?_eq_getElem hir⟩
  obtain ⟨cls, cvG, rhss, hc, -, T, ho, -, -⟩ := genRecRun_at R hrc
  obtain ⟨hlt, hl1, hl0⟩ := genRecCls_lt R hc
  obtain ⟨-, hallM⟩ := R.majors
  obtain ⟨-, hallN⟩ := ConLeche.classesNfs_run R.stage.hMs
  have hk : R.keys[cls]?
      = some (R.keys.getD cls default) := by
    have hkl := R.keys_length
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  obtain ⟨M₀, hM₀, hMR⟩ := hallM cls _ hk
  obtain ⟨nfs, hMs, hnfs⟩ := hallN cls M₀ hM₀
  have hgd : R.stage.Ms.getD cls default = { M₀ with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  rw [hgd] at ho
  refine ⟨rc, cls, cvG, rhss, M₀, nfs, hrc, hc, hlt, hM₀, hMs, ho, T, hMR, ?_⟩
  exact hnfs

/-- The same, at `tgtMajor`. -/
theorem genTgtMajor
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) {i : Nat} (hi : i < (ConLeche.tgtRs out).length) :
    ∃ cls M₀ nfs, R.rd.recCls[i]? = some cls ∧ cls < R.stage.Ms.length ∧ R.Ms₀[cls]? = some M₀ ∧
      R.stage.Ms[cls]? = some { M₀ with nfs := nfs } ∧
      (out.getD i default).2.1 = { M₀ with nfs := nfs } ∧
      Nonempty (ClassMajorRun .verified (mkFEnv envC) p R.ctx.params
        (R.keys.getD cls default) M₀) ∧
      ConLeche.targetMajorNfs (pureOps .verified) envC p (p.formers.map (·.type))
        M₀.pfvs M₀.lvls M₀.ds M₀.ctors R.st.ctorNfs.toList = .ok nfs := by
  have hi' : i < out.length := by simpa [ConLeche.tgtRs] using hi
  obtain ⟨-, cls, cvG, rhss, M₀, nfs, -, hc, hlt, hM₀, hMs, ho, -, hMR, hnfs⟩ := genOut_cls R hi'
  refine ⟨cls, M₀, nfs, hc, hlt, hM₀, hMs, ?_, hMR, hnfs⟩
  simp [List.getD_eq_getElem?_getD, ho]

/-- **A class checked as a MEMBER major**: `TargetMajorRun`'s member arm. -/
theorem _root_.ConLeche.ClassMajorRun.member_of {mode : CheckMode} {fe : FEnv}
    {p : BlockShape} {pfvs : List Expr}
    {key : ClassKey} {M : TargetMajor} (C : ClassMajorRun mode fe p pfvs key M)
    {m : Nat} (hM : M.member = some m) :
    p.memberNames.findIdx? (· == M.ind) = some m ∧ p.memberCtors[m]? = some M.ctors ∧
      M.lvls = p.lps.map .param ∧ M.ds = pfvs.take p.nP ∧ M.nPc = p.nP ∧ M.pfvs = pfvs ∧
      (∃ ms, p.members[m]? = some ms ∧ M.nIdx = ms.nIdx) := by
  obtain ⟨major, -⟩ := C
  cases major with
  | member I t ms hfn ht hms hpar nfs =>
    obtain rfl : t = m := Option.some.inj hM
    exact ⟨ht, by rw [ConLeche.BlockShape.memberCtors, List.getElem?_map, hms]; rfl,
      rfl, rfl, rfl, rfl, ms, hms, rfl⟩
  | outside => exact nomatch hM

/-- Every class's parameter openers are at most the block's parameters. -/
theorem genMs_pfvs_len
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) (hg : ConLeche.ClassGenScoped R.g) (t : Nat) :
    (R.stage.Ms.getD t default).pfvs.length ≤ p.nP := by
  rw [List.getD_eq_getElem?_getD]
  cases hMt : R.stage.Ms[t]? with
  | none => exact Nat.zero_le _
  | some M =>
    simp only [Option.getD_some]
    obtain ⟨hl1, hallN⟩ := ConLeche.classesNfs_run R.stage.hMs
    obtain ⟨hl0, hallM⟩ := R.majors
    have ht : t < R.Ms₀.length := by rw [← hl1]; exact (List.getElem?_eq_some_iff.mp hMt).1
    obtain ⟨M₀, hM₀⟩ : ∃ M₀, R.Ms₀[t]? = some M₀ := ⟨_, List.getElem?_eq_getElem ht⟩
    obtain ⟨nfs, hMs, -⟩ := hallN t M₀ hM₀
    rw [hMs] at hMt
    obtain rfl := Option.some.inj hMt
    have hk : t < R.keys.length := by
      rw [← hl0]; exact ht
    obtain ⟨M₀', hM₀', ⟨C⟩⟩ := hallM t _ (List.getElem?_eq_getElem hk)
    rw [hM₀] at hM₀'
    obtain rfl := Option.some.inj hM₀'
    show M₀.pfvs.length ≤ p.nP
    rw [C.pfvs_eq]
    exact Nat.le_of_eq hg.params_len

end Run

/-! ## Every outside class is a reached node -/

open ConLeche (NestKey quotName targetCtorsOf nestSeedOf NestCtxOk SeedOk TreeRec
  MemberCtorD nestCrest nestHoles openPisAtFvars PosTree PosD) in
/-- **`outsideClass_reachedNode` at the generated stage** (model-free): the seeds are
the outside classes (`classSeeds`), walked from the positivity run's state;
every stored recursor's OUTSIDE class is a seed, so its node is reached,
and it matches the seed's key read back (`NodeMajor`). -/
theorem genOutsideClass_reachedNode {envC envI : Env} (hwf : ConLeche.EnvWF envI)
    {pp : BlockShape}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)} {pos : NestState}
    {nested : Bool} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (hpos : ConLeche.PositivityRun (pureOps .verified) envI
      envI.find? pp kinds nfs pos)
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nested pos
      block out)
    (henvC : envC = ConLeche.consBlockCtors pp.nP pp.ctorGroups envI)
    (hheads : ∀ g ∈ pp.ctorGroups, ∀ c ∈ g.2, envI.find? c.1.name = none ∧
      ∀ C, (ctorEntry C (.ctorInfo c.1 pp.nP c.2 g.1)).isSome = true →
        C ∈ pp.memberNames)
    (hread : pp.members.map (·.cvT) = pp.formers) (hT : ∀ cv ∈ pp.formers, cv.type.hasFvar = false)
    (hcl : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), pp.memberCtors[c]? = some cs →
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor → ctor.1.type.hasFvar = false)
    (hlpsC : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), pp.memberCtors[c]? = some cs →
      ∀ ctor ∈ cs, ctor.1.levelParams = pp.lps) :
    ∃ cvTa0 fvsP rest holes, pp.formers.head? = some cvTa0 ∧
      openPisAtFvars pp.nP cvTa0.type 0 = some (fvsP, rest) ∧
      nestHoles (pp.nestCtx fvsP envI.find?) = some holes ∧
      R.ctx = pp.nestCtx fvsP envI.find? ∧
      (∀ e ∈ pos.ctorNfs.toList, e ∈ R.st.ctorNfs.toList) ∧
      ∀ c, c < out.length → (out.getD c default).2.1.member = none →
        ∃ ts : List PosTree,
          ((∃ (m : Nat) (cs : List (ConstantVal × Nat)) (j : Nat) (ctor : ConstantVal × Nat)
            (crest : Expr) (ks : List NestFieldKind),
            pp.memberCtors[m]? = some cs ∧ cs[j]? = some ctor ∧
            nestCrest (pp.nestCtx fvsP envI.find?).names (pp.lps.map .param) fvsP holes
              ctor.1.type = some crest ∧
            MemberCtorD (pureOps .verified) envI (pp.nestCtx fvsP envI.find?)
              ctor.2 crest ks ((nfs.getD m []).getD j default) ts) ∨
           ∃ key, PosD (pureOps .verified) envI (pp.nestCtx fvsP envI.find?)
             (.seed key) ts) ∧
          TreeRec (pureOps .verified) envI (pp.nestCtx fvsP envI.find?)
            R.st.ctorNfs.toList ts ∧
          ∃ t, PosTree.Reached ts t ∧
            ConLeche.PosNodeOk (pureOps .verified) envI (pp.nestCtx fvsP envI.find?) t ∧
            NodeMajor envC pp (pp.formers.map (·.type))
              (pp.nestCtx fvsP envI.find?) (out.getD c default).2.1 t := by
  have hwsc : ∀ dep e w, (pureOps .verified).whnf envI dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w := fun dep e w hw hws => ConLeche.whnf_WScoped hwf hw hws
  obtain ⟨cvTa0, fvsP, rest, holes, h1, h2, h3, hder⟩ :=
    ConLeche.checkBlockPositivity_deriv hwsc hpos
  have hctx : NestCtxOk (pp.nestCtx fvsP envI.find?) :=
    (ConLeche.nestCtx_ok_of_envWF hwf pp fvsP (fun ms hms => hT _ (by
      rw [← hread]; exact List.mem_map_of_mem hms))).1
  have hparIdx : ∀ i, i < pp.nP → ∃ ty, fvsP[i]? = some (.fvar i ty) := by
    intro i hi
    have hl := ConLeche.Verify.openPisAtFvars_length _ h2
    obtain ⟨ty, hty⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _
      (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getElem?_eq_getElem (by omega), hty]; simp⟩
  have hparN : ∀ x ∈ fvsP, Expr.WScoped pp.nP x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    have hw := (ConLeche.openPisAtFvars_WScoped pp.nP cvTa0.type 0 h2
      (Expr.WScoped.of_not_hasFvar (hT _ (List.mem_of_getElem?
        (List.head?_eq_getElem?.symm.trans h1))))).1 x hx
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _ hi
    have hilt : i < pp.nP := by
      rw [← ConLeche.Verify.openPisAtFvars_length _ h2]; exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨by omega, hw.2⟩
  have hpar : ∀ x ∈ fvsP, Expr.WScoped ((pp.nestCtx fvsP envI.find?).hiAt 0) x :=
    fun x hx => Expr.WScoped.mono (by simp only [ConLeche.NestCtx.hiAt, BlockShape.nestCtx]; omega)
      (hparN x hx)
  have hIpos := (hder hctx hpar hcl hlpsC).2.2
  -- the run's context is the positivity run's
  obtain ⟨cvTa0', fvsP', rest', hcv', hop', hctxR, hholesR⟩ := ConLeche.blockNestCtx_inv R.hctx
  rw [show (mkFEnv envI).find? = envI.find? from funext (ConLeche.mkFEnv_find? envI)] at hctxR
  rw [h1] at hcv'
  obtain rfl := Option.some.inj hcv'
  rw [h2] at hop'
  obtain ⟨rfl, rfl⟩ : fvsP = fvsP' ∧ rest = rest' := by simpa using hop'
  have hctxEq : pp.nestCtx fvsP envI.find?
      = pp.nestCtx fvsP envI.find? := rfl
  rw [hctxEq] at hctxR
  rw [hctxR, h3] at hholesR
  obtain rfl := Option.some.inj hholesR
  have hst := R.hst
  rw [hctxR] at hst
  refine ⟨cvTa0, fvsP, rest, R.holes, h1, h2, h3, hctxR, ?_⟩
  generalize hctxE : pp.nestCtx fvsP envI.find? = ctx at *
  have hholes := ConLeche.nestHoles_ok hctx
    (fun x hx => by rw [← hctxE] at hx ⊢; exact hparN x hx) h3
  have hlenP : ctx.params.length = ctx.nP := by
    rw [← hctxE]; exact ConLeche.Verify.openPisAtFvars_length _ h2
  have hnP : ctx.nP = pp.nP := by rw [← hctxE]; rfl
  have hnames : ctx.names = pp.memberNames := by rw [← hctxE]; rfl
  have hparams : ctx.params = fvsP := by rw [← hctxE]; rfl
  -- the classes as majors
  obtain ⟨hlenM₀, hallM₀⟩ := R.majors
  have hMR : ∀ M ∈ R.Ms₀, ∃ key, Nonempty (ClassMajorRun .verified (mkFEnv envC)
      pp R.ctx.params key M) := by
    intro M hM
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
    have hil : i < R.keys.length := by
      rw [← hlenM₀]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨M', hM', hC⟩ := hallM₀ i _ (List.getElem?_eq_getElem hil)
    rw [hi] at hM'
    obtain rfl := Option.some.inj hM'
    exact ⟨_, hC⟩
  -- every seed is well formed
  have hok : ∀ s ∈ ConLeche.classSeeds ctx R.holes R.Ms₀, SeedOk ctx s := by
    intro s hs
    obtain ⟨M, hM, hMo, rfl⟩ := mem_classSeeds' hs
    obtain ⟨key, ⟨C⟩⟩ := hMR M hM
    obtain ⟨sI, hfi, hnq, hct, hdsLen, hsc, hinst, -⟩ := C.outside_of hMo
    have hnm : M.ind ∉ pp.memberNames := by
      intro hmem
      have := List.findIdx?_eq_none_iff.mp hfi _ hmem
      simp at this
    obtain ⟨cvI, capsI, hfI⟩ := ConLeche.Model.targetOutsideInst_find hinst
    rw [ConLeche.mkFEnv_find?] at hfI
    rw [targetCtorsOf_mkFEnv, henvC, nestContainer_consBlockCtors hheads hnm (by rw [← henvC]; exact hfI),
      ← nestContainer_ctx (ctx := ctx) (fun n => by rw [← hctxE]; rfl)]
      at hct
    have hds : ∀ x ∈ M.ds, x.fvarsBelow ctx.nP := fun x hx => by
      rw [hnP]; exact ConLeche.Expr.fvarB_le (hsc x hx).2
    have hw := ConLeche.nestSeedOf_ds (I := M.ind) (us := M.lvls) (nPc := M.nPc)
      h3 hlenP hds
    have hW : ∀ x ∈ (nestSeedOf ctx R.holes M.ind M.lvls M.ds M.nPc).1.ds,
        Expr.WScoped (ctx.hiAt 0) x := fun x hx => (hw x hx).2 (fun y hy => (hholes y hy).1)
          (fun y hy => hpar y (by rw [← hctxE] at hy; exact hy))
    have hB := ConLeche.nestSeedOf_closed (I := M.ind) (us := M.lvls) (nPc := M.nPc)
      h3 (fun a ha => by
        rw [← hctxE] at ha
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
        obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _ hi
        exact ⟨_, ty, rfl⟩)
      (fun x hx => ConLeche.Expr.bvarB_le (Nat.le_of_eq (hsc x hx).1))
    refine ⟨by simp only [nestSeedOf]; rw [hnames]; simpa using hnm, hnq, ⟨_, hct⟩,
      by simp [nestSeedOf, hdsLen],
      fun x hx => ⟨fun hs' hh' l hl => ?_, hW x hx⟩, fun x hx => ⟨?_, ?_⟩⟩
    · rw [h3] at hh'
      obtain rfl := Option.some.inj hh'
      exact (hw x hx).1 l hl
    · have := ConLeche.Expr.looseBVarsBounded_iff.mp (hB x hx)
      rw [ConLeche.Expr.bvarB_eq]; omega
    · rw [ConLeche.Expr.fvarB_eq]
      exact ConLeche.Expr.fvarsBelow_iff.mp (ConLeche.Expr.WScoped.fvarsBelow (hW x hx))
  obtain ⟨-, hall, ⟨l, hl⟩⟩ := ConLeche.nestSeeds_deriv hctx
    (ConLeche.nestRootOk_of_open (ctx := ctx) (by rw [← hctxE]; exact h2)) hwsc _ _ _ hst hok hIpos
  refine ⟨fun e he => by rw [hl]; exact List.mem_append_left _ he, fun c hc hM => ?_⟩
  -- the class's checked major, and its seed
  obtain ⟨-, cls, cvG, rhss, M₀, nfs', -, -, hlt, hM₀, -, ho, -, ⟨C⟩, -⟩ := genOut_cls R hc
  have hMeq : (out.getD c default).2.1 = { M₀ with nfs := nfs' } := by
    simp [List.getD_eq_getElem?_getD, ho]
  have hM₀o : M₀.member = none := by rw [hMeq] at hM; exact hM
  obtain ⟨grp, tsF, hD, hgrp, htr⟩ := hall _ (classSeeds_mem' (List.mem_of_getElem? hM₀) hM₀o)
  obtain ⟨-, -, -, -, -, hsc, -, hpfv⟩ := C.outside_of hM₀o
  have hpl : M₀.pfvs.length = pp.nP := by
    rw [hpfv, hctxR, hparams]; exact ConLeche.Verify.openPisAtFvars_length _ h2
  have hds : ∀ x ∈ M₀.ds, x.fvarsBelow ctx.nP := fun x hx => by
    rw [hnP]; exact ConLeche.Expr.fvarB_le (hsc x hx).2
  have hroot : PosTree.node [] [] (nestSeedOf ctx R.holes M₀.ind M₀.lvls M₀.ds
      M₀.nPc).1 grp tsF ∈ PosTree.forest [PosTree.node [] [] (nestSeedOf ctx R.holes M₀.ind
        M₀.lvls M₀.ds M₀.nPc).1 grp tsF] :=
    PosTree.mem_forest_iff.mpr ⟨_, List.mem_cons_self, PosTree.mem_nodes.mpr (Or.inl rfl)⟩
  refine ⟨_, Or.inr ⟨_, hD⟩, htr, _, .root List.mem_cons_self,
    ConLeche.posD_nodes hD _ hroot, ?_⟩
  rw [hMeq]
  refine ⟨hM₀o, hgrp, ?_⟩
  unfold ClassMatches
  exact ConLeche.targetClassMatch_self
    (fun a ha => ⟨(hsc a ha).1, by rw [hpl]; exact (hsc a ha).2⟩)
    (seed_readback h3 (fun i hi => by rw [← hctxE]; exact hparIdx i (hnP ▸ hi))
      hlenP hds)


/-- **`NodeListCover` from the reached nodes** (`genOutsideClass_reachedNode` gives, per
outside class, a reached node of its seed's derivation matching it): a node list holding every
such node covers every live outside class. -/
theorem nodeListCoverS_of_reached {V : Type _} [SetTheory V] {envC : Env} {ctx : NestCtx}
    {p : BlockShape} {formerTys : List Expr} {C : TgtCls V} {Mj : Nat → TargetMajor}
    {ns : List ConLeche.PosTree} {xs : List V} {K : Nat}
    (h : ∀ c, c < K → (Mj c).member = none → ∃ t ∈ ns, NodeMajor envC p formerTys ctx (Mj c) t) :
    NodeListCover envC ctx p formerTys C Mj ns xs K :=
  fun c hc hm _ => h c hc hm

/-! ## The node list -/

end ConLeche.Model
