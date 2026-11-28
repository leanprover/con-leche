module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Verify.Inductives.NestScope

public section

/-!
# The generated stage's classes (lane GENREC-B2; model-free remainder)

* the run's classes per recursor (`genOut_cls`, `genTgtMajor`): a stored
  recursor's major is its class's checked major (`classMajors`) with its table entries
  (`classesNfs`); the class seeds (`mem_classSeeds'`, `classSeeds_mem'`); a class run's member
  and outside shapes.

The node list over the table (`genRecCtx_nodes`) and the reached-node fact
(`genOutsideClass_reachedNode`) served the node route's class induction at OUTSIDE classes,
not ported (task NOTERM): that induction is a premise of the stage (`GenClassNodes.lean`).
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
    c < R.Ms.length ∧ R.Ms.length = R.Ms₀.length ∧ R.Ms₀.length = R.rd.classes.length := by
  obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive R.hrd c (List.mem_of_getElem? hc)
  have h1 := motiveSlot_lt_classes hs
  have hl0 := (R.majors).1
  rw [R.keys_length] at hl0
  have hl1 := (ConLeche.classesNfs_run R.hMs).1
  have e : (ClassRead.classes ⟨R.rd.slots, []⟩) = R.rd.classes := rfl
  rw [e] at h1
  exact ⟨by omega, hl1, hl0⟩

theorem genOut_cls
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) {i : Nat} (hi : i < out.length) :
    ∃ rc cls cvG rhss M₀ nfs, p.recs[i]? = some rc ∧ R.rd.recCls[i]? = some cls ∧
      cls < R.Ms.length ∧ R.Ms₀[cls]? = some M₀ ∧
      R.Ms[cls]? = some { M₀ with nfs := nfs } ∧
      out[i]? = some (cvG, { M₀ with nfs := nfs }, rhss) ∧
      Nonempty (ConLeche.ClassRecTyRun .verified (mkFEnv envC) R.g p.k rc cls cvG) ∧
      Nonempty (ClassMajorRun .verified (mkFEnv envC) p R.ctx.params
        (R.keys.getD cls default) M₀) ∧
      ConLeche.targetMajorNfs (pureOps .verified) envC p (p.formers.map (·.type))
        M₀.pfvs M₀.lvls M₀.ds M₀.ctors R.st.ctorNfs.toList = .ok nfs := by
  have hlenO := (ConLeche.classRecsRulesOk_run R.hrules).1
  have hlenG := (ConLeche.classRecTysOk_run R.hcvGs).1
  have hir : i < p.recs.length := by omega
  obtain ⟨rc, hrc⟩ : ∃ rc, p.recs[i]? = some rc := ⟨_, List.getElem?_eq_getElem hir⟩
  obtain ⟨cls, cvG, rhss, hc, -, T, ho, -, -⟩ := genRecRun_at R hrc
  obtain ⟨hlt, hl1, hl0⟩ := genRecCls_lt R hc
  obtain ⟨-, hallM⟩ := R.majors
  obtain ⟨-, hallN⟩ := ConLeche.classesNfs_run R.hMs
  have hk : R.keys[cls]?
      = some (R.keys.getD cls default) := by
    have hkl := R.keys_length
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  obtain ⟨M₀, hM₀, hMR⟩ := hallM cls _ hk
  obtain ⟨nfs, hMs, hnfs⟩ := hallN cls M₀ hM₀
  have hgd : R.Ms.getD cls default = { M₀ with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  rw [hgd] at ho
  refine ⟨rc, cls, cvG, rhss, M₀, nfs, hrc, hc, hlt, hM₀, hMs, ho, T, hMR, ?_⟩
  exact hnfs

/-- The same, at `tgtMajor`. -/
theorem genTgtMajor
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) {i : Nat} (hi : i < (ConLeche.tgtRs out).length) :
    ∃ cls M₀ nfs, R.rd.recCls[i]? = some cls ∧ cls < R.Ms.length ∧ R.Ms₀[cls]? = some M₀ ∧
      R.Ms[cls]? = some { M₀ with nfs := nfs } ∧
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
    (R.Ms.getD t default).pfvs.length ≤ p.nP := by
  rw [List.getD_eq_getElem?_getD]
  cases hMt : R.Ms[t]? with
  | none => exact Nat.zero_le _
  | some M =>
    simp only [Option.getD_some]
    obtain ⟨hl1, hallN⟩ := ConLeche.classesNfs_run R.hMs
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

/-! ## The node list -/

end ConLeche.Model
