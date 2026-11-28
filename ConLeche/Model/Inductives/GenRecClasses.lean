module

public import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.NestScope
public import ConLeche.Verify.Inductives.RecStage

public section

/-!
# The generated recursor stage: the classes' constructors and outside data

The facts of the generated stage (`GenRecRun`) about the CLASSES its
stored recursors eliminate, for the stage's assembly (`genRecStage`,
`GenRecAssembly.lean`):

* `genRecClassAt` — the stored family's `j`-th major is a class the stage
  checked as a major (`ClassMajorRun`), with its table entries: the
  recursor's class (the pre-pass's `recCls`) is in range
  (`classRead_recCls_lt`), and `out[j]`'s major is `classesNfs`'s entry
  there (`classRecsRulesOk_run`, `classesNfs_run`, `classMajors_run`);
The skeleton's constructor rows (`genRecCtor_find`/`_in`/`_seam`) and the outside classes'
records (`genOutCls`) were readings of the old model; on values they are the class records
`TgtOutClsS` (`TargetClassS.lean`) and the block datum's `LfpOkS`, premises of the stage.
-/

namespace ConLeche

/-! ## The pre-pass's classes are in range

The pre-pass reads every recursor's class as a motive ORDINAL
(`classOfMotiveVar`: an index into the motives' positions), so it is
below the number of motives, which is the number of classes.  Nothing
else is read from how the pre-pass ran. -/

/-- Filtering the positions of a list by a predicate on the entry counts
the entries. -/
theorem range_filter_getElem?_length {α : Type} (q : Option α → Bool) :
    ∀ l : List α, ((List.range l.length).filter fun s => q l[s]?).length
      = (l.filter fun a => q (some a)).length
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have ih := range_filter_getElem?_length q l
    have hmap : ((List.range l.length).map Nat.succ).filter (fun s => q (a :: l)[s]?)
        = ((List.range l.length).filter fun s => q l[s]?).map Nat.succ := by
      rw [List.filter_map]; rfl
    rw [List.filter_cons]
    by_cases ha : q (some a) = true
    · simp only [List.getElem?_cons_zero, ha, ite_true, List.length_cons, hmap,
        List.length_map, ih]
    · simp only [List.getElem?_cons_zero, ha, Bool.false_eq_true, ite_false, hmap,
        List.length_map, ih]

/-- The motives' positions are as many as the classes. -/
theorem classRead_motPos_length (slots : List ClassSlot) :
    ((List.range slots.length).filter fun s =>
        match slots[s]? with | some (.motive _) => true | _ => false).length
      = (ClassRead.classes ⟨slots, []⟩).length := by
  refine (range_filter_getElem?_length
    (fun o : Option ClassSlot => match o with | some (.motive _) => true | _ => false)
    slots).trans ?_
  unfold ClassRead.classes
  simp only

  induction slots with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [ih]

/-- **Every recursor's class is a class**: the pre-pass's `recCls` entries
are below the number of classes it read. -/
theorem classRead_recCls_lt {nP : Nat} {nPc : Name → Nat} {recs : List RecShape}
    {rd : ClassRead} (h : classRead nP nPc recs = some rd) :
    ∀ c ∈ rd.recCls, c < rd.classes.length := by
  unfold classRead at h
  obtain ⟨rc0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨fvs0, body⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨slots, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨recCls, hrc, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨rc, -, hf⟩ := option_mapM_mem hrc c hc
  obtain ⟨⟨fvs, concl⟩, -, hf⟩ := Option.bind_eq_some_iff.mp hf
  simp only at hf
  split at hf
  · next p _ _ =>
    unfold classOfMotiveVar at hf
    split at hf
    · obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact Nat.lt_of_lt_of_eq hlt (classRead_motPos_length slots)
    · exact nomatch hf
  · exact nomatch hf

/-! ## The stored family's majors are the checked classes -/

variable {mode : CheckMode}

theorem genRecClassAt {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    {nb : Bool} {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun mode fe₁ env₁ fe p nb pos block out)
    {j : Nat} {t : ConstantVal × TargetMajor × List Expr} (ho : out[j]? = some t) :
    ∃ key M₀ nfs, t.2.1 = { M₀ with nfs := nfs } ∧
      Nonempty (ClassMajorRun mode fe p R.ctx.params key M₀) := by
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  have hj : j < out.length := (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨cvG, hcvG⟩ : ∃ cvG, R.cvGs[j]? = some cvG :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c, hc⟩ : ∃ c, R.rd.recCls[j]? = some c :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨rhss, ho', -⟩ := hallO j cvG c hcvG hc
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  have hcl : c < R.rd.classes.length :=
    classRead_recCls_lt R.hrd c (List.mem_of_getElem? hc)
  obtain ⟨hlen₀, hall₀⟩ := R.majors
  obtain ⟨hlenN, hallN⟩ := classesNfs_run R.hMs
  obtain ⟨key, hkey⟩ : ∃ key, R.keys[c]? = some key :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.keys_length]; exact hcl)⟩
  obtain ⟨M₀, hM₀, ⟨Rc⟩⟩ := hall₀ c key hkey
  obtain ⟨nfs, hMs, -⟩ := hallN c M₀ hM₀
  refine ⟨key, M₀, nfs, ?_, ⟨Rc⟩⟩
  change (R.Ms.getD c default) = _
  rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]

end ConLeche

namespace ConLeche.Model

open ConLeche (CheckMode Env Expr Name Level ConstantVal ConstantInfo BlockShape BlockShape
  TargetMajor FEnv GenRecRun ClassMajorRun NestState)

section Ctors

variable {fe₁ : FEnv} {env₁ : Env} {envC : Env} {pp : BlockShape} {nb : Bool}
  {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The `j`-th stored record, as `out`'s `j`-th entry. -/
theorem tgtRs_getElem? {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (tgtRs out)[j]? = some r) :
    ∃ t, out[j]? = some t ∧ r = (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) ∧
      ConLeche.tgtMajorsOf out j = t.2.1 := by
  simp only [tgtRs, List.getElem?_map] at hr
  cases ho : out[j]? with
  | none => rw [ho] at hr; exact nomatch hr
  | some t =>
    rw [ho] at hr
    refine ⟨t, rfl, (Option.some.inj hr).symm, ?_⟩
    simp [ConLeche.tgtMajorsOf, List.getD_eq_getElem?_getD, ho]

end Ctors

end ConLeche.Model
