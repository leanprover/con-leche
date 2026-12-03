module

public import ConLeche.Model.Inductives.GenRecStage
public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Verify.Inductives.RecStageFacts
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions

public section

/-!
# The generated stage's run: the run-level facts

The facts of the generated stage's RUN alone (model-free; the reading half went with the
`Term` semantics, task NOTERM) — the family's lengths, the shared prefix's
length, the prefix positions of the motives and minor premises, the
callees of the generated `ih`s.
-/

namespace ConLeche.Model
open ConLeche.Verify

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape BlockShape TargetMajor
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassGenScoped RecShape NestState)

section Run

variable {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool} {pos : NestState}
  {formers : List ConstantVal} {block : List ConstantInfo}
  {memberCtors : List (List (ConstantVal × Nat))}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The pre-pass reads one class per recursor. -/
theorem genRun_recCls_length
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) :
    R.rd.recCls.length = p.recs.length := by
  have hrd := R.hrd
  -- the pre-pass reads the stream's raw records, one class per record
  unfold ConLeche.classRead at hrd
  obtain ⟨rc0, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
  obtain ⟨⟨_, body⟩, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
  obtain ⟨slots, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
  obtain ⟨recCls, hrc, hrd⟩ := Option.bind_eq_some_iff.mp hrd
  simp only [Option.pure_def, Option.some.injEq] at hrd
  rw [← hrd]
  show recCls.length = _
  rw [ConLeche.option_mapM_length hrc]

/-- The stored family has one entry per recursor, as do the generated
constants. -/
theorem genRun_lengths
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) :
    out.length = p.recs.length ∧ R.stage.cvGs.length = p.recs.length := by
  obtain ⟨hlenG, -⟩ := ConLeche.classRecTysOk_run R.stage.hcvGs
  obtain ⟨hlenO, -⟩ := ConLeche.classRecsRulesOk_run R.stage.hrules
  have hlc := genRun_recCls_length R
  refine ⟨?_, hlenG⟩
  rw [hlenO, hlenG]
  have : R.rd.recCls.length = p.recs.length := hlc
  simp [this]

/-- **The run at a stored recursor**, by its position in the stored
family. -/
theorem genRun_at
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {c : Nat} (hc : c < (tgtRs out).length) :
    ∃ rc cls cvG rhss, p.recs[c]? = some rc ∧ R.rd.recCls[c]? = some cls ∧
      R.stage.cvGs[c]? = some cvG ∧ Nonempty (ConLeche.ClassRecTyRun .verified (mkFEnv envC) R.g p.k rc cls cvG) ∧
      out[c]? = some (cvG, R.stage.Ms.getD cls default, rhss) ∧
      (out.getD c default).2.1 = R.stage.Ms.getD cls default ∧ genClsOf R.rd c = cls := by
  have hco : c < p.recs.length := by
    rw [← (genRun_lengths R).1]; simpa [tgtRs] using hc
  obtain ⟨rc, hrc⟩ : ∃ rc, p.recs[c]? = some rc := ⟨_, List.getElem?_eq_getElem hco⟩
  obtain ⟨cls, cvG, rhss, hcls, hG, T, ho, -, -⟩ := genRecRun_at R hrc
  refine ⟨rc, cls, cvG, rhss, hrc, hcls, hG, T, ho, ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD, ho]
  · simp [genClsOf, List.getD_eq_getElem?_getD, hcls]

/-- The prefix is the parameters and the slots. -/
theorem genRun_pre_length
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) (hg : ClassGenScoped R.g) :
    R.stage.pre.length = p.nP + R.rd.slots.length :=
  (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1

/-- A recursor's class has a motive slot. -/
theorem genRun_motive
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {c : Nat} (hc : c < (tgtRs out).length) :
    ∃ s, ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c) = some s ∧
      s < R.rd.slots.length := by
  obtain ⟨-, cls, -, -, -, hcls, -, -, -, -, hgc⟩ := genRun_at R hc
  obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive R.hrd cls (List.mem_of_getElem? hcls)
  rw [hgc]
  exact ⟨s, hs, ConLeche.ClassRead.motiveSlot_lt hs⟩

/-- **A class of the run**, checked as a major (`ClassMajorRun`), with its
table entries. -/
theorem genRun_class
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {i : Nat} (hi : i < R.stage.Ms.length) :
    ∃ key M₀ nfs, R.stage.Ms[i]? = some { M₀ with nfs := nfs } ∧ R.Ms₀[i]? = some M₀ ∧
      Nonempty (ConLeche.ClassMajorRun .verified (mkFEnv envC) p R.ctx.params key M₀) := by
  obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.stage.hMs
  obtain ⟨hlM, hallM⟩ := R.majors
  have hi0 : i < R.Ms₀.length := by omega
  have hik : i < R.keys.length := by omega
  obtain ⟨M, hM, hrun⟩ := hallM i _ (List.getElem?_eq_getElem hik)
  obtain ⟨nfs, hMs, -⟩ := hallN i M hM
  exact ⟨_, M, nfs, hMs, hM, hrun⟩

/-- **A member class**: the block's member `t`, its index count the
member's. -/
theorem genRun_member
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {cls t : Nat} (hm : (R.stage.Ms.getD cls default).member = some t) :
    ∃ ms, p.members[t]? = some ms ∧ (R.stage.Ms.getD cls default).nIdx = ms.nIdx ∧
      t < p.k := by
  have hi : cls < R.stage.Ms.length := by
    rcases Nat.lt_or_ge cls R.stage.Ms.length with hl | hl
    · exact hl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hm
      exact nomatch hm
  obtain ⟨key, M₀, nfs, hMs, -, ⟨CR⟩⟩ := genRun_class R hi
  have hget : R.stage.Ms.getD cls default = { M₀ with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  rw [hget] at hm ⊢
  have hmaj := CR.major
  cases hmaj with
  | member I t' ms hfn ht hms hpar nfs' =>
    obtain rfl : t' = t := by simpa using hm
    refine ⟨ms, hms, rfl, ?_⟩
    have := (List.getElem?_eq_some_iff.mp hms).1
    exact this
  | outside => exact nomatch hm

/-- The member recursor's record names its class's member. -/
theorem genRun_recTgt
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {c t : Nat} (hc : c < (tgtRs out).length) (hm : ((out.getD c default).2.1).member = some t) :
    p.recTgtAt c = t := by
  obtain ⟨rc, cls, cvG, rhss, hrc, hcls, -, ⟨T⟩, -, hM, -⟩ := genRun_at R hc
  rw [hM] at hm
  show (p.recs.getD c default).tgt = t
  rw [List.getD_eq_getElem?_getD, hrc, Option.getD_some, T.htgt]
  show ((R.stage.Ms.getD cls default).member.getD p.k) = t
  rw [hm]; rfl

/-- The rule count is the class's constructor count. -/
theorem genRun_nCt {c : Nat} (hc : c < (tgtRs out).length) :
    blockRecNCt (tgtRs out) c = ((out.getD c default).2.1).ctors.length := by
  have hc' : c < out.length := by simpa [tgtRs] using hc
  simp [blockRecNCt, tgtRs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']

/-! ## The stored conclusion is the motive applied -/

/-- The motive slots are as many as the classes. -/
theorem motiveSlot_lt_classesR : ∀ (slots : List ConLeche.ClassSlot) (rc : List Nat) (c s : Nat),
    ConLeche.ClassRead.motiveSlot ⟨slots, rc⟩ c = some s →
      c < (ConLeche.ClassRead.classes ⟨slots, rc⟩).length
  | [], _, c, s, h => by
    simp [ConLeche.ClassRead.motiveSlot] at h
  | a :: l, rc, c, s, h => by
    unfold ConLeche.ClassRead.motiveSlot at h
    unfold ConLeche.ClassRead.classes
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.getElem?_cons_zero] at h
    cases a with
    | motive k =>
      simp only [List.filterMap_cons, List.length_cons, ite_true] at h ⊢
      cases c with
      | zero => omega
      | succ c =>
        simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', -⟩ := h
        have := motiveSlot_lt_classesR l rc c s' (by
          unfold ConLeche.ClassRead.motiveSlot
          simpa [Function.comp_def] using hs')
        unfold ConLeche.ClassRead.classes at this
        simpa using this
    | minor c' C ihs =>
      simp only [List.filterMap_cons] at h ⊢
      simp only [Bool.false_eq_true, ite_false, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨s', hs', -⟩ := h
      have := motiveSlot_lt_classesR l rc c s' (by
        unfold ConLeche.ClassRead.motiveSlot
        simpa [Function.comp_def] using hs')
      unfold ConLeche.ClassRead.classes at this
      simpa using this

/-- A recursor's class is one of the run's classes. -/
theorem genRun_cls_lt
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {c : Nat} (hc : c < (tgtRs out).length) : genClsOf R.rd c < R.stage.Ms.length := by
  obtain ⟨-, cls, -, -, -, hcls, -, -, -, -, hgc⟩ := genRun_at R hc
  obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive R.hrd cls (List.mem_of_getElem? hcls)
  obtain ⟨hlN, -⟩ := ConLeche.classesNfs_run R.stage.hMs
  obtain ⟨hlM, -⟩ := R.majors
  rw [hgc, hlN, hlM, R.keys_length]
  exact motiveSlot_lt_classesR R.rd.slots [] cls s hs

end Run


end ConLeche.Model
