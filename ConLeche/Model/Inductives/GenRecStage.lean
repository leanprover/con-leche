module

public import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.NestScope

public section

namespace ConLeche

/-! ## The pre-pass's classes have motives -/

/-- **Every recursor's class, as the pre-pass reads it, has a motive**:
`classRead` reads a recursor's class as the motive ordinal of its
conclusion's head (`classOfMotiveVar`), an index into the very list of
motive slots `ClassRead.motiveSlot` indexes.  (A fact about the
pre-pass's OUTPUT shape, not about the stream.) -/
theorem classRead_recCls_motive {nP : Nat} {nPc : Name → Nat} {recs : List RecShape}
    {rd : ClassRead} (h : classRead nP nPc recs = some rd) :
    ∀ c ∈ rd.recCls, ∃ s, ClassRead.motiveSlot ⟨rd.slots, []⟩ c = some s := by
  unfold classRead at h
  obtain ⟨rc0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, body⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨slots, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨recCls, hrc, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨rc, -, hf⟩ := option_mapM_mem hrc c hc
  obtain ⟨⟨_, concl⟩, -, hf⟩ := Option.bind_eq_some_iff.mp hf
  simp only at hf
  split at hf
  · rename_i q _ _
    unfold classOfMotiveVar at hf
    split at hf
    · obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact ⟨_, List.getElem?_eq_getElem hlt⟩
    · exact nomatch hf
  · exact nomatch hf

end ConLeche

namespace ConLeche.Model
open ConLeche (Env Expr Level ConstantVal BlockShape RecShape GenRecRun ClassRecTyRun
  mkFEnv NestState ConstantInfo TargetMajor structElimLevel classFeR classRecOf classRulesOk)

section Stage

variable {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool} {pos : NestState}
  {formers : List ConstantVal} {block : List ConstantInfo}
  {memberCtors : List (List (ConstantVal × Nat))}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The stage-(b) list of a generated run: each generated constant, its
class's index count, the family's elimination level. -/
@[expose] def genCvRus (cvGs : List ConstantVal) (recCls : List Nat) (Ms : List TargetMajor)
    (elim : Level) : List (ConstantVal × Nat × Level) :=
  (cvGs.zip recCls).map fun q => (q.1, (Ms.getD q.2 default).nIdx, elim)

/-- **The run at one recursor**: its class, its generated (stored)
constant and type run, its stored entry and its rules' run. -/
theorem genRecRun_at
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {i : Nat} {rc : RecShape} (hrc : p.recs[i]? = some rc) :
    ∃ c cvG rhss, R.rd.recCls[i]? = some c ∧ R.cvGs[i]? = some cvG ∧
      Nonempty (ClassRecTyRun .verified (mkFEnv envC) R.g p.k rc c cvG) ∧
      out[i]? = some (cvG, R.Ms.getD c default, rhss) ∧
      classRulesOk (pureOps .verified) (mkFEnv envC)
        (classFeR p R.Ms R.cvGs R.rd.recCls (mkFEnv envC)) R.g
        (classRecOf R.rd.recCls R.cvGs) cvG
        c (R.ctors.getD c []) = .ok rhss ∧
      (genCvRus R.cvGs R.rd.recCls R.Ms (structElimLevel p.elim p.large))[i]?
        = some (cvG, (R.Ms.getD c default).nIdx, structElimLevel p.elim p.large) := by
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  obtain ⟨-, hallG⟩ := ConLeche.classRecTysOk_run hcvGs
  obtain ⟨-, hallO⟩ := ConLeche.classRecsRulesOk_run hrules
  obtain ⟨c, cvG, hc, hG, T⟩ := hallG i rc hrc
  obtain ⟨rhss, ho, hr⟩ := hallO i cvG c hG hc
  refine ⟨c, cvG, rhss, hc, hG, T, ho, hr, ?_⟩
  have hz : (R.cvGs.zip R.rd.recCls)[i]? = some (cvG, c) :=
    List.getElem?_zip_eq_some.mpr ⟨hG, hc⟩
  simp only [genCvRus, List.getElem?_map, hz, Option.map_some]

end Stage

end ConLeche.Model
