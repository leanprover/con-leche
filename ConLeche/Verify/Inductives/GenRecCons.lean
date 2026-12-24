module

public import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.NestScope

public section

/-!
# The generated recursors' cons, model-free (task NOTERM, wave B, L5 Gen bulk)

The facts of the generated stage's cons (`consBlockRecsT pp 0 out envC`) that the recursors' model
(`Model/Inductives/`) reads off the run alone:

* `GenRecRun.out_length`, `GenRecRun.out_at` — a stored recursor is its record over the
  generated type, checked as a constant (`classConstOk`), its rules the class's generated ones;
* `GenRecRun.names_eq`, `GenRecRun.lps_eq` (the recursors share the level parameters
  `recLps pp`, the records' pin `blockRecLpsOk`).
-/

namespace ConLeche

variable {lim : Nat}

/-! ## 2. The run's recursors -/

/-- The recursors' shared level parameters (the records' pin `blockRecLpsOk`): the block's,
with the elimination parameter in front at a large eliminator. -/
@[expose] def recLps (p : BlockShape) : List Name :=
  if p.large then p.elim :: p.lps else p.lps

/-- The records' pin checks the level parameters. -/
theorem targetRecPins_lpsOk {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) : blockRecLpsOk q = true := by
  by_cases hn : blockRecLpsOk q = true
  · exact hn
  exfalso
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  simp only [hn, ↓reduceIte, Bool.false_eq_true] at h
  exact nomatch h

/-- The records' pin checks the family's names pairwise distinct. -/
theorem targetRecPins_nodupR {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) : (q.recs.map (·.cvR.name)).Nodup := by
  by_cases hn : (q.recs.map (·.cvR.name)).Nodup
  · exact hn
  exfalso
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  simp only [hn, ↓reduceIte] at h
  repeat' split at h
  all_goals exact nomatch h

section Run

variable {fe₁ : FEnv} {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The stored family has one entry per record. -/
theorem GenRecRun.out_length (R : GenRecRun (.verified lim) fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    out.length = p.recs.length := by
  obtain ⟨hlenG, -⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, -⟩ := classRecsRulesOk_run R.hrules
  have hrc : R.rd.recCls.length = p.recs.length := by
    have hrd := R.hrd
    unfold ConLeche.classRead at hrd
    obtain ⟨rc0, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    obtain ⟨⟨_, body⟩, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    obtain ⟨slots, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    obtain ⟨recCls, hrc, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    simp only [Option.pure_def, Option.some.injEq] at hrd
    rw [← hrd]
    exact option_mapM_length hrc
  rw [hlenO, hlenG, hrc, Nat.min_self]

/-- **A stored recursor**: its record `rc`, its class `cls`; the stored constant is the record's
name and level parameters over the generated type `gty`, checked as a constant at the
constructors' environment; its rules the class's generated ones. -/
theorem GenRecRun.out_at (R : GenRecRun (.verified lim) fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {c : Nat} (hc : c < out.length) :
    ∃ (rc : RecShape) (cls : Nat) (gty : Expr) (rhss : List Expr),
      p.recs[c]? = some rc ∧ R.rd.recCls[c]? = some cls ∧
      R.cvGs[c]? = some { rc.cvR with type := gty } ∧
      out[c]? = some ({ rc.cvR with type := gty }, R.g.cls.getD cls default, rhss) ∧
      classGenRecTy R.g cls = some gty ∧
      rc.rP = R.g.nP + R.g.slots.length ∧ rc.mI = rc.rP + (R.g.cls.getD cls default).nIdx ∧
      classConstOk (pureOps (.verified lim)) (mkFEnv envC) { rc.cvR with type := gty } = .ok () ∧
      classRulesOk (pureOps (.verified lim)) (mkFEnv envC) (classFeR p R.Ms R.cvGs R.rd.recCls
        (mkFEnv envC)) R.g (classRecOf R.rd.recCls R.cvGs) { rc.cvR with type := gty } cls
        (R.g.ctors.getD cls []) = .ok rhss := by
  have hco : c < p.recs.length := by rw [← R.out_length]; exact hc
  obtain ⟨-, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨-, hallO⟩ := classRecsRulesOk_run R.hrules
  obtain ⟨cls, cvG, hcls, hG, ⟨T⟩⟩ := hallG c p.recs[c] (List.getElem?_eq_getElem hco)
  obtain ⟨rhss, ho, hrules⟩ := hallO c cvG cls hG hcls
  have hok := T.hcv
  rw [T.hcvG] at hG ho hok hrules
  exact ⟨p.recs[c], cls, T.gty, rhss, List.getElem?_eq_getElem hco, hcls, hG, ho, T.hgty,
    T.hrP, T.hmI, hok, hrules⟩

/-- The stored names are the records'. -/
theorem GenRecRun.names_eq (R : GenRecRun (.verified lim) fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    out.map (·.1.name) = p.recs.map (·.cvR.name) := by
  refine List.ext_getElem? fun c => ?_
  by_cases hc : c < out.length
  · obtain ⟨rc, _, gty, rhss, hrc, -, -, ho, -⟩ := R.out_at hc
    simp [List.getElem?_map, ho, hrc]
  · have hc' : ¬ c < p.recs.length := by rw [← R.out_length]; exact hc
    rw [List.getElem?_eq_none (by simpa using hc), List.getElem?_eq_none (by simpa using hc')]

/-- **The recursors share the level parameters** `recLps p` (the records' pin). -/
theorem GenRecRun.lps_eq (R : GenRecRun (.verified lim) fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    ∀ t ∈ out, t.1.levelParams = recLps p := by
  intro t ht
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ht
  obtain ⟨rc, _, gty, rhss, hrc, -, -, ho, -⟩ := R.out_at (List.getElem?_eq_some_iff.mp hc).1
  rw [hc] at ho
  obtain rfl := Option.some.inj ho
  have hpin := targetRecPins_lpsOk R.pins
  unfold blockRecLpsOk at hpin
  have hall := List.all_eq_true.mp hpin rc (List.mem_of_getElem? hrc)
  show rc.cvR.levelParams = recLps p
  unfold recLps
  split <;> simp_all

end Run

end ConLeche
