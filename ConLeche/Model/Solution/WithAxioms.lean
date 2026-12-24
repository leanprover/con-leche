module

public import ConLeche.IsModelOfSolved
public import ConLeche.Model.GoodPart
public import ConLeche.Verify.IsModelRecords
public import ConLeche.Model.Solution.Run
public import ConLeche.Model.Solution.Good
import ConLeche.Model.Solution
import ConLeche.Model.IsModelRename
import ConLeche.Verify.AxiomRule
import ConLeche.Verify.Cached.Mates
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.IsModelSide
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Cached.PureRun
import ConLeche.Model.IndTier
import ConLeche.Model.Modular.Valid
import ConLeche.Verify.CompareInput
import ConLeche.Verify.Cached.IndWalksC
import ConLeche.Verify.Driver.RouteCtx
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Semantics.DeclWF

public section

/-!
# A challenge has a model as far as the solution's axioms allow

`isModelOfSolved_run`: the challenge is split as a plain input is (`Verify/Locality/Selection.lean`).  A
record is good if each hole it depends on is filled by a good record of the solution.  The good records
are an accepted run with the solution's good records (`Justified.restrict`), without axioms of its own,
and such a run has a model (`solvedRun_model`).
-/

namespace ConLeche.Model.Solution

open ConLeche ConLeche.Cached ConLeche.Verify ConLeche.Semantics

universe w

variable {pins : List NatOpPinSet} {J : Solution} {allow : Bool}

/-! ## The two routes of a record, at the pure checker -/

theorem justifiable_axiom {d : Declaration} {cv : ConstantVal} (h : justifiable d = some cv) :
    d = .axiomDecl cv ∧ builtinAxiomName cv.name = false ∧ computedName cv.name = false := by
  cases d with
  | axiomDecl c =>
    simp only [justifiable] at h
    split at h
    · exact nomatch h
    · next hn =>
      obtain rfl := Option.some.inj h
      simpa using hn
  | _ => exact nomatch h

/-- A justified statement passes the check of an axiom that is allowed. -/
theorem checkDecl_justifiable {d : Declaration} {cv : ConstantVal} (hj : justifiable d = some cv)
    (hb : basisNamesOk d = true) {E : Env} (hr : ConstantValRun E cv cv.type) :
    checkDecl .verified (pureOps .verified) true pins E d =
      .ok ⟨.axiomInfo cv :: E.consts, E.tables⟩ := by
  obtain ⟨h1, h2, h3⟩ := justifiable_names hj
  obtain ⟨rfl, hbi, hco⟩ := justifiable_axiom hj
  simp only [builtinAxiomName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := hbi
  obtain ⟨r1, r2, r3, r4, -, r5, r6, ⟨s, u, r7, r8⟩, r9⟩ := hr
  have hfr : (E.find? cv.name).isSome = false := by
    rw [Option.isNone_iff_eq_none.mp r1]; rfl
  have hc : checkConstantVal (pureOps .verified) E cv (allowSorry := true) = (.ok () : CheckM Unit) := by
    unfold checkConstantVal
    simp only [hfr, h1, h2, r9 (.axiomInfo cv) rfl, r2, r3, r4, r5, r6, pureOps_inferType,
      pureOps_ensureSort, r7, r8, bind, Except.bind, pure, Except.pure, Bool.false_and,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hs : stdAxiomOk E cv = false := by
    unfold stdAxiomOk; simp only [b1, b2, ↓reduceIte]
  have hd : declStoresString (.axiomDecl cv) = false := by
    simpa [declStoresString] using h3
  unfold checkDecl strGateBefore strGateAfter checkDeclKind checkOtherAxiom
  simp only [hd, hc, hs, hb, hco, b1, b2, b3, b5, b6, b7, bind, Except.bind, pure, Except.pure,
    Bool.false_and, Bool.false_eq_true, or_self, ↓reduceIte]

/-- Allowing axioms changes the check of a non-standard axiom only. -/
theorem checkDecl_standard {d : Declaration} {E E' : Env}
    (h : checkDecl .verified (pureOps .verified) true pins E d = .ok E')
    (hn : ∀ cv, d = .axiomDecl cv → standardAxioms.contains cv.name = true) :
    checkDecl .verified (pureOps .verified) false pins E d = .ok E' := by
  cases d with
  | axiomDecl cv =>
    have hs := hn cv rfl
    have key : checkDeclKind (pureOps .verified) false pins E (.axiomDecl cv) =
        checkDeclKind (pureOps .verified) true pins E (.axiomDecl cv) := by
      simp only [standardAxioms, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      unfold checkDeclKind
      by_cases h1 : cv.name = quotSoundName
      · simp only [h1, ↓reduceIte]
      by_cases h2 : cv.name = trustCompilerName
      · simp only [h2, ↓reduceIte]
      by_cases h3 : cv.name = ofReduceNatName ∨ cv.name = ofReduceBoolName
      · simp only [h3, ↓reduceIte]
      have h4 : cv.name = propextName ∨ cv.name = choiceName := by
        rcases hs with h | h | h | h | h | h
        · exact .inl h
        · exact .inr h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd (.inl h) h3
        · exact absurd (.inr h) h3
      simp only [h4, ↓reduceIte]
    rw [← h]; unfold checkDecl; rw [key]
  | _ => exact h

theorem SolvedRun.append {ds ds' : List Declaration} {E E₁ E' : Env}
    (h : SolvedRun allow pins J ds E E₁) (h' : SolvedRun allow pins J ds' E₁ E') :
    SolvedRun allow pins J (ds ++ ds') E E' := by
  induction h with
  | nil => exact h'
  | own hj hd _ ih => exact .own hj hd (ih h')
  | solved hj hb hJ hr _ ih => exact .solved hj hb hJ hr (ih h')

/-! ## The good records of a challenge -/

/-- The records `P` of a challenge, its good ones `G`, and their runs. -/
structure Split (Good : Declaration → Prop) (pins : List NatOpPinSet) (J : Solution)
    (P G : List Declaration) (E EG : Env) : Prop where
  run : PureRun true pins P Env.empty E
  runG : PureRun true pins G Env.empty EG
  solved : SolvedRun false pins J G Env.empty EG
  sub : ∀ d ∈ G, d ∈ P
  good : ∀ d ∈ P, d ∈ G ↔ Good d
  agree : Agree (GoodName pins G) EG E

section
variable {rs dsS GS : List Declaration} {ES ESG : Env} (hS : Side pins dsS GS ES ESG)
  (hJ : J.idx = mkFEnv ES)
  (once : ∀ d ∈ rs, ∀ d' ∈ rs, ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
  (hmat : ∀ n m, m ∈ J.mates.getD n #[] ↔
    ∃ block nP, Declaration.indDecl block nP ∈ rs ∧ n ∈ block.map (·.name) ∧ m ∈ block.map (·.name))
  {Good : Declaration → Prop}
  (hmention : ∀ d ∈ rs, Good d → ∀ d' ∈ rs, (∃ n ∈ d.mentions, n ∈ d'.names) → Good d')
  (hcert : ∀ d ∈ rs, ∀ n ∈ d.names, n ∈ certNames pins → Good d)
  (hfilled : ∀ d ∈ rs, Good d → ∀ cv, justifiable d = some cv →
    (ES.find? cv.name).isSome = true → GoodName pins GS cv.name)
  (hown : ∀ d ∈ rs, Good d → justifiable d = none → ∀ cv, d = .axiomDecl cv →
    standardAxioms.contains cv.name = true)
include hS hJ once hmat hmention hcert hfilled hown

/-- **One more record of the challenge.** -/
theorem Split.step {P G : List Declaration} {E EG E' : Env} {d : Declaration}
    (h : Split Good pins ⟨mkFEnv ESG, J.mates⟩ P G E EG) (hP : ∀ d ∈ P, d ∈ rs) (hD : d ∈ rs)
    (hd : checkDecl .verified (pureOps .verified) true pins E d = .ok E')
    (hjust : ∀ cv, justifiable d = some cv → basisNamesOk d = true ∧ Justified J E cv ∧
      ConstantValRun E cv cv.type) :
    ∃ G' EG', Split Good pins ⟨mkFEnv ESG, J.mates⟩ (P ++ [d]) G' E' EG' := by
  classical
  have hrun := h.run.append (.cons hd (.nil _))
  by_cases hg : Good d
  · have hm : ∀ n ∈ d.mentions, ∃ d' ∈ G ++ [d], n ∈ d'.names := fun n hn => by
      obtain ⟨d', hd', hn'⟩ := mentions_before h.run hd d (by simp) n hn
      refine ⟨d', ?_, hn'⟩
      rcases List.mem_append.mp hd' with hdP | hdd
      · exact List.mem_append_left _ ((h.good d' hdP).mpr (hmention d hD hg d' (hP d' hdP) ⟨n, hn, hn'⟩))
      · exact List.mem_append_right _ hdd
    obtain ⟨EG', hdG, hag⟩ := good_step h.run h.runG h.sub h.agree hd hm
    refine ⟨G ++ [d], EG', hrun, h.runG.append (.cons hdG (.nil _)), h.solved.append ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, hag⟩
    · cases hj : justifiable d with
      | none => exact .own hj (checkDecl_standard hdG (hown d hD hg hj)) (.nil _)
      | some cv =>
        obtain ⟨hb, hJd, hr⟩ := hjust cv hj
        obtain ⟨rfl, hbi, -⟩ := justifiable_axiom hj
        have hC : Side pins P G E EG := ⟨h.run.steps, h.agree, h.sub, fun d' hd' n hn hc =>
          (h.good d' hd').mpr (hcert d' (hP d' hd') n hn hc)⟩
        have hst : (ES.find? cv.name).isSome = true := by
          obtain ⟨cS, h1, -⟩ := hJd
          rw [hJ, mkFEnv_find?] at h1; rw [h1]; rfl
        have hty : ∀ n ∈ cv.type.readNames, GoodName pins G n := by
          intro n hn
          have hst := Driver.Compose.readNames_stored_of_resolve hr.2.2.2.2.2.2.1 n hn
          obtain ⟨d', hd', hn'⟩ := ((h.run.steps.stored_iff n).mp hst).resolve_right
            fun h => nomatch h
          exact .inl ⟨d', (h.good d' hd').mpr
            (hmention _ hD hg d' (hP d' hd') ⟨n, hn, hn'⟩), hn'⟩
        have hJG := Justified.restrict hS hC hJ once hP hmat hJd
          (hfilled _ hD hg cv hj hst) hty
        have hrG : ConstantValRun EG cv cv.type := by
          rcases (checkDeclRun_ofEnvFactsK hdG).2.1 with ⟨hq, -⟩ | ⟨-, t, -, hrt, -⟩
          · rw [hq] at hbi; exact nomatch hbi
          · obtain rfl := hrt.2.2.2.2.1; exact hrt
        have he := hdG.symm.trans (checkDecl_justifiable hj hb hrG)
        exact .solved hj hb hJG hrG (Except.ok.inj he ▸ .nil _)
    · exact List.mem_append.mpr ((List.mem_append.mp hd').imp_left (h.sub d'))
    · constructor
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact (h.good d' (h.sub d' hm)).mp hm
        · exact List.mem_singleton.mp hm ▸ hg
      · intro hg'
        rcases List.mem_append.mp hd' with hd' | hd'
        · exact List.mem_append_left _ ((h.good d' hd').mpr hg')
        · exact List.mem_append_right _ hd'
  · refine ⟨G, EG, hrun, h.runG, h.solved, fun d' hd' => List.mem_append_left _ (h.sub d' hd'),
      fun d' hd' => ?_, other_step h.run h.sub h.agree hd fun n hn hc => hg (hcert d hD n hn hc)⟩
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact h.good d' hd'
    · obtain rfl := List.mem_singleton.mp hd'
      exact ⟨fun hm => (h.good d' (h.sub d' hm)).mp hm, fun hg' => absurd hg' hg⟩

/-- The rest of a run. -/
theorem Split.steps {ds : List Declaration} {E E' : Env} (hrun : SolvedRun true pins J ds E E') :
    ∀ {P G : List Declaration} {EG : Env}, Split Good pins ⟨mkFEnv ESG, J.mates⟩ P G E EG →
      (∀ d ∈ P, d ∈ rs) → (∀ d ∈ ds, d ∈ rs) →
      ∃ G' EG', Split Good pins ⟨mkFEnv ESG, J.mates⟩ (P ++ ds) G' E' EG' := by
  have more : ∀ {P : List Declaration} {d}, (∀ d ∈ P, d ∈ rs) → d ∈ rs → ∀ d' ∈ P ++ [d], d' ∈ rs :=
    fun hP hd d' hd' => (List.mem_append.mp hd').elim (hP d') fun h => List.mem_singleton.mp h ▸ hd
  induction hrun with
  | nil => exact fun h _ _ => ⟨_, _, by simpa using h⟩
  | @own d ds E E₁ E' hj hd rest ih =>
    intro P G EG h hP hds
    obtain ⟨G', EG', h'⟩ := h.step hS hJ once hmat hmention hcert hfilled hown hP
      (hds d List.mem_cons_self) hd fun cv hc => by rw [hj] at hc; exact nomatch hc
    obtain ⟨G'', EG'', h''⟩ := ih h' (more hP (hds d List.mem_cons_self))
      fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')
    exact ⟨G'', EG'', by simpa using h''⟩
  | @solved d cv ds E E' hj hb hJd hr rest ih =>
    intro P G EG h hP hds
    obtain ⟨G', EG', h'⟩ := h.step hS hJ once hmat hmention hcert hfilled hown hP
      (hds d List.mem_cons_self) (checkDecl_justifiable hj hb hr) fun cv' hc => by
        rw [hj] at hc; obtain rfl := Option.some.inj hc; exact ⟨hb, hJd, hr⟩
    obtain ⟨G'', EG'', h''⟩ := ih h' (more hP (hds d List.mem_cons_self))
      fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')
    exact ⟨G'', EG'', by simpa using h''⟩

end

/-- A run with a solution is one of the pure checker that takes what the solution justifies as axioms. -/
theorem SolvedRun.pureRun {ds : List Declaration} {E E' : Env} (h : SolvedRun true pins J ds E E') :
    PureRun true pins ds E E' := by
  induction h with
  | nil => exact .nil _
  | own _ hd _ ih => exact .cons hd ih
  | solved hj hb _ hr _ ih => exact .cons (checkDecl_justifiable hj hb hr) ih

/-! ## The challenge's model -/

variable {V : Type w} [SetTheory V] {cfg : Config}

/-- The holes a record of the fold depends on are filled without `sorry`, and by declarations whose
axioms have non-empty types in `M`. -/
@[expose] def Filled (S C : Declaration → Prop) (M : Name → List Nat → V) (d : Declaration) : Prop :=
  ∀ h, AxiomOf C d h → h.name ≠ sorryAxName ∧ ∀ s, S s → h.name ∈ s.names → Supported S M s

/-- **An accepting run with a solution that may declare axioms carries a model of its filled records**:
their constants are stored in an environment that has one.  `modelS` is a model of the solution as far as
its axioms allow. -/
theorem solution_filled_run (V : Type w) [SetTheory V] (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true)
    {dsS rs : Array Declaration} {envS : Env} {n : Nat} {fe : FEnv}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (hrule : axiomRule cfg pins rs = .ok ())
    (run : DeclsRun cfg pins (solutionOf (some envS) rs) rs.toList
      (0, mkFEnv Env.empty) (n, fe)) :
    ∃ (modelS : Name → List Nat → V) (env : Env), Nonempty (EnvModel V env) ∧
      IsModelWithAxioms V modelS (· ∈ dsS.toList) ∧
      ∀ d ∈ rs.toList, Filled (· ∈ dsS.toList) (· ∈ rs.toList) modelS d →
        RecordsStored (· ∈ d.constants) env := by
  obtain ⟨GS, ESG, M, hR⟩ := checkDecls_goodRun V hv ha hS
  have hcertS : ∀ s ∈ dsS.toList, ∀ n ∈ s.names, n ∈ certNames pins → s ∈ GS := by
    obtain ⟨_, _, _, hruleS, -⟩ := checkDecls_run cfg hS
    exact fun s hs n hn hc => (hR.good s hs).mpr fun a h =>
      absurd h (axiomRule_sound ha hruleS hR.run.steps.declared_once hc hs hn a)
  have hSide : Side pins dsS.toList GS envS ESG := ⟨hR.run.steps, hR.agree, hR.sub, hcertS⟩
  -- the challenge's run
  have run' := DeclsRun.solvedRun hv run rfl EnvWF.empty
  rw [ha] at run'
  have hpure := run'.pureRun
  have once := hpure.steps.declared_once
  have hax : ∀ d ∈ rs.toList, ∀ n ∈ d.names, n ∈ certNames pins →
      ∀ a, ¬ AxiomOf (· ∈ rs.toList) d a := fun d hd n hn hc =>
    axiomRule_sound ha hrule once hc hd hn
  have start : Split (Filled (· ∈ dsS.toList) (· ∈ rs.toList) M) pins
      ⟨mkFEnv ESG, recordMates rs⟩ [] [] Env.empty Env.empty :=
    ⟨.nil _, .nil _, .nil _, fun _ h => h, (fun _ h => nomatch h), agree_empty pins⟩
  obtain ⟨G, EG, h⟩ := Split.steps (rs := rs.toList) (J := ⟨mkFEnv envS, recordMates rs⟩) hSide rfl once
    (fun n m => mem_recordMates)
    (fun d _ hg d' hd' hn a ha => hg a (.mention hd' hn ha))
    (fun d hd n hn hc a h => absurd h (hax d hd n hn hc a))
    (fun d hd hg cv hj hst => by
      obtain ⟨rfl, hbi, -⟩ := justifiable_axiom hj
      obtain ⟨s, hs, hn⟩ := ((hR.run.steps.stored_iff _).mp hst).resolve_right fun h => nomatch h
      refine .inl ⟨s, (hR.good s hs).mpr ((hg cv (.self ?_)).2 s hs hn), hn⟩
      refine mem_nonStdAxioms_one.mpr ⟨rfl, ?_⟩
      simp only [builtinAxiomName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi
      simp [standardAxioms, hbi])
    (fun d hd hg hj cv he => by
      subst he
      apply Classical.byContradiction
      intro hstd
      have hself : AxiomOf (· ∈ rs.toList) (.axiomDecl cv) cv :=
        .self (mem_nonStdAxioms_one.mpr ⟨rfl, by simpa using hstd⟩)
      have h1 := (hg cv hself).1
      have hco : computedName cv.name = false := by
        cases hco : computedName cv.name with
        | false => rfl
        | true =>
          refine absurd hself (hax _ hd cv.name (List.mem_singleton_self _) ?_ cv)
          have hF := CertIn.fixed (N := (· ∈ certNames pins)) (pins := pins) fun _ h => h
          refine hF _ (List.mem_append_left _ ?_)
          simp only [computedName, natOpName, Bool.or_eq_true, beq_iff_eq,
            List.contains_iff_mem] at hco
          simp only [certifiedNames, List.mem_append, List.mem_cons]
          grind
      simp only [justifiable, hco, Bool.or_false, ite_eq_left_iff, reduceCtorEq, imp_false,
        Decidable.not_not] at hj
      simp only [standardAxioms, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
        or_false] at hstd
      simp only [builtinAxiomName, Bool.or_eq_true, beq_iff_eq] at hj
      grind)
    run' start (fun _ h => nomatch h) fun _ h => h
  have hndG : NodupNames ESG := (hR.runG.chain (PushChain.refl _)).2.2.1 List.nodup_nil
  have htG : ∀ t ∈ ESG.tables, ESG.findTable? t.structName = some t ∧
      ∃ cv caps, ESG.find? t.structName = some (.indInfo cv caps) := by
    intro t ht
    have hnd := hR.runG.steps.tables List.nodup_nil fun _ h => nomatch h
    obtain ⟨d, hd, htd⟩ := (hR.runG.steps.table_entry ht).resolve_right fun h => nomatch h
    obtain ⟨cv, caps, hc, hn⟩ := declTables_former htd
    have hf : ESG.find? t.structName = some (.indInfo cv caps) :=
      hn ▸ hR.runG.steps.stored hd (mem_declConstants_allow _ hc)
    refine ⟨?_, cv, caps, hf⟩
    unfold Env.findTable?
    rw [hf]
    exact Modular.find?_of_mem_nodupKey (·.structName) hnd ht
  have hm := solvedRun_model hR.model hndG htG h.solved fun pd hpd block nP he b hb b' hb' => by
    subst he; exact recordMates_spec (h.sub _ hpd) hb hb'
  refine ⟨M, EG, hm, hR.isModelWithAxioms, fun d hd hg => ?_⟩
  have hd' : d ∈ [] ++ rs.toList := hd
  exact (h.runG.recordsStored ((h.runG.chain (PushChain.refl _)).2.2.1 List.nodup_nil)).mono
    fun c hc => ⟨c, mem_constantsOf.mpr ⟨d, (h.good d hd').mpr hg, hc⟩, StoredAs.refl c⟩

/-- A hole is read as the fold reads it. -/
theorem asHole_eq (d : Declaration) : d.asHole = sideRecord d := by
  have key : ∀ (cv : ConstantVal) (v : Expr),
      (usesSorry v && !(standardAxioms.contains cv.name || cv.name == sorryAxName)) =
        (!builtinAxiomName cv.name && Expr.mentionsAnyConstC [sorryAxName] v) := by
    intro cv v
    rw [usesSorry, ← Expr.mentionsAnyConstC_spec, Bool.and_comm]
    congr 2
    simp only [standardAxioms, builtinAxiomName, List.contains_cons, List.contains_nil, Bool.or_false]
    ac_rfl
  cases d with
  | defnDecl cv v | thmDecl cv v | opaqueDecl cv v => simp only [Declaration.asHole, sideRecord, key]
  | _ => rfl

end ConLeche.Model.Solution

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkDeclsWith)

universe w

/-- **A challenge accepted with an accepted solution, axioms allowed**: the solution has a model as far
as its axioms allow, and the challenge has one as far as the axioms behind its holes do. -/
theorem isModelOfSolved_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = true)
    (pins : List NatOpPinSet) (dsS ds : Array Declaration) {envS env : Env}
    (solution : checkDecls cfg pins dsS = .ok envS)
    (challenge : checkDeclsWith cfg pins ds (some envS) = .ok env) :
    ∃ modelS model, IsModelWithAxioms V modelS (· ∈ dsS.toList) ∧
      IsModelOfSolved V modelS model (· ∈ dsS.toList) (· ∈ ds.toList) := by
  obtain ⟨n, fe, run, hrule, -⟩ := Cached.checkDecls_run cfg challenge
  obtain ⟨modelS, E, ⟨m⟩, hS, hC⟩ := Model.Solution.solution_filled_run V hv ha solution hrule run
  refine ⟨modelS, m.M, hS, fun d hd hs c hc => ?_⟩
  have hset : (fun e => ∃ c ∈ ds.toList, c.asHole = e) = (· ∈ (Cached.sideRecords (some envS) ds).toList) := by
    funext e
    simp only [Cached.sideRecords, Array.toList_map, List.mem_map, Model.Solution.asHole_eq]
  refine isModel_of_agree m ((hC (Cached.sideRecord d) ?_ ?_).mono
    (covers_stmt (constants_sideRecord d))) (fun _ _ => rfl) c hc
  · simp only [Cached.sideRecords, Array.toList_map]
    exact List.mem_map_of_mem hd
  · intro h hh
    refine hs h ?_
    unfold HoleOf
    rw [hset, Model.Solution.asHole_eq]
    exact hh

/-- **No hole of a built-in constant's declaration**, in a challenge the checker accepts with axioms
allowed. -/
theorem checkDeclsWith_builtin {cfg : Cached.Config} (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true) {pins : List NatOpPinSet} {ds : Array Declaration} {envS env : Env}
    (h : checkDeclsWith cfg pins ds (some envS) = .ok env) {d : Declaration} (hd : d ∈ ds.toList)
    (hb : ∃ n ∈ d.names, n ∈ builtinNames) : ∀ a, ¬ HoleOf (· ∈ ds.toList) d a := by
  obtain ⟨_, _, run, hrule, -⟩ := Cached.checkDecls_run cfg h
  have run' := Model.Solution.DeclsRun.solvedRun hv run rfl Semantics.EnvWF.empty
  rw [ha] at run'
  obtain ⟨n, hn, hb⟩ := hb
  have hn' : n ∈ (Cached.sideRecord d).names := by
    cases d <;> simp only [Cached.sideRecord] <;> first | exact hn | (split <;> exact hn)
  have := Verify.axiomRule_sound ha hrule run'.pureRun.steps.declared_once
    (List.mem_flatMap.mpr ⟨n, hb, List.mem_append_left _ List.mem_cons_self⟩)
    (by simpa only [Cached.sideRecords, Array.toList_map] using List.mem_map_of_mem hd) hn'
  unfold HoleOf
  rw [show (fun e => ∃ c ∈ ds.toList, c.asHole = e) =
      (· ∈ (Cached.sideRecords (some envS) ds).toList) from funext fun e => by
    simp only [Cached.sideRecords, Array.toList_map, List.mem_map, Model.Solution.asHole_eq],
    Model.Solution.asHole_eq]
  exact this

/-- **A model of a solved challenge is one of fewer declarations**, of the solution's and the
challenge's, where none left out depends on an axiom or a hole. -/
theorem IsModelOfSolved.anti {V : Type w} [SetTheory V] {modelS model : Name → List Nat → V}
    {S S' C C' : Declaration → Prop} (h : IsModelOfSolved V modelS model S' C')
    (hC : ∀ d, C d → C' d)
    (outS : ∀ d, S' d → ¬ S d → ∀ a, ¬ AxiomOf S' d a)
    (outC : ∀ d, C' d → ¬ C d → ∀ a, ¬ HoleOf C' d a) : IsModelOfSolved V modelS model S C := by
  intro d hd hs
  refine h d (hC d hd) fun a ha => ?_
  have ha' : HoleOf C d a := AxiomOf.restrict (fun e he hne b hb => by
    obtain ⟨c, hc, rfl⟩ := he
    by_cases hc' : C c
    · exact hne ⟨c, hc', rfl⟩
    · exact outC c hc hc' b hb) ha ⟨d, hd, rfl⟩
  refine ⟨(hs a ha').1, fun s hs' hn b hb => ?_⟩
  by_cases hS' : S s
  · exact (hs a ha').2 s hS' hn b (hb.restrict outS hS')
  · exact absurd hb (outS s hs' hS' b)

end ConLeche
