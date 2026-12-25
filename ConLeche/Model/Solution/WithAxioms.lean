module

public import ConLeche.IsModelOfSolved
public import ConLeche.Model.GoodPart
public import ConLeche.Verify.IsModelRecords
public import ConLeche.Model.Solution.Run
public import ConLeche.Model.Solution.Good
import ConLeche.Model.Solution
import ConLeche.Model.IsModelRename
import ConLeche.Verify.AxiomRule
import ConLeche.Verify.Cached.AxiomRuleC
import ConLeche.Kernel.CheckDecls
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.IsModelSide
import ConLeche.Verify.Cached.DeclsComplete
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.CheckDecls
import ConLeche.Model.Modular.Valid
import ConLeche.Verify.CompareInput
import ConLeche.Verify.Driver.RouteCtx
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Semantics.DeclWF

public section

/-!
# A challenge has a model as far as the solution's axioms allow

`isModelOfSolved_run`: the challenge is split as a plain input is (`Verify/Locality/Selection.lean`).  A
record is good if each hole it depends on is filled by a good record of the solution.  The good records
are an accepted run with the solution's good records (`restrict_justified`), without axioms of its own,
and such a run has a model (`solvedRun_model`).
-/

namespace ConLeche.Model.Solution

variable {lim : Nat}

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
    (hb : basisNamesOk d = true) {E : Env} (hr : ConstantValRun lim E cv cv.type) :
    checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d =
      .ok ⟨.axiomInfo cv :: E.consts, E.tables⟩ := by
  obtain ⟨h1, h2, h3⟩ := justifiable_names hj
  obtain ⟨rfl, hbi, hco⟩ := justifiable_axiom hj
  simp only [builtinAxiomName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := hbi
  obtain ⟨r1, r2, r3, r4, -, r5, r6, ⟨s, u, r7, r8⟩, r9⟩ := hr
  have hfr : (E.find? cv.name).isSome = false := by
    rw [Option.isNone_iff_eq_none.mp r1]; rfl
  have hc : checkConstantVal (pureOps (.verified lim)) E cv (allowSorry := true) = (.ok () : CheckM Unit) := by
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
theorem checkDecl_standard {d : Declaration} {E : Env}
    (hn : ∀ cv, d = .axiomDecl cv → standardAxioms.contains cv.name = true) :
    checkDecl (.verified lim) (pureOps (.verified lim)) false pins E d =
      checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d := by
  cases d with
  | axiomDecl cv =>
    have hs := hn cv rfl
    have key : checkDeclKind (pureOps (.verified lim)) false pins E (.axiomDecl cv) =
        checkDeclKind (pureOps (.verified lim)) true pins E (.axiomDecl cv) := by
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
    unfold checkDecl; rw [key]
  | _ => rfl

/-- An axiom accepted without that permission is a standard one, or `sorryAx`. -/
theorem standard_of_check {cv : ConstantVal} {E E' : Env}
    (h : checkDecl (.verified lim) (pureOps (.verified lim)) false pins E (.axiomDecl cv) = .ok E')
    (hs : cv.name ≠ sorryAxName) : standardAxioms.contains cv.name = true := by
  simp only [standardAxioms, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  rcases (checkDeclRun_ofEnvFactsK h).2.1 with ⟨hq, -⟩ | ⟨-, t, -, -, h | h | h | h⟩
  · simp [hq]
  · have h := h.1
    unfold stdAxiomOk at h
    split at h
    · next he => exact .inl he
    · split at h
      · next he => exact .inr (.inl he)
      · exact nomatch h
  · simp [show cv.name = _ from h.1]
  · rcases h.1 with h | h <;> simp [show cv.name = _ from h]
  · rcases h.2.2.2.2.2 with h | h
    · exact absurd h.2.1 hs
    · exact nomatch h.1

/-- The records of a challenge that store something: all but `sorryAx`'s declaration. -/
abbrev stores (d : Declaration) : Bool := !declaresSorry d

/-- **A challenge's run, `sorryAx`'s declaration left out**, is one that allows axioms: that declaration
stores nothing, and every other axiom of the challenge is a standard one or justified. -/
theorem SolvedRun.withoutSorry {ds : List Declaration} {E E' : Env}
    (h : SolvedRun lim false pins J ds E E') : SolvedRun lim true pins J (ds.filter stores) E E' := by
  induction h with
  | nil => exact .nil _
  | @own d ds E E₁ E' hj hd _ ih =>
    cases hs : declaresSorry d with
    | true =>
      rw [List.filter_cons_of_neg (by simp [stores, hs])]
      have he : E₁ = E := by
        cases d with
        | axiomDecl cv =>
          have hn : cv.name = sorryAxName := by simpa [declaresSorry] using hs
          have := checkDecl_pushes hd
          rw [show declConstants (.axiomDecl cv) false = [] by
            simp [declConstants, hn, show sorryAxName ≠ quotSoundName by decide]] at this
          exact this
        | _ => exact nomatch hs
      exact he ▸ ih
    | false =>
      rw [List.filter_cons_of_pos (by simp [stores, hs])]
      refine .own hj ?_ ih
      rw [← checkDecl_standard]
      · exact hd
      · rintro cv rfl
        exact standard_of_check hd (by simpa [declaresSorry] using hs)
  | @solved d cv ds E E' hj hb hJ hr _ ih =>
    obtain ⟨rfl, hbi, -⟩ := justifiable_axiom hj
    have hs : declaresSorry (.axiomDecl cv) = false := by
      simp only [builtinAxiomName, Bool.or_eq_false_iff] at hbi
      exact hbi.1.1.1.2
    rw [List.filter_cons_of_pos (by simp [stores, hs])]
    exact .solved hj hb hJ hr ih

theorem SolvedRun.append {ds ds' : List Declaration} {E E₁ E' : Env}
    (h : SolvedRun lim allow pins J ds E E₁) (h' : SolvedRun lim allow pins J ds' E₁ E') :
    SolvedRun lim allow pins J (ds ++ ds') E E' := by
  induction h with
  | nil => exact h'
  | own hj hd _ ih => exact .own hj hd (ih h')
  | solved hj hb hJ hr _ ih => exact .solved hj hb hJ hr (ih h')

/-! ## The good records of a challenge -/

/-- The records `P` of a challenge, its good ones `G`, and their runs. -/
structure Split (lim : Nat) (Good : Declaration → Prop) (pins : List NatOpPinSet) (J : Solution)
    (P G : List Declaration) (E EG : Env) : Prop where
  run : PureRun lim true pins P Env.empty E
  runG : PureRun lim true pins G Env.empty EG
  solved : SolvedRun lim false pins J G Env.empty EG
  sub : ∀ d ∈ G, d ∈ P
  good : ∀ d ∈ P, d ∈ G ↔ Good d
  agree : Agree (GoodName pins G) EG E

section
variable {rs dsS GS : List Declaration} {ES ESG : Env} (hS : Side pins dsS GS ES ESG)
  (hJ : J.env = ES)
  (once : ∀ d ∈ rs, ∀ d' ∈ rs, ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
  (hmat : ∀ n m, m ∈ J.mates n ↔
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
    (h : Split lim Good pins ⟨ESG, J.input⟩ P G E EG) (hP : ∀ d ∈ P, d ∈ rs) (hD : d ∈ rs)
    (hd : checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d = .ok E')
    (hjust : ∀ cv, justifiable d = some cv → basisNamesOk d = true ∧ J.Justified E cv ∧
      ConstantValRun lim E cv cv.type) :
    ∃ G' EG', Split lim Good pins ⟨ESG, J.input⟩ (P ++ [d]) G' E' EG' := by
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
      | none => exact .own hj ((checkDecl_standard (hown d hD hg hj)).trans hdG) (.nil _)
      | some cv =>
        obtain ⟨hb, hJd, hr⟩ := hjust cv hj
        obtain ⟨rfl, hbi, -⟩ := justifiable_axiom hj
        have hC : Side pins P G E EG := ⟨h.run.steps, h.agree, h.sub, fun d' hd' n hn hc =>
          (h.good d' hd').mpr (hcert d' (hP d' hd') n hn hc)⟩
        have hst : (ES.find? cv.name).isSome = true := by
          obtain ⟨cS, h1, -⟩ := hJd
          rw [hJ] at h1; rw [h1]; rfl
        have hty : ∀ n ∈ cv.type.readNames, GoodName pins G n := by
          intro n hn
          have hst := Driver.Compose.readNames_stored_of_resolve hr.2.2.2.2.2.2.1 n hn
          obtain ⟨d', hd', hn'⟩ := ((h.run.steps.stored_iff n).mp hst).resolve_right
            fun h => nomatch h
          exact .inl ⟨d', (h.good d' hd').mpr
            (hmention _ hD hg d' (hP d' hd') ⟨n, hn, hn'⟩), hn'⟩
        have hJG := restrict_justified hS hC hJ once hP hmat hJd
          (hfilled _ hD hg cv hj hst) hty
        have hrG : ConstantValRun lim EG cv cv.type := by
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
theorem Split.steps {ds : List Declaration} {E E' : Env} (hrun : SolvedRun lim true pins J ds E E') :
    ∀ {P G : List Declaration} {EG : Env}, Split lim Good pins ⟨ESG, J.input⟩ P G E EG →
      (∀ d ∈ P, d ∈ rs) → (∀ d ∈ ds, d ∈ rs) →
      ∃ G' EG', Split lim Good pins ⟨ESG, J.input⟩ (P ++ ds) G' E' EG' := by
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
theorem SolvedRun.pureRun {ds : List Declaration} {E E' : Env} (h : SolvedRun lim true pins J ds E E') :
    PureRun lim true pins ds E E' := by
  induction h with
  | nil => exact .nil _
  | own _ hd _ ih => exact .cons hd ih
  | solved hj hb _ hr _ ih => exact .cons (checkDecl_justifiable hj hb hr) ih

/-- Every record of such a run passed the reserved names' check. -/
theorem SolvedRun.basisNamesOk {ds : List Declaration} {E E' : Env}
    (h : SolvedRun lim allow pins J ds E E') : ∀ d ∈ ds, ConLeche.basisNamesOk d = true := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | own _ hd _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨(PureRun.cons hd (.nil _)).basisNamesOk _ List.mem_cons_self, ih⟩
  | solved _ hb _ _ _ ih => exact List.forall_mem_cons.mpr ⟨hb, ih⟩

/-! ## The challenge's model -/

variable {V : Type w} [SetTheory V] {cfg : Config}

/-- The holes a record of the fold depends on are filled by declarations whose axioms have non-empty
types in `M`. -/
@[expose] def Filled (S C : Declaration → Prop) (M : Name → List Nat → V) (d : Declaration) : Prop :=
  ∀ h, AxiomOf C d h → ∀ s, S s → h.name ∈ s.names → Supported S M s

/-- **No record of a challenge's accepted run mentions `sorryAx`**: none stores it. -/
theorem SolvedRun.no_sorry {ds : List Declaration} {E : Env}
    (h : SolvedRun lim true pins J (ds.filter stores) Env.empty E) :
    ∀ d ∈ ds.filter stores, sorryAxName ∉ d.mentions := by
  intro d hd hm
  have hs := h.pureRun.steps
  obtain ⟨d', hd', hn⟩ := ((hs.stored_iff _).mp
    (hs.mentions_declared EnvWF.empty Scoped.empty d hd _ hm)).resolve_right fun h => nomatch h
  have key : ∀ {ds : List Declaration} {E E' : Env}, PureRun lim true pins ds E E' → ∀ d ∈ ds,
      sorryAxName ∈ d.names → ∃ cv, d = .axiomDecl cv := by
    intro ds E E' h
    induction h with
    | nil => exact fun _ h => nomatch h
    | cons hd _ ih =>
      intro d hd' hn
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact checkDecl_sorry_axiom hd hn
      · exact ih d hd' hn
  obtain ⟨cv, rfl⟩ := key h.pureRun d' hd' hn
  have := (List.mem_filter.mp hd').2
  simp [stores, declaresSorry, (List.mem_singleton.mp hn).symm] at this

/-- **What the axioms' check says of a challenge's stored records.** -/
theorem rule_stores {rs : List Declaration} (hrule : axiomBehind pins rs = none)
    (once : ∀ d ∈ rs.filter stores, ∀ d' ∈ rs.filter stores, ∀ n,
      n ∈ d.names → n ∈ d'.names → d = d') :
    ∀ d ∈ rs.filter stores, ∀ n ∈ d.names, n ∈ certNames pins →
      ∀ a, ¬ AxiomOf (· ∈ rs.filter stores) d a := fun d hd n hn hc =>
  axiomBehind_sound hrule (fun _ h => (List.mem_filter.mp h).1) (fun d hd d' hd' n h h' => by
    cases hs : declaresSorry d' with
    | true =>
      left
      cases d' with
      | axiomDecl cv => simpa [declaresSorry, nonStdAxiom, nonStdAxiomName] using .inr (by simpa [declaresSorry] using hs)
      | _ => exact nomatch hs
    | false => exact .inr (once d hd d' (List.mem_filter.mpr ⟨hd', by simp [stores, hs]⟩) n h h'))
    hc hd hn

/-- **A challenge's accepted run with the solution of environment `envS`**, in which nothing the checker computes with
rests on an axiom, or on a hole. -/
structure RuledChallenge (lim : Nat) (pins : List NatOpPinSet) (envS : Env) (rs : List Declaration)
    (E : Env) : Prop where
  run : SolvedRun lim false pins ⟨envS, rs⟩ rs Env.empty E
  rule : ∀ d ∈ rs.filter stores, ∀ n ∈ d.names, n ∈ certNames pins →
    ∀ a, ¬ AxiomOf (· ∈ rs.filter stores) d a

/-- An accepting run of the specification is one. -/
theorem RuledChallenge.of_checkRun {cfg : CheckConfig} (hv : cfg.mode = .verified)
    {rs : List Declaration} {E : Env} (hrule : axiomBehind pins rs = none)
    (run : CheckRun cfg pins (some ⟨envS, rs⟩) rs Env.empty E) :
    RuledChallenge cfg.maxNatSize pins envS rs E :=
  have run' := run.solvedRun hv
  ⟨run', rule_stores hrule run'.withoutSorry.pureRun.steps.declared_once⟩

/-- An accepting run of the checker is one. -/
theorem RuledChallenge.of_declsRun (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = true)
    {rs : Array Declaration} {n : Nat} {fe : FEnv} (hrule : axiomRule cfg pins rs = .ok ())
    (run : DeclsRun cfg pins (solutionOfC (some envS) rs) rs.toList (0, mkFEnv Env.empty) (n, fe)) :
    RuledChallenge cfg.maxNatSize pins envS rs.toList fe.env :=
  .of_checkRun (cfg := cfg.toCheckConfig) hv (axiomRule_iff.mp hrule ha)
    (run.checkRun hv (solutionOfC_ofOption (some envS) rs) rfl EnvWF.empty).1

/-- **An accepting run with a solution that may declare axioms carries a model of its filled records**:
their constants are stored in an environment that has one.  `modelS` is a model of the solution as far as
its axioms allow (`Resting`). -/
theorem solution_filled_run (V : Type w) [SetTheory V] {dsS : List Declaration}
    {rs : List Declaration} {envS E : Env} (hS : RuledRun lim pins dsS envS)
    (hC : RuledChallenge lim pins envS rs E) :
    ∃ (GS : List Declaration) (ESG : Env) (modelS : Name → List Nat → V) (env : Env),
      Nonempty (EnvModel V env) ∧ Resting lim (· ∈ dsS) pins dsS GS envS ESG modelS ∧
      ∀ d ∈ rs.filter stores,
        Filled (· ∈ dsS) (· ∈ rs.filter stores) modelS d →
        RecordsStored (· ∈ d.constants) env := by
  obtain ⟨GS, ESG, M, hR⟩ := hS.goodRun V
  have hSide : Side pins dsS GS envS ESG := ⟨hR.run.steps, hR.agree, hR.sub, fun s hs n hn hc =>
    (hR.good s hs).mpr fun a h => absurd h (hS.rule s hs n hn hc a)⟩
  -- the challenge's run
  have run' := hC.run.withoutSorry
  have once := run'.pureRun.steps.declared_once
  have hax := hC.rule
  have start : Split lim (Filled (· ∈ dsS) (· ∈ rs.filter stores) M) pins
      ⟨ESG, rs⟩ [] [] Env.empty Env.empty :=
    ⟨.nil _, .nil _, .nil _, fun _ h => h, (fun _ h => nomatch h), agree_empty pins⟩
  obtain ⟨G, EG, h⟩ := Split.steps (rs := rs.filter stores) (J := ⟨envS, rs⟩) hSide rfl once
    (fun n m => Solution.mem_mates.trans <| by
      simp only [List.mem_filter]
      exact ⟨fun ⟨b, k, h1, h2⟩ => ⟨b, k, ⟨h1, rfl⟩, h2⟩, fun ⟨b, k, h1, h2⟩ => ⟨b, k, h1.1, h2⟩⟩)
    (fun d _ hg d' hd' hn a ha => hg a (.mention hd' hn ha))
    (fun d hd n hn hc a h => absurd h (hax d hd n hn hc a))
    (fun d hd hg cv hj hst => by
      obtain ⟨rfl, hbi, -⟩ := justifiable_axiom hj
      obtain ⟨s, hs, hn⟩ := ((hR.run.steps.stored_iff _).mp hst).resolve_right fun h => nomatch h
      refine .inl ⟨s, (hR.good s hs).mpr (hg cv (.self ?_) s hs hn), hn⟩
      refine mem_nonStdAxioms_one.mpr ⟨rfl, ?_⟩
      simp only [builtinAxiomName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi
      simp [standardAxioms, hbi])
    (fun d hd hg hj cv he => by
      subst he
      apply Classical.byContradiction
      intro hstd
      have hself : AxiomOf (· ∈ rs.filter stores) (.axiomDecl cv) cv :=
        .self (mem_nonStdAxioms_one.mpr ⟨rfl, by simpa using hstd⟩)
      have h1 : cv.name ≠ sorryAxName := by
        simpa [stores, declaresSorry] using (List.mem_filter.mp hd).2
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
  have hm := solvedRun_model hR.model hndG htG h.solved fun pd hpd =>
    (List.mem_filter.mp (h.sub _ hpd)).1
  refine ⟨GS, ESG, M, EG, hm, hR, fun d hd hg => ?_⟩
  have hd' : d ∈ [] ++ rs.filter stores := hd
  exact (h.runG.recordsStored ((h.runG.chain (PushChain.refl _)).2.2.1 List.nodup_nil)).mono
    fun c hc => ⟨c, mem_constantsOf.mpr ⟨d, (h.good d hd').mpr hg, hc⟩, StoredAs.refl c⟩

/-- A hole is read as the fold reads it. -/
theorem asHole_eq (d : Declaration) : d.asHole = sideRecord d := by
  have key : ∀ (cv : ConstantVal) (v : Expr),
      (usesSorry v && !(standardAxioms.contains cv.name || cv.name == sorryAxName)) =
        (!builtinAxiomName cv.name && Expr.mentionsAnyConst [sorryAxName] v) := by
    intro cv v
    rw [usesSorry, Bool.and_comm]
    congr 2
    simp only [standardAxioms, builtinAxiomName, List.contains_cons, List.contains_nil, Bool.or_false]
    ac_rfl
  cases d with
  | defnDecl cv v | thmDecl cv v | opaqueDecl cv v => simp only [Declaration.asHole, sideRecord, key]
  | _ => rfl

theorem names_sideRecord (d : Declaration) : (sideRecord d).names = d.names := by
  cases d <;> simp only [sideRecord] <;> first | rfl | (split <;> rfl)

/-- No hole takes `sorryAx`'s name. -/
theorem declaresSorry_sideRecord (d : Declaration) : declaresSorry (sideRecord d) = declaresSorry d := by
  have key : ∀ (cv : ConstantVal) (b : Bool), (!builtinAxiomName cv.name && b) = true →
      declaresSorry (.axiomDecl cv) = false := by
    intro cv b h
    simp only [builtinAxiomName, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_false_iff] at h
    exact h.1.1.1.1.2
  cases d <;> simp only [sideRecord] <;> first
    | rfl
    | (split
       · next h => rw [key _ _ h]; rfl
       · rfl)

end ConLeche.Model.Solution

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkDeclsWith)

universe w

/-- **A challenge accepted with an accepted solution, axioms allowed**: the solution has a model as far
as its axioms allow, and the challenge has one as far as the axioms behind its holes do.  Declarations of
built-in constants, which the preparation adds to both, may be left out (of `S` and `C`). -/
theorem isModelOfSolved_part (V : Type w) [SetTheory V] {pins : List NatOpPinSet}
    {dsS ds rs : List Declaration} {envS E : Env}
    (solution : Model.RuledRun lim pins dsS envS) (hrs : rs = ds.map sideRecord)
    (challenge : Model.Solution.RuledChallenge lim pins
      envS rs E)
    {S C : Declaration → Prop}
    (hS : ∀ d, S d → d ∈ dsS) (outS : ∀ d ∈ dsS, ¬ S d → ∃ n ∈ d.names, n ∈ builtinNames)
    (hC : ∀ d, C d → d ∈ ds) (outC : ∀ d ∈ ds, ¬ C d → ∃ n ∈ d.names, n ∈ builtinNames) :
    ∃ modelS model, IsModelWithAxioms V modelS S ∧ IsModelOfSolved V modelS model S C := by
  subst hrs
  obtain ⟨_, _, modelS, E, ⟨m⟩, hR, hmC⟩ := Model.Solution.solution_filled_run V solution
    (rs := ds.map sideRecord) challenge
  have hmS := hR.isModelWithAxioms
  have freeS : ∀ d ∈ dsS, ¬ S d → ∀ a, ¬ AxiomOf (· ∈ dsS) d a := fun d hd hnd =>
    solution.builtin hd (outS d hd hnd)
  refine ⟨modelS, m.M, fun d hd hs => hmS d (hS d hd) fun a h => hs a (h.restrict freeS hd),
    fun d hd hs c hc => ?_⟩
  have hax := challenge.rule
  by_cases hsy : Cached.declaresSorry d = true
  · -- `sorryAx`'s declaration says nothing
    cases d with
    | axiomDecl cv =>
      have hn : cv.name = sorryAxName := by simpa [Cached.declaresSorry] using hsy
      rw [show (Declaration.axiomDecl cv).constants = [] by
        simp [Declaration.constants, hn, show sorryAxName ≠ quotSoundName by decide]] at hc
      exact nomatch hc
    | _ => exact nomatch hsy
  have hmem : sideRecord d ∈ (ds.map sideRecord).filter Model.Solution.stores :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (hC d hd), by
      rw [Model.Solution.stores, Model.Solution.declaresSorry_sideRecord]; simpa using hsy⟩
  refine isModel_of_agree m ((hmC (sideRecord d) hmem ?_).mono
    (covers_stmt (constants_sideRecord d))) (fun _ _ => rfl) c hc
  intro h hh s hs' hn a hsa
  -- the holes behind `d` are those the statement asks for
  have hole : ∀ e h, AxiomOf (· ∈ (ds.map sideRecord).filter Model.Solution.stores) e h →
      e ∈ (ds.map sideRecord).filter Model.Solution.stores →
      (∃ d, C d ∧ d.asHole = e) → AxiomOf (fun e => ∃ c, C c ∧ c.asHole = e) e h := by
    intro e h hh
    induction hh with
    | self h => exact fun _ _ => .self h
    | @mention e e' h he' hm hh ih =>
      intro _ _
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_filter.mp he').1
      by_cases hCd : C d'
      · have : ∃ c, C c ∧ c.asHole = sideRecord d' :=
          ⟨d', hCd, Model.Solution.asHole_eq d'⟩
        exact .mention this hm (ih he' this)
      · obtain ⟨n, hn, hb⟩ := outC d' hd' hCd
        exact absurd hh (hax _ he' n (by rw [Model.Solution.names_sideRecord]; exact hn)
          (List.mem_flatMap.mpr ⟨n, hb, List.mem_append_left _ List.mem_cons_self⟩) h)
  have hh' : HoleOf C d h := by
    unfold HoleOf
    rw [Model.Solution.asHole_eq]
    exact hole _ h hh hmem ⟨d, hd, Model.Solution.asHole_eq d⟩
  by_cases hSs : S s
  · exact hs h hh' s hSs hn a (hsa.restrict freeS hSs)
  · exact absurd hsa (freeS s hs' hSs a)

/-- **A challenge accepted with an accepted solution, axioms allowed** (`isModelOfSolved_part`, at the
checker's accepts). -/
theorem isModelOfSolved_accept (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = true)
    (pins : List NatOpPinSet) (dsS ds : Array Declaration) {envS env : Env}
    (solution : checkDecls cfg pins dsS = .ok envS)
    (challenge : checkDeclsWith cfg pins ds (some envS) = .ok env) {S C : Declaration → Prop}
    (hS : ∀ d, S d → d ∈ dsS.toList)
    (outS : ∀ d ∈ dsS.toList, ¬ S d → ∃ n ∈ d.names, n ∈ builtinNames)
    (hC : ∀ d, C d → d ∈ ds.toList)
    (outC : ∀ d ∈ ds.toList, ¬ C d → ∃ n ∈ d.names, n ∈ builtinNames) :
    ∃ modelS model, IsModelWithAxioms V modelS S ∧ IsModelOfSolved V modelS model S C := by
  obtain ⟨run, hrule⟩ := checkDeclsPureWith_ok.mp ((Cached.checkDeclsWith_iff hv).mp challenge)
  exact isModelOfSolved_part V (.of_checkDecls hv ha solution) rfl
    (.of_checkRun (cfg := cfg.toCheckConfig) hv (hrule ha) run)
    hS outS hC outC

/-- **A challenge accepted with an accepted solution, axioms allowed** (`isModelOfSolved_accept`, with
every declaration). -/
theorem isModelOfSolved_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = true)
    (pins : List NatOpPinSet) (dsS ds : Array Declaration) {envS env : Env}
    (solution : checkDecls cfg pins dsS = .ok envS)
    (challenge : checkDeclsWith cfg pins ds (some envS) = .ok env) :
    ∃ modelS model, IsModelWithAxioms V modelS (· ∈ dsS.toList) ∧
      IsModelOfSolved V modelS model (· ∈ dsS.toList) (· ∈ ds.toList) :=
  isModelOfSolved_accept V cfg hv ha pins dsS ds solution challenge (fun _ h => h)
    (fun _ h hn => absurd h hn) (fun _ h => h) (fun _ h hn => absurd h hn)

end ConLeche
