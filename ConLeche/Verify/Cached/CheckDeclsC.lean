module

public import ConLeche.Verify.Cached.PureRun
public import ConLeche.Kernel.CheckDecls
import ConLeche.Verify.CheckDecls
import ConLeche.Verify.Cached.AxiomRuleC
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.CheckerF

/-!
# The binary's check and the specification's

`checkDeclsWith_pure`: what the binary's check accepts, the specification accepts.  It has three
parts: the declarations checked are the same (`sideRecordsC_toList`), the run over them is one of the
specification (`DeclsRun.checkRun`), and the axioms' check has the same answer (`axiomRule_iff`).

`checkDeclsWith_iff_of`: the two accept the same files with the same environments, from the converse
for one declaration's own check and for a statement's type (`DeclAnswers`).
-/

public section

namespace ConLeche.Cached

open ConLeche.Semantics

variable {pins : List NatOpPinSet}

/-- **What the binary's check accepts, the specification accepts**, with the same environment and with
a solution or none.  Everything the theorems say of an accept is said of the specification's. -/
theorem checkDeclsWith_pure {cfg : Config} (hv : cfg.mode = .verified) {ds : Array Declaration}
    {justify : Option Env} {env : Env} (h : checkDeclsWith cfg pins ds justify = .ok env) :
    checkDeclsPureWith cfg.toCheckConfig pins ds.toList justify = .ok env := by
  obtain ⟨n, fe, r, hrule, rfl⟩ := checkDecls_run cfg h
  rw [checkDeclsPureWith_ok, ← sideRecordsC_toList]
  exact ⟨(r.checkRun hv (solutionOfC_ofOption _ _) rfl EnvWF.empty).1, axiomRule_iff.mp hrule⟩

/-- `checkDeclsWith_pure`, without a solution. -/
theorem checkDecls_pure {cfg : Config} (hv : cfg.mode = .verified) {ds : Array Declaration}
    {env : Env} (h : checkDecls cfg pins ds = .ok env) :
    checkDeclsPure cfg.toCheckConfig pins ds.toList = .ok env :=
  checkDeclsWith_pure hv h

/-- `checkDeclsWith_pure`, of the comparison. -/
theorem checkChallenge_pure {cfg : Config} (hv : cfg.mode = .verified) {dsS ds : Array Declaration}
    {env : Env} (h : checkChallenge cfg pins dsS ds = .ok env) :
    checkChallengePure cfg.toCheckConfig pins dsS.toList ds.toList = .ok env :=
  checkDeclsWith_pure hv h

/-! ## The converse -/

/-- **The cached checks of one declaration, and of one statement's type, accept what the
specification's do**, from a declaration's fresh state. -/
structure DeclAnswers (cfg : Config) (pins : List NatOpPinSet) : Prop where
  decl : ∀ {allow : Bool} {E E₁ : Env} {d : Declaration}, EnvWF E →
    checkDecl (.verified cfg.maxNatSize) (pureOps (.verified cfg.maxNatSize)) allow pins E d = .ok E₁ →
    ∃ s', checkDeclStepC .verified allow pins (mkFEnv E) d (.init cfg) = .ok (mkFEnv E₁, s')
  const : ∀ {E : Env} {cv : ConstantVal}, EnvWF E →
    checkConstantVal (pureOps (.verified cfg.maxNatSize)) E cv = .ok () →
    ∃ s', checkConstantValC .verified (mkFEnv E) cv false false false (CState.init cfg).flushed =
      .ok ((), s')

/-- One record that the specification accepts, the cached check accepts, with a solution or none. -/
theorem checkRecordC_ok {cfg : Config} (hv : cfg.mode = .verified) (hA : DeclAnswers cfg pins)
    {J : Option SolutionC} {S : Option Solution} (hJ : SolutionC.OfOption J S) {E E₁ : Env}
    (hw : EnvWF E) {d : Declaration} (h : checkRecord cfg.toCheckConfig pins S E d = .ok E₁) :
    ∃ s', checkRecordC .verified (cfg.installs J) pins J (mkFEnv E) d (.init cfg)
      = .ok (mkFEnv E₁, s') := by
  have hi : cfg.installs J = cfg.installs S := by
    cases J <;> cases S <;> first | rfl | exact hJ.elim
  rcases checkRecord_run (cfg := cfg.toCheckConfig) hv h with ⟨hd, h0⟩ | ⟨S', cv, rfl, hj, hjust, hb, hcv, rfl⟩
  · have hown : checkRecordC .verified (cfg.installs J) pins J (mkFEnv E) d
        = checkDeclStepC .verified (cfg.installs J) pins (mkFEnv E) d := by
      cases J with
      | none => rfl
      | some J =>
        cases S with
        | none => exact hJ.elim
        | some S => exact checkRecordC_own .verified (some J) _ (h0.resolve_left fun h => nomatch h)
    rw [hown, hi]
    exact hA.decl hw hd
  · cases J with
    | none => exact hJ.elim
    | some J =>
      obtain ⟨s', hs'⟩ := hA.const hw hcv
      have hwhy := (justifyWhy_iff hJ (funext (mkFEnv_find? E)) (funext (mkFEnv_findTable? E))).mpr hjust
      refine ⟨s', ?_⟩
      unfold checkRecordC
      simp only [hj, hwhy, hb, ↓reduceIte, bind, StateT.bind, flushC_run, Except.bind, pure,
        StateT.pure, Except.pure, hs', push_mkFEnv]

/-- **A run of the specification is a run of the cached fold.** -/
theorem DeclsRun.of_checkRun {cfg : Config} (hv : cfg.mode = .verified) (hA : DeclAnswers cfg pins)
    {J : Option SolutionC} {S : Option Solution} (hJ : SolutionC.OfOption J S)
    {ds : List Declaration} {E E' : Env} (h : CheckRun cfg.toCheckConfig pins S ds E E') (hw : EnvWF E)
    (n : Nat) : DeclsRun cfg pins J ds (n, mkFEnv E) (n + ds.length, mkFEnv E') := by
  induction h generalizing n with
  | nil => exact .nil _
  | @cons d ds E E₁ E' hd _ ih =>
    obtain ⟨s', hs'⟩ := checkRecordC_ok hv hA hJ hw hd
    have hstep : declStep cfg pins J (n, mkFEnv E) d = .ok (n + 1, mkFEnv E₁) := by
      unfold declStep
      rw [hv]
      simp only [hs']
    refine .cons hstep ?_
    have := ih (checkRecord_envWF (cfg := cfg.toCheckConfig) hv hw hd) (n + 1)
    rwa [show n + 1 + ds.length = n + (d :: ds).length by simp only [List.length_cons]; omega] at this

/-- **The binary's check accepts exactly what the specification accepts**, with the same environment and
with a solution or none, given `DeclAnswers`. -/
theorem checkDeclsWith_iff_of {cfg : Config} (hv : cfg.mode = .verified) (hA : DeclAnswers cfg pins)
    {ds : Array Declaration} {justify : Option Env} {env : Env} :
    checkDeclsWith cfg pins ds justify = .ok env ↔
      checkDeclsPureWith cfg.toCheckConfig pins ds.toList justify = .ok env := by
  refine ⟨checkDeclsWith_pure hv, fun h => ?_⟩
  rw [checkDeclsPureWith_ok, ← sideRecordsC_toList] at h
  have := checkDecls_of_run cfg
    (DeclsRun.of_checkRun hv hA (solutionOfC_ofOption _ _) h.1 EnvWF.empty 0) (axiomRule_iff.mpr h.2)
  rwa [mkFEnv_env] at this

end ConLeche.Cached
