module

public import ConLeche.Model.Fold
public import ConLeche.Kernel.CheckDecls
import ConLeche.IsModelWithAxioms
import ConLeche.Cached.Decls
import ConLeche.Verify.AxiomRule
public import ConLeche.Verify.Locality.Selection
import ConLeche.Verify.Cached.Scoped
import ConLeche.Model.IndTier
import ConLeche.Model.IsModelRename
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Cached.DeclsComplete
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.CheckDecls
import ConLeche.Model.Modular.Proofs
import ConLeche.Verify.IsModelRecords

public section

/-!
# A model of the declarations whose axioms can hold

A run that allows axioms accepts declarations that rest on an axiom of an empty type, and those have
no model.  The others do: this file runs over the records and keeps, beside the environment of all of
them, the environment of the **good** ones, the records all of whose axioms have a non-empty type in
the model so far (`Resting.good`).

A good record mentions constants of good records only, so its check reads the same in both environments
(`Verify.checkDecl_local`): **the good records are an accepted run of their own** (`Resting.runG`), and
the model extends along it by the step of the ordinary fold (`FoldInv.step`).  A bad record changes
neither.  Which records are good does not change later, as a value once chosen is kept.

The checker computes with constants a record does not mention.  They rest on no axiom (`RuledRun.rule`,
which `Cached.axiomRule` asks), so they are good wherever they are stored.
-/

namespace ConLeche.Model

variable {lim : Nat}

open ConLeche ConLeche.SetTheory ConLeche.Cached ConLeche.Verify ConLeche.Semantics ConLeche.SetModel ConLeche.Sem

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet}

/-- Every non-standard axiom `d` depends on has a non-empty type in `M`. -/
@[expose] def Supported (D : Declaration → Prop) (M : Name → List Nat → V) (d : Declaration) : Prop :=
  ∀ a, AxiomOf D d a → Satisfiable M a

/-- **The state after the records `P`** of the declarations `D`: their environment `E`, the good ones
`G`, the environment `EG` of these, and a model `M` of it. -/
structure Resting (lim : Nat) (D : Declaration → Prop) (pins : List NatOpPinSet) (P G : List Declaration)
    (E EG : Env) (M : Name → List Nat → V) : Prop where
  run : PureRun lim true pins P Env.empty E
  runG : PureRun lim true pins G Env.empty EG
  model : FoldInv V EG M
  sub : ∀ d ∈ G, d ∈ P
  good : ∀ d ∈ P, d ∈ G ↔ Supported D M d
  agree : Agree (GoodName pins G) EG E

section
variable {D : Declaration → Prop} {P G : List Declaration} {E EG : Env}
  {M : Name → List Nat → V}

theorem Resting.closed (h : Resting lim D pins P G E EG M) :
    ∀ d ∈ P, ∀ n ∈ d.mentions, ∃ d' ∈ P, n ∈ d'.names := fun d hd n hn =>
  ((h.run.steps.stored_iff n).mp (h.run.steps.mentions_declared EnvWF.empty Scoped.empty d hd n hn)).resolve_right
    fun h => nomatch h

theorem Resting.envWF (h : Resting lim D pins P G E EG M) : EnvWF E := h.run.envWF EnvWF.empty

theorem Resting.envWFG (h : Resting lim D pins P G E EG M) : EnvWF EG := h.runG.envWF EnvWF.empty

/-- The type of an axiom of the records so far resolves. -/
theorem Resting.axiom_resolves (h : Resting lim D pins P G E EG M) {d : Declaration} (hd : d ∈ P)
    {a : ConstantVal} (ha : a ∈ nonStdAxioms [d]) : a.type.constsResolve E = true := by
  cases d with
  | axiomDecl cv =>
    obtain ⟨rfl, -⟩ := mem_nonStdAxioms_one.mp ha
    exact Modular.Expr.constsResolve_of_readNames fun n hn =>
      h.run.steps.mentions_declared EnvWF.empty Scoped.empty _ hd n hn
  | _ => exact nomatch ha

variable (once : ∀ d, D d → ∀ d', D d' → ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
  (hcert : ∀ d, D d → ∀ n ∈ d.names, n ∈ certNames pins → ∀ a, ¬ AxiomOf D d a)
include once hcert

/-- **One more record.** -/
theorem Resting.step (h : Resting lim D pins P G E EG M) (hP : ∀ d ∈ P, D d) {d : Declaration} (hD : D d)
    {E' : Env} (hd : checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d = .ok E') :
    ∃ G' EG' M', Resting lim (V := V) D pins (P ++ [d]) G' E' EG' M' := by
  classical
  have hrun : PureRun lim true pins (P ++ [d]) Env.empty E' := h.run.append (.cons hd (.nil _))
  have hfresh := (recordStep_of_checkDecl hd).fresh
  have hP' : ∀ d' ∈ P ++ [d], D d' := fun d' hd' => by
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact hP d' hd'
    · exact List.mem_singleton.mp hd' ▸ hD
  have closed' := mentions_before h.run hd
  by_cases hsup : Supported D M d
  · -- a good record: checked and modelled in the environment of the good ones
    obtain ⟨EG', hdG, hag'⟩ := good_step h.run h.runG h.sub h.agree hd fun n hn => by
      obtain ⟨d', hd', hn'⟩ := closed' d (by simp) n hn
      refine ⟨d', ?_, hn'⟩
      rcases List.mem_append.mp hd' with hdP | hdd
      · exact List.mem_append_left _ ((h.good d' hdP).mpr fun a ha =>
          hsup a (.mention (hP d' hdP) ⟨n, hn, hn'⟩ ha))
      · exact List.mem_append_right _ hdd
    obtain ⟨M₁, hag₁, hM₁⟩ := h.model.step indTier hdG fun _ a ha => hsup a (.self ha)
    let M' : Name → List Nat → V := fun n => if n ∈ d.names then M₁ n else M n
    have hEM : AgreeOn E M M' := fun n hn => by
      have : n ∉ d.names := fun h => by rw [hfresh n h] at hn; exact nomatch hn
      simp only [M', this, ↓reduceIte]
    have hE'M : AgreeOn EG' M₁ M' := fun n hn => by
      by_cases hnd : n ∈ d.names
      · simp only [M', hnd, ↓reduceIte]
      · simp only [M', hnd, ↓reduceIte]
        refine (hag₁ n ?_).symm
        have := ((Steps.one (recordStep_of_checkDecl hdG)).stored_iff n).mp hn
        simpa [hnd] using this
    have hself : ∀ a ∈ nonStdAxioms [d], a.type.constsResolve E = true := fun a ha =>
      nonStdAxiom_resolves (ConLeche.Semantics.checkDeclRun_ofEnvFactsK hd).2.1 ha
    have hsat : ∀ d' ∈ P ++ [d], ∀ a, AxiomOf D d' a → (Satisfiable M a ↔ Satisfiable M' a) := by
      intro d' hd' a ha
      obtain ⟨d'', hd'', ha''⟩ := axiomOf_inside once hP' closed' ha hd'
      refine satisfiable_congr hEM ?_
      rcases List.mem_append.mp hd'' with hd'' | hd''
      · exact h.axiom_resolves hd'' ha''
      · exact hself a (List.mem_singleton.mp hd'' ▸ ha'')
    have hsupp : ∀ d' ∈ P ++ [d], (Supported D M d' ↔ Supported D M' d') := fun d' hd' =>
      forall₂_congr fun a ha => hsat d' hd' a ha
    refine ⟨G ++ [d], EG', M', hrun, h.runG.append (.cons hdG (.nil _)), hM₁.agree hE'M,
      fun d' hd' => ?_, fun d' hd' => ?_, hag'⟩
    · exact List.mem_append.mpr ((List.mem_append.mp hd').imp_left (h.sub d'))
    · rw [← hsupp d' hd']
      constructor
      · intro hg
        rcases List.mem_append.mp hg with hg | hg
        · exact (h.good d' (h.sub d' hg)).mp hg
        · exact List.mem_singleton.mp hg ▸ hsup
      · intro hs
        rcases List.mem_append.mp hd' with hd' | hd'
        · exact List.mem_append_left _ ((h.good d' hd').mpr hs)
        · exact List.mem_append_right _ hd'
  · -- a bad one: nothing changes
    refine ⟨G, EG, M, hrun, h.runG, h.model, fun d' hd' => List.mem_append_left _ (h.sub d' hd'),
      fun d' hd' => ?_, ?_⟩
    · rcases List.mem_append.mp hd' with hd' | hd'
      · exact h.good d' hd'
      · obtain rfl := List.mem_singleton.mp hd'
        exact ⟨fun hg => (h.good d' (h.sub d' hg)).mp hg, fun hs => absurd hs hsup⟩
    · exact other_step h.run h.sub h.agree hd fun n hn hc =>
        hsup fun a ha => absurd ha (hcert d hD n hn hc a)

/-- The rest of a run. -/
theorem Resting.steps {ds : List Declaration} {E' : Env} (hrun : PureRun lim true pins ds E E') :
    ∀ {P G : List Declaration} {EG : Env} {M : Name → List Nat → V},
      Resting lim D pins P G E EG M → (∀ d ∈ P, D d) → (∀ d ∈ ds, D d) →
      ∃ G' EG' M', Resting lim (V := V) D pins (P ++ ds) G' E' EG' M' := by
  induction hrun with
  | nil => exact fun h _ _ => ⟨_, _, _, by simpa using h⟩
  | @cons d ds E E₁ E' hd rest ih =>
    intro P G EG M h hP hds
    obtain ⟨G', EG', M', h'⟩ := h.step once hcert hP (hds d List.mem_cons_self) hd
    obtain ⟨G'', EG'', M'', h''⟩ := ih h' (fun d' hd' => by
      rcases List.mem_append.mp hd' with hd' | hd'
      · exact hP d' hd'
      · exact List.mem_singleton.mp hd' ▸ hds d List.mem_cons_self)
      fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')
    exact ⟨G'', EG'', M'', by simpa using h''⟩

end

/-- The state before the first record. -/
theorem Resting.start (D : Declaration → Prop) (pins : List NatOpPinSet) :
    Resting lim (V := V) D pins [] [] Env.empty Env.empty baseM where
  run := .nil _
  runG := .nil _
  model := .empty
  sub := fun _ h => nomatch h
  good := fun _ h => nomatch h
  agree := agree_empty pins

/-- **An accepted run has a model of every declaration whose axioms have non-empty types in it**,
where the names of the records are declared once and nothing the checker computes with rests on an
axiom. -/
theorem pureRun_withAxioms {ds : List Declaration} {E : Env}
    (hrun : PureRun lim true pins ds Env.empty E)
    (once : ∀ d ∈ ds, ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
    (hcert : ∀ d ∈ ds, ∀ n ∈ d.names, n ∈ certNames pins → ∀ a, ¬ AxiomOf (· ∈ ds) d a) :
    ∃ G EG M, Resting lim (V := V) (· ∈ ds) pins ds G E EG M := by
  obtain ⟨G, EG, M, h⟩ := Resting.steps once hcert hrun (Resting.start (V := V) (· ∈ ds) pins)
    (fun _ h => nomatch h) fun _ h => h
  exact ⟨G, EG, M, by simpa using h⟩

/-- The names of a record's constants are those it declares. -/
theorem constants_names {ds : List Declaration} {E₀ E : Env} (h : PureRun lim true pins ds E₀ E) :
    ∀ d ∈ ds, ∀ c ∈ d.constants, c.name ∈ d.names := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    intro d' hd' c hc
    rcases List.mem_cons.mp hd' with rfl | hd'
    · obtain ⟨ci, hci, hst⟩ := records_stored
        (fun block nP h => by subst h; exact checkDecl_blockRead hd) c hc
      have hm : ci ∈ declConstants d' true := mem_declConstants_allow _ hci
      exact (declConstants_names hd _).mp
        (List.mem_map.mpr ⟨ci, hm, congrArg ConstantVal.name hst.1⟩)
    · exact ih d' hd' c hc

/-- **An accepted run of the records `ds`, axioms allowed**, in which nothing the checker computes with
rests on an axiom. -/
structure RuledRun (lim : Nat) (pins : List NatOpPinSet) (ds : List Declaration) (E : Env) : Prop where
  run : PureRun lim true pins ds Env.empty E
  rule : ∀ d ∈ ds, ∀ n ∈ d.names, n ∈ certNames pins → ∀ a, ¬ AxiomOf (· ∈ ds) d a

/-- The specification's accept is one. -/
theorem RuledRun.of_checkDeclsPure {cfg : CheckConfig} (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true) {ds : List Declaration} {env : Env}
    (h : checkDeclsPure cfg pins ds = .ok env) : RuledRun cfg.maxNatSize pins ds env := by
  obtain ⟨run, hrule⟩ := (checkDeclsPure_ok hv).mp h
  rw [ha] at run
  exact ⟨run, fun d hd n hn hc => axiomBehind_sound (hrule ha) (fun _ h => h)
    (fun d hd d' hd' n h h' => .inr (run.steps.declared_once d hd d' hd' n h h')) hc hd hn⟩

/-- The checker's accept is one. -/
theorem RuledRun.of_checkDecls {cfg : Config} (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true) {ds : Array Declaration} {env : Env}
    (h : checkDecls cfg pins ds = .ok env) : RuledRun cfg.maxNatSize pins ds.toList env :=
  .of_checkDeclsPure hv ha ((checkDecls_iff hv).mp h)

/-- **It holds an accepted run of its good records**, those all of whose axioms have non-empty types
in its model. -/
theorem RuledRun.goodRun (V : Type w) [SetTheory V] {ds : List Declaration} {E : Env}
    (h : RuledRun lim pins ds E) :
    ∃ G EG M, Resting lim (V := V) (· ∈ ds) pins ds G E EG M :=
  pureRun_withAxioms (V := V) h.run h.run.steps.declared_once h.rule

/-- **Nothing a built-in constant's declaration depends on in it is a non-standard axiom.** -/
theorem RuledRun.builtin {ds : List Declaration} {E : Env} (h : RuledRun lim pins ds E)
    {d : Declaration} (hd : d ∈ ds) (hb : ∃ n ∈ d.names, n ∈ builtinNames) :
    ∀ a, ¬ AxiomOf (· ∈ ds) d a :=
  have ⟨n, hn, hb⟩ := hb
  h.rule d hd n hn (List.mem_flatMap.mpr ⟨n, hb, List.mem_append_left _ List.mem_cons_self⟩)

/-- **The state after a run holds a model as far as the axioms allow.** -/
theorem Resting.isModelWithAxioms {ds G : List Declaration} {E EG : Env} {M : Name → List Nat → V}
    (h : Resting lim (· ∈ ds) pins ds G E EG M) : IsModelWithAxioms V M (· ∈ ds) := by
  intro d hd hs c hc
  obtain ⟨-, m, -, -, hag⟩ := h.model
  exact isModel_of_agree m
    (h.runG.recordsStored ((h.runG.chain (PushChain.refl _)).2.2.1 List.nodup_nil)) hag c
    (mem_constantsOf.mpr ⟨d, (h.good d hd).mpr hs, hc⟩)

end ConLeche.Model
