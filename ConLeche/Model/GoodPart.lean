module

public import ConLeche.Model.Fold
public import ConLeche.IsModelWithAxioms
public import ConLeche.Cached.Decls
import ConLeche.Verify.AxiomRule
import ConLeche.Verify.Driver.Copies
public import ConLeche.Verify.Locality.Reads
public import ConLeche.Verify.Cached.Scoped
public import ConLeche.Verify.Locality.Certified
import ConLeche.Model.IndTier
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Locality.Record
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.ExceptBind
import ConLeche.Model.Modular.Proofs
import ConLeche.Verify.Mentions
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Cached.StreamIndex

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

The checker computes with constants a record does not mention.  They rest on no axiom (`hcert`, which
`Cached.axiomRule` asks), so they are good wherever they are stored.
-/

namespace ConLeche.Model

open ConLeche ConLeche.SetTheory ConLeche.Cached ConLeche.Verify ConLeche.Semantics ConLeche.SetModel ConLeche.Sem

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet}

/-- Every non-standard axiom `d` depends on has a non-empty type in `M`. -/
@[expose] def Supported (D : Declaration → Prop) (M : Name → List Nat → V) (d : Declaration) : Prop :=
  ∀ a, AxiomOf D d a → Satisfiable M a

/-- The names the checks of the good records `G` read. -/
@[expose] def GoodName (pins : List NatOpPinSet) (G : List Declaration) (n : Name) : Prop :=
  (∃ d ∈ G, n ∈ d.names) ∨ n ∈ certNames pins

/-- **The state after the records `P`** of the declarations `D`: their environment `E`, the good ones
`G`, the environment `EG` of these, and a model `M` of it. -/
structure Resting (D : Declaration → Prop) (pins : List NatOpPinSet) (P G : List Declaration)
    (E EG : Env) (M : Name → List Nat → V) : Prop where
  run : PureRun true pins P Env.empty E
  runG : PureRun true pins G Env.empty EG
  model : FoldInv V EG M
  sub : ∀ d ∈ G, d ∈ P
  good : ∀ d ∈ P, d ∈ G ↔ Supported D M d
  agree : Agree (GoodName pins G) EG E

/-- A name stored after a run is one its records declare. -/
theorem stored_iff {P : List Declaration} {E₀ E : Env} (h : PureRun true pins P E₀ E) (n : Name) :
    (E.find? n).isSome = true ↔ (∃ d ∈ P, n ∈ d.names) ∨ (E₀.find? n).isSome = true := by
  induction h with
  | nil => simp
  | @cons d ds E E₁ E' hd rest ih =>
    have key : (E₁.find? n).isSome = true ↔ n ∈ d.names ∨ (E.find? n).isSome = true := by
      rw [checkDecl_pushes hd, ← declConstants_names hd n]
      unfold Env.pushDelta Env.find?
      simp only [List.find?_isSome, List.mem_append, List.mem_reverse, List.mem_map, beq_iff_eq]
      constructor
      · rintro ⟨c, hc | hc, he⟩
        · exact .inl ⟨c, hc, he⟩
        · exact .inr ⟨c, hc, he⟩
      · rintro (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
        · exact ⟨c, .inl hc, he⟩
        · exact ⟨c, .inr hc, he⟩
    rw [ih, key]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

/-- The names a record declares are new at its step. -/
theorem names_fresh {E E' : Env} {d : Declaration}
    (h : checkDecl .verified (pureOps .verified) true pins E d = .ok E') :
    ∀ n ∈ d.names, E.find? n = none := by
  intro n hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((declConstants_names h n).mpr hn)
  exact (checkDecl_fresh h).2 c hc

/-- A record's projection tables are its own structures'. -/
theorem tables_names {E E' : Env} {d : Declaration}
    (h : checkDecl .verified (pureOps .verified) true pins E d = .ok E') :
    ∀ t ∈ declTables d, t.structName ∈ d.names := fun _ ht =>
  (declConstants_names h _).mp ((declTables_sublist (allow := true) d).subset
    (List.mem_map_of_mem ht))

/-- No table is stored at a name that is not. -/
theorem no_table {E : Env} (hw : EnvWF E) {n : Name} (h : E.find? n = none) :
    E.tables.find? (·.structName == n) = none := by
  rw [List.find?_eq_none]
  intro t ht he
  have := (hw.tables t ht).1
  rw [beq_iff_eq.mp he, h] at this
  exact nomatch this

/-- What a stored constant mentions is among more names. -/
theorem scEntry_mono {N N' : Name → Prop} (h : ∀ n, N n → N' n) {c : ConstantInfo}
    (hc : ScEntry N c) : ScEntry N' c := by
  have hs : ∀ {e : Expr}, Sc N e → Sc N' e := fun he => Expr.constsAll_mono h he
  refine ⟨hs hc.1, ?_⟩
  have h2 := hc.2
  cases c with
  | defnInfo => exact hs h2
  | ctorInfo => exact h _ h2
  | indInfo => exact ⟨fun c hc => h _ (h2.1 c hc), fun c hc => h _ (h2.2 c hc)⟩
  | recInfo => exact fun r hr => ⟨h _ (h2 r hr).1, hs (h2 r hr).2.1,
      fun ls ps hf p hp => hs ((h2 r hr).2.2 ls ps hf p hp)⟩
  | _ => trivial

section
variable {D : Declaration → Prop} {P G : List Declaration} {E EG : Env}
  {M : Name → List Nat → V}

/-- **A dependence stays inside the records so far.** -/
theorem axiomOf_inside (once : ∀ d, D d → ∀ d', D d' → ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
    (hP : ∀ d ∈ P, D d) (closed : ∀ d ∈ P, ∀ n ∈ d.mentions, ∃ d' ∈ P, n ∈ d'.names)
    {d : Declaration} {a : ConstantVal} (h : AxiomOf D d a) :
    d ∈ P → ∃ d' ∈ P, a ∈ nonStdAxioms [d'] := by
  induction h with
  | @self d a ha => exact fun hd => ⟨d, hd, ha⟩
  | @mention d d' a hd' hm _ ih =>
    intro hd
    obtain ⟨n, hn, hn'⟩ := hm
    obtain ⟨d'', hd'', hn''⟩ := closed d hd n hn
    exact ih (once d' hd' d'' (hP d'' hd'') n hn' hn'' ▸ hd'')

/-- **Every name a run's record mentions is one its records declare.** -/
theorem mentions_declared {ds : List Declaration} {E₀ E' : Env} (h : PureRun true pins ds E₀ E') :
    EnvWF E₀ → Scoped E₀ → ∀ d ∈ ds, ∀ n ∈ d.mentions, (E'.find? n).isSome = true := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    intro hw hS d' hd' n hn
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact (stored_iff rest n).mpr (.inr (mentions_stored hw hS hd n hn))
    · exact ih (ConLeche.Semantics.checkDecl_envWF hw hd)
        (checkDecl_scoped hw hS hd (checkDecl_pushes hd) (checkDecl_fresh hd).2) d' hd' n hn

theorem Resting.closed (h : Resting D pins P G E EG M) :
    ∀ d ∈ P, ∀ n ∈ d.mentions, ∃ d' ∈ P, n ∈ d'.names := fun d hd n hn =>
  ((stored_iff h.run n).mp (mentions_declared h.run EnvWF.empty Scoped.empty d hd n hn)).resolve_right
    fun h => nomatch h

theorem Resting.envWF (h : Resting D pins P G E EG M) : EnvWF E := h.run.envWF EnvWF.empty

theorem Resting.envWFG (h : Resting D pins P G E EG M) : EnvWF EG := h.runG.envWF EnvWF.empty

/-- The type of an axiom of the records so far resolves. -/
theorem Resting.axiom_resolves (h : Resting D pins P G E EG M) {d : Declaration} (hd : d ∈ P)
    {a : ConstantVal} (ha : a ∈ nonStdAxioms [d]) : a.type.constsResolve E = true := by
  cases d with
  | axiomDecl cv =>
    obtain ⟨rfl, -⟩ := mem_nonStdAxioms_one.mp ha
    exact Modular.Expr.constsResolve_of_readNames fun n hn =>
      mentions_declared h.run EnvWF.empty Scoped.empty _ hd n hn
  | _ => exact nomatch ha

/-- What the environments have in common, at the names the checker reads for its own constants. -/
theorem goodName_cert {n : Name} (h : fixedNames.contains n = true) : GoodName pins G n :=
  .inr (CertIn.fixed (N := (· ∈ certNames pins)) (fun _ h => h) n (List.contains_iff_mem.mp h))

/-- Agreement at more names, new in both environments. -/
theorem agree_more (h : Agree (GoodName pins G) EG E) (hw : EnvWF E) (hwG : EnvWF EG)
    {d : Declaration} (hf : ∀ n ∈ d.names, E.find? n = none) (hfG : ∀ n ∈ d.names, EG.find? n = none) :
    Agree (GoodName pins (G ++ [d])) EG E := by
  have old : ∀ n, GoodName pins G n → GoodName pins (G ++ [d]) n := fun n hn =>
    hn.imp_left fun ⟨d', h1, h2⟩ => ⟨d', List.mem_append_left _ h1, h2⟩
  have cases' : ∀ {n}, GoodName pins (G ++ [d]) n → GoodName pins G n ∨ n ∈ d.names := by
    rintro n (⟨d', h1, h2⟩ | h)
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inl (.inl ⟨d', h1, h2⟩)
      · exact .inr (List.mem_singleton.mp h1 ▸ h2)
    · exact .inl (.inr h)
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn hs => ?_, fun hn hs => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩
  · rcases cases' hn with hn | hn
    · exact h.find hn
    · rw [hf _ hn, hfG _ hn]
  · rcases cases' hn with hn | hn
    · exact h.rawTable hn
    · rw [no_table hw (hf _ hn), no_table hwG (hfG _ hn)]
  · rcases cases' hn with hn | hn
    · exact scEntry_mono old (h.stored hn hs)
    · rw [hfG _ hn] at hs; exact nomatch hs
  · rcases cases' hn with hn | hn
    · have := h.storedTable hn hs
      exact ⟨old _ this.1, fun b hb => Expr.constsAll_mono old (this.2 b hb)⟩
    · rw [no_table hwG (hfG _ hn)] at hs; exact nomatch hs
  · exact ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel),
      goodName_cert (by decide +kernel)⟩
  · exact ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel)⟩
  · exact ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel),
      goodName_cert (by decide +kernel)⟩

variable (once : ∀ d, D d → ∀ d', D d' → ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
  (hcert : ∀ d, D d → ∀ n ∈ d.names, n ∈ certNames pins → ∀ a, ¬ AxiomOf D d a)
include once hcert

/-- **One more record.** -/
theorem Resting.step (h : Resting D pins P G E EG M) (hP : ∀ d ∈ P, D d) {d : Declaration} (hD : D d)
    {E' : Env} (hd : checkDecl .verified (pureOps .verified) true pins E d = .ok E') :
    ∃ G' EG' M', Resting (V := V) D pins (P ++ [d]) G' E' EG' M' := by
  classical
  have hrun : PureRun true pins (P ++ [d]) Env.empty E' := h.run.append (.cons hd (.nil _))
  have hfresh := names_fresh hd
  have hfreshG : ∀ n ∈ d.names, EG.find? n = none := fun n hn => by
    cases hs : EG.find? n with
    | none => rfl
    | some c =>
      obtain ⟨d', hd', hn'⟩ := ((stored_iff h.runG n).mp (by rw [hs]; rfl)).resolve_right
        fun h => nomatch h
      have := (stored_iff h.run n).mpr (.inl ⟨d', h.sub d' hd', hn'⟩)
      rw [hfresh n hn] at this
      exact nomatch this
  have hP' : ∀ d' ∈ P ++ [d], D d' := fun d' hd' => by
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact hP d' hd'
    · exact List.mem_singleton.mp hd' ▸ hD
  have closed' : ∀ d' ∈ P ++ [d], ∀ n ∈ d'.mentions, ∃ d'' ∈ P ++ [d], n ∈ d''.names :=
    fun d' hd' n hn => ((stored_iff hrun n).mp
      (mentions_declared hrun EnvWF.empty Scoped.empty d' hd' n hn)).resolve_right fun h => nomatch h
  by_cases hsup : Supported D M d
  · -- a good record: checked and modelled in the environment of the good ones
    have hag := agree_more h.agree h.envWF h.envWFG hfresh hfreshG
    have hin : RecordIn (GoodName pins (G ++ [d])) pins d := by
      refine ⟨fun n hn => ?_, fun n hn => .inl ⟨d, by simp, hn⟩, fun _ n hn => .inr hn⟩
      obtain ⟨d', hd', hn'⟩ := closed' d (by simp) n hn
      rcases List.mem_append.mp hd' with hdP | hdd
      · have : Supported D M d' := fun a ha => hsup a (.mention (hP d' hdP) ⟨n, hn, hn'⟩ ha)
        exact .inl ⟨d', List.mem_append_left _ ((h.good d' hdP).mpr this), hn'⟩
      · exact .inl ⟨d', List.mem_append_right _ hdd, hn'⟩
    obtain ⟨EG', hdG, hpush⟩ := (checkDecl_local (allow := true) hag hin).ok_left hd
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
        have := (stored_iff (.cons hdG (.nil _)) n).mp hn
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
      fun d' hd' => ?_, fun d' hd' => ?_, hpush.agree hag⟩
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
    have hnot : ∀ n, GoodName pins G n → n ∉ d.names := by
      rintro n (⟨d', hd', hn'⟩ | hc) hn
      · have := (stored_iff h.run n).mpr (.inl ⟨d', h.sub d' hd', hn'⟩)
        rw [hfresh n hn] at this
        exact nomatch this
      · exact hsup fun a ha => absurd ha (hcert d hD n hn hc a)
    refine ⟨G, EG, M, hrun, h.runG, h.model, fun d' hd' => List.mem_append_left _ (h.sub d' hd'),
      fun d' hd' => ?_, ?_⟩
    · rcases List.mem_append.mp hd' with hd' | hd'
      · exact h.good d' hd'
      · obtain rfl := List.mem_singleton.mp hd'
        exact ⟨fun hg => (h.good d' (h.sub d' hg)).mp hg, fun hs => absurd hs hsup⟩
    · refine { h.agree with find := fun {n} hn => ?_, rawTable := fun {T} hT => ?_ }
      · rw [← h.agree.find hn, checkDecl_pushes hd]
        unfold Env.find? Env.pushDelta
        rw [List.find?_append, List.find?_eq_none.mpr, Option.none_or]
        intro c hc he
        exact hnot n hn ((declConstants_names hd n).mp
          (List.mem_map.mpr ⟨c, List.mem_reverse.mp hc, beq_iff_eq.mp he⟩))
      · rw [← h.agree.rawTable hT, checkDecl_pushes hd]
        unfold Env.pushDelta
        rw [List.find?_append, List.find?_eq_none.mpr, Option.none_or]
        intro t ht he
        exact hnot T hT (beq_iff_eq.mp he ▸ tables_names hd t (List.mem_reverse.mp ht))

/-- The rest of a run. -/
theorem Resting.steps {ds : List Declaration} {E' : Env} (hrun : PureRun true pins ds E E') :
    ∀ {P G : List Declaration} {EG : Env} {M : Name → List Nat → V},
      Resting D pins P G E EG M → (∀ d ∈ P, D d) → (∀ d ∈ ds, D d) →
      ∃ G' EG' M', Resting (V := V) D pins (P ++ ds) G' E' EG' M' := by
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
    Resting (V := V) D pins [] [] Env.empty Env.empty baseM where
  run := .nil _
  runG := .nil _
  model := .empty
  sub := fun _ h => nomatch h
  good := fun _ h => nomatch h
  agree :=
    { find := fun _ => rfl
      rawTable := fun _ => rfl
      stored := fun _ h => nomatch h
      storedTable := fun _ h => nomatch h
      nat := fun _ => ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel),
        goodName_cert (by decide +kernel)⟩
      bool := fun _ => ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel)⟩
      oldStr := fun _ => ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel),
        goodName_cert (by decide +kernel)⟩ }

/-- No record of a run declares a name stored at its start. -/
theorem names_new {ds : List Declaration} {E₀ E : Env} (h : PureRun true pins ds E₀ E) {n : Name} :
    (E₀.find? n).isSome = true → ∀ d ∈ ds, n ∉ d.names := by
  induction h with
  | nil => exact fun _ _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    intro hs d' hd' hn
    rcases List.mem_cons.mp hd' with rfl | hd'
    · rw [names_fresh hd n hn] at hs; exact nomatch hs
    · exact ih ((stored_iff (.cons hd (.nil _)) n).mpr (.inr hs)) d' hd' hn

/-- **The records of an accepted run declare their names once.** -/
theorem declared_once {ds : List Declaration} {E₀ E : Env} (h : PureRun true pins ds E₀ E) :
    ∀ d ∈ ds, ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∈ d'.names → d = d' := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    have old : ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∉ d'.names := fun d' hd' n hn =>
      names_new rest ((stored_iff (.cons hd (.nil _)) n).mpr (.inl ⟨d, List.mem_cons_self, hn⟩))
        d' hd'
    intro d₁ h₁ d₂ h₂ n hn₁ hn₂
    cases h₁ with
    | head =>
      cases h₂ with
      | head => rfl
      | tail _ h₂ => exact absurd hn₂ (old d₂ h₂ n hn₁)
    | tail _ h₁ =>
      cases h₂ with
      | head => exact absurd hn₁ (old d₁ h₁ n hn₂)
      | tail _ h₂ => exact ih d₁ h₁ d₂ h₂ n hn₁ hn₂

/-- **An accepted run has a model of every declaration whose axioms have non-empty types in it**,
where the names of the records are declared once and nothing the checker computes with rests on an
axiom. -/
theorem pureRun_withAxioms {ds : List Declaration} {E : Env}
    (hrun : PureRun true pins ds Env.empty E)
    (once : ∀ d ∈ ds, ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
    (hcert : ∀ d ∈ ds, ∀ n ∈ d.names, n ∈ certNames pins → ∀ a, ¬ AxiomOf (· ∈ ds) d a) :
    ∃ M : Name → List Nat → V, ∃ G EG, PureRun true pins G Env.empty EG ∧ FoldInv V EG M ∧
      ∀ d ∈ ds, Supported (· ∈ ds) M d → d ∈ G := by
  obtain ⟨G, EG, M, h⟩ := Resting.steps once hcert hrun (Resting.start (V := V) (· ∈ ds) pins)
    (fun _ h => nomatch h) fun _ h => h
  exact ⟨M, G, EG, h.runG, h.model, fun d hd => (h.good d (by simpa using hd)).mpr⟩

/-- The names of a record's constants are those it declares. -/
theorem constants_names {ds : List Declaration} {E₀ E : Env} (h : PureRun true pins ds E₀ E) :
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

/-- **What the checker accepts, axioms allowed, holds an accepted run of its good records**, those all
of whose axioms have non-empty types in its model. -/
theorem checkDecls_goodRun (V : Type w) [SetTheory V] {cfg : Config} (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true) {ds : Array Declaration} {env : Env}
    (h : checkDecls cfg pins ds = .ok env) :
    ∃ M : Name → List Nat → V, ∃ G EG, PureRun true pins G Env.empty EG ∧ FoldInv V EG M ∧
      ∀ d ∈ ds.toList, Supported (· ∈ ds.toList) M d → d ∈ G := by
  obtain ⟨n, fe, r, hrule, rfl⟩ := checkDecls_run cfg h
  have run := (DeclsRun.pureRun hv r rfl EnvWF.empty).1
  rw [ha] at run
  have once := declared_once run
  exact pureRun_withAxioms (V := V) run once
    fun d hd n hn hc => axiomRule_sound ha hrule once hc hd hn

/-- **Nothing a built-in constant's declaration depends on is a non-standard axiom**, in what the
checker accepts with axioms allowed. -/
theorem checkDecls_builtin {cfg : Config} (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true) {ds : Array Declaration} {env : Env}
    (h : checkDecls cfg pins ds = .ok env) {d : Declaration} (hd : d ∈ ds.toList)
    (hb : ∃ n ∈ d.names, n ∈ builtinNames) : ∀ a, ¬ AxiomOf (· ∈ ds.toList) d a := by
  obtain ⟨n, fe, r, hrule, -⟩ := checkDecls_run cfg h
  have run := (DeclsRun.pureRun hv r rfl EnvWF.empty).1
  rw [ha] at run
  obtain ⟨n, hn, hb⟩ := hb
  exact axiomRule_sound ha hrule (declared_once run)
    (List.mem_flatMap.mpr ⟨n, hb, List.mem_append_left _ List.mem_cons_self⟩) hd hn

end ConLeche.Model
