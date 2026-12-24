module

public import ConLeche.IsModelWithAxioms
public import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.ConstsAll
public import ConLeche.Verify.Cached.Scoped
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.BlockNames
import ConLeche.Verify.Locality.Terms
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Driver.RouteCtx
import ConLeche.Verify.CheckDeclInv
import ConLeche.Verify.Cached.StreamIndex
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Semantics.Bridge.Sound

public section

/-!
# What an accepted record declares and mentions

At an accepted step, axioms allowed, the constants a record stores have the names it declares
(`declConstants_names`), and every name it mentions is stored after it (`mentions_stored`).
-/

namespace ConLeche.Verify

open ConLeche ConLeche.Cached
open ConLeche.Driver.Compose (readNames_stored_of_resolve)

variable {pins : List NatOpPinSet} {env env₂ : Env} {d : Declaration}

/-- A quotient's record that matches its pin is stored as it is written. -/
theorem quotAt_cv {k : QuotKind} {cv : ConstantVal} (h : quotPinHit k cv = true) :
    (quotAt k cv).toConstantVal = cv := by
  unfold quotPinHit quotPinHitAt at h
  simp only [Bool.and_eq_true] at h
  have hn := ConstantVal.eq_of_beqP h.2
  refine Eq.trans ?_ hn.symm
  unfold quotAt
  generalize quotPinOf (quotLifted k cv) k = p
  cases p <;> rfl

/-- **An accepted record stores constants of the names it declares, and of no other.** -/
theorem declConstants_names
    (h : checkDecl .verified (pureOps .verified) true pins env d = .ok env₂) (n : Name) :
    n ∈ (declConstants d true).map (·.name) ↔ n ∈ d.names := by
  obtain ⟨-, hrun, -⟩ := Semantics.checkDeclRun_ofEnvFactsK h
  cases d with
  | defnDecl | thmDecl | opaqueDecl => rfl
  | quotDecl k cv =>
    have hn : (quotAt k cv).name = cv.name := congrArg ConstantVal.name (quotAt_cv hrun.1)
    simp [declConstants, Declaration.names, hn]
  | axiomDecl cv =>
    simp only [declConstants, Declaration.names, ↓reduceIte, ite_self]
    split
    · rename_i hq
      have hhit : quotPinHit .sound cv = true := by
        rcases hrun with ⟨-, hr⟩ | ⟨hne, -⟩
        · exact hr.1
        · exact absurd hq hne
      have hn : (quotAt .sound cv).name = cv.name := congrArg ConstantVal.name (quotAt_cv hhit)
      simp [hn]
    · rfl
  | indDecl block nP =>
    have hb := checkDecl_blockRead h
    constructor
    · intro hn
      obtain ⟨p, hp, -⟩ := hb
      simp only [declConstants, hp] at hn
      obtain ⟨hm, hc, hr⟩ := readBlock_names hp
      rw [blockConstants_names] at hn
      simp only [List.mem_append, List.mem_map] at hn
      rcases hn with (⟨ms, hms, rfl⟩ | ⟨c, hc', rfl⟩) | ⟨rc, hrc, rfl⟩
      · obtain ⟨b, hb, hbn⟩ := hm ms hms; exact List.mem_map.mpr ⟨b, hb, hbn⟩
      · obtain ⟨b, hb, hbn⟩ := hc c hc'; exact List.mem_map.mpr ⟨b, hb, hbn⟩
      · obtain ⟨b, hb, hbn⟩ := hr rc hrc; exact List.mem_map.mpr ⟨b, hb, hbn⟩
    · intro hn
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      obtain ⟨ci, hci, hst⟩ := blockRecords_stored hb c hc
      exact List.mem_map.mpr ⟨ci, hci, congrArg ConstantVal.name hst.1⟩

/-- **What an accepted record mentions is stored after it.** -/
theorem mentions_stored (hw : EnvWF env) (hS : Scoped env)
    (h : checkDecl .verified (pureOps .verified) true pins env d = .ok env₂) :
    ∀ n ∈ d.mentions, (env₂.find? n).isSome = true := by
  have hpush := checkDecl_pushes h
  have hS₂ := checkDecl_scoped hw hS h hpush (checkDecl_fresh h).2
  have hkeep : ∀ {n}, (env.find? n).isSome = true → (env₂.find? n).isSome = true := fun {n} hn => by
    rw [hpush]
    unfold Env.pushDelta Env.find? at *
    simp only [List.find?_isSome, List.mem_append, List.mem_reverse] at hn ⊢
    obtain ⟨c, hc, he⟩ := hn
    exact ⟨c, .inr hc, he⟩
  have hnew : ∀ ci ∈ declConstants d true, Modular.EntryScoped env₂ ci := fun ci hci =>
    hS₂.1 ci (by rw [hpush]; exact List.mem_append_left _ (List.mem_reverse.mpr hci))
  have hty : ∀ {cv : ConstantVal} {ci : ConstantInfo}, ci ∈ declConstants d true →
      ci.toConstantVal = cv → ∀ n ∈ cv.type.readNames, (env₂.find? n).isSome = true :=
    fun hci he => he ▸ readNames_stored_of_resolve (hnew _ hci).1
  obtain ⟨-, hrun, -⟩ := Semantics.checkDeclRun_ofEnvFactsK h
  intro n hn
  cases d with
  | defnDecl cv v hint =>
    rcases List.mem_append.mp hn with hn | hn
    · exact hty (ci := .defnInfo cv v hint) (List.mem_singleton_self _) rfl n hn
    · exact readNames_stored_of_resolve ((hnew (.defnInfo cv v hint) (List.mem_singleton_self _)).2.1
        cv v hint rfl) n hn
  | thmDecl cv v =>
    rcases List.mem_append.mp hn with hn | hn
    · exact hty (ci := .thmInfo cv) (List.mem_singleton_self _) rfl n hn
    · obtain ⟨-, type', value', -, -, hv, -⟩ := hrun
      exact hkeep (readNames_stored_of_resolve (hv.2.2.1 ▸ hv.2.2.2.2.1) n hn)
  | opaqueDecl cv v =>
    rcases List.mem_append.mp hn with hn | hn
    · exact hty (ci := .axiomInfo cv) (List.mem_singleton_self _) rfl n hn
    · obtain ⟨-, type', value', -, hv, -⟩ := hrun
      exact hkeep (readNames_stored_of_resolve (hv.2.2.1 ▸ hv.2.2.2.2.1) n hn)
  | axiomDecl cv =>
    by_cases hq : cv.name = quotSoundName
    · have hhit : quotPinHit .sound cv = true := by
        rcases hrun with ⟨-, hr⟩ | ⟨hne, -⟩
        · exact hr.1
        · exact absurd hq hne
      exact hty (ci := quotAt .sound cv) (by simp [declConstants, hq]) (quotAt_cv hhit) n hn
    · exact hty (ci := .axiomInfo cv) (by simp [declConstants, hq]) rfl n hn
  | quotDecl k cv =>
    exact hty (ci := quotAt k cv) (List.mem_singleton_self _) (quotAt_cv hrun.1) n hn
  | indDecl block nP =>
    obtain ⟨c, hc, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨ci, hci, hst⟩ := blockRecords_stored (checkDecl_blockRead h) c hc
    rcases List.mem_append.mp hn with hn | hn
    · exact hty (ci := ci) hci hst.1 n hn
    · cases c with
      | recInfo cv mI rP isK rules =>
        obtain ⟨isK', rules', rfl, hr⟩ := hst.2.2.1 cv mI rP isK rules rfl
        obtain ⟨r, hrm, hn⟩ := List.mem_flatMap.mp hn
        have : r.unfired ∈ rules'.map RecRule.unfired := hr ▸ List.mem_map_of_mem hrm
        obtain ⟨r', hr', he⟩ := List.mem_map.mp this
        have h1 : r'.ctor = r.ctor := show r'.unfired.ctor = r.unfired.ctor from he ▸ rfl
        have h2 : r'.rhs = r.rhs := show r'.unfired.rhs = r.unfired.rhs from he ▸ rfl
        have hs := (hnew _ hci).2.2.1 cv mI rP isK' rules' rfl r' hr'
        rcases List.mem_cons.mp hn with rfl | hn
        · exact h1 ▸ hs.2.1
        · exact readNames_stored_of_resolve (h2 ▸ hs.1) n hn
      | _ => exact nomatch hn

/-! ## The steps of an accepted run -/

/-- **What an accepted step does to the environment**, axioms allowed: it stores the record's constants
and tables, under the names the record declares, which are new; and what the record mentions is stored
then. -/
structure RecordStep (d : Declaration) (E E' : Env) : Prop where
  wf : EnvWF E → EnvWF E'
  readScoped : EnvWF E → Scoped E → Scoped E'
  push : E' = E.pushDelta (declConstants d true) (declTables d)
  names : ∀ n, n ∈ (declConstants d true).map (·.name) ↔ n ∈ d.names
  fresh : ∀ n ∈ d.names, E.find? n = none
  nodup : ((declConstants d true).map (·.name)).Nodup
  block : ∀ block nP, d = .indDecl block nP → BlockNames (declConstants d true)
  mentions : EnvWF E → Scoped E → ∀ n ∈ d.mentions, (E'.find? n).isSome = true

theorem recordStep_of_checkDecl
    (h : checkDecl .verified (pureOps .verified) true pins env d = .ok env₂) :
    RecordStep d env env₂ where
  wf hw := Semantics.checkDecl_envWF hw h
  readScoped hw hS := checkDecl_scoped hw hS h (checkDecl_pushes h) (checkDecl_fresh h).2
  push := checkDecl_pushes h
  names := declConstants_names h
  fresh n hn := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((declConstants_names h n).mpr hn)
    exact (checkDecl_fresh h).2 c hc
  nodup := (checkDecl_fresh h).1
  block _ _ he := by subst he; exact checkDecl_blockNames h
  mentions hw hS := mentions_stored hw hS h

/-- **A run of steps.** -/
inductive Steps : List Declaration → Env → Env → Prop
  | nil (E) : Steps [] E E
  | cons {d ds E E₁ E'} : RecordStep d E E₁ → Steps ds E₁ E' → Steps (d :: ds) E E'

theorem _root_.ConLeche.PureRun.steps {ds : List Declaration} {E E' : Env}
    (h : PureRun true pins ds E E') : Steps ds E E' := by
  induction h with
  | nil => exact .nil _
  | cons hd _ ih => exact .cons (recordStep_of_checkDecl hd) ih

namespace Steps

variable {ds ds' : List Declaration} {E₀ E E' : Env}

theorem append (h : Steps ds E₀ E) (h' : Steps ds' E E') : Steps (ds ++ ds') E₀ E' := by
  induction h with
  | nil => exact h'
  | cons hd _ ih => exact .cons hd (ih h')

theorem one (h : RecordStep d E E') : Steps [d] E E' := .cons h (.nil _)

theorem envWF (h : Steps ds E₀ E) : EnvWF E₀ → EnvWF E := by
  induction h with
  | nil => exact id
  | cons hd _ ih => exact fun hw => ih (hd.wf hw)

theorem readScoped (h : Steps ds E₀ E) : EnvWF E₀ → Scoped E₀ → Scoped E := by
  induction h with
  | nil => exact fun _ hS => hS
  | cons hd _ ih => exact fun hw hS => ih (hd.wf hw) (hd.readScoped hw hS)

/-- A name stored after a run is one its records declare. -/
theorem stored_iff (h : Steps ds E₀ E) (n : Name) :
    (E.find? n).isSome = true ↔ (∃ d ∈ ds, n ∈ d.names) ∨ (E₀.find? n).isSome = true := by
  induction h with
  | nil => simp
  | @cons d ds E E₁ E' hd rest ih =>
    have key : (E₁.find? n).isSome = true ↔ n ∈ d.names ∨ (E.find? n).isSome = true := by
      rw [hd.push, ← hd.names n]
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

/-- **Every name a run's record mentions is one its records declare.** -/
theorem mentions_declared (h : Steps ds E₀ E) :
    EnvWF E₀ → Scoped E₀ → ∀ d ∈ ds, ∀ n ∈ d.mentions, (E.find? n).isSome = true := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    intro hw hS d' hd' n hn
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact (rest.stored_iff n).mpr (.inr (hd.mentions hw hS n hn))
    · exact ih (hd.wf hw) (hd.readScoped hw hS) d' hd' n hn

/-- No record of a run declares a name stored at its start. -/
theorem names_new (h : Steps ds E₀ E) {n : Name} :
    (E₀.find? n).isSome = true → ∀ d ∈ ds, n ∉ d.names := by
  induction h with
  | nil => exact fun _ _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    intro hs d' hd' hn
    rcases List.mem_cons.mp hd' with rfl | hd'
    · rw [hd.fresh n hn] at hs; exact nomatch hs
    · exact ih (((one hd).stored_iff n).mpr (.inr hs)) d' hd' hn

/-- **The records of a run declare their names once.** -/
theorem declared_once (h : Steps ds E₀ E) :
    ∀ d ∈ ds, ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∈ d'.names → d = d' := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | @cons d ds E E₁ E' hd rest ih =>
    have old : ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∉ d'.names := fun d' hd' n hn =>
      rest.names_new (((one hd).stored_iff n).mpr (.inl ⟨d, List.mem_cons_self, hn⟩)) d' hd'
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

/-- **A stored constant is a record's.** -/
theorem entry (h : Steps ds E₀ E) {n : Name} {c : ConstantInfo} (hf : E.find? n = some c) :
    (∃ d ∈ ds, c ∈ declConstants d true ∧ n ∈ d.names) ∨ E₀.find? n = some c := by
  induction h with
  | nil => exact .inr hf
  | @cons d ds E E₁ E' hd rest ih =>
    rcases ih hf with ⟨d', hd', h⟩ | h
    · exact .inl ⟨d', List.mem_cons_of_mem _ hd', h⟩
    · have hn := Env.find?_name h
      rw [hd.push] at h
      unfold Env.find? Env.pushDelta at h
      rw [List.find?_append] at h
      cases hl : (declConstants d true).reverse.find? (·.name == n) with
      | none => rw [hl, Option.none_or] at h; exact .inr h
      | some c' =>
        rw [hl, Option.some_or] at h
        obtain rfl := Option.some.inj h
        have hc := List.mem_reverse.mp (List.mem_of_find?_eq_some hl)
        exact .inl ⟨d, List.mem_cons_self, hc, (hd.names n).mp (List.mem_map.mpr ⟨_, hc, hn⟩)⟩

theorem step_of (h : Steps ds E₀ E) : ∀ d ∈ ds, ∃ E₁ E₂, RecordStep d E₁ E₂ := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons hd _ ih =>
    intro d hd'
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact ⟨_, _, hd⟩
    · exact ih d hd'

private theorem eq_of_nodup_names {c c' : ConstantInfo} (hn : c.name = c'.name) :
    ∀ {l : List ConstantInfo}, (l.map (·.name)).Nodup → c ∈ l → c' ∈ l → c = c'
  | a :: l, hnd, h, h' => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h₁ | h₁ <;> rcases List.mem_cons.mp h' with h₂ | h₂
    · rw [h₁, h₂]
    · exact absurd (h₁ ▸ hn ▸ List.mem_map_of_mem h₂) hnd.1
    · exact absurd (h₂ ▸ hn ▸ List.mem_map_of_mem h₁) hnd.1
    · exact eq_of_nodup_names hn hnd.2 h₁ h₂

/-- **A record's constants are stored under their names.** -/
theorem stored (h : Steps ds Env.empty E) {d : Declaration} (hd : d ∈ ds) {c : ConstantInfo}
    (hc : c ∈ declConstants d true) : E.find? c.name = some c := by
  obtain ⟨E₁, E₂, hs⟩ := h.step_of d hd
  have hn : c.name ∈ d.names := (hs.names _).mp (List.mem_map_of_mem hc)
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((h.stored_iff c.name).mpr (.inl ⟨d, hd, hn⟩))
  rcases h.entry hc' with ⟨d', hd', hm, hn'⟩ | h0
  · obtain rfl := h.declared_once d hd d' hd' _ hn hn'
    rw [hc', eq_of_nodup_names (Env.find?_name hc') hs.nodup hm hc]
  · exact nomatch h0

end Steps

/-- A record's projection tables are its own structures'. -/
theorem RecordStep.tables_names {E E' : Env} (h : RecordStep d E E') :
    ∀ t ∈ declTables d, t.structName ∈ d.names := fun _ ht =>
  (h.names _).mp ((declTables_sublist (allow := true) d).subset (List.mem_map_of_mem ht))

/-- **The tables of a run are its structures'**, one at a name. -/
theorem Steps.tables {ds : List Declaration} {E₀ E : Env} (h : Steps ds E₀ E) :
    (E₀.tables.map (·.structName)).Nodup → (∀ t ∈ E₀.tables, (E₀.find? t.structName).isSome = true) →
      (E.tables.map (·.structName)).Nodup := by
  induction h with
  | nil => exact fun h _ => h
  | @cons d ds E E₁ E' hd rest ih =>
    intro hnd hst
    have hnew : ∀ t ∈ declTables d, t.structName ∈ d.names := hd.tables_names
    refine ih ?_ fun t ht => ?_
    · rw [hd.push]
      simp only [Env.pushDelta, List.map_append, List.map_reverse]
      refine List.nodup_append.mpr ⟨(List.reverse_perm _).nodup_iff.mpr
        ((declTables_sublist (allow := true) d).nodup hd.nodup), hnd, fun a ha b hb he => ?_⟩
      subst he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      obtain ⟨t', ht', he⟩ := List.mem_map.mp hb
      have := hst t' ht'
      rw [he, hd.fresh _ (hnew t ht)] at this
      exact nomatch this
    · rw [(Steps.one hd).stored_iff]
      rw [hd.push] at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact .inl ⟨d, List.mem_cons_self, hnew t (List.mem_reverse.mp ht)⟩
      · exact .inr (hst t ht)

/-- **A stored table is a record's.** -/
theorem Steps.table_entry {ds : List Declaration} {E₀ E : Env} (h : Steps ds E₀ E) {t : ProjTable}
    (ht : t ∈ E.tables) : (∃ d ∈ ds, t ∈ declTables d) ∨ t ∈ E₀.tables := by
  induction h with
  | nil => exact .inr ht
  | @cons d ds E E₁ E' hd rest ih =>
    rcases ih ht with ⟨d', hd', h⟩ | h
    · exact .inl ⟨d', List.mem_cons_of_mem _ hd', h⟩
    · rw [hd.push] at h
      exact (List.mem_append.mp h).imp (fun h => ⟨d, List.mem_cons_self, List.mem_reverse.mp h⟩) id

end ConLeche.Verify
