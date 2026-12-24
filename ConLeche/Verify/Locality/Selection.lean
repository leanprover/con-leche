module

public import ConLeche.Verify.Mentions
public import ConLeche.Verify.Locality.Certified
import ConLeche.Cached.AxiomRule
import ConLeche.Verify.Locality.Record
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF

public section

/-!
# A run's good records are a run of their own

A run is split into its **good** records and the others, where a good record mentions constants of good
records only and the constants the checker reads for its own are good wherever they are stored.  The
environment of the good records then agrees with the environment of all of them on the names the good
records' checks read (`GoodName`): each step keeps this, a good record's, stored in both
(`agree_more`), and any other's, stored in the large one only (`agree_skip`).
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche ConLeche.Cached

variable {pins : List NatOpPinSet} {G : List Declaration} {E EG : Env}

/-- The names the checks of the good records `G` read. -/
@[expose] def GoodName (pins : List NatOpPinSet) (G : List Declaration) (n : Name) : Prop :=
  (∃ d ∈ G, n ∈ d.names) ∨ n ∈ certNames pins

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

/-- **A record that is not good is stored in the large environment only**, at names no good record's
check reads. -/
theorem agree_skip (h : Agree (GoodName pins G) EG E) {d : Declaration} {E' : Env}
    (hd : RecordStep d E E') (hnot : ∀ n, GoodName pins G n → n ∉ d.names) :
    Agree (GoodName pins G) EG E' := by
  refine { h with find := fun {n} hn => ?_, rawTable := fun {T} hT => ?_ }
  · rw [← h.find hn, hd.push]
    unfold Env.find? Env.pushDelta
    rw [List.find?_append, List.find?_eq_none.mpr, Option.none_or]
    intro c hc he
    exact hnot n hn ((hd.names n).mp
      (List.mem_map.mpr ⟨c, List.mem_reverse.mp hc, beq_iff_eq.mp he⟩))
  · rw [← h.rawTable hT, hd.push]
    unfold Env.pushDelta
    rw [List.find?_append, List.find?_eq_none.mpr, Option.none_or]
    intro t ht he
    exact hnot T hT (beq_iff_eq.mp he ▸ hd.tables_names t (List.mem_reverse.mp ht))

variable {D : Declaration → Prop} {P : List Declaration}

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

/-! ## One more record -/

variable {E' : Env} {d : Declaration}

/-- What a record of a run mentions is declared by the records before it, or by it. -/
theorem mentions_before (h : PureRun lim true pins P Env.empty E)
    (hd : checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d = .ok E') :
    ∀ d' ∈ P ++ [d], ∀ n ∈ d'.mentions, ∃ d'' ∈ P ++ [d], n ∈ d''.names := by
  have hrun := (h.append (.cons hd (.nil _))).steps
  exact fun d' hd' n hn => ((hrun.stored_iff n).mp
    (hrun.mentions_declared Semantics.EnvWF.empty Scoped.empty d' hd' n hn)).resolve_right
      fun h => nomatch h

/-- **A good record is checked in the environment of the good ones**, where what it mentions is of
good records, or its own; and the environments go on agreeing. -/
theorem good_step (h : PureRun lim true pins P Env.empty E) (hG : PureRun lim true pins G Env.empty EG)
    (hsub : ∀ d ∈ G, d ∈ P) (hag : Agree (GoodName pins G) EG E)
    (hd : checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d = .ok E')
    (hm : ∀ n ∈ d.mentions, ∃ d' ∈ G ++ [d], n ∈ d'.names) :
    ∃ EG', checkDecl (.verified lim) (pureOps (.verified lim)) true pins EG d = .ok EG' ∧
      Agree (GoodName pins (G ++ [d])) EG' E' := by
  have hfresh := (recordStep_of_checkDecl hd).fresh
  have hfreshG : ∀ n ∈ d.names, EG.find? n = none := fun n hn => by
    cases hs : EG.find? n with
    | none => rfl
    | some c =>
      obtain ⟨d', hd', hn'⟩ := ((hG.steps.stored_iff n).mp (by rw [hs]; rfl)).resolve_right
        fun h => nomatch h
      have := (h.steps.stored_iff n).mpr (.inl ⟨d', hsub d' hd', hn'⟩)
      rw [hfresh n hn] at this
      exact nomatch this
  have hag' := agree_more hag (h.steps.envWF Semantics.EnvWF.empty)
    (hG.steps.envWF Semantics.EnvWF.empty) hfresh hfreshG
  obtain ⟨EG', hdG, hpush⟩ := (checkDecl_local (allow := true) hag'
    ⟨fun n hn => .inl (hm n hn), fun n hn => .inl ⟨d, by simp, hn⟩, fun _ n hn => .inr hn⟩).ok_left hd
  exact ⟨EG', hdG, hpush.agree hag'⟩

/-- **Any other record changes the large environment only**, where it declares no name the checker
reads for its own constants. -/
theorem other_step (h : PureRun lim true pins P Env.empty E)
    (hsub : ∀ d ∈ G, d ∈ P) (hag : Agree (GoodName pins G) EG E)
    (hd : checkDecl (.verified lim) (pureOps (.verified lim)) true pins E d = .ok E')
    (hc : ∀ n ∈ d.names, n ∉ certNames pins) : Agree (GoodName pins G) EG E' := by
  have hs := recordStep_of_checkDecl hd
  refine agree_skip hag hs ?_
  rintro n (⟨d', hd', hn'⟩ | hn') hn
  · have := (h.steps.stored_iff n).mpr (.inl ⟨d', hsub d' hd', hn'⟩)
    rw [hs.fresh n hn] at this
    exact nomatch this
  · exact hc n hn hn'

/-- Before the first record. -/
theorem agree_empty (pins : List NatOpPinSet) :
    Agree (GoodName pins []) Env.empty Env.empty where
  find := fun _ => rfl
  rawTable := fun _ => rfl
  stored := fun _ h => nomatch h
  storedTable := fun _ h => nomatch h
  nat := fun _ => ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel),
    goodName_cert (by decide +kernel)⟩
  bool := fun _ => ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel)⟩
  oldStr := fun _ => ⟨goodName_cert (by decide +kernel), goodName_cert (by decide +kernel),
    goodName_cert (by decide +kernel)⟩

end ConLeche.Verify
