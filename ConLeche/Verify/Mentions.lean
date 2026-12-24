module

public import ConLeche.IsModelWithAxioms
public import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.ConstsAll
public import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Locality.Terms
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Driver.RouteCtx
import ConLeche.Verify.CheckDeclInv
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

end ConLeche.Verify
