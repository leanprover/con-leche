module

public import ConLeche.Model.Solution.Justified
public import ConLeche.Model.Modular.Scoped
import ConLeche.Verify.Cached.JustifyBridge
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.BridgeC
import ConLeche.Model.Modular.Valid
import ConLeche.Model.Modular.Proofs
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Semantics.DeclWF
import ConLeche.Semantics.Bridge.DeclRun

public section

/-!
# The input's fold, with a solution

The input's accepted fold with the solution `JS` carries a covered model whose values on every
shared name (`Shared`) are the renamed solution model's: a record whose names are shared takes
the solution's values (`sharedStep`), a justified axiom the solution's value (`justStep`), any other
record its own step (`declStepS`).  A record has all its names shared or none: its names
are each other's mates (`recordMates`), and the justification's cone follows a name's mates.
-/

namespace ConLeche.Model.Solution

open ConLeche ConLeche.Cached ConLeche.Model ConLeche.Model.Modular ConLeche.Verify
open ConLeche.Semantics

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet}

/-! ## Records -/

/-- A record other than an inductive block installs at most one constant. -/
theorem declConstants_single {pd : Declaration} (hk : ∀ block nP, pd ≠ .indDecl block nP)
    {c c' : ConstantInfo} (hc : c ∈ declConstants pd) (hc' : c' ∈ declConstants pd) : c = c' := by
  cases pd with
  | indDecl block nP => exact absurd rfl (hk block nP)
  | axiomDecl cv =>
    simp only [declConstants] at hc hc'
    by_cases h1 : cv.name = quotSoundName
    · simp only [h1, ↓reduceIte, List.mem_singleton] at hc hc'; rw [hc, hc']
    · by_cases h2 : cv.name = sorryAxName
      · simp only [h2, ↓reduceIte] at hc; exact absurd hc List.not_mem_nil
      · simp only [h1, h2, ↓reduceIte, List.mem_singleton] at hc hc'; rw [hc, hc']
  | _ =>
    simp only [declConstants, List.mem_singleton] at hc hc'
    rw [hc, hc']

/-- A block's constants are under its records' names. -/
private theorem blockNames_mem {nPd : Nat} {block : List ConstantInfo} {p₀ : BlockShape}
    (hdp : ConLeche.readBlock nPd block = .ok p₀) :
    ∀ n ∈ (ConLeche.blockConstants p₀).map (·.name), ∃ b ∈ block, b.name = n := by
  intro n hn
  rw [ConLeche.Cached.blockConstants_names] at hn
  obtain ⟨hM, hC, hR⟩ := ConLeche.readBlock_names hdp
  rcases List.mem_append.mp hn with hn | hn
  · rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hn
      exact hM ms hms
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact hC c hc
  · obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hn
    exact hR rc hrc

/-- **A record's names are each other's mates**, where the solution's mates hold its blocks. -/
theorem record_mates {JS : Solution} {pd : Declaration}
    (hmat : ∀ block nP, pd = .indDecl block nP → ∀ b ∈ block, ∀ b' ∈ block,
      b'.name ∈ JS.mates.getD b.name #[])
    {c c' : ConstantInfo} (hc : c ∈ declConstants pd) (hc' : c' ∈ declConstants pd) :
    c = c' ∨ c'.name ∈ JS.mates.getD c.name #[] := by
  by_cases hk : ∃ block nP, pd = .indDecl block nP
  · right
    obtain ⟨block, nP, rfl⟩ := hk
    simp only [declConstants] at hc hc'
    split at hc
    · next p hp =>
      rw [hp] at hc'
      obtain ⟨b, hb, hbn⟩ := blockNames_mem hp c.name (List.mem_map_of_mem hc)
      obtain ⟨b', hb', hbn'⟩ := blockNames_mem hp c'.name (List.mem_map_of_mem hc')
      rw [← hbn, ← hbn']
      exact hmat block nP rfl b hb b' hb'
    · exact absurd hc List.not_mem_nil
  · exact .inl (declConstants_single (fun b n h => hk ⟨b, n, h⟩) hc hc')

/-- **A record's names are all shared or none.** -/
theorem record_shared {JS : Solution} {Ef : Env} {pd : Declaration}
    (hmat : ∀ block nP, pd = .indDecl block nP → ∀ b ∈ block, ∀ b' ∈ block,
      b'.name ∈ JS.mates.getD b.name #[])
    (hst : ∀ c ∈ declConstants pd, Ef.find? c.name = some c)
    {c c' : ConstantInfo} (hc : c ∈ declConstants pd) (hc' : c' ∈ declConstants pd)
    (hs : Shared JS Ef c.name) : Shared JS Ef c'.name := by
  rcases record_mates hmat hc hc' with rfl | hm
  · exact hs
  · exact (shared_closed JS Ef c.name hs).2 c (hst c hc) c'.name
      (entryNeeds_mates JS.mates Ef.findTable? (by rw [cv_name_eq]; exact hm))

/-- A stream's former's constructors are stored. -/
theorem stream_ctors {L : List Declaration} {d : Name} {cv : ConstantVal} {caps : IndCaps}
    (hnd : NodupNames (streamEnv L)) (h : (streamEnv L).find? d = some (.indInfo cv caps)) :
    ∀ x ∈ caps.ctors, ((streamEnv L).find? x).isSome = true := by
  intro x hx
  obtain ⟨e, he, hci, -⟩ := streamEnv_find?_some h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (declConstants_ctors hci x hx)
  rw [streamEnv_find?_of_mem hnd he hc]; rfl

/-! ## The fold -/

/-- **The input's fold, with the solution** (see the module docstring). -/
theorem sideFold (hind : IndTier V) {JS : Solution} {envS Ef : Env} (hJ : JS.idx = mkFEnv envS)
    (mS : EnvModel V (renEnv Ef envS)) (hcovS : LfpCover mS []) (hNS : NatFacts (renEnv Ef envS))
    (hPLS : ProofLeaves (renEnv Ef envS) mS.M)
    (htS : ∀ t ∈ envS.tables, envS.findTable? t.structName = some t ∧
      ∃ cv caps, envS.find? t.structName = some (.indInfo cv caps))
    {ds : List Declaration} {E E' : Env} (hrun : SolvedRun false pins JS ds E E') :
    E' = Ef → (∀ pd ∈ ds, ∀ block nP, pd = .indDecl block nP → ∀ b ∈ block, ∀ b' ∈ block,
        b'.name ∈ JS.mates.getD b.name #[]) →
      ∀ {L : List Declaration}, E = streamEnv L → NodupNames E →
      Scoped E → ∀ mp : EnvModel V E, LfpCover mp [] → NatFacts E →
      (∀ x, (E.find? x).isSome = true → Shared JS Ef x → mp.M x = mS.M x) →
      ∃ mq : EnvModel V Ef, LfpCover mq [] := by
  -- one record: the environment after it, what it pushes, and the step's facts
  have step : ∀ {pd : Declaration} {ds : List Declaration} {E E₁ : Env} {L : List Declaration},
      E₁ = E.pushDelta (declConstants pd) (declTables pd) → E = streamEnv L →
      PushChain E (mkFEnv E₁) → PushChain E₁ (mkFEnv Ef) → NodupNames E →
      E₁ = streamEnv (L ++ [pd]) ∧ NodupNames E₁ ∧
      (∀ x ci, E₁.find? x = some ci → Ef.find? x = some ci) ∧
      (∀ x, (E₁.find? x).isSome = true → Ef.findTable? x = E₁.findTable? x) ∧
      (∀ x ci, E.find? x = some ci → E₁.find? x = some ci) ∧
      (∀ x, (E.find? x).isSome = true → E₁.findTable? x = E.findTable? x) ∧
      (∀ x, (E₁.find? x).isSome = true → (E.find? x).isSome = false →
        ∃ c ∈ declConstants pd, c.name = x) ∧
      ∀ c ∈ declConstants pd, Ef.find? c.name = some c := by
    intro pd ds E E₁ L h₁ hL hch1 hchR hnd
    have hE₁ : E₁ = streamEnv (L ++ [pd]) := by rw [h₁, ← streamEnv_append, hL]; rfl
    have hnd₁ : NodupNames E₁ := hch1.2.2.1 hnd
    have hEF : ∀ x ci, E₁.find? x = some ci → Ef.find? x = some ci := fun x ci h => by
      have := pushChain_find_old hchR (x := x) (by rw [h]; rfl)
      rw [mkFEnv_env] at this
      rw [this, h]
    refine ⟨hE₁, hnd₁, hEF, fun x h => ?_, fun x ci h => ?_, fun x h => ?_, fun x hx hxo => ?_,
      fun c hc => ?_⟩
    · have := pushChain_table_old hchR h; rwa [mkFEnv_env] at this
    · have := pushChain_find_old hch1 (x := x) (by rw [h]; rfl)
      rw [mkFEnv_env] at this
      rw [this, h]
    · have := pushChain_table_old hch1 h; rwa [mkFEnv_env] at this
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hx
      have hm := Env.find?_mem hc
      rw [h₁] at hm
      simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at hm
      rcases hm with hm | hm
      · exact ⟨c, hm, Env.find?_name hc⟩
      · exfalso
        have : (E.find? c.name).isSome = true := find?_isSome_of_mem' hm
        rw [Env.find?_name hc] at this
        rw [this] at hxo; exact nomatch hxo
    · refine hEF _ _ ?_
      rw [hE₁]
      exact streamEnv_find?_of_mem (hE₁ ▸ hnd₁) (List.mem_append_right _ List.mem_cons_self) hc
  induction hrun with
  | nil E =>
    intro hq _ L _ _ _ mp hcov _ _
    subst hq
    exact ⟨mp, hcov⟩
  | @solved pd cv ds E E' hj hb hwhy hrunV rest ih =>
    intro hq hmat L hL hnd hscE mp hcov hN hagree
    obtain ⟨hcs, htbs⟩ := justifiable_constants hj
    obtain ⟨hwf₂, hsc₂⟩ := solved_scoped hj mp.wf hscE hrunV
    have h₁ : (⟨.axiomInfo cv :: E.consts, E.tables⟩ : Env) =
        E.pushDelta (declConstants pd) (declTables pd) := by rw [hcs, htbs]; rfl
    have hch : PushChain E (mkFEnv ⟨.axiomInfo cv :: E.consts, E.tables⟩) :=
      (SolvedRun.solved (allow := false) (pins := pins) hj hb hwhy hrunV (.nil _)).keep
    obtain ⟨hE₁, hnd₁, hEF, hEFt, hEE₁, hEE₁t, hnew, hst⟩ := step (ds := ds) h₁ hL hch (hq ▸ rest.keep) hnd
    have hEf := hst (.axiomInfo cv) (by rw [hcs]; exact List.mem_singleton_self _)
    obtain ⟨mp', hrel, hcov', hN', hleaf⟩ := justStep hJ mp hcov hN mS hPLS hagree
      (fun x ci h => hEF x ci (hEE₁ x ci h))
      (fun x h => (hEFt x (by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
        rw [hEE₁ x c hc]; rfl)).trans (hEE₁t x h))
      hj hwhy hb hrunV hwf₂ hEf
    refine ih hq (fun pd' h => hmat pd' (List.mem_cons_of_mem _ h)) hE₁ hnd₁ hsc₂ mp' hcov' hN'
      fun x hx hsx => ?_
    by_cases hxo : (E.find? x).isSome = true
    · rw [← hrel x hxo]; exact hagree x hxo hsx
    · obtain ⟨c, hc, hcn⟩ := hnew x hx (by simpa using hxo)
      rw [hcs, List.mem_singleton] at hc
      subst hc
      have hx : cv.name = x := hcn
      subst hx
      exact hleaf hsx
  | @own pd ds E E₁ E' hj hF rest ih =>
    intro hq hmat L hL hnd hscE mp hcov hN hagree
    have hmat₁ := hmat pd List.mem_cons_self
    have hmatR : ∀ pd ∈ ds, _ := fun pd' h => hmat pd' (List.mem_cons_of_mem _ h)
    have hch : PushChain E (mkFEnv E₁) :=
      (SolvedRun.own (allow := false) (J := JS) hj hF (.nil _)).keep
    obtain ⟨hE₁, hnd₁, hEF, hEFt, hEE₁, hEE₁t, hnew, hst⟩ :=
      step (ds := ds) (checkDecl_pushes hF) hL hch (hq ▸ rest.keep) hnd
    have hscE₁ : Scoped E₁ :=
      checkDecl_scoped mp.wf hscE hF (checkDecl_pushes hF) (checkDecl_fresh hF).2
    obtain ⟨⟨mReg, hleafReg, hcovReg, -⟩, hNReg⟩ := declStepS hind mp hcov hN
      (checkDeclRun_ofEnvFactsK hF) (checkDecl_fresh hF).2 (checkDecl_new hF)
      (checkDecl_pushes hF) (fun h => nomatch h)
    by_cases hsh : ∃ c ∈ declConstants pd, Shared JS Ef c.name
    · obtain ⟨c, hc, hsc⟩ := hsh
      have hall : ∀ x, (E₁.find? x).isSome = true → (E.find? x).isSome = false →
          Shared JS Ef x := by
        intro x hx hxo
        obtain ⟨c', hc', rfl⟩ := hnew x hx hxo
        exact record_shared hmat₁ hst hc hc' hsc
      have htE : ∀ t ∈ E.tables, E.findTable? t.structName = some t ∧
          ∃ cv caps, E.find? t.structName = some (.indInfo cv caps) := by
        subst hL; exact fun t ht => stream_tables_mem hnd ht
      have hnd₁' : NodupNames (streamEnv (L ++ [pd])) := by rw [← hE₁]; exact hnd₁
      have htC : ∀ t ∈ E₁.tables, E₁.findTable? t.structName = some t ∧
          ∃ cv caps, E₁.find? t.structName = some (.indInfo cv caps) := by
        rw [hE₁]; exact fun t ht => stream_tables_mem hnd₁' ht
      obtain ⟨mp', hcov', hN', hold', hnew'⟩ := sharedStep (C := E₁) hJ mp hcov hN mS hcovS
        hNS hagree hEE₁ hEE₁t hEF hEFt hall hnd₁ hscE.entryScopedP hscE₁.entryScopedP
        (fun d cv caps h x hx => by subst hL; exact stream_ctors hnd h x hx)
        (fun d cv caps h x hx => by rw [hE₁] at h ⊢; exact stream_ctors hnd₁' h x hx)
        htC htE htS
      refine ih hq hmatR hE₁ hnd₁ hscE₁ mp' hcov' hN' fun x hx hsx => ?_
      by_cases hxo : (E.find? x).isSome = true
      · rw [hold' x hxo]; exact hagree x hxo hsx
      · exact hnew' x hx (by simpa using hxo)
    · refine ih hq hmatR hE₁ hnd₁ hscE₁ mReg hcovReg hNReg fun x hx hsx => ?_
      by_cases hxo : (E.find? x).isSome = true
      · rw [← hleafReg x hxo]; exact hagree x hxo hsx
      · obtain ⟨c, hc, rfl⟩ := hnew x hx (by simpa using hxo)
        exact absurd ⟨c, hc, hsx⟩ hsh

end ConLeche.Model.Solution
