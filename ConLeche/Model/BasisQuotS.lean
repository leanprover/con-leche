module

public import ConLeche.Model.BasisQuotRowsS

public section

/-!
# The `Quot` block on values (task NOTERM, L4)

`Model/BasisQuot.lean` on values.  Each quotient slot is its own cons (`DeclQuotRun`), on the
slots its type mentions (`quotPredsOk`); its leaf is its pinned value (`pinnedValS`): `quotV`,
`quotMkV`, `quotLiftV`, the point for `Quot.ind` and `Quot.sound`.  The leaves it reads of the
prefix — `Quot`, `Quot.mk` as their pinned values, `Eq` as the equation's truth value — come off
`basis_pinned` and `eq_law` (`quotLeaf_of`, `quotMkLeaf_of`, `eqAt_of_laws`); the type law is the
stored type's evaluation (`Semantics/BasisTypesEqS.lean`) and the leaf's membership in its type
space (`SetModel/BasisTypesEq.lean`).

The two recursors' rule laws (`Quot.lift`'s and `Quot.ind`'s `.levels` rules) are
`Model/BasisQuotRowsS.lean`'s `quotLiftLawS`/`quotIndLawS`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule eqName quotName quotMkName
  quotLiftName quotIndName quotSoundName quotA quotMkA quotLiftA quotIndA quotSoundA ρ₀ σ₀
  pinnedInfo)
open ConLeche.BasisDSL (uN vN u1N)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The prefix's leaves -/

/-- A stored `Quot` is valued by its pin. -/
theorem quotLeaf_of {M : Name → List Nat → V} (hB : BasisPinnedS env M)
    (hs : (env.find? quotName).isSome = true) (u : Nat) : M quotName [u] = quotV V u := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨⟨-, -, hl⟩, -, -⟩ := hB quotName ci hf (by decide)
  exact hB.val hf (by decide) (by rw [hl]; rfl) (by simp (config := { decide := true }) [pinnedValS])

/-- A stored `Quot.mk` is valued by its pin. -/
theorem quotMkLeaf_of {M : Name → List Nat → V} (hB : BasisPinnedS env M)
    (hs : (env.find? quotMkName).isSome = true) (u : Nat) : M quotMkName [u] = quotMkV V u := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨⟨-, -, hl⟩, -, -⟩ := hB quotMkName ci hf (by decide)
  exact hB.val hf (by decide) (by rw [hl]; rfl) (by simp (config := { decide := true }) [pinnedValS])

/-! ## The leaves -/

/-- The quotient slots' leaves, positional (their pinned values). -/
@[expose] noncomputable def quotLeaf (V : Type w) [SetTheory V] (vals : List Nat) : V :=
  quotV V (vals.getD 0 0)
@[expose] noncomputable def quotMkLeaf (V : Type w) [SetTheory V] (vals : List Nat) : V :=
  quotMkV V (vals.getD 0 0)
@[expose] noncomputable def quotLiftLeaf (V : Type w) [SetTheory V] (vals : List Nat) : V :=
  quotLiftV V (vals.getD 0 0) (vals.getD 1 0)
@[expose] noncomputable def ptLeaf (V : Type w) [SetTheory V] (_vals : List Nat) : V := pt

/-! ## The collapsed rows of a basis cons (local; the sibling `Model/BasisStepS` has the general
form) -/

/-- **The laws at a basis cons off `Nat` and `Eq`**: every row is the transport but the ones
carried in (`ConsOthersS`), the new recursor's rules (`hrec`) and the pinned head (`hpin`). -/
theorem basisConsLawsS (m : EnvModelS V env) {c₀ : ConstantInfo} {A : List Nat → V}
    (hfresh : env.find? c₀.name = none)
    (ho : ConsOthersS env (env.consC c₀) (MWith m.M c₀.name A))
    (hnN : c₀.name ≠ ConLeche.natName) (hnZ : c₀.name ≠ ConLeche.natZeroName)
    (hnS : c₀.name ≠ ConLeche.natSuccName) (hnE : c₀.name ≠ eqName)
    (hred : (∀ cv, c₀ ≠ .axiomInfo cv) ∨ c₀.name ∉ ConLeche.reduceOpNames)
    (hctors : ∀ cvR mI rP isK rules, c₀ = .recInfo cvR mI rP isK rules → ∀ r ∈ rules,
      ∃ cvj cnP cnF T, env.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T))
    (hrec : RecRulesS (env.consC c₀) (MWith m.M c₀.name A))
    (hpin : ConLeche.reservedBasisNames.contains c₀.name = true →
      ConLeche.Verify.PinCopy c₀ (pinnedInfo c₀.name) ∧
      ConLeche.Verify.PinLinked (env.consC c₀) c₀.name c₀ ∧
      ∀ (vals : List Nat) (x : V), vals.length = c₀.toConstantVal.levelParams.length →
        pinnedValS c₀.name vals = some x → MWith m.M c₀.name A c₀.name vals = x) :
    EnvLawsS V (env.consC c₀) (MWith m.M c₀.name A) := by
  have hag := agreeOn_MWith (M := m.M) A hfresh
  exact ⟨ConLeche.Verify.ProjOkT.cons m.laws.proj_ok m.wf hfresh,
    ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh hctors,
    natHeadsS_cons_offNat m.laws.nat_heads hag hnN hnZ hnS, ho.nat_ops, ho.div_mod,
    eqLawS_cons_fresh m.laws.eq_law hag hnE, hrec,
    reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag hred, ho.tower_ok,
    basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag hpin⟩

/-- The head value clause at a reserved slot whose leaf is its pinned value. -/
theorem pinnedHead {M : Name → List Nat → V} {n : Name} {A : List Nat → V}
    (hA : ∀ vals x, pinnedValS n vals = some x → A vals = x) :
    ∀ (vals : List Nat) (x : V), pinnedValS n vals = some x → MWith M n A n vals = x :=
  fun vals x hp => by rw [MWith_self]; exact hA vals x hp

/-- The one-level slot's level value. -/
theorem assign_one (u : Nat) : Level.assign [uN] [u] uN = u := by simp [Level.assign]

/-! ## `Quot` -/

theorem extendQuotS (m : EnvModelS V env) (hfresh : env.find? quotName = none)
    (hwf : EnvWF (env.consC quotA))
    (ho : ConsOthersS env (env.consC quotA) (MWith m.M quotName (quotLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC quotA) (MWith m.M quotName (quotLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC quotA), m'.M = MWith m.M quotName (quotLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (quotLeaf V) hfresh
  refine ⟨m.consS hwf hag ?_ (DefnS.of_not_defn fun _ _ _ h => nomatch h)
    (basisConsLawsS m hfresh ho (by decide) (by decide) (by decide) (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (recRulesS_cons_nonrec (fun _ _ _ _ _ h => nomatch h) ho.rec_old)
      fun _ => ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ h => nomatch h), fun vals x _ hp =>
        pinnedHead (fun vals x hp => by
          simp (config := { decide := true }) [pinnedValS] at hp
          exact hp ▸ rfl) vals x hp⟩) hlfp, rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    refine ⟨WD_quotA_type _ _ σ₀ ρ₀, ?_⟩
    show MWith m.M quotName (quotLeaf V) quotName [u] ∈ˢ eval _ (Level.assign [uN] [u]) σ₀ ρ₀
      quotA.toConstantVal.type
    rw [eval_quotA_type, assign_one, MWith_self]
    exact quotV_mem V u

/-! ## `Quot.mk` -/

theorem extendQuotMkS (m : EnvModelS V env) (hfresh : env.find? quotMkName = none)
    (hQs : (env.find? quotName).isSome = true) (hwf : EnvWF (env.consC quotMkA))
    (ho : ConsOthersS env (env.consC quotMkA) (MWith m.M quotMkName (quotMkLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC quotMkA) (MWith m.M quotMkName (quotMkLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC quotMkA), m'.M = MWith m.M quotMkName (quotMkLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (quotMkLeaf V) hfresh
  have hQ : ∀ u, MWith m.M quotMkName (quotMkLeaf V) quotName [u] = quotV V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hQs u
  refine ⟨m.consS hwf hag ?_ (DefnS.of_not_defn fun _ _ _ h => nomatch h)
    (basisConsLawsS m hfresh ho (by decide) (by decide) (by decide) (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (recRulesS_cons_nonrec (fun _ _ _ _ _ h => nomatch h) ho.rec_old)
      fun _ => ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ h => nomatch h), fun vals x _ hp =>
        pinnedHead (fun vals x hp => by
          simp (config := { decide := true }) [pinnedValS] at hp
          exact hp ▸ rfl) vals x hp⟩) hlfp, rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hQ' := hQ (Level.assign [uN] [u] uN)
    refine ⟨WD_quotMkA_type σ₀ ρ₀ hQ', ?_⟩
    show MWith m.M quotMkName (quotMkLeaf V) quotMkName [u] ∈ˢ eval _ (Level.assign [uN] [u]) σ₀ ρ₀
      quotMkA.toConstantVal.type
    rw [eval_quotMkA_type σ₀ ρ₀ hQ', assign_one, MWith_self]
    exact quotMkV_mem V u

/-! ## `Quot.lift` -/

theorem extendQuotLiftS (m : EnvModelS V env) (hfresh : env.find? quotLiftName = none)
    (hEs : (env.find? eqName).isSome = true) (hQs : (env.find? quotName).isSome = true)
    {cvM : ConstantVal} {nPM nFM : Nat} {iTM : Name}
    (hMk : env.find? quotMkName = some (.ctorInfo cvM nPM nFM iTM))
    (hwf : EnvWF (env.consC quotLiftA))
    (ho : ConsOthersS env (env.consC quotLiftA) (MWith m.M quotLiftName (quotLiftLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks,
      LfpOkS (env.consC quotLiftA) (MWith m.M quotLiftName (quotLiftLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC quotLiftA), m'.M = MWith m.M quotLiftName (quotLiftLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (quotLiftLeaf V) hfresh
  have hQ : ∀ u, MWith m.M quotLiftName (quotLiftLeaf V) quotName [u] = quotV V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hQs u
  have hE : ∀ u, EqAt (MWith m.M quotLiftName (quotLiftLeaf V)) u := fun u A a b hA ha hb => by
    rw [MWith_ne _ _ (by decide)]
    exact eqAt_of_laws m.laws.eq_law m.laws.basis_pinned hEs u A a b hA ha hb
  have hMs : (env.find? quotMkName).isSome = true := by rw [hMk]; rfl
  have hMv : ∀ u, MWith m.M quotLiftName (quotLiftLeaf V) quotMkName [u] = quotMkV V u :=
    fun u => by rw [MWith_ne _ _ (by decide)]; exact quotMkLeaf_of m.laws.basis_pinned hMs u
  obtain ⟨q, hfQ⟩ := quotStoredS m.laws.basis_pinned hQs
  obtain ⟨x, hfM⟩ := quotMkStoredS m.laws.basis_pinned hMs
  have hrow := fun φ => quotLiftLawS (env := env.consC quotLiftA) hQ hMv hE
    (fun u v => by rw [MWith_self]; rfl) (by rw [find?_consC_ne (by decide)]; exact hfQ)
    (by rw [find?_consC_ne (by decide)]; exact hfM) φ
  refine ⟨m.consS hwf hag ?_ (DefnS.of_not_defn fun _ _ _ h => nomatch h)
    (basisConsLawsS m hfresh ho (by decide) (by decide) (by decide) (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ heq r hr => by
        injection heq with _ _ _ _ h4
        rw [← h4] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨_, _, _, _, hMk⟩
        · exact nomatch hr')
      (recRulesS_cons_rec ConLeche.Semantics.quotLiftA_eq ho.rec_old fun φ rl hrl => by
        rcases List.mem_cons.mp hrl with rfl | hr'
        · exact hrow φ
        · exact nomatch hr')
      fun _ => ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ hci rl hrl hpl _ _ _ _ _ _ _ => by
          injection hci with _ _ _ _ h5
          rw [← h5] at hrl
          rcases List.mem_cons.mp hrl with rfl | hr'
          · exact nomatch hpl
          · exact nomatch hr'), fun vals x _ hp =>
        pinnedHead (fun vals x hp => by
          simp (config := { decide := true }) [pinnedValS] at hp
          exact hp ▸ rfl) vals x hp⟩) hlfp, rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u, v], _ =>
    have hne : uN ≠ vN := by decide
    have hu : Level.assign [uN, vN] [u, v] uN = u := by simp [Level.assign]
    have hv : Level.assign [uN, vN] [u, v] vN = v := by simp [Level.assign, hne]
    have hQ' := hQ (Level.assign [uN, vN] [u, v] uN)
    have hE' := hE (Level.assign [uN, vN] [u, v] vN)
    refine ⟨WD_quotLiftA_type σ₀ ρ₀ hQ' hE', ?_⟩
    show MWith m.M quotLiftName (quotLiftLeaf V) quotLiftName [u, v] ∈ˢ
      eval _ (Level.assign [uN, vN] [u, v]) σ₀ ρ₀ quotLiftA.toConstantVal.type
    rw [eval_quotLiftA_type σ₀ ρ₀ hQ' hE', hu, hv, MWith_self]
    exact quotLiftV_mem' V u v

/-! ## `Quot.ind` -/

theorem extendQuotIndS (m : EnvModelS V env) (hfresh : env.find? quotIndName = none)
    (hQs : (env.find? quotName).isSome = true)
    {cvM : ConstantVal} {nPM nFM : Nat} {iTM : Name}
    (hMk : env.find? quotMkName = some (.ctorInfo cvM nPM nFM iTM))
    (hwf : EnvWF (env.consC quotIndA))
    (ho : ConsOthersS env (env.consC quotIndA) (MWith m.M quotIndName (ptLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC quotIndA) (MWith m.M quotIndName (ptLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC quotIndA), m'.M = MWith m.M quotIndName (ptLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (ptLeaf V) hfresh
  have hMs : (env.find? quotMkName).isSome = true := by rw [hMk]; rfl
  have hQ : ∀ u, MWith m.M quotIndName (ptLeaf V) quotName [u] = quotV V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hQs u
  have hM : ∀ u, MWith m.M quotIndName (ptLeaf V) quotMkName [u] = quotMkV V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact quotMkLeaf_of m.laws.basis_pinned hMs u
  obtain ⟨q, hfQ⟩ := quotStoredS m.laws.basis_pinned hQs
  obtain ⟨x, hfM⟩ := quotMkStoredS m.laws.basis_pinned hMs
  have hrow := fun φ => quotIndLawS (env := env.consC quotIndA) hQ hM
    (fun vals => by rw [MWith_self]; rfl) (by rw [find?_consC_ne (by decide)]; exact hfQ)
    (by rw [find?_consC_ne (by decide)]; exact hfM) φ
  refine ⟨m.consS hwf hag ?_ (DefnS.of_not_defn fun _ _ _ h => nomatch h)
    (basisConsLawsS m hfresh ho (by decide) (by decide) (by decide) (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ heq r hr => by
        injection heq with _ _ _ _ h4
        rw [← h4] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨_, _, _, _, hMk⟩
        · exact nomatch hr')
      (recRulesS_cons_rec ConLeche.Semantics.quotIndA_eq ho.rec_old fun φ rl hrl => by
        rcases List.mem_cons.mp hrl with rfl | hr'
        · exact hrow φ
        · exact nomatch hr')
      fun _ => ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ hci rl hrl hpl _ _ _ _ _ _ _ => by
          injection hci with _ _ _ _ h5
          rw [← h5] at hrl
          rcases List.mem_cons.mp hrl with rfl | hr'
          · exact nomatch hpl
          · exact nomatch hr'), fun vals x _ hp =>
        pinnedHead (fun vals x hp => by
          simp (config := { decide := true }) [pinnedValS] at hp
          exact hp ▸ rfl) vals x hp⟩) hlfp, rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hQ' := hQ (Level.assign [uN] [u] uN)
    have hM' := hM (Level.assign [uN] [u] uN)
    refine ⟨WD_quotIndA_type σ₀ ρ₀ hQ' hM', ?_⟩
    show MWith m.M quotIndName (ptLeaf V) quotIndName [u] ∈ˢ
      eval _ (Level.assign [uN] [u]) σ₀ ρ₀ quotIndA.toConstantVal.type
    rw [eval_quotIndA_type σ₀ ρ₀ hQ' hM', assign_one, MWith_self]
    exact pt_mem_quotIndTyV V u

/-! ## `Quot.sound` -/

theorem extendQuotSoundS (m : EnvModelS V env) (hfresh : env.find? quotSoundName = none)
    (hEs : (env.find? eqName).isSome = true) (hQs : (env.find? quotName).isSome = true)
    (hMs : (env.find? quotMkName).isSome = true)
    (hwf : EnvWF (env.consC quotSoundA))
    (ho : ConsOthersS env (env.consC quotSoundA) (MWith m.M quotSoundName (ptLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks,
      LfpOkS (env.consC quotSoundA) (MWith m.M quotSoundName (ptLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC quotSoundA), m'.M = MWith m.M quotSoundName (ptLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (ptLeaf V) hfresh
  have hQ : ∀ u, MWith m.M quotSoundName (ptLeaf V) quotName [u] = quotV V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hQs u
  have hM : ∀ u, MWith m.M quotSoundName (ptLeaf V) quotMkName [u] = quotMkV V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact quotMkLeaf_of m.laws.basis_pinned hMs u
  have hE : ∀ u, EqAt (MWith m.M quotSoundName (ptLeaf V)) u := fun u A a b hA ha hb => by
    rw [MWith_ne _ _ (by decide)]
    exact eqAt_of_laws m.laws.eq_law m.laws.basis_pinned hEs u A a b hA ha hb
  refine ⟨m.consS hwf hag ?_ (DefnS.of_not_defn fun _ _ _ h => nomatch h)
    (basisConsLawsS m hfresh ho (by decide) (by decide) (by decide) (by decide)
      (Or.inr (by decide)) (fun _ _ _ _ _ h => nomatch h)
      (recRulesS_cons_nonrec (fun _ _ _ _ _ h => nomatch h) ho.rec_old)
      fun _ => ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ h => nomatch h), fun vals x _ hp =>
        pinnedHead (fun vals x hp => by
          simp (config := { decide := true }) [pinnedValS] at hp
          exact hp ▸ rfl) vals x hp⟩) hlfp, rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hQ' := hQ (Level.assign [uN] [u] uN)
    have hM' := hM (Level.assign [uN] [u] uN)
    have hE' := hE (Level.assign [uN] [u] uN)
    refine ⟨WD_quotSoundA_type σ₀ ρ₀ hQ' hM' hE', ?_⟩
    show MWith m.M quotSoundName (ptLeaf V) quotSoundName [u] ∈ˢ
      eval _ (Level.assign [uN] [u]) σ₀ ρ₀ quotSoundA.toConstantVal.type
    rw [eval_quotSoundA_type σ₀ ρ₀ hQ' hM' hE', assign_one, MWith_self]
    exact pt_mem_quotSoundTyV V u

/-! ## The dispatcher -/

/-- The quotient slots' leaves. -/
@[expose] noncomputable def quotLeafK (V : Type w) [SetTheory V] : ConLeche.QuotKind → List Nat → V
  | .type => quotLeaf V
  | .ctor => quotMkLeaf V
  | .lift => quotLiftLeaf V
  | .ind => ptLeaf V
  | .sound => ptLeaf V

/-- **A quotient slot's pin on values** (`declQuotPB`), on the slots it needs, at whatever names
they are stored; the extension's laws the block does not establish and the recorded blocks'
clauses are carried in. -/
theorem declQuotS {k : ConLeche.QuotKind} (m : EnvModelS V env)
    (hp : ConLeche.quotPredsOk env.find? k = true)
    (hfr : (env.find? (ConLeche.quotPin k).name).isNone = true)
    (ho : ConsOthersS env (env.consC (ConLeche.quotPin k))
      (MWith m.M (ConLeche.quotPin k).name (quotLeafK V k)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC (ConLeche.quotPin k))
      (MWith m.M (ConLeche.quotPin k).name (quotLeafK V k)) D) :
    ∃ m' : EnvModelS V (env.consC (ConLeche.quotPin k)),
      m'.M = MWith m.M (ConLeche.quotPin k).name (quotLeafK V k) ∧
        m'.lfpBlocks = m.lfpBlocks := by
  have hcons : ∀ {c₀ : ConstantInfo} {n : Name} {ci : ConstantInfo}, ¬ c₀.name = n →
      env.find? n = some ci → (env.consC c₀).find? n = some ci :=
    fun hne hf => by rw [find?_consC_ne hne]; exact hf
  cases k with
  | type =>
    have hf1 : env.find? quotA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf1 : EnvWF ⟨quotA :: env.consts, env.tables⟩ :=
      EnvWF.cons (by decide) m.wf ⟨rfl, rfl, rfl, rfl,
        (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
          (by intro _ _ h hn; cases h; exact nomatch hn)
    exact extendQuotS m hf1 hwf1 ho hlfp
  | ctor =>
    obtain ⟨q, hQ⟩ := quotStoredS m.laws.basis_pinned hp
    have hf2 : env.find? quotMkA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf2 : EnvWF (env.consC quotMkA) := by
      refine EnvWF.cons (by decide) m.wf ⟨rfl, rfl, ?_, rfl,
        (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
        (hk := CtorWF.of_head rfl)
      show Expr.constsResolve _ quotMkA.toConstantVal.type = true
      have hf : (env.consC quotMkA : Env).find? quotName = some (quotA.atLps [q]) :=
        hcons (by decide) hQ
      rw [show quotMkA.toConstantVal.type
        = Expr.forallE (.sort (.param uN))
            (Expr.forallE
              (Expr.forallE (.bvar 0)
                (Expr.forallE (.bvar 1) (.sort .zero)))
              (Expr.forallE (.bvar 1)
                (.app (.app (.const quotName [.param uN]) (.bvar 2))
                  (.bvar 1)))) from rfl]
      simp [Expr.constsResolve, hf]
    exact extendQuotMkS m hf2 hp hwf2 ho hlfp
  | lift =>
    simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp
    obtain ⟨⟨hEs, hQs⟩, hMs⟩ := hp
    have hE : ConLeche.Verify.EqStored env := m.laws.basis_pinned.eqStored hEs
    obtain ⟨q, hQ⟩ := quotStoredS m.laws.basis_pinned hQs
    obtain ⟨x, hM⟩ := quotMkStoredS m.laws.basis_pinned hMs
    obtain ⟨ciE, hfE0, hlE⟩ := hE
    have hf3 : env.find? quotLiftA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf3 : EnvWF (env.consC quotLiftA) := by
      have hfQ : (env.consC quotLiftA : Env).find? quotName = some (quotA.atLps [q]) :=
        hcons (by decide) hQ
      have hfE : (env.consC quotLiftA : Env).find? eqName = some ciE :=
        hcons (by decide) hfE0
      refine EnvWF.cons (by decide) m.wf ⟨rfl, rfl, ?_, rfl,
        (fun _ _ _ heq => nomatch heq), ?_⟩ (hr := ruleWF_of_recRulesBindB (by decide))
      · show Expr.constsResolve _ quotLiftA.toConstantVal.type = true
        rw [show quotLiftA.toConstantVal.type
            = Expr.forallE (.sort (.param uN))
                (Expr.forallE
                  (Expr.forallE (.bvar 0)
                    (Expr.forallE (.bvar 1) (.sort .zero)))
                  (Expr.forallE
                    (.sort (.param vN))
                    (Expr.forallE
                      (Expr.forallE (.bvar 2)
                        (.bvar 1))
                      (Expr.forallE
                        (Expr.forallE (.bvar 3)
                          (Expr.forallE (.bvar 4)
                            (Expr.forallE
                              (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                              (.app (.app (.app
                                (.const eqName [.param vN]) (.bvar 4))
                                (.app (.bvar 3) (.bvar 2)))
                                (.app (.bvar 3) (.bvar 1))))))
                        (Expr.forallE
                          (.app (.app (.const quotName [.param uN])
                            (.bvar 4)) (.bvar 3))
                          (.bvar 3)))))) from rfl]
        simp [Expr.constsResolve, hfQ, hfE]
      · intro cv mI rP isK rules heq
        injection heq with h1' _ _ _ h4'
        subst h1'; subst h4'
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨rfl, rfl, by
            show Expr.constsResolve _ (RecRule.rhs ConLeche.Semantics.quotLiftRule) = true
            simp [Expr.constsResolve, ConLeche.Semantics.quotLiftRule, hfE], rfl,
            fun lvls pins heqf => nomatch heqf⟩
        · exact nomatch hr'
    exact extendQuotLiftS m hf3 hEs hQs hM hwf3 ho hlfp
  | ind =>
    simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp
    obtain ⟨q, hQ⟩ := quotStoredS m.laws.basis_pinned hp.1
    obtain ⟨x, hM⟩ := quotMkStoredS m.laws.basis_pinned hp.2
    have hf4 : env.find? quotIndA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf4 : EnvWF (env.consC quotIndA) := by
      have hfQ : (env.consC quotIndA : Env).find? quotName = some (quotA.atLps [q]) :=
        hcons (by decide) hQ
      have hfM : (env.consC quotIndA : Env).find? quotMkName = some (quotMkA.atLps [x]) :=
        hcons (by decide) hM
      refine EnvWF.cons (by decide) m.wf ⟨rfl, rfl, ?_, rfl,
        (fun _ _ _ heq => nomatch heq), ?_⟩ (hr := ruleWF_of_recRulesBindB (by decide))
      · show Expr.constsResolve _ quotIndA.toConstantVal.type = true
        rw [show quotIndA.toConstantVal.type
            = Expr.forallE (.sort (.param uN))
                (Expr.forallE
                  (Expr.forallE (.bvar 0)
                    (Expr.forallE (.bvar 1) (.sort .zero)))
                  (Expr.forallE
                    (Expr.forallE
                      (.app (.app (.const quotName [.param uN]) (.bvar 1))
                        (.bvar 0)) (.sort .zero))
                    (Expr.forallE
                      (Expr.forallE (.bvar 2)
                        (.app (.bvar 1)
                          (.app (.app (.app
                            (.const quotMkName [.param uN])
                            (.bvar 3)) (.bvar 2)) (.bvar 0))))
                      (Expr.forallE
                        (.app (.app (.const quotName [.param uN])
                          (.bvar 3)) (.bvar 2))
                        (.app (.bvar 2) (.bvar 0)))))) from rfl]
        simp [Expr.constsResolve, hfQ, hfM]
      · intro cv mI rP isK rules heq
        injection heq with h1' _ _ _ h4'
        subst h1'; subst h4'
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨rfl, rfl, by
            show Expr.constsResolve _ (RecRule.rhs ConLeche.Semantics.quotIndRule) = true
            simp [Expr.constsResolve, ConLeche.Semantics.quotIndRule, hfQ, hfM], rfl,
            fun lvls pins heqf => nomatch heqf⟩
        · exact nomatch hr'
    exact extendQuotIndS m hf4 hp.1 hM hwf4 ho hlfp
  | sound =>
    simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp
    obtain ⟨⟨hEs, hQs⟩, hMs⟩ := hp
    have hE : ConLeche.Verify.EqStored env := m.laws.basis_pinned.eqStored hEs
    obtain ⟨q, hQ⟩ := quotStoredS m.laws.basis_pinned hQs
    obtain ⟨x, hM⟩ := quotMkStoredS m.laws.basis_pinned hMs
    obtain ⟨ciE, hfE0, hlE⟩ := hE
    have hf5 : env.find? quotSoundA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf5 : EnvWF (env.consC quotSoundA) := by
      have hfQ : (env.consC quotSoundA : Env).find? quotName = some (quotA.atLps [q]) :=
        hcons (by decide) hQ
      have hfM : (env.consC quotSoundA : Env).find? quotMkName = some (quotMkA.atLps [x]) :=
        hcons (by decide) hM
      have hfE : (env.consC quotSoundA : Env).find? eqName = some ciE :=
        hcons (by decide) hfE0
      refine EnvWF.cons (by decide) m.wf ⟨rfl, rfl, ?_, rfl,
        (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
          (IndWF.of_not_ind (by intro _ _ h; cases h))
      show Expr.constsResolve _ quotSoundA.toConstantVal.type = true
      rw [show quotSoundA.toConstantVal.type
          = Expr.forallE (.sort (.param uN))
              (Expr.forallE
                (Expr.forallE (.bvar 0)
                  (Expr.forallE (.bvar 1) (.sort .zero)))
                (Expr.forallE (.bvar 1)
                  (Expr.forallE (.bvar 2)
                    (Expr.forallE
                      (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                      (.app (.app (.app (.const eqName [.param uN])
                        (.app (.app (.const quotName [.param uN])
                          (.bvar 4)) (.bvar 3)))
                        (.app (.app (.app
                          (.const quotMkName [.param uN])
                          (.bvar 4)) (.bvar 3)) (.bvar 2)))
                        (.app (.app (.app
                          (.const quotMkName [.param uN])
                          (.bvar 4)) (.bvar 3)) (.bvar 1))))))) from rfl]
      simp [Expr.constsResolve, hfQ, hfM, hfE]
    exact extendQuotSoundS m hf5 hEs hQs hMs hwf5 ho hlfp


end ConLeche.Model
