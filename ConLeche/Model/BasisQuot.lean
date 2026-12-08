module

public import ConLeche.Model.BasisQuotRows

public section

/-!
# The `Quot` block on values (task NOTERM, L4)

`Model/BasisQuot.lean` on values.  Each quotient slot is its own cons (`DeclQuotRun`), on the
slots its type mentions (`quotPredsOk`); its leaf is its pinned value (`pinnedVal`): `quotV`,
`quotMkV`, `quotLiftV`, the point for `Quot.ind` and `Quot.sound`, each building the quotient at the
stored `Quot`'s construction level (`qcl lf`, `lf` the form `Quot` is stored in: the released one,
or the lifted one of lean4#15023).  `Quot` and `Quot.sound` are installed in the form their records
declare, the other three read the stored `Quot`'s (`QuotForm`).  The leaves it reads of the
prefix — `Quot`, `Quot.mk` as their pinned values, `Eq` as the equation's truth value — come off
`basis_pinned` and `eq_law` (`quotLeaf_of`, `quotMkLeaf_of`, `eqAt_of_laws`); the type law is the
stored type's evaluation (`Semantics/BasisTypesEq.lean`) and the leaf's membership in its type
space (`SetModel/BasisTypesEq.lean`).

The two recursors' rule laws (`Quot.lift`'s and `Quot.ind`'s `.levels` rules) are
`Model/BasisQuotRows.lean`'s `quotLiftLaw`/`quotIndLaw`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule eqName quotName quotMkName
  quotLiftName quotIndName quotSoundName quotAOf quotMkA quotLiftA quotIndA quotSoundAOf quotSortOf
  ρ₀ σ₀ pinnedInfo pinnedInfoAt)
open ConLeche.Verify (PinCopy QuotForm pinFormOf)
open ConLeche.BasisDSL (uN vN u1N)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env} {lf : Bool}

/-! ## The stored `Quot`'s form -/

/-- **The stored `Quot`'s form is its own**: a copy of the pin in one form is no copy of the
other. -/
theorem quotForm_of_copy {b b' : Bool} {q : Name}
    (h : PinCopy ((quotAOf b').atLps [q]) (pinnedInfoAt b quotName)) : b = b' := by
  have h1 := congrArg pinFormOf h.1
  cases b <;> cases b' <;> first
    | rfl
    | (change true = false at h1; cases h1)
    | (change false = true at h1; cases h1)

/-- A stored `Quot` in a form is a copy of that form's pin. -/
theorem quotCopy_self (b : Bool) (q : Name) :
    PinCopy ((quotAOf b).atLps [q]) (pinnedInfoAt b quotName) := by
  cases b <;> exact ⟨rfl, (by show [q].Nodup; simp), rfl⟩

/-! ## The prefix's leaves -/

/-- A stored `Quot` is valued by its pin, in its form. -/
theorem quotLeaf_of {M : Name → List Nat → V} (hB : BasisPinned env M) {q : Name}
    (hf : env.find? quotName = some ((quotAOf lf).atLps [q])) (u : Nat) :
    M quotName [u] = quotV V u (qcl lf u) := by
  obtain ⟨b, hc, -, -, hv⟩ := hB quotName _ hf (by decide)
  obtain rfl := quotForm_of_copy hc
  exact hv [u] _ (by cases b <;> rfl) (by
    simp (config := { decide := true }) [pinnedValAt])

/-- A stored `Quot.mk` is valued by its pin, in the stored `Quot`'s form. -/
theorem quotMkLeaf_of {M : Name → List Nat → V} (hB : BasisPinned env M) {q : Name}
    (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q]))
    (hs : (env.find? quotMkName).isSome = true) (u : Nat) :
    M quotMkName [u] = quotMkV V u (qcl lf u) := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨b, ⟨-, -, hl⟩, hqf, -, hv⟩ := hB quotMkName ci hf (by decide)
  obtain ⟨ciQ, hQ', hcQ⟩ := hqf (by decide)
  rw [hfQ] at hQ'
  cases Option.some.inj hQ'
  obtain rfl := quotForm_of_copy hcQ
  exact hv [u] _ (by rw [hl]; cases b <;> rfl) (by
    simp (config := { decide := true }) [pinnedValAt])

/-! ## The leaves -/

/-- The quotient slots' leaves, positional (their pinned values in the form `lf`). -/
@[expose] noncomputable def quotLeaf (V : Type w) [SetTheory V] (lf : Bool) (vals : List Nat) : V :=
  quotV V (vals.getD 0 0) (qcl lf (vals.getD 0 0))
/-- `Quot.mk`'s leaf: its pin at its arity (one level), the point at a wrong level count
(`CtorArity`: `Quot.mk` is stored as a constructor). -/
@[expose] noncomputable def quotMkLeaf (V : Type w) [SetTheory V] (lf : Bool) : List Nat → V
  | [u] => quotMkV V u (qcl lf u)
  | _ => pt
@[expose] noncomputable def quotLiftLeaf (V : Type w) [SetTheory V] (lf : Bool) (vals : List Nat) :
    V :=
  quotLiftV V (vals.getD 0 0) (vals.getD 1 0) (qcl lf (vals.getD 0 0))
@[expose] noncomputable def ptLeaf (V : Type w) [SetTheory V] (_vals : List Nat) : V := pt

/-! ## The collapsed rows of a basis cons -/

/-- **The laws at a basis cons off `Nat` and `Eq`** (`basisLaws`, `Model/BasisStep`, with the
`Nat` heads and `Eq` transported): the new recursor's rules (`hrec`) and the pinned head
(`hpin`) are the slot's. -/
theorem basisConsLaws (K : ConsTransport V) (m : EnvModel V env) {c₀ : ConstantInfo}
    {A : List Nat → V} (hfresh : env.find? c₀.name = none) (hwf : EnvWF (env.consC c₀))
    (hop : ConLeche.natOpName c₀.name = false)
    (hnN : c₀.name ≠ ConLeche.natName) (hnZ : c₀.name ≠ ConLeche.natZeroName)
    (hnS : c₀.name ≠ ConLeche.natSuccName) (hnE : c₀.name ≠ eqName)
    (hgate : c₀.name ∉ ConLeche.ofListGateNames)
    (hred : (∀ cv, c₀ ≠ .axiomInfo cv) ∨ c₀.name ∉ ConLeche.reduceOpNames)
    (hctors : ∀ cvR mI rP isK rules, c₀ = .recInfo cvR mI rP isK rules → ∀ r ∈ rules,
      ∃ cvj cnP cnF T, env.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T))
    (hrec : RecRules (env.consC c₀) (MWith m.M c₀.name A))
    (hpin : ConLeche.reservedBasisNames.contains c₀.name = true → BasisHead env A c₀) :
    EnvLaws V (env.consC c₀) (MWith m.M c₀.name A) := by
  have hag := agreeOn_MWith (M := m.M) A hfresh
  exact basisLaws K m A hfresh hwf hop (fun _ _ _ _ => hgate) hred hctors hpin
    (natHeadsS_cons_offNat m.laws.nat_heads hag hnN hnZ hnS)
    (eqLawS_cons_fresh m.laws.eq_law hag hnE) hrec

/-- **A quotient head's entry**: a copy of its pin in the form `lf`, the stored `Quot` read in
that form, linking nothing, valued `A` wherever the pin's value is defined. -/
theorem quotHead {c₀ : ConstantInfo} {A : List Nat → V}
    (hc : PinCopy c₀ (pinnedInfoAt lf c₀.name))
    (hqf : QuotForm (env.consC c₀) c₀.name lf)
    (hnr : ∀ cv mI rP isK rules, c₀ = .recInfo cv mI rP isK rules → ∀ rl ∈ rules,
      RecRule.fire rl ≠ .plain)
    (hA : ∀ vals x, vals.length = c₀.toConstantVal.levelParams.length →
      pinnedValAt lf c₀.name vals = some x → A vals = x) :
    BasisHead env A c₀ :=
  ⟨lf, hc, hqf, fun cv mI rP isK rules hci rl hrl hpl _ _ _ _ _ _ _ =>
    absurd hpl (hnr cv mI rP isK rules hci rl hrl), hA⟩

/-- The stored `Quot` after a cons off `Quot`. -/
theorem quotForm_cons {c₀ : ConstantInfo} {q : Name} (hne : c₀.name ≠ quotName)
    (hQ : env.find? quotName = some ((quotAOf lf).atLps [q])) (n : Name) :
    QuotForm (env.consC c₀) n lf := fun _ =>
  ⟨_, by rw [find?_consC_ne hne]; exact hQ, quotCopy_self lf q⟩

/-- The one-level slot's level value. -/
theorem assign_uN (u : Nat) : Level.assign [uN] [u] uN = u := by simp [Level.assign]

/-! ## `Quot` -/

theorem extendQuot (K : ConsTransport V) (m : EnvModel V env) (lf : Bool)
    (hfresh : env.find? quotName = none) (hwf : EnvWF (env.consC (quotAOf lf))) :
    ∃ m' : EnvModel V (env.consC (quotAOf lf)), m'.M = MWith m.M quotName (quotLeaf V lf) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hn : (quotAOf lf).name = quotName := by cases lf <;> rfl
  have hfresh' : env.find? (quotAOf lf).name = none := by rw [hn]; exact hfresh
  have hag := agreeOn_MWith (M := m.M) (quotLeaf V lf) hfresh'
  have hhead : BasisHead env (quotLeaf V lf) (quotAOf lf) :=
    quotHead (lf := lf) (by rw [hn]; cases lf <;> exact ⟨rfl, by decide, rfl⟩)
      (fun _ => ⟨quotAOf lf, by rw [← hn]; exact ConLeche.Env.find?_cons_self _ _,
        by cases lf <;> exact ⟨rfl, by decide, rfl⟩⟩)
      (fun _ _ _ _ _ h => by cases lf <;> exact nomatch h) fun vals x _ hp => by
        rw [hn] at hp
        simp (config := { decide := true }) [pinnedValAt] at hp
        exact hp ▸ rfl
  refine ⟨m.consS hwf hag ?_ (Defn.of_not_defn fun _ _ _ h => by cases lf <;> exact nomatch h)
    (CtorArity.of_not_ctor fun _ _ _ _ h => by cases lf <;> exact nomatch h)
    (basisConsLaws K m hfresh' hwf (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; decide)
      (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; decide)
      (Or.inl fun _ h => by cases lf <;> exact nomatch h)
      (fun _ _ _ _ _ h => by cases lf <;> exact nomatch h)
      (recRulesS_cons_fresh K m hfresh' hwf hag fun _ _ _ _ _ h => by cases lf <;> exact nomatch h)
      fun _ => hhead) (K.lfp m hfresh' hwf hag), by rw [EnvModel.consS_M, hn], rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    refine ⟨WD_quotA_type _ _ σ₀ ρ₀ lf, ?_⟩
    show MWith m.M (quotAOf lf).name (quotLeaf V lf) (quotAOf lf).name [u] ∈ˢ
      eval _ (Level.assign [uN] [u]) σ₀ ρ₀ (quotAOf lf).toConstantVal.type
    rw [eval_quotA_type, assign_uN, MWith_self]
    exact quotV_mem V (le_qcl lf u)

/-! ## `Quot.mk` -/

theorem extendQuotMk (K : ConsTransport V) (m : EnvModel V env) {q : Name}
    (hfresh : env.find? quotMkName = none)
    (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q])) (hwf : EnvWF (env.consC quotMkA)) :
    ∃ m' : EnvModel V (env.consC quotMkA), m'.M = MWith m.M quotMkName (quotMkLeaf V lf) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (quotMkLeaf V lf) hfresh
  have hQ : ∀ u, MWith m.M quotMkName (quotMkLeaf V lf) quotName [u] = quotV V u (qcl lf u) :=
    fun u => by rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hfQ u
  refine ⟨m.consS hwf hag ?_ (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (CtorArity.of_val fun vals hl => by
      rw [show quotMkA.name = quotMkName from rfl, MWith_self]
      match vals, hl with
      | [], _ => rfl
      | _ :: _ :: _, _ => rfl
      | [_], hl => exact absurd rfl hl)
    (basisConsLaws K m hfresh hwf (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (recRulesS_cons_fresh K m hfresh hwf hag fun _ _ _ _ _ h => nomatch h)
      fun _ => quotHead (by cases lf <;> exact ⟨rfl, by decide, rfl⟩)
        (quotForm_cons (by decide) hfQ _) (fun _ _ _ _ _ h => nomatch h) fun vals x hl hp => by
        match vals, hl with
        | [_], _ =>
          simp (config := { decide := true }) [pinnedValAt] at hp
          exact hp ▸ rfl)
      (K.lfp m hfresh hwf hag), rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hQ' := hQ (Level.assign [uN] [u] uN)
    refine ⟨WD_quotMkA_type σ₀ ρ₀ hQ', ?_⟩
    show MWith m.M quotMkName (quotMkLeaf V lf) quotMkName [u] ∈ˢ
      eval _ (Level.assign [uN] [u]) σ₀ ρ₀ quotMkA.toConstantVal.type
    rw [eval_quotMkA_type σ₀ ρ₀ hQ', assign_uN, MWith_self]
    exact quotMkV_mem V (le_qcl lf u)

/-! ## `Quot.lift` -/

theorem extendQuotLift (K : ConsTransport V) (m : EnvModel V env) (hfresh : env.find? quotLiftName = none)
    (hEs : (env.find? eqName).isSome = true) {q : Name}
    (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q]))
    {cvM : ConstantVal} {nPM nFM : Nat} {iTM : Name}
    (hMk : env.find? quotMkName = some (.ctorInfo cvM nPM nFM iTM))
    (hwf : EnvWF (env.consC quotLiftA)) :
    ∃ m' : EnvModel V (env.consC quotLiftA), m'.M = MWith m.M quotLiftName (quotLiftLeaf V lf) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (quotLiftLeaf V lf) hfresh
  have hQ : ∀ u, MWith m.M quotLiftName (quotLiftLeaf V lf) quotName [u] = quotV V u (qcl lf u) :=
    fun u => by rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hfQ u
  have hE : ∀ u, EqAt (MWith m.M quotLiftName (quotLiftLeaf V lf)) u := fun u A a b hA ha hb => by
    rw [MWith_ne _ _ (by decide)]
    exact eqAt_of_laws m.laws.eq_law m.laws.basis_pinned hEs u A a b hA ha hb
  have hMs : (env.find? quotMkName).isSome = true := by rw [hMk]; rfl
  have hMv : ∀ u, MWith m.M quotLiftName (quotLiftLeaf V lf) quotMkName [u] = quotMkV V u (qcl lf u) :=
    fun u => by rw [MWith_ne _ _ (by decide)]; exact quotMkLeaf_of m.laws.basis_pinned hfQ hMs u
  obtain ⟨x, hfM⟩ := quotMkStored m.laws.basis_pinned hMs
  have hrow := fun φ => quotLiftLaw (env := env.consC quotLiftA) hQ hMv hE
    (fun u v => by rw [MWith_self]; rfl) (by rw [find?_consC_ne (by decide)]; exact hfQ)
    (by rw [find?_consC_ne (by decide)]; exact hfM) φ
  refine ⟨m.consS hwf hag ?_ (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (CtorArity.of_not_ctor fun _ _ _ _ h => nomatch h)
    (basisConsLaws K m hfresh hwf (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ heq r hr => by
        injection heq with _ _ _ _ h4
        rw [← h4] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨_, _, _, _, hMk⟩
        · exact nomatch hr')
      (recRulesS_cons K m hfresh hwf hag fun φ cv mI rP isK rules hc rl hrl => by
        have he := ConLeche.Semantics.quotLiftA_eq.symm.trans hc
        injection he with h1 h2 h3 h4 h5
        subst h1 h2 h3 h4 h5
        rcases List.mem_cons.mp hrl with rfl | hr'
        · exact hrow φ
        · exact nomatch hr')
      fun _ => quotHead (by cases lf <;> exact ⟨rfl, by decide, rfl⟩)
        (quotForm_cons (by decide) hfQ _) (fun _ _ _ _ _ hci rl hrl hpl => by
          injection hci with _ _ _ _ h5
          rw [← h5] at hrl
          rcases List.mem_cons.mp hrl with rfl | hr'
          · exact nomatch hpl
          · exact nomatch hr') fun vals x _ hp => by
          simp (config := { decide := true }) [pinnedValAt] at hp
          exact hp ▸ rfl) (K.lfp m hfresh hwf hag), rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u, v], _ =>
    have hne : uN ≠ vN := by decide
    have hu : Level.assign [uN, vN] [u, v] uN = u := by simp [Level.assign]
    have hv : Level.assign [uN, vN] [u, v] vN = v := by simp [Level.assign, hne]
    have hQ' := hQ (Level.assign [uN, vN] [u, v] uN)
    have hE' := hE (Level.assign [uN, vN] [u, v] vN)
    refine ⟨WD_quotLiftA_type σ₀ ρ₀ hQ' hE', ?_⟩
    show MWith m.M quotLiftName (quotLiftLeaf V lf) quotLiftName [u, v] ∈ˢ
      eval _ (Level.assign [uN, vN] [u, v]) σ₀ ρ₀ quotLiftA.toConstantVal.type
    rw [eval_quotLiftA_type σ₀ ρ₀ hQ' hE', hu, hv, MWith_self]
    exact quotLiftV_mem' V u v (qcl lf u)

/-! ## `Quot.ind` -/

theorem extendQuotInd (K : ConsTransport V) (m : EnvModel V env) (hfresh : env.find? quotIndName = none)
    {q : Name} (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q]))
    {cvM : ConstantVal} {nPM nFM : Nat} {iTM : Name}
    (hMk : env.find? quotMkName = some (.ctorInfo cvM nPM nFM iTM))
    (hwf : EnvWF (env.consC quotIndA)) :
    ∃ m' : EnvModel V (env.consC quotIndA), m'.M = MWith m.M quotIndName (ptLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (ptLeaf V) hfresh
  have hMs : (env.find? quotMkName).isSome = true := by rw [hMk]; rfl
  have hQ : ∀ u, MWith m.M quotIndName (ptLeaf V) quotName [u] = quotV V u (qcl lf u) :=
    fun u => by rw [MWith_ne _ _ (by decide)]; exact quotLeaf_of m.laws.basis_pinned hfQ u
  have hM : ∀ u, MWith m.M quotIndName (ptLeaf V) quotMkName [u] = quotMkV V u (qcl lf u) :=
    fun u => by rw [MWith_ne _ _ (by decide)]; exact quotMkLeaf_of m.laws.basis_pinned hfQ hMs u
  obtain ⟨x, hfM⟩ := quotMkStored m.laws.basis_pinned hMs
  have hrow := fun φ => quotIndLaw (env := env.consC quotIndA) hQ hM
    (fun vals => by rw [MWith_self]; rfl) (by rw [find?_consC_ne (by decide)]; exact hfQ)
    (by rw [find?_consC_ne (by decide)]; exact hfM) φ
  refine ⟨m.consS hwf hag ?_ (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (CtorArity.of_not_ctor fun _ _ _ _ h => nomatch h)
    (basisConsLaws K m hfresh hwf (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ heq r hr => by
        injection heq with _ _ _ _ h4
        rw [← h4] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨_, _, _, _, hMk⟩
        · exact nomatch hr')
      (recRulesS_cons K m hfresh hwf hag fun φ cv mI rP isK rules hc rl hrl => by
        have he := ConLeche.Semantics.quotIndA_eq.symm.trans hc
        injection he with h1 h2 h3 h4 h5
        subst h1 h2 h3 h4 h5
        rcases List.mem_cons.mp hrl with rfl | hr'
        · exact hrow φ
        · exact nomatch hr')
      fun _ => quotHead (by cases lf <;> exact ⟨rfl, by decide, rfl⟩)
        (quotForm_cons (by decide) hfQ _) (fun _ _ _ _ _ hci rl hrl hpl => by
          injection hci with _ _ _ _ h5
          rw [← h5] at hrl
          rcases List.mem_cons.mp hrl with rfl | hr'
          · exact nomatch hpl
          · exact nomatch hr') fun vals x _ hp => by
          simp (config := { decide := true }) [pinnedValAt] at hp
          exact hp ▸ rfl) (K.lfp m hfresh hwf hag), rfl, rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hQ' := hQ (Level.assign [uN] [u] uN)
    have hM' := hM (Level.assign [uN] [u] uN)
    refine ⟨WD_quotIndA_type σ₀ ρ₀ hQ' hM', ?_⟩
    show MWith m.M quotIndName (ptLeaf V) quotIndName [u] ∈ˢ
      eval _ (Level.assign [uN] [u]) σ₀ ρ₀ quotIndA.toConstantVal.type
    rw [eval_quotIndA_type σ₀ ρ₀ hQ' hM', assign_uN, MWith_self]
    exact pt_mem_quotIndTyV V u (qcl lf u)

/-! ## `Quot.sound` -/

theorem extendQuotSound (K : ConsTransport V) (m : EnvModel V env) (hfresh : env.find? quotSoundName = none)
    (hEs : (env.find? eqName).isSome = true) {q : Name}
    (hfQ : env.find? quotName = some ((quotAOf lf).atLps [q]))
    (hMs : (env.find? quotMkName).isSome = true)
    (hwf : EnvWF (env.consC (quotSoundAOf lf))) :
    ∃ m' : EnvModel V (env.consC (quotSoundAOf lf)), m'.M = MWith m.M quotSoundName (ptLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hn : (quotSoundAOf lf).name = quotSoundName := by cases lf <;> rfl
  have hfresh' : env.find? (quotSoundAOf lf).name = none := by rw [hn]; exact hfresh
  have hag := agreeOn_MWith (M := m.M) (ptLeaf V) hfresh'
  have hQ : ∀ u, MWith m.M (quotSoundAOf lf).name (ptLeaf V) quotName [u] = quotV V u (qcl lf u) :=
    fun u => by
      rw [MWith_ne _ _ (by rw [hn]; decide)]; exact quotLeaf_of m.laws.basis_pinned hfQ u
  have hM : ∀ u, MWith m.M (quotSoundAOf lf).name (ptLeaf V) quotMkName [u] =
      quotMkV V u (qcl lf u) := fun u => by
    rw [MWith_ne _ _ (by rw [hn]; decide)]; exact quotMkLeaf_of m.laws.basis_pinned hfQ hMs u
  have hE : ∀ u, EqAt (MWith m.M (quotSoundAOf lf).name (ptLeaf V)) u := fun u A a b hA ha hb => by
    rw [MWith_ne _ _ (by rw [hn]; decide)]
    exact eqAt_of_laws m.laws.eq_law m.laws.basis_pinned hEs u A a b hA ha hb
  have hhead : BasisHead env (ptLeaf V) (quotSoundAOf lf) :=
    quotHead (lf := lf) (by rw [hn]; cases lf <;> exact ⟨rfl, by decide, rfl⟩)
      (ConLeche.Verify.QuotForm.of_not_mem (by rw [hn]; decide))
      (fun _ _ _ _ _ h => by cases lf <;> exact nomatch h) fun vals x _ hp => by
        rw [hn] at hp
        simp (config := { decide := true }) [pinnedValAt] at hp
        exact hp ▸ rfl
  refine ⟨m.consS hwf hag ?_ (Defn.of_not_defn fun _ _ _ h => by cases lf <;> exact nomatch h)
    (CtorArity.of_not_ctor fun _ _ _ _ h => by cases lf <;> exact nomatch h)
    (basisConsLaws K m hfresh' hwf (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; decide)
      (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; decide) (Or.inr (by rw [hn]; decide))
      (fun _ _ _ _ _ h => by cases lf <;> exact nomatch h)
      (recRulesS_cons_fresh K m hfresh' hwf hag fun _ _ _ _ _ h => by cases lf <;> exact nomatch h)
      fun _ => hhead) (K.lfp m hfresh' hwf hag), by rw [EnvModel.consS_M, hn], rfl⟩
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hQ' := hQ (Level.assign [uN] [u] uN)
    have hM' := hM (Level.assign [uN] [u] uN)
    have hE' := hE (qcl lf (Level.assign [uN] [u] uN))
    refine ⟨WD_quotSoundA_type σ₀ ρ₀ hQ' hM' hE', ?_⟩
    show MWith m.M (quotSoundAOf lf).name (ptLeaf V) (quotSoundAOf lf).name [u] ∈ˢ
      eval _ (Level.assign [uN] [u]) σ₀ ρ₀ (quotSoundAOf lf).toConstantVal.type
    rw [eval_quotSoundA_type σ₀ ρ₀ hQ' hM' hE', assign_uN, MWith_self]
    exact pt_mem_quotSoundTyV V u (qcl lf u)

/-! ## The dispatcher -/

/-- The quotient slots' leaves. -/
@[expose] noncomputable def quotLeafK (V : Type w) [SetTheory V] (lf : Bool) :
    ConLeche.QuotKind → List Nat → V
  | .type => quotLeaf V lf
  | .ctor => quotMkLeaf V lf
  | .lift => quotLiftLeaf V lf
  | .ind => ptLeaf V
  | .sound => ptLeaf V

/-- **A quotient slot's pin on values** (`declQuotPB`), in the form `b` its record declares, on
the slots it needs, at whatever names they are stored, over the transport bundle
(`ConsTransport`).  `Quot.sound`'s form is the stored `Quot`'s (`hform`); the leaves of
`Quot.mk` and `Quot.lift` build the quotient in the stored `Quot`'s form `lf`. -/
theorem declQuot (K : ConsTransport V) {k : ConLeche.QuotKind} (b : Bool) (m : EnvModel V env)
    (hp : ConLeche.quotPredsOk env.find? k = true)
    (hform : k = .sound → ∃ q, env.find? quotName = some ((quotAOf b).atLps [q]))
    (hfr : (env.find? (ConLeche.quotPin k).name).isNone = true) :
    ∃ m' : EnvModel V (env.consC (ConLeche.quotPinOf b k)), ∃ lf,
      m'.M = MWith m.M (ConLeche.quotPin k).name (quotLeafK V lf k) ∧
        m'.lfpBlocks = m.lfpBlocks := by
  have hcons : ∀ {c₀ : ConstantInfo} {n : Name} {ci : ConstantInfo}, ¬ c₀.name = n →
      env.find? n = some ci → (env.consC c₀).find? n = some ci :=
    fun hne hf => by rw [find?_consC_ne hne]; exact hf
  cases k with
  | type =>
    rw [show ConLeche.quotPinOf b .type = quotAOf b by cases b <;> rfl]
    have hf1 : env.find? quotName = none := Option.isNone_iff_eq_none.mp hfr
    have hwf1 : EnvWF (env.consC (quotAOf b)) := by
      cases b <;>
      exact EnvWF.cons (by decide) m.wf ⟨rfl, rfl, rfl, rfl,
        (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
          (by intro _ _ h hn; cases h; exact nomatch hn)
    obtain ⟨m', hM, hL⟩ := extendQuot K m b hf1 hwf1
    exact ⟨m', b, hM, hL⟩
  | ctor =>
    rw [show ConLeche.quotPinOf b .ctor = quotMkA by cases b <;> rfl]
    obtain ⟨lf, q, hQ⟩ := quotStored m.laws.basis_pinned hp
    have hf2 : env.find? quotMkA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf2 : EnvWF (env.consC quotMkA) := by
      refine EnvWF.cons (by decide) m.wf ⟨rfl, rfl, ?_, rfl,
        (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
        (hk := CtorWF.of_head rfl)
      show Expr.constsResolve _ quotMkA.toConstantVal.type = true
      have hf : (env.consC quotMkA : Env).find? quotName = some ((quotAOf lf).atLps [q]) :=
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
    obtain ⟨m', hM, hL⟩ := extendQuotMk K m hf2 hQ hwf2
    exact ⟨m', lf, hM, hL⟩
  | lift =>
    rw [show ConLeche.quotPinOf b .lift = quotLiftA by cases b <;> rfl]
    simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp
    obtain ⟨⟨hEs, hQs⟩, hMs⟩ := hp
    have hE : ConLeche.Verify.EqStored env := m.laws.basis_pinned.eqStored hEs
    obtain ⟨lf, q, hQ⟩ := quotStored m.laws.basis_pinned hQs
    obtain ⟨x, hM⟩ := quotMkStored m.laws.basis_pinned hMs
    obtain ⟨ciE, hfE0, hlE⟩ := hE
    have hf3 : env.find? quotLiftA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf3 : EnvWF (env.consC quotLiftA) := by
      have hfQ : (env.consC quotLiftA : Env).find? quotName = some ((quotAOf lf).atLps [q]) :=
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
    obtain ⟨m', hM', hL⟩ := extendQuotLift K m hf3 hEs hQ hM hwf3
    exact ⟨m', lf, hM', hL⟩
  | ind =>
    rw [show ConLeche.quotPinOf b .ind = quotIndA by cases b <;> rfl]
    simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp
    obtain ⟨lf, q, hQ⟩ := quotStored m.laws.basis_pinned hp.1
    obtain ⟨x, hM⟩ := quotMkStored m.laws.basis_pinned hp.2
    have hf4 : env.find? quotIndA.name = none := Option.isNone_iff_eq_none.mp hfr
    have hwf4 : EnvWF (env.consC quotIndA) := by
      have hfQ : (env.consC quotIndA : Env).find? quotName = some ((quotAOf lf).atLps [q]) :=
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
    obtain ⟨m', hM', hL⟩ := extendQuotInd K m hf4 hQ hM hwf4
    exact ⟨m', lf, hM', hL⟩
  | sound =>
    rw [show ConLeche.quotPinOf b .sound = quotSoundAOf b by cases b <;> rfl]
    simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp
    obtain ⟨⟨hEs, -⟩, hMs⟩ := hp
    have hE : ConLeche.Verify.EqStored env := m.laws.basis_pinned.eqStored hEs
    obtain ⟨q, hQ⟩ := hform rfl
    obtain ⟨x, hM⟩ := quotMkStored m.laws.basis_pinned hMs
    obtain ⟨ciE, hfE0, hlE⟩ := hE
    have hf5 : env.find? quotSoundName = none := Option.isNone_iff_eq_none.mp hfr
    have hwf5 : EnvWF (env.consC (quotSoundAOf b)) := by
      have hnm : ∀ n, n ≠ quotSoundName → ¬ (quotSoundAOf b).name = n := fun n hn h =>
        hn (by rw [← h]; cases b <;> rfl)
      have hfQ : (env.consC (quotSoundAOf b) : Env).find? quotName =
          some ((quotAOf b).atLps [q]) := hcons (hnm _ (by decide)) hQ
      have hfM : (env.consC (quotSoundAOf b) : Env).find? quotMkName = some (quotMkA.atLps [x]) :=
        hcons (hnm _ (by decide)) hM
      have hfE : (env.consC (quotSoundAOf b) : Env).find? eqName = some ciE :=
        hcons (hnm _ (by decide)) hfE0
      refine EnvWF.cons (by cases b <;> decide) m.wf ⟨by cases b <;> rfl, by cases b <;> rfl, ?_, by cases b <;> rfl,
        (fun _ _ _ heq => by cases b <;> exact nomatch heq),
        (fun _ _ _ _ _ heq => by cases b <;> exact nomatch heq)⟩
          (IndWF.of_not_ind (by intro _ _ h; cases b <;> cases h))
      show Expr.constsResolve _ (quotSoundAOf b).toConstantVal.type = true
      rw [show (quotSoundAOf b).toConstantVal.type
          = Expr.forallE (.sort (.param uN))
              (Expr.forallE
                (Expr.forallE (.bvar 0)
                  (Expr.forallE (.bvar 1) (.sort .zero)))
                (Expr.forallE (.bvar 1)
                  (Expr.forallE (.bvar 2)
                    (Expr.forallE
                      (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                      (.app (.app (.app (.const eqName [quotSortOf b])
                        (.app (.app (.const quotName [.param uN])
                          (.bvar 4)) (.bvar 3)))
                        (.app (.app (.app
                          (.const quotMkName [.param uN])
                          (.bvar 4)) (.bvar 3)) (.bvar 2)))
                        (.app (.app (.app
                          (.const quotMkName [.param uN])
                          (.bvar 4)) (.bvar 3)) (.bvar 1))))))) from rfl]
      simp [Expr.constsResolve, hfQ, hfM, hfE]
    obtain ⟨m', hM', hL⟩ := extendQuotSound K m hf5 hEs hQ hMs hwf5
    exact ⟨m', b, hM', hL⟩


end ConLeche.Model
