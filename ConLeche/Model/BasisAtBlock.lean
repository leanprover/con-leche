module

public import ConLeche.Model.BasisAtBlockKit
public import ConLeche.Model.BasisRename
import ConLeche.Model.BasisEmpty
import ConLeche.Model.BasisFalse
import ConLeche.Model.BasisBlocks
public import ConLeche.Model.BasisQuot
public import ConLeche.Verify.BasisBlock

public section

/-!
# A pinned block at the stream's level-parameter names, on values (task NOTERM, L4)

`Model/BasisAtBlock.lean` on values.  A pinned block passes the reserved names' check only if each
record is its pin up to the record's level-parameter names (`pinListOk`), and its install stores
each installed pin at those names (`BasisKind.storedAt`).  The block is proved at the pins' own
names (`basisS_natK`, `basisS_emptyK`, `basisS_falseK`, `declBasisEq`, `declQuot`) and carried
to the record's names by `EnvModel.rename`: the model is positional, so it is the same model
there (no `renAcval`, no `denote_ren`).  What remains of the old file is

* the two environments (`RenRel`, `renRel_chain`, `Model/BasisAtBlockKit`);
* the links and the rules' stability at the record's names (the `rename` premises);
* the recorded blocks' clauses at the record's names: a record whose names the renaming keeps
  stays (`lfpOkS_find_congr`), and the `Eq` block's datum is read at the record's level name
  (`lfpOkS_eqCopy`).

Coverage (`LfpCover`, the old `CoverStep`) is the assembly's (L6); every entry ends in an
`EnvModel` at the installed environment that agrees with the prefix's model on the prefix and
records the block's datum in front of the prefix's.
-/

namespace ConLeche.Model

open ConLeche.Sem ConLeche.SetModel ConLeche.Verify ConLeche.Semantics SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule IndCaps
  reservedBasisNames pinnedInfo eqName eqReflName eqA eqI eqReflA eqRecA
  quotA quotAOf quotMkA quotName quotMkName quotAt quotPin pinnedInfoAt)
open ConLeche.BasisDSL (uN)

universe w

variable {V : Type w} [SetTheory V]
variable {E : Env}

/-! ## The recorded blocks across a renaming -/

/-- **A record reads the environment only at its members' and constructors' names.** -/
theorem lfpOkS_find_congr {env env' : Env} {M : Name → List Nat → V} {D : LfpDatum V}
    (hm : ∀ mm, mm < D.k → env'.find? (D.member mm) = env.find? (D.member mm))
    (hC : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      env'.find? (D.ctorName c j) = env.find? (D.ctorName c j))
    (h : LfpOk env M D) : LfpOk env' M D := by
  obtain ⟨hL, ⟨hst, hstC⟩, hrd, ⟨hnk, hrdC⟩, ⟨hcK, hcC⟩, ⟨hbk, hri⟩⟩ := h
  have hC' : ∀ c, c < D.k → ∀ j, j < D.nctors c →
      env'.find? (D.ctorName c j) = env.find? (D.ctorName c j) :=
    fun c hc => hC c (Nat.lt_of_lt_of_le hc hL.kN)
  refine ⟨hL, ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_,
    ⟨hnk, fun c hc j hj => ?_⟩, ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩,
    ⟨fun c hc j hj cv iT hf => hbk c hc j hj cv iT (by rw [← hC' c hc j hj]; exact hf),
      fun c hc j hj cv iT hf => hri c hc j hj cv iT (by rw [← hC' c hc j hj]; exact hf)⟩⟩
  · rw [hm mm hmm]; exact hst mm hmm
  · rw [hC c hc j hj]; exact hstC c hc j hj
  · rw [hm mm hmm]; exact hrd mm hmm
  · rw [hC' c hc j hj]; exact hrdC c hc j hj
  · rw [hm mm hmm]; exact hcK mm hmm
  · rw [hC' c hc j hj]; exact hcC c hc j hj

/-- A record of the prefix stays: its names are the prefix's, which both installs keep. -/
theorem lfpOkS_prefix {κ : Prop} {L₀ : List ConstantInfo} {E env env' : Env}
    (R : RenRel κ L₀ E env env') {M : Name → List Nat → V} {D : LfpDatum V}
    (hE : LfpStored E D) (h : LfpOk env M D) : LfpOk env' M D := by
  have hs : ∀ n, (E.find? n).isSome = true → env'.find? n = env.find? n := fun n hn => by
    rw [(R.stE n hn).1, (R.stE n hn).2]
  refine lfpOkS_find_congr (fun mm hmm => hs _ ?_) (fun c hc j hj => hs _ ?_) h
  · obtain ⟨cv, caps, hf⟩ := hE.1 mm hmm; rw [hf]; rfl
  · obtain ⟨cv, a, b, iT, hf⟩ := hE.2 c hc j hj; rw [hf]; rfl

/-- Under `κ`, a non-recursor keeps its lookup. -/
theorem RenRel.fwd {κ : Prop} {L₀ : List ConstantInfo} {E env env' : Env}
    (R : RenRel κ L₀ E env env') (hκ : κ) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) (hnr : ∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) :
    env'.find? n = some ci := by
  rcases R.ren.find n with ⟨h1, -⟩ | ⟨c, c', h1, h2, -⟩
  · rw [h1] at hf; exact nomatch hf
  · rw [h1] at hf
    obtain rfl := Option.some.inj hf
    rw [h2, R.keep hκ n c c' h1 h2 hnr]

/-- Under `κ`, a record whose members and constructors are stored stays (they are no
recursors). -/
theorem lfpOkS_keep {κ : Prop} {L₀ : List ConstantInfo} {E env env' : Env}
    (R : RenRel κ L₀ E env env') (hκ : κ) {M : Name → List Nat → V} {D : LfpDatum V}
    (h : LfpOk env M D) : LfpOk env' M D := by
  obtain ⟨hst, hstC⟩ := h.2.1
  refine lfpOkS_find_congr (fun mm hmm => ?_) (fun c hc j hj => ?_) h
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    rw [hf]; exact R.fwd hκ hf fun _ _ _ _ _ he => nomatch he
  · obtain ⟨cv, a, b, iT, hf⟩ := hstC c hc j hj
    rw [hf]; exact R.fwd hκ hf fun _ _ _ _ _ he => nomatch he

/-- A constructor's family reads the former's lookup. -/
theorem ctorTypeFamilyS_ind_congr {find₁ find₂ : Name → Option ConstantInfo} {cvj : ConstantVal}
    (h : ∀ T us', cvj.type.piResult.getAppFn = .const T us' →
      ∀ cv caps, find₁ T = some (.indInfo cv caps) ↔ find₂ T = some (.indInfo cv caps)) :
    ctorTypeFamily find₁ cvj = ctorTypeFamily find₂ cvj := by
  unfold ctorTypeFamily ConLeche.ctorFamily
  split
  · next T us' heq =>
    have hT := h T us' heq
    by_cases hx : ∃ cv caps, find₁ T = some (.indInfo cv caps)
    · obtain ⟨cv, caps, h1⟩ := hx
      rw [h1, (hT cv caps).mp h1]
    · have h1 : ∀ cv caps, find₁ T ≠ some (.indInfo cv caps) := fun cv caps he => hx ⟨cv, caps, he⟩
      have h2 : ∀ cv caps, find₂ T ≠ some (.indInfo cv caps) :=
        fun cv caps he => h1 cv caps ((hT cv caps).mpr he)
      generalize find₁ T = x at h1
      generalize find₂ T = y at h2
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · cases x with
        | none => rfl
        | some c => cases c <;> first | rfl | exact absurd rfl (h1 _ _)
      · cases y with
        | none => rfl
        | some c => cases c <;> first | rfl | exact absurd rfl (h2 _ _)
  · rfl

/-! ## A block whose non-recursors are unchanged -/

/-- **The block at the record's names, its non-recursors unchanged** (`Nat`, `Empty`, `False`):
the same model, the same records. -/
theorem renameKeep {E env env' : Env} {L₀ : List ConstantInfo}
    (mE : EnvModel V E) (m : EnvModel V env) (R : RenRel True L₀ E env env') (hwf : EnvWF env')
    (hlf : ∀ p ∈ L₀, ∀ cv mI rP isK rules, p = .recInfo cv mI rP isK rules →
      ∀ r ∈ rules, (pinnedInfo (RecRule.ctor r)).toConstantVal.levelParams = []) :
    ∃ m' : EnvModel V env', m'.M = m.M ∧ m'.lfpBlocks = m.lfpBlocks := by
  have h := R.ren
  have hback : ∀ n ci, env'.find? n = some ci →
      (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) → env.find? n = some ci := by
    intro n ci hf hnr
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf; exact nomatch hf
    · rw [h2] at hf
      obtain rfl := Option.some.inj hf
      have hnrc : ∀ cv mI rP isK rules, c ≠ .recInfo cv mI rP isK rules := by
        intro cv mI rP isK rules he
        subst he
        rcases hr with rfl | ⟨hrs, bf, h3, h4⟩
        · exact hnr _ _ _ _ _ rfl
        · obtain ⟨_, _, he, -⟩ := h3.recr h4 (pinnedInfoAt_wf bf hrs).2
          exact hnr _ _ _ _ _ he
      rw [h1, R.keep trivial n c c' h1 h2 hnrc]
  have hsameN : ∀ {n cv a b iT}, env'.find? n = some (.ctorInfo cv a b iT) →
      env'.find? n = env.find? n := fun hf => by
    rw [hf, hback _ _ hf fun _ _ _ _ _ he => nomatch he]
  have hindB : ∀ T cv caps, env.find? T = some (.indInfo cv caps) ↔
      env'.find? T = some (.indInfo cv caps) := fun T cv caps =>
    ⟨fun hf => R.fwd trivial hf (fun _ _ _ _ _ he => nomatch he),
      fun hf => hback _ _ hf fun _ _ _ _ _ he => (nomatch he)⟩
  have hctors := RecCtorsStored.ren m.laws.rec_ctors h
  have hlink : ∀ n ci, env'.find? n = some ci → reservedBasisNames.contains n = true →
      PinLinked env' n ci := by
    intro n ci hf hres cv mI rP isK rules hci rl hrl hpl cvj cnP cnF iT hfc us hus
    subst hci
    have hfc0 := hback _ _ hfc fun _ _ _ _ _ he => nomatch he
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf; exact nomatch hf
    · rw [h2] at hf
      obtain rfl := Option.some.inj hf
      have hnmc : c.name = n := by simpa using ConLeche.Env.find?_name h1
      obtain ⟨bf, h3n, -, hlk, -⟩ := m.laws.basis_pinned n c h1 hres
      have hlen : c.toConstantVal.levelParams.length = cv.levelParams.length := hr.len.symm
      have h3 : PinCopy c (pinnedInfoAt bf c.name) := by rw [hnmc]; exact h3n
      have h4 : PinCopy (.recInfo cv mI rP isK rules) (pinnedInfoAt bf c.name) := by
        obtain ⟨c'', h2', hc''⟩ := h.pinCopy h1 h3n
        rw [h2] at h2'
        obtain rfl := Option.some.inj h2'
        rw [hnmc]; exact hc''
      cases c with
      | recInfo cv₀ mI0 rP0 isK0 rules₀ =>
        have hrs : reservedBasisNames.contains
            (ConstantInfo.recInfo cv₀ mI0 rP0 isK0 rules₀).name = true := hnmc ▸ hres
        obtain ⟨cv₂, rules₂, he, hrl₂⟩ := h3.recr h4 (pinnedInfoAt_wf bf hrs).2
        injection he with e0 e1 e2 e3 e4
        subst e0; subst e1; subst e2; subst e3; subst e4
        obtain ⟨rl₀, hrl0, hct, -, hfr, -⟩ := hrl₂ rl hrl
        by_cases hst : (E.find? n).isSome = true
        · have hEe := R.stE n hst
          have hci : E.find? n = some (.recInfo cv mI rP isK rules) := by
            rw [← hEe.2]; exact h2
          obtain ⟨-, -, -, hlkE, -⟩ := mE.laws.basis_pinned n _ hci hres
          obtain ⟨cj, a, b, iT', hcj⟩ := mE.laws.rec_ctors n _ _ _ _ _ hci rl hrl
          have hfE : E.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) := by
            rw [← (R.stE _ (by rw [hcj]; rfl)).2]; exact hfc
          exact hlkE cv mI rP isK rules rfl rl hrl hpl cvj cnP cnF iT hfE us hus
        · have hmem : ConstantInfo.recInfo cv₀ mI rP isK rules₀ ∈ L₀ :=
            R.blk n _ h1 (by simpa using hst)
          have hLF := hlf _ hmem cv₀ mI rP isK rules₀ rfl rl₀ hrl0
          have hpl₀ : RecRule.fire rl₀ = .plain := by
            rcases hfr with ⟨-, h₁⟩ | ⟨ls, -, h₁, -⟩
            · exact h₁
            · rw [h₁] at hpl; exact nomatch hpl
          have hmap := hlk cv₀ mI rP isK rules₀ rfl rl₀ hrl0 hpl₀ cvj cnP cnF iT (hct ▸ hfc0) us
            (by rw [← hlen] at hus; exact hus)
          rw [hLF] at hmap
          have hnil : cvj.levelParams = [] := List.map_eq_nil_iff.mp hmap
          rw [hct, hLF, hnil]
          rfl
      | _ => exact nomatch h3.kind.trans h4.kind.symm
  have hstable : ∀ n cv mI rP isK rules,
      env'.find? n = some (.recInfo cv mI rP isK rules) →
      (reservedBasisNames.contains n = false ∨ isK = false) →
      ∀ r ∈ rules, env'.find? (RecRule.ctor r) = env.find? (RecRule.ctor r) ∧
        ∀ cvj a b iT, env.find? (RecRule.ctor r) = some (.ctorInfo cvj a b iT) →
          ctorTypeFamily env'.find? cvj = ctorTypeFamily env.find? cvj := by
    intro n cv mI rP isK rules hf _ r hr
    obtain ⟨cvj, a, b, iT, hc⟩ := hctors n cv mI rP isK rules hf r hr
    exact ⟨hsameN hc, fun _ _ _ _ _ =>
      ctorTypeFamilyS_ind_congr fun T _ _ cv caps => (hindB T cv caps).symm⟩
  exact m.rename h hwf hlink hstable m.lfpBlocks fun D hD => lfpOkS_keep R trivial (m.lfp_ok D hD)

/-- **A block whose non-recursors are unchanged, at the record's names**: the install at the
pins (`renRel_chain`), the block there, and the renaming to the record's names. -/
theorem atBlockKeep (m : EnvModel V E) {L L' : List ConstantInfo} {env₂ : Env}
    {D : LfpDatum V} (pairs : PinPairs True L L')
    (hrun : BasisInstallRun E L' env₂) (hwf : EnvWF env₂)
    (hlfL : ∀ p ∈ L, pinRulesLF p = true)
    (hblock : ∀ {env₁ : Env}, BasisInstallRun E L env₁ →
      ∃ m₁ : EnvModel V env₁, AgreeOn E m.M m₁.M ∧ m₁.lfpBlocks = D :: m.lfpBlocks) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧ m'.lfpBlocks = D :: m.lfpBlocks := by
  obtain ⟨env₁, hrs, R⟩ := renRel_chain pairs (fun _ hp => hp) (RenRel.refl True _ E) hrun
  obtain ⟨m₁, hag, hl₁⟩ := hblock hrs
  obtain ⟨m', hM, hl'⟩ := renameKeep m m₁ R hwf (hlf_of hlfL)
  exact ⟨m', by rw [hM]; exact hag, by rw [hl', hl₁]⟩

/-- **The `Nat` block at the record's names.** -/
theorem basisS_at_natK (K : ConsTransport V) (m : EnvModel V E) {block : List ConstantInfo}
    {env₂ : Env}
    (hlist : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.natK.decls = true)
    (hrun : BasisInstallRun E (ConLeche.BasisKind.natK.storedAt block) env₂) (hwf : EnvWF env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧
      m'.lfpBlocks = natLfp (V := V) ConLeche.natName ConLeche.natZeroName
        ConLeche.natSuccName :: m.lfpBlocks := by
  have pairs := pinPairs_of_ok (κ := True) (ins := ConLeche.BasisKind.natK.installed) hlist rfl (by
    intro p hp
    simp only [show ConLeche.BasisKind.natK.installed = [ConLeche.natI, ConLeche.natZeroA,
      ConLeche.natSuccA, ConLeche.natRecA] from rfl, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, rfl, fun _ hnr => absurd rfl (hnr _ _ _ _ _)⟩)
  exact atBlockKeep m pairs hrun hwf (by decide) fun hrs => basisS_natK K m hrs

/-- **The `Empty` block at the record's names.** -/
theorem basisS_at_emptyK (K : ConsTransport V) (m : EnvModel V E) {block : List ConstantInfo}
    {env₂ : Env}
    (hlist : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.emptyK.decls = true)
    (hrun : BasisInstallRun E (ConLeche.BasisKind.emptyK.storedAt block) env₂)
    (hwf : EnvWF env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧
      m'.lfpBlocks = emptyLfp (V := V) ConLeche.emptyName 1 :: m.lfpBlocks := by
  have pairs := pinPairs_of_ok (κ := True) (ins := ConLeche.BasisKind.emptyK.installed) hlist rfl
    (by
      intro p hp
      simp only [show ConLeche.BasisKind.emptyK.installed = [ConLeche.emptyI, ConLeche.emptyRecA]
        from rfl, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨by decide, rfl, fun _ hnr => absurd rfl (hnr _ _ _ _ _)⟩)
  exact atBlockKeep m pairs hrun hwf (by decide) fun hrs => basisS_emptyK K m hrs

/-- **The `False` block at the record's names.** -/
theorem basisS_at_falseK (K : ConsTransport V) (m : EnvModel V E) {block : List ConstantInfo}
    {env₂ : Env}
    (hlist : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.falseK.decls = true)
    (hrun : BasisInstallRun E (ConLeche.BasisKind.falseK.storedAt block) env₂)
    (hwf : EnvWF env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧
      m'.lfpBlocks = emptyLfp (V := V) ConLeche.falseName 0 :: m.lfpBlocks := by
  have pairs := pinPairs_of_ok (κ := True) (ins := ConLeche.BasisKind.falseK.installed) hlist rfl
    (by
      intro p hp
      simp only [show ConLeche.BasisKind.falseK.installed = [ConLeche.falseI, ConLeche.falseRecA]
        from rfl, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨by decide, rfl, fun _ hnr => absurd rfl (hnr _ _ _ _ _)⟩)
  exact atBlockKeep m pairs hrun hwf (by decide) fun hrs => basisS_falseK K m hrs

/-! ## The `Eq` block -/

/-- `Eq`'s datum at the record's level name `p`. -/
noncomputable abbrev eqDatumAt (V : Type w) [SetTheory V] (p : Name) : LfpDatum V :=
  eqLfp (V := V) eqName eqReflName [p] fun ψ => ψ p

/-- **`Eq`'s block record at a copy** (`lfpOkS_eqBlock` at the record's level name). -/
theorem lfpOkS_eqCopy {env' : Env} {M : Name → List Nat → V} (p : Name)
    (hE : env'.find? eqName = some (eqI.atLps [p]))
    (hR : env'.find? eqReflName = some (eqReflA.atLps [p]))
    (hEv : ∀ u, M eqName [u] = eqVal V u) (hRv : ∀ vals, M eqReflName vals = pt) :
    LfpOk env' M (eqDatumAt V p) := by
  have hrefty : (eqReflA.atLps [p]).toConstantVal.type
      = Expr.forallE (.sort (.param p))
          (Expr.forallE (.bvar 0)
            (.app (.app (.app (.const eqName [.param p]) (.bvar 1)) (.bvar 0)) (.bvar 0))) := rfl
  have hcanon : ConLeche.nestCanonCrest [eqName]
      ((eqReflA.atLps [p]).toConstantVal.levelParams.map .param) 2
      (eqReflA.atLps [p]).toConstantVal.type
        = some (.app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero))) := by
    rw [hrefty]
    show ConLeche.nestCanonCrest [eqName] [.param p] 2 _ = _
    have hI : ConLeche.instPisWith (ConLeche.nestPhs 2) (Expr.forallE (.sort (.param p))
        (Expr.forallE (.bvar 0)
          (.app (.app (.app (.const eqName [.param p]) (.bvar 1)) (.bvar 0)) (.bvar 0))))
        = some (.app (.app (.app (.const eqName [.param p]) (.fvar 0 (.sort .zero)))
            (.fvar 1 (.sort .zero))) (.fvar 1 (.sort .zero))) := rfl
    unfold ConLeche.nestCanonCrest
    rw [hI]
    simp [Expr.replaceApps, Expr.appHole?, Expr.phApp?, ConLeche.nestCanonSub]
  refine ⟨eqLfpS_clause (fun ψ A a b hA ha hb => ?_) (fun ψ => hRv _), ?_, ?_, ?_, ?_,
    eqLfpS_ctorRes (fun cv iT hf => by rw [hR] at hf; cases hf; exact ⟨_, hrefty⟩)⟩
  · show appList (M eqName [ψ p]) [A, a, b] = eqv a b
    rw [hEv]; exact eqValS_app₃ V hA ha hb
  · refine ⟨fun mm hmm => ?_, fun _ _ _ _ => ⟨_, _, _, _, hR⟩⟩
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨_, _, hE⟩
  · intro mm hmm
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨_, _, hE, rfl, rfl, fun _ => ⟨rfl, _, rfl⟩, fun _ => rfl, fun _ _ _ => rfl⟩
  · refine ⟨rfl, fun c hc j hj => ?_⟩
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    refine ⟨_, _, hR, rfl, rfl, fun ψ ps hp _ => ?_,
      .app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)), hcanon,
      (by decide : Expr.nestOcc [eqName] 0 0 (.app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)))
        = false), rfl, ⟨_, [.fvar 1 (.sort .zero)], rfl, fun ψ ps hs fs hp => ?_⟩,
      fun ψ ps hs hp hl _ => ?_⟩
    · match ps, hp with
      | [A, a], ⟨hA, ha, _⟩ => exact ⟨hA, ha, trivial⟩
    · match ps, hp with
      | [A, a], _ => rfl
    · match ps, hp, hs, hl with
      | [A, a], _, [h], _ =>
        refine ⟨ConLeche.SetTheory.Tower.TeleEq.refl _, fun fs hfs => ?_⟩
        match fs, hfs with
        | [], _ => rfl
  · refine ⟨fun mm hmm => ?_, fun c hc j hj => by
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      exact ⟨_, _, _, _, hR, _, [.bvar 0], rfl⟩⟩
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    refine ⟨_, _, hE, fun ψ _ => ?_, rfl⟩
    show ConLeche.PropWhen.holds ψ (ConLeche.PropWhen.ifAllZero []) = true
    rw [ConLeche.PropWhen.holds_ifAllZero]; rfl

/-- **`Eq`'s block at the record's names**: the former and the constructor at one level name
`p`, the recursor's motive at another `p1`; the same model, `Eq`'s datum read at `p`, the
prefix's records kept. -/
theorem renameEq {E env' : Env} {L₀ : List ConstantInfo} {p p1 : Name} (hne : p1 ≠ p)
    (mE : EnvModel V E) (m : EnvModel V (eqEnv₃ E))
    (hEv : ∀ u, m.M eqName [u] = eqVal V u) (hRv : ∀ vals, m.M eqReflName vals = pt)
    (hpre : ∀ D ∈ mE.lfpBlocks, LfpOk (eqEnv₃ E) m.M D)
    (R : RenRel False L₀ E (eqEnv₃ E) env') (hwf : EnvWF env')
    (henv' : env' = ⟨eqRecA.atLps [p1, p] :: eqReflA.atLps [p] :: eqI.atLps [p] :: E.consts,
      E.tables⟩) :
    ∃ m' : EnvModel V env', m'.M = m.M ∧ m'.lfpBlocks = eqDatumAt V p :: mE.lfpBlocks := by
  subst henv'
  have h := R.ren
  have f1' : (⟨eqRecA.atLps [p1, p] :: eqReflA.atLps [p] :: eqI.atLps [p] :: E.consts,
      E.tables⟩ : Env).find? eqName = some (eqI.atLps [p]) := by
    rw [ConLeche.Env.find?_cons, ite_eq_right (by rw [atLps_name]; decide), ConLeche.Env.find?_cons,
      ite_eq_right (by rw [atLps_name]; decide), ConLeche.Env.find?_cons]
    exact ite_eq_left rfl
  have f2' : (⟨eqRecA.atLps [p1, p] :: eqReflA.atLps [p] :: eqI.atLps [p] :: E.consts,
      E.tables⟩ : Env).find? eqReflName = some (eqReflA.atLps [p]) := by
    rw [ConLeche.Env.find?_cons, ite_eq_right (by rw [atLps_name]; decide), ConLeche.Env.find?_cons]
    exact ite_eq_left rfl
  have f3' : (⟨eqRecA.atLps [p1, p] :: eqReflA.atLps [p] :: eqI.atLps [p] :: E.consts,
      E.tables⟩ : Env).find? (eqName.str "rec") = some (eqRecA.atLps [p1, p]) := by
    rw [ConLeche.Env.find?_cons]; exact ite_eq_left rfl
  generalize hen' : (⟨eqRecA.atLps [p1, p] :: eqReflA.atLps [p] :: eqI.atLps [p] :: E.consts,
    E.tables⟩ : Env) = env' at R h hwf f1' f2' f3'
  have haway : ∀ {n : Name}, eqName ≠ n → eqReflName ≠ n → eqName.str "rec" ≠ n →
      env'.find? n = E.find? n := by
    intro n h1 h2 h3
    subst hen'
    rw [ConLeche.Env.find?_cons, ite_eq_right (by rw [atLps_name]; exact h3),
      ConLeche.Env.find?_cons, ite_eq_right (by rw [atLps_name]; exact h2),
      ConLeche.Env.find?_cons, ite_eq_right (by rw [atLps_name]; exact h1)]
  have hold : ∀ {n : Name} {cv mI rP isK rules}, E.find? n = some (.recInfo cv mI rP isK rules) →
      ∀ r ∈ rules, ∃ cvj a b iT, E.find? (RecRule.ctor r) = some (.ctorInfo cvj a b iT) :=
    fun hf r hr => mE.laws.rec_ctors _ _ _ _ _ _ hf r hr
  have hlink : ∀ n ci, env'.find? n = some ci → reservedBasisNames.contains n = true →
      PinLinked env' n ci := by
    intro n ci hf hres cv mI rP isK rules hci rl hrl hpl cvj cnP cnF iT hfc us hus
    subst hci
    by_cases he3 : eqName.str "rec" = n
    · subst he3
      rw [f3'] at hf
      have hf3 := Option.some.inj hf
      change ConstantInfo.recInfo _ _ _ _ _ = _ at hf3
      injection hf3 with e0 e1 e2 e3 e4
      subst e0; subst e1; subst e2; subst e3; subst e4
      obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hrl
      obtain rfl := List.mem_singleton.mp hrp
      change env'.find? eqReflName = _ at hfc
      rw [f2'] at hfc
      have hc3 := Option.some.inj hfc
      change ConstantInfo.ctorInfo _ _ _ _ = _ at hc3
      injection hc3 with e5 _ _ _
      subst e5
      change _ = 2 at hus
      match us, hus with
      | [a, b], _ =>
        change [Level.subst [p1, p] [a, b] (.param p)] =
          [Level.subst [ConLeche.u1N, uN] [a, b] (.param uN)]
        have hu : ConLeche.u1N ≠ uN := by decide
        simp [Level.subst, Level.subst.go, hne, hu]
    · by_cases he2 : eqReflName = n
      · subst he2
        rw [f2'] at hf
        exact nomatch Option.some.inj hf
      · by_cases he1 : eqName = n
        · subst he1
          rw [f1'] at hf
          exact nomatch Option.some.inj hf
        · have hE : E.find? n = some (.recInfo cv mI rP isK rules) := by
            rw [← haway he1 he2 he3]; exact hf
          obtain ⟨-, -, -, hlkE, -⟩ := mE.laws.basis_pinned n _ hE hres
          obtain ⟨cj, a, b, iT', hcj⟩ := hold hE rl hrl
          have hst := R.stE (RecRule.ctor rl) (by rw [hcj]; rfl)
          exact hlkE cv mI rP isK rules rfl rl hrl hpl cvj cnP cnF iT
            (by rw [← hst.2]; exact hfc) us hus
  have hstable : ∀ n cv mI rP isK rules,
      env'.find? n = some (.recInfo cv mI rP isK rules) →
      (reservedBasisNames.contains n = false ∨ isK = false) →
      ∀ r ∈ rules, env'.find? (RecRule.ctor r) = (eqEnv₃ E).find? (RecRule.ctor r) ∧
        ∀ cvj a b iT, (eqEnv₃ E).find? (RecRule.ctor r) = some (.ctorInfo cvj a b iT) →
          ctorTypeFamily env'.find? cvj = ctorTypeFamily (eqEnv₃ E).find? cvj := by
    intro n cv mI rP isK rules hf hprem r hr
    by_cases he3 : eqName.str "rec" = n
    · subst he3
      rw [f3'] at hf
      have hf3 := Option.some.inj hf
      change ConstantInfo.recInfo _ _ _ _ _ = _ at hf3
      injection hf3 with _ _ _ e3 _
      subst e3
      simp only [show reservedBasisNames.contains (eqName.str "rec") = true by decide] at hprem
      simp at hprem
    · by_cases he2 : eqReflName = n
      · subst he2
        rw [f2'] at hf
        exact nomatch Option.some.inj hf
      · by_cases he1 : eqName = n
        · subst he1
          rw [f1'] at hf
          exact nomatch Option.some.inj hf
        · have hE : E.find? n = some (.recInfo cv mI rP isK rules) := by
            rw [← haway he1 he2 he3]; exact hf
          obtain ⟨cj, a, b, iT', hcj⟩ := hold hE r hr
          have hst := R.stE (RecRule.ctor r) (by rw [hcj]; rfl)
          refine ⟨by rw [hst.1, hst.2], fun cvj a' b' hfj' hfj => ctorTypeFamilyS_ind_congr
            fun T us' hT cvT capsT => ?_⟩
          have hfE : E.find? (RecRule.ctor r) = some (.ctorInfo cvj a' b' hfj') := by
            rw [← hst.1]; exact hfj
          have hres := (mE.wf.consts _ (ConLeche.Env.find?_mem hfE)).2.2.1
          have hTs := ConLeche.Expr.find?_isSome_of_piResult_getAppFn_const hres hT
          have hsT := R.stE T hTs
          rw [hsT.1, hsT.2]
  refine m.rename h hwf hlink hstable (eqDatumAt V p :: mE.lfpBlocks) fun D hD => ?_
  rcases List.mem_cons.mp hD with rfl | hD'
  · exact lfpOkS_eqCopy p f1' f2' hEv hRv
  · exact lfpOkS_prefix R (mE.lfp_ok D hD').2.1 (hpre D hD')

/-- **The `Eq` block at the record's names** (the old `declBasisPB_at`'s `eqK` case): the record
names the former's and the constructor's level `p` and the recursor's motive level `p1`. -/
theorem basisS_at_eqK (K : ConsTransport V) (m : EnvModel V E) {block : List ConstantInfo}
    {env₂ : Env}
    (hlist : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.eqK.decls = true)
    (hlinks : ConLeche.blockLinksOk block ConLeche.BasisKind.eqK.decls = true)
    (hrun : BasisInstallRun E (ConLeche.BasisKind.eqK.storedAt block) env₂) (hwf : EnvWF env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧
      ∃ p : Name, m'.lfpBlocks = eqDatumAt V p :: m.lfpBlocks := by
  rw [show ConLeche.BasisKind.eqK.decls = [eqA, eqReflA, eqRecA] from rfl] at hlist hlinks
  match block, hlist, hlinks with
  | [], h, _ => simp [ConLeche.listBeqBy] at h
  | [_], h, _ => simp [ConLeche.listBeqBy] at h
  | [_, _], h, _ => simp [ConLeche.listBeqBy] at h
  | _ :: _ :: _ :: _ :: _, h, _ => simp [ConLeche.listBeqBy] at h
  | [b1, b2, b3], hlist, hlinks =>
    have hlist0 := hlist
    simp only [ConLeche.listBeqBy, Bool.and_true, Bool.and_eq_true, ConLeche.pinCopyOk,
      beq_iff_eq] at hlist
    obtain ⟨⟨⟨hn1, hl1⟩, ha1⟩, ⟨⟨hn2, hl2⟩, ha2⟩, ⟨⟨hn3, hl3⟩, ha3⟩⟩ := hlist
    obtain ⟨c1, k1⟩ := pinAgrees_cv ha1
    obtain ⟨c2, k2⟩ := pinAgrees_cv ha2
    obtain ⟨c3, k3⟩ := pinAgrees_cv ha3
    rw [conKind_atLps] at k1 k2 k3
    obtain ⟨v1, cp1, rfl⟩ : ∃ v c, b1 = .indInfo v c := by
      cases b1 <;> first | exact ⟨_, _, rfl⟩ | (simp [conKind, eqA] at k1)
    obtain ⟨v2, a2, b2', iT2, rfl⟩ : ∃ v a b iT, b2 = .ctorInfo v a b iT := by
      cases b2 <;> first | exact ⟨_, _, _, _, rfl⟩ | (simp [conKind, eqReflA] at k2)
    obtain ⟨v3, mI, rP, isK, rs, rfl⟩ : ∃ v m r k rs, b3 = .recInfo v m r k rs := by
      cases b3 <;> first | exact ⟨_, _, _, _, _, rfl⟩ | (simp [conKind, eqRecA] at k3)
    have hn1' : v1.name = eqName := congrArg ConstantVal.name c1
    have hn2' : v2.name = eqReflName := congrArg ConstantVal.name c2
    simp [ConLeche.blockLinksOk, ConLeche.constNamed?, List.find?, ConstantInfo.name,
      ConstantInfo.toConstantVal, hn1', hn2', eqRecA, eqA, eqReflA, ConLeche.BasisDSL.rule,
      ConLeche.pinLinkOk, show (eqName == eqReflName) = false by decide] at hlinks
    obtain ⟨he12, a, hv2, hsub⟩ := hlinks
    have hl3' : v3.levelParams.length = 2 := hl3
    obtain ⟨p1, q, hv3⟩ : ∃ p1 q, v3.levelParams = [p1, q] := by
      match hq : v3.levelParams, hl3' with
      | [p1, q], _ => exact ⟨p1, q, rfl⟩
    have hq : a = q := by
      rw [hv3] at hsub
      have hu : ConLeche.BasisDSL.u1N ≠ ConLeche.BasisDSL.uN := by decide
      simp [Level.subst, Level.subst.go, hu] at hsub
      exact hsub
    subst hq
    have hv1 : v1.levelParams = [a] := by rw [← he12]; exact hv2
    have hnd3 : ([p1, a] : List Name).Nodup := by
      have : (ConstantInfo.recInfo v3 mI rP isK rs).toConstantVal.levelParams = [p1, a] := hv3
      rw [this] at hn3
      exact ConLeche.nodup_of_nameNodup hn3
    have hne : p1 ≠ a := by
      intro he
      have := (List.nodup_cons.mp hnd3).1
      exact this (by rw [he]; exact List.mem_cons_self)
    have pairs := pinPairs_of_ok (κ := False) (ins := [eqI, eqReflA, eqRecA]) hlist0 rfl (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, rfl, fun hf => hf.elim⟩
      · exact ⟨by decide, rfl, fun hf => hf.elim⟩
      · exact ⟨by decide, rfl, fun hf => hf.elim⟩)
    obtain ⟨env₁, hrs, R⟩ := renRel_chain pairs (fun _ hp => hp) (RenRel.refl False _ E) hrun
    have hrs₀ := hrs
    obtain ⟨g1, g2, g3, hnil⟩ := hrs
    subst hnil
    obtain ⟨-, m₁, hM₁, hL₁⟩ := declBasisEq K m hrs₀
    have hrun' := hrun
    rw [show ConLeche.BasisKind.eqK.storedAt [ConstantInfo.indInfo v1 cp1,
        ConstantInfo.ctorInfo v2 a2 b2' iT2, ConstantInfo.recInfo v3 mI rP isK rs]
        = [eqI.atLps v1.levelParams, eqReflA.atLps v2.levelParams, eqRecA.atLps v3.levelParams]
        from rfl, hv1, hv2, hv3] at hrun'
    obtain ⟨-, -, -, henv₂⟩ := hrun'
    have hEv : ∀ u, m₁.M eqName [u] = eqVal V u := fun u => by
      rw [hM₁]
      show MWith (MWith (MWith m.M eqName (eqLeaf V)) eqReflName (eqReflLeaf V)) eqRecA.name
        (eqRecLeaf V) eqName [u] = _
      rw [MWith_ne _ _ (by decide), MWith_ne _ _ (by decide), MWith_self]; rfl
    have hRv : ∀ vals, m₁.M eqReflName vals = pt := fun vals => by
      rw [hM₁]
      show MWith (MWith (MWith m.M eqName (eqLeaf V)) eqReflName (eqReflLeaf V)) eqRecA.name
        (eqRecLeaf V) eqReflName vals = _
      rw [MWith_ne _ _ (by decide), MWith_self]; rfl
    obtain ⟨m', hM', hL'⟩ := renameEq hne m m₁ hEv hRv
      (fun D hD => m₁.lfp_ok D (by rw [hL₁]; exact List.mem_cons_of_mem _ hD)) R hwf henv₂
    refine ⟨m', ?_, a, hL'⟩
    -- the prefix stores none of the block's names
    have f1 : E.find? eqName = none := Option.isNone_iff_eq_none.mp g1
    have f2 : E.find? eqReflName = none := by
      have := Option.isNone_iff_eq_none.mp g2
      rwa [find?_consC_ne (by decide)] at this
    have f3 : E.find? (eqName.str "rec") = none := by
      have := Option.isNone_iff_eq_none.mp g3
      rwa [find?_consC_ne (by decide), find?_consC_ne (by decide)] at this
    intro n hn
    have ne : ∀ {x : Name}, E.find? x = none → x ≠ n := fun hx he => by
      subst he; rw [hx] at hn; exact nomatch hn
    rw [hM', hM₁]
    show m.M n = MWith (MWith (MWith m.M eqName (eqLeaf V)) eqReflName (eqReflLeaf V))
      (eqName.str "rec") (eqRecLeaf V) n
    rw [MWith_ne _ _ (ne f3).symm, MWith_ne _ _ (ne f2).symm, MWith_ne _ _ (ne f1).symm]

/-! ## A quotient record -/

/-- **One new constant at other names**: a quotient record's.  Nothing older reads the head's
level-parameter names (a reference is positional), so only the head differs; the same model,
the prefix's records. -/
theorem renameHead {E env env' : Env} {pin p' : ConstantInfo} {L₀ : List ConstantInfo}
    (mE : EnvModel V E) (m : EnvModel V env) (R : RenRel False L₀ E env env')
    (hwf : EnvWF env')
    (henv : env = ⟨pin :: E.consts, E.tables⟩) (henv' : env' = ⟨p' :: E.consts, E.tables⟩)
    (hnm : p'.name = pin.name) (hfresh : E.find? pin.name = none)
    (hrules : ∀ cv mI rP isK rules, p' = .recInfo cv mI rP isK rules →
      ∀ r ∈ rules, RecRule.fire r ≠ .plain)
    (hpre : ∀ D ∈ mE.lfpBlocks, LfpOk env m.M D) :
    ∃ m' : EnvModel V env', m'.M = m.M ∧ m'.lfpBlocks = mE.lfpBlocks := by
  have h := R.ren
  have fh' : env'.find? pin.name = some p' := by
    subst henv'
    rw [ConLeche.Env.find?_cons]; exact ite_eq_left hnm
  have haway : ∀ {n : Name}, pin.name ≠ n →
      env.find? n = E.find? n ∧ env'.find? n = E.find? n := by
    intro n hn
    constructor
    · subst henv
      rw [ConLeche.Env.find?_cons, ite_eq_right hn]
    · subst henv'
      rw [ConLeche.Env.find?_cons, ite_eq_right (by rw [hnm]; exact hn)]
  have hsameN : ∀ {n : Name}, pin.name ≠ n → env'.find? n = env.find? n := fun hn => by
    rw [(haway hn).1, (haway hn).2]
  have hstored : ∀ {n : Name}, (E.find? n).isSome = true → pin.name ≠ n := by
    intro n hs he
    rw [← he, hfresh] at hs
    exact nomatch hs
  have hold : ∀ {n : Name} {cv mI rP isK rules}, E.find? n = some (.recInfo cv mI rP isK rules) →
      ∀ r ∈ rules, ∃ cvj a b iT, E.find? (RecRule.ctor r) = some (.ctorInfo cvj a b iT) :=
    fun hf r hr => mE.laws.rec_ctors _ _ _ _ _ _ hf r hr
  have hlink : ∀ n ci, env'.find? n = some ci → reservedBasisNames.contains n = true →
      PinLinked env' n ci := by
    intro n ci hf hres cv mI rP isK rules hci rl hrl hpl cvj cnP cnF iT hfc us hus
    subst hci
    by_cases he : pin.name = n
    · subst he
      rw [fh'] at hf
      exact absurd hpl (hrules _ _ _ _ _ (Option.some.inj hf) rl hrl)
    · have ha := haway he
      have hE : E.find? n = some (.recInfo cv mI rP isK rules) := by rw [← ha.2]; exact hf
      obtain ⟨-, -, -, hlkE, -⟩ := mE.laws.basis_pinned n _ hE hres
      obtain ⟨cj, a, b, iT', hcj⟩ := hold hE rl hrl
      have hne := hstored (n := RecRule.ctor rl) (by rw [hcj]; rfl)
      exact hlkE cv mI rP isK rules rfl rl hrl hpl cvj cnP cnF iT
        (by rw [← (haway hne).2]; exact hfc) us hus
  have hstable : ∀ n cv mI rP isK rules,
      env'.find? n = some (.recInfo cv mI rP isK rules) →
      (reservedBasisNames.contains n = false ∨ isK = false) →
      ∀ r ∈ rules, env'.find? (RecRule.ctor r) = env.find? (RecRule.ctor r) ∧
        ∀ cvj a b iT, env.find? (RecRule.ctor r) = some (.ctorInfo cvj a b iT) →
          ctorTypeFamily env'.find? cvj = ctorTypeFamily env.find? cvj := by
    intro n cv mI rP isK rules hf _ r hr
    obtain ⟨cvj₀, a₀, b₀, iT₀, hc₀⟩ :=
      RecCtorsStored.ren m.laws.rec_ctors h n cv mI rP isK rules hf r hr
    have hne : pin.name ≠ RecRule.ctor r := by
      intro he
      rw [← he, fh'] at hc₀
      have hp := Option.some.inj hc₀
      by_cases hn : pin.name = n
      · subst hn
        rw [fh', hp] at hf
        exact nomatch Option.some.inj hf
      · have hE : E.find? n = some (.recInfo cv mI rP isK rules) := by
          rw [← (haway hn).2]; exact hf
        obtain ⟨_, _, _, _, hc⟩ := hold hE r hr
        exact hstored (n := RecRule.ctor r) (by rw [hc]; rfl) he
    refine ⟨hsameN hne, fun cvj a' b' iT' hfj =>
      ctorTypeFamilyS_ind_congr fun T us' hT cvT capsT => ?_⟩
    have hfE : E.find? (RecRule.ctor r) = some (.ctorInfo cvj a' b' iT') := by
      rw [← (haway hne).1]; exact hfj
    have hres := (mE.wf.consts _ (ConLeche.Env.find?_mem hfE)).2.2.1
    have hTs := ConLeche.Expr.find?_isSome_of_piResult_getAppFn_const hres hT
    rw [hsameN (hstored hTs)]
  exact m.rename h hwf hlink hstable mE.lfpBlocks fun D hD =>
    lfpOkS_prefix R (mE.lfp_ok D hD).2.1 (hpre D hD)

/-- **The stored `Quot`'s form, as the checker reads it**: `quotStoredLifted` gives the form of
the copy stored. -/
theorem quotStoredLifted_of {find? : Name → Option ConstantInfo} {b : Bool} {q : Name}
    (h : find? quotName = some ((quotAOf b).atLps [q])) : ConLeche.quotStoredLifted find? = b := by
  unfold ConLeche.quotStoredLifted
  rw [h]
  dsimp only
  cases b
  · cases hb : ((quotAOf false).atLps [q]).toConstantVal.beqP
        ((quotAOf true).toConstantVal.atLps ((quotAOf false).atLps [q]).toConstantVal.levelParams)
    · rfl
    · have e := congrArg (fun cv => pinFormOf (.indInfo cv {})) (ConstantVal.eq_of_beqP hb)
      change false = true at e
      cases e
  · simp [atLps_cv, ConstantVal.beqP, ConstantVal.atLps]

/-- **A quotient record, at its names** (`declQuotPB_at`): the slot at the pin's names, in the
form it declares (`declQuot`), renamed to the record's. -/
theorem basisS_at_quot (K : ConsTransport V) (m : EnvModel V E) {k : ConLeche.QuotKind}
    {cv : ConstantVal} {env₂ : Env}
    (h : ConLeche.Semantics.DeclQuotRun E k cv env₂) (hwf : EnvWF env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      ∃ lf, m'.M (quotPin k).name = quotLeafK V lf k := by
  obtain ⟨hhit, hp, hform, hfr, rfl⟩ := h
  have hat : quotAt k cv = (ConLeche.quotPinOf (ConLeche.quotLifted k cv) k).atLps cv.levelParams :=
    rfl
  -- `Quot.sound` is in the stored `Quot`'s form (`quotFormOk`)
  have hformB : k = .sound →
      ∃ q, E.find? quotName = some ((quotAOf (ConLeche.quotLifted k cv)).atLps [q]) := by
    rintro rfl
    have hQ : (E.find? quotName).isSome = true := by
      simp only [ConLeche.quotPredsOk, Bool.and_eq_true] at hp; exact hp.1.2
    obtain ⟨b', q, hq⟩ := quotStored m.laws.basis_pinned hQ
    simp only [ConLeche.quotFormOk, beq_iff_eq] at hform
    refine ⟨q, ?_⟩
    rw [hq, ← hform, quotStoredLifted_of hq]
  unfold ConLeche.quotPinHit ConLeche.quotPinHitAt at hhit
  rw [hat] at hfr hwf ⊢
  generalize ConLeche.quotLifted k cv = b at hhit hformB hfr hwf ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hhit
  obtain ⟨⟨hnd, hlen⟩, -⟩ := hhit
  have hname : ((ConLeche.quotPinOf b k).atLps cv.levelParams).name =
      (ConLeche.quotPinOf b k).name := atLps_name _ _
  have hpn : (ConLeche.quotPinOf b k).name = (quotPin k).name := by cases b <;> cases k <;> rfl
  have hfr₀ : (E.find? (quotPin k).name).isNone = true := by rw [← hpn, ← hname]; exact hfr
  obtain ⟨m₁, lf, hM₁, hL₁⟩ := declQuot K b m hp hformB hfr₀
  have hres : reservedBasisNames.contains (ConLeche.quotPinOf b k).name = true := by
    cases b <;> cases k <;> decide
  have hpi : pinnedInfoAt b (ConLeche.quotPinOf b k).name = ConLeche.quotPinOf b k := by
    cases b <;> cases k <;> rfl
  have hlps : ((ConLeche.quotPinOf b k).atLps cv.levelParams).toConstantVal.levelParams
      = cv.levelParams := by rw [atLps_cv]; rfl
  have hc : PinCopy (ConLeche.quotPinOf b k) (pinnedInfoAt b (ConLeche.quotPinOf b k).name) := by
    rw [hpi]; cases b <;> cases k <;> exact ⟨rfl, by decide, rfl⟩
  have hc' : PinCopy ((ConLeche.quotPinOf b k).atLps cv.levelParams)
      (pinnedInfoAt b (ConLeche.quotPinOf b k).name) := by
    rw [hpi]
    exact ⟨by rw [hlps], by rw [hlps]; exact ConLeche.nodup_of_nameNodup hnd,
      by rw [hlps]; exact hlen⟩
  have hfE : E.find? (ConLeche.quotPinOf b k).name = none := by
    rw [hpn]; exact Option.isNone_iff_eq_none.mp hfr₀
  have R := (RenRel.refl False [ConLeche.quotPinOf b k] E).cons hres hc hc' (fun hf => hf.elim)
    List.mem_cons_self hfE
  obtain ⟨m', hM', hL'⟩ := renameHead (p' := (ConLeche.quotPinOf b k).atLps cv.levelParams)
    m m₁ R hwf rfl rfl hname hfE
    (fun cv₂ mI rP isK rules he r hr hpl => by
      -- the eliminators' rules carry their levels
      cases k with
      | type | ctor | sound => cases b <;> exact nomatch he
      | lift | ind =>
        cases b <;>
        · have he' := he
          change ConstantInfo.recInfo _ _ _ _ _ = _ at he'
          injection he' with _ _ _ _ e4
          subst e4
          obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hr
          obtain rfl := List.mem_singleton.mp hrp
          exact nomatch hpl)
    (fun D hD => m₁.lfp_ok D (hL₁ ▸ hD))
  refine ⟨m', fun n hn => ?_, hL', lf, by rw [hM', hM₁, MWith_self]⟩
  have hne : (quotPin k).name ≠ n := by
    rintro rfl; rw [← hpn, hfE] at hn; exact nomatch hn
  rw [hM', hM₁, MWith_ne _ _ (Ne.symm hne)]

/-! ## The dispatcher -/

/-- **A pinned block, at the record's names, on values** (`declBasisPB_at`): the model agrees
with the prefix's on the prefix and records the block's datum in front of the prefix's. -/
theorem basisS_at (K : ConsTransport V) (m : EnvModel V E) {env₂ : Env}
    {kind : ConLeche.BasisKind} {block : List ConstantInfo} (hk : kind ≠ .quotK)
    (hOk : ConLeche.pinListOk block kind.decls = true)
    (hrun : BasisInstallRun E (kind.storedAt block) env₂) (hwf : EnvWF env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn E m.M m'.M ∧ ∃ D, m'.lfpBlocks = D :: m.lfpBlocks := by
  simp only [ConLeche.pinListOk, Bool.and_eq_true] at hOk
  obtain ⟨hlist, hlinks⟩ := hOk
  cases kind with
  | quotK => exact absurd rfl hk
  | natK =>
    obtain ⟨m', hag, hl⟩ := basisS_at_natK K m hlist hrun hwf
    exact ⟨m', hag, _, hl⟩
  | emptyK =>
    obtain ⟨m', hag, hl⟩ := basisS_at_emptyK K m hlist hrun hwf
    exact ⟨m', hag, _, hl⟩
  | falseK =>
    obtain ⟨m', hag, hl⟩ := basisS_at_falseK K m hlist hrun hwf
    exact ⟨m', hag, _, hl⟩
  | eqK =>
    obtain ⟨m', hag, p, hl⟩ := basisS_at_eqK K m hlist hlinks hrun hwf
    exact ⟨m', hag, _, hl⟩

end ConLeche.Model
