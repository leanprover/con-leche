module

public import ConLeche.Model.BasisCons

public section

/-!
# A basis cons on values: the collapsed rows (task NOTERM, L4)

The value form of `Model/BasisStep.lean`.  At a basis cons the new constant is pinned (no
definition, no literal operation, never a tower entry), so of the extension's laws only
`nat_heads` (bespoke at the `Nat` block), `eq_law` (bespoke at the `Eq` block), `rec_rules` (a
recursor's own rows) and `basis_pinned` (its pin) involve the head; the others move along the
agreement with the prefix.

The transports of the laws other tiers own are taken as one bundle, `ConsTransport`: the
literal tier's (`nat_ops`, `div_mod`: `Model/NatEqs`, `Model/DivMod`), the rules tier's
(`rec_rows`, `tower_ok`: L3's `RecRulesCons` on values) and the block records' (`lfp`: L5's).
Each is stated at the whole prefix model and the grown model agreeing with it, so that any of
their proofs fits.  The basis blocks (`Model/Basis{Empty,False,Blocks}S.lean`, the `Eq`/`Quot`
blocks) are proved over the bundle; the assembly (L6) supplies it.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable (V : Type w) [SetTheory V]

/-- **The fresh-cons transports of the laws other tiers own** (see the module docstring). -/
structure ConsTransport : Prop where
  /-- the structural-`Nat` recurrences, off a certified name -/
  nat_ops : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → c₀.name ∉ ConLeche.natOpNames → NatOps (env.consC c₀) M'
  /-- the WF operations' clauses, off a certified name -/
  div_mod : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → c₀.name ∉ ConLeche.natDivModNames → DivMod (env.consC c₀) M'
  /-- the byte array operations' recurrences, off a certified name -/
  byte_ops : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → c₀.name ∉ ConLeche.byteOpNames → ByteOps (env.consC c₀) M'
  /-- the string literal's UTF-8 law (a constant's cons adds no table) -/
  str_law : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → StrLaw (env.consC c₀) M'
  /-- `String.ofList`'s law, off its name -/
  str_of_list : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → c₀.name ≠ ConLeche.stringOfListName → StrOfListLaw (env.consC c₀) M'
  /-- `Char.ofNat`'s law, off its name -/
  char_of_nat : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → c₀.name ≠ ConLeche.charOfNatName → CharOfNatLaw (env.consC c₀) M'
  /-- a prefix recursor's rows -/
  rec_rows : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' →
    ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
      (rules : List RecRule), env.find? n = some (.recInfo cv mI rP isK rules) →
      ∀ rl ∈ rules, RecRuleLaw (env.consC c₀) M' φ n cv mI rP isK rl
  /-- the tower projection law (a constant's cons adds no table) -/
  tower_ok : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → ∀ φ : Name → Nat, TowerOk (env.consC c₀) M' φ
  /-- the recorded blocks' clauses -/
  lfp : ∀ {env : Env} (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V}, env.find? c₀.name = none → EnvWF (env.consC c₀) →
    AgreeOn env m.M M' → ∀ D ∈ m.lfpBlocks, LfpOk (env.consC c₀) M' D

variable {V} {env : Env}

/-- **The fired ι contract at a cons**: the prefix's rows transport, the head's own rows (a
recursor's) are given. -/
theorem recRulesS_cons (K : ConsTransport V) (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V} (hfresh : env.find? c₀.name = none)
    (hwf : EnvWF (env.consC c₀)) (hag : AgreeOn env m.M M')
    (hnew : ∀ φ cv mI rP isK rules, c₀ = .recInfo cv mI rP isK rules →
      ∀ rl ∈ rules, RecRuleLaw (env.consC c₀) M' φ c₀.name cv mI rP isK rl) :
    RecRules (env.consC c₀) M' := by
  intro φ n cv mI rP isK rules hf rl hrl
  by_cases hn : c₀.name = n
  · subst hn
    rw [ConLeche.Env.find?_cons_self] at hf
    exact hnew φ cv mI rP isK rules (Option.some.inj hf) rl hrl
  · rw [find?_consC_ne hn] at hf
    exact K.rec_rows m hfresh hwf hag φ n cv mI rP isK rules hf rl hrl

/-- **The fired ι contract at a cons that is no recursor with rules**. -/
theorem recRulesS_cons_fresh (K : ConsTransport V) (m : EnvModel V env) {c₀ : ConstantInfo}
    {M' : Name → List Nat → V} (hfresh : env.find? c₀.name = none)
    (hwf : EnvWF (env.consC c₀)) (hag : AgreeOn env m.M M')
    (hnotrec : ∀ cv mI rP isK rules, c₀ = .recInfo cv mI rP isK rules → rules = []) :
    RecRules (env.consC c₀) M' :=
  recRulesS_cons K m hfresh hwf hag fun _ cv mI rP isK rules hc rl hrl => by
    rw [hnotrec cv mI rP isK rules hc] at hrl; exact nomatch hrl

/-- **The laws at a basis cons, on values.**  The head `c₀` is valued `A`; the collapsed rows
are discharged here, the four that can involve the head (`nat_heads`, `eq_law`, `rec_rules`, the
head's pin) are premises — at a cons off `Nat`/`Eq`/recursors with rules they are
`natHeadsS_cons_offNat`, `eqLawS_cons_fresh`, `recRulesS_cons_fresh`. -/
theorem basisLaws (K : ConsTransport V) (m : EnvModel V env)
    {c₀ : ConstantInfo} (A : List Nat → V)
    (hfresh : env.find? c₀.name = none) (hwf : EnvWF (env.consC c₀))
    (hop : ConLeche.natOpName c₀.name = false)
    (hred : (∀ cv, c₀ ≠ .axiomInfo cv) ∨ c₀.name ∉ ConLeche.reduceOpNames)
    (hctors : ∀ cvR mI rP isK rules, c₀ = .recInfo cvR mI rP isK rules →
      ∀ r ∈ rules, ∃ cvj cnP cnF iT,
        env.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF iT))
    (hpin : ConLeche.reservedBasisNames.contains c₀.name = true → BasisHead env A c₀)
    (hnh : NatHeads (env.consC c₀) (MWith m.M c₀.name A))
    (heq : EqLaw (env.consC c₀) (MWith m.M c₀.name A))
    (hrec : RecRules (env.consC c₀) (MWith m.M c₀.name A)) :
    EnvLaws V (env.consC c₀) (MWith m.M c₀.name A) :=
  have hag := agreeOn_MWith (M := m.M) A hfresh
  { proj_ok := ConLeche.Verify.ProjOkT.cons m.laws.proj_ok m.wf hfresh
    rec_ctors := ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh hctors
    nat_heads := hnh
    nat_ops := K.nat_ops m hfresh hwf hag (ConLeche.not_mem_natOpNames_of hop).1
    div_mod := K.div_mod m hfresh hwf hag (ConLeche.not_mem_natOpNames_of hop).2.1
    byte_ops := K.byte_ops m hfresh hwf hag (ConLeche.not_mem_natOpNames_of hop).2.2
    str_law := K.str_law m hfresh hwf hag
    str_of_list := K.str_of_list m hfresh hwf hag (ConLeche.not_ofListGate_of hop).1
    char_of_nat := K.char_of_nat m hfresh hwf hag (ConLeche.not_ofListGate_of hop).2
    eq_law := heq
    rec_rules := hrec
    reduce_ops := reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag hred
    tower_ok := K.tower_ok m hfresh hwf hag
    basis_pinned := basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag
      fun hres => by rw [MWith_self]; exact hpin hres }

/-- **The P step at a basis cons, on values**: `basisLaws` with the head's type law
(`hty`) and constructor-arity law (`hctor`: a basis constructor's installer values it as the
point at a wrong level count; vacuous off a constructor, `CtorArity.of_not_ctor`), the
recorded blocks' clauses from the bundle. -/
@[expose] noncomputable def EnvModel.basisCons (K : ConsTransport V) (m : EnvModel V env)
    {c₀ : ConstantInfo} (A : List Nat → V)
    (hfresh : env.find? c₀.name = none) (hwf : EnvWF (env.consC c₀))
    (hop : ConLeche.natOpName c₀.name = false)
    (hnotdefn : ∀ cv v hint, c₀ ≠ .defnInfo cv v hint)
    (hred : (∀ cv, c₀ ≠ .axiomInfo cv) ∨ c₀.name ∉ ConLeche.reduceOpNames)
    (hctors : ∀ cvR mI rP isK rules, c₀ = .recInfo cvR mI rP isK rules →
      ∀ r ∈ rules, ∃ cvj cnP cnF iT,
        env.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF iT))
    (hpin : ConLeche.reservedBasisNames.contains c₀.name = true → BasisHead env A c₀)
    (hty : ConstTy (MWith m.M c₀.name A) c₀)
    (hctor : CtorArity (MWith m.M c₀.name A) c₀)
    (hnh : NatHeads (env.consC c₀) (MWith m.M c₀.name A))
    (heq : EqLaw (env.consC c₀) (MWith m.M c₀.name A))
    (hrec : RecRules (env.consC c₀) (MWith m.M c₀.name A)) :
    EnvModel V (env.consC c₀) :=
  m.consS hwf (agreeOn_MWith (M := m.M) A hfresh) hty (Defn.of_not_defn hnotdefn) hctor
    (basisLaws K m A hfresh hwf hop hred hctors hpin hnh heq hrec)
    (K.lfp m hfresh hwf (agreeOn_MWith (M := m.M) A hfresh))

/-- A basis cons as the step's conclusion shape: the grown model and the prefix's records. -/
theorem EnvModel.basisCons_exists (K : ConsTransport V) (m : EnvModel V env)
    {c₀ : ConstantInfo} (A : List Nat → V)
    (hfresh : env.find? c₀.name = none) (hwf : EnvWF (env.consC c₀))
    (hop : ConLeche.natOpName c₀.name = false)
    (hnotdefn : ∀ cv v hint, c₀ ≠ .defnInfo cv v hint)
    (hred : (∀ cv, c₀ ≠ .axiomInfo cv) ∨ c₀.name ∉ ConLeche.reduceOpNames)
    (hctors : ∀ cvR mI rP isK rules, c₀ = .recInfo cvR mI rP isK rules →
      ∀ r ∈ rules, ∃ cvj cnP cnF iT,
        env.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF iT))
    (hpin : ConLeche.reservedBasisNames.contains c₀.name = true → BasisHead env A c₀)
    (hty : ConstTy (MWith m.M c₀.name A) c₀)
    (hctor : CtorArity (MWith m.M c₀.name A) c₀)
    (hnh : NatHeads (env.consC c₀) (MWith m.M c₀.name A))
    (heq : EqLaw (env.consC c₀) (MWith m.M c₀.name A))
    (hrec : RecRules (env.consC c₀) (MWith m.M c₀.name A)) :
    ∃ m' : EnvModel V (env.consC c₀), m'.M = MWith m.M c₀.name A ∧
      m'.lfpBlocks = m.lfpBlocks :=
  ⟨EnvModel.basisCons K m A hfresh hwf hop hnotdefn hred hctors hpin hty hctor hnh heq hrec,
    rfl, rfl⟩

theorem EnvModel.basisCons_M (K : ConsTransport V) (m : EnvModel V env)
    {c₀ : ConstantInfo} (A : List Nat → V) (hfresh hwf hop hnotdefn hred hctors hpin hty hctor hnh
      heq hrec) :
    (EnvModel.basisCons K m (c₀ := c₀) A hfresh hwf hop hnotdefn hred hctors hpin hty hctor hnh
      heq hrec).M = MWith m.M c₀.name A := rfl

theorem EnvModel.basisCons_lfpBlocks (K : ConsTransport V) (m : EnvModel V env)
    {c₀ : ConstantInfo} (A : List Nat → V) (hfresh hwf hop hnotdefn hred hctors hpin hty hctor hnh
      heq hrec) :
    (EnvModel.basisCons K m (c₀ := c₀) A hfresh hwf hop hnotdefn hred hctors hpin hty hctor hnh
      heq hrec).lfpBlocks = m.lfpBlocks := rfl

end ConLeche.Model
