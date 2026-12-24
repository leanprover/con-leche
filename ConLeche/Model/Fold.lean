module

import ConLeche.Model.Capstone
public import ConLeche.Model.ProofLeaves
public import ConLeche.Model.Cover
public import ConLeche.Model.BasisAtBlock
public import ConLeche.Model.AxiomPin
import ConLeche.Model.ReduceOps
import ConLeche.Model.DivModCert
import ConLeche.Model.ByteEqs
public import ConLeche.IsModelWithAxioms
public import ConLeche.Semantics.Bridge.Sound
public import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.BasisBlock
import ConLeche.Model.StrCert
import ConLeche.Model.OfListCert
import ConLeche.Verify.Cached.PushChain

public section

/-!
# The declaration fold on values, and the capstone (task NOTERM, L6a)

`pureRun_models` carries `FoldInv` — an environment model (`EnvModel`) with coverage (`LfpCover`),
`Nat`'s block stored at once (`NatFacts`) and every proof the point (`ProofLeaves`) — through an
accepted run of the pure fold (`PureRun`), from any environment that has it: the empty one, or a
module's context.  Where axioms are allowed, it carries it up to the first non-standard axiom
whose type is empty in the model; `FoldInv.no_Empty`/`FoldInv.no_False` are the capstones at the invariant.

**One step** (`declStepS`): the input model is first re-valued off the stored names
(`EnvModel.normalize`, `Model/Install.lean`), so that the claims hold at it (`checkSound`,
`Model/Capstone.lean`).  Then by the declaration's kind:

* `def`/`theorem`/`opaque`/`axiom`: L4's harvest (`harvestDefn`, `harvestThm`,
  `harvestOpaque`, `harvestAxiom`) with the laws other tiers own at the extension
  (`OwnedLaws`): the literal operations' installs (`natOpsS_install`, `divModS_install`,
  L4) at their own names, the fresh-cons transports (`consTransport`) elsewhere.  A
  compiler-trust opaque is valued by `reduceLeafS` (`reduceOpsS_install`), not the harvest's
  `valueLeaf` (they differ off the operation's arity), so it is consed here
  (`opaqueReduceStep`).  Coverage crosses by `LfpCover.cons` (no inductive, no constructor);
* a quotient record, a pinned block: L4's `basisS_at_quot`, `basisS_at_*K`;
* an unpinned block: **the uniform install, a hypothesis** (`IndTier.install`).

**The inductive tier's contract** (`IndTier`) is everything the fold takes from the inductive
lanes: the install of a checked block, and coverage across the steps that store an inductive
(the pinned blocks, the quotient records).  The fold's steps carry it as their one
hypothesis (`hind`); `Model/IndTier.lean` builds it (`indTier`) and states the pure checker's capstones (`no_proof_of_Empty_pure`,
`no_proof_of_False_pure`), which cannot live here: the block install imports this module.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.Semantics (DeclRun DeclIndRunDispatchK DeclDefnRun DeclThmRun DeclOpaqueRun
  DeclAxiomRun DeclQuotRun BasisInstallRun BlockRun)
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint
  Declaration checkDecl checkDeclsPure pureOps ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {allow : Bool} {pins : List ConLeche.NatOpPinSet}

/-! ## The inductive tier's contract -/

/-- **Which datum a pinned block records** (`basisS_at_natK`, `basisS_at_emptyK`,
`basisS_at_falseK`, `basisS_at_eqK`). -/
@[expose] def BasisDatum (V : Type w) [SetTheory V] : ConLeche.BasisKind → LfpDatum V → Prop
  | .natK, D => D = natLfp (V := V) ConLeche.natName ConLeche.natZeroName ConLeche.natSuccName
  | .emptyK, D => D = emptyLfp (V := V) ConLeche.emptyName 1
  | .falseK, D => D = emptyLfp (V := V) ConLeche.falseName 0
  | .eqK, D => ∃ p, D = eqDatumAt V p
  | .quotK, _ => False

/-- **The inductive tier's contract** (`indTier`,
`Model/IndTier.lean`, builds it).

* `install` — **the uniform block install**: at a recognised block taking no reserved name,
  from a model valued as the base off the stored names (`OffBase`, so the claims hold at it:
  `checkSound`) with coverage and `NatFacts`, the checked block's run gives a model at the
  installed environment agreeing with the input on the prefix, with coverage and `NatFacts`.
  Proved by `blockInstall` (`Model/Inductives/Install.lean`): the new constants' type
  laws, the constructors' arity laws, the recursors' rules (`RecRules`), the tables' tower
  laws (`TowerOk`), the block's lfp record (`EnvModel.addLfp`) and the transports of the
  prefix's laws are all inside the produced `EnvModel`.
* `basis_cover`, `quot_cover` — **coverage across the steps that store an inductive but are
  not the uniform install**: a pinned block (whose model is L4's `basisS_at_*K`, recording the
  datum `BasisDatum`) and a quotient record (`basisS_at_quot`, storing `Quot` and `Quot.mk`).
  Proved by `basisCover` and `quotCover` (`Model/BasisCover.lean`). -/
structure IndTier (V : Type w) [SetTheory V] : Prop where
  install : ∀ {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : ConLeche.BlockShape} (m : EnvModel V env),
    OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.readBlock nPd block = .ok p₀ →
    (∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false) →
    BlockRun env block p₀ env₂ → EnvWF env₂ →
    (∀ M' : Name → List Nat → V, AgreeOn env m.M M' → StrLaw env₂ M') →
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] ∧ NatFacts env₂
  basis_cover : ∀ {E env₂ : Env} {kind : ConLeche.BasisKind} {block : List ConstantInfo}
    (m : EnvModel V E) (m' : EnvModel V env₂) (D : LfpDatum V),
    LfpCover m [] → kind ≠ .quotK → ConLeche.pinListOk block kind.decls = true →
    BasisInstallRun E (kind.storedAt block) env₂ → EnvWF env₂ →
    AgreeOn E m.M m'.M → m'.lfpBlocks = D :: m.lfpBlocks → BasisDatum V kind D →
    LfpCover m' []
  quot_cover : ∀ {E env₂ : Env} {k : ConLeche.QuotKind} {cv : ConstantVal}
    (m : EnvModel V E) (m' : EnvModel V env₂),
    LfpCover m [] → DeclQuotRun E k cv env₂ → EnvWF env₂ →
    AgreeOn E m.M m'.M → m'.lfpBlocks = m.lfpBlocks → LfpCover m' []

/-! ## The fold invariant -/

/-- **The fold invariant at `env`, `M` its model**: `M` agrees on the stored names with a covered
environment model, `Nat`'s block is stored at once, and every proof is the point. -/
structure FoldInv (V : Type w) [SetTheory V] (env : Env) (M : Name → List Nat → V) : Prop where
  proofs : ProofLeaves env M
  model : ∃ m : EnvModel V env, LfpCover m [] ∧ NatFacts env ∧ AgreeOn env m.M M

/-- The invariant at the empty environment. -/
theorem FoldInv.empty : FoldInv V Env.empty baseM :=
  ⟨ProofLeaves.empty _, EnvModel.base, lfpCover_empty EnvModel.base_lfpBlocks,
    ⟨fun h => by rcases h with h | h | h <;> exact nomatch h⟩, fun _ _ => rfl⟩

/-- **The invariant reads the model only at the stored names.** -/
theorem FoldInv.agree {env : Env} {M M' : Name → List Nat → V} (h : FoldInv V env M)
    (hM : AgreeOn env M M') : FoldInv V env M' := by
  obtain ⟨hPL, m, hcov, hN, hag⟩ := h
  exact ⟨hPL.agree m.wf hM, m, hcov, hN, fun n hn => (hag n hn).trans (hM n hn)⟩

/-- The invariant's model. -/
theorem FoldInv.nonempty {env : Env} {M : Name → List Nat → V} (h : FoldInv V env M) :
    Nonempty (EnvModel V env) :=
  h.model.elim fun m _ => ⟨m⟩

/-! ## Model-free step facts (from the old fold) -/

/-- With distinct names, a stored constant is the one its name finds. -/
theorem find?_self_of_nodup {env : Env} (hnd : (env.consts.map (·.name)).Nodup)
    {c : ConstantInfo} (hc : c ∈ env.consts) : env.find? c.name = some c := by
  show env.consts.find? (·.name == c.name) = some c
  generalize env.consts = l at hnd hc
  induction l with
  | nil => exact nomatch hc
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have hne : a.name ≠ c.name := fun he => hnd.1 (he ▸ List.mem_map_of_mem hc)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hc

/-- A step that adds constants, none of `Nat`'s block's, and no table. -/
@[expose] def PlainStep (env env₂ : Env) : Prop :=
  ∃ new : List ConstantInfo, env₂.consts = new ++ env.consts ∧ env₂.tables = env.tables ∧
    ∀ c ∈ new, c.name ≠ ConLeche.natName ∧ c.name ≠ ConLeche.natZeroName ∧
      c.name ≠ ConLeche.natSuccName

theorem PlainStep.nat {env env₂ : Env} (h : PlainStep env env₂) (hN : NatFacts env) :
    NatFacts env₂ := by
  obtain ⟨new, hnew, -, hres⟩ := h
  exact hN.append hnew hres

/-- A declaration's constant, stored under an unreserved name. -/
theorem PlainStep.cons {env : Env} {c : ConstantInfo}
    (h : ConLeche.reservedBasisNames.contains c.name = false) :
    PlainStep env (env.consC c) :=
  ⟨[c], rfl, rfl, fun _ hc => by
    rw [List.mem_singleton.mp hc]; exact nat_names_of_unreserved h⟩

/-- A quotient record is a plain step. -/
theorem plainStep_quot {env env₂ : Env} {k : ConLeche.QuotKind} {cv : ConstantVal}
    (h : DeclQuotRun env k cv env₂) : PlainStep env env₂ := by
  obtain ⟨-, -, -, -, rfl⟩ := h
  refine ⟨[_], rfl, rfl, fun _ hc => ?_⟩
  rw [List.mem_singleton.mp hc, ConLeche.quotAt_name]
  cases k <;> decide

/-- **Constants pushed under distinct fresh names** are pushed one by one, each fresh. -/
theorem basisInstallRun_of_push :
    ∀ {L : List ConstantInfo} {env : Env}, (L.map (·.name)).Nodup →
      (∀ n ∈ L.map (·.name), env.find? n = none) →
      BasisInstallRun env L (env.pushDelta L [])
  | [], env, _, _ => by simp [BasisInstallRun, ConLeche.Env.pushDelta]
  | ci :: rest, env, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    refine ⟨Option.isNone_iff_eq_none.mpr (hfr _ List.mem_cons_self), ?_⟩
    have h := basisInstallRun_of_push (env := ⟨ci :: env.consts, env.tables⟩) hnd.2
      fun n hn => by
        rw [ConLeche.Env.find?_cons, ite_eq_right fun he => ?_]
        · exact hfr n (List.mem_cons_of_mem _ hn)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
          exact hnd.1 c hc he.symm
    simpa [ConLeche.Env.pushDelta] using h

/-- What a pinned block stores, as a prefix of the constants. -/
theorem basisInstallRun_consts :
    ∀ {L : List ConstantInfo} {env env₂ : Env}, BasisInstallRun env L env₂ →
      env₂.consts = L.reverse ++ env.consts ∧ env₂.tables = env.tables
  | [], _, _, h => by
    obtain rfl := h
    exact ⟨rfl, rfl⟩
  | ci :: rest, _, _, h => by
    obtain ⟨hc, ht⟩ := basisInstallRun_consts h.2
    refine ⟨?_, ht⟩
    rw [hc]
    simp

/-- A pinned block's stored names are the pin's. -/
theorem storedAt_names :
    ∀ (pins block : List ConstantInfo), pins.length = block.length →
      (List.zipWith (fun pin c => pin.atLps c.toConstantVal.levelParams) pins block).map (·.name)
        = pins.map (·.name)
  | [], _, _ => rfl
  | _ :: _, [], h => nomatch h
  | p :: ps, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, List.map_cons, ConLeche.Verify.atLps_name]
    rw [storedAt_names ps bs h]

/-- **A pinned block keeps `Nat`'s block whole.** -/
theorem natFacts_basis {env env₂ : Env} {kind : ConLeche.BasisKind}
    {block : List ConstantInfo}
    (hN : NatFacts env) (hk : ConLeche.basisNameHit block = some kind)
    (h : BasisInstallRun env (kind.storedAt block) env₂) : NatFacts env₂ := by
  obtain ⟨hc, -⟩ := basisInstallRun_consts h
  have hn : kind.decls.map (·.name) = block.map (·.name) := by
    have := List.find?_some hk
    simpa using this
  have hlen : kind.installed.length = block.length := by
    have := congrArg List.length hn
    simp only [List.length_map] at this
    rw [← this]
    cases kind <;> rfl
  have hnames' : (kind.storedAt block).map (·.name) = kind.installed.map (·.name) :=
    storedAt_names kind.installed block hlen
  have hmem : ∀ c ∈ (kind.storedAt block).reverse, c.name ∈ kind.installed.map (·.name) := by
    intro c hc'
    rw [← hnames']
    exact List.mem_map.mpr ⟨c, List.mem_reverse.mp hc', rfl⟩
  have hfound : ∀ n, n ∈ kind.installed.map (·.name) → (env₂.find? n).isSome = true := by
    intro n hn'
    rw [← hnames'] at hn'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hn'
    show (env₂.consts.find? (·.name == c.name)).isSome = true
    rw [List.find?_isSome]
    exact ⟨c, by rw [hc]; exact List.mem_append_left _ (List.mem_reverse.mpr hcm), by simp⟩
  have hnew : ∀ c ∈ (kind.storedAt block).reverse, kind ≠ .natK →
      c.name ≠ ConLeche.natName ∧ c.name ≠ ConLeche.natZeroName ∧
        c.name ≠ ConLeche.natSuccName := by
    intro c hc' hne
    have hm := hmem c hc'
    cases kind with
    | natK => exact absurd rfl hne
    | eqK | emptyK | falseK | quotK =>
      revert hm
      generalize c.name = n
      intro hm
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert hm; decide)
  by_cases hnat : kind = .natK
  · subst hnat
    exact ⟨fun _ => ⟨hfound _ (by decide), hfound _ (by decide), hfound _ (by decide)⟩⟩
  · exact hN.append hc fun c hc' => hnew c hc' hnat

/-- **A pinned block's install, as the model reads it**: the installed pins at the record's
names, each under a fresh name, and no table (`blockInstall_pinned`). -/
theorem basisInstallRun_of_block {env env₂ : Env} {block : List ConstantInfo}
    {nP : Nat} {kind : ConLeche.BasisKind} {p : ConLeche.BlockShape}
    (hk : ConLeche.basisNameHit block = some kind)
    (hok : ConLeche.pinListOk block kind.decls = true)
    (hdf : ConLeche.readBlock nP block = .ok p) (hrun : BlockRun env block p env₂)
    (hfr : ∀ n ∈ (ConLeche.blockConstants p).map (·.name), env.find? n = none) :
    BasisInstallRun env (kind.storedAt block) env₂ := by
  have hd := ConLeche.readBlock_declared hdf
  obtain ⟨hC, hT⟩ := ConLeche.blockInstall_pinned hk hok hdf
  have henv := ConLeche.Semantics.blockRun_env hd hrun
  rw [hC, hT] at henv
  rw [hC] at hfr
  subst henv
  have hn : kind.decls.map (·.name) = block.map (·.name) := by
    have := List.find?_some hk
    simpa using this
  have hlen : kind.installed.length = block.length := by
    have := congrArg List.length hn
    simp only [List.length_map] at this
    rw [← this]
    cases kind <;> rfl
  refine basisInstallRun_of_push ?_ hfr
  rw [show (kind.storedAt block).map (·.name) = kind.installed.map (·.name) from
    storedAt_names kind.installed block hlen]
  have hq : kind ≠ .quotK := by
    rintro rfl
    have hm := List.mem_of_find?_eq_some hk
    simp at hm
  cases kind <;> first | exact absurd rfl hq | decide

/-- **The reserved names' check at a block no pinned one's**: its records' names are
unreserved. -/
theorem unreserved_of_basisNamesOk {block : List ConstantInfo} {nP : Nat}
    (hb : ConLeche.basisNamesOk (.indDecl block nP) = true)
    (hk : ConLeche.basisNameHit block = none) :
    ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false := by
  simp only [ConLeche.basisNamesOk, hk, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hb
  exact hb

/-- **The `Nat` guard reflects across a value-kind cons** (moved from the old
`Model/Harvest.lean`). -/
theorem natLitSupported_consC_back {env : Env} {c₀ : ConstantInfo}
    (hknd : (∀ cv mI, c₀ ≠ .indInfo cv mI) ∧ ∀ cv a b iT, c₀ ≠ .ctorInfo cv a b iT)
    (hg : ConLeche.natLitSupported (env.consC c₀) = true) :
    ConLeche.natLitSupported env = true := by
  have hfind : ∀ p : Name, (env.consC c₀).find? p
      = if c₀.name = p then some c₀ else env.find? p := fun p => ConLeche.Env.find?_cons
  simp only [ConLeche.natLitSupported, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  rw [hfind] at h1 h2 h3
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · revert h1
    split
    · cases c₀ with
      | indInfo cv mI => exact absurd rfl (hknd.1 cv mI)
      | _ => intro h; simp [ConLeche.natIndOk] at h
    · exact id
  · revert h2
    split
    · cases c₀ with
      | ctorInfo cv a b T => exact absurd rfl (hknd.2 cv a b T)
      | _ => intro h; simp [ConLeche.natZeroOk] at h
    · exact id
  · revert h3
    split
    · cases c₀ with
      | ctorInfo cv a b T => exact absurd rfl (hknd.2 cv a b T)
      | _ => intro h; simp [ConLeche.natSuccOk] at h
    · exact id

/-! ## The value-kind steps -/

section ValueKinds

variable {env : Env}

/-- **A value-kind cons keeps coverage**: no inductive and no constructor is stored. -/
theorem LfpCover.consValue {m : EnvModel V env} {c₀ : ConstantInfo}
    {m' : EnvModel V (env.consC c₀)} (h : LfpCover m []) (hfresh : env.find? c₀.name = none)
    (hL : m'.lfpBlocks = m.lfpBlocks) (hni : ∀ cv caps, c₀ ≠ .indInfo cv caps)
    (hnc : ∀ cv a b T, c₀ ≠ .ctorInfo cv a b T) : LfpCover m' [] :=
  h.cons hfresh hL (fun _ h => h) (fun cv caps he => absurd he (hni cv caps))
    (fun _ h => Or.inl h) (fun cv a b T he => absurd he (hnc cv a b T))

/-- **The laws other tiers own, at a fresh cons that is no certified name (`natOpName`) and no
recursor**: the transports. -/
theorem ownedLawsS_fresh (m : EnvModel V env) {c₀ : ConstantInfo} {L : List Nat → V}
    (hfresh : env.find? c₀.name = none) (hwf₂ : EnvWF (env.consC c₀))
    (hop : ConLeche.natOpName c₀.name = false)
    (hnrec : ∀ cv mI rP isK rules, c₀ ≠ .recInfo cv mI rP isK rules) :
    OwnedLaws (env.consC c₀) (MWith m.M c₀.name L) :=
  have hag := agreeOn_MWith (M := m.M) L hfresh
  have ⟨hop1, hdm, hbo⟩ := ConLeche.not_mem_natOpNames_of hop
  have ⟨hsl, hcn⟩ := ConLeche.not_ofListGate_of hop
  ⟨consTransport.nat_ops m hfresh hwf₂ hag hop1, consTransport.div_mod m hfresh hwf₂ hag hdm,
    consTransport.byte_ops m hfresh hwf₂ hag hbo,
    consTransport.str_of_list m hfresh hwf₂ hag hsl,
    consTransport.char_of_nat m hfresh hwf₂ hag hcn,
    recRulesS_cons_fresh consTransport m hfresh hwf₂ hag
      fun cv mI rP isK rules he => absurd he (hnrec cv mI rP isK rules),
    consTransport.tower_ok m hfresh hwf₂ hag⟩

/-- A step's conclusion: a covered model at the result, agreeing with the input `M` on the
prefix, every new proof the point (`ProofLeavesOn`, task NOTERM L6c: the modular tier's
invariant). -/
abbrev StepS (V : Type w) [SetTheory V] (env : Env) (M : Name → List Nat → V) (env₂ : Env) :
    Prop :=
  ∃ m : EnvModel V env₂, AgreeOn env M m.M ∧ LfpCover m [] ∧
    ProofLeavesOn (fun n => env.find? n = none) env₂ m.M

/-- **The new proofs of a fresh cons**, from the new constant's. -/
theorem newProofs_consC {c₀ : ConstantInfo} {M' : Name → List Nat → V}
    (hfresh : env.find? c₀.name = none)
    (hthm : ∀ cv, c₀ = .thmInfo cv → SemPropType M' cv.levelParams cv.type)
    (hprf : c₀.isStmtKind = true →
      SemPropType M' c₀.toConstantVal.levelParams c₀.toConstantVal.type →
      M' c₀.name = fun _ => pt) :
    ProofLeavesOn (fun n => env.find? n = none) (env.consC c₀) M' := by
  have key : ∀ {n ci}, env.find? n = none → (env.consC c₀).find? n = some ci →
      ci = c₀ ∧ c₀.name = n := by
    intro n ci hn hf
    rw [ConLeche.Env.consC, ConLeche.Env.find?_cons] at hf
    split at hf
    · next h => exact ⟨(Option.some.inj hf).symm, h⟩
    · have hn' : Env.find? ⟨env.consts, env.tables⟩ n = none := hn
      rw [hn'] at hf; exact nomatch hf
  refine ⟨fun n cv hn hf => ?_, fun n ci hn hf hk hs => ?_⟩
  · obtain ⟨h1, -⟩ := key hn hf; exact hthm cv h1.symm
  · obtain ⟨rfl, rfl⟩ := key hn hf; exact hprf hk hs

/-- **No new proofs**, where no new constant is a definition, theorem or axiom. -/
theorem newProofs_noStmt {env₂ : Env} {M' : Name → List Nat → V}
    (hk : ∀ n ci, env₂.find? n = some ci → env.find? n = none → ci.isStmtKind = false) :
    ProofLeavesOn (fun n => env.find? n = none) env₂ M' where
  thm n _ hn hf := nomatch hk n _ hf hn
  prf n ci hn hf hs := by rw [hk n ci hf hn] at hs; exact nomatch hs

/-- An inductive block installs no definition, theorem or axiom. -/
theorem stmtKind_of_ind {block : List ConstantInfo} {nP : Nat} {ci : ConstantInfo}
    (hci : ci ∈ declConstants (.indDecl block nP)) : ci.isStmtKind = false := by
  simp only [declConstants] at hci
  split at hci
  · next p _ =>
    unfold ConLeche.blockConstants ConLeche.blockFormers ConLeche.blockCtors at hci
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hci
    rcases hci with (⟨_, -, rfl⟩ | ⟨_, -, _, -, rfl⟩) | hr
    · rfl
    · rfl
    · have : ∀ rs, ∀ c ∈ ConLeche.blockRecs p rs, c.isStmtKind = false := by
        intro rs
        induction rs with
        | nil => exact fun _ h => nomatch h
        | cons r rs ih =>
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · rfl
          · exact ih c hc
      exact this _ _ hr
  · exact absurd hci List.not_mem_nil

/-- **A quotient record's new proof**: only `Quot.sound` is an axiom, and its leaf is the
point. -/
theorem newProofs_quot {k : ConLeche.QuotKind} {cv : ConstantVal} {env₂ : Env}
    (h : DeclQuotRun env k cv env₂) {M' : Name → List Nat → V} {lf : Bool}
    (hleaf : M' (ConLeche.quotPin k).name = quotLeafK V lf k) :
    ProofLeavesOn (fun n => env.find? n = none) env₂ M' := by
  obtain ⟨-, -, -, hfr, rfl⟩ := h
  have hname : (ConLeche.quotAt k cv).name = (ConLeche.quotPin k).name :=
    ConLeche.quotAt_name _ _
  refine newProofs_consC (Option.isNone_iff_eq_none.mp hfr) (fun cv' he => ?_) fun hk _ => ?_
  · unfold ConLeche.quotAt at he
    generalize ConLeche.quotLifted _ cv = b at he
    cases k <;> cases b <;> exact nomatch he
  · rw [hname, hleaf]
    cases k with
    | sound => rfl
    | _ =>
      unfold ConLeche.quotAt at hk
      generalize ConLeche.quotLifted _ cv = b at hk
      cases b <;> exact nomatch hk

/-- **The `def` step.** -/
theorem defnStep (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {env₂ : Env}
    (hR : DeclDefnRun env cv value hint env₂) (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false) :
    StepS V env m.M env₂ := by
  have hR₀ := hR
  obtain ⟨type', value', hcv, hvfr, rfl, hnatc, hbytec, hdmc, hslc, hcnc⟩ := hR
  obtain ⟨hfind, -, hlbt, hitf, hann, -, htr, ⟨stype, u, hst, hens⟩, -⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, hvp, -, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  subst hann; subst value'
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  have hcl := harvestClaims m hoff
  -- the value's rows at every level assignment
  have hrow : ∀ φ : Name → Nat, WellDenoted m.M φ σ₀ ρ₀ value ∧
      eval m.M φ σ₀ ρ₀ value ∈ˢ eval m.M φ σ₀ ρ₀ cv.type := by
    intro φ
    have hT := sortRow (hcl φ) m.wf hst hens hitf hlbt
    exact valueRow (hcl φ) m.wf hvrun hvde hvhf hvlb hitf hlbt ⟨hT.1, IsTy_of_mem_univ hT.2⟩
  let L := valueLeaf m.M cv.levelParams value
  have hag := agreeOn_MWith (M := m.M) L hfresh
  -- a literal operation is level-free, so its leaf is its value at every assignment
  have hval : ConLeche.natOpStoredOk (env.consC (defnC cv value hint)) cv.name = true →
      ∀ φ, MWith m.M cv.name L cv.name [] = eval m.M φ σ₀ ρ₀ value := by
    intro hself φ
    obtain ⟨cv', v', hh', hf', hlp, -⟩ := ConLeche.natOpStoredOk_inv hself
    simp only [ConLeche.Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal,
      ↓reduceIte] at hf'
    have hcv' : cv' = ⟨cv.name, cv.levelParams, cv.type⟩ := by
      injection hf' with h; injection h with h1; exact h1.symm
    subst hcv'
    have hlp0 : cv.levelParams = [] := hlp
    rw [MWith_self]
    show eval m.M (Level.assign cv.levelParams []) σ₀ ρ₀ value = _
    rw [hlp0] at hvp ⊢
    exact eval_congr_φ (ps := []) (fun _ h => nomatch h) ρ₀ hvp
  -- likewise a byte array operation
  have hvalB : ConLeche.byteOpStoredOk (env.consC (defnC cv value hint)) cv.name = true →
      ∀ φ, MWith m.M cv.name L cv.name [] = eval m.M φ σ₀ ρ₀ value := by
    intro hself φ
    obtain ⟨cv', v', hh', hf', hlp, -⟩ := ConLeche.Verify.byteOpStoredOk_inv hself
    simp only [ConLeche.Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal,
      ↓reduceIte] at hf'
    have hcv' : cv' = ⟨cv.name, cv.levelParams, cv.type⟩ := by
      injection hf' with h; injection h with h1; exact h1.symm
    subst hcv'
    have hlp0 : cv.levelParams = [] := hlp
    rw [MWith_self]
    show eval m.M (Level.assign cv.levelParams []) σ₀ ρ₀ value = _
    rw [hlp0] at hvp ⊢
    exact eval_congr_φ (ps := []) (fun _ h => nomatch h) ρ₀ hvp
  -- a level-free definition's leaf is its value at every assignment
  have hvalG : cv.levelParams = [] →
      ∀ φ, MWith m.M cv.name L cv.name [] = eval m.M φ σ₀ ρ₀ value := fun hlp0 φ => by
    rw [MWith_self]
    show eval m.M (Level.assign cv.levelParams []) σ₀ ρ₀ value = _
    rw [hlp0] at hvp ⊢
    exact eval_congr_φ (ps := []) (fun _ h => nomatch h) ρ₀ hvp
  have hnk : (∀ cv₁ mI, defnC cv value hint ≠ .indInfo cv₁ mI) ∧
      ∀ cv₁ a b iT, defnC cv value hint ≠ .ctorInfo cv₁ a b iT :=
    ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => nomatch h⟩
  have hown : OwnedLaws (env.consC (defnC cv value hint)) (MWith m.M cv.name L) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, recRulesS_cons_fresh consTransport m hfresh hwf₂ hag
        fun _ _ _ _ _ h => (nomatch h),
      consTransport.tower_ok m (c₀ := defnC cv value hint) hfresh hwf₂ hag⟩
    · by_cases hop : cv.name ∈ ConLeche.natOpNames
      · obtain ⟨hg2, hself, hruns⟩ := hnatc (List.contains_iff_mem.mpr hop)
        have hs : ConLeche.natLitSupported env = true :=
          natLitSupported_consC_back hnk (ConLeche.natOpGuard_inv hg2).1
        exact natOpsS_install (fun φ => defEqClaimV m hoff φ) m.laws.nat_ops m.laws.div_mod
          m.laws.nat_heads (fun _ _ hf => m.constTyS hf) hop hfresh hs hg2 hself hruns hvhf hvlb
          (fun φ => (hrow φ).1) (fun φ => (hrow φ).2) hag (hval hself)
      · exact consTransport.nat_ops m hfresh hwf₂ hag hop
    · by_cases hdm : cv.name ∈ ConLeche.natDivModNames
      · obtain ⟨hgenv, ps, -, -, hcerts⟩ := hdmc (List.contains_iff_mem.mpr hdm)
        exact divModS_install m.wf (fun φ => inferClaimV m hoff φ) (fun φ => defEqClaimV m hoff φ)
          m.laws.div_mod m.laws.nat_ops m.laws.eq_law m.laws.basis_pinned
          (fun _ _ hf => m.constTyS hf) hdm hfresh hgenv hcerts hvhf hvlb
          (fun φ => (hrow φ).1) (fun φ => (hrow φ).2) hag
          (hval (ConLeche.divModEnvGuard_inv hgenv).2.1)
      · exact consTransport.div_mod m hfresh hwf₂ hag hdm
    · by_cases hbo : cv.name ∈ ConLeche.byteOpNames
      · obtain ⟨hg2, hself, htw, hruns⟩ := hbytec (List.contains_iff_mem.mpr hbo)
        exact byteOpsS_install (fun φ => defEqClaimV m hoff φ) m.laws.byte_ops m.laws.nat_heads
          (fun _ _ hf => m.constTyS hf) m.laws.tower_ok (fun _ hf => natModHeadS m hf) hbo hfresh
          hg2 hself htw hruns hvhf hvlb
          (fun φ => (hrow φ).1) (fun φ => (hrow φ).2) hag (hvalB hself)
      · exact consTransport.byte_ops m hfresh hwf₂ hag hbo
    · by_cases hsl : cv.name = ConLeche.stringOfListName
      · exact strOfListLawS_install m hoff hsl hfresh (hslc hsl) hvhf hvlb
          (fun φ => (hrow φ).1) (fun φ => (hrow φ).2) hag hvalG
      · exact consTransport.str_of_list m hfresh hwf₂ hag hsl
    · by_cases hcn : cv.name = ConLeche.charOfNatName
      · exact charOfNatLawS_install m hoff hcn hfresh (hcnc hcn) hvhf hvlb
          (fun φ => (hrow φ).1) (fun φ => (hrow φ).2) hag hvalG
      · exact consTransport.char_of_nat m hfresh hwf₂ hag hcn
  obtain ⟨-, m', hM', hL, hpt⟩ := harvestDefn m hR₀ hwf₂ hnres hcl hown
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have hs' := (semPropTypeS_congr hag' htr _).mpr hs
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  exact valueLeafS_pt_all hvp fun vals hl => by
    have := hpt hs' vals hl; rwa [hM', MWith_self] at this

/-- **The `theorem` step.** -/
theorem thmStep (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} {env₂ : Env}
    (hR : DeclThmRun env cv value env₂) (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false) :
    StepS V env m.M env₂ := by
  have hR₀ := hR
  obtain ⟨hop, type', value', hcv, hprop, -, rfl⟩ := hR
  obtain ⟨hfind, -, hlbt, hitf, hann, -, htr, -⟩ := hcv
  subst hann
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  obtain ⟨-, m', hM', hL⟩ := harvestThm m hR₀ hwf₂ hnres (harvestClaims m hoff)
    (ownedLawsS_fresh m (c₀ := thmC cv) hfresh hwf₂ hop fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ (agreeOn_MWith _ hfresh))
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact agreeOn_MWith _ hfresh
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun cv' he => ?_) fun _ _ => ?_⟩
  · cases he
    exact (semPropTypeS_congr hag' htr _).mp (semPropTypeS_of_prop m hoff hitf hlbt hprop _)
  · rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]

/-- **A compiler-trust opaque's step**: its leaf is `reduceLeafS` (`reduceOpsS_install`),
consed through `harvestCons`. -/
theorem opaqueReduceStep (m : EnvModel V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) {cv : ConstantVal} {value : Expr} {env₂ : Env}
    (hR : DeclOpaqueRun env cv value env₂) (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false)
    (hred : ConLeche.reduceOpNames.contains cv.name = true) :
    StepS V env m.M env₂ := by
  obtain ⟨hop, type', value', hcv, hvfr, rfl, hredRun⟩ := hR
  obtain ⟨hfind, -, hlbt, hitf, hann, htp, htr, ⟨stype, u, hst, hens⟩, -⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, -, -, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  subst hann; subst value'
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  have hcl := harvestClaims m hoff
  let φ₀ : Name → Nat := fun _ => 0
  have hT := sortRow (hcl φ₀) m.wf hst hens hitf hlbt
  have hrow := valueRow (hcl φ₀) m.wf hvrun hvde hvhf hvlb hitf hlbt
    ⟨hT.1, IsTy_of_mem_univ hT.2⟩
  have hR' := reduceOpsS_install m hfresh hvhf hvlb φ₀ (defEqClaimV m hoff φ₀) hrow.1 hrow.2
    hredRun
  -- the operation is level-free (its pin)
  obtain ⟨hstored, -, -, -⟩ := hredRun hred
  have hlp : cv.levelParams = [] := by
    unfold ConLeche.reduceStoredOk at hstored
    simp only [ConLeche.Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal,
      ↓reduceIte] at hstored
    rw [(ConLeche.Verify.matchesPin_invT hstored).2]
    have hc : cv.name = ConLeche.reduceNatName ∨ cv.name = ConLeche.reduceBoolName := by
      simpa [ConLeche.reduceOpNames] using hred
    rcases hc with h | h <;> rw [h] <;> rfl
  let L : List Nat → V := fun _ => eval m.M φ₀ σ₀ ρ₀ value
  have hag := agreeOn_MWith (M := m.M) L hfresh
  have hty : ConstTy (MWith m.M cv.name L) (opaqueC cv) := by
    refine constTyS_of_rows m (c₀ := opaqueC cv) hfresh htr fun vals hl => ?_
    have hl' : vals = [] := by
      have : vals.length = 0 := by rw [hl]; show cv.levelParams.length = 0; rw [hlp]; rfl
      exact List.eq_nil_of_length_eq_zero this
    subst hl'
    show WellDenotedTy m.M (Level.assign cv.levelParams []) σ₀ ρ₀ cv.type ∧
      eval m.M φ₀ σ₀ ρ₀ value ∈ˢ eval m.M (Level.assign cv.levelParams []) σ₀ ρ₀ cv.type
    have hvpt : cv.type.allLevelParamsDefined [] = true := by rw [← hlp]; exact htp
    rw [hlp]
    have he := eval_congr_φ (M := m.M) (φ := Level.assign [] []) (ps := []) (φ' := φ₀)
      (σ := σ₀) (fun _ h => nomatch h) ρ₀ hvpt
    have hw := WD_congr_φ (M := m.M) (φ := Level.assign [] []) (ps := []) (φ' := φ₀)
      (σ := σ₀) (fun _ h => nomatch h) ρ₀ hvpt
    exact ⟨⟨hw.mpr hT.1, by rw [he]; exact IsTy_of_mem_univ hT.2⟩, by rw [he]; exact hrow.2⟩
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := opaqueC cv) L hfresh hwf₂ hnres
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) hty
    (Defn.of_not_defn fun _ _ _ h => nomatch h) hR'
    (ownedLawsS_fresh m hfresh hwf₂ hop fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  -- where the type is a truth value, the value is the point (at the arity `[]`)
  have h1 := (semPropTypeS_congr hag' htr _).mpr hs [] (by show 0 = cv.levelParams.length; rw [hlp]; rfl)
  have hvpt : cv.type.allLevelParamsDefined [] = true := by rw [← hlp]; exact htp
  have he := eval_congr_φ (M := m.M) (φ := Level.assign cv.levelParams []) (ps := [])
    (φ' := φ₀) (σ := σ₀) (fun _ h => nomatch h) ρ₀ hvpt
  simp only [ConstantInfo.toConstantVal] at h1
  rw [he] at h1
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  funext _
  exact eq_pt_of_mem_univZero h1 hrow.2

/-- **The `opaque` step.** -/
theorem opaqueStep (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} {env₂ : Env}
    (hR : DeclOpaqueRun env cv value env₂) (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false) :
    StepS V env m.M env₂ := by
  by_cases hred : ConLeche.reduceOpNames.contains cv.name = true
  · exact opaqueReduceStep m hoff hcov hR hwf₂ hnres hred
  have hR₀ := hR
  obtain ⟨hop, type', value', hcv, hvfr, rfl, -⟩ := hR
  obtain ⟨hfind, -, -, -, hann, -, htr, -⟩ := hcv
  obtain ⟨-, -, hannv, hvp, -⟩ := hvfr
  subst hann; subst value'
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  obtain ⟨-, m', hM', hL, hpt⟩ := harvestOpaque m hR₀ hwf₂ hnres (harvestClaims m hoff)
    (fun h => absurd h hred)
    (ownedLawsS_fresh m (c₀ := opaqueC cv) hfresh hwf₂ hop fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ (agreeOn_MWith _ hfresh))
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact agreeOn_MWith _ hfresh
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have hs' := (semPropTypeS_congr hag' htr _).mpr hs
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  exact valueLeafS_pt_all hvp fun vals hl => by
    have := hpt hs' vals hl; rwa [hM', MWith_self] at this

/-- **An axiom branch's cons**, from its leaf's membership. -/
theorem axiomCons (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {cv : ConstantVal} {type' : Expr} {A : List Nat → V}
    (hcv : ConLeche.Semantics.ConstantValRun env cv type')
    (hwf₂ : EnvWF (env.consC (axiomC cv type')))
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false)
    (hop : ConLeche.natOpName cv.name = false)
    (hmemA : LeafMem m.M ⟨cv.name, cv.levelParams, type'⟩ A)
    (hnotreduce : cv.name ∉ ConLeche.reduceOpNames) :
    StepS V env m.M (env.consC (axiomC cv type')) := by
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hcv.1
  obtain ⟨m', hM', hL, hpt, -⟩ := harvestAxiom m hcv hwf₂ hnres (harvestClaims m hoff) hmemA
    hnotreduce
    (ownedLawsS_fresh m (c₀ := axiomC cv type') hfresh hwf₂ hop
      fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ (agreeOn_MWith _ hfresh))
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact agreeOn_MWith _ hfresh
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  funext vals
  exact hpt ((semPropTypeS_congr hag' hcv.2.2.2.2.2.2.1 _).mpr hs) vals

/-- A non-standard axiom's record is one, by its name. -/
theorem mem_nonStdAxioms_one {cv cv' : ConstantVal} :
    cv' ∈ ConLeche.nonStdAxioms [.axiomDecl cv] ↔
      cv' = cv ∧ ConLeche.standardAxioms.contains cv.name = false := by
  unfold ConLeche.nonStdAxioms
  cases h : ConLeche.standardAxioms.contains cv.name <;> simp_all

/-- **Non-emptiness reads alike** in two models agreeing where the type resolves. -/
theorem satisfiable_congr {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {cv : ConstantVal} (hr : cv.type.constsResolve env = true) :
    ConLeche.Satisfiable M cv ↔ ConLeche.Satisfiable M' cv := by
  unfold ConLeche.Satisfiable
  exact forall₂_congr fun vals _ => by rw [eval_congr_M hM ρ₀ hr]

/-- **A type that is non-empty in the model has a leaf.** -/
theorem exists_leafMem {M : Name → List Nat → V} {cv : ConstantVal}
    (h : ConLeche.Satisfiable M cv) : ∃ A, LeafMem M cv A := by
  classical
  exact ⟨fun vals => if hl : vals.length = cv.levelParams.length then (h vals hl).choose else empty,
    fun vals hl => by simp only [hl, ↓reduceDIte]; exact (h vals hl).choose_spec⟩

/-- **The `axiom` step**: the branches of `DeclAxiomRun` (`Quot.sound` is a quotient record).  A
non-standard axiom takes any member of its type, which `hax` says is non-empty. -/
theorem axiomStep (hind : IndTier V) (m : EnvModel V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) {cv : ConstantVal} {env₂ : Env}
    (hR : DeclAxiomRun allow env cv env₂) (hb : ConLeche.basisNamesOk (.axiomDecl cv) = true)
    (hax : allow = true → ∀ a ∈ ConLeche.nonStdAxioms [.axiomDecl cv], ConLeche.Satisfiable m.M a)
    (hwf₂ : EnvWF env₂) : StepS V env m.M env₂ := by
  rcases hR with ⟨-, hq⟩ | ⟨hqs, type', hop, hcv, hbranch⟩
  · obtain ⟨m', hag, hL, _, hleaf⟩ := basisS_at_quot consTransport m hq hwf₂
    exact ⟨m', hag, hind.quot_cover m m' hcov hq hwf₂ hag hL, newProofs_quot hq hleaf⟩
  have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by
    simpa [ConLeche.basisNamesOk, hqs] using hb
  rcases hbranch with ⟨hok, rfl⟩ | ⟨hname, hok, rfl⟩ | ⟨hor, hok, rfl⟩ |
    ⟨h1, h2, h3, h4, h5, ⟨-, -, rfl⟩ | ⟨ha, hcn, rfl⟩⟩
  · refine axiomCons m hoff hcov hcv hwf₂ hnres hop (stdAxiom_leafMem m hok) ?_
    unfold ConLeche.stdAxiomOk at hok
    by_cases h1 : cv.name = ConLeche.propextName
    · rw [h1]; decide
    · by_cases h2 : cv.name = ConLeche.choiceName
      · rw [h2]; decide
      · rw [ite_eq_right h1, ite_eq_right h2] at hok; exact nomatch hok
  · exact axiomCons m hoff hcov hcv hwf₂ hnres hop (trustCompiler_leafMem m hok)
      (by rw [hname]; decide)
  · exact axiomCons m hoff hcov hcv hwf₂ hnres hop (ofReduce_leafMem m hok hor)
      (by rcases hor with h | h <;> (rw [h]; decide))
  · exact ⟨m, fun _ _ => rfl, hcov, newProofs_noStmt fun n ci hf hn => by
      rw [hn] at hf; exact nomatch hf⟩
  · obtain rfl : type' = cv.type := hcv.2.2.2.2.1
    have hstd : ConLeche.standardAxioms.contains cv.name = false := by
      simp only [ConLeche.standardAxioms, List.contains_cons, List.contains_nil, Bool.or_false,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨h4, h5, hqs, h1, h2, h3⟩
    obtain ⟨A, hA⟩ := exists_leafMem (hax ha cv (mem_nonStdAxioms_one.mpr ⟨rfl, hstd⟩))
    have hred : ConLeche.reduceOpNames.contains cv.name = false := by
      have h : ConLeche.computedName cv.name = false := hcn
      simp only [ConLeche.computedName, Bool.or_eq_false_iff] at h
      exact h.1.2
    exact axiomCons m hoff hcov hcv hwf₂ hnres hop hA fun h => by
      rw [List.contains_iff_mem.mpr h] at hred; exact nomatch hred

end ValueKinds

/-! ## The step -/

/-! ## The string literal's law across a step (task #657) -/

/-- A lookup of the environment before a push of fresh constants is kept. -/
theorem find?_pushDelta_of_fresh {env : Env} {L : List ConstantInfo} {Q : List ProjTable}
    (hfr : ∀ c ∈ L, env.find? c.name = none) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) : (env.pushDelta L Q).find? n = some ci := by
  unfold Env.pushDelta Env.find?
  rw [List.find?_append, List.find?_eq_none.mpr fun c hc he => by
    have hcn : c.name = n := by simpa using he
    have := hfr c (List.mem_reverse.mp hc)
    rw [hcn, hf] at this; exact nomatch this]
  exact hf

/-- **The string literal's law at a declaration's step** (task #657): the declaration storing
`String` checked its UTF-8 certificates before it (`StrCertRun`, `strValidS_of_certs`) and its
table after it; any other declaration keeps `String`'s table (a declaration's tables are its own
formers', fresh). -/
theorem strLawS_step {env env₂ : Env} {d : Declaration} (m : EnvModel V env)
    (hoff : OffBase env m.M)
    (hstr : ConLeche.declStoresString d = true →
      ConLeche.Semantics.StrCertRun env ∧ ConLeche.strGateOk env₂ = true)
    (hpush : env₂ = env.pushDelta (declConstants d allow) (declTables d))
    (hfr : ∀ c ∈ declConstants d allow, env.find? c.name = none) :
    ∀ M' : Name → List Nat → V, AgreeOn env m.M M' → StrLaw env₂ M' := by
  intro M' hag ht
  have hkeep : ∀ n ci, env.find? n = some ci → env₂.find? n = some ci := fun n ci hf => by
    rw [hpush]; exact find?_pushDelta_of_fresh hfr hf
  have hkeepS : ∀ n, (env.find? n).isSome = true → (env₂.find? n).isSome = true := fun n hn => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hkeep n ci hci]; rfl
  by_cases hS : ConLeche.declStoresString d = true
  · obtain ⟨hrun, hgate⟩ := hstr hS
    have hst₂ : ConLeche.strLitStored env₂ = true := by
      simp only [ConLeche.strGateOk, Bool.and_eq_true] at hgate; exact hgate.2
    have hg := hrun.1
    simp only [ConLeche.strCertEnvGuard, Bool.and_eq_true] at hg
    obtain ⟨⟨⟨hbyte, -⟩, -⟩, hV⟩ := hg
    have hbs := ConLeche.byteLitStored_of_supported hbyte
    obtain ⟨ciV, hfV⟩ : ∃ ci, env.find? ConLeche.byteArrayIsValidUTF8Name = some ci := by
      revert hV
      cases env.find? ConLeche.byteArrayIsValidUTF8Name with
      | none => intro hV; simp [ConLeche.isValidUTF8TyOk] at hV
      | some ci => intro _; exact ⟨ci, rfl⟩
    rw [hfV] at hV
    refine ⟨hst₂, by rw [hkeep _ _ hfV]; exact hV, fun s => ?_⟩
    rw [← hag _ (by rw [hfV]; rfl), ← (ConLeche.Sem.byteLitOk_congr hag hbs s.toUTF8).2]
    exact strValidS_of_certs m hoff hrun s
  · -- `String` was stored before, and its table is kept
    have hS₂ := ConLeche.strTableOk_stored ht
    have hS : (env.find? ConLeche.stringName).isSome = true := by
      cases hf : env.find? ConLeche.stringName with
      | some _ => rfl
      | none =>
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hS₂
        rw [hpush] at hci
        have hm := ConLeche.Env.find?_mem hci
        simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at hm
        rcases hm with hm | hm
        · exact absurd (ConLeche.Cached.declStoresString_of_mem hm (ConLeche.Env.find?_name hci)) hS
        · have : (env.find? ci.name).isSome = true := by
            unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, hm, by simp⟩
          rw [ConLeche.Env.find?_name hci, hf] at this; exact nomatch this
    have htab : env₂.findTable? ConLeche.stringName = env.findTable? ConLeche.stringName := by
      unfold Env.findTable?
      rw [hS₂, hS]
      simp only [↓reduceIte]
      rw [hpush]
      unfold Env.pushDelta
      simp only
      rw [List.find?_append, List.find?_eq_none.mpr fun t ht he => by
        obtain ⟨cv, caps, hmem, hcn⟩ :=
          ConLeche.Cached.declTables_former (List.mem_reverse.mp ht)
        have hfrc := hfr _ (ConLeche.Cached.mem_declConstants_allow allow hmem)
        have hte : t.structName = ConLeche.stringName := by simpa using he
        rw [show (ConstantInfo.indInfo cv caps).name = cv.name from rfl, hcn, hte] at hfrc
        rw [hfrc] at hS; exact nomatch hS]
      rfl
    have ht₀ : ConLeche.strTableOk env = true := by
      unfold ConLeche.strTableOk Env.findProj? at ht ⊢; rwa [htab] at ht
    obtain ⟨hs₀, hv₀, hval₀⟩ := m.laws.str_law ht₀
    obtain ⟨hb₀, -, -⟩ := ConLeche.strLitStored_iff.mp hs₀
    obtain ⟨ciV, hfV⟩ : ∃ ci, env.find? ConLeche.byteArrayIsValidUTF8Name = some ci := by
      revert hv₀
      cases env.find? ConLeche.byteArrayIsValidUTF8Name with
      | none => intro hV; simp [ConLeche.isValidUTF8TyOk] at hV
      | some ci => intro _; exact ⟨ci, rfl⟩
    refine ⟨ConLeche.strLitStored_of_find hkeepS hs₀, by rw [hkeep _ _ hfV, ← hfV]; exact hv₀,
      fun s => ?_⟩
    rw [← hag _ (by rw [hfV]; rfl), ← (ConLeche.Sem.byteLitOk_congr hag hb₀ s.toUTF8).2]
    exact hval₀ s

/-- **A non-standard axiom's type resolves** where its record is accepted. -/
theorem nonStdAxiom_resolves {Ind : List ConstantInfo → Nat → Env → Prop} {env env₂ : Env}
    {d : Declaration} (hrun : ConLeche.Semantics.DeclKindRun Ind allow env d env₂)
    {a : ConstantVal} (hm : a ∈ ConLeche.nonStdAxioms [d]) :
    a.type.constsResolve env = true := by
  cases d with
  | axiomDecl cv =>
    obtain ⟨rfl, hstd⟩ := mem_nonStdAxioms_one.mp hm
    rcases hrun with ⟨hq, -⟩ | ⟨-, type', -, hcv, -⟩
    · rw [hq] at hstd; exact absurd hstd (by decide)
    · obtain rfl : type' = a.type := hcv.2.2.2.2.1
      exact hcv.2.2.2.2.2.2.1
  | _ => exact nomatch hm

/-- **The per-declaration step on values.** -/
theorem declStepS (hind : IndTier V) {env env₂ : Env} {d : Declaration}
    (m : EnvModel V env) (hcov : LfpCover m []) (hN : NatFacts env)
    (hrun : DeclRun (DeclIndRunDispatchK env) allow env d env₂)
    (hfr : ∀ c ∈ declConstants d allow, env.find? c.name = none)
    (hnew : ∀ n ci, env₂.find? n = some ci → env.find? n = none → ci ∈ declConstants d allow)
    (hpush : env₂ = env.pushDelta (declConstants d allow) (declTables d))
    (hax : allow = true → ∀ a ∈ ConLeche.nonStdAxioms [d], ConLeche.Satisfiable m.M a) :
    StepS V env m.M env₂ ∧ NatFacts env₂ := by
  have hwf₂ : EnvWF env₂ := ConLeche.Semantics.declRun_envWF m.wf hrun
  -- the claims hold at the model re-valued off the stored names
  have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
  have hoff := m.normalize_offBase
  have hag0 : AgreeOn env m.M m.normalize.M := m.normalize_agree
  have hax : allow = true → ∀ a ∈ ConLeche.nonStdAxioms [d],
      ConLeche.Satisfiable m.normalize.M a := by
    intro ha a hm
    exact (satisfiable_congr hag0 (nonStdAxiom_resolves hrun.2.1 hm)).mp (hax ha a hm)
  generalize m.normalize = m₀ at hcov₀ hoff hag0 hax
  suffices h : StepS V env m₀.M env₂ ∧ NatFacts env₂ by
    obtain ⟨⟨m', h1, h2, h3⟩, hN'⟩ := h
    exact ⟨⟨m', fun n hn => (hag0 n hn).trans (h1 n hn), h2, h3⟩, hN'⟩
  obtain ⟨hnames, hrun, hstrRun⟩ := hrun
  have hstrL := strLawS_step m₀ hoff hstrRun hpush hfr
  cases d with
  | defnDecl cv value hint =>
    have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by
      simpa [ConLeche.basisNamesOk] using hnames
    have hR := hrun
    obtain ⟨type', value', -, -, rfl, -, -⟩ := hR
    exact ⟨defnStep m₀ hoff hcov₀ hrun hwf₂ hnres,
      (PlainStep.cons (c := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint) hnres).nat hN⟩
  | thmDecl cv value =>
    have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by
      simpa [ConLeche.basisNamesOk] using hnames
    have hR := hrun
    obtain ⟨-, type', value', -, -, -, rfl⟩ := hR
    exact ⟨thmStep m₀ hoff hcov₀ hrun hwf₂ hnres,
      (PlainStep.cons (c := .thmInfo ⟨cv.name, cv.levelParams, type'⟩) hnres).nat hN⟩
  | opaqueDecl cv value =>
    have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by
      simpa [ConLeche.basisNamesOk] using hnames
    have hR := hrun
    obtain ⟨-, type', value', -, -, rfl, -⟩ := hR
    exact ⟨opaqueStep m₀ hoff hcov₀ hrun hwf₂ hnres,
      (PlainStep.cons (c := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) hnres).nat hN⟩
  | axiomDecl cv =>
    refine ⟨axiomStep hind m₀ hoff hcov₀ hrun hnames hax hwf₂, ?_⟩
    rcases hrun with ⟨-, hq⟩ | ⟨hqs, type', -, -, hbranch⟩
    · exact (plainStep_quot hq).nat hN
    · have hres : ConLeche.reservedBasisNames.contains cv.name = false := by
        simpa [ConLeche.basisNamesOk, hqs] using hnames
      rcases hbranch with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, -, -, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
      · exact (PlainStep.cons (c := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) hres).nat hN
      · exact (PlainStep.cons (c := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) hres).nat hN
      · exact (PlainStep.cons (c := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) hres).nat hN
      · exact hN
      · exact (PlainStep.cons (c := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) hres).nat hN
  | quotDecl k cv =>
    obtain ⟨m', hag, hL, _, hleaf⟩ := basisS_at_quot consTransport m₀ hrun hwf₂
    exact ⟨⟨m', hag, hind.quot_cover m₀ m' hcov₀ hrun hwf₂ hag hL, newProofs_quot hrun hleaf⟩,
      (plainStep_quot hrun).nat hN⟩
  | indDecl block nP =>
    have hrun' : DeclIndRunDispatchK env block nP env₂ := hrun
    have hnoS : ∀ {M' : Name → List Nat → V},
        ProofLeavesOn (fun n => env.find? n = none) env₂ M' :=
      newProofs_noStmt fun n ci hf hn => stmtKind_of_ind (hnew n ci hf hn)
    unfold DeclIndRunDispatchK at hrun'
    cases hdf : ConLeche.readBlock nP block with
    | error _ => rw [hdf] at hrun'; exact hrun'.elim
    | ok p =>
      rw [hdf] at hrun'
      cases hk : ConLeche.basisNameHit block with
      | some kind =>
        -- a pinned block: L4's install at the record's names
        have hok : ConLeche.pinListOk block kind.decls = true := by
          simpa [ConLeche.basisNamesOk, hk] using hnames
        have hnq : kind ≠ .quotK := by
          rintro rfl
          have hm := List.mem_of_find?_eq_some hk
          simp at hm
        have hinst := basisInstallRun_of_block hk hok hdf hrun' fun n hn => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
          exact hfr c (by simp only [declConstants, hdf]; exact hc)
        have hN₂ := natFacts_basis hN hk hinst
        have hlist := hok
        simp only [ConLeche.pinListOk, Bool.and_eq_true] at hlist
        obtain ⟨hlist, hlinks⟩ := hlist
        refine ⟨?_, hN₂⟩
        cases kind with
        | quotK => exact absurd rfl hnq
        | natK =>
          obtain ⟨m', hag, hL⟩ := basisS_at_natK consTransport m₀ hlist hinst hwf₂
          exact ⟨m', hag, hind.basis_cover m₀ m' _ hcov₀ hnq hok hinst hwf₂ hag hL rfl, hnoS⟩
        | emptyK =>
          obtain ⟨m', hag, hL⟩ := basisS_at_emptyK consTransport m₀ hlist hinst hwf₂
          exact ⟨m', hag, hind.basis_cover m₀ m' _ hcov₀ hnq hok hinst hwf₂ hag hL rfl, hnoS⟩
        | falseK =>
          obtain ⟨m', hag, hL⟩ := basisS_at_falseK consTransport m₀ hlist hinst hwf₂
          exact ⟨m', hag, hind.basis_cover m₀ m' _ hcov₀ hnq hok hinst hwf₂ hag hL rfl, hnoS⟩
        | eqK =>
          obtain ⟨m', hag, p, hL⟩ := basisS_at_eqK consTransport m₀ hlist hlinks hinst hwf₂
          exact ⟨m', hag, hind.basis_cover m₀ m' _ hcov₀ hnq hok hinst hwf₂ hag hL ⟨p, rfl⟩, hnoS⟩
      | none =>
        -- the uniform install: the inductive tier's contract
        obtain ⟨m', hag', hcov', hN'⟩ := hind.install m₀ hoff hcov₀ hN hdf
          (unreserved_of_basisNamesOk hnames hk) hrun' hwf₂ hstrL
        exact ⟨⟨m', hag', hcov', hnoS⟩, hN'⟩

/-- **A checked declaration's new constants are its record's.** -/
theorem checkDecl_new {env env₂ : Env} {d : Declaration}
    (hd : checkDecl .verified (pureOps .verified) allow pins env d = .ok env₂) :
    ∀ n ci, env₂.find? n = some ci → env.find? n = none → ci ∈ declConstants d allow := by
  intro n ci hf hn
  rw [ConLeche.Cached.checkDecl_pushes hd] at hf
  have hm := ConLeche.Env.find?_mem hf
  simp only [ConLeche.Env.pushDelta, List.mem_append, List.mem_reverse] at hm
  rcases hm with hm | hm
  · exact hm
  · have : (env.find? ci.name).isSome = true := by
      unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, hm, by simp⟩
    rw [ConLeche.Env.find?_name hf, hn] at this; exact nomatch this

/-- **The per-declaration step, from the check**: every model of the environment extends, its
values kept, where a non-standard axiom's type is non-empty. -/
theorem FoldInv.step (hind : IndTier V) {env env₂ : Env} {d : Declaration}
    {M : Name → List Nat → V} (h : FoldInv V env M)
    (hd : checkDecl .verified (pureOps .verified) allow pins env d = .ok env₂)
    (hax : allow = true → ∀ a ∈ ConLeche.nonStdAxioms [d], ConLeche.Satisfiable M a) :
    ∃ M' : Name → List Nat → V, AgreeOn env M M' ∧ FoldInv V env₂ M' := by
  obtain ⟨hPL, m, hcov, hN, hag⟩ := h
  have hrun := ConLeche.Semantics.checkDeclRun_ofEnvFactsK hd
  obtain ⟨⟨m', hag', hcov', hnew⟩, hN'⟩ := declStepS hind m hcov hN hrun
    (ConLeche.Cached.checkDecl_fresh hd).2 (checkDecl_new hd) (ConLeche.Cached.checkDecl_pushes hd)
    fun ha a hm => (satisfiable_congr hag (nonStdAxiom_resolves hrun.2.1 hm)).mpr (hax ha a hm)
  have hagM : AgreeOn env M m'.M := fun n hn => (hag n hn).symm.trans (hag' n hn)
  refine ⟨m'.M, hagM, hPL.step m.wf (fun n ci hf => ?_) hagM hnew, m', hcov', hN', fun _ _ => rfl⟩
  rw [ConLeche.Cached.checkDecl_pushes hd]
  exact find?_pushDelta_of_fresh (ConLeche.Cached.checkDecl_fresh hd).2 hf

/-! ## The fold -/

/-- The non-standard axioms of a list, by its first record. -/
theorem nonStdAxioms_cons (d : Declaration) (ds : List Declaration) :
    ConLeche.nonStdAxioms (d :: ds) = ConLeche.nonStdAxioms [d] ++ ConLeche.nonStdAxioms ds := by
  unfold ConLeche.nonStdAxioms
  rw [← List.filterMap_append]
  rfl

/-- **Every model of an environment extends along a run from it**, up to the first non-standard
axiom of an empty type: there is one `M'` keeping the start's values, a model after every prefix
of the records whose non-standard axioms have non-empty types in `M'`.  Each such axiom takes a
member of its type; at the first without one the extension stops, and no longer prefix makes a
claim.  Without `allowAxioms` the run declares no such axiom but `sorryAx`, which it does not
install, so nothing is assumed. -/
theorem pureRun_models (hind : IndTier V) {ds : List Declaration} {E E' : Env}
    (hrun : ConLeche.PureRun allow pins ds E E') :
    ∀ {M : Name → List Nat → V}, FoldInv V E M →
    ∃ M' : Name → List Nat → V, AgreeOn E M M' ∧ ∀ ds', ds' <+: ds →
      (allow = true → ∀ a ∈ ConLeche.nonStdAxioms ds', ConLeche.Satisfiable M' a) →
      ∃ E₁, ConLeche.PureRun allow pins ds' E E₁ ∧ (ds' = ds → E₁ = E') ∧ FoldInv V E₁ M' := by
  classical
  induction hrun with
  | nil E =>
    intro M hM
    refine ⟨M, fun _ _ => rfl, fun ds' hp _ => ?_⟩
    obtain rfl := List.prefix_nil.mp hp
    exact ⟨E, .nil E, fun _ => rfl, hM⟩
  | @cons d ds E E₁ E' hd rest ih =>
    intro M hM
    by_cases hax : allow = true → ∀ a ∈ ConLeche.nonStdAxioms [d], ConLeche.Satisfiable M a
    · obtain ⟨M₁, hag₁, hM₁⟩ := hM.step hind hd hax
      obtain ⟨M', hag', hall⟩ := ih hM₁
      have hag : AgreeOn E M M' := fun n hn => (hag₁ n hn).trans (hag' n (by
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
        rw [ConLeche.Cached.checkDecl_pushes hd,
          find?_pushDelta_of_fresh (ConLeche.Cached.checkDecl_fresh hd).2 hci]
        rfl))
      refine ⟨M', hag, fun ds' hp hne => ?_⟩
      cases ds' with
      | nil => exact ⟨E, .nil E, (fun h => nomatch h), hM.agree hag⟩
      | cons d' ds' =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        obtain ⟨E₂, hrun₂, hend, hinv⟩ := hall ds' hp' fun ha a hm => hne ha a (by
          rw [nonStdAxioms_cons]; exact List.mem_append_right _ hm)
        exact ⟨E₂, .cons hd hrun₂, fun h => hend (List.cons.inj h).2, hinv⟩
    · refine ⟨M, fun _ _ => rfl, fun ds' hp hne => ?_⟩
      cases ds' with
      | nil => exact ⟨E, .nil E, (fun h => nomatch h), hM⟩
      | cons d' ds' =>
        obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hp
        exact absurd (fun ha a hm => hne ha a (by
          rw [nonStdAxioms_cons]; exact List.mem_append_left _ hm)) hax

/-- **Every model of an environment extends along a run that allows no axioms.** -/
theorem pureRun_model (hind : IndTier V) {ds : List Declaration} {E E' : Env}
    (hrun : ConLeche.PureRun false pins ds E E') {M : Name → List Nat → V} (hM : FoldInv V E M) :
    ∃ M' : Name → List Nat → V, AgreeOn E M M' ∧ FoldInv V E' M' := by
  obtain ⟨M', hag, hall⟩ := pureRun_models hind hrun hM
  obtain ⟨E₁, -, hE, hinv⟩ := hall ds (List.prefix_refl ds) fun h => nomatch h
  exact ⟨M', hag, hE rfl ▸ hinv⟩

/-- **The capstone, at the fold's invariant**: no stored constant has type `Empty`. -/
theorem FoldInv.no_Empty {env : Env} {M : Name → List Nat → V} (h : FoldInv V env M)
    (hnd : (env.consts.map (·.name)).Nodup) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const ConLeche.emptyName [] → False := by
  obtain ⟨-, m, -⟩ := h
  exact fun c hc hty => no_constant_of_Empty m (find?_self_of_nodup hnd hc) hty

/-- **The capstone about `False`, at the fold's invariant.** -/
theorem FoldInv.no_False {env : Env} {M : Name → List Nat → V} (h : FoldInv V env M)
    (hnd : (env.consts.map (·.name)).Nodup) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const ConLeche.falseName [] → False := by
  obtain ⟨-, m, -⟩ := h
  exact fun c hc hty => no_constant_of_False m (find?_self_of_nodup hnd hc) hty

end ConLeche.Model
