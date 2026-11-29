module

public import ConLeche.Model.Currency
public import ConLeche.Semantics.DivModEval
public import ConLeche.Verify.ProjTele
public import ConLeche.Verify.Denote.OpenVars
public import ConLeche.Verify.EnvGuards
public import ConLeche.IsModel
public import ConLeche.Verify.Level
public import ConLeche.Verify.RuleEqs

public section

/-!
# The environment laws (task #305)

The definitions `EnvModelM`'s fields are stated over — the `Nat`
recurrences, the `Eq` and opaque laws, the telescope fit and η coherence,
the fired modeled-iota contract, the tower projection law — in a
module of their own so that the rules tier's inputs
(`Model/Rules/Inputs.lean`) can name them without importing
`EnvModelM`'s establishment surface.
-/

namespace ConLeche.Model
open ConLeche.Semantics
open ConLeche.SetModel

open ConLeche.Term ConLeche.Verify SetTheory

open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal
  ReducibilityHint IndCaps RecRule)

universe w

-- `EnvModelM.lean` declares this variable EXPLICIT, for the structure's
-- sake; here it is implicit, for the residues below and
-- `teleFit_nil_inv`.  The other definitions bind their own `V`.
variable {V : Type w} [SetTheory V]

/-- **The structural-`Nat` recurrence law at the stored-term reading**
(task #161): every stored structural operation's defining
equations read under `denote` and hold as `interp` equalities at
the two-variable `Nat` context, with the level composition normalized
to the plain assignment (the heads are level-monomorphic).

Supplied as an `EnvModelM` field: established at the operation's own
install from the recorded `isDefEqCore` runs (`NatEqsRun`) through
`DefEqClaim` — the run-certificate route (`Model/NatEqs.lean`)
— and preserved across every other fresh cons.  Consumed by the
numeral-transport inductions, which close the literal rows `NatSuccRow`/`NatOpRow` of
`Model/Rules/Inputs.lean` (`Model/NatStep.lean`).

The law is keyed on the name being stored, whatever its kind: the
literal fast path fires by name, so its soundness reads the law off the
name.  Only a definition passes the install check at a certified name;
every other kind is refused there, which is what makes the law hold at
such a name vacuously.  The stored types' pins (`natOpPinnedOk`) are
kept as well, the operation's own and its dependencies': the head row
`NatOpHead` reads the operation's domains off its own (task #342 L12),
and the transports read the dependencies' heads off theirs.  The
install checks only the operation's own pin and that each dependency
is stored; a dependency's pin is its own entry's, read at the install
(`natOpDepsOk_install`). -/
@[expose] def NatOps {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) : Prop :=
  ∀ c ∈ ConLeche.natOpNames, ∀ ci, env.find? c = some ci →
    ConLeche.natOpGuard env c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true ∧
    ∀ eq ∈ ConLeche.natOpEquations 0 c, ∃ L R,
      denote m.acval env φ 2 eq.1 = some L ∧
      denote m.acval env φ 2 eq.2 = some R ∧
      ∀ (ρ : Nat → V) (x y : V),
        x ∈ˢ interp V ρ (m.acval ConLeche.natName φ) →
        y ∈ˢ interp V ρ (m.acval ConLeche.natName φ) →
        interp V (cons y (cons x ρ)) L
          = interp V (cons y (cons x ρ)) R

/-- **The pin-certified WF-recursive operations' guarded value
recurrences at the stored-term reading**: `DivModClausesV` is
valuation-generic and is fed the `acval` leaves' values.

Supplied as an `EnvModelM` field: established at the operation's own
install from the recorded certificate runs (`checkDivModCerts`'
verdict) through `InferClaim`/`DefEqClaim` — the run-certificate
route again (`Model/DivModCert.lean`) — and preserved across every
other fresh cons.  Consumed by the WF-op numeral transports.  Keyed
on the stored name, whatever its kind, and the stored types' pins
kept, as in `NatOps`. -/
@[expose] def DivMod {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) : Prop :=
  ∀ c ∈ ConLeche.natDivModNames, ∀ ci, env.find? c = some ci →
    ConLeche.natOpGuard env c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true ∧
    ∀ (ρ : Nat → V) (x y : V),
      x ∈ˢ interp V ρ (m.acval ConLeche.natName φ) →
      y ∈ˢ interp V ρ (m.acval ConLeche.natName φ) →
      DivModClausesV V (fun n => interp V ρ (m.acval n φ)) c x y

/-- **The pinned `Eq` spine's value at `interp`**, stated directly at
the three-fold application (the only form the certificate consumers
read).

**This is an environment law**, a field and not a theorem, because
the `Eq` leaf's value is fixed by the basis install (`eqValT` — the
`.eqE` former η-expanded) and by nothing else; its supplier is the
basis install (`declBasisPB_at`).  See the task #161 LITERAL TIER
seal III record. -/
@[expose] def EqLaw {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) : Prop :=
  ∀ (ci : ConstantInfo) (p : Name), env.find? eqName = some ci →
  ci.toConstantVal.levelParams = [p] →
  ∀ ψ : Name → Nat,
    -- the spine's **value**: the truth set of the equation
    (∀ (ρ : Nat → V) (A a b : V),
      A ∈ˢ (univ (ψ p) : V) → a ∈ˢ A → b ∈ˢ A →
      SetTheory.app (SetTheory.app (SetTheory.app
          (interp V ρ (m.acval eqName ψ)) A) a) b = eqv a b) ∧
    -- the spine's **grading**, and that it is a proposition (the
    -- certificate frame reads exactly these)
    ∀ (ρ : Nat → V) (Aa la ra : Term),
      WellDenoted V ρ Aa → WellDenoted V ρ la → WellDenoted V ρ ra →
      interp V ρ Aa ∈ˢ (univ (ψ p) : V) →
      interp V ρ la ∈ˢ interp V ρ Aa →
      interp V ρ ra ∈ˢ interp V ρ Aa →
      WellDenoted V ρ
          (.app (.app (.app (m.acval eqName ψ) Aa) la) ra) ∧
        interp V ρ (.app (.app (.app (m.acval eqName ψ) Aa) la) ra)
          ∈ˢ (univZero : V)

/-- `EqLaw` at the stored `Eq`'s parameter. -/
theorem EqLaw.at {V : Type w} [SetTheory V] {env : Env} {m : EnvModel V env}
    (h : EqLaw m) (hs : ConLeche.Verify.EqStored env) (ψ : Name → Nat) :
    (∀ (ρ : Nat → V) (A a b : V),
      A ∈ˢ (univ (ψ (ConLeche.Verify.eqLp env)) : V) → a ∈ˢ A → b ∈ˢ A →
      SetTheory.app (SetTheory.app (SetTheory.app
          (interp V ρ (m.acval eqName ψ)) A) a) b = eqv a b) ∧
    ∀ (ρ : Nat → V) (Aa la ra : Term),
      WellDenoted V ρ Aa → WellDenoted V ρ la → WellDenoted V ρ ra →
      interp V ρ Aa ∈ˢ (univ (ψ (ConLeche.Verify.eqLp env)) : V) →
      interp V ρ la ∈ˢ interp V ρ Aa →
      interp V ρ ra ∈ˢ interp V ρ Aa →
      WellDenoted V ρ
          (.app (.app (.app (m.acval eqName ψ) Aa) la) ra) ∧
        interp V ρ (.app (.app (.app (m.acval eqName ψ) Aa) la) ra)
          ∈ˢ (univZero : V) :=
  let ⟨ci, hf, hl⟩ := hs
  h ci _ hf hl ψ

/-- **The compiler-trust opaques are the identity, at `interp`**: the
stored `Lean.reduceNat`/`Lean.reduceBool` leaf, applied to a member of
its element type's reading, *is* that member.

**This is an environment law, as `EqLaw` is**: the opaque's leaf
value is fixed by its own install (`checkReducePin`'s identity
certificate) and by nothing else, so the only possible supplier is
that its check (an erasure factoring is refuted here for the same
reason as at `EqLaw`).

**Establishment**: `reduceOps_install` (`Model/ReduceOps.lean`),
at the opaque cons, from the *recorded* identity-certificate run
(`isDefEqCore .verified false env 1 (.app valA (reduceCertVar c))
(reduceCertVar c) = .ok true`) through `DefEqClaim` at the
one-entry element context.  **Preservation**: `reduceOps_cons_fresh`
at every other fresh cons (the law mentions two stored leaves, so it
crosses).  **Consumer**: the `ofReduceNat`/`ofReduceBool` axiom branch
(`Model/AxiomReduce.lean`), whose innermost membership obligation is
exactly `op a = a`. -/
@[expose] def ReduceOps {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) : Prop :=
  ∀ c ∈ ConLeche.reduceOpNames, ∀ cv : ConstantVal,
    env.find? c = some (.axiomInfo cv) →
    ConstantVal.matchesPin cv (ConLeche.reduceOpCvA c) = true →
    (env.find? (ConLeche.reduceElemName c)).isSome = true ∧
    ∀ (ψ : Name → Nat) (ρ : Nat → V) (x : V),
      x ∈ˢ interp V ρ (m.acval (ConLeche.reduceElemName c) ψ) →
      SetTheory.app (interp V ρ (m.acval c ψ)) x = x

/-! ## The telescope fit and the η constructor's coherence

The vocabulary of the structural-η law, which is the projection table's
(`TowerEtaLaw`, below), at every field count.

* **The telescope fit is `TeleFit`**: memberships only, the peeled
  body read under the extended environment (the `interp` analogue of
  `B.inst a`), no positivity anywhere — a graph-regime-only fit
  (`v ≠ 0` at every Π-type) would exclude a `Prop`-valued family's
  telescope.  Consumers recover residual memberships through
  `app_mem_piR`, whose `v = 0` fibre premise is the type reading's
  grading: no regime positivity is ever needed.
* **The laws carry their readings** (`∃ TCa, …`), the `NatOps`
  pattern: establishment stores the instantiated type's reading at
  its own environment; preservation transfers it *forward*
  (`denote_cons_mono`); consumers identify it with their own
  reading by determinism. -/

/-- **The telescope fit**: each argument value inhabits its progressively-peeled domain, the
peeled body read under the extended environment.  No positivity — the
squash-regime Π-types fit too, and consumers recover memberships
through `app_mem_piR` with the validity fibre facts. -/
inductive TeleFit (V : Type w) [SetTheory V] :
    (Nat → V) → Term → List V → V → Prop where
  | nil {ρ : Nat → V} {T : Term} : TeleFit V ρ T [] (interp V ρ T)
  | cons {ρ : Nat → V} {A B : Term} {a : V}
      {as : List V} {rest : V} :
      a ∈ˢ interp V ρ A →
      TeleFit V (cons a ρ) B as rest →
      TeleFit V ρ (.pi A B) (a :: as) rest

section
variable {V : Type w} [SetTheory V]

/-- The empty fit pins its residual (the inversion `cases` cannot do
in place, because the fit's type index is not a variable there). -/
theorem teleFit_nil_inv {ρ : Nat → V} {T : Term} {rest : V}
    (h : TeleFit V ρ T [] rest) : rest = interp V ρ T := by
  cases h; rfl

/-- A fit's residual is determined. -/
theorem TeleFit.rest_unique {ρ : Nat → V} {T : Term} {vs : List V} {r₁ r₂ : V}
    (h₁ : TeleFit V ρ T vs r₁) (h₂ : TeleFit V ρ T vs r₂) : r₁ = r₂ := by
  induction h₁ with
  | nil => exact (teleFit_nil_inv h₂).symm
  | cons _ _ ih =>
    cases h₂ with
    | cons _ h₂ => exact ih h₂

end

/-- **A fit past unchecked leading arguments**: `TeleSkipFit ρ T ps fs rest` — the values `ps`
are pushed past `T`'s leading binders, their memberships not asked, and `fs` fits the rest
(`TeleFit`) under the extended environment. -/
inductive TeleSkipFit (V : Type w) [SetTheory V] :
    (Nat → V) → Term → List V → List V → V → Prop where
  | fit {ρ : Nat → V} {T : Term} {fs : List V} {rest : V} :
      TeleFit V ρ T fs rest → TeleSkipFit V ρ T [] fs rest
  | skip {ρ : Nat → V} {A B : Term} {p : V} {ps fs : List V} {rest : V} :
      TeleSkipFit V (cons p ρ) B ps fs rest → TeleSkipFit V ρ (.pi A B) (p :: ps) fs rest

/-- **A graded spine at a family's leaf**: the values `ts` are a spine of terms whose
application to the leaf `L` is graded and not the point.  What the η laws ask
of the parameters; it reads no type, and at a recorded block it gives the fit of the
telescope (`spineFit_of_wellDenoted_mkAppN_lam`). -/
@[expose] def FamFit (V : Type w) [SetTheory V] (ρ : Nat → V) (L : Term) (ts : List V) : Prop :=
  ∃ vs : List Term, ts = vs.map (interp V ρ) ∧ WellDenoted V ρ (Term.mkAppN L vs) ∧
    interp V ρ (Term.mkAppN L vs) ≠ pt

/-- **The η constructor's telescope coherence** (task #342 L11b): at the
use's levels `us`, a member `x` of the family `T` at a graded spine of parameters `ts`
gives a spine `fab ρ ts x` (the parameters, then `x`'s projections) that fits the η
constructor `C`'s own type reading.  Without it the former's parameter telescope
and the constructor's are unrelated: a parameter compared only where
neither side is the point (structure η's comparison) says nothing
about a point-valued parameter, which only the constructor's telescope
pins (L11's finding 2).  Keyed on the constructor's lookup, so a stage
that has not stored it yet owes nothing. -/
@[expose] def EtaCoherent {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) (T C : Name) (lps : List Name)
    (us : List Level) (nP : Nat)
    (fab : (Nat → V) → List V → V → List V) : Prop :=
  ∀ (cvC : ConstantVal) (nPc nFc : Nat) (iT : Name),
    env.find? C = some (.ctorInfo cvC nPc nFc iT) →
    ∃ TCa : Term,
      denote m.acval env φ 0
        (cvC.type.instantiateLevelParams cvC.levelParams us) = some TCa ∧
      ∀ (ρ : Nat → V) (ts : List V) (x : V),
        ts.length = nP →
        FamFit V ρ (m.acval T (Level.substFn φ lps us)) ts →
        x ∈ˢ ts.foldl SetTheory.app
          (interp V ρ (m.acval T (Level.substFn φ lps us))) →
        x ≠ pt →
        ∃ restC : V, TeleFit V ρ TCa (fab ρ ts x) restC

/-- **`EtaCoherent` crosses a change of environment** that keeps the
constructor's lookup (backwards), its type's reading (forwards), the
family's leaf and the fabricated spine. -/
theorem EtaCoherent.transport {env env₂ : Env} {m : EnvModel V env}
    {m₂ : EnvModel V env₂} {φ : Name → Nat} {T C : Name} {lps : List Name}
    {us : List Level} {nP : Nat}
    {fab fab₂ : (Nat → V) → List V → V → List V}
    (h : EtaCoherent m φ T C lps us nP fab)
    (hfind : ∀ cvC nPc nFc iT, env₂.find? C = some (.ctorInfo cvC nPc nFc iT) →
      env.find? C = some (.ctorInfo cvC nPc nFc iT))
    (hread : ∀ (cvC : ConstantVal) (nPc nFc : Nat) (iT : Name) (TCa : Term),
      env.find? C = some (.ctorInfo cvC nPc nFc iT) →
      denote m.acval env φ 0
        (cvC.type.instantiateLevelParams cvC.levelParams us) = some TCa →
      denote m₂.acval env₂ φ 0
        (cvC.type.instantiateLevelParams cvC.levelParams us) = some TCa)
    (hT : m₂.acval T (Level.substFn φ lps us) = m.acval T (Level.substFn φ lps us))
    (hfab : ∀ ρ ts x, fab₂ ρ ts x = fab ρ ts x) :
    EtaCoherent m₂ φ T C lps us nP fab₂ := by
  intro cvC nPc nFc iT hf₂
  have hf := hfind cvC nPc nFc iT hf₂
  obtain ⟨TCa, hTCa, hfit⟩ := h cvC nPc nFc iT hf
  refine ⟨TCa, hread cvC nPc nFc iT TCa hf hTCa, fun ρ ts x hlen hft hmem => ?_⟩
  rw [hT] at hmem hft
  rw [hfab]
  exact hfit ρ ts x hlen hft hmem

/-! ## The fibres of a stored family (task #342 L7)

The real model's counterpart of the fragment's `IndFibLaw` (task #342
F1): an inductive family whose stored sort evaluates to `0` has
truth-value fibres, and one whose sort does not has **strict** fibres.
Every `Sort (n+1)` holds the truth values too (`univ` is cumulative),
so the universe does not say the second half; the inductive
constructions do (a fibre above `Prop` is a set of tagged tuples).

The stored sort is read off the type's reading: a former's type reads
as a Π-tower over its parameters and indices ending in `.sort n`, and
`n` is the stored sort at the reading's assignment (a block member's
`FormerData.read`: `.sort (resSort.eval ψ)`).

-/

/-- A Π-tower over a sort determines its domains and its sort. -/
theorem mkPisAV_sort_inj :
    ∀ {ab ab' : List Term} {n n' : Nat},
      mkPisAV ab (.sort n) = mkPisAV ab' (.sort n') →
        ab = ab' ∧ n = n'
  | [], [], _, _, h => ⟨rfl, Term.sort.inj h⟩
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | d :: ab, d' :: ab', _, _, h => by
    simp only [mkPisAV, Term.pi.injEq] at h
    obtain ⟨h1, h⟩ := h
    obtain ⟨h2, rfl⟩ := mkPisAV_sort_inj h
    exact ⟨by simp [h1, h2], rfl⟩

/-! ## The fired modeled-iota contract (task #161, iota tier)

The stored recursors' fired rules, at the stored terms' reading:

* **The law is `Term`-indexed**: the truthfulness transport is
  inherently about the applied reduct's *reading* (the ι step must
  hand the whnf loop a graded reading), and `WellDenoted` is
  `Term`-indexed.  A value-level law, as for the caps, would not
  carry that conjunct.
* **`TeleFitPA` is substitution-peeling** — `B.inst a` at the
  argument's *reading*, one ambient environment — so its residual
  agrees syntactically with the substituted readings the certificate's
  `defEqList` runs compare.  Substitution-peeling is available here
  because the arguments are readings (the caps' `TeleFit` has bare
  values and cannot substitute): `denote_beta` gives the residual
  identity directly, and the index pin decomposes the residual at the
  ambient environment.
* **The law takes no parameter comparison.**  Where the fired
  constructor application is not the point, the major's membership in
  the family at the comparands ties its fields; where it is the point,
  the index pin is the only premise (`RecRuleExtra`'s (U) derives it
  from the step's case-3 comparisons).  It does take the level
  equation; the ι step has it at case 3, and at case 2 reads the fired
  application at the comparand levels first (`RecRuleExtra`'s (T)).  The `.nested` pins' grading
  clause quantifies the pin's own open reading (`denote` at depth
  `rP`), at the reading substituted along the argument prefix —
  `Term.instRevChain`.
* **The fired equality is present**, and the transport clause grades
  the applied reduct.
* The law **carries the RHS reading** (`∃ Ra`), with the bare-`R`
  grading unconditional (the `NatOps`/caps carried-reading pattern —
  establishment stores, preservation transfers forward, consumers
  identify by determinism).

The statements live here because `RecRules` is an `EnvModelM` field.

**Establishment**: the inductive install, where the flagged new
mathematics lives (a `Prop`-valued motive's minors at the squash
regime).  **Consumer**: the ι rule's soundness (`Red.iota_sound`,
`Model/Rules/IotaSound.lean`). -/

/-- **The telescope fit of readings** (substitution-peeling): each argument reading inhabits its
progressively-substituted domain, one ambient environment, the
residual a `Term` at that environment. -/
inductive TeleFitPA (V : Type w) [SetTheory V] (ρ : Nat → V) :
    Term → List Term → Term → Prop where
  | nil {T : Term} : TeleFitPA V ρ T [] T
  | cons {A B rest : Term} {a : Term}
      {as : List Term} :
      interp V ρ a ∈ˢ interp V ρ A →
      TeleFitPA V ρ (B.inst a) as rest →
      TeleFitPA V ρ (.pi A B) (a :: as) rest

/-- A fit's residual is determined. -/
theorem TeleFitPA.rest_unique {V : Type w} [SetTheory V] {ρ : Nat → V} :
    ∀ {T : Term} {as : List Term} {r₁ r₂ : Term},
      TeleFitPA V ρ T as r₁ → TeleFitPA V ρ T as r₂ → r₁ = r₂
  | _, _, _, _, .nil, h₂ => by cases h₂; rfl
  | _, _, _, _, .cons _ h₁, h₂ => by
    cases h₂ with
    | cons _ h₂ => exact TeleFitPA.rest_unique h₁ h₂

/-- A fit's prefix fits, to some intermediate residual. -/
theorem TeleFitPA.take {V : Type w} [SetTheory V] {ρ : Nat → V} :
    ∀ {T rest : Term} {as : List Term}, TeleFitPA V ρ T as rest →
      ∀ n : Nat, ∃ mid, TeleFitPA V ρ T (as.take n) mid := by
  intro T rest as h
  induction h with
  | @nil T' =>
    intro n
    refine ⟨T', ?_⟩
    rw [List.take_nil]
    exact TeleFitPA.nil
  | @cons A B rest' a as' hmem htail ih =>
    intro n
    cases n with
    | zero => exact ⟨_, TeleFitPA.nil⟩
    | succ n =>
      obtain ⟨mid, hm⟩ := ih n
      exact ⟨mid, TeleFitPA.cons hmem hm⟩

/-- The reverse-opening substitution chain of readings (outermost
argument consumed first, each at cut `0`, lifted past the arguments
still to come). -/
@[expose] def _root_.ConLeche.Term.Term.instRevChain :
    List Term → Term → Term
  | [], X => X
  | v :: vs, X =>
    instRevChain vs (X.inst (v.liftN vs.length) 0)

/-- **The constructor residual's index pin**: the residual decomposes as a spine
whose trailing arguments agree with the recursor's index arguments,
all at the ambient environment. -/
@[expose] def IotaIndexPin {V : Type w} [SetTheory V] (ρ : Nat → V)
    (restC : Term) (cnP mI rP : Nat) (xs : List Term) : Prop :=
  ∃ (Ha : Term) (cargsa : List Term),
    restC = Term.mkAppN Ha cargsa ∧
    (mI = rP ∨ cargsa.length = cnP + (mI - rP)) ∧
    ∀ i, i < mI - rP →
      interp V ρ (cargsa.getD (cnP + i) default)
        = interp V ρ (xs.getD (rP + i) default)

/-- **The index pin, compared where neither side is the point** (task
#342 L10): what the ι step's index comparison gives under the
conditional claims. -/
@[expose] def IotaIndexPinC {V : Type w} [SetTheory V] (ρ : Nat → V)
    (restC : Term) (cnP mI rP : Nat) (xs : List Term) : Prop :=
  ∃ (Ha : Term) (cargsa : List Term),
    restC = Term.mkAppN Ha cargsa ∧
    (mI = rP ∨ cargsa.length = cnP + (mI - rP)) ∧
    ∀ i, i < mI - rP →
      interp V ρ (cargsa.getD (cnP + i) default) ≠ pt →
      interp V ρ (xs.getD (rP + i) default) ≠ pt →
      interp V ρ (cargsa.getD (cnP + i) default)
        = interp V ρ (xs.getD (rP + i) default)

/-- **The family a constructor's type concludes in**, read off the type (the walk to its
result's head): what the model's facts about a constructor's family are stated at.  The
checker reads the family at the constructor record's `induct` instead (`ctorFamily`), which
is the same by `CtorWF` (`ctorTypeFamily_eq`). -/
@[expose] def ctorTypeFamily (find? : Name → Option ConstantInfo) (cvj : ConstantVal) :
    Option (ConstantVal × ConLeche.IndCaps) :=
  match cvj.type.piResult.getAppFn with
  | .const T _ => ConLeche.ctorFamily find? T
  | _ => none

/-- At a constructor whose type concludes in `T`, the family read off the type is the one
stored at `T`. -/
theorem ctorTypeFamily_eq {f : Name → Option ConstantInfo} {cvj : ConstantVal} {T : Name}
    {us : List Level} (h : cvj.type.piResult.getAppFn = .const T us) :
    ctorTypeFamily f cvj = ConLeche.ctorFamily f T := by
  unfold ctorTypeFamily; rw [h]

/-- **What the ι case split's `false` establishes** at a constructor and the
comparand levels, with no K rule: the family a constructor concludes in is never
`Prop` there.  Its stored type ends in a sort that is never zero, or it reaches
one only by reduction, and then the use walked it (`FormerSort`): at every
valuation its reading is a tower of function spaces over a universe above `0`,
unless a stage is the point. -/
@[expose] def FamNZ {V : Type w} [SetTheory V] (acval : Name → (Name → Nat) → Term) (env : Env)
    (φ : Name → Nat) (cvj : ConstantVal) (us : List Level) : Prop :=
  ∃ cvT caps, ctorTypeFamily env.find? cvj = some (cvT, caps) ∧
    cvT.levelParams.length = us.length ∧
    (ConLeche.formerNeverZero cvT us = true ∨
      (ConLeche.formerResSort cvT.type = none ∨
        ConLeche.reservedBasisNames.contains cvT.name = false) ∧ ∃ w : Nat, w ≠ 0 ∧
        ∀ ta : Term, denote acval env φ 0
            (cvT.type.instantiateLevelParams cvT.levelParams us) = some ta →
          ∀ ρ : Nat → V, TowerEndsPt (caps.nparams + caps.nIdx) (interp V ρ ta) w)

/-- A constructor's family reads the lookup at the name its type concludes in. -/
theorem ctorFamily_congr {f g : Name → Option ConstantInfo} {cvj : ConstantVal}
    (h : ∀ T us, cvj.type.piResult.getAppFn = .const T us → f T = g T) :
    ctorTypeFamily f cvj = ctorTypeFamily g cvj := by
  unfold ctorTypeFamily ConLeche.ctorFamily
  split
  · next T us hh => rw [h T us hh]
  · rfl

/-- A constructor's family is a stored inductive. -/
theorem ctorFamily_find {f : Name → Option ConstantInfo} {cvj cvT : ConstantVal}
    {caps : ConLeche.IndCaps} (h : ctorTypeFamily f cvj = some (cvT, caps)) :
    ∃ T us, cvj.type.piResult.getAppFn = .const T us ∧ f T = some (.indInfo cvT caps) := by
  unfold ctorTypeFamily ConLeche.ctorFamily at h
  split at h
  · next T us hh =>
    split at h
    · next hf =>
      cases Option.some.inj h
      exact ⟨T, us, hh, hf⟩
    · exact nomatch h
  · exact nomatch h

/-- `FamNZ` reads the family's lookup and the reading of its type. -/
theorem FamNZ.congr {V : Type w} [SetTheory V] {acval acval' : Name → (Name → Nat) → Term}
    {env env' : Env} {φ : Name → Nat} {cvj cvj' : ConstantVal} {us : List Level}
    (hfam : ctorTypeFamily env'.find? cvj' = ctorTypeFamily env.find? cvj)
    (hde : ∀ (cvT : ConstantVal) (caps : ConLeche.IndCaps) (ta : Term),
      ctorTypeFamily env.find? cvj = some (cvT, caps) →
      denote acval env φ 0 (cvT.type.instantiateLevelParams cvT.levelParams us) = some ta →
      denote acval' env' φ 0 (cvT.type.instantiateLevelParams cvT.levelParams us) = some ta)
    (h : FamNZ (V := V) acval' env' φ cvj' us) : FamNZ (V := V) acval env φ cvj us := by
  obtain ⟨cvT, caps, hf, hl, hc⟩ := h
  rw [hfam] at hf
  refine ⟨cvT, caps, hf, hl, hc.imp id fun ⟨hn, w, hw, ht⟩ => ⟨hn, w, hw, fun ta hta ρ => ?_⟩⟩
  exact ht ta (hde cvT caps ta hf hta) ρ

/-- **The ι case split's environment facts, one rule**.
`RecRuleLaw`'s main clause takes the levels, parameters and index
comparisons as equations; under the conditional claims the ι step has
them only where neither side is the point, and at a K rule or a family
that is never `Prop` at the comparand levels it runs no check of the
constructor application at all.  What the step consumes instead, at the
recursor's levels:

* **K** (the recursor's K flag): the rule's law at the recursor's own
  parameters, for any major value in the major's domain (the
  fragment's `RecRuleLawK`: inversion of the family's least
  fixed point) — the reduct, the minor, does not mention the major;
* **the constructor's arity**: its stored type binds the spine
  syntactically, so a graded application of it that is not the point
  fits its telescope;
* **(S) case 2**: where the family is never `Prop` at the comparand
  levels (`FamNZ`, what the checker's test establishes), the recursor's
  major domain holds no point;
* **(T) case 2, the constructor's levels**: there a fired application
  that is not the point, at the constructor's own levels and spine, is
  also an application of the constructor at the comparand levels, to a
  graded spine with the same fields that fits its telescope there —
  the major's membership in the family at the comparands ties the
  injection's fields (the same argument as for the parameters), so the
  main law applies at the comparand levels;
* **(P) the slot at the point**: where the major domain holds the
  point, every fitting constructor application is the point (the
  family is `Prop` there; the fragment's slot law);
* **(U) coherence**: at a fired spine where the constructor application
  is the point (case 3, where the step compares the levels and
  parameters with the rule's comparands and the indices), the
  conditional index comparison is an equation (read off the
  parameters' conditional comparison).

(P) and (U) are read only at case 3, so they take the level equation. -/
@[expose] def RecRuleExtra {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat)
    (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    ∀ TVa : Term,
      denote m.acval env φ 0
        (cv.type.instantiateLevelParams cv.levelParams us) = some TVa →
    -- K
    (isK = true → RecRule.nfields rl = 0 ∧
      ∀ Ra : Term,
        denote m.acval env φ 0
          ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) = some Ra →
      ∀ (ρ : Nat → V) (xs : List Term) (a restR : Term),
        xs.length = mI →
        TeleFitPA V ρ TVa (xs ++ [a]) restR →
        (∀ x ∈ xs, WellDenoted V ρ x) →
        interp V ρ (Term.mkAppN
            (m.acval n (Level.substFn φ cv.levelParams us)) (xs ++ [a]))
          = interp V ρ (Term.mkAppN Ra (xs.take rP)) ∧
        ((∀ x ∈ xs, WellDenoted V ρ x) →
          WellDenoted V ρ (Term.mkAppN Ra (xs.take rP)))) ∧
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    -- the constructor's arity
    (cvj.type.stripPis (cnP + RecRule.nfields rl)).isSome = true ∧
    (isK = false →
    -- (S)
    (FamNZ (V := V) m.acval env φ cvj
        (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP).1 →
      ∀ (ρ : Nat → V) (xs : List Term) (a restR : Term),
        xs.length = mI → TeleFitPA V ρ TVa (xs ++ [a]) restR →
        interp V ρ a ≠ pt) ∧
    -- (T)
    (FamNZ (V := V) m.acval env φ cvj
        (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP).1 →
      ∀ (usj : List Level), usj.length = cvj.levelParams.length →
      ∀ TVja : Term,
        denote m.acval env φ 0
          (cvj.type.instantiateLevelParams cvj.levelParams usj) = some TVja →
      ∀ (ρ : Nat → V) (xs ys : List Term) (restR restC : Term),
        xs.length = mI →
        ys.length = cnP + RecRule.nfields rl →
        TeleFitPA V ρ TVa
          (xs ++ [Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys]) restR →
        TeleFitPA V ρ TVja ys restC →
        (∀ x ∈ xs, WellDenoted V ρ x) → (∀ y ∈ ys, WellDenoted V ρ y) →
        interp V ρ (Term.mkAppN
          (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) ≠ pt →
        ∃ (usj' : List Level) (ys' : List Term) (TVja' restC' : Term),
          usj'.length = cvj.levelParams.length ∧
          Level.substFn φ cvj.levelParams usj'
            = Level.substFn φ cvj.levelParams
                (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP).1 ∧
          denote m.acval env φ 0
            (cvj.type.instantiateLevelParams cvj.levelParams usj') = some TVja' ∧
          ys'.length = ys.length ∧
          ys'.drop cnP = ys.drop cnP ∧
          (∀ y ∈ ys', WellDenoted V ρ y) ∧
          TeleFitPA V ρ TVja' ys' restC' ∧
          interp V ρ (Term.mkAppN
              (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj')) ys')
            = interp V ρ (Term.mkAppN
              (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys)) ∧
    ∀ (usj : List Level), usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj
        = Level.substFn φ cvj.levelParams
            (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP).1 →
    ∀ TVja : Term,
      denote m.acval env φ 0
        (cvj.type.instantiateLevelParams cvj.levelParams usj) = some TVja →
    -- (P)
    (∀ (ρ : Nat → V) (xs : List Term) (a restR : Term),
        xs.length = mI → TeleFitPA V ρ TVa (xs ++ [a]) restR →
        interp V ρ a = pt →
      ∀ (ys : List Term) (restC : Term), TeleFitPA V ρ TVja ys restC →
        ys.length = cnP + RecRule.nfields rl →
        (∀ y ∈ ys, WellDenoted V ρ y) →
        interp V ρ (Term.mkAppN
          (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) = pt) ∧
    -- (U)
    (∀ (ρ : Nat → V) (xs ys : List Term) (restR restC : Term),
        xs.length = mI →
        ys.length = cnP + RecRule.nfields rl →
        TeleFitPA V ρ TVa
          (xs ++ [Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys]) restR →
        TeleFitPA V ρ TVja ys restC →
        (∀ x ∈ xs, WellDenoted V ρ x) → (∀ y ∈ ys, WellDenoted V ρ y) →
        (RecRule.fire rl = .plain →
          interp V ρ (Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) = pt →
          ∀ i, i < cnP → i < mI →
            interp V ρ (ys.getD i default) ≠ pt → interp V ρ (xs.getD i default) ≠ pt →
            interp V ρ (ys.getD i default) = interp V ρ (xs.getD i default)) →
        (∀ lvls pins, RecRule.fire rl = .nested lvls pins →
          interp V ρ (Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) = pt →
          ∀ i, i < cnP →
          ∀ vpa : Term,
            denote m.acval env φ rP
              (ConLeche.Verify.openRev 0 rP
                ((pins.getD i default).instantiateLevelParams
                  cv.levelParams us)) = some vpa →
            interp V ρ (ys.getD i default) ≠ pt →
            interp V ρ (Term.instRevChain (xs.take rP) vpa) ≠ pt →
            interp V ρ (ys.getD i default)
              = interp V ρ (Term.instRevChain (xs.take rP) vpa)) →
        (interp V ρ (Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) = pt →
          IotaIndexPinC (V := V) ρ restC cnP mI rP xs) →
        interp V ρ (Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) = pt →
          IotaIndexPin (V := V) ρ restC cnP mI rP xs))

/-- **A rule's parameters, read in the rule prefix's context**: `ps` reads as
the parameters the rule applies its constructor to — the prefix's leading
arguments `xs`, or, at a nested rule, its pins chained over `xs`
(`recFireComparands`' second component, read). -/
@[expose] def RuleParamsRead {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) (cv : ConstantVal) (rP cnP : Nat)
    (us : List Level) (rl : RecRule) (ρ : Nat → V) (xs ps : List Term) : Prop :=
  ps.length = cnP ∧ ∀ i, i < cnP →
    match RecRule.fire rl with
    | .nested _ pins => ∀ vpa : Term,
        denote m.acval env φ rP
          (ConLeche.Verify.openRev 0 rP
            ((pins.getD i default).instantiateLevelParams cv.levelParams us)) = some vpa →
        interp V ρ (ps.getD i default) = interp V ρ (Term.instRevChain xs vpa)
    | _ => interp V ρ (ps.getD i default) = interp V ρ (xs.getD i default)

/-- **Reading the parameters, transported**: where the nested pins read alike (and a rule that
is not nested stays so), a reading of the parameters on one side is one on the other. -/
theorem RuleParamsRead.transport {V : Type w} [SetTheory V] {env env' : Env}
    {m : EnvModel V env} {m' : EnvModel V env'} {φ : Name → Nat} {cv cv' : ConstantVal}
    {rP cnP : Nat} {us us' : List Level} {rl rl' : RecRule} {ρ : Nat → V} {xs ps : List Term}
    (hnest : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∃ lvls' pins',
      RecRule.fire rl' = .nested lvls' pins' ∧ ∀ i (vpa : Term),
        denote m.acval env φ rP (ConLeche.Verify.openRev 0 rP
          ((pins.getD i default).instantiateLevelParams cv.levelParams us)) = some vpa →
        denote m'.acval env' φ rP (ConLeche.Verify.openRev 0 rP
          ((pins'.getD i default).instantiateLevelParams cv'.levelParams us')) = some vpa)
    (hplain : (∀ lvls pins, RecRule.fire rl ≠ .nested lvls pins) →
      ∀ lvls pins, RecRule.fire rl' ≠ .nested lvls pins)
    (h : RuleParamsRead m' φ cv' rP cnP us' rl' ρ xs ps) :
    RuleParamsRead m φ cv rP cnP us rl ρ xs ps := by
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, fun i hi => ?_⟩
  have h' := h i hi
  unfold RuleParamsRead at *
  cases hf : RecRule.fire rl with
  | nested lvls pins =>
    obtain ⟨lvls', pins', hf', hv⟩ := hnest lvls pins hf
    rw [hf'] at h'
    intro vpa hvpa
    exact h' vpa (hv i vpa hvpa)
  | plain | levels _ =>
    have hn : ∀ lvls pins, RecRule.fire rl ≠ .nested lvls pins := fun _ _ h => by
      rw [hf] at h; exact nomatch h
    have hn' := hplain hn
    cases hf' : RecRule.fire rl' with
    | nested lvls pins => exact absurd hf' (hn' lvls pins)
    | plain | levels _ => rw [hf'] at h'; exact h'

/-- **A rule's constructor takes the rule's levels** (task #617): the constructor stored under
the rule's name has as many level parameters as the rule gives it (`recFireLevelCount`: the
constructor's own at a plain rule, the recorded levels at a nested or a quotient rule), so the
rule's ι equation reads its constructor at every level assignment. -/
@[expose] def RecRuleLevels (env : Env) (rl : RecRule) : Prop :=
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ConLeche.recFireLevelCount rl cvj.levelParams = cvj.levelParams.length

/-- A plain rule takes its constructor's own levels. -/
theorem RecRuleLevels.of_plain {env : Env} {rl : RecRule} (h : RecRule.fire rl = .plain) :
    RecRuleLevels env rl := by
  intro cvj _ _ _ _
  simp [ConLeche.recFireLevelCount, h]

/-- **One rule's typing, forward** (task #610): the facts that make a rule's
ι equation (`ConLeche.iotaEq`) typed in the model.  First, the constructor takes the rule's
levels (`RecRuleLevels`); then, at the recursor's levels
`us` and the constructor's comparand levels, wherever `xs` fits the
recursor's rule prefix (its first `rP` binders) and `ps` reads as the rule's
parameters there:

* where some fields fit the constructor's field binders at the parameters (`TeleSkipFit`: the
  parameters pushed, their memberships not asked), the parameters fit the constructor's
  parameter binders — where no fields fit, the rule's equation has no instances, and nothing is
  asked;
* at fields `fs` completing that fit and index arguments `is` pinned to the
  constructor's conclusion (`IotaIndexPin`: the residual's index arguments
  read as `is`), the prefix, the indices and the constructor application fit
  the recursor's whole telescope, and the residual — the motive at the
  indices and the major — is a type of the motive's universe.

The universe clause is a separate fact, not a consequence of the fit: the
motive's domain and the recursor's index and major binders agree only up to
the install's definitional equality, and over an empty domain a motive is
the point, not a family of types.  This is the converse direction of what
the ι step's soundness needs (`RecRuleLaw` takes the fit as a premise); it is
established where `RecRuleLaw` is, at the installs. -/
@[expose] def RecRuleFit {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  RecRuleLevels env rl ∧
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ TVa : Term,
    denote m.acval env φ 0 (cv.type.instantiateLevelParams cv.levelParams us) = some TVa →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ (usj : List Level), usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj
      = Level.substFn φ cvj.levelParams
          (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP).1 →
  ∀ TVja : Term,
    denote m.acval env φ 0 (cvj.type.instantiateLevelParams cvj.levelParams usj) = some TVja →
  ∀ (ρ : Nat → V) (xs ps : List Term) (mid : Term),
    xs.length = rP → (∀ x ∈ xs, WellDenoted V ρ x) → TeleFitPA V ρ TVa xs mid →
    (∀ p ∈ ps, WellDenoted V ρ p) → RuleParamsRead m φ cv rP cnP us rl ρ xs ps →
    (∀ (fs : List V) (restF : V), fs.length = RecRule.nfields rl →
      TeleSkipFit V ρ TVja (ps.map (interp V ρ)) fs restF →
      ∃ r, TeleFitPA V ρ TVja ps r) ∧
    ∀ (fs is : List Term) (restC : Term),
      fs.length = RecRule.nfields rl → is.length = mI - rP →
      (∀ f ∈ fs, WellDenoted V ρ f) → (∀ i ∈ is, WellDenoted V ρ i) →
      TeleFitPA V ρ TVja (ps ++ fs) restC →
      IotaIndexPin (V := V) ρ restC cnP mI rP (xs ++ is) →
      ∃ restR, TeleFitPA V ρ TVa
          (xs ++ is ++ [Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) (ps ++ fs)])
          restR ∧
        ∀ (pre idx : List Expr) (rest body : Expr) (u : Level),
          (cv.type.instantiateLevelParams cv.levelParams us).stripPis rP = some (pre, rest) →
          rest.stripPis (mI - rP + 1) = some (idx, body) →
          ConLeche.motiveLevel? pre (mI - rP) body = some u →
          interp V ρ restR ∈ˢ (univ (Level.eval φ u) : V)

/-- **One rule's fired modeled-iota contract at `interp`** (see the
section note). -/
@[expose] def RecRuleLaw {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat)
    (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rl : RecRule) :
    Prop :=
  rP ≤ mI ∧
  (∀ us : List Level, us.length = cv.levelParams.length →
    ∃ Ra : Term,
      denote m.acval env φ 0
        ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us)
        = some Ra ∧
      (∀ ρ : Nat → V, WellDenoted V ρ Ra) ∧
      -- The nested pins' open readings are carried with a
      -- CONTEXT-GUARDED chain grading (an unconditional `∀ ρ` form is
      -- refutable: the checker's certificate is about the pins
      -- instantiated at the public frame, and converts only
      -- context-guarded).  The grading is stated of the chained term
      -- at the chain's own environment: `TeleFitPA` is that
      -- environment's `Sat` in closed form.  The consumer reads it to
      -- run the case-3 pin comparison's claim (`RecRuleExtra`'s (U)).
      (∀ lvls pins, RecRule.fire rl = .nested lvls pins →
        ∀ i, i < pins.length →
        ∃ vpa : Term,
          denote m.acval env φ rP
            (ConLeche.Verify.openRev 0 rP
              ((pins.getD i default).instantiateLevelParams
                cv.levelParams us)) = some vpa ∧
          ∀ (ρ : Nat → V) (zs : List Term) (TVa restR : Term),
            zs.length = rP →
            (∀ z ∈ zs, WellDenoted V ρ z) →
            denote m.acval env φ 0
              (cv.type.instantiateLevelParams cv.levelParams us)
              = some TVa →
            TeleFitPA V ρ TVa zs restR →
            WellDenoted V ρ
              (Term.instRevChain zs vpa)) ∧
      ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
        env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
      ∀ (usj : List Level) (ρ : Nat → V) (xs ys : List Term)
        (TVa TVja restR restC : Term),
        xs.length = mI →
        ys.length = cnP + RecRule.nfields rl →
        usj.length = cvj.levelParams.length →
        Level.substFn φ cvj.levelParams usj
          = Level.substFn φ cvj.levelParams
              (ConLeche.recFireComparands rl cnP cv.levelParams us
                cvj.levelParams [] rP).1 →
        -- the fired spine is graded (task #342 S5b: the constructor's own
        -- parameters are not compared outside case 3; its application is
        -- read at them, `genOutCtorOwn`)
        (∀ y ∈ ys, WellDenoted V ρ y) →
        -- the index pin, owed only where the fired constructor application
        -- is the point (task #342 L10: a family never `Prop` at the
        -- instance fires with no index comparison; the law reads the pin
        -- only at a `Prop` valuation)
        (interp V ρ (Term.mkAppN
            (m.acval (RecRule.ctor rl) (Level.substFn φ cvj.levelParams usj)) ys) = pt →
          IotaIndexPin (V := V) ρ restC cnP mI rP xs) →
        denote m.acval env φ 0
          (cv.type.instantiateLevelParams cv.levelParams us)
          = some TVa →
        denote m.acval env φ 0
          (cvj.type.instantiateLevelParams cvj.levelParams usj)
          = some TVja →
        TeleFitPA V ρ TVa
          (xs ++ [Term.mkAppN
            (m.acval (RecRule.ctor rl)
              (Level.substFn φ cvj.levelParams usj)) ys]) restR →
        TeleFitPA V ρ TVja ys restC →
        interp V ρ
            (Term.mkAppN
              (m.acval n (Level.substFn φ cv.levelParams us))
              (xs ++ [Term.mkAppN
                (m.acval (RecRule.ctor rl)
                  (Level.substFn φ cvj.levelParams usj)) ys]))
          = interp V ρ
              (Term.mkAppN Ra
                (xs.take rP ++ ys.drop cnP)) ∧
        ((∀ a ∈ xs, WellDenoted V ρ a) → (∀ b ∈ ys, WellDenoted V ρ b) →
          WellDenoted V ρ
            (Term.mkAppN Ra
              (xs.take rP ++ ys.drop cnP))))
  ∧ RecRuleExtra m φ n cv mI rP isK rl
  ∧ RecRuleFit m φ cv mI rP rl

/-- The fired modeled-iota contract, keyed on every stored recursor. -/
@[expose] def RecRules {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) : Prop :=
  ∀ (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule),
    env.find? n = some (.recInfo cv mI rP isK rules) →
    ∀ rl ∈ rules, RecRuleLaw m φ n cv mI rP isK rl

/-! ## The tower projection law (task #175 wiring, W5)

A projection-table entry (the direct-structure install's native
entries — task #175 tower-flag: the only ones) is typed by the checker
generically — the stored `ty` peeled along the parameters and the
subject (`inferBody`'s tower branch) — and reduced by the structural
rule `proj_i (ctor p⃗ x⃗) ↦ x_i`; the reading is the uniform
`projNV (i + 1)` (`denote`'s tower branch: behind the tag).  The P `.proj` rows therefore
need, per stored tower entry, exactly two semantic facts about the
environment: the **typing law** (the projection of a member of the
family lands in the peeled entry type's reading, graded) and the
**iota law** (the projection of a certified constructor spine is the
selected field's reading).  Both are **environment laws** in the sense
of `rec_rules` — fixed by the direct install and by nothing
else — so they are a field of `EnvModelM`, established at the install and
transported across every other cons
(`towerOk_cons_fresh`, `Model/RecRulesCons.lean`).

**Why the typing law is stated over a syntactic peel** (`peelPis`)
rather than a `TeleFitPA` fit: the `.proj` infer row holds the
subject's *reduced type* as a graded reading (`WellDenoted` of the family
application) and the subject's membership in it — never a certified
parameter spine, since the family application is a *type* the run
produced, not an application it checked.  Building a fit from the
grading alone would need the leaf's λ-domains pinned to the type
reading's Π-domains at every row; the law takes the grading and the
membership as its premises instead, and the install discharges the
pinning once.  The residual is then the *syntactic* peel of the
entry-type reading along the readings (`denote_instPisAt_peel`,
the fit-free mirror of `TeleFitPA.peelPis`), which the row computes
from the checker's own `instPisAt` run.

The iota law takes the constructor application's grading alone (see
its clause). -/

/-- The syntactic Π-peel along a list of readings: the fit's residual
without the memberships (`TeleFitPA`'s spine, data only). -/
@[expose] def _root_.ConLeche.Term.Term.peelPis : Term → List Term → Option Term
  | T, [] => some T
  | .pi _ B, a :: as => peelPis (B.inst a) as
  | _, _ :: _ => none

/-- A fit's residual is the peel's. -/
theorem TeleFitPA.peelPis {V : Type w} [SetTheory V] {ρ : Nat → V} :
    ∀ {T rest : Term} {as : List Term}, TeleFitPA V ρ T as rest →
      Term.peelPis T as = some rest := by
  intro T rest as h
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- **The structural-η law of a tower-backed family** (task #175 W4c;
keyed on the table): a member of
the family instance is the constructor at the parameters and the tower
readings (`projS`) of its own projections — the value-level content of
the η certificate's `.proj T j b` fabrication (`etaProjs`).  Keyed on
the table so that the direct install alone answers it, at every field
count: a fieldless structure's table has no entry, and its law says
that every member is the constructor at the parameters (the unit-like
test's structure arm reads it at any field count). -/
@[expose] def TowerEtaLaw {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) (T : Name)
    (tbl : ProjTable) : Prop :=
  ∀ (cvT : ConstantVal) (capsT : IndCaps),
    env.find? T = some (.indInfo cvT capsT) →
    ∀ us : List Level, us.length = tbl.levelParams.length →
      (∀ (ρ : Nat → V) (ts : List V) (x : V),
        ts.length = tbl.numParams →
        FamFit V ρ (m.acval T (Level.substFn φ tbl.levelParams us)) ts →
        x ∈ˢ ts.foldl SetTheory.app
          (interp V ρ (m.acval T (Level.substFn φ tbl.levelParams us))) →
        x = (ts ++ (List.range tbl.numFields).map fun j =>
              ConLeche.SetTheory.Tower.projS (j + 1) x).foldl SetTheory.app
            (interp V ρ
              (m.acval tbl.ctor (Level.substFn φ tbl.levelParams us)))) ∧
      (capsT.eta = true →
        EtaCoherent m φ T tbl.ctor tbl.levelParams us tbl.numParams
          (fun _ ts x => ts ++ (List.range tbl.numFields).map fun j =>
            ConLeche.SetTheory.Tower.projS (j + 1) x))

/-- **One stored table's law**: the table's level parameters are the
stored former's, and the family's structural-η law holds
(`TowerEtaLaw`). -/
@[expose] def TowerTableLaw {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) (T : Name) (tbl : ProjTable) : Prop :=
  (∃ (cvT : ConstantVal) (capsT : IndCaps),
    env.find? T = some (.indInfo cvT capsT) ∧
    cvT.levelParams = tbl.levelParams) ∧
  TowerEtaLaw m φ T tbl

/-- **The rows of a projection's guard, read** (task #480): over a reading
`ds` of the constructor's telescope, the projected field's domain and that
of every earlier field a later one uses are propositions.  Term-level: what
the use's own derivations (`projGuardRows`) establish, at the environment
of the use. -/
@[expose] def TowerRowsAt (V : Type w) [SetTheory V] (w : Nat) (cty : Expr) (nP idx : Nat)
    (ds : List Term) : Prop :=
  ∀ j, j ≤ idx → (j = idx ∨ ConLeche.structUsedLater cty nP j = true) →
    ∀ ρ : Nat → V, Sat V (ds.take (nP + j)).reverse ρ →
      interp V ρ (ds.getD (nP + j) default) ∈ˢ (univ w : V)

/-- The rows at a use lie in the universe `w`, read off the constructor's type. -/
@[expose] def RowsAt {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) (entry : ProjEntry) (us : List Level)
    (cvC : ConstantVal) (u : Nat) : Prop :=
  ∀ (ds : List Term) (b : Term),
    denote m.acval env φ 0 (cvC.type.instantiateLevelParams cvC.levelParams us)
      = some (mkPisAV ds b) →
    entry.numParams + entry.idx < ds.length →
    TowerRowsAt V u cvC.type entry.numParams entry.idx ds

/-- **The typing law's premise at a use** (official `infer_proj`), what the guard
establishes by the structure's stored type: a sort that is not `Prop`; the rows
propositions; or, where the sort is walked to, a tower over `u` at every valuation,
with `u` above `0` or the rows in `univ u`. -/
@[expose] def TowerGuardAt {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) (entry : ProjEntry) (us : List Level)
    (cvC : ConstantVal) : Prop :=
  (∃ cvT caps s, env.find? entry.structName = some (.indInfo cvT caps) ∧
    ConLeche.formerResSort cvT.type = some s ∧ s.isAlwaysZero = false) ∨
  RowsAt m φ entry us cvC 0 ∨
  ∃ cvT caps u, env.find? entry.structName = some (.indInfo cvT caps) ∧
    (∀ ta : Term, denote m.acval env φ 0
        (cvT.type.instantiateLevelParams cvT.levelParams us) = some ta →
      ∀ ρ : Nat → V, TowerEndsPt (caps.nparams + caps.nIdx) (interp V ρ ta) u) ∧
    (u ≠ 0 ∨ RowsAt m φ entry us cvC u)

/-- The premise moves against a reading's transport. -/
theorem TowerGuardAt.mono {V : Type w} [SetTheory V] {env₁ env₂ : Env}
    {m₁ : EnvModel V env₁} {m₂ : EnvModel V env₂} {φ : Name → Nat} {entry : ProjEntry}
    {us : List Level} {cvC : ConstantVal}
    (hf : env₂.find? entry.structName = env₁.find? entry.structName)
    (hdT : ∀ cvT caps t, env₁.find? entry.structName = some (.indInfo cvT caps) →
      denote m₁.acval env₁ φ 0 (cvT.type.instantiateLevelParams cvT.levelParams us) = some t →
      denote m₂.acval env₂ φ 0 (cvT.type.instantiateLevelParams cvT.levelParams us) = some t)
    (hd : ∀ t, denote m₁.acval env₁ φ 0 (cvC.type.instantiateLevelParams cvC.levelParams us)
        = some t →
      denote m₂.acval env₂ φ 0 (cvC.type.instantiateLevelParams cvC.levelParams us) = some t)
    (h : TowerGuardAt m₂ φ entry us cvC) : TowerGuardAt m₁ φ entry us cvC := by
  rcases h with ⟨cvT, caps, s, hT, hs, hz⟩ | hr | ⟨cvT, caps, u, hT, ht, hu⟩
  · exact .inl ⟨cvT, caps, s, hf ▸ hT, hs, hz⟩
  · exact .inr (.inl fun ds b hrd hl => hr ds b (hd _ hrd) hl)
  · refine .inr (.inr ⟨cvT, caps, u, hf ▸ hT, fun ta hta ρ => ht ta (hdT _ _ _ (hf ▸ hT) hta) ρ,
      hu.imp id fun hr ds b hrd hl => hr ds b (hd _ hrd) hl⟩)

/-- **One tower-backed entry's projection law** (see the section
docstring): the entry's stored data agrees with the stored former and
constructor, and at every level instantiation the typing law
holds under the guard at the use (`TowerGuardAt`) and the iota law where the
redex is not the point.  The family's structural-η law is its table's
(`TowerTableLaw`).

Task #175 S1: the entry stores a *body* scoped at the parameters and
the subject, not a type; the typing law is stated over the reading
of `projTele (nP + 1) body` — the body under `nP + 1` dummy binders
(`ConLeche/Verify/ProjTele.lean`) — whose `instPisAt` peel along the
parameters and the subject is exactly the checker's one
`instantiateList` (`ProjEntry.typeAt`, `instPisAt_typeAt`).  The
dummy binders carry the reading only; the law never reads them. -/
@[expose] def TowerEntryLaw {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat)
    (T : Name) (i : Nat) (entry : ProjEntry) : Prop :=
  entry.structName = T ∧ entry.idx = i ∧
  i < entry.numFields ∧
  (∃ (cvT : ConstantVal) (capsT : IndCaps),
    env.find? T = some (.indInfo cvT capsT) ∧
    cvT.levelParams = entry.levelParams) ∧
  ∃ (cvC : ConstantVal) (iT : Name),
    env.find? entry.ctor
      = some (.ctorInfo cvC entry.numParams entry.numFields iT) ∧
    cvC.levelParams = entry.levelParams ∧
    (∀ us : List Level, us.length = entry.levelParams.length →
      -- (A) the typing law
      (∃ Ta : Term,
        denote m.acval env φ 0
          (ConLeche.projTele (entry.numParams + 1)
            (entry.body.instantiateLevelParams entry.levelParams us)) = some Ta ∧
        (∀ (ρ : Nat → V) (vs : List Term) (x rest : Term),
          vs.length = entry.numParams →
          WellDenoted V ρ (Term.mkAppN
            (m.acval T (Level.substFn φ entry.levelParams us)) vs) →
          -- the subject's type is not the point (a type, at the caller)
          interp V ρ (Term.mkAppN
            (m.acval T (Level.substFn φ entry.levelParams us)) vs) ≠ pt →
          WellDenoted V ρ x →
          interp V ρ x ∈ˢ interp V ρ (Term.mkAppN
            (m.acval T (Level.substFn φ entry.levelParams us)) vs) →
          Term.peelPis Ta (vs ++ [x]) = some rest →
          -- the guard at the use, or a subject that is not the point
          (TowerGuardAt m φ entry us cvC ∨ interp V ρ x ≠ pt) →
          WellDenoted V ρ (projNV (i + 1) x) ∧ WellDenotedTy V ρ rest ∧
            interp V ρ (projNV (i + 1) x) ∈ˢ interp V ρ rest)) ∧
      -- (B) the iota law: the projection of a *graded* constructor
      -- application is the selected field, where it is not the point
      -- (a reduction claims nothing of the point, and at a squash
      -- instance the application is the point).  Two premises: the
      -- application's grading (its slot chain), and the spine's fit
      -- against the constructor's own type reading (`projCert`'s arity
      -- check, `teleArity_sound`).
      (∃ TCa : Term,
        denote m.acval env φ 0
          (cvC.type.instantiateLevelParams cvC.levelParams us) = some TCa ∧
        (∀ (ρ : Nat → V) (ys : List Term) (rest : V),
        ys.length = entry.numParams + entry.numFields →
        WellDenoted V ρ (Term.mkAppN
          (m.acval entry.ctor (Level.substFn φ entry.levelParams us)) ys) →
        TeleFit V ρ TCa (ys.map (interp V ρ)) rest →
        interp V ρ (projNV (i + 1) (Term.mkAppN
            (m.acval entry.ctor (Level.substFn φ entry.levelParams us)) ys)) ≠ pt →
        interp V ρ (projNV (i + 1) (Term.mkAppN
            (m.acval entry.ctor (Level.substFn φ entry.levelParams us)) ys))
          = interp V ρ (ys.getD (entry.numParams + i) default))))

/-- **The tower projection law, keyed on every stored table and every
stored entry** (`RecRules`'s sibling).  Task #175 tower-flag: every
stored table is a real one, so the law is uniform — no flag premise. -/
structure TowerOk {V : Type w} [SetTheory V] {env : Env}
    (m : EnvModel V env) (φ : Name → Nat) : Prop where
  /-- each table's η law, whatever its field count -/
  table : ∀ (T : Name) (tbl : ProjTable), env.findTable? T = some tbl →
    TowerTableLaw m φ T tbl
  /-- each entry's typing and iota laws -/
  entry : ∀ (T : Name) (i : Nat) (entry : ProjEntry),
    env.findProj? T i = some entry →
    TowerEntryLaw m φ T i entry

/-! ## The install-tier residues -/

/-- **The `const` clause's residue, P currency**: a stored constant's
leaf inhabits its type's reading, a graded type. -/
@[expose] def ConstType {env : Env} (m : EnvModel V env)
    (φ : Name → Nat) : Prop :=
  ∀ (d : Nat) (n : Name) (ci : ConLeche.ConstantInfo) (us : List Level),
    env.find? n = some ci →
    us.length = ci.toConstantVal.levelParams.length →
    ∃ ta,
      denote m.acval env φ d
        (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us) = some ta ∧
      (∀ ρ : Nat → V, WellDenotedTy V ρ ta) ∧
      ∀ ρ : Nat → V,
        interp V ρ (m.acval n
            (Level.substFn φ ci.toConstantVal.levelParams us))
          ∈ˢ interp V ρ ta

/-- **The `Nat`-literal clause's residue, over the core**: the zero's
membership and the successor's, at the leaf valuation's own
`Nat` leaf, which is a type. -/
@[expose] def NatHeads {env : Env} (m : EnvModel V env)
    (φ : Name → Nat) : Prop :=
  ConLeche.natLitSupported env = true →
  ∀ ρ : Nat → V,
    interp V ρ (m.acval natZeroName (Level.substFn φ [] []))
      ∈ˢ interp V ρ (m.acval natName (Level.substFn φ [] [])) ∧
    interp V ρ (m.acval natSuccName (Level.substFn φ [] []))
      ∈ˢ piR 1 (interp V ρ (m.acval natName (Level.substFn φ [] [])))
        (fun _ => interp V ρ
          (m.acval natName (Level.substFn φ [] []))) ∧
    IsTy (interp V ρ (m.acval natName (Level.substFn φ [] [])))

/-- **A definition's leaf against its value's reading**: the reading
itself, or, for a definition of a proposition, the canonical proof
`.prf`, where the reading is a graded proof at every valuation.  The
second arm is what makes every proof's leaf the same term, so that two
proofs of one statement in two modules are one constant of the modular
theorem (`ConLeche/Modular.lean`). -/
@[expose] def LeafReads (V : Type w) [SetTheory V] (leaf t : Term) : Prop :=
  t = leaf ∨ (leaf = .prf ∧ ∀ ρ : Nat → V, WellDenoted V ρ t ∧ interp V ρ t = pt)

/-- **The unfolding supplier the P-tier delta exit consumes**: a stored
definition's value reads, at every level assignment, and the reading
is the constant's own leaf or, for a proof, interprets as the leaf
does (`LeafReads`).  Definitions only: a theorem is opaque to
reduction (`unfoldDefinition` has no `thmInfo` arm), so the invariant
keeps no equation between a theorem's value and its leaf — the leaf is
an inhabitant of the statement, and that is all the install
establishes.

The install tier discharges it. -/
@[expose] def AcvalDefnInst {env : Env} (m : EnvModel V env) : Prop :=
  ∀ (ψ : Name → Nat) (cv : ConstantVal) (value : Expr),
    (∃ hint : ReducibilityHint,
      ConstantInfo.defnInfo cv value hint ∈ env.consts) →
    ∃ t, denote m.acval env ψ 0 value = some t ∧ LeafReads V (m.acval cv.name ψ) t

end ConLeche.Model
