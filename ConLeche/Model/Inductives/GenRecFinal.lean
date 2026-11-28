module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.RecRulesConsS

public section

/-!
# The generated recursor stage, assembled on values (task NOTERM, wave B, L5 Gen bulk)

`genRecStageS` — the recursors' stage's obligation `BlockRecStagedS` (`GenRecS.lean`) at the
cons of the generated family (`consBlockRecsT`), from the family `Gm ψ` (`genFamOf` at the
run's class data, `GenRecAssembly.lean`) and the rows a run gives of it (`GenRowsS`):

* `GenRowsS` — the rows, one field per obligation of `genRecStagedS`: the environment facts
  (well formed, an extension, the recursors' names fresh), the new recursors' type rows (its
  stored type's value telescope and body are the family's, a graded type), the laws other than
  the fired ι contract at the recursors' model (`laws`: the cons transports), and per new
  rule its rows (`GenRuleRowsS`), its grading, its `RecRuleExtraS` and `RecRuleFitS`;
* `genRecStageS` — the stage from the rows: the old rules cross by `recRulesS_ext`, the new
  ones are `recRuleLawS_of` at `genIotaRowsS_of`.

The rows are discharged from the run in the files named at each field.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The rows of the generated recursors' stage** at the extension `envC → env₃`, the family
`Gm` (per level assignment, its classes read in `mC`), the recursors' names `names`, their
level parameters `lps` and their family positions `idx`; `M'` below is the recursors' model
`genRecM mC.M names lps idx (fun ψ => (Gm ψ).fam (hS ψ))`. -/
structure GenRowsS (envC env₃ : Env) (mC : EnvModelS V envC) {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFamS V mC.M K nT) (hS : ∀ ψ, (Gm ψ).Split)
    (names lps : List Name) (idx : Name → Nat) : Prop where
  /-- the post-recursor environment is well formed -/
  wf : ConLeche.EnvWF env₃
  /-- it extends the constructors' environment -/
  ext : EnvExtS envC env₃
  /-- the recursors' names are fresh -/
  fresh : ∀ n ∈ names, envC.find? n = none
  /-- the new constants are the recursors, their types the family's -/
  types : ∀ n ci, env₃.find? n = some ci → envC.find? n = none →
    n ∈ names ∧ idx n < K ∧ ci.toConstantVal.levelParams = lps ∧
    (∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules) ∧
    (ci.toConstantVal.type.stripPis (nT (idx n) + 1)).isSome = true ∧
    (∀ vals : List Nat, vals.length = lps.length →
      TeleEq (((Gm (Level.assign lps vals)).fam (hS _)).T (idx n))
        (evalTele (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ))
          (Level.assign lps vals) σ₀ (nT (idx n) + 1) ρ₀ ci.toConstantVal.type)) ∧
    (∀ vals : List Nat, vals.length = lps.length → ∀ as,
      FitsS (((Gm (Level.assign lps vals)).fam (hS _)).T (idx n)) as →
      ((Gm (Level.assign lps vals)).fam (hS _)).B (idx n) as =
        eval (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) (Level.assign lps vals)
          σ₀ (pushList as ρ₀) (piBody (nT (idx n) + 1) ci.toConstantVal.type)) ∧
    (∀ vals : List Nat, vals.length = lps.length →
      WellDenotedTy (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ))
        (Level.assign lps vals) σ₀ ρ₀ ci.toConstantVal.type)
  /-- the laws but the fired ι contract cross to the recursors' model (the cons transports) -/
  laws : RecRulesS env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) →
    EnvLawsS V env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ))
  /-- the recorded blocks cross to the recursors' model (`LfpOkS.transport`, `CanonCrestS`) -/
  lfp : ∀ D ∈ mC.lfpBlocks, LfpOkS env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) D
  /-- every new rule: its family recursor, its rows, its grading, its extra facts, its fit -/
  rules : ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), envC.find? n = none →
    env₃.find? n = some (.recInfo cv mI rP isK rules) → ∀ rl ∈ rules,
    idx n < K ∧ rP ≤ mI ∧
    GenRuleRowsS env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) mC.M φ n cv mI
      rP rl Gm hS (idx n) ∧
    (∀ us : List Level, us.length = cv.levelParams.length →
      WellDenoted (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) φ σ₀ ρ₀
          ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) ∧
      (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i < pins.length →
        ∀ zs : List V, zs.length = rP →
          FitsS (teleS (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) φ rP
            (cv.type.instantiateLevelParams cv.levelParams us)) zs →
          WellDenoted (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) φ σ₀
            (pushList zs ρ₀) ((pins.getD i default).instantiateLevelParams cv.levelParams us))) ∧
    RecRuleExtraS env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) φ n cv mI rP
      isK rl ∧
    RecRuleFitS env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) φ cv mI rP rl

/-- **THE GENERATED RECURSORS' STAGE, on values**: from the rows of the family. -/
theorem genRecStageS {envC env₃ : Env} (mC : EnvModelS V envC) {K : Nat} {nT : Nat → Nat}
    {Gm : (Name → Nat) → GenFamS V mC.M K nT} {hS : ∀ ψ, (Gm ψ).Split}
    {names lps : List Name} {idx : Name → Nat}
    (h : GenRowsS envC env₃ mC Gm hS names lps idx) : BlockRecStagedS envC env₃ mC := by
  have hag : AgreeOn envC mC.M (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) :=
    agreeOn_recConsM h.fresh
  have hrr : RecRulesS env₃ (genRecM mC.M names lps idx fun ψ => (Gm ψ).fam (hS ψ)) :=
    recRulesS_ext h.ext mC.wf mC.laws.rec_ctors hag mC.laws.rec_rules
      fun φ n cv mI rP isK rules hf hn rl hrl => by
        obtain ⟨hc, hrP, hrows, hwd, hext, hfit⟩ := h.rules φ n cv mI rP isK rules hn hf rl hrl
        exact recRuleLawS_of hc hrP hwd (genIotaRowsS_of hc hrP hrows) hext hfit
  exact genRecStagedS mC h.wf h.ext.find h.fresh h.types (h.laws hrr) h.lfp

end ConLeche.Model
