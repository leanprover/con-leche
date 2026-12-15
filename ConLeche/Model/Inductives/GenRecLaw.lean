module

public import ConLeche.Model.Inductives.GenFam

public section

/-!
# The generated recursors' ι laws and stage on values (task NOTERM, wave B, L5 Gen)

* `GenIotaLaw` — the ι equation (`RecRuleLaw`'s third conjunct);
* `recRuleLawS_of` — one rule's law from its conjuncts;
* `genRecRulesS_cons` — the fired ι contract at the post-recursor environment: the old rules'
  (transported, deviation 2 of wave A) and the new recursors';
* `genRecStaged` — the stage's obligation from the new recursors' type readings, through
  `blockRecStagedS_of`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The fired ι equation of one rule** (`RecRuleLaw`'s third conjunct, its ι part). -/
@[expose] def GenIotaLaw (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (n : Name)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ (usj : List Level) (xs ys : List V),
      xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (ctorApp M φ rl usj ys = pt → IotaIndexPinC M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      ParamsAgree M φ cv us rl usj xs ys cnP mI rP →
      (ctorApp M φ rl usj ys = pt → IotaIndexPin M φ TVj ys.length ys cnP mI rP xs) ∧
      appList (M n (lv φ us)) (xs ++ [ctorApp M φ rl usj ys]) =
          appList (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) ∧
        SpineOk (evalS M φ rhs) (xs.take rP ++ ys.drop cnP)

theorem IotaIndexPin.cond {M : Name → List Nat → V} {φ : Name → Nat} {T : Expr}
    {k p m r : Nat} {xs ys : List V} (h : IotaIndexPin M φ T k ys p m r xs) :
    IotaIndexPinC M φ T k ys p m r xs := by
  have ⟨H, args, he, hl, hi⟩ := h
  exact ⟨H, args, he, hl, fun i h _ _ => hi i h⟩

/-- **One rule's fired ι contract from its conjuncts.** -/
theorem recRuleLawS_of {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule}
    (hrP : rP ≤ mI)
    (hwd : ∀ us : List Level, us.length = cv.levelParams.length →
      WellDenoted M φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) ∧
      (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i < pins.length →
        ∀ zs : List V, zs.length = rP →
          FitsS (teleS M φ rP (cv.type.instantiateLevelParams cv.levelParams us)) zs →
          WellDenoted M φ σ₀ (pushList zs ρ₀)
            ((pins.getD i default).instantiateLevelParams cv.levelParams us)))
    (hι : GenIotaLaw env M φ n cv mI rP rl)
    (hext : RecRuleExtra env M φ n cv mI rP isK rl) (hfitR : RecRuleFit env M φ cv mI rP rl) :
    RecRuleLaw env M φ n cv mI rP isK rl := by
  refine ⟨hrP, fun us hus => ⟨(hwd us hus).1, (hwd us hus).2, ?_⟩, hext, hfitR⟩
  intro cvj p f iT hf usj xs ys hx hy hj hs _ hsp hp hfit hjfit hpa
  exact (hι us hus cvj p f iT hf usj xs ys hx hy hj hs hsp (fun h => (hp h).cond)
    hfit hjfit hpa).2

end ConLeche.Model
