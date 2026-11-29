module

public import ConLeche.Model.Inductives.GenFitWire
public import ConLeche.Model.Inductives.BlockRunS
import ConLeche.Verify.Inductives.GenRecScoped

public section

/-!
# The classes live at every fitting prefix (task NOTERM, Gen bulk phase 4, J5)

`GenParamsLiveS` (`GenFitWire.lean`, fit1's premise): at every prefix spine fitting the
generator's shared prefix, every class's parameters fit its datum's parameter telescope.

* **Member classes** (`genParamsLive_member`): the prefix's first `nP` binders are the canonical
  parameters (`ClassGen.prefixBinders`), and those open the first member's former type
  (`genRun_ctx`), so the first `nP` values fit that type's value telescope
  (`openTele_openPisAtFvars`) — which IS the run's datum's parameter telescope
  (`BlockDataS.ofRun`: `params ψ = teleS M₀ ψ nP (blkMem p 0).cvT.type`), read in the model
  `M₀` the former type resolves in (`evalTele_congr_M`). The old route (`genParams_fit_run`)
  compared nothing either.
* **Outside classes** stay a premise (`GenOutParamsLiveS`): the class key's parameters read at
  the prefix fit the recorded container's parameters — the class check's typing of the key
  against the family (`familyKeyCheck`, old `GenOutKeyFit`), whose value reading is the
  container's, not the generator's.
* `genParamsLive_of` — `GenParamsLiveS` from the two.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

theorem fvarsBelow_zero_of_hasFvar : ∀ {e : Expr}, e.hasFvar = false → Expr.fvarsBelow 0 e := by
  intro e
  induction e <;> simp_all [Expr.fvarsBelow, Expr.hasFvar]

/-- The generator's prefix starts with its parameters' binders. -/
theorem ClassGen.pre_params {g : ClassGen} (hg : ConLeche.ClassGenScoped g) :
    ∃ slotBs, g.pre = g.params.map Expr.fvarTypeD ++ slotBs := by
  have hp := hg.pre
  unfold ConLeche.ClassGen.prefixBinders at hp
  obtain ⟨slotBs, -, h⟩ := Option.bind_eq_some_iff.mp hp
  simp only [Option.pure_def, Option.some.injEq] at h
  exact ⟨slotBs, h.symm⟩

/-- **A member class's parameters fit at every fitting prefix**: the first `nP` values of a
spine fitting the generator's prefix fit the run's datum's parameter telescope. -/
theorem genParamsLive_member {env envI envC : Env} {p : BlockShape} {nb : Bool}
    {pos : NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) p nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (M₀ Mc : Name → List Nat → V) (hag : AgreeOn env M₀ Mc)
    (hres : (blkMem p 0).cvT.type.constsResolve env = true)
    (hfv : (blkMem p 0).cvT.type.hasFvar = false) (isorts : List (List Level))
    (ψ : Name → Nat) (xs : List V) (hfit : FitsS (openTele Mc ψ ρ₀ σ₀ 0 R.g.pre) xs) :
    FitsS ((BlockDataS.ofRun M₀ p isorts).toLfp.params ψ) (xs.take R.g.nP) := by
  obtain ⟨cv0, rest, h0, hop, -, -⟩ := ConLeche.genRun_ctx R
  have hcv0 : cv0 = (blkMem p 0).cvT := by
    simp only [ConLeche.BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
    obtain ⟨ms, hms, rfl⟩ := h0
    simp only [blkMem]
    cases hm : p.members with
    | nil => rw [hm] at hms; exact nomatch hms
    | cons a as => rw [hm] at hms; simp at hms; subst hms; rfl
  subst hcv0
  obtain ⟨slotBs, hpre⟩ := ClassGen.pre_params hg
  have hparams : R.g.params = R.ctx.params := rfl
  have hnP : R.g.nP = p.nP := rfl
  obtain ⟨hlen, hheq, -⟩ := openTele_openPisAtFvars (M := Mc) (φ := ψ) ρ₀ p.nP σ₀ hop
    (fvarsBelow_zero_of_hasFvar hfv)
  rw [hpre, hparams] at hfit
  have hxl : xs.length = (R.ctx.params.map Expr.fvarTypeD ++ slotBs).length := hfit.length_eq
  have htl : (xs.take p.nP).length = (R.ctx.params.map Expr.fvarTypeD).length := by
    simp only [List.length_take, List.length_map, hlen] at hxl ⊢
    simp only [List.length_append, List.length_map, hlen] at hxl
    omega
  rw [← List.take_append_drop p.nP xs] at hfit
  have h1 := ((FitsS_openTele_append ρ₀ _ _ σ₀ 0 htl).mp hfit).1
  have h2 := (FitsS_of_heq (by simpa using hlen) hheq _).mp h1
  rw [hnP]
  show FitsS (evalTele M₀ ψ σ₀ p.nP ρ₀ (blkMem p 0).cvT.type) (xs.take p.nP)
  rw [evalTele_congr_M hag p.nP ρ₀ hres]
  exact h2

/-- **The outside classes live at every fitting prefix** (the class check's typing of each
outside key against its family: the old `GenOutKeyFit`): the premise left. -/
@[expose] def GenOutParamsLiveS (mC : EnvModelS V envC) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∀ c, c < K → (genCi g rd c).member = none →
      FitsS (((genClsS mC.M ψ g rd DB Dc mc cvc).D c).params
        ((genClsS mC.M ψ g rd DB Dc mc cvc).ψ c)) ((genClsS mC.M ψ g rd DB Dc mc cvc).ps c xs)

/-- **`GenParamsLiveS` at the run's datum**: member classes by `genParamsLive_member`, outside
ones by `GenOutParamsLiveS`. -/
theorem genParamsLive_of {env envI envC : Env} {p : BlockShape} {nb : Bool}
    {pos : NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) p nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (mC : EnvModelS V envC) (M₀ : Name → List Nat → V)
    (hag : AgreeOn env M₀ mC.M)
    (hres : (blkMem p 0).cvT.type.constsResolve env = true)
    (hfv : (blkMem p 0).cvT.type.hasFvar = false) (isorts : List (List Level))
    {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hout : GenOutParamsLiveS mC R.g R.rd out.length (BlockDataS.ofRun M₀ p isorts).toLfp Dc mc
      cvc) :
    GenParamsLiveS mC R.g R.rd out.length (BlockDataS.ofRun M₀ p isorts).toLfp Dc mc cvc := by
  intro ψ xs hfit c hc
  cases hm : (genCi R.g R.rd c).member with
  | none => exact hout ψ xs hfit c hc hm
  | some t =>
    have hms : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, -, h4⟩ := genClsS_member (M := mC.M) (ψ := ψ)
      (DB := (BlockDataS.ofRun M₀ p isorts).toLfp) (Dc := Dc) (mc := mc) (cvc := cvc) hms
    rw [h1, h2, h4]
    exact genParamsLive_member R hg M₀ mC.M hag hres hfv isorts ψ xs hfit

end ConLeche.Model
