module

public import ConLeche.Model.Inductives.GenRecLaw

public section

/-!
# The ι case split's facts at the generated recursors, on values (task NOTERM, L5 Gen bulk)

`RecRuleExtra` (`Model/Env/Laws.lean`) at a new rule — the last-but-one conjunct of
`GenRows.rules` (`GenRecFinal.lean`).  The old file (task #342 L10) read the K witness, the
arity and the clauses (S)/(T)/(P)/(U) through the Term readings of the recursor's and the
constructor's types; here every clause is about the CLASS the major lies in, read off the family
(`GenFam`) the recursor's leaf is:

* `GenSpine` — the recursor's spines are the family's: its value telescope at every use is the
  family's (`genTypeRows`), its prefix the family's;
* `genMajor_of_split` — at a fitting recursor spine the major lies in its class's carrier at
  the index tuple, the class live, the indices fitting (the family's `Split` + `split_of_former`);
* `genExtra_S` — (S): a class of nonzero width has no point in its carrier (`carrier_case`,
  `injNePt`);
* `genExtra_K` — the K law from the fired ι law at a witness spine (`GenKWit`, the old
  `RecRuleKWit`);
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Core

variable {Mc M' : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

/-- **The recursor's spines are the family's** at every use `us`: the recursor's value
telescope (at `M'`, the use's levels) fits exactly where the family's telescope `T c` does, and
its rule prefix and major position are the family's. -/
@[expose] def GenSpine (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFam V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (c : Nat) : Prop :=
  mI = nT c ∧ ∀ us : List Level, us.length = cv.levelParams.length →
    rP = (Gm (Level.assign cv.levelParams (lv φ us))).rP ∧
    ∀ as, FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us)) as ↔
      FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).T c) as

/-- **The major of a fitting recursor spine** lies in its class's carrier at the index tuple of
the spine's indices, the class live at the prefix and the indices fitting its index telescope
(the family's `Split` and `TgtCls.split_of_former`). -/
theorem genMajor_of_split (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} (hc : c < K) (hsp : GenSpine M' Gm φ cv mI rP c) {us : List Level}
    (hus : us.length = cv.levelParams.length) {xs : List V} {a : V}
    (hfit : FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
      (xs ++ [a])) :
    let G := Gm (Level.assign cv.levelParams (lv φ us))
    G.C.Live (xs.take rP) c ∧ FitsS (G.C.ids (xs.take rP) c) (xs.drop rP) ∧
      G.C.tupOf c (xs.drop rP) ∈ˢ G.C.Is (xs.take rP) c ∧
      a ∈ˢ app (G.C.Cr (xs.take rP) c) (G.C.tupOf c (xs.drop rP)) := by
  intro G
  obtain ⟨hrP, hT⟩ := hsp.2 us hus
  obtain ⟨-, hl, his, hx⟩ := hS _ c hc xs a ((hT _).mp hfit)
  rw [← hrP] at hl his hx
  obtain ⟨h1, h2⟩ := TgtCls.split_of_former G.ok hc hl his hx
  exact ⟨hl, his, h1, h2⟩

/-- **(S) at the class**: a class of nonzero width has no point in its carrier. -/
theorem genExtra_S_core {C : TgtCls V} (hC : C.Ok Mc K) {c : Nat} (hc : c < K) {xs : List V}
    {t a : V} (ht : t ∈ˢ C.Is xs c) (ha : a ∈ˢ app (C.Cr xs c) t)
    (hw : (C.D c).w (C.ψ c) ≠ 0) : a ≠ pt := by
  obtain ⟨j, fs, -, rfl⟩ := (hC.cl c hc).carrier_case (TgtCls.live_of_mem_Is ht).2
    (hC.lt_N hc) (TgtCls.idx_of_mem_Is ht) ha
  exact (hC.cl c hc).injNePt _ hw _ _ _

/-- **The class's width is nonzero** at a fitting recursor spine wherever the rule's
constructor's family is never `Prop` at the comparand levels (`FamNZ`): the class row (S)
reads.  Stated at the fit: off every fit a tower reads no universe (`TowerEndsPt` holds
vacuously over an empty parameter telescope). -/
@[expose] def GenNZ (env : Env) (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFam V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    FamNZ env M' φ cvj (cmpLevels rl cnP cv cvj rP us) →
    ∀ (xs : List V) (a : V), xs.length = mI →
      FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [a]) →
    ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) ≠ 0

/-- **(S)**: at a family never `Prop`, the major of a fitting recursor spine is no point. -/
theorem genExtra_S (hS : ∀ ψ, (Gm ψ).Split) {env : Env} {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} {rl : RecRule} (hc : c < K) (hsp : GenSpine M' Gm φ cv mI rP c)
    (hnz : GenNZ env M' Gm φ cv mI rP rl c) {us : List Level}
    (hus : us.length = cv.levelParams.length) {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name}
    (hfj : env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT))
    (hnzj : FamNZ env M' φ cvj (cmpLevels rl cnP cv cvj rP us)) :
    ∀ (xs : List V) (a : V), xs.length = mI →
      FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [a]) → a ≠ pt := by
  intro xs a hxl hfit
  obtain ⟨-, -, ht, ha⟩ := genMajor_of_split hS hc hsp hus hfit
  exact genExtra_S_core (Gm _).ok hc ht ha (hnz us hus cvj cnP cnF iT hfj hnzj xs a hxl hfit)

/-- **The K witness** (`RecRuleKWit`): at a K-target every fitting recursor spine's major is the
rule's constructor at a fitting constructor spine with no fields, all the ι law's premises
holding. -/
@[expose] def GenKWit (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (xs : List V) (a : V), xs.length = mI →
    FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us)) (xs ++ [a]) →
    ∃ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name) (usj : List Level) (ys : List V),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) ∧
      ys.length = cnP + RecRule.nfields rl ∧ ys.drop cnP = [] ∧
      usj.length = cvj.levelParams.length ∧
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) ∧
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys ∧
      (ctorApp M φ rl usj ys = pt →
        IotaIndexPin M φ (cvj.type.instantiateLevelParams cvj.levelParams usj) ys.length ys
          cnP mI rP xs) ∧
      FitsS (teleS M φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys ∧
      ParamsAgree M φ cv us rl usj xs ys cnP mI rP ∧
      ctorApp M φ rl usj ys = a

/-- **The K law** from the fired ι law at the witness spine. -/
theorem genExtra_K {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} (hι : GenIotaLaw env M φ n cv mI rP rl)
    (hw : GenKWit env M φ cv mI rP rl) (us : List Level)
    (hus : us.length = cv.levelParams.length) :
    ∀ (xs : List V) (a : V), xs.length = mI →
      FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us)) (xs ++ [a]) →
      appList (M n (lv φ us)) (xs ++ [a]) =
          appList (evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
            (xs.take rP) ∧
        SpineOk (evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
          (xs.take rP) := by
  intro xs a hxl hfit
  obtain ⟨cvj, cnP, cnF, iT, usj, ys, hfj, hyl, hyd, husj, hsub, hsp, hpin, hfitj, hpa, rfl⟩ :=
    hw us hus xs _ hxl hfit
  have h := (hι us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp
    (fun h => (hpin h).cond) hfit hfitj hpa).2
  rw [hyd, List.append_nil] at h
  exact h

/-- **The rule's constructor is its class's `j`-th** (model-free at the class's datum, which
reads no level assignment): stored at the datum's parameter count and the constructor's field
count. -/
@[expose] def GenCtorId (env : Env) (Gm : (Name → Nat) → GenFam V Mc K nT) (rl : RecRule)
    (c : Nat) : Prop :=
  ∀ ψ : Name → Nat, ∃ j, j < (Gm ψ).C.nCt c ∧
    RecRule.ctor rl = ((Gm ψ).C.D c).ctorName ((Gm ψ).C.m c) j ∧
    (∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) → RecRule.nfields rl = cnF) ∧
    LfpCaps env ((Gm ψ).C.D c) ∧ (Gm ψ).C.m c < ((Gm ψ).C.D c).k

end Core

end ConLeche.Model
