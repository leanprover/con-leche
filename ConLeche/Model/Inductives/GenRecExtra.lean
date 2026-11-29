module

public import ConLeche.Model.Inductives.GenRecRules

public section

/-!
# The ι case split's facts at the generated recursors, on values (task NOTERM, L5 Gen bulk)

`RecRuleExtraS` (`Model/Env/LawsS.lean`) at a new rule — the last-but-one conjunct of
`GenRowsS.rules` (`GenRecFinal.lean`).  The old file (task #342 L10) read the K witness, the
arity and the clauses (S)/(T)/(P)/(U) through the Term readings of the recursor's and the
constructor's types; here every clause is about the CLASS the major lies in, read off the family
(`GenFamS`) the recursor's leaf is:

* `GenSpineS` — the recursor's spines are the family's: its value telescope and body at every
  use are the family's (`genTypeRows`), its prefix the family's;
* `genMajor_of_split` — at a fitting recursor spine the major lies in its class's carrier at
  the index tuple, the class live, the indices fitting (the family's `Split` + `split_of_former`);
* `genExtra_S` — (S): a class of nonzero width has no point in its carrier (`carrier_case`,
  `injNePt`);
* `genIotaS_of_rows` — the fired ι law (`GenIotaS`) from the rule's rows (`GenRuleRowsS`);
* `genExtra_K` — the K law from the fired ι law at a witness spine (`GenKWitS`, the old
  `RecRuleKWit`);
* `genRecRuleExtraS` — `RecRuleExtraS` from the family, the ι law, the constructor's arity
  (`LfpCapsS`'s constructor shape at the class's datum, `GenCtorIdS`), and the named class rows
  (`GenNZS` for (S), `GenExtraTS`/`GenExtraPS`/`GenExtraUS` for (T)/(P)/(U)).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Core

variable {Mc M' : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFamS V Mc K nT}

/-- **The recursor's spines are the family's** at every use `us`: the recursor's value
telescope (at `M'`, the use's levels) fits exactly where the family's telescope `T c` does, its
body there is the family's body, and its rule prefix and major position are the family's. -/
@[expose] def GenSpineS (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFamS V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (c : Nat) : Prop :=
  mI = nT c ∧ ∀ us : List Level, us.length = cv.levelParams.length →
    rP = (Gm (Level.assign cv.levelParams (lv φ us))).rP ∧
    (∀ as, FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us)) as ↔
      FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).T c) as) ∧
    ∀ as, FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).T c) as →
      bodyS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us) as =
        (Gm (Level.assign cv.levelParams (lv φ us))).B c as

/-- **The major of a fitting recursor spine** lies in its class's carrier at the index tuple of
the spine's indices, the class live at the prefix and the indices fitting its index telescope
(the family's `Split` and `TgtClsS.split_of_former`). -/
theorem genMajor_of_split (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c) {us : List Level}
    (hus : us.length = cv.levelParams.length) {xs : List V} {a : V}
    (hfit : FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
      (xs ++ [a])) :
    let G := Gm (Level.assign cv.levelParams (lv φ us))
    G.C.Live (xs.take rP) c ∧ FitsS (G.C.ids (xs.take rP) c) (xs.drop rP) ∧
      G.C.tupOf c (xs.drop rP) ∈ˢ G.C.Is (xs.take rP) c ∧
      a ∈ˢ app (G.C.Cr (xs.take rP) c) (G.C.tupOf c (xs.drop rP)) := by
  intro G
  obtain ⟨hrP, hT, -⟩ := hsp.2 us hus
  obtain ⟨-, hl, his, hx⟩ := hS _ c hc xs a ((hT _).mp hfit)
  rw [← hrP] at hl his hx
  obtain ⟨h1, h2⟩ := TgtClsS.split_of_former G.ok hc hl his hx
  exact ⟨hl, his, h1, h2⟩

/-- **(S) at the class**: a class of nonzero width has no point in its carrier. -/
theorem genExtra_S_core {C : TgtClsS V} (hC : C.Ok Mc K) {c : Nat} (hc : c < K) {xs : List V}
    {t a : V} (ht : t ∈ˢ C.Is xs c) (ha : a ∈ˢ app (C.Cr xs c) t)
    (hw : (C.D c).w (C.ψ c) ≠ 0) : a ≠ pt := by
  obtain ⟨j, fs, -, rfl⟩ := (hC.cl c hc).carrier_case (TgtClsS.live_of_mem_Is ht).2
    (hC.lt_N hc) (TgtClsS.idx_of_mem_Is ht) ha
  exact (hC.cl c hc).injNePt _ hw _ _ _

/-- **The class's width is nonzero** at a fitting recursor spine wherever the rule's
constructor's family is never `Prop` at the comparand levels (`FamNZS`): the class row (S)
reads.  Stated at the fit: off every fit a tower reads no universe (`TowerEndsPt` holds
vacuously over an empty parameter telescope). -/
@[expose] def GenNZS (env : Env) (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFamS V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    FamNZS env M' φ cvj (cmpLevels rl cnP cv cvj rP us) →
    ∀ (xs : List V) (a : V), xs.length = mI →
      FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [a]) →
    ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) ≠ 0

/-- **(S)**: at a family never `Prop`, the major of a fitting recursor spine is no point. -/
theorem genExtra_S (hS : ∀ ψ, (Gm ψ).Split) {env : Env} {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} {rl : RecRule} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c)
    (hnz : GenNZS env M' Gm φ cv mI rP rl c) {us : List Level}
    (hus : us.length = cv.levelParams.length) {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name}
    (hfj : env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT))
    (hnzj : FamNZS env M' φ cvj (cmpLevels rl cnP cv cvj rP us)) :
    ∀ (xs : List V) (a : V), xs.length = mI →
      FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [a]) → a ≠ pt := by
  intro xs a hxl hfit
  obtain ⟨-, -, ht, ha⟩ := genMajor_of_split hS hc hsp hus hfit
  exact genExtra_S_core (Gm _).ok hc ht ha (hnz us hus cvj cnP cnF iT hfj hnzj xs a hxl hfit)

/-- **The K witness** (`RecRuleKWit`): at a K-target every fitting recursor spine's major is the
rule's constructor at a fitting constructor spine with no fields, all the ι law's premises
holding. -/
@[expose] def GenKWitS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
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
        IotaIndexPinS M φ (cvj.type.instantiateLevelParams cvj.levelParams usj) ys.length ys
          cnP mI rP xs) ∧
      FitsS (teleS M φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys ∧
      ParamsAgreeS M φ cv us rl usj xs ys cnP mI rP ∧
      ctorApp M φ rl usj ys = a

/-- **The fired ι law** (`RecRuleLawS`'s third conjunct), as `genRuleIota_of` gives it. -/
@[expose] def GenIotaS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (n : Name)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  RuleSpineS env M φ cv mI rP rl fun us usj xs ys cnP =>
    ParamsAgreeS M φ cv us rl usj xs ys cnP mI rP →
    appList (M n (lv φ us)) (xs ++ [ctorApp M φ rl usj ys]) =
        appList (evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
          (xs.take rP ++ ys.drop cnP) ∧
      SpineOk (evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
        (xs.take rP ++ ys.drop cnP)

/-- **The fired ι law from the rule's rows** (`genRuleIota_of`). -/
theorem genIotaS_of_rows {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {hS : ∀ ψ, (Gm ψ).Split} {c : Nat}
    (hc : c < K) (hrP : rP ≤ mI) (h : GenRuleRowsS env M Mc φ n cv mI rP rl Gm hS c) :
    GenIotaS env M φ n cv mI rP rl := by
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj
  exact genRuleIota_of hc hrP h us hus cvj cnP cnF iT hfj usj xs ys
    hxl hyl husj hsub hsp hpin hfit hfitj

/-- **The K law** from the fired ι law at the witness spine. -/
theorem genExtra_K {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} (hι : GenIotaS env M φ n cv mI rP rl)
    (hw : GenKWitS env M φ cv mI rP rl) (us : List Level)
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
  have h := hι us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj hpa
  rw [hyd, List.append_nil] at h
  exact h

/-- **The rule's constructor is its class's `j`-th** (model-free at the class's datum, which
reads no level assignment): stored at the datum's parameter count and the constructor's field
count. -/
@[expose] def GenCtorIdS (env : Env) (Gm : (Name → Nat) → GenFamS V Mc K nT) (rl : RecRule)
    (c : Nat) : Prop :=
  ∀ ψ : Name → Nat, ∃ j, j < (Gm ψ).C.nCt c ∧
    RecRule.ctor rl = ((Gm ψ).C.D c).ctorName ((Gm ψ).C.m c) j ∧
    (∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) → RecRule.nfields rl = cnF) ∧
    LfpCapsS env ((Gm ψ).C.D c) ∧ (Gm ψ).C.m c < ((Gm ψ).C.D c).k

/-- **The constructor's arity**: its stored type shows the datum's parameters and its fields
(`LfpCapsS`'s constructor shape). -/
theorem genExtra_arity {env : Env} {rl : RecRule} {c : Nat} (hid : GenCtorIdS env Gm rl c)
    {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name}
    (hfj : env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT)) :
    (cvj.type.stripPis (cnP + RecRule.nfields rl)).isSome = true := by
  obtain ⟨j, hj, hname, hnf, hcaps, hm⟩ := hid (fun _ => 0)
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hstrip⟩ := hcaps.2 _ hm j hj
  rw [← hname, hfj] at hf'
  obtain ⟨rfl, rfl, rfl, -⟩ : cvj = cv' ∧ cnP = nPc ∧ cnF = nF ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  rw [hnf _ _ _ _ hfj, hstrip]; rfl

/-- **(T) at the class**: at a family never `Prop`, a constructor application landing in the
recursor's major domain, no point, is the constructor at the comparand levels and the class's
parameters (`carrier_case` + `mkInj` at the class's parameters, the decoding's inverse). -/
@[expose] def GenExtraTS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    FamNZS env M φ cvj (cmpLevels rl cnP cv cvj rP us) →
    ∀ usj : List Level, usj.length = cvj.levelParams.length →
    ∀ (xs ys : List V), xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys →
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      ctorApp M φ rl usj ys ≠ pt →
      ∃ (usj' : List Level) (ys' : List V),
        usj'.length = cvj.levelParams.length ∧
        Level.substFn φ cvj.levelParams usj' =
          Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) ∧
        ys'.length = ys.length ∧ ys'.drop cnP = ys.drop cnP ∧
        FitsS (teleS M φ ys'.length (cvj.type.instantiateLevelParams cvj.levelParams usj')) ys' ∧
        SpineOk (M (RecRule.ctor rl) (lv φ usj')) ys' ∧
        ctorApp M φ rl usj' ys' = ctorApp M φ rl usj ys

/-- **(P) at the class**: where the major's domain holds the point (a `Prop` class) every
fitting constructor application is the point (`mkZero`, the constructor's type a truth value). -/
@[expose] def GenExtraPS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
    ∀ (xs : List V) (a : V), xs.length = mI →
      FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us)) (xs ++ [a]) →
      a = pt →
    ∀ ys : List V,
      FitsS (teleS M φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys →
      ys.length = cnP + RecRule.nfields rl →
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys → ctorApp M φ rl usj ys = pt

/-- **(U) at the class**: at a point constructor application the conditional comparisons of
the parameters and the index pin are equations (both sides fit one telescope of types:
`FitsS.eq_of_cond`). -/
@[expose] def GenExtraUS (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
    ∀ (xs ys : List V), xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys →
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (RecRule.fire rl = .plain → ctorApp M φ rl usj ys = pt →
        ∀ i, i < cnP → i < mI →
          ys.getD i empty ≠ pt → xs.getD i empty ≠ pt → ys.getD i empty = xs.getD i empty) →
      (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ctorApp M φ rl usj ys = pt →
        ∀ i, i < cnP →
          ys.getD i empty ≠ pt → pinVal M φ cv us pins i (xs.take rP) ≠ pt →
          ys.getD i empty = pinVal M φ cv us pins i (xs.take rP)) →
      (ctorApp M φ rl usj ys = pt →
        IotaIndexPinCS M φ (cvj.type.instantiateLevelParams cvj.levelParams usj) ys.length ys
          cnP mI rP xs) →
      ctorApp M φ rl usj ys = pt →
        IotaIndexPinS M φ (cvj.type.instantiateLevelParams cvj.levelParams usj) ys.length ys
          cnP mI rP xs

/-- **`RecRuleExtraS` at a new rule**: the K law from the ι law at its witness (`genExtra_K`),
the constructor's arity at the class's datum (`genExtra_arity`), (S) from the family's split at
a class of nonzero width (`genExtra_S`), and the class rows (T), (P), (U). -/
theorem genRecRuleExtraS (hS : ∀ ψ, (Gm ψ).Split) {env : Env} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP c : Nat} {isK : Bool} {rl : RecRule} (hc : c < K)
    (hsp : GenSpineS M' Gm φ cv mI rP c) (hι : GenIotaS env M' φ n cv mI rP rl)
    (hK : isK = true → RecRule.nfields rl = 0 ∧ GenKWitS env M' φ cv mI rP rl)
    (hid : GenCtorIdS env Gm rl c) (hnz : GenNZS env M' Gm φ cv mI rP rl c)
    (hT : GenExtraTS env M' φ cv mI rP rl) (hP : GenExtraPS env M' φ cv mI rP rl)
    (hU : GenExtraUS env M' φ cv mI rP rl) :
    RecRuleExtraS env M' φ n cv mI rP isK rl := by
  intro us hus
  refine ⟨fun hk => ⟨(hK hk).1, genExtra_K hι (hK hk).2 us hus⟩, ?_⟩
  intro cvj cnP cnF iT hfj
  refine ⟨genExtra_arity hid hfj, fun _ => ⟨fun hnzj => genExtra_S hS hc hsp hnz hus hfj hnzj,
    fun hnzj => hT us hus cvj cnP cnF iT hfj hnzj, fun usj husj hsub => ⟨?_, ?_⟩⟩⟩
  · exact hP us hus cvj cnP cnF iT hfj usj husj hsub
  · exact hU us hus cvj cnP cnF iT hfj usj husj hsub

end Core

end ConLeche.Model
