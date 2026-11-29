module

import ConLeche.Model.IotaReadSem
public import ConLeche.Model.Install
public import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.InstLevels
import ConLeche.Model.RulesS.IotaSound

public section

/-!
# From an environment model to a model of the input (task #617; task NOTERM, L6b)

The proofs' invariant carries an environment model `m : EnvModelS V env` of the environment the
checker builds; `IsModel V model R` (`ConLeche/IsModel.lean`) is the public notion, over the input.
The model `m.M` is already positional and the evaluation is the public `Expr.eval`, so the bridge
reads the clauses off the model's laws:

* a constant's membership is its type law (`const_ty`), a definition's value its value law
  (`defn`), at the record's own level parameters (`RecordsStored`, the checker stores every record
  as it says);
* a recursor rule holds because its ι equation read off the recursor's type (`iotaEqOf`) is the
  stored one read through its constructor (`iotaEq`) up to the fields' domains (`ruleReadsB`, the
  checker's rule; `fits_rule_transfer`), where at every fit the two sides are one member of a type
  (`Model.ruleEq_sides`) and `Eq` reads as equality (`EqReads`): stored, by its law; not stored,
  by the base valuation off the stored names (`OffBase`, `Model/Install.lean`).

`isModel_of_envModelS_eqReads`: at a model reading `Eq` as equality, the input's records have a
model; `isModel_of_envModelS`: so at a model valued as the base off the stored names
(`EnvModelS.normalize` makes one).
-/

namespace ConLeche

open SetTheory ConLeche.SetModel ConLeche.Sem ConLeche.Model
open ConLeche.SetTheory.Tower (FitsS)

universe w

variable {V : Type w} [SetTheory V]

/-- **`Eq` reads as equality** in `model`: at a type of a universe and two of its members, the
triple application of `Eq`'s value at that universe is the truth value of their equality. -/
@[expose] def EqReads (model : Name → List Nat → V) : Prop :=
  ∀ (k : Nat) (T L R : V), T ∈ˢ (univ k : V) → L ∈ˢ T → R ∈ˢ T →
    app (app (app (model eqName [k]) T) L) R = eqv L R

/-- **An environment model valued as the base off the stored names reads `Eq` as equality**: a
stored `Eq` by its law (`EqLawS`), an unstored one by the base valuation (`eqRel`). -/
theorem eqReads_of_offBase {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M) :
    EqReads m.M := by
  intro k T L R hT hL hR
  cases hfe : env.find? eqName with
  | none =>
    rw [hoff eqName hfe]
    exact baseM_eq_app hT hL hR
  | some ci =>
    obtain ⟨hcopy, -, -⟩ := m.laws.basis_pinned eqName ci hfe (by decide)
    have hl : ci.toConstantVal.levelParams.length = 1 := by rw [hcopy.2.2]; decide
    obtain ⟨p, hp⟩ : ∃ p, ci.toConstantVal.levelParams = [p] := by
      match h : ci.toConstantVal.levelParams, hl with
      | [p], _ => exact ⟨p, rfl⟩
    exact (m.laws.eq_law ci p hfe hp k T L R hT hL hR).1

/-- **A fit of the statement's ι telescope is a fit of the proofs'** (the checker's rule): the
prefix is shared; the fields' domains are the constructor's up to equivalent levels, or up to
consumed annotations, whose meaning — the identity on a type — is read in the constructor's own
telescope (graded by its type law), which a plain rule's parameters fit through the recursor's
parameter domains (`paramsAnnEq`). -/
theorem fits_rule_transfer {env : Env} (m : EnvModelS V env)
    {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP nF0 : Nat}
    {T0 : Name} (hfj : env.find? rl.ctor = some (.ctorInfo cvj cnP nF0 T0))
    {pre : List Expr} {rest : Expr} (hpre : cv.type.stripPis rP = some (pre, rest))
    {p' p : IotaParts} (hp : iotaPartsAt cvj cnP mI rP rl = some p)
    (hfd : listRel Expr.lvlEq p'.fieldDoms p.fieldDoms = true ∨
      (rl.fire = .plain ∧ paramsAnnEq env.find? cvj cnP cv rl = true ∧
        listRel (annEq env.find?) p'.fieldDoms p.fieldDoms = true))
    {B : Expr} {φ : LevelParam → Nat} {vs : List V}
    (hvf : FitsS (evalTele m.M φ σ₀ (pre ++ p'.fieldDoms).length ρ₀
      ((pre ++ p'.fieldDoms).foldr .forallE B)) vs) :
    FitsS (evalTele m.M φ σ₀ (pre ++ p.fieldDoms).length ρ₀
      ((pre ++ p.fieldDoms).foldr .forallE B)) vs := by
  obtain ⟨hpreEq, hprel⟩ := stripPis_eq_foldr rP hpre
  have hvl := FitsS.length_eq hvf
  obtain ⟨xs, fs, rfl, hxl⟩ : ∃ xs fs : List V, vs = xs ++ fs ∧ xs.length = pre.length :=
    ⟨vs.take pre.length, vs.drop pre.length, (List.take_append_drop _ _).symm,
      by simp at hvl ⊢; omega⟩
  obtain ⟨hx, hfs⟩ := (fitsS_foldr_append pre _ B ρ₀ xs fs hxl).mp hvf
  refine (fitsS_foldr_append pre _ B ρ₀ xs fs hxl).mpr ⟨?_, ?_⟩
  · rw [evalTele_foldr_body pre _ (p'.fieldDoms.foldr .forallE B)]; exact hx
  rcases hfd with hfd | ⟨hplain, hpar, hfd⟩
  · exact fitsS_lvlEq _ _ _ _ hfd hfs
  -- the annotated case: the constructor's telescope, graded, at the parameters' values
  obtain ⟨pd, ctorBody, concl, hcb, hfdS, hplen, -, -⟩ := iotaPartsAt_inv hp
  obtain ⟨rd, r, pd', c, hrd, hpd', hpar'⟩ := paramsAnnEq_inv hpar
  rw [hcb] at hpd'
  cases hpd'
  have hps : rl.iotaParams rP cnP = (List.range (min cnP rP)).map fun i => .bvar (rP - 1 - i) := by
    unfold RecRule.iotaParams; rw [hplain]
  have hcr : cnP ≤ rP := by
    have := hplen; rw [hps, List.length_map, List.length_range] at this; omega
  have hlv : rl.ctorLevels cvj.levelParams = cvj.levelParams.map .param := by
    unfold RecRule.ctorLevels; rw [hplain]
  rw [hlv, Expr.instantiateLevelParams_self] at hcb
  obtain ⟨hcbEq, hpdl⟩ := stripPis_eq_foldr cnP hcb
  obtain ⟨hrdEq, hrdl⟩ := stripPis_eq_foldr cnP hrd
  have hxl' : xs.length = rP := hxl.trans hprel
  -- the parameters' values fit the recursor's parameter domains, hence the constructor's
  have hxR : FitsS (evalTele m.M φ σ₀ rP ρ₀ cv.type) xs := by
    rw [evalTele_foldr_body pre _ rest, ← hpreEq] at hx
    exact fitsS_len hprel hx
  have hxT := RulesS.fitsS_evalTele_take cnP rP ρ₀ hcr hxR
  rw [hrdEq] at hxT
  obtain ⟨hwdC, -⟩ := m.const_at hfj (us := cvj.levelParams.map .param) (by simp [ConstantInfo.toConstantVal]) φ σ₀ ρ₀
  simp only [ConstantInfo.toConstantVal, Expr.instantiateLevelParams_self] at hwdC
  rw [hcbEq] at hwdC
  have hPf := fitsS_annEq m rd pd r ctorBody ctorBody hpar' hwdC.1 (fitsS_len hrdl.symm hxT)
  have hwdB := WD_foldr_fit pd hwdC.1 hPf
  -- the fields' domains are graded past them, and so, instantiated, are the rule's
  have hlbC : cvj.type.looseBVarsBounded 0 = true :=
    (m.wf.consts _ (ConLeche.Env.find?_mem hfj)).2.2.2.1
  have hcbB : ctorBody.looseBVarsBounded cnP = true := by
    have := looseBVarsBounded_foldr_body pd (hcbEq ▸ hlbC); simpa [hpdl] using this
  obtain ⟨hfdEq, -⟩ := stripPis_eq_foldr _ hfdS
  have hag : ∀ j, j < cnP → ilV m.M φ σ₀ (rl.iotaParams rP cnP).reverse 0 (pushList xs ρ₀) j =
      pushList (xs.take cnP) ρ₀ j := by
    intro j hj
    have e1 : pushList (xs.take cnP) ρ₀ j = xs[cnP - 1 - j]'(by omega) := by
      have := pushList_rev (xs.take cnP) ρ₀ (n := cnP) (by simp; omega) (cnP - 1 - j) (by omega)
      rw [show cnP - 1 - (cnP - 1 - j) = j by omega] at this
      rw [this, List.getElem_take]
    rw [e1]
    simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero, List.length_reverse,
      hplen, hj, ↓reduceDIte, List.getElem_reverse]
    simp only [hps, List.getElem_map, List.getElem_range, eval_bvar, Nat.min_eq_left hcr]
    exact pushList_rev xs ρ₀ hxl' (cnP - 1 - j) (by omega)
  have hwdF : WellDenoted m.M φ σ₀ (pushList xs ρ₀) (p.fieldDoms.foldr .forallE concl) := by
    rw [← hfdEq, WD_instantiateLift _ _ _ _ (fun v hv => by
      rw [List.mem_reverse, hps] at hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      simp)]
    exact (WD_congr_ρ hcbB hag).mpr hwdB
  exact fitsS_annEq m _ _ B B concl hfd hwdF hfs

/-- Two `∀`-telescopes over an application are equal only binder by binder, function and
argument alike. -/
theorem foldr_forallE_app_inj : ∀ {ds ds' : List Expr} {f a f' a' : Expr},
    ds.foldr Expr.forallE (Expr.app f a) = ds'.foldr Expr.forallE (Expr.app f' a') →
    ds = ds' ∧ f = f' ∧ a = a'
  | [], [], _, _, _, _, h => by
    simp only [List.foldr_nil, Expr.app.injEq] at h
    exact ⟨rfl, h⟩
  | d :: ds, d' :: ds', _, _, _, _, h => by
    simp only [List.foldr_cons, Expr.forallE.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := foldr_forallE_app_inj h2
    exact ⟨by rw [h1, h3], h4⟩
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    simp at h

/-- **A rule that reads holds**: its ι equation read off the recursor's type is the stored one
up to the fields' domains, whose fits are the stored one's (`fits_rule_transfer`), where the two
sides are one member of a type (`Model.ruleEq_sides`); `Eq` reads as equality. -/
theorem iotaEqOf_holdsE {env : Env} (m : EnvModelS V env) (heqR : EqReads m.M)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hf : env.find? cv.name = some (.recInfo cv mI rP isK rules))
    {i : Nat} {rl : RecRule} (hrl : rules[i]? = some rl)
    (hread : ruleReadsB env.find? cv mI rP i rl = true) {e' : Expr}
    (he' : iotaEqOf cv mI rP i rl = some e') (φ : LevelParam → Nat) :
    ∃ x, x ∈ˢ Expr.eval m.M φ σ₀ ρ₀ e' := by
  have hmem := Env.find?_mem hf
  have hrlm : rl ∈ rules := List.mem_of_getElem? hrl
  obtain ⟨p', cvj, cnP, nF0, T0, p, hp', hfj, hp, hidx, hus, hps, hfd⟩ := ruleReadsB_inv hread
  obtain ⟨pre, doms, body, u, p'', hfr, hp'', rfl⟩ := iotaEqOf_inv he'
  rw [hp'] at hp''
  cases hp''
  have heAt := iotaEqAt_of (cvj := cvj) (cnP := cnP) hfr hp
  obtain ⟨ty, lhs, rhs, he'B, heB⟩ := iotaEqMk_sides cv rP (mI - rP) pre body u rl hidx hus hps
  rw [heB] at heAt
  -- the stored equation
  have hin : (pre ++ p.fieldDoms).foldr .forallE
      (.app (.app (.app (.const eqName [u]) ty) lhs) rhs) ∈ ruleEqs env := by
    unfold ruleEqs
    refine List.mem_flatMap.mpr ⟨_, hmem, ?_⟩
    rw [show env.find? (ConstantInfo.recInfo cv mI rP isK rules).name =
      some (.recInfo cv mI rP isK rules) from hf]
    refine List.mem_filterMap.mpr ⟨rl, hrlm, ?_⟩
    unfold iotaEq
    rw [hfj]
    exact heAt
  obtain ⟨ds', u', ty', lhs', rhs', he1, H⟩ := ruleEq_sides m hin
  unfold eqApp at he1
  obtain ⟨rfl, h1, rfl⟩ := foldr_forallE_app_inj he1
  injection h1 with h2 h3
  subst h3
  injection h2 with h4 h5
  subst h5
  injection h4 with h6 h7
  injection h7 with h8
  subst h8
  obtain ⟨rest, hpre, -⟩ : ∃ rest, cv.type.stripPis rP = some (pre, rest) ∧ True := by
    unfold iotaFrame at hfr
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hfr
    obtain ⟨⟨pre0, rest⟩, h, _, _, _, _, he⟩ := hfr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨rest, h, trivial⟩
  rw [he'B]
  -- the telescope reads as a true proposition
  refine ⟨pt, pt_mem_eval_foldr _ fun vs hvf => ?_⟩
  obtain ⟨hTu, hLT, hRL⟩ := H φ vs (fits_rule_transfer m hfj hpre hp hfd hvf)
  have hbody : Expr.eval m.M φ σ₀ (pushList vs ρ₀)
      (.app (.app (.app (.const eqName [u]) ty) lhs) rhs) =
      eqv (Expr.eval m.M φ σ₀ (pushList vs ρ₀) lhs) (Expr.eval m.M φ σ₀ (pushList vs ρ₀) rhs) := by
    simp only [eval_app, eval_const, List.map_cons, List.map_nil]
    exact heqR _ _ _ _ hTu hLT (hRL ▸ hLT)
  rw [hbody, hRL]
  exact ⟨IsTy_eqv _ _, pt_mem_eqv_self _⟩

/-- `iotaEqOf_holdsE` at a model valued as the base off the stored names. -/
theorem iotaEqOf_holds {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hf : env.find? cv.name = some (.recInfo cv mI rP isK rules))
    {i : Nat} {rl : RecRule} (hrl : rules[i]? = some rl)
    (hread : ruleReadsB env.find? cv mI rP i rl = true) {e' : Expr}
    (he' : iotaEqOf cv mI rP i rl = some e') (φ : LevelParam → Nat) :
    ∃ x, x ∈ˢ Expr.eval m.M φ σ₀ ρ₀ e' :=
  iotaEqOf_holdsE m (eqReads_of_offBase m hoff) hf hrl hread he' φ

/-- **A quotient eliminator's rule reads**: a stored quotient constant is its pin at its own
names (`basis_pinned`), and so is the stored `Quot.mk`; the pins' rules read
(`quotLift_reads`, `quotInd_reads`). -/
theorem quot_reads {env : Env} (m : EnvModelS V env)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hf : env.find? cv.name = some (.recInfo cv mI rP isK rules)) {k : QuotKind}
    {cvq : ConstantVal} (hq : ConstantInfo.recInfo cv mI rP isK rules = quotAt k cvq)
    {i : Nat} {rl : RecRule} (hrl : rules[i]? = some rl) :
    ruleReadsB env.find? cv mI rP i rl = true := by
  have hrlm := List.mem_of_getElem? hrl
  -- the stored `Quot.mk` is its pin at one name
  have hmk : rl.ctor = quotMkName → ∃ c, env.find? quotMkName = some (quotMkA.atLps [c]) := by
    intro hcn
    obtain ⟨cvj, cnP, cnF, T, hc⟩ := m.laws.rec_ctors _ cv mI rP isK rules hf rl hrlm
    rw [hcn] at hc
    obtain ⟨⟨hcopy, -, hlen⟩, -, -⟩ := m.laws.basis_pinned _ _ hc (by decide)
    have hp : pinnedInfo quotMkName = quotMkA := by decide
    rw [hp] at hcopy hlen
    match hl : (ConstantInfo.ctorInfo cvj cnP cnF T).toConstantVal.levelParams, hlen with
    | [c], _ => exact ⟨c, by rw [hc, hcopy, hl]⟩
  -- the stored eliminator is its pin at its own names
  have hpin : ∀ (n : Name) (pin : ConstantInfo), cv.name = n → pinnedInfo n = pin →
      reservedBasisNames.contains n = true →
      cv.levelParams.length = pin.toConstantVal.levelParams.length := by
    intro n pin hn hp hr
    rw [← hn] at hr
    obtain ⟨⟨-, -, hlen⟩, -, -⟩ := m.laws.basis_pinned _ _ hf hr
    rw [hn, hp] at hlen
    exact hlen
  cases k with
  | type | ctor | sound =>
    simp [quotAt, quotPin, BasisKind.decls, quotBasis, QuotKind.slot, quotA, quotMkA, quotSoundA,
      ConstantInfo.atLps] at hq
  | lift =>
    have hq' : ConstantInfo.recInfo cv mI rP isK rules = quotLiftA.atLps cvq.levelParams := hq
    have hcv : cv.name = quotLiftName ∧ cv.levelParams = cvq.levelParams := by
      simp only [quotLiftA, ConstantInfo.atLps, ConstantInfo.recInfo.injEq,
        ConstantVal.atLps] at hq'
      exact ⟨by rw [hq'.1], by rw [hq'.1]⟩
    have hlen := hpin _ quotLiftA hcv.1 (by decide) (by decide)
    rw [hcv.2] at hlen
    match hl : cvq.levelParams, hlen with
    | [a, b], _ =>
      rw [hl] at hq'
      obtain ⟨c, hcm⟩ := hmk (by
        simp only [quotLiftA, ConstantInfo.atLps, ConstantInfo.recInfo.injEq] at hq'
        rw [hq'.2.2.2.2] at hrl
        match i, hrl with
        | 0, hrl => simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero,
            Option.some.injEq] at hrl; rw [← hrl]; rfl)
      have hr := quotLift_reads a b c hcm
      rw [← hq'] at hr
      match rules, hr, i, hrl with
      | [r], hr, 0, hrl =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hrl
        subst hrl
        exact hr
  | ind =>
    have hq' : ConstantInfo.recInfo cv mI rP isK rules = quotIndA.atLps cvq.levelParams := hq
    have hcv : cv.name = quotIndName ∧ cv.levelParams = cvq.levelParams := by
      simp only [quotIndA, ConstantInfo.atLps, ConstantInfo.recInfo.injEq,
        ConstantVal.atLps] at hq'
      exact ⟨by rw [hq'.1], by rw [hq'.1]⟩
    have hlen := hpin _ quotIndA hcv.1 (by decide) (by decide)
    rw [hcv.2] at hlen
    match hl : cvq.levelParams, hlen with
    | [a], _ =>
      rw [hl] at hq'
      obtain ⟨c, hcm⟩ := hmk (by
        simp only [quotIndA, ConstantInfo.atLps, ConstantInfo.recInfo.injEq] at hq'
        rw [hq'.2.2.2.2] at hrl
        match i, hrl with
        | 0, hrl => simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero,
            Option.some.injEq] at hrl; rw [← hrl]; rfl)
      have hr := quotInd_reads a c hcm
      rw [← hq'] at hr
      match rules, hr, i, hrl with
      | [r], hr, 0, hrl =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hrl
        subst hrl
        exact hr

/-- **The bridge**: at an environment model reading `Eq` as equality, every stored record holds
(`RecordsStored`): the input has a model. -/
theorem isModel_of_envModelS_eqReads {R : ConstantInfo → Prop} {env : Env} (m : EnvModelS V env)
    (heqR : EqReads m.M) (hrec : RecordsStored R env) : IsModel V m.M R := by
  intro c hc vals hl
  obtain ⟨ci, hf, ⟨hcv, hdef, hrc, -⟩, hreads⟩ := hrec c hc
  refine ⟨?_, ?_⟩
  · have := (m.const_ty c.name ci hf vals (by rw [hcv]; exact hl)).2
    rw [hcv] at this
    exact this
  · cases c with
    | defnInfo cv value hint =>
      obtain rfl := hdef cv value hint rfl
      exact (m.defn _ cv value hint hf vals).1
    | recInfo cv mI rP isK rules =>
      obtain ⟨isK', rules', rfl, hrules⟩ := hrc cv mI rP isK rules rfl
      intro i rl hrl e' he'
      generalize Level.assign _ vals = φ
      -- the stored rule at the same position: the same up to its firing mode
      have hi := congrArg (·[i]?) hrules
      simp only [List.getElem?_map, hrl, Option.map_some] at hi
      obtain ⟨rl', hrl', hu⟩ : ∃ rl', rules'[i]? = some rl' ∧ rl'.unfired = rl.unfired := by
        cases h : rules'[i]? with
        | none => rw [h] at hi; exact nomatch hi
        | some rl' => rw [h] at hi; exact ⟨rl', rfl, Option.some.inj hi⟩
      have he'' : iotaEqOf cv mI rP i rl' = some e' := by
        rw [← iotaEqOf_unfired, show { rl' with fire := .plain } = rl'.unfired from rfl, hu]
        exact he'
      rcases hreads cv mI rP isK rules rfl with hR | ⟨k, cvq, hq⟩
      · exact iotaEqOf_holdsE m heqR hf hrl' (hR cv mI rP isK' rules' rfl i rl' hrl') he'' φ
      · exact iotaEqOf_holdsE m heqR hf hrl' (quot_reads m hf hq hrl') he'' φ
    | _ => trivial

/-- **The bridge**: at an environment model valued as the base off the stored names, every
stored record holds (`RecordsStored`): the input has a model. -/
theorem isModel_of_envModelS {R : ConstantInfo → Prop} {env : Env} (m : EnvModelS V env)
    (hoff : OffBase env m.M) (hrec : RecordsStored R env) : IsModel V m.M R :=
  isModel_of_envModelS_eqReads m (eqReads_of_offBase m hoff) hrec

/-- **The bridge**, at any environment model: re-valued off the stored names
(`EnvModelS.normalize`), it is a model of the input. -/
theorem isModel_of_envModelS' {R : ConstantInfo → Prop} {env : Env} (m : EnvModelS V env)
    (hrec : RecordsStored R env) : ∃ model, IsModel V model R :=
  ⟨_, isModel_of_envModelS m.normalize (EnvModelS.normalize_offBase m) hrec⟩

end ConLeche
