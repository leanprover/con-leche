module

public import ConLeche.Model.EqTowerS
public import ConLeche.Model.BasisLfpS
public import ConLeche.Semantics.Decl

public section

/-!
# The `Eq` block on values (task NOTERM, L4)

`Model/BasisEq.lean` on values.  The block conses `Eq`, `Eq.refl`, `Eq.rec` (`eqBasis`); each
cons is `EnvModelS.consS` at the grown model `MWith M n leaf`, the leaves being the sets of
`Model/EqTowerS.lean`.  Per cons:

* the type law (`ConstTyS`) is the stored type's evaluation (`Semantics/BasisTypesEqS.lean`)
  and the leaf's membership in the type space (`SetModel/BasisTypesEq.lean`);
* `eq_law` is bespoke at the `Eq` cons (`eqLawS_of_val`) and transported at the other two;
* `basis_pinned`'s head is the pin itself (the `Eq` family has no `pinnedValS` entry);
* `rec_rules` at `Eq.rec` is the old recursors' transport (carried in, L3's `RecRulesCons`)
  plus the new rule's law, `eqRecLawS`;
* `nat_ops`, `div_mod`, `tower_ok` and the recorded blocks' clauses at the extension are carried
  in (`ConsOthersS`, their transports are their owners'), and so is the block's own lfp record
  (the `Eq` datum, recorded after `Eq.refl`, `Model/BasisLfpS`).

The block ends in an `EnvModelS` at the installed environment (the coverage step is L6's).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule eqName eqReflName eqI
  eqReflA eqRecA ρ₀ σ₀ pinnedInfo)
open ConLeche.BasisDSL (uN vN u1N)
open ConLeche.Semantics (eqRecRule)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The carried-in laws -/

/-- **The old recursors' laws at an extension** (`RecRulesS` restricted to the prefix's
recursors; their transport along a fresh cons is L3's `RecRulesCons`). -/
@[expose] def RecRulesOldS (env env' : Env) (M' : Name → List Nat → V) : Prop :=
  ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), env.find? n = some (.recInfo cv mI rP isK rules) →
    ∀ rl ∈ rules, RecRuleLawS env' M' φ n cv mI rP isK rl

/-- **The extension's laws this block does not establish**, carried in. -/
structure ConsOthersS (env env' : Env) (M' : Name → List Nat → V) : Prop where
  nat_ops : NatOpsS env' M'
  div_mod : DivModS env' M'
  tower_ok : ∀ φ : Name → Nat, TowerOkS env' M' φ
  rec_old : RecRulesOldS env env' M'

/-- `rec_rules` at a cons that is no recursor: the old recursors' laws. -/
theorem recRulesS_cons_nonrec {c₀ : ConstantInfo} {M' : Name → List Nat → V}
    (hk : ∀ cv mI rP isK rules, c₀ ≠ .recInfo cv mI rP isK rules)
    (h : RecRulesOldS env (env.consC c₀) M') : RecRulesS (env.consC c₀) M' := by
  intro φ n cv mI rP isK rules hf rl hrl
  by_cases hn : c₀.name = n
  · subst hn
    rw [ConLeche.Env.find?_cons_self] at hf
    exact absurd (Option.some.inj hf) (hk _ _ _ _ _)
  · rw [find?_consC_ne hn] at hf
    exact h φ n cv mI rP isK rules hf rl hrl

/-- `rec_rules` at a recursor cons: the old recursors' laws and the new rules'. -/
theorem recRulesS_cons_rec {c₀ : ConstantInfo} {M' : Name → List Nat → V}
    {cv₀ : ConstantVal} {mI₀ rP₀ : Nat} {isK₀ : Bool} {rules₀ : List RecRule}
    (hk : c₀ = .recInfo cv₀ mI₀ rP₀ isK₀ rules₀)
    (h : RecRulesOldS env (env.consC c₀) M')
    (hnew : ∀ φ, ∀ rl ∈ rules₀, RecRuleLawS (env.consC c₀) M' φ c₀.name cv₀ mI₀ rP₀ isK₀ rl) :
    RecRulesS (env.consC c₀) M' := by
  intro φ n cv mI rP isK rules hf rl hrl
  by_cases hn : c₀.name = n
  · subst hn
    rw [ConLeche.Env.find?_cons_self] at hf
    have he := hk.symm.trans (Option.some.inj hf)
    injection he with h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    exact hnew φ rl hrl
  · rw [find?_consC_ne hn] at hf
    exact h φ n cv mI rP isK rules hf rl hrl

/-- `pinnedValS` has no entry for the `Eq` family. -/
theorem pinnedValS_eq_none (vals : List Nat) :
    (pinnedValS eqName vals : Option V) = none ∧ (pinnedValS eqReflName vals : Option V) = none ∧
      (pinnedValS (eqName.str "rec") vals : Option V) = none := by
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [pinnedValS]

/-- The levels `[l₁, l₂]` of a two-parameter constant, read at `[u_1, u]`. -/
theorem substFn_two (φ : Name → Nat) (l₁ l₂ : Level) :
    Level.substFn φ [u1N, uN] [l₁, l₂] u1N = Level.eval φ l₁ ∧
      Level.substFn φ [u1N, uN] [l₁, l₂] uN = Level.eval φ l₂ := by
  have hne : u1N ≠ uN := by decide
  simp [Level.substFn, hne]

/-! ## `Eq` -/

/-- The type law of `Eq`'s cons. -/
theorem constTyS_eq {M : Name → List Nat → V} (hv : ∀ u, M eqName [u] = eqValS V u) :
    ConstTyS M eqI := by
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hφ : Level.assign [uN] [u] uN = u := by simp [Level.assign]
    refine ⟨WD_eqA_type M _ σ₀ ρ₀, ?_⟩
    show M eqName [u] ∈ˢ eval M (Level.assign [uN] [u]) σ₀ ρ₀ ConLeche.eqA.toConstantVal.type
    rw [eval_eqA_type, hφ, hv]
    exact eqValS_mem V u

/-- **`Eq`'s cons.** -/
theorem extendEqS (m : EnvModelS V env) (hfresh : env.find? eqName = none)
    (hwf : EnvWF (env.consC eqI))
    (ho : ConsOthersS env (env.consC eqI) (MWith m.M eqName (eqLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC eqI) (MWith m.M eqName (eqLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC eqI), m'.M = MWith m.M eqName (eqLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (eqLeaf V) hfresh
  have hv : ∀ u, MWith m.M eqName (eqLeaf V) eqName [u] = eqValS V u := fun u => by
    rw [MWith_self]; rfl
  refine ⟨m.consS hwf hag (constTyS_eq hv)
    (DefnS.of_not_defn fun _ _ _ h => nomatch h) ⟨ConLeche.Verify.ProjOkT.cons m.laws.proj_ok m.wf hfresh,
      ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh (fun _ _ _ _ _ h => nomatch h),
      natHeadsS_cons_offNat m.laws.nat_heads hag (by decide) (by decide) (by decide),
      ho.nat_ops, ho.div_mod, eqLawS_of_val hv,
      recRulesS_cons_nonrec (fun _ _ _ _ _ h => nomatch h) ho.rec_old,
      reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h),
      ho.tower_ok,
      basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag fun _ =>
        ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ h => nomatch h), fun vals _ _ hp => by
          rw [show (pinnedValS eqI.name vals : Option V) = none from
            (pinnedValS_eq_none vals).1] at hp
          exact nomatch hp⟩⟩ hlfp, rfl, rfl⟩

/-! ## `Eq.refl` -/

theorem constTyS_eqRefl {M : Name → List Nat → V} (hE : ∀ u, EqAt M u)
    (hv : ∀ vals, M eqReflName vals = pt) : ConstTyS M eqReflA := by
  intro vals hl
  match vals, hl with
  | [u], _ =>
    have hφ : Level.assign [uN] [u] uN = u := by simp [Level.assign]
    have hE' : EqAt M (Level.assign [uN] [u] uN) := by rw [hφ]; exact hE u
    refine ⟨WD_eqReflA_type σ₀ ρ₀ hE', ?_⟩
    show M eqReflName [u] ∈ˢ eval M (Level.assign [uN] [u]) σ₀ ρ₀ eqReflA.toConstantVal.type
    rw [eval_eqReflA_type σ₀ ρ₀ hE', hv]
    exact pt_mem_eqReflTyV V _

/-- **`Eq.refl`'s cons**, over a prefix whose `Eq` is the block's. -/
theorem extendEqReflS (m : EnvModelS V env) (hfresh : env.find? eqReflName = none)
    (hEv : ∀ u, m.M eqName [u] = eqValS V u)
    (hwf : EnvWF (env.consC eqReflA))
    (ho : ConsOthersS env (env.consC eqReflA) (MWith m.M eqReflName (eqReflLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC eqReflA) (MWith m.M eqReflName (eqReflLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC eqReflA), m'.M = MWith m.M eqReflName (eqReflLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (eqReflLeaf V) hfresh
  have hEv' : ∀ u, MWith m.M eqReflName (eqReflLeaf V) eqName [u] = eqValS V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact hEv u
  refine ⟨m.consS hwf hag (constTyS_eqRefl (fun u => eqAt_of_val (hEv' u))
    (fun vals => by rw [MWith_self]; rfl))
    (DefnS.of_not_defn fun _ _ _ h => nomatch h) ⟨ConLeche.Verify.ProjOkT.cons m.laws.proj_ok m.wf hfresh,
      ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh (fun _ _ _ _ _ h => nomatch h),
      natHeadsS_cons_offNat m.laws.nat_heads hag (by decide) (by decide) (by decide),
      ho.nat_ops, ho.div_mod, eqLawS_cons_fresh m.laws.eq_law hag (by decide),
      recRulesS_cons_nonrec (fun _ _ _ _ _ h => nomatch h) ho.rec_old,
      reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h),
      ho.tower_ok,
      basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag fun _ =>
        ⟨⟨rfl, by decide, rfl⟩, (fun _ _ _ _ _ h => nomatch h), fun vals _ _ hp => by
          rw [show (pinnedValS eqReflA.name vals : Option V) = none from
            (pinnedValS_eq_none vals).2.1] at hp
          exact nomatch hp⟩⟩ hlfp, rfl, rfl⟩

/-! ## `Eq.rec` -/

/-- **`Eq.rec` fires at any major in the fit** to the minor premise, and so does the rule's
right-hand side at the rule prefix: the K-rule's whole content (`eqRecValS_app₆` against
`eqRecRhsS_app₄`; neither looks at the major). -/
theorem eqRec_fire {M : Name → List Nat → V} (hE : ∀ u, EqAt M u)
    (hR : ∀ vals, M eqReflName vals = pt) (hRec : ∀ vals, M eqRecA.name vals = eqRecLeaf V vals)
    (φ : Name → Nat) (l₁ l₂ : Level) (xs : List V) (a : V) (hxl : xs.length = 5)
    (hfit : FitsS (teleS M φ 6 (eqRecA.toConstantVal.type.instantiateLevelParams
      eqRecA.toConstantVal.levelParams [l₁, l₂])) (xs ++ [a])) :
    appList (M eqRecA.name (lv φ [l₁, l₂])) (xs ++ [a]) =
        appList (evalS M φ (eqRecRule.rhs.instantiateLevelParams
          eqRecA.toConstantVal.levelParams [l₁, l₂])) (xs.take 4) ∧
      SpineOk (evalS M φ (eqRecRule.rhs.instantiateLevelParams
        eqRecA.toConstantVal.levelParams [l₁, l₂])) (xs.take 4) := by
  obtain ⟨h1, h2⟩ := substFn_two φ l₁ l₂
  have hEψ := hE (Level.substFn φ [u1N, uN] [l₁, l₂] uN)
  have hRψ := hR [Level.substFn φ [u1N, uN] [l₁, l₂] uN]
  change FitsS (evalTele M φ σ₀ 6 ρ₀ _) _ at hfit
  rw [evalTele_instLevels] at hfit
  match xs, hxl with
  | [A, x, mot, r, b], _ =>
  obtain ⟨⟨fA, fx, fm, fr⟩, -, -⟩ := (fitsS_eqRec6 hEψ hRψ).mp hfit
  have hrhs : evalS M φ (eqRecRule.rhs.instantiateLevelParams eqRecA.toConstantVal.levelParams
      [l₁, l₂]) = eqRecRhsS V (Level.substFn φ [u1N, uN] [l₁, l₂] u1N)
        (Level.substFn φ [u1N, uN] [l₁, l₂] uN) := by
    rw [evalS, eval_instLevels]
    exact eval_eqRecRule_rhs σ₀ ρ₀ hEψ hRψ
  have hleaf : M eqRecA.name (lv φ [l₁, l₂]) = eqRecValS V
      (Level.substFn φ [u1N, uN] [l₁, l₂] u1N) (Level.substFn φ [u1N, uN] [l₁, l₂] uN) := by
    rw [hRec, h1, h2]; rfl
  rw [hrhs, hleaf]
  refine ⟨?_, eqRecRhsS_spineOk V fA fx fm fr⟩
  show app (app (app (app (app (app _ A) x) mot) r) b) a = app (app (app (app _ A) x) mot) r
  rw [eqRecRhsS_app₄ V fA fx fm fr]
  obtain ⟨-, fb, ft⟩ := (fitsS_eqRec6 hEψ hRψ).mp hfit
  exact eqRecValS_app₆ V fA fx fm fr fb ft

/-- `Eq.rec`'s rule's constructor, as stored. -/
theorem eqRec_ctor {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name}
    (hfR : env.find? eqReflName = some eqReflA)
    (hfj : env.find? (RecRule.ctor eqRecRule) = some (.ctorInfo cvj cnP cnF iT)) :
    cvj = eqReflA.toConstantVal ∧ cnP = 2 ∧ cnF = 0 := by
  rw [show RecRule.ctor eqRecRule = eqReflName from rfl, hfR] at hfj
  injection Option.some.inj hfj with a1 a2 a3 _
  exact ⟨a1.symm, a2.symm, a3.symm⟩

/-- **`Eq.rec`'s rule law on values** (`eqRecLaw`, `eqRecExtra`, `eqRecFit`): the rule is K, so
it fires at every major in the fit; the forward typing reads the pinned index off `Eq.refl`'s
type, which forces the index to be `a` and the major the point. -/
theorem eqRecLawS {M : Name → List Nat → V} (hE : ∀ u, EqAt M u)
    (hR : ∀ vals, M eqReflName vals = pt) (hRec : ∀ vals, M eqRecA.name vals = eqRecLeaf V vals)
    (hfR : env.find? eqReflName = some eqReflA) (φ : Name → Nat) :
    RecRuleLawS env M φ eqRecA.name eqRecA.toConstantVal 5 4 true eqRecRule := by
  have hlen2 : ∀ us : List Level, us.length = eqRecA.toConstantVal.levelParams.length →
      ∃ l₁ l₂, us = [l₁, l₂] := fun us h => match us, h with | [a, b], _ => ⟨a, b, rfl⟩
  refine ⟨by decide, fun us hus => ?_, fun us hus => ?_, ?_⟩
  · obtain ⟨l₁, l₂, rfl⟩ := hlen2 us hus
    dsimp only
    refine ⟨?_, (fun _ _ h => nomatch h), ?_⟩
    · rw [WD_instLevels]
      exact WD_eqRecRule_rhs σ₀ ρ₀ (hE _) (hR _)
    intro cvj cnP cnF iT hfj usj xs ys hxl hyl _ _ _ _ hfit _
    obtain ⟨-, rfl, -⟩ := eqRec_ctor hfR hfj
    have hd : ys.drop 2 = [] := List.drop_eq_nil_of_le (by rw [hyl]; exact Nat.le_refl 2)
    rw [hd, List.append_nil]
    exact eqRec_fire hE hR hRec φ l₁ l₂ xs _ hxl hfit
  · obtain ⟨l₁, l₂, rfl⟩ := hlen2 us hus
    dsimp only
    refine ⟨fun _ => ⟨rfl, fun xs a hxl hfit => eqRec_fire hE hR hRec φ l₁ l₂ xs a hxl hfit⟩,
      fun cvj cnP cnF iT hfj => ?_⟩
    obtain ⟨rfl, rfl, -⟩ := eqRec_ctor hfR hfj
    exact ⟨rfl, fun h => absurd h (by decide)⟩
  · refine ⟨fun cvj cnP cnF iT hfj => ?_, fun us hus => ?_⟩
    · obtain ⟨rfl, -, -⟩ := eqRec_ctor hfR hfj
      rfl
    obtain ⟨l₁, l₂, rfl⟩ := hlen2 us hus
    dsimp only
    intro cvj cnP cnF iT hfj usj husj hlev xs ps hxl hxfit hrp
    obtain ⟨rfl, rfl, rfl⟩ := eqRec_ctor hfR hfj
    obtain ⟨lj, rfl⟩ : ∃ lj, usj = [lj] := match usj, husj with | [a], _ => ⟨a, rfl⟩
    obtain ⟨h1, h2⟩ := substFn_two φ l₁ l₂
    have hEψ := hE (Level.substFn φ [u1N, uN] [l₁, l₂] uN)
    have hRψ := hR [Level.substFn φ [u1N, uN] [l₁, l₂] uN]
    -- the constructor's level is the recursor's `u`
    have hlj : Level.substFn φ [uN] [lj] uN = Level.substFn φ [u1N, uN] [l₁, l₂] uN := by
      have := congrFun hlev uN
      show Level.substFn φ eqReflA.toConstantVal.levelParams [lj] uN = _
      rw [this]
      simp [Level.substFn, cmpLevels, ConLeche.recFireComparands, eqRecRule,
        Level.subst]
      rfl
    match xs, hxl with
    | [x1, x2, x3, x4], _ =>
    change FitsS (evalTele M φ σ₀ 4 ρ₀ _) _ at hxfit
    rw [evalTele_instLevels] at hxfit
    obtain ⟨f1, f2, f3, f4⟩ := (fitsS_eqRec4 hEψ hRψ).mp hxfit
    obtain ⟨hpl, hpr⟩ := hrp
    obtain ⟨p1, p2, rfl⟩ : ∃ p q, ps = [p, q] := match ps, hpl with | [p, q], _ => ⟨p, q, rfl⟩
    have hp1 : x1 = p1 := (hpr 0 (by decide)).symm
    have hp2 : x2 = p2 := (hpr 1 (by decide)).symm
    subst hp1 hp2
    have hfitj : FitsS (teleS M φ 2 (eqReflA.toConstantVal.type.instantiateLevelParams
        eqReflA.toConstantVal.levelParams [lj])) [x1, x2] := by
      change FitsS (evalTele M φ σ₀ 2 ρ₀ _) _
      rw [evalTele_instLevels]
      refine ⟨?_, f2, trivial⟩
      show x1 ∈ˢ (univ (Level.substFn φ [uN] [lj] uN) : V)
      rw [hlj]; exact f1
    refine ⟨fun _ _ _ => hfitj, fun fs is hfl hil _ hpin => ?_⟩
    obtain rfl : fs = [] := List.eq_nil_of_length_eq_zero hfl
    obtain ⟨b, rfl⟩ : ∃ b, is = [b] := match is, hil with | [b], _ => ⟨b, rfl⟩
    -- the pinned index is `a`
    obtain ⟨H, cargs, hdec, hlen, hidx⟩ := hpin
    have hlen3 : cargs.length = 3 := by omega
    obtain ⟨c0, c1, c2, rfl⟩ : ∃ c0 c1 c2, cargs = [c0, c1, c2] :=
      match cargs, hlen3 with | [c0, c1, c2], _ => ⟨c0, c1, c2, rfl⟩
    rw [List.append_nil, piBody_instLevels] at hdec
    simp only [Expr.mkAppN] at hdec
    injection hdec with _ hc2
    have hb := hidx 0 (by decide)
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append] at hb
    rw [← hc2] at hb
    have hbx : x2 = b := hb
    subst hbx
    have hmaj : ctorApp M φ eqRecRule [lj] ([x1, x2] ++ []) = pt := by
      show appList (M eqReflName _) [x1, x2] = pt
      rw [hR]; simp [appList, app_pt]
    rw [hmaj]
    have hfull : FitsS (teleS M φ 6 (eqRecA.toConstantVal.type.instantiateLevelParams
        eqRecA.toConstantVal.levelParams [l₁, l₂])) ([x1, x2, x3, x4] ++ [x2] ++ [pt]) := by
      change FitsS (evalTele M φ σ₀ 6 ρ₀ _) _
      rw [evalTele_instLevels]
      exact (fitsS_eqRec6 hEψ hRψ).mpr ⟨⟨f1, f2, f3, f4⟩, f2, pt_mem_eqv_self x2⟩
    refine ⟨hfull, fun pre idx rest body u hpre hbody hu => ?_⟩
    simp only [eqRecA, ConstantInfo.toConstantVal, ConLeche.eqRecMotive, ConLeche.BasisDSL.piI,
      ConLeche.BasisDSL.pi, ConLeche.BasisDSL.srt, ConLeche.BasisDSL.bv, ConLeche.BasisDSL.ap2,
      ConLeche.BasisDSL.ap3, ConLeche.BasisDSL.cnst, ConLeche.BasisDSL.u, ConLeche.BasisDSL.u1,
      Expr.instantiateLevelParams, Expr.stripPis, Option.map, Option.some.injEq,
      Prod.mk.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    simp only [Expr.stripPis, Option.map, Option.some.injEq, Prod.mk.injEq] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    simp [ConLeche.motiveLevel?, Expr.getAppFn, Expr.piResult] at hu
    subst hu
    rw [Level.eval_subst]
    show eval M φ σ₀ (pushList _ ρ₀) (piBody 6 (eqRecA.toConstantVal.type.instantiateLevelParams
      eqRecA.toConstantVal.levelParams [l₁, l₂])) ∈ˢ _
    rw [piBody_instLevels, eval_instLevels]
    show app (app x3 x2) pt ∈ˢ _
    have f3' := f3
    unfold eqRecMotiveSpace at f3'
    have h3 := app_mem_piV f3' f2
    exact app_mem_piV h3 (pt_mem_eqv_self x2)

theorem constTyS_eqRec {M : Name → List Nat → V} (hE : ∀ u, EqAt M u)
    (hR : ∀ vals, M eqReflName vals = pt) (hRec : ∀ vals, M eqRecA.name vals = eqRecLeaf V vals) :
    ConstTyS M eqRecA := by
  intro vals hl
  match vals, hl with
  | [w, u], _ =>
    have hne : u1N ≠ uN := by decide
    have hφ1 : Level.assign [u1N, uN] [w, u] u1N = w := by simp [Level.assign]
    have hφ : Level.assign [u1N, uN] [w, u] uN = u := by simp [Level.assign, hne]
    have hE' : EqAt M (Level.assign [u1N, uN] [w, u] uN) := hE _
    have hR' : M eqReflName [Level.assign [u1N, uN] [w, u] uN] = pt := hR _
    refine ⟨WD_eqRecA_type σ₀ ρ₀ hE' hR', ?_⟩
    show M eqRecA.name [w, u] ∈ˢ eval M (Level.assign [u1N, uN] [w, u]) σ₀ ρ₀
      eqRecA.toConstantVal.type
    rw [eval_eqRecA_type σ₀ ρ₀ hE' hR', hφ1, hφ, hRec]
    exact eqRecValS_mem V w u

/-- **`Eq.rec`'s cons**, over a prefix holding the block's `Eq` and `Eq.refl`. -/
theorem extendEqRecS (m : EnvModelS V env) (hfresh : env.find? eqRecA.name = none)
    (hfR : env.find? eqReflName = some eqReflA)
    (hEv : ∀ u, m.M eqName [u] = eqValS V u) (hRv : ∀ vals, m.M eqReflName vals = pt)
    (hwf : EnvWF (env.consC eqRecA))
    (ho : ConsOthersS env (env.consC eqRecA) (MWith m.M eqRecA.name (eqRecLeaf V)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC eqRecA) (MWith m.M eqRecA.name (eqRecLeaf V)) D) :
    ∃ m' : EnvModelS V (env.consC eqRecA), m'.M = MWith m.M eqRecA.name (eqRecLeaf V) ∧
      m'.lfpBlocks = m.lfpBlocks := by
  have hag := agreeOn_MWith (M := m.M) (eqRecLeaf V) hfresh
  have hEv' : ∀ u, MWith m.M eqRecA.name (eqRecLeaf V) eqName [u] = eqValS V u := fun u => by
    rw [MWith_ne _ _ (by decide)]; exact hEv u
  have hE : ∀ u, EqAt (MWith m.M eqRecA.name (eqRecLeaf V)) u := fun u => eqAt_of_val (hEv' u)
  have hR : ∀ vals, MWith m.M eqRecA.name (eqRecLeaf V) eqReflName vals = pt := fun vals => by
    rw [MWith_ne _ _ (by decide)]; exact hRv vals
  have hRec : ∀ vals, MWith m.M eqRecA.name (eqRecLeaf V) eqRecA.name vals = eqRecLeaf V vals :=
    fun vals => by rw [MWith_self]
  have hfR' : (env.consC eqRecA).find? eqReflName = some eqReflA := by
    rw [find?_consC_ne (by decide)]; exact hfR
  refine ⟨m.consS hwf hag (constTyS_eqRec hE hR hRec)
    (DefnS.of_not_defn fun _ _ _ h => nomatch h) ⟨ConLeche.Verify.ProjOkT.cons m.laws.proj_ok
        m.wf hfresh,
      ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh (fun _ _ _ _ _ heq r hr => by
        injection heq with _ _ _ _ h4
        rw [← h4] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨_, _, _, _, hfR⟩
        · exact nomatch hr'),
      natHeadsS_cons_offNat m.laws.nat_heads hag (by decide) (by decide) (by decide),
      ho.nat_ops, ho.div_mod, eqLawS_cons_fresh m.laws.eq_law hag (by decide),
      recRulesS_cons_rec ConLeche.Semantics.eqRecA_eq ho.rec_old (fun φ rl hrl => by
        rcases List.mem_cons.mp hrl with rfl | hr'
        · exact eqRecLawS hE hR hRec hfR' φ
        · exact nomatch hr'),
      reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h),
      ho.tower_ok,
      basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag fun _ =>
        ⟨⟨rfl, by decide, rfl⟩, (fun cv mI rP isK rules hci rl hrl _ cvj cnP cnF T hfc us _ => by
          injection hci with h1 _ _ _ h5
          subst h1 h5
          rcases List.mem_cons.mp hrl with rfl | hr'
          · rw [show RecRule.ctor _ = eqReflName from rfl, hfR'] at hfc
            injection Option.some.inj hfc with a1
            subst a1
            rfl
          · exact nomatch hr'), fun vals _ _ hp => by
          rw [show (pinnedValS eqRecA.name vals : Option V) = none from
            (pinnedValS_eq_none vals).2.2] at hp
          exact nomatch hp⟩⟩ hlfp, rfl, rfl⟩

/-! ## The block's lfp record -/

/-- `Eq`'s datum at the pin's own names. -/
noncomputable abbrev eqDatumS (V : Type w) [SetTheory V] : LfpDatumS V :=
  eqLfpS (V := V) eqName eqReflName [uN] fun ψ => ψ uN

/-- **`Eq`'s block record** (`eqLfp_clause`, `eqLfp_stored`, `eqLfp_reads`, the constructor
reading and `eqLfp_caps`), wherever `Eq` and `Eq.refl` are stored as their pins and valued by
their leaves. -/
theorem lfpOkS_eqBlock {env' : Env} {M : Name → List Nat → V}
    (hE : env'.find? eqName = some eqI) (hR : env'.find? eqReflName = some eqReflA)
    (hEv : ∀ u, M eqName [u] = eqValS V u) (hRv : ∀ vals, M eqReflName vals = pt) :
    LfpOkS env' M (eqDatumS V) := by
  refine ⟨eqLfpS_clause (fun ψ A a b hA ha hb => ?_) (fun ψ => hRv _), ?_, ?_, ?_, ?_⟩
  · show appList (M eqName [ψ uN]) [A, a, b] = eqv a b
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
    refine ⟨_, _, hR, rfl, rfl, fun ψ ps hp _ => ?_, .app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)),
      (by decide : ConLeche.nestCanonCrest [eqName] [.param uN] 2 eqReflA.toConstantVal.type
        = some (.app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)))),
      (by decide : Expr.nestOcc [eqName] 0 0 (.app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)))
        = false), rfl, fun ψ ps hs hp hl _ => ?_⟩
    · match ps, hp with
      | [A, a], ⟨hA, ha, _⟩ => exact ⟨hA, ha, trivial⟩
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

/-! ## The block -/

/-- The `Eq` block's three grown models. -/
@[expose] noncomputable def eqM₁ (M : Name → List Nat → V) : Name → List Nat → V :=
  MWith M eqName (eqLeaf V)
@[expose] noncomputable def eqM₂ (M : Name → List Nat → V) : Name → List Nat → V :=
  MWith (eqM₁ M) eqReflName (eqReflLeaf V)
@[expose] noncomputable def eqM₃ (M : Name → List Nat → V) : Name → List Nat → V :=
  MWith (eqM₂ M) eqRecA.name (eqRecLeaf V)

/-- The `Eq` block's installed environments. -/
abbrev eqEnv₁ (env : Env) : Env := env.consC eqI
abbrev eqEnv₂ (env : Env) : Env := (eqEnv₁ env).consC eqReflA
abbrev eqEnv₃ (env : Env) : Env := (eqEnv₂ env).consC eqRecA

/-- **The `Eq` block on values**, at the pin's own names: the three conses, the block's lfp
record (`eqDatumS`, recorded after `Eq.refl`, `lfpOkS_eqBlock`), and the carried-in laws of each
extension (`ConsOthersS`, the recorded blocks' clauses).  The result's model is `eqM₃ m.M`. -/
theorem declBasisEqS (m : EnvModelS V env) {env₃ : Env}
    (h : ConLeche.Semantics.BasisInstallRun env [eqI, eqReflA, eqRecA] env₃)
    (ho₁ : ConsOthersS env (eqEnv₁ env) (eqM₁ m.M))
    (hl₁ : ∀ D ∈ m.lfpBlocks, LfpOkS (eqEnv₁ env) (eqM₁ m.M) D)
    (ho₂ : ConsOthersS (eqEnv₁ env) (eqEnv₂ env) (eqM₂ m.M))
    (hl₂ : ∀ D ∈ m.lfpBlocks, LfpOkS (eqEnv₂ env) (eqM₂ m.M) D)
    (ho₃ : ConsOthersS (eqEnv₂ env) (eqEnv₃ env) (eqM₃ m.M))
    (hl₃ : ∀ D' ∈ eqDatumS V :: m.lfpBlocks, LfpOkS (eqEnv₃ env) (eqM₃ m.M) D') :
    env₃ = eqEnv₃ env ∧ ∃ m' : EnvModelS V (eqEnv₃ env), m'.M = eqM₃ m.M ∧
      m'.lfpBlocks = eqDatumS V :: m.lfpBlocks := by
  let D := eqDatumS V
  obtain ⟨h1, h2, h3, hnil⟩ := h
  subst hnil
  refine ⟨rfl, ?_⟩
  have hf1 : env.find? eqName = none := Option.isNone_iff_eq_none.mp h1
  have hwf1 : EnvWF (eqEnv₁ env) :=
    EnvWF.cons (by decide) m.wf ⟨rfl, rfl, rfl, rfl,
      (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
      (by intro _ _ h hn; cases h; exact nomatch hn)
  obtain ⟨m1, hM1, hL1⟩ := extendEqS m hf1 hwf1 ho₁ hl₁
  have hE1 : (eqEnv₁ env).find? eqName = some eqI := ConLeche.Env.find?_cons_self _ _
  have hf2 : (eqEnv₁ env).find? eqReflA.name = none := Option.isNone_iff_eq_none.mp h2
  have hwf2 : EnvWF (eqEnv₂ env) := by
    refine EnvWF.cons (by decide) hwf1 ⟨rfl, rfl, ?_, rfl,
      (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
      (hk := CtorWF.of_head rfl)
    show Expr.constsResolve _ eqReflA.toConstantVal.type = true
    have hf : (eqEnv₂ env).find? eqName = some eqI := by
      rw [find?_consC_ne (by decide)]; exact hE1
    rw [show eqReflA.toConstantVal.type
        = Expr.forallE (.sort (.param uN))
            (Expr.forallE (.bvar 0)
              (.app (.app (.app (.const eqName [.param uN]) (.bvar 1))
                (.bvar 0)) (.bvar 0))) from rfl]
    simp [Expr.constsResolve, hf]
  have hEv1 : ∀ u, m1.M eqName [u] = eqValS V u := fun u => by
    rw [hM1]; exact (MWith_self _ _ _).symm ▸ rfl
  obtain ⟨m2, hM2, hL2⟩ := extendEqReflS m1 hf2 hEv1 hwf2 (by rw [hM1]; exact ho₂)
    (by rw [hM1, hL1]; exact hl₂)
  have hE2 : (eqEnv₂ env).find? eqName = some eqI := by
    rw [find?_consC_ne (by decide)]; exact hE1
  have hR2 : (eqEnv₂ env).find? eqReflName = some eqReflA := ConLeche.Env.find?_cons_self _ _
  have hD : LfpOkS (eqEnv₂ env) (eqM₂ m.M) D :=
    lfpOkS_eqBlock hE2 hR2 (fun u => by
        show MWith (MWith m.M eqName (eqLeaf V)) eqReflName (eqReflLeaf V) eqName [u] = _
        rw [MWith_ne _ _ (by decide), MWith_self]; rfl)
      (fun vals => by
        show MWith (MWith m.M eqName (eqLeaf V)) eqReflName (eqReflLeaf V) eqReflName vals = _
        rw [MWith_self]; rfl)
  -- the block's record (`EnvModelS.addLfp`, spelled out so that its fields compute here)
  let m2' : EnvModelS V (eqEnv₂ env) :=
    { m2 with
      lfpBlocks := D :: m2.lfpBlocks
      lfp_ok := fun D' hD' => by
        rcases List.mem_cons.mp hD' with rfl | h'
        · rw [hM2, hM1]; exact hD
        · exact m2.lfp_ok D' h' }
  have hf3 : (eqEnv₂ env).find? eqRecA.name = none := Option.isNone_iff_eq_none.mp h3
  have hwf3 : EnvWF (eqEnv₃ env) := by
    have hfE : (eqEnv₃ env).find? eqName = some eqI := by
      rw [find?_consC_ne (by decide)]; exact hE2
    have hfR : (eqEnv₃ env).find? eqReflName = some eqReflA := by
      rw [find?_consC_ne (by decide)]; exact hR2
    refine EnvWF.cons (by decide) hwf2 ⟨rfl, rfl, ?_, rfl,
      (fun _ _ _ heq => nomatch heq), ?_⟩ (hr := ruleWF_of_recRulesBindB (by decide))
    · show Expr.constsResolve _ eqRecA.toConstantVal.type = true
      rw [show eqRecA.toConstantVal.type
          = Expr.forallE (.sort (.param uN))
              (Expr.forallE (.bvar 0)
                (Expr.forallE
                  (Expr.forallE (.bvar 1)
                    (Expr.forallE
                      (.app (.app (.app (.const eqName [.param uN])
                        (.bvar 2)) (.bvar 1)) (.bvar 0))
                      (.sort (.param u1N))))
                  (Expr.forallE
                    (.app (.app (.bvar 0) (.bvar 1))
                      (.app (.app (.const eqReflName [.param uN])
                        (.bvar 2)) (.bvar 1)))
                    (Expr.forallE (.bvar 3)
                      (Expr.forallE
                        (.app (.app (.app (.const eqName [.param uN])
                          (.bvar 4)) (.bvar 3)) (.bvar 0))
                        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) from rfl]
      simp [Expr.constsResolve, hfE, hfR]
    · intro cv mI rP isK rules heq
      injection heq with h1' _ _ _ h4'
      subst h1'; subst h4'
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨rfl, rfl, by
          show Expr.constsResolve _ (RecRule.rhs eqRecRule) = true
          simp [Expr.constsResolve, eqRecRule, hfE, hfR], rfl,
          fun lvls pins heqf => nomatch heqf⟩
      · exact nomatch hr'
  have hEv2 : ∀ u, m2'.M eqName [u] = eqValS V u := fun u => by
    show m2.M eqName [u] = _
    rw [hM2, MWith_ne _ _ (by decide)]; exact hEv1 u
  have hRv2 : ∀ vals, m2'.M eqReflName vals = pt := fun vals => by
    show m2.M eqReflName vals = _
    rw [hM2, MWith_self]; rfl
  obtain ⟨m3, hM3, hL3⟩ := extendEqRecS m2' hf3 hR2 hEv2 hRv2 hwf3
    (by show ConsOthersS _ _ (MWith m2.M _ _); rw [hM2, hM1]; exact ho₃)
    (by show ∀ D' ∈ D :: m2.lfpBlocks, LfpOkS _ (MWith m2.M _ _) D'
        rw [hM2, hM1, hL2, hL1]; exact hl₃)
  exact ⟨m3, by rw [hM3]; show MWith m2.M _ _ = _; rw [hM2, hM1]; rfl,
    by rw [hL3]; show D :: m2.lfpBlocks = _; rw [hL2, hL1]⟩

end ConLeche.Model
