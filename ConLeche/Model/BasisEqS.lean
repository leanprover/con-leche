module

public import ConLeche.Model.EqTowerS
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
    ∃ m' : EnvModelS V (env.consC eqI), m'.M = MWith m.M eqName (eqLeaf V) := by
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
          exact nomatch hp⟩⟩ hlfp, rfl⟩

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
    ∃ m' : EnvModelS V (env.consC eqReflA), m'.M = MWith m.M eqReflName (eqReflLeaf V) := by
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
          exact nomatch hp⟩⟩ hlfp, rfl⟩

end ConLeche.Model
