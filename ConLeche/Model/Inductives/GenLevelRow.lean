module

public import ConLeche.Model.Inductives.GenRunRows
public import ConLeche.Model.Inductives.GenRecFit

public section

/-!
# The rule's level row, once (task NOTERM, wave B, L5 Gen bulk)

`GenLv` (the fired constructor's levels are the class's) and `GenCmpLv` (the comparand levels
are the class's on the datum's level parameters) are one fact: at every use, the rule's
constructor has the class datum's level parameters (distinct), and the comparand levels'
values are the class's level assignment on them (`GenLvAt`).  `genLv_of` derives both, with
the rule's level count (`RecRuleLevels`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The constructor's levels are its class's** at a fired spine (the comparand levels' value,
`cmpLevels`: the recursor's at a member class, the major's at an outside one). -/
@[expose] def GenLv {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
    (env : Env) (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal)
    (rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
    lv φ usj = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)

omit [SetTheory V] in
/-- The positional assignment of a mapped list reads the map on its own parameters. -/
theorem assign_map_of_mem (f : Name → Nat) :
    ∀ {ks : List Name} {q : Name}, q ∈ ks → Level.assign ks (ks.map f) q = f q
  | k :: ks, q, hq => by
    simp only [List.map_cons, Level.assign]
    by_cases h : k = q
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact assign_map_of_mem f (by rcases List.mem_cons.mp hq with h' | h'; exact absurd h'.symm h; exact h')

/-- On distinct parameters, the substitution's values are the evaluated levels. -/
theorem substFn_map_self (φ : Name → Nat) {ks : List Name} {us : List Level} (hnd : ks.Nodup)
    (hl : us.length = ks.length) : ks.map (Level.substFn φ ks us) = lv φ us := by
  calc ks.map (Level.substFn φ ks us) = ks.map (Level.assign ks (lv φ us)) :=
        List.map_congr_left fun p hp => (assign_map_eval φ ks us hl p hp).symm
    _ = lv φ us := map_assign_self hnd (by simpa [lv] using hl)

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}

/-- **The rule's level row**: at every use `us`, the rule's constructor `cvj` has the class
datum's level parameters, those are distinct, and the comparand levels' values are the class's
level assignment on them. -/
@[expose] def GenLvAt (env : Env) (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat)
    (cv : ConstantVal) (rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    cvj.levelParams = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps ∧
    cvj.levelParams.Nodup ∧
    lv φ (cmpLevels rl cnP cv cvj rP us) =
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)

/-- **Both level rows from one** (`GenLv`, `GenCmpLv`). -/
theorem genLv_of {env : Env} {Gm : (Name → Nat) → GenFam V Mc K nT} {φ : Name → Nat}
    {cv : ConstantVal} {rP : Nat} {rl : RecRule} {c : Nat} (hlev : RecRuleLevels env rl)
    (h : GenLvAt env Gm φ cv rP rl c) :
    GenLv env Gm φ cv rP rl c ∧ GenCmpLv env Gm φ cv rP rl c := by
  have hcl : ∀ us cvj cnP, (cmpLevels rl cnP cv cvj rP us).length =
      ConLeche.recFireLevelCount rl cvj.levelParams := fun us cvj cnP =>
    ConLeche.recFireComparands_fst_length _ _ _ _ _ _ _
  refine ⟨fun us hus cvj cnP cnF iT hfj usj husj hsub => ?_,
    fun us hus cvj cnP cnF iT hfj q hq => ?_⟩
  · obtain ⟨hlps, hnd, hv⟩ := h us hus cvj cnP cnF iT hfj
    rw [← hv, ← substFn_map_self φ hnd husj, hsub,
      substFn_map_self φ hnd (by rw [hcl]; exact hlev cvj cnP cnF iT hfj)]
  · obtain ⟨hlps, hnd, hv⟩ := h us hus cvj cnP cnF iT hfj
    rw [← hlps] at hq ⊢
    rw [← assign_map_eval φ _ _ (by rw [hcl]; exact hlev cvj cnP cnF iT hfj) q hq]
    change Level.assign cvj.levelParams (lv φ (cmpLevels rl cnP cv cvj rP us)) q = _
    rw [hv, hlps]
    rw [hlps] at hq
    exact assign_map_of_mem _ hq

end ConLeche.Model
