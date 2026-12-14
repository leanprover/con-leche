module

import ConLeche.Model.Inductives.PosOcc
public import ConLeche.Model.Inductives.GenSplitRun
public import ConLeche.Model.Cover

public section

/-!
# Block installation records and declared telescopes

* `LfpPropFields` — the old `BlockCtorFacts.srcProp` (`blockCtorFieldProp`/`srcVals_of_fit`) on
  values: at a `Prop`-valued block a constructor's fields are determined by its result indices,
  at ANY two parameter frames and hole tuples (every field is a truth value, the point, or a
  source of an index argument — the large-elimination criterion the block's check enforces);
The two block-install records the lane still takes (`LfpResIdx`, `GenDeclRun.lean`; `LfpCtorParsBack`) are stated
here exactly, for `LfpCtorReads` to carry.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead ClassGenScoped ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The block install's records -/

/-- **A recorded constructor's parameter binders fit only at the block's parameters** (the
converse of `LfpCtorReads`'s parameter clause): a spine fitting the stored constructor type's
first `nP` binders fits the block's parameter telescope. -/
@[expose] def LfpCtorParsBack (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps : List V), (cv.type.stripPis D.nP).isSome = true →
      FitsS (teleS M ψ D.nP cv.type) ps → FitsS (D.params ψ) ps

/-- **At a `Prop`-valued block a constructor's fields are determined by its result indices**
(the old `BlockCtorFacts.srcProp`, the block's large-elimination criterion, on values): two
field spines, at any two parameter frames and the carrier's holes there, with equal result
indices, are equal.  (At the carrier: a recursive field's type is then a truth value; at an
arbitrary hole tuple it is not.)
-/
@[expose] def LfpPropFields (D : LfpDatum V) : Prop :=
  ∀ (ψ : Name → Nat), D.w ψ = 0 → ∀ m, m < D.N → ∀ j, j < D.nctors m →
  ∀ (ps ps' : List V) (fs fs' : List V),
    FitsS (D.params ψ) ps → FitsS (D.params ψ) ps' →
    FitsS (D.fields ψ m j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
    FitsS (D.fields ψ m j ps' (D.holes ψ ps' (D.carrier ψ ps'))) fs' →
    D.resIdx ψ m j ps (D.holes ψ ps (D.carrier ψ ps)) fs =
      D.resIdx ψ m j ps' (D.holes ψ ps' (D.carrier ψ ps')) fs' →
    fs = fs'

/-! ## 3. The declared telescope from the declared readings -/

/-- `evalTele` reads alike in two models agreeing on `env` at a telescope resolving there, the
free variables' annotations forgotten (`eval_congr_M_rnf`). -/
theorem evalTele_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, RNF env e →
      evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e := by
  intro n ρ e h
  have ⟨t, he, ht⟩ := h.erased
  rw [evalTele_erasedEq n _ _ ρ he, evalTele_erasedEq n _ _ ρ he, evalTele_congr_M hM n ρ ht]

/-- **`GenDeclTele` from the declared readings** (`GenDecl.fit_iff`, `GenSplitRun.lean`, at the
constructors' model) moved to any model agreeing with it on `env`, the declared types resolving
there (`RNF`). -/
theorem genDeclTele_of_decl {env : Env} {m : EnvModel V env} {K : Nat} {nT : Nat → Nat}
    {Gm : (Name → Nat) → GenFam V m.M K nT} {M' : Name → List Nat → V} {g : ClassGen}
    {rd : ClassRead} {c : Nat} (hag : AgreeOn env m.M M')
    (hdecl : ∀ ψ j, j < (Gm ψ).C.nCt c → GenDecl m ψ g rd (Gm ψ).C c j)
    (hrnf : ∀ j, j < (g.ctors.getD (genClsOf rd c) []).length →
      RNF env (genCtorAt g rd c j).tyD) :
    GenDeclTele M' g rd Gm g.pre.length c := by
  intro ψ pre j hxj hj hl hpl fs hfs
  have hjl : j < (g.ctors.getD (genClsOf rd c) []).length :=
    (List.getElem?_eq_some_iff.mp hxj).1
  rw [← evalTele_congr_M_rnf hag _ _ (hrnf j hjl)]
  exact ((hdecl ψ j hj).fit_iff pre hpl hl fs).mpr hfs

/-! ## 4. The rule's levels row at a run -/

/-! ## 5. A run's class readings, and the class datum's levels -/

/-- **Every class of a run is read** (`GenClsRead`): a member class from the block's link, an
outside class from its record (the case split of `genFamOf_split_run`). -/
theorem genClsReadS_run {envC : Env} {mC : EnvModel V envC} {g : ClassGen} {rd : ClassRead}
    {K : Nat} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ClassGenScoped g) (hL : GenBlockLink mC g rd K DB)
    (hO : GenOutLink mC g rd K DB Dc mc cvc) (ψ : Name → Nat) {c : Nat} (hc : c < K) :
    GenClsRead mC ψ g rd (genCls mC.M ψ g rd DB Dc mc cvc) c := by
  cases hm : (genCi g rd c).member with
  | some t => exact genClsReadS_member hg hL hc hm
  | none =>
    obtain ⟨hrec, hul, hlen, hix, hids⟩ := hO c hc hm
    exact genClsReadS_out hm hrec hul hlen hix (hids ψ)

/-- **An owned recorded block's level parameters are distinct** (`LfpOwn.lvlNodup` at a member,
whose stored levels are the block's by `LfpReads`). -/
theorem lfpOwn_lps_nodup {env : Env} {m : EnvModel V env} {D : LfpDatum V}
    (hD : D ∈ m.lfpBlocks) (hown : LfpOwn env D) {mm : Nat} (hmm : mm < D.k) : D.lps.Nodup := by
  obtain ⟨cv, caps, hf, hnd⟩ := hown.lvlNodup mm hmm
  obtain ⟨cv', caps', hf', hl', -⟩ := (m.lfp_ok D hD).2.2.1 mm hmm
  rw [hf] at hf'
  obtain rfl : cv = cv' := by injection hf' with h; injection h
  rw [← hl']; exact hnd

end ConLeche.Model
