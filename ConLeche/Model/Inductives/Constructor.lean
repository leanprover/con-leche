module

public import ConLeche.Model.Inductives.Parameters
import ConLeche.SetModel.IdxTuple
import ConLeche.Verify.Inductives.BlockWF

public section

/-!
# A constructor's value and type

Constructor `j` of member `c` as a recorded block's datum gives it: `LfpDatum.introValue`, the
function of the parameters and fields to the encoded value, lies in `LfpDatum.introType`, the
Π-type over the parameters and fields into the carrier at the result indices
(`LfpClause.introType`).  A model realizing the block values each constructor as `introValue`
(`realizeCtor`), so a constructor whose stored type reads as `introType` has its type
(`Realizes.constructorType`, used for the constructors' `ConstTy`).
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {N : Name → List Nat → V} {D : LfpDatum V}

namespace LfpDatum

/-- The result type of constructor `j` of member `c` at the parameters `ps` and the fields
`fs`: the carrier at the constructor's result indices. -/
@[expose] noncomputable def output (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (c j : Nat)
    (fs : List V) : V :=
  let args := D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs
  SetTheory.app (D.carrier ψ ps c) (ptAt (D.u c ψ) (mkTower args))

/-- Constructor `j` of member `c` as the datum gives it: the function of the parameters and
fields to the encoding `inj`. -/
@[expose] noncomputable def introValue (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat) : V :=
  lamTele (D.params ψ) fun ps =>
    lamTele (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) (D.inj ψ c j)

/-- The type of constructor `j` of member `c`: the Π-type over the parameters and fields into
`output`. -/
@[expose] noncomputable def introType (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat) : V :=
  piTele (D.params ψ) fun ps =>
    piTele (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) (D.output ψ ps c j)

end LfpDatum

/-- **A constructor's value lies in its type**, in a block with an lfp clause. -/
theorem LfpClause.introType (h : LfpClause N D) (ψ : Name → Nat)
    {c j : Nat} (hc : c < D.N) (hj : j < D.nctors c) :
    D.introValue ψ c j ∈ˢ D.introType ψ c j := by
  have typed : ∀ ps, FitsS (D.params ψ) ps → ∀ fs,
      FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
      IsTy (D.output ψ ps c j fs) := fun ps hp fs hf =>
    IsTy_of_mem_univ (famSpace_app_univ (lfpTuple_mem _ _ (D.idx ψ ps) (D.Φ ψ ps) c hc)
      (ptAt_mkTower_mem (h.resIdxFit ψ ps hp c hc j hj fs hf)))
  exact lamTele_mem _ (fun ps hp => lamTele_mem _ (fun _ hf => h.introduce hp hc hj hf)
    (typed ps hp)) (fun ps hp => IsTy_piTele _ (typed ps hp))

namespace IndSig lim

variable (I : IndSig lim env block raw env₂) (M : Name → List Nat → V)

/-- The block's level parameters are distinct. -/
theorem lpsNodup : I.p.lps.Nodup := by
  let i : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  rw [← I.declaredLevels i]
  exact I.levelNodup i

/-- **A realized constructor is `introValue`**: at a level list of the block's arity, a model
realizing the block values constructor `j` of member `c` as the datum's `introValue`. -/
theorem realizeCtor (r : I.Realizes M N) {c j : Nat} (hc : c < I.p.k)
    (hj : j < (I.datum M).nctors c) (ls : List Nat) (hl : ls.length = I.p.lps.length) :
    N ((I.datum M).ctorName c j) ls = (I.datum M).introValue (I.assign ls) c j := by
  rw [show (I.datum M).ctorName c j = (I.entry c j).1.name from rfl,
    r.constructor c hc j hj ls hl]
  have eq : I.p.lps.map (I.assign ls) = ls := map_assign_self I.lpsNodup hl
  change _ = lamTele (I.parameters M (I.p.lps.map (I.assign ls)) 0) fun ps =>
    lamTele (I.fields M (I.p.lps.map (I.assign ls)) ps
      (I.families M (I.p.lps.map (I.assign ls)) ps (I.carrier M (I.p.lps.map (I.assign ls)) ps))
      c j) (blockInj (I.height (I.p.lps.map (I.assign ls))) j)
  rw [eq]
  rfl

variable {I} {M} (S : I.Stored)
include S

/-- The record `env₂` stores for the datum's constructor `j` of member `i`. -/
theorem Stored.ctorAt (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    env₂.find? ((I.datum M).ctorName i j) =
      some (.ctorInfo (I.entry i j).1 I.p.nP (I.entry i j).2 I.p.members[i.val].cvT.name) := by
  change env₂.find? (I.entry i j).1.name = _
  rw [I.entry_eq i j]
  exact S.constructor i j

omit S in
/-- **A constructor has its type** (`ConstTy`), given its stored type is well denoted and reads
as `introType` at every assignment. -/
theorem Realizes.constructorType (r : I.Realizes M N) (h : LfpClause N (I.datum M))
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length)
    (read : ∀ ψ, WellDenotedTy N ψ σ₀ ρ₀ (I.entry i j).1.type ∧
      evalS N ψ (I.entry i j).1.type = (I.datum M).introType ψ i j) :
    ConstTy N (I.ctorInfo i j) := by
  have hj : j.val < (I.datum M).nctors i := by rw [I.ctorCount M i]; exact j.isLt
  have levels : (I.entry i j).1.levelParams = I.p.lps := by
    rw [I.entry_eq i j]; exact (I.ctor i j).levels
  have eq : I.ctorInfo i j = .ctorInfo (I.entry i j).1 I.p.nP (I.entry i j).2
      I.p.members[i.val].cvT.name := by rw [I.entry_eq i j]; rfl
  rw [eq]
  intro ls hl
  change ls.length = (I.entry i j).1.levelParams.length at hl
  change WellDenotedTy _ (Level.assign (I.entry i j).1.levelParams ls) _ _ (I.entry i j).1.type ∧
    N (I.entry i j).1.name ls ∈ˢ
      evalS N (Level.assign (I.entry i j).1.levelParams ls) (I.entry i j).1.type
  rw [levels] at hl ⊢
  refine ⟨(read _).1, ?_⟩
  change N ((I.datum M).ctorName i j) ls ∈ˢ _
  rw [(read _).2, I.realizeCtor M r i.isLt hj ls hl]
  exact h.introType _ i.isLt hj

end IndSig lim
end ConLeche.Model
