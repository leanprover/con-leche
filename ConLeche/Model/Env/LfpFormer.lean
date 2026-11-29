module

public import ConLeche.Model.Env.CanonCrest

public section

/-!
# A recorded block's former, applied to the block's parameters, IS its hole value
(task NOTERM, L5 Block)

`Model/Env/LfpFormer.lean` on `EnvModel`: a hole stands for a member's whole application to the
block's parameters, so a member's former applied to fitting parameters is its hole value at the
carrier (`EnvModel.former_app_eq`).  Both inhabit the member's index function space (the
former's stored type is its block's telescope, `LfpReads`; `LfpDatum.holeVal_mem`) and they
agree on every fitting index list (the clause's `leaf`, `holeVal_app`), so they are equal by
extensionality along the telescope (`eq_of_mem_piTele`).  With a list of parameter values there
is no frame to split, shift or re-index.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Name)

universe w

variable {V : Type w} [SetTheory V]

/-- **A recorded block's former, applied to fitting parameters, is its hole value at the
carrier** (`former_app_eq`). -/
theorem EnvModel.former_app_eq {env : Env} (m : EnvModel V env) {D : LfpDatum V}
    (hD : D ∈ m.lfpBlocks) {mm : Nat} (hmm : mm < D.k) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) :
    appList (m.M (D.member mm) (D.lps.map ψ)) ps = D.holeVal ψ ps (D.carrier ψ ps) mm := by
  have h := (m.lfp_ok D hD).1
  have hf := appList_mem _ (m.member_mem_tower hD hmm ψ) ((h.parsFit mm hmm ψ ps).mpr hp)
  refine eq_of_mem_piTele _ hf (LfpDatum.holeVal_mem h.kN (lfpTuple_mem _ _ _ _).toU hmm)
    (fun _ _ => IsTy_univ _) fun is his => ?_
  rw [← appList_append, h.leaf mm hmm ψ ps is hp his, LfpDatum.holeVal_app his]

end ConLeche.Model
