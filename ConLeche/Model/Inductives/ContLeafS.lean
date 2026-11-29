module

public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Model.Env.LfpAccS
public import ConLeche.Semantics.Inductives.TeleAccF
import ConLeche.Model.Env.BlockLfpTupS
import ConLeche.Semantics.EvalKit

public section

/-!
# A container instance at its leaf, on values (task NOTERM, L5 Cont)

The value form of `ContLeaf.lean`'s `keyFit_of_wd`/`keyLeaf` and of the hole-growth facts the
container case reads:

* **the leaf** (`contLeafS`): at every valuation where a recorded block's member applied to
  parameters and indices `C.{us} (ds ++ is)` is a graded type, the parameter values fit the
  block's parameter telescope, the index values its index telescope, and the instance is the
  carrier's component at the index tuple.  The reading premises (`denote … = some`,
  `DenoteSpine`, the key frame `keyFrame`, the drop `dropV`) go: the parameter values are the
  arguments' values at the valuation (`keyValsS`), whatever level they read;
* **the holes grow with the tuple** (`LfpDatumS.holdsS_grow`): a member hole of a smaller tuple
  holds an admissible item only where the larger one does — the growth half of the
  monotonicity-from-accessibility route (`AccOnF.mem_of_holds`, `TeleAccS.fits_of_holds`) that
  replaces the old `posD_mono` induction (Overnight decision 1).

The block's level parameters are read at the key's levels positionally (`map_assign_selfL`), so
the block's level parameters are distinct (`D.lps.Nodup`: every declaration header is checked
with `Name.nodup`, `Kernel/CheckerBase.lean`; the old route derived it per frame from the
constructors' checks, `frame_lps_nodup`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo IndCaps σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- The positional assignment of distinct parameters reads its own values back. -/
theorem map_assign_selfL : ∀ {ps : List Name}, ps.Nodup → ∀ {vals : List Nat},
    vals.length = ps.length → ps.map (Level.assign ps vals) = vals
  | [], _, [], _ => rfl
  | [], _, _ :: _, hl => nomatch hl
  | p :: ps, hnd, v :: vs, hl => by
    obtain ⟨hp, hnt⟩ := List.nodup_cons.mp hnd
    have ih := map_assign_selfL hnt (vals := vs) (Nat.succ.inj hl)
    simp only [List.map_cons, Level.assign, ite_true, List.cons.injEq, true_and]
    refine Eq.trans (List.map_congr_left fun q hq => ?_) ih
    rw [ite_eq_right fun he => by subst he; exact hp hq]

/-- **The values of a key's parameters** at a valuation. -/
@[expose] noncomputable def keyValsS (M : Name → List Nat → V) (φ : Name → Nat)
    (ds : List Expr) : (Nat → V) → List V :=
  fun σ => ds.map (fun x => eval M φ σ ρ₀ x)

/-- **The block's level assignment at a key's levels.** -/
@[expose] def keyLvS (D : LfpDatumS V) (φ : Name → Nat) (us : List Level) : Name → Nat :=
  Level.assign D.lps (us.map (Level.eval φ))

/-! ## The leaf -/

/-- **A graded container instance fits its block and is the carrier's component** (the old
`keyLeaf`, see the module docstring). -/
theorem contLeafS {env : Env} (m : EnvModelS V env) {D : LfpDatumS V} (hD : D ∈ m.lfpBlocks)
    {mm : Nat} (hmm : mm < D.k) (hnd : D.lps.Nodup) {us : List Level}
    (hul : us.length = D.lps.length) {ds is : List Expr} (hlenP : ds.length = D.nP)
    (hlenI : is.length = D.nIdx mm) {φ : Name → Nat} {σ : Nat → V}
    (hwd : WellDenotedTy m.M φ σ ρ₀ (Expr.mkAppN (.const (D.member mm) us) (ds ++ is))) :
    FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ) ∧
      FitsS (D.ids mm (keyLvS D φ us) (keyValsS m.M φ ds σ)) (keyValsS m.M φ is σ) ∧
      eval m.M φ σ ρ₀ (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)) =
        SetTheory.app (D.carrier (keyLvS D φ us) (keyValsS m.M φ ds σ) mm)
          (ptAt (D.u mm (keyLvS D φ us)) (mkTower (keyValsS m.M φ is σ))) := by
  obtain ⟨hC, -, hRd, -, -⟩ := m.lfp_ok D hD
  obtain ⟨cv, caps, hf, hlps, -, -, hval, -⟩ := hRd mm hmm
  generalize hψ : keyLvS D φ us = ψ
  have hψ' : Level.assign cv.levelParams (us.map (Level.eval φ)) = ψ := by
    rw [hlps, ← hψ]; rfl
  have hus : us.length = (ConstantInfo.indInfo cv caps).toConstantVal.levelParams.length := by
    show us.length = cv.levelParams.length; rw [hlps]; exact hul
  -- the member inhabits its stored type, the block's telescope's function space
  have hmem := (m.const_at hf hus φ σ ρ₀).2
  obtain ⟨hnf, hlp, -, hlb, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  change cv.type.hasFvar = false at hnf
  change cv.type.allLevelParamsDefined cv.levelParams = true at hlp
  change cv.type.looseBVarsBounded 0 = true at hlb
  change us.length = cv.levelParams.length at hus
  change eval m.M φ σ ρ₀ (.const (D.member mm) us) ∈ˢ
    eval m.M φ σ ρ₀ (cv.type.instantiateLevelParams cv.levelParams us) at hmem
  rw [eval_instLevels_assign hus hlp, eval_fvar_irrel hnf σ σ₀, eval_closed hlb ρ₀ ρ₀, hψ',
    show eval m.M ψ σ₀ ρ₀ cv.type = evalS m.M ψ cv.type from rfl, hval ψ, eval_const] at hmem
  rw [show (piTele (D.pars mm ψ) fun ps => piTele (D.ids mm ψ ps) fun _ => (univ (D.w ψ) : V)) =
      piTele ((D.pars mm ψ).append (D.ids mm ψ)) (fun _ => (univ (D.w ψ) : V)) from
    (piTele_append (D.pars mm ψ) (D.ids mm ψ) fun _ => (univ (D.w ψ) : V)).symm] at hmem
  -- the spine applies, the value is a type
  obtain ⟨hwd, hty⟩ := hwd
  rw [WD_mkAppN_iff] at hwd
  have hsp := hwd.2.2
  rw [eval_const] at hsp
  have hne := hty.ne_pt
  rw [eval_mkAppN_appList, eval_const] at hne
  have hlen : ((ds ++ is).map (eval m.M φ σ ρ₀)).length = D.nIdx mm + D.nP := by
    simp [hlenP, hlenI]; omega
  have hfit := fitsS_of_spineOk hmem hsp hne hlen
  rw [List.map_append] at hfit
  obtain ⟨hfp, hfi⟩ := (ConLeche.SetTheory.Tower.FitsS_append _ _ (by simp [hlenP])).mp hfit
  have hfp' : FitsS (D.params ψ) (keyValsS m.M φ ds σ) := (hC.parsFit mm hmm ψ _).mp hfp
  refine ⟨hfp', hfi, ?_⟩
  rw [eval_mkAppN_appList, eval_const, List.map_append,
    ← map_assign_selfL hnd (vals := us.map (Level.eval φ)) (by simpa using hul)]
  change appList (m.M (D.member mm) (D.lps.map (keyLvS D φ us))) _ = _
  rw [hψ]
  exact hC.leaf mm hmm ψ _ _ hfp' hfi

/-! ## The holes grow with the tuple -/

namespace LfpDatumS

variable {D : LfpDatumS V}

/-- **A member hole of a smaller tuple holds an admissible item only where the larger one does**
(the holes grow with the tuple): at a fitting index list the item is the tuple's occurrence, which
the larger tuple holds; off a fit the hole does not read the tuple (`holds_of_nofit`). -/
theorem holdsS_grow (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X X' : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hX' : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X') (hle : TupleLe D.N (D.idx ψ ps) X X')
    {o : OccS V} (hQ : AdmS D.MemberQ o) (hH : HoldsS (D.holes ψ ps X) o) :
    HoldsS (D.holes ψ ps X') o := by
  by_cases hfit : FitsS (D.ids o.1 ψ ps) o.2.1
  · have hin := inTup_occOf hkN hQ hfit hH
    exact holds_of_inTup hQ hfit ⟨hin.1, hin.2.1, hle _ hin.1 _ hin.2.1 _ hin.2.2⟩
  · exact holds_of_nofit hX hX' hkN hQ hfit hH

/-- **The same at a constructor's frame**: a member hole level of the frame of a smaller tuple's
holes holds an admissible item only where the larger tuple's frame does. -/
theorem holdsF_grow (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X X' : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hX' : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X') (hle : TupleLe D.N (D.idx ψ ps) X X')
    {pre pre' : List V} {o : OccS V} (h1 : D.nP ≤ o.1) (h2 : o.1 < D.nP + D.k)
    (hn : o.2.1.length = D.nIdx (o.1 - D.nP))
    (hH : HoldsF (blockFrame D.nP D.k ps (D.holes ψ ps X) pre) o) :
    HoldsF (blockFrame D.nP D.k ps (D.holes ψ ps X') pre') o := by
  unfold HoldsF at hH ⊢
  rw [blockFrame_hole h1 h2] at hH ⊢
  exact holdsS_grow hkN hX hX' hle (o := (o.1 - D.nP, o.2)) ⟨by omega, hn⟩ hH

end LfpDatumS

end ConLeche.Model
