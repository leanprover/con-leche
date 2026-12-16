module

public import ConLeche.Semantics.EvalKit
public import ConLeche.SetModel.BasisTypes
import ConLeche.Kernel.Basis.Nat
import ConLeche.Kernel.Basis.Empty
import ConLeche.Kernel.Basis.False

@[expose] public section

/-!
# The pinned stored types of `Nat`, `Empty`, `False`, read (task NOTERM, L4; §5.2 (h))

One `eval` lemma per pinned stored type (`Kernel/Basis/{Nat,Empty,False}.lean`): at any level
valuation and any free- and bound-variable valuations, given the values of the constants the type
mentions, the type evaluates to its set (`SetModel/BasisTypes.lean`); and one grading lemma
(`WellDenoted`) each.  They replace `Semantics/BasisType.lean`'s `BConst.typeAV` spellings, the
`denote_*_type` readings of `Model/Basis{Empty,False,Blocks}.lean` and
`Model/BasisTypeOk.lean`'s `WellDenoted_bconst_type`.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche (Expr Name Level LevelParam BVarIdx push natName natZeroName natSuccName
  emptyName falseName natA natZeroA natSuccA natRecA emptyA emptyRecA falseA falseRecA)
open ConLeche.BasisDSL (uN)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}
  {σ : Nat → V} {ρ : BVarIdx → V}

/-! ## `Nat` -/

theorem eval_natA_type : eval M φ σ ρ natA.toConstantVal.type = (univ 1 : V) := rfl

theorem eval_natZeroA_type (hN : M natName [] = omega) :
    eval M φ σ ρ natZeroA.toConstantVal.type = (omega : V) := hN

theorem eval_natSuccA_type (hN : M natName [] = omega) :
    eval M φ σ ρ natSuccA.toConstantVal.type = natSuccTyV V := by
  simp only [natSuccA, ConstantInfo.toConstantVal, natT, BasisDSL.pi, BasisDSL.cnst, eval_forallE,
    eval_const, List.map_nil, hN]
  rfl

theorem eval_natRecA_type (hN : M natName [] = omega) (hZ : M natZeroName [] = natzero)
    (hS : M natSuccName [] = natSuccV V) :
    eval M φ σ ρ natRecA.toConstantVal.type = natRecTyV V (φ uN) := by
  simp only [natRecA, ConstantInfo.toConstantVal, natRecMotive, natRecSucc, natT, BasisDSL.piI,
    BasisDSL.pi, BasisDSL.cnst, BasisDSL.srt, BasisDSL.bv, eval_forallE, eval_app, eval_bvar,
    eval_const, eval_sort, push, List.map_nil, hN, hZ, hS]
  unfold natRecTyV natMotiveSpace
  refine piV_congr fun mot _ => piV_congr fun _ _ => ?_
  exact piV_ext (natStepSpace_eq_app V mot) fun _ _ => rfl

theorem WD_natA_type : WellDenoted M φ σ ρ natA.toConstantVal.type := by
  show WellDenoted M φ σ ρ (.sort (.succ .zero)); simp

theorem WD_natZeroA_type : WellDenoted M φ σ ρ natZeroA.toConstantVal.type := by
  show WellDenoted M φ σ ρ (.const natName []); simp

theorem WD_natSuccA_type (hN : M natName [] = omega) :
    WellDenoted M φ σ ρ natSuccA.toConstantVal.type := by
  show WellDenoted M φ σ ρ (.forallE (.const natName []) (.const natName []))
  rw [WD_forallE]
  simp only [eval_const, List.map_nil, hN]
  exact ⟨by simp, IsTy_omega, fun _ _ => by simp, fun _ _ => IsTy_omega⟩

theorem WD_natRecA_type (hN : M natName [] = omega) (hZ : M natZeroName [] = natzero)
    (hS : M natSuccName [] = natSuccV V) :
    WellDenoted M φ σ ρ natRecA.toConstantVal.type := by
  have hmot : ∀ ρ' : BVarIdx → V, WellDenoted M φ σ ρ'
      (.forallE (.const natName []) (.sort (.param uN))) ∧
      eval M φ σ ρ' (.forallE (.const natName []) (.sort (.param uN))) =
        natMotiveSpace V (φ uN) := by
    intro ρ'
    refine ⟨?_, by
      simp only [eval_forallE, eval_const, eval_sort, List.map_nil, Level.eval, hN]
      rfl⟩
    rw [WD_forallE]
    simp only [eval_const, List.map_nil, hN, eval_sort, Level.eval]
    exact ⟨by simp, IsTy_omega, fun _ _ => by simp, fun _ _ => IsTy_univ _⟩
  show WellDenoted M φ σ ρ (.forallE (.forallE (.const natName []) (.sort (.param uN)))
    (.forallE (.app (.bvar 0) (.const natZeroName []))
      (.forallE (.forallE (.const natName []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
        (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))))))
  rw [WD_forallE, (hmot ρ).2]
  refine ⟨(hmot ρ).1, IsTy_piV, fun mot hmotm => ?_, fun mot hmotm => IsTy_piV⟩
  have hAz : AppliesTo mot (natzero : V) := appliesTo_of_mem_piV hmotm IsTy_omega natzero_mem
  have hAn : ∀ n, n ∈ˢ (omega : V) → AppliesTo mot n := fun n hn =>
    appliesTo_of_mem_piV hmotm IsTy_omega hn
  have hTy : ∀ n, n ∈ˢ (omega : V) → IsTy (app mot n) := fun n hn =>
    IsTy_of_mem_univ (app_mem_piV hmotm hn)
  rw [WD_forallE]
  simp only [eval_app, eval_bvar, eval_const, List.map_nil, push, hZ]
  have hw0 : WellDenoted M φ σ (push mot ρ) (.app (.bvar 0) (.const natZeroName [])) := by
    rw [WD_app]
    simp only [eval_bvar, push, eval_const, List.map_nil, hZ]
    exact ⟨by simp, by simp, hAz⟩
  refine ⟨hw0, hTy _ natzero_mem, fun z _ => ?_, fun z _ => IsTy_piV⟩
  rw [WD_forallE]
  simp only [eval_forallE, eval_app, eval_bvar, eval_const, List.map_nil, push, hN, hS]
  refine ⟨?_, IsTy_piV, fun s _ => ?_, fun s _ => IsTy_piV⟩
  · rw [WD_forallE]
    simp only [eval_forallE, eval_app, eval_bvar, eval_const, List.map_nil, push, hN, hS]
    refine ⟨by simp, IsTy_omega, fun n hn => ?_, fun n hn => IsTy_piV⟩
    rw [WD_forallE]
    simp only [eval_app, eval_bvar, eval_const, List.map_nil, push, hS]
    have hsn : natsucc n ∈ˢ (omega : V) := natsucc_mem hn
    refine ⟨?_, hTy n hn, fun ih _ => ?_, fun ih _ => ?_⟩
    · rw [WD_app]; simp only [eval_bvar, push]; exact ⟨by simp, by simp, hAn n hn⟩
    · rw [WD_app, WD_app]
      simp only [eval_bvar, eval_const, eval_app, List.map_nil, push, hS]
      rw [natSuccV_app V hn]
      exact ⟨by simp, ⟨by simp, by simp,
        appliesTo_of_mem_piV (natSuccV_memV V) IsTy_omega hn⟩, hAn _ hsn⟩
    · rw [natSuccV_app V hn]; exact hTy _ hsn
  · rw [WD_forallE]
    simp only [eval_app, eval_bvar, eval_const, List.map_nil, push, hN]
    refine ⟨by simp, IsTy_omega, fun t ht => ?_, fun t ht => hTy t ht⟩
    rw [WD_app]; simp only [eval_bvar, push]; exact ⟨by simp, by simp, hAn t ht⟩

/-! ## `Empty` and `False` -/

theorem eval_emptyA_type : eval M φ σ ρ emptyA.toConstantVal.type = (univ 1 : V) := rfl

theorem eval_falseA_type : eval M φ σ ρ falseA.toConstantVal.type = (univ 0 : V) := rfl

/-- `Empty.rec`'s and `False.rec`'s stored types, over a former valued `∅`. -/
theorem eval_recEmpty_type {n : Name} (hE : M n [] = empty) :
    eval M φ σ ρ (.forallE (.forallE (.const n []) (.sort (.param uN)))
      (.forallE (.const n []) (.app (.bvar 1) (.bvar 0)))) = emptyRecTyV V (φ uN) := by
  simp only [eval_forallE, eval_const, eval_sort, eval_app, eval_bvar, push, List.map_nil,
    Level.eval, hE]
  rfl

theorem WD_recEmpty_type {n : Name} (hE : M n [] = empty) :
    WellDenoted M φ σ ρ (.forallE (.forallE (.const n []) (.sort (.param uN)))
      (.forallE (.const n []) (.app (.bvar 1) (.bvar 0)))) := by
  rw [WD_forallE, WD_forallE]
  simp only [eval_forallE, eval_const, List.map_nil, hE, eval_sort, Level.eval]
  refine ⟨⟨by simp, IsTy_empty, fun t ht => absurd ht (not_mem_empty t),
    fun t ht => absurd ht (not_mem_empty t)⟩, IsTy_piV, fun mot _ => ?_, fun _ _ => IsTy_piV⟩
  rw [WD_forallE]
  simp only [eval_const, List.map_nil, hE]
  exact ⟨by simp, IsTy_empty, fun t ht => absurd ht (not_mem_empty t),
    fun t ht => absurd ht (not_mem_empty t)⟩

theorem eval_emptyRecA_type (hE : M emptyName [] = empty) :
    eval M φ σ ρ emptyRecA.toConstantVal.type = emptyRecTyV V (φ uN) :=
  eval_recEmpty_type (n := emptyName) hE

theorem WD_emptyRecA_type (hE : M emptyName [] = empty) :
    WellDenoted M φ σ ρ emptyRecA.toConstantVal.type :=
  WD_recEmpty_type (n := emptyName) hE

theorem eval_falseRecA_type (hF : M falseName [] = empty) :
    eval M φ σ ρ falseRecA.toConstantVal.type = emptyRecTyV V (φ uN) :=
  eval_recEmpty_type (n := falseName) hF

theorem WD_falseRecA_type (hF : M falseName [] = empty) :
    WellDenoted M φ σ ρ falseRecA.toConstantVal.type :=
  WD_recEmpty_type (n := falseName) hF

end ConLeche.Sem
