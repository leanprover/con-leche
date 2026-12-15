module

public import ConLeche.Model.Env.EnvModel

public section

/-!
# The generated recursor stage on values (task NOTERM, wave B, L5 Gen)

The recursors' stage of the uniform block install, with set-valued leaves.  The old stage
(`GenRecFinal.genRecStage` over `BlockRecData.blockRecStaged_dataR`,
`BlockRecAssembly.blockRecStaged_runR`) installs a Term leaf per recursor — the projection of a
Σ'-chain CHOICE of a tuple satisfying the spelled ι equations (`blockRecAV`) — and proves the
family premise `BlockRecPre` (types formed, equations truth values and graded, a candidate
tuple: `genRecPre_hCand` through the graph producer `graphRecPre_coreR`).
* there is no equation list (`iotaEqsAV`, `blockRecEqs`, `heqB`, `heqP`, `hEq`), no chain
  frame (`chainFrame`, `liftEsK`, `interp_Rb_chain`), no leaf closedness or parameter footprint
  (`BlockRecLeafOk.closed`/`par`/`wd`);
* the stage's obligation is `BlockRecStaged`: a model at the recursors' environment agreeing
  with the old one on its names (the old third clause, `denote` stability, is `eval_congr_M`);
* the generic stage is `blockRecStagedS_of`: the old constants' laws cross by `AgreeOn`, each
  new constant is a recursor whose type law is given, and the value laws and block records
  at the new model are given (deviation 2 of wave A: the transports are the installs').
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The recursors' model -/

/-- **The model after the recursors' cons**: the recursors' leaves `L` at their names, the
old model elsewhere. -/
@[expose] noncomputable def recConsM (M : Name → List Nat → V) (names : List Name)
    (L : Name → List Nat → V) : Name → List Nat → V :=
  open Classical in fun n => if n ∈ names then L n else M n

omit [SetTheory V] in
theorem recConsM_of_notin {M : Name → List Nat → V} {names : List Name}
    {L : Name → List Nat → V} {n : Name} (h : n ∉ names) : recConsM M names L n = M n := by
  simp [recConsM, h]

omit [SetTheory V] in
theorem recConsM_of_mem {M : Name → List Nat → V} {names : List Name}
    {L : Name → List Nat → V} {n : Name} (h : n ∈ names) : recConsM M names L n = L n := by
  simp [recConsM, h]

omit [SetTheory V] in
/-- The new model agrees with the old on every name the old environment stores, the recursors'
names being fresh there. -/
theorem agreeOn_recConsM {env : Env} {M : Name → List Nat → V} {names : List Name}
    {L : Name → List Nat → V} (hfresh : ∀ n ∈ names, env.find? n = none) :
    AgreeOn env M (recConsM M names L) := by
  intro n hn
  refine (recConsM_of_notin fun hmem => ?_).symm
  rw [hfresh n hmem] at hn; exact nomatch hn

/-! ## 2. The stage's obligation and the generic stage -/

/-- **What the recursors' stage owes the tables' stage** (`BlockRecStagedAt` on values): a
model at the post-recursor environment agreeing with the pre-recursor model on its names, the
pre-recursor constants still found, the recorded blocks kept.  The old third clause (`denote`
stability on pre-recursor-bounded expressions) is `eval_congr_M` at the agreement. -/
@[expose] def BlockRecStaged (envC env₃ : Env) (mC : EnvModel V envC) : Prop :=
  ∃ m' : EnvModel V env₃, AgreeOn envC mC.M m'.M ∧
    (∀ (n : Name) (c : ConstantInfo), envC.find? n = some c → env₃.find? n = some c) ∧
    m'.lfpBlocks = mC.lfpBlocks

/-- **The generic recursors' stage** (`blockRecStaged_of` on values): the old constants' type,
definition and constructor-arity laws cross by the agreement (`eval_congr_M`, `WD_congr_M`, the
stored terms resolve in `envC`); every new constant is a recursor whose type law holds at the
new model; the value laws and the recorded blocks' clauses at the new model are given. -/
theorem blockRecStagedS_of {envC env₃ : Env} (mC : EnvModel V envC) (hwf : ConLeche.EnvWF env₃)
    (hfind : ∀ (n : Name) (c : ConstantInfo), envC.find? n = some c → env₃.find? n = some c)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    (hnew : ∀ n ci, env₃.find? n = some ci → envC.find? n = none →
      (∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules) ∧
      ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
        WellDenotedTy M' (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
            ci.toConstantVal.type ∧
          M' n vals ∈ˢ eval M' (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
            ci.toConstantVal.type)
    (hlaws : EnvLaws V env₃ M') (hlfp : ∀ D ∈ mC.lfpBlocks, LfpOk env₃ M' D) :
    BlockRecStaged envC env₃ mC := by
  refine ⟨⟨hwf, M', ?_, ?_, ?_, hlaws, mC.lfpBlocks, hlfp⟩, hag, hfind, rfl⟩
  · intro n ci hf vals hlen
    cases hC : envC.find? n with
    | none => exact (hnew n ci hf hC).2 vals hlen
    | some ci' =>
      obtain rfl : ci' = ci := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      obtain ⟨-, -, hcr, -, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨⟨hwd, hty⟩, hmem⟩ := mC.const_ty n ci' hC vals hlen
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
      · rw [← eval_congr_M hag ρ₀ hcr]; exact hty
      · rw [← eval_congr_M hag ρ₀ hcr, ← hag n hn]; exact hmem
  · intro n cv value hint hf vals
    cases hC : envC.find? n with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew n _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .defnInfo cv value hint := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      obtain ⟨-, -, -, -, hd, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
      obtain ⟨heq, hwd⟩ := mC.defn n cv value hint hC vals
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      exact ⟨by rw [← hag n hn, heq, eval_congr_M hag ρ₀ hcr], (WD_congr_M hag ρ₀ hcr).mp hwd⟩
  · intro n cv nP nF T hf vals hlen
    cases hC : envC.find? n with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew n _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .ctorInfo cv nP nF T := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      rw [← hag n hn]
      exact mC.ctor_arity n cv nP nF T hC vals hlen

end ConLeche.Model
