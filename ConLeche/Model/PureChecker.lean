module

public import ConLeche.IsModelWithAxioms
public import ConLeche.Cached.Decls
import ConLeche.Model.IsModelRename
import ConLeche.Verify.Cached.MainC
import ConLeche.Model.GoodPart
import ConLeche.Verify.AxiomRule
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain

public section

/-!
# The pure checker's main theorems

The checking function on parsed declarations, which every run of the binary calls: what
`checkDecls` accepts has a model in every set theory, and so has what `checkChallenge` accepts
with an accepted solution's declarations justifying the challenge's axioms.

Without `--allow-axioms` the model is one of all the declarations (`model_exists`).  With it the checker
accepts axioms it knows nothing about, and the theorem (`isModelWithAxioms_exists`) speaks of every
declaration all of whose axioms have a non-empty type in the model (`IsModelWithAxioms`,
`ConLeche/IsModelWithAxioms.lean`).

Each is a statement about the fold (`Model/Fold.lean`, `Model/GoodPart.lean`), read at the records:
every record is stored as it says (`PureRun.recordsStored`), and the bridge carries the model of the
environment to them (`isModel_of_agree`).  With a solution, see `Model/Solution.lean`.  The theorems
about the runs are in `ConLeche/MainTheorem.lean`.
-/

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkChallenge)

universe w

/-- **Every stream the checker accepts without allowing axioms has a model in every set theory.** -/
theorem model_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    (pins : List NatOpPinSet)
    (ds : Array Declaration)
    (accepted : (checkDecls cfg pins ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) := by
  cases h : checkDecls cfg pins ds with
  | error e => rw [h] at accepted; cases accepted
  | ok env =>
    obtain ⟨n, fe, r, -, rfl⟩ := Cached.checkDecls_run cfg h
    have run := (Cached.DeclsRun.pureRun hv r rfl Semantics.EnvWF.empty).1
    obtain ⟨⟨M, -, m, -, -, hag⟩, hnd⟩ := Cached.checkDecls_inv (V := V) hv ha h
    exact ⟨M, isModel_of_agree m (run.recordsStored hnd) hag⟩

/-- **Every stream the checker accepts, allowing axioms or not, has a model as far as its axioms
allow**: in every set theory there is a `model` in which every declaration holds whose non-standard
axioms all have non-empty types in it.  `pins` is any list of pin sets. -/
theorem isModelWithAxioms_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (pins : List NatOpPinSet)
    (ds : Array Declaration) (accepted : (checkDecls cfg pins ds).isOk) :
    ∃ model, IsModelWithAxioms V model (· ∈ ds.toList) := by
  cases ha : cfg.allowAxioms with
  | false =>
    obtain ⟨model, h⟩ := model_exists V cfg hv ha pins ds accepted
    exact ⟨model, fun d hd _ c hc => h c (mem_constantsOf.mpr ⟨d, hd, hc⟩)⟩
  | true =>
    cases h : checkDecls cfg pins ds with
    | error e => rw [h] at accepted; cases accepted
    | ok env =>
      obtain ⟨n, fe, r, hrule, rfl⟩ := Cached.checkDecls_run cfg h
      have run := (Cached.DeclsRun.pureRun hv r rfl Semantics.EnvWF.empty).1
      rw [ha] at run
      have once := Model.declared_once run
      obtain ⟨M, G, EG, runG, ⟨-, m, -, -, hag⟩, hG⟩ := Model.pureRun_withAxioms (V := V) run once
        fun d hd n hn hc => Verify.axiomRule_sound ha hrule once hc hd hn
      refine ⟨M, fun d hd hs c hc => ?_⟩
      exact isModel_of_agree m
        (runG.recordsStored ((runG.chain (Cached.PushChain.refl _)).2.2.1 List.nodup_nil)) hag c
        (mem_constantsOf.mpr ⟨d, hG d hd hs, hc⟩)

end ConLeche
