module

public import ConLeche.IsModelWithAxioms
public import ConLeche.Cached.Decls
import ConLeche.Model.IsModelRename
import ConLeche.Verify.Cached.MainC
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain

public section

/-!
# The pure checker's main theorems

The checking function on parsed declarations, which every run of the binary calls: what
`checkDecls` accepts has a model in every set theory, and so has what `checkChallenge` accepts
with an accepted solution's declarations justifying the challenge's axioms.

With `--allow-axioms` the checker accepts axioms it knows nothing about, and the theorem
(`model_exists_allowAxioms`) speaks of every prefix of the declarations whose non-standard axioms
have non-empty types in the model.  The model chooses each such axiom's value, so a second axiom
that describes the first one may be false in it: of `axiom n : Nat` and `axiom h : n = 5` nothing is
claimed from `h` on.  An axiom with a property is better declared at a subtype,
`axiom x : {n : Nat // n = 5}`.  The type of `sorryAx` is empty in every model, so nothing is
claimed from its declaration on.  Without the flag the only such axiom an accepted stream declares is
`sorryAx`, which is not installed, and the model is one of all the declarations (`model_exists`).

Both are one statement about the fold (`Cached.checkDecls_models`), read at the records: every
record is stored as it says (`PureRun.recordsStored`), and the bridge carries the model of the
environment to them (`isModel_of_agree`).  With a solution, see `Model/Solution.lean`.  The theorems
about the runs are in `ConLeche/MainTheorem.lean`.
-/

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkChallenge)

universe w

/-- **One model for every prefix whose axioms' types are non-empty in it**; without `allowAxioms`,
for every prefix. -/
theorem checkDecls_isModel (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (pins : List NatOpPinSet)
    (ds : Array Declaration) (accepted : (checkDecls cfg pins ds).isOk) :
    ∃ model, ∀ ds', ds' <+: ds.toList →
      (cfg.allowAxioms = true → ∀ a ∈ nonStdAxioms ds', Satisfiable model a) →
      IsModel V model (· ∈ constantsOf ds') := by
  cases h : checkDecls cfg pins ds with
  | error e => rw [h] at accepted; cases accepted
  | ok env =>
    obtain ⟨model, hM⟩ := Cached.checkDecls_models hv V h
    refine ⟨model, fun ds' hp hne => ?_⟩
    obtain ⟨E, run, -, -, m, -, -, hag⟩ := hM ds' hp hne
    exact isModel_of_agree m
      (run.recordsStored ((run.chain (Cached.PushChain.refl _)).2.2.1 List.nodup_nil)) hag

/-- **Every stream the checker accepts, allowing axioms or not, has a model as far as its
non-standard axioms' types are non-empty in it.** -/
theorem model_exists_allowAxioms (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (pins : List NatOpPinSet)
    (ds : Array Declaration) (accepted : (checkDecls cfg pins ds).isOk) :
    ∃ model, ∀ ds', ds' <+: ds.toList →
      (∀ a ∈ nonStdAxioms ds', Satisfiable model a) →
      IsModel V model (· ∈ constantsOf ds') :=
  have ⟨model, h⟩ := checkDecls_isModel V cfg hv pins ds accepted
  ⟨model, fun ds' hp hne => h ds' hp fun _ => hne⟩

/-- **Every stream the checker accepts without allowing axioms has a model in every set theory.** -/
theorem model_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    (pins : List NatOpPinSet)
    (ds : Array Declaration)
    (accepted : (checkDecls cfg pins ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) :=
  have ⟨model, h⟩ := checkDecls_isModel V cfg hv pins ds accepted
  ⟨model, h ds.toList (List.prefix_refl _) fun h => by simp [ha] at h⟩

end ConLeche
