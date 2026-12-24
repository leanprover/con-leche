module

public import ConLeche.Model.Fold
public import ConLeche.Cached.Decls
import ConLeche.Model.IndTier
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain
public section

/-!
# The capstone letters of the fold `checkDecls`

`checkDecls` (`ConLeche/Cached/Decls.lean`) is the declaration fold the binary's driver returns the
accept of (`checkDecls_of_jobs`) and the subject of the main theorem (`ConLeche.model_exists`,
`ConLeche/MainTheorem.lean`).  An accept of the fold is an accepting run, and the run carries the
graded model: the run is one of the pure fold (`DeclsRun.pureRun`), along which every model extends
(`pureRun_models`, `ConLeche/Model/Fold.lean`).  Where axioms are allowed the model is one of the
prefixes whose non-standard axioms have non-empty types in it (`checkDecls_models`); where they are
not, it is one of all that is stored, and no constant of type `False` (or `Empty`) is.  The letters
are stated in the verified mode, the one the model covers.

The inductive tier's contract is `ConLeche.Model.indTier` (`ConLeche/Model/IndTier.lean`).

**At every pin list** (task #304): the fold's pin-list parameter is
free in all three letters below (`checkDecls cfg pins ds`), because
nothing the model tier consumes reads which list the matched
`Nat.div`/`Nat.mod` variant came from.  The shipped binary's
statements are these at `pins := natOpPinSets`.
-/

namespace ConLeche.Cached

open ConLeche ConLeche.Semantics SetTheory ConLeche.SetModel
open ConLeche.Model (EnvModel IndTier FoldInv)

universe w
variable {V : Type w} [SetTheory V]
variable {cfg : Config} (hv : cfg.mode = .verified) {pins : List NatOpPinSet}

include hv

/-- **Acceptance, axioms allowed or not**: one `M` is the model of every prefix of the accepted
records whose non-standard axioms have non-empty types in `M`; where axioms are not allowed, of
every prefix. -/
theorem checkDecls_models (V : Type w) [SetTheory V] {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    ∃ M : Name → List Nat → V, ∀ ds', ds' <+: ds.toList →
      (cfg.allowAxioms = true → ∀ a ∈ nonStdAxioms ds', Satisfiable M a) →
      ∃ E, PureRun cfg.allowAxioms pins ds' Env.empty E ∧ (ds' = ds.toList → E = env') ∧
        FoldInv V E M := by
  obtain ⟨n, fe, r, -, rfl⟩ := checkDecls_run cfg h
  obtain ⟨M, -, hM⟩ := ConLeche.Model.pureRun_models (V := V) ConLeche.Model.indTier
    (DeclsRun.pureRun hv r rfl EnvWF.empty).1 ConLeche.Model.FoldInv.empty
  exact ⟨M, hM⟩

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_inv (ha : cfg.allowAxioms = false) {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    (∃ M : Name → List Nat → V, FoldInv V env' M) ∧ (env'.consts.map (·.name)).Nodup := by
  obtain ⟨M, hM⟩ := checkDecls_models hv V h
  obtain ⟨E, run, hE, hinv⟩ := hM ds.toList (List.prefix_refl _) (by simp [ha])
  obtain rfl := hE rfl
  exact ⟨⟨M, hinv⟩, (run.chain (PushChain.refl _)).2.2.1 List.nodup_nil⟩

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_sound (ha : cfg.allowAxioms = false) {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    Nonempty (EnvModel V env') :=
  (checkDecls_inv hv ha h).1.elim fun _ h => h.nonempty

/-- **The fold's letter about `Empty`**: the checker, running a
validating mode, never accepts a stream in which some stored constant
has type `Empty`.  Hypotheses are input-level only. -/
theorem no_proof_of_Empty_cached (ha : cfg.allowAxioms = false) (V : Type w) [SetTheory V]
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const emptyName [] → False :=
  have ⟨⟨_, hinv⟩, hnd⟩ := checkDecls_inv (V := V) hv ha h
  hinv.no_Empty hnd

/-- **The fold's letter about `False`** (task #181): the same letter at
the pinned `False` block — no hypothesis about how the stream declared
`False`.  The step the main corollary rests on is this at `.verified`. -/
theorem no_proof_of_False_cached (ha : cfg.allowAxioms = false) (V : Type w) [SetTheory V]
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const falseName [] → False :=
  have ⟨⟨_, hinv⟩, hnd⟩ := checkDecls_inv (V := V) hv ha h
  hinv.no_False hnd

end ConLeche.Cached
