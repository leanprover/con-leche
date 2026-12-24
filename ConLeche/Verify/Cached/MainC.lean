module

import ConLeche.Semantics.DeclWF
public import ConLeche.Model.Fold
import ConLeche.Cached.Decls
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
(`pureRun_model`, `ConLeche/Model/Fold.lean`), and no constant of type `False` (or `Empty`) is
stored.  The letters are stated in the verified mode, the one the model covers, and where no axioms
are allowed; for a run that allows them see `ConLeche/Model/GoodPart.lean`.

The inductive tier's contract is `ConLeche.Model.indTier` (`ConLeche/Model/IndTier.lean`).

**At every pin list** (task #304): the fold's pin-list parameter is
free in all three letters below (`checkDecls cfg pins ds`), because
nothing the model tier consumes reads which list the matched
`Nat.div`/`Nat.mod` variant came from.  The shipped binary's
statements are these at `pins := natOpPinSets`.
-/

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche ConLeche.Semantics SetTheory ConLeche.SetModel
open ConLeche.Model (EnvModel IndTier lim FoldInv)

universe w
variable {V : Type w} [SetTheory V]
variable {cfg : Config} (hv : cfg.mode = .verified) {pins : List NatOpPinSet}

include hv

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_inv (ha : cfg.allowAxioms = false) {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    (∃ M : Name → List Nat → V, FoldInv V env' M) ∧ (env'.consts.map (·.name)).Nodup := by
  obtain ⟨n, fe, r, -, rfl⟩ := checkDecls_run cfg h
  have run := (DeclsRun.pureRun hv r rfl EnvWF.empty).1
  rw [ha] at run
  obtain ⟨M, -, hM⟩ := ConLeche.Model.pureRun_model (V := V) ConLeche.Model.indTier run
    ConLeche.Model.FoldInv.empty
  exact ⟨⟨M, hM⟩, (run.chain (PushChain.refl _)).2.2.1 List.nodup_nil⟩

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
