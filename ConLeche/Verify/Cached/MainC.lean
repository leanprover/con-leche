module

public import ConLeche.Model.Fold
import ConLeche.Cached.Decls
import ConLeche.Model.IndTier
import ConLeche.Model.DeclsRun
public section

/-!
# The capstone letters of the fold `checkDecls`

`checkDecls` (`ConLeche/Cached/Decls.lean`) is the declaration fold the binary's driver returns the
accept of (`checkDecls_of_jobs`) and the subject of the main theorem (`ConLeche.model_exists`,
`ConLeche/MainTheorem.lean`).  An accept of the fold is an accepting run, and the run carries the
graded model (`declsRun_model`, `ConLeche/Model/DeclsRun.lean`), so no constant of type `False` (or
`Empty`) is stored in what the fold accepts.  The letters are stated at every configuration in the
verified mode, the one the model covers.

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
variable {cfg : Config} (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
  {pins : List NatOpPinSet}

include hv ha

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_inv {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    FoldInv V env' := by
  obtain ⟨n, fe, r, rfl⟩ := checkDecls_run cfg h
  exact declsRun_model (V := V) hv ha (ConLeche.Model.indTier) r rfl ConLeche.Model.FoldInv.empty

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_sound {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    Nonempty (EnvModel V env') :=
  (checkDecls_inv hv ha h).nonempty

/-- **The fold's letter about `Empty`**: the checker, running a
validating mode, never accepts a stream in which some stored constant
has type `Empty`.  Hypotheses are input-level only. -/
theorem no_proof_of_Empty_cached (V : Type w) [SetTheory V]
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const emptyName [] → False :=
  (checkDecls_inv (V := V) hv ha h).no_Empty

/-- **The fold's letter about `False`** (task #181): the same letter at
the pinned `False` block — no hypothesis about how the stream declared
`False`.  The step the main corollary rests on is this at `.verified`. -/
theorem no_proof_of_False_cached (V : Type w) [SetTheory V]
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls cfg pins ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const falseName [] → False :=
  (checkDecls_inv (V := V) hv ha h).no_False

end ConLeche.Cached
