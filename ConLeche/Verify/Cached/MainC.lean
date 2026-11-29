module

public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.IndTier
public import ConLeche.Model.DeclsRun
public section

/-!
# The capstone letters of the fold `checkDecls`

`checkDecls` (`ConLeche/Cached/Decls.lean`) is the declaration fold the binary's driver returns the
accept of (`checkDecls_of_jobs`) and the subject of the main theorem (`ConLeche.model_exists`,
`ConLeche/MainTheorem.lean`).  An accept of the fold is an accepting run, and the run carries the
graded model (`declsRun_model`, `ConLeche/Model/DeclsRun.lean`), so no constant of type `False` (or
`Empty`) is stored in what the fold accepts.  The letters are stated at `.verified`, the mode the model
covers.

**Task NOTERM**: the letters carry the Gen lane's two open premises (`hdef hnodes`), from
which `ConLeche.Model.indTier` (`ConLeche/Model/IndTier.lean`) gives the inductive tier's contract
(`IndTierS`, `ConLeche/Model/Fold.lean`), until they are proved.

**At every pin list** (task #304): the fold's pin-list parameter is
free in all three letters below (`checkDecls .verified pins maxNatSize ds`), because
nothing the model tier consumes reads which list the matched
`Nat.div`/`Nat.mod` variant came from.  The shipped binary's
statements are these at `pins := natOpPinSets`.
-/

namespace ConLeche.Cached

open ConLeche ConLeche.Semantics SetTheory ConLeche.SetModel
open ConLeche.Model (EnvModelS IndTierS FoldInvS FamParsDefLawS GenNodeListOpenS)

universe w
variable {V : Type w} [SetTheory V]
variable {pins : List NatOpPinSet}

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_inv (hdef : FamParsDefLawS V) (hnodes : GenNodeListOpenS V)
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls .verified pins maxNatSize ds = .ok env') :
    FoldInvS V env' := by
  obtain ⟨n, fe, r, rfl⟩ := checkDecls_run .verified h
  exact declsRun_model (V := V) (ConLeche.Model.indTier hdef hnodes) r rfl ConLeche.Model.FoldInvS.empty

/-- **Acceptance**: what the fold accepts carries the model. -/
theorem checkDecls_sound (hdef : FamParsDefLawS V) (hnodes : GenNodeListOpenS V)
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls .verified pins maxNatSize ds = .ok env') :
    Nonempty (EnvModelS V env') :=
  (checkDecls_inv hdef hnodes h).nonempty

/-- **The fold's letter about `Empty`**: the checker, running a
validating mode, never accepts a stream in which some stored constant
has type `Empty`.  Hypotheses are input-level only. -/
theorem no_proof_of_Empty_cached (V : Type w) [SetTheory V] (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V)
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls .verified pins maxNatSize ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const emptyName [] → False :=
  (checkDecls_inv hdef hnodes h).no_Empty

/-- **The fold's letter about `False`** (task #181): the same letter at
the pinned `False` block — no hypothesis about how the stream declared
`False`.  The step the main corollary rests on is this at `.verified`. -/
theorem no_proof_of_False_cached (V : Type w) [SetTheory V] (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V)
    {ds : Array Declaration} {env' : Env}
    (h : checkDecls .verified pins maxNatSize ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const falseName [] → False :=
  (checkDecls_inv hdef hnodes h).no_False

end ConLeche.Cached
