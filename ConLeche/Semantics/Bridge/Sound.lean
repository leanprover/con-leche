module

public import ConLeche.Semantics.Inductives.DeclBlock
public import ConLeche.Semantics.DeclRun
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Semantics.Bridge.DeclRun

@[expose] public section

/-!
# The assembly (#148): the RUN bridge

`checkDecl` → `DeclRun` by dispatch, off no invariant at all.  The
inductive arm, at k members and at every name (a pinned basis block included), is recorded as
`DeclBlockRun`
(`DeclIndRunDispatchK`), the dispatch the fold (`Model/Fold.lean`)
takes.
-/

namespace ConLeche.Semantics

variable {lim : Nat}
open ConLeche.Verify

variable {allow : Bool} {pins : List NatOpPinSet}

/-- **The `.indDecl` dispatch at the run level, at k members**: the
kernel's own case split (`readBlock`), with the uniform arm recorded
as the k-ary run `DeclBlockRun` (`Semantics/Inductives/DeclBlock.lean`)
at any number of members, nested blocks included.  A block `readBlock`
cannot read never installs (its error is the check's), so its arm is
`False`. -/
def DeclIndRunDispatchK (lim : Nat) (env : Env)
    (block : List ConstantInfo) (nP : Nat) (env₂ : Env) : Prop :=
  match ConLeche.readBlock nP block with
  | .ok p => BlockRun lim env block p env₂
  | .error _ => False

/-- **The RUN bridge**: `checkDecl` → `DeclRun`, with the
uniform arm recorded as `BlockRun` (`blockRun_of`).  The run
relation records the recursor stage as one opaque conjunct
(`checkBlockRec … = .ok rs`). -/
theorem checkDeclRun_ofEnvFactsK {env env₂ : Env}
    {d : Declaration}
    (h : checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env d = .ok env₂) :
    DeclRun lim (DeclIndRunDispatchK lim env) allow env d env₂ :=
  checkDeclRun_of
    (fun {block nP} hh => by
      simp only [checkDeclKind] at hh
      rw [DeclIndRunDispatchK]
      -- the declared parameter count (task #228): a run that reached
      -- the dispatch passed the guard
      by_cases hok : indParamsOk nP block = true
      · rw [ite_eq_left hok] at hh
        revert hh
        cases hdf : readBlock nP block with
        | ok p =>
          intro hh
          -- the ι reading rule (`blockReadsOk`) runs after the block's install and returns it
          cases hcb : checkBlock (pureOps (.verified lim)) env block p with
          | error e =>
            simp only [hcb, bind, Except.bind] at hh
            exact nomatch hh
          | ok env' =>
            simp only [hcb, bind, Except.bind] at hh
            cases hb : blockReadsOk env'.find? p with
            | error e => simp only [hb] at hh; exact nomatch hh
            | ok u =>
              simp only [hb, pure, Except.pure, Except.ok.injEq] at hh
              subst hh
              exact blockRun_of (ConLeche.readBlock_declared hdf) hcb
        | error e =>
          intro hh
          exact nomatch hh
      · rw [ite_eq_right hok] at hh
        exact nomatch hh) h

end ConLeche.Semantics
