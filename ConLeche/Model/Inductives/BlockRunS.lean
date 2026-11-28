module

public import ConLeche.Model.Inductives.BlockReadS
public import ConLeche.Kernel.Inductives.BlockInstall
public import ConLeche.Model.Inductives.FixTeleS

public section

/-!
# A uniform block's value datum, at its check's run (task NOTERM, L5 Block install)

The arguments of `BlockDataS.ofStored` (`BlockReadS.lean`) read off the block's recognised shape
`p` (the `BlockShape` the formers' check completes, `checkBlockInds`) and the index sorts the
check infers (`BlockIdxSortsRun`'s `isorts`), positionally:

* member `c` is `blkMem p c`, its former type the one the check reads (`cvT`, at its telescope;
  the stored, declared type reads like it, `MemberAt`);
* constructor `j` of member `c` is `blkCtor p c j` (its stored constant and field count);
* its crest is the canonical one (`nestCanonCrest` at the block's own levels: the parameters at the
  canonical variables `0 ..< nP`, every member application at its hole `nP + m`), its result
  indices the arguments of the crest's body;
* a member's index-tuple universe is the join of its index binders' sorts, read at the block's
  level parameters only (`restrictLv`, so the datum is level-local whatever the sorts mention).

`BlockDataS.ofRun` is the datum every part of the block install's proof is stated over.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env Expr Name Level ConstantVal BlockShape MemberShape)

universe w

variable {V : Type w} [SetTheory V]

/-- Member `c` of a block shape. -/
@[expose] def blkMem (p : BlockShape) (c : Nat) : MemberShape := p.members.getD c default

/-- Constructor `j` of member `c`: its constant and its field count. -/
@[expose] def blkCtor (p : BlockShape) (c j : Nat) : ConstantVal × Nat :=
  (blkMem p c).ctors.getD j default

/-- A level assignment read at the given parameters only (every other name at `0`). -/
@[expose] def restrictLv (lps : List Name) (ψ : Name → Nat) : Name → Nat :=
  fun n => if n ∈ lps then ψ n else 0

/-- The canonical crest of constructor `j` of member `c` (`nestCanonCrest` at the block's own
levels). -/
@[expose] def blkCrest (p : BlockShape) (c j : Nat) : Expr :=
  (ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type).getD
    default

/-- The result indices of constructor `j` of member `c`: the arguments of its crest's body. -/
@[expose] def blkIdxArgs (p : BlockShape) (c j : Nat) : List Expr :=
  (piBody (blkCtor p c j).2 (blkCrest p c j)).getAppArgs

/-- **A uniform block's value datum at its run** (see the module docstring). -/
@[expose] noncomputable def BlockDataS.ofRun (M₀ : Name → List Nat → V) (p : BlockShape)
    (isorts : List (List Level)) : BlockDataS V :=
  BlockDataS.ofStored M₀ p.memberNames p.lps p.k p.nP p.resSort (fun c => (blkMem p c).nIdx)
    (fun c => (blkMem p c).cvT.type)
    (fun c ψ => idxUnivS (restrictLv p.lps ψ) (isorts.getD c []))
    (fun c => (blkMem p c).ctors.length) (fun c j => (blkCtor p c j).1.name)
    (fun c j => (blkCtor p c j).2) (blkCrest p) (blkIdxArgs p)

theorem restrictLv_congr {lps : List Name} {ψ ψ' : Name → Nat} (h : ∀ q ∈ lps, ψ q = ψ' q) :
    restrictLv lps ψ = restrictLv lps ψ' := by
  funext n
  unfold restrictLv
  by_cases hn : n ∈ lps
  · simp only [hn, ↓reduceIte]; exact h n hn
  · simp only [hn, ↓reduceIte]

/-- The index-tuple universe of the run's datum reads only the block's level parameters. -/
theorem ofRun_u_local (p : BlockShape) (isorts : List (List Level)) (c : Nat)
    (ψ ψ' : Name → Nat) (h : ∀ q ∈ p.lps, ψ q = ψ' q) :
    idxUnivS (restrictLv p.lps ψ) (isorts.getD c []) =
      idxUnivS (restrictLv p.lps ψ') (isorts.getD c []) := by
  rw [restrictLv_congr h]

end ConLeche.Model
