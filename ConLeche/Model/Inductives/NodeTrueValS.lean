module

public import ConLeche.Model.Inductives.TargetNodeTie
public import ConLeche.Model.Env.LfpFormerS
public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Verify.Inductives.PosKeyLeaves
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Inductives.ContAccS

public section

/-!
# The true valuation of a frame stack, at the member holes (task NOTERM, Gen bulk W12)

A node's true valuation (`nodeValS`, `TargetNodeTie.lean`) values every hole by its read-back
image at the prefix.  Below the frames (`l < ctx.hiAt 0`) the frame stack does not matter
(`nodeValS_below`), and a member hole `ctx.nP + m` holds the member's former at the block's own
levels applied to the prefix's parameters (`nodeValS_member`), which at a recorded block whose
parameters the prefix fits is the member's hole value at the carrier (`nodeValS_member_holeVal`,
`EnvModelS.former_app_eq`).

**The stack's leaves, placed** (`StackPlacedS`): every leaf a frame stack provides
(`StackLeaf`, `Verify/Inductives/PosKeyLeaves.lean`) has its true value in its graded type.  A
listed node's key (`NodeLeafOk`, `posD_leafOk`) is then placed at its true valuation
(`nodeKeyPlacedS_of_stack`), the form the admissible frames' `top` and the walk's monotonicity
read (`NodeKeyPlacedS`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **Below the frames the stack does not matter.** -/
theorem nodeValS_below (M : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) (xs : List V) {l : Nat} (hl : l < ctx.hiAt 0) :
    nodeValS M ψ ctx prog xs l = nodeValS M ψ ctx [] xs l := by
  unfold nodeValS replVal
  have := nestHoleImg_append (ctx := ctx) prog [] (v := l) (by simpa using hl)
  rw [List.append_nil] at this
  rw [this]

/-- **A member hole's true value**: the member's former at the block's own levels applied to the
prefix's parameters (the canonical parameters are the variables `0 ..< nP`). -/
theorem nodeValS_member (M : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) (xs : List V)
    (hpar : ∀ (i : Nat) (x : Expr), ctx.params[i]? = some x → ∃ ty, x = .fvar i ty)
    (hplen : ctx.params.length = ctx.nP) (hxs : ctx.nP ≤ xs.length) {m : Nat}
    (hm : m < ctx.names.length) :
    nodeValS M ψ ctx prog xs (ctx.nP + m) =
      appList (M (ctx.names.getD m .anonymous) (ctx.lps.map ψ)) (xs.take ctx.nP) := by
  have hl : ctx.nP + m < ctx.hiAt 0 := by simp only [NestCtx.hiAt]; omega
  rw [nodeValS_below M ψ ctx prog xs hl]
  unfold nodeValS replVal
  simp only [ConLeche.nestHoleImg]
  rw [ite_eq_left (⟨by omega, hl⟩ : ctx.nP ≤ ctx.nP + m ∧ ctx.nP + m < ctx.hiAt 0),
    show ctx.nP + m - ctx.nP = m by omega]
  simp only
  rw [eval_mkAppN, eval_const, List.map_map]
  have hlv : (Level.eval ψ ∘ Level.param) = ψ := rfl
  rw [hlv, appList]
  have hps : ctx.params.map (eval M ψ (prefixVal xs) ρ₀) = xs.take ctx.nP := by
    refine List.ext_getElem (by simp [hplen]; omega) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_take]
    obtain ⟨ty, he⟩ := hpar i _ (List.getElem?_eq_getElem (by simpa using h1))
    rw [he, eval_fvar]
    simp only [prefixVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show i < xs.length by simp at h1; omega), Option.getD_some]
  rw [← hps, List.foldl_map]

/-- **A member hole's true value is its hole value at the carrier** (`former_app_eq`): at a
recorded block whose `m`-th member is the context's, at the block's level values and fitting
parameters. -/
theorem nodeValS_member_holeVal {env : Env} (m₀ : EnvModelS V env) {DB : LfpDatumS V}
    (hDB : DB ∈ m₀.lfpBlocks) (ψ : Name → Nat) (ctx : NestCtx) (prog : List NestHole)
    (xs : List V)
    (hpar : ∀ (i : Nat) (x : Expr), ctx.params[i]? = some x → ∃ ty, x = .fvar i ty)
    (hplen : ctx.params.length = ctx.nP) (hxs : ctx.nP ≤ xs.length) {m : Nat}
    (hm : m < ctx.names.length) (hmk : m < DB.k)
    (hname : ctx.names.getD m .anonymous = DB.member m) (hlps : ctx.lps = DB.lps)
    (hfit : FitsS (DB.params ψ) (xs.take ctx.nP)) :
    nodeValS m₀.M ψ ctx prog xs (ctx.nP + m) =
      DB.holeVal ψ (xs.take ctx.nP) (DB.carrier ψ (xs.take ctx.nP)) m := by
  rw [nodeValS_member m₀.M ψ ctx prog xs hpar hplen hxs hm, hname, hlps]
  exact m₀.former_app_eq hDB hmk hfit

/-- **Every leaf of the frame stack `prog` is placed at the stack's true valuation.** -/
@[expose] def StackPlacedS (M : Name → List Nat → V) (ψ : Name → Nat) (ops : ConLeche.CheckerOps
    ConLeche.CheckM) (env : Env) (ctx : NestCtx) (prog : List NestHole) (xs : List V) : Prop :=
  ∀ l, ConLeche.StackLeaf ops env ctx prog l →
    nodeValS M ψ ctx prog xs l.1 ∈ˢ eval M ψ (nodeValS M ψ ctx prog xs) ρ₀ l.2 ∧
      WellDenotedTy M ψ (nodeValS M ψ ctx prog xs) ρ₀ l.2

/-- **A listed node's key is placed at its true valuation** from its stack's leaves: the key's
leaves are the stack's (`NodeLeafOk`), placed at the true valuation of the stack its frame is
derived under, which agrees with its own true valuation below that stack's holes (a cache hit's
key is below every frame hole, `nodeValS_below`). -/
theorem nodeKeyPlacedS_of_stack {M : Name → List Nat → V} {ψ : Name → Nat}
    {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx} {xs : List V}
    {t : ConLeche.PosTree} (hL : ConLeche.NodeLeafOk ops env ctx t)
    (hanc : t.anc = t.occ ∨ t.anc = [])
    (hsc : ∀ x ∈ t.key.ds, Expr.WScoped (ctx.hiAt t.anc.length) x)
    (hP : StackPlacedS M ψ ops env ctx t.anc xs) :
    NodeKeyPlacedS M ψ t (nodeValS M ψ ctx t.occ xs) := by
  have hag : ∀ l, l < ctx.hiAt t.anc.length →
      nodeValS M ψ ctx t.anc xs l = nodeValS M ψ ctx t.occ xs l := by
    intro l hl
    rcases hanc with h | h
    · rw [h]
    · rw [h] at hl ⊢
      exact (nodeValS_below M ψ ctx t.occ xs hl).symm
  intro x hx
  exact FvarsOk.congr_σS hag (hsc x hx) fun l hl => hP l (hL.2 x hx l hl)

end ConLeche.Model
