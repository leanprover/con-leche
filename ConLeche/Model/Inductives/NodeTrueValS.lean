module

public import ConLeche.Model.Inductives.TargetNodeTie
public import ConLeche.Model.Env.LfpFormerS
import ConLeche.Model.Inductives.TargetNodeRb

public section

/-!
# The true valuation of a frame stack, at the member holes (task NOTERM, Gen bulk W12)

A node's true valuation (`nodeValS`, `TargetNodeTie.lean`) values every hole by its read-back
image at the prefix.  Below the frames (`l < ctx.hiAt 0`) the frame stack does not matter
(`nodeValS_below`), and a member hole `ctx.nP + m` holds the member's former at the block's own
levels applied to the prefix's parameters (`nodeValS_member`), which at a recorded block whose
parameters the prefix fits is the member's hole value at the carrier (`nodeValS_member_holeVal`,
`EnvModelS.former_app_eq`).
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

end ConLeche.Model
