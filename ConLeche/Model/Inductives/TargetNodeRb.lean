module

public import ConLeche.Verify.Inductives.NestNfScope
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Kernel.Inductives.RecCheck
public import ConLeche.Semantics.Eval

public section

/-!
# A node's key, READ BACK

The positivity walk keys a node by its instantiation in the walk's
representation (`PosTree.key`): the block's parameters at the variables
`0 ..< nP`, member `t`'s hole at `nP + t`, the `i`-th hole of the frames at
its occurrence (`occ.reverse[i]`) at `hiAt 0 + i`.  A recursor major
(`TargetMajor`) names the same instantiation CONCRETELY.  Every hole stands
for a WHOLE application — a member hole for the member at the block's own
levels applied to the block's parameters, a frame's hole for its group
member at the frame's key applied to the key's parameters, read back — so
the key READ BACK is the key with those applications substituted for the
holes: the kernel's own read-back (`nestHoleImg`, `nodeRb`), and the class
→ node relation (`NodeMajor`) is the recursor check's class match against
the read-back key: the major is a member of the node's group, its levels
and parameters match the key's per component (`ClassMatches`).

The read-back replaces every hole by a closed application, so a read-back key's value is the
key's own value at the replaced valuation (`eval_replaceFVars`, `eval_nodeRb`).
-/

namespace ConLeche.Model
open ConLeche.Sem SetTheory

open ConLeche (Env Expr Name Level NestCtx NestHole NestKey PosTree TargetMajor)

universe w

/-! ## The read-back, syntactically -/

/-- **A key's term read back** at its frame stack `occ`: every hole
replaced by the whole application it stands for (the kernel's
`nestHoleImg`). -/
@[expose] def nodeRb (ctx : NestCtx) (occ : List NestHole) (e : Expr) : Expr :=
  e.replaceFVars (ConLeche.nestHoleImg ctx occ)

/-- No hole's read-back below the parameters' range. -/
theorem nestHoleImg_none_of_lt {ctx : NestCtx} {i : Nat} (hi : i < ctx.nP) :
    ∀ prog : List NestHole, ConLeche.nestHoleImg ctx prog i = none
  | [] => by simp only [ConLeche.nestHoleImg]; rw [ite_eq_right (by omega)]
  | h :: prog => by
    simp only [ConLeche.nestHoleImg]
    rw [ite_eq_right (by simp [NestCtx.hiAt]; omega)]
    exact nestHoleImg_none_of_lt hi prog

/-- A hole's read-back does not see the frames above it. -/
theorem nestHoleImg_append {ctx : NestCtx} (X anc : List NestHole) {v : Nat}
    (hv : v < ctx.hiAt anc.length) :
    ConLeche.nestHoleImg ctx (X ++ anc) v = ConLeche.nestHoleImg ctx anc v := by
  induction X with
  | nil => rfl
  | cons h X ih =>
    simp only [List.cons_append, ConLeche.nestHoleImg]
    rw [ite_eq_right (by simp [NestCtx.hiAt, List.length_append] at hv ⊢; omega)]
    exact ih

/-- **A class matches an instantiation** (`targetClassMatch` passed over the verified
pure knot): levels up to `Level.isEquivList`, every
parameter defeq with the members abstracted, over the class's
recursor-prefix openers. -/
@[expose] def ClassMatches (envC : Env) (p : ConLeche.BlockShape)
    (formerTys : List Expr) (M : TargetMajor) (lvls : List Level) (eds : List Expr) : Prop :=
  ConLeche.targetClassMatch (ConLeche.pureOps .verified) envC p formerTys M.pfvs M.lvls M.ds
    lvls eds = .ok true

/-- **The class → node relation**: the (outside) major names a member of
the node's group and MATCHES the node's key read back, per component
(`ClassMatches`, ruling 2026-09-27). -/
@[expose] def NodeMajor (envC : Env) (p : ConLeche.BlockShape) (formerTys : List Expr)
    (ctx : NestCtx) (M : TargetMajor) (t : PosTree) : Prop :=
  M.member = none ∧ M.ind ∈ t.grp.map (·.1) ∧
    ClassMatches envC p formerTys M t.key.lvls (t.key.ds.map (nodeRb ctx t.occ))

/-! ## The read-back, on values -/

section Read

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The valuation a free-variable replacement reads at**: a replaced variable at its image's
value, the others as they are. -/
@[expose] noncomputable def replVal (M : Name → List Nat → V) (φ : Name → Nat)
    (f : Nat → Option Expr) (σ : Nat → V) : Nat → V :=
  fun l => match f l with
    | some x => eval M φ σ ρ₀ x
    | none => σ l

/-- **Replacing free variables by closed terms is a change of valuation.** -/
theorem eval_replaceFVars {f : Nat → Option Expr}
    (hf : ∀ i x, f i = some x → x.looseBVarsBounded 0 = true) (σ : Nat → V) :
    ∀ (e : Expr) (ρ : BVarIdx → V),
      eval M φ σ ρ (e.replaceFVars f) = eval M φ (replVal M φ f σ) ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro _; rfl
  | lit l => intro _; cases l <;> rfl
  | fvar i ty =>
    intro ρ
    simp only [ConLeche.Expr.replaceFVars, eval_fvar, replVal]
    cases h : f i with
    | none => rfl
    | some x => exact eval_closed (hf i x h) ρ ρ₀
  | app a b iha ihb => intro ρ; simp only [ConLeche.Expr.replaceFVars, eval_app, iha, ihb]
  | lam ty b iht ihb =>
    intro ρ; simp only [ConLeche.Expr.replaceFVars, eval_lam, iht]
    congr 1; funext x; exact ihb _
  | forallE ty b iht ihb =>
    intro ρ; simp only [ConLeche.Expr.replaceFVars, eval_forallE, iht]
    congr 1; funext x; exact ihb _
  | letE ty v b iht ihv ihb =>
    intro ρ; simp only [ConLeche.Expr.replaceFVars, eval_letE, ihv]; exact ihb _
  | proj s i e ih => intro ρ; simp only [ConLeche.Expr.replaceFVars, eval_proj, ih]

/-- **One read-back term, on values**: the read-back term's value is the term's own value at
the read-back's valuation (every hole at its image's value). -/
theorem eval_nodeRb {ctx : NestCtx} {occ : List NestHole}
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) (hsc : ConLeche.ProgScB ctx occ)
    (e : Expr) (σ : Nat → V) (ρ : BVarIdx → V) :
    eval M φ σ ρ (nodeRb ctx occ e) =
      eval M φ (replVal M φ (ConLeche.nestHoleImg ctx occ) σ) ρ e :=
  eval_replaceFVars (fun i x h => ((ConLeche.nestHoleImg_scb hpar occ hsc).1 i x h).2) σ e ρ

end Read

end ConLeche.Model
