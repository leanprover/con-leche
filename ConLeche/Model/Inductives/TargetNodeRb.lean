module

import ConLeche.Verify.Inductives.NestCallSyn
public import ConLeche.Verify.Inductives.NestNfScope
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Kernel.Inductives.RecCheck
public import ConLeche.Verify.Denote.ErasedEq
public import ConLeche.Semantics.EvalKit
import ConLeche.Model.Inductives.GenFrameS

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

The read-back is ONE parallel substitution up to the variables'
annotations (`nodeRb_erasedEq_substFvars`: parameters to themselves, holes
to their applications, `nodeImg`), whose images all read at one depth
`rP ≥ nP` (a recursor's prefix); so a read-back key's reading is the key's
own value at the substituted valuation (`eval_substFvars`, `eval_erasedEq`):
`eval_nodeRb`, `map_eval_nodeRb`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.Verify SetTheory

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

/-- **The read-back's images**, as one substitution: a parameter variable
stays (annotated `Sort 0`), a hole its application. -/
@[expose] def nodeImg (ctx : NestCtx) (occ : List NestHole) (i : Nat) : Expr :=
  if i < ctx.nP then .fvar i (.sort .zero) else (ConLeche.nestHoleImg ctx occ i).getD default

/-- **The read-back is one parallel substitution**, up to the variables'
annotations, below the frame stack's holes. -/
theorem nodeRb_erasedEq_substFvars {ctx : NestCtx} {occ : List NestHole} {D : Nat}
    {x : Expr} (hx : x.fvarsBelow (ctx.hiAt occ.length)) :
    Expr.ErasedEq (nodeRb ctx occ x) (Expr.substFvars (ctx.hiAt occ.length) D (nodeImg ctx occ) x) := by
  refine Expr.replaceFVars_erasedEq_substFvars (fun v hv ty => ?_) x hx
  by_cases h1 : v < ctx.nP
  · rw [nestHoleImg_none_of_lt h1]
    simp only [nodeImg, ite_eq_left h1, Option.getD_none]
    simp [Expr.ErasedEq]
  · obtain ⟨e, he⟩ := ConLeche.nestHoleImg_isSome (Nat.le_of_not_lt h1) occ hv
    simp only [nodeImg, ite_eq_right h1, he, Option.getD_some]
    exact Expr.ErasedEq.rfl _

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

/-- **The images are closed**: a parameter variable, or an application mentioning only the
canonical parameters. -/
theorem nodeImg_closed {ctx : NestCtx} {occ : List NestHole}
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) (hsc : ConLeche.ProgScB ctx occ) :
    ∀ i, i < ctx.hiAt occ.length → ConLeche.ScB ctx.nP (nodeImg ctx occ i) := by
  intro i hi
  unfold nodeImg
  split
  · rename_i h1
    exact ConLeche.ScB.fvar h1 (ConLeche.ScB.sort i _)
  · rename_i h1
    obtain ⟨e, he⟩ := ConLeche.nestHoleImg_isSome (Nat.le_of_not_lt h1) occ hi
    rw [he, Option.getD_some]
    exact (ConLeche.nestHoleImg_scb hpar occ hsc).1 i e he

/-- **One read-back term, on values**: below the stack's holes, the read-back term's value is
the term's own value at the substituted valuation (`substFvarsVal`: the parameters and holes at
their images' values). -/
theorem eval_nodeRb {ctx : NestCtx} {occ : List NestHole}
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) (hsc : ConLeche.ProgScB ctx occ)
    {e : Expr} (he : e.fvarsBelow (ctx.hiAt occ.length)) (σ : Nat → V) (ρ : BVarIdx → V) :
    eval M φ σ ρ (nodeRb ctx occ e) =
      eval M φ (substFvarsVal M φ (ctx.hiAt occ.length) (ctx.hiAt occ.length) (nodeImg ctx occ) σ)
        ρ e := by
  rw [eval_erasedEq σ (nodeRb_erasedEq_substFvars (D := ctx.hiAt occ.length) he) ρ]
  exact eval_substFvars (fun i hi => (nodeImg_closed hpar hsc i hi).2) e ρ

end Read

end ConLeche.Model
