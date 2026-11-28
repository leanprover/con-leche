module

public import ConLeche.Model.Inductives.TargetNodeRb
public import ConLeche.Model.Inductives.TargetClass
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Level

public section

/-!
# The class tie at a node, on values

A node of the positivity walk (`PosTree`) presents its instantiation as ONE recorded clause:
the block `lfpSel` selects for the key's container, at the key's levels (`nodeψS`), at the
key's parameters read at the TRUE valuation (`nodeFrS`: the read-back's substituted
valuation `nodeValS` — the parameters at the prefix's values, every hole at its image's
value).  An outside recursor class whose major matches the node's key read back
(`NodeMajor`) has exactly these data (`tgtNodeTieS`): its block by the canonical selection,
its levels by the key's up to `Level.isEquivList`, its frame because its parameters read as the
read-back key's (the match's defeq soundness, handed in as `hfr`) and those read as the key at
the true valuation (`eval_nodeRb`).  This is the class tie of the node presentation
(`TgtNodePresS.hDb/hψb/hfr`) at a related pair.  No reading, no depth: a frame is a list of
values.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.Verify SetTheory

open ConLeche (Env Expr Name Level NestCtx NestHole NestKey PosTree TargetMajor ConstantVal
  BlockShape ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- A stored constant's level parameters (`[]` if none). -/
@[expose] def lpsOf (env : Env) (n : Name) : List Name :=
  match env.find? n with
  | some ci => ci.toConstantVal.levelParams
  | none => []

/-- **A node's level assignment**: the key's levels' values, positionally over its
container's level parameters. -/
@[expose] def nodeψS (envC : Env) (ψ : Name → Nat) (t : PosTree) : Name → Nat :=
  Level.assign (lpsOf envC t.key.cname) (t.key.lvls.map (Level.eval ψ))

/-- **The true valuation at a frame stack**: the read-back's substituted valuation at the
prefix spine `xs` (the parameters at the prefix's values, every hole at its image's value). -/
@[expose] noncomputable def nodeValS (M : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (occ : List NestHole) (xs : List V) : Nat → V :=
  substFvarsVal M ψ (ctx.hiAt occ.length) (ctx.hiAt occ.length) (nodeImg ctx occ) (prefixVal xs)

/-- **A node's TRUE frame** at the prefix spine `xs`: its key's parameters at the true
valuation. -/
@[expose] noncomputable def nodeFrS (M : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (t : PosTree) (xs : List V) : List V :=
  t.key.ds.map (eval M ψ (nodeValS M ψ ctx t.occ xs) ρ₀)

/-- Equivalent level lists have equal values. -/
theorem map_eval_of_isEquivList (φ : Name → Nat) :
    ∀ {us vs : List Level}, ConLeche.Level.isEquivList us vs = some true →
      us.map (Level.eval φ) = vs.map (Level.eval φ)
  | [], [], _ => rfl
  | u :: us, v :: vs, h => by
    unfold ConLeche.Level.isEquivList at h
    cases hx : ConLeche.Level.isEquiv u v with
    | none => simp [hx] at h
    | some bb =>
      cases bb with
      | false => simp [hx] at h
      | true =>
        simp only [hx] at h
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨Level.isEquiv_sound hx φ, map_eval_of_isEquivList φ (by simpa using h)⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-- **THE CLASS TIE AT A NODE** (`tgtNodeTie` on values): an outside class `c` of the target
classes `tgtClsOf` whose major matches the node's key read back (levels `hlv`, parameters
`hfr` at the prefix spine `xs`), with the canonically selected block, reads the node's block,
levels and true frame. -/
theorem tgtNodeTieS {envC : Env} {mC : EnvModelS V envC} {ex : List Name}
    (hcov : LfpCover mC ex) {D0 : LfpDatumS V} {M : Name → List Nat → V} {ψ : Name → Nat}
    {DB : LfpDatumS V} {nP : Nat} {memTgt : Nat → Nat} {Mj : Nat → TargetMajor}
    {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal} {G : Nat → List V → Prop}
    {ctx : NestCtx} {t : PosTree} {c : Nat} {xs : List V}
    (hm : (Mj c).member = none)
    (hcls : TgtOutClsS mC (Mj c) (Dc c) (mc c) (cvc c))
    (hsel : Dc c = lfpSel mC D0 (Mj c).ind)
    (hlv : Level.isEquivList (Mj c).lvls t.key.lvls = some true)
    (hfr : (Mj c).ds.map (eval M ψ (prefixVal xs) ρ₀)
      = (t.key.ds.map (nodeRb ctx t.occ)).map (eval M ψ (prefixVal xs) ρ₀))
    (hblk : ∃ D ∈ mC.lfpBlocks, t.key.cname ∈ D.names ∧ (Mj c).ind ∈ D.names)
    (hlps : lpsOf envC t.key.cname = lpsOf envC (Mj c).ind)
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) (hsc : ConLeche.ProgScB ctx t.occ)
    (hws : ∀ x ∈ t.key.ds, x.fvarsBelow (ctx.hiAt t.occ.length)) :
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).D c = lfpSel mC D0 t.key.cname ∧
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).ψ c = nodeψS envC ψ t ∧
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).ps c xs = nodeFrS M ψ ctx t xs := by
  obtain ⟨hD, hP, -, hps⟩ := tgtClsOf_out (M := M) (ψ := ψ) (DB := DB) (nP := nP)
    (memTgt := memTgt) (Dc := Dc) (mc := mc) (cvc := cvc) (G := G) hm
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D, hDm, h1, h2⟩ := hblk
    rw [hD, hsel]
    exact lfpSel_eq_of_mem hcov D0 hDm h1 h2
  · obtain ⟨caps, hf⟩ := hcls.hfind
    have hl : (cvc c).levelParams = lpsOf envC (Mj c).ind := by
      simp only [lpsOf, hf]; rfl
    rw [hP, nodeψS, hl, hlps, map_eval_of_isEquivList ψ hlv]
  · rw [hps xs, hfr, nodeFrS, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    exact eval_nodeRb hpar hsc (hws x hx) (prefixVal xs) ρ₀

end ConLeche.Model
