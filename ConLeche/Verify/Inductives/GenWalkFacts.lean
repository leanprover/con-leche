module

public import ConLeche.Verify.Inductives.PosDeriv
import ConLeche.Verify.Abstract

public section

/-!
# A recursive field's walked normal form (task NOTERM, wave B, L5 Gen bulk, phase 4)

The positivity derivation's output at a recursive or reflexive field (`PosD.hole` under
`PosD.pi`s), as syntax: a `∀`-telescope of hole-free domains, each body closed back over its
opened variable (`abstract1`), ending in a member hole (`fvar (nP + t)`) applied to its full
arity of hole-free indices (`WalkRecShape`, `posD_recShape`).  This is the syntactic half of the
walk's field reading the generated recursors' class induction reads (`GenWalkDom`): the
generator's `ih` pieces (`ClassGen.ihParts` of the walked field) are this telescope and these
indices, read back.
-/

namespace ConLeche

/-- **A recursive field's walked normal form** at depth `dep`, landing at member `t`: bvar-closed,
hole-free domains (against the frame's holes below `hi`) closed back over their opened variables,
ending in the member hole `nP + t` applied to its full arity of hole-free indices, bvar-closed. -/
inductive WalkRecShape (ctx : NestCtx) (hi : Nat) : Nat → Nat → Expr → Prop where
  | leaf {dep t : Nat} {w ty : Expr} (hfn : w.getAppFn = .fvar (ctx.nP + t) ty)
      (hhi : ctx.nP + t < ctx.hiAt 0) (hlen : w.getAppArgs.length = ctx.nIdxs.getD t 0)
      (hfree : ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP hi = false)
      (hcl : w.looseBVarsBounded 0 = true) :
      WalkRecShape ctx hi dep t w
  | pi {dep t : Nat} {a nb : Expr} (ha : a.nestOcc ctx.names ctx.nP hi = false)
      (hcl : a.looseBVarsBounded 0 = true) (hb : WalkRecShape ctx hi (dep + 1) t nb) :
      WalkRecShape ctx hi dep t (.forallE a (nb.abstract1 dep))

private theorem posD_recShape_aux {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    (hwb : ∀ {dep : Nat} {e w : Expr}, ops.whnf env dep e = .ok w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true)
    {J : PosJ} {ts : List PosTree} (h : PosD ops env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr},
      J = .field prog dep kb e k nf → ∀ t, (k = .recursive t ∨ k = .reflexive t) →
      e.looseBVarsBounded 0 = true → WalkRecShape ctx (ctx.hiAt prog.length) dep t nf := by
  induction h with
  | const hw hocc =>
    intro prog dep kb e k nf hJ t hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk with hk | hk <;> exact nomatch hk
  | pi hw hocc ha hb ih =>
    intro prog dep kb e k nf hJ t hk hcl
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    have hwcl := hwb hw hcl
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hwcl
    exact .pi ha hwcl.1 (ih rfl t hk (looseBVarsBounded_instantiate1 _ 0 hwcl.2))
  | hole hw hocc hfn hlo hhi hlen hfree =>
    rename_i prog₀ dep₀ kb₀ e₀ w₀ i₀ ty₀
    intro prog dep kb e k nf hJ t hk hcl
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h6
    have ht : i₀ - ctx.nP = t := by
      by_cases hkb : kb₀ = 0
      · simp only [hkb, ↓reduceIte] at h5
        rcases hk with hk | hk
        · rw [hk] at h5; injection h5
        · rw [hk] at h5; exact nomatch h5
      · simp only [hkb, ↓reduceIte] at h5
        rcases hk with hk | hk
        · rw [hk] at h5; exact nomatch h5
        · rw [hk] at h5; injection h5
    subst ht
    have hi : ctx.nP + (i₀ - ctx.nP) = i₀ := by omega
    exact .leaf (by rw [hi]; exact hfn) (by omega) hlen hfree (hwb hw hcl)
  | frameHole hw hocc hfn hlo hhi hk hfree har =>
    intro prog dep kb e k nf hJ t hk'
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk' with hk' | hk' <;> exact nomatch hk'
  | contNew =>
    intro prog dep kb e k nf hJ t hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk with hk | hk <;> exact nomatch hk
  | contHit =>
    intro prog dep kb e k nf hJ t hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk with hk | hk <;> exact nomatch hk
  | frame => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | seed => intro _ _ _ _ _ _ hJ; exact nomatch hJ

/-- **A recursive or reflexive field's walked normal form has the recursive shape**
(`WalkRecShape`): the walk's `pi` steps close hole-free domains back over their variables, its
`hole` step ends at a member hole of full arity at hole-free indices. -/
theorem posD_recShape {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr}
    {ts : List PosTree} (hwb : ∀ {dep : Nat} {e w : Expr}, ops.whnf env dep e = .ok w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true)
    (h : PosD ops env ctx (.field prog dep kb e k nf) ts) (t : Nat)
    (hk : k = .recursive t ∨ k = .reflexive t) (hcl : e.looseBVarsBounded 0 = true) :
    WalkRecShape ctx (ctx.hiAt prog.length) dep t nf :=
  posD_recShape_aux hwb h rfl t hk hcl

end ConLeche
