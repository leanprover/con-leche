module

public import ConLeche.Model.Inductives.Seed
import ConLeche.Model.Inductives.RuleAt
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.IndFrame

public section

/-!
# The seed frames at the root valuation

The values a seed frame's key takes at the root.  `rootFit` reads the block's parameter values
off a fitting recursor prefix; `seedPlaced` adds that the parameter arguments of every
seed key are framed at the root depth and placed at the root valuation at the carriers.
`VisitData` (`VisitRoot.lean`) takes the parameter fit from it, and `VisitData.all`
(`Visit.lean`) starts the walk of a nested class at its placed seed key.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {ls : List Nat} {xs : List V}

/-- The first `nP` values of a fitting recursor prefix fit the block's parameter telescope. -/
theorem rootFit (m : EnvModel V env) (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (ag : AgreeOn env m.M a.M) (scope : ClassGenScoped I.gen.g)
    (fit : FitsS (I.recPrefix m.M ls) xs) :
    FitsS ((I.datum m.M).params (I.recAssign ls)) (xs.take I.p.nP) := by
  let ψ := I.recAssign ls
  have pre := scope.pre
  unfold ClassGen.prefixBinders at pre
  have ⟨bs, _, eq⟩ := Option.bind_eq_some_iff.mp pre
  have eq' : I.gen.pre = I.gen.ctx.params.map I.gen.g.binder ++ bs := (Option.some.inj eq).symm
  have len := fit.length_eq
  rw [eq', List.length_append, List.length_map, I.rootParamLen] at len
  unfold recPrefix at fit
  rw [← ha, eq'] at fit
  have hlen : (xs.take I.p.nP).length = (I.gen.ctx.params.map I.gen.g.binder).length := by
    simp [List.length_take, I.rootParamLen, Nat.min_eq_left (by omega : I.p.nP ≤ xs.length)]
  have ht := (FitsS_openTele_append ρ₀ _ _ σ₀ 0 (as := xs.take I.p.nP)
    (ds := xs.drop I.p.nP) hlen).mp (by rwa [List.take_append_drop])
  have ⟨r, op⟩ := I.rootOpening
  let i : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  have ⟨free, level, res, _⟩ := checkConstantVal_typeWF (I.checkedMember i)
  rw [← I.member_eq i] at free level res
  have ⟨_, read, _⟩ := openTele_openPisAtFvars (M := a.M) (φ := ψ) ρ₀ _ σ₀ op
    (Expr.WScoped.of_not_hasFvar free).fvarsBelow
  have hp := (FitsS_of_heq (by simp [I.rootParamLen]) read _).mp ht.1
  have hl : (I.member 0).cvT.type.allLevelParamsDefined I.p.lps = true := by
    rw [I.member_eq i, ← I.declaredLevels i, ← (I.memberAt i).lps]
    rw [I.member_eq i] at level
    exact level
  rw [← evalTele_congr_M ag _ _ res] at hp
  change FitsS (evalTele m.M ψ σ₀ I.p.nP ρ₀ (I.member 0).cvT.type) _ at hp
  rw [← evalTele_level_congr (assign_map_self ψ I.p.lps) hl] at hp
  exact hp

/-- **The seed keys are placed at the root**: the first `nP` values of a fitting recursor prefix
fit the block's parameters, and every parameter argument of a seed key is framed at the root
depth and placed at the root valuation at the carriers. -/
theorem seedPlaced (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M) (scope : ClassGenScoped I.gen.g)
    (fit : FitsS (I.recPrefix m.M ls) xs) :
    let ψ := I.recAssign ls
    let ps := xs.take I.p.nP
    FitsS ((I.datum m.M).params ψ) ps ∧
      ∀ c : Fin I.gen.Ms.length, (I.row c).member = none → ∀ e ∈ (I.seedKey c).ds,
        Frame (I.gen.ctx.hiAt 0) e ∧
          FvarsOk a.M ψ (I.rootVal (M := m.M) ψ ps ((I.datum m.M).carrier ψ ps)) e := by
  have ag : AgreeOn env m.M a.M := by
    intro n h
    funext u
    simp [ha, heads, h]
  have hp := rootFit m a ha ag scope fit
  have ok := I.rootPlaced m off a ag hp
    (X := (I.datum m.M).carrier (I.recAssign ls) (xs.take I.p.nP)) (lfpTuple_mem _ _ _ _)
  refine ⟨hp, fun c _ e he => ?_⟩
  have nP : I.gen.ctx.nP = I.p.nP := by rw [I.rootCtx.1]; rfl
  have ⟨_, op⟩ := I.rootOpening
  have ⟨lv, ws⟩ := nestSeedOf_ds I.rootCtx.2.1 (I.rootParamLen.trans nP.symm)
    (I := (I.row c).ind) (us := (I.row c).lvls) (nPc := (I.row c).nPc)
    (fun x (hx : x ∈ (I.row c).ds) => nP.symm ▸ (scope.ds c x ((I.rowEq c).symm ▸ hx)).1.fvarsBelow)
    e he
  have bd := nestSeedOf_closed I.rootCtx.2.1 (fun y hy => by
      have ⟨i, hi⟩ := List.getElem?_of_mem hy
      have ⟨B, eq⟩ := openPisAtFvars_index _ _ _ op i y hi
      exact ⟨_, B, eq⟩)
    (fun y (hy : y ∈ (I.row c).ds) => (scope.ds c y ((I.rowEq c).symm ▸ hy)).2) e he
  refine ⟨⟨ws (fun x hx => (I.rootBinder (List.mem_append_right _ hx)).1.1)
    (fun x hx => (I.rootBinder (List.mem_append_left _ hx)).1.1), bd, ?_⟩, ?_⟩
  · intro l hl
    have ⟨x, hx, hit⟩ := lv l hl
    exact (I.rootBinder hx).2 l hit
  · intro l hl
    have ⟨x, hx, hit⟩ := lv l hl
    exact ok x hx l hit

end ConLeche.Model.IndSig lim
