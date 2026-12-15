module

public import ConLeche.Model.Inductives.ClassLeaf
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Verify.InferLemmas

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole NestFieldKind PosTree ρ₀)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {σ τ υ : Nat → V} {d c n i : Nat}
  {ts : List PosTree} {e nd W : Expr} {k : NestFieldKind} {fvs : List Expr}

theorem RecursiveField.apply (K : J.Keys m) (S : J.Stack prog σ τ)
    (sub : J.Substitution m prog (J.ctx.hiAt prog.length + i) d (callSubst J.ctx prog fvs) σ υ)
    (hi : i ≤ fvs.length) (kids : ∀ t ∈ ts, J.Visit m t)
    (walk : WalkField.{w} env J.ctx prog ts (J.ctx.hiAt prog.length + i) e k nd)
    (rn : RNF env nd) (fr : Frame (J.ctx.hiAt prog.length + i) e)
    (dom : FrameDom m.M J.ψ (fun v => v = σ ∨ v = τ) e)
    (R : J.RecursiveField c (J.ctx.hiAt prog.length + i) d n (callSubst J.ctx prog fvs) nd W)
    (hc : c < J.K) {as idx : List V} {x : V} (hx : x ∈ˢ evalF m.M J.ψ e σ)
    (op : ∀ xs rest, ConLeche.openPisAtFvars n W d = some (xs, rest) →
      FitsS (openTele J.M J.ψ ρ₀ υ d (xs.map Expr.fvarTypeD)) as ∧
      idx = keyVals J.M J.ψ (rest.getAppArgs.drop (J.major c).nPc) (setFs υ d as))
    (hidx : J.C.tupOf c idx ∈ˢ J.C.Is J.xs c) :
    J.P c (J.C.tupOf c idx) (appList x as) := by
  have ⟨scope, free⟩ := walk.scope m.wf (Nat.le_add_right _ i) ⟨fr.1, fr.2.1⟩
  have recd := R.occurs (fun j h a => (sub.variableAt j h a).1) scope.1.fvarsBelow
  obtain ⟨bs, body, rfl, meaning, leaf, occ⟩ := walk.shape (fun h => recd (free h))
  have ⟨_, _, frs, frb, _, read⟩ := meaning.read (redSoundS_of m K.off J.ψ) fr dom
  have ⟨N, us, ps, args, spine, bound, use⟩ := readLeaf S kids leaf hi d
  have closed := meaning.closed m.wf fr.2.1
  have ⟨name, xs, rest, hop, doms, cmp⟩ := R.read sub.scope sub.closed closed.1 closed.2 spine
  have ⟨fit, val⟩ := op xs rest hop
  have ⟨rbs, rbody⟩ := (RNF.closeTelescope _ _ _).mp rn
  have ok := fun a ha => And.intro (rbs a ha) (occ a ha)
  have fs := sub.fits [] frs ok doms fit
  have alt : J.Substitution m prog (J.ctx.hiAt prog.length + i) d (callSubst J.ctx prog fvs) τ υ :=
    { sub with variableAt := fun j h a =>
        ⟨(sub.variableAt j h a).1, (sub.variableAt j h a).2.trans (S.agree j a)⟩ }
  have ft := alt.fits [] frs ok doms fit
  have ⟨eq, sem⟩ := read σ (.inl rfl)
  have ⟨fv, wd⟩ := sem as fs
  have len : as.length = bs.length := fs.length_eq
  rw [eq] at hx
  refine use c hc name as (by rw [len]; exact frb) fv ((read τ (.inr rfl)).2 as ft).1 wd _
    (appList_mem _ hx fs) idx hidx fun hl => ?_
  have ⟨hit, he⟩ := cmp hl
  refine ⟨hit, val.trans (sub.indices as ?_ he)⟩
  intro a ha
  have ⟨mem, no⟩ := bound a ha
  have app := Expr.mkAppN_getApp body
  rw [← app] at rbody
  have sc := frb.1
  rw [← app] at sc
  rw [len]
  exact ⟨((wScoped_mkAppN _ sc).2 a mem).fvarsBelow, ((RNF.mkAppN _ _).mp rbody).2 a mem, no⟩

end ConLeche.Model.ClassCalls
