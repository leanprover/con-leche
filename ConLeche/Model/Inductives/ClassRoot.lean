module

public import ConLeche.Model.Inductives.ClassSeed
import ConLeche.Model.Inductives.ContKey
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenClsData
import ConLeche.Model.Env.BlockLfpTup
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Semantics.EvalKit

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole PosTree PosNodeOk NestState NestCtorNf pureOps ρ₀)
open ConLeche.Verify (Res)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {tbl : List NestCtorNf} {ihd : Nat → Nat → List V → List (GenIh V)}
  {pos : NestState} {σ : Nat → V} {D : LfpDatum V} {ps : List V}

theorem Derivation.outside (A : J.Derivation m tbl ihd) (seeds : J.Seeds env pos tbl)
    (S : J.Stack [] σ σ) {holes : List Expr} (hh : ConLeche.nestHoles J.ctx = some holes)
    (base : ∀ a ∈ J.ctx.params ++ holes, Expr.LeavesBounded a ∧ Res env a ∧ FvarsOk m.M J.ψ σ a)
    {c : Nat} (hc : c < J.K) (hm : (J.major c).member = none) {i : V} (hi : i ∈ˢ J.C.Is J.xs c)
    (x : V) (hx : x ∈ˢ app (J.C.Cr J.xs c) i) : J.P c i x := by
  have ⟨_, t, occ, ok, leaves, recF, hit⟩ := seeds.outside c hc hm
  have pl : ∀ y ∈ t.key.ds, Expr.LeavesBounded y ∧ FvarsOk m.M J.ψ σ y ∧ FvarsOk m.M J.ψ σ y := by
    intro y hy
    have h : FvarsOk m.M J.ψ σ y := by
      intro l hl
      have ⟨a, ha, mem⟩ := leaves y hy holes hh l hl
      exact (base a ha).2.2 l mem
    refine ⟨?_, h, h⟩
    intro l hl
    have ⟨a, ha, mem⟩ := leaves y hy holes hh l hl
    exact (base a ha).1 l mem
  have res : ∀ y ∈ t.key.ds, Res env y := by
    intro y hy
    refine (RNF.resolve y).mpr ⟨?_, ?_⟩
    · have walk := ok.1
      cases walk with
      | frame ne _ _ _ inst _ _ _ keys _ =>
        have mem := ConLeche.headD_mem_of_ne_nil ne
        have ⟨_, he⟩ := inst _ mem
        have ⟨_, _, _, find, _⟩ := ConLeche.nestInstType_inv he
        have ⟨_, _, sp⟩ := familyKeyCheck_inv find (keys _ mem)
        exact CertsF.rnf (checkSpineAt_certs sp) y hy
    intro l hl
    have ⟨a, ha, mem⟩ := leaves y hy holes hh l hl
    exact ((RNF.resolve a).mp (base a ha).2.1).2 l mem
  have ⟨B, _, _, I, holds⟩ := A.visit ok (by rw [occ]; trivial) recF res σ σ (occ.symm ▸ S) pl
  have live := TgtCls.live_of_mem_Is hi
  have ⟨hd, hv, hp⟩ := I.identify c hc live hit
  have fit := live.2
  rw [hd, hv, hp] at fit
  rw [TgtCls.Cr, hd, hv, hp] at hx
  exact holds fit c hc live hit i hi x hx

@[expose] def Member (J : ClassCalls V) (c : Nat) : Prop := (J.major c).member.isSome = true

structure Members (J : ClassCalls V) (D : LfpDatum V) (ps : List V) : Prop where
  cl : LfpClause J.M D
  fit : FitsS (D.params J.ψ) ps
  instanceAt : ClassStep.Instance J.C J.K J.xs D J.ψ ps J.Member
  params : ps = J.xs.take D.nP
  names : D.names.Nodup
  value : ∀ b, b < D.k → eval J.M J.ψ (prefixVal J.xs) ρ₀
    (Expr.mkAppN (.const (D.member b) (D.lps.map .param)) J.ctx.params) =
      D.holeVal J.ψ ps (D.carrier J.ψ ps) b
  identify : ∀ c, c < J.K → J.Member c →
    J.C.m c < D.k ∧ D.member (J.C.m c) = (J.major c).ind ∧ (J.major c).nPc = J.ctx.params.length ∧
    J.Matches c (D.lps.map .param) J.ctx.params

@[expose] noncomputable def rootVal (D : LfpDatum V) (ψ : Name → Nat) (ps : List V)
    (Y : Nat → V) : Nat → V := blockFrame D.nP D.k ps (D.holes ψ ps Y) []

theorem Members.stack {M : Name → List Nat → V} {isorts : List (List Level)}
    (B : J.Members D ps) (eq : D = (BlockData.ofRun M J.p isorts).toLfp)
    (ctx : J.ctx = rootCtx J.p env) (seeds : J.Seeds env pos tbl)
    {Y : Nat → V} (hy : InTupleSpace (D.w J.ψ) D.N (D.idx J.ψ ps) Y)
    (le : TupleLe D.N (D.idx J.ψ ps) Y (D.carrier J.ψ ps))
    (ih : ClassStep.Holds J.C J.K J.xs J.P J.Member Y) :
    J.Stack [] (rootVal D J.ψ ps Y) (rootVal D J.ψ ps (D.carrier J.ψ ps)) := by
  have np : J.ctx.nP = D.nP := by rw [ctx, eq]; rfl
  have nk : J.ctx.names.length = D.k := by rw [ctx, eq]; exact rootCtx_names_length _ _
  have top : J.ctx.hiAt 0 = D.nP + D.k := by rw [ctx, eq, rootCtx_hiAt]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [np] at hi
    simp [rootVal, blockFrame, hi, B.params, prefixVal, List.getD_eq_getElem?_getD]
  · intro i h
    simp only [List.length_nil, top, np] at h
    unfold rootVal blockFrame
    split
    · rfl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  intro i n ho
  rcases ho with ⟨b, hb, rfl, rfl⟩ | ⟨l, _, h, _⟩
  · rw [nk] at hb
    have idx : J.ctx.nIdxs.getD b 0 = D.nIdx b := by
      rw [eq] at hb ⊢
      rw [ctx, rootCtx_nIdx _ _ hb]; rfl
    refine ⟨D.member b, D.lps.map .param, J.ctx.params, ?_, ?_⟩
    · rw [ConLeche.nestHoleImg, ite_eq_left ⟨by omega, by rw [top, np]; omega⟩,
        Nat.add_sub_cancel_left, ctx, eq]
      rfl
    have atHole : ∀ X, rootVal D J.ψ ps X (J.ctx.nP + b) = D.holeVal J.ψ ps X b := by
      intro X
      rw [rootVal, np, blockFrame, ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left, LfpDatum.holes_getD hb]
    have member : ∀ c, c < J.K → (J.major c).ind = D.member b → J.Member c := by
      intro c hc hn
      unfold Member
      cases hm : (J.major c).member with
      | some _ => rfl
      | none =>
        exfalso
        apply (seeds.outside c hc hm).1
        rw [hn, eq] at *
        exact ConLeche.getD_mem (by rw [ConLeche.BlockShape.memberNames, List.length_map]; exact hb)
    rw [idx, atHole, atHole]
    refine slot (Nat.lt_of_lt_of_le hb B.cl.kN) hy le rfl ?_ B.instanceAt ih (B.value b hb)
      (fun c hc hn => (B.identify c hc (member c hc hn)).2.2.1.symm) ?_
    · rw [ctx, eq]; exact fun h => h
    intro c hc hn _
    have mem := member c hc hn
    have ⟨lt, name, _⟩ := B.identify c hc mem
    have len : D.names.length = D.k := by rw [eq]; exact rootCtx_names_length J.p env
    have lb : b < D.names.length := by rw [len]; exact hb
    have lc : J.C.m c < D.names.length := by rw [len]; exact lt
    have h := name.trans hn
    rw [LfpDatum.member, LfpDatum.member, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem lc, List.getElem?_eq_getElem lb] at h
    exact ⟨mem, (List.Nodup.getElem?_inj lc B.names).mp (by
      rw [List.getElem?_eq_getElem lc, List.getElem?_eq_getElem lb]; exact congrArg some h)⟩
  · simp at h

end ConLeche.Model.ClassCalls
