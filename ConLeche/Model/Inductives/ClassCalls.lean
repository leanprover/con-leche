module

public import ConLeche.Model.Inductives.Restriction
public import ConLeche.Verify.Inductives.ClassMatchRun
public import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Model.Env.BlockLfpTup
import ConLeche.SetModel.PiTeleSort

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Name Expr Level Env NestCtx NestHole TargetMajor BlockShape pureOps ρ₀ nestHoleImg)

universe w

variable {V : Type w} [SetTheory V]

structure ClassCalls (V : Type w) where
  env : Env
  p : BlockShape
  ctx : NestCtx
  M : Name → List Nat → V
  ψ : Name → Nat
  K : Nat
  major : Nat → TargetMajor
  C : TgtCls V
  xs : List V
  P : Nat → V → V → Prop

namespace ClassCalls

variable (J : ClassCalls V)

@[expose] def Matches (c : Nat) (us : List Level) (ds : List Expr) : Prop :=
  ConLeche.targetClassMatch (pureOps .verified) J.env J.p (J.p.formers.map (·.type))
    (J.major c).pfvs (J.major c).lvls (J.major c).ds us ds = .ok true

structure Slot (n : Nat) (s t : V) (N : Name) (us : List Level) (ds : List Expr) : Prop where
  value : eval J.M J.ψ (prefixVal J.xs) ρ₀ (Expr.mkAppN (.const N us) ds) = t
  grow : ∀ as : List V, as.length = n → appList s as ⊆ˢ appList t as
  free : J.ctx.sort.eval J.ψ ≠ 0 → ∀ as : List V, as.length = n → ¬ pt ∈ˢ appList t as
  arity : ∀ c, c < J.K → (J.major c).ind = N → ds.length = (J.major c).nPc
  use : ∀ c, c < J.K → (J.major c).ind = N → J.Matches c us ds →
    ∀ as : List V, as.length = n → appList s as ≠ pt →
    ∀ y, y ∈ˢ appList s as → J.C.tupOf c as ∈ˢ J.C.Is J.xs c →
      J.P c (J.C.tupOf c as) y

structure Stack (prog : List NestHole) (σ τ : Nat → V) : Prop where
  param : ∀ i, i < J.ctx.nP → σ i = prefixVal J.xs i
  agree : ∀ l, ¬ (J.ctx.nP ≤ l ∧ l < J.ctx.hiAt prog.length) → σ l = τ l
  hole : ∀ i n, HoleQ J.ctx prog i n → ∃ N us ds,
    nestHoleImg J.ctx prog i = some (Expr.mkAppN (.const N us) ds) ∧
      J.Slot n (σ i) (τ i) N us ds

variable {J} {prog : List NestHole} {σ τ : Nat → V}

theorem Stack.extension (S : J.Stack prog σ τ) : HoleExtension J.ctx prog J.ψ σ τ where
  agree := S.agree
  grow o ho := by
    have ⟨_, _, _, _, s⟩ := S.hole _ _ ho
    exact s.grow o.2.1 rfl o.2.2
  free hw i as ha := by
    have ⟨_, _, _, _, s⟩ := S.hole _ _ ha
    exact s.free hw as rfl

theorem Stack.restrict (S : J.Stack prog σ τ) : J.Stack [] (truncS (J.ctx.hiAt 0) σ)
    (truncS (J.ctx.hiAt 0) τ) where
  param i hi := (truncS_lt (by simp only [NestCtx.hiAt]; omega)).trans (S.param i hi)
  agree i hi := by
    by_cases h : i < J.ctx.hiAt 0
    · rw [truncS_lt h, truncS_lt h]
      exact S.agree i fun ha => hi ⟨ha.1, h⟩
    simp [truncS, h]
  hole i n h := by
    have hi : i < J.ctx.hiAt 0 := (holeQS_lt h).2
    have hq : HoleQ J.ctx prog i n := by
      rcases h with h | ⟨j, hk, hj, _⟩
      · exact .inl h
      · simp at hj
    have ⟨N, us, ds, he, hc⟩ := S.hole i n hq
    rw [truncS_lt hi, truncS_lt hi]
    refine ⟨N, us, ds, ?_, hc⟩
    simpa using (ConLeche.nestHoleImg_suffix (ctx := J.ctx) prog [] hi).symm.trans
      (by simpa using he)

theorem slot {D : LfpDatum V} {φ : Name → Nat} {ps ds : List V} {Y : Nat → V}
    {m : Nat} (hm : m < D.N) (hY : InTupleSpace (D.w φ) D.N (D.idx φ ds) Y)
    (le : TupleLe D.N (D.idx φ ds) Y (D.carrier φ ps))
    (eq : D.holeTy φ ds m = D.holeTy φ ps m)
    (level : J.ctx.sort.eval J.ψ ≠ 0 → D.w φ ≠ 0)
    {atClass : Nat → Prop} (I : ClassStep.Instance J.C J.K J.xs D φ ps atClass)
    (ih : ClassStep.Holds J.C J.K J.xs J.P atClass Y)
    {N : Name} {us : List Level} {es : List Expr}
    (value : eval J.M J.ψ (prefixVal J.xs) ρ₀ (Expr.mkAppN (.const N us) es) =
      D.holeVal φ ps (D.carrier φ ps) m)
    (arity : ∀ c, c < J.K → (J.major c).ind = N → es.length = (J.major c).nPc)
    (hit : ∀ c, c < J.K → (J.major c).ind = N → J.Matches c us es →
      atClass c ∧ J.C.m c = m) :
    J.Slot (D.nIdx m) (D.holeVal φ ds Y m) (D.holeVal φ ps (D.carrier φ ps) m) N us es := by
  have hc : InTupleSpace (D.w φ) D.N (D.idx φ ps) (D.carrier φ ps) := lfpTuple_mem _ _ _ _
  refine ⟨value, ?_, ?_, arity, ?_⟩
  · intro as ha
    by_cases hf : FitsS (D.ids m φ ds) as
    · rw [LfpDatum.holeVal_app hf, LfpDatum.holeVal_app ((piTele_univ_fitsS_iff eq as).1.mp hf)]
      exact le _ hm _ (ptAt_mkTower_mem hf)
    unfold LfpDatum.holeVal
    rw [appList_lamTele_nofit_tele eq
      (fun _ h => (IsTy_of_mem_strictU (famSpace_app (hY m hm) (ptAt_mkTower_mem h))).ne_pt)
      (fun _ h => (IsTy_of_mem_strictU (famSpace_app (hc m hm) (ptAt_mkTower_mem h))).ne_pt)
      ha hf]
    exact Subset.refl _
  · intro hw as ha ht
    unfold LfpDatum.holeVal at ht
    rcases appList_lamTele_full (D.ids m φ ps)
        (fun bs => app (D.carrier φ ps m) (ptAt (D.u m φ) (mkTower bs))) ha with
      ⟨hf, he⟩ | ⟨_, he | he⟩
    · rw [he] at ht
      exact ((mem_strictU_pos (level hw)).mp
        (famSpace_app (hc m hm) (ptAt_mkTower_mem hf))).2.2 ht
    · rw [he] at ht
      exact not_mem_empty _ ht
    · rw [he] at ht
      exact not_mem_self _ ht
  · intro c hck hn he as ha ne y hy hi
    have ⟨hit', em⟩ := hit c hck hn he
    subst m
    refine ih.hole I hck (TgtCls.live_of_mem_Is hi) hit' ?_ hi hy
    rcases appList_lamTele_full (D.ids (J.C.m c) φ ds)
        (fun bs => app (Y (J.C.m c)) (ptAt (D.u (J.C.m c) φ) (mkTower bs))) ha with
      ⟨hf, _⟩ | ⟨_, h | h⟩
    · exact hf
    · unfold LfpDatum.holeVal at hy
      rw [h] at hy
      exact absurd hy (not_mem_empty _)
    · exact absurd h ne

end ClassCalls
end ConLeche.Model
