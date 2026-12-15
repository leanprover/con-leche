module

public import ConLeche.Model.Inductives.ClassFrame
public import ConLeche.Verify.Inductives.GenNodeFacts
public import ConLeche.Verify.Inductives.PosDerivFun
import ConLeche.Model.Inductives.ContHoleTy
import ConLeche.Verify.Cached.Erase

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestHole PosTree PosNodeOk ScB ProgScB pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
  {D : LfpDatum V} {σ τ : Nat → V} {ts : List PosTree}

theorem Keys.frame (K : J.Keys m) (cov : ContCover m J.ctx)
    (walk : ConLeche.PosD (pureOps .verified) env J.ctx (.frame prog us ds grp) ts)
    (args : KeyArgsOk ds (J.ctx.hiAt prog.length)) :
    ∃ D, FrameAt m J.ctx prog us ds grp D ∧ J.Selected D := by
  have head := ConLeche.headD_mem_of_ne_nil (posD_frame_inv walk).1
  have ⟨A, ha, b, hb, eq, _⟩ := frame_keyBlock cov
    (List.mem_map.mpr ⟨_, head, rfl⟩ : (grp.headD default).1 ∈ grp.map (·.1)) walk
  have mem : (grp.headD default).1 ∈ A.names := by
    rw [← eq, LfpDatum.member, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (by rw [(m.lfp_ok A ha).2.2.2.1.1]; exact hb), Option.getD_some]
    exact List.getElem_mem _
  have ⟨D, hd, names, sel⟩ := K.select A ha _ mem
  rw [← names] at mem
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem mem
  have lt : i < D.k := by rw [← (m.lfp_ok D hd).2.2.2.1.1]; exact hi
  have val : D.member i = (grp.headD default).1 := by
    rw [LfpDatum.member, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]
  cases walk with
  | frame _ _ cont nd inst _ mates _ keys _ =>
  have ⟨_, hc⟩ := cont
  have ⟨_, ht⟩ := inst _ head
  rw [← val] at hc ht
  have ⟨ul, dl, _⟩ := contHeadAt hd lt cov hc ht rfl
  exact ⟨D, ⟨cov, hd, ⟨i, lt, val⟩, ul, dl, args, nd, inst, mates, keys⟩, sel⟩

theorem Stack.adapt {t : PosTree} (ok : PosNodeOk (pureOps .verified) env J.ctx t)
    (S : J.Stack t.occ σ τ) (sc : ProgScB J.ctx t.occ)
    (pl : ∀ x ∈ t.key.ds, Expr.LeavesBounded x ∧ FvarsOk m.M J.ψ σ x ∧ FvarsOk m.M J.ψ τ x) :
    ∃ σ' τ', J.Stack t.anc σ' τ' ∧ ProgScB J.ctx t.anc ∧
      KeyArgsOk t.key.ds (J.ctx.hiAt t.anc.length) ∧
      (∀ x ∈ t.key.ds, FvarsOk m.M J.ψ σ' x ∧ FvarsOk m.M J.ψ τ' x) ∧
      keyVals m.M J.ψ t.key.ds σ' = keyVals m.M J.ψ t.key.ds σ ∧
      keyVals m.M J.ψ t.key.ds τ' = keyVals m.M J.ψ t.key.ds τ ∧
      readArgs J.ctx t.anc t.key.ds = readArgs J.ctx t.occ t.key.ds := by
  have ⟨_, _, _, _, ws, pos⟩ := ok
  have cl : ∀ x ∈ t.key.ds, x.looseBVarsBounded 0 = true :=
    fun x hx => Expr.bvarB_le (Nat.le_of_eq (ws x hx).2)
  rcases pos with ⟨he, _⟩ | ⟨he, base⟩
  · rw [he]
    exact ⟨σ, τ, S, sc, fun x hx => ⟨cl x hx, (ws x hx).1, (pl x hx).1⟩,
      fun x hx => (pl x hx).2, rfl, rfl, rfl⟩
  rw [he]
  have cut : ∀ u : Nat → V, keyVals m.M J.ψ t.key.ds (truncS (J.ctx.hiAt 0) u) =
      keyVals m.M J.ψ t.key.ds u :=
    fun _ => List.map_congr_left fun x hx =>
      eval_congr_σ (fun _ h => truncS_lt h) ρ₀ (base x hx).2.fvarsBelow
  refine ⟨_, _, S.restrict, trivial, fun x hx => ⟨cl x hx, (base x hx).2, (pl x hx).1⟩,
    ?_, cut σ, cut τ, ?_⟩
  · intro x hx
    exact ⟨FvarsOk.congr_σ (fun _ h => (truncS_lt h).symm) (base x hx).2 (pl x hx).2.1,
      FvarsOk.congr_σ (fun _ h => (truncS_lt h).symm) (base x hx).2 (pl x hx).2.2⟩
  · simpa using (readArgs_append J.ctx t.occ (prog := []) (ds := t.key.ds)
      (fun x hx => (base x hx).2.fvarsBelow)).symm

theorem frameGraded (F : FrameAt m J.ctx prog us ds grp D) (hoff : OffBase env m.M)
    (pl : ∀ x ∈ ds, FvarsOk m.M J.ψ σ x) :
    ∀ x ∈ ds, FvarsOk m.M J.ψ σ x ∧ WellDenoted m.M J.ψ σ ρ₀ x := by
  have ⟨b, hb, _⟩ := F.head
  have hj := List.getElem_mem (F.gidx_lt hb)
  have ⟨_, inst⟩ := F.inst _ hj
  have wd := (frameHole_mem m hoff F.cov.find inst (F.keyty _ hj)
    (fun x hx => ⟨(F.key x hx).2.1, (F.key x hx).1, (F.key x hx).2.2⟩) pl).2.2
  exact fun x hx => ⟨pl x hx, wd x hx⟩

@[expose] def Visit (J : ClassCalls V) (m : EnvModel V env) (t : PosTree) : Prop :=
  ∀ σ τ, J.Stack t.occ σ τ →
    (∀ x ∈ t.key.ds, Expr.LeavesBounded x ∧ FvarsOk m.M J.ψ σ x ∧ FvarsOk m.M J.ψ τ x) →
    ∃ D, FrameAt m J.ctx t.anc t.key.lvls t.key.ds t.grp D ∧ J.Selected D ∧
      ClassStep.Instance J.C J.K J.xs D (keyLv D J.ψ t.key.lvls) (keyVals m.M J.ψ t.key.ds τ)
        (J.AtGroup t.occ t.key.lvls t.key.ds t.grp) ∧
      (FitsS (D.params (keyLv D J.ψ t.key.lvls)) (keyVals m.M J.ψ t.key.ds σ) →
        ClassStep.Holds J.C J.K J.xs J.P (J.AtGroup t.occ t.key.lvls t.key.ds t.grp)
          (D.carrier (keyLv D J.ψ t.key.lvls) (keyVals m.M J.ψ t.key.ds σ)))

end ConLeche.Model.ClassCalls
