module

public import ConLeche.Model.Inductives.ClassConstructor
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Env.CanonCrest
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.EnvExt

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole NestFieldKind PosTree ProgScB NestCtorNf ρ₀ σ₀)
open ConLeche.Verify (Res StoredFacts EnvExt)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
  {D : LfpDatum V} {σ τ : Nat → V} {ts : List PosTree}

theorem preserves (facts : StoredFacts env) : PreservesRes env :=
  fun d _ w hw he => ((ConLeche.Verify.knot_ext .verified (.refl facts) false).whnf d he).2 w hw

theorem instantiate {a r : Expr} (args : ∀ x ∈ ds, Res env x)
    (ha : Res env a) (h : ConLeche.instPisWith ds a = some r) : Res env r := by
  induction ds generalizing a with
  | nil => exact Option.some.inj h ▸ ha
  | cons x xs ih =>
    cases a <;> simp only [ConLeche.instPisWith, reduceCtorEq] at h
    case forallE b c =>
      exact ih (fun _ hx => args _ (List.mem_cons_of_mem _ hx))
        (ConLeche.Verify.res_instantiate1 (args x List.mem_cons_self) c 0
          (ConLeche.Verify.res_forall.mp ha).2) h

theorem groupRes (facts : StoredFacts env) (F : FrameAt m J.ctx prog us ds grp D)
    (args : ∀ x ∈ ds, Res env x) :
    ∀ x ∈ ConLeche.grpHoles (J.ctx.hiAt prog.length) grp, Res env x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [ConLeche.grpHoles, List.getElem_mapIdx]
  have ⟨_, inst⟩ := F.inst _ (List.getElem_mem (by simpa [ConLeche.grpHoles] using hi))
  have ⟨cv, caps, ty, hf, fam, ok⟩ := ConLeche.nestInstType_inv inst
  rw [F.cov.find] at hf
  have h := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
  exact ConLeche.Verify.res_fvar.mpr (instantiate args
    (ConLeche.Verify.res_inst _ _ (familyTelescope_res (.refl facts) h fam)) ok.inst)

private theorem replace {f : Nat → Option Expr} (h : ∀ i y, f i = some y → Res env y)
    {a : Expr} (ha : Res env a) : Res env (a.replaceFVars f) := by
  induction a <;> simp_all only [Expr.replaceFVars, Res, Expr.constsResolve, Bool.and_eq_true, and_self]
  case fvar i ty _ =>
    cases eq : f i with
    | none => exact ha
    | some y => exact h i y eq

theorem crestRes {names : List Name} {holes : List Expr} {ty crest : Expr}
    (args : ∀ x ∈ ds, Res env x) (hs : ∀ x ∈ holes, Res env x)
    (ht : Res env ty) (hc : ConLeche.nestCrest names us ds holes ty = some crest) :
    Res env crest := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
  refine replace (fun i y hy => ?_) (nestCanonCrest_constsResolve ht ha)
  unfold ConLeche.nestKeyMap at hy
  split at hy
  · exact args y (List.mem_of_getElem? hy)
  · exact hs y (List.mem_of_getElem? hy)

theorem chain {M : Name → List Nat → V} {φ : Name → Nat} {n d : Nat} {e : Expr}
    {fs : List V} {P : (Nat → V) → Prop}
    (strip : (e.stripPis n).isSome = true) (scope : e.fvarsBelow d) (base : P σ)
    (fit : FitsS (evalTele M φ σ n ρ₀ e) fs) (i : Nat) (hi : i < n) :
    chainS M φ e d P i (setFs σ d (fs.take i)) ∧
    fs.getD i empty ∈ˢ evalF M φ (openDomE e d i) (setFs σ d (fs.take i)) := by
  induction n generalizing e d σ fs P i with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, b, rfl, st⟩ := stripPis_succ strip
    cases fs with
    | nil => exact fit.elim
    | cons x xs =>
      cases i with
      | zero =>
        rw [List.take_zero, setFs_nil]
        exact ⟨.zero base, fit.1⟩
      | succ i =>
        have ⟨eq, _⟩ := evalTele_open (M := M) (φ := φ) (σ := σ) (d := d) x (dom := a) n 0 ρ₀ scope.2 st
        rw [instE_zero] at eq
        have ⟨ch, mem⟩ := ih (d := d + 1) (P := underDom P d (evalF M φ a)) (σ := setF σ d x)
          (fs := xs) (e := b.instantiate1 (.fvar d a)) (Expr.stripPis_instantiate1_isSome n 0 st)
          (Expr.fvarsBelow_instantiate1 0 scope.2) ⟨σ, x, rfl, base, fit.1⟩
          (by rw [eq]; exact fit.2) i (by omega)
        rw [List.take_succ_cons, setFs_cons]
        exact ⟨.succ ch, mem⟩

end ConLeche.Model.ClassCalls
