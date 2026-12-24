module

public import ConLeche.Model.Inductives.Walk
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.Erase
import ConLeche.Semantics.EvalGen
import ConLeche.Semantics.EvalKit
import ConLeche.Model.Rules.Motive

public section

/-!
# A walked field and its reading

The `field` judgment of the positivity derivation classifies a field type `e`, opened at the
level `d`, by its whnf: a Π-type with a domain free of members and holes is walked into its
body, and the walk ends at a leaf (`FieldLeaf`) that is free of members and holes, a hole
applied to hole-free indices, or a nested container instance.  `FieldRead` states what the
walk leaves: the domains and the leaf, whose closed spine is the field's normal form, and
that `e` reads as the function space over the opened domains into the leaf.  `fieldRead`
proves it from the derivation.  The support proof (`supportReading`, SupportField.lean) and
the recursors' field induction (`InductLeaf.lean`, `InductFieldRec.lean`) use it.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe u

section
variable {V : Type u} {E : Env} {M : Name → List Nat → V} {ψ : Name → Nat} {d : Nat} {e : Expr}
  {w : Expr} [SetTheory V]

/-- **The whnf step reads alike**: the reduct is framed at `d`, and wherever `e` is placed and
well denoted, the reduct reads as `e` and is placed and well denoted too. -/
theorem whnf_eval (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    (h : (pureOps (.verified lim)).whnf E d e = .ok w) (fr : Frame d e) :
    Frame d w ∧ ∀ {σ}, FvarsOk M ψ σ e → WellDenotedTy M ψ σ ρ₀ e →
      eval M ψ σ ρ₀ e = eval M ψ σ ρ₀ w ∧ FvarsOk M ψ σ w ∧ WellDenotedTy M ψ σ ρ₀ w := by
  have sub := whnf_fvarLeaves wf (show whnf (.verified lim) false E d e = .ok w from h)
  refine ⟨⟨whnf_WScoped wf h fr.1, whnf_looseBVars wf h fr.2.1,
    fun l hl => fr.2.2 _ (sub _ hl)⟩, fun {σ} ok wd => ?_⟩
  have ⟨den, eq⟩ := claims.whnf h fr σ ok wd.1 wd.2.ne_pt
  exact ⟨eq, ok.of_subset sub, den, eq ▸ wd.2⟩

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe u
variable {V : Type u} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {ψ : Name → Nat} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {d kb : Nat} {e w nd : Expr} {k : NestFieldKind}

/-- **The leaves of a walked field**: free of members and holes (`ordinary`); a hole of the walk
applied to hole-free indices at the hole's arity (`hole`, at a non-ordinary kind); or a nested
container instance `C.{us} (ds ++ is)` of an inductive outside the block, with hole-free
indices, parameters scoped by the ancestor frames, and a recorded frame derivation among the
subtrees `ts` (`nested`). -/
inductive FieldLeaf (lim : Nat) (E : Env) (ctx : NestCtx) (prog : List NestHole) (ts : List PosTree)
    (w : Expr) : NestFieldKind → Prop where
  | ordinary : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false →
    FieldLeaf lim E ctx prog ts w .ordinary
  | hole {i ty h k} : k ≠ .ordinary → w.getAppFn = .fvar i ty →
    nestHoleAt ctx prog i = some h → w.getAppArgs.length = h.nIdx →
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    FieldLeaf lim E ctx prog ts w k
  | nested {b n us np ni L cty grp anc kids} :
    w.getAppFn = .const n us → ctx.names.contains n = false → n ≠ quotName →
    nestContainer ctx n = some (np, L) → w.getAppArgs.length = np + ni →
    nestInstType (m := CheckM) ctx (pureOps (.verified lim)) E (ctx.hiAt prog.length)
      ⟨n, us, w.getAppArgs.take np⟩ = .ok (ni, cty) →
    (∀ x ∈ w.getAppArgs.drop np, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    (anc = prog ∨ anc = []) →
    (∀ x ∈ w.getAppArgs.take np, x.bvarB = 0 ∧ Expr.WScoped (ctx.hiAt anc.length) x) →
    n ∈ grp.map (·.1) → PosTree.node prog anc ⟨n, us, w.getAppArgs.take np⟩ grp kids ∈ ts →
    PosD (pureOps (.verified lim)) E ctx (.frame anc us (w.getAppArgs.take np) grp) kids →
    FieldLeaf lim E ctx prog ts w (.nested b)

/-- **A walked field** `e` at the level `d`, of kind `k`, with the normal form
`closeTelescope bs d w`: the domains `bs` mention no member and no hole, `w` is a leaf, both
are framed at their levels, and wherever `e` is placed and well denoted it reads as the
function space over the opened domains into `w`, with `w` placed and well denoted at every
fit of the domains. -/
inductive FieldRead (lim : Nat) (E : Env) (M : Name → List Nat → V) (ψ : Name → Nat)
    (ctx : NestCtx) (prog : List NestHole) (ts : List PosTree)
    (d : Nat) (e : Expr) (k : NestFieldKind) : Expr → Prop where
  | intro {bs w} : (∀ x ∈ bs, Expr.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) x = false) →
    FieldLeaf lim E ctx prog ts w k →
    (∀ (i : Nat) b, bs[i]? = some b → Frame (d + i) b) → Frame (d + bs.length) w →
    (∀ {σ}, FvarsOk M ψ σ e → WellDenotedTy M ψ σ ρ₀ e →
      eval M ψ σ ρ₀ e = piTele (openTele M ψ ρ₀ σ d bs)
        (fun ys => eval M ψ (setFs σ d ys) ρ₀ w) ∧
      ∀ ys, FitsS (openTele M ψ ρ₀ σ d bs) ys →
        FvarsOk M ψ (setFs σ d ys) w ∧ WellDenotedTy M ψ (setFs σ d ys) ρ₀ w) →
    FieldRead lim E M ψ ctx prog ts d e k (closeTelescope bs d w)

/-- A leaf reached by one whnf step is a walked field without domains. -/
theorem FieldRead.leaf (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    (h : (pureOps (.verified lim)).whnf E d e = .ok w) (fr : Frame d e)
    (leaf : FieldLeaf lim E ctx prog ts w k) : FieldRead lim E M ψ ctx prog ts d e k w := by
  have ⟨fw, read⟩ := whnf_eval wf claims h fr
  refine .intro (bs := []) (by simp) leaf (by simp) fw (fun ok wd => ⟨(read ok wd).1, ?_⟩)
  intro ys hy
  rw [List.length_eq_zero_iff.mp hy.length_eq]
  exact (read ok wd).2

/-- **The derivation's `field` judgment gives a walked field.** -/
theorem fieldRead (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    (h : PosD (pureOps (.verified lim)) E ctx (.field prog d kb e k nd) ts) (fr : Frame d e) :
    FieldRead lim E M ψ ctx prog ts d e k nd := by
  generalize he : PosJ.field prog d kb e k nd = j at h
  induction h generalizing prog d kb e k nd with
  | const hw free =>
    cases he
    split
    · exact .leaf wf claims hw fr (.ordinary free)
    rename_i hn
    refine .intro (bs := []) (by simp) (.ordinary (by simpa using hn)) (by simp) fr
      (fun ok wd => ⟨rfl, ?_⟩)
    intro ys hy
    rw [List.length_eq_zero_iff.mp hy.length_eq]
    exact ⟨ok, wd⟩
  | @pi _ d _ _ a b _ _ _ hw _ free _ ih =>
    cases he
    have ⟨frame, read⟩ := whnf_eval wf claims hw fr
    have ⟨fa, wb, bb, lb, sa, sb⟩ := Rules.Frame.binder (.inr rfl) frame
    cases ih (Rules.Frame.open fa wb bb lb) rfl with
    | @intro bs w rest leaf binders fw body =>
      refine .intro (bs := a :: bs) (List.forall_mem_cons.mpr ⟨free, rest⟩) leaf ?_ ?_ ?_
      · intro i y hy
        cases i with
        | zero => exact (Option.some.inj hy : a = y) ▸ fa
        | succ i =>
          rw [show d + (i + 1) = d + 1 + i by omega]
          exact binders i y hy
      · rwa [List.length_cons, show d + (bs.length + 1) = d + 1 + bs.length by omega]
      intro σ ok wd
      have ⟨eq, valid, den, _⟩ := read ok wd
      have ⟨dom, cod⟩ := WD_forallE_hoist den
      have step := fun x hx => body (FvarsOk.open (valid.of_subset sa) (valid.of_subset sb)
        fa.1 wb hx dom) ⟨(WD_open wb.fvarsBelow x _).mpr (cod x hx).1,
          by rw [eval_open wb.fvarsBelow]; exact (cod x hx).2⟩
      constructor
      · rw [eq, eval_forallE, openTele, piTele_cons]
        refine piV_congr fun x hx => ?_
        rw [← eval_open (ty := a) wb.fvarsBelow x, (step x hx).1]
        rfl
      intro ys hy
      cases ys with
      | nil => exact hy.elim
      | cons x ys => exact (step x hy.1).2 ys hy.2
  | hole hw _ fn lo hi len free =>
    cases he
    exact .leaf wf claims hw fr (.hole (by split <;> simp) fn (nestHoleAt_of_root _ lo hi) len free)
  | frameHole hw _ fn lo _ atH free len =>
    cases he
    exact .leaf wf claims hw fr (.hole (by simp) fn (nestHoleAt_of_frame lo atH) len free)
  | contNew hw _ fn fresh container len quot free ds inst head frame _ =>
    cases he
    have scope := (whnf_eval wf claims hw fr).1.1
    exact .leaf wf claims hw fr (.nested fn fresh quot container len inst free (.inl rfl)
      (fun x hx => ⟨(ds x hx).1, WScoped.of_fvarsBelow
        (scope.getAppArgs x (List.mem_of_mem_take hx)) (Expr.fvarB_le (ds x hx).2)⟩)
      (List.mem_map_of_mem (f := (·.1)) (List.mem_of_mem_head? head)) List.mem_cons_self frame)
  | contHit hw _ fn fresh container len quot free ds inst mem frame _ =>
    cases he
    have scope := (whnf_eval wf claims hw fr).1.1
    exact .leaf wf claims hw fr (.nested fn fresh quot container len inst free (.inr rfl)
      (fun x hx => ⟨(ds x hx).1, WScoped.of_fvarsBelow
        (scope.getAppArgs x (List.mem_of_mem_take hx)) (Expr.fvarB_le (ds x hx).2)⟩) mem List.mem_cons_self frame)
  | _ => cases he

end ConLeche.Model.IndSig lim
