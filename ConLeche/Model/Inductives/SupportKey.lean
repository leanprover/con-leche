module

public import ConLeche.Model.Inductives.SupportRead
import ConLeche.Verify.InferLeaves
import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.Sound
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Rules.Bridge
import ConLeche.Semantics.EvalGen
import ConLeche.SetModel.PiTeleSort
import ConLeche.Model.Env.LfpFormer

public section

/-!
# A container key's instance type, read

At a container frame (`FrameAt`), `keyRead` reads a group member's instance type: it is
framed at the frame's depth, its free variables are the key parameters', it mentions no member
and no hole, it has `D.nIdx c` binders and is a well-denoted type; at parameter values that fit
`D` it reads as `D`'s hole type (the function space over the index telescope into the universe,
`LfpDatum.holeTy`), and at an index fit `D`'s universe level is the walk context's sort.  The
proof reads the member's family telescope (`familyDenoted`, `familyEval`), the key check as a
certificate run (`keySpine`, sound by `Rules.certsF_sound`), and the instance type's sort.
`values_fit`, `crestSafe`, `moveRel` (SupportMove.lean), `sameHole` (SupportJoint.lean) and
`supportNested` use it.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr}
  {φ : Name → Nat} {σ : Nat → V} {grp : List (Name × Expr)}

section
variable {E : Env} {m : EnvModel V E} {φ : Name → Nat}

/-- **The family telescope at the key's levels is closed and well denoted**: the member's stored
type, or its reduct. -/
theorem familyDenoted (claims : ∀ ψ, HarvestClaims lim E m.M ψ) {n : Name} {cv : ConstantVal} {caps : IndCaps}
    (found : E.find? n = some (.indInfo cv caps)) {us : List Level}
    (levels : us.length = cv.levelParams.length) {F : Expr}
    (run : familyTelescope (pureOps (.verified lim)) E cv caps = .ok F) (σ : Nat → V) :
    (F.instantiateLevelParams cv.levelParams us).hasFvar = false ∧
    (F.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true ∧
    WellDenotedTy m.M φ σ ρ₀ (F.instantiateLevelParams cv.levelParams us) := by
  have h := m.wf.consts _ (Env.find?_mem found)
  have free : cv.type.hasFvar = false := h.1
  have bd : cv.type.looseBVarsBounded 0 = true := h.2.2.2.1
  have wd : WellDenotedTy m.M φ σ ρ₀ (cv.type.instantiateLevelParams cv.levelParams us) :=
    (m.const_at found levels φ σ ρ₀).1
  rcases familyTelescope_cases run with ⟨_, rfl⟩ | ⟨_, cv', reduced, rfl⟩
  · exact ⟨by rw [Expr.hasFvar_instantiateLevelParams]; exact free,
      by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact bd, wd⟩
  unfold reducedFormer at reduced
  simp only [bind, Except.bind] at reduced
  split at reduced
  · exact nomatch reduced
  rename_i q step
  have ⟨bs, s⟩ := q
  obtain rfl := Except.ok.inj reduced
  have fr := frame0_of_closed free bd
  have sc := IndSig.telescopeScope m.wf step fr
  have den := (IndSig.telescopeDenoted m.wf (claims (Level.substFn φ cv.levelParams us))
    step fr (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar free))
    ⟨(WD_instLevels _ _ _ _).mp wd.1, by rw [← eval_instLevels]; exact wd.2⟩).1
  refine ⟨?_, ?_, ?_⟩
  · rw [Expr.hasFvar_instantiateLevelParams]
    exact Expr.not_hasFvar_of_fvarsBelow_zero sc.1.fvarsBelow
  · rw [Expr.looseBVarsBounded_instantiateLevelParams]
    exact sc.2
  exact ⟨(WD_instLevels _ _ _ _).mpr den.1, by rw [eval_instLevels]; exact den.2⟩

end

/-- A successful `checkSpineAt` run is a certificate list (`CertsF`). -/
theorem spineCertificate {d : Nat} {as : List Expr} {T : Expr}
    (h : checkSpineAt (pureOps (.verified lim)) E d T as = .ok ()) :
    ConLeche.Rules.CertsF E d T as := by
  induction as generalizing T with
  | nil => exact .nil
  | cons a as ih =>
    unfold checkSpineAt at h
    split at h
    · have ⟨_, ty, h⟩ := exceptBind_ok h
      have ⟨b, eq, h⟩ := exceptBind_ok h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        exact .cert (ConLeche.Rules.inferTypeCore_bridge ty)
          (ConLeche.Rules.isDefEqCore_bridge eq) (ih h)
      | false => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **The key check is a certificate run** of the key's parameters against the family telescope
at the key's levels. -/
theorem keySpine {ctx : NestCtx} {n : Name} {d : Nat} {cv : ConstantVal} {caps : IndCaps}
    {T : Expr} (hf : ctx.find? n = some (.indInfo cv caps))
    (family : familyTelescope (pureOps (.verified lim)) E cv caps = .ok T)
    (h : familyKeyCheck (pureOps (.verified lim)) E ctx.find? d n us ds = .ok ()) :
    ConLeche.Rules.CertsF E d (T.instantiateLevelParams cv.levelParams us) ds := by
  unfold familyKeyCheck at h
  rw [hf] at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · rw [family] at h
    exact spineCertificate h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem instResidual (as : List Expr) (T : Expr) : piResidual T as = instPisWith as T := by
  induction as generalizing T with
  | nil => rfl
  | cons a as ih => cases T <;> simp [piResidual, instPisWith, ih]

theorem bodySplit (a b : Nat) (T : Expr) : piBody (a + b) T = piBody b (piBody a T) := by
  induction a generalizing T with
  | zero => simp [piBody]
  | succ a ih =>
    rw [Nat.succ_add]
    cases T <;> simp [piBody, ih] <;> cases b <;> rfl

/-- A telescope of `a + b` binders over a sort reads as the function space over the appended
telescope into the universe. -/
theorem familyEval {T : Expr} {a b : Nat} {s : Level} {ρ : BVarIdx → V}
    (strip : (T.stripPis (a + b)).isSome = true) (body : piBody (a + b) T = .sort s) :
    eval m.M φ σ ρ T = piTele ((evalTele m.M φ σ a ρ T).append fun ps =>
      evalTele m.M φ σ b (pushList ps ρ) (piBody a T)) fun _ => univ (s.eval φ) := by
  rw [piTele_append, eval_piTele _ _ (stripPis_isSome_le (Nat.le_add_right _ _) strip)]
  refine piTele_congr _ fun xs _ => ?_
  rw [eval_piTele _ _ (stripPis_piBody _ _ _ strip), ← bodySplit, body]
  rfl

/-- Instantiating the parameters keeps the sort under the remaining binders. -/
theorem instBodySort {n : Nat} {T C : Expr} {s : Level}
    (strip : (T.stripPis (ds.length + n)).isSome = true) (shape : piBody (ds.length + n) T = .sort s)
    (op : instPisWith ds T = some C) : piBody n C = .sort s := by
  induction ds generalizing T with
  | nil =>
    have eq : T = C := Option.some.inj op
    subst C
    exact Nat.zero_add n ▸ shape
  | cons a ds ih =>
    rw [List.length_cons, Nat.succ_add] at shape strip
    obtain ⟨A, B, rfl, rest⟩ := stripPis_succ strip
    apply ih (T := B.instantiate1 a) (Expr.stripPis_instantiate1_isSome _ _ rest) _ op
    rw [piBody_instantiate1 _ _ _ rest]
    change (piBody (ds.length + n) B).instantiate1 a _ = _
    rw [show piBody (ds.length + n) B = .sort s from shape]
    rfl

/-- A telescope over a sort mentions only what its binders mention. -/
theorem occurrencesOfPi {T : Expr} {n : Nat} {s : Level} {names : List Name} {lo hi : Nat}
    (strip : (T.stripPis n).isSome = true) (shape : piBody n T = .sort s)
    (free : (T.piBinders.1.any fun b => b.nestOcc names lo hi) = false) :
    T.nestOcc names lo hi = false := by
  induction n generalizing T with
  | zero => change T = _ at shape; rw [shape]; rfl
  | succ n ih =>
    obtain ⟨A, B, rfl, rest⟩ := stripPis_succ strip
    rw [Expr.piBinders, List.any_cons, Bool.or_eq_false_iff] at free
    exact Bool.or_eq_false_iff.mpr ⟨free.1, ih rest shape free.2⟩

namespace FrameAt lim
variable (F : FrameAt lim m ctx prog us ds grp D)
include F

/-- **A group member's instance type, read** at a valuation placing the key's parameters:
framed, with its free variables among the parameters', free of members and holes, with
`D.nIdx c` binders and well denoted; at fitting parameter values it reads as `D.holeTy`, and at
an index fit `D`'s universe level is the walk context's sort. -/
theorem keyRead (inputs : ∀ ψ, Rules.RulesInputs m ψ)
    {p : Name × Expr} (hp : p ∈ grp) (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e)
    (place : ∀ e ∈ ds, FvarsOk m.M φ σ e) :
    let c := D.names.idxOf p.1
    let q := assign D φ us
    let ps := values m.M φ ds σ
    Frame (ctx.hiAt prog.length) p.2 ∧
    (∀ l ∈ p.2.fvarLeaves, ∃ e ∈ ds, l ∈ e.fvarLeaves) ∧
    p.2.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false ∧
    p.2.piBinders.1.length = D.nIdx c ∧
    WellDenotedTy m.M φ σ ρ₀ p.2 ∧
    (FitsS (D.params q) ps → eval m.M φ σ ρ₀ p.2 = D.holeTy q ps c ∧
      ∀ is, FitsS (D.ids c q ps) is → D.w q = ctx.sort.eval φ) := by
  let c := D.names.idxOf p.1
  let q := assign D φ us
  let ps := values m.M φ ds σ
  have ⟨hc, member⟩ := F.member_index hp
  have ⟨np, cs, ct, _⟩ := F.own.ctors c hc
  rw [← nestContainer_ctx F.lookup] at ct
  have hnp := (F.install hc ct).1
  subst np
  have ⟨ni, inst⟩ := F.inst p hp
  have ⟨cv, caps, T, hf, family, facts⟩ := nestInstType_inv inst
  have found : E.find? p.1 = some (.indInfo cv caps) := (F.lookup _).symm ▸ hf
  let C : TargetMajor := ⟨p.1, us, ds, D.nP, ni, cs, none, [], []⟩
  let A : IndSig.ClassModel E m.M C :=
    ⟨D, ⟨c, hc⟩, m.lfp_ok D F.stored, F.own, member, F.levels,
      (nestContainer_ctx F.lookup _).symm.trans (by change nestContainer ctx p.1 = _; rwa [← member]), F.params,
      (fun h => nomatch h), fun fit _ hi => m.former_app_eq F.stored hi fit⟩
  let B := T.instantiateLevelParams cv.levelParams us
  have ⟨free, bound, wd⟩ := familyDenoted (φ := φ) (fun ψ => harvestClaims_of_inputs (inputs ψ))
    found facts.lvls family σ
  have ⟨s, read⟩ := A.readFamily m rfl (harvestClaims_of_inputs (inputs (A.assign φ))) found found
      family
  have ⟨fr, _, ok⟩ := Rules.frame_closed (M := m.M) (φ := φ) (σ := σ)
    (d := ctx.hiAt prog.length) free bound
  have ⟨_, peel⟩ := Rules.certsF_sound m (inputs φ) (keySpine hf family (F.key p hp))
    fr args σ ok place wd.1
  have closed := fun e h => (args e h).2.1
  have W := Rules.WD_of_peelFit ds peel (by rw [instResidual]; exact facts.inst)
  have sh := read.strip
  have shape := read.sort
  change (B.stripPis (D.nP + D.nIdx c)).isSome = true at sh
  change piBody (D.nP + D.nIdx c) B = .sort s at shape
  have sh0 := sh
  have shape0 := shape
  rw [← F.params] at sh shape
  have sr := instBodySort sh shape facts.inst
  have shr := instPisWith_stripPis facts.inst sh
  have ⟨count, srt⟩ := IndSig.sortedBinders shr sr
  have ⟨s', srt', equiv⟩ := facts.sort
  have se := Expr.sort.inj (srt.symm.trans srt')
  subst s'
  have app := evalTele_instPisWith (M := m.M) (φ := φ) σ ds ρ₀ _ facts.inst closed sh
  have fvs : ∀ l ∈ p.2.fvarLeaves, ∃ e ∈ ds, l ∈ e.fvarLeaves := by
    intro l hl
    rcases fvarLeaves_instPisWith facts.inst l hl with old | new
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar free] at old
      exact nomatch old
    exact new
  refine ⟨⟨wscoped_instPisWith (fun e h => (args e h).1) fr.1 facts.inst,
    looseBVarsBounded_instPisWith closed bound facts.inst,
    fun l hl => ?_⟩, fvs, occurrencesOfPi shr sr facts.occ, count, ?_, ?_⟩
  · have ⟨e, he, hit⟩ := fvs l hl
    exact (args e he).2.2 l hit
  · refine ⟨W, ?_⟩
    rw [eval_piTele _ _ shr, sr]
    exact IsTy_piTele _ fun _ _ => IsTy_univ _
  intro fit
  have pars := (A.ok.1.parsFit c hc q ps).mpr fit
  have pre : FitsS (evalTele m.M φ σ D.nP ρ₀ B) ps := by
    rw [← F.params]
    exact Rules.fitsS_of_peelFit ds closed
      (stripPis_isSome_le (Nat.le_add_right _ _) sh) peel
  have value := read.value
  change eval m.M φ σ₀ ρ₀ B = piTele (D.pars c q) fun ps =>
    piTele (D.ids c q ps) fun _ => univ (D.w q) at value
  rw [← eval_fvar_irrel free σ σ₀, familyEval (m := m) sh0 shape0,
    ← piTele_append (D.pars c q) (D.ids c q) (fun _ => (univ (D.w q) : V))] at value
  have tail := piTele_univ_tail_eq value pre pars
  change (piTele (evalTele m.M φ σ (D.nIdx c) _ (piBody D.nP B)) fun _ =>
    univ (s.eval φ)) = _ at tail
  rw [eval_piTele _ _ shr, sr, app.1, F.params]
  refine ⟨tail, fun is hi => ?_⟩
  exact (piTele_univ_fitsS_of_eq tail.symm hi).2.trans (Level.isEquiv_sound equiv φ)

end FrameAt lim
end ConLeche.Model
