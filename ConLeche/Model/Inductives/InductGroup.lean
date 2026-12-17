module

public import ConLeche.Model.Inductives.Child
import ConLeche.Semantics.EvalGen
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.InferLeaves
import ConLeche.SetModel.IdxTuple
import ConLeche.Verify.InstLevels
import ConLeche.Verify.BinderLoop
import ConLeche.Model.Inductives.Fields
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.Inductives.RecCheckScope
import ConLeche.Verify.Shift

@[expose] public section

namespace ConLeche.Model
namespace IndSig
open Sem SetModel SetTheory Tower

universe w

variable {V : Type w} [SetTheory V] {E env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {M : Name → List Nat → V}
  {φ : Name → Nat} {σ : Nat → V} {n : Name} {us : List Level} {as : List Expr} {d : Nat}

theorem Opened.spine (wf : EnvWF E) (claims : HarvestClaims E M φ)
    (h : Opened E M φ σ d d (Expr.mkAppN (.const n us) as) (fun _ _ => True) true) :
    (∃ ci, E.find? n = some ci ∧ us.length = ci.toConstantVal.levelParams.length) ∧
    SpineOk (M n (lv φ us)) (as.map (eval M φ σ ρ₀)) ∧
    IsTy (appList (M n (lv φ us)) (as.map (eval M φ σ ρ₀))) := by
  cases h with
  | @intro e t eq fr inf wh ok =>
    have vals : FvarsOk M φ σ e := fun l hl => (ok l hl).2 (Expr.fvarLeaves_lt_of_wscoped fr.1 _ hl)
    have wd := (claims.infer inf fr σ vals).1
    have ⟨u, red⟩ := wh rfl
    have sort : ensureSortCore .verified false E d t = .ok u := by rw [ensureSortCore_eq, red]; rfl
    have mem := inferSort wf claims inf sort fr vals
    obtain ⟨g, ds, rfl, head, _, _, args, _, _⟩ := appParts eq fr vals
    cases g <;> simp only [Expr.ErasedEq] at head
    obtain ⟨rfl, rfl⟩ := head
    have ⟨_, fn⟩ := inferTypeCore_mkAppN_fn_inv ds inf
    have ⟨ci, hf, hu, _⟩ := ConLeche.Rules.inferTypeCore_const_inv_full fn
    have sp := ((WD_mkAppN_iff ds _).mp wd).2.2
    rw [eval_mkAppN_appList, eval_const, args] at mem
    exact ⟨⟨ci, hf, hu⟩, by rwa [eval_const, args] at sp, IsTy_of_mem_univ mem⟩

theorem majorSpine (scope : ClassGenScoped I.gen.g)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads M)
    {ls : List Nat} {xs args : List V} (inputs : Rules.RulesInputs b (I.recAssign ls))
    (fit : FitsS (I.recPrefix M ls) xs) (c : Fin I.gen.Ms.length)
    (hi : FitsS ((I.algebra M ls xs).indices c) args) :
    let C := I.row c
    (∃ ci, I.headEnv.find? C.ind = some ci ∧ C.lvls.length = ci.toConstantVal.levelParams.length) ∧
    SpineOk (I.heads M C.ind (lv (I.recAssign ls) C.lvls)) (I.arguments M ls xs c ++ args) ∧
    IsTy ((I.algebra M ls xs).major c args) := by
  have ⟨s, T, _, ht, pre⟩ := I.motiveAt scope c
  let d := I.p.nP + s
  let σ := setFs σ₀ 0 xs
  let τ := setFs σ d args
  unfold ClassGen.motiveTy at ht
  have ⟨⟨ds, maj⟩, hm, eq⟩ := Option.bind_eq_some_iff.mp ht
  simp only [Option.pure_def, Option.some.injEq] at eq
  subst T
  have ⟨ty, op, sty, len, indices, _⟩ := eval_classMajor (M := I.heads M) (φ := I.recAssign ls)
    scope c.isLt (Nat.le_add_right _ _) hm σ ρ₀
  have ⟨T, _, op', opened, form⟩ := ClassGen.major_inv hm
  obtain rfl := Option.some.inj (op'.symm.trans op)
  have sc := ScB.openPis_binders (f := I.gen.g.binder) (fun _ => rfl) opened sty
  have ⟨_, fv, _⟩ := ScB.openPis opened sty
  have ⟨_, hmaj⟩ := ClassGen.major_scoped scope (Nat.le_add_right _ _) hm
  rw [I.rowEq c] at op len form indices
  change instPisWith (I.row c).ds (I.gen.formerTysC.getD c default) = some T at op
  have ar : args.length = (I.row c).nIdx := hi.length_eq
  simp only [algebra, op, Option.getD_some] at hi
  have f : FitsS (openTele (I.heads M) (I.recAssign ls) ρ₀ σ d (ds.map I.gen.g.binder)) args :=
    (FitsS_of_heq (by rw [List.length_map, len]) indices args).mpr hi
  have ag : ∀ i, i < d → τ i = σ i := fun _ h => setFs_lt args h
  have claims := hb ▸ claimsOf inputs
  let p := d + ds.length
  have start := prefixCheck (p := p) (Γ := fun _ _ => True) (σ := τ)
    scope claims fit pre (by simp) ag
  have body : ScB (d + (ds.map I.gen.g.binder).length) (.forallE maj (.sort I.gen.g.elim)) := by
    rw [List.length_map]
    exact ⟨by simp only [Expr.WScoped, and_true]; exact hmaj.1,
      by simp [Expr.looseBVarsBounded, hmaj.2]⟩
  have done := start.endBody claims (closeOk_closeTelescope_of_scoped sc body)
    (fun i v h => ⟨by simp, fun _ => fitsSlot sc f h⟩)
  simp only [List.length_map] at done
  have reopen : (Expr.sort I.gen.g.elim).abstract1 p 0 = .sort I.gen.g.elim := rfl
  rw [← reopen] at done
  have q := (done.binder claims (by rfl)).1
  rw [form, ← hb] at q
  have ⟨head, sp, grade⟩ := q.spine b.wf (claimsOf inputs)
  rw [hb, List.map_append] at sp grade
  have vals := eval_fvars_setFsAt (M := I.heads M) (φ := I.recAssign ls) σ ρ₀
    (fs := ds) (d := d) (fun k v h => by have ⟨ty, eq, _⟩ := fv k v h; exact ⟨ty, eq⟩)
    (as := args) (by omega)
  have same : (I.row c).ds.map (eval (I.heads M) (I.recAssign ls) τ ρ₀) =
      I.arguments M ls xs c := by
    refine List.map_congr_left fun x hx => eval_congr_σ ag _ ?_
    rw [← I.rowEq c] at hx
    exact ((scope.ds c x hx).mono (Nat.le_add_right _ _)).1.fvarsBelow
  rw [len, ← ar, List.take_length] at vals
  rw [same, vals] at sp grade
  exact ⟨head, sp, grade⟩

variable {ls : List Nat} {xs args fs : List V} {c : Fin I.gen.Ms.length}

theorem Stored.validRead (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads M)
    (inputs : Rules.RulesInputs b (I.recAssign ls)) (fit : FitsS (I.recPrefix M ls) xs)
    (A : ClassModel env₂ (I.heads M) (I.row c)) (count : A.D.nIdx A.t = (I.row c).nIdx)
    (hi : FitsS ((I.algebra M ls xs).indices c) args) :
    ∃ a : I.Selected M ls xs c, a.toClassModel = A ∧
      FitsS (A.D.ids A.t (A.assign (I.recAssign ls)) (I.arguments M ls xs c)) args := by
  have ⟨⟨ci, lookup, levels⟩, sp, major⟩ := majorSpine scope b hb inputs fit c hi
  have ⟨cv, caps, found, lps, _, _, read, _⟩ := A.ok.2.2.1 A.t A.t.isLt
  rw [A.member, S.headKeep lookup] at found
  cases Option.some.inj found
  have lsLen : (lv (I.recAssign ls) (I.row c).lvls).length = cv.levelParams.length :=
    (List.length_map _).trans levels
  have mem := (b.const_ty _ _ lookup _ lsLen).2
  rw [hb] at mem
  have df : cv.type.allLevelParamsDefined cv.levelParams = true :=
    (b.wf.consts _ (Env.find?_mem lookup)).2.1
  rw [lps] at df
  change I.heads M (I.row c).ind (lv (I.recAssign ls) (I.row c).lvls) ∈ˢ
    eval (I.heads M) (Level.assign cv.levelParams (lv (I.recAssign ls) (I.row c).lvls)) σ₀ ρ₀ cv.type at mem
  rw [lps, ← A.mapped, eval_congr_φ (assign_map_self _ _) _ df, ← A.member, A.member, A.mapped,
    show eval _ _ _ _ cv.type = evalS (I.heads M) (A.assign (I.recAssign ls)) cv.type from rfl,
    read, ← piTele_append _ _ (fun _ => univ (A.D.w (A.assign (I.recAssign ls))))] at mem
  have l : (I.arguments M ls xs c).length = A.D.nP := by
    unfold arguments
    rw [List.length_map, A.dsLength]
  have len : (I.arguments M ls xs c ++ args).length = A.D.nP + A.D.nIdx A.t := by
    rw [List.length_append, l, count]
    exact congrArg (A.D.nP + ·) hi.length_eq
  have parts := FitsS_append _ _ l |>.mp
    (fitsS_of_spineOk mem sp major.ne_pt (len.trans (Nat.add_comm _ _)))
  have hp := (A.ok.1.parsFit _ A.t.isLt _ _).mp parts.1
  exact ⟨⟨A, scope, hp⟩, rfl, parts.2⟩

namespace Selected

variable (A : I.Selected M ls xs c)

theorem majorEq (hi : FitsS (A.D.ids A.t A.φ (I.arguments M ls xs c)) args) :
    (I.algebra M ls xs).major c args =
      SetTheory.app (A.D.carrier A.φ (I.arguments M ls xs c) A.t)
        (ptAt (A.D.u A.t A.φ) (mkTower args)) := by
  change appList (I.heads M (I.row c).ind (lv (I.recAssign ls) (I.row c).lvls))
      (I.arguments M ls xs c ++ args) = _
  rw [← A.member, ← A.mapped]
  exact A.ok.1.leaf A.t A.t.isLt _ _ _ A.params hi

theorem branchFrom (hi : FitsS (A.D.ids A.t A.φ (I.arguments M ls xs c)) args)
    {j : Nat} (h : A.D.HFits A.φ (I.arguments M ls xs c)
      (A.D.carrier A.φ (I.arguments M ls xs c)) (ptAt (A.D.u A.t A.φ) (mkTower args)) A.t j fs) :
    I.Branch M ls xs ⟨c, args, A.D.inj A.φ A.t j fs⟩ j fs := by
  have ⟨hj, hf, _, res⟩ := h
  have fin := A.indexFit hj hf
  have eq : args = A.target j fs := by
    apply List.ext_getElem (hi.length_eq.trans fin.length_eq.symm)
    intro i li ri
    have lt : i < A.D.nIdx A.t := hi.length_eq ▸ li
    have same := res i lt
    rw [projS_ptAt_mkTower (A.ok.1.idxOk _ _ A.params _ A.bound) hi lt,
      atD li, atD ri] at same
    exact same.symm
  exact A.branch.mpr ⟨hj, hf, eq, rfl⟩

end Selected

variable {p : BlockShape} {ψ : Name → Nat} {τ : Nat → V} {pfvs holes : List Expr} {f : Expr → Expr}

theorem matchValues {n : Nat} {A : TeleS V n} {as bs : List Expr}
    (h : targetParamsDefEq (pureOps .verified) E d f pfvs as bs = .ok true)
    (claims : HarvestClaims E M ψ) (ty : TeleTy A)
    (fit : FitsS A (as.map (eval M ψ σ ρ₀))) (fit' : FitsS A (bs.map (eval M ψ σ ρ₀)))
    (read : ∀ e, e.fvarB ≤ pfvs.length → eval M ψ τ ρ₀ (f (targetCanonParams pfvs e)) =
      eval M ψ σ ρ₀ e)
    (frame : ∀ e t, e.fvarB ≤ pfvs.length →
      inferTypeCore .verified false E d (f (targetCanonParams pfvs e)) = .ok t →
      Frame d (f (targetCanonParams pfvs e)) ∧ FvarsOk M ψ τ (f (targetCanonParams pfvs e))) :
    as.map (eval M ψ σ ρ₀) = bs.map (eval M ψ σ ρ₀) := by
  induction as generalizing bs n with
  | nil =>
    cases bs with
    | nil => rfl
    | cons => simp [targetParamsDefEq, pure, Except.pure] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [targetParamsDefEq, pure, Except.pure] at h
    | cons b bs =>
      unfold targetParamsDefEq at h
      split at h
      · rename_i bounded
        have ⟨sc, sb⟩ := Bool.and_eq_true_iff.mp bounded
        have ⟨_, sa⟩ := Bool.and_eq_true_iff.mp sc
        have sa := of_decide_eq_true sa
        have sb := of_decide_eq_true sb
        cases A with
        | nil => exact fit.elim
        | cons X T =>
          have ⟨domain, tail⟩ := TeleTy_cons.mp ty
          have ⟨ma, ta⟩ := FitsS_cons.mp fit
          have ⟨mb, tb⟩ := FitsS_cons.mp fit'
          have joined : eval M ψ σ ρ₀ a = eval M ψ σ ρ₀ b ∧
              targetParamsDefEq (pureOps .verified) E d f pfvs as bs = .ok true := by
            dsimp only at h
            split at h
            · rename_i eq
              rw [← read a sa, ← read b sb, beq_iff_eq.mp eq]
              exact ⟨rfl, h⟩
            have ⟨_, ia, h⟩ := exceptBind_ok h
            have ⟨_, ib, h⟩ := exceptBind_ok h
            have ⟨u, eq, h⟩ := exceptBind_ok h
            cases u
            · simp [pure, Except.pure] at h
            rw [pureOps_inferType] at ia ib
            rw [pureOps_isDefEq] at eq
            have ⟨fa, va⟩ := frame _ _ sa ia
            have ⟨fb, vb⟩ := frame _ _ sb ib
            have wd := fun ha hb => claims.defeq eq fa fb τ va vb (claims.infer ia fa τ va).1
              (claims.infer ib fb τ vb).1 ha hb
            apply And.intro _ h
            exact domain.eq_of_ne_pt ma mb fun ha hb => by
              rw [← read a sa] at ha
              rw [← read b sb] at hb
              rw [← read a sa, ← read b sb]
              exact wd ha hb
          have ⟨val, next⟩ := joined
          rw [List.map_cons, List.map_cons, ← val]
          have tb' : FitsS (T (eval M ψ σ ρ₀ a)) (bs.map (eval M ψ σ ρ₀)) := val.symm ▸ tb
          exact congrArg _ (ih next (tail _ ma) ta tb')
      · simp [pure, Except.pure] at h

theorem classMatchSplit {tys as bs : List Expr} {us vs : List Level}
    (h : targetClassMatch (pureOps .verified) E p tys pfvs us as vs bs = .ok true) :
    Level.isEquivList us vs = some true ∧
      targetParamsDefEq (pureOps .verified) E (pfvs.length + tys.length)
        (targetAbs p.memberNames (p.lps.map .param) (targetHoles tys pfvs.length)) pfvs as bs = .ok true := by
  unfold targetClassMatch at h
  split at h
  · rename_i lv
    exact ⟨beq_iff_eq.mp lv, h⟩
  simp [pure, Except.pure] at h

theorem canonLeaves {e : Expr} (ws : e.fvarsBelow pfvs.length) :
    ∀ l ∈ (targetCanonParams pfvs e).fvarLeaves, ∃ x ∈ pfvs, l ∈ x.fvarLeaves := by
  unfold targetCanonParams
  induction e with
  | fvar i ty =>
    have hi : i < pfvs.length := ws
    rw [Expr.replaceFVars, List.getElem?_eq_getElem hi, Option.getD_some]
    exact fun _ h => ⟨_, List.getElem_mem hi, h⟩
  | _ =>
    simp only [Expr.replaceFVars, Expr.fvarLeaves, List.mem_append, Expr.fvarsBelow] at *
    grind

theorem compareFrame {names : List Name} {ls : List Level} {e t : Expr}
    (h : ∀ x ∈ pfvs ++ holes, Expr.WScoped d x ∧ Expr.LeavesBounded x ∧ FvarsOk M ψ τ x)
    (he : e.fvarB ≤ pfvs.length)
    (run : inferTypeCore .verified false E d
      (targetAbs names ls holes (targetCanonParams pfvs e)) = .ok t) :
    Frame d (targetAbs names ls holes (targetCanonParams pfvs e)) ∧
      FvarsOk M ψ τ (targetAbs names ls holes (targetCanonParams pfvs e)) := by
  have ws := Expr.fvarsBelow_iff.mpr (Expr.fvarB_eq e ▸ he)
  have leaves : ∀ l ∈ (targetAbs names ls holes (targetCanonParams pfvs e)).fvarLeaves,
      ∃ x ∈ pfvs ++ holes, l ∈ x.fvarLeaves := by
    intro l hl
    rcases targetAbs_fvarLeaves _ l hl with src | ⟨x, hx, val⟩
    · have ⟨x, hx, leaf⟩ := canonLeaves ws l src
      exact ⟨x, List.mem_append_left _ hx, leaf⟩
    exact ⟨x, List.mem_append_right _ hx, val⟩
  refine ⟨⟨targetAbs_WScoped (fun x hx => (h x (List.mem_append_right _ hx)).1) _
    (targetCanonParams_WScoped (fun x hx => (h x (List.mem_append_left _ hx)).1) e ws),
    ConLeche.infer_full_bvarClosed (ConLeche.Rules.inferTypeCore_bridge run), ?_⟩, ?_⟩
  · intro l hl
    have ⟨x, hx, hf⟩ := leaves l hl
    exact (h x hx).2.1 l hf
  · intro l hl
    have ⟨x, hx, hf⟩ := leaves l hl
    exact (h x hx).2.2 l hf

theorem compareValue {names : List Name} {ls : List Level} (ρ : BVarIdx → V) {e : Expr}
    (pval : ∀ i, i < pfvs.length → ∃ ty, pfvs[i]? = some (.fvar i ty) ∧ τ i = σ i)
    (member : ∀ n i, names.findIdx? (· == n) = some i → i < holes.length → ∀ η : BVarIdx → V,
      eval M ψ τ η (holes.getD i default) = M n (ls.map (Level.eval ψ)))
    (sc : e.fvarsBelow pfvs.length) :
    eval M ψ τ ρ (targetAbs names ls holes (targetCanonParams pfvs e)) = eval M ψ σ ρ e := by
  unfold targetCanonParams
  induction e generalizing ρ with
  | fvar i ty =>
    have ⟨a, slot, val⟩ := pval i sc
    simp only [Expr.replaceFVars, slot, Option.getD_some, targetAbs, eval_fvar, val]
  | const n us =>
    rw [Expr.replaceFVars, targetAbs]
    split
    · rename_i h
      obtain rfl := beq_iff_eq.mp h
      split
      · rename_i i hf
        by_cases hi : i < holes.length
        · rw [eval_const, atD hi, ← atD hi default]
          exact member _ _ hf hi _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        rfl
      · rfl
    · rfl
  | lit => exact eval_fvar_irrel rfl _ _ _
  | app _ _ ih ih' => simp only [Expr.replaceFVars, targetAbs, eval_app, ih _ sc.1, ih' _ sc.2]
  | lam _ _ ih ih' => simp only [Expr.replaceFVars, targetAbs, eval_lam, ih _ sc.1, ih' _ sc.2]
  | forallE _ _ ih ih' => simp only [Expr.replaceFVars, targetAbs, eval_forallE, ih _ sc.1, ih' _ sc.2]
  | letE _ _ _ ih ih' ih'' => simp only [Expr.replaceFVars, targetAbs, eval_letE, ih' _ sc.2.1, ih'' _ sc.2.2]
  | proj _ _ _ ih => simp only [Expr.replaceFVars, targetAbs, eval_proj, ih _ sc]
  | _ => rfl
end IndSig

section
open SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {K : Nat} {A : Algebra V K}
  {M : Name → List Nat → V} {D : LfpDatum V} {ψ : Name → Nat} {ps qs : List V}

structure InductPair (D : LfpDatum V) (ψ : Name → Nat) (ps qs : List V) : Prop where
  small : FitsS (D.params ψ) ps
  full : FitsS (D.params ψ) qs
  idx : ∀ m, m < D.N → D.idx ψ ps m = D.idx ψ qs m
  lift : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
    TupleLe D.N (D.idx ψ ps) Y (D.carrier ψ qs) →
    ∀ m, m < D.N → ∀ t, t ∈ˢ D.idx ψ ps m → ∀ j fs, D.HFits ψ ps Y t m j fs →
      D.HFits ψ qs (D.carrier ψ qs) t m j fs

theorem InductPair.refl (cl : LfpClause M D) (fit : FitsS (D.params ψ) ps) :
    InductPair D ψ ps ps :=
  ⟨fit, fit, fun _ _ => rfl,
    fun Y hY le m hm t _ j fs =>
      cl.fitsMono ψ ps fit Y _ hY (lfpTuple_mem _ _ _ _) le m hm t j fs⟩

variable (P : Call V K → Prop) (uses : Fin K → Nat → Prop)

inductive InductTuple (D : LfpDatum V) (ψ : Name → Nat) (qs : List V) (Y : Nat → V) : Prop where
  | intro :
    (∀ m, m < D.N → ∀ c, uses c m →
      ∀ args, FitsS (D.ids m ψ qs) args → ∀ x,
        x ∈ˢ SetTheory.app (Y m) (ptAt (D.u m ψ) (mkTower args)) → P ⟨c, args, x⟩) →
    InductTuple D ψ qs Y

variable {P uses}

theorem InductTuple.holds {Y : Nat → V} (h : InductTuple P uses D ψ qs Y)
    {m : Nat} (hm : m < D.N) {c : Fin K} (hc : uses c m)
    {args : List V} (hi : FitsS (D.ids m ψ qs) args) {x : V}
    (hx : x ∈ˢ SetTheory.app (Y m) (ptAt (D.u m ψ) (mkTower args))) :
    P ⟨c, args, x⟩ := by
  have ⟨f⟩ := h
  exact f m hm c hc args hi x hx

end
end ConLeche.Model
