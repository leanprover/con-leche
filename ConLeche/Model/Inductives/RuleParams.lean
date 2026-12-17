module

public import ConLeche.Model.Inductives.PrefixCheck
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Shift
import ConLeche.Verify.Subst
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.IotaSound
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.GenRecScoped

public section

/-!
# A class's parameters and its decoded majors

At a fitting recursor prefix, a class's parameter arguments (`I.arguments`) fit its class
model's parameter telescope (`Stored.classFit`): the generated minor premise types apply each
constructor to them, and the checker typed that application (`Opened.fit`).  `Selected`
packages a class model with that fit, and reads the algebra's decoding of a major as the
datum's encoding (`Selected.branch`, `Selected.invert`, `Selected.recover`).  The last section
relates a located rule's levels and parameters to the class's (`RuleAt.compared`,
`RuleAt.parameters`), the form the firing laws state them in.  The uniqueness, induction and
firing proofs consume `Selected`.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {φ : Name → Nat} {σ : Nat → V} {p d : Nat} {f a t : Expr}

variable {Γ : Nat → Expr → Prop}

/-- An `Opened` application has `Opened` head and argument. -/
theorem Opened.app {s : Bool} (h : Opened E M φ σ p d (.app f a) Γ s) :
    Opened E M φ σ p d f Γ false ∧ Opened E M φ σ p d a Γ false := by
  cases h with
  | @intro e _ eq fr inf _ ok =>
    cases e <;> simp only [Expr.ErasedEq] at eq
    have ⟨_, _, _, fn, _, _, _, arg, _⟩ := inferTypeCore_app_inv' inf
    have ⟨ff, fa⟩ := Rules.Frame.app fr
    exact ⟨.intro eq.1 ff fn (by simp) (fun l hl => ok l (Rules.LeavesSub.app_fn l hl)),
      .intro eq.2 fa arg (by simp) (fun l hl => ok l (Rules.LeavesSub.app_arg l hl))⟩

theorem Opened.fn {as : List Expr} (h : Opened E M φ σ p d (Expr.mkAppN f as) Γ false) :
    Opened E M φ σ p d f Γ false := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => exact (ih (f := .app f a) h).app.1

/-- An expression equal up to annotations to `f` applied to `as` is an application of its own,
with the same argument values. -/
theorem appParts {as : List Expr} (h : Expr.ErasedEq a (Expr.mkAppN f as))
    (fr : Frame d a) (valid : FvarsOk M φ σ a) :
    ∃ g ds, a = Expr.mkAppN g ds ∧ Expr.ErasedEq g f ∧
      (∀ e ∈ ds, Frame d e) ∧ (∀ e ∈ ds, FvarsOk M φ σ e) ∧
      ds.map (eval M φ σ ρ₀) = as.map (eval M φ σ ρ₀) ∧ Frame d g ∧ FvarsOk M φ σ g := by
  induction as generalizing f with
  | nil => exact ⟨a, [], rfl, h, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, fr, valid⟩
  | cons b bs ih =>
    have ⟨g, ds, he, eq, frames, vals, args, fg, vg⟩ := ih (f := .app f b) h
    cases g <;> simp only [Expr.ErasedEq] at eq
    rename_i u v
    have ⟨fu, fv⟩ := Rules.Frame.app fg
    refine ⟨u, v :: ds, he, eq.1, List.forall_mem_cons.mpr ⟨fv, frames⟩,
      List.forall_mem_cons.mpr ⟨vg.of_subset Rules.LeavesSub.app_arg, vals⟩,
      ?_, fu, vg.of_subset Rules.LeavesSub.app_fn⟩
    rw [List.map_cons, List.map_cons, args, annotation eq.2]

/-- The checker's typing of an application gives the argument certificates of the rules tier. -/
theorem inferredArgs {as : List Expr} {T : Expr}
    (inf : inferTypeCore .verified false E d (Expr.mkAppN f as) = .ok t)
    (fn : inferTypeCore .verified false E d f = .ok T) (strip : (T.stripPis as.length).isSome = true) :
    ConLeche.Rules.CertsF E d T as := by
  induction as generalizing f T with
  | nil => exact .nil
  | cons a as ih =>
    have ⟨_, app⟩ := inferTypeCore_mkAppN_fn_inv as (f := .app f a) inf
    obtain ⟨_, _, _, h, wh, rfl, _, ha, eq⟩ := inferTypeCore_app_inv' app
    have same := Except.ok.inj (h.symm.trans fn)
    subst T
    obtain ⟨_, _, rfl, tail⟩ := stripPis_succ strip
    obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (whnf_forallE_eq wh).symm
    exact .cert (ConLeche.Rules.inferTypeCore_bridge ha) ((ConLeche.Rules.bridgeAt E _).2.2.1 eq)
      (ih inf app (Expr.stripPis_instantiate1_isSome _ 0 tail))

/-- **A checked constant application's arguments fit its type**: for an `Opened` application of
the constant `n`, the argument values fit the telescope of `n`'s declared type. -/
theorem Opened.fit {b : EnvModel V E} (inputs : Rules.RulesInputs b φ) {n : Name}
    {us : List Level} {ds : List Expr}
    (h : Opened E b.M φ σ p d (Expr.mkAppN (.const n us) ds) Γ false)
    (sc : Expr.WScoped p (Expr.mkAppN (.const n us) ds)) :
    ∃ ci, E.find? n = some ci ∧
      ((ci.toConstantVal.type.stripPis ds.length).isSome = true →
        FitsS (teleS b.M φ ds.length
          (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us))
          (ds.map (eval b.M φ σ ρ₀))) := by
  cases h with
  | @intro a _ eq fr inf _ ok =>
    have ws := scopeBack eq fr.1 sc
    have valid : FvarsOk b.M φ σ a := fun l hl => (ok l hl).2 (Expr.fvarLeaves_lt_of_wscoped ws _ hl)
    obtain ⟨g, as, rfl, head, frames, vals, args, fg, vg⟩ := appParts eq fr valid
    cases g <;> simp only [Expr.ErasedEq] at head
    obtain ⟨rfl, rfl⟩ := head
    rename_i lvls
    have ⟨_, fn⟩ := inferTypeCore_mkAppN_fn_inv as inf
    obtain ⟨ci, hf, _, rfl⟩ := ConLeche.Rules.inferTypeCore_const_inv_full fn
    refine ⟨ci, hf, fun strip => ?_⟩
    have len : as.length = ds.length := by simpa using congrArg List.length args
    rw [← len] at strip
    have sh := Expr.stripPis_instantiateLevelParams_isSome ci.toConstantVal.levelParams lvls _ strip
    have ⟨frame, sub, _⟩ := Rules.infer_sound b inputs (ConLeche.Rules.inferTypeCore_bridge fn) fg
    have wd := ((claimsOf inputs).infer fn fg σ vg).2.1.1
    have peel := (Rules.certsF_sound b inputs (inferredArgs inf fn sh) frame frames σ
      (vg.of_subset sub) vals wd).2
    have fit := Rules.fitsS_of_peelFit _ (fun a ha => (frames a ha).2.1) sh peel
    rw [args, len] at fit
    unfold teleS
    rw [← evalTele_fvar_irrel σ σ₀ _ ρ₀ (by
      rw [Expr.hasFvar_instantiateLevelParams]
      exact (b.wf.consts _ (Env.find?_mem hf)).1)]
    exact fit

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {N M : Name → List Nat → V}
  {xs : List V} {ls : List Nat}

theorem mkAppend (f : Expr) (as bs : List Expr) :
    Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

/-- A declaration of the formers' and constructors' environment is a declaration of `env₂`. -/
theorem Stored.headKeep (S : I.Stored) {n : Name} {ci : ConstantInfo}
    (found : I.headEnv.find? n = some ci) : env₂.find? n = some ci := by
  rcases atDelta I.headLayout found with old | new
  · exact S.keep _ _ old
  rw [← Env.find?_name found]
  exact S.find (I.headSub.subset new)

/-- The application of branch `j`'s constructor to the class's parameters, in the minor premise's
conclusion, is `Opened` at a fitting prefix. -/
theorem Stored.ctorCheck (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (claims : HarvestClaims I.headEnv (I.heads M) (I.recAssign ls))
    (fit : FitsS (I.recPrefix M ls) xs)
    (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length) :
    ∃ d, Opened I.headEnv (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) I.p.nP d
      (Expr.mkAppN (.const ((I.branches c).get j).cv.name (I.row c).lvls) (I.row c).ds)
      (fun _ _ => True) false := by
  have ⟨_, _, _, form, pre⟩ := S.minorAt scope c j
  cases form with
  | intro _ _ _ _ fields body =>
    have ty := prefixCheck (p := I.p.nP) (Γ := fun _ _ => True) (σ := setFs σ₀ 0 xs)
      scope claims fit pre (by simp) (fun _ _ => rfl)
    have read := ty.endBody claims (closeOk_closeTelescope_of_scoped fields body)
      (fun i b _ => ⟨by simp, by omega⟩)
    unfold ClassGen.conclusion at read
    rw [I.rowEq, Expr.mkAppN_append_one] at read
    have call := read.app.2
    rw [mkAppend] at call
    exact ⟨_, call.fn⟩

/-- **The class's parameters fit its class model** at a fitting prefix, and the branch's
constructor is declared in the formers' and constructors' environment. -/
theorem Stored.classFit (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads M) (inputs : Rules.RulesInputs b (I.recAssign ls))
    (fit : FitsS (I.recPrefix M ls) xs) (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length)
    (A : ClassModel env₂ N (I.row c)) (ag : AgreeOn I.headEnv (I.heads M) N) :
    FitsS (A.D.params (A.assign (I.recAssign ls))) (I.arguments M ls xs c) ∧
      (I.headEnv.find? ((I.branches c).get j).cv.name).isSome := by
  let x := (I.branches c).get j
  have ⟨_, check⟩ := S.ctorCheck scope (hb ▸ claimsOf inputs) fit c j
  rw [← hb] at check
  have sc : ScB I.p.nP (Expr.mkAppN (.const x.cv.name (I.row c).lvls) (I.row c).ds) := by
    rw [← I.rowEq]
    exact ScB.mkAppN (ScB.const _ _ _) (scope.ds c)
  have ⟨ci, lookup, good⟩ := check.fit inputs sc.1
  have hit := I.branchAt c j
  have ⟨hj, name, np, nf, levels, strip, t, found⟩ := A.entries.2 _
    (List.getElem?_eq_some_iff.mp hit).1 _ _ hit
  have eq := Option.some.inj ((S.headKeep lookup).symm.trans found)
  subst ci
  have res := (b.wf.consts _ (Env.find?_mem lookup)).2.2.1
  change x.cv.type.constsResolve I.headEnv = true at res
  change (x.cv.type.stripPis (I.row c).ds.length).isSome = true → _ at good
  have params := good (by rw [A.args]; exact stripPis_isSome_le (Nat.le_add_right _ _) strip)
  change FitsS (teleS b.M (I.recAssign ls) (I.row c).ds.length
    (x.cv.type.instantiateLevelParams x.cv.levelParams (I.row c).lvls))
    ((I.row c).ds.map (eval b.M (I.recAssign ls) (setFs σ₀ 0 xs) ρ₀)) at params
  change x.cv.levelParams = _ at levels
  unfold teleS at params
  rw [hb, A.args, ← np, levels, evalTele_instLevels, evalTele_congr_M ag _ _ res] at params
  rw [← name, ← np, ← nf] at found
  exact ⟨A.ok.2.2.2.2.2.1 _ A.t.isLt _ hj _ _ found _ _ params, by rw [lookup]; rfl⟩

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {M : Name → List Nat → V}
  {c : Fin I.gen.Ms.length} {ls : List Nat} {xs args fs : List V} {j : Nat} {x : V}

/-- **A class model at a prefix**: a class model of class `c` in the head model whose parameter
telescope admits the class's parameter arguments at the prefix `xs`. -/
structure Selected (I : IndSig env block raw env₂) (M : Name → List Nat → V)
    (ls : List Nat) (xs : List V) (c : Fin I.gen.Ms.length) extends
    ClassModel env₂ (I.heads M) (I.row c) where
  scope : ClassGenScoped I.gen.g
  params : FitsS (D.params (toClassModel.assign (I.recAssign ls))) (I.arguments M ls xs c)

namespace Selected

variable (A : I.Selected M ls xs c)

/-- The class model's level assignment at the recursor levels `ls`. -/
noncomputable abbrev φ := A.assign (I.recAssign ls)
/-- The carriers at the class's parameters. -/
noncomputable abbrev holes := A.D.holes A.φ (I.arguments M ls xs c)
  (A.D.carrier A.φ (I.arguments M ls xs c))
/-- Constructor `j`'s field telescope at the class's parameters. -/
noncomputable abbrev fields (j : Nat) := A.D.fields A.φ A.t j (I.arguments M ls xs c) A.holes
/-- Constructor `j`'s result indices at the class's parameters. -/
noncomputable abbrev target (j : Nat) := A.D.resIdx A.φ A.t j (I.arguments M ls xs c) A.holes

theorem count : (I.branches c).length = A.D.nctors A.t :=
  (classCtorsOf_run (I.branchRun c)).1.trans A.entries.1

/-- Branch `k`, read in the class model (`ClassModel.declared`). -/
theorem read (k : Fin (I.branches c).length) (fs : List V) :
    let b := (I.branches c).get k
    k.val < A.D.nctors A.t ∧
    (FitsS (evalTele (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) b.nF ρ₀ b.tyD) fs ↔
      FitsS (A.fields k) fs) ∧
    (FitsS (A.fields k) fs →
      ((piBody b.nF b.tyD).getAppArgs.drop (I.row c).nPc).map (I.localEval M ls xs fs) =
        A.target k fs ∧
      appList (I.heads M b.cv.name (lv (I.recAssign ls) (I.row c).lvls))
        (I.arguments M ls xs c ++ fs) = A.D.inj A.φ A.t k fs) :=
  A.declared (ψ := I.recAssign ls) (σ := setFs σ₀ 0 xs) (fs := fs) (I.branchAt c k)
    (declaredBranch c k) (fun e he => (A.scope.ds c e ((I.rowEq c).symm ▸ he)).2) A.params

/-- **Decoding is the datum's encoding**: a major decodes as `(j, fs)` exactly when `fs` fits
constructor `j`'s fields, the indices are its result indices and the major is its encoding. -/
theorem branch :
    I.Branch M ls xs ⟨c, args, x⟩ j fs ↔
      j < A.D.nctors A.t ∧ FitsS (A.fields j) fs ∧
        args = A.target j fs ∧ x = A.D.inj A.φ A.t j fs := by
  constructor
  · intro h
    cases h with
    | intro _ k _ hf =>
      have ⟨hj, iff, eq⟩ := A.read k fs
      exact ⟨hj, iff.mp hf, eq (iff.mp hf)⟩
  rintro ⟨hj, hf, rfl, rfl⟩
  let k : Fin (I.branches c).length := ⟨j, Nat.lt_of_lt_of_eq hj A.count.symm⟩
  have ⟨_, iff, eq⟩ := A.read k fs
  have h := Branch.intro (I := I) (M := M) (ls := ls) (xs := xs) c k fs (iff.mpr hf)
  rw [(eq hf).1, (eq hf).2] at h
  exact h

/-- In a sound algebra, every valid major of the class is a constructor's encoding. -/
theorem invert (sound : (I.algebra M ls xs).Sound)
    (h : (I.algebra M ls xs).Valid ⟨c, args, x⟩) :
    ∃ j fs, j < A.D.nctors A.t ∧ FitsS (A.fields j) fs ∧
      args = A.target j fs ∧ x = A.D.inj A.φ A.t j fs := by
  have ⟨j, fs, hj⟩ := sound.induction (fun a => ∃ j fs, I.Branch M ls xs a j fs)
    (fun _ j fs h _ => ⟨j, fs, h⟩) _ h
  exact ⟨j, fs, A.branch.mp hj⟩

theorem bound : A.t.val < A.D.N := Nat.lt_of_lt_of_le A.t.isLt A.ok.1.kN

theorem indexFit (hj : j < A.D.nctors A.t) (hf : FitsS (A.fields j) fs) :
    FitsS (A.D.ids A.t A.φ (I.arguments M ls xs c)) (A.target j fs) :=
  A.ok.1.resIdxFit _ _ A.params _ A.bound j hj fs hf

/-- A valid major that is constructor `j`'s encoding of `fs` at some level assignment, and not
the point, decodes as `(j, fs)`. -/
theorem recover {φ : Name → Nat} (hj : j < A.D.nctors A.t)
    (len : fs.length = A.D.nF A.t j) (sound : (I.algebra M ls xs).Sound)
    (h : (I.algebra M ls xs).Valid ⟨c, args, A.D.inj φ A.t j fs⟩)
    (ne : A.D.inj φ A.t j fs ≠ pt) :
    I.Branch M ls xs ⟨c, args, A.D.inj φ A.t j fs⟩ j fs := by
  have ⟨k, ys, hk, hy, indices, eq⟩ := A.invert sound h
  have nz : A.D.w A.φ ≠ 0 := fun hz => ne (eq.trans (A.ok.1.mkZero _ hz _ _ _))
  have nz' : A.D.w φ ≠ 0 := fun hz => ne (A.ok.1.mkZero _ hz _ _ _)
  have frame := A.ok.1.injFrame _ _ nz' nz A.t j fs
  obtain ⟨rfl, rfl⟩ := A.ok.1.mkInj _ nz _ A.bound j fs k ys hj hk len hy.length_eq
    (frame.symm.trans eq)
  exact A.branch.mpr ⟨hj, hy, indices, frame⟩

end Selected

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {r : RecShape} {rl : RecRule}
  {M N : Name → List Nat → V} {ψ : Name → Nat} {us : List Level} {xs : List V}

/-- A block member's class takes the block's parameters at the block's level parameters. -/
theorem memberArgs {c : Fin I.gen.Ms.length} (h : (I.row c).member.isSome) :
    (I.row c).nPc = I.p.nP ∧ (I.row c).ds = I.gen.ctx.params.take I.p.nP ∧
      (I.row c).lvls = I.p.lps.map .param := by
  have ⟨_, _, _, eq, ⟨run⟩⟩ := I.rowRun c
  rw [eq] at h ⊢
  cases run.major with
  | member => exact ⟨rfl, rfl, rfl⟩
  | outside => exact nomatch h

namespace RuleAt

variable (q : I.RuleAt r rl)

/-- A nested rule's levels and pins use only the recursor's level parameters and constants of the
formers' and constructors' environment. -/
theorem nested (h : (I.row q.c).member = none) :
    (∀ l ∈ (I.row q.c).lvls, l.allParamsDefined r.cvR.levelParams = true) ∧
    ∀ e ∈ (I.row q.c).ds,
      (Expr.abstractPrefix r.rP 0 e).allLevelParamsDefined r.cvR.levelParams = true ∧
      (Expr.abstractPrefix r.rP 0 e).constsResolve I.headEnv = true := by
  have lt : q.i.val < I.out.length := by rw [I.gen.out_length]; exact q.i.isLt
  have ⟨rc, t, _, _, hr, hc, _, ho, _⟩ := I.gen.out_at lt
  obtain rfl := Option.some.inj (hr.symm.trans q.record)
  have eq := Option.some.inj (hc.symm.trans q.slot)
  subst t
  rw [I.rowEq] at ho
  have ⟨_, lvls, pins, _⟩ := I.gen.nestedRead ho h
  simp only [BlockShape.rulePrefixAt, List.getD_eq_getElem?_getD, q.record, Option.getD_some] at pins
  refine ⟨lvls, fun e he => ?_⟩
  have ⟨_, defn, res, _⟩ := pins _ (List.mem_map_of_mem he)
  exact ⟨defn, res⟩

/-- **The rule's comparand levels** are the class's levels at the recursor levels `us`. -/
theorem compared (A : ClassModel env₂ N (I.row q.c)) (hu : us.length = r.cvR.levelParams.length)
    (cv : ConstantVal) (levels : cv.levelParams = A.D.lps) (np : Nat) :
    let cmp := cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us
    cmp.length = A.D.lps.length ∧
      lv ψ cmp = lv (I.recAssign (lv ψ us)) (I.row q.c).lvls := by
  have pair : cmpLevels {rl with fire := recFire I.p r} np r.cvR cv r.rP us =
      (I.row q.c).lvls.map (Level.subst r.cvR.levelParams us) ∧
      ∀ l ∈ (I.row q.c).lvls, l.allParamsDefined r.cvR.levelParams = true := by
    rw [q.fire]
    unfold generatedFire
    cases h : (I.row q.c).member with
    | none => exact ⟨rfl, (q.nested h).1⟩
    | some t =>
      have hm : (I.row q.c).member.isSome := by rw [h]; rfl
      refine ⟨by rw [A.plain hm, List.map_map]; simp [cmpLevels, recFireComparands, levels,
        Function.comp_def], ?_⟩
      rw [(memberArgs hm).2.2, q.levels]
      intro l hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      simp [Level.allParamsDefined, recLps]
      split <;> simp [hp]
  rw [pair.1]
  refine ⟨(List.length_map _).trans A.levels, ?_⟩
  unfold recAssign lv
  rw [List.map_map, ← q.levels]
  refine List.map_congr_left fun l hl => ?_
  rw [Function.comp_apply, Level.eval_subst]
  exact Level.eval_ext (pair.2 l hl) (fun p hp => (assign_map_eval ψ _ _ hu p hp).symm)

include q in
theorem nP_le (scope : ClassGenScoped I.gen.g) : I.p.nP ≤ r.rP := by
  rw [q.prefixLen]
  change I.gen.g.nP ≤ I.gen.g.pre.length
  rw [(ClassGen.prefixBinders_scoped scope scope.pre).1]
  exact Nat.le_add_right _ _

/-- **The rule's parameters**: the class's parameter arguments at a prefix `xs` are the values
`RuleParamsRead` asks for (the prefix's leading values, or the nested rule's pins). -/
theorem parameters (scope : ClassGenScoped I.gen.g) (ag : AgreeOn I.headEnv (I.heads M) N)
    (size : (I.row q.c).ds.length = (I.row q.c).nPc)
    (hu : us.length = r.cvR.levelParams.length) (hx : xs.length = r.rP) :
    RuleParamsRead N ψ r.cvR (I.row q.c).nPc us {rl with fire := recFire I.p r} xs
      (I.arguments M (lv ψ us) xs q.c) := by
  have le := q.nP_le scope
  have ds := fun e he => scope.ds q.c e ((I.rowEq q.c).symm ▸ he)
  rw [q.fire]
  unfold generatedFire
  cases h : (I.row q.c).member with
  | some t =>
    have ⟨np, eq, _⟩ := memberArgs (I := I) (c := q.c) (by rw [h]; rfl)
    have hl : I.gen.ctx.params.length = I.p.nP := scope.params_len
    rw [np]
    unfold arguments
    rw [eq, List.take_of_length_le (Nat.le_of_eq hl)]
    refine ⟨(List.length_map _).trans hl, fun i hi => ?_⟩
    have lt : i < I.gen.ctx.params.length := by omega
    have ⟨a, var, _⟩ := scope.params i _ (List.getElem?_eq_getElem lt)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
      Option.map_some, Option.getD_some, var, localEval, eval_fvar]
    simpa using setFs_at (σ := σ₀) (i := 0) (k := i) xs (by omega)
  | none =>
    refine ⟨(List.length_map _).trans size, fun i hi => ?_⟩
    have k : i < (I.row q.c).ds.length := by omega
    have mem := List.getElem_mem k
    have ⟨defn, res⟩ := (q.nested h).2 _ mem
    change _ = pinVal N ψ r.cvR us ((I.row q.c).ds.map (Expr.abstractPrefix r.rP 0)) i xs
    unfold arguments pinVal
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem k,
      Option.map_some, Option.getD_some]
    rw [eval_instLevels_assign hu defn, ← eval_congr_M ag _ res, q.levels, ← hx]
    exact (readPin xs [] ((ds _ mem).1.mono (hx.symm ▸ le)) (ds _ mem).2).2.symm

end RuleAt

end

end ConLeche.Model.IndSig
