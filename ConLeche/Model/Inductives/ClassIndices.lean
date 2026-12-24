module

public import ConLeche.Model.Inductives.FiringLaws
import ConLeche.Model.Inductives.WalkField
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.CheckerF
import ConLeche.Semantics.EvalGen
import ConLeche.Semantics.EvalKit
import ConLeche.Model.Rules.Motive
import ConLeche.Semantics.BasisTypesEq
import ConLeche.Verify.InstLevels
import ConLeche.Model.Env.CanonCrest
import ConLeche.SetModel.PiTeleSort

public section

/-!
# A class's family type in its class model

The checker reads an inductive's parameters and indices off its type former, reduced to a
telescope when the stored type does not show one (`familyTelescope`, `reducedFormer`).
`ClassModel.readFamily` reads that telescope in the class model (`FamilyRead`): a Π-type over
the datum's parameters and indices into the universe of the datum's sort.  `FamilyRead.fit` and
`FamilyRead.opened` turn it into fits of the class's indices.  `Selected.call` shows a decoded
major valid, once its indices fit the algebra's index telescope.  `FieldUniqueness` uses these
to read the class's sort and its index telescope.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {ψ : Name → Nat} {σ : Nat → V} {d n : Nat} {T : Expr} {s : Level} {bs : List Expr}

/-- The telescope `whnfTelescope` returns, closed over its sort, is scoped at the start
depth. -/
theorem telescopeScope (wf : EnvWF E) (h : whnfTelescope (pureOps (.verified lim)) E d n T = .ok (bs, s))
    (fr : Frame d T) : ScB d (closeTelescope bs d (.sort s)) :=
  ScB.of_closeTelescope (fun i b hb =>
    ⟨whnfTelescope_wscoped (fun _ _ _ eq => whnf_WScoped wf eq) _ _ _ _ _ h fr.1 i b hb,
      whnfTelescope_bounded (fun _ _ _ eq => whnf_looseBVars wf eq) _ _ _ _ _ h fr.2.1 b (List.mem_of_getElem? hb)⟩)
    (ScB.sort _ _)

/-- `whnfTelescope` returns `n` binders. -/
theorem whnfLength (h : whnfTelescope (pureOps (.verified lim)) E d n T = .ok (bs, s)) :
    bs.length = n := by
  induction n generalizing d T bs s with
  | zero =>
    simp only [whnfTelescope, bind, Except.bind] at h
    split at h
    · exact nomatch h
    split at h
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h)
      rfl
    exact nomatch h
  | succ n ih =>
    simp only [whnfTelescope, bind, Except.bind] at h
    split at h
    · exact nomatch h
    split at h
    · split at h
      · exact nomatch h
      rename_i q hq
      have ⟨bs', s'⟩ := q
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h)
      exact congrArg Nat.succ (ih hq)
    exact nomatch h

/-- **The reduced telescope has the type's value**: the closed telescope `whnfTelescope`
returns is a well-denoted type with the same value as the input type. -/
theorem telescopeDenoted (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    (run : whnfTelescope (pureOps (.verified lim)) E d n T = .ok (bs, s)) (fr : Frame d T)
    (ok : FvarsOk M ψ σ T) (wd : WellDenotedTy M ψ σ ρ₀ T) :
    WellDenotedTy M ψ σ ρ₀ (closeTelescope bs d (.sort s)) ∧
      eval M ψ σ ρ₀ T = eval M ψ σ ρ₀ (closeTelescope bs d (.sort s)) := by
  induction n generalizing d T bs s σ with
  | zero =>
    simp only [whnfTelescope, bind, Except.bind] at run
    split at run
    · exact nomatch run
    rename_i W step
    split at run
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run)
      exact ⟨⟨by simp [closeTelescope], IsTy_univ _⟩, (claims.whnf step fr σ ok wd.1 wd.2.ne_pt).2⟩
    exact nomatch run
  | succ n ih =>
    simp only [whnfTelescope, bind, Except.bind] at run
    split at run
    · exact nomatch run
    rename_i W step
    split at run
    · rename_i a b
      split at run
      · exact nomatch run
      rename_i v next
      have ⟨ds, u⟩ := v
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run)
      have ⟨fw, sound⟩ := whnf_eval wf claims step fr
      have ⟨eq, vw, tw⟩ := sound ok wd
      have ⟨fa, wb, bb, leaves, ha, hb⟩ := Rules.Frame.binder (.inr rfl) fw
      have fb := Rules.Frame.open fa wb bb leaves
      have ⟨dom, body⟩ := WD_forallE_hoist tw.1
      have sc := telescopeScope wf next fb
      have tail : ∀ x, x ∈ˢ eval M ψ σ ρ₀ a →
          let t := (closeTelescope ds (d + 1) (.sort u)).abstract1 d
          WellDenotedTy M ψ σ (push x ρ₀) t ∧
            eval M ψ σ (push x ρ₀) b = eval M ψ σ (push x ρ₀) t := by
        intro x hx
        have ⟨wt, eq⟩ := ih next fb
          (FvarsOk.open (vw.of_subset ha) (vw.of_subset hb) fa.1 wb hx dom)
          ⟨(WD_open wb.fvarsBelow x _).mpr (body x hx).1, by
            rw [eval_open (ty := a) wb.fvarsBelow]; exact (body x hx).2⟩
        dsimp only
        rw [← instE_zero]
        refine ⟨⟨(WD_abstract1F x sc.2 sc.1.fvarsBelow).mpr wt.1, ?_⟩, ?_⟩
        · rw [eval_abstract1F x sc.2 sc.1.fvarsBelow]
          exact wt.2
        rw [eval_abstract1F x sc.2 sc.1.fvarsBelow, instE_zero, ← eval_open (ty := a) wb.fvarsBelow]
        exact eq
      refine ⟨⟨?_, IsTy_piV⟩, ?_⟩
      · rw [closeTelescope, WD_forallE]
        exact ⟨dom.1, dom.2, fun x hx => (tail x hx).1.1, fun x hx => (tail x hx).1.2⟩
      rw [eq, closeTelescope, eval_forallE, eval_forallE]
      exact piV_congr fun x hx => (tail x hx).2
    exact nomatch run

/-- `reducedFormer` keeps the former's value and returns a type of `n` Π-binders over a sort. -/
theorem reducedShape (wf : EnvWF E) (claims : HarvestClaims lim E M ψ)
    {cv cv' : ConstantVal} (h : reducedFormer (pureOps (.verified lim)) E cv n = .ok cv')
    (fr : Frame 0 cv.type) (ok : FvarsOk M ψ σ₀ cv.type) (wd : WellDenotedTy M ψ σ₀ ρ₀ cv.type) :
    evalS M ψ cv.type = evalS M ψ cv'.type ∧ (cv'.type.stripPis n).isSome = true ∧
      ∃ s, piBody n cv'.type = .sort s := by
  unfold reducedFormer at h
  simp only [bind, Except.bind] at h
  split at h
  · exact nomatch h
  rename_i q run
  have ⟨bs, s⟩ := q
  obtain rfl := Except.ok.inj h
  have eq := (telescopeDenoted wf claims run fr ok wd).2
  have len := whnfLength run
  have ⟨_, strip⟩ := closeTelescope_stripPis n bs 0 (.sort s) (Nat.le_of_eq len.symm)
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq len)] at strip
  refine ⟨?_, Option.isSome_iff_exists.mpr ⟨_, strip⟩, s, piBody_of_stripPis strip⟩
  unfold evalS
  exact eq

end

section

variable {V : Type w} [SetTheory V] {E env₂ : Env} {N : Name → List Nat → V}
  {ψ : Name → Nat} {C : TargetMajor} {T : Expr} {s : Level} {n : Nat}

/-- **A family type, read in the class model**: the closed type `T` has the datum's parameters
and indices as its first Π-binders, the sort `s` as its body, and the value of the Π-type over
the datum's parameter and index telescopes into the universe of the datum's sort. -/
structure FamilyRead (A : ClassModel env₂ N C) (ψ : Name → Nat) (T : Expr) (s : Level) : Prop where
  closed : T.hasFvar = false
  strip : (T.stripPis (A.D.nP + A.D.nIdx A.t)).isSome = true
  sort : piBody (A.D.nP + A.D.nIdx A.t) T = .sort s
  value : evalS N ψ T = piTele (A.D.pars A.t (A.assign ψ)) fun ps =>
    piTele (A.D.ids A.t (A.assign ψ) ps) fun _ => univ (A.D.w (A.assign ψ))

/-- **The checker's family telescope reads in the class model**: the telescope
`familyTelescope` returns for the class's inductive, at the major's levels, is a
`FamilyRead`. -/
theorem ClassModel.readFamily (A : ClassModel env₂ N C) (b : EnvModel V E) (hb : b.M = N)
    (claims : HarvestClaims lim E N (A.assign ψ)) {cv : ConstantVal} {caps : IndCaps}
    (lookup : E.find? C.ind = some (.indInfo cv caps)) (found : env₂.find? C.ind = some (.indInfo cv caps))
    (run : familyTelescope (pureOps (.verified lim)) E cv caps = .ok T) :
    ∃ s, FamilyRead A ψ (T.instantiateLevelParams cv.levelParams C.lvls) s := by
  have ⟨_, _, stored, levels, count, shape, value, _⟩ := A.ok.2.2.1 _ A.t.isLt
  rw [A.member, found, Option.some.injEq, ConstantInfo.indInfo.injEq] at stored
  rw [← stored.1] at levels shape value
  rw [← stored.2] at count shape
  have ⟨free, defn, _, bd, _⟩ := b.wf.consts _ (Env.find?_mem lookup)
  change cv.type.hasFvar = false at free
  change cv.type.allLevelParamsDefined cv.levelParams = true at defn
  change cv.type.looseBVarsBounded 0 = true at bd
  have closed := familyTelescope_hasFvar (fun _ _ _ h => whnf_WScoped b.wf h) run free
  have details : evalS N (A.assign ψ) cv.type = evalS N (A.assign ψ) T ∧
      (T.stripPis (caps.nparams + caps.nIdx)).isSome = true ∧
      ∃ s, piBody (caps.nparams + caps.nIdx) T = .sort s := by
    rcases familyTelescope_cases run with ⟨h, rfl⟩ | ⟨_, cr, reduced, rfl⟩
    · exact ⟨rfl, shape h⟩
    have wd := (b.const_ty _ _ lookup (cv.levelParams.map (A.assign ψ)) (List.length_map _)).1
    rw [hb] at wd
    change WellDenotedTy N (Level.assign cv.levelParams (cv.levelParams.map (A.assign ψ))) σ₀ ρ₀ cv.type at wd
    refine reducedShape b.wf claims reduced (frame0_of_closed free bd)
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar free)) ?_
    refine ⟨(WD_congr_φ (assign_map_self _ _) _ defn).mp wd.1, ?_⟩
    rw [← eval_congr_φ (assign_map_self _ _) _ defn]
    exact wd.2
  have ⟨eq, strip, s, sort⟩ := details
  refine ⟨Level.subst cv.levelParams C.lvls s, ?_, ?_, ?_, ?_⟩
  · rw [Expr.hasFvar_instantiateLevelParams, closed]
  · rw [count]
    exact Expr.stripPis_instantiateLevelParams_isSome _ _ _ strip
  · rw [count, piBody_instLevels, sort]
    rfl
  unfold evalS
  rw [eval_instLevels, levels]
  exact eq.symm.trans (value _)

/-- A type of `n` Π-binders over a sort has `n` binders in `piBinders`, ending in that sort. -/
theorem sortedBinders (strip : (T.stripPis n).isSome = true) (sort : piBody n T = .sort s) :
    T.piBinders.1.length = n ∧ T.piBinders.2 = .sort s := by
  induction n generalizing T with
  | zero =>
    change T = _ at sort
    subst T
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨_, B, rfl, h⟩ := stripPis_succ strip
    have ⟨l, r⟩ := ih (T := B) h sort
    exact ⟨congrArg Nat.succ l, r⟩

/-- After instantiating its first `ds.length` binders, a type of `ds.length + n` Π-binders over a
sort has `n` binders over that sort. -/
theorem instSort {ds : List Expr} {b : Expr}
    (op : instPisWith ds T = some b) (strip : (T.stripPis (ds.length + n)).isSome = true)
    (sort : piBody (ds.length + n) T = .sort s) :
    b.piBinders.1.length = n ∧ b.piBinders.2 = .sort s := by
  induction ds generalizing T with
  | nil =>
    simp only [instPisWith, Option.some.injEq] at op
    subst T
    simp only [List.length_nil, Nat.zero_add] at strip sort
    exact sortedBinders strip sort
  | cons a ds ih =>
    rw [List.length_cons, Nat.succ_add] at strip sort
    obtain ⟨_, B, rfl, h⟩ := stripPis_succ strip
    apply ih (T := B.instantiate1 a) op (Expr.stripPis_instantiate1_isSome _ 0 h)
    change piBody (ds.length + n) B = _ at sort
    rw [piBody_instantiate1 _ _ _ h, sort]
    rfl

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {M N : Name → List Nat → V}
  {ψ : Name → Nat} {C : TargetMajor} {T : Expr} {s : Level} {n : Nat}
  {A : ClassModel env₂ N C} {ps args : List V}

/-- The datum's parameter count is the major's. -/
theorem ClassModel.paramCount (A : ClassModel env₂ N C) : A.D.nP = C.nPc := by
  cases h : C.ctors with
  | nil =>
    have ⟨_, _, _, _, eq, _⟩ := A.own.noCtors A.t A.t.isLt C.nPc (by rw [A.member, A.container, h])
    exact eq
  | cons a as =>
    exact (A.entries.2 0 (by rw [h]; simp) a.1 a.2 (by rw [h]; rfl)).2.2.1

theorem ClassModel.dsLength (A : ClassModel env₂ N C) : C.ds.length = A.D.nP :=
  A.args.trans A.paramCount.symm

/-- Fitting parameters and indices of the datum fit the family type, and the datum's sort is
the family's sort `s`. -/
theorem FamilyRead.fit (h : FamilyRead A ψ T s)
    (hp : FitsS (A.D.params (A.assign ψ)) ps)
    (hi : FitsS (A.D.ids A.t (A.assign ψ) ps) args) :
    FitsS (teleS N ψ (A.D.nP + A.D.nIdx A.t) T) (ps ++ args) ∧
      A.D.w (A.assign ψ) = s.eval ψ := by
  have p := (A.ok.1.parsFit _ A.t.isLt _ _).mpr hp
  have pair := (FitsS_append _ _ p.length_eq).mpr ⟨p, hi⟩
  have eq := h.value.symm
  unfold evalS at eq
  rw [eval_piTele _ _ h.strip, h.sort] at eq
  have full := piTele_append (A.D.pars A.t (A.assign ψ)) (A.D.ids A.t (A.assign ψ))
    (fun _ => (univ (A.D.w (A.assign ψ)) : V))
  have transport : ∀ k l : Nat, k = l → ∀ (X : TeleS V k) (Y : TeleS V l) u v,
      (piTele X fun _ => univ u) = (piTele Y fun _ => univ v) →
      FitsS X (ps ++ args) → FitsS Y (ps ++ args) ∧ u = v := by
    intro k l e X Y u v
    subst l
    exact piTele_univ_fitsS_of_eq
  exact transport _ _ (Nat.add_comm _ _) _ _ _ _ (full.trans eq) pair

/-- The family type instantiated at the major's parameters admits the datum's indices. -/
theorem FamilyRead.opened (h : FamilyRead A ψ T s) {b : Expr} {σ : Nat → V}
    (op : instPisWith C.ds T = some b)
    (bd : ∀ x ∈ C.ds, x.looseBVarsBounded 0 = true)
    (hp : FitsS (A.D.params (A.assign ψ)) (C.ds.map (eval N ψ σ ρ₀)))
    (hi : FitsS (A.D.ids A.t (A.assign ψ) (C.ds.map (eval N ψ σ ρ₀))) args) :
    FitsS (evalTele N ψ σ (A.D.nIdx A.t) ρ₀ b) args := by
  have strip := h.strip
  have vals := (h.fit hp hi).1
  have sh := stripPis_isSome_le (Nat.le_add_right _ _) strip
  have body := ((fitsS_evalTele_add sh hp.length_eq).mp vals).2
  rw [← A.dsLength] at strip
  rw [(evalTele_instPisWith σ _ _ _ op bd strip).1, A.dsLength]
  have irr : ∀ l, l < 0 → σ l = (σ₀ : Nat → V) l := fun _ lt => absurd lt (Nat.not_lt_zero _)
  rw [evalTele_congr_σ irr _ _ (piBody_fvarsBelow_zero h.closed _)]
  exact body

/-- **A decoded major is valid** when the datum's index telescope fits the algebra's: its
indices fit and the major is in the carrier. -/
theorem Selected.call {c : Fin I.gen.Ms.length} {ls : List Nat} {xs : List V}
    (a : I.Selected M ls xs c)
    (indices : ∀ is, FitsS (a.D.ids a.t a.φ (I.arguments M ls xs c)) is →
      FitsS ((I.algebra M ls xs).indices c) is)
    {j : Nat} {fs : List V} {x : V}
    (branch : I.Branch M ls xs ⟨c, args, x⟩ j fs) :
    (I.algebra M ls xs).Valid ⟨c, args, x⟩ := by
  obtain ⟨hj, hf, rfl, rfl⟩ := a.branch.mp branch
  have hi := a.indexFit hj hf
  refine .intro (indices _ hi) ?_
  have leaf := a.ok.1.leaf _ a.t.isLt _ _ _ a.params hi
  rw [a.member, a.mapped] at leaf
  change _ ∈ˢ appList (I.heads M (I.row c).ind (lv (I.recAssign ls) (I.row c).lvls))
    (I.arguments M ls xs c ++ a.target j fs)
  rw [leaf]
  exact a.ok.1.introduce a.params a.bound hj hf

end

end ConLeche.Model.IndSig lim
