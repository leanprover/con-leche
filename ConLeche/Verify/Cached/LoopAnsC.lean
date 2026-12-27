module

public import ConLeche.Verify.Cached.LoopCoreC
public import ConLeche.Verify.Cached.LoopTotalC
import ConLeche.Verify.Cached.DiscC2
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.Cached.LoopNatC
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.InferLemmas

public section

/-!
# `whnf`'s loops answer where the specification does

A loop runs on a term `e` with loose bound variables and specialised recursors.  It answers if some
closed instance `z` of `e`, applied to further arguments (`Inst`), stops (`Stops`): every step of
the loop is progress of `z` (`Prog`), or folds a projection; and a nested run is of a term that
`whnf` is asked for in the specification too, whose answer is there by hypothesis (`Ctx.inner`).
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- `z` is a closed instance of `t`, applied to `args`. -/
structure InstT (lim : Nat) (eager : Bool) (env : Env) (d : Nat) (nv : Option Nat) (σ : List Expr) (t : Expr)
    (args : List Expr) (z : Expr) : Prop where
  closing : Closing (.verified lim) eager env d nv σ
  bd : t.looseBVarsBounded σ.length = true
  inst : InstArgs d args
  eq : z = mkAppN (t.instantiateLift σ) args

/-- `z` is a closed instance of the loop's term `e`, applied to `args`. -/
abbrev Inst (lim : Nat) (eager : Bool) (env : Env) (d : Nat) (s : CState) (σ : List Expr) (e : Expr) :
    List Expr → Expr → Prop :=
  InstT lim eager env d s.loops.natVar σ (unspec s.loops.specs e)

/-- **The loops answer at every loop term that `z` is an instance of**, once a recursor is specialised. -/
structure WAns (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (z : Expr) : Prop where
  core : ∀ {s σ e args}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
    Inst lim eager env d s σ e args z → ∀ pend pendC : List Expr,
      Ans (whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d pend pendC e) s
  rule : ∀ {s σ e args}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
    Inst lim eager env d s σ e args z → Ans (r₀.whnfRule d e) s
  app : ∀ {s σ v opn} {args : Array Expr} {args'}, CSOK (.verified lim) eager env s → HasSpecs s →
    SpecOK s.loops.specs v 0 → LTm s.loops.specs d (mkAppN v args.toList) →
    Inst lim eager env d s σ (mkAppN v args.toList) args' z →
    (opn = false → ∀ a ∈ args.toList, a.looseBVarsBounded 0 = true) →
    Ans (whnfAppI .verified (mkFEnv env) r₀ d .loops opn v args 0) s
  loop : ∀ {s σ e}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
    Inst lim eager env d s σ e [] z → Ans (whnfLoopI (mkFEnv env) r₀ .loops d e) s
  inn : ∀ {s σ e}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
    Inst lim eager env d s σ e [] z → Ans (r₀.whnfIn d e) s
  /-- the preparation of the major premise, where `z` is the redex of a specialised recursor, and its
  head normalisation, where that comes first -/
  maj : ∀ {s σ sr major M}, CSOK (.verified lim) eager env s → HasSpecs s → SpecWF env s.loops.specs sr →
    LTm s.loops.specs d major → Inst lim eager env d s σ major [] M →
    z.getAppFn = .const sr.recN sr.us → z.getAppArgs.length = sr.mI + 1 →
    z.getAppArgs.getD sr.mI (.bvar 0) = M → Ans (loopRuleI .verified (mkFEnv env) r₀ d sr major) s ∧
      (sr.isK = false → majorFirst env sr.rules = true → Ans (r₀.whnfIn d major) s)

/-- `t` is the term itself, or a projection's scrutinee at its head, at any depth. -/
inductive Scr : Expr → Expr → Prop
  | refl (z : Expr) : Scr z z
  | proj {t pe : Expr} (h : Scr t pe) (sn : Name) (i : Nat) (as : List Expr) :
      Scr t (mkAppN (.proj sn i pe) as)

/-- `z` and its scrutinees. -/
@[expose] def Good (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (z : Expr) : Prop :=
  ∀ t, Scr t z → WAns lim eager env r₀ d t

/-- **`whnfCore` at the start of a loop answers**, before a recursor is specialised, at the closed term `e`:
if the loops answer, once one is, at all that `e` reduces as, applied to further arguments. -/
@[expose] def ColdAns (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (e : Expr) : Prop :=
  ∀ {s : CState} {args : List Expr}, CSOK (.verified lim) eager env s → ¬ HasSpecs s → WScoped d e →
    e.looseBVarsBounded 0 = true → InstArgs d args →
    (∀ z, Meets (.verified lim) eager env d (mkAppN e args) z → Good lim eager env r₀ d z) →
    ∀ pend pendC : List Expr, Ans (whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d pend pendC e) s

/-- The setting: `G` is a record of answers that the cached core has too, and where it answers `whnf` of
a term, the loops answer at all it reduces as. -/
structure Ctx (lim : Nat) (eager : Bool) (env : Env) (G : CoreFns) (r₀ : CoreFnsC) : Prop where
  henv : EnvWF env
  total : SSimC True (.verified lim) eager env G r₀
  sound : SSimCSound (.verified lim) eager env r₀
  loops : LSim lim eager env r₀
  le : G ⊑ pureFns (.verified lim) eager env
  inner : ∀ {d e v}, G.whnf d e = .ok v → ∀ z, Meets (.verified lim) eager env d e z →
    Good lim eager env r₀ d z
  cold : ∀ {d e v}, G.whnfCore false d e = .ok v → ColdAns lim eager env r₀ d e
  core_eq : ∀ d e, r₀.whnfCore .loops d e = whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d [] [] e
  rule_eq : ∀ d e, r₀.whnfRule d e = whnfRuleLoopI (mkFEnv env) r₀ d e
  inn_eq : ∀ d e, r₀.whnfIn d e = if whnfEasy e then pure e else do
    match ← lookupInM e with
    | some r => pure r
    | none =>
      let r ← match ← knownAsM e with
        | some e' => r₀.whnfIn d e'
        | none => whnfBodyI (mkFEnv env) r₀ .loops d e
      storeInM e r
      pure r

theorem ok_le {α : Type} {x y : CheckM α} (h : x ⊑ y) {v : α} (hx : x = .ok v) : y = .ok v := by
  cases h with
  | bot => exact nomatch hx
  | refl => exact hx

theorem Ctx.whnf_le (C : Ctx lim eager env G r₀) {e v : Expr} (h : G.whnf d e = .ok v) :
    whnf (.verified lim) eager env d e = .ok v :=
  ok_le (CoreFns.monotone_whnf_app _ (fun _ _ h => h) d e _ _ C.le) h

/-- What `whnf` is asked for in the specification. -/
theorem Ctx.asked (C : Ctx lim eager env G r₀) {e v : Expr} (h : G.whnf d e = .ok v) :
    WAns lim eager env r₀ d e := C.inner h e (.refl _) e (.refl _)

/-! ## Instances along the loops' steps -/

section Inst

variable {s s' : CState} {σ : List Expr} {e v z : Expr} {args : List Expr}

theorem Inst.stepRel {R : Nat → Expr → Expr → Prop} {A : Nat → Prop}
    (h : OpenRel R (.verified lim) eager env s.loops.natVar A (unspec s.loops.specs e) (unspec s'.loops.specs v))
    (hst : LStep (.verified lim) eager env s s') (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e)
    (he : LTm s.loops.specs d e) (hA : A args.length) (hi : Inst lim eager env d s σ e args z) :
    ∃ σ' z', Inst lim eager env d s' σ' v args z' ∧ R d z z' := by
  rcases hh with hh | ho
  · refine ⟨σ, _, ⟨by rw [hst.nv hh]; exact hi.closing, h.bd _ hi.bd, hi.inst, rfl⟩, ?_⟩
    rw [hi.eq]; exact h.le d σ hi.closing he.ws hi.bd args hi.inst hA
  · have hc := he.closed hs.loops ho
    refine ⟨[], _, ⟨⟨by simp [ClosedVals], by simp, by simp⟩, h.bd _ hc, hi.inst, rfl⟩, ?_⟩
    rw [hi.eq, instantiateLift_eq_self hc, instantiateLift_eq_self (h.bd _ hc)]
    exact h.closed hc he.ws args hi.inst hA

theorem Inst.res {A : Nat → Prop} (hi : Inst lim eager env d s σ e args z)
    (h : LRes (.verified lim) eager env A e v s s') (hs : CSOK (.verified lim) eager env s)
    (hh : InLoop s e) (he : LTm s.loops.specs d e) (hA : A args.length) :
    ∃ σ' z', Inst lim eager env d s' σ' v args z' ∧ Reach (.verified lim) eager env d z z' :=
  hi.stepRel (h.le' he.ok) h.step hs hh he hA

theorem Inst.prog (hi : Inst lim eager env d s σ e args z)
    (h : LProg (.verified lim) eager env e v s s') (hs : CSOK (.verified lim) eager env s)
    (hh : InLoop s e) (he : LTm s.loops.specs d e) :
    ∃ σ' z', Inst lim eager env d s' σ' v args z' ∧ Prog (.verified lim) eager env d z z' :=
  hi.stepRel h.prog h.res.step hs hh he trivial

/-- The same term, in a later state. -/
theorem Inst.grow (hi : Inst lim eager env d s σ e args z) (hst : LStep (.verified lim) eager env s s')
    (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e) (he : LTm s.loops.specs d e) :
    ∃ σ', Inst lim eager env d s' σ' e args z := by
  rcases hh with hh | ho
  · exact ⟨σ, by rw [hst.nv hh]; exact hi.closing, by rw [unspec_grow hst.le he.ok]; exact hi.bd, hi.inst,
      by rw [unspec_grow hst.le he.ok]; exact hi.eq⟩
  · have hc := he.closed hs.loops ho
    refine ⟨[], ⟨by simp [ClosedVals], by simp, by simp⟩, by rw [unspec_grow hst.le he.ok]; exact hc, hi.inst, ?_⟩
    rw [unspec_grow hst.le he.ok, hi.eq, instantiateLift_eq_self hc, instantiateLift_eq_self hc]

/-- A closed term is its own instance. -/
theorem Inst.of_closed (hc : (unspec s.loops.specs e).looseBVarsBounded 0 = true) :
    Inst lim eager env d s [] e [] (unspec s.loops.specs e) :=
  ⟨⟨by simp [ClosedVals], by simp, by simp⟩, hc, by simp [InstArgs], by
    rw [instantiateLift_eq_self hc]; rfl⟩

theorem Inst.eq_closed (hi : Inst lim eager env d s σ e args z)
    (hc : (unspec s.loops.specs e).looseBVarsBounded 0 = true) :
    z = mkAppN (unspec s.loops.specs e) args := by rw [hi.eq, instantiateLift_eq_self hc]

end Inst

/-! ## Major premises

The loop head-normalises a constructor application with the wrong number of arguments as a major
premise; the specification does not. -/

theorem not_leaf {z : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hf : z.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) : ¬ ToLeaf (.verified lim) eager env d z := by
  rintro ⟨m, hm, hl⟩
  have hf' : m.getAppFn = .const c us := by
    induction hm with
    | refl => exact hf
    | step h _ ih => exact ih ((h.keeps_head hf).trans hf) hl
  have := hl.1; simp [isCtorApp, hf', hc] at this

/-- The specification prepares the major premise `M`, or one that `M` is a reduct of. -/
@[expose] def PrepAns (lim : Nat) (eager : Bool) (env : Env) (G : CoreFns) (d : Nat) (n : Name) (isK : Bool)
    (rules : List RecRule) (M : Expr) : Prop :=
  (∃ m, prepareMajor (.verified lim) G env d n isK rules M = .ok m) ∨
    isK = false ∧ majorFirst env rules = true ∧ MajorAns G (.verified lim) eager env d M

theorem PrepAns.first {n : Name} {rules : List RecRule} {M : Expr}
    (h : PrepAns lim eager env G d n false rules M) (hf : majorFirst env rules = true) :
    MajorAns G (.verified lim) eager env d M := by
  rcases h with ⟨m, h⟩ | ⟨-, -, h⟩
  · rcases prepareMajor_first_inv h hf with ⟨h₁, h₂, -⟩ | ⟨x, hx, hy⟩
    · exact .inl (Leaf.toLeaf ⟨h₁, h₂⟩)
    · exact .inr ⟨M, x, m, hx, hy, .refl _⟩
  · exact h

/-- The specification runs the ι step at `z`'s prefixes of more than `n` and at most `m` arguments, or
prepares a major premise that the prefix's is a reduct of.  (`P`: a recursor is specialised.  Before, no major
premise has been reduced in place.) -/
@[expose] def IotaAt (lim : Nat) (eager : Bool) (env : Env) (G : CoreFns) (P : Prop) (d n m : Nat)
    (z : Expr) : Prop :=
  ∀ (t : Expr) (rest : List Expr) (c : Name) (us : List Level) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), z = mkAppN t rest → t.getAppFn = .const c us →
    env.find? c = some (.recInfo cv mI rP isK rules) → t.getAppArgs.length = mI + 1 → n < mI + 1 → mI + 1 ≤ m →
    (∃ o, iotaRec (.verified lim) G env d t = .ok o) ∨
      P ∧ ∃ f pe, t = .app f pe ∧ MajorAt env f ∧ MajorAns G (.verified lim) eager env d pe

theorem _root_.ConLeche.Local.iotaAt {z : Expr} (h : Local G (.verified lim) eager env d z) (n m : Nat) :
    IotaAt lim eager env G True d n m z := fun t rest _ _ _ _ _ _ _ hz _ _ _ _ _ =>
  (h.iota t rest hz).imp id (⟨trivial, ·⟩)

/-- What the ι step in the specification prepares. -/
theorem PrepAns.of_iota {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} {p : Expr} (hf : p.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hl : p.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length) (hpi : (Expr.peelPis (mI + 1) cv.type).isSome = true)
    (h : (∃ o, iotaRec (.verified lim) G env d p = .ok o) ∨
      ∃ f pe, p = .app f pe ∧ MajorAt env f ∧ MajorAns G (.verified lim) eager env d pe) :
    PrepAns lim eager env G d c isK rules (p.getAppArgs.getD mI (.bvar 0)) := by
  rcases h with ⟨o, h⟩ | ⟨f, pe, rfl, hm, ha⟩
  · unfold iotaRec at h
    rw [hf] at h; dsimp only at h
    rw [hc] at h; dsimp only at h
    rw [ite_eq_left ⟨hl, hus, hpi⟩] at h
    obtain ⟨m, hm, -⟩ := exceptBind_ok h
    exact .inl ⟨m, hm⟩
  · obtain ⟨c', us', cv', mI', rP', rules', hfn, hc', hl', -, -, -, hfst, -⟩ := hm
    simp only [getAppFn, hfn] at hf
    injection hf with h₁ _
    rw [h₁, hc] at hc'
    cases hc'
    refine .inr ⟨rfl, hfst, ?_⟩
    simp only [getAppArgs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl']
    simpa using ha

theorem openMajorView_ans (v : MajorView) (s : CState) : Ans (openMajorView v) s := by
  unfold openMajorView
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split <;> exact .pure _ _

/-- The refusing conversion of what the loop answers for a major premise. -/
theorem natMajor_answers (C : Ctx lim eager env G r₀) (hE : LoopEnv env) {s s' : CState} {σ : List Expr}
    {major w M : Expr} (hw : LRes (.verified lim) eager env (· = 0) major w s s')
    (he : LTm s.loops.specs d major) (hi : Inst lim eager env d s σ major [] M)
    (hM : MajorAns G (.verified lim) eager env d M) :
    Answers (natMajorToCtor (.verified lim) env w) := by
  by_cases hl : ∃ k, w = .lit (.natVal k)
  · obtain ⟨k, rfl⟩ := hl
    have hx : whnf (.verified lim) eager env d M = .ok (.lit (.natVal k)) := by
      have := (hw.le' he.ok).whnfLe rfl hE hi.closing he.ws hi.bd hi.inst rfl (.lit (.natVal k))
        (LitArg.whnf (lim := lim) (d := d) (eager := eager) hE (.inl ⟨_, rfl⟩)).1 rfl
      rw [hi.eq]; exact this
    rcases hM with ⟨m, hm, hl⟩ | ⟨pe₀, x, y, h₁, h₂, hr⟩
    · -- a constructor application is its own answer
      have := hm.whnfGe rfl hE _ hx rfl
      rw [whnf_ctor hE hl.1 hl.2] at this
      cases this
      exact absurd hl.1 (by simp [isCtorApp, getAppFn])
    · have := hr.whnfLe rfl hE _ hx rfl
      rw [C.whnf_le h₁] at this
      cases this
      exact ⟨y, h₂⟩
  · exact ⟨_, natMajorToCtor_other _ fun k hk => hl ⟨k, hk⟩⟩

/-! ## The major premise -/

theorem rescueInLoop_ans (C : Ctx lim eager env G r₀) {n : Name} {isK : Bool} {rules : List RecRule}
    {major m : Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (he : LTm s.loops.specs d major)
    (h : majorToCtor (.verified lim) G env d n isK rules (unspec s.loops.specs major) = .ok m) :
    Ans (rescueInLoopI .verified (mkFEnv env) r₀ d n isK rules major) s := by
  rw [rescueInLoopI.eq_def]
  refine (unspecM_ans _ _).bind fun out s₁ h₁ => ?_
  obtain ⟨rfl, hs₁, -⟩ := unspecM_run hs he.ok h₁
  refine (outsideM_ans hs₁ fun s₂ hs₂ => ?_).bind fun _ _ _ => .pure _ _
  exact .of_total (majorToCtorC_spec C.total hs₂ he.ws fun _ => ⟨m, h⟩)

/-- **The preparation of a major premise answers** where the specification's does. -/
theorem prepareInLoop_ans (C : Ctx lim eager env G r₀) {n : Name} {isK : Bool} {rules : List RecRule}
    {major M : Expr} {σ : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d major) (hi : Inst lim eager env d s σ major [] M)
    (hp : PrepAns lim eager env G d n isK rules M)
    (hleaf : ToLeaf (.verified lim) eager env d M → WAns lim eager env r₀ d M) :
    Ans (prepareInLoopI .verified (mkFEnv env) r₀ d n isK rules major) s := by
  have hE := hs.loops.lits hh
  rw [prepareInLoopI.eq_def]
  simp only [headNormalisedFirst_eq]
  refine Ans.step (x := pure _) rfl ?_
  cases hop : isOpen major with
  | true =>
    simp only [↓reduceIte]
    split
    · split
      · exact openMajorView_ans _ _
      · exact .pure _ _
    split
    · rename_i hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
      obtain ⟨rfl, hf⟩ := hf
      have hM := hp.first hf
      have hA : WAns lim eager env r₀ d M := hM.elim hleaf fun ⟨_, _, _, h, _, hr⟩ => C.inner h M hr M (.refl _)
      refine (hA.inn hs hh he hi).bind fun w s₁ h₁ => ?_
      have hw := (C.loops.inn hs hh he h₁).1
      exact (Ans.of_total (litToCtorIfNatC_spec hw.step.ok w fun _ => natMajor_answers C hE hw he hi hM)).bind
        fun _ _ _ => openMajorView_ans _ _
    · exact .pure _ _
  | false =>
    have hcl := he.closed hs.loops hop
    obtain rfl := hi.eq_closed hcl
    by_cases hfirst : isK = false ∧ majorFirst env rules = true
    · -- head-normalised first
      obtain ⟨rfl, hf⟩ := hfirst
      have hM := hp.first hf
      have hA : WAns lim eager env r₀ d (unspec s.loops.specs major) :=
        hM.elim hleaf fun ⟨_, _, _, h, _, hr⟩ => C.inner h _ hr _ (.refl _)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self, Bool.or_true, Bool.false_or]
      split
      · exact .pure _ _
      refine Ans.step (x := pure _) rfl ?_
      split
      · exact .pure _ _
      refine Ans.step (x := pure _) rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (ctorViewC (mkFEnv env) major).expr = major from ctorViewC_expr _ _]
      refine (hA.inn hs hh he hi).bind fun w s₁ h₁ => ?_
      have hw := (C.loops.inn hs hh he h₁).1
      split
      · exact (Ans.of_total (litToCtorIfNatC_spec hw.step.ok w fun _ => natMajor_answers C hE hw he hi hM)).bind
          fun _ _ _ => Ans.step (x := pure _) rfl (.pure _ _)
      · exact .pure _ _
    replace hp : ∃ m, prepareMajor (.verified lim) G env d n isK rules (unspec s.loops.specs major) = .ok m :=
      hp.resolve_right fun h => hfirst ⟨h.1, h.2.1⟩
    obtain ⟨m, hp⟩ := hp
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact .pure _ _
    split
    · rename_i hk
      subst hk
      unfold prepareMajor at hp
      rw [ite_eq_left rfl] at hp
      exact rescueInLoop_ans C hs he hp
    rename_i hk
    obtain rfl : isK = false := by simpa using hk
    have hp₀ := hp
    unfold prepareMajor at hp
    rw [ite_eq_right (by decide)] at hp
    obtain ⟨E, h₁, hp⟩ := exceptBind_ok hp
    refine Ans.bind ?_ fun v₁ s₁ hr₁ => ?_
    · split
      · exact .pure _ _
      · exact rescueInLoop_ans C hs he h₁
    obtain ⟨hst₁, hOK₁, hl₁, hb₁, hp₁⟩ := firstView_run C.sound C.loops.keeps hs he hop hr₁
    have h₁' : majorToCtor (.verified lim) (pureFns (.verified lim) eager env) env d n false rules
        (unspec s.loops.specs major) = .ok E :=
      ok_le (majorToCtor.record_monotone _ (.verified lim) _ (fun _ _ h => h) env d n false rules _ _ _ C.le) h₁
    obtain rfl := Except.ok.inj (h₁'.symm.trans hp₁)
    split
    · exact .pure _ _
    rename_i hng
    have hng₂ : (isCtorApp env (unspec s₁.loops.specs v₁.expr) &&
        !(unspec s₁.loops.specs v₁.expr).isNatSuccApp) = false := by
      rw [isCtorApp_unspec hst₁.ok.loops hl₁.ok, ← MajorView.isCtor_of_OK hOK₁]
      cases hc : v₁.isCtor with
      | false => rfl
      | true =>
        simp only [hc, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hng
        have := (majorView_unspec hOK₁ hl₁.ok hc).2
        rw [this, hng]; rfl
    rw [ite_eq_right (by rw [hng₂]; decide)] at hp
    obtain ⟨b, h₂, hp⟩ := exceptBind_ok hp
    refine Ans.bind ?_ fun b' s₂ hr₂ => ?_
    · split
      · exact .pure _ _
      · refine (unspecM_ans _ _).bind fun out s₂ h₃ => ?_
        obtain ⟨rfl, hs₂, -⟩ := unspecM_run hst₁.ok hl₁.ok h₃
        exact outsideM_ans hs₂ fun s₃ hs₃ => .of_total (majorIsProofC_spec C.total hs₃ hl₁.ws fun _ => ⟨b, h₂⟩)
    obtain ⟨hst₂, hprf, -⟩ := isProofInLoop_run C.sound C.loops.keeps hst₁.ok hl₁ hr₂
    have h₂' : majorIsProof (pureFns (.verified lim) eager env) env d rules (unspec s₁.loops.specs v₁.expr) =
        .ok b := ok_le (majorIsProof.record_monotone _ _ (fun _ _ h => h) env d rules _ _ _ C.le) h₂
    obtain rfl := Except.ok.inj (h₂'.symm.trans hprf)
    cases b with
    | true => exact .pure _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      obtain ⟨x, hx, hp⟩ := exceptBind_ok hp
      obtain ⟨y, hy, hp⟩ := exceptBind_ok hp
      have hst := hst₁.trans hst₂
      have hh₁ := hst₁.hasSpecs hh
      have hh₂ := hst₂.hasSpecs hh₁
      have hl₂ := hl₁.grow hst₂.le
      have hi₂ : Inst lim eager env d s₂ [] v₁.expr [] (unspec s₁.loops.specs v₁.expr) := by
        have := Inst.of_closed (lim := lim) (eager := eager) (env := env) (d := d)
          (hl₂.closed hst₂.ok.loops (isOpen_false.mpr hb₁))
        rwa [unspec_grow hst₂.le hl₁.ok] at this
      refine ((C.asked hx).inn hst₂.ok hh₂ hl₂ hi₂).bind fun w s₃ hr₃ => ?_
      obtain ⟨hw, hfin, -⟩ := C.loops.inn hst₂.ok hh₂ hl₂ hr₃
      split
      rotate_left
      · exact .pure _ _
      rename_i ha
      refine (Ans.of_total (litToCtorIfNatC_spec hw.step.ok w fun _ =>
        natMajor_answers C hE hw hl₂ hi₂ (.inr ⟨_, x, y, hx, hy, .refl _⟩))).bind fun w' s₄ hr₄ => ?_
      obtain ⟨rfl, hnw⟩ := run_sound
        (litToCtorIfNatC_spec (cfg := .verified lim) (eager := eager) (env := env) hw.step.ok w) hr₄
      obtain rfl := natMajorToCtor_ok hnw
      refine Ans.step (x := pure _) rfl ?_
      split
      · exact .pure _ _
      -- the rescue of the answer
      obtain ⟨hn, hg⟩ := isWhnfAnswer_good hw.memo.val ha
      have hwl := hw.ltm hl₂
      obtain ⟨hlit, hokl⟩ := litToCtor_unspec (env := env) hw.memo.val hn
      have hle := hw.le' hl₂.ok
      rw [unspec_grow hst₂.le hl₁.ok] at hle
      have hxw : whnf (.verified lim) eager env d (unspec s₁.loops.specs v₁.expr) =
          .ok (unspec s₄.loops.specs w) :=
        hle.exact rfl hE (A := (· = 0)) rfl (hl₁.closed hst₁.ok.loops (isOpen_false.mpr hb₁)) hl₁.ws
          (whnf_answer hE hw.memo.val ha (hfin (.inl (isOpen_false.mpr hb₁))) hwl.ws) hg
      rw [C.whnf_le hx] at hxw
      cases hxw
      obtain rfl := natMajorToCtor_ok hy
      rw [hlit] at hp
      exact rescueInLoop_ans C hw.step.ok ⟨hokl, by rw [← hlit]; exact litToCtorIfNat_WScoped hwl.ws⟩ hp

/-- A major premise that is head-normalised first is, where the specification prepares it. -/
theorem PrepAns.inn (C : Ctx lim eager env G r₀) {n : Name} {rules : List RecRule} {major M : Expr}
    {σ : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d major) (hi : Inst lim eager env d s σ major [] M)
    (hp : PrepAns lim eager env G d n false rules M) (hf : majorFirst env rules = true)
    (hleaf : ToLeaf (.verified lim) eager env d M → WAns lim eager env r₀ d M) : Ans (r₀.whnfIn d major) s :=
  ((hp.first hf).elim hleaf fun ⟨_, _, _, h, _, hr⟩ => C.inner h M hr M (.refl _)).inn hs hh he hi

/-- **The rule of a specialised recursor is found** where the specification prepares its major premise. -/
theorem loopRule_ans (C : Ctx lim eager env G r₀) {sr : SpecRec} {major M : Expr} {σ : List Expr}
    {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d major)
    (hi : Inst lim eager env d s σ major [] M)
    (hp : PrepAns lim eager env G d sr.recN sr.isK sr.rules M)
    (hleaf : ToLeaf (.verified lim) eager env d M → WAns lim eager env r₀ d M) :
    Ans (loopRuleI .verified (mkFEnv env) r₀ d sr major) s := by
  have hE := hs.loops.lits hh
  rw [loopRuleI.eq_def]
  split
  · rename_i hg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
    obtain ⟨⟨hk, htwo⟩, hop⟩ := hg
    rw [hk] at hp
    split
    · exact .pure _ _
    have hM := hp.first (majorFirst_two htwo)
    have hA : WAns lim eager env r₀ d M := hM.elim hleaf fun ⟨_, _, _, h, _, hr⟩ => C.inner h M hr M (.refl _)
    refine (hA.inn hs hh he hi).bind fun w s₁ h₁ => ?_
    have hw := (C.loops.inn hs hh he h₁).1
    exact (Ans.of_total (refuseBigMajorM_spec hw.step.ok w fun _ => natMajor_answers C hE hw he hi hM)).bind
      fun _ _ _ => .pure _ _
  · refine (prepareInLoop_ans C hs hh he hi hp hleaf).bind fun v s₁ _ => ?_
    split <;> exact .pure _ _

/-! ## The normalisation of a body -/

theorem InstT.reach {nv : Option Nat} {A : Nat → Prop} {σ args : List Expr} {t q z : Expr}
    (hi : InstT lim eager env d nv σ t args z) (h : OpenLe (.verified lim) eager env nv A t q)
    (hw : WScoped d t) (hA : A args.length) :
    ∃ z', InstT lim eager env d nv σ q args z' ∧ Reach (.verified lim) eager env d z z' :=
  ⟨_, ⟨hi.closing, h.bd _ hi.bd, hi.inst, rfl⟩, by
    rw [hi.eq]; exact h.le d σ hi.closing hw hi.bd args hi.inst hA⟩

theorem normBody_ans (C : Ctx lim eager env G r₀) {v : Option Nat} {body : Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d body)
    (hA : ∀ {s₁ : CState}, CSOK (.verified lim) eager env s₁ → s₁.loops.specs = s.loops.specs →
      s₁.loops.natVar = v → Ans (r₀.whnfRule d body) s₁) : Ans (normBodyI (mkFEnv env) r₀ d v body) s := by
  rw [normBodyI.eq_def]
  refine (inBodyM_ans hs fun s₁ hs₁ hsp hnv => hA hs₁ hsp hnv).bind fun w s₁ h₁ => ?_
  obtain ⟨t₁, t₂, ht₁, hsp, hnv, hx, hfin⟩ := inBodyM_run hs h₁
  have hr := (C.loops.rule ht₁ (by unfold HasSpecs; rw [hsp]; exact hh) (by rw [hsp]; exact he) hx).1
  exact (specialiseM_ans (hfin hr.step.ok hr.step.le).1.ok.loops.ix).bind fun w' s₂ _ => markStoredM_ans _ _ _

/-- The loops' answers for a body are for its instance. -/
theorem WAns.body {v : Option Nat} {body z : Expr} {σ args : List Expr} {s : CState}
    (hA : WAns lim eager env r₀ d z) (hh : HasSpecs s) (he : LTm s.loops.specs d body)
    (hi : InstT lim eager env d v σ (unspec s.loops.specs body) args z) {s₁ : CState}
    (hs₁ : CSOK (.verified lim) eager env s₁) (hsp : s₁.loops.specs = s.loops.specs) (hnv : s₁.loops.natVar = v) :
    Ans (r₀.whnfRule d body) s₁ :=
  hA.rule hs₁ (by unfold HasSpecs; rw [hsp]; exact hh) (by rw [hsp]; exact he) (σ := σ) (args := args)
    (by unfold Inst; rw [hsp, hnv]; exact hi)

theorem normUnderLams₀_ans (C : Ctx lim eager env G r₀) : ∀ (ex : Nat) (v : Option Nat) (e : Expr)
    {z : Expr} {σ args : List Expr} {s : CState}, CSOK (.verified lim) eager env s → HasSpecs s →
    LTm s.loops.specs d e → InstT lim eager env d v σ (unspec s.loops.specs e) args z → ex ≤ args.length →
    (∀ z', Prog (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') →
    Ans (normUnderLamsI (mkFEnv env) r₀ d v 0 ex e) s
  | 0, v, e, z, σ, args, s, _, _, _, _, _, _ => by
    rw [normUnderLamsI.eq_def]; exact .pure _ _
  | ex + 1, v, e, z, σ, args, s, hs, hh, he, hi, hex, H => by
    rw [normUnderLamsI.eq_def]
    cases e with
    | lam ty b =>
      cases args with
      | nil => simp at hex
      | cons a as =>
      have hws : WScoped d (.lam (unspec s.loops.specs ty) (unspec s.loops.specs b)) := he.ws
      simp only [WScoped] at hws
      have hb : LTm s.loops.specs d b := ⟨he.ok.2, hws.2⟩
      obtain ⟨haw, hac⟩ := hi.inst a (.head _)
      have hbd : (Expr.lam (unspec s.loops.specs ty) (unspec s.loops.specs b)).looseBVarsBounded σ.length = true :=
        hi.bd
      simp only [looseBVarsBounded, Bool.and_eq_true] at hbd
      have hib : InstT lim eager env d (v.map (· + 1)) (a :: σ) (unspec s.loops.specs b) as _ :=
        ⟨hi.closing.cons haw hac, by simpa using hbd.2, fun x hx => hi.inst x (.tail _ hx), rfl⟩
      have hadm : Prog (.verified lim) eager env d z
          (mkAppN ((unspec s.loops.specs b).instantiateLift (a :: σ)) as) := by
        rw [hi.eq]
        exact Adm.prog (adm_beta_inst hi.closing.closed hac _ _ as) (.refl _)
      refine (normBody_ans C hs hh hb ((H _ hadm).body hh hb hib)).bind fun b₁ s₁ h₁ => ?_
      have hr := normBody_run C.loops hs hh hb h₁
      obtain ⟨z₂, hi₂, hm₂⟩ := hib.reach hr.le hb.ws trivial
      refine (normUnderLams₀_ans C ex _ b₁ hr.step.ok (hr.step.hasSpecs hh) (hr.ltm hb) hi₂
        (by simpa using hex) fun z' hz' => H z' (hadm.trans_reach (hm₂.prog hz').reach)).bind fun _ _ _ => .pure _ _
    | _ => exact .pure _ _

theorem normUnderLams_close_ans {v : Option Nat} {ex : Nat} : ∀ (n : Nat) (w : Expr) {s : CState},
    Ans (normUnderLamsI (mkFEnv env) r₀ d v 0 ex w) s →
    Ans (normUnderLamsI (mkFEnv env) r₀ d v n ex (closeLams n w)) s
  | 0, _, _, h => h
  | n + 1, w, s, h => by
    rw [closeLams_succ, normUnderLamsI.eq_def]
    exact (normUnderLams_close_ans n w h).bind fun _ _ _ => .pure _ _

/-! ## The rules -/

/-- **A body is normalised and stored**, where the loops answer at it and at all that is further on. -/
theorem normStore_ans (C : Ctx lim eager env G r₀) {key : Nat × Name × Nat} {v : Option Nat} {n : Nat}
    {body z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d body)
    (hL : LoopOK (.verified lim) eager env { s.loops with ruleC := s.loops.ruleC.insert key (closeLams n body) })
    (hz : InstT lim eager env d v σ (unspec s.loops.specs body) args z) (hex : key.2.2 ≤ args.length)
    (hA : ∀ {s₁ : CState}, CSOK (.verified lim) eager env s₁ → s₁.loops.specs = s.loops.specs →
      s₁.loops.natVar = v → Ans (r₀.whnfRule d body) s₁)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') :
    Ans (normRuleI (mkFEnv env) r₀ d key v n body) s := by
  rw [normRuleI.eq_def]
  refine (modifyLoops_ans _ _).bind fun _ s₁ h₁ => ?_
  obtain rfl := run_modifyLoops.mp h₁
  have hs₁ := hs.setLoops hL
  refine (normBody_ans C hs₁ hh he hA).bind fun w s₂ h₂ => ?_
  have hr₁ := normBody_run C.loops hs₁ hh he h₂
  obtain ⟨z₂, hi₂, hm₂⟩ := hz.reach hr₁.le he.ws trivial
  refine (normUnderLams_close_ans _ _ (normUnderLams₀_ans C _ _ w hr₁.step.ok (hr₁.step.hasSpecs hh) (hr₁.ltm he)
    hi₂ hex fun z' hz' => H z' (hm₂.prog hz'))).bind fun _ _ _ => ?_
  exact (modifyLoops_ans _ _).bind fun _ _ _ => .pure _ _

/-- **A rule's body is normalised**, where the loops answer at all it reduces as. -/
theorem normRule_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {body z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl) (he : LTm s.loops.specs d body)
    (hraw : OpenLe (.verified lim) eager env (sr.natVar (mkFEnv env) rl) (ex ≤ ·)
      (rawRule s.loops.specs sr cv.levelParams rl) (unspec s.loops.specs body))
    (hz : InstT lim eager env d (sr.natVar (mkFEnv env) rl) σ (unspec s.loops.specs body) args z)
    (hex : ex ≤ args.length)
    (H : ∀ z', Meets (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') :
    Ans (normRuleI (mkFEnv env) r₀ d (i, rl.ctor, ex) (sr.natVar (mkFEnv env) rl) (sr.k + rl.nfields) body) s := by
  exact normStore_ans C hs hh he (hs.loops.insertRule hi (fun _ => ⟨cv, rl, body, hc, hrl, rfl, he.ok, hraw⟩)
    fun _ h => by rw [hm] at h; exact nomatch h) hz hex ((H z (.refl _)).body hh he hz)
    fun z' hz' => H z' hz'.reach.meets

theorem specRuleBodyM_ans {i : Nat} {sr : SpecRec} {rl : RecRule} {s : CState}
    (hs : CSOK (.verified lim) eager env s) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl) :
    Ans (specRuleBodyM (mkFEnv env) i sr rl) s := by
  unfold specRuleBodyM
  exact (Ans.of_triple (ruleBodyAtM_spec_of_find hs.tables hc hrl)).bind fun _ _ _ => .pure _ _

theorem specRuleRoot_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hp : sr.projs = []) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (hz : InstT lim eager env d (sr.natVar (mkFEnv env) rl) σ (rawRule s.loops.specs sr cv.levelParams rl) args z)
    (hex : ex ≤ args.length)
    (H : ∀ z', Meets (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') :
    Ans (specRuleRootI (mkFEnv env) r₀ d i sr rl ex) s := by
  rw [specRuleRootI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact .pure _ _
  refine (specRuleBodyM_ans hs hc hrl).bind fun body s₁ h₁ => ?_
  obtain ⟨hst, hok, hu⟩ := specRuleBody_run hs C.henv hi hm hp hc hrl h₁
  have hw := hs.loops.specs i sr hi hm
  have hw₁ := hst.ok.loops.specs i sr (hst.le i sr hi) hm
  have hgr := rawRule_grow hst.le hw cv.levelParams rl
  refine normRule_ans C hst.ok (hst.hasSpecs hh) (hst.le i sr hi) hm hc hrl ⟨hok, ?_⟩
    (by rw [hu]; exact .refl _) (by rw [hu, hgr]; exact hz) hex H
  rw [hu]
  refine rawRule_WScoped C.henv hw₁ hc (List.mem_of_find?_eq_some hrl) ?_
  rw [unspec_map_grow hst.le hw.ok]; exact hpre

theorem projChain_append (ps qs : List (Name × Nat)) (e : Expr) :
    projChain (ps ++ qs) e = projChain qs (projChain ps e) := List.foldl_append ..

/-- The scrutinee at the bottom of a chain of projections. -/
theorem Scr.projChain (t : Expr) : ∀ (ps : List (Name × Nat)) (as : List Expr), (ps = [] → as = []) →
    Scr t (mkAppN (Cached.projChain ps t) as) := by
  suffices h : ∀ (qs : List (Name × Nat)) (as : List Expr), (qs = [] → as = []) →
      Scr t (mkAppN (Cached.projChain qs.reverse t) as) from fun ps as has => by
    simpa using h ps.reverse as (by simpa using has)
  intro qs
  induction qs with
  | nil => intro as h; rw [h rfl]; exact .refl _
  | cons p qs ih =>
    intro as _
    rw [List.reverse_cons, projChain_append]
    exact .proj (ih [] fun _ => rfl) p.1 p.2 as

theorem Meets.projChain (hE : LoopEnv env) {t q : Expr} (h : Meets (.verified lim) eager env d t q) :
    ∀ (ps : List (Name × Nat)) (as : List Expr), (ps = [] → as = []) →
      Meets (.verified lim) eager env d (mkAppN (Cached.projChain ps t) as) (mkAppN (Cached.projChain ps q) as) := by
  suffices h : ∀ (qs : List (Name × Nat)) (as : List Expr), (qs = [] → as = []) →
      Meets (.verified lim) eager env d (mkAppN (Cached.projChain qs.reverse t) as)
        (mkAppN (Cached.projChain qs.reverse q) as) from
    fun ps as has => by simpa using h ps.reverse as (by simpa using has)
  intro qs
  induction qs with
  | nil => intro as has; rw [has rfl]; exact h
  | cons p qs ih =>
    intro as _
    rw [List.reverse_cons, projChain_append, projChain_append]
    exact (InPlace.proj rfl hE p.1 p.2 as).meets (ih [] fun _ => rfl)

end ConLeche.Cached
