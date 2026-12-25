module

public import ConLeche.Verify.Cached.LoopWhnfC
public import ConLeche.Verify.Cached.LoopTotalC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.Cached.LoopNatC
import ConLeche.Verify.Cached.LoopCoreC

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

/-- `z` is a closed instance of the loop's term `e`, applied to `args`. -/
structure Inst (lim : Nat) (eager : Bool) (env : Env) (d : Nat) (s : CState) (σ : List Expr) (e : Expr)
    (args : List Expr) (z : Expr) : Prop where
  closing : Closing (.verified lim) eager env d s.loops.natVar σ
  bd : (unspec s.loops.specs e).looseBVarsBounded σ.length = true
  inst : InstArgs d args
  eq : z = mkAppN ((unspec s.loops.specs e).instantiateLift σ) args

/-- **The loops answer at every loop term that `z` is an instance of.** -/
structure WAns (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (z : Expr) : Prop where
  core : ∀ {s σ e args}, CSOK (.verified lim) eager env s → InLoop s e → LTm s.loops.specs d e →
    Inst lim eager env d s σ e args z → Ans (r₀.whnfCore .loops d e) s
  rule : ∀ {s σ e args}, CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e →
    Inst lim eager env d s σ e args z → Ans (r₀.whnfRule d e) s
  inn : ∀ {s σ e}, CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e →
    Inst lim eager env d s σ e [] z → Ans (r₀.whnfIn d e) s
  /-- the preparation of the major premise, where `z` is the redex of a specialised recursor -/
  maj : ∀ {s σ sr major M}, CSOK (.verified lim) eager env s → Hot s → SpecWF env s.loops.specs sr →
    LTm s.loops.specs d major → Inst lim eager env d s σ major [] M →
    z.getAppFn = .const sr.recN sr.us → z.getAppArgs.length = sr.mI + 1 →
    z.getAppArgs.getD sr.mI (.bvar 0) = M → Ans (loopRuleI .verified (mkFEnv env) r₀ d sr major) s

/-- `t` is the term itself, or a projection's scrutinee at its head, at any depth. -/
inductive Scr : Expr → Expr → Prop
  | refl (z : Expr) : Scr z z
  | proj {t pe : Expr} (h : Scr t pe) (sn : Name) (i : Nat) (as : List Expr) :
      Scr t (mkAppN (.proj sn i pe) as)

/-- `z` and its scrutinees. -/
@[expose] def Good (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (z : Expr) : Prop :=
  ∀ t, Scr t z → WAns lim eager env r₀ d t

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
  core_eq : ∀ d e, r₀.whnfCore .loops d e = whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d [] [] e
  rule_eq : ∀ d e, r₀.whnfRule d e = whnfRuleLoopI (mkFEnv env) r₀ d e
  inn_eq : ∀ d e, r₀.whnfIn d e = if whnfEasy e then pure e else do
    match ← lookupInM e with
    | some r => pure r
    | none =>
      let r ← whnfBodyI (mkFEnv env) r₀ .loops d e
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

/-! ## Constructor applications

The loop head-normalises a constructor application with the wrong number of arguments as a major
premise; the specification does not. -/

/-- A constructor application, but of `Nat.succ` to one argument. -/
@[expose] def Leaf (env : Env) (M : Expr) : Prop := isCtorApp env M = true ∧ M.isNatSuccApp = false

theorem prepareMajor_first_G {n : Name} {rules : List RecRule} {M m : Expr}
    (h : prepareMajor (.verified lim) G env d n false rules M = .ok m) (hf : majorFirst env rules = true) :
    Leaf env M ∨ ∃ x y, G.whnf d M = .ok x ∧ natMajorToCtor (.verified lim) env x = .ok y := by
  unfold prepareMajor at h
  rw [ite_eq_right (by decide)] at h
  obtain ⟨E, h₁, h⟩ := exceptBind_ok h
  rw [majorToCtor_first hf] at h₁
  cases h₁
  by_cases hl : isCtorApp env M = true ∧ M.isNatSuccApp = false
  · exact .inl hl
  right
  rw [ite_eq_right (by simpa using hl)] at h
  obtain ⟨b, h₂, h⟩ := exceptBind_ok h
  rw [majorIsProof_first hf] at h₂
  cases h₂
  rw [ite_eq_right (by decide)] at h
  obtain ⟨x, hx, h⟩ := exceptBind_ok h
  obtain ⟨y, hy, -⟩ := exceptBind_ok h
  exact ⟨x, y, hx, hy⟩

theorem openMajorView_ans (v : MajorView) (s : CState) : Ans (openMajorView v) s := by
  unfold openMajorView
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split <;> exact .pure _ _

/-- The refusing conversion of what the loop answers for a major premise. -/
theorem natMajor_answers (C : Ctx lim eager env G r₀) (hE : LoopEnv env) {s s' : CState} {σ : List Expr}
    {major w M : Expr} (hw : LRes (.verified lim) eager env (· = 0) major w s s')
    (he : LTm s.loops.specs d major) (hi : Inst lim eager env d s σ major [] M)
    (hM : Leaf env M ∨ ∃ x y, G.whnf d M = .ok x ∧ natMajorToCtor (.verified lim) env x = .ok y) :
    Answers (natMajorToCtor (.verified lim) env w) := by
  by_cases hl : ∃ k, w = .lit (.natVal k)
  · obtain ⟨k, rfl⟩ := hl
    have hx : whnf (.verified lim) eager env d M = .ok (.lit (.natVal k)) := by
      have := (hw.le' he.ok).whnfLe rfl hE hi.closing he.ws hi.bd hi.inst rfl (.lit (.natVal k))
        (LitArg.whnf (lim := lim) (d := d) (eager := eager) hE (.inl ⟨_, rfl⟩)).1 rfl
      rw [hi.eq]; exact this
    rcases hM with hM | ⟨x, y, h₁, h₂⟩
    · rw [whnf_ctor hE hM.1 hM.2] at hx
      cases hx
      exact absurd hM.1 (by simp [isCtorApp, getAppFn])
    · rw [C.whnf_le h₁] at hx
      cases hx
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
    {major M m : Expr} {σ : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s)
    (he : LTm s.loops.specs d major) (hi : Inst lim eager env d s σ major [] M)
    (hp : prepareMajor (.verified lim) G env d n isK rules M = .ok m)
    (hleaf : Leaf env M → WAns lim eager env r₀ d M) :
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
      have hM := prepareMajor_first_G hp hf
      have hA : WAns lim eager env r₀ d M := hM.elim hleaf fun ⟨_, _, h, _⟩ => C.asked h
      refine (hA.inn hs hh he hi).bind fun w s₁ h₁ => ?_
      have hw := (C.loops.inn hs hh he h₁).1
      exact (Ans.of_total (litToCtorIfNatC_spec hw.step.ok w fun _ => natMajor_answers C hE hw he hi hM)).bind
        fun _ _ _ => openMajorView_ans _ _
    · exact .pure _ _
  | false =>
    have hcl := he.closed hs.loops hop
    obtain rfl := hi.eq_closed hcl
    replace hp : prepareMajor (.verified lim) G env d n isK rules (unspec s.loops.specs major) = .ok m := hp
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
    obtain ⟨hst₁, hOK₁, hl₁, hb₁, hp₁⟩ := firstView_run C.sound hs he hop hr₁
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
    obtain ⟨hst₂, hprf, -⟩ := isProofInLoop_run C.sound hst₁.ok hl₁ hr₂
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
      have hh₁ := hst₁.hot hh
      have hh₂ := hst₂.hot hh₁
      have hl₂ := hl₁.grow hst₂.le
      have hi₂ : Inst lim eager env d s₂ [] v₁.expr [] (unspec s₁.loops.specs v₁.expr) := by
        have := Inst.of_closed (lim := lim) (eager := eager) (env := env) (d := d)
          (hl₂.closed hst₂.ok.loops (isOpen_false.mpr hb₁))
        rwa [unspec_grow hst₂.le hl₁.ok] at this
      refine ((C.asked hx).inn hst₂.ok hh₂ hl₂ hi₂).bind fun w s₃ hr₃ => ?_
      obtain ⟨hw, hfin⟩ := C.loops.inn hst₂.ok hh₂ hl₂ hr₃
      split
      rotate_left
      · exact .pure _ _
      rename_i ha
      refine (Ans.of_total (litToCtorIfNatC_spec hw.step.ok w fun _ =>
        natMajor_answers C hE hw hl₂ hi₂ (.inr ⟨x, y, hx, hy⟩))).bind fun w' s₄ hr₄ => ?_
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

end ConLeche.Cached
