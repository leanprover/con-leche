module

public import ConLeche.Verify.Cached.LoopStateC
public import ConLeche.Verify.Cached.LoopOutC
public import ConLeche.Verify.Cached.LoopKeepsC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.Cached.LoopVarsC
import Std.Data.HashMap.Lemmas

public section

/-!
# Making specialised recursors and markers

The operations that add to `LoopState.specs` (`getSpecM`, `getProjSpecM`, `getMarkM`) keep the invariant, and
what they answer stands for the recursor, or the term, they were asked for.  With them, folding a projection
(`foldProjsM`) and specialising what a normalised body is stuck on (`specialiseM`) change nothing of
what a term stands for.
-/

namespace ConLeche.Cached

open ConLeche Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env}

/-- Some recursor is specialised. -/
@[expose] def HasSpecs (s : CState) : Prop := s.loops.specs ≠ #[]

/-- **A step inside `whnf`'s loop**: the invariant holds after it, the specialised recursors are
still there, and so is the body that is being normalised. -/
structure LStep (cfg : CoreConfig) (eager : Bool) (env : Env) (s s' : CState) : Prop where
  ok : CSOK cfg eager env s'
  le : SpecsLe s.loops.specs s'.loops.specs
  /-- (before a recursor is specialised the variable is of no interest) -/
  nv : HasSpecs s → s'.loops.natVar = s.loops.natVar

theorem LStep.refl {s : CState} (h : CSOK cfg eager env s) : LStep cfg eager env s s :=
  ⟨h, .refl _, fun _ => rfl⟩

theorem LStep.hasSpecs {s s' : CState} (h : LStep cfg eager env s s') (hh : HasSpecs s) : HasSpecs s' := by
  intro he
  apply hh
  apply Array.eq_empty_of_size_eq_zero
  apply Classical.byContradiction
  intro hne
  have hlt : 0 < s.loops.specs.size := by omega
  have := h.le 0 s.loops.specs[0] (by simp [hlt])
  rw [he] at this
  simp at this

theorem LStep.trans {s₁ s₂ s₃ : CState} (h₁ : LStep cfg eager env s₁ s₂)
    (h₂ : LStep cfg eager env s₂ s₃) : LStep cfg eager env s₁ s₃ :=
  ⟨h₂.ok, h₁.le.trans h₂.le, fun hh => (h₂.nv (h₁.hasSpecs hh)).trans (h₁.nv hh)⟩

/-- A step that fills the tables of pure functions leaves the loops alone. -/
theorem LStep.of_fill {s s' : CState} (hs : CSOK cfg eager env s)
    (h : PureFill env s s') : LStep cfg eager env s s' :=
  ⟨hs.fill h, by rw [h.loops]; exact .refl _, fun _ => by rw [h.loops]⟩

theorem LStep.of_hyps {s s' : CState} (h : CSOK cfg eager env s') (hh : HypsOnly s s') :
    LStep cfg eager env s s' := by obtain ⟨_, rfl⟩ := hh; exact ⟨h, .refl _, fun _ => rfl⟩

theorem LStep.of_out {s s' : CState} (h : CSOK cfg eager env s') (hh : OutOnly s s') :
    LStep cfg eager env s s' := by obtain ⟨_, _, rfl⟩ := hh; exact ⟨h, .refl _, fun _ => rfl⟩

/-! ## In a body, and outside the loop -/

/-- **A run on the loops' tables, in a body of its own** (`inBodyM`): `x` starts with the recursors
there are, and where it keeps the invariant and the recursors, so does the whole. -/
theorem inBodyM_run {α : Type} {v : Option Nat} {x : CheckCM α} {r : α} {s s' : CState}
    (hs : CSOK cfg eager env s) (h : inBodyM v x s = .ok (r, s')) :
    ∃ s₁ s₂, CSOK cfg eager env s₁ ∧ s₁.loops.specs = s.loops.specs ∧ s₁.loops.natVar = v ∧
      x s₁ = .ok (r, s₂) ∧ (CSOK cfg eager env s₂ → SpecsLe s₁.loops.specs s₂.loops.specs →
        LStep cfg eager env s s' ∧ s'.loops.specs = s₂.loops.specs) := by
  unfold inBodyM at h
  obtain ⟨⟨c, w, v₀⟩, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨r₂, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨u, s₃, h₃, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain rfl := run_modifyLoops.mp h₃
  have h₁' : ((s.loops.openCoreC, s.loops.openWhnfC, s.loops.natVar),
      { s with loops := { s.loops with openCoreC := {}, openWhnfC := {}, natVar := v } }) =
      ((c, w, v₀), s₁) := Except.ok.inj h₁
  injection h₁' with hc hs₁
  injection hc with hc hw
  injection hw with hw hv
  subst hc hw hv
  have hl := hs.loops
  refine ⟨s₁, s₂, ?_, by rw [← hs₁], by rw [← hs₁], h₂, fun hs₂ hle => ⟨⟨?_, ?_, fun _ => rfl⟩, rfl⟩⟩
  · rw [← hs₁]
    refine hs.setLoops { hl with openCoreC := ?_, openWhnfC := ?_ } <;> (intros; simp_all)
  · have hl₂ := hs₂.loops
    have hle' : SpecsLe s.loops.specs s₂.loops.specs := by rw [← hs₁] at hle; exact hle
    exact hs₂.setLoops { hl₂ with
      openCoreC := fun k v h => (hl.openCoreC k v h).grow hle'
      openWhnfC := fun k v h => ⟨(hl.openWhnfC k v h).1.grow hle',
        fun hm => (hl.openWhnfC k v h).2.1 (hm.of_grow hle' (hl.openWhnfC k v h).1.val), fun ho =>
        ((hl.openWhnfC k v h).2.2 ho).grow hle' (hl.openWhnfC k v h).1.val⟩ }
  · rw [← hs₁] at hle; exact hle

/-- **A run of the plain core from the loop**, on the loops' own tables: it may specialise more
recursors, and keeps those there are. -/
theorem outsideM_run {α : Type} {x : CheckCM α} {Q : α → Prop} {s s' : CState} {a : α}
    (hs : CSOK cfg eager env s) (hk : ∀ S, Keeps S x)
    (hx : ∀ s₁ a s₂, CSOK cfg eager env s₁ → x s₁ = .ok (a, s₂) → CSOK cfg eager env s₂ ∧ Q a)
    (h : outsideM x s = .ok (a, s')) : LStep cfg eager env s s' ∧ Q a := by
  obtain ⟨s₁, s₂, hs₁, -, -, hr, hst⟩ := inBodyM_run hs h
  obtain ⟨hs₂, hQ⟩ := hx _ _ _ hs₁ hr
  exact ⟨(hst hs₂ (keeps_iff_run.mp (hk _) _ _ _ hr (.refl _))).1, hQ⟩

/-! ## A new recursor -/

/-- What `specialisable` says of a stored recursor at its levels. -/
structure SpecFacts (env : Env) (c : Name) (us : List Level) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule) (nP : Nat) : Prop where
  stored : ∃ cv, env.find? c = some (.recInfo cv mI rP isK rules) ∧
    us.length = cv.levelParams.length ∧ (Expr.peelPis (mI + 1) cv.type).isSome = true
  le : rP ≤ mI
  noCert : ∀ rl ∈ rules, ∃ cvj nF T, env.find? rl.ctor = some (.ctorInfo cvj nP nF T) ∧
    iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true

theorem specialisable_facts {c : Name} {cv : ConstantVal} {us : List Level} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hc : env.find? c = some (.recInfo cv mI rP isK rules))
    (h : specialisable env.find? cv us mI rP isK rules = true) :
    SpecFacts env c us mI rP isK rules (ctorParams env.find? rules) := by
  simp only [specialisable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨⟨cv, hc, h₁, h₃⟩, h₂, fun rl hrl => ?_⟩
  have := h₄ rl hrl
  split at this
  · rename_i cvj nP nF T hj
    obtain ⟨hnP, hno⟩ := (Bool.and_eq_true _ _).mp this
    exact ⟨cvj, nF, T, eq_of_beq hnP ▸ hj, hno⟩
  · exact nomatch this

theorem SpecWF.facts {S : Array SpecRec} {sr : SpecRec} (h : SpecWF env S sr) :
    SpecFacts env sr.recN sr.us sr.mI sr.rP sr.isK sr.rules sr.nP := ⟨h.stored, h.le, h.noCert⟩

/-- The specialised recursor of `c.{us} pre` at the bound variables `ps`. -/
structure SpecFor (S : Array SpecRec) (c : Name) (us : List Level) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule) (pre : List Expr) (i : Nat) (ps : List Nat) (sr : SpecRec) : Prop where
  get : S[i]? = some sr
  isRec : sr.mark = none
  projs : sr.projs = []
  recN_eq : sr.recN = c
  us_eq : sr.us = us
  mI_eq : sr.mI = mI
  rP_eq : sr.rP = rP
  isK_eq : sr.isK = isK
  rules_eq : sr.rules = rules
  k_eq : sr.k = ps.length
  out : sr.out.instantiateLift (ps.map Expr.bvar).reverse =
    mkAppN (.const c us) (pre.map (unspec S))

theorem mkAppN_const_inj {c c' : Name} {us us' : List Level} {as bs : List Expr}
    (h : mkAppN (.const c us) as = mkAppN (.const c' us') bs) : c = c' ∧ us = us' ∧ as = bs := by
  have h₁ := congrArg getAppFn h
  have h₂ := congrArg getAppArgs h
  rw [getAppFn_mkAppN, getAppFn_mkAppN] at h₁
  rw [getAppArgs_mkAppN, getAppArgs_mkAppN] at h₂
  injection h₁ with h₁ h₃
  exact ⟨h₁, h₃, by simpa [getAppArgs] using h₂⟩

/-- **Terms with their variables renumbered as parameters** (`abstractVars`), unfolded: over the parameters, each
used, and back at the variables what they were. -/
theorem abstract_facts {l : LoopState} (hl : LoopOK cfg eager env l) {pre : List Expr}
    (hok : ∀ a ∈ pre, SpecOK l.specs a 0) :
    let ps := prefixBVars pre
    let pre' := pre.map (·.instantiateLift (renumber ps))
    (∀ a ∈ pre', SpecOK l.specs a 0) ∧
      (∀ a ∈ pre'.map (unspec l.specs), a.looseBVarsBounded ps.length = true) ∧
      (pre'.map (unspec l.specs)).map (·.instantiateLift (ps.map Expr.bvar).reverse) = pre.map (unspec l.specs) ∧
      ∀ j < ps.length, ∃ a ∈ pre'.map (unspec l.specs), a.hasLooseBVar j = true := by
  intro ps pre'
  let S := l.specs
  have hO : OutsOK S := hl.outs
  have hvars : ∀ v ∈ renumber ps, SpecOK S v 0 := fun v hv => by
    obtain ⟨n, rfl, -⟩ := renumber_mem hv; trivial
  have hok' : ∀ a ∈ pre', SpecOK S a 0 := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact SpecOK.instantiateLift hvars 0 (hok b hb)
  refine ⟨hok', fun a ha => ?_, ?_, fun j hj => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    refine unspec_bounded hO (hok' b hb) ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    by_cases h0 : ps = []
    · have hcl : c.looseBVarsBounded 0 = true := bounded_of_loose fun j hj => by
        have := (prefixBVars_spec pre).2.1 c hc j hj
        rw [show prefixBVars pre = [] from h0] at this
        exact absurd this List.not_mem_nil
      rw [instantiateLift_eq_self hcl]
      exact looseBVarsBounded_le hcl (Nat.zero_le _)
    · have := looseBVarsBounded_instantiateLift_open (vs := renumber ps) (k := ps.length)
        (fun v hv => by
          obtain ⟨n, rfl, hn⟩ := renumber_mem hv
          simpa [looseBVarsBounded] using hn h0) c 0
        (bounded_of_loose fun j hj => by
          obtain ⟨q, hq⟩ := List.getElem?_of_mem ((prefixBVars_spec pre).2.1 c hc j hj)
          have := (List.getElem?_eq_some_iff.mp (renumber_get (prefixBVars_spec pre).1 hq)).1
          simp only [ps] at *
          omega)
      rwa [Nat.zero_add] at this
  · simp only [pre', List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp_apply]
    have hb : ∀ v ∈ (ps.map Expr.bvar).reverse, SpecOK S v 0 := fun v hv => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv); trivial
    have hid : ((ps.map Expr.bvar).reverse).map (unspec S) = (ps.map Expr.bvar).reverse := by
      conv => rhs; rw [← List.map_id (ps.map Expr.bvar).reverse]
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv); rfl
    have := unspec_instantiateLift hO hb 0 (SpecOK.instantiateLift hvars 0 (hok a ha))
    rw [hid] at this
    rw [← this, renumber_back ha]
  · obtain ⟨hnd, -, hocc⟩ := prefixBVars_spec pre
    have hq : ps[ps.length - 1 - j]? = some ps[ps.length - 1 - j] :=
      List.getElem?_eq_getElem (by omega)
    obtain ⟨a, ha, hv⟩ := hocc _ (List.mem_of_getElem? hq)
    have hr := renumber_get hnd hq
    rw [show ps.length - 1 - (ps.length - 1 - j) = j by omega] at hr
    have hocc' := hasLooseBVar_instantiateLift (j := j) hr (by simp [hasLooseBVar]) a 0
      (by rwa [Nat.zero_add])
    rw [Nat.zero_add] at hocc'
    have hin : a.instantiateLift (renumber ps) ∈ pre' := List.mem_map.mpr ⟨a, ha, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨_, hin, rfl⟩,
      unspecL_hasLooseBVar hl.fulls (as := []) (hok' _ hin) (.inl hocc')⟩

/-- A term with its variables renumbered is well scoped where the term is. -/
theorem abstract_ws {pre pre' : List Expr} {S : Array SpecRec} {vs : List Expr} {d : Nat}
    (hback : (pre'.map (unspec S)).map (·.instantiateLift vs) = pre.map (unspec S))
    (hws : ∀ a ∈ pre, WScoped d (unspec S a)) : ∀ a ∈ pre'.map (unspec S), WScoped d a := fun a ha => by
  have : a.instantiateLift vs ∈ pre.map (unspec S) := by
    rw [← hback]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
  obtain ⟨b, hb, he⟩ := List.mem_map.mp this
  exact WScoped_of_instantiateLift a 0 (he ▸ hws b hb)

theorem run_get_bind {β : Type} {f : CState → CheckCM β} {s s' : CState} {b : β} :
    (get >>= f) s = .ok (b, s') ↔ f s s = .ok (b, s') := by
  rw [run_bind]
  constructor
  · rintro ⟨a, s₁, h₁, h₂⟩; obtain ⟨rfl, rfl⟩ := run_get.mp h₁; exact h₂
  · exact fun h => ⟨s, s, run_get.mpr ⟨rfl, rfl⟩, h⟩

theorem run_pure_bind {α β : Type} {a : α} {f : α → CheckCM β} {s s' : CState} {b : β} :
    (pure a >>= f) s = .ok (b, s') ↔ f a s = .ok (b, s') := Iff.rfl

theorem newSpecM_run {sr : Nat → SpecRec} {ix : Nat → LoopState → LoopState} {s s' : CState}
    {i : Nat} (h : newSpecM sr ix s = .ok (i, s')) : i = s.loops.specs.size ∧
      s' = { s with loops := ix i { s.loops with specs := s.loops.specs.push (sr i) } } := by
  unfold newSpecM at h
  rw [run_get_bind] at h
  obtain ⟨_, s₁, h₁, h₂⟩ := run_bind.mp h
  obtain rfl := run_modifyLoops.mp h₁
  obtain ⟨rfl, rfl⟩ := run_pure.mp h₂
  exact ⟨rfl, rfl⟩

/-- **`getSpecM`**: the specialised recursor it answers, at the variables it answers, stands for the
recursor at the prefix. -/
theorem getSpecM_run {c : Name} {us : List Level} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {nP : Nat} {pre : Array Expr} {i : Nat} {ps : List Nat} {s s' : CState} (hs : CSOK cfg eager env s)
    (hE : LoopEnv env) (hf : SpecFacts env c us mI rP isK rules nP) (hpre : pre.size = rP)
    (hok : ∀ a ∈ pre.toList, SpecOK s.loops.specs a 0) {d : Nat}
    (hws : ∀ a ∈ pre.toList, WScoped d (unspec s.loops.specs a))
    (h : getSpecM c us mI rP isK rules nP pre s = .ok ((i, ps), s')) :
    LStep cfg eager env s s' ∧ ∃ sr, SpecFor s'.loops.specs c us mI rP isK rules pre.toList i ps sr := by
  let S := s.loops.specs
  obtain ⟨hps, hpre'⟩ := abstractVars_spec pre
  obtain ⟨hok', hbd', hback, hfull⟩ := abstract_facts hs.loops hok
  unfold getSpecM at h
  simp only at h
  rw [hps] at h
  generalize prefixBVars pre.toList = ps' at *
  generalize hP : (abstractVars pre).2 = P at *
  generalize hq : pre.toList.map (·.instantiateLift (renumber ps')) = pre' at *
  have hout : ∀ {out : Expr}, out = mkAppN (.const c us) (pre'.map (unspec S)) →
      out.instantiateLift (ps'.map Expr.bvar).reverse =
        mkAppN (.const c us) (pre.toList.map (unspec S)) := fun ho => by
    rw [ho, instantiateLift_mkAppN, hback]; rfl
  -- the key
  have hkey : mkAppRange (.const c us) P 0 P.size = mkAppN (.const c us) pre' := by
    rw [mkAppRange_eq, List.drop_zero, List.take_of_length_le (by simp), hpre']
  have hkeyok : SpecOK S (mkAppN (.const c us) pre') 0 := SpecOK_mkAppN.mpr ⟨trivial, hok'⟩
  have hkeyu : unspec S (mkAppN (.const c us) pre') = mkAppN (.const c us) (pre'.map (unspec S)) := by
    rw [unspec_mkAppN (show SpecOK S (.const c us) 0 from trivial)]; rfl
  -- a recursor that is known under a name for the prefix
  have hit : ∀ {e : Expr} {i' : Nat}, s.loops.specIx[(e, ps'.length)]? = some i' →
      unspec S e = mkAppN (.const c us) (pre'.map (unspec S)) →
      ∃ sr, SpecFor S c us mI rP isK rules pre.toList i' ps' sr := by
    intro e i' hix he
    obtain ⟨sr, h₁, h₀, h₂, h₃, h₄, h₅⟩ := hs.loops.specIx _ _ _ hix
    have hw := hs.loops.specs _ _ h₁ h₀
    rw [he] at h₅
    have hc := h₅
    rw [hw.out] at hc
    obtain ⟨hcn, hcu, -⟩ := mkAppN_const_inj hc
    obtain ⟨cv, hst, -⟩ := hw.stored
    obtain ⟨cv', hst', -⟩ := hf.stored
    rw [hcn, hst'] at hst
    injection Option.some.inj hst with _ e₁ e₂ e₃ e₄
    exact ⟨sr, h₁, h₀, h₂, hcn, hcu, e₁.symm, e₂.symm, e₃.symm, e₄.symm, h₃, hout h₅⟩
  rw [run_get_bind, hkey] at h
  cases hix : s.loops.specIx[(mkAppN (.const c us) pre', ps'.length)]? with
  | some i' =>
    simp only [hix] at h
    obtain ⟨h₁, rfl⟩ := run_pure.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    exact ⟨.refl hs, hit hix hkeyu⟩
  | none =>
    simp only [hix] at h
    obtain ⟨out, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, hs₁, o₁, b₁, rfl⟩ := unspecM_run hs hkeyok h₁
    -- the unfolded prefix is well scoped, so it mentions no specialised constant
    have hws' := abstract_ws hback hws
    have houtw : WScoped d (unspec S (mkAppN (.const c us) pre')) := by
      rw [hkeyu]; exact WScoped_mkAppN_iff.mpr ⟨by simp [WScoped], hws'⟩
    have houtu : unspec S (unspec S (mkAppN (.const c us) pre')) = mkAppN (.const c us) (pre'.map (unspec S)) := by
      rw [unspec_WScoped houtw, hkeyu]
    rw [run_get_bind] at h
    dsimp only at h
    cases hix₂ : s.loops.specIx[(unspec S (mkAppN (.const c us) pre'), ps'.length)]? with
    | some i' =>
      simp only [S, hix₂] at h
      obtain ⟨_, s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨h₃, rfl⟩ := run_pure.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
      obtain rfl := run_modifyLoops.mp h₂
      have hL := hs₁.loops
      refine ⟨⟨hs₁.setLoops { hL with specIx := fun e k i hi => ?_ }, .refl _, fun _ => rfl⟩, hit hix₂ houtu⟩
      have hi' : (s.loops.specIx.insert (mkAppN (.const c us) pre', ps'.length) i')[(e, k)]? = some i := hi
      rw [Std.HashMap.getElem?_insert] at hi'
      split at hi'
      · rename_i hc
        simp only [beq_iff_eq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain rfl := Option.some.inj hi'
        obtain ⟨sr, h₁, h₀, h₂, h₃, h₄, h₅⟩ := hs.loops.specIx _ _ _ hix₂
        exact ⟨sr, h₁, h₀, h₂, h₃, hkeyok, by rw [h₅, houtu, hkeyu]⟩
      · exact hs.loops.specIx e k i hi'
    | none =>
    simp only [S, hix₂] at h
    obtain ⟨i', s₂, h₂, h⟩ := run_bind.mp h
    obtain ⟨h₃, rfl⟩ := run_pure.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
    obtain ⟨rfl, rfl⟩ := newSpecM_run h₂
    let sr : SpecRec :=
      { recN := c, us := us, k := ps'.length, pre := P,
        out := unspec S (mkAppN (.const c us) pre'), mI := mI, rP := rP, isK := isK, rules := rules,
        nP := nP, isNat := isNatRules nP rules, root := S.size }
    have hSle : SpecsLe S (S.push sr) := .push S sr
    have hget : (S.push sr)[S.size]? = some sr := by simp
    have hmap : pre'.map (unspec (S.push sr)) = pre'.map (unspec S) :=
      unspec_map_grow hSle hok'
    have hwf : SpecWF env (S.push sr) sr := by
      refine ⟨rfl, hf.stored, hf.le, hf.noCert, rfl, ?_, ?_, ?_, ?_, ?_, ⟨sr, hget, rfl⟩⟩
      · show P.size = rP
        rw [← Array.length_toList, hpre', ← hq]; simp [hpre]
      · show ∀ a ∈ P.toList, _
        rw [hpre']; exact fun a ha => (hok' a ha).grow hSle
      · show ∀ a ∈ P.toList.map _, _
        rw [hpre', hmap]; exact hbd'
      · show unspec S (mkAppN (.const c us) pre') = mkAppN (.const c us) (P.toList.map _)
        rw [hpre', hmap, hkeyu]
      · show ∀ j < ps'.length, ∃ a ∈ P.toList.map _, _
        rw [hpre', hmap]; exact hfull
    have hL := hs₁.loops.push hE (sr := sr) (fun _ => hwf) fun _ h => nomatch h
    refine ⟨⟨hs₁.setLoops { hL with specIx := fun e k i hi => ?_ }, hSle, fun _ => rfl⟩, sr, hget, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · have hi' : ((s.loops.specIx.insert (mkAppN (.const c us) pre', ps'.length) S.size).insertIfNew
          (unspec S (mkAppN (.const c us) pre'), ps'.length) S.size)[(e, k)]? = some i := hi
      show ∃ sr', (S.push sr)[i]? = _ ∧ _
      have hold : (s.loops.specIx.insert (mkAppN (.const c us) pre', ps'.length) S.size)[(e, k)]? = some i →
          ∃ sr', (S.push sr)[i]? = some sr' ∧ sr'.mark = none ∧ sr'.projs = [] ∧ sr'.k = k ∧
            SpecOK (S.push sr) e 0 ∧ sr'.out = unspec (S.push sr) e := fun h₂ => by
        rw [Std.HashMap.getElem?_insert] at h₂
        split at h₂
        · rename_i hc
          simp only [beq_iff_eq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain rfl := Option.some.inj h₂
          exact ⟨sr, hget, rfl, rfl, rfl, hkeyok.grow hSle, (unspec_grow hSle hkeyok).symm⟩
        · exact hL.specIx e k i h₂
      rw [Std.HashMap.getElem?_insertIfNew] at hi'
      split at hi'
      · rename_i hc
        obtain ⟨hc, -⟩ := hc
        simp only [beq_iff_eq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain rfl := Option.some.inj hi'
        exact ⟨sr, hget, rfl, rfl, rfl, SpecOK_WScoped houtw 0, (unspec_WScoped houtw).symm⟩
      · exact hold hi'
    · show (unspec S _).instantiateLift _ = mkAppN _ (pre.toList.map (unspec (S.push sr)))
      rw [unspec_map_grow hSle hok]
      exact hout hkeyu

/-! ## Projections -/

theorem getProjSpecM_run {i : Nat} {sr : SpecRec} {sn : Name} {j i' : Nat} {s s' : CState}
    (hs : CSOK cfg eager env s) (hE : LoopEnv env) (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none)
    (h : getProjSpecM i sr sn j s = .ok (i', s')) : LStep cfg eager env s s' ∧
      s'.loops.specs[i']? = some { sr with projs := sr.projs ++ [(sn, j)] } := by
  unfold getProjSpecM at h
  rw [run_get_bind] at h
  cases hix : s.loops.projIx[(i, sn, j)]? with
  | some i₁ =>
    simp only [hix] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨sr', h₁, -, h₂⟩ := hs.loops.projIx _ _ _ _ hix
    rw [hi] at h₁; obtain rfl := Option.some.inj h₁
    exact ⟨.refl hs, h₂⟩
  | none =>
    simp only [hix] at h
    obtain ⟨rfl, rfl⟩ := newSpecM_run h
    let sr' : SpecRec := { sr with projs := sr.projs ++ [(sn, j)] }
    have hSle : SpecsLe s.loops.specs (s.loops.specs.push sr') := .push _ _
    have hget : (s.loops.specs.push sr')[s.loops.specs.size]? = some sr' := by simp
    have hw := (hs.loops.specs i sr hi hm).grow hSle
    have hwf : SpecWF env (s.loops.specs.push sr') sr' :=
      ⟨hm, hw.stored, hw.le, hw.noCert, hw.isNat, hw.size, hw.ok, hw.bd, hw.out, hw.full, by
        obtain ⟨r, h₁, h₂⟩ := hw.root; exact ⟨r, h₁, h₂⟩⟩
    have hL := hs.loops.push hE (fun _ => hwf) fun _ h => by rw [show sr'.mark = none from hm] at h; exact nomatch h
    refine ⟨⟨hs.setLoops { hL with projIx := fun k sn' j' k' hk => ?_ }, hSle, fun _ => rfl⟩, hget⟩
    have h₂ : (s.loops.projIx.insert (i, sn, j) s.loops.specs.size)[(k, sn', j')]? = some k' := hk
    rw [Std.HashMap.getElem?_insert] at h₂
    split at h₂
    · rename_i hc
      simp only [beq_iff_eq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain rfl := Option.some.inj h₂
      exact ⟨sr, hSle _ _ hi, hm, hget⟩
    · exact hL.projIx k sn' j' k' h₂

theorem specNum?_specConst (i : Nat) : specNum? (specConst i) = some i := by
  simp [specConst, specNum?, specBase]

variable {S : Array SpecRec}

/-- What a spine headed by a specialised recursor stands for. -/
theorem unspec_spec_spine {e : Expr} {i : Nat} {sr : SpecRec} (hn : specNum? e.getAppFn = some i)
    (hi : S[i]? = some sr) : unspec S e = sr.term (e.getAppArgs.map (unspec S)) := by
  have : unspec S (mkAppN e.getAppFn e.getAppArgs) = sr.term (e.getAppArgs.map (unspec S)) := by
    rw [unspec, unspecL_map, List.append_nil]
    cases hf : e.getAppFn with
    | fvar k ty => rw [hf] at hn; simp only [unspecL, hn, Option.bind_some, hi]
    | _ => rw [hf] at hn; simp [specNum?] at hn
  rwa [mkAppN_getApp] at this

/-- Is it one, it has the arguments it needs. -/
theorem SpecOK.spine {e : Expr} {i : Nat} (h : SpecOK S e 0) (hn : specNum? e.getAppFn = some i) :
    ∃ sr, S[i]? = some sr ∧ sr.need ≤ e.getAppArgs.length ∧ ∀ a ∈ e.getAppArgs, SpecOK S a 0 := by
  rw [← mkAppN_getApp e, SpecOK_mkAppN] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hf : e.getAppFn with
  | fvar k ty =>
    rw [hf] at hn h₁
    obtain ⟨sr, hs, hle⟩ := h₁ i hn
    exact ⟨sr, hs, by simpa using hle, h₂⟩
  | _ => rw [hf] at hn; simp [specNum?] at hn

/-- The constant of `sr` at arguments: well formed, and what it stands for. -/
theorem specConst_spine {i : Nat} {sr : SpecRec} (hi : S[i]? = some sr) {as : List Expr}
    (hn : sr.need ≤ as.length) (ha : ∀ a ∈ as, SpecOK S a 0) :
    SpecOK S (mkAppN (specConst i) as) 0 ∧
      unspec S (mkAppN (specConst i) as) = sr.term (as.map (unspec S)) := by
  refine ⟨SpecOK_mkAppN.mpr ⟨fun j hj => ?_, ha⟩, ?_⟩
  · have : specNum? (specConst i) = some j := hj
    rw [specNum?_specConst] at this
    obtain rfl := Option.some.inj this
    exact ⟨sr, hi, by simpa using hn⟩
  · have hf : (mkAppN (specConst i) as).getAppFn = specConst i := by rw [getAppFn_mkAppN]; rfl
    rw [unspec_spec_spine (i := i) (sr := sr) (by rw [hf, specNum?_specConst]) hi, getAppArgs_mkAppN]
    rfl

theorem specHeadM_run {e : Expr} {o : Option (Nat × SpecRec)} {s s' : CState}
    (h : specHeadM e s = .ok (o, s')) : s = s' ∧ ∀ i sr, o = some (i, sr) →
      specNum? e.getAppFn = some i ∧ s.loops.specs[i]? = some sr ∧ sr.mark = none := by
  unfold specHeadM at h
  cases hn : specNum? e.getAppFn with
  | none =>
    simp only [hn] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some k =>
    simp only [hn] at h
    rw [run_get_bind] at h
    cases hr : s.loops.specs[k]? with
    | some r =>
      simp only [hr] at h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      refine ⟨rfl, fun i sr h => ?_⟩
      split at h
      · exact nomatch h
      · rename_i hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨rfl, hr, by simpa using hm⟩
    | none =>
      simp only [hr] at h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact ⟨rfl, fun _ _ h => nomatch h⟩

theorem SpecRec.need_le (sr : SpecRec) : sr.need ≤ sr.majorPos + 1 := by
  unfold SpecRec.need SpecRec.majorPos; split <;> omega

/-- How deep the head of `e` is: the measure that a fold makes smaller. -/
@[expose] def headSize : Expr → Nat
  | .app f _ => headSize f + 1
  | .proj _ _ b => headSize b + 1
  | _ => 0

theorem headSize_mkAppN : ∀ (as : List Expr) (f : Expr), headSize (mkAppN f as) = headSize f + as.length
  | [], _ => rfl
  | a :: as, f => by
    rw [mkAppN, headSize_mkAppN as, headSize, List.length_cons]; omega

theorem headSize_mkAppN_lt {f g : Expr} (h : headSize f < headSize g) (as : List Expr) :
    headSize (mkAppN f as) < headSize (mkAppN g as) := by
  rw [headSize_mkAppN, headSize_mkAppN]; omega

theorem getProjSpecsM_run : ∀ (projs : List (Name × Nat)) {i i' : Nat} {sr : SpecRec} {s s' : CState},
    CSOK cfg eager env s → LoopEnv env → s.loops.specs[i]? = some sr → sr.mark = none →
    getProjSpecsM i projs s = .ok (i', s') → LStep cfg eager env s s' ∧
      s'.loops.specs[i']? = some { sr with projs := sr.projs ++ projs }
  | [], i, i', sr, s, s', hs, _, hi, _, h => by
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨.refl hs, by simpa using hi⟩
  | (sn, j) :: projs, i, i', sr, s, s', hs, hE, hi, hm, h => by
    rw [getProjSpecsM, run_get_bind] at h
    simp only [hi] at h
    obtain ⟨i₁, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨hst, hi₁⟩ := getProjSpecM_run hs hE hi hm h₁
    obtain ⟨hst', hi'⟩ := getProjSpecsM_run projs hst.ok hE hi₁ hm h
    exact ⟨hst.trans hst', by simpa [List.append_assoc] using hi'⟩

/-- **Folded projections stand for the projections.**  A specialised recursor is at the head. -/
theorem foldProjsM_run {sn : Name} {j : Nat} {ps : List (Name × Nat)} {b : Expr} {o : Option Expr}
    {s s' : CState} (hs : CSOK cfg eager env s) (hE : LoopEnv env) (hb : SpecOK s.loops.specs b 0)
    (h : foldProjsM b sn j ps s = .ok (o, s')) : LStep cfg eager env s s' ∧
      ∀ f, o = some f → SpecOK s'.loops.specs f 0 ∧
        unspec s'.loops.specs f = projChain ps (.proj sn j (unspec s.loops.specs b)) ∧
        headSize f < headSize (.proj sn j b) ∧ ¬ MarkHead s'.loops.specs f := by
  unfold foldProjsM at h
  obtain ⟨o₁, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, hsp⟩ := specHeadM_run h₁
  cases o₁ with
  | none => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, fun _ h => nomatch h⟩
  | some p =>
    obtain ⟨i, sr⟩ := p
    obtain ⟨hn, hi, hm⟩ := hsp i sr rfl
    simp only at h
    split at h
    · rename_i hsz
      obtain ⟨i₁, s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨i', s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨hst₁, hget₁⟩ := getProjSpecM_run hs hE hi hm h₁
      obtain ⟨hst₂, hget⟩ := getProjSpecsM_run ps hst₁.ok hE hget₁ hm h₂
      have hst := hst₁.trans hst₂
      refine ⟨hst, fun f hf => ?_⟩
      obtain rfl := Option.some.inj hf
      obtain ⟨_, _, _, ha⟩ := hb.spine hn
      have hlen : b.getAppArgs.length = sr.majorPos + 1 := by
        rw [← getAppArgsArr_toList]; simpa using hsz
      have hx : mkAppRange (specConst i') (getAppArgsArr b) 0 (getAppArgsArr b).size =
          mkAppN (specConst i') b.getAppArgs := by
        rw [mkAppRange_eq, List.drop_zero, List.take_of_length_le (by simp), getAppArgsArr_toList]
      rw [hx]
      have hsp := specConst_spine hget (as := b.getAppArgs)
        (by rw [hlen]; exact SpecRec.need_le _) (fun a h => (ha a h).grow hst.le)
      refine ⟨hsp.1, ?_, ?_, ?_⟩
      rotate_left
      · conv => rhs; rw [headSize, ← mkAppN_getApp b]
        rw [headSize_mkAppN, headSize_mkAppN]
        show 0 + _ < _
        omega
      · rintro ⟨k, sr', hk, hsr', hmk⟩
        rw [getAppFn_mkAppN, show (specConst i').getAppFn = specConst i' from rfl, specNum?_specConst] at hk
        obtain rfl := Option.some.inj hk
        rw [hget] at hsr'
        obtain rfl := Option.some.inj hsr'
        exact hmk hm
      rw [hsp.2, unspec_spec_spine hn hi, unspec_map_grow hst.le ha, SpecRec.term_eq, SpecRec.term_eq]
      have hd : ∀ l : List Expr, l.length = sr.majorPos + 1 → l.drop (sr.majorPos + 1) = [] :=
        fun l hl => List.drop_of_length_le (by omega)
      have hl : (b.getAppArgs.map (unspec s.loops.specs)).length = sr.majorPos + 1 := by simp [hlen]
      show mkAppN (projChain (sr.projs ++ [(sn, j)] ++ ps) _) ((_ : List Expr).drop (sr.majorPos + 1)) = _
      rw [hd _ hl]
      simp [projChain, List.foldl_append, mkAppN]
      rfl
    · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, fun _ h => nomatch h⟩

/-! ## Specialising what a body is stuck on -/

theorem foldl_app_bvars : ∀ (ps : List Nat) (f : Expr),
    ps.foldl (fun f j => Expr.app f (.mkBvar j)) f = mkAppN f (ps.map Expr.bvar)
  | [], _ => rfl
  | j :: ps, f => by
    rw [List.foldl_cons, Expr.mkBvar_eq]
    exact foldl_app_bvars ps _

/-- The invariant says nothing of the rules that have fired. -/
theorem markFiredM_run {i : Nat} {cj : Name} {u : Unit} {s s' : CState} (hs : CSOK cfg eager env s)
    (h : markFiredM i cj s = .ok (u, s')) : LStep cfg eager env s s' ∧ s'.loops.specs = s.loops.specs := by
  obtain rfl := run_modifyLoops.mp h
  have hl := hs.loops
  exact ⟨⟨hs.setLoops { hl with }, (LStep.refl hs).le, fun _ => rfl⟩, rfl⟩

/-- **`specAppM`'s answer stands for the recursor's application.** -/
theorem specAppM_run {c : Name} {us : List Level} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {nP : Nat} {pre : Array Expr} {projs : List (Name × Nat)} {args : Array Expr} {k : Nat} {r : Expr}
    {s s' : CState} (hs : CSOK cfg eager env s) (hE : LoopEnv env)
    (hf : SpecFacts env c us mI rP isK rules nP) (hpre : pre.size = rP)
    (hok : ∀ a ∈ pre.toList, SpecOK s.loops.specs a 0) {d : Nat}
    (hws : ∀ a ∈ pre.toList, WScoped d (unspec s.loops.specs a))
    (hargs : ∀ a ∈ args.toList.drop k, SpecOK s.loops.specs a 0)
    (hlen : mI - rP + 1 ≤ (args.toList.drop k).length)
    (h : specAppM c us mI rP isK rules nP pre projs args k s = .ok (r, s')) :
    LStep cfg eager env s s' ∧ SpecOK s'.loops.specs r 0 ∧
      unspec s'.loops.specs r = mkAppN (projChain projs (mkAppN (.const c us)
        (pre.toList.map (unspec s.loops.specs) ++
          ((args.toList.drop k).map (unspec s.loops.specs)).take (mI - rP + 1))))
        (((args.toList.drop k).map (unspec s.loops.specs)).drop (mI - rP + 1)) ∧
      ¬ MarkHead s'.loops.specs r := by
  unfold specAppM at h
  obtain ⟨⟨i, ps⟩, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨i', s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain ⟨hst₁, sr, hsr⟩ := getSpecM_run hs hE hf hpre hok hws h₁
  obtain ⟨hst₂, hi'⟩ := getProjSpecsM_run projs hst₁.ok hE hsr.get hsr.isRec h₂
  have hst := hst₁.trans hst₂
  rw [hsr.projs, List.nil_append] at hi'
  let sr' : SpecRec := { sr with projs := projs }
  have hmp : sr'.majorPos = ps.length + (mI - rP) := by
    show sr.k + (sr.mI - sr.rP) = _; rw [hsr.k_eq, hsr.mI_eq, hsr.rP_eq]
  have hr : mkAppRange (ps.foldl (fun f j => Expr.app f (.mkBvar j)) (specConst i')) args k args.size =
      mkAppN (specConst i') (ps.map Expr.bvar ++ args.toList.drop k) := by
    rw [mkAppRange_eq, List.take_of_length_le (by simp), foldl_app_bvars, mkAppN_append]
  rw [hr]
  have hsp := specConst_spine (sr := sr') hi' (as := ps.map Expr.bvar ++ args.toList.drop k)
    (by
      refine Nat.le_trans sr'.need_le ?_
      rw [hmp, List.length_append, List.length_map]; omega)
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha; trivial
      · exact (hargs a ha).grow hst.le)
  refine ⟨hst, hsp.1, ?_, ?_⟩
  rotate_left
  · rintro ⟨j, sr₁, hj, hsr₁, hmk⟩
    rw [getAppFn_mkAppN, show (specConst i').getAppFn = specConst i' from rfl, specNum?_specConst] at hj
    obtain rfl := Option.some.inj hj
    rw [hi'] at hsr₁
    obtain rfl := Option.some.inj hsr₁
    exact hmk hsr.isRec
  rw [hsp.2, SpecRec.term_eq, List.map_append, unspec_map_grow hst.le hargs]
  have hb : (ps.map Expr.bvar).map (unspec s₂.loops.specs) = ps.map Expr.bvar := by
    rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have hk : sr'.k = (ps.map Expr.bvar).length := by rw [List.length_map]; exact hsr.k_eq
  have hout : sr'.out.instantiateLift (ps.map Expr.bvar).reverse =
      mkAppN (.const c us) (pre.toList.map (unspec s.loops.specs)) := by
    have := hsr.out; rwa [unspec_map_grow hst₁.le hok] at this
  rw [hb, hk, List.take_left' rfl, List.drop_left' rfl, hmp, hout, List.length_map, ← mkAppN_append,
    show ps.length + (mI - rP) + 1 - ps.length = mI - rP + 1 by omega]
  congr 1
  rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append, List.length_map]
  congr 1
  omega

end ConLeche.Cached
