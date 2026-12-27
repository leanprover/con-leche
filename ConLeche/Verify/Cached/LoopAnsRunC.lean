module

public import ConLeche.Verify.Cached.LoopAnsC
import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.Cached.LoopAnsRuleC
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.EnvBound
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops answer: the spine and `whnfCore`
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-! ## The spine -/

theorem ifHypsM_ans {α : Type} {x : Unit → CheckCM (Option α)} {s : CState} (h : Ans (x ()) s) :
    Ans (ifHypsM x) s := by
  unfold ifHypsM
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact .pure _ _
  · exact h

theorem secondRound_ans {α : Type} {x : Unit → CheckCM (Option α)} {s : CState} (h : Ans (x ()) s) :
    Ans (if CoreAt.loops.inLoops then ifHypsM x else pure none) s := ifHypsM_ans h

theorem secondRound_run {α : Type} {x : Unit → CheckCM (Option α)} {o : Option α} {s s' : CState}
    (h : (if CoreAt.loops.inLoops then ifHypsM x else pure none) s = .ok (o, s')) :
    (o = none ∧ s = s') ∨ x () s = .ok (o, s') := ifHyps_run h

theorem betaPeelI_ans {opn : Bool} {args : Array Expr} {i : Nat} : ∀ (n k : Nat) (t : Expr) {s : CState},
    args.size - k = n → Ans (betaPeelI d opn t i args k) s := by
  intro n
  induction n with
  | zero =>
    intro k t s hn
    rw [betaPeelI.eq_def, dite_eq_right (by omega)]; exact .pure _ _
  | succ n ih =>
    intro k t s hn
    rw [betaPeelI.eq_def, dite_eq_left (by omega)]
    split
    · exact ih _ _ (by omega)
    · exact .pure _ _

/-- The front of a spine, applied to its rest. -/
theorem InstT.front {nv : Option Nat} {S : Array SpecRec} {f z : Expr} {rest σ args : List Expr}
    (hi : InstT lim eager env d nv σ (unspec S (mkAppN f rest)) args z) (he : LTm S d (mkAppN f rest))
    (hf : SpecOK S f 0) :
    ∃ args', InstT lim eager env d nv σ (unspec S f) args' z ∧
      z = mkAppN ((unspec S f).instantiateLift σ) args' := by
  have hw := he.ws
  have hbd := hi.bd
  have heq := hi.eq
  rw [unspec_mkAppN hf] at hw hbd heq
  rw [WScoped_mkAppN_iff] at hw
  rw [bounded_mkAppN_iff] at hbd
  rw [instantiateLift_mkAppN, ← mkAppN_append] at heq
  exact ⟨_, ⟨hi.closing, hbd.1, (hi.closing.inst_args hw.2 hbd.2).append hi.inst, heq⟩, heq⟩

/-- **The redex at the front of a spine `c.{us} args`** of which `z` is an instance, and its major premise. -/
theorem recMajor_inst {c : Name} {us : List Level} {mI : Nat} {args : Array Expr} (hk : mI + 1 ≤ args.size)
    {z : Expr} {σ args' : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s)
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (hz : Inst lim eager env d s σ (mkAppN (.const c us) args.toList) args' z) :
    ∃ (t M : Expr) (as : List Expr), t = (unspec s.loops.specs (mkAppN (.const c us)
        (args.toList.take (mI + 1)))).instantiateLift σ ∧ z = mkAppN t as ∧ t.getAppFn = .const c us ∧
      t.getAppArgs.length = mI + 1 ∧ t.getAppArgs.getD mI (.bvar 0) = M ∧
      Inst lim eager env d s σ (spineArg args mI) [] M ∧ LTm s.loops.specs d (spineArg args mI) := by
  have hargs := loopIota_args hs he
  have hmajq : spineArg args mI = args.toList[mI]'(by simp; omega) := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; simp
  have hmaj : spineArg args mI ∈ args.toList := by rw [hmajq]; exact List.getElem_mem _
  -- the redex
  have hsplit : mkAppN (.const c us) args.toList =
      mkAppN (mkAppN (.const c us) (args.toList.take (mI + 1))) (args.toList.drop (mI + 1)) := by
    rw [← mkAppN_append, List.take_append_drop]
  have hok₀ : SpecOK s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1))) 0 :=
    SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (hargs a (List.mem_of_mem_take ha)).ok⟩
  have he' := he
  have hz' := hz
  unfold Inst at hz'
  rw [hsplit] at he' hz'
  obtain ⟨as, hz₀, hzeq⟩ := hz'.front he' hok₀
  have hu₀ : unspec s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1))) =
      mkAppN (.const c us) ((args.toList.take (mI + 1)).map (unspec s.loops.specs)) :=
    unspec_mkAppN (by trivial) _
  have hf₀ : (unspec s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1)))).getAppFn =
      .const c us := by rw [hu₀, getAppFn_mkAppN]; rfl
  have ha₀ : (unspec s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1)))).getAppArgs =
      (args.toList.take (mI + 1)).map (unspec s.loops.specs) := by
    rw [hu₀, getAppArgs_mkAppN]; simp [getAppArgs]
  have hf₁ := getAppFn_instantiateLift hf₀ σ 0
  have ha₁ := getAppArgs_instantiateLift hf₀ σ 0
  rw [ha₀] at ha₁
  have hl₁ : ((unspec s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1)))).instantiateLift
      σ).getAppArgs.length = mI + 1 := by rw [ha₁]; simp; omega
  have hbd : (unspec s.loops.specs (spineArg args mI)).looseBVarsBounded σ.length = true := by
    have := hz₀.bd
    rw [hu₀, bounded_mkAppN_iff] at this
    refine this.2 _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
    rw [hmajq]
    exact List.mem_take_iff_getElem.mpr ⟨mI, by simp; omega, rfl⟩
  have him : Inst lim eager env d s σ (spineArg args mI) [] _ := ⟨hz.closing, hbd, by simp [InstArgs], rfl⟩
  have hgd : ((unspec s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1)))).instantiateLift
      σ).getAppArgs.getD mI (.bvar 0) = mkAppN ((unspec s.loops.specs (spineArg args mI)).instantiateLift σ) [] := by
    rw [ha₁, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_take,
      ite_eq_left (by omega), List.getElem?_eq_getElem (by simp; omega), hmajq]
    rfl
  exact ⟨_, _, as, rfl, hzeq, hf₁, hl₁, hgd, him, hargs _ hmaj⟩

/-- **The ι step inside the loop answers.** -/
theorem iotaInLoop_ans (C : Ctx lim eager env G r₀) {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (hc : env.find? c = some (.recInfo cv mI rP isK rules))
    (hus : us.length = cv.levelParams.length) {args : Array Expr} (hk : mI + 1 ≤ args.size)
    {z : Expr} {σ args' : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (hz : Inst lim eager env d s σ (mkAppN (.const c us) args.toList) args' z) {n m : Nat} {P : Prop}
    (hI : IotaAt lim eager env G P d n m z) (hn : n < mI + 1) (hm : mI + 1 ≤ m)
    (hleaf : LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    Ans (iotaInLoopI .verified (mkFEnv env) r₀ d c us cv mI rP isK rules (mkAppN (.const c us) args.toList)
      args) s := by
  have he' := he
  have hsplit : mkAppN (.const c us) args.toList =
      mkAppN (mkAppN (.const c us) (args.toList.take (mI + 1))) (args.toList.drop (mI + 1)) := by
    rw [← mkAppN_append, List.take_append_drop]
  rw [hsplit] at he'
  have hok₀ : SpecOK s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1))) 0 :=
    SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (loopIota_args hs he a (List.mem_of_mem_take ha)).ok⟩
  obtain ⟨t, M, as, ht, hzeq, hf₁, hl₁, hgd, him, hem⟩ := recMajor_inst hk hs he hz
  have ho := (hI _ _ _ _ _ _ _ _ _ hzeq hf₁ hc hl₁ hn hm).imp id (·.2)
  rw [iotaInLoopI.eq_def]
  split
  rotate_left
  · exact .pure _ _
  rename_i hpi
  have hp := PrepAns.of_iota hf₁ hc hl₁ hus hpi ho
  rw [hgd] at hp
  have hE := hs.loops.lits hh
  have hnl : ¬ ToLeaf (.verified lim) eager env d z := not_leaf (by rw [hzeq, getAppFn_mkAppN]; exact hf₁) hc
  refine (prepareInLoop_ans C hs hh hem him hp (hleaf hE hnl _)).bind fun v s₁ h₁ => ?_
  obtain ⟨hst₁, hv⟩ := prepareInLoop_run C.henv C.sound C.loops hs hh hem h₁
  split
  rotate_left
  · exact .pure _ _
  split
  rotate_left
  · exact .pure _ _
  rename_i cj _ _ _ _ _ _ rl hrl
  obtain ⟨⟨-, hcj⟩, -⟩ := hv
  refine Ans.step (x := pure _) rfl ?_
  split
  rotate_left
  · exact .pure _ _
  split
  · refine Ans.step (x := pure _) rfl ?_
    refine (Ans.of_triple (ruleBodyAtM_spec_of_find hst₁.ok.tables hc hrl)).bind fun _ _ _ => ?_
    refine Ans.step (x := pure _) rfl (Ans.step (x := pure _) rfl ?_)
    exact (markHypsM_ans _ _ _ _).bind fun _ _ _ => .pure _ _
  split
  · exact .pure _ _
  rename_i hop
  have hop : isOpen (mkAppN (.const c us) args.toList) = false := by simpa using hop
  rw [dropArgs_mkAppN]
  rename_i hno _
  -- the specification's ι step answers: a rule that needs a certificate reduces no major premise in place
  obtain ⟨o, ho⟩ := ho.resolve_right fun ⟨f, pe, hp, hm, _⟩ => hno (by
    obtain ⟨c', us', cv', mI', rP', rules', hfn, hc', -, -, -, -, -, hnc⟩ := hm
    rw [hp] at hf₁
    simp only [getAppFn, hfn] at hf₁
    injection hf₁ with h₁ _
    rw [h₁, hc] at hc'
    cases hc'
    obtain ⟨_, _, _, _, hk, hnc⟩ := hnc rl (List.mem_of_find?_eq_some hrl)
    have hcj' : rl.ctor = cj := by simpa using List.find?_some hrl
    rw [hcj', hcj] at hk
    cases hk
    simpa only [mkFEnv_find_fun] using hnc)
  refine (unspecM_ans _ _).bind fun out s₂ h₂ => ?_
  have he₀ : LTm s.loops.specs d (mkAppN (.const c us) (args.toList.take (mI + 1))) :=
    (he'.mkAppN_inv hok₀).1
  have he₁ := he₀.grow hst₁.le
  obtain ⟨rfl, hs₂, -⟩ := unspecM_run hst₁.ok he₁.ok h₂
  refine outsideM_ans hs₂ fun s₃ hs₃ => .of_total (iotaRecAtC_spec C.total C.henv hs₃ he₁.ws fun _ => ⟨o, ?_⟩)
  have hcl := he₀.closed hs.loops (isOpen_mkAppN (hsplit ▸ hop)).1
  rw [ht, instantiateLift_eq_self hcl] at ho
  rw [unspec_grow hst₁.le he₀.ok]; exact ho

/-- The ι step at the redex at the front of a spine, in either phase. -/
theorem iotaAt_ans (C : Ctx lim eager env G r₀) {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (hc : env.find? c = some (.recInfo cv mI rP isK rules))
    (hus : us.length = cv.levelParams.length) {args : Array Expr} (hk : mI + 1 ≤ args.size)
    {z : Expr} {σ args' : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s)
    (hh : InLoop s (mkAppN (.const c us) args.toList))
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (hz : Inst lim eager env d s σ (mkAppN (.const c us) args.toList) args' z) {n m : Nat} {P : Prop}
    (hP : P → HasSpecs s) (hI : IotaAt lim eager env G P d n m z) (hn : n < mI + 1) (hm : mI + 1 ≤ m)
    (hleaf : LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    Ans (iotaAtI .verified (mkFEnv env) r₀ .loops d c us cv mI rP isK rules (mkAppN (.const c us) args.toList)
      args) s := by
  rw [iotaAtI.eq_def]
  refine (hasSpecsAtM_ans _ _).bind fun b s₁ h₁ => ?_
  obtain ⟨rfl, hb⟩ := hasSpecsAtM_loops h₁
  split
  · rename_i hbt
    exact iotaInLoop_ans C hc hus hk hs (hb.mp hbt) he hz hI hn hm hleaf
  · rename_i hbf
    have hnh : ¬ HasSpecs s := fun h => hbf (hb.mpr h)
    have hcl := he.closed hs.loops (hh.resolve_left hnh)
    have hzeq := hz.eq
    have hw := he.ws
    rw [instantiateLift_eq_self hcl, unspec_cold hnh] at hzeq
    rw [unspec_cold hnh, WScoped_mkAppN_iff] at hw
    refine .of_total (iotaRecC_spec C.total C.henv hs hc hus hk hw.2 rfl fun _ => ?_)
    refine (hI _ (args.toList.drop (mI + 1) ++ args') c us cv mI rP isK rules ?_ ?_ hc ?_ hn hm).resolve_right
      fun h => hnh (hP h.1)
    · rw [hzeq, ← mkAppN_append, ← mkAppN_append, ← List.append_assoc, List.take_append_drop]
    · rw [getAppFn_mkAppN]; rfl
    · rw [getAppArgs_mkAppN]; simp [getAppArgs]; omega

/-- **The argument loop answers.**  `hn`: no redex of `n` or fewer arguments is tried. -/
theorem whnfApp_ans (C : Ctx lim eager env G r₀) {opn : Bool} {args : Array Expr} {z : Expr} {n m : Nat} {P : Prop}
    (hI : IotaAt lim eager env G P d n m z)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    ∀ (k i : Nat) (v : Expr) {σ args' : List Expr} {s : CState}, args.size - i = k →
    CSOK (.verified lim) eager env s → (P → HasSpecs s) → InLoop s (mkAppN v (args.toList.drop i)) → SpecOK s.loops.specs v 0 →
    LTm s.loops.specs d (mkAppN v (args.toList.drop i)) →
    Inst lim eager env d s σ (mkAppN v (args.toList.drop i)) args' z →
    n ≤ v.getAppArgs.length → v.getAppArgs.length + (args.size - i) ≤ m →
    Ans (whnfAppI .verified (mkFEnv env) r₀ d .loops opn v args i) s := by
  intro k
  induction k with
  | zero =>
    intro i v σ args' s hk hs hspd hh hv he hz hn hm
    rw [whnfAppI.eq_def, dite_eq_right (by omega)]; exact .pure _ _
  | succ k ihk =>
    intro i v σ args' s hk hs hspd hh hv he hz hn hm
    have hlt : i < args.size := by omega
    have hdrop : args.toList.drop i = args[i] :: args.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp
    rw [whnfAppI.eq_def, dite_eq_left hlt]
    split
    · exact betaPeelI_ans _ _ _ rfl
    refine Ans.step (x := pure _) rfl ?_
    have hfa : SpecOK s.loops.specs (.app v args[i]) 0 := by
      have := SpecOK_mkAppN.mp he.ok
      exact ⟨hv.mono (Nat.zero_le _), this.2 _ (by rw [hdrop]; exact .head _)⟩
    have heq : mkAppN v (args.toList.drop i) = mkAppN (.app v args[i]) (args.toList.drop (i + 1)) := by
      rw [hdrop]; rfl
    have hal : (Expr.app v args[i]).getAppArgs.length = v.getAppArgs.length + 1 := by simp [getAppArgs]
    unfold Inst at hz
    rw [heq] at hh he hz
    -- one more argument
    have next : ∀ {s₁ : CState}, LStep (.verified lim) eager env s s₁ →
        Ans (whnfAppI .verified (mkFEnv env) r₀ d .loops opn (.app v args[i]) args (i + 1)) s₁ := by
      intro s₁ hst
      obtain ⟨σ₁, hz₁⟩ := Inst.grow hz hst hs hh he
      exact ihk (i + 1) _ (by omega) hst.ok (hst.hasSpecs ∘ hspd) (hh.imp hst.hasSpecs id) (hfa.grow hst.le) (he.grow hst.le) hz₁
        (by omega) (by omega)
    cases hf : (Expr.app v args[i]).getAppFn with
    | const c us =>
      dsimp only
      cases hc : (mkFEnv env).find? c with
      | none => exact next (.refl hs)
      | some ci =>
      cases ci with
      | recInfo cv mI rP isK rules =>
        dsimp only
        split
        rotate_left
        · exact next (.refl hs)
        rename_i hcond
        obtain ⟨hnum, hus⟩ := hcond
        have hc' : env.find? c = some (.recInfo cv mI rP isK rules) := by rwa [mkFEnv_find?] at hc
        refine Ans.step (x := pure _) rfl ?_
        have hAs : (getAppArgsArr (.app v args[i])).size = mI + 1 := by
          rw [getAppArgsArr_size, ← iotaNumArgs_eq_length]; exact hnum
        have hmI : v.getAppArgs.length = mI := by rw [getAppArgsArr_size] at hAs; omega
        have hfaeq := mkAppN_const_getApp hf
        generalize hA : getAppArgsArr (.app v args[i]) = A at *
        have hP : (pushRange A args (i + 1) args.size).toList = A.toList ++ args.toList.drop (i + 1) := by
          rw [pushRange_toList, List.take_of_length_le (by simp)]
        have hAl : A.toList.length = mI + 1 := by simpa using hAs
        have hwhole : mkAppN (.const c us) (pushRange A args (i + 1) args.size).toList =
            mkAppN (.app v args[i]) (args.toList.drop (i + 1)) := by
          rw [hP, mkAppN_append, ← hfaeq]
        have hpre : (pushRange A args (i + 1) args.size).toList.take (mI + 1) = A.toList.take (mI + 1) := by
          rw [hP, List.take_append_of_le_length (by omega)]
        have hfa' : Expr.app v args[i] =
            mkAppN (.const c us) ((pushRange A args (i + 1) args.size).toList.take (mI + 1)) := by
          rw [hpre, List.take_of_length_le (by omega)]; exact hfaeq
        have hdn : dropArgs (mI + 1 - rP) (.app v args[i]) = mkAppN (.const c us) (A.toList.take rP) := by
          conv => lhs; rw [hfaeq, ← hAs]
          exact dropArgs_mkAppN ..
        have hks : mI + 1 ≤ (pushRange A args (i + 1) args.size).size := by
          rw [← Array.length_toList, hP, List.length_append]; omega
        refine Ans.bind (secondRound_ans ?_) fun o₁ s₁ h₁ => ?_
        · rw [hdn, hfa']
          exact loopIota_ans C hc' hks hs (by rw [hwhole]; exact hh) (by rw [hwhole]; exact he)
            (fun hle => by rw [hP, List.take_append_of_le_length (by omega)])
            (by unfold Inst; rw [hwhole]; exact hz) hI (by omega) (by omega) H hleaf
        have hst₁ : LStep (.verified lim) eager env s s₁ := by
          rcases secondRound_run h₁ with ⟨-, rfl⟩ | h₁
          · exact .refl hs
          · rw [hdn, hfa'] at h₁
            exact (loopIota_run C.henv C.sound C.loops hc' hks hs (by rw [hwhole]; exact hh)
              (by rw [hwhole]; exact he) (fun hle => by rw [hP, List.take_append_of_le_length (by omega)]) h₁).1.1
        cases o₁ with
        | some _ => exact .pure _ _
        | none =>
        dsimp only
        have hh₁ := hh.imp hst₁.hasSpecs id
        have he₁ := he.grow hst₁.le
        have hfa₁ := hfa.grow hst₁.le
        have hhf : InLoop s₁ (.app v args[i]) := hh₁.imp id fun h => (isOpen_mkAppN h).1
        obtain ⟨σ₁, hz₁⟩ := Inst.grow hz hst₁ hs hh he
        obtain ⟨as, hz₂, -⟩ := hz₁.front he₁ hfa₁
        have hlf := (he₁.mkAppN_inv hfa₁).1
        rw [hfaeq] at hhf hz₂ hlf
        refine Ans.bind (by
          conv => arg 1; rw [hfaeq]
          exact iotaAt_ans C hc' hus (by omega) hst₁.ok hhf hlf hz₂ (hst₁.hasSpecs ∘ hspd) hI (by omega) (by omega) hleaf) fun o₂ s₂ h₂ => ?_
        have hst₂ : LStep (.verified lim) eager env s₁ s₂ := by
          rw [show Expr.app v args[i] = _ from hfaeq] at h₂
          exact (iotaAt_run C.henv C.sound C.loops hc' hus (by omega) hst₁.ok hhf hlf h₂).step
        cases o₂ with
        | some _ => exact .pure _ _
        | none => exact next (hst₁.trans hst₂)
      | _ => exact next (.refl hs)
    | _ => exact next (.refl hs)

/-- **Keeping the reduced major premise answers**, where its head normalisation does. -/
theorem keepMajor_ans {isK : Bool} {rules : List RecRule} {pos : Nat} {h e : Expr} {args : Array Expr} {s : CState}
    (hm : pos < args.size → isK = false → majorFirst env rules = true → Ans (r₀.whnfIn d (spineArg args pos)) s) :
    Ans (keepMajorI (mkFEnv env) r₀ d isK rules pos h args e) s := by
  rw [keepMajorI.eq_def]
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', headNormalisedFirst_eq, decide_eq_true_eq] at hc
    exact (hm hc.1.1.1.1 hc.1.1.2 hc.2).bind fun _ _ _ => .pure _ _
  · exact .pure _ _

/-- **A spine stuck but for ι answers.** -/
theorem whnfStuck_ans (C : Ctx lim eager env G r₀) {e z : Expr} {σ args' : List Expr} {s : CState} {n m : Nat} {P : Prop}
    (hP : P → HasSpecs s) (hI : IotaAt lim eager env G P d n m z) (hn : n = 0) (hm : e.getAppArgs.length ≤ m)
    (hL : HasSpecs s → Local G (.verified lim) eager env d z)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M)
    (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e args' z) :
    Ans (whnfStuckI .verified (mkFEnv env) r₀ d .loops e.getAppFn e) s := by
  rw [whnfStuckI.eq_def]
  cases hf : e.getAppFn with
  | const c us =>
    dsimp only
    cases hc : (mkFEnv env).find? c with
    | none => exact .pure _ _
    | some ci =>
    cases ci with
    | recInfo cv mI rP isK rules =>
      dsimp only
      split
      rotate_left
      · exact .pure _ _
      rename_i hcond
      obtain ⟨hus, hk⟩ := hcond
      have hc' : env.find? c = some (.recInfo cv mI rP isK rules) := by rwa [mkFEnv_find?] at hc
      refine Ans.step (x := pure _) rfl ?_
      have hsz : mI + 1 ≤ (getAppArgsArr e).size := by
        rw [getAppArgsArr_size, ← iotaNumArgs_eq_length]; exact hk
      have hsm : (getAppArgsArr e).size ≤ m := by rw [getAppArgsArr_size]; exact hm
      have heq := mkAppN_const_getApp hf
      generalize hA : getAppArgsArr e = A at *
      have hd : ∀ m, dropArgs (A.size - m) e = mkAppN (.const c us) (A.toList.take m) := fun m => by
        conv => lhs; rw [heq]
        exact dropArgs_mkAppN ..
      rw [hd, hd]
      unfold Inst at hz
      rw [heq] at hh he hz
      refine Ans.bind (secondRound_ans ?_) fun o₁ s₁ h₁ => ?_
      · exact loopIota_ans C hc' hsz hs hh he (fun _ => rfl) hz hI (by omega) (by omega) H hleaf
      have hst₁ : LStep (.verified lim) eager env s s₁ := by
        rcases secondRound_run h₁ with ⟨-, rfl⟩ | h₁
        · exact .refl hs
        · exact (loopIota_run C.henv C.sound C.loops hc' hsz hs hh he (fun _ => rfl) h₁).1.1
      cases o₁ with
      | some _ => exact .pure _ _
      | none =>
      dsimp only
      obtain ⟨σ₁, hz₁⟩ := Inst.grow hz hst₁ hs hh he
      refine Ans.bind (by
        conv => arg 1; rw [heq]
        exact iotaAt_ans C hc' hus hsz hst₁.ok (hh.imp hst₁.hasSpecs id) (he.grow hst₁.le) hz₁ (hst₁.hasSpecs ∘ hP) hI (by omega) (by omega)
          hleaf) fun o₂ s₂ h₂ => ?_
      cases o₂ with
      | some _ => exact .pure _ _
      | none =>
      dsimp only
      split
      rotate_left
      · exact .pure _ _
      rename_i hg
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨-, hop⟩, hsp⟩ := hg
      rw [mkFEnv_find_fun] at hsp
      have hspd : HasSpecs s₁ := (hh.imp hst₁.hasSpecs id).resolve_right fun h => by
        rw [← heq] at h; rw [hop] at h; exact nomatch h
      have hst₂ : LStep (.verified lim) eager env s₁ s₂ := by
        rw [show e = _ from heq] at h₂
        exact (iotaAt_run C.henv C.sound C.loops hc' hus hsz hst₁.ok (hh.imp hst₁.hasSpecs id) (he.grow hst₁.le) h₂).step
      have he₂ := (he.grow hst₁.le).grow hst₂.le
      obtain ⟨σ₂, hz₂⟩ := Inst.grow hz₁ hst₂ hst₁.ok (.inl hspd) (he.grow hst₁.le)
      refine (keepMajor_ans fun _ hk hfst => ?_).bind fun _ _ _ => .pure _ _
      subst hk
      obtain ⟨t, M, as, -, hzeq, hf₁, hl₁, hgd, him, hem⟩ := recMajor_inst hsz hst₂.ok he₂ hz₂
      obtain ⟨cv', hc'', -, hpi⟩ := (specialisable_facts hc' hsp).stored
      rw [hc'] at hc''
      cases hc''
      have hp := PrepAns.of_iota hf₁ hc' hl₁ hus hpi
        ((hI _ _ _ _ _ _ _ _ _ hzeq hf₁ hc' hl₁ (by omega) (by omega)).imp id (·.2))
      rw [hgd] at hp
      exact PrepAns.inn C hst₂.ok (hst₂.hasSpecs hspd) hem him hp hfst
        (hleaf (hst₂.ok.loops.lits (hst₂.hasSpecs hspd)) (not_leaf (by rw [hzeq, getAppFn_mkAppN]; exact hf₁) hc') _)
    | _ => exact .pure _ _
  | fvar i ty =>
    dsimp only
    simp only [CoreAt.inLoops, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases spd : HasSpecs s
    rotate_left
    · -- no recursor is specialised
      have hn : specNum? e.getAppFn = none := by
        cases hn : specNum? e.getAppFn with
        | none => rfl
        | some i =>
          obtain ⟨sr, hi, -⟩ := he.ok.spine hn
          rw [Classical.not_not.mp spd] at hi; exact nomatch hi
      have h₁ : specStepI .verified (mkFEnv env) r₀ d e s = .ok (none, s) := by rw [specStepI.eq_def, hn]; rfl
      have h₂ : specHeadM e s = .ok (none, s) := by unfold specHeadM; rw [hn]; rfl
      exact Ans.step h₁ (Ans.step h₂ (.pure _ _))
    refine (specStep_ans C hs he hz (hL spd) H hleaf).bind fun o s₁ h₁ => ?_
    have hst₁ := (specStep_run C.henv C.sound C.loops hs he h₁).1
    cases o with
    | some _ => exact .pure _ _
    | none =>
    dsimp only
    obtain ⟨p, s₂, h₂⟩ := specHeadM_ans e s₁
    obtain ⟨rfl, hsp⟩ := specHeadM_run h₂
    refine Ans.step h₂ ?_
    cases p with
    | none => exact .pure _ _
    | some p =>
    obtain ⟨j, sr⟩ := p
    obtain ⟨hn, hi, hmk⟩ := hsp j sr rfl
    refine (keepMajor_ans fun hpos hk hfst => ?_).bind fun _ _ _ => .pure _ _
    obtain ⟨σ₁, hz₁⟩ := Inst.grow hz hst₁ hs hh he
    have he₁ := he.grow hst₁.le
    have hw := he₁.ws
    have hu := unspec_spec_spine hn hi
    unfold Inst at hz₁
    rw [hu, ← getAppArgsArr_toList] at hw hz₁
    exact (specMajor_ans C hst₁.ok (hst₁.hasSpecs spd) hi hmk (by
      rw [getAppArgsArr_toList]; exact (he₁.ok.spine hn).elim fun _ h => h.2.2) hw hz₁
      ((hL spd).iotaAt 0 (sr.mI + 1)) (Nat.succ_pos _) (Nat.le_refl _) (fun _ => hL spd)
      (hleaf (hst₁.ok.loops.lits (hst₁.hasSpecs spd))) hpos).2 hk hfst
  | _ => exact .pure _ _

end ConLeche.Cached
