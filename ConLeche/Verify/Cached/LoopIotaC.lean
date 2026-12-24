module

public import ConLeche.Verify.Cached.LoopMajorC
import Std.WP.Triple.SpecLemmas
import ConLeche.Verify.Cached.DiscC4
import Std.WP.Tactic
import ConLeche.Verify.Deep
import ConLeche.Verify.LooseBVar
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.LoopVarsC
import ConLeche.Verify.Cached.GrindAttr
import ConLeche.Verify.InferLemmas

public section

/-!
# The ι step inside `whnf`'s loop
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat} {r₀ : CoreFnsC}

/-! ## The shared operations do not touch the loops -/

theorem ruleBodyAtM_loops {fe : FEnv} {cI jI c j : Name} {us : List Level} {s₀ : CState} :
    ⦃fun s => s = s₀⦄ ruleBodyAtM fe cI jI c j us ⦃fun _ s' => s'.loops = s₀.loops; ⊤⦄ := by
  sym only [conleche_grind] => vcgen [ruleBodyAtM, instLevelParamsM] <;> finish

theorem constValAtM_loops {fe : FEnv} {nI n : Name} {us : List Level} {s₀ : CState} :
    ⦃fun s => s = s₀⦄ constValAtM fe nI n us ⦃fun _ s' => s'.loops = s₀.loops; ⊤⦄ := by
  sym only [conleche_grind] => vcgen [constValAtM, instLevelParamsM] <;> finish

theorem unfoldDefinitionI_loops {fe : FEnv} {e : Expr} {s₀ : CState} :
    ⦃fun s => s = s₀⦄ unfoldDefinitionI fe e ⦃fun _ s' => s'.loops = s₀.loops; ⊤⦄ := by
  sym only [conleche_grind] => vcgen [unfoldDefinitionI, mkAppNM, constValAtM_loops] <;> finish

theorem LStep.of_loops {mode : CheckMode} {s s' : CState} (h : CSOK mode eager env s')
    (hl : s'.loops = s.loops) : LStep mode eager env s s' :=
  ⟨h, by rw [hl]; exact .refl _, fun _ => by rw [hl]⟩

/-! ## Boundedness, read off the unfolded term -/

theorem bounded_of_unspec (hF : OutsFull S) {e : Expr} (h : SpecOK S e 0) {k : Nat}
    (hb : (unspec S e).looseBVarsBounded k = true) : e.looseBVarsBounded k = true :=
  bounded_of_loose fun j hj => Decidable.byContradiction fun hle => by
    have := unspecL_hasLooseBVar hF (as := []) h (.inl hj)
    rw [Expr.hasLooseBVar_eq_false_of_bound _ _
      (Expr.looseBVarsBounded_iff.mp (looseBVarsBounded_le hb (by omega)))] at this
    exact nomatch this

theorem iotaRec_looseBVars (henv : EnvWF env) {e r : Expr}
    (h : iotaRec .verified (pureFns .verified eager env) env d e = .ok (some r))
    (hb : e.looseBVarsBounded 0 = true) : r.looseBVarsBounded 0 = true := by
  obtain ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP, cnF, T, rl, hfn, hfc, hlen, -, hprep,
    -, -, hrl, hml, -, rfl⟩ := iotaRec_inv h
  have ops := looseBVars_reduceOps (ι := Unit) henv
  refine ops.iota (i := ()) (d := d) hb hfn hfc (List.mem_of_find?_eq_some hrl) hlen hml fun x hx => ?_
  have ha := ops.args (i := ()) (d := d) hb
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x (List.mem_of_mem_take hx)
  · refine ops.args (i := ()) (d := d) (prepareMajor_looseBVars henv hprep ?_) x (List.mem_of_mem_drop hx)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact ha _ (List.getElem_mem _)

/-- A step of the pure ι rule at one depth. -/
theorem _root_.ConLeche.OpenLe.of_iotaRec (henv : EnvWF env) {nv : Option Nat} {A : Nat → Prop}
    {e r : Expr} (hb : e.looseBVarsBounded 0 = true) (hw : WScoped d e)
    (h : iotaRec .verified (pureFns .verified eager env) env d e = .ok (some r)) :
    OpenLe .verified eager env nv A e r := by
  obtain ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP, cnF, T, rl, hfn, hfc, hlen, -⟩ :=
    iotaRec_inv h
  have hd : ∀ d', WScoped d' e →
      iotaRec .verified (pureFns .verified eager env) env d' e = .ok (some r) := fun d' hw' => by
    rw [iotaRec_depth_inv henv hw'.to_wscopedB hw.to_wscopedB]; exact h
  exact .of_closed hb (iotaRec_looseBVars henv h hb)
    (fun d' hw' => iotaRec_WScoped henv (shiftClaims henv eager).toScoped (hd d' hw') hw')
    fun d' hw' args _ _ => WhnfLe.of_core_eq (whnfCore_iota hfn hfc hlen (hd d' hw')) args

/-! ## The ι step -/

theorem iotaValsAt_toList (pn : Expr) (args : Array Expr) (p : Nat) (margs : Array Expr) (q : Nat) :
    (iotaValsAt pn args p margs q).toList = pn :: (args.toList.take p ++ margs.toList.drop q) := by
  rw [iotaValsAt, pushRange_toList, pushRange_toList, List.drop_zero,
    show margs.toList.take margs.size = margs.toList from List.take_of_length_le (by simp)]
  simp

/-- **The rule's body at the values of a redex**, unfolded. -/
theorem iotaRed_unspec {l : LoopState} (hl : LoopOK .verified eager env l) (henv : EnvWF env)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) {rl : RecRule} (hrl : rl ∈ rules)
    {opn : Bool} {pre fields : List Expr} {vs : Array Expr}
    (hvs : vs.toList = mkAppN (.const c us) pre :: (pre ++ fields)) (hpre : pre.length = rP)
    (hok : ∀ a ∈ pre ++ fields, SpecOK l.specs a 0)
    (hcl : opn = false → ∀ a ∈ pre ++ fields, a.looseBVarsBounded 0 = true) :
    SpecOK l.specs (instRevRangeAt opn (rl.foldedBody c cv.levelParams us rP) vs 0 vs.size) 0 ∧
      unspec l.specs (instRevRangeAt opn (rl.foldedBody c cv.levelParams us rP) vs 0 vs.size) =
        ruleAt rl c cv.levelParams us (pre.map (unspec l.specs)) (fields.map (unspec l.specs)) := by
  have hr := RuleClosed.of_mem henv hc hrl
  have hbw : WScoped 0 (rl.foldedBody c cv.levelParams us rP) :=
    WScoped.of_not_hasFvar (hr.folded_hasFvar ..)
  have hpn : SpecOK l.specs (mkAppN (.const c us) pre) 0 :=
    SpecOK_mkAppN.mpr ⟨trivial, fun a ha => hok a (List.mem_append_left _ ha)⟩
  have hsz : vs.toList.take vs.size = vs.toList := List.take_of_length_le (by simp)
  have hvok : ∀ v ∈ vs.toList.reverse, SpecOK l.specs v 0 := by
    intro v hv
    rw [hvs] at hv
    rcases List.mem_cons.mp (List.mem_reverse.mp hv) with rfl | hv
    · exact hpn
    · exact hok v hv
  rw [instRevRangeAt_eq fun ho a ha => ?_, hsz]
  · refine ⟨SpecOK.instantiateLift hvok 0 (SpecOK_WScoped hbw 0), ?_⟩
    rw [unspec_instantiateLift hl.outs hvok 0 (SpecOK_WScoped hbw 0), unspec_WScoped hbw, hvs]
    unfold ruleAt
    rw [List.length_map, hpre, List.map_reverse, List.map_cons, unspec_mkAppN (by trivial), List.map_append,
      List.reverse_cons, List.reverse_append, List.append_assoc]
    rfl
  · rw [hsz, hvs] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact bounded_mkAppN_iff.mpr ⟨rfl, fun a ha => hcl ho a (List.mem_append_left _ ha)⟩
    · exact hcl ho a ha

theorem LTm.closed {l : LoopState} (hl : LoopOK .verified eager env l) {e : Expr}
    (h : LTm l.specs d e) (ho : isOpen e = false) : (unspec l.specs e).looseBVarsBounded 0 = true :=
  unspec_bounded hl.outs h.ok (isOpen_false.mp ho)

/-- **The ι step inside `whnf`'s loop**: the reduct for the redex, the arguments up to the major
premise. -/
theorem iotaInLoop_run (henv : EnvWF env) (ih : SSimC .verified eager env r₀)
    (il : LSim eager env r₀)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hus : us.length = cv.levelParams.length)
    {args : Array Expr} (hk : mI + 1 ≤ args.size) {o : Option Expr} {s s' : CState}
    (hs : CSOK .verified eager env s) (hh : Hot s)
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (h : iotaInLoopI .verified (mkFEnv env) r₀ d c us cv mI rP isK rules
      (mkAppN (.const c us) args.toList) args s = .ok (o, s')) :
    LStep .verified eager env s s' ∧ ∀ red, o = some red →
      LRes .verified eager env AnyArgs (mkAppN (.const c us) (args.toList.take (mI + 1))) red s s' := by
  have hsize : args.size = args.toList.length := by simp
  have hargs : ∀ a ∈ args.toList, LTm s.loops.specs d a := by
    have := he.args hs.loops.fulls
    rw [getAppArgs_mkAppN] at this; simpa [getAppArgs] using this
  -- the redex
  have he₀ : LTm s.loops.specs d (mkAppN (.const c us) (args.toList.take (mI + 1))) :=
    ⟨SpecOK_mkAppN.mpr ⟨trivial, fun a ha => (hargs a (List.mem_of_mem_take ha)).ok⟩, by
      rw [unspec_mkAppN (by trivial), WScoped_mkAppN_iff]
      refine ⟨by simp [unspec, unspecL, mkAppN, WScoped], fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hargs b (List.mem_of_mem_take hb)).ws⟩
  have hu₀ : unspec s.loops.specs (mkAppN (.const c us) (args.toList.take (mI + 1))) =
      mkAppN (.const c us) ((args.toList.take (mI + 1)).map (unspec s.loops.specs)) :=
    unspec_mkAppN (by trivial) _
  have hmaj : spineArg args mI ∈ args.toList := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
    exact Array.getElem_mem_toList _
  rw [iotaInLoopI.eq_def] at h
  split at h
  rotate_left
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, fun _ h => nomatch h⟩
  rename_i hpi
  obtain ⟨v, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨hst₁, hv⟩ := prepareInLoop_run henv ih il hs hh (hargs _ hmaj) h₁
  have none₁ : ∀ {o : Option Expr} {s' : CState}, (pure none : CheckCM (Option Expr)) s₁ = .ok (o, s') →
      LStep .verified eager env s s' ∧ ∀ red, o = some red →
        LRes .verified eager env AnyArgs (mkAppN (.const c us) (args.toList.take (mI + 1))) red s s' :=
    fun h => by obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨hst₁, fun _ h => nomatch h⟩
  cases v with
  | stuck => exact none₁ h
  | ctor major cj usj cvj cnP cnF T =>
  obtain ⟨⟨hmf, hcj⟩, hmok, hP⟩ := hv
  simp only at h
  cases hrl : rules.find? (fun r' => r'.ctor == cj) with
  | none => simp only [hrl] at h; exact none₁ h
  | some rl =>
  simp only [hrl] at h
  replace h := run_pure_bind.mp h
  split at h
  rotate_left
  · exact none₁ h
  rename_i hml
  rw [getAppArgsArr_size] at hml
  have hmem := List.mem_of_find?_eq_some hrl
  have hrP : rP ≤ mI + 1 := by have := (recRule_rhs_wf henv hc hmem).2.2; omega
  split at h
  · -- no certificate
    rename_i hno
    simp only [mkFEnv_find_fun] at hno
    replace h := run_pure_bind.mp h
    obtain ⟨body, s₂, h₂, h⟩ := run_bind.mp h
    replace h := run_pure_bind.mp h
    replace h := run_pure_bind.mp h
    obtain ⟨u, s₃, h₃, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨hs₂, rfl⟩ := run_spec (ruleBodyAtM_spec_of_find hst₁.ok hc hrl) h₂
    have hst₂ := hst₁.trans (.of_loops hs₂ (run_spec ruleBodyAtM_loops h₂))
    have hst := hst₂.trans (.of_hyps (markHypsM_run hs₂ h₃).1 (markHypsM_run hs₂ h₃).2)
    have hstm : LStep .verified eager env s₁ s₃ :=
      (LStep.of_loops hs₂ (run_spec ruleBodyAtM_loops h₂)).trans
        (.of_hyps (markHypsM_run hs₂ h₃).1 (markHypsM_run hs₂ h₃).2)
    refine ⟨hst, ?_⟩
    rintro red ⟨⟩
    have hprel : (args.toList.take rP).length = rP := by rw [List.length_take]; omega
    have hred := iotaRed_unspec (opn := isOpen (mkAppN (.const c us) args.toList)) hst.ok.loops henv hc hmem
      (us := us)
      (vs := iotaValsAt (dropArgs (args.size - rP) (mkAppN (.const c us) args.toList)) args rP
        (getAppArgsArr major) cnP)
      (pre := args.toList.take rP) (fields := major.getAppArgs.drop cnP)
      (by rw [iotaValsAt_toList, dropArgs_mkAppN, getAppArgsArr_toList]) hprel
      (fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact ((hargs a (List.mem_of_mem_take ha)).ok).grow hst.le
        · refine SpecOK.grow hstm.le ?_
          exact ((SpecOK.head hmok (by rw [hmf]; rfl)).2 a (List.mem_of_mem_drop ha)))
      (fun ho a ha => by
        have hcl := (bounded_mkAppN_iff.mp (isOpen_false.mp ho)).2
        rcases List.mem_append.mp ha with ha | ha
        · exact hcl a (List.mem_of_mem_take ha)
        · have hM := hP.bd 0 (unspec_bounded hs.loops.outs (hargs _ hmaj).ok (hcl _ hmaj))
          have := bounded_of_unspec hst₁.ok.loops.fulls hmok hM
          rw [← mkAppN_getApp major, bounded_mkAppN_iff] at this
          exact this.2 a (List.mem_of_mem_drop ha))
    refine ⟨hst, he₀.ok.grow hst.le, hred.1, ?_⟩
    rw [hred.2, unspec_grow hst.le he₀.ok, hu₀]
    have hum := unspec_const hmok hmf
    have hiota := OpenLe.iota (mode := .verified) (eager := eager) (nv := s.loops.natVar) (A := AnyArgs) henv
      (e := mkAppN (.const c us) ((args.toList.take (mI + 1)).map (unspec s.loops.specs)))
      (m := unspec s₁.loops.specs major) (by rw [getAppFn_mkAppN]; rfl) hc
      (by rw [getAppArgs_mkAppN]; simp [getAppArgs]; omega) hus hpi
      (fun d σ hσ hw hb => ?_) (fun d hw => ?_) (fun k hb => ?_) hum.1 hcj hrl
      (by rw [hum.2, List.length_map]; exact hml) hno
    · rw [getAppArgs_mkAppN, getAppArgs_const', List.nil_append, hum.2, ← List.map_take, List.take_take,
        Nat.min_eq_left hrP] at hiota
      rw [show (args.toList.take rP).map (unspec s₃.loops.specs) =
          (args.toList.take rP).map (unspec s.loops.specs) from
        unspec_map_grow hst.le fun a ha => (hargs a (List.mem_of_mem_take ha)).ok,
        show (major.getAppArgs.drop cnP).map (unspec s₃.loops.specs) =
          (major.getAppArgs.map (unspec s₁.loops.specs)).drop cnP by
          rw [← List.map_drop]
          exact unspec_map_grow hstm.le fun a ha =>
            (SpecOK.head hmok (by rw [hmf]; rfl)).2 a (List.mem_of_mem_drop ha)]
      exact hiota
    all_goals
      have hin : unspec s.loops.specs (spineArg args mI) ∈
          (args.toList.take (mI + 1)).map (unspec s.loops.specs) := by
        refine List.mem_map.mpr ⟨_, ?_, rfl⟩
        rw [← take_getD_of_lt (k := mI + 1) (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
        exact List.getElem_mem _
    · have hgd : (mkAppN (.const c us) ((args.toList.take (mI + 1)).map
          (unspec s.loops.specs))).getAppArgs.getD mI (.bvar 0) =
            unspec s.loops.specs (spineArg args mI) := by
        rw [getAppArgs_mkAppN, getAppArgs_const', List.nil_append, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
          ← take_getD_of_lt (k := mI + 1) (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
        rfl
      rw [hgd]
      exact hP.prep d σ hσ ((WScoped_mkAppN_iff.mp hw).2 _ hin) ((bounded_mkAppN_iff.mp hb).2 _ hin)
    · exact hP.ws d ((WScoped_mkAppN_iff.mp hw).2 _ hin)
    · exact hP.bd k ((bounded_mkAppN_iff.mp hb).2 _ hin)
  · split at h
    · exact none₁ h
    · -- the step of the term that the redex stands for
      rename_i ho
      have ho : isOpen (mkAppN (.const c us) args.toList) = false := by simpa using ho
      obtain ⟨out, s₂, h₂, h⟩ := run_bind.mp h
      rw [dropArgs_mkAppN] at h₂
      have he₁ := he₀.grow hst₁.le
      obtain ⟨rfl, hs₂, hout⟩ := unspecM_run hst₁.ok he₁.ok h₂
      obtain ⟨hst₃, -, hi, hw⟩ := outsideM_run (Q := fun o =>
          iotaRec .verified (pureFns .verified eager env) env d (unspec s₁.loops.specs
            (mkAppN (.const c us) (args.toList.take (mI + 1)))) = .ok o ∧ OptWS d o) hs₂
        (fun s₁ v s₂ hs hr => run_spec (iotaRecAtC_spec ih henv hs he₁.ws) hr) h
      have hst₂₃ := (LStep.of_out hs₂ hout).trans hst₃
      have hst := hst₁.trans hst₂₃
      refine ⟨hst, ?_⟩
      rintro red rfl
      have hw : WScoped d red := hw
      refine ⟨hst, he₀.ok.grow hst.le, SpecOK_WScoped hw 0, ?_⟩
      rw [unspec_WScoped hw, unspec_grow hst₂₃.le he₁.ok]
      refine .of_iotaRec henv ?_ he₁.ws hi
      refine unspec_bounded hst₁.ok.loops.outs he₁.ok ?_
      have := bounded_mkAppN_iff.mp (isOpen_false.mp ho)
      exact bounded_mkAppN_iff.mpr ⟨rfl, fun a ha => this.2 a (List.mem_of_mem_take ha)⟩

end ConLeche.Cached
