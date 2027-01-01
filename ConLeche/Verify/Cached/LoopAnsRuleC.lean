module

public import ConLeche.Verify.Cached.LoopAnsC
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops' ι and δ steps answer

A specialised recursor and a marker inside `whnf`'s loops: the making of a stored rule, and the firing.  A
recursor's rule at its values is a reduct of the redex; a marker's is the term itself.
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- **The rule of a specialised recursor is normalised**, where the loops answer at all its body reduces as. -/
theorem normSpecRule_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (hz : InstT lim eager env d (sr.natVar (mkFEnv env) rl) σ (rawRule s.loops.specs sr cv.levelParams rl) args z)
    (hex : ex ≤ args.length)
    (H : ∀ z', Meets (.verified lim) eager env d z z' → Good lim eager env r₀ d z') :
    Ans (normSpecRuleI (mkFEnv env) r₀ d i sr rl ex) s := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi hm
  obtain ⟨root, hroot, hreq⟩ := hw.root
  have HW : ∀ z', Meets (.verified lim) eager env d z z' → WAns lim eager env r₀ d z' :=
    fun z' h => H z' h z' (.refl _)
  rw [normSpecRuleI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  simp only [hroot]
  cases hp : sr.projs with
  | nil => exact specRuleRoot_ans C hs hh hi hm hp hc hrl hpre hz hex HW
  | cons p ps =>
    refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
    split
    · exact .pure _ _
    subst hreq
    -- the rule of the recursor without the projections: a scrutinee
    have hraw₀ : rawRule s.loops.specs sr cv.levelParams rl = projChain sr.projs
        (rawRule s.loops.specs { sr with projs := [], root := sr.root } cv.levelParams rl) := rfl
    have hne : sr.projs = [] → args = [] := fun h => by rw [hp] at h; exact nomatch h
    have hbd := hz.bd
    rw [hraw₀, projChain_bounded] at hbd
    have hzeq := hz.eq
    rw [hraw₀, projChain_instantiateLift] at hzeq
    refine Ans.bind (specRuleRoot_ans C hs hh hroot (by exact hm) (by simp) (cv := cv) (by exact hc) (by exact hrl)
      (by exact hpre) (args := []) (ex := 0) ⟨hz.closing, hbd, by simp [InstArgs], rfl⟩ (Nat.le_refl _)
      fun z' hz' => ?_) fun b s₁ h₁ => ?_
    · refine H _ (by rw [hzeq]; exact Meets.projChain hE hz' sr.projs args hne) z' ?_
      exact Scr.projChain z' sr.projs args hne
    · obtain ⟨hst, cv', rl', w, hc', hrl', rfl, hok, hle⟩ := specRuleRoot_run C.henv C.loops hs hh hroot
        (by exact hm) (by simp) (by exact hrl) (by exact hpre) h₁
      simp only at hc' hrl' hok hle ⊢
      obtain rfl : rl' = rl := by rw [hrl] at hrl'; exact (Option.some.inj hrl').symm
      obtain rfl : cv' = cv := by rw [hc] at hc'; injection Option.some.inj hc' with h; exact h.symm
      have hlb : (closeLams (sr.k + rl'.nfields) w).lamBody (sr.k + rl'.nfields) = w := by
        have := lamBody_closeLams (sr.k + rl'.nfields) w 0
        have h0 : w.lamBody 0 = w := by cases w <;> rfl
        rwa [Nat.add_zero, h0] at this
      rw [hlb]
      obtain ⟨hok', hu'⟩ := projChain_unspec sr.projs hok
      have hraw : OpenLe (.verified lim) eager env (sr.natVar (mkFEnv env) rl') AnyArgs
          (rawRule s₁.loops.specs sr cv'.levelParams rl')
          (unspec s₁.loops.specs (projChain sr.projs w)) := by
        rw [hu']
        exact .projs hE sr.projs (hle.weaken fun _ _ => Nat.zero_le _)
      have hw₁ := hst.ok.loops.specs i sr (hst.le i sr hi) hm
      have hpre₁ : ∀ a ∈ sr.pre.toList.map (unspec s₁.loops.specs), WScoped d a := by
        rw [unspec_map_grow hst.le hw.ok]; exact hpre
      have hrw := rawRule_WScoped C.henv hw₁ hc (List.mem_of_find?_eq_some hrl) hpre₁
      rw [← rawRule_grow hst.le hw] at hz
      obtain ⟨z₂, hi₂, hm₂⟩ := hz.reach hraw hrw trivial
      rw [← hp]
      exact normRule_ans (body := projChain sr.projs w) C hst.ok (hst.hasSpecs hh) (hst.le i sr hi) hm hc hrl
        ⟨hok', hraw.ws d hrw⟩ (hraw.weaken fun _ _ => trivial) hi₂ hex fun z' hz' => HW z' (hm₂.meets.trans hz')

/-- **The rule of a specialised recursor that fires is found**, where the loops answer at all its body reduces as. -/
theorem specRule_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (hz : InstT lim eager env d (sr.natVar (mkFEnv env) rl) σ (rawRule s.loops.specs sr cv.levelParams rl) args z)
    (hex : ex ≤ args.length)
    (H : ∀ z', Meets (.verified lim) eager env d z z' → Good lim eager env r₀ d z') :
    Ans (specRuleI (mkFEnv env) r₀ d i sr rl ex) s := by
  rw [specRuleI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  dsimp only
  split
  · exact .pure _ _
  split
  · exact normSpecRule_ans C hs hh hi hm hc hrl hpre hz hex H
  · refine (specRuleBodyM_ans hs hc hrl).bind fun _ _ _ => ?_
    exact (modifyLoops_ans _ _).bind fun _ _ _ => .pure _ _

/-- The instance of a rule's body, at an instance of the redex. -/
theorem RawFire.inst {nv nv' : Option Nat} {k : Nat} {t raw z : Expr} {vals rest σ args : List Expr}
    (h : RawFire (.verified lim) eager env nv nv' k t raw vals rest)
    (hi : InstT lim eager env d nv σ t args z) (hw : WScoped d t) :
    ∃ σ' args' z', InstT lim eager env d nv' σ' raw args' z' ∧ Strict (.verified lim) eager env d z z' ∧
      rest.length ≤ args'.length := by
  have hargs := hi.closing.inst_args (h.ws d hw) (h.bd _ hi.bd)
  rw [List.map_append] at hargs
  refine ⟨(vals.map (instantiateLift · σ)).reverse, rest.map (instantiateLift · σ) ++ args, _,
    ⟨⟨fun x hx => ?_, fun x hx => ?_, fun j f hj hf => ?_⟩, ?_, ?_, rfl⟩, ?_, by simp⟩
  · exact (hargs x (List.mem_append_left _ (List.mem_reverse.mp hx))).2
  · exact (hargs x (List.mem_append_left _ (List.mem_reverse.mp hx))).1
  · rw [← List.map_reverse, List.getElem?_map] at hf
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact h.nat d σ hi.closing hw hi.bd j a hj ha
  · simpa [h.len] using h.rawBd
  · exact InstArgs.append (fun a ha => hargs a (List.mem_append_right _ ha)) hi.inst
  · have := h.step.le d σ hi.closing hw hi.bd args hi.inst trivial
    rw [← hi.eq, instantiateLift_mkAppN, instantiateLift_instantiateLift hi.closing.closed,
      ← mkAppN_append, instantiateLift_append (looseBVarsBounded_le h.rawBd (by simp [h.len]))] at this
    rw [← List.map_reverse]
    exact this

/-- The recursor's redex in a specialised recursor's application, and its major premise. -/
theorem SpecWF.redex {S : Array SpecRec} {sr : SpecRec} (hsr : SpecWF env S sr) {as : List Expr}
    (hpos : sr.majorPos < as.length) : ∃ e₀,
      sr.term as = mkAppN (projChain sr.projs e₀) (as.drop (sr.majorPos + 1)) ∧
      e₀.getAppFn = .const sr.recN sr.us ∧ e₀.getAppArgs.length = sr.mI + 1 ∧
      e₀.getAppArgs.getD sr.mI (.bvar 0) = as.getD sr.majorPos (.bvar 0) := by
  have hk : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  have hle := hsr.le
  let pre := (sr.pre.toList.map (unspec S)).map (instantiateLift · (as.take sr.k).reverse)
  have hprel : pre.length = sr.rP := by simp [pre, hsr.size]
  have hout : sr.out.instantiateLift (as.take sr.k).reverse =
      mkAppN (.const sr.recN sr.us) pre := by rw [hsr.out, instantiateLift_mkAppN]; rfl
  refine ⟨mkAppN (.const sr.recN sr.us) (pre ++ (as.drop sr.k).take (sr.majorPos + 1 - sr.k)), ?_, ?_, ?_, ?_⟩
  · rw [sr.term_eq, hout, ← mkAppN_append]
  · rw [getAppFn_mkAppN]; rfl
  · rw [getAppArgs_mkAppN]
    simp only [getAppArgs, List.nil_append, List.length_append, hprel, List.length_take, List.length_drop,
      SpecRec.majorPos] at *
    omega
  · rw [getAppArgs_mkAppN, show (Expr.const sr.recN sr.us).getAppArgs = [] from rfl, List.nil_append,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprel,
      List.getElem?_take, ite_eq_left (by unfold SpecRec.majorPos; omega), List.getElem?_drop]
    rfl

/-- **The major premise of a specialised recursor's application**: its rule is found, and it is
head-normalised, where that comes first. -/
theorem specMajor_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {args : Array Expr} {z : Expr}
    {σ args' : List Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hargs : ∀ a ∈ args.toList, SpecOK s.loops.specs a 0)
    (hterm : WScoped d (sr.term (args.toList.map (unspec s.loops.specs))))
    (hz : InstT lim eager env d s.loops.natVar σ (sr.term (args.toList.map (unspec s.loops.specs))) args' z)
    {P : Prop} {n m : Nat} (hI : IotaAt lim eager env G P d n m z) (hn : n < sr.mI + 1) (hmm : sr.mI + 1 ≤ m)
    (hP : sr.projs ≠ [] → Local G (.verified lim) eager env d z)
    (hleaf : ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) (hpos : sr.majorPos < args.size) :
    Ans (loopRuleI .verified (mkFEnv env) r₀ d sr (spineArg args sr.majorPos)) s ∧
      (sr.isK = false → majorFirst env sr.rules = true → Ans (r₀.whnfIn d (spineArg args sr.majorPos)) s) := by
  have hw := hs.loops.specs i sr hi hm
  have hfull := hs.loops.fulls i sr hi
  obtain ⟨cv, hc, hus, hpi⟩ := hw.stored
  have hposl : sr.majorPos < args.toList.length := by simpa using hpos
  have hmajq : spineArg args sr.majorPos = args.toList[sr.majorPos] := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos]; simp
  have hmaj : spineArg args sr.majorPos ∈ args.toList := by rw [hmajq]; exact List.getElem_mem _
  have hmem : unspec s.loops.specs (spineArg args sr.majorPos) ∈ args.toList.map (unspec s.loops.specs) :=
    List.mem_map.mpr ⟨_, hmaj, rfl⟩
  have hem : LTm s.loops.specs d (spineArg args sr.majorPos) :=
    ⟨hargs _ hmaj, SpecRec.term_WScoped hfull hterm _ hmem⟩
  have him : Inst lim eager env d s σ (spineArg args sr.majorPos) [] _ :=
    ⟨hz.closing, SpecRec.term_args_bounded hfull hz.bd _ hmem, by simp [InstArgs], rfl⟩
  obtain ⟨e₀, h₁, h₂, h₃, h₄⟩ := hw.redex (as := args.toList.map (unspec s.loops.specs)) (by simpa using hposl)
  have hgd : (args.toList.map (unspec s.loops.specs)).getD sr.majorPos (.bvar 0) =
      unspec s.loops.specs (spineArg args sr.majorPos) := by
    rw [hmajq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hposl]; rfl
  have h₂' := getAppFn_instantiateLift h₂ σ 0
  have h₃' : (e₀.instantiateLift σ).getAppArgs.length = sr.mI + 1 := by
    rw [getAppArgs_instantiateLift h₂, List.length_map]; exact h₃
  have h₄' : (e₀.instantiateLift σ).getAppArgs.getD sr.mI (.bvar 0) =
      (unspec s.loops.specs (spineArg args sr.majorPos)).instantiateLift σ := by
    rw [← hgd, ← h₄, getAppArgs_instantiateLift h₂, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl
  have hzeq := hz.eq
  rw [h₁, instantiateLift_mkAppN, projChain_instantiateLift, ← mkAppN_append] at hzeq
  cases hp : sr.projs with
  | nil =>
    rw [hp] at hzeq
    have hmp := PrepAns.of_iota h₂' hc h₃' hus hpi
      ((hI (e₀.instantiateLift σ) _ _ _ _ _ _ _ _ hzeq h₂' hc h₃' hn hmm).imp id (·.2))
    rw [h₄'] at hmp
    have hl := hleaf (not_leaf (by rw [hzeq, getAppFn_mkAppN]; exact h₂') hc) (mkAppN ((unspec s.loops.specs
      (spineArg args sr.majorPos)).instantiateLift σ) [])
    exact ⟨loopRule_ans C hs hh hem him hmp hl, fun hk hf => PrepAns.inn C hs hh hem him (hk ▸ hmp) hf hl⟩
  | cons p ps =>
    obtain ⟨qs, q, hq⟩ : ∃ qs q, sr.projs = qs ++ [q] :=
      ⟨_, _, (List.dropLast_concat_getLast (l := sr.projs) (by rw [hp]; simp)).symm⟩
    rw [hq, projChain_append] at hzeq
    obtain ⟨pe₀, c, hg, hmt⟩ := (hP (by rw [hp]; simp)).proj q.1 q.2 (projChain qs (e₀.instantiateLift σ)) _ hzeq
    have := C.inner hg _ hmt _ (Scr.projChain (e₀.instantiateLift σ) qs [] fun _ => rfl)
    exact this.maj hs hh hw hem him h₂' h₃' h₄'

/-- **The ι step of a specialised recursor answers.** -/
theorem specIota_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {args : Array Expr} {z : Expr}
    {σ args' : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hargs : ∀ a ∈ args.toList, SpecOK s.loops.specs a 0)
    (hterm : WScoped d (sr.term (args.toList.map (unspec s.loops.specs))))
    (hz : InstT lim eager env d s.loops.natVar σ (sr.term (args.toList.map (unspec s.loops.specs))) args' z)
    {P : Prop} {n m : Nat} (hI : IotaAt lim eager env G P d n m z) (hn : n < sr.mI + 1) (hmm : sr.mI + 1 ≤ m)
    (hP : sr.projs ≠ [] → Local G (.verified lim) eager env d z)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    Ans (specIotaI .verified (mkFEnv env) r₀ d i args) s := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi hm
  have hfull := hs.loops.fulls i sr hi
  obtain ⟨cv, hc, hus, hpi⟩ := hw.stored
  rw [specIotaI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  simp only [hi]
  split
  rotate_left
  · exact .pure _ _
  rename_i hpos
  replace hpos : sr.majorPos < args.size := by simpa [hm] using hpos
  have hposl : sr.majorPos < args.toList.length := by simpa using hpos
  have hmajq : spineArg args sr.majorPos = args.toList[sr.majorPos] := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos]; simp
  have hmaj : spineArg args sr.majorPos ∈ args.toList := by rw [hmajq]; exact List.getElem_mem _
  have hmem : unspec s.loops.specs (spineArg args sr.majorPos) ∈ args.toList.map (unspec s.loops.specs) :=
    List.mem_map.mpr ⟨_, hmaj, rfl⟩
  have hem : LTm s.loops.specs d (spineArg args sr.majorPos) :=
    ⟨hargs _ hmaj, SpecRec.term_WScoped hfull hterm _ hmem⟩
  have him : Inst lim eager env d s σ (spineArg args sr.majorPos) [] _ :=
    ⟨hz.closing, SpecRec.term_args_bounded hfull hz.bd _ hmem, by simp [InstArgs], rfl⟩
  have hR := (specMajor_ans C hs hh hi hm hargs hterm hz hI hn hmm hP hleaf hpos).1
  refine hR.bind fun v s₁ h₁ => ?_
  obtain ⟨hst₁, hv⟩ := loopRule_run C.henv C.sound C.loops hs hh hw hem h₁
  cases v with
  | none => exact .pure _ _
  | some x =>
  obtain ⟨rl, margs⟩ := x
  obtain ⟨major, hr, hmok, hP⟩ := hv rl margs rfl
  obtain ⟨cj, usj, cvj, cnF, T, -, hrl, -, -, -⟩ := ruleAtMajor_some hw hr
  have hctor : rl.ctor = cj := by simpa using List.find?_some hrl
  have hF := specRedex C.henv hs hh hi hm hpos hst₁ hr hmok hP hc
  obtain ⟨σ', args'', z', hz', hstr, hlen⟩ := hF.inst hz hterm
  refine (specRule_ans C hst₁.ok (hst₁.hasSpecs hh) (hst₁.le i sr hi) hm hc (by rw [hctor]; exact hrl)
    (by rw [unspec_map_grow hst₁.le hw.ok]; exact hw.pre_ws hterm) hz'
    (Nat.le_trans (by simp) hlen) fun z'' hz'' => H z'' (hstr.meets hz'')).bind fun _ _ _ => .pure _ _

/-- The ι step at a spine headed by a specialised recursor. -/
theorem specStep_ans (C : Ctx lim eager env G r₀) {e z : Expr} {σ args : List Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e args z) (hL : Local G (.verified lim) eager env d z)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    Ans (specStepI .verified (mkFEnv env) r₀ d e) s := by
  rw [specStepI.eq_def]
  cases hn : specNum? e.getAppFn with
  | none => exact .pure _ _
  | some i =>
    obtain ⟨sr, hi, -, hargs⟩ := he.ok.spine hn
    have hh : HasSpecs s := fun h => by rw [h] at hi; exact nomatch hi
    by_cases hm : sr.mark = none
    rotate_left
    · dsimp only; rw [getAppArgsArr] <;> exact ⟨_, _, specIota_mark hi hm⟩
    have hu := unspec_spec_spine hn hi
    have hw := he.ws
    unfold Inst at hz
    rw [hu] at hw hz
    exact specIota_ans C hs hh hi hm (args := getAppArgsArr e) (by rw [getAppArgsArr_toList]; exact hargs)
      (by rw [getAppArgsArr_toList]; exact hw) (by rw [getAppArgsArr_toList]; exact hz)
      (hL.iotaAt 0 (sr.mI + 1)) (Nat.succ_pos _) (Nat.le_refl _) (fun _ => hL) H
      (hleaf (hs.loops.lits hh))

/-- **The second round of a loop.** -/
theorem loopIota_ans (C : Ctx lim eager env G r₀) {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (hc : env.find? c = some (.recInfo cv mI rP isK rules))
    {args : Array Expr} (hk : mI + 1 ≤ args.size) {z : Expr} {σ args' : List Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : InLoop s (mkAppN (.const c us) args.toList))
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList)) {pn : List Expr}
    (hpn : rP ≤ mI → pn = args.toList.take rP)
    (hz : Inst lim eager env d s σ (mkAppN (.const c us) args.toList) args' z)
    {P : Prop} {n m : Nat} (hI : IotaAt lim eager env G P d n m z) (hn : n < mI + 1) (hm : mI + 1 ≤ m)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    Ans (loopIotaI .verified (mkFEnv env) r₀ d c us cv mI rP isK rules
      (mkAppN (.const c us) (args.toList.take (mI + 1))) (mkAppN (.const c us) pn) args) s := by
  have hargs := loopIota_args hs he
  rw [loopIotaI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  dsimp only
  cases hix : s.loops.specIx[(mkAppN (.const c us) pn, 0)]? with
  | some i =>
    obtain ⟨sr, hi, hmk, hp, hh', hmI, hterm⟩ := loopIota_hit hs hc hpn hix
    refine (markEntryM_ans _ _ _ _).bind fun rs s₁ h₁ => ?_
    rw [mkFEnv_find_fun] at h₁
    obtain ⟨hst, hrs, heq⟩ := markEntry_run (hs.loops.lits hh') hs (fun a ha => (hargs a ha).ok) h₁
    obtain ⟨σ₁, hz₁⟩ := hz.grow hst hs hh he
    unfold Inst at hz₁
    rw [unspec_grow hst.le he.ok, ← hterm, ← heq] at hz₁
    exact specIota_ans C hst.ok (hst.hasSpecs hh') (hst.le i sr hi) hmk hrs (by rw [heq, hterm]; exact he.ws) hz₁ hI
      (by rw [hmI]; exact hn) (by rw [hmI]; exact hm) (fun h => absurd hp h) H (hleaf (hs.loops.lits hh'))
  | none =>
    dsimp only
    cases s.loops.hyps[mkAppN (.const c us) (args.toList.take (mI + 1))]? with
    | none => exact .pure _ _
    | some cj =>
    dsimp only
    split
    · exact .pure _ _
    rename_i hg
    refine (getSpecM_ansIx hs.loops.ix).ans.bind fun p s₀ h₀ => ?_
    obtain ⟨i, ps⟩ := p
    refine (modifyLoops_ans _ _).bind fun _ s₂ h₂ => ?_
    obtain ⟨hst, hE, sr, hi, hmk, hp, hmI, hterm⟩ := loopIota_new hc hk hs he hg h₀
    obtain ⟨hstr, heq⟩ := markFiredM_run hst.ok h₂
    rw [← heq] at hi hterm
    replace hst := hst.trans hstr
    refine (markEntryM_ans _ _ _ _).bind fun rs s₁ h₁ => ?_
    rw [mkFEnv_find_fun] at h₁
    obtain ⟨hst₂, hrs, heq⟩ := markEntry_run hE hst.ok (fun a ha => ((hargs a ha).grow hst.le).ok) h₁
    have hh₁ : HasSpecs s₁ := fun h => by have := hst₂.le i sr hi; rw [h] at this; exact nomatch this
    rw [← heq] at hterm
    obtain ⟨hal, hterm⟩ := loopIota_params hterm
    obtain ⟨σ₁, hz₁⟩ := hz.grow (hst.trans hst₂) hs hh he
    unfold Inst at hz₁
    rw [unspec_grow (hst.trans hst₂).le he.ok, ← hterm] at hz₁
    exact specIota_ans C hst₂.ok hh₁ (hst₂.le i sr hi) hmk (hal hrs) (by rw [hterm]; exact he.ws) hz₁ hI
      (by rw [hmI]; exact hn) (by rw [hmI]; exact hm) (fun h => absurd hp h) H (hleaf hE)

/-! ## δ -/

/-- A body at values, as an instance of the body. -/
theorem InstT.body {nv : Option Nat} {k : Nat} {t z : Expr} {vals rest σ args : List Expr}
    (hi : InstT lim eager env d nv σ (mkAppN (t.instantiateLift vals.reverse) rest) args z) (hk : vals.length = k)
    (ht : t.looseBVarsBounded k = true) (hbd : ∀ v ∈ vals, v.looseBVarsBounded σ.length = true)
    (hw : WScoped d (mkAppN (t.instantiateLift vals.reverse) rest)) (hws : ∀ v ∈ vals, WScoped d v) :
    InstT lim eager env d none (vals.map (instantiateLift · σ)).reverse t
      (rest.map (instantiateLift · σ) ++ args) z := by
  have hv := hi.closing.inst_args hws hbd
  have hb := hi.bd
  rw [bounded_mkAppN_iff] at hb
  rw [WScoped_mkAppN_iff] at hw
  refine ⟨⟨fun x hx => (hv x (List.mem_reverse.mp hx)).2, fun x hx => (hv x (List.mem_reverse.mp hx)).1,
    fun _ _ h => nomatch h⟩, by simpa [hk] using ht, (hi.closing.inst_args hw.2 hb.2).append hi.inst, ?_⟩
  rw [hi.eq, instantiateLift_mkAppN, instantiateLift_instantiateLift hi.closing.closed, ← mkAppN_append,
    instantiateLift_append (looseBVarsBounded_le ht (by simp [hk])), List.map_reverse]

/-- **The rule of a marker is made**, where the loops answer at its term here and at all that is further on. -/
theorem markRule_ans (C : Ctx lim eager env G r₀) {i ex : Nat} {sr : SpecRec} {body z : Expr} {σ args : List Expr}
    {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hi : s.loops.specs[i]? = some sr)
    (hm : sr.mark = some body) (he : LTm s.loops.specs d body)
    (hz : InstT lim eager env d none σ (unspec s.loops.specs body) args z) (hex : ex ≤ args.length)
    (hA : ∀ {s₁ : CState}, CSOK (.verified lim) eager env s₁ → s₁.loops.specs = s.loops.specs →
      s₁.loops.natVar = none → Ans (r₀.whnfRule d body) s₁)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') :
    Ans (markRuleI (mkFEnv env) r₀ d i sr.k body ex) s := by
  rw [markRuleI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact .pure _ _
  refine normStore_ans C hs hh he (hs.loops.insertRule hi (fun h => by rw [hm] at h; exact nomatch h) fun b h => ?_)
    hz hex hA H
  rw [hm] at h; obtain rfl := Option.some.inj h
  exact ⟨_, rfl, he.ok, .refl _, not_markHead (hs.loops.marks i sr body hi hm).noSpec⟩

/-- **δ inside `whnf`'s loop answers**: a marker's term is normalised at the same instance (`hA`), without a marker
at its head. -/
theorem unfoldLoop_ans (C : Ctx lim eager env G r₀) {body : Bool} {e z : Expr} {σ args : List Expr}
    {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e args z)
    (hA : MarkHead s.loops.specs e → ∀ {s₁ σ b args}, CSOK (.verified lim) eager env s₁ → HasSpecs s₁ →
      LTm s₁.loops.specs d b → ¬ MarkHead s₁.loops.specs b → Inst lim eager env d s₁ σ b args z →
      Ans (r₀.whnfRule d b) s₁)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') :
    Ans (unfoldLoopI (mkFEnv env) r₀ d body e) s := by
  rw [unfoldLoopI.eq_def]
  cases hf : e.getAppFn with
  | const n us =>
    dsimp only
    split
    · exact .pure _ _
    · exact .of_triple (unfoldDefinitionC_spec_loop C.henv hs.tables e)
  | fvar j ty =>
    dsimp only
    cases hn : specNum? (.fvar j ty) with
    | none => exact .pure _ _
    | some i =>
    dsimp only
    have hn : specNum? e.getAppFn = some i := by rw [hf]; exact hn
    obtain ⟨sr, hi, hneed, hargs⟩ := he.ok.spine hn
    rw [unfoldMarkI.eq_def]
    refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
    simp only [hi]
    cases hm : sr.mark with
    | none => exact .pure _ _
    | some b =>
    dsimp only
    split
    rotate_left
    · exact .pure _ _
    have hw := hs.loops.marks i sr b hi hm
    have hk : sr.k ≤ e.getAppArgs.length := by rw [← hw.need]; exact hneed
    have hfull := hs.loops.fulls i sr hi
    have hsp : unspec s.loops.specs e = sr.term (e.getAppArgs.map (unspec s.loops.specs)) := unspec_spec_spine hn hi
    have hws := he.ws
    unfold Inst at hz
    rw [hsp] at hws hz
    have hv₁ := SpecRec.term_args_bounded hfull hz.bd
    have hv₂ := SpecRec.term_WScoped hfull hws
    rw [hw.term] at hws hz
    have hz₁ := hz.body (by simp [Nat.min_eq_left hk]) hw.bd (fun v hv => hv₁ v (List.mem_of_mem_take hv)) hws
      fun v hv => hv₂ v (List.mem_of_mem_take hv)
    have heb : LTm s.loops.specs d b := ⟨hw.ok, WScoped_of_instantiateLift _ _ (WScoped_mkAppN_iff.mp hws).1⟩
    refine (markRule_ans C hs hh hi hm heb hz₁ (by rw [getAppArgsArr_size]; simp) (fun hs₁ hsp hnv => ?_) H).bind
      fun _ _ _ => .pure _ _
    refine hA ⟨i, sr, hn, hi, by rw [hm]; exact fun h => nomatch h⟩ hs₁ (by unfold HasSpecs; rw [hsp]; exact hh)
      (by rw [hsp]; exact heb) (not_markHead hw.noSpec) (by unfold Inst; rw [hsp, hnv]; exact hz₁)
  | _ => exact .pure _ _

end ConLeche.Cached
