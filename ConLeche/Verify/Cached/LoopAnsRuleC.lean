module

public import ConLeche.Verify.Cached.LoopAnsC
import ConLeche.Verify.EnvBound
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops' ι and δ steps answer

A specialised recursor, and a hot definition, inside `whnf`'s loops: the making of a stored rule or
value, whose instance is a reduct of the redex, and the firing.
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- **The rule of a specialised recursor is normalised**, where the loops answer at all its body reduces as. -/
theorem normSpecRule_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s)
    (hi : s.loops.specs[i]? = some sr) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (hz : InstT lim eager env d (sr.natVar (mkFEnv env) rl) σ (rawRule s.loops.specs sr cv.levelParams rl) args z)
    (hex : ex ≤ args.length)
    (H : ∀ z', Meets (.verified lim) eager env d z z' → Good lim eager env r₀ d z') :
    Ans (normSpecRuleI (mkFEnv env) r₀ d i sr rl ex) s := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi
  obtain ⟨root, hroot, hreq⟩ := hw.root
  have HW : ∀ z', Meets (.verified lim) eager env d z z' → WAns lim eager env r₀ d z' :=
    fun z' h => H z' h z' (.refl _)
  rw [normSpecRuleI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  simp only [hroot]
  cases hp : sr.projs with
  | nil => exact specRuleRoot_ans C hs hh hi hp hc hrl hpre hz hex HW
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
    refine Ans.bind (specRuleRoot_ans C hs hh hroot (by simp) (cv := cv) (by exact hc) (by exact hrl)
      (by exact hpre) (args := []) (ex := 0) ⟨hz.closing, hbd, by simp [InstArgs], rfl⟩ (Nat.le_refl _)
      fun z' hz' => ?_) fun b s₁ h₁ => ?_
    · refine H _ (by rw [hzeq]; exact Meets.projChain hE hz' sr.projs args hne) z' ?_
      exact Scr.projChain z' sr.projs args hne
    · obtain ⟨hst, cv', rl', w, hc', hrl', rfl, hok, hle⟩ := specRuleRoot_run C.henv C.loops hs hh hroot
        (by simp) (by exact hrl) (by exact hpre) h₁
      simp only at hc' hrl' hok hle ⊢
      obtain rfl : rl' = rl := by rw [hrl] at hrl'; exact (Option.some.inj hrl').symm
      obtain rfl : cv' = cv := by rw [hc] at hc'; injection Option.some.inj hc' with h; exact h.symm
      have hlb : (closeLams (sr.k + rl'.nfields) w).lamBody (sr.k + rl'.nfields) = w := by
        have := lamBody_closeLams (sr.k + rl'.nfields) w 0
        have h0 : w.lamBody 0 = w := by cases w <;> rfl
        rwa [Nat.add_zero, h0] at this
      rw [hlb]
      obtain ⟨hok', hu'⟩ := projChain_unspec sr.projs hok
      have hraw : OpenMeets (.verified lim) eager env (sr.natVar (mkFEnv env) rl') AnyArgs
          (rawRule s₁.loops.specs sr cv'.levelParams rl')
          (unspec s₁.loops.specs (projChain sr.projs w)) := by
        rw [hu']
        exact .projs hE sr.projs (hle.weaken fun _ _ => Nat.zero_le _)
      have hw₁ := hst.ok.loops.specs i sr (hst.le i sr hi)
      have hpre₁ : ∀ a ∈ sr.pre.toList.map (unspec s₁.loops.specs), WScoped d a := by
        rw [unspec_map_grow hst.le hw.ok]; exact hpre
      have hrw := rawRule_WScoped C.henv hw₁ hc (List.mem_of_find?_eq_some hrl) hpre₁
      rw [← rawRule_grow hst.le hw] at hz
      obtain ⟨z₂, hi₂, hm₂⟩ := hz.meets hraw hrw trivial
      rw [← hp]
      exact normRule_ans (body := projChain sr.projs w) C hst.ok (hst.hot hh) (hst.le i sr hi) hc hrl
        ⟨hok', hraw.ws d hrw⟩ (hraw.weaken fun _ _ => trivial) hi₂ hex fun z' hz' => HW z' (hm₂.trans hz')

/-- **The rule of a specialised recursor that fires is found**, where the loops answer at all its body reduces as. -/
theorem specRule_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {z : Expr} {σ args : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s)
    (hi : s.loops.specs[i]? = some sr) {cv : ConstantVal}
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
  · exact normSpecRule_ans C hs hh hi hc hrl hpre hz hex H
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
    (hs : CSOK (.verified lim) eager env s) (hh : Hot s)
    (hi : s.loops.specs[i]? = some sr) (hargs : ∀ a ∈ args.toList, SpecOK s.loops.specs a 0)
    (hterm : WScoped d (sr.term (args.toList.map (unspec s.loops.specs))))
    (hz : InstT lim eager env d s.loops.natVar σ (sr.term (args.toList.map (unspec s.loops.specs))) args' z)
    {P : Prop} {n m : Nat} (hI : IotaAt lim eager env G P d n m z) (hn : n < sr.mI + 1) (hm : sr.mI + 1 ≤ m)
    (hP : sr.projs ≠ [] → Local G (.verified lim) eager env d z)
    (hleaf : ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) (hpos : sr.majorPos < args.size) :
    Ans (loopRuleI .verified (mkFEnv env) r₀ d sr (spineArg args sr.majorPos)) s ∧
      (sr.isK = false → majorFirst env sr.rules = true → Ans (r₀.whnfIn d (spineArg args sr.majorPos)) s) := by
  have hw := hs.loops.specs i sr hi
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
    have hm := PrepAns.of_iota h₂' hc h₃' hus hpi
      ((hI (e₀.instantiateLift σ) _ _ _ _ _ _ _ _ hzeq h₂' hc h₃' hn hm).imp id (·.2))
    rw [h₄'] at hm
    have hl := hleaf (not_leaf (by rw [hzeq, getAppFn_mkAppN]; exact h₂') hc) (mkAppN ((unspec s.loops.specs
      (spineArg args sr.majorPos)).instantiateLift σ) [])
    exact ⟨loopRule_ans C hs hh hem him hm hl, fun hk hf => PrepAns.inn C hs hh hem him (hk ▸ hm) hf hl⟩
  | cons p ps =>
    obtain ⟨qs, q, hq⟩ : ∃ qs q, sr.projs = qs ++ [q] :=
      ⟨_, _, (List.dropLast_concat_getLast (l := sr.projs) (by rw [hp]; simp)).symm⟩
    rw [hq, projChain_append] at hzeq
    obtain ⟨pe₀, c, hg, hm⟩ := (hP (by rw [hp]; simp)).proj q.1 q.2 (projChain qs (e₀.instantiateLift σ)) _ hzeq
    have := C.inner hg _ hm _ (Scr.projChain (e₀.instantiateLift σ) qs [] fun _ => rfl)
    exact this.maj hs hh hw hem him h₂' h₃' h₄'

/-- **The ι step of a specialised recursor answers.** -/
theorem specIota_ans (C : Ctx lim eager env G r₀) {i : Nat} {sr : SpecRec} {args : Array Expr} {z : Expr}
    {σ args' : List Expr} {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s)
    (hi : s.loops.specs[i]? = some sr) (hargs : ∀ a ∈ args.toList, SpecOK s.loops.specs a 0)
    (hterm : WScoped d (sr.term (args.toList.map (unspec s.loops.specs))))
    (hz : InstT lim eager env d s.loops.natVar σ (sr.term (args.toList.map (unspec s.loops.specs))) args' z)
    {P : Prop} {n m : Nat} (hI : IotaAt lim eager env G P d n m z) (hn : n < sr.mI + 1) (hm : sr.mI + 1 ≤ m)
    (hP : sr.projs ≠ [] → Local G (.verified lim) eager env d z)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : ¬ ToLeaf (.verified lim) eager env d z → ∀ M, ToLeaf (.verified lim) eager env d M →
      WAns lim eager env r₀ d M) :
    Ans (specIotaI .verified (mkFEnv env) r₀ d i args) s := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi
  have hfull := hs.loops.fulls i sr hi
  obtain ⟨cv, hc, hus, hpi⟩ := hw.stored
  rw [specIotaI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  simp only [hi]
  split
  rotate_left
  · exact .pure _ _
  rename_i hpos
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
  have hR := (specMajor_ans C hs hh hi hargs hterm hz hI hn hm hP hleaf hpos).1
  refine hR.bind fun v s₁ h₁ => ?_
  obtain ⟨hst₁, hv⟩ := loopRule_run C.henv C.sound C.loops hs hh hw hem h₁
  cases v with
  | none => exact .pure _ _
  | some x =>
  obtain ⟨rl, margs⟩ := x
  obtain ⟨major, hr, hmok, hP⟩ := hv rl margs rfl
  obtain ⟨cj, usj, cvj, cnF, T, -, hrl, -, -, -⟩ := ruleAtMajor_some hw hr
  have hctor : rl.ctor = cj := by simpa using List.find?_some hrl
  have hF := specRedex C.henv hs hh hi hpos hst₁ hr hmok hP hc
  obtain ⟨σ', args'', z', hz', hstr, hlen⟩ := hF.inst hz hterm
  refine (specRule_ans C hst₁.ok (hst₁.hot hh) (hst₁.le i sr hi) hc (by rw [hctor]; exact hrl)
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
    have hh : Hot s := fun h => by rw [h] at hi; exact nomatch hi
    have hu := unspec_spec_spine hn hi
    have hw := he.ws
    unfold Inst at hz
    rw [hu] at hw hz
    exact specIota_ans C hs hh hi (args := getAppArgsArr e) (by rw [getAppArgsArr_toList]; exact hargs)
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
  have hel : (args.extract rP args.size).toList = args.toList.drop rP := by
    rw [Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by simp)]
  have hextok : ∀ a ∈ (args.extract rP args.size).toList, a ∈ args.toList := fun a ha => by
    rw [hel] at ha; exact List.mem_of_mem_drop ha
  rw [loopIotaI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  dsimp only
  cases hix : s.loops.specIx[(mkAppN (.const c us) pn, 0)]? with
  | some i =>
    obtain ⟨sr, hi, hp, hh', hmI, hterm⟩ := loopIota_hit hs hc hpn hix
    unfold Inst at hz
    rw [← hterm] at hz
    exact specIota_ans C hs hh' hi (fun a ha => (hargs a (hextok a ha)).ok) (by rw [hterm]; exact he.ws) hz hI
      (by rw [hmI]; exact hn) (by rw [hmI]; exact hm) (fun h => absurd hp h) H
      (hleaf (hs.loops.lits hh'))
  | none =>
    dsimp only
    cases hhyp : s.loops.hyps[mkAppN (.const c us) (args.toList.take (mI + 1))]? with
    | none => exact .pure _ _
    | some cj =>
    dsimp only
    split
    · exact .pure _ _
    rename_i hg
    refine (getSpecM_ansIx hs.loops.ix).ans.bind fun p s₀ h₀ => ?_
    obtain ⟨i, ps⟩ := p
    refine (modifyLoops_ans _ _).bind fun _ s₁ h₁ => ?_
    obtain ⟨hst, hE, sr, hi, hp, hmI, hterm⟩ := loopIota_new hc hk hs he hhyp hg h₀
    obtain ⟨hstr, heq⟩ := markFiredM_run hst.ok h₁
    rw [← heq] at hi hterm
    replace hst := hst.trans hstr
    have hh₁ : Hot s₁ := fun h => by rw [h] at hi; exact nomatch hi
    obtain ⟨σ₁, hz₁⟩ := hz.grow hst hs hh he
    have hz₁ : InstT lim eager env d s₁.loops.natVar σ₁ (unspec s₁.loops.specs (mkAppN (.const c us) args.toList))
        args' z := hz₁
    rw [unspec_grow hst.le he.ok, ← hterm] at hz₁
    exact specIota_ans C hst.ok hh₁ hi (fun a ha => ((hargs a (hextok a ha)).grow hst.le).ok)
      (by rw [hterm]; exact he.ws) hz₁ hI (by rw [hmI]; exact hn) (by rw [hmI]; exact hm)
      (fun h => absurd hp h) H (hleaf hE)

/-! ## δ -/

/-- **The value of a hot definition is made**, where the loops answer at all its body reduces as. -/
theorem hotValue_ans (C : Ctx lim eager env G r₀) {n : Name} {us : List Level} {nargs : Nat}
    {cv : ConstantVal} {v₀ v z : Expr} {hint : ReducibilityHint} {σ args : List Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : Hot s) (hn : env.find? n = some (.defnInfo cv v₀ hint))
    (hv : v₀.instantiateLevelParams cv.levelParams us = v)
    (hz : InstT lim eager env d none σ (v.lamBody (lamCount v)) args z) (hex : nargs - lamCount v ≤ args.length)
    (H : ∀ z', Meets (.verified lim) eager env d z z' → WAns lim eager env r₀ d z') :
    Ans (hotValueI (mkFEnv env) r₀ d n us v nargs) s := by
  rw [hotValueI.eq_def]
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact .pure _ _
  obtain ⟨hcl, hws⟩ := constVal_closed C.henv hn us
  rw [hv] at hcl hws
  refine (modifyLoops_ans _ _).bind fun _ s₁ h₁ => ?_
  obtain rfl := run_modifyLoops.mp h₁
  have hbw := HasLams.lamBody_WScoped (d := d) (hasLams_lamCount v) (hws d)
  have hbl : ∀ S : Array SpecRec, LTm S d (v.lamBody (lamCount v)) := fun S => .of_WScoped hbw
  have hs₁ := hs.setLoops (hs.loops.insertHot (n := n) (us := us) (nargs := nargs) (b := v)
    ⟨cv, v₀, hint, v.lamBody (lamCount v), hn, by rw [hv]; exact (withLamBody_self v).symm, (hbl _).ok, by
      rw [hv, unspec_WScoped hbw]; exact OpenLe.meets (.refl _)⟩)
  have hz₁ : ∀ S : Array SpecRec, InstT lim eager env d none σ (unspec S (v.lamBody (lamCount v))) args z :=
    fun S => by rw [unspec_WScoped hbw]; exact hz
  refine (normBody_ans C hs₁ hh (hbl _) (hz₁ _) (H z (.refl _))).bind fun w s₂ h₂ => ?_
  have hr₁ := normBody_run C.loops hs₁ hh (hbl _) h₂
  obtain ⟨z₂, hi₂, hm₂⟩ := (hz₁ _).meets hr₁.le (hbl _).ws trivial
  refine (normUnderLams_with_ans _ _ _ rfl (normUnderLams₀_ans C _ _ w hr₁.step.ok (hr₁.step.hot hh)
    (hr₁.ltm (hbl _)) hi₂ hex fun z' hz' => H z' (hm₂.trans hz'))).bind fun _ _ _ => ?_
  exact (modifyLoops_ans _ _).bind fun _ _ _ => .pure _ _

/-- **δ inside `whnf`'s loop answers.** -/
theorem unfoldLoop_ans (C : Ctx lim eager env G r₀) {body : Bool} {e z : Expr} {σ args : List Expr}
    {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s) (he : LTm s.loops.specs d e)
    (hnat : body = false → isOpen e = false →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec s.loops.specs e) = .ok none)
    (hz : Inst lim eager env d s σ e args z)
    (H : ∀ z', Strict (.verified lim) eager env d z z' → Good lim eager env r₀ d z') :
    Ans (unfoldLoopI (mkFEnv env) r₀ d body e) s := by
  have hE := hs.loops.lits hh
  have plain : ∀ {s₁ : CState}, CSOK (.verified lim) eager env s₁ → Ans (unfoldDefinitionI (mkFEnv env) e) s₁ :=
    fun hs₁ => .of_triple (unfoldDefinitionC_spec hs₁.tables e)
  rw [unfoldLoopI.eq_def]
  cases hf : e.getAppFn with
  | const n us =>
    dsimp only
    split
    · exact .pure _ _
    rename_i hp
    simp only [Bool.not_eq_true] at hp
    refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
    split
    rotate_left
    · exact plain hs
    simp only [mkFEnv_find?]
    cases hn : env.find? n with
    | none => exact .pure _ _
    | some ci =>
    cases ci with
    | defnInfo cv v₀ hint =>
      dsimp only
      split
      rotate_left
      · exact .pure _ _
      rename_i hl
      have hcs := constValAtM_spec_of_find (nI := n) (n := n) (us := us) hs.tables hn
      refine (Ans.of_triple hcs).bind fun v s₁ h₁ => ?_
      obtain ⟨hf₁, rfl⟩ := run_spec hcs h₁
      have hst₁ : LStep (.verified lim) eager env s s₁ := .of_fill hs hf₁
      refine Ans.step (x := pure _) rfl ?_
      split
      rotate_left
      · exact plain hst₁.ok
      rename_i hk
      rw [getAppArgsArr_size] at hk
      refine Ans.bind ?_ fun _ _ _ => .pure _ _
      -- the unfolded term, and its β steps
      obtain ⟨hcl, hws⟩ := constVal_closed C.henv hn us
      generalize hv : v₀.instantiateLevelParams cv.levelParams us = v at *
      have hu := unspec_const he.ok hf
      have hud : unfoldDefinition env (unspec s.loops.specs e) =
          some (mkAppN v (e.getAppArgs.map (unspec s.loops.specs))) := by
        unfold unfoldDefinition
        simp only [hu.1, hn, hl, ↓reduceIte, hu.2, hv]
      have hδ : OpenStep (.verified lim) eager env s.loops.natVar AnyArgs _ _ :=
        OpenStep.delta C.henv hud (noLit C.henv hE hf hn he.ok hs.loops.outs he.ws hp hnat)
      have hstr := hδ.le d σ hz.closing he.ws hz.bd args hz.inst trivial
      have hbd := hδ.bd _ hz.bd
      have hwd := hδ.ws d he.ws
      rw [← hz.eq, instantiateLift_mkAppN, instantiateLift_eq_self hcl, ← mkAppN_append] at hstr
      rw [bounded_mkAppN_iff] at hbd
      rw [WScoped_mkAppN_iff] at hwd
      have has := (hz.closing.inst_args hwd.2 hbd.2).append hz.inst
      generalize hA : (e.getAppArgs.map (unspec s.loops.specs)).map (instantiateLift · σ) ++ args = A at hstr has
      have hAl : e.getAppArgs.length ≤ A.length := by rw [← hA]; simp
      have hβ := adms_betaN (cfg := .verified lim) (eager := eager) (env := env) (d := d) (k := lamCount v)
        (as := A) (t := v) (σ := []) (hasLams_lamCount v) (by omega) (by simp [ClosedVals])
        fun a ha => (has a ha).2
      rw [instantiateLift_eq_self hcl, List.append_nil] at hβ
      refine hotValue_ans C hst₁.ok (hst₁.hot hh) hn hv (σ := (A.take (lamCount v)).reverse)
        (args := A.drop (lamCount v)) ⟨⟨fun x hx => ?_, fun x hx => ?_, fun _ _ h => nomatch h⟩, ?_, ?_, rfl⟩ ?_
        fun z' hz' => H z' ((hstr.adms hβ).meets hz') z' (.refl _)
      · exact (has x (List.mem_of_mem_take (List.mem_reverse.mp hx))).2
      · exact (has x (List.mem_of_mem_take (List.mem_reverse.mp hx))).1
      · have := (hasLams_lamCount v).lamBody_bounded hcl
        rw [Nat.zero_add] at this
        rw [List.length_reverse, List.length_take, Nat.min_eq_left (by omega)]; exact this
      · exact fun a ha => has a (List.mem_of_mem_drop ha)
      · rw [getAppArgsArr_size, List.length_drop]; omega
    | _ => exact .pure _ _
  | _ => exact .pure _ _

end ConLeche.Cached
