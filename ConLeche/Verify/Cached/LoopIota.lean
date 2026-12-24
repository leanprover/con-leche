module

public import ConLeche.Verify.OpenLe
public import ConLeche.Cached.ExprOpsC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.OpsC
import ConLeche.Verify.InstLevels
import ConLeche.Verify.IotaReduct

public section

/-!
# ι over loose bound variables

The ι step of the loops on a term with loose bound variables (`OpenLe.iota`), and the firing of a
stored rule that was normalised once (`OpenLe.fire`): the main lemma of the partial evaluation of
loops.  A redex whose major premise is known to be prepared to a constructor application reduces as
the normalised body of the rule at the parameters and the fields.
-/

namespace ConLeche

open Expr

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat} {nv : Option Nat} {A : Nat → Prop}

/-- **A stored rule's body as the ι step's memo holds it** (`ruleBodyAtM`):
the right-hand side's body under its `rP + nfields` λs at the levels
`us`, with its induction hypotheses' prefix `c.{us} #p₁ … #p_rP` folded
into the variable bound outside the prefix (`Expr.foldPrefixP`, task
#670). -/
@[expose] def RecRule.foldedBody (rl : RecRule) (c : Name) (lps : List Name)
    (us : List Level) (rP : Nat) : Expr :=
  Expr.foldPrefixP c us rP ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams lps us)
    rl.nfields

/-- Folding a prefix keeps the bound, but for the variable outside the prefix. -/
theorem foldPrefixP_bounded {r : Name} {us : List Level} {rP : Nat} : ∀ (e : Expr) (k n : Nat),
    k + rP < n → e.looseBVarsBounded n = true →
      (foldPrefixP r us rP e k).looseBVarsBounded n = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro k n hn h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · dsimp only
      split
      · rw [Expr.mkBvar_eq]; simpa [looseBVarsBounded] using hn
      · simp only [looseBVarsBounded, Bool.and_eq_true] at h
        rw [mkApp_eq]; simp [looseBVarsBounded, ihf k n hn h.1, iha k n hn h.2]
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro k n hn h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · simp only [looseBVarsBounded, Bool.and_eq_true] at h
      simp only [mkLam_eq, mkForallE_eq, looseBVarsBounded, ih₁ k n hn h.1,
        ih₂ (k + 1) (n + 1) (by omega) h.2, Bool.and_self]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro k n hn h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · simp only [looseBVarsBounded, Bool.and_eq_true] at h
      simp only [mkLetE_eq, looseBVarsBounded, ih₁ k n hn h.1.1, ih₂ k n hn h.1.2,
        ih₃ (k + 1) (n + 1) (by omega) h.2, Bool.and_self]
  | proj sn i b ih =>
    intro k n hn h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · simp only [looseBVarsBounded] at h
      simp only [mkProj_eq, looseBVarsBounded, ih k n hn h]
  | _ => intro k n _ h; rw [foldPrefixP.eq_def]; split <;> exact h

/-- Folding a prefix adds no free variable. -/
theorem foldPrefixP_hasFvar {r : Name} {us : List Level} {rP : Nat} : ∀ (e : Expr) (k : Nat),
    e.hasFvar = false → (foldPrefixP r us rP e k).hasFvar = false := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro k h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · dsimp only
      split
      · rw [Expr.mkBvar_eq]; rfl
      · simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        rw [mkApp_eq]; simp [Expr.hasFvar, ihf k h.1, iha k h.2]
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro k h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simp [mkLam_eq, mkForallE_eq, Expr.hasFvar, ih₁ k h.1, ih₂ (k + 1) h.2]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro k h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simp [mkLetE_eq, Expr.hasFvar, ih₁ k h.1.1, ih₂ k h.1.2, ih₃ (k + 1) h.2]
  | proj sn i b ih =>
    intro k h
    rw [foldPrefixP.eq_def]
    split
    · exact h
    · simp only [Expr.hasFvar] at h
      simp [mkProj_eq, Expr.hasFvar, ih k h]
  | _ => intro k h; rw [foldPrefixP.eq_def]; split <;> exact h

/-- What the environment says of a stored rule: its right-hand side is closed. -/
structure RuleClosed (rl : RecRule) : Prop where
  bd : rl.rhs.looseBVarsBounded 0 = true
  fv : rl.rhs.hasFvar = false

theorem RuleClosed.of_mem (henv : EnvWF env) {c : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hc : env.find? c = some (.recInfo cv mI rP isK rules)) {rl : RecRule}
    (h : rl ∈ rules) : RuleClosed rl := by
  have := (henv.consts _ (Env.find?_mem hc)).2.2.2.2.2 cv mI rP isK rules rfl rl h
  exact ⟨this.2.2.2.1, this.1⟩

theorem RuleClosed.folded_bounded {rl : RecRule} (h : RuleClosed rl) (c : Name) (lps : List Name)
    (us : List Level) (rP : Nat) :
    (rl.foldedBody c lps us rP).looseBVarsBounded (rl.nfields + rP + 1) = true := by
  refine foldPrefixP_bounded _ _ _ (by omega) ?_
  rw [looseBVarsBounded_instantiateLevelParams]
  exact looseBVarsBounded_le (Expr.looseBVarsBounded_lamBody (rP + rl.nfields) h.bd) (by omega)

theorem RuleClosed.folded_hasFvar {rl : RecRule} (h : RuleClosed rl) (c : Name) (lps : List Name)
    (us : List Level) (rP : Nat) : (rl.foldedBody c lps us rP).hasFvar = false := by
  refine foldPrefixP_hasFvar _ _ ?_
  rw [hasFvar_instantiateLevelParams]
  exact Expr.hasFvar_lamBody _ h.fv

/-- **The rule's body at a prefix and fields**, which may be open: the folded body
(`RecRule.foldedBody`), with the prefix node `c.{us} pre` for the induction hypotheses. -/
@[expose] def ruleAt (rl : RecRule) (c : Name) (lps : List Name) (us : List Level)
    (pre fields : List Expr) : Expr :=
  (rl.foldedBody c lps us pre.length).instantiateLift
    (fields.reverse ++ (pre.reverse ++ [mkAppN (.const c us) pre]))

/-- At closed values it is the ι step's reduct. -/
theorem ruleAt_closed {rl : RecRule} (hr : RuleClosed rl) (c : Name) (lps : List Name)
    (us : List Level) {pre fields : List Expr} (hp : ClosedVals pre) (hf : ClosedVals fields)
    (hn : fields.length = rl.nfields) :
    ruleAt rl c lps us pre fields = rl.iotaReduct lps us pre.length (pre ++ fields) := by
  have hpn : (mkAppN (.const c us) pre).looseBVarsBounded 0 = true := by
    rw [bounded_mkAppN_iff]; exact ⟨rfl, hp⟩
  have hv : ClosedVals (fields.reverse ++ (pre.reverse ++ [mkAppN (.const c us) pre])) := by
    intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hx
    rcases hx with hx | hx | rfl
    · exact hf x hx
    · exact hp x hx
    · exact hpn
  unfold ruleAt RecRule.iotaReduct RecRule.foldedBody
  rw [instantiateLift_eq_instantiateList hv, ← List.append_assoc, List.reverse_append]
  have hvs : ((fields.reverse ++ pre.reverse).drop rl.nfields).take pre.length = pre.reverse := by
    rw [List.drop_append_of_le_length (by simp [hn]), List.drop_of_length_le (by simp [hn]),
      List.nil_append, List.take_of_length_le (by simp)]
  have := Expr.instantiateList_foldPrefixP (r := c) (us := us) (rP := pre.length) (n := rl.nfields)
    (vs := fields.reverse ++ pre.reverse) (P := mkAppN (.const c us) pre) (by simp [hn])
    (by rw [hvs]; intro x hx; exact hp x (List.mem_reverse.mp hx))
    (by rw [hvs, List.reverse_reverse])
    ((rl.rhs.lamBody (pre.length + rl.nfields)).instantiateLevelParams lps us) 0
    (by rw [looseBVarsBounded_instantiateLevelParams]
        exact looseBVarsBounded_le (Expr.looseBVarsBounded_lamBody (pre.length + rl.nfields) hr.bd)
          (by omega))
  rw [Nat.zero_add] at this
  exact this

theorem ruleAt_WScoped {rl : RecRule} (hr : RuleClosed rl) (c : Name) (lps : List Name)
    (us : List Level) {pre fields : List Expr} (hp : ∀ a ∈ pre, WScoped d a)
    (hf : ∀ a ∈ fields, WScoped d a) : WScoped d (ruleAt rl c lps us pre fields) := by
  refine (WScoped_instantiateLift (fun v hv => ?_) _ 0).mpr
    (WScoped.of_not_hasFvar (hr.folded_hasFvar ..))
  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hv
  rcases hv with hv | hv | rfl
  · exact hf v hv
  · exact hp v hv
  · exact WScoped_mkAppN_iff.mpr ⟨by simp [WScoped], hp⟩

theorem ruleAt_bounded {rl : RecRule} (hr : RuleClosed rl) (c : Name) (lps : List Name)
    (us : List Level) {pre fields : List Expr} {k : Nat} (hn : fields.length = rl.nfields)
    (hp : ∀ a ∈ pre, a.looseBVarsBounded k = true)
    (hf : ∀ a ∈ fields, a.looseBVarsBounded k = true) :
    (ruleAt rl c lps us pre fields).looseBVarsBounded k = true := by
  have := looseBVarsBounded_instantiateLift_open (k := k)
    (vs := fields.reverse ++ (pre.reverse ++ [mkAppN (.const c us) pre])) (fun v hv => ?_)
    (rl.foldedBody c lps us pre.length) 0
    (looseBVarsBounded_le (hr.folded_bounded ..) (by simp [hn]; omega))
  · rwa [Nat.zero_add] at this
  · simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hv
    rcases hv with hv | hv | rfl
    · exact hf v hv
    · exact hp v hv
    · exact bounded_mkAppN_iff.mpr ⟨rfl, hp⟩

theorem ruleAt_instantiateLift {rl : RecRule} (hr : RuleClosed rl) (c : Name) (lps : List Name)
    (us : List Level) {pre fields : List Expr} (hn : fields.length = rl.nfields) {σ : List Expr}
    (hσ : ClosedVals σ) : (ruleAt rl c lps us pre fields).instantiateLift σ =
      ruleAt rl c lps us (pre.map (instantiateLift · σ)) (fields.map (instantiateLift · σ)) := by
  unfold ruleAt
  rw [instantiateLift_instantiateLift hσ, instantiateLift_append (looseBVarsBounded_le
    (hr.folded_bounded c lps us pre.length) (by simp [hn]; omega))]
  simp [instantiateLift_mkAppN, instantiateLift, List.map_reverse]

/-- **An ι step of an instance.**  `hprep`: the preparation of the instance's major premise answers
the instance of `m`. -/
theorem whnfCore_iota_inst (henv : EnvWF env) {e m : Expr} {c cj : Name} {us usj : List Level}
    {cv cvj : ConstantVal} {mI rP cnP cnF : Nat} {isK : Bool} {rules : List RecRule} {T : Name}
    {rl : RecRule} (hf : e.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hlen : e.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length) (hpi : (Expr.peelPis (mI + 1) cv.type).isSome = true)
    {σ : List Expr} (hσ : Closing mode eager env d nv σ)
    (hb : e.looseBVarsBounded σ.length = true) (hm : m.looseBVarsBounded σ.length = true)
    (hprep : prepareMajor mode (pureFns mode eager env) env d c isK rules
        ((e.getAppArgs.getD mI (.bvar 0)).instantiateLift σ) = .ok (m.instantiateLift σ))
    (hmf : m.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (hrl : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hml : m.getAppArgs.length = cnP + rl.nfields)
    (hno : iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true) :
    whnfCore mode eager env d (e.instantiateLift σ) = whnfCore mode eager env d
      ((ruleAt rl c cv.levelParams us (e.getAppArgs.take rP)
        (m.getAppArgs.drop cnP)).instantiateLift σ) := by
  have hmem := List.mem_of_find?_eq_some hrl
  have hr := RuleClosed.of_mem henv hc hmem
  have hrP : rP ≤ mI := (henv.rules _ (Env.find?_mem hc) cv mI rP isK rules rfl rl hmem).1
  have hpl : (e.getAppArgs.take rP).length = rP := by rw [List.length_take]; omega
  have hfl : (m.getAppArgs.drop cnP).length = rl.nfields := by rw [List.length_drop]; omega
  rw [← mkAppN_getApp e, bounded_mkAppN_iff] at hb
  rw [← mkAppN_getApp m, bounded_mkAppN_iff] at hm
  have hf' := getAppFn_instantiateLift hf σ 0
  have ha' := getAppArgs_instantiateLift hf σ 0
  have hmf' := getAppFn_instantiateLift hmf σ 0
  have hma' := getAppArgs_instantiateLift hmf σ 0
  have hgd : (e.instantiateLift σ).getAppArgs.getD mI (.bvar 0) =
      (e.getAppArgs.getD mI (.bvar 0)).instantiateLift σ := by
    have hlt : mI < e.getAppArgs.length := by omega
    rw [ha', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt]; rfl
  have hfire := iotaRec_fire (mode := mode) (r := pureFns mode eager env) (d := d) hf' hc
    (by rw [ha', List.length_map]; exact hlen) hus hpi (by rw [hgd]; exact hprep) hmf' hcj hrl
    (by rw [hma', List.length_map]; exact hml) hno
  rw [whnfCore_iota hf' hc (by rw [ha', List.length_map]; exact hlen) hfire,
    ruleAt_instantiateLift hr _ _ _ hfl hσ.closed, ruleAt_closed hr _ _ _ _ _ (by simpa using hfl),
    ha', hma', List.length_map, hpl, List.map_take, List.map_drop]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hσ.inst_closed (hb.2 a (List.mem_of_mem_take ha))
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hσ.inst_closed (hm.2 a (List.mem_of_mem_drop ha))

/-- **An ι step over loose bound variables.**  `hprep`: at every instance, the preparation of the
major premise answers the instance of `m`. -/
theorem OpenLe.iota (henv : EnvWF env) {e m : Expr} {c cj : Name} {us usj : List Level}
    {cv cvj : ConstantVal} {mI rP cnP cnF : Nat} {isK : Bool} {rules : List RecRule} {T : Name}
    {rl : RecRule} (hf : e.getAppFn = .const c us)
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hlen : e.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length) (hpi : (Expr.peelPis (mI + 1) cv.type).isSome = true)
    (hprep : ∀ d σ, Closing mode eager env d nv σ → WScoped d e →
      e.looseBVarsBounded σ.length = true →
      prepareMajor mode (pureFns mode eager env) env d c isK rules
        ((e.getAppArgs.getD mI (.bvar 0)).instantiateLift σ) = .ok (m.instantiateLift σ))
    (hmws : ∀ d, WScoped d e → WScoped d m)
    (hmbd : ∀ k, e.looseBVarsBounded k = true → m.looseBVarsBounded k = true)
    (hmf : m.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (hrl : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hml : m.getAppArgs.length = cnP + rl.nfields)
    (hno : iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true) :
    OpenLe mode eager env nv A e
      (ruleAt rl c cv.levelParams us (e.getAppArgs.take rP) (m.getAppArgs.drop cnP)) := by
  have hmem := List.mem_of_find?_eq_some hrl
  have hr := RuleClosed.of_mem henv hc hmem
  have hfl : (m.getAppArgs.drop cnP).length = rl.nfields := by rw [List.length_drop]; omega
  refine .of_core (fun d hw => ?_) (fun k hb => ?_) (fun d σ hσ hw hb => ?_)
  · exact ruleAt_WScoped hr _ _ _ (fun a ha => hw.getAppArgs a (List.mem_of_mem_take ha))
      (fun a ha => (hmws d hw).getAppArgs a (List.mem_of_mem_drop ha))
  · have hm := hmbd k hb
    rw [← mkAppN_getApp e, bounded_mkAppN_iff] at hb
    rw [← mkAppN_getApp m, bounded_mkAppN_iff] at hm
    exact ruleAt_bounded hr _ _ _ hfl (fun a ha => hb.2 a (List.mem_of_mem_take ha))
      (fun a ha => hm.2 a (List.mem_of_mem_drop ha))
  · exact whnfCore_iota_inst henv hf hc hlen hus hpi hσ hb (hmbd _ hb) (hprep d σ hσ hw hb) hmf hcj
      hrl hml hno

end ConLeche
