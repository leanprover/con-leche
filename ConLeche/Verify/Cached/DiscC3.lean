module

public import ConLeche.Verify.Cached.DiscC2
import ConLeche.Verify.Cached.LoopStateC
import ConLeche.Verify.IotaReduct

public section

/-!
# Cached body walks, part 3: the stuck-major rescue and iota

Simulation walks for the cached `majorToCtorI`/`pinArgsI`/`iotaRecI`
(`ConLeche/Cached/CoreC.lean`) against `majorToCtor`/`iotaRec`
(`ConLeche/Kernel/Core.lean`).

Every walk here is a `Std.WP` triple proved by `vcgen` and `grind`
(`ConLeche/Verify/Cached/Grind.lean`).  The pure side of a nested
dispatch is never unfolded into its `match` tree: grind splits such a
tree on every discriminant and compares the alternatives' lambdas (the
cached and the pure restatements share their matchers).  Each arm the
cached walk can reach is instead one equation whose hypotheses are the
cached match's own arm hypotheses (`iotaRec_rec`, `iotaRecK_ctor`,
`mtc_body`, …, registered with guarded patterns), and the pieces between
the arms are named functions (`iotaRecK`, `iotaCertGate`, `iotaCertP`,
`iotaRecFire`, `mtcBodyP`; the cached blocks `iotaCertI`, `mtcBodyI`), so
that no `fun` holding a `match` reaches grind.  The environment reads
are named (`ctorVal?`; the caches' `findRule`, `constTyOf`, `ruleBodyOf`
in `SimCEff.lean`), with one guarded equation each at the arm that reads
them.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool}

/-! ## The residual and constructor-head readers -/

section Vocabulary

variable {env : Env}

theorem wscoped_piResidual {d : Nat} {t : Expr} {ys : List Expr} (ht : Expr.WScoped d t)
    (hys : AllWS d ys) : OptWS d (piResidual t ys) := by
  cases h : piResidual t ys with
  | none => trivial
  | some r => exact piResidual_WScoped h ht hys
grind_pattern [conleche_grind] wscoped_piResidual => Expr.WScoped d t, piResidual t ys

/-! The classified major (`MajorView`): what a view claims of its term, and the
classification's readers. -/

/-- What a `MajorView` claims of its term: a `.ctor` view's term is headed by the
named constructor, stored with that record; a `.stuck` one's by no stored
constructor. -/
@[expose] def MajorView.OK (env : Env) : MajorView → Prop
  | .ctor e cj usj cvj nP nF induct =>
    e.getAppFn = .const cj usj ∧ env.find? cj = some (.ctorInfo cvj nP nF induct)
  | .stuck e => isCtorApp env e = false

@[conleche_grind =] theorem MajorView.OK_ctor (e : Expr) (cj : Name) (usj : List Level)
    (cvj : ConstantVal) (nP nF : Nat) (induct : Name) :
    (MajorView.ctor e cj usj cvj nP nF induct).OK env =
      (e.getAppFn = .const cj usj ∧ env.find? cj = some (.ctorInfo cvj nP nF induct)) := by rfl

@[conleche_grind =] theorem MajorView.OK_stuck (e : Expr) :
    (MajorView.stuck e).OK env = (isCtorApp env e = false) := by rfl

@[conleche_grind =] theorem MajorView.expr_ctor (e : Expr) (cj : Name) (usj : List Level)
    (cvj : ConstantVal) (nP nF : Nat) (induct : Name) :
    (MajorView.ctor e cj usj cvj nP nF induct).expr = e := rfl

@[conleche_grind =] theorem MajorView.expr_stuck (e : Expr) : (MajorView.stuck e).expr = e := rfl

@[conleche_grind =] theorem MajorView.isCtor_ctor (e : Expr) (cj : Name) (usj : List Level)
    (cvj : ConstantVal) (nP nF : Nat) (induct : Name) :
    (MajorView.ctor e cj usj cvj nP nF induct).isCtor = true := rfl

@[conleche_grind =] theorem MajorView.isCtor_stuck (e : Expr) :
    (MajorView.stuck e).isCtor = false := rfl

/-- A view's flag is the spec's constructor-application test of its term. -/
theorem MajorView.isCtor_of_OK {v : MajorView} (h : v.OK env) :
    v.isCtor = isCtorApp env v.expr := by
  cases v with
  | ctor e cj usj cvj nP nF induct =>
    obtain ⟨h1, h2⟩ := h
    simp only [MajorView.isCtor, MajorView.expr, isCtorApp, h1, h2]
  | stuck e => exact h.symm
grind_pattern [conleche_grind] MajorView.isCtor_of_OK => v.OK env, v.isCtor

@[conleche_grind =] theorem ctorViewC_expr (fe : FEnv) (e : Expr) : (ctorViewC fe e).expr = e := by
  unfold ctorViewC
  split
  · split <;> rfl
  · rfl

/-- The classification is the spec's constructor-application test, with what it found. -/
theorem ctorViewC_OK (e : Expr) : (ctorViewC (mkFEnv env) e).OK env := by
  unfold ctorViewC
  cases hfn : e.getAppFn with
  | const cj usj =>
    simp only [mkFEnv_find?]
    cases hf : env.find? cj with
    | none => show isCtorApp env e = false; simp [isCtorApp, hfn, hf]
    | some ci =>
      cases ci <;> first
        | exact ⟨hfn, hf⟩
        | (show isCtorApp env e = false; simp [isCtorApp, hfn, hf])
  | _ => show isCtorApp env e = false; simp [isCtorApp, hfn]
grind_pattern [conleche_grind] ctorViewC_OK => ctorViewC (mkFEnv env) e

end Vocabulary

/-! ## The array spine (task #573)

The cached ι step reads its redex as an argument array and builds its reduct from three ranges
(`getAppArgsArr`, `mkAppRange`); these are the specification's lists. -/

section ArraySpine

theorem iotaNumArgs_add (e : Expr) : ∀ n, iotaNumArgs e n = iotaNumArgs e 0 + n := by
  induction e with
  | app g a ihg _ =>
    intro n
    rw [iotaNumArgs, iotaNumArgs, ihg (n + 1), ihg 1]
    omega
  | _ => intro n; simp [iotaNumArgs]

/-- The spine length the arity pre-check computes is the argument list's. -/
theorem iotaNumArgs_eq_length (e : Expr) : iotaNumArgs e 0 = e.getAppArgs.length := by
  induction e with
  | app g a ihg _ =>
    rw [iotaNumArgs, iotaNumArgs_add g 1, ihg]; simp [Expr.getAppArgs]
  | _ => rfl

theorem getAppArgsArrGo_toList : ∀ (e : Expr) (acc : Array Expr),
    iotaNumArgs e 0 ≤ acc.size →
    (getAppArgsArrGo e (iotaNumArgs e 0) acc).toList
      = e.getAppArgs ++ acc.toList.drop (iotaNumArgs e 0) := by
  intro e
  induction e with
  | app g a ihg _ =>
    intro acc hle
    rw [iotaNumArgs, iotaNumArgs_add g 1] at hle ⊢
    rw [getAppArgsArrGo, ihg _ (by simp; omega)]
    simp only [Array.set!, Array.toList_setIfInBounds, Expr.getAppArgs, List.append_assoc,
      List.singleton_append]
    congr 1
    generalize iotaNumArgs g 0 = n at hle ⊢
    rw [List.drop_set]
    have hn : n < acc.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hn]
    simp
  | _ => intro acc _; simp [getAppArgsArrGo, iotaNumArgs, Expr.getAppArgs]

/-- The argument array is the argument list. -/
@[conleche_grind =] theorem getAppArgsArr_toList (e : Expr) :
    (getAppArgsArr e).toList = e.getAppArgs := by
  unfold getAppArgsArr
  rw [getAppArgsArrGo_toList e _ (by simp)]
  simp

@[conleche_grind =] theorem getAppArgsArr_size (e : Expr) :
    (getAppArgsArr e).size = e.getAppArgs.length := by
  rw [← Array.length_toList, getAppArgsArr_toList]

/-- A range application is the application of the range's list. -/
theorem mkAppRange_eq (f : Expr) (A : Array Expr) (i j : Nat) :
    mkAppRange f A i j = Expr.mkAppN f ((A.toList.take j).drop i) := by
  induction f, i using mkAppRange.induct A j with
  | case1 f i h ih =>
    rw [mkAppRange, dite_eq_left h, ih]
    have hi : i < (A.toList.take j).length := by simp; omega
    rw [show List.drop i (List.take j A.toList) = _ :: _ from List.drop_eq_getElem_cons hi]
    simp [Expr.mkAppN]
  | case2 f i h =>
    rw [mkAppRange, dite_eq_right h]
    have : (A.toList.take j).drop i = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [this]; rfl

/-- A range pushed is the range's list appended. -/
theorem pushRange_toList (acc A : Array Expr) (i j : Nat) :
    (pushRange acc A i j).toList = acc.toList ++ (A.toList.take j).drop i := by
  induction acc, i using pushRange.induct A j with
  | case1 acc i h ih =>
    rw [pushRange, dite_eq_left h, ih]
    have hi : i < (A.toList.take j).length := by simp; omega
    rw [show List.drop i (List.take j A.toList) = _ :: _ from List.drop_eq_getElem_cons hi]
    simp
  | case2 acc i h =>
    rw [pushRange, dite_eq_right h]
    have : (A.toList.take j).drop i = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [this, List.append_nil]

/-- **The ι reduct, from ranges**: the rule's peeled body with the redex's leading arguments
and the constructor's fields substituted. -/
@[conleche_grind =] theorem iotaReduct_eq (rl : RecRule) (lps : List Name) (us : List Level)
    (A M : Array Expr) (rP k i : Nat) :
    Expr.instantiateRev ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams lps us)
        (iotaVals A (min rP k) M i) =
      rl.iotaReduct lps us rP ((A.toList.take k).take rP ++ M.toList.drop i) := by
  rw [instantiateRev_spec, iotaVals, pushRange_toList, pushRange_toList, RecRule.iotaReduct,
    show M.toList.take M.size = M.toList from List.take_of_length_le (by simp)]
  simp [List.take_take]

/-- Dropping arguments off a spine never reaches its head. -/
theorem dropArgs_mkAppN_list (f : Expr) :
    ∀ (k : Nat) (l : List Expr), k ≤ l.length →
      Expr.dropArgs k (Expr.mkAppN f l) = Expr.mkAppN f (l.take (l.length - k)) := by
  intro k
  induction k with
  | zero =>
    intro l _
    rw [Nat.sub_zero, List.take_length]
    cases Expr.mkAppN f l <;> rfl
  | succ k ih =>
    intro l hk
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
      · subst h; simp at hk
      · exact ⟨l', a, by rw [h, List.concat_eq_append]⟩
    simp only [List.length_append, List.length_singleton] at hk ⊢
    rw [Expr.mkAppN_append_one', Expr.dropArgs, ih l' (by omega),
      show l'.length + 1 - (k + 1) = l'.length - k by omega,
      List.take_append_of_le_length (by omega)]

/-- **The redex's prefix node**, taken from its spine: the recursor applied to the
leading arguments. -/
@[conleche_grind =] theorem dropArgs_mkAppN (f : Expr) (A : Array Expr) (m : Nat) :
    Expr.dropArgs (A.size - m) (Expr.mkAppN f A.toList) = Expr.mkAppN f (A.toList.take m) := by
  rw [← Array.length_toList, dropArgs_mkAppN_list f _ _ (by omega)]
  congr 1
  by_cases h : m ≤ A.toList.length
  · rw [show A.toList.length - (A.toList.length - m) = m by omega]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- A closed spine has a closed head and closed arguments. -/
theorem looseBVarsBounded_mkAppN_inv {k : Nat} :
    ∀ {xs : List Expr} {f : Expr}, (Expr.mkAppN f xs).looseBVarsBounded k = true →
      f.looseBVarsBounded k = true ∧ ∀ x ∈ xs, x.looseBVarsBounded k = true := by
  intro xs
  induction xs with
  | nil => intro f h; exact ⟨h, by simp⟩
  | cons y ys ih =>
    intro f h
    obtain ⟨hfy, hys⟩ := ih (f := .app f y) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hfy
    refine ⟨hfy.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfy.2
    · exact hys x hx

/-- **The ι reduct, from the folded body** (task #670): the rule's body with its
hypotheses' prefix folded, the redex's closed prefix node substituted there, the
leading arguments and the constructor's fields at the rest. -/
theorem iotaReduct_folded_eq {rl : RecRule} {c : Name} {lps : List Name} {us : List Level}
    {A M : Array Expr} {rP i : Nat} (hb : rl.rhs.looseBVarsBounded 0 = true)
    (hkA : rP ≤ A.size) (hM : M.size = i + rl.nfields)
    (hcl : (Expr.mkAppN (.const c us) (A.toList.take rP)).looseBVarsBounded 0 = true) :
    Expr.instantiateRev (rl.foldedBody c lps us rP)
        (iotaValsAt (Expr.mkAppN (.const c us) (A.toList.take rP)) A rP M i) =
      rl.iotaReduct lps us rP (A.toList.take rP ++ M.toList.drop i) := by
  have hT : (A.toList.take rP).length = rP := by simp; omega
  have hD : (M.toList.drop i).length = rl.nfields := by simp; omega
  have hvs : ((A.toList.take rP ++ M.toList.drop i).reverse.drop rl.nfields).take rP
      = (A.toList.take rP).reverse := by
    rw [List.reverse_append, List.drop_append_of_le_length (by simp [hD]),
      List.drop_of_length_le (by simp [hD]), List.nil_append,
      List.take_of_length_le (by simp [hT])]
  rw [instantiateRev_spec, iotaValsAt, pushRange_toList, pushRange_toList, RecRule.iotaReduct,
    RecRule.foldedBody, show M.toList.take M.size = M.toList from List.take_of_length_le (by simp),
    List.drop_zero]
  have hL : ((Array.emptyWithCapacity (rP + 1 + (M.size - i))).push
        (Expr.mkAppN (.const c us) (A.toList.take rP))).toList ++
      A.toList.take rP ++ M.toList.drop i =
      [Expr.mkAppN (.const c us) (A.toList.take rP)] ++ (A.toList.take rP ++ M.toList.drop i) := by
    simp
  rw [hL, List.reverse_append, List.reverse_singleton]
  have := Expr.instantiateList_foldPrefixP (r := c) (us := us) (rP := rP) (n := rl.nfields)
    (vs := (A.toList.take rP ++ M.toList.drop i).reverse)
    (P := Expr.mkAppN (.const c us) (A.toList.take rP)) (by simp [hT, hD])
    (by rw [hvs]; intro x hx; exact (looseBVarsBounded_mkAppN_inv hcl).2 x (List.mem_reverse.mp hx))
    (by rw [hvs, List.reverse_reverse])
    ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams lps us) 0
    (by rw [looseBVarsBounded_instantiateLevelParams, Nat.zero_add,
          show rl.nfields + rP = 0 + (rP + rl.nfields) by omega]
        exact Expr.looseBVarsBounded_lamBody (rP + rl.nfields) hb)
  rw [Nat.zero_add] at this
  exact this
grind_pattern [conleche_grind] iotaReduct_folded_eq =>
  Expr.instantiateRev (rl.foldedBody c lps us rP)
    (iotaValsAt (Expr.mkAppN (.const c us) (A.toList.take rP)) A rP M i)

/-- The rule prefix of the redex's leading arguments. -/
theorem take_take_of_le {l : List Expr} {k rP : Nat} (hk : rP ≤ k) :
    (l.take k).take rP = l.take rP := by
  rw [List.take_take, Nat.min_eq_left hk]
grind_pattern [conleche_grind] take_take_of_le => (l.take k).take rP

/-- The redex's major, read off the array at its prefix. -/
@[conleche_grind =] theorem take_getD_of_lt {A : Array Expr} {i k : Nat} (h : i < k) :
    (A.toList.take k).getD i (.bvar 0) = spineArg A i := by
  simp [spineArg, List.getD_eq_getElem?_getD, h, Array.getD_eq_getD_getElem?, Expr.mkBvar_eq]

theorem AllWS.spineArg {d : Nat} {A : Array Expr} (h : AllWS d A.toList) (i : Nat) :
    Expr.WScoped d (spineArg A i) := by
  have := AllWS.getD h i
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList] at this
  show Expr.WScoped d (A.getD i (Expr.mkBvar 0))
  rw [Array.getD_eq_getD_getElem?, Expr.mkBvar_eq]
  exact this
grind_pattern [conleche_grind] AllWS.spineArg => AllWS d A.toList, spineArg A i

theorem length_take_of_le {A : Array Expr} {k : Nat} (h : k ≤ A.size) :
    (A.toList.take k).length = k := by
  simp; omega

theorem getAppArgs_const' (c : Name) (us : List Level) : (Expr.const c us).getAppArgs = [] := rfl

theorem getAppFn_const' (c : Name) (us : List Level) :
    (Expr.const c us).getAppFn = .const c us := rfl

end ArraySpine

/-! ## δ -/

section Delta

variable {env : Env}

theorem unfoldedBeta_of_none {e : Expr} (h : unfoldDefinition env e = none) : unfoldedBeta env e = none := by
  rw [unfoldedBeta, h]; rfl

theorem unfoldedBeta_of_some {e v : Expr} (h : unfoldDefinition env e = some v) :
    unfoldedBeta env e = some v.headBeta := by rw [unfoldedBeta, h]; rfl
grind_pattern [conleche_grind] unfoldedBeta_of_none => unfoldedBeta env e
grind_pattern [conleche_grind] unfoldedBeta_of_some => unfoldedBeta env e, unfoldDefinition env e, some v

theorem unfoldedBeta_some {e r : Expr} (h : unfoldedBeta env e = some r) :
    ∃ v, unfoldDefinition env e = some v ∧ v.headBeta = r := Option.map_eq_some_iff.mp h

/-- The unfolding of `e` (`e` itself where it does not unfold). -/
@[expose] def unfolded (env : Env) (e : Expr) : Expr := (unfoldDefinition env e).getD e

/-- `unfoldedBeta_some` without the quantifier, for `grind`. -/
theorem unfoldedBeta_unfolded {e r : Expr} (h : unfoldedBeta env e = some r) :
    unfoldDefinition env e = some (unfolded env e) ∧ r = (unfolded env e).headBeta := by
  obtain ⟨v, hv, rfl⟩ := unfoldedBeta_some h
  rw [unfolded, hv]; exact ⟨rfl, rfl⟩
grind_pattern [conleche_grind] unfoldedBeta_unfolded => unfoldedBeta env e, some r

theorem unfoldedBeta_none {e : Expr} (h : unfoldedBeta env e = none) : unfoldDefinition env e = none :=
  Option.map_eq_none_iff.mp h
grind_pattern [conleche_grind] unfoldedBeta_none => unfoldedBeta env e

/-- The answer is well scoped where the term is. -/
theorem unfoldedBeta_wscoped (henv : EnvWF env) {d : Nat} {e r : Expr} (h : unfoldedBeta env e = some r)
    (hw : Expr.WScoped d e) : Expr.WScoped d r := by
  obtain ⟨_, hu, rfl⟩ := unfoldedBeta_some h
  exact (unfoldDefinition_WScoped henv hu hw).headBeta

attribute [conleche_grind =] whnfBody_headBeta

/-- The twin of `Expr.headBeta` is it. -/
theorem headBetaC_eq (e : Expr) : headBetaC e = e.headBeta := by
  unfold headBetaC Expr.headBeta
  dsimp only
  rw [getAppArgsArr_size]
  split
  · rfl
  · rw [← getAppArgsArr_size, mkAppRange_eq, List.take_of_length_le (by simp), instantiateRevRange_spec,
      Array.toList_extract, getAppArgsArr_toList]
    simp

/-- What `unfoldDefinitionI` finds at the head of `e`: a stored definition whose value, at the
levels, is `v`, with `k` leading λs. -/
structure DeltaHead (env : Env) (e v : Expr) (k : Nat) : Prop where
  unfold : unfoldDefinition env e = some (Expr.mkAppN v e.getAppArgs)
  lams : v.leadingLams = k
  pre : ∀ k, isOpen (Expr.dropArgs (iotaNumArgs e 0 - k) e) = false →
    ∀ a ∈ e.getAppArgs.take k, a.looseBVarsBounded 0 = true

theorem DeltaHead.of_find {e : Expr} {n : Name} {us : List Level} {cv : ConstantVal} {val : Expr}
    {hint : ReducibilityHint} (hf : e.getAppFn = .const n us)
    (hn : env.find? n = some (.defnInfo cv val hint)) (hl : us.length = cv.levelParams.length) :
    DeltaHead env e (val.instantiateLevelParams cv.levelParams us) val.leadingLams := by
  have hd : ∀ k, Expr.dropArgs (iotaNumArgs e 0 - k) e = Expr.mkAppN (.const n us) (e.getAppArgs.take k) :=
    fun k => by
      have h := dropArgs_mkAppN (Expr.const n us) (getAppArgsArr e) k
      rwa [getAppArgsArr_size, getAppArgsArr_toList, ← hf, Expr.mkAppN_getApp, hf,
        ← iotaNumArgs_eq_length] at h
  refine ⟨by unfold unfoldDefinition; simp only [hf, hn, hl, ↓reduceIte],
    Expr.leadingLams_instantiateLevelParams _ _ _, fun k ho => ?_⟩
  rw [hd k] at ho
  exact (looseBVarsBounded_mkAppN_inv (isOpen_false.mp ho)).2
grind_pattern [conleche_grind] DeltaHead.of_find =>
  Expr.getAppFn e, some (ConstantInfo.defnInfo cv val hint), constValAt? env n us

/-- `headBeta` at a value with leading λs. -/
theorem headBeta_value {v : Expr} {as : List Expr} (h0 : min v.leadingLams as.length ≠ 0) :
    (Expr.mkAppN v as).headBeta =
      Expr.mkAppN ((v.lamBody (min v.leadingLams as.length)).instantiateList
          (as.take (min v.leadingLams as.length)).reverse)
        (as.drop (min v.leadingLams as.length)) := by
  obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = Expr.lam ty b := by
    cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd (Nat.zero_min _) h0
  unfold Expr.headBeta
  rw [Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
  exact ite_eq_right h0

section Arms
variable {e v : Expr} {k : Nat} (h : DeltaHead env e v k)
include h

/-- The arm without a β step at the value's leading λs. -/
theorem DeltaHead.noBeta (hk : min k (iotaNumArgs e 0) = 0) :
    unfoldedBeta env e = some (headRedexC false v (Expr.mkAppN v e.getAppArgs)) := by
  rw [unfoldedBeta_of_some h.unfold]
  congr 1
  rw [iotaNumArgs_eq_length, ← h.lams] at hk
  unfold headRedexC
  split
  · exact (headBetaC_eq _).symm
  · rename_i hv
    have hv : v.getAppFn = v ∧ v.getAppArgs = [] := by
      cases v <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hv _ _)
    unfold Expr.headBeta
    rw [Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN, hv.1, hv.2]
    exact ite_eq_left hk

/-- The arm with the β steps at `j = min k m` of the value's `k` leading λs, at `m` arguments: the body
under them, at the first `j` arguments, applied to the others. -/
theorem DeltaHead.beta (hk : ¬ min k (iotaNumArgs e 0) = 0) :
    unfoldedBeta env e = some (if iotaNumArgs e 0 = min k (iotaNumArgs e 0) then
        Expr.instantiateRevRange (v.lamBody (min k (iotaNumArgs e 0))) (getAppArgsArr e) 0
          (min k (iotaNumArgs e 0))
      else mkAppRange (Expr.instantiateRevRange (v.lamBody (min k (iotaNumArgs e 0)))
          (getAppArgsArr e) 0 (min k (iotaNumArgs e 0)))
        (getAppArgsArr e) (min k (iotaNumArgs e 0)) (iotaNumArgs e 0)) := by
  rw [iotaNumArgs_eq_length, ← h.lams] at hk ⊢
  rw [unfoldedBeta_of_some h.unfold, headBeta_value hk, instantiateRevRange_spec, Array.toList_extract,
    getAppArgsArr_toList]
  simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  congr 1
  split
  · rename_i he; rw [← he, List.drop_length]; rfl
  · rw [mkAppRange_eq, getAppArgsArr_toList, List.take_length]

/-- There the β steps substitute closed arguments, if the prefix is closed. -/
theorem DeltaHead.closed (hk : ¬ min k (iotaNumArgs e 0) = 0)
    (ho : isOpen (Expr.dropArgs (iotaNumArgs e 0 - min k (iotaNumArgs e 0)) e) = false) :
    HeadArgsClosed (Expr.mkAppN v e.getAppArgs) := by
  rw [← h.lams] at hk ho
  obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = Expr.lam ty b := by
    cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd (Nat.zero_min _) hk
  unfold HeadArgsClosed
  rw [Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
  intro a ha
  refine h.pre _ ho a ?_
  have ht : e.getAppArgs.take (min (Expr.lam ty b).leadingLams (iotaNumArgs e 0)) =
      e.getAppArgs.take (Expr.lam ty b).leadingLams :=
    List.take_eq_take_iff.mpr (by rw [iotaNumArgs_eq_length, Nat.min_assoc, Nat.min_self])
  rw [ht]
  simpa only [Expr.getAppFn, Expr.getAppArgs, List.nil_append] using ha

end Arms

grind_pattern [conleche_grind] DeltaHead.noBeta => DeltaHead env e v k, headRedexC false v (Expr.mkAppN v e.getAppArgs)
grind_pattern [conleche_grind] DeltaHead.beta =>
  DeltaHead env e v k, Expr.instantiateRevRange (v.lamBody (min k (iotaNumArgs e 0))) (getAppArgsArr e) 0
    (min k (iotaNumArgs e 0))

/-- **The cached twin computes the spec's `unfoldDefinition`, β-reduced at the head.** -/
theorem unfoldDefinitionC_spec {s₀ : CState} (hs : PureTablesOK env s₀) (e : Expr) :
    ⦃fun s => s = s₀⦄ unfoldDefinitionI (mkFEnv env) false e
    ⦃fun o s' => PureFill env s₀ s' ∧ o = unfoldedBeta env e; ⊥⦄ := by
  sym only [conleche_grind, unfoldDefinition, constValAt?, Option.isSome_some, Option.map_some, PureFill.refl,
      → PureFill.tables, → PureFill.trans] =>
    vcgen [unfoldDefinitionI, mkAppNM, constValAtM_spec (env := env), constBodyAtM_spec (env := env)] <;>
      finish

/-- What `unfoldDefinitionI` answers at a term that may have loose bound variables: the unfolding, β-reduced at
the head only where that substitutes closed arguments. -/
inductive UnfoldsOpen (env : Env) (e : Expr) : Option Expr → Prop
  | raw {o : Option Expr} (h : unfoldDefinition env e = o) : UnfoldsOpen env e o
  | beta {v r : Expr} (h : unfoldDefinition env e = some v) (hcl : HeadArgsClosed v) (hr : r = v.headBeta) :
      UnfoldsOpen env e (some r)

grind_pattern [conleche_grind] UnfoldsOpen.raw => UnfoldsOpen env e o

theorem DeltaHead.unfoldsOpen {e v r : Expr} {k : Nat} (h : DeltaHead env e v k)
    (hk : ¬ min k (iotaNumArgs e 0) = 0)
    (ho : isOpen (Expr.dropArgs (iotaNumArgs e 0 - min k (iotaNumArgs e 0)) e) = false)
    (hr : unfoldedBeta env e = some r) : UnfoldsOpen env e (some r) := by
  rw [unfoldedBeta_of_some h.unfold] at hr
  exact .beta h.unfold (h.closed hk ho) (Option.some.inj hr).symm
grind_pattern [conleche_grind] DeltaHead.unfoldsOpen => DeltaHead env e v k, UnfoldsOpen env e (some r)

theorem headRedexC_open (v r : Expr) : headRedexC true v r = r := by cases v <;> rfl

theorem unfoldDefinitionC_spec_open {s₀ : CState} (hs : PureTablesOK env s₀) (e : Expr) :
    ⦃fun s => s = s₀⦄ unfoldDefinitionI (mkFEnv env) true e
    ⦃fun o s' => PureFill env s₀ s' ∧ UnfoldsOpen env e o; ⊥⦄ := by
  sym only [conleche_grind, unfoldDefinition, constValAt?, Option.isSome_some, Option.map_some, PureFill.refl,
      headRedexC_open, → PureFill.tables, → PureFill.trans] =>
    vcgen [unfoldDefinitionI, mkAppNM, constValAtM_spec (env := env), constBodyAtM_spec (env := env)] <;>
      finish

/-- In a loop: `e` is flagged as it is. -/
theorem unfoldDefinitionC_spec_loop (henv : EnvWF env) {s₀ : CState} (hs : PureTablesOK env s₀) (e : Expr) :
    ⦃fun s => s = s₀⦄ unfoldDefinitionI (mkFEnv env) (isOpen e) e
    ⦃fun o s' => PureFill env s₀ s' ∧ UnfoldsOpen env e o; ⊥⦄ := by
  cases ho : isOpen e with
  | true => exact unfoldDefinitionC_spec_open hs e
  | false =>
    obtain ⟨o, s, h, hf, ho'⟩ := triple_bot_iff_run.mp (unfoldDefinitionC_spec hs e)
    refine triple_bot_iff_run.mpr ⟨o, s, h, hf, ?_⟩
    subst ho'
    cases hu : unfoldDefinition env e with
    | none => rw [unfoldedBeta_of_none hu]; exact .raw hu
    | some v =>
      rw [unfoldedBeta_of_some hu]
      exact .beta hu (.of_closed (unfoldDefinition_bounded henv hu (isOpen_false.mp ho))) rfl

end Delta

section Walks

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-! ### The stuck-major rescue's named pieces

The cached rescue's two blocks (`mtcKI`, `mtcEtaI`) and the
pure ones' continuations past the major's type (`mtcKCont`, `mtcEtaCont`) are the bodies' own code, named so that each block is one
triple.  A continuation's single one-level `match` reaches grind as is
(its discriminant is known in every arm); the four-deep dispatch of
`majorToCtor` reaches it only as one equation per arm (`mtc_body`, …). -/

/-- The leaf guard of a fabrication (the pure side's `fun` named). -/
@[expose] def leafGuardP (fab major : Expr) : Bool :=
  fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l)

@[conleche_grind =] theorem leafGuard_eq (fab major : Expr) :
    Expr.leafGuard fab major = leafGuardP fab major :=
  leafGuard_spec' rfl rfl

@[conleche_grind =] theorem wscopedBC_eq (d : Nat) (e : Expr) :
    Expr.wscopedBC d e = e.wscopedB d :=
  wscopedB_spec' rfl

theorem wscoped_of_wscopedB {d : Nat} {e : Expr} (h : e.wscopedB d = true) :
    Expr.WScoped d e :=
  WScoped.of_wscopedB h
grind_pattern [conleche_grind] wscoped_of_wscopedB => e.wscopedB d

/-- The proof-irrelevance certificate behind its mode gate. -/
@[expose] def proofIrrelGate (cfg : CoreConfig) (r : CoreFns) (depth : Nat) (a b : Expr) : CheckM Bool :=
  if cfg.mode.verifiedChecks then proofIrrel r depth a b else pure true

theorem proofIrrelGate_of (r : CoreFns) (depth : Nat) (a b : Expr) :
    proofIrrelGate (.verified lim) r depth a b = proofIrrel r depth a b := by
  simp [proofIrrelGate, CheckMode.verifiedChecks]

/-- The cached K rescue. -/
@[expose] def mtcKI (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (major : Expr)
    (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : Name) : CheckCM MajorView := do
  let tmaj₀ ← r₀.infer true depth major
  let tmaj ← r₀.whnf depth tmaj₀
  match Expr.getAppFn tmaj with
  | .const T' ust =>
    if (← pure (T' == T)) ∧ cvj.levelParams.length = ust.length then do
      let margs ← pure (Expr.getAppArgsC tmaj)
      if cnP ≤ margs.length then do
        let ctorI ← pure rl.ctor
        let h ← pure (Expr.const ctorI ust)
        let fab ← mkAppNM h (margs.take cnP)
        if ← pure (Expr.wscopedBC depth fab &&
            Expr.looseBVarsBounded 0 fab &&
            Expr.leafGuard fab major) then do
          let tfab ← r₀.infer true depth fab
          if ← r₀.defeq depth tmaj tfab then
            if ← certAtI mode (proofIrrelI r₀ depth fab major) then
              pure (ctorViewC fe fab)
            else pure (.stuck major)
          else pure (.stuck major)
        else pure (.stuck major)
      else pure (.stuck major)
    else pure (.stuck major)
  | _ => pure (.stuck major)

/-- The cached η rescue. -/
@[expose] def mtcEtaI (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (major : Expr) (T : Name)
    (cvT : ConstantVal) (tbl : ProjTable) : CheckCM MajorView := do
  let tmaj₀ ← r₀.infer true depth major
  let tmaj ← r₀.whnf depth tmaj₀
  match Expr.getAppFn tmaj with
  | .const T' ust => do
    let margs ← pure (Expr.getAppArgsC tmaj)
    if (← pure (T' == T)) ∧ margs.length = tbl.numParams ∧
        ust.length = cvT.levelParams.length then do
      let TI ← pure T
      let projs ← projNodesI TI major (List.range tbl.numFields)
      let ctorI ← pure tbl.ctor
      let h ← pure (Expr.const ctorI ust)
      let fab ← mkAppNM h (margs ++ projs)
      if ← pure (Expr.wscopedBC depth fab &&
          Expr.looseBVarsBounded 0 fab &&
          Expr.leafGuard fab major) then
        pure (ctorViewC fe fab)
      else pure (.stuck major)
    else pure (.stuck major)
  | _ => pure (.stuck major)

/-- The cached rescue past its syntactic gates. -/
@[expose] def mtcBodyI (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (major : Expr)
    (isK : Bool) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : Name) (cvT : ConstantVal) (caps : IndCaps) :
    CheckCM MajorView :=
  if isK = true then mtcKI mode fe r₀ depth major rl cvj cnP T
  else match etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps with
  | some tbl => mtcEtaI fe r₀ depth major T cvT tbl
  | none => pure (.stuck major)

/-- `majorToCtorI` with its blocks named. -/
theorem majorToCtorI_eq (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (recName : Name) (isK : Bool)
    (rules : List RecRule) (major : Expr) :
    majorToCtorI mode fe r₀ depth recName isK rules major =
    (do
      let v ← pure (ctorViewC fe major)
      if v.isCtor then pure v else
      match rules with
      | [rl] =>
        match fe.find? rl.ctor with
        | some (.ctorInfo cvj cnP _cnF T) =>
          match fe.find? T with
          | some (.indInfo cvT caps) => mtcBodyI mode fe r₀ depth major isK rl cvj cnP T cvT caps
          | _ => pure (.stuck major)
        | _ => pure (.stuck major)
      | _ => pure (.stuck major)) := by
  rw [majorToCtorI.eq_def]; rfl

section PureMtc

variable {r : CoreFns} {d : Nat}

/-- The pure K rescue past the major's type. -/
@[expose] def mtcKCont (cfg : CoreConfig) (r : CoreFns) (depth : Nat) (major : Expr)
    (rl : RecRule) (cvj : ConstantVal) (cnP : Nat) (T : Name) (tmaj : Expr) : CheckM Expr :=
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ cvj.levelParams.length = ust.length then
      if cnP ≤ tmaj.getAppArgs.length then
        if (Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)).wscopedB depth &&
            (Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)).looseBVarsBounded 0 &&
            leafGuardP (Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)) major then
          r.inferIO depth (Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)) >>=
            fun tfab => r.defeq depth tmaj tfab >>= fun rd =>
            if rd then
              proofIrrelGate cfg r depth
                  (Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)) major >>=
                fun ok =>
                if ok then pure (Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP))
                else pure major
            else pure major
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- The pure η rescue past the major's type. -/
@[expose] def mtcEtaCont (depth : Nat) (major : Expr) (T : Name)
    (cvT : ConstantVal) (tbl : ProjTable) (tmaj : Expr) : CheckM Expr :=
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ tmaj.getAppArgs.length = tbl.numParams ∧
        ust.length = cvT.levelParams.length then
      if (Expr.mkAppN (.const tbl.ctor ust)
            (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)).wscopedB depth &&
          (Expr.mkAppN (.const tbl.ctor ust)
            (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)).looseBVarsBounded 0 &&
          leafGuardP (Expr.mkAppN (.const tbl.ctor ust)
            (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)) major then
        pure (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T tmaj.getAppArgs major tbl.numFields))
      else pure major
    else pure major
  | _ => pure major

/-- The pure rescue past its syntactic gates. -/
@[expose] def mtcBodyP (cfg : CoreConfig) (r : CoreFns) (env : Env) (depth : Nat)
    (major : Expr) (isK : Bool) (rl : RecRule) (cvj : ConstantVal) (cnP : Nat) (T : Name)
    (cvT : ConstantVal) (caps : IndCaps) : CheckM Expr :=
  if isK = true then
    r.inferIO depth major >>= fun tm => r.whnf depth tm >>=
      mtcKCont cfg r depth major rl cvj cnP T
  else match etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
  | some tbl =>
    r.inferIO depth major >>= fun tm => r.whnf depth tm >>=
      mtcEtaCont depth major T cvT tbl
  | none => pure major

/-- `majorToCtor` with its blocks named. -/
theorem majorToCtor_eq (recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    majorToCtor cfg r env d recName isK rules major =
    (if isCtorApp env major then pure major else
    match rules with
    | [rl] =>
      match env.find? rl.ctor with
      | some (.ctorInfo cvj cnP _cnF T) =>
        match env.find? T with
        | some (.indInfo cvT caps) => mtcBodyP cfg r env d major isK rl cvj cnP T cvT caps
        | _ => pure major
      | _ => pure major
    | _ => pure major) := rfl

/-! The pure rescue's arms, one equation each. -/

theorem mtc_isCtor {recName : Name} {isK : Bool} {rules : List RecRule} {major : Expr}
    (h : isCtorApp env major = true) :
    majorToCtor cfg r env d recName isK rules major = pure major := by
  rw [majorToCtor_eq]; simp only [h, ↓reduceIte]
grind_pattern [conleche_grind] mtc_isCtor => majorToCtor cfg r env d recName isK rules major where
  guard isCtorApp env major = true

theorem mtc_body {recName : Name} {isK : Bool} {rules : List RecRule} {major : Expr} {rl : RecRule}
    {cvj : ConstantVal} {cnP cnF : Nat} {T : Name} {cvT : ConstantVal}
    {caps : IndCaps} (h0 : isCtorApp env major = false) (h1 : rules = [rl])
    (h2 : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (h4 : env.find? T = some (.indInfo cvT caps)) :
    majorToCtor cfg r env d recName isK rules major =
      mtcBodyP cfg r env d major isK rl cvj cnP T cvT caps := by
  rw [majorToCtor_eq]; subst h1; simp only [h0, h2, h4, Bool.false_eq_true, ↓reduceIte]
grind_pattern [conleche_grind] mtc_body =>
    majorToCtor cfg r env d recName isK rules major, [rl], ConstantInfo.ctorInfo cvj cnP cnF T,
      ConstantInfo.indInfo cvT caps where
  guard isCtorApp env major = false
  guard rules = [rl]
  guard env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T)
  guard env.find? T = some (.indInfo cvT caps)

theorem mtc_notSingle {recName : Name} {isK : Bool} {rules : List RecRule} {major : Expr}
    (h0 : isCtorApp env major = false) (h1 : ∀ rl, rules = [rl] → False) :
    majorToCtor cfg r env d recName isK rules major = pure major := by
  rw [majorToCtor_eq]; simp only [h0, Bool.false_eq_true, ↓reduceIte]

theorem mtc_notCtor {recName : Name} {isK : Bool} {rules : List RecRule} {major : Expr} {rl : RecRule}
    (h0 : isCtorApp env major = false) (h1 : rules = [rl])
    (h2 : ∀ cvj cnP cnF T, env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) → False) :
    majorToCtor cfg r env d recName isK rules major = pure major := by
  rw [majorToCtor_eq]; subst h1; simp only [h0, Bool.false_eq_true, ↓reduceIte]
grind_pattern [conleche_grind] mtc_notCtor => majorToCtor cfg r env d recName isK rules major, [rl] where
  guard rules = [rl]

theorem mtc_notInd {recName : Name} {isK : Bool} {rules : List RecRule} {major : Expr} {rl : RecRule}
    {cvj : ConstantVal} {cnP cnF : Nat} {T : Name}
    (h0 : isCtorApp env major = false) (h1 : rules = [rl])
    (h2 : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (h4 : ∀ cvT caps, env.find? T = some (.indInfo cvT caps) → False) :
    majorToCtor cfg r env d recName isK rules major = pure major := by
  rw [majorToCtor_eq]; subst h1; simp only [h0, h2, Bool.false_eq_true, ↓reduceIte]
grind_pattern [conleche_grind] mtc_notInd =>
    majorToCtor cfg r env d recName isK rules major, [rl], ConstantInfo.ctorInfo cvj cnP cnF T where
  guard rules = [rl]
  guard env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T)

end PureMtc

/-! ### The rescue's walks -/

theorem mtcKC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat}
    {major : Expr} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat} {T : Name} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d major)
    (hst : isCtorApp env major = false)
    (hG : Tot → Answers (G.inferIO d major >>= fun tm =>
      G.whnf d tm >>= mtcKCont (.verified lim) G d major rl cvj cnP T)) :
    ⦃fun s => s = s₀⦄ mtcKI .verified (mkFEnv env) r₀ d major rl cvj cnP T
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      (G.inferIO d major >>= fun tm => G.whnf d tm >>=
        mtcKCont (.verified lim) G d major rl cvj cnP T) = .ok v.expr ∧
      v.OK env ∧ Expr.WScoped d v.expr; FailsOnly Tot⦄ := by
  sym only [conleche_grind, mtcKCont, proofIrrelGate_of, CheckMode.verifiedChecks] =>
    vcgen [mtcKI, certAtI, mkAppNM, ih.inferIO, ih.whnf,
      ih.defeq, proofIrrelC_spec ih] <;> finish

/-- The walk to a family's sort simulates its pure original. -/
theorem formerSortLoopC_spec (ih : SSimC Tot cfg eager env G r₀) :
    ∀ {n d : Nat} {e : Expr} {s₀ : CState}, CSOK cfg eager env s₀ → Expr.WScoped d e →
      (Tot → Answers (formerSortLoop G.whnf d n e)) →
      ⦃fun s => s = s₀⦄ formerSortLoopI r₀ d n e
      ⦃fun v s' => CSOK cfg eager env s' ∧
        formerSortLoop G.whnf d n e = .ok v; FailsOnly Tot⦄ := by
  intro n
  induction n with
  | zero =>
    intro d e s₀ hs hw _
    sym only [conleche_grind, formerSortLoop] =>
      vcgen [formerSortLoopI.eq_def, ih.whnf] <;> finish
  | succ n ihn =>
    intro d e s₀ hs hw _
    sym only [conleche_grind, formerSortLoop] =>
      vcgen [formerSortLoopI.eq_def, ih.whnf, inst1M_eq, ihn] <;> finish

/-- A family's sort at a use simulates its pure original; the former is closed. -/
theorem formerNeverZeroC_spec (ih : SSimC Tot cfg eager env G r₀) {cvT : ConstantVal}
    {caps : IndCaps}
    {us : List Level} {s₀ : CState} (hcl : cvT.type.hasFvar = false)
    (hs : CSOK cfg eager env s₀)
    (hG : Tot → Answers (formerNeverZeroAt G.whnf cvT caps us)) :
    ⦃fun s => s = s₀⦄ formerNeverZeroI r₀ cvT caps us
    ⦃fun v s' => CSOK cfg eager env s' ∧
      formerNeverZeroAt G.whnf cvT caps us = .ok v; FailsOnly Tot⦄ := by
  have hw : Expr.WScoped 0 (cvT.type.instantiateLevelParams cvT.levelParams us) :=
    Expr.WScoped.of_not_hasFvar (by rw [hasFvar_instantiateLevelParams]; exact hcl)
  sym only [conleche_grind, formerNeverZeroAt] =>
    vcgen [formerNeverZeroI.eq_def, instLevelParamsM_eq, formerSortLoopC_spec ih] <;> finish

theorem EnvWF.indTy_closed (henv : EnvWF env) {T : Name} {cvT : ConstantVal} {caps : IndCaps}
    (h : env.find? T = some (.indInfo cvT caps)) : cvT.type.hasFvar = false :=
  (henv.consts _ (Env.find?_mem h)).1

theorem mtcEtaC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {major : Expr} {T : Name}
    {cvT : ConstantVal} {tbl : ProjTable} {s₀ : CState}
    (hs : CSOK cfg eager env s₀)
    (hw : Expr.WScoped d major) (hst : isCtorApp env major = false)
    (hG : Tot → Answers (G.inferIO d major >>= fun tm =>
      G.whnf d tm >>= mtcEtaCont d major T cvT tbl)) :
    ⦃fun s => s = s₀⦄ mtcEtaI (mkFEnv env) r₀ d major T cvT tbl
    ⦃fun v s' => CSOK cfg eager env s' ∧
      (G.inferIO d major >>= fun tm => G.whnf d tm >>=
        mtcEtaCont d major T cvT tbl) = .ok v.expr ∧
      v.OK env ∧ Expr.WScoped d v.expr; FailsOnly Tot⦄ := by
  sym only [conleche_grind, mtcEtaCont, etaFabArgsE] =>
    vcgen [mtcEtaI, mkAppNM, ih.inferIO, ih.whnf, projNodesI_eq] <;> finish

theorem mtcBodyC_spec (ih : SSimC Tot (.verified lim) eager env G r₀) {d : Nat}
    {major : Expr} {isK : Bool} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat} {T : Name} {cvT : ConstantVal}
    {caps : IndCaps} {s₀ : CState} (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d major)
    (hst : isCtorApp env major = false)
    (hG : Tot → Answers (mtcBodyP (.verified lim) G env d major isK rl cvj cnP T cvT caps)) :
    ⦃fun s => s = s₀⦄
      mtcBodyI .verified (mkFEnv env) r₀ d major isK rl cvj cnP T cvT caps
    ⦃fun v s' => CSOK (.verified lim) eager env s' ∧
      mtcBodyP (.verified lim) G env d major isK rl cvj cnP T cvT caps = .ok v.expr ∧
      v.OK env ∧ Expr.WScoped d v.expr; FailsOnly Tot⦄ := by
  sym only [conleche_grind, mtcBodyP] =>
    vcgen [mtcBodyI, mtcKC_spec ih hs hw hst, mtcEtaC_spec ih hs hw hst] <;> finish

/-- `majorToCtorI` simulates its pure original. -/
theorem majorToCtorC_spec (ih : SSimC Tot (.verified lim) eager env G r₀)
    {d : Nat} {recName : Name} {isK : Bool} {rules : List RecRule} {i : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (majorToCtor (.verified lim) G env d recName isK rules i)) :
    ⦃fun s => s = s₀⦄
      majorToCtorI .verified (mkFEnv env) r₀ d recName isK rules i
    ⦃fun m s' => CSOK (.verified lim) eager env s' ∧
      majorToCtor (.verified lim) G env d recName isK rules i = .ok m.expr ∧
      m.OK env ∧ Expr.WScoped d m.expr; FailsOnly Tot⦄ := by
  sym only [conleche_grind, mtc_notSingle] =>
    vcgen [majorToCtorI_eq, mtcBodyC_spec ih hs hw] <;> finish

@[conleche_grind →] theorem natMajorToCtor_WScoped {d : Nat} {e v : Expr} (h : natMajorToCtor cfg env e = .ok v)
    (hw : WScoped d e) : WScoped d v :=
  natMajorToCtor_ok h ▸ litToCtorIfNat_WScoped hw

/-- The major's preparation, in either order (the K flag is the single
rule's stored bit, read identically on both sides; off K, the rescue on
the raw major, then, failing a constructor, the whnf chain). -/
theorem prepareMajorC_spec (ih : SSimC Tot (.verified lim) eager env G r₀)
    {d : Nat} {recName : Name} {isK : Bool} {rules : List RecRule} {i : Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (prepareMajor (.verified lim) G env d recName isK rules i)) :
    ⦃fun s => s = s₀⦄
      prepareMajorI .verified (mkFEnv env) r₀ d recName isK rules i
    ⦃fun m s' => CSOK (.verified lim) eager env s' ∧
      prepareMajor (.verified lim) G env d recName isK rules i = .ok m.expr ∧
      m.OK env ∧ Expr.WScoped d m.expr; FailsOnly Tot⦄ := by
  sym only [conleche_grind, prepareMajor] =>
    vcgen [prepareMajorI.eq_def, majorToCtorC_spec (eager := eager) (env := env) ih,
      majorIsProofC_spec (eager := eager) (env := env) ih,
      litToCtorIfNatC_spec (cfg := .verified lim) (eager := eager) (env := env), ih.whnf] <;>
      finish

/-! ### The ι step's named pieces -/

/-- A nested rule's pin at the recursor's levels and leading arguments. -/
@[expose] def pinInst (lps : List Name) (us : List Level) (args : List Expr) (t : Nat)
    (p : Expr) : Expr :=
  Expr.instSpine args t (p.instantiateLevelParams lps us)

/-- `recFireComparands` with the firing mode as an argument. -/
@[expose] def fireCmp (fire : RecRuleFire) (ctorParams : Nat) (lps : List Name)
    (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    List Level × List Expr :=
  match fire with
  | .nested lvls pins =>
    (lvls.map (Level.subst lps us), pins.map (pinInst lps us (args.take rP) (rP - 1)))
  | .plain => ((cvjLps.map Level.param).map (Level.subst lps us), args.take ctorParams)
  | .levels lvls => (lvls.map (Level.subst lps us), args.take ctorParams)

@[conleche_grind =] theorem recFireComparands_eq (rl : RecRule) (cnP : Nat) (lps : List Name)
    (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    recFireComparands rl cnP lps us cvjLps args rP =
      fireCmp rl.fire cnP lps us cvjLps args rP := by
  unfold recFireComparands fireCmp pinInst
  cases rl.fire <;> simp

@[conleche_grind =] theorem fireCmp_nested (lvls : List Level) (pins : List Expr) (n : Nat)
    (lps : List Name) (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    fireCmp (.nested lvls pins) n lps us cvjLps args rP =
      (lvls.map (Level.subst lps us), pins.map (pinInst lps us (args.take rP) (rP - 1))) := rfl

@[conleche_grind =] theorem fireCmp_plain (n : Nat)
    (lps : List Name) (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    fireCmp .plain n lps us cvjLps args rP =
      ((cvjLps.map Level.param).map (Level.subst lps us), args.take n) := rfl

@[conleche_grind =] theorem fireCmp_levels (lvls : List Level) (n : Nat)
    (lps : List Name) (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    fireCmp (.levels lvls) n lps us cvjLps args rP =
      (lvls.map (Level.subst lps us), args.take n) := rfl

@[conleche_grind =] theorem fireCmp_fst_length (rl : RecRule) (n : Nat)
    (lps : List Name) (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    (fireCmp rl.fire n lps us cvjLps args rP).1.length = recFireLevelCount rl cvjLps := by
  unfold fireCmp recFireLevelCount
  cases rl.fire <;> simp

/-- Every element of the list is free of free variables. -/
@[expose] def AllClosed (xs : List Expr) : Prop := ∀ x ∈ xs, x.hasFvar = false

theorem allWS_pinInst {d : Nat} {pins args : List Expr} (lps : List Name) (us : List Level)
    (t : Nat) (hp : AllClosed pins) (ha : AllWS d args) :
    AllWS d (pins.map (pinInst lps us args t)) := by
  intro x hx
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx
  exact instSpine_WScoped t (WScoped.of_not_hasFvar (by
    rw [hasFvar_instantiateLevelParams]; exact hp p hp')) ha
grind_pattern [conleche_grind] allWS_pinInst => AllWS d (pins.map (pinInst lps us args t))

/-- A nested rule's stored pins are closed. -/
@[expose] def FireClosed : RecRuleFire → Prop
  | .plain => True
  | .nested _ pins => AllClosed pins
  | .levels _ => True

@[conleche_grind =] theorem FireClosed.nested_eq (lvls : List Level) (pins : List Expr) :
    FireClosed (.nested lvls pins) = AllClosed pins := rfl

/-- A found rule's stored data is closed, and its prefix `rP` is a prefix of the
major's telescope (`mI`; `RuleWF`). -/
@[expose] def OptRuleOK (rP mI : Nat) : Option RecRule → Prop
  | none => True
  | some rl => rl.rhs.hasFvar = false ∧ FireClosed rl.fire ∧
      rl.rhs.looseBVarsBounded 0 = true ∧ rP ≤ mI

@[conleche_grind =] theorem OptRuleOK.some_eq (rP mI : Nat) (rl : RecRule) :
    OptRuleOK rP mI (some rl) = (rl.rhs.hasFvar = false ∧ FireClosed rl.fire ∧
      rl.rhs.looseBVarsBounded 0 = true ∧ rP ≤ mI) := rfl

/-- Every rule's stored data is closed. -/
@[expose] def AllRulesOK (rP mI : Nat) (rules : List RecRule) : Prop :=
  ∀ rl ∈ rules, OptRuleOK rP mI (some rl)

theorem allRulesOK_find {rP mI : Nat} {rules : List RecRule} (h : AllRulesOK rP mI rules)
    (cj : Name) : OptRuleOK rP mI (findRule rules cj) := by
  cases hf : findRule rules cj with
  | none => trivial
  | some rl => exact h rl (List.mem_of_find?_eq_some hf)
grind_pattern [conleche_grind] allRulesOK_find => AllRulesOK rP mI rules, findRule rules cj

theorem EnvWF.ctorTy_closed (henv : EnvWF env) {cj : Name} {cvj : ConstantVal} {nP nF : Nat}
    {T : Name} (hfj : env.find? cj = some (.ctorInfo cvj nP nF T)) : cvj.type.hasFvar = false :=
  (henv.consts _ (Env.find?_mem hfj)).1

theorem EnvWF.rules_ok (henv : EnvWF env) {c : Name} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} (hfc : env.find? c = some (.recInfo cv mI rP isK rules)) :
    AllRulesOK rP mI rules := by
  obtain ⟨-, -, -, -, -, hrules⟩ := henv.consts _ (Env.find?_mem hfc)
  intro rl hrl
  obtain ⟨hrf, -, -, hb, g5⟩ := hrules cv mI rP isK rules rfl rl hrl
  refine ⟨hrf, ?_, hb, (henv.rules _ (Env.find?_mem hfc) cv mI rP isK rules rfl rl hrl).1⟩
  cases hf : rl.fire with
  | plain => trivial
  | nested lvls pins => exact fun pin hpin => ((g5 lvls pins hf).2.2.1 pin hpin).1
  | levels _ => trivial

/-- The ι reduct of a free-variable-free rule at well-scoped values is well scoped. -/
theorem wscoped_iotaReduct {d : Nat} {rl : RecRule} {lps : List Name} {us : List Level}
    {rP : Nat} {vals : List Expr} (hf : rl.rhs.hasFvar = false) (hv : AllWS d vals) :
    Expr.WScoped d (rl.iotaReduct lps us rP vals) :=
  RecRule.iotaReduct_WScoped hf hv
grind_pattern [conleche_grind] wscoped_iotaReduct => Expr.WScoped d (rl.iotaReduct lps us rP vals)

/-- The constructor record stored under `n`. -/
@[expose] def ctorVal? (env : Env) (n : Name) : Option ConstantVal :=
  match env.find? n with
  | some (.ctorInfo cv _ _ _) => some cv
  | _ => none

theorem ctorVal?_some {n : Name} {cv : ConstantVal} (h : ctorVal? env n = some cv) :
    ∃ nP nF T, env.find? n = some (.ctorInfo cv nP nF T) := by
  unfold ctorVal? at h
  split at h
  · cases h; exact ⟨_, _, _, by assumption⟩
  · cases h

theorem ctorVal?_of {n : Name} {cv : ConstantVal} {nP nF : Nat} {T : Name}
    (h : env.find? n = some (.ctorInfo cv nP nF T)) : ctorVal? env n = some cv := by
  simp only [ctorVal?, h]
grind_pattern [conleche_grind] ctorVal?_of => ctorVal? env n, ConstantInfo.ctorInfo cv nP nF T where
  guard env.find? n = some (.ctorInfo cv nP nF T)

theorem ruleBodyOf_some {c j : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {rl : RecRule} (h2 : env.find? c = some (.recInfo cv mI rP isK rules))
    (h3 : findRule rules j = some rl) (us : List Level) :
    ruleBodyOf env c j us = some (rl.foldedBody c cv.levelParams us rP) := by
  simp only [ruleBodyOf, h2, h3]
grind_pattern [conleche_grind] ruleBodyOf_some =>
    ruleBodyOf env c j us, ConstantInfo.recInfo cv mI rP isK rules, some rl where
  guard env.find? c = some (.recInfo cv mI rP isK rules)
  guard findRule rules j = some rl

/-- The cached ι certificate block (the argument of `certAtI` in
`iotaRecI`), over the redex's argument array `args` (its first `k`) and the
major's `margs`, read as lists past the case decision. -/
@[expose] def iotaCertI (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (cv : ConstantVal)
    (mI rP : Nat) (isK : Bool) (us : List Level) (args : Array Expr) (k : Nat) (cj cjn : Name)
    (usj : List Level) (cvj : ConstantVal) (induct : Name) (cnP : Nat) (rl : RecRule)
    (margs : Array Expr) : CheckCM Bool := do
  if iotaNoCert fe.find? isK induct (recFireLevelCount rl cvj.levelParams) then pure true else do
  let cmpLvls : List Level ←
    match rl.fire with
    | .nested lvls _ => substLevelTreesM cv.levelParams us lvls
    | .plain =>
      substLevelTreesM cv.levelParams us
        (cvj.levelParams.map Level.param)
    | .levels lvls => substLevelTreesM cv.levelParams us lvls
  if ← iotaCase3I r₀ fe.find? isK induct cmpLvls then do
    if ← isEquivListLM usj cmpLvls then do
      let argsL ← pure (args.toList.take k)
      let margsL ← pure margs.toList
      let cmpArgs : List Expr ←
        match rl.fire with
        | .nested _ pins =>
          pinArgsI cv.levelParams us (argsL.take rP) (rP - 1) pins
        | .plain => pure (argsL.take cnP)
        | .levels _ => pure (argsL.take cnP)
      if ← defEqListI r₀ depth (margsL.take cnP) cmpArgs then do
        let tyCtor ← constTyAtM fe cj cjn usj
        if ← iotaCertsFullI r₀ depth tyCtor margsL then
          iotaIndexOkI r₀ depth mI rP cnP tyCtor
            margsL ((argsL.take mI).drop rP)
        else pure false
      else pure false
    else pure false
  else pure true

/-- The pure ι certificate block (case 3 of the ι case split). -/
@[expose] def iotaCertP (r : CoreFns) (env : Env) (depth : Nat) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (us : List Level) (args : List Expr) (usj : List Level) (cvj : ConstantVal) (induct : Name)
    (cnP : Nat) (rl : RecRule) (margs : List Expr) : CheckM Bool := do
  let cmp := recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP
  if ← iotaCaseAt r.whnf env.find? isK induct cmp.1 then do
    if Level.isEquivList usj cmp.1 then
      if ← defEqList r env depth (margs.take cnP) cmp.2 then
        if ← iotaCertsFull r env depth
            (cvj.type.instantiateLevelParams cvj.levelParams usj)
            margs then
          iotaIndexOk r env depth mI rP cnP
            (cvj.type.instantiateLevelParams cvj.levelParams usj)
            margs ((args.take mI).drop rP)
        else pure false
      else pure false
    else pure false
  else pure true

/-- The pure ι certificate block behind its mode gate. -/
@[expose] def iotaCertGate (cfg : CoreConfig) (r : CoreFns) (env : Env) (depth : Nat) (cv : ConstantVal)
    (mI rP : Nat) (isK : Bool) (us : List Level) (args : List Expr) (usj : List Level) (cvj : ConstantVal)
    (induct : Name) (cnP : Nat) (rl : RecRule) (margs : List Expr) : CheckM Bool :=
  if cfg.mode.verifiedChecks then iotaCertP r env depth cv mI rP isK us args usj cvj induct cnP rl margs
  else pure true

/-- The firing tail of the pure ι step. -/
@[expose] def iotaRecFire (cv : ConstantVal) (us : List Level)
    (args : List Expr) (rP cnP : Nat) (rl : RecRule) (margs : List Expr) (ok : Bool) :
    CheckM (Option Expr) :=
  if ok then
    pure (some (rl.iotaReduct cv.levelParams us rP (args.take rP ++ margs.drop cnP)))
  else pure none

/-- The pure ι step past the major's preparation. -/
@[expose] def iotaRecK (r : CoreFns) (env : Env) (depth : Nat) (args : List Expr) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (major : Expr) :
    CheckM (Option Expr) :=
  match major.getAppFn with
  | .const cj usj =>
    match env.find? cj with
    | some (.ctorInfo cvj cnP _ induct) =>
      match findRule rules cj with
      | some rl =>
        if major.getAppArgs.length = cnP + rl.nfields then
          iotaCertGate cfg r env depth cv mI rP isK us args usj cvj induct cnP rl major.getAppArgs >>=
            iotaRecFire cv us args rP cnP rl major.getAppArgs
        else pure none
      | none => pure none
    | _ => pure none
  | _ => pure none

/-- `iotaRecI` with its certificate block named. -/
theorem iotaRecI_eq (mode : CheckMode) (fe : FEnv) (r₀ : CoreFnsC) (depth : Nat) (c : Name) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (e : Expr)
    (args : Array Expr) :
    iotaRecI mode fe r₀ depth c us cv mI rP isK rules e args =
    (if (Expr.peelPis (mI + 1) cv.type).isSome = true then do
      match ← prepareMajorI mode fe r₀ depth c isK rules (spineArg args mI) with
      | .ctor major cj usj cvj cnP _ induct =>
        match findRule rules cj with
        | some rl => do
          let margs ← pure (getAppArgsArr major)
          if margs.size = cnP + rl.nfields then do
            if ← certAtI mode
                (iotaCertI fe r₀ depth cv mI rP isK us args (mI + 1) cj cj usj cvj induct
                  cnP rl margs) then do
              let pn ← pure (Expr.dropArgs (args.size - rP) e)
              if pn.looseBVarsBounded 0 then do
                let body ← ruleBodyAtM fe c cj c cj us
                let red ← pure (Expr.instantiateRev body (iotaValsAt pn args rP margs cnP))
                markHypsM c cj red
                pure (some red)
              else do
                let body ← instLevelParamsM cv.levelParams us (rl.rhs.lamBody (rP + rl.nfields))
                pure (some (Expr.instantiateRev body (iotaVals args (min rP (mI + 1)) margs cnP)))
            else pure none
          else pure none
        | none => pure none
      | .stuck _ => pure none
    else pure none) := by
  rw [iotaRecI.eq_def]; rfl

/-- `iotaRec` with its continuation past the major named. -/
theorem iotaRec_eq (r : CoreFns) (env : Env) (depth : Nat) (e : Expr) :
    iotaRec cfg r env depth e =
    (match e.getAppFn with
    | .const c us =>
      match env.find? c with
      | some (.recInfo cv mI rP isK rules) =>
        if e.getAppArgs.length = mI + 1 ∧ us.length = cv.levelParams.length ∧
            (Expr.peelPis (mI + 1) cv.type).isSome = true then
          prepareMajor cfg r env depth c isK rules (e.getAppArgs.getD mI (.bvar 0)) >>=
            iotaRecK (cfg := cfg) r env depth e.getAppArgs us cv mI rP isK rules
        else pure none
      | _ => pure none
    | _ => pure none) := rfl

/-! ### The pure ι step's arms, one equation each -/

section PureArms

variable {r : CoreFns} {d : Nat}

theorem iotaRec_rec {e : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} (h1 : e.getAppFn = .const c us)
    (h2 : env.find? c = some (.recInfo cv mI rP isK rules)) :
    iotaRec cfg r env d e =
      if e.getAppArgs.length = mI + 1 ∧ us.length = cv.levelParams.length ∧
          (Expr.peelPis (mI + 1) cv.type).isSome = true then
        prepareMajor cfg r env d c isK rules (e.getAppArgs.getD mI (.bvar 0)) >>=
          iotaRecK (cfg := cfg) r env d e.getAppArgs us cv mI rP isK rules
      else pure none := by
  rw [iotaRec_eq]; simp only [h1, h2]
grind_pattern [conleche_grind] iotaRec_rec =>
    iotaRec cfg r env d e, Expr.const c us, ConstantInfo.recInfo cv mI rP isK rules where
  guard e.getAppFn = .const c us
  guard env.find? c = some (.recInfo cv mI rP isK rules)

theorem iotaRec_notconst {e : Expr} (h : ∀ c us, e.getAppFn = .const c us → False) :
    iotaRec cfg r env d e = pure none := by
  rw [iotaRec_eq]; split
  · next h' => exact (h _ _ h').elim
  · rfl

theorem iotaRec_notrec {e : Expr} {c : Name} {us : List Level} (h1 : e.getAppFn = .const c us)
    (h2 : ∀ cv mI rP isK rules, env.find? c = some (.recInfo cv mI rP isK rules) → False) :
    iotaRec cfg r env d e = pure none := by
  rw [iotaRec_eq]; simp only [h1]
grind_pattern [conleche_grind] iotaRec_notrec => iotaRec cfg r env d e, Expr.const c us where
  guard e.getAppFn = .const c us

theorem iotaRecK_ctor {args : List Expr} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} {major : Expr} {cj : Name} {usj : List Level} {cvj : ConstantVal}
    {nP nF : Nat} {induct : Name} {rl : RecRule} (h1 : major.getAppFn = .const cj usj)
    (h2 : env.find? cj = some (.ctorInfo cvj nP nF induct)) (h3 : findRule rules cj = some rl) :
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major =
      if major.getAppArgs.length = nP + rl.nfields then
        iotaCertGate cfg r env d cv mI rP isK us args usj cvj induct nP rl major.getAppArgs >>=
          iotaRecFire cv us args rP nP rl major.getAppArgs
      else pure none := by
  rw [iotaRecK]; simp only [h1, h2, h3]
grind_pattern [conleche_grind] iotaRecK_ctor =>
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major, Expr.const cj usj,
      ConstantInfo.ctorInfo cvj nP nF induct, some rl where
  guard major.getAppFn = .const cj usj
  guard env.find? cj = some (.ctorInfo cvj nP nF induct)
  guard findRule rules cj = some rl

theorem iotaRecK_notctor {args : List Expr} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} {major : Expr} {cj : Name} {usj : List Level}
    (h1 : major.getAppFn = .const cj usj)
    (h2 : ∀ cvj nP nF T, env.find? cj = some (.ctorInfo cvj nP nF T) → False) :
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major = pure none := by
  rw [iotaRecK]; simp only [h1]
grind_pattern [conleche_grind] iotaRecK_notctor =>
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major, Expr.const cj usj where
  guard major.getAppFn = .const cj usj

theorem iotaRecK_norule {args : List Expr} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} {major : Expr} {cj : Name} {usj : List Level} {cvj : ConstantVal}
    {nP nF : Nat} {induct : Name} (h1 : major.getAppFn = .const cj usj)
    (h2 : env.find? cj = some (.ctorInfo cvj nP nF induct)) (h3 : findRule rules cj = none) :
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major = pure none := by
  rw [iotaRecK]; simp only [h1, h2, h3]
grind_pattern [conleche_grind] iotaRecK_norule =>
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major, Expr.const cj usj,
      ConstantInfo.ctorInfo cvj nP nF induct where
  guard major.getAppFn = .const cj usj
  guard env.find? cj = some (.ctorInfo cvj nP nF induct)
  guard findRule rules cj = none

theorem iotaRecK_stuck {args : List Expr} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} {major : Expr} (h : isCtorApp env major = false) :
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major = pure none := by
  rw [iotaRecK]
  unfold isCtorApp at h
  split
  · next cj usj hfn =>
    simp only [hfn] at h
    split
    · next cvj nP nF T hf => simp only [hf] at h; exact nomatch h
    · rfl
  · rfl
grind_pattern [conleche_grind] iotaRecK_stuck =>
    iotaRecK (cfg := cfg) r env d args us cv mI rP isK rules major where
  guard isCtorApp env major = false

theorem iotaCertGate_of (r : CoreFns) (env : Env)
    (depth : Nat) (cv : ConstantVal) (mI rP : Nat) (us : List Level) (args : List Expr)
    (usj : List Level) (cvj : ConstantVal) (induct : Name) (cnP : Nat) (isK : Bool) (rl : RecRule)
    (margs : List Expr) :
    iotaCertGate (.verified lim) r env depth cv mI rP isK us args usj cvj induct cnP rl margs =
      iotaCertP r env depth cv mI rP isK us args usj cvj induct cnP rl margs := by
  simp [iotaCertGate, CheckMode.verifiedChecks]

@[conleche_grind =] theorem iotaRecFire_true (cv : ConstantVal) (us : List Level)
    (args : List Expr) (rP cnP : Nat) (rl : RecRule) (margs : List Expr) :
    (iotaRecFire cv us args rP cnP rl margs true : CheckM (Option Expr)) =
      pure (some (rl.iotaReduct cv.levelParams us rP (args.take rP ++ margs.drop cnP))) := rfl

@[conleche_grind =] theorem iotaRecFire_false (cv : ConstantVal) (us : List Level)
    (args : List Expr) (rP cnP : Nat) (rl : RecRule) (margs : List Expr) :
    (iotaRecFire cv us args rP cnP rl margs false : CheckM (Option Expr)) = pure none := rfl

end PureArms

/-! ### The ι walks -/

/-- The cached pin instantiations are the nested comparand's mapped
list. -/
theorem pinArgsI_eq (lps : List Name) (us : List Level) (args : List Expr) (t : Nat) :
    ∀ ps : List Expr, pinArgsI lps us args t ps = pure (ps.map (pinInst lps us args t))
  | [] => rfl
  | _ :: ps => by
    simp only [pinArgsI, instLevelParamsM_eq, instSpineM_eq, pinArgsI_eq lps us args t ps,
      pure_bind, List.map_cons, pinInst]

/-- The canonical-index comparison (the ι batch) simulates its pure
original. -/
theorem iotaIndexOkC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {mI rP cnP : Nat}
    {ty : Expr} {margs idx : List Expr} {s₀ : CState} (hs : CSOK cfg eager env s₀)
    (hwty : Expr.WScoped d ty) (hwm : AllWS d margs) (hwi : AllWS d idx)
    (hG : Tot → Answers (iotaIndexOk G env d mI rP cnP ty margs idx)) :
    ⦃fun s => s = s₀⦄
      iotaIndexOkI r₀ d mI rP cnP ty margs idx
    ⦃fun b s' => CSOK cfg eager env s' ∧
      iotaIndexOk G env d mI rP cnP ty margs idx = .ok b; FailsOnly Tot⦄ := by
  sym only [conleche_grind, iotaIndexOk] =>
    vcgen [iotaIndexOkI.eq_def, piResidualM_eq, defEqListC_spec ih] <;> finish

/-- The ι case split simulates its pure original. -/
theorem iotaCase3C_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env) {isK : Bool}
    {induct : Name} {us : List Level} {s₀ : CState} (hs : CSOK cfg eager env s₀)
    (hG : Tot → Answers (iotaCase3At G.whnf env.find? isK induct us)) :
    ⦃fun s => s = s₀⦄ iotaCase3I r₀ (mkFEnv env).find?
      isK induct us
    ⦃fun v s' => CSOK cfg eager env s' ∧
      iotaCase3At G.whnf env.find? isK induct us = .ok v; FailsOnly Tot⦄ := by
  rw [mkFEnv_find_fun]
  unfold iotaCase3At at hG
  unfold iotaCase3I iotaCase3At
  cases isK
  · cases hfam : ctorFamily env.find? induct with
    | none =>
      simp only [hfam, Bool.false_eq_true, ↓reduceIte] at hG ⊢
      sym only [conleche_grind] => vcgen <;> finish
    | some x =>
      obtain ⟨cvT, caps⟩ := x
      have hcl : cvT.type.hasFvar = false := by
        unfold ctorFamily at hfam
        split at hfam
        · cases Option.some.inj hfam
          exact EnvWF.indTy_closed henv ‹_›
        · exact nomatch hfam
      by_cases hl : (cvT.levelParams.length == us.length) = true
      · simp only [hfam, hl, Bool.false_eq_true, ↓reduceIte] at hG ⊢
        sym only [conleche_grind] =>
          vcgen [formerNeverZeroC_spec ih hcl] <;> finish
      · simp only [hfam, hl, Bool.false_eq_true, ↓reduceIte] at hG ⊢
        sym only [conleche_grind] => vcgen <;> finish
  · simp only [↓reduceIte] at hG ⊢
    sym only [conleche_grind] => vcgen <;> finish

/-- The case-3 certificate block simulates its pure original. -/
theorem iotaCertC_spec (ih : SSimC Tot cfg eager env G r₀) (henv : EnvWF env) {d : Nat}
    {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (us : List Level)
    {args : Array Expr} {k : Nat} (hargs : AllWS d (args.toList.take k)) (cj cjn : Name)
    (usj : List Level) {cvj : ConstantVal} (hfj : ctorVal? env cjn = some cvj) (induct : Name)
    (cnP : Nat)
    {rl : RecRule} (hrl : OptRuleOK rP mI (some rl)) {margs : Array Expr}
    (hm : AllWS d margs.toList)
    (hG : Tot → Answers (iotaCertP G env d cv mI rP isK us (args.toList.take k) usj cvj induct cnP
      rl margs.toList)) :
    ⦃fun s => s = s₀⦄
      iotaCertI (mkFEnv env) r₀ d cv mI rP isK us args k cj cjn usj cvj induct
        cnP rl margs
    ⦃fun b s' => CSOK cfg eager env s' ∧
      iotaCertP G env d cv mI rP isK us (args.toList.take k) usj cvj
        induct cnP rl margs.toList = .ok b; FailsOnly Tot⦄ :=
          by
  obtain ⟨_, nF, _, hfj⟩ := ctorVal?_some hfj
  sym only [conleche_grind, iotaCertP, iotaCaseAt, constTyOf, ConstantInfo.toConstantVal,
      Option.isSome_some, EnvWF.ctorTy_closed henv hfj] =>
    vcgen [iotaCertI, substLevelTreesM, iotaCase3C_spec ih henv, isEquivListLM_spec (env := env),
      pinArgsI_eq, defEqListC_spec ih, constTyAtM_spec (env := env), iotaCertsFullC_spec ih,
      iotaIndexOkC_spec ih] <;> finish

/-- The ι step simulates its pure original, at a stored recursor (its record found by
the caller) at its own number of levels. -/
theorem iotaRecC_spec (ih : SSimC Tot (.verified lim) eager env G r₀)
    (henv : EnvWF env) {d : Nat} {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} {args : Array Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) eager env s₀) (hfc : env.find? c = some (.recInfo cv mI rP isK rules))
    (hlvl : us.length = cv.levelParams.length) (hk : mI + 1 ≤ args.size)
    (hw : AllWS d args.toList) {e : Expr} (he : e = Expr.mkAppN (.const c us) args.toList)
    (hG : Tot → Answers (iotaRec (.verified lim) G env d
      (Expr.mkAppN (.const c us) (args.toList.take (mI + 1))))) :
    ⦃fun s => s = s₀⦄ iotaRecI .verified (mkFEnv env) r₀ d c us cv mI rP isK rules e args
    ⦃fun o s' => CSOK (.verified lim) eager env s' ∧
      (iotaRec (.verified lim) G env d
        (Expr.mkAppN (.const c us) (args.toList.take (mI + 1)))) = .ok o ∧
      OptWS d o; FailsOnly Tot⦄ := by
  subst he
  sym only [conleche_grind, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN, getAppFn_const',
      getAppArgs_const', List.nil_append, length_take_of_le hk, Option.isSome_some,
      iotaCertGate_of, CheckMode.verifiedChecks, → EnvWF.rules_ok henv] =>
    vcgen [iotaRecI_eq, certAtI, instLevelParamsM_eq, prepareMajorC_spec ih,
      iotaCertC_spec ih henv (cfg := (.verified lim)) (eager := eager) (env := env),
      ruleBodyAtM_spec (env := env),
      markHypsM_spec (cfg := (.verified lim)) (eager := eager) (env := env)] <;> finish

end Walks

end ConLeche.Cached
