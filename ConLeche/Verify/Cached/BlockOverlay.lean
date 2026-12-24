module

public import ConLeche.Cached.CheckerC
import ConLeche.Verify.Cached.KnotCongr

public section

/-!
# The overlay answers as the pushes would (task #329)

The cached driver's block tail (`checkBlockTailS`,
`ConLeche/Cached/CheckerC.lean`) keeps the constructors' index unique at
every push: the rule-less recursors are an overlay sharing the index
(`classFeROvl`, the rule stage's environment in `genRecCheckC`, and the
stream's recursors' comparison environment) and the stored recursors'
records are built before the first push (`blockRecInfosTF`, pushed by
`FEnv.pushAll`).  The facts the proofs about that code need:

* `find?_overlay_pushAll`, `env_overlay_pushAll` — an overlay answers
  `find?` and `env` as pushing its constants would, on an environment
  without an overlay;
* `classRecsRulesOk_classFeROvl` — the rule stage at the cached
  operations, which read the rule environment only through `find?` and
  `env` (`ConLeche/Verify/Cached/KnotCongr.lean`), answers at the overlay
  as at the pushed `classFeR`.

The parallel install's congruence in the index
(`ConLeche/Verify/Cached/ViewCongr.lean`) uses them too.  It imports
the cached checker and `KnotCongr` only.
-/

namespace ConLeche.Cached

open ConLeche

/-! ## The overlay answers as the pushes would -/

/-- The index lookup, as `FEnv.find?` reads it. -/
private def bnd (idx : Std.HashMap Name ConstantInfo) (base : FBase) (n : Name) :
    Option ConstantInfo :=
  match idx[n]? with
  | some ci => some ci
  | none => base.find? n

private theorem find?_of_ovl_nil {fe : FEnv} (h : fe.ovl = []) (n : Name) :
    fe.find? n = bnd fe.idx fe.base n := by
  obtain ⟨env, idx, base, ovl, tbls, _, _, _, _⟩ := fe
  subst h
  exact lookupIn_eq idx base n

private theorem find?_overlay_bnd {fe : FEnv} (h : fe.ovl = []) (new : List ConstantInfo)
    (n : Name) :
    (fe.overlay new).find? n = (new.find? (·.name == n)).or (bnd fe.idx fe.base n) := by
  obtain ⟨env, idx, base, ovl, tbls, _, _, _, _⟩ := fe
  subst h
  cases new with
  | nil => exact lookupIn_eq idx base n
  | cons ci rest =>
    show (match (ci :: rest ++ []).find? (·.name == n) with
        | some ci => some ci
        | none => lookupIn idx base n) = _
    rw [lookupIn_eq, List.append_nil]
    cases (ci :: rest).find? (·.name == n) <;> rfl

private theorem bnd_insert (idx : Std.HashMap Name ConstantInfo) (base : FBase)
    (ci : ConstantInfo) (n : Name) :
    bnd (idx.insert ci.name ci) base n = if ci.name == n then some ci else bnd idx base n := by
  unfold bnd
  rw [Std.HashMap.getElem?_insert]
  by_cases hn : ci.name == n
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

private theorem pushAll_shape : ∀ (cis : List ConstantInfo) (fe : FEnv), fe.ovl = [] →
    (FEnv.pushAll cis fe).ovl = [] ∧
    (FEnv.pushAll cis fe).env = ⟨cis.reverse ++ fe.env.consts, fe.env.tables⟩ ∧
    ∀ n, (FEnv.pushAll cis fe).find? n
      = (cis.reverse.find? (·.name == n)).or (bnd fe.idx fe.base n)
  | [], fe, h => by
    refine ⟨h, rfl, fun n => ?_⟩
    rw [FEnv.pushAll, find?_of_ovl_nil h]
    rfl
  | ci :: rest, fe, h => by
    have h' : (fe.push ci).ovl = [] := h
    obtain ⟨ho, he, hf⟩ := pushAll_shape rest (fe.push ci) h'
    refine ⟨ho, ?_, fun n => ?_⟩
    · rw [FEnv.pushAll, he]
      simp [FEnv.push]
    · rw [FEnv.pushAll, hf n]
      show (rest.reverse.find? (·.name == n)).or (bnd (fe.idx.insert ci.name ci) fe.base n) = _
      rw [bnd_insert, List.reverse_cons, List.find?_append, Option.or_assoc]
      congr 1
      simp only [List.find?_cons, List.find?_nil]
      by_cases hn : ci.name == n
      · simp [hn]
      · simp [hn]

/-- **An overlay answers `find?` as pushing its constants would**, on
an environment without an overlay. -/
theorem find?_overlay_pushAll {fe : FEnv} (h : fe.ovl = []) (cis : List ConstantInfo) :
    (fe.overlay cis.reverse).find? = (FEnv.pushAll cis fe).find? := by
  funext n
  rw [find?_overlay_bnd h, (pushAll_shape cis fe h).2.2 n]

/-- An overlay's environment is the pushed one. -/
theorem env_overlay_pushAll (fe : FEnv) (h : fe.ovl = []) (cis : List ConstantInfo) :
    (fe.overlay cis.reverse).env = (FEnv.pushAll cis fe).env := by
  rw [(pushAll_shape cis fe h).2.1]
  rfl

/-! ## The rule-less recursors -/

theorem consBlockRecsBareF_eq_pushAll (p : BlockShape) :
    ∀ (m : Nat) (rs : List (ConstantVal × Nat)) (fe : FEnv),
      consBlockRecsBareF p m rs fe = FEnv.pushAll (blockRecInfosBare p m rs) fe
  | _, [], _ => rfl
  | m, (cvRa, nIdx) :: rest, fe => by
    simp only [consBlockRecsBareF, blockRecInfosBare, FEnv.pushAll]
    exact consBlockRecsBareF_eq_pushAll p (m + 1) rest _

/-- **The rule-less recursors as an overlay** answer `find?`, the table lookups and `env` as their
pushes (`consBlockRecsBareF`) on an environment without an overlay: the rule stage's environment
(`classFeROvl`) and the stream's recursors' (`checkBlockTailS`). -/
theorem bareOvl_find? {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (L : List (ConstantVal × Nat)) :
    (fe.overlay (blockRecInfosBare p 0 L).reverse).find? = (consBlockRecsBareF p 0 L fe).find? := by
  rw [consBlockRecsBareF_eq_pushAll, find?_overlay_pushAll h]

theorem bareOvl_env {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (L : List (ConstantVal × Nat)) :
    (fe.overlay (blockRecInfosBare p 0 L).reverse).env = (consBlockRecsBareF p 0 L fe).env := by
  rw [consBlockRecsBareF_eq_pushAll, env_overlay_pushAll fe h]

theorem classFeROvl_find? {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    (classFeROvl p Ms cvGs recCls fe).find? = (classFeR p Ms cvGs recCls fe).find? := by
  unfold classFeROvl classFeR
  rw [consBlockRecsBareF_eq_pushAll, find?_overlay_pushAll h]

/-- An overlay answers the table lookups as the pushed index does. -/
theorem findTable?_overlay_pushAll {fe : FEnv} (h : fe.ovl = []) (cis : List ConstantInfo) :
    (fe.overlay cis.reverse).findTable? = (FEnv.pushAll cis fe).findTable? := by
  funext T
  unfold FEnv.findTable?
  rw [find?_overlay_pushAll h, FEnv.rawTable?_pushAll]
  rfl

/-- The overlay leaves the table map and the base alone. -/
theorem classFeROvl_rawTable? (fe : FEnv) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    (classFeROvl p Ms cvGs recCls fe).rawTable? = (classFeR p Ms cvGs recCls fe).rawTable? := by
  unfold classFeROvl classFeR
  rw [consBlockRecsBareF_eq_pushAll, FEnv.rawTable?_pushAll]
  rfl

theorem bareOvl_findTable? {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (L : List (ConstantVal × Nat)) :
    (fe.overlay (blockRecInfosBare p 0 L).reverse).findTable? =
      (consBlockRecsBareF p 0 L fe).findTable? := by
  rw [consBlockRecsBareF_eq_pushAll, findTable?_overlay_pushAll h]

theorem classFeROvl_findTable? {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    (classFeROvl p Ms cvGs recCls fe).findTable? =
      (classFeR p Ms cvGs recCls fe).findTable? := by
  funext T
  unfold FEnv.findTable?
  rw [classFeROvl_find? h, classFeROvl_rawTable?]

theorem classFeROvl_env {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat) :
    (classFeROvl p Ms cvGs recCls fe).env = (classFeR p Ms cvGs recCls fe).env := by
  unfold classFeROvl classFeR
  rw [consBlockRecsBareF_eq_pushAll, env_overlay_pushAll fe h]

/-- The cached operations read their index through `find?` alone. -/
theorem sharedOpsC_congr {cfg : CoreConfig} {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    sharedOpsC cfg.mode fe₁ = sharedOpsC cfg.mode fe₂ := by
  unfold sharedOpsC opI opW opB opS
  simp only [knotI_congr hfe htb]

/-- The resolution guard reads the index through `find?` alone. -/
theorem constsResolveF_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?) :
    ∀ e : Expr, e.constsResolveF fe₁ = e.constsResolveF fe₂
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) | .lit (.strVal _) | .lit (.byteArrayVal _) | .const _ _ => by
    simp only [Expr.constsResolveF, hfe]
  | .fvar _ ty => by simp only [Expr.constsResolveF, constsResolveF_congr hfe ty]
  | .app f a => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe f, constsResolveF_congr hfe a]
  | .lam ty b | .forallE ty b => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe ty, constsResolveF_congr hfe b]
  | .letE ty v b => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe ty, constsResolveF_congr hfe v,
      constsResolveF_congr hfe b]
  | .proj s _ e => by simp only [Expr.constsResolveF, hfe, constsResolveF_congr hfe e]

/-- The stored recursors' check (task #431) reads its index through
`find?` and `env` alone. -/
theorem streamRecsCheck_congr {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    {ops : CheckerOps m} {fe₁ fe₂ : FEnv}
    (hfe : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env) :
    streamRecsCheck ops fe₁ = streamRecsCheck ops fe₂ := by
  have hrules : ∀ rec lps rP rs gs, streamRulesCheck ops fe₁ rec lps rP rs gs
      = streamRulesCheck ops fe₂ rec lps rP rs gs := by
    intro rec lps rP rs
    induction rs with
    | nil => intro gs; cases gs <;> rfl
    | cons r rs ih =>
      intro gs
      cases gs with
      | nil => rfl
      | cons g gs => simp only [streamRulesCheck, ruleAgree, constsResolveF_congr hfe, henv, ih]
  funext recs
  induction recs with
  | nil => funext out; cases out <;> rfl
  | cons rc rcs ih =>
    funext out
    cases out with
    | nil => rfl
    | cons g gs =>
      simp only [streamRecsCheck, streamRecCheck, streamRecCompare, recTyCheck,
        constsResolveF_congr hfe, henv, hrules, ih]

/-! ## The rule stage reads `feR` through `constsResolveF` and `env` -/

section RulesCongr

variable {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
  {ops : CheckerOps m} {feT feR₁ feR₂ : FEnv}

theorem classRuleOk_congrR (hres : Expr.constsResolveF feR₁ = Expr.constsResolveF feR₂)
    (henv : feR₁.env = feR₂.env) (cvR : ConstantVal) (n : Nat) (gen : Expr) :
    classRuleOk ops feT feR₁ cvR n gen = classRuleOk ops feT feR₂ cvR n gen := by
  unfold classRuleOk classRuleCheck
  rw [hres, henv]

theorem classRulesOk_congrR (hres : Expr.constsResolveF feR₁ = Expr.constsResolveF feR₂)
    (henv : feR₁.env = feR₂.env) (g : ClassGen) (recOf : Nat → Option Name)
    (cvR : ConstantVal) (c : Nat) :
    ∀ xs, classRulesOk ops feT feR₁ g recOf cvR c xs
      = classRulesOk ops feT feR₂ g recOf cvR c xs
  | [] => rfl
  | x :: xs => by
    simp only [classRulesOk, classRuleOk_congrR hres henv,
      classRulesOk_congrR hres henv g recOf cvR c xs]

theorem classRecsRulesOk_congrR (hres : Expr.constsResolveF feR₁ = Expr.constsResolveF feR₂)
    (henv : feR₁.env = feR₂.env) (g : ClassGen) (recOf : Nat → Option Name) :
    ∀ cvs cs, classRecsRulesOk ops feT feR₁ g recOf cvs cs
      = classRecsRulesOk ops feT feR₂ g recOf cvs cs
  | cvG :: cvs, c :: cs => by
    simp only [classRecsRulesOk, classRulesOk_congrR hres henv,
      classRecsRulesOk_congrR hres henv g recOf cvs cs]
  | [], _ => by simp only [classRecsRulesOk]
  | _ :: _, [] => by simp only [classRecsRulesOk]

end RulesCongr

/-! ## The cached stage -/

variable (cfg : CoreConfig)

/-- `sharedOpsRuleR` reads `fe` only through `find?` and `findTable?`. -/
theorem sharedOpsRuleR_congr {fe₁ fe₂ : FEnv} (hfe : fe₁.find? = fe₂.find?)
    (htb : fe₁.findTable? = fe₂.findTable?) :
    sharedOpsRuleR cfg.mode fe₁ = sharedOpsRuleR cfg.mode fe₂ := by
  unfold sharedOpsRuleR sharedOpsC opI opW opB opS
  simp only [knotI_congr hfe htb]

/-- **The rule stage at the overlay is the rule stage at the pushes**,
at the cached operations, on an environment without an overlay. -/
theorem classRecsRulesOk_classFeROvl {fe : FEnv} (h : fe.ovl = []) (p : BlockShape)
    (Ms : List TargetMajor) (cvGs : List ConstantVal) (recCls : List Nat)
    (g : ClassGen) (recOf : Nat → Option Name) :
    classRecsRulesOk (sharedOpsRuleR cfg.mode (classFeROvl p Ms cvGs recCls fe))
        fe (classFeROvl p Ms cvGs recCls fe) g recOf cvGs recCls
      = classRecsRulesOk (sharedOpsRuleR cfg.mode (classFeR p Ms cvGs recCls fe))
        fe (classFeR p Ms cvGs recCls fe) g recOf cvGs recCls := by
  have hfind := classFeROvl_find? h p Ms cvGs recCls
  rw [sharedOpsRuleR_congr cfg hfind (classFeROvl_findTable? h p Ms cvGs recCls)]
  exact classRecsRulesOk_congrR (funext (constsResolveF_congr hfind))
    (classFeROvl_env h p Ms cvGs recCls) g recOf cvGs recCls

/-! ## The stored recursors' pushes -/

end ConLeche.Cached
