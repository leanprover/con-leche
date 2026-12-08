module

public import ConLeche.Verify.PinCopy
import ConLeche.Verify.EnvWF

public section

/-!
# Two environments that differ in their basis constants' level names

A stream's pinned constants are stored at the level-parameter names the
stream declares.  `RenEnv env env'` says two environments hold the same
constants except that reserved ones may be different copies of their pin
(`PinCopy`).  The model tier carries its invariant across this relation
(`Model/BasisRename.lean`), which is what lets the basis stages be stated at
the pins' own names.  This file is the relation's syntactic half.
-/

namespace ConLeche.Verify

open ConLeche

/-! ## Renaming level parameters, positionally -/

/-- A renaming's result is one of the new names. -/
theorem subst_go_param_mem :
    ∀ {ks ps : List Name} {n : Name}, ks.length = ps.length → n ∈ ks →
      ∃ q ∈ ps, Level.subst.go ks (ps.map Level.param) n = .param q
  | k :: ks, p :: ps, n, hl, hn => by
    simp only [Level.subst.go, List.map_cons]
    by_cases h : k = n
    · exact ⟨p, List.mem_cons_self, by rw [ite_eq_left h]⟩
    · rw [ite_eq_right h]
      have hn' : n ∈ ks := by
        rcases List.mem_cons.mp hn with rfl | h'
        · exact absurd rfl h
        · exact h'
      obtain ⟨q, hq, he⟩ := subst_go_param_mem (Nat.succ.inj hl) hn'
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
  | [], _, _, _, hn => absurd hn List.not_mem_nil
  | _ :: _, [], _, hl, _ => nomatch hl

/-- A parameter the head does not name is the tail's business. -/
theorem subst_go_cons_ne {p q : Name} (hne : p ≠ q) (ps : List Name) (u : Level) (us : List Level) :
    Level.subst.go (p :: ps) (u :: us) q = Level.subst.go ps us q := by
  simp only [Level.subst.go]
  rw [ite_eq_right hne]

/-- **Renaming and then instantiating is instantiating**, at a parameter. -/
theorem subst_go_ren :
    ∀ {ks ps : List Name} {us : List Level} {n : Name}, ps.Nodup → ks.length = ps.length →
      us.length = ps.length → n ∈ ks →
      Level.subst ps us (Level.subst.go ks (ps.map Level.param) n) = Level.subst.go ks us n
  | k :: ks, p :: ps, u :: us, n, hnd, hl, hu, hn => by
    simp only [List.map_cons, Level.subst.go]
    by_cases h : k = n
    · rw [ite_eq_left h, ite_eq_left h]
      simp [Level.subst, Level.subst.go]
    · rw [ite_eq_right h, ite_eq_right h]
      have hn' : n ∈ ks := by
        rcases List.mem_cons.mp hn with rfl | h'
        · exact absurd rfl h
        · exact h'
      have hl' := Nat.succ.inj hl
      have hu' := Nat.succ.inj hu
      obtain ⟨hp, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨q, hq, he⟩ := subst_go_param_mem hl' hn'
      have ih := subst_go_ren (us := us) hnd' hl' hu' hn'
      rw [he] at ih ⊢
      simp only [Level.subst] at ih ⊢
      have hne : p ≠ q := fun h' => hp (h' ▸ hq)
      rw [subst_go_cons_ne hne]
      exact ih
  | [], _, _, _, _, _, _, hn => absurd hn List.not_mem_nil
  | _ :: _, [], _, _, _, hl, _, _ => nomatch hl
  | _ :: _, _ :: _, [], _, _, _, hu, _ => nomatch hu

theorem level_subst_ren {ks ps : List Name} {us : List Level} (hnd : ps.Nodup)
    (hl : ks.length = ps.length) (hu : us.length = ps.length) :
    ∀ l : Level, l.allParamsDefined ks = true →
      Level.subst ps us (Level.subst ks (ps.map Level.param) l) = Level.subst ks us l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih => intro h; simp only [Level.subst]; rw [ih h]
  | max a b iha ihb =>
    intro h
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst]; rw [iha h.1, ihb h.2]
  | imax a b iha ihb =>
    intro h
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst]; rw [iha h.1, ihb h.2]
  | param n =>
    intro h
    simp only [Level.allParamsDefined, List.contains_iff_mem] at h
    exact subst_go_ren hnd hl hu h

/-- **Renaming and then instantiating is instantiating.** -/
theorem inst_ren {ks ps : List Name} {us : List Level} (hnd : ps.Nodup)
    (hl : ks.length = ps.length) (hu : us.length = ps.length) :
    ∀ e : Expr, e.allLevelParamsDefined ks = true →
      (e.instantiateLevelParams ks (ps.map Level.param)).instantiateLevelParams ps us
        = e.instantiateLevelParams ks us := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | fvar i t ih => intro h; simp only [Expr.instantiateLevelParams]; rw [ih h]
  | sort u =>
    intro h
    simp only [Expr.instantiateLevelParams]
    rw [level_subst_ren hnd hl hu u h]
  | const n vs =>
    intro h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [Expr.instantiateLevelParams, List.map_map]
    congr 1
    exact List.map_congr_left fun v hv => level_subst_ren hnd hl hu v (h v hv)
  | app f a ihf iha =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams]; rw [ihf h.1, iha h.2]
  | lam t b iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams]; rw [iht h.1, ihb h.2]
  | forallE t b iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams]; rw [iht h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams]; rw [iht h.1.1, ihv h.1.2, ihb h.2]
  | lit l => intro _; rfl
  | proj s i e ih => intro h; simp only [Expr.instantiateLevelParams]; rw [ih h]

/-- Renamed parameters are the new names. -/
theorem level_defined_ren {ks ps : List Name} (hl : ks.length = ps.length) :
    ∀ l : Level, l.allParamsDefined ks = true →
      (Level.subst ks (ps.map Level.param) l).allParamsDefined ps = true := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih => intro h; exact ih h
  | max a b iha ihb =>
    intro h
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, Level.allParamsDefined, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | imax a b iha ihb =>
    intro h
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, Level.allParamsDefined, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | param n =>
    intro h
    simp only [Level.allParamsDefined, List.contains_iff_mem] at h
    obtain ⟨q, hq, he⟩ := subst_go_param_mem hl h
    simp only [Level.subst, he, Level.allParamsDefined, List.contains_iff_mem]
    exact hq

theorem expr_defined_ren {ks ps : List Name} (hl : ks.length = ps.length) :
    ∀ e : Expr, e.allLevelParamsDefined ks = true →
      (e.instantiateLevelParams ks (ps.map Level.param)).allLevelParamsDefined ps = true := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | fvar i t ih => intro h; exact ih h
  | sort u => intro h; exact level_defined_ren hl u h
  | const n vs =>
    intro h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, List.all_eq_true,
      List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    exact level_defined_ren hl v (h v hv)
  | app f a ihf iha =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | lit l => intro _; rfl
  | proj s i e ih => intro h; exact ih h

/-- **The valuation-level renaming**, at the list's names: reading the
parameter `ks[i]` at `ps[i]`, in an assignment that gives `ps[i]` the
instantiation's `us[i]`, is the instantiation at `ks[i]`. -/
theorem substFn_ren :
    ∀ {ks ps : List Name} {us : List Level} {ψ X : Name → Nat}, ps.Nodup →
      ks.length = ps.length → us.length = ps.length →
      (∀ q ∈ ps, X q = Level.substFn ψ ps us q) →
      ∀ p ∈ ks, Level.substFn X ks (ps.map Level.param) p = Level.substFn ψ ks us p
  | k :: ks, p' :: ps, u :: us, ψ, X, hnd, hl, hu, hX, p, hp => by
    simp only [List.map_cons, Level.substFn]
    by_cases h : k = p
    · rw [ite_eq_left h, ite_eq_left h]
      show X p' = _
      rw [hX p' List.mem_cons_self]
      simp [Level.substFn]
    · rw [ite_eq_right h, ite_eq_right h]
      have hp' : p ∈ ks := by
        rcases List.mem_cons.mp hp with rfl | h'
        · exact absurd rfl h
        · exact h'
      obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd
      refine substFn_ren hnd' (Nat.succ.inj hl) (Nat.succ.inj hu) (fun q hq => ?_) p hp'
      rw [hX q (List.mem_cons_of_mem _ hq)]
      have hq' : p' ≠ q := fun h' => hne (h' ▸ hq)
      simp only [Level.substFn]
      rw [ite_eq_right hq']
  | [], _, _, _, _, _, _, _, _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, [], _, _, _, _, hl, _, _, _, _ => nomatch hl
  | _ :: _, _ :: _, [], _, _, _, _, hu, _, _, _ => nomatch hu

/-! ## The relation -/

/-- **Two copies of one pin, in one form**: `Quot` and `Quot.sound` have two forms (the lifted
one of lean4#15023), every other pin one (`pinnedInfoAt_of_ne`). -/
@[expose] def PinPair (c c' : ConstantInfo) : Prop :=
  ∃ b, PinCopy c (pinnedInfoAt b c.name) ∧ PinCopy c' (pinnedInfoAt b c.name)

/-- **One constant, on both sides**: the same, or two copies of its pin, in one form. -/
@[expose] def ConstRen (c c' : ConstantInfo) : Prop :=
  c' = c ∨ (reservedBasisNames.contains c.name = true ∧ PinPair c c')

/-- `ConstRen`, position by position. -/
inductive ConstsRen : List ConstantInfo → List ConstantInfo → Prop where
  | nil : ConstsRen [] []
  | cons {c c' : ConstantInfo} {cs cs' : List ConstantInfo} :
      ConstRen c c' → ConstsRen cs cs' → ConstsRen (c :: cs) (c' :: cs')

/-- **The two environments' relation.** -/
structure RenEnv (env env' : Env) : Prop where
  consts : ConstsRen env.consts env'.consts
  tables : env'.tables = env.tables

/-- A copy's name is its pin's. -/
theorem atLps_name (ci : ConstantInfo) (ps : List Name) : (ci.atLps ps).name = ci.name := by
  cases ci <;> rfl

/-- A copy's common data is the pin's at the names. -/
theorem atLps_cv (ci : ConstantInfo) (ps : List Name) :
    (ci.atLps ps).toConstantVal = ci.toConstantVal.atLps ps := by
  cases ci <;> rfl

theorem pinnedInfo_name {n : Name} (h : reservedBasisNames.contains n = true) :
    (pinnedInfo n).name = n := by
  have hmem : n ∈ reservedBasisNames := by simpa using h
  simp only [reservedBasisNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

/-- What the pins are made of: no definition, and every rule plain or at
stored levels, one per parameter of its constructor, at the pin's own
parameters. -/
@[expose] def pinShapeOk : ConstantInfo → Bool
  | .recInfo cv _ _ _ rules => rules.all fun r =>
    (RecRule.rhs r).allLevelParamsDefined cv.levelParams &&
      (match RecRule.fire r with
        | .plain => true
        | .levels ls => ls.all (·.allParamsDefined cv.levelParams) &&
            ls.length == (pinnedInfo (RecRule.ctor r)).toConstantVal.levelParams.length
        | _ => false)
  | .defnInfo .. => false
  | _ => true

theorem pinnedInfo_wf {n : Name} (h : reservedBasisNames.contains n = true) :
    (pinnedInfo n).toConstantVal.type.allLevelParamsDefined
        (pinnedInfo n).toConstantVal.levelParams = true ∧ pinShapeOk (pinnedInfo n) = true := by
  have hmem : n ∈ reservedBasisNames := by simpa using h
  simp only [reservedBasisNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem PinCopy.name {c pin : ConstantInfo} (h : PinCopy c pin) : c.name = pin.name := by
  rw [h.1, atLps_name]

/-- Either form of a pin is stored under its name. -/
theorem pinnedInfoAt_name (b : Bool) {n : Name} (h : reservedBasisNames.contains n = true) :
    (pinnedInfoAt b n).name = n := by
  have hmem : n ∈ reservedBasisNames := by simpa using h
  simp only [reservedBasisNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases b <;> rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Either form of a pin is closed at its levels and of the pins' shape. -/
theorem pinnedInfoAt_wf (b : Bool) {n : Name} (h : reservedBasisNames.contains n = true) :
    (pinnedInfoAt b n).toConstantVal.type.allLevelParamsDefined
        (pinnedInfoAt b n).toConstantVal.levelParams = true ∧
      pinShapeOk (pinnedInfoAt b n) = true := by
  have hmem : n ∈ reservedBasisNames := by simpa using h
  simp only [reservedBasisNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases b <;> rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- The two sides of a pair are named alike. -/
theorem PinPair.name {c c' : ConstantInfo} (hr : reservedBasisNames.contains c.name = true)
    (h : PinPair c c') : c'.name = c.name := by
  obtain ⟨b, -, h'⟩ := h
  rw [h'.name, pinnedInfoAt_name b hr]

theorem PinPair.symm {c c' : ConstantInfo} (hr : reservedBasisNames.contains c.name = true)
    (h : PinPair c c') : PinPair c' c := by
  have hn := h.name hr
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨b, by rw [hn]; exact h2, by rw [hn]; exact h1⟩

/-- A pair, at the stored side's own name. -/
theorem PinPair.of_name {c c' : ConstantInfo} {n : Name} (hn : c.name = n)
    (h : ∃ b, PinCopy c (pinnedInfoAt b n) ∧ PinCopy c' (pinnedInfoAt b n)) : PinPair c c' := by
  subst hn; exact h

/-- Both sides of the relation name the same constant. -/
theorem ConstRen.name {c c' : ConstantInfo} (h : ConstRen c c') : c'.name = c.name := by
  rcases h with rfl | ⟨hr, hp⟩
  · rfl
  · exact hp.name hr

theorem ConstRen.symm {c c' : ConstantInfo} (h : ConstRen c c') : ConstRen c' c := by
  have hn := h.name
  rcases h with rfl | ⟨hr, hp⟩
  · exact .inl rfl
  · exact .inr ⟨by rw [hn]; exact hr, hp.symm hr⟩

/-- **The lookups correspond.** -/
theorem find_ren : ∀ {cs cs' : List ConstantInfo}, ConstsRen cs cs' → ∀ n,
    (cs.find? (·.name == n) = none ∧ cs'.find? (·.name == n) = none) ∨
    ∃ c c', cs.find? (·.name == n) = some c ∧ cs'.find? (·.name == n) = some c' ∧ ConstRen c c'
  | [], [], .nil, _ => .inl ⟨rfl, rfl⟩
  | c :: cs, c' :: cs', .cons hc ht, n => by
    simp only [List.find?_cons, ← hc.name]
    cases hb : (c'.name == n) with
    | true => exact .inr ⟨c, c', rfl, rfl, hc⟩
    | false => exact find_ren ht n

theorem RenEnv.find {env env' : Env} (h : RenEnv env env') (n : Name) :
    (env.find? n = none ∧ env'.find? n = none) ∨
    ∃ c c', env.find? n = some c ∧ env'.find? n = some c' ∧ ConstRen c c' :=
  find_ren h.consts n

/-- A name no pin holds keeps its lookup. -/
theorem RenEnv.find_nonres {env env' : Env} (h : RenEnv env env') {n : Name}
    (hn : reservedBasisNames.contains n = false) : env'.find? n = env.find? n := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]
    rcases hr with rfl | ⟨hres, -⟩
    · rfl
    · have hnm : c.name = n := by simpa using Env.find?_name h1
      rw [hnm, hn] at hres
      exact nomatch hres

/-- A level-free pin keeps its lookup. -/
theorem RenEnv.find_noLps {env env' : Env} (h : RenEnv env env') {n : Name}
    (hl : (pinnedInfo n).toConstantVal.levelParams = []) : env'.find? n = env.find? n := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]
    rcases hr with rfl | ⟨-, hp⟩
    · rfl
    · obtain ⟨b, h3, h4⟩ := hp
      have hnm : c.name = n := by simpa using Env.find?_name h1
      rw [hnm] at h3 h4
      have e3 : c.toConstantVal.levelParams = [] := List.eq_nil_of_length_eq_zero (by
        rw [h3.2.2, pinnedInfoAt_lps, hl]; rfl)
      have e4 : c'.toConstantVal.levelParams = [] := List.eq_nil_of_length_eq_zero (by
        rw [h4.2.2, pinnedInfoAt_lps, hl]; rfl)
      rw [h3.1, h4.1, e3, e4]

/-- **A copy of a pin, across the renaming**: the other side stores a copy of the same pin, in the
same form (`PinCopy.form_unique`). -/
theorem RenEnv.pinCopy {env env' : Env} (h : RenEnv env env') {n : Name} {c : ConstantInfo}
    {b : Bool} (hf : env.find? n = some c) (hc : PinCopy c (pinnedInfoAt b n)) :
    ∃ c', env'.find? n = some c' ∧ PinCopy c' (pinnedInfoAt b n) := by
  rcases h.find n with ⟨h1, -⟩ | ⟨c₀, c', h1, h2, hr⟩
  · rw [h1] at hf; exact nomatch hf
  · rw [h1] at hf
    obtain rfl := Option.some.inj hf
    refine ⟨c', h2, ?_⟩
    rcases hr with rfl | ⟨-, hp⟩
    · exact hc
    · obtain ⟨b', h3, h4⟩ := hp
      have hnm : c₀.name = n := by simpa using Env.find?_name h1
      rw [hnm] at h3 h4
      rw [PinCopy.form_unique hc h3]; exact h4

/-- Which names are stored is the same on both sides. -/
theorem RenEnv.isSome {env env' : Env} (h : RenEnv env env') (n : Name) :
    (env'.find? n).isSome = (env.find? n).isSome := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl

theorem RenEnv.constsResolve {env env' : Env} (h : RenEnv env env') :
    ∀ e : Expr, e.constsResolve env' = e.constsResolve env := by
  intro e
  induction e with
  | lit l => cases l <;> simp [Expr.constsResolve, h.isSome, strLitStored, byteLitStored,
      natLitStored]
  | bvar _ => rfl
  | sort _ => rfl
  | const n _ => simp [Expr.constsResolve, h.isSome]
  | fvar _ t ih => simpa [Expr.constsResolve] using ih
  | app f a ihf iha => simp [Expr.constsResolve, ihf, iha]
  | lam t b iht ihb => simp [Expr.constsResolve, iht, ihb]
  | forallE t b iht ihb => simp [Expr.constsResolve, iht, ihb]
  | letE t v b iht ihv ihb => simp [Expr.constsResolve, iht, ihv, ihb]
  | proj s i e ih => simp [Expr.constsResolve, h.isSome, ih]

theorem RenEnv.natLit {env env' : Env} (h : RenEnv env env') :
    natLitSupported env' = natLitSupported env := by
  simp only [natLitSupported, h.find_noLps (n := natName) rfl,
    h.find_noLps (n := natZeroName) rfl, h.find_noLps (n := natSuccName) rfl]

theorem RenEnv.findTable {env env' : Env} (h : RenEnv env env') (T : Name) :
    env'.findTable? T = env.findTable? T := by
  simp only [Env.findTable?, h.isSome, h.tables]

theorem RenEnv.findProj {env env' : Env} (h : RenEnv env env') (T : Name) (i : Nat) :
    env'.findProj? T i = env.findProj? T i := by
  simp only [Env.findProj?, h.findTable]

theorem RenEnv.byteLit {env env' : Env} (h : RenEnv env env') :
    byteLitSupported env' = byteLitSupported env := by
  simp only [byteLitSupported, h.natLit, h.find_nonres (n := byteArrayName) (by decide),
    h.find_nonres (n := byteArrayMkName) (by decide), h.find_nonres (n := arrayName) (by decide),
    h.find_nonres (n := arrayMkName) (by decide), h.find_nonres (n := uint8Name) (by decide),
    h.find_nonres (n := uint8OfNatName) (by decide), h.find_nonres (n := listName) (by decide),
    h.find_nonres (n := listNilName) (by decide), h.find_nonres (n := listConsName) (by decide)]

theorem RenEnv.strLit {env env' : Env} (h : RenEnv env env') :
    strLitSupported env' = strLitSupported env := by
  simp only [strLitSupported, h.byteLit, h.find_nonres (n := stringName) (by decide),
    h.find_nonres (n := stringOfByteArrayName) (by decide)]

/-! ## Copies of any constant

`RenEnv` relates two copies of a pin.  What the reading of a term needs of two environments is
less: every name stored on one side is stored on the other, at as many level parameters, the
other's distinct, and the literals and projections read alike (`CopyEnv`).  A compared
challenge's environment is one of these of its solution's (task #607), at no pin. -/

/-- **One constant on both sides, as the reading needs it**: the same, or as many level
parameters, the second's distinct. -/
@[expose] def LpsCopy (c c' : ConstantInfo) : Prop :=
  c' = c ∨ (c'.toConstantVal.levelParams.Nodup ∧
    c.toConstantVal.levelParams.length = c'.toConstantVal.levelParams.length)

/-- **Two environments a term reads alike in**, up to the level-parameter names of their
constants. -/
structure CopyEnv (env env' : Env) : Prop where
  find : ∀ n, (env.find? n = none ∧ env'.find? n = none) ∨
    ∃ c c', env.find? n = some c ∧ env'.find? n = some c' ∧ LpsCopy c c'
  natLit : natLitSupported env' = natLitSupported env
  strLit : strLitSupported env' = strLitSupported env
  findProj : ∀ (T : Name) (i : Nat), env'.findProj? T i = env.findProj? T i

theorem ConstRen.lpsCopy {c c' : ConstantInfo} (h : ConstRen c c') : LpsCopy c c' := by
  rcases h with rfl | ⟨-, hp⟩
  · exact .inl rfl
  · obtain ⟨_, h1, h2⟩ := hp
    exact .inr ⟨h2.2.1, by rw [h1.2.2, h2.2.2]⟩

/-- Two copies of the pins are copies in the reading's sense. -/
theorem RenEnv.copy {env env' : Env} (h : RenEnv env env') : CopyEnv env env' where
  find n := by
    rcases h.find n with h1 | ⟨c, c', h1, h2, hr⟩
    · exact .inl h1
    · exact .inr ⟨c, c', h1, h2, hr.lpsCopy⟩
  natLit := h.natLit
  strLit := h.strLit
  findProj := h.findProj

/-! ### The literals' constants, at their level-parameter counts -/

theorem natZeroOk_len {o : Option ConstantInfo} (h : natZeroOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some (.ctorInfo cv _ _ _), h =>
    simp only [natZeroOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [ConstantInfo.toConstantVal, h.1]⟩

theorem natSuccOk_len {o : Option ConstantInfo} (h : natSuccOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some (.ctorInfo cv _ _ _), h =>
    simp only [natSuccOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [ConstantInfo.toConstantVal, h.1]⟩

theorem stringOfByteArrayTyOk_len {o : Option ConstantInfo}
    (h : stringOfByteArrayTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [stringOfByteArrayTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

theorem isValidUTF8TyOk_len {o : Option ConstantInfo} (h : isValidUTF8TyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [isValidUTF8TyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

theorem byteArrayTyOk_len {o : Option ConstantInfo} (h : byteArrayTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [byteArrayTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

theorem byteArrayMkTyOk_len {o : Option ConstantInfo} (h : byteArrayMkTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [byteArrayMkTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

theorem uint8TyOk_len {o : Option ConstantInfo} (h : uint8TyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [uint8TyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

theorem uint8OfNatTyOk_len {o : Option ConstantInfo} (h : uint8OfNatTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [uint8OfNatTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

theorem listNilTyOk_len {o : Option ConstantInfo} (h : listNilTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 1 := by
  match o, h with
  | some c, h =>
    refine ⟨c, rfl, ?_⟩
    unfold listNilTyOk at h
    split at h
    · split at h
      · simp_all
      · exact nomatch h
    · exact nomatch h

theorem listConsTyOk_len {o : Option ConstantInfo} (h : listConsTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 1 := by
  match o, h with
  | some c, h =>
    refine ⟨c, rfl, ?_⟩
    unfold listConsTyOk at h
    split at h
    · split at h
      · simp_all
      · exact nomatch h
    · exact nomatch h

end ConLeche.Verify
