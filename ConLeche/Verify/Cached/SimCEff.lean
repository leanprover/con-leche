module

import ConLeche.Verify.EnvBound
import ConLeche.Verify.Level
public import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.Grind
public import Std.WP

public section

/-!
# Effect specs for the cached checker's state wrappers (task #163, batch 5)

One `Std.WP` triple (`…_spec`) per `ConLeche/Cached/StateC.lean`
wrapper the walks call, stated over the program's own arguments (an
argument the program does not determine would stay a metavariable in
`vcgen`'s instantiation).

The pure wrappers are `CEff.pure` at the commutation spec (`OpsC.lean`)
of the underlying `Expr` operation.  The persistent memos — the
bulk-instantiation cache (`instListM`), the level memo (`isEquivLM`) and
the lazy stored-constant caches (`constTyAtM`/`constValAtM`/
`ruleBodyAtM`) — are proved by `vcgen` and `grind` from hit and insert
lemmas against the matching `CSOK` clause; a lazy cache's spec at a
stored entry (`…_spec_of_find`) is read at the walks' named lookups
(`constTyOf`, `constValAt?`, `ruleBodyOf`).  The memo keys are lawful
(`LawfulBEq`), so a colliding key is the inserted one
(`HashMap.insert_backed`, `SimC.lean`).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche
open Expr Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool}

variable {env : Env}

/-! ## The pure syntactic wrappers

Each a `pure` of the cached operation, so each triple is `CEff.pure` at
the operation's commutation spec (`OpsC.lean`), stated over the
program's own arguments. -/

section Effects

variable {s₀ : CState}

theorem inst1M_spec (hs : CSOK mode eager env s₀) (e v : Expr) (d : Nat) :
    ⦃fun s => s = s₀⦄ inst1M e v d
    ⦃fun r s' => CSOK mode eager env s' ∧ r = e.instantiate1 v d; ⊤⦄ :=
  CEff.triple (CEff.pure hs (by show _ = _; rw [instantiate1C_spec (d := d)]))

theorem instListRevM_spec (hs : CSOK mode eager env s₀) (e : Expr) (vs : Array Expr) (d : Nat) :
    ⦃fun s => s = s₀⦄ instListRevM e vs d
    ⦃fun r s' => CSOK mode eager env s' ∧ r = e.instantiateList vs.toList.reverse d; ⊤⦄ :=
  CEff.triple (CEff.pure hs (by show _ = _; rw [instantiateRev_spec (d := d)]))

theorem abstractRangeM_spec (hs : CSOK mode eager env s₀) (e : Expr) (d k : Nat) :
    ⦃fun s => s = s₀⦄ abstractRangeM e d k
    ⦃fun r s' => CSOK mode eager env s' ∧ r = e.abstractRange d k; ⊤⦄ :=
  CEff.triple (CEff.pure hs (by show _ = _; rw [abstractRangeC_spec (d := d) (k := k) (c := 0)]))

theorem piResidualM_spec (hs : CSOK mode eager env s₀) (e : Expr) (args : List Expr) :
    ⦃fun s => s = s₀⦄ piResidualM e args
    ⦃fun o s' => CSOK mode eager env s' ∧ o = piResidual e args; ⊤⦄ := by
  refine triple_iff_run.mpr fun o s' hr => ?_
  obtain ⟨hs', h⟩ := (CEff.pure hs (piResidual_spec (e := e) (args := args)) :
    CEff mode eager env s₀ (fun o => OptEr o (piResidual e args)) (piResidualM e args)) o s' hr
  refine ⟨hs', ?_⟩
  revert h
  cases o <;> cases piResidual e args <;> simp [OptEr]

end Effects

/-! ## The persistent level memo

`isEquivLM` restated with `get`/`set` (`isEquivLM_eq`) so that `vcgen`
splits it; the `eqvC` memo's entries are the spec verdicts. -/

section LevelEffects

variable {s₀ : CState}

/-- Insert the spec verdict into the `isEquiv` cache. -/
theorem CSOK.withEqv {s : CState} (hs : CSOK mode eager env s) (l r : Level) :
    CSOK mode eager env { s with eqvC := s.eqvC.insert (l, r) (Level.isEquiv l r) } :=
  { hs with
    eqv := fun l' r' => HashMap.insert_backed (P := fun k b => Level.isEquiv k.1 k.2 = b)
      (i := (l, r)) (fun k v => hs.eqv k.1 k.2 v) rfl (l', r') }

/-- An `isEquiv` cache hit is the spec verdict. -/
theorem CSOK.eqv_hit {s : CState} (hs : CSOK mode eager env s) {l r : Level}
    (hne : s.eqvC[(l, r)]? ≠ none) : s.eqvC[(l, r)]? = some (Level.isEquiv l r) := by
  obtain ⟨b, hl⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hl, hs.eqv l r b hl]
grind_pattern [conleche_grind] CSOK.eqv_hit => CSOK mode eager env s, s.eqvC[(l, r)]?

/-- `isEquivLM` with its state accesses as `get`/`set`. -/
theorem isEquivLM_eq (l r : Level) :
    isEquivLM l r =
      (if l == r then pure true else do
        let s ← get
        match s.eqvC[(l, r)]? with
        | some b => pure b
        | none =>
          set { s with eqvC := s.eqvC.insert (l, r) (Level.isEquiv l r) }
          pure (Level.isEquiv l r)) := by
  rw [isEquivLM]
  split
  · rfl
  · funext s
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.bind]
    cases s.eqvC[(l, r)]? <;> rfl

/-- The `isEquiv` result cache: a hit is certified by the `eqvC`
clause, a miss runs the spec. -/
theorem isEquivLM_spec (hs : CSOK mode eager env s₀) (l r : Level) :
    ⦃fun s => s = s₀⦄ isEquivLM l r
    ⦃fun ob s' => CSOK mode eager env s' ∧ ob = Level.isEquiv l r; ⊤⦄ := by
  sym only [conleche_grind, Level.isEquiv_of_beq, CSOK.withEqv] =>
    vcgen [isEquivLM_eq] <;> finish

/-- `Level.isEquivList`'s step as the cached twin branches. -/
theorem isEquivList_cons (l r : Level) (ls rs : List Level) :
    Level.isEquivList (l :: ls) (r :: rs) =
      if Level.isEquiv l r then Level.isEquivList ls rs else false := by
  rw [Level.isEquivList]
  cases Level.isEquiv l r <;> rfl

/-- Pointwise `isEquivLM`. -/
theorem isEquivListLM_spec :
    ∀ {ls rs : List Level} {s₀ : CState}, CSOK mode eager env s₀ →
      ⦃fun s => s = s₀⦄ isEquivListLM ls rs
      ⦃fun ob s' => CSOK mode eager env s' ∧ ob = Level.isEquivList ls rs; ⊤⦄ := by
  intro ls
  induction ls with
  | nil =>
    intro rs
    cases rs with
    | nil =>
      intro _ _
      sym only [conleche_grind, Level.isEquivList] => vcgen [isEquivListLM] <;> finish
    | cons _ _ =>
      intro _ _
      sym only [conleche_grind, Level.isEquivList] => vcgen [isEquivListLM.eq_def] <;> finish
  | cons l ls ihL =>
    intro rs
    cases rs with
    | nil =>
      intro _ _
      sym only [conleche_grind, Level.isEquivList] => vcgen [isEquivListLM.eq_def] <;> finish
    | cons r rs =>
      intro _ hs
      sym only [conleche_grind, isEquivList_cons] =>
        vcgen [isEquivListLM, isEquivLM_spec hs, ihL] <;>
          finish

end LevelEffects

/-! ## The persistent bulk-instantiation memo

A hit is *exact*: the stored key is the query key (`Expr`, `List` and
the tuple are lawful), and the entry is the spec value by the `instC`
clause.  The overflow branch inserts into the empty table instead. -/

section InstMemo

variable {s₀ : CState}

/-- `instListM` with its state accesses as `get`/`set`. -/
theorem instListM_eq (e : Expr) (vs : List Expr) (d : Nat) :
    instListM e vs d =
      (if e.bvarB ≤ d then pure e else do
        let s ← get
        match s.instC[(e, vs, d)]? with
        | some r => pure r
        | none =>
          set { s with instC := ((if s.instC.size < instCCapC then s.instC else {}).insert
            (e, vs, d) (Expr.instantiateListC e vs d)) }
          pure (Expr.instantiateListC e vs d)) := by
  unfold instListM
  split
  · rfl
  · funext s
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.bind]
    cases s.instC[(e, vs, d)]? <;> rfl

theorem CSOK.instC_hit {s : CState} (hs : CSOK mode eager env s) {e : Expr} {vs : List Expr}
    {d : Nat} (hne : s.instC[(e, vs, d)]? ≠ none) :
    s.instC[(e, vs, d)]? = some (e.instantiateList vs d) := by
  obtain ⟨r, hl⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hl, hs.instC e vs d r hl]
grind_pattern [conleche_grind] CSOK.instC_hit => CSOK mode eager env s, s.instC[(e, vs, d)]?

/-- Inserting the computed instance into the (possibly emptied)
bulk-instantiation memo keeps the invariant. -/
theorem CSOK.instC_insert {s : CState} (hs : CSOK mode eager env s) (e : Expr) (vs : List Expr)
    (d : Nat) :
    CSOK mode eager env { s with instC := ((if s.instC.size < instCCapC then s.instC else {}).insert
      (e, vs, d) (Expr.instantiateListC e vs d)) } :=
  { hs with
    instC := fun k vs' d' => HashMap.insert_backed
      (P := fun k r => r = Expr.instantiateList k.1 k.2.1 k.2.2) (i := (e, vs, d))
      (fun k v h => by
        split at h
        · exact hs.instC k.1 k.2.1 k.2.2 v h
        · simp at h)
      Expr.instantiateListC_spec (k, vs', d') }

/-- Below the cursor's bound, instantiation is the identity. -/
theorem instantiateList_of_bvarB {e : Expr} {d : Nat} (h : e.bvarB ≤ d) (vs : List Expr) :
    e.instantiateList vs d = e :=
  Expr.instantiateList_eq_self (bvarB_le h)

/-- Bulk instantiation through the persistent memo. -/
theorem instListM_spec (hs : CSOK mode eager env s₀) (e : Expr) (vs : List Expr) (d : Nat) :
    ⦃fun s => s = s₀⦄ instListM e vs d
    ⦃fun r s' => CSOK mode eager env s' ∧ r = e.instantiateList vs d; ⊤⦄ := by
  sym only [conleche_grind, instantiateList_of_bvarB, Expr.instantiateListC_spec,
      CSOK.instC_insert] =>
    vcgen [instListM_eq] <;> finish

end InstMemo

/-! ## The lazy stored-constant caches

A hit is the spec value by the cache's `CSOK` clause at the environment
entry the caller found (`CSOK.constTy_hit` …, instantiated at that
entry in the `sym` list); a miss instantiates and inserts it. -/

section CacheFill

variable {s₀ : CState}

theorem CSOK.constTy_hit {s : CState} {n : Name} {us : List Level} {ci : ConstantInfo}
    (hfind : env.find? n = some ci) (hs : CSOK mode eager env s)
    (hne : s.constTyAt[(n, us)]? ≠ none) :
    s.constTyAt[(n, us)]? =
      some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  obtain ⟨i, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨ci', hfind', hrel⟩ := hs.constTy n us i hl
  rw [hfind] at hfind'; cases hfind'; rw [hl, hrel.erase]

theorem CSOK.constTy_insert {s : CState} {n : Name} {us : List Level} {ci : ConstantInfo}
    (hfind : env.find? n = some ci) (hs : CSOK mode eager env s) :
    CSOK mode eager env { s with constTyAt := (s.constTyAt.insert (n, us)
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)) } :=
  { hs with
    constTy := fun n' us' => HashMap.insert_backed
      (P := fun k i => ∃ ci, env.find? k.1 = some ci ∧
        RelC i (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams k.2))
      (i := (n, us)) (fun k v => hs.constTy k.1 k.2 v) ⟨ci, hfind, RelC.refl _⟩ (n', us') }

/-- The stored type of a constant at levels `us` (a dummy where there is
no constant). -/
@[expose] def constTyOf (env : Env) (n : Name) (us : List Level) : Expr :=
  match env.find? n with
  | some ci => ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us
  | none => .bvar 0

/-- `constTyAtM` under the index of `env`, at a stored constant: the
level-instantiated stored type. -/
theorem constTyAtM_spec (hs : CSOK mode eager env s₀) (nI n : Name) (us : List Level)
    (hfind : (env.find? n).isSome = true) :
    ⦃fun s => s = s₀⦄ constTyAtM (mkFEnv env) nI n us
    ⦃fun t s' => CSOK mode eager env s' ∧ t = constTyOf env n us; ⊤⦄ := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfind
  sym only [conleche_grind, constTyOf, CSOK.constTy_hit (mode := mode) (eager := eager) hci,
      CSOK.constTy_insert hci] =>
    vcgen [constTyAtM, instLevelParamsM] <;> finish

theorem CSOK.constVal_hit {s : CState} {n : Name} {us : List Level}
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) (hs : CSOK mode eager env s)
    (hne : s.constValAt[(n, us)]? ≠ none) :
    s.constValAt[(n, us)]? = some (v.instantiateLevelParams cv.levelParams us) := by
  obtain ⟨i, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨cv', v', hint', hfind', hrel⟩ := hs.constVal n us i hl
  rw [hfind] at hfind'; cases hfind'; rw [hl, hrel.erase]

theorem CSOK.constVal_insert {s : CState} {n : Name} {us : List Level}
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) (hs : CSOK mode eager env s) :
    CSOK mode eager env { s with constValAt := (s.constValAt.insert (n, us)
      (v.instantiateLevelParams cv.levelParams us)) } :=
  { hs with
    constVal := fun n' us' => HashMap.insert_backed
      (P := fun k i => ∃ cv v h, env.find? k.1 = some (.defnInfo cv v h) ∧
        RelC i (v.instantiateLevelParams cv.levelParams k.2))
      (i := (n, us)) (fun k v => hs.constVal k.1 k.2 v) ⟨cv, v, hint, hfind, RelC.refl _⟩
      (n', us') }

/-- `constValAtM` under the index of `env` (the head is a stored
definition). -/
theorem constValAtM_spec_of_find (hs : CSOK mode eager env s₀) {nI n : Name}
    {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) :
    ⦃fun s => s = s₀⦄ constValAtM (mkFEnv env) nI n us
    ⦃fun i s' => CSOK mode eager env s' ∧ i = v.instantiateLevelParams cv.levelParams us; ⊤⦄ := by
  sym only [conleche_grind,
      CSOK.constVal_hit (mode := mode) (eager := eager) hfind, CSOK.constVal_insert hfind] =>
    vcgen [constValAtM, instLevelParamsM] <;> finish

/-- The level-instantiated value of the stored definition `n`, where
there is one: what `constValAtM` answers. -/
@[expose] def constValAt? (env : Env) (n : Name) (us : List Level) : Option Expr :=
  match env.find? n with
  | some (.defnInfo cv v _) => some (v.instantiateLevelParams cv.levelParams us)
  | _ => none

/-- `constValAtM` answers the stored definition's instantiated value
(a run succeeds only at a stored definition: a hit is backed by the
invariant, a miss elsewhere throws). -/
theorem constValAtM_spec (hs : CSOK mode eager env s₀) (nI n : Name) (us : List Level) :
    ⦃fun s => s = s₀⦄ constValAtM (mkFEnv env) nI n us
    ⦃fun r s' => CSOK mode eager env s' ∧ constValAt? env n us = some r; ⊤⦄ := by
  refine triple_iff_run.mpr fun r s' hr => ?_
  have hdef : ∃ cv v h, env.find? n = some (.defnInfo cv v h) := by
    cases hl : s₀.constValAt[(n, us)]? with
    | some i =>
      obtain ⟨cv, v, h, hf, -⟩ := hs.constVal n us i hl
      exact ⟨cv, v, h, hf⟩
    | none =>
      -- a miss: off a stored definition the run throws
      cases hf : env.find? n with
      | some ci =>
        cases ci <;> first | exact ⟨_, _, _, rfl⟩ | (exfalso; revert hr; simp [constValAtM,
          bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind,
          pure, Except.pure, hl, mkFEnv_find?, hf] <;> exact fun h => nomatch h)
      | none =>
        exfalso; revert hr; simp [constValAtM, bind, StateT.bind, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, pure, Except.pure, hl,
          mkFEnv_find?, hf] <;> exact fun h => nomatch h
  obtain ⟨cv, v, h, hf⟩ := hdef
  obtain ⟨hs', hrel⟩ := triple_iff_run.mp (constValAtM_spec_of_find hs hf) r s' hr
  exact ⟨hs', by rw [constValAt?, hf, hrel]⟩

theorem CSOK.ruleBody_hit {s : CState} {c j : Name} {us : List Level}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == j) = some rl) (hs : CSOK mode eager env s)
    (hne : s.ruleBodyAt[(c, j, us)]? ≠ none) :
    s.ruleBodyAt[(c, j, us)]? = some (rl.foldedBody c cv.levelParams us rP) := by
  obtain ⟨i, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨cv', mI', rP', isK', rules', rl', hfind', hrl', hrel⟩ := hs.ruleBody c j us i hl
  rw [hfind] at hfind'; cases hfind'; rw [hrl] at hrl'; cases hrl'; rw [hl, hrel.erase]

theorem CSOK.ruleBody_insert {s : CState} {c j : Name} {us : List Level}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == j) = some rl) (hs : CSOK mode eager env s) :
    CSOK mode eager env { s with ruleBodyAt := (s.ruleBodyAt.insert (c, j, us)
      (rl.foldedBody c cv.levelParams us rP)) } :=
  { hs with
    ruleBody := fun c' j' us' => HashMap.insert_backed
      (P := fun k i => ∃ cv mI rP isK rules rl, env.find? k.1 = some (.recInfo cv mI rP isK rules) ∧
        rules.find? (fun r' => r'.ctor == k.2.1) = some rl ∧
        RelC i (rl.foldedBody k.1 cv.levelParams k.2.2 rP))
      (i := (c, j, us)) (fun k v => hs.ruleBody k.1 k.2.1 k.2.2 v)
      ⟨cv, mI, rP, isK, rules, rl, hfind, hrl, RelC.refl _⟩ (c', j', us') }

/-- `ruleBodyAtM` under the index of `env`. -/
theorem ruleBodyAtM_spec_of_find (hs : CSOK mode eager env s₀) {cI jI c j : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == j) = some rl) :
    ⦃fun s => s = s₀⦄ ruleBodyAtM (mkFEnv env) cI jI c j us
    ⦃fun i s' => CSOK mode eager env s' ∧
      i = rl.foldedBody c cv.levelParams us rP; ⊤⦄
        := by
  sym only [conleche_grind,
      CSOK.ruleBody_hit (mode := mode) (eager := eager) hfind hrl, CSOK.ruleBody_insert hfind hrl,
      Expr.foldPrefixC_eqP, RecRule.foldedBody] =>
    vcgen [ruleBodyAtM, instLevelParamsM] <;> finish

/-- The rule a recursor stores for constructor `cj` (the lookup's `fun`
named, so that two lookups at equal names are congruent). -/
@[expose] def findRule (rules : List RecRule) (cj : Name) : Option RecRule :=
  rules.find? (fun r' => r'.ctor == cj)

/-- A recursor's rule for constructor `j`, read for its ι step: the right-hand side's body
under its `rP + nfields` λs, at levels `us`. -/
@[expose] def ruleBodyOf (env : Env) (c j : Name) (us : List Level) : Option Expr :=
  match env.find? c with
  | some (.recInfo cv _ rP _ rules) =>
    match findRule rules j with
    | some rl => some (rl.foldedBody c cv.levelParams us rP)
    | none => none
  | _ => none

/-- `ruleBodyAtM` under the index of `env`, where the recursor stores a
rule for the constructor. -/
theorem ruleBodyAtM_spec (hs : CSOK mode eager env s₀) (cI jI c j : Name)
    (us : List Level) (hfind : (ruleBodyOf env c j us).isSome = true) :
    ⦃fun s => s = s₀⦄ ruleBodyAtM (mkFEnv env) cI jI c j us
    ⦃fun t s' => CSOK mode eager env s' ∧ some t = ruleBodyOf env c j us; ⊤⦄ := by
  refine triple_iff_run.mpr fun t s' hr => ?_
  unfold ruleBodyOf at hfind ⊢
  split at hfind
  · rename_i cv mI rP isK rules hc
    split at hfind
    · rename_i rl hrl
      obtain ⟨hs', h⟩ := triple_iff_run.mp (ruleBodyAtM_spec_of_find hs hc hrl) t s' hr
      exact ⟨hs', congrArg some h⟩
    · exact nomatch hfind
  · exact nomatch hfind

end CacheFill

end ConLeche.Cached
