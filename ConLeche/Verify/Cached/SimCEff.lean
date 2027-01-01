module

import ConLeche.Verify.EnvBound
import ConLeche.Verify.Level
import ConLeche.Verify.InstLevels
public import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.Grind
public import Std.WP

public section

/-!
# Effect specs for the cached checker's state wrappers (task #163, batch 5)

The `ConLeche/Cached/StateC.lean` wrappers the walks call, in two
families.

* The wrappers that do not touch the state are equations, `…M_eq`: the
  wrapper is `pure` of the `Expr` operation's value (`OpsC.lean`).
* The readers of the tables of pure functions — the level memo
  (`isEquivLM`), the bulk-instantiation memo (`instListM`) and the lazy
  stored-constant caches (`constTyAtM`/`constValAtM`/`ruleBodyAtM`) —
  have one `Std.WP` triple each (`…_spec`), stated over the program's
  own arguments (an argument the program does not determine would stay a
  metavariable in `vcgen`'s instantiation).  A reader asks for
  `PureTablesOK env s₀` alone and hands on `PureFill env s₀ s'`; a walk
  that carries `CSOK` gets both ends from `grind` (`Grind.lean` §8).
  Where its entry exists a reader does not throw, which the exception
  post `⊥` says (`triple_bot_iff_run`).

The triples are proved by `vcgen` and `grind` from hit and insert lemmas
against the matching `PureTablesOK` clause; a lazy cache's spec at a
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

variable {env : Env}

/-! ## The wrappers that do not touch the state -/

theorem inst1M_eq (e v : Expr) (d : Nat) : inst1M e v d = pure (e.instantiate1 v d) := by
  rw [inst1M, instantiate1C_spec]

theorem instListRevM_eq (e : Expr) (vs : Array Expr) (d : Nat) :
    instListRevM e vs d = pure (e.instantiateList vs.toList.reverse d) := by
  rw [instListRevM, instantiateRev_spec]

theorem abstract1M_eq (e : Expr) (d : Nat) : abstract1M e d = pure (e.abstract1 d) := by
  rw [abstract1M, abstract1C_spec]

theorem abstractRangeM_eq (e : Expr) (d k : Nat) :
    abstractRangeM e d k = pure (e.abstractRange d k) := by
  rw [abstractRangeM, abstractRangeC_spec]

theorem instSpineM_eq (args : List Expr) (t : Nat) (e : Expr) :
    instSpineM args t e = pure (e.instSpine args t) := by
  rw [instSpineM, instSpineC_spec]

theorem instLevelParamsM_eq (ks : List Name) (us : List Level) (e : Expr) :
    instLevelParamsM ks us e = pure (e.instantiateLevelParams ks us) := by
  rw [instLevelParamsM, instLevelParams_spec]

theorem piResidualM_eq (e : Expr) (args : List Expr) :
    piResidualM e args = pure (ConLeche.piResidual e args) := by
  have h := piResidual_spec (e := e) (args := args)
  rw [piResidualM]
  revert h
  cases Expr.piResidual e args <;> cases ConLeche.piResidual e args <;> simp +contextual [OptEr]

/-! ## The persistent level memo

`isEquivLM` restated with `get`/`set` (`isEquivLM_eq`) so that `vcgen`
splits it; the `eqvC` memo's entries are the spec verdicts. -/

section LevelEffects

variable {s₀ : CState}

/-- Insert the spec verdict into the `isEquiv` cache. -/
theorem PureTablesOK.eqv_insert {s : CState} (hs : PureTablesOK env s) (l r : Level) :
    PureFill env s { s with eqvC := s.eqvC.insert (l, r) (Level.isEquiv l r) } :=
  ⟨{ hs with
    eqv := fun l' r' => HashMap.insert_backed (P := fun k b => Level.isEquiv k.1 k.2 = b)
      (i := (l, r)) (fun k v => hs.eqv k.1 k.2 v) rfl (l', r') }, rfl, rfl, rfl⟩

/-- An `isEquiv` cache hit is the spec verdict. -/
theorem PureTablesOK.eqv_hit {s : CState} (hs : PureTablesOK env s) {l r : Level}
    (hne : s.eqvC[(l, r)]? ≠ none) : s.eqvC[(l, r)]? = some (Level.isEquiv l r) := by
  obtain ⟨b, hl⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hl, hs.eqv l r b hl]
grind_pattern [conleche_grind] PureTablesOK.eqv_hit => PureTablesOK env s, s.eqvC[(l, r)]?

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
theorem isEquivLM_spec (hs : PureTablesOK env s₀) (l r : Level) :
    ⦃fun s => s = s₀⦄ isEquivLM l r
    ⦃fun ob s' => PureFill env s₀ s' ∧ ob = Level.isEquiv l r; ⊥⦄ := by
  sym only [conleche_grind, Level.isEquiv_of_beq, PureTablesOK.eqv_insert, PureFill.refl] =>
    vcgen [isEquivLM_eq] <;> finish

/-- `Level.isEquivList`'s step as the cached twin branches. -/
theorem isEquivList_cons (l r : Level) (ls rs : List Level) :
    Level.isEquivList (l :: ls) (r :: rs) =
      if Level.isEquiv l r then Level.isEquivList ls rs else false := by
  rw [Level.isEquivList]
  cases Level.isEquiv l r <;> rfl

/-- Pointwise `isEquivLM`. -/
theorem isEquivListLM_spec :
    ∀ {ls rs : List Level} {s₀ : CState}, PureTablesOK env s₀ →
      ⦃fun s => s = s₀⦄ isEquivListLM ls rs
      ⦃fun ob s' => PureFill env s₀ s' ∧ ob = Level.isEquivList ls rs; ⊥⦄ := by
  intro ls
  induction ls with
  | nil =>
    intro rs
    cases rs with
    | nil =>
      intro _ _
      sym only [conleche_grind, Level.isEquivList, PureFill.refl] =>
        vcgen [isEquivListLM] <;> finish
    | cons _ _ =>
      intro _ _
      sym only [conleche_grind, Level.isEquivList, PureFill.refl] =>
        vcgen [isEquivListLM.eq_def] <;> finish
  | cons l ls ihL =>
    intro rs
    cases rs with
    | nil =>
      intro _ _
      sym only [conleche_grind, Level.isEquivList, PureFill.refl] =>
        vcgen [isEquivListLM.eq_def] <;> finish
    | cons r rs =>
      intro _ hs
      sym only [conleche_grind, isEquivList_cons, → PureFill.tables, → PureFill.trans] =>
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

theorem PureTablesOK.instC_hit {s : CState} (hs : PureTablesOK env s) {e : Expr} {vs : List Expr}
    {d : Nat} (hne : s.instC[(e, vs, d)]? ≠ none) :
    s.instC[(e, vs, d)]? = some (e.instantiateList vs d) := by
  obtain ⟨r, hl⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hl, hs.instC e vs d r hl]
grind_pattern [conleche_grind] PureTablesOK.instC_hit => PureTablesOK env s, s.instC[(e, vs, d)]?

/-- Insert the computed instance into the (possibly emptied)
bulk-instantiation memo. -/
theorem PureTablesOK.instC_insert {s : CState} (hs : PureTablesOK env s) (e : Expr)
    (vs : List Expr) (d : Nat) :
    PureFill env s { s with instC := ((if s.instC.size < instCCapC then s.instC else {}).insert
      (e, vs, d) (Expr.instantiateListC e vs d)) } :=
  ⟨{ hs with
    instC := fun k vs' d' => HashMap.insert_backed
      (P := fun k r => r = Expr.instantiateList k.1 k.2.1 k.2.2) (i := (e, vs, d))
      (fun k v h => by
        split at h
        · exact hs.instC k.1 k.2.1 k.2.2 v h
        · simp at h)
      Expr.instantiateListC_spec (k, vs', d') }, rfl, rfl, rfl⟩

/-- Below the cursor's bound, instantiation is the identity. -/
theorem instantiateList_of_bvarB {e : Expr} {d : Nat} (h : e.bvarB ≤ d) (vs : List Expr) :
    e.instantiateList vs d = e :=
  Expr.instantiateList_eq_self (bvarB_le h)

/-- Bulk instantiation through the persistent memo. -/
theorem instListM_spec (hs : PureTablesOK env s₀) (e : Expr) (vs : List Expr) (d : Nat) :
    ⦃fun s => s = s₀⦄ instListM e vs d
    ⦃fun r s' => PureFill env s₀ s' ∧ r = e.instantiateList vs d; ⊥⦄ := by
  sym only [conleche_grind, instantiateList_of_bvarB, Expr.instantiateListC_spec,
      PureTablesOK.instC_insert, PureFill.refl] =>
    vcgen [instListM_eq] <;> finish

end InstMemo

/-! ## The lazy stored-constant caches

A hit is the spec value by the cache's `PureTablesOK` clause at the environment
entry the caller found (`PureTablesOK.constTy_hit` …, instantiated at that
entry in the `sym` list); a miss instantiates and inserts it. -/

section CacheFill

variable {s₀ : CState}

theorem PureTablesOK.constTy_hit {s : CState} {n : Name} {us : List Level} {ci : ConstantInfo}
    (hfind : env.find? n = some ci) (hs : PureTablesOK env s)
    (hne : s.constTyAt[(n, us)]? ≠ none) :
    s.constTyAt[(n, us)]? =
      some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  obtain ⟨i, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨ci', hfind', rfl⟩ := hs.constTy n us i hl
  rw [hfind] at hfind'; cases hfind'; exact hl

theorem PureTablesOK.constTy_insert {s : CState} {n : Name} {us : List Level} {ci : ConstantInfo}
    (hfind : env.find? n = some ci) (hs : PureTablesOK env s) :
    PureFill env s { s with constTyAt := (s.constTyAt.insert (n, us)
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)) } :=
  ⟨{ hs with
    constTy := fun n' us' => HashMap.insert_backed
      (P := fun k i => ∃ ci, env.find? k.1 = some ci ∧
        i = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams k.2)
      (i := (n, us)) (fun k v => hs.constTy k.1 k.2 v) ⟨ci, hfind, rfl⟩ (n', us') }, rfl, rfl, rfl⟩

/-- The stored type of a constant at levels `us` (a dummy where there is
no constant). -/
@[expose] def constTyOf (env : Env) (n : Name) (us : List Level) : Expr :=
  match env.find? n with
  | some ci => ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us
  | none => .bvar 0

/-- `constTyAtM` under the index of `env`, at a stored constant: the
level-instantiated stored type. -/
theorem constTyAtM_spec (hs : PureTablesOK env s₀) (nI n : Name) (us : List Level)
    (hfind : (env.find? n).isSome = true) :
    ⦃fun s => s = s₀⦄ constTyAtM (mkFEnv env) nI n us
    ⦃fun t s' => PureFill env s₀ s' ∧ t = constTyOf env n us; ⊥⦄ := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfind
  sym only [conleche_grind, constTyOf, PureTablesOK.constTy_hit hci,
      PureTablesOK.constTy_insert hci, PureFill.refl] =>
    vcgen [constTyAtM, instLevelParamsM_eq] <;> finish

theorem PureTablesOK.constVal_hit {s : CState} {n : Name} {us : List Level}
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) (hs : PureTablesOK env s)
    (hne : s.constValAt[(n, us)]? ≠ none) :
    s.constValAt[(n, us)]? = some (v.instantiateLevelParams cv.levelParams us) := by
  obtain ⟨i, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨cv', v', hint', hfind', rfl⟩ := hs.constVal n us i hl
  rw [hfind] at hfind'; cases hfind'; exact hl

theorem PureTablesOK.constVal_insert {s : CState} {n : Name} {us : List Level}
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) (hs : PureTablesOK env s) :
    PureFill env s { s with constValAt := (s.constValAt.insert (n, us)
      (v.instantiateLevelParams cv.levelParams us)) } :=
  ⟨{ hs with
    constVal := fun n' us' => HashMap.insert_backed
      (P := fun k i => ∃ cv v h, env.find? k.1 = some (.defnInfo cv v h) ∧
        i = v.instantiateLevelParams cv.levelParams k.2)
      (i := (n, us)) (fun k v => hs.constVal k.1 k.2 v) ⟨cv, v, hint, hfind, rfl⟩
      (n', us') }, rfl, rfl, rfl⟩

/-- `constValAtM` under the index of `env` (the head is a stored
definition). -/
theorem constValAtM_spec_of_find (hs : PureTablesOK env s₀) {nI n : Name}
    {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) :
    ⦃fun s => s = s₀⦄ constValAtM (mkFEnv env) nI n us
    ⦃fun i s' => PureFill env s₀ s' ∧ i = v.instantiateLevelParams cv.levelParams us; ⊥⦄ := by
  sym only [conleche_grind,
      PureTablesOK.constVal_hit hfind, PureTablesOK.constVal_insert hfind, PureFill.refl] =>
    vcgen [constValAtM, instLevelParamsM_eq] <;> finish

/-- The level-instantiated value of the stored definition `n`, where
there is one: what `constValAtM` answers. -/
@[expose] def constValAt? (env : Env) (n : Name) (us : List Level) : Option Expr :=
  match env.find? n with
  | some (.defnInfo cv v _) => some (v.instantiateLevelParams cv.levelParams us)
  | _ => none

/-- `constValAtM` under the index of `env`, at a stored definition: the
level-instantiated stored value. -/
theorem constValAtM_spec (hs : PureTablesOK env s₀) (nI n : Name) (us : List Level)
    (hfind : (constValAt? env n us).isSome = true) :
    ⦃fun s => s = s₀⦄ constValAtM (mkFEnv env) nI n us
    ⦃fun r s' => PureFill env s₀ s' ∧ some r = constValAt? env n us; ⊥⦄ := by
  unfold constValAt? at hfind ⊢
  split at hfind
  · rename_i cv v hint hc
    simp only [Option.some.injEq]
    exact constValAtM_spec_of_find hs hc
  · exact nomatch hfind

theorem PureTablesOK.constBody_hit {s : CState} {n : Name} {us : List Level} {j : Nat}
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) (hs : PureTablesOK env s)
    (hne : s.constBodyAt[(n, us, j)]? ≠ none) :
    s.constBodyAt[(n, us, j)]? = some ((v.instantiateLevelParams cv.levelParams us).lamBody j) := by
  obtain ⟨b, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨cv', v', hint', hfind', rfl⟩ := hs.constBody n us j b hl
  rw [hfind] at hfind'; cases hfind'; exact hl

theorem PureTablesOK.constBody_insert {s : CState} {n : Name} {us : List Level} {j : Nat}
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) (hs : PureTablesOK env s) :
    PureFill env s { s with constBodyAt := (s.constBodyAt.insert (n, us, j)
      ((v.lamBody j).instantiateLevelParams cv.levelParams us)) } :=
  ⟨{ hs with
    constBody := fun n' us' j' => HashMap.insert_backed
      (P := fun k b => ∃ cv v h, env.find? k.1 = some (.defnInfo cv v h) ∧
        b = (v.instantiateLevelParams cv.levelParams k.2.1).lamBody k.2.2)
      (i := (n, us, j)) (fun k b => hs.constBody k.1 k.2.1 k.2.2 b)
      ⟨cv, v, hint, hfind, (Expr.lamBody_instantiateLevelParams _ _ j v).symm⟩
      (n', us', j') }, rfl, rfl, rfl⟩

/-- `constBodyAtM` under the index of `env` (the head is a stored definition). -/
theorem constBodyAtM_spec_of_find (hs : PureTablesOK env s₀) {n : Name} {us : List Level} (j : Nat)
    {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hfind : env.find? n = some (.defnInfo cv v hint)) :
    ⦃fun s => s = s₀⦄ constBodyAtM (mkFEnv env) n us j
    ⦃fun b s' => PureFill env s₀ s' ∧ b = (v.instantiateLevelParams cv.levelParams us).lamBody j; ⊥⦄ := by
  sym only [conleche_grind, Expr.lamBody_instantiateLevelParams,
      PureTablesOK.constBody_hit hfind, PureTablesOK.constBody_insert hfind, PureFill.refl] =>
    vcgen [constBodyAtM, instLevelParamsM_eq] <;> finish

/-- `constBodyAtM` under the index of `env`, at a stored definition: the body of the level-instantiated
stored value under `j` leading λs. -/
theorem constBodyAtM_spec (hs : PureTablesOK env s₀) (n : Name) (us : List Level) (j : Nat)
    (hfind : (constValAt? env n us).isSome = true) :
    ⦃fun s => s = s₀⦄ constBodyAtM (mkFEnv env) n us j
    ⦃fun b s' => PureFill env s₀ s' ∧ some b = (constValAt? env n us).map (Expr.lamBody j); ⊥⦄ := by
  unfold constValAt? at hfind ⊢
  split at hfind
  · rename_i cv v hint hc
    simp only [Option.map_some, Option.some.injEq]
    exact constBodyAtM_spec_of_find hs j hc
  · exact nomatch hfind

theorem PureTablesOK.ruleBody_hit {s : CState} {c j : Name} {us : List Level}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == j) = some rl) (hs : PureTablesOK env s)
    (hne : s.ruleBodyAt[(c, j, us)]? ≠ none) :
    s.ruleBodyAt[(c, j, us)]? = some (rl.foldedBody c cv.levelParams us rP) := by
  obtain ⟨i, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨cv', mI', rP', isK', rules', rl', hfind', hrl', rfl⟩ := hs.ruleBody c j us i hl
  rw [hfind] at hfind'; cases hfind'; rw [hrl] at hrl'; cases hrl'; exact hl

theorem PureTablesOK.ruleBody_insert {s : CState} {c j : Name} {us : List Level}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == j) = some rl) (hs : PureTablesOK env s) :
    PureFill env s { s with ruleBodyAt := (s.ruleBodyAt.insert (c, j, us)
      (rl.foldedBody c cv.levelParams us rP)) } :=
  ⟨{ hs with
    ruleBody := fun c' j' us' => HashMap.insert_backed
      (P := fun k i => ∃ cv mI rP isK rules rl, env.find? k.1 = some (.recInfo cv mI rP isK rules) ∧
        rules.find? (fun r' => r'.ctor == k.2.1) = some rl ∧
        i = rl.foldedBody k.1 cv.levelParams k.2.2 rP)
      (i := (c, j, us)) (fun k v => hs.ruleBody k.1 k.2.1 k.2.2 v)
      ⟨cv, mI, rP, isK, rules, rl, hfind, hrl, rfl⟩ (c', j', us') }, rfl, rfl, rfl⟩

/-- `ruleBodyAtM` under the index of `env`. -/
theorem ruleBodyAtM_spec_of_find (hs : PureTablesOK env s₀) {cI jI c j : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat}
    {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == j) = some rl) :
    ⦃fun s => s = s₀⦄ ruleBodyAtM (mkFEnv env) cI jI c j us
    ⦃fun i s' => PureFill env s₀ s' ∧ i = rl.foldedBody c cv.levelParams us rP; ⊥⦄ := by
  sym only [conleche_grind,
      PureTablesOK.ruleBody_hit hfind hrl, PureTablesOK.ruleBody_insert hfind hrl, PureFill.refl,
      Expr.foldPrefixC_eqP, RecRule.foldedBody] =>
    vcgen [ruleBodyAtM, instLevelParamsM_eq] <;> finish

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
theorem ruleBodyAtM_spec (hs : PureTablesOK env s₀) (cI jI c j : Name)
    (us : List Level) (hfind : (ruleBodyOf env c j us).isSome = true) :
    ⦃fun s => s = s₀⦄ ruleBodyAtM (mkFEnv env) cI jI c j us
    ⦃fun t s' => PureFill env s₀ s' ∧ some t = ruleBodyOf env c j us; ⊥⦄ := by
  unfold ruleBodyOf at hfind ⊢
  split at hfind
  · rename_i cv mI rP isK rules hc
    split at hfind
    · rename_i rl hrl
      simp only [Option.some.injEq]
      exact ruleBodyAtM_spec_of_find hs hc hrl
    · exact nomatch hfind
  · exact nomatch hfind

end CacheFill

end ConLeche.Cached
