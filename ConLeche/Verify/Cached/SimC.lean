module

public import ConLeche.Verify.Cached.LoopInv
public import ConLeche.Verify.Cached.OpsC
public import ConLeche.Verify.Deep

public section

/-!
# The cached-core faithfulness kit (task #163, batch 5)

The relation and combinators for proving that the cached clone core
(`ConLeche/Cached/CoreC.lean`) simulates the pure knot (`pureFns`).  The
cached and pure sides are *the same terms*, so the value relation is
equality.

The walks themselves are `Std.WP` triples (`Grind.lean`); `SimC`
is what a triple says about one run (`triple_iff_run`,
`SimC.of_triple`), the form the knot (`SSimC`), the binder loops' tail
compositions and the driver's run theorems consume, with the few
run-level combinators they use (`SimC.pure`, `SimC.throw`, `SimC.wp`,
`SimC.wr`).

* `CSOK cfg eager env s` — the cached-state invariant, in two parts, and the limit on the size of
  `Nat` numerals the state runs at (`cfg.maxNatSize`, which is the pure run's):
  - `PureTablesOK env s`: the tables that memoise pure functions of
    terms, levels and the environment hold their functions' values.
    `PureFill env s s'` is what a reader of these tables does to the
    state: it may add right entries to them and changes nothing else;
  - `KnotMemosOK mode eager env s`: every entry of the knot's memos is
    backed by a pure run, valid at every depth at which the key is well
    scoped, and the loops' tables are right (`LoopOK`).
* `SimC mode eager env s₀ P c p` — a successful cached run of `c` from `s₀`
  preserves `CSOK` and produces a value `P`-related to a successful run
  of the pure computation `p`.

The value relation is **state-free**.  Memo clauses assert facts that
are a **function of the key** — a `beq` collision pins the stored key
to the query (`beq_sound`, i.e. `eq_of_beq`).
-/

namespace ConLeche.Cached

open ConLeche
open Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env}

/-! ## Lawful keys

The memo tables of `CState` are keyed by `Expr`, `Level`, `Name` and
tuples/lists of those.  `Erase.lean` supplies the `Expr` instances and
`OpsC.lean` the `Expr × β` products; everything else is `LawfulBEq`
(all keys are `DecidableEq`-derived) except *lists of `Expr`*, which
inherit the component instances the same way products do. -/

section ProdKey

private theorem prod_beq {α β : Type} [BEq α] [BEq β] (a c : α) (b d : β) :
    ((a, b) == (c, d)) = ((a == c) && (b == d)) := rfl

private theorem prod_hash {α β : Type} [Hashable α] [Hashable β] (a : α)
    (b : β) : hash (a, b) = mixHash (hash a) (hash b) := rfl

instance {α β : Type} [BEq α] [BEq β] [EquivBEq α] [EquivBEq β] :
    EquivBEq (α × β) where
  symm := by
    intro p q h
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    rw [prod_beq, Bool.and_eq_true] at h
    rw [prod_beq, Bool.and_eq_true]
    exact ⟨BEq.symm h.1, BEq.symm h.2⟩
  trans := by
    intro p q t h₁ h₂
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    obtain ⟨e, f⟩ := t
    rw [prod_beq, Bool.and_eq_true] at h₁ h₂
    rw [prod_beq, Bool.and_eq_true]
    exact ⟨BEq.trans h₁.1 h₂.1, BEq.trans h₁.2 h₂.2⟩
  rfl := by
    intro p
    obtain ⟨a, b⟩ := p
    rw [prod_beq, Bool.and_eq_true]
    exact ⟨BEq.refl a, BEq.refl b⟩

instance {α β : Type} [BEq α] [Hashable α] [BEq β] [Hashable β]
    [LawfulHashable α] [LawfulHashable β] : LawfulHashable (α × β) where
  hash_eq := by
    intro p q h
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    rw [prod_beq, Bool.and_eq_true] at h
    rw [prod_hash, prod_hash, LawfulHashable.hash_eq _ _ h.1,
      LawfulHashable.hash_eq _ _ h.2]

end ProdKey

section ListKey

variable {α : Type} [BEq α]

private theorem list_beq_cons {a b : α} {as bs : List α} :
    ((a :: as) == (b :: bs)) = (a == b && as == bs) := rfl

private theorem list_beq_nil_cons {b : α} {bs : List α} :
    (([] : List α) == (b :: bs)) = false := rfl

private theorem list_beq_cons_nil {a : α} {as : List α} :
    ((a :: as) == ([] : List α)) = false := rfl

variable [EquivBEq α]

instance : EquivBEq (List α) where
  symm := by
    intro a
    induction a with
    | nil =>
      intro b h
      cases b with
      | nil => rfl
      | cons y ys => rw [list_beq_nil_cons] at h; exact nomatch h
    | cons x xs ih =>
      intro b h
      cases b with
      | nil => rw [list_beq_cons_nil] at h; exact nomatch h
      | cons y ys =>
        rw [list_beq_cons, Bool.and_eq_true] at h ⊢
        exact ⟨BEq.symm h.1, ih h.2⟩
  trans := by
    intro a
    induction a with
    | nil =>
      intro b c h₁ h₂
      cases b with
      | nil => exact h₂
      | cons y ys => rw [list_beq_nil_cons] at h₁; exact nomatch h₁
    | cons x xs ih =>
      intro b c h₁ h₂
      cases b with
      | nil => rw [list_beq_cons_nil] at h₁; exact nomatch h₁
      | cons y ys =>
        cases c with
        | nil => rw [list_beq_cons_nil] at h₂; exact nomatch h₂
        | cons z zs =>
          rw [list_beq_cons, Bool.and_eq_true] at h₁ h₂ ⊢
          exact ⟨BEq.trans h₁.1 h₂.1, ih h₁.2 h₂.2⟩
  rfl := by
    intro a
    induction a with
    | nil => rfl
    | cons x xs ih =>
      rw [list_beq_cons, Bool.and_eq_true]
      exact ⟨BEq.refl x, ih⟩

omit [EquivBEq α] in
/-- `List`'s hash is a `foldl` of `mixHash`, so `BEq`-equal lists fold
to the same value from any seed. -/
private theorem list_hash_fold [Hashable α] [LawfulHashable α] :
    ∀ {a b : List α}, (a == b) = true → ∀ r : UInt64,
      List.foldl (fun r (x : α) => mixHash r (Hashable.hash x)) r a
        = List.foldl (fun r (x : α) => mixHash r (Hashable.hash x)) r b := by
  intro a
  induction a with
  | nil =>
    intro b h r
    cases b with
    | nil => rfl
    | cons y ys => rw [list_beq_nil_cons] at h; exact nomatch h
  | cons x xs ih =>
    intro b h r
    cases b with
    | nil => rw [list_beq_cons_nil] at h; exact nomatch h
    | cons y ys =>
      rw [list_beq_cons, Bool.and_eq_true] at h
      simp only [List.foldl_cons, LawfulHashable.hash_eq _ _ h.1]
      exact ih h.2 _

instance [Hashable α] [LawfulHashable α] : LawfulHashable (List α) where
  hash_eq := fun _ _ h => list_hash_fold h 7

end ListKey

/-- A memo whose entries all satisfy `P` keeps them so under the insert of
an entry satisfying `P`: with a lawful key equality a colliding key IS the
inserted one.  Every memo clause of the state invariant is such a `P`. -/
theorem HashMap.insert_backed {K V : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {P : K → V → Prop} {m : Std.HashMap K V} (hm : ∀ k v, m[k]? = some v → P k v)
    {i : K} {j : V} (hij : P i j) : ∀ k v, (m.insert i j)[k]? = some v → P k v := by
  intro k v h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hk; cases h; exact eq_of_beq hk ▸ hij
  · exact hm k v h

/-! ## The value relations -/

/-- The cached value relation: state-free **equality**.  The name marks
*which* side is which (the `DiscC*.lean` walks are written in it). -/
@[expose] def RelC (v' : Expr) (v : Expr) : Prop := v' = v

theorem RelC.erase {v' : Expr} {v : Expr} (h : RelC v' v) : v' = v := h

/-- Every expression is related to itself (there is one type). -/
theorem RelC.refl (x : Expr) : RelC x x := by rfl

/-! ## The state invariant

The memo clauses are *functions of their keys*, so a `beq` collision,
which pins the stored key to the query, preserves them. -/

/-- The level operations' table holds the operation's values.  This part
of the invariant is free of the environment: it is what a flush keeps
(`CState.flushed`). -/
structure LevelTablesOK (s : CState) : Prop where
  eqv : ∀ l r b, s.eqvC[(l, r)]? = some b → Level.isEquiv l r = b

/-- `e` unfolded and β-reduced at the head: what `unfoldDefinitionI` answers. -/
@[expose] def unfoldedBeta (env : Env) (e : Expr) : Option Expr := (unfoldDefinition env e).map Expr.headBeta

/-- **The tables of pure functions** hold the functions' values: the level
operations, the stored constants' types, values and rule bodies at a list
of levels, the stored definitions' bodies under their leading λs at a list of levels, and bulk
instantiation.  Nothing here speaks of the knot. -/
structure PureTablesOK (env : Env) (s : CState) : Prop extends levels : LevelTablesOK s where
  constTy : ∀ n us i, s.constTyAt[(n, us)]? = some i → ∃ ci,
    env.find? n = some ci ∧
    i = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us
  constVal : ∀ n us i, s.constValAt[(n, us)]? = some i → ∃ cv v h,
    env.find? n = some (.defnInfo cv v h) ∧
    i = v.instantiateLevelParams cv.levelParams us
  constBody : ∀ n us j b, s.constBodyAt[(n, us, j)]? = some b → ∃ cv v h,
    env.find? n = some (.defnInfo cv v h) ∧
    b = (v.instantiateLevelParams cv.levelParams us).lamBody j
  ruleBody : ∀ c j us i, s.ruleBodyAt[(c, j, us)]? = some i →
    ∃ cv mI rP isK rules rl,
    env.find? c = some (.recInfo cv mI rP isK rules) ∧
    rules.find? (fun r' => r'.ctor == j) = some rl ∧
    i = rl.foldedBody c cv.levelParams us rP
  instC : ∀ (k : Expr) (vs : List Expr) (d : Nat) (r : Expr),
    s.instC[(k, vs, d)]? = some r → r = k.instantiateList vs d

/-- One tower's memos are backed by runs at its flag `eager`: the six
entry points' memos and the loops' tables. -/
structure ModeMemosOK (cfg : CoreConfig) (eager : Bool) (env : Env) (mm : ModeMemos) : Prop where
  whnfCoreC : ∀ k v, mm.whnfCoreC[k]? = some v →
    ∀ d, (Expr.wscopedB d k) = true →
      whnfCore cfg eager env d k = .ok v
  /-- The cheap-projection head normalization's memo (`whnfCore` at
  `cheap_proj`, lane CHEAPPROJ). -/
  whnfCoreCheapC : ∀ k v, mm.whnfCoreCheapC[k]? = some v →
    ∀ d, (Expr.wscopedB d k) = true →
      whnfCore cfg eager env d k true = .ok v
  whnfC : ∀ k v, mm.whnfC[k]? = some v →
    ∀ d, (Expr.wscopedB d k) = true →
      whnf cfg eager env d k = .ok v
  inferC : ∀ k v, mm.inferC[k]? = some v →
    ∀ d, (Expr.wscopedB d k) = true →
      inferTypeCore cfg eager env d k = .ok v
  /-- The io memo's clause (task #172 B4, the task-#170 memo ruling):
  an entry is backed by an io-*slot* run — the WEAKER invariant, since
  the io slot witnesses fewer checks than `inferC`'s
  clause consumes.  A hit here never serves a full-infer query (the
  maps are separate), which is exactly what lets this clause be
  weaker. -/
  inferIOC : ∀ k v, mm.inferIOC[k]? = some v →
    ∀ d, (Expr.wscopedB d k) = true →
      inferTypeIO cfg eager env d k = .ok v
  defeqC : ∀ a b r, mm.defeqC[(a, b)]? = some r →
    ∀ d, (Expr.wscopedB d a) = true → (Expr.wscopedB d b) = true →
      isDefEqCore cfg eager env d a b = .ok r
  /-- The loops' tables (`ConLeche/Verify/Cached/LoopInv.lean`). -/
  loops : LoopOK cfg eager env mm.loops

/-- The empty set is backed everywhere. -/
theorem ModeMemosOK.empty {b : Bool} : ModeMemosOK cfg eager env { loops := { enabled := b } } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, .empty b⟩ <;> (intros; simp_all)

/-- **The knot's memos** are backed: the running tower's, which are the
state's own fields, and the stored ones of the eager tower (task #361),
by runs at `eager := true`, the flag the `defeqE` slot runs them at. -/
structure KnotMemosOK (cfg : CoreConfig) (eager : Bool) (env : Env) (s : CState) :
    Prop where
  plain : ModeMemosOK cfg eager env s.modeMemos
  eager : ModeMemosOK cfg true env s.eagerMemos

/-- **The cached-state invariant**: the tables of pure functions and the
knot's memos. -/
structure CSOK (cfg : CoreConfig) (eager : Bool) (env : Env) (s : CState) : Prop
    extends tables : PureTablesOK env s, knot : KnotMemosOK cfg eager env s where
  /-- the state runs at the limit on the size of `Nat` numerals that the pure run is at -/
  limit : s.maxNatSize = cfg.maxNatSize

/-- The loops' clause, at the state's own field. -/
theorem CSOK.loops {s : CState} (hs : CSOK cfg eager env s) : LoopOK cfg eager env s.loops :=
  hs.plain.loops

/-! ### Runs that touch the tables of pure functions alone -/

/-- **`s'` is `s` with the tables of pure functions filled further**: they
are right in `s'`, and the knot's memos and the settings are those of `s`. -/
structure PureFill (env : Env) (s s' : CState) : Prop where
  tables : PureTablesOK env s'
  modeMemos : s'.modeMemos = s.modeMemos
  eagerMemos : s'.eagerMemos = s.eagerMemos
  maxNatSize : s'.maxNatSize = s.maxNatSize

theorem PureFill.refl {s : CState} (h : PureTablesOK env s) : PureFill env s s := ⟨h, rfl, rfl, rfl⟩

theorem PureFill.trans {s₁ s₂ s₃ : CState} (h : PureFill env s₁ s₂) (h' : PureFill env s₂ s₃) :
    PureFill env s₁ s₃ :=
  ⟨h'.tables, h'.modeMemos.trans h.modeMemos, h'.eagerMemos.trans h.eagerMemos,
    h'.maxNatSize.trans h.maxNatSize⟩

theorem PureFill.loops {s s' : CState} (h : PureFill env s s') : s'.loops = s.loops :=
  congrArg ModeMemos.loops h.modeMemos

/-- Filling the tables of pure functions keeps the whole invariant. -/
theorem CSOK.fill {s s' : CState} (hs : CSOK cfg eager env s) (h : PureFill env s s') :
    CSOK cfg eager env s' :=
  ⟨h.tables, ⟨by rw [h.modeMemos]; exact hs.plain, by rw [h.eagerMemos]; exact hs.eager⟩,
    h.maxNatSize.trans hs.limit⟩

/-! ## Flush

`flushC` drops every environment-dependent table, so from the level
operations' tables it re-establishes the full invariant *for any
environment* — the transition lemma the declaration fold uses. -/

theorem flushC_run (s : CState) : flushC s = .ok ((), s.flushed) := rfl

/-- A declaration's fresh state, empty memos at its configuration. -/
theorem LevelTablesOK.fresh (cfg : Config) : LevelTablesOK (CState.init cfg) :=
  ⟨by intros; simp_all [CState.init]⟩

/-- Flushing keeps the level operations' tables. -/
theorem LevelTablesOK.flushed {s : CState} (hs : LevelTablesOK s) : LevelTablesOK s.flushed :=
  ⟨hs.eqv⟩

/-- After a flush the tables of pure functions are right for any
environment: the dropped ones are empty. -/
theorem PureTablesOK.of_flushed {env' : Env} {s : CState} (hs : LevelTablesOK s) :
    PureTablesOK env' s.flushed := by
  refine ⟨hs.flushed, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; simp_all [CState.flushed])

/-- **What a declaration's state keeps across its records**: the level operations' tables are
right, and it runs at the limit `lim` on the size of `Nat` numerals.  Flushing keeps both; a fresh
state has them, and every `CSOK` state does. -/
structure DeclStateOK (lim : Nat) (s : CState) : Prop extends levels : LevelTablesOK s where
  /-- the limit on the size of `Nat` numerals -/
  limit : s.maxNatSize = lim

/-- A declaration's fresh state is at its configuration's limit. -/
theorem DeclStateOK.fresh (cfg : Config) : DeclStateOK cfg.maxNatSize (CState.init cfg) :=
  ⟨.fresh cfg, rfl⟩

/-- Flushing keeps both. -/
theorem DeclStateOK.flushed {lim : Nat} {s : CState} (hs : DeclStateOK lim s) :
    DeclStateOK lim s.flushed :=
  ⟨hs.levels.flushed, hs.limit⟩

/-- An invariant state is one. -/
theorem CSOK.declState {s : CState} (hs : CSOK cfg eager env s) : DeclStateOK cfg.maxNatSize s :=
  ⟨hs.levels, hs.limit⟩

/-- After a flush the invariant holds for any environment: the knot's
memos are empty. -/
theorem flushC_csok {env' : Env} {s : CState} (hs : DeclStateOK cfg.maxNatSize s) :
    CSOK cfg eager env' s.flushed :=
  ⟨.of_flushed hs.levels, ⟨.empty, .empty⟩, hs.limit⟩

/-! ## The simulation relation -/

/-- A successful cached run from `s₀` preserves the invariant and its
value is `P`-related to the value of a successful pure run. -/
@[expose] def SimC (cfg : CoreConfig) (eager : Bool) (env : Env) (s₀ : CState) {β α : Type}
    (P : β → α → Prop) (c : CheckCM β) (p : CheckM α) : Prop :=
  ∀ v' s', c s₀ = .ok (v', s') →
    CSOK cfg eager env s' ∧ ∃ v, P v' v ∧ p = .ok v

/-! ## The eager tower's memos (tasks #353, #361)

`withEagerMemos` swaps the eager tower's stored memos in for the run
and back out after it.  The invariant follows the swap: the entered
state carries the invariant at `eager := true` (its six fields are the
stored set, backed there by `CSOK.eager`; its eager slot is empty), and
the left state takes its six fields from the caller's state and its
eager set — the run's six fields — from the run's state at
`eager := true`.  With the flag already set nothing moves. -/

/-- The entered state carries the invariant at the eager tower's flag. -/
theorem CSOK.enterEager {s : CState} (hs : CSOK cfg eager env s) :
    CSOK cfg true env (s.enterEager eager).2 := by
  cases eager with
  | true => exact hs
  | false =>
    exact ⟨⟨⟨hs.eqv⟩, hs.constTy, hs.constVal, hs.constBody, hs.ruleBody, hs.instC⟩,
      ⟨{ hs.eager with loops := hs.eager.loops.enabled _ }, .empty⟩, hs.limit⟩

/-- The left state: the caller's plain memos, the run's six fields as
the eager set, the run's tables of pure functions (with the flag already
set, the run's state as it is). -/
theorem CSOK.leaveEager {s₀ s₂ : CState} (hs₀ : CSOK cfg eager env s₀)
    (hs₂ : CSOK cfg true env s₂) :
    CSOK cfg eager env (s₂.leaveEager (s₀.enterEager eager).1) := by
  cases eager with
  | true => exact hs₂
  | false =>
    exact ⟨⟨⟨hs₂.eqv⟩, hs₂.constTy, hs₂.constVal, hs₂.constBody, hs₂.ruleBody, hs₂.instC⟩,
      ⟨hs₀.plain, hs₂.plain⟩, hs₂.limit⟩

/-- **A run on the eager tower's memos** simulates what the run
simulates at `eager := true`, from the caller's invariant at `eager`. -/
theorem SimC.eagerMemos {s₀ : CState} {β α : Type}
    {P : β → α → Prop} {x : CheckCM β} {p : CheckM α}
    (hs : CSOK cfg eager env s₀)
    (hx : ∀ {s₁ : CState}, CSOK cfg true env s₁ → SimC cfg true env s₁ P x p) :
    SimC cfg eager env s₀ P (withEagerMemos eager x) p := by
  intro v' s' (hr : withEagerMemos eager x s₀ = .ok (v', s'))
  have hrun : withEagerMemos eager x s₀ =
      (match x (s₀.enterEager eager).2 with
        | .ok (v, s₂) => .ok (v, s₂.leaveEager (s₀.enterEager eager).1)
        | .error e => .error e) := by
    simp only [withEagerMemos, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.pure, Except.bind]
    cases x (s₀.enterEager eager).2 <;> rfl
  rw [hrun] at hr
  cases hx₁ : x (s₀.enterEager eager).2 with
  | error err => rw [hx₁] at hr; exact nomatch hr
  | ok pr =>
    obtain ⟨v, s₂⟩ := pr
    rw [hx₁] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hs₂, w, hP, hF⟩ := hx hs.enterEager v s₂ hx₁
    exact ⟨hs.leaveEager hs₂, w, hP, hF⟩


/-- The result relation for expression-valued entry points: the cached
term is related to the pure value, well scoped at the ambient
depth. -/
@[expose] def RelEC (d : Nat) (v' : Expr) (v : Expr) : Prop :=
  RelC v' v ∧ Expr.WScoped d v

/-- The result relation for `Bool` and other data results. -/
@[expose] def RelVC {α : Type} (b a : α) : Prop := b = a

namespace SimC

variable {env : Env} {s₀ : CState}

protected theorem pure {β α : Type} {P : β → α → Prop}
    {b : β} {a : α} (hs : CSOK cfg eager env s₀) (h : P b a) :
    SimC cfg eager env s₀ P (pure b) (pure a) := by
  intro v' s' hr
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
  exact ⟨hs, a, h, rfl⟩

protected theorem throw {β α : Type} {P : β → α → Prop}
    {e : CheckError} {p : CheckM α} :
    SimC cfg eager env s₀ P (throw e) p := by
  intro v' s' hr
  exact nomatch hr

/-- Strengthen the value relation using the pure run's success. -/
protected theorem wp {β α : Type} {P Q : β → α → Prop}
    {c : CheckCM β} {p : CheckM α}
    (h : SimC cfg eager env s₀ P c p)
    (himp : ∀ v' v, P v' v → p = .ok v → Q v' v) :
    SimC cfg eager env s₀ Q c p := by
  intro v' s' hr
  obtain ⟨hs', v, hP, hp⟩ := h v' s' hr
  exact ⟨hs', v, himp v' v hP hp, hp⟩

/-- Weaken the pure side: any computation whose successful values
subsume `p`'s can replace it. -/
protected theorem wr {β α : Type} {P : β → α → Prop}
    {c : CheckCM β} {p q : CheckM α}
    (h : SimC cfg eager env s₀ P c p)
    (himp : ∀ v : α, p = .ok v → q = .ok v) :
    SimC cfg eager env s₀ P c q := by
  intro v' s' hr
  obtain ⟨hs', v, hP, hp⟩ := h v' s' hr
  exact ⟨hs', v, hP, himp v hp⟩

end SimC

end ConLeche.Cached
