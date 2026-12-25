module

public import ConLeche.Verify.Cached.SimC
public import ConLeche.Verify.Cached.GrindAttr
public import Std.WP
import ConLeche.Verify.EnvBound
import ConLeche.Verify.InstSpine
import ConLeche.Verify.InferLemmas

public section

/-!
# The cached simulation as `Std.WP` triples, and its `grind` vocabulary

A walk proof of the cached-to-pure simulation is

```lean
  sym only [conleche_grind, local facts…] =>
    vcgen [f, unfolding lemmas, callee specs…] <;> finish
```

`vcgen` runs in `grind`'s symbolic mode (`SymM`), generates the
verification conditions of the cached program `f` and internalizes
each one's hypotheses into the E-graph as it introduces them; `finish`
closes every condition in that same E-graph.  `only`: the project's set
(`@[conleche_grind]`, `GrindAttr.lean`) and nothing else.  This module
holds the vocabulary more than one walk uses; a walk module adds only
what is about its own walk (its arm equations, named blocks and
restatements, the scope facts of its own constructions).  The rules a
statement follows are those of `CLAUDE.md`'s "The cached simulation
proofs".

1. **Triples are statements about runs** (§1).  A walk is the triple
   `⦃fun s => s = s₀⦄ c ⦃fun v s' => CSOK mode eager env s' ∧ p = .ok v ∧ W v; FailsOnly Tot⦄`
   over a record `G` of pure entry points, under `Tot → Answers p`: where `Tot` does not hold
   it is partial correctness (the exception post `⊤`, `failsOnly_false`), where it does the
   cached run fails nowhere the pure side answers (completeness).  `triple_iff_run` reads
   it as "every successful run from `s₀` …", which is what the run-level
   consumers (the knot's `SimC`, the install and driver theorems) take.
   An operation that cannot throw has the exception post `⊥`, and
   `triple_bot_iff_run` reads its triple as "there is a run and …".
2. **The pure side's answer is an equation** (§2): `p = .ok v`, the
   `CheckM` computation `p` succeeds with `v`.  A post states the cached
   value AS the pure answer, never `∃ w, v = w ∧ p = .ok w`.  Three
   program equations evaluate the pure side's steps (`CheckM.ok_bind`,
   `CheckM.pure_eq`, `CheckM.pure_bind`).
3. **The triple forms of `SimC`** (§3): `SimC.triple`/
   `SimC.of_triple` at a value relation that is equality up to a side
   condition `W`, `SimC.tripleVC`/`SimC.of_tripleVC` at `RelVC` (plain
   equality).
4. **Scope side conditions as named predicates** (§4): `AllWS`, `OptWS`,
   `StepWS` and the generic `ListAll` over a named element predicate,
   each with one equation per constructor or list operation, so that no
   `∀` or `match` reaches `grind`.  `Expr.WScoped` itself is opened one
   constructor at a time (`wscoped_app_eq`, …) and carried through the
   operations the walks perform (instantiation, opening and closing a
   binder, spine building and reading, level instantiation of a closed
   term), each fact keyed by the operation's term.
5. **The index and the cached operations are the pure ones** (§5): the
   cached index `mkFEnv env` answers `env.find?`, and the operation-free
   cached twins (`getAppArgsC`, `instSpineC`, `instLevelParams`,
   `mkBvar`) are their `Expr` originals, as unconditional equations.
6. **The value relations as answers** (§6): `RelEC` splits into the
   equation and the side condition.
7. **The knot's slots** (§7): `BodySpec`/`BodySpecB`, a body's
   simulation as a named predicate, so that a memo wrapper's hypothesis
   is an atom and its triple enters `vcgen`'s list as a term.
8. **The tables of pure functions** (§8): their readers (`SimCEff.lean`)
   speak of `PureTablesOK` and `PureFill`, a walk of `CSOK`; two patterns
   go from `CSOK` before a reader to `CSOK` after it.

What is NOT here, and why: the knot hypothesis `SSimC` and the triple
forms of its fields (`DiscC1.lean`: they name the cached knot's
entry points (`whnfI`, …), which this module does not import), the memo wrappers'
triples (`KnotC.lean`, beside their `CSOK` hit and insert lemmas), and
the shared operations' triples at the `sharedOpsC` projections
(`SimCS.lean`, after the knot).
-/

namespace ConLeche.Cached

open ConLeche Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool} {env : Env}

/-! ## 1. A `CheckCM` triple is a statement about the successful runs -/

/-- A successful run satisfies the post, whatever the exception post. -/
theorem run_spec {β : Type} {s₀ s' : CState} {c : CheckCM β} {Q : β → CState → Prop}
    {E : CheckError → Prop} {v : β} (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; E⦄)
    (hr : c s₀ = .ok (v, s')) : Q v s' := by
  have := h.1 s₀ rfl
  rw [StateT.wp_apply_eq, StateT.run, hr, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at this
  exact this

/-- A walk at the simulation (`Tot := False`) is a statement about the successful runs
(`triple_sound`), with nothing to say of the pure side's answering. -/
theorem run_sound {β : Type} {P : Prop} {s₀ s' : CState} {c : CheckCM β} {Q : β → CState → Prop}
    {E : CheckError → Prop} {v : β}
    (h : (False → P) → ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; E⦄)
    (hr : c s₀ = .ok (v, s')) : Q v s' :=
  run_spec (h False.elim) hr

/-- A partial-correctness triple from a fixed initial state is a
statement about the successful runs. -/
theorem triple_iff_run {β : Type} {s₀ : CState} {c : CheckCM β}
    {Q : β → CState → Prop} :
    (⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊤⦄) ↔
      ∀ v' s', c s₀ = .ok (v', s') → Q v' s' := by
  constructor
  · exact fun h _ _ hr => run_spec h hr
  · intro h
    refine ⟨fun s hs => ?_⟩
    obtain rfl : s = s₀ := hs
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
    cases hc : c s with
    | ok r => obtain ⟨v, s'⟩ := r; exact h v s' hc
    | error e =>
      rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

/-- With the exception post `⊥` the triple says that there is a successful
run as well. -/
theorem triple_bot_iff_run {β : Type} {s₀ : CState} {c : CheckCM β}
    {Q : β → CState → Prop} :
    (⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊥⦄) ↔
      ∃ v' s', c s₀ = .ok (v', s') ∧ Q v' s' := by
  constructor
  · intro h
    cases hc : c s₀ with
    | ok r => exact ⟨r.1, r.2, rfl, run_spec h hc⟩
    | error e =>
      have := h.1 s₀ rfl
      rw [StateT.wp_apply_eq, StateT.run, hc, Except.wp_apply_eq, Lean.Order.pushExcept_error] at this
      simp at this
  · intro ⟨v', s', hr, hQ⟩
    refine ⟨fun s hs => ?_⟩
    obtain rfl : s = s₀ := hs
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq, hr, Lean.Order.pushExcept_ok]
    exact hQ

/-! ## 2. The pure side's answer

The pure side is a `CheckM` (`Except`) computation and its answer a plain
equation `p = .ok v`: no predicate, no witness.  Three equations evaluate
the program steps a walk's verification condition reaches: a step whose
answer is known (`CheckM.ok_bind`, matched modulo the E-graph, so the
callee spec's `x = .ok a` turns the bind `x >>= f` into `f a`), a `pure`
(`CheckM.pure_eq`, and `CheckM.pure_bind` past one). -/

@[conleche_grind =] theorem CheckM.ok_bind {α β : Type} (a : α) (f : α → CheckM β) :
    (Except.ok a >>= f : CheckM β) = f a := rfl

@[conleche_grind =] theorem CheckM.pure_eq {α : Type} (a : α) :
    (Pure.pure a : CheckM α) = .ok a := rfl

/-- A bind past a `pure` in one step (rather than `CheckM.pure_eq` and then
`CheckM.ok_bind`, one E-matching round each). -/
@[conleche_grind =] theorem CheckM.pure_bind {α β : Type} (a : α) (f : α → CheckM β) :
    (Pure.pure a >>= f : CheckM β) = f a := rfl

/-! ### Completeness: what the pure side answers

A walk is stated over a record `G` of pure entry points and a proposition `Tot`: its exception post
is `FailsOnly Tot`, and it takes `Tot → Answers (the pure side)`.  At `Tot := False` that is the
simulation (the exception post `⊤`, `failsOnly_false`); at `Tot := True` it is completeness: the
cached run fails nowhere the pure side answers. -/

/-- The pure computation answers (it neither throws nor diverges). -/
@[expose] def Answers {α : Type} (x : CheckM α) : Prop := ∃ v, x = .ok v

@[conleche_grind →] theorem Answers.of_bind {α β : Type} {x : CheckM α} {f : α → CheckM β}
    (h : Answers (x >>= f)) : Answers x := by
  obtain ⟨v, h⟩ := h
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => exact nomatch h

@[conleche_grind =] theorem Answers.error {α : Type} (e : CheckError) :
    Answers (.error e : CheckM α) = False :=
  eq_false fun ⟨_, h⟩ => nomatch h

@[conleche_grind =] theorem Answers.throw {α : Type} (e : CheckError) :
    Answers (throw e : CheckM α) = False := Answers.error e

/-- A run may fail only where `Tot` does not hold. -/
@[expose] def FailsOnly (Tot : Prop) : CheckError → Prop := fun _ => ¬Tot

@[conleche_grind =] theorem failsOnly_eq (Tot : Prop) (e : CheckError) : FailsOnly Tot e = ¬Tot :=
  rfl

/-- Without `Tot` every failure is allowed: the exception post of the simulation. -/
theorem failsOnly_false : FailsOnly False = ⊤ := by
  funext e
  rw [Lean.Order.top_apply, Lean.Order.top_prop_eq, failsOnly_eq]
  exact eq_true not_false

/-- The simulation's form of a walk: without `Tot` the exception post is `⊤`. -/
theorem triple_sound {β : Type} {s₀ : CState} {c : CheckCM β} {Q : β → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly False⦄) :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊤⦄ := failsOnly_false ▸ h

/-- At `Tot := True` a triple says that there is an answer. -/
theorem triple_total_iff_run {β : Type} {s₀ : CState} {c : CheckCM β} {Q : β → CState → Prop} :
    (⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly True⦄) ↔
      ∃ v' s', c s₀ = .ok (v', s') ∧ Q v' s' := by
  constructor
  · intro h
    cases hc : c s₀ with
    | ok r => exact ⟨r.1, r.2, rfl, run_spec h hc⟩
    | error e =>
      have := h.1 s₀ rfl
      rw [StateT.wp_apply_eq, StateT.run, hc, Except.wp_apply_eq, Lean.Order.pushExcept_error] at this
      exact absurd trivial this
  · intro ⟨v', s', hr, hQ⟩
    refine ⟨fun s hs => ?_⟩
    obtain rfl : s = s₀ := hs
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq, hr, Lean.Order.pushExcept_ok]
    exact hQ

/-- A weaker post, for a run that answers. -/
theorem triple_total_imp {β : Type} {s₀ : CState} {c : CheckCM β} {Q Q' : β → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly True⦄)
    (hQ : ∀ v s', Q v s' → Q' v s') :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q' v s'; FailsOnly True⦄ := by
  obtain ⟨v, s', h₁, h₂⟩ := triple_total_iff_run.mp h
  exact triple_total_iff_run.mpr ⟨v, s', h₁, hQ v s' h₂⟩

/-- The converse of `triple_sound`. -/
theorem triple_of_top {β : Type} {s₀ : CState} {c : CheckCM β} {Q : β → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊤⦄) :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly False⦄ := failsOnly_false ▸ h

/-! ## 3. The triple forms of `SimC` -/

/-- A simulation whose value relation is equality up to `W` is a triple
whose post names the cached value as the pure side's answer. -/
theorem SimC.triple {β : Type} {P : β → β → Prop} {W : β → Prop} {s₀ : CState}
    {c : CheckCM β} {p : CheckM β} (hP : ∀ v' v, P v' v → v' = v ∧ W v')
    (h : SimC cfg eager env s₀ P c p) :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => CSOK cfg eager env s' ∧ p = .ok v ∧ W v; ⊤⦄ := by
  refine triple_iff_run.mpr fun v' s' hr => ?_
  obtain ⟨hs', v, hP', hF⟩ := h v' s' hr
  obtain ⟨rfl, hW⟩ := hP v' v hP'
  exact ⟨hs', hF, hW⟩

/-- The converse of `SimC.triple`: an answer-shaped triple is a
simulation for any value relation that holds on the diagonal under `W`. -/
theorem SimC.of_triple {β : Type} {P : β → β → Prop} {W : β → Prop} {s₀ : CState}
    {c : CheckCM β} {p : CheckM β} (hP : ∀ v, W v → P v v)
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => CSOK cfg eager env s' ∧ p = .ok v ∧ W v; ⊤⦄) :
    SimC cfg eager env s₀ P c p := by
  intro v' s' hr
  obtain ⟨hs', hF, hW⟩ := triple_iff_run.mp h v' s' hr
  exact ⟨hs', v', hP v' hW, hF⟩

/-- A simulation at `RelVC` (plain equality) is a triple whose post
names the cached value as the pure answer. -/
theorem SimC.tripleVC {β : Type} {s₀ : CState} {c : CheckCM β} {p : CheckM β}
    (h : SimC cfg eager env s₀ RelVC c p) :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => CSOK cfg eager env s' ∧ p = .ok v; ⊤⦄ := by
  refine triple_iff_run.mpr fun v' s' hr => ?_
  obtain ⟨hs', v, rfl, hF⟩ := h v' s' hr
  exact ⟨hs', hF⟩

/-- The converse of `SimC.tripleVC`. -/
theorem SimC.of_tripleVC {β : Type} {s₀ : CState} {c : CheckCM β} {p : CheckM β}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => CSOK cfg eager env s' ∧ p = .ok v; ⊤⦄) :
    SimC cfg eager env s₀ RelVC c p := by
  intro v' s' hr
  obtain ⟨hs', hF⟩ := triple_iff_run.mp h v' s' hr
  exact ⟨hs', v', rfl, hF⟩

/-! ## 4. Scope side conditions

Each a named predicate with one equation per constructor or list
operation, so that no `∀` or `match` reaches `grind`; `Expr.WScoped`
itself is opened one constructor at a time and carried through the
operations the walks perform. -/

/-! ### The predicates -/

/-- Every element of the list is well scoped at `d`. -/
@[expose] def AllWS (d : Nat) (xs : List Expr) : Prop := ∀ x ∈ xs, Expr.WScoped d x

@[conleche_grind =] theorem AllWS.nil_eq (d : Nat) : AllWS d [] = True := by
  simp [AllWS]

@[conleche_grind =] theorem AllWS.cons_eq (d : Nat) (x : Expr) (xs : List Expr) :
    AllWS d (x :: xs) = (Expr.WScoped d x ∧ AllWS d xs) := by
  simp [AllWS]

@[conleche_grind =] theorem AllWS.reverse_eq (d : Nat) (xs : List Expr) :
    AllWS d xs.reverse = AllWS d xs := by
  simp [AllWS]

theorem AllWS.append {d : Nat} {xs ys : List Expr} (h : AllWS d xs) (h' : AllWS d ys) :
    AllWS d (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx
grind_pattern [conleche_grind] AllWS.append => AllWS d (xs ++ ys)

/-- A prefix of well-scoped terms is well scoped. -/
theorem AllWS.take {d : Nat} {xs : List Expr} (h : AllWS d xs) (k : Nat) :
    AllWS d (xs.take k) :=
  fun x hx => h x (List.mem_of_mem_take hx)
grind_pattern [conleche_grind] AllWS.take => AllWS d xs, xs.take k

/-- A suffix of well-scoped terms is well scoped. -/
theorem AllWS.drop {d : Nat} {xs : List Expr} (h : AllWS d xs) (k : Nat) :
    AllWS d (xs.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)
grind_pattern [conleche_grind] AllWS.drop => AllWS d xs, xs.drop k

theorem AllWS.getD {d : Nat} {xs : List Expr} (h : AllWS d xs) (n : Nat) :
    Expr.WScoped d (xs.getD n (.bvar 0)) :=
  wscoped_getD h n
grind_pattern [conleche_grind] AllWS.getD => AllWS d xs, xs.getD n (.bvar 0)

theorem AllWS.mono {d d' : Nat} {xs : List Expr} (hle : d ≤ d') (h : AllWS d xs) :
    AllWS d' xs := fun x hx => Expr.WScoped.mono hle (h x hx)

/-- An optional answer is well scoped at `d` where present. -/
@[expose] def OptWS (d : Nat) : Option Expr → Prop
  | none => True
  | some e => Expr.WScoped d e

@[conleche_grind =] theorem OptWS.none_eq (d : Nat) : OptWS d none = True := rfl

@[conleche_grind =] theorem OptWS.some_eq (d : Nat) (e : Expr) :
    OptWS d (some e) = Expr.WScoped d e := rfl

/-- A loop step's term is well scoped at `d`. -/
@[expose] def StepWS (d : Nat) : WhnfStep → Prop
  | .done e => Expr.WScoped d e
  | .cont e => Expr.WScoped d e

@[conleche_grind =] theorem StepWS.done_eq (d : Nat) (e : Expr) :
    StepWS d (.done e) = Expr.WScoped d e := rfl

@[conleche_grind =] theorem StepWS.cont_eq (d : Nat) (e : Expr) :
    StepWS d (.cont e) = Expr.WScoped d e := rfl

/-- Every element of the list satisfies `P` (a named predicate, so that
no `∀` reaches `grind`; `P` is itself a named predicate, never a
`fun`). -/
@[expose] def ListAll {α : Type} (P : α → Prop) (xs : List α) : Prop := ∀ x ∈ xs, P x

@[conleche_grind =] theorem ListAll.nil_eq {α : Type} (P : α → Prop) :
    ListAll P [] = True := by
  simp [ListAll]

@[conleche_grind =] theorem ListAll.cons_eq {α : Type} (P : α → Prop) (x : α) (xs : List α) :
    ListAll P (x :: xs) = (P x ∧ ListAll P xs) := by
  simp [ListAll]

@[conleche_grind =] theorem ListAll.append_eq {α : Type} (P : α → Prop) (xs ys : List α) :
    ListAll P (xs ++ ys) = (ListAll P xs ∧ ListAll P ys) := by
  simp only [ListAll, List.mem_append]
  exact propext ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

@[conleche_grind =] theorem ListAll.reverse_eq {α : Type} (P : α → Prop) (xs : List α) :
    ListAll P xs.reverse = ListAll P xs := by
  simp [ListAll]

/-! ### `Expr.WScoped`, one constructor at a time -/

@[conleche_grind =] theorem wscoped_app_eq (d : Nat) (g a : Expr) :
    Expr.WScoped d (.app g a) = (Expr.WScoped d g ∧ Expr.WScoped d a) := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_lam_eq (d : Nat) (ty body : Expr) :
    Expr.WScoped d (.lam ty body) = (Expr.WScoped d ty ∧ Expr.WScoped d body) := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_forallE_eq (d : Nat) (ty body : Expr) :
    Expr.WScoped d (.forallE ty body) = (Expr.WScoped d ty ∧ Expr.WScoped d body) := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_letE_eq (d : Nat) (ty v b : Expr) :
    Expr.WScoped d (.letE ty v b) =
      (Expr.WScoped d ty ∧ Expr.WScoped d v ∧ Expr.WScoped d b) := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_fvar_eq (k i : Nat) (ty : Expr) :
    Expr.WScoped k (.fvar i ty) = (i < k ∧ Expr.WScoped i ty) := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_proj_eq (d : Nat) (sn : Name) (i : Nat) (e : Expr) :
    Expr.WScoped d (.proj sn i e) = Expr.WScoped d e := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_sort_eq (d : Nat) (u : Level) :
    Expr.WScoped d (.sort u) = True := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_const_eq (d : Nat) (n : Name) (us : List Level) :
    Expr.WScoped d (.const n us) = True := by
  rw [Expr.WScoped]

@[conleche_grind =] theorem wscoped_lit_eq (d : Nat) (l : Literal) :
    Expr.WScoped d (.lit l) = True := by
  rw [Expr.WScoped]

/-- A closed term is scoped at every depth (a fact the walks state at
the depths they need: as a pattern on every `WScoped` term it would
cost every walk its instances). -/
theorem wscoped_of_hasFvar_false {d : Nat} {e : Expr} (h : e.hasFvar = false) :
    Expr.WScoped d e :=
  Expr.WScoped.of_not_hasFvar h

/-! ### `Expr.WScoped` through the walks' operations -/

/-- One more binder in scope keeps a term well scoped. -/
theorem wscoped_succ {d : Nat} {e : Expr} (h : Expr.WScoped d e) : Expr.WScoped (d + 1) e :=
  h.mono (Nat.le_succ d)
grind_pattern [conleche_grind] wscoped_succ => Expr.WScoped d e, Expr.WScoped (d + 1) e

/-- Instantiation with a well-scoped value keeps a term well scoped. -/
theorem wscoped_instantiate1_gen {d : Nat} {e v : Expr} (k : Nat) (hv : Expr.WScoped d v)
    (he : Expr.WScoped d e) : Expr.WScoped d (e.instantiate1 v k) :=
  Expr.WScoped.instantiate1_gen hv k he
grind_pattern [conleche_grind] wscoped_instantiate1_gen =>
  Expr.WScoped d v, Expr.WScoped d e, e.instantiate1 v k

/-- Opening a binder at the next free variable scopes the body one
deeper. -/
theorem wscoped_open {d : Nat} {ty e : Expr} (k : Nat) (hty : Expr.WScoped d ty)
    (he : Expr.WScoped d e) : Expr.WScoped (d + 1) (e.instantiate1 (.fvar d ty) k) :=
  Expr.WScoped.instantiate1 hty k he
grind_pattern [conleche_grind] wscoped_open =>
  Expr.WScoped d e, e.instantiate1 (.fvar d ty) k

/-- Bulk instantiation with well-scoped values keeps a well-scoped term
well scoped. -/
theorem wscoped_instantiateList {d : Nat} {e : Expr} (he : Expr.WScoped d e) :
    ∀ {vs : List Expr} {k : Nat}, AllWS d vs → Expr.WScoped d (e.instantiateList vs k) := by
  intro vs
  induction vs with
  | nil => intro k _; rw [Expr.instantiateList_nil]; exact he
  | cons v vs ih =>
    intro k hvs
    rw [Expr.instantiateList_cons]
    rw [AllWS.cons_eq] at hvs
    exact Expr.WScoped.instantiate1_gen hvs.1 k (ih hvs.2)
grind_pattern [conleche_grind] wscoped_instantiateList =>
  Expr.WScoped d e, e.instantiateList vs k

theorem instList_lam_eq (ty body : Expr) (ws : List Expr) :
    (Expr.lam ty body).instantiateList ws
      = .lam (ty.instantiateList ws) (body.instantiateList ws 1) := by
  simp [Expr.instantiateList]
grind_pattern [conleche_grind] instList_lam_eq => (Expr.lam ty body).instantiateList ws

theorem instList_forallE_eq (ty body : Expr) (ws : List Expr) :
    (Expr.forallE ty body).instantiateList ws
      = .forallE (ty.instantiateList ws) (body.instantiateList ws 1) := by
  simp [Expr.instantiateList]
grind_pattern [conleche_grind] instList_forallE_eq => (Expr.forallE ty body).instantiateList ws

/-- One binder opened at the next free variable: the body, instantiated
with it in front of the accumulator, is scoped one deeper. -/
theorem wscoped_open_binder {D D' : Nat} {ty body : Expr} {ws : List Expr}
    (hty : Expr.WScoped D ty) (hb : Expr.WScoped D (body.instantiateList ws 1))
    (hD : D' = D + 1) :
    Expr.WScoped D' (body.instantiateList (Expr.fvar D ty :: ws)) := by
  subst hD
  rw [Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1 hty 0 hb
grind_pattern [conleche_grind] wscoped_open_binder =>
  Expr.WScoped D' (body.instantiateList (Expr.fvar D ty :: ws))

/-- Pushing on the accumulator array conses on its reversed read
(task #97: the loops keep the opened fvars innermost-**last**; the
mirrors' lists stay innermost-first). -/
@[conleche_grind =] theorem toListRev_push {α} (a : Array α) (x : α) :
    (a.push x).toList.reverse = x :: a.toList.reverse := by
  simp

theorem toListRev_singleton {α} (x : α) :
    (#[x] : Array α).toList.reverse = [x] := by
  simp

theorem toListRev_empty {α} :
    (#[] : Array α).toList.reverse = ([] : List α) := by
  simp

/-- A spine over a well-scoped head and arguments is well scoped: keyed
by the head's scope fact (forward) and by the goal (the head is a term
the walk computed, whose scope is derived on demand). -/
theorem wscoped_mkAppN {d : Nat} {g : Expr} {xs : List Expr} (hg : Expr.WScoped d g)
    (hxs : AllWS d xs) : Expr.WScoped d (Expr.mkAppN g xs) :=
  Expr.WScoped.mkAppN hg hxs
grind_pattern [conleche_grind] wscoped_mkAppN => Expr.WScoped d g, Expr.mkAppN g xs
grind_pattern [conleche_grind] wscoped_mkAppN => Expr.WScoped d (Expr.mkAppN g xs)

/-- A constant applied to well-scoped arguments is well scoped. -/
theorem wscoped_mkAppN_const {d : Nat} {n : Name} {us : List Level} {xs : List Expr}
    (h : AllWS d xs) : Expr.WScoped d (Expr.mkAppN (.const n us) xs) :=
  Expr.WScoped.mkAppN (by rw [Expr.WScoped]; trivial) h
grind_pattern [conleche_grind] wscoped_mkAppN_const => AllWS d xs, Expr.mkAppN (.const n us) xs

/-- A well-scoped spine's head is well scoped. -/
theorem wscoped_getAppFn {d : Nat} {e : Expr} (h : Expr.WScoped d e) :
    Expr.WScoped d e.getAppFn :=
  h.getAppFn
grind_pattern [conleche_grind] wscoped_getAppFn => Expr.WScoped d e, e.getAppFn

/-- A well-scoped spine's arguments are well scoped. -/
theorem allWS_getAppArgs {d : Nat} {e : Expr} (h : Expr.WScoped d e) :
    AllWS d e.getAppArgs :=
  h.getAppArgs
grind_pattern [conleche_grind] allWS_getAppArgs => Expr.WScoped d e, e.getAppArgs

/-- A level instantiation of an `fvar`-free term (a stored type or rule
right-hand side) is well scoped. -/
theorem wscoped_instLevels {d : Nat} {e : Expr} (h : e.hasFvar = false) (ps : List Name)
    (us : List Level) : Expr.WScoped d (e.instantiateLevelParams ps us) :=
  wscoped_instLevels_of_not_hasFvar h ps us
grind_pattern [conleche_grind] wscoped_instLevels =>
  Expr.WScoped d (e.instantiateLevelParams ps us)

/-! ## 5. The index and the operation-free cached operations -/

attribute [conleche_grind =] mkFEnv_find? mkFEnv_findTable? Expr.getAppArgsC_spec Expr.mkBvar_eq
  Expr.instSpineC_spec Expr.instLevelParams_spec

/-- The index's lookup as a function (for the readers that take the
lookup itself as an argument). -/
@[conleche_grind =] theorem mkFEnv_find_fun (env : Env) :
    (mkFEnv env).find? = env.find? :=
  funext (mkFEnv_find? env)

@[conleche_grind =] theorem mkFEnv_findTable_fun (env : Env) :
    (mkFEnv env).findTable? = env.findTable? :=
  funext (mkFEnv_findTable? env)

/-! ## 6. The value relations as answers -/

theorem relEC_inv {d : Nat} (v' v : Expr) (h : RelEC d v' v) : v' = v ∧ Expr.WScoped d v' :=
  ⟨h.1, h.1 ▸ h.2⟩

theorem relEC_diag {d : Nat} (v : Expr) (h : Expr.WScoped d v) : RelEC d v v := ⟨rfl, h⟩

/-! ## 7. The knot's slots

A memo wrapper's body is specified as a named predicate (`BodySpec`,
`BodySpecB`), not as a `∀`-triple hypothesis: a `∀` fact in the context
is an E-matching theorem `grind` instantiates at every state and input
in sight, while the named predicate is an atom, and its triple enters
`vcgen`'s list as the term `hbody.triple`. -/

/-- A unary entry point's body simulates its pure body on well-scoped
inputs, with a well-scoped answer. -/
@[expose] def BodySpec (cfg : CoreConfig) (eager : Bool) (env : Env) (body : Nat → Expr → CheckCM
    Expr)
    (spec : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK cfg eager env s₀ → Expr.WScoped d i →
    ⦃fun s => s = s₀⦄ body d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ spec d i = .ok r ∧ Expr.WScoped d r; ⊤⦄

theorem BodySpec.triple {body : Nat → Expr → CheckCM Expr} {spec : Nat → Expr → CheckM Expr}
    (h : BodySpec cfg eager env body spec) {s₀ : CState} {d : Nat} {i : Expr}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ body d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ spec d i = .ok r ∧ Expr.WScoped d r; ⊤⦄ := h hs hw

/-- A binary `Bool`-valued entry point's body simulates its pure body
on well-scoped inputs (`BodySpec` for the defeq slot). -/
@[expose] def BodySpecB (cfg : CoreConfig) (eager : Bool) (env : Env) (body : Nat → Expr → Expr →
    CheckCM Bool)
    (spec : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ {s₀ : CState} {d : Nat} {a b : Expr}, CSOK cfg eager env s₀ → Expr.WScoped d a →
    Expr.WScoped d b →
    ⦃fun s => s = s₀⦄ body d a b ⦃fun r s' => CSOK cfg eager env s' ∧ spec d a b = .ok r; ⊤⦄

theorem BodySpecB.triple {body : Nat → Expr → Expr → CheckCM Bool}
    {spec : Nat → Expr → Expr → CheckM Bool} (h : BodySpecB cfg eager env body spec)
    {s₀ : CState} {d : Nat} {a b : Expr} (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ body d a b ⦃fun r s' => CSOK cfg eager env s' ∧ spec d a b = .ok r; ⊤⦄ :=
  h hs hwa hwb

/-! ## 8. The tables of pure functions

A reader's triple asks for `PureTablesOK env s₀` and hands on
`PureFill env s₀ s'`.  Keyed by these two atoms, so a walk that calls no
reader has no instance of either. -/

grind_pattern [conleche_grind] CSOK.tables => CSOK cfg eager env s, PureTablesOK env s
grind_pattern [conleche_grind] CSOK.fill => CSOK cfg eager env s, PureFill env s s'

-- The state runs at the pure run's limit on the size of `Nat` numerals; keyed by the
-- state's own `maxNatSize`, which `maxNatSizeM` reads.
grind_pattern [conleche_grind] CSOK.limit => CSOK cfg eager env s, s.maxNatSize

end ConLeche.Cached
