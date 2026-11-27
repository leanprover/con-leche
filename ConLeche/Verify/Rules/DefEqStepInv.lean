module

public import ConLeche.Verify.Knot

public section

/-!
# The definitional-equality body, inverted (task #305; lane CHEAPPROJ)

The inversions on their own: the checker's case trees, read back as
disjunctions of the runs each exit made, with no model in sight.  (The
file kept its name from the fused `defeqStep` it inverted before lane
CHEAPPROJ split the body into the official kernel's pieces.)

* `quickDefEq_inv` — the easy cases (`QuickExit`): the syntactic fast
  path, two sorts, two literals, ∀- and λ-congruence.
* `defeqStuck_inv` — the stuck comparison's exits (`DefeqStuckExit`):
  the shape-directed certificates and the `stuckIrrel` fallback every
  non-firing arm takes, on the *same* pair, which is why one disjunct
  covers them all.
* `defeqLazy_inv` — the lazy comparison's case tree: the easy cases and
  proof irrelevance on the unreduced pair (task #333), and then, under
  the two cheap `whnfCore` reducts, the easy cases again, a lazy-delta
  verdict, or — on the pair the lazy loop got stuck on — the proj/proj
  check, the stuck comparison, or the restart after the full `whnfCore`.
* `defeqBody_inv` — the body's case tree: the syntactic fast path, the
  constructor shortcut's two sides, and the lazy comparison.

The loops (`lazyDeltaReduction`, `lazyDeltaProjReduction`) and the
one-step helpers are bridged directly in `DefEqBridge.lean`, by
induction on their budgets.
-/

namespace ConLeche.Rules

variable {μ : CheckMode} {eager : Bool} {env : Env} {r : CoreFns CheckM}

/-- **The easy cases' `true` exits** (`quickDefEq`, `Kernel/Core.lean`). -/
inductive QuickExit (μ : CheckMode) (r : CoreFns CheckM) (d : Nat) : Expr → Expr → Prop where
  /-- The syntactic fast path. -/
  | refl {a : Expr} : QuickExit μ r d a a
  /-- Two sorts at equivalent levels. -/
  | sort {u v : Level} :
      Level.isEquiv u v = some true →
      QuickExit μ r d (.sort u) (.sort v)
  /-- Two equal literals. -/
  | lit {l : Literal} : QuickExit μ r d (.lit l) (.lit l)
  /-- ∀-congruence: the ∀-telescope comparison (`defeqBinders`). -/
  | forallE {ty₁ bd₁ ty₂ bd₂ : Expr} :
      defeqBinders μ r false bindersFuel d [] ty₁ bd₁ ty₂ bd₂ = .ok true →
      QuickExit μ r d (.forallE ty₁ bd₁) (.forallE ty₂ bd₂)
  /-- λ-congruence: the λ-telescope comparison (`defeqBinders`). -/
  | lam {ty₁ bd₁ ty₂ bd₂ : Expr} :
      defeqBinders μ r true bindersFuel d [] ty₁ bd₁ ty₂ bd₂ = .ok true →
      QuickExit μ r d (.lam ty₁ bd₁) (.lam ty₂ bd₂)

/-- **One level's domains, inverted** (`defeqDomain`): syntactically
equal raw domains, or the opened domains compared. -/
theorem defeqDomain_inv {d : Nat} {fvs : List Expr} {ty₁ ty₂ dom₂ : Expr}
    (h : defeqDomain r d fvs ty₁ ty₂ dom₂ = .ok true) :
    ty₁ = ty₂ ∨ r.defeq d (ty₁.instantiateList fvs) dom₂ = .ok true := by
  unfold defeqDomain at h
  split at h
  · next heq => exact Or.inl (eq_of_beq heq)
  · exact Or.inr h

/-- **The innermost level of the binder-telescope comparison,
inverted**: the opened bodies compared and, for λs, their full-grade
types inferred and compared. -/
theorem defeqBindersInner_inv {lam : Bool} {d : Nat} {b₁ b₂ : Expr}
    (h : defeqBindersInner .verified r lam d b₁ b₂ = .ok true) :
    r.defeq (d + 1) b₁ b₂ = .ok true ∧
    (lam = true → ∃ t₁ t₂, r.infer (d + 1) b₁ = .ok t₁ ∧
      r.infer (d + 1) b₂ = .ok t₂ ∧
      r.defeq (d + 1) t₁ t₂ = .ok true) := by
  simp only [defeqBindersInner, CheckMode.verifiedChecks, Bool.and_true] at h
  cases hb : r.defeq (d + 1) b₁ b₂ with
  | error err => simp [hb, Bind.bind, Except.bind] at h
  | ok r =>
  cases r with
  | false => simp [hb, pure, Except.pure, Bind.bind, Except.bind] at h
  | true =>
  refine ⟨rfl, fun hl => ?_⟩
  subst hl
  cases h₁ : r.infer (d + 1) b₁ with
  | error err => simp [hb, h₁, Bind.bind, Except.bind] at h
  | ok t₁ =>
  cases h₂ : r.infer (d + 1) b₂ with
  | error err => simp [hb, h₁, h₂, Bind.bind, Except.bind] at h
  | ok t₂ =>
  cases ht : r.defeq (d + 1) t₁ t₂ with
  | error err => simp [hb, h₁, h₂, ht, Bind.bind, Except.bind] at h
  | ok rt =>
  cases rt with
  | false => simp [hb, h₁, h₂, ht, pure, Except.pure, Bind.bind, Except.bind] at h
  | true => exact ⟨t₁, t₂, rfl, rfl, ht⟩

/-- **The binder-telescope comparison, inverted** (`defeqBinders`): the
level's domains compared, then either a descent into two binders of the
kind (compared by the next level, the variable pushed), or the
innermost level on the bulk-opened bodies. -/
theorem defeqBinders_inv {lam : Bool} {k d : Nat} {fvs : List Expr} {ty₁ bd₁ ty₂ bd₂ : Expr}
    (h : defeqBinders μ r lam k d fvs ty₁ bd₁ ty₂ bd₂ = .ok true) :
    defeqDomain r d fvs ty₁ ty₂ (ty₂.instantiateList fvs) = .ok true ∧
    ((∃ k' ty₁' bd₁' ty₂' bd₂', k = k' + 1 ∧
        Expr.binderPair? lam bd₁ bd₂ = some (ty₁', bd₁', ty₂', bd₂') ∧
        defeqBinders μ r lam k' (d + 1)
          (.fvar d (ty₂.instantiateList fvs) :: fvs) ty₁' bd₁' ty₂' bd₂' = .ok true) ∨
      defeqBindersInner μ r lam d
        (bd₁.instantiateList (.fvar d (ty₂.instantiateList fvs) :: fvs))
        (bd₂.instantiateList (.fvar d (ty₂.instantiateList fvs) :: fvs)) = .ok true) := by
  rw [defeqBinders.eq_def] at h
  cases hdt : defeqDomain r d fvs ty₁ ty₂ (ty₂.instantiateList fvs) with
  | error err => simp only [hdt, Bind.bind, Except.bind] at h; exact nomatch h
  | ok r =>
  simp only [hdt, Bind.bind, Except.bind] at h
  cases r with
  | false => simp [pure, Except.pure] at h
  | true =>
  refine ⟨rfl, ?_⟩
  simp only [↓reduceIte] at h
  split at h
  · exact Or.inl ⟨_, _, _, _, _, rfl, ‹_›, h⟩
  · exact Or.inr h

/-- **The inversion of `quickDefEq`'s `some true`.** -/
theorem quickDefEq_inv {d : Nat} {a b : Expr}
    (h : quickDefEq μ r d a b = .ok (some true)) :
    QuickExit μ r d a b := by
  simp only [quickDefEq] at h
  by_cases hab : (a == b) = true
  · obtain rfl : a = b := eq_of_beq hab
    exact .refl
  rw [ite_eq_right hab] at h
  split at h
  · rename_i u v
    simp only [Bind.bind, Except.bind] at h
    cases hle : Level.isEquiv u v with
    | none => rw [hle] at h; simp [liftFueled, throw, throwThe, MonadExceptOf.throw] at h
    | some r =>
      rw [hle] at h
      simp only [liftFueled, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact .sort hle
  · rename_i l₁ l₂
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
    obtain rfl : l₁ = l₂ := eq_of_beq h
    exact .lit
  · simp only [Bind.bind, Except.bind] at h
    cases hl : defeqBinders μ r false bindersFuel d [] _ _ _ _ with
    | error err => rw [hl] at h; exact nomatch h
    | ok r =>
      rw [hl] at h
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact .forallE hl
  · simp only [Bind.bind, Except.bind] at h
    cases hl : defeqBinders μ r true bindersFuel d [] _ _ _ _ with
    | error err => rw [hl] at h; exact nomatch h
    | ok r =>
      rw [hl] at h
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact .lam hl
  · simp [pure, Except.pure] at h

/-- **The stuck comparison's exits** (`defeqStuck`, `Kernel/Core.lean`).
`fallback` is the exit of every arm whose shape guard fails: they all
call `stuckIrrel` on the *same* pair, so one constructor stands for all
of them.  The others are the certificates the arms run, each at the
shapes its pattern pinned. -/
inductive DefeqStuckExit (μ : CheckMode) (r : CoreFns CheckM) (env : Env) (d : Nat) :
    Expr → Expr → Prop where
  /-- Every non-firing arm's fallback. -/
  | fallback {a b : Expr} :
      stuckIrrel r env d a b = .ok true →
      DefeqStuckExit μ r env d a b
  /-- A string literal against a `String.ofList` application. -/
  | strLitL {s : String} {x : Expr} :
      strLitStored env = true →
      r.defeq d (strLitToConstructor s)
        (.app (.const stringOfListName []) x) = .ok true →
      DefeqStuckExit μ r env d (.lit (.strVal s))
        (.app (.const stringOfListName []) x)
  /-- The mirror. -/
  | strLitR {s : String} {x : Expr} :
      strLitStored env = true →
      r.defeq d (.app (.const stringOfListName []) x)
        (strLitToConstructor s) = .ok true →
      DefeqStuckExit μ r env d (.app (.const stringOfListName []) x)
        (.lit (.strVal s))
  /-- Two free variables of the same index. -/
  | fvar {i : Nat} {ty₁ ty₂ : Expr} :
      DefeqStuckExit μ r env d (.fvar i ty₁) (.fvar i ty₂)
  /-- The same constant at equivalent levels. -/
  | const {n : Name} {us us' : List Level} :
      Level.isEquivList us us' = some true →
      DefeqStuckExit μ r env d (.const n us) (.const n us')
  /-- The stuck spine congruence (the equal-length guard is
  `defEqList`'s own). -/
  | spine {a b : Expr} :
      r.defeq d a.getAppFn b.getAppFn = .ok true →
      defEqList r env d a.getAppArgs b.getAppArgs = .ok true →
      DefeqStuckExit μ r env d a b
  /-- A one-sided λ on the left — η. -/
  | etaL {ty bd : Expr} {b : Expr} :
      etaCert μ r env d ty bd b = .ok true →
      DefeqStuckExit μ r env d (.lam ty bd) b
  /-- A one-sided λ on the right. -/
  | etaR {ty bd : Expr} {a : Expr} :
      etaCert μ r env d ty bd a = .ok true →
      DefeqStuckExit μ r env d a (.lam ty bd)

/-- **The inversion of `defeqStuck`.** -/
theorem defeqStuck_inv {d : Nat} {a b : Expr}
    (h : defeqStuck μ r env d a b = .ok true) :
    DefeqStuckExit μ r env d a b := by
  have hfall : stuckIrrel r env d a b = .ok true →
      DefeqStuckExit μ r env d a b := DefeqStuckExit.fallback
  simp only [defeqStuck, Bind.bind, Except.bind] at h
  split at h
  · -- a string literal against a `String.ofList` application
    split at h
    · split at h
      · next hcond =>
        obtain ⟨rfl, rfl, hg⟩ := hcond
        exact .strLitL hg h
      · exact hfall h
    · exact hfall h
  · -- a `String.ofList` application against a string literal
    split at h
    · split at h
      · next hcond =>
        obtain ⟨rfl, rfl, hg⟩ := hcond
        exact .strLitR hg h
      · exact hfall h
    · exact hfall h
  · -- two free variables of the same index
    rename_i i t₁ j t₂
    split at h
    · next hij =>
      obtain rfl : i = j := eq_of_beq hij
      exact .fvar
    · exact hfall h
  · -- the same constant at equivalent levels
    rename_i n us n' us'
    split at h
    · next hnn =>
      subst hnn
      cases hle : Level.isEquivList us us' with
      | none => rw [hle] at h; exact nomatch h
      | some r =>
        rw [hle] at h
        dsimp only [liftFueled] at h
        cases r with
        | false => exact hfall h
        | true => exact .const hle
    · exact hfall h
  · -- the stuck spine congruence
    rename_i f₁ a₁ f₂ a₂
    split at h
    · cases hhd : r.defeq d
          (Expr.app f₁ a₁).getAppFn (Expr.app f₂ a₂).getAppFn with
      | error err => rw [hhd] at h; exact nomatch h
      | ok r =>
      rw [hhd] at h
      dsimp only at h
      cases r with
      | false => exact hfall h
      | true =>
        cases hls : defEqList r env d
            (Expr.app f₁ a₁).getAppArgs (Expr.app f₂ a₂).getAppArgs with
        | error err => rw [hls] at h; exact nomatch h
        | ok r' =>
        rw [hls] at h
        dsimp only at h
        cases r' with
        | false => exact hfall h
        | true => exact .spine hhd hls
    · exact hfall h
  · -- a one-sided λ on the left
    split at h
    · exact nomatch h
    · rename_i r he
      cases r
      · exact hfall (by simpa using h)
      · exact .etaL he
  · -- a one-sided λ on the right
    split at h
    · exact nomatch h
    · rename_i r he
      cases r
      · exact hfall (by simpa using h)
      · exact .etaR he
  · -- distinct stuck head symbols
    exact hfall h

/-- **The inversion of `defeqLazy`** (`Kernel/Core.lean`): the easy
cases and proof irrelevance, both on the unreduced pair, and, under the
two cheap `whnfCore` reducts, the easy cases, a lazy-delta verdict, or
the three ways the comparison of the pair the lazy loop got stuck on can
succeed. -/
theorem defeqLazy_inv {d : Nat} {a b : Expr}
    (h : defeqLazy μ eager r env d a b = .ok true) :
    quickDefEq μ r d a b = .ok (some true) ∨
    propIrrel r env d a b = .ok true ∨
    ∃ a' b', r.whnfCore true d a = .ok a' ∧
      r.whnfCore true d b = .ok b' ∧
      (quickDefEq μ r d a' b' = .ok (some true) ∨
       lazyDeltaReduction μ eager r env d defeqLoopFuel a' b' =
         .ok (.verdict true) ∨
       ∃ a₁ b₁, lazyDeltaReduction μ eager r env d defeqLoopFuel a' b' =
           .ok (.unknown a₁ b₁) ∧
         (defeqProjPair μ r env d a₁ b₁ = .ok true ∨
          defeqStuck μ r env d a₁ b₁ = .ok true ∨
          ∃ a₂ b₂, r.whnfCore false d a₁ = .ok a₂ ∧
            r.whnfCore false d b₁ = .ok b₂ ∧
            r.defeq d a₂ b₂ = .ok true)) := by
  simp only [defeqLazy, Bind.bind, Except.bind] at h
  cases hq₀ : quickDefEq μ r d a b with
  | error err => rw [hq₀] at h; exact nomatch h
  | ok oq₀ =>
  rw [hq₀] at h
  dsimp only at h
  cases oq₀ with
  | some v =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Or.inl rfl
  | none =>
  dsimp only at h
  cases hir : propIrrel r env d a b with
  | error err => rw [hir] at h; exact nomatch h
  | ok r =>
  rw [hir] at h
  dsimp only at h
  cases r with
  | true => exact Or.inr (Or.inl rfl)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hwca : r.whnfCore true d a with
  | error err => rw [hwca] at h; exact nomatch h
  | ok a' =>
  rw [hwca] at h
  dsimp only at h
  cases hwcb : r.whnfCore true d b with
  | error err => rw [hwcb] at h; exact nomatch h
  | ok b' =>
  rw [hwcb] at h
  dsimp only at h
  refine Or.inr (Or.inr ⟨a', b', rfl, rfl, ?_⟩)
  cases hq : quickDefEq μ r d a' b' with
  | error err => rw [hq] at h; exact nomatch h
  | ok oq =>
  rw [hq] at h
  dsimp only at h
  cases oq with
  | some v =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Or.inl rfl
  | none =>
  dsimp only at h
  cases hl : lazyDeltaReduction μ eager r env d defeqLoopFuel a' b' with
  | error err => rw [hl] at h; exact nomatch h
  | ok lr =>
  rw [hl] at h
  dsimp only at h
  cases lr with
  | verdict v =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Or.inr (Or.inl rfl)
  | unknown a₁ b₁ =>
  refine Or.inr (Or.inr ⟨a₁, b₁, rfl, ?_⟩)
  dsimp only at h
  cases hpp : defeqProjPair μ r env d a₁ b₁ with
  | error err => rw [hpp] at h; exact nomatch h
  | ok rp =>
  rw [hpp] at h
  dsimp only at h
  cases rp with
  | true => exact Or.inl rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact Or.inr (Or.inl h)
  cases hwa : r.whnfCore false d a₁ with
  | error err => rw [hwa] at h; exact nomatch h
  | ok a₂ =>
  rw [hwa] at h
  dsimp only at h
  cases hwb : r.whnfCore false d b₁ with
  | error err => rw [hwb] at h; exact nomatch h
  | ok b₂ =>
  rw [hwb] at h
  dsimp only at h
  split at h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a₂, b₂, rfl, rfl, h⟩)

/-- **The inversion of `defeqBody`** (`Kernel/Core.lean`): the syntactic
fast path, the constructor shortcut's two sides (the lazy comparison of
one side's head normal form against the other side) and the lazy
comparison of the pair. -/
theorem defeqBody_inv {d : Nat} {a b : Expr}
    (h : defeqBody μ eager r env d a b = .ok true) :
    a = b ∨
    (∃ w, r.whnf d a = .ok w ∧
      defeqLazy μ eager r env d w b = .ok true) ∨
    (∃ w, r.whnf d b = .ok w ∧
      defeqLazy μ eager r env d a w = .ok true) ∨
    defeqLazy μ eager r env d a b = .ok true := by
  simp only [defeqBody, Bind.bind, Except.bind] at h
  by_cases hab : (a == b) = true
  · exact Or.inl (eq_of_beq hab)
  rw [ite_eq_right hab] at h
  split at h
  · cases hw : r.whnf d a with
    | error err => rw [hw] at h; exact nomatch h
    | ok w =>
    rw [hw] at h
    dsimp only at h
    split at h
    · exact Or.inr (Or.inl ⟨w, rfl, h⟩)
    · exact nomatch h
    · exact Or.inr (Or.inr (Or.inr h))
  · split at h
    · cases hw : r.whnf d b with
      | error err => rw [hw] at h; exact nomatch h
      | ok w =>
      rw [hw] at h
      dsimp only at h
      split at h
      · exact Or.inr (Or.inr (Or.inl ⟨w, rfl, h⟩))
      · exact nomatch h
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))

end ConLeche.Rules
