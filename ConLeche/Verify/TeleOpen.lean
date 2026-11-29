module

public import ConLeche.Kernel.CoreDefs
import ConLeche.Verify.Subst
public import ConLeche.Verify.OpenVars
import ConLeche.Verify.InferLemmas

public section

/-!
# The checker's telescope opener, read as a strip plus a canonical opening

`openPisAtFvars` (the opener every ι pin is stated with) against `stripPis` and
`Expr.instSeq (openFvars d k)` (the opener the folds are built on): both peel outermost-first,
giving the `j`-th binder the free variable at level `d + j`.
-/

namespace ConLeche.Verify

/-! ## The checker's opener, tied to the fold machinery

`openPisAtFvars` is how every *iota* pin is stated — the checked
`iota_j` theorem's telescope is opened at free variables and the
statement's parts are read off with `getAppFn`/`getAppArgs` — while the
capability pins use `stripPis` and the folds were built on
`Expr.instSeq (openFvars d k)`.  The two openers agree: both peel
outermost-first, giving the `j`-th binder the variable at index
`d + j`.  This section is that agreement, so the bottoms inherit
everything the folds built rather than re-deriving it against a
second opener.

`openPisAtFvars` opens with the binder's *own* name and domain and
`openFvars` with canonical ones, so the two bodies are `ErasedEq`: equal up to the free
variables' annotations, which the evaluation does not read. -/

/-- A telescope that opens at a free variable strips.  **The `fvar`
restriction is not cosmetic**: for a general `v` the statement is
false, since `(.bvar 0).instantiate1 v 0 = v` may be a `∀` while
`.bvar 0` is not; the checker only ever opens at variables. -/
theorem stripPis_instantiate1_fvar_isSome_rev {i : Nat}
    {ty : Expr} :
    ∀ (k : Nat) {e : Expr} (j : Nat),
      ((e.instantiate1 (.fvar i ty) j).stripPis k).isSome = true →
      (e.stripPis k).isSome = true := by
  intro k
  induction k with
  | zero => intro e j _; rfl
  | succ k ih =>
    intro e j h
    cases e with
    | forallE ty' body =>
      simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at h ⊢
      exact ih (j + 1) h
    | bvar l =>
      simp only [Expr.instantiate1] at h
      split at h
      · simp only [Expr.stripPis] at h; exact nomatch h
      · split at h <;> (simp only [Expr.stripPis] at h; exact nomatch h)
    | _ => simp only [Expr.instantiate1, Expr.stripPis] at h; exact nomatch h

/-- **The checker's opener, read as a strip plus a canonical
opening.**  `openPisAtFvars` succeeding gives the `stripPis` the fold
machinery wants, an opened body `ErasedEq` to the canonical one, and
the opening variables at their expected indices. -/
theorem openPisAtFvars_stripPis :
    ∀ (k : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {body : Expr},
      openPisAtFvars k e d = some (fvs, body) →
      ∃ bs body₀, e.stripPis k = some (bs, body₀) ∧
        fvs.length = k ∧
        (∀ j, j < k → ∃ ty, fvs[j]? = some (.fvar (d + j) ty)) ∧
        Expr.ErasedEq body
          (Expr.instSeq (openFvars d k) (k - 1) body₀) := by
  intro k
  induction k with
  | zero =>
    intro e d fvs body h
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], e, rfl, rfl, fun j hj => absurd hj (by omega),
      Expr.ErasedEq.rfl _⟩
  | succ k ih =>
    intro e d fvs body h
    match e, h with
    | .forallE dom bodyE, h =>
      simp only [openPisAtFvars] at h
      cases hop : openPisAtFvars k (bodyE.instantiate1 (.fvar d dom))
          (d + 1) with
      | none => rw [hop] at h; exact nomatch h
      | some p =>
        rw [hop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨bs', body₀', hstrip', hlen', hidx', herased'⟩ := ih hop
        have hsome : (bodyE.stripPis k).isSome = true :=
          stripPis_instantiate1_fvar_isSome_rev k 0 (by rw [hstrip']; rfl)
        obtain ⟨⟨bs, body₀⟩, hstrip⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hbody0, -⟩ := Expr.stripPis_instantiate1_eq k 0 hstrip hstrip'
        refine ⟨dom :: bs, body₀, by simp [Expr.stripPis, hstrip],
          by simp [hlen'], ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact ⟨dom, by simp⟩
          | succ j =>
            obtain ⟨ty', hj'⟩ := hidx' j (by omega)
            refine ⟨ty', ?_⟩
            rw [List.getElem?_cons_succ, hj']
            congr 2
            omega
        · rw [openFvars_succ, Nat.add_sub_cancel, Expr.instSeq]
          refine Expr.ErasedEq.trans herased' ?_
          rw [hbody0]
          simp only [Nat.zero_add]
          exact Expr.instSeq_erasedEq _ (k - 1)
            (Expr.ErasedEq.instantiate1 (Expr.ErasedEq.rfl _)
              (show Expr.ErasedEq (Expr.fvar d dom)
                (Expr.fvar d (.sort .zero)) from rfl))

/-! ## The opened statement -/

/-- The opened body is the strip body instantiated at the collected
openers — *exactly*, annotations included (the ErasedEq form is
`openPisAtFvars_stripPis`; the pinned-spine transfers need
equality). -/
theorem openPisAtFvars_instSeq :
    ∀ (k : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {body : Expr}
      {bs : List Expr} {body₀ : Expr},
      openPisAtFvars k e d = some (fvs, body) →
      e.stripPis k = some (bs, body₀) →
      body = Expr.instSeq fvs (k - 1) body₀ := by
  intro k
  induction k with
  | zero =>
    intro e d fvs body bs body₀ h hs
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, rfl⟩ := hs
    rfl
  | succ k ih =>
    intro e d fvs body bs body₀ h hs
    match e, h with
    | .forallE dom bodyE, h =>
      simp only [openPisAtFvars] at h
      cases hop : openPisAtFvars k (bodyE.instantiate1 (.fvar d dom))
          (d + 1) with
      | none => rw [hop] at h; exact nomatch h
      | some p =>
        rw [hop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Expr.stripPis] at hs
        cases hs1 : bodyE.stripPis k with
        | none => rw [hs1] at hs; exact nomatch hs
        | some p1 =>
          rw [hs1] at hs
          simp only [Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp
            (Expr.stripPis_instantiate1_isSome
              (v := .fvar d dom) k 0 (by rw [hs1]; rfl))
          obtain ⟨hbody1, -⟩ := Expr.stripPis_instantiate1_eq k 0 hs1 hq1
          have hihb := ih hop (show Expr.stripPis k
            (bodyE.instantiate1 (Expr.fvar d dom)) =
              some (q1.1, q1.2) from by rw [hq1])
          rw [Nat.zero_add] at hbody1
          rw [hihb, hbody1]
          show _ = Expr.instSeq (Expr.fvar d dom :: p.1) (k + 1 - 1) _
          rw [show Expr.instSeq (Expr.fvar d dom :: p.1) (k + 1 - 1)
              p1.2 = Expr.instSeq p.1 (k + 1 - 1 - 1)
              (p1.2.instantiate1 (.fvar d dom) (k + 1 - 1)) from rfl,
            Nat.add_sub_cancel]

end ConLeche.Verify
