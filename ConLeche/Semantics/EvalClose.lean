module

public import ConLeche.Semantics.EvalTele
public import ConLeche.Kernel.Inductives.GenRec

@[expose] public section

/-!
# Opened telescopes closed again, on values (task NOTERM, wave B, L5 Gen)

The generator closes opened telescopes back into binders: `closeLams` (the rules' `λ`s,
`Kernel/Inductives/GenRec.lean`) and `closeTelescope` (the recursor types' and the minor
premises' `∀`s, `Kernel/Inductives/Positivity.lean`); the stored rule is opened again by
`openLamsM` (`Model/Inductives/GenRuleSyn.lean`, moved here).  On values each is a
telescope construction of the library (`SetModel/PiTele.lean`):

* `setFs σ i as` — `σ` with the levels `i, i + 1, …` set to `as` (the opened binders' values);
* `openTele M φ ρ σ i bs` — the value telescope of opened domains `bs` (binder `k` at level
  `i + k`, read with the earlier binders' values set);
* `eval_closeLams` / `eval_closeTelescope` — a closed telescope reads as `lamTele` / `piTele`
  of the opened one, its body read at the binders' values (`CloseOk`: each abstraction's
  syntax, the premises of `eval_abstract1`);
* `WD_closeLams` (an iff) and `WDTy_closeTelescope` — the invariant along the telescope;
* `eval_openLamsM` — the converse reading: a term whose first `n` binders `openLamsM` opens
  reads as `lamTele` of the opened domains, its body at the binders' values (`eval_open`).

These replace `open_of_erasedEq_closeLams`/`open_of_erasedEq_closeTelescope`, `readLamBs` and
the λ-tower readings (`mkLamsAV`) of the old generated-recursor files.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level LevelParam BVarIdx push closeLams closeTelescope)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}

/-! ## 1. Valuations and opened telescopes -/

/-- `σ` with the levels `i, i + 1, …` set to the values `as`. -/
def setFs (σ : Nat → V) (i : Nat) : List V → Nat → V
  | [] => σ
  | a :: as => setFs (setF σ i a) (i + 1) as

omit [SetTheory V] in
@[simp] theorem setFs_nil (σ : Nat → V) (i : Nat) : setFs σ i [] = σ := rfl
omit [SetTheory V] in
theorem setFs_cons (σ : Nat → V) (i : Nat) (a : V) (as : List V) :
    setFs σ i (a :: as) = setFs (setF σ i a) (i + 1) as := rfl

omit [SetTheory V] in
/-- Below the first set level, `setFs` is `σ`. -/
theorem setFs_lt : ∀ (as : List V) {σ : Nat → V} {i l : Nat}, l < i → setFs σ i as l = σ l
  | [], _, _, _, _ => rfl
  | a :: as, σ, i, l, h => by
    rw [setFs_cons, setFs_lt as (Nat.lt_succ_of_lt h), setF_lt a h]

/-- At the set levels, `setFs` reads the values. -/
theorem setFs_at : ∀ (as : List V) {σ : Nat → V} {i k : Nat}, k < as.length →
    setFs σ i as (i + k) = as.getD k empty
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, σ, i, 0, _ => by
    rw [setFs_cons, setFs_lt as (by omega), Nat.add_zero, setF_same]; rfl
  | a :: as, σ, i, k + 1, h => by
    rw [setFs_cons, show i + (k + 1) = i + 1 + k by omega,
      setFs_at as (by simpa using h)]; rfl

omit [SetTheory V] in
/-- Past the set levels, `setFs` is `σ`. -/
theorem setFs_ge : ∀ (as : List V) {σ : Nat → V} {i l : Nat}, i + as.length ≤ l →
    setFs σ i as l = σ l
  | [], _, _, _, _ => rfl
  | a :: as, σ, i, l, h => by
    rw [setFs_cons, setFs_ge as (by simp at h; omega)]
    simp only [setF]; rw [ite_eq_right_iff.mpr (by intro h'; simp at h; omega)]

omit [SetTheory V] in
/-- `setFs` appends. -/
theorem setFs_append : ∀ (as bs : List V) (σ : Nat → V) (i : Nat),
    setFs σ i (as ++ bs) = setFs (setFs σ i as) (i + as.length) bs
  | [], bs, σ, i => by simp
  | a :: as, bs, σ, i => by
    rw [List.cons_append, setFs_cons, setFs_cons, setFs_append as bs, List.length_cons,
      show i + 1 + as.length = i + (as.length + 1) by omega]

variable (M φ) in
/-- **The value telescope of opened domains** `bs`, binder `k` at level `i + k`: each domain
read at `σ` with the earlier binders' values set. -/
noncomputable def openTele (ρ : BVarIdx → V) : (σ : Nat → V) → (i : Nat) → (bs : List Expr) →
    TeleS V bs.length
  | _, _, [] => .nil
  | σ, i, b :: bs => .cons (eval M φ σ ρ b) fun x => openTele ρ (setF σ i x) (i + 1) bs

/-! ## 2. Closing -/

/-- **The syntax of closing `bs` from level `i`** around `body` (by `close`): at each binder
the closed rest is annotated consistently at the binder's level, has no loose bound variable
and is scoped below the next level — the premises of `eval_abstract1`. -/
def CloseOk (close : List Expr → Nat → Expr → Expr) : Nat → List Expr → Expr → Prop
  | _, [], _ => True
  | i, _ :: bs, body =>
    (∃ ty, Expr.fvarConsistent i ty (close bs (i + 1) body)) ∧
      (close bs (i + 1) body).looseBVarsBounded 0 = true ∧
      Expr.WScoped (i + 1) (close bs (i + 1) body) ∧ CloseOk close (i + 1) bs body

/-- **A closed λ-telescope reads as `lamTele`** of its opened domains, its body read at the
binders' values. -/
theorem eval_closeLams (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat) (body : Expr), CloseOk closeLams i bs body →
      eval M φ σ ρ (closeLams bs i body) =
        lamTele (openTele M φ ρ σ i bs) fun as => eval M φ (setFs σ i as) ρ body
  | [], _, _, _, _ => rfl
  | b :: bs, σ, i, body, ⟨⟨ty, hc⟩, hb, hw, hok⟩ => by
    simp only [closeLams, eval_lam, openTele, lamTele_cons]
    congr 1; funext x
    rw [eval_abstract1 hc hb hw x ρ, eval_closeLams ρ bs (setF σ i x) (i + 1) body hok]
    rfl

/-- **A closed ∀-telescope reads as `piTele`** of its opened domains, its body read at the
binders' values. -/
theorem eval_closeTelescope (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat) (body : Expr), CloseOk closeTelescope i bs body →
      eval M φ σ ρ (closeTelescope bs i body) =
        piTele (openTele M φ ρ σ i bs) fun as => eval M φ (setFs σ i as) ρ body
  | [], _, _, _, _ => rfl
  | b :: bs, σ, i, body, ⟨⟨ty, hc⟩, hb, hw, hok⟩ => by
    simp only [closeTelescope, eval_forallE, openTele, piTele_cons]
    congr 1; funext x
    rw [eval_abstract1 hc hb hw x ρ, eval_closeTelescope ρ bs (setF σ i x) (i + 1) body hok]
    rfl

variable (M φ) in
/-- **The invariant along an opened telescope**: each domain graded and a type, along every
fit, and the body graded at the binders' values. -/
def WDOpen (ρ : BVarIdx → V) (P : (Nat → V) → Prop) : (σ : Nat → V) → Nat → List Expr → Prop
  | σ, _, [] => P σ
  | σ, i, b :: bs => WellDenoted M φ σ ρ b ∧ IsTy (eval M φ σ ρ b) ∧
      ∀ x, x ∈ˢ eval M φ σ ρ b → WDOpen ρ P (setF σ i x) (i + 1) bs

/-- **A closed λ-telescope is graded** iff its domains are, along every fit, and its body at
the binders' values. -/
theorem WD_closeLams (ρ : BVarIdx → V) (body : Expr) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat), CloseOk closeLams i bs body →
      (WellDenoted M φ σ ρ (closeLams bs i body) ↔
        WDOpen M φ ρ (fun σ' => WellDenoted M φ σ' ρ body) σ i bs)
  | [], _, _, _ => Iff.rfl
  | b :: bs, σ, i, ⟨⟨ty, hc⟩, hb, hw, hok⟩ => by
    simp only [closeLams, WD_lam, WDOpen]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [WD_abstract1 hc hb hw x ρ]
    exact WD_closeLams ρ body bs (setF σ i x) (i + 1) hok

/-- **A closed ∀-telescope is a graded type** where its domains are graded types along every
fit and its body is one at the binders' values. -/
theorem WDTy_closeTelescope (ρ : BVarIdx → V) (body : Expr) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat), CloseOk closeTelescope i bs body →
      WDOpen M φ ρ (fun σ' => WellDenotedTy M φ σ' ρ body) σ i bs →
      WellDenotedTy M φ σ ρ (closeTelescope bs i body)
  | [], _, _, _, h => h
  | b :: bs, σ, i, ⟨⟨ty, hc⟩, hb, hw, hok⟩, ⟨hwb, htb, hrest⟩ => by
    refine ⟨?_, by simp only [closeTelescope, eval_forallE]; exact IsTy_piV⟩
    simp only [closeTelescope, WD_forallE]
    refine ⟨hwb, htb, fun x hx => ?_, fun x hx => ?_⟩
    · rw [WD_abstract1 hc hb hw x ρ]
      exact (WDTy_closeTelescope ρ body bs (setF σ i x) (i + 1) hok (hrest x hx)).1
    · rw [eval_abstract1 hc hb hw x ρ]
      exact (WDTy_closeTelescope ρ body bs (setF σ i x) (i + 1) hok (hrest x hx)).2

/-- `WDOpen` is monotone in its body predicate. -/
theorem WDOpen.mono {ρ : BVarIdx → V} {P Q : (Nat → V) → Prop}
    (hPQ : ∀ σ, P σ → Q σ) : ∀ {σ : Nat → V} {i : Nat} {bs : List Expr},
      WDOpen M φ ρ P σ i bs → WDOpen M φ ρ Q σ i bs
  | _, _, [], h => hPQ _ h
  | _, _, _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x hx => WDOpen.mono hPQ (h3 x hx)⟩

/-! ## 3. Opening -/

/-- Open `n` leading λs at the levels `j, j+1, …` (each binder's domain instantiated at the
earlier levels, as a λ is read): the binders and the body. -/
def openLamsM : Nat → Expr → Nat → Option (List Expr × Expr)
  | 0, e, _ => some ([], e)
  | n + 1, .lam dom body, j =>
    (openLamsM n (body.instantiate1 (.fvar j dom)) (j + 1)).map
      fun (o : List Expr × Expr) => (dom :: o.1, o.2)
  | _ + 1, _, _ => none

/-- **A term whose first `n` λs `openLamsM` opens reads as `lamTele`** of the opened domains,
its body at the binders' values (`eval_open`; the term scoped below the first level). -/
theorem eval_openLamsM (ρ : BVarIdx → V) :
    ∀ (n : Nat) {e : Expr} {j : Nat} {bs : List Expr} {r : Expr} (σ : Nat → V),
      openLamsM n e j = some (bs, r) → Expr.fvarsBelow j e →
      eval M φ σ ρ e = lamTele (openTele M φ ρ σ j bs) fun as => eval M φ (setFs σ j as) ρ r
  | 0, e, j, bs, r, σ, h, _ => by
    simp only [openLamsM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | n + 1, .lam dom body, j, bs, r, σ, h, hf => by
    simp only [openLamsM] at h
    cases hi : openLamsM n (body.instantiate1 (.fvar j dom)) (j + 1) with
    | none => rw [hi] at h; exact nomatch h
    | some o =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [eval_lam, openTele, lamTele_cons]
      congr 1; funext x
      rw [← eval_open (ty := dom) hf.2 x ρ,
        eval_openLamsM ρ n (setF σ j x) hi (Expr.fvarsBelow_instantiate1 0 hf.2)]
      rfl
  | _ + 1, .bvar _, _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, _, h, _
  | _ + 1, .sort _, _, _, _, _, h, _ | _ + 1, .const _ _, _, _, _, _, h, _
  | _ + 1, .app _ _, _, _, _, _, h, _ | _ + 1, .forallE _ _, _, _, _, _, h, _
  | _ + 1, .letE _ _ _, _, _, _, _, h, _ | _ + 1, .lit _, _, _, _, _, h, _
  | _ + 1, .proj _ _ _, _, _, _, _, h, _ => nomatch h

/-- The opened binders are `n`. -/
theorem openLamsM_length :
    ∀ (n : Nat) {e : Expr} {j : Nat} {bs : List Expr} {r : Expr},
      openLamsM n e j = some (bs, r) → bs.length = n
  | 0, e, j, bs, r, h => by
    simp only [openLamsM, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, .lam dom body, j, bs, r, h => by
    simp only [openLamsM] at h
    cases hi : openLamsM n (body.instantiate1 (.fvar j dom)) (j + 1) with
    | none => rw [hi] at h; exact nomatch h
    | some o =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, openLamsM_length n (bs := o.1) (r := o.2) (by rw [hi])]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .forallE _ _, _, _, _, h | _ + 1, .letE _ _ _, _, _, _, h
  | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => nomatch h

/-- **A closed λ-telescope applied to a fitting spine** is its body at the spine's values. -/
theorem appList_closeLams (ρ : BVarIdx → V) {bs : List Expr} {σ : Nat → V} {i : Nat}
    {body : Expr} (hok : CloseOk closeLams i bs body) {as : List V}
    (hfit : FitsS (openTele M φ ρ σ i bs) as) :
    appList (eval M φ σ ρ (closeLams bs i body)) as = eval M φ (setFs σ i as) ρ body := by
  rw [eval_closeLams ρ bs σ i body hok, appList_lamTele _ hfit]

end ConLeche.Sem
