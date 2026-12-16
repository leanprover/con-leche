module

public import ConLeche.Semantics.EvalKit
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
* `eval_abstract1F` / `WD_abstract1F` — closing a binder at ANY annotations: `eval` reads no
  annotation and `abstract1` replaces every leaf of the level, so unlike `eval_abstract1` no
  `fvarConsistent`/`WScoped` premise (the generator's annotations drift: `slotVar` is
  annotated `.sort .zero`);
* `eval_closeLams` / `eval_closeTelescope` — a closed telescope reads as `lamTele` / `piTele`
  of the opened one, its body read at the binders' values (`CloseOk`: each closed rest bounded
  and scoped, the premises of `eval_abstract1F`); `appList_closeLams`;
* `WD_closeLams` (an iff) and `WDTy_closeTelescope` — the invariant along the telescope;
* `evalTele_closeTelescope` — a closed `∀`-telescope's `evalTele` IS the opened telescope, and
  its `piBody` under values is the body at the binders' values (the form `teleS`/`bodyS` of
  `Laws` read), with `stripPis_closeTelescope`;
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

@[fo_def] theorem DefTeleS.openTele_apply (M : Name → List Nat → V) (φ : LevelParam → Nat) :
    ∀ {k : Nat} (bs : List Expr) {ρ : (Fin k → V) → BVarIdx → V} {σ : (Fin k → V) → Nat → V}
      (i : Nat), DefFrame k ρ → DefFrame k σ →
      ConLeche.SetTheory.Tower.DefTeleS k bs.length fun env =>
        openTele M φ (ρ env) (σ env) i bs
  | _, [], _, _, _, _, _ => trivial
  | _, b :: bs, ρ, σ, i, hρ, hσ => by
    refine ⟨DefFun.eval_frame M φ b hσ hρ, ?_⟩
    have hρ' : DefFrame (_ + 1) fun v => ρ (ftail v) := ⟨fun j => (hρ.slot j).weaken⟩
    have hσ' : DefFrame (_ + 1) fun v => setF (σ (ftail v)) i (v 0) :=
      DefFrame.setF_apply i ⟨fun l => (hσ.slot l).weaken⟩ (DefFun.proj 0)
    exact DefTeleS.openTele_apply M φ bs (i + 1) hρ' hσ'

@[fo_def] theorem DefListFun.eval_setFs (M : Name → List Nat → V) (φ : LevelParam → Nat)
    (body : Expr) :
    ∀ {k : Nat} (bs : List Expr) {σ : (Fin k → V) → Nat → V} {ρ : (Fin k → V) → BVarIdx → V}
      (i : Nat), DefFrame k σ → DefFrame k ρ →
      ConLeche.SetTheory.Tower.DefListFun k bs.length fun env as =>
        eval M φ (setFs (σ env) i as) (ρ env) body
  | _, [], σ, ρ, i, hσ, hρ =>
    (DefFun.eval_frame M φ body hσ hρ).congr fun _ => rfl
  | _, _ :: bs, σ, ρ, i, hσ, hρ => by
    have hσ' : DefFrame (_ + 1) fun v => setF (σ (ftail v)) i (v 0) :=
      DefFrame.setF_apply i ⟨fun l => (hσ.slot l).weaken⟩ (DefFun.proj 0)
    have hρ' : DefFrame (_ + 1) fun v => ρ (ftail v) := ⟨fun j => (hρ.slot j).weaken⟩
    exact DefListFun.eval_setFs M φ body bs (i + 1) hσ' hρ'

/-! ## 2. Closing a binder, annotations ignored -/

/-- **Closing a binder, at any annotations** (`eval_abstract1` without `fvarConsistent` and
`WScoped`): abstracting level `d` to the bound variable `k` and reading `x` there is reading
`x` at level `d` — `eval` never reads an annotation, and `abstract1` replaces every leaf of
level `d`, whatever its annotation. -/
theorem eval_abstract1F {d : Nat} (x : V) :
    ∀ {e : Expr} {k : Nat} {σ : Nat → V} {ρ : BVarIdx → V}, e.looseBVarsBounded k = true →
      Expr.fvarsBelow (d + 1) e →
      eval M φ σ (instE k x ρ) (e.abstract1 d k) = eval M φ (setF σ d x) ρ e := by
  intro e
  induction e with
  | bvar i =>
    intro k σ ρ h _
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp [Expr.abstract1, instE, h]
  | fvar idx ty =>
    intro k σ ρ _ hf
    simp only [Expr.fvarsBelow] at hf
    by_cases hi : idx = d
    · subst hi; simp [Expr.abstract1, instE, setF_same]
    · simp only [Expr.abstract1, hi, ite_false, eval_fvar]
      exact (setF_lt x (by omega)).symm
  | sort | const => intro _ _ _ _ _; rfl
  | lit l => intro _ _ _ _ _; cases l <;> rfl
  | app f a ihf iha =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, eval_app, ihf h.1 hf.1, iha h.2 hf.2]
  | lam ty b iht ihb =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, eval_lam, iht h.1 hf.1]; congr 1; funext y
    rw [push_instE]; exact ihb h.2 hf.2
  | forallE ty b iht ihb =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, eval_forallE, iht h.1 hf.1]; congr 1; funext y
    rw [push_instE]; exact ihb h.2 hf.2
  | letE ty v b _ ihv ihb =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, eval_letE, ihv h.1.2 hf.2.1]
    rw [push_instE]; exact ihb h.2 hf.2.2
  | proj s i e ih =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.abstract1, eval_proj, ih h hf]

/-- **Closing a binder, at any annotations**, for the invariant. -/
theorem WD_abstract1F {d : Nat} (x : V) :
    ∀ {e : Expr} {k : Nat} {σ : Nat → V} {ρ : BVarIdx → V}, e.looseBVarsBounded k = true →
      Expr.fvarsBelow (d + 1) e →
      (WellDenoted M φ σ (instE k x ρ) (e.abstract1 d k) ↔ WellDenoted M φ (setF σ d x) ρ e) := by
  intro e
  induction e with
  | bvar i => intro _ _ _ _ _; simp [Expr.abstract1]
  | fvar idx ty =>
    intro _ _ _ _ _
    by_cases hi : idx = d <;> simp [Expr.abstract1, hi]
  | sort | const => intro _ _ _ _ _; simp [Expr.abstract1]
  | lit l => intro _ _ _ _ _; cases l <;> simp [Expr.abstract1]
  | app f a ihf iha =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, WD_app, ihf h.1 hf.1, iha h.2 hf.2, eval_abstract1F x h.1 hf.1,
      eval_abstract1F x h.2 hf.2]
  | lam ty b iht ihb =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, WD_lam, iht h.1 hf.1, eval_abstract1F x h.1 hf.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun y => imp_congr Iff.rfl ?_))
    rw [push_instE]; exact ihb h.2 hf.2
  | forallE ty b iht ihb =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, WD_forallE, iht h.1 hf.1, eval_abstract1F x h.1 hf.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun y => imp_congr Iff.rfl ?_) (forall_congr' fun y => imp_congr Iff.rfl ?_)))
    · rw [push_instE]; exact ihb h.2 hf.2
    · rw [push_instE, eval_abstract1F x h.2 hf.2]
  | letE ty v b _ ihv ihb =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, WD_letE, ihv h.1.2 hf.2.1, eval_abstract1F x h.1.2 hf.2.1]
    refine and_congr Iff.rfl ?_
    rw [push_instE]; exact ihb h.2 hf.2.2
  | proj s i e ih =>
    intro k σ ρ h hf
    simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.abstract1, WD_proj, ih h hf, eval_abstract1F x h hf]

/-! ## 3. Closing a telescope -/

/-- **The syntax of closing `bs` from level `i`** around `body` (by `close`): at each binder
the closed rest has no loose bound variable and its free variables lie at most at the binder's
level — the premises of `eval_abstract1F` (annotations are not compared). -/
def CloseOk (close : List Expr → Nat → Expr → Expr) : Nat → List Expr → Expr → Prop
  | _, [], _ => True
  | i, _ :: bs, body =>
      (close bs (i + 1) body).looseBVarsBounded 0 = true ∧
      Expr.fvarsBelow (i + 1) (close bs (i + 1) body) ∧ CloseOk close (i + 1) bs body

/-- **A closed λ-telescope reads as `lamTele`** of its opened domains, its body read at the
binders' values. -/
theorem eval_closeLams (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat) (body : Expr), CloseOk closeLams i bs body →
      eval M φ σ ρ (closeLams bs i body) =
        lamTele (openTele M φ ρ σ i bs) fun as => eval M φ (setFs σ i as) ρ body
  | [], _, _, _, _ => rfl
  | b :: bs, σ, i, body, ⟨hb, hw, hok⟩ => by
    simp only [closeLams, eval_lam, openTele, lamTele_cons]
    congr 1; funext x
    rw [← instE_zero, eval_abstract1F x hb hw, eval_closeLams ρ bs (setF σ i x) (i + 1) body hok]
    rfl

/-- **A closed ∀-telescope reads as `piTele`** of its opened domains, its body read at the
binders' values. -/
theorem eval_closeTelescope (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat) (body : Expr), CloseOk closeTelescope i bs body →
      eval M φ σ ρ (closeTelescope bs i body) =
        piTele (openTele M φ ρ σ i bs) fun as => eval M φ (setFs σ i as) ρ body
  | [], _, _, _, _ => rfl
  | b :: bs, σ, i, body, ⟨hb, hw, hok⟩ => by
    simp only [closeTelescope, eval_forallE, openTele, piTele_cons]
    congr 1; funext x
    rw [← instE_zero, eval_abstract1F x hb hw,
      eval_closeTelescope ρ bs (setF σ i x) (i + 1) body hok]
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
  | b :: bs, σ, i, ⟨hb, hw, hok⟩ => by
    simp only [closeLams, WD_lam, WDOpen]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [← instE_zero, WD_abstract1F x hb hw]
    exact WD_closeLams ρ body bs (setF σ i x) (i + 1) hok

/-- **A closed ∀-telescope is a graded type** where its domains are graded types along every
fit and its body is one at the binders' values. -/
theorem WDTy_closeTelescope (ρ : BVarIdx → V) (body : Expr) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat), CloseOk closeTelescope i bs body →
      WDOpen M φ ρ (fun σ' => WellDenotedTy M φ σ' ρ body) σ i bs →
      WellDenotedTy M φ σ ρ (closeTelescope bs i body)
  | [], _, _, _, h => h
  | b :: bs, σ, i, ⟨hb, hw, hok⟩, ⟨hwb, htb, hrest⟩ => by
    refine ⟨?_, by simp only [closeTelescope, eval_forallE]; exact IsTy_piV⟩
    simp only [closeTelescope, WD_forallE]
    refine ⟨hwb, htb, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← instE_zero, WD_abstract1F x hb hw]
      exact (WDTy_closeTelescope ρ body bs (setF σ i x) (i + 1) hok (hrest x hx)).1
    · rw [← instE_zero, eval_abstract1F x hb hw]
      exact (WDTy_closeTelescope ρ body bs (setF σ i x) (i + 1) hok (hrest x hx)).2

/-- `WDOpen` is monotone in its body predicate. -/
theorem WDOpen.mono {ρ : BVarIdx → V} {P Q : (Nat → V) → Prop}
    (hPQ : ∀ σ, P σ → Q σ) : ∀ {σ : Nat → V} {i : Nat} {bs : List Expr},
      WDOpen M φ ρ P σ i bs → WDOpen M φ ρ Q σ i bs
  | _, _, [], h => hPQ _ h
  | _, _, _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x hx => WDOpen.mono hPQ (h3 x hx)⟩

/-! ## 4. Opening -/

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

/-! ## 5. A closed ∀-telescope's value telescope and body -/

/-- Abstraction keeps a `∀`-telescope's binders. -/
theorem stripPis_isSome_abstract1 {d : Nat} :
    ∀ (n : Nat) {e : Expr} (k : Nat), (e.stripPis n).isSome = true →
      ((e.abstract1 d k).stripPis n).isSome = true
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, k, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.abstract1, Expr.stripPis, Option.isSome_map]
    exact stripPis_isSome_abstract1 n (k + 1) h

/-- **The value telescope and body of an abstracted `∀`-telescope** (`eval_abstract1F` along
the binders). -/
theorem evalTele_abstract1F {d : Nat} (x : V) :
    ∀ (n : Nat) {e : Expr} {k : Nat} {σ : Nat → V} {ρ : BVarIdx → V},
      (e.stripPis n).isSome = true → e.looseBVarsBounded k = true → Expr.fvarsBelow (d + 1) e →
      evalTele M φ σ n (instE k x ρ) (e.abstract1 d k) = evalTele M φ (setF σ d x) n ρ e ∧
      ∀ as : List V, as.length = n →
        eval M φ σ (pushList as (instE k x ρ)) (piBody n (e.abstract1 d k)) =
          eval M φ (setF σ d x) (pushList as ρ) (piBody n e)
  | 0, e, k, σ, ρ, _, hb, hf => by
    refine ⟨rfl, fun as has => ?_⟩
    rw [List.length_eq_zero_iff.mp has]
    exact eval_abstract1F x hb hf
  | n + 1, .forallE A B, k, σ, ρ, hs, hb, hf => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    refine ⟨?_, fun as has => ?_⟩
    · simp only [Expr.abstract1, evalTele, eval_abstract1F x hb.1 hf.1]
      congr 1; funext a
      rw [push_instE]; exact (evalTele_abstract1F x n hs hb.2 hf.2).1
    · obtain ⟨a, as, rfl⟩ : ∃ a as', as = a :: as' := by
        cases as with
        | nil => exact absurd has (by simp)
        | cons a as' => exact ⟨a, as', rfl⟩
      simp only [Expr.abstract1, piBody, pushList]
      rw [push_instE]
      exact (evalTele_abstract1F x n hs hb.2 hf.2).2 as (by simpa using has)

/-- A closed `∀`-telescope has its binders. -/
theorem stripPis_closeTelescope :
    ∀ (bs : List Expr) (i : Nat) (body : Expr),
      ((closeTelescope bs i body).stripPis bs.length).isSome = true
  | [], _, _ => rfl
  | _ :: bs, i, body => by
    simp only [closeTelescope, List.length_cons, Expr.stripPis, Option.isSome_map]
    exact stripPis_isSome_abstract1 _ 0 (stripPis_closeTelescope bs (i + 1) body)

/-- **A closed `∀`-telescope's value telescope is the opened one, and its body read under
values is the body read at the binders' values.** -/
theorem evalTele_closeTelescope (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat} {body : Expr}, CloseOk closeTelescope i bs body →
      evalTele M φ σ bs.length ρ (closeTelescope bs i body) = openTele M φ ρ σ i bs ∧
      ∀ as : List V, as.length = bs.length →
        eval M φ σ (pushList as ρ) (piBody bs.length (closeTelescope bs i body)) =
          eval M φ (setFs σ i as) ρ body
  | [], σ, i, body, _ => ⟨rfl, fun as has => by rw [List.length_eq_zero_iff.mp has]; rfl⟩
  | b :: bs, σ, i, body, ⟨hb, hw, hok⟩ => by
    have hs := stripPis_closeTelescope bs (i + 1) body
    refine ⟨?_, fun as has => ?_⟩
    · simp only [closeTelescope, List.length_cons, evalTele, openTele]
      congr 1; funext a
      rw [← instE_zero, (evalTele_abstract1F (M := M) (φ := φ) a bs.length hs hb hw).1]
      exact (evalTele_closeTelescope ρ bs hok).1
    · obtain ⟨a, as, rfl⟩ : ∃ a as', as = a :: as' := by
        cases as with
        | nil => exact absurd has (by simp)
        | cons a as' => exact ⟨a, as', rfl⟩
      simp only [closeTelescope, List.length_cons, piBody, pushList, setFs_cons]
      rw [← instE_zero,
        (evalTele_abstract1F (M := M) (φ := φ) a bs.length hs hb hw).2 as (by simpa using has)]
      exact (evalTele_closeTelescope ρ bs hok).2 as (by simpa using has)

end ConLeche.Sem
