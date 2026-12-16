module

public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.Inductives.ClassGenScope

@[expose] public section

/-!
# The generator's terms, read on values (task NOTERM, wave B, L5 Gen bulk F1)

The value readings of the generator's terms (`Kernel/Inductives/GenRec.lean`) at any model
`M` and level valuation `φ`, under `ClassGenScoped g`.  The opened telescopes the generator
builds from (`openPisAtFvars`) read as the value telescopes of the terms they open, so every
reading is independent of the depth a term is built at.

* `FitsS_of_heq`, `piTele_of_heq`, `lamTele_of_heq`, `heq_cons` — telescopes of different
  spellings (an `openTele` over a list, an `evalTele` at a count) compared heterogeneously;
* `evalTele_open`, `fvarsBelow_piBodyE`, `stripPis_isSome_le`,
  `stripPis_isSome_of_inst_fvar`, `stripPis_isSome_of_openPisAtFvars`, `stripPis_piBody`,
  `piBody_instantiate1` — the telescope kit;
* `openTele_openPisAtFvars` — an opened telescope's binders are the term's value telescope,
  its body at the binders' values the term's body (the converse of
  `evalTele_closeTelescope`);
* `FitsS_openTele_append`, `piTele_openTele_append`, `lamTele_openTele_append` — appended
  opened telescopes split;
* `closeOk_closeTelescope_of_scoped`, `closeOk_closeLams_of_scoped` — `CloseOk` from `ScB`;
* `eval_fvars_setFs`, `eval_fvars_setFsAt` — spines of opened variables read the values;
* `evalTele_classGenRecTy` — the generated recursor type: its binders, its value telescope (the
  opened prefix, index binders and major), its body (the motive slot applied);
* `evalTele_instPisWith` — a telescope instantiated at closed arguments;
* `eval_classMajor` — a class's index binders and major, opened at `d ≥ nP`;
* `eval_motiveTy` — a class's motive type.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS HasTele HasListFun)
open ConLeche (Expr Name Level LevelParam BVarIdx push)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}

/-! ## 1. Telescopes of different spellings -/

/-- **Two telescopes of equal length that are heterogeneously equal fit alike.** -/
theorem FitsS_of_heq {n m : Nat} (h : n = m) {T : TeleS V n} {T' : TeleS V m} (hT : HEq T T')
    (as : List V) : FitsS T as ↔ FitsS T' as := by
  subst h; cases hT; exact Iff.rfl

theorem piTele_of_heq {n m : Nat} (h : n = m) {T : TeleS V n} {T' : TeleS V m} (hT : HEq T T')
    (B : List V → V) {hTn : HasTele T} {hTm : HasTele T'}
    {hBn : ConLeche.SetTheory.Tower.HasListFun n B}
    {hBm : ConLeche.SetTheory.Tower.HasListFun m B} :
    piTele T B hTn hBn = piTele T' B hTm hBm := by
  subst h; cases hT; rfl

theorem lamTele_of_heq {n m : Nat} (h : n = m) {T : TeleS V n} {T' : TeleS V m} (hT : HEq T T')
    (B : List V → V) {hTn : HasTele T} {hTm : HasTele T'}
    {hBn : ConLeche.SetTheory.Tower.HasListFun n B}
    {hBm : ConLeche.SetTheory.Tower.HasListFun m B} :
    lamTele T B hTn hBn = lamTele T' B hTm hBm := by
  subst h; cases hT; rfl

omit [SetTheory V] in
theorem heq_cons {n m : Nat} (h : n = m) (A : V) {T : V → TeleS V n} {T' : V → TeleS V m}
    (hT : ∀ a, HEq (T a) (T' a)) : HEq (TeleS.cons A T) (TeleS.cons A T') := by
  subst h
  have : T = T' := funext fun a => eq_of_heq (hT a)
  subst this; rfl

/-! ## 2. `evalTele` along the free-variable valuation -/

/-- The body of a telescope keeps its free variables below. -/
theorem fvarsBelow_piBodyE {d : Nat} : ∀ (n : Nat) {e : Expr}, Expr.fvarsBelow d e →
    Expr.fvarsBelow d (piBody n e)
  | 0, _, h => h
  | n + 1, .forallE _ _, h => fvarsBelow_piBodyE n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

/-- Instantiating at a free variable keeps the binders. -/
theorem stripPis_isSome_of_inst_fvar {d : Nat} {ty : Expr} :
    ∀ (n : Nat) (b : Expr) (k : Nat),
      ((b.instantiate1 (.fvar d ty) k).stripPis n).isSome = true → (b.stripPis n).isSome = true
  | 0, _, _, _ => rfl
  | n + 1, .forallE A C, k, h => by
    simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at h ⊢
    exact stripPis_isSome_of_inst_fvar n C (k + 1) h
  | n + 1, .bvar i, k, h => by
    simp only [Expr.instantiate1] at h
    split at h
    · simp [Expr.stripPis] at h
    · split at h <;> simp [Expr.stripPis] at h
  | n + 1, .fvar _ _, _, h | n + 1, .sort _, _, h | n + 1, .const _ _, _, h
  | n + 1, .app _ _, _, h | n + 1, .lam _ _, _, h | n + 1, .letE _ _ _, _, h
  | n + 1, .lit _, _, h | n + 1, .proj _ _ _, _, h => by
    simp [Expr.instantiate1, Expr.stripPis] at h

/-- **Opening a binder of a telescope at a free variable** (`eval_open` for `evalTele`): the
opened telescope at `setF σ d x` is the telescope under `x`, and so is its body. -/
theorem evalTele_open {σ : Nat → V} {d : Nat} (x : V) {dom : Expr} (n : Nat) {b : Expr}
    (k : Nat) (ρ : BVarIdx → V) (hb : Expr.fvarsBelow d b) (hs : (b.stripPis n).isSome = true) :
    evalTele M φ (setF σ d x) n ρ (b.instantiate1 (.fvar d dom) k) =
        evalTele M φ σ n (instE k x ρ) b ∧
      ∀ as : List V, as.length = n →
        eval M φ (setF σ d x) (pushList as ρ) (piBody n (b.instantiate1 (.fvar d dom) k)) =
          eval M φ σ (pushList as (instE k x ρ)) (piBody n b) := by
  have hσ : ∀ l, l < d → setF σ d x l = σ l := fun l hl => setF_lt x hl
  obtain ⟨-, h1, h2⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := setF σ d x)
    (a := .fvar d dom) rfl n b k ρ hs
  rw [eval_fvar, setF_same] at h1 h2
  refine ⟨h1.trans (evalTele_congr_σ hσ n _ hb), fun as has => (h2 as has).trans ?_⟩
  exact eval_congr_σ hσ _ (fvarsBelow_piBodyE n hb)

/-! ## 3. Opening a telescope at free variables -/

/-- An opened telescope had its binders. -/
theorem stripPis_isSome_of_openPisAtFvars :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {body : Expr},
      ConLeche.openPisAtFvars n e d = some (fvs, body) → (e.stripPis n).isSome = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, .forallE dom b, d, fvs, body, h => by
    simp only [ConLeche.openPisAtFvars] at h
    simp only [Expr.stripPis, Option.isSome_map]
    cases hrec : ConLeche.openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some p =>
      exact stripPis_isSome_of_inst_fvar n b 0 (stripPis_isSome_of_openPisAtFvars n hrec)
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h

/-- **A telescope opened at free variables reads as its value telescope** (the converse of
`evalTele_closeTelescope`): the opened binders' domains, as an `openTele` from level `d`, are
the telescope's `evalTele` (heterogeneously: the lengths agree), and the opened body at the
binders' values is the telescope's body under them. -/
theorem openTele_openPisAtFvars (ρ : BVarIdx → V) :
    ∀ (n : Nat) {ty : Expr} {d : Nat} {fvs : List Expr} {body : Expr} (σ : Nat → V),
      ConLeche.openPisAtFvars n ty d = some (fvs, body) → Expr.fvarsBelow d ty →
      fvs.length = n ∧
      HEq (openTele M φ ρ σ d (fvs.map Expr.fvarTypeD)) (evalTele M φ σ n ρ ty) ∧
      ∀ as : List V, as.length = n →
        eval M φ (setFs σ d as) ρ body = eval M φ σ (pushList as ρ) (piBody n ty)
  | 0, ty, d, fvs, body, σ, h, _ => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, HEq.rfl, fun as has => ?_⟩
    rw [List.length_eq_zero_iff.mp has]; rfl
  | n + 1, .forallE dom b, d, fvs, body, σ, h, hb => by
    simp only [ConLeche.openPisAtFvars] at h
    cases hrec : ConLeche.openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some p =>
      obtain ⟨fvs', e⟩ := p
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := stripPis_isSome_of_inst_fvar n b 0 (stripPis_isSome_of_openPisAtFvars n hrec)
      have hb' : Expr.fvarsBelow (d + 1) (b.instantiate1 (.fvar d dom)) :=
        Expr.fvarsBelow_instantiate1 0 hb.2
      have ih := fun x => openTele_openPisAtFvars ρ n (setF σ d x) hrec hb'
      have ho := fun x => evalTele_open (M := M) (φ := φ) (σ := σ) x (dom := dom) n 0 ρ hb.2 hs
      refine ⟨by simp [(ih empty).1], ?_, fun as has => ?_⟩
      · show HEq (TeleS.cons (eval M φ σ ρ dom) fun x =>
            openTele M φ ρ (setF σ d x) (d + 1) (fvs'.map Expr.fvarTypeD))
          (TeleS.cons (eval M φ σ ρ dom) fun a => evalTele M φ σ n (push a ρ) b)
        refine heq_cons (by simp [(ih empty).1]) _ fun x => ?_
        rw [← instE_zero, ← (ho x).1]
        exact (ih x).2.1
      · obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
          cases as with
          | nil => simp at has
          | cons a as' => exact ⟨a, as', rfl⟩
        have hl : as'.length = n := by simpa using has
        rw [setFs_cons, (ih a).2.2 as' hl, (ho a).2 as' hl, instE_zero]
        rfl
  | _ + 1, .bvar _, _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, _, h, _
  | _ + 1, .sort _, _, _, _, _, h, _ | _ + 1, .const _ _, _, _, _, _, h, _
  | _ + 1, .app _ _, _, _, _, _, h, _ | _ + 1, .lam _ _, _, _, _, _, h, _
  | _ + 1, .letE _ _ _, _, _, _, _, h, _ | _ + 1, .lit _, _, _, _, _, h, _
  | _ + 1, .proj _ _ _, _, _, _, _, h, _ => by simp [ConLeche.openPisAtFvars] at h

/-- **A fit of an appended opened telescope splits** at the first part's length: the first
part's fit, then the second's from the levels past it, at the first part's values. -/
theorem FitsS_openTele_append (ρ : BVarIdx → V) :
    ∀ (bs cs : List Expr) (σ : Nat → V) (i : Nat) {as ds : List V}, as.length = bs.length →
      (FitsS (openTele M φ ρ σ i (bs ++ cs)) (as ++ ds) ↔
        FitsS (openTele M φ ρ σ i bs) as ∧
          FitsS (openTele M φ ρ (setFs σ i as) (i + bs.length) cs) ds)
  | [], cs, σ, i, as, ds, h => by
    rw [List.length_eq_zero_iff.mp h]
    simp [openTele]
  | b :: bs, cs, σ, i, as, ds, h => by
    obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
      cases as with
      | nil => simp at h
      | cons a as' => exact ⟨a, as', rfl⟩
    have hl : as'.length = bs.length := by simpa using h
    simp only [List.cons_append, openTele, FitsS, setFs_cons, List.length_cons]
    rw [FitsS_openTele_append ρ bs cs (setF σ i a) (i + 1) hl,
      show i + 1 + bs.length = i + (bs.length + 1) by omega, and_assoc]

@[fo_def] theorem DefListTeleS.openTele_setFs (M : Name → List Nat → V) (φ : LevelParam → Nat)
    (cs : List Expr) :
    ∀ {k : Nat} (bs : List Expr) {ρ : (Fin k → V) → BVarIdx → V} {σ : (Fin k → V) → Nat → V}
      (i j : Nat), DefFrame k ρ → DefFrame k σ →
      ConLeche.SetTheory.Tower.DefListTeleS k bs.length cs.length fun env as =>
        openTele M φ (ρ env) (setFs (σ env) i as) j cs
  | _, [], ρ, σ, _, j, hρ, hσ => DefTeleS.openTele_apply M φ cs j hρ hσ
  | _, _ :: bs, ρ, σ, i, j, hρ, hσ => by
    have hρ' : DefFrame (_ + 1) fun v => ρ (ftail v) := ⟨fun l => (hρ.slot l).weaken⟩
    have hσ' : DefFrame (_ + 1) fun v => setF (σ (ftail v)) i (v 0) :=
      DefFrame.setF_apply i ⟨fun l => (hσ.slot l).weaken⟩ (DefFun.proj 0)
    exact DefListTeleS.openTele_setFs M φ cs bs (i + 1) j hρ' hσ'

theorem hasListFun_cast {k n m : Nat} (h : n = m) {Q : (Fin k → V) → List V → V}
    (hQ : ConLeche.SetTheory.Tower.DefListFun k n Q) :
    ConLeche.SetTheory.Tower.DefListFun k m Q := by
  subst h; exact hQ

/-- **The function space of an appended opened telescope** is the nested one. -/
theorem piTele_openTele_append (ρ : BVarIdx → V) (B : List V → V) :
    ∀ (bs cs : List Expr) (σ : Nat → V) (i : Nat)
      {hB : HasListFun (bs ++ cs).length B}
      {hBas : ∀ as, HasListFun cs.length fun ds => B (as ++ ds)},
      piTele (openTele M φ ρ σ i (bs ++ cs)) B
        (DefTeleS.openTele_apply M φ (bs ++ cs) i (DefFrame.const ρ) (DefFrame.const σ)) hB =
        piTele (openTele M φ ρ σ i bs)
          (fun as => piTele (openTele M φ ρ (setFs σ i as) (i + bs.length) cs)
            (fun ds => B (as ++ ds))
            (DefTeleS.openTele_apply M φ cs (i + bs.length) (DefFrame.const ρ)
              (DefFrame.const (setFs σ i as)))
            (hBas as))
          (DefTeleS.openTele_apply M φ bs i (DefFrame.const ρ) (DefFrame.const σ))
          (ConLeche.SetModel.DefListFun.piTele_tail
            (DefListTeleS.openTele_setFs M φ cs bs i (i + bs.length)
              (DefFrame.const ρ) (DefFrame.const σ))
            (hasListFun_cast (by simp [Nat.add_comm]) hB))
  | [], cs, σ, i, hB, hBas => by
    simp only [List.nil_append, openTele, List.length_nil, Nat.add_zero, setFs_nil, piTele_nil]
  | b :: bs, cs, σ, i, hB, hBas => by
    simp only [List.cons_append, openTele, List.length_cons]
    rw [piTele_cons, piTele_cons]
    refine piV_congr fun x _ => ?_
    have hB' : HasListFun (bs ++ cs).length fun as => B (x :: as) :=
      ConLeche.SetTheory.Tower.HasListFun.step
        (hasListFun_cast (by simp) hB) x
    have ih := piTele_openTele_append ρ (fun as => B (x :: as)) bs cs (setF σ i x) (i + 1)
      (hB := hB') (hBas := fun as => hBas (x :: as))
    refine ih.trans (piTele_congr _ fun as _ => ?_)
    simp only [setFs_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]
    rfl

/-- **The λ-abstraction over an appended opened telescope** is the nested one. -/
theorem lamTele_openTele_append (ρ : BVarIdx → V) (B : List V → V) :
    ∀ (bs cs : List Expr) (σ : Nat → V) (i : Nat)
      {hB : HasListFun (bs ++ cs).length B}
      {hBas : ∀ as, HasListFun cs.length fun ds => B (as ++ ds)},
      lamTele (openTele M φ ρ σ i (bs ++ cs)) B
        (DefTeleS.openTele_apply M φ (bs ++ cs) i (DefFrame.const ρ) (DefFrame.const σ)) hB =
        lamTele (openTele M φ ρ σ i bs)
          (fun as => lamTele (openTele M φ ρ (setFs σ i as) (i + bs.length) cs)
            (fun ds => B (as ++ ds))
            (DefTeleS.openTele_apply M φ cs (i + bs.length) (DefFrame.const ρ)
              (DefFrame.const (setFs σ i as)))
            (hBas as))
          (DefTeleS.openTele_apply M φ bs i (DefFrame.const ρ) (DefFrame.const σ))
          (ConLeche.SetModel.DefListFun.lamTele_tail
            (DefListTeleS.openTele_setFs M φ cs bs i (i + bs.length)
              (DefFrame.const ρ) (DefFrame.const σ))
            (hasListFun_cast (by simp [Nat.add_comm]) hB))
  | [], cs, σ, i, hB, hBas => by
    simp only [List.nil_append, openTele, List.length_nil, Nat.add_zero, setFs_nil, lamTele_nil]
  | b :: bs, cs, σ, i, hB, hBas => by
    simp only [List.cons_append, openTele, List.length_cons]
    rw [lamTele_cons, lamTele_cons]
    refine lamV_congr fun x _ => ?_
    have hB' : HasListFun (bs ++ cs).length fun as => B (x :: as) :=
      ConLeche.SetTheory.Tower.HasListFun.step
        (hasListFun_cast (by simp) hB) x
    have ih := lamTele_openTele_append ρ (fun as => B (x :: as)) bs cs (setF σ i x) (i + 1)
      (hB := hB') (hBas := fun as => hBas (x :: as))
    refine ih.trans (lamTele_congr _ fun as _ => ?_)
    simp only [setFs_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]
    rfl

/-! ## 4. Closing scoped pieces -/

/-- **A telescope of scoped pieces closes as `eval_closeTelescope`/`eval_closeLams` ask**
(`CloseOk`), whichever closing. -/
theorem closeOk_closeTelescope_of_scoped :
    ∀ {i : Nat} {bs : List Expr} {body : Expr},
      (∀ (k : Nat) (nd : Expr), bs[k]? = some nd → ConLeche.ScB (i + k) nd) →
      ConLeche.ScB (i + bs.length) body → CloseOk ConLeche.closeTelescope i bs body
  | _, [], _, _, _ => trivial
  | i, b :: bs, body, hn, hb => by
    have hn' : ∀ (k : Nat) (nd : Expr), bs[k]? = some nd → ConLeche.ScB (i + 1 + k) nd :=
      fun k nd hk => by
        have := hn (k + 1) nd (by simpa using hk)
        rwa [show i + (k + 1) = i + 1 + k by omega] at this
    have hb' : ConLeche.ScB (i + 1 + bs.length) body := by
      rw [show i + 1 + bs.length = i + (b :: bs).length by simp; omega]; exact hb
    have hr := ConLeche.ScB.of_closeTelescope hn' hb'
    exact ⟨hr.2, hr.1.fvarsBelow, closeOk_closeTelescope_of_scoped hn' hb'⟩

/-- `closeLams` likewise. -/
theorem closeOk_closeLams_of_scoped :
    ∀ {i : Nat} {bs : List Expr} {body : Expr},
      (∀ (k : Nat) (nd : Expr), bs[k]? = some nd → ConLeche.ScB (i + k) nd) →
      ConLeche.ScB (i + bs.length) body → CloseOk ConLeche.closeLams i bs body
  | _, [], _, _, _ => trivial
  | i, b :: bs, body, hn, hb => by
    have hn' : ∀ (k : Nat) (nd : Expr), bs[k]? = some nd → ConLeche.ScB (i + 1 + k) nd :=
      fun k nd hk => by
        have := hn (k + 1) nd (by simpa using hk)
        rwa [show i + (k + 1) = i + 1 + k by omega] at this
    have hb' : ConLeche.ScB (i + 1 + bs.length) body := by
      rw [show i + 1 + bs.length = i + (b :: bs).length by simp; omega]; exact hb
    have hr := ConLeche.ScB.of_closeLams hn' hb'
    exact ⟨hr.2, hr.1.fvarsBelow, closeOk_closeLams_of_scoped hn' hb'⟩

/-! ## 5. Variable spines -/

/-- **A spine of the opened variables `i, i+1, …`** reads, at the values `as` set from level
`0`, as the values from position `i`. -/
theorem eval_fvars_setFs (σ : Nat → V) (ρ : BVarIdx → V) {fs : List Expr} {i : Nat}
    (hfs : ∀ (k : Nat) (x : Expr), fs[k]? = some x → ∃ ty, x = .fvar (i + k) ty)
    {as : List V} (hl : i + fs.length ≤ as.length) :
    fs.map (eval M φ (setFs σ 0 as) ρ) = (as.drop i).take fs.length := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
  have hk : k < fs.length := by simpa using h1
  obtain ⟨ty, hx⟩ := hfs k _ (List.getElem?_eq_getElem hk)
  have hs := setFs_at as (σ := σ) (i := 0) (k := i + k) (by omega)
  rw [Nat.zero_add] at hs
  rw [hx, eval_fvar, hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]

/-! ## 6. The generated recursor type -/

open ConLeche (ClassGen ClassGenScoped ClassRead classGenRecTy) in
/-- **The generated recursor type, on values** (`classGenRecTy`): it has its `rP + nIdx + 1`
binders; its value telescope is the opened one of the prefix, the class's index binders and the
major (`g.major c rP`); its body at a spine is the class's motive (its prefix slot) applied to
the spine past the prefix. -/
theorem evalTele_classGenRecTy {g : ClassGen} (hg : ClassGenScoped g) {c : Nat} {T : Expr}
    (h : classGenRecTy g c = some T)
    (hmot : g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 < g.pre.length)
    (σ : Nat → V) (ρ : BVarIdx → V) :
    ∃ ifs maj, g.major c g.pre.length = some (ifs, maj) ∧
      ifs.length = (g.cls.getD c default).nIdx ∧
      (T.stripPis (g.pre.length + (g.cls.getD c default).nIdx + 1)).isSome = true ∧
      HEq (evalTele M φ σ (g.pre.length + (g.cls.getD c default).nIdx + 1) ρ T)
        (openTele M φ ρ σ 0 (g.pre ++ ifs.map g.binder ++ [maj])) ∧
      ∀ as : List V, as.length = g.pre.length + (g.cls.getD c default).nIdx + 1 →
        eval M φ σ (pushList as ρ) (piBody (g.pre.length + (g.cls.getD c default).nIdx + 1) T) =
          appList (as.getD (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0) empty)
            (as.drop g.pre.length) := by
  obtain ⟨hpl, hpre⟩ := ClassGen.prefixBinders_scoped hg hg.pre
  obtain ⟨ifs, maj, hmaj, hlen, rfl, -, -⟩ := ConLeche.classGenRecTy_spec hg h
  obtain ⟨hifs, hmajS⟩ := ClassGen.major_scoped hg (by omega) hmaj
  have hbs : ∀ (k : Nat) (nd : Expr), (g.pre ++ ifs.map g.binder ++ [maj])[k]? = some nd →
      ConLeche.ScB (0 + k) nd := by
    intro k nd hk
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge k g.pre.length with h1 | h1
    · rw [List.append_assoc, List.getElem?_append_left h1] at hk
      exact hpre k nd hk
    · rw [List.append_assoc, List.getElem?_append_right h1] at hk
      rcases Nat.lt_or_ge (k - g.pre.length) ifs.length with h2 | h2
      · rw [List.getElem?_append_left (by simpa using h2), List.getElem?_map] at hk
        obtain ⟨ty, hx, hty⟩ := hifs _ _ (List.getElem?_eq_getElem h2)
        rw [List.getElem?_eq_getElem h2, hx] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        exact hty.mono (by omega)
      · rw [List.getElem?_append_right (by simpa using h2)] at hk
        simp only [List.length_map, List.getElem?_singleton] at hk
        split at hk
        · obtain rfl := Option.some.inj hk
          exact hmajS.mono (by omega)
        · exact nomatch hk
  have hlenbs : (g.pre ++ ifs.map g.binder ++ [maj]).length =
      g.pre.length + (g.cls.getD c default).nIdx + 1 := by simp [hlen]; omega
  have hbody : ConLeche.ScB (0 + (g.pre ++ ifs.map g.binder ++ [maj]).length)
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])) := by
    refine ConLeche.ScB.mkAppN (ConLeche.ScB.fvar (by simp; omega) (ConLeche.ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hx, hty⟩ := hifs k _ (List.getElem?_eq_getElem hk)
      rw [hx]; exact ConLeche.ScB.fvar (by simp; omega) hty
    · simp only [List.mem_singleton] at ha
      subst ha
      exact ConLeche.ScB.fvar (by simp) hmajS
  have hok := closeOk_closeTelescope_of_scoped hbs hbody
  obtain ⟨hE, hB⟩ := evalTele_closeTelescope (M := M) (φ := φ) ρ _ (σ := σ) hok
  have hs := stripPis_closeTelescope (g.pre ++ ifs.map g.binder ++ [maj]) 0
    (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj]))
  have hnheq : HEq (evalTele M φ σ (g.pre.length + (g.cls.getD c default).nIdx + 1) ρ
      (closeTelescope (g.pre ++ ifs.map g.binder ++ [maj]) 0
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj]))))
      (evalTele M φ σ (g.pre ++ ifs.map g.binder ++ [maj]).length ρ
      (closeTelescope (g.pre ++ ifs.map g.binder ++ [maj]) 0
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])))) := by
    rw [hlenbs]
  rw [hlenbs] at hB hs
  refine ⟨ifs, maj, hmaj, hlen, hs, hnheq.trans (heq_of_eq hE), fun as has => ?_⟩
  rw [hB as has, eval_mkAppN_appList]
  congr 1
  · show eval M φ (setFs σ 0 as) ρ
      (.fvar (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0) (.sort .zero)) = _
    rw [eval_fvar]
    have := setFs_at as (σ := σ) (i := 0)
      (k := g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0) (by omega)
    rwa [Nat.zero_add] at this
  · have hfv : ∀ (k : Nat) (x : Expr), (ifs ++ [.fvar (g.pre.length + ifs.length) maj])[k]? =
        some x → ∃ ty, x = .fvar (g.pre.length + k) ty := by
      intro k x hk
      rcases Nat.lt_or_ge k ifs.length with h1 | h1
      · rw [List.getElem?_append_left h1] at hk
        obtain ⟨ty, hx, -⟩ := hifs k x hk
        exact ⟨ty, hx⟩
      · rw [List.getElem?_append_right h1, List.getElem?_singleton] at hk
        split at hk
        · obtain rfl := Option.some.inj hk
          exact ⟨maj, by congr 1; omega⟩
        · exact nomatch hk
    rw [eval_fvars_setFs σ ρ hfv (by simp; omega)]
    simp only [List.length_append, List.length_singleton]
    exact List.take_of_length_le (by simp; omega)

/-- **A spine of the opened variables `d, d+1, …`** reads, at the values `as` set from level
`d`, as the first values. -/
theorem eval_fvars_setFsAt (σ : Nat → V) (ρ : BVarIdx → V) {fs : List Expr} {d : Nat}
    (hfs : ∀ (k : Nat) (x : Expr), fs[k]? = some x → ∃ ty, x = .fvar (d + k) ty)
    {as : List V} (hl : fs.length ≤ as.length) :
    fs.map (eval M φ (setFs σ d as) ρ) = as.take fs.length := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_take]
  have hk : k < fs.length := by simpa using h1
  obtain ⟨ty, hx⟩ := hfs k _ (List.getElem?_eq_getElem hk)
  rw [hx, eval_fvar, setFs_at as (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

/-! ## 7. Instantiated telescopes -/

/-- The body past `k` binders of an instantiated telescope is the instantiated body. -/
theorem piBody_instantiate1 {a : Expr} :
    ∀ (k : Nat) (b : Expr) (j : Nat), (b.stripPis k).isSome = true →
      piBody k (b.instantiate1 a j) = (piBody k b).instantiate1 a (j + k)
  | 0, _, _, _ => rfl
  | k + 1, .forallE A C, j, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiate1, piBody]
    rw [piBody_instantiate1 k C (j + 1) h, show j + 1 + k = j + (k + 1) by omega]
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- The binders past `k` of a telescope. -/
theorem stripPis_piBody :
    ∀ (k n : Nat) (b : Expr), (b.stripPis (k + n)).isSome = true →
      ((piBody k b).stripPis n).isSome = true
  | 0, n, b, h => by rw [Nat.zero_add] at h; exact h
  | k + 1, n, .forallE A C, h => by
    rw [show k + 1 + n = (k + n) + 1 by omega] at h
    simp only [Expr.stripPis, Option.isSome_map] at h
    exact stripPis_piBody k n C h
  | k + 1, n, .bvar _, h | k + 1, n, .fvar _ _, h | k + 1, n, .sort _, h
  | k + 1, n, .const _ _, h | k + 1, n, .app _ _, h | k + 1, n, .lam _ _, h
  | k + 1, n, .letE _ _ _, h | k + 1, n, .lit _, h | k + 1, n, .proj _ _ _, h => by
    rw [show k + 1 + n = (k + n) + 1 by omega] at h
    simp [Expr.stripPis] at h

/-- A telescope with more binders has fewer. -/
theorem stripPis_isSome_le : ∀ {k n : Nat} {e : Expr}, k ≤ n → (e.stripPis n).isSome = true →
    (e.stripPis k).isSome = true
  | 0, _, _, _, _ => rfl
  | k + 1, n + 1, .forallE _ C, h, hs => by
    simp only [Expr.stripPis, Option.isSome_map] at hs ⊢
    exact stripPis_isSome_le (by omega) hs
  | _ + 1, 0, _, h, _ => absurd h (by omega)
  | _ + 1, _ + 1, .bvar _, _, h | _ + 1, _ + 1, .fvar _ _, _, h | _ + 1, _ + 1, .sort _, _, h
  | _ + 1, _ + 1, .const _ _, _, h | _ + 1, _ + 1, .app _ _, _, h
  | _ + 1, _ + 1, .lam _ _, _, h | _ + 1, _ + 1, .letE _ _ _, _, h
  | _ + 1, _ + 1, .lit _, _, h | _ + 1, _ + 1, .proj _ _ _, _, h => by simp [Expr.stripPis] at h

/-- **A telescope instantiated at closed arguments** (`instPisWith`) reads as the telescope's
rest under the arguments' values. -/
theorem evalTele_instPisWith (σ : Nat → V) :
    ∀ (ds : List Expr) {F r : Expr} (ρ : BVarIdx → V) (n : Nat),
      ConLeche.instPisWith ds F = some r → (∀ a ∈ ds, a.looseBVarsBounded 0 = true) →
      (F.stripPis (ds.length + n)).isSome = true →
      evalTele M φ σ n ρ r =
          evalTele M φ σ n (pushList (ds.map (eval M φ σ ρ)) ρ) (piBody ds.length F) ∧
        ∀ as : List V, as.length = n →
          eval M φ σ (pushList as ρ) (piBody n r) =
            eval M φ σ (pushList as (pushList (ds.map (eval M φ σ ρ)) ρ))
              (piBody n (piBody ds.length F))
  | [], F, r, ρ, n, h, _, _ => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | a :: ds, .forallE A b, r, ρ, n, h, hds, hs => by
    simp only [ConLeche.instPisWith] at h
    have ha := hds a List.mem_cons_self
    have hds' : ∀ x ∈ ds, x.looseBVarsBounded 0 = true :=
      fun x hx => hds x (List.mem_cons_of_mem _ hx)
    have hsb : (b.stripPis (ds.length + n)).isSome = true := by
      rw [List.length_cons, show ds.length + 1 + n = (ds.length + n) + 1 by omega] at hs
      simpa [Expr.stripPis] using hs
    have hsb' := (evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha (ds.length + n) b 0 ρ
      hsb).1
    obtain ⟨ih1, ih2⟩ := evalTele_instPisWith σ ds ρ n h hds' hsb'
    have hpk := stripPis_piBody ds.length n b hsb
    have hstr : (b.stripPis ds.length).isSome = true :=
      stripPis_isSome_le (Nat.le_add_right _ _) hsb
    have hlen : (ds.map (eval M φ σ ρ)).length = ds.length := List.length_map _
    obtain ⟨-, hT, hB⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha n
      (piBody ds.length b) (0 + ds.length) (pushList (ds.map (eval M φ σ ρ)) ρ) hpk
    have hpush : instE (0 + ds.length) (eval M φ σ (pushList (ds.map (eval M φ σ ρ)) ρ) a)
        (pushList (ds.map (eval M φ σ ρ)) ρ) =
        pushList (ds.map (eval M φ σ ρ)) (push (eval M φ σ ρ a) ρ) := by
      rw [eval_closed ha _ ρ, ← hlen, ← pushList_instE, instE_zero]
    refine ⟨?_, fun as has => ?_⟩
    · rw [ih1, piBody_instantiate1 ds.length b 0 hstr, hT, hpush]; rfl
    · rw [ih2 as has, piBody_instantiate1 ds.length b 0 hstr, hB as has, hpush]; rfl
  | _ :: _, .bvar _, _, _, _, h, _, _ | _ :: _, .fvar _ _, _, _, _, h, _, _
  | _ :: _, .sort _, _, _, _, h, _, _ | _ :: _, .const _ _, _, _, _, h, _, _
  | _ :: _, .app _ _, _, _, _, h, _, _ | _ :: _, .lam _ _, _, _, _, h, _, _
  | _ :: _, .letE _ _ _, _, _, _, h, _, _ | _ :: _, .lit _, _, _, _, h, _, _
  | _ :: _, .proj _ _ _, _, _, _, h, _, _ => by simp [ConLeche.instPisWith] at h

/-! ## 8. A class's major -/

open ConLeche (ClassGen ClassGenScoped) in
/-- **A class's index binders and major, opened at `d ≥ nP`** (`ClassGen.major`), on values:
the binders are the value telescope of the class's former instantiated at its parameters, and
the major at index values `is` is the class's inductive applied to the parameters' values and
`is`. -/
theorem eval_classMajor {g : ClassGen} (hg : ClassGenScoped g) {c d : Nat}
    (hc : c < g.cls.length) (hd : g.nP ≤ d) {ifs : List Expr} {maj : Expr}
    (h : g.major c d = some (ifs, maj)) (σ : Nat → V) (ρ : BVarIdx → V) :
    ∃ ty, ConLeche.instPisWith (g.cls.getD c default).ds (g.formerTys.getD c default) = some ty ∧
      ConLeche.ScB d ty ∧ ifs.length = (g.cls.getD c default).nIdx ∧
      HEq (openTele M φ ρ σ d (ifs.map g.binder))
        (evalTele M φ σ (g.cls.getD c default).nIdx ρ ty) ∧
      ∀ is : List V, is.length = (g.cls.getD c default).nIdx →
        eval M φ (setFs σ d is) ρ maj =
          appList (M (g.cls.getD c default).ind
              ((g.cls.getD c default).lvls.map (Level.eval φ)))
            ((g.cls.getD c default).ds.map (eval M φ σ ρ) ++ is) := by
  obtain ⟨ty, body, hty, hop, rfl⟩ := ClassGen.major_inv h
  have hty' : ConLeche.ScB d ty := ConLeche.ScB.of_instPisWith hty
    ((hg.former c hc).mono (Nat.zero_le _)) (fun e he => (hg.ds c e he).mono hd)
  obtain ⟨hl, hheq, -⟩ := openTele_openPisAtFvars (M := M) (φ := φ) ρ _ σ hop hty'.1.fvarsBelow
  obtain ⟨-, hfvs, -⟩ := ConLeche.ScB.openPis hop hty'
  refine ⟨ty, hty, hty', hl, hheq, fun is his => ?_⟩
  rw [eval_mkAppN_appList, eval_const, List.map_append]
  congr 2
  · exact List.map_congr_left fun e he =>
      eval_congr_σ (fun l hl' => setFs_lt is hl') ρ (((hg.ds c e he).mono hd).1.fvarsBelow)
  · rw [eval_fvars_setFsAt σ ρ (fun k x hx => by
      obtain ⟨ty', hx', -⟩ := hfvs k x hx; exact ⟨ty', hx'⟩) (by omega)]
    exact List.take_of_length_le (by omega)

/-! ## 9. A motive's type -/

open ConLeche (ClassGen ClassGenScoped) in
/-- **A class's motive type, on values** (`ClassGen.motiveTy`, built at any `d ≥ nP`): the
function space over the class's index telescope (its former instantiated at its parameters'
values) of the function space from the major's value to the elimination universe.  The value
does not depend on the depth the type is built at. -/
theorem eval_motiveTy {g : ClassGen} (hg : ClassGenScoped g) {c d : Nat}
    (hc : c < g.cls.length) (hd : g.nP ≤ d) {T : Expr} (h : g.motiveTy c d = some T)
    (σ : Nat → V) (ρ : BVarIdx → V) :
    ∃ ty, ConLeche.instPisWith (g.cls.getD c default).ds (g.formerTys.getD c default) = some ty ∧
      eval M φ σ ρ T =
        piTele (evalTele M φ σ (g.cls.getD c default).nIdx ρ ty) (fun is =>
          piV (appList (M (g.cls.getD c default).ind
              ((g.cls.getD c default).lvls.map (Level.eval φ)))
            ((g.cls.getD c default).ds.map (eval M φ σ ρ) ++ is))
            fun _ => univ (Level.eval φ g.elim))
          (DefTeleS.evalTele_apply M φ _ ty (DefFrame.const σ) (DefFrame.const ρ))
          (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def) := by
  unfold ClassGen.motiveTy at h
  cases hm : g.major c d with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨ifs, maj⟩ := p
    simp only [hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h
    subst h
    obtain ⟨hifs, hmajS⟩ := ClassGen.major_scoped hg hd hm
    obtain ⟨ty, hty, -, hl, hheq, hmaj⟩ := eval_classMajor (M := M) (φ := φ) hg hc hd hm σ ρ
    refine ⟨ty, hty, ?_⟩
    have hbs : ∀ (k : Nat) (nd : Expr), (ifs.map ConLeche.classBinder)[k]? = some nd →
        ConLeche.ScB (d + k) nd := by
      intro k nd hk
      rw [List.getElem?_map] at hk
      cases hx : ifs[k]? with
      | none => rw [hx] at hk; exact nomatch hk
      | some x =>
        rw [hx] at hk
        obtain rfl := (Option.some.inj hk).symm
        obtain ⟨ty', hxe, hty'⟩ := hifs k x hx
        exact ConLeche.ScB.classBinder hxe hty'
    have hbody : ConLeche.ScB (d + (ifs.map ConLeche.classBinder).length)
        (.forallE maj (.sort g.elim)) := by
      rw [List.length_map]
      refine ⟨?_, ?_⟩
      · simp only [ConLeche.Expr.WScoped]; exact ⟨hmajS.1, trivial⟩
      · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨hmajS.2, trivial⟩
    rw [eval_closeTelescope ρ _ σ d _ (closeOk_closeTelescope_of_scoped hbs hbody)]
    have hheq' : HEq (openTele M φ ρ σ d (ifs.map ConLeche.classBinder))
        (evalTele M φ σ (g.cls.getD c default).nIdx ρ ty) := hheq
    have hB' : ConLeche.SetTheory.Tower.HasListFun (ifs.map ConLeche.classBinder).length
        (fun is => piV (appList (M (g.cls.getD c default).ind
            ((g.cls.getD c default).lvls.map (Level.eval φ)))
          ((g.cls.getD c default).ds.map (eval M φ σ ρ) ++ is))
          fun _ => univ (Level.eval φ g.elim)) :=
      ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def
    have hB'' : ConLeche.SetTheory.Tower.HasListFun (g.cls.getD c default).nIdx
        (fun is => piV (appList (M (g.cls.getD c default).ind
            ((g.cls.getD c default).lvls.map (Level.eval φ)))
          ((g.cls.getD c default).ds.map (eval M φ σ ρ) ++ is))
          fun _ => univ (Level.eval φ g.elim)) :=
      ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def
    refine (piTele_congr _ (hB' := hB') fun is his => ?_).trans
      (piTele_of_heq (by simp [hl]) hheq' _ (hBm := hB''))
    have hil : is.length = (g.cls.getD c default).nIdx := by
      have := his.length_eq; simp at this; omega
    rw [eval_forallE]
    simp only [eval_sort]
    exact piV_ext (hmaj is hil) fun _ _ => rfl


/-! ## 8. Opened telescopes of independent and of scoped pieces (F6) -/

/-- **A telescope of pieces that read no opened level** (each scoped below `d ≤ i`): a fit is
a list of members of the pieces, each read at `σ`. -/
theorem FitsS_openTele_indep (ρ : BVarIdx → V) {d : Nat} :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat} {as : List V}, d ≤ i →
      (∀ b ∈ bs, Expr.fvarsBelow d b) →
      (FitsS (openTele M φ ρ σ i bs) as ↔
        as.length = bs.length ∧ ∀ (k : Nat) (a : V) (b : Expr), as[k]? = some a → bs[k]? = some b →
          a ∈ˢ eval M φ σ ρ b)
  | [], σ, i, [], _, _ => by simp [openTele]
  | [], σ, i, _ :: _, _, _ => by simp [openTele, FitsS]
  | _ :: _, σ, i, [], _, _ => by simp [openTele, FitsS]
  | b :: bs, σ, i, a :: as, hd, hb => by
    simp only [openTele, FitsS_cons]
    have hb' : ∀ b' ∈ bs, Expr.fvarsBelow d b' := fun b' h => hb b' (List.mem_cons_of_mem _ h)
    rw [FitsS_openTele_indep ρ bs (σ := setF σ i a) (i := i + 1) (by omega) hb']
    have hc : ∀ b' ∈ bs, eval M φ (setF σ i a) ρ b' = eval M φ σ ρ b' := fun b' h =>
      eval_congr_σ (fun l hl => setF_lt a (by omega)) ρ (hb' b' h)
    constructor
    · rintro ⟨ha, hl, hm⟩
      refine ⟨by simp [hl], fun k a' b' hk hbk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hbk
        subst hk; subst hbk; exact ha
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk hbk
        rw [← hc b' (List.mem_of_getElem? hbk)]; exact hm k a' b' hk hbk
    · rintro ⟨hl, hm⟩
      refine ⟨hm 0 a b rfl rfl, by simpa using hl, fun k a' b' hk hbk => ?_⟩
      rw [hc b' (List.mem_of_getElem? hbk)]
      exact hm (k + 1) a' b' (by simpa using hk) (by simpa using hbk)

/-- **A fit of an opened telescope of scoped pieces** (piece `k` scoped below `i + k`): each
value lies in its piece read at the whole fit. -/
theorem FitsS_openTele_mem (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat} {as : List V},
      (∀ (k : Nat) (b : Expr), bs[k]? = some b → Expr.fvarsBelow (i + k) b) →
      FitsS (openTele M φ ρ σ i bs) as →
      ∀ (k : Nat) (a : V) (b : Expr), as[k]? = some a → bs[k]? = some b →
        a ∈ˢ eval M φ (setFs σ i as) ρ b
  | [], _, _, [], _, _, k, a, b, _, hb => by simp at hb
  | [], _, _, _ :: _, _, h, _, _, _, _, _ => by simp [openTele, FitsS] at h
  | _ :: _, _, _, [], _, h, _, _, _, _, _ => by simp [openTele, FitsS] at h
  | b :: bs, σ, i, a :: as, hs, h, k, a', b', hk, hbk => by
    obtain ⟨ha, hf⟩ := FitsS_cons.mp h
    have hs' : ∀ (k : Nat) (b : Expr), bs[k]? = some b → Expr.fvarsBelow (i + 1 + k) b :=
      fun k b hb => by
        have := hs (k + 1) b (by simpa using hb)
        rwa [show i + (k + 1) = i + 1 + k by omega] at this
    rw [setFs_cons]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hbk
      subst hk; subst hbk
      have hb0 := hs 0 b rfl
      rw [Nat.add_zero] at hb0
      rw [eval_congr_σ (σ' := σ) (fun l hl => by
        rw [setFs_lt as (by omega), setF_lt _ hl]) ρ hb0]
      exact ha
    | succ k =>
      exact FitsS_openTele_mem ρ bs hs' hf k a' b' (by simpa using hk) (by simpa using hbk)

/-- **A graded opened telescope is a telescope of types.** -/
theorem teleTy_of_wdOpen {ρ : BVarIdx → V} {P : (Nat → V) → Prop} :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat}, WDOpen M φ ρ P σ i bs →
      TeleTy (openTele M φ ρ σ i bs)
  | [], _, _, _ => trivial
  | _ :: bs, _, _, ⟨_, hty, h⟩ => TeleTy_cons.mpr ⟨hty, fun x hx => teleTy_of_wdOpen bs (h x hx)⟩

/-- **`WDOpen` is monotone along fits**: the body predicate need only follow at the fits. -/
theorem WDOpen.mono_fit {ρ : BVarIdx → V} {P Q : (Nat → V) → Prop} :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat}, WDOpen M φ ρ P σ i bs →
      (∀ xs, FitsS (openTele M φ ρ σ i bs) xs → P (setFs σ i xs) → Q (setFs σ i xs)) →
      WDOpen M φ ρ Q σ i bs
  | [], _, _, h, hPQ => hPQ [] trivial h
  | _ :: bs, σ, i, ⟨h1, h2, h3⟩, hPQ =>
    ⟨h1, h2, fun x hx => WDOpen.mono_fit bs (h3 x hx) fun xs hf hp => by
      have := hPQ (x :: xs) (FitsS_cons.mpr ⟨hx, hf⟩)
      rw [setFs_cons] at this
      exact this hp⟩

end ConLeche.Sem
