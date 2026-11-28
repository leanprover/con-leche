module

public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.Inductives.ClassGenScope

@[expose] public section

/-!
# The generator's terms, read on values (task NOTERM, wave B, L5 Gen bulk F1)

WIP header.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level LevelParam BVarIdx push)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}

/-! ## 1. Telescopes of different spellings -/

/-- **Two telescopes of equal length that are heterogeneously equal fit alike.** -/
theorem FitsS_of_heq {n m : Nat} (h : n = m) {T : TeleS V n} {T' : TeleS V m} (hT : HEq T T')
    (as : List V) : FitsS T as ↔ FitsS T' as := by
  subst h; cases hT; exact Iff.rfl

theorem piTele_of_heq {n m : Nat} (h : n = m) {T : TeleS V n} {T' : TeleS V m} (hT : HEq T T')
    (B : List V → V) : piTele T B = piTele T' B := by
  subst h; cases hT; rfl

theorem lamTele_of_heq {n m : Nat} (h : n = m) {T : TeleS V n} {T' : TeleS V m} (hT : HEq T T')
    (B : List V → V) : lamTele T B = lamTele T' B := by
  subst h; cases hT; rfl

omit [SetTheory V] in
theorem heq_cons {n m : Nat} (h : n = m) (A : V) {T : V → TeleS V n} {T' : V → TeleS V m}
    (hT : ∀ a, HEq (T a) (T' a)) : HEq (TeleS.cons A T) (TeleS.cons A T') := by
  subst h
  have : T = T' := funext fun a => eq_of_heq (hT a)
  subst this; rfl

/-! ## 2. `evalTele` along the free-variable valuation -/

/-- `evalTele` reads the free-variable valuation only below the term's free variables. -/
theorem evalTele_congr_σ {d : Nat} {σ σ' : Nat → V} (hσ : ∀ l, l < d → σ l = σ' l) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, Expr.fvarsBelow d e →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [evalTele]
    rw [eval_congr_σ hσ ρ h.1]
    congr 1; funext a
    exact evalTele_congr_σ hσ n _ h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_σ hσ n ρ (e := .bvar 0) trivial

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

/-- **The function space of an appended opened telescope** is the nested one. -/
theorem piTele_openTele_append (ρ : BVarIdx → V) (B : List V → V) :
    ∀ (bs cs : List Expr) (σ : Nat → V) (i : Nat),
      piTele (openTele M φ ρ σ i (bs ++ cs)) B =
        piTele (openTele M φ ρ σ i bs) fun as =>
          piTele (openTele M φ ρ (setFs σ i as) (i + bs.length) cs) fun ds => B (as ++ ds)
  | [], cs, σ, i => by simp [openTele]
  | b :: bs, cs, σ, i => by
    simp only [List.cons_append, openTele, piTele_cons, List.length_cons]
    congr 1; funext x
    rw [piTele_openTele_append ρ (fun as => B (x :: as)) bs cs (setF σ i x) (i + 1)]
    simp only [setFs_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]

/-- **The λ-abstraction over an appended opened telescope** is the nested one. -/
theorem lamTele_openTele_append (ρ : BVarIdx → V) (B : List V → V) :
    ∀ (bs cs : List Expr) (σ : Nat → V) (i : Nat),
      lamTele (openTele M φ ρ σ i (bs ++ cs)) B =
        lamTele (openTele M φ ρ σ i bs) fun as =>
          lamTele (openTele M φ ρ (setFs σ i as) (i + bs.length) cs) fun ds => B (as ++ ds)
  | [], cs, σ, i => by simp [openTele]
  | b :: bs, cs, σ, i => by
    simp only [List.cons_append, openTele, lamTele_cons, List.length_cons]
    congr 1; funext x
    rw [lamTele_openTele_append ρ (fun as => B (x :: as)) bs cs (setF σ i x) (i + 1)]
    simp only [setFs_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]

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

end ConLeche.Sem
