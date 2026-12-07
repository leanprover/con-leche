module

public import ConLeche.Model.RuleEqsSound
import ConLeche.Model.Rules.Kit
import ConLeche.Verify.Inductives.IotaRead

public section

/-!
# What the checker's ι reading rule means, on values (task #622; task NOTERM, L6b)

The checker's rule (`ruleReadsB`, `ConLeche/Kernel/Inductives/IotaRead.lean`) makes a rule's ι
equation read off the recursor's type (`iotaEqOf`, the statement's) the one read through its
constructor (`iotaEqAt`, the proofs'), up to the fields' domains: the stored minor premise's are
the constructor's up to equivalent levels (`Expr.lvlEq`) and up to consumed annotations
(`annEq`).  On values:

* `eval_lvlEq`: terms equal up to equivalent levels have one value;
* `annEq_mem`: where the annotated domain is graded (`WellDenoted`, its application clauses), a
  member of the consumed domain is a member of the annotated one — the annotation is the
  identity on a type (`annIdent`, its definition's own law);
* `fitsS_lvlEq`, `fitsS_annEq`: a fit of the consumed domains is a fit of the annotated ones.
-/

namespace ConLeche.Model

open ConLeche.Sem ConLeche.SetModel ConLeche.Verify SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule BVarIdx push ρ₀ σ₀ annEq
  annIdent listRel)

universe w

variable {V : Type w} [SetTheory V]

section LvlEq

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- **Terms equal up to equivalent levels have one value.** -/
theorem eval_lvlEq : ∀ (s c : Expr) (ρ : BVarIdx → V), s.lvlEq c = true →
    eval M φ σ ρ s = eval M φ σ ρ c := by
  intro s
  induction s with
  | sort u =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    simp only [eval_sort, Level.isEquiv_sound h φ]
  | const n us =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    obtain ⟨rfl, h⟩ := h
    simp only [eval_const, Rules.lv_eq_of_isEquivList h φ]
  | app f a ihf iha =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    simp only [eval_app, ihf _ ρ h.1, iha _ ρ h.2]
  | lam t b iht ihb =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    simp only [eval_lam, iht _ ρ h.1]
    congr 1; funext x; exact ihb _ _ h.2
  | forallE t b iht ihb =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    simp only [eval_forallE, iht _ ρ h.1]
    congr 1; funext x; exact ihb _ _ h.2
  | letE t v b _ ihv ihb =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    simp only [eval_letE, ihv _ ρ h.1.2]
    exact ihb _ _ h.2
  | proj T i e ihe =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp only [eval_proj, ihe _ ρ h]
  | bvar _ | fvar _ _ | lit _ =>
    intro c ρ h
    unfold Expr.lvlEq at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h; · rfl
    cases c <;> simp at h

/-- **A fit of domains is a fit of domains equal to them up to equivalent levels.** -/
theorem fitsS_lvlEq : ∀ (ds' ds : List Expr) (b' b : Expr) {ρ : BVarIdx → V} {vs : List V},
    listRel Expr.lvlEq ds' ds = true →
    FitsS (evalTele M φ σ ds'.length ρ (ds'.foldr .forallE b')) vs →
    FitsS (evalTele M φ σ ds.length ρ (ds.foldr .forallE b)) vs
  | [], [], _, _, _, [], _, _ => trivial
  | [], [], _, _, _, _ :: _, _, h => nomatch h
  | _ :: _, _ :: _, _, _, _, [], _, h => nomatch h
  | d' :: ds', d :: ds, b', b, ρ, x :: vs, hr, h => by
    simp only [listRel, Bool.and_eq_true] at hr
    simp only [List.length_cons, List.foldr_cons, evalTele, FitsS_cons] at h ⊢
    rw [← eval_lvlEq _ _ ρ hr.1]
    exact ⟨h.1, fitsS_lvlEq ds' ds b' b hr.2 h.2⟩
  | [], _ :: _, _, _, _, _, hr, _ | _ :: _, [], _, _, _, _, hr, _ => by simp [listRel] at hr

end LvlEq

section Ann

variable {env : Env} (m : EnvModel V env) {φ : Name → Nat} {σ : Nat → V}

/-- The truth value `true` is a type of every universe. -/
theorem truthTrue_mem_univ (k : Nat) : (truthVal True : V) ∈ˢ univ k :=
  truthVal_mem_univ_all True k

/-- A graph over a domain applies only to its domain's members, where it is no point. -/
theorem mem_of_appliesTo_lamV {A a : V} {F : V → V} (hne : lamV A F ≠ pt)
    (h : AppliesTo (lamV A F) a) : a ∈ˢ A := by
  rw [lamV_eq_graph hne] at h
  exact (appliesTo_graph.mp h).2

/-- **An annotation's value**: its definition's value at the levels of its use. -/
theorem ann_value {n : Name} {a : Nat} (hid : annIdent env.find? n a = true) (k : Nat) :
    ∃ cv v hint, env.find? n = some (.defnInfo cv v hint) ∧
      ConLeche.annIdentVal env.find? cv.levelParams a cv.type v = true ∧
      m.M n [k] = eval m.M (ConLeche.Level.assign cv.levelParams [k]) σ₀ ρ₀ v := by
  obtain ⟨cv, v, hint, hn, hv⟩ := ConLeche.annIdent_inv hid
  exact ⟨cv, v, hint, hn, hv, (m.defn n cv v hint hn [k]).1⟩

/-- **An annotation of arity two applies as the identity**: where its two applications apply,
its application to a type `A` with a member and anything it applies to is `A`. -/
theorem ann2_app {n : Name} (hid : annIdent env.find? n 2 = true) {k : Nat} {A B : V}
    (h1 : AppliesTo (m.M n [k]) A) (h2 : AppliesTo (app (m.M n [k]) A) B) {x : V}
    (hx : x ∈ˢ A) : app (app (m.M n [k]) A) B = A := by
  obtain ⟨cv, v, hint, -, hv, hval⟩ := ann_value m hid k
  obtain ⟨p, D, hlp, -, rfl, hD⟩ := ConLeche.annIdentVal_two_inv hv
  rw [hlp] at hval
  have hk : ConLeche.Level.assign [p] [k] p = k := by simp [ConLeche.Level.assign]
  simp only [eval_lam, eval_sort, Level.eval, hk, eval_bvar] at hval
  -- the inner abstraction at a type `A₀`: over `D`'s value, constantly `A₀`
  have hinner : ∀ A₀ : V, A₀ ∈ˢ univ k →
      (∃ y, y ∈ˢ A₀) → ∃ y, y ∈ˢ eval m.M (ConLeche.Level.assign [p] [k]) σ₀ (push A₀ ρ₀) D := by
    intro A₀ _ hy
    rcases hD with rfl | hW
    · simpa [eval_bvar, push] using hy
    · obtain ⟨n', c, rfl, hc, hct, hcl⟩ := ConLeche.annWitness_inv hW
      have hmem := (m.const_ty _ c hc [] (by simp [hcl])).2
      rw [hct] at hmem
      exact ⟨_, by simpa [eval_const] using hmem⟩
  have hne : m.M n [k] ≠ (pt : V) := by
    rw [hval]
    refine lamV_ne_pt_of (truthTrue_mem_univ k) ?_
    obtain ⟨y, hy⟩ := hinner _ (truthTrue_mem_univ k) ⟨pt, pt_mem_truthVal trivial⟩
    exact lamV_ne_pt_of hy (ne_pt_of_mem_univ (truthTrue_mem_univ 0))
  rw [hval] at hne h1 h2 ⊢
  have hA := mem_of_appliesTo_lamV hne h1
  rw [app_lamV hA] at h2 ⊢
  obtain ⟨y, hy⟩ := hinner A hA ⟨x, hx⟩
  have hne' := lamV_ne_pt_of (F := fun _ => A) hy (ne_pt_of_mem_univ hA)
  exact app_lamV (mem_of_appliesTo_lamV hne' h2)

/-- **An annotation of arity one applies as the identity.** -/
theorem ann1_app {n : Name} (hid : annIdent env.find? n 1 = true) {k : Nat} {A : V}
    (h1 : AppliesTo (m.M n [k]) A) : app (m.M n [k]) A = A := by
  obtain ⟨cv, v, hint, -, hv, hval⟩ := ann_value m hid k
  obtain ⟨p, hlp, -, rfl⟩ := ConLeche.annIdentVal_one_inv hv
  rw [hlp] at hval
  have hk : ConLeche.Level.assign [p] [k] p = k := by simp [ConLeche.Level.assign]
  simp only [eval_lam, eval_sort, Level.eval, hk, eval_bvar] at hval
  have hne : m.M n [k] ≠ (pt : V) := by
    rw [hval]
    exact lamV_ne_pt_of (truthTrue_mem_univ k) (by
      simpa [push] using ne_pt_of_mem_univ (truthTrue_mem_univ (V := V) 0))
  rw [hval] at hne h1 ⊢
  rw [app_lamV (mem_of_appliesTo_lamV hne h1)]
  rfl

/-- **A member of a domain with annotations consumed is a member of the annotated domain**,
where the annotated one is graded. -/
theorem annEq_mem {s c : Expr} (h : annEq env.find? s c = true) {ρ : BVarIdx → V}
    (hwd : WellDenoted m.M φ σ ρ c) {x : V} (hx : x ∈ˢ eval m.M φ σ ρ s) :
    x ∈ˢ eval m.M φ σ ρ c := by
  revert h hwd hx x
  fun_induction annEq env.find? s c with
  | case1 n l a b ih =>
    intro h hwd x hx
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨-, hi⟩, hr⟩
    · rw [← eval_lvlEq _ _ ρ h]; exact hx
    · rw [WD_app, WD_app] at hwd
      obtain ⟨⟨-, hwa, hka⟩, -, hab⟩ := hwd
      have hxA := ih hr hwa hx
      simp only [eval_app, eval_const, List.map_cons, List.map_nil] at hka hab ⊢
      rw [ann2_app m hi hka hab hxA]
      exact hxA
  | case2 n l a ih =>
    intro h hwd x hx
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨-, hi⟩, hr⟩
    · rw [← eval_lvlEq _ _ ρ h]; exact hx
    · rw [WD_app] at hwd
      obtain ⟨-, hwa, hka⟩ := hwd
      simp only [eval_app, eval_const, List.map_cons, List.map_nil] at hka ⊢
      rw [ann1_app m hi hka]
      exact ih hr hwa hx
  | case3 c h1 h2 =>
    intro h hwd x hx
    rw [← eval_lvlEq _ _ ρ h]; exact hx

/-- **A fit of domains with annotations consumed is a fit of the annotated domains**, where these
are graded. -/
theorem fitsS_annEq : ∀ (ds' ds : List Expr) (b' b b₀ : Expr) {ρ : BVarIdx → V} {vs : List V},
    listRel (annEq env.find?) ds' ds = true →
    WellDenoted m.M φ σ ρ (ds.foldr .forallE b₀) →
    FitsS (evalTele m.M φ σ ds'.length ρ (ds'.foldr .forallE b')) vs →
    FitsS (evalTele m.M φ σ ds.length ρ (ds.foldr .forallE b)) vs
  | [], [], _, _, _, _, [], _, _, _ => trivial
  | [], [], _, _, _, _, _ :: _, _, _, h => nomatch h
  | _ :: _, _ :: _, _, _, _, _, [], _, _, h => nomatch h
  | d' :: ds', d :: ds, b', b, b₀, ρ, x :: vs, hr, hwd, h => by
    simp only [listRel, Bool.and_eq_true] at hr
    simp only [List.foldr_cons] at hwd
    rw [WD_forallE] at hwd
    simp only [List.length_cons, List.foldr_cons, evalTele, FitsS_cons] at h ⊢
    have hxC := annEq_mem m hr.1 hwd.1 h.1
    exact ⟨hxC, fitsS_annEq ds' ds b' b b₀ hr.2 (hwd.2.2.1 x hxC) h.2⟩
  | [], _ :: _, _, _, _, _, _, hr, _, _ | _ :: _, [], _, _, _, _, _, hr, _, _ => by
    simp [listRel] at hr


/-- **An annotation's arguments fit its stored type** (the typing input of `annEq_eval`): at each
layer `annEq` consumes (`annIdent`), the layer's arguments' values (in `M`) fit the annotation's
stored type at the layer's level (read in `Mt`). -/
@[expose] def AnnArgsFit (f : Name → Option ConstantInfo) (M Mt : Name → List Nat → V)
    (φ : Name → Nat) (σ : Nat → V) (ρ : BVarIdx → V) : Expr → Prop
  | .app (.app (.const n [l]) a) b =>
    annIdent f n 2 = true →
      (∀ cv v hint, f n = some (.defnInfo cv v hint) →
        FitsS (evalTele Mt (ConLeche.Level.assign cv.levelParams [Level.eval φ l]) σ₀ 2 ρ₀ cv.type)
          [eval M φ σ ρ a, eval M φ σ ρ b]) ∧ AnnArgsFit f M Mt φ σ ρ a
  | .app (.const n [l]) a =>
    annIdent f n 1 = true →
      (∀ cv v hint, f n = some (.defnInfo cv v hint) →
        FitsS (evalTele Mt (ConLeche.Level.assign cv.levelParams [Level.eval φ l]) σ₀ 1 ρ₀ cv.type)
          [eval M φ σ ρ a]) ∧ AnnArgsFit f M Mt φ σ ρ a
  | _ => True

/-- **An annotated domain reads as its consumed form where the annotations' arguments fit their
types**: each consumed layer is its annotation's value, the identity, applied inside its
domains.  The annotations are read through `g`, whose definitions are `env`'s. -/
theorem annEq_eval {M : Name → List Nat → V} (hag : AgreeOn env m.M M)
    {g : Name → Option ConstantInfo}
    (hg : ∀ n cv v hint, g n = some (.defnInfo cv v hint) → env.find? n = some (.defnInfo cv v hint))
    {s c : Expr} (h : annEq g s c = true) {ρ : BVarIdx → V}
    (ht : AnnArgsFit g M m.M φ σ ρ c) : eval M φ σ ρ c = eval M φ σ ρ s := by
  revert h ht
  fun_induction annEq g s c with
  | case1 n l a b ih =>
    intro h ht
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨-, hi⟩, hr⟩
    · exact (eval_lvlEq _ _ ρ h).symm
    · obtain ⟨hfit, hta⟩ := ht hi
      obtain ⟨cv, v, hint, hn, hv⟩ := ConLeche.annIdent_inv hi
      have hF := hfit cv v hint hn
      have hn' := hg n cv v hint hn
      have hval := (m.defn n cv v hint hn' [Level.eval φ l]).1
      obtain ⟨p, D, hlp, hty, rfl, -⟩ := ConLeche.annIdentVal_two_inv hv
      rw [hty, hlp] at hF
      rw [hlp] at hval
      have hk : ConLeche.Level.assign [p] [Level.eval φ l] p = Level.eval φ l := by
        simp [ConLeche.Level.assign]
      simp only [evalTele, FitsS_cons, eval_sort, Level.eval, hk] at hF
      simp only [eval_lam, eval_sort, Level.eval, hk, eval_bvar] at hval
      simp only [eval_app, eval_const, List.map_cons, List.map_nil]
      rw [← hag n (by rw [hn']; rfl), hval, app_lamV hF.1, app_lamV hF.2.1]
      simp only [push]
      exact ih hr hta
  | case2 n l a ih =>
    intro h ht
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨-, hi⟩, hr⟩
    · exact (eval_lvlEq _ _ ρ h).symm
    · obtain ⟨hfit, hta⟩ := ht hi
      obtain ⟨cv, v, hint, hn, hv⟩ := ConLeche.annIdent_inv hi
      have hF := hfit cv v hint hn
      have hn' := hg n cv v hint hn
      have hval := (m.defn n cv v hint hn' [Level.eval φ l]).1
      obtain ⟨p, hlp, hty, rfl⟩ := ConLeche.annIdentVal_one_inv hv
      rw [hty, hlp] at hF
      rw [hlp] at hval
      have hk : ConLeche.Level.assign [p] [Level.eval φ l] p = Level.eval φ l := by
        simp [ConLeche.Level.assign]
      simp only [evalTele, FitsS_cons, eval_sort, Level.eval, hk] at hF
      simp only [eval_lam, eval_sort, Level.eval, hk, eval_bvar] at hval
      simp only [eval_app, eval_const, List.map_cons, List.map_nil]
      rw [← hag n (by rw [hn']; rfl), hval, app_lamV hF.1]
      exact ih hr hta
  | case3 c h1 h2 =>
    intro h _
    exact (eval_lvlEq _ _ ρ h).symm

/-- **The annotations' typing along a telescope**: each domain's `AnnArgsFit` at the values
before it. -/
@[expose] def AnnTele (f : Name → Option ConstantInfo) (M Mt : Name → List Nat → V)
    (φ : Name → Nat) (σ : Nat → V) : List Expr → (BVarIdx → V) → List V → Prop
  | d :: ds, ρ, x :: vs => AnnArgsFit f M Mt φ σ ρ d ∧ AnnTele f M Mt φ σ ds (push x ρ) vs
  | _, _, _ => True

/-- **A fit of annotated domains is a fit of the domains with annotations consumed**, where the
annotations' arguments fit their types (the reverse of `fitsS_annEq`). -/
theorem fitsS_annEq_rev {M : Name → List Nat → V} (hag : AgreeOn env m.M M)
    {g : Name → Option ConstantInfo}
    (hg : ∀ n cv v hint, g n = some (.defnInfo cv v hint) → env.find? n = some (.defnInfo cv v hint)) :
    ∀ (ds' ds : List Expr) (b' b : Expr) {ρ : BVarIdx → V} {vs : List V},
    listRel (annEq g) ds' ds = true → AnnTele g M m.M φ σ ds ρ vs →
    FitsS (evalTele M φ σ ds.length ρ (ds.foldr .forallE b)) vs →
    FitsS (evalTele M φ σ ds'.length ρ (ds'.foldr .forallE b')) vs
  | [], [], _, _, _, [], _, _, _ => trivial
  | [], [], _, _, _, _ :: _, _, _, h => nomatch h
  | _ :: _, _ :: _, _, _, _, [], _, _, h => nomatch h
  | d' :: ds', d :: ds, b', b, ρ, x :: vs, hr, ht, h => by
    simp only [listRel, Bool.and_eq_true] at hr
    simp only [AnnTele] at ht
    simp only [List.length_cons, List.foldr_cons, evalTele, FitsS_cons] at h ⊢
    rw [annEq_eval m hag hg hr.1 ht.1] at h
    exact ⟨h.1, fitsS_annEq_rev hag hg ds' ds b' b hr.2 ht.2 h.2⟩
  | [], _ :: _, _, _, _, _, hr, _, _ | _ :: _, [], _, _, _, _, hr, _, _ => by
    simp [listRel] at hr

end Ann

end ConLeche.Model
