module

public import ConLeche.Model.BasisConsS
public import ConLeche.Semantics.NatFrag
public import ConLeche.Semantics.DeclRun

public section

/-!
# The structural-`Nat` recurrences on values, established from run certificates
(task NOTERM, L4)

The value form of `Model/NatEqs.lean`.  `NatOpsS` (`Model/Env/LawsS.lean`) states each stored
operation's recurrences as equations of values at the two-variable valuation `natVars x y`
(`fvar 0 ↦ x`, `fvar 1 ↦ y`), at every two `Nat` values.  At the operation's own install the
definition's run records one `isDefEqCore` run per recurrence with the operation's value
substituted in (`NatEqsRun`); the definitional-equality claim at the pre-insertion
environment turns each run into an equation of values, and the substitution crossing
(`eval_substConst0_frag`) restates it at the extension's model.

What the claim asks of the compared sides is their grading and that the free variables are
placed (`FvarsOk`): the grading is the value walk `NatValS` (argument memberships from the
two `Nat` values and `NatHeadsS`, head memberships from the pinned operation types' type law
`ConstTyS`), the placement is one line (`fvarsOk_natVars`).  No reading, no `Sat`, no
two-slot context and no regime bookkeeping: `eval` reads a `∀` as `piV`, and `app_mem_piV`
needs no side condition.

**The claims are hypotheses.**  `DefEqClaimV`/`InferClaimV` are the RECIPE §1.5 statements
(L3 ports the claims); a consumer passes its claim, whose body is this one.

The model-free syntax kit (the pinned types' shapes, the fragment's storedness) moved here
from `Model/NatEqs.lean`, which imports this file.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal
  ReducibilityHint natOpGuard natLitSupported ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The claims, as hypotheses (RECIPE §1.5) -/

/-- **The definitional-equality claim** (RECIPE §1.5's `DefEqClaim`): two compared sides that
are graded, placed and not the point are equal. -/
@[expose] def DefEqClaimV (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {a b : Expr}, ConLeche.isDefEqCore .verified false env d a b = .ok true →
    Frame d a → Frame d b →
    ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ b →
      WellDenoted M φ σ ρ₀ a → WellDenoted M φ σ ρ₀ b →
      eval M φ σ ρ₀ a ≠ pt → eval M φ σ ρ₀ b ≠ pt → eval M φ σ ρ₀ a = eval M φ σ ρ₀ b

/-- **The inference claim** (RECIPE §1.5's `InferClaim`). -/
@[expose] def InferClaimV (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {e t : Expr}, ConLeche.inferTypeCore .verified false env d e = .ok t →
    Frame d e → ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ WellDenotedTy M φ σ ρ₀ t ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ t

/-- A stored constant's type law, read off an environment model. -/
theorem EnvModelS.constTyS {env : Env} (m : EnvModelS V env) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) : ConstTyS m.M ci := by
  intro vals hl
  rw [ConLeche.Env.find?_name hf]
  exact m.const_ty n ci hf vals hl

/-! ## The two `Nat` variables -/

@[simp] theorem natVars_zero (x y : V) : natVars x y 0 = x := by
  simp [natVars, setF]

@[simp] theorem natVars_one (x y : V) : natVars x y 1 = y := by
  simp [natVars, setF]

/-- The stored `Nat`. -/
abbrev natN (M : Name → List Nat → V) : V := M ConLeche.natName []

/-- **The two variables are placed** wherever every leaf is one of them at `Nat`. -/
theorem fvarsOk_natVars {M : Name → List Nat → V} {φ : Name → Nat} {x y : V}
    (hN : IsTy (natN M)) (hx : x ∈ˢ natN M) (hy : y ∈ˢ natN M) {e : Expr}
    (hleaf : ∀ l ∈ e.fvarLeaves, l.1 < 2 ∧ l.2 = .const ConLeche.natName []) :
    FvarsOk M φ (natVars x y) e := by
  intro l hl
  obtain ⟨hlt, hty⟩ := hleaf l hl
  rw [hty]
  refine ⟨?_, by simp, by simpa using hN⟩
  obtain h0 | h1 : l.1 = 0 ∨ l.1 = 1 := by omega
  · rw [h0]; simpa using hx
  · rw [h1]; simpa using hy

/-! ## The graded-value walk -/

/-- **A graded value in `S`** at every two `Nat` values. -/
@[expose] def NatValS (M : Name → List Nat → V) (φ : Name → Nat) (S : V) (e : Expr) : Prop :=
  ∀ x y : V, x ∈ˢ natN M → y ∈ˢ natN M →
    WellDenoted M φ (natVars x y) ρ₀ e ∧ eval M φ (natVars x y) ρ₀ e ∈ˢ S

theorem natVal_var0 (M : Name → List Nat → V) (φ : Name → Nat) :
    NatValS M φ (natN M) (.fvar 0 (.const ConLeche.natName [])) :=
  fun x y hx _ => ⟨by simp, by simpa using hx⟩

theorem natVal_var1 (M : Name → List Nat → V) (φ : Name → Nat) :
    NatValS M φ (natN M) (.fvar 1 (.const ConLeche.natName [])) :=
  fun x y _ hy => ⟨by simp, by simpa using hy⟩

theorem natVal_zero {M : Name → List Nat → V} {φ : Name → Nat}
    (hnh : NatHeadsS env M) (hs : natLitSupported env = true) :
    NatValS M φ (natN M) (.const ConLeche.natZeroName []) :=
  fun _ _ _ _ => ⟨by simp, by simpa using (hnh hs).1⟩

theorem natVal_succ {M : Name → List Nat → V} {φ : Name → Nat}
    (hnh : NatHeadsS env M) (hs : natLitSupported env = true) {t : Expr}
    (ht : NatValS M φ (natN M) t) :
    NatValS M φ (natN M) (.app (.const ConLeche.natSuccName []) t) := by
  intro x y hx hy
  obtain ⟨htok, htm⟩ := ht x y hx hy
  obtain ⟨-, hsucc, hNty⟩ := hnh hs
  refine ⟨?_, ?_⟩
  · rw [WD_app]
    refine ⟨by simp, htok, ?_⟩
    simpa using appliesTo_of_mem_piR hsucc hNty htm
  · simpa using app_mem_piR_pos Nat.one_ne_zero hsucc htm

/-- **A binary head over `Nat`**, with codomain `S`. -/
@[expose] def NatBinHeadS (M : Name → List Nat → V) (φ : Name → Nat) (f : Expr) (S : V) :
    Prop :=
  IsTy (natN M) ∧ ∀ x y : V, x ∈ˢ natN M → y ∈ˢ natN M →
    WellDenoted M φ (natVars x y) ρ₀ f ∧
      eval M φ (natVars x y) ρ₀ f ∈ˢ piV (natN M) fun _ => piV (natN M) fun _ => S

/-- **A unary head over `Nat`**, with codomain `S`. -/
@[expose] def NatUnHeadS (M : Name → List Nat → V) (φ : Name → Nat) (f : Expr) (S : V) :
    Prop :=
  IsTy (natN M) ∧ ∀ x y : V, x ∈ˢ natN M → y ∈ˢ natN M →
    WellDenoted M φ (natVars x y) ρ₀ f ∧
      eval M φ (natVars x y) ρ₀ f ∈ˢ piV (natN M) fun _ => S

theorem natBinHeadS_app {M : Name → List Nat → V} {φ : Name → Nat} {f a b : Expr} {S : V}
    (hh : NatBinHeadS M φ f S) (ha : NatValS M φ (natN M) a) (hb : NatValS M φ (natN M) b) :
    NatValS M φ S (.app (.app f a) b) := by
  intro x y hx hy
  obtain ⟨hNty, hfg⟩ := hh
  obtain ⟨hfok, hfm⟩ := hfg x y hx hy
  obtain ⟨haok, ham⟩ := ha x y hx hy
  obtain ⟨hbok, hbm⟩ := hb x y hx hy
  have hinner := app_mem_piV hfm ham
  refine ⟨?_, ?_⟩
  · rw [WD_app, WD_app]
    exact ⟨⟨hfok, haok, appliesTo_of_mem_piV hfm hNty ham⟩, hbok,
      by simpa using appliesTo_of_mem_piV hinner hNty hbm⟩
  · simpa using app_mem_piV hinner hbm

theorem natUnHeadS_app {M : Name → List Nat → V} {φ : Name → Nat} {f a : Expr} {S : V}
    (hh : NatUnHeadS M φ f S) (ha : NatValS M φ (natN M) a) :
    NatValS M φ S (.app f a) := by
  intro x y hx hy
  obtain ⟨hNty, hfg⟩ := hh
  obtain ⟨hfok, hfm⟩ := hfg x y hx hy
  obtain ⟨haok, ham⟩ := ha x y hx hy
  refine ⟨?_, ?_⟩
  · rw [WD_app]
    exact ⟨hfok, haok, appliesTo_of_mem_piV hfm hNty ham⟩
  · simpa using app_mem_piV hfm ham

/-! ## Heads from the pinned types -/

/-- A closed, free-variable-free head reads alike at every valuation (its graded membership at
`σ₀`/`ρ₀` is its membership at the two variables). -/
theorem natBinHeadS_of_closed {M : Name → List Nat → V} {φ : Name → Nat} {f : Expr} {S : V}
    (hf : f.hasFvar = false) (hN : IsTy (natN M))
    (hwd : WellDenoted M φ σ₀ ρ₀ f)
    (hmem : eval M φ σ₀ ρ₀ f ∈ˢ piV (natN M) fun _ => piV (natN M) fun _ => S) :
    NatBinHeadS M φ f S := by
  refine ⟨hN, fun x y _ _ => ⟨?_, ?_⟩⟩
  · rw [WD_fvar_irrel hf _ σ₀]; exact hwd
  · rw [eval_fvar_irrel hf _ σ₀]; exact hmem

theorem natUnHeadS_of_closed {M : Name → List Nat → V} {φ : Name → Nat} {f : Expr} {S : V}
    (hf : f.hasFvar = false) (hN : IsTy (natN M))
    (hwd : WellDenoted M φ σ₀ ρ₀ f)
    (hmem : eval M φ σ₀ ρ₀ f ∈ˢ piV (natN M) fun _ => S) :
    NatUnHeadS M φ f S := by
  refine ⟨hN, fun x y _ _ => ⟨?_, ?_⟩⟩
  · rw [WD_fvar_irrel hf _ σ₀]; exact hwd
  · rw [eval_fvar_irrel hf _ σ₀]; exact hmem

/-- **A stored pinned binary head**, from its type law. -/
theorem natBinHeadS_of_constTy {M : Name → List Nat → V} {φ : Name → Nat} {o codN : Name}
    {cio : ConstantInfo} (hname : cio.name = o) (hct : ConstTyS M cio)
    (hlp : cio.toConstantVal.levelParams = [])
    (hty : cio.toConstantVal.type = .forallE (.const ConLeche.natName [])
      (.forallE (.const ConLeche.natName []) (.const codN [])))
    (hN : IsTy (natN M)) :
    NatBinHeadS M φ (.const o []) (M codN []) := by
  obtain ⟨-, hmem⟩ := hct [] (by rw [hlp]; rfl)
  rw [hty, hname] at hmem
  exact natBinHeadS_of_closed rfl hN (by simp) (by simpa using hmem)

/-- **A stored pinned unary head**, from its type law. -/
theorem natUnHeadS_of_constTy {M : Name → List Nat → V} {φ : Name → Nat} {o : Name}
    {cio : ConstantInfo} (hname : cio.name = o) (hct : ConstTyS M cio)
    (hlp : cio.toConstantVal.levelParams = [])
    (hty : cio.toConstantVal.type = .forallE (.const ConLeche.natName [])
      (.const ConLeche.natName []))
    (hN : IsTy (natN M)) :
    NatUnHeadS M φ (.const o []) (natN M) := by
  obtain ⟨-, hmem⟩ := hct [] (by rw [hlp]; rfl)
  rw [hty, hname] at hmem
  exact natUnHeadS_of_closed rfl hN (by simp) (by simpa using hmem)

/-- A stored level-free constant of a stored level-free type `T` is a graded value in `T`. -/
theorem natValS_const_of_constTy {M : Name → List Nat → V} {φ : Name → Nat} {n T : Name}
    {ci : ConstantInfo} (hname : ci.name = n) (hct : ConstTyS M ci)
    (hlp : ci.toConstantVal.levelParams = [])
    (hty : ci.toConstantVal.type = .const T []) :
    NatValS M φ (M T []) (.const n []) ∧ IsTy (M T []) := by
  obtain ⟨⟨-, hT⟩, hmem⟩ := hct [] (by rw [hlp]; rfl)
  rw [hty, hname] at hmem
  rw [hty] at hT
  exact ⟨fun _ _ _ _ => ⟨by simp, by simpa using hmem⟩, by simpa using hT⟩

/-! ## The pinned types' shapes and the fragment's storedness (model-free) -/

/-- The pinned binary type's syntactic shape (the `natOpTyPinned`
else-branch, unpacked). -/
theorem natOpTyPinned_shape_bin {env' : Env} {c : Name} {ty : Expr}
    (hnu : ¬(c = ConLeche.natPredName))
    (h : ConLeche.natOpTyPinned env' c ty = true) :
    ∃ cod,
      ty = .forallE (.const ConLeche.natName [])
        (.forallE (.const ConLeche.natName []) cod) ∧
      ((c = ConLeche.natBeqName ∨ c = ConLeche.natBleName) →
        cod = .const ConLeche.boolName [] ∧
        ∃ ci, env'.find? ConLeche.boolName = some ci ∧
          ci.toConstantVal.levelParams = []) ∧
      (¬(c = ConLeche.natBeqName ∨ c = ConLeche.natBleName) →
        cod = .const ConLeche.natName []) := by
  unfold ConLeche.natOpTyPinned at h
  split at h
  · next hc => exact absurd hc hnu
  · split at h
    · next a dom b dom2 body =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hcod⟩ := h
      unfold ConLeche.natOpCod at hcod
      refine ⟨body, rfl, ?_, ?_⟩
      all_goals split at hcod
      · intro _
        simp only [Bool.and_eq_true, beq_iff_eq] at hcod
        obtain ⟨rfl, hstore⟩ := hcod
        refine ⟨rfl, ?_⟩
        revert hstore
        cases hf : env'.find? ConLeche.boolName with
        | none => intro hh; exact nomatch hh
        | some ci =>
          intro hh
          simp only [Bool.and_eq_true] at hh
          exact ⟨ci, rfl, by simpa [List.isEmpty_iff] using hh.1⟩
      · next hcb =>
        intro hc
        exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcb
        exact hcb hc
      · next hcb =>
        intro hn
        exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcb
        exact hn hcb
      · intro _
        exact beq_iff_eq.mp hcod
    · exact nomatch h

/-- The pinned unary type's syntactic shape. -/
theorem natOpTyPinned_shape_un {env' : Env} {c : Name} {ty : Expr}
    (hu : c = ConLeche.natPredName)
    (h : ConLeche.natOpTyPinned env' c ty = true) :
    ty = .forallE (.const ConLeche.natName [])
      (.const ConLeche.natName []) := by
  unfold ConLeche.natOpTyPinned at h
  split at h
  · split at h
    · next a dom body =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hcod⟩ := h
      unfold ConLeche.natOpCod at hcod
      split at hcod
      · next hcb =>
        exfalso
        subst hu; exact absurd hcb (by decide)
      · exact by rw [beq_iff_eq.mp hcod]
    · exact nomatch h
  · next hc => exact absurd hu hc

/-- `natOpPinnedOk` at a fresh cons, for a name other than the head,
descends to the prefix (the pinned-type conjunct stays at the
extension — its shape is env-free, and its `Bool`-codomain storedness
conjunct is descended separately by the caller). -/
theorem natOpPinnedOk_descend {c₀ : ConstantInfo} {n : Name}
    (hne : n ≠ c₀.name)
    (hok : ConLeche.natOpPinnedOk ⟨c₀ :: env.consts, env.tables⟩ n = true) :
    ∃ cin, env.find? n = some cin ∧ cin.toConstantVal.levelParams = [] ∧
      ConLeche.natOpTyPinned ⟨c₀ :: env.consts, env.tables⟩ n
        cin.toConstantVal.type = true := by
  obtain ⟨cin, hf2, hl, hp⟩ := ConLeche.natOpPinnedOk_inv hok
  refine ⟨cin, ?_, hl, hp⟩
  rw [ConLeche.Env.find?_cons] at hf2
  split at hf2
  · next heq => exact absurd heq.symm hne
  · exact hf2

/-- The pinned codomain's name: `Bool` for the comparisons, `Nat`
otherwise. -/
@[expose] def natOpCodN (c : Name) : Name :=
  if c = ConLeche.natBeqName ∨ c = ConLeche.natBleName then ConLeche.boolName
  else ConLeche.natName

/-- Fragment terms resolve in the environment (the head `c` must itself be stored). -/
theorem constsResolve_of_natFragOk {c : Name}
    (hc : (env.find? c).isSome = true)
    (hnat : (env.find? ConLeche.natName).isSome = true) :
    ∀ {e : Expr}, ConLeche.Verify.natFragOk env c e = true → e.constsResolve env = true := by
  intro e
  induction e with
  | sort u => intro _; rfl
  | fvar idx ty =>
    intro h
    simp only [ConLeche.Verify.natFragOk, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2]
    simpa [Expr.constsResolve] using hnat
  | const n us =>
    intro h
    simp only [ConLeche.Verify.natFragOk, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Expr.constsResolve]
    rcases h with ⟨rfl, -⟩ | h
    · exact hc
    · revert h
      cases env.find? n with
      | none => intro h; exact nomatch h
      | some ci => intro _; rfl
  | app f a ihf iha =>
    intro h
    simp only [ConLeche.Verify.natFragOk, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | bvar _ => intro h; simp [ConLeche.Verify.natFragOk] at h
  | lam _ _ => intro h; simp [ConLeche.Verify.natFragOk] at h
  | forallE _ _ => intro h; simp [ConLeche.Verify.natFragOk] at h
  | letE _ _ _ => intro h; simp [ConLeche.Verify.natFragOk] at h
  | proj _ _ _ => intro h; simp [ConLeche.Verify.natFragOk] at h
  | lit _ => intro h; simp [ConLeche.Verify.natFragOk] at h

/-- The raw sides of a stored operation's recurrences are in the
fragment, from the guard and the dependencies' pins. -/
theorem natOpEquations_frag_of_guard {c : Name}
    (hg : natOpGuard env c = true)
    (hd : (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true) :
    ∀ eq ∈ ConLeche.natOpEquations 0 c,
      ConLeche.Verify.natFragOk env c eq.1 = true ∧
        ConLeche.Verify.natFragOk env c eq.2 = true := by
  obtain ⟨hN, hz, hs, hdeps, hbool⟩ :=
    ConLeche.Verify.natOpGuard_stored hg hd
  refine ConLeche.Verify.natOpEquations_frag hz hs
    (fun n hn _ => hdeps n hn) (fun hc => (hbool (by
      rcases hc with rfl | rfl <;> simp)).1)
    (fun hc => (hbool (by rcases hc with rfl | rfl <;> simp)).2)


/-! ## The substitution crossing -/

/-- **The crossing for the installing operation**: on a fragment expression of the prefix,
reading at the grown model is reading the expression with the operation's value substituted
in at the prefix model — the operation `c` is fresh, every other constant is stored and
agrees, and `c`'s own value is `v`'s. -/
theorem eval_substConst0_frag {M M' : Name → List Nat → V} {c : Name} {v : Expr}
    (hfresh : env.find? c = none) (hag : AgreeOn env M M') {φ : Name → Nat} {σ : Nat → V}
    {ρ : Nat → V} (hv : M' c [] = eval M φ σ ρ v) :
    ∀ {e : Expr}, ConLeche.Verify.natFragOk env c e = true →
      eval M' φ σ ρ e = eval M φ σ ρ (Expr.substConst0 c v e)
  | .sort _, _ => rfl
  | .fvar _ _, _ => rfl
  | .const n us, h => by
    simp only [ConLeche.Verify.natFragOk, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rw [show Expr.substConst0 n v (.const n []) = v from by
        rw [Expr.substConst0, ite_eq_left ⟨rfl, rfl⟩]]
      simpa using hv
    · have hs : (env.find? n).isSome = true := by
        revert h; cases env.find? n with
        | none => intro h; exact nomatch h
        | some _ => intro _; rfl
      have hne : n ≠ c := by rintro rfl; rw [hfresh] at hs; exact nomatch hs
      rw [show Expr.substConst0 c v (.const n us) = .const n us from by
        rw [Expr.substConst0, ite_eq_right (fun hh => hne hh.1)]]
      simp only [eval_const]
      rw [hag n hs]
  | .app f a, h => by
    simp only [ConLeche.Verify.natFragOk, Bool.and_eq_true] at h
    rw [show Expr.substConst0 c v (.app f a)
      = .app (Expr.substConst0 c v f) (Expr.substConst0 c v a) from rfl]
    simp only [eval_app]
    rw [eval_substConst0_frag hfresh hag hv h.1, eval_substConst0_frag hfresh hag hv h.2]
  | .bvar _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .proj _ _ _, h
  | .lit _, h => by simp [ConLeche.Verify.natFragOk] at h

/-! ## The transport at a fresh cons -/

/-- **One operation's entry at a fresh cons** that is not it. -/
theorem natOpsS_entry_cons {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : NatOpsS env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    {c : Name} (hcN : c ∈ ConLeche.natOpNames) (hne : c₀.name ≠ c) {ci : ConstantInfo}
    (hf₂ : (env.consC c₀).find? c = some ci) :
    natOpGuard (env.consC c₀) c = true ∧
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk (env.consC c₀)) = true ∧
    ∀ eq ∈ ConLeche.natOpEquations 0 c, ∀ (φ : Name → Nat) (x y : V),
      x ∈ˢ M' ConLeche.natName [] → y ∈ˢ M' ConLeche.natName [] →
      eval M' φ (natVars x y) ρ₀ eq.1 = eval M' φ (natVars x y) ρ₀ eq.2 := by
  rw [find?_consC_ne hne] at hf₂
  obtain ⟨hg, hpin, hlaws⟩ := h c hcN ci hf₂
  obtain ⟨hN, -, -, -, -⟩ := ConLeche.Verify.natOpGuard_stored hg hpin
  obtain ⟨ciN, hfN, -⟩ := ConLeche.Verify.storedNoLevels_exists hN
  have hNs : (env.find? ConLeche.natName).isSome = true := by rw [hfN]; rfl
  have hcs : (env.find? c).isSome = true := by rw [hf₂]; rfl
  refine ⟨ConLeche.Verify.natOpGuard_cons hfresh hg,
    ConLeche.Verify.natOpDepsOk_cons hfresh hpin, fun eq hq φ x y hx hy => ?_⟩
  obtain ⟨h1, h2⟩ := natOpEquations_frag_of_guard hg hpin eq hq
  rw [← hag _ hNs] at hx hy
  rw [← eval_congr_M hag ρ₀ (constsResolve_of_natFragOk hcs hNs h1),
    ← eval_congr_M hag ρ₀ (constsResolve_of_natFragOk hcs hNs h2)]
  exact hlaws eq hq φ x y hx hy

/-- **`NatOpsS` at a fresh cons that is no operation**: the guard and pins by
`natOpGuard_cons`/`natOpDepsOk_cons`, the equations by `eval_congr_M` (their sides resolve in
the prefix, `constsResolve_of_natFragOk`). -/
theorem natOpsS_cons_fresh {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : NatOpsS env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    (hnothead : c₀.name ∉ ConLeche.natOpNames) :
    NatOpsS (env.consC c₀) M' := by
  intro c hcN ci hf₂
  exact natOpsS_entry_cons h hfresh hag hcN (by rintro rfl; exact hnothead hcN) hf₂

/-- **A certified operation's dependencies at its install** (`natOpDepsOk_install` on
values): a stored dependency other than the operation carries its own law, which records its
pin. -/
theorem natOpDepsOkS_install {M : Name → List Nat → V} (hops : NatOpsS env M)
    (hdm : DivModS env M) {ci : ConstantInfo} {c : Name}
    (hname : ci.name = c) (hfresh : env.find? c = none)
    (hc : c ∈ ConLeche.natOpNames ∨ c ∈ ConLeche.natDivModNames)
    (hg : ConLeche.natOpGuard (env.consC ci) c = true)
    (hself : ConLeche.natOpStoredOk (env.consC ci) c = true) :
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk (env.consC ci)) = true := by
  subst hname
  rw [List.all_eq_true]
  intro n hn
  by_cases hne : n = ci.name
  · subst hne; exact ConLeche.natOpPinnedOk_of_storedOk hself
  · have hs2 := (ConLeche.natOpGuard_inv hg).2.1 n hn
    have hsE : (env.find? n).isSome = true := by
      rwa [find?_consC_ne (fun h => hne h.symm)] at hs2
    obtain ⟨cin, hfn⟩ := Option.isSome_iff_exists.mp hsE
    have hnm := ConLeche.natOpDeps_mem hc hn
    have hok : (ConLeche.natOpDeps n).all (ConLeche.natOpPinnedOk env) = true := by
      rcases hnm with hm | hm
      · exact (hops n hm cin hfn).2.1
      · exact (hdm n hm cin hfn).2.1
    exact ConLeche.Verify.natOpPinnedOk_cons hfresh
      (List.all_eq_true.mp hok n (ConLeche.mem_natOpDeps_self hnm))

/-! ## The establishment at the operation's own install -/

/-- **One recurrence, converted**: the recorded run on the substituted sides, both sides
graded values of one type `S`, and the crossing give the equation at the grown model. -/
theorem natEqLawS_of_run {M M' : Name → List Nat → V} {φ : Name → Nat} {c : Name}
    {v : Expr} (hde : DefEqClaimV env M φ) (hfresh : env.find? c = none)
    (hag : AgreeOn env M M') (hNs : (env.find? ConLeche.natName).isSome = true)
    (hN : IsTy (natN M)) (hvf : v.hasFvar = false) (hvb : v.looseBVarsBounded 0 = true)
    (hval : M' c [] = eval M φ σ₀ ρ₀ v) {e1 e2 : Expr}
    (hf1 : ConLeche.Verify.natFragOk env c e1 = true)
    (hf2 : ConLeche.Verify.natFragOk env c e2 = true)
    (hrun : ConLeche.isDefEqCore .verified false env 2 (Expr.substConst0 c v e1)
      (Expr.substConst0 c v e2) = .ok true)
    {S : V} (hS : IsTy S)
    (h1 : NatValS M φ S (Expr.substConst0 c v e1))
    (h2 : NatValS M φ S (Expr.substConst0 c v e2)) :
    ∀ x y : V, x ∈ˢ M' ConLeche.natName [] → y ∈ˢ M' ConLeche.natName [] →
      eval M' φ (natVars x y) ρ₀ e1 = eval M' φ (natVars x y) ρ₀ e2 := by
  intro x y hx hy
  rw [← hag _ hNs] at hx hy
  have hv : M' c [] = eval M φ (natVars x y) ρ₀ v := by
    rw [hval, eval_fvar_irrel hvf σ₀ (natVars x y)]
  rw [eval_substConst0_frag hfresh hag hv hf1, eval_substConst0_frag hfresh hag hv hf2]
  obtain ⟨hw1, hb1, hL1, hl1⟩ := ConLeche.Verify.natFrag_subst_syntax hvf hvb hf1
  obtain ⟨hw2, hb2, hL2, hl2⟩ := ConLeche.Verify.natFrag_subst_syntax hvf hvb hf2
  obtain ⟨hg1, hm1⟩ := h1 x y hx hy
  obtain ⟨hg2, hm2⟩ := h2 x y hx hy
  exact hS.eq_of_ne_pt hm1 hm2 (hde hrun ⟨hw1, hb1, hL1⟩ ⟨hw2, hb2, hL2⟩ (natVars x y)
    (fvarsOk_natVars hN hx hy hl1) (fvarsOk_natVars hN hx hy hl2) hg1 hg2)

/-- **The installing operation's value is its own head**: graded and in its pinned type, read
at the two variables. -/
theorem natSelfHeadS {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {env' : Env}
    {type' value' : Expr} (hvf : value'.hasFvar = false) (hN : IsTy (natN M))
    (hpin : ConLeche.natOpTyPinned env' c type' = true)
    (hvwd : WellDenoted M φ σ₀ ρ₀ value')
    (hvmem : eval M φ σ₀ ρ₀ value' ∈ˢ eval M φ σ₀ ρ₀ type') :
    (c ≠ ConLeche.natPredName → NatBinHeadS M φ value' (M (natOpCodN c) [])) ∧
    (c = ConLeche.natPredName → NatUnHeadS M φ value' (natN M)) := by
  refine ⟨fun hcp => ?_, fun hcp => ?_⟩
  · obtain ⟨cod, hty, hcmp, hncmp⟩ := natOpTyPinned_shape_bin hcp hpin
    subst hty
    by_cases hccmp : c = ConLeche.natBeqName ∨ c = ConLeche.natBleName
    · obtain ⟨rfl, -⟩ := hcmp hccmp
      rw [show natOpCodN c = ConLeche.boolName from by unfold natOpCodN; rw [ite_eq_left hccmp]]
      exact natBinHeadS_of_closed hvf hN hvwd (by simpa using hvmem)
    · obtain rfl := hncmp hccmp
      rw [show natOpCodN c = ConLeche.natName from by unfold natOpCodN; rw [ite_eq_right hccmp]]
      exact natBinHeadS_of_closed hvf hN hvwd (by simpa using hvmem)
  · have hty := natOpTyPinned_shape_un hcp hpin
    subst hty
    exact natUnHeadS_of_closed hvf hN hvwd (by simpa using hvmem)

/-- **`NatOpsS` at the operation's own install** — the run-certificate conversion end to end:
each recorded run on a substituted recurrence (`NatEqsRun`) becomes an equation of values at
the prefix model through the claim, and the crossing restates it at the grown model `M'`, in
which the operation is its value (`hval`).

The prefix supplies: its laws (`hprev`, `hdm`, `hnh`), its type laws (`hct`, for the pinned
dependency heads and `Bool`), and, at every `φ`, the claim and the operation's value graded and
in its declared type (`hvwd`, `hvmem`: the harvest's facts). -/
theorem natOpsS_install {M M' : Name → List Nat → V}
    {c : Name} {lps : List Name} {type' value' : Expr} {hint : ReducibilityHint}
    (hde : ∀ φ, DefEqClaimV env M φ)
    (hprev : NatOpsS env M) (hdm : DivModS env M) (hnh : NatHeadsS env M)
    (hct : ∀ n ci, env.find? n = some ci → ConstTyS M ci)
    (hcmem : c ∈ ConLeche.natOpNames) (hfresh : env.find? c = none)
    (hs : natLitSupported env = true)
    (hg2 : natOpGuard (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c = true)
    (hself : ConLeche.natOpStoredOk (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c
      = true)
    (hruns : ConLeche.Semantics.NatEqsRun env
      ((ConLeche.natOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c value' eq.1, Expr.substConst0 c value' eq.2)))
    (hvf' : value'.hasFvar = false) (hbv' : value'.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted M φ σ₀ ρ₀ value')
    (hvmem : ∀ φ, eval M φ σ₀ ρ₀ value' ∈ˢ eval M φ σ₀ ρ₀ type')
    (hag : AgreeOn env M M') (hval : ∀ φ, M' c [] = eval M φ σ₀ ρ₀ value') :
    NatOpsS (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) M' := by
  have hdepsOk := natOpDepsOkS_install hprev hdm (ci := .defnInfo ⟨c, lps, type'⟩ value' hint)
    rfl hfresh (Or.inl hcmem) hg2 hself
  intro cq hcqN ci' hf₂
  by_cases hne : cq = c
  case neg => exact natOpsS_entry_cons (c₀ := .defnInfo ⟨c, lps, type'⟩ value' hint) hprev hfresh hag hcqN (fun h => hne h.symm) hf₂
  subst cq
  refine ⟨hg2, hdepsOk, fun eq hq φ => ?_⟩
  obtain ⟨e1, e2⟩ := eq
  obtain ⟨hN₂, hz₂, hs₂, hdeps₂, hbool₂⟩ := ConLeche.Verify.natOpGuard_stored hg2 hdepsOk
  have tr : ∀ {n : Name}, n ≠ c →
      ConLeche.Verify.storedNoLevels (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) n →
      ConLeche.Verify.storedNoLevels env n := fun hne h =>
    ConLeche.Verify.storedNoLevels_of_cons
      (ci := .defnInfo ⟨c, lps, type'⟩ value' hint) rfl hne h
  have hnz : ConLeche.natZeroName ≠ c :=
    ConLeche.Verify.ne_of_mem_natOpNames (by decide) hcqN
  have hns : ConLeche.natSuccName ≠ c :=
    ConLeche.Verify.ne_of_mem_natOpNames (by decide) hcqN
  have hnT : ConLeche.boolTrueName ≠ c :=
    ConLeche.Verify.ne_of_mem_natOpNames (by decide) hcqN
  have hnF : ConLeche.boolFalseName ≠ c :=
    ConLeche.Verify.ne_of_mem_natOpNames (by decide) hcqN
  obtain ⟨hfr1, hfr2⟩ := ConLeche.Verify.natOpEquations_frag
    (env := env) (c := c) (tr hnz hz₂) (tr hns hs₂)
    (fun n hn hne => tr hne (hdeps₂ n hn))
    (fun hc => tr hnT (hbool₂ (by rcases hc with rfl | rfl <;> simp)).1)
    (fun hc => tr hnF (hbool₂ (by rcases hc with rfl | rfl <;> simp)).2)
    (e1, e2) hq
  have hrun := hruns _ (List.mem_map.mpr ⟨(e1, e2), hq, rfl⟩)
  obtain ⟨cvN, caps, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN, -⟩ :=
    ConLeche.natLitSupported_inv hs
  have hNs : (env.find? ConLeche.natName).isSome = true := by rw [hfN]; rfl
  have hN : IsTy (natN M) := (hnh hs).2.2
  -- the operation's pinned type, read off its stored record
  have hpin : ConLeche.natOpTyPinned (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c type'
      = true := by
    obtain ⟨ci, hf, -, hp⟩ :=
      ConLeche.natOpPinnedOk_inv (ConLeche.natOpPinnedOk_of_storedOk hself)
    rw [ConLeche.Env.find?_cons,
      ite_eq_left (show (ConstantInfo.defnInfo ⟨c, lps, type'⟩ value' hint).name = c from rfl)]
      at hf
    obtain rfl := Option.some.inj hf
    exact hp
  have hself2 := natSelfHeadS hvf' hN hpin (hvwd φ) (hvmem φ)
  -- the pinned dependency heads
  have hdepBin : ∀ o ∈ ConLeche.natOpDeps c, o ≠ c →
      ¬(o = ConLeche.natBeqName ∨ o = ConLeche.natBleName) →
      ¬(o = ConLeche.natPredName) → NatBinHeadS M φ (.const o []) (natN M) := by
    intro o ho hone honcmp honun
    obtain ⟨cio, hfo, hlpo, hpino⟩ :=
      natOpPinnedOk_descend (c₀ := .defnInfo ⟨c, lps, type'⟩ value' hint) hone
        (List.all_eq_true.mp hdepsOk o ho)
    obtain ⟨cod, hty, -, hcodN⟩ := natOpTyPinned_shape_bin honun hpino
    exact natBinHeadS_of_constTy (ConLeche.Env.find?_name hfo) (hct _ _ hfo) hlpo
      (by rw [hty, hcodN honcmp]) hN
  have hdepUn : ∀ o ∈ ConLeche.natOpDeps c, o ≠ c → o = ConLeche.natPredName →
      NatUnHeadS M φ (.const o []) (natN M) := by
    intro o ho hone houn
    obtain ⟨cio, hfo, hlpo, hpino⟩ :=
      natOpPinnedOk_descend (c₀ := .defnInfo ⟨c, lps, type'⟩ value' hint) hone
        (List.all_eq_true.mp hdepsOk o ho)
    exact natUnHeadS_of_constTy (ConLeche.Env.find?_name hfo) (hct _ _ hfo) hlpo
      (natOpTyPinned_shape_un houn hpino) hN
  -- the `Bool` constructors, graded values of the stored `Bool`, a type
  have hboolV : (c = ConLeche.natBeqName ∨ c = ConLeche.natBleName) →
      NatValS M φ (M ConLeche.boolName []) (.const ConLeche.boolTrueName []) ∧
      NatValS M φ (M ConLeche.boolName []) (.const ConLeche.boolFalseName []) ∧
      IsTy (M ConLeche.boolName []) := by
    intro hc
    obtain ⟨⟨ciT, hfT, htyT⟩, ⟨ciF, hfF, htyF⟩⟩ :=
      ConLeche.natOpGuard_boolTy hg2 (by rcases hc with h | h <;> simp [h])
    rw [find?_consC_ne (fun h => hnT h.symm)] at hfT
    rw [find?_consC_ne (fun h => hnF h.symm)] at hfF
    obtain ⟨ciT', hfT', hlT⟩ := ConLeche.Verify.storedNoLevels_exists
      (tr hnT (hbool₂ (by rcases hc with rfl | rfl <;> simp)).1)
    obtain ⟨ciF', hfF', hlF⟩ := ConLeche.Verify.storedNoLevels_exists
      (tr hnF (hbool₂ (by rcases hc with rfl | rfl <;> simp)).2)
    rw [hfT] at hfT'; obtain rfl := Option.some.inj hfT'
    rw [hfF] at hfF'; obtain rfl := Option.some.inj hfF'
    obtain ⟨hT, hB⟩ := natValS_const_of_constTy (φ := φ) (ConLeche.Env.find?_name hfT)
      (hct _ _ hfT) hlT htyT
    exact ⟨hT, (natValS_const_of_constTy (ConLeche.Env.find?_name hfF) (hct _ _ hfF) hlF
      htyF).1, hB⟩
  -- one recurrence, closed
  have close : ∀ {S : V}, IsTy S →
      NatValS M φ S (Expr.substConst0 c value' e1) →
      NatValS M φ S (Expr.substConst0 c value' e2) →
      ∀ x y : V, x ∈ˢ M' ConLeche.natName [] → y ∈ˢ M' ConLeche.natName [] →
        eval M' φ (natVars x y) ρ₀ e1 = eval M' φ (natVars x y) ρ₀ e2 :=
    fun hS h1 h2 => natEqLawS_of_run (hde φ) hfresh hag hNs hN hvf' hbv' (hval φ) hfr1 hfr2
      hrun hS h1 h2
  have hvx := natVal_var0 M φ
  have hvy := natVal_var1 M φ
  have hz : NatValS M φ (natN M) (.const ConLeche.natZeroName []) := natVal_zero hnh hs
  clear hf₂
  rcases (show c = ConLeche.natPredName ∨ c = ConLeche.natAddName ∨
      c = ConLeche.natSubName ∨ c = ConLeche.natMulName ∨
      c = ConLeche.natPowName ∨ c = ConLeche.natBeqName ∨
      c = ConLeche.natBleName from by
    simpa [ConLeche.natOpNames] using hcmem) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `Nat.pred`
    have hun := hself2.2 rfl
    have hS := hN
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natUnHeadS_app hun hz)
        (by simpa +decide [Expr.substConst0] using hz)
    · exact close hS (by simpa +decide [Expr.substConst0] using natUnHeadS_app hun (natVal_succ hnh hs hvx))
        (by simpa +decide [Expr.substConst0] using hvx)
  · -- `Nat.add`
    have hbin : NatBinHeadS M φ value' (natN M) := by
      simpa only [show natOpCodN ConLeche.natAddName = ConLeche.natName from by
        unfold natOpCodN; rw [ite_eq_right (by decide)]] using hself2.1 (by decide)
    have hS := hN
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx hz)
        (by simpa +decide [Expr.substConst0] using hvx)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using natVal_succ hnh hs (natBinHeadS_app hbin hvx hvy))
  · -- `Nat.sub`
    have hbin : NatBinHeadS M φ value' (natN M) := by
      simpa only [show natOpCodN ConLeche.natSubName = ConLeche.natName from by
        unfold natOpCodN; rw [ite_eq_right (by decide)]] using hself2.1 (by decide)
    have hpred := hdepUn ConLeche.natPredName (by decide) (by decide) rfl
    have hS := hN
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx hz)
        (by simpa +decide [Expr.substConst0] using hvx)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using natUnHeadS_app hpred (natBinHeadS_app hbin hvx hvy))
  · -- `Nat.mul`
    have hbin : NatBinHeadS M φ value' (natN M) := by
      simpa only [show natOpCodN ConLeche.natMulName = ConLeche.natName from by
        unfold natOpCodN; rw [ite_eq_right (by decide)]] using hself2.1 (by decide)
    have hadd := hdepBin ConLeche.natAddName (by decide) (by decide) (by decide) (by decide)
    have hS := hN
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx hz)
        (by simpa +decide [Expr.substConst0] using hz)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using natBinHeadS_app hadd (natBinHeadS_app hbin hvx hvy) hvx)
  · -- `Nat.pow`
    have hbin : NatBinHeadS M φ value' (natN M) := by
      simpa only [show natOpCodN ConLeche.natPowName = ConLeche.natName from by
        unfold natOpCodN; rw [ite_eq_right (by decide)]] using hself2.1 (by decide)
    have hmul := hdepBin ConLeche.natMulName (by decide) (by decide) (by decide) (by decide)
    have hS := hN
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx hz)
        (by simpa +decide [Expr.substConst0] using natVal_succ hnh hs hz)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using natBinHeadS_app hmul (natBinHeadS_app hbin hvx hvy) hvx)
  · -- `Nat.beq`
    obtain ⟨hT, hF, hS⟩ := hboolV (Or.inl rfl)
    have hbin : NatBinHeadS M φ value' (M ConLeche.boolName []) := by
      simpa only [show natOpCodN ConLeche.natBeqName = ConLeche.boolName from by
        unfold natOpCodN; rw [ite_eq_left (by decide)]] using hself2.1 (by decide)
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hz hz)
        (by simpa +decide [Expr.substConst0] using hT)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hz (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using hF)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin (natVal_succ hnh hs hvx) hz)
        (by simpa +decide [Expr.substConst0] using hF)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin (natVal_succ hnh hs hvx) (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx hvy)
  · -- `Nat.ble`
    obtain ⟨hT, hF, hS⟩ := hboolV (Or.inr rfl)
    have hbin : NatBinHeadS M φ value' (M ConLeche.boolName []) := by
      simpa only [show natOpCodN ConLeche.natBleName = ConLeche.boolName from by
        unfold natOpCodN; rw [ite_eq_left (by decide)]] using hself2.1 (by decide)
    simp +decide [ConLeche.natOpEquations] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hz hvy)
        (by simpa +decide [Expr.substConst0] using hT)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin (natVal_succ hnh hs hvx) hz)
        (by simpa +decide [Expr.substConst0] using hF)
    · exact close hS (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin (natVal_succ hnh hs hvx) (natVal_succ hnh hs hvy))
        (by simpa +decide [Expr.substConst0] using natBinHeadS_app hbin hvx hvy)

end ConLeche.Model
