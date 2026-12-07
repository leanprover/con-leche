module

public import ConLeche.Model.NatEqs
public import ConLeche.Verify.ByteOpFrag

public section

/-!
# The certified byte array operations' recurrences on values (task #656, lean4#16917)

`ByteOps` (`Model/Env/Laws.lean`) states each stored byte array operation's recurrences
(`byteOpEquations`) as equations of values at the three-variable valuation `byteVars x l i`
(`fvar 0 ↦ x : UInt8`, `fvar 1 ↦ l : List UInt8`, `fvar 2 ↦ i : Nat`).  As for the structural
`Nat` operations (`Model/NatEqs.lean`): at the operation's own install the definition's run
records one `isDefEqCore` run per recurrence with the operation's value substituted in
(`EqsRun` at depth `3`); the definitional-equality claim at the pre-insertion environment
turns each run into an equation of values, and the substitution crossing restates it at the
extension's model.  The grading of the compared sides is the value walk `ByteVal`, over the
support constants' pinned types (`ByteSupp`, from the install guard `byteOpGuard`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint ρ₀ σ₀)
open ConLeche.Verify (byteFragOk byteVarTy)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The three variables -/

@[simp] theorem byteVars_zero (x l i : V) : byteVars x l i 0 = x := by simp [byteVars, setF]
@[simp] theorem byteVars_one (x l i : V) : byteVars x l i 1 = l := by simp [byteVars, setF]
@[simp] theorem byteVars_two (x l i : V) : byteVars x l i 2 = i := by simp [byteVars, setF]

/-- The stored `UInt8`. -/
abbrev u8N (M : Name → List Nat → V) : V := M ConLeche.uint8Name []

/-- The value of `List.{0} UInt8`. -/
noncomputable abbrev byteListN (M : Name → List Nat → V) : V :=
  SetTheory.app (M ConLeche.listName [0]) (M ConLeche.uint8Name [])

/-! ## The support constants' memberships -/

/-- **What the support constants' pinned types give**: the memberships the byte recurrences'
sides are graded by. -/
structure ByteSupp (M : Name → List Nat → V) : Prop where
  natTy : IsTy (M ConLeche.natName [])
  zero : M ConLeche.natZeroName [] ∈ˢ M ConLeche.natName []
  succ : M ConLeche.natSuccName [] ∈ˢ
    piR 1 (M ConLeche.natName []) (fun _ => M ConLeche.natName [])
  u : M ConLeche.uint8Name [] ∈ˢ (univ 1 : V)
  ba : M ConLeche.byteArrayName [] ∈ˢ (univ 1 : V)
  list : M ConLeche.listName [0] ∈ˢ piV (univ 1) fun _ => univ 1
  arr : M ConLeche.arrayName [0] ∈ˢ piV (univ 1) fun _ => univ 1
  nil : M ConLeche.listNilName [0] ∈ˢ
    piV (univ 1) fun x => SetTheory.app (M ConLeche.listName [0]) x
  cons : M ConLeche.listConsName [0] ∈ˢ piV (univ 1) fun x =>
    piV x fun _ => piV (SetTheory.app (M ConLeche.listName [0]) x) fun _ =>
      SetTheory.app (M ConLeche.listName [0]) x
  amk : M ConLeche.arrayMkName [0] ∈ˢ piV (univ 1) fun x =>
    piV (SetTheory.app (M ConLeche.listName [0]) x) fun _ =>
      SetTheory.app (M ConLeche.arrayName [0]) x
  bmk : M ConLeche.byteArrayMkName [] ∈ˢ
    piV (SetTheory.app (M ConLeche.arrayName [0]) (M ConLeche.uint8Name [])) fun _ =>
      M ConLeche.byteArrayName []

/-- **The support memberships**, from the type laws and the guard `byteArraySupported`. -/
theorem byteSupp_of {M : Name → List Nat → V} (hnh : NatHeads env M)
    (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci)
    (h : ConLeche.byteArraySupported env = true) : ByteSupp M := by
  obtain ⟨hs, ciB, ciBM, ciA, ciAM, ciU, ciL, ciN, ciC, hfB, gB, hfBM, gBM, hfA, gA,
    hfAM, gAM, hfU, gU, hfL, gL, hfN, gN, hfC, gC⟩ := ConLeche.byteArraySupported_inv h
  obtain ⟨hlpB, hTB⟩ := ConLeche.byteArrayTyOk_inv gB
  obtain ⟨hlpBM, hTBM⟩ := ConLeche.byteArrayMkTyOk_inv gBM
  obtain ⟨pA, hlpA, hTA⟩ := ConLeche.arrayTyOk_inv gA
  obtain ⟨pAM, hlpAM, hTAM⟩ := ConLeche.arrayMkTyOk_inv gAM
  obtain ⟨hlpU, hTU⟩ := ConLeche.uint8TyOk_inv gU
  obtain ⟨pL, hlpL, hTL⟩ := ConLeche.listTyOk_inv gL
  obtain ⟨pN, hlpN, hTN⟩ := ConLeche.listNilTyOk_inv gN
  obtain ⟨pC, hlpC, hTC⟩ := ConLeche.listConsTyOk_inv gC
  obtain ⟨hz, hsc, hNty⟩ := hnh hs
  have law := fun n ci (hf : env.find? n = some ci) vals hlen => by
    have := (hct n ci hf vals hlen).2
    rw [ConLeche.Env.find?_name hf] at this
    exact this
  have hBm := law _ _ hfB [] (by simp [hlpB])
  have hBMm := law _ _ hfBM [] (by simp [hlpBM])
  have hAm := law _ _ hfA [0] (by simp [hlpA])
  have hAMm := law _ _ hfAM [0] (by simp [hlpAM])
  have hUm := law _ _ hfU [] (by simp [hlpU])
  have hLm := law _ _ hfL [0] (by simp [hlpL])
  have hNm := law _ _ hfN [0] (by simp [hlpN])
  have hCm := law _ _ hfC [0] (by simp [hlpC])
  rw [hTB] at hBm
  rw [hTBM] at hBMm
  rw [hTA] at hAm
  rw [hTAM] at hAMm
  rw [hTU] at hUm
  rw [hTL] at hLm
  rw [hTN] at hNm
  rw [hTC] at hCm
  simp only [eval_sort, eval_forallE, eval_app, eval_const, eval_bvar, Level.eval, hlpB, hlpBM,
    hlpA, hlpAM, hlpU, hlpL, hlpN, hlpC, ConLeche.Level.assign, ↓reduceIte, List.map_cons,
    List.map_nil, push] at hBm hBMm hAm hAMm hUm hLm hNm hCm
  exact ⟨hNty, hz, hsc, hUm, hBm, hLm, hAm, hNm, hCm, hAMm, hBMm⟩

/-- `UInt8.ofNat`'s membership, from its type law and its pinned type. -/
theorem byteSuppOfNat_of {M : Name → List Nat → V}
    (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci)
    (h : ConLeche.byteLitSupported env = true) :
    M ConLeche.uint8OfNatName [] ∈ˢ
      piV (M ConLeche.natName []) fun _ => M ConLeche.uint8Name [] := by
  obtain ⟨-, -, -, -, -, -, ciUO, -, -, -, -, -, -, -, -, -, -, -, -, -, hfUO, gUO, -⟩ :=
    ConLeche.byteLitSupported_inv h
  obtain ⟨hlpUO, hTUO⟩ := ConLeche.uint8OfNatTyOk_inv gUO
  have hUOm := (hct _ _ hfUO [] (by simp [hlpUO])).2
  rw [ConLeche.Env.find?_name hfUO, hTUO] at hUOm
  simpa only [eval_forallE, eval_const, List.map_nil] using hUOm

namespace ByteSupp

variable {M : Name → List Nat → V} (S : ByteSupp M)
include S

theorem uTy : IsTy (u8N M) := IsTy_of_mem_univ S.u
theorem baTy : IsTy (M ConLeche.byteArrayName []) := IsTy_of_mem_univ S.ba
theorem listTy : IsTy (byteListN M) := IsTy_of_mem_univ (app_mem_piV S.list S.u)
theorem arrTy : IsTy (SetTheory.app (M ConLeche.arrayName [0]) (M ConLeche.uint8Name [])) :=
  IsTy_of_mem_univ (app_mem_piV S.arr S.u)

end ByteSupp

/-! ## The graded-value walk -/

/-- **A graded value in `S`** at every byte, byte list and `Nat` value. -/
@[expose] def ByteVal (M : Name → List Nat → V) (φ : Name → Nat) (S : V) (e : Expr) : Prop :=
  ∀ x l i : V, x ∈ˢ u8N M → l ∈ˢ byteListN M → i ∈ˢ M ConLeche.natName [] →
    WellDenoted M φ (byteVars x l i) ρ₀ e ∧ eval M φ (byteVars x l i) ρ₀ e ∈ˢ S

theorem byteVal_x (M : Name → List Nat → V) (φ : Name → Nat) :
    ByteVal M φ (u8N M) (.fvar 0 (byteVarTy 0)) :=
  fun x _ _ hx _ _ => ⟨by simp, by simpa using hx⟩

theorem byteVal_l (M : Name → List Nat → V) (φ : Name → Nat) :
    ByteVal M φ (byteListN M) (.fvar 1 (byteVarTy 1)) :=
  fun _ l _ _ hl _ => ⟨by simp, by simpa using hl⟩

theorem byteVal_i (M : Name → List Nat → V) (φ : Name → Nat) :
    ByteVal M φ (M ConLeche.natName []) (.fvar 2 (byteVarTy 2)) :=
  fun _ _ i _ _ hi => ⟨by simp, by simpa using hi⟩

/-- A free-variable-free term reads alike at every valuation. -/
theorem byteVal_closed {M : Name → List Nat → V} {φ : Name → Nat} {S : V} {e : Expr}
    (hf : e.hasFvar = false) (hwd : WellDenoted M φ σ₀ ρ₀ e)
    (hmem : eval M φ σ₀ ρ₀ e ∈ˢ S) : ByteVal M φ S e :=
  fun x l i _ _ _ => ⟨by rw [WD_fvar_irrel hf _ σ₀]; exact hwd,
    by rw [eval_fvar_irrel hf _ σ₀]; exact hmem⟩

/-- A level-free or level-`0` constant, by its value. -/
theorem byteVal_const {M : Name → List Nat → V} {φ : Name → Nat} {S : V} {n : Name}
    {us : List Level} (h : M n (us.map (Level.eval φ)) ∈ˢ S) : ByteVal M φ S (.const n us) :=
  byteVal_closed rfl (by simp) (by simpa using h)

/-- An application whose result type does not depend on the argument. -/
theorem byteVal_app {M : Name → List Nat → V} {φ : Name → Nat} {A B : V} {f a : Expr}
    (hA : IsTy A) (hf : ByteVal M φ (piV A fun _ => B) f) (ha : ByteVal M φ A a) :
    ByteVal M φ B (.app f a) := by
  intro x l i hx hl hi
  obtain ⟨hfok, hfm⟩ := hf x l i hx hl hi
  obtain ⟨haok, ham⟩ := ha x l i hx hl hi
  refine ⟨?_, ?_⟩
  · rw [WD_app]
    exact ⟨hfok, haok, appliesTo_of_mem_piV hfm hA ham⟩
  · simpa using app_mem_piV hfm ham

/-- An application to a constant type argument (the `UInt8` instances of `List.nil`,
`List.cons`, `Array.mk`). -/
theorem byteVal_appConst {M : Name → List Nat → V} {φ : Name → Nat} {A : V} {F : V → V}
    {f : Expr} {n : Name} (hA : IsTy A) (hf : ByteVal M φ (piV A F) f)
    (hn : M n [] ∈ˢ A) : ByteVal M φ (F (M n [])) (.app f (.const n [])) := by
  intro x l i hx hl hi
  obtain ⟨hfok, hfm⟩ := hf x l i hx hl hi
  refine ⟨?_, ?_⟩
  · rw [WD_app]
    exact ⟨hfok, by simp, by simpa using appliesTo_of_mem_piV hfm hA hn⟩
  · simpa using app_mem_piV hfm hn

namespace ByteSupp

variable {M : Name → List Nat → V} (S : ByteSupp M) (φ : Name → Nat)
include S

theorem val_nil : ByteVal M φ (byteListN M) ConLeche.byteListNil := by
  unfold ConLeche.byteListNil
  exact byteVal_appConst (F := fun x => SetTheory.app (M ConLeche.listName [0]) x)
    (IsTy_univ 1) (byteVal_const (by simpa [Level.eval] using S.nil)) S.u

theorem val_cons {x l : Expr} (hx : ByteVal M φ (u8N M) x) (hl : ByteVal M φ (byteListN M) l) :
    ByteVal M φ (byteListN M) (ConLeche.byteListCons x l) := by
  unfold ConLeche.byteListCons
  have h1 := byteVal_appConst (φ := φ) (IsTy_univ 1)
    (byteVal_const (φ := φ) (us := [.zero]) (by simpa [Level.eval] using S.cons)) S.u
  exact byteVal_app S.listTy (byteVal_app S.uTy h1 hx) hl

theorem val_ba {l : Expr} (hl : ByteVal M φ (byteListN M) l) :
    ByteVal M φ (M ConLeche.byteArrayName []) (ConLeche.byteArrayOfList l) := by
  unfold ConLeche.byteArrayOfList
  have h1 := byteVal_appConst (φ := φ) (IsTy_univ 1)
    (byteVal_const (φ := φ) (us := [.zero]) (by simpa [Level.eval] using S.amk)) S.u
  exact byteVal_app S.arrTy (byteVal_const (by simpa using S.bmk))
    (byteVal_app S.listTy h1 hl)

theorem val_zero : ByteVal M φ (M ConLeche.natName []) (.const ConLeche.natZeroName []) :=
  byteVal_const (by simpa using S.zero)

theorem val_succ {t : Expr} (ht : ByteVal M φ (M ConLeche.natName []) t) :
    ByteVal M φ (M ConLeche.natName []) (.app (.const ConLeche.natSuccName []) t) := by
  intro x l i hx hl hi
  obtain ⟨htok, htm⟩ := ht x l i hx hl hi
  refine ⟨?_, ?_⟩
  · rw [WD_app]
    refine ⟨by simp, htok, ?_⟩
    simpa using appliesTo_of_mem_piR S.succ S.natTy htm
  · simpa using app_mem_piR_pos Nat.one_ne_zero S.succ htm

theorem val_lit (k : Nat) : ByteVal M φ (M ConLeche.natName []) (.lit (.natVal k)) := by
  have h := natLit_facts S.zero S.succ S.natTy k
  exact byteVal_closed rfl (by simpa using h.1) (by simpa using h.2)

theorem val_byte (hUO : M ConLeche.uint8OfNatName [] ∈ˢ
      piV (M ConLeche.natName []) fun _ => M ConLeche.uint8Name []) (k : Nat) :
    ByteVal M φ (u8N M) (.app (.const ConLeche.uint8OfNatName []) (.lit (.natVal k))) :=
  byteVal_app S.natTy (byteVal_const (by simpa using hUO)) (S.val_lit φ k)

end ByteSupp

/-- **The three variables are placed** wherever every leaf is one of them at its annotation. -/
theorem fvarsOk_byteVars {M : Name → List Nat → V} {φ : Name → Nat} (S : ByteSupp M)
    {x l i : V} (hx : x ∈ˢ u8N M) (hl : l ∈ˢ byteListN M) (hi : i ∈ˢ M ConLeche.natName [])
    {e : Expr} (hleaf : ∀ l' ∈ e.fvarLeaves, l'.1 < 3 ∧ l'.2 = byteVarTy l'.1) :
    FvarsOk M φ (byteVars x l i) e := by
  intro l' hl'
  obtain ⟨hlt, hty⟩ := hleaf l' hl'
  rw [hty]
  obtain h0 | h1 | h2 : l'.1 = 0 ∨ l'.1 = 1 ∨ l'.1 = 2 := by omega
  · rw [h0]
    exact ⟨by simpa [byteVarTy] using hx, by simp [byteVarTy], by simpa [byteVarTy] using S.uTy⟩
  · rw [h1]
    refine ⟨by simpa [byteVarTy, Level.eval] using hl, ?_, by simpa [byteVarTy, Level.eval]
      using S.listTy⟩
    simp only [byteVarTy, WD_app, eval_const, List.map_cons, List.map_nil, Level.eval]
    exact ⟨by simp, by simp, appliesTo_of_mem_piV S.list (IsTy_univ 1) S.u⟩
  · rw [h2]
    exact ⟨by simpa [byteVarTy] using hi, by simp [byteVarTy], by simpa [byteVarTy] using S.natTy⟩

/-! ## The substitution crossing -/

/-- **The crossing for the installing operation**: on a fragment expression of the prefix,
reading at the grown model is reading the expression with the operation's value substituted in
at the prefix model. -/
theorem eval_substConst0_byteFrag {M M' : Name → List Nat → V} {c : Name} {v : Expr}
    (hfresh : env.find? c = none) (hag : AgreeOn env M M') {φ : Name → Nat} {σ : Nat → V}
    {ρ : Nat → V} (hv : M' c [] = eval M φ σ ρ v) :
    ∀ {e : Expr}, byteFragOk env c e = true →
      eval M' φ σ ρ e = eval M φ σ ρ (Expr.substConst0 c v e)
  | .fvar _ _, _ => rfl
  | .const n us, h => by
    simp only [byteFragOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at h
    rcases h with ⟨rfl, rfl⟩ | hs
    · rw [show Expr.substConst0 n v (.const n []) = v from by
        rw [Expr.substConst0, ite_eq_left ⟨rfl, rfl⟩]]
      simpa using hv
    · have hne : n ≠ c := by rintro rfl; rw [hfresh] at hs; exact nomatch hs
      rw [show Expr.substConst0 c v (.const n us) = .const n us from by
        rw [Expr.substConst0, ite_eq_right (fun hh => hne hh.1)]]
      simp only [eval_const]
      rw [hag n hs]
  | .app f a, h => by
    simp only [byteFragOk, Bool.and_eq_true] at h
    rw [show Expr.substConst0 c v (.app f a)
      = .app (Expr.substConst0 c v f) (Expr.substConst0 c v a) from rfl]
    simp only [eval_app]
    rw [eval_substConst0_byteFrag hfresh hag hv h.1, eval_substConst0_byteFrag hfresh hag hv h.2]
  | .lit (.natVal n), h => by
    simp only [byteFragOk, ConLeche.natLitStored, Bool.and_eq_true] at h
    rw [show Expr.substConst0 c v (.lit (.natVal n)) = .lit (.natVal n) from rfl]
    have hz := hag _ h.1.2
    have hs := hag _ h.2
    simp only [eval_natLit]
    induction n with
    | zero => simp [ConLeche.natLitVal, hz]
    | succ k ih => simp [ConLeche.natLitVal, hs, ih]
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .proj _ _ _, h
  | .lit (.strVal _), h | .lit (.byteArrayVal _), h => by simp [byteFragOk] at h

/-! ## The transport along an agreement and at a fresh cons -/

/-- **One operation's recurrences, carried to a model agreeing on the stored names.** -/
theorem byteOpsS_entry_move {M M' : Name → List Nat → V}
    (hag : AgreeOn env M M') {c : Name} (hcN : c ∈ ConLeche.byteOpNames)
    (hcs : (env.find? c).isSome = true)
    (hg : ∀ n ∈ ConLeche.byteOpReads c, (env.find? n).isSome = true)
    (hlaws : ∀ eq ∈ ConLeche.byteOpEquations 0 c, ∀ (φ : Name → Nat) (x l i : V),
      x ∈ˢ M ConLeche.uint8Name [] →
      l ∈ˢ SetTheory.app (M ConLeche.listName [0]) (M ConLeche.uint8Name []) →
      i ∈ˢ M ConLeche.natName [] →
      eval M φ (byteVars x l i) ρ₀ eq.1 = eval M φ (byteVars x l i) ρ₀ eq.2) :
    ∀ eq ∈ ConLeche.byteOpEquations 0 c, ∀ (φ : Name → Nat) (x l i : V),
      x ∈ˢ M' ConLeche.uint8Name [] →
      l ∈ˢ SetTheory.app (M' ConLeche.listName [0]) (M' ConLeche.uint8Name []) →
      i ∈ˢ M' ConLeche.natName [] →
      eval M' φ (byteVars x l i) ρ₀ eq.1 = eval M' φ (byteVars x l i) ρ₀ eq.2 := by
  intro eq hq φ x l i hx hl hi
  obtain ⟨hnat, -, -, hU, hL, -, -, -⟩ := ConLeche.Verify.byteOpReads_stored hg
  have hN : (env.find? ConLeche.natName).isSome = true := by
    simp only [ConLeche.natLitStored, Bool.and_eq_true] at hnat; exact hnat.1.1
  obtain ⟨f1, f2⟩ := ConLeche.Verify.byteOpEquations_frag hcN hg eq hq
  rw [← hag _ hU] at hx hl
  rw [← hag _ hL] at hl
  rw [← hag _ hN] at hi
  rw [← eval_congr_M hag ρ₀ (ConLeche.Verify.constsResolve_of_byteFragOk hcs hU hL hN f1),
    ← eval_congr_M hag ρ₀ (ConLeche.Verify.constsResolve_of_byteFragOk hcs hU hL hN f2)]
  exact hlaws eq hq φ x l i hx hl hi

/-- **`ByteOps` along an agreement at the same environment.** -/
theorem byteOpsS_agree {M M' : Name → List Nat → V} (h : ByteOps env M)
    (hag : AgreeOn env M M') : ByteOps env M' := by
  intro c hcN ci hf
  obtain ⟨hg, hst, hlaws⟩ := h c hcN ci hf
  exact ⟨hg, hst, byteOpsS_entry_move hag hcN (by rw [hf]; rfl) hg hlaws⟩

/-- **One operation's entry at a fresh cons** that is not it. -/
theorem byteOpsS_entry_cons {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : ByteOps env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    {c : Name} (hcN : c ∈ ConLeche.byteOpNames) (hne : c₀.name ≠ c) {ci : ConstantInfo}
    (hf₂ : (env.consC c₀).find? c = some ci) :
    (∀ n ∈ ConLeche.byteOpReads c, ((env.consC c₀).find? n).isSome = true) ∧
    ConLeche.Verify.byteOpPinnedOk (env.consC c₀) c = true ∧
    ∀ eq ∈ ConLeche.byteOpEquations 0 c, ∀ (φ : Name → Nat) (x l i : V),
      x ∈ˢ M' ConLeche.uint8Name [] →
      l ∈ˢ SetTheory.app (M' ConLeche.listName [0]) (M' ConLeche.uint8Name []) →
      i ∈ˢ M' ConLeche.natName [] →
      eval M' φ (byteVars x l i) ρ₀ eq.1 = eval M' φ (byteVars x l i) ρ₀ eq.2 := by
  rw [find?_consC_ne hne] at hf₂
  obtain ⟨hg, hst, hlaws⟩ := h c hcN ci hf₂
  refine ⟨fun n hn => by
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hg n hn)
      rw [ConLeche.Env.find?_cons_of_fresh hfresh hci]; rfl,
    by rw [ConLeche.Verify.byteOpPinnedOk_congr (E := env) (E' := env.consC c₀)
      (by rw [find?_consC_ne hne])]; exact hst,
    byteOpsS_entry_move hag hcN (by rw [hf₂]; rfl) hg hlaws⟩

/-- **`ByteOps` at a fresh cons that is no byte array operation.** -/
theorem byteOpsS_cons_fresh {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : ByteOps env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    (hnothead : c₀.name ∉ ConLeche.byteOpNames) :
    ByteOps (env.consC c₀) M' := by
  intro c hcN ci hf₂
  exact byteOpsS_entry_cons h hfresh hag hcN (by rintro rfl; exact hnothead hcN) hf₂

/-! ## The establishment at the operation's own install -/

/-- **`ByteOps` at the operation's own install**: each recorded run on a substituted
recurrence (`EqsRun` at depth `3`) becomes an equation of values at the prefix model through
the claim, and the crossing restates it at the grown model `M'`, in which the operation is its
value (`hval`). -/
theorem byteOpsS_install {M M' : Name → List Nat → V}
    {c : Name} {lps : List Name} {type' value' : Expr} {hint : ReducibilityHint}
    (hde : ∀ φ, DefEqClaimV env M φ)
    (hprev : ByteOps env M) (hnh : NatHeads env M)
    (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci)
    (hcmem : c ∈ ConLeche.byteOpNames) (hfresh : env.find? c = none)
    (hg2 : ConLeche.byteOpGuard (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c = true)
    (hself : ConLeche.byteOpStoredOk (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c
      = true)
    (hruns : ConLeche.Semantics.EqsRun env 3
      ((ConLeche.byteOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c value' eq.1, Expr.substConst0 c value' eq.2)))
    (hvf' : value'.hasFvar = false) (hbv' : value'.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted M φ σ₀ ρ₀ value')
    (hvmem : ∀ φ, eval M φ σ₀ ρ₀ value' ∈ˢ eval M φ σ₀ ρ₀ type')
    (hag : AgreeOn env M M') (hval : ∀ φ, M' c [] = eval M φ σ₀ ρ₀ value') :
    ByteOps (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) M' := by
  intro cq hcqN ci' hf₂
  by_cases hne : cq = c
  case neg =>
    exact byteOpsS_entry_cons (c₀ := .defnInfo ⟨c, lps, type'⟩ value' hint) hprev hfresh hag
      hcqN (fun h => hne h.symm) hf₂
  subst cq
  refine ⟨ConLeche.Verify.byteOpReads_of_guard hg2, ConLeche.Verify.byteOpPinnedOk_of_storedOk hself,
    fun eq hq φ x l i hx hl hi => ?_⟩
  obtain ⟨e1, e2⟩ := eq
  -- the guard, read in the prefix: it reads only the support names, none of them `c`
  have hg : ConLeche.byteOpGuard env c = true :=
    ConLeche.Verify.byteOpGuard_mono (fun n hn ci hf => by
      have hnc : n ≠ c := fun h => ConLeche.Verify.not_mem_byteGuardNames hcmem (h ▸ hn)
      rwa [find?_consC_ne (fun h => hnc h.symm)] at hf) hg2
  have hr := ConLeche.Verify.byteOpReads_of_guard hg
  obtain ⟨hnat, -, -, hUs, hLs, -, -, -⟩ := ConLeche.Verify.byteOpReads_stored hr
  have hNs : (env.find? ConLeche.natName).isSome = true := by
    simp only [ConLeche.natLitStored, Bool.and_eq_true] at hnat; exact hnat.1.1
  obtain ⟨f1, f2⟩ := ConLeche.Verify.byteOpEquations_frag hcmem hr (e1, e2) hq
  have hrun := hruns _ (List.mem_map.mpr ⟨(e1, e2), hq, rfl⟩)
  have S : ByteSupp M := byteSupp_of hnh hct (ConLeche.byteOpGuard_inv hg).1
  rw [← hag _ hUs] at hx hl
  rw [← hag _ hLs] at hl
  rw [← hag _ hNs] at hi
  have hv : M' c [] = eval M φ (byteVars x l i) ρ₀ value' := by
    rw [hval φ, eval_fvar_irrel hvf' σ₀ (byteVars x l i)]
  simp only at f1 f2 hrun ⊢
  rw [eval_substConst0_byteFrag hfresh hag hv f1, eval_substConst0_byteFrag hfresh hag hv f2]
  obtain ⟨hw1, hb1, hL1, hl1⟩ := ConLeche.Verify.byteFrag_subst_syntax hvf' hbv' f1
  obtain ⟨hw2, hb2, hL2, hl2⟩ := ConLeche.Verify.byteFrag_subst_syntax hvf' hbv' f2
  -- one recurrence, closed: both sides graded in the stored `Nat`
  have close : ByteVal M φ (M ConLeche.natName []) (Expr.substConst0 c value' e1) →
      ByteVal M φ (M ConLeche.natName []) (Expr.substConst0 c value' e2) →
      eval M φ (byteVars x l i) ρ₀ (Expr.substConst0 c value' e1) =
        eval M φ (byteVars x l i) ρ₀ (Expr.substConst0 c value' e2) := fun h1 h2 => by
    obtain ⟨g1, m1⟩ := h1 x l i hx hl hi
    obtain ⟨g2, m2⟩ := h2 x l i hx hl hi
    exact S.natTy.eq_of_ne_pt m1 m2 (hde φ hrun ⟨hw1, hb1, hL1⟩ ⟨hw2, hb2, hL2⟩
      (byteVars x l i) (fvarsOk_byteVars S hx hl hi hl1) (fvarsOk_byteVars S hx hl hi hl2) g1 g2)
  -- the installing operation's value, in its pinned type
  obtain ⟨cv, v, hint', hfc, -, htyS, htyG⟩ := ConLeche.Verify.byteOpStoredOk_inv hself
  rw [ConLeche.Env.find?_cons, ite_eq_left
    (show (ConstantInfo.defnInfo ⟨c, lps, type'⟩ value' hint).name = c from rfl)] at hfc
  obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.defnInfo.inj (Option.some.inj hfc)
  have hx' := byteVal_x M φ
  have hl' := byteVal_l M φ
  have hi' := byteVal_i M φ
  simp only [ConLeche.byteOpNames, List.mem_cons, List.not_mem_nil, or_false] at hcmem
  rcases hcmem with rfl | rfl
  · -- `ByteArray.size`
    have hty := htyS rfl
    simp only at hty
    have hhead : ByteVal M φ (piV (M ConLeche.byteArrayName []) fun _ => M ConLeche.natName [])
        value' := byteVal_closed hvf' (hvwd φ) (by simpa [hty] using hvmem φ)
    simp +decide only [ConLeche.byteOpEquations, ite_true, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact close
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList, ConLeche.byteListNil]
          using byteVal_app S.baTy hhead (S.val_ba φ (S.val_nil φ)))
        (by simpa +decide [byteVarTy, Expr.substConst0] using S.val_zero φ)
    · exact close
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList, ConLeche.byteListCons]
          using byteVal_app S.baTy hhead (S.val_ba φ (S.val_cons φ hx' hl')))
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList]
          using S.val_succ φ (byteVal_app S.baTy hhead (S.val_ba φ hl')))
  · -- `ByteArray.getAsNat!`
    have hty := htyG (by decide)
    simp only at hty
    have hhead : ByteVal M φ (piV (M ConLeche.byteArrayName []) fun _ =>
        piV (M ConLeche.natName []) fun _ => M ConLeche.natName []) value' :=
      byteVal_closed hvf' (hvwd φ) (by simpa [hty] using hvmem φ)
    have hUO := byteSuppOfNat_of hct ((ConLeche.byteOpGuard_inv hg).2 (by decide))
    have bin : ∀ {a j : Expr}, ByteVal M φ (M ConLeche.byteArrayName []) a →
        ByteVal M φ (M ConLeche.natName []) j →
        ByteVal M φ (M ConLeche.natName []) (.app (.app value' a) j) :=
      fun ha hj => byteVal_app S.natTy (byteVal_app S.baTy hhead ha) hj
    simp +decide only [ConLeche.byteOpEquations, ite_true, ite_false, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hq
    rcases hq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨k, -, rfl, rfl⟩
    · exact close
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList, ConLeche.byteListNil]
          using bin (S.val_ba φ (S.val_nil φ)) hi')
        (by simpa +decide [byteVarTy, Expr.substConst0] using S.val_zero φ)
    · exact close
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList, ConLeche.byteListCons]
          using bin (S.val_ba φ (S.val_cons φ hx' hl')) (S.val_succ φ hi'))
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList]
          using bin (S.val_ba φ hl') hi')
    · exact close
        (by simpa +decide [byteVarTy, Expr.substConst0, ConLeche.byteArrayOfList, ConLeche.byteListCons]
          using bin (S.val_ba φ (S.val_cons φ (S.val_byte φ hUO k) hl')) (S.val_zero φ))
        (by simpa +decide [byteVarTy, Expr.substConst0] using S.val_lit φ k)

/-! ## The closed forms on a literal's byte list -/

/-- The value of a byte array's constructor form over a byte list's value. -/
noncomputable abbrev baVal (M : Name → List Nat → V) (lv : V) : V :=
  SetTheory.app (M ConLeche.byteArrayMkName [])
    (SetTheory.app (SetTheory.app (M ConLeche.arrayMkName [0]) (M ConLeche.uint8Name [])) lv)

/-- A literal's byte list lies in `List UInt8`. -/
theorem byteListVal_mem {M : Name → List Nat → V} (S : ByteSupp M)
    (hUO : M ConLeche.uint8OfNatName [] ∈ˢ
      piV (M ConLeche.natName []) fun _ => M ConLeche.uint8Name []) :
    ∀ xs : List UInt8, byteListVal M xs ∈ˢ byteListN M
  | [] => app_mem_piV S.nil S.u
  | x :: xs => by
    rw [byteListVal_cons]
    have h1 := app_mem_piV S.cons S.u
    have h2 := app_mem_piV h1 (app_mem_piV hUO (natLit_facts S.zero S.succ S.natTy x.toNat).2)
    exact app_mem_piV h2 (byteListVal_mem S hUO xs)

/-- **`ByteArray.size` on a literal's byte list** is its length, from the stored operation's
recurrences. -/
theorem byteOpS_size {M : Name → List Nat → V} (hops : ByteOps env M) (hnh : NatHeads env M)
    (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci) {ci : ConstantInfo}
    (hf : env.find? ConLeche.byteArraySizeName = some ci)
    (hsup : ConLeche.byteLitSupported env = true) :
    ∀ xs : List UInt8, SetTheory.app (M ConLeche.byteArraySizeName [])
      (baVal M (byteListVal M xs)) = ConLeche.natLitVal M xs.length := by
  obtain ⟨-, -, hlaws⟩ := hops _ (by simp [ConLeche.byteOpNames]) ci hf
  have S := byteSupp_of hnh hct (ConLeche.byteArraySupported_of_lit hsup)
  have hUO := byteSuppOfNat_of hct hsup
  have hn0 := (natLit_facts S.zero S.succ S.natTy 0).2
  have hbyte : ∀ k, SetTheory.app (M ConLeche.uint8OfNatName []) (ConLeche.natLitVal M k) ∈ˢ
      u8N M := fun k => app_mem_piV hUO (natLit_facts S.zero S.succ S.natTy k).2
  simp +decide only [ConLeche.byteOpEquations, ite_true, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hlaws
  obtain ⟨h1, h2⟩ := hlaws
  intro xs
  induction xs with
  | nil =>
    have h := h1 (fun _ => 0) _ _ _ (hbyte 0) (byteListVal_mem S hUO []) hn0
    simpa [ConLeche.byteArrayOfList, ConLeche.byteListNil, Level.eval, byteListVal,
      ConLeche.natLitVal] using h
  | cons x xs ih =>
    have h := h2 (fun _ => 0) _ _ _ (hbyte x.toNat) (byteListVal_mem S hUO xs) hn0
    simp [ConLeche.byteArrayOfList, ConLeche.byteListCons, Level.eval] at h
    rw [byteListVal_cons, h, ih]
    rfl

/-- **`ByteArray.getAsNat!` on a literal's byte list** is its byte at the index, `0` past its
end, from the stored operation's recurrences. -/
theorem byteOpS_get {M : Name → List Nat → V} (hops : ByteOps env M) (hnh : NatHeads env M)
    (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci) {ci : ConstantInfo}
    (hf : env.find? ConLeche.byteArrayGetAsNatName = some ci)
    (hsup : ConLeche.byteLitSupported env = true) :
    ∀ (xs : List UInt8) (n : Nat), SetTheory.app (SetTheory.app
      (M ConLeche.byteArrayGetAsNatName []) (baVal M (byteListVal M xs)))
        (ConLeche.natLitVal M n) = ConLeche.natLitVal M (xs.getD n 0).toNat := by
  obtain ⟨-, -, hlaws⟩ := hops _ (by simp [ConLeche.byteOpNames]) ci hf
  have S := byteSupp_of hnh hct (ConLeche.byteArraySupported_of_lit hsup)
  have hUO := byteSuppOfNat_of hct hsup
  have hnat := fun k => (natLit_facts S.zero S.succ S.natTy k).2
  have hbyte : ∀ k, SetTheory.app (M ConLeche.uint8OfNatName []) (ConLeche.natLitVal M k) ∈ˢ
      u8N M := fun k => app_mem_piV hUO (hnat k)
  simp +decide only [ConLeche.byteOpEquations, ite_true, ite_false, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range, or_imp,
    forall_and, forall_eq, forall_exists_index, and_imp] at hlaws
  obtain ⟨⟨h1, h2⟩, h3⟩ := hlaws
  intro xs
  induction xs with
  | nil =>
    intro n
    have h := h1 (fun _ => 0) _ _ _ (hbyte 0) (byteListVal_mem S hUO []) (hnat n)
    simpa [ConLeche.byteArrayOfList, ConLeche.byteListNil, Level.eval, byteListVal,
      ConLeche.natLitVal] using h
  | cons x xs ih =>
    intro n
    cases n with
    | zero =>
      have h := h3 _ x.toNat x.toNat_lt rfl (fun _ => 0) _ _ _ (hbyte 0)
        (byteListVal_mem S hUO xs) (hnat 0)
      simp [ConLeche.byteArrayOfList, ConLeche.byteListCons, Level.eval] at h
      rw [byteListVal_cons]
      simpa [ConLeche.natLitVal] using h
    | succ n =>
      have h := h2 (fun _ => 0) _ _ _ (hbyte x.toNat) (byteListVal_mem S hUO xs) (hnat n)
      simp [ConLeche.byteArrayOfList, ConLeche.byteListCons, Level.eval] at h
      rw [byteListVal_cons, show ConLeche.natLitVal M (n + 1) =
        SetTheory.app (M ConLeche.natSuccName []) (ConLeche.natLitVal M n) from rfl, h, ih n]
      rfl

end ConLeche.Model
