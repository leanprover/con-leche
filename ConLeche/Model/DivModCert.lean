module

public import ConLeche.Model.NatEqs
import ConLeche.Model.DivMod
import ConLeche.Verify.DivModInv
import ConLeche.Verify.InferLeaves

public section

/-!
# The WF-recursive operations' clauses on values, established from the pin certificates
(task NOTERM, L4)

The value form of `Model/DivModCert.lean`.  A certificate's two runs (`CertRunFacts`:
`inferTypeCore` of the applied proof, `isDefEqCore` of its type with the statement, at
depth 4) become, through the inference and definitional-equality claims at the pre-insertion
environment (`InferClaimV`/`DefEqClaimV`, RECIPE §1.5, as hypotheses), "the statement's value
is inhabited" (`certValue`); the statement is an `Eq`-spine, whose value is a truth value by
`EqLaw`, so inhabited is equal (`dmStmt`).  The free variables are placed at one valuation
`dmVars x y p q`: the two `Nat` values, and the canonical proof in each hypothesis slot, which
is where a FIRED guard puts it (`dmClause1`/`dmClause2`).

The grading is a value walk (`dmNatFrag_graded`) over the statements' grammar, against the
heads' values `dmVal` (the operation's own value, every other head its model value); the
heads' memberships come from their pinned types' type laws (`ConstTy`), the operation's from
the harvest's facts about its value.  No reading, no `Sat`, no lift: the old frame's
`selfRead`/`leafClosed`/`stored`/`denotePLift`/`ctxOk_pinnedLift` have no counterpart.

The statements' grammar kit (`dmNatFrag`, `dmBinNames`, `dmNatFrag_syntax`, …) moved here from
`Model/DivModCert.lean`, which imports this file.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.Semantics (dmEvalV dmEvalV_app dmEvalV_const dmEvalV_fvar DivModClausesV
  dmLeavesOk dmLeavesOk_mem dmLeavesOk_substConst0 dmLeavesOk_leavesBounded dmApp_wscoped
  dmApplied1_frame dmApplied2_frame divModCertApplied_mem1 divModCertApplied_mem2
  fvarLeaves_substConst0 looseBVarsBounded_substConst0 natOpTyPinned_binaryE natOpCod_ble)
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal
  ReducibilityHint natOpGuard natLitSupported ρ₀ σ₀ eqName)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The statements' grammar (model-free) -/

/-- The `Nat`-valued statement fragment. -/
@[expose] def dmNatFrag (bins uns : List Name) : Expr → Bool
  | .app (.app (.const n us) a) b =>
      bins.contains n && us.isEmpty &&
        dmNatFrag bins uns a && dmNatFrag bins uns b
  | .app (.const n us) a =>
      uns.contains n && us.isEmpty && dmNatFrag bins uns a
  | .const n us => (n == ConLeche.natZeroName) && us.isEmpty
  | .fvar i ty =>
      ((i == 0) || (i == 1)) &&
        ty == Expr.const ConLeche.natName []
  | _ => false

/-- The binary heads the statements apply: the recurrence dependencies
minus the guard's `Nat.ble` and the unary `Nat.pred`. -/
@[expose] def dmBinNames (c : Name) : List Name :=
  (ConLeche.natOpDeps c).filter fun n =>
    n != ConLeche.natBleName && n != ConLeche.natPredName

/-- The unary heads: `Nat.succ`.  Every pin-certified operation is
binary (`Nat.log2` left the family with its fast path), so the
operation itself never appears here. -/
@[expose] def dmUnNames (_c : Name) : List Name := [ConLeche.natSuccName]

/-- A frame variable is well-scoped at any depth above its index. -/
theorem dmFvarWScoped {d i : Nat} {ty : Expr} (hi : i < d)
    (hty : Expr.WScoped i ty) : Expr.WScoped d (Expr.fvar i ty) := by
  simp only [Expr.WScoped]
  exact ⟨hi, hty⟩

theorem dmNatFrag_syntax {bins uns : List Name} :
    ∀ e : Expr, dmNatFrag bins uns e = true →
      dmLeavesOk e = true ∧ e.looseBVarsBounded 0 = true ∧
      ∀ d : Nat, 2 ≤ d → Expr.WScoped d e
  | .app (.app (.const n us) a) b, h => by
    simp only [dmNatFrag, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨-, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨hla, hba, hwa⟩ := dmNatFrag_syntax a ha
    obtain ⟨hlb, hbb, hwb⟩ := dmNatFrag_syntax b hb
    refine ⟨?_, ?_, fun d hd =>
      dmApp_wscoped (dmApp_wscoped
        (Expr.WScoped.of_not_hasFvar (e := .const n []) rfl)
        (hwa d hd)) (hwb d hd)⟩
    · simp only [dmLeavesOk, Expr.fvarLeaves, List.nil_append,
        List.all_append, Bool.and_eq_true]
      exact ⟨hla, hlb⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨⟨trivial, hba⟩, hbb⟩
  | .app (.const n us) a, h => by
    simp only [dmNatFrag, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨-, rfl⟩, ha⟩ := h
    obtain ⟨hla, hba, hwa⟩ := dmNatFrag_syntax a ha
    refine ⟨?_, ?_, fun d hd =>
      dmApp_wscoped (Expr.WScoped.of_not_hasFvar (e := .const n []) rfl)
        (hwa d hd)⟩
    · simp only [dmLeavesOk, Expr.fvarLeaves, List.nil_append]
      exact hla
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨trivial, hba⟩
  | .const n us, h => by
    simp only [dmNatFrag, Bool.and_eq_true, beq_iff_eq,
      List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [dmLeavesOk, Expr.fvarLeaves], rfl, fun _ _ =>
      Expr.WScoped.of_not_hasFvar
        (e := .const ConLeche.natZeroName []) rfl⟩
  | .fvar i ty, h => by
    simp only [dmNatFrag, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    obtain ⟨hi, rfl⟩ := h
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [dmLeavesOk, Expr.fvarLeaves], rfl,
        fun d hd => dmFvarWScoped (by omega)
          (Expr.WScoped.of_not_hasFvar
            (e := .const ConLeche.natName []) rfl)⟩
    · exact ⟨by simp [dmLeavesOk, Expr.fvarLeaves], rfl,
        fun d hd => dmFvarWScoped (by omega)
          (Expr.WScoped.of_not_hasFvar
            (e := .const ConLeche.natName []) rfl)⟩
  | .bvar _, h | .sort _, h | .lam _ _, h | .letE _ _ _, h
  | .forallE _ _, h | .lit _, h | .proj _ _ _, h => by
    simp [dmNatFrag] at h

/-- Scoping survives the operation substitution (the `WScoped` twin of
`wscopedB_substConst0`; `substConst0` rewrites `const` nodes and
recurses only through applications and projections). -/
theorem wscoped_substConst0 {c : Name} {v : Expr}
    (hv : v.hasFvar = false) :
    ∀ (e : Expr) {d : Nat}, Expr.WScoped d e →
      Expr.WScoped d (Expr.substConst0 c v e)
  | .const n us, d, _ => by
    simp only [Expr.substConst0]
    split
    · exact Expr.WScoped.of_not_hasFvar hv
    · exact Expr.WScoped.of_not_hasFvar (e := .const n us) rfl
  | .app f a, d, hw => by
    simp only [Expr.WScoped] at hw
    exact dmApp_wscoped (wscoped_substConst0 hv f hw.1)
      (wscoped_substConst0 hv a hw.2)
  | .proj _ _ e, d, hw => by
    simp only [Expr.WScoped] at hw
    show Expr.WScoped d (.proj _ _ (Expr.substConst0 c v e))
    rw [Expr.WScoped]
    exact wscoped_substConst0 hv e hw
  | .bvar _, _, hw | .fvar _ _, _, hw | .sort _, _, hw
  | .lit _, _, hw | .lam _ _, _, hw | .forallE _ _, _, hw
  | .letE _ _ _, _, hw => hw


/-! ## The heads' values -/

/-- **The heads' values**: the operation `c` is its stored value `v`, every other head its
model value (level-free). -/
@[expose] noncomputable def dmVal (M : Name → List Nat → V) (φ : Name → Nat) (c : Name)
    (v : Expr) (n : Name) : V :=
  if n = c then eval M φ σ₀ ρ₀ v else M n []

theorem substConst0_const_of_ne_nil {c n : Name} {v : Expr} {us : List Level} (h : us ≠ []) :
    Expr.substConst0 c v (.const n us) = .const n us := by
  rw [Expr.substConst0, ite_eq_right (fun hh => h hh.2)]

theorem eval_substConst0_const {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {c : Name} {v : Expr} (hvf : v.hasFvar = false) (hvb : v.looseBVarsBounded 0 = true)
    (n : Name) (ρ : Nat → V) :
    eval M φ σ ρ (Expr.substConst0 c v (.const n [])) = dmVal M φ c v n := by
  unfold dmVal
  by_cases hn : n = c
  · subst hn
    rw [show Expr.substConst0 n v (.const n []) = v from by
        rw [Expr.substConst0, ite_eq_left ⟨rfl, rfl⟩], ite_eq_left rfl,
      eval_fvar_irrel hvf σ σ₀, eval_closed hvb ρ ρ₀]
  · rw [show Expr.substConst0 c v (.const n []) = .const n [] from by
        rw [Expr.substConst0, ite_eq_right (fun h => hn h.1)], ite_eq_right hn]
    rfl

theorem WD_substConst0_const {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {c : Name} {v : Expr} (hvf : v.hasFvar = false) (hvb : v.looseBVarsBounded 0 = true)
    (hwd : WellDenoted M φ σ₀ ρ₀ v) (n : Name) (ρ : Nat → V) :
    WellDenoted M φ σ ρ (Expr.substConst0 c v (.const n [])) := by
  by_cases hn : n = c
  · subst hn
    rw [show Expr.substConst0 n v (.const n []) = v from by
        rw [Expr.substConst0, ite_eq_left ⟨rfl, rfl⟩],
      WD_fvar_irrel hvf σ σ₀, WD_closed hvb ρ ρ₀]
    exact hwd
  · rw [show Expr.substConst0 c v (.const n []) = .const n [] from by
        rw [Expr.substConst0, ite_eq_right (fun h => hn h.1)]]
    simp

/-! ## The certificate frame -/

/-- **The div/mod certificate frame on values**: everything the clause blocks are read
against, at one level valuation — the operation's value closed and graded, the frame's `Nat`
and `Bool` universes, the pinned `Eq` at `Sort 1` an equation, and the heads' values functions
on `Nat`. -/
structure DmFrame (M : Name → List Nat → V) (φ : Name → Nat) (c : Name) (v : Expr) :
    Prop where
  vNoFvar : v.hasFvar = false
  vBounded : v.looseBVarsBounded 0 = true
  vWD : WellDenoted M φ σ₀ ρ₀ v
  natNe : ConLeche.natName ≠ c
  boolNe : ConLeche.boolName ≠ c
  natU : M ConLeche.natName [] ∈ˢ (univ 1 : V)
  boolU : M ConLeche.boolName [] ∈ˢ (univ 1 : V)
  eqLaw : ∀ A a b : V, A ∈ˢ (univ 1 : V) → a ∈ˢ A → b ∈ˢ A →
    appList (M eqName [1]) [A, a, b] = eqv a b ∧ SpineOk (M eqName [1]) [A, a, b]
  binHead : ∀ n ∈ dmBinNames c, dmVal M φ c v n ∈ˢ
    piV (M ConLeche.natName []) fun _ => piV (M ConLeche.natName []) fun _ =>
      M ConLeche.natName []
  succHead : dmVal M φ c v ConLeche.natSuccName ∈ˢ
    piV (M ConLeche.natName []) fun _ => M ConLeche.natName []
  bleHead : dmVal M φ c v ConLeche.natBleName ∈ˢ
    piV (M ConLeche.natName []) fun _ => piV (M ConLeche.natName []) fun _ =>
      M ConLeche.boolName []
  zeroMem : dmVal M φ c v ConLeche.natZeroName ∈ˢ M ConLeche.natName []
  boolCtorMem : ∀ bn : Name, bn = ConLeche.boolTrueName ∨ bn = ConLeche.boolFalseName →
    dmVal M φ c v bn ∈ˢ M ConLeche.boolName []

namespace DmFrame

variable {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {v : Expr}

theorem natTy (fr : DmFrame M φ c v) : IsTy (M ConLeche.natName []) :=
  IsTy_of_mem_univ fr.natU

theorem boolTy (fr : DmFrame M φ c v) : IsTy (M ConLeche.boolName []) :=
  IsTy_of_mem_univ fr.boolU

theorem evalConst (fr : DmFrame M φ c v) (n : Name) {σ : Nat → V} (ρ : Nat → V) :
    eval M φ σ ρ (Expr.substConst0 c v (.const n [])) = dmVal M φ c v n :=
  eval_substConst0_const fr.vNoFvar fr.vBounded n ρ

theorem wdConst (fr : DmFrame M φ c v) (n : Name) {σ : Nat → V} (ρ : Nat → V) :
    WellDenoted M φ σ ρ (Expr.substConst0 c v (.const n [])) :=
  WD_substConst0_const fr.vNoFvar fr.vBounded fr.vWD n ρ

/-- A head other than the operation is its model value. -/
theorem val_ne (_fr : DmFrame M φ c v) {n : Name} (h : n ≠ c) : dmVal M φ c v n = M n [] := by
  unfold dmVal; rw [ite_eq_right h]

/-- **The pinned `Eq` spine at `Sort 1`**: graded, and the equation's truth value. -/
theorem eqSpine (fr : DmFrame M φ c v) {σ : Nat → V} {A a b : Expr} {S : V}
    (hS : S ∈ˢ (univ 1 : V)) (hA : WellDenoted M φ σ ρ₀ A ∧ eval M φ σ ρ₀ A = S)
    (ha : WellDenoted M φ σ ρ₀ a ∧ eval M φ σ ρ₀ a ∈ˢ S)
    (hb : WellDenoted M φ σ ρ₀ b ∧ eval M φ σ ρ₀ b ∈ˢ S) :
    WellDenoted M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero]) A) a) b) ∧
      eval M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero]) A) a) b) =
        eqv (eval M φ σ ρ₀ a) (eval M φ σ ρ₀ b) := by
  obtain ⟨hlaw, hsp⟩ := fr.eqLaw S _ _ hS ha.2 hb.2
  have hhead : eval M φ σ ρ₀ (.const eqName [.succ .zero]) = M eqName [1] := rfl
  refine ⟨?_, ?_⟩
  · rw [show Expr.app (.app (.app (.const eqName [.succ .zero]) A) a) b
        = Expr.mkAppN (.const eqName [.succ .zero]) [A, a, b] from rfl, WD_mkAppN_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hA.1
      · exact ha.1
      · exact hb.1
    · rw [hhead]
      simpa [hA.2] using hsp
  · simp only [eval_app]
    rw [hhead, hA.2]
    exact hlaw

end DmFrame

/-! ## The statements' graded walk -/

/-- **The graded walk**: a statement fragment, with the operation's value substituted in, is
graded at every valuation placing the two variables in `Nat`, its value is in `Nat`, and that
value is the `dmEvalV` chain `DivModClausesV` is written in. -/
theorem dmNatFrag_graded {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {v : Expr}
    (fr : DmFrame M φ c v) {σ : Nat → V} (hx : σ 0 ∈ˢ M ConLeche.natName [])
    (hy : σ 1 ∈ˢ M ConLeche.natName []) :
    ∀ e : Expr, dmNatFrag (dmBinNames c) (dmUnNames c) e = true →
      WellDenoted M φ σ ρ₀ (Expr.substConst0 c v e) ∧
        eval M φ σ ρ₀ (Expr.substConst0 c v e) ∈ˢ M ConLeche.natName [] ∧
        eval M φ σ ρ₀ (Expr.substConst0 c v e) = dmEvalV V (dmVal M φ c v) (σ 0) (σ 1) e
  | .app (.app (.const n us) a) b, h => by
    simp only [dmNatFrag, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hn, rfl⟩, ha⟩, hb⟩ := h
    have hnm : n ∈ dmBinNames c := List.contains_iff_mem.mp hn
    obtain ⟨hoka, hma, hea⟩ := dmNatFrag_graded fr hx hy a ha
    obtain ⟨hokb, hmb, heb⟩ := dmNatFrag_graded fr hx hy b hb
    have hf := fr.binHead n hnm
    have hinner := app_mem_piV hf hma
    rw [show Expr.substConst0 c v (.app (.app (.const n []) a) b) = .app (.app
        (Expr.substConst0 c v (.const n [])) (Expr.substConst0 c v a))
        (Expr.substConst0 c v b) from rfl]
    simp only [eval_app, fr.evalConst n]
    refine ⟨?_, app_mem_piV hinner hmb, by rw [hea, heb]; rfl⟩
    rw [WD_app, WD_app]
    refine ⟨⟨fr.wdConst n ρ₀, hoka, ?_⟩, hokb, ?_⟩
    · rw [fr.evalConst n]; exact appliesTo_of_mem_piV hf fr.natTy hma
    · simp only [eval_app, fr.evalConst n]; exact appliesTo_of_mem_piV hinner fr.natTy hmb
  | .app (.const n us) a, h => by
    simp only [dmNatFrag, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hn, rfl⟩, ha⟩ := h
    have hnm : n = ConLeche.natSuccName := by simpa [dmUnNames] using hn
    subst hnm
    obtain ⟨hoka, hma, hea⟩ := dmNatFrag_graded fr hx hy a ha
    have hf := fr.succHead
    rw [show Expr.substConst0 c v (.app (.const ConLeche.natSuccName []) a) = .app
        (Expr.substConst0 c v (.const ConLeche.natSuccName [])) (Expr.substConst0 c v a)
        from rfl]
    simp only [eval_app, fr.evalConst ConLeche.natSuccName]
    refine ⟨?_, app_mem_piV hf hma, by rw [hea]; rfl⟩
    rw [WD_app]
    refine ⟨fr.wdConst _ ρ₀, hoka, ?_⟩
    rw [fr.evalConst]; exact appliesTo_of_mem_piV hf fr.natTy hma
  | .const n us, h => by
    simp only [dmNatFrag, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fr.wdConst _ ρ₀, ?_, by rw [fr.evalConst]; rfl⟩
    rw [fr.evalConst]; exact fr.zeroMem
  | .fvar i ty, h => by
    simp only [dmNatFrag, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hi, rfl⟩ := h
    rcases hi with rfl | rfl
    · exact ⟨by simp [Expr.substConst0], by simpa [Expr.substConst0] using hx,
        by simp [Expr.substConst0]⟩
    · exact ⟨by simp [Expr.substConst0], by simpa [Expr.substConst0] using hy,
        by simp [Expr.substConst0]⟩
  | .bvar _, h | .sort _, h | .lam _ _, h | .letE _ _ _, h
  | .forallE _ _, h | .lit _, h | .proj _ _ _, h => by
    simp [dmNatFrag] at h

/-- **The guard spine** `Eq Bool (Nat.ble t1 t2) bn`, substituted: graded, and the truth value
of the guard's equation. -/
theorem dmGuard {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {v : Expr}
    (fr : DmFrame M φ c v) {σ : Nat → V} (hx : σ 0 ∈ˢ M ConLeche.natName [])
    (hy : σ 1 ∈ˢ M ConLeche.natName []) {t1 t2 : Expr} {bn : Name}
    (hbn : bn = ConLeche.boolTrueName ∨ bn = ConLeche.boolFalseName)
    (ht1 : dmNatFrag (dmBinNames c) (dmUnNames c) t1 = true)
    (ht2 : dmNatFrag (dmBinNames c) (dmUnNames c) t2 = true) :
    WellDenoted M φ σ ρ₀ (Expr.substConst0 c v
        (.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
          (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn []))) ∧
      eval M φ σ ρ₀ (Expr.substConst0 c v
        (.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
          (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn []))) =
        eqv (SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
            (dmEvalV V (dmVal M φ c v) (σ 0) (σ 1) t1))
            (dmEvalV V (dmVal M φ c v) (σ 0) (σ 1) t2))
          (dmVal M φ c v bn) := by
  obtain ⟨hok1, hm1, he1⟩ := dmNatFrag_graded fr hx hy t1 ht1
  obtain ⟨hok2, hm2, he2⟩ := dmNatFrag_graded fr hx hy t2 ht2
  have hf := fr.bleHead
  have hinner := app_mem_piV hf hm1
  show WellDenoted M φ σ ρ₀ (.app (.app (.app (Expr.substConst0 c v
      (.const eqName [.succ .zero])) (Expr.substConst0 c v (.const ConLeche.boolName [])))
      (.app (.app (Expr.substConst0 c v (.const ConLeche.natBleName []))
        (Expr.substConst0 c v t1)) (Expr.substConst0 c v t2)))
      (Expr.substConst0 c v (.const bn []))) ∧ eval M φ σ ρ₀ (.app (.app (.app
      (Expr.substConst0 c v (.const eqName [.succ .zero]))
      (Expr.substConst0 c v (.const ConLeche.boolName [])))
      (.app (.app (Expr.substConst0 c v (.const ConLeche.natBleName []))
        (Expr.substConst0 c v t1)) (Expr.substConst0 c v t2)))
      (Expr.substConst0 c v (.const bn []))) = _
  rw [substConst0_const_of_ne_nil (by simp)]
  have hble : WellDenoted M φ σ ρ₀ (.app (.app (Expr.substConst0 c v
        (.const ConLeche.natBleName [])) (Expr.substConst0 c v t1)) (Expr.substConst0 c v t2)) ∧
      eval M φ σ ρ₀ (.app (.app (Expr.substConst0 c v (.const ConLeche.natBleName []))
        (Expr.substConst0 c v t1)) (Expr.substConst0 c v t2)) ∈ˢ M ConLeche.boolName [] := by
    simp only [eval_app, fr.evalConst ConLeche.natBleName]
    refine ⟨?_, app_mem_piV hinner hm2⟩
    rw [WD_app, WD_app]
    refine ⟨⟨fr.wdConst _ ρ₀, hok1, ?_⟩, hok2, ?_⟩
    · rw [fr.evalConst]; exact appliesTo_of_mem_piV hf fr.natTy hm1
    · simp only [eval_app, fr.evalConst ConLeche.natBleName]
      exact appliesTo_of_mem_piV hinner fr.natTy hm2
  obtain ⟨hwd, hev⟩ := fr.eqSpine fr.boolU
    ⟨fr.wdConst _ ρ₀, by rw [fr.evalConst, fr.val_ne fr.boolNe]⟩ hble
    ⟨fr.wdConst _ ρ₀, by rw [fr.evalConst]; exact fr.boolCtorMem bn hbn⟩
  refine ⟨hwd, ?_⟩
  rw [hev]
  simp only [eval_app, fr.evalConst, he1, he2]

/-! ## One certificate, converted -/

/-- **One certificate, extracted on values**: the applied proof's inferred type holds its value
(the inference claim), and is the statement's value (the definitional-equality claim between
two types), so the statement's value is inhabited. -/
theorem certValue {M : Name → List Nat → V} {φ : Name → Nat} (hwf : EnvWF env)
    (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {c : Name} {annVal : Expr} {st : List Expr × Expr} {proof : Expr}
    (hfacts : ConLeche.CertRunFacts .verified env c annVal st proof) {σ : Nat → V}
    (hFA : Frame 4 (ConLeche.divModCertApplied (Expr.substConstAll c annVal proof)
      (st.1.map (Expr.substConst0 c annVal))))
    (hσA : FvarsOk M φ σ (ConLeche.divModCertApplied (Expr.substConstAll c annVal proof)
      (st.1.map (Expr.substConst0 c annVal))))
    (hFE : Frame 4 (Expr.substConst0 c annVal st.2))
    (hσE : FvarsOk M φ σ (Expr.substConst0 c annVal st.2))
    (hE : WellDenotedTy M φ σ ρ₀ (Expr.substConst0 c annVal st.2)) :
    ∃ w : V, w ∈ˢ eval M φ σ ρ₀ (Expr.substConst0 c annVal st.2) := by
  obtain ⟨-, tp, hinfr, hder⟩ := hfacts
  obtain ⟨-, hT, hmem⟩ := hinf hinfr hFA σ hσA
  have hsub := ConLeche.inferTypeCore_fvarLeaves hwf hinfr hFA.1
  have hFT : Frame 4 tp :=
    ⟨ConLeche.inferTypeCore_WScoped hwf hinfr hFA.1,
      ConLeche.inferTypeCore_looseBVars hwf hinfr hFA.1 hFA.2.1 hFA.2.2,
      fun l hl => hFA.2.2 l (hsub l hl)⟩
  have heq := hde hder hFT hFE σ (hσA.of_subset hsub) hσE hT.1 hE.1 hT.2.ne_pt hE.2.ne_pt
  exact ⟨_, heq ▸ hmem⟩

/-! ## The statement's equation, at a placed valuation -/

/-- The valuation of the certificate's four variables: the two `Nat` values, then the two
hypothesis slots. -/
@[expose] noncomputable def dmVars (x y p q : V) : Nat → V :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then p else q

omit [SetTheory V] in
@[simp] theorem dmVars_zero (x y p q : V) : dmVars x y p q 0 = x := rfl
omit [SetTheory V] in
@[simp] theorem dmVars_one (x y p q : V) : dmVars x y p q 1 = y := rfl
omit [SetTheory V] in
@[simp] theorem dmVars_two (x y p q : V) : dmVars x y p q 2 = p := rfl
omit [SetTheory V] in
@[simp] theorem dmVars_three (x y p q : V) : dmVars x y p q 3 = q := rfl

/-- A `Nat`-annotated variable leaf, placed. -/
theorem dmNatLeafOk {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (hN : IsTy (M ConLeche.natName [])) (hx : σ 0 ∈ˢ M ConLeche.natName [])
    (hy : σ 1 ∈ˢ M ConLeche.natName []) {l : Nat × Expr}
    (hl : l = (0, Expr.const ConLeche.natName []) ∨ l = (1, Expr.const ConLeche.natName [])) :
    σ l.1 ∈ˢ eval M φ σ ρ₀ l.2 ∧ WellDenotedTy M φ σ ρ₀ l.2 := by
  rcases hl with rfl | rfl
  · exact ⟨hx, by simp, hN⟩
  · exact ⟨hy, by simp, hN⟩

/-- A `dmLeavesOk` term, substituted, is placed. -/
theorem dmFvarsOk_leaves {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {c : Name} {v : Expr} (hvf : v.hasFvar = false)
    (hN : IsTy (M ConLeche.natName [])) (hx : σ 0 ∈ˢ M ConLeche.natName [])
    (hy : σ 1 ∈ˢ M ConLeche.natName []) {e : Expr} (he : dmLeavesOk e = true) :
    FvarsOk M φ σ (Expr.substConst0 c v e) := by
  intro l hl
  rw [fvarLeaves_substConst0 hvf e] at hl
  exact dmNatLeafOk hN hx hy (dmLeavesOk_mem he hl)

/-- The guard spine's syntax: leaves, scope, bound variables. -/
theorem dmGuard_syntax {c : Name} {v : Expr} (hvf : v.hasFvar = false)
    (hvb : v.looseBVarsBounded 0 = true) {t1 t2 : Expr} {bn : Name}
    (ht1 : dmNatFrag (dmBinNames c) (dmUnNames c) t1 = true)
    (ht2 : dmNatFrag (dmBinNames c) (dmUnNames c) t2 = true) :
    dmLeavesOk (.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
      (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn [])) = true ∧
    Expr.WScoped 2 (Expr.substConst0 c v
      (.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
        (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn []))) ∧
    (Expr.substConst0 c v
      (.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
        (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn []))).looseBVarsBounded
          0 = true := by
  obtain ⟨hl1, hb1, hw1⟩ := dmNatFrag_syntax t1 ht1
  obtain ⟨hl2, hb2, hw2⟩ := dmNatFrag_syntax t2 ht2
  refine ⟨?_, ?_, ?_⟩
  · simp only [dmLeavesOk, Expr.fvarLeaves, List.nil_append, List.append_nil,
      List.all_append, Bool.and_eq_true]
    exact ⟨hl1, hl2⟩
  · exact wscoped_substConst0 hvf _
      (dmApp_wscoped (dmApp_wscoped (dmApp_wscoped
        (Expr.WScoped.of_not_hasFvar (e := .const eqName [.succ .zero]) rfl)
        (Expr.WScoped.of_not_hasFvar (e := .const ConLeche.boolName []) rfl))
        (dmApp_wscoped (dmApp_wscoped
          (Expr.WScoped.of_not_hasFvar (e := .const ConLeche.natBleName []) rfl)
          (hw1 2 (by omega))) (hw2 2 (by omega))))
        (Expr.WScoped.of_not_hasFvar (e := .const bn []) rfl))
  · exact looseBVarsBounded_substConst0 hvb _
      (by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
          exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, hb1⟩, hb2⟩⟩, trivial⟩)

/-- **The certificate's equation, at a placed valuation**: the statement `Eq Nat lhs rhs` is
inhabited (`certValue`), and its value is the equation's truth value, so the two sides'
values are equal. -/
theorem dmStmt {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {v : Expr}
    (fr : DmFrame M φ c v) (hwf : EnvWF env)
    (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {hyps : List Expr} {lhs rhs proof : Expr}
    (hfacts : ConLeche.CertRunFacts .verified env c v
      (hyps, .app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.natName [])) lhs) rhs) proof)
    (hlhs : dmNatFrag (dmBinNames c) (dmUnNames c) lhs = true)
    (hrhs : dmNatFrag (dmBinNames c) (dmUnNames c) rhs = true)
    {σ : Nat → V} (hx : σ 0 ∈ˢ M ConLeche.natName []) (hy : σ 1 ∈ˢ M ConLeche.natName [])
    (hFA : Frame 4 (ConLeche.divModCertApplied (Expr.substConstAll c v proof)
      (hyps.map (Expr.substConst0 c v))))
    (hσA : FvarsOk M φ σ (ConLeche.divModCertApplied (Expr.substConstAll c v proof)
      (hyps.map (Expr.substConst0 c v)))) :
    dmEvalV V (dmVal M φ c v) (σ 0) (σ 1) lhs = dmEvalV V (dmVal M φ c v) (σ 0) (σ 1) rhs := by
  obtain ⟨hokl, hml, hel⟩ := dmNatFrag_graded fr hx hy lhs hlhs
  obtain ⟨hokr, hmr, her⟩ := dmNatFrag_graded fr hx hy rhs hrhs
  have hsE : Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.natName [])) lhs) rhs)
      = .app (.app (.app (.const eqName [.succ .zero])
        (Expr.substConst0 c v (.const ConLeche.natName [])))
        (Expr.substConst0 c v lhs)) (Expr.substConst0 c v rhs) := by
    show Expr.app (.app (.app (Expr.substConst0 c v (.const eqName [.succ .zero])) _) _) _ = _
    rw [substConst0_const_of_ne_nil (by simp)]
  obtain ⟨hwdE, hevE⟩ := fr.eqSpine (σ := σ) fr.natU
    ⟨fr.wdConst _ ρ₀, by rw [fr.evalConst, fr.val_ne fr.natNe]⟩ ⟨hokl, hml⟩ ⟨hokr, hmr⟩
  -- the statement's frame
  obtain ⟨hlL, hbL, hwL⟩ := dmNatFrag_syntax lhs hlhs
  obtain ⟨hlR, hbR, hwR⟩ := dmNatFrag_syntax rhs hrhs
  have hlE : dmLeavesOk (Expr.app (.app (.app (.const eqName [.succ .zero])
      (.const ConLeche.natName [])) lhs) rhs) = true := by
    simp only [dmLeavesOk, Expr.fvarLeaves, List.nil_append, List.all_append,
      Bool.and_eq_true]
    exact ⟨hlL, hlR⟩
  have hFE : Frame 4 (Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
      (.const ConLeche.natName [])) lhs) rhs)) :=
    ⟨wscoped_substConst0 fr.vNoFvar _
      (dmApp_wscoped (dmApp_wscoped (dmApp_wscoped
        (Expr.WScoped.of_not_hasFvar (e := .const eqName [.succ .zero]) rfl)
        (Expr.WScoped.of_not_hasFvar (e := .const ConLeche.natName []) rfl))
        (hwL 4 (by omega))) (hwR 4 (by omega))),
     looseBVarsBounded_substConst0 fr.vBounded _
      (by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
          exact ⟨⟨⟨trivial, trivial⟩, hbL⟩, hbR⟩),
     dmLeavesOk_leavesBounded (dmLeavesOk_substConst0 fr.vNoFvar hlE)⟩
  have hσE := dmFvarsOk_leaves (φ := φ) (c := c) fr.vNoFvar fr.natTy hx hy hlE
  have hET : WellDenotedTy M φ σ ρ₀ (Expr.substConst0 c v (.app (.app (.app
      (.const eqName [.succ .zero]) (.const ConLeche.natName [])) lhs) rhs)) := by
    rw [hsE]; exact ⟨hwdE, by rw [hevE]; exact IsTy_eqv _ _⟩
  obtain ⟨w, hw⟩ := certValue hwf hinf hde hfacts hFA hσA hFE hσE hET
  rw [hsE, hevE] at hw
  rw [← hel, ← her]
  exact eq_of_mem_eqv hw

/-! ## A guarded clause, discharged -/

/-- **A one-hypothesis guarded clause**: the guard fired, so the canonical proof inhabits the
hypothesis slot, and the statement's equation holds at the two values. -/
theorem dmClause1 {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {v : Expr}
    (fr : DmFrame M φ c v) (hwf : EnvWF env)
    (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {x y : V} (hx : x ∈ˢ M ConLeche.natName []) (hy : y ∈ˢ M ConLeche.natName [])
    {t1 t2 lhs rhs proof : Expr} {bn : Name}
    (hbn : bn = ConLeche.boolTrueName ∨ bn = ConLeche.boolFalseName)
    (hfacts : ConLeche.CertRunFacts .verified env c v
      ([Expr.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
          (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn [])],
       Expr.app (.app (.app (.const eqName [.succ .zero])
          (.const ConLeche.natName [])) lhs) rhs) proof)
    (ht1 : dmNatFrag (dmBinNames c) (dmUnNames c) t1 = true)
    (ht2 : dmNatFrag (dmBinNames c) (dmUnNames c) t2 = true)
    (hlhs : dmNatFrag (dmBinNames c) (dmUnNames c) lhs = true)
    (hrhs : dmNatFrag (dmBinNames c) (dmUnNames c) rhs = true)
    (hfired : SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
        (dmEvalV V (dmVal M φ c v) x y t1)) (dmEvalV V (dmVal M φ c v) x y t2)
      = dmVal M φ c v bn) :
    dmEvalV V (dmVal M φ c v) x y lhs = dmEvalV V (dmVal M φ c v) x y rhs := by
  have hg := hfacts.1
  simp only [ConLeche.divModCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨⟨⟨hpb, hpf⟩, -⟩, -⟩, -⟩, -⟩ := hg
  obtain ⟨hlH, hwH, hbH⟩ := dmGuard_syntax (bn := bn) fr.vNoFvar fr.vBounded ht1 ht2
  let σ : Nat → V := dmVars x y pt x
  have hx' : σ 0 ∈ˢ M ConLeche.natName [] := hx
  have hy' : σ 1 ∈ˢ M ConLeche.natName [] := hy
  obtain ⟨hwdG, hevG⟩ := dmGuard fr hx' hy' hbn ht1 ht2
  obtain ⟨hWA, hBA⟩ := dmApplied1_frame hpf hpb hwH
  have hFA : Frame 4 (ConLeche.divModCertApplied (Expr.substConstAll c v proof)
      [Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) t1) t2))
        (.const bn []))]) := by
    refine ⟨hWA, hBA, fun l hl => ?_⟩
    rcases divModCertApplied_mem1 hpf hl with rfl | rfl | rfl | hm
    · rfl
    · rfl
    · exact hbH
    · exact dmLeavesOk_leavesBounded (dmLeavesOk_substConst0 fr.vNoFvar hlH) l hm
  have hσA : FvarsOk M φ σ (ConLeche.divModCertApplied (Expr.substConstAll c v proof)
      [Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) t1) t2))
        (.const bn []))]) := by
    intro l hl
    rcases divModCertApplied_mem1 hpf hl with rfl | rfl | rfl | hm
    · exact dmNatLeafOk fr.natTy hx' hy' (Or.inl rfl)
    · exact dmNatLeafOk fr.natTy hx' hy' (Or.inr rfl)
    · refine ⟨?_, hwdG, by rw [hevG]; exact IsTy_eqv _ _⟩
      show (pt : V) ∈ˢ _
      rw [hevG]
      show (pt : V) ∈ˢ eqv (SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
          (dmEvalV V (dmVal M φ c v) x y t1)) (dmEvalV V (dmVal M φ c v) x y t2))
        (dmVal M φ c v bn)
      rw [hfired]
      exact pt_mem_eqv_self _
    · exact dmFvarsOk_leaves fr.vNoFvar fr.natTy hx' hy' hlH l hm
  exact dmStmt fr hwf hinf hde hfacts hlhs hrhs hx' hy' hFA hσA

/-- **A two-hypothesis guarded clause** (`Nat.div`/`Nat.mod`'s recursive certificate). -/
theorem dmClause2 {M : Name → List Nat → V} {φ : Name → Nat} {c : Name} {v : Expr}
    (fr : DmFrame M φ c v) (hwf : EnvWF env)
    (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {x y : V} (hx : x ∈ˢ M ConLeche.natName []) (hy : y ∈ˢ M ConLeche.natName [])
    {t1 t2 s1 s2 lhs rhs proof : Expr} {bn cn : Name}
    (hbn : bn = ConLeche.boolTrueName ∨ bn = ConLeche.boolFalseName)
    (hcn : cn = ConLeche.boolTrueName ∨ cn = ConLeche.boolFalseName)
    (hfacts : ConLeche.CertRunFacts .verified env c v
      ([Expr.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
          (.app (.app (.const ConLeche.natBleName []) t1) t2)) (.const bn []),
        Expr.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
          (.app (.app (.const ConLeche.natBleName []) s1) s2)) (.const cn [])],
       Expr.app (.app (.app (.const eqName [.succ .zero])
          (.const ConLeche.natName [])) lhs) rhs) proof)
    (ht1 : dmNatFrag (dmBinNames c) (dmUnNames c) t1 = true)
    (ht2 : dmNatFrag (dmBinNames c) (dmUnNames c) t2 = true)
    (hs1 : dmNatFrag (dmBinNames c) (dmUnNames c) s1 = true)
    (hs2 : dmNatFrag (dmBinNames c) (dmUnNames c) s2 = true)
    (hlhs : dmNatFrag (dmBinNames c) (dmUnNames c) lhs = true)
    (hrhs : dmNatFrag (dmBinNames c) (dmUnNames c) rhs = true)
    (hfired1 : SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
        (dmEvalV V (dmVal M φ c v) x y t1)) (dmEvalV V (dmVal M φ c v) x y t2)
      = dmVal M φ c v bn)
    (hfired2 : SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
        (dmEvalV V (dmVal M φ c v) x y s1)) (dmEvalV V (dmVal M φ c v) x y s2)
      = dmVal M φ c v cn) :
    dmEvalV V (dmVal M φ c v) x y lhs = dmEvalV V (dmVal M φ c v) x y rhs := by
  have hg := hfacts.1
  simp only [ConLeche.divModCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨⟨⟨hpb, hpf⟩, -⟩, -⟩, -⟩, -⟩ := hg
  obtain ⟨hlH, hwH, hbH⟩ := dmGuard_syntax (bn := bn) fr.vNoFvar fr.vBounded ht1 ht2
  obtain ⟨hlH2, hwH2, hbH2⟩ := dmGuard_syntax (bn := cn) fr.vNoFvar fr.vBounded hs1 hs2
  let σ : Nat → V := dmVars x y pt pt
  have hx' : σ 0 ∈ˢ M ConLeche.natName [] := hx
  have hy' : σ 1 ∈ˢ M ConLeche.natName [] := hy
  obtain ⟨hwdG, hevG⟩ := dmGuard fr hx' hy' hbn ht1 ht2
  obtain ⟨hwdG2, hevG2⟩ := dmGuard fr hx' hy' hcn hs1 hs2
  obtain ⟨hWA, hBA⟩ := dmApplied2_frame hpf hpb hwH (hwH2.mono (by omega))
  have hFA : Frame 4 (ConLeche.divModCertApplied (Expr.substConstAll c v proof)
      [Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) t1) t2))
        (.const bn [])),
       Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) s1) s2))
        (.const cn []))]) := by
    refine ⟨hWA, hBA, fun l hl => ?_⟩
    rcases divModCertApplied_mem2 hpf hl with rfl | rfl | rfl | hm | rfl | hm
    · rfl
    · rfl
    · exact hbH
    · exact dmLeavesOk_leavesBounded (dmLeavesOk_substConst0 fr.vNoFvar hlH) l hm
    · exact hbH2
    · exact dmLeavesOk_leavesBounded (dmLeavesOk_substConst0 fr.vNoFvar hlH2) l hm
  have hσA : FvarsOk M φ σ (ConLeche.divModCertApplied (Expr.substConstAll c v proof)
      [Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) t1) t2))
        (.const bn [])),
       Expr.substConst0 c v (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) s1) s2))
        (.const cn []))]) := by
    intro l hl
    rcases divModCertApplied_mem2 hpf hl with rfl | rfl | rfl | hm | rfl | hm
    · exact dmNatLeafOk fr.natTy hx' hy' (Or.inl rfl)
    · exact dmNatLeafOk fr.natTy hx' hy' (Or.inr rfl)
    · refine ⟨?_, hwdG, by rw [hevG]; exact IsTy_eqv _ _⟩
      show (pt : V) ∈ˢ _
      rw [hevG]
      show (pt : V) ∈ˢ eqv (SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
          (dmEvalV V (dmVal M φ c v) x y t1)) (dmEvalV V (dmVal M φ c v) x y t2))
        (dmVal M φ c v bn)
      rw [hfired1]
      exact pt_mem_eqv_self _
    · exact dmFvarsOk_leaves fr.vNoFvar fr.natTy hx' hy' hlH l hm
    · refine ⟨?_, hwdG2, by rw [hevG2]; exact IsTy_eqv _ _⟩
      show (pt : V) ∈ˢ _
      rw [hevG2]
      show (pt : V) ∈ˢ eqv (SetTheory.app (SetTheory.app (dmVal M φ c v ConLeche.natBleName)
          (dmEvalV V (dmVal M φ c v) x y s1)) (dmEvalV V (dmVal M φ c v) x y s2))
        (dmVal M φ c v cn)
      rw [hfired2]
      exact pt_mem_eqv_self _
    · exact dmFvarsOk_leaves fr.vNoFvar fr.natTy hx' hy' hlH2 l hm
  exact dmStmt fr hwf hinf hde hfacts hlhs hrhs hx' hy' hFA hσA

/-! ## The frame, assembled from the guards -/

/-- A stored level-free constant's value lies in its type's value. -/
theorem mem_of_constTy {M : Name → List Nat → V} {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) (hct : ConstTy M ci)
    (hl : ci.toConstantVal.levelParams = []) :
    M n [] ∈ˢ eval M (Level.assign [] []) σ₀ ρ₀ ci.toConstantVal.type := by
  have h := (hct [] (by rw [hl]; rfl)).2
  rwa [ConLeche.Env.find?_name hf, hl] at h

/-- **The div/mod certificate frame on values, assembled**: everything is read off
`divModEnvGuard` and the dependencies' pins at the extension, descended to the prefix and read
through the prefix's type laws, except the operation's own head, which is the harvest's
(`hvwd`, `hvmem`: its value graded and in its declared type). -/
theorem dmFrameS_of {M : Name → List Nat → V} {φ : Name → Nat} {c : Name}
    {lps : List Name} {type' value' : Expr} {hint : ReducibilityHint}
    (hmem : c ∈ ConLeche.natDivModNames)
    (hgenv : ConLeche.divModEnvGuard (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c
      = true)
    (hdeps : (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk
      (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint))) = true)
    (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci)
    (heqS : EqLaw env M) (hbp : BasisPinned env M)
    (hvf' : value'.hasFvar = false) (hbv' : value'.looseBVarsBounded 0 = true)
    (hvwd : WellDenoted M φ σ₀ ρ₀ value')
    (hvmem : eval M φ σ₀ ρ₀ value' ∈ˢ eval M φ σ₀ ρ₀ type') :
    DmFrame M φ c value' := by
  obtain ⟨hnog, -, hEq2, hbT2, hbF2⟩ := ConLeche.divModEnvGuard_inv hgenv
  obtain ⟨hs, -, hbool⟩ := ConLeche.natOpGuard_inv hnog
  have hdepAll := List.all_eq_true.mp hdeps
  obtain ⟨hnN0, hnZ0, hnS0, hnB0, hnT0, hnF0, hnE0, -, -, -, -⟩ :=
    ConLeche.natDivModNames_ne_env hmem
  have hdown : ∀ (n : Name) (ci : ConstantInfo), n ≠ c →
      (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)).find? n = some ci →
      env.find? n = some ci := by
    intro n ci hnn hf
    rwa [find?_consC_ne (fun hh => hnn hh.symm)] at hf
  obtain ⟨cvN, capsN, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN2, hfZ2, hfS2,
    hlpN, hlpZ, hlpS, htyN, htyZ, htyS⟩ := ConLeche.natLitSupported_inv hs
  have hfN := hdown _ _ hnN0.symm hfN2
  have hfZ := hdown _ _ hnZ0.symm hfZ2
  have hfS := hdown _ _ hnS0.symm hfS2
  have hbleDep : ConLeche.natBleName ∈ ConLeche.natOpDeps c := by
    simp only [ConLeche.natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h|h|h|h|h|h|h|h <;> (rw [h]; decide)
  have hbleNe : ConLeche.natBleName ≠ c := by
    simp only [ConLeche.natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h|h|h|h|h|h|h|h <;> (rw [h]; decide)
  have hstoredDep : ∀ n ∈ ConLeche.natOpDeps c, n ≠ c →
      ∃ cin, env.find? n = some cin ∧ cin.toConstantVal.levelParams = [] ∧
        ConLeche.natOpTyPinned (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) n
          cin.toConstantVal.type = true := by
    intro n hn hnc
    obtain ⟨cin, hfn2, hlpn, hpinn⟩ := ConLeche.natOpPinnedOk_inv (hdepAll n hn)
    exact ⟨cin, hdown _ _ hnc hfn2, hlpn, hpinn⟩
  obtain ⟨cib, hfble, hlpble, hpinb⟩ := hstoredDep _ hbleDep hbleNe
  obtain ⟨codb, htyb, hcodb⟩ := natOpTyPinned_binaryE (by decide) hpinb
  obtain ⟨rfl, ciB, hfB2, hlpB, htyB⟩ := natOpCod_ble hcodb
  have hfB := hdown _ _ hnB0.symm hfB2
  obtain ⟨⟨ciT, hfT2, hlpT⟩, ⟨ciF, hfF2, hlpF⟩⟩ :=
    hbool (Or.inr (Or.inr (by simpa using hmem)))
  obtain ⟨ciT', hfT2', htyT'⟩ := hbT2
  obtain ⟨ciF', hfF2', htyF'⟩ := hbF2
  have htyT : ciT.toConstantVal.type = .const ConLeche.boolName [] := by
    rw [← show ciT' = ciT from Option.some.inj (hfT2'.symm.trans hfT2)]; exact htyT'
  have htyF : ciF.toConstantVal.type = .const ConLeche.boolName [] := by
    rw [← show ciF' = ciF from Option.some.inj (hfF2'.symm.trans hfF2)]; exact htyF'
  have hfT := hdown _ _ hnT0.symm hfT2
  have hfF := hdown _ _ hnF0.symm hfF2
  -- the operation's own pinned type
  have hselfDep : c ∈ ConLeche.natOpDeps c := by
    simp only [ConLeche.natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h|h|h|h|h|h|h|h <;> (rw [h]; decide)
  obtain ⟨ciS2, hfS2', -, hpinS2⟩ := ConLeche.natOpPinnedOk_inv (hdepAll _ hselfDep)
  have htyS2 : ciS2.toConstantVal.type = type' := by
    rw [ConLeche.Env.find?_cons, ite_eq_left (show (ConstantInfo.defnInfo ⟨c, lps, type'⟩
      value' hint).name = c from rfl)] at hfS2'
    rw [← Option.some.inj hfS2']; rfl
  have hval_ne : ∀ {n : Name}, n ≠ c → dmVal M φ c value' n = M n [] := fun h => by
    unfold dmVal; rw [ite_eq_right h]
  -- a dependency other than `ble`/`pred`/`beq` has codomain `Nat`
  have hcodNat : ∀ {n : Name} {cod : Expr}, n ≠ ConLeche.natBeqName →
      n ≠ ConLeche.natBleName → ConLeche.natOpCod
        (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) n cod = true →
      cod = .const ConLeche.natName [] := by
    intro n cod h1 h2 hc
    unfold ConLeche.natOpCod at hc
    rw [ite_eq_right (show ¬((decide (n = ConLeche.natBeqName)
      || decide (n = ConLeche.natBleName)) = true) from by simp [h1, h2])] at hc
    simpa using hc
  obtain ⟨ciE, hfE, hlE⟩ := hbp.eqStored (by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hEq2
    rw [hdown _ _ hnE0.symm hci]; rfl)
  refine
    { vNoFvar := hvf'
      vBounded := hbv'
      vWD := hvwd
      natNe := hnN0.symm
      boolNe := hnB0.symm
      natU := by
        have h := mem_of_constTy hfN (hct _ _ hfN) hlpN
        rw [show (ConstantInfo.indInfo cvN capsN).toConstantVal = cvN from rfl, htyN] at h
        simpa [Level.eval] using h
      boolU := by simpa [htyB, Level.eval] using mem_of_constTy hfB (hct _ _ hfB) hlpB
      eqLaw := fun A a b hA ha hb => heqS ciE _ hfE hlE 1 A a b hA ha hb
      binHead := ?binHead
      succHead := by
        rw [hval_ne hnS0.symm]
        have h := mem_of_constTy hfS (hct _ _ hfS) hlpS
        rw [show (ConstantInfo.ctorInfo cv1 i1 j1 T1).toConstantVal = cv1 from rfl, htyS] at h
        simpa using h
      bleHead := by
        rw [hval_ne hbleNe]
        simpa [htyb] using mem_of_constTy hfble (hct _ _ hfble) hlpble
      zeroMem := by
        rw [hval_ne hnZ0.symm]
        have h := mem_of_constTy hfZ (hct _ _ hfZ) hlpZ
        rw [show (ConstantInfo.ctorInfo cv0 i0 j0 T0).toConstantVal = cv0 from rfl, htyZ] at h
        simpa using h
      boolCtorMem := ?boolCtorMem }
  case binHead =>
    intro n hn
    obtain ⟨hnd, hfilt⟩ := List.mem_filter.mp hn
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hfilt
    obtain ⟨hnble, hnpred⟩ := hfilt
    have hnbeqAll : ((ConLeche.natOpDeps c).all fun m => m != ConLeche.natBeqName) = true := by
      simp only [ConLeche.natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h|h|h|h|h|h|h|h <;> (rw [h]; decide)
    have hnbeq : n ≠ ConLeche.natBeqName := by
      have := List.all_eq_true.mp hnbeqAll n hnd
      simpa using this
    by_cases hnc : n = c
    · subst hnc
      obtain ⟨codT, htyT2, hcodT⟩ := natOpTyPinned_binaryE hnpred (htyS2 ▸ hpinS2)
      obtain rfl := hcodNat hnbeq hnble hcodT
      unfold dmVal
      rw [ite_eq_left rfl]
      rw [htyT2] at hvmem
      simpa using hvmem
    · obtain ⟨cin, hfn, hlpn, hpinn⟩ := hstoredDep n hnd hnc
      obtain ⟨codn, htyn, hcodn⟩ := natOpTyPinned_binaryE hnpred hpinn
      obtain rfl := hcodNat hnbeq hnble hcodn
      rw [hval_ne hnc]
      simpa [htyn] using mem_of_constTy hfn (hct _ _ hfn) hlpn
  case boolCtorMem =>
    intro bn hbn
    rcases hbn with rfl | rfl
    · rw [hval_ne hnT0.symm]
      simpa [htyT] using mem_of_constTy hfT (hct _ _ hfT) hlpT
    · rw [hval_ne hnF0.symm]
      simpa [htyF] using mem_of_constTy hfF (hct _ _ hfF) hlpF

/-! ## `DivMod` at the operation's own install -/

/-- **`DivMod` at the operation's own install** — the run-certificate conversion for the
WF-recursive family, on values: each certificate's runs, through the claims at the prefix,
give its clause at the heads' values `dmVal` (`dmClause1`/`dmClause2`), which are the grown
model's (`hag`, `hval`) on the names the clauses read.

The prefix supplies: its laws (`hprev`, `hops`, `heqS`, `hbp`), its type laws (`hct`), the
environment's well-formedness (`hwf`), and at every `φ` the two claims and the operation's
value graded and in its declared type (`hvwd`, `hvmem`). -/
theorem divModS_install {M M' : Name → List Nat → V}
    {c : Name} {lps : List Name} {type' value' : Expr} {hint : ReducibilityHint}
    (hwf : EnvWF env) (hinf : ∀ φ, InferClaimV env M φ) (hde : ∀ φ, DefEqClaimV env M φ)
    (hprev : DivMod env M) (hops : NatOps env M) (heqS : EqLaw env M)
    (hbp : BasisPinned env M) (hct : ∀ n ci, env.find? n = some ci → ConstTy M ci)
    (hcmem : c ∈ ConLeche.natDivModNames) (hfresh : env.find? c = none)
    (hgenv : ConLeche.divModEnvGuard (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) c
      = true)
    {ps : ConLeche.NatOpPinSet}
    (hcerts : ConLeche.checkDivModCerts (m := ConLeche.CheckM)
      (ConLeche.pureOps .verified) env c value'
      (ConLeche.divModCertStmts c) (ConLeche.divModCertProofs ps c) = .ok true)
    (hvf' : value'.hasFvar = false) (hbv' : value'.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted M φ σ₀ ρ₀ value')
    (hvmem : ∀ φ, eval M φ σ₀ ρ₀ value' ∈ˢ eval M φ σ₀ ρ₀ type')
    (hag : AgreeOn env M M') (hval : ∀ φ, M' c [] = eval M φ σ₀ ρ₀ value') :
    DivMod (env.consC (.defnInfo ⟨c, lps, type'⟩ value' hint)) M' := by
  intro cq hcqN ci' hf₂
  by_cases hne : cq = c
  case neg =>
    exact divModS_entry_cons (c₀ := .defnInfo ⟨c, lps, type'⟩ value' hint) hprev hfresh hag
      hcqN (fun h => hne h.symm) hf₂
  subst cq
  have hgi := ConLeche.divModEnvGuard_inv hgenv
  have hdeps := natOpDepsOkS_install hops hprev
    (ci := .defnInfo ⟨c, lps, type'⟩ value' hint) rfl hfresh (Or.inr hcmem) hgi.1 hgi.2.1
  refine ⟨hgi.1, hdeps, fun x y hx hy => ?_⟩
  let φ : Name → Nat := fun _ => 0
  have fr := dmFrameS_of (φ := φ) hcmem hgenv hdeps hct heqS hbp hvf' hbv' (hvwd φ) (hvmem φ)
  -- the names the clauses read: the operation, or stored in the prefix
  have hstored := dmValNames_stored hcmem hgi.1 (by
    rw [ConLeche.Env.find?_cons, ite_eq_left (show (ConstantInfo.defnInfo ⟨c, lps, type'⟩
      value' hint).name = c from rfl)]; rfl)
  have hmove : ∀ n ∈ dmValNames c, dmVal M φ c value' n = M' n [] := by
    intro n hn
    unfold dmVal
    by_cases hnc : n = c
    · subst hnc; rw [ite_eq_left rfl, hval φ]
    · rw [ite_eq_right hnc]
      have hs := hstored n hn
      rw [find?_consC_ne (fun h => hnc h.symm)] at hs
      rw [hag n hs]
  have hnat : M ConLeche.natName [] = M' ConLeche.natName [] := by
    have h := hmove ConLeche.natName (by simp [dmValNames])
    rwa [fr.val_ne fr.natNe] at h
  rw [← hnat] at hx hy
  refine (divModClausesV_congr hcmem hmove).mp ?_
  have hruns := ConLeche.checkDivModCerts_inv hcerts
  generalize ConLeche.divModCertProofs ps c = prs at hruns
  simp only [ConLeche.natDivModNames, List.mem_cons, List.not_mem_nil,
    or_false] at hcmem
  rcases hcmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals (
    simp only [ConLeche.divModCertStmts, reduceIte] at hruns
    simp +decide only [DivModClausesV, ite_false, ite_true])
  · -- `Nat.div`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
      cases r2 with | cons f3 r3 =>
    refine ⟨fun hg1 hg2 => ?_, fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause2 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) (Or.inl rfl) f1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg1)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg2)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f3 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.mod`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
      cases r2 with | cons f3 r3 =>
    refine ⟨fun hg1 hg2 => ?_, fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause2 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) (Or.inl rfl) f1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg1)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg2)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f3 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.gcd`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) f1 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.land`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) f1 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.lor`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) f1 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.xor`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) f1 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.shiftLeft`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) f1 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
  · -- `Nat.shiftRight`
    cases hruns with | cons f1 r1 => cases r1 with | cons f2 r2 =>
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inl rfl) f1 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h
    · have h := dmClause1 fr hwf (hinf φ) (hde φ) hx hy
        (Or.inr rfl) f2 (by decide) (by decide) (by decide)
        (by decide)
        (by simpa +decide only [dmEvalV_app, dmEvalV_const,
              dmEvalV_fvar, reduceIte] using hg)
      simpa +decide only [dmEvalV_app, dmEvalV_const, dmEvalV_fvar,
        reduceIte] using h

end ConLeche.Model
