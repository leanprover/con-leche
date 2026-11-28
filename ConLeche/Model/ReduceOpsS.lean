module

public import ConLeche.Model.BasisConsS
public import ConLeche.Semantics.DeclRun
import ConLeche.Verify.OfReducePin

public section

/-!
# The compiler-trust identity law on values (task NOTERM, L4; port of `Model/ReduceOps.lean`)

`checkReducePin` runs the identity certificate and the install records the run
(`ReducePinRun`):

> `isDefEqCore .verified false env 1 (.app value (reduceCertVar c)) (reduceCertVar c)
> = .ok true`

over the one free variable `reduceCertVar c = .fvar 0 (reduceElemTy c)`.  The definitional
equality claim at the pre-insertion environment (RECIPE §1.5's `DefEqClaim`, taken here as the
hypothesis `hdefeq` until L3's `Model/ClaimsS` lands: the claim's statement at `M := m.M`,
verbatim) turns it, at the valuation `fun _ => x` of a member `x` of the element type, into
`app (value's value) x = x`: both sides are members of the element type, a type, so the point
does not separate them (`IsTy.eq_of_ne_pt`).

**The leaf off its arity** (`reduceLeafS`).  `ReduceOpsS` is stated at every level values
`vals`, while the operation is level-free; at `vals ≠ []` the leaf is the identity on
`M elem vals`, so the law holds there by `app_lamV` whatever the element type's junk value is.
(Stating `ReduceOpsS` at `vals.length = cv.levelParams.length` would make this unnecessary.)
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀ reduceElemName reduceElemTy
  reduceCertVar reduceOpNames)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-- **A compiler-trust operation's leaf**: its value's value `a` at its arity (no level
values), the identity on the element type's value elsewhere. -/
@[expose] noncomputable def reduceLeafS (M : Name → List Nat → V) (c : Name) (a : V) :
    List Nat → V :=
  fun vals => if vals = [] then a else lamV (M (reduceElemName c) vals) fun x => x

theorem reduceLeafS_nil (M : Name → List Nat → V) (c : Name) (a : V) :
    reduceLeafS M c a [] = a := by simp [reduceLeafS]

/-- The element type expression is the element inductive's bare constant. -/
theorem reduceElemTy_eq_const (c : Name) :
    reduceElemTy c = .const (reduceElemName c) [] := by
  unfold reduceElemTy reduceElemName
  split <;> simp [ConLeche.natName, ConLeche.boolName]

/-- **The reduce operation's pinned type**: `E → E` for the element constant `E`. -/
theorem reduceOp_type_eq {c : Name} {type' : Expr} (hc : c ∈ reduceOpNames)
    (h : type' = (ConLeche.reduceOpCvA c).type) :
    type' = .forallE (reduceElemTy c) (reduceElemTy c) := by
  have hcases : c = ConLeche.reduceNatName ∨ c = ConLeche.reduceBoolName := by
    simpa [reduceOpNames] using hc
  rw [h]
  rcases hcases with rfl | rfl <;> rfl

/-- The certificate variable's one leaf. -/
theorem reduceCertVar_fvarLeaves (c : Name) :
    (reduceCertVar c).fvarLeaves = [(0, reduceElemTy c)] := by
  simp [reduceCertVar, reduceElemTy_eq_const c, Expr.fvarLeaves]

/-- **`ReduceOps` at a compiler-trust opaque's own install**, from the recorded identity
certificate; every other stored reduce operation keeps the prefix's law.

The hypotheses: `hdefeq` is the definitional-equality claim at the prefix (RECIPE §1.5) at the
level assignment `φ`; `hWDv`/`hmemv` are the value's grading and its membership in the stored
type (the harvest's facts, from the inference claim); the leaf's value is `a`, the value's
value at `φ`. -/
theorem reduceOpsS_install (m : EnvModelS V env) {cv : ConstantVal} {value' type' : Expr}
    (hfresh : env.find? cv.name = none)
    (hvf : value'.hasFvar = false) (hvb : value'.looseBVarsBounded 0 = true)
    (φ : Name → Nat)
    (hdefeq : ∀ {d : Nat} {a b : Expr},
      ConLeche.isDefEqCore .verified false env d a b = .ok true → Frame d a → Frame d b →
      ∀ σ : Nat → V, FvarsOk m.M φ σ a → FvarsOk m.M φ σ b →
        WellDenoted m.M φ σ ρ₀ a → WellDenoted m.M φ σ ρ₀ b →
        eval m.M φ σ ρ₀ a ≠ pt → eval m.M φ σ ρ₀ b ≠ pt →
        eval m.M φ σ ρ₀ a = eval m.M φ σ ρ₀ b)
    (hWDv : WellDenoted m.M φ σ₀ ρ₀ value')
    (hmemv : eval m.M φ σ₀ ρ₀ value' ∈ˢ eval m.M φ σ₀ ρ₀ type')
    (hred : reduceOpNames.contains cv.name = true →
      ConLeche.Semantics.ReducePinRun env
        (env.consC (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩)) cv.name value') :
    ReduceOpsS (env.consC (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩))
      (MWith m.M cv.name (reduceLeafS m.M cv.name (eval m.M φ σ₀ ρ₀ value'))) := by
  have hag := agreeOn_MWith (M := m.M)
    (reduceLeafS m.M cv.name (eval m.M φ σ₀ ρ₀ value')) hfresh
  intro c hcN cvR hf₂ hpin
  by_cases hne : (ConstantInfo.axiomInfo ⟨cv.name, cv.levelParams, type'⟩).name = c
  case neg =>
    rw [find?_consC_ne hne] at hf₂
    obtain ⟨hel, hid⟩ := m.laws.reduce_ops c hcN cvR hf₂ hpin
    have hsome : (env.find? c).isSome = true := by rw [hf₂]; rfl
    refine ⟨?_, fun vals x hx => ?_⟩
    · rw [ConLeche.Env.find?_cons_of_isSome hfresh hel]; exact hel
    · rw [← hag _ hsome, ← hag _ hel] at *
      exact hid vals x hx
  -- the installing operation
  have hcn : c = cv.name := hne.symm
  subst hcn
  simp only [ConLeche.Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal, ite_true]
    at hf₂
  obtain rfl : cvR = ⟨cv.name, cv.levelParams, type'⟩ :=
    (ConstantInfo.axiomInfo.inj (Option.some.inj hf₂)).symm
  simp only [ConstantVal.matchesPin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpin
  have hty := reduceOp_type_eq hcN hpin.2
  subst hty
  obtain ⟨-, helemOk, -, hrun⟩ := hred (List.contains_iff_mem.mpr hcN)
  obtain ⟨ciE, hfE, hlpE, htyE⟩ := ConLeche.Verify.reduceElem_sort helemOk
  have hsE : (env.find? (reduceElemName cv.name)).isSome = true := by rw [hfE]; rfl
  refine ⟨by rw [ConLeche.Env.find?_cons_of_isSome hfresh hsE]; exact hsE, ?_⟩
  intro vals x hx
  rw [← hag _ hsE] at hx
  simp only [MWith_self]
  by_cases hv : vals = []
  case neg =>
    simp only [reduceLeafS, hv, ite_false]
    exact app_lamV hx
  subst hv
  rw [reduceLeafS_nil]
  -- the element type is a type
  have hEmem : m.M (reduceElemName cv.name) [] ∈ˢ (univ 1 : V) := by
    have h := (m.const_ty _ _ hfE [] (by rw [hlpE]; rfl)).2
    rw [htyE] at h
    simpa [Level.eval] using h
  have hET : IsTy (m.M (reduceElemName cv.name) []) := IsTy_of_mem_univ hEmem
  have hEty := reduceElemTy_eq_const cv.name
  have hmemv' : eval m.M φ σ₀ ρ₀ value' ∈ˢ
      piV (m.M (reduceElemName cv.name) []) fun _ => m.M (reduceElemName cv.name) [] := by
    simpa [hEty] using hmemv
  -- the syntactic frames
  have hvLeaves : value'.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf
  have hcertLeaves := reduceCertVar_fvarLeaves cv.name
  have hwsCert : Expr.WScoped 1 (reduceCertVar cv.name) := by
    rw [reduceCertVar, hEty]; simp [Expr.WScoped]
  have hbCert : (reduceCertVar cv.name).looseBVarsBounded 0 = true := by rw [reduceCertVar]; rfl
  have hLCert : Expr.LeavesBounded (reduceCertVar cv.name) := by
    intro l hl
    rw [hcertLeaves] at hl
    obtain rfl : l = (0, reduceElemTy cv.name) := by simpa using hl
    rw [hEty]; rfl
  have hleavesApp : (Expr.app value' (reduceCertVar cv.name)).fvarLeaves = [(0, reduceElemTy cv.name)] := by
    rw [Expr.fvarLeaves, hvLeaves, List.nil_append, hcertLeaves]
  have hfApp : Frame 1 (Expr.app value' (reduceCertVar cv.name)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Expr.WScoped]; exact ⟨Expr.WScoped.of_not_hasFvar hvf, hwsCert⟩
    · rw [show Expr.looseBVarsBounded 0 (Expr.app value' (reduceCertVar cv.name))
          = (Expr.looseBVarsBounded 0 value' &&
              Expr.looseBVarsBounded 0 (reduceCertVar cv.name)) from rfl, hvb, hbCert]; rfl
    · intro l hl; rw [hleavesApp, ← hcertLeaves] at hl; exact hLCert l hl
  -- the valuation and its discipline
  let σ : Nat → V := fun _ => x
  have hσCert : FvarsOk m.M φ σ (reduceCertVar cv.name) := by
    intro l hl
    rw [hcertLeaves] at hl
    obtain rfl : l = (0, reduceElemTy cv.name) := by simpa using hl
    rw [hEty]
    exact ⟨hx, by simp, hET⟩
  have hσApp : FvarsOk m.M φ σ (Expr.app value' (reduceCertVar cv.name)) := by
    intro l hl; rw [hleavesApp, ← hcertLeaves] at hl; exact hσCert l hl
  have hvσ : eval m.M φ σ ρ₀ value' = eval m.M φ σ₀ ρ₀ value' := eval_fvar_irrel hvf σ σ₀ ρ₀
  have hcertV : eval m.M φ σ ρ₀ (reduceCertVar cv.name) = x := by rw [reduceCertVar]; rfl
  have hWDApp : WellDenoted m.M φ σ ρ₀ (Expr.app value' (reduceCertVar cv.name)) := by
    rw [WD_app, hvσ, hcertV]
    refine ⟨(WD_fvar_irrel hvf σ σ₀ ρ₀).mpr hWDv, by rw [reduceCertVar]; simp, ?_⟩
    exact appliesTo_of_mem_piV hmemv' hET hx
  have hWDCert : WellDenoted m.M φ σ ρ₀ (reduceCertVar cv.name) := by rw [reduceCertVar]; simp
  have happ : eval m.M φ σ ρ₀ (Expr.app value' (reduceCertVar cv.name)) =
      app (eval m.M φ σ₀ ρ₀ value') x := by rw [eval_app, hvσ, hcertV]
  have hmemApp : app (eval m.M φ σ₀ ρ₀ value') x ∈ˢ m.M (reduceElemName cv.name) [] :=
    app_mem_piV hmemv' hx
  refine hET.eq_of_ne_pt hmemApp hx fun h1 h2 => ?_
  have h := hdefeq hrun hfApp ⟨hwsCert, hbCert, hLCert⟩ σ hσApp hσCert hWDApp hWDCert
    (by rw [happ]; exact h1) (by rw [hcertV]; exact h2)
  rw [happ, hcertV] at h
  exact h

end ConLeche.Model
