module

public import ConLeche.Model.RecRulesCons
public import ConLeche.Verify.Inductives.GenRecCons
public import ConLeche.Model.Claims
public import ConLeche.Model.Install
import ConLeche.Model.Harvest
import ConLeche.Model.Capstone
public import ConLeche.Semantics.EvalClose

public section

/-!
# The generated recursors' types, graded; the cons as an extension (task NOTERM, wave B, L5 Gen bulk)

The rows of `GenRows` (`GenRecFinal.lean`) that the run gives through the claims and the
cons alone:

* `envExtS_genRec`, `genRun_new_rows` — the cons of the generated family is an extension
  (`EnvExtS`) and its new constants are the recursors at their family positions
  `(out.map (·.1.name)).idxOf`, at the shared level parameters `recLps pp` (the model-free
  conjuncts of `GenRows.types`, `fresh`, `ext`; `Verify/Inductives/GenRecCons.lean`);
* `classConstOk_wdTy`, `classConstOk_wdTy_agree`, `genRun_new_wdTy` — a generated type checked
  as a constant (`classConstOk`) is a graded type at every level assignment, in every model
  agreeing on the constructors' environment (the claims at the constructors' environment, the
  inference `classConstOk` ran: `sortRow`); `genRun_new_wdTy_of` with the claims from
  `checkSound` (premise `OffBase envC mC.M`);
* `wdOpen_of_WDTy_closeTelescope` — the converse of `WDTy_closeTelescope`: a graded closed
  `∀`-telescope grades its opened domains along every fit and its body; with `wdOpen_append`,
  `wdOpen_at_fit`, `wdOpen_dom_at` (each domain a graded type at a fit of the earlier ones).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (IsTy_of_mem_univ)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor BlockShape FEnv
  NestState GenRecRun BVarIdx consBlockRecsT recLps classConstOk closeTelescope ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The cons -/

section Cons

variable {fe₁ : FEnv} {env₁ envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The cons of the generated family is an extension** (`GenRows.ext`). -/
theorem envExtS_genRec (R : GenRecRun .verified fe₁ env₁ (ConLeche.mkFEnv envC) pp nb pos block out)
    (hwf : ConLeche.EnvWF envC) : EnvExtS envC (consBlockRecsT pp 0 out envC) :=
  ⟨fun _ _ h => ConLeche.GenCons.find?_consBlockRecsT_of_fresh pp R.names_fresh h,
    fun T => ConLeche.GenCons.findTable?_consBlockRecsT_of_fresh pp hwf R.names_fresh T⟩

/-- **The recursors' names are fresh** (`GenRows.fresh`). -/
theorem genRun_names_fresh
    (R : GenRecRun .verified fe₁ env₁ (ConLeche.mkFEnv envC) pp nb pos block out) :
    ∀ n ∈ out.map (·.1.name), envC.find? n = none := by
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
  exact R.names_fresh t ht

/-- **The new constants are the recursors** (the model-free conjuncts of `GenRows.types`):
at the names `out.map (·.1.name)`, the positions `idxOf`, the level parameters `recLps pp`;
the stored type the generated type of the recursor's class, checked as a constant. -/
theorem genRun_new_rows
    (R : GenRecRun .verified fe₁ env₁ (ConLeche.mkFEnv envC) pp nb pos block out)
    {n : Name} {ci : ConstantInfo} (h : (consBlockRecsT pp 0 out envC).find? n = some ci)
    (hn : envC.find? n = none) :
    n ∈ out.map (·.1.name) ∧ (out.map (·.1.name)).idxOf n < out.length ∧
      ci.toConstantVal.levelParams = recLps pp ∧
      (∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules) ∧
      ∃ t, out[(out.map (·.1.name)).idxOf n]? = some t ∧ ci.toConstantVal = t.1 ∧
        classConstOk (ConLeche.pureOps .verified) (ConLeche.mkFEnv envC) t.1 = .ok () ∧
        ConLeche.classGenRecTy R.g (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0)
          = some t.1.type := by
  obtain ⟨c, t, gty, hc, ht, hidx, htn, hci, hlps, -, hgty, hty, hok⟩ := R.new_find h hn
  subst hci
  rw [hidx]
  refine ⟨List.mem_map.mpr ⟨t, List.mem_of_getElem? ht, htn⟩, hc, hlps, ⟨_, _, _, _, _, rfl⟩,
    t, ht, rfl, hok, by rw [hty]; exact hgty⟩

end Cons

/-! ## 2. A checked generated type is graded -/

/-- **A generated type checked as a constant is a graded type** at every level assignment,
by the claims at the constructors' environment (`classConstOk`'s inference, `sortRow`). -/
theorem classConstOk_wdTy {envC : Env} {M : Name → List Nat → V} (hwf : ConLeche.EnvWF envC)
    {φ : Name → Nat} (hW : WhnfClaim envC M φ) (hD : DefEqClaim envC M φ)
    (hI : InferClaim envC M φ) {cv : ConstantVal}
    (hok : classConstOk (ConLeche.pureOps .verified) (ConLeche.mkFEnv envC) cv = .ok ()) :
    WellDenotedTy M φ σ₀ ρ₀ cv.type := by
  obtain ⟨-, -, hb, hf, -, -, stype, u, hinf, hens⟩ := ConLeche.classConstOk_inv hok
  obtain ⟨hwd, hmem⟩ := sortRow ⟨hW, hD, hI⟩ hwf hinf hens hf hb
  exact ⟨hwd, IsTy_of_mem_univ hmem⟩

/-- `classConstOk_wdTy` in a model agreeing on the constructors' environment (the type resolves
there). -/
theorem classConstOk_wdTy_agree {envC : Env} {M M' : Name → List Nat → V}
    (hwf : ConLeche.EnvWF envC) (hM : AgreeOn envC M M') {φ : Name → Nat}
    (hW : WhnfClaim envC M φ) (hD : DefEqClaim envC M φ) (hI : InferClaim envC M φ)
    {cv : ConstantVal}
    (hok : classConstOk (ConLeche.pureOps .verified) (ConLeche.mkFEnv envC) cv = .ok ()) :
    WellDenotedTy M' φ σ₀ ρ₀ cv.type := by
  obtain ⟨-, -, -, -, -, hres, -⟩ := ConLeche.classConstOk_inv hok
  obtain ⟨hwd, hty⟩ := classConstOk_wdTy hwf hW hD hI hok
  exact ⟨(WD_congr_M hM ρ₀ hres).mp hwd, by rw [← eval_congr_M hM ρ₀ hres]; exact hty⟩

/-- **The WDTy conjunct of `GenRows.types`**: a new constant of the cons has a graded type in
every model agreeing with the constructors' model on the constructors' environment. -/
theorem genRun_new_wdTy {fe₁ : FEnv} {env₁ envC : Env} {pp : BlockShape} {nb : Bool}
    {pos : NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified fe₁ env₁ (ConLeche.mkFEnv envC) pp nb pos block out)
    {M M' : Name → List Nat → V} (hwf : ConLeche.EnvWF envC) (hM : AgreeOn envC M M')
    (hcl : ∀ φ, WhnfClaim envC M φ ∧ DefEqClaim envC M φ ∧ InferClaim envC M φ)
    {n : Name} {ci : ConstantInfo} (h : (consBlockRecsT pp 0 out envC).find? n = some ci)
    (hn : envC.find? n = none) (φ : Name → Nat) :
    WellDenotedTy M' φ σ₀ ρ₀ ci.toConstantVal.type := by
  obtain ⟨-, -, -, -, t, -, hcv, hok, -⟩ := genRun_new_rows R h hn
  rw [hcv]
  exact classConstOk_wdTy_agree hwf hM (hcl φ).1 (hcl φ).2.1 (hcl φ).2.2 hok

/-- `genRun_new_wdTy` at the constructors' model, its claims from `checkSound` (`OffBase`). -/
theorem genRun_new_wdTy_of {fe₁ : FEnv} {env₁ envC : Env} {pp : BlockShape} {nb : Bool}
    {pos : NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified fe₁ env₁ (ConLeche.mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) {M' : Name → List Nat → V}
    (hM : AgreeOn envC mC.M M') {n : Name} {ci : ConstantInfo}
    (h : (consBlockRecsT pp 0 out envC).find? n = some ci) (hn : envC.find? n = none)
    (φ : Name → Nat) : WellDenotedTy M' φ σ₀ ρ₀ ci.toConstantVal.type :=
  genRun_new_wdTy R mC.wf hM (fun φ => ⟨(checkSound mC hoff φ).2.1, (checkSound mC hoff φ).2.2.1,
    (checkSound mC hoff φ).2.2.2.1⟩) h hn φ

/-! ## 3. A graded closed telescope grades its domains -/

section Open

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **A graded closed `∀`-telescope grades its opened domains and its body** (the converse of
`WDTy_closeTelescope`). -/
theorem wdOpen_of_WDTy_closeTelescope (ρ : BVarIdx → V) (body : Expr) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat), CloseOk closeTelescope i bs body →
      WellDenotedTy M φ σ ρ (closeTelescope bs i body) →
      WDOpen M φ ρ (fun σ' => WellDenotedTy M φ σ' ρ body) σ i bs
  | [], _, _, _, h => h
  | b :: bs, σ, i, ⟨hb, hw, hok⟩, ⟨hwd, _⟩ => by
    simp only [closeTelescope] at hwd
    rw [WD_forallE] at hwd
    obtain ⟨hwb, htb, hB, hBt⟩ := hwd
    refine ⟨hwb, htb, fun x hx => wdOpen_of_WDTy_closeTelescope ρ body bs _ _ hok ⟨?_, ?_⟩⟩
    · have h := hB x hx
      rw [← instE_zero, WD_abstract1F x hb hw] at h
      exact h
    · have h := hBt x hx
      rw [← instE_zero, eval_abstract1F x hb hw] at h
      exact h

/-- `WDOpen` along an appended telescope. -/
theorem wdOpen_append {ρ : BVarIdx → V} {P : (Nat → V) → Prop} (bs : List Expr) :
    ∀ (as : List Expr) (σ : Nat → V) (i : Nat),
      WDOpen M φ ρ P σ i (as ++ bs) ↔
        WDOpen M φ ρ (fun σ' => WDOpen M φ ρ P σ' (i + as.length) bs) σ i as
  | [], σ, i => by simp [WDOpen]
  | a :: as, σ, i => by
    simp only [List.cons_append, WDOpen]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [wdOpen_append bs as (setF σ i x) (i + 1), List.length_cons,
      show i + 1 + as.length = i + (as.length + 1) by omega]

/-- **At a fit of the opened domains, the body predicate holds** at the domains' values. -/
theorem wdOpen_at_fit {ρ : BVarIdx → V} {P : (Nat → V) → Prop} :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat} {xs : List V},
      WDOpen M φ ρ P σ i bs → FitsS (openTele M φ ρ σ i bs) xs → P (setFs σ i xs)
  | [], σ, i, [], h, _ => h
  | [], _, _, _ :: _, _, hf => absurd hf (by simp [openTele, FitsS])
  | _ :: _, _, _, [], _, hf => absurd hf (by simp [openTele, FitsS])
  | b :: bs, σ, i, x :: xs, ⟨_, _, h⟩, hf => by
    obtain ⟨hx, hf'⟩ := FitsS_cons.mp hf
    rw [setFs_cons]
    exact wdOpen_at_fit bs (h x hx) hf'

/-- **Each opened domain is a graded type at a fit of the earlier ones.** -/
theorem wdOpen_dom_at {ρ : BVarIdx → V} {P : (Nat → V) → Prop} {bs : List Expr} {σ : Nat → V}
    {i : Nat} (h : WDOpen M φ ρ P σ i bs) {k : Nat} (hk : k < bs.length) {xs : List V}
    (hf : FitsS (openTele M φ ρ σ i (bs.take k)) xs) :
    WellDenotedTy M φ (setFs σ i xs) ρ (bs.getD k default) := by
  rw [← List.take_append_drop k bs, wdOpen_append] at h
  have h' := wdOpen_at_fit (bs.take k) h hf
  rw [List.drop_eq_getElem_cons hk] at h'
  obtain ⟨hwd, hty, -⟩ := h'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact ⟨hwd, hty⟩

end Open

end ConLeche.Model
