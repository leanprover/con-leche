module

public import ConLeche.Model.Inductives.BlockLfpOkS
public import ConLeche.Model.Inductives.BlockRunS
public import ConLeche.Model.Inductives.PosDerivAccS
public import ConLeche.Model.RulesS.OpenKit
public import ConLeche.Model.Env.BlockLfpTupS
public import ConLeche.Model.Inductives.BlockFormersS
public import ConLeche.Model.Inductives.BlockAccS
public import ConLeche.Model.Inductives.BlockOffS
public import ConLeche.Verify.Inductives.PositivityInv
public import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Model.Inductives.StructBodyS
import ConLeche.Model.Inductives.BlockHoleRead
import ConLeche.Model.Inductives.PosOccS
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.PropReadInst

public section

/-!
# A uniform block's constructors, on values (task NOTERM, L5 Block install, lane C)

What the constructors' checks and the positivity walk's ROOT frame show about the run's datum
`BlockDataS.ofRun` (`BlockRunS.lean`), read at a model `m₁` of the formers' environment `env₁`
agreeing with the pre-block model on `env` (the "dummy pass").  The old route
(`BlockData`, `BlockCtorReads`, `BlockHoleRead`'s readings, `BlockAbsRead`, `BlockHoleGrade`,
`BlockPosRun`) read the walk's term into a `Term` and graded it at a hole context `Δa`; on values:

* **the walk's crest is the canonical crest up to annotations** (`nestCrest` puts the parameter
  variables and the holes back with their annotations only), so `eval`, `evalTele` and
  `WellDenoted` agree on the two (`eval_erasedEq`, `WD_erasedEq`, `evalTele_erasedEq`);
* **the hole frames place the walk's leaves** (`fvarsOk_holeFrame`): a parameter variable is an
  opener of member 0's telescope (`openPisAtFvars_sem`), a hole the variable `nP + t` typed by
  member `t`'s former at the parameters, and a hole value inhabits that type
  (`LfpDatumS.holeVal_mem`);
* **the crest is a graded type at every hole frame** (`crest_frameDom`, the input `hP` of the
  accessibility walk), because U2 INFERRED it at the holes' context (`InferClaim` at `m₁`) and
  its type reduces to a sort (`WhnfClaim`);
* **the crest's opened domains read as the datum's fields** (`fields_teleEq_openDom`, the `hT` of
  `LfpDatumS.fitAcc_of_teleAccF`);
* **the result indices fit** (`resIdxFit_of_run`): under fitting fields the crest's body, the
  hole applied to the result indices, is graded at the carrier's hole frame, so the indices fit
  the hole's telescope;
* **the fields are small** (`fieldsOk_of_run`): the per-field sort check on the walk's normal
  form, read through the walk's output telescope (`OutTeleS`, the accessibility lane's), bounds
  every field in the block's universe; along the root relation (`fieldsSmall_of_run`, the `hsm`
  of `memberCtorD_teleAccF`);
* **the stored constructors** (`ctorFacts_of_run`, the `hctor` of `ofStored_lfpOk`) and the
  datum's level locality at the crests (`crest_lvLocal`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape NestCtx
  NestFieldKind CheckM pureOps openPisAtFvars instPisWith σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Annotations are not read -/

section Erased

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- `WellDenoted` ignores what erasure ignores. -/
theorem WD_erasedEq :
    ∀ (a b : Expr) (ρ : Nat → V), Expr.ErasedEq a b →
      (WellDenoted M φ σ ρ a ↔ WellDenoted M φ σ ρ b) := by
  intro a
  induction a with
  | bvar i => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b ρ h; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_app, WD_app, ihf _ ρ h.1, iha _ ρ h.2, eval_erasedEq _ _ ρ h.1,
      eval_erasedEq _ _ ρ h.2]
  | lam t c iht ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_lam, WD_lam, iht _ ρ h.1, eval_erasedEq _ _ ρ h.1]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => ihc _ _ h.2
  | forallE t c iht ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_forallE, WD_forallE, iht _ ρ h.1, eval_erasedEq _ _ ρ h.1]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · exact forall_congr' fun x => imp_congr_right fun _ => ihc _ _ h.2
    · exact forall_congr' fun x => imp_congr_right fun _ => by
        rw [eval_erasedEq _ _ _ h.2]
  | letE t v c iht ihv ihc =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_letE, WD_letE, ihv _ ρ h.2.1, eval_erasedEq _ _ ρ h.2.1, ihc _ _ h.2.2]
  | proj s i e ih =>
    intro b ρ h
    cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [WD_proj, WD_proj, ih _ ρ h, eval_erasedEq _ _ ρ h]

/-- A telescope's values ignore what erasure ignores. -/
theorem evalTele_erasedEq :
    ∀ (n : Nat) (a b : Expr) (ρ : Nat → V), Expr.ErasedEq a b →
      evalTele M φ σ n ρ a = evalTele M φ σ n ρ b := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro a b ρ h
    cases a <;> cases b <;> simp only [Expr.ErasedEq] at h <;> try rfl
    rename_i A B A' B'
    simp only [evalTele]
    rw [eval_erasedEq _ _ ρ h.1]
    congr 1; funext x
    exact ih B B' _ h.2

end Erased

/-! ## Opened telescopes, at a valuation holding the values -/

section Open

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- Setting levels to the values they already hold changes nothing. -/
theorem setFList_self : ∀ (zs : List V) (σ : Nat → V) (i : Nat),
    (∀ k, k < zs.length → σ (i + k) = zs.getD k empty) → RulesS.setFList σ i zs = σ
  | [], _, _, _ => RulesS.setFList_nil _ _
  | z :: zs, σ, i, h => by
    have h0 : setF σ i z = σ := by
      funext l; unfold setF
      split
      · next hl => subst hl; simpa using (h 0 (by simp)).symm
      · rfl
    rw [RulesS.setFList_cons, h0]
    exact setFList_self zs σ (i + 1) fun k hk => by
      have := h (k + 1) (by simp; omega)
      rw [show i + (k + 1) = i + 1 + k by omega] at this
      simpa using this

/-- A telescope with the binders opens. -/
theorem openPisAtFvars_of_stripPis : ∀ (n : Nat) {e : Expr} (i : Nat),
    (e.stripPis n).isSome = true → ∃ fvs r, openPisAtFvars n e i = some (fvs, r)
  | 0, e, _, _ => ⟨[], e, rfl⟩
  | n + 1, .forallE A B, i, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    obtain ⟨fvs, r, hop⟩ := openPisAtFvars_of_stripPis n (e := B.instantiate1 (.fvar i A))
      (i + 1) (Expr.stripPis_instantiate1_isSome n 0 h)
    exact ⟨Expr.fvar i A :: fvs, r, by simp only [openPisAtFvars, hop]⟩
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- The openers are the variables `i, i + 1, …`, one per binder. -/
theorem openPisAtFvars_vars : ∀ (n : Nat) {e : Expr} {i : Nat} {fvs : List Expr} {r : Expr},
    openPisAtFvars n e i = some (fvs, r) →
      fvs.length = n ∧ ∀ j x, fvs[j]? = some x → ∃ ty, x = Expr.fvar (i + j) ty
  | 0, e, i, fvs, r, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun j x hx => nomatch hx⟩
  | n + 1, .forallE A B, i, fvs, r, h => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hl, hv⟩ := openPisAtFvars_vars n hop
      refine ⟨by simp [hl], fun j x hx => ?_⟩
      cases j with
      | zero => exact ⟨A, by simpa using hx.symm⟩
      | succ j =>
        obtain ⟨ty, hty⟩ := hv j x (by simpa using hx)
        exact ⟨ty, by rw [hty]; congr 1; omega⟩
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

/-- The concrete opening IS an instantiation at its variables. -/
theorem instPisWith_of_openPisAtFvars : ∀ (n : Nat) {e : Expr} {i : Nat} {fvs : List Expr}
    {r : Expr}, openPisAtFvars n e i = some (fvs, r) → instPisWith fvs e = some r
  | 0, e, i, fvs, r, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | n + 1, .forallE dom body, i, fvs, r, h => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      show instPisWith fvs' (body.instantiate1 (.fvar i dom)) = some r'
      exact instPisWith_of_openPisAtFvars n (e := body.instantiate1 (.fvar i dom)) hop
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

/-- **Instantiation at variables of the same levels, re-annotated**, at an erasure-equal
telescope, gives an erasure-equal result. -/
theorem instPisWith_reannot : ∀ {as bs : List Expr} {o : Nat} {e e' r : Expr},
    (∀ j x, as[j]? = some x → ∃ ty, x = Expr.fvar (o + j) ty) →
    (∀ j x, bs[j]? = some x → ∃ ty, x = Expr.fvar (o + j) ty) →
    as.length = bs.length → Expr.ErasedEq e e' → instPisWith as e = some r →
    ∃ r', instPisWith bs e' = some r' ∧ Expr.ErasedEq r r'
  | [], [], _, e, e', r, _, _, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h
    exact ⟨e', rfl, he⟩
  | [], _ :: _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl, _, _ => by simp at hl
  | a :: as, b :: bs, o, e, e', r, ha, hb, hl, he, h => by
    match e, e', he, h with
    | .forallE t₁ b₁, .forallE t₂ b₂, he, h =>
      obtain ⟨-, hbE⟩ := he
      have h' : instPisWith as (b₁.instantiate1 a) = some r := h
      show ∃ r', instPisWith bs (b₂.instantiate1 b) = some r' ∧ _
      have hab : Expr.ErasedEq a b := by
        obtain ⟨ta, rfl⟩ := ha 0 a rfl
        obtain ⟨tb, rfl⟩ := hb 0 b rfl
        rfl
      refine instPisWith_reannot (o := o + 1) (fun j x hx => ?_) (fun j x hx => ?_)
        (by simpa using hl) (Expr.ErasedEq.instantiate1 hbE hab) h'
      · obtain ⟨ty, hty⟩ := ha (j + 1) x hx
        exact ⟨ty, by rw [hty]; congr 1; omega⟩
      · obtain ⟨ty, hty⟩ := hb (j + 1) x hx
        exact ⟨ty, by rw [hty]; congr 1; omega⟩

/-- **A graded telescope's body is graded along every fit.** -/
theorem WD_piBody_of_fit {σ : Nat → V} : ∀ (k : Nat) {C : Expr} {ρ : Nat → V} {zs : List V},
    (C.stripPis k).isSome = true → WellDenoted M φ σ ρ C →
    FitsS (evalTele M φ σ k ρ C) zs → WellDenoted M φ σ (pushList zs ρ) (piBody k C)
  | 0, C, ρ, zs, _, hw, hfit => by
    cases zs with
    | nil => exact hw
    | cons _ _ => exact absurd hfit (by simp [evalTele, FitsS])
  | k + 1, .forallE A B, ρ, zs, hs, hw, hfit => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    cases zs with
    | nil => exact absurd hfit (by simp [evalTele, FitsS])
    | cons z zs' =>
      simp only [evalTele, FitsS_cons] at hfit
      rw [WD_forallE] at hw
      exact WD_piBody_of_fit k (ρ := push z ρ) hs (hw.2.2.1 z hfit.1) hfit.2
  | _ + 1, .bvar _, _, _, hs, _, _ | _ + 1, .fvar _ _, _, _, hs, _, _
  | _ + 1, .sort _, _, _, hs, _, _ | _ + 1, .const _ _, _, _, hs, _, _
  | _ + 1, .app _ _, _, _, hs, _, _ | _ + 1, .lam _ _, _, _, hs, _, _
  | _ + 1, .letE _ _ _, _, _, hs, _, _ | _ + 1, .lit _, _, _, hs, _, _
  | _ + 1, .proj _ _ _, _, _, hs, _, _ => by simp [Expr.stripPis] at hs

end Open

/-! ## The hole frames place the walk's leaves -/

section HoleFrame

variable {M : Name → List Nat → V} {φ : Name → Nat}

theorem fvarsBelow_zero_of_hasFvar {e : Expr} (h : e.hasFvar = false) : Expr.fvarsBelow 0 e := by
  induction e <;> simp_all [Expr.hasFvar, Expr.fvarsBelow]

/-- A free-variable-free term's telescope reads no free variable. -/
theorem evalTele_noFvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V) (n : Nat)
    (ρ : Nat → V) : evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e :=
  evalTele_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) n e ρ
    (fvarsBelow_zero_of_hasFvar h)

/-- A free-variable-free telescope's body reads no free variable. -/
theorem eval_piBody_fvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V) (n : Nat)
    (ρ : Nat → V) : eval M φ σ ρ (piBody n e) = eval M φ σ' ρ (piBody n e) :=
  eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) ρ
    (RulesS.fvarsBelow_piBody n (fvarsBelow_zero_of_hasFvar h))

theorem WD_piBody_fvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V) (n : Nat)
    (ρ : Nat → V) :
    WellDenoted M φ σ ρ (piBody n e) ↔ WellDenoted M φ σ' ρ (piBody n e) :=
  WD_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) ρ
    (RulesS.fvarsBelow_piBody n (fvarsBelow_zero_of_hasFvar h))

/-- **A closed telescope opened at `0`, at a valuation holding a fit at its levels**: the
openers are placed, and the residual reads as the body under the values. -/
theorem open_at_fit {T : Expr} {n : Nat} {fvs : List Expr} {r : Expr}
    (hop : openPisAtFvars n T 0 = some (fvs, r)) (hf : T.hasFvar = false)
    (hb : T.looseBVarsBounded 0 = true) (hs : (T.stripPis n).isSome = true)
    (hwd : WellDenoted M φ σ₀ ρ₀ T) {ps : List V}
    (hfit : FitsS (evalTele M φ σ₀ n ρ₀ T) ps) {σ : Nat → V}
    (hσ : ∀ l, l < n → σ l = ps.getD l empty) :
    (∀ x ∈ fvs, FvarsOk M φ σ x) ∧ FvarsOk M φ σ r ∧
      eval M φ σ ρ₀ r = eval M φ σ₀ (pushList ps ρ₀) (piBody n T) ∧
      (WellDenoted M φ σ ρ₀ r ↔ WellDenoted M φ σ₀ (pushList ps ρ₀) (piBody n T)) := by
  have hlen := hfit.length_eq
  have hfr := frame0_of_closed hf hb
  have hfit' : FitsS (evalTele M φ σ n ρ₀ T) ps := by
    rw [evalTele_noFvar_irrel hf σ σ₀]; exact hfit
  obtain ⟨-, hσr, hσx, hev, hwdr, -⟩ := RulesS.openPisAtFvars_sem n ps σ hop hfr hs hlen
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hf))
    ((WD_fvar_irrel hf σ₀ σ ρ₀).mp hwd) hfit'
  have hself : RulesS.setFList σ 0 ps = σ :=
    setFList_self ps σ 0 fun k hk => by rw [Nat.zero_add]; exact hσ k (by omega)
  rw [hself] at hσr hσx hev hwdr
  refine ⟨hσx, hσr, by rw [hev, eval_piBody_fvar_irrel hf σ σ₀], ?_⟩
  rw [hwdr, WD_piBody_fvar_irrel hf σ σ₀]

/-- **A hole is placed**: the variable typed by a closed former instantiated at the parameter
variables, its value a member of the former's body under the parameter values. -/
theorem fvarsOk_hole {T0 Tt : Expr} {nP : Nat} {fvsP : List Expr} {rest : Expr}
    (hop : openPisAtFvars nP T0 0 = some (fvsP, rest)) (hf : T0.hasFvar = false)
    (hb : T0.looseBVarsBounded 0 = true) (hs : (T0.stripPis nP).isSome = true)
    (hwd : WellDenoted M φ σ₀ ρ₀ T0) {ps : List V}
    (hfit : FitsS (evalTele M φ σ₀ nP ρ₀ T0) ps) {σ : Nat → V}
    (hσ : ∀ l, l < nP → σ l = ps.getD l empty)
    (hft : Tt.hasFvar = false) (hbt : Tt.looseBVarsBounded 0 = true)
    (hst : (Tt.stripPis nP).isSome = true) (hwdt : WellDenoted M φ σ₀ ρ₀ Tt)
    (hfitt : FitsS (evalTele M φ σ₀ nP ρ₀ Tt) ps) {ty : Expr}
    (hty : instPisWith fvsP Tt = some ty) {i : Nat}
    (hmem : σ i ∈ˢ eval M φ σ₀ (pushList ps ρ₀) (piBody nP Tt))
    (hwdb : WellDenotedTy M φ σ₀ (pushList ps ρ₀) (piBody nP Tt)) :
    FvarsOk M φ σ (.fvar i ty) := by
  obtain ⟨hP, -⟩ := open_at_fit hop hf hb hs hwd hfit hσ
  obtain ⟨fvs, r, hopt⟩ := openPisAtFvars_of_stripPis nP 0 hst
  obtain ⟨-, -, hev, hwdr⟩ := open_at_fit hopt hft hbt hst hwdt hfitt hσ
  obtain ⟨hl1, hv1⟩ := openPisAtFvars_vars nP hopt
  obtain ⟨hl2, hv2⟩ := openPisAtFvars_vars nP hop
  obtain ⟨r', hr', hE⟩ := instPisWith_reannot hv1 hv2 (hl1.trans hl2.symm)
    (Expr.ErasedEq.rfl Tt) (instPisWith_of_openPisAtFvars nP hopt)
  rw [hty] at hr'
  obtain rfl := Option.some.inj hr'
  have hev' : eval M φ σ ρ₀ ty = eval M φ σ₀ (pushList ps ρ₀) (piBody nP Tt) := by
    rw [← eval_erasedEq _ _ _ hE, hev]
  have hwd' : WellDenoted M φ σ ρ₀ ty ↔ WellDenoted M φ σ₀ (pushList ps ρ₀) (piBody nP Tt) := by
    rw [← WD_erasedEq _ _ _ hE, hwdr]
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact ⟨by rw [hev']; exact hmem, hwd'.mpr hwdb.1, by rw [hev']; exact hwdb.2⟩
  · rcases fvarLeaves_instPisWith hty l hl with h | ⟨a, ha, hla⟩
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hft] at h; exact nomatch h
    · exact hP a ha l hla

end HoleFrame

/-! ## The walk's crest at the hole frames -/

/-- **A checked constant's type is closed and graded** (the constant check's sort row). -/
theorem checked_graded {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {cv : ConstantVal} (h : ConLeche.checkConstantVal (pureOps .verified) env cv = .ok ())
    (ψ : Name → Nat) :
    cv.type.hasFvar = false ∧ cv.type.looseBVarsBounded 0 = true ∧
      cv.type.constsResolve env = true ∧ cv.type.allLevelParamsDefined cv.levelParams = true ∧
      WellDenotedTy m.M ψ σ₀ ρ₀ cv.type := by
  obtain ⟨-, -, hb, hf, stype, u, hl, hr, hst, hens⟩ := ConLeche.checkConstantVal_inv h
  obtain ⟨hwd, hm⟩ := sortRow (harvestClaims m hoff ψ) m.wf hst hens hf hb
  exact ⟨hf, hb, hr, hl, hwd, IsTy_of_mem_univ hm⟩

omit [SetTheory V] in
/-- A crest at a key of variables is bvar-closed when the stored type is. -/
theorem looseBVarsBounded_nestCrest' {names : List Name} {us : List Level}
    {ds holes : List Expr} {cty crest : Expr} (hb : cty.looseBVarsBounded 0 = true)
    (hds : ∀ x ∈ ds ++ holes, ∃ i ty, x = .fvar i ty)
    (h : ConLeche.nestCrest names us ds holes cty = some crest) :
    crest.looseBVarsBounded 0 = true := by
  unfold ConLeche.nestCrest at h
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨e0, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine ConLeche.looseBVarsBounded_replaceFVars (fun i r hr => ?_) _ 0
    (Expr.looseBVarsBounded_replaceApps (fun c us' r hr => ?_) _ 0
      (ConLeche.looseBVarsBounded_instPisWith (fun x hx => ?_) hb he))
  · unfold ConLeche.nestKeyMap at hr
    have hmem : r ∈ ds ++ holes := by
      split at hr
      · exact List.mem_append_left _ (List.mem_of_getElem? hr)
      · exact List.mem_append_right _ (List.mem_of_getElem? hr)
    obtain ⟨i, ty, rfl⟩ := hds r hmem
    rfl
  · obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hr
    rfl
  · simp only [ConLeche.nestPhs, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rfl

section Crest

variable {env env₁ : Env} (m : EnvModelS V env) (m₁ : EnvModelS V env₁)
  {p : BlockShape} (isorts : List (List Level))

omit [SetTheory V] in
theorem blkMem_of_getElem? {p : BlockShape} {t : Nat} {ms : MemberShape}
    (h : p.members[t]? = some ms) : blkMem p t = ms := by
  simp [blkMem, List.getD_eq_getElem?_getD, h]

/-- **Member `t`'s hole type, read** at the model `m₁`: its former's body under the parameter
values is the function space over its indices into the block's universe. -/
theorem holeTy_eval (hag₁ : AgreeOn env m.M m₁.M)
    (hbody : ∀ t, t < p.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p.resSort.eval ψ)
    (hres : ∀ t, t < p.k → (blkMem p t).cvT.type.constsResolve env = true)
    {t : Nat} (ht : t < p.k) (ψ : Name → Nat) (ps : List V) :
    eval m₁.M ψ σ₀ (pushList ps ρ₀) (piBody p.nP (blkMem p t).cvT.type) =
      (BlockDataS.ofRun m.M p isorts).toLfp.holeTy ψ ps t := by
  obtain ⟨s, bs, hst, hsv⟩ := hbody t ht
  have hs : ((blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx)).isSome = true := by
    rw [hst]; rfl
  have hb := (stripPis_snd_eq_piBody _ hst).symm
  obtain ⟨-, h2⟩ := stripPis_add_isSome p.nP (blkMem p t).nIdx hs
  rw [eval_piTele _ _ h2]
  show _ = piTele (evalTele m.M ψ σ₀ (blkMem p t).nIdx (pushList ps ρ₀)
    (piBody p.nP (blkMem p t).cvT.type)) fun _ => (univ (p.resSort.eval ψ) : V)
  rw [← evalTele_congr_M hag₁ _ _ (piBody_constsResolve _ (hres t ht))]
  refine piTele_congr _ fun is _ => ?_
  rw [← piBody_add, hb, eval_sort, hsv]

omit [SetTheory V] in
/-- **The walk's context, syntactically**: the parameter variables (member 0's opened
telescope) and the holes are variables at their levels, scoped below the holes' end, their
annotations closed, their leaves among themselves. -/
theorem walkCtx_syntax {find? : Name → Option ConstantInfo}
    (hcl : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true)
    {cvTa0 : ConstantVal} {fvsP : List Expr} {rest : Expr} {holes : List Expr}
    (hcv0 : p.formers.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : ConLeche.nestHoles (p.nestCtx fvsP find?) = some holes) :
    holes.length = p.k ∧
    (∀ x ∈ fvsP ++ holes, Expr.WScoped (p.nP + p.k) x ∧ ∃ i ty, x = .fvar i ty) ∧
    (∀ x ∈ fvsP ++ holes, (Expr.fvarTypeD x).looseBVarsBounded 0 = true) ∧
    (∀ x ∈ fvsP ++ holes, ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvsP ++ holes) := by
  have hk : p.memberNames.length = p.k := by simp [BlockShape.memberNames, BlockShape.k]
  have hmem0 : cvTa0 ∈ p.formers := List.mem_of_mem_head? hcv0
  obtain ⟨ms0, hms0, rfl⟩ : ∃ ms0 ∈ p.members, ms0.cvT = cvTa0 := by
    simpa [BlockShape.formers] using hmem0
  obtain ⟨hf0, hb0⟩ := hcl ms0 hms0
  obtain ⟨hlP, hvP⟩ := openPisAtFvars_vars p.nP hop0
  have hwP := (ConLeche.openPisAtFvars_WScoped p.nP ms0.cvT.type 0 hop0
    (Expr.WScoped.of_not_hasFvar hf0)).1
  have hbP := (ConLeche.Verify.openPisAtFvars_bounded p.nP hop0 hb0).2
  have hlfP : ∀ x ∈ fvsP, ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvsP := by
    intro x hx l hl
    rcases ConLeche.Verify.openPisAtFvars_leaves p.nP hop0 l (Or.inr ⟨x, hx, hl⟩) with h | h
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf0] at h; exact nomatch h
    · exact h
  have hlenH : holes.length = p.k := by rw [ConLeche.nestHoles_length hholes]; exact hk
  -- a hole: a variable at its level typed by a closed former at the parameter variables
  have hH : ∀ x ∈ holes, ∃ i ty, i < p.k ∧ x = .fvar (p.nP + i) ty ∧ Expr.WScoped p.nP ty ∧
      ty.looseBVarsBounded 0 = true ∧ ∀ l ∈ ty.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvsP := by
    intro x hx
    obtain ⟨i, cv, ty, hcvi, hty, rfl⟩ := ConLeche.nestHoles_mem hholes x hx
    have hcv : cv ∈ p.formers := List.mem_of_getElem? hcvi
    obtain ⟨ms, hms, rfl⟩ : ∃ ms ∈ p.members, ms.cvT = cv := by
      simpa [BlockShape.formers] using hcv
    obtain ⟨hf, hb⟩ := hcl ms hms
    have hi : i < p.k := by
      have := (List.getElem?_eq_some_iff.mp hcvi).1
      simpa [BlockShape.nestCtx, BlockShape.k] using this
    refine ⟨i, ty, hi, rfl, ConLeche.wscoped_instPisWith (fun a ha => by
        simpa using hwP a ha) (Expr.WScoped.of_not_hasFvar hf) hty,
      ConLeche.looseBVarsBounded_instPisWith (fun a ha => ?_) hb hty, fun l hl => ?_⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
      obtain ⟨ty', rfl⟩ := hvP j a hj
      rfl
    · rcases ConLeche.fvarLeaves_instPisWith hty l hl with h | ⟨a, ha, hla⟩
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf] at h; exact nomatch h
      · exact hlfP a ha l hla
  refine ⟨hlenH, fun x hx => ?_, fun x hx => ?_, fun x hx l hl => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
      obtain ⟨ty, rfl⟩ := hvP j x hj
      exact ⟨Expr.WScoped.mono (d := p.nP) (Nat.le_add_right _ _) (by simpa using hwP _ hx),
        _, _, rfl⟩
    · obtain ⟨i, ty, hi, rfl, hw, -, -⟩ := hH x hx
      refine ⟨?_, _, _, rfl⟩
      simp only [Expr.WScoped]
      exact ⟨by omega, Expr.WScoped.mono (by omega) hw⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hbP x hx
    · obtain ⟨i, ty, -, rfl, -, hb, -⟩ := hH x hx
      exact hb
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (hlfP x hx l hl)
    · obtain ⟨i, ty, -, rfl, -, -, hlf⟩ := hH x hx
      simp only [Expr.fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ (hlf l hl)

/-- **The walk's crest is framed and is a graded type at every hole frame** (see the module
docstring): the input `hP` of the accessibility walk (`memberCtorD_teleAccF`), at the crest
of a closed constructor type the positivity stage typed at the holes' context
(`checkBlockPositivity_inv_gen`). -/
theorem crest_frameDom (hoff : OffBase env m.M) (hag₁ : AgreeOn env m.M m₁.M)
    (hoff₁ : OffBase env₁ m₁.M)
    (hchk : ∀ ms ∈ p.members, ConLeche.checkConstantVal (pureOps .verified) env ms.cvT = .ok ())
    (hbody : ∀ t, t < p.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p.resSort.eval ψ)
    (hparsFit : ∀ t, t < p.k → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p isorts).pars t ψ) ps ↔
        FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps)
    (hk0 : 0 < p.k) {fvsP holes : List Expr} {rest : Expr}
    (hop0 : openPisAtFvars p.nP (blkMem p 0).cvT.type 0 = some (fvsP, rest))
    (hholes : ConLeche.nestHoles (p.nestCtx fvsP env₁.find?) = some holes)
    {cty crest ty : Expr} {u : Level} (hcf : cty.hasFvar = false)
    (hcb : cty.looseBVarsBounded 0 = true)
    (hcrest : ConLeche.nestCrest p.memberNames (p.lps.map .param) fvsP holes cty = some crest)
    (hinf : (pureOps .verified).inferType env₁ (p.nP + p.k) crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env₁ (p.nP + p.k) ty = .ok u)
    (ψ : Name → Nat) {ps : List V}
    (hps : FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps) :
    Frame (p.nP + p.k) crest ∧
      FrameDomS m₁.M ψ (holeFramesS (BlockDataS.ofRun m.M p isorts) ψ ps) crest := by
  have hcv0 : p.formers.head? = some (blkMem p 0).cvT := by
    rw [List.head?_eq_getElem?]
    simp only [BlockShape.formers, List.getElem?_map, blkMem_getElem? hk0, Option.map_some]
  generalize (blkMem p 0).cvT = cvTa0 at hop0 hcv0
  have hk : p.memberNames.length = p.k := by simp [BlockShape.memberNames, BlockShape.k]
  have hgr := fun ms (hms : ms ∈ p.members) => checked_graded m hoff (hchk ms hms)
  have hcl : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true := fun ms hms =>
    ⟨(hgr ms hms ψ).1, (hgr ms hms ψ).2.1⟩
  obtain ⟨hlenH, hvar, hbnd, hlf⟩ := walkCtx_syntax hcl hcv0 hop0 hholes
  -- member 0
  obtain ⟨ms0, hms0⟩ : ∃ ms0, p.members.head? = some ms0 := by
    cases h : p.members with
    | nil => simp [BlockShape.formers, h] at hcv0
    | cons a _ => exact ⟨a, rfl⟩
  have hcv0' : ms0.cvT = cvTa0 := by
    simp [BlockShape.formers, hms0] at hcv0; exact hcv0
  subst hcv0'
  have hb0 : blkMem p 0 = ms0 := blkMem_of_getElem? (by rwa [List.head?_eq_getElem?] at hms0)
  have hms0m : ms0 ∈ p.members := List.mem_of_mem_head? hms0
  obtain ⟨hf0, hbb0, hr0, -, hwd0⟩ := hgr ms0 hms0m ψ
  have hs0 : (ms0.cvT.type.stripPis p.nP).isSome = true := by
    obtain ⟨_, _, hst, -⟩ := hbody 0 hk0
    have : ((blkMem p 0).cvT.type.stripPis (p.nP + (blkMem p 0).nIdx)).isSome = true := by
      rw [hst]; rfl
    rw [hb0] at this
    exact (stripPis_add_isSome _ _ this).1
  have hfit0 : FitsS (evalTele m₁.M ψ σ₀ p.nP ρ₀ ms0.cvT.type) ps := by
    rw [← evalTele_congr_M hag₁ _ _ hr0]
    have : (BlockDataS.ofRun m.M p isorts).params ψ =
        evalTele m.M ψ σ₀ p.nP ρ₀ ms0.cvT.type := by
      show teleS m.M ψ p.nP (blkMem p 0).cvT.type = _
      rw [hb0]
    rw [← this]; exact hps
  have hwd0₁ : WellDenoted m₁.M ψ σ₀ ρ₀ ms0.cvT.type := (WD_congr_M hag₁ _ hr0).mp hwd0.1
  -- the frame
  have hfr : Frame (p.nP + p.k) crest := by
    refine ⟨ConLeche.WScoped_nestCrest hcf (by simp [hk, hlenH])
        (fun x hx => (hvar x hx).1) hcrest,
      looseBVarsBounded_nestCrest' hcb (fun x hx => (hvar x hx).2) hcrest, fun l hl => ?_⟩
    obtain ⟨a, ha, hla⟩ := ConLeche.fvarLeaves_nestCrest hcf
      (by simp [hk, hlenH]) hcrest l hl
    simpa [Expr.fvarTypeD] using hbnd _ (hlf a ha l hla)
  refine ⟨hfr, ?_⟩
  -- the frames
  rintro σ ⟨X, hX, rfl⟩
  have hσp : ∀ l, l < p.nP → blockFrame p.nP p.k ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) [] l = ps.getD l empty := by
    intro l hl; unfold blockFrame; simp [hl]
  obtain ⟨hPar, -⟩ := open_at_fit hop0 hf0 hbb0 hs0 hwd0₁ hfit0 hσp
  have hplace : ∀ x ∈ fvsP ++ holes, FvarsOk m₁.M ψ (blockFrame p.nP p.k ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) []) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hPar x hx
    obtain ⟨i, cv, ty', hcvi, hty, rfl⟩ := ConLeche.nestHoles_mem hholes x hx
    have hcvi' : (p.members.map (·.cvT))[i]? = some cv := hcvi
    rw [List.getElem?_map] at hcvi'
    obtain ⟨ms, hmsi, rfl⟩ := Option.map_eq_some_iff.mp hcvi'
    have hi : i < p.k := (List.getElem?_eq_some_iff.mp hmsi).1
    have hbi : blkMem p i = ms := blkMem_of_getElem? hmsi
    have hmsm : ms ∈ p.members := List.mem_of_getElem? hmsi
    obtain ⟨hft, hbt, hrt, -, hwdt⟩ := hgr ms hmsm ψ
    have hst : (ms.cvT.type.stripPis p.nP).isSome = true := by
      obtain ⟨_, _, hst, -⟩ := hbody i hi
      have : ((blkMem p i).cvT.type.stripPis (p.nP + (blkMem p i).nIdx)).isSome = true := by
        rw [hst]; rfl
      rw [hbi] at this
      exact (stripPis_add_isSome _ _ this).1
    have hfitt : FitsS (evalTele m₁.M ψ σ₀ p.nP ρ₀ ms.cvT.type) ps := by
      rw [← evalTele_congr_M hag₁ _ _ hrt]
      have h := (hparsFit i hi ψ ps).mpr hps
      have : (BlockDataS.ofRun m.M p isorts).pars i ψ =
          evalTele m.M ψ σ₀ p.nP ρ₀ ms.cvT.type := by
        show teleS m.M ψ p.nP (blkMem p i).cvT.type = _
        rw [hbi]
      rwa [this] at h
    have hwdt₁ : WellDenoted m₁.M ψ σ₀ ρ₀ ms.cvT.type := (WD_congr_M hag₁ _ hrt).mp hwdt.1
    have hTy := holeTy_eval m m₁ isorts hag₁ hbody (fun t ht => by
      exact (hgr _ (blkMem_mem ht) ψ).2.2.1) hi ψ ps
    rw [hbi] at hTy
    refine fvarsOk_hole hop0 hf0 hbb0 hs0 hwd0₁ hfit0 hσp hft hbt hst hwdt₁ hfitt hty ?_ ⟨?_, ?_⟩
    · rw [show (p.nestCtx fvsP env₁.find?).nP = p.nP from rfl, hTy,
        blockFrame_hole (by omega) (by omega), Nat.add_sub_cancel_left,
        LfpDatumS.holes_getD hi]
      exact LfpDatumS.holeVal_mem (Nat.le_refl _) hX.toU hi
    · exact WD_piBody_of_fit p.nP hst hwdt₁ hfitt
    · rw [hTy]; exact IsTy_piTele _ fun _ _ => IsTy_univ _
  have hσc : FvarsOk m₁.M ψ (blockFrame p.nP p.k ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) []) crest := by
    intro l hl
    obtain ⟨a, ha, hla⟩ := ConLeche.fvarLeaves_nestCrest hcf
      (by simp [hk, hlenH]) hcrest l hl
    exact hplace a ha l hla
  have hcl₁ := harvestClaims m₁ hoff₁ ψ
  obtain ⟨hwdc, hwdty, hmem⟩ := hcl₁.infer hinf hfr _ hσc
  have hsubT : LeavesSub ty crest := ConLeche.inferTypeCore_fvarLeaves m₁.wf hinf hfr.1
  have hfrT : Frame (p.nP + p.k) ty :=
    ⟨ConLeche.inferTypeCore_WScoped m₁.wf hinf hfr.1,
      ConLeche.inferTypeCore_looseBVars m₁.wf hinf hfr.1 hfr.2.1 hfr.2.2,
      fun l hl => hfr.2.2 l (hsubT l hl)⟩
  have heq := (hcl₁.whnf (ConLeche.ensureSortCore_inv hsort) hfrT _ (hσc.of_subset hsubT)
    hwdty.1 hwdty.2.ne_pt).2
  rw [heq, eval_sort] at hmem
  exact ⟨hσc, hwdc, IsTy_of_mem_univ hmem⟩

end Crest

/-! ## The walk's crest is the canonical one, re-annotated -/

omit [SetTheory V] in
theorem stripPis_isSome_erasedEq : ∀ (n : Nat) {a b : Expr}, Expr.ErasedEq a b →
    (a.stripPis n).isSome = (b.stripPis n).isSome
  | 0, _, _, _ => by simp [Expr.stripPis]
  | n + 1, a, b, h => by
    cases a <;> cases b <;> simp only [Expr.ErasedEq] at h <;>
      simp only [Expr.stripPis, Option.isSome_map, Option.isSome_none]
    exact stripPis_isSome_erasedEq n h.2

omit [SetTheory V] in
/-- **The walk's crest is the canonical crest up to annotations** (`nestCrest` puts the
parameter variables `0 ..< nP` and the holes `nP + t` back in). -/
theorem walkCrest_canon {p : BlockShape} {find? : Name → Option ConstantInfo}
    {fvsP holes : List Expr} {r0 : Expr} {cvTa0 : ConstantVal}
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, r0))
    (hholes : ConLeche.nestHoles (p.nestCtx fvsP find?) = some holes) {cty crest : Expr}
    (hcrest : ConLeche.nestCrest p.memberNames (p.lps.map .param) fvsP holes cty = some crest) :
    ∃ A, ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP cty = some A ∧
      Expr.ErasedEq crest A := by
  obtain ⟨hlP, hvP⟩ := openPisAtFvars_vars p.nP hop0
  unfold ConLeche.nestCrest at hcrest
  rw [hlP] at hcrest
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hcrest
  refine ⟨A, hA, replaceFVars_erasedEq_idx (fun i a ha => ?_) A⟩
  unfold ConLeche.nestKeyMap at ha
  split at ha
  · obtain ⟨t, rfl⟩ := hvP i a ha
    exact ⟨t, by rw [Nat.zero_add]⟩
  · have ht : i - fvsP.length < (p.nestCtx fvsP find?).names.length := by
      rw [← ConLeche.nestHoles_length hholes]; exact (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨cv, ty', -, -, hget⟩ := ConLeche.nestHoles_getElem? hholes ht
    rw [hget] at ha
    obtain rfl := Option.some.inj ha
    refine ⟨ty', ?_⟩
    show Expr.fvar (p.nP + (i - fvsP.length)) ty' = Expr.fvar i ty'
    congr 1; omega

/-! ## The canonical crest's shape, from the constructor's concrete opening -/

omit [SetTheory V] in
theorem stripPis_of_openPisAtFvars : ∀ (n : Nat) {e : Expr} {d : Nat} {xs : List Expr}
    {r : Expr}, openPisAtFvars n e d = some (xs, r) → (e.stripPis n).isSome = true
  | 0, _, _, _, _, _ => by simp [Expr.stripPis]
  | n + 1, .forallE A B, d, xs, r, h => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      simp only [Expr.stripPis, Option.isSome_map]
      exact stripPis_instantiate1_rev n (stripPis_of_openPisAtFvars n hop)
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h
where
  /-- Instantiating at a variable adds no binder. -/
  stripPis_instantiate1_rev : ∀ (n : Nat) {B : Expr} {d k : Nat} {A : Expr},
      ((B.instantiate1 (.fvar d A) k).stripPis n).isSome = true → (B.stripPis n).isSome = true
    | 0, _, _, _, _, _ => by simp [Expr.stripPis]
    | n + 1, B, d, k, A, h => by
      cases B with
      | forallE T C =>
        simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at h ⊢
        exact stripPis_instantiate1_rev n h
      | bvar j =>
        simp only [Expr.instantiate1] at h
        split at h
        · simp [Expr.stripPis] at h
        · split at h <;> simp [Expr.stripPis] at h
      | _ => simp [Expr.instantiate1, Expr.stripPis] at h

omit [SetTheory V] in
/-- An instantiated spine headed by a variable other than the instantiating one was headed by
it, with as many arguments. -/
theorem getAppFn_of_instantiate1_fvar {d i : Nat} {A ty : Expr} (hid : i ≠ d) :
    ∀ (E : Expr) (k : Nat), (E.instantiate1 (.fvar d A) k).getAppFn = .fvar i ty →
      E.getAppFn = .fvar i ty ∧
        (E.instantiate1 (.fvar d A) k).getAppArgs.length = E.getAppArgs.length := by
  intro E
  induction E with
  | app f a ihf _ =>
    intro k h
    simp only [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs, List.length_append] at h ⊢
    obtain ⟨h1, h2⟩ := ihf k h
    exact ⟨h1, by simp [h2]⟩
  | bvar j =>
    intro k h
    simp only [Expr.instantiate1] at h
    split at h
    · simp only [Expr.getAppFn, Expr.fvar.injEq] at h; exact absurd h.1.symm hid
    · split at h <;> simp [Expr.getAppFn] at h
  | fvar => intro k h; simp_all [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs]
  | _ => intro k h; simp [Expr.instantiate1, Expr.getAppFn] at h

omit [SetTheory V] in
/-- **The opened residual's head, below the opened levels, is the telescope body's**, with as
many arguments. -/
theorem piBody_head_of_open : ∀ (n : Nat) {e : Expr} {d : Nat} {xs : List Expr} {r : Expr}
    {i : Nat} {ty : Expr}, openPisAtFvars n e d = some (xs, r) → r.getAppFn = .fvar i ty →
    i < d → (piBody n e).getAppFn = .fvar i ty ∧
      (piBody n e).getAppArgs.length = r.getAppArgs.length
  | 0, e, d, xs, r, i, ty, h, hr, _ => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hr, rfl⟩
  | n + 1, .forallE A B, d, xs, r, i, ty, h, hr, hi => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨ih1, ih2⟩ := piBody_head_of_open n hop hr (by omega)
      have hsB := stripPis_of_openPisAtFvars.stripPis_instantiate1_rev n
        (stripPis_of_openPisAtFvars n hop)
      rw [RulesS.piBody_instantiate1 _ n 0 hsB, Nat.zero_add] at ih1 ih2
      obtain ⟨h1, h2⟩ := getAppFn_of_instantiate1_fvar (by omega) _ _ ih1
      exact ⟨h1, h2.symm.trans ih2⟩
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, h, _, _ => by simp [openPisAtFvars] at h

omit [SetTheory V] in
/-- **The canonical crest of a constructor whose result is member `c` at the parameters**
(the constructor stage's concrete opening, `SumCtorRun`): it has the fields' binders, and its
body is member `c`'s hole applied. -/
theorem canonCrest_shape {names lps : List Name} (hnd : names.Nodup) {c : Nat}
    (hc : c < names.length) {nP nF : Nat} {cty : Expr} {fvsP xFvs idxArgs : List Expr}
    {crest₀ : Expr} (hcf : cty.hasFvar = false)
    (hopP : openPisAtFvars nP cty 0 = some (fvsP, crest₀))
    (hopF : openPisAtFvars nF crest₀ nP = some (xFvs, Expr.mkAppN
      (.const (names.getD c .anonymous) (lps.map .param)) (fvsP ++ idxArgs))) :
    ∃ A, ConLeche.nestCanonCrest names (lps.map .param) nP cty = some A ∧
      (A.stripPis nF).isSome = true ∧ (∃ ty, (piBody nF A).getAppFn = .fvar (nP + c) ty) ∧
      (piBody nF A).getAppArgs.length = idxArgs.length := by
  let ctx : NestCtx := ⟨names, lps, nP, [], [], .zero, fun _ => none, []⟩
  obtain ⟨hlP, hvP⟩ := openPisAtFvars_vars nP hopP
  have hph : ∀ j x, (ConLeche.nestPhs nP)[j]? = some x → ∃ ty, x = Expr.fvar (0 + j) ty := by
    intro j x hx
    simp only [ConLeche.nestPhs, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    exact ⟨.sort .zero, by simp⟩
  obtain ⟨r', hr', hE⟩ := instPisWith_reannot hvP hph (by simp [ConLeche.nestPhs, hlP])
    (Expr.ErasedEq.rfl cty) (instPisWith_of_openPisAtFvars nP hopP)
  refine ⟨r'.replaceApps (ConLeche.nestCanonSub names (lps.map .param) nP) 0 nP,
    by simp [ConLeche.nestCanonCrest, hr'], ?_⟩
  -- the abstracted concrete crest
  have hfb : Expr.fvarsBelow nP crest₀ := by
    have := (ConLeche.openPisAtFvars_WScoped nP cty 0 hopP
      (Expr.WScoped.of_not_hasFvar hcf)).2
    simpa using this.fvarsBelow
  have hA : Expr.ErasedEq (r'.replaceApps (ConLeche.nestCanonSub names (lps.map .param) nP) 0 nP)
      (holeAbs ctx crest₀) := by
    unfold holeAbs
    rw [Expr.shiftFromN_eq_self_of_fvarsBelow _ hfb]
    exact Expr.ErasedEq.symm (Expr.replaceApps_erasedEq (fun _ _ => by
      cases ConLeche.nestCanonSub names (lps.map .param) nP _ _ <;>
        simp [Expr.ErasedEq.rfl]) _ _ hE)
  obtain ⟨xs', rest', hop', hrest⟩ := openPisAtFvars_holeAbs (ctx := ctx) nF
    (j := 0) (show openPisAtFvars nF crest₀ (nP + 0) = _ from hopF) hA
  rw [holeAbs_memberApp (ctx := ctx) hnd hc hlP (fun q x hx => by
    obtain ⟨ty, h⟩ := hvP q x hx; exact ⟨ty, by simpa using h⟩)] at hrest
  refine ⟨stripPis_of_openPisAtFvars nF hop', ?_⟩
  obtain ⟨hfn, hlen, -⟩ := erasedEq_getApp _ _ hrest
  rw [Expr.getAppFn_mkAppN] at hfn
  rw [Expr.getAppArgs_mkAppN] at hlen
  obtain ⟨ty, hty⟩ : ∃ ty, rest'.getAppFn = .fvar (nP + c) ty := by
    cases h : rest'.getAppFn <;> rw [h] at hfn <;> simp [Expr.getAppFn, Expr.ErasedEq] at hfn
    exact ⟨_, by rw [hfn]⟩
  obtain ⟨h1, h2⟩ := piBody_head_of_open nF hop' hty (by simp [ctx]; omega)
  exact ⟨⟨ty, h1⟩, by rw [h2, hlen]; simp [Expr.getAppArgs]⟩

/-! ## The crest's opened domains are the datum's fields -/

/-- **The datum's fields at holes `hs` are the flat telescope of the walk's crest's opened
domains** read at the constructor frames (the `hT` of `LfpDatumS.fitAcc_of_teleAccF`). -/
theorem fields_teleEq_openDom {env env₁ : Env} {m : EnvModelS V env} {m₁ : EnvModelS V env₁}
    {p : BlockShape} (hag₁ : AgreeOff env₁ p.memberNames m.M m₁.M) (isorts : List (List Level))
    {c j : Nat} {A crest : Expr}
    (hA : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type
      = some A)
    (hres : A.constsResolve env₁ = true) (hocc : A.nestOcc p.memberNames 0 0 = false) (hst : (A.stripPis (blkCtor p c j).2).isSome = true)
    (hE : Expr.ErasedEq crest A) (hw : Expr.WScoped (p.nP + p.k) crest) (ψ : Name → Nat)
    {ps hs : List V} (hp : ps.length = p.nP) (hh : hs.length = p.k) :
    TeleEq ((BlockDataS.ofRun m.M p isorts).toLfp.fields ψ c j ps hs)
      (teleOfDom (fun l pre hs => evalF m₁.M ψ (openDomE crest (p.nP + p.k) l)
          (blockFrame p.nP p.k ps hs pre)) hs 0 (blkCtor p c j).2 []) := by
  have hcr : blkCrest p c j = A := by simp [blkCrest, hA]
  show TeleEq (evalTele m.M ψ (crestVal ps hs) (blkCtor p c j).2 ρ₀ (blkCrest p c j)) _
  rw [hcr, evalTele_congr_off hag₁ _ _ hres hocc, crestVal_eq_blockFrame hp hh,
    ← evalTele_erasedEq _ _ _ _ hE]
  exact teleEq_openDomE p.nP p.k ps hs crest _ crest [] (fun _ => by simp) (by simpa using
    hw.fvarsBelow) (by rw [stripPis_isSome_erasedEq _ hE]; exact hst)

/-! ## The crest's body under fitting fields -/

omit [SetTheory V] in
/-- Instantiating a spine headed by a free variable instantiates its arguments. -/
theorem getAppArgs_instantiate1_fvarHead {v : Expr} {k i : Nat} {ty : Expr} :
    ∀ (E : Expr), E.getAppFn = .fvar i ty →
      (E.instantiate1 v k).getAppFn = .fvar i ty ∧
        (E.instantiate1 v k).getAppArgs = E.getAppArgs.map (·.instantiate1 v k) := by
  intro E
  induction E with
  | app f a ihf _ =>
    intro h
    simp only [Expr.getAppFn] at h
    obtain ⟨h1, h2⟩ := ihf h
    simp only [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs, h1, h2, List.map_append,
      List.map_cons, List.map_nil, true_and]
  | fvar => intro h; simp_all [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs]
  | _ => intro h; simp [Expr.getAppFn] at h

/-- **The opened rest's arguments read as the telescope body's** under the field values, at a
frame holding the fields at their levels, when the body is headed by a free variable. -/
theorem openRestE_args_eval {M : Name → List Nat → V} {φ : Name → Nat} :
    ∀ (n : Nat) {e : Expr} {d : Nat} (σ : Nat → V) (fs : List V) {i : Nat} {ty : Expr},
      (e.stripPis n).isSome = true → Expr.fvarsBelow d e → fs.length = n →
      (∀ l, l < n → σ (d + l) = fs.getD l empty) → (piBody n e).getAppFn = .fvar i ty →
      (openRestE e d n).getAppArgs.map (fun x => evalF M φ x σ) =
        (piBody n e).getAppArgs.map (eval M φ σ (pushList fs ρ₀))
  | 0, e, d, σ, fs, i, ty, _, _, hl, _, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    rfl
  | n + 1, .forallE A B, d, σ, fs, i, ty, hs, hfb, hl, hσ, hh => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    obtain ⟨f, fs', rfl⟩ : ∃ f fs', fs = f :: fs' := by
      cases fs with
      | nil => simp at hl
      | cons f fs' => exact ⟨f, fs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hbB : Expr.fvarsBelow d B := hfb.2
    have hpb : piBody (n + 1) (.forallE A B) = piBody n B := rfl
    rw [hpb] at hh ⊢
    have hs' := Expr.stripPis_instantiate1_isSome (v := .fvar d A) n 0 hs
    have hpi := RulesS.piBody_instantiate1 (.fvar d A) n 0 hs
    rw [Nat.zero_add] at hpi
    obtain ⟨hh', hargs⟩ := getAppArgs_instantiate1_fvarHead (v := .fvar d A) (k := n) _ hh
    have ih := openRestE_args_eval (M := M) (φ := φ) n (e := B.instantiate1 (.fvar d A))
      (d := d + 1) σ fs' hs'
      (ConLeche.Expr.fvarsBelow_instantiate1 0 hbB) hl
      (fun l hl' => by
        have := hσ (l + 1) (by omega)
        rw [show d + (l + 1) = d + 1 + l by omega] at this
        simpa using this) (by rw [hpi]; exact hh')
    show (openRestE (B.instantiate1 (.fvar d A)) (d + 1) n).getAppArgs.map _ = _
    rw [ih, hpi, hargs, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    show eval M φ σ (pushList fs' ρ₀) (x.instantiate1 (.fvar d A) n) =
      eval M φ σ (pushList fs' (push f ρ₀)) x
    rw [eval_instantiate1 (by simp [Expr.looseBVarsBounded]), eval_fvar,
      show σ d = f by simpa using hσ 0 (by omega), ← hl,
      show fs'.length = 0 + fs'.length by simp, ← pushList_instE, instE_zero]
  | _ + 1, .bvar _, _, _, _, _, _, hs, _, _, _, _ | _ + 1, .fvar _ _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .sort _, _, _, _, _, _, hs, _, _, _, _ | _ + 1, .const _ _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .app _ _, _, _, _, _, _, hs, _, _, _, _ | _ + 1, .lam _ _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, _, hs, _, _, _, _ | _ + 1, .lit _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, hs, _, _, _, _ => by simp [Expr.stripPis] at hs

/-- **A graded type's body is a graded type along every fit.** -/
theorem WDTy_piBody_of_fit {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (k : Nat) {C : Expr} {ρ : Nat → V} {zs : List V},
    (C.stripPis k).isSome = true → WellDenotedTy M φ σ ρ C →
    FitsS (evalTele M φ σ k ρ C) zs → WellDenotedTy M φ σ (pushList zs ρ) (piBody k C)
  | 0, C, ρ, zs, _, hw, hfit => by
    cases zs with
    | nil => exact hw
    | cons _ _ => exact absurd hfit (by simp [evalTele, FitsS])
  | k + 1, .forallE A B, ρ, zs, hs, hw, hfit => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    cases zs with
    | nil => exact absurd hfit (by simp [evalTele, FitsS])
    | cons z zs' =>
      simp only [evalTele, FitsS_cons] at hfit
      obtain ⟨hw1, -⟩ := hw
      rw [WD_forallE] at hw1
      exact WDTy_piBody_of_fit k (ρ := push z ρ) hs ⟨hw1.2.2.1 z hfit.1, hw1.2.2.2 z hfit.1⟩
        hfit.2
  | _ + 1, .bvar _, _, _, hs, _, _ | _ + 1, .fvar _ _, _, _, hs, _, _
  | _ + 1, .sort _, _, _, hs, _, _ | _ + 1, .const _ _, _, _, hs, _, _
  | _ + 1, .app _ _, _, _, hs, _, _ | _ + 1, .lam _ _, _, _, hs, _, _
  | _ + 1, .letE _ _ _, _, _, hs, _, _ | _ + 1, .lit _, _, _, hs, _, _
  | _ + 1, .proj _ _ _, _, _, hs, _, _ => by simp [Expr.stripPis] at hs

/-- **An abstraction over a telescope, applied along a spine to something other than the point,
was applied to a fit** (each step a graph, never the point, so each argument lies in its
domain). -/
theorem fitsS_of_appList_lamTele : ∀ {n : Nat} (T : TeleS V n) (g : List V → V) (as : List V),
    as.length = n → SpineOk (lamTele T g) as → appList (lamTele T g) as ≠ pt → FitsS T as
  | _, .nil, _, as, hl, _, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    trivial
  | _, .cons A T, g, as, hl, hsp, hne => by
    obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
      cases as with
      | nil => simp at hl
      | cons a as' => exact ⟨a, as', rfl⟩
    obtain ⟨happ, hsp'⟩ := hsp
    have hne' : appList (SetTheory.app (lamTele (.cons A T) g) a) as' ≠ pt := hne
    have hlam : lamTele (.cons A T) g = lamV A fun a => lamTele (T a) fun as => g (a :: as) := rfl
    by_cases hpt : lamTele (.cons A T) g = pt
    · rw [hpt, app_pt, appList_pt] at hne'; exact absurd rfl hne'
    rw [hlam] at hpt happ hne' hsp'
    rw [lamV_eq_graph hpt] at happ
    obtain ⟨-, ha⟩ := appliesTo_graph.mp happ
    rw [app_lamV ha] at hne' hsp'
    exact ⟨ha, fitsS_of_appList_lamTele (T a) _ as' (by simpa using hl) hsp' hne'⟩

/-! ## The result indices -/

omit [SetTheory V] in
theorem piBody_erasedEq : ∀ (n : Nat) {a b : Expr}, Expr.ErasedEq a b →
    Expr.ErasedEq (piBody n a) (piBody n b)
  | 0, _, _, h => h
  | n + 1, a, b, h => by
    cases a <;> cases b <;> simp only [Expr.ErasedEq] at h <;> first
      | exact piBody_erasedEq n h.2
      | exact h
      | simp [piBody, Expr.ErasedEq] at h ⊢ <;> exact h

/-- Erasure-equal spines have arguments of equal values. -/
theorem args_eval_erasedEq {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : Nat → V} {a b : Expr} (h : Expr.ErasedEq a b) :
    a.getAppArgs.map (eval M φ σ ρ) = b.getAppArgs.map (eval M φ σ ρ) := by
  obtain ⟨-, hl, hx⟩ := erasedEq_getApp _ _ h
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases ha : a.getAppArgs[i]? with
  | none =>
    rw [List.getElem?_eq_none (by rw [← hl]; exact (List.getElem?_eq_none_iff.mp ha))]
  | some x =>
    obtain ⟨y, hy⟩ : ∃ y, b.getAppArgs[i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hl]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
    rw [hy]
    simp only [Option.map_some, Option.some.injEq]
    exact eval_erasedEq _ _ ρ (hx i x y ha hy)

omit [SetTheory V] in
theorem fvarsBelow_getAppArgs {d : Nat} :
    ∀ (e : Expr), Expr.fvarsBelow d e → ∀ x ∈ e.getAppArgs, Expr.fvarsBelow d x
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact fvarsBelow_getAppArgs f h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _, _, _, hx | .forallE _ _, _, _, hx | .letE _ _ _, _, _, hx | .lit _, _, _, hx
  | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

section ResIdx

variable {env env₁ : Env} {m : EnvModelS V env} {m₁ : EnvModelS V env₁}
  {p : BlockShape} {isorts : List (List Level)}

/-- **The datum's result indices are the walk crest's opened rest's arguments**, read at the
constructor frame holding the fields (`RootReadsS.res`). -/
theorem resIdx_eq_openRest (hag₁ : AgreeOff env₁ p.memberNames m.M m₁.M) {c j : Nat}
    {A crest : Expr} {ty : Expr}
    (hA : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type
      = some A)
    (hcf : (blkCtor p c j).1.type.hasFvar = false)
    (hres : A.constsResolve env₁ = true) (hocc : A.nestOcc p.memberNames 0 0 = false) (hst : (A.stripPis (blkCtor p c j).2).isSome = true)
    (hhd : (piBody (blkCtor p c j).2 A).getAppFn = .fvar (p.nP + c) ty)
    (hE : Expr.ErasedEq crest A) (hw : Expr.WScoped (p.nP + p.k) crest) (ψ : Name → Nat)
    {ps hs fs : List V} (hp : ps.length = p.nP) (hh : hs.length = p.k)
    (hfs : fs.length = (blkCtor p c j).2) :
    (BlockDataS.ofRun m.M p isorts).resIdx ψ c j ps hs fs =
      (openRestE crest (p.nP + p.k) (blkCtor p c j).2).getAppArgs.map
        (fun x => evalF m₁.M ψ x (blockFrame p.nP p.k ps hs fs)) := by
  have hcr : blkCrest p c j = A := by simp [blkCrest, hA]
  have hEb := piBody_erasedEq (blkCtor p c j).2 hE
  obtain ⟨hhd', -, -⟩ := erasedEq_getApp _ _ hEb
  rw [hhd] at hhd'
  obtain ⟨ty', hty'⟩ : ∃ ty', (piBody (blkCtor p c j).2 crest).getAppFn = .fvar (p.nP + c) ty' := by
    cases h : (piBody (blkCtor p c j).2 crest).getAppFn <;> rw [h] at hhd' <;>
      simp [Expr.ErasedEq] at hhd'
    exact ⟨_, by rw [hhd']⟩
  rw [openRestE_args_eval (M := m₁.M) (φ := ψ) (blkCtor p c j).2 (e := crest)
    (d := p.nP + p.k) _ fs (by rw [stripPis_isSome_erasedEq _ hE]; exact hst)
    (by simpa using hw.fvarsBelow) hfs (fun l hl => by
      unfold blockFrame
      simp [show ¬ (p.nP + p.k + l < p.nP) by omega, show ¬ (p.nP + p.k + l < p.nP + p.k) by omega])
    hty', args_eval_erasedEq hEb]
  show (blkIdxArgs p c j).map (eval m.M ψ (crestVal ps hs) (pushList fs ρ₀)) = _
  unfold blkIdxArgs
  rw [hcr]
  have hres' := constsResolve_getAppArgs _ (piBody_constsResolve (blkCtor p c j).2 hres)
  have hocc' := nestOcc_mkAppN_args _
    ((Expr.mkAppN_getApp (piBody (blkCtor p c j).2 A)).symm ▸ nestOcc_piBody _ hocc)
  have hfb : ∀ x ∈ (piBody (blkCtor p c j).2 A).getAppArgs, Expr.fvarsBelow (p.nP + p.k) x :=
    fvarsBelow_getAppArgs _ (RulesS.fvarsBelow_piBody _ (by
      have : Expr.WScoped (p.nP + p.k) A := by
        refine Expr.WScoped_of_leaves _ fun l hl => ?_
        obtain ⟨i, hi, rfl⟩ := ConLeche.fvarLeaves_nestCanonCrest hcf hA l hl
        exact ⟨by simpa [BlockShape.memberNames, BlockShape.k] using hi, by simp [Expr.WScoped]⟩
      exact this.fvarsBelow))
  refine List.map_congr_left fun x hx => ?_
  rw [eval_congr_off hag₁ _ (hres' x hx) (hocc' x hx), crestVal_eq_blockFrame hp hh]
  refine eval_congr_σ (fun l hl => ?_) _ (hfb x hx)
  unfold blockFrame
  by_cases h1 : l < p.nP
  · simp [h1]
  · simp [h1, hl]

/-- **The result indices fit the member's index telescope** at every tuple of the space, under
fields fitting at its holes: the crest is a graded type at the hole frame, so its body — the
hole applied to the result indices — is a type under the fields, and a hole applied along a
spine to something other than the point was applied to a fit (`fitsS_of_appList_lamTele`). -/
theorem resIdxFit_at (hag₁ : AgreeOff env₁ p.memberNames m.M m₁.M) {c j : Nat}
    {A crest : Expr} {ty : Expr} (hc : c < p.k)
    (hA : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type
      = some A)
    (hres : A.constsResolve env₁ = true) (hocc : A.nestOcc p.memberNames 0 0 = false) (hst : (A.stripPis (blkCtor p c j).2).isSome = true)
    (hhd : (piBody (blkCtor p c j).2 A).getAppFn = .fvar (p.nP + c) ty)
    (hlen : (piBody (blkCtor p c j).2 A).getAppArgs.length = (blkMem p c).nIdx)
    (hE : Expr.ErasedEq crest A) (ψ : Name → Nat) {ps : List V} (hp : ps.length = p.nP)
    (hdom : FrameDomS m₁.M ψ (holeFramesS (BlockDataS.ofRun m.M p isorts) ψ ps) crest)
    {X : Nat → V}
    (hX : InTupleSpace ((BlockDataS.ofRun m.M p isorts).w ψ) p.k
      ((BlockDataS.ofRun m.M p isorts).toLfp.idx ψ ps) X)
    (fs : List V)
    (hfs : FitsS ((BlockDataS.ofRun m.M p isorts).fields ψ c j ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X)) fs) :
    FitsS ((BlockDataS.ofRun m.M p isorts).ids c ψ ps)
      ((BlockDataS.ofRun m.M p isorts).resIdx ψ c j ps
        ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) fs) := by
  have hcr : blkCrest p c j = A := by simp [blkCrest, hA]
  let hs := (BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X
  have hh : hs.length = p.k := LfpDatumS.holes_length _ _ _
  let σ := blockFrame p.nP p.k ps hs []
  have hgr := (hdom σ ⟨X, hX, rfl⟩).2
  -- the fields, at the crest
  have hfs' : FitsS (evalTele m₁.M ψ σ (blkCtor p c j).2 ρ₀ crest) fs := by
    have : (BlockDataS.ofRun m.M p isorts).fields ψ c j ps hs =
        evalTele m.M ψ (crestVal ps hs) (blkCtor p c j).2 ρ₀ A := by
      rw [← hcr]; rfl
    rw [this, evalTele_congr_off hag₁ _ _ hres hocc, crestVal_eq_blockFrame hp hh,
      ← evalTele_erasedEq _ _ _ _ hE] at hfs
    exact hfs
  have hbody := WDTy_piBody_of_fit _ (by rw [stripPis_isSome_erasedEq _ hE]; exact hst) hgr hfs'
  -- the body's head
  have hEb := piBody_erasedEq (blkCtor p c j).2 hE
  obtain ⟨hhd', hlenE, -⟩ := erasedEq_getApp _ _ hEb
  rw [hhd] at hhd'
  obtain ⟨ty', hty'⟩ : ∃ ty', (piBody (blkCtor p c j).2 crest).getAppFn = .fvar (p.nP + c) ty' := by
    cases h : (piBody (blkCtor p c j).2 crest).getAppFn <;> rw [h] at hhd' <;>
      simp [Expr.ErasedEq] at hhd'
    exact ⟨_, by rw [hhd']⟩
  rw [← Expr.mkAppN_getApp (piBody (blkCtor p c j).2 crest), hty'] at hbody
  obtain ⟨hwd, hty⟩ := hbody
  obtain ⟨-, -, hsp⟩ := (WD_mkAppN_iff _ _).mp hwd
  rw [eval_mkAppN_appList] at hty
  rw [eval_fvar] at hsp hty
  have hσc : σ (p.nP + c) = (BlockDataS.ofRun m.M p isorts).toLfp.holeVal ψ ps X c := by
    show blockFrame p.nP p.k ps hs [] (p.nP + c) = _
    rw [blockFrame_hole (by omega) (by omega), Nat.add_sub_cancel_left,
      LfpDatumS.holes_getD (show c < (BlockDataS.ofRun m.M p isorts).toLfp.k from hc)]
  rw [hσc] at hsp hty
  -- the result indices are the body's arguments
  have hrI : (BlockDataS.ofRun m.M p isorts).resIdx ψ c j ps hs fs =
      (piBody (blkCtor p c j).2 crest).getAppArgs.map (eval m₁.M ψ σ (pushList fs ρ₀)) := by
    have hres' := constsResolve_getAppArgs _ (piBody_constsResolve (blkCtor p c j).2 hres)
    have hocc' := nestOcc_mkAppN_args _
      ((Expr.mkAppN_getApp (piBody (blkCtor p c j).2 A)).symm ▸ nestOcc_piBody _ hocc)
    rw [args_eval_erasedEq hEb]
    show (blkIdxArgs p c j).map (eval m.M ψ (crestVal ps hs) (pushList fs ρ₀)) = _
    unfold blkIdxArgs
    rw [hcr]
    refine List.map_congr_left fun x hx => ?_
    rw [eval_congr_off hag₁ _ (hres' x hx) (hocc' x hx), crestVal_eq_blockFrame hp hh]
  show FitsS _ ((BlockDataS.ofRun m.M p isorts).resIdx ψ c j ps hs fs)
  rw [hrI]
  exact fitsS_of_appList_lamTele _ _ _ (by rw [List.length_map, hlenE, hlen]; rfl) hsp
    hty.ne_pt

end ResIdx

/-! ## The constructors' run, positionally -/

omit [SetTheory V] in
/-- **Constructor `j` of member `c`, as checked** (`BlockCtorsRun`): its constant check at the
formers' environment, its result shape, and its concrete opening (parameters at `0 ..< nP`,
fields at `nP ..< nP + nF`) ending in member `c` at the parameter variables and its result
indices; its parameter domains definitionally member `c`'s. -/
theorem ctorRun_at {env₁ : Env} {p : BlockShape} {sortsss : List (List (List Level))}
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) :
    ConLeche.checkConstantVal (pureOps .verified) env₁ (blkCtor p c j).1 = .ok () ∧
    (∃ bs es, (blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)
      = some (bs, Expr.mkAppN (.const (p.memberNames.getD c .anonymous) (p.lps.map .param))
          (ConLeche.structPsAt (blkCtor p c j).2 p.nP ++ es))) ∧
    ∃ (fvsP : List Expr) (crest₀ : Expr) (tfvs : List Expr) (trest : Expr) (xFvs idxArgs : List Expr),
      openPisAtFvars p.nP (blkCtor p c j).1.type 0 = some (fvsP, crest₀) ∧
      openPisAtFvars p.nP (blkMem p c).cvT.type 0 = some (tfvs, trest) ∧
      (∀ i, i < p.nP → ∃ a b, fvsP[i]? = some a ∧ tfvs[i]? = some b ∧
        ConLeche.isDefEqCore .verified false env₁ i a.fvarTypeD b.fvarTypeD = .ok true) ∧
      openPisAtFvars (blkCtor p c j).2 crest₀ p.nP = some (xFvs, Expr.mkAppN
        (.const (p.memberNames.getD c .anonymous) (p.lps.map .param)) (fvsP ++ idxArgs)) ∧
      idxArgs.length = (blkMem p c).nIdx := by
  obtain ⟨-, hall⟩ := hctors
  obtain ⟨sortss, -, hS⟩ := hall c (blkMem p c) (blkMem_getElem? hc)
  obtain ⟨-, -, hS⟩ := hS
  obtain ⟨-, sorts, -, ⟨⟨-, hcc⟩, ⟨bs, es, hst, -⟩, fvsP, crest₀, tfvs, trest, xFvs, idxArgs,
    hop, hopT, hdoms, hopF, hlen, -⟩⟩ := hS j _ _ (blkCtor_getElem? hj) (blkCtor_getElem? hj)
  have hT : (blkMem p c).cvT.name = p.memberNames.getD c .anonymous := (memberNames_getD hc).symm
  rw [hT] at hst hopF
  refine ⟨hcc, ⟨bs, es, hst⟩, fvsP, crest₀, tfvs, trest, xFvs, idxArgs, hop, hopT, fun i hi => ?_,
    hopF, hlen⟩
  obtain ⟨a, b, ha, hb, hd⟩ := ConLeche.checkStructDomsAt_inv hdoms i hi
  rw [List.getElem?_map] at hb
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨a, b', ha, hb', by rw [Nat.zero_add] at hd; exact hd⟩

omit [SetTheory V] in
theorem allLevelParamsDefined_replaceApps {ps : List Name} {f : Name → List Level → Option Expr}
    {b n : Nat} (hf : ∀ c us h, f c us = some h → h.allLevelParamsDefined ps = true) :
    ∀ (e : Expr), e.allLevelParamsDefined ps = true →
      (e.replaceApps f b n).allLevelParamsDefined ps = true := by
  intro e
  induction e with
  | app a x iha ihx =>
    intro h
    rw [Expr.replaceApps_app]
    split
    · next _ hh => obtain ⟨c, us, hc⟩ := Expr.appHole?_some hh; exact hf c us _ hc
    · simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihx h.2⟩
  | const c us =>
    intro h
    rw [Expr.replaceApps_const]
    split
    · next _ hh => obtain ⟨c, us, hc⟩ := Expr.appHole?_some hh; exact hf c us _ hc
    · exact h
  | lam t body iht ihb =>
    intro h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t body iht ihb =>
    intro h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v body iht ihv ihb =>
    intro h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i x ih =>
    intro h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined] at h ⊢
    exact ih h
  | bvar | fvar | sort | lit => intro h; simpa [Expr.replaceApps] using h

omit [SetTheory V] in
theorem allLevelParamsDefined_instPisWith {ps : List Name} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, ∃ d ty, a = .fvar d ty ∧
      ty.allLevelParamsDefined ps = true) → e.allLevelParamsDefined ps = true →
      instPisWith as e = some r → r.allLevelParamsDefined ps = true
  | [], e, r, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, .forallE t b, r, has, he, h => by
    have h' : instPisWith as (b.instantiate1 a) = some r := h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    obtain ⟨d, ty, rfl, hty⟩ := has a List.mem_cons_self
    exact allLevelParamsDefined_instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
      (ConLeche.Expr.allLevelParamsDefined_instantiate1 hty 0 he.2) h'
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by simp [instPisWith] at h

omit [SetTheory V] in
/-- **A canonical crest reads only the stored type's level parameters.** -/
theorem nestCanonCrest_allLevelParamsDefined {ps names : List Name} {us : List Level} {n : Nat}
    {ty A : Expr} (he : ty.allLevelParamsDefined ps = true)
    (hA : ConLeche.nestCanonCrest names us n ty = some A) : A.allLevelParamsDefined ps = true := by
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine allLevelParamsDefined_replaceApps (fun c us' r hr => ?_) _
    (allLevelParamsDefined_instPisWith (fun x hx => ?_) he ht)
  · obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hr
    simp [Expr.allLevelParamsDefined, Level.allParamsDefined]
  · simp only [ConLeche.nestPhs, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨i, _, rfl, by simp [Expr.allLevelParamsDefined, Level.allParamsDefined]⟩

/-! ## The fields along the root relation -/

theorem TeleIn.of_teleEq {w : Nat} : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' →
    TeleIn w T → TeleIn w T'
  | _, .nil, .nil, _, _ => trivial
  | _, .cons _ _, .cons _ _, he, h => by
    obtain ⟨hA, hB⟩ := TeleEq_cons.mp he
    subst hA
    exact ⟨h.1, fun a ha => TeleIn.of_teleEq (hB a ha) (h.2 a ha)⟩

/-- **A flat telescope small in a universe**: each domain, at a fit of the earlier ones, lies
in it. -/
theorem teleOfDom_dom_mem {w : Nat} {D : Nat → List V → List V → V} {hs : List V} :
    ∀ (xs : List V) {l n : Nat} {pre : List V}, TeleIn w (teleOfDom D hs l n pre) →
      xs.length < n → (∀ i, i < xs.length → xs.getD i empty ∈ˢ D (l + i) (pre ++ xs.take i) hs) →
      D (l + xs.length) (pre ++ xs) hs ∈ˢ (univ w : V)
  | [], l, n + 1, pre, h, _, _ => by simpa [teleOfDom] using h.1
  | x :: xs, l, n + 1, pre, h, hl, hx => by
    have hx0 : x ∈ˢ D l pre hs := by simpa using hx 0 (by simp)
    have := teleOfDom_dom_mem xs (l := l + 1) (n := n) (pre := pre ++ [x]) (h.2 x hx0)
      (by simp at hl; omega) (fun i hi => by
        have := hx (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this
  | _, _, 0, _, _, hl, _ => absurd hl (Nat.not_lt_zero _)

/-- **A frame under fields, from the left**: `underTeleF` relates a frame of the relation with
the fields set at their levels, each in its domain at the earlier ones. -/
theorem underTeleF_left (Dom : Nat → (Nat → V) → V) (base : Nat) :
    ∀ (m l : Nat) (R : FrameRelS V) (σ σ' : Nat → V), underTeleF Dom base l m R σ σ' →
      ∃ τ τ' xs, R τ τ' ∧ xs.length = m ∧ σ = RulesS.setFList τ (base + l) xs ∧
        ∀ i, i < m → xs.getD i empty ∈ˢ Dom (l + i) (RulesS.setFList τ (base + l) (xs.take i))
  | 0, l, R, σ, σ', h => ⟨σ, σ', [], h, rfl, (RulesS.setFList_nil _ _).symm,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, l, R, σ, σ', h => by
    obtain ⟨τ1, τ1', xs, ⟨x, τ, τ', rfl, rfl, hR, hx, -⟩, hl, rfl, hmem⟩ :=
      underTeleF_left Dom base m (l + 1) _ σ σ' h
    refine ⟨τ, τ', x :: xs, hR, by simp [hl], ?_, fun i hi => ?_⟩
    · rw [RulesS.setFList_cons, Nat.add_assoc]
    · cases i with
      | zero => simpa [RulesS.setFList_nil] using hx
      | succ i =>
        have := hmem i (by omega)
        rw [List.take_succ_cons, RulesS.setFList_cons, show l + (i + 1) = l + 1 + i by omega]
        simpa [Nat.add_assoc] using this

theorem setFList_blockFrame (nP k : Nat) (ps hs : List V) :
    ∀ (xs pre : List V), RulesS.setFList (blockFrame nP k ps hs pre) (nP + k + pre.length) xs =
      blockFrame nP k ps hs (pre ++ xs)
  | [], pre => by simp [RulesS.setFList_nil]
  | x :: xs, pre => by
    rw [RulesS.setFList_cons, blockFrame_snoc,
      show nP + k + pre.length + 1 = nP + k + (pre ++ [x]).length by simp; omega,
      setFList_blockFrame nP k ps hs xs (pre ++ [x])]
    simp

/-- **The fields are small along the root relation** (`RootReadsS.small`, the `hsm` of
`memberCtorD_teleAccF`), where they are small at the holes of every tuple of the space and read
as the crest's opened domains there. -/
theorem fieldsSmall {D : LfpDatumS V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (Dom : Nat → (Nat → V) → V)
    (hT : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X →
      TeleEq (D.fields ψ c j ps (D.holes ψ ps X))
        (teleOfDom (fun l pre hs => Dom l (blockFrame D.nP D.k ps hs pre)) (D.holes ψ ps X) 0
          (D.nF c j) []))
    (hF : D.w ψ ≠ 0 → ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X →
      TeleIn (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X))) :
    ∀ m, m < D.nF c j → ∀ σ σ₀,
      underTeleF Dom (D.nP + D.k) 0 m (liftRel D.nP D.k ps [] (D.accRel ψ ps)) σ σ₀ →
      SmallAtS (D.w ψ) (Dom m σ) := by
  intro m hm σ σ₀ h hw
  obtain ⟨τ, τ', xs, ⟨hs, hs', ⟨X, Y, hX, -, rfl, -⟩, rfl, -⟩, hl, rfl, hmem⟩ :=
    underTeleF_left Dom (D.nP + D.k) m 0 _ σ σ₀ h
  have hT' := TeleIn.of_teleEq (hT X hX) (hF hw X hX)
  have hb : ∀ ys : List V, RulesS.setFList (blockFrame D.nP D.k ps (D.holes ψ ps X) [])
      (D.nP + D.k + 0) ys = blockFrame D.nP D.k ps (D.holes ψ ps X) ys := fun ys => by
    simpa using setFList_blockFrame D.nP D.k ps (D.holes ψ ps X) ys []
  have := teleOfDom_dom_mem (D := fun l pre hs => Dom l (blockFrame D.nP D.k ps hs pre))
    (hs := D.holes ψ ps X) xs (l := 0) (pre := []) hT' (by omega) (fun i hi => by
      have := hmem i (by omega)
      rw [hb] at this
      simpa using this)
  rw [hb]
  rw [hl] at this
  exact mem_tg_of_mem_univ (by simpa using this)

/-! ## The fields are small: the normal form's sort check, read through the walk's outputs -/

section FieldsOk

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The frames of the walk under its first `i` fields**: the input frames, extended by each
opened domain in turn (the frames `OutTeleS` reads its `i`-th output at). -/
@[expose] def chainS (M : Name → List Nat → V) (φ : Name → Nat) :
    Expr → Nat → ((Nat → V) → Prop) → Nat → (Nat → V) → Prop
  | _, _, P, 0 => P
  | .forallE A B, d, P, i + 1 =>
    chainS M φ (B.instantiate1 (.fvar d A)) (d + 1) (underDom P d (evalF M φ A)) i
  | _, _, P, _ + 1 => P

/-- **`OutTeleS`, field by field**: the `i`-th output is closed, scoped at its level, and reads
as the `i`-th opened domain at the frames under the first `i` fields. -/
theorem outTele_flat {ctx : NestCtx} {prog : List ConLeche.NestHole} :
    ∀ (ks : List NestFieldKind) (nds : List Expr) (e : Expr) (d : Nat) (P : (Nat → V) → Prop),
      OutTeleS M φ ctx prog ks nds d P e →
      ∀ i nd, nds[i]? = some nd → nd.looseBVarsBounded 0 = true ∧ Expr.WScoped (d + i) nd ∧
        ∀ σ, chainS M φ e d P i σ → evalF M φ nd σ = evalF M φ (openDomE e d i) σ
  | [], [], _, _, _, _, i, nd, h => by simp at h
  | k :: ks, nd₀ :: nds, .forallE A B, d, P, h, i, nd, hnd => by
    obtain ⟨⟨hb, hw, -, hev⟩, hrest⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hnd
      subst hnd
      exact ⟨hb, by simpa using hw, fun σ hσ => hev σ hσ⟩
    | succ i =>
      obtain ⟨h1, h2, h3⟩ := outTele_flat ks nds _ (d + 1) _ hrest i nd (by simpa using hnd)
      exact ⟨h1, by rw [show d + (i + 1) = d + 1 + i by omega]; exact h2, fun σ hσ => h3 σ hσ⟩
  | [], _ :: _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, h, _, _, _ => by
    cases ‹Expr› <;> exact h.elim
  | _ :: _, _ :: _, .bvar _, _, _, h, _, _, _ | _ :: _, _ :: _, .fvar _ _, _, _, h, _, _, _
  | _ :: _, _ :: _, .sort _, _, _, h, _, _, _ | _ :: _, _ :: _, .const _ _, _, _, h, _, _, _
  | _ :: _, _ :: _, .app _ _, _, _, h, _, _, _ | _ :: _, _ :: _, .lam _ _, _, _, h, _, _, _
  | _ :: _, _ :: _, .letE _ _ _, _, _, h, _, _, _ | _ :: _, _ :: _, .lit _, _, _, h, _, _, _
  | _ :: _, _ :: _, .proj _ _ _, _, _, h, _, _, _ => h.elim

/-- **A constructor frame holding a fit of the opened domains lies under the fields.** -/
theorem chainS_blockFrame {nP k : Nat} {ps hs : List V} :
    ∀ (xs : List V) (n : Nat) (e : Expr) (pre : List V) (P : (Nat → V) → Prop),
      P (blockFrame nP k ps hs pre) → xs.length ≤ n → (e.stripPis n).isSome = true →
      (∀ i, i < xs.length → xs.getD i empty ∈ˢ
        evalF M φ (openDomE e (nP + k + pre.length) i) (blockFrame nP k ps hs (pre ++ xs.take i))) →
      chainS M φ e (nP + k + pre.length) P xs.length (blockFrame nP k ps hs (pre ++ xs))
  | [], _, _, pre, P, hP, _, _, _ => by simpa [chainS] using hP
  | x :: xs, n, e, pre, P, hP, hl, hst, hfit => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
    match e, hst with
    | .forallE A B, hst =>
      simp only [Expr.stripPis, Option.isSome_map] at hst
      have hx : x ∈ˢ evalF M φ A (blockFrame nP k ps hs pre) := by
        simpa [openDomE] using hfit 0 (by simp)
      have hP' : underDom P (nP + k + pre.length) (evalF M φ A)
          (blockFrame nP k ps hs (pre ++ [x])) :=
        ⟨_, x, (blockFrame_snoc nP k ps hs pre x).symm, hP, hx⟩
      have := chainS_blockFrame xs n' (B.instantiate1 (.fvar (nP + k + pre.length) A))
        (pre ++ [x]) _ hP' (by simp at hl; omega) (Expr.stripPis_instantiate1_isSome n' 0 hst)
        (fun i hi => by
          have := hfit (i + 1) (by simp; omega)
          simp only [openDomE, List.take_succ_cons, List.getD_cons_succ] at this
          simpa [Nat.add_assoc] using this)
      simp only [List.length_cons, chainS]
      simpa [Nat.add_assoc] using this

/-- A flat telescope whose domains lie in a universe along every fit is small there. -/
theorem teleIn_teleOfDom {w : Nat} {D : Nat → List V → List V → V} {hs : List V} :
    ∀ (n l : Nat) (pre : List V),
      (∀ xs : List V, xs.length < n →
        (∀ i, i < xs.length → xs.getD i empty ∈ˢ D (l + i) (pre ++ xs.take i) hs) →
        D (l + xs.length) (pre ++ xs) hs ∈ˢ (univ w : V)) →
      TeleIn w (teleOfDom D hs l n pre)
  | 0, _, _, _ => trivial
  | n + 1, l, pre, h => by
    refine ⟨by simpa using h [] (by simp) (fun i hi => absurd hi (by simp)), fun a ha => ?_⟩
    refine teleIn_teleOfDom n (l + 1) (pre ++ [a]) fun xs hl hfit => ?_
    have := h (a :: xs) (by simp; omega) (fun i hi => by
      cases i with
      | zero => simpa using ha
      | succ i =>
        have := hfit i (by simp at hi; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

omit [SetTheory V] in
/-- A sort whose value at some assignment is not `0` is not literally `Prop`. -/
theorem isEquiv_zero_false_of_ne {s : Level} {ψ : Name → Nat} (hw0 : s.eval ψ ≠ 0) :
    (Level.isEquiv s .zero == some true) = false := by
  cases h : Level.isEquiv s .zero with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => exact absurd ((Level.isEquiv_sound h ψ).trans rfl) hw0

/-- **The fields are small, from the normal form's sort check** (the clause's `fieldsOk`): every
field of the walk's normal form `tyN` (its opened domain `D`) is inferred into a sort below the
block's at the holes' context, and reads — the walk's outputs, `OutTeleS` — as the crest's
opened domain at the frames under the earlier fields; so at every fit of the crest's domains
each domain lies in the block's universe.  `tyN`'s frame and leaves and the result's closedness
are the walk's syntactic outputs. -/
theorem fieldsTeleIn_of_walk {env₁ : Env} (m₁ : EnvModelS V env₁) (hoff₁ : OffBase env₁ m₁.M)
    {ψ : Name → Nat} {ctx : NestCtx} {ks : List NestFieldKind} {nds : List Expr}
    {C tyN cur : Expr} {nP k nF : Nat} {s : Level} {sorts : List Level}
    {ps hs : List V} {P : (Nat → V) → Prop}
    (hfrC : Frame (nP + k) C) (hstC : (C.stripPis nF).isSome = true)
    (hP0 : P (blockFrame nP k ps hs [])) (hσC : FvarsOk m₁.M ψ (blockFrame nP k ps hs []) C)
    (hout : OutTeleS m₁.M ψ ctx [] ks nds (nP + k) P C) (hlenN : nds.length = nF)
    (htyN : tyN = ConLeche.closeTelescope nds (nP + k) cur)
    (hfrN : Frame (nP + k) tyN) (hsubN : LeavesSub tyN C) (hcur : cur.looseBVarsBounded 0 = true)
    {xq : List Expr × Expr} (hxq : openPisAtFvars nF tyN (nP + k) = some xq)
    (hsorts : ConLeche.FieldSorts .verified env₁ (Level.isEquiv s .zero == some true) false s
      (nP + k) xq.1 [] nF sorts)
    (hisP : (Level.isEquiv s .zero == some true) = false) :
    TeleIn (s.eval ψ) (teleOfDom (fun l pre hs => evalF m₁.M ψ (openDomE C (nP + k) l)
      (blockFrame nP k ps hs pre)) hs 0 nF []) := by
  have hflat := outTele_flat (M := m₁.M) (φ := ψ) ks nds C (nP + k) P hout
  -- the normal form's opened domains are the outputs, up to annotations
  obtain ⟨xs', rest', hop', -, hdomE⟩ := open_of_erasedEq_closeTelescope nds (nP + k) cur tyN
    (fun nd hnd => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hnd
      exact (hflat i nd hi).1) hcur (by rw [htyN]; exact Expr.ErasedEq.rfl _)
  rw [hlenN, hxq] at hop'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hop').symm
  obtain ⟨hlx, hvx⟩ := openPisAtFvars_vars nF hxq
  have hwx := (ConLeche.openPisAtFvars_WScoped nF tyN (nP + k) hxq hfrN.1).1
  have hbx := (ConLeche.Verify.openPisAtFvars_bounded nF hxq hfrN.2.1).2
  -- the frames
  let fr : List V → Nat → V := fun xs => blockFrame nP k ps hs xs
  let Fit : List V → Prop := fun xs => ∀ i, i < xs.length →
    xs.getD i empty ∈ˢ evalF m₁.M ψ (openDomE C (nP + k) i) (fr (xs.take i))
  have hagr : ∀ (xs : List V) (l : Nat), l ≤ xs.length → ∀ q, q < nP + k + l →
      fr xs q = fr (xs.take l) q := by
    intro xs l hl q hq
    show blockFrame nP k ps hs xs q = blockFrame nP k ps hs (xs.take l) q
    unfold blockFrame
    by_cases h1 : q < nP
    · simp [h1]
    by_cases h2 : q < nP + k
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt
        (by omega)]
  -- THE INDUCTION over the fields
  have key : ∀ l, l < nF → ∀ xs : List V, xs.length = l → Fit xs →
      ∃ D, xq.1[l]? = some (.fvar (nP + k + l) D) ∧ Expr.WScoped (nP + k + l) D ∧
        FvarsOk m₁.M ψ (fr xs) D ∧ WellDenotedTy m₁.M ψ (fr xs) ρ₀ D ∧
        eval m₁.M ψ (fr xs) ρ₀ D ∈ˢ (univ (s.eval ψ) : V) ∧
        eval m₁.M ψ (fr xs) ρ₀ D = evalF m₁.M ψ (openDomE C (nP + k) l) (fr xs) := by
    intro l
    induction l using Nat.strongRecOn with
    | _ l ih =>
    intro hl xs hxl hfit
    obtain ⟨fv, ty, u, hfv, -, hinf, hens, hle, -⟩ := hsorts.2 l hl
    obtain ⟨D, rfl⟩ := hvx l fv hfv
    have hwD : Expr.WScoped (nP + k + l) D := by
      have := hwx _ (List.mem_of_getElem? hfv)
      simp only [Expr.WScoped] at this
      exact this.2
    have hbD : D.looseBVarsBounded 0 = true := hbx _ (List.mem_of_getElem? hfv)
    -- its leaves: the crest's, or earlier openers
    have hleaf : ∀ q ∈ D.fvarLeaves, q ∈ C.fvarLeaves ∨ ∃ l', l' < l ∧
        xq.1[l']? = some (.fvar q.1 q.2) ∧ q.1 = nP + k + l' := by
      intro q hq
      have hq' : q ∈ (Expr.fvar (nP + k + l) D).fvarLeaves := by
        simp [Expr.fvarLeaves, hq]
      rcases ConLeche.Verify.openPisAtFvars_leaves nF hxq q
          (Or.inr ⟨_, List.mem_of_getElem? hfv, hq'⟩) with h | h
      · exact Or.inl (hsubN q h)
      · obtain ⟨l', hl'⟩ := List.getElem?_of_mem h
        obtain ⟨ty', hty'⟩ := hvx l' _ hl'
        simp only [Expr.fvar.injEq] at hty'
        have hlt := (Expr.WScoped_leaves D hwD q hq).1
        exact Or.inr ⟨l', by omega, hl', hty'.1⟩
    have hfrD : Frame (nP + k + l) D := ⟨hwD, hbD, fun q hq => by
      rcases hleaf q hq with h | ⟨l', -, hl', -⟩
      · exact hfrC.2.2 q h
      · exact hbx _ (List.mem_of_getElem? hl')⟩
    have hσD : FvarsOk m₁.M ψ (fr xs) D := by
      intro q hq
      rcases hleaf q hq with h | ⟨l', hl', hq', hqi⟩
      · exact RulesS.FvarsOk.congr_below (fun z hz => hagr xs 0 (by omega) z (by omega)) hfrC.1 hσC q h
      · obtain ⟨D', hD', hwD', hσD', hTD', -, hevD'⟩ :=
          ih l' hl' (by omega) (xs.take l') (by simp; omega) (fun i hi => by
            have := hfit i (by simp at hi; omega)
            simp only [List.length_take] at hi
            rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
              ← List.getD_eq_getElem?_getD, List.take_take, Nat.min_eq_left (by omega)])
        rw [hq'] at hD'
        obtain ⟨q1, q2⟩ := q
        obtain ⟨rfl, rfl⟩ : q1 = nP + k + l' ∧ q2 = D' := by
          simpa using (Option.some.inj hD')
        have hag : ∀ z, z < nP + k + l' → fr (xs.take l') z = fr xs z :=
          fun z hz => (hagr xs l' (by omega) z hz).symm
        have hfb := hwD'.fvarsBelow
        refine ⟨?_, (WD_congr_σ hag _ hfb).mp hTD'.1, by
          rw [← eval_congr_σ hag _ hfb]; exact hTD'.2⟩
        show fr xs (nP + k + l') ∈ˢ _
        rw [← eval_congr_σ hag _ hfb, hevD']
        have hx := hfit l' (by omega)
        have hfrq : fr xs (nP + k + l') = xs.getD l' empty := by
          show blockFrame nP k ps hs xs (nP + k + l') = _
          unfold blockFrame
          simp [show ¬ (nP + k + l' < nP) by omega, show ¬ (nP + k + l' < nP + k) by omega]
        rw [hfrq]; exact hx
    obtain ⟨hwdD, hmD⟩ := sortRowAt (harvestClaims m₁ hoff₁ ψ) m₁.wf hinf hens hfrD _ hσD
    have hmD' : eval m₁.M ψ (fr xs) ρ₀ D ∈ˢ (univ (s.eval ψ) : V) :=
      univ_mono (Level.leq_sound (hle hisP) ψ) _ hmD
    -- the domain is the output's, which is the crest's
    obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hE := hdomE l _ nd hfv hnd
    have hchain : chainS m₁.M ψ C (nP + k) P l (fr xs) := by
      have := chainS_blockFrame (M := m₁.M) (φ := ψ) xs nF C [] P hP0 (by omega) hstC
        (fun i hi => by simpa using hfit i hi)
      simpa [hxl] using this
    have hev := (hflat l nd hnd).2.2 _ hchain
    refine ⟨D, hfv, hwD, hσD, ⟨hwdD, IsTy_of_mem_univ hmD'⟩, hmD', ?_⟩
    rw [show eval m₁.M ψ (fr xs) ρ₀ D = eval m₁.M ψ (fr xs) ρ₀ nd from eval_erasedEq _ _ _ hE]
    exact hev
  refine teleIn_teleOfDom nF 0 [] fun xs hl hfit => ?_
  obtain ⟨D, -, -, -, -, hm, hev⟩ := key xs.length hl xs rfl (fun i hi => by
    simpa using hfit i hi)
  simp only [Nat.zero_add, List.nil_append]
  rw [← hev]; exact hm

end FieldsOk

/-! ## At the run -/

section Run

variable {env env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState}

/-- **The walk's syntactic outputs at the root**, what the constructors' lane reads of the
accessibility lane's walk (`rootWalk_outTele`, plus the normal form's scope): each member
constructor's normal form is its outputs closed over the result, framed at the holes' context
with leaves among the crest's, the result closed, one output per field, and the outputs read as
the opened crest's domains at any frames where the crest is a placed, graded type. -/
@[expose] def RootOutS (m₁ : EnvModelS V env₁) (p : BlockShape) (kinds : List (List (List NestFieldKind)))
    (nfs : List (List Expr)) : Prop :=
  ∀ (ψ : Name → Nat) (c : Nat), c < p.k → ∀ j, j < (blkMem p c).ctors.length →
    ∃ nds cur, (nfs.getD c []).getD j default = ConLeche.closeTelescope nds (p.nP + p.k) cur ∧
      nds.length = (blkCtor p c j).2 ∧ cur.looseBVarsBounded 0 = true ∧
      Frame (p.nP + p.k) ((nfs.getD c []).getD j default) ∧
      LeavesSub ((nfs.getD c []).getD j default) (rootCrest p env₁ c j) ∧
      ∀ {P : (Nat → V) → Prop}, FrameDomS m₁.M ψ P (rootCrest p env₁ c j) →
        OutTeleS m₁.M ψ (rootCtx p env₁) [] ((kinds.getD c []).getD j []) nds
          (p.nP + p.k) P (rootCrest p env₁ c j)

/-- The constructors' run per constructor, at the run's pieces: the crest's syntax (the
canonical crest, its shape, the walk crest re-annotated) and its typing. -/
theorem rootCtor_facts
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) :
    ∃ A ty, ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type
        = some A ∧ blkCrest p c j = A ∧
      A.nestOcc p.memberNames 0 0 = false ∧ (A.stripPis (blkCtor p c j).2).isSome = true ∧
      (piBody (blkCtor p c j).2 A).getAppFn = .fvar (p.nP + c) ty ∧
      (piBody (blkCtor p c j).2 A).getAppArgs.length = (blkMem p c).nIdx ∧
      Expr.ErasedEq (rootCrest p env₁ c j) A ∧ Frame (p.nP + p.k) (rootCrest p env₁ c j) ∧
      (∃ ty u, (pureOps .verified).inferType env₁ (p.nP + p.k) (rootCrest p env₁ c j) = .ok ty ∧
        (pureOps .verified).ensureSort env₁ (p.nP + p.k) ty = .ok u) ∧
      (∃ rest, openPisAtFvars p.nP (blkMem p 0).cvT.type 0 = some (rootFvs p, rest)) ∧
      ConLeche.nestHoles (p.nestCtx (rootFvs p) env₁.find?) = some (rootHoles p env₁) ∧
      ConLeche.nestCrest p.memberNames (p.lps.map .param) (rootFvs p) (rootHoles p env₁)
        (blkCtor p c j).1.type = some (rootCrest p env₁ c j) := by
  obtain ⟨hro, hho, hall, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨ts, hcr, -, ⟨ty, u, hinf, hsort⟩, -, -, ⟨A, hA, hocc⟩, -⟩ := hall c hc j hj
  have hhi := rootCtx_hiAt p env₁
  rw [hhi] at hinf hsort
  obtain ⟨rest, hro'⟩ := hro
  obtain ⟨-, -, fvsP, crest₀, -, -, xFvs, idxArgs, hopP, -, -, hopF, hlenI⟩ :=
    ctorRun_at hctors hc hj
  obtain ⟨A', hA', hst, ⟨ty', hhd⟩, hlenA⟩ := canonCrest_shape hnd
    (by simpa [BlockShape.memberNames, BlockShape.k] using hc) (hrun.ctorFvar c hc j hj) hopP hopF
  have hA'' : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP
      (blkCtor p c j).1.type = some A := hA
  rw [hA''] at hA'
  obtain rfl := Option.some.inj hA'
  obtain ⟨A'', hA2, hE⟩ := walkCrest_canon (find? := env₁.find?) hro' hho hcr
  rw [hA''] at hA2
  obtain rfl := Option.some.inj hA2
  have hfr := rootCrest_frame hrun.formerFvar hrun.formerBVar ⟨rest, hro'⟩ hho hc
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcr
  rw [hhi] at hfr
  exact ⟨A, ty', hA'', by simp [blkCrest, hA''], hocc, hst, hhd, by rw [hlenA, hlenI], hE, hfr,
    ⟨ty, u, hinf, hsort⟩, ⟨rest, hro'⟩, hho, hcr⟩

/-- **The root crest's readings at the hole frames, at the run** (`RootReadsS`, what the
accessibility lane consumes, C (3), (6) and the readings of the datum's fields and result
indices): from the formers' and the constructors' runs, the positivity stage at the formers'
environment, read at a model `m₁` of it agreeing with the pre-block model, the walk's outputs
(`RootOutS`) and the crests' resolution before the block. -/
theorem ctorReads_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    (hout : RootOutS m₁ p kinds nfs) :
    ∀ (ψ : Name → Nat) (ps : List V), FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps →
      ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
        RootReadsS m₁.M p env₁ (BlockDataS.ofRun m.M p isorts) ψ ps c j ∧
        ((Level.isEquiv p.resSort .zero == some true) = false → ∀ X, InTupleSpace
          ((BlockDataS.ofRun m.M p isorts).w ψ) p.k ((BlockDataS.ofRun m.M p isorts).toLfp.idx ψ ps) X →
          TeleIn ((BlockDataS.ofRun m.M p isorts).w ψ) ((BlockDataS.ofRun m.M p isorts).fields ψ c j
            ps ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X))) ∧
        (∀ X, InTupleSpace ((BlockDataS.ofRun m.M p isorts).w ψ) p.k
          ((BlockDataS.ofRun m.M p isorts).toLfp.idx ψ ps) X → ∀ fs : List V,
          FitsS ((BlockDataS.ofRun m.M p isorts).fields ψ c j ps
            ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X)) fs →
          FitsS ((BlockDataS.ofRun m.M p isorts).ids c ψ ps)
            ((BlockDataS.ofRun m.M p isorts).resIdx ψ c j ps
              ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) fs)) := by
  intro ψ ps hps c hc j hj
  obtain ⟨A, ty, hA, hcr, hocc, hst, hhd, hlen, hE, hfr, ⟨tyI, u, hinf, hsort⟩, ⟨rest, hop0⟩, hho,
    hcrest⟩ := rootCtor_facts hctors hrun hnd hc hj
  have hres : A.constsResolve env₁ = true := by
    obtain ⟨hcc, -⟩ := ctorRun_at hctors hc hj
    obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := ConLeche.checkConstantVal_inv hcc
    exact nestCanonCrest_constsResolve hr hA
  have hagO : AgreeOff env₁ p.memberNames m.M m₁.M :=
    agreeOff_of_run hInd hAt hnd m.wf m₁.wf m₁.laws.basis_pinned.natKinds hag₁
  have hk0 : 0 < p.k := by omega
  have hkeep := blockInds_keeps hInd
  have hchk : ∀ ms ∈ p.members, ConLeche.checkConstantVal (pureOps .verified) env ms.cvT = .ok () :=
    fun ms hms => ConLeche.checkBlockInds_checked hInd ms (hkeep.1 ▸ hms)
  have hbody : ∀ t, t < p.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p.resSort.eval ψ := fun t ht => by
    obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd ht
    exact ⟨s, bs, hst, hs⟩
  have hparsFit := blockFormers_parsFit m hoff hInd hAt isorts
  obtain ⟨-, hdom⟩ := crest_frameDom m m₁ isorts hoff hag₁ hoff₁ hchk hbody hparsFit hk0 hop0 hho
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcrest hinf hsort ψ hps
  have hp : ps.length = p.nP := hps.length_eq
  have hfields : ∀ X, InTupleSpace ((BlockDataS.ofRun m.M p isorts).w ψ)
      (BlockDataS.ofRun m.M p isorts).k ((BlockDataS.ofRun m.M p isorts).toLfp.idx ψ ps) X →
      TeleEq ((BlockDataS.ofRun m.M p isorts).fields ψ c j ps
          ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X))
        (teleOfDom (fun l pre hs => evalF m₁.M ψ (openDomE (rootCrest p env₁ c j)
          (p.nP + p.k) l) (blockFrame p.nP p.k ps hs pre))
          ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) 0 (blkCtor p c j).2 []) :=
    fun X _ => fields_teleEq_openDom hagO isorts hA hres hocc hst hE hfr.1 ψ hp
      (LfpDatumS.holes_length _ _ _)
  -- the fields are small
  have hF : (Level.isEquiv p.resSort .zero == some true) = false → ∀ X, InTupleSpace
      ((BlockDataS.ofRun m.M p isorts).w ψ) p.k ((BlockDataS.ofRun m.M p isorts).toLfp.idx ψ ps) X →
      TeleIn ((BlockDataS.ofRun m.M p isorts).w ψ) ((BlockDataS.ofRun m.M p isorts).fields ψ c j
        ps ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X)) := by
    intro hw0 X hX
    obtain ⟨nds, cur, htyN, hlenN, hcur, hfrN, hsubN, hOut⟩ := hout ψ c hc j hj
    obtain ⟨-, -, hall, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
      hrun.ctorFvar hrun.ctorLps
    obtain ⟨-, -, -, -, -, ⟨xq, sorts, hxq, hsorts⟩, -⟩ := hall c hc j hj
    rw [rootCtx_hiAt] at hxq hsorts
    have hP0 : holeFramesS (BlockDataS.ofRun m.M p isorts) ψ ps
        (blockFrame p.nP p.k ps ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) []) :=
      ⟨X, hX, rfl⟩
    refine TeleIn.of_teleEq (hfields X hX).symm ?_
    exact fieldsTeleIn_of_walk m₁ hoff₁ hfr (by rw [stripPis_isSome_erasedEq _ hE]; exact hst)
      hP0 (hdom _ hP0).1 (hOut hdom) hlenN htyN hfrN hsubN hcur hxq hsorts hw0
  refine ⟨⟨hdom, hfields, fun X _ fs hfs => resIdx_eq_openRest hagO hA (hrun.ctorFvar c hc j hj)
    hres hocc hst hhd hE hfr.1 ψ hp (LfpDatumS.holes_length _ _ _) hfs.length_eq,
    fieldsSmall (D := (BlockDataS.ofRun m.M p isorts).toLfp) _ hfields
      fun hw0 => hF (isEquiv_zero_false_of_ne hw0)⟩, hF,
    fun X hX fs hfs => resIdxFit_at hagO hc hA hres hocc hst hhd hlen hE ψ hp hdom hX fs hfs⟩

/-- **The root crest's readings at the hole frames, at the run** (`RootReadsS`, the input of
the accessibility lane's `ofRun_fitAcc`). -/
theorem rootReads_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    (hout : RootOutS m₁ p kinds nfs) :
    ∀ (ψ : Name → Nat) (ps : List V), FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps →
      ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
        RootReadsS m₁.M p env₁ (BlockDataS.ofRun m.M p isorts) ψ ps c j :=
  fun ψ ps hps c hc j hj => (ctorReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hctors hrun
    hnd hout ψ ps hps c hc j hj).1

/-- **The constructors' fields are small** (`BlockDataS.lfpClause`'s `hfieldsOk`, at the run). -/
theorem fieldsOk_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    (hout : RootOutS m₁ p kinds nfs) :
    let d := BlockDataS.ofRun m.M p isorts
    ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps → d.w ψ ≠ 0 →
      ∀ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X → ∀ c, c < d.k → ∀ j, j < d.nctors c →
        TeleIn (d.w ψ) (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) :=
  fun ψ ps hps hw0 X hX c hc j hj => (ctorReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt
    hctors hrun hnd hout ψ ps hps c hc j hj).2.1 (isEquiv_zero_false_of_ne hw0) X hX

/-- **The constructors' fields are proofs at a `Prop`-valued instance of a block not literally
`Prop`** (`blockTables_towerOk`'s `hfieldsZ`, at the run): the per-field sort check bounds every
field's sort by the block's, whose value is `0` there. -/
theorem fieldsZ_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    (hout : RootOutS m₁ p kinds nfs) (hisP : (Level.isEquiv p.resSort .zero == some true) = false) :
    let d := BlockDataS.ofRun m.M p isorts
    ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∀ c, c < d.k → ∀ j, j < d.nctors c →
        TeleIn (d.w ψ) (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) :=
  fun ψ ps hps c hc j hj => (ctorReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt
    hctors hrun hnd hout ψ ps hps c hc j hj).2.1 hisP _ (lfpTuple_mem _ _ _ _)

/-- **The constructors' result indices fit** (`BlockDataS.lfpClause`'s `hresIdxFit`, at the
run): at the carrier, a tuple of the space. -/
theorem resIdxFit_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    (hout : RootOutS m₁ p kinds nfs) :
    let d := BlockDataS.ofRun m.M p isorts
    ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ fs : List V,
        FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs →
        FitsS (d.ids c ψ ps) (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs) :=
  fun ψ ps hps c hc j hj fs hfs => (ctorReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt
    hctors hrun hnd hout ψ ps hps c hc j hj).2.2 _ (lfpTuple_mem _ _ _ _) fs hfs

omit [SetTheory V] in
/-- Off the block's constructors, `blkCtor` is the default. -/
theorem blkCtor_out {p : BlockShape} {c j : Nat} (h : ¬ (c < p.k ∧ j < (blkMem p c).ctors.length)) :
    blkCtor p c j = default := by
  unfold blkCtor
  by_cases hc : c < p.k
  · have hj : (blkMem p c).ctors.length ≤ j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]; rfl
  · have : blkMem p c = default := by
      unfold blkMem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [BlockShape.k] at hc; omega)]
      rfl
    rw [this]; rfl

omit [SetTheory V] in
/-- **The crests and the result indices read only the block's level parameters**
(`ofStored_lvLocal`'s `hC`, `hI`, consumed by `blockFormers_lvLocal`). -/
theorem crests_lvLocal (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hlpsC : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (blkCtor p c j).1.levelParams = p.lps) :
    (∀ c j, (blkCrest p c j).allLevelParamsDefined p.lps = true) ∧
      (∀ c j, ∀ a ∈ blkIdxArgs p c j, a.allLevelParamsDefined p.lps = true) := by
  have hT : ∀ c j, (blkCtor p c j).1.type.allLevelParamsDefined p.lps = true := by
    intro c j
    by_cases h : c < p.k ∧ j < (blkMem p c).ctors.length
    · obtain ⟨hcc, -⟩ := ctorRun_at hctors h.1 h.2
      obtain ⟨-, -, -, -, -, -, hl, -⟩ := ConLeche.checkConstantVal_inv hcc
      rwa [hlpsC c h.1 j h.2] at hl
    · rw [blkCtor_out h]; rfl
  have hC : ∀ c j, (blkCrest p c j).allLevelParamsDefined p.lps = true := by
    intro c j
    unfold blkCrest
    cases hA : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP
        (blkCtor p c j).1.type with
    | none => rfl
    | some A => exact nestCanonCrest_allLevelParamsDefined (hT c j) hA
  exact ⟨hC, fun c j a ha => ConLeche.allLevelParamsDefined_getAppArgs
    (piBody_allLevelParamsDefined _ (hC c j)) a ha⟩

/-- **A constructor's parameter telescope fits exactly where the block's does**, at the formers'
model (`ofStored_lfpOk`'s `hpars`, read at `m₁`, both directions): its domains are
definitionally its member's (the constructor stage's `checkStructDomsAt`), whose fits are
member 0's (`hparsFit`). -/
theorem ctorPars_iff_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) (ψ : Name → Nat)
    (ps : List V) :
    FitsS (teleS m₁.M ψ p.nP (blkCtor p c j).1.type) ps ↔
      FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps := by
  obtain ⟨hcc, -, fvsP, crest₀, tfvs, trest, -, -, hopP, hopT, hpin, -, -⟩ := ctorRun_at hctors hc hj
  obtain ⟨-, -, hbC, hfC, -⟩ := ConLeche.checkConstantVal_inv hcc
  obtain ⟨s, hccv, ⟨bs, hst⟩, -⟩ := blockFormer_run hInd hc
  obtain ⟨-, -, hbT, hfT, -, -, -, hrT, -⟩ := ConLeche.checkConstantVal_inv hccv
  have hwC := (checked_graded m₁ hoff₁ hcc ψ).2.2.2.2
  have hwT := (WD_congr_M hag₁ _ hrT).mp (blockFormer_sem m hoff hInd hAt hc ψ).1.1
  have hsT : ((blkMem p c).cvT.type.stripPis p.nP).isSome = true :=
    stripPis_of_openPisAtFvars p.nP hopT
  have hiff := fitsS_evalTele_iff_of_defeq (harvestClaims m₁ hoff₁ ψ) hfC hbC
    (stripPis_of_openPisAtFvars p.nP hopP) hwC.1 hfT hbT hsT hwT hopP hopT hpin p.nP
    (Nat.le_refl _) ps
  refine hiff.trans ?_
  have hpf := blockFormers_parsFit m hoff hInd hAt isorts c hc ψ ps
  change FitsS (teleS m.M ψ p.nP (blkMem p c).cvT.type) ps ↔ _ at hpf
  rwa [teleS, evalTele_congr_M hag₁ _ _ hrT] at hpf

/-- `ctorPars_iff_of_run`'s direction from the block's parameters. -/
theorem ctorPars_of_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) (ψ : Name → Nat)
    (ps : List V) (hps : FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps) :
    FitsS (teleS m₁.M ψ p.nP (blkCtor p c j).1.type) ps :=
  (ctorPars_iff_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hctors hc hj ψ ps).mpr hps

/-- **A uniform block's stored constructors** (`ofStored_lfpOk`'s `hctor`, at the run's datum),
at an environment storing every constructor as declared (`hfind`) and a model whose
constructors' parameter telescopes read as at `m₁` (`hparsM`). -/
theorem ctorStored_of_run {envS : Env} {M : Name → List Nat → V}
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hrun : RootRunS env₁ p kinds nfs pos) (hnd : p.memberNames.Nodup)
    (hfind : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      envS.find? (blkCtor p c j).1.name =
        some (.ctorInfo (blkCtor p c j).1 p.nP (blkCtor p c j).2 (blkMem p c).cvT.name))
    (hpars : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS (teleS M₀ ψ p.nP (blkMem p 0).cvT.type) ps →
      FitsS (teleS M ψ p.nP (blkCtor p c j).1.type) ps) :
    ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → ∃ cv iT ty,
      envS.find? (blkCtor p c j).1.name = some (.ctorInfo cv p.nP (blkCtor p c j).2 iT) ∧
      cv.type.hasFvar = false ∧ cv.levelParams = p.lps ∧
      (∀ (ψ : Name → Nat) (ps : List V), FitsS (teleS M₀ ψ p.nP (blkMem p 0).cvT.type) ps →
        (cv.type.stripPis p.nP).isSome = true → FitsS (teleS M ψ p.nP cv.type) ps) ∧
      ConLeche.nestCanonCrest p.memberNames (cv.levelParams.map .param) p.nP cv.type =
        some (blkCrest p c j) ∧
      (blkCrest p c j).nestOcc p.memberNames 0 0 = false ∧
      ((blkCrest p c j).stripPis (blkCtor p c j).2).isSome = true ∧
      piBody (blkCtor p c j).2 (blkCrest p c j) =
        Expr.mkAppN (.fvar (p.nP + c) ty) (blkIdxArgs p c j) ∧
      (blkCrest p c j).constsResolve env₁ = true ∧
      (∀ a ∈ blkIdxArgs p c j, a.constsResolve env₁ = true) ∧
      ∃ (bs es : List Expr), cv.type.stripPis (p.nP + (blkCtor p c j).2)
        = some (bs, Expr.mkAppN (.const (p.memberNames.getD c .anonymous)
            (cv.levelParams.map .param)) (ConLeche.structPsAt (blkCtor p c j).2 p.nP ++ es)) := by
  intro c hc j hj
  obtain ⟨A, ty, hA, hcr, hocc, hst, hhd, -, -⟩ := rootCtor_facts hctors hrun hnd hc hj
  obtain ⟨-, ⟨bs, es, hshape⟩, -⟩ := ctorRun_at hctors hc hj
  have hl := hrun.ctorLps c hc j hj
  have hres : (blkCrest p c j).constsResolve env₁ = true := by
    obtain ⟨hcc, -⟩ := ctorRun_at hctors hc hj
    obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := ConLeche.checkConstantVal_inv hcc
    rw [hcr]; exact nestCanonCrest_constsResolve hr hA
  refine ⟨(blkCtor p c j).1, (blkMem p c).cvT.name, ty, hfind c hc j hj, hrun.ctorFvar c hc j hj,
    hl, fun ψ ps h _ => hpars c hc j hj ψ ps h, by rw [hl, hcr]; exact hA, by rw [hcr]; exact hocc,
    by rw [hcr]; exact hst, ?_, hres,
    fun a ha => constsResolve_getAppArgs _ (piBody_constsResolve _ hres) a ha, bs, es,
    by rw [hl]; exact hshape⟩
  unfold blkIdxArgs
  rw [hcr, ← hhd, Expr.mkAppN_getApp]

end Run

end ConLeche.Model
