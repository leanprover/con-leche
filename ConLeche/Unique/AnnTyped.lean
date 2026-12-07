module

public import ConLeche.Unique.ElimRun
import ConLeche.Model.IotaReadSem
import ConLeche.Model.Rules.SpineSound
import ConLeche.Model.Rules.OpenKit
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Harvest
import ConLeche.Model.Capstone
import ConLeche.Model.RuleEqsSound
import ConLeche.Semantics.EvalLift
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Unique.IotaIdx
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Semantics.EvalGen
import ConLeche.Unique.Extend
import ConLeche.Unique.IotaRun
import ConLeche.Model.Inductives.StructBody
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.RecRulesCons
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Model.Inductives.StoredRecs

public section

/-!
# The annotations' arguments in a constructor's fields fit their types (task #646)

`AnnTyped`, the typing fact `annFit_of_typed` reduces the annotated arm of the ι reading to: at
every layer `annEq` consumes in a block constructor's field domain, the layer's arguments fit
the annotation's stored type.  It is a typing fact.  The constructor's type is a type at the
formers' environment (`ConstOk.isType`); opened binder by binder, each domain is inferred
(`Infer.forallE`); in an inferred domain, each consumed layer is an inferred application spine
of the annotation's constant, whose type is the stored one (`Infer.const_eq`), with two (one)
leading `∀`s by the type pin, so the arguments fit it (`Infer.spine_fits`).

* `annArgsFit_transfer` — `AnnArgsFit` along a structure-preserving map of terms (an
  instantiation, a change of model) whose values agree;
* `annArgsFit_of_infer` — an inferred term's annotations' arguments fit their types;
* `annArgsFit_piDom` — the same for every domain of a type's telescope, at a fit of it;
* `SpecWF.annTyped` — `AnnTyped` for the block's constructors.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo BVarIdx σ₀ ρ₀ annIdent)

universe u

variable {V : Type u} [SetTheory V]

/-- **`AnnArgsFit` along a structure-preserving map of terms**: where `F` keeps applications and
constants, and the values of `F x` and `x` agree on the terms `P` holds of (closed under taking
an application apart). -/
theorem annArgsFit_transfer {g : Name → Option ConstantInfo} {M₁ M₂ Mt : Name → List Nat → V}
    {φ : Name → Nat} {σ₁ σ₂ : Nat → V} {ρ₁ ρ₂ : BVarIdx → V} (F : Expr → Expr) (P : Expr → Prop)
    (hFa : ∀ f a, F (.app f a) = .app (F f) (F a)) (hFc : ∀ n us, F (.const n us) = .const n us)
    (hPa : ∀ f a, P (.app f a) → P f ∧ P a)
    (hev : ∀ x, P x → eval M₁ φ σ₁ ρ₁ (F x) = eval M₂ φ σ₂ ρ₂ x) :
    ∀ e, P e → AnnArgsFit g M₁ Mt φ σ₁ ρ₁ (F e) → AnnArgsFit g M₂ Mt φ σ₂ ρ₂ e := by
  intro e
  fun_induction AnnArgsFit g M₂ Mt φ σ₂ ρ₂ e with
  | case1 n l a b ih =>
    intro hP h hi
    obtain ⟨hPf, hPb⟩ := hPa _ _ hP
    obtain ⟨hPc, hPa'⟩ := hPa _ _ hPf
    rw [hFa, hFa, hFc] at h
    obtain ⟨h1, h2⟩ := h hi
    refine ⟨fun cv v hint hn => ?_, ih hPa' h2⟩
    rw [← hev a hPa', ← hev b hPb]; exact h1 cv v hint hn
  | case2 n l a ih =>
    intro hP h hi
    obtain ⟨hPc, hPa'⟩ := hPa _ _ hP
    rw [hFa, hFc] at h
    obtain ⟨h1, h2⟩ := h hi
    refine ⟨fun cv v hint hn => ?_, ih hPa' h2⟩
    rw [← hev a hPa']; exact h1 cv v hint hn
  | case3 => intros; trivial

/-- **`AnnArgsFit` along a structure-reflecting map of terms**, the converse of
`annArgsFit_transfer`: where `F` keeps applications and constants and reflects them (an
application or constant image comes from one), and the values agree on the terms `P` holds
of. -/
theorem annArgsFit_transfer_rev {g : Name → Option ConstantInfo} {M₁ M₂ Mt : Name → List Nat → V}
    {φ : Name → Nat} {σ₁ σ₂ : Nat → V} {ρ₁ ρ₂ : BVarIdx → V} (F : Expr → Expr) (P : Expr → Prop)
    (hFa : ∀ f a, F (.app f a) = .app (F f) (F a))
    (hFra : ∀ x f a, F x = .app f a → ∃ f' a', x = .app f' a')
    (hFrc : ∀ x n us, F x = .const n us → x = .const n us)
    (hPa : ∀ f a, P (.app f a) → P f ∧ P a)
    (hev : ∀ x, P x → eval M₁ φ σ₁ ρ₁ (F x) = eval M₂ φ σ₂ ρ₂ x) :
    ∀ E e, F e = E → P e → AnnArgsFit g M₂ Mt φ σ₂ ρ₂ e → AnnArgsFit g M₁ Mt φ σ₁ ρ₁ E := by
  intro E
  fun_induction AnnArgsFit g M₁ Mt φ σ₁ ρ₁ E with
  | case1 n l a b ih =>
    intro e hE hP h hi
    obtain ⟨f', b', rfl⟩ := hFra _ _ _ hE
    rw [hFa] at hE
    obtain ⟨hE1, rfl⟩ := Expr.app.inj hE
    obtain ⟨c', a', rfl⟩ := hFra _ _ _ hE1
    rw [hFa] at hE1
    obtain ⟨hE2, rfl⟩ := Expr.app.inj hE1
    obtain rfl := hFrc _ _ _ hE2
    obtain ⟨hPf, hPb⟩ := hPa _ _ hP
    obtain ⟨-, hPa'⟩ := hPa _ _ hPf
    obtain ⟨h1, h2⟩ := h hi
    refine ⟨fun cv v hint hn => ?_, ih a' rfl hPa' h2⟩
    rw [hev a' hPa', hev b' hPb]; exact h1 cv v hint hn
  | case2 n l a ih =>
    intro e hE hP h hi
    obtain ⟨c', a', rfl⟩ := hFra _ _ _ hE
    rw [hFa] at hE
    obtain ⟨hE1, rfl⟩ := Expr.app.inj hE
    obtain rfl := hFrc _ _ _ hE1
    obtain ⟨-, hPa'⟩ := hPa _ _ hP
    obtain ⟨h1, h2⟩ := h hi
    refine ⟨fun cv v hint hn => ?_, ih a' rfl hPa' h2⟩
    rw [hev a' hPa']; exact h1 cv v hint hn
  | case3 => intros; trivial

/-- **An inferred term's annotations' arguments fit their types**: at every layer `annEq`
consumes (`annIdent`, read through `g`, whose definitions are `env`'s), the layer is an inferred
application spine of the annotation's constant, whose type is the stored one with two (one)
leading `∀`s (the type pin, `annIdentVal_two_inv`/`one_inv`), so its arguments fit it
(`Infer.spine_fits`); a nested layer is the inferred first argument. -/
theorem annArgsFit_of_infer {env : Env} (m : EnvModel V env) {φ : Name → Nat}
    (hin : Rules.RulesInputs m φ) {g : Name → Option ConstantInfo}
    (hg : ∀ n cv v hint, g n = some (.defnInfo cv v hint) →
      env.find? n = some (.defnInfo cv v hint)) (σ : Nat → V) :
    ∀ (e : Expr) {d : Nat} {R : Expr}, ConLeche.Rules.Infer env .full d e R → Frame d e →
      FvarsOk m.M φ σ e → AnnArgsFit g m.M m.M φ σ ρ₀ e := by
  intro e
  fun_induction AnnArgsFit g m.M m.M φ σ ρ₀ e with
  | case1 n l a b ih =>
    intro d R hI hfr hσ hi
    obtain ⟨cv, v, hint, hn, hv⟩ := ConLeche.annIdent_inv hi
    have hn' := hg n cv v hint hn
    obtain ⟨p, D, hlp, hty, -, hD⟩ := ConLeche.annIdentVal_two_inv hv
    refine ⟨fun cv' v' hint' hn₂ => ?_, ?_⟩
    · rw [hn] at hn₂
      obtain ⟨rfl, rfl, rfl⟩ : cv = cv' ∧ v = v' ∧ hint = hint' := by
        simp only [Option.some.injEq, ConstantInfo.defnInfo.injEq] at hn₂; exact hn₂
      have hT : ∀ tf, ConLeche.Rules.Infer env .full d (.const n [l]) tf →
          tf = cv.type.instantiateLevelParams cv.levelParams [l] :=
        fun tf h => Rules.Infer.const_eq h hn'
      have hDc : D.hasFvar = false ∧ D.allLevelParamsDefined [p] = true := by
        rcases hD with rfl | hW
        · exact ⟨rfl, rfl⟩
        · obtain ⟨n', c, rfl, -⟩ := ConLeche.annWitness_inv hW
          exact ⟨rfl, rfl⟩
      have hst : ((cv.type.instantiateLevelParams cv.levelParams [l]).stripPis
          [a, b].length).isSome = true := by
        rw [hty, hlp]; rfl
      have hf := Rules.Infer.spine_fits m hin [a, b] (h := .const n [l]) hI hfr hT hst σ hσ
      rw [hty, hlp] at hf ⊢
      rw [evalTele_instLevels_assign (by rfl) _ _ (by
        simp [ConLeche.Expr.allLevelParamsDefined, ConLeche.Level.allParamsDefined, hDc.2])] at hf
      rw [evalTele_fvar_irrel _ σ₀ _ _ (by simp [ConLeche.Expr.hasFvar, hDc.1])] at hf
      simpa using hf
    · cases hI with
      | app hIf _ _ _ =>
        cases hIf with
        | app _ _ hIa _ =>
          exact ih (hIa rfl) (Rules.Frame.app (Rules.Frame.app hfr).1).2
            (hσ.of_subset (Rules.LeavesSub.trans Rules.LeavesSub.app_arg Rules.LeavesSub.app_fn))
  | case2 n l a ih =>
    intro d R hI hfr hσ hi
    obtain ⟨cv, v, hint, hn, hv⟩ := ConLeche.annIdent_inv hi
    have hn' := hg n cv v hint hn
    obtain ⟨p, hlp, hty, -⟩ := ConLeche.annIdentVal_one_inv hv
    refine ⟨fun cv' v' hint' hn₂ => ?_, ?_⟩
    · rw [hn] at hn₂
      obtain ⟨rfl, rfl, rfl⟩ : cv = cv' ∧ v = v' ∧ hint = hint' := by
        simp only [Option.some.injEq, ConstantInfo.defnInfo.injEq] at hn₂; exact hn₂
      have hT : ∀ tf, ConLeche.Rules.Infer env .full d (.const n [l]) tf →
          tf = cv.type.instantiateLevelParams cv.levelParams [l] :=
        fun tf h => Rules.Infer.const_eq h hn'
      have hst : ((cv.type.instantiateLevelParams cv.levelParams [l]).stripPis
          [a].length).isSome = true := by
        rw [hty, hlp]; rfl
      have hf := Rules.Infer.spine_fits m hin [a] (h := .const n [l]) hI hfr hT hst σ hσ
      rw [hty, hlp] at hf ⊢
      rw [evalTele_instLevels_assign (by rfl) _ _ (by
        simp [ConLeche.Expr.allLevelParamsDefined, ConLeche.Level.allParamsDefined])] at hf
      rw [evalTele_fvar_irrel _ σ₀ _ _ (by simp [ConLeche.Expr.hasFvar])] at hf
      simpa using hf
    · cases hI with
      | app _ _ hIa _ =>
        exact ih (hIa rfl) (Rules.Frame.app hfr).2 (hσ.of_subset Rules.LeavesSub.app_arg)
  | case3 => intros; trivial

/-- **A type's domains' annotations' arguments fit their types**: where a `∀`-telescope `T` of
`n` binders is inferred to a type at depth `i`, at a fit `zs` of its value telescope every
domain `piDom k T`, read under the first `k` values, satisfies `AnnArgsFit`.  Each domain, opened
at the earlier binders, is inferred (`Infer.forallE`, `annArgsFit_of_infer`); the opening is
an instantiation at a free variable, read back along `annArgsFit_transfer`. -/
theorem annArgsFit_piDom {env : Env} (m : EnvModel V env) {φ : Name → Nat}
    (hin : Rules.RulesInputs m φ) {g : Name → Option ConstantInfo}
    (hg : ∀ n cv v hint, g n = some (.defnInfo cv v hint) →
      env.find? n = some (.defnInfo cv v hint)) :
    ∀ (n : Nat) {T : Expr} {i : Nat} {S : Expr} {u : Level} (σ : Nat → V) (zs : List V),
      ConLeche.Rules.Infer env .full i T S → ConLeche.Rules.Red env i S (.sort u) → Frame i T →
      (T.stripPis n).isSome = true → FvarsOk m.M φ σ T → WellDenoted m.M φ σ ρ₀ T →
      FitsS (evalTele m.M φ σ n ρ₀ T) zs →
      ∀ k, k < n → AnnArgsFit g m.M m.M φ σ (pushList (zs.take k) ρ₀) (piDom k T)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, .forallE dom body, i, S, u, σ, zs, hI, hR, hf, hs, hσ, hwd, hfit, k, hk => by
    obtain ⟨z, zs', rfl⟩ : ∃ z zs', zs = z :: zs' := by
      cases zs with
      | nil => exact hfit.elim
      | cons z zs' => exact ⟨z, zs', rfl⟩
    simp only [Expr.stripPis, Option.isSome_map] at hs
    obtain ⟨hfdom, hwb, hbb, hLb, hsdom, hsb⟩ := Rules.Frame.binder (Or.inr rfl) hf
    simp only [evalTele, FitsS_cons] at hfit
    obtain ⟨hzd, hfit'⟩ := hfit
    rw [WD_forallE] at hwd
    obtain ⟨hwdom, hIdom, hwbody, -⟩ := hwd
    cases hI with
    | forallE hId _ hIb hRb =>
    cases k with
    | zero =>
      exact annArgsFit_of_infer m hin hg σ dom hId hfdom (hσ.of_subset hsdom)
    | succ k =>
      have hfvb : (Expr.fvar i dom).looseBVarsBounded 0 = true := by
        simp [Expr.looseBVarsBounded]
      have hag : ∀ l, l < i → setF σ i z l = σ l := fun l hl => setF_lt z hl
      have hbB := hwb.fvarsBelow
      have hσ1 : FvarsOk m.M φ (setF σ i z) (body.instantiate1 (.fvar i dom)) :=
        FvarsOk.open (hσ.of_subset hsdom) (hσ.of_subset hsb) hfdom.1 hwb hzd ⟨hwdom, hIdom⟩
      have hwd1 : WellDenoted m.M φ (setF σ i z) ρ₀ (body.instantiate1 (.fvar i dom)) :=
        (WD_open hbB z ρ₀).mpr (hwbody z hzd)
      obtain ⟨hs1, htele, -⟩ := evalTele_instantiate1 (M := m.M) (φ := φ) (σ := setF σ i z)
        hfvb n body 0 ρ₀ hs
      rw [eval_fvar, setF_same, instE_zero] at htele
      have hfit1 :
          FitsS (evalTele m.M φ (setF σ i z) n ρ₀ (body.instantiate1 (.fvar i dom))) zs' := by
        rw [htele, evalTele_congr_σ hag n (push z ρ₀) hbB]; exact hfit'
      have ih := annArgsFit_piDom m hin hg n (setF σ i z) zs' hIb hRb
        (Rules.Frame.open hfdom hwb hbb hLb) hs1 hσ1 hwd1 hfit1 k (by omega)
      rw [Rules.piDom_instantiate1 _ k 0 (Rules.stripPis_mono hs (by omega))] at ih
      have hkl : (zs'.take k).length = k := by
        have := hfit1.length_eq
        rw [List.length_take]; omega
      change AnnArgsFit g m.M m.M φ σ (pushList (zs'.take k) (push z ρ₀)) (piDom k body)
      refine annArgsFit_transfer (fun x => x.instantiate1 (.fvar i dom) (0 + k))
        (Expr.fvarsBelow i) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => h)
        (fun X hX => ?_) _ (Rules.fvarsBelow_piDom k hbB) ih
      rw [eval_instantiate1 hfvb, eval_fvar, setF_same,
        show 0 + k = 0 + (zs'.take k).length by rw [hkl], ← pushList_instE, instE_zero,
        eval_congr_σ hag _ hX]
  | _ + 1, .bvar _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .fvar _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .sort _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .const _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .app _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .lam _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .lit _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _ => by
    simp [Expr.stripPis] at hs

/-! ## The constructor's field domains -/

/-- `AnnTele` from its pieces: each domain's `AnnArgsFit` under the values before it. -/
theorem annTele_of_forall {g : Name → Option ConstantInfo} {M Mt : Name → List Nat → V}
    {φ : Name → Nat} {σ : Nat → V} :
    ∀ (ds : List Expr) (ρ : BVarIdx → V) (vs : List V),
      (∀ j (h : j < ds.length), j < vs.length →
        AnnArgsFit g M Mt φ σ (pushList (vs.take j) ρ) ds[j]) →
      AnnTele g M Mt φ σ ds ρ vs
  | [], _, _, _ => by simp [AnnTele]
  | _ :: _, _, [], _ => by simp [AnnTele]
  | _ :: ds, ρ, x :: vs, h =>
    ⟨h 0 (by simp) (by simp), annTele_of_forall ds (push x ρ) vs fun j hj hjv =>
      h (j + 1) (by simp; omega) (by simp; omega)⟩

omit [SetTheory V] in
/-- A telescope's `j`-th domain. -/
theorem piDom_foldr : ∀ (ds : List Expr) (b : Expr) (j : Nat) (h : j < ds.length),
    piDom j (ds.foldr .forallE b) = ds[j]
  | [], _, _, h => absurd h (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: ds, b, j + 1, h => piDom_foldr ds b j (by simpa using h)

omit [SetTheory V] in
/-- `piDom` past an instantiation is the instantiation, `n` binders deeper, of `piDom`. -/
theorem piDom_instantiateLift (vs : List Expr) (n : Nat) {e : Expr} (d : Nat)
    (h : (e.stripPis (n + 1)).isSome = true) :
    piDom n (e.instantiateLift vs d) = (piDom n e).instantiateLift vs (d + n) := by
  obtain ⟨C, hC⟩ := Rules.piBody_forallE n h
  have h' := piBody_instantiateLift vs n e d (Rules.stripPis_mono h (by omega))
  rw [hC] at h'
  unfold piDom
  rw [h']
  rfl

omit [SetTheory V] in
/-- An instantiation at bound variables sends a bound variable to one. -/
theorem instantiateLift_bvar_bvar {vs : List Expr} (hvs : ∀ e ∈ vs, ∃ k, e = .bvar k)
    (j d : Nat) : ∃ k, (Expr.bvar j).instantiateLift vs d = .bvar k := by
  simp only [Expr.instantiateLift]
  split
  · exact ⟨_, rfl⟩
  · split
    · next h =>
      obtain ⟨k, hk⟩ := hvs _ (List.getElem_mem h)
      rw [hk]
      simp only [Expr.liftLooseBVars]
      split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Pushing values past `ilV` is `ilV` deeper. -/
theorem pushList_ilV {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (vs : List Expr) : ∀ (ws : List V) (d : Nat) (ρ : BVarIdx → V),
      pushList ws (ilV M φ σ vs d ρ) = ilV M φ σ vs (d + ws.length) (pushList ws ρ)
  | [], _, _ => rfl
  | w :: ws, d, ρ => by
    rw [pushList, push_ilV, pushList_ilV vs ws (d + 1) (push w ρ), List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]
    rfl

omit [SetTheory V] in
/-- Pushing values keeps an agreement below a bound, the bound raised by their count. -/
theorem pushList_congr_lt : ∀ (ws : List V) {ρ ρ' : BVarIdx → V} {k : Nat},
    (∀ i, i < k → ρ i = ρ' i) → ∀ i, i < k + ws.length → pushList ws ρ i = pushList ws ρ' i
  | [], _, _, _, h, i, hi => h i (by simpa using hi)
  | w :: ws, ρ, ρ', k, h, i, hi =>
    pushList_congr_lt ws (k := k + 1) (fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact h i (by omega)) i (by simp at hi; omega)

/-- **The prefix's first variables read as the parameters**: `instantiateLift` at the prefix's
first `nP` variables (reversed, as `iotaPartsAt` reads them), at a prefix spine `xs`, reads the
parameters' bound variables as `xs.take nP`. -/
theorem ilV_params {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {nP rP : Nat}
    {xs : List V} (hcr : nP ≤ rP) (hxl : xs.length = rP) :
    ∀ i, i < nP → ilV M φ σ ((List.range nP).map fun i => Expr.bvar (rP - 1 - i)).reverse 0
      (pushList xs ρ₀) i = pushList (xs.take nP) ρ₀ i := by
  intro j hj
  have e1 : pushList (xs.take nP) ρ₀ j = xs[nP - 1 - j]'(by omega) := by
    have := pushList_rev (xs.take nP) ρ₀ (n := nP) (by simp; omega) (nP - 1 - j) (by omega)
    rw [show nP - 1 - (nP - 1 - j) = j by omega] at this
    rw [this, List.getElem_take]
  rw [e1]
  simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero, List.length_reverse,
    List.length_map, List.length_range, hj, ↓reduceDIte, List.getElem_reverse, List.getElem_map,
    List.getElem_range, eval_bvar]
  exact pushList_rev xs ρ₀ hxl (nP - 1 - j) (by omega)

/-- **The annotations' arguments in the block's constructors fit their types** (`AnnTyped`, in
a model `mF` of the formers' environment agreeing with `M'` there): the constructor's type is a
type at the formers' environment, its telescope is fitted by the spine's parameters (from the
generated prefix's, `SpecWF.ctorParsFit`) and the fields, so each domain's annotations'
arguments fit their types (`annArgsFit_piDom`); a field domain read through the constructor is
that domain at the prefix's variables (`annArgsFit_transfer_rev`). -/
theorem _root_.ConLeche.SpecWF.annTyped {env : Env} {s : ConLeche.BlockSpec}
    (W : ConLeche.SpecWF env s) (Q : List ConLeche.ProjTable)
    (m : EnvModel V env) (hoff : OffBase env m.M) {M' : Name → List Nat → V}
    (hag : AgreeOn env m.M M') (mF : EnvModel V (s.env₁ env)) (hagF : AgreeOn env m.M mF.M)
    (hoffF : OffBase (s.env₁ env) mF.M) (hagF₁ : AgreeOn (s.env₁ env) mF.M M') :
    AnnTyped M' mF.M (s.installed env Q).find? s := by
  intro rc hrc i rl ctor p hct hrl hp hnf φ xs b vs hx hxs hv
  -- the constructor: member `c`'s `j`-th
  obtain ⟨c, j, ms, hmc, hcj⟩ := allCtors_at s.p ctor hct
  have hck : c < s.p.k := (List.getElem?_eq_some_iff.mp hmc).1
  obtain rfl := blkMem_of_getElem? hmc
  have hjl : j < (blkMem s.p c).ctors.length := (List.getElem?_eq_some_iff.mp hcj).1
  obtain rfl : blkCtor s.p c j = ctor := Option.some.inj ((blkCtor_getElem? hjl).symm.trans hcj)
  have hok := (W.ctor c j _ _ hmc hcj).1
  -- the spine's parameters fit the constructor's parameter telescope
  have hxl : xs.length = rc.rP := by simpa using hx.length_eq
  obtain ⟨hpl, -⟩ := W.params_fvars
  obtain ⟨slotBs, hpre⟩ := ConLeche.Model.ClassGen.pre_params W.genScoped
  have h1 := FitsS_openTele_take ρ₀ hxs s.p.nP
  rw [hpre, List.take_append_of_le_length (by simp [hpl]),
    List.take_of_length_le (by simp [hpl])] at h1
  obtain ⟨rest, hop⟩ := W.params
  replace hop : ConLeche.openPisAtFvars s.p.nP (blkMem s.p 0).cvT.type 0 =
    some (s.g.params, rest) := hop
  obtain ⟨hFres, hFfv, -, -, -⟩ := W.formerFacts W.hk
  obtain ⟨hlen, hheq, -⟩ := openTele_openPisAtFvars (M := M') (φ := φ) ρ₀ s.p.nP σ₀ hop
    (fvarsBelow_zero_of_hasFvar hFfv)
  have h2 := (FitsS_of_heq (by simpa using hlen) hheq (xs.take s.p.nP)).mp h1
  rw [← evalTele_congr_M hag _ _ hFres] at h2
  have hpc := W.ctorParsFit m hoff mF hagF hoffF hck hjl φ _ h2
  -- the rule's reading through the constructor
  generalize hT : (blkCtor s.p c j).1.type = T at hpc
  obtain ⟨pd, ctorBody, concl, hcb, hfdS, hplen, -, -⟩ := ConLeche.iotaPartsAt_inv hp
  have hlv : ({ rl with fire := .plain } : ConLeche.RecRule).ctorLevels
      (blkCtor s.p c j).1.levelParams = (blkCtor s.p c j).1.levelParams.map .param := rfl
  rw [hlv, Expr.instantiateLevelParams_self, hT] at hcb
  have hip : ({ rl with fire := .plain } : ConLeche.RecRule).iotaParams rc.rP s.p.nP =
      (List.range (min s.p.nP rc.rP)).map fun i => .bvar (rc.rP - 1 - i) := rfl
  have hcr : s.p.nP ≤ rc.rP := by
    have := hplen; rw [hip, List.length_map, List.length_range] at this; omega
  rw [hip, Nat.min_eq_left hcr] at hfdS
  generalize hprs : ((List.range s.p.nP).map fun i => Expr.bvar (rc.rP - 1 - i)) = prs at hfdS
  change (ctorBody.instantiateLift prs.reverse 0).stripPis rl.nfields = _ at hfdS
  obtain ⟨hT0, hTf, hs, -⟩ := W.ctorClosed _ hct
  rw [hT] at hT0 hTf hs
  rw [← hnf] at hs
  obtain ⟨hTeq, hpdl⟩ := stripPis_eq_foldr _ hcb
  obtain ⟨hfeq, hfdl⟩ := stripPis_eq_foldr _ hfdS
  have hbs : (ctorBody.stripPis rl.nfields).isSome = true := by
    rw [hTeq, ← hpdl, stripPis_foldr_add] at hs
    simpa using hs
  obtain ⟨⟨cds, cb⟩, hcds⟩ := Option.isSome_iff_exists.mp hbs
  obtain ⟨hCeq, hcdl⟩ := stripPis_eq_foldr _ hcds
  have hpB : piBody s.p.nP T = ctorBody := by rw [hTeq, ← hpdl, piBody_foldr]
  have hbB : ctorBody.looseBVarsBounded s.p.nP = true := by
    have := piBody_bounded s.p.nP hT0; rwa [Nat.zero_add, hpB] at this
  have hTres : T.constsResolve (s.env₁ env) = true := hT ▸ hok.resolves
  have hbR : ctorBody.constsResolve (s.env₁ env) = true := hpB ▸ piBody_constsResolve _ hTres
  have hprsB : ∀ e ∈ prs.reverse, ∃ k, e = .bvar k := by
    intro e he
    rw [List.mem_reverse, ← hprs] at he
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
    exact ⟨_, rfl⟩
  have hxP : s.p.nP ≤ xs.length := by omega
  have hil := ilV_params (M := M') (φ := φ) (σ := σ₀) hcr hxl
  rw [hprs] at hil
  -- the values of a term at the prefix's variables, at the parameters
  have hev : ∀ (ws : List V) (x : Expr), x.looseBVarsBounded (s.p.nP + ws.length) = true →
      x.constsResolve (s.env₁ env) = true →
      eval M' φ σ₀ (pushList ws (pushList xs ρ₀)) (x.instantiateLift prs.reverse ws.length) =
        eval mF.M φ σ₀ (pushList ws (pushList (xs.take s.p.nP) ρ₀)) x := by
    intro ws x hxb hxr
    rw [eval_instantiateLift, ← Nat.zero_add ws.length, ← pushList_ilV,
      eval_congr_ρ hxb (pushList_congr_lt ws hil), eval_congr_M hagF₁ _ hxr]
  -- the fields fit the constructor's telescope past the parameters, in `mF`
  have hvF : FitsS (evalTele mF.M φ σ₀ rl.nfields (pushList (xs.take s.p.nP) ρ₀) ctorBody) vs := by
    rw [evalTele_foldr_body _ b concl, ← hfeq, hfdl,
      evalTele_instantiateLift _ _ _ _ _ hbs, evalTele_congr_ρ _ hbs hbB hil,
      ← evalTele_congr_M hagF₁ _ _ hbR] at hv
    exact hv
  -- the spine's parameters and the fields fit the constructor's telescope
  have hfZ : FitsS (evalTele mF.M φ σ₀ (s.p.nP + rl.nfields) ρ₀ T) (xs.take s.p.nP ++ vs) := by
    have hTf' : T = (pd ++ cds).foldr .forallE cb := by rw [hTeq, hCeq, List.foldr_append]
    rw [hTf', show s.p.nP + rl.nfields = (pd ++ cds).length by simp [hpdl, hcdl]]
    refine (fitsS_foldr_append pd cds cb ρ₀ _ vs (by simp [hpdl]; omega)).mpr ⟨?_, ?_⟩
    · rw [← hCeq, ← hTeq, hpdl]; exact hpc
    · rw [← hCeq, hcdl]; exact hvF
  -- each domain's annotations' arguments fit their types
  obtain ⟨S, u, hI, hR⟩ := hok.isType
  rw [hT] at hI
  have hwd : WellDenoted mF.M φ σ₀ ρ₀ T := hT ▸ (hok.wdTy mF hoffF φ).1
  have HA := annArgsFit_piDom mF (rulesInputsS_of mF hoffF φ) (g := (s.installed env Q).find?)
    (fun _ _ _ _ hn => s.installed_defnInfo Q hn) (s.p.nP + rl.nfields) σ₀ _ hI hR
    (frame0_of_closed hTf hT0) hs (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hTf))
    hwd hfZ
  -- a field domain is the constructor's domain at the prefix's variables
  refine annTele_of_forall _ _ _ fun k hk hkv => ?_
  have hA := HA (s.p.nP + k) (by omega)
  have htk : (xs.take s.p.nP ++ vs).take (s.p.nP + k) = xs.take s.p.nP ++ vs.take k := by
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    congr 2; simp; omega
  rw [htk, pushList_append] at hA
  have hdj : (piDom (s.p.nP + k) T).instantiateLift prs.reverse k = p.fieldDoms[k] := by
    rw [← piDom_foldr p.fieldDoms concl k hk, ← hfeq,
      piDom_instantiateLift _ _ _ (Rules.stripPis_mono hbs (by omega)), Nat.zero_add, ← hpB,
      piDom_piBody]
  have hkl : (vs.take k).length = k := by simp; omega
  refine annArgsFit_transfer_rev (fun x => x.instantiateLift prs.reverse k)
    (fun x => x.looseBVarsBounded (s.p.nP + k) = true ∧ x.constsResolve (s.env₁ env) = true)
    (fun _ _ => rfl) ?_ ?_ ?_ ?_ _ _ hdj ⟨piDom_bounded _ hT0, constsResolve_piDom _ hTres⟩ hA
  · intro x f a h
    cases x with
    | bvar n =>
      obtain ⟨k', hk'⟩ := instantiateLift_bvar_bvar hprsB n k
      rw [hk'] at h; cases h
    | app f' a' => exact ⟨f', a', rfl⟩
    | _ => simp [Expr.instantiateLift] at h
  · intro x n us h
    cases x with
    | bvar n =>
      obtain ⟨k', hk'⟩ := instantiateLift_bvar_bvar hprsB n k
      rw [hk'] at h; cases h
    | const n' us' => exact h
    | _ => simp [Expr.instantiateLift] at h
  · intro f a h
    simp only [Expr.looseBVarsBounded, Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · intro x hx
    have := hev (vs.take k) x (by rw [hkl]; exact hx.1) hx.2
    rw [hkl] at this
    exact this

end ConLeche.Unique
