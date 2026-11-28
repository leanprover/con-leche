module

public import ConLeche.Model.Env.EnvModelS
import ConLeche.Verify.EnvWF
import ConLeche.Verify.InferLemmas

public section

/-!
# The value laws across an environment extension (task NOTERM, wave B)

`Model/RecRulesCons.lean`'s transports, on values (RECIPE deviation 2: `EnvModelS.agree` takes
the laws for the new model; the installs carry them over).  An extension `env ⊆ env'` keeps
every stored constant and adds no table (`EnvExtS`), and the new model agrees with the old one
on the stored names (`AgreeOn`).  Every law mentions the model only at stored names and at
stored terms, which resolve in `env` (`EnvWF`), so it reads alike in the two models
(`eval_congr_M`, `WD_congr_M`, `evalTele_congr_M`); its lookups are prefix lookups, forward
(`EnvExtS.find`) or, at a name the prefix stores, backward (`EnvExtS.back`).

This file carries the tower projection law (`towerOkS_ext`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ProjEntry ProjTable BVarIdx push
  ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

variable {V : Type w} [SetTheory V]

/-- **An environment extension**: every stored constant kept, no table added. -/
structure EnvExtS (env env' : Env) : Prop where
  find : ∀ n ci, env.find? n = some ci → env'.find? n = some ci
  table : ∀ T, env'.findTable? T = env.findTable? T

theorem EnvExtS.back {env env' : Env} (hx : EnvExtS env env') {n : Name} {ci : ConstantInfo}
    (hn : (env.find? n).isSome = true) (h : env'.find? n = some ci) : env.find? n = some ci := by
  obtain ⟨ci₀, h₀⟩ := Option.isSome_iff_exists.mp hn
  rw [h₀, ← Option.some.inj ((hx.find n ci₀ h₀).symm.trans h)]

theorem EnvExtS.findProj {env env' : Env} (hx : EnvExtS env env') (T : Name) (i : Nat) :
    env'.findProj? T i = env.findProj? T i := by
  unfold Env.findProj?; rw [hx.table]

/-! ## Reading alike in two agreeing models -/

section Congr

variable {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M') {φ : Name → Nat}
include hM

theorem evalTele_congr_M {σ : Nat → V} :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, e.constsResolve env = true →
      evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [evalTele]
    rw [eval_congr_M hM _ h.1]
    congr 1; funext a
    exact evalTele_congr_M n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_M n ρ rfl

end Congr

theorem constsResolve_piBody {env : Env} : ∀ (n : Nat) {e : Expr}, e.constsResolve env = true →
    (piBody n e).constsResolve env = true
  | 0, _, h => h
  | n + 1, .forallE _ _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsResolve_piBody n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

theorem constsResolve_piDom {env : Env} (n : Nat) {e : Expr} (h : e.constsResolve env = true) :
    (piDom n e).constsResolve env = true := by
  have hb := constsResolve_piBody n h
  unfold piDom
  split
  · next A _ heq =>
    rw [heq] at hb
    simp only [Expr.constsResolve, Bool.and_eq_true] at hb
    exact hb.1
  · exact hb

/-- A stored constant's level-instantiated type resolves. -/
theorem constsResolve_storedType {env : Env} (hwf : ConLeche.EnvWF env) {n : Name}
    {ci : ConstantInfo} (hf : env.find? n = some ci) (us : List Level) :
    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
      us).constsResolve env = true := by
  rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
  exact (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1

/-! ## The tower projection law -/

section Tower

variable {env env' : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}

theorem towerRowsAtS_back (hM : AgreeOn env M M') {u : Nat} {cty C : Expr} {nP idx : Nat}
    (hC : C.constsResolve env = true) (h : TowerRowsAtS M' φ u cty C nP idx) :
    TowerRowsAtS M φ u cty C nP idx := by
  intro j hj hc zs hfit
  unfold teleS at hfit
  rw [evalTele_congr_M hM _ _ hC] at hfit
  have := h j hj hc zs hfit
  rwa [← eval_congr_M hM _ (constsResolve_piDom _ hC)] at this

theorem towerGuardAtS_back (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hM : AgreeOn env M M') {entry : ProjEntry} {us : List Level} {cvC : ConstantVal}
    {nP nF : Nat} {iT : Name} (hfC : env.find? entry.ctor = some (.ctorInfo cvC nP nF iT))
    (hS : (env.find? entry.structName).isSome = true)
    (h : TowerGuardAtS env' M' φ entry us cvC) : TowerGuardAtS env M φ entry us cvC := by
  have hCr := constsResolve_storedType hwf hfC us
  simp only [ConstantInfo.toConstantVal] at hCr
  have hrows : ∀ u, RowsAtS M' φ entry us cvC u → RowsAtS M φ entry us cvC u :=
    fun u hr hs => towerRowsAtS_back hM hCr (hr hs)
  rcases h with ⟨cvT, caps, s, hf, hres, hz⟩ | hr | ⟨cvT, caps, u, hf, htow, hor⟩
  · exact .inl ⟨cvT, caps, s, hx.back hS hf, hres, hz⟩
  · exact .inr (.inl (hrows 0 hr))
  · have hf₀ := hx.back hS hf
    have hTr := constsResolve_storedType hwf hf₀ us
    simp only [ConstantInfo.toConstantVal] at hTr
    refine .inr (.inr ⟨cvT, caps, u, hf₀, ?_, hor.imp_right (hrows u)⟩)
    unfold evalS
    rw [eval_congr_M hM _ hTr]
    exact htow

theorem towerEntryLawS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hM : AgreeOn env M M') {T : Name} {i : Nat} {entry : ProjEntry}
    (hent : env.findProj? T i = some entry) (h : TowerEntryLawS env M φ T i entry) :
    TowerEntryLawS env' M' φ T i entry := by
  obtain ⟨h1, h2, h3, ⟨cvT, capsT, hT, hlT⟩, cvC, iT, hC, hlC, hlaw⟩ := h
  refine ⟨h1, h2, h3, ⟨cvT, capsT, hx.find _ _ hT, hlT⟩, cvC, iT, hx.find _ _ hC, hlC,
    fun us hus => ?_⟩
  obtain ⟨hA, hB⟩ := hlaw us hus
  have hTs : (env.find? T).isSome = true := by rw [hT]; rfl
  have hCs : (env.find? entry.ctor).isSome = true := by rw [hC]; rfl
  have hMT := hM T hTs
  have hMC := hM entry.ctor hCs
  have hbr : (entry.body.instantiateLevelParams entry.levelParams us).constsResolve env = true := by
    rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
    exact (ConLeche.projEntry_body_wf hwf hent).2.2.1
  have hCr := constsResolve_storedType hwf hC us
  simp only [ConstantInfo.toConstantVal] at hCr
  refine ⟨fun vs x hl hsp hne hxm hg => ?_, fun ys hl hsp hfit hne => ?_⟩
  · rw [← hMT] at hsp hne hxm
    obtain ⟨hf, hw, hm⟩ := hA vs x hl hsp hne hxm
      (hg.imp_left (towerGuardAtS_back hx hwf hM hC (by rw [h1]; exact hTs)))
    refine ⟨hf, ⟨(WD_congr_M hM _ hbr).mp hw.1, ?_⟩, ?_⟩
    · rw [← eval_congr_M hM _ hbr]; exact hw.2
    · rw [← eval_congr_M hM _ hbr]; exact hm
  · rw [← hMC] at hsp hne ⊢
    unfold teleS at hfit
    rw [← evalTele_congr_M hM _ _ hCr] at hfit
    exact hB ys hl hsp hfit hne

theorem towerTableLawS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hpo : ConLeche.ProjOkT env) (hM : AgreeOn env M M') {T : Name} {tbl : ProjTable}
    (htbl : env.findTable? T = some tbl) (h : TowerTableLawS env M φ T tbl) :
    TowerTableLawS env' M' φ T tbl := by
  obtain ⟨⟨cvT, capsT, hT, hlT⟩, heta⟩ := h
  refine ⟨⟨cvT, capsT, hx.find _ _ hT, hlT⟩, fun cvT' capsT' hT' us hus => ?_⟩
  have hTs : (env.find? T).isSome = true := by rw [hT]; rfl
  obtain ⟨hl, hc⟩ := heta cvT' capsT' (hx.back hTs hT') us hus
  obtain ⟨-, -, -, -, cvC, iTc, hfC, -, -⟩ := hpo T tbl htbl
  have hCs : (env.find? tbl.ctor).isSome = true := by rw [hfC]; rfl
  have hMT := hM T hTs
  have hMC := hM tbl.ctor hCs
  refine ⟨fun ts x hlen hfam hxm => ?_, fun he cvC' nPc nFc iT hfC' ts x hlen hfam hxm hne => ?_⟩
  · rw [← hMT] at hfam hxm
    rw [← hMC]
    exact hl ts x hlen hfam hxm
  · rw [← hMT] at hfam hxm
    have hfC₀ := hx.back hCs hfC'
    have hCr := constsResolve_storedType hwf hfC₀ us
    simp only [ConstantInfo.toConstantVal] at hCr
    unfold teleS
    rw [← evalTele_congr_M hM _ _ hCr]
    exact hc he cvC' nPc nFc iT hfC₀ ts x hlen hfam hxm hne

/-- **The tower projection law at an extension.** -/
theorem towerOkS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hpo : ConLeche.ProjOkT env) (hM : AgreeOn env M M') (h : TowerOkS env M φ) :
    TowerOkS env' M' φ where
  table T tbl hf := by
    rw [hx.table] at hf
    exact towerTableLawS_ext hx hwf hpo hM hf (h.table T tbl hf)
  entry T i entry hf := by
    rw [hx.findProj] at hf
    exact towerEntryLawS_ext hx hwf hM hf (h.entry T i entry hf)

end Tower

end ConLeche.Model
