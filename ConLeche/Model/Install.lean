module

public import ConLeche.Model.BasisStepS
public import ConLeche.Model.RecRulesConsS
public import ConLeche.Model.NatEqsS
public import ConLeche.Model.DivModS
public import ConLeche.Model.Env.CanonCrestS

public section

/-!
# The fold's install kit on values (task NOTERM, L6a)

The old file extended `EnvModelM` by one fresh constant through `denote` crossings
(`ModelExt`, `denote_cons_mono`, `ConsHead`, `coreCons`).  On values an extension is
`EnvModelS.consS`/`basisCons` (`Model/BasisConsS.lean`, `Model/BasisStepS.lean`) and the old
laws cross by `eval_congr_M`; what the fold needs beyond that is here:

* **the transports the cons steps take as one bundle** (`consTransportS : ConsTransportS V`):
  L4's `natOpsS_cons_fresh`/`divModS_cons_fresh`, L3's `recRuleLawS_ext`/`towerOkS_ext` and
  the block records' `LfpOkS.transport`, at the extension by one fresh constant
  (`EnvExtS.consC`);
* **the laws along an agreement at the same environment** (`EnvLawsS.agree`): a model's value
  off the stored names is free;
* **the base valuation off the stored names** (`baseM`): `Eq` is equality (`eqRel`), every
  other name is the point.  The rules tier's literal rows (`RulesS.NatOpRowS`) have no
  storedness premise, so they need an unstored operation to read as the point, and the ι
  statement of `ConLeche/IsModel.lean` reads an unstored `Eq` as equality.  `EnvModelS.normalize`
  re-values a model there (`OffBase`), keeping everything else.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The extension by one fresh constant -/

/-- **A fresh cons is an extension**: every lookup kept, and no table added (a table is of a
stored structure, `TableWF`, so none is at the fresh name). -/
theorem EnvExtS.consC {env : Env} (hwf : ConLeche.EnvWF env) {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none) : EnvExtS env (env.consC c₀) where
  find n ci hf := ConLeche.Env.find?_cons_of_fresh hfresh hf
  table T := by
    by_cases hT : c₀.name = T
    · subst hT
      have h₀ : env.findTable? c₀.name = none := by
        unfold Env.findTable?; rw [hfresh]; rfl
      rw [h₀]
      unfold Env.findTable?
      split
      · refine List.find?_eq_none.mpr fun t ht he => ?_
        have hs := (hwf.tables t ht).1
        rw [show t.structName = c₀.name from by simpa using he, hfresh] at hs
        exact nomatch hs
      · rfl
    · unfold Env.findTable?
      rw [find?_consC_ne hT]

/-- The identity extension. -/
theorem EnvExtS.refl (env : Env) : EnvExtS env env := ⟨fun _ _ h => h, fun _ => rfl⟩

/-! ## The transports of the cons bundle -/

/-- **The fresh-cons transports** (`ConsTransportS`), from their owners' lemmas. -/
theorem consTransportS : ConsTransportS V where
  nat_ops := fun m _ _ hfresh _ hag hn => natOpsS_cons_fresh m.laws.nat_ops hfresh hag hn
  div_mod := fun m _ _ hfresh _ hag hn => divModS_cons_fresh m.laws.div_mod hfresh hag hn
  rec_rows := fun m _ _ hfresh _ hag _ _ _ _ _ _ _ hf _ hrl =>
    recRuleLawS_ext (EnvExtS.consC m.wf hfresh) m.wf m.laws.rec_ctors hag hf hrl
      (m.laws.rec_rules _ _ _ _ _ _ _ hf _ hrl)
  tower_ok := fun m _ _ hfresh _ hag φ =>
    towerOkS_ext (EnvExtS.consC m.wf hfresh) m.wf m.laws.proj_ok hag (m.laws.tower_ok φ)
  lfp := fun m _ _ hfresh _ hag D hD =>
    LfpOkS.transport m.wf hag (fun _ _ hf _ => ConLeche.Env.find?_cons_of_fresh hfresh hf)
      (m.lfp_ok D hD)

/-! ## The laws along an agreement at one environment -/

/-- **The laws read the model only at stored names**: they hold in every model agreeing with
this one there. -/
theorem EnvLawsS.agree {env : Env} (hwf : ConLeche.EnvWF env) {M M' : Name → List Nat → V}
    (h : EnvLawsS V env M) (hM : AgreeOn env M M') : EnvLawsS V env M' where
  proj_ok := h.proj_ok
  rec_ctors := h.rec_ctors
  nat_heads hs := by
    obtain ⟨cvN, caps, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN, hfZ, hfS, -⟩ :=
      ConLeche.natLitSupported_inv hs
    have h1 : (env.find? ConLeche.natName).isSome = true := by rw [hfN]; rfl
    have h2 : (env.find? ConLeche.natZeroName).isSome = true := by rw [hfZ]; rfl
    have h3 : (env.find? ConLeche.natSuccName).isSome = true := by rw [hfS]; rfl
    rw [← hM _ h1, ← hM _ h2, ← hM _ h3]
    exact h.nat_heads hs
  nat_ops c hcN ci hf := by
    obtain ⟨hg, hpin, hlaws⟩ := h.nat_ops c hcN ci hf
    obtain ⟨hN, -, -, -, -⟩ := ConLeche.Verify.natOpGuard_stored hg hpin
    obtain ⟨ciN, hfN, -⟩ := ConLeche.Verify.storedNoLevels_exists hN
    have hNs : (env.find? ConLeche.natName).isSome = true := by rw [hfN]; rfl
    have hcs : (env.find? c).isSome = true := by rw [hf]; rfl
    refine ⟨hg, hpin, fun eq hq φ x y hx hy => ?_⟩
    obtain ⟨h1, h2⟩ := natOpEquations_frag_of_guard hg hpin eq hq
    rw [← hM _ hNs] at hx hy
    rw [← eval_congr_M hM ρ₀ (constsResolve_of_natFragOk hcs hNs h1),
      ← eval_congr_M hM ρ₀ (constsResolve_of_natFragOk hcs hNs h2)]
    exact hlaws eq hq φ x y hx hy
  div_mod c hcN ci hf := by
    obtain ⟨hg, hpin, hclauses⟩ := h.div_mod c hcN ci hf
    have hstored := dmValNames_stored hcN hg (by simp [hf])
    have hmove : ∀ n ∈ dmValNames c, M n = M' n := fun n hn => hM n (hstored n hn)
    have hnat : M ConLeche.natName = M' ConLeche.natName := hmove _ (by simp [dmValNames])
    refine ⟨hg, hpin, fun x y hx hy => ?_⟩
    rw [← hnat] at hx hy
    exact (divModClausesV_congr hcN (fun n hn => by rw [hmove n hn])).mp (hclauses x y hx hy)
  eq_law ci p hf hl u A a b hA ha hb := by
    rw [← hM _ (by rw [hf]; rfl)]
    exact h.eq_law ci p hf hl u A a b hA ha hb
  rec_rules := recRulesS_ext (EnvExtS.refl env) hwf h.rec_ctors hM h.rec_rules
    fun _ _ _ _ _ _ _ hf hn => by rw [hf] at hn; exact nomatch hn
  reduce_ops c hc cv hf hp := by
    obtain ⟨hs, hid⟩ := h.reduce_ops c hc cv hf hp
    refine ⟨hs, fun vals x hx => ?_⟩
    rw [← hM _ hs] at hx
    rw [← hM c (by rw [hf]; rfl)]
    exact hid vals x hx
  tower_ok φ := towerOkS_ext (EnvExtS.refl env) hwf h.proj_ok hM (h.tower_ok φ)
  basis_pinned n ci hf hres := by
    obtain ⟨h1, h2, h3⟩ := h.basis_pinned n ci hf hres
    exact ⟨h1, h2, fun vals x hl hp => by rw [← hM n (by rw [hf]; rfl)]; exact h3 vals x hl hp⟩

/-! ## The base valuation -/

/-- **Equality at the universe `k`**: `@Eq.{k} A a b` is the truth value of `a = b`. -/
noncomputable def eqRel (k : Nat) : V :=
  lamV (univ k) fun A => lamV A fun a => lamV A fun b => eqv a b

/-- **The value of a name no constant is stored at**: `Eq` is equality, any other name the
point. -/
noncomputable def baseM : Name → List Nat → V := fun n vals =>
  if n = ConLeche.eqName then eqRel (vals.headD 0) else pt

/-- **An unstored `Eq` reads as equality**: at a type of the universe and two of its members,
its triple application is the truth value of their equality. -/
theorem baseM_eq_app {k : Nat} {T L R : V} (hT : T ∈ˢ (univ k : V)) (hL : L ∈ˢ T) (hR : R ∈ˢ T) :
    app (app (app (baseM ConLeche.eqName [k]) T) L) R = eqv L R := by
  simp only [baseM, ite_true, List.headD_cons, eqRel]
  rw [app_lamV hT, app_lamV hL, app_lamV hR]

/-- **A model off the stored names is the base valuation.** -/
@[expose] def OffBase (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ n, env.find? n = none → M n = baseM n

/-- An unstored name other than `Eq` is the point. -/
theorem OffBase.pt {env : Env} {M : Name → List Nat → V} (h : OffBase env M) {n : Name}
    (hn : env.find? n = none) (hne : n ≠ ConLeche.eqName) (vals : List Nat) :
    M n vals = pt := by
  rw [h n hn]; simp [baseM, hne]

/-- The model re-valued off the stored names. -/
@[expose] noncomputable def normM (env : Env) (M : Name → List Nat → V) : Name → List Nat → V :=
  fun n => if (env.find? n).isSome then M n else baseM n

theorem agreeOn_normM (env : Env) (M : Name → List Nat → V) : AgreeOn env M (normM env M) :=
  fun n hn => by simp [normM, hn]

theorem offBase_normM (env : Env) (M : Name → List Nat → V) : OffBase env (normM env M) :=
  fun n hn => by simp [normM, hn]

/-- **The model re-valued off the stored names** (`OffBase`): its laws, its records and its
values at the stored names are the model's. -/
@[expose] noncomputable def EnvModelS.normalize {env : Env} (m : EnvModelS V env) :
    EnvModelS V env :=
  m.agree (agreeOn_normM env m.M) (m.laws.agree m.wf (agreeOn_normM env m.M))
    fun D hD => LfpOkS.transport m.wf (agreeOn_normM env m.M) (fun _ _ hf _ => hf)
      (m.lfp_ok D hD)

theorem EnvModelS.normalize_M {env : Env} (m : EnvModelS V env) :
    m.normalize.M = normM env m.M := rfl

theorem EnvModelS.normalize_lfpBlocks {env : Env} (m : EnvModelS V env) :
    m.normalize.lfpBlocks = m.lfpBlocks := rfl

theorem EnvModelS.normalize_offBase {env : Env} (m : EnvModelS V env) :
    OffBase env m.normalize.M := offBase_normM env m.M

theorem EnvModelS.normalize_agree {env : Env} (m : EnvModelS V env) :
    AgreeOn env m.M m.normalize.M := agreeOn_normM env m.M

/-- **The base model of the empty environment**: every name at the base valuation. -/
@[expose] noncomputable def EnvModelS.base : EnvModelS V Env.empty :=
  (EnvModelS.empty (V := V)).agree (M' := baseM) (fun n hn => by
      rw [show Env.empty.find? n = none from rfl] at hn; exact nomatch hn)
    ((EnvModelS.empty (V := V)).laws.agree (EnvModelS.empty (V := V)).wf fun n hn => by
      rw [show Env.empty.find? n = none from rfl] at hn; exact nomatch hn)
    fun D hD => LfpOkS.transport (EnvModelS.empty (V := V)).wf (fun n hn => by
      rw [show Env.empty.find? n = none from rfl] at hn; exact nomatch hn) (fun _ _ hf _ => hf)
      ((EnvModelS.empty (V := V)).lfp_ok D hD)

theorem EnvModelS.base_M : (EnvModelS.base (V := V)).M = baseM := rfl

theorem EnvModelS.base_lfpBlocks : (EnvModelS.base (V := V)).lfpBlocks = [] := rfl

end ConLeche.Model
