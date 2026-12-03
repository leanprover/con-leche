module

public import ConLeche.Unique.RunSig
import ConLeche.Unique.IotaRun

public section

/-!
# The run side from the run (task #643)

Step 5′: the `RunSide` facts of `RunSig.lean`, discharged from the run where they are the run's.
A plain block's classes are its members at the block's level parameters and the canonical
parameters (`RunView.plainCls`), so a model's carriers `rX` and constructor values `cvOf` read
the level values only at the block's level parameters: at every elimination level they are the
ones at `ℓ = 0` (`RunView.rX_elim`, `RunView.cvOf_elim`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen σ₀ ρ₀ mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **A plain block's class**: at the block's level parameters and the canonical parameters. -/
theorem RunView.plainCls (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) {t : Nat} (ht : t < R.g.cls.length) :
    (R.g.cls.getD t default).lvls = v.p₁.lps.map .param ∧
      (R.g.cls.getD t default).ds = v.ctx.params.take v.p₁.nP := by
  have hMt : R.Ms[t]? = some (R.g.cls.getD t default) := by
    show R.Ms[t]? = some (R.Ms.getD t default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < R.Ms.length from ht)]
    rfl
  have hmem : (R.g.cls.getD t default).member.isSome = true := by
    obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
    have htl : t < v.Ms.length := by
      have := (List.getElem?_eq_some_iff.mp hMt).1; omega
    obtain ⟨nfs, hMt', -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
    rw [Option.some.inj (hMt.symm.trans hMt')]
    exact hplainB v.Ms[t] (List.getElem_mem htl)
  obtain ⟨-, -, hclv, hcds, -⟩ := v.memberCls R hMt hmem
  exact ⟨hclv, hcds⟩

/-- The recursors' level values agree with the block's on the block's level parameters. -/
theorem assign_elimVals {p : BlockShape} (hnd : (ConLeche.recLps p).Nodup) {ℓ : Nat}
    {lvals : List Nat} {n : Name} (hn : n ∈ p.lps) :
    Level.assign (ConLeche.recLps p) (elimVals p ℓ lvals) n = Level.assign p.lps lvals n := by
  unfold ConLeche.recLps elimVals at *
  split
  · rename_i hl
    simp only [hl] at hnd
    have hne : p.elim ≠ n := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hn)
    simp [Level.assign, hne]
  · rfl

/-- The block's level parameters, evaluated. -/
theorem lps_eval {lps : List Name} {φ φ' : Name → Nat} (h : ∀ n ∈ lps, φ n = φ' n) :
    (lps.map Level.param).map (Level.eval φ) = (lps.map Level.param).map (Level.eval φ') := by
  simp only [List.map_map]
  exact List.map_congr_left fun n hn => by simp [Level.eval, h n hn]

/-- **The carriers read the level values only at the block's level parameters.** -/
theorem RunView.rX_elim (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) (hnd : (ConLeche.recLps v.p₁).Nodup)
    (M' : Name → List Nat → V) {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    (ℓ ℓ' : Nat) (t : Nat) (is : List V) :
    rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) R.g ps t is =
      rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals)) R.g ps t is := by
  by_cases ht : t < R.g.cls.length
  · obtain ⟨hlv, hds⟩ := v.plainCls R hplainB ht
    unfold rX
    rw [hlv, hds, v.params_eval (by rw [hps]; exact Nat.le_refl _), v.params_eval (by rw [hps]; exact Nat.le_refl _),
      lps_eval (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals))
        fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm]
  · have : R.g.cls.getD t default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; rfl
    unfold rX; rw [this]; rfl

/-- **The constructor values read the level values only at the block's level parameters.** -/
theorem RunView.cvOf_elim (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) (hnd : (ConLeche.recLps v.p₁).Nodup)
    (M' : Name → List Nat → V) {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    (ℓ ℓ' : Nat) (t j : Nat) :
    cvOf M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) R.g ps t j =
      cvOf M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals)) R.g ps t j := by
  by_cases ht : t < R.g.cls.length
  · obtain ⟨hlv, hds⟩ := v.plainCls R hplainB ht
    unfold cvOf
    rw [hlv, hds, v.params_eval (by rw [hps]; exact Nat.le_refl _), v.params_eval (by rw [hps]; exact Nat.le_refl _),
      lps_eval (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals))
        fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm]
  · have : R.g.cls.getD t default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; rfl
    unfold cvOf; rw [this]; rfl

/-- **The run's facts about a model at one level-value assignment**, the carriers and constructor
values its own (`RunSide` without the level-invariant fields, which `RunView.runSide` supplies). -/
structure RunRest (g : ClassGen) (ps : List V) (T : TSig V) (M' : Name → List Nat → V)
    (φ : Name → Nat) : Prop where
  IT : ∀ t i, t < T.K → (FitsS (T.IT t) i ↔
    FitsS (evalTele M' φ (setFs σ₀ 0 ps) _ ρ₀ (clsTy g t) :
      TeleS V (g.cls.getD t default).nIdx) i)
  ihX : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    ∀ r (h : r < (genIhd M' φ g (idRd g) (xs0 g ps) t j fs).length) a,
      FitsS (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].tele a →
      (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].x a =
        appList ((recOf (T.ks t j) fs).getD r empty) a
  ctorMem : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    appList (cvOf M' φ g ps t j) fs ∈ˢ rX M' φ g ps t (resOf M' φ g ps t j fs)
  params : ∀ k, k < g.nP → ps.getD k empty ∈ˢ
    eval M' φ (setFs σ₀ 0 ps) ρ₀ (g.pre.getD k default)

/-- **`RunSide` from the rest**: the carriers and constructor values at elimination level `0`
serve every level. -/
theorem RunView.runSide (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) (hnd : (ConLeche.recLps v.p₁).Nodup)
    {M' : Name → List Nat → V} {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    {T : TSig V} {ℓ : Nat}
    (hR : RunRest R.g ps T M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)))
    (hX : ∀ t, t < T.K → ∀ i, FitsS (T.IT t) i → IsTy
      (rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps t i)) :
    RunSide R.g ps T M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
      (rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
      (cvOf M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) where
  IT := hR.IT
  ihX := hR.ihX
  ctorMem t j fs ht hj hfs := by
    rw [v.cvOf_elim R hplainB hnd M' hps 0 ℓ, v.rX_elim R hplainB hnd M' hps 0 ℓ]
    exact hR.ctorMem t j fs ht hj hfs
  carrier t is := v.rX_elim R hplainB hnd M' hps 0 ℓ t is
  cvEq t j := v.cvOf_elim R hplainB hnd M' hps ℓ 0 t j
  Xty := hX
  params := hR.params

/-- **The plain block's uniqueness theorem, carriers and constructor values the models' own**: the
signature is `runTSig` read in the pre-block model at the block's level values `φ₀` (elimination
level `0`), each model's algebra its carriers `rX` and constructor values `cvOf` at `φ₀`. -/
theorem RunView.plain_iso_run {nPd : Nat} (v : RunView env block p₀ env₂)
    (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps v.p₁).Nodup) {lvals : List Nat} (hlv : lvals.length = v.p₁.lps.length)
    {ps : List V} (hps : ps.length = R.g.nP)
    (hW : (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).sig.WF)
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel v m M₁) (B₂ : BlockModel v m M₂)
    (H₁ : ∀ ℓ, TypingSide R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) ∧
      RunRest R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)))
    (H₂ : ∀ ℓ, TypingSide R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) ∧
      RunRest R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)))
    {w : Nat} (hwP : v.p₁.large = false → w = 0)
    (hX₁ : ∀ c, c < R.g.cls.length → ∀ i, FitsS
      ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).IT c) i →
      rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i ∈ˢ
        (univ w : V))
    (hX₂ : ∀ c, c < R.g.cls.length → ∀ i, FitsS
      ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).IT c) i →
      rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i ∈ˢ
        (univ w : V)) :
    ∀ c, c < R.g.cls.length → ∀ i,
      FitsS ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
        R.g ps).IT c) i →
      IsBij (Rel
        (runAlg (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (cvOf M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps))
        (runAlg (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (cvOf M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)) c i)
        (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i)
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i) :=
  v.plain_iso_read hdp R S hplainB m hoff hcov hnd _ hps hW hlv B₁ B₂
    (fun ℓ => ⟨(H₁ ℓ).1, v.runSide R hplainB hnd hps (H₁ ℓ).2
      fun t ht i hi => IsTy_of_mem_univ (hX₁ t ht i hi)⟩)
    (fun ℓ => ⟨(H₂ ℓ).1, v.runSide R hplainB hnd hps (H₂ ℓ).2
      fun t ht i hi => IsTy_of_mem_univ (hX₂ t ht i hi)⟩) hwP hX₁ hX₂

end ConLeche.Unique
