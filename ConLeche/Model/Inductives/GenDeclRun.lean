module

public import ConLeche.Model.Inductives.GenRunRowsMF

public section

/-!
# The declared constructors' readings at a run (Gen bulk phase 2, sub-lane G5)

`genRun_decl` — `GenStageInputsS.decl` (`GenRecStageRun.lean`): every class's `j`-th declared
constructor reads as its clause (`GenDeclS`, `genDeclS_of`), with every syntactic input of
`genDeclS_of` from the run (`GenRecRun.ctor_decl`: `ClassCtorRun.hD`), the clause records
(`LfpCtorReadsS`/`LfpCapsS` of the class's datum, `TgtOutClsS.ctor_at`), the block's links
(`GenBlockLinkS`, `GenOutLinkS`, `GenMemCtorsS`) and the environment's well-formedness; the
result indices' reading (`GenDeclResS`) stays the block install's.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]
variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- A recorded clause's constructor `j` of member `t`: stored at the clause's parameter and
field counts, with its binders. -/
theorem lfp_ctor_stored {env : Env} {m : EnvModelS V env} {D : LfpDatumS V} (hD : D ∈ m.lfpBlocks)
    {t j : Nat} (ht : t < D.k) (hj : j < D.nctors t) :
    ∃ cv iT, env.find? (D.ctorName t j) = some (.ctorInfo cv D.nP (D.nF t j) iT) ∧
      (cv.type.stripPis (D.nP + D.nF t j)).isSome = true := by
  obtain ⟨-, -, -, ⟨-, hrdC⟩, ⟨-, hcC⟩⟩ := m.lfp_ok D hD
  obtain ⟨cv, iT, hf, -⟩ := hrdC t ht j hj
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hs⟩ := hcC t ht j hj
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl, -⟩ : cv = cv' ∧ D.nP = nPc ∧ D.nF t j = nF ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  exact ⟨cv, iT, hf, by rw [hs]; rfl⟩

/-- **`GenStageInputsS.decl` at a run**: every class's declared constructors read as the
clause's, from the run, the records, the links and `GenDeclResS`. -/
theorem genRun_decl
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLinkS mC R.g R.rd out.length DB)
    (O : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hres : ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclResS mC ψ R.g R.rd (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) c j) :
    ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclS mC ψ R.g R.rd (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) c j := by
  intro ψ c hc j hj
  -- the generator's constructor and the major's
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  obtain ⟨ctor, hctor, hcv, hnF, hD0⟩ := R.ctor_decl hx
  have hdc : ∀ a ∈ (genCi R.g R.rd c).ds, a.looseBVarsBounded 0 = true :=
    fun a ha => (hg.ds (genClsOf R.rd c) a ha).2
  simp only [TgtClsS.nCt] at hj
  cases hm : (genCi R.g R.rd c).member with
  | some t =>
    have hs' : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs'
    have hmt : (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c = t := by
      rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨ht, -, hlv, hds, -⟩ := L.mem c hc t hm
    have hjD : j < DB.nctors t := by rw [h1, hmt] at hj; exact hj
    obtain ⟨cv, iT, hf, hs⟩ := lfp_ctor_stored L.hD ht hjD
    obtain ⟨hnm, nP', iT', hf'⟩ := (hM c hc t hm).2 j ctor hctor
    rw [hnm] at hf
    rw [hf] at hf'
    obtain ⟨rfl, -, hnF', -⟩ : cv = ctor.1 ∧ DB.nP = nP' ∧ DB.nF t j = ctor.2 ∧ iT = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 = ctor.1.type := by
      simp [ConLeche.targetCtorAt, hm]
    refine genDeclS_of (C := genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (T0 := ctor.1.type)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; exact L.hD
    · rw [h1, hmt]; exact ht
    · simp only [TgtClsS.nCt]; rw [h1, hmt]; exact hjD
    · rw [h1, hmt, hnm]; exact hf
    · rw [h1, hmt]; exact hs
    · rw [h2, h1]; exact declared_lev_member mC.M ψ DB.nP ctor.1.type
    · rw [h1, hmt]; exact hs
    · rw [h1, hds, hg.params_len, L.nP]
    · rw [← hT0]; exact hD0
    · rw [h1, hmt, hnF, hnF']
    · rw [h1, hmt, hcv, hnm]
    · rw [h1, h2, hlv, List.map_map]; rfl
    · exact (genClsReadS_member (Dc := Dc) (mc := mc) (cvc := cvc) (ψ := ψ) hg L hc hm).ps_eq
    · have := hres ψ c hc j (by simp only [TgtClsS.nCt]; rw [h1, hmt]; exact hjD)
      exact this
  | none =>
    obtain ⟨hrec, hul, hlen, hidx, hids⟩ := O c hc hm
    obtain ⟨h1, h2, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    obtain ⟨hjD, ⟨iT, hf⟩, hnPc, hnF', hlpC, hlpI⟩ := hrec.ctor_at hctor
    obtain ⟨cv0, iT0, hf0, hs0⟩ := lfp_ctor_stored hrec.hD hrec.hmm hjD
    rw [hf] at hf0
    obtain ⟨rfl, -⟩ : ctor.1 = cv0 ∧ iT = iT0 := by
      injection hf0 with h; injection h with h1 h2 h3 h4; exact ⟨h1, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 =
        ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls := by
      simp [ConLeche.targetCtorAt, hm]
    have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf)
    have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
    have hul' : (genCi R.g R.rd c).lvls.length = ctor.1.levelParams.length := by
      rw [hul, hlpI, hlpC]
    have hψ : (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).ψ c = Level.assign ctor.1.levelParams
        ((genCi R.g R.rd c).lvls.map (Level.eval ψ)) := by
      rw [h2, hlpI, ← hlpC]; rfl
    have hname := ConLeche.Env.find?_name hf
    refine genDeclS_of (C := genClsS mC.M ψ R.g R.rd DB Dc mc cvc)
      (T0 := ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; exact hrec.hD
    · rw [h1, h3]; exact hrec.hmm
    · simp only [TgtClsS.nCt]; rw [h1, h3]; exact hjD
    · rw [h1, h3, ← hnPc, ← hnF']; exact hf
    · rw [h1, h3]; exact hs0
    · rw [hψ, h1]; exact declared_lev_out mC.M ψ (Dc c).nP hul' hdef
    · rw [h1, h3]; exact stripPis_instLevels _ _ _ hs0
    · rw [h1]; exact hlen
    · rw [← hT0]; exact hD0
    · rw [h1, h3, hnF, hnF']
    · rw [h1, h3, hcv]; exact hname
    · rw [h1, hψ, ← hlpC]
      exact (map_assign_self (by rw [hlpC, ← hlpI]; exact hrec.hnd)
        (by simp [hul'])).symm
    · exact (genClsReadS_out (DB := DB) (ψ := ψ) hm hrec hul hlen hidx (hids ψ)).ps_eq
    · have := hres ψ c hc j (by simp only [TgtClsS.nCt]; rw [h1, h3]; exact hjD)
      exact this

end ConLeche.Model
