module

public import ConLeche.Unique.Ctor
import ConLeche.Unique.IotaRun
import ConLeche.Unique.Input
import ConLeche.Unique.Run
import ConLeche.Unique.Extend
import ConLeche.Model.Inductives.BlockCtors

public section

/-!
# The plain-block theorem from the run (task #643)

Step 5′(d)–(f): the plain-block theorem `RunView.plain_iso_run` with the run's facts discharged
but for the typing lemma's (`TypingSide` per model, `SigTyping` for the signature: result and
callee indices fit their classes' index telescopes), the block's spec (`RunView.specWF`, from
`hSF`), the declaration step's `hreads`, `hnd`, the plain-block restriction (`hplainB`) and
the parameters' fit (`hpf`, the theorem's quantifier domain).  The constructors lie in their carriers (`RunView.runRest`, from `RunView.ctorMem`); a
recursive field's class is a class (`runTSig_tg_lt`, from the layout); the carriers lie in the
block's universe (`RunView.carrier_mem`, from the formers' clauses), hence in `univ w` at every
`w` above it.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen ClassCtor σ₀ ρ₀
  mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **The typing lemma's signature piece**: a constructor's result indices and its recursive
fields' callee indices fit their classes' index telescopes. -/
structure SigTyping (T : TSig V) : Prop where
  res_mem : ∀ c j s, c < T.K → j < T.nC c → T.sig.S c j s → T.sig.I c (T.sig.res c j s)
  ix_mem : ∀ c j s r a, c < T.K → j < T.nC c → T.sig.S c j s → r < T.sig.nR c j →
    T.sig.P c j s r a → T.sig.I (T.sig.tg c j r) (T.sig.ix c j s r a)

/-- **A recursive field's class is a class** of the run's signature (the layout's motive slots). -/
theorem runTSig_tg_lt {g : ClassGen} {ps : List V} {M₀ : Name → List Nat → V} {φ₀ : Name → Nat}
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout g (runTSig M₀ φ₀ g ps).sig rof rlvls) :
    ∀ c j r, c < (runTSig M₀ φ₀ g ps).sig.K → j < (runTSig M₀ φ₀ g ps).sig.nC c →
      r < (runTSig M₀ φ₀ g ps).sig.nR c j →
      (runTSig M₀ φ₀ g ps).sig.tg c j r < (runTSig M₀ φ₀ g ps).sig.K := by
  intro c j r hc hj hr
  have hrl : r < (ctorAt g c j).recs.length := by rw [recs_length]; exact hr
  have hq := L.rec_lt hc hj (List.getElem_mem hrl)
  show genRecIdx (idRd g) (((ctorAt g c j).recs.getD r default).2.1) < _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some,
    genRecIdx_idRd (L.lt_slots hq)]
  exact hq

/-- The run's signature is well formed, given the typing lemma's piece. -/
theorem SigTyping.wf {g : ClassGen} {ps : List V} {M₀ : Name → List Nat → V} {φ₀ : Name → Nat}
    (H : SigTyping (runTSig M₀ φ₀ g ps)) {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout g (runTSig M₀ φ₀ g ps).sig rof rlvls) : (runTSig M₀ φ₀ g ps).sig.WF :=
  ⟨H.res_mem, runTSig_tg_lt L, H.ix_mem⟩

/-- **A plain class's carrier lies in the block's universe** at indices fitting its index
telescope: the former's value at the parameters and the indices, by its clause. -/
theorem _root_.ConLeche.RunView.carrier_mem (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M)
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < v.p₁.k → ∀ vals : List Nat, vals.length = v.p₁.lps.length →
      M' (blkMem v.p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkMem v.p₁ c).declared.type)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    {t : Nat} (ht : t < R.g.cls.length) {is : List V}
    (his : FitsS ((runTSig m.M φ R.g ps).IT t) is) :
    rX M' φ R.g ps t is ∈ˢ (univ (v.p₁.resSort.eval φ) : V) := by
  obtain ⟨i, hik, hmi, hnI, key⟩ := v.clsTy_eval hSF R hplainB hps ht
  obtain ⟨ms, -, hclv, hcds, -, -, i', hmi', -, -, hind⟩ := v.memberAt hSF R hplainB ht
  obtain rfl : i' = i := Option.some.inj (hmi'.symm.trans hmi)
  have hnP : v.p₁.nP ≤ ps.length := by rw [hps]; exact Nat.le_refl _
  have hrX : rX M' φ R.g ps t is = appList (M' (blkMem v.p₁ i').cvT.name
      ((v.p₁.lps.map Level.param).map (Level.eval φ))) (ps ++ is) := by
    unfold rX
    rw [hclv, hcds, v.params_eval hSF R hnP, List.take_of_length_le (by rw [hps]; exact Nat.le_refl _), hind, memberNames_getD hik]
  rw [hrX]
  have W := v.specWF (v.genRunAt hSF R) hSF
  have FF := W.formerFacts hik
  simp only [ConLeche.RunView.spec_p] at FF
  obtain ⟨-, -, -, hlpd, ⟨s, bs, hst, -⟩⟩ := FF
  have hresD : (blkMem v.p₁ i').declared.type.constsResolve env = true :=
    (W.declared _ (blkMem_mem hik)).2.2.1.resolves
  have hsem := W.formerSem m hoff hik
  simp only [ConLeche.RunView.spec_p] at hsem
  have hψ : ∀ n ∈ v.p₁.lps,
      Level.assign v.p₁.lps ((v.p₁.lps.map Level.param).map (Level.eval φ)) n = φ n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact assign_map_self φ _ hn
  have hFm := hF i' hik ((v.p₁.lps.map Level.param).map (Level.eval φ)) (by simp)
  rw [← eval_congr_M hag ρ₀ hresD,
    (hsem (Level.assign v.p₁.lps ((v.p₁.lps.map Level.param).map (Level.eval φ)))).1,
    eval_congr_φ hψ ρ₀ hlpd, (hsem φ).2] at hFm
  have hsP := (stripPis_add_isSome v.p₁.nP _ (e := (blkMem v.p₁ i').cvT.type)
    (by rw [hst]; rfl)).1
  have hpar := (W.formerParsFit m hoff hik φ ps).mpr hpf
  have hidx := his
  change FitsS (evalTele m.M φ (setFs σ₀ 0 ps) (R.g.cls.getD t default).nIdx ρ₀ (clsTy R.g t))
    is at hidx
  rw [key, hnI] at hidx
  have hfit := (fitsS_evalTele_add (M := m.M) (φ := φ) (σ := σ₀) v.p₁.nP (blkMem v.p₁ i').nIdx
    (ρ := ρ₀) hsP (by rw [hps]; rfl)).mpr ⟨hpar, hidx⟩
  exact appList_mem _ hFm hfit

/-- **`RunRest` from the run**: the constructors' membership (`RunView.ctorMem`) in a model of
the block, at every elimination level. -/
theorem _root_.ConLeche.RunView.runRest {nPd : Nat} (v : RunView env block p₀ env₂)
    (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps v.p₁).Nodup) {lvals : List Nat}
    {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS (evalTele m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) σ₀
      v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    {M' : Name → List Nat → V} (B : BlockModel v m M') {rof : Nat → Option Name}
    {rlvls : List Level}
    (L : Layout R.g (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
      R.g ps).sig rof rlvls) (ℓ : Nat) :
    RunRest R.g ps (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
      R.g ps) M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) where
  ctorMem t j fs ht hj hfs := by
    obtain ⟨hF, hC, -⟩ := (v.specWF (v.genRunAt hSF R) hSF).inputs (v.specOf _) hdp M' B.clauses
    have hFF := (v.specWF (v.genRunAt hSF R) hSF).formerFacts (v.specWF (v.genRunAt hSF R) hSF).hk
    simp only [ConLeche.RunView.spec_p] at hFF
    obtain ⟨-, -, -, hlpd, -⟩ := hFF
    have hpf' : FitsS (evalTele m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        σ₀ v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps := by
      rwa [evalTele_congr_φ (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) _ _ hlpd] at hpf
    exact v.ctorMem R hSF hplainB m hoff hcov B.agree hF hC hps hpf' ht (L.lt_slots ht) hj hfs

/-- **The plain block's uniqueness theorem, carriers and constructor values the models' own**: the
signature is `runTSig` read in the pre-block model at the block's level values `φ₀` (elimination
level `0`), each model's algebra its carriers `rX` and constructor values `cvOf` at `φ₀`. -/
theorem _root_.ConLeche.RunView.plain_iso_run {nPd : Nat} (v : RunView env block p₀ env₂)
    (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps v.p₁).Nodup) {lvals : List Nat} (hlv : lvals.length = v.p₁.lps.length)
    {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS (evalTele m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) σ₀
      v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    (hWT : SigTyping (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps))
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel v m M₁) (B₂ : BlockModel v m M₂)
    (H₁ : ∀ ℓ, TypingSide R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps))
    (H₂ : ∀ ℓ, TypingSide R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps))
    {w : Nat} (hwP : v.p₁.large = false → w = 0)
    (hw : v.p₁.resSort.eval (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) ≤ w) :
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
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i) := by
  have lay := v.layout R hSF hplainB
    (G := (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).sig)
    rfl (fun _ _ => rfl) (GenStageRun.recs_lps R)
  have hX := fun {M' : Name → List Nat → V} (B : BlockModel v m M') c (hc : c < R.g.cls.length) i
      (hi : FitsS ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
        R.g ps).IT c) i) =>
    univ_mono hw _ (v.carrier_mem hSF R hplainB m hoff B.agree ((v.specWF (v.genRunAt hSF R) hSF).inputs (v.specOf _) hdp M' B.clauses).1 hps hpf hc hi)
  have hX₁ := hX B₁
  have hX₂ := hX B₂
  exact v.plain_iso_read hdp R hSF hreads hplainB m hoff hcov hnd _ hps (hWT.wf lay) hlv B₁ B₂
    (fun ℓ => ⟨H₁ ℓ, v.runSide R hSF hplainB hnd B₁.agree hps hpf lay
      (v.runRest hdp R hSF hplainB m hoff hcov hnd hps hpf B₁ lay ℓ)
      fun t ht i hi => IsTy_of_mem_univ (hX₁ t ht i hi)⟩)
    (fun ℓ => ⟨H₂ ℓ, v.runSide R hSF hplainB hnd B₂.agree hps hpf lay
      (v.runRest hdp R hSF hplainB m hoff hcov hnd hps hpf B₂ lay ℓ)
      fun t ht i hi => IsTy_of_mem_univ (hX₂ t ht i hi)⟩) hwP hX₁ hX₂

end ConLeche.Unique
