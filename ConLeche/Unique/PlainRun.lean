module

public import ConLeche.Unique.Ctor
import ConLeche.Unique.IotaRun
import ConLeche.Unique.Input
import ConLeche.Unique.Run
import ConLeche.Unique.Extend
import ConLeche.Unique.IhRead
import ConLeche.Unique.IxMem
import ConLeche.Model.Inductives.BlockCtors

public section

/-!
# The plain-block theorem from the run (task #643)

Step 5′(d)–(f): the plain-block theorem `SpecWF.plain_iso_run` with the run's facts discharged
but for the result indices' fit to their class's index telescope (`hres`, the typing lemma's
signature piece `SigTyping.res_mem`; the callee indices' fit is `SpecWF.ixMem`, each model's
`TypingSide` is `SpecWF.typingSide`), the block's spec (`SpecWF`, reading the
recognised block: `BlockSpec.Of`), the declaration step's `hreads`, the plain-block restriction (`hplainB`) and
the parameters' fit (`hpf`, the theorem's quantifier domain).  The constructors lie in their carriers (`SpecWF.runRest`, from `SpecWF.ctorMem`); a
recursive field's class is a class (`runTSig_tg_lt`, from the layout); the carriers lie in the
block's universe (`SpecWF.carrier_mem`, from the formers' clauses), hence in `univ w` at every
`w` above it.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen ClassCtor σ₀ ρ₀
  mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

variable {env : Env} {s : ConLeche.BlockSpec} {block : List ConstantInfo} {p₀ : BlockShape}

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
theorem _root_.ConLeche.SpecWF.carrier_mem (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M)
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t : Nat} (ht : t < s.g.cls.length) {is : List V}
    (his : FitsS ((runTSig m.M φ s.g ps).IT t) is) :
    rX M' φ s.g ps t is ∈ˢ (univ (s.p.resSort.eval φ) : V) := by
  obtain ⟨i, hik, hmi, hnI, key⟩ := W.clsTy_eval hplainB hps ht
  obtain ⟨ms, -, hclv, hcds, -, -, i', hmi', -, -, hind⟩ := W.memberAt hplainB ht
  obtain rfl : i' = i := Option.some.inj (hmi'.symm.trans hmi)
  have hps' : ps.length = s.p.nP := hps.trans W.gnP
  have hnP : s.p.nP ≤ ps.length := Nat.le_of_eq hps'.symm
  have hrX : rX M' φ s.g ps t is = appList (M' (blkMem s.p i').cvT.name
      ((s.p.lps.map Level.param).map (Level.eval φ))) (ps ++ is) := by
    unfold rX
    rw [hclv, hcds, W.params_eval hnP, List.take_of_length_le (Nat.le_of_eq hps'), hind, memberNames_getD hik]
  rw [hrX]
  have FF := W.formerFacts hik
  obtain ⟨-, -, -, hlpd, ⟨u, bs, hst, -⟩⟩ := FF
  have hresD : (blkMem s.p i').declared.type.constsResolve env = true :=
    (W.declared _ (blkMem_mem hik)).2.2.1.resolves
  have hsem := W.formerSem m hoff hik
  have hψ : ∀ n ∈ s.p.lps,
      Level.assign s.p.lps ((s.p.lps.map Level.param).map (Level.eval φ)) n = φ n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact assign_map_self φ _ hn
  have hFm := hF i' hik ((s.p.lps.map Level.param).map (Level.eval φ)) (by simp)
  rw [← eval_congr_M hag ρ₀ hresD,
    (hsem (Level.assign s.p.lps ((s.p.lps.map Level.param).map (Level.eval φ)))).1,
    eval_congr_φ hψ ρ₀ hlpd, (hsem φ).2] at hFm
  have hsP := (stripPis_add_isSome s.p.nP _ (e := (blkMem s.p i').cvT.type)
    (by rw [hst]; rfl)).1
  have hpar := (W.formerParsFit m hoff hik φ ps).mpr hpf
  have hidx := his
  change FitsS (evalTele m.M φ (setFs σ₀ 0 ps) (s.g.cls.getD t default).nIdx ρ₀ (clsTy s.g t))
    is at hidx
  rw [key, hnI] at hidx
  have hfit := (fitsS_evalTele_add (M := m.M) (φ := φ) (σ := σ₀) s.p.nP (blkMem s.p i').nIdx
    (ρ := ρ₀) hsP hps').mpr ⟨hpar, hidx⟩
  exact appList_mem _ hFm hfit

/-- **`RunRest` from the run**: the constructors' membership (`SpecWF.ctorMem`) in a model of
the block, at every elimination level. -/
theorem _root_.ConLeche.SpecWF.runRest {nPd : Nat} (W : ConLeche.SpecWF env s) (hO : s.Of p₀)
    (hdp : ConLeche.readBlock nPd block = .ok p₀) {Q : List ConLeche.ProjTable}
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps s.p).Nodup) {lvals : List Nat}
    {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) σ₀
      s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {M' : Name → List Nat → V} (B : BlockModel s block Q m M') {rof : Nat → Option Name}
    {rlvls : List Level}
    (L : Layout s.g (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
      s.g ps).sig rof rlvls) (ℓ : Nat) :
    RunRest s.g ps (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
      s.g ps) M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals)) where
  ctorMem t j fs ht hj hfs := by
    obtain ⟨hF, hC, -⟩ := W.inputs hO hdp M' B.clauses
    have hFF := W.formerFacts W.hk
    obtain ⟨-, -, -, hlpd, -⟩ := hFF
    have hpf' : FitsS (evalTele m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
        σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps := by
      rwa [evalTele_congr_φ (φ' := Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
        (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) _ _ hlpd] at hpf
    exact W.ctorMem hplainB m hoff hcov B.agree hF hC hps hpf' ht (L.lt_slots ht) hj hfs

omit [SetTheory V] in
/-- **The recursors' level parameters are distinct**: a stream recursor (member 0's) is checked,
at the recursors' level parameters (`SpecWF.recLps`). -/
theorem _root_.ConLeche.SpecWF.recLpsNodup (W : ConLeche.SpecWF env s) :
    (ConLeche.recLps s.p).Nodup := by
  obtain ⟨rc, hrc, -⟩ := W.recOwn 0 W.hk
  have h := (W.recChecked rc hrc).lpsNodup
  rw [W.recLps rc hrc] at h
  exact ConLeche.nodup_of_nameNodup h

/-- **The plain block's uniqueness theorem, carriers and constructor values the models' own**: the
signature is `runTSig` read in the pre-block model at the block's level values `φ₀` (elimination
level `0`), each model's algebra its carriers `rX` and constructor values `cvOf` at `φ₀`. -/
theorem _root_.ConLeche.SpecWF.plain_iso_run {nPd : Nat} (W : ConLeche.SpecWF env s) (hO : s.Of p₀)
    (hdp : ConLeche.readBlock nPd block = .ok p₀) (Q : List ConLeche.ProjTable)
    (hreads : ConLeche.blockReadsOk (s.installed env Q).find? p₀ = .ok ()) (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {lvals : List Nat} (hlv : lvals.length = s.p.lps.length)
    {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) σ₀
      s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    (hres : ∀ c j sv, c < (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
        s.g ps).K →
      j < (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps).nC c →
      (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps).sig.S c j sv →
      (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps).sig.I c
        ((runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps).sig.res
          c j sv))
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel s block Q m M₁) (B₂ : BlockModel s block Q m M₂)
    {w : Nat} (hwP : s.p.large = false → w = 0)
    (hw : s.p.resSort.eval (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) ≤ w) :
    ∀ c, c < s.g.cls.length → ∀ i,
      FitsS ((runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
        s.g ps).IT c) i →
      IsBij (Rel
        (runAlg (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)
          (rX M₁ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)
          (cvOf M₁ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps))
        (runAlg (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)
          (rX M₂ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)
          (cvOf M₂ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)) c i)
        (rX M₁ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps c i)
        (rX M₂ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps c i) := by
  have hnd := W.recLpsNodup
  have lay := W.layout hplainB
    (G := (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps).sig)
    rfl (fun _ _ => rfl) W.recLps
  have hX := fun {M' : Name → List Nat → V} (B : BlockModel s block Q m M') c (hc : c < s.g.cls.length) i
      (hi : FitsS ((runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
        s.g ps).IT c) i) =>
    univ_mono hw _ (W.carrier_mem hplainB m hoff B.agree (W.inputs hO hdp M' B.clauses).1 hps hpf hc hi)
  have hX₁ := hX B₁
  have hX₂ := hX B₂
  have hφ : ∀ ℓ, ∀ n ∈ s.p.lps, Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals) n =
      Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals) n :=
    fun ℓ n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm
  have hpfℓ : ∀ ℓ, FitsS (evalTele m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
      σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps := fun ℓ => by
    obtain ⟨-, -, -, hlpd, -⟩ := W.formerFacts W.hk
    rwa [evalTele_congr_φ (φ' := Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
      (fun n hn => (hφ ℓ n hn).symm) _ _ hlpd] at hpf
  have H := fun {M' : Name → List Nat → V} (B : BlockModel s block Q m M') ℓ =>
    W.typingSide hplainB m hoff hcov B.agree (W.inputs hO hdp M' B.clauses).1 (hφ ℓ) (hφ ℓ) hps
      (hpfℓ ℓ) lay
  have hWT : SigTyping (runTSig m.M (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
      s.g ps) :=
    ⟨hres, W.ixMem hplainB m hoff hcov B₁.agree (W.inputs hO hdp _ B₁.clauses).1 hps hpf lay⟩
  exact W.plain_iso_read hO hdp Q hreads hplainB m hoff hcov hnd _ hps (hWT.wf lay) hlv B₁ B₂
    (fun ℓ => ⟨H B₁ ℓ, W.runSide hplainB hnd B₁.agree hps hpf lay
      (W.runRest hO hdp hplainB m hoff hcov hnd hps hpf B₁ lay ℓ)
      fun t ht i hi => IsTy_of_mem_univ (hX₁ t ht i hi)⟩)
    (fun ℓ => ⟨H B₂ ℓ, W.runSide hplainB hnd B₂.agree hps hpf lay
      (W.runRest hO hdp hplainB m hoff hcov hnd hps hpf B₂ lay ℓ)
      fun t ht i hi => IsTy_of_mem_univ (hX₂ t ht i hi)⟩) hwP hX₁ hX₂

end ConLeche.Unique
