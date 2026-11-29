module

public import ConLeche.Model.Inductives.BlockReadS

public section

/-!
# A uniform block's record `LfpOkS`, from its check's facts (task NOTERM, L5 Block)

What the uniform block install hands to `EnvModelS.addLfp`: the lfp clause and the four
records of the read datum `BlockDataS.ofStored` (`BlockReadS.lean`) at a model whose block
names are the set leaves (`BlockRepS.lean`).  The old route (`DeclBlockStep`'s
`blockLfpClause_of_records` + `blockCtorReads_of` + the stored/caps facts) produced the same
conjunction over the Term datum.

The hypotheses are exactly what only the block's check shows: the clause's obligations
(`lfpClause`'s), the members' and constructors' stored shapes, the crests' resolution (in the formers' environment `env₀`, read off the members at a model agreeing with `M₀` there, `AgreeOff`) and their
bodies (the hole applied to the result indices), the constructors' parameter telescopes, and
the record `LfpCtorResS` (the converse parameter clause `hparsC`, the result indices `hresIdx`),
and, for `LfpFamParsS`, the formers' parameter telescopes read alike at `M` and `M₀` (`hformT`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {M₀ : Name → List Nat → V} {names lps : List Name} {k nP : Nat} {resSort : Level}
  {nIdx : Nat → Nat} {formerTy : Nat → Expr} {u : Nat → (Name → Nat) → Nat}
  {nctors : Nat → Nat} {ctorName : Nat → Nat → Name} {nF : Nat → Nat → Nat}
  {crest : Nat → Nat → Expr} {idxArgs : Nat → Nat → List Expr}

/-- **A uniform block's records** (see the module docstring). -/
theorem BlockDataS.ofStored_lfpOk {env env₀ : Env} {M : Name → List Nat → V}
    (hM : AgreeOff env₀ names M₀ M)
    -- the clause (`BlockDataS.lfpClause`, at a model whose block names are the leaves)
    (hclause : LfpClauseS M (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy
      u nctors ctorName nF crest idxArgs).toLfp)
    (hlen : names.length = k)
    -- the members, stored
    (hmem : ∀ mm, mm < k → ∃ cv caps, env.find? (names.getD mm .anonymous) = some (.indInfo cv caps) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = formerTy mm) ∧
      (∀ ψ : Name → Nat, evalS M ψ cv.type = evalS M₀ ψ (formerTy mm)) ∧
      cv.levelParams = lps ∧ nP + nIdx mm = caps.nparams + caps.nIdx ∧
      ((formerTy mm).stripPis (nP + nIdx mm)).isSome = true ∧
      (∃ s : Level, piBody (nP + nIdx mm) (formerTy mm) = .sort s ∧
        ∀ ψ : Name → Nat, s.eval ψ = resSort.eval ψ) ∧
      (∀ ψ : Name → Nat, resSort.eval ψ = 0 → (ConLeche.formerZ cv).holds ψ = true))
    (hres : ∀ ψ₁ ψ₂ : Name → Nat, (∀ q ∈ lps, ψ₁ q = ψ₂ q) → resSort.eval ψ₁ = resSort.eval ψ₂)
    -- the constructors, stored
    (hctor : ∀ c, c < k → ∀ j, j < nctors c → ∃ cv iT ty,
      env.find? (ctorName c j) = some (.ctorInfo cv nP (nF c j) iT) ∧
      cv.type.hasFvar = false ∧ cv.levelParams = lps ∧
      (∀ (ψ : Name → Nat) (ps : List V), FitsS (teleS M₀ ψ nP (formerTy 0)) ps →
        (cv.type.stripPis nP).isSome = true → FitsS (teleS M ψ nP cv.type) ps) ∧
      ConLeche.nestCanonCrest names (cv.levelParams.map .param) nP cv.type = some (crest c j) ∧
      (crest c j).nestOcc names 0 0 = false ∧ ((crest c j).stripPis (nF c j)).isSome = true ∧
      piBody (nF c j) (crest c j) = Expr.mkAppN (.fvar (nP + c) ty) (idxArgs c j) ∧
      (crest c j).constsResolve env₀ = true ∧ (∀ a ∈ idxArgs c j, a.constsResolve env₀ = true) ∧
      ∃ (bs es : List Expr), cv.type.stripPis (nP + nF c j)
        = some (bs, Expr.mkAppN (.const (names.getD c .anonymous) (cv.levelParams.map .param))
            (ConLeche.structPsAt (nF c j) nP ++ es)))
    -- the constructors read back (`LfpCtorResS`): their parameter binders fit only where the
    -- block's parameters do, and their conclusions' index arguments are the result indices
    (hparsC : LfpCtorParsS env M (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx
      formerTy u nctors ctorName nF crest idxArgs).toLfp)
    (hresIdx : LfpResIdxS env M (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx
      formerTy u nctors ctorName nF crest idxArgs).toLfp)
    -- the formers' parameter telescopes read alike at both models (`LfpFamParsS`)
    (hformT : ∀ mm, mm < k → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS (teleS M ψ nP (formerTy mm)) ps → FitsS (teleS M₀ ψ nP (formerTy mm)) ps) :
    LfpOkS env M (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs).toLfp := by
  refine ⟨hclause, ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_,
    ⟨hlen, fun c hc j hj => ?_⟩, ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, ⟨hparsC, hresIdx⟩,
    fun mm hmm cv caps hf hdh ψ ps hp => ?_⟩
  · obtain ⟨cv, caps, hf, -⟩ := hmem mm hmm
    exact ⟨cv, caps, hf⟩
  · obtain ⟨cv, iT, -, hf, -⟩ := hctor c hc j hj
    exact ⟨cv, _, _, iT, hf⟩
  · obtain ⟨cv, caps, hf, hsy, hty, hlps, hn, hstrip, ⟨s, hbody, hs⟩, -⟩ := hmem mm hmm
    refine ⟨cv, caps, hf, hlps, hn, fun hd => ⟨by rw [← hn, hsy hd]; exact hstrip,
      s, by rw [← hn, hsy hd]; exact hbody⟩, fun ψ => ?_, fun ψ₁ ψ₂ hag => ?_⟩
    · rw [hty ψ]
      exact ofStored_former_eval (names := names) (lps := lps) (k := k) (u := u) (nctors := nctors)
        (ctorName := ctorName) (nF := nF) (crest := crest) (idxArgs := idxArgs) hstrip hbody hs ψ
    · exact hres ψ₁ ψ₂ (by rw [← hlps]; exact hag)
  · obtain ⟨cv, iT, ty, hf, hfv, hlps, hpars, hA, hocc, hsA, hbody, hAr, hargs, -⟩ :=
      hctor c hc j hj
    refine ⟨cv, iT, hf, hfv, hlps, hpars, crest c j, hA, hocc, hsA,
      ⟨ty, idxArgs c j, hbody, fun ψ ps hs fs _ =>
        List.map_congr_left fun a ha => eval_congr_off hM _ (hargs a ha)
          (nestOcc_mkAppN_args _ (hbody ▸ nestOcc_piBody (nF c j) hocc) a ha)⟩,
      fun ψ ps hs hp _ _ => ?_⟩
    obtain ⟨hT, hb⟩ := ofStored_ctor_reads (names := names) (lps := lps) (k := k)
      (resSort := resSort) (nIdx := nIdx) (formerTy := formerTy) (u := u) (nctors := nctors)
      (ctorName := ctorName) (nP := nP) hM hAr hocc hargs hbody ψ ps hs hp.length_eq
    exact ⟨hT, fun fs _ => hb fs⟩
  · obtain ⟨cv, caps, hf, -, -, -, hn, -, -, hz⟩ := hmem mm hmm
    exact ⟨cv, caps, hf, hz, hn⟩
  · obtain ⟨cv, iT, ty, hf, -, -, -, -, -, -, -, -, -, hsh⟩ := hctor c hc j hj
    exact ⟨cv, nP, nF c j, iT, hf, hsh⟩
  · obtain ⟨cv', caps', hf', hsy, -⟩ := hmem mm hmm
    have hf'' : env.find? (names.getD mm .anonymous) = some (.indInfo cv caps) := hf
    rw [hf'] at hf''
    obtain ⟨rfl, rfl⟩ : cv' = cv ∧ caps' = caps := by simpa using hf''
    rw [hsy hdh] at hp
    exact (hclause.parsFit mm hmm ψ ps).mp (hformT mm hmm ψ ps hp)

end ConLeche.Model
