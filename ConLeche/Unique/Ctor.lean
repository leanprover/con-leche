module

public import ConLeche.Unique.RunSide
import ConLeche.Unique.IotaRun
import ConLeche.Unique.Input
import ConLeche.Unique.Run
import ConLeche.Unique.Extend
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Model.RuleEqsSound

public section

/-!
# The constructors' membership from the run (task #643)

Step 5′(d): in a model `M'` of the block's own clauses, constructor `(t, j)` at the parameters
and fitting fields lies in its class's carrier at the indices the generator reads
(`RunView.ctorMem`).  The constructor's declared type is a `∀` over the parameters and the
fields ending in its member at the parameter variables and its result indices
(`ctorRun_at`); its parameter domains are definitionally the head former's, so parameters
fitting the block's parameter telescope fit them (`ctorPars_of_run`, at the formers'
environment valued by `M'`, `blockFormers_ofM`); its field telescope at the parameters is the
generator's `tyD` (`instPisWith` at the canonical parameter variables); its result indices,
read at de Bruijn variables, are the generator's opened ones (`getAppArgs_instPisWith`,
`getAppArgs_openPisAtFvars`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen ClassCtor σ₀ ρ₀
  mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **A class's generator constructor is its table's**: constructor `j` of class `t` is the
class's `j`-th constructor, its field telescope that constructor's type at the class's
parameters. -/
theorem RunView.ctorOf (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    {t j : Nat} (hts : t < R.g.slots.length) (hj : j < (R.g.ctors.getD t []).length) :
    ∃ ctor, (R.g.cls.getD t default).ctors[j]? = some ctor ∧ (ctorAt R.g t j).cv = ctor.1 ∧
      (ctorAt R.g t j).nF = ctor.2 ∧
      ConLeche.instPisWith (R.g.cls.getD t default).ds
        (ConLeche.targetCtorAt (R.g.cls.getD t default) ctor.1) = some (ctorAt R.g t j).tyD := by
  have hx : (R.g.ctors.getD t [])[j]? = some (ctorAt R.g t j) := by
    unfold ctorAt genCtorAt
    rw [genClsOf_idRd hts, List.getD_eq_getElem?_getD (l := R.g.ctors.getD t []) (i := j),
      List.getElem?_eq_getElem hj]
    rfl
  generalize ctorAt R.g t j = x at hx ⊢
  obtain ⟨hlx, hallx⟩ := ConLeche.classesCtors_run R.hctors
  have htl : t < R.Ms.length := by
    refine Nat.lt_of_not_ge fun hge => ?_
    have : (R.g.ctors.getD t []) = [] := by
      show (R.ctors.getD t []) = []
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this] at hx; simp at hx
  obtain ⟨xs, hxs, hcs⟩ := hallx t (R.Ms[t]) (List.getElem?_eq_getElem htl)
  obtain ⟨hlc, hallc⟩ := ConLeche.classCtorsOf_run hcs
  have hxs' : R.g.ctors.getD t [] = xs := by
    show R.ctors.getD t [] = xs; rw [List.getD_eq_getElem?_getD, hxs]; rfl
  rw [hxs'] at hx
  have hjc : j < (R.Ms[t]).ctors.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rw [hlc] at this; exact this
  obtain ⟨x', hx', ⟨CR⟩⟩ := hallc j _ (List.getElem?_eq_getElem hjc)
  obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
  have hgc : R.g.cls.getD t default = R.Ms[t] := by
    show R.Ms.getD t default = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]; rfl
  have hD := CR.hD
  rw [Nat.zero_add] at hD
  rw [hgc]
  refine ⟨(R.Ms[t]).ctors[j], List.getElem?_eq_getElem hjc, ?_, ?_, ?_⟩
  · rw [CR.hx]
  · rw [CR.hx]
  · have hgc'' : R.Ms.getD t default = R.Ms[t] := hgc
    rw [hgc''] at hD
    exact hD

/-- `Level.assign` at the parameters' own values reads them back. -/
theorem assign_map_self (φ : Name → Nat) : ∀ (lps : List Name) {n : Name}, n ∈ lps →
    Level.assign lps (lps.map φ) n = φ n
  | [], _, h => nomatch h
  | a :: as, n, h => by
    simp only [List.map_cons, Level.assign]
    by_cases han : a = n
    · subst han; simp
    · simp only [han, ↓reduceIte]
      exact assign_map_self φ as (List.mem_of_ne_of_mem (Ne.symm han) h)

/-- The parameter variables seen from under `nF` field binders read back the parameters. -/
theorem structPsAt_eval {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {ρ : ConLeche.BVarIdx → V} {ps fs : List V} {nP nF : Nat} (hpl : ps.length = nP)
    (hfl : fs.length = nF) :
    (ConLeche.structPsAt nF nP).map (eval M φ σ (pushList fs (pushList ps ρ))) = ps := by
  refine List.ext_getElem (by simp [ConLeche.structPsAt, hpl]) fun k h1 h2 => ?_
  simp only [ConLeche.structPsAt, List.getElem_map, List.getElem_range, eval_bvar]
  simp only [ConLeche.structPsAt, List.length_map, List.length_range] at h1
  rw [pushList_ge fs _ _ (by omega), hfl,
    show nF + nP - 1 - k - nF = nP - 1 - k by omega, pushList_rev ps ρ hpl k h1]

/-- `instPisWith` keeps the rest of a long enough `∀`-telescope. -/
theorem stripPis_instPisWith : ∀ (ds : List Expr) {F r : Expr} (n : Nat),
    ConLeche.instPisWith ds F = some r → (F.stripPis (ds.length + n)).isSome = true →
    (r.stripPis n).isSome = true
  | [], F, r, n, h, hs => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h; simpa using hs
  | a :: as, F, r, n, h, hs => by
    cases F with
    | forallE D B =>
      simp only [ConLeche.instPisWith] at h
      refine stripPis_instPisWith as n h ?_
      simp only [List.length_cons, show as.length + 1 + n = (as.length + n) + 1 by omega,
        Expr.stripPis, Option.isSome_map] at hs
      exact Expr.stripPis_instantiate1_isSome _ 0 hs
    | _ => simp [ConLeche.instPisWith] at h

/-- **A constructor lies in its class's carrier** (step 5′(d)): in a model `M'` of the block's
formers and constructors (`hF`, `hC`, `RunView.inputs`) agreeing with the pre-block model,
constructor `(t, j)` at parameters fitting the block's parameter telescope and fields fitting its
field telescope lies in class `t`'s carrier at the indices the generator reads. -/
theorem RunView.ctorMem (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < v.p₁.k → ∀ vals : List Nat, vals.length = v.p₁.lps.length →
      M' (blkMem v.p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkMem v.p₁ c).declared.type)
    (hC : ∀ c, c < v.p₁.k → ∀ j, j < (blkMem v.p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = v.p₁.lps.length →
      M' (blkCtor v.p₁ c j).1.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkCtor v.p₁ c j).1.type)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    {t j : Nat} (ht : t < R.g.cls.length) (hts : t < R.g.slots.length)
    (hj : j < (R.g.ctors.getD t []).length)
    {fs : List V} (hfs : FitsS (ftOf M' φ R.g ps t j) fs) :
    appList (cvOf M' φ R.g ps t j) fs ∈ˢ rX M' φ R.g ps t (resOf M' φ R.g ps t j fs) := by
  -- the class: member `i`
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
  obtain ⟨ms, -, hclv, hcds, hcnPc, hcctors, i, hmi, hmsi, -, hind⟩ := v.memberCls R hMt hmem
  have hik : i < v.p₁.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem v.p₁ i = ms := by
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hmsi]; rfl
  -- the constructor: `blkCtor v.p₁ i j`
  obtain ⟨ctor, hctorj, hxcv, hxnF, hD⟩ := v.ctorOf R hts hj
  have hD' : ConLeche.instPisWith (R.g.cls.getD t default).ds ctor.1.type =
      some (ctorAt R.g t j).tyD := by
    have : ConLeche.targetCtorAt (R.g.cls.getD t default) ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  rw [hcctors] at hctorj
  have hj' : j < (blkMem v.p₁ i).ctors.length := by
    rw [hbm]; exact (List.getElem?_eq_some_iff.mp hctorj).1
  have hbc : blkCtor v.p₁ i j = ctor := by
    unfold blkCtor; rw [hbm, List.getD_eq_getElem?_getD, hctorj]; rfl
  subst hbc
  obtain ⟨hcc, ⟨bs, es, hst⟩, -⟩ := ctorRun_at v.hCtors hik hj'
  obtain ⟨-, -, hbC, hfC, -, -, hlpC, hrC, -⟩ := ConLeche.checkConstantVal_inv hcc
  rw [← hxnF] at hst
  obtain ⟨hkm, -, hklps, -, -, -⟩ := blockInds_keeps v.hInd
  have hcl : (blkCtor v.p₁ i j).1.levelParams = v.p₁.lps := by
    rw [hklps]; refine v.hClps _ ?_
    have := blkCtor_mem_allCtors hik hj'
    unfold BlockShape.allCtors at this ⊢; rw [← hkm]; exact this
  -- the parameters and their values
  obtain ⟨hpl, hpv⟩ := v.params_fvars
  have hdb : ∀ a ∈ (R.g.cls.getD t default).ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : (R.g.cls.getD t default).ds.length = v.p₁.nP := by
    rw [hcds, List.length_take, hpl]; omega
  have hnP : v.p₁.nP ≤ ps.length := by rw [hps]; exact Nat.le_refl _
  have hdv : ∀ xs : List V, xs.take v.p₁.nP = ps → v.p₁.nP ≤ xs.length →
      (R.g.cls.getD t default).ds.map (eval M' φ (setFs σ₀ 0 xs) ρ₀) = ps := by
    intro xs hx hl
    rw [hcds, v.params_eval hl, hx]
  have hdv0 := hdv ps (List.take_of_length_le (by rw [hps]; exact Nat.le_refl _)) hnP
  -- the constructor's value at the parameters
  have hcv : cvOf M' φ R.g ps t j = appList (M' (blkCtor v.p₁ i j).1.name
      ((v.p₁.lps.map Level.param).map (Level.eval φ))) ps := by
    unfold cvOf; rw [hclv, hdv0, hxcv]
  have hrX : ∀ is, rX M' φ R.g ps t is = appList (M' (v.p₁.memberNames.getD i .anonymous)
      ((v.p₁.lps.map Level.param).map (Level.eval φ))) (ps ++ is) := by
    intro is; unfold rX; rw [hclv, hdv0, hind]
  have hψ : ∀ n ∈ (blkCtor v.p₁ i j).1.levelParams,
      Level.assign v.p₁.lps ((v.p₁.lps.map Level.param).map (Level.eval φ)) n = φ n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact assign_map_self φ _ (hcl ▸ hn)
  have hCm := hC i hik j hj' ((v.p₁.lps.map Level.param).map (Level.eval φ)) (by simp)
  rw [eval_congr_φ hψ ρ₀ hlpC] at hCm
  -- through the parameters
  obtain ⟨mF, hagF, hoffF, -, -, hagF'⟩ :=
    blockFormers_ofM m hoff hcov v.hInd v.hAt v.hlps v.hresM v.hnd M' hag hF
  have hpC : FitsS (evalTele M' φ σ₀ v.p₁.nP ρ₀ (blkCtor v.p₁ i j).1.type) ps := by
    have := ctorPars_of_run m hoff mF hagF hoffF [] v.hInd v.hAt v.hCtors hik hj' φ ps hpf
    rwa [teleS, evalTele_congr_M hagF' _ _ hrC] at this
  have hsτ : ((blkCtor v.p₁ i j).1.type.stripPis (v.p₁.nP + (ctorAt R.g t j).nF)).isSome = true := by
    rw [hst]; rfl
  obtain ⟨hsP, hsF⟩ := stripPis_add_isSome _ _ hsτ
  rw [eval_piTele v.p₁.nP ρ₀ hsP] at hCm
  have h1 := appList_mem _ hCm hpC
  rw [eval_piTele _ (pushList ps ρ₀) hsF] at h1
  -- through the fields
  have hfl : fs.length = (ctorAt R.g t j).nF := FitsS.length hfs
  have hsτ' : ((blkCtor v.p₁ i j).1.type.stripPis
      ((R.g.cls.getD t default).ds.length + (ctorAt R.g t j).nF)).isSome = true := by
    rw [hdl]; exact hsτ
  have hfs' : FitsS (evalTele M' φ σ₀ (ctorAt R.g t j).nF (pushList ps ρ₀)
      (piBody v.p₁.nP (blkCtor v.p₁ i j).1.type)) fs := by
    have hti := (evalTele_instPisWith (M := M') (φ := φ) (setFs σ₀ 0 ps) _ ρ₀ _ hD' hdb hsτ').1
    unfold ftOf at hfs
    rw [hti, hdv0, hdl, evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hfC)] at hfs
    exact hfs
  have h2 := appList_mem _ h1 hfs'
  rw [← appList_append] at h2
  -- the result
  obtain ⟨hTe, hbl⟩ := stripPis_eq_foldr _ hst
  have hpb : piBody (v.p₁.nP + (ctorAt R.g t j).nF) (blkCtor v.p₁ i j).1.type =
      Expr.mkAppN (.const (v.p₁.memberNames.getD i .anonymous) (v.p₁.lps.map .param))
        (ConLeche.structPsAt (ctorAt R.g t j).nF v.p₁.nP ++ es) := by
    rw [hTe, ← hbl, piBody_foldr]
  have hσ : ∀ (σ : Nat → V) (ρ : ConLeche.BVarIdx → V),
      (piBody (v.p₁.nP + (ctorAt R.g t j).nF) (blkCtor v.p₁ i j).1.type).getAppArgs.map
        (eval M' φ σ ρ) =
      (piBody (v.p₁.nP + (ctorAt R.g t j).nF) (blkCtor v.p₁ i j).1.type).getAppArgs.map
        (eval M' φ σ₀ ρ) := by
    intro σ ρ
    refine List.map_congr_left fun a ha => ?_
    exact eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) _
      (Expr.fvarsBelow_getAppArgs _ (fvarsBelow_zero_of_hasFvar (hasFvar_piBody _ hfC)) a ha)
  have hargs : (piBody (v.p₁.nP + (ctorAt R.g t j).nF) (blkCtor v.p₁ i j).1.type).getAppArgs =
      ConLeche.structPsAt (ctorAt R.g t j).nF v.p₁.nP ++ es := by
    rw [hpb, Expr.getAppArgs_mkAppN]; rfl
  -- the generator's indices are the constructor's
  have hsD := stripPis_instPisWith _ _ hD' hsτ'
  obtain ⟨fvs, body, hop⟩ := openPisAtFvars_of_stripPis _ R.g.pre.length hsD
  have hres : ctorRes R.g (ctorAt R.g t j) = body := by unfold ctorRes; rw [hop]; rfl
  have hch : ConstHead (piBody ((R.g.cls.getD t default).ds.length + (ctorAt R.g t j).nF)
      (blkCtor v.p₁ i j).1.type) := ⟨_, _, by rw [hdl, hpb, Expr.getAppFn_mkAppN]; rfl⟩
  have hpre := (ClassGen.prefixBinders_scoped S.genScoped S.genScoped.pre).1
  have hxT : ctorAt R.g t j ∈ R.g.ctors.getD t [] := by
    unfold ctorAt genCtorAt
    rw [genClsOf_idRd hts, List.getD_eq_getElem?_getD (l := R.g.ctors.getD t []) (i := j),
      List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have htyF : Expr.fvarsBelow R.g.pre.length (ctorAt R.g t j).tyD :=
    ConLeche.Expr.fvarsBelow_mono (by omega) (S.genScoped.tyD t _ hxT).1.fvarsBelow
  have hxl : (xs0 R.g ps).length = R.g.pre.length := by simp [xs0, hps, hpre]
  obtain ⟨hcT, hargsT⟩ := getAppArgs_instPisWith (M := M') (φ := φ) (setFs σ₀ 0 (xs0 R.g ps)) _ _
    hD' hdb hsτ' hch
  have ho := (getAppArgs_openPisAtFvars (M := M') (φ := φ) ρ₀ _ (setFs σ₀ 0 (xs0 R.g ps)) hop
    htyF hcT).2 fs hfl
  have hresv : resOf M' φ R.g ps t j fs =
      es.map (eval M' φ σ₀ (pushList fs (pushList ps ρ₀))) := by
    unfold resOf
    rw [hres, setFs_append, Nat.zero_add, hxl, List.map_drop, ho, hargsT ρ₀ fs hfl,
      hdv (xs0 R.g ps) (by unfold xs0; exact List.take_left' hps) (by rw [hxl, hpre]; omega),
      hdl, hσ, hargs, hcnPc, List.map_append, List.drop_left' (by simp [ConLeche.structPsAt])]
  rw [hcv, hrX, hresv]
  rw [← piBody_add, hpb, eval_mkAppN_appList, eval_const, List.map_append,
    structPsAt_eval (nP := v.p₁.nP) hps hfl] at h2
  rw [← appList_append]
  exact h2

/-- **`RunRest` from the run**: the constructors' membership (`RunView.ctorMem`) in a model of
the block, at every elimination level. -/
theorem RunView.runRest {nPd : Nat} (v : RunView env block p₀ env₂)
    (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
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
    obtain ⟨hF, hC, -⟩ := v.inputs hdp M' B.clauses
    obtain ⟨-, -, -, hlpd, -⟩ := blockFormer_facts v.hInd v.hAt v.hlps R.hk
    have hpf' : FitsS (evalTele m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        σ₀ v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps := by
      rwa [evalTele_congr_φ (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) _ _ hlpd] at hpf
    exact v.ctorMem R S hplainB m hoff hcov B.agree hF hC hps hpf' ht (L.lt_slots ht) hj hfs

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
    (hpf : FitsS (evalTele m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) σ₀
      v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    (hW : (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).sig.WF)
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
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i) := by
  have lay := fun {M' : Name → List Nat → V} (B : BlockModel v m M') => by
    obtain ⟨hF, hC, hRR⟩ := v.inputs hdp M' B.clauses
    obtain ⟨hty, -, -⟩ := v.reads R m hoff hcov M' B.agree hF hC B.ctorOff
      (fun rc h vals hl => (hRR rc h vals hl).1)
    exact v.layout R S hplainB
      (G := (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).sig)
      rfl (fun _ _ => rfl) M' hty (GenStageRun.recs_lps R)
  exact v.plain_iso_read hdp R S hplainB m hoff hcov hnd _ hps hW hlv B₁ B₂
    (fun ℓ => ⟨H₁ ℓ, v.runSide R S hplainB hnd B₁.agree hps hpf (lay B₁)
      (v.runRest hdp R S hplainB m hoff hcov hnd hps hpf B₁ (lay B₁) ℓ)
      fun t ht i hi => IsTy_of_mem_univ (hX₁ t ht i hi)⟩)
    (fun ℓ => ⟨H₂ ℓ, v.runSide R S hplainB hnd B₂.agree hps hpf (lay B₂)
      (v.runRest hdp R S hplainB m hoff hcov hnd hps hpf B₂ (lay B₂) ℓ)
      fun t ht i hi => IsTy_of_mem_univ (hX₂ t ht i hi)⟩) hwP hX₁ hX₂

end ConLeche.Unique
