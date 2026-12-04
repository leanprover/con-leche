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
(`SpecWF.ctorMem`).  The constructor's declared type is a `∀` over the parameters and the
fields ending in its member at the parameter variables and its result indices
(`SpecWF.ctor`); its parameter domains are definitionally the head former's, so parameters
fitting the block's parameter telescope fit them (`SpecWF.ctorParsFit`, at the formers'
environment valued by `M'`, `SpecWF.formersModel`); its field telescope at the parameters is the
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

variable {env : Env} {s : ConLeche.BlockSpec}

/-- **A class's generator constructor is its table's**: constructor `j` of class `t` is the
class's `j`-th constructor, its field telescope that constructor's type at the class's
parameters. -/
theorem _root_.ConLeche.SpecWF.ctorOf (W : ConLeche.SpecWF env s)
    {t j : Nat} (hts : t < s.g.slots.length) (hj : j < (s.g.ctors.getD t []).length) :
    ∃ ctor, (s.g.cls.getD t default).ctors[j]? = some ctor ∧ (ctorAt s.g t j).cv = ctor.1 ∧
      (ctorAt s.g t j).nF = ctor.2 ∧
      ConLeche.instPisWith (s.g.cls.getD t default).ds
        (ConLeche.targetCtorAt (s.g.cls.getD t default) ctor.1) = some (ctorAt s.g t j).tyD := by
  have hx := ctorAt_getElem? hts hj
  have hlen := W.ctorsLen
  have htl : t < s.g.cls.length := by
    refine Nat.lt_of_not_ge fun hge => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hj
    simp at hj
  obtain ⟨hl, hall⟩ := W.classCtors t htl
  obtain ⟨ctor, hc⟩ : ∃ ctor, (s.g.cls.getD t default).ctors[j]? = some ctor :=
    ⟨_, List.getElem?_eq_getElem (hl ▸ hj)⟩
  obtain ⟨x, hx', hxc, hxn, hxD, -⟩ := hall j ctor hc
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  exact ⟨ctor, hc, hxc, hxn, hxD⟩

/-- **A plain class is a member**, with its member's data (`SpecWF.memberClsAt` at the class). -/
theorem _root_.ConLeche.SpecWF.memberAt (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) {t : Nat} (ht : t < s.g.cls.length) :
    ∃ ms ∈ s.p.members, (s.g.cls.getD t default).lvls = s.p.lps.map .param ∧
      (s.g.cls.getD t default).ds = s.g.params.take s.p.nP ∧
      (s.g.cls.getD t default).nPc = s.p.nP ∧ (s.g.cls.getD t default).ctors = ms.ctors ∧
      ∃ i, (s.g.cls.getD t default).member = some i ∧ s.p.members[i]? = some ms ∧
        (s.g.cls.getD t default).nIdx = ms.nIdx ∧
        (s.g.cls.getD t default).ind = s.p.memberNames.getD i .anonymous := by
  have hMt := ConLeche.BlockSpec.stageCls ht
  have hmem := ConLeche.BlockSpec.plainMember hplainB ht
  exact W.memberClsAt hMt hmem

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

/-- **A plain class's constructor's result indices are its stored type's**: constructor `(t, j)`
is member `i`'s `j`-th, whose stored type past the parameters and fields is member `i` at the
parameter variables and the indices `es`; read in any model at parameters `ps` and fields `fs`,
`resOf` is `es` under them. -/
theorem _root_.ConLeche.SpecWF.resOf_es (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length) :
    ∃ i bs es, (s.g.cls.getD t default).member = some i ∧ i < s.p.k ∧
      j < (blkMem s.p i).ctors.length ∧ (ctorAt s.g t j).nF = (blkCtor s.p i j).2 ∧
      (blkCtor s.p i j).1.type.stripPis (s.p.nP + (blkCtor s.p i j).2) =
        some (bs, Expr.mkAppN (.const (s.p.memberNames.getD i .anonymous) (s.p.lps.map .param))
          (ConLeche.structPsAt (blkCtor s.p i j).2 s.p.nP ++ es)) ∧
      ∀ (M : Name → List Nat → V) (φ : Name → Nat) (ps fs : List V), ps.length = s.g.nP →
        fs.length = (ctorAt s.g t j).nF →
        resOf M φ s.g ps t j fs = es.map (eval M φ σ₀ (pushList fs (pushList ps ρ₀))) := by
  obtain ⟨ms, -, -, hcds, hcnPc, hcctors, i, hmi, hmsi, -, -⟩ := W.memberAt hplainB ht
  have hik : i < s.p.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem s.p i = ms := by
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hmsi]; rfl
  obtain ⟨ctor, hctorj, -, hxnF, hD⟩ := W.ctorOf hts hj
  have hD' : ConLeche.instPisWith (s.g.cls.getD t default).ds ctor.1.type =
      some (ctorAt s.g t j).tyD := by
    have : ConLeche.targetCtorAt (s.g.cls.getD t default) ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  rw [hcctors] at hctorj
  have hj' : j < (blkMem s.p i).ctors.length := by
    rw [hbm]; exact (List.getElem?_eq_some_iff.mp hctorj).1
  have hbc : blkCtor s.p i j = ctor := by
    unfold blkCtor; rw [hbm, List.getD_eq_getElem?_getD, hctorj]; rfl
  subst hbc
  obtain ⟨hok, bs, es, hst⟩ : ConLeche.ConstOk (s.env₁ env) (blkCtor s.p i j).1 ∧
      ∃ bs es, (blkCtor s.p i j).1.type.stripPis (s.p.nP + (blkCtor s.p i j).2) =
        some (bs, Expr.mkAppN (.const (s.p.memberNames.getD i .anonymous) (s.p.lps.map .param))
          (ConLeche.structPsAt (blkCtor s.p i j).2 s.p.nP ++ es)) := by
    rw [memberNames_getD hik]
    exact W.ctor i j _ _ (blkMem_getElem? hik) (blkCtor_getElem? hj')
  refine ⟨i, bs, es, hmi, hik, hj', hxnF, hst, fun M φ ps fs hps hfl => ?_⟩
  have hfC := hok.noFvar
  rw [← hxnF] at hst
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hdb : ∀ a ∈ (s.g.cls.getD t default).ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : (s.g.cls.getD t default).ds.length = s.p.nP := by
    rw [hcds, List.length_take, hpl]; omega
  have hps' : ps.length = s.p.nP := hps.trans W.gnP
  have hdv : ∀ xs : List V, xs.take s.p.nP = ps → s.p.nP ≤ xs.length →
      (s.g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) = ps := by
    intro xs hx hl
    rw [hcds, W.params_eval hl, hx]
  have hsτ : ((blkCtor s.p i j).1.type.stripPis (s.p.nP + (ctorAt s.g t j).nF)).isSome = true := by
    rw [hst]; rfl
  have hsτ' : ((blkCtor s.p i j).1.type.stripPis
      ((s.g.cls.getD t default).ds.length + (ctorAt s.g t j).nF)).isSome = true := by
    rw [hdl]; exact hsτ
  obtain ⟨hTe, hbl⟩ := stripPis_eq_foldr _ hst
  have hpb : piBody (s.p.nP + (ctorAt s.g t j).nF) (blkCtor s.p i j).1.type =
      Expr.mkAppN (.const (s.p.memberNames.getD i .anonymous) (s.p.lps.map .param))
        (ConLeche.structPsAt (ctorAt s.g t j).nF s.p.nP ++ es) := by
    rw [hTe, ← hbl, piBody_foldr]
  have hσ : ∀ (σ : Nat → V) (ρ : ConLeche.BVarIdx → V),
      (piBody (s.p.nP + (ctorAt s.g t j).nF) (blkCtor s.p i j).1.type).getAppArgs.map
        (eval M φ σ ρ) =
      (piBody (s.p.nP + (ctorAt s.g t j).nF) (blkCtor s.p i j).1.type).getAppArgs.map
        (eval M φ σ₀ ρ) := by
    intro σ ρ
    refine List.map_congr_left fun a ha => ?_
    exact eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) _
      (Expr.fvarsBelow_getAppArgs _ (fvarsBelow_zero_of_hasFvar (hasFvar_piBody _ hfC)) a ha)
  have hargs : (piBody (s.p.nP + (ctorAt s.g t j).nF) (blkCtor s.p i j).1.type).getAppArgs =
      ConLeche.structPsAt (ctorAt s.g t j).nF s.p.nP ++ es := by
    rw [hpb, Expr.getAppArgs_mkAppN]; rfl
  have hsD := stripPis_instPisWith _ _ hD' hsτ'
  obtain ⟨fvs, body, hop⟩ := openPisAtFvars_of_stripPis _ s.g.pre.length hsD
  have hres : ctorRes s.g (ctorAt s.g t j) = body := by unfold ctorRes; rw [hop]; rfl
  have hch : ConstHead (piBody ((s.g.cls.getD t default).ds.length + (ctorAt s.g t j).nF)
      (blkCtor s.p i j).1.type) := ⟨_, _, by rw [hdl, hpb, Expr.getAppFn_mkAppN]; rfl⟩
  have hpre := (ClassGen.prefixBinders_scoped (W.genScoped) (W.genScoped).pre).1
  have hxT : ctorAt s.g t j ∈ s.g.ctors.getD t [] := by
    unfold ctorAt genCtorAt
    rw [genClsOf_idRd hts, List.getD_eq_getElem?_getD (l := s.g.ctors.getD t []) (i := j),
      List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have htyF : Expr.fvarsBelow s.g.pre.length (ctorAt s.g t j).tyD :=
    ConLeche.Expr.fvarsBelow_mono (by omega) ((W.genScoped).tyD t _ hxT).1.fvarsBelow
  have hxl : (xs0 s.g ps).length = s.g.pre.length := by simp [xs0, hps, hpre]
  obtain ⟨hcT, hargsT⟩ := getAppArgs_instPisWith (M := M) (φ := φ) (setFs σ₀ 0 (xs0 s.g ps)) _ _
    hD' hdb hsτ' hch
  have ho := (getAppArgs_openPisAtFvars (M := M) (φ := φ) ρ₀ _ (setFs σ₀ 0 (xs0 s.g ps)) hop
    htyF hcT).2 fs hfl
  unfold resOf
  rw [hres, setFs_append, Nat.zero_add, hxl, List.map_drop, ho, hargsT ρ₀ fs hfl,
    hdv (xs0 s.g ps) (by unfold xs0; exact List.take_left' hps') (by rw [hxl, hpre]; omega),
    hdl, hσ, hargs, hcnPc, List.map_append, List.drop_left' (by simp [ConLeche.structPsAt])]

/-- **A constructor lies in its class's carrier** (step 5′(d)): in a model `M'` of the block's
formers and constructors (`hF`, `hC`, `SpecWF.inputs`) agreeing with the pre-block model,
constructor `(t, j)` at parameters fitting the block's parameter telescope and fields fitting its
field telescope lies in class `t`'s carrier at the indices the generator reads. -/
theorem _root_.ConLeche.SpecWF.ctorMem (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    (hC : ∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length → ∀ vals : List Nat,
      vals.length = s.p.lps.length →
      M' (blkCtor s.p c j).1.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkCtor s.p c j).1.type)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length)
    {fs : List V} (hfs : FitsS (ftOf M' φ s.g ps t j) fs) :
    appList (cvOf M' φ s.g ps t j) fs ∈ˢ rX M' φ s.g ps t (resOf M' φ s.g ps t j fs) := by
  -- the class: member `i`
  obtain ⟨ms, -, hclv, hcds, hcnPc, hcctors, i, hmi, hmsi, -, hind⟩ := W.memberAt hplainB ht
  have hik : i < s.p.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem s.p i = ms := by
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hmsi]; rfl
  -- the constructor: `blkCtor s.p i j`
  obtain ⟨ctor, hctorj, hxcv, hxnF, hD⟩ := W.ctorOf hts hj
  have hD' : ConLeche.instPisWith (s.g.cls.getD t default).ds ctor.1.type =
      some (ctorAt s.g t j).tyD := by
    have : ConLeche.targetCtorAt (s.g.cls.getD t default) ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  rw [hcctors] at hctorj
  have hj' : j < (blkMem s.p i).ctors.length := by
    rw [hbm]; exact (List.getElem?_eq_some_iff.mp hctorj).1
  have hbc : blkCtor s.p i j = ctor := by
    unfold blkCtor; rw [hbm, List.getD_eq_getElem?_getD, hctorj]; rfl
  subst hbc
  have hct : ConLeche.ConstOk (s.env₁ env) (blkCtor s.p i j).1 ∧
      ∃ bs es, (blkCtor s.p i j).1.type.stripPis (s.p.nP + (blkCtor s.p i j).2) =
        some (bs, Expr.mkAppN (.const (s.p.memberNames.getD i .anonymous) (s.p.lps.map .param))
          (ConLeche.structPsAt (blkCtor s.p i j).2 s.p.nP ++ es)) := by
    rw [memberNames_getD hik]
    exact W.ctor i j _ _ (blkMem_getElem? hik) (blkCtor_getElem? hj')
  obtain ⟨hok, -⟩ := hct
  obtain ⟨i', bs, es, hmi', -, -, -, hst, hresv0⟩ := W.resOf_es (V := V) hplainB ht hts hj
  obtain rfl : i = i' := Option.some.inj (hmi.symm.trans hmi')
  have hfC := hok.noFvar
  have hlpC := hok.lpsDef
  have hrC := hok.resolves
  rw [← hxnF] at hst
  have hcl : (blkCtor s.p i j).1.levelParams = s.p.lps :=
    W.ctorLps _ (blkCtor_mem_allCtors hik hj')
  -- the parameters and their values
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hdb : ∀ a ∈ (s.g.cls.getD t default).ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : (s.g.cls.getD t default).ds.length = s.p.nP := by
    rw [hcds, List.length_take, hpl]; omega
  have hps' : ps.length = s.p.nP := hps.trans W.gnP
  have hnP : s.p.nP ≤ ps.length := Nat.le_of_eq hps'.symm
  have hdv : ∀ xs : List V, xs.take s.p.nP = ps → s.p.nP ≤ xs.length →
      (s.g.cls.getD t default).ds.map (eval M' φ (setFs σ₀ 0 xs) ρ₀) = ps := by
    intro xs hx hl
    rw [hcds, W.params_eval hl, hx]
  have hdv0 := hdv ps (List.take_of_length_le (Nat.le_of_eq hps')) hnP
  -- the constructor's value at the parameters
  have hcv : cvOf M' φ s.g ps t j = appList (M' (blkCtor s.p i j).1.name
      ((s.p.lps.map Level.param).map (Level.eval φ))) ps := by
    unfold cvOf; rw [hclv, hdv0, hxcv]
  have hrX : ∀ is, rX M' φ s.g ps t is = appList (M' (s.p.memberNames.getD i .anonymous)
      ((s.p.lps.map Level.param).map (Level.eval φ))) (ps ++ is) := by
    intro is; unfold rX; rw [hclv, hdv0, hind]
  have hψ : ∀ n ∈ (blkCtor s.p i j).1.levelParams,
      Level.assign s.p.lps ((s.p.lps.map Level.param).map (Level.eval φ)) n = φ n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact assign_map_self φ _ (hcl ▸ hn)
  have hCm := hC i hik j hj' ((s.p.lps.map Level.param).map (Level.eval φ)) (by simp)
  rw [eval_congr_φ hψ ρ₀ hlpC] at hCm
  -- through the parameters
  obtain ⟨mF, hagF, hoffF, -, -, hagF'⟩ := W.formersModel m hoff hcov M' hag hF
  have hpC : FitsS (evalTele M' φ σ₀ s.p.nP ρ₀ (blkCtor s.p i j).1.type) ps := by
    have : FitsS (teleS mF.M φ s.p.nP (blkCtor s.p i j).1.type) ps :=
      W.ctorParsFit m hoff mF hagF hoffF hik hj' φ ps hpf
    rwa [teleS, evalTele_congr_M hagF' _ _ hrC] at this
  have hsτ : ((blkCtor s.p i j).1.type.stripPis (s.p.nP + (ctorAt s.g t j).nF)).isSome = true := by
    rw [hst]; rfl
  obtain ⟨hsP, hsF⟩ := stripPis_add_isSome _ _ hsτ
  rw [eval_piTele s.p.nP ρ₀ hsP] at hCm
  have h1 := appList_mem _ hCm hpC
  rw [eval_piTele _ (pushList ps ρ₀) hsF] at h1
  -- through the fields
  have hfl : fs.length = (ctorAt s.g t j).nF := FitsS.length hfs
  have hsτ' : ((blkCtor s.p i j).1.type.stripPis
      ((s.g.cls.getD t default).ds.length + (ctorAt s.g t j).nF)).isSome = true := by
    rw [hdl]; exact hsτ
  have hfs' : FitsS (evalTele M' φ σ₀ (ctorAt s.g t j).nF (pushList ps ρ₀)
      (piBody s.p.nP (blkCtor s.p i j).1.type)) fs := by
    have hti := (evalTele_instPisWith (M := M') (φ := φ) (setFs σ₀ 0 ps) _ ρ₀ _ hD' hdb hsτ').1
    unfold ftOf at hfs
    rw [hti, hdv0, hdl, evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hfC)] at hfs
    exact hfs
  have h2 := appList_mem _ h1 hfs'
  rw [← appList_append] at h2
  -- the result
  obtain ⟨hTe, hbl⟩ := stripPis_eq_foldr _ hst
  have hpb : piBody (s.p.nP + (ctorAt s.g t j).nF) (blkCtor s.p i j).1.type =
      Expr.mkAppN (.const (s.p.memberNames.getD i .anonymous) (s.p.lps.map .param))
        (ConLeche.structPsAt (ctorAt s.g t j).nF s.p.nP ++ es) := by
    rw [hTe, ← hbl, piBody_foldr]
  have hresv := hresv0 M' φ ps fs hps hfl
  rw [hcv, hrX, hresv]
  rw [← piBody_add, hpb, eval_mkAppN_appList, eval_const, List.map_append,
    structPsAt_eval (nP := s.p.nP) hps' hfl] at h2
  rw [← appList_append]
  exact h2

end ConLeche.Unique
