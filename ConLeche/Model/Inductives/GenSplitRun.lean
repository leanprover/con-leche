module

public import ConLeche.Model.Inductives.GenFrame
import ConLeche.Model.Inductives.GenClsMinor
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Verify.Inductives.GenRecCons
import ConLeche.Model.Capstone
public import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenCallKit

public section

/-!
# The generated family's `Split` from the run (task NOTERM, wave B, L5 Gen bulk)

The remaining rows of `GenSplitHyps` (`GenSplit.lean`):

* `GenDecl` — the declared constructor's reading at a live class (the premise per class and
  constructor): the declared field telescope fits where the clause's fields at the carrier do,
  the declared result indices read as the clause's `resIdx`, the declared constructor at the
  class's levels and parameters is the clause's `j`-th constructor;
* `genFam_callLive` — every `ih` call of a decoding lands at a live class, its indices fitting
  the callee's index telescope (the chain of `genFam_hcall`, without `minor`);
* `genFam_minor` — `good_of`'s minor row (`GenSplitHyps.minor`) from F6's `genMinor_mem` and
  F4's decoding (`decInv_of_declared`, `dec_of_declared`);
* `genDeclS_of` — `GenDecl` from the clause records (`declared_reads`) and the result-index
  premise `GenDeclRes` (F4's `GenResIdx` at the generator's declared type);
* `GenBlockLink`, `genClsReadS_member` — a member class's reading from the block's link;
* `GenSplitRun`, `genSplitHyps_of`, `genFamOf_split_of` — the split at one level assignment
  (`callTy` by `genCallTy_of`, `minor` by `genFam_minor`);
* `genSplitRunS_of_run`, `genRuleRunS_of_run` — the run's facts (stored types, motive slots,
  inference, grading, claims; the rules' run facts);
* `GenOutLink`, `genFamOf_split_run` — the split at the run's family, at every level
  assignment.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (tagged unionSet mem_unionSet tagged_mem_unionSet)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projList)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ClassGen ClassRead
  ClassCtor ClassGenScoped classGenRecTy ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The declared constructor's reading, as a premise -/

/-- **The declared constructor of recursor `c`'s `j`-th rule reads as the class's clause** at
every live prefix: its declared field telescope (`x.tyD` past the class's parameters) fits
exactly where the clause's fields at the carrier's holes do; the declared conclusion's index
arguments (`res`, the body `openPisAtFvars` leaves) read at the frame as the clause's result
indices; the declared constructor at the class's levels and parameters is the clause's
constructor `j` at the clause's levels and the class's parameters. -/
structure GenDecl {env : Env} (m : EnvModel V env) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (C : TgtCls V) (c j : Nat) : Prop where
  fit_iff : ∀ xs : List V, xs.length = g.pre.length → C.Live xs c → ∀ fs : List V,
    FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) fs ↔
      FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs
  res : ∀ (fvs : List Expr) (res : Expr),
    ConLeche.openPisAtFvars (genCtorAt g rd c j).nF (genCtorAt g rd c j).tyD g.pre.length =
      some (fvs, res) →
    ∀ xs : List V, xs.length = g.pre.length → C.Live xs c → ∀ fs : List V,
    FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
      (res.getAppArgs.drop (genCi g rd c).nPc).map (eval m.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀) =
        (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs
  ctor : m.M (genCtorAt g rd c j).cv.name ((genCi g rd c).lvls.map (Level.eval ψ)) =
    m.M ((C.D c).ctorName (C.m c) j) ((C.D c).lps.map (C.ψ c))

/-! ## 4b. The declared constructor's reading from the clause records -/

section Decl

variable {env : Env} {m : EnvModel V env} {ψ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {C : TgtCls V} {c j : Nat}

/-- **The declared result indices are the clause's** (F4's `GenResIdx`, moved to the
generator's declared type `x.tyD` opened at the rule frame): the premise `GenDecl.res` asks. -/
@[expose] def GenDeclRes (m : EnvModel V env) (ψ : Name → Nat) (g : ClassGen) (rd : ClassRead)
    (C : TgtCls V) (c j : Nat) : Prop :=
  ∀ (fvs : List Expr) (res : Expr),
    ConLeche.openPisAtFvars (genCtorAt g rd c j).nF (genCtorAt g rd c j).tyD g.pre.length =
      some (fvs, res) →
    ∀ xs : List V, xs.length = g.pre.length → C.Live xs c → ∀ fs : List V,
    FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
      (res.getAppArgs.drop (genCi g rd c).nPc).map (eval m.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀) =
        (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs

/-- **`GenDecl` from the clause's records** (`declared_reads`): the declared type `x.tyD` is
`instPisWith ds T0` (`ClassCtorRun.hD`), `T0` reading past the parameters as the stored
constructor type at the class's levels (`DeclaredLev`: `declared_lev_member`/`declared_lev_out`),
the class's parameters the parameter expressions read at the prefix (`GenClsRead.ps_eq`), the
constructor the clause's `j`-th at the clause's field count, its levels the class's; the result
indices by `GenDeclRes`. -/
theorem genDeclS_of (hD : C.D c ∈ m.lfpBlocks) (hmk : C.m c < (C.D c).k) (hj : j < C.nCt c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? ((C.D c).ctorName (C.m c) j) =
      some (.ctorInfo cv (C.D c).nP ((C.D c).nF (C.m c) j) iT))
    (hs : (cv.type.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true)
    {T0 : Expr} (hlev : DeclaredLev m.M ψ (C.ψ c) (C.D c).nP T0 cv.type)
    (hs0 : (T0.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true)
    (hdc : ∀ a ∈ (genCi g rd c).ds, a.looseBVarsBounded 0 = true)
    (hdl : (genCi g rd c).ds.length = (C.D c).nP)
    (hD0 : ConLeche.instPisWith (genCi g rd c).ds T0 = some (genCtorAt g rd c j).tyD)
    (hnF : (genCtorAt g rd c j).nF = (C.D c).nF (C.m c) j)
    (hname : (genCtorAt g rd c j).cv.name = (C.D c).ctorName (C.m c) j)
    (hlvl : (genCi g rd c).lvls.map (Level.eval ψ) = (C.D c).lps.map (C.ψ c))
    (hps : ∀ xs : List V, xs.length = g.pre.length →
      C.ps c xs = (genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀))
    (hres : GenDeclRes m ψ g rd C c j) : GenDecl m ψ g rd C c j := by
  refine ⟨fun xs hxl hl fs => ?_, hres, by rw [hname, hlvl]⟩
  obtain ⟨hT, -⟩ := declared_reads m hD hmk hj hf hs hlev hs0 hdc hdl hD0 (hps xs hxl).symm hl.2
  rw [hnF]
  exact hT.fitsS_iff

end Decl

/-! ## 4c. The member classes' reading from the block's link -/

section Member

variable {env : Env} {m : EnvModel V env} {ψ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}

/-- A clause's index telescope fits alike at equal data. -/
theorem fitsS_ids_congr {D D' : LfpDatum V} {mm mm' : Nat} (hD : D = D') (hm : mm = mm')
    {ψ : Name → Nat} {ps is : List V} :
    FitsS (D.ids mm ψ ps) is ↔ FitsS (D'.ids mm' ψ ps) is := by
  subst hD; subst hm; rfl

/-- The canonical parameters read at a prefix are its first `nP` values. -/
theorem map_params_eval (hg : ClassGenScoped g) {M : Name → List Nat → V} {φ : Name → Nat}
    {xs : List V} (hxl : g.nP ≤ xs.length) :
    g.params.map (eval M φ (setFs σ₀ 0 xs) ρ₀) = xs.take g.nP := by
  apply List.ext_getElem (by simp [hg.params_len]; omega)
  intro i h1 h2
  have hi : i < g.params.length := by simpa using h1
  obtain ⟨ty, hx, -⟩ := hg.params i _ (List.getElem?_eq_getElem hi)
  have hat := setFs_at xs (σ := σ₀) (i := 0) (k := i) (by rw [hg.params_len] at hi; omega)
  rw [Nat.zero_add] at hat
  simp only [List.getElem_map, hx, eval_fvar, hat, List.getElem_take]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hg.params_len] at hi; omega),
    Option.getD_some]

/-- **The block's link to the run's member classes** (the block install's facts): every
recursor `c < K` whose class is a member `t` of the block reads the block's datum `DB` (a recorded
block of the model): `t` is a member of `DB`, the class's inductive is `DB`'s member `t` at
`DB`'s level parameters, its parameters are the canonical ones (`DB`'s parameter count), its index
count `DB`'s, and the generator's index binders (the member's former instantiated at the
parameters) fit where `DB`'s index telescope does (`LfpReads`'s former value, piTele
injectivity: `piTele_univ_fitsS_iff`). -/
structure GenBlockLink (m : EnvModel V env) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) : Prop where
  hD : DB ∈ m.lfpBlocks
  nP : DB.nP = g.nP
  mem : ∀ c, c < K → ∀ t, (genCi g rd c).member = some t →
    t < DB.k ∧ (genCi g rd c).ind = DB.member t ∧
    (genCi g rd c).lvls = DB.lps.map .param ∧ (genCi g rd c).ds = g.params ∧
    (genCi g rd c).nIdx = DB.nIdx t
  ids : ∀ (ψ : Name → Nat) (c : Nat), c < K → ∀ t, (genCi g rd c).member = some t →
    ∀ xs : List V, xs.length = g.pre.length → FitsS (DB.params ψ) (xs.take g.nP) →
    ∀ ty : Expr,
    ConLeche.instPisWith (genCi g rd c).ds (g.formerTys.getD (genClsOf rd c) default) = some ty →
    ∀ is : List V, FitsS (DB.ids t ψ (xs.take g.nP)) is →
      FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCi g rd c).nIdx ρ₀ ty) is

/-- **A member class's reading** (`GenClsRead` at a member class), from the block's link. -/
theorem genClsReadS_member (hg : ClassGenScoped g) {K : Nat} (L : GenBlockLink m g rd K DB)
    {c t : Nat} (hc : c < K) (hm : (genCi g rd c).member = some t) :
    GenClsRead m ψ g rd (genCls m.M ψ g rd DB Dc mc cvc) c := by
  have hms : (g.cls.getD (genClsOf rd c) default).member.isSome = true := by
    simp only [genCi] at hm; rw [hm]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := genClsS_member (M := m.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
    (cvc := cvc) hms
  have hmt : (genCls m.M ψ g rd DB Dc mc cvc).m c = t := by
    rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
  obtain ⟨ht, hind, hlv, hds, hidx⟩ := L.mem c hc t hm
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  refine ⟨fun xs hxl => ?_, ?_, ?_, ?_, ?_, ?_, fun xs hxl hl ty hty is his => ?_⟩
  · rw [h4, hds, map_params_eval hg (by omega)]
  · rw [h1, h2, hmt, hind, hlv, List.map_map]; rfl
  · rw [h1]; exact L.hD
  · rw [h1, hmt]; exact ht
  · rw [h1, hds, hg.params_len, L.nP]
  · rw [h1, hmt, hidx]
  · have hp := hl.2
    rw [h1, h2, h4] at hp
    have his' : FitsS (DB.ids t ψ (xs.take g.nP)) is := by
      have := his
      unfold TgtCls.ids at this
      rw [h2, h4] at this
      exact (fitsS_ids_congr h1 hmt).mp this
    exact L.ids ψ c hc t hm xs hxl hp ty hty is his'

end Member

/-! ## 2. The calls land at live classes -/

section Rows

variable {env : Env} {m : EnvModel V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtCls V} {hC : C.Ok m.M K}
  {hCdef : C.Def g.pre.length K}

/-- **Every `ih` call lands at a live class**, its indices fitting the callee's index telescope
(`genFam_hcall`'s chain, from the call typing alone). -/
theorem genFam_callLive (hg : ClassGenScoped g)
    (cls_lt : ∀ c, c < K → genClsOf rd c < g.cls.length)
    (htys : ∀ c, c < K → classGenRecTy g (genClsOf rd c) = some (tys c))
    (motPos : ∀ c, c < K → genMotPos g (genClsOf rd c) < g.pre.length)
    (motTy : ∀ c, c < K → ∃ T, g.motiveTy (genClsOf rd c) (genMotPos g (genClsOf rd c)) = some T ∧
      g.pre[genMotPos g (genClsOf rd c)]? = some T)
    (wd : ∀ c, c < K → WellDenotedTy m.M ψ σ₀ ρ₀ (tys c))
    (read : ∀ c, c < K → GenClsRead m ψ g rd C c) (guard : ∀ c xs, C.G c xs)
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) {q : GenIh V}
    (ht : q.t < K) {bs : List V}
    (hcall : (q.is bs).length = (genCi g rd q.t).nIdx ∧
      SpineOk (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ∧
      appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ≠ pt) :
    C.Live xs q.t ∧ FitsS (C.ids xs q.t) (q.is bs) := by
  obtain ⟨hisl, hsp, hne⟩ := hcall
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨ty, hty⟩ := genTyD (rd := rd) hg (htys q.t ht)
  obtain ⟨T, hT, hpre⟩ := motTy q.t ht
  have hm := genMot_mem hg (cls_lt q.t ht) hT hpre hxs hty
  obtain ⟨hfit, -⟩ := fitsS_of_mem_piTele_piV hm hsp hne hisl
  obtain ⟨hty', hsp'⟩ := genMajor_graded hg (htys q.t ht) (cls_lt q.t ht)
    (motPos q.t ht) (wd q.t ht) hxs hty hfit
  obtain ⟨hl, hids, -⟩ := genCls_live (read q.t ht) hxl (guard q.t xs) hfit.length_eq hty' hsp'
  exact ⟨hl, hids⟩

/-! ## 3. The minor row -/

set_option maxHeartbeats 800000 in
-- the minor premise's typing unfolded at one decoding
/-- **`good_of`'s minor row** (`GenSplitHyps.minor`): at a fitting prefix and a decoding
`(c, j, fs)` of an index `i`, the minor applied to the fields and to values of the `ih`
binders' types lies in the motive at `i` and the injection — the minor premise's typing
(`genMinor_mem`) at the declared fields (`GenDecl.fit_iff`), its conclusion read as the
class's motive at the decoding (`decInv_of_declared`, `dec_of_declared`, `projList_tupOf`). -/
theorem genFam_minor (hg : ClassGenScoped g)
    (cls_lt : ∀ c, c < K → genClsOf rd c < g.cls.length)
    (htys : ∀ c, c < K → classGenRecTy g (genClsOf rd c) = some (tys c))
    (motPos : ∀ c, c < K → genMotPos g (genClsOf rd c) < g.pre.length)
    (motTy : ∀ c, c < K → ∃ T, g.motiveTy (genClsOf rd c) (genMotPos g (genClsOf rd c)) = some T ∧
      g.pre[genMotPos g (genClsOf rd c)]? = some T)
    (wd : ∀ c, c < K → WellDenotedTy m.M ψ σ₀ ρ₀ (tys c))
    (read : ∀ c, c < K → GenClsRead m ψ g rd C c) (guard : ∀ c xs, C.G c xs)
    (hrun : ∀ c, c < K → ∀ j, j < C.nCt c → GenRuleRun g rd K c j)
    (hdecl : ∀ c, c < K → ∀ j, j < C.nCt c → GenDecl m ψ g rd C c j)
    (callTy : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
      ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V), i ∈ˢ C.Is xs c →
      C.fit xs c i j fs → ∀ q ∈ (genFamOf m.M g rd K tys ψ C hC hCdef).ihd xs c j fs, q.t < K ∧
        ∀ bs, FitsS q.tele bs →
        (q.is bs).length = (genCi g rd q.t).nIdx ∧
        SpineOk (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ∧
        appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ≠ pt)
    (xs : List V) (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) :
    ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ C.Is xs c → C.fit xs c i j fs →
      ∀ hs : List V, hs.length = ((genFamOf m.M g rd K tys ψ C hC hCdef).ihd xs c j fs).length →
      (∀ (l : Nat) (q : GenIh V) (h : V),
        ((genFamOf m.M g rd K tys ψ C hC hCdef).ihd xs c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele (fun bs =>
          (genFamOf m.M g rd K tys ψ C hC hCdef).F xs q.t (C.tupOf q.t (q.is bs)) (q.x bs))
          q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def)) →
      appList ((genFamOf m.M g rd K tys ψ C hC hCdef).mn xs c j) (fs ++ hs) ∈ˢ
        (genFamOf m.M g rd K tys ψ C hC hCdef).F xs c i (C.injX c j fs) := by
  intro c hc j hj i fs hi hf hs hhl hhs
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  have R := hrun c hc j hj
  have D := hdecl c hc j hj
  have hl : C.Live xs c := TgtCls.live_of_mem_Is hi
  obtain ⟨s, hslot⟩ := R.slot
  obtain ⟨recOf, rlvls, rhs, hrule⟩ := R.rule
  obtain ⟨fvs, res, hop⟩ := R.open_
  -- the decoding's inverse: the declared fields fit, `i` is the declared indices' tuple
  let E : List V → List V := fun fs =>
    (res.getAppArgs.drop (genCi g rd c).nPc).map (eval m.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀)
  have hE := fun fs hfs => D.res fvs res hop xs hxl hl fs hfs
  obtain ⟨hfsF, hiE⟩ := TgtCls.decInv_of_declared (E := E) hC hc (TeleEq.refl _)
    (fun fs hfs => hE fs hfs) hi hf
  obtain ⟨-, -, hEfit, hctor, -⟩ := TgtCls.dec_of_declared (E := E) hC hc hl hf.1
    (TeleEq.refl _) (fun fs hfs => hE fs hfs) hfsF
  have hfs := (D.fit_iff xs hxl hl fs).mpr hfsF
  -- the minor in its prefix domain
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre)
  obtain ⟨ihs0, hs0⟩ := genSlotOf_spec hslot
  have hsl : s < g.slots.length := (List.getElem?_eq_some_iff.mp hs0).1
  have hk : g.nP + s < g.pre.length := by have := hpl.1; omega
  have hm0 := fitsS_openTele_getD (M := m.M) (φ := ψ) ρ₀ g.pre σ₀ 0 hxs (g.nP + s) hk
  have hsc : ScB (g.nP + s) (g.pre.getD (g.nP + s) default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hpl.2 _ _ (List.getElem?_eq_getElem hk)
  have hm : xs.getD (g.nP + s) empty ∈ˢ
      eval m.M ψ (setFs σ₀ 0 xs) ρ₀ (g.pre.getD (g.nP + s) default) := by
    rw [← eval_congr_σ (fun l hl => setFs_take_agree_at (k := g.nP + s) (by omega)) ρ₀ hsc.1.fvarsBelow]
    exact hm0
  -- the `ih` values in the raw binder types
  have hhs' : ∀ (l : Nat) (q : GenIh V) (h : V), (genIhd m.M ψ g rd xs c j fs)[l]? = some q →
      hs[l]? = some h →
      h ∈ˢ piTele q.tele (fun bs =>
        appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]))
        q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def) := by
    intro l q h hq hh
    have hmem := hhs l q h hq hh
    obtain ⟨ht, hct⟩ := callTy xs hxs c hc j hj i fs hi hf q (List.mem_of_getElem? hq)
    refine (congrArg (h ∈ˢ ·) (piTele_congr q.tele fun bs hbs => ?_)).mp hmem
    obtain ⟨hl', hids⟩ := genFam_callLive hg cls_lt htys motPos motTy wd read guard hxs ht
      (hct bs hbs)
    show appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty)
        (projList (C.nIdx q.t) (C.tupOf q.t (q.is bs)) ++ [q.x bs]) = _
    rw [TgtCls.projList_tupOf hC ht hl' hids]
  have hrt : ∀ q ∈ (genCtorAt g rd c j).recs, genClsOf rd (genRecIdx rd q.2.1) = q.2.1 :=
    fun q hq => (R.callee q hq).1
  have hmin := genMinor_mem hg hslot rfl R.mem rfl R.find hrule hrt hop hxl hm hfs hhl hhs'
  -- the conclusion, read as the motive at the decoding
  have hmn : (genFamOf m.M g rd K tys ψ C hC hCdef).mn xs c j = xs.getD (g.nP + s) empty := by
    show xs.getD (g.nP + genMinorSlot g rd c j) empty = _
    rw [genMinorSlot_of rfl rfl hslot]
  rw [hmn]
  show _ ∈ˢ appList (xs.getD (genMotPos g (genClsOf rd c)) empty)
    (projList (C.nIdx c) i ++ [C.injX c j fs])
  rw [hiE, TgtCls.projList_tupOf hC hc hl hEfit, ← hctor, (read c hc).ps_eq xs hxl, ← D.ctor]
  exact hmin

end Rows

/-! ## 4. The motive slots -/

/-- **A class with a motive slot**: its motive position lies in the prefix, and the prefix binder
there is the class's motive type. -/
theorem genMot_of {g : ClassGen} (hg : ClassGenScoped g) {t s : Nat}
    (h : ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ t = some s) :
    genMotPos g t < g.pre.length ∧ ∃ T, g.motiveTy t (genMotPos g t) = some T ∧
      g.pre[genMotPos g t]? = some T := by
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hsl := ConLeche.ClassRead.motiveSlot_lt h
  obtain ⟨hcnt, key, hkey⟩ := ConLeche.motiveSlot_count h
  obtain ⟨T, hT, hpre⟩ := ConLeche.ClassGen.prefixBinders_motive hg hkey
  have hpos : genMotPos g t = g.nP + s := by simp [genMotPos, h]
  rw [hcnt] at hT
  refine ⟨by rw [hpos]; simp at hsl; omega, T, ?_, ?_⟩ <;> rw [hpos] <;> assumption

/-! ## 5. The split at one level assignment -/

/-- **The split's premises at one level assignment**, what is left once the rows of this
lane are applied: the generator's scoping and its stored types (model-free), the stored types'
grading and inference (`classConstOk`), the claims at the constructors' environment, the
classes' readings (`read`), the rules' run facts (`hrun`, model-free), the declared
constructors' readings (`hdecl`), the large-elimination criterion (`lic`) and the class
induction (`ind`). -/
structure GenSplitRun {env : Env} (m : EnvModel V env) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (ψ : Name → Nat) (C : TgtCls V)
    (G : GenFam V m.M K (genNT g rd)) : Prop where
  hg : ClassGenScoped g
  guard : ∀ c xs, C.G c xs
  cls_lt : ∀ c, c < K → genClsOf rd c < g.cls.length
  htys : ∀ c, c < K → classGenRecTy g (genClsOf rd c) = some (tys c)
  mot : ∀ c, c < K → ∃ s, ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ (genClsOf rd c) = some s
  infer : ∀ c, c < K → (tys c).hasFvar = false ∧
    ∃ S, ConLeche.inferTypeCore .verified false env 0 (tys c) = .ok S
  wd : ∀ c, c < K → WellDenotedTy m.M ψ σ₀ ρ₀ (tys c)
  hW : WhnfClaim env m.M ψ
  hI : InferClaim env m.M ψ
  read : ∀ c, c < K → GenClsRead m ψ g rd C c
  hrun : ∀ c, c < K → ∀ j, j < C.nCt c → GenRuleRun g rd K c j
  hdecl : ∀ c, c < K → ∀ j, j < C.nCt c → GenDecl m ψ g rd C c j
  lic : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
    G.ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs'
  ind : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs → C.ClassInd K (G.call xs) xs

section Split

variable {env : Env} {m : EnvModel V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtCls V} {hC : C.Ok m.M K}
  {hCdef : C.Def g.pre.length K}

/-- **`GenSplitHyps` from the split's premises**: the call typing by the stored type's
inference (`genCallTy_of`), the minor row by `genFam_minor`. -/
theorem genSplitHyps_of (H : GenSplitRun m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef)) :
    GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef) := by
  have motPos : ∀ c, c < K → genMotPos g (genClsOf rd c) < g.pre.length := fun c hc => by
    obtain ⟨s, hs⟩ := H.mot c hc; exact (genMot_of H.hg hs).1
  have motTy : ∀ c, c < K → ∃ T, g.motiveTy (genClsOf rd c) (genMotPos g (genClsOf rd c)) =
      some T ∧ g.pre[genMotPos g (genClsOf rd c)]? = some T := fun c hc => by
    obtain ⟨s, hs⟩ := H.mot c hc; exact (genMot_of H.hg hs).2
  have hdecl' : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
      ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V), i ∈ˢ C.Is xs c →
      C.fit xs c i j fs →
      FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀
        (genCtorAt g rd c j).tyD) fs := fun xs hxs c hc j hj i fs hi hf =>
    ((H.hdecl c hc j hj).fit_iff xs (FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs)
      (TgtCls.live_of_mem_Is hi) fs).mpr hf.2.1
  have callTy : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
      ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V), i ∈ˢ C.Is xs c →
      C.fit xs c i j fs → ∀ q ∈ (genFamOf m.M g rd K tys ψ C hC hCdef).ihd xs c j fs, q.t < K ∧
        ∀ bs, FitsS q.tele bs →
        (q.is bs).length = (genCi g rd q.t).nIdx ∧
        SpineOk (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ∧
        appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ≠ pt := by
    intro xs hxs c hc
    obtain ⟨hTf, S, hinf⟩ := H.infer c hc
    exact genCallTy_of m.wf H.hW H.hI H.hg (H.htys c hc) (motPos c hc) hinf hTf (H.wd c hc)
      H.hrun hdecl' xs hxs c hc
  exact ⟨H.hg, H.guard, H.cls_lt, H.htys, motPos, motTy, H.wd, H.read, callTy,
    genFam_minor (hC := hC) (hCdef := hCdef) H.hg H.cls_lt H.htys motPos motTy H.wd H.read H.guard H.hrun
      H.hdecl callTy, H.lic, H.ind⟩

/-- **THE SPLIT OF THE GENERATED FAMILY at one level assignment**, from its premises. -/
theorem genFamOf_split_of
    (H : GenSplitRun m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef)) :
    (genFamOf m.M g rd K tys ψ C hC hCdef).Split :=
  genFamOf_split (genSplitHyps_of H)

end Split

/-! ## 6. The split's premises from the run -/

section Run

variable {env₁ envC : Env} {pp : ConLeche.BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The run's stored types, by recursor. -/
@[expose] def genRunTys (out : List (ConstantVal × TargetMajor × List Expr)) (c : Nat) : Expr :=
  (out.getD c default).1.type

/-- **A stored recursor of the run** (`GenRecRun.out_at`, at the family's names): its type is its
class's generated type, checked as a constant. -/
theorem genRun_ty_at
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) pp nb pos
      block out) {c : Nat} (hc : c < out.length) :
    classGenRecTy R.g (genClsOf R.rd c) = some (genRunTys out c) ∧
      ∃ cv : ConstantVal, cv.type = genRunTys out c ∧
        ConLeche.classConstOk (ConLeche.pureOps .verified) (ConLeche.mkFEnv envC) cv = .ok () := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, ho, hgty, -, -, hok, -⟩ := R.out_at hc
  have hty : genRunTys out c = gty := by
    simp [genRunTys, List.getD_eq_getElem?_getD, ho]
  have hgc : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  rw [hty, hgc]
  exact ⟨hgty, _, rfl, hok⟩

/-- **The split's premises from the run**: the stored types, their classes and motive slots,
their inference and grading, the claims, the trivial guard; left: the generator's scoping
(`hg`, `genScoped_of_run` from the install's facts), the classes' readings, the rules' run
facts, the declared constructors' readings, the large-elimination criterion and the class
induction. -/
theorem genSplitRunS_of_run
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) pp nb pos
      block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (ψ : Name → Nat)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    {hCdef : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hg : ClassGenScoped R.g)
    (read : ∀ c, c < out.length → GenClsRead mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c)
    (hrun : ∀ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenRuleRun R.g R.rd out.length c j)
    (hdecl : ∀ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j)
    (lic : ∀ xs : List V, FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ hC hCdef).ℓ ≠ 0 →
      ∀ c, c < out.length →
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c)
        = 0 →
      ∀ i, i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c →
      ∀ j fs j' fs', (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j fs →
        (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j' fs' → j = j' ∧ fs = fs')
    (ind : ∀ xs : List V, FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ClassInd out.length
        ((genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ hC hCdef).call xs) xs) :
    GenSplitRun mC R.g R.rd out.length (genRunTys out) ψ (genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ hC hCdef) := by
  obtain ⟨hW0, hW, hD, hI, -⟩ := checkSound mC hoff ψ
  refine ⟨hg, fun _ _ => trivial, fun c hc => ?_, fun c hc => (genRun_ty_at R hc).1,
    fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, hW, hI, read, hrun, hdecl, lic, ind⟩
  · have h := genRun_cls_lt R (c := c) (by simpa [ConLeche.tgtRs] using hc)
    exact h
  · obtain ⟨-, cls, -, -, -, hcls, -⟩ := R.out_at hc
    have hgc : genClsOf R.rd c = cls := by
      simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
    rw [hgc]
    exact ConLeche.classRead_recCls_motive R.hrd cls (List.mem_of_getElem? hcls)
  · obtain ⟨-, cv, hcv, hok⟩ := (genRun_ty_at R hc)
    obtain ⟨-, -, -, hf, -, -, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok
    rw [hcv] at hf hinf
    exact ⟨hf, S, hinf⟩
  · obtain ⟨-, cv, hcv, hok⟩ := (genRun_ty_at R hc)
    rw [← hcv]
    exact classConstOk_wdTy mC.wf hW hD hI hok

/-- **The rules' run facts** (`GenRuleRun`, model-free) at a stored recursor and a constructor
of its class: the generated rule exists (`classRulesOk_run`), so its minor slot, its declared
fields' opening and its callees do (`classGenRule_spec`, `genRecIdx_spec`); the constructor is
the class's first of its name (`GenCtorNames`).  `hidx`: the `ih` indices number the callee
class's (the walked field's leaf is the callee class's former at its parameters and indices,
node agreement K.53′; not derived here). -/
theorem genRuleRunS_of_run
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) pp nb pos
      block out) (hnd : GenCtorNames R.g) {c j : Nat} (hc : c < out.length)
    (hj : j < (R.g.ctors.getD (genClsOf R.rd c) []).length)
    (hidx : ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
      ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
        R.g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
      R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
      idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx) :
    GenRuleRun R.g R.rd out.length c j := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, -, -, -, -, hrules⟩ := R.out_at hc
  have hgc : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  rw [hgc] at hj
  have hx : genCtorAt R.g R.rd c j = (R.g.ctors.getD cls [])[j] := by
    rw [genCtorAt, hgc, List.getD_eq_getElem?_getD (l := R.g.ctors.getD cls []),
      List.getElem?_eq_getElem hj, Option.getD_some]
  obtain ⟨-, hall⟩ := ConLeche.classRulesOk_run hrules
  obtain ⟨gen, -, -, hgen, -⟩ := hall j _ (List.getElem?_eq_getElem hj)
  rw [← hx] at hgen
  obtain ⟨s, fvs, res, ws, ihs, hslot, -, hop, -, -, hihl, hihs⟩ := classGenRule_spec hgen
  have hmem : genCtorAt R.g R.rd c j ∈ R.g.ctors.getD (genClsOf R.rd c) [] := by
    rw [hx, hgc]; exact List.getElem_mem hj
  have hlG : R.cvGs.length ≤ R.rd.recCls.length :=
    Nat.le_of_eq (by rw [genRun_recCls_length R, (genRun_lengths R).2])
  have hlo : R.cvGs.length = out.length := by
    rw [(genRun_lengths R).2, (genRun_lengths R).1]
  refine ⟨⟨s, by rw [hgc]; exact hslot⟩, hmem, ?_, ⟨_, _, gen, by rw [hgc]; exact hgen⟩,
    ⟨fvs, res, hop⟩, fun q hq => ?_, hidx⟩
  · obtain ⟨x', hx'⟩ : ∃ x', (R.g.ctors.getD (genClsOf R.rd c) []).find?
        (·.cv.name == (genCtorAt R.g R.rd c j).cv.name) = some x' := by
      cases h : (R.g.ctors.getD (genClsOf R.rd c) []).find?
          (·.cv.name == (genCtorAt R.g R.rd c j).cv.name) with
      | some x' => exact ⟨x', rfl⟩
      | none =>
        exact absurd (List.find?_eq_none.mp h _ hmem) (by simp)
    rw [hx', find?_name_self (hnd _) hmem hx']
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨-, -, r, -, -, -, hr, -⟩ := hihs l _ (List.getElem?_eq_getElem hl)
    obtain ⟨hrc, hlt⟩ := genRecIdx_spec hr hlG
    refine ⟨?_, by omega⟩
    simp [genClsOf, List.getD_eq_getElem?_getD, hrc]

/-- **The outside classes' records** (the install's coverage, `TgtOutCls` per outside class):
each recursor `c < K` whose class is outside the block is its record's member, with the record's
counts, and the generator's index binders (the outside former, `familyTelescope` at the class's
levels, instantiated at the parameters) fit where the record's index telescope does. -/
@[expose] def GenOutLink (m : EnvModel V envC) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) : Prop :=
  ∀ c, c < K → (genCi g rd c).member = none →
    TgtOutCls m (genCi g rd c) (Dc c) (mc c) (cvc c) ∧
    (genCi g rd c).lvls.length = (cvc c).levelParams.length ∧
    (genCi g rd c).ds.length = (Dc c).nP ∧ (genCi g rd c).nIdx = (Dc c).nIdx (mc c) ∧
    ∀ (ψ : Name → Nat) (xs : List V), xs.length = g.pre.length →
      (genCls m.M ψ g rd DB Dc mc cvc).Live xs c → ∀ ty : Expr,
      ConLeche.instPisWith (genCi g rd c).ds (g.formerTys.getD (genClsOf rd c) default) = some ty →
      ∀ is : List V, FitsS ((genCls m.M ψ g rd DB Dc mc cvc).ids xs c) is →
        FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCi g rd c).nIdx ρ₀ ty) is

/-- **The split's premises of the run's generated family**, at every level assignment: the run's family
`genFamOf` at its class data `genCls`, from the block's link to its member classes
(`GenBlockLink`), the outside classes' records (`GenOutLink`), the claims' model premise
(`OffBase`), the generator's scoping (`hg`), the classes' constructor names (`GenCtorNames`),
the `ih` index counts (`hidx`), the class counts (`hnCt`), the declared constructors' readings
(`hdecl`, by `genDeclS_of` from the records and `GenDeclRes`), the large-elimination criterion
(`lic`) and the class induction (`ind`: `genClsS_classInd` at a plain block, `GenClassInd`
with outside classes). -/
theorem genSplitHyps_run
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) pp nb pos
      block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length)
    (hg : ClassGenScoped R.g) (hL : GenBlockLink mC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hnd : GenCtorNames R.g)
    (hnCt : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      j < (R.g.ctors.getD (genClsOf R.rd c) []).length)
    (hidx : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
      ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
        R.g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
      R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
      idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx)
    (hdecl : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j)
    (lic : ∀ ψ (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).ℓ ≠ 0 →
      ∀ c, c < out.length →
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c)
        = 0 →
      ∀ i, i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c →
      ∀ j fs j' fs', (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j fs →
        (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j' fs' → j = j' ∧ fs = fs')
    (ind : ∀ ψ (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ClassInd out.length
        ((genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).call xs) xs) :
    ∀ ψ, GenSplitHyps mC R.g R.rd out.length (genRunTys out) ψ
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)) := by
  intro ψ
  refine genSplitHyps_of (genSplitRunS_of_run R mC hoff ψ hg (fun c hc => ?_)
    (fun c hc j hj => genRuleRunS_of_run R hnd hc (hnCt ψ c hc j hj)
      (hidx c hc j (hnCt ψ c hc j hj)))
    (hdecl ψ) (lic ψ) (ind ψ))
  cases hm : (genCi R.g R.rd c).member with
  | some t => exact genClsReadS_member hg hL hc hm
  | none =>
    obtain ⟨hrec, hul, hlen, hix, hids⟩ := hO c hc hm
    exact genClsReadS_out hm hrec hul hlen hix (hids ψ)


/-- **THE SPLIT OF THE RUN'S GENERATED FAMILY**, at every level assignment (`genSplitHyps_run`). -/
theorem genFamOf_split_run
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) pp nb pos
      block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length)
    (hg : ClassGenScoped R.g) (hL : GenBlockLink mC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hnd : GenCtorNames R.g)
    (hnCt : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      j < (R.g.ctors.getD (genClsOf R.rd c) []).length)
    (hidx : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
      ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
        R.g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
      R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
      idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx)
    (hdecl : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j)
    (lic : ∀ ψ (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).ℓ ≠ 0 →
      ∀ c, c < out.length →
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c)
        = 0 →
      ∀ i, i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c →
      ∀ j fs j' fs', (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j fs →
        (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j' fs' → j = j' ∧ fs = fs')
    (ind : ∀ ψ (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ClassInd out.length
        ((genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).call xs) xs) :
    ∀ ψ, (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).Split := fun ψ =>
  genFamOf_split (genSplitHyps_run R mC hoff hC hCdef hg hL hO hnd hnCt hidx hdecl lic ind ψ)

end Run

end ConLeche.Model
