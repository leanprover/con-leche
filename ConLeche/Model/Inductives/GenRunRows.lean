module

public import ConLeche.Model.Inductives.GenRecExtra
public import ConLeche.SetModel.PiTeleSort
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.PropWhen
public import ConLeche.Model.Inductives.GenSplitS
import ConLeche.Model.Inductives.CtorCrestS

public section

/-!
# The remaining run rows of the generated stage, on values (task NOTERM, L5 Gen bulk F14)

* `towerEndsPt_piTele_univ` — a walk's tower over a telescope ending in `univ w'` ends at `w'`
  along a fit (the set-level fact the (S) row reads `FamNZS`'s tower clause with);
* `genNZS_of` — the restated `GenNZS` (at a fitting recursor spine) from the class's reading:
  the rule's constructor is the class datum's (`GenCtorIdS`), its family's stored type is the
  member's former (`LfpCapsS`'s conclusion, `LfpReadsS`), the comparand levels are the class's on
  the datum's level parameters (`GenCmpLvS`), and the former's zero-ness datum holds wherever
  the datum's width is zero (`LfpCapsS`);
* `GenBackLS`, `genBackLS_of` — the converse of the split at a LIVE class (`GenBackS` plus the
  class's liveness: without it the class's index row `GenClsReadS.ids` does not apply), from the
  class's reading and the stored type's facts; `closeTelescope_append`, `closeOk_append_left`,
  `evalTele_closeTelescope_prefix` (a closed telescope's prefix reads as the opened prefix).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Towers over a universe, along a fit -/

/-- **A walk's tower over a telescope ending in a universe ends at that universe** along a fit
of the telescope. -/
theorem towerEndsPt_piTele_univ {w : Nat} : ∀ {n : Nat} {T : TeleS V n} {w' : Nat}
    {as : List V}, TowerEndsPt n (piTele T fun _ => (univ w' : V)) w → FitsS T as → w = w'
  | 0, .nil, w', [], h, _ => by
    rcases h with h | h
    · exact absurd h (IsTy_univ w').ne_pt
    · exact (univ_injective h).symm
  | _ + 1, .cons A T, w', a :: as, h, hfit => by
    rw [piTele_cons] at h
    rcases h with h | ⟨A', B', heq, hB'⟩
    · exact absurd h IsTy_piV.ne_pt
    have hp := towerPath_of_fitsS w' (T := .cons A T) hfit
    rw [piTele_cons] at hp
    have hs := hp.strict
    have hB : ∀ x, x ∈ˢ A → ∃ y, y ∈ˢ piTele (T x) fun _ => (univ w' : V) :=
      fun x _ => (towerEnds_piTele_univ w' (T x)).nonempty
    have hne := piV_nonempty hB
    have h₁ := piV_eq_piSet_of hs hne
    have h₂ := piV_eq_piSet_of (heq ▸ hs) (heq ▸ hne)
    have hset : piSet A (fun x => piTele (T x) fun _ => (univ w' : V)) = piSet A' B' := by
      rw [← h₁, ← h₂, heq]
    obtain ⟨ha', hBa⟩ := piSet_inj hset hB (FitsS_cons.mp hfit).1
    have h' := hB' a ha'
    rw [← hBa] at h'
    exact towerEndsPt_piTele_univ h' (FitsS_cons.mp hfit).2
  | _ + 1, .cons _ _, _, [], _, hfit => hfit.elim

/-- The same for a parameter telescope followed by index telescopes. -/
theorem towerEndsPt_piTele2_univ {w w' n m : Nat} {P : TeleS V n} {I : List V → TeleS V m}
    {ps is : List V}
    (h : TowerEndsPt (n + m) (piTele P fun ps => piTele (I ps) fun _ => (univ w' : V)) w)
    (hp : FitsS P ps) (hi : FitsS (I ps) is) : w = w' := by
  have hl : ps.length = n := hp.length_eq
  rw [← piTele_append P I (fun _ => (univ w' : V)), Nat.add_comm] at h
  exact towerEndsPt_piTele_univ h ((ConLeche.SetTheory.Tower.FitsS_append P I hl).mpr ⟨hp, hi⟩)

/-! ## 2. (S): the class's width at a fitting spine -/

section NZ

variable {Mc M' : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFamS V Mc K nT}

/-- **The comparand levels are the class's** on its datum's level parameters (the level row of
the rule's constructor at its class: the recursor's levels at a member class, the major's levels
at an outside one). -/
@[expose] def GenCmpLvS (env : Env) (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat)
    (cv : ConstantVal) (rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ q ∈ ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps,
      Level.substFn φ ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps
          (cmpLevels rl cnP cv cvj rP us) q =
        (Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c q

/-- **`GenNZS` from the class's reading**: the rule's constructor is the class datum's
(`GenCtorIdS`, whose `LfpCapsS` puts its conclusion at the member's former), the former's stored
type reads as the datum's tower (`LfpReadsS` at `M'`), and the comparand levels are the class's
(`GenCmpLvS`).  At a fitting spine the class is live, so its parameters and indices fit the
tower: a tower ending at a nonzero universe there ends at the datum's width (`FamNZS`'s tower
clause), and a never-zero sort is never the zero width (`LfpCapsS`'s zero-ness datum). -/
theorem genNZS_of {env : Env} (hwf : ConLeche.EnvWF env) (hS : ∀ ψ, (Gm ψ).Split)
    {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat} {rl : RecRule} (hc : c < K)
    (hsp : GenSpineS M' Gm φ cv mI rP c) (hid : GenCtorIdS env Gm rl c)
    (hrd : ∀ ψ, LfpReadsS env M' ((Gm ψ).C.D c)) (hcmp : GenCmpLvS env Gm φ cv rP rl c) :
    GenNZS env M' Gm φ cv mI rP rl c := by
  intro us hus cvj cnP cnF iT hfj hnz xs a hxl hfit
  obtain ⟨hl, hids, -, -⟩ := genMajor_of_split hS hc hsp hus hfit
  obtain ⟨j, hj, hname, -, hcaps, hm⟩ := hid (Level.assign cv.levelParams (lv φ us))
  -- the constructor's family is the member's former
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hstrip⟩ := hcaps.2 _ hm j hj
  rw [← hname, hfj] at hf'
  obtain rfl : cvj = cv' := by injection hf' with h; injection h
  obtain ⟨cvM, capsM, hfM, hlpsM, hcnt, -, hval, hwcong⟩ := hrd _ _ hm
  obtain ⟨cvT, caps, hfam, -, hdisj⟩ := hnz
  have hpr := ConLeche.piResult_getAppFn_of_stripPis _ hstrip
  simp only [ctorTypeFamilyS, hpr, ConLeche.ctorFamily, hfM, Option.some.injEq,
    Prod.mk.injEq] at hfam
  obtain ⟨rfl, rfl⟩ := hfam
  -- the comparand assignment agrees with the class's on the former's level parameters
  have hagree : ∀ q ∈ cvM.levelParams, Level.substFn φ cvM.levelParams
      (cmpLevels rl cnP cv cvj rP us) q = (Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c q := by
    rw [hlpsM]; exact hcmp us hus cvj cnP cnF iT hfj
  have hw : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w (Level.substFn φ cvM.levelParams (cmpLevels rl cnP cv cvj rP us)) =
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) := hwcong _ _ hagree
  intro hw0
  rcases hdisj with hnv | ⟨-, w0, hw0', htow⟩
  · -- a never-zero sort: the zero-ness datum fails everywhere
    obtain ⟨cvZ, capsZ, hfZ, hZ, -⟩ := hcaps.1 _ hm
    rw [hfM] at hfZ
    obtain rfl : cvM = cvZ := by injection hfZ with h; injection h
    have hh := hZ _ (hw.trans hw0)
    unfold ConLeche.formerNeverZero at hnv
    rw [ConLeche.PropWhen.isNever_iff] at hnv
    have := ConLeche.Level.holds_substPW φ cvM.levelParams (cmpLevels rl cnP cv cvj rP us)
      (ConLeche.formerZ cvM)
    rw [hnv, ConLeche.PropWhen.holds_never, hh] at this
    exact Bool.false_ne_true this
  · -- a tower over a nonzero universe: it ends at the datum's width along the class's fit
    have hres := (hwf.consts _ (ConLeche.Env.find?_mem hfM)).2.1
    have heval : evalS M' φ (cvM.type.instantiateLevelParams cvM.levelParams
        (cmpLevels rl cnP cv cvj rP us)) = evalS M' ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) cvM.type := by
      unfold evalS
      rw [eval_instLevels]
      exact eval_congr_φ hagree ρ₀ hres
    rw [heval, hval, hcnt.symm] at htow
    have hpars := (((Gm (Level.assign cv.levelParams (lv φ us))).ok.cl c hc).parsFit _ hm _ _).mpr hl.2
    exact hw0' ((towerEndsPt_piTele2_univ htow hpars hids).trans hw0)

/-! ## 3. The converse of the split (`GenBackS`) -/

/-- A closed telescope of appended binders closes the first binders over the rest. -/
theorem closeTelescope_append (body : Expr) : ∀ (bs cs : List Expr) (i : Nat),
    ConLeche.closeTelescope (bs ++ cs) i body =
      ConLeche.closeTelescope bs i (ConLeche.closeTelescope cs (i + bs.length) body)
  | [], cs, i => by simp [ConLeche.closeTelescope]
  | b :: bs, cs, i => by
    simp only [List.cons_append, ConLeche.closeTelescope, List.length_cons]
    rw [closeTelescope_append body bs cs (i + 1), show i + 1 + bs.length = i + (bs.length + 1)
      by omega]

/-- `CloseOk` of appended binders is `CloseOk` of the first ones over the closed rest. -/
theorem closeOk_append_left (body : Expr) : ∀ (bs cs : List Expr) (i : Nat),
    CloseOk ConLeche.closeTelescope i (bs ++ cs) body →
      CloseOk ConLeche.closeTelescope i bs (ConLeche.closeTelescope cs (i + bs.length) body)
  | [], _, _, _ => trivial
  | b :: bs, cs, i, ⟨h1, h2, h3⟩ => by
    have e := closeTelescope_append body bs cs (i + 1)
    rw [show i + 1 + bs.length = i + (bs.length + 1) by omega] at e
    rw [show bs.append cs = bs ++ cs from rfl, e] at h1 h2
    change CloseOk ConLeche.closeTelescope (i + 1) (bs ++ cs) body at h3
    refine ⟨?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · have := closeOk_append_left body bs cs (i + 1) h3
      rwa [show i + 1 + bs.length = i + (bs.length + 1) by omega] at this

/-- **The prefix of a closed telescope reads as the opened prefix.** -/
theorem evalTele_closeTelescope_prefix {M : Name → List Nat → V} {φ : Name → Nat}
    (ρ : ConLeche.BVarIdx → V) {σ : Nat → V} {bs cs : List Expr} {body : Expr}
    (h : CloseOk ConLeche.closeTelescope 0 (bs ++ cs) body) :
    evalTele M φ σ bs.length ρ (ConLeche.closeTelescope (bs ++ cs) 0 body) =
      openTele M φ ρ σ 0 bs := by
  rw [closeTelescope_append body bs cs 0]
  exact (evalTele_closeTelescope ρ bs (closeOk_append_left body bs cs 0 h)).1

/-- **The converse of the split, at a live class** (`GenBackS` with the class's liveness, which a
fitting constructor spine gives): a fitting prefix, indices fitting the class's index telescope
and a major in the class's former make a fitting recursor spine.  At the generated family
`genFamOf` of a run's generator, its stored types `tys` the generated ones. -/
@[expose] def GenBackLS {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
    (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFamS V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    ∀ (xs is : List V) (x : V), xs.length = rP →
      FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
      (Gm (Level.assign cv.levelParams (lv φ us))).C.Live xs c →
      FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).C.ids xs c) is →
      x ∈ˢ appList (Mc (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).member
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c))
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)))
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c xs ++ is) →
      FitsS (teleS M' φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ is ++ [x])

/-- **`GenBackLS` at the generated family**, from the class's reading (`GenClsReadS`, its index
row `ids` reversed as given) and the stored type's facts: it is the generated type of its class
(`htys`), its constants resolve in the constructors' environment (the model `M'` agreeing with
`m.M` there) and its level parameters are defined. -/
theorem genBackLS_of {envC : Env} {m : EnvModelS V envC} {M' : Name → List Nat → V}
    (hag : AgreeOn envC m.M M') {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead}
    {K : Nat} {tys : Nat → Expr} {C : (Name → Nat) → TgtClsS V}
    {hC : ∀ ψ, (C ψ).Ok m.M K} {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat}
    (hty : cv.type = tys c) (hmI : mI = genNT g rd c) (hrP : rP = g.pre.length)
    (hcls : genClsOf rd c < g.cls.length)
    (htys : classGenRecTy g (genClsOf rd c) = some (tys c))
    (hmot : genMotPos g (genClsOf rd c) < g.pre.length)
    (hres : (tys c).constsResolve envC = true)
    (hlps : (tys c).allLevelParamsDefined cv.levelParams = true)
    (hR : ∀ us : List Level, us.length = cv.levelParams.length →
      GenClsReadS m (Level.assign cv.levelParams (lv φ us)) g rd
        (C (Level.assign cv.levelParams (lv φ us))) c) :
    GenBackLS M' (fun ψ => genFamOf m.M g rd K tys ψ (C ψ) (hC ψ)) φ cv mI rP c := by
  intro us hus xs is x hxl hpre hlive hids hx
  -- move both fits to the stored type at `m.M`, `ψ`
  have hmove : ∀ n, evalTele M' φ σ₀ n ρ₀ (cv.type.instantiateLevelParams cv.levelParams us) =
      evalTele m.M (Level.assign cv.levelParams (lv φ us)) σ₀ n ρ₀ (tys c) := by
    intro n
    rw [hty, evalTele_instLevels_assign hus n ρ₀ hlps]
    exact (evalTele_congr_M hag n ρ₀ hres).symm
  unfold teleS at hpre ⊢
  rw [hmove] at hpre ⊢
  obtain ⟨ifs, maj, hmaj, hlen, hstrip, hheq, -⟩ :=
    evalTele_classGenRecTy (M := m.M) (φ := Level.assign cv.levelParams (lv φ us)) hg htys hmot σ₀ ρ₀
  obtain ⟨ifs', maj', hmaj', -, hTe, -, -⟩ := ConLeche.classGenRecTy_spec hg htys
  rw [hmaj] at hmaj'
  obtain ⟨rfl, rfl⟩ : ifs = ifs' ∧ maj = maj' := by
    injection hmaj' with h; injection h with h1 h2; exact ⟨h1, h2⟩
  have hok := closeOk_classGenRecTy hg hmaj hmot
  have hnIdx : (g.cls.getD (genClsOf rd c) default).nIdx = genNIdx g rd c := rfl
  have hisl : is.length = (g.cls.getD (genClsOf rd c) default).nIdx := by
    have := hids.length_eq
    rw [this]
    exact ((hR us hus).hidx).symm
  -- the prefix
  have hpre' : FitsS (openTele m.M (Level.assign cv.levelParams (lv φ us)) ρ₀ σ₀ 0 g.pre) xs := by
    rw [hrP] at hpre
    have e := evalTele_closeTelescope_prefix (M := m.M) (φ := Level.assign cv.levelParams (lv φ us)) ρ₀ (σ := σ₀)
      (bs := g.pre) (cs := ifs.map g.binder ++ [maj]) (by rw [← List.append_assoc]; exact hok)
    rw [hTe, List.append_assoc, e] at hpre
    exact hpre
  -- the full spine, as an opened telescope
  rw [hmI, genNT]
  have hL : g.pre.length + genNIdx g rd c + 1 =
      (g.pre ++ List.map g.binder ifs ++ [maj]).length := by
    simp only [List.length_append, List.length_map, List.length_singleton, hlen]; rfl
  refine (FitsS_of_heq hL hheq _).mpr ?_
  have hxl' : xs.length = g.pre.length := by rw [hxl, hrP]
  rw [List.append_assoc, List.append_assoc]
  refine (FitsS_openTele_append ρ₀ g.pre (ifs.map g.binder ++ [maj]) σ₀ 0 hxl').mpr ⟨hpre', ?_⟩
  have hnP : g.nP ≤ g.pre.length := by
    rw [(ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1]; omega
  obtain ⟨ty, hty', -, hlenI, hheqI, hmajV⟩ :=
    eval_classMajor (M := m.M) (φ := Level.assign cv.levelParams (lv φ us)) hg hcls hnP hmaj
      (setFs σ₀ 0 xs) ρ₀
  refine (FitsS_openTele_append ρ₀ (ifs.map g.binder) [maj] (setFs σ₀ 0 xs) (0 + g.pre.length)
    (by rw [List.length_map, hlenI, hisl])).mpr ⟨?_, ?_⟩
  · rw [Nat.zero_add]
    refine (FitsS_of_heq (by rw [List.length_map, hlenI]) hheqI _).mpr ?_
    exact (hR us hus).ids xs hxl' hlive ty hty' is hids
  · refine ⟨?_, trivial⟩
    rw [Nat.zero_add, hmajV is hisl, show g.cls.getD (genClsOf rd c) default = genCi g rd c from rfl,
      (hR us hus).former_eq, ← (hR us hus).ps_eq xs hxl']
    exact hx

end NZ

end ConLeche.Model
