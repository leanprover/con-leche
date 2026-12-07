module

public import ConLeche.Model.Inductives.BlockInstall
public import ConLeche.Model.Inductives.GenClsSem
import ConLeche.Model.Inductives.BlockEvalKit
public import ConLeche.Model.Inductives.StructBody
import ConLeche.Model.Rules.OpenKit
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.NfMemberFree
import ConLeche.Verify.PropWhen
import ConLeche.Verify.LooseBVar
import ConLeche.SetModel.IdxTuple
import ConLeche.SetModel.PiTeleSort
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The projection tables of a block's structure-like members (task NOTERM, L5 Block install,
sub-lane T)

`Model/Inductives/BlockStageTables.lean` and the `stageFixTable` part of
`Model/Inductives/FixKit.lean` on values: every table `blockTables p₁ p₁.projMembers = some Q`
reads off a structure-like member (one constructor, no index) extends the tower projection law
(`TowerOk`) at every model agreeing with the real model at the constructors' environment, through
`TowerOk.pushTable`, `towerTableLawS_of`, `towerEntryLawS_of` and `StructFam.ofBlock`
(`StructTower.lean`):

* **the constructor's telescope** (`CtorTele`) is `ofStored_ctorTele` (the override law) at the
  use's level values (`teleS_instLevels_assign`);
* **the typing law's body above `Prop`** is `structEntry_hpos`;
* **at `Prop`, under the use's guard** (`structEntry_hzero`): the guard says every field the
  projected one's type reads is a proof (`TowerGuardAt`: a sort not literally `Prop` bounds the
  fields by the block's, `hfieldsZ`; otherwise the rows of the official `infer_proj` put the
  read fields in `Prop`), so the body at the point reads as at the fields of any fit — the
  fields it does not read (`structUsedLater`) are not read (`eval_congr_loose`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  ProjTable ProjEntry σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Telescopes at a use's levels -/

/-- **A stored telescope at a use's levels** is the telescope at the positional assignment. -/
theorem teleS_instLevels_assign {M : Name → List Nat → V} {φ : Name → Nat} {ps : List Name}
    {us : List Level} (hlen : us.length = ps.length) {e : Expr}
    (hps : e.allLevelParamsDefined ps = true) (n : Nat) :
    teleS M φ n (e.instantiateLevelParams ps us) = teleS M (Level.assign ps (lv φ us)) n e := by
  unfold teleS
  rw [evalTele_instLevels]
  exact evalTele_congr_φ (fun p hp => (assign_map_eval φ ps us hlen p hp).symm) n ρ₀ hps

theorem array_getD_toList (a : Array Expr) (i : Nat) (d : Expr) :
    a.getD i d = a.toList.getD i d := by
  simp only [Array.getD, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  split
  · next h => rw [Array.getElem?_eq_getElem h]; rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]; rfl

theorem preFields_pt (i : Nat) : preFields i (pt : V) = List.replicate i pt := by
  apply List.ext_getElem (by simp [preFields_length])
  intro j h1 h2
  simp [preFields, field_pt]

/-! ## The typing law at `Prop` -/

/-- **The typing law's body at `Prop`** (`StructFam.typing`'s `hzero`): at a fit whose fields
the projected field's type reads are the point, the body at the point is a graded type holding
it. -/
theorem structEntry_hzero {M : Name → List Nat → V} {φ : Name → Nat} (F : StructFam V)
    {T : Name} {cty : Expr} {lps : List Name} {us : List Level} {bodies : Array Expr}
    (hb : ConLeche.structProjBodies T F.nP F.nF cty = some bodies)
    (hcl : cty.looseBVarsBounded 0 = true) (hsc : (cty.stripPis (F.nP + F.nF)).isSome = true)
    (hC : CtorTele F M φ (cty.instantiateLevelParams lps us))
    (hwd : WellDenoted M φ σ₀ ρ₀ (cty.instantiateLevelParams lps us)) {i : Nat} (hi : i < F.nF)
    (ts fs : List V) (hp : FitsS F.pars ts) (hfs : FitsS (F.fields ts) fs)
    (hpt : ∀ j, j ≤ i → (j = i ∨ ConLeche.structUsedLater cty F.nP j = true) →
      fs.getD j pt = pt) :
    WellDenotedTy M φ σ₀ (pushList (ts ++ [pt]) ρ₀)
        ((bodies.toList.getD i default).instantiateLevelParams lps us) ∧
      (pt : V) ∈ˢ eval M φ σ₀ (pushList (ts ++ [pt]) ρ₀)
        ((bodies.toList.getD i default).instantiateLevelParams lps us) := by
  have hts : ts.length = F.nP := hp.length_eq
  have hlf : fs.length = F.nF := hfs.length_eq
  have hfit := (hC (ts ++ fs) (by simp [hts, hlf])).mpr (by
    rw [List.take_left' hts, List.drop_left' hts]; exact ⟨hp, hfs⟩)
  rw [show (ts ++ fs).length = F.nP + F.nF by simp [hts, hlf], teleS, evalTele_instLevels] at hfit
  rw [WD_instLevels] at hwd
  obtain ⟨hev, hwdiff⟩ := eval_structProjBody (M := M) (φ := Level.substFn φ lps us) (σ := σ₀) hb
    hcl hi hts (pt : V)
  obtain ⟨⟨hd, hty⟩, hm⟩ := evalTele_fit_dom (F.nP + F.nF) hwd hfit (F.nP + i) (by omega)
  have htake : (ts ++ fs).take (F.nP + i) = ts ++ fs.take i := by
    rw [List.take_append, hts, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  rw [htake] at hd hty hm
  -- the body at the point reads as at the fit's fields
  have hcongr : ∀ b, (piDom (F.nP + i) cty).hasLooseBVar b = true →
      pushList (ts ++ fs.take i) ρ₀ b = pushList (ts ++ preFields i (pt : V)) ρ₀ b := by
    intro b hb'
    rw [pushList_append, pushList_append]
    by_cases hbi : b < i
    · have hl1 : (fs.take i).length = i := by simp [hlf]; omega
      have hl2 : (preFields i (pt : V)).length = i := preFields_length i pt
      rw [pushList_lt _ _ b (by omega), pushList_lt _ _ b (by omega), preFields_pt]
      have hj : i - 1 - b < i := by omega
      have hr1 : (fs.take i).reverse.getD b empty = fs.getD (i - 1 - b) pt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), hl1,
          List.getElem?_take_of_lt hj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i - 1 - b < fs.length by omega)]
        rfl
      rw [hr1, List.reverse_replicate]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show b < i from hbi,
        ↓reduceIte, Option.getD_some]
      by_cases hu : ConLeche.structUsedLater cty F.nP (i - 1 - b) = true
      · rw [← List.getD_eq_getElem?_getD, hpt _ (by omega) (Or.inr hu)]
      · exfalso
        -- the rest after the field does not read it
        have hsome : (cty.stripPis (F.nP + (i - 1 - b) + 1)).isSome = true :=
          Rules.stripPis_mono hsc (by omega)
        obtain ⟨⟨bs, rest⟩, hst⟩ := Option.isSome_iff_exists.mp hsome
        have hrest : rest.hasLooseBVar 0 = false := by
          unfold ConLeche.structUsedLater at hu
          rw [hst] at hu
          have hu' : rest.hasLooseBVarB 0 = false := by simpa using hu
          rwa [ConLeche.Expr.hasLooseBVarB_eq] at hu'
        have hrb : rest = piBody (F.nP + (i - 1 - b) + 1) cty := stripPis_snd_eq_piBody _ hst
        have hsr : (rest.stripPis (b + 1)).isSome = true := by
          rw [hrb]
          exact (stripPis_add_isSome (F.nP + (i - 1 - b) + 1) (b + 1)
            (Rules.stripPis_mono hsc (by omega))).2
        have h0 := piDom_hasLooseBVar b hsr hrest
        rw [Nat.zero_add, hrb, piDom_piBody,
          show F.nP + (i - 1 - b) + 1 + b = F.nP + i by omega] at h0
        rw [h0] at hb'; exact nomatch hb'
    · have hl1 : (fs.take i).length = i := by rw [List.length_take]; omega
      rw [pushList_ge _ _ b (by omega), pushList_ge _ _ b (by rw [preFields_length]; omega), hl1,
        preFields_length]
  have hd' := (WD_congr_loose _ hcongr).mp hd
  have he' := eval_congr_loose (M := M) (φ := Level.substFn φ lps us) (σ := σ₀) _ hcongr
  have hfi : (ts ++ fs).getD (F.nP + i) empty = (pt : V) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hts,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    have := hpt i (Nat.le_refl _) (Or.inl rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this ⊢
    exact this
  rw [hfi] at hm
  rw [WellDenotedTy, WD_instLevels, eval_instLevels]
  refine ⟨⟨(hwdiff fun j _ => FieldOk_pt _).mpr hd', by rw [hev, ← he']; exact hty⟩, ?_⟩
  rw [hev, ← he']; exact hm

/-! ## The block's tables -/

section Tables

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

omit [SetTheory V] in
/-- A constructor of the block is stored at the constructors' environment. -/
theorem blockCtors_find (hndC : (p₁.allCtors.map (·.1.name)).Nodup) {c j : Nat} (hc : c < p₁.k)
    (hj : j < (blkMem p₁ c).ctors.length) :
    (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (blkCtor p₁ c j).1.name =
      some (ctorCI p₁ (c, j)) := by
  rw [consBlockCtors_eq_list]
  refine find?_append_nodup ?_
    (List.mem_reverse.mpr (List.mem_map_of_mem ((mem_ctorIx (x := (c, j))).mpr ⟨hc, hj⟩))) _
  rw [List.map_reverse, (List.reverse_perm _).nodup_iff, List.map_map,
    show (ConstantInfo.name ∘ ctorCI p₁) = fun x => (ctorCI p₁ x).name from rfl, ctorIx_names]
  exact hndC

omit [SetTheory V] in
/-- The formers' environment's lookups survive the constructors' conses. -/
theorem blockCtors_ext
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss) :
    ∀ n ci, env₁.find? n = some ci →
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci := by
  intro n ci hf
  rw [ConLeche.Semantics.consBlockCtors_find?_of_ne]
  · exact hf
  intro g hg hn
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
  obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hn
  have := ConLeche.checkBlockCtors_fresh hCtors ms.ctors (List.mem_map_of_mem hms) ct hct
  rw [hf] at this; exact nomatch this

omit [SetTheory V] in
theorem blockInds_isProp
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁)) :
    p₁.isProp = (Level.isEquiv p₁.resSort .zero == some true) := by
  obtain ⟨-, -, -, s0, -, -, hq, -⟩ := ConLeche.checkBlockInds_shape hInd
  subst hq; rfl

/-- **The block's projection tables extend the tower projection law** (see the module
docstring), at every model `M` of an environment `E` extending the constructors' environment
whose block names are the leaves.  Premises from other lanes: the datum's level locality
(`hloc`), the constructors' crest facts (`hcrest`, as `blockCtors_model`'s) and the fields'
smallness at a `Prop`-valued instance of a block not literally `Prop` (`hfieldsZ`, the
constructor check's field sorts `FieldSorts`, below the block's sort). -/
theorem blockTables_towerOk (m : EnvModel V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (isorts : List (List Level))
    (hloc : (BlockData.ofRun m.M p₁ isorts).LvLocal)
    (hcrest : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true)
    (hfieldsZ : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockData.ofRun m.M p₁ isorts).params ψ) ps →
      (BlockData.ofRun m.M p₁ isorts).w ψ = 0 → p₁.isProp = false →
      ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
        TeleIn 0 ((BlockData.ofRun m.M p₁ isorts).fields ψ c j ps
          ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ ps
            ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ ps))))
    {M' : Name → List Nat → V} (hcl : LfpClause M' (BlockData.ofRun m.M p₁ isorts).toLfp)
    {E : Env} {M : Name → List Nat → V}
    (hext : ∀ n ci, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci →
      E.find? n = some ci)
    (hM₀ : AgreeOn env m.M M) (hOff : AgreeOff env₁ p₁.memberNames m.M M)
    (hform : ∀ c, c < p₁.k →
      M (blkMem p₁ c).cvT.name = (BlockData.ofRun m.M p₁ isorts).formerLeaf c)
    (hctorM : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      M (blkCtor p₁ c j).1.name vals = (BlockData.ofRun m.M p₁ isorts).ctorLeaf c j vals)
    (hte : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ ψ : Name → Nat,
      TeleEq (teleS M ψ p₁.nP (blkCtor p₁ c j).1.type)
        ((BlockData.ofRun m.M p₁ isorts).params ψ))
    (hwdC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ (φ : Name → Nat)
      (us : List Level), us.length = p₁.lps.length →
      WellDenoted M φ σ₀ ρ₀ ((blkCtor p₁ c j).1.type.instantiateLevelParams p₁.lps us))
    {Q : List ProjTable} (hQ : ConLeche.blockTables p₁ p₁.projMembers = some Q) (φ : Name → Nat)
    (hT : TowerOk E M φ) : TowerOk (E.pushDelta [] Q) M φ := by
  obtain ⟨hm, -, hlpsEq, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hlps₁ : ∀ c, c < p₁.k → (blkMem p₁ c).cvT.levelParams = p₁.lps :=
    fun c hc => blockFormer_lps hInd hlps hc
  have hlen : p₁.memberNames.length = p₁.k := List.length_map _
  have hparsTE := blockFormers_parsTeleEq m hoff hInd hAt isorts
  have hdecl : ∀ ms ∈ p.members, ConLeche.MemberDeclaredWF env ms :=
    fun ms hms => (hAt ms hms).declaredWF
  have hfacts := (ConLeche.checkBlockInds_declaredFacts hdecl hInd).1
  -- one table's laws, at a member
  have hlaw : ∀ (i : Nat) (ctor : ConstantVal × Nat) (bodies : Array Expr) (E' : Env),
      i < p₁.k → (blkMem p₁ i).structCtor? = some ctor →
      ConLeche.structProjBodies (blkMem p₁ i).declared.name p₁.nP ctor.2 ctor.1.type
        = some bodies →
      (∀ n, E'.find? n = E.find? n) →
      let t : ProjTable := ⟨(blkMem p₁ i).declared.name, p₁.lps, p₁.nP, ctor.1.name, ctor.2, bodies⟩
      TowerTableLaw E' M φ t.structName t ∧
        ∀ i', i' < t.numFields → TowerEntryLaw E' M φ t.structName i' (t.entry i') := by
    intro i ctor bodies E' hc hsc hb hE t
    obtain ⟨hctors, hidx⟩ : (blkMem p₁ i).ctors = [ctor] ∧ (blkMem p₁ i).nIdx = 0 := by
      unfold MemberShape.structCtor? at hsc
      split at hsc
      · rename_i c' hc'
        split at hsc
        · rename_i h0
          obtain rfl := Option.some.inj hsc
          exact ⟨hc', beq_iff_eq.mp h0⟩
        · exact nomatch hsc
      · exact nomatch hsc
    have hj0 : 0 < (blkMem p₁ i).ctors.length := by rw [hctors]; simp
    obtain rfl : ctor = blkCtor p₁ i 0 := by unfold blkCtor; rw [hctors]; rfl
    have hn : (BlockData.ofRun m.M p₁ isorts).nctors i = 1 := by
      show (blkMem p₁ i).ctors.length = 1; rw [hctors]; rfl
    have hI : (BlockData.ofRun m.M p₁ isorts).nIdx i = 0 := hidx
    have hA := blockMemberAt hInd hAt hc
    have hTn : (blkMem p₁ i).declared.name = (blkMem p₁ i).cvT.name := hA.name.symm
    have hdlps : (blkMem p₁ i).declared.levelParams = p₁.lps := by rw [← hA.lps]; exact hlps₁ i hc
    have hfT : E'.find? (blkMem p₁ i).declared.name =
        some (.indInfo (blkMem p₁ i).declared (ConLeche.blockCapsAt p₁ i isRec)) := by
      rw [hE, hTn, ← memberNames_getD hc]
      exact hext _ _ (blockCtors_ext hCtors _ _ (blockFormers_find hInd hAt hnd hc))
    have hfC : E'.find? (blkCtor p₁ i 0).1.name = some (ctorCI p₁ (i, 0)) := by
      rw [hE]; exact hext _ _ (blockCtors_find (hallC ▸ hndC) hc hj0)
    obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj0
    have hccv := hrun.1.2
    obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
    obtain ⟨hfv, hlpd, -, hbnd⟩ := ConLeche.checkConstantVal_typeWF hccv
    have hlC : (blkCtor p₁ i 0).1.levelParams = p₁.lps := by
      rw [hlpsEq]; exact hClps _ (hallC ▸ blkCtor_mem_allCtors hc hj0)
    rw [hlC] at hlpd
    have hsc' : ((blkCtor p₁ i 0).1.type.stripPis (p₁.nP + (blkCtor p₁ i 0).2)).isSome = true := by
      rw [hst]; rfl
    obtain ⟨ty, hAc, hocc, hsA, -, hAr, -⟩ := hcrest i hc 0 hj0
    -- the family at a use's levels
    have hfam : ∀ us : List Level, us.length = p₁.lps.length →
        let F := StructFam.ofBlock hcl hc hn hI (lv φ us)
        F.L = M (blkMem p₁ i).declared.name (lv φ us) ∧
          F.K = M (blkCtor p₁ i 0).1.name (lv φ us) ∧
          CtorTele F M φ ((blkCtor p₁ i 0).1.type.instantiateLevelParams p₁.lps us) := by
      intro us hus F
      refine ⟨by show _ = _; rw [hTn, hform i hc]; rfl,
        by show _ = _; rw [hctorM i hc 0 hj0 _ (by simp [hus])]; rfl, fun ys hys => ?_⟩
      rw [teleS_instLevels_assign hus hlpd]
      exact ofStored_ctorTele (env₀ := env₁) hOff hloc hlen (ψ := Level.assign p₁.lps (lv φ us))
        (fun mm hmm => by rw [memberNames_getD hmm, hform mm hmm]; rfl) hfv hsc' hAc hsA hAr hocc
        (hte i hc 0 hj0 _) ys hys
    have hTex : ∃ (cvT : ConstantVal) (capsT : IndCaps),
        E'.find? (blkMem p₁ i).declared.name = some (.indInfo cvT capsT) ∧
          cvT.levelParams = p₁.lps := ⟨_, _, hfT, hdlps⟩
    refine ⟨towerTableLawS_of hTex fun us hus => ⟨_, (hfam us hus).1, (hfam us hus).2.1, rfl, rfl,
      fun cvC nPc nFc iT hf => ?_⟩, fun i' hi' => ?_⟩
    · rw [hfC] at hf
      obtain ⟨rfl, -, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      rw [hlC]; exact (hfam us hus).2.2
    have hi'' : i' < (blkCtor p₁ i 0).2 := hi'
    refine towerEntryLawS_of rfl rfl hi' hTex hfC hlC fun us hus => ?_
    obtain ⟨hL, hK, hC⟩ := hfam us hus
    let F := StructFam.ofBlock hcl hc hn hI (lv φ us)
    have hwd := hwdC i hc 0 hj0 φ us hus
    refine ⟨F, hL, hK, rfl, rfl, by rw [hlC]; exact hC, ?_, ?_⟩
    · intro ts fs hp hfs hw
      rw [show (t.entry i').body = bodies.toList.getD i' default from array_getD_toList _ _ _]
      exact structEntry_hpos F hb hbnd hC hwd hi' ts fs hp hfs hw
    · intro hw G ts fs hp hfs
      rw [show (t.entry i').body = bodies.toList.getD i' default from array_getD_toList _ _ _]
      refine structEntry_hzero F hb hbnd hsc' hC hwd hi' ts fs hp hfs fun j hj hor => ?_
      have hlf : fs.length = (blkCtor p₁ i 0).2 := hfs.length_eq
      cases hprop : p₁.isProp with
      | false =>
        exact FitsS.getD_pt_of_teleIn0 (hfieldsZ _ ts hp hw hprop i hc 0 hj0) hfs j (by omega)
      | true =>
        -- the rows of the guard, at `Prop`
        have hz : ∀ ψ : Name → Nat, p₁.resSort.eval ψ = 0 := by
          rw [blockInds_isProp hInd] at hprop
          exact fun ψ => ConLeche.Level.isEquiv_sound (beq_iff_eq.mp hprop) ψ
        have hR : RowsAt M φ (t.entry i') us (blkCtor p₁ i 0).1 0 := by
          rcases G with ⟨cvT, caps, s, hf, hs, hnz⟩ | hr | ⟨cvT, caps, u, hf, ht, hu⟩
          · exfalso
            rw [show (t.entry i').structName = (blkMem p₁ i).declared.name from rfl, hfT] at hf
            obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
            obtain ⟨s0, -, ⟨bs, hst0⟩, hs0⟩ := blockFormer_run hInd hc
            rcases hA.how with ⟨-, he⟩ | ⟨hdh, -⟩
            · rw [← he] at hs
              unfold ConLeche.formerResSort at hs
              rw [ConLeche.piResult_of_stripPis_sort _ hst0] at hs
              obtain rfl := (Option.some.inj hs)
              rw [ConLeche.Level.isAlwaysZero_of_eval fun ψ => by rw [hs0, hz]] at hnz
              exact nomatch hnz
            · have hrs : ConLeche.formerResSort (blkMem p₁ i).declared.type = none := by
                cases hrs : ConLeche.formerResSort (blkMem p₁ i).declared.type with
                | none => rfl
                | some _ => simp [ConLeche.formerDefHeaded, hrs] at hdh
              rw [hrs] at hs; exact nomatch hs
          · exact hr
          · rw [show (t.entry i').structName = (blkMem p₁ i).declared.name from rfl, hfT] at hf
            obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
            obtain ⟨hnP, hnI⟩ := blockCapsAt_tele p₁ i isRec
            rw [hnP, hnI, hidx, Nat.add_zero] at ht
            have hdf := hfacts (blkMem p₁ i).declared (by
              rw [← hm]; exact List.mem_map_of_mem (blkMem_mem hc))
            have hev : evalS M φ ((blkMem p₁ i).declared.type.instantiateLevelParams
                (blkMem p₁ i).declared.levelParams us) =
                piTele (teleS m.M (Level.assign p₁.lps (lv φ us))
                  (p₁.nP + (blkMem p₁ i).nIdx) (blkMem p₁ i).cvT.type)
                  fun _ => (univ (p₁.resSort.eval (Level.assign p₁.lps (lv φ us))) : V) := by
              show eval M φ σ₀ ρ₀ _ = _
              rw [eval_instLevels_assign (by rw [hdlps]; exact hus) hdf.2.1, hdlps,
                ← eval_congr_M hM₀ ρ₀ hdf.2.2.1,
                (blockFormer_sem m hoff hInd hAt hc _).2.2.1,
                (blockFormer_sem m hoff hInd hAt hc _).2.2.2]
            rw [hev, hidx, Nat.add_zero, hz] at ht
            have hts : FitsS (teleS m.M (Level.assign p₁.lps (lv φ us)) p₁.nP
                (blkMem p₁ i).cvT.type) ts := (hparsTE i hc _).fitsS_iff.mpr hp
            have hu0 : u = 0 := (towerPath_of_fits 0 hts).eq_zero ht
            rcases hu with hu | hr
            · exact absurd hu0 hu
            · rw [hu0] at hr; exact hr
        -- the rows put the read fields in `Prop`
        have hsI : (((blkCtor p₁ i 0).1.type.instantiateLevelParams (blkCtor p₁ i 0).1.levelParams
            us).stripPis ((t.entry i').numParams + (t.entry i').idx + 1)).isSome = true :=
          ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _
            (Rules.stripPis_mono hsc' (show p₁.nP + i' + 1 ≤ _ by
              show p₁.nP + i' + 1 ≤ p₁.nP + (blkCtor p₁ i 0).2; omega))
        rw [hlC] at hsI
        have hrows := hR (by rw [hlC]; exact hsI)
        rw [hlC] at hrows
        have hts : ts.length = p₁.nP := hp.length_eq
        have hfit := (hC (ts ++ fs) (by simp [hts, hlf]; rfl)).mpr (by
          show FitsS F.pars ((ts ++ fs).take p₁.nP) ∧
            FitsS (F.fields ((ts ++ fs).take p₁.nP)) ((ts ++ fs).drop p₁.nP)
          rw [List.take_left' hts, List.drop_left' hts]; exact ⟨hp, hfs⟩)
        rw [show (ts ++ fs).length = p₁.nP + (blkCtor p₁ i 0).2 by simp [hts, hlf]] at hfit
        have hsj : (((blkCtor p₁ i 0).1.type.instantiateLevelParams p₁.lps us).stripPis
            (p₁.nP + j)).isSome = true :=
          ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _
            (Rules.stripPis_mono hsc' (by omega))
        have hfit' := hfit
        rw [show p₁.nP + (blkCtor p₁ i 0).2 = (p₁.nP + j) + ((blkCtor p₁ i 0).2 - j) by omega,
          ← List.take_append_drop (p₁.nP + j) (ts ++ fs)] at hfit'
        obtain ⟨hpre, -⟩ := (fitsS_evalTele_add (p₁.nP + j) _ hsj
          (by simp [hts, hlf]; omega)).mp hfit'
        have hrow := hrows j (show j ≤ (t.entry i').idx from hj) (by
          rcases hor with rfl | h
          · exact Or.inl rfl
          · exact Or.inr h) _ hpre
        have hmem := (evalTele_fit_dom _ hwd hfit (p₁.nP + j) (by omega)).2
        have hrow0 := hrow
        rw [univ_zero (V := V)] at hrow0
        have h0 := eq_pt_of_mem_univZero hrow0 hmem
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hts,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)] at h0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact h0
  -- the loop over the members
  have key : ∀ (l : List MemberShape) (i : Nat) (E' : Env) (Q : List ProjTable),
      (∀ c e, l[c]? = some e → i + c < p₁.k ∧ blkMem p₁ (i + c) = e) →
      (∀ n, E'.find? n = E.find? n) → TowerOk E' M φ →
      ConLeche.blockTables p₁ (ConLeche.projMembersFrom p₁ i l) = some Q →
        TowerOk (E'.pushDelta [] Q) M φ := by
    intro l
    induction l with
    | nil =>
      intro i E' Q _ _ hT' hQ
      simp only [ConLeche.projMembersFrom, ConLeche.blockTables, Option.some.injEq] at hQ
      subst hQ
      cases E'; simpa [Env.pushDelta] using hT'
    | cons ms rest ih =>
      intro i E' Q hl hE hT' hQ
      obtain ⟨hik, hms⟩ := hl 0 ms rfl
      rw [Nat.add_zero] at hik hms
      have hl' : ∀ c e, rest[c]? = some e → i + 1 + c < p₁.k ∧ blkMem p₁ (i + 1 + c) = e := by
        intro c e hc
        have := hl (c + 1) e (by simpa using hc)
        rwa [show i + (c + 1) = i + 1 + c by omega] at this
      -- a member without projections has no table
      unfold ConLeche.projMembersFrom at hQ
      split at hQ
      case isFalse => exact ih (i + 1) E' Q hl' hE hT' hQ
      cases hsc : ms.structCtor? with
      | none =>
        rw [ConLeche.blockTables_cons_none hsc] at hQ
        exact ih (i + 1) E' Q hl' hE hT' hQ
      | some ctor =>
        obtain ⟨bodies, Qr, hb, hQr, rfl⟩ := ConLeche.blockTables_cons_some hsc hQ
        subst hms
        have hpush : E'.pushDelta [] (⟨(blkMem p₁ i).declared.name, p₁.lps, p₁.nP, ctor.1.name,
            ctor.2, bodies⟩ :: Qr) = (⟨E'.consts, ⟨(blkMem p₁ i).declared.name, p₁.lps, p₁.nP,
              ctor.1.name, ctor.2, bodies⟩ :: E'.tables⟩ : Env).pushDelta [] Qr := by
          simp [Env.pushDelta]
        rw [hpush]
        obtain ⟨htbl, hent⟩ := hlaw i ctor bodies E' hik hsc hb hE
        exact ih (i + 1) _ Qr hl' (fun n => hE n) (TowerOk.pushTable hT' htbl hent) hQr
  exact key p₁.members 0 E Q (fun c e hc => by
    rw [Nat.zero_add]
    refine ⟨(List.getElem?_eq_some_iff.mp hc).1, ?_⟩
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hc]; rfl) (fun _ => rfl) hT hQ

/-- **The block's constructors' conclusion indices are the datum's** (`GenResIdx`, the Gen
lane's premise) at every model of an environment extending the constructors' whose block
names are the former leaves: `ofStored_resIdx` at each stored constructor. -/
theorem blockCtors_genResIdx
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (M₀ : Name → List Nat → V) (isorts : List (List Level))
    (hloc : (BlockData.ofRun M₀ p₁ isorts).LvLocal)
    (hcrest : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true)
    {E : Env} (mE : EnvModel V E)
    (hext : ∀ n ci, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci →
      E.find? n = some ci)
    (hM₀ : AgreeOff env₁ p₁.memberNames M₀ mE.M)
    (hform : ∀ c, c < p₁.k →
      mE.M (blkMem p₁ c).cvT.name = (BlockData.ofRun M₀ p₁ isorts).formerLeaf c) :
    GenResIdx mE (BlockData.ofRun M₀ p₁ isorts).toLfp := by
  obtain ⟨hm, -, -, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  intro c hc j hj cv iT hf ψ ps fs hp hfs
  have hc' : c < p₁.k := hc
  have hj' : j < (blkMem p₁ c).ctors.length := hj
  rw [show (BlockData.ofRun M₀ p₁ isorts).toLfp.ctorName c j = (blkCtor p₁ c j).1.name from rfl,
    hext _ _ (blockCtors_find (hallC ▸ hndC) hc' hj')] at hf
  obtain ⟨rfl, -, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hf)
  obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc' hj'
  have hccv := hrun.1.2
  obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
  obtain ⟨hfv, -, -, -⟩ := ConLeche.checkConstantVal_typeWF hccv
  obtain ⟨ty, hA, hocc, hsA, hbody, -, hargs⟩ := hcrest c hc' j hj'
  have hpb := stripPis_snd_eq_piBody _ hst
  exact ofStored_resIdx (env₀ := env₁) hM₀ hloc (List.length_map _) (ψ := ψ)
    (fun mm hmm => by rw [memberNames_getD hmm, hform mm hmm]; rfl) hc' hfv
    (by rw [hst]; rfl) (T := (blkMem p₁ c).cvT.name) (us := p₁.lps.map .param)
    (by rw [← hpb, ConLeche.Expr.getAppFn_mkAppN]; rfl) hA hsA hbody hocc hargs hp hfs

/-- **The tables at the real model** (`blockTables_towerOk` read off `blockCtors_model`'s
model `mC`): at every model `M` of an environment `E` extending the constructors' environment
that agrees with `mC.M` there and has the tower projection law, the law holds with the block's
tables pushed. -/
theorem blockTables_towerOk_at (m : EnvModel V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (isorts : List (List Level))
    (hloc : (BlockData.ofRun m.M p₁ isorts).LvLocal)
    (hcrest : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true)
    (hfieldsZ : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockData.ofRun m.M p₁ isorts).params ψ) ps →
      (BlockData.ofRun m.M p₁ isorts).w ψ = 0 → p₁.isProp = false →
      ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
        TeleIn 0 ((BlockData.ofRun m.M p₁ isorts).fields ψ c j ps
          ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ ps
            ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ ps))))
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagm : AgreeOn env m.M mC.M)
    (hformC : ∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockData.ofRun m.M p₁ isorts).formerLeaf c)
    (hctorC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      mC.M (blkCtor p₁ c j).1.name vals = (BlockData.ofRun m.M p₁ isorts).ctorLeaf c j vals)
    (hteC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ ψ : Name → Nat,
      TeleEq (teleS mC.M ψ p₁.nP (blkCtor p₁ c j).1.type)
        ((BlockData.ofRun m.M p₁ isorts).params ψ))
    (hLC : mC.lfpBlocks = (BlockData.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks)
    (hOff : AgreeOff env₁ p₁.memberNames m.M mC.M)
    {E : Env} {M : Name → List Nat → V}
    (hext : ∀ n ci, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci →
      E.find? n = some ci)
    (hag : AgreeOn (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M M)
    {Q : List ProjTable} (hQ : ConLeche.blockTables p₁ p₁.projMembers = some Q) (φ : Name → Nat)
    (hT : TowerOk E M φ) : TowerOk (E.pushDelta [] Q) M φ := by
  obtain ⟨hm, -, hlpsEq, hnm, -, he⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm]; exact hnd
  -- the pre-block names stay stored up to the constructors' environment
  have henv₁ : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    intro n hn
    rw [he, ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hC₁ : ∀ n, (env₁.find? n).isSome = true →
      ((ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n).isSome = true := by
    intro n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [blockCtors_ext hCtors n ci hci]; rfl
  have hstoredT : ∀ c, c < p₁.k →
      ((ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (blkMem p₁ c).cvT.name).isSome
        = true := fun c hc => hC₁ _ (by
    rw [← memberNames_getD hc, blockFormers_find hInd hAt hnd hc]; rfl)
  have hstoredC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      ((ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (blkCtor p₁ c j).1.name).isSome
        = true := fun c hc j hj => by
    rw [blockCtors_find (hallC ▸ hndC) hc hj]; rfl
  have hcr : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (blkCtor p₁ c j).1.type.constsResolve (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)
        = true := fun c hc j hj => by
    obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
    exact Expr.constsResolve_of_find hC₁ (ConLeche.checkConstantVal_typeWF hrun.1.2).2.2.1
  refine blockTables_towerOk m hoff hInd hAt hlps hClps hnd hndC hCtors isorts hloc hcrest
    hfieldsZ (hcl := (mC.lfp_ok _ (by rw [hLC]; exact List.mem_cons_self)).1) hext
    (fun n hn => (hagm n hn).trans (hag n (hC₁ n (henv₁ n hn))))
    ⟨fun n hn ho => (hOff.off n hn ho).trans (hag n (hC₁ n hn)),
      fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    (fun c hc => by rw [← hag _ (hstoredT c hc)]; exact hformC c hc)
    (fun c hc j hj vals hl => by rw [← hag _ (hstoredC c hc j hj)]; exact hctorC c hc j hj vals hl)
    (fun c hc j hj ψ => by
      rw [show teleS M ψ p₁.nP (blkCtor p₁ c j).1.type = teleS mC.M ψ p₁.nP (blkCtor p₁ c j).1.type
        from (evalTele_congr_M hag _ _ (hcr c hc j hj)).symm]
      exact hteC c hc j hj ψ)
    (fun c hc j hj φ' us hus => by
      have hlC : (blkCtor p₁ c j).1.levelParams = p₁.lps := by
        rw [hlpsEq]; exact hClps _ (hallC ▸ blkCtor_mem_allCtors hc hj)
      have hf := blockCtors_find (env₁ := env₁) (hallC ▸ hndC) hc hj
      have hcv : (ctorCI p₁ (c, j)).toConstantVal = (blkCtor p₁ c j).1 := rfl
      have hus' : us.length = (ctorCI p₁ (c, j)).toConstantVal.levelParams.length := by
        rw [hcv, hlC]; exact hus
      have h := (mC.const_at hf hus' φ' σ₀ ρ₀).1.1
      rw [hcv, hlC] at h
      exact (WD_congr_M hag ρ₀ (by
        rw [Expr.constsResolve_instantiateLevelParams]; exact hcr c hc j hj)).mp h)
    hQ φ hT
  · obtain ⟨h1, h2⟩ := hOff.nat hs
    refine ⟨h1.trans (hag _ ?_), h2.trans (hag _ ?_)⟩ <;>
      simp only [ConLeche.natLitStored, Bool.and_eq_true] at hs
    · exact hC₁ _ hs.1.2
    · exact hC₁ _ hs.2
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hOff.str hs
    simp only [ConLeche.strLitStored, Bool.and_eq_true] at hs
    exact ⟨h1.trans (hag _ (hC₁ _ hs.1.1.1.1.1.2)), h2.trans (hag _ (hC₁ _ hs.1.1.1.2)),
      h3.trans (hag _ (hC₁ _ hs.1.1.2)), h4.trans (hag _ (hC₁ _ hs.1.2)),
      h5.trans (hag _ (hC₁ _ hs.2))⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hOff.bytes hs
    obtain ⟨-, -, -, -, g5, -, g7, g8, g9, -, g11, g12⟩ := ConLeche.byteLitStored_iff.mp hs
    exact ⟨h1.trans (hag _ (hC₁ _ g5)), h2.trans (hag _ (hC₁ _ g7)),
      h3.trans (hag _ (hC₁ _ g8)), h4.trans (hag _ (hC₁ _ g9)),
      h5.trans (hag _ (hC₁ _ g11)), h6.trans (hag _ (hC₁ _ g12))⟩

end Tables

end ConLeche.Model
