module

public import ConLeche.Model.Modular.RestrictBase
public import ConLeche.Model.RecRulesCons

public section

/-!
# A context's recursor rules and projection entries, read from their sources

The fourth part of `ctxModel` (`Model/Modular/Restrict.lean`): `RecRules` and `TowerOk` at the
context.  A recursor and a structure are inductive kinds, so the context stores its source's
copy; what a rule's law reads (the recursor's type, the rule's right-hand side and nested pins,
the constructor, its type and its family) and what an entry's law reads (the structure, its
constructor and their types, the entry's body) is read alike from the source (`CtxRead.scope`,
`CtxRead.deep`), so each law is the source's, transported: the restriction twins
(`recRuleLawS_ag`, `towerEntryLawS_ag`, `towerTableLawS_ag`) of the extension transports of
`Model/RecRulesCons.lean`, over the part `R` read alike in place of the prefix.
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem SetTheory
open ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

/-! ## A constructor's family -/

/-- A constructor's family reads the lookup at the name its type concludes in, where the two
copies there are alike. -/
theorem ctorTypeFamilyS_alike {f g : Name → Option ConstantInfo} {cvj : ConstantVal}
    (h : ∀ T us, cvj.type.piResult.getAppFn = .const T us → LookAlike (f T) (g T)) :
    ctorTypeFamily f cvj = ctorTypeFamily g cvj := by
  unfold ctorTypeFamily ctorFamily
  split
  · next T us hh =>
    obtain ⟨a, b, e1, e2, hab⟩ := h T us hh
    rw [e1, e2]
    rcases hab with rfl | ⟨-, h1, h2⟩
    · rfl
    · cases a <;> cases b <;> simp_all [ConstantInfo.isStmtKind]
  · rfl

theorem ctorTypeFamilyS_find {f : Name → Option ConstantInfo} {cvj cvT : ConstantVal}
    {caps : IndCaps} (h : ctorTypeFamily f cvj = some (cvT, caps)) :
    ∃ T us, cvj.type.piResult.getAppFn = .const T us ∧ f T = some (.indInfo cvT caps) := by
  unfold ctorTypeFamily ctorFamily at h
  split at h
  · next T us hh =>
    split at h
    · next hf =>
      cases Option.some.inj h
      exact ⟨T, us, hh, hf⟩
    · exact nomatch h
  · exact nomatch h

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-! ## The recursor rules -/

/-- **A rule's law reads alike.** -/
theorem ruleAg {φ : Name → Nat} {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hf : C.find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    RuleAg (E n) C (R n) (S.m n).M MC φ n cv rl := by
  have hn := isSome_of hf
  obtain ⟨hrhsR, hcR, hpinsR⟩ := (S.scopeR hf).2.2.1 cv mI rP isK rules rfl rl hrl
  refine ⟨S.agree hn, (S.leafSelf hf).symm, (S.leaf n hn _ hcR).symm, resR (S.scopeR hf).1,
    resR hrhsR, fun lvls pins hp p hpp => resR (hpinsR lvls pins hp p hpp),
    fun hfc => S.findE hn hcR hfc rfl,
    fun hfc => S.deepType hn hcR (S.findC hn hcR hfc rfl) rfl, fun {cvj} _ _ _ hfc us h => ?_⟩
  have hfcC := S.findC hn hcR hfc rfl
  have hty := S.deepType hn hcR hfcC rfl
  have hfam : ctorTypeFamily C.find? cvj = ctorTypeFamily (E n).find? cvj :=
    ctorTypeFamilyS_alike fun T us hh =>
      S.look hn (Expr.find?_isSome_of_piResult_getAppFn_const hty hh)
  obtain ⟨cvT, caps, hfC, hlen, hor⟩ := h
  obtain ⟨T, us', hh, hfT⟩ := ctorTypeFamilyS_find hfC
  have hTR := Expr.find?_isSome_of_piResult_getAppFn_const hty hh
  have hTr : (cvT.type.instantiateLevelParams cvT.levelParams us).constsResolve (R n) = true :=
    resInst (S.deepType hn hTR hfT rfl) cvT.levelParams us
  refine ⟨cvT, caps, hfam ▸ hfC, hlen, hor.imp_right fun ⟨h1, w, hw, htow⟩ => ⟨h1, w, hw, ?_⟩⟩
  unfold evalS at htow ⊢
  rw [← S.eval_eq hn hTr]; exact htow

theorem rec_rules : RecRules C MC := by
  intro φ n cv mI rP isK rules hf rl hrl
  exact recRuleLawS_ag (S.ruleAg hf hrl)
    ((S.m n).laws.rec_rules φ n cv mI rP isK rules (S.src_ind hf rfl) rl hrl)

/-! ## The projection tables and entries -/

theorem tower_ok (φ : Name → Nat) : TowerOk C MC φ := by
  refine ⟨fun T tbl ht => ?_, fun T i entry hfP => ?_⟩
  · obtain ⟨-, -, hT⟩ := Env.findTable?_mem ht
    have hR := S.read.self T hT
    have htE : (E T).findTable? T = some tbl := by rw [← S.table_eq hT hR]; exact ht
    obtain ⟨⟨cvT, capsT, hfT, hlT⟩, heta⟩ := ((S.m T).laws.tower_ok φ).table T tbl htE
    have hfTC := S.findC hT hR hfT rfl
    obtain ⟨-, -, -, hind, -⟩ := S.scopeR hfTC
    obtain ⟨hcR, -⟩ := (hind cvT capsT rfl).2 tbl ht
    have hMT : MC T = (S.m T).M T := S.leaf T hT T hR
    have hMC : MC tbl.ctor = (S.m T).M tbl.ctor := S.leaf T hT _ hcR
    refine ⟨⟨cvT, capsT, hfTC, hlT⟩, fun cv' caps' hf' us hus => ?_⟩
    obtain ⟨hl1, hl2⟩ := heta cv' caps' (S.findE hT hR hf' rfl) us hus
    refine ⟨fun ts x hlen hfam hmem => ?_, fun he cvC' nPc nFc iT hfC' ts x hlen hfam hxm hne => ?_⟩
    · rw [hMT] at hfam hmem
      rw [hMC]
      exact hl1 ts x hlen hfam hmem
    · rw [hMT] at hfam hxm
      have hCr : (cvC'.type.instantiateLevelParams cvC'.levelParams us).constsResolve (R T) = true :=
        resInst (S.deepType hT hcR hfC' rfl) cvC'.levelParams us
      unfold teleS
      rw [← evalTele_congr_M (S.agree hT) _ _ hCr]
      exact hl2 he cvC' nPc nFc iT (S.findE hT hcR hfC' rfl) ts x hlen hfam hxm hne
  · obtain ⟨tbl, ht, hi, rfl⟩ := Env.findProj?_some hfP
    obtain ⟨-, hsn, hT⟩ := Env.findTable?_mem ht
    have hR := S.read.self T hT
    have hfPE : (E T).findProj? T i = some (tbl.entry i) := by
      rw [← S.findProj_eq hT hR]; exact hfP
    obtain ⟨h1, h2, h3, ⟨cvT, capsT, hfT, hlT⟩, cvC, iTC, hfC, hlC, hlaw⟩ :=
      ((S.m T).laws.tower_ok φ).entry T i _ hfPE
    have hfTC := S.findC hT hR hfT rfl
    obtain ⟨-, -, -, hind, -⟩ := S.scopeR hfTC
    obtain ⟨hcR, hbR⟩ := (hind cvT capsT rfl).2 tbl ht
    have hctor : (tbl.entry i).ctor = tbl.ctor := rfl
    rw [hctor] at hfC
    have hfCC := S.findC hT hcR hfC rfl
    have hsnT : (tbl.entry i).structName = T := hsn
    have hMT : MC T = (S.m T).M T := S.leaf T hT T hR
    have hMC : MC tbl.ctor = (S.m T).M tbl.ctor := S.leaf T hT _ hcR
    have hsz := ((S.m T).wf.table (by rw [← S.table_eq hT hR]; exact ht)).2.1
    have hbmem : tbl.bodies.getD i default ∈ tbl.bodies.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hi)]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    refine ⟨h1, h2, h3, ⟨cvT, capsT, hfTC, hlT⟩, cvC, iTC, by rw [hctor]; exact hfCC, hlC,
      fun us hus => ?_⟩
    obtain ⟨hA, hB⟩ := hlaw us hus
    have hbr : ((tbl.entry i).body.instantiateLevelParams (tbl.entry i).levelParams
        us).constsResolve (R T) = true := resInst (resR (hbR _ hbmem)) _ us
    have hCr : (cvC.type.instantiateLevelParams cvC.levelParams us).constsResolve (R T) = true :=
      resInst (S.deepType hT hcR hfCC rfl) cvC.levelParams us
    have hguard : TowerGuardAt C MC φ (tbl.entry i) us cvC →
        TowerGuardAt (E T) (S.m T).M φ (tbl.entry i) us cvC := by
      have hrows : ∀ u, RowsAt MC φ (tbl.entry i) us cvC u →
          RowsAt (S.m T).M φ (tbl.entry i) us cvC u :=
        fun u hr hs => towerRowsAtS_back (S.agree hT) hCr (hr hs)
      rintro (⟨cvT', caps, s, hf, hres, hz⟩ | hr | ⟨cvT', caps, u, hf, htow, hor⟩)
      · rw [hsnT] at hf
        exact .inl ⟨cvT', caps, s, by rw [hsnT]; exact S.findE hT hR hf rfl, hres, hz⟩
      · exact .inr (.inl (hrows 0 hr))
      · rw [hsnT] at hf
        have hTr : (cvT'.type.instantiateLevelParams cvT'.levelParams us).constsResolve (R T)
            = true := resInst (S.deepType hT hR hf rfl) cvT'.levelParams us
        refine .inr (.inr ⟨cvT', caps, u, by rw [hsnT]; exact S.findE hT hR hf rfl, ?_, hor.imp_right (hrows u)⟩)
        unfold evalS at htow ⊢
        rw [← S.eval_eq hT hTr]
        exact htow
    refine ⟨fun vs x hl hsp hne hxm hg => ?_, fun ys hl hsp hfit hne => ?_⟩
    · rw [hMT] at hsp hne hxm
      obtain ⟨hf, hw, hm⟩ := hA vs x hl hsp hne hxm (hg.imp_left hguard)
      exact ⟨hf, ⟨(S.WD_eq hT hbr _ _ _).mpr hw.1, by rw [S.eval_eq hT hbr]; exact hw.2⟩,
        by rw [S.eval_eq hT hbr]; exact hm⟩
    · rw [hctor, hMC] at hsp hne ⊢
      unfold teleS at hfit
      rw [← evalTele_congr_M (S.agree hT) _ _ hCr] at hfit
      exact hB ys hl hsp hfit hne

end CtxSrc

end ConLeche.Model.Modular
