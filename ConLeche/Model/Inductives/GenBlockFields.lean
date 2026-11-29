module

public import ConLeche.Model.Inductives.BlockCtorsStageS
public import ConLeche.Model.Inductives.BlockInstallS
public import ConLeche.Model.Inductives.GenRuleWire
public import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Model.Inductives.StructBodyS
import ConLeche.Verify.ProjGuard
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.CheckerF
import ConLeche.Model.RulesS.OpenKit

public section

/-!
# The block's fields under a large eliminator, on values (task NOTERM, Gen bulk W2)

The rows `GenBlockOpenS.fields` and `GenBlockOpenS.propFields` (`BlockStepS.lean`) at the block
step's situation, from the constructors' check (the old `blockDeclaredFit_srcVals_zero`,
`blockCtorFieldProp`).  Under a large eliminator at a `Prop`-valued instance (`w ψ = 0`) every
field of a constructor is either a proof or one of its result indices:

* the constructor check's field sorts (`FieldSorts`, `checkStructFieldSortsI`): at a block not
  literally `Prop` every field's sort is below the block's (so `0` at the instance); at a
  `Prop` block with a large eliminator it is `0`, or the field is one of the conclusion's index
  arguments;
* a field of sort `0` is the point (`ctorFields_at`): the stored constructor type opened at the
  parameters and the fields (`open_at_fit`, at the formers' model valued by their leaves,
  `blockFormers_real`), the field's domain inferred into its sort (`sortRowAtF`), its value read
  at the carrier's holes (the override law, `BlockDataS.override_tele`);
* an index field IS a result index: the opened conclusion's arguments read as the stored ones
  under the field values (`openPisAtFvars_args_eval`), which are the datum's result indices at
  the carrier (`ofStored_resIdx`).

Hence two field spines with equal result indices are equal (`blockPropFields_run`, the row
`propFields`), and two hole fits at one index tuple have equal fields (`blockFields_run`, the row
`fields`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape
  NestFieldKind openPisAtFvars σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The opened conclusion's arguments -/

section Open

variable {M : Name → List Nat → V} {φ : Name → Nat}

omit [SetTheory V] in
theorem getAppArgs_instantiate1_constHead {v : Expr} {k : Nat} {I : Name} {us : List Level} :
    ∀ (E : Expr), E.getAppFn = .const I us →
      (E.instantiate1 v k).getAppFn = .const I us ∧
        (E.instantiate1 v k).getAppArgs = E.getAppArgs.map (·.instantiate1 v k) := by
  intro E
  induction E with
  | app f a ihf _ =>
    intro h
    simp only [Expr.getAppFn] at h
    obtain ⟨h1, h2⟩ := ihf h
    simp only [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs, h1, h2, List.map_append,
      List.map_cons, List.map_nil, true_and]
  | const => intro h; simp_all [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs]
  | _ => intro h; simp [Expr.getAppFn] at h

/-- **The opened conclusion's arguments read as the telescope body's** under the field values,
at a frame holding them at their levels, when the body is headed by a constant (the
constant-headed `openRestE_args_eval`). -/
theorem openPisAtFvars_args_eval :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {r : Expr} (σ : Nat → V) (fs : List V)
      {I : Name} {us : List Level},
      openPisAtFvars n e d = some (fvs, r) → (e.stripPis n).isSome = true →
      Expr.fvarsBelow d e → fs.length = n →
      (∀ l, l < n → σ (d + l) = fs.getD l empty) → (piBody n e).getAppFn = .const I us →
      r.getAppArgs.map (eval M φ σ ρ₀) =
        (piBody n e).getAppArgs.map (eval M φ σ (pushList fs ρ₀))
  | 0, e, d, fvs, r, σ, fs, I, us, hop, _, _, hl, _, _ => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨-, rfl⟩ := hop
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    rfl
  | n + 1, .forallE A B, d, fvs, r, σ, fs, I, us, hop, hs, hfb, hl, hσ, hh => by
    simp only [openPisAtFvars] at hop
    split at hop
    · next fvs' r' hop' =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hop)
      simp only [Expr.stripPis, Option.isSome_map] at hs
      obtain ⟨f, fs', rfl⟩ : ∃ f fs', fs = f :: fs' := by
        cases fs with
        | nil => simp at hl
        | cons f fs' => exact ⟨f, fs', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hbB : Expr.fvarsBelow d B := hfb.2
      have hpb : piBody (n + 1) (.forallE A B) = piBody n B := rfl
      rw [hpb] at hh ⊢
      have hs' := Expr.stripPis_instantiate1_isSome (v := .fvar d A) n 0 hs
      have hpi := RulesS.piBody_instantiate1 (.fvar d A) n 0 hs
      rw [Nat.zero_add] at hpi
      obtain ⟨hh', hargs⟩ := getAppArgs_instantiate1_constHead (v := .fvar d A) (k := n) _ hh
      have ih := openPisAtFvars_args_eval n (e := B.instantiate1 (.fvar d A)) (d := d + 1) σ fs'
        hop' hs' (ConLeche.Expr.fvarsBelow_instantiate1 0 hbB) hl
        (fun l hl' => by
          have := hσ (l + 1) (by omega)
          rw [show d + (l + 1) = d + 1 + l by omega] at this
          simpa using this) (by rw [hpi]; exact hh')
      rw [ih, hpi, hargs, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      show eval M φ σ (pushList fs' ρ₀) (x.instantiate1 (.fvar d A) n) =
        eval M φ σ (pushList fs' (push f ρ₀)) x
      rw [eval_instantiate1 (by simp [Expr.looseBVarsBounded]), eval_fvar,
        show σ d = f by simpa using hσ 0 (by omega), ← hl,
        show fs'.length = 0 + fs'.length by simp, ← pushList_instE, instE_zero]
    · exact nomatch hop
  | _ + 1, .bvar _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .fvar _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .sort _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .const _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .app _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .lam _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .lit _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, _, _, _, hs, _, _, _, _ => by simp [Expr.stripPis] at hs

end Open

/-! ## A constructor's fields at the carrier -/

section Fields

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}

/-- **A constructor's fields at the carrier, per field** (see the module docstring): the
constructor check's field sorts, a field of sort `0` at an instance is the point, and a field
that is one of the conclusion's index arguments is the result index there. -/
theorem ctorFields_at (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (mF : EnvModelS V env₁) (hoffF : OffBase env₁ mF.M) (hagF : AgreeOn env m.M mF.M)
    (hvalF : ∀ c, c < p₁.k →
      mF.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c)
    (hnd₁ : p₁.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hloc : (BlockDataS.ofRun m.M p₁ isorts).LvLocal)
    (hcrest : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true)
    {c j : Nat} (hc : c < p₁.k) (hj : j < (blkMem p₁ c).ctors.length) :
    ∃ (xFvs idxArgs : List Expr) (sorts : List Level),
      ConLeche.FieldSorts .verified env₁ p₁.isProp p₁.large p₁.resSort p₁.nP xFvs idxArgs
        (blkCtor p₁ c j).2 sorts ∧
      ∀ (ψ : Name → Nat) (ps fs : List V),
        FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
        FitsS ((BlockDataS.ofRun m.M p₁ isorts).fields ψ c j ps
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps))) fs →
        (∀ i u, i < (blkCtor p₁ c j).2 → sorts[i]? = some u → u.eval ψ = 0 →
          fs.getD i empty = pt) ∧
        (∀ i l x, xFvs[i]? = some x → idxArgs[l]? = some x →
          fs.getD i empty = ((BlockDataS.ofRun m.M p₁ isorts).resIdx ψ c j ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps
              ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps)) fs).getD l empty) := by
  obtain ⟨sorts, hrun⟩ := blockCtor_run hCtors hc hj
  obtain ⟨⟨-, hccv⟩, ⟨cbs, es, hst, -⟩, fvsP, crest₀, tfvs, trest, xFvs, idxArgs, hopC, -, -,
    hopF, -, -, -, hFS⟩ := hrun
  refine ⟨xFvs, idxArgs, sorts, hFS, fun ψ ps fs hp hfs => ?_⟩
  have hlenP : ps.length = p₁.nP := hp.length_eq
  have hlenF : fs.length = (blkCtor p₁ c j).2 := hfs.length_eq
  obtain ⟨hfv, hbv, -, -, hwdT⟩ := checked_graded mF hoffF hccv ψ
  have hsT : ((blkCtor p₁ c j).1.type.stripPis (p₁.nP + (blkCtor p₁ c j).2)).isSome = true := by
    rw [hst]; rfl
  have hsP : ((blkCtor p₁ c j).1.type.stripPis p₁.nP).isSome = true :=
    RulesS.stripPis_mono hsT (Nat.le_add_right _ _)
  have hop := ConLeche.openPisAtFvars_append p₁.nP hopC (by rw [Nat.zero_add]; exact hopF)
  obtain ⟨ty, hA, hocc, hsA, hbody, hAr, hargs⟩ := hcrest c hc j hj
  have hOF := agreeOff_of_run hInd hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds hagF
  have hM : ∀ mm, mm < p₁.k → mF.M (p₁.memberNames.getD mm .anonymous) (p₁.lps.map ψ) =
      (BlockDataS.ofRun m.M p₁ isorts).formerLeaf mm (p₁.lps.map ψ) := fun mm hmm => by
    rw [memberNames_getD hmm, hvalF mm hmm]
  -- the fit of the stored type's parameters and fields, at the formers' model
  have htele := BlockDataS.override_tele (d := BlockDataS.ofRun m.M p₁ isorts) hloc
    (List.length_map _) (M := mF.M) hM hfv hsT hA hsA hp
  have hfsF : FitsS (evalTele mF.M ψ σ₀ (blkCtor p₁ c j).2 (pushList ps ρ₀)
      (piBody p₁.nP (blkCtor p₁ c j).1.type)) fs := by
    have h2 : FitsS (evalTele mF.M ψ σ₀ (blkCtor p₁ c j).2 (pushList ps ρ₀)
        (piBody (BlockDataS.ofRun m.M p₁ isorts).nP (blkCtor p₁ c j).1.type)) fs := by
      rw [htele, ← evalTele_congr_off hOF _ _ hAr hocc]; exact hfs
    exact h2
  have hpF : FitsS (evalTele mF.M ψ σ₀ p₁.nP ρ₀ (blkCtor p₁ c j).1.type) ps :=
    (blockCtor_parsTeleEq m hoff hInd hAt hCtors mF hoffF hagF isorts hc hj ψ).symm.fitsS_iff.mp hp
  have hfit : FitsS (evalTele mF.M ψ σ₀ (p₁.nP + (blkCtor p₁ c j).2) ρ₀ (blkCtor p₁ c j).1.type)
      (ps ++ fs) := (fitsS_evalTele_add p₁.nP _ hsP hlenP).mpr ⟨hpF, hfsF⟩
  let σ : Nat → V := fun l => (ps ++ fs).getD l empty
  obtain ⟨hσx, -, -, -⟩ := open_at_fit (M := mF.M) (φ := ψ) hop hfv hbv hsT hwdT.1 hfit
    (σ := σ) (fun _ _ => rfl)
  obtain ⟨-, hvx⟩ := openPisAtFvars_vars _ hopF
  obtain ⟨hlp, -⟩ := openPisAtFvars_vars _ hopC
  have hwx := (ConLeche.openPisAtFvars_WScoped _ _ 0 hop
    (Expr.WScoped.of_not_hasFvar (d := 0) hfv)).1
  have hbx := (ConLeche.Verify.openPisAtFvars_bounded _ hop hbv).2
  have hσi : ∀ i, σ (p₁.nP + i) = fs.getD i empty := fun i => by
    show (ps ++ fs).getD (p₁.nP + i) empty = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenP,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  refine ⟨fun i u hi hu hu0 => ?_, fun i l x hx hl => ?_⟩
  · -- a field of sort `0` is the point
    obtain ⟨fv, ty', u', hfv', hu', hinf, hens, -, -⟩ := hFS.2 i hi
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    obtain ⟨D, rfl⟩ := hvx i fv hfv'
    have hmem : Expr.fvar (p₁.nP + i) D ∈ fvsP ++ xFvs :=
      List.mem_append_right _ (List.mem_of_getElem? hfv')
    have hok := hσx _ hmem
    have hfrD : Frame (p₁.nP + i) D := by
      refine ⟨?_, hbx _ hmem, fun q hq => ?_⟩
      · have := hwx _ hmem
        simp only [Expr.WScoped] at this
        exact this.2
      · have hq' : q ∈ (Expr.fvar (p₁.nP + i) D).fvarLeaves := by
          simp [Expr.fvarLeaves, hq]
        rcases ConLeche.Verify.openPisAtFvars_leaves _ hop q (Or.inr ⟨_, hmem, hq'⟩) with h | h
        · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hfv] at h; exact nomatch h
        · exact hbx _ h
    have hσD : FvarsOk mF.M ψ σ D := fun q hq => hok q (by simp [Expr.fvarLeaves, hq])
    have hinf' : ConLeche.inferTypeCore .verified false env₁ (p₁.nP + i) D = .ok ty' := hinf
    obtain ⟨-, hmU⟩ := sortRowAtF (harvestClaims mF hoffF ψ) mF.wf hinf' hens hfrD σ hσD
    rw [hu0, univ_zero] at hmU
    have h0 := (hok (p₁.nP + i, D) (by simp [Expr.fvarLeaves])).1
    rw [hσi] at h0
    exact eq_pt_of_mem_univZero hmU h0
  · -- an index field is the result index
    obtain ⟨D, rfl⟩ := hvx i x hx
    have hpb := stripPis_snd_eq_piBody _ hst
    have hhead : (piBody (p₁.nP + (blkCtor p₁ c j).2) (blkCtor p₁ c j).1.type).getAppFn =
        .const (blkMem p₁ c).cvT.name (p₁.lps.map .param) := by
      rw [← hpb, ConLeche.Expr.getAppFn_mkAppN]; rfl
    have hev := openPisAtFvars_args_eval (M := mF.M) (φ := ψ) _ σ (ps ++ fs) hop hsT
      (Expr.WScoped.of_not_hasFvar (d := 0) hfv).fvarsBelow (by simp [hlenP, hlenF])
      (fun l _ => by simp [σ]) hhead
    rw [ConLeche.Expr.getAppArgs_mkAppN] at hev
    have hev' := congrArg (List.drop p₁.nP) hev
    simp only [Expr.getAppArgs, List.nil_append, List.map_append] at hev'
    rw [List.drop_left' (by rw [List.length_map, hlp]), ← List.map_drop] at hev'
    have hres := ofStored_resIdx (env₀ := env₁) hOF hloc (List.length_map _) (ψ := ψ)
      (fun mm hmm => by rw [memberNames_getD hmm, hvalF mm hmm]; rfl) hc hfv hsT
      (T := (blkMem p₁ c).cvT.name) (us := p₁.lps.map .param) hhead hA hsA hbody hocc hargs hp hfs
    have hargsEq : idxArgs.map (eval mF.M ψ σ ρ₀) =
        (BlockDataS.ofRun m.M p₁ isorts).resIdx ψ c j ps
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps)) fs := by
      rw [hev']
      refine Eq.trans ?_ hres
      rw [piBody_add, pushList_append]
      refine List.map_congr_left fun a ha => eval_fvar_irrel ?_ σ σ₀ _
      exact hasFvar_getAppArgs _ (hasFvar_piBody _ (hasFvar_piBody _ hfv)) a
        (List.mem_of_mem_drop ha)
    rw [← hargsEq, ← hσi i]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hl, Option.map_some,
      Option.getD_some, eval_fvar]

/-- **`GenBlockOpenS.propFields` at the block step's situation** (the old
`BlockCtorFacts.srcProp`): under a large eliminator, at a `Prop`-valued instance, two field
spines of one constructor at the carrier with equal result indices are equal. -/
theorem blockPropFields_run (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (hsorts : ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts) :
    p₁.large = true → LfpPropFieldsS (BlockDataS.ofRun m.M p₁ isorts).toLfp := by
  intro hL
  obtain ⟨hloc, hcrest, -, -⟩ := blockCtorsStageS m hoff hcov hInd hAt hlps hClps hresM hresC
    hnd hndC hCtors hPos hsorts
  obtain ⟨mF, hagF, -, hoffF, -, hvalF⟩ :=
    blockFormers_real m hoff hcov hInd hAt hlps hresM hnd isorts
  obtain ⟨-, -, -, hnm, -, -⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm]; exact hnd
  intro ψ hw c hc j hj ps ps' fs fs' hp hp' hfs hfs' hres
  have hc' : c < p₁.k := hc
  have hj' : j < (blkMem p₁ c).ctors.length := hj
  obtain ⟨xFvs, idxArgs, sorts, hFS, hat⟩ :=
    ctorFields_at m hoff hInd hAt mF hoffF hagF hvalF hnd₁ hCtors hloc hcrest hc' hj'
  obtain ⟨ha, hb⟩ := hat ψ ps fs hp hfs
  obtain ⟨ha', hb'⟩ := hat ψ ps' fs' hp' hfs'
  have hl : fs.length = (blkCtor p₁ c j).2 := hfs.length_eq
  have hl' : fs'.length = (blkCtor p₁ c j).2 := hfs'.length_eq
  have hw' : p₁.resSort.eval ψ = 0 := hw
  have key : ∀ i, i < (blkCtor p₁ c j).2 → fs.getD i empty = fs'.getD i empty := by
    intro i hi
    obtain ⟨fv, ty, u, hfv, hu, -, -, hleq, hz⟩ := hFS.2 i hi
    have hpt : u.eval ψ = 0 → fs.getD i empty = fs'.getD i empty := fun h0 => by
      rw [ha i u hi hu h0, ha' i u hi hu h0]
    cases hP : p₁.isProp with
    | false =>
      have := Level.leq_sound (hleq hP) ψ
      exact hpt (by omega)
    | true =>
      rcases hz hP hL with h | h
      · have h' : Level.isEquiv u .zero = some true := by simpa using h
        exact hpt ((Level.isEquiv_sound h' ψ).trans rfl)
      · obtain ⟨l, hl⟩ := List.getElem?_of_mem (List.contains_iff_mem.mp h)
        rw [hb i l fv hfv hl, hb' i l fv hfv hl]
        exact congrArg (·.getD l empty) hres
  refine List.ext_getElem (hl.trans hl'.symm) fun i h1 h2 => ?_
  have := key i (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

/-- **`GenBlockOpenS.fields` at the block step's situation** (the old
`blockDeclaredFit_srcVals_zero`): under a large eliminator, at a `Prop`-valued instance, two hole
fits of one constructor at the carrier of fitting parameters and one index tuple have equal
fields (their result indices are the tuple's components). -/
theorem blockFields_run (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (hsorts : ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts) :
    p₁.large = true → ∀ (ψ : Name → Nat), (BlockDataS.ofRun m.M p₁ isorts).toLfp.w ψ = 0 →
    ∀ (ps : List V), FitsS ((BlockDataS.ofRun m.M p₁ isorts).toLfp.params ψ) ps →
    ∀ (t : V) (m' j : Nat) (fs fs' : List V),
      (BlockDataS.ofRun m.M p₁ isorts).toLfp.HFits ψ ps
        ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps) t m' j fs →
      (BlockDataS.ofRun m.M p₁ isorts).toLfp.HFits ψ ps
        ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps) t m' j fs' → fs = fs' := by
  intro hL ψ hw ps hp t c j fs fs' hf hf'
  have hPF := blockPropFields_run m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors
    hPos hsorts hL
  have hc : c < p₁.k := by
    refine Classical.byContradiction fun hc => ?_
    have hj : j < (blkMem p₁ c).ctors.length := hf.1
    have : blkMem p₁ c = default := by
      unfold blkMem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold BlockShape.k at hc; omega)]
      rfl
    rw [this] at hj
    exact absurd hj (Nat.not_lt_zero _)
  refine hPF ψ hw c hc j hf.1 ps ps fs fs' hp hp hf.2.1 hf'.2.1 ?_
  obtain ⟨-, -, hl, he⟩ := hf
  obtain ⟨-, -, hl', he'⟩ := hf'
  refine List.ext_getElem (hl.trans hl'.symm) fun l h1 h2 => ?_
  have := (he l (by omega)).trans (he' l (by omega)).symm
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

end Fields

/-! ## The majors' constructor names -/

section MajNames

variable {env env₁ envC : Env} {p p₁ : BlockShape} {isRec nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)}

/-- **`GenOpenRowsS.majNames` at the block step's situation**: a member class's constructors are
its member's, distinct among the block's (`allCtors` nodup); an outside class's are its
container's stored constructors, recorded by a covered block that owns them at distinct names
(`LfpOwn.ctorNames`). -/
theorem genRun_majNames
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hndC : (p.allCtors.map (·.1.name)).Nodup) (mC : EnvModelS V envC) (hcovC : LfpCover mC [])
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) p₁ nb
      pos block out) :
    GenMajNamesS R.g := by
  obtain ⟨hm, -, -, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  intro cls
  show ((R.Ms.getD cls default).ctors.map (·.1.name)).Nodup
  by_cases hi : cls < R.Ms.length
  case neg =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact List.nodup_nil
  obtain ⟨key, M₀, nfs, hMs, -, ⟨CR⟩⟩ := genRun_class R hi
  rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  show (M₀.ctors.map (·.1.name)).Nodup
  have hmaj := CR.major
  cases hmaj with
  | member I t ms hfn ht hms hpar nfs' =>
    have hsub : List.Sublist ms.ctors p₁.allCtors :=
      List.sublist_flatten_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hms))
    have hnd' : (p₁.allCtors.map (·.1.name)).Nodup := by rw [hallC]; exact hndC
    exact hnd'.sublist (hsub.map _)
  | outside I us nPc nIdx ctors sI hfn ht hnq hctors hdsLen hdsSc hment hinst hsort nfs' =>
    have e : ConLeche.targetCtorsOf (ConLeche.mkFEnv envC) I =
        ConLeche.nestContainer (envCtx envC) I := by
      have hfE : (ConLeche.mkFEnv envC).find? = envC.find? := funext (ConLeche.mkFEnv_find? _)
      simp only [ConLeche.targetCtorsOf, envCtx, hfE]
    rw [e] at hctors
    obtain ⟨cvI, capsI, hfI⟩ : ∃ cv caps, envC.find? I = some (.indInfo cv caps) := by
      rw [nestContainer_eq] at hctors
      revert hctors
      show (match envC.find? I with
        | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook envC.find? I))
        | _ => none) = _ → _
      split
      · next cv caps h => exact fun _ => ⟨cv, caps, h⟩
      · exact fun h => nomatch h
    obtain ⟨D, hD, mm, hmm, hmem⟩ := hcovC.cover I cvI capsI hfI (by simp) hnq
    have hown := hcovC.own D hD
    obtain ⟨nP', L, hL, hlen, hget⟩ := hown.ctors mm hmm
    rw [hmem, hctors] at hL
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hL)
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    have hni : ∀ l (hl : l < ctors.length), ctors[l].1.name = D.ctorName mm l := fun l hl => by
      obtain ⟨iT, h⟩ := hget l hl
      exact ConLeche.Env.find?_name h
    rw [hni i hi, hni j hj] at hij
    exact hown.ctorNames mm hmm i j (hlen ▸ hi) (hlen ▸ hj) hij

end MajNames

end ConLeche.Model
