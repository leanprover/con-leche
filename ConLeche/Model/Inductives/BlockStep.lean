module

public import ConLeche.Model.Inductives.BlockPush
public import ConLeche.Model.Inductives.StoredRecs
public import ConLeche.Model.Fold
import ConLeche.Model.Inductives.BlockRunFacts
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Cached.TargetRecC
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Semantics.Inductives.DeclBlockWF
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The uniform block step on values (task NOTERM, L5 Block install, sub-lane S)

`blockInstall`: the field `IndTier.install` of `Model/Fold.lean` (it replaces the old
`declBlock`/`declBlockAt` of `Model/Inductives/{BlockRunFacts, DeclBlockStep}.lean`), the block's
run (`BlockRun`, `DeclBlockRun`) read stage by stage at a model of the pre-block environment
valued as the base off its names:

* **the recogniser's facts** at the members at their telescopes (levels, reserved names);
* **the constructors' stage** (`blockCtorsStage`, `BlockCtorsStage.lean`): the real model at
  the constructors' environment, the run's datum recorded;
* **the generated recursors' stage** (`genRecStage_run`): the run record, the generator's scoping,
  the block's records (`blockGenRecords`, `BlockRecs.lean`) and the laws across the generated
  recursors (`genLaws_of`) are proved here; the rest of `GenStageInputs` is the Gen lane's open
  rows, the step's one premise `GenOpen`;
* **the stored recursors** (`storedRecs_staged`, `StoredRecs.lean`);
* **the tables** (`EnvModel.pushTables` with the tables' head data and
  `blockTables_towerOk_at`), and the coverage and `Nat` facts across.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  NestFieldKind ProjTable TargetMajor ClassRead NestCtx GenRecRun mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The Gen lane's open rows -/

/-- **The Gen lane's open rows of the generated stage, at a run's class data**: the rows of
`GenStageInputs` (`GenOpenRows`) and the three rows
of the block install's records (`GenBlockRecords`) the block step does not prove: an outside
class's width, a large `Prop` block's fields, the class data's `Prop` fields. -/
structure GenBlockOpen {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal)
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length) : Prop where
  rows : GenOpenRows R mC DB Dc mc cvc hC hCdef
  wOut : ∀ (ψ : Name → Nat) (xs : List V) (c : Nat), c < out.length →
    (genCi R.g R.rd c).member = none → ∀ i : V, i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c →
    (Dc c).w ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) = Level.eval ψ pp.resSort
  fields : pp.large = true → ∀ (ψ : Name → Nat), DB.w ψ = 0 → ∀ (ps : List V),
    FitsS (DB.params ψ) ps → ∀ (t : V) (m j : Nat) (fs fs' : List V),
    DB.HFits ψ ps (DB.carrier ψ ps) t m j fs → DB.HFits ψ ps (DB.carrier ψ ps) t m j fs' →
    fs = fs'
  propFields : pp.large = true → LfpPropFields DB

/-- **The Gen lane's open rows at a uniform block** (`GenBlockOpen`: the rows of
`GenStageInputs` the block step does not prove): at the block's situation at its
constructors' environment — the pre-block model valued as the base off its names and covered, the
formers' and the constructors' checks and the positivity and index-sort stages, the real model at
the constructors' environment (`blockCtors_model`'s facts) — every run record of the generated
stage has class data and rows. -/
@[expose] def GenOpen (V : Type w) [SetTheory V] : Prop :=
  ∀ {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}
    {nb : Bool} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env), OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁) →
    (∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) →
    (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) →
    (∀ c ∈ p.allCtors, c.1.levelParams = p.lps) →
    (∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false) →
    (∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false) →
    p.memberNames.Nodup → (p.allCtors.map (·.1.name)).Nodup →
    ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss →
    ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos →
    ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts →
    ∀ mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
    AgreeOn env m.M mC.M →
    (∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockData.ofRun m.M p₁ isorts).formerLeaf c) →
    (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      mC.M (blkCtor p₁ c j).1.name vals = (BlockData.ofRun m.M p₁ isorts).ctorLeaf c j vals) →
    mC.lfpBlocks = (BlockData.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks →
    OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M → LfpCover mC [] →
    ∀ R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out,
    ∃ (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal)
      (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
        cvc).Ok mC.M out.length)
      (hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
        cvc).Def R.g.pre.length out.length),
      GenBlockOpen R mC (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc hC hCdef

/-! ## The recursors' conses, as lookups -/

omit [SetTheory V] in
theorem find?_consBlockRecsT_of_not_mem' {q : BlockShape} {n : Name} :
    ∀ {m : Nat} {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env},
      (∀ t ∈ out, t.1.name ≠ n) →
      (ConLeche.consBlockRecsT q m out env).find? n = env.find? n
  | _, [], _, _ => rfl
  | m, t :: out, env, h => by
    simp only [ConLeche.consBlockRecsT]
    rw [find?_consBlockRecsT_of_not_mem' (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      ConLeche.Env.find?_cons]
    exact ite_eq_right (h t List.mem_cons_self)

omit [SetTheory V] in
/-- A lookup above the recursors' conses is the one below or a recursor. -/
theorem find?_consBlockRecsT_cases {q : BlockShape} :
    ∀ {m : Nat} {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env} {n : Name}
      {ci : ConstantInfo}, (ConLeche.consBlockRecsT q m out env).find? n = some ci →
      env.find? n = some ci ∨ ∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules
  | _, [], _, _, _, h => Or.inl h
  | m, (cv, M, rhss) :: out, env, n, ci, h => by
    simp only [ConLeche.consBlockRecsT] at h
    rcases find?_consBlockRecsT_cases h with h | h
    · rw [ConLeche.Env.find?_cons] at h
      split at h
      · exact Or.inr ⟨_, _, _, _, _, (Option.some.inj h).symm⟩
      · exact Or.inl h
    · exact Or.inr h

/-! ## The tables' head data -/

section Heads

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

omit [SetTheory V] in
/-- **Every table of the block is a structure-like member's**, at its one constructor. -/
theorem blockTables_at :
    ∀ (l : List MemberShape) (i : Nat) (Q : List ProjTable),
      (∀ c e, l[c]? = some e → i + c < p₁.k ∧ blkMem p₁ (i + c) = e) →
      ConLeche.blockTables p₁ (ConLeche.projMembersFrom p₁ i l) = some Q → ∀ t ∈ Q, ∃ c, c < p₁.k ∧
        0 < (blkMem p₁ c).ctors.length ∧ t.structName = (blkMem p₁ c).declared.name ∧
        t.levelParams = p₁.lps ∧ t.numParams = p₁.nP ∧ t.ctor = (blkCtor p₁ c 0).1.name ∧
        t.numFields = (blkCtor p₁ c 0).2
  | [], _, Q, _, h, t, ht => by
    simp only [ConLeche.projMembersFrom, ConLeche.blockTables, Option.some.injEq] at h
    subst h; exact nomatch ht
  | ms :: rest, i, Q, hl, h, t, ht => by
    obtain ⟨hik, hms⟩ := hl 0 ms rfl
    rw [Nat.add_zero] at hik hms
    have hl' : ∀ c e, rest[c]? = some e → i + 1 + c < p₁.k ∧ blkMem p₁ (i + 1 + c) = e := by
      intro c e hc
      have := hl (c + 1) e (by simpa using hc)
      rwa [show i + (c + 1) = i + 1 + c by omega] at this
    -- a member without projections has no table
    unfold ConLeche.projMembersFrom at h
    split at h
    case isFalse => exact blockTables_at rest (i + 1) Q hl' h t ht
    cases hsc : ms.structCtor? with
    | none =>
      rw [ConLeche.blockTables_cons_none hsc] at h
      exact blockTables_at rest (i + 1) Q hl' h t ht
    | some ctor =>
      obtain ⟨bodies, Qr, -, hQr, rfl⟩ := ConLeche.blockTables_cons_some hsc h
      rcases List.mem_cons.mp ht with rfl | ht
      · have hmem := ConLeche.Cached.structCtor?_mem hsc
        unfold MemberShape.structCtor? at hsc
        split at hsc
        · next c' hc =>
          split at hsc
          · obtain rfl := Option.some.inj hsc
            refine ⟨i, hik, by rw [hms, hc]; simp, by rw [hms], rfl, rfl, ?_, ?_⟩ <;>
              · unfold blkCtor; rw [hms, hc]; rfl
          · exact nomatch hsc
        · exact nomatch hsc
      · exact blockTables_at rest (i + 1) Qr hl' hQr t ht

omit [SetTheory V] in
/-- **The block's tables' head data**, at an environment keeping the constructors' environment's
lookups. -/
theorem blockTables_heads
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    {E : Env} (hext : ∀ n ci, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci →
      E.find? n = some ci)
    {Q : List ProjTable} (hQ : ConLeche.blockTables p₁ p₁.projMembers = some Q) :
    ∀ t ∈ Q, ConLeche.TableHead E t := by
  obtain ⟨hm, -, hlpsEq, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  intro t ht
  obtain ⟨c, hc, hj, hsn, hlp, hnp, hct, hnf⟩ := blockTables_at p₁.members 0 Q (fun c e hce => by
    rw [Nat.zero_add]
    refine ⟨(List.getElem?_eq_some_iff.mp hce).1, ?_⟩
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hce]; rfl) hQ t ht
  have hmemP : blkMem p₁ c ∈ p.members := hm ▸ blkMem_mem hc
  have hname : (blkMem p₁ c).declared.name = (blkMem p₁ c).cvT.name :=
    ((blockMemberAt hInd hAt hc).name).symm
  have hres : ConLeche.reservedBasisNames.contains (blkMem p₁ c).cvT.name = false :=
    hresM _ hmemP
  have hctC : blkCtor p₁ c 0 ∈ p.allCtors := hallC ▸ blkCtor_mem_allCtors hc hj
  refine ⟨by rw [hsn, hname]; exact hres,
    by rw [hsn, hname]; exact reservedBasisNames_str_rec' hres,
    by rw [hct]; exact hresC _ hctC,
    ⟨(blkMem p₁ c).declared, ConLeche.blockCapsAt p₁ c isRec, ?_, ?_⟩,
    ⟨(blkCtor p₁ c 0).1, (blkMem p₁ c).cvT.name, ?_, ?_, ?_⟩⟩
  · rw [hsn, hname, ← memberNames_getD hc]
    exact hext _ _ (blockCtors_ext hCtors _ _ (blockFormers_find hInd hAt hnd hc))
  · rw [hlp, ← (blockMemberAt hInd hAt hc).lps]; exact blockFormer_lps hInd hlps hc
  · rw [hct, hnp, hnf]
    exact hext _ _ (blockCtors_find (hallC ▸ hndC) hc hj)
  · rw [hlp, hlpsEq]; exact hClps _ hctC
  · rw [hnp, hnf]
    obtain ⟨-, ⟨bs, es, hst⟩, -⟩ := ctorRun_at hCtors hc hj
    rw [hst]; rfl

end Heads


/-! ## The laws across the generated recursors -/

section GenLaws

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool} {block : List ConstantInfo}
  {sortsss : List (List (List Level))} {pos : ConLeche.NestState}
  {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **The generated recursors' rules are at stored constructors**: a class's constructors are
its member's (stored by the constructors' stage) or its outside inductive's (stored, the
container reading). -/
theorem genRun_ruleCtors
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hndC : (p.allCtors.map (·.1.name)).Nodup) {nb : Bool}
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    {j : Nat} {g : ConstantVal × TargetMajor × List Expr} (hg : out[j]? = some g) :
    ∀ x ∈ g.2.1.ctors, ∃ nPc nF T,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? x.1.name =
        some (.ctorInfo x.1 nPc nF T) := by
  obtain ⟨hm, -, -, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hjl : j < (ConLeche.tgtRs out).length := by
    simp only [ConLeche.tgtRs, List.length_map]; exact (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨-, cls, cvG, rhss, -, -, -, -, ho, -⟩ := genRun_at R hjl
  rw [hg] at ho
  obtain rfl := Option.some.inj ho
  intro x hx
  have hi : cls < R.Ms.length := by
    rcases Nat.lt_or_ge cls R.Ms.length with hl | hl
    · exact hl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hx
      exact nomatch hx
  obtain ⟨key, M₀, nfs, hMs, -, ⟨CR⟩⟩ := genRun_class R hi
  have hget : R.Ms.getD cls default = { M₀ with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  rw [hget] at hx
  have hmaj := CR.major
  cases hmaj with
  | member I t ms hfn ht hms hpar nfs' =>
    have htk : t < p₁.k := (List.getElem?_eq_some_iff.mp hms).1
    have hbm : blkMem p₁ t = ms := Option.some.inj ((blkMem_getElem? htk).symm.trans hms)
    obtain ⟨i, hil, rfl⟩ := List.getElem_of_mem (show x ∈ ms.ctors from hx)
    subst hbm
    have hbc : blkCtor p₁ t i = (blkMem p₁ t).ctors[i] := by
      unfold blkCtor; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; rfl
    rw [← hbc]
    exact ⟨_, _, _, blockCtors_find (hallC ▸ hndC) htk hil⟩
  | outside I us nPc nIdx ctors sI hfn ht hnq hctors hdsLen hdsSc hment hinst hsort nfs' =>
    have e : ConLeche.targetCtorsOf (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) I
        = ConLeche.nestContainer (envCtx (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) I := by
      have hfE : (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)).find? =
          (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? :=
        funext (ConLeche.mkFEnv_find? _)
      simp only [ConLeche.targetCtorsOf, envCtx, hfE]
    rw [e] at hctors
    obtain ⟨n, nPc', T, hf⟩ := ConLeche.nestContainer_mem hctors x hx
    have hn : (ConstantInfo.ctorInfo x.1 nPc' x.2 T).name = n := by
      have := List.find?_some hf
      simpa using this
    subst hn
    exact ⟨nPc', x.2, T, hf⟩

omit [SetTheory V] in
/-- **The rules of a recursors' cons are at constructors stored below**, from its entries'. -/
theorem recEntries_ruleCtors {q : BlockShape} {envC : Env}
    {L : List (ConstantVal × TargetMajor × List Expr)}
    (h : ∀ (j : Nat) (g : ConstantVal × TargetMajor × List Expr), L[j]? = some g →
      ∀ x ∈ g.2.1.ctors, ∃ nPc nF T,
      envC.find? x.1.name = some (.ctorInfo x.1 nPc nF T)) :
    ∀ c ∈ (recEntries q 0 L).reverse, ∃ cv mI rP isK rules,
      c = ConstantInfo.recInfo cv mI rP isK rules ∧
      ∀ r ∈ rules, ∃ cvj cnP cnF T,
        envC.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T) := by
  intro c hc
  obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
  refine ⟨_, _, _, _, _, rfl, fun r hr => ?_⟩
  rw [ConLeche.generatedRules_eq_map] at hr
  obtain ⟨⟨x, e⟩, hxe, rfl⟩ := List.mem_map.mp hr
  obtain ⟨nPc, nF, T, hf⟩ := h j t (by simpa using hj) x (List.of_mem_zip hxe).1
  refine ⟨x.1, nPc, nF, T, ?_⟩
  unfold ConLeche.tgtRuleAt
  cases t.2.1.member <;> exact hf

/-- **The laws but the fired ι contract across the generated recursors** (`GenStageInputs.laws`):
`envLawsS_recsCons` at the generated entries — fresh, distinct, unreserved, their rules at stored
constructors. -/
theorem genLaws_of
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hndC : (p.allCtors.map (·.1.name)).Nodup) {nb : Bool}
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hndO : (out.map (·.1.name)).Nodup)
    (hres : ∀ g ∈ out, ConLeche.reservedRecName g.1.name = false ∧
      ConLeche.reservedBasisNames.contains g.1.name = false)
    {M' : Name → List Nat → V}
    (hag : AgreeOn (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M M')
    (hrec : RecRules (ConLeche.consBlockRecsT p₁ 0 out
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) M') :
    EnvLaws V (ConLeche.consBlockRecsT p₁ 0 out
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) M' := by
  rw [consBlockRecsT_eq_list] at hrec ⊢
  refine envLawsS_recsCons mC.wf (mC.laws.agree mC.wf hag) ⟨fun c hc => ?_, ?_,
    recEntries_ruleCtors fun j g hg => genRun_ruleCtors hInd hndC R hg, fun c hc => ?_⟩ hrec
  · obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
    exact genRun_names_fresh R _ (List.mem_map_of_mem (List.mem_of_getElem? hj))
  · rw [List.map_reverse, (List.reverse_perm _).nodup_iff, recEntries_names]; exact hndO
  · obtain ⟨j, t, hj, rfl⟩ := recEntries_mem (List.mem_reverse.mp hc)
    exact hres t (List.mem_of_getElem? hj)

end GenLaws

/-! ## The block step -/

/-- **THE UNIFORM BLOCK INSTALL ON VALUES** (`IndTier.install`, see the module docstring), from
the Gen lane's open rows (`hgen`). -/
theorem blockInstall (hgen : GenOpen V) :
    ∀ {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : ConLeche.BlockShape} (m : EnvModel V env),
    OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.readBlock nPd block = .ok p₀ →
    (∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false) →
    ConLeche.Semantics.BlockRun env block p₀ env₂ → ConLeche.EnvWF env₂ →
    (∀ M' : Name → List Nat → V, AgreeOn env m.M M' → StrLaw env₂ M') →
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] ∧ NatFacts env₂ := by
  intro env env₂ block nPd p₀ m hoff hcov hN hdp hres hrun hwf₂ hstr
  have hrun₀ := hrun
  -- the recogniser's facts, at the members at their telescopes
  obtain ⟨ms, hms, hAt, -, hR⟩ := hrun
  obtain ⟨-, -, -, hmembersOk, hClps₀, -, -, -⟩ := ConLeche.readBlock_inv hdp
  have hd := ConLeche.readBlock_declared hdp
  obtain ⟨hM, hCn, hRc⟩ := ConLeche.readBlock_names hdp
  obtain ⟨-, hdc, hnm, -, hct⟩ := ConLeche.reduceMembers_inv hd hms
  have hlps' : ∀ m ∈ ms, m.cvT.levelParams = p₀.lps := by
    intro m hm
    have hm' : m.declared ∈ p₀.members.map (·.declared) := by
      rw [← hdc]; exact List.mem_map_of_mem hm
    obtain ⟨m₀, hm₀, he⟩ := List.mem_map.mp hm'
    rw [(hAt m hm).lps, ← he, hd m₀ hm₀]
    exact hmembersOk m₀ hm₀
  have hlpsEq : ({ p₀ with members := ms } : BlockShape).lps = p₀.lps := by
    show (ms.head?.map (·.cvT.levelParams)).getD [] = _
    cases hh : ms with
    | nil =>
      have hl : p₀.members = [] := by
        have := congrArg List.length hdc
        rw [hh] at this
        simpa using this.symm
      show _ = (p₀.members.head?.map (·.cvT.levelParams)).getD []
      rw [hl]
    | cons m rest =>
      show m.cvT.levelParams = _
      exact hlps' m (by rw [hh]; exact List.mem_cons_self)
  have hallC₀ : ({ p₀ with members := ms } : BlockShape).allCtors = p₀.allCtors := by
    show (ms.map (·.ctors)).flatten = (p₀.members.map (·.ctors)).flatten
    rw [hct]
  generalize hp : ({ p₀ with members := ms } : BlockShape) = p at hR hlpsEq hallC₀
  have hpm : p.members = ms := by rw [← hp]
  have hpnP : p.nP = p₀.nP := by rw [← hp]
  rw [← hpm] at hAt hlps'
  rw [← hpnP] at hAt
  have hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps :=
    fun m hm => (hlps' m hm).trans hlpsEq.symm
  have hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps := fun c hc => by
    rw [hlpsEq]; exact hClps₀ c (hallC₀ ▸ hc)
  have hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false :=
    fun c hc => by obtain ⟨b, hb, hn⟩ := hCn c (hallC₀ ▸ hc); exact hn ▸ hres b hb
  have hresM : ∀ m ∈ p.members, ConLeche.reservedBasisNames.contains m.cvT.name = false := by
    intro m hm
    have hmn : m.cvT.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hnm, ← hpm]; exact List.mem_map_of_mem hm
    obtain ⟨m₀, hm₀, he⟩ := List.mem_map.mp hmn
    obtain ⟨b, hb, hn⟩ := hM m₀ hm₀
    rw [← he, ← hd m₀ hm₀, ← hn]
    exact hres b hb
  have hrecs : p.recs = p₀.recs := by rw [← hp]
  have hresR : ∀ rc ∈ p.recs, ConLeche.reservedBasisNames.contains rc.cvR.name = false :=
    fun rc hrc => by obtain ⟨b, hb, hn⟩ := hRc rc (hrecs ▸ hrc); exact hn ▸ hres b hb
  -- the run's stages
  obtain ⟨hndC, hnd, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st,
    isorts, out, Q, hInd, hCtors, hctx, hcls, hPos, hst, -, hsorts, hRec, -, hS, hQ, -,
    hfin⟩ := hR
  obtain ⟨hm₁, -, -, hnm₁, -, -⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm₁]; exact hnd
  -- the constructors' stage
  obtain ⟨hloc, hcrest, hfieldsZ, mC, hagC, hformC, hctorC, hteC, hLC, hoffC, hcovC⟩ :=
    blockCtorsStage m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors hPos hsorts
  -- the generated recursors' stage
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hSF := m₁.storedFacts (natFacts_formers hN hInd hAt hresM)
  obtain ⟨R⟩ := blockGenRecRun hSF hCtors hctx hcls hst hRec
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  obtain ⟨Dc, mc, cvc, hC, hCdef, H⟩ := hgen m hoff hcov hN hInd hAt hlps hClps hresM hresC hnd hndC
    hCtors hPos hsorts mC hagC hformC hctorC hLC hoffC hcovC R
  -- the stored recursors
  have hRec' : ConLeche.genRecCheck (pureOps .verified)
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁
      (ConLeche.blockNestedBit p₁ kinds) ctx.params st.ctorNfs.toList rd Ms block = .ok out := hRec
  have hrecs₁ : p₁.recs = p.recs := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := ConLeche.checkBlockInds_shape hInd
    rw [hq]; rfl
  have hfr := ConLeche.genRecCheck_out_fresh hRec'
  have hresB : ∀ g ∈ out, ConLeche.reservedBasisNames.contains g.1.name = false := by
    intro g hg'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hg'
    obtain ⟨hlenO, hcvO⟩ := ConLeche.Cached.genRecCheck_outCv hRec'
    have hil : i < p₁.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    rw [hcvO i _ g (List.getElem?_eq_getElem hil) hi]
    exact hresR _ (hrecs₁ ▸ List.getElem_mem hil)
  have hndO : (out.map (·.1.name)).Nodup := by
    obtain ⟨RR⟩ := ConLeche.genRecCheck_run hRec'
    rw [ConLeche.Cached.genRecCheck_out_names hRec']
    exact ConLeche.Cached.targetRecPins_nodup RR.pins
  obtain ⟨mG, hagG, hfindG, hLG⟩ := genRecStage_run R mC hC hCdef
    { toGenOpenRows := H.rows, hoff := hoffC, hg := hg,
      laws := fun _ hrec => genLaws_of hInd hndC R mC hndO
        (fun g hg' => ⟨ConLeche.Cached.genRecCheck_out_unreserved hRec' g hg', hresB g hg'⟩)
        (agreeOn_recConsM (genRun_names_fresh R)) hrec,
      blk := blockGenRecords m hInd hAt hlps hndC mC hagC hcovC hLC R hg H.rows.outLink
        (blockRecsWF mC.wf hctx hcls hRec) H.wOut H.fields H.propFields }
  have hwfS := ConLeche.Semantics.declBlockRun_recsWF mC.wf hctx hcls hRec hS
  have hagGn : AgreeOn (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M mG.normalize.M := by
    intro n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [EnvModel.normalize_M, ← agreeOn_normM _ mG.M n (by rw [hfindG n ci hci]; rfl)]
    exact hagG n hn
  obtain ⟨mS, hagS, -, hLS⟩ := storedRecs_staged mC mG.normalize mG.normalize_offBase hagGn
    (ConLeche.Cached.genRecCheck_outCv hRec').1 hfr hndO
    (ConLeche.Cached.genRecCheck_out_unreserved hRec') hresB
    (ConLeche.Cached.genRecCheck_bareWF mC.wf hRec') hS hwfS
  -- the lookups of the constructors' environment survive the recursors
  have hnot : ∀ n, ((ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n).isSome = true →
      ∀ t ∈ ConLeche.streamRecs p₁.recs out, t.1.name ≠ n := by
    intro n hn t ht he
    obtain ⟨g, hg', hgn, -⟩ := ConLeche.mem_streamRecs ht
    rw [← he, hgn, hfr g hg'] at hn
    exact nomatch hn
  have hextS : ∀ n ci, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci →
      (ConLeche.consBlockRecsT p₁ 0 (ConLeche.streamRecs p₁.recs out)
        (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)).find? n = some ci := fun n ci hf => by
    rw [find?_consBlockRecsT_of_not_mem' (hnot n (by rw [hf]; rfl))]; exact hf
  -- the tables
  have hOff : AgreeOff env₁ p₁.memberNames m.M mC.M :=
    agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds
      (fun n hn => by
        rw [hagC n hn])
  subst hfin
  -- the pre-block names keep their values, stage by stage
  have hagPre : AgreeOn env m.M mS.M := by
    intro n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    have hC : (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some ci := by
      obtain ⟨-, -, -, -, -, he⟩ := blockInds_keeps hInd
      refine blockCtors_ext hCtors n ci ?_
      rw [he]
      refine (ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_).trans hci
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
      have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
      rw [(hAt ms hms).name, hcn, hci] at hfr
      exact nomatch hfr
    rw [← hagS n (by rw [hC]; rfl)]
    exact hagC n hn
  obtain ⟨m', hM', hL'⟩ := mS.pushTables hwf₂
    (blockTables_heads hInd hAt hlps hClps hresM hresC hnd hndC hCtors hextS hQ)
    (fun φ => blockTables_towerOk_at m hoff hInd hAt hlps hClps hnd hndC hCtors isorts hloc
      hcrest hfieldsZ mC hagC hformC hctorC hteC hLC hOff hextS hagS hQ φ (mS.laws.tower_ok φ))
    (hstr mS.M hagPre)
  refine ⟨m', fun n hn => ?_, ?_, natFacts_block hN hdp hres hrun₀⟩
  · rw [hM']
    exact hagPre n hn
  · -- coverage: the recursors store no inductive, the tables none
    have hcovS : LfpCover mS [] := by
      refine hcovC.ext hLS hextS ?_ (fun _ h => nomatch h) ?_
      · intro n cv caps hf _ _
        rcases find?_consBlockRecsT_cases hf with h | ⟨_, _, _, _, _, h⟩
        · exact ⟨h, List.not_mem_nil⟩
        · exact nomatch h
      · intro C hC _ _
        refine nestContainer_congr
          (by rw [hextS C _ (Option.get_mem hC)]; exact Option.some_get hC) fun n => ?_
        simp only [ctorLook]
        cases hn : (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n with
        | some ci => rw [hextS n ci hn]
        | none =>
          cases hn' : (ConLeche.consBlockRecsT p₁ 0 (ConLeche.streamRecs p₁.recs out)
              (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)).find? n with
          | none => rfl
          | some ci =>
            rcases find?_consBlockRecsT_cases hn' with h | ⟨_, _, _, _, _, rfl⟩
            · rw [hn] at h; exact nomatch h
            · rfl
    exact hcovS.ext hL' (fun _ _ h => h) (fun _ _ _ h hn _ => ⟨h, hn⟩) (fun _ h => Or.inl h)
      (fun _ _ _ _ => rfl)

end ConLeche.Model
