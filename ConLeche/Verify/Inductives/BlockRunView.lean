module

public import ConLeche.Verify.Inductives.BlockIx
public import ConLeche.Verify.Inductives.CtorEntry
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.EnvExt.Reads
public import ConLeche.Verify.NatFacts
public import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.EnvExt
import ConLeche.Verify.BridgeWfImp
import ConLeche.Verify.Level
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.EnvBound
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.Extend.Inversions
public import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# An accepted block's run, taken apart (task #646; from `Model/Inductives` and `Unique/View`)

`RunView` is `Semantics.BlockRun` destructured into its stages at named pieces, with the facts
the recogniser gives on the way (level parameters, names distinct and unreserved); the members at
their telescopes are `p`, the formers' stage returns `p₁` (the same members, parameters and level
parameters).  `blockRun_view` builds it.  Around it, the run's syntactic facts, member by member
and constructor by constructor (`blockFormer_run`, `blockFormer_facts`, `ctorRun_at`), the
constructors' environment as an extension of the formers' (`envExt_blockCtors`,
`blockClassEnvAgree`), and the generated-recursor stage's record (`blockGenRecRun`, a
`GenRecRun`) with its generator's scoping (`blockGenScoped`).

Syntax and kernel functions only: the acceptance theorem (`Verify/Inductives/BlockAccept`), the
block install (`Model/Inductives/BlockStep`) and the uniqueness proof read them.
-/

namespace ConLeche

/-! ## The formers' run, member by member -/

section Run

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

/-- **Member `c`'s former, as checked**: the constant check at the pre-block environment, and its
telescope stripped at its own result sort, whose value is the block's (official's
`Level.isEquiv` agreement). -/
theorem blockFormer_run
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    {c : Nat} (hc : c < p₁.k) :
    ∃ s : Level,
      ConLeche.checkConstantVal (pureOps .verified) env (blkMem p₁ c).cvT = .ok () ∧
      (∃ bs, (blkMem p₁ c).cvT.type.stripPis (p₁.nP + (blkMem p₁ c).nIdx) = some (bs, .sort s)) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p₁.resSort.eval ψ := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, hq, -, h0, hcvs, hag⟩ :=
    ConLeche.checkBlockInds_shape hInd
  have hteles := ConLeche.checkBlockInds_teles hm h0 hcvs
  obtain ⟨-, hall⟩ := ConLeche.checkBlockTeles_inv hcvs
  subst hq
  have hone : ∀ {ms : MemberShape} {cv : ConstantVal} {s : Level},
      ConLeche.checkBlockTele (pureOps .verified) env p.nP ms = .ok (cv, s) →
      ConLeche.checkConstantVal (pureOps .verified) env cv = .ok () ∧
        ∃ bs, cv.type.stripPis (p.nP + ms.nIdx) = some (bs, .sort s) := by
    intro ms cv s h
    obtain ⟨cvT, -, -, rfl, hccv, bs, hst⟩ := ConLeche.checkBlockTele_shape h
    exact ⟨hccv, bs, hst⟩
  have hfor : p.formers = ms0.cvT :: rest.map (·.cvT) := by
    show p.members.map (·.cvT) = _
    rw [hm]; rfl
  rw [hfor] at hteles
  obtain ⟨rfl, htl⟩ := List.cons.inj hteles
  have hbm : blkMem (p.withSort s0) c = (ms0 :: rest).getD c default := by
    show p.members.getD c default = _; rw [hm]
  rcases c with _ | j
  · rw [hbm]
    obtain ⟨hccv, hst⟩ := hone h0
    exact ⟨s0, hccv, hst, fun _ => rfl⟩
  · have hj : j < rest.length := by
      have : j + 1 < p.members.length := hc
      rw [hm] at this; simpa using this
    obtain ⟨q, hq, hrun⟩ := hall j rest[j] (List.getElem?_eq_getElem hj)
    have hq1 : q.1 = rest[j].cvT := by
      have := congrArg (·[j]?) htl
      simp only [List.getElem?_map, hq, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq] at this
      exact this
    have hbj : blkMem (p.withSort s0) (j + 1) = rest[j] := by
      rw [hbm]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hbj]
    obtain ⟨cv, s⟩ := q
    simp only at hq1
    subst hq1
    obtain ⟨hccv, hst⟩ := hone hrun
    obtain ⟨hiso, -⟩ := ConLeche.checkBlockAgree_inv hag (rest[j].cvT, s) (List.mem_of_getElem? hq)
    exact ⟨s, hccv, hst, ConLeche.Level.isEquiv_sound (beq_iff_eq.mp hiso)⟩

/-- **Official's parameter agreement, positionally** (`checkBlockAgree`): member `j + 1`'s
parameter domains, opened, are definitionally member 0's. -/
theorem blockFormer_agree
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    {j : Nat} (hj : j + 1 < p₁.k) :
    ∃ tfvs0 trest0 tfvs trest,
      ConLeche.openPisAtFvars p₁.nP (blkMem p₁ 0).cvT.type 0 = some (tfvs0, trest0) ∧
      ConLeche.openPisAtFvars p₁.nP (blkMem p₁ (j + 1)).cvT.type 0 = some (tfvs, trest) ∧
      ∀ i, i < p₁.nP → ∃ a b, tfvs[i]? = some a ∧ tfvs0[i]? = some b ∧
        ConLeche.isDefEqCore .verified false env i a.fvarTypeD b.fvarTypeD = .ok true := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, hq, -, h0, hcvs, hag⟩ :=
    ConLeche.checkBlockInds_shape hInd
  have hteles := ConLeche.checkBlockInds_teles hm h0 hcvs
  obtain ⟨-, hall⟩ := ConLeche.checkBlockTeles_inv hcvs
  subst hq
  have hfor : p.formers = ms0.cvT :: rest.map (·.cvT) := by
    show p.members.map (·.cvT) = _
    rw [hm]; rfl
  rw [hfor] at hteles
  obtain ⟨rfl, htl⟩ := List.cons.inj hteles
  have hbm : ∀ c, blkMem (p.withSort s0) c = (ms0 :: rest).getD c default := by
    intro c; show p.members.getD c default = _; rw [hm]
  have hj' : j < rest.length := by
    have : j + 1 < p.members.length := hj
    rw [hm] at this; simpa using this
  obtain ⟨q, hq, -⟩ := hall j rest[j] (List.getElem?_eq_getElem hj')
  have hq1 : q.1 = rest[j].cvT := by
    have := congrArg (·[j]?) htl
    simp only [List.getElem?_map, hq, List.getElem?_eq_getElem hj', Option.map_some,
      Option.some.injEq] at this
    exact this
  obtain ⟨-, tfvs0, trest0, tfvs, trest, hop0, hopq, -, hdoms⟩ :=
    ConLeche.checkBlockAgree_inv hag q (List.mem_of_getElem? hq)
  have hb0 : blkMem (p.withSort s0) 0 = ms0 := by rw [hbm]; rfl
  have hbj : blkMem (p.withSort s0) (j + 1) = rest[j] := by
    rw [hbm]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  refine ⟨tfvs0, trest0, tfvs, trest, by rw [hb0]; exact hop0, by rw [hbj, ← hq1]; exact hopq,
    fun i hi => ?_⟩
  obtain ⟨a, b, ha, hb, hdeq⟩ := ConLeche.checkBlockDomsAt_inv hdoms i hi
  rw [List.getElem?_map] at hb
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨a, b', ha, hb', by rw [Nat.zero_add] at hdeq; exact hdeq⟩

/-- The checked shape keeps the members, the parameter count and the level parameters. -/
theorem blockInds_keeps
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁)) :
    p₁.members = p.members ∧ p₁.nP = p.nP ∧ p₁.lps = p.lps ∧ p₁.memberNames = p.memberNames ∧
      p₁.k = p.k ∧ env₁ = ConLeche.consBlockInds p₁ isRec (p.members.map (·.declared)) 0 env := by
  obtain ⟨-, -, -, s0, -, -, hq, he, -, -, -⟩ := ConLeche.checkBlockInds_shape hInd
  subst hq
  exact ⟨rfl, rfl, rfl, rfl, rfl, he⟩

/-- Member `c` is checked against its declaration (`MemberAt`, at the shape the check completed). -/
theorem blockMemberAt
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) {c : Nat} (hc : c < p₁.k) :
    ConLeche.MemberAt env p₁.nP (blkMem p₁ c) := by
  obtain ⟨hm, hn, -⟩ := blockInds_keeps hInd
  rw [hn]; exact hAt _ (hm ▸ blkMem_mem hc)

/-- The block's level parameters are every member's. -/
theorem blockFormer_lps
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) {c : Nat} (hc : c < p₁.k) :
    (blkMem p₁ c).cvT.levelParams = p₁.lps := by
  obtain ⟨hm, -, hl, -⟩ := blockInds_keeps hInd
  rw [hl]; exact hlps _ (hm ▸ blkMem_mem hc)

/-- **The former types read only the block's level parameters** (`ofStored_lvLocal`'s `hT`). -/
theorem blockFormers_hT
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) :
    ∀ c, (blkMem p₁ c).cvT.type.allLevelParamsDefined p₁.lps = true := by
  intro c
  by_cases hc : c < p₁.k
  · obtain ⟨-, hccv, -⟩ := blockFormer_run hInd hc
    obtain ⟨-, hlpd, -⟩ := ConLeche.checkConstantVal_typeWF hccv
    rw [blockFormer_lps hInd hlps hc] at hlpd; exact hlpd
  · have : blkMem p₁ c = default := by
      unfold blkMem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        show p₁.members.length ≤ c; exact Nat.le_of_not_lt hc)]; rfl
    rw [this]; rfl

/-- **Member `c`'s former type, syntactically**: resolving at the pre-block environment, closed,
reading only the block's level parameters, and stripping at its parameters and indices to a sort
of the block sort's value; its declared type likewise resolving and closed. -/
theorem blockFormer_facts
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) {c : Nat} (hc : c < p₁.k) :
    (blkMem p₁ c).cvT.type.constsResolve env = true ∧
      (blkMem p₁ c).cvT.type.hasFvar = false ∧
      (blkMem p₁ c).cvT.type.looseBVarsBounded 0 = true ∧
      (blkMem p₁ c).cvT.type.allLevelParamsDefined p₁.lps = true ∧
      (∃ (s : Level) (bs : List Expr),
        (blkMem p₁ c).cvT.type.stripPis (p₁.nP + (blkMem p₁ c).nIdx) = some (bs, .sort s) ∧
        ∀ ψ : Name → Nat, s.eval ψ = p₁.resSort.eval ψ) ∧
      (blkMem p₁ c).declared.type.constsResolve env = true ∧
      (blkMem p₁ c).declared.type.hasFvar = false ∧
      (blkMem p₁ c).declared.type.looseBVarsBounded 0 = true := by
  obtain ⟨s, hccv, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd hc
  obtain ⟨g1, -, g3, g4⟩ := ConLeche.checkConstantVal_typeWF hccv
  have hdecl : ∀ ms ∈ p.members, ConLeche.MemberDeclaredWF env ms :=
    fun ms hms => (hAt ms hms).declaredWF
  have hj : (p.members.map (·.declared))[c]? = some (blkMem p₁ c).declared := by
    rw [List.getElem?_map, ← (blockInds_keeps hInd).1, blkMem_getElem? hc]; rfl
  obtain ⟨d1, -, d3, d4, -⟩ :=
    (ConLeche.checkBlockInds_declaredFacts hdecl hInd).1 _ (List.mem_of_getElem? hj)
  exact ⟨g3, g1, g4, blockFormers_hT hInd hlps c, ⟨s, bs, hst, hs⟩, d3, d1, d4⟩

/-- **Constructor `j` of member `c`, as checked** (`BlockCtorsRun`): its constant check at the
formers' environment, its result shape, and its concrete opening (parameters at `0 ..< nP`,
fields at `nP ..< nP + nF`) ending in member `c` at the parameter variables and its result
indices; its parameter domains definitionally member `c`'s. -/
theorem ctorRun_at {env₁ : Env} {p : BlockShape} {sortsss : List (List (List Level))}
    (hctors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) :
    ConLeche.checkConstantVal (pureOps .verified) env₁ (blkCtor p c j).1 = .ok () ∧
    (∃ bs es, (blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)
      = some (bs, Expr.mkAppN (.const (p.memberNames.getD c .anonymous) (p.lps.map .param))
          (ConLeche.structPsAt (blkCtor p c j).2 p.nP ++ es))) ∧
    ∃ (fvsP : List Expr) (crest₀ : Expr) (tfvs : List Expr) (trest : Expr) (xFvs idxArgs : List Expr),
      openPisAtFvars p.nP (blkCtor p c j).1.type 0 = some (fvsP, crest₀) ∧
      openPisAtFvars p.nP (blkMem p c).cvT.type 0 = some (tfvs, trest) ∧
      (∀ i, i < p.nP → ∃ a b, fvsP[i]? = some a ∧ tfvs[i]? = some b ∧
        ConLeche.isDefEqCore .verified false env₁ i a.fvarTypeD b.fvarTypeD = .ok true) ∧
      openPisAtFvars (blkCtor p c j).2 crest₀ p.nP = some (xFvs, Expr.mkAppN
        (.const (p.memberNames.getD c .anonymous) (p.lps.map .param)) (fvsP ++ idxArgs)) ∧
      idxArgs.length = (blkMem p c).nIdx := by
  obtain ⟨-, hall⟩ := hctors
  obtain ⟨sortss, -, hS⟩ := hall c (blkMem p c) (blkMem_getElem? hc)
  obtain ⟨-, -, hS⟩ := hS
  obtain ⟨-, sorts, -, ⟨⟨-, hcc⟩, ⟨bs, es, hst, -⟩, fvsP, crest₀, tfvs, trest, xFvs, idxArgs,
    hop, hopT, hdoms, hopF, hlen, -⟩⟩ := hS j _ _ (blkCtor_getElem? hj) (blkCtor_getElem? hj)
  have hT : (blkMem p c).cvT.name = p.memberNames.getD c .anonymous := (memberNames_getD hc).symm
  rw [hT] at hst hopF
  refine ⟨hcc, ⟨bs, es, hst⟩, fvsP, crest₀, tfvs, trest, xFvs, idxArgs, hop, hopT, fun i hi => ?_,
    hopF, hlen⟩
  obtain ⟨a, b, ha, hb, hd⟩ := ConLeche.checkStructDomsAt_inv hdoms i hi
  rw [List.getElem?_map] at hb
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨a, b', ha, hb', by rw [Nat.zero_add] at hd; exact hd⟩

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

end Run

/-! ## The constructors' environment, and the generated recursors' stage -/

section Stage

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool} {block : List ConstantInfo}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos st : NestState} {ctx : NestCtx} {holes : List Expr}
  {rd : ClassRead} {Ms : List TargetMajor} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **An outside inductive reads alike at the formers' and the constructors' environments**: no
new constructor concludes in it (each concludes in its member) and none is named as it. -/
theorem nestContainer_blockCtors
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    {I : Name} (hI : I ∉ p₁.memberNames) (hIs : (env₁.find? I).isSome = true) :
    ConLeche.nestContainer (envCtx (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) I
      = ConLeche.nestContainer (envCtx env₁) I := by
  have hext := blockCtors_ext hCtors
  have hlook : ∀ n, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n
      = (((ctorIx p₁).map (ctorCI p₁)).reverse.find? (·.name == n)).or (env₁.find? n) := by
    intro n
    rw [consBlockCtors_eq_list]
    show List.find? _ (_ ++ _) = _
    rw [List.find?_append]; rfl
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hIs
  refine nestContainer_congr (by rw [hext _ _ hci, hci]) fun n => ?_
  simp only [ctorLook]
  rw [hlook]
  cases hn : ((ctorIx p₁).map (ctorCI p₁)).reverse.find? (·.name == n) with
  | none => rfl
  | some x =>
    obtain ⟨⟨c, j⟩, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hn))
    obtain ⟨hc, hj⟩ := mem_ctorIx.mp hx
    have hname : (blkCtor p₁ c j).1.name = n := by
      have := List.find?_some hn
      simp only [beq_iff_eq] at this
      exact this
    have hfr : env₁.find? n = none := by
      rw [← hname]
      exact ConLeche.checkBlockCtors_fresh hCtors _
        (List.mem_map_of_mem (blkMem_mem hc)) _ (blkCtor_mem hj)
    rw [hfr]
    simp only [Option.some_or, Option.bind_some, Option.bind_none]
    obtain ⟨-, ⟨bs, es, hst⟩, -⟩ := ctorRun_at hCtors hc hj
    cases hent : ctorEntry I (ctorCI p₁ (c, j)) with
    | none => rfl
    | some _ =>
      have := ctorEntry_head (c₀ := ctorCI p₁ (c, j)) rfl hst (ConLeche.Expr.getAppFn_mkAppN _ _)
        (by rw [hent]; rfl)
      refine absurd ?_ hI
      rw [this]
      exact ConLeche.getD_mem (by rw [BlockShape.memberNames, List.length_map]; exact hc)

/-- **`Nat`'s block is stored at once at the formers' environment** (the formers take no
reserved name). -/
theorem natFacts_formers (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false) :
    NatFacts env₁ := by
  obtain ⟨-, -, -, -, -, he⟩ := blockInds_keeps hInd
  have hc' : env₁.consts = (((p.members.map (·.declared)).zipIdx 0).map fun x =>
      ConstantInfo.indInfo x.1 (ConLeche.blockCapsAt p₁ x.2 isRec)).reverse ++ env.consts := by
    rw [he, ConLeche.consBlockInds_consts']
  refine hN.append hc' fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
  obtain ⟨ms, hms, hx1⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hx)
  show x.1.name ≠ _ ∧ x.1.name ≠ _ ∧ x.1.name ≠ _
  rw [← hx1, ← (hAt ms hms).name]
  exact nat_names_of_unreserved (hresM ms hms)

/-- **The formers' environment keeps the pre-block environment's stored facts**: the formers
are fresh inductives (no recursor, no table) whose names are no certified operation's
(`checkConstantVal_opName_false`) and none of `Nat`'s block's. -/
theorem storedFacts_formers (hS : Verify.StoredFacts env)
    (hInd : checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, MemberAt env p.nP ms)
    (hresM : ∀ ms ∈ p.members, reservedBasisNames.contains ms.cvT.name = false) :
    Verify.StoredFacts env₁ := by
  obtain ⟨hm, -, -, -, -, he⟩ := blockInds_keeps hInd
  let new := ((p.members.map (·.declared)).zipIdx 0).map fun x =>
    ConstantInfo.indInfo x.1 (blockCapsAt p₁ x.2 isRec)
  have hc : env₁ = ⟨new.reverse ++ env.consts, env.tables⟩ := by
    rw [he, consBlockInds_consts']
  -- every new constant is a member's former, at the member's name
  have hnewM : ∀ c ∈ new, (∃ cv caps, c = .indInfo cv caps) ∧
      ∃ ms ∈ p.members, c.name = ms.cvT.name := by
    intro c hcm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcm
    obtain ⟨ms, hms, hx1⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hx)
    exact ⟨⟨_, _, rfl⟩, ms, hms, by show x.1.name = _; rw [← hx1, (hAt ms hms).name]⟩
  have hfr : ∀ c ∈ new, env.find? c.name = none := by
    intro c hcm
    obtain ⟨-, ms, hms, hn⟩ := hnewM c hcm
    rw [hn]
    exact Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
  have hfind : ∀ n, env₁.find? n = (new.reverse.find? (·.name == n)).or (env.find? n) := by
    intro n
    rw [hc]
    show List.find? _ (_ ++ _) = _
    rw [List.find?_append]; rfl
  have hext : ∀ n ci, env.find? n = some ci → env₁.find? n = some ci := by
    intro n ci h
    rw [hfind, List.find?_eq_none.mpr fun c hcm he => ?_]
    · exact h
    · have := hfr c (List.mem_reverse.mp hcm)
      rw [beq_iff_eq.mp he, h] at this; exact nomatch this
  have hcases : ∀ n ci, env₁.find? n = some ci →
      (∃ cv caps, ci = .indInfo cv caps) ∨ env.find? n = some ci := by
    intro n ci h
    rw [hfind] at h
    cases h' : new.reverse.find? (·.name == n) with
    | some c =>
      rw [h'] at h
      obtain rfl := Option.some.inj h
      exact .inl (hnewM c (List.mem_reverse.mp (List.mem_of_find?_eq_some h'))).1
    | none => rw [h'] at h; exact .inr h
  have hop : ∀ n ∈ natOpNames, env₁.find? n = env.find? n := by
    intro n hn
    rw [hfind, List.find?_eq_none.mpr fun c hcm he => ?_]
    · rfl
    · obtain ⟨-, ms, hms, hcn⟩ := hnewM c (List.mem_reverse.mp hcm)
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (hm ▸ hms : ms ∈ p₁.members)
      have hb : blkMem p₁ t = p₁.members[t] :=
        Option.some.inj ((blkMem_getElem? ht).symm.trans (List.getElem?_eq_getElem ht))
      obtain ⟨-, hccv, -⟩ := blockFormer_run hInd ht
      have := (not_mem_natOpNames_of (checkConstantVal_opName_false hccv)).1
      rw [hb, ← hcn, beq_iff_eq.mp he] at this
      exact this hn
  refine
    { wf := (direct_block_inds_wf hS.wf (fun ms hms => (hAt ms hms).declaredWF) hInd).1
      natTrio := (natFacts_formers ⟨hS.natTrio⟩ hInd hAt hresM).trio
      recCtors := fun n cv mI rP isK rules hf r hr => ?_
      tableCtors := fun T tbl hT => ?_
      boolCtors := fun h => ?_ }
  · rcases hcases _ _ hf with ⟨_, _, h⟩ | h
    · exact nomatch h
    · obtain ⟨cvj, cnP, cnF, T, hj⟩ := hS.recCtors n cv mI rP isK rules h r hr
      exact ⟨cvj, cnP, cnF, T, hext _ _ hj⟩
  · have ht : env₁.tables = env.tables := by rw [hc]
    unfold Env.findTable? at hT
    split at hT
    · rw [ht] at hT
      have hmem := List.mem_of_find?_eq_some hT
      have hname : tbl.structName = T := by simpa using List.find?_some hT
      have hTs : (env.find? T).isSome = true := hname ▸ (hS.wf.tables tbl hmem).1
      have hT' : env.findTable? T = some tbl := by
        unfold Env.findTable?; rw [ite_eq_left hTs]; exact hT
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hS.tableCtors T tbl hT')
      rw [hext _ _ hci]; rfl
    · exact nomatch hT
  · have hb := hS.boolCtors (by
      rwa [hop _ (by simp [natOpNames]), hop _ (by simp [natOpNames])] at h)
    obtain ⟨⟨ciT, hT⟩, ⟨ciF, hF⟩⟩ :=
      And.intro (Option.isSome_iff_exists.mp hb.1) (Option.isSome_iff_exists.mp hb.2)
    rw [hext _ _ hT, hext _ _ hF]
    exact ⟨rfl, rfl⟩

/-- **The constructors' environment extends the formers'** (`EnvExt`: lookups kept, no table
added). -/
theorem envExt_blockCtors (hS : ConLeche.Verify.StoredFacts env₁)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss) :
    ConLeche.Verify.EnvExt env₁ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) where
  find := blockCtors_ext hCtors
  table T hT := by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hT
    unfold Env.findTable?
    rw [blockCtors_ext hCtors _ _ hci, hci, consBlockCtors_tables]
  facts := hS

/-- **The classes' check moves from the formers' to the constructors' environment**
(`ClassEnvAgree`): an outside inductive's lookup, constructors and family telescope read alike. -/
theorem blockClassEnvAgree (hS : ConLeche.Verify.StoredFacts env₁)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss) :
    ConLeche.ClassEnvAgree (pureOps .verified) p₁ (mkFEnv env₁)
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) := by
  intro I cv caps hI hf
  rw [ConLeche.mkFEnv_find?] at hf
  have hx := envExt_blockCtors hS hCtors
  have hfC := hx.find _ _ hf
  refine ⟨by rw [ConLeche.mkFEnv_find?, ConLeche.mkFEnv_find?, hfC, hf], ?_, ?_⟩
  · have e : ∀ E : Env, ConLeche.targetCtorsOf (mkFEnv E) I = ConLeche.nestContainer (envCtx E) I :=
      fun E => by
        have hfE : (mkFEnv E).find? = E.find? := funext (ConLeche.mkFEnv_find? E)
        simp only [ConLeche.targetCtorsOf, envCtx, hfE]
    rw [e, e]
    exact nestContainer_blockCtors hCtors hI (by rw [hf]; rfl)
  · rw [ConLeche.mkFEnv_env, ConLeche.mkFEnv_env]
    unfold ConLeche.familyTelescope ConLeche.reducedFormer
    have hr : cv.type.constsResolve env₁ = true :=
      (hS.wf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
    rw [ConLeche.Verify.whnfTelescope_ext hx _ 0 hr]

/-- **The stage's run record** (`genRecRun_of` at the block's run). -/
theorem blockGenRecRun (hS : ConLeche.Verify.StoredFacts env₁)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hctx : ConLeche.blockNestCtx (m := ConLeche.CheckM) p₁ env₁.find? = .ok (ctx, holes))
    (hcls : ConLeche.checkBlockClasses (pureOps .verified) (mkFEnv env₁) p₁ ctx.params
      = .ok (rd, Ms))
    (hst : ConLeche.nestSeeds (pureOps .verified) env₁ ctx
      (ConLeche.classSeeds ctx holes Ms) pos = .ok st)
    (hRec : ConLeche.checkBlockRec (m := ConLeche.CheckM) (pureOps .verified)
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁ (ConLeche.blockNestedBit p₁ kinds)
      ctx.params st.ctorNfs.toList rd Ms block = .ok out) :
    Nonempty (GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁
      (ConLeche.blockNestedBit p₁ kinds) pos block out) :=
  ConLeche.genRecRun_of (blockClassEnvAgree hS hCtors)
    (by rw [show (mkFEnv env₁).find? = env₁.find? from funext (ConLeche.mkFEnv_find? env₁)]
        exact hctx) hcls hst hRec

/-- **The generator's inputs are scoped** (`genScoped_of_run` at the run's closed formers and
constructors). -/
theorem blockGenScoped (hwf₁ : ConLeche.EnvWF env₁)
    (hwfC : ConLeche.EnvWF (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    {nb : Bool}
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out) :
    ConLeche.ClassGenScoped R.g := by
  have hmem : ∀ ms ∈ p₁.members, ∃ c, c < p₁.k ∧ blkMem p₁ c = ms := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact ⟨c, hc, Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))⟩
  have hMc : ∀ ms ∈ p₁.members, ms.cvT.type.hasFvar = false := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.1
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc).2.1
      (blockFormer_facts hInd hAt hlps hc).2.2.1 0
  have hct : ∀ ctorList ∈ p₁.memberCtors, ∀ c ∈ ctorList, ConLeche.ScB 0 c.1.type :=
    fun ctorList hL ct hct => by
      obtain ⟨c, j, hc, hj, rfl⟩ := memberCtors_blkCtor hL hct
      have h := ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1
      exact ConLeche.ScB.of_closed h.1 h.2.2.2 0
  exact ConLeche.genScoped_of_run R hwf₁ hwfC hMc hT
    (by simp [BlockShape.memberNames, BlockShape.formers]) hct
    (ConLeche.checkBlockPositivity_nfScoped hwf₁ hMc hT hct hPos)

/-- **A member class, read off its major's run**: the block's member at its levels and canonical
parameters, its former type the member's. -/
theorem genRun_memberMajor {env₁ envC : Env} {p₁ : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ClassGenScoped R.g) :
    ∀ (cls t : Nat), (R.stage.Ms.getD cls default).member = some t →
    ∃ ms, p₁.members[t]? = some ms ∧ R.stage.Ms.getD cls default =
    ({ ind := p₁.memberNames.getD t Name.anonymous, lvls := p₁.lps.map Level.param,
       ds := R.ctx.params, nPc := p₁.nP, nIdx := ms.nIdx, ctors := ms.ctors,
       member := some t, nfs := (R.stage.Ms.getD cls default).nfs, pfvs := R.ctx.params } : TargetMajor) ∧
    R.stage.formerTysC.getD cls default = ms.cvT.type := by
  intro cls t hm
  have hi : cls < R.stage.Ms.length := by
    rcases Nat.lt_or_ge cls R.stage.Ms.length with hl | hl
    · exact hl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hm
      exact nomatch hm
  obtain ⟨key, M₀, nfs, hMs, -, ⟨CR⟩⟩ := genRun_class R hi
  have hget : R.stage.Ms.getD cls default = { M₀ with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  have hpl : R.ctx.params.length = p₁.nP := hg.params_len
  obtain ⟨hlF, hallF⟩ := except_mapM_getElem? R.stage.hformer
  obtain ⟨b, hb, hrun⟩ := hallF cls _ (List.getElem?_eq_getElem hi)
  rw [hget] at hm ⊢
  have hmaj := CR.major
  cases hmaj with
  | member I t' ms hfn ht hms hpar nfs' =>
    obtain rfl : t' = t := by simpa using hm
    have hI : p₁.memberNames.getD t' .anonymous = I := by
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp ht
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simpa using hp
    have hgetM : R.stage.Ms[cls] = R.stage.Ms.getD cls default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    refine ⟨ms, hms, ?_, ?_⟩
    · rw [hI, List.take_of_length_le (Nat.le_of_eq hpl)]
    · rw [List.getD_eq_getElem?_getD, hb, Option.getD_some]
      rw [hgetM, hget] at hrun
      unfold classFormerTy at hrun
      simp only [pure, Except.pure, Except.ok.injEq] at hrun
      rw [← hrun]
      have ht' : t' < p₁.members.length := (List.getElem?_eq_some_iff.mp hms).1
      show ((p₁.members.map (fun ms : MemberShape => ms.cvT)).getD t' default).type = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hms]; rfl
  | outside => exact nomatch hm


end Stage

/-! ## The run, taken apart -/

/-- **An accepted block's run, taken apart** (see the module docstring): every stage of
`DeclBlockRun` at named pieces, at the members at their telescopes `p`. -/
structure RunView (env : Env) (block : List ConstantInfo) (p₀ : BlockShape) (env₂ : Env) where
  p : BlockShape
  isRec : Bool
  env₁ : Env
  p₁ : BlockShape
  sortsss : List (List (List Level))
  ctx : NestCtx
  holes : List Expr
  rd : ClassRead
  Ms : List TargetMajor
  kinds : List (List (List NestFieldKind))
  nfs : List (List Expr)
  pos : NestState
  st : NestState
  isorts : List (List Level)
  out : List (ConstantVal × TargetMajor × List Expr)
  Q : List ProjTable
  hpnP : p.nP = p₀.nP
  hpdecl : p.members.map (·.declared) = p₀.members.map (·.declared)
  hpall : p.allCtors = p₀.allCtors
  hprecs : p.recs = p₀.recs
  hAt : ∀ ms ∈ p.members, MemberAt env p.nP ms
  hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps
  hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps
  hresM : ∀ ms ∈ p.members, reservedBasisNames.contains ms.cvT.name = false
  hresC : ∀ c ∈ p.allCtors, reservedBasisNames.contains c.1.name = false
  hresR : ∀ rc ∈ p₁.recs, reservedBasisNames.contains rc.cvR.name = false
  hnd : p.memberNames.Nodup
  hndC : (p.allCtors.map (·.1.name)).Nodup
  hInd : checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁)
  hCtors : BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss
  hctx : blockNestCtx (m := CheckM) p₁ env₁.find? = .ok (ctx, holes)
  hcls : checkBlockClasses (pureOps .verified) (mkFEnv env₁) p₁ ctx.params = .ok (rd, Ms)
  hPos : PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos
  hst : nestSeeds (pureOps .verified) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st
  hsorts : BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts
  hrecs₁ : p₁.recs = p.recs
  hRec : genRecCheck (pureOps .verified) (mkFEnv (consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁
    (blockNestedBit p₁ kinds) ctx.params st.ctorNfs.toList rd Ms block = .ok out
  hK : streamKCheck (m := CheckM) p₁ p₁.recs out = .ok ()
  hS : streamRecsCheck (m := CheckM) (pureOps .verified)
    (mkFEnv (consBlockRecsBare p₁ 0 (out.map fun t => (t.1, t.2.1.nIdx))
      (consBlockCtors p₁.nP p₁.ctorGroups env₁))) p₁.recs (p₁.ruleOut out) = .ok ()
  hQ : blockTables p₁ p₁.projMembers = some Q
  hQchk : checkBlockTables (m := CheckM) (consBlockCtors p₁.nP p₁.ctorGroups env₁) Q = .ok ()
  hfin : env₂ = (consBlockRecsT p₁ 0 (streamRecs p₁.recs out)
    (consBlockCtors p₁.nP p₁.ctorGroups env₁)).pushDelta [] Q

/-- **An accepted block's run as a `RunView`.** -/
theorem blockRun_view {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : BlockShape} (hdp : readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, reservedBasisNames.contains c.name = false)
    (hrun : Semantics.BlockRun env block p₀ env₂) :
    Nonempty (RunView env block p₀ env₂) := by
  obtain ⟨ms, hms, hAt, -, hR⟩ := hrun
  obtain ⟨-, -, -, hmembersOk, hClps₀, -, -, -⟩ := readBlock_inv hdp
  have hd := readBlock_declared hdp
  obtain ⟨hM, hCn, hRc⟩ := readBlock_names hdp
  obtain ⟨-, hdc, hnm, -, hct⟩ := reduceMembers_inv hd hms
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
  rw [← hpm] at hAt hlps' hdc
  rw [← hpnP] at hAt
  have hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps :=
    fun m hm => (hlps' m hm).trans hlpsEq.symm
  have hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps := fun c hc => by
    rw [hlpsEq]; exact hClps₀ c (hallC₀ ▸ hc)
  have hresC : ∀ c ∈ p.allCtors, reservedBasisNames.contains c.1.name = false :=
    fun c hc => by obtain ⟨b, hb, hn⟩ := hCn c (hallC₀ ▸ hc); exact hn ▸ hres b hb
  have hresM : ∀ m ∈ p.members, reservedBasisNames.contains m.cvT.name = false := by
    intro m hm
    have hmn : m.cvT.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hnm, ← hpm]; exact List.mem_map_of_mem hm
    obtain ⟨m₀, hm₀, he⟩ := List.mem_map.mp hmn
    obtain ⟨b, hb, hn⟩ := hM m₀ hm₀
    rw [← he, ← hd m₀ hm₀, ← hn]
    exact hres b hb
  have hrecs : p.recs = p₀.recs := by rw [← hp]
  have hresR : ∀ rc ∈ p.recs, reservedBasisNames.contains rc.cvR.name = false :=
    fun rc hrc => by obtain ⟨b, hb, hn⟩ := hRc rc (hrecs ▸ hrc); exact hn ▸ hres b hb
  obtain ⟨hndC, hnd, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st,
    isorts, out, Q, hInd, hCtors, hctx, hcls, hPos, hst, -, hsorts, hRec, hK, hS, hQ, hQchk,
    hfin⟩ := hR
  have hrecs₁ : p₁.recs = p.recs := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := checkBlockInds_shape hInd
    rw [hq]; rfl
  exact ⟨⟨p, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, Q,
    hpnP, hdc, hallC₀, hrecs, hAt, hlps, hClps, hresM, hresC, hrecs₁ ▸ hresR, hnd, hndC, hInd,
    hCtors, hctx, hcls, hPos, hst, hsorts, hrecs₁, hRec, hK, hS, hQ, hQchk, hfin⟩⟩

end ConLeche
