module

public import ConLeche.Model.Inductives.BlockRunS
public import ConLeche.Model.Capstone
public import ConLeche.Model.Cover
public import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.BridgeWfImp
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Model.Fold
import ConLeche.Model.Inductives.StructBodyS
import ConLeche.Verify.PropWhen
import ConLeche.Verify.Inductives.NfMemberFree
import ConLeche.Model.Inductives.BlockEvalKitS

public section

/-!
# A uniform block's formers on values (task NOTERM, L5 Block install, sub-lane F)

The formers' half of the uniform block install, about the run's datum `BlockDataS.ofRun m.M p₁
isorts` (`BlockRunS.lean`) of a checked block (`checkBlockInds … env p isRec = .ok (env₁, p₁)`,
at a model `m` of the pre-block environment valued as the base off the stored names).  It
replaces `Model/Inductives/{BlockAssembly (the formers' facts, the index facts, the dummy pass),
BlockStageFormer, BlockCaps, BlockLeafOk}`, `FormerInEnv`'s value content, `FixKit`'s `idxOk_of`
and `BlockDatum`'s former parts (`lfpCover_formers`, `blockMembers_read`): the Term readings of
the formers (`FormerData`, `FormerDeclared`) go, the run's facts are read at the values
directly.

* **The run, member by member** (`blockFormer_run`): every member's former was checked at the
  pre-block environment and strips to a sort whose value is the block's.
* **The formers' types on values** (`blockFormer_sem`): at `m`, a member's former type the
  check read and its declared one are graded types of equal value (the checked definitional
  equality, `MemberAt.how`), the function space over its telescope into the block's universe.
* **The dummy model** (`blockFormers_dummy`): the `k` formers consed (`consBlockInds`) with
  arbitrary members of their types as leaves (`formerDummyS`, the constant function into the
  empty family), one `harvestConsS` per former.  The constructor checks, the positivity walk
  and the index sorts run at `env₁`; their claims are read at this model.
* **The datum's former facts** (`blockFormers_hmem`, `blockFormers_hres`, `blockFormers_lvLocal`,
  `blockFormers_parsFit`, `blockFormers_idxOk`): the stored-former premises of
  `BlockDataS.ofStored_lfpOk`, the former halves of `ofStored_lvLocal`, and the clause's
  `hparsFit` (official's parameter agreement, `checkBlockAgree`, read by the definitional
  equality claim) and `hidxOk` (the index sorts, `BlockIdxSortsRun`, read by the inference claim
  at the dummy model).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The run, member by member -/

section Run

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

omit [SetTheory V] in
theorem blkMem_getElem? {q : BlockShape} {c : Nat} (hc : c < q.k) :
    q.members[c]? = some (blkMem q c) := by
  unfold blkMem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl

omit [SetTheory V] in
theorem blkMem_mem {q : BlockShape} {c : Nat} (hc : c < q.k) : blkMem q c ∈ q.members :=
  List.mem_of_getElem? (blkMem_getElem? hc)

omit [SetTheory V] in
theorem memberNames_getD {q : BlockShape} {c : Nat} (hc : c < q.k) :
    q.memberNames.getD c .anonymous = (blkMem q c).cvT.name := by
  show (q.members.map (·.cvT.name)).getD c .anonymous = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, blkMem_getElem? hc]; rfl

omit [SetTheory V] in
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

omit [SetTheory V] in
/-- The checked shape keeps the members, the parameter count and the level parameters. -/
theorem blockInds_keeps
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁)) :
    p₁.members = p.members ∧ p₁.nP = p.nP ∧ p₁.lps = p.lps ∧ p₁.memberNames = p.memberNames ∧
      p₁.k = p.k ∧ env₁ = ConLeche.consBlockInds p₁ isRec (p.members.map (·.declared)) 0 env := by
  obtain ⟨-, -, -, s0, -, -, hq, he, -, -, -⟩ := ConLeche.checkBlockInds_shape hInd
  subst hq
  exact ⟨rfl, rfl, rfl, rfl, rfl, he⟩

omit [SetTheory V] in
/-- Member `c` is checked against its declaration (`MemberAt`, at the shape the check completed). -/
theorem blockMemberAt
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) {c : Nat} (hc : c < p₁.k) :
    ConLeche.MemberAt env p₁.nP (blkMem p₁ c) := by
  obtain ⟨hm, hn, -⟩ := blockInds_keeps hInd
  rw [hn]; exact hAt _ (hm ▸ blkMem_mem hc)

end Run

/-! ## The formers' types on values -/

section Sem

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

/-- **A checked constant's type is graded in a universe**, at every level assignment. -/
theorem checkedType_sortRow (m : EnvModelS V env) (hoff : OffBase env m.M) {cv : ConstantVal}
    (h : ConLeche.checkConstantVal (pureOps .verified) env cv = .ok ()) (φ : Name → Nat) :
    ∃ u : Level, WellDenoted m.M φ σ₀ ρ₀ cv.type ∧
      eval m.M φ σ₀ ρ₀ cv.type ∈ˢ (univ (u.eval φ) : V) := by
  obtain ⟨-, -, hlbt, hitf, stype, u, -, -, hinf, hens⟩ := ConLeche.checkConstantVal_inv h
  exact ⟨u, sortRow (harvestClaims m hoff φ) m.wf hinf hens hitf hlbt⟩

/-- **Member `c`'s former types on values** at a model of the pre-block environment: the type the
check read and the declared one are graded types of one value, the function space over the
member's parameters and indices into the block's universe. -/
theorem blockFormer_sem (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) {c : Nat} (hc : c < p₁.k)
    (φ : Name → Nat) :
    WellDenotedTy m.M φ σ₀ ρ₀ (blkMem p₁ c).cvT.type ∧
      WellDenotedTy m.M φ σ₀ ρ₀ (blkMem p₁ c).declared.type ∧
      eval m.M φ σ₀ ρ₀ (blkMem p₁ c).declared.type = eval m.M φ σ₀ ρ₀ (blkMem p₁ c).cvT.type ∧
      eval m.M φ σ₀ ρ₀ (blkMem p₁ c).cvT.type =
        piTele (teleS m.M φ (p₁.nP + (blkMem p₁ c).nIdx) (blkMem p₁ c).cvT.type)
          fun _ => (univ (p₁.resSort.eval φ) : V) := by
  obtain ⟨s, hccv, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd hc
  have hA := blockMemberAt hInd hAt hc
  obtain ⟨u, hwd, hu⟩ := checkedType_sortRow m hoff hccv φ
  have hT : WellDenotedTy m.M φ σ₀ ρ₀ (blkMem p₁ c).cvT.type := ⟨hwd, IsTy_of_mem_univ hu⟩
  have hpi : eval m.M φ σ₀ ρ₀ (blkMem p₁ c).cvT.type =
      piTele (teleS m.M φ (p₁.nP + (blkMem p₁ c).nIdx) (blkMem p₁ c).cvT.type)
        fun _ => (univ (p₁.resSort.eval φ) : V) := by
    rw [eval_piTele _ ρ₀ (by rw [hst]; rfl)]
    refine piTele_congr _ fun as _ => ?_
    rw [← stripPis_snd_eq_piBody _ hst, eval_sort, hs]
  rcases hA.how with ⟨-, he⟩ | ⟨-, -, hcd, hdeq, -⟩
  · rw [← he]; exact ⟨hT, hT, rfl, hpi⟩
  · obtain ⟨-, -, hlbd, hifd, -⟩ := ConLeche.checkConstantVal_inv hcd
    obtain ⟨-, -, hlbt, hitf, -⟩ := ConLeche.checkConstantVal_inv hccv
    obtain ⟨u', hwd', hu'⟩ := checkedType_sortRow m hoff hcd φ
    have hD : WellDenotedTy m.M φ σ₀ ρ₀ (blkMem p₁ c).declared.type :=
      ⟨hwd', IsTy_of_mem_univ hu'⟩
    rw [ConLeche.pureOps_isDefEq] at hdeq
    refine ⟨hT, hD, ?_, hpi⟩
    exact (harvestClaims m hoff φ).defeq hdeq (frame0_of_closed hifd hlbd)
      (frame0_of_closed hitf hlbt) σ₀
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hifd))
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hitf)) hD.1 hT.1 hD.2.ne_pt
      hT.2.ne_pt

end Sem

/-! ## The dummy model -/

section Dummy

variable {env : Env}

/-- **A member's dummy leaf**: the constant function into the empty family over its telescope of
`n` binders (an arbitrary member of its former's type). -/
@[expose] noncomputable def formerDummyS (M : Name → List Nat → V) (ms : MemberShape) (n : Nat) :
    List Nat → V :=
  fun vals => lamTele (teleS M (Level.assign ms.cvT.levelParams vals) n ms.cvT.type)
    fun _ => (empty : V)

/-- A function space into a universe holds the constant empty family. -/
theorem formerDummyS_mem {M : Name → List Nat → V} {ms : MemberShape} {n : Nat}
    {φ : Name → Nat} {w : Nat} {X : V}
    (h : X = piTele (teleS M φ n ms.cvT.type) fun _ => (univ w : V))
    (hφ : φ = Level.assign ms.cvT.levelParams vals) :
    formerDummyS M ms n vals ∈ˢ X := by
  subst hφ h
  exact lamTele_mem _ (fun _ _ => empty_mem_univ w) (fun _ _ => IsTy_univ w)

theorem offBase_MWith {env : Env} {M : Name → List Nat → V} (h : OffBase env M)
    {c₀ : ConstantInfo} (A : List Nat → V) : OffBase (env.consC c₀) (MWith M c₀.name A) := by
  intro n hn
  have hne : n ≠ c₀.name := by
    rintro rfl; rw [ConLeche.Env.find?_cons_self] at hn; exact nomatch hn
  rw [MWith_ne M A hne]
  exact h n (by rw [find?_consC_ne (Ne.symm hne)] at hn; exact hn)

/-- **The `k` formers consed with given leaves** (`consBlockInds`, one `harvestConsS` per
former): the leaves' rows at the pre-block model `m` suffice, everything else is the
prefix's transports; the grown model agrees with the input, keeps its records and its base
valuation off the stored names, and covers it but at the new names (where the formers are
stored: `blockFormers_find`). -/
theorem consBlockInds_leavesS (p₁ : BlockShape) (isRec : Bool) (m : EnvModelS V env)
    {decl : List ConstantVal} (L : Nat → List Nat → V)
    (hnd : (decl.map (·.name)).Nodup)
    (hnres : ∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv →
      ConLeche.reservedBasisNames.contains cv.name = false)
    (hop : ∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv → ConLeche.natOpName cv.name = false)
    (hcr : ∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv → cv.type.constsResolve env = true)
    (hrow : ∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv →
      ∀ vals : List Nat, vals.length = cv.levelParams.length →
        WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
          L j vals ∈ˢ eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type)
    (hwf : ∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv → ∀ {env' : Env}, EnvWF env' →
      cv.type.constsResolve env' = true →
      EnvWF (env'.consC (.indInfo cv (ConLeche.blockCapsAt p₁ j isRec)))) :
    ∀ (rest : List ConstantVal) (i : Nat) (env' : Env) (m' : EnvModelS V env') (ex : List Name),
      (∀ j, rest[j]? = decl[i + j]?) →
      (∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv → cv.type.constsResolve env' = true) →
      (∀ (j : Nat) (cv : ConstantVal), i ≤ j → decl[j]? = some cv → env'.find? cv.name = none) →
      AgreeOn env m.M m'.M →
      (∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) →
      OffBase env' m'.M → LfpCover m' ex →
      ∃ m'' : EnvModelS V (ConLeche.consBlockInds p₁ isRec rest i env'),
        AgreeOn env' m'.M m''.M ∧ m''.lfpBlocks = m'.lfpBlocks ∧
        OffBase (ConLeche.consBlockInds p₁ isRec rest i env') m''.M ∧
        LfpCover m'' (ex ++ rest.map (·.name)) ∧
        ∀ (j : Nat) (cv : ConstantVal), i ≤ j → j < i + rest.length → decl[j]? = some cv →
          m''.M cv.name = L j
  | [], i, env', m', ex, _, _, _, _, _, hoff, hcov => by
    refine ⟨m', fun _ _ => rfl, rfl, hoff, by rw [List.map_nil, List.append_nil]; exact hcov,
      fun j cv h1 h2 _ => ?_⟩
    simp at h2; omega
  | c :: rest, i, env', m', ex, hrest, hcr', hfr, hag, hfwd, hoff, hcov => by
    have hi : decl[i]? = some c := by have := hrest 0; simpa using this.symm
    have hfresh : env'.find? c.name = none := hfr i c (Nat.le_refl _) hi
    let c₀ : ConstantInfo := .indInfo c (ConLeche.blockCapsAt p₁ i isRec)
    have hwf₂ : EnvWF (env'.consC c₀) := hwf i c hi m'.wf (hcr' i c hi)
    have hag₀ := agreeOn_MWith (M := m'.M) (L i) (n := c₀.name) hfresh
    obtain ⟨hop1, hop2⟩ := ConLeche.not_mem_natOpNames_of (hop i c hi)
    have hty : ConstTyS (MWith m'.M c₀.name (L i)) c₀ := by
      refine constTyS_of_rows m' (c₀ := c₀) hfresh (hcr' i c hi) fun vals hl => ?_
      obtain ⟨⟨hw, hT⟩, hmem⟩ := hrow i c hi vals hl
      have hr := hcr i c hi
      refine ⟨⟨(WD_congr_M hag ρ₀ hr).mp hw, ?_⟩, ?_⟩
      · show IsTy (eval m'.M (Level.assign c.levelParams vals) σ₀ ρ₀ c.type)
        rw [← eval_congr_M hag ρ₀ hr]; exact hT
      · show L i vals ∈ˢ eval m'.M (Level.assign c.levelParams vals) σ₀ ρ₀ c.type
        rw [← eval_congr_M hag ρ₀ hr]; exact hmem
    obtain ⟨mI, hMI, hLI⟩ := harvestConsS m' (c₀ := c₀) (L i) hfresh hwf₂ (hnres i c hi)
      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) hty
      (DefnS.of_not_defn fun _ _ _ h => nomatch h)
      (reduceOpsS_cons_fresh m'.laws.reduce_ops hfresh hag₀ (Or.inl fun _ h => nomatch h))
      (ownedLawsS_fresh m' hfresh hwf₂ hop1 hop2 fun _ _ _ _ _ h => nomatch h)
      (consTransportS.lfp m' hfresh hwf₂ hag₀)
    -- the names after `i` are not `c`'s
    have hne : ∀ (j : Nat) (cv : ConstantVal), decl[j]? = some cv → j ≠ i → cv.name ≠ c.name := by
      intro j cv hj hji he
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have hil := (List.getElem?_eq_some_iff.mp hi).1
      have h1 : (decl.map (·.name))[j]? = some cv.name := by simp [hj]
      have h2 : (decl.map (·.name))[i]? = some c.name := by simp [hi]
      rw [he] at h1
      exact hji ((List.Nodup.getElem?_inj (by simpa using hjl) hnd).mp (h1.trans h2.symm))
    have hMIag : AgreeOn env' m'.M mI.M := by rw [hMI]; exact hag₀
    obtain ⟨m'', hag'', hL'', hoff'', hcov'', hvals''⟩ := consBlockInds_leavesS p₁ isRec m L hnd
      hnres hop hcr hrow hwf rest (i + 1) (env'.consC c₀) mI (ex ++ [c.name])
      (fun j => by
        have := hrest (j + 1)
        simp only [List.getElem?_cons_succ] at this
        rw [this]; congr 1; omega)
      (fun j cv hj => Expr.constsResolve_mono (hcr' j cv hj))
      (fun j cv hij hj => by
        rw [find?_consC_ne (Ne.symm (hne j cv hj (by omega)))]
        exact hfr j cv (by omega) hj)
      (fun n hn => (hag n hn).trans (hMIag n (hfwd n hn)))
      (fun n hn => by
        rw [show (env'.consC c₀).find? n = _ from ConLeche.Env.find?_cons]
        split
        · rfl
        · exact hfwd n hn)
      (by rw [hMI]; exact offBase_MWith hoff (L i))
      (hcov.cons hfresh hLI (fun n hn => List.mem_append_left _ hn)
        (fun _ _ _ => Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
        (fun n hn => by
          rcases List.mem_append.mp hn with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_singleton.mp h))
        (fun _ _ _ _ h => nomatch h))
    refine ⟨m'', fun n hn => (hMIag n hn).trans (hag'' n ?_), hL''.trans hLI, hoff'',
      by
        have he : ex ++ (c :: rest).map (·.name) = ex ++ [c.name] ++ rest.map (·.name) := by simp
        exact he ▸ hcov'',
      fun j cv hij hj hjd => ?_⟩
    · rw [show (env'.consC c₀).find? n = _ from ConLeche.Env.find?_cons]
      split
      · rfl
      · exact hn
    · rcases Nat.lt_or_ge j (i + 1) with hlt | hge
      · obtain rfl : j = i := by omega
        obtain rfl := Option.some.inj (hjd.symm.trans hi)
        have hf₁ : (env'.consC c₀).find? cv.name = some c₀ := ConLeche.Env.find?_cons_self _ _
        have hsome : ((env'.consC c₀).find? cv.name).isSome = true := by rw [hf₁]; rfl
        rw [← hag'' _ hsome, hMI]; exact MWith_self _ _ _
      · exact hvals'' j cv hge (by simp only [List.length_cons] at hj; omega) hjd

end Dummy

section DummyRun

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

omit [SetTheory V] in
/-- The declared formers, positionally: member `j`'s. -/
theorem declared_getElem?
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    {j : Nat} {cv : ConstantVal} (h : (p.members.map (·.declared))[j]? = some cv) :
    j < p₁.k ∧ cv = (blkMem p₁ j).declared := by
  obtain ⟨hm, -⟩ := blockInds_keeps hInd
  rw [List.getElem?_map] at h
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h
  have hj : j < p₁.k := by
    show j < p₁.members.length; rw [hm]; exact (List.getElem?_eq_some_iff.mp hms).1
  refine ⟨hj, ?_⟩
  have := blkMem_getElem? hj
  rw [hm, hms] at this
  rw [Option.some.inj this]

omit [SetTheory V] in
/-- The declared formers carry the members' names. -/
theorem declared_names
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) :
    (p.members.map (·.declared)).map (·.name) = p₁.memberNames := by
  obtain ⟨hm, -⟩ := blockInds_keeps hInd
  show _ = p₁.members.map (·.cvT.name)
  rw [hm, List.map_map]
  exact List.map_congr_left fun ms hms => ((hAt ms hms).name).symm

/-- **The `k` formers consed with given leaves** at the checked shape: every former's leaf is
`L c` (stored as declared with the block's capability record, `blockFormers_find`), given each
leaf in its declared type's value at the pre-block model; the model agrees with `m` on the
pre-block environment, records its blocks, keeps the base valuation off the stored names, and
covers it but at the members. -/
theorem blockFormers_leaves (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup) (L : Nat → List Nat → V)
    (hrowL : ∀ c, c < p₁.k → ∀ vals : List Nat,
      vals.length = (blkMem p₁ c).declared.levelParams.length →
      L c vals ∈ˢ eval m.M (Level.assign (blkMem p₁ c).declared.levelParams vals) σ₀ ρ₀
        (blkMem p₁ c).declared.type) :
    ∃ m₁ : EnvModelS V env₁, AgreeOn env m.M m₁.M ∧ m₁.lfpBlocks = m.lfpBlocks ∧
      OffBase env₁ m₁.M ∧ LfpCover m₁ p₁.memberNames ∧
      ∀ c, c < p₁.k → m₁.M (blkMem p₁ c).cvT.name = L c := by
  obtain ⟨hm, -, -, hnm, hk, he⟩ := blockInds_keeps hInd
  have hdecl : ∀ ms ∈ p.members, ConLeche.MemberDeclaredWF env ms :=
    fun ms hms => (hAt ms hms).declaredWF
  have hfacts := (ConLeche.checkBlockInds_declaredFacts hdecl hInd).1
  have hfreshF := ConLeche.Semantics.checkBlockInds_fresh hInd
  have hnames := declared_names hInd hAt
  have hcvT : ∀ c, c < p₁.k → (blkMem p₁ c).cvT ∈ p.formers := fun c hc =>
    List.mem_map_of_mem (hm ▸ blkMem_mem hc)
  have hname : ∀ c, c < p₁.k → (blkMem p₁ c).declared.name = (blkMem p₁ c).cvT.name :=
    fun c hc => (blockMemberAt hInd hAt hc).name.symm
  obtain ⟨m₁, hag, hL, hoff₁, hcov₁, hvals⟩ := consBlockInds_leavesS p₁ isRec m
    (decl := p.members.map (·.declared)) L
    (by rw [hnames, hnm]; exact hnd)
    (fun j cv hj => by
      obtain ⟨hjk, rfl⟩ := declared_getElem? hInd hj
      rw [hname j hjk]; exact hresM _ (hm ▸ blkMem_mem hjk))
    (fun j cv hj => by
      obtain ⟨hjk, rfl⟩ := declared_getElem? hInd hj
      obtain ⟨-, hccv, -⟩ := blockFormer_run hInd hjk
      rw [hname j hjk]; exact ConLeche.checkConstantVal_opName_false hccv)
    (fun j cv hj => (hfacts cv (List.mem_of_getElem? hj)).2.2.1)
    (fun j cv hj vals hl => by
      obtain ⟨hjk, rfl⟩ := declared_getElem? hInd hj
      obtain ⟨-, hD, -⟩ := blockFormer_sem m hoff hInd hAt hjk
        (Level.assign (blkMem p₁ j).declared.levelParams vals)
      exact ⟨hD, hrowL j hjk vals hl⟩)
    (fun j cv hj _ henv hres => ConLeche.checkBlockInds_cons_envWF hdecl hInd hj henv hres)
    _ 0 env m [] (fun j => by rw [Nat.zero_add])
    (fun j cv hj => (hfacts cv (List.mem_of_getElem? hj)).2.2.1)
    (fun j cv _ hj => by
      obtain ⟨hjk, rfl⟩ := declared_getElem? hInd hj
      rw [hname j hjk]; exact hfreshF _ (hcvT j hjk))
    (fun _ _ => rfl) (fun _ h => h) hoff hcov
  subst he
  refine ⟨m₁, fun n hn => hag n hn, hL, hoff₁, ?_, fun c hc => ?_⟩
  · rw [List.nil_append, hnames] at hcov₁; exact hcov₁
  · have hj : (p.members.map (·.declared))[c]? = some (blkMem p₁ c).declared := by
      rw [List.getElem?_map, ← hm, blkMem_getElem? hc]; rfl
    rw [← hname c hc]; exact hvals c _ (Nat.zero_le _) (by simp [← hm]; exact hc) hj

/-- **The dummy model** of the environment holding the `k` formers (see the module docstring):
every former's leaf is its dummy (`formerDummyS`; stored as declared with the block's
capability record, `blockFormers_find`); the model agrees with `m` on the pre-block environment, records its blocks,
keeps the base valuation off the stored names, and covers it but at the members. -/
theorem blockFormers_dummy (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup) :
    ∃ m₁ : EnvModelS V env₁, AgreeOn env m.M m₁.M ∧ m₁.lfpBlocks = m.lfpBlocks ∧
      OffBase env₁ m₁.M ∧ LfpCover m₁ p₁.memberNames ∧
      ∀ c, c < p₁.k →
        m₁.M (blkMem p₁ c).cvT.name =
          formerDummyS m.M (blkMem p₁ c) (p₁.nP + (blkMem p₁ c).nIdx) :=
  blockFormers_leaves m hoff hcov hInd hAt hresM hnd _ fun j hjk vals _ => by
    have hlps := (blockMemberAt hInd hAt hjk).lps
    obtain ⟨-, -, heq, hpi⟩ := blockFormer_sem m hoff hInd hAt hjk
      (Level.assign (blkMem p₁ j).declared.levelParams vals)
    rw [heq]; exact formerDummyS_mem hpi (by rw [hlps])

end DummyRun

/-! ## The stored formers -/

section Stored

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

omit [SetTheory V] in
/-- The formers consed in order are stored at their names, at their positions' records. -/
theorem consBlockInds_find_self (p₁ : BlockShape) (isRec : Bool) :
    ∀ (rest : List ConstantVal) (i : Nat) (env : Env), (rest.map (·.name)).Nodup →
      ∀ (j : Nat) (cv : ConstantVal), rest[j]? = some cv →
        (ConLeche.consBlockInds p₁ isRec rest i env).find? cv.name =
          some (.indInfo cv (ConLeche.blockCapsAt p₁ (i + j) isRec))
  | [], _, _, _, _, _, h => nomatch h
  | c :: rest, i, env, hnd, 0, cv, h => by
    obtain rfl := Option.some.inj h
    simp only [List.map_cons, List.nodup_cons] at hnd
    show (ConLeche.consBlockInds p₁ isRec rest (i + 1) (env.consC _)).find? _ = _
    rw [ConLeche.Semantics.consBlockInds_find?_of_ne fun c' hc' he =>
      hnd.1 (by rw [← he]; exact List.mem_map_of_mem hc'), Nat.add_zero]
    exact ConLeche.Env.find?_cons_self _ _
  | c :: rest, i, env, hnd, j + 1, cv, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [show i + (j + 1) = (i + 1) + j by omega]
    exact consBlockInds_find_self p₁ isRec rest (i + 1) _ hnd.2 j cv h

omit [SetTheory V] in
/-- **Member `c` is stored at `env₁`** as declared, with the block's capability record. -/
theorem blockFormers_find
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) (hnd : p.memberNames.Nodup)
    {c : Nat} (hc : c < p₁.k) :
    env₁.find? (p₁.memberNames.getD c .anonymous) =
      some (.indInfo (blkMem p₁ c).declared (ConLeche.blockCapsAt p₁ c isRec)) := by
  obtain ⟨hm, -, -, hnm, -, he⟩ := blockInds_keeps hInd
  have hj : (p.members.map (·.declared))[c]? = some (blkMem p₁ c).declared := by
    rw [List.getElem?_map, ← hm, blkMem_getElem? hc]; rfl
  have h := consBlockInds_find_self p₁ isRec _ 0 env
    (by rw [declared_names hInd hAt, hnm]; exact hnd) c _ hj
  rw [Nat.zero_add] at h
  rw [memberNames_getD hc, (blockMemberAt hInd hAt hc).name, he]; exact h

omit [SetTheory V] in
theorem blockCapsAt_tele (q : BlockShape) (c : Nat) (isRec : Bool) :
    (ConLeche.blockCapsAt q c isRec).nparams = q.nP ∧
      (ConLeche.blockCapsAt q c isRec).nIdx = (blkMem q c).nIdx := by
  unfold ConLeche.blockCapsAt blkMem
  split <;> exact ⟨rfl, rfl⟩

omit [SetTheory V] in
/-- The block's level parameters are every member's. -/
theorem blockFormer_lps
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) {c : Nat} (hc : c < p₁.k) :
    (blkMem p₁ c).cvT.levelParams = p₁.lps := by
  obtain ⟨hm, -, hl, -⟩ := blockInds_keeps hInd
  rw [hl]; exact hlps _ (hm ▸ blkMem_mem hc)

/-- **The stored formers' premises of `BlockDataS.ofStored_lfpOk`** (`hmem`), for the run's datum
`BlockDataS.ofRun m.M p₁ isorts`, at every environment extending `env₁` and every model agreeing
with `m` on the pre-block environment. -/
theorem blockFormers_hmem (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) (hnd : p.memberNames.Nodup)
    {env' : Env} (hext : ∀ n ci, env₁.find? n = some ci → env'.find? n = some ci)
    {M : Name → List Nat → V} (hM : AgreeOn env m.M M) :
    ∀ mm, mm < p₁.k → ∃ cv caps,
      env'.find? (p₁.memberNames.getD mm .anonymous) = some (.indInfo cv caps) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = (blkMem p₁ mm).cvT.type) ∧
      (∀ ψ : Name → Nat, evalS M ψ cv.type = evalS m.M ψ (blkMem p₁ mm).cvT.type) ∧
      cv.levelParams = p₁.lps ∧
      p₁.nP + (blkMem p₁ mm).nIdx = caps.nparams + caps.nIdx ∧
      ((blkMem p₁ mm).cvT.type.stripPis (p₁.nP + (blkMem p₁ mm).nIdx)).isSome = true ∧
      (∃ s : Level, piBody (p₁.nP + (blkMem p₁ mm).nIdx) (blkMem p₁ mm).cvT.type = .sort s ∧
        ∀ ψ : Name → Nat, s.eval ψ = p₁.resSort.eval ψ) ∧
      (∀ ψ : Name → Nat, p₁.resSort.eval ψ = 0 → (ConLeche.formerZ cv).holds ψ = true) := by
  intro mm hmm
  have hA := blockMemberAt hInd hAt hmm
  obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd hmm
  have hdecl : ∀ ms ∈ p.members, ConLeche.MemberDeclaredWF env ms :=
    fun ms hms => (hAt ms hms).declaredWF
  have hj : (p.members.map (·.declared))[mm]? = some (blkMem p₁ mm).declared := by
    rw [List.getElem?_map, ← (blockInds_keeps hInd).1, blkMem_getElem? hmm]; rfl
  have hcr := ((ConLeche.checkBlockInds_declaredFacts hdecl hInd).1 _
    (List.mem_of_getElem? hj)).2.2.1
  obtain ⟨hnP, hnI⟩ := blockCapsAt_tele p₁ mm isRec
  refine ⟨(blkMem p₁ mm).declared, ConLeche.blockCapsAt p₁ mm isRec,
    hext _ _ (blockFormers_find hInd hAt hnd hmm), fun hd => ?_, fun ψ => ?_,
    by rw [← hA.lps]; exact blockFormer_lps hInd hlps hmm, by rw [hnP, hnI],
    by rw [hst]; rfl, ⟨s, (stripPis_snd_eq_piBody _ hst).symm, hs⟩, fun ψ hw => ?_⟩
  · rcases hA.how with ⟨-, he⟩ | ⟨hdh, -⟩
    · rw [he]
    · rw [hd] at hdh; exact nomatch hdh
  · show eval M ψ σ₀ ρ₀ _ = eval m.M ψ σ₀ ρ₀ _
    rw [← eval_congr_M hM ρ₀ hcr]
    exact (blockFormer_sem m hoff hInd hAt hmm ψ).2.2.1
  · rcases hA.how with ⟨-, he⟩ | ⟨hdh, -⟩
    · rw [← he, ConLeche.formerZ_of_stripPis hst, ConLeche.PropWhen.zeronessOf_sound, hs, hw]
      rfl
    · have hrs : ConLeche.formerResSort (blkMem p₁ mm).declared.type = none := by
        cases hrs : ConLeche.formerResSort (blkMem p₁ mm).declared.type with
        | none => rfl
        | some _ => simp [ConLeche.formerDefHeaded, hrs] at hdh
      simp [ConLeche.formerZ, hrs, ConLeche.PropWhen.holds]

/-- **The block's sort reads only the block's level parameters** (`ofStored_lfpOk`'s `hres`, the
`hres` of `ofStored_lvLocal`). -/
theorem blockFormers_hres
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) :
    ∀ ψ₁ ψ₂ : Name → Nat, (∀ q ∈ p₁.lps, ψ₁ q = ψ₂ q) →
      p₁.resSort.eval ψ₁ = p₁.resSort.eval ψ₂ := by
  intro ψ₁ ψ₂ hag
  obtain ⟨ms0, rest, -, -, -, hm, -⟩ := ConLeche.checkBlockInds_shape hInd
  have h0 : 0 < p₁.k := by
    show 0 < p₁.members.length; rw [(blockInds_keeps hInd).1, hm]; simp
  obtain ⟨s, hccv, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd h0
  obtain ⟨-, hlpd, -⟩ := ConLeche.checkConstantVal_typeWF hccv
  rw [blockFormer_lps hInd hlps h0] at hlpd
  have hb := piBody_allLevelParamsDefined (p₁.nP + (blkMem p₁ 0).nIdx) hlpd
  rw [← stripPis_snd_eq_piBody _ hst] at hb
  rw [← hs, ← hs]
  exact ConLeche.Level.eval_ext hb hag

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

/-- **The run's datum is level-local**, given the crests' and result indices' locality (lane C's
`hC`, `hI`). -/
theorem blockFormers_lvLocal (M₀ : Name → List Nat → V) (isorts : List (List Level))
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hC : ∀ c j, (blkCrest p₁ c j).allLevelParamsDefined p₁.lps = true)
    (hI : ∀ c j, ∀ a ∈ blkIdxArgs p₁ c j, a.allLevelParamsDefined p₁.lps = true) :
    (BlockDataS.ofRun M₀ p₁ isorts).LvLocal :=
  ofStored_lvLocal (blockFormers_hres hInd hlps) (fun c ψ ψ' h => ofRun_u_local p₁ isorts c ψ ψ' h)
    (blockFormers_hT hInd hlps) hC hI

end Stored

/-! ## Official's parameter agreement on values (`hparsFit`) -/

section ParsFit

open ConLeche.Model.RulesS (openPisAtFvars_dom openPisAtFvars_sem setFList stripPis_mono
  WD_piDom_of_fit Frame.binder)

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

omit [SetTheory V] in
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

/-- A fit of one more binder is a fit of the first ones and a member of the next domain. -/
theorem fitsS_evalTele_snoc {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (k : Nat) {ρ : ConLeche.BVarIdx → V} {C : Expr} {zs : List V} {z : V},
      (C.stripPis (k + 1)).isSome = true → zs.length = k →
      (FitsS (evalTele M φ σ (k + 1) ρ C) (zs ++ [z]) ↔
        FitsS (evalTele M φ σ k ρ C) zs ∧ z ∈ˢ eval M φ σ (pushList zs ρ) (piDom k C))
  | 0, ρ, .forallE A B, [], z, _, _ => by
    simp [evalTele, FitsS, piDom, piBody, pushList]
  | k + 1, ρ, .forallE A B, x :: zs, z, hs, hl => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hs
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.cons_append, evalTele, FitsS_cons]
    rw [fitsS_evalTele_snoc k hs hl, piDom_succ_forallE, and_assoc]
    rfl
  | 0, _, .forallE _ _, _ :: _, _, _, hl | k + 1, _, .forallE _ _, [], _, _, hl => by
    simp at hl
  | _, _, .bvar _, _, _, hs, _ | _, _, .fvar _ _, _, _, hs, _ | _, _, .sort _, _, _, hs, _
  | _, _, .const _ _, _, _, hs, _ | _, _, .app _ _, _, _, hs, _ | _, _, .lam _ _, _, _, hs, _
  | _, _, .letE _ _ _, _, _, hs, _ | _, _, .lit _, _, _, hs, _
  | _, _, .proj _ _ _, _, _, hs, _ => by simp [ConLeche.Expr.stripPis] at hs

/-- **Two closed graded telescopes whose opened domains are pairwise definitionally equal have
the same fits** (the definitional equality claim at the opened prefix). -/
theorem fitsS_evalTele_iff_of_defeq {M : Name → List Nat → V} {φ : Name → Nat}
    (hcl : HarvestClaims env M φ) {n : Nat} {C C0 : Expr}
    (hfC : C.hasFvar = false) (hbC : C.looseBVarsBounded 0 = true)
    (hsC : (C.stripPis n).isSome = true) (hwC : WellDenoted M φ σ₀ ρ₀ C)
    (hfC0 : C0.hasFvar = false) (hbC0 : C0.looseBVarsBounded 0 = true)
    (hsC0 : (C0.stripPis n).isSome = true) (hwC0 : WellDenoted M φ σ₀ ρ₀ C0)
    {fvs fvs0 : List Expr} {r r0 : Expr}
    (hop : ConLeche.openPisAtFvars n C 0 = some (fvs, r))
    (hop0 : ConLeche.openPisAtFvars n C0 0 = some (fvs0, r0))
    (hpin : ∀ i, i < n → ∃ a b, fvs[i]? = some a ∧ fvs0[i]? = some b ∧
      ConLeche.isDefEqCore .verified false env i a.fvarTypeD b.fvarTypeD = .ok true) :
    ∀ k, k ≤ n → ∀ zs : List V,
      (FitsS (evalTele M φ σ₀ k ρ₀ C) zs ↔ FitsS (evalTele M φ σ₀ k ρ₀ C0) zs) := by
  -- the next domain read at a fit, as the opened one
  have hdom : ∀ {X : Expr} {fvsX : List Expr} {rX : Expr}, X.hasFvar = false →
      X.looseBVarsBounded 0 = true → (X.stripPis n).isSome = true →
      WellDenoted M φ σ₀ ρ₀ X → ConLeche.openPisAtFvars n X 0 = some (fvsX, rX) →
      ∀ k, k < n → ∀ zs : List V, zs.length = k → FitsS (evalTele M φ σ₀ k ρ₀ X) zs →
        ∃ D, fvsX[k]? = some (.fvar (0 + k) D) ∧ Frame k D ∧
          FvarsOk M φ (setFList σ₀ 0 zs) D ∧
          WellDenotedTy M φ (setFList σ₀ 0 zs) ρ₀ D ∧
          eval M φ (setFList σ₀ 0 zs) ρ₀ D = eval M φ σ₀ (pushList zs ρ₀) (piDom k X) := by
    intro X fvsX rX hf hb hs hw hopX k hk zs hl hfit
    obtain ⟨fvsk, D, B, hopk, hfvk⟩ := openPisAtFvars_dom n hopX k hk
    have hs1 : (X.stripPis (k + 1)).isSome = true := stripPis_mono hs (by omega)
    obtain ⟨hfr, hσr, -, -, -, hdomk⟩ := openPisAtFvars_sem k zs σ₀ hopk
      (frame0_of_closed hf hb) (stripPis_mono hs (by omega)) hl
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hf)) hw hfit
    obtain ⟨hev, hwd⟩ := hdomk hs1 D B rfl
    rw [Nat.zero_add] at hfr
    obtain ⟨hfD, -, -, -, hsD, -⟩ := Frame.binder (Or.inr rfl) hfr
    have hT := WD_piDom_of_fit k hs1 hw hfit
    refine ⟨D, hfvk, hfD, hσr.of_subset hsD, ⟨(hwd ρ₀).mpr hT.1, ?_⟩, hev ρ₀⟩
    rw [hev ρ₀]; exact hT.2
  intro k
  induction k with
  | zero => intro _ zs; exact Iff.rfl
  | succ k ih =>
    intro hk zs
    have hsk : ∀ {X : Expr}, (X.stripPis n).isSome = true → (X.stripPis (k + 1)).isSome = true :=
      fun h => stripPis_mono h hk
    rcases List.eq_nil_or_concat zs with rfl | ⟨zs', z, rfl⟩
    · exact ⟨fun h => absurd h.length_eq (by simp), fun h => absurd h.length_eq (by simp)⟩
    by_cases hl : zs'.length = k
    case neg =>
      exact ⟨fun h => absurd h.length_eq (by simp; omega),
        fun h => absurd h.length_eq (by simp; omega)⟩
    rw [List.concat_eq_append, fitsS_evalTele_snoc k (hsk hsC) hl,
      fitsS_evalTele_snoc k (hsk hsC0) hl]
    have ih' := ih (by omega) zs'
    -- the next domains agree along a common fit
    have heq : FitsS (evalTele M φ σ₀ k ρ₀ C) zs' →
        eval M φ σ₀ (pushList zs' ρ₀) (piDom k C) = eval M φ σ₀ (pushList zs' ρ₀) (piDom k C0) := by
      intro hfit
      obtain ⟨D, hD, hfD, hσD, hwD, hevD⟩ := hdom hfC hbC hsC hwC hop k hk zs' hl hfit
      obtain ⟨D0, hD0, hfD0, hσD0, hwD0, hevD0⟩ :=
        hdom hfC0 hbC0 hsC0 hwC0 hop0 k hk zs' hl (ih'.mp hfit)
      obtain ⟨a, b, ha, hb, hd⟩ := hpin k hk
      rw [hD] at ha; rw [hD0] at hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      rw [← hevD, ← hevD0]
      exact hcl.defeq hd hfD hfD0 _ hσD hσD0 hwD.1 hwD0.1 hwD.2.ne_pt hwD0.2.ne_pt
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨ih'.mp h1, heq h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨ih'.mpr h1, (heq (ih'.mpr h1)).symm ▸ h2⟩

/-- **The members' parameter telescopes have the same fits** (the clause's `hparsFit`, for the
run's datum): official's parameter agreement read by the definitional equality claim at the
pre-block model. -/
theorem blockFormers_parsFit (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) (isorts : List (List Level)) :
    ∀ mm, mm < (BlockDataS.ofRun m.M p₁ isorts).k → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p₁ isorts).pars mm ψ) ps ↔
        FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps := by
  intro mm hmm ψ ps
  change FitsS (teleS m.M ψ p₁.nP (blkMem p₁ mm).cvT.type) ps ↔
    FitsS (teleS m.M ψ p₁.nP (blkMem p₁ 0).cvT.type) ps
  have hmm' : mm < p₁.k := hmm
  rcases mm with _ | j
  · exact Iff.rfl
  obtain ⟨tfvs0, trest0, tfvs, trest, hop0, hop, hpin⟩ := blockFormer_agree hInd hmm'
  have hfacts : ∀ c, c < p₁.k → (blkMem p₁ c).cvT.type.hasFvar = false ∧
      (blkMem p₁ c).cvT.type.looseBVarsBounded 0 = true ∧
      ((blkMem p₁ c).cvT.type.stripPis p₁.nP).isSome = true ∧
      WellDenoted m.M ψ σ₀ ρ₀ (blkMem p₁ c).cvT.type := by
    intro c hc
    obtain ⟨s, hccv, ⟨bs, hst⟩, -⟩ := blockFormer_run hInd hc
    obtain ⟨-, -, hlbt, hitf, -⟩ := ConLeche.checkConstantVal_inv hccv
    exact ⟨hitf, hlbt, stripPis_mono (by rw [hst]; rfl) (Nat.le_add_right _ _),
      (blockFormer_sem m hoff hInd hAt hc ψ).1.1⟩
  have h0 : 0 < p₁.k := by omega
  obtain ⟨f1, b1, s1, w1⟩ := hfacts _ hmm'
  obtain ⟨f0, b0, s0, w0⟩ := hfacts 0 h0
  exact fitsS_evalTele_iff_of_defeq (harvestClaims m hoff ψ) f1 b1 s1 w1 f0 b0 s0 w0 hop hop0
    hpin p₁.nP (Nat.le_refl _) ps

/-- **The members' parameter telescopes agree along their fits** (`TeleEq`; the formers' type
laws read a member's own parameters as the block's): `blockFormers_parsFit` at every prefix. -/
theorem blockFormers_parsTeleEq (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) (isorts : List (List Level)) :
    ∀ mm, mm < (BlockDataS.ofRun m.M p₁ isorts).k → ∀ ψ : Name → Nat,
      ConLeche.SetTheory.Tower.TeleEq ((BlockDataS.ofRun m.M p₁ isorts).pars mm ψ)
        ((BlockDataS.ofRun m.M p₁ isorts).params ψ) := by
  intro mm hmm ψ
  change ConLeche.SetTheory.Tower.TeleEq (teleS m.M ψ p₁.nP (blkMem p₁ mm).cvT.type)
    (teleS m.M ψ p₁.nP (blkMem p₁ 0).cvT.type)
  have hmm' : mm < p₁.k := hmm
  have hfacts : ∀ c, c < p₁.k → (blkMem p₁ c).cvT.type.hasFvar = false ∧
      (blkMem p₁ c).cvT.type.looseBVarsBounded 0 = true ∧
      ((blkMem p₁ c).cvT.type.stripPis p₁.nP).isSome = true ∧
      WellDenoted m.M ψ σ₀ ρ₀ (blkMem p₁ c).cvT.type := by
    intro c hc
    obtain ⟨s, hccv, ⟨bs, hst⟩, -⟩ := blockFormer_run hInd hc
    obtain ⟨-, -, hlbt, hitf, -⟩ := ConLeche.checkConstantVal_inv hccv
    exact ⟨hitf, hlbt, stripPis_mono (by rw [hst]; rfl) (Nat.le_add_right _ _),
      (blockFormer_sem m hoff hInd hAt hc ψ).1.1⟩
  rcases mm with _ | j
  · exact ConLeche.SetTheory.Tower.TeleEq.refl _
  obtain ⟨tfvs0, trest0, tfvs, trest, hop0, hop, hpin⟩ := blockFormer_agree hInd hmm'
  obtain ⟨f1, b1, s1, w1⟩ := hfacts _ hmm'
  obtain ⟨f0, b0, s0, w0⟩ := hfacts 0 (by omega)
  exact teleEq_of_prefixFits p₁.nP s1 s0 fun k hk zs =>
    fitsS_evalTele_iff_of_defeq (harvestClaims m hoff ψ) f1 b1 s1 w1 f0 b0 s0 w0 hop hop0
      hpin k hk zs

end ParsFit

/-! ## The index telescopes in their sorts (`hidxOk`) -/

section IdxOk

open ConLeche.Model.RulesS (openPisAtFvars_dom openPisAtFvars_sem setFList stripPis_mono
  Frame.binder)

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

/-- **The sort row at a depth**: a framed subject whose inferred type reduces to a sort is graded
and lies in that sort's universe, at every valuation placing its leaves. -/
theorem sortRowAtF {E : Env} {M : Name → List Nat → V} {φ : Name → Nat}
    (hcl : HarvestClaims E M φ) (hwf : EnvWF E) {d : Nat} {ty stype : Expr} {u : Level}
    (hst : ConLeche.inferTypeCore .verified false E d ty = .ok stype)
    (hens : ConLeche.ensureSortCore .verified false E d stype = .ok u)
    (hf : Frame d ty) (σ : Nat → V) (hσ : FvarsOk M φ σ ty) :
    WellDenoted M φ σ ρ₀ ty ∧ eval M φ σ ρ₀ ty ∈ˢ (univ (u.eval φ) : V) := by
  obtain ⟨hwd, hgs, hm⟩ := hcl.infer hst hf σ hσ
  have hsub : LeavesSub stype ty := ConLeche.inferTypeCore_fvarLeaves hwf hst hf.1
  have hfs : Frame d stype := ⟨ConLeche.inferTypeCore_WScoped hwf hst hf.1,
    ConLeche.inferTypeCore_looseBVars hwf hst hf.1 hf.2.1 hf.2.2,
    fun l hl => hf.2.2 l (hsub l hl)⟩
  have heq := (hcl.whnf (ConLeche.ensureSortCore_inv hens) hfs σ (hσ.of_subset hsub) hgs.1
    hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, hm⟩

/-- A fit of `a + b` binders is a fit of the first `a` and one of the remaining `b` under them. -/
theorem fitsS_evalTele_add {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (a b : Nat) {ρ : ConLeche.BVarIdx → V} {C : Expr} {as bs : List V},
      (C.stripPis a).isSome = true → as.length = a →
      (FitsS (evalTele M φ σ (a + b) ρ C) (as ++ bs) ↔
        FitsS (evalTele M φ σ a ρ C) as ∧
          FitsS (evalTele M φ σ b (pushList as ρ) (piBody a C)) bs)
  | 0, b, ρ, C, [], bs, _, _ => by
    rw [Nat.zero_add]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | a + 1, b, ρ, .forallE A B, x :: as, bs, hs, hl => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hs
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [List.cons_append, evalTele, FitsS_cons]
    rw [fitsS_evalTele_add a b hs hl, and_assoc]
    rfl
  | 0, _, _, _, _ :: _, _, _, hl | _ + 1, _, _, .forallE _ _, [], _, _, hl => by simp at hl
  | _ + 1, _, _, .bvar _, _, _, hs, _ | _ + 1, _, _, .fvar _ _, _, _, hs, _
  | _ + 1, _, _, .sort _, _, _, hs, _ | _ + 1, _, _, .const _ _, _, _, hs, _
  | _ + 1, _, _, .app _ _, _, _, hs, _ | _ + 1, _, _, .lam _ _, _, _, hs, _
  | _ + 1, _, _, .letE _ _ _, _, _, hs, _ | _ + 1, _, _, .lit _, _, _, hs, _
  | _ + 1, _, _, .proj _ _ _, _, _, hs, _ => by simp [ConLeche.Expr.stripPis] at hs

omit [SetTheory V] in
theorem piDom_piBody (a k : Nat) (C : Expr) : piDom k (piBody a C) = piDom (a + k) C := by
  unfold piDom; rw [piBody_add]

/-- **Member `c`'s index telescope lies in its index-tuple universe** at every fit of its
parameters, at level assignments reading the index sorts (the old `idxOk_of`): the index sorts
the check inferred at `env₁` (`BlockIdxSortsRun`), each binder's domain read by the inference
claim at a model of `env₁`. -/
theorem blockFormer_idxOk (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) {isorts : List (List Level)}
    (hsorts : ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    {c : Nat} (hc : c < p₁.k) (ψ : Name → Nat) (ps : List V)
    (hps : FitsS (teleS m.M ψ p₁.nP (blkMem p₁ c).cvT.type) ps) :
    TeleIn (idxUnivS ψ (isorts.getD c []))
      (evalTele m.M ψ σ₀ (blkMem p₁ c).nIdx (pushList ps ρ₀)
        (piBody p₁.nP (blkMem p₁ c).cvT.type)) := by
  obtain ⟨s, hccv, ⟨bs, hst⟩, -⟩ := blockFormer_run hInd hc
  obtain ⟨-, -, hlbt, hitf, -, -, -, hcr, -⟩ := ConLeche.checkConstantVal_inv hccv
  have hsC : ((blkMem p₁ c).cvT.type.stripPis (p₁.nP + (blkMem p₁ c).nIdx)).isSome = true := by
    rw [hst]; rfl
  obtain ⟨hsP, hsI⟩ := stripPis_add_isSome p₁.nP (blkMem p₁ c).nIdx hsC
  have hwC : WellDenoted m₁.M ψ σ₀ ρ₀ (blkMem p₁ c).cvT.type :=
    (WD_congr_M hag₁ ρ₀ hcr).mp (blockFormer_sem m hoff hInd hAt hc ψ).1.1
  have hps₁ : FitsS (evalTele m₁.M ψ σ₀ p₁.nP ρ₀ (blkMem p₁ c).cvT.type) ps := by
    rw [← evalTele_congr_M hag₁ p₁.nP ρ₀ hcr]; exact hps
  have hlp : ps.length = p₁.nP := hps.length_eq
  obtain ⟨is, tfvs, trest, hisc, hop, hFS⟩ := hsorts.2 c (blkMem p₁ c) (blkMem_getElem? hc)
  have hisD : isorts.getD c [] = is := by rw [List.getD_eq_getElem?_getD, hisc]; rfl
  rw [hisD, evalTele_congr_M hag₁ _ _ (piBody_constsResolve p₁.nP hcr)]
  obtain ⟨-, hrows⟩ := hFS
  refine teleIn_evalTele_of_sortRows (blkMem p₁ c).nIdx hsI (fun k => (is.getD k default).eval ψ)
    (fun k hk => ?_) fun k hk zs hzs => ?_
  · obtain ⟨-, -, u, -, hu, -⟩ := hrows k hk
    rw [List.getD_eq_getElem?_getD, hu]
    exact le_idxUnivS (List.mem_of_getElem? hu)
  · obtain ⟨fv, ty, u, hfv, hu, hinf, hens, -⟩ := hrows k hk
    rw [List.getD_eq_getElem?_getD, hu, Option.getD_some, ← pushList_append, piDom_piBody]
    have hlz : zs.length = k := hzs.length_eq
    have hfit : FitsS (evalTele m₁.M ψ σ₀ (p₁.nP + k) ρ₀ (blkMem p₁ c).cvT.type) (ps ++ zs) :=
      (fitsS_evalTele_add p₁.nP k hsP hlp).mpr ⟨hps₁, hzs⟩
    obtain ⟨fvsk, D, B, hopk, hfvk⟩ :=
      openPisAtFvars_dom (p₁.nP + (blkMem p₁ c).nIdx) hop (p₁.nP + k) (by omega)
    rw [List.getElem?_drop, hfvk] at hfv
    obtain rfl := Option.some.inj hfv
    have hs1 : ((blkMem p₁ c).cvT.type.stripPis (p₁.nP + k + 1)).isSome = true :=
      stripPis_mono hsC (by omega)
    obtain ⟨hfr, hσr, -, -, -, hdomk⟩ := openPisAtFvars_sem (M := m₁.M) (φ := ψ) (p₁.nP + k)
      (ps ++ zs) σ₀ hopk (frame0_of_closed hitf hlbt) (stripPis_mono hsC (by omega))
      (by simp [hlp, hlz]) (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hitf)) hwC hfit
    obtain ⟨hev, -⟩ := hdomk hs1 D B rfl
    rw [Nat.zero_add] at hfr
    obtain ⟨hfD, -, -, -, hsD, -⟩ := Frame.binder (Or.inr rfl) hfr
    have := (sortRowAtF (harvestClaims m₁ hoff₁ ψ) m₁.wf hinf hens hfD _ (hσr.of_subset hsD)).2
    change eval m₁.M ψ (setFList σ₀ 0 (ps ++ zs)) ρ₀ D ∈ˢ _ at this
    rw [hev ρ₀] at this
    exact this

/-- **The index telescopes in their sorts** (the clause's `hidxOk`, for the run's datum): at a
model `m₁` of `env₁` agreeing with `m` (`blockFormers_dummy`). -/
theorem blockFormers_idxOk (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) {isorts : List (List Level)}
    (hsorts : ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M) :
    ∀ (ψ : Name → Nat) (ps : List V), FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
      ∀ c, c < (BlockDataS.ofRun m.M p₁ isorts).k →
        TeleIn ((BlockDataS.ofRun m.M p₁ isorts).u c ψ)
          ((BlockDataS.ofRun m.M p₁ isorts).ids c ψ ps) := by
  intro ψ ps hps c hc
  have hc' : c < p₁.k := hc
  obtain ⟨ψ', hψ'⟩ : ∃ ψ', ψ' = restrictLv p₁.lps ψ := ⟨_, rfl⟩
  have hag : ∀ q ∈ p₁.lps, ψ q = ψ' q := fun q hq => by simp [hψ', restrictLv, hq]
  have hT := blockFormers_hT hInd hlps
  have hpc := (blockFormers_parsFit m hoff hInd hAt isorts c hc ψ ps).mpr hps
  change FitsS (teleS m.M ψ p₁.nP (blkMem p₁ c).cvT.type) ps at hpc
  have hpc' : FitsS (teleS m.M ψ' p₁.nP (blkMem p₁ c).cvT.type) ps := by
    unfold teleS; rw [← evalTele_congr_φ hag p₁.nP ρ₀ (hT c)]; exact hpc
  have h := blockFormer_idxOk m hoff hInd hAt hsorts m₁ hag₁ hoff₁ hc' ψ' ps hpc'
  change TeleIn (idxUnivS (restrictLv p₁.lps ψ) (isorts.getD c []))
    (evalTele m.M ψ σ₀ (blkMem p₁ c).nIdx (pushList ps ρ₀) (piBody p₁.nP (blkMem p₁ c).cvT.type))
  rw [evalTele_congr_φ hag _ _ (piBody_allLevelParamsDefined p₁.nP (hT c)), ← hψ']
  exact h

end IdxOk

/-! ## The formers' facts other lanes read -/

section Facts

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

omit [SetTheory V] in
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

/-- **Member `c`'s former type reads as the run datum's telescope**: its parameters, then its
indices, into the block's universe; and the telescope's domains are types along the fits. -/
theorem blockFormer_eval (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) (isorts : List (List Level))
    {c : Nat} (hc : c < p₁.k) (ψ : Name → Nat) :
    evalS m.M ψ (blkMem p₁ c).cvT.type =
        piTele ((BlockDataS.ofRun m.M p₁ isorts).pars c ψ) (fun ps =>
          piTele ((BlockDataS.ofRun m.M p₁ isorts).ids c ψ ps) fun _ =>
            (univ ((BlockDataS.ofRun m.M p₁ isorts).w ψ) : V)) ∧
      TeleTy (teleS m.M ψ (p₁.nP + (blkMem p₁ c).nIdx) (blkMem p₁ c).cvT.type) := by
  obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd hc
  have hsI : ((blkMem p₁ c).cvT.type.stripPis (p₁.nP + (blkMem p₁ c).nIdx)).isSome = true := by
    rw [hst]; rfl
  refine ⟨ofStored_former_eval (V := V) (M₀ := m.M) (names := p₁.memberNames) (lps := p₁.lps)
    (k := p₁.k) (nP := p₁.nP) (resSort := p₁.resSort) (nIdx := fun c => (blkMem p₁ c).nIdx)
    (formerTy := fun c => (blkMem p₁ c).cvT.type)
    (u := fun c ψ => idxUnivS (restrictLv p₁.lps ψ) (isorts.getD c []))
    (nctors := fun c => (blkMem p₁ c).ctors.length) (ctorName := fun c j => (blkCtor p₁ c j).1.name)
    (nF := fun c j => (blkCtor p₁ c j).2) (crest := blkCrest p₁) (idxArgs := blkIdxArgs p₁)
    (mm := c) hsI (stripPis_snd_eq_piBody _ hst).symm hs ψ, ?_⟩
  exact teleTy_of_WD _ hsI (blockFormer_sem m hoff hInd hAt hc ψ).1.1

end Facts

end ConLeche.Model
