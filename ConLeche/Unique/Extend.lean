module

public import ConLeche.Model.Inductives.BlockInstall
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The pre-block model extended by another model's block (task #643)

The uniqueness theorem compares the constructed model with an arbitrary model `M'` that agrees
with the pre-block `EnvModel` `m` off the block and satisfies the block's own clauses.  To read
the block's recursor type (and rules) through definitional-equality soundness at `M'`, it needs
an `EnvModel` valued by `M'` at the block: this module builds it at the constructors'
environment (`blockCtors_leaves`), from the formers' and constructors' typing in `M'` alone.

It is `blockCtors_model` (the constructed install) without the lfp record: the formers by
`blockFormers_leaves` at `M'`'s formers, the constructors by `consCtors` at `M'`'s constructors,
normalised to the point off their level count (`ctor_arity`).  No block is recorded, so the
model covers the environment but at the members (`LfpCover … p₁.memberNames`).
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

/-- A constructor's leaf from `M'`: its value at its level count, the point off it. -/
noncomputable def ctorLeafOf (M' : Name → List Nat → V) (p₁ : BlockShape) (c j : Nat)
    (vals : List Nat) : V :=
  if vals.length = p₁.lps.length then M' (blkCtor p₁ c j).1.name vals else pt

/-- **The formers' environment valued by `M'`**: an `EnvModel` of the formers' environment
that agrees with `m` before the block and is `M'` on the whole formers' environment. -/
theorem blockFormers_ofM (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (M' : Name → List Nat → V) (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < p₁.k → ∀ vals : List Nat, vals.length = p₁.lps.length →
      M' (blkMem p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign p₁.lps vals) σ₀ ρ₀ (blkMem p₁ c).declared.type) :
    ∃ mF : EnvModel V env₁, AgreeOn env m.M mF.M ∧ OffBase env₁ mF.M ∧
      LfpCover mF p₁.memberNames ∧
      (∀ c, c < p₁.k → mF.M (blkMem p₁ c).cvT.name = M' (blkMem p₁ c).cvT.name) ∧
      AgreeOn env₁ mF.M M' := by
  obtain ⟨hm, -, hlpsEq, hnm, -, -⟩ := blockInds_keeps hInd
  have hlps₁ : ∀ c, c < p₁.k → (blkMem p₁ c).cvT.levelParams = p₁.lps :=
    fun c hc => blockFormer_lps hInd hlps hc
  have hdecl : ∀ ms ∈ p.members, ConLeche.MemberDeclaredWF env ms :=
    fun ms hms => (hAt ms hms).declaredWF
  have hfacts := (ConLeche.checkBlockInds_declaredFacts hdecl hInd).1
  -- the formers, valued by `M'`
  obtain ⟨mF, hagF, -, hoffF, hcovF, hvalF⟩ :=
    blockFormers_leaves m hoff hcov hInd hAt hresM hnd (fun c => M' (blkMem p₁ c).cvT.name)
      (fun c hc vals hl => by
        have hlpsD : (blkMem p₁ c).declared.levelParams = p₁.lps := by
          rw [← (blockMemberAt hInd hAt hc).lps]; exact hlps₁ c hc
        rw [hlpsD] at hl ⊢
        have hcr : (blkMem p₁ c).declared.type.constsResolve env = true :=
          (hfacts _ (by rw [← hm]; exact List.mem_map_of_mem (blkMem_mem hc))).2.2.1
        rw [eval_congr_M hag ρ₀ hcr]
        exact hF c hc vals hl)
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm]; exact hnd
  -- `mF` is `M'` on the whole formers' environment
  have hagF' : AgreeOn env₁ mF.M M' := by
    intro n hn
    by_cases hmem : p₁.memberNames.contains n = true
    · obtain ⟨c, hc, rfl⟩ : ∃ c, c < p₁.k ∧ p₁.memberNames.getD c .anonymous = n := by
        obtain ⟨c, hc, hce⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hmem)
        refine ⟨c, by simpa [BlockShape.memberNames, BlockShape.k] using hc, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, hce]; rfl
      rw [memberNames_getD hc, hvalF c hc]
    · exact (agreeOff_of_run hInd hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds
        (M := mF.M) (M' := M') (fun n hn => (hagF n hn).symm.trans (hag n hn))).off n hn
        (by simpa using hmem)
  exact ⟨mF, hagF, hoffF, hcovF, hvalF, hagF'⟩

/-- **The formers' and constructors' environment valued by `M'`** (see the module docstring):
`M'` agrees with the pre-block model on its environment, and holds the block's formers and
constructors in their declared types (read in `M'` itself).  The result is an `EnvModel` of
the constructors' environment that agrees with `m` before the block, is `M'` at the formers,
and is `M'` at the constructors at their level count. -/
theorem blockCtors_leaves (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (M' : Name → List Nat → V) (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < p₁.k → ∀ vals : List Nat, vals.length = p₁.lps.length →
      M' (blkMem p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign p₁.lps vals) σ₀ ρ₀ (blkMem p₁ c).declared.type)
    (hC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      M' (blkCtor p₁ c j).1.name vals ∈ˢ
        eval M' (Level.assign p₁.lps vals) σ₀ ρ₀ (blkCtor p₁ c j).1.type) :
    ∃ mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
      AgreeOn env m.M mC.M ∧
      (∀ c, c < p₁.k → mC.M (blkMem p₁ c).cvT.name = M' (blkMem p₁ c).cvT.name) ∧
      (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
        vals.length = p₁.lps.length → mC.M (blkCtor p₁ c j).1.name vals = M' (blkCtor p₁ c j).1.name vals) ∧
      OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M ∧
      ((∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
        vals.length ≠ p₁.lps.length → M' (blkCtor p₁ c j).1.name vals = pt) →
        AgreeOn (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M M') := by
  obtain ⟨hm, hnP, hlpsEq, hnm, hk, he⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hClps₁ : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (blkCtor p₁ c j).1.levelParams = p₁.lps := fun c hc j hj => by
    rw [hlpsEq]; exact hClps _ (hallC ▸ blkCtor_mem_allCtors hc hj)
  -- the pre-block names stay stored at the formers' environment
  have henv₁ : ∀ n, (env.find? n).isSome = true → env₁.find? n = env.find? n := by
    intro n hn
    rw [he]
    refine ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  obtain ⟨mF, hagF, hoffF, hcovF, hvalF, hagF'⟩ :=
    blockFormers_ofM m hoff hcov hInd hAt hlps hresM hnd M' hag hF
  -- the constructors, valued by `M'` at their level count
  let ι := {x : Nat × Nat // x ∈ ctorIx p₁}
  let ci : ι → ConstantInfo := fun x => ctorCI p₁ x.1
  let L : ι → List Nat → V := fun x => ctorLeafOf M' p₁ x.1.1 x.1.2
  have hx : ∀ x : ι, x.1.1 < p₁.k ∧ x.1.2 < (blkMem p₁ x.1.1).ctors.length :=
    fun x => mem_ctorIx.mp x.2
  have hattach : (ctorIx p₁).attach.map ci = (ctorIx p₁).map (ctorCI p₁) :=
    List.attach_map_val
  obtain ⟨m₂, hag₂, -, hoff₂, -, hval₂⟩ := consCtors ci L mF.M
    (fun x => ⟨_, _, _, _, rfl⟩)
    (fun x => hresC _ (hallC ▸ blkCtor_mem_allCtors (hx x).1 (hx x).2))
    (fun x => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors (hx x).1 (hx x).2
      exact ConLeche.checkConstantVal_opName_false hrun.1.2)
    (fun x => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors (hx x).1 (hx x).2
      exact (ConLeche.direct_sum_ctor_typeWF hrun).2.2.1)
    (fun x vals hl => by
      obtain ⟨hc, hj⟩ := hx x
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
      have hccv := hrun.1.2
      have hcr₁ := (ConLeche.checkConstantVal_typeWF hccv).2.2.1
      have hlC := hClps₁ _ hc _ hj
      show WellDenotedTy mF.M (Level.assign (blkCtor p₁ x.1.1 x.1.2).1.levelParams vals) σ₀ ρ₀
          (blkCtor p₁ x.1.1 x.1.2).1.type ∧
        L x vals ∈ˢ eval mF.M (Level.assign (blkCtor p₁ x.1.1 x.1.2).1.levelParams vals) σ₀ ρ₀
          (blkCtor p₁ x.1.1 x.1.2).1.type
      change vals.length = (blkCtor p₁ x.1.1 x.1.2).1.levelParams.length at hl
      rw [hlC] at hl ⊢
      obtain ⟨u, hwC, huC⟩ := checkedType_sortRow mF hoffF hccv (Level.assign p₁.lps vals)
      refine ⟨⟨hwC, IsTy_of_mem_univ huC⟩, ?_⟩
      show (if vals.length = p₁.lps.length then _ else pt) ∈ˢ _
      simp only [hl, ↓reduceIte]
      rw [eval_congr_M hagF' ρ₀ hcr₁]
      exact hC _ hc _ hj vals hl)
    (fun x vals hl => by
      show (if vals.length = p₁.lps.length then _ else pt) = pt
      have hl' : vals.length ≠ p₁.lps.length := by rw [← hClps₁ _ (hx x).1 _ (hx x).2]; exact hl
      simp only [hl', ↓reduceIte])
    (fun x env'' henv hcr => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors (hx x).1 (hx x).2
      obtain ⟨h1, h2, -, h4, h5⟩ := ConLeche.direct_sum_ctor_typeWF hrun
      exact ConLeche.envWF_cons_ctor henv h1 h2 hcr h4 h5 hrun.head)
    p₁.memberNames
    (fun x C hC => by
      obtain ⟨hc, hj⟩ := hx x
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
      obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
      rw [ctorEntry_head rfl hst (by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl) hC]
      exact List.mem_map_of_mem (blkMem_mem hc))
    (ctorIx p₁).attach env₁ mF
    (by
      rw [show ((ctorIx p₁).attach.map fun x => (ci x).name) =
        (ctorIx p₁).map (fun x => (ctorCI p₁ x).name) from
          List.attach_map_val (f := fun x => (ctorCI p₁ x).name),
        ctorIx_names, hallC]
      exact hndC)
    (fun x _ => by
      obtain ⟨hc, hj⟩ := hx x
      exact ConLeche.checkBlockCtors_fresh hCtors _ (List.mem_map_of_mem (blkMem_mem hc)) _
        (blkCtor_mem hj))
    (fun _ h => h) (fun _ _ => rfl) hoffF hcovF
  rw [consBlockCtors_eq_list, ← hattach]
  refine ⟨m₂, fun n hn => (hagF n hn).trans (hag₂ n (by rw [henv₁ n hn]; exact hn)),
    fun c hc => ?_, fun c hc j hj vals hl => ?_, hoff₂, fun harity n hn => ?_⟩
  · rw [← hag₂ _ (by rw [← memberNames_getD hc, blockFormers_find hInd hAt hnd hc]; rfl),
      hvalF c hc]
  · have := hval₂ ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩ (List.mem_attach _ _)
    rw [show (ci ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩).name = (blkCtor p₁ c j).1.name from rfl] at this
    rw [this]
    show (if vals.length = p₁.lps.length then _ else pt) = _
    simp only [hl, ↓reduceIte]
  · -- the whole constructors' environment, given `M'` is the point off the count
    by_cases hxn : ∃ x : ι, (ci x).name = n
    · obtain ⟨x, rfl⟩ := hxn
      rw [hval₂ x (List.mem_attach _ _)]
      funext vals
      show (if vals.length = p₁.lps.length then _ else pt) = _
      by_cases hl : vals.length = p₁.lps.length
      · simp only [hl, ↓reduceIte]; rfl
      · simp only [hl, ↓reduceIte]
        exact (harity _ (hx x).1 _ (hx x).2 vals hl).symm
    · have hn₁ : (env₁.find? n).isSome = true := by
        change (List.find? _ (((ctorIx p₁).attach.map ci).reverse ++ env₁.consts)).isSome = true
          at hn
        rw [List.find?_append] at hn
        have hnone : (((ctorIx p₁).attach.map ci).reverse).find? (·.name == n) = none := by
          refine List.find?_eq_none.mpr fun c₀ hc₀ hb => hxn ?_
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc₀)
          exact ⟨x, beq_iff_eq.mp hb⟩
        rw [hnone, Option.none_or] at hn
        exact hn
      exact (hag₂ n hn₁).symm.trans (hagF' n hn₁)

end ConLeche.Unique
