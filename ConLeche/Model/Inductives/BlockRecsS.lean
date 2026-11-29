module

public import ConLeche.Model.Inductives.BlockStepS
public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Semantics.Inductives.DeclBlock
public import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.EnvExt
import ConLeche.Verify.EnvBound
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.InferLemmas
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The generated recursors' stage of a uniform block, from its run (task NOTERM, L5 Block
install, sub-lane S)

What the block step gives the generated recursors' stage (`genRecStage_run`,
`GenRecStageRun.lean`) beyond the Gen lane's open rows (`GenOpenRowsS`):

* **the stage's run record** (`blockGenRecRun`): `genRecRun_of`, the classes' check moving from
  the formers' to the constructors' environment (`blockClassEnvAgree`: the block's constructors
  conclude in its members, so an outside inductive's lookup, constructors and family telescope
  read alike);
* **the generator's scoping** (`genScoped_of_run` at the run's closed formers and constructors);
* **the post-recursor environment's well-formedness** (`genRecCheck_recsWF`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  NestFieldKind ProjTable TargetMajor ClassRead NestCtx GenRecRun mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The stored facts of a model's environment -/

/-- **What a run reads of an environment past the term in hand**, off a model (the old
`EnvModelM.storedFacts` on values). -/
theorem EnvModelS.storedFacts {env : Env} (m : EnvModelS V env) (hN : NatFacts env) :
    ConLeche.Verify.StoredFacts env where
  wf := m.wf
  natTrio := hN.trio
  recCtors := m.laws.rec_ctors
  tableCtors := fun _ _ hf => by
    obtain ⟨-, -, -, -, cvC, _, hc, -⟩ := m.laws.proj_ok _ _ hf
    rw [hc]; rfl
  boolCtors := by
    have hg : ∀ c, c ∈ ConLeche.natOpNames → (c = ConLeche.natBeqName ∨ c = ConLeche.natBleName) →
        (env.find? c).isSome = true →
        (env.find? ConLeche.boolTrueName).isSome = true ∧
          (env.find? ConLeche.boolFalseName).isSome = true := by
      intro c hmemc hc hs
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨-, -, hb⟩ := ConLeche.natOpGuard_inv (m.laws.nat_ops c hmemc ci hci).1
      obtain ⟨⟨ciT, hT, -⟩, ⟨ciF, hF', -⟩⟩ := hb (by rcases hc with h | h <;> simp [h])
      rw [hT, hF']
      exact ⟨rfl, rfl⟩
    rintro (h | h)
    · exact hg _ (by simp [ConLeche.natOpNames]) (Or.inl rfl) h
    · exact hg _ (by simp [ConLeche.natOpNames]) (Or.inr rfl) h

section Recs

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

omit [SetTheory V] in
/-- A constructor list of the block is a member's, and its constructors are `blkCtor`s. -/
theorem memberCtors_blkCtor {ctorList : List (ConstantVal × Nat)} (h : ctorList ∈ p₁.memberCtors)
    {ct : ConstantVal × Nat} (hct : ct ∈ ctorList) :
    ∃ c j, c < p₁.k ∧ j < (blkMem p₁ c).ctors.length ∧ blkCtor p₁ c j = ct := by
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp h
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hct
  have hbc : blkMem p₁ c = p₁.members[c] :=
    Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))
  refine ⟨c, j, hc, by rw [hbc]; exact hj, ?_⟩
  unfold blkCtor
  rw [hbc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

omit [SetTheory V] in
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

end Recs

end ConLeche.Model
