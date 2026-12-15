module

public import ConLeche.Model.Inductives.ClassComparison
public import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.IndFrame

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ScB
  GenRecRun mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]
  {env env₁ envC : Env} {p p₁ : BlockShape} {isRec nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

theorem genRun_comparison (m : EnvModel V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) (hnd : p.memberNames.Nodup)
    (mC : EnvModel V envC) (hext : ∀ n ci, env₁.find? n = some ci → envC.find? n = some ci)
    (hag : AgreeOn env m.M mC.M) (hoffC : OffBase envC mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (hT : ∀ cv ∈ p₁.formers, ScB 0 cv.type)
    {ψ : Name → Nat} {xs : List V} (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    {c : Nat} (hc : c < out.length) :
    ∃ τ, ClassComparison mC.M ψ (prefixVal xs) τ R.ctx.params (p₁.formers.map (·.type))
      p₁.memberNames (p₁.lps.map .param) := by
  let τ := fun i => if i < R.ctx.params.length then prefixVal xs i
    else mC.M (p₁.memberNames.getD (i - R.ctx.params.length) .anonymous) (p₁.lps.map ψ)
  have lt : ∀ i, i < R.ctx.params.length → τ i = prefixVal xs i :=
    fun _ hi => ite_eq_left hi
  have val : ∀ i, τ (R.ctx.params.length + i) =
      mC.M (p₁.memberNames.getD i .anonymous) (p₁.lps.map ψ) := by
    intro i
    simp only [τ, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro i x hx
    have ⟨ty, eq, _⟩ := hg.params i x hx
    exact ⟨ty, eq, lt i (List.getElem?_eq_some_iff.mp hx).1⟩
  · intro n i hi _
    have ⟨hlt, eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    rw [val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      show p₁.memberNames[i] = n by simpa using eq, List.map_map]
    rfl
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · have hw : Expr.WScoped R.ctx.params.length x := by
      rw [(ConLeche.genRun_params R hT).1]
      exact (ConLeche.genRun_params_scb R hT x h).1
    have ⟨cv, _, hcv, hop, _⟩ := ConLeche.genRun_ctx R
    have ⟨bs, pre⟩ := ClassGen.pre_params hg
    have leaf : ∀ l ∈ x.fvarLeaves, l.1 < R.g.pre.length ∧ R.g.pre.getD l.1 default = l.2 ∧
        ScB l.1 l.2 := by
      intro l hl
      have hp : Expr.fvar l.1 l.2 ∈ R.ctx.params := by
        rcases ConLeche.Verify.openPisAtFvars_leaves _ hop l (.inr ⟨x, h, hl⟩) with h0 | h0
        · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar
            (ScB.closed (hT _ (List.mem_of_mem_head? hcv))).1] at h0
          exact nomatch h0
        · exact h0
      have ⟨i, hi⟩ := List.getElem?_of_mem hp
      have ⟨ty, eq, sc⟩ := hg.params i _ hi
      cases l
      cases eq
      have il := (List.getElem?_eq_some_iff.mp hi).1
      rw [pre]
      refine ⟨?_, ?_, sc⟩
      · simp only [List.length_append, List.length_map]
        exact Nat.lt_of_lt_of_le il (Nat.le_add_right _ _)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_map]; exact il),
          List.getElem?_map]
        change (Option.map Expr.fvarTypeD R.ctx.params[_]?).getD default = _
        rw [hi]; rfl
    refine ⟨hw.mono (Nat.le_add_right _ _), fun l hl => (leaf l hl).2.2.2,
      FvarsOk.congr_σ (fun i hi => (lt i hi).symm) hw ?_⟩
    intro l hl
    have ⟨hi, eq, _⟩ := leaf l hl
    rw [prefixVal_eq_setFs, ← eq]
    exact genRun_preWD R mC hoffC hg hc ψ hxs hi
  · simp only [ConLeche.targetHoles, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    have hk : i < p₁.k := by simpa [BlockShape.formers, BlockShape.k] using hi
    have ⟨res, closed, bnd, lv, _⟩ := blockFormer_facts hInd hAt hlps hk
    have ⟨cv, caps, hf, _, hv, hl, _⟩ := blockFormers_hmem m hoff hInd hAt hlps hnd hext hag i hk
    have wd := (blockFormer_sem m hoff hInd hAt hk ψ).1
    have mem := (mC.const_ty _ _ hf (p₁.lps.map ψ)
      (by simp only [ConstantInfo.toConstantVal, hl, List.length_map])).2
    simp only [ConstantInfo.toConstantVal, hl] at mem
    unfold evalS at hv
    rw [hv, eval_congr_φ (assign_map_self ψ p₁.lps) ρ₀ lv] at mem
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, BlockShape.formers, List.getElem?_map,
      blkMem_getElem? hk, Option.map_some, Option.map_some, Option.getD_some]
    have single := Expr.fvarLeaves_eq_nil_of_not_hasFvar closed
    refine ⟨?_, ?_, ?_⟩
    · rw [Expr.WScoped]
      exact ⟨Nat.add_lt_add_left hi _, Expr.WScoped.of_not_hasFvar closed⟩
    · intro l hl
      simp only [Expr.fvarLeaves, single, List.mem_singleton] at hl
      rw [hl]; exact bnd
    · intro l hl
      simp only [Expr.fvarLeaves, single, List.mem_singleton] at hl
      subst l
      dsimp only
      rw [val, eval_fvar_irrel closed τ σ₀, ← eval_congr_M hag ρ₀ res]
      refine ⟨mem, (WD_fvar_irrel closed σ₀ τ ρ₀).mp ((WD_congr_M hag ρ₀ res).mp wd.1), ?_⟩
      rw [eval_fvar_irrel closed τ σ₀, ← eval_congr_M hag ρ₀ res]
      exact wd.2

end ConLeche.Model
