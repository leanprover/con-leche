module

public import ConLeche.Model.Inductives.GenWalkBlkRun
public import ConLeche.Model.Inductives.GenBlockFields
public import ConLeche.Model.Inductives.GenWOutRun
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.GenNodeFacts

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  NestFieldKind ProjTable TargetMajor ClassRead NestCtx GenRecRun mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The post-recursor environment from the run -/

omit [SetTheory V] in
/-- **The stage's check from its run record** (`GenRecRun.toStage` folded back into
`genRecCheck`). -/
theorem genRun_check {fe₁ : ConLeche.FEnv} {env₁ : Env} {fe : ConLeche.FEnv} {p : BlockShape}
    {nb : Bool} {pos : ConLeche.NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified fe₁ env₁ fe p nb pos block out) :
    ConLeche.genRecCheck (pureOps .verified) fe p nb R.ctx.params R.st.ctorNfs.toList R.rd R.Ms₀
      block = .ok out := by
  have hpins := R.pins
  have hcvRis := R.hcvRis
  have hk := R.hk
  have helim := R.helim
  have hMs := R.hMs
  have hctors := R.hctors
  have hminors := R.hminors
  have hformer := R.hformer
  have hpre := R.hpre
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  unfold ConLeche.genRecCheck
  simp only [ConLeche.genRecGen] at hpre hcvGs hrules
  simp only [bind, Except.bind, hpins, hcvRis, hk, helim, hMs, hctors, hminors, hformer,
    ConLeche.unwrapOr, hpre, hcvGs, hrules, pure, Except.pure,
    ↓reduceIte, beq_self_eq_true, Bool.false_eq_true]

omit [SetTheory V] in
/-- **The generated recursors' environment is well formed, from the run** (`blockRecsWF` at the
run record). -/
theorem genRun_recsWF {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (hwfC : ConLeche.EnvWF envC)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out) :
    ConLeche.EnvWF (ConLeche.consBlockRecsT p 0 out envC) := by
  have hMs : ∀ M ∈ R.Ms₀, ConLeche.ClassOutParams p.nP M := by
    intro M hM
    obtain ⟨hlenK, hallK⟩ := R.majors
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
    obtain ⟨key, hkey⟩ : ∃ key, R.keys[i]? = some key := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨M', hM', ⟨CR⟩⟩ := hallK i key hkey
    obtain rfl := Option.some.inj (hi.symm.trans hM')
    cases CR.major with
    | member => intro h; exact nomatch h
    | outside I us nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc => exact fun _ => ⟨hdsLen, hdsSc⟩
  exact ConLeche.Cached.genRecCheck_recsWF hwfC (genRun_check R) R.ctx_params_length.1 hMs

end ConLeche.Model
