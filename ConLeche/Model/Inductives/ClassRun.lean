module

public import ConLeche.Model.Inductives.ClassFrame
public import ConLeche.Model.Inductives.GenOpenBlk
import ConLeche.Model.Inductives.GenClsData
import ConLeche.Model.Capstone
import ConLeche.Model.Env.LfpFormer
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor
  GenRecRun mkFEnv ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]
  {env envC : Env} {p : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
  (R : GenRecRun .verified (mkFEnv env) env (mkFEnv envC) p nb pos block out)
  (mC : EnvModel V envC) (DB : LfpDatum V)

@[expose] noncomputable def genCalls (ψ : Name → Nat) (xs : List V) (Q : Nat → V → V → Prop) :
    ClassCalls V :=
  ⟨envC, p, R.ctx, mC.M, ψ, out.length, genCi R.g R.rd,
    genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd), xs, Q⟩

variable {R mC DB} {m : EnvModel V env} {ψ : Name → Nat} {xs : List V} {Q : Nat → V → V → Prop}

theorem genSelected (cov : LfpCover mC []) (blocks : mC.lfpBlocks = DB :: m.lfpBlocks)
    (fresh : ∀ A ∈ m.lfpBlocks, ∀ n ∈ A.names, n ∉ DB.names)
    (outside : ∀ A ∈ m.lfpBlocks, ∀ c, c < out.length → (genCi R.g R.rd c).ind ∈ A.names →
      (genCi R.g R.rd c).member = none)
    (O : GenOutLink mC R.g R.rd out.length DB (genOutDc mC DB R.g R.rd)
      (genOutMc mC DB R.g R.rd) (genOutCvc mC DB R.g R.rd))
    (A : LfpDatum V) (ha : A ∈ m.lfpBlocks) (n : Name) (hn : n ∈ A.names) :
    ∃ D ∈ m.lfpBlocks, D.names = A.names ∧ (genCalls R mC DB ψ xs Q).Selected D := by
  have ha' : A ∈ mC.lfpBlocks := by rw [blocks]; exact List.mem_cons_of_mem _ ha
  have ⟨b, hb, hmem⟩ := lfp_mem_names cov ha' hn
  have ⟨cv, caps, hf⟩ := LfpCover.member_find ha' hb
  rw [hmem] at hf
  have ⟨hd, eq, hname⟩ := lfpSel_spec cov DB ha' hn hf
  have prev : lfpSel mC DB n ∈ m.lfpBlocks := by
    rw [blocks] at hd
    exact (List.mem_cons.mp hd).resolve_left fun e => fresh A ha n hn (e ▸ hname)
  refine ⟨_, prev, eq.trans (lfp_names_all cov ha' hn hf).symm, ?_,
    fun b hb _ _ hp => mC.former_app_eq hd hb hp⟩
  intro c hc h
  have hc' : (genCi R.g R.rd c).ind ∈ A.names :=
    (eq.trans (lfp_names_all cov ha' hn hf).symm) ▸ h
  have hm := outside A ha c hc hc'
  have ⟨recC, _, len, _⟩ := O _ hc hm
  have ⟨hD, hv, hi, hp⟩ := genClsS_out (g := R.g) (rd := R.rd) (c := c) (M := mC.M) (ψ := ψ)
    (DB := DB) (Dc := genOutDc mC DB R.g R.rd) (mc := genOutMc mC DB R.g R.rd)
    (cvc := genOutCvc mC DB R.g R.rd) hm
  have select : genOutDc mC DB R.g R.rd c = lfpSel mC DB n := lfpSel_eq_of_mem cov DB ha' hn hc'
  have ⟨_, _, hrd, _⟩ := mC.lfp_ok _ recC.hD
  have ⟨cv', caps', hf', hl, _⟩ := hrd _ recC.hmm
  have ⟨_, hfind⟩ := recC.hfind
  rw [recC.hmem, hfind] at hf'
  cases Option.some.inj hf'
  refine ⟨hD.trans select, ?_, ?_, ?_, ?_, congrFun hp xs⟩
  · rw [← select]; exact hi.symm ▸ recC.hmm
  · rw [← select]; exact hi.symm ▸ recC.hmem
  · rw [← select]; exact (R.cls_nPc _).trans len
  · rw [← select, keyLv, ← hl]; exact hv

theorem genKeys (off : OffBase env m.M) (offC : OffBase envC mC.M) (hag : AgreeOn env m.M mC.M)
    (hg : ConLeche.ClassGenScoped R.g) (hT : ∀ cv ∈ p.formers, ConLeche.ScB 0 cv.type)
    (cov : LfpCover mC []) (blocks : mC.lfpBlocks = DB :: m.lfpBlocks)
    (fresh : ∀ A ∈ m.lfpBlocks, ∀ n ∈ A.names, n ∉ DB.names)
    (L : GenBlockLink mC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB (genOutDc mC DB R.g R.rd)
      (genOutMc mC DB R.g R.rd) (genOutCvc mC DB R.g R.rd))
    (par : ∀ x ∈ R.ctx.params, Expr.LeavesBounded x ∧ FvarsOk m.M ψ (prefixVal xs) x)
    (cmp : ∀ c, c < out.length → ∃ τ, ClassComparison mC.M ψ (prefixVal xs) τ R.ctx.params
      (p.formers.map (·.type)) p.memberNames (p.lps.map .param)) :
    (genCalls R mC DB ψ xs Q).Keys m := by
  have outside : ∀ A ∈ m.lfpBlocks, ∀ c, c < out.length → (genCi R.g R.rd c).ind ∈ A.names →
      (genCi R.g R.rd c).member = none := by
    intro A ha c hc h
    cases he : (genCi R.g R.rd c).member with
    | none => rfl
    | some b =>
      have ⟨hb, eq, _⟩ := L.mem c hc b he
      apply False.elim (fresh A ha _ h ?_)
      rw [eq, LfpDatum.member, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [cov.len DB L.hD]; exact hb), Option.getD_some]
      exact List.getElem_mem _
  have snd := checkSound mC offC ψ
  refine ⟨off, hag, R.ctx_params_scb hg, snd.2.2.2.1, snd.2.2.1,
    genSelected cov blocks fresh outside O, ?_⟩
  intro A ha c hc hn
  have hm := outside A ha c hc hn
  have ⟨hM, hk⟩ := genRun_out_key R hc hm
  refine ⟨hk, ?_, ?_⟩
  · intro x hx
    have sc := hg.ds (genClsOf R.rd c) x hx
    have pl := ConLeche.genRun_out_leaves R hT hM hm x hx
    refine ⟨⟨sc.1, sc.2, fun l hl => ?_⟩, fun l hl => ?_⟩
    · exact (par _ (pl l hl)).1 l (by simp [Expr.fvarLeaves])
    · exact (par _ (pl l hl)).2 l (by simp [Expr.fvarLeaves])
  · have ⟨M₀, key, nfs, eq, ⟨C⟩⟩ := R.cls_run hM
    have hp : M₀.pfvs = R.ctx.params := by cases C.major <;> rfl
    have he : ((genCalls R mC DB ψ xs Q).major c).pfvs = R.ctx.params := by
      change (genCi R.g R.rd c).pfvs = _
      rw [eq]; exact hp
    rw [he]
    exact cmp c hc

end ConLeche.Model
