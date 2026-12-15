module

public import ConLeche.Model.Inductives.ClassRoot
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenClsData
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Env.LfpFormer
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenK53Rename

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo BlockShape GenRecRun TargetMajor
  NestCtx NestState NestFieldKind pureOps mkFEnv ρ₀)
open ConLeche.Verify (Res)

universe w

variable {V : Type w} [SetTheory V] {env env₁ envC : Env} {p p₀ : BlockShape} {nb isRec : Bool}
  {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
  {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
  {ψ : Name → Nat} {xs : List V} {DB : LfpDatum V}

theorem genMembers (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (mC : EnvModel V envC) (L : GenBlockLink mC R.g R.rd out.length DB)
    (hg : ConLeche.ClassGenScoped R.g) (nd : DB.names.Nodup) (np : R.g.nP ≤ xs.length)
    (fit : FitsS (DB.params ψ) (xs.take R.g.nP)) (Q : Nat → V → V → Prop) :
    (genCalls R mC DB ψ xs Q).Members DB (xs.take R.g.nP) := by
  let J := genCalls R mC DB ψ xs Q
  have info : ∀ c, J.Member c → J.C.D c = DB ∧ J.C.ψ c = ψ ∧
      J.C.m c = (J.major c).member.getD 0 ∧ J.C.ps c = fun ys => ys.take R.g.nP :=
    fun c h => genClsS_member (g := R.g) (rd := R.rd) (c := c) h
  refine ⟨(mC.lfp_ok _ L.hD).1, fit, ⟨?_⟩, by rw [L.nP]; rfl, nd, ?_, ?_⟩
  · intro c _ _ h
    have ⟨hd, hv, _, hp⟩ := info c h
    exact ⟨hd, hv, congrFun hp xs⟩
  · intro b hb
    rw [eval_mkAppN_appList, eval_const, prefixVal_eq_setFs]
    have lv : (DB.lps.map Level.param).map (Level.eval ψ) = DB.lps.map ψ := by
      simp [List.map_map, Function.comp_def, Level.eval]
    change appList (mC.M (DB.member b) ((DB.lps.map Level.param).map (Level.eval ψ)))
      (R.g.params.map (eval mC.M ψ (setFs ConLeche.σ₀ 0 xs) ρ₀)) = _
    rw [lv, map_params_eval hg np]
    exact mC.former_app_eq L.hD hb fit
  intro c hc hm
  have ⟨_, _, hmc, _⟩ := info c hm
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hm
  have ⟨lt, name, levels, ds, _⟩ := L.mem c hc t ht
  change (genCi R.g R.rd c).member = some t at ht
  have ht' : J.C.m c = t := hmc.trans (by rw [show (J.major c).member = some t from ht]; rfl)
  rw [ht']
  refine ⟨lt, name.symm, (R.cls_nPc _).trans (congrArg List.length ds), ?_⟩
  have ⟨_, _, major, _⟩ := genRun_memberMajor R hg _ _ ht
  have pf : (J.major c).pfvs = R.ctx.params := congrArg TargetMajor.pfvs major
  unfold ClassCalls.Matches
  rw [pf, show (J.major c).ds = R.ctx.params from ds,
    show (J.major c).lvls = DB.lps.map .param from levels]
  refine ConLeche.targetClassMatch_self ?_ (by rw [ConLeche.gk_erasedEqs_iff]; rfl)
  intro x hx
  have ⟨sc, cl⟩ := R.ctx_params_scb hg x hx
  rw [Expr.bvarB_eq, Expr.fvarB_eq, R.ctx_params_length.1, ← R.ctx_params_length.2]
  exact ⟨Nat.eq_zero_of_le_zero (Expr.looseBVarsBounded_iff.mp cl), Expr.fvarsBelow_iff.mp sc.fvarsBelow⟩

theorem genBase (m : EnvModel V env) (m₁ : EnvModel V env₁) (hoff : OffBase env m.M)
    (hag : AgreeOn env m.M m₁.M) (isorts : List (List Level))
    (ind : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (atM : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (run : RootRun env₁ p kinds nfs pos)
    (res : ∀ ms ∈ p.members, Res env₁ ms.cvT.type)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (fit : FitsS ((BlockData.ofRun m.M p isorts).params ψ) xs) :
    ∀ a ∈ R.ctx.params ++ R.holes, Expr.LeavesBounded a ∧ Res env₁ a ∧
      FvarsOk m₁.M ψ (ClassCalls.rootVal (BlockData.ofRun m.M p isorts).toLfp ψ xs
        ((BlockData.ofRun m.M p isorts).toLfp.carrier ψ xs)) a := by
  have ⟨cv, rest, head, op, ctx, holes⟩ := ConLeche.genRun_ctx R
  rw [ctx] at holes
  have ⟨_, _, bounded, leaves⟩ := walkCtx_syntax (p := p)
    (fun ms hm => ⟨run.formerFvar ms hm, run.formerBVar ms hm⟩) head op holes
  simp only [BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at head
  obtain ⟨ms, hm, rfl⟩ := head
  have par := res_openPisAtFvars_fvs _ _ (res ms (List.mem_of_mem_head? hm)) op
  have chk := fun ms (h : ms ∈ p.members) =>
    ConLeche.checkBlockInds_checked ind ms ((blockInds_keeps ind).1 ▸ h)
  have body : ∀ t, t < p.k → ∃ s bs, (blkMem p t).cvT.type.stripPis
      (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧ ∀ ψ, s.eval ψ = p.resSort.eval ψ := by
    intro t ht
    have ⟨s, _, ⟨bs, strip⟩, eq⟩ := blockFormer_run ind ht
    exact ⟨s, bs, strip, eq⟩
  rw [show ms = blkMem p 0 by
    rw [blkMem, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hm]; rfl] at op
  intro a ha
  refine ⟨fun l hl => bounded _ (leaves a ha l hl), ?_,
    basePlaced_holeFrame m m₁ isorts hoff hag chk body (blockFormers_parsFit m hoff ind atM isorts)
      (genRoot R).2.2 op holes ψ fit (lfpTuple_mem _ _ _ _) a ha⟩
  rcases List.mem_append.mp ha with hp | hh
  · exact par _ hp
  obtain ⟨i, cv, ty, hcv, inst, rfl⟩ := ConLeche.nestHoles_mem holes a hh
  have mem : cv ∈ p.members.map (·.cvT) := List.mem_of_getElem? hcv
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp mem
  exact ConLeche.Verify.res_fvar.mpr (ClassCalls.instantiate par (res n hn) inst)

end ConLeche.Model
