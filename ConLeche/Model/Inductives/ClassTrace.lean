module

public import ConLeche.Model.Inductives.ClassUse
public import ConLeche.Model.Inductives.ClassRun
import ConLeche.Model.Inductives.GenCallCrestRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.GenRunFacts
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Shift

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ClassCtor BlockShape TargetMajor
  GenRecRun mkFEnv ρ₀ σ₀ pureOps NestHole NestCtorNf NestState ScB ProgScB)

universe w

variable {V : Type w} [SetTheory V]

namespace ClassCalls

structure Trace (J : ClassCalls V) (tbl : List NestCtorNf)
    (ihd : Nat → Nat → List V → List (GenIh V)) : Prop where
  pre : J.ctx.nP ≤ J.xs.length
  fields : ∀ c, c < J.K → ∀ j, j < J.C.nCt c → ∀ fs : List V,
    fs.length = (J.C.D c).nF (J.C.m c) j →
    ∀ e ∈ tbl, e.ctor = (J.C.D c).ctorName (J.C.m c) j → J.Matches c e.lvls e.ds →
    ∀ q ∈ ihd c j fs, ∃ (i : Nat) (fvs : List Expr) (n : Nat) (W : Expr), i < fs.length ∧ fvs.length = fs.length ∧
      (∀ l, l < fvs.length → ∃ ty, fvs[l]? = some (.fvar (J.xs.length + l) ty)) ∧
      (∀ as, FitsS q.tele as → q.x as = appList (fs.getD i empty) as) ∧
      (∀ bs rest, ConLeche.openPisAtFvars n W (J.xs.length + fs.length) = some (bs, rest) →
        ∀ as, FitsS q.tele as →
          FitsS (openTele J.M J.ψ ρ₀ (setFs σ₀ 0 (J.xs ++ fs))
            (J.xs.length + fs.length) (bs.map Expr.fvarTypeD)) as ∧
          q.is as = keyVals J.M J.ψ (rest.getAppArgs.drop (J.major q.t).nPc)
            (setFs (setFs σ₀ 0 (J.xs ++ fs)) (J.xs.length + fs.length) as)) ∧
      ∃ f, ((ConLeche.targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
        ∀ b s nd, Expr.ErasedEq f (Expr.substFvars b (J.xs.length + fs.length) s nd) →
          J.RecursiveField q.t b (J.xs.length + fs.length) n s nd W

end ClassCalls

variable {env envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
  (R : GenRecRun .verified (mkFEnv env) env (mkFEnv envC) p nb pos block out)

private theorem recorded {c j : Nat} (hc : c < out.length) {x : ClassCtor}
    {ctor : ConstantVal × Nat} (hctor : (genCi R.g R.rd c).ctors[j]? = some ctor)
    (rc : ConLeche.ClassCtorRun .verified envC p (p.formers.map (·.type))
      R.rd R.Ms (genClsOf R.rd c) ctor x)
    {e : NestCtorNf} (he : e ∈ R.st.ctorNfs.toList) (hn : e.ctor = ctor.1.name)
    (hit : ConLeche.targetClassMatch (pureOps .verified) envC p (p.formers.map (·.type))
      (genCi R.g R.rd c).pfvs (genCi R.g R.rd c).lvls (genCi R.g R.rd c).ds
      e.lvls e.ds = .ok true) : e ∈ rc.E := by
  have ⟨len, table⟩ := ConLeche.classesNfs_run R.hMs
  have lt : genClsOf R.rd c < R.Ms₀.length := by
    rw [← len]; exact genRun_cls_lt R (by simpa [ConLeche.tgtRs] using hc)
  have ⟨nfs, hM, hnf⟩ := table _ _ (List.getElem?_eq_getElem lt)
  have eq : genCi R.g R.rd c = { R.Ms₀[genClsOf R.rd c] with nfs := nfs } := by
    change R.Ms.getD _ default = _
    rw [List.getD_eq_getElem?_getD, hM]; rfl
  rw [eq] at hctor hit
  rw [rc.hE, List.getD_eq_getElem?_getD, hM, Option.getD_some]
  exact List.mem_filter.mpr ⟨ConLeche.targetMajorNfs_mem hnf e he
    (List.any_eq_true.mpr ⟨ctor, List.mem_of_getElem? hctor, by simp [hn]⟩) hit, by simp [hn]⟩

theorem genTrace (mC : EnvModel V envC) (DB : LfpDatum V)
    (hg : ConLeche.ClassGenScoped R.g) (tbl : ∀ e ∈ R.st.ctorNfs.toList, ScB p.nP e.ty)
    (names : GenCtorNames R.g) (L : GenBlockLink mC R.g R.rd out.length DB)
    (M : GenMemCtors envC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB (genOutDc mC DB R.g R.rd)
      (genOutMc mC DB R.g R.rd) (genOutCvc mC DB R.g R.rd))
    (ψ : Name → Nat) (xs : List V) (len : xs.length = R.g.pre.length) (Q : Nat → V → V → Prop) :
    (genCalls R mC DB ψ xs Q).Trace R.st.ctorNfs.toList (genIhd mC.M ψ R.g R.rd xs) := by
  have plen : R.g.pre.length = p.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have lo : p.nP ≤ R.g.pre.length := by rw [plen]; exact Nat.le_add_right _ _
  refine ⟨?_, ?_⟩
  · change R.ctx.nP ≤ xs.length
    rw [R.ctx_params_length.2, len]; exact lo
  intro c hc j hj fs hfs e he hname hit q hq
  have hjg := genRun_nCtS R mC M O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]; rfl
  have ⟨ctor, hctor, _, hn, ⟨rc⟩⟩ := R.ctor_at hx
  have ⟨_, _, _, hcn, nf, _⟩ := genRun_ctor_cls R mC L M O ψ hc hctor
  have entry := recorded R hc hctor rc he (hname.trans hcn) hit
  have run := genRuleRunS_of_run R names hc hjg
  have ⟨fvs, res, hop⟩ := run.open_
  have ⟨fl, fv, _⟩ := ScB.openPis hop ((hg.tyD _ _ run.mem).mono lo)
  have fvl : fs.length = (genCtorAt R.g R.rd c j).nF := hfs.trans (hn.trans nf).symm
  have vars : ∀ l, l < fvs.length → ∃ ty, fvs[l]? = some (.fvar (R.g.pre.length + l) ty) := by
    intro l hl
    have ⟨ty, eq, _⟩ := fv _ _ (List.getElem?_eq_getElem hl)
    exact ⟨ty, (List.getElem?_eq_getElem hl).trans (congrArg some eq)⟩
  have ⟨l, ⟨i, t, n⟩, hr, hgi, ht⟩ := genIhd_mem hq
  have hrm := List.mem_of_getElem? hr
  have ⟨hi, kind⟩ := ConLeche.ClassGen.recs_mem (x := genCtorAt R.g R.rd c j)
    (i := i) (t := t) (tele := n) hrm
  have ⟨callee, _⟩ := run.callee _ hrm
  have major : (genCalls R mC DB ψ xs Q).major q.t = R.g.cls.getD t default := by
    change genCi R.g R.rd q.t = _
    rw [genCi, ht, callee]
  have kind' : (genCtorAt R.g R.rd c j).kinds[i - 0]? = some (.recursive t n) := by
    rw [Nat.sub_zero]
    rw [List.getD_eq_getElem?_getD] at kind
    cases h : (genCtorAt R.g R.rd c j).kinds[i]? with
    | none => rw [h] at kind; exact nomatch kind
    | some k => rw [h] at kind; exact congrArg some kind
  have ⟨_, _, _, st, leaf, fn, chk⟩ := ConLeche.classFieldsAgree_at rc.hna kind'
    (Nat.zero_le i) entry
  have pl : (R.g.cls.getD t default).pfvs.length ≤ p.nP + p.k := by
    rw [List.getD_eq_getElem?_getD]
    cases h : R.g.cls[t]? with
    | none => exact Nat.zero_le _
    | some a =>
      obtain ⟨a₀, _, nfs, rfl, ⟨cm⟩⟩ := R.cls_run h
      have eq : a₀.pfvs = R.ctx.params := by cases cm.major <;> rfl
      change a₀.pfvs.length ≤ _
      rw [eq, R.ctx_params_length.1]
      exact Nat.le_add_right _ _
  have hxN : (genCtorAt R.g R.rd c j).tyN = rc.e0.ty := congrArg ClassCtor.tyN rc.hx
  have ⟨ws, tele, body, I, us, vs, ps, f, wsEq, strip, head, ind, fe, cmp, occ, matchC, cl⟩ :=
    ConLeche.k53_rename (fvsR := fvs) rc.hopen
      (fun l hl => vars l (by rw [fl, hn]; exact hl)) (fl.trans hn)
      (Expr.fvarsBelow_mono (Nat.le_add_right _ _) (tbl e he).1.fvarsBelow)
      (by rw [← hxN]; exact Expr.fvarsBelow_mono (Nat.le_add_right _ _) (hg.tyN _ _ run.mem).1.fvarsBelow)
      pl st leaf fn chk
  rw [← hxN] at wsEq
  have stripped : (genW R.g (genCtorAt R.g R.rd c j) i).stripPis n = some (tele, body) := by
    simp only [genW, genFvs, hop, Option.map_some, Option.getD_some, wsEq, strip]
  subst I
  refine ⟨i, fvs, n, genW R.g (genCtorAt R.g R.rd c j) i,
    fvl.symm ▸ hi, fl.trans fvl.symm, ?_, ?_, ?_, f, fe, ?_⟩
  · change ∀ l, l < fvs.length → ∃ ty, fvs[l]? = some (.fvar (xs.length + l) ty)
    rw [len]; exact vars
  · exact fun as fit => genIhdS_x rfl hop len fvl hr hgi as fit.length_eq
  · intro bs rest op as fit
    change ConLeche.openPisAtFvars n _ (xs.length + fs.length) = _ at op
    rw [len, fvl] at op
    have ⟨hf, hv⟩ := genIhd_open hr hgi op
    rw [major]
    simp only [genCalls, len, fvl]
    exact ⟨hf as fit, hv as⟩
  · intro b s nd eq
    refine ⟨?_, tele, body, us, vs, ps, stripped, ?_, ?_, ?_, ?_, cl⟩
    · rw [major]; exact R.cls_nPc t
    · rw [major]; exact head
    · rw [major]
      exact Expr.ErasedEq.trans (Expr.eraseFVarTys_eq_iff.mp cmp.symm) eq
    · rw [major]
      change (Expr.mkAppN _ ps).nestOcc R.ctx.names 0 0 = true
      have ⟨_, _, _, _, ctx, _⟩ := ConLeche.genRun_ctx R
      rw [ctx]; exact occ
    · unfold ClassCalls.Matches
      rw [major]; exact matchC

end ConLeche.Model
