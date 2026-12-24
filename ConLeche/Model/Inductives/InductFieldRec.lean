module

public import ConLeche.Model.Inductives.InductLeaf
import ConLeche.Model.Inductives.WalkTele
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Shift
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The recursive calls of a matched constructor land

The recursor check and the positivity walk, joined at one constructor.  At a call decoded as a
constructor of a class that matches the frame's key, the recursor check has the walk's normal form
of that constructor (`recordFor`) and, for each recursive field, a domain in it that it accepts
(`classFieldsAgree_targetK53`, `fieldReadback`).  `fieldRecRead` combines these with the walk's
reading of the constructor's telescope (`walkTele`) and places each recursive call (`FieldDest`, by
`fieldDestination`).  `VisitData.field` (`Visit.lean`) applies it at every constructor of every
frame.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂}
  {M : Name → List Nat → V} {ls : List Nat} {xs fs ys : List V}
  {prog : List NestHole} {ts : List PosTree} {σ τ : Nat → V}
  {r : RecField V I.gen.Ms.length fs} {e cur : Expr} {nds ds : List Expr}
  {kinds : List NestFieldKind} {n j : Nat} {us : List Level} {cv : ConstantVal}
  {c : Fin I.gen.Ms.length} {a : Call V I.gen.Ms.length}

/-- The normal forms the walk records for a framed telescope have no loose bound variables. -/
theorem walkBound (wf : EnvWF I.E) (claims : HarvestClaims lim I.E (I.heads M) (I.recAssign ls))
    {j : Nat} (tele : PosD (pureOps (.verified lim)) I.E I.gen.ctx
      (.tele prog (I.gen.ctx.hiAt prog.length) n j e kinds nds cur) ts)
    (fr : Frame (I.gen.ctx.hiAt prog.length + j) e) :
    (∀ a ∈ nds, a.looseBVarsBounded 0 = true) ∧ cur.looseBVarsBounded 0 = true := by
  induction n generalizing j e kinds nds ts with
  | zero => cases tele; exact ⟨by simp, fr.2.1⟩
  | succ n ih =>
    cases tele with
    | @teleCons _ _ _ _ _ _ _ _ _ _ _ _ _ dom tail =>
      have ⟨fa, wb, bb, lb, _, _⟩ := Rules.Frame.binder (.inr rfl) fr
      have read := fieldRead wf claims dom fa
      have ⟨nd, out⟩ := ih tail (by
        rw [← Nat.add_assoc]; exact Rules.Frame.open fa wb bb lb)
      refine ⟨List.forall_mem_cons.mpr ⟨?_, nd⟩, out⟩
      cases read with
      | intro _ _ bs body =>
        exact (ScB.of_closeTelescope (fun i a ha => ⟨(bs i a ha).1, (bs i a ha).2.1⟩)
          ⟨body.1, body.2.1⟩).2

/-- **A matched constructor's recursive calls land**: when `a` decodes as constructor `j` with
fields `fs` that fit the constructor's walked telescope `e` at both `σ` and `τ`, and the
class matches the frame's key, every fitting call of a recursive field of the decoding has a
`FieldDest`. -/
theorem fieldRecRead
    (scope : ClassGenScoped I.gen.g) (wf : EnvWF I.E)
    (claims : HarvestClaims lim I.E (I.heads M) (I.recAssign ls))
    (rb : I.InductReadback M ls xs prog τ) (sc : ProgScB I.gen.ctx prog)
    (tele : PosD (pureOps (.verified lim)) I.E I.gen.ctx
      (.tele prog (I.gen.ctx.hiAt prog.length) n 0 e kinds nds cur) ts)
    (rec : nestCtorNf I.gen.ctx prog (I.gen.ctx.hiAt prog.length) us ds cv nds cur ∈ I.gen.st.ctorNfs.toList)
    (matchC : I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))) a.cls)
    (branch : I.Branch M ls xs a j fs)
    (name : ∃ b : Fin (I.branches a.cls).length, b.val = j ∧
      ((I.branches a.cls).get b).cv.name = cv.name)
    (field : r ∈ (I.algebra M ls xs).fields a.cls j fs) (fit : FitsS r.args ys)
    (valid : (I.algebra M ls xs).Valid (r.call ys))
    (fr : Frame (I.gen.ctx.hiAt prog.length) e)
    (oks : FvarsOk (I.heads M) (I.recAssign ls) σ e)
    (okt : FvarsOk (I.heads M) (I.recAssign ls) τ e)
    (wds : WellDenotedTy (I.heads M) (I.recAssign ls) σ ρ₀ e)
    (wdt : WellDenotedTy (I.heads M) (I.recAssign ls) τ ρ₀ e)
    (small : FitsS (evalTele (I.heads M) (I.recAssign ls) σ n ρ₀ e) fs)
    (full : FitsS (evalTele (I.heads M) (I.recAssign ls) τ n ρ₀ e) fs)
    (ag : ∀ i, ¬ (I.gen.ctx.nP ≤ i ∧ i < I.gen.ctx.hiAt prog.length) → σ i = τ i)
    (holeArity : ∀ i us ds c,
      nestHoleImg I.gen.ctx prog i = some (Expr.mkAppN (.const (I.row c).ind us) ds) →
      ds.length = (I.row c).nPc)
    (nestArity : ∀ n np cs c, (I.row c).ind = n → I.gen.ctx.names.contains n = false →
      nestContainer I.gen.ctx n = some (np, cs) → np = (I.row c).nPc) :
    FieldDest lim I (I.heads M) (I.recAssign ls) prog ts σ τ (r.call ys) := by
  cases branch with
  | intro c j fs hf =>
    let z := (I.branches c).get j
    have ⟨j', pos, hname⟩ := name
    have same : j' = j := Fin.ext pos
    subst j'
    have zlen : fs.length = z.nF := hf.length_eq
    let p := I.gen.ctx.hiAt prog.length
    let q := I.p.nP + I.p.k
    have np : I.gen.ctx.nP = I.p.nP := by rw [I.rootCtx.1]; rfl
    have scp : ∀ a ∈ I.gen.ctx.params, ScB I.gen.ctx.nP a := by rw [np]; exact I.rootParams
    have rd : ∀ i v, nestHoleImg I.gen.ctx prog i = some v → ScB I.gen.ctx.nP v :=
      (nestHoleImg_scb scp prog sc).1
    have lo : I.gen.ctx.nP ≤ p := by simp only [p, NestCtx.hiAt]; omega
    have qb : q ≤ p := by
      change I.p.nP + I.p.k ≤ I.gen.ctx.hiAt prog.length
      rw [← I.rootHi]
      simp only [NestCtx.hiAt]
      omega
    simp only [algebra, j.isLt, ↓reduceDIte] at field
    have ⟨⟨i, t, k⟩, calls, eqR⟩ := List.mem_filterMap.mp field
    have hr := calls
    change (i, t, k) ∈ z.calls at hr
    rw [z.calls_eq] at hr
    have ⟨hi, kind⟩ := ClassGen.recs_mem hr
    have il : i < fs.length := zlen.symm ▸ hi
    have ht : t < I.gen.Ms.length := by
      by_cases yes : t < I.gen.Ms.length
      · exact yes
      simp [recField, il, yes] at eqR
    have ks : z.kinds[i]? = some (.recursive t k) := by
      rw [List.getD_eq_getElem?_getD] at kind
      cases atI : z.kinds[i]? with
      | none => simp [atI] at kind
      | some q => simpa [atI] using congrArg some kind
    have atCtor := I.branchAt c j
    have atBranch : (I.branches c)[j.val]? = some z := List.getElem?_eq_getElem j.isLt
    have ⟨R⟩ := classCtorOf_run (classCtorsOf_getElem (I.branchRun c) atCtor atBranch)
    have entry := recordFor c j R rec hname.symm matchC
    have ⟨doms, leaf, f, strip, good, slot, agree⟩ := classFieldsAgree_targetK53 R.hna
      (j := i) ks entry
    simp only [Nat.zero_add] at slot strip
    have openN : openPisAtFvars z.nF z.tyN q = some (R.fvs, R.o) := by
      rw [congrArg ClassCtor.tyN R.hx]
      exact R.hopen
    have rwc : I.gen.Ms.getD t default = I.row ⟨t, ht⟩ := I.rowEq ⟨t, ht⟩
    change classLeafAt (I.gen.Ms.getD t default) leaf = true at good
    change targetK53 (pureOps (.verified lim)) I.headEnv I.p (I.p.formers.map (·.type))
      (I.gen.Ms.getD t default) doms leaf f = .ok true at agree
    rw [rwc] at good agree
    have zs : z ∈ I.gen.g.ctors.getD c [] := by rw [I.branchList]; exact List.getElem_mem _
    have ⟨r', res, lvls, eq, ri, rt, rk, sf, hres, hhead, occurs, matchD, fitD, idx⟩ :=
      fieldReadback (M := M) (ls := ls) (xs := xs) openN (scope.tyN _ _ zs) zlen hi ht strip good agree
    have er : r' = r := Option.some.inj (eq.symm.trans eqR)
    subst r'
    have eqcls : (⟨t, ht⟩ : Fin I.gen.Ms.length) = r.cls := Fin.ext rt.symm
    rw [eqcls] at hhead occurs matchD idx
    have ⟨nd0, tested, hs⟩ : ∃ nd0, targetPiDomsWith R.fvs
        (nestCtorNf I.gen.ctx prog p us ds cv nds cur).ty = some nd0 ∧ nd0[i]? = some f := by
      cases run : targetPiDomsWith R.fvs (nestCtorNf I.gen.ctx prog p us ds cv nds cur).ty with
      | none => rw [run] at slot; exact nomatch slot
      | some ts =>
        rw [run] at slot
        exact ⟨ts, rfl, slot⟩
    have len : R.fvs.length = n := (Verify.openPisAtFvars_length _ openN).trans
      (zlen.symm.trans small.length_eq)
    have hframe : Frame (p + 0) e := by rwa [Nat.add_zero]
    have ⟨ndBd, curBd⟩ := walkBound wf claims tele hframe
    have ⟨nd, hn, shape⟩ := targetPiDomsWith_close nds p cur
      (nestHoleImg I.gen.ctx prog) R.fvs nd0 (fun _ h => nestHoleImg_ge h)
      (fun i v h => (rd i v h).2)
      (fun v hv => by
        have ⟨i, hi⟩ := List.getElem?_of_mem hv
        have ⟨A, h⟩ := openPisAtFvars_index _ _ _ openN i v hi
        rw [h]; rfl)
      ndBd curBd (by rw [len, (posD_tele_length tele).1]; exact Nat.le_refl _) tested i f hs
    have inN : i < n := small.length_eq ▸ il
    have ⟨a, l, nd', us', _, hit, sub, data, atVal⟩ := walkTele wf claims tele hframe inN
    have eq := Option.some.inj (hit.symm.trans hn)
    subst nd'
    simp only [Nat.add_zero] at data atVal
    have ⟨sok, swd, sm⟩ := atVal oks wds small
    have ⟨tok, twd, _⟩ := atVal okt wdt full
    let g := extendF (nestHoleImg I.gen.ctx prog) p (R.fvs.take i)
    have forget : ∀ l, l < p → g l = nestHoleImg I.gen.ctx prog l := fun l h => ite_eq_right (by omega)
    have stop : ∀ l, p + i ≤ l → g l = none := by
      intro l hl
      have take : (R.fvs.take i).length = i := by rw [List.length_take, len, Nat.min_eq_left (Nat.le_of_lt inN)]
      unfold g extendF
      rw [take, ite_eq_right (by omega)]
      exact nestHoleImg_ge (by omega)
    have desc : ∀ l x, g l = some x →
        ScB (p + i) x ∧ (¬ (I.gen.ctx.nP ≤ l ∧ l < p) → x.nestOcc I.gen.ctx.names 0 0 = false) := by
      intro l x h
      unfold g extendF at h
      split at h
      · rename_i hh
        have lt : l - p < (R.fvs.take i).length := by omega
        rw [List.getElem?_eq_getElem lt, List.getElem_take] at h
        rw [List.length_take] at lt
        have hx : R.fvs[l - p]? = some x := by rw [List.getElem?_eq_getElem (by omega), h]
        have ⟨A, h', s⟩ := (ScB.openPis openN
          ((scope.tyN _ _ zs).mono (Nat.le_add_right _ _))).2.1 _ _ hx
        rw [h']
        exact ⟨ScB.fvar (by omega) s, by simp [Expr.nestOcc]⟩
      · refine ⟨(rd l x h).mono (by omega), fun no => ?_⟩
        by_cases low : l < I.gen.ctx.nP
        · rw [nestHoleImg_lt_nP low] at h; exact nomatch h
        rw [nestHoleImg_ge (by omega)] at h
        exact nomatch h
    have prefixRead := eval_extendF (q := q) (vs := R.fvs) (i := i) (σ := τ)
      (M := I.heads M) (ψ := I.recAssign ls) (τ := setFs σ₀ 0 xs) (g := nestHoleImg I.gen.ctx prog)
      (fun i A h => rb.slot i h A) (fun i v h => openPisAtFvars_index _ _ _ openN i v h)
      (small.length_eq.trans len.symm) (by omega)
      (fun j v h => Expr.WScoped.mono (by omega) (rd j v h).1)
      (fun j lt none => by
        have low : j < I.gen.ctx.nP := by
          by_cases low : j < I.gen.ctx.nP
          · exact low
          have ⟨v, hv⟩ := nestHoleImg_hole (Nat.le_of_not_lt low) lt
          rw [none] at hv
          exact nomatch hv
        omega)
    have step : ∀ l, ¬ (I.gen.ctx.nP ≤ l ∧ l < p) → setFs σ p (fs.take i) l = setFs τ p (fs.take i) l := by
      intro l h
      by_cases lt : l < p
      · rw [setFs_lt _ lt, setFs_lt _ lt, ag _ h]
      by_cases ge : p + (fs.take i).length ≤ l
      · rw [setFs_ge _ ge, setFs_ge _ ge, ag _ h]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
      rw [setFs_at _ (by omega), setFs_at _ (by omega)]
    have value : fs.get r.slot = fs.getD i empty :=
      (getD_eq_getElem_of_lt r.slot.isLt empty).symm.trans (congrArg (fun i => fs.getD i empty) ri)
    rw [← value] at sm
    have v := fieldDestination fit rk data (by omega) shape sf hres hhead
      (by rw [I.rootCtx.1]; exact occurs) matchD fitD (idx ys fit) stop
      (fun i x h => ⟨(desc i x h).1.1, (desc i x h).1.2⟩) (fun i x g h => (desc i x h).2 g) forget
      prefixRead step (fun _ lt => setFs_lt _ lt) (fun _ lt => setFs_lt _ lt)
      sok tok swd twd sm valid holeArity nestArity
    cases v with
    | hole adm hm himg matched => exact .hole adm hm himg matched
    | nested tree hn ha walk a b c d e f g h i => exact .nested (sub _ tree) hn ha walk a b c d e f g h i

end ConLeche.Model.IndSig lim
