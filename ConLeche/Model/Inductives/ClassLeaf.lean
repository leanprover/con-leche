module

public import ConLeche.Model.Inductives.ClassArgs
public import ConLeche.Model.Inductives.TargetCallTie
import ConLeche.Model.Inductives.GenOutFit1
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Shift

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole NestFieldKind PosTree ρ₀)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {σ τ : Nat → V} {b d c : Nat}
  {ts : List PosTree} {w : Expr} {k : NestFieldKind}

theorem Stack.fields (S : J.Stack prog σ τ) (hb : J.ctx.hiAt prog.length ≤ b) (as : List V) :
    J.Stack prog (setFs σ b as) (setFs τ b as) where
  param i hi := (setFs_lt as (by unfold NestCtx.hiAt at hb; omega)).trans (S.param i hi)
  agree i hi := by
    by_cases lt : i < b
    · rw [setFs_lt as lt, setFs_lt as lt]; exact S.agree i hi
    by_cases h : i < b + as.length
    · obtain ⟨j, rfl⟩ : ∃ j, i = b + j := ⟨i - b, by omega⟩
      rw [setFs_at as (by omega), setFs_at as (by omega)]
    rw [setFs_ge as (by omega), setFs_ge as (by omega)]
    exact S.agree i hi
  hole i n ho := by
    have lt := Nat.lt_of_lt_of_le (holeQS_lt ho).2 hb
    rw [setFs_lt as lt, setFs_lt as lt]; exact S.hole i n ho

omit [SetTheory V] in
theorem readMatch {i : Nat} {fvs : List Expr} (hi : i ≤ fvs.length)
    {us : List Level} {ds : List Expr} (sc : ∀ x ∈ ds, Expr.WScoped (J.ctx.hiAt prog.length) x)
    (h : J.Matches c us (ds.map (Expr.substFvars (J.ctx.hiAt prog.length + i) d
      (callSubst J.ctx prog fvs)))) : J.Matches c us (readArgs J.ctx prog ds) := by
  unfold Matches at *
  refine (ConLeche.targetClassMatch_congr ?_).trans h
  rw [ConLeche.gk_erasedEqs_iff, readArgs, List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => Expr.eraseFVarTys_eq_iff.mpr ?_
  have hw := (sc x hx).fvarsBelow
  have eq := dom_erasedEq_callSubst (B := d) (prog := prog) (ctx := J.ctx) hi
    (Expr.fvarsBelow_mono (Nat.le_add_right _ i) hw)
  rw [replace_congr (g := ConLeche.nestHoleImg J.ctx prog)
    (fun l hl => by rw [ConLeche.extendF, ite_eq_right (fun h => Nat.not_le_of_lt hl h.1)])
    x hw] at eq
  exact eq

theorem Visit.call {A : Name} {us : List Level} {ds is : List Expr} {n : Nat}
    {grp : List (Name × Expr)} {anc : List NestHole} {kids : List PosTree}
    {L : List (ConLeche.ConstantVal × Nat)} {cty : Expr}
    (visit : J.Visit m (.node prog anc ⟨A, us, ds⟩ grp kids))
    (S : J.Stack prog σ τ) (hc : c < J.K) (hn : (J.major c).ind = A)
    (mem : A ∈ grp.map (·.1))
    (cont : ConLeche.nestContainer J.ctx A = some (ds.length, L))
    (inst : ConLeche.nestInstType (m := ConLeche.CheckM) J.ctx (ConLeche.pureOps .verified)
      env (J.ctx.hiAt prog.length) ⟨A, us, ds⟩ = .ok (n, cty)) (len : is.length = n)
    (wfr : Frame b (Expr.mkAppN (.const A us) (ds ++ is)))
    (ps : FvarsOk m.M J.ψ σ (Expr.mkAppN (.const A us) (ds ++ is)))
    (pt' : FvarsOk m.M J.ψ τ (Expr.mkAppN (.const A us) (ds ++ is)))
    (wd : WellDenotedTy m.M J.ψ σ ρ₀ (Expr.mkAppN (.const A us) (ds ++ is)))
    {y : V} (hy : y ∈ˢ eval m.M J.ψ σ ρ₀ (Expr.mkAppN (.const A us) (ds ++ is)))
    {idx : List V} (hi : J.C.tupOf c idx ∈ˢ J.C.Is J.xs c)
    (hit : ds.length = (J.major c).nPc →
      J.Matches c us (readArgs J.ctx prog ds) ∧ idx = keyVals m.M J.ψ is σ) :
    J.P c (J.C.tupOf c idx) y := by
  have ⟨D, F, sel, I, ih⟩ := visit σ τ S (by
    intro x hx
    have sub : ∀ l ∈ x.fvarLeaves, l ∈ (Expr.mkAppN (.const A us) (ds ++ is)).fvarLeaves :=
      fun _ h => leaves_mkAppN_argS (List.mem_append_left _ hx) h
    exact ⟨fun l h => wfr.2.2 l (sub l h), ps.of_subset sub, pt'.of_subset sub⟩)
  change FrameAt m J.ctx anc us ds grp D at F
  have name : (J.major c).ind ∈ grp.map (·.1) := hn.symm ▸ mem
  have ⟨_, lt, e, ar, _⟩ := sel.identify c hc ((F.grp_iff _).mp name)
  have ⟨matchC, eq⟩ := hit (F.hlenP.trans ar.symm)
  have live := TgtCls.live_of_mem_Is hi
  have atC : J.AtGroup prog us ds grp c := ⟨name, matchC⟩
  have ⟨hd, hv, _⟩ := I.identify c hc live atC
  have em := e.trans hn
  rw [← em] at cont inst wd hy
  have ⟨_, _, il⟩ := contHeadAt F.hD lt F.cov cont inst rfl
  have ⟨fit, _, val⟩ := contLeaf m F.hD lt ((F.cov.block D F.hD).lpsNodup _ lt)
    F.hul F.hlenP (len.trans il) wd
  refine ih fit c hc live atC _ hi y ?_
  change y ∈ˢ app (D.carrier (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ) (J.C.m c))
    (J.C.tupOf c idx)
  change J.C.ψ c = keyLv D J.ψ us at hv
  rw [val] at hy
  rw [TgtCls.tupOf, TgtCls.u, hd, hv, eq]
  exact hy

theorem readLeaf (S : J.Stack prog σ τ)
    (kids : ∀ t ∈ ts, J.Visit m t)
    (leaf : FieldLeaf env J.ctx prog ts w k)
    {i : Nat} {fvs : List Expr} (hi : i ≤ fvs.length) (d : Nat) :
    let b := J.ctx.hiAt prog.length + i
    let sub := Expr.substFvars b d (callSubst J.ctx prog fvs)
    ∃ N us params args, sub w = Expr.mkAppN (.const N us) (params ++ args.map sub) ∧
      (∀ x ∈ args, x ∈ w.getAppArgs ∧ x.nestOcc J.ctx.names J.ctx.nP (J.ctx.hiAt prog.length) = false) ∧
      ∀ c, c < J.K → (J.major c).ind = N → ∀ as : List V,
        Frame (b + as.length) w →
        FvarsOk m.M J.ψ (setFs σ b as) w → FvarsOk m.M J.ψ (setFs τ b as) w →
        WellDenotedTy m.M J.ψ (setFs σ b as) ρ₀ w →
        ∀ y, y ∈ˢ eval m.M J.ψ (setFs σ b as) ρ₀ w →
        ∀ idx, J.C.tupOf c idx ∈ˢ J.C.Is J.xs c →
          (params.length = (J.major c).nPc → J.Matches c us params ∧
            idx = keyVals m.M J.ψ args (setFs σ b as)) → J.P c (J.C.tupOf c idx) y := by
  intro b sub
  have app := Expr.mkAppN_getApp w
  have casesLeaf :
      (∃ v ty, w.getAppFn = .fvar v ty ∧ HoleQ J.ctx prog v w.getAppArgs.length ∧
        ∀ x ∈ w.getAppArgs, x.nestOcc J.ctx.names J.ctx.nP (J.ctx.hiAt prog.length) = false) ∨
      (∃ N us ds args, w = Expr.mkAppN (.const N us) (ds ++ args) ∧
        (∀ x ∈ ds, Expr.WScoped (J.ctx.hiAt prog.length) x) ∧
        (∀ x ∈ args, x ∈ w.getAppArgs ∧ x.nestOcc J.ctx.names J.ctx.nP (J.ctx.hiAt prog.length) = false) ∧
        ∃ grp anc children L cty,
          PosTree.node prog anc ⟨N, us, ds⟩ grp children ∈ ts ∧ N ∈ grp.map (·.1) ∧
          ConLeche.nestContainer J.ctx N = some (ds.length, L) ∧
          ConLeche.nestInstType (m := ConLeche.CheckM) J.ctx (ConLeche.pureOps .verified)
            env (J.ctx.hiAt prog.length) ⟨N, us, ds⟩ = .ok (args.length, cty)) := by
    cases leaf with
    | member _ fn lo hi len occ =>
      refine .inl ⟨_, _, fn, .inl ⟨_, ?_, ?_, len⟩, occ⟩
      · simp only [NestCtx.hiAt] at hi; omega
      · omega
    | progress fn lo _ get len occ =>
      exact .inl ⟨_, _, fn, .inr ⟨_, _, get, by omega, len⟩, occ⟩
    | @nested _ N us nPc nI L cty grp anc children fn _ cont len inst occ sc mem kid =>
      refine .inr ⟨N, us, w.getAppArgs.take nPc, w.getAppArgs.drop nPc, ?_,
        fun x h => (sc x h).2, fun x h => ⟨List.mem_of_mem_drop h, occ x h⟩,
        grp, anc, children, L, cty, kid, mem, ?_, ?_⟩
      · rw [List.take_append_drop, ← fn, app]
      · rw [List.length_take, Nat.min_eq_left (by omega)]; exact cont
      · rw [List.length_drop, len, Nat.add_sub_cancel_left]; exact inst
  rcases casesLeaf with ⟨v, ty, fn, ho, occ⟩ |
      ⟨N, us, ds, args, sp, sc, occ, grp, anc, children, L, cty, kid, mem, cont, inst⟩
  · have ⟨N, us, params, img, slot⟩ := S.hole _ _ ho
    have ⟨lo, lt⟩ := holeQS_lt ho
    rw [fn] at app
    refine ⟨N, us, params, w.getAppArgs, ?_, fun x hx => ⟨hx, occ x hx⟩, ?_⟩
    · conv => lhs; rw [← app]
      unfold sub
      rw [substFvars_mkAppN, Expr.substFvars_fvar_lt (by unfold b; omega),
        callSubst, ite_eq_right (Nat.not_lt_of_le lo), ite_eq_left lt,
        img, Option.getD_some, mkAppN_append_spine]
    intro c hc hn as _ _ _ wd y hy idx hidx hit
    have ⟨matchC, he⟩ := hit (slot.arity c hc hn)
    have ev : eval m.M J.ψ (setFs σ b as) ρ₀ w =
        appList (σ v) (keyVals m.M J.ψ w.getAppArgs (setFs σ b as)) := by
      conv => lhs; rw [← app, eval_mkAppN_appList, eval_fvar, setFs_lt as (by unfold b; omega)]
      rfl
    have ne := wd.2.ne_pt
    rw [ev] at ne hy
    subst idx
    exact slot.use c hc hn matchC _ (List.length_map _) ne y hy hidx
  · refine ⟨N, us, ds.map sub, args, ?_, occ, ?_⟩
    · rw [sp]
      unfold sub
      rw [substFvars_mkAppN, List.map_append, Expr.substFvars]
    intro c hc hn as fr ps pt' wd y hy idx hidx hit
    rw [sp] at fr ps pt' wd hy
    refine Visit.call (kids _ kid) (S.fields (Nat.le_add_right _ i) as)
      hc hn mem cont inst rfl fr ps pt' wd hy hidx ?_
    intro len
    have ⟨matchC, eq⟩ := hit (by rw [List.length_map]; exact len)
    exact ⟨readMatch hi sc matchC, eq⟩

end ConLeche.Model.ClassCalls
