module

public import ConLeche.Model.Inductives.ClassTrace
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Semantics.EvalClose

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole NestFieldKind PosTree ProgScB NestCtorNf ρ₀ σ₀)
open ConLeche.Verify (Res)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {σ τ : Nat → V} {fs : List V} {i : Nat} {fvs : List Expr}

theorem Stack.substitution (K : J.Keys m) (S : J.Stack prog σ τ) (sc : ProgScB J.ctx prog)
    (pre : J.ctx.nP ≤ J.xs.length) (hi : i < fs.length) (len : fvs.length = fs.length)
    (vars : ∀ l, l < fvs.length → ∃ ty, fvs[l]? = some (.fvar (J.xs.length + l) ty)) :
    J.Substitution m prog (J.ctx.hiAt prog.length + i) (J.xs.length + fs.length)
      (callSubst J.ctx prog fvs) (setFs σ (J.ctx.hiAt prog.length) (fs.take i))
      (setFs σ₀ 0 (J.xs ++ fs)) := by
  let d := J.ctx.hiAt prog.length
  have scope : ∀ v, v < d + i → (callSubst J.ctx prog fvs v).fvarsBelow (J.xs.length + fs.length) ∧
      (callSubst J.ctx prog fvs v).looseBVarsBounded 0 = true := by
    intro v hv
    unfold callSubst
    split
    · exact ⟨by simp only [Expr.fvarsBelow]; omega, rfl⟩
    split
    · rename_i hp hh
      have ⟨x, hx⟩ := ConLeche.nestHoleImg_hole (prog := prog) (Nat.le_of_not_lt hp) hh
      rw [hx, Option.getD_some]
      have h := (ConLeche.nestHoleImg_scb K.par prog sc).1 v x hx
      exact ⟨(h.mono (show J.ctx.nP ≤ J.xs.length + fs.length by omega)).1.fvarsBelow, h.2⟩
    have ⟨ty, he⟩ := vars (v - d) (by omega)
    rw [he, Option.getD_some]
    exact ⟨by simp only [Expr.fvarsBelow]; omega, rfl⟩
  refine ⟨K.agree, fun v hv => (scope v hv).1, fun v hv => (scope v hv).2, ?_⟩
  intro v hv free
  rw [setFs_append, Nat.zero_add]
  unfold callSubst
  by_cases hp : v < J.ctx.nP
  · rw [ite_eq_left hp, eval_fvar, setFs_lt fs (Nat.lt_of_lt_of_le hp pre),
      setFs_lt (fs.take i) (by unfold NestCtx.hiAt; omega), S.param v hp, prefixVal_eq_setFs]
    simp [Expr.nestOcc]
  have ge : d ≤ v := by omega
  obtain ⟨l, rfl⟩ : ∃ l, v = d + l := ⟨v - d, by omega⟩
  have ⟨ty, he⟩ := vars l (by omega)
  rw [ite_eq_right hp, ite_eq_right (Nat.not_lt.mpr ge), Nat.add_sub_cancel_left, he,
    Option.getD_some, eval_fvar, setFs_at fs (by omega),
    setFs_at (fs.take i) (by rw [List.length_take]; omega)]
  simp [Expr.nestOcc, List.getD_eq_getElem?_getD, show l < i by omega]


variable {ts : List PosTree} {crest cur : Expr} {ks : List NestFieldKind} {nds : List Expr}
  {tbl : List NestCtorNf} {ihd : Nat → Nat → List V → List (GenIh V)} {c j : Nat}

theorem Trace.constructor (T : J.Trace tbl ihd) (K : J.Keys m)
    (S : J.Stack prog σ τ) (sc : ProgScB J.ctx prog)
    (hc : c < J.K) (hj : j < J.C.nCt c) (len : fs.length = (J.C.D c).nF (J.C.m c) j)
    {e : NestCtorNf} (he : e ∈ tbl) (hn : e.ctor = (J.C.D c).ctorName (J.C.m c) j)
    (hit : J.Matches c e.lvls e.ds)
    (ty : e.ty = (ConLeche.closeTelescope nds (J.ctx.hiAt prog.length) cur).replaceFVars
      (ConLeche.nestHoleImg J.ctx prog))
    (walk : WalkTele.{w} env J.ctx prog ts (J.ctx.hiAt prog.length) fs.length crest ks nds cur)
    (fr : Frame (J.ctx.hiAt prog.length) crest) (res : Res env crest) (wr : PreservesRes env)
    (kids : ∀ t ∈ ts, (∀ x ∈ t.key.ds, Res env x) → J.Visit m t)
    {P : (Nat → V) → Prop} (dom : FrameDom m.M J.ψ P crest)
    (read : ∀ l, l < fs.length →
      chainS m.M J.ψ crest (J.ctx.hiAt prog.length) P l
        (setFs σ (J.ctx.hiAt prog.length) (fs.take l)) ∧
      chainS m.M J.ψ crest (J.ctx.hiAt prog.length) P l
        (setFs τ (J.ctx.hiAt prog.length) (fs.take l)) ∧
      fs.getD l empty ∈ˢ evalF m.M J.ψ (openDomE crest (J.ctx.hiAt prog.length) l)
        (setFs σ (J.ctx.hiAt prog.length) (fs.take l))) :
    ∀ q ∈ ihd c j fs, ∀ bs, FitsS q.tele bs →
      InTup J.K (J.C.Is J.xs) (J.C.Cr J.xs) (q.t, J.C.tupOf q.t (q.is bs), q.x bs) →
      J.P q.t (J.C.tupOf q.t (q.is bs)) (q.x bs) := by
  intro q hq bs fit tup
  have ⟨l, vs, n, W, hl, vl, vars, x, op, f, fe, rf⟩ := T.fields c hc j hj fs len e he hn hit q hq
  have ⟨k, nd, us, _, hnd, sub, field, scope, fieldDom⟩ := walk.get l hl
  have ⟨_, rn, child⟩ := walk.resolve wr res
  have ⟨frl, doml⟩ := fieldDom fr dom
  have ⟨ps, pt, hx⟩ := read l hl
  have vl' : l ≤ vs.length := by omega
  have eq : f = nd.replaceFVars (ConLeche.extendF (ConLeche.nestHoleImg J.ctx prog)
      (J.ctx.hiAt prog.length) (vs.take l)) := by
    rw [ty] at fe
    cases hop : ConLeche.targetPiDomsWith vs _ with
    | none => rw [hop] at fe; exact nomatch fe
    | some doms =>
      rw [hop, Option.getD_some] at fe
      have ⟨rc, closed⟩ := walk.scope m.wf (Nat.le_refl _) ⟨fr.1, fr.2.1⟩
      have vc : ∀ x ∈ vs, x.looseBVarsBounded 0 = true := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ha
        have ⟨_, heq⟩ := vars b hb
        rw [Option.some.inj ((List.getElem?_eq_getElem hb).symm.trans heq)]
        rfl
      have ⟨a, ha, eq⟩ := ConLeche.targetPiDomsWith_close nds _ cur _
        vs doms (fun _ h => ConLeche.nestHoleImg_ge h)
        (fun i y h => ((ConLeche.nestHoleImg_scb K.par prog sc).1 i y h).2)
        vc closed rc (by rw [walk.length, vl]; exact Nat.le_refl _) hop _ _ fe
      rw [Option.some.inj (ha.symm.trans hnd)] at eq
      exact eq
  have scnd := (field.scope m.wf (Nat.le_add_right _ l) (scope ⟨fr.1, fr.2.1⟩)).1.1.fvarsBelow
  have recField := rf _ _ _ (eq ▸ dom_erasedEq_callSubst vl' scnd)
  rw [x bs fit]
  refine recField.apply K (S.fields (Nat.le_refl _) (fs.take l)) (S.substitution K sc T.pre hl vl vars)
    vl' (fun t ht => kids t (sub t ht) (child t (sub t ht))) field
    (RNF.of_constsResolve (rn _ (List.mem_of_getElem? hnd))) frl ?_ tup.1 hx
    (fun a r h => op a r h bs fit) tup.2.1
  intro v hv
  rcases hv with rfl | rfl
  · exact doml _ ps
  · exact doml _ pt

end ConLeche.Model.ClassCalls
