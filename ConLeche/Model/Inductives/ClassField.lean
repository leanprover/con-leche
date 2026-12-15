module

public import ConLeche.Model.Inductives.ClassCalls
public import ConLeche.Verify.Inductives.GenWalkSyn
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Model.Inductives.GenOutFit1
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.IndFrame

public section

namespace ConLeche.Model.ClassCalls
open ConLeche (Name Level Expr openPisAtFvars closeTelescope ErasedEqs)
open ConLeche.SetTheory SetTheory

universe w

variable {V : Type w} {J : ClassCalls V} {c b d n : Nat} {W nd : Expr} {s : Nat → Expr}

structure RecursiveField (J : ClassCalls V) (c b d n : Nat) (s : Nat → Expr) (nd W : Expr) : Prop where
  arity : (J.major c).nPc = (J.major c).ds.length
  entry : ∃ tele leaf us vs ps, W.stripPis n = some (tele, leaf) ∧
    leaf.getAppFn = .const (J.major c).ind us ∧
    Expr.ErasedEq (Expr.mkPisOf tele (Expr.mkAppN (.const (J.major c).ind vs)
      (ps ++ leaf.getAppArgs.drop (J.major c).nPc))) (Expr.substFvars b d s nd) ∧
    (Expr.mkAppN (.const (J.major c).ind vs) ps).nestOcc J.ctx.names 0 0 = true ∧
    J.Matches c vs ps ∧ ∀ x ∈ ps, x.looseBVarsBounded 0 = true

private theorem mapSpine {G : Expr → Expr} (h : ∀ f a, G (.app f a) = .app (G f) (G a))
    (as : List Expr) (f : Expr) : G (Expr.mkAppN f as) = Expr.mkAppN (G f) (as.map G) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => rw [Expr.mkAppN, ih, h]; rfl

theorem RecursiveField.read {bs : List Expr} {w : Expr}
    (R : J.RecursiveField c b d n s (closeTelescope bs b w) W)
    (scope : ∀ i, i < b → (s i).fvarsBelow d)
    (closed : ∀ i, i < b → (s i).looseBVarsBounded 0 = true)
    (dom : ∀ x ∈ bs, x.looseBVarsBounded 0 = true) (body : w.looseBVarsBounded 0 = true)
    {N : Name} {ls : List Level} {params args : List Expr}
    (spine : Expr.substFvars b d s w = Expr.mkAppN (.const N ls) (params ++ args)) :
    (J.major c).ind = N ∧
    ∃ xs rest, openPisAtFvars n W d = some (xs, rest) ∧
      ErasedEqs (xs.map Expr.fvarTypeD) (bs.map (Expr.substFvars b d s)) ∧
      (params.length = (J.major c).nPc → J.Matches c ls params ∧
        ErasedEqs (rest.getAppArgs.drop (J.major c).nPc) args) := by
  have ⟨tele, leaf, us, vs, ps, strip, head, cmp, _, hit, cl⟩ := R.entry
  have ⟨eq, tl⟩ := ConLeche.gk_stripPis_eq_mkPisOf strip
  rw [Expr.substFvars_closeTelescope scope _ _ _ (Nat.le_refl b), Nat.sub_self, Nat.zero_add]
    at cmp
  have bl := Expr.piArity_erasedEq cmp
  rw [Expr.piArity_mkPisOf, Expr.piArity_closeTelescope, spine, Expr.piArity_mkAppN _ _ rfl,
    Expr.piArity_mkAppN _ _ rfl, Nat.add_zero, Nat.add_zero, List.length_map, tl] at bl
  have ⟨xs, r, op, er, domains⟩ := open_of_erasedEq_closeTelescope _ _ _ _
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact Expr.looseBVarsBounded_substFvars closed a 0 (dom a ha))
    (Expr.looseBVarsBounded_substFvars closed w 0 body) cmp
  rw [List.length_map, ← bl] at op
  have ⟨G, app, con, fixed, gr, op'⟩ :=
    Expr.openPis_mkPisOf_swap n tele tl d _ leaf xs r op
  rw [gr, mapSpine app, con, spine, List.map_append,
    show ps.map G = ps by
      conv => rhs; rw [← List.map_id ps]
      exact List.map_congr_left fun x hx => fixed x (cl x hx)] at er
  have names := (erasedEq_getApp _ _ er).1
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at names
  have ⟨name, lv⟩ : (J.major c).ind = N ∧ vs = ls := by
    simpa [Expr.getAppFn, Expr.ErasedEq] using names
  have argsEq := congrArg Expr.getAppArgs (Expr.eraseFVarTys_eq_iff.mpr er)
  simp only [Expr.eraseFVarTys_getAppArgs, Expr.getAppArgs_mkAppN, Expr.getAppArgs,
    List.nil_append, List.map_append] at argsEq
  refine ⟨name, xs, G leaf, eq.symm ▸ op', ?_, ?_⟩
  · rw [ConLeche.gk_erasedEqs_iff]
    apply List.ext_getElem
    · simp only [List.length_map, ConLeche.Verify.openPisAtFvars_length _ op, bl]
    intro i hi hj
    simp only [List.length_map] at hi hj
    rw [List.getElem_map, List.getElem_map, List.getElem_map]
    exact Expr.eraseFVarTys_eq_iff.mpr (domains i _ _ (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem (by rw [List.length_map]; exact hj)))
  intro len
  have plen := (ConLeche.targetParamsDefEq_true (ConLeche.targetClassMatch_true hit).2).1
  have ⟨pars, indices⟩ := List.append_inj argsEq (by rw [List.length_map, List.length_map,
    len, R.arity, plen])
  constructor
  · unfold Matches
    rw [← ConLeche.targetClassMatch_congr (ConLeche.gk_erasedEqs_iff.mpr pars), ← lv]
    exact hit
  · have hf : leaf = Expr.mkAppN (.const (J.major c).ind us) leaf.getAppArgs :=
      by rw [← head, Expr.mkAppN_getApp]
    rw [ConLeche.gk_erasedEqs_iff, hf, mapSpine app, con, Expr.getAppArgs_mkAppN,
      show (Expr.const (J.major c).ind us).getAppArgs = [] from rfl, List.nil_append, ← List.map_drop]
    exact indices

theorem RecursiveField.occurs {hi : Nat} (R : J.RecursiveField c b d n s nd W)
    (hs : ∀ i, i < b → ¬ (J.ctx.nP ≤ i ∧ i < hi) → (s i).nestOcc J.ctx.names 0 0 = false)
    (hb : nd.fvarsBelow b) : nd.nestOcc J.ctx.names J.ctx.nP hi ≠ false := by
  have sub : ∀ e : Expr, e.fvarsBelow b → e.nestOcc J.ctx.names J.ctx.nP hi = false →
      (Expr.substFvars b d s e).nestOcc J.ctx.names 0 0 = false := by
    intro e
    induction e with
    | fvar i ty =>
      intro h ho
      rw [Expr.nestOcc, decide_eq_false_iff_not] at ho
      rw [Expr.substFvars, ite_eq_left (show i < b from h)]
      exact hs i h ho
    | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
      intro h ho
      rw [Expr.nestOcc, Bool.or_eq_false_iff] at ho
      exact Bool.or_eq_false_iff.mpr ⟨f h.1 ho.1, a h.2 ho.2⟩
    | letE _ _ _ t a f =>
      intro h ho
      simp only [Expr.nestOcc, Bool.or_eq_false_iff] at ho
      exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr
        ⟨t h.1 ho.1.1, a h.2.1 ho.1.2⟩, f h.2.2 ho.2⟩
    | proj _ _ _ f => exact f
    | _ => exact fun _ h => h
  intro h
  have ⟨tele, leaf, _, vs, ps, _, _, eq, occurs, _⟩ := R.entry
  have no := sub nd hb h
  rw [← erasedEq_nestOcc _ _ eq, mkAppN_append_spine] at no
  have body : ∀ bs e, (Expr.mkPisOf bs e).nestOcc J.ctx.names 0 0 = false →
      e.nestOcc J.ctx.names 0 0 = false := by
    intro bs e
    induction bs with
    | nil => exact id
    | cons x xs ih => exact fun h => ih (Bool.or_eq_false_iff.mp h).2
  exact Bool.noConfusion (occurs.symm.trans (nestOcc_mkAppN_fn _ (body _ _ no)))

end ConLeche.Model.ClassCalls
