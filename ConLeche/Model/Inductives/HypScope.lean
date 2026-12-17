module

public import ConLeche.Model.Inductives.Arguments
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Shift

public section

/-!
# The minor premise binders and the scope of induction hypotheses

`Stored.minorAt` finds the binder of a branch's minor premise in the recursor prefix and its
generated type in the shape `MinorForm` (fields, induction hypotheses, conclusion).  `ihScope`
shows an induction hypothesis's type scoped by the prefix: its free variables are the prefix's
or the opened fields'.  The minor premise, callee and rule proofs (`MinorType`, `Callee`,
`RuleBeta`, `RuleParams`, `Child`) start from these.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂}

/-- The slot `classMinorSlot` returns holds the minor premise of class `c`'s constructor `C`. -/
theorem minorSlot {rd : ClassRead} {c s : Nat} {C : Name} {ihs : List (Nat × Nat)}
    (h : classMinorSlot (m := CheckM) rd c C = .ok (s, ihs)) :
    rd.slots[s]? = some (.minor c C ihs) := by
  simp only [classMinorSlot] at h
  split at h
  · rename_i x eq
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst x
    have mem := List.mem_filterMap.mp ((congrArg (List.Mem (s, ihs)) eq).mpr List.mem_cons_self)
    have ⟨i, _, found⟩ := mem
    split at found
    · rename_i c' C' ihs' slot
      split at found
      · rename_i ok
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        rw [← found.1, ← found.2, ← ok.1, ← ok.2]
        exact slot
      exact nomatch found
    exact nomatch found
  exact nomatch h

/-- Branch `j` of a successful `classCtorsOf` run is `classCtorOf`'s result at constructor
`j`. -/
theorem branchCheck {E : Env} {p : BlockShape} {tys : List Expr} {rd : ClassRead}
    {ms : List TargetMajor} {c : Nat} {cs : List (ConstantVal × Nat)} {bs : List ClassCtor}
    (h : classCtorsOf (pureOps .verified) E p tys rd ms c cs = .ok bs) {j : Nat}
    {a : ConstantVal × Nat} {b : ClassCtor} (ha : cs[j]? = some a) (hb : bs[j]? = some b) :
    classCtorOf (pureOps .verified) E p tys rd ms c a = .ok b := by
  induction cs generalizing bs j with
  | nil => simp at ha
  | cons u us ih =>
    unfold classCtorsOf at h
    have ⟨x, hx, rest⟩ := exceptBind_ok h
    have ⟨xs, hs, eq⟩ := exceptBind_ok rest
    simp only [pure, Except.pure, Except.ok.injEq] at eq
    subst bs
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst a b
      exact hx
    | succ j => exact ih hs ha hb

/-- Two branches of a class with the same constructor name are the same branch. -/
theorem Stored.sameBranch (S : I.Stored) (c : Fin I.gen.Ms.length)
    (i j : Fin (I.branches c).length)
    (h : ((I.branches c).get i).cv.name = ((I.branches c).get j).cv.name) :
    (I.branches c).get i = (I.branches c).get j := by
  have hi := I.branchAt c i
  have hj := I.branchAt c j
  have ⟨_, _, fi⟩ := S.branch c _ (List.mem_of_getElem? hi)
  have ⟨_, _, fj⟩ := S.branch c _ (List.mem_of_getElem? hj)
  simp only at fi fj
  rw [h] at fi
  have ⟨cv, _, nf, _⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (fi.symm.trans fj))
  have ai := branchCheck (I.branchRun c) hi (List.getElem?_eq_getElem i.isLt)
  have aj := branchCheck (I.branchRun c) hj (List.getElem?_eq_getElem j.isLt)
  rw [cv, nf] at ai
  exact Except.ok.inj (ai.symm.trans aj)

/-- **The minor premise of branch `j` of class `c`**: its slot `s`, the prefix binder at
`nP + s`, and that binder's type `T` in `MinorForm`. -/
theorem Stored.minorAt (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length) :
    let s := (I.minorIndex c j).choose
    let x := (I.branches c).get j
    ∃ T ihs, I.gen.g.slots[s]? = some (.minor c x.cv.name ihs) ∧
      MinorForm I.gen.g c x (I.p.nP + s) T ∧ I.gen.pre[I.p.nP + s]? = some T := by
  let s := (I.minorIndex c j).choose
  let x := (I.branches c).get j
  have ⟨ihs, run⟩ := (I.minorIndex c j).choose_spec
  have slot : I.gen.g.slots[s]? = some (.minor c x.cv.name ihs) := minorSlot run
  have pre := scope.pre
  unfold ClassGen.prefixBinders at pre
  have ⟨bs, gen, eq⟩ := Option.bind_eq_some_iff.mp pre
  simp only [Option.pure_def, Option.some.injEq] at eq
  have ⟨T, ht, atT⟩ := option_mapM_getElem? gen s s
    (List.getElem?_range (List.getElem?_eq_some_iff.mp slot).1)
  simp only [List.getD_eq_getElem?_getD, slot, Option.getD_some] at ht
  have ⟨y, find, ty⟩ := Option.bind_eq_some_iff.mp ht
  have mem := List.mem_of_find?_eq_some find
  have name : y.cv.name = x.cv.name := by simpa using List.find?_some find
  rw [← List.getD_eq_getElem?_getD, I.branchList c] at mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  have same : (I.branches c)[k] = (I.branches c).get j := S.sameBranch c ⟨k, hk⟩ j name
  rw [same] at ty
  refine ⟨T, ihs, slot, ClassGen.minorTy_scoped scope slot ?_ rfl ty, ?_⟩
  · rw [I.branchList]; exact List.getElem_mem _
  change I.gen.g.pre[I.gen.g.nP + s]? = _
  rw [← eq, List.getElem?_append_right (by simp [scope.params_len])]
  simpa [scope.params_len] using atT

end

section

variable {P : Nat → Prop} {d n : Nat} {e res : Expr} {args : List Expr}

/-- Every free variable of `e` satisfies `P`. -/
inductive Uses (P : Nat → Prop) (e : Expr) : Prop where
  | intro : (∀ l ∈ e.fvarLeaves, P l.1) → Uses P e

theorem Uses.leaf (h : Uses P e) : ∀ l ∈ e.fvarLeaves, P l.1 := by
  have ⟨f⟩ := h
  exact f

theorem Uses.app (h : Uses P e) (a : ∀ x ∈ args, Uses P x) : Uses P (e.mkAppN args) := by
  refine ⟨fun l hl => ?_⟩
  rcases fvarLeaves_mkAppN hl with f | ⟨x, hx, v⟩
  · exact h.leaf _ f
  exact (a x hx).leaf l v

theorem Uses.close (h : Uses P e) (a : ∀ x ∈ args, Uses P x) :
    Uses P (closeTelescope args d e) := by
  induction args generalizing d with
  | nil => exact h
  | cons v vs ih =>
    refine ⟨fun l hl => ?_⟩
    rw [closeTelescope, Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with dom | body
    · exact (a v List.mem_cons_self).leaf l dom
    exact (ih (d := d + 1) fun _ hx => a _ (.tail _ hx)).leaf l
      (Expr.fvarLeaves_abstract1_sub _ 0 body)

/-- Opening a Π-telescope at free variables from `d` on keeps `Uses P` when the new variables
satisfy `P`, in the opened binders, their types and the body. -/
theorem Uses.openPis (op : openPisAtFvars n e d = some (args, res))
    (h : Uses P e) (next : ∀ i, d ≤ i → P i) :
    (∀ x ∈ args, Uses P x ∧ Uses P x.fvarTypeD) ∧ Uses P res := by
  induction n generalizing e d args with
  | zero =>
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at op
    obtain ⟨rfl, rfl⟩ := op
    exact ⟨by simp, h⟩
  | succ n ih =>
    cases e <;> simp only [openPisAtFvars, reduceCtorEq] at op
    rename_i a b
    split at op
    · rename_i vs r step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj op)
      have both := h.leaf
      rw [Expr.fvarLeaves] at both
      have ha : Uses P a := ⟨fun l hl => both l (List.mem_append_left _ hl)⟩
      have fv : Uses P (.fvar d a) := by
        refine ⟨fun l hl => ?_⟩
        rw [Expr.fvarLeaves] at hl
        rcases List.mem_cons.mp hl with rfl | old
        · exact next _ (Nat.le_refl _)
        exact ha.leaf l old
      have sub : Uses P (b.instantiate1 (.fvar d a)) := by
        refine ⟨fun l hl => ?_⟩
        rcases Expr.fvarLeaves_instantiate1 b 0 hl with old | new
        · exact both l (List.mem_append_right _ old)
        exact fv.leaf l new
      have ⟨tail, endB⟩ := ih step sub (fun i hi => next _ (by omega))
      exact ⟨List.forall_mem_cons.mpr ⟨⟨fv, ha⟩, tail⟩, endB⟩
    · exact nomatch op

/-- **An induction hypothesis's type is scoped by the prefix**: a motive `m` and a field `f`
scoped at depth `p`, applied over a constructor's opened arguments and closed again, give a
type scoped at depth `p`. -/
theorem ihScope {p : Nat} {m f : Expr} (k : Nat) (g : ClassGen)
    (op : openPisAtFvars n e d = some (args, res)) (sc : ScB p e)
    (mot : Expr.WScoped p m) (field : Expr.WScoped p f)
    (ws : Expr.WScoped d (closeTelescope (args.map g.binder) d
      (m.mkAppN (res.getAppArgs.drop k ++ [f.mkAppN args])))) :
    Expr.WScoped p (closeTelescope (args.map g.binder) d
      (m.mkAppN (res.getAppArgs.drop k ++ [f.mkAppN args]))) := by
  let P := fun i => i < p ∨ d ≤ i
  have below : ∀ {b}, Expr.WScoped p b → Uses P b :=
    fun h => ⟨fun l hl => .inl (Expr.fvarLeaves_lt_of_wscoped h l hl)⟩
  have ⟨vars, body⟩ := Uses.openPis op (below sc.1) (fun _ hi => .inr hi)
  have deps : Uses P (m.mkAppN (res.getAppArgs.drop k ++ [f.mkAppN args])) := by
    refine (below mot).app fun x hx => ?_
    rcases List.mem_append.mp hx with arg | last
    · exact ⟨fun l hl => body.leaf l (fvarLeaves_getAppArgs (List.mem_of_mem_drop arg) l hl)⟩
    obtain rfl := List.mem_singleton.mp last
    exact (below field).app fun y hy => (vars _ hy).1
  have closed := deps.close (d := d) (args := args.map g.binder) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (vars y hy).2)
  refine Expr.WScoped_of_leaves _ fun l hl => ?_
  have ⟨lt, ty⟩ := Expr.WScoped_leaves _ ws l hl
  exact ⟨(closed.leaf l hl).resolve_right (Nat.not_le_of_lt lt), ty⟩

end

end ConLeche.Model.IndSig
