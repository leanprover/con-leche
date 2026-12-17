module

public import ConLeche.Model.Inductives.InductGroup
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.AbstractRange
import ConLeche.Semantics.EvalKit

public section

/-!
# The recorded recursive fields of a class's constructors

The recursor check compares each class constructor's recursive fields with the constructor
normal forms the positivity walk records (`targetMajorNfs`, `classFieldsAgree`, `targetK53`).
This file reads those runs.  A recorded normal form that the class matches is among the class
constructor's entries (`recordFor`), and each recursive field has a domain in it that
`targetK53` accepts (`recordedField`).  `fieldReadback` turns such a domain into the algebra's
`RecField`: the field's argument telescope and its call's indices are read off the domain.  The
remaining lemmas are syntax: a closed telescope under a free-variable replacement.
`fieldRecRead` (`InductFieldRec.lean`) uses all of them.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section
variable {env E env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {I : IndSig env block raw env₂} {p : BlockShape} {tys pfvs ds : List Expr} {us : List Level}
  {ctors : List (ConstantVal × Nat)} {e : NestCtorNf}

/-- An entry of one of the constructors that the class matches is among the entries
`targetMajorNfs` keeps. -/
theorem recorded {es nfs : List NestCtorNf}
    (run : targetMajorNfs (pureOps .verified) E p tys pfvs us ds ctors es = .ok nfs)
    (mem : e ∈ es) (ctor : ctors.any (·.1.name == e.ctor) = true)
    (hit : targetClassMatch (pureOps .verified) E p tys pfvs us ds e.lvls e.ds = .ok true) :
    e ∈ nfs := by
  induction es generalizing nfs with
  | nil => exact nomatch mem
  | cons a as ih =>
    have h := run
    unfold targetMajorNfs at h
    have ⟨rest, run, eq⟩ := exceptBind_ok h
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [ite_eq_left ctor, hit] at eq
      cases Except.ok.inj eq
      exact List.mem_cons_self
    have inRest := ih run mem
    split at eq
    · have ⟨pass, _, out⟩ := exceptBind_ok eq
      cases pass
      · cases Except.ok.inj out
        exact inRest
      · cases Except.ok.inj out
        exact List.mem_cons_of_mem _ inRest
    · cases Except.ok.inj eq
      exact inRest

/-- **The class constructor has the recorded normal form**: an entry of the walk's table for
constructor `k` of class `c`, which the class matches, is among that constructor's entries
`R.E`. -/
theorem recordFor (c : Fin I.gen.Ms.length) (k : Fin (I.branches c).length)
    (R : ClassCtorRun .verified I.headEnv I.p (I.p.formers.map (·.type)) I.gen.rd I.gen.Ms
      c (((I.branches c).get k).cv, ((I.branches c).get k).nF) ((I.branches c).get k))
    (mem : e ∈ I.gen.st.ctorNfs.toList)
    (name : e.ctor = ((I.branches c).get k).cv.name)
    (matchC : targetClassMatch (pureOps .verified) I.headEnv I.p (I.p.formers.map (·.type))
      (I.row c).pfvs (I.row c).lvls (I.row c).ds e.lvls e.ds = .ok true) : e ∈ R.E := by
  have atC := I.branchAt c k
  have hc : c.val < I.gen.Ms₀.length := (classesNfs_run I.gen.hMs).1 ▸ c.isLt
  have ⟨nfs, hrow, checked⟩ := (classesNfs_run I.gen.hMs).2 _ _ (List.getElem?_eq_getElem hc)
  have eq : I.row c = {I.gen.Ms₀[c.val] with nfs := nfs} := by
    rw [List.getElem?_eq_getElem c.isLt, Option.some.injEq] at hrow
    exact hrow
  rw [eq] at matchC
  have any : (I.gen.Ms₀[c.val].ctors.any (·.1.name == e.ctor)) = true := by
    apply List.any_eq_true.mpr
    have mem := List.mem_of_getElem? atC
    rw [eq] at mem
    exact ⟨_, mem, by simp [name]⟩
  have entry := recorded checked mem any matchC
  rw [R.hE]
  have erow : I.gen.Ms.getD c default = I.row c := I.rowEq c
  rw [erow]
  rw [eq]
  exact List.mem_filter.mpr ⟨entry, by simp [name]⟩

/-- Every entry that `classNodesAgree` checks has, at position `i`, a domain that `targetK53`
accepts. -/
theorem nodeAt {M : TargetMajor} {tele vs : List Expr} {leaf : Expr} {i : Nat} {n : Name}
    {es : List NestCtorNf}
    (run : classNodesAgree (pureOps .verified) E p tys M tele leaf vs i n es = .ok ())
    (mem : e ∈ es) :
    ∃ f, ((targetPiDomsWith vs e.ty).getD [])[i]? = some f ∧
      targetK53 (pureOps .verified) E p tys M tele leaf f = .ok true := by
  induction es with
  | nil => exact nomatch mem
  | cons a as ih =>
    unfold classNodesAgree at run
    split at run
    · rename_i f hf
      have ⟨b, hb, tail⟩ := exceptBind_ok run
      cases b
      · simp [bind, Except.bind, throw] at tail
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, hf, hb⟩
        exact ih tail mem
    · simp [throw] at run

/-- **A recursive field has an accepted domain**: when `classFieldsAgree` accepts and slot `j` is
recursive into class `t` with `k` arguments, every checked entry has, at position `i + j`, a
domain that `targetK53` accepts against the field's telescope and leaf. -/
theorem recordedField {Ms : List TargetMajor} {vs : List Expr} {n : Name}
    {es : List NestCtorNf} {ks : List ClassField} {i j t k : Nat}
    (run : classFieldsAgree (pureOps .verified) E p tys Ms vs n es i ks = .ok ())
    (slot : ks[j]? = some (.recursive t k)) (mem : e ∈ es) :
    ∃ tele leaf f, (vs.getD (i + j) default).fvarTypeD.stripPis k = some (tele, leaf) ∧
      classLeafAt (Ms.getD t default) leaf = true ∧
      ((targetPiDomsWith vs e.ty).getD [])[i + j]? = some f ∧
      targetK53 (pureOps .verified) E p tys (Ms.getD t default) tele leaf f = .ok true := by
  induction ks generalizing i j with
  | nil => exact nomatch slot
  | cons q qs ih =>
    cases q with
    | ordinary =>
      cases j with
      | zero => exact nomatch slot
      | succ j =>
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact ih run slot
    | recursive a b =>
      unfold classFieldsAgree at run
      have ⟨⟨tele, leaf⟩, unwrap, rest⟩ := exceptBind_ok run
      have st := unwrapOr_ok unwrap
      dsimp only at rest
      split at rest
      · rename_i leafAt
        have ⟨u, call, tail⟩ := exceptBind_ok rest
        cases j with
        | zero =>
          obtain ⟨rfl, rfl⟩ := ClassField.recursive.inj (Option.some.inj slot)
          rw [Nat.add_zero]
          have ⟨f, h, valid⟩ := nodeAt call mem
          exact ⟨tele, leaf, f, st, leafAt, h, valid⟩
        | succ j =>
          rw [show i + (j + 1) = i + 1 + j by omega]
          exact ih tail slot
      · simp [bind, Except.bind, throw] at rest
end

section
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V}
  {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  {a b e va vb : Expr} {xs ys : List Expr}

/-- Telescopes whose binders differ only in annotations read alike. -/
theorem stripRead {n : Nat} (ha : a.stripPis n = some (xs, va)) (hb : b.stripPis n = some (ys, vb))
    (eq : xs.map Expr.eraseFVarTys = ys.map Expr.eraseFVarTys) :
    evalTele M ψ σ n ρ a = evalTele M ψ σ n ρ b := by
  induction n generalizing xs ys a b ρ with
  | zero => rfl
  | succ n ih =>
    cases a <;> simp only [Expr.stripPis, reduceCtorEq] at ha
    cases b <;> simp only [Expr.stripPis, reduceCtorEq] at hb
    have ⟨⟨_, _⟩, hsa, eqA⟩ := Option.map_eq_some_iff.mp ha
    have ⟨⟨_, _⟩, hsb, eqB⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqA
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqB
    simp only [List.map_cons, List.cons.injEq] at eq
    simp only [evalTele, TeleS.cons.injEq]
    exact ⟨annotation (Expr.eraseFVarTys_eq_iff.mp eq.1), funext fun x => ih hsa hsb eq.2⟩

/-- Term lists that differ only in annotations have the same values. -/
theorem mapRead (eq : xs.map Expr.eraseFVarTys = ys.map Expr.eraseFVarTys) :
    xs.map (eval M ψ σ ρ) = ys.map (eval M ψ σ ρ) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons h ts ih =>
    cases ys with
    | nil => simp at eq
    | cons h' ts' =>
      simp only [List.map_cons, List.cons.injEq] at eq ⊢
      exact ⟨annotation (Expr.eraseFVarTys_eq_iff.mp eq.1), ih eq.2⟩

/-- The domains `targetPiDomsWith` reads at the variables of an opening are their annotations. -/
theorem targetDoms {n d : Nat} {vs : List Expr} {body : Expr}
    (op : openPisAtFvars n e d = some (vs, body)) :
    targetPiDomsWith vs e = some (vs.map Expr.fvarTypeD) := by
  induction n generalizing e d vs with
  | zero =>
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at op
    obtain ⟨rfl, rfl⟩ := op
    rfl
  | succ n ih =>
    cases e <;> simp only [openPisAtFvars, reduceCtorEq] at op
    split at op
    · rename_i _ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj op)
      simp [targetPiDomsWith, ih h, Expr.fvarTypeD]
    exact nomatch op

theorem stripLength {n : Nat} (h : e.stripPis n = some (xs, va)) : xs.length = n := by
  induction n generalizing e xs va with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ n ih =>
    cases e <;> simp only [Expr.stripPis, reduceCtorEq] at h
    have ⟨q, hr, eq⟩ := Option.map_eq_some_iff.mp h
    have ⟨bs, r⟩ := q
    simp only [Prod.mk.injEq] at eq
    rw [← eq.1, List.length_cons, ih hr]

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}

/-- **A recursive field read off its domain**: given the opened class constructor and a domain `f`
that `targetK53` accepts for field `i` into class `t` with `k` arguments, the algebra has the
`RecField` `(i, t, k)`.  Its argument telescope is that of `f`'s first `k` binders, the head
of `f`'s body is class `t`'s inductive, the class matches the body's parameters, and the
call's indices are the body's remaining arguments. -/
theorem fieldReadback {I : IndSig env block raw env₂}
    {ls : List Nat} {xs fs : List V} {z : ClassCtor} {i t k : Nat}
    {f : Expr} {vs : List Expr} {body : Expr}
    (op : openPisAtFvars z.nF z.tyN (I.p.nP + I.p.k) = some (vs, body))
    (sc : ScB I.p.nP z.tyN)
    (len : fs.length = z.nF) (hi : i < z.nF) (ht : t < I.gen.Ms.length)
    {tele : List Expr} {leaf : Expr}
    (strip : (vs.getD i default).fvarTypeD.stripPis k = some (tele, leaf))
    (head₀ : classLeafAt (I.row ⟨t, ht⟩) leaf = true)
    (align : targetK53 (pureOps .verified) I.headEnv I.p (I.p.formers.map (·.type))
      (I.row ⟨t, ht⟩) tele leaf f = .ok true) :
    ∃ r rest us, I.recField M ls xs z fs (i, t, k) = some r ∧ r.slot.val = i ∧ r.cls.val = t ∧
      r.arity = k ∧
      (f.stripPis k).isSome = true ∧ piBody k f = rest ∧ rest.getAppFn = .const (I.row ⟨t, ht⟩).ind us ∧
      (rest.getAppFn.mkAppN (rest.getAppArgs.take (I.row ⟨t, ht⟩).nPc)).nestOcc I.p.memberNames 0 0 = true ∧
      targetClassMatch (pureOps .verified) I.headEnv I.p (I.p.formers.map (·.type))
        (I.row ⟨t, ht⟩).pfvs (I.row ⟨t, ht⟩).lvls (I.row ⟨t, ht⟩).ds us
        (rest.getAppArgs.take (I.row ⟨t, ht⟩).nPc) = .ok true ∧
      FitsS r.args = FitsS (evalTele (I.heads M) (I.recAssign ls)
        (setFs (setFs σ₀ 0 xs) (I.p.nP + I.p.k) fs) k ρ₀ f) ∧
      ∀ ys, FitsS r.args ys → r.indices ys =
        (rest.getAppArgs.drop (I.row ⟨t, ht⟩).nPc).map
          (eval (I.heads M) (I.recAssign ls) (setFs (setFs σ₀ 0 xs) (I.p.nP + I.p.k) fs) (pushList ys ρ₀)) := by
  have ⟨count, vars, _⟩ := ScB.openPis op (sc.mono (Nat.le_add_right _ _))
  have ⟨W, res, name, us, us', hs, same, head, head', _, idx, occ, hit⟩ := targetK53_true align
  rw [stripLength strip] at hs
  have il : i < fs.length := len.symm ▸ hi
  have ih : i < vs.length := count.symm ▸ hi
  have eq : (vs.map Expr.fvarTypeD).getD i default = (vs.getD i default).fvarTypeD := by
    rw [atD (by rw [List.length_map]; exact ih), List.getElem_map, atD ih]
  have ⟨_, _, ty, out⟩ := walkedArgs (d := I.p.nP + I.p.k) (n := k) (M := I.heads M)
    (ψ := I.recAssign ls) (σ := setFs σ₀ 0 xs)
    (ρ := ρ₀) (targetDoms op) (fun j v h => by have ⟨a, eq, _⟩ := vars j v h; exact ⟨a, eq⟩)
    (sc.mono (Nat.le_add_right _ _)).1.fvarsBelow fs (len.trans count.symm) ih
    (by rw [eq, strip]; rfl)
  rw [eq] at ty out
  have sf := stripBody hs
  have sl := stripBody strip
  have nc : name = (I.row ⟨t, ht⟩).ind := by
    simpa [classLeafAt, head'] using head₀
  have cmp := stripRead (M := I.heads M) (ψ := I.recAssign ls)
    (σ := setFs (setFs σ₀ 0 xs) (I.p.nP + I.p.k) fs) (ρ := ρ₀) hs strip same
  simp only [recField, il, ht, ↓reduceDIte, Option.some.injEq]
  refine ⟨_, res, us, rfl, rfl, rfl, rfl, by rw [hs]; rfl, sf, by rwa [nc] at head,
    by rwa [head], hit, ?_, ?_⟩
  · rw [cmp, ty]
  intro vs hv
  have h := out vs hv.length_eq
  rw [sl] at h
  simp only [List.map_drop]
  rw [← h]
  rw [← List.map_drop, ← List.map_drop]
  exact mapRead idx.symm
end

section
theorem abstractBelow {b : Nat} (e : Expr) (free : e.fvarsBelow b) :
    ∀ k, e.abstract1 b k = e := by
  induction e with
  | fvar i ty => intro k; simp [Expr.abstract1, Nat.ne_of_lt (show i < b from free)]
  | _ => simp_all [Expr.abstract1, Expr.fvarsBelow]

theorem replaceAbstract {g : Nat → Option Expr} {b d : Nat}
    (le : b ≤ d) (rest : ∀ i, b ≤ i → g i = none)
    (below : ∀ i x, g i = some x → x.fvarsBelow b) (e : Expr) :
    ∀ k, (e.abstract1 d k).replaceFVars g = (e.replaceFVars g).abstract1 d k := by
  induction e with
  | fvar i ty =>
    intro k
    by_cases hi : i = d
    · subst i
      rw [Expr.abstract1, ite_eq_left rfl, Expr.replaceFVars, Expr.replaceFVars, rest _ le, Option.getD_none]
      simp [Expr.abstract1]
    simp only [Expr.abstract1, ite_eq_right hi, Expr.replaceFVars]
    cases h : g i with
    | none => simp [Expr.abstract1, hi]
    | some x => exact (abstractBelow x (Expr.fvarsBelow_mono le (below i x h)) k).symm
  | _ => simp_all [Expr.abstract1, Expr.replaceFVars]

theorem replaceClose {g : Nat → Option Expr} {bs : List Expr} {b d : Nat} {w : Expr}
    (le : b ≤ d) (rest : ∀ i, b ≤ i → g i = none)
    (below : ∀ i x, g i = some x → x.fvarsBelow b) :
    (closeTelescope bs d w).replaceFVars g =
      closeTelescope (bs.map (·.replaceFVars g)) d (w.replaceFVars g) := by
  induction bs generalizing d with
  | nil => rfl
  | cons a as ih =>
    simp only [closeTelescope, Expr.replaceFVars, List.map_cons,
      replaceAbstract le rest below, ih (Nat.le_trans le (Nat.le_succ _))]

theorem replaceApp (g : Nat → Option Expr) (f : Expr) (as : List Expr) :
    (f.mkAppN as).replaceFVars g = (f.replaceFVars g).mkAppN (as.map (·.replaceFVars g)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem closeBody {bs : List Expr} {d : Nat} {e : Expr} :
    piBody bs.length (closeTelescope bs d e) = e.abstractRange d bs.length 0 := by
  have ⟨_, h⟩ := closeTelescope_stripPis bs.length bs d e (Nat.le_refl _)
  rw [List.drop_length] at h
  exact stripBody h

/-- The body of a closed telescope under a replacement: the head and the parameters replaced, the
indices replaced and abstracted over the telescope. -/
theorem closeRead {g : Nat → Option Expr} {bs : List Expr} {d : Nat} {w h : Expr}
    {pars idx : List Expr} (leaf : w = h.mkAppN (pars ++ idx))
    (rest : ∀ i, d ≤ i → g i = none)
    (below : ∀ i x, g i = some x → x.fvarsBelow d)
    (head : (h.replaceFVars g).fvarsBelow d)
    (args : ∀ x ∈ pars, (x.replaceFVars g).fvarsBelow d) :
    piBody bs.length ((closeTelescope bs d w).replaceFVars g) =
      (h.replaceFVars g).mkAppN
        (pars.map (·.replaceFVars g) ++ idx.map (fun x => (x.replaceFVars g).abstractRange d bs.length 0)) := by
  rw [replaceClose (Nat.le_refl _) rest below]
  conv => lhs; rw [← List.length_map (f := (·.replaceFVars g)) (as := bs)]
  rw [closeBody, leaf, replaceApp, abstractRange_mkAppN, abstractRange_eq_self head, List.map_append,
    List.map_append, List.map_map, List.length_map, List.map_map]
  congr 1
  refine congrArg (· ++ _) (List.map_congr_left fun x hx => ?_)
  exact abstractRange_eq_self (args x hx)
end

end ConLeche.Model.IndSig
