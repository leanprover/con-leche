module

public import ConLeche.Model.Inductives.MinorType
import ConLeche.Verify.Extend.Inversions
import ConLeche.Semantics.EvalGen
import ConLeche.Model.BasisRename

public section

/-!
# The recursive calls in a rule's right-hand side

A generated rule's right-hand side applies the minor premise to the fields and, for each
recursive field, to a call of the class's recursor (`callExpr`); `RuleAt.form` takes the
right-hand side apart into these pieces.  `Stored.call` evaluates such a call: the stored
recursor applied to a prefix, indices and major is the sound algebra's value at the call.  The
first two sections show that the minor premise's field and recursive-field types have the same
value in two models that agree on the formers and constructors (`visible`,
`RuleAt.argumentsAgree`), so the generated algebra, read in the head model, describes the
recursors' model too.  `RuleBeta` assembles the right-hand side's value from these.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}

universe w

section

open Sem SetModel SetTheory Tower

variable {V : Type w} [SetTheory V] {env env₂ E : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {M N : Name → List Nat → V}
  {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}

/-- Every constant of the expression is declared in `E` (a literal: its type's constants). -/
def visible (E : Env) : Expr → Bool
  | .bvar _ | .fvar .. | .sort _ => true
  | .const n _ => (E.find? n).isSome
  | .lit l => (Expr.lit l).constsResolve E
  | .app a b | .lam a b | .forallE a b => visible E a && visible E b
  | .letE a b c => visible E a && visible E b && visible E c
  | .proj _ _ a => visible E a

theorem visibleOf {e : Expr} (h : e.constsResolve E = true) : visible E e = true := by
  induction e with
  | lit => exact h
  | _ => simp_all [Expr.constsResolve, visible]

theorem visibleAbstract (e : Expr) (d k : Nat) :
    visible E (e.abstract1 d k) = visible E e := by
  induction e generalizing k with
  | fvar => simp only [Expr.abstract1]; split <;> rfl
  | _ => simp_all [Expr.abstract1, visible]

theorem visibleClose {bs : List Expr} {d : Nat} {e : Expr}
    (h : visible E (closeTelescope bs d e) = true) :
    (∀ b ∈ bs, visible E b = true) ∧ visible E e = true := by
  induction bs generalizing d with
  | nil => exact ⟨(fun _ h => nomatch h), h⟩
  | cons b bs ih =>
    simp only [closeTelescope, visible, visibleAbstract, Bool.and_eq_true] at h
    have ⟨tail, endEq⟩ := ih h.2
    exact ⟨List.forall_mem_cons.mpr ⟨h.1, tail⟩, endEq⟩

theorem visibleApp {f : Expr} {xs : List Expr}
    (h : visible E (Expr.mkAppN f xs) = true) :
    visible E f = true ∧ ∀ x ∈ xs, visible E x = true := by
  induction xs generalizing f with
  | nil => exact ⟨h, fun _ h => nomatch h⟩
  | cons x xs ih =>
    have ⟨app, tail⟩ := ih (f := .app f x) h
    simp only [visible, Bool.and_eq_true] at app
    exact ⟨app.1, List.forall_mem_cons.mpr ⟨app.2, tail⟩⟩

/-- A `visible` expression has the same value in two models that agree on `E`. -/
theorem visibleEval (ag : AgreeOn E M N) {e : Expr} (h : visible E e = true) :
    eval M ψ σ ρ e = eval N ψ σ ρ e := by
  induction e generalizing ρ with
  | bvar | fvar | sort => rfl
  | const | lit => exact eval_congr_M ag ρ h
  | app _ _ a b =>
    simp only [visible, Bool.and_eq_true] at h
    rw [eval_app, eval_app, a h.1, b h.2]
  | lam _ _ a b | forallE _ _ a b =>
    simp only [visible, Bool.and_eq_true] at h
    simp only [eval_lam, eval_forallE, a h.1, b h.2]
  | letE _ _ _ _ b c =>
    simp only [visible, Bool.and_eq_true] at h
    rw [eval_letE, eval_letE, b h.1.2, c h.2]
  | proj _ _ _ a => rw [eval_proj, eval_proj, a h]

/-- A telescope of `visible` binder types has the same value in two models that agree on
`E`. -/
theorem visibleTele (ag : AgreeOn E M N) {es : List Expr}
    (h : ∀ e ∈ es, visible E e = true) (d : Nat) :
    openTele M ψ ρ σ d es = openTele N ψ ρ σ d es := by
  induction es generalizing d σ with
  | nil => rfl
  | cons e es ih =>
    rw [openTele, openTele, visibleEval ag (h e List.mem_cons_self)]
    exact congrArg (TeleS.cons _) (funext fun _ => ih (fun a ha => h a (.tail _ ha)) _)

/-- The recursor prefix's binder types are `visible` in the formers' and constructors'
environment. -/
theorem RuleAt.prefix {r : RecShape} {rl : RecRule} (q : I.RuleAt r rl)
    (scope : ClassGenScoped I.gen.g) : ∀ e ∈ I.gen.pre, visible I.headEnv e = true := by
  have ⟨_, _, _, _, _, cr, _⟩ := classConstOk_inv q.checkedTy
  change q.type.constsResolve I.headEnv = true at cr
  have ⟨_, _, _, _, eq, _⟩ := classGenRecTy_spec scope q.generatedTy
  rw [eq] at cr
  exact fun e he => (visibleClose (visibleOf cr)).1 e
    (List.mem_append_left _ (List.mem_append_left _ he))

end

section

open Sem SetModel SetTheory Tower

variable {V : Type w} [SetTheory V] {env env₂ E : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {M N : Name → List Nat → V}
  {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}

/-- A Π-telescope whose opened binder types are `visible` has the same value in two models
that agree on `E`. -/
theorem openAgree (ag : AgreeOn E M N) {e body : Expr} {n d : Nat} {vs : List Expr}
    (op : openPisAtFvars n e d = some (vs, body)) (sc : ScB d e)
    (v : ∀ a ∈ vs.map Expr.fvarTypeD, visible E a = true) :
    evalTele M ψ σ n ρ e = evalTele N ψ σ n ρ e := by
  have ⟨_, a, _⟩ := openTele_openPisAtFvars (M := M) (φ := ψ) ρ n σ op sc.1.fvarsBelow
  have ⟨_, b, _⟩ := openTele_openPisAtFvars (M := N) (φ := ψ) ρ n σ op sc.1.fvarsBelow
  rw [visibleTele ag v] at a
  exact eq_of_heq (a.symm.trans b)

/-- In two models that agree on `E`, a minor premise type that is `visible` in `E` gives
the same field telescope, and the same argument telescopes and indices for each recursive
field. -/
theorem callsAgree (ag : AgreeOn E M N) {g : ClassGen} {c d : Nat} {x : ClassCtor}
    {T : Expr} (form : MinorForm g c x d T) (v : visible E T = true)
    (sd : ScB d x.tyD) (sn : ScB d x.tyN) {fs : List V} (hl : fs.length = x.nF) :
    evalTele M ψ σ x.nF ρ₀ x.tyD = evalTele N ψ σ x.nF ρ₀ x.tyD ∧
    ∀ i t n, (i, t, n) ∈ x.calls →
      let w := piDom i x.tyN
      let ρ := pushList (fs.take i) ρ₀
      evalTele M ψ σ n ρ w = evalTele N ψ σ n ρ w ∧
      ∀ ys : List V, ys.length = n →
        let idx := (piBody n w).getAppArgs.drop (g.cls.getD t default).nPc
        idx.map (eval M ψ σ (pushList ys ρ)) = idx.map (eval N ψ σ (pushList ys ρ)) := by
  cases form with
  | @intro vs ws es res op walk gen dom _ _ =>
    have vis := (visibleClose v).1
    refine ⟨openAgree ag op sd (fun _ h => vis _ (List.mem_append_left _ h)), ?_⟩
    intro i t n h
    have ⟨l, hv⟩ := List.getElem?_of_mem h
    have ⟨e, hg, he⟩ := option_mapM_getElem? gen l l
      (List.getElem?_range (List.getElem?_eq_some_iff.mp hv).1)
    rw [List.getD_eq_getElem?_getD, hv, Option.getD_some] at hg
    obtain ⟨args, b, hop, rfl⟩ := ClassGen.ihType_inv hg
    have ⟨va, vb⟩ := visibleClose (vis _ (List.mem_append_right _ (List.mem_of_getElem? he)))
    have ⟨count, vars, _⟩ := ScB.openPis op sd
    rw [x.calls_eq] at h
    have hi := (ClassGen.recs_mem h).1
    have w := dom i hi
    have sc := w.mono (Nat.le_add_right _ l)
    have hvs : ∀ (k : Nat) (v : Expr), vs[k]? = some v → ∃ a, v = .fvar (d + k) a := by
      intro k v hv
      have ⟨a, ha, _⟩ := vars _ _ hv
      exact ⟨a, ha⟩
    have go := fun P : Name → List Nat → V =>
      targetPiDomsWith_eval (M := P) (ψ := ψ) (σ := σ) (ρ := ρ₀) walk hvs sn.1.fvarsBelow fs
        (hl.trans count.symm) (i := i) (by omega) (stripPis_isSome_of_openPisAtFvars _ hop)
    have ⟨_, _, a, ma⟩ := go M
    have ⟨_, _, b', mb⟩ := go N
    refine ⟨a.symm.trans ((openAgree ag hop sc va).trans b'), ?_⟩
    intro ys hy
    have shift := fun P : Name → List Nat → V =>
      (openPisAtFvars_getAppArgs_eval (M := P) (ψ := ψ) (ρ := ρ₀) (σ := setFs σ d fs) hop sc.1.fvarsBelow ys hy).trans
        ((go P).2.2.2 ys hy)
    simp only
    rw [List.map_drop, List.map_drop, ← shift M, ← shift N, ← List.map_drop, ← List.map_drop]
    exact List.map_congr_left fun _ h => visibleEval ag ((visibleApp vb).2 _ (List.mem_append_left _ h))

/-- **The rule's field types are model-independent**: `callsAgree` for the branch of a located
rule, in two models that agree on the formers' and constructors' environment. -/
theorem RuleAt.argumentsAgree {r : RecShape} {rl : RecRule} (q : I.RuleAt r rl)
    (S : I.Stored) (scope : ClassGenScoped I.gen.g) (ag : AgreeOn I.headEnv M N)
    {fs : List V} (hl : fs.length = ((I.branches q.c).get q.j).nF) :
    let x := (I.branches q.c).get q.j
    evalTele M ψ σ x.nF ρ₀ x.tyD = evalTele N ψ σ x.nF ρ₀ x.tyD ∧
    ∀ i t n, (i, t, n) ∈ x.calls →
      let w := piDom i x.tyN
      let ρ := pushList (fs.take i) ρ₀
      evalTele M ψ σ n ρ w = evalTele N ψ σ n ρ w ∧
      ∀ ys : List V, ys.length = n →
        let idx := (piBody n w).getAppArgs.drop (I.gen.g.cls.getD t default).nPc
        idx.map (eval M ψ σ (pushList ys ρ)) = idx.map (eval N ψ σ (pushList ys ρ)) := by
  have ⟨_, _, _, form, pre⟩ := S.minorAt scope q.c q.j
  have mem : (I.branches q.c).get q.j ∈ I.gen.g.ctors.getD q.c [] := by
    rw [I.branchList]
    exact List.getElem_mem _
  exact callsAgree ag form (q.prefix scope _ (List.mem_of_getElem? pre))
    ((scope.tyD _ _ mem).mono (Nat.le_add_right _ _)) ((scope.tyN _ _ mem).mono (Nat.le_add_right _ _)) hl

end

section

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}

/-- The recursor prefix as free variables: the parameters, then a variable per motive and minor
premise slot. -/
def pvars (g : ClassGen) : List Expr :=
  (List.range g.pre.length).map fun i =>
    if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)

/-- **A recursive call, generated**: for the recursive field `(i, t, n)`, a lambda-expression
over the field's `n` arguments that applies class `t`'s recursor to the prefix variables, the
indices of the field's type and the field applied to the arguments. -/
@[expose] def callExpr (g : ClassGen) (lookup : Nat → Option Name) (us : List Level)
    (d : Nat) (vs ws : List Expr) : Nat × Nat × Nat → Option Expr
  | (i, t, n) => do
    let (as, idx) ← g.ihParts t n (ws.getD i default) d
    let name ← lookup t
    pure (closeLams (as.map g.binder) d (Expr.mkAppN (.const name us)
      (pvars g ++ idx ++ [Expr.mkAppN (vs.getD i default) as])))

/-- The generator's loop over a constructor's fields is `callExpr` over its recursive
fields. -/
theorem callsMap (g : ClassGen) (lookup : Nat → Option Name) (us : List Level)
    (x : ClassCtor) (vs ws : List Expr) (is : List Nat) :
    (is.filterMapM fun i =>
      match x.kinds.getD i .ordinary with
      | .ordinary => some none
      | .recursive t n => do
        let (as, idx) ← g.ihParts t n (ws.getD i default) (g.pre.length + x.nF)
        let name ← lookup t
        pure (some (closeLams (as.map g.binder) (g.pre.length + x.nF) (Expr.mkAppN (.const name us)
          (pvars g ++ idx ++ [Expr.mkAppN (vs.getD i default) as]))))) =
      (is.filterMap fun i => (x.kinds.getD i .ordinary).callAt i).mapM
        (callExpr g lookup us (g.pre.length + x.nF) vs ws) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.filterMapM_cons, List.filterMap_cons, ih]
    cases x.kinds.getD i .ordinary with
    | ordinary => rfl
    | recursive t n =>
      simp only [ClassField.callAt, List.mapM_cons, callExpr, Option.bind_eq_bind]
      cases g.ihParts t n (ws.getD i default) (g.pre.length + x.nF) with
      | none => rfl
      | some p =>
        have ⟨a, b⟩ := p
        cases lookup t <;> rfl

/-- **The shape of a generated rule**: the prefix and the opened fields, closed over the minor
premise's variable applied to the fields and the recursive calls `es`. -/
theorem RuleAt.form (q : I.RuleAt r rl) :
    let x := (I.branches q.c).get q.j
    let g := I.gen.g
    let s := (I.minorIndex q.c q.j).choose
    ∃ vs res ws es,
      openPisAtFvars x.nF x.tyD g.pre.length = some (vs, res) ∧
      targetPiDomsWith vs x.tyN = some ws ∧
      x.calls.mapM (callExpr g (classRecOf I.gen.rd.recCls I.gen.cvGs)
        (r.cvR.levelParams.map .param) (g.pre.length + x.nF) vs ws) = some es ∧
      q.gen = closeLams (g.pre ++ vs.map g.binder) 0 (Expr.mkAppN (g.slotVar s) (vs ++ es)) := by
  have h := q.generated
  unfold classGenRule at h
  have ⟨⟨k, a⟩, find, rest⟩ := Option.bind_eq_some_iff.mp h
  have ⟨⟨vs, res⟩, op, rest⟩ := Option.bind_eq_some_iff.mp rest
  have ⟨ws, walk, rest⟩ := Option.bind_eq_some_iff.mp rest
  have ⟨es, gen, eq⟩ := Option.bind_eq_some_iff.mp rest
  have ⟨i, hi, eqi⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some find)
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at eqi
  have found := List.find?_some find
  have hk : I.gen.g.slots[k]? = some a := by
    rw [← eqi.1, ← eqi.2]
    exact List.getElem?_eq_getElem _
  have ⟨_, slot⟩ := (I.minorIndex q.c q.j).choose_spec
  cases a with
  | motive => exact nomatch found
  | minor c C ihs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    rw [found.1, found.2] at hk
    have same := (classMinorSlot_unique slot _ _ hk).1
    subst k
    refine ⟨vs, res, ws, es, op, walk, ?_, (Option.some.inj eq).symm⟩
    unfold ClassCtor.calls
    rw [← callsMap]
    exact gen

end

section

open Sem SetModel SetTheory Tower

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}

/-- `pvars` lists the free variables `0 …` of the prefix, each with a type scoped at its
position. -/
theorem pvarsSpec {g : ClassGen} (scope : ClassGenScoped g) :
    (pvars g).length = g.pre.length ∧ ∀ (i : Nat) (v : Expr), (pvars g)[i]? = some v →
      ∃ a, v = .fvar i a ∧ ScB i a := by
  refine ⟨by simp [pvars], ?_⟩
  intro i v h
  have hi := (List.getElem?_eq_some_iff.mp h).1
  simp only [pvars, List.length_map, List.length_range] at hi
  rw [pvars, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h
  subst v
  split
  · rename_i lt
    have lp : i < g.params.length := by rw [scope.params_len]; exact lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lp, Option.getD_some]
    exact scope.params i _ (List.getElem?_eq_getElem lp)
  · rename_i le
    exact ⟨_, by rw [ClassGen.slotVar, Nat.add_sub_of_le (Nat.le_of_not_lt le)], ScB.sort _ _⟩

/-- The recursor name `classRecOf` finds for class `t` is a stored recursor of class `t`. -/
theorem recLookup {t : Nat} {n : Name}
    (h : classRecOf I.gen.rd.recCls I.gen.cvGs t = some n) :
    ∃ (i : Fin I.p.recs.length) (s : RecShape), I.p.recs[i.val]? = some s ∧
      n = s.cvR.name ∧ I.gen.rd.recCls[i.val]? = some t := by
  unfold classRecOf at h
  have ⟨k, found, eq⟩ := Option.map_eq_some_iff.mp h
  have lt := List.mem_range.mp (List.mem_of_find?_eq_some found)
  rw [(classRecTysOk_run I.gen.hcvGs).1] at lt
  have lt' : k < I.out.length := by rw [I.gen.out_length]; exact lt
  have ⟨s, c, G, _, hs, hc, hg, _⟩ := I.gen.out_at lt'
  have e : I.gen.rd.recCls.getD k 0 = t := by simpa using List.find?_some found
  rw [List.getD_eq_getElem?_getD, hc, Option.getD_some] at e
  rw [List.getD_eq_getElem?_getD, hg, Option.getD_some] at eq
  exact ⟨⟨k, lt⟩, s, hs, eq.symm, e ▸ hc⟩

/-- **A recursive call evaluates to the recursor's value**: at a valid call `a`, the stored
recursor of `a`'s class applied to the prefix, the indices and the major is the sound algebra's
value at `a`. -/
theorem Stored.call (S : I.Stored) (m : EnvModel V env) (R : I.Elimination V)
    (q : I.RuleAt r rl) {ls : List Nat} (hl : ls.length = r.cvR.levelParams.length)
    {xs : List V} (fit : FitsS (R.pre ls) xs) {n : Name}
    (a : Call V I.gen.Ms.length)
    (lookup : classRecOf I.gen.rd.recCls I.gen.cvGs a.cls = some n)
    (ha : (R.algebra ls xs).Valid a) :
    appList (R.values m.M n (lv (I.recAssign ls) (r.cvR.levelParams.map .param)))
      (xs ++ a.indices ++ [a.major]) = (R.sound ls xs fit).value a := by
  have ⟨i, s, hs, name, pos⟩ := recLookup lookup
  have level : lv (I.recAssign ls) (r.cvR.levelParams.map .param) = ls := by
    unfold recAssign
    rw [← q.levels]
    exact assign_map_param (nodup_of_nameNodup
      (checkConstantVal_inv (I.checkedRec (List.mem_of_getElem? q.record))).2.1) hl
  have eq : R.position i = a.cls := Fin.ext (Option.some.inj ((R.layout i).symm.trans pos))
  rw [name, level, S.recValue m R i hs, List.append_assoc, appList_append, R.beta i ls fit, eq]
  cases ha with
  | intro hi hx => exact (R.sound ls xs fit).apply hi hx

end

end ConLeche.Model.IndSig lim
