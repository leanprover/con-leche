module

public import ConLeche.Model.Inductives.Callee
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Capstone

public section

/-!
# The value of a generated rule

`Stored.reduct` evaluates a generated rule's right-hand side in the recursors' model: applied
to a fitting prefix and fitting fields, it is the algebra's step, the minor premise applied to
the fields and the induction hypotheses built from the recursors' values; and the
application's spine is defined.  Each recursive call in the right-hand side is read by
`RuleAt.invoke` and `Stored.call`.  The rule's firing law (`ClassField`, `FiringLaws`) rests
on this.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {r : RecShape} {rl : RecRule}

section

variable {fs : List V} {vs ws : List Expr} {x : ClassCtor}

/-- The free variables `d + k` with types scoped at their positions are scoped at any depth
`n ≥ d + vs.length`. -/
theorem varsScope {d : Nat} {vs : List Expr}
    (vars : ∀ (k : Nat) (v : Expr), vs[k]? = some v → ∃ a, v = .fvar (d + k) a ∧ ScB (d + k) a)
    {n : Nat} (hl : d + vs.length ≤ n) : ∀ v ∈ vs, ScB n v := by
  intro v h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  have ⟨_, eq, sc⟩ := vars _ _ (List.getElem?_eq_getElem hk)
  rw [eq]
  exact ScB.fvar (by omega) sc

omit [SetTheory V] in
/-- A rule's branch, opened after the recursor prefix, gives `MinorArgs` at depth
`I.gen.pre.length`. -/
theorem Stored.callArgs (S : I.Stored) (scope : ClassGenScoped I.gen.g) (q : I.RuleAt r rl)
    {res : Expr} (op : openPisAtFvars ((I.branches q.c).get q.j).nF
      ((I.branches q.c).get q.j).tyD I.gen.pre.length = some (vs, res))
    (walk : targetPiDomsWith vs ((I.branches q.c).get q.j).tyN = some ws)
    (len : fs.length = ((I.branches q.c).get q.j).nF) :
    MinorArgs I ((I.branches q.c).get q.j) vs ws I.gen.pre.length fs := by
  have ⟨_, _, slot, _, pre⟩ := S.minorAt scope q.c q.j
  have lt := (List.getElem?_eq_some_iff.mp pre).1
  have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt lt)
  have mem : (I.branches q.c).get q.j ∈ I.gen.g.ctors.getD q.c [] := by
    rw [I.branchList]
    exact List.getElem_mem _
  have ⟨count, vars, _⟩ := ScB.openPis op ((scope.tyD _ _ mem).mono le)
  have sn := (scope.tyN _ _ mem).mono le
  refine ⟨le, sn, walk, count, len, vars, ?_, ?_⟩
  · intro i hi
    exact ScB.targetPiDomsWith_getD walk (sn.mono (Nat.le_add_right _ _))
      (varsScope vars (by simp [count])) (by rw [count]; exact hi)
  intro t n ht
  have ⟨s, hs, eq⟩ := (scope.order _ _ _ _ slot).2 _ mem rfl t n ht
  change I.gen.rd.motiveSlot t = some s at eq
  refine ⟨classBound eq, ?_⟩
  rw [eq, Option.getD_some]
  exact Nat.lt_trans (Nat.add_lt_add_left hs _) lt

/-- A `callExpr` result, taken apart: the field's domain opened at `args`, the recursor's name
and the closed application. -/
theorem callSymbol {g : ClassGen} {lookup : Nat → Option Name} {us : List Level}
    {d i t n : Nat} {e : Expr} (gen : callExpr g lookup us d vs ws (i, t, n) = some e) :
    ∃ args res name, openPisAtFvars n (ws.getD i default) d = some (args, res) ∧
      lookup t = some name ∧ e = closeLams (args.map g.binder) d (Expr.mkAppN (.const name us)
        (pvars g ++ res.getAppArgs.drop (g.cls.getD t default).nPc ++
          [Expr.mkAppN (vs.getD i default) args])) := by
  unfold callExpr at gen
  have ⟨⟨args, idx⟩, parts, rest⟩ := Option.bind_eq_some_iff.mp gen
  have ⟨name, hn, eq⟩ := Option.bind_eq_some_iff.mp rest
  unfold ClassGen.ihParts at parts
  have ⟨⟨ys, res⟩, op, same⟩ := Option.bind_eq_some_iff.mp parts
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at same eq
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨ys, res, name, op, hn, eq.symm⟩

/-- The body of a generated recursive call is scoped below the opened arguments. -/
theorem callScope {g : ClassGen} (scope : ClassGenScoped g)
    {d i t n : Nat} {args : List Expr} {res ty : Expr}
    (sc : ScB d ty) (op : openPisAtFvars n ty d = some (args, res))
    (hp : g.pre.length ≤ d) (hi : i < d) (name : Name) (us : List Level)
    {a : Expr} (sa : ScB i a) :
    ScB (d + (args.map g.binder).length) (Expr.mkAppN (.const name us)
      (pvars g ++ res.getAppArgs.drop (g.cls.getD t default).nPc ++
        [Expr.mkAppN (.fvar i a) args])) := by
  have ⟨count, vars, body⟩ := ScB.openPis op sc
  rw [List.length_map, count]
  refine ScB.mkAppN (ScB.const _ _ _) fun v hv => ?_
  rcases List.mem_append.mp hv with left | right
  · rcases List.mem_append.mp left with arg | idx
    · have ⟨len, pv⟩ := pvarsSpec scope
      exact varsScope (d := 0) (by simpa using pv) (by omega) v arg
    exact ScB.getAppArgs body _ (List.mem_of_mem_drop idx)
  obtain rfl := List.mem_singleton.mp right
  exact ScB.mkAppN (ScB.fvar (by omega) sa) (varsScope vars (by simp [count]))

theorem lamOfHEq {n m : Nat} (h : n = m) {T : TeleS V n} {U : TeleS V m} (he : HEq T U)
    (f : List V → V) : lamTele T f = lamTele U f := by
  subst h
  cases he
  rfl

end

section

variable {M N : Name → List Nat → V} {ls : List Nat} {xs fs : List V} {vs ws : List Expr}

/-- The prefix variables evaluate to the prefix values `xs`. -/
theorem readPvars {g : ClassGen} (scope : ClassGenScoped g) {ψ : Name → Nat}
    (hx : xs.length = g.pre.length) (ys : List V) :
    (pvars g).map (eval N ψ (setFs (setFs (setFs σ₀ 0 xs) g.pre.length fs)
      (g.pre.length + fs.length) ys) ρ₀) = xs := by
  have ⟨len, vars⟩ := pvarsSpec scope
  have eq := eval_fvars_setFsAt (M := N) (φ := ψ) σ₀ ρ₀ (fs := pvars g)
    (d := 0) (as := xs ++ fs ++ ys) (fun k v h => by
      have ⟨ty, hv, _⟩ := vars k v h
      exact ⟨ty, by rw [Nat.zero_add]; exact hv⟩) (by simp [len, hx])
  rw [setFs_append, setFs_append, Nat.zero_add, Nat.zero_add, List.length_append, hx,
    len, List.append_assoc, ← hx, List.take_left] at eq
  rw [← hx]
  exact eq

/-- **A recursive call, read**: a generated call expression is scoped, and in a model `N` that
agrees with the head model on the formers and constructors, its value is the induction
hypothesis of the recorded recursive field, with the hypothesis function given by applying the
named recursor in `N`. -/
theorem RuleAt.invoke (q : I.RuleAt r rl) (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (ag : AgreeOn I.headEnv (I.heads M) N) (hx : xs.length = I.gen.pre.length)
    (a : MinorArgs I ((I.branches q.c).get q.j) vs ws I.gen.pre.length fs)
    {i t n : Nat} {e : Expr} (mem : (i, t, n) ∈ ((I.branches q.c).get q.j).calls)
    (gen : callExpr I.gen.g (classRecOf I.gen.rd.recCls I.gen.cvGs)
      (r.cvR.levelParams.map .param) (I.gen.pre.length + ((I.branches q.c).get q.j).nF)
      vs ws (i, t, n) = some e) :
    let x := (I.branches q.c).get q.j
    let d := I.gen.pre.length + x.nF
    ScB d e ∧ ∃ u, I.recField M ls xs x fs (i, t, n) = some u ∧
      ∃ name, classRecOf I.gen.rd.recCls I.gen.cvGs u.cls = some name ∧
        eval N (I.recAssign ls) (setFs (setFs σ₀ 0 xs) I.gen.pre.length fs) ρ₀ e =
          u.hypothesis fun b => appList (N name (lv (I.recAssign ls) (r.cvR.levelParams.map .param)))
            (xs ++ b.indices ++ [b.major]) := by
  let x := (I.branches q.c).get q.j
  let d := I.gen.pre.length
  let φ := I.recAssign ls
  let σ := setFs σ₀ 0 xs
  have ⟨agree, indices⟩ := (q.argumentsAgree (ψ := φ) (σ := σ) S scope ag a.length).2 i t n mem
  rw [x.calls_eq] at mem
  have ⟨hi, kind⟩ := ClassGen.recs_mem mem
  have ht := (a.order t n (ClassField.mem_of_getD kind)).1
  have hf : i < fs.length := a.length.symm ▸ hi
  have hv : i < vs.length := a.count.symm ▸ hi
  have ⟨ty, fvar, sty⟩ := a.vars _ _ (List.getElem?_eq_getElem hv)
  have fv : vs.getD i default = .fvar (d + i) ty := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some, fvar]
  obtain ⟨as, res, name, op, hn, rfl⟩ := callSymbol gen
  rw [fv]
  have sc := a.dom i hi
  have body := callScope (t := t) scope sc op (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hi _) name (r.cvR.levelParams.map .param) sty
  have bs := ScB.openPis_binders (f := I.gen.g.binder) (fun _ => rfl) op sc
  refine ⟨ScB.of_closeLams bs body, ?_⟩
  simp only [recField, hf, ht, ↓reduceDIte, Option.some.injEq, exists_eq_left']
  refine ⟨name, hn, ?_⟩
  have ⟨count, vars, _⟩ := ScB.openPis op sc
  have ⟨_, he, _⟩ := openTele_openPisAtFvars (M := N) (φ := φ) ρ₀ n (setFs σ d fs) op sc.1.fvarsBelow
  change HEq (openTele _ _ _ _ _ (as.map I.gen.g.binder)) _ at he
  have ⟨_, _, tele, idx⟩ := walkedArgs (M := N) (ψ := φ) (σ := σ) (ρ := ρ₀)
    a.fields (fun k v h => by have ⟨b, hb, _⟩ := a.vars k v h; exact ⟨b, hb⟩)
    a.data.1.fvarsBelow fs (a.length.trans a.count.symm) hv (stripPis_isSome_of_openPisAtFvars _ op)
  rw [eval_closeLams _ _ _ _ _ (closeOk_closeLams_of_scoped bs body),
    lamOfHEq (by rw [List.length_map, count]) he, tele, ← agree]
  refine lamTele_congr _ fun ys fit => ?_
  have ly := fit.length_eq
  have vals := eval_fvars_setFsAt (M := N) (φ := φ) (setFs σ d fs) ρ₀
    (fs := as) (d := d + x.nF) (fun k v h => by
      have ⟨b, hb, _⟩ := vars k v h
      exact ⟨b, hb⟩) (as := ys) (by omega)
  rw [count, ← ly, List.take_length] at vals
  have pv := readPvars (N := N) (ψ := φ) (fs := fs) scope hx ys
  rw [a.length] at pv
  change (pvars I.gen.g).map (eval N φ (setFs (setFs σ d fs) (d + x.nF) ys) ρ₀) = xs at pv
  rw [eval_mkAppN_appList, eval_const, List.map_append, List.map_append, pv, List.map_singleton,
    eval_mkAppN_appList, eval_fvar, setFs_lt _ (Nat.add_lt_add_left hi _), setFs_at fs hf,
    vals, List.map_drop, openedArgs op sc.1.fvarsBelow ys ly, idx ys ly, ← List.map_drop,
    ← indices ys ly]
  have ci : I.gen.g.cls.getD t default = I.gen.Ms[t] := I.rowEq ⟨t, ht⟩
  rw [ci, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some]
  rfl

end

section

variable {ls : List Nat} {xs fs : List V} {vs ws es : List Expr}

omit [SetTheory V] in
/-- A `mapM` over the calls, read entry by entry. -/
theorem mapCalls {α : Type} {β : Type w} {cs : List α} {gen : α → Option Expr}
    {E : Expr → V} {R : α → Option β} {F : β → V} {d : Nat}
    (run : cs.mapM gen = some es)
    (read : ∀ z ∈ cs, ∀ e, gen z = some e →
      ScB d e ∧ ∃ u, R z = some u ∧ E e = F u) :
    (∀ e ∈ es, ScB d e) ∧ es.map E = (cs.filterMap R).map F := by
  induction cs generalizing es with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at run
    subst es
    simp
  | cons z zs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨e, he, tail, ht, rfl⟩ := run
    have ⟨sc, u, hu, eq⟩ := read z List.mem_cons_self e he
    have ⟨rest, same⟩ := ih ht (fun z hz => read z (.tail _ hz))
    exact ⟨List.forall_mem_cons.mpr ⟨sc, rest⟩,
      by simp only [List.filterMap_cons, hu, List.map_cons, eq, same]⟩

/-- A function over a telescope of types has a defined spine at every fitting argument list. -/
theorem spineLam {n : Nat} {T : TeleS V n} {xs : List V}
    (ty : TeleTy T) (fit : FitsS T xs) (g : List V → V) : SpineOk (lamTele T g) xs := by
  induction T generalizing xs g with
  | nil =>
    rw [List.length_eq_zero_iff.mp fit.length_eq]
    trivial
  | cons A T ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      have ⟨ha, hf⟩ := FitsS_cons.mp fit
      have ⟨hA, hT⟩ := TeleTy_cons.mp ty
      rw [lamTele_cons, SpineOk, app_lamV ha]
      exact ⟨appliesTo_lamV hA ha, ih _ (hT x ha) hf _⟩

variable (S : I.Stored) (m : EnvModel V env) (scope : ClassGenScoped I.gen.g)
  (sound : ∀ us ys, FitsS (I.recPrefix m.M us) ys → (I.algebra m.M us ys).Sound)
  (q : I.RuleAt r rl)
include S scope

/-- **The recursive calls of a rule evaluate to the induction hypotheses**, built from the
sound algebra's value, in the recursors' model. -/
theorem Stored.calls (hl : ls.length = r.cvR.levelParams.length)
    (fit : FitsS (I.recPrefix m.M ls) xs)
    (hf : FitsS (evalTele (I.heads m.M) (I.recAssign ls) (setFs σ₀ 0 xs)
      ((I.branches q.c).get q.j).nF ρ₀ ((I.branches q.c).get q.j).tyD) fs)
    (a : MinorArgs I ((I.branches q.c).get q.j) vs ws I.gen.pre.length fs)
    (run : ((I.branches q.c).get q.j).calls.mapM (callExpr I.gen.g
      (classRecOf I.gen.rd.recCls I.gen.cvGs) (r.cvR.levelParams.map .param)
      (I.gen.pre.length + ((I.branches q.c).get q.j).nF) vs ws) = some es) :
    let x := (I.branches q.c).get q.j
    let N := (I.elimination m.M sound).values m.M
    (∀ e ∈ es, ScB (I.gen.pre.length + x.nF) e) ∧
      es.map (eval N (I.recAssign ls) (setFs (setFs σ₀ 0 xs) I.gen.pre.length fs) ρ₀) =
        (x.calls.filterMap (I.recField m.M ls xs x fs)).map fun u =>
          u.hypothesis (sound ls xs fit).value := by
  let R := I.elimination m.M sound
  have children := (sound ls xs fit).child _ _ _ (.intro q.c q.j fs hf)
  simp only [algebra, q.j.isLt, ↓reduceDIte] at children
  refine mapCalls run ?_
  intro ⟨i, t, n⟩ hz e he
  have ⟨sc, u, hu, name, lookup, eq⟩ := q.invoke (ls := ls) S scope
    (S.headsAgree m R) fit.length_eq a hz he
  refine ⟨sc, u, hu, eq.trans (lamTele_congr _ fun ys hy => ?_)⟩
  exact S.call m R q hl fit (u.call ys) lookup
    (children u (List.mem_filterMap.mpr ⟨_, hz, hu⟩) ys hy)

end

section

variable {ls : List Nat} {xs fs : List V}

/-- The generated right-hand side is well denoted in every model of the environment with the
rule-less recursors. -/
theorem RuleAt.denoted (q : I.RuleAt r rl) (b : EnvModel V I.bareEnv) (φ : Name → Nat) :
    WellDenoted b.M φ σ₀ ρ₀ q.gen := by
  have ⟨_, inf⟩ := q.inferred
  have claims := harvestClaims b.normalize b.normalize_offBase φ
  have ag : AgreeOn I.bareEnv b.normalize.M b.M := fun n hn => (b.normalize_agree n hn).symm
  exact (WD_congr_M ag ρ₀ q.resolved).mp
    (claims.infer inf (frame0_of_closed q.closed q.bound) σ₀
      (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar q.closed))).1

/-- **The generated rule's value**: in the recursors' model, the right-hand side applied to a
fitting prefix `xs` and fitting fields `fs` is the algebra's step at the sound value, and the
application's spine is defined. -/
theorem Stored.reduct (S : I.Stored) (m : EnvModel V env) (scope : ClassGenScoped I.gen.g)
    (sound : ∀ us ys, FitsS (I.recPrefix m.M us) ys → (I.algebra m.M us ys).Sound)
    (q : I.RuleAt r rl) (hl : ls.length = r.cvR.levelParams.length)
    (fit : FitsS (I.recPrefix m.M ls) xs)
    (hf : FitsS (evalTele (I.heads m.M) (I.recAssign ls) (setFs σ₀ 0 xs)
      ((I.branches q.c).get q.j).nF ρ₀ ((I.branches q.c).get q.j).tyD) fs)
    (wd : WellDenoted ((I.elimination m.M sound).values m.M) (I.recAssign ls) σ₀ ρ₀ q.gen) :
    let v := evalS ((I.elimination m.M sound).values m.M) (I.recAssign ls) q.gen
    appList v (xs ++ fs) = (I.algebra m.M ls xs).step q.c q.j fs (sound ls xs fit).value ∧
      SpineOk v (xs ++ fs) := by
  let R := I.elimination m.M sound
  let N := R.values m.M
  let φ := I.recAssign ls
  let x := (I.branches q.c).get q.j
  let s := (I.minorIndex q.c q.j).choose
  have ag := S.headsAgree m R
  have ⟨vs, res, ws, es, op, walk, gen, eq⟩ := q.form
  change openPisAtFvars x.nF x.tyD I.gen.pre.length = some (vs, res) at op
  change q.gen = closeLams (I.gen.pre ++ vs.map I.gen.g.binder) 0
    (Expr.mkAppN (I.gen.g.slotVar s) (vs ++ es)) at eq
  have a := S.callArgs scope q op walk hf.length_eq
  have ⟨sc, vals⟩ := S.calls m scope sound q hl fit hf a gen
  have ⟨_, _, _, _, pre⟩ := S.minorAt scope q.c q.j
  have lt : I.p.nP + s < I.gen.pre.length := (List.getElem?_eq_some_iff.mp pre).1
  have mem : x ∈ I.gen.g.ctors.getD q.c [] := by rw [I.branchList]; exact List.getElem_mem _
  have sd : ScB I.gen.pre.length x.tyD := (scope.tyD _ _ mem).mono a.params
  have count := a.count
  have closed : CloseOk closeLams 0 (I.gen.pre ++ vs.map I.gen.g.binder)
      (Expr.mkAppN (I.gen.g.slotVar s) (vs ++ es)) := by
    refine closeOk_closeLams_of_scoped ?_ ?_
    · intro k b hb
      rw [Nat.zero_add]
      by_cases hk : k < I.gen.pre.length
      · rw [List.getElem?_append_left hk] at hb
        exact (ClassGen.prefixBinders_scoped scope scope.pre).2 _ _ hb
      rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at hb
      have h := ScB.openPis_binders (f := I.gen.g.binder) (fun _ => rfl) op sd _ _ hb
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt hk)] at h
      exact h
    rw [Nat.zero_add, List.length_append, List.length_map, count]
    refine ScB.mkAppN (ScB.fvar (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)) (ScB.sort _ _)) ?_
    exact List.forall_mem_append.mpr ⟨varsScope a.vars (by simp [count]), sc⟩
  have hx := fit.length_eq
  have h : FitsS (openTele N φ ρ₀ σ₀ 0 (I.gen.pre ++ vs.map I.gen.g.binder)) (xs ++ fs) := by
    rw [FitsS_openTele_append _ _ _ _ _ hx, Nat.zero_add]
    refine ⟨(visibleTele ag (q.prefix scope) 0) ▸ fit, ?_⟩
    have ⟨_, he, _⟩ := openTele_openPisAtFvars (M := N) (φ := φ) ρ₀ x.nF (setFs σ₀ 0 xs) op sd.1.fvarsBelow
    change HEq (openTele _ _ _ _ _ (vs.map I.gen.g.binder)) _ at he
    rw [FitsS_of_heq (by rw [List.length_map, count]) he,
      ← (q.argumentsAgree S scope ag hf.length_eq).1]
    exact hf
  rw [eq] at wd
  have ty := teleTy_of_wdOpen _ ((WD_closeLams _ _ _ _ _ closed).mp wd)
  change appList (eval N φ σ₀ ρ₀ q.gen) (xs ++ fs) = _ ∧ SpineOk (eval N φ σ₀ ρ₀ q.gen) _
  rw [eq]
  simp only [eval_closeLams _ _ _ _ _ closed]
  refine ⟨?_, spineLam ty h _⟩
  have fields := eval_fvars_setFsAt (M := N) (φ := φ) (setFs σ₀ 0 xs) ρ₀
    (fs := vs) (d := I.gen.pre.length) (fun k v h => by
      have ⟨b, hb, _⟩ := a.vars k v h
      exact ⟨b, hb⟩) (as := fs) (by rw [count, hf.length_eq]; omega)
  rw [count, ← hf.length_eq, List.take_length] at fields
  have minor : setFs σ₀ 0 xs (I.p.nP + s) = xs.getD (I.p.nP + s) empty := by
    have eq := setFs_at (σ := σ₀) (i := 0) xs (k := I.p.nP + s) (by rw [hx]; exact lt)
    rw [Nat.zero_add] at eq
    exact eq
  rw [appList_lamTele _ h, eval_mkAppN_appList, setFs_append, Nat.zero_add, hx, List.map_append,
    fields, vals, ClassGen.slotVar, eval_fvar]
  change appList (setFs (setFs σ₀ 0 xs) I.gen.pre.length fs (I.p.nP + s)) _ = _
  rw [setFs_lt _ lt, minor]
  simp only [Algebra.step, algebra, q.j.isLt, ↓reduceDIte]
  rfl

end

end ConLeche.Model.IndSig
