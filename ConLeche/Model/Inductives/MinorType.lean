module

public import ConLeche.Model.Inductives.HypScope
import ConLeche.Semantics.EvalGen

public section

/-!
# The minor premise has the motive's type

`Stored.minor` discharges `Algebra.Sound.minor` for the generated algebra: the rule's
right-hand side, a minor premise applied to the fields and the induction hypotheses, inhabits
the motive at the major whenever the induction hypotheses inhabit it at the recursive calls.
The proof reads the minor premise's generated type (`MinorForm`): its field binders take the
fields, its induction hypothesis binders take the hypotheses (`MinorArgs.fit`), and its
conclusion is the motive at the major (`conclusion`).  The install proof (`blockInstall`)
passes it to `Algebra.Sound`.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {M : Name → List Nat → V}
  {ls : List Nat} {xs fs : List V}

section

/-- **The opened fields of a minor premise**: constructor `x`'s field binders opened at free
variables `vs` from depth `d`, their domains `ws` after `targetPiDomsWith`, and fields `fs` of
matching length, with the scope facts the induction hypotheses' reading needs. -/
structure MinorArgs (I : IndSig env block raw env₂) (x : ClassCtor)
    (vs ws : List Expr) (d : Nat) (fs : List V) : Prop where
  params : I.p.nP ≤ d
  data : ScB d x.tyN
  fields : targetPiDomsWith vs x.tyN = some ws
  count : vs.length = x.nF
  length : fs.length = x.nF
  /-- the opened field `k` is the free variable `d + k` -/
  vars : ∀ (k : Nat) (v : Expr), vs[k]? = some v → ∃ a, v = .fvar (d + k) a ∧ ScB (d + k) a
  dom : ∀ i, i < x.nF → ScB (d + x.nF) (ws.getD i default)
  /-- every recursive field's class has its motive before depth `d` -/
  order : ∀ t n, ClassField.recursive t n ∈ x.kinds →
    t < I.gen.Ms.length ∧ I.p.nP + (I.gen.rd.motiveSlot t).getD 0 < d

/-- An induction hypothesis type that `ClassGen.ihType` generates is the motive applied over
the opened arguments of the field's domain, closed again. -/
theorem symbol {g : ClassGen} {t i d n : Nat} {vs ws : List Expr} {e : Expr}
    (h : g.ihType d vs ws (i, t, n) = some e) :
    ∃ args res, openPisAtFvars n (ws.getD i default) d = some (args, res) ∧
      e = closeTelescope (args.map g.binder) d
        (Expr.mkAppN (g.motVar t) (res.getAppArgs.drop (g.cls.getD t default).nPc ++
          [Expr.mkAppN (vs.getD i default) args])) := by
  unfold ClassGen.ihType at h
  have ⟨⟨args, idx⟩, hs, eq⟩ := Option.bind_eq_some_iff.mp h
  unfold ClassGen.ihParts at hs
  have ⟨⟨ys, res⟩, op, same⟩ := Option.bind_eq_some_iff.mp hs
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at same eq
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨ys, res, op, eq.symm⟩

/-- **An induction hypothesis type, read**: a closed telescope of binders `bs` over the motive of
`r`'s class applied to `as`, whose binders open to `r`'s argument telescope and whose arguments
evaluate to the indices and major of `r`'s call, under any assignment that agrees with `σ` below
depth `p`. -/
inductive HypForm (I : IndSig env block raw env₂) (M : Name → List Nat → V)
    (ls : List Nat) (xs : List V) (σ : Nat → V) (p d : Nat)
    (r : RecField V I.gen.Ms.length fs) : Expr → Prop where
  | intro {bs as : List Expr} :
    (∀ (k : Nat) b, bs[k]? = some b → ScB (d + k) b) →
    ScB (d + bs.length) ((I.gen.g.motVar r.cls).mkAppN as) →
    Expr.WScoped p (closeTelescope bs d ((I.gen.g.motVar r.cls).mkAppN as)) →
    bs.length = r.arity →
    (∀ τ : Nat → V, (∀ k, k < p → τ k = σ k) →
      HEq (openTele (I.heads M) (I.recAssign ls) ρ₀ τ d bs) r.args ∧
      ∀ ys, FitsS r.args ys →
        as.map (eval (I.heads M) (I.recAssign ls) (setFs τ d ys) ρ₀) =
          (r.call ys).indices ++ [(r.call ys).major]) →
    HypForm I M ls xs σ p d r (closeTelescope bs d ((I.gen.g.motVar r.cls).mkAppN as))

variable {x : ClassCtor} {vs ws : List Expr} {d : Nat} (a : MinorArgs I x vs ws d fs)
include a

/-- Every generated induction hypothesis type reads, in the shape `HypForm`, the recursive field
`I.recField` that the same call `(i, t, n)` records. -/
theorem MinorArgs.read (M : Name → List Nat → V) (ls : List Nat) (xs : List V)
    {l : Nat} {i t n : Nat} {e : Expr} (mem : (i, t, n) ∈ x.calls)
    (gen : I.gen.g.ihType (d + x.nF + l) vs ws (i, t, n) = some e) :
    ∃ r, I.recField M ls xs x fs (i, t, n) = some r ∧
      I.p.nP + (I.gen.rd.motiveSlot r.cls).getD 0 < d ∧
      HypForm I M ls xs (setFs (setFs σ₀ 0 xs) d fs) (d + x.nF) (d + x.nF + l) r e := by
  rw [x.calls_eq] at mem
  have ⟨hi, kind⟩ := ClassGen.recs_mem mem
  have ⟨ht, slot⟩ := a.order t n (ClassField.mem_of_getD kind)
  have hfs : i < fs.length := a.length.symm ▸ hi
  have hv : i < vs.length := a.count.symm ▸ hi
  have ⟨ty, fvar, sty⟩ := a.vars _ _ (List.getElem?_eq_getElem hv)
  have fv : vs.getD i default = .fvar (d + i) ty := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some, fvar]
  obtain ⟨args, res, op, rfl⟩ := symbol gen
  let base := d + x.nF
  let σ := setFs σ₀ 0 xs
  have w := a.dom _ hi
  have sc := w.mono (Nat.le_add_right _ l)
  have ⟨len, vars, body⟩ := ScB.openPis op sc
  have ci : I.gen.g.cls.getD t default = I.gen.Ms[t] := I.rowEq ⟨t, ht⟩
  have mot : I.gen.g.motVar t = Expr.fvar (I.p.nP + (I.gen.rd.motiveSlot t).getD 0)
      (.sort .zero) := rfl
  have strip := stripPis_isSome_of_openPisAtFvars _ op
  have ⟨_, _, tele, idx⟩ := walkedArgs (M := I.heads M) (ψ := I.recAssign ls) (σ := σ) (ρ := ρ₀)
    a.fields (fun k v h => by have ⟨b, hb, _⟩ := a.vars k v h; exact ⟨b, hb⟩)
    a.data.1.fvarsBelow fs (a.length.trans a.count.symm) hv strip
  simp only [recField, hfs, ht, ↓reduceDIte, Option.some.injEq, exists_eq_left']
  have binders := ScB.openPis_binders (f := I.gen.g.binder) (fun _ => rfl) op sc
  rw [ci, fv]
  refine ⟨slot, .intro binders ?_ ?_ (by rw [List.length_map, len]) ?_⟩
  case refine_3 =>
    intro τ ag
    have ⟨_, he, _⟩ := openTele_openPisAtFvars (M := I.heads M) (φ := I.recAssign ls)
      ρ₀ n τ op sc.1.fvarsBelow
    change HEq (openTele _ _ _ _ _ (args.map I.gen.g.binder)) _ at he
    rw [evalTele_congr_σ ag _ _ w.1.fvarsBelow, tele] at he
    refine ⟨he, fun ys fit => ?_⟩
    have ly : ys.length = n := fit.length_eq
    have vals := eval_fvars_setFsAt (M := I.heads M) (φ := I.recAssign ls) τ ρ₀
      (fs := args) (d := base + l) (fun k v h => by
        have ⟨b, hb, _⟩ := vars k v h
        exact ⟨b, hb⟩) (as := ys) (by omega)
    rw [len, ← ly, List.take_length] at vals
    have hfield := setFs_lt (σ := τ) (i := d + x.nF + l) (l := d + i) ys (by omega)
    rw [List.map_append, List.map_singleton, eval_mkAppN_appList, eval_fvar, hfield,
      ag _ (by omega), setFs_at fs hfs, vals, List.map_drop, openedArgs op sc.1.fvarsBelow ys ly,
      argCongr (fvarsBelow_piBodyE n w.1.fvarsBelow) ag, idx ys ly, ← List.map_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfs, Option.getD_some]
    rfl
  all_goals
    have sm : Expr.WScoped base (I.gen.g.motVar t) := by
      rw [mot]
      exact (ScB.fvar (by unfold base; omega) (ScB.sort _ _)).1
    have sf : Expr.WScoped base (.fvar (d + i) ty) := (ScB.fvar (by unfold base; omega) sty).1
    have sb : ScB (d + x.nF + l + (args.map I.gen.g.binder).length)
        ((I.gen.g.motVar t).mkAppN (res.getAppArgs.drop I.gen.Ms[t].nPc ++
          [Expr.mkAppN (.fvar (d + i) ty) args])) := by
      rw [List.length_map, len, mot]
      refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _)) fun b hb => ?_
      rcases List.mem_append.mp hb with arg | tail
      · exact ScB.getAppArgs body _ (List.mem_of_mem_drop arg)
      obtain rfl := List.mem_singleton.mp tail
      refine ScB.mkAppN (ScB.fvar (by omega) sty) fun v hv => ?_
      have ⟨k, hk⟩ := List.getElem?_of_mem hv
      have ⟨u, eq, su⟩ := vars k v hk
      rw [eq]
      have := (List.getElem?_eq_some_iff.mp hk).1
      exact ScB.fvar (by omega) su
  · exact sb
  exact ihScope _ _ op w sm sf (ScB.of_closeTelescope binders sb).1

end

section

/-- An opened telescope of expressions `es` admits the values `F r` over `cs.filterMap R` when
each `es[k]` evaluates to `G r` for its entry `r` and each `F r` is in `G r`. -/
theorem fitMap {α : Type} {β : Type w} {ψ : Name → Nat} {d : Nat} {σ : Nat → V}
    (R : α → Option β) (F G : β → V) (cs : List α) (es : List Expr)
    (len : es.length = cs.length)
    (read : ∀ (k : Nat) z, cs[k]? = some z → ∃ e r, es[k]? = some e ∧ R z = some r ∧
      ∀ τ : Nat → V, (∀ i, i < d → τ i = σ i) → eval M ψ τ ρ₀ e = G r)
    (mem : ∀ r ∈ cs.filterMap R, F r ∈ˢ G r) :
    FitsS (openTele M ψ ρ₀ σ d es) ((cs.filterMap R).map F) := by
  suffices ∀ (b : Nat) (τ : Nat → V), d ≤ b → (∀ i, i < d → τ i = σ i) →
      FitsS (openTele M ψ ρ₀ τ b es) ((cs.filterMap R).map F) from
    this d σ (Nat.le_refl _) fun _ _ => rfl
  induction cs generalizing es with
  | nil =>
    cases es with
    | nil => exact fun _ _ _ _ => trivial
    | cons => simp at len
  | cons z zs ih =>
    have ⟨e, r, he, hr, eq⟩ := read 0 z rfl
    cases es with
    | nil => exact nomatch he
    | cons v vs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst v
      rw [List.filterMap_cons, hr] at mem ⊢
      intro b τ hb ag
      refine ⟨(eq τ ag).symm ▸ mem r List.mem_cons_self, ?_⟩
      exact ih vs (Nat.succ.inj len) (fun k => read (k + 1))
        (fun _ h => mem _ (.tail _ h)) (b + 1) (setF τ b (F r)) (by omega)
        fun i hi => (setF_lt _ (by omega)).trans (ag i hi)

/-- **The induction hypotheses fit**: the minor premise's hypothesis binders admit the
hypotheses `r.hypothesis f` when `f` inhabits the motive (a type) at every recursive call. -/
theorem MinorArgs.fit {x : ClassCtor} {vs ws ihs : List Expr} {d : Nat}
    (a : MinorArgs I x vs ws d fs)
    (gen : (List.range x.calls.length).mapM (fun l =>
      I.gen.g.ihType (d + x.nF + l) vs ws (x.calls.getD l default)) = some ihs)
    (f : Call V I.gen.Ms.length → V)
    (mem : ∀ r ∈ x.calls.filterMap (I.recField M ls xs x fs), ∀ ys, FitsS r.args ys →
      f (r.call ys) ∈ˢ (I.algebra M ls xs).result (r.call ys) ∧
      IsTy ((I.algebra M ls xs).result (r.call ys))) :
    FitsS (openTele (I.heads M) (I.recAssign ls) ρ₀
      (setFs (setFs σ₀ 0 xs) d fs) (d + x.nF) ihs)
      ((x.calls.filterMap (I.recField M ls xs x fs)).map fun r => r.hypothesis f) := by
  refine fitMap _ _ (fun r => piTele r.args fun ys => (I.algebra M ls xs).result (r.call ys))
    _ _ ((option_mapM_length gen).trans List.length_range) ?_ ?_
  · intro k z hz
    have ⟨e, he, hk⟩ := option_mapM_getElem? gen k k
      (List.getElem?_range (List.getElem?_eq_some_iff.mp hz).1)
    rw [List.getD_eq_getElem?_getD, hz, Option.getD_some] at he
    have ⟨i, t, n⟩ := z
    have ⟨r, h, slot, form⟩ := a.read M ls xs (List.mem_of_getElem? hz) he
    refine ⟨e, r, hk, h, fun τ ag => ?_⟩
    cases form with
    | intro binders body _ len read =>
      have ⟨tele, vals⟩ := read τ ag
      rw [eval_closeTelescope _ _ _ _ _ (closeOk_closeTelescope_of_scoped binders body),
        piTele_of_heq len tele]
      refine piTele_congr _ fun ys fit => ?_
      have mot : I.gen.g.motVar r.cls =
          Expr.fvar (I.p.nP + (I.gen.rd.motiveSlot r.cls).getD 0) (.sort .zero) := rfl
      rw [eval_mkAppN_appList, mot, eval_fvar, setFs_lt _ (by omega), ag _ (by omega),
        setFs_lt _ slot, vals ys fit]
      rfl
  · intro r hr
    exact lamTele_mem _ (fun ys h => (mem r hr ys h).1) fun ys h => (mem r hr ys h).2

end

section

/-- A class with a motive slot is a class of the generator. -/
theorem classBound {t s : Nat} (slot : I.gen.rd.motiveSlot t = some s) :
    t < I.gen.Ms.length := by
  have h : I.gen.Ms.length = I.gen.rd.classes.length := by
    rw [(classesNfs_run I.gen.hMs).1, (classMajors_run I.gen.hMs₀).1, mapM_ok_length I.gen.hkeys]
  rw [h]
  exact Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp
    (show (ClassRead.motPosOf I.gen.rd.slots)[t]? = some s from slot)).1 (classCount _)

omit [SetTheory V] in
/-- A minor premise slot's opened field binders form `MinorArgs`. -/
theorem minorArgs (scope : ClassGenScoped I.gen.g) (c : Nat)
    {s : Nat} {x : ClassCtor} {vs ws : List Expr} {res : Expr} {ihs : List (Nat × Nat)}
    (hx : x ∈ I.gen.g.ctors.getD c []) (slot : I.gen.g.slots[s]? = some (.minor c x.cv.name ihs))
    (op : openPisAtFvars x.nF x.tyD (I.p.nP + s) = some (vs, res))
    (walk : targetPiDomsWith vs x.tyN = some ws) (len : fs.length = x.nF)
    (dom : ∀ i, i < x.nF → ScB (I.p.nP + s + x.nF) (ws.getD i default)) :
    MinorArgs I x vs ws (I.p.nP + s) fs := by
  have ⟨_, order⟩ := scope.order _ _ _ _ slot
  have ⟨count, vars, _⟩ := ScB.openPis op ((scope.tyD _ _ hx).mono (Nat.le_add_right _ s))
  refine ⟨Nat.le_add_right _ _, (scope.tyN _ _ hx).mono (Nat.le_add_right _ _),
    walk, count, len, vars, dom, fun t n ht => ?_⟩
  have ⟨r, hr, mr⟩ := order _ hx rfl t n ht
  change I.gen.rd.motiveSlot t = some r at mr
  refine ⟨classBound mr, ?_⟩
  rw [mr, Option.getD_some]
  exact Nat.add_lt_add_left hr _

/-- **The minor premise's conclusion** evaluates to the motive at the indices of the
constructor's type and the constructor applied to the class's parameters and the fields. -/
theorem conclusion (scope : ClassGenScoped I.gen.g) (c : Fin I.gen.Ms.length)
    {d : Nat} {x : ClassCtor} {vs : List Expr} {res : Expr}
    (sc : ScB d x.tyD) (op : openPisAtFvars x.nF x.tyD d = some (vs, res))
    (slot : I.p.nP + (I.gen.rd.motiveSlot c).getD 0 < d) (len : fs.length = x.nF)
    (ys : List V) :
    eval (I.heads M) (I.recAssign ls) (setFs (setFs σ₀ 0 xs) d (fs ++ ys)) ρ₀
      (I.gen.g.conclusion c x vs res) =
      (I.algebra M ls xs).result ⟨c,
        ((piBody x.nF x.tyD).getAppArgs.drop (I.row c).nPc).map (I.localEval M ls xs fs),
        appList (I.heads M x.cv.name (lv (I.recAssign ls) (I.row c).lvls))
          (I.arguments M ls xs c ++ fs)⟩ := by
  let σ := setFs σ₀ 0 xs
  have ⟨count, vars, body⟩ := ScB.openPis op sc
  have mot : I.gen.g.motVar c = Expr.fvar (I.p.nP + (I.gen.rd.motiveSlot c).getD 0)
      (.sort .zero) := rfl
  have vals := eval_fvars_setFsAt (M := I.heads M) (φ := I.recAssign ls) σ ρ₀
    (fs := vs) (d := d) (fun k v h => by
      have ⟨b, hb, _⟩ := vars k v h
      exact ⟨b, hb⟩) (as := fs ++ ys) (by rw [List.length_append]; omega)
  rw [count, ← len, List.take_left] at vals
  have ds : (I.row c).ds.map (eval (I.heads M) (I.recAssign ls) (setFs σ d (fs ++ ys)) ρ₀) =
      I.arguments M ls xs c := by
    refine List.map_congr_left fun v hv => ?_
    rw [← I.rowEq c] at hv
    exact eval_congr_σ (fun l h => setFs_lt _ h) ρ₀
      ((scope.ds _ _ hv).mono (show I.p.nP ≤ d by omega)).1.fvarsBelow
  unfold ClassGen.conclusion
  rw [I.rowEq c, mot, eval_mkAppN_appList, eval_fvar, setFs_lt _ slot, List.map_append,
    List.map_singleton, eval_mkAppN_appList, List.map_append, ds, vals, List.map_drop,
    setFs_append, len, argCongr body.1.fvarsBelow (fun _ h => setFs_lt _ h),
    openedArgs op sc.1.fvarsBelow fs len, ← List.map_drop]
  rfl

/-- **The rule's right-hand side inhabits the motive** (`Algebra.Sound.minor` for the generated
algebra at a fitting prefix `xs`). -/
theorem Stored.minor (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (fit : FitsS (I.recPrefix M ls) xs)
    (child : ∀ a j fs, (I.algebra M ls xs).ctor a j fs →
      ∀ r ∈ (I.algebra M ls xs).fields a.cls j fs, ∀ ys, FitsS r.args ys →
        (I.algebra M ls xs).Valid (r.call ys))
    (a : Call V I.gen.Ms.length) (j : Nat) (fs : List V)
    (h : (I.algebra M ls xs).ctor a j fs) (f : Call V I.gen.Ms.length → V)
    (mem : ∀ r ∈ (I.algebra M ls xs).fields a.cls j fs, ∀ ys, FitsS r.args ys →
      f (r.call ys) ∈ˢ (I.algebra M ls xs).result (r.call ys)) :
    (I.algebra M ls xs).step a.cls j fs f ∈ˢ (I.algebra M ls xs).result a := by
  have typed := fun r hr ys hy => And.intro (mem r hr ys hy)
    (I.motiveType scope fit _ (child a j fs h r hr ys hy))
  cases h with
  | intro c k fs hf =>
    let x := (I.branches c).get k
    let s := (I.minorIndex c k).choose
    let d := I.p.nP + s
    have hx : x ∈ I.gen.g.ctors.getD c [] := by rw [I.branchList]; exact List.getElem_mem _
    have ⟨T, ihs, slot, form, pre⟩ := S.minorAt scope c k
    have ⟨⟨u, hu, mu⟩, _⟩ := scope.order _ _ _ _ slot
    have before : I.p.nP + (I.gen.rd.motiveSlot c).getD 0 < d := by
      change I.gen.rd.motiveSlot c = some u at mu
      rw [mu, Option.getD_some]
      exact Nat.add_lt_add_left hu _
    have sc : ScB d x.tyD := (scope.tyD _ _ hx).mono (Nat.le_add_right _ _)
    cases form with
    | @intro vs ws es res op walk gen dom fields body =>
      have args := minorArgs scope c hx slot op walk hf.length_eq dom
      have minor := I.prefixMem scope fit pre
      have lt : d < xs.length := by rw [fit.length_eq]; exact (List.getElem?_eq_some_iff.mp pre).1
      have val : setFs σ₀ 0 xs d = xs.getD d empty := by
        have eq := setFs_at (σ := σ₀) (i := 0) xs lt
        rw [Nat.zero_add] at eq
        exact eq
      unfold localEval at minor
      rw [pushList, eval_fvar, val, eval_closeTelescope _ _ _ _ _
        (closeOk_closeTelescope_of_scoped fields body), openAppend] at minor
      have ⟨_, eq, _⟩ := openTele_openPisAtFvars (M := I.heads M) (φ := I.recAssign ls)
        ρ₀ x.nF (setFs σ₀ 0 xs) op sc.1.fvarsBelow
      change HEq (openTele _ _ _ _ _ (vs.map I.gen.g.binder)) _ at eq
      rw [piTele_of_heq (by rw [List.length_map, args.count]) eq] at minor
      have value := appList_mem _ minor hf
      rw [List.length_map, args.count] at value
      simp only [algebra, k.isLt, ↓reduceDIte] at typed
      have applied := appList_mem _ value (args.fit gen f typed)
      rw [conclusion scope c sc op before hf.length_eq] at applied
      unfold Algebra.step
      rw [appList_append]
      simp only [algebra, k.isLt, ↓reduceDIte]
      exact applied

end

end ConLeche.Model.IndSig
