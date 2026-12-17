module

public import ConLeche.Model.Inductives.Interpretation
public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.Inductives.GenRecCons
public import ConLeche.Verify.Inductives.GenRecScoped

public section

/-!
# The generated recursor as an abstract recursor

The recursors are checked against the ones the checker generates (`GenRecRun`), one class per
member and per nested occurrence.  This file reads the generator's output as an `Algebra`
(`algebra`): at a level list `ls` and a value `xs` of the recursor prefix (`recPrefix`), class
`c`'s indices, majors, motive and minor premises are the generated terms read on values, and
a major decodes as constructor `j` with fields `fs` (`Branch`) when it is that constructor
applied to the class's parameters and `fs`.  `elimination` packages one sound algebra per
prefix as the block's `Elimination`.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V]
  {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig env block raw env₂)

theorem classCount (slots : List ClassSlot) :
    (ClassRead.motPosOf slots).length = (ClassRead.classes ⟨slots, []⟩).length := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    rw [show s :: ss = [s] ++ ss from rfl, ClassRead.motPosOf_append, List.length_append,
      List.length_map, ih]
    cases s <;> simp [ClassRead.classes, ClassRead.motPosOf, Nat.add_comm]

theorem within {nP : Nat} {pc : Name → Nat} {rs : List RecShape} {rd : ClassRead}
    (h : classRead nP pc rs = some rd) : ∀ c ∈ rd.recCls, c < rd.classes.length := by
  unfold classRead at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  have ⟨_, _, ⟨_, _⟩, _, slots, _, cs, hmap, he⟩ := h
  simp only [Option.pure_def, Option.some.injEq] at he
  subst rd
  intro c hc
  have ⟨_, _, h⟩ := option_mapM_mem hmap c hc
  simp only [Option.bind_eq_some_iff] at h
  have ⟨⟨_, leaf⟩, _, hh⟩ := h
  split at hh
  · exact (classCount slots) ▸ (show c < (ClassRead.motPosOf slots).length from
      classOfMotiveVar_lt hh)
  exact nomatch hh

theorem positions (i : Fin I.p.recs.length) :
    ∃ c : Fin I.gen.Ms.length, I.gen.rd.recCls[i.val]? = some c.val := by
  have ⟨c, _, h, _⟩ := (classRecTysOk_run I.gen.hcvGs).2 _ _ (List.getElem?_eq_getElem i.isLt)
  refine ⟨⟨c, ?_⟩, h⟩
  rw [(classesNfs_run I.gen.hMs).1, (classMajors_run I.gen.hMs₀).1, mapM_ok_length I.gen.hkeys]
  exact within I.gen.hrd c (List.mem_of_getElem? h)

/-- Class `c` of the generated recursor family. -/
@[expose] def row (c : Fin I.gen.Ms.length) := I.gen.Ms.get c

theorem rowRun (c : Fin I.gen.Ms.length) :
    ∃ C key, C ∈ I.gen.Ms₀ ∧ I.row c = {C with nfs := (I.row c).nfs} ∧
      Nonempty (ClassMajorRun .verified (mkFEnv I.E) I.p I.gen.ctx.params key C) := by
  have ⟨C, hc, eq, _⟩ := (genRun_Ms I.gen).2 c (I.row c) (List.getElem?_eq_getElem c.isLt)
  have ⟨len, runs⟩ := classMajors_run I.gen.hMs₀
  have lt := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hc).1 len
  have ⟨_, he, run⟩ := runs c _ (List.getElem?_eq_getElem lt)
  exact ⟨C, _, List.mem_of_getElem? hc, eq, Option.some.inj (he.symm.trans hc) ▸ run⟩

theorem rowEq (c : Fin I.gen.Ms.length) :
    I.gen.g.cls.getD c default = I.row c := by
  change I.gen.Ms.getD c default = _
  simp [List.getD_eq_getElem?_getD, c.isLt, row]

/-- Class `c`'s constructors as the generator lists them. -/
@[expose] def branches (c : Fin I.gen.Ms.length) : List ClassCtor :=
  I.gen.ctors[c.val]'(by rw [(classesCtors_run I.gen.hctors).1]; exact c.isLt)

theorem branchRun (c : Fin I.gen.Ms.length) :
    classCtorsOf (pureOps .verified) (consBlockCtors I.p.nP I.p.ctorGroups I.E) I.p
      (I.p.formers.map (·.type)) I.gen.rd I.gen.Ms c (I.row c).ctors = .ok (I.branches c) := by
  have ⟨xs, hx, run⟩ := (classesCtors_run I.gen.hctors).2 _ _ (List.getElem?_eq_getElem c.isLt)
  rw [Nat.zero_add] at run
  have lt : c.val < I.gen.ctors.length := by rw [(classesCtors_run I.gen.hctors).1]; exact c.isLt
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at hx
  subst xs
  exact run

theorem minorIndex (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length) :
    ∃ s ihs, classMinorSlot (m := CheckM) I.gen.rd c ((I.branches c).get j).cv.name = .ok (s, ihs) := by
  have ⟨len, each⟩ := classCtorsOf_run (I.branchRun c)
  have lt : j.val < (I.row c).ctors.length := Nat.lt_of_lt_of_eq j.isLt len
  have ⟨x, hx, ⟨run⟩⟩ := each _ _ (List.getElem?_eq_getElem lt)
  rw [List.getElem?_eq_getElem j.isLt, Option.some.injEq] at hx
  subst x
  have eq := congrArg ClassCtor.cv run.hx
  change ∃ s ihs, classMinorSlot (m := CheckM) I.gen.rd c (I.branches c)[j.val].cv.name = _
  rw [eq]
  exact ⟨_, _, run.hslot⟩

variable (M : Name → List Nat → V) (ls : List Nat) (xs : List V)

/-- The level assignment of the recursors' level parameters (the block's, with the
elimination level in front at a large eliminator). -/
@[expose] def recAssign := Level.assign (recLps I.p) ls

/-- The recursor prefix's value telescope: parameters, motives and minor premises. -/
@[expose] noncomputable def recPrefix : TeleS V I.gen.pre.length :=
  openTele (I.heads M) (I.recAssign ls) ρ₀ σ₀ 0 I.gen.pre

@[expose] noncomputable def localEval (fs : List V) : Expr → V :=
  eval (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) (pushList fs ρ₀)

@[expose] noncomputable def arguments (c : Fin I.gen.Ms.length) :=
  (I.row c).ds.map (I.localEval M ls xs [])

/-- The recursive field the generator records as `(i, t, n)`: field `i`, a function of `n`
arguments into class `t`. -/
@[expose] noncomputable def recField (x : ClassCtor) (fs : List V) :
    Nat × Nat × Nat → Option (RecField V I.gen.Ms.length fs)
  | (i, t, n) =>
    if hi : i < fs.length then
      if ht : t < I.gen.Ms.length then
        let w := piDom i x.tyN
        let ρ := pushList (fs.take i) ρ₀
        let σ := setFs σ₀ 0 xs
        some ⟨⟨i, hi⟩, ⟨t, ht⟩, n, evalTele (I.heads M) (I.recAssign ls) σ n ρ w, fun args =>
          ((piBody n w).getAppArgs.drop I.gen.Ms[t].nPc).map
            (eval (I.heads M) (I.recAssign ls) σ (pushList args ρ))⟩
      else none
    else none

/-- **Decoding a major**: at class `c`, constructor `j` applied to the class's parameters and
fitting fields `fs` decodes as `(j, fs)`, at the indices its type gives. -/
inductive Branch : Call V I.gen.Ms.length → Nat → List V → Prop where
  | intro (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length) (fs : List V) :
      FitsS (evalTele (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs)
        ((I.branches c).get j).nF ρ₀ ((I.branches c).get j).tyD) fs →
      Branch ⟨c, (((piBody ((I.branches c).get j).nF ((I.branches c).get j).tyD).getAppArgs.drop
        (I.row c).nPc).map (I.localEval M ls xs fs)),
        appList (I.heads M ((I.branches c).get j).cv.name (lv (I.recAssign ls) (I.row c).lvls))
          (I.arguments M ls xs c ++ fs)⟩ j fs

/-- **The generated recursor family as an `Algebra`**, at the level list `ls` and the prefix
values `xs`. -/
@[expose] noncomputable def algebra : Algebra V I.gen.Ms.length where
  count c := (I.row c).nIdx
  indices c := evalTele (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) _ ρ₀
    ((instPisWith (I.row c).ds (I.gen.formerTysC.getD c default)).getD default)
  major c args := appList (I.heads M (I.row c).ind (lv (I.recAssign ls) (I.row c).lvls))
    (I.arguments M ls xs c ++ args)
  motive c := I.localEval M ls xs [] (.fvar (I.p.nP + (I.gen.rd.motiveSlot c).getD 0) (.sort .zero))
  minor c j := if hj : j < (I.branches c).length then
    xs.getD (I.p.nP + (I.minorIndex c ⟨j, hj⟩).choose) empty
    else empty
  fields c j fs := if hj : j < (I.branches c).length then
    let x := (I.branches c)[j]
    x.calls.filterMap (I.recField M ls xs x fs)
    else []
  ctor := I.Branch M ls xs

/-- The block's `Elimination`, given that every generated algebra is sound. -/
@[expose] noncomputable def elimination
    (sound : ∀ us vs, FitsS (I.recPrefix M us) vs → (I.algebra M us vs).Sound) :
    I.Elimination V where
  pre := I.recPrefix M
  algebra := I.algebra M
  sound := sound
  position i := (I.positions i).choose
  layout i := (I.positions i).choose_spec

end ConLeche.Model.IndSig
