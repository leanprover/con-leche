module

public import ConLeche.Model.Inductives.RuleBeta
public import ConLeche.Model.Inductives.ClassModel
import ConLeche.Model.Env.BlockLfpTup
import ConLeche.SetModel.IdxTuple
import ConLeche.Verify.Subst
import ConLeche.Semantics.EvalGen

public section

/-!
# A stored recursor fires its rule

`Stored.fired` evaluates a stored recursor in the recursors' model at a major that decodes as
the rule's constructor: the application is the stored rule's right-hand side applied to the
prefix and the fields.  The proof joins the stored and generated types (`Stored.firing`), the
recursor's value (`Elimination.beta`, `Algebra.Sound.iota`) and the generated rule's value
(`Stored.reduct`).  `Stored.kRule` is the same for a K-like recursor, at any valid major.  The
last sections read a class's constructors in its class model (`ClassModel.entries`,
`ClassModel.domain`, `ClassModel.inject`).  `FiringLaws` and `AtPoint` consume all of it.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

/-- Instantiating the first `ds.length` Π-binders keeps the next `n`. -/
theorem instPisWith_stripPis {ds : List Expr} {e b : Expr} {n : Nat} (op : instPisWith ds e = some b)
    (h : (e.stripPis (ds.length + n)).isSome = true) : (b.stripPis n).isSome = true := by
  induction ds generalizing e with
  | nil =>
    simp only [instPisWith, Option.some.injEq] at op
    subst b
    simpa using h
  | cons d ds ih =>
    rw [List.length_cons, Nat.succ_add] at h
    obtain ⟨_, _, rfl, tail⟩ := stripPis_succ h
    exact ih op (Expr.stripPis_instantiate1_isSome _ 0 tail)

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {ls : List Nat} {xs fs : List V} {M : Name → List Nat → V} {ψ : Name → Nat}

/-- A decoded major's fields fit the branch's field telescope. -/
theorem Branch.fields {a : Call V I.gen.Ms.length} {j : Nat} (h : I.Branch M ls xs a j fs)
    (hj : j < (I.branches a.cls).length) :
    FitsS (evalTele (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) (I.branches a.cls)[j].nF ρ₀
      (I.branches a.cls)[j].tyD) fs := by
  cases h with
  | intro _ _ _ hf => exact hf

variable (S : I.Stored) (m : EnvModel V env) (scope : ClassGenScoped I.gen.g)
  (sound : ∀ us ys, FitsS (I.recPrefix m.M us) ys → (I.algebra m.M us ys).Sound)
  (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
  (d : EnvModel V I.bareEnv) (q : I.RuleAt r rl)
  {us : List Level} {x : V}

include S scope hb

/-- **Arguments of the stored recursor**: they fit its type up to the major exactly when their
first `r.rP` values are a fitting prefix and the rest are a valid call of the rule's class. -/
theorem Stored.firing (R : I.Elimination V) (hd : d.M = R.values m.M)
    (hu : us.length = r.cvR.levelParams.length) (lx : xs.length = r.mI) :
    FitsS (teleS (R.values m.M) ψ (r.mI + 1) (r.cvR.type.instantiateLevelParams r.cvR.levelParams us))
      (xs ++ [x]) ↔
      FitsS (I.recPrefix m.M (lv ψ us)) (xs.take r.rP) ∧
        (I.algebra m.M (lv ψ us) (xs.take r.rP)).Valid ⟨q.c, xs.drop r.rP, x⟩ := by
  have ag := S.headsAgree m R
  rw [← hb, ← hd] at ag
  have eq := q.fit b d ag ψ hu (Nat.le_refl _) (xs ++ [x])
  rw [hb, hd] at eq
  have le : r.rP ≤ xs.length := by rw [lx, q.major]; omega
  have h := q.full scope m.M (lv ψ us) (xs := xs.take r.rP) (args := xs.drop r.rP)
    (by rw [List.length_take, Nat.min_eq_left le]) (by rw [List.length_drop, lx]) x
  rw [List.take_append_drop] at h
  rw [eq, h]
  refine and_congr_right fun _ => ⟨fun h => .intro h.1 h.2, ?_⟩
  intro h
  cases h with
  | intro hi hx => exact ⟨hi, hx⟩

/-- **The stored recursor fires its rule**: at a major that decodes as the rule's constructor
with fields `fs`, the recursor applied to its arguments is the stored right-hand side applied to
the prefix and `fs`, whose spine is defined. -/
theorem Stored.fired (hd : d.M = (I.elimination m.M sound).values m.M)
    (hu : us.length = r.cvR.levelParams.length) (lx : xs.length = r.mI)
    (fit : FitsS (teleS d.M ψ (r.mI + 1) (r.cvR.type.instantiateLevelParams r.cvR.levelParams us))
      (xs ++ [x]))
    (branch : I.Branch m.M (lv ψ us) (xs.take r.rP) ⟨q.c, xs.drop r.rP, x⟩ q.j fs) :
    let v := evalS d.M ψ (rl.rhs.instantiateLevelParams r.cvR.levelParams us)
    appList (d.M r.cvR.name (lv ψ us)) (xs ++ [x]) = appList v (xs.take r.rP ++ fs) ∧
      SpineOk v (xs.take r.rP ++ fs) := by
  let R := I.elimination m.M sound
  have eq := S.firing m scope b hb d q R hd (ψ := ψ) (x := x) hu lx
  rw [hd] at fit
  have ⟨hp, valid⟩ := eq.mp fit
  have wd := q.denoted d (I.recAssign (lv ψ us))
  rw [hd] at wd
  have ⟨beta, spine⟩ := S.reduct (ls := lv ψ us) m scope sound q ((List.length_map _).trans hu)
    hp (branch.fields q.j.isLt) wd
  have val := (q.instantiate d ψ hu).2
  rw [hd] at val
  simp only [hd, val]
  refine ⟨?_, spine⟩
  have pos : R.position q.i = q.c := Fin.ext (Option.some.inj ((R.layout q.i).symm.trans q.slot))
  rw [S.recValue m R q.i q.record, beta]
  have split : xs ++ [x] = xs.take r.rP ++ (xs.drop r.rP ++ [x]) := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [split, appList_append, R.beta q.i _ hp, pos]
  have apply := fun {a : Call V I.gen.Ms.length} (h : (I.algebra m.M (lv ψ us)
      (xs.take r.rP)).Valid a) =>
    show appList ((sound _ _ hp).leaf a.cls) (a.indices ++ [a.major]) =
        (sound _ _ hp).value a from by
      cases h with
      | intro hi hx => exact (sound _ _ hp).apply hi hx
  exact (apply valid).trans ((sound _ _ hp).iota valid branch)

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {ls : List Nat} {xs fs : List V} {M : Name → List Nat → V} {ψ : Name → Nat}

/-- A decoded constructor is listed in the class's major with the fields' count. -/
theorem Branch.entry {a : Call V I.gen.Ms.length} {j : Nat} (h : I.Branch M ls xs a j fs) :
    ∃ cv, (I.row a.cls).ctors[j]? = some (cv, fs.length) := by
  cases h with
  | intro c j fs fit =>
    rw [fit.length_eq]
    exact ⟨_, I.branchAt c j⟩

/-- A K-like recursor's rule has no fields, and in a sound algebra every valid major of its class
decodes as the rule's constructor with no fields. -/
theorem RuleAt.singleton (q : I.RuleAt r rl) (h : r.isK = true) :
    rl.nfields = 0 ∧ ∀ {M : Name → List Nat → V} {ls xs}, (I.algebra M ls xs).Sound →
      ∀ {args : List V} {x : V}, (I.algebra M ls xs).Valid ⟨q.c, args, x⟩ →
      I.Branch M ls xs ⟨q.c, args, x⟩ q.j [] := by
  rw [q.flag] at h
  have ⟨cv, one, zero⟩ : ∃ cv, (I.row q.c).ctors = [cv] ∧ cv.2 = 0 := by
    cases hm : (I.row q.c).member with
    | none => simp [recKExpected, hm] at h
    | some t => exact recKExpected_member hm h
  have rule := I.branchAt q.c q.j
  rw [one] at rule
  have index : ∀ {k : Nat} {v}, [cv][k]? = some v → k = 0 ∧ v = cv := by
    intro k v hv
    cases k with
    | zero => exact ⟨rfl, (Option.some.inj hv).symm⟩
    | succ => exact nomatch hv
  have ⟨pos, eq⟩ := index rule
  refine ⟨q.arity.trans ((congrArg Prod.snd eq).trans zero), ?_⟩
  intro M ls xs A args x hx
  have ⟨j, fs, branch⟩ := A.induction (fun a => ∃ j fs, I.Branch M ls xs a j fs)
    (fun _ j fs hc _ => ⟨j, fs, hc⟩) _ hx
  have ⟨_, entry⟩ := branch.entry
  change (I.row q.c).ctors[j]? = _ at entry
  rw [one] at entry
  have ⟨p, e⟩ := index entry
  have empty : fs = [] := List.length_eq_zero_iff.mp ((congrArg Prod.snd e).trans zero)
  rw [empty, p, ← pos] at branch
  exact branch

/-- **A K-like recursor fires at every valid major**: its application is the rule's right-hand
side applied to the prefix. -/
theorem Stored.kRule (S : I.Stored) (m : EnvModel V env) (scope : ClassGenScoped I.gen.g)
    (sound : ∀ us ys, FitsS (I.recPrefix m.M us) ys → (I.algebra m.M us ys).Sound)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (d : EnvModel V I.bareEnv) (hd : d.M = (I.elimination m.M sound).values m.M)
    (q : I.RuleAt r rl) {us : List Level} (hu : us.length = r.cvR.levelParams.length)
    (h : r.isK = true) :
    let N := (I.elimination m.M sound).values m.M
    let rhs := evalS N ψ (rl.rhs.instantiateLevelParams r.cvR.levelParams us)
    rl.nfields = 0 ∧ ∀ (xs : List V) (x : V), xs.length = r.mI →
      FitsS (teleS N ψ (r.mI + 1) (r.cvR.type.instantiateLevelParams r.cvR.levelParams us))
        (xs ++ [x]) →
      appList (N r.cvR.name (lv ψ us)) (xs ++ [x]) = appList rhs (xs.take r.rP) ∧
        SpineOk rhs (xs.take r.rP) := by
  have ⟨zero, one⟩ := q.singleton (V := V) h
  refine ⟨zero, ?_⟩
  intro xs x lx fit
  have ⟨hp, hv⟩ := (S.firing m scope b hb d q _ hd hu lx).mp fit
  have app := S.fired m scope sound b hb d q hd hu lx
    (ψ := ψ) (x := x) (by rw [hd]; exact fit) (one (sound _ _ hp) hv)
  rw [hd, List.append_nil] at app
  exact app

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {N : Name → List Nat → V} {C : TargetMajor}

/-- The class's constructors, as the major lists them, are the class model's constructors, with
their stored names, parameter and field counts, level parameters and declarations. -/
theorem ClassModel.entries (A : ClassModel env₂ N C) :
    C.ctors.length = A.D.nctors A.t ∧ ∀ j, j < C.ctors.length →
      ∀ cv nf, C.ctors[j]? = some (cv, nf) →
        j < A.D.nctors A.t ∧ A.D.ctorName A.t j = cv.name ∧ A.D.nP = C.nPc ∧
        A.D.nF A.t j = nf ∧ cv.levelParams = A.D.lps ∧
        (cv.type.stripPis (C.nPc + nf)).isSome = true ∧
        ∃ t, env₂.find? cv.name = some (.ctorInfo cv C.nPc nf t) := by
  have ⟨p, cs, hc, len, all⟩ := A.own.ctors _ A.t.isLt
  rw [A.member, A.container, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  refine ⟨len, ?_⟩
  intro j hj cv nf hit
  have lt := Nat.lt_of_lt_of_eq hj len
  have ⟨t, h⟩ := all j hj
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hit
  rw [hit] at h
  have ⟨_, _, hc, _, levels, _⟩ := A.ok.2.2.2.1.2 _ A.t.isLt j lt
  have ⟨_, _, _, _, hh, _, _, strip, _⟩ := A.own.ctorConcl _ A.t.isLt j lt
  rw [h, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hc hh
  have name : cv.name = A.D.ctorName A.t j := Env.find?_name h
  rw [← hc.1] at levels
  rw [← hh.1, ← hh.2.1, ← hh.2.2.1] at strip
  exact ⟨lt, name.symm, hc.2.1.symm, hc.2.2.1.symm, levels,
    Option.isSome_iff_exists.mpr ⟨_, strip⟩, t, name.symm ▸ h⟩

/-- The stored declaration of a rule's constructor matches the rule's branch: its constant, its
parameter and field counts, and the level count its firing mode needs. -/
theorem RuleAt.shape (q : I.RuleAt r rl) (A : ClassModel env₂ N (I.row q.c))
    {cv : ConstantVal} {np nf : Nat} {t : Name}
    (h : env₂.find? rl.ctor = some (.ctorInfo cv np nf t)) :
    cv = ((I.branches q.c).get q.j).cv ∧ np = (I.row q.c).nPc ∧ nf = rl.nfields ∧
      (cv.type.stripPis (np + rl.nfields)).isSome = true ∧
      recFireLevelCount {rl with fire := recFire I.p r} cv.levelParams = cv.levelParams.length := by
  have hit := I.branchAt q.c q.j
  have ⟨_, _, _, _, levels, strip, _, found⟩ := A.entries.2 _
    (List.getElem?_eq_some_iff.mp hit).1 _ _ hit
  rw [q.ctor, found, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h
  rw [q.arity, ← h.1, ← h.2.1, ← h.2.2.1]
  refine ⟨rfl, rfl, rfl, strip, ?_⟩
  rw [levels, q.fire]
  unfold generatedFire
  cases (I.row q.c).member with
  | none => exact A.levels
  | some => rfl

end

section

variable {V : Type w} [SetTheory V] {env₂ : Env} {N : Name → List Nat → V}
  {C : TargetMajor} {ψ : Name → Nat} {ps fs : List V}

variable (A : ClassModel env₂ N C)

/-- A constructor's field telescope, read from its stored type at parameters `ps`, is the class
model's field telescope at the carriers. -/
theorem ClassModel.domain (hp : FitsS (A.D.params ψ) ps) {j : Nat} (hj : j < A.D.nctors A.t)
    {cv : ConstantVal} {t : Name}
    (found : env₂.find? (A.D.ctorName A.t j) = some (.ctorInfo cv A.D.nP (A.D.nF A.t j) t)) :
    TeleEq (evalTele N ψ σ₀ (A.D.nF A.t j) (pushList ps ρ₀) (piBody A.D.nP cv.type))
      (A.D.fields ψ A.t j ps (A.D.holes ψ ps (A.D.carrier ψ ps))) := by
  let D := A.D
  let n := D.nF A.t j
  let ds := nestPhs D.nP
  let hs := D.holes ψ ps (D.carrier ψ ps)
  let σ := crestVal ps hs
  have cr := A.ok.2.2.2.1
  have ⟨_, _, lookup, closed, levels, _, body, canon, _, _, _, read⟩ := cr.2 _ A.t.isLt j hj
  have cvEq := (ConstantInfo.ctorInfo.inj (Option.some.inj (found.symm.trans lookup))).1
  subst cv
  have ⟨_, _, _, _, lookup', _, _, strip, _⟩ := A.own.ctorConcl _ A.t.isLt j hj
  rw [lookup, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at lookup'
  rw [← lookup'.1, ← lookup'.2.1, ← lookup'.2.2.1] at strip
  rw [levels] at canon
  have ⟨b, op, eq⟩ := Option.map_eq_some_iff.mp canon
  have len : ds.length = D.nP := by simp [ds, nestPhs]
  have sh := Option.isSome_iff_exists.mpr (Exists.intro _ strip)
  have h := sh
  rw [show A.D.nP = ds.length from len.symm] at h
  have step := instPisWith_stripPis op h
  have closedPh : ∀ x ∈ ds, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have val : ds.map (eval N ψ σ ρ₀) = ps := by
    unfold ds nestPhs
    rw [List.map_map]
    exact crestVal_range (hs := hs) hp.length_eq
  have tele := (evalTele_instPisWith (M := N) (φ := ψ) σ ds ρ₀ n op closedPh h).1
  rw [val, len] at tele
  have irr : ∀ l, l < 0 → (σ₀ : Nat → V) l = σ l := fun _ h => absurd h (Nat.not_lt_zero _)
  have dom := (read ψ ps hs hp (by simp [hs, D, LfpDatum.holes])
    (LfpDatum.holes_mem A.ok.1.kN (lfpTuple_mem _ _ _ _).toU)).1
  rw [← eq, teleReplace (A.applied hp) hp cr.1 step] at dom
  rw [evalTele_congr_σ irr _ _ (piBody_fvarsBelow_zero closed _), ← tele]
  exact dom

/-- A constructor applied to parameters and fitting fields is the class model's encoding
`A.D.inj` of the fields. -/
theorem ClassModel.inject (hp : FitsS (A.D.params ψ) ps) {j : Nat} (hj : j < A.D.nctors A.t)
    (hf : FitsS (A.D.fields ψ A.t j ps (A.D.holes ψ ps (A.D.carrier ψ ps))) fs) :
    appList (N (A.D.ctorName A.t j) (A.D.lps.map ψ)) (ps ++ fs) = A.D.inj ψ A.t j fs := by
  have ht := Nat.lt_of_lt_of_le A.t.isLt A.ok.1.kN
  have hi := A.ok.1.resIdxFit ψ ps hp A.t ht j hj fs hf
  refine A.ok.1.ctor _ ht j ψ ps fs _ hp (ptAt_mkTower_mem hi)
    ⟨hj, hf, hi.length_eq, fun i h => ?_⟩
  rw [projS_ptAt_mkTower (A.ok.1.idxOk ψ ps hp _ ht) hi h]
  have lt := hi.length_eq.symm ▸ h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

end

end ConLeche.Model.IndSig lim
