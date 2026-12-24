module

public import ConLeche.Verify.EnvWF
import ConLeche.Kernel.Inductives.BlockTail
public import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions

public section

/-!
# The GENERATED recursor stage's RUN RECORDS

ONE inversion per stage of the generated recursor stage
(`ConLeche/Kernel/Inductives/GenRec.lean`, `genRecCheck`), each returning
a record with NAMED fields.  Every proof about the stage reads these
records and never unfolds a stage.

| stage | kernel function | record / inversion |
|---|---|---|
| the classes as majors | `classMajors` | `classMajors_run` |
| the classes' table entries | `classesNfs` | `classesNfs_run` |
| one constructor's datum, `ih`s, node agreement | `classCtorOf` | `ClassCtorRun` / `classCtorOf_run` |
| every class's constructors | `classesCtors` | `classesCtors_run` |
| one recursor's generated type | `classRecTyOk` | `ClassRecTyRun` / `classRecTyOk_run` |
| every recursor's generated type | `classRecTysOk` | `classRecTysOk_run` |
| one generated rule | `classRuleOk` | `ClassRuleRun` / `classRuleOk_run` |
| every generated rule | `classRecsRulesOk` | `classRecsRulesOk_run` |
| the classes, in the pass | `checkBlockClasses` | `ClassesRun` / `checkBlockClasses_run` |
| the whole stage | `genRecCheck` | `GenStageRun` / `genRecCheck_run` |
| the stage with the pass's classes and walk | — | `GenRecRun` / `genRecRun_of` |

The records are stated at the pure operations
(`pureOps mode`).  What the UNVERIFIED pre-pass returned
(`ClassRead`) appears as data only: nothing is proved about how it was
read.
-/

namespace ConLeche

variable {mode : CheckMode}

local macro "close_throw" h:term : tactic =>
  `(tactic| exact absurd $h (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]))

/-! ## Guards -/

/-! ## The stream's recursor types -/
private theorem mapM_ok {α β ε : Type} {f : α → Except ε β} {l : List α} {l' : List β}
    (h : l.mapM f = .ok l') : l'.length = l.length ∧
    ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, l'[i]? = some b ∧ f a = .ok b := by
  induction l generalizing l' with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | cons a l ih =>
    rw [List.mapM_cons] at h
    have ⟨b, hb, h⟩ := exceptBind_ok h
    have ⟨bs, hbs, h⟩ := exceptBind_ok h
    cases h
    have ⟨len, atI⟩ := ih hbs
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro i x hx
    cases i with
    | zero => cases hx; exact ⟨b, rfl, hb⟩
    | succ i => exact atI i x hx

theorem mapM_ok_length {α β ε : Type} {f : α → Except ε β} {l : List α} {l' : List β}
    (h : l.mapM f = .ok l') : l'.length = l.length :=
  (mapM_ok h).1

theorem mapM_ok_getElem? {α β ε : Type} {f : α → Except ε β} {l : List α} {l' : List β}
    (h : l.mapM f = .ok l') :
    ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, l'[i]? = some b ∧ f a = .ok b :=
  (mapM_ok h).2

/-! ## The classes -/

/-- **One class, checked as a major**: `targetMajorOf`'s arm at the
class key's application. -/
structure ClassMajorRun (mode : CheckMode) (fe : FEnv) (p : BlockShape) (pfvs : List Expr) (key : ClassKey)
    (M : TargetMajor) : Type where
  major : TargetMajorRun (pureOps mode) fe p pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds) M
  hmaj : targetMajorOf (pureOps mode) fe p pfvs pfvs
    (Expr.mkAppN (.const key.ind key.lvls) key.ds) = .ok M

private def classMajorCheck (ops : CheckerOps CheckM) (fe : FEnv) (p : BlockShape)
    (pfvs : List Expr) (key : ClassKey) : CheckM TargetMajor := do
  let M ← targetMajorOf ops fe p pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds)
  targetMajorPins ops fe p.nP M
  pure M

private theorem classMajors_map (ops : CheckerOps CheckM) (fe : FEnv) (p : BlockShape)
    (pfvs : List Expr) :
    ∀ keys, classMajors ops fe p pfvs keys = keys.mapM (classMajorCheck ops fe p pfvs)
  | [] => rfl
  | _ :: keys => by
    simp only [classMajors, List.mapM_cons, classMajorCheck, classMajors_map ops fe p pfvs keys,
      bind_assoc, pure_bind]

/-- **`classMajors`, inverted**: one checked major per class key. -/
theorem classMajors_run {fe : FEnv} {p : BlockShape} {pfvs : List Expr} :
    ∀ {keys : List ClassKey} {Ms : List TargetMajor},
      classMajors (pureOps mode) fe p pfvs keys = .ok Ms →
      Ms.length = keys.length ∧
      ∀ (i : Nat) (key : ClassKey), keys[i]? = some key →
        ∃ M, Ms[i]? = some M ∧ Nonempty (ClassMajorRun mode fe p pfvs key M) := by
  intro keys Ms h
  rw [classMajors_map] at h
  refine ⟨mapM_ok_length h, fun i key hi => ?_⟩
  have ⟨M, atI, run⟩ := mapM_ok_getElem? h i key hi
  have ⟨_, read, rest⟩ := exceptBind_ok run
  have ⟨_, _, eq⟩ := exceptBind_ok rest
  cases eq
  have ⟨⟨R⟩, _⟩ := targetMajorOf_run read
  exact ⟨_, atI, ⟨⟨R, read⟩⟩⟩

/-- **`classMajors`, inverted**: each class's pins ran. -/
theorem classMajors_pins {fe : FEnv} {p : BlockShape} {ops : CheckerOps CheckM} {pfvs : List Expr} :
    ∀ {keys : List ClassKey} {Ms : List TargetMajor},
      classMajors ops fe p pfvs keys = .ok Ms →
      ∀ M ∈ Ms, targetMajorPins ops fe p.nP M = .ok () := by
  intro keys Ms h M hm
  rw [classMajors_map] at h
  have ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hm
  have hk : i < keys.length := mapM_ok_length h ▸ hi
  have ⟨M', atI, run⟩ := mapM_ok_getElem? h i keys[i] (List.getElem?_eq_getElem hk)
  rw [List.getElem?_eq_getElem hi, eq] at atI
  cases atI
  have ⟨_, _, rest⟩ := exceptBind_ok run
  have ⟨u, pins, eq⟩ := exceptBind_ok rest
  cases eq; cases u
  exact pins

/-- An outside class's pins: its key, typed against its telescope. -/
theorem targetMajorPins_key {fe : FEnv} {ops : CheckerOps CheckM} {rP : Nat} {M : TargetMajor}
    (h : targetMajorPins ops fe rP M = .ok ()) (hM : M.member = none) :
    familyKeyCheck ops fe.env fe.find? rP M.ind M.lvls M.ds = .ok () := by
  unfold targetMajorPins at h
  rw [hM] at h
  simp only [Option.isNone_none, ↓reduceIte] at h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  exact h

/-! ## The class keys and the classes, in the pass -/

/-- **`classKeyOf`, inverted**: the key moved to the canonical
parameters, every parameter closed below them. -/
theorem classKeyOf_run {nP : Nat} {params : List Expr} {k k' : ClassKey}
    (h : classKeyOf (m := CheckM) nP params k = .ok k') :
    k' = classKeyCanon params k ∧
    (∀ x ∈ (classKeyCanon params k).ds, x.bvarB = 0 ∧ x.fvarB ≤ nP) := by
  unfold classKeyOf at h
  simp only at h
  by_cases hg : ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ nP) = true
  case neg => rw [ite_eq_right hg] at h; close_throw h
  rw [ite_eq_left hg] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨rfl, fun x hx => ?_⟩
  have := List.all_eq_true.mp hg x hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this

/-- **The classes, read and checked** (`checkBlockClasses`, in the pass):
the pre-pass's reading `rd` of the stream's raw recursor types, the keys
made checkable `keys`, the classes `Ms` checked as majors at `fe₁`, one
per member. -/
structure ClassesRun (mode : CheckMode) (fe₁ : FEnv) (p : BlockShape)
    (params : List Expr) (rd : ClassRead)
    (Ms : List TargetMajor) : Type where
  keys : List ClassKey
  hrd : classRead p.nP (classNPcOf p fe₁) p.recs = some rd
  hkeys : rd.classes.mapM (classKeyOf (m := CheckM) p.nP params) = .ok keys
  hMs : classMajors (pureOps mode) fe₁ p params keys = .ok Ms
  hone : ∀ t, t < p.k → (Ms.filter (·.member == some t)).length = 1

theorem checkBlockClasses_run {fe₁ : FEnv} {p : BlockShape} {params : List Expr} {rd : ClassRead} {Ms : List TargetMajor}
    (h : checkBlockClasses (pureOps mode) fe₁ p params = .ok (rd, Ms)) :
    Nonempty (ClassesRun mode fe₁ p params rd Ms) := by
  unfold checkBlockClasses at h
  obtain ⟨rd', hrd, h⟩ := exceptBind_ok h
  obtain ⟨keys, hkeys, h⟩ := exceptBind_ok h
  obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
  by_cases hone : ((List.range p.k).all fun t =>
      (Ms'.filter (·.member == some t)).length == 1) = true
  case neg => rw [ite_eq_right hone] at h; close_throw h
  rw [ite_eq_left hone] at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hone
  exact ⟨⟨keys, unwrapOr_ok hrd, hkeys, hMs, hone⟩⟩

private theorem classesNfs_map (ops : CheckerOps CheckM) (env : Env) (p : BlockShape)
    (formerTys : List Expr) (tbl : List NestCtorNf) :
    ∀ Ms, classesNfs ops env p formerTys tbl Ms = Ms.mapM (fun M => do
      let nfs ← targetMajorNfs ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl
      pure { M with nfs := nfs })
  | [] => rfl
  | _ :: Ms => by
    simp only [classesNfs, List.mapM_cons, classesNfs_map ops env p formerTys tbl Ms,
      bind_assoc, pure_bind]

/-- **`classesNfs`, inverted**: the same classes, each with its table
entries (`targetMajorNfs`). -/
theorem classesNfs_run {env : Env} {p : BlockShape} {formerTys : List Expr}
    {tbl : List NestCtorNf} :
    ∀ {Ms₀ Ms : List TargetMajor},
      classesNfs (pureOps mode) env p formerTys tbl Ms₀ = .ok Ms →
      Ms.length = Ms₀.length ∧
      ∀ (i : Nat) (M₀ : TargetMajor), Ms₀[i]? = some M₀ →
        ∃ nfs, Ms[i]? = some { M₀ with nfs := nfs } ∧
          targetMajorNfs (pureOps mode) env p formerTys M₀.pfvs M₀.lvls M₀.ds M₀.ctors tbl
            = .ok nfs := by
  intro Ms₀ Ms h
  rw [classesNfs_map] at h
  refine ⟨mapM_ok_length h, fun i M hi => ?_⟩
  have ⟨_, atI, run⟩ := mapM_ok_getElem? h i M hi
  have ⟨nfs, read, eq⟩ := exceptBind_ok run
  cases eq
  exact ⟨nfs, atI, read⟩

/-! ## One class's constructors -/

/-- **One constructor of class `c`, as `classCtorOf` ran**: its entries
`E` in the class's table, the first the datum `e0`; the minor premise's
slot `s` and `ih`s; the datum's opened fields; the generator's kinds
(`classFieldsOf`); node agreement at every entry (`classFieldsAgree`). -/
structure ClassCtorRun (mode : CheckMode) (env : Env) (p : BlockShape)
    (formerTys : List Expr) (rd : ClassRead) (Ms : List TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) (x : ClassCtor) : Type where
  E : List NestCtorNf
  e0 : NestCtorNf
  s : Nat
  ihs : List (Nat × Nat)
  fvs : List Expr
  o : Expr
  hE : E = (Ms.getD c default).nfs.filter (·.ctor == ctor.1.name)
  he0 : E.head? = some e0
  hslot : classMinorSlot (m := CheckM) rd c ctor.1.name = .ok (s, ihs)
  hopen : openPisAtFvars ctor.2 e0.ty (p.nP + p.k) = some (fvs, o)
  hkinds : classFieldsOf (m := CheckM) p ctor.1.name ihs 0 fvs = .ok x.kinds
  hna : classFieldsAgree (pureOps mode) env p formerTys Ms fvs ctor.1.name E 0 x.kinds = .ok ()
  hD : instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) ctor.1) = some x.tyD
  hx : x = ⟨ctor.1, ctor.2, x.kinds, x.tyD, e0.ty⟩

/-- **`classCtorOf`, inverted.** -/
theorem classCtorOf_run {env : Env} {p : BlockShape} {formerTys : List Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {c : Nat} {ctor : ConstantVal × Nat} {x : ClassCtor}
    (h : classCtorOf (pureOps mode) env p formerTys rd Ms c ctor = .ok x) :
    Nonempty (ClassCtorRun mode env p formerTys rd Ms c ctor x) := by
  unfold classCtorOf at h
  obtain ⟨e0, he0, h⟩ := exceptBind_ok h
  obtain ⟨⟨s, ihs⟩, hslot, h⟩ := exceptBind_ok h
  obtain ⟨⟨fvs, o⟩, hopen, h⟩ := exceptBind_ok h
  simp only at h
  obtain ⟨kinds, hkinds, h⟩ := exceptBind_ok h
  obtain ⟨u', hna, h⟩ := exceptBind_ok h
  obtain ⟨tyD, hD, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨{
    E := _, e0 := e0, s := s, ihs := ihs, fvs := fvs, o := o, hE := rfl,
    he0 := unwrapOr_ok he0, hslot := hslot, hopen := unwrapOr_ok hopen,
    hkinds := hkinds,
    hna := by cases u'; exact hna, hD := unwrapOr_ok hD, hx := rfl }⟩

private theorem classCtorsOf_map (ops : CheckerOps CheckM) (env : Env) (p : BlockShape)
    (formerTys : List Expr) (rd : ClassRead) (Ms : List TargetMajor) (c : Nat) :
    ∀ cs, classCtorsOf ops env p formerTys rd Ms c cs =
      cs.mapM (classCtorOf ops env p formerTys rd Ms c)
  | [] => rfl
  | _ :: cs => by
    simp only [classCtorsOf, List.mapM_cons, classCtorsOf_map ops env p formerTys rd Ms c cs]

/-- **`classCtorsOf`, inverted**: one run per constructor of the class. -/
theorem classCtorsOf_run {env : Env} {p : BlockShape} {formerTys : List Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {c : Nat} :
    ∀ {cs : List (ConstantVal × Nat)} {xs : List ClassCtor},
      classCtorsOf (pureOps mode) env p formerTys rd Ms c cs = .ok xs →
      xs.length = cs.length ∧
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor →
        ∃ x, xs[j]? = some x ∧ Nonempty (ClassCtorRun mode env p formerTys rd Ms c ctor x) := by
  intro cs xs h
  rw [classCtorsOf_map] at h
  refine ⟨mapM_ok_length h, fun j ctor hj => ?_⟩
  have ⟨x, atJ, run⟩ := mapM_ok_getElem? h j ctor hj
  exact ⟨x, atJ, classCtorOf_run run⟩

/-- **`classesCtors`, inverted**: per class (from `c₀` on) its
constructors, one run each. -/
theorem classesCtors_run {env : Env} {p : BlockShape} {formerTys : List Expr} {rd : ClassRead}
    {Ms : List TargetMajor} :
    ∀ {c₀ : Nat} {Ms' : List TargetMajor} {xss : List (List ClassCtor)},
      classesCtors (pureOps mode) env p formerTys rd Ms c₀ Ms' = .ok xss →
      xss.length = Ms'.length ∧
      ∀ (i : Nat) (M : TargetMajor), Ms'[i]? = some M →
        ∃ xs, xss[i]? = some xs ∧
          classCtorsOf (pureOps mode) env p formerTys rd Ms (c₀ + i) M.ctors = .ok xs := by
  intro c Ms' xss h
  have run : ∀ c (ys : List TargetMajor),
      classesCtors (pureOps mode) env p formerTys rd Ms c ys = (ys.zipIdx c).mapM
        (fun (M, i) => classCtorsOf (pureOps mode) env p formerTys rd Ms i M.ctors) := by
    intro c ys
    induction ys generalizing c with
    | nil => rfl
    | cons M ys ih => simp only [classesCtors, List.zipIdx_cons, List.mapM_cons, ih]
  rw [run] at h
  refine ⟨(mapM_ok_length h).trans (by simp), fun i M hi => ?_⟩
  exact mapM_ok_getElem? h i (M, c + i) (by simp [List.getElem?_zipIdx, hi])

/-! ## The generated types -/

private theorem classConstOk_checked {env : Env} {cv : ConstantVal}
    (h : classConstOk (pureOps mode) (mkFEnv env) cv = .ok ()) :
    checkConstantVal (pureOps mode) env cv true true true = .ok () := by
  simp only [classConstOk, checkConstantVal, mkFEnv_find?, constsResolveF_eq, mkFEnv_env,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
    MonadExceptOf.throw, bind, Except.bind] at h ⊢
  repeat' split at h
  all_goals simp_all only [↓reduceIte, reduceCtorEq]

/-- **`classConstOk`, inverted** (at `mkFEnv env`) — `checkConstantVal_inv`'s
facts: the guards, and the inference of the type AS STORED. -/
theorem classConstOk_inv {env : Env} {cv : ConstantVal}
    (h : classConstOk (pureOps mode) (mkFEnv env) cv = .ok ()) :
    env.find? cv.name = none ∧
    Name.nodup cv.levelParams = true ∧
    cv.type.looseBVarsBounded 0 = true ∧
    cv.type.hasFvar = false ∧
    cv.type.allLevelParamsDefined cv.levelParams = true ∧
    cv.type.constsResolve env = true ∧
    ∃ stype u,
      inferTypeCore mode false env 0 cv.type = .ok stype ∧
      ensureSortCore mode false env 0 stype = .ok u := by
  have ⟨fresh, nodup, bound, free, t, u, lps, resolve, infer, sort⟩ :=
    checkConstantVal_inv (classConstOk_checked h)
  exact ⟨fresh, nodup, bound, free, lps, resolve, t, u, infer, sort⟩

/-- The checked constant of a `classConstOk` run is well formed
(`checkConstantVal_typeWF`'s twin). -/
theorem classConstOk_typeWF {env : Env} {cv : ConstantVal}
    (h : classConstOk (pureOps mode) (mkFEnv env) cv = .ok ()) :
    cv.type.hasFvar = false ∧
    cv.type.allLevelParamsDefined cv.levelParams = true ∧
    cv.type.constsResolve env = true ∧
    cv.type.looseBVarsBounded 0 = true := by
  obtain ⟨-, -, hlb, hfv, hlp, hcr, -, -, -, -⟩ := classConstOk_inv h
  exact ⟨hfv, hlp, hcr, hlb⟩

/-- A constant's check says its shape at a literal's name. -/
theorem classConstOk_litShapeAt {env : Env} {cv : ConstantVal}
    (h : classConstOk (pureOps mode) (mkFEnv env) cv = .ok ()) : LitShapeAt cv :=
  checkConstantVal_litShapeAt (classConstOk_checked h)

/-- **One recursor's generated type, as `classRecTyOk` ran**: the record's
member, rule prefix and major index are the generated ones; the STORED
constant `cvG` is the record's name and level parameters over the
generated type `gty`, checked (`classConstOk`, succeeding at `cvG`).
(The comparison with the stream's type is reject-only: nothing is read
from it.) -/
structure ClassRecTyRun (mode : CheckMode) (fe : FEnv) (g : ClassGen) (k : Nat)
    (rc : RecShape) (c : Nat) (cvG : ConstantVal) : Type where
  gty : Expr
  htgt : rc.tgt = (g.cls.getD c default).member.getD k
  hrP : rc.rP = g.nP + g.slots.length
  hmI : rc.mI = rc.rP + (g.cls.getD c default).nIdx
  hgty : classGenRecTy g c = some gty
  hcvG : cvG = { rc.cvR with type := gty }
  hcv : classConstOk (pureOps mode) fe cvG = .ok ()

/-- **`classRecTyOk`, inverted.** -/
theorem classRecTyOk_run {fe : FEnv} {g : ClassGen} {k : Nat} {rc : RecShape}
    {cvRi : ConstantVal} {c : Nat} {cvG : ConstantVal}
    (h : classRecTyOk (pureOps mode) fe g k rc cvRi c = .ok cvG) :
    Nonempty (ClassRecTyRun mode fe g k rc c cvG) ∧
      (pureOps mode).isDefEq fe.env 0 cvRi.type cvG.type = .ok true := by
  unfold classRecTyOk at h
  simp only at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [ite_eq_right h1] at h; close_throw h
  rw [ite_eq_left h1] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + (g.cls.getD c default).nIdx)
    = true
  case neg => rw [ite_eq_right h2] at h; close_throw h
  rw [ite_eq_left h2] at h
  obtain ⟨gty, hgty, h⟩ := exceptBind_ok h
  obtain ⟨u, hchk, h⟩ := exceptBind_ok h
  unfold classRecTyCheck at hchk
  obtain ⟨u', hcvOk, hchk⟩ := exceptBind_ok hchk
  have ⟨b, cmp, hchk⟩ := exceptBind_ok hchk
  by_cases hb : b = true
  case neg => rw [ite_eq_right hb] at hchk; close_throw hchk
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [h] at hcvOk cmp
  simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2
  exact ⟨⟨{
    gty := gty, htgt := h1, hrP := h2.1, hmI := h2.2, hgty := unwrapOr_ok hgty,
    hcvG := h.symm, hcv := hcvOk }⟩, hb ▸ cmp⟩

private theorem classRecTysOk_at {fe : FEnv} {g : ClassGen} {k : Nat}
    {rs : List RecShape} {vs : List ConstantVal} {cs : List Nat} {gs : List ConstantVal}
    (h : classRecTysOk (pureOps mode) fe g k rs vs cs = .ok gs) :
    gs.length = rs.length ∧ ∀ (i : Nat) (r : RecShape), rs[i]? = some r →
      ∃ v c cv, vs[i]? = some v ∧ cs[i]? = some c ∧ gs[i]? = some cv ∧
        classRecTyOk (pureOps mode) fe g k r v c = .ok cv := by
  induction rs generalizing vs cs gs with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ hi => nomatch hi⟩
  | cons r rs ih =>
    cases vs with
    | nil => unfold classRecTysOk at h; close_throw h
    | cons v vs =>
      cases cs with
      | nil => unfold classRecTysOk at h; close_throw h
      | cons c cs =>
        unfold classRecTysOk at h
        have ⟨x, hx, h⟩ := exceptBind_ok h
        have ⟨xs, hxs, h⟩ := exceptBind_ok h
        cases h
        have ⟨len, atI⟩ := ih hxs
        refine ⟨congrArg Nat.succ len, fun i rc hr => ?_⟩
        cases i with
        | zero => cases hr; exact ⟨v, c, x, rfl, rfl, rfl, hx⟩
        | succ i => exact atI i rc hr

private theorem classStreamRecs_map {fe : FEnv} {rs : List RecShape} {vs : List ConstantVal}
    (h : classStreamRecs (pureOps mode) fe rs = .ok vs) : vs = rs.map (·.cvR) := by
  induction rs generalizing vs with
  | nil => cases h; rfl
  | cons r rs ih =>
    unfold classStreamRecs at h
    have ⟨_, _, h⟩ := exceptBind_ok h
    have ⟨_, tail, h⟩ := exceptBind_ok h
    cases h
    rw [ih tail, List.map_cons]

theorem classStreamComparison {fe : FEnv} {g : ClassGen} {k : Nat}
    {rs : List RecShape} {cs : List Nat} {vs gs : List ConstantVal}
    (stream : classStreamRecs (pureOps mode) fe rs = .ok vs)
    (gen : classRecTysOk (pureOps mode) fe g k rs vs cs = .ok gs)
    {i : Nat} {rc : RecShape} {cv : ConstantVal} (hr : rs[i]? = some rc) (hg : gs[i]? = some cv) :
    (pureOps mode).isDefEq fe.env 0 rc.cvR.type cv.type = .ok true := by
  have ⟨v, c, cv', hv, _, hg', run⟩ := (classRecTysOk_at gen).2 i rc hr
  rw [classStreamRecs_map stream, List.getElem?_map, hr] at hv
  rw [hg] at hg'
  cases hv; cases hg'
  exact (classRecTyOk_run run).2

/-- **`classRecTysOk`, inverted**: one generated type per recursor, at the
recursor's class. -/
theorem classRecTysOk_run {fe : FEnv} {g : ClassGen} {k : Nat} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal} {cls : List Nat} {cvGs : List ConstantVal},
      classRecTysOk (pureOps mode) fe g k recs cvs cls = .ok cvGs →
      cvGs.length = recs.length ∧
      ∀ (i : Nat) (rc : RecShape), recs[i]? = some rc →
        ∃ c cvG, cls[i]? = some c ∧ cvGs[i]? = some cvG ∧
          Nonempty (ClassRecTyRun mode fe g k rc c cvG) := by
  intro rs cvs cls gs h
  have ⟨len, atI⟩ := classRecTysOk_at h
  refine ⟨len, fun i rc hi => ?_⟩
  have ⟨_, c, cv, hcvs, hc, hcv, run⟩ := atI i rc hi
  exact ⟨c, cv, hc, hcv, (classRecTyOk_run run).1⟩

/-! ## The generated rules -/

/-- **One generated rule, as `classRuleOk` ran**: the generated term
`gen` closed and STORED as generated (`out = gen`), its level
parameters the recursor's, resolved and inferred at the rule-less
recursors' environment; its λ-telescope `n` long, the λ-domains
resolving at the constructors' environment. -/
structure ClassRuleRun (mode : CheckMode) (feT feR : FEnv)
    (cvR : ConstantVal) (n : Nat) (gen out : Expr) : Type where
  rbs : List Expr
  body : Expr
  tyR : Expr
  hbv : gen.looseBVarsBounded 0 = true
  hfv : gen.hasFvar = false
  hout : out = gen
  hlp : out.allLevelParamsDefined cvR.levelParams = true
  hres : out.constsResolveF feR = true
  htyR : (pureOps mode).inferType feR.env 0 out = .ok tyR
  hstrip : out.stripLams n = some (rbs, body)
  hdoms : ∀ b ∈ rbs, b.constsResolveF feT = true

/-- **`classRuleOk`, inverted.** -/
theorem classRuleOk_run {feT feR : FEnv} {cvR : ConstantVal} 
    {n : Nat} {gen out : Expr}
    (h : classRuleOk (pureOps mode) feT feR cvR n gen = .ok out) :
    Nonempty (ClassRuleRun mode feT feR cvR n gen out) := by
  unfold classRuleOk at h
  obtain ⟨u, hc, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold classRuleCheck at hc
  by_cases hcl : (gen.looseBVarsBounded 0 && !gen.hasFvar) = true
  case neg => rw [ite_eq_right hcl] at hc; close_throw hc
  rw [ite_eq_left hcl] at hc
  simp only at hc
  by_cases hlp : gen.allLevelParamsDefined cvR.levelParams = true
  case neg => rw [ite_eq_right hlp] at hc; close_throw hc
  rw [ite_eq_left hlp] at hc
  by_cases hres : gen.constsResolveF feR = true
  case neg => rw [ite_eq_right hres] at hc; close_throw hc
  rw [ite_eq_left hres] at hc
  obtain ⟨tyR, htyR, hc⟩ := exceptBind_ok hc
  obtain ⟨⟨rbs, body⟩, hstrip, hc⟩ := exceptBind_ok hc
  simp only at hc
  by_cases hdoms : (rbs.all fun b => b.constsResolveF feT) = true
  case neg => rw [ite_eq_right hdoms] at hc; close_throw hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
  simp only [List.all_eq_true] at hdoms
  exact ⟨{
    rbs := rbs, body := body, tyR := tyR, hbv := hcl.1, hfv := hcl.2, hout := rfl,
    hlp := hlp, hres := hres, htyR := htyR, hstrip := unwrapOr_ok hstrip, hdoms := hdoms }⟩

/-- **`classRulesOk`, inverted**: one generated rule per constructor of
the class. -/
theorem classRulesOk_run {feT feR : FEnv} {g : ClassGen}
    {recOf : Nat → Option Name} {cvR : ConstantVal} {c : Nat} :
    ∀ {xs : List ClassCtor} {rhss : List Expr},
      classRulesOk (pureOps mode) feT feR g recOf cvR c xs = .ok rhss →
      rhss.length = xs.length ∧
      ∀ (j : Nat) (x : ClassCtor), xs[j]? = some x →
        ∃ gen rhs, rhss[j]? = some rhs ∧
          classGenRule g recOf (cvR.levelParams.map .param) c x = some gen ∧
          Nonempty (ClassRuleRun mode feT feR cvR (g.nP + g.slots.length + x.nF)
            gen rhs) := by
  intro xs rhss h
  let check (x : ClassCtor) : CheckM Expr := do
    let gen ← unwrapOr (classGenRule g recOf (cvR.levelParams.map .param) c x)
      (.invalid s!"generated recursor: the rule of {x.cv.name} calls a class whose recursor the \
        stream omits (official: unknown constant)")
    classRuleOk (pureOps mode) feT feR cvR (g.nP + g.slots.length + x.nF) gen
  have hm : ∀ ys, classRulesOk (pureOps mode) feT feR g recOf cvR c ys = ys.mapM check := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih => simp only [classRulesOk, List.mapM_cons, check, bind_assoc, ih]
  rw [hm] at h
  refine ⟨mapM_ok_length h, fun j x hj => ?_⟩
  have ⟨r, atJ, run⟩ := mapM_ok_getElem? h j x hj
  have ⟨gen, read, ok⟩ := exceptBind_ok run
  exact ⟨gen, r, atJ, unwrapOr_ok read, classRuleOk_run ok⟩

/-- **`classRecsRulesOk`, inverted**: per recursor, its generated constant,
its class and its rules. -/
theorem classRecsRulesOk_run {feT feR : FEnv} {g : ClassGen}
    {recOf : Nat → Option Name} :
    ∀ {cvGs : List ConstantVal} {cls : List Nat}
      {out : List (ConstantVal × TargetMajor × List Expr)},
      classRecsRulesOk (pureOps mode) feT feR g recOf cvGs cls = .ok out →
      out.length = min cvGs.length cls.length ∧
      ∀ (i : Nat) (cvG : ConstantVal) (c : Nat), cvGs[i]? = some cvG → cls[i]? = some c →
        ∃ rhss, out[i]? = some (cvG, g.cls.getD c default, rhss) ∧
          classRulesOk (pureOps mode) feT feR g recOf cvG c (g.ctors.getD c [])
            = .ok rhss := by
  intro cvGs cls out h
  have hm : ∀ vs cs, classRecsRulesOk (pureOps mode) feT feR g recOf vs cs =
      (vs.zip cs).mapM (fun (cv, c) => do
        let rs ← classRulesOk (pureOps mode) feT feR g recOf cv c (g.ctors.getD c [])
        pure (cv, g.cls.getD c default, rs)) := by
    intro vs
    induction vs with
    | nil => intro cs; rfl
    | cons cv vs ih =>
      intro cs
      cases cs with
      | nil => rfl
      | cons c cs =>
        simp only [classRecsRulesOk, List.zip_cons_cons, List.mapM_cons, bind_assoc, pure_bind, ih]
  rw [hm] at h
  refine ⟨(mapM_ok_length h).trans List.length_zip, fun i cv c hv hc => ?_⟩
  have ⟨_, atI, run⟩ := mapM_ok_getElem? h i (cv, c) (List.getElem?_zip_eq_some.mpr ⟨hv, hc⟩)
  have ⟨rs, read, eq⟩ := exceptBind_ok run
  cases eq
  exact ⟨rs, atI, read⟩

/-! ## The whole stage -/

/-- The generator's input as `genRecCheck` builds it (the prefix computed
by the caller). -/
@[expose] def genRecGen (p : BlockShape) (params : List Expr) (Ms : List TargetMajor)
    (formerTysC : List Expr) (rd : ClassRead) (ctors : List (List ClassCtor))
    (pre : List Expr) : ClassGen :=
  ⟨p.nP, params, Ms, formerTysC, rd.slots, ctors, structElimLevel p.elim p.large, pre⟩

/-- **The generated recursor stage, as run** — every bind of
`genRecCheck` named, on the pass's canonical parameters `params`, table
`tbl` and classes (`rd`, `Ms₀`).  `Ms` the classes with their table
entries; `ctors` the generator's constructors; `g` the generator; `cvGs`
the generated (stored) recursor constants; `out` the stored family. -/
structure GenStageRun (mode : CheckMode) (fe : FEnv) (p : BlockShape)
    (nestedBit : Bool) (params : List Expr) (tbl : List NestCtorNf) (rd : ClassRead)
    (Ms₀ : List TargetMajor) (block : List ConstantInfo)
    (out : List (ConstantVal × TargetMajor × List Expr)) : Type where
  cvRis : List ConstantVal
  Ms : List TargetMajor
  ctors : List (List ClassCtor)
  formerTysC : List Expr
  pre : List Expr
  cvGs : List ConstantVal
  /-- the records' pins -/
  pins : targetRecPins (m := CheckM) p block = .ok ()
  /-- the stream's recursor types, checked -/
  hcvRis : classStreamRecs (pureOps mode) fe p.recs = .ok cvRis
  /-- the elimination guard -/
  hk : 0 < p.k
  helim : (p.large && !blockLargeElimAllowed p (nestedBit || Ms₀.any (·.member.isNone))) = false
  /-- every class's table entries -/
  hMs : classesNfs (pureOps mode) fe.env p (p.formers.map (·.type)) tbl Ms₀ = .ok Ms
  /-- per class and constructor: datum, `ih`s, node agreement -/
  hctors : classesCtors (pureOps mode) fe.env p (p.formers.map (·.type)) rd Ms 0 Ms = .ok ctors
  /-- no minor premise beyond the classes' constructors -/
  hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum
  /-- the classes' formers -/
  hformer : Ms.mapM (classFormerTy (pureOps mode) fe p.formers) = .ok formerTysC
  /-- the shared prefix -/
  hpre : ClassGen.prefixBinders (genRecGen p params Ms formerTysC rd ctors []) = some pre
  /-- the generated types -/
  hcvGs : classRecTysOk (pureOps mode) fe (genRecGen p params Ms formerTysC rd ctors pre)
    p.k p.recs cvRis rd.recCls = .ok cvGs
  /-- the generated rules -/
  hrules : classRecsRulesOk (pureOps mode) fe (classFeR p Ms cvGs rd.recCls fe)
    (genRecGen p params Ms formerTysC rd ctors pre) (classRecOf rd.recCls cvGs)
    cvGs rd.recCls = .ok out

/-- The generator of a stage run. -/
@[expose] def GenStageRun.g {fe : FEnv} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenStageRun mode fe p nestedBit params tbl rd Ms₀ block out) : ClassGen :=
  genRecGen p params R.Ms R.formerTysC rd R.ctors R.pre

/-- **The generated recursor stage, inverted** — the ONE unfolding of
`genRecCheck`. -/
theorem genRecCheck_run {fe : FEnv} {p : BlockShape} {nestedBit : Bool} {params : List Expr}
    {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps mode) fe p nestedBit params tbl rd Ms₀ block
      = .ok out) :
    Nonempty (GenStageRun mode fe p nestedBit params tbl rd Ms₀ block out) := by
  unfold genRecCheck at h
  obtain ⟨u0, hpins, h⟩ := exceptBind_ok h
  obtain ⟨cvRis, hcvRis, h⟩ := exceptBind_ok h
  by_cases hk : 0 < p.k
  case neg => rw [ite_eq_right hk] at h; close_throw h
  rw [ite_eq_left hk] at h
  by_cases helim : (p.large && !blockLargeElimAllowed p (nestedBit || Ms₀.any (·.member.isNone)))
    = true
  case pos => rw [ite_eq_left helim] at h; close_throw h
  rw [ite_eq_right helim] at h
  obtain ⟨Ms, hMs, h⟩ := exceptBind_ok h
  obtain ⟨ctors, hctors, h⟩ := exceptBind_ok h
  by_cases hminors : ((rd.slots.filter ClassSlot.isMinor).length ==
      (ctors.map List.length).sum) = true
  case neg => rw [ite_eq_right hminors] at h; close_throw h
  rw [ite_eq_left hminors] at h
  obtain ⟨formerTysC, hformer, h⟩ := exceptBind_ok h
  obtain ⟨pre, hpre, h⟩ := exceptBind_ok h
  obtain ⟨cvGs, hcvGs, hout⟩ := exceptBind_ok h
  simp only [Bool.not_eq_true] at helim
  exact ⟨{
    cvRis := cvRis, Ms := Ms, ctors := ctors, formerTysC := formerTysC, pre := pre,
    cvGs := cvGs, pins := by cases u0; exact hpins, hcvRis := hcvRis,
    hk := hk, helim := helim, hMs := hMs, hctors := hctors,
    hminors := by simpa using hminors, hformer := hformer,
    hpre := unwrapOr_ok hpre, hcvGs := hcvGs, hrules := hout }⟩

/-- **The generated recursor stage with the pass's classes and walk** —
the record every proof about the family reads: the pass's context
(`blockNestCtx`), its classes (`checkBlockClasses`, at the formers'
environment `fe₁`), the positivity check's walk of every outside class
from the root frame's state `pos` (`nestSeeds`), and the stage's run on
the resulting table. -/
structure GenRecRun (mode : CheckMode) (fe₁ : FEnv) (env₁ : Env) (fe : FEnv)
    (p : BlockShape) (nestedBit : Bool) (pos : NestState)
    (block : List ConstantInfo)
    (out : List (ConstantVal × TargetMajor × List Expr)) : Type where
  cvRis : List ConstantVal
  rd : ClassRead
  ctx : NestCtx
  holes : List Expr
  keys : List ClassKey
  Ms₀ : List TargetMajor
  st : NestState
  Ms : List TargetMajor
  ctors : List (List ClassCtor)
  formerTysC : List Expr
  pre : List Expr
  cvGs : List ConstantVal
  /-- the records' pins -/
  pins : targetRecPins (m := CheckM) p block = .ok ()
  /-- the stream's recursor types, checked -/
  hcvRis : classStreamRecs (pureOps mode) fe p.recs = .ok cvRis
  /-- the pre-pass on the stream's RAW recursor types (UNVERIFIED: data only) -/
  hrd : classRead p.nP (classNPcOf p fe₁) p.recs = some rd
  /-- the block's canonical parameters and holes (the positivity check's context) -/
  hctx : blockNestCtx (m := CheckM) p fe₁.find? = .ok (ctx, holes)
  /-- the class keys, moved to the canonical parameters -/
  hkeys : rd.classes.mapM (classKeyOf (m := CheckM) p.nP ctx.params) = .ok keys
  /-- the classes, each a checked major over the canonical parameters -/
  hMs₀ : classMajors (pureOps mode) fe₁ p ctx.params keys = .ok Ms₀
  /-- one class per member -/
  hone : ∀ t, t < p.k → (Ms₀.filter (·.member == some t)).length = 1
  /-- the elimination guard -/
  hk : 0 < p.k
  helim : (p.large && !blockLargeElimAllowed p (nestedBit || Ms₀.any (·.member.isNone))) = false
  /-- the outside classes, walked at the formers' environment from the root frame's state -/
  hst : nestSeeds (pureOps mode) env₁ ctx (classSeeds ctx holes Ms₀) pos = .ok st
  /-- every class's table entries -/
  hMs : classesNfs (pureOps mode) fe.env p (p.formers.map (·.type)) st.ctorNfs.toList Ms₀ = .ok Ms
  /-- per class and constructor: datum, `ih`s, node agreement -/
  hctors : classesCtors (pureOps mode) fe.env p (p.formers.map (·.type)) rd Ms 0 Ms = .ok ctors
  /-- no minor premise beyond the classes' constructors -/
  hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum
  /-- the classes' formers -/
  hformer : Ms.mapM (classFormerTy (pureOps mode) fe p.formers) = .ok formerTysC
  /-- the shared prefix -/
  hpre : ClassGen.prefixBinders (genRecGen p ctx.params Ms formerTysC rd ctors []) = some pre
  /-- the generated types -/
  hcvGs : classRecTysOk (pureOps mode) fe (genRecGen p ctx.params Ms formerTysC rd ctors pre)
    p.k p.recs cvRis rd.recCls = .ok cvGs
  /-- the generated rules -/
  hrules : classRecsRulesOk (pureOps mode) fe (classFeR p Ms cvGs rd.recCls fe)
    (genRecGen p ctx.params Ms formerTysC rd ctors pre) (classRecOf rd.recCls cvGs)
    cvGs rd.recCls = .ok out

/-- The generator of a run. -/
@[expose] def GenRecRun.g {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    {nestedBit : Bool} {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun mode fe₁ env₁ fe p nestedBit pos block out) :
    ClassGen :=
  genRecGen p R.ctx.params R.Ms R.formerTysC R.rd R.ctors R.pre

/-- **The record from the pass and the stage**: the context, the classes
and the walk of the outside classes are the pass's; the stage ran on the
walk's table. -/
theorem genRecRun_of {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    {nestedBit : Bool} {pos : NestState}
    {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    {ctx : NestCtx} {holes : List Expr} {rd : ClassRead} {Ms₀ : List TargetMajor}
    {st : NestState}
    (hctx : blockNestCtx (m := CheckM) p fe₁.find? = .ok (ctx, holes))
    (hcls : checkBlockClasses (pureOps mode) fe₁ p ctx.params = .ok (rd, Ms₀))
    (hst : nestSeeds (pureOps mode) env₁ ctx (classSeeds ctx holes Ms₀) pos = .ok st)
    (h : genRecCheck (pureOps mode) fe p nestedBit ctx.params st.ctorNfs.toList rd
      Ms₀ block = .ok out) :
    Nonempty (GenRecRun mode fe₁ env₁ fe p nestedBit pos block out) := by
  have ⟨C⟩ := checkBlockClasses_run hcls
  have ⟨S⟩ := genRecCheck_run h
  exact ⟨{
    cvRis := S.cvRis, rd := rd, ctx := ctx, holes := holes, keys := C.keys, Ms₀ := Ms₀, st := st,
    Ms := S.Ms, ctors := S.ctors, formerTysC := S.formerTysC, pre := S.pre, cvGs := S.cvGs,
    pins := S.pins, hcvRis := S.hcvRis, hrd := C.hrd, hctx := hctx, hkeys := C.hkeys,
    hMs₀ := C.hMs,
    hone := C.hone, hk := S.hk, helim := S.helim, hst := hst, hMs := S.hMs,
    hctors := S.hctors, hminors := S.hminors, hformer := S.hformer, hpre := S.hpre,
    hcvGs := S.hcvGs, hrules := S.hrules }⟩

/-- **The stored recursors are fresh**: every generated constant was
checked (`classConstOk`) at the constructors' environment, whose first
guard is its name's absence there. -/
theorem genRecCheck_out_fresh {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps mode) (mkFEnv env) p nestedBit params tbl rd Ms₀
      block = .ok out) :
    ∀ o ∈ out, env.find? o.1.name = none := by
  have ⟨R⟩ := genRecCheck_run h
  have ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  have ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  intro o ho
  obtain ⟨i, hoi⟩ := List.getElem?_of_mem ho
  have hil : i < p.recs.length := by
    have := (List.getElem?_eq_some_iff.mp hoi).1; rw [hlenO] at this; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i p.recs[i] (List.getElem?_eq_getElem hil)
  obtain ⟨rhss, hoi', -⟩ := hallO i cvG c hG hc
  rw [hoi] at hoi'
  obtain rfl := Option.some.inj hoi'
  exact (classConstOk_inv T.hcv).1

section Run

variable {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
  {nb : Bool} {pos : NestState} {block : List ConstantInfo}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **A rule's right-hand side binds the rule prefix and its constructor's fields**, at a stage
run: its `stripLams` at `rulePrefixAt j + ctor.2` succeeds. -/
theorem genStageRuleBinds {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} (R : GenStageRun mode fe p nb params tbl rd Ms₀ block out)
    {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (tgtRs out)[j]? = some r) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : r.2.2.2[i]? = some ctor) {rhs : Expr} (hrhs : r.2.1[i]? = some rhs) :
    p.rulePrefixAt j ≤ p.majorIdxAt j ∧
      (rhs.stripLams (p.rulePrefixAt j + ctor.2)).isSome = true := by
  rw [tgtRs, List.getElem?_map] at hr
  obtain ⟨t, ho, rfl⟩ := Option.map_eq_some_iff.mp hr
  have hjo := (List.getElem?_eq_some_iff.mp ho).1
  have ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  have ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  have hjr : j < p.recs.length := by omega
  have hrc := List.getElem?_eq_getElem hjr
  have ⟨c, cvG, hc, hcvG, ⟨T⟩⟩ := hallG j p.recs[j] hrc
  have ⟨rhss, ho', hrules⟩ := hallO j cvG c hcvG hc
  rw [ho] at ho'
  obtain rfl := Option.some.inj ho'
  -- the class is one of the checked classes
  have hcM : c < R.Ms.length := by
    refine Nat.lt_of_not_le fun hge => ?_
    change (R.Ms.getD c default).ctors[i]? = some ctor at hctor
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none] at hctor
    exact nomatch hctor
  have hit := List.getElem?_eq_getElem hcM
  have ⟨xs, hxs, hcs⟩ := (classesCtors_run R.hctors).2 c _ hit
  rw [Nat.zero_add] at hcs
  change (R.Ms.getD c default).ctors[i]? = some ctor at hctor
  rw [List.getD_eq_getElem?_getD, hit, Option.getD_some] at hctor
  have ⟨x, hx, ⟨CR⟩⟩ := (classCtorsOf_run hcs).2 i ctor hctor
  have atX : (R.g.ctors.getD c [])[i]? = some x := by
    change (R.ctors.getD c [])[i]? = _
    rw [List.getD_eq_getElem?_getD, hxs, Option.getD_some]
    exact hx
  have ⟨_, rhs', hrhs', _, ⟨Q⟩⟩ := (classRulesOk_run hrules).2 i x atX
  obtain rfl : rhs = rhs' := Option.some.inj (hrhs.symm.trans hrhs')
  simp only [BlockShape.rulePrefixAt, BlockShape.majorIdxAt, List.getD_eq_getElem?_getD, hrc,
    Option.getD_some]
  refine ⟨by rw [T.hmI]; omega, ?_⟩
  have count : x.nF = ctor.2 := by rw [CR.hx]
  rw [T.hrP, ← count, Q.hstrip]
  rfl

/-- **A run's stage**: the stage's records, at the pass's context, table and classes. -/
@[expose] def GenRecRun.toStage (R : GenRecRun mode fe₁ env₁ fe p nb pos block out) :
    GenStageRun mode fe p nb R.ctx.params R.st.ctorNfs.toList R.rd R.Ms₀ block out where
  cvRis := R.cvRis
  Ms := R.Ms
  ctors := R.ctors
  formerTysC := R.formerTysC
  pre := R.pre
  cvGs := R.cvGs
  pins := R.pins
  hcvRis := R.hcvRis
  hk := R.hk
  helim := R.helim
  hMs := R.hMs
  hctors := R.hctors
  hminors := R.hminors
  hformer := R.hformer
  hpre := R.hpre
  hcvGs := R.hcvGs
  hrules := R.hrules

end Run

end ConLeche
