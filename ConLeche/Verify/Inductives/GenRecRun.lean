module

public import ConLeche.Verify.EnvWF
import ConLeche.Kernel.Inductives.BlockTail
public import ConLeche.Verify.Inductives.RecCheckRun
public import ConLeche.Verify.Inductives.BlockRecRun
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Inductives.NestScope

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

local syntax "close_throw" term : tactic
local macro_rules
  | `(tactic| close_throw $h:term) =>
    `(tactic| first
        | exact nomatch $h
        | exact absurd $h (by
            simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            exact fun hh => nomatch hh)
        | exact absurd $h
            (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]))

/-! ## Guards -/

/-! ## The stream's recursor types -/

/-! ## The classes -/

/-- **One class, checked as a major**: `targetMajorOf`'s arm at the
class key's application. -/
structure ClassMajorRun (mode : CheckMode) (fe : FEnv) (p : BlockShape) (pfvs : List Expr) (key : ClassKey)
    (M : TargetMajor) : Type where
  major : TargetMajorRun (pureOps mode) fe p pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds) M
  hmaj : targetMajorOf (pureOps mode) fe p pfvs pfvs
    (Expr.mkAppN (.const key.ind key.lvls) key.ds) = .ok M

/-- **`classMajors`, inverted**: one checked major per class key. -/
theorem classMajors_run {fe : FEnv} {p : BlockShape} {pfvs : List Expr} :
    ∀ {keys : List ClassKey} {Ms : List TargetMajor},
      classMajors (pureOps mode) fe p pfvs keys = .ok Ms →
      Ms.length = keys.length ∧
      ∀ (i : Nat) (key : ClassKey), keys[i]? = some key →
        ∃ M, Ms[i]? = some M ∧ Nonempty (ClassMajorRun mode fe p pfvs key M)
  | [], Ms, h => by
    simp only [classMajors, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i key hi => nomatch hi⟩
  | key :: keys, Ms, h => by
    unfold classMajors at h
    obtain ⟨M, hM, h⟩ := exceptBind_ok h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classMajors_run hMs
    refine ⟨by simp [hlen], fun i key' hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl : key = key' := by simpa using hi
      obtain ⟨⟨R⟩, -⟩ := targetMajorOf_run hM
      exact ⟨M, rfl, ⟨⟨R, hM⟩⟩⟩
    | succ i => simpa using hall i key' (by simpa using hi)

/-- **`classMajors`, inverted**: each class's pins ran. -/
theorem classMajors_pins {fe : FEnv} {p : BlockShape} {ops : CheckerOps CheckM} {pfvs : List Expr} :
    ∀ {keys : List ClassKey} {Ms : List TargetMajor},
      classMajors ops fe p pfvs keys = .ok Ms →
      ∀ M ∈ Ms, targetMajorPins ops fe p.nP M = .ok ()
  | [], Ms, h => by
    simp only [classMajors, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact fun _ hM => nomatch hM
  | key :: keys, Ms, h => by
    unfold classMajors at h
    obtain ⟨M, -, h⟩ := exceptBind_ok h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro M' hM'
    rcases List.mem_cons.mp hM' with rfl | hM'
    · cases u; exact hu
    · exact classMajors_pins hMs M' hM'

/-- An outside class's pins: its key, typed against its telescope. -/
theorem targetMajorPins_key {fe : FEnv} {ops : CheckerOps CheckM} {rP : Nat} {M : TargetMajor}
    (h : targetMajorPins ops fe rP M = .ok ()) (hM : M.member = none) :
    familyKeyCheck ops fe.env fe.find? rP M.ind M.lvls M.ds = .ok () := by
  unfold targetMajorPins at h
  rw [hM] at h
  simp only [Option.isNone_none, ↓reduceIte] at h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  exact h

/-- A family key check counts its levels. -/
theorem familyKeyCheck_lvls {env : Env} {find? : Name → Option ConstantInfo} {d : Nat} {c : Name}
    {cv : ConstantVal} {caps : IndCaps} (hf : find? c = some (.indInfo cv caps))
    {us : List Level} {ds : List Expr}
    (h : familyKeyCheck (pureOps .verified) env find? d c us ds = .ok ()) :
    us.length = cv.levelParams.length := by
  unfold familyKeyCheck at h
  rw [hf] at h
  by_cases hne : us.length = cv.levelParams.length
  · exact hne
  simp [hne, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h

/-- A family key check names a stored family, at its level count. -/
theorem familyKeyCheck_family {env : Env} {find? : Name → Option ConstantInfo} {d : Nat}
    {c : Name} {us : List Level} {ds : List Expr}
    (h : familyKeyCheck (pureOps .verified) env find? d c us ds = .ok ()) :
    ∃ cv caps, find? c = some (.indInfo cv caps) ∧ us.length = cv.levelParams.length := by
  cases hf : find? c with
  | none => unfold familyKeyCheck at h; rw [hf] at h; exact nomatch h
  | some ci =>
    cases ci with
    | indInfo cv caps => exact ⟨cv, caps, rfl, familyKeyCheck_lvls hf h⟩
    | _ => unfold familyKeyCheck at h; rw [hf] at h; exact nomatch h

/-- **The class check moves between environments** that agree on every
stored inductive of the first: its lookup and its constructor reading
(`targetMajorOf` reads the environment nowhere else). -/
@[expose] def ClassEnvAgree (ops : CheckerOps CheckM) (p : BlockShape) (fe₁ fe : FEnv) : Prop :=
  ∀ I cv caps, I ∉ p.memberNames → fe₁.find? I = some (.indInfo cv caps) →
    fe.find? I = fe₁.find? I ∧ targetCtorsOf fe I = targetCtorsOf fe₁ I ∧
      familyTelescope ops fe.env cv caps = familyTelescope ops fe₁.env cv caps

theorem targetCtorsOf_indInfo {fe : FEnv} {I : Name} {q : Nat × List (ConstantVal × Nat)}
    (h : targetCtorsOf fe I = some q) : ∃ cv caps, fe.find? I = some (.indInfo cv caps) := by
  unfold targetCtorsOf nestContainer at h
  dsimp only at h
  split at h
  · rename_i cv caps hf
    exact ⟨cv, caps, hf⟩
  · exact nomatch h

/-- **`targetMajorOf` moved between agreeing environments.** -/
theorem targetMajorOf_transport {ops : CheckerOps CheckM} {fe₁ fe : FEnv} {p : BlockShape}
    (hag : ClassEnvAgree ops p fe₁ fe) {pfvs fvs : List Expr} {mty : Expr}
    {M : TargetMajor}
    (h : targetMajorOf ops fe₁ p pfvs fvs mty = .ok M) :
    targetMajorOf ops fe p pfvs fvs mty = .ok M := by
  obtain ⟨⟨R⟩, hpf⟩ := targetMajorOf_run h
  cases R with
  | member I t ms hfn ht hms hpar nfs =>
    unfold targetMajorOf at h ⊢
    rw [hfn] at h ⊢
    simp only [ht] at h ⊢
    exact h
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc hment hinst hsort nfs =>
    obtain ⟨cv, caps, hf⟩ := targetCtorsOf_indInfo hct
    have hI : I ∉ p.memberNames := fun hm => by
      have := List.findIdx?_eq_none_iff.mp ht I hm
      simp at this
    obtain ⟨hfind, hctors, hfam⟩ := hag I cv caps hI hf
    have hct' : targetCtorsOf fe I = some (nPc, ctors) := by rw [hctors, hct]
    have hinst' : targetOutsideInst ops fe I us (mty.getAppArgs.take nPc) = .ok (nIdx, sI) := by
      rw [← hinst]
      unfold targetOutsideInst
      rw [hfind, hf]
      dsimp only
      rw [hfam]
    unfold targetMajorOf at h ⊢
    rw [hfn] at h ⊢
    simp only [ht] at h ⊢
    have hq : (I == quotName) = false := by simpa using hnq
    simp only [hq, hct, hct', Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [hinst] at h
    rw [hinst']
    exact h

/-- A class checked as a major, moved between agreeing environments. -/
theorem ClassMajorRun.transport {fe₁ fe : FEnv} {p : BlockShape}
    (hag : ClassEnvAgree (pureOps mode) p fe₁ fe) {pfvs : List Expr}
    {key : ClassKey} {M : TargetMajor} (C : ClassMajorRun mode fe₁ p pfvs key M) :
    Nonempty (ClassMajorRun mode fe p pfvs key M) := by
  have h := targetMajorOf_transport hag C.hmaj
  obtain ⟨⟨R⟩, -⟩ := targetMajorOf_run h
  exact ⟨⟨R, h⟩⟩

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

/-! ## The pre-pass's classes have motives -/

/-- **Every recursor's class, as the pre-pass reads it, has a motive**:
`classRead` reads a recursor's class as the motive ordinal of its
conclusion's head (`classOfMotiveVar`), an index into the very list of
motive slots `ClassRead.motiveSlot` indexes.  (A fact about the
pre-pass's OUTPUT shape, not about the stream.) -/
theorem classRead_recCls_motive {nP : Nat} {nPc : Name → Nat} {recs : List RecShape}
    {rd : ClassRead} (h : classRead nP nPc recs = some rd) :
    ∀ c ∈ rd.recCls, ∃ s, ClassRead.motiveSlot ⟨rd.slots, []⟩ c = some s := by
  unfold classRead at h
  obtain ⟨rc0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, body⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨slots, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨recCls, hrc, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨rc, -, hf⟩ := option_mapM_mem hrc c hc
  obtain ⟨⟨_, concl⟩, -, hf⟩ := Option.bind_eq_some_iff.mp hf
  simp only at hf
  split at hf
  · rename_i q _ _
    unfold classOfMotiveVar at hf
    split at hf
    · obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact ⟨_, List.getElem?_eq_getElem hlt⟩
    · exact nomatch hf
  · exact nomatch hf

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

theorem mapM_ok_length {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l'.length = l.length
  | [], l', h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, -, h⟩ := exceptBind_ok h
    obtain ⟨bs, hbs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [mapM_ok_length hbs]

theorem mapM_ok_getElem? {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
      ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, l'[i]? = some b ∧ f a = .ok b
  | [], _, _, _, _, hi => nomatch hi
  | a :: l, l', h, i, a', hi => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    obtain ⟨bs, hbs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases i with
    | zero =>
      obtain rfl : a = a' := by simpa using hi
      exact ⟨b, rfl, hb⟩
    | succ i => simpa using mapM_ok_getElem? hbs i a' (by simpa using hi)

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
            = .ok nfs
  | [], Ms, h => by
    simp only [classesNfs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i M₀ hi => nomatch hi⟩
  | M :: Ms₀, Ms, h => by
    unfold classesNfs at h
    obtain ⟨es, hes, h⟩ := exceptBind_ok h
    obtain ⟨rest, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classesNfs_run hrest
    refine ⟨by simp [hlen], fun i M₀ hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      exact ⟨es, rfl, hes⟩
    | succ i => simpa using hall i M₀ (by simpa using hi)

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

/-- **`classCtorsOf`, inverted**: one run per constructor of the class. -/
theorem classCtorsOf_run {env : Env} {p : BlockShape} {formerTys : List Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {c : Nat} :
    ∀ {cs : List (ConstantVal × Nat)} {xs : List ClassCtor},
      classCtorsOf (pureOps mode) env p formerTys rd Ms c cs = .ok xs →
      xs.length = cs.length ∧
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor →
        ∃ x, xs[j]? = some x ∧ Nonempty (ClassCtorRun mode env p formerTys rd Ms c ctor x)
  | [], xs, h => by
    simp only [classCtorsOf, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun j ctor hj => nomatch hj⟩
  | ctor :: cs, xs, h => by
    unfold classCtorsOf at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs', hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classCtorsOf_run hxs
    refine ⟨by simp [hlen], fun j ctor' hj => ?_⟩
    cases j with
    | zero =>
      obtain rfl : ctor = ctor' := by simpa using hj
      exact ⟨x, rfl, classCtorOf_run hx⟩
    | succ j => simpa using hall j ctor' (by simpa using hj)

/-- **`classesCtors`, inverted**: per class (from `c₀` on) its
constructors, one run each. -/
theorem classesCtors_run {env : Env} {p : BlockShape} {formerTys : List Expr} {rd : ClassRead}
    {Ms : List TargetMajor} :
    ∀ {c₀ : Nat} {Ms' : List TargetMajor} {xss : List (List ClassCtor)},
      classesCtors (pureOps mode) env p formerTys rd Ms c₀ Ms' = .ok xss →
      xss.length = Ms'.length ∧
      ∀ (i : Nat) (M : TargetMajor), Ms'[i]? = some M →
        ∃ xs, xss[i]? = some xs ∧
          classCtorsOf (pureOps mode) env p formerTys rd Ms (c₀ + i) M.ctors = .ok xs
  | _, [], xss, h => by
    simp only [classesCtors, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i M hi => nomatch hi⟩
  | c₀, M :: Ms', xss, h => by
    unfold classesCtors at h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    obtain ⟨xss', hxss, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classesCtors_run hxss
    refine ⟨by simp [hlen], fun i M' hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      exact ⟨xs, rfl, by simpa using hxs⟩
    | succ i =>
      obtain ⟨xs', h1, h2⟩ := hall i M' (by simpa using hi)
      exact ⟨xs', by simpa using h1, by rw [show c₀ + (i + 1) = c₀ + 1 + i by omega]; exact h2⟩

/-! ## The generated types -/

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
  unfold classConstOk at h
  simp only [mkFEnv_find?, constsResolveF_eq, mkFEnv_env] at h
  by_cases hfind : (env.find? cv.name).isSome = true
  case pos => rw [ite_eq_left hfind] at h; close_throw h
  rw [ite_eq_right hfind] at h
  by_cases hshape : litShapeOk (.axiomInfo cv) = true
  case neg => rw [ite_eq_right (by simpa using hshape)] at h; close_throw h
  rw [ite_eq_left (by simpa using hshape)] at h
  by_cases hnd : Name.nodup cv.levelParams = true
  case neg => rw [ite_eq_right (by simpa using hnd)] at h; close_throw h
  rw [ite_eq_left (by simpa using hnd)] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => rw [ite_eq_right (by simpa using hlb)] at h; close_throw h
  rw [ite_eq_left (by simpa using hlb)] at h
  by_cases hfv : cv.type.hasFvar = true
  case pos => rw [ite_eq_left hfv] at h; close_throw h
  rw [ite_eq_right hfv] at h
  by_cases hlp : cv.type.allLevelParamsDefined cv.levelParams = true
  case neg => rw [ite_eq_right (by simpa using hlp)] at h; close_throw h
  rw [ite_eq_left (by simpa using hlp)] at h
  by_cases hcr : cv.type.constsResolve env = true
  case neg => rw [ite_eq_right (by simpa using hcr)] at h; close_throw h
  rw [ite_eq_left (by simpa using hcr)] at h
  obtain ⟨stype, hst, h⟩ := exceptBind_ok h
  obtain ⟨u, hu, -⟩ := exceptBind_ok h
  refine ⟨?_, hnd, hlb, by simpa using hfv, hlp, hcr,
    stype, u, hst, hu⟩
  revert hfind; cases env.find? cv.name <;> simp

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
    (h : classConstOk (pureOps mode) (mkFEnv env) cv = .ok ()) : LitShapeAt cv := by
  refine litShapeAt_of_check ?_
  by_cases hs : litShapeOk (.axiomInfo cv) = true
  · exact hs
  exfalso
  unfold classConstOk at h
  simp only [mkFEnv_find?] at h
  by_cases hfind : (env.find? cv.name).isSome = true
  · rw [ite_eq_left hfind] at h; close_throw h
  rw [ite_eq_right hfind] at h
  rw [ite_eq_right (by simpa using hs)] at h
  close_throw h

/-- **A `classConstOk` run's facts** (`ConstChecked`): the guards and the
inference are the run's; the stored type is the checked one. -/
theorem classConstOk_checked {env : Env} {cv : ConstantVal}
    (h : classConstOk (pureOps mode) (mkFEnv env) cv = .ok ()) :
    ConstChecked mode env cv cv := by
  obtain ⟨hfr, hnd, hlb, hfv, hlp, hcr, stype, u, hinf, hsort⟩ :=
    classConstOk_inv h
  exact {
    name := rfl, lps := rfl, fresh := hfr,
    nodup := hnd, bounded := hlb, noFvar := hfv, lpsDef := hlp, resolves := hcr,
    sorted := ⟨stype, u, hinf, hsort⟩ }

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

/-- The stored constant's type is the generated one. -/
theorem ClassRecTyRun.type_eq {fe : FEnv} {g : ClassGen} {k : Nat} {rc : RecShape} {c : Nat}
    {cvG : ConstantVal} (T : ClassRecTyRun mode fe g k rc c cvG) : cvG.type = T.gty := by
  have := congrArg ConstantVal.type T.hcvG
  simpa using this

/-- **`classRecTyOk`, inverted.** -/
theorem classRecTyOk_run {fe : FEnv} {g : ClassGen} {k : Nat} {rc : RecShape}
    {cvRi : ConstantVal} {c : Nat} {cvG : ConstantVal}
    (h : classRecTyOk (pureOps mode) fe g k rc cvRi c = .ok cvG) :
    Nonempty (ClassRecTyRun mode fe g k rc c cvG) := by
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
  obtain ⟨b, -, hchk⟩ := exceptBind_ok hchk
  by_cases hb : b = true
  case neg => rw [ite_eq_right hb] at hchk; close_throw hchk
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [h] at hcvOk
  simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2
  exact ⟨{
    gty := gty, htgt := h1, hrP := h2.1, hmI := h2.2, hgty := unwrapOr_ok hgty,
    hcvG := h.symm, hcv := hcvOk }⟩

/-- **`classRecTysOk`, inverted**: one generated type per recursor, at the
recursor's class. -/
theorem classRecTysOk_run {fe : FEnv} {g : ClassGen} {k : Nat} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal} {cls : List Nat} {cvGs : List ConstantVal},
      classRecTysOk (pureOps mode) fe g k recs cvs cls = .ok cvGs →
      cvGs.length = recs.length ∧
      ∀ (i : Nat) (rc : RecShape), recs[i]? = some rc →
        ∃ c cvG, cls[i]? = some c ∧ cvGs[i]? = some cvG ∧
          Nonempty (ClassRecTyRun mode fe g k rc c cvG)
  | [], _, _, cvGs, h => by
    simp only [classRecTysOk, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i rc hi => nomatch hi⟩
  | rc :: rcs, cv :: cvs, c :: cs, cvGs, h => by
    unfold classRecTysOk at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classRecTysOk_run hxs
    refine ⟨by simp [hlen], fun i rc' hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl : rc = rc' := by simpa using hi
      exact ⟨c, x, rfl, rfl, classRecTyOk_run hx⟩
    | succ i => simpa using hall i rc' (by simpa using hi)
  | _ :: _, [], _, cvGs, h => by
    simp [classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, _ :: _, [], cvGs, h => by
    simp [classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h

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
            gen rhs)
  | [], rhss, h => by
    simp only [classRulesOk, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun j x hj => nomatch hj⟩
  | x :: xs, rhss, h => by
    unfold classRulesOk at h
    obtain ⟨gen, hgen, h⟩ := exceptBind_ok h
    obtain ⟨r, hr, h⟩ := exceptBind_ok h
    obtain ⟨rs, hrs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classRulesOk_run hrs
    refine ⟨by simp [hlen], fun j x' hj => ?_⟩
    cases j with
    | zero =>
      obtain rfl : x = x' := by simpa using hj
      exact ⟨gen, r, rfl, unwrapOr_ok hgen, classRuleOk_run hr⟩
    | succ j => simpa using hall j x' (by simpa using hj)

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
            = .ok rhss
  | [], _, out, h => by
    simp only [classRecsRulesOk, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simp, fun i cvG c hi => nomatch hi⟩
  | _ :: _, [], out, h => by
    simp only [classRecsRulesOk, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simp, fun i cvG c _ hc => nomatch hc⟩
  | cvG :: cvs, c :: cs, out, h => by
    unfold classRecsRulesOk at h
    obtain ⟨rhss, hrhss, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := classRecsRulesOk_run hxs
    refine ⟨by simp [hlen, Nat.succ_min_succ], fun i cvG' c' hi hc => ?_⟩
    cases i with
    | zero =>
      obtain rfl : cvG = cvG' := by simpa using hi
      obtain rfl : c = c' := by simpa using hc
      exact ⟨rhss, rfl, hrhss⟩
    | succ i => simpa using hall i cvG' c' (by simpa using hi) (by simpa using hc)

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

/-- **The minor slot `classMinorSlot` finds** is that constructor's. -/
theorem classMinorSlot_at {rd : ClassRead} {c : Nat} {C : Name} {s : Nat}
    {ihs : List (Nat × Nat)} (h : classMinorSlot (m := CheckM) rd c C = .ok (s, ihs)) :
    rd.slots[s]? = some (.minor c C ihs) := by
  simp only [classMinorSlot] at h
  split at h
  · rename_i x hx
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hm : (s, ihs) ∈ [(s, ihs)] := List.mem_singleton_self _
    rw [← hx] at hm
    obtain ⟨s', -, hs'⟩ := List.mem_filterMap.mp hm
    split at hs'
    · rename_i c' C' ihs' hsl
      by_cases hb : (c' == c && C' == C) = true
      · rw [ite_eq_left hb] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hsl
      · rw [ite_eq_right (by simpa using hb)] at hs'; exact nomatch hs'
    · exact nomatch hs'
  · exact nomatch h

/-- **A class's generator constructors are its constructors**, position by position: the same
constant and field count, the declared type the constant's at the class's parameters, and a
minor premise slot of its own. -/
theorem GenStageRun.classCtors {fe : FEnv} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenStageRun mode fe p nestedBit params tbl rd Ms₀ block out) {c : Nat}
    (hc : c < R.g.cls.length) :
    (R.g.ctors.getD c []).length = (R.g.cls.getD c default).ctors.length ∧
      ∀ (j : Nat) (ctor : ConstantVal × Nat), (R.g.cls.getD c default).ctors[j]? = some ctor →
        ∃ x : ClassCtor, (R.g.ctors.getD c [])[j]? = some x ∧ x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
          instPisWith (R.g.cls.getD c default).ds
            (targetCtorAt (R.g.cls.getD c default) ctor.1) = some x.tyD ∧
          ∃ (sl : Nat) (ihs : List (Nat × Nat)),
            R.g.slots[sl]? = some (ClassSlot.minor c ctor.1.name ihs) := by
  have hM : R.Ms[c]? = some (R.g.cls.getD c default) := by
    have hc' : c < R.Ms.length := hc
    show R.Ms[c]? = some (R.Ms.getD c default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']; rfl
  obtain ⟨-, hallx⟩ := classesCtors_run R.hctors
  obtain ⟨xs, hxs, hcs⟩ := hallx c _ hM
  obtain ⟨hl, hallc⟩ := classCtorsOf_run hcs
  have hxs' : R.g.ctors.getD c [] = xs := by
    show R.ctors.getD c [] = xs; rw [List.getD_eq_getElem?_getD, hxs]; rfl
  rw [hxs']
  refine ⟨hl, fun j ctor hj => ?_⟩
  obtain ⟨x, hx, ⟨CR⟩⟩ := hallc j ctor hj
  have hxe := CR.hx
  have hD := CR.hD
  have hslot := CR.hslot
  generalize CR.s = s₁ at hslot
  generalize CR.ihs = ihs₁ at hslot
  have hget : R.Ms.getD (0 + c) default = R.g.cls.getD c default := by rw [Nat.zero_add]; rfl
  rw [hget] at hD
  rw [Nat.zero_add] at hslot
  refine ⟨x, hx, by rw [hxe], by rw [hxe], hD, s₁, ihs₁, classMinorSlot_at hslot⟩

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
environment `fe₁`; `majC`: each also a checked major at the constructors'
environment `fe`), the positivity check's walk of every outside class
from the root frame's state `pos` (`nestSeeds`), and the stage's run on
the resulting table. -/
structure GenRecRun (mode : CheckMode) (fe₁ : FEnv) (env₁ : Env) (fe : FEnv)
    (p : BlockShape) (nestedBit : Bool) (pos : NestState)
    (block : List ConstantInfo)
    (out : List (ConstantVal × TargetMajor × List Expr)) : Type where
  rd : ClassRead
  ctx : NestCtx
  holes : List Expr
  keys : List ClassKey
  Ms₀ : List TargetMajor
  st : NestState
  /-- the pre-pass on the stream's RAW recursor types (UNVERIFIED: data only) -/
  hrd : classRead p.nP (classNPcOf p fe₁) p.recs = some rd
  /-- the block's canonical parameters and holes (the positivity check's context) -/
  hctx : blockNestCtx (m := CheckM) p fe₁.find? = .ok (ctx, holes)
  /-- the class keys, moved to the canonical parameters -/
  hkeys : rd.classes.mapM (classKeyOf (m := CheckM) p.nP ctx.params) = .ok keys
  /-- the classes, each a checked major over the canonical parameters -/
  hMs₀ : classMajors (pureOps mode) fe₁ p ctx.params keys = .ok Ms₀
  /-- each class, a checked major at the constructors' environment too -/
  majC : ∀ (i : Nat) (key : ClassKey), keys[i]? = some key →
    ∃ M, Ms₀[i]? = some M ∧ Nonempty (ClassMajorRun mode fe p ctx.params key M)
  /-- one class per member -/
  hone : ∀ t, t < p.k → (Ms₀.filter (·.member == some t)).length = 1
  /-- the outside classes, walked at the formers' environment from the root frame's state -/
  hst : nestSeeds (pureOps mode) env₁ ctx (classSeeds ctx holes Ms₀) pos = .ok st
  /-- the stage's run, on the walk's table (its fields: `cvRis`, `Ms`, `ctors`, `formerTysC`,
  `pre`, `cvGs`, the pins, the guards and the checks) -/
  stage : GenStageRun mode fe p nestedBit ctx.params st.ctorNfs.toList rd Ms₀ block out

/-- The generator of a run. -/
@[expose] def GenRecRun.g {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    {nestedBit : Bool} {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun mode fe₁ env₁ fe p nestedBit pos block out) :
    ClassGen :=
  R.stage.g

/-- **The record from the pass and a stage run `S`**: the context, the classes
and the walk of the outside classes are the pass's; the stage ran on the
walk's table.  `hag`: the formers' and the constructors' environments
agree on every stored inductive (the classes' check moves between them).
Its `stage` is `S` (by `rfl`). -/
@[expose] noncomputable def GenRecRun.ofStage {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    (hag : ClassEnvAgree (pureOps mode) p fe₁ fe) {nestedBit : Bool} {pos : NestState}
    {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    {ctx : NestCtx} {holes : List Expr} {rd : ClassRead} {Ms₀ : List TargetMajor}
    {st : NestState}
    (hctx : blockNestCtx (m := CheckM) p fe₁.find? = .ok (ctx, holes))
    (hcls : checkBlockClasses (pureOps mode) fe₁ p ctx.params = .ok (rd, Ms₀))
    (hst : nestSeeds (pureOps mode) env₁ ctx (classSeeds ctx holes Ms₀) pos = .ok st)
    (S : GenStageRun mode fe p nestedBit ctx.params st.ctorNfs.toList rd Ms₀ block out) :
    GenRecRun mode fe₁ env₁ fe p nestedBit pos block out :=
  let C := Classical.choice (checkBlockClasses_run hcls)
  { rd := rd, ctx := ctx, holes := holes, keys := C.keys, Ms₀ := Ms₀, st := st,
    hrd := C.hrd, hctx := hctx, hkeys := C.hkeys,
    hMs₀ := C.hMs,
    majC := fun i key hk => by
      obtain ⟨M, hM, ⟨R⟩⟩ := (classMajors_run C.hMs).2 i key hk
      exact ⟨M, hM, R.transport hag⟩,
    hone := C.hone, hst := hst, stage := S }

/-- **The record from the pass and the stage** (`GenRecRun.ofStage` at the stage's run). -/
theorem genRecRun_of {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape} (hag : ClassEnvAgree (pureOps mode) p fe₁ fe) {nestedBit : Bool} {pos : NestState}
    {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    {ctx : NestCtx} {holes : List Expr} {rd : ClassRead} {Ms₀ : List TargetMajor}
    {st : NestState}
    (hctx : blockNestCtx (m := CheckM) p fe₁.find? = .ok (ctx, holes))
    (hcls : checkBlockClasses (pureOps mode) fe₁ p ctx.params = .ok (rd, Ms₀))
    (hst : nestSeeds (pureOps mode) env₁ ctx (classSeeds ctx holes Ms₀) pos = .ok st)
    (h : genRecCheck (pureOps mode) fe p nestedBit ctx.params st.ctorNfs.toList rd
      Ms₀ block = .ok out) :
    Nonempty (GenRecRun mode fe₁ env₁ fe p nestedBit pos block out) :=
  ⟨GenRecRun.ofStage hag hctx hcls hst (Classical.choice (genRecCheck_run h))⟩

/-- **Every class checked as a major at the constructors' environment**:
`classMajors_run`'s shape, over the run's keys. -/
theorem GenRecRun.majors {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    {nestedBit : Bool} {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun mode fe₁ env₁ fe p nestedBit pos block out) :
    R.Ms₀.length = R.keys.length ∧
      ∀ (i : Nat) (key : ClassKey), R.keys[i]? = some key →
        ∃ M, R.Ms₀[i]? = some M ∧ Nonempty (ClassMajorRun mode fe p R.ctx.params key M) :=
  ⟨(classMajors_run R.hMs₀).1, R.majC⟩

/-- **A class of the run**, checked as a major (`ClassMajorRun`), with its
table entries. -/
theorem genRun_class {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {i : Nat} (hi : i < R.stage.Ms.length) :
    ∃ key M₀ nfs, R.stage.Ms[i]? = some { M₀ with nfs := nfs } ∧ R.Ms₀[i]? = some M₀ ∧
      Nonempty (ClassMajorRun .verified (mkFEnv envC) p R.ctx.params key M₀) := by
  obtain ⟨hlN, hallN⟩ := classesNfs_run R.stage.hMs
  obtain ⟨hlM, hallM⟩ := R.majors
  have hi0 : i < R.Ms₀.length := by omega
  have hik : i < R.keys.length := by omega
  obtain ⟨M, hM, hrun⟩ := hallM i _ (List.getElem?_eq_getElem hik)
  obtain ⟨nfs, hMs, -⟩ := hallN i M hM
  exact ⟨_, M, nfs, hMs, hM, hrun⟩


/-- **An outside class names a stored family at its level count** (its key's check,
`targetMajorPins`, at the formers' environment). -/
theorem GenRecRun.outFamily {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool}
    {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos block out)
    {i : Nat} {M : TargetMajor} (hM : R.g.cls[i]? = some M) (hm : M.member = none) :
    ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length := by
  have hM' : R.stage.Ms[i]? = some M := hM
  obtain ⟨hlen, hall⟩ := classesNfs_run R.stage.hMs
  have hi : i < R.Ms₀.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hM').1
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, R.Ms₀[i]? = some M₀ := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨nfs, hMs, -⟩ := hall i M₀ hM₀
  rw [hM'] at hMs
  obtain rfl := Option.some.inj hMs
  have hkey := targetMajorPins_key (classMajors_pins R.hMs₀ M₀ (List.mem_of_getElem? hM₀)) hm
  rw [show (mkFEnv env₁).find? = env₁.find? from funext (mkFEnv_find? env₁)] at hkey
  exact familyKeyCheck_family hkey

/-- The run's keys are the pre-pass's classes, one each. -/
theorem GenRecRun.keys_length {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
    {nestedBit : Bool} {pos : NestState} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun mode fe₁ env₁ fe p nestedBit pos block out) :
    R.keys.length = R.rd.classes.length :=
  mapM_ok_length R.hkeys

/-- **The stored recursors are fresh**: every generated constant was
checked (`classConstOk`) at the constructors' environment, whose first
guard is its name's absence there. -/
theorem genRecCheck_out_fresh {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps mode) (mkFEnv env) p nestedBit params tbl rd Ms₀
      block = .ok out) :
    ∀ o ∈ out, env.find? o.1.name = none := by
  obtain ⟨R⟩ := genRecCheck_run h
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run hrules
  intro o ho
  obtain ⟨i, hoi⟩ := List.getElem?_of_mem ho
  have hil : i < p.recs.length := by
    have := (List.getElem?_eq_some_iff.mp hoi).1; rw [hlenO] at this; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i p.recs[i] (List.getElem?_eq_getElem hil)
  obtain ⟨rhss, hoi', -⟩ := hallO i cvG c hG hc
  rw [hoi] at hoi'
  obtain rfl := Option.some.inj hoi'
  obtain ⟨hfr, -, -, -, -, -, -, -, -, -⟩ := classConstOk_inv T.hcv
  show env.find? cvG.name = none
  exact hfr

section Run

variable {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape}
  {nb : Bool} {pos : NestState} {block : List ConstantInfo}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The generated stage at one stored `(recursor, constructor)` pair**, at a stage run:
the `j`-th recursor's record `rc`, class `c` and generated type run; the
class's `i`-th constructor `x` as the generator read it (declared fields
`ctor.2`); the generated rule `gen` and its run, whose output (`gen`
itself) is the stored rule. -/
theorem genStageRuleAt {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} (R : GenStageRun mode fe p nb params tbl rd Ms₀ block out)
    {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (tgtRs out)[j]? = some r) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : r.2.2.2[i]? = some ctor) {rhs : Expr} (hrhs : r.2.1[i]? = some rhs) :
    ∃ (rc : RecShape) (c : Nat) (x : ClassCtor) (gen : Expr),
      p.recs[j]? = some rc ∧ rd.recCls[j]? = some c ∧ R.cvGs[j]? = some r.1 ∧
      out[j]? = some (r.1, R.g.cls.getD c default, r.2.1) ∧
      r.2.2.2 = (R.g.cls.getD c default).ctors ∧
      c < R.Ms.length ∧
      (R.g.ctors.getD c [])[i]? = some x ∧
      Nonempty (ClassCtorRun mode fe.env p (p.formers.map (·.type)) rd R.Ms c ctor x) ∧
      Nonempty (ClassRecTyRun mode fe R.g p.k rc c r.1) ∧
      x.nF = ctor.2 ∧ x.cv = ctor.1 ∧
      classGenRule R.g (classRecOf rd.recCls R.cvGs)
        (r.1.levelParams.map .param) c x = some gen ∧
      Nonempty (ClassRuleRun mode fe (classFeR p R.Ms R.cvGs rd.recCls fe)
        r.1
        (R.g.nP + R.g.slots.length + x.nF) gen rhs) := by
  obtain ⟨t, ho, rfl⟩ : ∃ t, out[j]? = some t ∧ r = (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    simp only [tgtRs, List.getElem?_map] at hr
    cases ho : out[j]? with
    | none => rw [ho] at hr; exact nomatch hr
    | some t => rw [ho] at hr; exact ⟨t, rfl, (Option.some.inj hr).symm⟩
  have hjo : j < out.length := (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  have hjr : j < p.recs.length := by
    have := Nat.min_le_left R.cvGs.length rd.recCls.length
    omega
  obtain ⟨c, cvG, hc, hcvG, ⟨TR⟩⟩ := hallG j p.recs[j] (List.getElem?_eq_getElem hjr)
  obtain ⟨rhss, ho', hrules⟩ := hallO j cvG c hcvG hc
  rw [ho] at ho'
  obtain rfl := Option.some.inj ho'
  simp only at hctor hrhs ⊢
  -- the class is one of the checked classes
  have hcM : c < R.Ms.length := by
    refine Nat.lt_of_not_le fun hge => ?_
    have hd : R.g.cls.getD c default = default := by
      show R.Ms.getD c default = default
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [show (genRecGen p params R.Ms R.formerTysC rd R.ctors R.pre).cls.getD c default
      = R.g.cls.getD c default from rfl, hd] at hctor
    exact nomatch hctor
  obtain ⟨hlenC, hallC⟩ := classesCtors_run R.hctors
  obtain ⟨xs, hxs, hcs⟩ := hallC c R.Ms[c] (List.getElem?_eq_getElem hcM)
  rw [Nat.zero_add] at hcs
  obtain ⟨hlenX, hallX⟩ := classCtorsOf_run hcs
  have hMc : R.g.cls.getD c default = R.Ms[c] := by
    show R.Ms.getD c default = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcM]; rfl
  have hctor' : R.Ms[c].ctors[i]? = some ctor := by
    rw [← hMc]; exact hctor
  obtain ⟨x, hx, ⟨CR⟩⟩ := hallX i ctor hctor'
  have hgx : R.g.ctors.getD c [] = xs := by
    show R.ctors.getD c [] = xs
    rw [List.getD_eq_getElem?_getD, hxs]; rfl
  obtain ⟨-, hallR⟩ := classRulesOk_run hrules
  obtain ⟨gen, rhs', hrhs', hgen, ⟨RR⟩⟩ := hallR i x (by
    rw [show (genRecGen p params R.Ms R.formerTysC rd R.ctors R.pre).ctors.getD c []
      = R.g.ctors.getD c [] from rfl, hgx]; exact hx)
  obtain rfl : rhs = rhs' := Option.some.inj (hrhs.symm.trans hrhs')
  have hxe := CR.hx
  refine ⟨p.recs[j], c, x, gen, List.getElem?_eq_getElem hjr, hc, hcvG, ho, rfl, hcM,
    by rw [hgx]; exact hx, ⟨CR⟩, ⟨TR⟩, by rw [hxe], by rw [hxe], hgen, ⟨RR⟩⟩

/-- `genRuleBinds` at a stage run. -/
theorem genStageRuleBinds {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} (R : GenStageRun mode fe p nb params tbl rd Ms₀ block out)
    {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (tgtRs out)[j]? = some r) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : r.2.2.2[i]? = some ctor) {rhs : Expr} (hrhs : r.2.1[i]? = some rhs) :
    p.rulePrefixAt j ≤ p.majorIdxAt j ∧
      (rhs.stripLams (p.rulePrefixAt j + ctor.2)).isSome = true := by
  obtain ⟨rc, c, x, gen, hrc, -, -, -, -, -, -, -, ⟨T⟩, hxn, -, -, ⟨Q⟩⟩ :=
    genStageRuleAt R hr hctor hrhs
  have hP : p.rulePrefixAt j = rc.rP := by
    simp only [BlockShape.rulePrefixAt, List.getD_eq_getElem?_getD, hrc, Option.getD_some]
  have hM : p.majorIdxAt j = rc.mI := by
    simp only [BlockShape.majorIdxAt, List.getD_eq_getElem?_getD, hrc, Option.getD_some]
  refine ⟨by rw [hP, hM, T.hmI]; omega, ?_⟩
  rw [hP, T.hrP, ← hxn, Q.hstrip]
  rfl

/-- **The generated stage at one stored `(recursor, constructor)` pair**:
the `j`-th recursor's record `rc`, class `c` and generated type run; the
class's `i`-th constructor `x` as the generator read it (declared fields
`ctor.2`); the generated rule `gen` and its run, whose output (`gen`
itself) is the stored rule. -/
theorem genRuleAt (R : GenRecRun mode fe₁ env₁ fe p nb pos block out)
    {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (tgtRs out)[j]? = some r) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : r.2.2.2[i]? = some ctor) {rhs : Expr} (hrhs : r.2.1[i]? = some rhs) :
    ∃ (rc : RecShape) (c : Nat) (x : ClassCtor) (gen : Expr),
      p.recs[j]? = some rc ∧ R.rd.recCls[j]? = some c ∧ R.stage.cvGs[j]? = some r.1 ∧
      out[j]? = some (r.1, R.g.cls.getD c default, r.2.1) ∧
      r.2.2.2 = (R.g.cls.getD c default).ctors ∧
      c < R.stage.Ms.length ∧
      (R.g.ctors.getD c [])[i]? = some x ∧
      Nonempty (ClassCtorRun mode fe.env p (p.formers.map (·.type)) R.rd R.stage.Ms c ctor x) ∧
      Nonempty (ClassRecTyRun mode fe R.g p.k rc c r.1) ∧
      x.nF = ctor.2 ∧ x.cv = ctor.1 ∧
      classGenRule R.g (classRecOf R.rd.recCls R.stage.cvGs)
        (r.1.levelParams.map .param) c x = some gen ∧
      Nonempty (ClassRuleRun mode fe (classFeR p R.stage.Ms R.stage.cvGs R.rd.recCls fe)
        r.1
        (R.g.nP + R.g.slots.length + x.nF) gen rhs) :=
  genStageRuleAt R.stage hr hctor hrhs

/-- **A generated rule binds the rule prefix and its constructor's fields** (the ι step's peel,
`RuleWF`): the record's prefix is the generator's, a prefix of the major's telescope, and the
rule's check stripped that many λs (`classRuleCheck`). -/
theorem genRuleBinds (R : GenRecRun mode fe₁ env₁ fe p nb pos block out)
    {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (tgtRs out)[j]? = some r) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : r.2.2.2[i]? = some ctor) {rhs : Expr} (hrhs : r.2.1[i]? = some rhs) :
    p.rulePrefixAt j ≤ p.majorIdxAt j ∧
      (rhs.stripLams (p.rulePrefixAt j + ctor.2)).isSome = true :=
  genStageRuleBinds R.stage hr hctor hrhs

end Run

end ConLeche
