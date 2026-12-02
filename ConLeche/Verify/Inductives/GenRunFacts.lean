module

public import ConLeche.Verify.Inductives.GenRecCons
public import ConLeche.Kernel.Inductives.IotaEq
public import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.TeleOpen
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Subst
import ConLeche.Verify.Inductives.DirectGen
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.InferLemmas

public section

/-!
# Model-free facts of the generated stage's run: the classes' constructors (Gen bulk phase 2)

The generator's constructors of a class are the class major's constructors, one run each
(`classesCtors_run`, `classCtorsOf_run`): the counts agree (`GenRecRun.ctors_length`), the
generator's `j`-th constructor is the major's `j`-th (`GenRecRun.ctor_at`), so their names agree
(`GenRecRun.ctor_names`).  A rule's constructor count of levels at a plain firing is trivial; at
a nested firing it is the major's level count (`GenRecRun.rule_fire_lvls`).
-/

namespace ConLeche

variable {mode : CheckMode} {fe₁ : FEnv} {env₁ envC : Env} {p : BlockShape} {nb : Bool}
  {pos : NestState} {block : List ConstantInfo}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The generator's classes are the run's classes. -/
theorem GenRecRun.g_cls (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    R.g.cls = R.Ms := rfl

/-- The generator's constructors are the run's. -/
theorem GenRecRun.g_ctors (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    R.g.ctors = R.ctors := rfl

/-- **Class `cls`'s constructors, one run each**: below the run's classes, the generator's
constructor list of the class has the major's length and its `j`-th entry is the major's `j`-th,
read by `classCtorOf`. -/
theorem GenRecRun.ctors_at (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls : Nat} {M : TargetMajor} (hM : R.Ms[cls]? = some M) :
    (R.g.ctors.getD cls []).length = M.ctors.length ∧
    ∀ (j : Nat) (ctor : ConstantVal × Nat), M.ctors[j]? = some ctor →
      ∃ x, (R.g.ctors.getD cls [])[j]? = some x ∧
        Nonempty (ClassCtorRun mode envC p (p.formers.map (·.type)) R.rd R.Ms cls ctor x) := by
  obtain ⟨-, hall⟩ := classesCtors_run R.hctors
  obtain ⟨xs, hxs, hrun⟩ := hall cls M hM
  rw [Nat.zero_add] at hrun
  have hg : R.g.ctors.getD cls [] = xs := by
    rw [R.g_ctors, List.getD_eq_getElem?_getD, hxs, Option.getD_some]
  rw [hg]
  exact classCtorsOf_run hrun

/-- **The generator's constructor count of a class is its major's.** -/
theorem GenRecRun.ctors_length (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    (cls : Nat) : (R.g.ctors.getD cls []).length = (R.g.cls.getD cls default).ctors.length := by
  obtain ⟨hlen, -⟩ := classesCtors_run R.hctors
  by_cases hc : cls < R.Ms.length
  · have hM : R.Ms[cls]? = some R.Ms[cls] := List.getElem?_eq_getElem hc
    have hc' : R.g.cls.getD cls default = R.Ms[cls] := by
      rw [R.g_cls, List.getD_eq_getElem?_getD, hM, Option.getD_some]
    rw [hc']
    exact (R.ctors_at hM).1
  · have h1 : R.g.ctors.getD cls [] = [] := by
      rw [R.g_ctors, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have h2 : R.g.cls.getD cls default = default := by
      rw [R.g_cls, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]; rfl

/-- **The generator's `j`-th constructor of a class is the major's `j`-th**, with its run. -/
theorem GenRecRun.ctor_at (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls j : Nat} {x : ClassCtor} (hx : (R.g.ctors.getD cls [])[j]? = some x) :
    ∃ ctor, (R.g.cls.getD cls default).ctors[j]? = some ctor ∧ x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
      Nonempty (ClassCtorRun mode envC p (p.formers.map (·.type)) R.rd R.Ms cls ctor x) := by
  obtain ⟨hlen, -⟩ := classesCtors_run R.hctors
  have hc : cls < R.Ms.length := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [R.g_ctors, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := R.ctors) (i := cls) (by omega)] at hx
    exact nomatch hx
  have hM : R.Ms[cls]? = some R.Ms[cls] := List.getElem?_eq_getElem hc
  obtain ⟨hl, hall⟩ := R.ctors_at hM
  have hj : j < R.Ms[cls].ctors.length := by
    rw [← hl]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x', hx', ⟨CR⟩⟩ := hall j _ (List.getElem?_eq_getElem hj)
  rw [hx] at hx'
  obtain rfl := Option.some.inj hx'
  have hcls : R.g.cls.getD cls default = R.Ms[cls] := by
    rw [R.g_cls, List.getD_eq_getElem?_getD, hM, Option.getD_some]
  refine ⟨_, by rw [hcls]; exact List.getElem?_eq_getElem hj, ?_, ?_, ⟨CR⟩⟩
  · rw [CR.hx]
  · rw [CR.hx]

/-- **The generator's constructor names of a class are its major's.** -/
theorem GenRecRun.ctor_names (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    (cls : Nat) :
    (R.g.ctors.getD cls []).map (·.cv.name) = (R.g.cls.getD cls default).ctors.map (·.1.name) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hx : (R.g.ctors.getD cls [])[j]? with
  | some x =>
    obtain ⟨ctor, hc, hcv, -⟩ := R.ctor_at hx
    rw [hc]; simp [hcv]
  | none =>
    have hl := R.ctors_length cls
    have : (R.g.cls.getD cls default).ctors[j]? = none := by
      rw [List.getElem?_eq_none_iff] at hx ⊢; omega
    rw [this]; rfl

/-- **The constructors' names of a class are distinct** where its major's are. -/
theorem GenRecRun.ctor_names_nodup (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls : Nat} (h : ((R.g.cls.getD cls default).ctors.map (·.1.name)).Nodup) :
    ((R.g.ctors.getD cls []).map (·.cv.name)).Nodup := by
  rw [R.ctor_names]; exact h

/-- **A rule's firing levels number the constructor's level parameters**: at a member major the
rule fires `.plain` (any count), at an outside major `.nested` at the major's levels, whose count
is the constructor's level parameters' where that is the major's. -/
theorem recFireLevelCount_generated {rP : Nat} {M : TargetMajor} {rhss : List Expr}
    {rl : RecRule} (hrl : rl ∈ generatedRules rP M rhss) {cvjLps : List Name}
    (hl : M.member = none → M.lvls.length = cvjLps.length) :
    recFireLevelCount rl cvjLps = cvjLps.length := by
  unfold generatedRules at hrl
  cases hm : M.member with
  | some _ =>
    rw [hm] at hrl
    have hsum : ∀ {cs : List (ConstantVal × Nat)} {rs : List Expr} {r : RecRule},
        r ∈ sumRules cs rs → r.fire = .plain := by
      intro cs
      induction cs with
      | nil => intro rs r h; simp [sumRules] at h
      | cons c cs ih =>
        intro rs r h
        cases rs with
        | nil => simp [sumRules] at h
        | cons r0 rs =>
          simp only [sumRules, List.mem_cons] at h
          rcases h with rfl | h
          · rfl
          · exact ih h
    simp [recFireLevelCount, hsum hrl]
  | none =>
    rw [hm] at hrl
    simp only [List.mem_map] at hrl
    obtain ⟨r0, -, rfl⟩ := hrl
    simp [recFireLevelCount, auxRuleFire, hl hm]

/-- **The generator's declared constructor type** (`ClassCtorRun.hD`): the generator's `j`-th
constructor of class `cls` is the major's `j`-th, its declared type the major's constructor at
the class's levels (`targetCtorAt`) instantiated at the class's parameters, its name the
major constructor's, its field count the major's. -/
theorem GenRecRun.ctor_decl (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls j : Nat} {x : ClassCtor} (hx : (R.g.ctors.getD cls [])[j]? = some x) :
    ∃ ctor, (R.g.cls.getD cls default).ctors[j]? = some ctor ∧ x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
      instPisWith (R.g.cls.getD cls default).ds
        (targetCtorAt (R.g.cls.getD cls default) ctor.1) = some x.tyD := by
  obtain ⟨ctor, hc, hcv, hnF, ⟨CR⟩⟩ := R.ctor_at hx
  exact ⟨ctor, hc, hcv, hnF, CR.hD⟩

end ConLeche
