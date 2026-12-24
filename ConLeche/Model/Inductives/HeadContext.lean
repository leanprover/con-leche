module

public import ConLeche.Model.Inductives.Projection
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The formers' and constructors' environment, and the motives

The generated recursors are checked in `headEnv`, the environment before the block with its
formers and constructors pushed.  `Stored.headContext` gives it a model whose values are the
block's heads (`I.heads m.M`), from the formers' and constructors' types (`Stored.headTypes`);
the install proof (`blockInstall`) reads the generated recursors in that model.  The first
section collects facts about the generator at a fitting prefix: its output is scoped
(`generatorScope`), each class's motive binder is in the prefix (`motiveAt`), and every motive
at a valid call is a type (`motiveType`, which discharges `Algebra.Sound.target`).
`evalGenerated` reads a generated recursor type as the Π-type over the prefix of the algebra's
type.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {ρ : BVarIdx → V} [SetTheory V]

/-- A Π-type over an opened binder list `bs ++ cs` is a Π-type over `bs` of one over `cs`. -/
theorem piTele_openTele_append (bs cs : List Expr) (σ : Nat → V) (d : Nat) (B : List V → V) :
    piTele (openTele M ψ ρ σ d (bs ++ cs)) B =
      piTele (openTele M ψ ρ σ d bs) fun xs =>
        piTele (openTele M ψ ρ (setFs σ d xs) (d + bs.length) cs) (fun ys => B (xs ++ ys)) := by
  induction bs generalizing d σ B with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, openTele, piTele_cons, List.length_cons, setFs_cons]
    refine piV_congr fun x _ => ?_
    rw [ih, show d + 1 + bs.length = d + (bs.length + 1) by omega]

end

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}

section

variable {raw : BlockShape} (I : IndSig lim env block raw env₂)

/-- Pushing the constructors onto the environment with the formers keeps it well-formed. -/
theorem ctorEnv (wf : EnvWF I.E) :
    EnvWF (consBlockCtors I.p.nP I.p.ctorGroups I.E) := by
  apply envWF_consBlockCtors wf
  intro g hg x hx
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have run := (I.ctor ⟨i, hi⟩ ⟨j, hj⟩).run
  have ⟨a, b, c, d, e⟩ := direct_sum_ctor_typeWF run
  exact ⟨a, b, c, d, e, run.head⟩

/-- **The generator's output is scoped** (`ClassGenScoped`). -/
theorem generatorScope (wf : EnvWF I.E) : ClassGenScoped I.gen.g := by
  have closed : ∀ ms ∈ I.p.members, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true := by
    intro ms hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have ⟨a, _, _, b⟩ := checkConstantVal_typeWF (I.checkedMember ⟨i, hi⟩)
    exact ⟨a, b⟩
  have members : ∀ cv ∈ I.p.formers, ScB 0 cv.type := by
    intro cv hc
    obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp hc
    exact ScB.of_closed (closed ms hm).1 (closed ms hm).2 _
  have ctors : ∀ cs ∈ I.p.memberCtors, ∀ x ∈ cs, ScB 0 x.1.type := by
    intro cs hc x hx
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have ⟨a, _, _, b⟩ := checkConstantVal_typeWF (I.ctor ⟨i, hi⟩ ⟨j, hj⟩).run.1.2
    exact ScB.of_closed a b _
  have free := fun ms hm => (closed ms hm).1
  exact genScoped_of_run I.gen wf (I.ctorEnv wf) free members
    (by simp [BlockShape.memberNames, BlockShape.formers]) ctors
    (checkBlockPositivity_nfScoped wf free members ctors I.positive)

/-- Class `c`'s motive binder: its slot `s`, the prefix binder at `nP + s` and its generated
type `T`. -/
theorem motiveAt (scope : ClassGenScoped I.gen.g) (c : Fin I.gen.Ms.length) :
    ∃ s T, I.gen.rd.motiveSlot c = some s ∧
      I.gen.g.motiveTy c (I.p.nP + s) = some T ∧ I.gen.pre[I.p.nP + s]? = some T := by
  have lt : c.val < (ClassRead.motPosOf I.gen.rd.slots).length := by
    rw [ClassRead.motPosOf_length]
    have h : I.gen.Ms.length = I.gen.rd.classes.length := by
      rw [(classesNfs_run I.gen.hMs).1, (classMajors_run I.gen.hMs₀).1, mapM_ok_length I.gen.hkeys]
    exact Nat.lt_of_lt_of_eq c.isLt h
  have slot := List.getElem?_eq_getElem lt
  have ⟨count, key, hk⟩ := motiveSlot_count (slots := I.gen.rd.slots) slot
  have ⟨T, ht, pre⟩ := ClassGen.prefixBinders_motive scope hk
  change ClassGen.motiveCount I.gen.g.slots _ = c.val at count
  rw [count] at ht
  exact ⟨_, T, slot, ht, pre⟩

/-- At a fitting prefix, the value of each prefix binder is in that binder's type. -/
theorem prefixMem (scope : ClassGenScoped I.gen.g) {M : Name → List Nat → V}
    {ls : List Nat} {xs : List V} (fit : FitsS (I.recPrefix M ls) xs)
    {i : Nat} {T : Expr} (ht : I.gen.pre[i]? = some T) :
    I.localEval M ls xs [] (.fvar i (.sort .zero)) ∈ˢ I.localEval M ls xs [] T := by
  have lt : i < xs.length := by rw [fit.length_eq]; exact (List.getElem?_eq_some_iff.mp ht).1
  have sc := (ClassGen.prefixBinders_scoped scope scope.pre).2
  have eq : setFs σ₀ 0 xs i = xs[i] := by
    have h := setFs_at (σ := σ₀) (i := 0) xs lt
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] at h
    exact h
  unfold localEval
  rw [eval_fvar, eq]
  exact FitsS_openTele_mem ρ₀ _ (fun k b h => by rw [Nat.zero_add]; exact (sc k b h).1.fvarsBelow)
    fit _ _ _ (List.getElem?_eq_getElem lt) ht

/-- At a fitting prefix, the motive at a valid call is in the universe of the elimination
level. -/
theorem motiveSort (scope : ClassGenScoped I.gen.g) {M : Name → List Nat → V}
    {ls : List Nat} {xs : List V} (fit : FitsS (I.recPrefix M ls) xs)
    (a : Call V I.gen.Ms.length) (ha : (I.algebra M ls xs).Valid a) :
    (I.algebra M ls xs).result a ∈ˢ univ (I.gen.g.elim.eval (I.recAssign ls)) := by
  cases ha with
  | @intro c args x hi hx =>
    have ⟨s, T, slot, ht, pre⟩ := I.motiveAt scope c
    have mem := I.prefixMem scope fit pre
    have ⟨ty, tyEq, eq⟩ := eval_motiveTy (M := I.heads M) (φ := I.recAssign ls)
      scope c.isLt (Nat.le_add_right _ _) ht (setFs σ₀ 0 xs) ρ₀
    unfold localEval at mem
    rw [pushList, eq] at mem
    rw [I.rowEq c] at tyEq mem
    change instPisWith (I.row c).ds (I.gen.formerTysC.getD c default) = some ty at tyEq
    simp only [algebra, tyEq, Option.getD_some] at hi
    unfold Algebra.result
    rw [appList_append]
    simp only [algebra, slot, Option.getD_some]
    exact app_mem_piV (appList_mem _ mem hi) hx

/-- **The motive at a valid call is a type** (`Algebra.Sound.target` for the generated
algebra). -/
theorem motiveType (scope : ClassGenScoped I.gen.g) {M : Name → List Nat → V}
    {ls : List Nat} {xs : List V} (fit : FitsS (I.recPrefix M ls) xs)
    (a : Call V I.gen.Ms.length) (ha : (I.algebra M ls xs).Valid a) :
    IsTy ((I.algebra M ls xs).result a) :=
  IsTy_of_mem_univ (I.motiveSort scope fit a ha)

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {M : Name → List Nat → V}
  {ψ : Name → Nat} {ρ : BVarIdx → V}

/-- The type of class `c`'s recursor after the prefix: the Π-type over the indices and the
major into the motive. -/
noncomputable def AlgebraType {k : Nat} (A : Algebra V k) (c : Fin k) : V :=
  piTele (A.indices c) fun args => piV (A.major c args) fun x => A.result ⟨c, args, x⟩

/-- A stored recursor's value is in the Π-type over the prefix of its algebra's type. -/
theorem Elimination.recMem (R : I.Elimination V) (i : Fin I.p.recs.length) (ls : List Nat) :
    R.recursor i ls ∈ˢ piTele (R.pre ls) fun xs => AlgebraType (R.algebra ls xs) (R.position i) := by
  apply lamTele_mem
  · intro xs fit
    rw [dite_eq_left fit]
    exact (R.sound ls xs fit).leaf_mem _
  exact fun _ _ => IsTy_piTele _ fun _ _ => IsTy_piV

/-- **The generated recursor type's value**: the Π-type over the recursor prefix of the generated
algebra's `AlgebraType` at class `c`. -/
theorem evalGenerated (scope : ClassGenScoped I.gen.g) (c : Fin I.gen.Ms.length)
    {G : Expr} (gen : classGenRecTy I.gen.g c = some G) (M : Name → List Nat → V)
    (ls : List Nat) :
    evalS (I.heads M) (I.recAssign ls) G =
      piTele (I.recPrefix M ls) fun xs => AlgebraType (I.algebra M ls xs) c := by
  let g := I.gen.g
  let ψ := I.recAssign ls
  have ⟨s, _, slot, _, pre⟩ := I.motiveAt scope c
  have lt := (List.getElem?_eq_some_iff.mp pre).1
  have mot : g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 < g.pre.length := by
    change I.p.nP + (I.gen.rd.motiveSlot c).getD 0 < I.gen.pre.length
    rw [slot]; exact lt
  have ⟨ds, maj, hm, len, strip, tele, body⟩ := evalTele_classGenRecTy
    (M := I.heads M) (φ := ψ) scope gen mot σ₀ ρ₀
  have bound : g.nP ≤ g.pre.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt mot)
  unfold evalS
  rw [eval_piTele _ _ strip,
      piTele_of_heq (by simp [len, Nat.add_assoc]) tele, List.append_assoc, piTele_openTele_append,
    Nat.zero_add]
  refine piTele_congr_tele (TeleEq.refl _) fun xs fit => ?_
  have ⟨ty, op, _, _, indices, major⟩ := eval_classMajor (M := I.heads M) (φ := ψ)
    scope c.isLt bound hm (setFs σ₀ 0 xs) ρ₀
  rw [I.rowEq c] at op indices major len
  change instPisWith (I.row c).ds (I.gen.formerTysC.getD c default) = some ty at op
  rw [piTele_openTele_append, piTele_of_heq (by rw [List.length_map, len]) indices]
  unfold AlgebraType
  simp only [algebra, op, Option.getD_some, openTele, piTele_cons, piTele_nil]
  refine piTele_congr_tele (TeleEq.refl _) fun args ha => ?_
  have la := ha.length_eq
  rw [major args la]
  refine piV_congr fun x _ => ?_
  have lx := fit.length_eq
  have hlt : I.p.nP + s < xs.length := by rw [lx]; exact lt
  rw [body _ (by rw [I.rowEq c]; simp [lx, la, Nat.add_assoc]), List.drop_left' lx]
  change (I.gen.rd.motiveSlot c = some s) at slot
  change appList ((xs ++ (args ++ [x])).getD (I.p.nP + (I.gen.rd.motiveSlot c).getD 0) empty)
    (args ++ [x]) = _
  simp only [Algebra.result, localEval, eval_fvar, slot, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    ← show setFs σ₀ 0 xs (I.p.nP + s) = xs[I.p.nP + s]?.getD (empty : V) by
      have e := setFs_at (σ := σ₀) (i := 0) xs hlt
      rw [Nat.zero_add, List.getD_eq_getElem?_getD] at e
      exact e]

end

section

variable {raw : BlockShape} (I : IndSig lim env block raw env₂)

/-- The block's formers and constructors, in the order they are pushed. -/
@[expose] def headList := blockFormers I.p (blockIsRec I.p) ++ blockCtors I.p

/-- **The formers' and constructors' environment**: the environment with the formers, with the
constructors pushed. -/
@[expose] def headEnv := consBlockCtors I.p.nP I.p.ctorGroups I.E

/-- `headEnv` is `env` with `headList` pushed. -/
theorem headLayout : I.headEnv = env.pushDelta I.headList [] := by
  rw [headEnv, consBlockCtors_eq, I.envFormers]
  simp [Env.pushDelta, headList, blockCtors]

theorem headSub : I.headList.Sublist (blockConstants I.p) := List.sublist_append_left _ _

variable {I} (S : I.Stored) (m : EnvModel V env)
include S

/-- The recursors' model agrees with the heads on the formers and constructors. -/
theorem Stored.headsAgree (R : I.Elimination V) :
    AgreeOn I.headEnv (I.heads m.M) (R.values m.M) := by
  intro n hn
  have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hn
  funext ls
  rcases Env.find?_pushDelta_inv I.headLayout hf with old | new
  · simp [heads, Elimination.values, old]
  rw [← Env.find?_name hf]
  unfold heads lim Elimination.values
  rw [S.find (I.headSub.subset new)]
  rcases List.mem_append.mp new with h | h
  · obtain ⟨i, rfl⟩ := I.formerEntry h
    rfl
  obtain ⟨i, j, rfl⟩ := I.ctorEntryOf h
  rfl

/-- **The formers and constructors have their types** in a model `N` that extends `m.M`,
realizes the block and satisfies the datum's lfp clause. -/
theorem Stored.headTypes (off : OffBase env m.M) (a : EnvModel V I.E)
    {N : Name → List Nat → V} (ag : AgreeOn env m.M N) (ag' : AgreeOn I.E (I.heads m.M) N)
    (r : I.Realizes m.M N) (clause : LfpClause N (I.datum m.M)) :
    (∀ i, ConstTy N (I.indInfo i)) ∧ (∀ i j, ConstTy N (I.ctorInfo i j)) := by
  constructor
  · intro i
    apply memberType m off ag i _ (I.common m off i)
    intro ls hl
    rw [← I.memberName m.M i, r.former _ i.isLt ls hl]
    exact I.former_mem m.M ls i.isLt
  intro i j
  apply r.constructorType clause i j
  intro ψ
  have ⟨wd, pars⟩ := S.domains m off ag' i j ψ
  exact ⟨wd, introRead m a ag r clause i j pars⟩

/-- **A model of the formers' and constructors' environment**: its values are the heads read in
the prefix's model, and its recorded blocks are the prefix's. -/
theorem Stored.headContext (off : OffBase env m.M) (a : EnvModel V I.E)
    (pos : Positive (I.datum m.M)) :
    ∃ b : EnvModel V I.headEnv, b.M = I.heads m.M ∧ b.lfpBlocks = m.lfpBlocks := by
  have ag : AgreeOn env m.M (I.heads m.M) := by
    intro n hn
    funext ls
    simp [heads, hn]
  have r : I.Realizes m.M (I.heads m.M) := S.realizeWith m.M fun n _ => m.M n
  have ⟨mem, ctor⟩ := S.headTypes m off a ag (fun _ _ => rfl) r (I.clause _ _ pos r)
  refine S.prefixModel m ag (I.ctorEnv a.wf) I.headLayout (I.headSub.map _) fun ci h => ?_
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, rfl⟩ := I.formerEntry h
    exact ⟨.former, mem i, (fun _ _ _ _ e => nomatch e), fun _ _ _ _ _ e => nomatch e⟩
  obtain ⟨i, j, rfl⟩ := I.ctorEntryOf h
  refine ⟨.ctor, ctor i j, ?_, fun _ _ _ _ _ e => nomatch e⟩
  intro cv np nf t eq ls hl
  have hv := (ConstantInfo.ctorInfo.inj eq).1
  subst cv
  change I.heads m.M I.p.members[i.val].ctors[j.val].1.name ls = pt
  unfold heads lim
  rw [S.freshCtor i j, S.constructor i j]
  simp [ctorInfo, interpret, hl]

end

end ConLeche.Model.IndSig
