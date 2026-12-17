module

public import ConLeche.Model.Inductives.FieldUniqueness
public import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.RecStageFacts
import ConLeche.Verify.ProjGuard
import ConLeche.Verify.IndFrame
import ConLeche.Semantics.EvalGen
import ConLeche.Semantics.EvalLift
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.Shift
import ConLeche.Verify.Subst
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.IotaSound

public section

/-!
# Unique decodings, and arguments that fit a motive

`Stored.branchUnique` discharges `Algebra.Sound.unique` for the generated algebra: two
decodings of the same major are equal, or the motive is a subsingleton.  At a small eliminator
the motive is a truth value.  At a large eliminator the class's sort decides: above `Prop` the
datum's encoding is injective; at `Prop` the block has one member with at most one constructor
(`largeMember`) whose fields are determined by the indices (`Stored.uniqueFields`, from
`fieldsDetermined`).  The last section shows that arguments fitting a motive's type are a valid
call (`motiveFit`, via `Opened.motive`); `Stored.child` uses it for the recursive calls.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {M : Name → List Nat → V}
  {ψ : Name → Nat} {ps fs gs : List V} {C : TargetMajor}

/-- A constructor's parameters and fitting fields fit its stored type, and the type's indices
read as the datum's result indices. -/
theorem ClassModel.known (A : ClassModel env₂ M C) {j : Nat} {cv : ConstantVal} {n : Nat}
    (entry : C.ctors[j]? = some (cv, n))
    (hp : FitsS (A.D.params ψ) ps)
    (hf : FitsS (A.D.fields ψ A.t j ps (A.D.holes ψ ps (A.D.carrier ψ ps))) fs) :
    FitsS (teleS M ψ (C.nPc + n) cv.type) (ps ++ fs) ∧
      ((piBody (C.nPc + n) cv.type).getAppArgs.drop C.nPc).map
        (eval M ψ σ₀ (pushList (ps ++ fs) ρ₀)) =
        A.D.resIdx ψ A.t j ps (A.D.holes ψ ps (A.D.carrier ψ ps)) fs := by
  have ⟨hj, name, np, nf, _, strip, _, found⟩ := A.entries.2 _
    (List.getElem?_eq_some_iff.mp entry).1 _ _ entry
  rw [← np, ← nf] at strip ⊢
  rw [← name, ← np, ← nf] at found
  have sh := stripPis_isSome_le (Nat.le_add_right _ _) strip
  have ⟨_, _, h, _, _, pars, _⟩ := A.ok.2.2.2.1.2 _ A.t.isLt _ hj
  rw [found, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h
  rw [← h.1] at pars
  refine ⟨appendFit sh (pars _ _ hp sh) ((A.domain hp hj found).fitsS_iff.mpr hf), ?_⟩
  rw [← splitBody strip, pushList_append]
  exact A.ok.2.2.2.2.2.2 _ A.t.isLt _ hj _ _ found _ _ _ hp hf

/-- **A large eliminator at `Prop`**: when the block eliminates into any sort and its result sort
is `Prop` at `ψ`, every class is the class of a block member with at most one constructor. -/
theorem largeMember (c : Fin I.gen.Ms.length) (large : I.p.large = true) (zero : I.p.resSort.eval ψ = 0) :
    ∃ i : Fin I.p.members.length, (I.row c).nPc = I.p.nP ∧ (I.row c).member = some i.val ∧
      (I.row c).ctors = I.p.members[i.val].ctors ∧ (I.row c).ctors.length ≤ 1 := by
  have allow := I.gen.helim
  simp [large] at allow
  have ⟨_, one, nested, cnt⟩ := blockLargeElim_counting allow zero
  have ⟨u, _, hu, eq, ⟨major⟩⟩ := I.rowRun c
  have no : u.member.isNone = false := by
    have none := (Bool.or_eq_false_iff.mp nested).2
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp none _ hu)
  rw [eq]
  cases major.major with
  | outside => exact nomatch no
  | member _ i ms _ _ hit =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hit
    refine ⟨⟨i, hi⟩, rfl, rfl, rfl, ?_⟩
    change I.p.members[i].ctors.length ≤ 1
    unfold BlockShape.k at one
    unfold BlockShape.numCtors at cnt
    have singleton : I.p.members = [I.p.members[i]] := by
      apply List.ext_getElem (by simp [one])
      intro k hk _
      have zero : k = 0 := by omega
      subst k
      rw [List.getElem_cons_zero]
      congr 1
      omega
    rw [singleton, numCtorsOf, numCtorsOf] at cnt
    exact cnt

/-- **Unique fields at `Prop`**: at a large eliminator whose result sort is `Prop`, two
constructors of a class with equal result indices are the same constructor with the same
fields. -/
theorem Stored.uniqueFields (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    {c : Fin I.gen.Ms.length} {ls : List Nat} {xs : List V}
    (A : I.Selected m.M ls xs c) (large : I.p.large = true)
    (zero : I.p.resSort.eval (I.recAssign ls) = 0)
    {j k : Nat} (hj : j < A.D.nctors A.t) (hk : k < A.D.nctors A.t)
    (hf : FitsS (A.fields j) fs) (hg : FitsS (A.fields k) gs)
    (same : A.target j fs = A.target k gs) : j = k ∧ fs = gs := by
  have ⟨i, np, member, ctors, count⟩ := largeMember c large zero
  rw [A.entries.1] at count
  have eq : j = k := by omega
  subst k
  have pos : j < I.p.members[i.val].ctors.length := by rw [← ctors, A.entries.1]; exact hj
  let l : Fin I.p.members[i.val].ctors.length := ⟨j, pos⟩
  have hit : (I.row c).ctors[j]? = some (I.entry i l) := by
    rw [ctors, I.entry_eq i l, List.getElem?_eq_getElem pos]
  have ⟨f, first⟩ := A.known hit A.params hf
  have ⟨g, second⟩ := A.known hit A.params hg
  have hs := first.trans (same.trans second.symm)
  rw [np] at f g hs
  have run := (I.ctor i l).run
  have ⟨P, _, _, _, F, args, op, _, _, rest, _, _, _, sorts⟩ := run.2.2
  have opened := openPisAtFvars_append _ op (by rw [Nat.zero_add]; exact rest)
  have check := run.1.2
  generalize (I.ctor i l).sorts = us at sorts
  rw [← I.entry_eq i l] at check opened sorts
  rw [large] at sorts
  have φ : A.φ = I.recAssign ls := by
    unfold Selected.φ ClassModel.assign
    rw [A.plain (by rw [member]; rfl), Level.substFn_param_self]
  have wd := (S.domains m off (N := I.heads m.M) (fun _ _ => rfl) i l A.φ).1
  have claim := claimsOf (S.headInputs m off (S.formersExt m.wf) a ha A.φ)
  rw [ha] at claim
  exact ⟨rfl, fieldsDetermined a.wf claim (closedType check) wd.1 opened
    (Verify.openPisAtFvars_length _ op) sorts (by rw [φ]; exact zero)
    (A.params.length_eq.trans (A.paramCount.trans np)) f g hs⟩

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂}

/-- **Decodings are unique** (`Algebra.Sound.unique` for the generated algebra): two decodings of
the same major are equal, or the motive is a subsingleton. -/
theorem Stored.branchUnique (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M (I.heads m.M))
    (classes : ∀ c, Nonempty (ClassModel env₂ (I.heads m.M) (I.row c)))
    {ls : List Nat} {xs : List V} (fit : FitsS (I.recPrefix m.M ls) xs)
    (v : Call V I.gen.Ms.length) (j : Nat) (fs : List V) (k : Nat) (gs : List V)
    (leftB : I.Branch m.M ls xs v j fs) (rightB : I.Branch m.M ls xs v k gs) :
    (j = k ∧ fs = gs) ∨ ∀ x y, x ∈ˢ (I.algebra m.M ls xs).result v →
      y ∈ˢ (I.algebra m.M ls xs).result v → x = y := by
  by_cases large : I.p.large = true
  · left
    have ⟨c, args, x⟩ := v
    have ⟨B⟩ := classes c
    have inputs := S.headInputs m off (S.prefixExt m.wf I.headLayout (I.headSub.map _)) b hb
    have ⟨_, entry⟩ := leftB.entry
    have lt : j < (I.branches c).length := by
      rw [(classCtorsOf_run (I.branchRun c)).1]
      exact (List.getElem?_eq_some_iff.mp entry).1
    have hp := (S.classFit scope b hb (inputs _) fit c ⟨j, lt⟩ B (fun _ _ => rfl)).1
    let A : I.Selected m.M ls xs c := ⟨B, scope, hp⟩
    have ⟨hj, hf, idx, val⟩ := A.branch.mp leftB
    have ⟨hk, hg, idx', val'⟩ := A.branch.mp rightB
    by_cases zero : A.D.w A.φ = 0
    · have sort := S.classSort m off a ha b hb ag c B (I.recAssign ls)
      have hz := (sort.level _ hp _ (A.indexFit hj hf)).symm.trans zero
      exact S.uniqueFields m off a ha A large hz hj hk hf hg (idx.symm.trans idx')
    exact A.ok.1.mkInj _ zero _ A.bound _ _ _ _ hj hk hf.length_eq hg.length_eq (val.symm.trans val')
  right
  have valid := S.branchValid m off a ha b hb scope ag classes ls xs fit v j fs leftB
  have sort := I.motiveSort scope fit v valid
  have small : I.gen.g.elim = .zero := by
    change structElimLevel _ I.p.large = _
    simp [structElimLevel, large]
  rw [small] at sort
  exact fun _ _ hx hy => (mem_univ_zero sort hx).trans (mem_univ_zero sort hy).symm

end

section

variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {φ : Name → Nat} {σ : Nat → V} {d i n : Nat} {u : Level} {T : Expr}

/-- A type that ends in a sort after `n` Π-binders has `n` Π-binders. -/
theorem stripSorted (sort : EndsInSort n u T) : (T.stripPis n).isSome = true := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    cases T <;> simp only [EndsInSort] at sort
    simpa [Expr.stripPis] using ih sort

/-- An `Opened` application of a motive variable, whose type `T` ends in a sort after `n`
binders, has arguments fitting `T`'s telescope. -/
theorem Opened.motive {b : EnvModel V E} (inputs : Rules.RulesInputs b φ)
    {as : List Expr} (sort : EndsInSort n u T)
    (h : Opened E b.M φ σ d d (Expr.mkAppN (.fvar i (.sort .zero)) as)
      (fun j A => j = i → Expr.ErasedEq A T) true) :
    FitsS (evalTele b.M φ σ n ρ₀ T) (as.map (eval b.M φ σ ρ₀)) := by
  cases h with
  | @intro a _ eq fr inf wh ok =>
    have valid : FvarsOk b.M φ σ a := fun l hl => (ok l hl).2 (Expr.fvarLeaves_lt_of_wscoped fr.1 _ hl)
    obtain ⟨g, ds, rfl, head, frames, vals, args, fg, vg⟩ := appParts eq fr valid
    cases g <;> simp only [Expr.ErasedEq] at head
    subst i
    rename_i j A
    have he := (ok (j, A) (fvarLeaves_mkAppN_head ds (by simp [Expr.fvarLeaves]))).1 rfl
    have ⟨_, fn⟩ := inferTypeCore_mkAppN_fn_inv ds inf
    have ht := (ConLeche.Rules.inferTypeCore_fvar_inv fn).2
    rw [ht] at fn
    have ⟨_, ws⟩ := wh rfl
    have len := inferTypeCore_mkAppN_endsInSort_len ds fn (EndsInSort.of_erasedEq _ he sort) inf ws
    subst n
    have sh := stripSorted (EndsInSort.of_erasedEq _ he sort)
    have tele := (teleErased (M := b.M) (φ := φ) (σ := σ) he ds.length ρ₀).1
    have ⟨frame, sub, _⟩ := Rules.infer_sound b inputs (ConLeche.Rules.inferTypeCore_bridge fn) fg
    have wd := ((claimsOf inputs).infer fn fg σ vg).2.1.1
    have peel := (Rules.certsF_sound b inputs (inferredArgs inf fn sh) frame frames σ
      (vg.of_subset sub) vals wd).2
    rw [← args, ← tele]
    exact Rules.fitsS_of_peelFit _ (fun a ha => (frames a ha).2.1) sh peel

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {M : Name → List Nat → V}
  {ls : List Nat} {xs args : List V} {x : V} {T : Expr} {d : Nat}

/-- The motive's type: the index binders and then the major binder, closed over a sort. -/
theorem closeMajor (bs : List Expr) (a : Expr) (u : Level) (d : Nat) :
    closeTelescope bs d (.forallE a (.sort u)) =
      closeTelescope (bs ++ [a]) d (.sort u) := by
  induction bs generalizing d with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, closeTelescope, ih]

/-- **Arguments fitting a motive are a valid call**: indices and a major that fit the generated
motive type of class `c` are a valid call of the algebra. -/
theorem motiveFit (scope : ClassGenScoped I.gen.g) (c : Fin I.gen.Ms.length)
    (le : I.p.nP ≤ d) (gen : I.gen.g.motiveTy c d = some T)
    (fit : FitsS (evalTele (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs)
      ((I.row c).nIdx + 1) ρ₀ T) (args ++ [x])) :
    (I.algebra M ls xs).Valid ⟨c, args, x⟩ := by
  unfold ClassGen.motiveTy at gen
  have ⟨⟨ds, maj⟩, hm, eq⟩ := Option.bind_eq_some_iff.mp gen
  simp only [Option.pure_def, Option.some.injEq] at eq
  subst T
  have ⟨ty, op, _, len, indices, major⟩ := eval_classMajor (M := I.heads M) (φ := I.recAssign ls)
    scope c.isLt le hm (setFs σ₀ 0 xs) ρ₀
  rw [I.rowEq c] at op len indices major
  change instPisWith (I.row c).ds (I.gen.formerTysC.getD c default) = some ty at op
  have ⟨vars, sm⟩ := ClassGen.major_scoped scope le hm
  have ha : args.length = (I.row c).nIdx := by simpa using fit.length_eq
  have sc : ∀ (i : Nat) v, (ds.map I.gen.g.binder ++ [maj])[i]? = some v → ScB (d + i) v := by
    intro i v h
    by_cases hi : i < (ds.map I.gen.g.binder).length
    · rw [List.getElem?_append_left hi, List.getElem?_map] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨_, f, s⟩ := vars _ _ hy
      exact ScB.classBinder f s
    have hi' := (List.getElem?_eq_some_iff.mp h).1
    rw [List.length_append, List.length_singleton] at hi'
    have he : i = (ds.map I.gen.g.binder).length := by omega
    subst i
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h
    subst v
    rwa [List.length_map]
  have hl : (I.row c).nIdx + 1 = (ds.map I.gen.g.binder ++ [maj]).length := by simp [len]
  change FitsS (evalTele _ _ _ _ _ (closeTelescope (ds.map I.gen.g.binder) d
    (.forallE maj (.sort I.gen.g.elim)))) _ at fit
  rw [closeMajor, hl, (evalTele_closeTelescope ρ₀ _
    (closeOk_closeTelescope_of_scoped sc (ScB.sort _ _))).1,
    FitsS_openTele_append _ _ _ _ _ (by rw [List.length_map, len]; exact ha),
    FitsS_of_heq (by rw [List.length_map, len]) indices] at fit
  have ⟨idx, mem, _⟩ := fit
  rw [major _ ha] at mem
  refine .intro ?_ mem
  simp only [algebra, op, Option.getD_some]
  exact idx

end

end ConLeche.Model.IndSig
