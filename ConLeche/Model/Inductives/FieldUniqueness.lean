module

public import ConLeche.Model.Inductives.ClassIndices
import ConLeche.Model.Inductives.Projection
import ConLeche.Semantics.EvalGen

public section

/-!
# A class's sort, valid decodings, and fields determined by indices

`Stored.classSort` reads each class's family type in its class model (`ClassSort`): its index
count, its `FamilyRead`, and its sort, the block's result sort.  From it, `Stored.branchValid`
shows every decoded major a valid call; the install proof (`blockInstall`) passes it to the
uniqueness and firing proofs.  `fieldsDetermined` is the fact behind uniqueness for a block in
`Prop` that eliminates into any sort: when every field is a proof or one of the indices, two
field lists with the same parameters and the same indices are equal.  `MotiveFit` consumes
both.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {fs : List V} {gs : List V}
  [SetTheory V]

/-- Equal values of a list of expressions at two assignments `fs`, `gs` of the free variables
`0 …` give equal values `fs[i] = gs[i]` for each free variable `i` in the list. -/
theorem getElem_eq_of_eval_fvars {xs : List Expr} (eq : xs.map (eval M ψ (setFs σ₀ 0 fs) ρ₀) =
    xs.map (eval M ψ (setFs σ₀ 0 gs) ρ₀))
    {i : Nat} {ty : Expr} (mem : Expr.fvar i ty ∈ xs)
    (hi : i < fs.length) (hj : i < gs.length) : fs[i] = gs[i] := by
  obtain ⟨k, hk, h⟩ := List.getElem_of_mem mem
  have same := congrArg (fun us => us[k]?) eq
  change (xs.map _)[k]? = (xs.map _)[k]? at same
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk, h, Option.map_some,
    Option.map_some, Option.some.injEq, eval_fvar, eval_fvar] at same
  have atF := setFs_at (σ := σ₀) (i := 0) fs hi
  have atG := setFs_at (σ := σ₀) (i := 0) gs hj
  rw [Nat.zero_add, getD_eq_getElem_of_lt hi] at atF
  rw [Nat.zero_add, getD_eq_getElem_of_lt hj] at atG
  exact atF.symm.trans (same.trans atG)

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {N : Name → List Nat → V}
  {C : TargetMajor} {ψ : Name → Nat} {T : Expr} {s : Level}

/-- **A class's family type and sort**: `T` (the class's former type) reads as the class model's
family, the datum's index count is the major's, and the datum's sort at the class's assignment
is the block's result sort `I.p.resSort`. -/
structure ClassSort (lim : Nat) (I : IndSig lim env block raw env₂) (A : ClassModel env₂ N C)
    (ψ : Name → Nat) (T : Expr) : Prop where
  count : A.D.nIdx A.t = C.nIdx
  read : ∃ s, FamilyRead A ψ T s
  level : ∀ ps, FitsS (A.D.params (A.assign ψ)) ps → ∀ args,
    FitsS (A.D.ids A.t (A.assign ψ) ps) args → A.D.w (A.assign ψ) = I.p.resSort.eval ψ

/-- The `ClassSort` of a block member's class, from the member's stored type. -/
theorem Stored.memberClass (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (ag : AgreeOn env m.M N) (A : ClassModel env₂ N C) (i : Fin I.p.members.length)
    (member : C.member = some i.val) (name : C.ind = I.p.members[i.val].cvT.name)
    (np : C.nPc = I.p.nP) (ni : C.nIdx = I.p.members[i.val].nIdx)
    (check : classFormerTy (pureOps (.verified lim)) (mkFEnv I.headEnv) I.p.formers C = .ok T) :
    ClassSort lim I A ψ T := by
  have hm : C.member.isSome := by rw [member]; rfl
  have φ : A.assign ψ = ψ := by rw [ClassModel.assign, A.plain hm, Level.substFn_param_self]
  have ⟨_, _, stored, _, len, _, read, _⟩ := A.ok.2.2.1 _ A.t.isLt
  rw [A.member, name, S.former i, indInfo, Option.some.injEq, ConstantInfo.indInfo.injEq] at stored
  rw [← stored.1] at read
  rw [← stored.2] at len
  change _ = (I.caps i).nparams + (I.caps i).nIdx at len
  rw [(I.capabilities i).2.1, (I.capabilities i).2.2.1] at len
  have count : A.D.nIdx A.t = C.nIdx := by
    rw [A.paramCount, np] at len
    exact (Nat.add_left_cancel len).trans ni.symm
  have eq : I.p.formers.getD i default = I.p.members[i.val].cvT := by
    rw [BlockShape.formers, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem i.isLt]
    rfl
  simp only [classFormerTy, member, eq, pure, Except.pure, Except.ok.injEq] at check
  subst T
  have ⟨s, _, strip, height⟩ := I.memberSort i
  have ⟨free, _, res, _⟩ := checkConstantVal_typeWF (I.checkedMember i)
  have family : FamilyRead A ψ I.p.members[i.val].cvT.type s := by
    refine ⟨free, by rw [len, strip]; rfl, by rw [len, piBody_of_stripPis strip], ?_⟩
    rw [φ, ← read]
    unfold evalS
    rw [← eval_congr_M ag _ res, ← eval_congr_M ag _ (I.declaredWF i).2]
    exact (I.declaration m off i ψ).2.symm
  exact ⟨count, ⟨s, family⟩, fun _ hp _ hi => (family.fit hp hi).2.trans (height ψ)⟩

/-- An outside inductive instantiated at the major's parameters by the checker's
`targetOutsideInst` has the major's index count and reads as a family of sort `s`. -/
theorem outsideRead {E : Env} (A : ClassModel env₂ N C) (a : EnvModel V E)
    (ha : a.M = N) (claims : HarvestClaims lim E N (A.assign ψ))
    (keep : ∀ {n ci}, E.find? n = some ci → env₂.find? n = some ci)
    (check : targetOutsideInst (pureOps (.verified lim)) (mkFEnv E) C.ind C.lvls C.ds = .ok (C.nIdx, s)) :
    A.D.nIdx A.t = C.nIdx ∧ ∃ F, FamilyRead A ψ F s := by
  simp only [targetOutsideInst, mkFEnv_find?] at check
  split at check
  · rename_i cv caps hf
    have ⟨t, run, rest⟩ := exceptBind_ok check
    have ⟨u, read⟩ := A.readFamily a ha claims hf (keep hf) run
    split at rest
    · rename_i b op
      have sh := read.strip
      have body := read.sort
      rw [← A.dsLength] at sh body
      have ⟨count, sort⟩ := instSort op sh body
      simp only [count, sort, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      exact ⟨rest.1, _, rest.2 ▸ read⟩
    exact nomatch rest
  exact nomatch check

/-- The `ClassSort` of a nested class, from the container's family type; the checker compared its
sort `s` with the block's result sort. -/
theorem Stored.outerClass (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (A : ClassModel env₂ (I.heads m.M) C) (member : C.member = none)
    (inst : targetOutsideInst (pureOps (.verified lim)) (mkFEnv I.E) C.ind C.lvls C.ds = .ok (C.nIdx, s))
    (sort : Level.isEquiv s I.p.resSort = true)
    (check : classFormerTy (pureOps (.verified lim)) (mkFEnv I.headEnv) I.p.formers C = .ok T) :
    ClassSort lim I A ψ T := by
  have claim := harvestClaims_of_inputs (S.headInputs m off (S.formersExt m.wf) a ha (A.assign ψ))
  rw [ha] at claim
  have ⟨count, _, read⟩ := outsideRead A a ha claim (S.keepPushed I.envFormers I.formersSub) inst
  refine ⟨count, ?_, fun _ hp _ hi => (read.fit hp hi).2.trans (Level.isEquiv_sound sort ψ)⟩
  have inputs := S.headInputs m off (S.prefixExt m.wf I.headLayout (I.headSub.map _)) b hb
  have claims := harvestClaims_of_inputs (inputs (A.assign ψ))
  rw [hb] at claims
  simp only [classFormerTy, member, mkFEnv_find?] at check
  split at check
  · rename_i cv caps hf
    have ⟨t, run, rest⟩ := exceptBind_ok check
    have eq := Except.ok.inj rest
    subst T
    exact A.readFamily b hb claims hf (S.keepPushed I.headLayout I.headSub hf) run
  exact nomatch check

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {M : Name → List Nat → V}
  {c : Fin I.gen.Ms.length} {ls : List Nat} {xs : List V}

/-- **Every class has its `ClassSort`**, at the class's former type that the generator
computed. -/
theorem Stored.classSort (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (ag : AgreeOn env m.M (I.heads m.M))
    (c : Fin I.gen.Ms.length) (A : ClassModel env₂ (I.heads m.M) (I.row c)) (ψ : Name → Nat) :
    ClassSort lim I A ψ (I.gen.formerTysC.getD c default) := by
  have ⟨T, ht, run⟩ := mapM_ok_getElem? I.gen.hformer _ _ (List.getElem?_eq_getElem c.isLt)
  rw [List.getD_eq_getElem?_getD, ht, Option.getD_some]
  change classFormerTy (pureOps (.verified lim)) (mkFEnv I.headEnv) I.p.formers (I.row c) = .ok T at run
  have ⟨_, _, _, eq, ⟨major⟩⟩ := I.rowRun c
  revert A
  rw [eq] at run ⊢
  intro A
  cases major.major with
  | member n i ms _ idx hit =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hit
    have ⟨_, name, _⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
    have e : I.p.members[i].cvT.name = n := by simpa [BlockShape.memberNames] using name
    exact S.memberClass m off ag A ⟨i, hi⟩ rfl e.symm rfl rfl run
  | outside _ _ _ _ _ _ _ _ _ _ _ _ _ inst sort =>
    exact S.outerClass m off a ha b hb A rfl inst sort run

/-- The datum's index telescope at the class's parameters admits only what the algebra's index
telescope admits. -/
theorem Selected.indices (A : I.Selected M ls xs c)
    (sort : ClassSort lim I A.toClassModel (I.recAssign ls) (I.gen.formerTysC.getD c default))
    (args : List V) (hi : FitsS (A.D.ids A.t A.φ (I.arguments M ls xs c)) args) :
    FitsS ((I.algebra M ls xs).indices c) args := by
  have ⟨_, T, _, mot, _⟩ := I.motiveAt A.scope c
  have ⟨ty, op, _⟩ := eval_motiveTy (M := I.heads M) (φ := I.recAssign ls)
    A.scope c.isLt (Nat.le_add_right _ _) mot (setFs σ₀ 0 xs) ρ₀
  rw [I.rowEq] at op
  change instPisWith (I.row c).ds (I.gen.formerTysC.getD c default) = some ty at op
  have ⟨_, read⟩ := sort.read
  have bd := fun e he => (A.scope.ds c e ((I.rowEq c).symm ▸ he)).2
  have fit := read.opened (σ := setFs σ₀ 0 xs) op bd A.params hi
  rw [sort.count] at fit
  simp only [algebra, op, Option.getD_some]
  exact fit

/-- **Every decoded major is a valid call**: at a fitting prefix, a major that decodes as some
constructor and fields is in the carrier at indices that fit. -/
theorem Stored.branchValid (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M (I.heads m.M))
    (classes : ∀ c, Nonempty (ClassModel env₂ (I.heads m.M) (I.row c)))
    (ls : List Nat) (xs : List V) (fit : FitsS (I.recPrefix m.M ls) xs)
    (v : Call V I.gen.Ms.length) (j : Nat) (fs : List V)
    (branch : I.Branch m.M ls xs v j fs) : (I.algebra m.M ls xs).Valid v := by
  have inputs := S.headInputs m off (S.prefixExt m.wf I.headLayout (I.headSub.map _)) b hb
  have ⟨c, args, x⟩ := v
  have ⟨A⟩ := classes c
  have lt : j < (I.branches c).length := by
    have ⟨_, h⟩ := branch.entry
    rw [(classCtorsOf_run (I.branchRun c)).1]
    exact (List.getElem?_eq_some_iff.mp h).1
  have hp := (S.classFit scope b hb (inputs _) fit c ⟨j, lt⟩ A (fun _ _ => rfl)).1
  let sel : I.Selected m.M ls xs c := ⟨A, scope, hp⟩
  exact sel.call (sel.indices (S.classSort m off a ha b hb ag c A _)) branch

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {M : Name → List Nat → V}
  {ψ : Name → Nat} {ps fs gs : List V}

/-- **Fields determined by the indices**: for a constructor whose fields the checker accepted
(`FieldSorts`) at a result sort `s` with value `0`, two field lists `fs`, `gs` after the same
parameters `ps` that give the same index values are equal.  Each field is a proof, hence the
point, or one of the indices. -/
theorem fieldsDetermined {cv : ConstantVal} {s : Level} {nP nF : Nat} {prop : Bool}
    {T : Name} {lps : List Name} {P F args : List Expr} {sorts : List Level}
    (wf : EnvWF env) (claims : HarvestClaims lim env M ψ)
    (closed : cv.type.hasFvar = false ∧ cv.type.looseBVarsBounded 0 = true)
    (wd : WellDenoted M ψ σ₀ ρ₀ cv.type)
    (op : openPisAtFvars (nP + nF) cv.type 0 = some
      (P ++ F, Expr.mkAppN (.const T (lps.map .param)) (P ++ args)))
    (lp : P.length = nP)
    (fields : FieldSorts (.verified lim) env prop true s nP F args nF sorts)
    (hz : s.eval ψ = 0) (len : ps.length = nP)
    (hf : FitsS (teleS M ψ (nP + nF) cv.type) (ps ++ fs))
    (hg : FitsS (teleS M ψ (nP + nF) cv.type) (ps ++ gs))
    (eq : ((piBody (nP + nF) cv.type).getAppArgs.drop nP).map
        (eval M ψ σ₀ (pushList (ps ++ fs) ρ₀)) =
      ((piBody (nP + nF) cv.type).getAppArgs.drop nP).map
        (eval M ψ σ₀ (pushList (ps ++ gs) ρ₀))) : fs = gs := by
  have lf := hf.length_eq
  have lg := hg.length_eq
  rw [List.length_append, len] at lf lg
  have strip := stripPis_isSome_of_openPisAtFvars _ op
  have opened := fun (ys : List V) (h : FitsS (teleS M ψ (nP + nF) cv.type) (ps ++ ys)) =>
    openPisAtFvars_getAppArgs_eval (M := M) (ψ := ψ) (σ := σ₀) (ρ := ρ₀) op
      (Expr.WScoped.of_not_hasFvar closed.1).fvarsBelow (ps ++ ys) h.length_eq
  rw [List.map_drop, List.map_drop, ← opened fs hf, ← opened gs hg,
    Expr.getAppArgs_mkAppN, show (Expr.const T (lps.map .param)).getAppArgs = [] from rfl,
    List.nil_append, ← List.map_drop, ← List.map_drop, List.drop_left' lp] at eq
  apply List.ext_getElem (by omega)
  intro i hi hj
  have lt : i < nF := by omega
  have ⟨v, _, u, hv, _, inf, sort, le, check⟩ := fields.2 i lt
  have atField : ∀ ys, FitsS (teleS M ψ (nP + nF) cv.type) (ps ++ ys) →
      ∃ ty, v = .fvar (nP + i) ty ∧ (u.eval ψ = 0 → ys.getD i empty = pt) := by
    intro ys fit
    have h := fit.length_eq
    rw [List.length_append] at h
    have ⟨pre, mem⟩ := fitsS_evalTele_at strip fit (nP + i) (by omega)
    have ⟨A, ha, fr, ok, _, ev⟩ := openPisAtFvars_domain closed wd op (Nat.add_lt_add_left lt _) pre
    rw [List.getElem?_append_right (by omega), lp, Nat.add_sub_cancel_left, hv,
      Option.some.injEq, Nat.zero_add] at ha
    refine ⟨A, ha, fun zero => ?_⟩
    rw [ha] at inf
    have hs := eval_mem_univ_of_infer wf claims inf sort fr ok
    change eval _ _ _ _ A ∈ˢ _ at hs
    rw [zero, ev] at hs
    have point := mem_univ_zero hs mem
    rw [List.getElem_append_right (by omega)] at point
    simp only [len, Nat.add_sub_cancel_left] at point
    rw [getD_eq_getElem_of_lt (by omega : i < ys.length)]
    exact point
  have ⟨ty, var, point⟩ := atField fs hf
  have ⟨_, _, point'⟩ := atField gs hg
  have alt : u.eval ψ = 0 ∨ v ∈ args := by
    cases h : prop with
    | false =>
      have hs := Level.leq_sound (le h) ψ
      exact .inl (by omega)
    | true =>
      rcases check h rfl with z | idx
      · exact .inl (Level.isEquiv_sound z ψ)
      exact .inr (List.contains_iff_mem.mp idx)
  rcases alt with zero | idx
  · rw [← getD_eq_getElem_of_lt hi empty, ← getD_eq_getElem_of_lt hj empty, point zero, point' zero]
  rw [var] at idx
  have same := getElem_eq_of_eval_fvars eq idx
      (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at same
  simp only [len, Nat.add_sub_cancel_left] at same
  exact same

end

end ConLeche.Model.IndSig lim
