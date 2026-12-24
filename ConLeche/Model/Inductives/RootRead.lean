module

public import ConLeche.Model.Inductives.Walk
import ConLeche.Model.Capstone
import ConLeche.Model.Inductives.PrefixCheck
import ConLeche.Model.Inductives.Arguments
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Extend.Inversions
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.ExprShape
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The root frame of the positivity walk, on values

The positivity walk opens every constructor type in its root context `I.gen.ctx`: the
parameters become the free variables `0 ..< nP`, and every application of member `i` to them
becomes the hole variable `nP + i`.  `rootVal ψ ps X` gives those variables values: the
parameter values `ps`, and member `i`'s hole value at the tuple `X`.  At `rootVal` the opened
constructor types are framed, placed and well-denoted (`rootTyped`), and reading one gives the
datum's field telescope and result indices (`rootRead`).  The support proof
(`Stored.support`, `Support.lean`) and the root step of the induction (`VisitData.root`,
`Visit.lean`) use both.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} [SetTheory V]

/-- Instantiating the leading Π-binders of a well-denoted type with well-denoted, bound-closed
terms whose values fit the binders gives a well-denoted type. -/
theorem wellDenotedTy_instPisWith {A B : Expr} {σ : Nat → V} {ρ : BVarIdx → V} {ds : List Expr}
    (h : instPisWith ds A = some B) (st : (A.stripPis ds.length).isSome = true)
    (wd : WellDenotedTy M ψ σ ρ A)
    (vars : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ WellDenoted M ψ σ ρ d)
    (fit : FitsS (evalTele M ψ σ ds.length ρ A) (ds.map (eval M ψ σ ρ))) :
    WellDenotedTy M ψ σ ρ B := by
  induction ds generalizing A with
  | nil => exact (Option.some.inj h) ▸ wd
  | cons d ds ih =>
    obtain ⟨a, r, rfl, sr⟩ := stripPis_succ st
    have ⟨bd, hd⟩ := vars d List.mem_cons_self
    have ⟨mem, rest⟩ := fit
    have tail := (WD_forallE_hoist wd.1).2 _ mem
    have ⟨sh, eq, _⟩ := evalTele_instantiate1 (M := M) (φ := ψ) (σ := σ) bd ds.length r 0 ρ sr
    rw [instE_zero] at eq
    refine ih h sh ⟨(WD_instantiate1 bd r 0 ρ hd).mpr ?_, ?_⟩ (fun a ha => vars a (.tail _ ha))
      (eq.symm ▸ rest)
    · rw [instE_zero]
      exact tail.1
    rw [eval_instantiate1 bd r 0 ρ, instE_zero]
    exact tail.2

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} [SetTheory V]

/-- Terms that differ only in annotations have the same argument values. -/
theorem getAppArgs_eval_erasedEq {A B : Expr} (h : Expr.ErasedEq A B) (ρ : BVarIdx → V) :
    A.getAppArgs.map (eval M ψ σ ρ) = B.getAppArgs.map (eval M ψ σ ρ) := by
  induction A generalizing B with
  | app _ _ f a =>
    cases B <;> simp only [Expr.ErasedEq] at h
    simp only [Expr.getAppArgs, List.map_append, List.map_singleton, f h.1, eval_erasedEq h.2]
  | _ => cases B <;> simp_all [Expr.ErasedEq, Expr.getAppArgs]

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} (I : IndSig lim env block raw env₂) {M : Name → List Nat → V}
  {ψ : Name → Nat} {ps : List V} {X : Nat → V}

/-- The root valuation: the parameter values `ps` at `0 ..< nP`, and member `i`'s hole value
at the tuple `X` at `nP + i`. -/
noncomputable abbrev rootVal (ψ : Name → Nat) (ps : List V) (X : Nat → V) : Nat → V :=
  setFs (setFs σ₀ 0 ps) I.p.nP ((I.datum M).holes ψ ps X)

theorem rootHi : I.gen.ctx.hiAt 0 = I.p.nP + I.p.k := by
  rw [I.rootCtx.1]
  simp [NestCtx.hiAt, BlockShape.nestCtx, BlockShape.memberNames, BlockShape.k]

theorem rootParamLen : I.gen.ctx.params.length = I.p.nP := by
  have ⟨cv, r, _, op⟩ := I.rootCtx.2.2
  exact Verify.openPisAtFvars_length _ op

/-- At fitting parameters, the root valuation is the crest valuation of the parameters and
the holes. -/
theorem rootCrestVal (hp : FitsS ((I.datum M).params ψ) ps) :
    I.rootVal (M := M) ψ ps X = crestVal ps ((I.datum M).holes ψ ps X) := by
  have len : ps.length = I.p.nP := hp.length_eq
  unfold rootVal
  rw [← len, ← Nat.zero_add ps.length, ← setFs_append]
  funext j
  unfold crestVal
  let as := ps ++ (I.datum M).holes ψ ps X
  change setFs σ₀ 0 as j = as.getD j empty
  by_cases hj : j < as.length
  · have h := setFs_at as (σ := σ₀) (i := 0) hj
    rwa [Nat.zero_add] at h
  rw [setFs_ge as (show 0 + as.length ≤ j by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  rfl

/-- The root context's parameters are the first member's type opened at `nP` free variables. -/
theorem rootOpening :
    ∃ r, openPisAtFvars I.p.nP (I.member 0).cvT.type 0 = some (I.gen.ctx.params, r) := by
  have ⟨cv, r, head, op⟩ := I.rootCtx.2.2
  let b : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  rw [List.head?_eq_getElem?, BlockShape.formers, List.getElem?_map,
    List.getElem?_eq_getElem b.isLt, Option.map_some, Option.some.injEq] at head
  rw [I.member_eq b, head]
  exact ⟨_, op⟩

/-- The root parameters are scoped below `nP`. -/
theorem rootParams : ∀ x ∈ I.gen.ctx.params, ScB I.p.nP x := by
  let b : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  have cl := checkConstantVal_closed (I.checkedMember b)
  have ⟨r, op⟩ := I.rootOpening
  rw [I.member_eq b] at op
  have ws := (openPisAtFvars_WScoped _ _ _ op (Expr.WScoped.of_not_hasFvar cl.1)).1
  rw [Nat.zero_add] at ws
  refine fun x hx => ⟨ws x hx, ?_⟩
  have ⟨k, hk⟩ := List.getElem?_of_mem hx
  obtain ⟨_, rfl⟩ := openPisAtFvars_index _ _ _ op k x hk
  rfl

/-- Each hole of the root context is the variable `nP + i`, annotated with member `i`'s type
instantiated at the root parameters. -/
theorem rootHole {x : Expr} (hx : x ∈ I.gen.holes) :
    ∃ (i : Fin I.p.members.length) (B : Expr), instPisWith I.gen.ctx.params I.p.members[i.val].cvT.type = some B ∧
      x = .fvar (I.p.nP + i) B := by
  obtain ⟨i, cv, B, hc, hi, rfl⟩ := nestHoles_mem I.rootCtx.2.1 x hx
  have hn : I.gen.ctx.nP = I.p.nP := by rw [I.rootCtx.1]; rfl
  rw [I.rootCtx.1] at hc
  simp only [BlockShape.nestCtx, List.getElem?_map] at hc
  obtain ⟨ms, hm, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hm
  exact ⟨⟨i, lt⟩, B, hi, by rw [hn]⟩

variable {I}

variable (I)

/-- Member `i`'s stored type is well-denoted at every free-variable valuation, and fitting block
parameters fit its parameter telescope. -/
theorem rootFormer (m : EnvModel V env) (off : OffBase env m.M) (a : EnvModel V I.E)
    (ag : AgreeOn env m.M a.M) (i : Fin I.p.members.length) (σ : Nat → V)
    (hp : FitsS ((I.datum m.M).params ψ) ps) :
    WellDenotedTy a.M ψ σ ρ₀ I.p.members[i.val].cvT.type ∧
      FitsS (evalTele a.M ψ σ I.p.nP ρ₀ I.p.members[i.val].cvT.type) ps := by
  have check := I.checkedMember i
  have ⟨cl, lv, cr, _⟩ := checkConstantVal_typeWF check
  have hl : I.p.members[i.val].cvT.type.allLevelParamsDefined I.p.lps = true := by
    rw [← I.declaredLevels i, ← (I.memberAt i).lps]
    exact lv
  have ht := checkedType m off check ψ
  refine ⟨⟨(WD_fvar_irrel cl σ₀ σ ρ₀).mp ((WD_congr_M ag ρ₀ cr).mp ht.1), ?_⟩, ?_⟩
  · rw [eval_fvar_irrel cl σ σ₀, ← eval_congr_M ag ρ₀ cr]
    exact ht.2
  rw [evalTele_fvar_irrel σ σ₀ _ _ cl, ← evalTele_congr_M ag _ _ cr,
    ← evalTele_level_congr (assign_map_self ψ I.p.lps) hl _, ← I.member_eq i]
  exact (I.common m off i _).fitsS_iff.mpr hp

/-- **The root variables are placed**: at fitting parameters and a tuple `X` in the tuple space,
the value of every parameter and hole variable of the root context at `rootVal` lies in the
value of its annotation (`FvarsOk`). -/
theorem rootPlaced (m : EnvModel V env) (off : OffBase env m.M) (a : EnvModel V I.E)
    (ag : AgreeOn env m.M a.M) (hp : FitsS ((I.datum m.M).params ψ) ps)
    (hX : InTupleSpace ((I.datum m.M).w ψ) (I.datum m.M).N ((I.datum m.M).idx ψ ps) X) :
    ∀ e ∈ I.gen.ctx.params ++ I.gen.holes, FvarsOk a.M ψ (I.rootVal (M := m.M) ψ ps X) e := by
  let D := I.datum m.M
  let hs := D.holes ψ ps X
  let σ := I.rootVal (M := m.M) ψ ps X
  let b : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  have ⟨wd, fit⟩ := I.rootFormer m off a ag b σ hp
  have cl := checkConstantVal_closed (I.checkedMember b)
  have ⟨r, op⟩ := I.rootOpening
  rw [I.member_eq b] at op
  have vals : ∀ i, i < ps.length → σ i = ps.getD i empty := by
    intro i hi
    have h := setFs_at ps (σ := σ₀) (i := 0) hi
    rw [Nat.zero_add] at h
    exact (setFs_lt hs (by have len := fit.length_eq; omega)).trans h
  have self : Rules.setFList σ 0 ps = σ := by
    rw [setFList_eq_setFs]
    funext l
    by_cases h : l < ps.length
    · have e := setFs_at ps (σ := σ) (i := 0) h
      rw [Nat.zero_add] at e
      exact e.trans (vals l h).symm
    exact setFs_ge ps (by omega)
  have ⟨_, _, pars, _⟩ := Rules.openPisAtFvars_sem I.p.nP ps σ op (frame0_of_closed cl.1 cl.2)
    (stripPis_isSome_of_openPisAtFvars _ op) fit.length_eq
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar cl.1)) wd.1 fit
  rw [self] at pars
  have pvals : I.gen.ctx.params.map (eval a.M ψ σ ρ₀) = ps := by
    have h := eval_fvars_setFsAt (M := a.M) (φ := ψ) (d := 0) σ ρ₀
      (fun i v hv => openPisAtFvars_index _ _ _ op i v hv)
      (as := ps) (by rw [I.rootParamLen]; exact Nat.le_of_eq fit.length_eq.symm)
    have len := I.rootParamLen.trans fit.length_eq.symm
    rw [← setFList_eq_setFs, self, len, List.take_length] at h
    exact h
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact pars e he
  obtain ⟨i, B, inst, rfl⟩ := I.rootHole he
  have ⟨wdi, fi⟩ := I.rootFormer m off a ag i σ hp
  have ⟨s, bs, strip, level⟩ := I.memberSort i
  have sh := Option.isSome_iff_exists.mpr ⟨_, strip⟩
  have short := stripPis_isSome_le (Nat.le_add_right _ _) sh
  have wdB := wellDenotedTy_instPisWith inst (I.rootParamLen.symm ▸ short) wdi
      (fun d hd => ⟨(I.rootParams d hd).2,
    by
      have ⟨k, hk⟩ := List.getElem?_of_mem hd
      obtain ⟨ty, rfl⟩ := openPisAtFvars_index _ _ _ op k d hk
      trivial⟩) (by rw [pvals, I.rootParamLen]; exact fi)
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · refine ⟨?_, wdB⟩
    have ev := (evalTele_instPisWith (M := a.M) (φ := ψ) σ _ ρ₀ 0 inst
      (fun d hd => (I.rootParams d hd).2) (by rw [Nat.add_zero, I.rootParamLen]; exact short)).2 [] rfl
    simp only [pushList, piBody, pvals, I.rootParamLen] at ev
    rw [ev, eval_piTele _ _ (stripPis_piBody _ _ _ sh)]
    have read : ∀ is, eval a.M ψ σ (pushList is (pushList ps ρ₀))
        (piBody I.p.members[i.val].nIdx (piBody I.p.nP I.p.members[i.val].cvT.type)) =
          (univ (D.w ψ) : V) := by
      intro is
      rw [piBody_piBody sh, (stripPis_sort strip).1, eval_sort, level, ← I.height_eq i ψ]
      rfl
    rw [piTele_congr _ (fun is _ => read is)]
    have ⟨cl, lv, cr, _⟩ := checkConstantVal_typeWF (I.checkedMember i)
    have hl : I.p.members[i.val].cvT.type.allLevelParamsDefined I.p.lps = true := by
      rw [← I.declaredLevels i, ← (I.memberAt i).lps]
      exact lv
    have eq : piTele (evalTele a.M ψ σ I.p.members[i.val].nIdx (pushList ps ρ₀)
        (piBody I.p.nP I.p.members[i.val].cvT.type)) (fun _ => univ (D.w ψ)) = D.holeTy ψ ps i := by
      rw [evalTele_congr_σ (d := 0) (σ' := σ₀) (fun _ h => nomatch h) _ _
        (fvarsBelow_piBodyE _ (Expr.WScoped.fvarsBelow (Expr.WScoped.of_not_hasFvar cl))),
        ← evalTele_congr_M ag _ _ (piBody_constsResolve I.p.nP cr),
        ← evalTele_level_congr (assign_map_self ψ I.p.lps) (piDefined _ hl) _]
      change _ = piTele (I.indices m.M (I.p.lps.map ψ) ps i) (fun _ => univ (D.w ψ))
      rw [indices, I.member_eq i, assign]
    change σ (I.p.nP + i) ∈ˢ _
    rw [eq, show σ (I.p.nP + i) = hs.getD i empty from setFs_at hs (by
      rw [show hs.length = D.k from D.holes_length _ _ _]; exact i.isLt)]
    exact D.holes_mem (Nat.le_refl _) hX.toU i i.isLt
  rcases fvarLeaves_instPisWith inst l hl with h | ⟨v, hv, h⟩
  · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar (checkConstantVal_closed (I.checkedMember i)).1] at h
    exact nomatch h
  exact pars v hv l h

/-- The root context's parameter and hole variables are scoped below the root depth and have
bounded leaves. -/
theorem rootBinder {e : Expr} (he : e ∈ I.gen.ctx.params ++ I.gen.holes) :
    ScB (I.gen.ctx.hiAt 0) e ∧ Expr.LeavesBounded e := by
  let b : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  have ⟨r, op⟩ := I.rootOpening
  rw [I.member_eq b] at op
  have cl := checkConstantVal_closed (I.checkedMember b)
  have parms (x : Expr) (hx : x ∈ I.gen.ctx.params) : Expr.LeavesBounded x := by
    intro l hl
    have h := Verify.openPisAtFvars_leaves _ op l (Or.inr ⟨x, hx, hl⟩)
    simp only [Expr.fvarLeaves_eq_nil_of_not_hasFvar cl.1, List.not_mem_nil, false_or] at h
    exact (Verify.openPisAtFvars_bounded _ op cl.2).2 _ h
  rcases List.mem_append.mp he with he | he
  · exact ⟨(I.rootParams e he).mono (by rw [I.rootHi]; omega), parms e he⟩
  obtain ⟨i, B, inst, rfl⟩ := I.rootHole he
  have ct := checkConstantVal_closed (I.checkedMember i)
  have sb : ScB I.p.nP B := ScB.of_instPisWith inst (ScB.of_closed ct.1 ct.2 _) I.rootParams
  rw [I.rootHi]
  refine ⟨ScB.fvar (Nat.add_lt_add_left i.isLt _) (sb.mono (Nat.le_add_right _ _)), ?_⟩
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact sb.2
  rcases fvarLeaves_instPisWith inst l hl with h | ⟨v, hv, h⟩
  · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar ct.1] at h
    exact nomatch h
  exact parms v hv l h

/-- **The opened constructor types are well-formed at the root**: constructor `j` of member `i`,
opened in the root context, is framed at the root depth, and placed and well-denoted at
`rootVal`. -/
theorem rootTyped (m : EnvModel V env) (off : OffBase env m.M) (a : EnvModel V I.E)
    (claims : HarvestClaims lim I.E a.M ψ) (ag : AgreeOn env m.M a.M) (hp : FitsS ((I.datum m.M).params ψ) ps)
    (hX : InTupleSpace ((I.datum m.M).w ψ) (I.datum m.M).N ((I.datum m.M).idx ψ ps) X)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    Frame (I.gen.ctx.hiAt 0) (I.ctor i j).opened ∧
      FvarsOk a.M ψ (I.rootVal (M := m.M) ψ ps X) (I.ctor i j).opened ∧
      WellDenotedTy a.M ψ (I.rootVal (M := m.M) ψ ps X) ρ₀ (I.ctor i j).opened := by
  let C := I.ctor i j
  have len : I.p.memberNames.length ≤ I.gen.holes.length := by
    rw [nestHoles_length I.rootCtx.2.1, I.rootCtx.1]
    exact Nat.le_refl _
  have ct := checkConstantVal_closed C.run.1.2
  have sub := fvarLeaves_nestCrest ct.1 len C.opening
  have sc := ScB.of_nestCrest (ScB.of_closed ct.1 ct.2 0) len
    (fun x hx => (I.rootBinder hx).1) C.opening
  have fr : Frame (I.gen.ctx.hiAt 0) C.opened := ⟨sc.1, sc.2, fun l hl => by
    have ⟨x, hx, h⟩ := sub l hl
    exact (I.rootBinder hx).2 l h⟩
  have placed : FvarsOk a.M ψ (I.rootVal (M := m.M) ψ ps X) C.opened := by
    intro l hl
    have ⟨x, hx, h⟩ := sub l hl
    exact I.rootPlaced m off a ag hp hX x hx l h
  have ⟨_, _, inf, sort⟩ := C.typed
  rw [pureOps_inferType] at inf
  rw [pureOps_ensureSort] at sort
  exact ⟨fr, placed, (claims.infer inf fr _ placed).1,
    IsTy_of_mem_univ (eval_mem_univ_of_infer a.wf claims inf sort fr placed)⟩

/-- The root key map sends a variable only to a variable of the same index. -/
theorem rootKey {k : Nat} {v : Expr} (hv : nestKeyMap I.gen.ctx.params I.gen.holes k = some v) :
    ∃ B, v = .fvar k B := by
  unfold nestKeyMap at hv
  split at hv
  · have ⟨r, op⟩ := I.rootOpening
    have ⟨ty, ht⟩ := openPisAtFvars_index _ _ _ op k v hv
    exact ⟨ty, (Nat.zero_add k) ▸ ht⟩
  rename_i hk
  have lt : k - I.gen.ctx.params.length < I.gen.holes.length := (List.getElem?_eq_some_iff.mp hv).1
  have hlt : k - I.gen.ctx.params.length < I.gen.ctx.names.length :=
    nestHoles_length I.rootCtx.2.1 ▸ lt
  have ⟨_, B, _, _, he⟩ := nestHoles_getElem? I.rootCtx.2.1 hlt
  rw [hv, Option.some.injEq] at he
  have hn : I.gen.ctx.nP = I.gen.ctx.params.length := by
    rw [I.rootParamLen, I.rootCtx.1]
    rfl
  rw [hn, Nat.add_sub_of_le (Nat.le_of_not_gt hk)] at he
  exact ⟨B, he⟩

/-- A constructor type opened in the root context differs from its abstracted form only in
free-variable annotations. -/
theorem rootAnno (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    Expr.ErasedEq (I.ctor i j).opened (I.ctor i j).abstracted := by
  have h := (I.ctor i j).opening
  rw [nestCrest, I.rootParamLen, (I.ctor i j).canon, Option.map_some, Option.some.injEq] at h
  rw [← h]
  exact Expr.replaceFVars_fvars_erasedEq (fun _ _ => I.rootKey) _

variable {I} {σ : Nat → V}

/-- **An opened constructor type read at the root**: at `rootVal` with fitting parameters,
constructor `j` of member `i`, opened in the root context, has the datum's field telescope at
the holes of `X`, and the arguments of its conclusion read as the datum's result indices. -/
theorem rootRead (I : IndSig lim env block raw env₂) (m : EnvModel V env) (a : EnvModel V I.E)
    (ag : AgreeOn env m.M a.M) (hp : FitsS ((I.datum m.M).params ψ) ps)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) (X : Nat → V) :
    let D := I.datum m.M
    let hs := D.holes ψ ps X
    let σ := I.rootVal (M := m.M) ψ ps X
    let C := (I.ctor i j).opened
    evalTele a.M ψ σ (I.entry i j).2 ρ₀ C = D.fields ψ i j ps hs ∧
    ∀ fs, D.resIdx ψ i j ps hs fs =
      (piBody (I.entry i j).2 C).getAppArgs.map (eval a.M ψ σ (pushList fs ρ₀)) := by
  simp only
  rw [I.rootCrestVal hp]
  have ⟨read, vals⟩ := I.readBody m a ag i j ψ ps ((I.datum m.M).holes ψ ps X)
  have ⟨eq, body⟩ := evalTele_erasedEq (I.rootAnno i j) (M := a.M) (φ := ψ)
    (σ := crestVal ps ((I.datum m.M).holes ψ ps X)) (I.entry i j).2 ρ₀
  exact ⟨eq.trans read,
      fun fs => (vals fs).trans (getAppArgs_eval_erasedEq body (pushList fs ρ₀)).symm⟩

end ConLeche.Model.IndSig lim
