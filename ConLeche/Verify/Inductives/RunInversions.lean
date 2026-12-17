module

public import ConLeche.Kernel.Basis.Names
public import ConLeche.Kernel.Inductives.BlockInstall
public import ConLeche.Kernel.Inductives.ClassRead
public import ConLeche.Kernel.Inductives.GenRec
public import ConLeche.Kernel.Inductives.Positivity
public import ConLeche.Kernel.Inductives.RecCheck
public import ConLeche.Kernel.Inductives.StreamRecs
public import ConLeche.Kernel.Install
public import ConLeche.Verify.Inductives.PosDeriv
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Verify.Inductives.GenRecScoped
public import ConLeche.Verify.Shift
import ConLeche.Verify.Abstract
import ConLeche.Verify.EnvBound
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Level
import ConLeche.Verify.Subst
import ConLeche.Verify.Inductives.ExprShape

public section

/-!
# The inductive checks' passing runs, read back

What a passing run of the kernel's inductive checks says (`targetMajorNfs`,
`classFieldsAgree`, `classCtorsOf`, `familyKeyCheck`, the block pushes, ...): inversions
of kernel functions, used by the model's inductive tier (`Model/Inductives/`).
-/

namespace ConLeche

section
variable {env : Env}

/-- Every pin the checker's `targetPinTys` accepted has an inferred type. -/
theorem targetPinTys_infer {d : Nat} {ds : List Expr}
    (run : targetPinTys (pureOps .verified) env d ds = .ok ()) {x : Expr} (hx : x ∈ ds) :
    ∃ t, inferTypeCore .verified false env d x = .ok t := by
  induction ds with
  | nil => exact nomatch hx
  | cons a ds ih =>
    unfold targetPinTys at run
    have ⟨t, ht, h⟩ := exceptBind_ok run
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [pureOps_inferType] at ht
      exact ⟨_, ht⟩
    exact ih h hmem

end

section
variable {env : Env}

theorem familyKeyCheck_inv {E : Env} {n : Name} {us : List Level} {ds : List Expr} {d : Nat}
    (h : familyKeyCheck (pureOps .verified) (mkFEnv E).env (mkFEnv E).find? d n us ds = .ok ()) :
    ∃ cv caps, E.find? n = some (.indInfo cv caps) ∧ us.length = cv.levelParams.length := by
  simp only [familyKeyCheck, mkFEnv_find?] at h
  split at h
  · rename_i cv caps hf
    refine ⟨cv, caps, hf, ?_⟩
    by_cases hl : us.length = cv.levelParams.length
    · exact hl
    simp [hl, bind, Except.bind, throw] at h
  exact nomatch h

end

section
variable {env : Env}

/-- A constant found after a push is `env`'s or a pushed one. -/
theorem Env.find?_pushDelta_inv {E : Env} {cs : List ConstantInfo} (layout : E = env.pushDelta cs [])
    {n : Name} {ci : ConstantInfo} (h : E.find? n = some ci) :
    env.find? n = some ci ∨ ci ∈ cs := by
  rw [layout] at h
  unfold Env.pushDelta Env.find? at h
  simp only [List.find?_append] at h
  cases e : cs.reverse.find? (·.name == n) with
  | none => rw [e] at h; exact .inl h
  | some a =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact .inr (List.mem_reverse.mp (List.mem_of_find?_eq_some e))

end

theorem ClassRead.motPosOf_length (slots : List ClassSlot) :
    (ClassRead.motPosOf slots).length = (ClassRead.classes ⟨slots, []⟩).length := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    rw [show s :: ss = [s] ++ ss from rfl, ClassRead.motPosOf_append, List.length_append,
      List.length_map, ih]
    cases s <;> simp [ClassRead.classes, ClassRead.motPosOf, Nat.add_comm]

theorem classRead_recCls_lt {nP : Nat} {pc : Name → Nat} {rs : List RecShape} {rd : ClassRead}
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
  · exact (ClassRead.motPosOf_length slots) ▸ (show c < (ClassRead.motPosOf slots).length from
      classOfMotiveVar_lt hh)
  exact nomatch hh

/-- The slot `classMinorSlot` returns holds the minor premise of class `c`'s constructor `C`. -/
theorem classMinorSlot_inv {rd : ClassRead} {c s : Nat} {C : Name} {ihs : List (Nat × Nat)}
    (h : classMinorSlot (m := CheckM) rd c C = .ok (s, ihs)) :
    rd.slots[s]? = some (.minor c C ihs) := by
  simp only [classMinorSlot] at h
  split at h
  · rename_i x eq
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst x
    have mem := List.mem_filterMap.mp ((congrArg (List.Mem (s, ihs)) eq).mpr List.mem_cons_self)
    have ⟨i, _, found⟩ := mem
    split at found
    · rename_i c' C' ihs' slot
      split at found
      · rename_i ok
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        rw [← found.1, ← found.2, ← ok.1, ← ok.2]
        exact slot
      exact nomatch found
    exact nomatch found
  exact nomatch h

/-- Branch `j` of a successful `classCtorsOf` run is `classCtorOf`'s result at constructor
`j`. -/
theorem classCtorsOf_getElem {E : Env} {p : BlockShape} {tys : List Expr} {rd : ClassRead}
    {ms : List TargetMajor} {c : Nat} {cs : List (ConstantVal × Nat)} {bs : List ClassCtor}
    (h : classCtorsOf (pureOps .verified) E p tys rd ms c cs = .ok bs) {j : Nat}
    {a : ConstantVal × Nat} {b : ClassCtor} (ha : cs[j]? = some a) (hb : bs[j]? = some b) :
    classCtorOf (pureOps .verified) E p tys rd ms c a = .ok b := by
  induction cs generalizing bs j with
  | nil => simp at ha
  | cons u us ih =>
    unfold classCtorsOf at h
    have ⟨x, hx, rest⟩ := exceptBind_ok h
    have ⟨xs, hs, eq⟩ := exceptBind_ok rest
    simp only [pure, Except.pure, Except.ok.injEq] at eq
    subst bs
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst a b
      exact hx
    | succ j => exact ih hs ha hb

section
variable {prog : List NestHole}

/-- The image of a pushed frame's `i`-th hole: the group's `i`-th container applied to the
frame's parameters, themselves read back. -/
theorem nestHoleImg_grpNews {ctx : NestCtx} {us : List Level} {ds : List Expr}
    (hd : ∀ x ∈ ds, x.fvarsBelow (ctx.hiAt prog.length))
    {grp : List (Name × Expr)} {i : Nat} (hi : i < grp.length) :
    nestHoleImg ctx ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + i) =
      some (Expr.mkAppN (.const grp[i].1 us) (ds.map (·.replaceFVars (nestHoleImg ctx prog)))) := by
  let news := grpNews us ds (ctx.hiAt prog.length) grp
  have hl : news.length = grp.length := by simp [news, grpNews]
  have he : (news.reverse ++ prog).reverse[prog.length + i]? = some
      (⟨⟨grp[i].1, us, ds⟩, ctx.hiAt prog.length, grp[i].2.piBinders.1.length⟩ : NestHole) := by
    rw [List.reverse_append, List.reverse_reverse, List.getElem?_append_right (by simp),
      List.length_reverse, Nat.add_sub_cancel_left]
    simp [news, grpNews, hi]
  have h := nestHoleImg_frame (ctx := ctx) he
  rw [show ctx.hiAt (prog.length + i) = ctx.hiAt prog.length + i by simp [NestCtx.hiAt, Nat.add_assoc],
    List.length_append, List.length_reverse, show news.length + prog.length - (prog.length + i)
      = news.length - i by omega, List.drop_append_of_le_length (by simp)] at h
  rw [h]
  congr 2
  exact List.map_congr_left fun
      e he => Expr.replaceFVars_congr_below (fun _ h => nestHoleImg_suffix _ _ h) e (hd e he)

end

section
variable {E : Env} {p : BlockShape} {tys : List Expr} {pfvs : List Expr} {ds : List Expr}
  {us : List Level} {ctors : List (ConstantVal × Nat)} {e : NestCtorNf}

/-- An entry of one of the constructors that the class matches is among the entries
`targetMajorNfs` keeps. -/
theorem targetMajorNfs_mem {es nfs : List NestCtorNf}
    (run : targetMajorNfs (pureOps .verified) E p tys pfvs us ds ctors es = .ok nfs)
    (mem : e ∈ es) (ctor : ctors.any (·.1.name == e.ctor) = true)
    (hit : targetClassMatch (pureOps .verified) E p tys pfvs us ds e.lvls e.ds = .ok true) :
    e ∈ nfs := by
  induction es generalizing nfs with
  | nil => exact nomatch mem
  | cons a as ih =>
    have h := run
    unfold targetMajorNfs at h
    have ⟨rest, run, eq⟩ := exceptBind_ok h
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [ite_eq_left ctor, hit] at eq
      cases Except.ok.inj eq
      exact List.mem_cons_self
    have inRest := ih run mem
    split at eq
    · have ⟨pass, _, out⟩ := exceptBind_ok eq
      cases pass
      · cases Except.ok.inj out
        exact inRest
      · cases Except.ok.inj out
        exact List.mem_cons_of_mem _ inRest
    · cases Except.ok.inj eq
      exact inRest

end

section
variable {E : Env} {p : BlockShape} {tys : List Expr} {e : NestCtorNf}

/-- Every entry that `classNodesAgree` checks has, at position `i`, a domain that `targetK53`
accepts. -/
theorem classNodesAgree_targetK53 {M : TargetMajor} {tele vs : List Expr} {leaf : Expr} {i : Nat}
    {n : Name}
    {es : List NestCtorNf}
    (run : classNodesAgree (pureOps .verified) E p tys M tele leaf vs i n es = .ok ())
    (mem : e ∈ es) :
    ∃ f, ((targetPiDomsWith vs e.ty).getD [])[i]? = some f ∧
      targetK53 (pureOps .verified) E p tys M tele leaf f = .ok true := by
  induction es with
  | nil => exact nomatch mem
  | cons a as ih =>
    unfold classNodesAgree at run
    split at run
    · rename_i f hf
      have ⟨b, hb, tail⟩ := exceptBind_ok run
      cases b
      · simp [bind, Except.bind, throw] at tail
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, hf, hb⟩
        exact ih tail mem
    · simp [throw] at run

end

section
variable {E : Env} {p : BlockShape} {tys : List Expr} {e : NestCtorNf}

/-- **A recursive field has an accepted domain**: when `classFieldsAgree` accepts and slot `j` is
recursive into class `t` with `k` arguments, every checked entry has, at position `i + j`, a
domain that `targetK53` accepts against the field's telescope and leaf. -/
theorem classFieldsAgree_targetK53 {Ms : List TargetMajor} {vs : List Expr} {n : Name}
    {es : List NestCtorNf} {ks : List ClassField} {i j t k : Nat}
    (run : classFieldsAgree (pureOps .verified) E p tys Ms vs n es i ks = .ok ())
    (slot : ks[j]? = some (.recursive t k)) (mem : e ∈ es) :
    ∃ tele leaf f, (vs.getD (i + j) default).fvarTypeD.stripPis k = some (tele, leaf) ∧
      classLeafAt (Ms.getD t default) leaf = true ∧
      ((targetPiDomsWith vs e.ty).getD [])[i + j]? = some f ∧
      targetK53 (pureOps .verified) E p tys (Ms.getD t default) tele leaf f = .ok true := by
  induction ks generalizing i j with
  | nil => exact nomatch slot
  | cons q qs ih =>
    cases q with
    | ordinary =>
      cases j with
      | zero => exact nomatch slot
      | succ j =>
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact ih run slot
    | recursive a b =>
      unfold classFieldsAgree at run
      have ⟨⟨tele, leaf⟩, unwrap, rest⟩ := exceptBind_ok run
      have st := unwrapOr_ok unwrap
      dsimp only at rest
      split at rest
      · rename_i leafAt
        have ⟨u, call, tail⟩ := exceptBind_ok rest
        cases j with
        | zero =>
          obtain ⟨rfl, rfl⟩ := ClassField.recursive.inj (Option.some.inj slot)
          rw [Nat.add_zero]
          have ⟨f, h, valid⟩ := classNodesAgree_targetK53 call mem
          exact ⟨tele, leaf, f, st, leafAt, h, valid⟩
        | succ j =>
          rw [show i + (j + 1) = i + 1 + j by omega]
          exact ih tail slot
      · simp [bind, Except.bind, throw] at rest

end

section
variable {env : Env}

/-- A checked constant's type has no free variables and no loose bound variables. -/
theorem checkConstantVal_closed {cv : ConstantVal}
    (h : checkConstantVal (pureOps .verified) env cv = .ok ()) :
    cv.type.hasFvar = false ∧ cv.type.looseBVarsBounded 0 = true := by
  have ⟨_, _, bound, fv, _⟩ := checkConstantVal_inv h
  exact ⟨fv, bound⟩

end

theorem blockRecs_names (p : BlockShape) (rs : List RecShape) :
    (blockRecs p rs).map ConstantInfo.name = rs.map (·.cvR.name) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (r.cvR.name :: ·) ih

/-- A passing rule-shape check lists the rules' constructors as the given constructors, in
order. -/
theorem streamRulesShape_names {n : Name} {rs : List RecRule} {cs : List (ConstantVal × Nat)}
    (h : streamRulesShape (m := CheckM) n rs cs = .ok ()) :
    rs.map RecRule.ctor = cs.map (·.1.name) := by
  induction rs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons => simp [streamRulesShape, throw, throwThe, MonadExceptOf.throw] at h
  | cons r rs ih =>
    cases cs with
    | nil => simp [streamRulesShape, throw, throwThe, MonadExceptOf.throw] at h
    | cons c cs =>
      unfold streamRulesShape at h
      by_cases e : (r.ctor == c.1.name && r.nfields == c.2) = true
      · simp only [e, ↓reduceIte] at h
        rw [List.map_cons, List.map_cons, ih h, beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).1]
      simp [e, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

section
variable {env : Env}

/-- A constructor found after pushing the formers was stored before. -/
theorem consBlockInds_ctorInfo {p : BlockShape} {flag : Bool} {n : Name} {cv : ConstantVal}
    {np nf : Nat} {t : Name} {cs : List ConstantVal} {k : Nat}
    (h : (consBlockInds p flag cs k env).find? n = some (.ctorInfo cv np nf t)) :
    env.find? n = some (.ctorInfo cv np nf t) := by
  induction cs generalizing k env with
  | nil => exact h
  | cons c cs ih =>
    unfold consBlockInds at h
    have hh := ih h
    rw [Env.find?_cons] at hh
    split at hh
    · exact nomatch hh
    exact hh

end

/-- A name outside the reserved basis names has its `rec` child outside them too. -/
theorem reservedBasisNames_rec {n : Name} (h : reservedBasisNames.contains n = false) :
    reservedBasisNames.contains (n.str "rec") = false := by
  simp +decide [reservedBasisNames, eqName, eqReflName, natName, natZeroName, natSuccName,
    emptyName, falseName, quotName, quotMkName, quotLiftName, quotIndName, quotSoundName] at h ⊢
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

theorem PosTree.mem_forest {t u : PosTree} {ts : List PosTree} (ht : t ∈ ts) (hu : u ∈ t.nodes) :
    u ∈ PosTree.forest ts := by
  induction ts with
  | nil => exact nomatch ht
  | cons v vs ih =>
    rw [PosTree.mem_forest_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact .inl hu
    exact .inr (ih h)

end ConLeche
