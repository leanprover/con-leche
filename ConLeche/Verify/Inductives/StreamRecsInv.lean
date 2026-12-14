module

import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.BlockWF
public import ConLeche.Kernel.Inductives.BlockInstall
public import ConLeche.Kernel.Inductives.StreamRecs

public section

/-!
# The stored recursors' install list (task #431)

`streamRecs` — what the install conses once the stored recursors agree
with the generated ones — keeps the generated family's names, level
parameters, majors and length; only the types and the right-hand sides
are the records'.
-/

namespace ConLeche

/-- **The stream's recursors at the generated ones' positions**: each generated recursor with the
stream's type and right-hand sides (the generated constant is the record's with the generated type,
`classRecTyOk`, so this is the record's constant). -/
@[expose] def streamRecs (recs : List RecShape) (out : List (ConstantVal × TargetMajor × List Expr)) :
    List (ConstantVal × TargetMajor × List Expr) :=
  List.zipWith (fun rc g => ({ g.1 with type := rc.cvR.type }, g.2.1, rc.rules.map (·.rhs)))
    recs out

theorem streamRecs_length {recs : List RecShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} (h : out.length = recs.length) :
    (streamRecs recs out).length = out.length := by
  simp [streamRecs, List.length_zipWith, h]

theorem streamRecs_getElem? {recs : List RecShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} {j : Nat}
    {o : ConstantVal × TargetMajor × List Expr} (h : (streamRecs recs out)[j]? = some o) :
    ∃ rc g, recs[j]? = some rc ∧ out[j]? = some g ∧
      o = ({ g.1 with type := rc.cvR.type }, g.2.1, rc.rules.map (·.rhs)) := by
  simp only [streamRecs, List.getElem?_zipWith] at h
  cases hr : recs[j]? with
  | none => rw [hr] at h; simp at h
  | some rc =>
    cases hg : out[j]? with
    | none => rw [hr, hg] at h; simp at h
    | some g =>
      rw [hr, hg] at h
      exact ⟨rc, g, rfl, rfl, (Option.some.inj h).symm⟩

theorem streamRecs_getElem?_of {recs : List RecShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} {j : Nat} {rc : RecShape}
    {g : ConstantVal × TargetMajor × List Expr} (hr : recs[j]? = some rc)
    (hg : out[j]? = some g) :
    (streamRecs recs out)[j]? = some ({ g.1 with type := rc.cvR.type }, g.2.1,
      rc.rules.map (·.rhs)) := by
  simp only [streamRecs, List.getElem?_zipWith, hr, hg]

theorem mem_streamRecs {recs : List RecShape}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    {t : ConstantVal × TargetMajor × List Expr} (h : t ∈ streamRecs recs out) :
    ∃ g ∈ out, t.1.name = g.1.name ∧ t.1.levelParams = g.1.levelParams ∧ t.2.1 = g.2.1 := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h
  obtain ⟨rc, g, -, hg, rfl⟩ := streamRecs_getElem? hj
  exact ⟨g, List.mem_of_getElem? hg, rfl, rfl, rfl⟩

theorem streamRecs_map_name {recs : List RecShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} (h : out.length = recs.length) :
    (streamRecs recs out).map (·.1.name) = out.map (·.1.name) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  cases hg : out[j]? with
  | none =>
    have : (streamRecs recs out)[j]? = none := by
      rw [List.getElem?_eq_none_iff, streamRecs_length h]
      exact List.getElem?_eq_none_iff.mp hg
    rw [this]
  | some g =>
    obtain ⟨rc, hr⟩ : ∃ rc, recs[j]? = some rc := by
      have hj := (List.getElem?_eq_some_iff.mp hg).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [streamRecs_getElem?_of hr hg]
    rfl

/-! ## Names, and the stored major's reading -/

/-- Two rule-less recursor conses at the same names find the same names. -/
theorem isSome_consBlockRecsBare_bare {q : BlockShape} :
    ∀ {m : Nat} {l l' : List (ConstantVal × Nat)} {envA envB : Env},
      (∀ n, (envA.find? n).isSome = true → (envB.find? n).isSome = true) →
      l.map (·.1.name) = l'.map (·.1.name) →
      ∀ n, ((consBlockRecsBare q m l envA).find? n).isSome = true →
        ((consBlockRecsBare q m l' envB).find? n).isSome = true
  | _, [], [], _, _, hf, _, n, h => hf n h
  | _, [], _ :: _, _, _, _, hn, _, _ => by simp at hn
  | _, _ :: _, [], _, _, _, hn, _, _ => by simp at hn
  | m, (cv, k) :: rest, (cvB, kB) :: restB, envA, envB, hf, hn, n, h => by
    simp only [List.map_cons, List.cons.injEq] at hn
    simp only [consBlockRecsBare] at h ⊢
    exact isSome_consBlockRecsBare_bare (find?_cons_mono (c := .recInfo cv _ _ _ [])
      (c' := .recInfo cvB _ _ _ []) hn.1 hf) hn.2 n h

/-- `streamNestedOk` at a `.nested` firing: the stored type's major domain
is the container at the firing data. -/
theorem streamNestedOk_read {ty : Expr} {mI rP : Nat} {lvls : List Level} {pins : List Expr}
    (h : streamNestedOk ty mI rP (.nested lvls pins) = true) :
    ∃ pre dom body D,
      ty.stripPis mI = some (pre, .forallE dom body) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
          (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i)) := by
  cases hs : ty.stripPis mI with
  | none => simp [streamNestedOk, hs] at h
  | some pr =>
    obtain ⟨pre, b⟩ := pr
    cases b with
    | forallE dom body =>
      simp only [streamNestedOk, hs] at h
      cases hfn : dom.getAppFn with
      | const D us =>
        simp only [hfn, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨pre, dom, body, D, rfl, by rw [hfn, h.1], h.2⟩
      | _ => simp [hfn] at h
    | _ => simp [streamNestedOk, hs] at h


/-! ## The stored check, inverted (at an `Except` run) -/

section Inv

variable {ops : CheckerOps CheckM} {fe : FEnv}

/-- **`streamRulesShape`, inverted**: each rule's field count is its constructor's. -/
theorem streamRulesShape_inv {rec : Name} :
    ∀ {rs : List RecRule} {cs : List (ConstantVal × Nat)},
      streamRulesShape (m := CheckM) rec rs cs = .ok () →
      ∀ (j : Nat) (r : RecRule) (c : ConstantVal × Nat), rs[j]? = some r → cs[j]? = some c →
        r.nfields = c.2
  | [], _, _, j, r, c, hr, _ => by simp at hr
  | _ :: _, [], _, j, r, c, _, hc => by simp at hc
  | r0 :: rs, c0 :: cs, h, j, r, c, hr, hc => by
    unfold streamRulesShape at h
    by_cases hb : (r0.ctor == c0.1.name && r0.nfields == c0.2) = true
    · have h' : streamRulesShape (m := CheckM) rec rs cs = .ok () := by
        simpa [hb, pure, Except.pure, bind, Except.bind] using h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hc
        subst hr hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact hb.2
      | succ j => exact streamRulesShape_inv h' j r c (by simpa using hr) (by simpa using hc)
    · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- **`ruleBinds`, inverted**: the rule has its λs. -/
theorem ruleBinds_inv {rec : Name} {rP : Nat} {r : RecRule}
    (h : ruleBinds (m := CheckM) rec rP r = .ok ()) :
    (r.rhs.stripLams (rP + r.nfields)).isSome = true := by
  unfold ruleBinds at h
  by_cases hs : (r.rhs.stripLams (rP + r.nfields)).isSome = true
  · exact hs
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at h

theorem streamRulesCheck_inv {rec : Name} {lps : List Name} {rP : Nat} :
    ∀ {rs : List RecRule} {gs : List Expr},
      streamRulesCheck ops fe rec lps rP rs gs = .ok () →
      rs.length = gs.length ∧ ∀ (i : Nat) (r : RecRule) (gi : Expr),
        rs[i]? = some r → gs[i]? = some gi →
        (r.rhs.stripLams (rP + r.nfields)).isSome = true ∧
        (r.rhs = gi ∨ ruleAgree ops fe rec r.ctor lps r.rhs gi = .ok ())
  | [], [], _ => ⟨rfl, fun i r gi h => by simp at h⟩
  | [], _ :: _, h => by simp [streamRulesCheck, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, [], h => by simp [streamRulesCheck, throw, throwThe, MonadExceptOf.throw] at h
  | r :: rs, g :: gs, h => by
    unfold streamRulesCheck at h
    obtain ⟨u0, hb, h⟩ := exceptBind_ok h
    have hbinds := ruleBinds_inv (by cases u0; exact hb)
    have key : ((r.rhs.stripLams (rP + r.nfields)).isSome = true ∧
        (r.rhs = g ∨ ruleAgree ops fe rec r.ctor lps r.rhs g = .ok ())) ∧
        streamRulesCheck ops fe rec lps rP rs gs = .ok () := by
      refine (fun (k : _ ∧ _) => ⟨⟨hbinds, k.1⟩, k.2⟩) ?_
      by_cases he : (r.rhs == g) = true
      · simp only [he, ↓reduceIte] at h
        exact ⟨Or.inl (beq_iff_eq.mp he), by simpa [pure, Except.pure, bind, Except.bind] using h⟩
      · simp only [he, ↓reduceIte, Bool.false_eq_true] at h
        obtain ⟨u, hu, h⟩ := exceptBind_ok h
        exact ⟨Or.inr (by cases u; exact hu), h⟩
    obtain ⟨hhead, h⟩ := key
    obtain ⟨hl, hall⟩ := streamRulesCheck_inv h
    refine ⟨by simp [hl], fun i r' gi hr hg => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hg
      subst hr hg
      exact hhead
    | succ i => exact hall i r' gi (by simpa using hr) (by simpa using hg)

theorem streamRecCompare_inv {rc : RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (h : streamRecCompare ops fe rc g = .ok ()) :
    (rc.cvR.type = g.1.type ∨
      recTyCheck ops fe g.1.name g.1.levelParams (rc.mI + 1) rc.cvR.type g.1.type = .ok ()) ∧
    streamRulesCheck ops fe g.1.name g.1.levelParams rc.rP rc.rules g.2.2 = .ok () := by
  unfold streamRecCompare at h
  by_cases he : (rc.cvR.type == g.1.type) = true
  · simp only [he, ↓reduceIte] at h
    exact ⟨Or.inl (beq_iff_eq.mp he), by simpa [pure, Except.pure, bind, Except.bind] using h⟩
  · simp only [he, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    exact ⟨Or.inr (by cases u; exact hu), h⟩

theorem streamRecCheck_inv {rc : RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (h : streamRecCheck ops fe rc g = .ok ()) :
    streamRulesShape (m := CheckM) rc.cvR.name rc.rules g.2.1.ctors = .ok () ∧
    streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true ∧
    streamRecCompare ops fe rc g = .ok () := by
  unfold streamRecCheck at h
  obtain ⟨u, hu, h⟩ := exceptBind_ok h
  cases u
  by_cases hn : streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true
  · simp only [hn, ↓reduceIte] at h
    exact ⟨hu, hn, by simpa [pure, Except.pure, bind, Except.bind] using h⟩
  · simp [hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- The generated recursors the stream's are compared with, position by position. -/
theorem ruleOut_getElem? (p : BlockShape) (out : List (ConstantVal × TargetMajor × List Expr))
    (i : Nat) :
    (p.ruleOut out)[i]? = out[i]?.map fun g =>
      if p.noRules then (g.1, { g.2.1 with ctors := [] }, []) else g := by
  unfold BlockShape.ruleOut
  split <;> simp_all

/-- **One recursor against the generated one as compared** (`BlockShape.ruleOut`): its type's
major fires where the generated one's does, and either it carries no rule or it passed the
comparison with the generated recursor itself. -/
theorem streamRecCheck_of_ruleOut {p : BlockShape} {rc : RecShape}
    {g : ConstantVal × TargetMajor × List Expr}
    (h : streamRecCheck ops fe rc
      (if p.noRules then (g.1, { g.2.1 with ctors := [] }, []) else g) = .ok ()) :
    streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true ∧
      (rc.rules = [] ∨ streamRecCheck ops fe rc g = .ok ()) := by
  by_cases hn : p.noRules = true
  · rw [ite_eq_left hn] at h
    obtain ⟨hsh, hnest, -⟩ := streamRecCheck_inv h
    refine ⟨by simpa [generatedFire, auxRuleFire] using hnest, Or.inl ?_⟩
    cases hr : rc.rules with
    | nil => rfl
    | cons _ _ =>
      rw [hr] at hsh
      simp [streamRulesShape, throw, throwThe, MonadExceptOf.throw] at hsh
  · rw [ite_eq_right hn] at h
    exact ⟨(streamRecCheck_inv h).2.1, Or.inr h⟩

theorem streamRecsCheck_inv :
    ∀ {recs : List RecShape} {out : List (ConstantVal × TargetMajor × List Expr)},
      streamRecsCheck ops fe recs out = .ok () →
      recs.length = out.length ∧ ∀ (j : Nat) (rc : RecShape)
        (g : ConstantVal × TargetMajor × List Expr), recs[j]? = some rc → out[j]? = some g →
        streamRecCheck ops fe rc g = .ok ()
  | [], [], _ => ⟨rfl, fun j rc g h => by simp at h⟩
  | [], _ :: _, h => by simp [streamRecsCheck, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, [], h => by simp [streamRecsCheck, throw, throwThe, MonadExceptOf.throw] at h
  | rc :: rcs, g :: gs, h => by
    unfold streamRecsCheck at h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    cases u
    obtain ⟨hl, hall⟩ := streamRecsCheck_inv h
    refine ⟨by simp [hl], fun j rc' g' hr hg => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hg
      subst hr hg
      exact hu
    | succ j => exact hall j rc' g' (by simpa using hr) (by simpa using hg)

theorem recDomsAt_inv {env : Env} {rec : Name} {sfvs gfvs : List Expr} :
    ∀ {k j : Nat}, recDomsAt ops env rec sfvs gfvs j k = .ok () →
      ∀ i, j ≤ i → i < j + k → ∃ a b, sfvs[i]? = some a ∧ gfvs[i]? = some b ∧
        ops.isDefEq env i a.fvarTypeD b.fvarTypeD = .ok true
  | 0, _, _, i, h1, h2 => absurd h2 (by omega)
  | k + 1, j, h, i, h1, h2 => by
    unfold recDomsAt at h
    obtain ⟨a, ha, h⟩ := exceptBind_ok h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    obtain ⟨c, hc, h⟩ := exceptBind_ok h
    cases c
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [↓reduceIte] at h
      have h' : recDomsAt ops env rec sfvs gfvs (j + 1) k = .ok () := by
        simpa [pure, Except.pure, bind, Except.bind] using h
      by_cases hij : i = j
      · subst hij
        exact ⟨a, b, unwrapOr_ok ha, unwrapOr_ok hb, hc⟩
      · exact recDomsAt_inv h' i (by omega) (by omega)

theorem recTyCheck_inv {rec : Name} {lps : List Name} {n : Nat} {s g : Expr}
    (h : recTyCheck ops fe rec lps n s g = .ok ()) :
    s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    s.allLevelParamsDefined lps = true ∧ s.constsResolveF fe = true ∧
    (∃ st u, ops.inferType fe.env 0 s = .ok st ∧ ops.ensureSort fe.env 0 st = .ok u) ∧
    ∃ sfvs srest gfvs grest, openPisAtFvars n s 0 = some (sfvs, srest) ∧
      openPisAtFvars n g 0 = some (gfvs, grest) ∧
      recDomsAt ops fe.env rec sfvs gfvs 0 n = .ok () ∧
      ops.isDefEq fe.env n srest grest = .ok true := by
  unfold recTyCheck at h
  by_cases h1 : (s.looseBVarsBounded 0 && !s.hasFvar && !g.hasFvar) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : s.allLevelParamsDefined lps = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : s.constsResolveF fe = true
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨st, hst, h⟩ := exceptBind_ok h
        obtain ⟨u, hu, h⟩ := exceptBind_ok h
        cases hos : openPisAtFvars n s 0 with
        | none => simp [hos, recTyOpened, throw, throwThe, MonadExceptOf.throw] at h
        | some qs =>
          obtain ⟨sfvs, srest⟩ := qs
          cases hog : openPisAtFvars n g 0 with
          | none => simp [hos, hog, recTyOpened, throw, throwThe, MonadExceptOf.throw] at h
          | some qg =>
            obtain ⟨gfvs, grest⟩ := qg
            rw [hos, hog] at h
            simp only [recTyOpened] at h
            obtain ⟨v, hv, h⟩ := exceptBind_ok h
            cases v
            obtain ⟨b, hb, h⟩ := exceptBind_ok h
            cases b
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
              exact ⟨h1.1.1, h1.1.2, h1.2, h2, h3, ⟨st, u, hst, hu⟩, sfvs, srest, gfvs, grest,
                rfl, rfl, hv, hb⟩
      · simp [h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem ruleAgree_inv {rec ctor : Name} {lps : List Name} {s g : Expr}
    (h : ruleAgree ops fe rec ctor lps s g = .ok ()) :
    s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    s.allLevelParamsDefined lps = true ∧ s.constsResolveF fe = true ∧
    ∃ ts tg, ops.inferType fe.env 0 s = .ok ts ∧ ops.inferType fe.env 0 g = .ok tg ∧
      ops.isDefEq fe.env 0 ts tg = .ok true ∧ ops.isDefEq fe.env 0 s g = .ok true := by
  unfold ruleAgree at h
  by_cases h1 : (s.looseBVarsBounded 0 && !s.hasFvar && !g.hasFvar) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : s.allLevelParamsDefined lps = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : s.constsResolveF fe = true
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨ts, hts, h⟩ := exceptBind_ok h
        obtain ⟨tg, htg, h⟩ := exceptBind_ok h
        obtain ⟨b1, hb1, h⟩ := exceptBind_ok h
        cases b1
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [↓reduceIte] at h
          obtain ⟨b2, hb2, h⟩ := exceptBind_ok h
          cases b2
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
            exact ⟨h1.1.1, h1.1.2, h1.2, h2, h3, ts, tg, hts, htg, hb1, hb2⟩
      · simp [h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

end Inv
/-! ## The stream's recursors against the generated ones, entry by entry -/

/-- One installed rule: at a constructor of the major, with a
right-hand side (`generatedRules`, rule by rule). -/
@[expose] def tgtRuleAt (M : TargetMajor) (rP : Nat)
    (c : ConstantVal × Nat) (rhs : Expr) : RecRule :=
  match M.member with
  | none =>
    { ctor := c.1.name, nfields := c.2, fire := auxRuleFire M rP, rhs := rhs }
  | some _ =>
    { ctor := c.1.name, nfields := c.2, fire := .plain, rhs := rhs }

theorem sumRules_eq_map :
    ∀ (cs : List (ConstantVal × Nat)) (rhss : List Expr),
      sumRules cs rhss = (cs.zip rhss).map (fun p => { ctor := p.1.1.name, nfields := p.1.2, fire := .plain, rhs := p.2 })
  | [], _ => by simp [sumRules]
  | _ :: _, [] => by simp [sumRules]
  | c :: cs, r :: rs => by
    simp only [sumRules, List.zip_cons_cons, List.map_cons]
    rw [sumRules_eq_map cs rs]

theorem generatedRules_eq_map (rP : Nat)
    (M : TargetMajor) (rhss : List Expr) :
    generatedRules rP M rhss = (M.ctors.zip rhss).map (fun p => tgtRuleAt M rP p.1 p.2) := by
  unfold generatedRules tgtRuleAt
  rw [sumRules_eq_map]
  cases M.member <;> simp [List.map_map, Function.comp_def]

/-- A rule of the stream's recursor is the generated rule at its
position with the stored right-hand side. -/
theorem streamRule_corr {rP : Nat}
    {M : TargetMajor} {rhssS rhssG : List Expr} (hlen : rhssS.length = rhssG.length) {r : RecRule}
    (hr : r ∈ generatedRules rP M rhssS) :
    ∃ (i : Nat) (rG : RecRule), rG ∈ generatedRules rP M rhssG ∧ rhssS[i]? = some r.rhs ∧
      rhssG[i]? = some rG.rhs ∧ r = { rG with rhs := r.rhs } := by
  rw [generatedRules_eq_map] at hr ⊢
  obtain ⟨⟨c, e⟩, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  obtain ⟨hc, he⟩ := List.getElem?_zip_eq_some.mp hi
  have hil : i < rhssG.length := by
    have := (List.getElem?_eq_some_iff.mp he).1; omega
  refine ⟨i, tgtRuleAt M rP c rhssG[i], List.mem_map.mpr ⟨(c, rhssG[i]),
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hc, List.getElem?_eq_getElem hil⟩), rfl⟩,
    ?_, ?_, ?_⟩ <;> unfold tgtRuleAt <;> cases M.member <;> simp [he, List.getElem?_eq_getElem hil] <;> rfl

end ConLeche
