module

public import ConLeche.Model.Inductives.InductBack
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Level
import ConLeche.Verify.IndFrame
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Env.LfpFormer

public section

/-!
# The datum of a matched class

Which lfp datum a class eliminates out of.  A member's class is a class of the root group,
matched by the root parameters (`Stored.rootClassMatch`).  A class whose inductive is in the
group of a nested frame has that frame's datum as its model (`Stored.frameClass`,
`Stored.frameSelected`), and `Stored.seedFit` fits a seed frame's parameter values to it.  A
class matches its own parameters up to annotations (`matchErased`), so it matches its seed key
(`seedMatches`).  The induction (`VisitRoot.lean`, `Visit.lean`) uses these at the root and at
the seed frames.
-/

namespace ConLeche.Model.IndSig

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {I : IndSig env block raw env₂}

/-- Every class's openers are the root parameters. -/
theorem rowPfvs (I : IndSig env block raw env₂) (c : Fin I.gen.Ms.length) :
    (I.row c).pfvs = I.gen.ctx.params := by
  have ⟨_, _, _, eq, ⟨run⟩⟩ := I.rowRun c
  rw [eq]
  cases run.major <;> rfl

/-- Terms that differ only in annotations have the same variable bounds. -/
theorem erasedRanges {a b : Expr} (eq : Expr.ErasedEq a b) :
    a.fvarRange = b.fvarRange ∧ a.bvarBound = b.bvarBound := by
  induction a generalizing b <;> cases b <;> simp only [Expr.ErasedEq] at eq <;>
    simp only [Expr.fvarRange, Expr.bvarBound] <;> grind

/-- Moving to the openers forgets the annotations of the variables below them. -/
theorem canonErased {pfvs : List Expr} {a b : Expr}
    (eq : Expr.ErasedEq a b) (sc : a.fvarsBelow pfvs.length) :
    targetCanonParams pfvs a = targetCanonParams pfvs b := by
  unfold targetCanonParams
  induction a generalizing b with
  | fvar i A =>
    cases b <;> simp only [Expr.ErasedEq] at eq
    subst eq
    have hi : i < pfvs.length := sc
    simp [Expr.replaceFVars, List.getElem?_eq_getElem hi]
  | _ => cases b <;> simp only [Expr.ErasedEq] at eq <;>
    simp only [Expr.fvarsBelow, Expr.replaceFVars] at sc ⊢ <;> grind

/-- Parameters that differ only in annotations pass the comparison syntactically. -/
theorem paramsErased {E : Env} {d : Nat} {f : Expr → Expr} {pfvs as bs : List Expr}
    (sc : ∀ x ∈ as, x.bvarB = 0 ∧ x.fvarsBelow pfvs.length)
    (eq : as.map Expr.eraseFVarTys = bs.map Expr.eraseFVarTys) :
    targetParamsDefEq (pureOps .verified) E d f pfvs as bs = .ok true := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons => simp at eq
  | cons a as ih =>
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at eq
      have ea := Expr.eraseFVarTys_eq_iff.mp eq.1
      have ⟨bvar, fvar⟩ := sc a List.mem_cons_self
      have ⟨fr, br⟩ := erasedRanges ea
      have lv : a.fvarB ≤ pfvs.length := by rw [Expr.fvarB_eq]; exact Expr.fvarsBelow_iff.mp fvar
      have bl : b.fvarB ≤ pfvs.length := by rw [Expr.fvarB_eq, ← fr, ← Expr.fvarB_eq]; exact lv
      have bb : b.bvarB = 0 := by rw [Expr.bvarB_eq, ← br, ← Expr.bvarB_eq]; exact bvar
      unfold targetParamsDefEq
      rw [ite_eq_left (by simp [bvar, bb, lv, bl]),
        canonErased ea fvar, ite_eq_left (by simp)]
      exact ih (fun x hx => sc x (.tail _ hx)) eq.2

theorem equivListSelf (ls : List Level) : Level.isEquivList ls ls = true := by
  induction ls with
  | nil => rfl
  | cons u us ih =>
    have h : Level.isEquiv u u = true := Level.isEquiv_of_beq (by simp)
    simp [Level.isEquivList, h, ih]

/-- **A class matches its own parameters**, up to free-variable annotations. -/
theorem matchErased (I : IndSig env block raw env₂) (scope : ClassGenScoped I.gen.g)
    (c : Fin I.gen.Ms.length) {ds : List Expr} (eq : (I.row c).ds.map Expr.eraseFVarTys = ds.map Expr.eraseFVarTys) :
    I.Matches (I.row c).lvls ds c := by
  unfold Matches targetClassMatch
  rw [ite_eq_left (by simp [equivListSelf])]
  refine paramsErased (fun x hx => ?_) eq
  have sc := scope.ds c x ((I.rowEq c).symm ▸ hx)
  refine ⟨?_, ?_⟩
  · have h := Expr.looseBVarsBounded_iff.mp sc.2
    rw [Expr.bvarB_eq]
    omega
  rw [I.rowPfvs c, I.rootParamLen]
  exact sc.1.fvarsBelow

/-- A class matches its seed key read back at the root. -/
theorem seedMatches (I : IndSig env block raw env₂) (scope : ClassGenScoped I.gen.g)
    (c : Fin I.gen.Ms.length) :
    I.Matches (I.seedKey c).lvls
      ((I.seedKey c).ds.map (·.replaceFVars (nestHoleImg I.gen.ctx []))) c :=
  I.matchErased scope c (I.seedRead scope c).symm

section Values

open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ls : List Nat} {xs : List V}
  {c : Fin I.gen.Ms.length} {i : Nat}

/-- **A member's class is in the root group**: the class of member `i` is a `GroupClass` of the
block's datum at the root parameters, matched by the root context's parameters, at
component `i`. -/
theorem Stored.rootClassMatch (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (record : LfpOk env₂ (I.heads M) (I.datum M))
    (hp : FitsS ((I.datum M).params (I.recAssign ls)) (xs.take I.p.nP))
    (hc : (I.row c).member = some i) :
    GroupClass I M ls xs (I.datum M) (I.recAssign ls) (xs.take I.p.nP)
      (I.Matches (I.p.lps.map Level.param) I.gen.ctx.params) c i := by
  have ⟨C, _, _, eq, ⟨run⟩⟩ := I.rowRun c
  have mem : C.member = some i := by rwa [eq] at hc
  have ⟨r, op⟩ := I.rootOpening
  have hpL : (xs.take I.p.nP).length = I.p.nP := hp.length_eq
  have vals := eval_fvars_setFsAt (M := I.heads M) (φ := I.recAssign ls) (d := 0) σ₀ ρ₀
    (fun k x h => openPisAtFvars_index _ _ _ op k x h) (as := xs) (by
      rw [I.rootParamLen]
      rw [List.length_take] at hpL
      omega)
  rw [I.rootParamLen] at vals
  cases run.major with
  | outside => exact nomatch mem
  | member n j ms _ idx found _ _ =>
    obtain rfl := Option.some.inj mem
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have ⟨_, name, _⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
    have nm : I.p.members[j].cvT.name = n := by simpa [BlockShape.memberNames] using name
    have dseq : (I.row c).ds = I.gen.ctx.params := by
      rw [eq]
      exact List.take_of_length_le (Nat.le_of_eq I.rootParamLen)
    have ll : (I.row c).lvls = I.p.lps.map Level.param := by rw [eq]
    have eqParams : I.arguments M ls xs c = xs.take I.p.nP := by
      unfold arguments localEval
      rw [dseq, pushList]
      exact vals
    have hk : (I.datum M).member j = (I.row c).ind := by
      rw [I.memberName M ⟨j, hj⟩, nm, eq]
    let C : ClassModel env₂ (I.heads M) (I.row c) :=
      ⟨I.datum M, ⟨j, hj⟩, record, S.own M, hk, by rw [ll]; exact List.length_map _,
        by rw [eq, ← nm]; exact S.container ⟨j, hj⟩,
        by rw [dseq, I.rootParamLen, eq], fun _ => ll, (S.realizeWith M fun n _ => M n).applied⟩
    let A : I.Selected M ls xs c := ⟨C, scope, by
      change FitsS ((I.datum M).params (Level.substFn (I.recAssign ls) I.p.lps (I.row c).lvls))
        (I.arguments M ls xs c)
      rw [ll, Level.substFn_param_self, eqParams]
      exact hp⟩
    refine .intro A rfl ?_ eqParams ?_
    · change Level.substFn (I.recAssign ls) I.p.lps (I.row c).lvls = _
      rw [ll, Level.substFn_param_self]
    rw [← ll]
    exact I.matchErased scope c (by rw [dseq])

/-- **The model of a frame's class**: if class `c`'s inductive is in the group of a frame with
datum `D`, then `D` is a model of the inductive in `env₂`, at the inductive's position
in `D`. -/
theorem Stored.frameClass (S : I.Stored) (wf : EnvWF env) {a : EnvModel V I.E} (ha : a.M = I.heads M)
    (cover : LfpCover a I.gen.ctx.names) {prog : List NestHole}
    {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatum V}
    (F : FrameAt a I.gen.ctx prog us ds grp D) (hn : (I.row c).ind ∈ grp.map (·.1)) :
    ∃ B : ClassModel env₂ (I.heads M) (I.row c), B.D = D ∧ B.t.val = D.names.idxOf (I.row c).ind := by
  obtain ⟨p, hp, hn⟩ := List.mem_map.mp hn
  have ⟨lt, name⟩ := F.member_index hp
  rw [hn] at name lt
  have outside := cover.fresh _ F.stored _ lt
  rw [name, I.rootCtx.1] at outside
  have ⟨C, _, hm, eq, ⟨run⟩⟩ := I.rowRun c
  rw [eq] at outside
  have keep (n : Name) (ci : ConstantInfo) (hf : I.E.find? n = some ci) : env₂.find? n = some ci := by
    rcases I.atFormers hf with old | ⟨i, rfl⟩
    · exact S.keep _ _ old
    rw [← Env.find?_name hf]
    change env₂.find? I.p.members[i.val].declared.name = _
    rw [← (I.memberAt i).name]
    exact S.former i
  have base (i : Nat) (hi : i < D.k) : (env.find? (D.member i)).isSome = true := by
    have ⟨_, _, h⟩ := (a.lfp_ok D F.stored).2.1.1 i hi
    rcases I.atFormers h with original | ⟨j, new⟩
    · rw [original]; rfl
    have nm := Env.find?_name h
    rw [new] at nm
    change I.p.members[j.val].declared.name = D.member i at nm
    have no := cover.fresh _ F.stored i hi
    rw [I.rootCtx.1] at no
    exact (no (nm ▸ (I.memberAt j).name ▸ List.mem_map_of_mem (List.getElem_mem _))).elim
  have extend (i : Nat) (hi : i < D.k) : nestContainer (envCtx env₂) (D.member i) =
      nestContainer (envCtx I.E) (D.member i) := by
    have ⟨_, _, h, _⟩ := F.own.ctors i hi
    rw [h]
    exact S.outside wf (base i hi)
      ((nestContainer_find_congr (ctx := ⟨[], [], 0, [], [], .zero, (mkFEnv I.E).find?, [], false⟩)
        (fun _ => mkFEnv_find? _ _) _).trans h)
  have shapes : C.member = none ∧ C.ds.length = C.nPc ∧
      targetCtorsOf (mkFEnv I.E) C.ind = some (C.nPc, C.ctors) := by
    cases run.major with
    | member n j ms _ idx found =>
      have hi := (List.getElem?_eq_some_iff.mp found).1
      have ⟨_, nm, _⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
      exfalso
      apply outside
      change n ∈ I.p.memberNames
      rw [← beq_iff_eq.mp nm]
      exact List.getElem_mem _
    | outside _ _ _ _ _ _ _ _ _ ct len _ _ _ _ _ => exact ⟨rfl, len, ct⟩
  have pin := targetMajorPins_key (classMajors_pins I.gen.hMs₀ C hm) shapes.1
  have ⟨cv, caps, look, lvls⟩ := keyLength pin
  have okay := a.lfp_ok D F.stored
  have ⟨_, _, found, level, _⟩ := okay.2.2.1 _ lt
  rw [name, eq] at found
  rw [look, Option.some.injEq, ConstantInfo.indInfo.injEq] at found
  rw [← found.1] at level
  have container : nestContainer (envCtx env₂) C.ind = some (C.nPc, C.ctors) := by
    apply S.outside wf _ shapes.2.2
    have h := base _ lt
    rwa [name, eq] at h
  refine ⟨⟨D, ⟨_, lt⟩, okay.transport a.wf (fun n hn => congrFun ha n) (fun n ci h _ => keep n ci h),
    F.own.mono keep extend, name, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rw [eq, ← level]
    exact lvls
  · rwa [eq]
  · rw [eq]
    exact shapes.2.1
  · rw [eq, shapes.1]
    exact fun h => nomatch h
  intro ψ ps hp j hj
  rw [← ha]
  exact a.former_app_eq F.stored hj hp

/-- At fitting indices, the selected datum of such a class is the frame's `D`, and the indices fit
it. -/
theorem Stored.frameSelected (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M) (cover : LfpCover a I.gen.ctx.names)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M) (inputs : Rules.RulesInputs b (I.recAssign ls))
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M (I.heads m.M))
    (fit : FitsS (I.recPrefix m.M ls) xs)
    {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatum V}
    (F : FrameAt a I.gen.ctx prog us ds grp D) (hn : (I.row c).ind ∈ grp.map (·.1))
    {args : List V} (hi : FitsS ((I.algebra m.M ls xs).indices c) args) :
    ∃ A : I.Selected m.M ls xs c, A.D = D ∧ A.t.val = D.names.idxOf (I.row c).ind ∧
      FitsS (A.D.ids A.t A.φ (I.arguments m.M ls xs c)) args := by
  have ⟨B, bd, bt⟩ := S.frameClass m.wf ha cover F hn
  have count := (S.classSort m off a ha b hb ag c B (I.recAssign ls)).count
  have ⟨A, eq, idx⟩ := S.validRead scope b hb inputs fit B count hi
  cases eq
  exact ⟨A, bd, bt, idx⟩

/-- **The seed frame's parameters fit**: at the seed frame of class `c`, with datum `D` and under
a readback at the root, the values of the key's parameter arguments fit `D`'s parameters. -/
theorem Stored.seedFit (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M) (cover : LfpCover a I.gen.ctx.names)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M) (inputs : Rules.RulesInputs b (I.recAssign ls))
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M (I.heads m.M))
    (fit : FitsS (I.recPrefix m.M ls) xs)
    {τ : Nat → V} {grp : List (Name × Expr)} {D : LfpDatum V}
    (F : FrameAt a I.gen.ctx [] (I.seedKey c).lvls (I.seedKey c).ds grp D)
    (back : I.InductReadback m.M ls xs [] τ) (hn : (I.row c).ind ∈ grp.map (·.1))
    (frame : ∀ x ∈ (I.seedKey c).ds, Frame (I.gen.ctx.hiAt 0) x)
    {args : List V} (hi : FitsS ((I.algebra m.M ls xs).indices c) args) :
    FitsS (D.params (FrameAt.assign D (I.recAssign ls) (I.seedKey c).lvls))
      (FrameAt.values a.M (I.recAssign ls) (I.seedKey c).ds τ) := by
  have ⟨A, bd, _, _⟩ := S.frameSelected m off a ha cover b hb inputs scope ag fit F hn hi
  have read : FrameAt.values a.M (I.recAssign ls) (I.seedKey c).ds τ = I.arguments m.M ls xs c := by
    rw [FrameAt.values, ha]
    unfold arguments localEval
    rw [pushList]
    rw [← map_eval_eq_of_eraseFVarTys (I.seedRead scope c), List.map_map]
    exact List.map_congr_left fun x hx => (back.read trivial (frame x hx).1.fvarsBelow).symm
  rw [read]
  have hpa := A.params
  change FitsS (A.D.params (Level.substFn (I.recAssign ls) A.D.lps (I.row c).lvls))
    (I.arguments m.M ls xs c) at hpa
  rw [bd] at hpa
  exact hpa

end Values

end ConLeche.Model.IndSig
