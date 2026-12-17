module

public import ConLeche.Model.Inductives.RootRead
import ConLeche.Model.Inductives.RuleParams
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.IndFrame
import ConLeche.Verify.SubstFvars
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.ReplaceApps

public section

/-!
# The seeds of the nested classes

A class of the generated recursors whose inductive is not a block member eliminates out of a
nested occurrence: an inductive of the prefix applied to parameters that mention the block's
members.  The positivity walk starts a frame at each such occurrence, keyed by `seedKey`: the
container, its levels, and its parameter arguments with every member application replaced by
its hole.  `seedData` gives each such class its frame in the walk's derivation, with the
constructor normal forms of the frame's subtree recorded, and `seedRead` reads the key's
arguments back to the class's own.  The induction (`VisitData.all`, `Visit.lean`) starts the
walk of such a class at this frame.
-/

namespace ConLeche.Model.IndSig

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig env block raw env₂)

/-- The walk's key for the nested occurrence of class `c` (`nestSeedOf`): the container and its
levels, and its parameter arguments with every member application replaced by its hole. -/
@[expose] def seedKey (c : Fin I.gen.Ms.length) : NestKey :=
  let C := I.row c
  (nestSeedOf I.gen.ctx I.gen.holes C.ind C.lvls C.ds C.nPc).1

/-- **The walk covers the seeds**: the constructor normal forms the positivity check records are
among the generator's, and every class whose inductive is not a member has a frame of the walk
at its seed key, whose group contains the class's inductive and whose subtree has its
constructor normal forms recorded (`TreeRec`). -/
theorem seedData :
    (∀ e ∈ I.pos.ctorNfs.toList, e ∈ I.gen.st.ctorNfs.toList) ∧
    ∀ c : Fin I.gen.Ms.length, (I.row c).member = none →
      ∃ grp ts, PosD (pureOps .verified) I.E I.gen.ctx
          (.frame [] (I.seedKey c).lvls (I.seedKey c).ds grp) ts ∧
        (I.row c).ind ∈ grp.map (·.1) ∧
        TreeRec (pureOps .verified) I.E I.gen.ctx I.gen.st.ctorNfs.toList
          [.node [] [] (I.seedKey c) grp ts] := by
  have hfind (n : Name) : I.gen.ctx.find? n = I.E.find? n := by rw [I.rootCtx.1]; rfl
  have ⟨len, lookup⟩ := classMajors_run I.gen.hMs₀
  have valid : ∀ seed ∈ classSeeds I.gen.ctx I.gen.holes I.gen.Ms₀, SeedOk I.gen.ctx seed := by
    intro seed hseed
    obtain ⟨C, hm, no, rfl⟩ := Cached.mem_classSeeds hseed
    have ⟨i, hi⟩ := List.getElem?_of_mem hm
    have lt : i < I.gen.keys.length := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hi).1 len
    have ⟨C', he, ⟨run⟩⟩ := lookup _ _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (he.symm.trans hi)
    cases run.major with
    | member => exact nomatch no
    | outside n us np ni cs s _ notMem nq ct dl _ _ _ _ _ =>
      have notM : n ∉ I.p.memberNames := fun h => by simpa using List.findIdx?_eq_none_iff.mp notMem _ h
      have container : nestContainer I.gen.ctx n = some (np, cs) := by
        rw [nestContainer_find_congr (ctx' := ⟨[], [], 0, [], [], .zero, (mkFEnv I.E).find?, [], false⟩)
          (fun n => (hfind n).trans (mkFEnv_find? _ _).symm)]
        exact ct
      refine ⟨?_, nq, ⟨_, container⟩, ?_⟩
      · change I.gen.ctx.names.contains n = false
        rw [I.rootCtx.1]
        simpa [BlockShape.nestCtx] using notM
      rwa [nestSeedOf, List.length_map]
  have ⟨_, seeds, _, added⟩ := nestSeeds_deriv _ _ _ I.gen.hst valid I.walkData.2.2
  refine ⟨fun e he => added.symm ▸ List.mem_append_left _ he, fun c outside => ?_⟩
  have ⟨C, hc, eq, _⟩ := (genRun_Ms I.gen).2 c (I.row c) (List.getElem?_eq_getElem c.isLt)
  have ho : C.member = none := by rwa [show I.row c = _ from eq] at outside
  have hit : nestSeedOf I.gen.ctx I.gen.holes C.ind C.lvls C.ds C.nPc ∈
      classSeeds I.gen.ctx I.gen.holes I.gen.Ms₀ :=
    List.mem_filterMap.mpr ⟨C, List.mem_of_getElem? hc, by simp [ho]⟩
  unfold seedKey
  rw [show I.row c = _ from eq]
  exact seeds _ hit

/-- Two applications of the same constant to the canonical variables `0 ..< n` differ only in
annotations. -/
theorem samePh {n : Nat} {p : Name × List Level} {a b : Expr}
    (ha : a.phApp? 0 n = some p) (hb : b.phApp? 0 n = some p) : Expr.ErasedEq a b := by
  induction n generalizing a b with
  | zero => rw [Expr.phApp?_zero ha, Expr.phApp?_zero hb]; exact Expr.ErasedEq.rfl _
  | succ n ih =>
    obtain ⟨f, A, rfl, hf⟩ := Expr.phApp?_succ ha
    obtain ⟨g, B, rfl, hg⟩ := Expr.phApp?_succ hb
    exact ⟨ih hf hg, rfl⟩

/-- A constant applied to the root parameters is an application to the canonical variables. -/
theorem rootPh (n : Name) (us : List Level) :
    (Expr.mkAppN (.const n us) I.gen.ctx.params).phApp? 0 I.gen.ctx.nP = some (n, us) := by
  have ⟨r, op⟩ := I.rootOpening
  have len : I.gen.ctx.params.length = I.gen.ctx.nP :=
    I.rootParamLen.trans (by rw [I.rootCtx.1]; rfl)
  have h : ∀ k, k ≤ I.gen.ctx.params.length →
      (Expr.mkAppN (.const n us) (I.gen.ctx.params.take k)).phApp? 0 k = some (n, us) := by
    intro k lt
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk : k < I.gen.ctx.params.length := lt
      have ⟨B, eq⟩ := openPisAtFvars_index _ _ _ op k _ (List.getElem?_eq_getElem hk)
      rw [List.take_succ_eq_append_getElem hk, eq, Expr.mkAppN_append_one]
      simp only [Expr.phApp?, ↓reduceIte]
      exact ih (Nat.le_of_lt hk)
  have hn := h _ (Nat.le_refl _)
  rwa [List.take_length, len] at hn

/-- Abstracting the member applications of a term over the parameters to holes and reading the
holes back gives the term again, up to annotations. -/
theorem readSeedTerm (e : Expr) (sc : Expr.fvarsBelow I.gen.ctx.nP e) :
    Expr.ErasedEq (Expr.replaceFVars (nestHoleImg I.gen.ctx [])
      (Expr.replaceFVars (nestKeyMap I.gen.ctx.params I.gen.holes) (e.replaceApps
        (nestCanonSub I.gen.ctx.names (I.gen.ctx.lps.map .param) I.gen.ctx.nP) 0 I.gen.ctx.nP))) e := by
  let ctx := I.gen.ctx
  let g := nestKeyMap ctx.params I.gen.holes
  let r := nestHoleImg ctx []
  let k := nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP
  have keep (i : Nat) (A : Expr) :
      ∃ B, (Expr.fvar i A).replaceFVars g = .fvar i B := by
    cases h : g i with
    | none => exact ⟨A, by simp [Expr.replaceFVars, h]⟩
    | some v =>
      have ⟨B, eq⟩ := I.rootKey h
      exact ⟨B, by simp [Expr.replaceFVars, h, eq]⟩
  have hit (e x : Expr) (hx : e.appHole? k 0 ctx.nP = some x) :
      Expr.ErasedEq ((x.replaceFVars g).replaceFVars r) e := by
    unfold Expr.appHole? at hx
    cases ph : e.phApp? 0 ctx.nP with
    | none => rw [ph] at hx; exact nomatch hx
    | some p =>
      rw [ph, Option.bind_some] at hx
      have ⟨c, us⟩ := p
      have ho : k c us = some x := hx
      obtain ⟨m, hm, hn, eq, rfl⟩ := nestCanonSub_some ho
      have ⟨B, he⟩ := keep (ctx.nP + m) (.sort .zero)
      rw [he]
      change Expr.ErasedEq ((r (ctx.nP + m)).getD _) e
      have lt : ctx.nP + m < ctx.hiAt 0 := by simp [NestCtx.hiAt]; omega
      unfold r
      rw [nestHoleImg, ite_eq_left ⟨Nat.le_add_right _ _, lt⟩, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, hn, Option.getD_some, Option.getD_some, ← eq]
      exact samePh (I.rootPh c us) ph
  change Expr.ErasedEq (((e.replaceApps k 0 ctx.nP).replaceFVars g).replaceFVars r) e
  induction e with
  | app _ _ f a =>
    rw [Expr.replaceApps_app]
    split
    · exact hit _ _ (by assumption)
    exact ⟨f sc.1, a sc.2⟩
  | const =>
    rw [Expr.replaceApps_const]
    split
    · exact hit _ _ (by assumption)
    exact Expr.ErasedEq.rfl _
  | fvar i A =>
    have ⟨B, he⟩ := keep i A
    rw [Expr.replaceApps, he, Expr.replaceFVars]
    change Expr.ErasedEq ((r i).getD (.fvar i B)) _
    rw [show r i = none from nestHoleImg_root_lt_nP sc]
    rfl
  | _ => simp_all [Expr.replaceApps, Expr.replaceFVars, Expr.ErasedEq, Expr.fvarsBelow]

/-- **The seed key reads back to the class's arguments**: under the root hole images, the seed
key's parameter arguments are those of class `c`, up to free-variable annotations. -/
theorem seedRead (scope : ClassGenScoped I.gen.g) (c : Fin I.gen.Ms.length) :
    ((I.seedKey c).ds.map (·.replaceFVars (nestHoleImg I.gen.ctx []))).map Expr.eraseFVarTys =
      (I.row c).ds.map Expr.eraseFVarTys := by
  simp only [seedKey, nestSeedOf, List.map_map]
  refine List.map_congr_left fun e he => Expr.eraseFVarTys_eq_iff.mpr (I.readSeedTerm e ?_)
  have sc := (scope.ds c e ((I.rowEq c).symm ▸ he)).1.fvarsBelow
  rw [I.rootCtx.1]
  exact sc

end ConLeche.Model.IndSig
