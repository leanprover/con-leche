module

public import ConLeche.Model.Inductives.InductMatch
import ConLeche.Verify.IndFrame
import ConLeche.Model.Env.CanonCrest
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Inductives.SupportKey
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.Sound

public section

/-!
# A matched class's arguments are the frame's parameters

The class match is a check on syntax: equivalent levels, and parameters syntactically equal or
defeq with the members abstracted to their holes.  `Stored.matchArguments` turns it into equal
values: a class that matches the instantiation `(us, ds)` has the values of `ds` as its
arguments.  `Stored.groupClassMatch` applies this at a nested frame: a matched class whose
inductive is in the frame's group is a `GroupClass` of the frame's datum at the frame's
parameter values.  The induction step at a frame (`VisitData.matchAt`, `Visit.lean`) calls
it.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {I : IndSig lim env block raw env₂} {ls : List Nat} {xs : List V} {c : Fin I.gen.Ms.length}

/-- **Matched parameters have equal values**: when class `c` matches `(us, ds)`, and both the
class's arguments and the values of `ds` fit a telescope of types, they are equal. -/
theorem Stored.matchArguments (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M) (ag : AgreeOn env m.M (I.heads m.M))
    (hp : FitsS ((I.datum m.M).params (I.recAssign ls)) (xs.take I.p.nP))
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (inputs : Rules.RulesInputs b (I.recAssign ls))
    {n : Nat} {T : TeleS V n} (typed : TeleTy T) {us : List Level} {ds : List Expr}
    (fitA : FitsS T (I.arguments m.M ls xs c)) (fitB : FitsS T (ds.map (I.localEval m.M ls xs [])))
    (hit : I.Matches us ds c) :
    I.arguments m.M ls xs c = ds.map (I.localEval m.M ls xs []) := by
  let φ := I.recAssign ls
  let N := I.heads m.M
  let σ := setFs σ₀ 0 xs
  let us₀ := I.p.lps.map φ
  let D := I.datum m.M
  let ps := xs.take I.p.nP
  let X := D.carrier φ ps
  let τ := setFs σ I.p.nP (I.p.memberNames.map fun n => N n us₀)
  let hs := targetHoles (I.p.formers.map (·.type)) I.p.nP
  have root := rootReadback S hp
  have ⟨r, op⟩ := I.rootOpening
  have hn : I.gen.ctx.nP = I.p.nP := by rw [I.rootCtx.1]; rfl
  have below (i : Nat) (hi : i < I.p.nP) : I.rootVal (M := m.M) φ ps X i = τ i := by
    rw [show τ i = σ i from setFs_lt _ hi]
    have h := root.slot i (show i < I.gen.ctx.hiAt 0 by rw [I.rootHi]; omega) (.sort .zero)
    rwa [nestHoleImg_root_lt_nP (hn.symm ▸ hi), Option.getD_none, eval_fvar, eq_comm] at h
  have lenF : (I.p.formers.map (·.type)).length = I.p.k := by simp [BlockShape.formers, BlockShape.k]
  have lenH : hs.length = I.p.k := by simp [hs, targetHoles, lenF]
  have hole (i : Nat) (hi : i < I.p.k) :
      hs.getD i default = Expr.fvar (I.p.nP + i) I.p.members[i].cvT.type := by
    have hlt : i < hs.length := lenH.symm ▸ hi
    rw [getD_eq_getElem_of_lt hlt]
    simp [hs, targetHoles, BlockShape.formers, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have holeValue (i : Nat) (hi : i < I.p.k) :
      τ (I.p.nP + i) = N I.p.members[i].cvT.name us₀ := by
    change setFs σ I.p.nP _ (I.p.nP + i) = _
    rw [setFs_at _ (by simp [BlockShape.memberNames]; exact hi)]
    simp [BlockShape.memberNames, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have aga : AgreeOn env m.M a.M := by rw [ha]; exact ag
  have vars : ∀ e ∈ I.gen.ctx.params ++ hs, Expr.WScoped (I.p.nP + I.p.k) e ∧
      Expr.LeavesBounded e ∧ FvarsOk N φ τ e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · have ⟨sc, bd⟩ := I.rootBinder (List.mem_append_left _ he)
      rw [I.rootHi] at sc
      have placed := I.rootPlaced m off a aga hp (lfpTuple_mem _ _ _ (D.Φ φ ps)) e
        (List.mem_append_left _ he)
      rw [ha] at placed
      exact ⟨sc.1, bd, Rules.FvarsOk.congr_below (fun k hk => (below k hk).symm) (I.rootParams e he).1 placed⟩
    have ⟨t, ht⟩ := List.getElem?_of_mem he
    have hi : t < I.p.k := lenH ▸ (List.getElem?_eq_some_iff.mp ht).1
    let i : Fin I.p.members.length := ⟨t, hi⟩
    have eq := hole t hi
    rw [List.getD_eq_getElem?_getD, ht, Option.getD_some] at eq
    rw [eq]
    have ⟨cl, lv, cr, bd⟩ := checkConstantVal_typeWF (I.checkedMember i)
    have wd := (I.rootFormer m off a aga i τ hp).1
    rw [ha] at wd
    change I.p.members[i.val].cvT.type.hasFvar = false at cl
    have leaf l (h : l ∈ (Expr.fvar (I.p.nP + t) I.p.members[i.val].cvT.type).fvarLeaves) :
        l = (I.p.nP + t, I.p.members[i.val].cvT.type) := by
      have empty := Expr.fvarLeaves_eq_nil_of_not_hasFvar cl
      rw [Expr.fvarLeaves, empty, List.mem_singleton] at h
      exact h
    refine ⟨(ScB.fvar (Nat.add_lt_add_left hi _) (ScB.of_closed cl bd _)).1,
      fun l h => (leaf l h).symm ▸ bd, fun l h => ?_⟩
    rw [leaf l h]
    refine ⟨?_, wd⟩
    have read := readFormer m off ag i us₀
    have declared := (I.declaration m off i (I.assign us₀)).2
    unfold evalS at read declared
    rw [← eval_congr_M ag ρ₀ (I.declaredWF i).2, declared,
      eval_congr_M ag ρ₀ cr] at read
    have defn : I.p.members[i.val].cvT.type.allLevelParamsDefined I.p.lps = true := by
      rw [← I.declaredLevels i, ← (I.memberAt i).lps]
      exact lv
    change τ (I.p.nP + t) ∈ˢ eval N φ τ ρ₀ I.p.members[i.val].cvT.type
    have ir := eval_fvar_irrel (M := N) (φ := φ) cl τ σ₀ ρ₀
    rw [holeValue t hi, ir, ← eval_congr_φ (assign_map_self φ _) ρ₀ defn]
    change N I.p.members[i.val].cvT.name us₀ ∈ˢ eval N (I.assign us₀) σ₀ ρ₀ I.p.members[i.val].cvT.type
    have mem := I.former_mem (M := m.M) (ls := us₀) hi
    have tele := piTele_congr_tele (I.common m off i us₀)
      (B := fun ps => piTele (I.indices m.M us₀ ps i) fun _ => (univ (I.height us₀) : V))
      (B' := fun ps => piTele (I.indices m.M us₀ ps i) fun _ => (univ (I.height us₀) : V)) (fun _ _ => rfl)
    change I.heads m.M I.p.members[i.val].cvT.name us₀ ∈ˢ _
    exact (S.atMember m.M i us₀).symm ▸ (read.symm ▸ (tele.symm ▸ mem))
  have ⟨_, compare⟩ := targetClassMatch_split hit
  rw [I.rowPfvs c, lenF] at compare
  rw [I.rootParamLen] at compare
  have claims : HarvestClaims lim I.headEnv (I.heads m.M) φ := hb ▸ harvestClaims_of_inputs inputs
  refine targetParamsDefEq_values (τ := τ) compare claims typed fitA fitB
      (fun e bound => ?_) fun e t bound run => ?_
  · exact eval_targetAbs ρ₀
      (fun i hi => by
        have ⟨v, hv⟩ := openPisAtFvars_index _ _ _ op i _
          (List.getElem?_eq_getElem hi)
        rw [Nat.zero_add] at hv
        exact ⟨v, (List.getElem?_eq_getElem hi).trans (congrArg some hv),
          setFs_lt _ (I.rootParamLen ▸ hi)⟩)
      (fun n i h _ ρ => by
        have ⟨hi, name, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
        have ht : i < I.p.k := by
          simpa [BlockShape.memberNames, BlockShape.formers, BlockShape.k] using hi
        have eq := beq_iff_eq.mp name
        change (I.p.members.map (fun ms => ms.cvT.name))[i] = n at eq
        have nm := (List.getElem_map (fun ms : MemberShape => ms.cvT.name)
          (l := I.p.members) (i := i) (h := by simpa [BlockShape.memberNames] using hi)).symm.trans eq
        rw [hole i ht, eval_fvar, holeValue i ht, List.map_map]
        exact congrArg (fun n => N n us₀) nm) (Expr.fvarsBelow_iff.mpr (Expr.fvarB_eq e ▸ bound))
  exact targetAbs_frame (fun x hx => vars x hx) bound run

/-- **A matched class at a nested frame**: if class `c` matches the frame's key read back and its
inductive is in the frame's group, it is a `GroupClass` of the frame's datum `D` at the key's
levels and parameter values, and fitting indices fit `D`'s index telescope there. -/
theorem Stored.groupClassMatch (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M) (cover : LfpCover a I.gen.ctx.names)
    (aInputs : ∀ ψ, Rules.RulesInputs a ψ)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M) (bInputs : Rules.RulesInputs b (I.recAssign ls))
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M (I.heads m.M))
    (fit : FitsS (I.recPrefix m.M ls) xs)
    {prog : List NestHole} {τ : Nat → V} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    {D : LfpDatum V} (F : FrameAt lim a I.gen.ctx prog us ds grp D)
    (back : I.InductReadback m.M ls xs prog τ) (sc : ProgScB I.gen.ctx prog)
    (rootFit : FitsS ((I.datum m.M).params (I.recAssign ls)) (xs.take I.p.nP))
    (frame : ∀ e ∈ ds, Frame (I.gen.ctx.hiAt prog.length) e) (placed : ∀ e ∈ ds, FvarsOk a.M (I.recAssign ls) τ e)
    (hit : I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))) c)
    (hn : (I.row c).ind ∈ grp.map (·.1)) {args : List V}
    (hi : FitsS ((I.algebra m.M ls xs).indices c) args) :
    let q := FrameAt.assign D (I.recAssign ls) us
    let ps := FrameAt.values a.M (I.recAssign ls) ds τ
    let j := D.names.idxOf (I.row c).ind
    GroupClass lim I m.M ls xs D q ps (I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog)))) c j ∧
      FitsS (D.ids j q ps) args := by
  let φ := I.recAssign ls
  let q := FrameAt.assign D φ us
  let ps := FrameAt.values a.M φ ds τ
  let C := I.row c
  let N := I.heads m.M
  let es := ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))
  have ⟨A, dEq, tEq, idx⟩ := S.frameSelected m off a ha cover b hb bInputs scope ag fit F hn hi
  obtain ⟨p, hp, name⟩ := List.mem_map.mp hn
  have ⟨_, inst⟩ := F.inst p hp
  have ⟨cv, caps, ty, hf, fam, facts⟩ := nestInstType_inv inst
  change I.gen.ctx.find? p.1 = some (.indInfo cv caps) at hf
  rw [F.lookup, name] at hf
  have found : env₂.find? C.ind = some (.indInfo cv caps) := by
    rcases I.atFormers hf with old | ⟨i, he⟩
    · exact S.keep _ _ old
    have nm := Env.find?_name hf
    rw [he] at nm
    change I.p.members[i.val].declared.name = C.ind at nm
    have ⟨lt, member⟩ := F.member_index hp
    rw [name] at member
    exact (cover.fresh _ F.stored _ lt (by
      rw [name, member, ← nm, ← (I.memberAt i).name, I.rootCtx.1]
      exact List.mem_map_of_mem (List.getElem_mem _))).elim
  let B := ty.instantiateLevelParams cv.levelParams us
  let T := evalTele N φ σ₀ D.nP ρ₀ B
  have ⟨lv, _⟩ := targetClassMatch_split hit
  have qEq : A.φ = q := by
    change Level.substFn φ A.D.lps C.lvls = _
    rw [dEq]
    exact funext (Level.substFn_of_evalEqList _ (Level.isEquivList_sound lv φ))
  have ⟨s, read⟩ := A.toClassModel.readFamily a ha
      (ha ▸ harvestClaims_of_inputs (aInputs (A.assign φ))) hf found fam
  have fl := (FamilyRead.fit read A.params idx).1
  have len : (I.arguments m.M ls xs c).length = A.D.nP := A.params.length_eq
  have typed :=
      (familyDenoted (φ := φ) (fun ψ => harvestClaims_of_inputs (aInputs ψ)) hf facts.lvls fam σ₀).2.2
  have strip : (B.stripPis D.nP).isSome = true := by
    have st := Expr.stripPis_instantiateLevelParams_isSome cv.levelParams us _ facts.strip
    rwa [F.params] at st
  have lvEq : Level.substFn φ cv.levelParams C.lvls = Level.substFn φ cv.levelParams us :=
    funext (Level.substFn_of_evalEqList _ (Level.isEquivList_sound lv φ))
  have pre : FitsS T (I.arguments m.M ls xs c) := by
    have small := Rules.fitsS_evalTele_take _ _ ρ₀ (Nat.le_add_right _ _) fl
    rw [List.take_append_of_le_length (Nat.le_of_eq len.symm), List.take_of_length_le (Nat.le_of_eq len)] at small
    rw [dEq, evalTele_instLevels, lvEq, ← evalTele_instLevels] at small
    exact small
  have arg : FitsS T ps := by
    have ⟨free, bd, wd⟩ := familyDenoted (φ := φ)
        (fun ψ => harvestClaims_of_inputs (aInputs ψ)) hf facts.lvls fam τ
    have ⟨fr, _, ok⟩ := Rules.frame_closed (M := a.M) (φ := φ) (σ := τ)
      (d := I.gen.ctx.hiAt prog.length) free bd
    have lookup : I.gen.ctx.find? p.1 = some (.indInfo cv caps) := by rwa [F.lookup, name]
    have ⟨_, peel⟩ := Rules.certsF_sound a (aInputs φ) (keySpine lookup fam (F.key p hp))
      fr frame τ ok placed wd.1
    have sh : (B.stripPis ds.length).isSome = true := F.params.symm ▸ strip
    have hd := Rules.fitsS_of_peelFit ds (fun e he => (frame e he).2.1) sh peel
    rw [F.params, evalTele_fvar_irrel τ σ₀ _ _ free, ha] at hd
    change FitsS T (ds.map (eval a.M φ τ ρ₀))
    rwa [ha]
  have esEq : es.map (I.localEval m.M ls xs []) = ps := by
    simp only [es, localEval, pushList, ps, FrameAt.values, ha, List.map_map]
    exact List.map_congr_left fun e he => back.read sc (frame e he).1.fvarsBelow
  have wt : WellDenoted N φ σ₀ ρ₀ B := by rw [show N = _ from ha.symm]; exact typed.1
  have parEq := S.matchArguments m off a ha ag rootFit b hb bInputs
    (teleTy_of_WD _ strip wt) pre (esEq.symm ▸ arg) hit
  rw [esEq] at parEq
  refine ⟨tEq ▸ GroupClass.intro A dEq qEq parEq hit, ?_⟩
  change FitsS (A.D.ids A.t A.φ (I.arguments m.M ls xs c)) args at idx
  rwa [tEq, qEq, parEq, dEq] at idx

end ConLeche.Model.IndSig lim
