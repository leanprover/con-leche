module

public import ConLeche.Model.Inductives.VisitPair
public import ConLeche.Model.Inductives.InductBack
public import ConLeche.Model.Inductives.InductMatch
public import ConLeche.Model.Inductives.Support
import ConLeche.Model.Inductives.Fields
import ConLeche.Model.Inductives.VisitSeed
import ConLeche.Verify.CheckerF
import ConLeche.SetModel.Access
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower FrameAt

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂}
  {M : Name → List Nat → V} {ls : List Nat} {xs : List V}
  {P : Call V I.gen.Ms.length → Prop} {prog : List NestHole} {σ τ : Nat → V}
  {D : LfpDatum V} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}

theorem appInj {n n' : Name} {us us' : List Level} {ds ds' : List Expr}
    (h : some (Expr.mkAppN (.const n us) ds) = some (Expr.mkAppN (.const n' us') ds')) :
    n = n' ∧ us = us' ∧ ds = ds' := by
  have head := congrArg Expr.getAppFn (Option.some.inj h)
  have args := congrArg Expr.getAppArgs (Option.some.inj h)
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at head
  rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at args
  have ⟨hn, hu⟩ := Expr.const.inj head
  exact ⟨hn, hu, args⟩

structure Stack (I : IndSig env block raw env₂) (M : Name → List Nat → V)
    (ls : List Nat) (xs : List V) (P : Call V I.gen.Ms.length → Prop)
    (prog : List NestHole) (σ τ : Nat → V) : Prop where
  growth : Growth (I.gen.ctx.sort.eval (I.recAssign ls)) I.gen.ctx prog σ τ
  back : I.InductReadback M ls xs prog τ
  scope : ProgScB I.gen.ctx prog
  count : ∀ i us ds c, nestHoleImg I.gen.ctx prog i =
    some (Expr.mkAppN (.const (I.row c).ind us) ds) → ds.length = (I.row c).nPc
  holds : ∀ i us ds z, (I.algebra M ls xs).Valid z →
    SupportAdm I.gen.ctx prog (i, z.indices, z.major) → supportHolds σ (i, z.indices, z.major) →
    nestHoleImg I.gen.ctx prog i = some (Expr.mkAppN (.const (I.row z.cls).ind us) ds) →
    I.Matches us ds z.cls → P z

theorem Stack.trim {anc : List NestHole} (s : Stack I M ls xs P prog σ τ)
    (ha : anc = prog ∨ anc = []) :
    Stack I M ls xs P anc (paramPart (I.gen.ctx.hiAt anc.length) σ)
      (paramPart (I.gen.ctx.hiAt anc.length) τ) := by
  have keep : ∀ i, i < I.gen.ctx.hiAt anc.length →
      nestHoleImg I.gen.ctx anc i = nestHoleImg I.gen.ctx prog i := by
    intro i hi
    rcases ha with rfl | rfl
    · rfl
    exact (List.append_nil prog ▸ nestHoleImg_suffix prog [] hi).symm
  refine ⟨s.growth.trim ha, ⟨fun i hi A => ?_⟩, ?_, ?_, ?_⟩
  · rw [keep _ hi, s.back.slot _ (by rcases ha with rfl | rfl <;> simp [NestCtx.hiAt] at * <;> omega)]
    exact (ite_eq_left hi).symm
  · rcases ha with rfl | rfl
    · exact s.scope
    trivial
  · intro i us ds c hit
    by_cases h : i < I.gen.ctx.hiAt anc.length
    · exact s.count i us ds c ((keep i h).symm.trans hit)
    rw [nestHoleImg_ge (Nat.le_of_not_lt h)] at hit
    exact nomatch hit
  intro i us ds z valid adm held hit
  have lt := adm.bounds.2
  unfold supportHolds paramPart at held
  rw [ite_eq_left lt] at held
  exact s.holds _ _ _ z valid (trimAdm ha adm) held ((keep _ lt).symm.trans hit)

theorem Stack.push {a : EnvModel V I.E} (s : Stack I M ls xs P prog σ τ)
    (ha : a.M = I.heads M) (F : FrameAt a I.gen.ctx prog us ds grp D)
    (args : ∀ e ∈ ds, Frame (I.gen.ctx.hiAt prog.length) e)
    (fit : FitsS (D.params (FrameAt.assign D (I.recAssign ls) us)) (values a.M (I.recAssign ls) ds τ))
    {Y : Nat → V}
    (growth : Growth (I.gen.ctx.sort.eval (I.recAssign ls)) I.gen.ctx (more I.gen.ctx prog us ds grp)
      (extend D a.M (I.recAssign ls) I.gen.ctx prog us ds grp σ Y)
      (extend D a.M (I.recAssign ls) I.gen.ctx prog us ds grp τ
        (D.carrier (FrameAt.assign D (I.recAssign ls) us) (values a.M (I.recAssign ls) ds τ))))
    (width : ∀ c, (I.row c).ind ∈ grp.map (·.1) → ds.length = (I.row c).nPc)
    (new : ∀ z, (I.algebra M ls xs).Valid z → (I.row z.cls).ind ∈ grp.map (·.1) →
      I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))) z.cls →
      z.major ∈ˢ appList (D.holeVal (FrameAt.assign D (I.recAssign ls) us)
        (values a.M (I.recAssign ls) ds σ) Y (D.names.idxOf (I.row z.cls).ind)) z.indices → P z) :
    Stack I M ls xs P (more I.gen.ctx prog us ds grp)
      (extend D a.M (I.recAssign ls) I.gen.ctx prog us ds grp σ Y)
      (extend D a.M (I.recAssign ls) I.gen.ctx prog us ds grp τ
        (D.carrier (FrameAt.assign D (I.recAssign ls) us) (values a.M (I.recAssign ls) ds τ))) := by
  have ws := fun x hx => (args x hx).1.fvarsBelow
  refine ⟨growth, s.back.push s.scope F ws ha fit, s.scope.push
    (fun x hx => ⟨(args x hx).1, (args x hx).2.1⟩) _ ?_, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_reverse, grpNews, List.mem_map] at hh
    obtain ⟨_, _, rfl⟩ := hh
    rfl
  · intro i vs es c hit
    by_cases lo : i < I.gen.ctx.hiAt prog.length
    · rw [more, nestHoleImg_suffix _ _ lo] at hit
      exact s.count _ _ _ _ hit
    have hi : i < I.gen.ctx.hiAt (more I.gen.ctx prog us ds grp).length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [nestHoleImg_ge h] at hit
      exact nomatch hit
    rw [moreDepth] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
    have hj : j < grp.length := by omega
    have ⟨nm, _, ar⟩ := appInj ((groupImage (us := us) ws hj).symm.trans hit)
    rw [← ar, List.length_map]
    exact width _ (List.mem_map.mpr ⟨_, List.getElem_mem hj, nm⟩)
  intro i vs es z valid adm held hit matched
  rcases moreAdm adm with ⟨lo, old⟩ | ⟨j, hj, he, _⟩
  · rw [more, nestHoleImg_suffix _ _ lo] at hit
    exact s.holds i vs es z valid old ((holdsOld (m := a) lo).mp held) hit matched
  change i = _ at he
  subst i
  obtain ⟨nm, rfl, rfl⟩ := appInj ((groupImage (us := us) ws hj).symm.trans hit)
  apply new z valid (List.mem_map.mpr ⟨_, List.getElem_mem hj, nm⟩) matched
  rw [← nm]
  exact (holdsNew (m := a) hj rfl).mp held

theorem whichClass (I : IndSig env block raw env₂) (c : Fin I.gen.Ms.length) :
    ((I.row c).member = some (I.p.memberNames.idxOf (I.row c).ind) ∧ (I.row c).nPc = I.p.nP ∧
      (I.row c).ind ∈ I.p.memberNames) ∨
    ((I.row c).ind ∉ I.p.memberNames ∧ nestContainer I.gen.ctx (I.row c).ind =
      some ((I.row c).nPc, (I.row c).ctors)) := by
  have ⟨_, _, _, eq, ⟨run⟩⟩ := I.rowRun c
  rw [eq]
  cases run.major with
  | member n i ms _ h =>
    have ⟨hi, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have nm := beq_iff_eq.mp hn
    exact .inl ⟨congrArg some (nm ▸ (I.nodup.idxOf_getElem i hi).symm), rfl,
      nm ▸ List.getElem_mem hi⟩
  | outside n us np ni L _ _ no _ ct =>
    refine .inr ⟨fun h => ?_, ?_⟩
    · simpa using List.findIdx?_eq_none_iff.mp no n h
    change nestContainer I.gen.ctx n = some (np, L)
    unfold targetCtorsOf at ct
    rw [nestContainer_ctx (env := I.E) (fun _ => mkFEnv_find? _ _)] at ct
    rw [nestContainer_ctx (env := I.E) (fun _ => by rw [I.rootCtx.1]; rfl)]
    exact ct

theorem outerCount (I : IndSig env block raw env₂) (n : Name) (np : Nat) (L : List (ConstantVal × Nat))
    (c : Fin I.gen.Ms.length) (eq : (I.row c).ind = n) (no : I.gen.ctx.names.contains n = false)
    (ct : nestContainer I.gen.ctx n = some (np, L)) : np = (I.row c).nPc := by
  subst n
  rcases I.whichClass c with ⟨_, _, h⟩ | ⟨_, h⟩
  · rw [I.rootCtx.1] at no
    exact absurd h (by simpa [BlockShape.nestCtx] using no)
  exact (Prod.mk.inj (Option.some.inj (ct.symm.trans h))).1

theorem rootImage (I : IndSig env block raw env₂) {i : Nat} {c : Fin I.gen.Ms.length}
    (hit : nestHoleImg I.gen.ctx [] i = some (Expr.mkAppN (.const (I.row c).ind us) ds)) :
    ds.length = (I.row c).nPc ∧ (I.row c).member = some (i - I.p.nP) := by
  rw [nestHoleImg] at hit
  split at hit
  · rename_i hi
    rw [I.rootHi] at hi
    have ⟨nm, _, ar⟩ := appInj hit
    rw [I.rootN] at hi nm
    have lt : i - I.p.nP < I.p.memberNames.length := by
      rw [BlockShape.memberNames, List.length_map]
      unfold BlockShape.k at hi
      omega
    change I.gen.ctx.names.getD _ _ = _ at nm
    rw [I.rootCtx.1] at nm
    change I.p.memberNames.getD _ _ = _ at nm
    rw [atD lt] at nm
    rcases I.whichClass c with ⟨h, w, _⟩ | ⟨h, _⟩
    · rw [← nm, I.nodup.idxOf_getElem _ lt] at h
      exact ⟨ar.symm ▸ I.rootParamLen.trans w.symm, h⟩
    exact absurd (nm ▸ List.getElem_mem lt) h
  exact nomatch hit

structure VisitData (I : IndSig env block raw env₂) (m : EnvModel V env) (a : EnvModel V I.E)
    (b : EnvModel V I.headEnv) (ls : List Nat) (xs : List V) (P : Call V I.gen.Ms.length → Prop) : Prop where
  stored : I.Stored
  off : OffBase env m.M
  ha : a.M = I.heads m.M
  hb : b.M = I.heads m.M
  cover : LfpCover a I.gen.ctx.names
  scope : ClassGenScoped I.gen.g
  agree : AgreeOn env m.M (I.heads m.M)
  record : LfpOk env₂ (I.heads m.M) (I.datum m.M)
  fit : FitsS (I.recPrefix m.M ls) xs
  step : ∀ z j fs, I.Branch m.M ls xs z j fs →
    (∀ r ∈ (I.algebra m.M ls xs).fields z.cls j fs, ∀ ys, FitsS r.args ys → P (r.call ys)) → P z

namespace VisitData
variable {m : EnvModel V env} {a : EnvModel V I.E} {b : EnvModel V I.headEnv}
  (T : VisitData I m a b ls xs P)
include T

theorem params : FitsS ((I.datum m.M).params (I.recAssign ls)) (xs.take I.p.nP) :=
  (T.stored.seedPlaced m T.off a T.ha T.scope T.fit).1

theorem inputs : ∀ ψ, Rules.RulesInputs a ψ :=
  T.stored.headInputs m T.off (T.stored.formersExt m.wf) a T.ha

theorem heads : Rules.RulesInputs b (I.recAssign ls) :=
  T.stored.headInputs m T.off (T.stored.prefixExt m.wf I.headLayout (I.headSub.map _)) b T.hb _

theorem rootStack {Y : Nat → V}
    (space : InTupleSpace ((I.datum m.M).w (I.recAssign ls)) (I.datum m.M).N
      ((I.datum m.M).idx (I.recAssign ls) (xs.take I.p.nP)) Y)
    (le : TupleLe (I.datum m.M).N ((I.datum m.M).idx (I.recAssign ls) (xs.take I.p.nP)) Y
      ((I.datum m.M).carrier (I.recAssign ls) (xs.take I.p.nP)))
    (ih : InductTuple P (GroupClass I m.M ls xs (I.datum m.M) (I.recAssign ls) (xs.take I.p.nP)
      (I.Matches (I.p.lps.map Level.param) I.gen.ctx.params))
      (I.datum m.M) (I.recAssign ls) (xs.take I.p.nP) Y) :
    let D := I.datum m.M
    let ψ := I.recAssign ls
    let ps := xs.take I.p.nP
    Stack I m.M ls xs P [] (I.rootVal (M := m.M) ψ ps Y) (I.rootVal (M := m.M) ψ ps (D.carrier ψ ps)) := by
  intro D ψ ps
  have height : D.w ψ = I.gen.ctx.sort.eval ψ := by
    rw [I.rootCtx.1]; exact I.height_eq ⟨0, I.gen.hk⟩ ψ
  have full : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) (D.carrier ψ ps) := lfpTuple_mem _ _ _ _
  refine ⟨⟨height ▸ atEnds (I.rootRel m.M ψ ps) (.intro space full), ?_⟩,
    rootReadback T.stored T.params, trivial, fun _ _ _ _ h => (I.rootImage h).1, ?_⟩
  · intro o ad held
    have ⟨⟨hc, len⟩, eq⟩ := I.rootAdm (M := m.M) (ψ := ψ) (ps := ps) (X := Y) ad
    apply (I.rootAdm ad).2.mpr
    have mem := eq.mp held
    unfold HoldsS at mem ⊢
    rw [LfpDatum.holes_getD hc] at mem ⊢
    exact transferHole hc rfl space full len mem (fun fit => le _ hc _ (ptAt_mkTower_mem fit) _)
  intro i us ds z valid ad held hit _
  cases valid with
  | @intro c args x hi _ =>
    have hc := (I.rootImage hit).2
    have g := T.stored.rootClassMatch T.scope T.record T.params hc
    have ⟨q, eq⟩ := I.rootAdm (M := m.M) (ψ := ψ) (ps := ps) (X := Y) ad
    have mem := eq.mp held
    unfold HoldsS at mem
    rw [LfpDatum.holes_getD q.1] at mem
    have idx : FitsS (D.ids (i - I.p.nP) ψ ps) args := by
      generalize i - I.p.nP = k at g ⊢
      cases g with
      | intro A d φ vals _ =>
        have sort := T.stored.classSort m T.off a T.ha b T.hb T.agree c A.toClassModel ψ
        have h := (T.stored.validRead T.scope b T.hb T.heads T.fit A.toClassModel sort.count hi)
        have ⟨_, _, hs⟩ := h
        change FitsS (A.D.ids A.t A.φ (I.arguments m.M ls xs c)) args at hs
        change I.arguments m.M ls xs c = ps at vals
        rw [φ, vals] at hs
        change A.D = D at d
        rw [← d]
        exact hs
    change x ∈ˢ appList (D.holeVal ψ ps Y (i - I.p.nP)) args at mem
    rw [LfpDatum.holeVal_app idx] at mem
    exact ih.holds q.1 g idx mem

end VisitData
end ConLeche.Model.IndSig
