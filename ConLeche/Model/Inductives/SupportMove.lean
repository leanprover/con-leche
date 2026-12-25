module

public import ConLeche.Model.Inductives.SupportKey
public import ConLeche.Model.Inductives.WalkLift
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.InstLevels
import ConLeche.Model.Env.BlockLfpTup
import ConLeche.Model.Inductives.Fields
import ConLeche.Model.Inductives.PrefixCheck
import ConLeche.Model.Inductives.SupportPi
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.SetModel.PiTeleSort
import ConLeche.Model.Env.LfpAcc

public section

/-!
# One frame deeper: the frame's relation

A container frame's constructors are walked under the frames `more` (the frame's new holes
pushed onto `prog`), at valuations `extend` that place a tuple's holes at the new levels.
`Move` relates two such valuations over related ancestor valuations, each with parameter
values that fit `D` and a tuple of its own tuple space; `moveRel` shows that it is a support
relation under `more` (a hole value at full arity never holds the point).  `crestSafe` makes a
group constructor's crest safe there (framed, placed, well denoted and, at a `Type`-valued
block, in the universe), and `values_fit` reads a container instance as the carrier at its
index tuple.  `constructorSupport` (SupportConstructors.lean) walks the constructors along
`Move`; `supportNested` uses `values_fit`.
-/

namespace ConLeche.Model.FrameAt

variable {lim : Nat}

section
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr}
  {φ : Name → Nat} {σ : Nat → V} {grp : List (Name × Expr)}
  (F : FrameAt lim m ctx prog us ds grp D)
include F

omit F in
/-- Equal telescopes lie in the same universe. -/
theorem teleInCongr {u n : Nat} {X Y : TeleS V n} (h : TeleEq X Y) (small : TeleIn u Y) :
    TeleIn u X := by
  induction n with
  | zero => cases X; trivial
  | succ n ih =>
    cases X with
    | cons A X =>
      cases Y with
      | cons B Y =>
        have ⟨rfl, tail⟩ := TeleEq_cons.mp h
        exact ⟨small.1, fun x hx => ih (tail x hx) (small.2 x hx)⟩

/-- **A container instance is the carrier at its index tuple**: where `C.{us} (ds ++ is)` is well
denoted, the parameter values fit `D`'s parameters, the index values its indices, and the
instance reads as member `c`'s carrier at the index tuple. -/
theorem values_fit {c : Nat} (hc : c < D.k) {is : List Expr}
    (len : is.length = D.nIdx c)
    (wd : WellDenotedTy m.M φ σ ρ₀ ((Expr.const (D.member c) us).mkAppN (ds ++ is))) :
    FitsS (D.params (assign D φ us)) (values m.M φ ds σ) ∧
    FitsS (D.ids c (assign D φ us) (values m.M φ ds σ)) (values m.M φ is σ) ∧
    eval m.M φ σ ρ₀ ((Expr.const (D.member c) us).mkAppN (ds ++ is)) =
      SetTheory.app (D.carrier (assign D φ us) (values m.M φ ds σ) c)
        (ptAt (D.u c (assign D φ us)) (mkTower (values m.M φ is σ))) := by
  let q := assign D φ us
  have ok := m.lfp_ok D F.stored
  have ⟨cv, caps, hf, levels, _, _, read, _⟩ := ok.2.2.1 _ hc
  have lenU : us.length = cv.levelParams.length := levels.symm ▸ F.levels
  have ⟨_, _, same, nd⟩ := F.own.lvlNodup _ hc
  rw [hf, Option.some.injEq, ConstantInfo.indInfo.injEq] at same
  rw [← same.1, levels] at nd
  have ⟨free, defn, _, _, _⟩ := m.wf.consts _ (Env.find?_mem hf)
  have mem := (m.const_at hf lenU φ σ ρ₀).2
  change m.M (D.member c) (us.map (Level.eval φ)) ∈ˢ
    eval m.M φ σ ρ₀ (cv.type.instantiateLevelParams cv.levelParams us) at mem
  rw [eval_instLevels, levels, eval_fvar_irrel (show cv.type.hasFvar = false from free) σ σ₀] at mem
  change _ ∈ˢ evalS m.M q cv.type at mem
  rw [read q, ← piTele_append (D.pars c q) (D.ids c q) (fun _ => (univ (D.w q) : V))] at mem
  have h := wd.1
  rw [WD_mkAppN_iff, eval_const] at h
  have hn := wd.2.ne_pt
  rw [eval_mkAppN_appList, eval_const] at hn
  have fit := fitsS_of_spineOk mem h.2.2 hn
    (by simp [F.params, len, Nat.add_comm])
  rw [List.map_append] at fit
  have ⟨fp, fi⟩ := (FitsS_append _ _ (by simp [F.params])).mp fit
  have hp := (ok.1.parsFit _ hc q _).mp fp
  refine ⟨hp, fi, ?_⟩
  have lv : D.lps.map q = us.map (Level.eval φ) := substFn_map_params φ nd F.levels
  rw [eval_mkAppN_appList, eval_const, List.map_append, ← lv]
  exact ok.1.leaf c hc q _ _ hp fi

/-- **A group constructor's crest is safe** at `insert`: framed one frame deeper, placed and well
denoted, and at a `Type`-valued block its field telescope lies in the universe. -/
theorem crestSafe (inputs : ∀ ψ, Rules.RulesInputs m ψ)
    (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e) (place : ∀ e ∈ ds, FvarsOk m.M φ σ e)
    {Y : Nat → V} (fit : FitsS (D.params (assign D φ us)) (values m.M φ ds σ))
    (space : InTupleSpace (D.w (assign D φ us)) D.N (D.idx (assign D φ us) (values m.M φ ds σ)) Y)
    {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c) {cv : ConstantVal} {dest : Name}
    (found : E.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) dest))
    {T ty : Expr} {s : Level}
    (walk : nestCrest (grp.map (·.1)) us ds (grpHoles (ctx.hiAt prog.length) grp)
      (cv.type.instantiateLevelParams cv.levelParams us) = some T)
    (inf : (pureOps (.verified lim)).inferType E (ctx.hiAt prog.length + grp.length) T = .ok ty)
    (sort : (pureOps (.verified lim)).ensureSort E (ctx.hiAt prog.length + grp.length) ty = .ok s) :
    let τ := insert m.M φ D us ds grp (ctx.hiAt prog.length) σ Y
    Frame (ctx.hiAt prog.length + grp.length) T ∧ FvarsOk m.M φ τ T ∧
    WellDenotedTy m.M φ τ ρ₀ T ∧
    (D.w (assign D φ us) ≠ 0 → TeleIn (D.w (assign D φ us)) (evalTele m.M φ τ (D.nF c j) ρ₀ T)) := by
  let hi := ctx.hiAt prog.length
  let τ := insert m.M φ D us ds grp hi σ Y
  let q := assign D φ us
  let ps := values m.M φ ds σ
  have keys := fun (p : Name × Expr) (hp : p ∈ grp) => F.keyRead inputs hp args place
  have before : ∀ e ∈ ds, FvarsOk m.M φ τ e := by
    intro e he l hl
    have data := place e he l hl
    have sc := (args e he).1
    have ag : ∀ l, l < hi → τ l = σ l := fun _ h => setFs_lt _ h
    have sb := ((Expr.WScoped_leaves e sc l hl).2.mono
      (Nat.le_of_lt (Expr.fvarLeaves_lt_of_wscoped sc l hl))).fvarsBelow
    rw [ag _ (Expr.fvarLeaves_lt_of_wscoped sc l hl), eval_congr_σ ag _ sb]
    exact ⟨data.1, (WD_congr_σ ag _ sb).mpr data.2.1, by rw [eval_congr_σ ag _ sb]; exact data.2.2⟩
  have all : ∀ x ∈ ds ++ grpHoles hi grp, Frame (hi + grp.length) x ∧ FvarsOk m.M φ τ x := by
    intro x hx
    rcases List.mem_append.mp hx with ha | ha
    · exact ⟨⟨(args _ ha).1.mono (Nat.le_add_right _ _), (args _ ha).2⟩, before _ ha⟩
    obtain ⟨i, lt, rfl⟩ := grpHoles_hole ha
    have hm := List.getElem_mem lt
    have ⟨fr, leaves, _, _, wd, read⟩ := keys _ hm
    have ag : ∀ l, l < hi → τ l = σ l := fun _ h => setFs_lt _ h
    refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
    · rw [Expr.WScoped]
      exact ⟨by omega, fr.1.mono (Nat.le_add_right _ _)⟩
    · intro l hl
      rw [Expr.fvarLeaves] at hl
      rcases List.mem_cons.mp hl with rfl | old
      · exact fr.2.1
      exact fr.2.2 _ old
    intro l hl
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_cons.mp hl with rfl | old
    · have ⟨h, _⟩ := read fit
      have ⟨hx, _⟩ := F.member_index hm
      change τ (hi + i) ∈ˢ eval m.M φ τ ρ₀ grp[i].2 ∧ WellDenotedTy m.M φ τ ρ₀ grp[i].2
      rw [eval_congr_σ ag _ fr.1.fvarsBelow, h, show τ (hi + i) =
        D.holeVal q ps Y (D.names.idxOf grp[i].1) by
          dsimp only [τ]
          rw [insert, setFs_at _ (by simpa using lt)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, q, ps]]
      exact ⟨LfpDatum.holeVal_mem (Nat.le_of_eq F.width.symm) space.toU hx,
        (WD_congr_σ ag _ fr.1.fvarsBelow).mpr wd.1, by
          rw [eval_congr_σ ag _ fr.1.fvarsBelow, h]; exact IsTy_piTele _ fun _ _ => IsTy_univ _⟩
    have ⟨v, hv, hit⟩ := leaves l old
    exact before v hv l hit
  have wf := m.wf.consts _ (Env.find?_mem found)
  have free : (cv.type.instantiateLevelParams cv.levelParams us).hasFvar = false := by
    rw [Expr.hasFvar_instantiateLevelParams]; exact wf.1
  have bd : (cv.type.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true := by
    rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact wf.2.2.2.1
  have hl : (grp.map (·.1)).length ≤ (grpHoles hi grp).length := by simp [grpHoles]
  have scope := ScB.of_nestCrest (ScB.of_closed free bd _) hl
    (fun x hx => ⟨(all x hx).1.1, (all x hx).1.2.1⟩) walk
  have fr : Frame (hi + grp.length) T :=
    ⟨scope.1, scope.2, fun l hl' => by
      have ⟨x, hx, hit⟩ := fvarLeaves_nestCrest free hl walk l hl'
      exact (all x hx).1.2.2 l hit⟩
  have ok : FvarsOk m.M φ τ T := fun l hl' => by
    have ⟨x, hx, hit⟩ := fvarLeaves_nestCrest free hl walk l hl'
    exact (all x hx).2 l hit
  have ⟨_, _, _, rr⟩ := F.crest args hc hj found walk
  have domains := (rr φ σ Y fit space).1
  have claims := harvestClaims_of_inputs (lim := lim) (inputs φ)
  refine ⟨fr, ok, ⟨(claims.infer inf fr τ ok).1, IsTy_of_mem_univ
    (eval_mem_univ_of_infer m.wf claims inf sort fr ok)⟩, fun nz => ?_⟩
  exact teleInCongr domains ((m.lfp_ok D F.stored).1.fieldsOk q ps fit nz Y space c
    (F.width.symm ▸ hc) j hj)

end

section
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr}
  {φ : Name → Nat} {σ τ : Nat → V} {grp : List (Name × Expr)} {R : SupportFrames V}
  (F : FrameAt lim m ctx prog us ds grp D)

/-- The valuation `σ` with the frame's holes at the tuple `Y`: `insert` at the ancestor hole
bound. -/
noncomputable abbrev extend (D : LfpDatum V) (M : Name → List Nat → V) (φ : Name → Nat)
    (ctx : NestCtx) (prog : List NestHole) (us : List Level) (ds : List Expr) (grp : List (Name × Expr)) :=
  insert M φ D us ds grp (ctx.hiAt prog.length)

/-- The walk's frames one frame deeper: the frame's new holes pushed onto `prog`. -/
abbrev more (ctx : NestCtx) (prog : List NestHole) (us : List Level)
    (ds : List Expr) (grp : List (Name × Expr)) :=
  (grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog

/-- One frame deeper, the hole bound grows by the group's size. -/
theorem moreDepth : ctx.hiAt (more ctx prog us ds grp).length = ctx.hiAt prog.length + grp.length := by
  simp [more, NestCtx.hiAt, grpNews]
  omega

/-- **The frame's relation**: the valuations `extend … σ Y` and `extend … τ Z` over `R σ τ`, with
parameter values that fit `D` on both sides and `Y`, `Z` in their tuple spaces. -/
inductive Move (D : LfpDatum V) (M : Name → List Nat → V) (φ : Name → Nat)
    (ctx : NestCtx) (prog : List NestHole) (us : List Level) (ds : List Expr) (grp : List (Name × Expr))
    (R : SupportFrames V) : SupportFrames V where
  | intro {σ τ Y Z} : R σ τ →
    FitsS (D.params (assign D φ us)) (values M φ ds σ) →
    FitsS (D.params (assign D φ us)) (values M φ ds τ) →
    InTupleSpace (D.w (assign D φ us)) D.N (D.idx (assign D φ us) (values M φ ds σ)) Y →
    InTupleSpace (D.w (assign D φ us)) D.N (D.idx (assign D φ us) (values M φ ds τ)) Z →
    Move D M φ ctx prog us ds grp R (extend D M φ ctx prog us ds grp σ Y)
      (extend D M φ ctx prog us ds grp τ Z)

omit [SetTheory V] in
/-- An admissible item one frame deeper is an ancestor's admissible item, or a new hole's item
at the group member's index count. -/
theorem moreAdm {o : Occ V} (h : SupportAdm ctx (more ctx prog us ds grp) o) :
    (o.1 < ctx.hiAt prog.length ∧ SupportAdm ctx prog o) ∨
      ∃ i, ∃ hi : i < grp.length,
        o.1 = ctx.hiAt prog.length + i ∧ o.2.1.length = grp[i].2.piBinders.1.length := by
  have ⟨lk, ar⟩ := h
  have ⟨lo, hi⟩ := h.bounds
  rw [moreDepth] at hi
  by_cases lt : o.1 < ctx.hiAt prog.length
  · refine .inl ⟨lt, .intro ?_ ar⟩
    unfold nestHoleAt at lk ⊢
    rw [ite_eq_left lo] at lk ⊢
    rw [more, List.reverse_append, List.reverse_reverse, ← List.append_assoc,
      List.getElem?_append_left (by simp [NestCtx.rootHoles, NestCtx.hiAt] at lt ⊢; omega)] at lk
    exact lk
  let i := o.1 - ctx.hiAt prog.length
  have hl : i < grp.length := by dsimp [i]; omega
  have eq : o.1 = ctx.hiAt prog.length + i := by dsimp [i]; omega
  have rv := nestHoleAt_frame lk (by unfold NestCtx.hiAt at lt ⊢; omega)
  rw [more, List.reverse_append, List.reverse_reverse, eq, List.getElem?_append_right (by
      simp [NestCtx.hiAt]; omega), List.length_reverse,
    show ctx.hiAt prog.length + i - ctx.hiAt 0 - prog.length = i by simp [NestCtx.hiAt]; omega,
    ← grpNews_mapIdx, List.getElem?_mapIdx, List.getElem?_eq_getElem hl, Option.map_some,
    Option.some.injEq] at rv
  rw [← rv] at ar
  have hs : (match grp[i] with
    | (c, T) => (⟨⟨c, us, ds⟩, ctx.hiAt prog.length, T.piBinders.1.length⟩ : NestHole)).nIdx =
      grp[i].2.piBinders.1.length := by cases grp[i]; rfl
  exact .inr ⟨i, hl, eq, ar.trans hs⟩

/-- `extend` holds an ancestor item exactly when `σ` does. -/
theorem holdsOld {Y : Nat → V} {o : Occ V} (lt : o.1 < ctx.hiAt prog.length) :
    supportHolds (extend D m.M φ ctx prog us ds grp σ Y) o ↔ supportHolds σ o := by
  unfold supportHolds extend insert
  rw [setFs_lt _ lt]

/-- `extend` holds a new hole's item exactly when the member's hole value at `Y` does. -/
theorem holdsNew {Y : Nat → V} {o : Occ V} {i : Nat} (hi : i < grp.length)
    (eq : o.1 = ctx.hiAt prog.length + i) :
    supportHolds (extend D m.M φ ctx prog us ds grp σ Y) o ↔
    o.2.2 ∈ˢ appList (D.holeVal (assign D φ us) (values m.M φ ds σ) Y (D.names.idxOf grp[i].1)) o.2.1 := by
  unfold supportHolds extend insert
  rw [eq, setFs_at _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- A constructor of a group member is in the group's constructor list (`groupCtors`). -/
theorem findConstructor {np : Nat} {names : List Name} {cs : List (ConstantVal × Nat)}
    (run : groupCtors ctx np names = some cs) {n : Name} (mem : n ∈ names)
    {ns : List (ConstantVal × Nat)} {p : Nat}
    (head : nestContainer ctx n = some (p, ns)) {x : ConstantVal × Nat} (hx : x ∈ ns) : x ∈ cs := by
  induction names generalizing cs with
  | nil => exact nomatch mem
  | cons c cs ih =>
    unfold groupCtors at run
    split at run
    · rename_i u L eq
      split at run
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp run
        rcases List.mem_cons.mp mem with rfl | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans head))
          exact List.mem_append_left _ hx
        exact List.mem_append_right _ (ih hrest h)
      exact nomatch run
    exact nomatch run

include F

/-- **`Move` is a support relation** under `more`, at the block's level `u`. -/
theorem moveRel {u : Nat} (rel : SupportRel u ctx prog R) (level : D.w (assign D φ us) = u)
    (count : ∀ i (hi : i < grp.length), grp[i].2.piBinders.1.length = D.nIdx (D.names.idxOf grp[i].1)) :
    SupportRel u ctx (more ctx prog us ds grp) (Move D m.M φ ctx prog us ds grp R) where
  agree := by
    intro σ τ h l hn
    rw [moreDepth] at hn
    cases h with
    | @intro a b Y Z hr _ _ _ _ =>
      unfold extend insert
      by_cases lt : l < ctx.hiAt prog.length
      · rw [setFs_lt _ lt, setFs_lt _ lt]
        exact rel.agree _ _ hr _ (by omega)
      · have le : ctx.hiAt prog.length + grp.length ≤ l := by unfold NestCtx.hiAt at hn lt ⊢; omega
        rw [setFs_ge _ (by simpa using le), setFs_ge _ (by simpa using le)]
        exact rel.agree _ _ hr _ (by omega)
  symm := by
    intro σ τ h
    cases h with
    | intro hr x y U W => exact .intro (rel.symm _ _ hr) y x W U
  refl := by
    intro σ τ h
    cases h with
    | intro hr x y U W => exact .intro (rel.refl _ _ hr) x x U U
  free := by
    intro nz σ τ hr o h held
    cases hr with
    | @intro a b Y Z hr fit _ U _ =>
      rcases moreAdm h with ⟨lt, old⟩ | ⟨i, hi, eq, ar⟩
      · exact rel.free nz _ _ hr o old ((holdsOld (o := (o.1, o.2.1, pt)) lt).mp held)
      have ⟨hc, _⟩ := F.member_index (List.getElem_mem hi)
      have hb := (holdsNew (m := m) (φ := φ) (o := (o.1, o.2.1, pt)) hi eq).mp held
      exact D.holes_ptFree (Nat.le_of_eq F.width.symm) (level.symm ▸ nz) U _ _
        ⟨hc, ar.trans (count i hi)⟩
        (by rwa [LfpDatum.holes_getD hc])

end
end ConLeche.Model.FrameAt
