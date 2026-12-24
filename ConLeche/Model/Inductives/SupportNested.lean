module

public import ConLeche.Model.Inductives.SupportConstructors
public import ConLeche.Model.Inductives.SupportJoint
import ConLeche.Verify.Inductives.PosNodes
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.InferLeaves
import ConLeche.Model.Env.LfpAcc
import ConLeche.SetModel.Access

public section

/-!
# Nested fields are accessible

`supportField` completes `supportReading` (SupportField.lean) at nested container leaves, by
strong induction on the height of the derivation's subtrees.  At a container instance
`C.{us} (ds ++ is)` (`supportNested`) the frame sits at a recorded block `D` (`frameAt`,
SupportFrame.lean), and the instance reads as `D`'s carrier at the parameter values and the
index tuple (`values_fit`).  An element of the carrier gets its support from the frame's
constructors (`constructorSupport`, which walks them one frame deeper with the induction
hypothesis) and the least-tuple closure (`joint`).  The supports live at the valuations cut
below the frame's ancestor holes (`TrimRel`), where the frame's parameters are read.
`Stored.support` (Support.lean) uses `supportField` for every field.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetTheory SetModel Tower FrameAt

universe w

section
variable {V : Type w} {ctx : NestCtx} {prog : List NestHole} {anc : List NestHole} [SetTheory V]

omit [SetTheory V] in
/-- An admissible item under the ancestor frames `anc` (the walk's frames or none) is admissible
under `prog`. -/
theorem supportAdm_trim (ha : anc = prog ∨ anc = []) {o : Occ V}
    (h : SupportAdm ctx anc o) : SupportAdm ctx prog o := by
  rcases ha with rfl | rfl
  · exact h
  have ⟨lk, len⟩ := h
  have ⟨lo, hi⟩ := h.bounds
  refine .intro ?_ len
  have hb : o.1 - ctx.nP < ctx.rootHoles.length := by simp [NestCtx.rootHoles, NestCtx.hiAt] at hi ⊢; omega
  unfold nestHoleAt at lk ⊢
  simpa [lo, List.getElem?_append_left hb] using lk

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetTheory SetModel Tower FrameAt

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E}
  {ctx : NestCtx} {prog anc : List NestHole} {φ : Name → Nat}
  {R : SupportFrames V} {u : Nat} {ts : List PosTree}

/-- **The trimmed relation**: `R`'s valuations cut to the levels below `h` (`paramPart`). -/
inductive TrimRel (R : SupportFrames V) (h : Nat) : SupportFrames V where
  | intro {σ τ} : R σ τ → TrimRel R h (paramPart h σ) (paramPart h τ)

/-- Cutting at the ancestor frames' hole bound keeps a support relation. -/
theorem trimmedRel (ha : anc = prog ∨ anc = []) (rel : SupportRel u ctx prog R) :
    SupportRel u ctx anc (TrimRel R (ctx.hiAt anc.length)) where
  agree := by
    intro σ τ h l hl
    cases h with
    | intro hr =>
      unfold paramPart
      split
      · rename_i lt
        exact rel.agree _ _ hr _ (by omega)
      rfl
  symm := fun _ _ h => by cases h with | intro hr => exact .intro (rel.symm _ _ hr)
  refl := fun _ _ h => by cases h with | intro hr => exact .intro (rel.refl _ _ hr)
  free := by
    intro nz _ _ h o ad
    cases h with
    | intro hr =>
      unfold supportHolds paramPart
      rw [ite_eq_left ad.bounds.2]
      exact rel.free nz _ _ hr _ (supportAdm_trim ha ad)

/-- A term scoped below `d` reads alike at a valuation and at its cut below `d`. -/
theorem trimEval {d : Nat} {σ : Nat → V} {a : Expr} (h : a.WScoped d) :
    eval m.M φ (paramPart d σ) ρ₀ a = eval m.M φ σ ρ₀ a :=
  eval_congr_σ (fun _ lt => ite_eq_left lt) _ h.fvarsBelow

/-- A term scoped below `d` placed at a valuation is placed at its cut below `d`. -/
theorem trimPlace {d : Nat} {σ : Nat → V} {a : Expr} (h : a.WScoped d)
    (ok : FvarsOk m.M φ σ a) : FvarsOk m.M φ (paramPart d σ) a := by
  intro l hl
  have ⟨lt, ty⟩ := Expr.WScoped_leaves _ h l hl
  have ag : ∀ l, l < d → paramPart d σ l = σ l := fun _ lt => ite_eq_left lt
  have scope := (ty.mono (Nat.le_of_lt lt)).fvarsBelow
  rw [ag _ lt, eval_congr_σ ag _ scope]
  have mem := ok _ hl
  exact ⟨mem.1, (WD_congr_σ ag _ scope).mpr mem.2.1, by rw [eval_congr_σ ag _ scope]; exact mem.2.2⟩

/-- Two runs of `nestInstType` on one key, at any two depths, give the same index count and
instance type. -/
theorem sameNestType {us : List Level} {ds : List Expr} {n : Name} {hi hj ni nj : Nat} {T U : Expr}
    (x : nestInstType (m := CheckM) ctx (pureOps (.verified lim)) E hi ⟨n, us, ds⟩ = .ok (ni, T))
    (y : nestInstType (m := CheckM) ctx (pureOps (.verified lim)) E hj ⟨n, us, ds⟩ = .ok (nj, U)) :
    ni = nj ∧ T = U := by
  have ⟨cv, caps, F, h₁, f₁, a⟩ := nestInstType_inv x
  have ⟨cv', caps', G, h₂, f₂, b⟩ := nestInstType_inv y
  obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (h₁.symm.trans h₂))
  obtain rfl := Except.ok.inj (f₁.symm.trans f₂)
  have he := Option.some.inj (a.inst.symm.trans b.inst)
  exact ⟨a.count.trans (he ▸ b.count.symm), he⟩

/-- **A nested container instance is accessible**, given supports of the fields of its frame's
constructors one frame deeper (`sub`).  The bound reads only the parameters. -/
theorem supportNested (inputs : ∀ ψ, Rules.RulesInputs m ψ) (cover : LfpCover m ctx.names)
    (lookup : ∀ n, ctx.find? n = E.find? n) (height : u = ctx.sort.eval φ)
    {e : Expr} {dep np ni : Nat} {n : Name} {us : List Level} {L : List (ConstantVal × Nat)}
    {cty : Expr} {grp : List (Name × Expr)} {kids : List PosTree}
    (head : e.getAppFn = .const n us) (container : nestContainer ctx n = some (np, L))
    (len : e.getAppArgs.length = np + ni)
    (inst : nestInstType (m := CheckM) ctx (pureOps (.verified lim)) E (ctx.hiAt prog.length)
      ⟨n, us, e.getAppArgs.take np⟩ = .ok (ni, cty))
    (free : ∀ x ∈ e.getAppArgs.drop np, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (ha : anc = prog ∨ anc = [])
    (keys : ∀ x ∈ e.getAppArgs.take np, x.bvarB = 0 ∧ x.WScoped (ctx.hiAt anc.length))
    (mem : n ∈ grp.map (·.1))
    (run : PosD (pureOps (.verified lim)) E ctx (.frame anc us (e.getAppArgs.take np) grp) kids)
    (fr : Frame dep e) (rel : SupportRel u ctx prog R)
    (ok : ∀ σ, R σ σ → FvarsOk m.M φ σ e ∧ WellDenotedTy m.M φ σ ρ₀ e)
    (sub : ∀ {qs : List PosTree} {δ : Nat} {b nd : Expr} {k : NestFieldKind} {Q : SupportFrames V},
      (∀ t ∈ qs, t ∈ kids) →
      FieldRead lim E m.M φ ctx (more ctx anc us (e.getAppArgs.take np) grp) qs δ b k nd →
      ctx.hiAt (more ctx anc us (e.getAppArgs.take np) grp).length ≤ δ →
      SupportRel u ctx (more ctx anc us (e.getAppArgs.take np) grp) Q →
      (∀ σ, Q σ σ → FvarsOk m.M φ σ b ∧ WellDenotedTy m.M φ σ ρ₀ b) →
      ∃ A, SupportOn u ctx (more ctx anc us (e.getAppArgs.take np) grp) Q A (fun σ => eval m.M φ σ ρ₀ b) ∧
        InvOnF (SupportDepends ctx (more ctx anc us (e.getAppArgs.take np) grp) nd) A) :
    ∃ A, SupportOn u ctx prog R A (fun σ => eval m.M φ σ ρ₀ e) ∧ InvOnF (SupportDepends ctx prog e) A := by
  classical
  by_cases live : ∃ σ, R σ σ
  · have ⟨σ, self⟩ := live
    let ds := e.getAppArgs.take np
    let is := e.getAppArgs.drop np
    let trim := paramPart (V := V) (ctx.hiAt anc.length)
    let Q := TrimRel R (ctx.hiAt anc.length)
    have qRel := trimmedRel ha rel
    have he : e = Expr.mkAppN (.const n us) (ds ++ is) := by
      rw [List.take_append_drop, ← head, Expr.mkAppN_getApp]
    have frs : ∀ x ∈ ds, Frame (ctx.hiAt anc.length) x := fun x h =>
      ⟨(keys x h).2, Expr.looseBVarsBounded_iff.mpr (by simp [← Expr.bvarB_eq, (keys x h).1]),
        fun l hl => fr.2.2 _ (fvarLeaves_getAppArgs (List.mem_of_mem_take h) l hl)⟩
    have placed : ∀ σ, R σ σ → ∀ x ∈ ds, FvarsOk m.M φ σ x := fun σ hr x h l hl =>
      (ok σ hr).1 _ (fvarLeaves_getAppArgs (List.mem_of_mem_take h) l hl)
    have place' : ∀ a b, Q a b → ∀ x ∈ ds, FvarsOk m.M φ a x := by
      intro a b h x hx
      cases h with | intro hr => exact trimPlace (keys x hx).2 (placed _ (rel.refl _ _ hr) x hx)
    have cut : ∀ σ, values m.M φ ds (trim σ) = values m.M φ ds σ := fun σ =>
      List.map_congr_left fun x hx => trimEval (keys x hx).2
    cases run with
    | frame ne outside ct nd ii mates grpEq ctRun key walk =>
      have ⟨D, F⟩ := frameAt cover lookup ne outside ct nd ii grpEq key
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      have ⟨hc, hn⟩ := F.member_index hp
      let c := D.names.idxOf p.1
      let q := FrameAt.assign D φ us
      let ps := values m.M φ ds
      have cut' : ∀ σ, ps (trim σ) = ps σ := cut
      have np' := (F.install hc (hn.symm ▸ container)).1
      have ⟨nj, in'⟩ := F.inst p hp
      have kr := F.keyRead inputs hp frs (placed σ self)
      have ⟨_, _, _, _, _, inv⟩ := nestInstType_inv in'
      have hni := (sameNestType inst in').1.trans (inv.count.trans kr.2.2.2.1)
      have lenI : is.length = D.nIdx c := by simp [is, len, hni, c]
      have valuesFit : ∀ τ, R τ τ → FitsS (D.params q) (ps τ) ∧
          FitsS (D.ids c q (ps τ)) (values m.M φ is τ) ∧ eval m.M φ τ ρ₀ e =
            SetTheory.app (D.carrier q (ps τ) c) (ptAt (D.u c q) (mkTower (values m.M φ is τ))) := by
        intro τ hr
        have h := (ok τ hr).2
        rw [he, ← hn] at h ⊢
        exact F.values_fit hc lenI h
      have ⟨fp, fi, _⟩ := valuesFit σ self
      have lev : D.w q = u := ((kr.2.2.2.2.2 fp).2 _ fi).trans height.symm
      have good : ∃ σ, Q σ σ ∧ FitsS (D.params q) (ps σ) :=
        ⟨trim σ, .intro self, (cut' σ).symm ▸ fp⟩
      have ctor := F.constructorSupport ctRun walk qRel inputs frs (fun τ r => place' _ _ r) lev good sub
      let G := fun i j => if hi : i < D.N then
        if hj : j < D.nctors i then Classical.choose (ctor i j hi hj) else fun _ => empty
        else fun _ => empty
      let A := fun σ => finUnion (fun c => finUnion (fun j => G c j σ) (D.nctors c)) D.N
      have get : ∀ i (hi : i < D.N) j (hj : j < D.nctors i), G i j = Classical.choose (ctor i j hi hj) :=
        fun i hi j hj => by simp [G, hi, hj]
      have joint := F.joint qRel inputs frs (fun τ r => place' _ _ r) (A := A) (by
        intro τ hr q' ps' hp Y space i hi j fs v hf
        have ⟨_, _, read⟩ := Classical.choose_spec (ctor i j hi hf.1)
        have ⟨B, g, sb, support, transfer⟩ := read τ hr hp Y space fs v hf
        rw [← get i hi j hf.1] at sb
        exact ⟨B, g, fun b hb => subset_finUnion hi b (subset_finUnion hf.1 b (sb b hb)),
          support, transfer⟩)
      let bound := fun τ => accPaths (A (trim τ))
      refine ⟨bound, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro nz a b hr
        have point : ∀ τ, R τ τ → ¬ pt ∈ˢ eval m.M φ τ ρ₀ e := by
          intro τ hr' hp
          have ⟨fp, fi, eq⟩ := valuesFit τ hr'
          rw [eq] at hp
          have ⟨j, fs, _, new⟩ := (m.lfp_ok D F.stored).1.carrier_case fp (F.width.symm ▸ hc)
            (ptAt_mkTower_mem fi) hp
          exact (m.lfp_ok D F.stored).1.injNePt q (lev.symm ▸ nz) c j fs new.symm
        exact iff_of_false (point a (rel.refl _ _ hr)) (point b (rel.refl _ _ (rel.symm _ _ hr)))
      · intro τ _ nz
        refine accPaths_mem nz (finUnionS_mem nz fun i hi => finUnionS_mem nz fun j hj => ?_)
        rw [get i hi j hj]
        exact (Classical.choose_spec (ctor i j hi hj)).2.1 _ nz
      · intro a hra x hx _
        have ⟨hpa, fa, eq⟩ := valuesFit a hra
        rw [eq] at hx
        have ha' := (cut' a).symm ▸ hpa
        have fa' := (cut' a).symm ▸ fa
        rw [← cut' a] at hx
        have ⟨B, g, sb, support, transfer⟩ := joint (trim a) (.intro hra) ha' c (F.width.symm ▸ hc)
          _ (ptAt_mkTower_mem fa') x hx
        have ag := fun b hb => (support b hb).1.bounds.2
        refine ⟨B, g, sb, fun b hb => ⟨supportAdm_trim ha (support b hb).1, ?_⟩, fun b hr held => ?_⟩
        · simpa [supportHolds, trim, paramPart, ag b hb] using (support b hb).2
        have ⟨hb, _, ev⟩ := valuesFit b (rel.refl _ _ (rel.symm _ _ hr))
        rw [ev, ← cut' b, show values m.M φ is b = values m.M φ is a from
          List.map_congr_left fun y hy => (eval_nestOcc_congr (free y hy) (rel.agree _ _ hr) _).symm]
        have hb' : FitsS (D.params q) (ps (trim b)) := (cut' b).symm ▸ hb
        exact transfer (trim b) (.intro hr) hb' fun k hk => by
          simpa [supportHolds, trim, paramPart, ag k hk] using held k hk
      · intro a b h
        have ag : ∀ c, c < ctx.nP → trim a c = trim b c := fun c hc => by
          simp [trim, paramPart, show c < ctx.hiAt anc.length by unfold NestCtx.hiAt; omega, h c (.inl hc)]
        unfold bound A
        congr 1
        apply congrArg (fun f => finUnion f D.N)
        funext i
        apply congrArg (fun f => finUnion f (D.nctors i))
        funext j
        unfold G
        split
        · rename_i hi
          split
          · rename_i hj
            exact (Classical.choose_spec (ctor i j hi hj)).1 _ _ ag
          rfl
        rfl
  · exact ⟨fun _ => empty, SupportOn.constant (fun σ τ hr => (live ⟨σ, rel.refl _ _ hr⟩).elim),
      fun _ _ _ => rfl⟩

/-- **A walked field's reading is accessible**, along every support relation at which the field
type is placed and well denoted, at the walk context's sort; the bound reads only
`SupportDepends` of the field's normal form. -/
theorem supportField (inputs : ∀ ψ, Rules.RulesInputs m ψ) (cover : LfpCover m ctx.names)
    (lookup : ∀ n, ctx.find? n = E.find? n) (height : u = ctx.sort.eval φ)
    {e nd : Expr} {d : Nat} {k : NestFieldKind}
    (field : FieldRead lim E m.M φ ctx prog ts d e k nd) (rel : SupportRel u ctx prog R)
    (high : ctx.hiAt prog.length ≤ d)
    (ok : ∀ σ, R σ σ → FvarsOk m.M φ σ e ∧ WellDenotedTy m.M φ σ ρ₀ e) :
    ∃ A, SupportOn u ctx prog R A (fun σ => eval m.M φ σ ρ₀ e) ∧ InvOnF (SupportDepends ctx prog nd) A := by
  generalize eq : PosTree.forestHeight ts = b
  induction b using Nat.strongRecOn generalizing ts prog R e nd d k with
  | ind b ih =>
    refine supportReading field high rel ok fun leaf fr rel ok => ?_
    cases leaf with
    | hole _ head hole len free =>
      exact ⟨fun _ => unitSet, supportOn_hole rel head hole len free, fun _ _ _ => rfl⟩
    | nested head _ _ container len inst free anc keys mem node run =>
      refine supportNested inputs cover lookup height head container len inst free anc keys mem run fr rel ok
        (fun incl rd hi r good => ?_)
      apply ih (PosTree.forestHeight _) _ rd r hi good rfl
      have lt (ss : List PosTree) (n : Nat) (hm : ∀ t ∈ ss, t.height < n) (pos : 0 < n) :
          PosTree.forestHeight ss < n := by
        induction ss with
        | nil => exact pos
        | cons t rem ih =>
          have ht := hm t List.mem_cons_self
          have hi := ih fun v hv => hm v (.tail _ hv)
          simp only [PosTree.forestHeight]
          omega
      exact Nat.lt_of_lt_of_le (lt _ _ (fun t ht =>
        PosTree.height_kid (t := .node prog _ _ _ _) (incl t ht)) (Nat.succ_pos _))
        (eq ▸ PosTree.height_le_forestHeight node)

end ConLeche.Model.IndSig lim
