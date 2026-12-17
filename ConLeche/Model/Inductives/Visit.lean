module

public import ConLeche.Model.Inductives.VisitRoot
public import ConLeche.Model.Inductives.InductLeaf
import ConLeche.Model.Inductives.InductParams
import ConLeche.Model.Inductives.InductFieldRec
import ConLeche.Model.Inductives.VisitSeed
import ConLeche.Verify.InstLevels
import ConLeche.SetModel.PiTeleSort
import ConLeche.Verify.Inductives.HoleImg

public section

/-!
# The induction field of the block's recursors

`VisitData.all` is the `induction` field of `Algebra.Sound` that `blockInstall` passes: a
predicate `P` closed under the rules holds at every valid call.  A class's majors lie in the
carrier of its inductive, a block member or the container of a nested occurrence, so the proof
is one lfp induction per frame of the positivity walk's tree (`PosTree`).  `Visit t` is the
induction at the frame `t`: `P` holds on the frame's carriers for the classes its key matches.
`visit` proves it by recursion on the tree's height: the frame's lfp induction
(`GroupClass.induct`), with each recursive call placed by `fieldRecRead` and settled by the
stack or by a child frame (`call`).  `root` is the same induction at the root frame, and `all`
assembles the classes: a member's class from the root, any other class from its seed frame.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower FrameAt

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂}
  {M : Name → List Nat → V} {ls : List Nat} {xs : List V}
  {P : Call V I.gen.Ms.length → Prop} {prog : List NestHole} {σ τ : Nat → V}
  {D : LfpDatum V} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
variable {m : EnvModel V env} {a : EnvModel V I.E} {b : EnvModel V I.headEnv}
  {c : Fin I.gen.Ms.length} {args : List V} {k j : Nat} {fs : List V}
  {φ : Name → Nat} {ps : List V} {matched : Fin I.gen.Ms.length → Prop}

/-- Constructor `j` of a group class's component is the class's branch `j`, and the class is
matched. -/
theorem GroupClass.name (g : GroupClass I M ls xs D φ ps matched c k)
    (hj : j < D.nctors k) {cv : ConstantVal} (nm : D.ctorName k j = cv.name) :
    matched c ∧ ∃ b : Fin (I.branches c).length, b.val = j ∧ ((I.branches c).get b).cv.name = cv.name := by
  cases g with
  | intro A d _ _ hit =>
    subst D
    let u : Fin (I.branches c).length := ⟨j, A.count.symm ▸ hj⟩
    have h := I.branchAt c u
    exact ⟨hit, u, rfl, (A.entries.2 _ (List.getElem?_eq_some_iff.mp h).1 _ _ h).2.1.symm.trans nm⟩

/-- The classes of a frame with datum `D` and key `(us, ds)`: the group classes at the key's levels
and its parameter values at `τ`, matched by the key read back below `prog`. -/
noncomputable abbrev frameClasses (I : IndSig env block raw env₂) (M N : Name → List Nat → V)
    (ls : List Nat) (xs : List V) (D : LfpDatum V) (prog : List NestHole)
    (us : List Level) (ds : List Expr) (τ : Nat → V) :=
  GroupClass I M ls xs D (FrameAt.assign D (I.recAssign ls) us) (values N (I.recAssign ls) ds τ)
    (I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))))

/-- **The induction at the walk frame `t`**: given the walk's derivation at the frame, its datum
`D`, a stack with valuations `σ` and `τ` that place the key's arguments, and the key's
parameter values at `σ` and at `τ` fitting `D`, `P` holds on `D`'s carriers at the values at
`σ`, for every class of the frame. -/
def Visit (I : IndSig env block raw env₂) (M : Name → List Nat → V)
    (a : EnvModel V I.E) (ls : List Nat) (xs : List V)
    (P : Call V I.gen.Ms.length → Prop) (t : PosTree) : Prop :=
  PosD (pureOps .verified) I.E I.gen.ctx (.frame t.anc t.key.lvls t.key.ds t.grp) t.kids →
    ∀ D, FrameAt a I.gen.ctx t.anc t.key.lvls t.key.ds t.grp D →
    ∀ σ τ, Stack I M ls xs P t.anc σ τ →
    (∀ e ∈ t.key.ds, Frame (I.gen.ctx.hiAt t.anc.length) e ∧
      FvarsOk a.M (I.recAssign ls) σ e ∧ FvarsOk a.M (I.recAssign ls) τ e) →
    let q := FrameAt.assign D (I.recAssign ls) t.key.lvls
    let ps := values a.M (I.recAssign ls) t.key.ds σ
    let qs := values a.M (I.recAssign ls) t.key.ds τ
    FitsS (D.params q) ps → FitsS (D.params q) qs → D.w q = I.gen.ctx.sort.eval (I.recAssign ls) →
    InductTuple P (I.frameClasses M a.M ls xs D t.anc t.key.lvls t.key.ds τ) D q qs (D.carrier q ps)

/-- A tuple for a group gives `Stored.inductionFromTuples` its premise at each class of the
group. -/
theorem GroupClass.unpack (h : GroupClass I M ls xs D φ ps matched c k)
    (ih : InductTuple P (GroupClass I M ls xs D φ ps matched) D φ ps (D.carrier φ ps)) :
    ∃ (A : I.Selected M ls xs c) (r : Fin I.gen.Ms.length → Prop), r c ∧
      InductTuple P (GroupClass I M ls xs A.D A.φ (I.arguments M ls xs c) r)
        A.D A.φ (I.arguments M ls xs c) (A.D.carrier A.φ (I.arguments M ls xs c)) := by
  cases h with
  | intro A d u v hit =>
    subst D φ ps
    exact ⟨A, matched, hit, ih⟩

theorem inForest {t u : PosTree} {ts : List PosTree} (ht : t ∈ ts) (hu : u ∈ t.nodes) :
    u ∈ PosTree.forest ts := by
  induction ts with
  | nil => exact nomatch ht
  | cons v vs ih =>
    rw [PosTree.mem_forest_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact .inl hu
    exact .inr (ih h)

namespace VisitData
variable (T : VisitData I m a b ls xs P)
include T

/-- Every frame of the walk has a datum. -/
theorem frameOf {kids : List PosTree}
    (ok : PosD (pureOps .verified) I.E I.gen.ctx (.frame prog us ds grp) kids) :
    ∃ D, FrameAt a I.gen.ctx prog us ds grp D := by
  cases ok with
  | frame ne outside ct nd ii _ eq _ key _ =>
    exact frameAt T.cover (by rw [I.rootCtx.1]; exact fun _ => rfl) ne outside ct nd ii eq key

/-- The datum of a group class has the universe level of the walk's sort. -/
theorem level (g : GroupClass I m.M ls xs D φ ps matched c k)
    (hi : FitsS (D.ids k φ ps) args) :
    D.w φ = I.gen.ctx.sort.eval (I.recAssign ls) := by
  cases g with
  | intro A d u v _ =>
    subst D φ ps
    rw [I.rootCtx.1]
    exact (T.stored.classSort m T.off a T.ha b T.hb T.agree c A.toClassModel _).level _ A.params args hi

theorem count (F : FrameAt a I.gen.ctx prog us ds grp D) (hn : (I.row c).ind ∈ grp.map (·.1)) :
    D.nIdx (D.names.idxOf (I.row c).ind) = (I.row c).nIdx ∧ ds.length = (I.row c).nPc := by
  have ⟨A, d, e⟩ := T.stored.frameClass m.wf T.ha T.cover F hn
  have sort := T.stored.classSort m T.off a T.ha b T.hb T.agree c A (I.recAssign ls)
  rw [← e, F.params, ← d]
  exact ⟨sort.count, A.paramCount⟩

omit T in
theorem context (F : FrameAt a I.gen.ctx prog us ds grp D) (hn : (I.row c).ind ∈ grp.map (·.1)) :
    D.names.idxOf (I.row c).ind < D.k ∧ D.member (D.names.idxOf (I.row c).ind) = (I.row c).ind := by
  obtain ⟨p, hp, e⟩ := List.mem_map.mp hn
  rw [← e]
  exact F.member_index hp

/-- **A matched class at a frame of the stack**: `Stored.groupClassMatch` at the stack's
readback. -/
theorem matchAt (F : FrameAt a I.gen.ctx prog us ds grp D)
    (stack : Stack I m.M ls xs P prog σ τ)
    (data : ∀ e ∈ ds, Frame (I.gen.ctx.hiAt prog.length) e ∧
      FvarsOk a.M (I.recAssign ls) σ e ∧ FvarsOk a.M (I.recAssign ls) τ e)
    (fit : FitsS (D.params (FrameAt.assign D (I.recAssign ls) us)) (values a.M (I.recAssign ls) ds τ))
    (hit : I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))) c)
    (hn : (I.row c).ind ∈ grp.map (·.1)) (hi : FitsS ((I.algebra m.M ls xs).indices c) args) :
    I.frameClasses m.M a.M ls xs D prog us ds τ c (D.names.idxOf (I.row c).ind) ∧
    FitsS (D.ids (D.names.idxOf (I.row c).ind) (FrameAt.assign D (I.recAssign ls) us)
      (values a.M (I.recAssign ls) ds τ)) args :=
  T.stored.groupClassMatch m T.off a T.ha T.cover T.inputs b T.hb T.heads T.scope T.agree
    T.fit F stack.back stack.scope T.params (fun _ h => (data _ h).1) (fun _ h => (data _ h).2.2)
    fit hit hn hi

/-- **A landed call satisfies `P`**: in a hole, by the stack; in a nested frame, by that frame's
`Visit`. -/
theorem call {ts : List PosTree} (stack : Stack I m.M ls xs P prog σ τ)
    (visit : ∀ t ∈ ts, Visit I m.M a ls xs P t)
    {z : Call V I.gen.Ms.length} (valid : (I.algebra m.M ls xs).Valid z)
    (dest : FieldDest I (I.heads m.M) (I.recAssign ls) prog ts σ τ z) : P z := by
  rw [← T.ha] at dest
  cases dest with
  | hole ad held img hit => exact stack.holds _ _ _ _ valid ad held img hit
  | @nested anc us ds is vs vs' grp kids node hn ha walk data eq eq' wd wd' len idx mem hit =>
    let ψ := I.recAssign ls
    let t := PosTree.node prog anc ⟨(I.row z.cls).ind, us, ds⟩ grp kids
    have v : Visit I m.M a ls xs P t := visit _ node
    have ⟨D, F⟩ := T.frameOf walk
    have ⟨lt, name⟩ := context F hn
    let cut := paramPart (V := V) (I.gen.ctx.hiAt anc.length)
    have trim := stack.trim ha
    have placed : ∀ e ∈ ds, Frame (I.gen.ctx.hiAt anc.length) e ∧
        FvarsOk a.M ψ (cut σ) e ∧ FvarsOk a.M ψ (cut τ) e := by
      intro e he
      have ⟨fr, ok, ok'⟩ := data e he
      exact ⟨fr, trimPlace fr.1 ok, trimPlace fr.1 ok'⟩
    have n := len.trans (T.count F hn).1.symm
    rw [← name] at wd wd'
    have ⟨ps, _, read⟩ := F.values_fit lt n wd
    have qs := (F.values_fit lt n wd').1
    have left : values a.M ψ ds vs = values a.M ψ ds (cut σ) := List.map_congr_left
      fun e he => (eq e he).trans (trimEval (m := a) (data e he).1.1).symm
    have right : values a.M ψ ds vs' = values a.M ψ ds (cut τ) := List.map_congr_left
      fun e he => (eq' e he).trans (trimEval (m := a) (data e he).1.1).symm
    rw [left] at ps
    rw [right] at qs
    have hi : FitsS ((I.algebra m.M ls xs).indices z.cls) z.indices := by cases valid; assumption
    have ⟨g, fits⟩ := T.matchAt F trim placed qs hit hn hi
    have level := T.level g fits
    have ih := v walk D F _ _ trim placed ps qs level
    rw [eval_mkAppN_appList, eval_const, List.map_append, List.map_congr_left eq, idx, name] at read
    change values a.M ψ is vs = z.indices at idx
    rw [idx, left] at read
    rw [read] at mem
    exact ih.holds (F.width.symm ▸ lt) g fits mem

/-- **`P` at a constructor's recursive calls**: at a stack and a constructor walked at `e` whose
fields fit at both `σ` and `τ`, every recursive call of the decoding satisfies `P`. -/
theorem field {ts : List PosTree} {n : Nat} {e cur : Expr} {cv : ConstantVal}
    {kinds : List NestFieldKind} {nds : List Expr} {z : Call V I.gen.Ms.length}
    (stack : Stack I m.M ls xs P prog σ τ)
    (tele : PosD (pureOps .verified) I.E I.gen.ctx
      (.tele prog (I.gen.ctx.hiAt prog.length) n 0 e kinds nds cur) ts)
    (visit : ∀ t ∈ ts, Visit I m.M a ls xs P t)
    (rec : nestCtorNf I.gen.ctx prog (I.gen.ctx.hiAt prog.length) us ds cv nds cur ∈ I.gen.st.ctorNfs.toList)
    (hit : I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))) z.cls)
    (branch : I.Branch m.M ls xs z j fs)
    (name : ∃ b : Fin (I.branches z.cls).length, b.val = j ∧ ((I.branches z.cls).get b).cv.name = cv.name)
    (fr : Frame (I.gen.ctx.hiAt prog.length) e)
    (left : FvarsOk a.M (I.recAssign ls) σ e ∧ WellDenotedTy a.M (I.recAssign ls) σ ρ₀ e)
    (right : FvarsOk a.M (I.recAssign ls) τ e ∧ WellDenotedTy a.M (I.recAssign ls) τ ρ₀ e)
    (small : FitsS (evalTele a.M (I.recAssign ls) σ n ρ₀ e) fs)
    (full : FitsS (evalTele a.M (I.recAssign ls) τ n ρ₀ e) fs) :
    ∀ r ∈ (I.algebra m.M ls xs).fields z.cls j fs, ∀ ys, FitsS r.args ys → P (r.call ys) := by
  intro r hr ys fit
  have valid := T.stored.child T.scope b T.hb T.heads T.fit z j fs branch r hr ys fit
  have claims := claimsOf (T.inputs (I.recAssign ls))
  rw [T.ha] at left right small full claims
  exact T.call stack visit valid (fieldRecRead T.scope a.wf claims stack.back stack.scope tele rec hit
    branch name hr fit valid fr left.1 right.1 left.2 right.2 small full stack.growth.edge stack.count I.outerCount)

/-- **Every frame of the walk satisfies `Visit`**, when the walk recorded the constructor normal
forms of its subtree; by recursion on the tree's height. -/
theorem visit {t : PosTree}
    (record : ∀ u ∈ t.nodes, FrameRec (pureOps .verified) I.E I.gen.ctx I.gen.st.ctorNfs.toList
      u.anc u.key.lvls u.key.ds u.grp) : Visit I m.M a ls xs P t := by
  have child : ∀ k ∈ t.kids, Visit I m.M a ls xs P k :=
    fun k hk => visit (t := k) (fun u hu => record u (PosTree.mem_nodes.mpr (.inr (inForest hk hu))))
  have record := record t (PosTree.mem_nodes.mpr (.inl rfl))
  let prog := t.anc
  let us := t.key.lvls
  let ds := t.key.ds
  let grp := t.grp
  let ψ := I.recAssign ls
  intro walk D F σ τ stack data q _ _ ps qs level
  have fr := fun e he => (data e he).1
  have left := fun e he => (data e he).2.1
  have right := fun e he => (data e he).2.2
  have pair := F.restriction T.inputs stack.growth level fr left right ps qs T.cover rfl walk
  have cl : LfpClause (I.heads m.M) D := T.ha ▸ (a.lfp_ok D F.stored).1
  refine GroupClass.induct cl pair P T.step ?_
  intro Y space le ih k hk c g args hi j fs hf full
  have raised := stack.push T.ha F fr qs (F.grow T.inputs stack.growth level fr left right ps qs space le)
    (fun _ hn => (T.count F hn).2) (by
      intro z valid hn hit mem
      cases valid with
      | intro hi _ =>
        have ⟨g, hf⟩ := T.matchAt F stack data qs hit hn hi
        have lt : D.names.idxOf (I.row _).ind < D.N := F.width.symm ▸ (context F hn).1
        have small := (piTele_univ_fitsS_of_eq
          (F.sameHole T.inputs fr left right stack.growth.edge ps qs _ lt).symm hf).1
        rw [LfpDatum.holeVal_app small] at mem
        exact ih.holds lt g hf mem)
  cases walk with
  | @frame _ _ _ _ cs _ _ _ _ _ _ _ _ run _ deriv =>
    have hc : k < D.k := F.width ▸ hk
    have ⟨_, L, cont, len, _⟩ := F.own.ctors k hc
    rw [← nestContainer_ctx F.lookup] at cont
    have jl : j < L.length := len.symm ▸ hf.1
    have ⟨dest, found, nm, fields⟩ := (F.install hc cont).2.2 j jl
    have mem := findConstructor run (F.member_mem hc) cont (List.getElem_mem jl)
    change (L[j].1, L[j].2) ∈ cs at mem
    rw [← fields] at mem
    cases ctorWalk deriv mem with
    | @intro e ty s ks nds res ys op inf sort tele _ _ incl =>
      have entries := record _ run
      rw [← moreDepth] at entries
      have entry := entries _ mem e ks nds res ys op tele
      have ⟨frame, os, ws, _⟩ := F.crestSafe T.inputs fr left ps space hc hf.1 found op inf sort
      have U : InTupleSpace (D.w q) D.N (D.idx q (values a.M ψ ds τ))
          (D.carrier q (values a.M ψ ds τ)) := lfpTuple_mem _ _ _ _
      have ⟨_, ot, wt, _⟩ := F.crestSafe T.inputs fr right qs U hc hf.1 found op inf sort
      rw [← moreDepth] at frame
      have ⟨_, _, _, read⟩ := F.crest fr hc hf.1 found op
      have ⟨hit, name⟩ := g.name hf.1 nm
      have eq : ds.map (·.replaceFVars (nestHoleImg I.gen.ctx (more I.gen.ctx prog us ds grp))) =
          ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog)) :=
        List.map_congr_left fun e he => replaceSame (fun _ h => nestHoleImg_suffix _ _ h) e (fr e he).1.fvarsBelow
      refine T.field raised tele (fun _ h => child _ (incl _ h)) entry ?_ (g.branch hi full) name frame
        ⟨os, ws⟩ ⟨ot, wt⟩ ((read ψ σ Y ps space).1.fitsS_iff.mpr hf.2.1)
        ((read ψ τ _ qs U).1.fitsS_iff.mpr full.2.1)
      rw [eq]
      exact hit
termination_by t.height
decreasing_by exact PosTree.height_kid hk

/-- **The induction at the root**: `P` holds on the block's carriers for every member's class. -/
theorem root :
    let D := I.datum m.M
    let ψ := I.recAssign ls
    let ps := xs.take I.p.nP
    InductTuple P (GroupClass I m.M ls xs D ψ ps (I.Matches (I.p.lps.map Level.param) I.gen.ctx.params))
      D ψ ps (D.carrier ψ ps) := by
  intro D ψ ps
  have ⟨walk, recorded, _⟩ := I.walkData
  have ⟨lift, _⟩ := I.seedData
  have ag : AgreeOn env m.M a.M := T.ha.symm ▸ T.agree
  have ⟨r, op⟩ := I.rootOpening
  conv at op => lhs; arg 1; rw [← I.rootN]
  have self := params_readback (nestRootOk_of_open (ctx := I.gen.ctx) op) []
  have levels : I.gen.ctx.lps = I.p.lps := by rw [I.rootCtx.1]; rfl
  have names : I.gen.ctx.names = I.p.memberNames := by rw [I.rootCtx.1]; rfl
  refine GroupClass.induct T.record.1 (.refl T.record.1 T.params) P T.step ?_
  intro Y space le ih k hk c g args hi j fs hf full
  let i : Fin I.p.members.length := ⟨k, hk⟩
  have hj := hf.1
  rw [I.ctorCount m.M i] at hj
  let l : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
  have ⟨ts, ⟨nds, res, tele, _⟩, tree⟩ := walk i l
  have hm : I.p.memberCtors[i.val]? = some I.p.members[i.val].ctors := by
    rw [BlockShape.memberCtors, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl
  have table := recorded _ _ hm
  rw [names, levels] at table
  have entry := table _ (List.getElem_mem l.isLt) (I.ctor i l).opened _ _ _ _ (by
    have same : ∀ {us}, us = I.p.lps → ∀ e : Expr,
        e.instantiateLevelParams us (I.p.lps.map Level.param) = e := by
      intro us eq; subst us; exact Expr.instantiateLevelParams_self _
    exact (congrArg (nestCrest _ _ _ _) (same (I.ctor i l).levels _)).trans (I.ctor i l).opening) tele
  have visit : ∀ t ∈ ts, Visit I m.M a ls xs P t := fun t ht =>
    T.visit (t := t) (fun u hu => (tree.mono lift) u (inForest ht hu))
  have ⟨hit, name⟩ := g.name hf.1 (cv := I.p.members[i.val].ctors[l.val].1)
    (congrArg (fun x => x.1.name) (I.entry_eq i l))
  have typed := fun X (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X) =>
    I.rootTyped m T.off a (claimsOf (T.inputs ψ)) ag T.params hX i l
  have read := I.rootRead m a ag T.params i l
  have len := congrArg Prod.snd (I.entry_eq i l)
  rw [← len] at tele
  refine T.field (T.rootStack space le ih) tele visit (lift _ entry) ?_ (g.branch hi full) name
    (typed Y space).1 (typed Y space).2 (typed (D.carrier ψ ps) (lfpTuple_mem _ _ _ _)).2 ?_ ?_
  · rw [self]; exact hit
  · rw [(read Y).1]; exact hf.2.1
  rw [(read (D.carrier ψ ps)).1]; exact full.2.1

/-- **The induction field**: `P` holds at every valid call of the generated algebra. -/
theorem all : ∀ z, (I.algebra m.M ls xs).Valid z → P z := by
  refine T.stored.inductionFromTuples m T.off a T.ha b T.hb T.scope T.agree T.fit P ?_
  intro c args hi
  have root := T.root
  cases hc : (I.row c).member with
  | some i => exact (T.stored.rootClassMatch T.scope T.record T.params hc).unpack root
  | none =>
    have ⟨grp, kids, walk, hn, recs⟩ := I.seedData.2 c hc
    let t := PosTree.node [] [] (I.seedKey c) grp kids
    have ht : t ∈ [t] := List.mem_cons_self
    have v := T.visit (t := t) (fun u hu => recs u (inForest ht hu))
    have ⟨D, F⟩ := T.frameOf walk
    have stack := T.rootStack (lfpTuple_mem _ _ _ _) (fun _ _ _ _ _ h => h) root
    have placed := (T.stored.seedPlaced m T.off a T.ha T.scope T.fit).2 c hc
    have data := fun e h => And.intro (placed e h).1 (And.intro (placed e h).2 (placed e h).2)
    have qs := T.stored.seedFit m T.off a T.ha T.cover b T.hb T.heads T.scope T.agree T.fit F
      stack.back hn (fun _ h => (placed _ h).1) hi
    have ⟨g, idx⟩ := T.matchAt F stack data qs (I.seedMatches T.scope c) hn hi
    exact g.unpack (v walk D F _ _ stack data qs qs (T.level g idx))

end VisitData
end ConLeche.Model.IndSig
