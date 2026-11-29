module

public import ConLeche.Model.Inductives.GenWalkOutRun
public import ConLeche.Model.Inductives.GenWalkDerKit
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Model.Inductives.ContFrameReadS
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Abstract
import ConLeche.Verify.Shift
import ConLeche.Verify.Cached.Erase

public section

/-!
# A derived node's walked field at a call, model-free (task NOTERM, Gen bulk X8)

The derived-node twin of `GenWalkSynOutS` (`GenWalkOutRun.lean`) and `GenWalkSynS`
(`GenWalkBlkRun.lean`): the SYNTAX of a recursive field of an outside class's constructor at a
node `u` of the walk (a container frame) that the class matches (`NodeMajor`), the piece of the
derived nodes' walk reading `GenWalkDerS` (`GenNodeLandDer.lean`) that needs no model.

* `posD_teleSynD` (with `posD_fieldSynD`) — a telescope walk's fields, model-free and without
  resolution: each walked normal form bvar-closed and scoped at its depth, its kind fixing its
  shape (`FieldSynD`): an ordinary field names no member and no hole; a member hole's
  (`recursive`/`reflexive`) and a frame hole's (`inProgress`) is a closed telescope of
  hole-free domains over the hole applied to hole-free indices (a frame hole at its stack entry,
  full arity); a container's (`nested`) is a closed telescope over the container at a concrete
  instantiation, its parameters scoped below the stack's holes, its indices hole-free, and its
  node (the kid) among the field's derived nodes.
* `GenWalkDerSynS R u` — at a node `u` matching an outside class `c`, for every recursive field
  `r` of `c`'s constructor `j`: the constructor is one of the frame's (`groupCtors`), the frame's
  derivation of its telescope (typed, its nodes `u`'s kids), and one parallel substitution
  `callSubst ctx (u's constructor stack) (the rule's declared fields)` moving the walked field to
  the rule's frame (parameters kept, the earlier fields renamed, every hole to its read-back);
  then one of two shapes:
  - **a hole leaf** (a member hole, an enclosing frame's hole or one of `u`'s own group holes):
    the hole `i`'s read-back is `N.{lv} P`, `N` the callee class's inductive; the generator's
    `ih` binders are the walked domains moved, and — at `P`'s length the callee's parameter
    count, automatic at a member hole — its index arguments are the walked indices moved and the
    callee class matches `lv`, `P` (`ClassMatches`); at one of `u`'s own group holes `N` is the
    group member, `lv` and `P` the key's levels and parameters read back;
  - **a kid** (`nested`): the leaf a container `n.{us}` at its parameter count, `n` the callee's
    inductive, the kid `node stk anc ⟨n, us, params⟩ grp ts'` one of `u`'s kids; the generator's
    pieces are the walked ones moved and the callee matches the kid's key read back.
  The ordinary kind is excluded by K.53′'s member mention.
* `genWalkDerSynS_of` — from the run, as `genWalkSynOutS_of`: the class's constructor is the
  frame's (`groupCtors_memR` at the class's container), its entry recorded (`FrameRec.entry`)
  and matched by the class (`NodeMajor`, `entryDs_readback`), K.53′ there (`genK53_entry`), the
  entry's field the walked one moved (`targetPiDomsWith_close`, `dom_erasedEq_callSubst`; the
  hole images closed, `nestHoleImg_scb` at the stack scoped by `ProgScB.push`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestCtx NestHole NestKey
  NestFieldKind PosD PosJ PosTree PosNodeOk CheckerOps CheckM pureOps BlockShape TargetMajor
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv closeTelescope openPisAtFvars
  targetPiDomsWith ErasedEqs ScB ProgScB)

/-! ## 1. A walked field's syntax, without resolution -/

/-- **Hole-free pieces**: domains and leaf bvar-closed, the domains and the leaf's arguments
naming no member and no hole. -/
@[expose] def HoleFreeD (ctx : NestCtx) (prog : List NestHole) (bs : List Expr) (w : Expr) :
    Prop :=
  (∀ x ∈ bs, x.looseBVarsBounded 0 = true ∧
    x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  w.looseBVarsBounded 0 = true

/-- **What a field's walk gives, model-free** (see the module docstring), at depth `dep` under
the frames `prog`, its derived nodes `ts`. -/
@[expose] def FieldSynD (ctx : NestCtx) (prog : List NestHole) (dep : Nat) (k : NestFieldKind)
    (nd : Expr) (ts : List PosTree) : Prop :=
  nd.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nd ∧
  (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  (∀ t, (k = .recursive t ∨ k = .reflexive t) → ∃ (bs : List Expr) (w ty : Expr),
    nd = closeTelescope bs dep w ∧ w.getAppFn = .fvar (ctx.nP + t) ty ∧
    ctx.nP + t < ctx.hiAt 0 ∧ HoleFreeD ctx prog bs w ∧
    ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  (k = .inProgress → ∃ (bs : List Expr) (w ty : Expr) (i : Nat) (h : NestHole),
    nd = closeTelescope bs dep w ∧ w.getAppFn = .fvar i ty ∧ ctx.hiAt 0 ≤ i ∧
    i < ctx.hiAt prog.length ∧ prog.reverse[i - ctx.hiAt 0]? = some h ∧
    w.getAppArgs.length = h.nIdx ∧ HoleFreeD ctx prog bs w ∧
    ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  (∀ b, k = .nested b → ∃ (bs : List Expr) (w : Expr) (n : Name) (us : List Level) (nPc : Nat)
    (L : List (ConstantVal × Nat)) (nI : Nat) (anc : List NestHole) (grp : List (Name × Expr))
    (ts' : List PosTree),
    nd = closeTelescope bs dep w ∧ w.getAppFn = .const n us ∧ ctx.names.contains n = false ∧
    ConLeche.nestContainer ctx n = some (nPc, L) ∧ w.getAppArgs.length = nPc + nI ∧
    (∀ x ∈ w.getAppArgs.take nPc, Expr.WScoped (ctx.hiAt prog.length) x) ∧
    (∀ x ∈ w.getAppArgs.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
    HoleFreeD ctx prog bs w ∧
    PosTree.node prog anc ⟨n, us, w.getAppArgs.take nPc⟩ grp ts' ∈ ts)

section Syn

variable {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}

theorem HoleFreeD.cons {prog : List NestHole} {bs : List Expr} {w a : Expr}
    (h : HoleFreeD ctx prog bs w) (ha : a.looseBVarsBounded 0 = true)
    (ha' : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    HoleFreeD ctx prog (a :: bs) w := by
  refine ⟨fun x hx => ?_, h.2⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨ha, ha'⟩
  · exact h.1 x hx

/-- **A field's walk, model-free** (`FieldSynD`), from the walk's whnf keeping bvar-closedness
and scoping. -/
theorem posD_fieldSynD
    (hwb : ∀ d e w, ops.whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (hws : ∀ d e w, ops.whnf env d e = .ok w → Expr.WScoped d e → Expr.WScoped d w) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .field prog dep _ e k nd => ctx.hiAt prog.length ≤ dep → e.looseBVarsBounded 0 = true →
        Expr.WScoped dep e → FieldSynD ctx prog dep k nd ts
      | _ => True := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro _ hb hw'
    unfold FieldSynD
    have hwB := hwb _ _ _ hw hb
    have hwW := hws _ _ _ hw hw'
    refine ⟨by split <;> assumption, by split <;> assumption, fun _ => ?_,
      fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk), fun hk => (nomatch hk),
      fun b hk => (nomatch hk)⟩
    split
    · exact hocc
    · rename_i h; simpa using h
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro hhi hbB hbW
    unfold FieldSynD
    have hwB := hwb _ _ _ hw hbB
    have hwW := hws _ _ _ hw hbW
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hwB
    simp only [Expr.WScoped] at hwW
    obtain ⟨hnbB, hnbW, hord, hrec, hprog, hnest⟩ := ihb (by omega)
      (ConLeche.looseBVarsBounded_instantiate1 b 0 hwB.2)
      (Expr.WScoped.instantiate1 hwW.1 0 hwW.2)
    have hdep : ¬ (ctx.nP ≤ dep ∧ dep < ctx.hiAt prog.length) := by omega
    refine ⟨?_, by simp only [Expr.WScoped]; exact ⟨hwW.1, ConLeche.WScoped.abstract1 0 hnbW⟩,
      fun hk => ?_, fun t hk => ?_, fun hk => ?_, fun b' hk => ?_⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hwB.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩
    · simp only [Expr.nestOcc, nestOcc_abstract1 hdep, ha, hord hk, Bool.or_self]
    · obtain ⟨bs, w, ty, rfl, hfn, hlt, hF, hargs⟩ := hrec t hk
      exact ⟨a :: bs, w, ty, rfl, hfn, hlt, hF.cons hwB.1 ha, hargs⟩
    · obtain ⟨bs, w, ty, i, h, rfl, hfn, hlo, hlt, hh, hlen, hF, hargs⟩ := hprog hk
      exact ⟨a :: bs, w, ty, i, h, rfl, hfn, hlo, hlt, hh, hlen, hF.cons hwB.1 ha, hargs⟩
    · obtain ⟨bs, w, n, us, nPc, L, nI, anc, grp, ts', rfl, hfn, hnm, hC, hlen, hds, hidx, hF,
        hmem⟩ := hnest b' hk
      exact ⟨a :: bs, w, n, us, nPc, L, nI, anc, grp, ts', rfl, hfn, hnm, hC, hlen, hds, hidx,
        hF.cons hwB.1 ha, hmem⟩
  | @hole prog dep kb e w i ty hw hocc hfn hlo hhi' hlen hfree =>
    intro _ hb hw'
    unfold FieldSynD
    have hwB := hwb _ _ _ hw hb
    refine ⟨hwB, hws _ _ _ hw hw', fun hk => ?_, fun t hk => ?_, fun hk => ?_, fun b hk => ?_⟩
    · split at hk <;> exact nomatch hk
    · have ht : t = i - ctx.nP := by
        split at hk
        · rcases hk with hk | hk
          · injection hk with hk; exact hk.symm
          · exact nomatch hk
        · rcases hk with hk | hk
          · exact nomatch hk
          · injection hk with hk; exact hk.symm
      subst ht
      exact ⟨[], w, ty, rfl, by rw [hfn]; congr 1; omega, by omega,
        ⟨fun x hx => (nomatch hx), hwB⟩, hfree⟩
    · split at hk <;> exact nomatch hk
    · split at hk <;> exact nomatch hk
  | @frameHole prog dep kb e w i ty h hw hocc hfn hlo hhi' hk hfree har =>
    intro _ hb hw'
    unfold FieldSynD
    have hwB := hwb _ _ _ hw hb
    exact ⟨hwB, hws _ _ _ hw hw', fun hk => (nomatch hk),
      fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk),
      fun _ => ⟨[], w, ty, i, h, rfl, hfn, hlo, hhi', hk, har, ⟨fun x hx => (nomatch hx), hwB⟩,
        hfree⟩, fun b hk => (nomatch hk)⟩
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm hC hlen hquot hidx hds
      hdsw =>
    intro _ hb hw'
    unfold FieldSynD
    have hwB := hwb _ _ _ hw hb
    exact ⟨hwB, hws _ _ _ hw hw', fun hk => (nomatch hk),
      fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk), fun hk => (nomatch hk),
      fun _ _ => ⟨[], w, n, us, nPc, L, nI, prog, grp, ts, rfl, hfn, hnm, hC, hlen, hdsw, hidx,
        ⟨fun x hx => (nomatch hx), hwB⟩, List.mem_cons_self⟩⟩
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm hC hlen hquot hidx hds
      hdsw =>
    intro _ hb hw'
    unfold FieldSynD
    have hwB := hwb _ _ _ hw hb
    exact ⟨hwB, hws _ _ _ hw hw', fun hk => (nomatch hk),
      fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk), fun hk => (nomatch hk),
      fun _ _ => ⟨[], w, n, us, nPc, L, nI, [], grp, ts, rfl, hfn, hnm, hC, hlen,
        fun x hx => (hdsw x hx).mono (by simp only [NestCtx.hiAt]; omega), hidx,
        ⟨fun x hx => (nomatch hx), hwB⟩, List.mem_cons_self⟩⟩
  | _ => trivial

/-- **A telescope's walk, model-free**: the result bvar-closed, one normal form and one kind per
field, each field's `FieldSynD` at its depth, its derived nodes the telescope's. -/
theorem posD_teleSynD
    (hwb : ∀ d e w, ops.whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (hws : ∀ d e w, ops.whnf env d e = .ok w → Expr.WScoped d e → Expr.WScoped d w) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .tele prog base nF j cur ks nds res => ctx.hiAt prog.length ≤ base →
        cur.looseBVarsBounded 0 = true → Expr.WScoped (base + j) cur →
        res.looseBVarsBounded 0 = true ∧ nds.length = nF ∧ ks.length = nF ∧
        ∀ i, i < nF → ∃ k nd ts', ks[i]? = some k ∧ nds[i]? = some nd ∧
          FieldSynD ctx prog (base + j + i) k nd ts' ∧ ∀ t ∈ ts', t ∈ ts
      | _ => True := by
  intro J ts h
  induction h with
  | teleNil =>
    intro _ hb _
    exact ⟨hb, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb' _ ihb =>
    intro hhi hcB hcW
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hcB
    simp only [Expr.WScoped] at hcW
    have hF := posD_fieldSynD hwb hws ha (by omega) hcB.1 hcW.1
    obtain ⟨hresB, hlen, hklen, hall⟩ := ihb hhi
      (ConLeche.looseBVarsBounded_instantiate1 b 0 hcB.2)
      (by rw [show base + (j + 1) = base + j + 1 by omega]
          exact Expr.WScoped.instantiate1 hcW.1 0 hcW.2)
    refine ⟨hresB, by simp [hlen], by simp [hklen], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨k, nd, ts, rfl, rfl, by simpa using hF, fun t ht => List.mem_append_left _ ht⟩
    | succ i =>
      obtain ⟨k', nd', ts'', hk', hnd', hF', hts⟩ := hall i (by omega)
      exact ⟨k', nd', ts'', by simpa using hk', by simpa using hnd',
        by rw [show base + j + (i + 1) = base + (j + 1) + i by omega]; exact hF',
        fun t ht => List.mem_append_right _ (hts t ht)⟩
  | _ => trivial

/-- **A frame's group, instantiated** (the `frame` rule's `hinst`). -/
theorem posD_frame_inst : ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts →
    match J with
    | .frame prog us ds grp => ∀ q ∈ grp, ∃ nI, ConLeche.nestInstType (m := CheckM) ctx ops env
        (ctx.hiAt prog.length) ⟨q.1, us, ds⟩ = .ok (nI, q.2)
    | _ => True := by
  intro J ts h
  cases h with
  | frame _ _ _ _ hinst => exact hinst
  | _ => trivial

end Syn

/-! ## 2. The reading at a derived node -/

/-- A node's constructors' frame stack: its group's holes on top of its own frame stack. -/
@[expose] def derStk (ctx : NestCtx) (u : PosTree) : List NestHole :=
  (ConLeche.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp).reverse ++ u.anc

/-- A node's constructors' depth: the first field's variable. -/
@[expose] def derHi (ctx : NestCtx) (u : PosTree) : Nat :=
  ctx.hiAt u.anc.length + u.grp.length

/-- **The one substitution at a derived node's call**: the walk's variables below the field
moved to the rule's frame (`callSubst` at the constructors' frame stack and the rule's declared
fields of the class's constructor `j`). -/
@[expose] def derSubst {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (u : PosTree) (c j : Nat) : Nat → Expr :=
  callSubst R.ctx (derStk R.ctx u) (genFvs R.g (genCtorAt R.g R.rd c j))

/-- **The model-free reading of a call at a derived node** (see the module docstring): at a
node `u` matching the outside class `c`, every recursive field `r` of `c`'s constructor `j`
(callee class `Mt`), the frame's derivation of the constructor's telescope, the substitution's
facts, and the field's shape: a hole leaf or a kid. -/
@[expose] def GenWalkDerSynS {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (u : PosTree) : Prop :=
  ∀ c, c < out.length → NodeMajor envC p (p.formers.map (·.type)) R.ctx (genCi R.g R.rd c) u →
  ∀ j (l : Nat) (r : Nat × Nat × Nat), (genCtorAt R.g R.rd c j).recs[l]? = some r →
  ∃ (ctor : ConstantVal × Nat) (ctors : List (ConstantVal × Nat)) (crest : Expr)
    (ks : List NestFieldKind) (nds : List Expr) (cur : Expr) (ts : List PosTree) (ty : Expr)
    (sv : Level) (fvs : List Expr) (res : Expr) (xsO : List Expr) (leaf' : Expr),
    (genCi R.g R.rd c).ctors[j]? = some ctor ∧ (genCtorAt R.g R.rd c j).nF = ctor.2 ∧
    ConLeche.groupCtors R.ctx u.key.ds.length (u.grp.map (·.1)) = some ctors ∧ ctor ∈ ctors ∧
    ConLeche.nestCrest (u.grp.map (·.1)) u.key.lvls u.key.ds
      (ConLeche.grpHoles (R.ctx.hiAt u.anc.length) u.grp)
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams u.key.lvls) = some crest ∧
    (pureOps .verified).inferType env₁ (derHi R.ctx u) crest = .ok ty ∧
    (pureOps .verified).ensureSort env₁ (derHi R.ctx u) ty = .ok sv ∧
    PosD (pureOps .verified) env₁ R.ctx
      (.tele (derStk R.ctx u) (derHi R.ctx u) ctor.2 0 crest ks nds cur) ts ∧
    (∀ t ∈ ts, t ∈ u.kids) ∧
    r.1 < ctor.2 ∧ r.1 < nds.length ∧
    genRecIdx R.rd r.2.1 < out.length ∧ genClsOf R.rd (genRecIdx R.rd r.2.1) = r.2.1 ∧
    openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD R.g.pre.length =
      some (fvs, res) ∧ genFvs R.g (genCtorAt R.g R.rd c j) = fvs ∧
    openPisAtFvars r.2.2 (genW R.g (genCtorAt R.g R.rd c j) r.1)
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (xsO, leaf') ∧
    -- the substitution
    (∀ v, v < derHi R.ctx u + r.1 →
      (derSubst R u c j v).fvarsBelow (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) ∧
        (derSubst R u c j v).looseBVarsBounded 0 = true) ∧
    (∀ v, v < R.ctx.nP → ∃ ty, derSubst R u c j v = .fvar v ty) ∧
    (∀ i', i' < r.1 →
      ∃ ty, derSubst R u c j (derHi R.ctx u + i') = .fvar (R.g.pre.length + i') ty) ∧
    (∀ v, R.ctx.nP ≤ v → v < derHi R.ctx u →
      ConLeche.nestHoleImg R.ctx (derStk R.ctx u) v = some (derSubst R u c j v)) ∧
    ( -- a hole leaf
      (∃ (bs : List Expr) (w ty : Expr) (i : Nat) (N : Name) (lv : List Level) (P : List Expr),
        nds[r.1]? = some (closeTelescope bs (derHi R.ctx u + r.1) w) ∧ w.getAppFn = .fvar i ty ∧
        R.ctx.nP ≤ i ∧ i < derHi R.ctx u ∧ HoleFreeD R.ctx (derStk R.ctx u) bs w ∧
        (∀ x ∈ w.getAppArgs,
          x.nestOcc R.ctx.names R.ctx.nP (R.ctx.hiAt (derStk R.ctx u).length) = false) ∧
        derSubst R u c j i = Expr.mkAppN (.const N lv) P ∧
        N = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∧
        (i < R.ctx.hiAt 0 → ∃ t, i = R.ctx.nP + t ∧
          (ks[r.1]? = some (.recursive t) ∨ ks[r.1]? = some (.reflexive t)) ∧
          N = R.ctx.names.getD t .anonymous ∧ lv = R.ctx.lps.map .param ∧ P = R.ctx.params ∧
          P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc) ∧
        (R.ctx.hiAt 0 ≤ i → ks[r.1]? = some .inProgress ∧ ∃ h : NestHole,
          (derStk R.ctx u).reverse[i - R.ctx.hiAt 0]? = some h ∧ w.getAppArgs.length = h.nIdx ∧
          N = h.key.cname ∧ lv = h.key.lvls) ∧
        (R.ctx.hiAt u.anc.length ≤ i →
          N = (u.grp.getD (i - R.ctx.hiAt u.anc.length) default).1 ∧ lv = u.key.lvls ∧
          P = u.key.ds.map (nodeRb R.ctx u.occ)) ∧
        (P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc →
          bs.length = r.2.2 ∧
          ErasedEqs (xsO.map Expr.fvarTypeD) (bs.map (Expr.substFvars (derHi R.ctx u + r.1)
            (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) (derSubst R u c j))) ∧
          ErasedEqs (leaf'.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc)
            (w.getAppArgs.map (Expr.substFvars (derHi R.ctx u + r.1)
              (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) (derSubst R u c j))) ∧
          ClassMatches envC p (p.formers.map (·.type)) (genCi R.g R.rd (genRecIdx R.rd r.2.1))
            lv P)) ∨
      -- a kid
      (∃ (b : Bool) (bs : List Expr) (w : Expr) (n : Name) (us : List Level) (nI : Nat)
        (anc : List NestHole) (grp : List (Name × Expr)) (ts' : List PosTree),
        ks[r.1]? = some (.nested b) ∧
        nds[r.1]? = some (closeTelescope bs (derHi R.ctx u + r.1) w) ∧
        w.getAppFn = .const n us ∧ n = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∧
        (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none ∧
        R.ctx.names.contains n = false ∧
        ConLeche.nestContainer R.ctx n = some ((genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc,
          (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ctors) ∧
        w.getAppArgs.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc + nI ∧
        (∀ x ∈ w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc,
          Expr.WScoped (R.ctx.hiAt (derStk R.ctx u).length) x) ∧
        (∀ x ∈ w.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc,
          x.nestOcc R.ctx.names R.ctx.nP (R.ctx.hiAt (derStk R.ctx u).length) = false) ∧
        HoleFreeD R.ctx (derStk R.ctx u) bs w ∧
        PosTree.node (derStk R.ctx u) anc
          ⟨n, us, w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc⟩ grp ts'
          ∈ u.kids ∧
        bs.length = r.2.2 ∧
        ErasedEqs (xsO.map Expr.fvarTypeD) (bs.map (Expr.substFvars (derHi R.ctx u + r.1)
          (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) (derSubst R u c j))) ∧
        ErasedEqs (leaf'.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc)
          ((w.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc).map
            (Expr.substFvars (derHi R.ctx u + r.1)
              (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) (derSubst R u c j))) ∧
        ClassMatches envC p (p.formers.map (·.type)) (genCi R.g R.rd (genRecIdx R.rd r.2.1)) us
          ((w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc).map
            (nodeRb R.ctx (derStk R.ctx u)))))

end ConLeche.Model
