module

public import ConLeche.Model.Inductives.GenWalkOutRun
public import ConLeche.Model.Inductives.GenWalkDerKit
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Verify.Inductives.NestPosOut
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.GenNodeFamFit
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

The derived-node twin of `GenWalkSynOut` (`GenWalkOutRun.lean`) and `GenWalkSyn`
(`GenWalkBlkRun.lean`): the SYNTAX of a recursive field of an outside class's constructor at a
node `u` of the walk (a container frame) that the class matches (`NodeMajor`), the piece of the
derived nodes' walk reading `GenWalkDer` (`GenNodeLandDer.lean`) that needs no model.

* `posD_teleSynD` (with `posD_fieldSynD`) — a telescope walk's fields, model-free and without
  resolution: each walked normal form bvar-closed and scoped at its depth, its kind fixing its
  shape (`FieldSynD`): an ordinary field names no member and no hole; a member hole's
  (`recursive`/`reflexive`) and a frame hole's (`inProgress`) is a closed telescope of
  hole-free domains over the hole applied to hole-free indices (a frame hole at its stack entry,
  full arity); a container's (`nested`) is a closed telescope over the container at a concrete
  instantiation, its parameters scoped below the stack's holes, its indices hole-free, and its
  node (the kid) among the field's derived nodes.
* `GenWalkDerSyn R u` — at a node `u` matching an outside class `c`, for every recursive field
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
@[expose] def GenWalkDerSyn {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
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

section Run

open ConLeche (NestCtorNf ClassMajorRun ClassCtorRun)

/-- **The model-free reading of the calls at a derived node** (`GenWalkDerSyn`, see the module
docstring), from the run: the formers' environment well formed (`hwf`, the walk's whnf keeping
bvar-closedness and scoping), the generator and the table scoped (`hg`, `hTbl`, as at
`genWalkSynS_of`), the walk's context closed (`hcO`, `hcB`) with scoped canonical parameters
(`hpar`), every outside class's constructors its container's at the walk's context (`hcont`,
`targetCtorsOf` at the constructors' environment read at the walk's), and the node a walk node
(`hok`) with a scoped stack (`hsc`) and its frame recorded in the run's table (`hrec`). -/
theorem genWalkDerSynS_of {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (hwf : ConLeche.EnvWF env₁)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, ScB p.nP e.ty)
    (hcO : ConLeche.NestCtxOk R.ctx) (hcB : ConLeche.NestCtxB R.ctx)
    (hpar : ∀ x ∈ R.ctx.params, ScB R.ctx.nP x)
    (hcont : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      ConLeche.nestContainer R.ctx (genCi R.g R.rd c).ind =
        some ((genCi R.g R.rd c).nPc, (genCi R.g R.rd c).ctors))
    {u : PosTree} (hok : PosNodeOk (pureOps .verified) env₁ R.ctx u)
    (hsc : ProgScB R.ctx u.occ)
    (hrec : ConLeche.FrameRec (pureOps .verified) env₁ R.ctx R.st.ctorNfs.toList u.anc
      u.key.lvls u.key.ds u.grp) :
    GenWalkDerSyn R u := by
  intro c hc hNM j l r hr
  have hwb : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true :=
    fun d e w hw he => ConLeche.whnf_looseBVars hwf hw he
  have hws : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w → Expr.WScoped d e →
      Expr.WScoped d w := fun d e w hw he => ConLeche.whnf_WScoped hwf hw he
  -- the recursor's class and constructor
  obtain ⟨-, cls₀, cvG₀, rhss₀, M₀', nfs₀, -, hcl₀, -, -, hMs₀, ho₀, -, -, -⟩ := genOut_cls R hc
  obtain ⟨hlenC, hallC⟩ := ConLeche.classesCtors_run R.stage.hctors
  obtain ⟨xs₀, hxs₀, hco₀⟩ := hallC cls₀ _ hMs₀
  obtain ⟨hxl₀, -⟩ := ConLeche.classCtorsOf_run hco₀
  have hgc₀ : genCtorAt R.g R.rd c j = xs₀.getD j default := by
    simp only [genCtorAt, genClsOf, GenRecRun.g, GenStageRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl₀, Option.getD_some, hxs₀]
  have hrm : r ∈ (genCtorAt R.g R.rd c j).recs := List.mem_of_getElem? hr
  have hj : j < ((out.getD c default).2.1).ctors.length := by
    have hMeq : (out.getD c default).2.1 = { M₀' with nfs := nfs₀ } := by
      simp [List.getD_eq_getElem?_getD, ho₀]
    rw [hMeq]
    refine Nat.lt_of_not_le fun hge => ?_
    rw [hgc₀, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hxl₀]; exact hge)] at hrm
    exact nomatch hrm
  obtain ⟨cls, M₀, nfs', ctor, x, gen, hcl, -, -, hMs, hMeq, ⟨CM⟩, hnfs, hctor, hxj, hgx, ⟨Rc⟩,
    hgen⟩ := genCtor_at R (by simpa [ConLeche.tgtRs] using hc) hj
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs' } := by
    simp only [genCi, genClsOf, GenRecRun.g, GenStageRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD, hcl,
      Option.getD_some, hMs]
  have hcont₀ := hcont c hc hNM.1
  rw [hci] at hNM hcont₀
  obtain ⟨hMo, hIg, hCMu⟩ := hNM
  rw [hgx] at hr hrm
  -- the recursive field `i` and its callee class
  obtain ⟨hiF, hkx⟩ := ClassCtor.recs_kind hrm
  have hnF : x.nF = ctor.2 := congrArg ClassCtor.nF Rc.hx
  obtain ⟨-, fvs, res, ws, ihs, -, -, hop, hws', -, -, hihs⟩ := classGenRule_spec hgen
  obtain ⟨xsI, idxI, rname, -, -, hpart, hrname, -⟩ := hihs l r hr
  have hlG : R.stage.cvGs.length ≤ R.rd.recCls.length :=
    Nat.le_of_eq (by rw [genRun_recCls_length R, (genRun_lengths R).2])
  have hlo : R.stage.cvGs.length = out.length := by
    rw [(genRun_lengths R).2, (genRun_lengths R).1]
  obtain ⟨hrcT, hltT⟩ := genRecIdx_spec hrname hlG
  rw [hlo] at hltT
  obtain ⟨-, clsT, -, -, M₀t, nfst, -, hclT, -, -, hMsT, -, -, ⟨CMt⟩, -⟩ := genOut_cls R hltT
  rw [hrcT] at hclT; obtain rfl := Option.some.inj hclT
  have hciT : genCi R.g R.rd (genRecIdx R.rd r.2.1) = { M₀t with nfs := nfst } := by
    simp only [genCi, genClsOf, GenRecRun.g, GenStageRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hrcT, Option.getD_some, hMsT]
  have hMsT' : R.stage.Ms.getD r.2.1 default = { M₀t with nfs := nfst } := by
    rw [List.getD_eq_getElem?_getD, hMsT, Option.getD_some]
  -- the run's context
  obtain ⟨hctxR, -, hparR, hroR⟩ := genRun_rootCtx R
  obtain ⟨restR, hopR0⟩ := hroR
  have hlenP : (rootFvs p).length = p.nP := by
    simp only [rootOpen] at hopR0; exact ConLeche.Verify.openPisAtFvars_length _ hopR0
  have hnP : R.ctx.nP = p.nP := by rw [hctxR]; rfl
  have hnames : R.ctx.names = p.memberNames := by rw [hctxR]; rfl
  -- the frame, its constructor and the constructor's telescope
  have hok' := hok
  obtain ⟨hfrD, -, -, -, hdsS, hcase⟩ := hok'
  obtain ⟨ctors, hgc, hallC'⟩ := posD_ctors_typed hfrD
  have hctorIn : ctor ∈ ctors := groupCtors_memR hgc hIg hcont₀ ctor (List.mem_of_getElem? hctor)
  obtain ⟨crest, ks, nds, cur, ts, ty, sv, hcr, hty, hsort, htele, hts⟩ := hallC' ctor hctorIn
  -- the stack and the crest, scoped
  have hanc : ProgScB R.ctx u.anc ∧ ∀ x ∈ u.key.ds, ScB (R.ctx.hiAt u.anc.length) x := by
    rcases hcase with ⟨heq, -⟩ | ⟨h0, h2⟩
    · rw [heq]
      exact ⟨hsc, fun x hx => ⟨(hdsS x hx).1,
        ConLeche.Expr.bvarB_le (by rw [(hdsS x hx).2]; exact Nat.zero_le _)⟩⟩
    · rw [h0]
      exact ⟨trivial, fun x hx =>
        ⟨(h2 x hx).2, ConLeche.Expr.bvarB_le (by rw [(hdsS x hx).2]; exact Nat.zero_le _)⟩⟩
  have hscS : ProgScB R.ctx (derStk R.ctx u) := by
    refine ProgScB.push hanc.1 hanc.2 _ fun h hh => ?_
    rw [List.mem_reverse] at hh
    simp only [ConLeche.grpNews, List.mem_map] at hh
    obtain ⟨q, -, rfl⟩ := hh
    rfl
  have hSl : (derStk R.ctx u).length = u.grp.length + u.anc.length := by
    simp [derStk, ConLeche.grpNews]
  have hSTK : R.ctx.hiAt (derStk R.ctx u).length = derHi R.ctx u := by
    simp only [derHi, NestCtx.hiAt, hSl]; omega
  have hgrpS : ∀ q ∈ u.grp, ScB (R.ctx.hiAt u.anc.length) q.2 := by
    intro q hq
    obtain ⟨⟨nI, h⟩, -⟩ := posD_frame_inst hfrD q hq
    exact ConLeche.nestInstType_scb hcO hcB hws hwb h hanc.2
  have hctyS : ScB 0 (ctor.1.type.instantiateLevelParams ctor.1.levelParams u.key.lvls) := by
    have h0 := ConLeche.nestContainer_scb hcO hcB hcont₀ ctor (List.mem_of_getElem? hctor)
    refine ScB.of_closed ?_ ?_ 0
    · rw [ConLeche.Expr.hasFvar_instantiateLevelParams]; exact (ScB.closed h0).1
    · rw [ConLeche.Expr.looseBVarsBounded_instantiateLevelParams]; exact h0.2
  have hcrS : ScB (derHi R.ctx u) crest := by
    refine ScB.of_nestCrest hctyS (by simp [ConLeche.grpHoles]) (fun a ha => ?_) hcr
    rcases List.mem_append.mp ha with ha | ha
    · exact (hanc.2 a ha).mono (by simp only [derHi]; omega)
    · obtain ⟨i, hi', rfl⟩ := mem_grpHoles ha
      exact ScB.fvar (by simp only [derHi]; omega)
        ((hgrpS _ (List.getElem_mem hi')).mono (by omega))
  obtain ⟨hcurB, hndl, hksl, hallF⟩ := posD_teleSynD hwb hws htele (Nat.le_of_eq hSTK) hcrS.2
    (by simpa [derHi] using hcrS.1)
  have hi : r.1 < ctor.2 := by rw [← hnF]; exact hiF
  obtain ⟨k, nd, tsF, hk, hnd, hFS, htsF⟩ := hallF r.1 hi
  change FieldSynD R.ctx (derStk R.ctx u) (derHi R.ctx u + r.1) k nd tsF at hFS
  have hndsB : ∀ y ∈ nds, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨_k, nd', _ts, _hk, hnd', hF', _⟩ := hallF q (by rw [← hndl]; exact hq)
    rw [List.getElem?_eq_getElem hq] at hnd'
    obtain rfl := Option.some.inj hnd'
    exact hF'.1
  -- the entry, recorded and matched
  have hent := ConLeche.FrameRec.entry hrec hgc hctorIn hcr htele
  unfold ConLeche.nestCtorNf at hent
  rw [entryDs_readback hok] at hent
  have hK53 := genK53_entry R hg hTbl Rc hMs hnfs hctor hxj hkx hop hent rfl hCMu
  obtain ⟨ws', teleR, leafR, I, us, us', Pw, fR, hws'', hst, hlf, hI, hfR, hKer, hment, hCMt,
    hPwB⟩ := hK53
  rw [hws'] at hws''; obtain rfl := Option.some.inj hws''
  rw [hMsT'] at hI hKer hCMt
  -- the entry's field is the walked field moved
  have hfvsF : ∀ y ∈ fvs, ∃ q ty, y = .fvar q ty := by
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q y hq
    exact ⟨_, ty, rfl⟩
  have hfl : fvs.length = x.nF := ConLeche.Verify.openPisAtFvars_length _ hop
  have himgS := (ConLeche.nestHoleImg_scb hpar (derStk R.ctx u) hscS).1
  obtain ⟨doms, hdoms, hfR'⟩ : ∃ doms, targetPiDomsWith fvs
      ((closeTelescope nds (derHi R.ctx u) cur).replaceFVars
        (ConLeche.nestHoleImg R.ctx (derStk R.ctx u))) = some doms ∧ doms[r.1]? = some fR := by
    cases hd : targetPiDomsWith fvs ((closeTelescope nds (derHi R.ctx u) cur).replaceFVars
        (ConLeche.nestHoleImg R.ctx (derStk R.ctx u))) with
    | none => simp only [derHi, derStk] at hd; simp only [hd, Option.getD_none] at hfR
              exact nomatch hfR
    | some doms => simp only [derHi, derStk] at hd; simp only [hd, Option.getD_some] at hfR
                   exact ⟨doms, rfl, hfR⟩
  obtain ⟨nd', hnd', hfRe⟩ := ConLeche.targetPiDomsWith_close nds _ cur _ fvs doms
    (fun v hv => ConLeche.nestHoleImg_ge (by rw [hSTK]; exact hv))
    (fun v y hy => (himgS v y hy).2)
    (fun y hy => by obtain ⟨q, ty, rfl⟩ := hfvsF y hy; rfl) hndsB hcurB
    (by omega) hdoms r.1 fR hfR'
  rw [hnd] at hnd'; obtain rfl := Option.some.inj hnd'
  have hndF : nd.fvarsBelow (R.ctx.hiAt (derStk R.ctx u).length + r.1) := by
    rw [hSTK]; exact hFS.2.1.fvarsBelow
  have hEq := dom_erasedEq_callSubst (ctx := R.ctx) (prog := derStk R.ctx u)
    (B := R.g.pre.length + x.nF) (fvsF := fvs) (show r.1 ≤ fvs.length by omega) hndF
  rw [hSTK, ← hfRe] at hEq
  have hgF : genFvs R.g (genCtorAt R.g R.rd c j) = fvs := by
    simp only [genFvs, hgx, hop, Option.map_some, Option.getD_some]
  have hsdef : derSubst R u c j = callSubst R.ctx (derStk R.ctx u) fvs := by
    simp only [derSubst, hgF]
  rw [← hsdef] at hEq
  -- the substitution
  have hpl : R.g.pre.length = p.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hfvI : ∀ q, q < fvs.length → ∃ ty, fvs[q]? = some (.fvar (R.g.pre.length + q) ty) := by
    intro q hq
    obtain ⟨ty, hty⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q _
      (List.getElem?_eq_getElem hq)
    exact ⟨ty, by rw [List.getElem?_eq_getElem hq, hty]⟩
  have hsv : ∀ v, v < derHi R.ctx u + r.1 →
      (v < R.ctx.nP ∧ derSubst R u c j v = .fvar v (.sort .zero)) ∨
      (R.ctx.nP ≤ v ∧ v < derHi R.ctx u ∧
        ConLeche.nestHoleImg R.ctx (derStk R.ctx u) v = some (derSubst R u c j v)) ∨
      (derHi R.ctx u ≤ v ∧ ∃ ty,
        derSubst R u c j v = .fvar (R.g.pre.length + (v - derHi R.ctx u)) ty) := by
    intro v hv
    rw [hsdef]
    unfold ConLeche.Model.callSubst
    by_cases h1 : v < R.ctx.nP
    · exact Or.inl ⟨h1, by rw [ite_eq_left h1]⟩
    · rw [ite_eq_right h1]
      by_cases h2 : v < R.ctx.hiAt (derStk R.ctx u).length
      · refine Or.inr (Or.inl ⟨by omega, by rw [← hSTK]; exact h2, ?_⟩)
        rw [ite_eq_left h2]
        obtain ⟨e, he⟩ := ConLeche.nestHoleImg_hole (Nat.le_of_not_lt h1) h2
        rw [he, Option.getD_some]
      · refine Or.inr (Or.inr ⟨by rw [← hSTK]; omega, ?_⟩)
        rw [ite_eq_right h2, hSTK]
        obtain ⟨ty, hty⟩ := hfvI (v - derHi R.ctx u) (by omega)
        exact ⟨ty, by rw [hty, Option.getD_some]⟩
  have hnPD : R.ctx.nP ≤ R.g.pre.length := by rw [hnP, hpl]; omega
  have hsF : ∀ v, v < derHi R.ctx u + r.1 →
      (derSubst R u c j v).fvarsBelow (R.g.pre.length + x.nF) ∧
        (derSubst R u c j v).looseBVarsBounded 0 = true := by
    intro v hv
    rcases hsv v hv with ⟨h1, h2⟩ | ⟨-, -, h2⟩ | ⟨h1, ty, h2⟩
    · rw [h2]; exact ⟨show v < _ by omega, rfl⟩
    · have := himgS v _ h2
      exact ⟨ConLeche.Expr.fvarsBelow_mono (by omega) this.1.fvarsBelow, this.2⟩
    · rw [h2]; exact ⟨show _ < _ by omega, rfl⟩
  have hsF' : ∀ v, v < derHi R.ctx u + r.1 →
      (derSubst R u c j v).fvarsBelow (R.g.pre.length + x.nF) := fun v hv => (hsF v hv).1
  have hsB' : ∀ v, v < derHi R.ctx u + r.1 → (derSubst R u c j v).looseBVarsBounded 0 = true :=
    fun v hv => (hsF v hv).2
  have hopW : ∃ xsO leaf', ConLeche.openPisAtFvars r.2.2 (ws.getD r.1 default)
      (R.g.pre.length + x.nF) = some (xsO, leaf') := by
    unfold ConLeche.ClassGen.ihParts at hpart
    obtain ⟨⟨xsO, leaf'⟩, h1, -⟩ := Option.bind_eq_some_iff.mp hpart
    exact ⟨xsO, leaf', h1⟩
  obtain ⟨xsO, leaf', hopW⟩ := hopW
  have hgW : genW R.g (genCtorAt R.g R.rd c j) r.1 = ws.getD r.1 default := by
    simp only [genW, genFvs, hgx, hop, hws', Option.map_some, Option.getD_some]
  have hciN : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc = M₀t.nPc := by rw [hciT]
  have hHi0 : R.ctx.hiAt 0 ≤ R.ctx.hiAt u.anc.length := by simp only [NestCtx.hiAt]; omega
  have hHi1 : R.ctx.hiAt u.anc.length ≤ derHi R.ctx u := by simp only [derHi]; omega
  have hNP0 : R.ctx.nP ≤ R.ctx.hiAt 0 := by simp only [NestCtx.hiAt]; omega
  have hdsT : M₀t.ds.length = M₀t.nPc := by
    cases hmt : M₀t.member with
    | none => obtain ⟨-, -, -, -, h, -⟩ := CMt.outside_of hmt; exact h
    | some t' =>
      obtain ⟨-, -, -, hds, hnPc, hpf, -⟩ := CMt.member_of hmt
      rw [hds, hnPc, hparR, List.length_take, hlenP, Nat.min_self]
  have hPwL : Pw.length = M₀t.nPc := by
    rw [← targetClassMatch_length hCMt]; exact hdsT
  have hKer' : fR.eraseFVarTys = (Expr.mkPisOf teleR (Expr.mkAppN (.const I us')
      (Pw ++ leafR.getAppArgs.drop M₀t.nPc))).eraseFVarTys := hKer
  -- a hole leaf, in general
  have hHole : ∀ (bs : List Expr) (w ty : Expr) (i : Nat) (N : Name) (lv : List Level)
      (P : List Expr), nd = closeTelescope bs (derHi R.ctx u + r.1) w → w.getAppFn = .fvar i ty →
      i < derHi R.ctx u → HoleFreeD R.ctx (derStk R.ctx u) bs w →
      derSubst R u c j i = Expr.mkAppN (.const N lv) P →
      N = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∧
      (P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc →
        bs.length = r.2.2 ∧
        ErasedEqs (xsO.map Expr.fvarTypeD) (bs.map (Expr.substFvars (derHi R.ctx u + r.1)
          (R.g.pre.length + x.nF) (derSubst R u c j))) ∧
        ErasedEqs (leaf'.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc)
          (w.getAppArgs.map (Expr.substFvars (derHi R.ctx u + r.1)
            (R.g.pre.length + x.nF) (derSubst R u c j))) ∧
        ClassMatches envC p (p.formers.map (·.type)) (genCi R.g R.rd (genRecIdx R.rd r.2.1))
          lv P) := by
    intro bs w ty i N lv P hnde hfn hlt hF hsi
    subst hnde
    have hσw : Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF)
        (derSubst R u c j) w = Expr.mkAppN (.const N lv) (P ++ w.getAppArgs.map
          (Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF) (derSubst R u c j))) := by
      conv => lhs; rw [← Expr.mkAppN_getApp w]
      rw [substFvars_mkAppN', hfn, Expr.substFvars_fvar_lt (by omega), hsi, mkAppN_mkAppN']
    have hbsB : ∀ y ∈ bs, y.looseBVarsBounded 0 = true := fun y hy => (hF.1 y hy).1
    have hIN := k53_head hsF' hsB' hbsB hF.2 hσw hEq hst hKer hopW
    refine ⟨by rw [hciT, ← hIN]; exact hI, fun hPl => ?_⟩
    rw [hciN] at hPl ⊢
    obtain ⟨hlenB, -, hus, hxE, hidx, hPwE⟩ := walkField_synC hsF' hsB' hbsB hF.2 hσw hPl hEq
      hst hlf hKer' hPwL hopW
    refine ⟨hlenB, hxE, hidx, ?_⟩
    unfold ClassMatches
    rw [hciT]
    have h := hCMt
    rw [hus, targetClassMatch_congr (hPwE hPwB)] at h
    exact h
  have hgF' : genFvs R.g x = fvs := by rw [← hgx]; exact hgF
  have hgW' : genW R.g x r.1 = ws.getD r.1 default := by rw [← hgx]; exact hgW
  rw [hgx, hgF', hgW']
  refine ⟨ctor, ctors, crest, ks, nds, cur, ts, ty, sv, fvs, res, xsO, leaf',
    by rw [hci]; exact hctor, hnF, hgc, hctorIn, hcr, hty, hsort, htele, hts, hi,
    by rw [hndl]; exact hi, hltT,
    by simp only [genClsOf, List.getD_eq_getElem?_getD, hrcT, Option.getD_some],
    hop, rfl, hopW, hsF, fun v hv => ?_, fun i' hi' => ?_, fun v hv1 hv2 => ?_, ?_⟩
  · rcases hsv v (by omega) with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨_, h2⟩
    · omega
    · omega
  · rcases hsv (derHi R.ctx u + i') (by omega) with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, ty, h2⟩
    · omega
    · omega
    · exact ⟨ty, by rw [h2, Nat.add_sub_cancel_left]⟩
  · rcases hsv v (by omega) with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨h1, -⟩
    · omega
    · exact h2
    · omega
  -- the kind
  obtain ⟨-, hndW, hord, hrec, hprog, hnest⟩ := hFS
  cases k with
  | ordinary =>
    exfalso
    have h0 := nestOcc_substFvars_zero (lo := R.ctx.nP)
      (hi := R.ctx.hiAt (derStk R.ctx u).length) (D := R.g.pre.length + x.nF)
      (s := derSubst R u c j) (names := R.ctx.names) (fun v hv hnh => by
        rcases hsv v hv with ⟨-, h2⟩ | ⟨h1, h1', -⟩ | ⟨-, ty, h2⟩
        · rw [h2]; simp [Expr.nestOcc]
        · exact absurd ⟨h1, by rw [hSTK]; exact h1'⟩ hnh
        · rw [h2]; simp [Expr.nestOcc]) nd hndW.fvarsBelow (hord rfl)
    have h1 := erasedEq_nestOcc (names := R.ctx.names) (lo := 0) (hi := 0) _ _ hEq
    have h2 := erasedEq_nestOcc (names := R.ctx.names) (lo := 0) (hi := 0) _ _
      (Expr.eraseFVarTys_eq_iff.mp hKer)
    rw [← hnames] at hment
    rw [h0, h2, nestOcc_mkPisOf_of _ _ (by rw [← mkAppN_mkAppN']; exact nestOcc_mkAppN_of _ _ hment)]
      at h1
    exact Bool.noConfusion h1
  | recursive t | reflexive t =>
    obtain ⟨bs, w, ty, rfl, hfn, hlt, hF, hargs⟩ := hrec t (by simp)
    -- the member hole's read-back
    have himg : ConLeche.nestHoleImg R.ctx (derStk R.ctx u) (R.ctx.nP + t) =
        some (Expr.mkAppN (.const (R.ctx.names.getD t .anonymous) (R.ctx.lps.map .param))
          R.ctx.params) := by
      have h := ConLeche.nestHoleImg_suffix (ctx := R.ctx) (derStk R.ctx u) [] (v := R.ctx.nP + t)
        (by simpa using hlt)
      rw [List.append_nil] at h
      rw [h]
      simp only [ConLeche.nestHoleImg]
      rw [ite_eq_left ⟨by omega, hlt⟩, Nat.add_sub_cancel_left]
    have hSi : derSubst R u c j (R.ctx.nP + t) =
        Expr.mkAppN (.const (R.ctx.names.getD t .anonymous) (R.ctx.lps.map .param))
          R.ctx.params := by
      rcases hsv (R.ctx.nP + t) (by omega) with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨h1, -⟩
      · omega
      · rw [himg] at h2; exact (Option.some.inj h2).symm
      · omega
    obtain ⟨hN, hcond⟩ := hHole bs w ty _ _ _ _ rfl hfn (by omega) hF hSi
    -- the callee is the member's class
    have htl : t < R.ctx.names.length := by simp only [NestCtx.hiAt] at hlt; omega
    have hmemN : R.ctx.names.getD t .anonymous ∈ p.memberNames := by
      rw [← hnames, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some]
      exact List.getElem_mem htl
    have hPl : R.ctx.params.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by
      rw [hciN]
      cases hmt : M₀t.member with
      | none =>
        exfalso
        obtain ⟨-, hfiT, -⟩ := CMt.outside_of hmt
        have hN' : R.ctx.names.getD t .anonymous = M₀t.ind := by rw [hN, hciT]
        have := List.findIdx?_eq_none_iff.mp hfiT _ (hN' ▸ hmemN)
        simp at this
      | some t' =>
        obtain ⟨-, -, -, -, hnPc, -, -⟩ := CMt.member_of hmt
        rw [hnPc, hparR, hlenP]
    refine Or.inl ⟨bs, w, ty, R.ctx.nP + t, _, _, _, hnd, hfn, by omega, by omega, hF, hargs, hSi,
      hN, fun _ => ⟨t, rfl, ?_, rfl, rfl, rfl, hPl⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega), hcond⟩
    first | exact Or.inl hk | exact Or.inr hk
  | inProgress =>
    obtain ⟨bs, w, ty, i, h, rfl, hfn, hlo, hlt, hh, hlen, hF, hargs⟩ := hprog rfl
    have hiE : R.ctx.hiAt (i - R.ctx.hiAt 0) = i := by simp only [NestCtx.hiAt] at hlo ⊢; omega
    have himg := ConLeche.nestHoleImg_frame (ctx := R.ctx) hh
    rw [hiE] at himg
    have hSi : derSubst R u c j i = Expr.mkAppN (.const h.key.cname h.key.lvls)
        (h.key.ds.map (·.replaceFVars (ConLeche.nestHoleImg R.ctx
          ((derStk R.ctx u).drop ((derStk R.ctx u).length - (i - R.ctx.hiAt 0)))))) := by
      rcases hsv i (by rw [← hSTK]; omega) with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨h1, -⟩
      · omega
      · rw [himg] at h2; exact (Option.some.inj h2).symm
      · rw [← hSTK] at h1; omega
    obtain ⟨hN, hcond⟩ := hHole bs w ty _ _ _ _ rfl hfn (by rw [← hSTK]; exact hlt) hF hSi
    refine Or.inl ⟨bs, w, ty, i, _, _, _, hnd, hfn, by omega, by rw [← hSTK]; exact hlt, hF,
      hargs, hSi, hN, fun h' => absurd hlo (by omega), fun _ => ⟨hk, h, hh, hlen, rfl, rfl⟩,
      fun hgi => ?_, hcond⟩
    -- one of the node's own group holes
    have hgl : i - R.ctx.hiAt u.anc.length < u.grp.length := by
      rw [hSTK] at hlt; simp only [derHi] at hlt; omega
    have hj : i - R.ctx.hiAt 0 = u.anc.length + (i - R.ctx.hiAt u.anc.length) := by
      simp only [NestCtx.hiAt] at hgi ⊢; omega
    have hrev : (derStk R.ctx u).reverse = u.anc.reverse ++
        ConLeche.grpNews u.key.lvls u.key.ds (R.ctx.hiAt u.anc.length) u.grp := by
      simp [derStk]
    rw [hrev, hj, List.getElem?_append_right (by simp), List.length_reverse,
      Nat.add_sub_cancel_left] at hh
    simp only [ConLeche.grpNews, List.getElem?_map, List.getElem?_eq_getElem hgl,
      Option.map_some, Option.some.injEq] at hh
    subst hh
    refine ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl], rfl, ?_⟩
    have hdrop : (derStk R.ctx u).drop ((derStk R.ctx u).length - (i - R.ctx.hiAt 0)) =
        (ConLeche.grpNews u.key.lvls u.key.ds (R.ctx.hiAt u.anc.length) u.grp).reverse.drop
          (u.grp.length - (i - R.ctx.hiAt u.anc.length)) ++ u.anc := by
      rw [hSl, hj, show u.grp.length + u.anc.length - (u.anc.length +
        (i - R.ctx.hiAt u.anc.length)) = u.grp.length - (i - R.ctx.hiAt u.anc.length) by omega]
      simp only [derStk]
      exact List.drop_append_of_le_length (by simp [ConLeche.grpNews])
    rw [hdrop]
    exact entryDs_readback hok _
  | nested b =>
    obtain ⟨bs, w, n, us₀, nPcF, L, nI, anc, grp, ts', rfl, hfn, hnm', hC, hlen, hdsw, hidxF, hF,
      hmem⟩ := hnest b rfl
    have hbsB : ∀ y ∈ bs, y.looseBVarsBounded 0 = true := fun y hy => (hF.1 y hy).1
    have hσw0 : Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF) (derSubst R u c j) w =
        Expr.mkAppN (.const n us₀) (w.getAppArgs.map
          (Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF) (derSubst R u c j))) := by
      conv => lhs; rw [← Expr.mkAppN_getApp w]
      rw [substFvars_mkAppN', hfn]; rfl
    have hIn0 := k53_head hsF' hsB' hbsB hF.2 hσw0 hEq hst hKer hopW
    have hnInd : n = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind := by
      rw [hciT, ← hIn0]; exact hI
    -- the callee is an outside class
    have hmo : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none := by
      rw [hciT]
      show M₀t.member = none
      cases hmt : M₀t.member with
      | none => rfl
      | some t' =>
        exfalso
        obtain ⟨hfiT, -⟩ := CMt.member_of hmt
        obtain ⟨hlt', hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfiT
        simp only [beq_iff_eq] at hget
        have hn : n = M₀t.ind := by rw [hnInd, hciT]
        rw [hnames, hn, ← hget] at hnm'
        exact Bool.noConfusion ((List.contains_iff_mem.mpr (List.getElem_mem hlt')).symm.trans hnm')
    have hcT := hcont _ hltT hmo
    rw [← hnInd, hC] at hcT
    obtain ⟨rfl, rfl⟩ : nPcF = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc ∧
        L = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ctors := by simpa using hcT
    have hle : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc ≤ w.getAppArgs.length := by omega
    rw [hciN] at hle hdsw hidxF hmem hlen ⊢
    have hσw : Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF) (derSubst R u c j) w =
        Expr.mkAppN (.const n us₀)
          ((w.getAppArgs.take M₀t.nPc).map
              (Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF) (derSubst R u c j)) ++
            (w.getAppArgs.drop M₀t.nPc).map
              (Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF)
                (derSubst R u c j))) := by
      rw [hσw0, ← List.map_append, List.take_append_drop]
    obtain ⟨hlenB, -, hus, hxE, hidx, hPwE⟩ := walkField_synC hsF' hsB' hbsB hF.2 hσw
      (by rw [List.length_map, List.length_take, Nat.min_eq_left hle]) hEq hst hlf hKer' hPwL hopW
    -- K.53′'s parameters are the kid's key read back
    have hrb : ErasedEqs ((w.getAppArgs.take M₀t.nPc).map
        (Expr.substFvars (derHi R.ctx u + r.1) (R.g.pre.length + x.nF) (derSubst R u c j)))
        ((w.getAppArgs.take M₀t.nPc).map (nodeRb R.ctx (derStk R.ctx u))) := by
      refine erasedEqs_mapF _ fun y hy => ?_
      rw [hsdef]
      exact (readback_erasedEq_substFvars (by rw [hSTK]; omega)
        (hdsw y hy).fvarsBelow).symm
    refine Or.inr ⟨b, bs, w, n, us₀, nI, anc, grp, ts', hk, hnd, hfn, hnInd, hmo, hnm',
      by rw [hC, hciN], hlen, hdsw, hidxF, hF,
      hts _ (htsF _ hmem), hlenB, hxE, hidx, ?_⟩
    unfold ClassMatches
    rw [hciT]
    have h := hCMt
    rw [hus, targetClassMatch_congr (erasedEqs_trans (hPwE hPwB) hrb)] at h
    exact h

end Run

end ConLeche.Model
