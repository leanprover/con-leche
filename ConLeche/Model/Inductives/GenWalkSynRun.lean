module

import ConLeche.Verify.Inductives.PosDeriv
public import ConLeche.Verify.EnvExt.Reads
public import ConLeche.Model.Inductives.GenWalkRec
import ConLeche.Verify.Abstract
import ConLeche.Verify.Shift
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Model.Inductives.GenWalkField
import ConLeche.Model.Env.CanonCrest
public import ConLeche.Model.Inductives.BlockAccSyn
public import ConLeche.Model.Inductives.GenCallData
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.Erase
import ConLeche.Model.Cover
import ConLeche.Model.Inductives.TargetClass
import ConLeche.Verify.Inductives.NestScope

public section

/-!
# The root walk's field outputs, syntactically (task NOTERM, wave B, L5 Gen bulk, phase 4)

What the model-free field reading `GenWalkSyn` (`GenWalkBlkRun.lean`) reads off the positivity
derivation of a root telescope (`posD_teleSynD`, from `posD_fieldSynD`): each walked normal form
is bvar-closed, scoped at its depth and resolves where the field does (the walk's whnf keeping
the three, `hwb`/`hws`/`hwr`), and its kind fixes its shape (`FieldLeaf`): an ordinary field's
normal form names no member and no hole; a container's (`nested`) and a member hole's
(`recursive`/`reflexive`) is a closed telescope over a leaf headed by the container's constant,
resp. the member hole; a frame hole (`inProgress`) needs a frame.
-/

namespace ConLeche.Model

open ConLeche (Env Expr Name Level NestCtx NestHole NestFieldKind PosD PosJ PosTree CheckerOps
  CheckM closeTelescope)

open ConLeche (pureOps)
open ConLeche.Sem (openDomE)
open ConLeche.Verify (Res res_forall res_open res_abstract1)

/-! ## 1. A walked field's syntax, without resolution -/

/-- **Hole-free pieces**: domains and leaf bvar-closed, the domains and the leaf's arguments
naming no member and no hole. -/
@[expose] def HoleFreeD (ctx : NestCtx) (prog : List NestHole) (bs : List Expr) (w : Expr) :
    Prop :=
  (∀ x ∈ bs, x.looseBVarsBounded 0 = true ∧
    x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  w.looseBVarsBounded 0 = true

theorem FieldPath.holeFree {env : Env} {d : Nat} {e w : Expr} {bs : List Expr}
    {ctx : NestCtx} {prog : List NestHole} (hp : FieldPath env d e bs w)
    (hwb : ∀ d e w, (pureOps .verified).whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (he : e.looseBVarsBounded 0 = true)
    (hf : ∀ x ∈ bs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    HoleFreeD ctx prog bs w := by
  induction hp with
  | leaf hw => exact ⟨fun _ hx => (nomatch hx), hwb _ _ _ hw he⟩
  | @pi d e a b bs w hw _ ih =>
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp (hwb _ _ _ hw he)
    have ⟨ht, hw⟩ := ih (ConLeche.looseBVarsBounded_instantiate1 b 0 hb)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    exact ⟨List.forall_mem_cons.mpr ⟨⟨ha, hf _ List.mem_cons_self⟩, ht⟩, hw⟩

section Syn

variable {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}

theorem posD_fieldSynD
    (hwb : ∀ d e w, ops.whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (hws : ∀ d e w, ops.whnf env d e = .ok w → Expr.WScoped d e → Expr.WScoped d w) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .field prog dep _ e k nd => ctx.hiAt prog.length ≤ dep → e.looseBVarsBounded 0 = true →
        Expr.WScoped dep e → nd.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nd ∧
          (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      | _ => True := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro _ hb hw'
    have hwB := hwb _ _ _ hw hb
    have hwW := hws _ _ _ hw hw'
    refine ⟨by split <;> assumption, by split <;> assumption, fun _ => ?_⟩
    split
    · exact hocc
    · rename_i h; simpa using h
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro hhi hbB hbW
    have hwB := hwb _ _ _ hw hbB
    have hwW := hws _ _ _ hw hbW
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hwB
    simp only [Expr.WScoped] at hwW
    have ⟨hnbB, hnbW, hord⟩ := ihb (by omega)
      (ConLeche.looseBVarsBounded_instantiate1 b 0 hwB.2)
      (Expr.WScoped.instantiate1 hwW.1 0 hwW.2)
    have hdep : ¬ (ctx.nP ≤ dep ∧ dep < ctx.hiAt prog.length) := by omega
    refine ⟨?_, by simp only [Expr.WScoped]; exact ⟨hwW.1, ConLeche.WScoped.abstract1 0 hnbW⟩,
      fun hk => ?_⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hwB.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩
    · simp only [Expr.nestOcc, nestOcc_abstract1 hdep, ha, hord hk, Bool.or_self]
  | hole hw _ _ _ _ _ _ =>
    intro _ hb hw'
    exact ⟨hwb _ _ _ hw hb, hws _ _ _ hw hw', fun hk => by split at hk <;> cases hk⟩
  | frameHole hw | contNew hw | contHit hw =>
    intro _ hb hw'
    exact ⟨hwb _ _ _ hw hb, hws _ _ _ hw hw', fun hk => nomatch hk⟩
  | _ => trivial

/-- **A telescope's walk, model-free**: the result bvar-closed, one normal form and one kind per
field, each field's derivation at its depth, its derived nodes the telescope's. -/
theorem posD_teleSynD
    (hwb : ∀ d e w, ops.whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (hws : ∀ d e w, ops.whnf env d e = .ok w → Expr.WScoped d e → Expr.WScoped d w) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .tele prog base nF j cur ks nds res => ctx.hiAt prog.length ≤ base →
        cur.looseBVarsBounded 0 = true → Expr.WScoped (base + j) cur →
        res.looseBVarsBounded 0 = true ∧ nds.length = nF ∧ ks.length = nF ∧
        ∀ i, i < nF → ∃ k nd ts', ks[i]? = some k ∧ nds[i]? = some nd ∧
          nd.looseBVarsBounded 0 = true ∧ Expr.WScoped (base + j + i) nd ∧
          (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
          (openDomE cur (base + j) i).looseBVarsBounded 0 = true ∧
          PosD ops env ctx (.field prog (base + j + i) 0 (openDomE cur (base + j) i) k nd) ts' ∧
          ∀ t ∈ ts', t ∈ ts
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
    | zero => exact ⟨k, nd, ts, rfl, rfl, hF.1, hF.2.1, hF.2.2, hcB.1, ha,
        fun t ht => List.mem_append_left _ ht⟩
    | succ i =>
      have ⟨k', nd', ts'', hk', hnd', hb, hw, ho, he, hf, hts⟩ := hall i (by omega)
      rw [show base + (j + 1) = base + j + 1 by omega] at hw he hf
      rw [show base + j + (i + 1) = base + j + 1 + i by omega]
      exact ⟨k', nd', ts'', hk', hnd', hb, hw, ho, he, hf,
        fun t ht => List.mem_append_right _ (hts t ht)⟩
  | _ => trivial

/-- **The walk keeps resolution** (see the module docstring), the walk's whnf keeping it. -/
theorem posD_res {ops : CheckerOps CheckM} {env : Env}
    (hwr : ∀ d e w, ops.whnf env d e = .ok w → Res env e → Res env w) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .field _ _ _ e _ nd => Res env e → Res env nd
      | .tele _ _ _ _ cur _ nds res => Res env cur → Res env res ∧ ∀ nd ∈ nds, Res env nd
      | _ => True := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro he
    split
    · exact hwr _ _ _ hw he
    · exact he
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro he
    obtain ⟨haR, hbR⟩ := res_forall.mp (hwr _ _ _ hw he)
    exact res_forall.mpr ⟨haR, res_abstract1 dep nb 0 (ihb (res_open haR hbR))⟩
  | @hole prog dep kb e w i ty hw => exact hwr _ _ _ hw
  | @frameHole prog dep kb e w i ty h hw => exact hwr _ _ _ hw
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw => exact hwr _ _ _ hw
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw => exact hwr _ _ _ hw
  | teleNil => exact fun h => ⟨h, fun _ hx => nomatch hx⟩
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb' iha ihb =>
    intro hc
    obtain ⟨haR, hbR⟩ := res_forall.mp hc
    obtain ⟨hres, hnds⟩ := ihb (res_open haR hbR)
    refine ⟨hres, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iha haR
    · exact hnds x hx
  | _ => trivial

end Syn
/-! ## Syntax: occurrences under the substitution, the K.53′ tower's head -/

/-- A term naming no member and no hole in `[lo, hi)`, substituted by variables off the holes,
names no member. -/
theorem nestOcc_substFvars_zero {names : List Name} {lo hi b D : Nat} {s : Nat → Expr}
    (hs : ∀ v, v < b → ¬ (lo ≤ v ∧ v < hi) → (s v).nestOcc names 0 0 = false) :
    ∀ (X : Expr), X.fvarsBelow b → X.nestOcc names lo hi = false →
      (Expr.substFvars b D s X).nestOcc names 0 0 = false := by
  intro X
  induction X with
  | bvar | sort | lit => intro _ _; rfl
  | const n us => intro _ h; exact h
  | fvar i ty _ =>
    intro hb ho
    simp only [Expr.fvarsBelow] at hb
    simp only [Expr.nestOcc, decide_eq_false_iff_not] at ho
    rw [Expr.substFvars_fvar_lt hb]; exact hs i hb ho
  | app f a ihf iha =>
    intro hb ho
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [Expr.substFvars, Expr.nestOcc, ihf hb.1 ho.1, iha hb.2 ho.2, Bool.or_self]
  | lam t bd iht ihb =>
    intro hb ho
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [Expr.substFvars, Expr.nestOcc, iht hb.1 ho.1, ihb hb.2 ho.2, Bool.or_self]
  | forallE t bd iht ihb =>
    intro hb ho
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [Expr.substFvars, Expr.nestOcc, iht hb.1 ho.1, ihb hb.2 ho.2, Bool.or_self]
  | letE t v bd iht ihv ihb =>
    intro hb ho
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [Expr.substFvars, Expr.nestOcc, iht hb.1 ho.1.1, ihv hb.2.1 ho.1.2,
      ihb hb.2.2 ho.2, Bool.or_self]
  | proj sn i e ih => intro hb ho; exact ih hb ho

theorem nestOcc_mkPisOf_of {names : List Name} {lo hi : Nat} :
    ∀ (tele : List Expr) (X : Expr), X.nestOcc names lo hi = true →
      (Expr.mkPisOf tele X).nestOcc names lo hi = true
  | [], _, h => h
  | t :: r, X, h => by
    simp only [Expr.mkPisOf, Expr.nestOcc, nestOcc_mkPisOf_of r X h, Bool.or_true]

theorem nestOcc_mkAppN_of {names : List Name} {lo hi : Nat} :
    ∀ (as : List Expr) (f : Expr), f.nestOcc names lo hi = true →
      (Expr.mkAppN f as).nestOcc names lo hi = true
  | [], _, h => h
  | a :: as, f, h => nestOcc_mkAppN_of as (.app f a) (by simp [Expr.nestOcc, h])

/-- **The head of a field against K.53′'s tower**: a walked field closing a telescope over a
leaf whose substitution is headed by the constant `N` is, against the tower over the class's
inductive `I` that K.53′ makes it, headed by `I = N`. -/
theorem k53_head {b D nPc tele : Nat} {s : Nat → Expr}
    (hsF : ∀ v, v < b → (s v).fvarsBelow D) (hsB : ∀ v, v < b → (s v).looseBVarsBounded 0 = true)
    {bs : List Expr} {w : Expr}
    (hbsB : ∀ x ∈ bs, x.looseBVarsBounded 0 = true) (hwB : w.looseBVarsBounded 0 = true)
    {N : Name} {lps : List Level} {as : List Expr}
    (hσw : Expr.substFvars b D s w = Expr.mkAppN (.const N lps) as)
    {fR W leafR : Expr} {teleR : List Expr} {I : Name} {us' : List Level} {Pw : List Expr}
    (hfR : Expr.ErasedEq fR (Expr.substFvars b D s (closeTelescope bs b w)))
    (hst : W.stripPis tele = some (teleR, leafR))
    (hK : fR.eraseFVarTys = (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc))).eraseFVarTys)
    {xsO : List Expr} {leaf' : Expr} (hop : ConLeche.openPisAtFvars tele W D = some (xsO, leaf')) :
    I = N := by
  obtain ⟨hW, htl⟩ := stripPis_eq_mkPisOf' hst
  subst hW
  have hpa0 : ∀ (as : List Expr), (Expr.mkAppN (.const N lps) as).piArity = 0 :=
    fun as => Expr.piArity_mkAppN as _ rfl
  have hC : Expr.substFvars b D s (closeTelescope bs b w) =
      closeTelescope (bs.map (Expr.substFvars b D s)) D (Expr.substFvars b D s w) := by
    rw [Expr.substFvars_closeTelescope hsF bs b w (Nat.le_refl _), Nat.sub_self, Nat.zero_add]
  rw [hC] at hfR
  have hKE : Expr.ErasedEq (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc)))
      (closeTelescope (bs.map (Expr.substFvars b D s)) D (Expr.substFvars b D s w)) :=
    Expr.ErasedEq.trans (Expr.ErasedEq.symm (Expr.eraseFVarTys_eq_iff.mp hK)) hfR
  have hlen : bs.length = tele := by
    have := Expr.piArity_erasedEq hKE
    rw [Expr.piArity_mkPisOf, Expr.piArity_closeTelescope, hσw, hpa0,
      Expr.piArity_mkAppN _ _ rfl] at this
    simpa [htl] using this.symm
  obtain ⟨xs₂, rest₂, hop₂, hrest, -⟩ := open_of_erasedEq_closeTelescope
    (bs.map (Expr.substFvars b D s)) D (Expr.substFvars b D s w) _
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Expr.looseBVarsBounded_substFvars hsB y 0 (hbsB y hy))
    (Expr.looseBVarsBounded_substFvars hsB w 0 hwB) hKE
  rw [List.length_map, hlen] at hop₂
  obtain ⟨G, hGa, hGc, hr, hop'⟩ := Expr.openPis_mkPisOf_swap tele teleR htl D leafR
    (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc)) xsO leaf' hop
  rw [hop'] at hop₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hop₂
  obtain ⟨rfl, rfl⟩ := hop₂
  rw [hσw, structural_mkAppN hGa, hGc] at hrest
  have hhead := (ConLeche.Model.erasedEq_getApp _ _ hrest).1
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at hhead
  simp only [Expr.getAppFn, Expr.ErasedEq] at hhead
  exact hhead.1

/-! ## Resolution of the root crest -/

theorem constsResolve_replaceFVars {env : Env} {f : Nat → Option Expr}
    (hf : ∀ i y, f i = some y → y.constsResolve env = true) :
    ∀ X : Expr, X.constsResolve env = true → (X.replaceFVars f).constsResolve env = true := by
  intro X
  induction X with
  | fvar i ty _ =>
    intro h
    simp only [Expr.replaceFVars]
    cases hi : f i with
    | none => exact h
    | some y => exact hf i y hi
  | _ => intro h; simp_all [Expr.replaceFVars, Expr.constsResolve]

theorem openPis_fvs_res {env : Env} :
    ∀ (n : Nat) (T : Expr) (d : Nat) (fvs : List Expr) (r : Expr),
      ConLeche.openPisAtFvars n T d = some (fvs, r) → T.constsResolve env = true →
      ∀ x ∈ fvs, ∃ i ty, x = .fvar i ty ∧ ty.constsResolve env = true
  | 0, _, _, fvs, _, h, _, x, hx => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hx; exact nomatch hx
  | n + 1, .forallE dom body, d, fvs, r, h, hT, x, hx => by
    simp only [ConLeche.openPisAtFvars] at h
    obtain ⟨hd, hb⟩ := ConLeche.Verify.res_forall.mp hT
    split at h
    · rename_i fvs' e' hrec
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨d, dom, rfl, hd⟩
      · exact openPis_fvs_res n _ (d + 1) fvs' e' hrec (ConLeche.Verify.res_open hd hb) x hx
    · exact nomatch h
  | n + 1, .bvar _, _, _, _, h, _, _, _ | n + 1, .fvar _ _, _, _, _, h, _, _, _
  | n + 1, .sort _, _, _, _, h, _, _, _ | n + 1, .const _ _, _, _, _, h, _, _, _
  | n + 1, .app _ _, _, _, _, h, _, _, _ | n + 1, .lam _ _, _, _, _, h, _, _, _
  | n + 1, .letE _ _ _, _, _, _, h, _, _, _ | n + 1, .lit _, _, _, _, h, _, _, _
  | n + 1, .proj _ _ _, _, _, _, h, _, _, _ => by simp [ConLeche.openPisAtFvars] at h

/-- **The root crest resolves** where the formers' and the constructor's stored types do. -/
theorem rootCrest_res {env : Env} {p : ConLeche.BlockShape} {c j : Nat} (hk : 0 < p.k)
    (hTres : ∀ ms ∈ p.members, ms.cvT.type.constsResolve env = true)
    (hcres : (blkCtor p c j).1.type.constsResolve env = true)
    (hro : ∃ rest, rootOpen p = some (rootFvs p, rest))
    (hho : ConLeche.nestHoles (rootCtx p env) = some (rootHoles p env))
    (hcr : ConLeche.nestCrest (rootCtx p env).names (p.lps.map .param) (rootFvs p)
      (rootHoles p env) (blkCtor p c j).1.type = some (rootCrest p env c j)) :
    (rootCrest p env c j).constsResolve env = true := by
  obtain ⟨rest, hop⟩ := hro
  have h0 : blkMem p 0 ∈ p.members := by
    simp only [blkMem, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hpar := openPis_fvs_res _ _ _ _ _ hop (hTres _ h0)
  unfold ConLeche.nestCrest at hcr
  obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp hcr
  rw [← hAe]
  refine constsResolve_replaceFVars (fun i y hy => ?_) A (nestCanonCrest_constsResolve hcres hA)
  unfold ConLeche.nestKeyMap at hy
  split at hy
  · obtain ⟨d, ty, rfl, hty⟩ := hpar y (List.mem_of_getElem? hy)
    exact ConLeche.Verify.res_fvar.mpr hty
  · obtain ⟨i', cv, ty, hcv, hty, rfl⟩ := ConLeche.nestHoles_mem hho y (List.mem_of_getElem? hy)
    refine ConLeche.Verify.res_fvar.mpr (constsResolve_instPisWith (fun a ha => ?_) ?_ hty)
    · obtain ⟨d, ty', rfl, h⟩ := hpar a ha
      exact ⟨d, ty', rfl, h⟩
    · have hcvm : cv ∈ p.members.map (·.cvT) := List.mem_of_getElem? hcv
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcvm
      exact hTres ms hms
/-! ## The run's context, table and class matches -/

section Run

open ConLeche (BlockShape NestState ConstantInfo ConstantVal TargetMajor GenRecRun ClassMajorRun
  NestCtxOk SeedOk nestSeedOf pureOps mkFEnv)

variable {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The run's context is the root walk's.** -/
theorem genRun_rootCtx
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out) :
    R.ctx = rootCtx p env₁ ∧ R.holes = rootHoles p env₁ ∧ R.ctx.params = rootFvs p ∧
      ∃ rest, rootOpen p = some (rootFvs p, rest) := by
  obtain ⟨cvTa0, rest, h0, hop, hctx, hh⟩ := ConLeche.genRun_ctx R
  have hb : (blkMem p 0).cvT = cvTa0 := by
    simp only [BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
    obtain ⟨ms, hms, rfl⟩ := h0
    simp only [blkMem, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hms,
      Option.getD_some]
  have hro : rootOpen p = some (R.ctx.params, rest) := by
    simp only [rootOpen, hb, hop]
  have hfv : rootFvs p = R.ctx.params := by
    simp only [rootFvs, hro, Option.map_some, Option.getD_some]
  have hc : R.ctx = rootCtx p env₁ := by
    show R.ctx = p.nestCtx (rootFvs p) env₁.find?
    rw [hfv]; exact hctx
  refine ⟨hc, ?_, hfv.symm, rest, by rw [hro, hfv]⟩
  simp only [rootHoles, ← hc, hh, Option.getD_some]

/-- **The positivity run's table is kept by the class seeds' walk**: every entry recorded at
the root frame is in the run's final table. -/
theorem genRun_pos_sub (hwf : ConLeche.EnvWF env₁)
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
    (hpos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p kinds nfs pos)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (hT : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false)
    (hcl : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs →
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor → ctor.1.type.hasFvar = false)
    (hlpsC : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs →
      ∀ ctor ∈ cs, ctor.1.levelParams = p.lps) :
    ∀ e ∈ pos.ctorNfs.toList, e ∈ R.st.ctorNfs.toList := by
  have hTf : ∀ cv ∈ p.formers, cv.type.hasFvar = false := by
    intro cv hcv
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    exact hT ms hms
  have hwsc : ∀ dep e w, (pureOps .verified).whnf env₁ dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w := fun dep e w hw hws => ConLeche.whnf_WScoped hwf hw hws
  obtain ⟨cvTa0, fvsP, rest, holes, h1, h2, h3, hder⟩ :=
    ConLeche.checkBlockPositivity_deriv hwsc hpos
  have hctx : NestCtxOk (p.nestCtx fvsP env₁.find?) :=
    (ConLeche.nestCtx_ok_of_envWF hwf p fvsP hT).1
  have hparIdx : ∀ i, i < p.nP → ∃ ty, fvsP[i]? = some (.fvar i ty) := by
    intro i hi
    have hl := ConLeche.Verify.openPisAtFvars_length _ h2
    obtain ⟨ty, hty⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _
      (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getElem?_eq_getElem (by omega), hty]; simp⟩
  have hparN : ∀ x ∈ fvsP, Expr.WScoped p.nP x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    have hw := (ConLeche.openPisAtFvars_WScoped p.nP cvTa0.type 0 h2
      (Expr.WScoped.of_not_hasFvar (hTf _ (List.mem_of_getElem?
        (List.head?_eq_getElem?.symm.trans h1))))).1 x hx
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _ hi
    have hilt : i < p.nP := by
      rw [← ConLeche.Verify.openPisAtFvars_length _ h2]; exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨by omega, hw.2⟩
  have hpar : ∀ x ∈ fvsP, Expr.WScoped ((p.nestCtx fvsP env₁.find?).hiAt 0) x :=
    fun x hx => Expr.WScoped.mono (by simp only [ConLeche.NestCtx.hiAt, BlockShape.nestCtx]; omega)
      (hparN x hx)
  have hIpos := (hder hctx hpar hcl hlpsC).2.2
  obtain ⟨cvTa0', fvsP', rest', hcv', hop', hctxR, hholesR⟩ := ConLeche.blockNestCtx_inv R.hctx
  rw [ConLeche.mkFEnv_find?_fun] at hctxR
  rw [h1] at hcv'
  obtain rfl := Option.some.inj hcv'
  rw [h2] at hop'
  obtain ⟨rfl, rfl⟩ : fvsP = fvsP' ∧ rest = rest' := by simpa using hop'
  rw [hctxR, h3] at hholesR
  obtain rfl := Option.some.inj hholesR
  have hst := R.hst
  rw [hctxR] at hst
  -- the classes, checked at the formers' environment
  have hMR : ∀ M ∈ R.Ms₀, ∃ key, Nonempty (ClassMajorRun .verified (mkFEnv env₁)
      p R.ctx.params key M) := by
    intro M hM
    obtain ⟨hl0, hall0⟩ := ConLeche.classMajors_run R.hMs₀
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
    have hil : i < R.keys.length := by
      rw [← hl0]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨M', hM', hC⟩ := hall0 i _ (List.getElem?_eq_getElem hil)
    rw [hi] at hM'
    obtain rfl := Option.some.inj hM'
    exact ⟨_, hC⟩
  rw [hctxR] at hMR
  generalize hctxE : p.nestCtx fvsP env₁.find? = ctx at *
  have hholes := ConLeche.nestHoles_ok hctx
    (fun x hx => by rw [← hctxE] at hx ⊢; exact hparN x hx) h3
  have hlenP : ctx.params.length = ctx.nP := by
    rw [← hctxE]; exact ConLeche.Verify.openPisAtFvars_length _ h2
  have hnP : ctx.nP = p.nP := by rw [← hctxE]; rfl
  have hnames : ctx.names = p.memberNames := by rw [← hctxE]; rfl
  have hok : ∀ s ∈ ConLeche.classSeeds ctx R.holes R.Ms₀, SeedOk ctx s := by
    intro s hs
    obtain ⟨M, hM, hMo, rfl⟩ := mem_classSeeds' hs
    obtain ⟨key, ⟨C⟩⟩ := hMR M hM
    obtain ⟨sI, hfi, hnq, hct, hdsLen, hsc, -, -⟩ := C.outside_of hMo
    have hnm : M.ind ∉ p.memberNames := by
      intro hmem
      have := List.findIdx?_eq_none_iff.mp hfi _ hmem
      simp at this
    rw [targetCtorsOf_mkFEnv,
      ← nestContainer_ctx (ctx := ctx) (fun n => by rw [← hctxE]; rfl)] at hct
    have hds : ∀ x ∈ M.ds, x.fvarsBelow ctx.nP := fun x hx => by
      rw [hnP]; exact ConLeche.Expr.fvarB_le (hsc x hx).2
    have hw := ConLeche.nestSeedOf_ds (I := M.ind) (us := M.lvls) (nPc := M.nPc)
      h3 hlenP hds
    have hW : ∀ x ∈ (nestSeedOf ctx R.holes M.ind M.lvls M.ds M.nPc).1.ds,
        Expr.WScoped (ctx.hiAt 0) x := fun x hx => (hw x hx).2 (fun y hy => (hholes y hy).1)
          (fun y hy => hpar y (by rw [← hctxE] at hy; exact hy))
    have hB := ConLeche.nestSeedOf_closed (I := M.ind) (us := M.lvls) (nPc := M.nPc)
      h3 (fun a ha => by
        rw [← hctxE] at ha
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
        obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _ hi
        exact ⟨_, ty, rfl⟩)
      (fun x hx => ConLeche.Expr.bvarB_le (Nat.le_of_eq (hsc x hx).1))
    refine ⟨by simp only [nestSeedOf]; rw [hnames]; simpa using hnm, hnq, ⟨_, hct⟩,
      by simp [nestSeedOf, hdsLen],
      fun x hx => ⟨fun hs' hh' l hl => ?_, hW x hx⟩, fun x hx => ⟨?_, ?_⟩⟩
    · rw [h3] at hh'
      obtain rfl := Option.some.inj hh'
      exact (hw x hx).1 l hl
    · have := ConLeche.Expr.looseBVarsBounded_iff.mp (hB x hx)
      rw [ConLeche.Expr.bvarB_eq]; omega
    · rw [ConLeche.Expr.fvarB_eq]
      exact ConLeche.Expr.fvarsBelow_iff.mp (ConLeche.Expr.WScoped.fvarsBelow (hW x hx))
  obtain ⟨-, -, ⟨l, hl⟩⟩ := ConLeche.nestSeeds_deriv hctx
    (ConLeche.nestRootOk_of_open (ctx := ctx) (by rw [← hctxE]; exact h2)) hwsc _ _ _ hst hok hIpos
  exact fun e he => by rw [hl]; exact List.mem_append_left _ he

end Run

/-- A successful parameter match pairs the two lists. -/
theorem targetParamsDefEq_length {ops : CheckerOps CheckM} {env : Env} {d : Nat}
    {absM : Expr → Expr} {pfvs : List Expr} :
    ∀ (as bs : List Expr), ConLeche.targetParamsDefEq ops env d absM pfvs as bs = .ok true →
      as.length = bs.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ConLeche.targetParamsDefEq, pure, Except.pure] at h
  | a :: as, b :: bs, h => by
    unfold ConLeche.targetParamsDefEq at h
    dsimp only at h
    split at h
    · split at h
      · simp [targetParamsDefEq_length as bs h]
      · simp only [bind, Except.bind] at h
        split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        rename_i v _
        cases v with
        | true => simp [targetParamsDefEq_length as bs h]
        | false => simp [pure, Except.pure] at h
    · simp [pure, Except.pure] at h

/-- A successful class match pairs the parameters. -/
theorem targetClassMatch_length {ops : CheckerOps CheckM} {env : Env} {p : ConLeche.BlockShape}
    {formerTys pfvs : List Expr} {us lvls : List Level} {ds eds : List Expr}
    (h : ConLeche.targetClassMatch ops env p formerTys pfvs us ds lvls eds = .ok true) :
    ds.length = eds.length := by
  unfold ConLeche.targetClassMatch at h
  split at h
  · exact targetParamsDefEq_length _ _ h
  · exact absurd h (by intro h'; injection h' with h''; exact Bool.noConfusion h'')

end ConLeche.Model
