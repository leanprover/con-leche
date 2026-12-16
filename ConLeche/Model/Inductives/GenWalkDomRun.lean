module

public import ConLeche.Model.Inductives.GenWalkField
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Inductives.BlockCtors

public section

/-!
# The walked field read at the rule's frame is the clause's field domain (task NOTERM, Gen bulk)

`walkField_dom` — one recursive field of a member constructor, at a hole tuple and fitting
fields: the datum's field set (the crest's opened domain, `rootField_read`) is `piTele` of the
generator's `ih` binders opened at the rule's frame of member `t`'s hole applied to the `ih`'s
index arguments (`walkPieces_read` along `walkField_syn`), and those index arguments fit the
member's index telescope along every fit of the binders (the walked leaf is a graded type at the
crest's frame: a spine of the hole value `lamTele` that is not the point).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level NestFieldKind PosD PosTree pureOps ρ₀ ErasedEqs
  closeTelescope openPisAtFvars)

universe w

variable {V : Type w} [SetTheory V]

private theorem defFrame_setFs_apply' {k : Nat} :
    ∀ (n : Nat) {σ : (Fin k → V) → Nat → V} (i : Nat) {As : (Fin k → V) → List V},
      DefFrame k σ → DefList k n As → DefFrame k fun env => setFs (σ env) i (As env)
  | 0, _, _, As, hσ, hAs => ⟨fun l => (hσ.slot l).congr fun env => by
    rw [List.eq_nil_of_length_eq_zero (hAs.length env), setFs_nil]⟩
  | n + 1, σ, i, As, hσ, hAs => by
    let As' : (Fin k → V) → List V := fun env => (As env).tail
    have hAs' : DefList k n As' :=
      ⟨fun env => by have := hAs.length env; cases h : As env <;> simp_all [As'],
       fun l hl => (hAs.getD (l + 1) (Nat.succ_lt_succ hl)).congr fun env => by
         have := hAs.length env; cases h : As env with
         | nil => simp [h] at this | cons _ _ => simp [As', h]⟩
    have h0 := hAs.getD 0 (Nat.zero_lt_succ n)
    have hstep := defFrame_setFs_apply' n (i + 1) (DefFrame.setF_apply i hσ h0) hAs'
    exact ⟨fun l => (hstep.slot l).congr fun env => by
      have := hAs.length env
      cases h : As env with
      | nil => simp [h] at this
      | cons a as => simp [As', h, setFs_cons]⟩

theorem hasListFun_walkDom {M : Name → List Nat → V} {φ : Name → Nat} (f : V) (σ : Nat → V)
    (n D : Nat) (args : List Expr) :
    ConLeche.SetTheory.Tower.HasListFun n fun as =>
      appList f (args.map (eval M φ (setFs σ D as) ρ₀)) :=
  ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hAs =>
    DefFun.appList_apply (DefFun.const f)
      (DefList.map args fun x _ =>
        DefFun.eval_frame M φ x (defFrame_setFs_apply' n D (DefFrame.const σ) hAs)
          DefFrame.ρ₀_const)

/-- **One recursive field read at the rule's frame** (see the module docstring). -/
theorem walkField_dom {M₁ M : Name → List Nat → V} {p : ConLeche.BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) (hred : RedSound M₁ ψ env₁)
    (hd : d.nP + d.k = (rootCtx p env₁).hiAt 0) (hnP : (rootCtx p env₁).nP = d.nP)
    (hM : AgreeOff env₁ (rootCtx p env₁).names M₁ M)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (d.nF c j) 0 (rootCrest p env₁ c j) ks nds cur) ts)
    (hfr : Frame ((rootCtx p env₁).hiAt 0) (rootCrest p env₁ c j))
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true)
    {X : Nat → V} (hX : InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X) {fs : List V}
    (hfs : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs) {i t : Nat}
    (hi : i < d.nF c j) (hin : i < nds.length)
    (hk : ks[i]? = some (.recursive t) ∨ ks[i]? = some (.reflexive t))
    (hnI : t < d.k → (rootCtx p env₁).nIdxs.getD t 0 = d.nIdx t)
    (hres : RNF env₁ nds[i])
    -- the rule's frame and the substitution
    {D : Nat} {s : Nat → Expr} {σR : Nat → V}
    (hsF : ∀ v, v < d.nP + d.k + i → (s v).fvarsBelow D)
    (hsB : ∀ v, v < d.nP + d.k + i → (s v).looseBVarsBounded 0 = true)
    (hσ : ∀ l, l < d.nP + d.k + i → ¬ (d.nP ≤ l ∧ l < d.nP + d.k) →
      eval M ψ σR ρ₀ (s l) = blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i) l)
    {N : Name} {lps : List Level} {params : List Expr} {nPc : Nat}
    (hsh : s (d.nP + t) = Expr.mkAppN (.const N lps) params) (hpl : params.length = nPc)
    -- the root entry's field and K.53′ at it
    {fR W leafR : Expr} {teleR : List Expr} {I : Name} {us us' : List Level} {Pw : List Expr}
    {tele : Nat}
    (hfR : Expr.ErasedEq fR (Expr.substFvars (d.nP + d.k + i) D s nds[i]))
    (hstW : W.stripPis tele = some (teleR, leafR)) (hlf : leafR.getAppFn = .const I us)
    (hK : fR.eraseFVarTys = (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc))).eraseFVarTys)
    (hPw : Pw.length = nPc)
    {xsO : List Expr} {leaf' : Expr} (hop : openPisAtFvars tele W D = some (xsO, leaf')) :
    I = N ∧ t < d.k ∧
      teleNth (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) i (fs.take i) =
        piTele (openTele M ψ ρ₀ σR D (xsO.map Expr.fvarTypeD)) (fun as =>
          appList ((d.toLfp.holes ψ ps X).getD t empty)
            ((leaf'.getAppArgs.drop nPc).map (eval M ψ (setFs σR D as) ρ₀)))
          (DefTeleS.openTele_apply M ψ (xsO.map Expr.fvarTypeD) D DefFrame.ρ₀_const
            (DefFrame.const σR))
          (hasListFun_walkDom ((d.toLfp.holes ψ ps X).getD t empty) σR
            (xsO.map Expr.fvarTypeD).length D (leaf'.getAppArgs.drop nPc)) ∧
      ∀ as, FitsS (openTele M ψ ρ₀ σR D (xsO.map Expr.fvarTypeD)) as →
        FitsS (d.ids t ψ ps) ((leaf'.getAppArgs.drop nPc).map (eval M ψ (setFs σR D as) ρ₀)) := by
  obtain ⟨bs, w, ty, hnd, hfn, hlt, hlen, hFs, hFw, -, hfree, hbs, hval, hwd⟩ :=
    rootField_read h hred hd htele hfr hst hX hfs hi hin hk
  rw [hnP] at hfn hlt hfree hbs hval
  have htk : t < d.k := by omega
  rw [hnd] at hres hfR
  obtain ⟨hresB, hresW⟩ := RNF.closeTelescope bs _ w hres
  obtain ⟨hlenB, hIN, hxE, hidx⟩ := walkField_syn hsF hsB (by omega : d.nP + t < d.nP + d.k + i)
    hfn (fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      exact (hFs m hm).2.1) hFw.2.1 hsh hpl hfR hstW hlf hK hPw hop
  have hxl : xsO.length = bs.length := by
    rw [ConLeche.Verify.openPisAtFvars_length _ hop, hlenB]
  have hrd := walkPieces_read hM hsF hsB (lo := d.nP) (hi := d.nP + d.k) hσ hFs hFw
    (fun x hx => ⟨by rw [hd]; exact hbs x hx, hresB x hx⟩)
    (fun x hx => ⟨by rw [hd]; exact hfree x hx,
      ((RNF.mkAppN _ _).mp (by rw [Expr.mkAppN_getApp]; exact hresW)).2 x hx⟩) hxl hxE hidx
  obtain ⟨hT, hI⟩ := hrd
  have hσc : blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i) (d.nP + t) =
      (d.toLfp.holes ψ ps X).getD t empty := by
    rw [blockFrame_hole (by omega) (by omega), Nat.add_sub_cancel_left]
  refine ⟨hIN, htk, ?_, fun as hfit => ?_⟩
  · rw [hval, piTele_of_heq (hBm := hasListFun_walkDom _ _ _ _ _) (by simp [hxl]) hT.symm]
    refine piTele_congr _ fun as hfit => ?_
    rw [hσc, hI as (by rw [hfit.length_eq, List.length_map, hxl])]
  · have hfit' := (FitsS_of_heq (by simp [hxl]) hT as).mp hfit
    have hw := hwd as hfit'
    rw [← Expr.mkAppN_getApp w, hfn] at hw
    obtain ⟨hwd', hty'⟩ := hw
    obtain ⟨-, -, hsp⟩ := (WD_mkAppN_iff _ _).mp hwd'
    rw [eval_mkAppN_appList] at hty'
    rw [eval_fvar, setFs_lt as (by omega), hσc,
      LfpDatum.holes_getD (show t < d.toLfp.k from htk)] at hsp hty'
    rw [hI as hfit'.length_eq]
    exact fitsS_of_appList_lamTele _ _ _ (by rw [List.length_map, hlen, hnI htk]) hsp
      hty'.ne_pt

end ConLeche.Model
