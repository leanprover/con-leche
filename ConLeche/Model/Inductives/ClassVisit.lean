module

public import ConLeche.Model.Inductives.ClassCrest
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Verify.Inductives.PosDerivFun
import ConLeche.Verify.Inductives.GenNodeFacts

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS TeleEq)
open ConLeche (Env Expr Name Level NestCtx NestHole PosTree PosNodeOk ProgScB NestCtorNf pureOps ρ₀)
open ConLeche.Verify (Res StoredFacts)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
  {D : LfpDatum V} {σ τ : Nat → V} {ts : List PosTree}
  {tbl : List NestCtorNf} {ihd : Nat → Nat → List V → List (GenIh V)}

structure Derivation (J : ClassCalls V) (m : EnvModel V env)
    (tbl : List NestCtorNf) (ihd : Nat → Nat → List V → List (GenIh V)) : Prop where
  facts : StoredFacts env
  cov : ContCover m J.ctx
  keys : J.Keys m
  trace : J.Trace tbl ihd
  ok : J.C.Ok J.M J.K
  step : ClassStep J.C J.K ihd J.xs J.P

theorem Derivation.nested (A : J.Derivation m tbl ihd)
    (S : J.Stack prog σ τ) (sc : ProgScB J.ctx prog)
    (F : FrameAt m J.ctx prog us ds grp D) (sel : J.Selected D)
    (walk : ConLeche.PosD (pureOps .verified) env J.ctx (.frame prog us ds grp) ts)
    (recF : ConLeche.FrameRec (pureOps .verified) env J.ctx tbl prog us ds grp)
    (kids : ∀ t ∈ ts, (∀ x ∈ t.key.ds, Res env x) → J.Visit m t)
    (args : ∀ x ∈ ds, Res env x)
    (hs : ∀ x ∈ ds, FvarsOk m.M J.ψ σ x ∧ WellDenoted m.M J.ψ σ ρ₀ x)
    (ht : ∀ x ∈ ds, FvarsOk m.M J.ψ τ x ∧ WellDenoted m.M J.ψ τ ρ₀ x)
    (ks : FitsS (D.params (keyLv D J.ψ us)) (keyVals m.M J.ψ ds σ))
    (kt : FitsS (D.params (keyLv D J.ψ us)) (keyVals m.M J.ψ ds τ))
    {Y : Nat → V} (hY : InTupleSpace (D.w (keyLv D J.ψ us)) D.N
      (D.idx (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ)) Y)
    (le : TupleLe D.N (D.idx (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ))
      Y (D.carrier (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ)))
    (ih : ClassStep.Holds J.C J.K J.xs J.P (J.AtGroup prog us ds grp) Y)
    {c : Nat} (hc : c < J.K) (live : J.C.Live J.xs c) (atc : J.AtGroup prog us ds grp c)
    {i : V} (hi : i ∈ˢ J.C.Is J.xs c) {j : Nat} {fs : List V}
    (hf : D.HFits (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ) Y i (J.C.m c) j fs)
    (full : J.C.fit J.xs c i j fs) :
    ∀ q ∈ ihd c j fs, ∀ bs, FitsS q.tele bs →
      InTup J.K (J.C.Is J.xs) (J.C.Cr J.xs) (q.t, J.C.tupOf q.t (q.is bs), q.x bs) →
      J.P q.t (J.C.tupOf q.t (q.is bs)) (q.x bs) := by
  have ⟨hd, hv, hp⟩ := (A.keys.instanceAt S sc F sel (fun x hx => (ht x hx).1)).identify c hc live atc
  have hg := (sel.identify c hc ((F.grp_iff _).mp atc.1)).2.1
  rw [TgtCls.Is_of live, hd, hv, hp] at hi
  have st := A.keys.push S sc F sel hs ht ks kt hY le ih hg hi
  have ⟨cs, group, cw⟩ := posD_walk.{w} walk
  have block := F.cov.block D F.hD
  have ⟨nP, L, cont, len, ctor⟩ := block.ctors _ hg
  have hj : j < L.length := by rw [len]; exact hf.1
  have ⟨_, find⟩ := ctor j hj
  rw [block.nP _ hg nP L cont] at find
  have mem := groupCtors_memR group ((F.grp_iff _).mpr (F.member_mem hg)) cont _ (List.getElem_mem hj)
  have ⟨crest, kinds, nds, cur, us', ty, sv, hcst, hty, hsort, deriv, tw, child⟩ := cw _ mem
  have entry := recF.entry group mem hcst deriv
  have wf := m.wf.consts _ (ConLeche.Env.find?_mem find)
  have res := crestRes args (groupRes A.facts F args) (ConLeche.Verify.res_inst _ _ wf.2.2.1) hcst
  have ⟨fr, dom⟩ := F.crestDom A.keys.off S.extension.rel
    (fun v h => h.elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ ht))
    (by rw [Expr.hasFvar_instantiateLevelParams]; exact wf.1)
    (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact wf.2.2.2.1) hcst hty hsort
  have ⟨nf, strip, _, read⟩ := F.crestRead J.ψ hg hf.1 find hcst
  have fl : fs.length = D.nF (J.C.m c) j := hf.2.1.length_eq
  rw [TgtCls.fit, hd, hv, hp] at full
  rw [nf] at strip tw
  have sc' := sc.push (fun x hx => ⟨(F.key x hx).2.1, (F.key x hx).1⟩)
    (ConLeche.grpNews us ds (J.ctx.hiAt prog.length) grp).reverse (by
      intro h hh
      simp only [List.mem_reverse, ConLeche.grpNews, List.mem_map] at hh
      obtain ⟨_, _, rfl⟩ := hh
      rfl)
  refine A.trace.constructor (nds := nds) (ks := kinds) (cur := cur) A.keys st sc' hc
    (by rw [TgtCls.nCt, hd]; exact hf.1)
    (by rw [hd]; exact fl) entry ?_ ?_ ?_ ?_ ?_ res (preserves A.facts)
    (fun t ht => kids t (child t ht)) dom ?_
  · rw [hd]; exact ConLeche.Env.find?_name find
  · unfold ConLeche.nestCtorNf
    change J.Matches c us (readArgs _ _ _)
    rw [readArgs_append _ _ (fun x hx => (F.key x hx).2.1.fvarsBelow)]
    exact atc.2
  · rw [hiAt_frame']; rfl
  · rw [hiAt_frame', fl]; exact tw
  · rw [hiAt_frame']; exact fr
  intro l hl
  rw [hiAt_frame']
  have lt : l < D.nF (J.C.m c) j := fl ▸ hl
  let P := frDom m J.ψ J.ctx prog us ds grp D (fun u v => (u = σ ∨ u = τ) ∧ (v = σ ∨ v = τ))
  have ⟨cs, mem⟩ := chain strip fr.1.fvarsBelow (P := P)
    ⟨σ, τ, _, ⟨⟨.inl rfl, .inr rfl⟩, ks, kt⟩, ⟨Y, hY, rfl⟩, rfl⟩
    ((TeleEq.fitsS_iff (read σ Y ks hY)).mp hf.2.1) l lt
  have hy : InTupleSpace (D.w (keyLv D J.ψ us)) D.N (D.idx (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ))
      (D.carrier (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ)) := lfpTuple_mem _ _ _ _
  refine ⟨cs, ?_, mem⟩
  exact (chain strip fr.1.fvarsBelow (P := P)
    ⟨τ, σ, _, ⟨⟨.inr rfl, .inl rfl⟩, kt, ks⟩, ⟨_, hy, rfl⟩, rfl⟩
    ((TeleEq.fitsS_iff (read τ _ kt hy)).mp full.2.1) l lt).1


theorem Derivation.visit (A : J.Derivation m tbl ihd) {t : PosTree}
    (ok : PosNodeOk (pureOps .verified) env J.ctx t)
    (sc : ProgScB J.ctx t.occ)
    (record : ∀ u ∈ t.nodes, ConLeche.FrameRec (pureOps .verified) env J.ctx tbl
      u.anc u.key.lvls u.key.ds u.grp) (res : ∀ x ∈ t.key.ds, Res env x) :
    J.Visit m t := by
  intro σ τ S pl
  have ⟨σ', τ', st, sc', args, place, vs, vt, argsEq⟩ := S.adapt ok sc pl
  have ⟨D, F, sel⟩ := A.keys.frame A.cov ok.1 args
  have I := A.keys.instanceAt st sc' F sel (fun x hx => (place x hx).2)
  refine ⟨D, F, sel, ?_⟩
  have eq : J.AtGroup t.occ t.key.lvls t.key.ds t.grp =
      J.AtGroup t.anc t.key.lvls t.key.ds t.grp := by
    funext c
    unfold AtGroup
    rw [argsEq]
  rw [eq, ← vs, ← vt]
  refine ⟨I, fun ks c hc live atc => ?_⟩
  have ⟨hd, hv, hp⟩ := I.identify c hc live atc
  have kt := live.2
  rw [hd, hv, hp] at kt
  have hs := frameGraded F A.keys.off (fun x hx => (place x hx).1)
  have ht := frameGraded F A.keys.off (fun x hx => (place x hx).2)
  have cl := A.ok.cl c hc
  rw [hd] at cl
  have R := F.restriction A.keys.off ok.1 st.extension hs ht ks kt
  refine ClassStep.induce A.step cl I R ?_ A.ok c hc live atc
  intro Y hY le ih b hb lb ab i hi j fs hf full
  refine A.nested st sc' F sel ok.1 (record t (PosTree.mem_nodes.mpr (.inl rfl))) ?_
    res hs ht ks kt hY le ih hb lb ab hi hf full
  intro k hk rk
  exact A.visit (ConLeche.posD_nodes ok.1 k (PosTree.mem_forest_of_mem hk))
    (ok.kid_progScB sc k hk) (fun u hu => record u (PosTree.mem_nodes.mpr
      (.inr (PosTree.mem_forest_iff.mpr ⟨k, hk, hu⟩)))) rk
termination_by t.height
decreasing_by exact PosTree.height_kid hk

end ConLeche.Model.ClassCalls
