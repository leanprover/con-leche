module

public import ConLeche.Model.Inductives.GenFitWire
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Rules.Bridge
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Deep
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Env.CanonCrest

public section

/-!
# An outside class's rule parameters fit its constructor, by inference (task NOTERM, L5 Gen
bulk, FamParsDef lane)

`genRun_fit1_out` — `GenFit1` (the rule's parameters fit the constructor's parameter binders)
at a rule whose class is outside the block: the old `GenRecFit1.genFit1_core` on values.  The
minor premise of the rule's constructor concludes in the motive applied to the constructor at
the class's parameters and the fields; the stored recursor type's inference (`classConstOk`)
checks the constructor's parameter spine there, and the kernel's application rule compares each
parameter's type with the constructor's binder.  Read on values (`fitsS_of_inferSpine`), an
inferred application spine of a head whose type is a Π-telescope fits that telescope: each
argument lies in its inferred type (`InferClaim`), which the comparison makes the binder's
(`DefEqSem`).  The spine's leaves are the prefix's parameters only, so the fit holds at every
prefix fit, also where no field fits.

This is the old route: the parameters are compared with the constructor's own binders, never
with the recorded block's parameter telescope (which, at a family stored at a
definition-headed type, the value does not determine stage by stage).

* `fitsS_of_inferSpine` — the value lemma;
* `genMinor_ctorSpine` — the constructor's parameter spine inside the minor premise, inferred,
  framed, its leaves the prefix's parameter openers (the stored type's inference opened twice,
  as `genIhTy_graded`);
* `genRun_fit1_out`, and `genRun_fit1_all` (member classes by `genRun_fit1`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassGenScoped ClassCtor ClassRead GenRecRun NestState consBlockRecsT mkFEnv
  classGenRule classGenRecTy closeTelescope ScB openPisAtFvars inferTypeCore ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. An inferred spine fits its head's telescope -/

/-- **An inferred application spine fits its head's type** at every valuation placing its
leaves: where the head's inferred type has a Π-prefix as long as the spine, the arguments'
values fit its value telescope — each argument lies in its inferred type, which the
application rule's comparison identifies with the binder's domain (the old
`teleFitPA_of_inferSpine`). -/
theorem fitsS_of_inferSpine {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    (φ : Name → Nat) {d : Nat} :
    ∀ (as : List Expr) {f tf t : Expr},
      inferTypeCore .verified false env d (Expr.mkAppN f as) = .ok t →
      inferTypeCore .verified false env d f = .ok tf →
      (tf.stripPis as.length).isSome = true →
      Frame d (Expr.mkAppN f as) → ∀ σ : Nat → V, FvarsOk m.M φ σ (Expr.mkAppN f as) →
      FitsS (evalTele m.M φ σ as.length ρ₀ tf) (as.map (eval m.M φ σ ρ₀))
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | a :: as, f, tf, t, hinf, htf, hsp, hfr, σ, hσ => by
    have hinf' : inferTypeCore .verified false env d (Expr.mkAppN (.app f a) as) = .ok t := hinf
    obtain ⟨tfa, htfa⟩ := ConLeche.inferTypeCore_mkAppN_fn_inv as (f := .app f a) hinf'
    obtain ⟨tf', ty', body', hf', hw, rfl, ta, hta, hde⟩ := ConLeche.inferTypeCore_app_inv' htfa
    obtain rfl : tf' = tf := Except.ok.inj (hf'.symm.trans htf)
    obtain ⟨dom, bd, rfl⟩ : ∃ dom bd, tf' = .forallE dom bd := by
      cases tf' with
      | forallE dom bd => exact ⟨dom, bd, rfl⟩
      | _ => simp [Expr.stripPis] at hsp
    obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (ConLeche.whnf_forallE_eq hw).symm
    -- frames and leaves
    have hfrA : Frame d (.app f a) := (frame_mkAppN_arg as (f := .app f a) hfr).1
    have hσA : FvarsOk m.M φ σ (.app f a) :=
      hσ.of_subset fun l hl => (leaves_mkAppN_arg as (f := .app f a)).1 l hl
    obtain ⟨hff, hfa⟩ := Rules.Frame.app hfrA
    -- the claims at the head and at the argument
    have hin := rulesInputsS_of m hoff φ
    have hI : InferClaim env m.M φ := (checkSound m hoff φ).2.2.2.1
    obtain ⟨-, hgtf, -⟩ := hI htf hff σ (hσA.of_subset Rules.LeavesSub.app_fn)
    obtain ⟨hga, hgta, hma⟩ := hI hta hfa σ (hσA.of_subset Rules.LeavesSub.app_arg)
    have hIf := Rules.infer_sound m hin (ConLeche.Rules.inferTypeCore_bridge htf) hff
    have hIa := Rules.infer_sound m hin (ConLeche.Rules.inferTypeCore_bridge hta) hfa
    obtain ⟨hpif, hpisub, -⟩ := hIf
    obtain ⟨htaf, htasub, -⟩ := hIa
    obtain ⟨hfty, hwb, hbb, hLb, hsty, -⟩ := Rules.Frame.binder (Or.inr rfl) hpif
    obtain ⟨hgty, hTty, -, -⟩ := (WD_forallE m.M φ σ ρ₀ dom bd) ▸ hgtf.1
    -- the comparison
    have hD : ConLeche.Rules.DefEq env d ta dom := (ConLeche.Rules.bridgeAt env _).2.2.1 hde
    have hdom : eval m.M φ σ ρ₀ ta = eval m.M φ σ ρ₀ dom :=
      Rules.defeq_sound m hin hD htaf hfty σ
        (hσA.of_subset (Rules.LeavesSub.trans htasub Rules.LeavesSub.app_arg))
        (hσA.of_subset (Rules.LeavesSub.trans hsty
          (Rules.LeavesSub.trans hpisub Rules.LeavesSub.app_fn)))
        hgta.1 hgty hgta.2.ne_pt hTty.ne_pt
    -- the rest of the spine, at the instantiated body
    have hsp0 : (bd.stripPis as.length).isSome = true := by
      simpa [Expr.stripPis] using hsp
    obtain ⟨hsp', hT, -⟩ := evalTele_instantiate1 (M := m.M) (φ := φ) (σ := σ) hfa.2.1
      as.length bd 0 ρ₀ hsp0
    have ih := fitsS_of_inferSpine m hoff φ as hinf' htfa hsp' hfr σ hσ
    rw [hT, instE_zero] at ih
    simp only [List.length_cons, evalTele, List.map_cons]
    exact FitsS_cons.mpr ⟨hdom ▸ hma, ih⟩

/-! ## 2. The constructor's parameter spine in the minor premise -/

omit [SetTheory V] in
/-- A spine split at an append. -/
theorem mkAppN_append_spine : ∀ (as bs : List Expr) (f : Expr),
    Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs
  | [], _, _ => rfl
  | a :: as, bs, f => mkAppN_append_spine as bs (.app f a)

set_option maxHeartbeats 1600000 in
-- one walk through the stored type's inference, two openings and the prefix's placement
/-- **The minor premise's constructor spine fits the constructor's type at every prefix fit**
(the old `genFit1_core`): the stored recursor type `T` is inferred at the constructors'
environment; its minor slot's domain is inferred at its depth, hence (depth invariance) at the
rule prefix, where it opens to the declared fields and the `ih` binders and its conclusion, the
motive applied to the constructor at the class's parameters and the fields, is inferred.  The
constructor's parameter spine is a subterm, inferred at the same depth; its leaves are the
prefix's parameter openers (the class's parameters name only the block's parameters), placed by
the prefix fit and graded by the stored type's grading.  The spine fits its head's inferred
type, the constructor's stored type at the class's levels (`fitsS_of_inferSpine`). -/
theorem genMinor_ctorFit {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    (φ : Name → Nat) {g : ClassGen} (hg : ClassGenScoped g) {c0 : Nat} {T S : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hinf : inferTypeCore .verified false env 0 T = .ok S) (hTf : T.hasFvar = false)
    (hWT : WellDenotedTy m.M φ σ₀ ρ₀ T)
    {s cls : Nat} {C : Name} (hslot : genSlotOf g cls C = some s) {x : ClassCtor}
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs)
    (hsp : ∀ ci, env.find? x.cv.name = some ci →
      (ci.toConstantVal.type.stripPis (g.cls.getD cls default).ds.length).isSome = true) :
    ∃ ci, env.find? x.cv.name = some ci ∧
      (g.cls.getD cls default).lvls.length = ci.toConstantVal.levelParams.length ∧
      ∀ xs : List V, FitsS (openTele m.M φ ρ₀ σ₀ 0 g.pre) xs →
        FitsS (evalTele m.M φ (setFs σ₀ 0 xs) (g.cls.getD cls default).ds.length ρ₀
          (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
            (g.cls.getD cls default).lvls))
          ((g.cls.getD cls default).ds.map (eval m.M φ (setFs σ₀ 0 xs) ρ₀)) := by
  have hwf := m.wf
  obtain ⟨fvs, res, hop⟩ : ∃ fvs res, openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) := by
    obtain ⟨-, fvs, res, -, -, -, -, hop, -⟩ := classGenRule_spec hrule
    exact ⟨fvs, res, hop⟩
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨Tm, ws, ihs, hpreT, hTs, hws, hihl, hihE, hihB, hmc, hTE, hokm⟩ :=
    genMinor_syn hg hs hx hxC hfind hrule hop
  -- lengths and scoping of the pieces
  obtain ⟨hpl, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hkpre : g.nP + s < g.pre.length := (List.getElem?_eq_some_iff.mp hpreT).1
  have htyD' : ScB g.pre.length x.tyD := (hg.tyD cls x hx).mono (by omega)
  obtain ⟨hfl, hfvs0, hres⟩ := ScB.openPis hop htyD'
  -- the stored type opened to its minor slot
  obtain ⟨ifs, maj, hmaj, -, hTE', hnds, hbody⟩ := ConLeche.classGenRecTy_spec hg hT
  have hTb : T.looseBVarsBounded 0 = true := by
    rw [hTE']; exact ConLeche.closeTelescope_bounded _ 0 _ hnds hbody
  have hTScB : ScB 0 T := ⟨Expr.WScoped.of_not_hasFvar hTf, hTb⟩
  obtain ⟨xsO, restO, hopT, -, hdomT⟩ := open_of_erasedEq_closeTelescope
    (g.pre ++ ifs.map g.binder ++ [maj]) 0 _ T hnds hbody (by rw [hTE']; exact Expr.ErasedEq.rfl _)
  obtain ⟨hxsOl, hxsO, -⟩ := ScB.openPis hopT hTScB
  have hkn : g.nP + s < (g.pre ++ ifs.map g.binder ++ [maj]).length := by simp; omega
  have hkO : g.nP + s < xsO.length := by rw [hxsOl]; exact hkn
  obtain ⟨t1, -, hinf1, -⟩ := infer_openPis_dom _ hopT hinf (g.nP + s) hkn
  rw [Nat.zero_add] at hinf1
  have hnth : ∀ j, j < g.pre.length →
      (g.pre ++ ifs.map g.binder ++ [maj])[j]? = g.pre[j]? := fun j hj => by
    rw [List.append_assoc, List.getElem?_append_left hj]
  have hdomO : ∀ j, j < g.pre.length →
      Expr.ErasedEq (xsO.getD j default).fvarTypeD (g.pre.getD j default) := by
    intro j hj
    have hjO : j < xsO.length := by rw [hxsOl]; simp; omega
    refine hdomT j _ _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjO]; rfl) ?_
    rw [hnth j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hScO : ∀ j, j < xsO.length → ScB j (xsO.getD j default).fvarTypeD := by
    intro j hj
    obtain ⟨ty, hye, hty⟩ := hxsO j _ (List.getElem?_eq_getElem hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hye]
    simpa [Expr.fvarTypeD] using hty
  have hDk : Expr.ErasedEq (xsO.getD (g.nP + s) default).fvarTypeD Tm := by
    have := hdomO _ hkpre
    rwa [show g.pre.getD (g.nP + s) default = Tm by
      rw [List.getD_eq_getElem?_getD, hpreT]; rfl] at this
  have hDkS := hScO _ hkO
  -- the minor domain inferred at the rule prefix, opened there to its conclusion
  have hinf2 : inferTypeCore .verified false env g.pre.length
      (xsO.getD (g.nP + s) default).fvarTypeD = .ok t1 := by
    rw [ConLeche.inferTypeCore_depth_inv hwf (Expr.WScoped.to_wscopedB (hDkS.mono (by omega)).1)
      (Expr.WScoped.to_wscopedB hDkS.1)]
    exact hinf1
  have hihS : ∀ b ∈ ihs, b.looseBVarsBounded 0 = true := by
    intro b hb
    obtain ⟨l', hl', rfl⟩ := List.getElem_of_mem hb
    obtain ⟨q', hq'⟩ : ∃ q', x.recs[l']? = some q' :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hihl]; exact hl')⟩
    obtain ⟨bs'', idx'', hparts'', hmq', hb''⟩ := hihE l' q' hq'
    rw [List.getElem?_eq_getElem hl'] at hb''
    rw [Option.some.inj hb'']
    have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq')).1
    have hwq : ScB (g.pre.length + x.nF) (ws.getD q'.1 default) :=
      ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
        rw [hye]; exact ScB.fvar (by omega) hty) (by omega)
    have hfvsk : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
        ScB (g.pre.length + k) ty := by
      intro k hk
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
      exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some, hye], hty⟩
    exact (genIh_close hfvsk hq1 hwq hmq' hparts'').2.2
  have hbFs : ∀ p ∈ fvs.map g.binder ++ ihs, p.looseBVarsBounded 0 = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact (ScB.openPis_binders (fun _ => rfl) hop htyD' k _ (List.getElem?_eq_getElem hk)).2
    · exact hihS p hp
  have hbodyB : (Expr.mkAppN (g.motVar cls) (res.getAppArgs.drop (g.cls.getD cls default).nPc ++
      [Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
        ((g.cls.getD cls default).ds ++ fvs)])).looseBVarsBounded 0 = true := by
    by_cases hne : fvs.map g.binder ++ ihs = []
    · have h := hTs.2
      rw [hTE, hne] at h
      simpa [closeTelescope] using h
    · exact closeOk_body_bounded hne hokm
  obtain ⟨ys, rest2, hop2, hrest2, -⟩ := open_of_erasedEq_closeTelescope (fvs.map g.binder ++ ihs)
    g.pre.length _ _ hbFs hbodyB (hTE ▸ hDk)
  generalize hN : (fvs.map g.binder ++ ihs).length = N at hop2
  obtain ⟨hysl, hysS, hrS⟩ := ScB.openPis hop2 (hDkS.mono (by omega))
  have hinfR : ∃ tR, inferTypeCore .verified false env (g.pre.length + N) rest2 = .ok tR := by
    cases N with
    | zero =>
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop2
      obtain ⟨-, rfl⟩ := hop2
      exact ⟨t1, by simpa using hinf2⟩
    | succ k =>
      obtain ⟨bt, -, hbt, -⟩ := ConLeche.inferTypeCore_openPis_body k hop2 hinf2
      exact ⟨bt, hbt⟩
  obtain ⟨tR, hinfR⟩ := hinfR
  -- the conclusion's last argument: the constructor applied
  rw [Expr.mkAppN_append_one] at hrest2
  obtain ⟨r1, a, rfl, hEa⟩ : ∃ r1 a, rest2 = .app r1 a ∧
      Expr.ErasedEq a (Expr.mkAppN (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
        (g.cls.getD cls default).ds) fvs) := by
    cases rest2 <;> simp only [Expr.ErasedEq] at hrest2
    exact ⟨_, _, rfl, by rw [← mkAppN_append_spine]; exact hrest2.2⟩
  obtain ⟨hd, bs', rfl, hhd, -⟩ := ConLeche.erasedEq_mkAppN_inv _ hEa
  obtain ⟨g', ds', rfl, hg', hdl, hargs⟩ := erasedEq_mkAppN_args _ hhd
  obtain rfl : g' = .const x.cv.name (g.cls.getD cls default).lvls := by
    cases g' <;> simp only [Expr.ErasedEq] at hg'
    obtain ⟨rfl, rfl⟩ := hg'; rfl
  -- the spine's inference, at the conclusion's depth
  obtain ⟨-, -, -, -, -, -, ta, hta, -⟩ := ConLeche.inferTypeCore_app_inv' hinfR
  obtain ⟨thd, hthd⟩ := ConLeche.inferTypeCore_mkAppN_fn_inv bs' hta
  obtain ⟨tc, htc⟩ := ConLeche.inferTypeCore_mkAppN_fn_inv ds' hthd
  obtain ⟨ci, hci, hcil, rfl⟩ := ConLeche.Rules.inferTypeCore_const_inv_full htc
  -- the conclusion's frame, and the spine's
  have hleafR : ∀ l ∈ (Expr.app r1 (Expr.mkAppN (Expr.mkAppN (.const x.cv.name
      (g.cls.getD cls default).lvls) ds') bs')).fvarLeaves,
      (∃ j, j < g.nP + s ∧ l = (j, (xsO.getD j default).fvarTypeD)) ∨
      ∃ k, k < ys.length ∧ l.1 = g.pre.length + k ∧ ScB (g.pre.length + k) l.2 := by
    intro l hl
    rcases openPisAtFvars_leaves _ hop2 l (Or.inl hl) with h | h
    · left
      have hlk := Expr.fvarLeaves_lt_of_wscoped hDkS.1 l h
      rcases openPis_dom_leaf hopT hkO h with h' | ⟨j, hj, rfl⟩
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hTf] at h'; exact nomatch h'
      · exact ⟨j, by simpa using hlk, by simp⟩
    · right
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem h
      obtain ⟨ty, hye, hty⟩ := hysS k _ (List.getElem?_eq_getElem hk)
      rw [hye] at hke
      simp only [Expr.fvar.injEq] at hke
      exact ⟨k, hk, hke.1.symm, hke.2 ▸ hty⟩
  have hFR : Frame (g.pre.length + N) (Expr.app r1 (Expr.mkAppN (Expr.mkAppN (.const x.cv.name
      (g.cls.getD cls default).lvls) ds') bs')) := by
    refine ⟨hrS.1, hrS.2, fun l hl => ?_⟩
    rcases hleafR l hl with ⟨j, hj, rfl⟩ | ⟨k, -, -, hk⟩
    · exact (hScO j (by omega)).2
    · exact hk.2
  have hFa := (Rules.Frame.app hFR).2
  have hFhd := (frame_mkAppN_arg bs' hFa).1
  have hsubHd : ∀ l ∈ (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls) ds').fvarLeaves,
      l ∈ (Expr.app r1 (Expr.mkAppN (Expr.mkAppN (.const x.cv.name
        (g.cls.getD cls default).lvls) ds') bs')).fvarLeaves :=
    fun l hl => Rules.LeavesSub.app_arg l ((leaves_mkAppN_arg bs').1 l hl)
  -- the spine's leaves: the prefix's parameter openers
  have hdsS : ScB g.nP (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
      (g.cls.getD cls default).ds) :=
    ScB.mkAppN (ScB.const _ _ _) fun b hb => hg.ds cls b hb
  have hfbHd := fvarsBelow_of_erasedEq hhd hdsS.1.fvarsBelow
  have hleafHd : ∀ l ∈ (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
      ds').fvarLeaves, ∃ j, j < g.nP ∧ l = (j, (xsO.getD j default).fvarTypeD) := by
    intro l hl
    have hlt := fvarLeaves_lt_of_fvarsBelow hfbHd hFhd.1 l hl
    rcases hleafR l (hsubHd l hl) with ⟨j, -, rfl⟩ | ⟨k, -, hk, -⟩
    · exact ⟨j, hlt, rfl⟩
    · omega
  refine ⟨ci, hci, hcil, fun xs hxs => ?_⟩
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M φ ρ₀ σ₀ 0 g.pre) hxs
  -- the stored type's grading along the prefix
  have hokT := closeOk_classGenRecTy hg hmaj hmot0
  have hWo := wdOpen_of_WDTy_closeTelescope (M := m.M) (φ := φ) ρ₀ _ _ σ₀ 0 hokT (hTE' ▸ hWT)
  have hpreWD : ∀ j, j < g.pre.length →
      WellDenotedTy m.M φ (setFs σ₀ 0 xs) ρ₀ (g.pre.getD j default) := by
    intro j hj
    have hfit : FitsS (openTele m.M φ ρ₀ σ₀ 0 ((g.pre ++ ifs.map g.binder ++ [maj]).take j))
        (xs.take j) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      exact FitsS_openTele_take ρ₀ hxs j
    have h := wdOpen_dom_at hWo (by simp; omega) hfit
    rw [List.append_assoc, getD_append_left' _ hj] at h
    have hsj := hpreS j _ (List.getElem?_eq_getElem hj)
    rw [← getD_of_lt default hj] at hsj
    refine ⟨(WD_congr_σ (d := j) (fun l' hl' => setFs_take_agree hl') ρ₀ hsj.1.fvarsBelow).mp h.1,
      ?_⟩
    rw [← eval_congr_σ (d := j) (fun l' hl' => setFs_take_agree hl') ρ₀ hsj.1.fvarsBelow]
    exact h.2
  have hσok : FvarsOk m.M φ (setFs σ₀ 0 xs)
      (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls) ds') := by
    intro lf hlf
    obtain ⟨j, hj, rfl⟩ := hleafHd lf hlf
    have hjp : j < g.pre.length := by omega
    have hE := hdomO j hjp
    rw [WDTy_erasedEq _ hE, eval_erasedEq _ hE]
    refine ⟨?_, hpreWD j hjp⟩
    have hmem := FitsS_openTele_mem ρ₀ g.pre (fun k b hb => by
      simpa using (hpreS k b hb).1.fvarsBelow) hxs j (xs.getD j empty) (g.pre.getD j default)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp]; rfl)
    have hv : setFs σ₀ 0 xs j = xs.getD j empty := by
      have := setFs_at xs (σ := σ₀) (i := 0) (k := j) (by omega)
      rwa [Nat.zero_add] at this
    rw [hv]; exact hmem
  -- the fit
  have hsp' : ((ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
      (g.cls.getD cls default).lvls).stripPis ds'.length).isSome = true := by
    rw [hdl]
    exact Expr.stripPis_instantiateLevelParams_isSome _ _ _ (hsp ci hci)
  have hfit := fitsS_of_inferSpine m hoff φ ds' hthd htc hsp' hFhd _ hσok
  have hmap : ds'.map (eval m.M φ (setFs σ₀ 0 xs) ρ₀) =
      (g.cls.getD cls default).ds.map (eval m.M φ (setFs σ₀ 0 xs) ρ₀) := by
    refine List.ext_getElem (by simp [hdl]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map]
    have hi : i < (g.cls.getD cls default).ds.length := by simpa using h₂
    have := eval_erasedEq (M := m.M) (φ := φ) (setFs σ₀ 0 xs) (hargs i hi) ρ₀
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  rw [hmap, hdl] at hfit
  exact hfit

/-! ## 3. `fit1` at an outside class -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

set_option maxHeartbeats 1600000 in
-- the run at one rule unfolded, the minor premise's inference read, the levels moved
/-- **`GenRuleIn.fit1` at a rule of an outside class, from the stored type's inference**
(the old `genFit1_core`): the rule's parameters are the class's at the prefix
(`GenParsRead`), the class's parameter expressions read at the prefix's values, and the
constructor's parameter spine in the minor premise fits the constructor's type there
(`genMinor_ctorFit`), at the class's levels, which are the constructor's comparand levels
(`GenLvAt`). -/
theorem genRun_fit1_out
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) {DB : LfpDatum V}
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB) (hnames : GenCtorNames R.g)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hmo : (genCi R.g R.rd ((out.map (·.1.name)).idxOf n)).member = none) :
    GenFit1 (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp)
      φ cv rP rl := by
  intro us hus cvj cnP cnF iT hfj usj husj hsub' xs ps hxl hxs hpr
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  generalize hψ : Level.assign cv.levelParams (lv φ us) = ψ
  -- the rule's constructor, the class's datum
  have hRd := genClsReadS_run (ψ := ψ) hg hL hO hc
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).C =
      genCls mC.M ψ R.g R.rd DB Dc mc cvc := rfl
  obtain ⟨j, hj, hname, -, -, hm⟩ := genRun_ctorId R mC hC hL hM hO hn hf hrl ψ
  rw [hGC] at hj hname hm
  obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ hRd.hD
  obtain ⟨cv₁, iT₁, hf₁, -, -, -⟩ := hrdC _ hm j hj
  have hfE := hext.find _ _ hf₁
  rw [← hname, hfj] at hfE
  obtain ⟨h1, h2, h3, h4⟩ : cvj = cv₁ ∧ cnP = _ ∧ cnF = _ ∧ iT = iT₁ := by
    injection hfE with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  subst h1 h2 h3 h4
  have hlvAt := genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl
  have hlvj := (genLv_of (genRun_levels R mC hO hn hf hrl) hlvAt).1 us hus _ _ _ _ hfj usj husj
    hsub'
  obtain ⟨hlpsj, -, -⟩ := hlvAt us hus _ _ _ _ hfj
  rw [hψ, hGC] at hlvj hlpsj
  have hpsE := genRun_parsRead R mC hC (hS := hS) hg hL hO φ hn hf hrl us hus _ xs ps rfl hxl
    hxs hpr
  rw [hψ] at hpsE
  have hxs' := genRun_prefixFit R mC hC (hS := hS) hg φ hn hf hus hxs
  rw [hψ] at hxs'
  have hxlP : xs.length = R.g.pre.length := FitsS.length_eq hxs'
  have hpsV := hRd.ps_eq xs hxlP
  rw [hGC, hpsV] at hpsE
  subst hpsE
  -- the outside class's record
  obtain ⟨hDe, hψe, hme, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (g := R.g) (rd := R.rd)
    (DB := DB) (Dc := Dc) (mc := mc) (cvc := cvc) (c := (out.map (·.1.name)).idxOf n)
    (by simpa only [genCi] using hmo)
  obtain ⟨hcl, -, -, -, -⟩ := hO _ hc hmo
  obtain ⟨capsI, hfI⟩ := hcl.hfind
  obtain ⟨cvI', capsI', hfI', hlpsI, -⟩ := (mC.lfp_ok _ hcl.hD).2.2.1 _ hcl.hmm
  rw [hcl.hmem, hfI] at hfI'
  obtain rfl : cvc ((out.map (·.1.name)).idxOf n) = cvI' := by
    injection hfI' with h; injection h with h1
  -- the rule's class constructor and its minor premise
  obtain ⟨c, t, gty, -, ht, hidx, -, hci, -, hM0, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧
      ConLeche.generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  obtain ⟨i0, ctor, x, gen, -, -, hxi, hxcv, -, hrc, -, -, -, hgen, -, -⟩ := R.rule_at ht hrl
  have hxmem : x ∈ R.g.ctors.getD (R.rd.recCls.getD c 0) [] := List.mem_of_getElem? hxi
  obtain ⟨s, -, -, -, -, hslot, -⟩ := classGenRule_spec hgen
  have hfx : (R.g.ctors.getD (R.rd.recCls.getD c 0) []).find? (·.cv.name == x.cv.name) =
      some x := by
    obtain ⟨x', hx'⟩ : ∃ x', (R.g.ctors.getD (R.rd.recCls.getD c 0) []).find?
        (·.cv.name == x.cv.name) = some x' := by
      cases h : (R.g.ctors.getD (R.rd.recCls.getD c 0) []).find? (·.cv.name == x.cv.name) with
      | some x' => exact ⟨x', rfl⟩
      | none => exact absurd (List.find?_eq_none.mp h _ hxmem) (by simp)
    rw [hx', find?_name_self (hnames _) hxmem hx']
  -- the stored type: inferred, graded
  obtain ⟨-, -, -, hTf, hlpd, -, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok0
  obtain ⟨hW0, hW, hD, hI, -⟩ := checkSound mC hoff ψ
  have hWT := classConstOk_wdTy mC.wf hW hD hI hok0
  rw [hty] at hTf hinf hWT
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using
    (List.getElem?_eq_some_iff.mp ht).1)
  have hmot0 : R.g.nP +
      (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ (R.rd.recCls.getD c 0)).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  -- the constructor's arity
  have hcc := (hown ψ _ hc).ctorConcl
  obtain ⟨cv2, nPc, nF, iT2, hf2, bs, args, hstrip, -⟩ := hcc _ hm j hj
  rw [hf₁] at hf2
  obtain ⟨h1, h2, -, -⟩ : cv2 = cvj ∧ nPc = _ ∧ nF = _ ∧ iT2 = iT := by
    injection hf2 with h; injection h with h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  subst h1 h2
  have hsP := (stripPis_add_isSome _ _ (e := cv2.type) (by rw [hstrip]; rfl)).1
  have hrcx : x.cv.name = RecRule.ctor rl := by rw [hrc, hxcv]
  have hfC := hf₁
  rw [← hname, ← hrcx] at hfC
  rw [hidx] at hmo hRd
  have hdsl : (R.g.cls.getD (R.rd.recCls.getD c 0) default).ds.length =
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP := hRd.hlen
  obtain ⟨ci, hci', hcil, hfitC⟩ := genMinor_ctorFit mC hoff ψ hg hgty hmot0 hinf hTf hWT
    hslot hxmem rfl hfx hgen (fun ci h => by
      rw [hfC] at h; obtain rfl := Option.some.inj h
      rw [hdsl]; rw [hidx] at hsP; exact hsP)
  rw [hfC] at hci'
  obtain rfl := Option.some.inj hci'
  have hF := hfitC xs hxs'
  simp only [ConstantInfo.toConstantVal] at hF hcil
  -- the constructor's stored type: closed, its levels defined, its constants resolving
  have hwfC := mC.wf.consts _ (ConLeche.Env.find?_mem hf₁)
  have hdef : cv2.type.allLevelParamsDefined cv2.levelParams = true := by
    simpa [ConstantInfo.toConstantVal] using hwfC.2.1
  have hcf : cv2.type.hasFvar = false := by simpa [ConstantInfo.toConstantVal] using hwfC.1
  have hTV : cv2.type.constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ []
    rwa [ConLeche.Expr.constsResolve_instantiateLevelParams] at this
  -- the levels: the constructor's comparand levels are the class's
  have hagφ : ∀ q ∈ cv2.levelParams, Level.assign cv2.levelParams (usj.map (Level.eval φ)) q =
      Level.assign cv2.levelParams
        ((R.g.cls.getD (R.rd.recCls.getD c 0) default).lvls.map (Level.eval ψ)) q := by
    intro q hq
    have hv : usj.map (Level.eval φ) = _ := hlvj
    rw [hidx] at hlpsj hv hψe hDe hlpsI
    rw [hv, hlpsj, assign_map_self _ _ q (hlpsj ▸ hq), hψe, hDe, ← hlpsI]
    rfl
  rw [List.length_map]
  simp only [teleS]
  rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hagφ _ ρ₀ hdef,
    ← evalTele_congr_M hag _ ρ₀ hTV, hidx]
  rw [evalTele_instLevels_assign hcil _ ρ₀ hdef, evalTele_fvar_irrel _ σ₀ _ _ hcf] at hF
  exact hF

/-- **`GenRuleIn.fit1` at the run**: at a member class by the class's liveness
(`genRun_fit1`, `GenParamsLive`), at an outside class by the stored type's inference
(`genRun_fit1_out`). -/
theorem genRun_fit1_all
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) {DB : LfpDatum V}
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB) (hnames : GenCtorNames R.g)
    (hlive : GenParamsLive mC R.g R.rd out.length DB Dc mc cvc)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenFit1 (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp)
      φ cv rP rl := by
  cases hm : (genCi R.g R.rd ((out.map (·.1.name)).idxOf n)).member with
  | none => exact genRun_fit1_out R mC hoff hC hS hg hL hM hO hown hsub hnames φ hn hf hrl hm
  | some _ =>
    exact genRun_fit1 R mC hC hS hg hL hM hO hown hsub hlive φ hn hf hrl (by rw [hm]; rfl)

end Run

end ConLeche.Model
