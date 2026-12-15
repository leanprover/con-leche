module

public import ConLeche.Model.Inductives.GenFitWire
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Rules.Bridge
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Model.Env.CanonCrest

public section

/-!
# The constructor's parameters fit by inference

The minor premise of the rule's constructor concludes in the motive applied to the constructor at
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
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassGenScoped ClassCtor ClassRead GenRecRun NestState consBlockRecsT mkFEnv
  classGenRule classGenRecTy closeTelescope ScB openPisAtFvars inferTypeCore ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- An expression erasure-equal to an application spine is one, its arguments erasure-equal
one by one. -/
theorem erasedEq_mkAppN_args :
    ∀ (as : List Expr) {e f : Expr}, Expr.ErasedEq e (Expr.mkAppN f as) →
      ∃ f' as', e = Expr.mkAppN f' as' ∧ Expr.ErasedEq f' f ∧ as'.length = as.length ∧
        ∀ i, i < as.length → Expr.ErasedEq (as'.getD i default) (as.getD i default) := by
  intro as
  induction as with
  | nil =>
    intro e f he
    exact ⟨e, [], rfl, he, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons a as ih =>
    intro e f he
    obtain ⟨g, as', rfl, hg, hl, hargs⟩ := ih (f := .app f a) he
    cases g <;> simp only [Expr.ErasedEq] at hg
    case app f' a' =>
      refine ⟨f', a' :: as', rfl, hg.1, by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => exact hg.2
      | succ i => exact hargs i (by simpa using hi)

theorem frame_mkAppN_head {d : Nat} (as : List Expr) {f : Expr}
    (h : Frame d (Expr.mkAppN f as)) : Frame d f ∧ LeavesSub f (Expr.mkAppN f as) := by
  induction as generalizing f with
  | nil => exact ⟨h, fun _ hl => hl⟩
  | cons a as ih =>
    have ⟨hfa, hl⟩ := ih (f := .app f a) h
    exact ⟨(Rules.Frame.app hfa).1, Rules.LeavesSub.trans Rules.LeavesSub.app_fn hl⟩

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
    have ⟨hfrA, hsub⟩ := frame_mkAppN_head as (f := .app f a) hfr
    have hσA := hσ.of_subset hsub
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
    (φ : Name → Nat) {g : ClassGen} (hg : ClassGenScoped g) {c0 : Nat} {T : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hcheck : CheckedType env [] T)
    (hWT : WellDenotedTy m.M φ σ₀ ρ₀ T)
    {s cls : Nat} {C : Name} (hslot : genSlotOf g cls C = some s) {x : ClassCtor}
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs) :
    ∃ ci, env.find? x.cv.name = some ci ∧
      (g.cls.getD cls default).lvls.length = ci.toConstantVal.levelParams.length ∧
      ∀ xs : List V, FitsS (openTele m.M φ ρ₀ σ₀ 0 g.pre) xs →
        (∀ d ∈ (g.cls.getD cls default).ds, WellDenoted m.M φ (setFs σ₀ 0 xs) ρ₀ d) ∧
        ((ci.toConstantVal.type.stripPis (g.cls.getD cls default).ds.length).isSome = true →
        FitsS (evalTele m.M φ (setFs σ₀ 0 xs) (g.cls.getD cls default).ds.length ρ₀
          (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
            (g.cls.getD cls default).lvls))
          ((g.cls.getD cls default).ds.map (eval m.M φ (setFs σ₀ 0 xs) ρ₀))) := by
  obtain ⟨fvs, res, hop⟩ : ∃ fvs res, openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) := by
    obtain ⟨-, fvs, res, -, -, -, -, hop, -⟩ := classGenRule_spec hrule
    exact ⟨fvs, res, hop⟩
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨Tm, ws, ihs, hpreT, hTs, hws, hihl, hihE, hihB, hmc, hTE, hokm⟩ :=
    genMinor_syn hg hs hx hxC hfind hrule hop
  -- lengths and scoping of the pieces
  obtain ⟨hpl, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have ⟨ifs, maj, hmaj, _, hTE', _⟩ := ConLeche.classGenRecTy_spec hg hT
  have hminor := hcheck.minor m.wf hg hT hmot0 hpreT hTs
  rw [hTE] at hminor
  have ⟨hrest2, hFR, hinfR, hwh, hleafR⟩ := (hminor.telescope m.wf rfl hokm).1
  rename_i d rest2 tR u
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
  have hFa := (Rules.Frame.app hFR).2
  have ⟨hFhd, hsub⟩ := frame_mkAppN_head bs' hFa
  have hsubHd := Rules.LeavesSub.trans hsub (Rules.LeavesSub.app_arg (f := r1))
  -- the spine's leaves: the prefix's parameter openers
  have hdsS : ScB g.nP (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
      (g.cls.getD cls default).ds) :=
    ScB.mkAppN (ScB.const _ _ _) fun b hb => hg.ds cls b hb
  have hfbHd := fvarsBelow_of_erasedEq hhd hdsS.1.fvarsBelow
  refine ⟨ci, hci, hcil, fun xs hxs => ?_⟩
  -- the stored type's grading along the prefix
  have hokT := closeOk_classGenRecTy hg hmaj hmot0
  have hWo := wdOpen_of_WDTy_closeTelescope (M := m.M) (φ := φ) ρ₀ _ _ σ₀ 0 hokT (hTE' ▸ hWT)
  rw [List.append_assoc, wdOpen_append] at hWo
  have hσok : FvarsOk m.M φ (setFs σ₀ 0 xs)
      (Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls) ds') := by
    intro lf hlf
    have hj : lf.1 < g.nP := fvarLeaves_lt_of_fvarsBelow hfbHd hFhd.1 lf hlf
    have hjp : lf.1 < g.pre.length := by omega
    have hE := (hleafR lf (hsubHd lf hlf)).2
    rw [getD_append_left' _ hjp] at hE
    rw [WDTy_erasedEq _ hE, eval_erasedEq _ hE]
    exact wdOpen_prefix hWo hxs hpreS hjp
  -- the fit
  have hwd := ((checkSound m hoff φ).2.2.2.1 hthd hFhd _ hσok).1
  rw [WD_erasedEq _ hhd ρ₀] at hwd
  refine ⟨((WD_mkAppN_iff _ _).mp hwd).2.1, fun hsp => ?_⟩
  have hsp' : ((ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
      (g.cls.getD cls default).lvls).stripPis ds'.length).isSome = true := by
    rw [hdl]
    exact Expr.stripPis_instantiateLevelParams_isSome _ _ _ hsp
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

end ConLeche.Model
