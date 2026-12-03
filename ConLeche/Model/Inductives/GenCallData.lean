module

public import ConLeche.Model.Inductives.GenCallKit
public import ConLeche.Model.Inductives.GenNodeList

public section

/-!
# A generated rule's constructor at its run (lane GENREC-B2; model-free remainder)

`genCtor_at` — recursor `c`'s `j`-th constructor at the run: its class, the class's checked
major and table entries, the generator's constructor `x` (`genCtorAt`) with its run
(`ClassCtorRun`) and its generated rule.  The call's decoding (`genCall_data`) was a
reading; on values a call is `genIhd` (`GenRecAssembly.lean`).
-/

namespace ConLeche.Model
open ConLeche.Verify

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape BlockShape TargetMajor
  ClassGen ClassCtor ClassRead GenRecRun ClassMajorRun ClassCtorRun openPisAtFvars
  targetPiDomsWith pureOps mkFEnv NestState)

section Decode

variable {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool}
  {pos : NestState} {formers : List ConstantVal} {block : List ConstantInfo}
  {memberCtors : List (List (ConstantVal × Nat))} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **A class's constructor, as the generated stage read it**: the
`j`-th constructor of recursor `c`'s class, its run, the rule generated
for it. -/
theorem genCtor_at
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out) {c : Nat} (hc : c < (ConLeche.tgtRs out).length) {j : Nat}
    (hj : j < ((out.getD c default).2.1).ctors.length) :
    ∃ cls M₀ nfs ctor x gen, R.rd.recCls[c]? = some cls ∧ cls < R.stage.Ms.length ∧
      R.Ms₀[cls]? = some M₀ ∧ R.stage.Ms[cls]? = some { M₀ with nfs := nfs } ∧
      (out.getD c default).2.1 = { M₀ with nfs := nfs } ∧
      Nonempty (ClassMajorRun .verified (mkFEnv envC) p R.ctx.params
        (R.keys.getD cls default) M₀) ∧
      ConLeche.targetMajorNfs (pureOps .verified) envC p (p.formers.map (·.type))
        M₀.pfvs M₀.lvls M₀.ds M₀.ctors R.st.ctorNfs.toList = .ok nfs ∧
      M₀.ctors[j]? = some ctor ∧ (R.stage.ctors.getD cls [])[j]? = some x ∧
      genCtorAt R.g R.rd c j = x ∧
      Nonempty (ClassCtorRun .verified envC p (p.formers.map (·.type)) R.rd R.stage.Ms cls ctor x) ∧
      ConLeche.classGenRule R.g (ConLeche.classRecOf R.rd.recCls R.stage.cvGs)
        ((out.getD c default).1.levelParams.map .param) cls x = some gen := by
  have hi' : c < out.length := by simpa [ConLeche.tgtRs] using hc
  obtain ⟨rc, cls, cvG, rhss, M₀, nfs, hrc, hcl, hlt, hM₀, hMs, ho, -, hMR, hnfs⟩ :=
    genOut_cls R hi'
  have hMeq : (out.getD c default).2.1 = { M₀ with nfs := nfs } := by
    simp [List.getD_eq_getElem?_getD, ho]
  rw [hMeq] at hj
  obtain ⟨c', cvG', rhss', hc', -, -, ho', hr, -⟩ := genRecRun_at R hrc
  rw [hcl] at hc'
  obtain rfl := Option.some.inj hc'
  rw [ho] at ho'
  obtain ⟨rfl, -, rfl⟩ : cvG = cvG' ∧ _ ∧ rhss = rhss' := by
    simp only [Option.some.injEq, Prod.mk.injEq] at ho'
    exact ⟨ho'.1, ho'.2.1, ho'.2.2⟩
  obtain ⟨-, hallR⟩ := ConLeche.classRulesOk_run hr
  obtain ⟨-, hallC⟩ := ConLeche.classesCtors_run R.stage.hctors
  obtain ⟨xs', hxs', hco⟩ := hallC cls _ hMs
  obtain ⟨-, hallX⟩ := ConLeche.classCtorsOf_run hco
  obtain ⟨ctor, hctor⟩ : ∃ ctor, M₀.ctors[j]? = some ctor := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨x, hx, hRc⟩ := hallX j ctor hctor
  have hgd : R.stage.ctors.getD cls [] = xs' := by rw [List.getD_eq_getElem?_getD, hxs', Option.getD_some]
  rw [← hgd] at hx
  obtain ⟨gen, -, -, hgen, -⟩ := hallR j x hx
  have hcvG : (out.getD c default).1 = cvG := by
    rw [List.getD_eq_getElem?_getD, ho, Option.getD_some]
  refine ⟨cls, M₀, nfs, ctor, x, gen, hcl, hlt, hM₀, hMs, hMeq, hMR, hnfs, hctor, hx, ?_,
    by rw [Nat.zero_add] at hRc; exact hRc, by rw [hcvG]; exact hgen⟩
  unfold genCtorAt genClsOf
  show (R.stage.ctors.getD (R.rd.recCls.getD c 0) []).getD j default = x
  rw [List.getD_eq_getElem?_getD (l := R.rd.recCls), hcl, Option.getD_some,
    List.getD_eq_getElem?_getD (l := R.stage.ctors.getD cls []), hx, Option.getD_some]

end Decode

end ConLeche.Model
