module

public import ConLeche.Model.Inductives.GenCallData
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Inductives.GenK53Rename

public section

/-!
# K.53′ at a node, at the rule's fields (lane GENREC-B2; model-free remainder)

The node route's landing of the generated calls at the admissible frames (`genNodeCalls`,
over `TargetNodeCalls`' `nestedNodeCalls`) was the class induction at OUTSIDE classes; it is
not ported (task NOTERM) and stays a premise of the stage (`GenClassNodes.lean`).  What
stays is its syntax: node agreement moved to the rule's fields (`GenK53At`, `genK53_entry`:
the target check's erasure equation at the node's entry, the leaf headed by the `ih`'s class).
-/

namespace ConLeche.Model
open ConLeche.Verify

open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal IndCaps CheckM NestCtx
  NestHole NestCtorNf BlockShape BlockShape TargetMajor pureOps
  NestFieldKind closeTelescope targetPiDomsWith targetMajorNfs
  openPisAtFvars GenRecRun ClassCtor ClassCtorRun ClassMajorRun mkFEnv)

theorem erasedEqs_refl' : ∀ (l : List Expr), ConLeche.ErasedEqs l l
  | [] => trivial
  | a :: as => ⟨ConLeche.Expr.ErasedEq.rfl a, erasedEqs_refl' as⟩

/-- **K.53′ at the rule's fields** (`k53_rename`'s conclusion): the datum's
walked field `i` (telescope `tele`) at the rule's declared fields `fvsR`
strips to `teleR` and a leaf headed by the class `Mt`'s inductive, and the
node telescope `T`'s field `i` is, up to annotations, that telescope over
the container at the node leaf's levels `us'` and parameters `Pw` (matching
`Mt`) and the datum leaf's index arguments. -/
@[expose] def GenK53At (envC : Env) (p : BlockShape) (formerTys : List Expr)
    (Mt : TargetMajor) (fvsR : List Expr) (T0 : Expr) (i tele : Nat) (T : Expr) : Prop :=
  ∃ (ws : List Expr) (teleR : List Expr) (leafR : Expr) (I : Name)
    (us us' : List Level) (Pw : List Expr) (fR : Expr),
    targetPiDomsWith fvsR T0 = some ws ∧
    (ws.getD i default).stripPis tele = some (teleR, leafR) ∧
    leafR.getAppFn = .const I us ∧ I = Mt.ind ∧
    ((targetPiDomsWith fvsR T).getD [])[i]? = some fR ∧
    fR.eraseFVarTys = (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop Mt.nPc))).eraseFVarTys ∧
    (Expr.mkAppN (.const I us') Pw).nestOcc p.memberNames 0 0 = true ∧
    ConLeche.targetClassMatch (pureOps .verified) envC p formerTys Mt.pfvs Mt.lvls Mt.ds us' Pw
      = .ok true ∧
    (∀ x ∈ Pw, x.looseBVarsBounded 0 = true)

/-- **K.53′ at a recorded entry of the class's constructor** (`k53_entry`
at the generated stage): an entry of the constructor `ctor` that the class
matches is among its recorded normal forms, so node agreement ran at it;
moved to the rule's declared fields it is `GenK53At`. -/
theorem genK53_entry {envI envC : Env} {pp : BlockShape}
    {nested : Bool} {posR : ConLeche.NestState}
    {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nested posR block out) (hg : ConLeche.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, ConLeche.ScB pp.nP e.ty)
    {cls : Nat} {M₀ : TargetMajor} {nfs : List NestCtorNf} {ctor : ConstantVal × Nat}
    {x : ClassCtor} {j : Nat}
    (Rc : ClassCtorRun .verified envC pp (pp.formers.map (·.type)) R.rd R.stage.Ms cls ctor x)
    (hMs : R.stage.Ms[cls]? = some { M₀ with nfs := nfs })
    (hnfs : targetMajorNfs (pureOps .verified) envC pp (pp.formers.map (·.type))
      M₀.pfvs M₀.lvls M₀.ds M₀.ctors R.st.ctorNfs.toList = .ok nfs)
    (hctor : M₀.ctors[j]? = some ctor) (hxj : (R.stage.ctors.getD cls [])[j]? = some x)
    {i tt tele : Nat} (hk : x.kinds.getD i .ordinary = .recursive tt tele)
    {fvsR : List Expr} {oR : Expr}
    (hopR : openPisAtFvars x.nF x.tyD R.stage.pre.length = some (fvsR, oR))
    {e : NestCtorNf} (he : e ∈ R.st.ctorNfs.toList) (hcn : e.ctor = ctor.1.name)
    (hCM : ConLeche.targetClassMatch (pureOps .verified) envC pp
      (pp.formers.map (·.type)) M₀.pfvs M₀.lvls M₀.ds e.lvls e.ds = .ok true) :
    GenK53At envC pp (pp.formers.map (·.type)) (R.stage.Ms.getD tt default) fvsR x.tyN i
      tele e.ty := by
  have hcM : M₀.ctors.any (·.1.name == e.ctor) = true := by
    rw [hcn]; exact List.any_eq_true.mpr ⟨ctor, List.mem_of_getElem? hctor, by simp⟩
  have hmem := ConLeche.targetMajorNfs_mem hnfs e he hcM hCM
  have hE : e ∈ Rc.E := by
    rw [Rc.hE, List.getD_eq_getElem?_getD, hMs, Option.getD_some]
    exact List.mem_filter.mpr ⟨hmem, by simp [hcn]⟩
  have hk' : x.kinds[i - 0]? = some (.recursive tt tele) := by
    rw [Nat.sub_zero]
    rw [List.getD_eq_getElem?_getD] at hk
    cases h' : x.kinds[i]? with
    | none => rw [h'] at hk; exact nomatch hk
    | some k0 => rw [h'] at hk; simp only [Option.getD_some] at hk; rw [hk]
  obtain ⟨teleB, leaf, f0, hst, hleaf, hf0, hK⟩ :=
    ConLeche.classFieldsAgree_at Rc.hna hk' (Nat.zero_le i) hE
  have hxmem : x ∈ R.g.ctors.getD cls [] := List.mem_of_getElem? hxj
  have hnF : x.nF = ctor.2 := congrArg ClassCtor.nF Rc.hx
  have hxN : x.tyN = Rc.e0.ty := congrArg ClassCtor.tyN Rc.hx
  have hpl : R.stage.pre.length = pp.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  obtain ⟨hlR, hfvR, -⟩ := ConLeche.ScB.openPis hopR ((hg.tyD cls x hxmem).mono
    (show R.g.nP ≤ R.stage.pre.length by show pp.nP ≤ _; omega))
  have hT0 : Rc.e0.ty.fvarsBelow (pp.nP + pp.k) := by
    rw [← hxN]
    exact ConLeche.Expr.fvarsBelow_mono (Nat.le_add_right _ _)
      (ConLeche.Expr.WScoped.fvarsBelow (hg.tyN cls x hxmem).1)
  have hT : e.ty.fvarsBelow (pp.nP + pp.k) :=
    ConLeche.Expr.fvarsBelow_mono (Nat.le_add_right _ _)
      (ConLeche.Expr.WScoped.fvarsBelow (hTbl e he).1)
  have hpf : (R.stage.Ms.getD tt default).pfvs.length ≤ pp.nP + pp.k :=
    Nat.le_trans (genMs_pfvs_len R hg tt) (Nat.le_add_right _ _)
  have hK' := ConLeche.k53_rename (n := ctor.2) (bR := R.stage.pre.length) (fvsR := fvsR) Rc.hopen
    (fun l hl => by
      obtain ⟨z, hz⟩ : ∃ z, fvsR[l]? = some z :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlR, hnF]; exact hl)⟩
      obtain ⟨ty, rfl, -⟩ := hfvR l z hz
      exact ⟨ty, hz⟩)
    (by rw [hlR, hnF]) hT hT0 hpf hst hleaf hf0 hK
  rw [← hxN] at hK'
  exact hK'

end ConLeche.Model
