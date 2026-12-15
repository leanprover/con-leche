module

public import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.StructBody
import ConLeche.Verify.InstLevels

public section

/-!
# The declared constructors' readings at a run (Gen bulk phase 2, sub-lane G5)
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]
variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-! ## The declared result indices from the block's records -/

section ResIdx

/-- A constant-headed spine. -/
@[expose] def ConstHead (e : Expr) : Prop := ∃ I us, e.getAppFn = .const I us

theorem constHead_app {f a : Expr} (h : ConstHead (.app f a)) : ConstHead f := h

/-- **Instantiation at a constant-headed spine acts on its arguments.** -/
theorem getAppArgs_instantiate1_const (v : Expr) :
    ∀ (e : Expr) (k : Nat), ConstHead e →
      ConstHead (e.instantiate1 v k) ∧
        (e.instantiate1 v k).getAppArgs = e.getAppArgs.map (·.instantiate1 v k)
  | .app f a, k, h => by
    obtain ⟨h1, h2⟩ := getAppArgs_instantiate1_const v f k (constHead_app h)
    refine ⟨h1, ?_⟩
    simp only [Expr.instantiate1, Expr.getAppArgs, h2, List.map_append, List.map_cons,
      List.map_nil]
  | .const n us, k, _ => ⟨⟨n, us, rfl⟩, rfl⟩
  | .bvar _, _, ⟨_, _, h⟩ | .fvar _ _, _, ⟨_, _, h⟩ | .sort _, _, ⟨_, _, h⟩
  | .lam _ _, _, ⟨_, _, h⟩ | .forallE _ _, _, ⟨_, _, h⟩ | .letE _ _ _, _, ⟨_, _, h⟩
  | .lit _, _, ⟨_, _, h⟩ | .proj _ _ _, _, ⟨_, _, h⟩ => by simp [Expr.getAppFn] at h

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The arguments of an opened telescope's constant-headed body, read at the binders'
values, are the telescope body's arguments under them** (`openTele_openPisAtFvars`'s body
clause, argument by argument). -/
theorem getAppArgs_openPisAtFvars (ρ : ConLeche.BVarIdx → V) :
    ∀ (n : Nat) {ty : Expr} {d : Nat} {fvs : List Expr} {body : Expr} (σ : Nat → V),
      ConLeche.openPisAtFvars n ty d = some (fvs, body) → Expr.fvarsBelow d ty →
      ConstHead (piBody n ty) →
      ConstHead body ∧ ∀ as : List V, as.length = n →
        body.getAppArgs.map (eval M φ (setFs σ d as) ρ) =
          (piBody n ty).getAppArgs.map (eval M φ σ (pushList as ρ))
  | 0, ty, d, fvs, body, σ, h, _, hc => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hc, fun as has => ?_⟩
    rw [List.length_eq_zero_iff.mp has]; rfl
  | n + 1, .forallE dom b, d, fvs, body, σ, h, hb, hc => by
    simp only [ConLeche.openPisAtFvars] at h
    cases hrec : ConLeche.openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some p =>
      obtain ⟨fvs', e⟩ := p
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := stripPis_isSome_of_inst_fvar n b 0 (stripPis_isSome_of_openPisAtFvars n hrec)
      have hpb : piBody n (b.instantiate1 (.fvar d dom)) =
          (piBody n b).instantiate1 (.fvar d dom) (0 + n) := ConLeche.Sem.piBody_instantiate1 n b 0 hs
      have hcb : ConstHead (piBody n b) := hc
      obtain ⟨hci, hargs⟩ := getAppArgs_instantiate1_const (.fvar d dom) (piBody n b) (0 + n) hcb
      have hb' : Expr.fvarsBelow (d + 1) (b.instantiate1 (.fvar d dom)) :=
        Expr.fvarsBelow_instantiate1 0 hb.2
      have ih := fun x => getAppArgs_openPisAtFvars ρ n (setF σ d x) hrec hb' (hpb ▸ hci)
      refine ⟨(ih empty).1, fun as has => ?_⟩
      obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
        cases as with
        | nil => simp at has
        | cons a as' => exact ⟨a, as', rfl⟩
      have hl : as'.length = n := by simpa using has
      rw [setFs_cons, (ih a).2 as' hl, hpb, hargs, List.map_map]
      show _ = (piBody n b).getAppArgs.map (eval M φ σ (pushList as' (push a ρ)))
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp_apply]
      rw [eval_instantiate1 rfl e (0 + n) (pushList as' ρ), eval_fvar, setF_same,
        Nat.zero_add, ← hl, ← Nat.zero_add as'.length, ← pushList_instE, instE_zero]
      exact eval_congr_σ (fun l hl' => setF_lt a hl') _
        (Expr.fvarsBelow_getAppArgs _ (fvarsBelow_piBodyE n hb.2) e he)
  | _ + 1, .bvar _, _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, h, _, _ => by simp [ConLeche.openPisAtFvars] at h

/-- **A telescope instantiated at closed parameters**: past `k` more binders, its
constant-headed body's arguments under values `fs` are the original body's under the
parameters' values and `fs`. -/
theorem getAppArgs_instPisWith (σ : Nat → V) :
    ∀ (ds : List Expr) {T ty : Expr} (k : Nat), ConLeche.instPisWith ds T = some ty →
      (∀ a ∈ ds, a.looseBVarsBounded 0 = true) →
      (T.stripPis (ds.length + k)).isSome = true → ConstHead (piBody (ds.length + k) T) →
      ConstHead (piBody k ty) ∧ ∀ (ρ : ConLeche.BVarIdx → V) (fs : List V), fs.length = k →
        (piBody k ty).getAppArgs.map (eval M φ σ (pushList fs ρ)) =
          (piBody (ds.length + k) T).getAppArgs.map
            (eval M φ σ (pushList fs (pushList (ds.map (eval M φ σ ρ)) ρ)))
  | [], T, ty, k, h, _, _, hc => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hc, fun ρ fs _ => by simp [pushList]⟩
  | a :: as, .forallE A body, ty, k, h, hd, hs, hc => by
    simp only [ConLeche.instPisWith] at h
    have ha := hd a (List.mem_cons_self ..)
    have hs' : (body.stripPis (as.length + k)).isSome = true := by
      simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega,
        Expr.stripPis, Option.isSome_map] at hs
      exact hs
    have hpb : piBody (as.length + k) (body.instantiate1 a) =
        (piBody (as.length + k) body).instantiate1 a (0 + (as.length + k)) :=
      ConLeche.Sem.piBody_instantiate1 (as.length + k) body 0 hs'
    have hcb : ConstHead (piBody (as.length + k) body) := by
      have : piBody ((a :: as).length + k) (.forallE A body) = piBody (as.length + k) body := by
        simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega]; rfl
      rw [← this]; exact hc
    obtain ⟨hci, hargs⟩ := getAppArgs_instantiate1_const a _ (0 + (as.length + k)) hcb
    have ih := getAppArgs_instPisWith σ as k h (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (ConLeche.Expr.stripPis_instantiate1_isSome (v := a) _ 0 hs') (hpb ▸ hci)
    refine ⟨ih.1, fun ρ fs hfs => ?_⟩
    rw [ih.2 ρ fs hfs, hpb, hargs, List.map_map]
    have hpe : piBody ((a :: as).length + k) (.forallE A body) = piBody (as.length + k) body := by
      simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega]; rfl
    rw [hpe]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, List.map_cons]
    rw [eval_instantiate1 ha e (0 + (as.length + k)), Nat.zero_add,
      eval_closed ha _ ρ]
    have hlen : (as.map (eval M φ σ ρ)).length = as.length := List.length_map _
    rw [show as.length + k = 0 + (as.map (eval M φ σ ρ)).length + fs.length by omega,
      ← pushList_instE, ← pushList_instE, instE_zero]
    rfl
  | _ :: _, .bvar _, _, _, h, _, _, _ | _ :: _, .fvar _ _, _, _, h, _, _, _
  | _ :: _, .sort _, _, _, h, _, _, _ | _ :: _, .const _ _, _, _, h, _, _, _
  | _ :: _, .app _ _, _, _, h, _, _, _ | _ :: _, .lam _ _, _, _, h, _, _, _
  | _ :: _, .letE _ _ _, _, _, h, _, _, _ | _ :: _, .lit _, _, _, h, _, _, _
  | _ :: _, .proj _ _ _, _, _, h, _, _, _ => by simp [ConLeche.instPisWith] at h

end ResIdx

section ResIdxRun

theorem alpd_getAppArgs {ps : List Name} :
    ∀ (e : Expr), e.allLevelParamsDefined ps = true →
      ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined ps = true
  | .app f a, h, b, hb => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact alpd_getAppArgs f h.1 b hb
    · exact h.2
  | .bvar _, _, _, hb | .fvar _ _, _, _, hb | .sort _, _, _, hb | .const _ _, _, _, hb
  | .lam _ _, _, _, hb | .forallE _ _, _, _, hb | .letE _ _ _, _, _, hb | .lit _, _, _, hb
  | .proj _ _ _, _, _, hb => by simp [Expr.getAppArgs] at hb

end ResIdxRun

/-- **`GenStageInputs.decl` at a run, with the result indices from the block install's
`LfpResIdx`.** -/
theorem genRun_decl_lfp
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtors envC R.g R.rd out.length DB) :
    ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j := by
  intro ψ c hc j hj
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  have hxm : genCtorAt R.g R.rd c j ∈ R.g.ctors.getD (genClsOf R.rd c) [] :=
    List.mem_of_getElem? hx
  have ⟨ctor, hctor, hcv, hnF, hD0⟩ := R.ctor_decl hx
  have hdc : ∀ a ∈ (genCi R.g R.rd c).ds, a.looseBVarsBounded 0 = true :=
    fun a ha => (hg.ds (genClsOf R.rd c) a ha).2
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have htyB : Expr.fvarsBelow R.g.pre.length (genCtorAt R.g R.rd c j).tyD :=
    Expr.fvarsBelow_mono (by omega) (hg.tyD (genClsOf R.rd c) _ hxm).1.fvarsBelow
  let C := genCls mC.M ψ R.g R.rd DB Dc mc cvc
  let A := genCi R.g R.rd c
  let n := (C.D c).nP + (C.D c).nF (C.m c) j
  have hRd := genClsReadS_run hg L O ψ hc
  have ⟨hD, hmk, hjD, hname, hfield, iT, hf⟩ := genRun_ctor_cls R mC L hM O ψ hc hctor
  rw [← hname] at hf
  have hrec := mC.lfp_ok _ hD
  have ⟨_, _, _, _, hf', bs, args, hstrip⟩ := hrec.2.2.2.2.1.2 _ hmk j hjD
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hf.symm.trans hf'))
  have hs : (ctor.1.type.stripPis n).isSome = true := by
    unfold n C
    rw [hstrip]
    rfl
  have hhd : ConstHead (piBody n ctor.1.type) := by
    rw [← stripPis_snd_eq_piBody _ hstrip]
    exact ⟨_, _, by rw [Expr.getAppFn_mkAppN]; rfl⟩
  have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf)
  have hty : ctor.1.type.constsResolve envC = true := hwf.2.2.1
  have hT0 : RNF envC (ConLeche.targetCtorAt A ctor.1) := by
    apply RNF.of_constsResolve
    unfold ConLeche.targetCtorAt
    split
    · exact hty
    · rw [ConLeche.Expr.constsResolve_instantiateLevelParams]; exact hty
  have ⟨hlev, hs0, hc0, hlevA, hlvl⟩ :
      DeclaredLev mC.M ψ (C.ψ c) (C.D c).nP (ConLeche.targetCtorAt A ctor.1) ctor.1.type ∧
      ((ConLeche.targetCtorAt A ctor.1).stripPis n).isSome = true ∧
      ConstHead (piBody n (ConLeche.targetCtorAt A ctor.1)) ∧
      (∀ σ ρ, (piBody n (ConLeche.targetCtorAt A ctor.1)).getAppArgs.map (eval mC.M ψ σ ρ) =
        (piBody n ctor.1.type).getAppArgs.map (eval mC.M (C.ψ c) σ ρ)) ∧
      A.lvls.map (Level.eval ψ) = (C.D c).lps.map (C.ψ c) := by
    unfold A C
    cases hm : (genCi R.g R.rd c).member with
    | some t =>
      have hms : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
        simp only [genCi] at hm
        rw [hm]
        rfl
      have ⟨h1, h2, _, _⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
        (mc := mc) (cvc := cvc) hms
      have ⟨_, _, hlv, _, _⟩ := L.mem c hc t hm
      rw [h1, h2, show ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 = ctor.1.type by
        simp [ConLeche.targetCtorAt, hm]]
      refine ⟨declared_lev_member mC.M ψ DB.nP ctor.1.type, hs, hhd, fun _ _ => rfl, ?_⟩
      rw [hlv, List.map_map]
      rfl
    | none =>
      have ⟨hrec', hul, _, _, _⟩ := O c hc hm
      have ⟨h1, h2, _, _⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
        (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
      have ⟨_, _, _, _, hlpC, hlpI⟩ := hrec'.ctor_at hctor
      have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
      have hul' : (genCi R.g R.rd c).lvls.length = ctor.1.levelParams.length := by
        rw [hul, hlpI, hlpC]
      have hψ : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c = Level.assign ctor.1.levelParams
          ((genCi R.g R.rd c).lvls.map (Level.eval ψ)) := by
        rw [h2, hlpI, ← hlpC]; rfl
      simp only [ConLeche.targetCtorAt, hm, hψ, h1]
      refine ⟨declared_lev_out mC.M ψ (Dc c).nP hul' hdef, stripPis_instLevels _ _ _ hs,
        ?_, ?_, ?_⟩
      · rw [piBody_instLevels]
        have ⟨I, us, hI⟩ := hhd
        exact ⟨I, _, by rw [ConLeche.Expr.getAppFn_instantiateLevelParams, hI]; rfl⟩
      · intro σ ρ
        rw [piBody_instLevels, ConLeche.Expr.getAppArgs_instantiateLevelParams, List.map_map]
        refine List.map_congr_left fun e he => ?_
        exact eval_instLevels_assign hul' (alpd_getAppArgs _
          (piBody_allLevelParamsDefined _ hdef) e he) ρ
      · rw [← hlpC]
        exact (map_assign_self (by rw [hlpC, ← hlpI]; exact hrec'.hnd) (by simp [hul'])).symm
  have hn := hnF.trans hfield
  refine ⟨?_, ?_, ?_, hlvl, hn, RNF.instPisWith (genRun_ds_rnf R hc) hT0 hD0⟩
  · intro xs hxl hl fs
    have hT := declared_reads mC hD hmk hjD hf hs hlev hs0 hdc hRd.hlen hD0
      (hRd.ps_eq xs hxl).symm hl.2
    rw [hn]
    exact hT.1.fitsS_iff
  · intro fvs res hop xs hxl hl fs hfs
    have hfl : fs.length = (C.D c).nF (C.m c) j := hfs.length_eq
    have ⟨hcK, hK⟩ := getAppArgs_instPisWith (M := mC.M) (φ := ψ) (setFs σ₀ 0 xs)
      A.ds ((C.D c).nF (C.m c) j) hD0 hdc (by rw [hRd.hlen]; exact hs0)
      (by rw [hRd.hlen]; exact hc0)
    rw [← hn] at hcK
    have ⟨_, hB⟩ := getAppArgs_openPisAtFvars (M := mC.M) (φ := ψ) ρ₀ (genCtorAt R.g R.rd c j).nF
      (setFs σ₀ 0 xs) hop htyB hcK
    have hσ : setFs σ₀ 0 (xs ++ fs) = setFs (setFs σ₀ 0 xs) R.g.pre.length fs := by
      rw [setFs_append, Nat.zero_add, hxl]
    have hnpc : A.nPc = A.ds.length := R.cls_nPc (genClsOf R.rd c)
    rw [List.map_drop, hσ, hB fs (by rw [hfl, hn]), hn, hK ρ₀ fs hfl, ← hRd.ps_eq xs hxl,
      hnpc, hRd.hlen]
    unfold n A C at hlevA
    change ((piBody ((C.D c).nP + (C.D c).nF (C.m c) j) (ConLeche.targetCtorAt
      (genCi R.g R.rd c) ctor.1)).getAppArgs.map (eval mC.M ψ (setFs σ₀ 0 xs)
      (pushList fs (pushList (C.ps c xs) ρ₀)))).drop (C.D c).nP = _
    rw [hlevA, piBody_add, ← List.map_drop]
    rw [← hrec.2.2.2.2.2.2 _ hmk j hjD ctor.1 iT hf (C.ψ c) (C.ps c xs) fs hl.2 hfs]
    have hfv : ctor.1.type.hasFvar = false := hwf.1
    refine List.map_congr_left fun a ha => eval_fvar_irrel (hasFvar_getAppArgs _
      (hasFvar_piBody _ (hasFvar_piBody _ hfv)) a (List.mem_of_mem_drop ha)) _ _ _
  · change mC.M _ (A.lvls.map (Level.eval ψ)) = mC.M _ ((C.D c).lps.map (C.ψ c))
    rw [hcv, hname, hlvl]

end ConLeche.Model
