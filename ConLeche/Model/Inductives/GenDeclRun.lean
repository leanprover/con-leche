module

public import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.Deep
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenCallKit
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockReadS
import ConLeche.Model.Inductives.GenExtraRows
import ConLeche.Verify.InstLevels

public section

/-!
# The declared constructors' readings at a run (Gen bulk phase 2, sub-lane G5)

`genRun_decl` — `GenStageInputsS.decl` (`GenRecStageRun.lean`): every class's `j`-th declared
constructor reads as its clause (`GenDeclS`, `genDeclS_of`), with every syntactic input of
`genDeclS_of` from the run (`GenRecRun.ctor_decl`: `ClassCtorRun.hD`), the clause records
(`LfpCtorReadsS`/`LfpCapsS` of the class's datum, `TgtOutClsS.ctor_at`), the block's links
(`GenBlockLinkS`, `GenOutLinkS`, `GenMemCtorsS`) and the environment's well-formedness; the
result indices' reading (`GenDeclResS`) stays the block install's.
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

/-- A recorded clause's constructor `j` of member `t`: stored at the clause's parameter and
field counts, with its binders. -/
theorem lfp_ctor_stored {env : Env} {m : EnvModelS V env} {D : LfpDatumS V} (hD : D ∈ m.lfpBlocks)
    {t j : Nat} (ht : t < D.k) (hj : j < D.nctors t) :
    ∃ cv iT, env.find? (D.ctorName t j) = some (.ctorInfo cv D.nP (D.nF t j) iT) ∧
      (cv.type.stripPis (D.nP + D.nF t j)).isSome = true := by
  obtain ⟨-, -, -, ⟨-, hrdC⟩, ⟨-, hcC⟩⟩ := m.lfp_ok D hD
  obtain ⟨cv, iT, hf, -⟩ := hrdC t ht j hj
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hs⟩ := hcC t ht j hj
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl, -⟩ : cv = cv' ∧ D.nP = nPc ∧ D.nF t j = nF ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  exact ⟨cv, iT, hf, by rw [hs]; rfl⟩

/-- **`GenStageInputsS.decl` at a run**: every class's declared constructors read as the
clause's, from the run, the records, the links and `GenDeclResS`. -/
theorem genRun_decl
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLinkS mC R.g R.rd out.length DB)
    (O : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hres : ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclResS mC ψ R.g R.rd (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) c j) :
    ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclS mC ψ R.g R.rd (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) c j := by
  intro ψ c hc j hj
  -- the generator's constructor and the major's
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  obtain ⟨ctor, hctor, hcv, hnF, hD0⟩ := R.ctor_decl hx
  have hdc : ∀ a ∈ (genCi R.g R.rd c).ds, a.looseBVarsBounded 0 = true :=
    fun a ha => (hg.ds (genClsOf R.rd c) a ha).2
  simp only [TgtClsS.nCt] at hj
  cases hm : (genCi R.g R.rd c).member with
  | some t =>
    have hs' : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs'
    have hmt : (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c = t := by
      rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨ht, -, hlv, hds, -⟩ := L.mem c hc t hm
    have hjD : j < DB.nctors t := by rw [h1, hmt] at hj; exact hj
    obtain ⟨cv, iT, hf, hs⟩ := lfp_ctor_stored L.hD ht hjD
    obtain ⟨hnm, nP', iT', hf'⟩ := (hM c hc t hm).2 j ctor hctor
    rw [hnm] at hf
    rw [hf] at hf'
    obtain ⟨rfl, -, hnF', -⟩ : cv = ctor.1 ∧ DB.nP = nP' ∧ DB.nF t j = ctor.2 ∧ iT = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 = ctor.1.type := by
      simp [ConLeche.targetCtorAt, hm]
    refine genDeclS_of (C := genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (T0 := ctor.1.type)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; exact L.hD
    · rw [h1, hmt]; exact ht
    · simp only [TgtClsS.nCt]; rw [h1, hmt]; exact hjD
    · rw [h1, hmt, hnm]; exact hf
    · rw [h1, hmt]; exact hs
    · rw [h2, h1]; exact declared_lev_member mC.M ψ DB.nP ctor.1.type
    · rw [h1, hmt]; exact hs
    · rw [h1, hds, hg.params_len, L.nP]
    · rw [← hT0]; exact hD0
    · rw [h1, hmt, hnF, hnF']
    · rw [h1, hmt, hcv, hnm]
    · rw [h1, h2, hlv, List.map_map]; rfl
    · exact (genClsReadS_member (Dc := Dc) (mc := mc) (cvc := cvc) (ψ := ψ) hg L hc hm).ps_eq
    · have := hres ψ c hc j (by simp only [TgtClsS.nCt]; rw [h1, hmt]; exact hjD)
      exact this
  | none =>
    obtain ⟨hrec, hul, hlen, hidx, hids⟩ := O c hc hm
    obtain ⟨h1, h2, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    obtain ⟨hjD, ⟨iT, hf⟩, hnPc, hnF', hlpC, hlpI⟩ := hrec.ctor_at hctor
    obtain ⟨cv0, iT0, hf0, hs0⟩ := lfp_ctor_stored hrec.hD hrec.hmm hjD
    rw [hf] at hf0
    obtain ⟨rfl, -⟩ : ctor.1 = cv0 ∧ iT = iT0 := by
      injection hf0 with h; injection h with h1 h2 h3 h4; exact ⟨h1, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 =
        ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls := by
      simp [ConLeche.targetCtorAt, hm]
    have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf)
    have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
    have hul' : (genCi R.g R.rd c).lvls.length = ctor.1.levelParams.length := by
      rw [hul, hlpI, hlpC]
    have hψ : (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).ψ c = Level.assign ctor.1.levelParams
        ((genCi R.g R.rd c).lvls.map (Level.eval ψ)) := by
      rw [h2, hlpI, ← hlpC]; rfl
    have hname := ConLeche.Env.find?_name hf
    refine genDeclS_of (C := genClsS mC.M ψ R.g R.rd DB Dc mc cvc)
      (T0 := ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; exact hrec.hD
    · rw [h1, h3]; exact hrec.hmm
    · simp only [TgtClsS.nCt]; rw [h1, h3]; exact hjD
    · rw [h1, h3, ← hnPc, ← hnF']; exact hf
    · rw [h1, h3]; exact hs0
    · rw [hψ, h1]; exact declared_lev_out mC.M ψ (Dc c).nP hul' hdef
    · rw [h1, h3]; exact stripPis_instLevels _ _ _ hs0
    · rw [h1]; exact hlen
    · rw [← hT0]; exact hD0
    · rw [h1, h3, hnF, hnF']
    · rw [h1, h3, hcv]; exact hname
    · rw [h1, hψ, ← hlpC]
      exact (map_assign_self (by rw [hlpC, ← hlpI]; exact hrec.hnd)
        (by simp [hul'])).symm
    · exact (genClsReadS_out (DB := DB) (ψ := ψ) hm hrec hul hlen hidx (hids ψ)).ps_eq
    · have := hres ψ c hc j (by simp only [TgtClsS.nCt]; rw [h1, h3]; exact hjD)
      exact this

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

theorem fvarsBelow_getAppArgs {d : Nat} :
    ∀ (e : Expr), Expr.fvarsBelow d e → ∀ a ∈ e.getAppArgs, Expr.fvarsBelow d a
  | .app f a, h, b, hb => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact fvarsBelow_getAppArgs f h.1 b hb
    · exact h.2
  | .bvar _, _, _, hb | .fvar _ _, _, _, hb | .sort _, _, _, hb | .const _ _, _, _, hb
  | .lam _ _, _, _, hb | .forallE _ _, _, _, hb | .letE _ _ _, _, _, hb | .lit _, _, _, hb
  | .proj _ _ _, _, _, hb => by simp [Expr.getAppArgs] at hb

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
        (fvarsBelow_getAppArgs _ (fvarsBelow_piBodyE n hb.2) e he)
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

/-- **The block install's statement on the result indices** (to be added to `LfpCtorReadsS`):
a recorded clause's result indices of constructor `j` of member `c`, at fields fitting the
clause's fields at the carrier's holes, are the stored constructor type's conclusion arguments
past the parameters, read under the parameters and the fields. -/
@[expose] def LfpResIdxS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps fs : List V), FitsS (D.params ψ) ps →
    FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs → ∀ σ : Nat → V,
      ((piBody (D.nF c j) (piBody D.nP cv.type)).getAppArgs.drop D.nP).map
          (eval M ψ σ (pushList fs (pushList ps ρ₀))) =
        D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs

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

variable {env : Env} {m : EnvModelS V env} {ψ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {C : TgtClsS V} {c j : Nat}

/-- **`GenDeclResS` from the block install's `LfpResIdxS`**: the declared type `x.tyD =
instPisWith ds T0`, opened at the rule prefix, has as its conclusion's index arguments the
stored constructor type's (`getAppArgs_openPisAtFvars`, `getAppArgs_instPisWith`, the levels
`hlevA`), read at the class's parameters and the fields. -/
theorem genDeclResS_of (hmk : C.m c < (C.D c).k) (hj : j < C.nCt c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? ((C.D c).ctorName (C.m c) j) =
      some (.ctorInfo cv (C.D c).nP ((C.D c).nF (C.m c) j) iT))
    {T0 : Expr} (hs0 : (T0.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true)
    (hc0 : ConstHead (piBody ((C.D c).nP + (C.D c).nF (C.m c) j) T0))
    (hlevA : ∀ (σ : Nat → V) (ρ : ConLeche.BVarIdx → V),
      (piBody ((C.D c).nP + (C.D c).nF (C.m c) j) T0).getAppArgs.map (eval m.M ψ σ ρ) =
        (piBody ((C.D c).nP + (C.D c).nF (C.m c) j) cv.type).getAppArgs.map
          (eval m.M (C.ψ c) σ ρ))
    (hdc : ∀ a ∈ (genCi g rd c).ds, a.looseBVarsBounded 0 = true)
    (hdl : (genCi g rd c).ds.length = (C.D c).nP)
    (hD0 : ConLeche.instPisWith (genCi g rd c).ds T0 = some (genCtorAt g rd c j).tyD)
    (hnF : (genCtorAt g rd c j).nF = (C.D c).nF (C.m c) j)
    (htyB : Expr.fvarsBelow g.pre.length (genCtorAt g rd c j).tyD)
    (hps : ∀ xs : List V, xs.length = g.pre.length →
      C.ps c xs = (genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀))
    (hnpc : (genCi g rd c).nPc = (C.D c).nP)
    (hres : LfpResIdxS env m.M (C.D c)) : GenDeclResS m ψ g rd C c j := by
  intro fvs res hop xs hxl hl fs hfs
  have hfl : fs.length = (C.D c).nF (C.m c) j := hfs.length_eq
  obtain ⟨hcK, hK⟩ := getAppArgs_instPisWith (M := m.M) (φ := ψ) (setFs σ₀ 0 xs)
    (genCi g rd c).ds ((C.D c).nF (C.m c) j) hD0 hdc (by rw [hdl]; exact hs0)
    (by rw [hdl]; exact hc0)
  rw [← hnF] at hcK
  obtain ⟨-, hB⟩ := getAppArgs_openPisAtFvars (M := m.M) (φ := ψ) ρ₀ (genCtorAt g rd c j).nF
    (setFs σ₀ 0 xs) hop htyB hcK
  have hσ : setFs σ₀ 0 (xs ++ fs) = setFs (setFs σ₀ 0 xs) g.pre.length fs := by
    rw [setFs_append, Nat.zero_add, hxl]
  have hjD : j < (C.D c).nctors (C.m c) := hj
  rw [List.map_drop, hσ, hB fs (by rw [hfl, hnF]), hnF, hK ρ₀ fs hfl, ← hps xs hxl, hdl,
    hlevA, piBody_add, ← List.map_drop, hnpc]
  exact hres (C.m c) hmk j hjD cv iT hf (C.ψ c) (C.ps c xs) fs hl.2 hfs _

end ResIdxRun

/-- A recorded clause's stored constructor type concludes in a constant-headed spine. -/
theorem lfp_ctor_head {env : Env} {m : EnvModelS V env} {D : LfpDatumS V} (hD : D ∈ m.lfpBlocks)
    {t j : Nat} (ht : t < D.k) (hj : j < D.nctors t) {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName t j) = some (.ctorInfo cv D.nP (D.nF t j) iT)) :
    ConstHead (piBody (D.nP + D.nF t j) cv.type) := by
  obtain ⟨-, -, -, -, ⟨-, hcC⟩⟩ := m.lfp_ok D hD
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hs⟩ := hcC t ht j hj
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl, -⟩ : cv = cv' ∧ D.nP = nPc ∧ D.nF t j = nF ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  rw [piBody_of_stripPis _ _ hs]
  exact ⟨_, _, by rw [Expr.getAppFn_mkAppN]; rfl⟩

/-- **The declared result indices at a run** (`GenDeclResS` at every class), from the block
install's `LfpResIdxS` at every recorded block and the classes' parameter counts. -/
theorem genRun_declRes
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLinkS mC R.g R.rd out.length DB)
    (O : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hlres : ∀ D ∈ mC.lfpBlocks, LfpResIdxS envC mC.M D)
    (hnpc : ∀ c, c < out.length → (genCi R.g R.rd c).nPc = (genCi R.g R.rd c).ds.length) :
    ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclResS mC ψ R.g R.rd (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) c j := by
  intro ψ c hc j hj
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  have hxm : genCtorAt R.g R.rd c j ∈ R.g.ctors.getD (genClsOf R.rd c) [] :=
    List.mem_of_getElem? hx
  obtain ⟨ctor, hctor, hcv, hnF, hD0⟩ := R.ctor_decl hx
  have hdc : ∀ a ∈ (genCi R.g R.rd c).ds, a.looseBVarsBounded 0 = true :=
    fun a ha => (hg.ds (genClsOf R.rd c) a ha).2
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have htyB : Expr.fvarsBelow R.g.pre.length (genCtorAt R.g R.rd c j).tyD :=
    Expr.fvarsBelow_mono (by omega) (hg.tyD (genClsOf R.rd c) _ hxm).1.fvarsBelow
  simp only [TgtClsS.nCt] at hj
  cases hm : (genCi R.g R.rd c).member with
  | some t =>
    have hs' : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs'
    have hmt : (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c = t := by
      rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨ht, -, -, hds, -⟩ := L.mem c hc t hm
    have hjD : j < DB.nctors t := by rw [h1, hmt] at hj; exact hj
    obtain ⟨cv, iT, hf, hs⟩ := lfp_ctor_stored L.hD ht hjD
    obtain ⟨hnm, nP', iT', hf'⟩ := (hM c hc t hm).2 j ctor hctor
    have hf0 := hf
    rw [hnm] at hf0
    rw [hf0] at hf'
    obtain ⟨rfl, -, hnF', -⟩ : cv = ctor.1 ∧ DB.nP = nP' ∧ DB.nF t j = ctor.2 ∧ iT = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 = ctor.1.type := by
      simp [ConLeche.targetCtorAt, hm]
    have hdl : (genCi R.g R.rd c).ds.length = DB.nP := by rw [hds, hg.params_len, L.nP]
    refine genDeclResS_of (C := genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (T0 := ctor.1.type)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ htyB ?_ ?_ ?_
    · rw [h1, hmt]; exact ht
    · simp only [TgtClsS.nCt]; rw [h1, hmt]; exact hjD
    · rw [h1, hmt]; exact hf
    · rw [h1, hmt]; exact hs
    · rw [h1, hmt]; exact lfp_ctor_head L.hD ht hjD hf
    · intro σ ρ; rw [h2]
    · rw [h1]; exact hdl
    · rw [← hT0]; exact hD0
    · rw [h1, hmt, hnF, hnF']
    · exact (genClsReadS_member (Dc := Dc) (mc := mc) (cvc := cvc) (ψ := ψ) hg L hc hm).ps_eq
    · rw [h1, hnpc c hc, hdl]
    · rw [h1]; exact hlres DB L.hD
  | none =>
    obtain ⟨hrec, hul, hlen, hidx, hids⟩ := O c hc hm
    obtain ⟨h1, h2, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    obtain ⟨hjD, ⟨iT, hf⟩, hnPc, hnF', hlpC, hlpI⟩ := hrec.ctor_at hctor
    rw [hnPc, hnF'] at hf
    obtain ⟨cv0, iT0, hf0, hs0⟩ := lfp_ctor_stored hrec.hD hrec.hmm hjD
    rw [hf] at hf0
    obtain ⟨rfl, -⟩ : ctor.1 = cv0 ∧ iT = iT0 := by
      injection hf0 with h; injection h with h1 h2 h3 h4; exact ⟨h1, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 =
        ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls := by
      simp [ConLeche.targetCtorAt, hm]
    have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf)
    have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
    have hul' : (genCi R.g R.rd c).lvls.length = ctor.1.levelParams.length := by
      rw [hul, hlpI, hlpC]
    have hψ : (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).ψ c = Level.assign ctor.1.levelParams
        ((genCi R.g R.rd c).lvls.map (Level.eval ψ)) := by
      rw [h2, hlpI, ← hlpC]; rfl
    have hhd := lfp_ctor_head hrec.hD hrec.hmm hjD hf
    refine genDeclResS_of (C := genClsS mC.M ψ R.g R.rd DB Dc mc cvc)
      (T0 := ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ htyB ?_ ?_ ?_
    · rw [h1, h3]; exact hrec.hmm
    · simp only [TgtClsS.nCt]; rw [h1, h3]; exact hjD
    · rw [h1, h3]; exact hf
    · rw [h1, h3]; exact stripPis_instLevels _ _ _ hs0
    · rw [h1, h3, piBody_instLevels]
      obtain ⟨I, us, hI⟩ := hhd
      exact ⟨I, _, by rw [ConLeche.Expr.getAppFn_instantiateLevelParams, hI]; rfl⟩
    · intro σ ρ
      rw [hψ, h1, h3, piBody_instLevels, ConLeche.Expr.getAppArgs_instantiateLevelParams, List.map_map]
      refine List.map_congr_left fun e he => ?_
      exact eval_instLevels_assign hul' (alpd_getAppArgs _
        (piBody_allLevelParamsDefined _ hdef) e he) ρ
    · rw [h1]; exact hlen
    · rw [← hT0]; exact hD0
    · rw [h1, h3, hnF, hnF']
    · exact (genClsReadS_out (DB := DB) (ψ := ψ) hm hrec hul hlen hidx (hids ψ)).ps_eq
    · rw [h1, hnpc c hc, hlen]
    · rw [h1]; exact hlres (Dc c) hrec.hD

/-- **`GenStageInputsS.decl` at a run, with the result indices from the block install's
`LfpResIdxS`.** -/
theorem genRun_decl_lfp
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLinkS mC R.g R.rd out.length DB)
    (O : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hlres : ∀ D ∈ mC.lfpBlocks, LfpResIdxS envC mC.M D)
    (hnpc : ∀ c, c < out.length → (genCi R.g R.rd c).nPc = (genCi R.g R.rd c).ds.length) :
    ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclS mC ψ R.g R.rd (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) c j :=
  genRun_decl R mC hg L O hM (genRun_declRes R mC hg L O hM hlres hnpc)

/-! ## The `ih` index counts -/

set_option maxHeartbeats 1600000 in
-- the stored type opened twice (to the minor slot, then to the `ih` binder), the binder's
-- motive application inverted: one long syntactic chain
/-- **`GenStageInputsS.idxLen` at a run**: from the stored type's inference. -/
theorem genRun_idxLen
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hwf : ConLeche.EnvWF envC) (hg : ConLeche.ClassGenScoped R.g) (hnd : GenCtorNamesS R.g) :
    ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
    ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
    ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
      R.g.pre.length = some (fvs, res) →
    ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
    R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
    idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx := by
  intro c hc j hj q hq fvs ws bs idx res hop hws hparts
  generalize hxdef : genCtorAt R.g R.rd c j = x at hq hop hws hparts
  -- the stored type and the rule
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, hT, -, -, hok, hrules⟩ := R.out_at hc
  have hgc : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  rw [hgc] at hj
  have hxe : x = (R.g.ctors.getD cls [])[j] := by
    rw [← hxdef, genCtorAt, hgc, List.getD_eq_getElem?_getD (l := R.g.ctors.getD cls []),
      List.getElem?_eq_getElem hj, Option.getD_some]
  obtain ⟨-, -, -, hTf, -, -, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok
  change gty.hasFvar = false at hTf
  change ConLeche.inferTypeCore .verified false envC 0 gty = .ok S at hinf
  obtain ⟨-, hall⟩ := ConLeche.classRulesOk_run hrules
  obtain ⟨gen, -, -, hgen, -⟩ := hall j _ (List.getElem?_eq_getElem hj)
  rw [← hxe] at hgen
  obtain ⟨s, _fvs0, _res0, _ws0, _ihs0, hslot, -, -, -, -, -, hihsR⟩ := classGenRule_spec hgen
  have hmem : x ∈ R.g.ctors.getD cls [] := by rw [hxe]; exact List.getElem_mem hj
  have hfind : (R.g.ctors.getD cls []).find? (·.cv.name == x.cv.name) = some x := by
    obtain ⟨x', hx'⟩ : ∃ x', (R.g.ctors.getD cls []).find? (·.cv.name == x.cv.name) = some x' := by
      cases h : (R.g.ctors.getD cls []).find? (·.cv.name == x.cv.name) with
      | some x' => exact ⟨x', rfl⟩
      | none => exact absurd (List.find?_eq_none.mp h _ hmem) (by simp)
    rw [hx', find?_name_self (hnd _) hmem hx']
  -- the recursive field and its callee
  obtain ⟨l, hl, hql⟩ := List.getElem_of_mem hq
  have hqe : x.recs[l]? = some q := by rw [List.getElem?_eq_getElem hl, hql]
  obtain ⟨-, -, r, -, -, -, hr, -⟩ := hihsR l q hqe
  have hlG : R.cvGs.length ≤ R.rd.recCls.length :=
    Nat.le_of_eq (by rw [genRun_recCls_length R, (genRun_lengths R).2])
  obtain ⟨hrc, -⟩ := genRecIdx_spec hr hlG
  have hcal : genClsOf R.rd (genRecIdx R.rd q.2.1) = q.2.1 := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hrc]
  rw [genCi, hcal]
  -- the minor slot's syntax
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨Tm, ws', ihs, hpreT, hTs, hws', hihl, hihE, hihB, -, hTE, hokm⟩ :=
    genMinor_syn hg hs hmem rfl hfind hgen hop
  obtain rfl : ws = ws' := (Option.some.inj (hws'.symm.trans hws)).symm
  obtain ⟨bs', idx', hparts', hmq, hihl'⟩ := hihE l q hqe
  obtain ⟨rfl, rfl⟩ : bs = bs' ∧ idx = idx' := by
    have := hparts.symm.trans hparts'
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this
  -- the callee class's motive type
  have hqm : (q.1, q.2.1, q.2.2) ∈ x.recs := hq
  obtain ⟨hq1, hkind⟩ := ConLeche.ClassGen.recs_mem hqm
  have hkmem : ConLeche.ClassField.recursive q.2.1 q.2.2 ∈ x.kinds := by
    have hk : q.1 < x.kinds.length := by
      rcases Nat.lt_or_ge q.1 x.kinds.length with hk | hk
      · exact hk
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk] at hkind
        exact nomatch hkind
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hkind
    rw [← hkind]; exact List.getElem_mem hk
  obtain ⟨sm, -, hsm⟩ := (hg.order s cls x.cv.name ihs0 hs).2 x hmem rfl q.2.1 q.2.2 hkmem
  obtain ⟨hmotLt, Tmot, hmotTy, hpreMot⟩ := genMot_of hg hsm
  have hends := ConLeche.ClassGen.motiveTy_endsInSort hmotTy
  -- lengths and scoping
  obtain ⟨-, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hkpre : R.g.nP + s < R.g.pre.length := (List.getElem?_eq_some_iff.mp hpreT).1
  have htyD' : ConLeche.ScB R.g.pre.length x.tyD := (hg.tyD cls x hmem).mono (by omega)
  obtain ⟨hfl, hfvs0, -⟩ := ConLeche.ScB.openPis hop htyD'
  have hll : l < ihs.length := by rw [hihl]; exact hl
  have hfvsk : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (R.g.pre.length + k) ty ∧
      ConLeche.ScB (R.g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hwqOf : ∀ q' : Nat × Nat × Nat, q'.1 < x.nF →
      ConLeche.ScB (R.g.pre.length + x.nF) (ws.getD q'.1 default) := fun q' hq' =>
    ConLeche.ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hmem).mono (by omega)) (fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; exact ConLeche.ScB.fvar (by omega) hty) (by omega)
  have hihS : ∀ b ∈ ihs, ConLeche.ScB (R.g.pre.length + x.nF) b := by
    intro b hb
    obtain ⟨l', hl', rfl⟩ := List.getElem_of_mem hb
    obtain ⟨q', hq'⟩ : ∃ q', x.recs[l']? = some q' :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hihl]; exact hl')⟩
    obtain ⟨bs'', idx'', hparts'', hmq', hb''⟩ := hihE l' q' hq'
    rw [List.getElem?_eq_getElem hl'] at hb''
    rw [Option.some.inj hb'']
    have hq1' := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq')).1
    exact (genIh_close hfvsk hq1' (hwqOf q' hq1') hmq' hparts'').2
  -- the stored type opened to its minor slot
  obtain ⟨ifs, maj, -, -, hTE', hnds, hbody⟩ := ConLeche.classGenRecTy_spec hg hT
  have hTb : gty.looseBVarsBounded 0 = true := by
    rw [hTE']; exact ConLeche.closeTelescope_bounded _ 0 _ hnds hbody
  have hTScB : ConLeche.ScB 0 gty := ⟨ConLeche.Expr.WScoped.of_not_hasFvar hTf, hTb⟩
  obtain ⟨xsO, restO, hopT, -, hdomT⟩ := open_of_erasedEq_closeTelescope
    (R.g.pre ++ ifs.map R.g.binder ++ [maj]) 0 _ gty hnds hbody
    (by rw [hTE']; exact ConLeche.Expr.ErasedEq.rfl _)
  obtain ⟨hxsOl, hxsO, -⟩ := ConLeche.ScB.openPis hopT hTScB
  have hkn : R.g.nP + s < (R.g.pre ++ ifs.map R.g.binder ++ [maj]).length := by simp; omega
  have hkO : R.g.nP + s < xsO.length := by rw [hxsOl]; exact hkn
  obtain ⟨t1, -, hinf1, -⟩ := infer_openPis_dom _ hopT hinf (R.g.nP + s) hkn
  rw [Nat.zero_add] at hinf1
  have hnth : ∀ j, j < R.g.pre.length →
      (R.g.pre ++ ifs.map R.g.binder ++ [maj])[j]? = R.g.pre[j]? := fun j hj => by
    rw [List.append_assoc, List.getElem?_append_left hj]
  have hdomO : ∀ j, j < R.g.pre.length →
      ConLeche.Expr.ErasedEq (xsO.getD j default).fvarTypeD (R.g.pre.getD j default) := by
    intro j hj
    have hjO : j < xsO.length := by rw [hxsOl]; simp; omega
    refine hdomT j _ _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjO]; rfl) ?_
    rw [hnth j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hScO : ∀ j, j < xsO.length → ConLeche.ScB j (xsO.getD j default).fvarTypeD := by
    intro j hj
    obtain ⟨ty, hye, hty⟩ := hxsO j _ (List.getElem?_eq_getElem hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hye]
    simpa [ConLeche.Expr.fvarTypeD] using hty
  have hDk : ConLeche.Expr.ErasedEq (xsO.getD (R.g.nP + s) default).fvarTypeD Tm := by
    have := hdomO _ hkpre
    rwa [show R.g.pre.getD (R.g.nP + s) default = Tm by
      rw [List.getD_eq_getElem?_getD, hpreT]; rfl] at this
  have hDkS := hScO _ hkO
  -- the minor domain inferred at the rule prefix, opened there
  have hinf2 : ConLeche.inferTypeCore .verified false envC R.g.pre.length
      (xsO.getD (R.g.nP + s) default).fvarTypeD = .ok t1 := by
    rw [ConLeche.inferTypeCore_depth_inv hwf
      (ConLeche.Expr.WScoped.to_wscopedB (hDkS.mono (by omega)).1)
      (ConLeche.Expr.WScoped.to_wscopedB hDkS.1)]
    exact hinf1
  have hbFs : ∀ p ∈ fvs.map R.g.binder ++ ihs, p.looseBVarsBounded 0 = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact (ConLeche.ScB.openPis_binders (fun _ => rfl) hop htyD' k _
        (List.getElem?_eq_getElem hk)).2
    · exact (hihS p hp).2
  have hne : fvs.map R.g.binder ++ ihs ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_nil] at this
    omega
  obtain ⟨ys, rest2, hop2, -, hdom2⟩ := open_of_erasedEq_closeTelescope (fvs.map R.g.binder ++ ihs)
    R.g.pre.length _ _ hbFs (closeOk_body_bounded hne hokm) (hTE ▸ hDk)
  obtain ⟨hysl, hysS, -⟩ := ConLeche.ScB.openPis hop2 (hDkS.mono (by omega))
  have hkF : x.nF + l < (fvs.map R.g.binder ++ ihs).length := by simp; omega
  obtain ⟨t2, u2, hinf3, hw3⟩ := infer_openPis_dom _ hop2 hinf2 (x.nF + l) hkF
  have hyk : x.nF + l < ys.length := by rw [hysl]; exact hkF
  have hH : ConLeche.Expr.ErasedEq (ys.getD (x.nF + l) default).fvarTypeD
      (closeTelescope (bs.map R.g.binder) (R.g.pre.length + x.nF)
        (Expr.mkAppN (R.g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) := by
    refine hdom2 (x.nF + l) (ys.getD (x.nF + l) default) _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyk]; rfl) ?_
    rw [List.getElem?_append_right (by simp [hfl])]
    simpa [hfl] using hihl'
  have hHS : ConLeche.ScB (R.g.pre.length + (x.nF + l)) (ys.getD (x.nF + l) default).fvarTypeD := by
    obtain ⟨ty, hye, hty⟩ := hysS _ _ (List.getElem?_eq_getElem hyk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyk, Option.getD_some, hye]
    simpa [ConLeche.Expr.fvarTypeD] using hty
  have hHb : Expr.fvarsBelow (R.g.pre.length + x.nF) (ys.getD (x.nF + l) default).fvarTypeD :=
    fvarsBelow_of_erasedEq hH (hihB _ (List.mem_of_getElem? hihl'))
  -- a leaf of the `ih` binder below the rule prefix is a prefix opener with its domain
  have hleafH : ∀ k A, k < R.g.pre.length →
      (k, A) ∈ (ys.getD (x.nF + l) default).fvarTypeD.fvarLeaves →
      A = (xsO.getD k default).fvarTypeD := by
    intro k A hk hlf
    rcases openPis_dom_leaf hop2 hyk hlf with h | ⟨i, -, hi⟩
    · rcases openPis_dom_leaf hopT hkO h with h' | ⟨i', -, hi'⟩
      · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hTf] at h'; exact nomatch h'
      · simp only [Nat.zero_add, Prod.mk.injEq] at hi'
        obtain ⟨rfl, rfl⟩ := hi'
        rfl
    · simp only [Prod.mk.injEq] at hi; omega
  -- the binder's body: inferred at a depth, a sort, the motive applied
  have hbodyB : ∀ (bs₀ : List Expr), bs₀ = bs →
      ∃ (d' : Nat) (rest : Expr) (tr : Expr) (ur : Level),
        ConLeche.Expr.ErasedEq rest
          (Expr.mkAppN (R.g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])) ∧
        ConLeche.inferTypeCore .verified false envC d' rest = .ok tr ∧
        ConLeche.whnf .verified false envC d' tr = .ok (.sort ur) ∧
        ∀ k A, k < R.g.pre.length → (k, A) ∈ rest.fvarLeaves →
          (k, A) ∈ (ys.getD (x.nF + l) default).fvarTypeD.fvarLeaves := by
    intro bs₀ hbs₀
    by_cases hb : bs = []
    · refine ⟨R.g.pre.length + (x.nF + l), (ys.getD (x.nF + l) default).fvarTypeD, t2, u2, ?_,
        hinf3, hw3, fun _ _ _ h => h⟩
      have := hH; rw [hb] at this ⊢; exact this
    ·
      have hw := hwqOf q hq1
      obtain ⟨-, hxs, -⟩ := ConLeche.ClassGen.ihParts_scoped hw (Nat.le_refl _) hparts
      have hok := (genIh_close hfvsk hq1 hw hmq hparts).1
      have hbnd : ∀ p ∈ bs.map R.g.binder, p.looseBVarsBounded 0 = true := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        rw [List.getElem_map]
        obtain ⟨ty, hye, hty⟩ := hxs k _ (List.getElem?_eq_getElem (by simpa using hk))
        exact (ConLeche.ScB.binder R.g hye hty).2
      have hne' : bs.map R.g.binder ≠ [] := by simpa using hb
      obtain ⟨xs3, rest3, hop3, hrest3, -⟩ := open_of_erasedEq_closeTelescope (bs.map R.g.binder)
        (R.g.pre.length + x.nF) _ _ hbnd (closeOk_body_bounded hne' hok) hH
      have hWS : ConLeche.Expr.WScoped (R.g.pre.length + x.nF)
          (ys.getD (x.nF + l) default).fvarTypeD :=
        ConLeche.WScoped.of_fvarsBelow hHS.1 hHb
      have hinfE : ConLeche.inferTypeCore .verified false envC (R.g.pre.length + x.nF)
          (ys.getD (x.nF + l) default).fvarTypeD = .ok t2 := by
        rw [ConLeche.inferTypeCore_depth_inv hwf (ConLeche.Expr.WScoped.to_wscopedB hWS)
          (ConLeche.Expr.WScoped.to_wscopedB hHS.1)]
        exact hinf3
      obtain ⟨n1, hlen3⟩ : ∃ n1, (bs.map R.g.binder).length = n1 + 1 :=
        ⟨bs.length - 1, by have := List.length_pos_iff.mpr hb; simp; omega⟩
      rw [hlen3] at hop3
      obtain ⟨bt, ub, hbt, hub⟩ := ConLeche.inferTypeCore_openPis_body n1 hop3 hinfE
      refine ⟨_, rest3, bt, ub, hrest3, hbt, ConLeche.ensureSortCore_inv hub, ?_⟩
      intro k A hk hlf
      rcases ConLeche.Verify.openPisAtFvars_leaves _ hop3 (k, A) (Or.inl hlf) with h | h
      · exact h
      · obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem h
        obtain ⟨ty', hty'⟩ := ConLeche.openPisAtFvars_index _ _ _ hop3 i xs3[i]
          (List.getElem?_eq_getElem hi)
        rw [hty'] at hfi
        simp only [Expr.fvar.injEq] at hfi
        omega
  obtain ⟨d', rest, tr, ur, hrestE, hinfR, hwR, hleafR⟩ := hbodyB bs rfl
  rw [motVar_eq_genMotPos] at hrestE
  obtain ⟨f', as', rfl, hf', has'⟩ := ConLeche.erasedEq_mkAppN_inv _ hrestE
  match f', hf' with
  | .fvar k A, hf' =>
    simp only [ConLeche.Expr.ErasedEq] at hf'
    subst hf'
    have hlfR : (genMotPos R.g q.2.1, A) ∈ (Expr.mkAppN (.fvar (genMotPos R.g q.2.1) A) as').fvarLeaves :=
      ConLeche.fvarLeaves_mkAppN_head as' (by simp [Expr.fvarLeaves])
    have hA := hleafH _ _ hmotLt (hleafR _ _ hmotLt hlfR)
    have hAE : ConLeche.Expr.ErasedEq A Tmot := by
      have := hdomO _ hmotLt
      rw [show R.g.pre.getD (genMotPos R.g q.2.1) default = Tmot by
        rw [List.getD_eq_getElem?_getD, hpreMot]; rfl] at this
      rw [hA]; exact this
    have hendsA := ConLeche.EndsInSort.of_erasedEq _ hAE hends
    obtain ⟨tf, hinff⟩ := ConLeche.inferTypeCore_mkAppN_fn_inv as' hinfR
    obtain ⟨-, rfl⟩ := ConLeche.Rules.inferTypeCore_fvar_inv hinff
    have := ConLeche.inferTypeCore_mkAppN_endsInSort_len as' hinff hendsA hinfR hwR
    rw [has', List.length_append, List.length_singleton] at this
    omega

end ConLeche.Model
