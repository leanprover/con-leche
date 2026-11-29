module

public import ConLeche.Model.BasisStepS
public import ConLeche.Model.BasisLfpS
public import ConLeche.Semantics.BasisTypesS
public import ConLeche.Semantics.Decl
public import ConLeche.Model.BasisEmptyS

public section

/-!
# The `False` block on values (task NOTERM, L4)

`Model/BasisFalse.lean` on `EnvModelS`: `Model/BasisEmptyS.lean`'s recipe one universe down.
`False` is valued `∅` (in `Sort 0`: the false proposition), `False.rec.{u}` is valued
`emptyRecV u`; the block records its clause `emptyLfpS falseName 0`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀ falseI falseRecA
  falseName)

universe w

variable {V : Type w} [SetTheory V] {env : Env}

/-! ## The type laws -/

/-- **`False`'s type law**: `∅ : Sort 0`. -/
theorem constTy_falseI {M : Name → List Nat → V} (hE : M falseName [] = empty) :
    ConstTyS M falseI := by
  intro vals hl
  obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
  refine ⟨⟨by show WellDenoted M _ σ₀ ρ₀ (.sort _); simp,
    (IsTy_univ 0 : IsTy (univ 0 : V))⟩, ?_⟩
  show M falseName [] ∈ˢ (univ 0 : V)
  rw [hE]; exact empty_mem_univ 0

/-- **`False.rec`'s type law**: `emptyRecV u` inhabits `emptyRecTyV u`. -/
theorem constTy_falseRecA {M : Name → List Nat → V} (hE : M falseName [] = empty)
    (hR : ∀ vals : List Nat, M (falseName.str "rec") vals = emptyRecV V (vals.getD 0 0)) :
    ConstTyS M falseRecA := by
  intro vals hl
  refine ⟨⟨WD_falseRecA_type hE, by rw [eval_falseRecA_type hE]; exact IsTy_piV⟩, ?_⟩
  rw [eval_falseRecA_type hE]
  show M (falseName.str "rec") vals ∈ˢ _
  have hl' : vals.length = [ConLeche.BasisDSL.uN].length := hl
  rw [hR, show falseRecA.toConstantVal.levelParams = [ConLeche.BasisDSL.uN] from rfl, assign_one hl']
  exact emptyRecV_mem_ty V _

/-! ## The block -/

/-- The `False` former's cons is well formed. -/
theorem envWF_falseI (hwf : EnvWF env) : EnvWF (env.consC falseI) :=
  EnvWF.cons (by decide) hwf ⟨rfl, rfl, rfl, rfl,
    (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
    (by intro _ _ h hn; cases h; exact nomatch hn)

/-- The `False.rec` cons is well formed, `False` stored. -/
theorem envWF_falseRecA {env : Env} (hwf : EnvWF env)
    (hE : env.find? falseName = some falseI) : EnvWF (env.consC falseRecA) := by
  refine EnvWF.cons (by decide) hwf ⟨rfl, rfl, ?_, rfl,
    (fun _ _ _ heq => nomatch heq),
    (fun _ _ _ _ _ heq => by
      injection heq with _ _ _ _ h4
      subst h4
      intro r hr; exact nomatch hr)⟩
    (hr := fun _ _ _ _ _ heq => by
      injection heq with _ _ _ _ h4
      subst h4
      intro r hr; exact nomatch hr)
  show Expr.constsResolve _ falseRecA.toConstantVal.type = true
  simp only [show falseRecA.toConstantVal.type
      = Expr.forallE (Expr.forallE (.const falseName []) (.sort (.param ConLeche.BasisDSL.uN)))
          (Expr.forallE (.const falseName []) (.app (.bvar 1) (.bvar 0))) from rfl,
    Expr.constsResolve, Bool.and_eq_true, Option.isSome_iff_exists]
  rw [find?_consC_ne (by decide), hE]
  simp

theorem pinnedValS_false (vals : List Nat) :
    pinnedValS (V := V) falseName vals = some SetTheory.empty := by
  unfold pinnedValS
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem pinnedValS_falseRec (vals : List Nat) :
    pinnedValS (V := V) (falseName.str "rec") vals = some (emptyRecV V (vals.getD 0 0)) := by
  unfold pinnedValS
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

/-- The `False` leaf. -/
@[expose] noncomputable def falseVal : List Nat → V := fun _ => SetTheory.empty

/-- The `False.rec` leaf. -/
@[expose] noncomputable def falseRecVal : List Nat → V := fun vals => emptyRecV V (vals.getD 0 0)

/-- **`False`, installed.** -/
@[expose] noncomputable def EnvModelS.consFalse (K : ConsTransportS V) (m : EnvModelS V env)
    (hfresh : env.find? falseName = none) : EnvModelS V (env.consC falseI) :=
  m.basisCons K falseVal hfresh (envWF_falseI m.wf) (by decide) (fun _ _ _ h => nomatch h)
    (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ => ⟨⟨rfl, by decide, rfl⟩, by intro _ _ _ _ _ h; simp [falseI] at h,
      fun vals x _ hp => by
        rw [show falseI.name = falseName from rfl, pinnedValS_false] at hp
        exact Option.some.inj hp⟩)
    (constTy_falseI (by rw [show falseName = falseI.name from rfl, MWith_self]; rfl))
    (CtorArityS.of_not_ctor fun _ _ _ _ h => nomatch h)
    (natHeadsS_cons_offNat m.laws.nat_heads (agreeOn_MWith _ hfresh) (by decide) (by decide)
      (by decide))
    (eqLawS_cons_fresh m.laws.eq_law (agreeOn_MWith _ hfresh) (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_falseI m.wf) (agreeOn_MWith _ hfresh)
      fun _ _ _ _ _ h => nomatch h)

/-- **`False.rec`, installed** (`False` stored, valued `∅`). -/
@[expose] noncomputable def EnvModelS.consFalseRec (K : ConsTransportS V) (m : EnvModelS V env)
    (hE : env.find? falseName = some falseI) (hEv : m.M falseName [] = SetTheory.empty)
    (hfresh : env.find? (falseName.str "rec") = none) : EnvModelS V (env.consC falseRecA) :=
  have hag : AgreeOn env m.M (MWith m.M falseRecA.name falseRecVal) :=
    agreeOn_MWith (M := m.M) (falseRecVal (V := V)) hfresh
  have hsome : (env.find? falseName).isSome = true := by rw [hE]; rfl
  m.basisCons K falseRecVal hfresh (envWF_falseRecA m.wf hE) (by decide)
    (fun _ _ _ h => nomatch h) (Or.inl fun _ h => nomatch h)
    (fun _ _ _ _ _ h => by injection h with _ _ _ _ h; subst h; intro r hr; exact nomatch hr)
    (fun _ => ⟨⟨rfl, by decide, rfl⟩,
      fun _ _ _ _ _ h => by injection h with _ _ _ _ h; subst h; intro r hr; exact (nomatch hr),
      fun vals x _ hp => by
        rw [show falseRecA.name = falseName.str "rec" from rfl, pinnedValS_falseRec] at hp
        exact Option.some.inj hp⟩)
    (constTy_falseRecA (by rw [← hag _ hsome]; exact hEv)
      (fun vals => by
        rw [show falseName.str "rec" = falseRecA.name from rfl, MWith_self]; rfl))
    (CtorArityS.of_not_ctor fun _ _ _ _ h => nomatch h)
    (natHeadsS_cons_offNat m.laws.nat_heads hag (by decide) (by decide) (by decide))
    (eqLawS_cons_fresh m.laws.eq_law hag (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_falseRecA m.wf hE) hag
      fun _ _ _ _ _ h => by injection h with _ _ _ _ h; exact h.symm)

/-- **`False`'s lfp records** at an environment storing `False` and valuing it `∅`. -/
theorem lfpOkS_false {M : Name → List Nat → V} (hE : env.find? falseName = some falseI)
    (hEv : M falseName [] = empty) : LfpOkS env M (emptyLfpS (V := V) falseName 0) :=
  ⟨emptyLfpS_clause 0 hEv,
    lfp0S_stored ⟨_, _, hE⟩ (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_reads (s := .zero) hE rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl),
    lfp0S_ctorReads (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_caps hE (fun _ _ => rfl) rfl
      (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_ctorRes (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_famPars⟩

/-- **The `False` block, installed** (`BasisInstallRun` at `falseK`): a model of the installed
environment agreeing with the prefix's, recording `False`'s clause. -/
theorem basisS_falseK (K : ConsTransportS V) (m : EnvModelS V env) {env₂ : Env}
    (h : ConLeche.Semantics.BasisInstallRun env ConLeche.BasisKind.falseK.installed env₂) :
    ∃ m' : EnvModelS V env₂, AgreeOn env m.M m'.M ∧
      m'.lfpBlocks = emptyLfpS (V := V) falseName 0 :: m.lfpBlocks := by
  rw [show ConLeche.BasisKind.falseK.installed = [falseI, falseRecA] from rfl] at h
  obtain ⟨h1, h2, hnil⟩ := h
  subst hnil
  have hf1 : env.find? falseName = none := Option.isNone_iff_eq_none.mp h1
  let m1 := m.consFalse K hf1
  have hE : (env.consC falseI).find? falseName = some falseI :=
    ConLeche.Env.find?_cons_self falseI env
  have hEv : m1.M falseName [] = empty := by
    show MWith m.M falseI.name falseVal falseName [] = empty
    rw [show falseName = falseI.name from rfl, MWith_self]; rfl
  have hf2 : (env.consC falseI).find? (falseName.str "rec") = none :=
    Option.isNone_iff_eq_none.mp h2
  let m2 := m1.consFalseRec K hE hEv hf2
  have hag1 : AgreeOn env m.M m1.M := by
    rw [show m1.M = MWith m.M falseI.name falseVal from rfl]
    exact agreeOn_MWith _ hf1
  have hag2 : AgreeOn (env.consC falseI) m1.M m2.M := by
    rw [show m2.M = MWith m1.M falseRecA.name falseRecVal from rfl]
    exact agreeOn_MWith _ hf2
  have hE2 : ((env.consC falseI).consC falseRecA).find? falseName = some falseI := by
    rw [find?_consC_ne (by decide)]; exact hE
  have hEv2 : m2.M falseName [] = empty := by
    rw [← hag2 _ (by rw [hE]; rfl)]; exact hEv
  refine ⟨{ m2 with
      lfpBlocks := emptyLfpS falseName 0 :: m2.lfpBlocks
      lfp_ok := fun D hD => by
        rcases List.mem_cons.mp hD with rfl | h'
        · exact lfpOkS_false hE2 hEv2
        · exact m2.lfp_ok D h' }, fun n hn => ?_, rfl⟩
  have hn1 : ((env.consC falseI).find? n).isSome = true := by
    rw [ConLeche.Env.find?_cons_of_isSome hf1 hn]; exact hn
  exact (hag1 n hn).trans (hag2 n hn1)

end ConLeche.Model
