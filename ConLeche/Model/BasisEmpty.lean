module

public import ConLeche.Model.BasisStep
public import ConLeche.Model.BasisLfp
public import ConLeche.Semantics.BasisTypes
public import ConLeche.Semantics.Decl

public section

/-!
# The `Empty` block on values (task NOTERM, L4)

`Model/BasisEmpty.lean` on `EnvModel`.  `Empty` is valued `∅`, `Empty.rec.{u}` is valued
`emptyRecV u`; their type laws are `eval_emptyA_type`/`eval_emptyRecA_type` and the set-level
memberships (`SetModel/BasisTypes.lean`), so nothing is spelled and nothing is read.  The block
records its lfp clause (`emptyLfp`) once both constants are stored.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀ emptyI emptyRecA
  emptyName)

universe w

variable {V : Type w} [SetTheory V] {env : Env}

/-! ## The type laws -/

/-- **`Empty`'s type law**: `∅ : Sort 1`. -/
theorem constTy_emptyI {M : Name → List Nat → V} (hE : M emptyName [] = empty) :
    ConstTy M emptyI := by
  intro vals hl
  obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
  refine ⟨⟨by show WellDenoted M _ σ₀ ρ₀ (.sort _); simp,
    (IsTy_univ 1 : IsTy (univ 1 : V))⟩, ?_⟩
  show M emptyName [] ∈ˢ (univ 1 : V)
  rw [hE]; exact empty_mem_univ 1

/-- A one-parameter constant's level value, positionally. -/
theorem assign_one {p : Name} {vals : List Nat} (hl : vals.length = [p].length) :
    Level.assign [p] vals p = vals.getD 0 0 := by
  match vals, hl with
  | [u], _ => simp [Level.assign]

/-- **`Empty.rec`'s type law**: `emptyRecV u` inhabits `emptyRecTyV u`. -/
theorem constTy_emptyRecA {M : Name → List Nat → V} (hE : M emptyName [] = empty)
    (hR : ∀ vals : List Nat, M (emptyName.str "rec") vals = emptyRecV V (vals.getD 0 0)) :
    ConstTy M emptyRecA := by
  intro vals hl
  refine ⟨⟨WD_emptyRecA_type hE, by rw [eval_emptyRecA_type hE]; exact IsTy_piV⟩, ?_⟩
  rw [eval_emptyRecA_type hE]
  show M (emptyName.str "rec") vals ∈ˢ _
  have hl' : vals.length = [ConLeche.BasisDSL.uN].length := hl
  rw [hR, show emptyRecA.toConstantVal.levelParams = [ConLeche.BasisDSL.uN] from rfl, assign_one hl']
  exact emptyRecV_mem_ty V _

/-! ## The block -/

/-- The `Empty` former's cons is well formed. -/
theorem envWF_emptyI (hwf : EnvWF env) : EnvWF (env.consC emptyI) :=
  EnvWF.cons (by decide) hwf ⟨rfl, rfl, rfl, rfl,
    (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
    (by intro _ _ h _; cases h; decide)

/-- The `Empty.rec` cons is well formed, `Empty` stored. -/
theorem envWF_emptyRecA {env : Env} (hwf : EnvWF env)
    (hE : env.find? emptyName = some emptyI) : EnvWF (env.consC emptyRecA) := by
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
  show Expr.constsResolve _ emptyRecA.toConstantVal.type = true
  simp only [show emptyRecA.toConstantVal.type
      = Expr.forallE (Expr.forallE (.const emptyName []) (.sort (.param ConLeche.BasisDSL.uN)))
          (Expr.forallE (.const emptyName []) (.app (.bvar 1) (.bvar 0))) from rfl,
    Expr.constsResolve, Bool.and_eq_true, Option.isSome_iff_exists]
  rw [find?_consC_ne (by decide), hE]
  simp

theorem pinnedValS_empty (vals : List Nat) :
    pinnedVal (V := V) emptyName vals = some SetTheory.empty := by
  unfold pinnedVal pinnedValAt
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem pinnedValS_emptyRec (vals : List Nat) :
    pinnedVal (V := V) (emptyName.str "rec") vals = some (emptyRecV V (vals.getD 0 0)) := by
  unfold pinnedVal pinnedValAt
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

/-- The `Empty` leaf. -/
@[expose] noncomputable def emptyVal : List Nat → V := fun _ => SetTheory.empty

/-- The `Empty.rec` leaf. -/
@[expose] noncomputable def emptyRecVal : List Nat → V := fun vals => emptyRecV V (vals.getD 0 0)

/-- **`Empty`, installed.** -/
@[expose] noncomputable def EnvModel.consEmpty (K : ConsTransport V) (m : EnvModel V env)
    (hfresh : env.find? emptyName = none) : EnvModel V (env.consC emptyI) :=
  m.basisCons K emptyVal hfresh (envWF_emptyI m.wf) (by decide) (fun _ _ _ h => nomatch h)
    (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ => BasisHead.of_pin ⟨⟨rfl, by decide, rfl⟩, by intro _ _ _ _ _ h; simp [emptyI] at h,
      fun vals x _ hp => by
        rw [show emptyI.name = emptyName from rfl, pinnedValS_empty] at hp
        exact Option.some.inj hp⟩)
    (constTy_emptyI (by rw [show emptyName = emptyI.name from rfl, MWith_self]; rfl))
    (CtorArity.of_not_ctor fun _ _ _ _ h => nomatch h)
    (natHeadsS_cons_offNat m.laws.nat_heads (agreeOn_MWith _ hfresh) (by decide) (by decide)
      (by decide))
    (eqLawS_cons_fresh m.laws.eq_law (agreeOn_MWith _ hfresh) (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_emptyI m.wf) (agreeOn_MWith _ hfresh)
      fun _ _ _ _ _ h => nomatch h)

/-- **`Empty.rec`, installed** (`Empty` stored, valued `∅`). -/
@[expose] noncomputable def EnvModel.consEmptyRec (K : ConsTransport V) (m : EnvModel V env)
    (hE : env.find? emptyName = some emptyI) (hEv : m.M emptyName [] = SetTheory.empty)
    (hfresh : env.find? (emptyName.str "rec") = none) : EnvModel V (env.consC emptyRecA) :=
  have hag : AgreeOn env m.M (MWith m.M emptyRecA.name emptyRecVal) :=
    agreeOn_MWith (M := m.M) (emptyRecVal (V := V)) hfresh
  have hsome : (env.find? emptyName).isSome = true := by rw [hE]; rfl
  m.basisCons K emptyRecVal hfresh (envWF_emptyRecA m.wf hE) (by decide)
    (fun _ _ _ h => nomatch h) (Or.inl fun _ h => nomatch h)
    (fun _ _ _ _ _ h => by injection h with _ _ _ _ h; subst h; intro r hr; exact nomatch hr)
    (fun _ => BasisHead.of_pin ⟨⟨rfl, by decide, rfl⟩,
      fun _ _ _ _ _ h => by injection h with _ _ _ _ h; subst h; intro r hr; exact (nomatch hr),
      fun vals x _ hp => by
        rw [show emptyRecA.name = emptyName.str "rec" from rfl, pinnedValS_emptyRec] at hp
        exact Option.some.inj hp⟩)
    (constTy_emptyRecA (by rw [← hag _ hsome]; exact hEv)
      (fun vals => by
        rw [show emptyName.str "rec" = emptyRecA.name from rfl, MWith_self]; rfl))
    (CtorArity.of_not_ctor fun _ _ _ _ h => nomatch h)
    (natHeadsS_cons_offNat m.laws.nat_heads hag (by decide) (by decide) (by decide))
    (eqLawS_cons_fresh m.laws.eq_law hag (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_emptyRecA m.wf hE) hag
      fun _ _ _ _ _ h => by injection h with _ _ _ _ h; exact h.symm)

/-- **`Empty`'s lfp records** at an environment storing `Empty` and valuing it `∅`. -/
theorem lfpOkS_empty {M : Name → List Nat → V} (hE : env.find? emptyName = some emptyI)
    (hEv : M emptyName [] = empty) : LfpOk env M (emptyLfp (V := V) emptyName 1) :=
  ⟨emptyLfpS_clause 1 hEv,
    lfp0S_stored ⟨_, _, hE⟩ (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_reads (s := .succ .zero) hE rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl),
    lfp0S_ctorReads (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_caps hE (fun _ h => absurd h Nat.one_ne_zero) rfl
      (fun j hj => absurd hj (Nat.not_lt_zero j)),
    lfp0S_ctorRes (fun j hj => absurd hj (Nat.not_lt_zero j))⟩

/-- **The `Empty` block, installed** (`BasisInstallRun` at `emptyK`): a model of the installed
environment agreeing with the prefix's, recording `Empty`'s clause. -/
theorem basisS_emptyK (K : ConsTransport V) (m : EnvModel V env) {env₂ : Env}
    (h : ConLeche.Semantics.BasisInstallRun env ConLeche.BasisKind.emptyK.installed env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧
      m'.lfpBlocks = emptyLfp (V := V) emptyName 1 :: m.lfpBlocks := by
  rw [show ConLeche.BasisKind.emptyK.installed = [emptyI, emptyRecA] from rfl] at h
  obtain ⟨h1, h2, hnil⟩ := h
  subst hnil
  have hf1 : env.find? emptyName = none := Option.isNone_iff_eq_none.mp h1
  let m1 := m.consEmpty K hf1
  have hE : (env.consC emptyI).find? emptyName = some emptyI :=
    ConLeche.Env.find?_cons_self emptyI env
  have hEv : m1.M emptyName [] = empty := by
    show MWith m.M emptyI.name emptyVal emptyName [] = empty
    rw [show emptyName = emptyI.name from rfl, MWith_self]; rfl
  have hf2 : (env.consC emptyI).find? (emptyName.str "rec") = none :=
    Option.isNone_iff_eq_none.mp h2
  let m2 := m1.consEmptyRec K hE hEv hf2
  have hag1 : AgreeOn env m.M m1.M := by
    rw [show m1.M = MWith m.M emptyI.name emptyVal from rfl]
    exact agreeOn_MWith _ hf1
  have hag2 : AgreeOn (env.consC emptyI) m1.M m2.M := by
    rw [show m2.M = MWith m1.M emptyRecA.name emptyRecVal from rfl]
    exact agreeOn_MWith _ hf2
  have hE2 : ((env.consC emptyI).consC emptyRecA).find? emptyName = some emptyI := by
    rw [find?_consC_ne (by decide)]; exact hE
  have hEv2 : m2.M emptyName [] = empty := by
    rw [← hag2 _ (by rw [hE]; rfl)]; exact hEv
  refine ⟨{ m2 with
      lfpBlocks := emptyLfp emptyName 1 :: m2.lfpBlocks
      lfp_ok := fun D hD => by
        rcases List.mem_cons.mp hD with rfl | h'
        · exact lfpOkS_empty hE2 hEv2
        · exact m2.lfp_ok D h' }, fun n hn => ?_, rfl⟩
  have hn1 : ((env.consC emptyI).find? n).isSome = true := by
    rw [ConLeche.Env.find?_cons_of_isSome hf1 hn]; exact hn
  exact (hag1 n hn).trans (hag2 n hn1)

end ConLeche.Model
