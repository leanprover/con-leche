module

public import ConLeche.Model.BasisEmpty
import ConLeche.Semantics.BasisRules
public import ConLeche.Model.BasisNatRec

public section

/-!
# The `Nat` block on values (task NOTERM, L4)

`Model/BasisBlocks.lean`'s `Nat` part on `EnvModel`.  `Nat` is valued `ω`, `Nat.zero`
`natzero`, `Nat.succ` `natSuccV`, `Nat.rec.{u}` `natRecV u`; their type laws are
`Semantics/BasisTypes.lean`'s readings and `SetModel/BasisTypes.lean`'s memberships.

* `nat_heads` is bespoke at `Nat.succ`'s cons, where the literal guard becomes true
  (`natHeadsS_natSucc`); at `Nat`'s and `Nat.zero`'s conses the guard is false (the later
  names are not yet stored), at `Nat.rec`'s the three values are the prefix's.
* The block records its lfp clause (`natLfp`) once its constructors are stored
  (`lfpOkS_nat`).
* `Nat.rec`'s two stored rules' fired ι contracts are `Model/BasisNatRec.lean`'s
  (`natRecRows`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀ natI natZeroA natSuccA
  natRecA natName natZeroName natSuccName)

universe w

variable {V : Type w} [SetTheory V] {env : Env}

/-! ## The type laws -/

theorem constTy_natI {M : Name → List Nat → V} (hN : M natName [] = omega) :
    ConstTy M natI := by
  intro vals hl
  obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
  refine ⟨⟨by show WellDenoted M _ σ₀ ρ₀ (.sort _); simp,
    (IsTy_univ 1 : IsTy (univ 1 : V))⟩, ?_⟩
  show M natName [] ∈ˢ (univ 1 : V)
  rw [hN]; exact omega_mem_univ_succ 0

theorem constTy_natZeroA {M : Name → List Nat → V} (hN : M natName [] = omega)
    (hZ : M natZeroName [] = natzero) : ConstTy M natZeroA := by
  intro vals hl
  obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
  refine ⟨⟨WD_natZeroA_type, by rw [eval_natZeroA_type hN]; exact IsTy_omega⟩, ?_⟩
  rw [eval_natZeroA_type hN]
  show M natZeroName [] ∈ˢ _
  rw [hZ]; exact natzero_mem

theorem constTy_natSuccA {M : Name → List Nat → V} (hN : M natName [] = omega)
    (hS : M natSuccName [] = natSuccV V) : ConstTy M natSuccA := by
  intro vals hl
  obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
  refine ⟨⟨WD_natSuccA_type hN, by rw [eval_natSuccA_type hN]; exact IsTy_piV⟩, ?_⟩
  rw [eval_natSuccA_type hN]
  show M natSuccName [] ∈ˢ _
  rw [hS]; exact natSuccV_mem_ty V

theorem constTy_natRecA {M : Name → List Nat → V} (hN : M natName [] = omega)
    (hZ : M natZeroName [] = natzero) (hS : M natSuccName [] = natSuccV V)
    (hR : ∀ vals : List Nat, M (natName.str "rec") vals = natRecV V (vals.getD 0 0)) :
    ConstTy M natRecA := by
  intro vals hl
  refine ⟨⟨WD_natRecA_type hN hZ hS, by rw [eval_natRecA_type hN hZ hS]; exact IsTy_piV⟩, ?_⟩
  rw [eval_natRecA_type hN hZ hS]
  show M (natName.str "rec") vals ∈ˢ _
  have hl' : vals.length = [ConLeche.BasisDSL.uN].length := hl
  rw [hR, show natRecA.toConstantVal.levelParams = [ConLeche.BasisDSL.uN] from rfl,
    assign_one hl']
  exact natRecV_mem_ty V _

/-! ## The pinned values -/

theorem pinnedValS_nat (vals : List Nat) : pinnedVal (V := V) natName vals = some omega := by
  unfold pinnedVal pinnedValAt; rw [ite_eq_left rfl]

theorem pinnedValS_natZero (vals : List Nat) :
    pinnedVal (V := V) natZeroName vals = some natzero := by
  unfold pinnedVal pinnedValAt; rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem pinnedValS_natSucc (vals : List Nat) :
    pinnedVal (V := V) natSuccName vals = some (natSuccV V) := by
  unfold pinnedVal pinnedValAt; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem pinnedValS_natRec (vals : List Nat) :
    pinnedVal (V := V) (natName.str "rec") vals = some (natRecV V (vals.getD 0 0)) := by
  unfold pinnedVal pinnedValAt
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]

/-- The `Nat` leaves. -/
@[expose] noncomputable def natVal : List Nat → V := fun _ => omega
/-- `Nat.zero`'s leaf: `natzero` at its arity (no levels), the point at a wrong level count
(`CtorArity`). -/
@[expose] noncomputable def natZeroVal : List Nat → V
  | [] => natzero
  | _ :: _ => pt
/-- `Nat.succ`'s leaf: `natSuccV` at its arity (no levels), the point at a wrong level count
(`CtorArity`). -/
@[expose] noncomputable def natSuccVal : List Nat → V
  | [] => natSuccV V
  | _ :: _ => pt
@[expose] noncomputable def natRecVal : List Nat → V := fun vals => natRecV V (vals.getD 0 0)

/-! ## The well-formed conses -/

theorem envWF_natI (hwf : EnvWF env) : EnvWF (env.consC natI) :=
  EnvWF.cons (by decide) hwf ⟨rfl, rfl, rfl, rfl,
    (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
    (by intro _ _ h _; cases h; decide)

theorem envWF_natZeroA (hwf : EnvWF env) (hN : env.find? natName = some natI) :
    EnvWF (env.consC natZeroA) := by
  refine EnvWF.cons (by decide) hwf ⟨rfl, rfl, ?_, rfl,
    (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
    (hk := ConLeche.CtorWF.of_head (us := []) rfl)
  show Expr.constsResolve _ (Expr.const natName []) = true
  simp [Expr.constsResolve, find?_consC_ne (show natZeroA.name ≠ natName by decide), hN]

theorem envWF_natSuccA (hwf : EnvWF env) (hN : env.find? natName = some natI) :
    EnvWF (env.consC natSuccA) := by
  refine EnvWF.cons (by decide) hwf ⟨rfl, rfl, ?_, rfl,
    (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ _ heq => nomatch heq)⟩
    (hk := ConLeche.CtorWF.of_head (us := []) rfl)
  show Expr.constsResolve _ (Expr.forallE (.const natName []) (.const natName [])) = true
  simp [Expr.constsResolve, find?_consC_ne (show natSuccA.name ≠ natName by decide), hN]

theorem envWF_natRecA (hwf : EnvWF env) (hN : env.find? natName = some natI)
    (hZ : env.find? natZeroName = some natZeroA) (hS : env.find? natSuccName = some natSuccA) :
    EnvWF (env.consC natRecA) := by
  have hfN : (env.consC natRecA).find? natName = some natI := by
    rw [find?_consC_ne (by decide)]; exact hN
  have hfZ : (env.consC natRecA).find? natZeroName = some natZeroA := by
    rw [find?_consC_ne (by decide)]; exact hZ
  have hfS : (env.consC natRecA).find? natSuccName = some natSuccA := by
    rw [find?_consC_ne (by decide)]; exact hS
  refine EnvWF.cons (by decide) hwf ⟨rfl, rfl, ?_, rfl,
    (fun _ _ _ heq => nomatch heq), ?_⟩ (hr := ConLeche.ruleWF_of_recRulesBindB (by decide))
  · show Expr.constsResolve _ natRecA.toConstantVal.type = true
    rw [show natRecA.toConstantVal.type
        = Expr.forallE (Expr.forallE (.const natName []) (.sort (.param ConLeche.BasisDSL.uN)))
            (Expr.forallE (.app (.bvar 0) (.const natZeroName []))
              (Expr.forallE
                (Expr.forallE (.const natName []) (Expr.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
                (Expr.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))))) from rfl]
    simp only [Expr.constsResolve, hfN, hfZ, hfS, Option.isSome_some, Bool.and_self]
  · intro cv mI rP isK rules heq
    injection heq with h1' _ _ _ h4'
    subst h4'
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · refine ⟨rfl, ?_, ?_, rfl, fun lvls pins heqf => nomatch heqf⟩
      · subst h1'; rfl
      · show Expr.constsResolve _ ConLeche.Semantics.natRecZeroRule.rhs = true
        simp only [ConLeche.Semantics.natRecZeroRule, Expr.constsResolve, hfN, hfZ, hfS,
          Option.isSome_some, Bool.and_self]
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · refine ⟨rfl, ?_, ?_, rfl, fun lvls pins heqf => nomatch heqf⟩
        · subst h1'; rfl
        · have hfR : (env.consC natRecA).find? (natName.str "rec") = some natRecA :=
            ConLeche.Env.find?_cons_self natRecA env
          show Expr.constsResolve _ ConLeche.Semantics.natRecSuccRule.rhs = true
          simp only [ConLeche.Semantics.natRecSuccRule, Expr.constsResolve, hfN, hfZ,
            hfS, hfR, Option.isSome_some, Bool.and_self]
      · exact nomatch hr''

/-! ## The `nat_heads` law -/

/-- The literal guard is false while `Nat.zero` is not stored. -/
theorem natHeadsS_of_noZero {M : Name → List Nat → V} (h : env.find? natZeroName = none) :
    NatHeads env M := fun hg => by
  unfold ConLeche.natLitSupported at hg
  rw [h] at hg
  simp [ConLeche.natZeroOk] at hg

/-- The literal guard is false while `Nat.succ` is not stored. -/
theorem natHeadsS_of_noSucc {M : Name → List Nat → V} (h : env.find? natSuccName = none) :
    NatHeads env M := fun hg => by
  unfold ConLeche.natLitSupported at hg
  rw [h] at hg
  simp [ConLeche.natSuccOk] at hg

/-- **`nat_heads` at `Nat.succ`'s cons**, bespoke: `natzero ∈ ω`, `natSuccV ∈ ω → ω`. -/
theorem natHeadsS_natSucc {env' : Env} {M : Name → List Nat → V} (hN : M natName [] = omega)
    (hZ : M natZeroName [] = natzero) (hS : M natSuccName [] = natSuccV V) :
    NatHeads env' M := fun _ => by
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ, hN]; exact natzero_mem
  · rw [hS, piR_ext hN (fun _ _ => hN)]; exact natSuccV_mem V
  · rw [hN]; exact IsTy_omega

/-! ## The four conses -/

/-- The prefix's pinned-copy facts at a non-recursor basis head. -/
theorem pinCopy_natI : ConLeche.Verify.PinCopy natI (ConLeche.pinnedInfo natI.name) :=
  ⟨rfl, by decide, rfl⟩

/-- **`Nat`, installed** (`Nat.zero` not yet stored). -/
@[expose] noncomputable def EnvModel.consNat (K : ConsTransport V) (m : EnvModel V env)
    (hfresh : env.find? natName = none) (hZ0 : env.find? natZeroName = none) :
    EnvModel V (env.consC natI) :=
  m.basisCons K natVal hfresh (envWF_natI m.wf) (by decide) (fun _ _ _ h => nomatch h)
    (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ => BasisHead.of_pin ⟨pinCopy_natI, by intro _ _ _ _ _ h; simp [natI] at h,
      fun vals x _ hp => by
        rw [show natI.name = natName from rfl, pinnedValS_nat] at hp
        exact Option.some.inj hp⟩)
    (constTy_natI (by rw [show natName = natI.name from rfl, MWith_self]; rfl))
    (CtorArity.of_not_ctor fun _ _ _ _ h => nomatch h)
    (natHeadsS_of_noZero (by rw [find?_consC_ne (by decide)]; exact hZ0))
    (eqLawS_cons_fresh m.laws.eq_law (agreeOn_MWith _ hfresh) (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_natI m.wf) (agreeOn_MWith _ hfresh)
      fun _ _ _ _ _ h => nomatch h)

/-- **`Nat.zero`, installed** (`Nat` stored, valued `ω`; `Nat.succ` not yet stored). -/
@[expose] noncomputable def EnvModel.consNatZero (K : ConsTransport V) (m : EnvModel V env)
    (hN : env.find? natName = some natI) (hNv : m.M natName [] = omega)
    (hfresh : env.find? natZeroA.name = none) (hS0 : env.find? natSuccName = none) :
    EnvModel V (env.consC natZeroA) :=
  have hag : AgreeOn env m.M (MWith m.M natZeroA.name natZeroVal) := agreeOn_MWith _ hfresh
  have hsN : (env.find? natName).isSome = true := by rw [hN]; rfl
  m.basisCons K natZeroVal hfresh (envWF_natZeroA m.wf hN) (by decide)
    (fun _ _ _ h => nomatch h) (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ => BasisHead.of_pin ⟨⟨rfl, by decide, rfl⟩, by intro _ _ _ _ _ h; simp [natZeroA] at h,
      fun vals x hl hp => by
        rw [show natZeroA.name = natZeroName from rfl, pinnedValS_natZero] at hp
        obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
        exact Option.some.inj hp⟩)
    (constTy_natZeroA (by rw [← hag _ hsN]; exact hNv)
      (by rw [show natZeroName = natZeroA.name from rfl, MWith_self]; rfl))
    (CtorArity.of_val fun vals hl => by
      rw [MWith_self]
      cases vals with
      | nil => exact absurd rfl hl
      | cons => rfl)
    (natHeadsS_of_noSucc (by rw [find?_consC_ne (by decide)]; exact hS0))
    (eqLawS_cons_fresh m.laws.eq_law hag (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_natZeroA m.wf hN) hag
      fun _ _ _ _ _ h => nomatch h)

/-- **`Nat.succ`, installed** (`Nat`, `Nat.zero` stored and valued): the literal guard's
heads become true here. -/
@[expose] noncomputable def EnvModel.consNatSucc (K : ConsTransport V) (m : EnvModel V env)
    (hN : env.find? natName = some natI) (hNv : m.M natName [] = omega)
    (hZ : env.find? natZeroName = some natZeroA) (hZv : m.M natZeroName [] = natzero)
    (hfresh : env.find? natSuccA.name = none) : EnvModel V (env.consC natSuccA) :=
  have hag : AgreeOn env m.M (MWith m.M natSuccA.name natSuccVal) := agreeOn_MWith _ hfresh
  have hsN : (env.find? natName).isSome = true := by rw [hN]; rfl
  have hsZ : (env.find? natZeroName).isSome = true := by rw [hZ]; rfl
  have hNv' : MWith m.M natSuccA.name natSuccVal natName [] = omega := by
    rw [← hag _ hsN]; exact hNv
  have hSv' : MWith m.M natSuccA.name natSuccVal natSuccName [] = natSuccV V := by
    rw [show natSuccName = natSuccA.name from rfl, MWith_self]; rfl
  m.basisCons K natSuccVal hfresh (envWF_natSuccA m.wf hN) (by decide)
    (fun _ _ _ h => nomatch h) (Or.inl fun _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ => BasisHead.of_pin ⟨⟨rfl, by decide, rfl⟩, by intro _ _ _ _ _ h; simp [natSuccA] at h,
      fun vals x hl hp => by
        rw [show natSuccA.name = natSuccName from rfl, pinnedValS_natSucc] at hp
        obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero hl
        exact Option.some.inj hp⟩)
    (constTy_natSuccA hNv' hSv')
    (CtorArity.of_val fun vals hl => by
      rw [MWith_self]
      cases vals with
      | nil => exact absurd rfl hl
      | cons => rfl)
    (natHeadsS_natSucc hNv' (by rw [← hag _ hsZ]; exact hZv) hSv')
    (eqLawS_cons_fresh m.laws.eq_law hag (by decide))
    (recRulesS_cons_fresh K m hfresh (envWF_natSuccA m.wf hN) hag
      fun _ _ _ _ _ h => nomatch h)

/-- **`Nat.rec`, installed** (`Nat` and its constructors stored and valued); its two rules'
fired ι contracts are `natRecRows`. -/
@[expose] noncomputable def EnvModel.consNatRec (K : ConsTransport V) (m : EnvModel V env)
    (hN : env.find? natName = some natI) (hNv : m.M natName [] = omega)
    (hZ : env.find? natZeroName = some natZeroA) (hZv : m.M natZeroName [] = natzero)
    (hS : env.find? natSuccName = some natSuccA) (hSv : m.M natSuccName [] = natSuccV V)
    (hfresh : env.find? natRecA.name = none) :
    EnvModel V (env.consC natRecA) :=
  have hag : AgreeOn env m.M (MWith m.M natRecA.name natRecVal) := agreeOn_MWith _ hfresh
  have hsN : (env.find? natName).isSome = true := by rw [hN]; rfl
  have hsZ : (env.find? natZeroName).isSome = true := by rw [hZ]; rfl
  have hsS : (env.find? natSuccName).isSome = true := by rw [hS]; rfl
  m.basisCons K natRecVal hfresh (envWF_natRecA m.wf hN hZ hS) (by decide)
    (fun _ _ _ h => nomatch h) (Or.inl fun _ h => nomatch h)
    (fun _ _ _ _ _ h => by
      rw [ConLeche.Semantics.natRecA_eq] at h
      injection h with _ _ _ _ h; subst h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨_, _, _, _, hZ⟩
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exact ⟨_, _, _, _, hS⟩
        · exact nomatch hr'')
    (fun _ => BasisHead.of_pin ⟨⟨rfl, by decide, rfl⟩, by
        intro cv mI rP isK rules hci
        rw [ConLeche.Semantics.natRecA_eq] at hci
        injection hci with _ _ _ _ h; subst h
        intro rl hrl _ cvj cnP cnF T hfc us _
        rcases List.mem_cons.mp hrl with rfl | hr'
        · rw [find?_consC_ne (by decide),
            show ConLeche.Semantics.natRecZeroRule.ctor = natZeroName from rfl, hZ] at hfc
          injection hfc with hfc; injection hfc with hfc; subst hfc; rfl
        · rcases List.mem_cons.mp hr' with rfl | hr''
          · rw [find?_consC_ne (by decide),
              show ConLeche.Semantics.natRecSuccRule.ctor = natSuccName from rfl, hS] at hfc
            injection hfc with hfc; injection hfc with hfc; subst hfc; rfl
          · exact (nomatch hr''),
      fun vals x _ hp => by
        rw [show natRecA.name = natName.str "rec" from rfl, pinnedValS_natRec] at hp
        exact Option.some.inj hp⟩)
    (constTy_natRecA (by rw [← hag _ hsN]; exact hNv) (by rw [← hag _ hsZ]; exact hZv)
      (by rw [← hag _ hsS]; exact hSv)
      (fun vals => by
        rw [show natName.str "rec" = natRecA.name from rfl, MWith_self]; rfl))
    (CtorArity.of_not_ctor fun _ _ _ _ h => nomatch h)
    (natHeadsS_cons_offNat m.laws.nat_heads hag (by decide) (by decide) (by decide))
    (eqLawS_cons_fresh m.laws.eq_law hag (by decide))
    (recRulesS_cons K m hfresh (envWF_natRecA m.wf hN hZ hS) hag fun φ =>
      natRecRows hZ hS (by rw [← hag _ hsN]; exact hNv) (by rw [← hag _ hsZ]; exact hZv)
        (by rw [← hag _ hsS]; exact hSv)
        (fun vals => by rw [show natName.str "rec" = natRecA.name from rfl, MWith_self]; rfl) φ)

/-! ## The lfp record -/

/-- **`Nat`'s lfp records** at an environment storing `Nat` and its constructors, valued. -/
theorem lfpOkS_nat {M : Name → List Nat → V} (hN : env.find? natName = some natI)
    (hZ : env.find? natZeroName = some natZeroA) (hS : env.find? natSuccName = some natSuccA)
    (hNv : M natName [] = omega) (hZv : M natZeroName [] = natzero)
    (hSv : M natSuccName [] = natSuccV V) :
    LfpOk env M (natLfp (V := V) natName natZeroName natSuccName) := by
  have hC : ∀ j, j < 2 → env.find? (if j = 0 then natZeroName else natSuccName) =
      some (if j = 0 then natZeroA else natSuccA) := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hZ
    · exact hS
  refine ⟨natLfpS_clause hNv hZv hSv,
    lfp0S_stored ⟨_, _, hN⟩ (fun j hj => ?_),
    lfp0S_reads (s := .succ .zero) hN rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl),
    lfp0S_ctorReads (fun j hj => ?_),
    lfp0S_caps hN (fun _ h => absurd h Nat.one_ne_zero) rfl (fun j hj => ?_),
    lfp0S_ctorRes (fun j hj cv iT hf => ?_)⟩
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨_, _, _, _, hZ⟩
    · exact ⟨_, _, _, _, hS⟩
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · refine ⟨natZeroA.toConstantVal, natName, hZ, rfl, rfl, .fvar 0 (.sort .zero),
        by decide, by decide, rfl, ⟨_, rfl⟩, fun ψ hs => ⟨ConLeche.SetTheory.Tower.TeleEq.refl _, fun fs _ => rfl⟩⟩
    · refine ⟨natSuccA.toConstantVal, natName, hS, rfl, rfl,
        .forallE (.fvar 0 (.sort .zero)) (.fvar 0 (.sort .zero)),
        by decide, by decide, rfl, ⟨_, rfl⟩, fun ψ hs => ⟨ConLeche.SetTheory.Tower.TeleEq.refl _, fun fs _ => rfl⟩⟩
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨_, _, _, _, hZ, _, [], rfl⟩
    · exact ⟨_, _, _, _, hS, _, [], rfl⟩
  · rw [hC j hj] at hf
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · cases hf; rfl
    · cases hf; rfl

/-! ## The block -/

/-- **The `Nat` block, installed** (`BasisInstallRun` at `natK`): a model of the installed environment agreeing with the prefix's,
recording `Nat`'s clause. -/
theorem basisS_natK (K : ConsTransport V) (m : EnvModel V env) {env₂ : Env}
    (h : ConLeche.Semantics.BasisInstallRun env ConLeche.BasisKind.natK.installed env₂) :
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧
      m'.lfpBlocks = natLfp (V := V) natName natZeroName natSuccName :: m.lfpBlocks := by
  rw [show ConLeche.BasisKind.natK.installed = [natI, natZeroA, natSuccA, natRecA] from rfl]
    at h
  obtain ⟨h1, h2, h3, h4, hnil⟩ := h
  subst hnil
  have hf1 : env.find? natName = none := Option.isNone_iff_eq_none.mp h1
  have hf2 : (env.consC natI).find? natZeroA.name = none := Option.isNone_iff_eq_none.mp h2
  have hf3 : ((env.consC natI).consC natZeroA).find? natSuccA.name = none :=
    Option.isNone_iff_eq_none.mp h3
  have hf4 : (((env.consC natI).consC natZeroA).consC natSuccA).find? natRecA.name = none :=
    Option.isNone_iff_eq_none.mp h4
  have hZ0 : env.find? natZeroName = none := by
    rw [← find?_consC_ne (c₀ := natI) (by decide)]; exact hf2
  have hS0 : (env.consC natI).find? natSuccName = none := by
    rw [← find?_consC_ne (c₀ := natZeroA) (by decide)]; exact hf3
  let m1 := m.consNat K hf1 hZ0
  have hN1 : (env.consC natI).find? natName = some natI := ConLeche.Env.find?_cons_self natI env
  have hNv1 : m1.M natName [] = omega := by
    show MWith m.M natI.name natVal natName [] = omega
    rw [show natName = natI.name from rfl, MWith_self]; rfl
  let m2 := m1.consNatZero K hN1 hNv1 hf2 hS0
  have hag2 : AgreeOn (env.consC natI) m1.M m2.M := agreeOn_MWith _ hf2
  have hN2 : ((env.consC natI).consC natZeroA).find? natName = some natI := by
    rw [find?_consC_ne (by decide)]; exact hN1
  have hZ2 : ((env.consC natI).consC natZeroA).find? natZeroName = some natZeroA :=
    ConLeche.Env.find?_cons_self natZeroA _
  have hNv2 : m2.M natName [] = omega := by rw [← hag2 _ (by rw [hN1]; rfl)]; exact hNv1
  have hZv2 : m2.M natZeroName [] = natzero := by
    show MWith m1.M natZeroA.name natZeroVal natZeroName [] = natzero
    rw [show natZeroName = natZeroA.name from rfl, MWith_self]; rfl
  let m3 := m2.consNatSucc K hN2 hNv2 hZ2 hZv2 hf3
  have hag3 : AgreeOn ((env.consC natI).consC natZeroA) m2.M m3.M := agreeOn_MWith _ hf3
  have hN3 : (((env.consC natI).consC natZeroA).consC natSuccA).find? natName = some natI := by
    rw [find?_consC_ne (by decide)]; exact hN2
  have hZ3 : (((env.consC natI).consC natZeroA).consC natSuccA).find? natZeroName =
      some natZeroA := by
    rw [find?_consC_ne (by decide)]; exact hZ2
  have hS3 : (((env.consC natI).consC natZeroA).consC natSuccA).find? natSuccName =
      some natSuccA := ConLeche.Env.find?_cons_self natSuccA _
  have hNv3 : m3.M natName [] = omega := by rw [← hag3 _ (by rw [hN2]; rfl)]; exact hNv2
  have hZv3 : m3.M natZeroName [] = natzero := by rw [← hag3 _ (by rw [hZ2]; rfl)]; exact hZv2
  have hSv3 : m3.M natSuccName [] = natSuccV V := by
    show MWith m2.M natSuccA.name natSuccVal natSuccName [] = natSuccV V
    rw [show natSuccName = natSuccA.name from rfl, MWith_self]; rfl
  let m4 := m3.consNatRec K hN3 hNv3 hZ3 hZv3 hS3 hSv3 hf4
  have hag4 : AgreeOn (((env.consC natI).consC natZeroA).consC natSuccA) m3.M m4.M :=
    agreeOn_MWith _ hf4
  have hs : ∀ n, (env.find? n).isSome = true → ∀ c₀ (e : Env), (e.find? c₀.name) = none →
      (e.find? n).isSome = true → ((e.consC c₀).find? n).isSome = true := by
    intro n _ c₀ e hf hn; rw [ConLeche.Env.find?_cons_of_isSome hf hn]; exact hn
  have hN4 := (show ((((env.consC natI).consC natZeroA).consC natSuccA).consC natRecA).find?
      natName = some natI by rw [find?_consC_ne (by decide)]; exact hN3)
  have hZ4 := (show ((((env.consC natI).consC natZeroA).consC natSuccA).consC natRecA).find?
      natZeroName = some natZeroA by rw [find?_consC_ne (by decide)]; exact hZ3)
  have hS4 := (show ((((env.consC natI).consC natZeroA).consC natSuccA).consC natRecA).find?
      natSuccName = some natSuccA by rw [find?_consC_ne (by decide)]; exact hS3)
  have hNv4 : m4.M natName [] = omega := by rw [← hag4 _ (by rw [hN3]; rfl)]; exact hNv3
  have hZv4 : m4.M natZeroName [] = natzero := by rw [← hag4 _ (by rw [hZ3]; rfl)]; exact hZv3
  have hSv4 : m4.M natSuccName [] = natSuccV V := by
    rw [← hag4 _ (by rw [hS3]; rfl)]; exact hSv3
  refine ⟨{ m4 with
      lfpBlocks := natLfp natName natZeroName natSuccName :: m4.lfpBlocks
      lfp_ok := fun D hD => by
        rcases List.mem_cons.mp hD with rfl | h'
        · exact lfpOkS_nat hN4 hZ4 hS4 hNv4 hZv4 hSv4
        · exact m4.lfp_ok D h' }, fun n hn => ?_, rfl⟩
  have hn1 := hs n hn natI env hf1 hn
  have hn2 := hs n hn natZeroA _ hf2 hn1
  have hn3 := hs n hn natSuccA _ hf3 hn2
  exact ((agreeOn_MWith (M := m.M) (natVal (V := V)) hf1 n hn).trans (hag2 n hn1)).trans
    ((hag3 n hn2).trans (hag4 n hn3))

end ConLeche.Model
