module

public import ConLeche.SetTheory.DefTactic
public import ConLeche.SetTheory.Derive.LfpTuple
public import ConLeche.SetTheory.Derive.Quot
public import ConLeche.SetModel.Ops
public import ConLeche.SetModel.DefCtx

/-!
# `@[fo_def]` rules for `LfpFam`, `LfpTuple`, `Quot`, and `SetModel.Ops`

Extends `ConLeche.SetTheory.DefTactic` with:
* Curried `Fin`-tuple quantifiers (`DefRel.exists_fin_curry`, `DefRel.forall_fin_curry`)
  and `fappend` composition bridges (`DefFun.comp_fappend_curry`, `DefRel.comp_fappend_curry`),
  plus `padTuple` projection rules (`DefFun.padTuple_lt_apply`, `DefFun.padTuple_ge_apply`).
* `@[fo_def]` registrations for `LfpFam`, `LfpTuple`, `Quot`, and `SetModel.Ops`
  (`piProp`, `piR`, `lamR`, `piV`, `lamV`, etc.).

Proof modules outside `Challenge`'s specification closure (`SetModel/*`, `Semantics/*`,
`Model/*`) import this module to get the full `fo_def` vocabulary out of the box.
-/

public section

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

theorem DefRel.exists_fin_curry {k p : Nat} {R : (Fin k → V) → (Fin p → V) → Prop}
    (hR : DefRel (k + p) fun w => R (ftake w) (fdrop w)) :
    DefRel p fun env => ∃ xs : Fin k → V, R xs env :=
  (DefRel.exists_fin hR).congr fun _ =>
    exists_congr fun xs => by rw [ftake_fappend, fdrop_fappend]

theorem DefRel.forall_fin_curry {k p : Nat} {R : (Fin k → V) → (Fin p → V) → Prop}
    (hR : DefRel (k + p) fun w => R (ftake w) (fdrop w)) :
    DefRel p fun env => ∀ xs : Fin k → V, R xs env :=
  (DefRel.forall_fin hR).congr fun _ =>
    ⟨fun h xs => by simpa [ftake_fappend, fdrop_fappend] using h xs,
     fun h xs => by simpa [ftake_fappend, fdrop_fappend] using h xs⟩

theorem DefRel.forall_list_len {k : Nat} (n : Nat) {P : List V → (Fin k → V) → Prop}
    (hP : DefRel (n + k) fun w => P (List.ofFn (ftake w)) (fdrop w)) :
    DefRel k fun env => ∀ bs : List V, bs.length = n → P bs env :=
  (DefRel.forall_fin_curry (R := fun xs env => P (List.ofFn xs) env) hP).congr fun _ =>
    ⟨fun h bs hlen => by
      have : bs = List.ofFn fun i : Fin n => bs[i.val]'(hlen ▸ i.isLt) :=
        List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp
      rw [this]; exact h _,
     fun h xs => h (List.ofFn xs) (by simp)⟩

theorem DefRel.exists_list_len {k : Nat} (n : Nat) {P : List V → (Fin k → V) → Prop}
    (hP : DefRel (n + k) fun w => P (List.ofFn (ftake w)) (fdrop w)) :
    DefRel k fun env => ∃ bs : List V, bs.length = n ∧ P bs env :=
  (DefRel.exists_fin_curry (R := fun xs env => P (List.ofFn xs) env) hP).congr fun _ =>
    ⟨fun ⟨xs, h⟩ => ⟨List.ofFn xs, by simp, h⟩,
     fun ⟨bs, hlen, h⟩ => ⟨fun i : Fin n => bs[i.val]'(hlen ▸ i.isLt), by
       have : List.ofFn (fun i : Fin n => bs[i.val]'(hlen ▸ i.isLt)) = bs :=
         List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp
       rwa [this]⟩⟩

omit [SetTheory V] in
private theorem fappend_split {n d k : Nat}
    (T1 : (Fin k → V) → (Fin n → V)) (T2 : (Fin k → V) → (Fin d → V)) (env : Fin k → V) :
    ftake (fappend (T1 env) (T2 env)) = T1 env ∧ fdrop (fappend (T1 env) (T2 env)) = T2 env :=
  ⟨ftake_fappend _ _, fdrop_fappend _ _⟩

theorem DefRel.comp_fappend_curry {n d k : Nat}
    {R : (Fin n → V) → (Fin d → V) → Prop}
    {T1 : (Fin k → V) → (Fin n → V)} {T2 : (Fin k → V) → (Fin d → V)}
    (hR : DefRel (n + d) fun v => R (ftake v) (fdrop v))
    (hT1 : ∀ i : Fin n, DefFun k fun env => T1 env i)
    (hT2 : ∀ j : Fin d, DefFun k fun env => T2 env j) :
    DefRel k fun env => R (T1 env) (T2 env) :=
  (hR.comp (Gs := fun i env => fappend (T1 env) (T2 env) i) fun i => by
    unfold fappend; split; exact hT1 _; exact hT2 _).congr fun env => by
    obtain ⟨h1, h2⟩ := fappend_split T1 T2 env; rw [h1, h2]

theorem DefFun.comp_fappend_curry {n d k : Nat}
    {F : (Fin n → V) → (Fin d → V) → V}
    {T1 : (Fin k → V) → (Fin n → V)} {T2 : (Fin k → V) → (Fin d → V)}
    (hF : DefFun (n + d) fun v => F (ftake v) (fdrop v))
    (hT1 : ∀ i : Fin n, DefFun k fun env => T1 env i)
    (hT2 : ∀ j : Fin d, DefFun k fun env => T2 env j) :
    DefFun k fun env => F (T1 env) (T2 env) :=
  (hF.comp (Gs := fun i env => fappend (T1 env) (T2 env) i) fun i => by
    unfold fappend; split; exact hT1 _; exact hT2 _).congr fun env => by
    obtain ⟨h1, h2⟩ := fappend_split T1 T2 env; rw [h1, h2]

theorem DefFun.padTuple_lt_apply {k N m : Nat} {T : (Fin k → V) → (Fin N → V)}
    (hm : m < N) (hT : DefFun k fun env => T env ⟨m, hm⟩) :
    DefFun k fun env => padTuple (T env) m :=
  hT.congr fun env => (padTuple_lt (T env) hm).symm

theorem DefFun.padTuple_ge_apply {k N m : Nat} {T : (Fin k → V) → (Fin N → V)}
    (hm : N ≤ m) :
    DefFun k fun env => padTuple (T env) m :=
  (DefFun.empty (V := V)).congr fun env => (padTuple_ge (T env) hm).symm

@[fo_def] theorem DefFun.padTuple_apply {k N : Nat} (m : Nat)
    {T : (Fin k → V) → (Fin N → V)}
    (hT : ∀ i : Fin N, DefFun k fun env => T env i) :
    DefFun k fun env => padTuple (T env) m := by
  by_cases hm : m < N
  · exact (hT ⟨m, hm⟩).congr fun env => (padTuple_lt (T env) hm).symm
  · exact (DefFun.empty (V := V)).congr fun env => (padTuple_ge (T env) (Nat.le_of_not_lt hm)).symm

@[fo_def] theorem DefFun.fappend_apply {k n m : Nat}
    {T1 : (Fin k → V) → (Fin n → V)} {T2 : (Fin k → V) → (Fin m → V)}
    (h1 : ∀ i : Fin n, DefFun k fun env => T1 env i)
    (h2 : ∀ j : Fin m, DefFun k fun env => T2 env j)
    (idx : Fin (n + m)) :
    DefFun k fun env => fappend (T1 env) (T2 env) idx := by
  unfold fappend
  split
  · exact h1 _
  · exact h2 _

@[fo_def] theorem DefRel.inTupleSpace_apply {p w k : Nat}
    {Is X : (Fin p → V) → Nat → V}
    (hIs : ∀ m, m < k → DefFun p fun env => Is env m)
    (hX : ∀ m, m < k → DefFun p fun env => X env m) :
    DefRel p fun env => InTupleSpace w k (Is env) (X env) := by
  unfold InTupleSpace
  exact DefRel.finForall_lt fun m hm =>
    DefRel.mem_apply (hX m hm) (DefFun.famSpace_apply w (hIs m hm))

@[fo_def] theorem DefRel.inTupleSpaceU_apply {p w k : Nat}
    {Is X : (Fin p → V) → Nat → V}
    (hIs : ∀ m, m < k → DefFun p fun env => Is env m)
    (hX : ∀ m, m < k → DefFun p fun env => X env m) :
    DefRel p fun env => InTupleSpaceU w k (Is env) (X env) := by
  unfold InTupleSpaceU
  exact DefRel.finForall_lt fun m hm =>
    DefRel.mem_apply (hX m hm) (DefFun.famSpaceIn_apply (DefFun.univ_const w) (hIs m hm))

@[fo_def] theorem DefRel.tupleLe_apply {p k : Nat}
    {Is X Y : (Fin p → V) → Nat → V}
    (hIs : ∀ m, m < k → DefFun p fun env => Is env m)
    (hX : ∀ m, m < k → DefFun p fun env => X env m)
    (hY : ∀ m, m < k → DefFun p fun env => Y env m) :
    DefRel p fun env => TupleLe k (Is env) (X env) (Y env) := by
  unfold TupleLe
  exact DefRel.finForall_lt fun m hm =>
    DefRel.famLe_apply (hIs m hm) (hX m hm) (hY m hm)

end ConLeche.SetTheory

attribute [fo_def]
  -- LfpFam
  ConLeche.SetTheory.DefRel.famLe_apply
  ConLeche.SetTheory.DefFun.dropTo_apply
  ConLeche.SetTheory.DefFun.famSpaceIn_apply
  ConLeche.SetTheory.DefFun.famOf_apply_curry
  ConLeche.SetTheory.DefRel.isClosedFamIn_apply
  ConLeche.SetTheory.hasGraph_const
  ConLeche.SetTheory.DefFun.lfpFamIn_apply
  ConLeche.SetTheory.DefFun.famSpace_apply
  ConLeche.SetTheory.DefFun.lfpFamSet_apply
  -- LfpTuple
  ConLeche.SetTheory.DefFun.lfpTuple_apply
  -- Quot
  ConLeche.SetTheory.DefRel.isEquivRelOn_apply
  ConLeche.SetTheory.DefRel.quotRel_apply
  ConLeche.SetTheory.DefFun.qclass_apply
  ConLeche.SetTheory.DefFun.quotClass_apply
  ConLeche.SetTheory.DefFun.quotSet_apply
  -- SetModel.Ops
  ConLeche.SetModel.DefFun.piProp_apply_curry
  ConLeche.SetModel.DefFun.piR_apply_curry
  ConLeche.SetModel.DefFun.lamR_apply_curry
  ConLeche.SetModel.DefFun.piV_apply_curry
  ConLeche.SetModel.DefFun.lamV_apply_curry
  ConLeche.SetModel.hasSigmaPairs_of_empty
  ConLeche.SetModel.hasGraph_of_empty

end
