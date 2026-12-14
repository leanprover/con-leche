module

public import ConLeche.SetModel.Ops
public import ConLeche.SetTheory.Derive.Quot
public import ConLeche.SetTheory.Derive.Choice
public import ConLeche.SetTheory.Derive.LfpTuple
public import ConLeche.SetModel.TupleTower

@[expose] public section

/-!
# The built-in constants

The values of the built-in constants (`natRecV`, `quotV`, `psigmaV`, …), over the
value-read `piV`/`lamV` (`SetModel/Ops.lean`).

## The reading

Every abstraction in a constant's tower is `lamV`, and every space a
binder ranges over is the value of the binder's type: a `piV`, whose regime is read off its fibres.  So
over an empty domain a space is `{pt}` and an abstraction the point,
on both sides, and every constant is a member of its type by
`lamV_mem` down its binders.  Where a body's type is a truth value
(`psigmaMk` at `max u v = 0`) the body is the point outright.

## The law surface

Each constant's application law is `app_lamV` down its binders: no
premise beyond domain membership, at every level.

`Empty.rec` is the point: its inner abstraction is over `∅`.
-/

namespace ConLeche.SetModel

open SetTheory

universe w

variable (V : Type w) [SetTheory V]

/-! ## `Nat.succ` -/

/-- `Nat.succ : Nat → Nat`. -/
noncomputable def natSuccV : V := lamV omega natsucc

theorem natSuccV_app {n : V} (hn : n ∈ˢ (omega : V)) :
    app (natSuccV V) n = natsucc n := app_lamV hn

/-- A successor is not the point: it is a natural number. -/
theorem natsucc_ne_pt {n : V} (hn : n ∈ˢ (omega : V)) : natsucc n ≠ pt := fun h =>
  pt_not_mem_omega (h ▸ natsucc_mem hn)

/-- `Nat.succ`'s abstraction is the graph regime's. -/
theorem natSuccV_eq_lamR : natSuccV V = lamR 1 (omega : V) natsucc :=
  lamV_eq_pos Nat.one_ne_zero natzero_mem (natsucc_ne_pt V natzero_mem)

theorem natSuccV_mem : natSuccV V ∈ˢ piR 1 (omega : V) fun _ => omega := by
  rw [natSuccV_eq_lamR]; exact lamR_mem fun _ hx => natsucc_mem hx

theorem natSuccV_memV : natSuccV V ∈ˢ piV (omega : V) fun _ => omega :=
  lamV_mem (fun _ hx => natsucc_mem hx) fun _ _ => IsTy_omega

/-! ## `Nat.rec` -/

/-- `Nat → Sort u`, the motive space. -/
noncomputable def natMotiveSpace (u : Nat) : V := piV omega fun _ => univ u

/-- `(n : Nat) → M n → M (n+1)`, the minor-premise space. -/
noncomputable def natStepSpace (M : V) : V :=
  piV omega fun n => piV (app M n) fun _ => app M (natsucc n)

/-- `Nat.rec.{u}`. -/
noncomputable def natRecV (u : Nat) : V :=
  lamV (natMotiveSpace V u) fun M =>
    lamV (app M natzero) fun z =>
      lamV (natStepSpace V M) fun s =>
        lamV omega fun n => natrec z s n

theorem natMotive_apply {u : Nat} {M n : V} (hM : M ∈ˢ natMotiveSpace V u)
    (hn : n ∈ˢ (omega : V)) : app M n ∈ˢ (univ u : V) :=
  app_mem_piV hM hn

/-- The step premise, unpacked: two eliminations, no fibre premise. -/
theorem natStep_apply {M s : V} (hs : s ∈ˢ natStepSpace V M) :
    ∀ k, k ∈ˢ (omega : V) → ∀ ih, ih ∈ˢ app M k →
      app (app s k) ih ∈ˢ app M (natsucc k) :=
  fun k hk _ hih => by
    have h1 : app s k ∈ˢ piV (app M k) fun _ => app M (natsucc k) := app_mem_piV hs hk
    exact app_mem_piV h1 hih

theorem natRecV_mem_fibre {M z s n : V}
    (hz : z ∈ˢ app M natzero) (hs : s ∈ˢ natStepSpace V M)
    (hn : n ∈ˢ (omega : V)) : natrec z s n ∈ˢ app M n :=
  natrec_mem hz (natStep_apply V hs) hn

/-- ι for `Nat.rec`: four βs, no premise but domain membership. -/
theorem natRecV_app {u : Nat} {M z s n : V} (hM : M ∈ˢ natMotiveSpace V u)
    (hz : z ∈ˢ app M natzero) (hs : s ∈ˢ natStepSpace V M)
    (hn : n ∈ˢ (omega : V)) :
    app (app (app (app (natRecV V u) M) z) s) n = natrec z s n := by
  rw [natRecV, app_lamV hM, app_lamV hz, app_lamV hs, app_lamV hn]

/-- `Nat.rec` inhabits its type. -/
theorem natRecV_mem (u : Nat) :
    natRecV V u ∈ˢ piV (natMotiveSpace V u) fun M =>
      piV (app M natzero) fun _ =>
        piV (natStepSpace V M) fun _ =>
          piV omega fun n => app M n := by
  refine lamV_mem (fun M hM => lamV_mem (fun z hz => lamV_mem (fun s hs =>
    lamV_mem (fun n hn => natRecV_mem_fibre V hz hs hn)
      fun n hn => IsTy_of_mem_univ (natMotive_apply V hM hn))
    fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV

/-! ## The dependent pair `.psigma` -/

/-! ## `Quot` -/

/-- `A → A → Prop`.  Over an inhabited `A` both function spaces are
graph spaces (`Prop` is a type, not a truth value); over an empty `A`
the space is `{pt}`. -/
noncomputable def relSpace (A : V) : V :=
  piV A fun _ => piV A fun _ => univ 0

/-- **The level a quotient is built at**, over its domain level `u`: `u` in the released
kernel's form, `max 1 u` in the lifted one of lean4 PR #15023 (`ConLeche.quotSortOf`), where a
quotient of a proposition is a type. -/
def qcl (lifted : Bool) (u : Nat) : Nat := if lifted then max 1 u else u

theorem le_qcl (b : Bool) (u : Nat) : u ≤ qcl b u := by
  cases b
  · exact Nat.le_refl u
  · exact Nat.le_max_right _ _

@[simp] theorem qcl_false (u : Nat) : qcl false u = u := rfl

/-- In the lifted form the quotient is never a proposition. -/
theorem qcl_true_ne_zero (u : Nat) : qcl true u ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))

/-- A quotient is a proposition only at a propositional domain. -/
theorem eq_zero_of_qcl {b : Bool} {u : Nat} (h : qcl b u = 0) : u = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ le_qcl b u)

/-- `Quot.{u}` — a type former over `Sort u`, building its quotient at the construction level
`c` (`qcl`). -/
noncomputable def quotV (u c : Nat) : V :=
  lamV (univ u) fun A =>
    lamV (relSpace V A) fun R => quotSet c A R

theorem quotV_app {u c : Nat} {A R : V} (hA : A ∈ˢ (univ u : V))
    (hR : R ∈ˢ relSpace V A) :
    app (app (quotV V u c) A) R = quotSet c A R := by
  rw [quotV, app_lamV hA, app_lamV hR]

/-- The relation space is a type. -/
theorem IsTy_relSpace (A : V) : IsTy (relSpace V A) := IsTy_piV

/-- `Quot.mk.{u}`, at the construction level `c`. -/
noncomputable def quotMkV (u c : Nat) : V :=
  lamV (univ u) fun A =>
    lamV (relSpace V A) fun R =>
      lamV A fun a => quotClass c A R a

theorem quotMkV_app {u c : Nat} {A R a : V} (hA : A ∈ˢ (univ u : V))
    (hR : R ∈ˢ relSpace V A) (ha : a ∈ˢ A) :
    app (app (app (quotMkV V u c) A) R) a = quotClass c A R a := by
  rw [quotMkV, app_lamV hA, app_lamV hR, app_lamV ha]

/-- The lift of `f` to the quotient: the abstraction over the quotient
set applying `f` to each class's representative. -/
noncomputable def quotLiftR (u : Nat) (A R f : V) : V :=
  lamV (quotSet u A R) fun q => app f (qrep u A R q)

theorem quotLiftR_app {u : Nat} {A R f q : V} (hq : q ∈ˢ quotSet u A R) :
    app (quotLiftR V u A R f) q = app f (qrep u A R q) := by
  rw [quotLiftR]; exact app_lamV hq

theorem quotLiftR_mem {u : Nat} {A R f B : V}
    (hf : f ∈ˢ piV A fun _ => B) (hB : IsTy B) :
    quotLiftR V u A R f ∈ˢ piV (quotSet u A R) fun _ => B :=
  lamV_mem (fun _q hq => app_mem_piV hf (qrep_spec hq).1) fun _ _ => hB

/-! ## `Quot.lift` -/

/-- `∀ a b, r a b → f a = f b`. -/
noncomputable def quotInvSpace (A R f : V) : V :=
  piV A fun a => piV A fun b =>
    piV (app (app R a) b) fun _ => eqv (app f a) (app f b)

/-- The invariance premise, read off a proof's membership: three
eliminations. -/
theorem quotInv_of_mem {A R f h : V} (hh : h ∈ˢ quotInvSpace V A R f) :
    ∀ a b, a ∈ˢ A → b ∈ˢ A → (∃ w, w ∈ˢ app (app R a) b) →
      app f a = app f b := by
  intro a b ha hb hw
  obtain ⟨wv, hwv⟩ := hw
  rw [quotInvSpace] at hh
  have h1 : app h a ∈ˢ piV A fun b =>
      piV (app (app R a) b) fun _ => eqv (app f a) (app f b) := app_mem_piV hh ha
  have h2 : app (app h a) b ∈ˢ
      piV (app (app R a) b) fun _ => eqv (app f a) (app f b) := app_mem_piV h1 hb
  have h3 := app_mem_piV h2 hwv
  exact eq_of_mem_eqv h3

/-- `Quot.lift.{u,v}`, over the quotient at the construction level `c`. -/
noncomputable def quotLiftV (u v c : Nat) : V :=
  lamV (univ u) fun A =>
    lamV (relSpace V A) fun R =>
      lamV (univ v) fun B =>
        lamV (piV A fun _ => B) fun f =>
          lamV (quotInvSpace V A R f) fun _ => quotLiftR V c A R f

/-- **ι for `Quot.lift`**: five βs, no premise but domain membership. -/
theorem quotLiftV_app {u v c : Nat} {A R B f h : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A)
    (hB : B ∈ˢ (univ v : V)) (hf : f ∈ˢ piV A fun _ => B)
    (hh : h ∈ˢ quotInvSpace V A R f) :
    app (app (app (app (app (quotLiftV V u v c) A) R) B) f) h =
      quotLiftR V c A R f := by
  rw [quotLiftV, app_lamV hA, app_lamV hR, app_lamV hB, app_lamV hf, app_lamV hh]

/-- `Quot.lift` inhabits its type. -/
theorem quotLiftV_mem (u v c : Nat) :
    quotLiftV V u v c ∈ˢ piV (univ u : V) fun A =>
      piV (relSpace V A) fun R =>
        piV (univ v : V) fun B =>
          piV (piV A fun _ => B) fun f =>
            piV (quotInvSpace V A R f) fun _ =>
              piV (quotSet c A R) fun _ => B :=
  lamV_mem (fun _ _ => lamV_mem (fun _ _ => lamV_mem (fun _ hB =>
    lamV_mem (fun _ hf => lamV_mem (fun _ _ => quotLiftR_mem V hf (IsTy_of_mem_univ hB))
      fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV)
    fun _ _ => IsTy_piV) fun _ _ => IsTy_piV

/-! ## `Classical.choice` -/

/-- `¬¬A`, i.e. `(A → False) → False`: a truth value. -/
noncomputable def dnegSpace (A : V) : V :=
  piR 0 (piR 0 A fun _ => empty) fun _ => empty

theorem piR_zero_empty (B : V → V) : piR 0 (empty : V) B = unitSet := by
  rw [piR_zero, truthVal_eq_unitSet (fun x hx => absurd hx (not_mem_empty x))]

/-- `empty` (`False`) is a truth value. -/
theorem empty_mem_univZero : (empty : V) ∈ˢ (univZero : V) := by
  have h0 := empty_mem_univ (V := V) 0
  rwa [univ_zero] at h0

/-- A `¬¬A` inhabitant witnesses that `A` is inhabited. -/
theorem exists_mem_of_dneg {A h : V} (hh : h ∈ˢ dnegSpace V A) :
    ∃ x, x ∈ˢ A := by
  rcases Classical.em (∃ x, x ∈ˢ A) with hex | hne
  · exact hex
  · exfalso
    have hA : A = empty := eq_empty fun z hz => hne ⟨z, hz⟩
    subst hA
    have hpt : (pt : V) ∈ˢ piR 0 (empty : V) fun _ => (empty : V) := by
      rw [piR_zero_empty]; exact pt_mem_unitSet
    rw [dnegSpace] at hh
    exact not_mem_empty _ (app_mem_piR hh hpt fun _ _ _ => empty_mem_univZero V)

/-- `Classical.choice.{u}`. -/
noncomputable def choiceV (u : Nat) : V :=
  lamV (univ u) fun A => lamV (dnegSpace V A) fun _ => schoice A

/-! ## `Empty.rec` -/

/-- `Empty.{u} → Sort v`: `{pt}`, the domain being empty. -/
noncomputable def emptyMotiveSpace (v : Nat) : V :=
  piV empty fun _ => univ v

/-- `Empty.rec.{u,v}`: an abstraction over an abstraction over `∅`,
the point. -/
noncomputable def emptyRecV (v : Nat) : V :=
  lamV (emptyMotiveSpace V v) fun _ => lamV empty fun _ => empty

end ConLeche.SetModel
