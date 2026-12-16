module

public import ConLeche.SetModel.Ops
public import ConLeche.SetTheory.Derive.Quot
import ConLeche.SetTheory.Derive.Choice
public import ConLeche.SetTheory.Derive.LfpTuple
public import ConLeche.SetModel.TupleTower
import ConLeche.SetModel.DefTactic

@[expose] public section

/-!
# The built-in constants

The values of the built-in constants (`natRecV`, `quotV`, `psigmaV`, `lfpFamV`, …), over the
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
`quotLiftR` is the choice-free bounded separation graph over
`prod (quotSet c A R) B` (or `pt` when all values of `f` on `A` are
`pt`), with `quotLiftV` definable without `qrep`.  `choiceV` uses the
internal universe choice function `univChoiceFn u` (no global `schoice`).
`natRecV` uses internal Dedekind recursion `natrec`.  The least fixed
points' families are members of the value-read family space
`lfpFamSpace` (`famOf`).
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

@[fo_def] theorem defFun_natMotiveSpace {V : Type w} [SetTheory V] {k : Nat} (u : Nat) :
    DefFun k fun (_ : Fin k → V) => natMotiveSpace V u :=
  DefFun.const _

/-- `(n : Nat) → M n → M (n+1)`, the minor-premise space. -/
noncomputable def natStepSpace (M : V) : V :=
  piV omega fun n => piV (app M n) fun _ => app M (natsucc n)

@[fo_def] theorem defFun_natStepSpace {V : Type w} [SetTheory V] {k : Nat} {M : (Fin k → V) → V}
    (hM : DefFun k M) : DefFun k fun env => natStepSpace V (M env) := by
  unfold natStepSpace; fo_def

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

/-- `A → Sort v`, the fibre space, as the value reading has it: over an
empty `A` it is `{pt}` (task #342, L16). -/
noncomputable def psigmaFibreSpace (v : Nat) (A : V) : V :=
  piV A fun _ => univ v

@[fo_def] theorem defFun_psigmaFibreSpace {V : Type w} [SetTheory V] {k : Nat} (v : Nat)
    {A : (Fin k → V) → V} (hA : DefFun k A) :
    DefFun k fun env => psigmaFibreSpace V v (A env) := by
  unfold psigmaFibreSpace; fo_def

theorem psigmaFibre_apply {v : Nat} {A B a : V} (hB : B ∈ˢ psigmaFibreSpace V v A)
    (ha : a ∈ˢ A) : app B a ∈ˢ (univ v : V) :=
  app_mem_piV hB ha

/-- Over an inhabited `A` the fibre space is the graph space. -/
theorem lamR_mem_psigmaFibreSpace {v : Nat} {A x : V} {F : V → V}
    {hG : HasGraph A F} (hx : x ∈ˢ A)
    (hF : ∀ y, y ∈ˢ A → F y ∈ˢ (univ v : V)) :
    lamR (v + 1) A F hG ∈ˢ psigmaFibreSpace V v A := by
  unfold psigmaFibreSpace
  rw [piV_univ_eq_pos (Nat.succ_ne_zero v) hx _ fun _ _ => ⟨v, rfl⟩]
  exact lamR_mem hF

/-- A family of types over `A` is in the fibre space. -/
theorem lamV_mem_psigmaFibreSpace {v : Nat} {A : V} {F : V → V}
    {hG : HasGraph A F} (hF : ∀ x, x ∈ˢ A → F x ∈ˢ (univ v : V)) :
    lamV A F hG ∈ˢ psigmaFibreSpace V v A :=
  lamV_mem hF fun _ _ => IsTy_univ v

/-- The fibre space is inhabited: by the constant family `∅` (the
point over an empty domain). -/
theorem lamV_empty_mem_psigmaFibreSpace (v : Nat) (A : V) :
    lamV A (fun _ => (empty : V)) ∈ˢ psigmaFibreSpace V v A :=
  lamV_mem_psigmaFibreSpace V fun _ _ => empty_mem_univ v

/-- The dependent pair `.psigma.{u,v}` — a type former. -/
noncomputable def psigmaV (u v : Nat) : V :=
  lamV (univ u) fun A =>
    lamV (psigmaFibreSpace V v A) fun B =>
      sigmaSet (Nat.max u v) A fun x => app B x

theorem psigmaV_app {u v : Nat} {A B : V} (hA : A ∈ˢ (univ u : V))
    (hB : B ∈ˢ psigmaFibreSpace V v A) :
    app (app (psigmaV V u v) A) B = sigmaSet (Nat.max u v) A fun x => app B x := by
  rw [psigmaV, app_lamV hA, app_lamV hB]

/-- A dependent pair type is a type. -/
theorem IsTy_app_psigmaV {u v : Nat} {A B : V} (hA : A ∈ˢ (univ u : V))
    (hB : B ∈ˢ psigmaFibreSpace V v A) : IsTy (app (app (psigmaV V u v) A) B) := by
  rw [psigmaV_app V hA hB]
  exact IsTy_of_mem_univ (sigma_mem_univ hA fun x hx => psigmaFibre_apply V hB hx)

/-- The pair former inhabits its type. -/
theorem psigmaV_mem (u v : Nat) :
    psigmaV V u v ∈ˢ piV (univ u : V) fun A =>
      piV (psigmaFibreSpace V v A) fun _ => (univ (Nat.max u v) : V) :=
  lamV_mem (fun _ hA => lamV_mem (fun _ hB =>
      sigma_mem_univ hA fun _ hx => psigmaFibre_apply V hB hx)
    fun _ _ => IsTy_univ _) fun _ _ => IsTy_piV

/-- The pair former is the graph regime's at both binders: its domains
are inhabited and its values are types. -/
theorem psigmaV_eq_lamR (u v : Nat) :
    psigmaV V u v = lamR (Nat.max u v + 1) (univ u : V) fun A =>
      lamR (Nat.max u v + 1) (psigmaFibreSpace V v A) fun B =>
        sigmaSet (Nat.max u v) A fun x => app B x := by
  have hin : ∀ A, A ∈ˢ (univ u : V) →
      (lamV (psigmaFibreSpace V v A) fun B => sigmaSet (Nat.max u v) A fun x => app B x)
        = lamR (Nat.max u v + 1) (psigmaFibreSpace V v A) fun B =>
          sigmaSet (Nat.max u v) A fun x => app B x := fun A hA =>
    lamV_eq_pos (Nat.succ_ne_zero _) (lamV_empty_mem_psigmaFibreSpace V v A)
      (ne_pt_of_mem_univ (sigma_mem_univ hA fun _ hx =>
        psigmaFibre_apply V (lamV_empty_mem_psigmaFibreSpace V v A) hx))
  rw [psigmaV, lamV_eq_pos (Nat.succ_ne_zero _) (empty_mem_univ u)
    (by rw [hin _ (empty_mem_univ u)]; exact lamR_ne_pt (Nat.succ_ne_zero _))]
  exact lamR_congr hin

/-- Its constructor `.psigmaMk.{u,v}`.  At `max u v = 0` the pair type
is a truth value, so the pair is the point; the abstractions over it
are the point too. -/
noncomputable def psigmaMkV (u v : Nat) : V :=
  lamV (univ u) fun A =>
    lamV (psigmaFibreSpace V v A) fun B =>
      lamV A fun a =>
        lamV (app B a) fun b => if Nat.max u v = 0 then pt else spair a b

theorem psigmaMkV_app {u v : Nat} {A B a b : V} (hA : A ∈ˢ (univ u : V))
    (hB : B ∈ˢ psigmaFibreSpace V v A) (ha : a ∈ˢ A) (hb : b ∈ˢ app B a) :
    app (app (app (app (psigmaMkV V u v) A) B) a) b =
      if Nat.max u v = 0 then pt else spair a b := by
  rw [psigmaMkV, app_lamV hA, app_lamV hB, app_lamV ha, app_lamV hb]

/-- Where the pair type is a truth value the constructor is the point. -/
theorem psigmaMkV_eq_pt {u v : Nat} (hw : Nat.max u v = 0) : psigmaMkV V u v = pt :=
  lamV_eq_pt fun _ _ => lamV_eq_pt fun _ _ => lamV_eq_pt fun _ _ => lamV_eq_pt fun _ _ =>
    ite_eq_left hw

/-- The pair constructor inhabits its type. -/
theorem psigmaMkV_mem (u v : Nat) :
    psigmaMkV V u v ∈ˢ piV (univ u : V) fun A =>
      piV (psigmaFibreSpace V v A) fun B =>
        piV A fun a => piV (app B a) fun _ =>
          sigmaSet (Nat.max u v) A fun x => app B x := by
  refine lamV_mem (fun A hA => lamV_mem (fun B hB => lamV_mem (fun a ha =>
    lamV_mem (fun b hb => ?_) fun _ _ =>
      IsTy_of_mem_univ (sigma_mem_univ hA fun _ hx => psigmaFibre_apply V hB hx))
    fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  split
  · rename_i hw
    rw [hw]
    exact pt_mem_sigma ha hb
  · rename_i hw
    exact spair_mem hw ha hb

/-! ## `Quot` -/

/-- `A → A → Prop`.  Over an inhabited `A` both function spaces are
graph spaces (`Prop` is a type, not a truth value); over an empty `A`
the space is `{pt}`. -/
noncomputable def relSpace (A : V) : V :=
  piV A fun _ => piV A fun _ => univ 0

@[fo_def] theorem defFun_relSpace {V : Type w} [SetTheory V] {k : Nat} {A : (Fin k → V) → V}
    (hA : DefFun k A) : DefFun k fun env => relSpace V (A env) := by
  unfold relSpace; fo_def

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

/-- A quotient is a type. -/
theorem IsTy_app_quotV {u c : Nat} (huc : u ≤ c) {A R : V} (hA : A ∈ˢ (univ u : V))
    (hR : R ∈ˢ relSpace V A) : IsTy (app (app (quotV V u c) A) R) := by
  rw [quotV_app V hA hR]; exact IsTy_of_mem_univ (quotSet_mem_univ (univ_mono huc _ hA))

/-- `Quot.mk.{u}`, at the construction level `c`. -/
noncomputable def quotMkV (u c : Nat) : V :=
  lamV (univ u) fun A =>
    lamV (relSpace V A) fun R =>
      lamV A fun a => quotClass c A R a

theorem quotMkV_app {u c : Nat} {A R a : V} (hA : A ∈ˢ (univ u : V))
    (hR : R ∈ˢ relSpace V A) (ha : a ∈ˢ A) :
    app (app (app (quotMkV V u c) A) R) a = quotClass c A R a := by
  rw [quotMkV, app_lamV hA, app_lamV hR, app_lamV ha]

open Classical in
/-- Choice-free quotient lift at construction level `c`: `pt` if `f` sends every member of `A`
to `pt`, otherwise the bounded separation graph inside `prod (quotSet c A R) B`. -/
noncomputable def quotLiftR (c : Nat) (A R B f : V) : V :=
  if ∀ a, a ∈ˢ A → app f a = pt then pt
  else sep (prod (quotSet c A R) B)
    (fun p => ∃ a, a ∈ˢ A ∧ ∃ x y, p = kpair x y ∧ x = quotClass c A R a ∧ y = app f a)

@[fo_def] theorem DefFun.quotLiftR_apply {V : Type w} [SetTheory V] {k : Nat} (c : Nat)
    {A R B f : (Fin k → V) → V}
    (hA : DefFun k A) (hR : DefFun k R) (hB : DefFun k B) (hf : DefFun k f) :
    DefFun k fun env => quotLiftR V c (A env) (R env) (B env) (f env) := by
  unfold quotLiftR; fo_def

theorem quotLiftR_app {c : Nat} {A R B f a : V}
    (hA : A ∈ˢ (univ c : V))
    (hf : f ∈ˢ piV A fun _ => B)
    (hinv : ∀ a' b', a' ∈ˢ A → b' ∈ˢ A → (∃ w, w ∈ˢ app (app R a') b') →
      app f a' = app f b')
    (ha : a ∈ˢ A) :
    app (quotLiftR V c A R B f) (quotClass c A R a) = app f a := by
  unfold quotLiftR
  by_cases hc : ∀ x, x ∈ˢ A → app f x = pt
  · rw [ite_eq_left hc, app_pt, hc a ha]
  · rw [ite_eq_right hc]
    let S := sep (prod (quotSet c A R) B)
      (fun p => ∃ a', a' ∈ˢ A ∧ ∃ x y, p = kpair x y ∧ x = quotClass c A R a' ∧ y = app f a')
    have hSne : S ≠ pt := by
      intro heq
      have htag : (ptTag : V) ∈ˢ S := heq ▸ ptTag_mem_pt
      obtain ⟨x, -, y, -, hkp⟩ := mem_prod.mp (sep_subset _ htag)
      exact ptTag_ne_kpair x y hkp
    have hmem : kpair (quotClass c A R a) (app f a) ∈ˢ S :=
      mem_sep.mpr ⟨mem_prod.mpr ⟨quotClass c A R a, quotClass_mem ha,
          app f a, app_mem_piV hf ha, rfl⟩,
        a, ha, quotClass c A R a, app f a, rfl, rfl, rfl⟩
    refine app_eq_of_unique hSne hmem fun y' hy' => ?_
    obtain ⟨_, a', ha', x, y, hkp, rfl, rfl⟩ := mem_sep.mp hy'
    obtain ⟨hcls, rfl⟩ := kpair_inj hkp
    exact (app_eq_of_quotClass_eq hA ha ha' hinv hcls).symm

theorem quotLiftR_mem {c : Nat} {A R B f : V}
    (hA : A ∈ˢ (univ c : V)) (hB : IsTy B)
    (hf : f ∈ˢ piV A fun _ => B)
    (hinv : ∀ a b, a ∈ˢ A → b ∈ˢ A → (∃ w, w ∈ˢ app (app R a) b) →
      app f a = app f b) :
    quotLiftR V c A R B f ∈ˢ piV (quotSet c A R) fun _ => B := by
  unfold quotLiftR
  by_cases hc : ∀ a, a ∈ˢ A → app f a = pt
  · rw [ite_eq_left hc]
    refine (pt_mem_piV_iff (fun _ _ => hB)).mpr fun q hq => ?_
    obtain ⟨a, ha, rfl⟩ := quotClass_surj hq
    rw [← hc a ha]
    exact app_mem_piV hf ha
  · rw [ite_eq_right hc]
    have hnex : ∃ a₀, a₀ ∈ˢ A ∧ app f a₀ ≠ pt :=
      Classical.byContradiction fun hne => hc fun a ha =>
        Classical.byContradiction fun hne_pt => hne ⟨a, ha, hne_pt⟩
    obtain ⟨a₀, ha₀, hne_pt⟩ := hnex
    have hB0 : ¬ B ∈ˢ (univZero : V) := fun hz =>
      hne_pt (eq_pt_of_mem_univZero hz (app_mem_piV hf ha₀))
    rw [piV_eq_pos Nat.one_ne_zero (quotClass_mem (u := c) (R := R) ha₀) hB0,
      piR_pos Nat.one_ne_zero, mem_piSet]
    refine ⟨sep_subset, fun q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := quotClass_surj hq
    refine ⟨app f a, mem_sep.mpr ⟨mem_prod.mpr ⟨quotClass c A R a, quotClass_mem ha,
        app f a, app_mem_piV hf ha, rfl⟩,
      a, ha, quotClass c A R a, app f a, rfl, rfl, rfl⟩, fun y' hy' => ?_⟩
    obtain ⟨_, a', ha', x, y, hkp, rfl, rfl⟩ := mem_sep.mp hy'
    obtain ⟨hcls, rfl⟩ := kpair_inj hkp
    exact (app_eq_of_quotClass_eq hA ha ha' hinv hcls).symm

/-! ## `Quot.lift` -/

/-- `∀ a b, r a b → f a = f b`. -/
noncomputable def quotInvSpace (A R f : V) : V :=
  piV A fun a => piV A fun b =>
    piV (app (app R a) b) fun _ => eqv (app f a) (app f b)

@[fo_def] theorem defFun_quotInvSpace {V : Type w} [SetTheory V] {k : Nat}
    {A R f : (Fin k → V) → V}
    (hA : DefFun k A) (hR : DefFun k R) (hf : DefFun k f) :
    DefFun k fun env => quotInvSpace V (A env) (R env) (f env) := by
  unfold quotInvSpace; fo_def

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
          lamV (quotInvSpace V A R f) fun _ => quotLiftR V c A R B f

/-- **ι for `Quot.lift`**: five βs, no premise but domain membership. -/
theorem quotLiftV_app {u v c : Nat} {A R B f h : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A)
    (hB : B ∈ˢ (univ v : V)) (hf : f ∈ˢ piV A fun _ => B)
    (hh : h ∈ˢ quotInvSpace V A R f) :
    app (app (app (app (app (quotLiftV V u v c) A) R) B) f) h =
      quotLiftR V c A R B f := by
  rw [quotLiftV, app_lamV hA, app_lamV hR, app_lamV hB, app_lamV hf, app_lamV hh]

/-- `Quot.lift` inhabits its type. -/
theorem quotLiftV_mem {u v c : Nat} (huc : u ≤ c) :
    quotLiftV V u v c ∈ˢ piV (univ u : V) fun A =>
      piV (relSpace V A) fun R =>
        piV (univ v : V) fun B =>
          piV (piV A fun _ => B) fun f =>
            piV (quotInvSpace V A R f) fun _ =>
              piV (quotSet c A R) fun _ => B :=
  lamV_mem (fun _ hA => lamV_mem (fun _ _ => lamV_mem (fun _ hB =>
    lamV_mem (fun _ hf => lamV_mem (fun _ hh =>
      quotLiftR_mem V (univ_mono huc _ hA) (IsTy_of_mem_univ hB) hf (quotInv_of_mem V hh))
      fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV)
    fun _ _ => IsTy_piV) fun _ _ => IsTy_piV

/-! ## `Classical.choice` -/

/-- `¬¬A`, i.e. `(A → False) → False`: a truth value. -/
noncomputable def dnegSpace (A : V) : V :=
  piR 0 (piR 0 A fun _ => empty) fun _ => empty

@[fo_def] theorem defFun_dnegSpace {V : Type w} [SetTheory V] {k : Nat} {A : (Fin k → V) → V}
    (hA : DefFun k A) : DefFun k fun env => dnegSpace V (A env) := by
  unfold dnegSpace; fo_def

theorem piR_zero_empty (B : V → V) : piR 0 (empty : V) B = unitSet := by
  rw [piR_zero, truthVal_eq_unitSet (fun x hx => absurd hx (not_mem_empty x))]

/-- `empty` (`False`) is a truth value. -/
theorem empty_mem_univZero : (empty : V) ∈ˢ (univZero : V) := by
  have h0 := empty_mem_univ (V := V) 0
  rwa [univ_zero] at h0

/-- The value-read `¬¬A` is `dnegSpace`: every fibre is `False`. -/
theorem piV_dneg_eq (A : V) :
    (piV (piV A fun _ => (empty : V)) fun _ => (empty : V)) = dnegSpace V A := by
  rw [piV_eq_zero fun _ _ => empty_mem_univZero V, dnegSpace]
  exact piR_ext (piV_eq_zero fun _ _ => empty_mem_univZero V) fun _ _ => rfl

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

/-- `Classical.choice.{u}`, using the internal universe choice function `univChoiceFn u`. -/
noncomputable def choiceV (u : Nat) : V :=
  lamV (univ u) fun A => lamV (dnegSpace V A) fun _ => app (univChoiceFn u) A

theorem choiceV_app {u : Nat} {A h : V} (hA : A ∈ˢ (univ u : V))
    (hh : h ∈ˢ dnegSpace V A) : app (app (choiceV V u) A) h = app (univChoiceFn u) A := by
  rw [choiceV, app_lamV hA, app_lamV hh]

/-- `Classical.choice` inhabits its type. -/
theorem choiceV_mem (u : Nat) :
    choiceV V u ∈ˢ piV (univ u : V) fun A => piV (dnegSpace V A) fun _ => A :=
  lamV_mem (fun _ hA => lamV_mem (fun _ hh => app_univChoiceFn_mem hA (exists_mem_of_dneg V hh))
    fun _ _ => IsTy_of_mem_univ hA) fun _ _ => IsTy_piV

/-! ## `Empty.rec` -/

/-- `Empty.{u} → Sort v`: `{pt}`, the domain being empty. -/
noncomputable def emptyMotiveSpace (v : Nat) : V :=
  piV empty fun _ => univ v

@[fo_def] theorem defFun_emptyMotiveSpace {V : Type w} [SetTheory V] {k : Nat} (v : Nat) :
    DefFun k fun (_ : Fin k → V) => emptyMotiveSpace V v :=
  DefFun.const _

/-- `Empty.rec.{u,v}`: an abstraction over an abstraction over `∅`,
the point. -/
noncomputable def emptyRecV (v : Nat) : V :=
  lamV (emptyMotiveSpace V v) fun _ => lamV empty fun _ => empty

/-! ## `lfpFam` (task #188, indexed)

The least pre-fixed point of a functor on FAMILIES over an index set `I`
(`lfpFamSet`, `ConLeche/SetTheory/Derive/LfpFam.lean`).  The family space
`I → Sort w` is the value reading's (`piV`: `{pt}` over an empty `I`,
the graphs into `univ w` otherwise), and the least fixed points are its
members (`famOf`).  Total: the value is a member of the family space
for EVERY functor. -/

/-- `I → Sort w`, the family space, as the value reading has it. -/
noncomputable def lfpFamSpace (w : Nat) (I : V) : V := piV I fun _ => univ w

@[fo_def] theorem defFun_lfpFamSpace {V : Type w} [SetTheory V] {k : Nat} (w : Nat)
    {I : (Fin k → V) → V} (hI : DefFun k I) :
    DefFun k fun env => lfpFamSpace V w (I env) := by
  unfold lfpFamSpace; fo_def

/-- **The family space is the families of types** (`famSpaceIn`, whose
empty-index case is the value reading's `{pt}`; task #342, L16). -/
theorem lfpFamSpace_eq (w : Nat) (I : V) : lfpFamSpace V w I = famSpaceIn (univ w) I := by
  unfold lfpFamSpace
  by_cases hI : ∃ i, i ∈ˢ I
  · obtain ⟨i, hi⟩ := hI
    rw [famSpaceIn_of_ne ⟨i, hi⟩, piV_univ_eq_pos (Nat.succ_ne_zero w) hi _
      (fun _ _ => ⟨w, rfl⟩), piR_pos (Nat.succ_ne_zero w)]
  · rw [famSpaceIn_of_empty hI, piV_of_empty fun x hx => hI ⟨x, hx⟩]

/-- Over an inhabited index set the family space is the graph space. -/
theorem lfpFamSpace_eq_pos (w : Nat) {I i : V} (hi : i ∈ˢ I) :
    lfpFamSpace V w I = piR (w + 1) I fun _ => univ w :=
  piV_univ_eq_pos (Nat.succ_ne_zero w) hi _ fun _ _ => ⟨w, rfl⟩

/-- **The value reading's abstraction of a family of non-points is the
family** (`famOf`): the graph over an inhabited domain, the point over an
empty one. -/
theorem lamV_eq_famOf {A : V} {F : V → V} {hG : HasGraph A F}
    (h : ∀ x, x ∈ˢ A → F x ≠ pt) :
    lamV A F hG = famOf F A hG := by
  by_cases hA : ∃ x, x ∈ˢ A
  · obtain ⟨x, hx⟩ := hA
    rw [famOf_of_ne ⟨x, hx⟩]
    exact lamV_eq_graph (lamV_ne_pt_of hx (h x hx))
  · rw [famOf_of_empty hA]
    exact lamV_of_empty fun x hx => hA ⟨x, hx⟩

/-- A family of types is in the type `I → Sort w`. -/
theorem famOf_mem_lfpFamSpace {w : Nat} {I : V} {G : V → V} {hG : HasGraph I G}
    (h : ∀ i, i ∈ˢ I → G i ∈ˢ (univ w : V)) : famOf G I hG ∈ˢ lfpFamSpace V w I := by
  rw [lfpFamSpace_eq]; exact famOf_mem_famSpaceIn h

/-- The least fixed points' family space is inside the type `I → Sort w`. -/
theorem famSpace_subset_lfpFamSpace (w : Nat) (I : V) : famSpace w I ⊆ˢ lfpFamSpace V w I := by
  rw [lfpFamSpace_eq]
  exact famSpace_subset_univ w I

/-- `(I → Sort w) → (I → Sort w)`, the functor space. -/
noncomputable def lfpFamFunSpace (w : Nat) (I : V) : V :=
  piV (lfpFamSpace V w I) fun _ => lfpFamSpace V w I

@[fo_def] theorem defFun_lfpFamFunSpace {V : Type w} [SetTheory V] {k : Nat} (w : Nat)
    {I : (Fin k → V) → V} (hI : DefFun k I) :
    DefFun k fun env => lfpFamFunSpace V w (I env) := by
  unfold lfpFamFunSpace; fo_def

/-- `lfpFam.{u,w}`. -/
noncomputable def lfpFamV (u w : Nat) : V :=
  lamV (univ u) fun I =>
    lamV (lfpFamFunSpace V w I) fun F => lfpFamSet w I F

theorem max_succ_ne_zero (u w : Nat) : Nat.max u (w + 1) ≠ 0 := by
  show max u (w + 1) ≠ 0
  rw [Nat.max_def]
  split <;> omega

theorem lfpFamSet_mem_space (w : Nat) (I F : V) : lfpFamSet w I F ∈ˢ lfpFamSpace V w I :=
  famSpace_subset_lfpFamSpace V w I _ (lfpFamSet_mem w I F)

theorem lfpFamV_mem (u w : Nat) :
    lfpFamV V u w ∈ˢ piV (univ u : V) fun I =>
      piV (lfpFamFunSpace V w I) fun _ => lfpFamSpace V w I :=
  lamV_mem (fun I _ => lamV_mem (fun F _ => lfpFamSet_mem_space V w I F)
    fun _ _ => IsTy_piV) fun _ _ => IsTy_piV

end ConLeche.SetModel
