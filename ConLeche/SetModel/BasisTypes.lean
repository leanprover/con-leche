module

public import ConLeche.SetModel.Value
import ConLeche.SetModel.DefTactic

@[expose] public section

/-!
# The pinned basis constants' types as sets: `Nat`, `Empty`, `False` (task NOTERM, L4; §5.2 (h))

The set-level type of each pinned constant of the `Nat`, `Empty` and `False` blocks, and the
membership of its value (`Model/Env/BasisPinned.lean`'s `pinnedVal`) in it.  They replace the
`Term` spellings `BConst.typeAV` (`Semantics/BasisType.lean`) and their `interp` readings
(`Semantics/BasisOk.lean`): `Semantics/BasisTypes.lean` reads each pinned stored type
(`Kernel/Basis/{Nat,Empty,False}.lean`) as the set here, by `eval`.

Each type is a telescope of single binders written out with `piV` (the binders are few and
each depends on the previous ones' values, which is `piTele`'s unfolding at a literal
telescope).  The `Quot`/`Eq` blocks' type spaces are `SetModel/BasisTypesEq.lean`'s.

| constant | value | type |
|---|---|---|
| `Nat`, `Empty` | `ω`, `∅` | `univ 1` |
| `False` | `∅` | `univ 0` |
| `Nat.zero` | `natzero` | `ω` |
| `Nat.succ` | `natSuccV` | `natSuccTyV` |
| `Nat.rec.{u}` | `natRecV u` | `natRecTyV u` |
| `Empty.rec.{u}`, `False.rec.{u}` | `emptyRecV u` | `emptyRecTyV u` |
-/

namespace ConLeche.SetModel

open SetTheory

universe w

variable (V : Type w) [SetTheory V]

/-! ## `Nat` -/

/-- `Nat → Nat`. -/
noncomputable def natSuccTyV : V := piV omega fun _ => omega

/-- `Nat.rec.{u}`'s type: `∀ (motive : Nat → Sort u), motive 0 → (∀ n, motive n →
motive (n+1)) → ∀ t, motive t`. -/
noncomputable def natRecTyV (u : Nat) : V :=
  piV (natMotiveSpace V u) fun M =>
    piV (app M natzero) fun _ =>
      piV (natStepSpace V M) fun _ =>
        piV omega fun n => app M n

theorem natSuccV_mem_ty : natSuccV V ∈ˢ natSuccTyV V := natSuccV_memV V

theorem natRecV_mem_ty (u : Nat) : natRecV V u ∈ˢ natRecTyV V u := natRecV_mem V u

/-- The step space with `Nat.succ`'s value applied is the one the recursor is written with
(`natsucc`): they agree on `ω`. -/
theorem natStepSpace_eq_app (M : V) :
    (piV (omega : V) fun n => piV (app M n) fun _ => app M (app (natSuccV V) n))
      = natStepSpace V M :=
  piV_congr fun n hn => piV_congr fun _ _ => by rw [natSuccV_app V hn]

/-! ## `Empty` and `False` -/

/-- `Empty.rec.{u}`'s type (and `False.rec.{u}`'s): `∀ (motive : ∅ → Sort u) (t : ∅),
motive t`. -/
noncomputable def emptyRecTyV (u : Nat) : V :=
  piV (emptyMotiveSpace V u) fun M => piV empty fun t => app M t

/-- `Empty.rec`: an abstraction over an abstraction over `∅`. -/
theorem emptyRecV_mem_ty (u : Nat) : emptyRecV V u ∈ˢ emptyRecTyV V u :=
  lamV_mem (fun _ _ => lamV_mem (fun t ht => absurd ht (not_mem_empty t))
    fun t ht => absurd ht (not_mem_empty t)) fun _ _ => IsTy_piV

/-! ## The von Neumann successor (the `Nat` block's injections) -/

omit [SetTheory V] in
/-- The von Neumann successor is injective. -/
theorem vsucc_inj' {V : Type w} [SetTheory V] {m m' : V} (h : vsucc m = vsucc m') : m = m' := by
  have h1 : m ∈ˢ vsucc m' := h ▸ mem_vsucc.mpr (Or.inr rfl)
  have h2 : m' ∈ˢ vsucc m := h ▸ mem_vsucc.mpr (Or.inr rfl)
  rcases mem_vsucc.mp h1 with h1 | h1
  · rcases mem_vsucc.mp h2 with h2 | h2
    · exact (SetTheory.no_two_cycle h1 h2).elim
    · exact h2.symm
  · exact h1

omit [SetTheory V] in
/-- A von Neumann successor is not the proof point. -/
theorem vsucc_ne_pt' {V : Type w} [SetTheory V] (m : V) : vsucc m ≠ pt := fun h => by
  have hm : m = ptTag := mem_pt.mp (h ▸ mem_vsucc.mpr (Or.inr rfl))
  subst hm
  have h0 : (empty : V) = ptTag :=
    mem_pt.mp (h ▸ mem_vsucc.mpr (Or.inl empty_mem_ptTag))
  have h1 : (empty : V) ∈ˢ ptTag := empty_mem_ptTag
  rw [← h0] at h1
  exact not_mem_empty _ h1

end ConLeche.SetModel
