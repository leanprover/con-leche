module

public import ConLeche.Semantics.EvalKit
public import ConLeche.Rules.Rel
import ConLeche.Rules.Rigid

public section

/-!
# The io grade's claim on values (task NOTERM, L0 rest)

`Model/Rules/IORel.lean`'s hereditary membership, over `eval` and `WellDenoted` on `Expr`
(the fragment's `IORel`, `whitepaper/Fragment/IOGrade.lean`).  An io-inferred type does not
hold its term; what holds is: the value is the point, or a member of the (graded) type, or —
where the type is syntactically a `∀` — a graph over the `∀`'s domain, not the point
everywhere, whose every application satisfies the claim at the `∀`'s body.

It is keyed on the type's *syntax*, read at `σ` and `ρ`.  The body of a `∀` is read under the
value pushed (`push x ρ`), not opened at a free variable, so the claim carries no depth and
no opened annotation; a claim about an opened body at `setF σ d x` is the claim under
`push x ρ` by `IORel_open` (`eval_open`).  The substitution of a free variable (the
application's argument, `substFvarAt`) and the instantiation of a bound one carry the claim
in one direction (`IORel_substFvarAt`, `IORel_instantiate1`): a type that is not a `∀` may
become one, and a member of the variable's value is then a member of the `∀`'s.
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level BVarIdx push ρ₀)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The member half**: the type is a graded type holding the value. -/
@[expose] def IOMem (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (T : Expr) (v : V) : Prop :=
  WellDenotedTy M φ σ ρ T ∧ v ∈ˢ eval M φ σ ρ T

/-- **The hereditary half**, by recursion on the type's syntax: at a `∀`, a graph over its
(graded) domain that is not everywhere the point, whose every application is the point, a
member of, or hereditarily in the body under the argument.  Nothing at any other type. -/
@[expose] def IOHered (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V) :
    (BVarIdx → V) → Expr → V → Prop
  | ρ, .forallE ty body, v =>
    WellDenotedTy M φ σ ρ ty ∧
      (∃ (F : V → V) (hF : HasGraph (eval M φ σ ρ ty) F), v = graph F (eval M φ σ ρ ty) hF) ∧
      (∃ x, x ∈ˢ eval M φ σ ρ ty ∧ SetTheory.app v x ≠ pt) ∧
      ∀ x, x ∈ˢ eval M φ σ ρ ty →
        SetTheory.app v x = pt ∨ IOMem M φ σ (push x ρ) body (SetTheory.app v x) ∨
          IOHered M φ σ (push x ρ) body (SetTheory.app v x)
  | _, _, _ => False

/-- **The io claim**: the point, a member, or hereditarily a member. -/
@[expose] def IORel (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (T : Expr) (v : V) : Prop :=
  v = pt ∨ IOMem M φ σ ρ T v ∨ IOHered M φ σ ρ T v

/-- **The io claim with its neutral clause**: at a subject whose spine head is no λ and no
`let` (`Expr.ioNeutral`), not hereditary. -/
@[expose] def IORelN (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (e T : Expr) (v : V) : Prop :=
  IORel M φ σ ρ T v ∧ (e.ioNeutral = true → v = pt ∨ IOMem M φ σ ρ T v)

variable {σ : Nat → V}

theorem IOHered_forallE {ρ : BVarIdx → V} {ty body : Expr} {v : V} :
    IOHered M φ σ ρ (.forallE ty body) v ↔
      WellDenotedTy M φ σ ρ ty ∧
        (∃ (F : V → V) (hF : HasGraph (eval M φ σ ρ ty) F), v = graph F (eval M φ σ ρ ty) hF) ∧
        (∃ x, x ∈ˢ eval M φ σ ρ ty ∧ SetTheory.app v x ≠ pt) ∧
        ∀ x, x ∈ˢ eval M φ σ ρ ty → IORel M φ σ (push x ρ) body (SetTheory.app v x) := by
  rw [IOHered]; rfl

/-- The hereditary half lives at a `∀` only. -/
theorem IOHered.forallE {ρ : BVarIdx → V} {T : Expr} {v : V} (h : IOHered M φ σ ρ T v) :
    ∃ ty body, T = .forallE ty body := by
  cases T with
  | forallE ty body => exact ⟨ty, body, rfl⟩
  | _ => simp [IOHered] at h

/-- A membership is the io claim, neutral clause included. -/
theorem IORelN.of_mem {ρ : BVarIdx → V} {e T : Expr} {v : V} (hw : WellDenotedTy M φ σ ρ T)
    (hmem : v ∈ˢ eval M φ σ ρ T) : IORelN M φ σ ρ e T v :=
  ⟨Or.inr (Or.inl ⟨hw, hmem⟩), fun _ => Or.inr ⟨hw, hmem⟩⟩

/-- The point satisfies the io claim. -/
theorem IORelN.pt {ρ : BVarIdx → V} {e T : Expr} : IORelN M φ σ ρ e T (pt : V) :=
  ⟨Or.inl rfl, fun _ => Or.inl rfl⟩

/-- **Where the type is not a `∀`, the claim is the point or a member.** -/
theorem IORel.of_not_forallE {ρ : BVarIdx → V} {T : Expr} {v : V} (h : IORel M φ σ ρ T v)
    (hT : ∀ ty body, T ≠ .forallE ty body) : v = pt ∨ IOMem M φ σ ρ T v := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨ty, body, rfl⟩ := h.forallE
    exact absurd rfl (hT ty body)

/-- **The claim at a type that reduces to a non-`∀`** is a membership, where the value is not
the point: a `∀` reduces only to itself (`Red.rigid`). -/
theorem IORel.mem_of_red {env : Env} {d : Nat} {ρ : BVarIdx → V} {T T' : Expr} {v : V}
    (h : IORel M φ σ ρ T v) (hv : v ≠ pt) (hr : ConLeche.Rules.Red env d T T')
    (hT' : ∀ ty body, T' ≠ .forallE ty body) : IOMem M φ σ ρ T v := by
  rcases h with h | h | h
  · exact absurd h hv
  · exact h
  · obtain ⟨ty, body, rfl⟩ := h.forallE
    exact absurd (ConLeche.Rules.Red.rigid hr trivial) (hT' ty body)

/-- A constant-headed application is no `∀`. -/
theorem not_forallE_of_getAppFn {T : Expr} {c : Name} {us : List Level}
    (h : T.getAppFn = .const c us) : ∀ ty body, T ≠ .forallE ty body := by
  rintro ty body rfl; exact nomatch h

/-! ## Transport along the substitution laws

One lemma does every substitution: an operation `f` on `Expr` that commutes with `∀` and whose
`eval`/`WellDenoted` are those of the original at a transformed valuation carries the claim
from the original (at the transformed valuation) to the image. -/

/-- **The claim through a valuation-changing operation** (see the section note). `τ` says how
the valuation pair moves under a binder. -/
theorem IORel_transport (f : Expr → Expr)
    (σ' : (BVarIdx → V) → Nat → V) (ρ' : (BVarIdx → V) → BVarIdx → V)
    (hfa : ∀ ty body, f (.forallE ty body) = .forallE (f ty) (f body))
    (hev : ∀ e ρ, eval M φ σ ρ (f e) = eval M φ (σ' ρ) (ρ' ρ) e)
    (hwd : ∀ e ρ, WellDenoted M φ σ ρ (f e) ↔ WellDenoted M φ (σ' ρ) (ρ' ρ) e)
    (hpush : ∀ x ρ, σ' (push x ρ) = σ' ρ ∧ ρ' (push x ρ) = push x (ρ' ρ)) :
    ∀ (e : Expr) (ρ : BVarIdx → V) (v : V),
      IORel M φ (σ' ρ) (ρ' ρ) e v → IORel M φ σ ρ (f e) v := by
  have hmem : ∀ e ρ v, IOMem M φ (σ' ρ) (ρ' ρ) e v → IOMem M φ σ ρ (f e) v := by
    intro e ρ v ⟨⟨hw, hty⟩, hm⟩
    exact ⟨⟨(hwd e ρ).mpr hw, by rw [hev]; exact hty⟩, by rw [hev]; exact hm⟩
  intro e
  induction e with
  | forallE ty body _ ihb =>
    intro ρ v h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hmem _ ρ v h))
    · refine Or.inr (Or.inr ?_)
      rw [hfa, IOHered_forallE]
      rw [IOHered_forallE] at h
      obtain ⟨⟨hw, hty⟩, ⟨F, hG, hF⟩, ⟨x₀, hx₀, hne⟩, hall⟩ := h
      refine ⟨⟨(hwd ty ρ).mpr hw, by rw [hev]; exact hty⟩,
        ⟨F, hG.ext (hev ty ρ).symm (fun _ _ => rfl),
          hF.trans (graph_ext (hev ty ρ).symm (fun _ _ => rfl))⟩,
        ⟨x₀, by rw [hev]; exact hx₀, hne⟩, fun x hx => ?_⟩
      rw [hev] at hx
      apply ihb (push x ρ)
      rw [(hpush x ρ).1, (hpush x ρ).2]
      exact hall x hx
  | _ =>
    intro ρ v h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hmem _ ρ v h))
    · obtain ⟨_, _, he⟩ := h.forallE; exact nomatch he

/-- **The claim through instantiation at a closed, graded term**: the claim under the bound
variable's update is the claim at the instantiated type. -/
theorem IORel_instantiate1 {a : Expr} (ha : a.looseBVarsBounded 0 = true)
    (hwa : ∀ ρ : BVarIdx → V, WellDenoted M φ σ ρ a) :
    ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V) (v : V),
      IORel M φ σ (instE k (eval M φ σ ρ a) ρ) e v → IORel M φ σ ρ (e.instantiate1 a k) v := by
  intro e
  induction e with
  | forallE ty body _ ihb =>
    intro k ρ v h
    rcases h with h | h | h
    · exact Or.inl h
    · obtain ⟨⟨hw, hty⟩, hm⟩ := h
      refine Or.inr (Or.inl ⟨⟨(WD_instantiate1 ha _ k ρ (hwa ρ)).mpr hw, ?_⟩, ?_⟩) <;>
        rw [eval_instantiate1 ha] <;> assumption
    · refine Or.inr (Or.inr ?_)
      show IOHered M φ σ ρ (.forallE (ty.instantiate1 a k) (body.instantiate1 a (k + 1))) v
      rw [IOHered_forallE]
      rw [IOHered_forallE] at h
      obtain ⟨⟨hw, hty⟩, ⟨F, hG, hF⟩, ⟨x₀, hx₀, hne⟩, hall⟩ := h
      refine ⟨⟨(WD_instantiate1 ha _ k ρ (hwa ρ)).mpr hw, by rw [eval_instantiate1 ha]; exact hty⟩,
        ⟨F, hG.ext (eval_instantiate1 ha ty k ρ).symm (fun _ _ => rfl),
          hF.trans (graph_ext (eval_instantiate1 ha ty k ρ).symm (fun _ _ => rfl))⟩,
        ⟨x₀, by rw [eval_instantiate1 ha]; exact hx₀, hne⟩, fun x hx => ?_⟩
      rw [eval_instantiate1 ha] at hx
      apply ihb (k + 1) (push x ρ)
      rw [eval_closed ha (push x ρ) ρ, ← push_instE]
      exact hall x hx
  | _ =>
    intro k ρ v h
    rcases h with h | h | h
    · exact Or.inl h
    · obtain ⟨⟨hw, hty⟩, hm⟩ := h
      refine Or.inr (Or.inl ⟨⟨(WD_instantiate1 ha _ k ρ (hwa ρ)).mpr hw, ?_⟩, ?_⟩) <;>
        rw [eval_instantiate1 ha] <;> assumption
    · obtain ⟨_, _, he⟩ := h.forallE; exact nomatch he

/-- **The β/ζ form**: the claim under the argument's value pushed is the claim at the body
instantiated with the argument. -/
theorem IORel_inst0 {a : Expr} (ha : a.looseBVarsBounded 0 = true)
    (hwa : ∀ ρ : BVarIdx → V, WellDenoted M φ σ ρ a) {e : Expr} {ρ : BVarIdx → V} {v : V}
    (h : IORel M φ σ (push (eval M φ σ ρ a) ρ) e v) : IORel M φ σ ρ (e.instantiate1 a) v :=
  IORel_instantiate1 ha hwa e 0 ρ v (by rw [instE_zero]; exact h)

/-- **The claim through the substitution of a free variable** (the application's argument
replacing the opened binder's variable), closed and graded. -/
theorem IORel_substFvarAt {p : Nat} {a : Expr} (ha : a.looseBVarsBounded 0 = true)
    (hwa : WellDenoted M φ σ ρ₀ a) (e : Expr) (ρ : BVarIdx → V) (v : V)
    (h : IORel M φ (substFvarAtVal M φ p a σ) ρ e v) :
    IORel M φ σ ρ (Expr.substFvarAt p a e) v :=
  IORel_transport (M := M) (φ := φ) (σ := σ) (Expr.substFvarAt p a)
    (fun _ => substFvarAtVal M φ p a σ) id (fun _ _ => rfl)
    (fun e ρ => eval_substFvarAt ha e ρ) (fun e ρ => WD_substFvarAt ha hwa e ρ)
    (fun _ _ => ⟨rfl, rfl⟩) e ρ v h

/-- **The claim through a parallel substitution of free variables** (closed, graded
substituents). -/
theorem IORel_substFvars {b D : Nat} {s : Nat → Expr}
    (hs : ∀ i, i < b → (s i).looseBVarsBounded 0 = true)
    (hws : ∀ i, i < b → WellDenoted M φ σ ρ₀ (s i)) (e : Expr) (ρ : BVarIdx → V) (v : V)
    (h : IORel M φ (substFvarsVal M φ b D s σ) ρ e v) :
    IORel M φ σ ρ (Expr.substFvars b D s e) v :=
  IORel_transport (M := M) (φ := φ) (σ := σ) (Expr.substFvars b D s)
    (fun _ => substFvarsVal M φ b D s σ) id (fun _ _ => rfl)
    (fun e ρ => eval_substFvars hs e ρ) (fun e ρ => WD_substFvars hs hws e ρ)
    (fun _ _ => ⟨rfl, rfl⟩) e ρ v h

/-- **The claim at an opened body** is the claim under the value pushed: free variables are
read below the scope (`eval_congr_σ`), the opened variable at `x`.  Both directions: the
opening variable is no `∀`. -/
theorem IORel_open {d : Nat} {ty : Expr} {x : V} :
    ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V) (v : V), Expr.fvarsBelow d e →
      (IORel M φ (setF σ d x) ρ (e.instantiate1 (.fvar d ty) k) v ↔
        IORel M φ σ (instE k x ρ) e v) := by
  have hb : (Expr.fvar d ty).looseBVarsBounded 0 = true := by simp [Expr.looseBVarsBounded]
  have hag : ∀ l, l < d → setF σ d x l = σ l := fun l hl => setF_lt x hl
  have hev : ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V), Expr.fvarsBelow d e →
      eval M φ (setF σ d x) ρ (e.instantiate1 (.fvar d ty) k) = eval M φ σ (instE k x ρ) e := by
    intro e k ρ he
    rw [eval_instantiate1 hb, eval_fvar, setF_same]
    exact eval_congr_σ hag _ he
  have hwd : ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V), Expr.fvarsBelow d e →
      (WellDenoted M φ (setF σ d x) ρ (e.instantiate1 (.fvar d ty) k) ↔
        WellDenoted M φ σ (instE k x ρ) e) := by
    intro e k ρ he
    rw [WD_instantiate1 hb _ k ρ (by simp), eval_fvar, setF_same]
    exact WD_congr_σ hag _ he
  have hmem : ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V) (v : V), Expr.fvarsBelow d e →
      (IOMem M φ (setF σ d x) ρ (e.instantiate1 (.fvar d ty) k) v ↔
        IOMem M φ σ (instE k x ρ) e v) := by
    intro e k ρ v he
    simp only [IOMem, WellDenotedTy, hwd e k ρ he, hev e k ρ he]
  intro e
  induction e with
  | forallE A B _ ihB =>
    intro k ρ v he
    have hA : Expr.fvarsBelow d A := he.1
    have hB : Expr.fvarsBelow d B := he.2
    unfold IORel
    rw [hmem _ k ρ v he]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    show IOHered M φ (setF σ d x) ρ
        (.forallE (A.instantiate1 (.fvar d ty) k) (B.instantiate1 (.fvar d ty) (k + 1))) v ↔ _
    rw [IOHered_forallE, IOHered_forallE, WellDenotedTy, WellDenotedTy, hwd A k ρ hA]
    have hAev := hev A k ρ hA
    refine and_congr (by rw [hAev]) (and_congr ?_ (and_congr (by rw [hAev])
      (forall_congr' fun y => imp_congr (by rw [hAev]) ?_)))
    · exact ⟨fun ⟨F, hG, hF⟩ =>
        ⟨F, hG.ext hAev (fun _ _ => rfl), hF.trans (graph_ext hAev (fun _ _ => rfl))⟩,
        fun ⟨F, hG, hF⟩ =>
        ⟨F, hG.ext hAev.symm (fun _ _ => rfl), hF.trans (graph_ext hAev.symm (fun _ _ => rfl))⟩⟩
    rw [ihB (k + 1) (push y ρ) _ hB, push_instE]
  | _ =>
    intro k ρ v he
    unfold IORel
    rw [hmem _ k ρ v he]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨_, _, h'⟩ := h.forallE
      simp [Expr.instantiate1] at h'
      first | done | (split at h' <;> (try split at h') <;> exact nomatch h')
    · obtain ⟨_, _, h'⟩ := h.forallE; exact nomatch h'

end ConLeche.Model.Rules
