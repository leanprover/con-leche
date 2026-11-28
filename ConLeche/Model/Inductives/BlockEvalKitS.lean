module

public import ConLeche.Semantics.EvalKit
public import ConLeche.Kernel.Inductives.Positivity
public import ConLeche.Model.Env.LawsS
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Model.Inductives.PosOccS
import ConLeche.Verify.LooseBVar

public section

/-!
# Small evaluation laws of the block install (task NOTERM, L5 Block install, sub-lane T)

Generic laws the block install's lanes share:

* **the canonical opening** (`eval_instPisWith_phs`): a type whose first `n` binders are opened at
  the canonical variables `0 ..< n` (`instPisWith (nestPhs n)`, the first step of
  `nestCanonCrest`) reads, at a free-variable valuation `σ`, as its `n`-fold body under the
  values `σ 0, …, σ (n - 1)`; the opening is scoped below `n` (`wscoped_instPisWith_phs`);
* **a spine up to erasure** (`erasedEq_mkAppN`);
* **the same at the telescope level** (`evalTele_instPisWith`, `evalTele_erasedEq`,
  `evalTele_substFvars`): the value telescope of an opened, erased or substituted type;
* **telescopes with the same fits at every prefix agree** (`teleEq_of_prefixFits`): two value
  telescopes of terms whose `k`-prefixes have the same fits for every `k ≤ n` have equal
  domains along the fits (`TeleEq`) — what a binder-wise definitional equality claim gives
  (`fitsS_evalTele_iff_of_defeq`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level BVarIdx push instPisWith nestPhs)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Spines up to erasure -/

/-- **A spine is erasure-equal to a spine** of an erasure-equal head and pointwise erasure-equal
arguments. -/
theorem erasedEq_mkAppN : ∀ {as bs : List Expr} {f g : Expr}, Expr.ErasedEq f g →
    as.length = bs.length →
    (∀ (i : Nat) (a b : Expr), as[i]? = some a → bs[i]? = some b → Expr.ErasedEq a b) →
    Expr.ErasedEq (Expr.mkAppN f as) (Expr.mkAppN g bs)
  | [], [], _, _, h, _, _ => h
  | [], _ :: _, _, _, _, hl, _ => nomatch hl
  | _ :: _, [], _, _, _, hl, _ => nomatch hl
  | a :: as, b :: bs, f, g, h, hl, hab =>
    erasedEq_mkAppN (f := .app f a) (g := .app g b) ⟨h, hab 0 a b rfl rfl⟩ (by simpa using hl)
      fun i a' b' ha hb => hab (i + 1) a' b' ha hb

/-! ## The canonical opening -/

omit [SetTheory V] in
theorem nestPhs_length (n : Nat) : (nestPhs n).length = n := by simp [nestPhs]

omit [SetTheory V] in
theorem nestPhs_getElem? {n i : Nat} (hi : i < n) :
    (nestPhs n)[i]? = some (.fvar i (.sort .zero)) := by
  simp [nestPhs, hi]

/-- The canonical variables read at `σ` are `σ`'s first values. -/
theorem nestPhs_map_eval (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) (n : Nat) :
    (nestPhs n).map (eval M φ σ ρ) = (List.range n).map σ := by
  simp [nestPhs, List.map_map, Function.comp_def]

/-- **The canonical opening reads as the body at `σ`'s first values** (see the module
docstring). -/
theorem eval_instPisWith_phs {M : Name → List Nat → V} {φ : Name → Nat} {n : Nat}
    {ty A : Expr} (hs : (ty.stripPis n).isSome = true) (h : instPisWith (nestPhs n) ty = some A)
    (σ : Nat → V) (ρ : BVarIdx → V) :
    eval M φ σ ρ A = eval M φ σ (pushList ((List.range n).map σ) ρ) (piBody n ty) := by
  rw [ConLeche.instPisWith_eq_instPisAt] at h
  obtain ⟨⟨ds, rest⟩, hpa, rfl⟩ := Option.map_eq_some_iff.mp h
  have hargs : ∀ a ∈ nestPhs n, a.looseBVarsBounded 0 = true := by
    intro a ha
    simp only [nestPhs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl
  have hlen := nestPhs_length n
  obtain ⟨he, -⟩ := eval_instPisAt (M := M) (φ := φ) (σ := σ) (nestPhs n) ρ hargs
    (by rw [hlen]; exact hs) hpa
  rw [he, nestPhs_map_eval, hlen]

omit [SetTheory V] in
/-- **The canonical opening is scoped below `n`**, at a type without free variables. -/
theorem wscoped_instPisWith_phs {n : Nat} {ty A : Expr} (hfv : ty.hasFvar = false)
    (h : instPisWith (nestPhs n) ty = some A) : Expr.WScoped n A := by
  refine ConLeche.wscoped_instPisWith (fun a ha => ?_) (Expr.WScoped.of_not_hasFvar hfv) h
  simp only [nestPhs, List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  simp only [Expr.WScoped]; exact ⟨hi, trivial⟩


/-! ## Telescopes along the syntactic steps -/

section TeleSteps

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- **The body's telescope of an instantiated type** is the body's telescope at the instantiated
valuation. -/
theorem evalTele_piBody_instantiate1 {a : Expr} (ha : a.looseBVarsBounded 0 = true) :
    ∀ (len m : Nat) (B : Expr) (k : Nat) (ρ : BVarIdx → V) (xs : List V), xs.length = len →
      (B.stripPis (len + m)).isSome = true →
      evalTele M φ σ m (pushList xs ρ) (piBody len (B.instantiate1 a k)) =
        evalTele M φ σ m (pushList xs (instE k (eval M φ σ ρ a) ρ)) (piBody len B)
  | 0, m, B, k, ρ, xs, hxs, hs => by
    rw [List.length_eq_zero_iff.mp hxs]
    exact (evalTele_instantiate1 ha m B k ρ (by simpa using hs)).2.1
  | len + 1, m, .forallE A C, k, ρ, xs, hxs, hs => by
    obtain ⟨y, ys, rfl⟩ : ∃ y ys, xs = y :: ys := by
      cases xs with
      | nil => simp at hxs
      | cons y ys => exact ⟨y, ys, rfl⟩
    rw [show len + 1 + m = (len + m) + 1 by omega] at hs
    simp only [Expr.stripPis, Option.isSome_map] at hs
    show evalTele M φ σ m (pushList ys (push y ρ)) (piBody len (C.instantiate1 a (k + 1))) =
      evalTele M φ σ m (pushList ys (push y (instE k (eval M φ σ ρ a) ρ))) (piBody len C)
    rw [evalTele_piBody_instantiate1 ha len m C (k + 1) (push y ρ) ys (by simpa using hxs) hs,
      eval_closed ha (push y ρ) ρ, ← push_instE]
  | _ + 1, _, .bvar _, _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, _, h | _ + 1, _, .lam _ _, _, _, _, _, h
  | _ + 1, _, .letE _ _ _, _, _, _, _, h | _ + 1, _, .lit _, _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, _, h => by
    rw [Nat.add_right_comm] at h
    simp [Expr.stripPis] at h

/-- **The telescope of an opened type** is the body's telescope under the arguments' values. -/
theorem evalTele_instPisWith (m : Nat) :
    ∀ (as : List Expr) {ty A : Expr} (ρ : BVarIdx → V), (∀ a ∈ as, a.looseBVarsBounded 0 = true) →
      (ty.stripPis (as.length + m)).isSome = true → instPisWith as ty = some A →
      evalTele M φ σ m ρ A =
        evalTele M φ σ m (pushList (as.map (eval M φ σ ρ)) ρ) (piBody as.length ty)
  | [], ty, A, ρ, _, _, h => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h; subst h; rfl
  | a :: as, .forallE D B, A, ρ, has, hs, h => by
    have ha := has a List.mem_cons_self
    have h' : instPisWith as (B.instantiate1 a) = some A := h
    simp only [List.length_cons] at hs
    rw [show as.length + 1 + m = (as.length + m) + 1 by omega] at hs
    simp only [Expr.stripPis, Option.isSome_map] at hs
    have hs' := (evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha (as.length + m) B 0 ρ hs).1
    rw [evalTele_instPisWith m as ρ (fun x hx => has x (List.mem_cons_of_mem _ hx)) hs' h',
      evalTele_piBody_instantiate1 ha as.length m B 0 ρ _ (by simp) hs, instE_zero]
    rfl
  | _ :: _, .bvar _, _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, _, h
  | _ :: _, .sort _, _, _, _, _, h | _ :: _, .const _ _, _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, _, h | _ :: _, .lam _ _, _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, _, h | _ :: _, .lit _, _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, _, h => by simp [ConLeche.instPisWith] at h

/-- **Erasure-equal types have one telescope.** -/
theorem evalTele_erasedEq : ∀ (n : Nat) {e e' : Expr} (ρ : BVarIdx → V),
    Expr.ErasedEq e e' → evalTele M φ σ n ρ e = evalTele M φ σ n ρ e'
  | 0, _, _, _, _ => rfl
  | n + 1, .forallE A B, e', ρ, h => by
    cases e' with
    | forallE A' B' =>
      obtain ⟨hA, hB⟩ := h
      simp only [evalTele]
      rw [eval_erasedEq A A' ρ hA]
      congr 1; funext x
      exact evalTele_erasedEq n (push x ρ) hB
    | _ => simp [Expr.ErasedEq] at h
  | _ + 1, .bvar _, e', _, h | _ + 1, .fvar _ _, e', _, h | _ + 1, .sort _, e', _, h
  | _ + 1, .const _ _, e', _, h | _ + 1, .app _ _, e', _, h | _ + 1, .lam _ _, e', _, h
  | _ + 1, .letE _ _ _, e', _, h | _ + 1, .lit _, e', _, h
  | _ + 1, .proj _ _ _, e', _, h => by cases e' <;> simp_all [Expr.ErasedEq, evalTele]

/-- **A substituted type's telescope** is the type's at the substituted valuation. -/
theorem evalTele_substFvars {b D : Nat} {s : Nat → Expr}
    (hs : ∀ i, i < b → (s i).looseBVarsBounded 0 = true) :
    ∀ (n : Nat) {e : Expr} (ρ : BVarIdx → V), (e.stripPis n).isSome = true →
      evalTele M φ σ n ρ (Expr.substFvars b D s e) =
        evalTele M φ (substFvarsVal M φ b D s σ) n ρ e
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, ρ, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    show evalTele M φ σ (n + 1) ρ (.forallE (Expr.substFvars b D s A) (Expr.substFvars b D s B)) = _
    simp only [evalTele]
    rw [eval_substFvars hs A ρ]
    congr 1; funext x
    exact evalTele_substFvars hs n (push x ρ) h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h
  | _ + 1, .proj _ _ _, _, h => by simp [Expr.stripPis] at h

end TeleSteps

/-! ## Telescopes with the same prefix fits -/

/-- Agreement along fits is transitive. -/
theorem teleEq_trans : ∀ {n : Nat} {T T' T'' : TeleS V n}, TeleEq T T' → TeleEq T' T'' →
    TeleEq T T''
  | _, .nil, .nil, .nil, _, _ => trivial
  | _, .cons _ _, .cons _ _, .cons _ _, h, h' => by
    obtain ⟨rfl, h1⟩ := ConLeche.SetTheory.Tower.TeleEq_cons.mp h
    obtain ⟨rfl, h2⟩ := ConLeche.SetTheory.Tower.TeleEq_cons.mp h'
    exact ConLeche.SetTheory.Tower.TeleEq_cons.mpr ⟨rfl, fun a ha => teleEq_trans (h1 a ha) (h2 a ha)⟩

/-- **Two value telescopes whose prefixes have the same fits agree along the fits** (see the
module docstring). -/
theorem teleEq_of_prefixFits {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (n : Nat) {ρ : BVarIdx → V} {C C0 : Expr},
      (C.stripPis n).isSome = true → (C0.stripPis n).isSome = true →
      (∀ k, k ≤ n → ∀ zs : List V,
        (FitsS (evalTele M φ σ k ρ C) zs ↔ FitsS (evalTele M φ σ k ρ C0) zs)) →
      TeleEq (evalTele M φ σ n ρ C) (evalTele M φ σ n ρ C0)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, ρ, .forallE A B, .forallE A0 B0, hs, hs0, h => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hs hs0
    have hA : eval M φ σ ρ A = eval M φ σ ρ A0 := by
      refine SetTheory.ext fun z => ?_
      have h1 := h 1 (by omega) [z]
      simp only [evalTele, FitsS_cons] at h1
      simpa using h1
    refine ⟨hA, fun a ha => teleEq_of_prefixFits n hs hs0 fun k hk zs => ?_⟩
    have h1 := h (k + 1) (by omega) (a :: zs)
    have ha0 : a ∈ˢ eval M φ σ ρ A0 := hA ▸ ha
    simp only [evalTele, FitsS_cons] at h1
    exact ⟨fun hz => (h1.mp ⟨ha, hz⟩).2, fun hz => (h1.mpr ⟨ha0, hz⟩).2⟩
  | _ + 1, _, .forallE _ _, .bvar _, _, h, _ | _ + 1, _, .forallE _ _, .fvar _ _, _, h, _
  | _ + 1, _, .forallE _ _, .sort _, _, h, _ | _ + 1, _, .forallE _ _, .const _ _, _, h, _
  | _ + 1, _, .forallE _ _, .app _ _, _, h, _ | _ + 1, _, .forallE _ _, .lam _ _, _, h, _
  | _ + 1, _, .forallE _ _, .letE _ _ _, _, h, _ | _ + 1, _, .forallE _ _, .lit _, _, h, _
  | _ + 1, _, .forallE _ _, .proj _ _ _, _, h, _
  | _ + 1, _, .bvar _, _, h, _, _ | _ + 1, _, .fvar _ _, _, h, _, _
  | _ + 1, _, .sort _, _, h, _, _ | _ + 1, _, .const _ _, _, h, _, _
  | _ + 1, _, .app _ _, _, h, _, _ | _ + 1, _, .lam _ _, _, h, _, _
  | _ + 1, _, .letE _ _ _, _, h, _, _ | _ + 1, _, .lit _, _, h, _, _
  | _ + 1, _, .proj _ _ _, _, h, _, _ => by simp [ConLeche.Expr.stripPis] at h

/-! ## A bound variable the term does not read -/

omit [SetTheory V] in
theorem push_congr_loose {b : Expr} {ρ ρ' : BVarIdx → V} {P : Nat → Prop}
    (h : ∀ i, P i → ρ i = ρ' i) (hP : ∀ i, b.hasLooseBVar (i + 1) = true → P i) (x : V) :
    ∀ i, b.hasLooseBVar i = true → push x ρ i = push x ρ' i
  | 0, _ => rfl
  | i + 1, hi => h i (hP i hi)

section Loose

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- **A term reads its bound-variable valuation only where it has a loose variable.** -/
theorem eval_congr_loose : ∀ (e : Expr) {ρ ρ' : BVarIdx → V},
    (∀ i, e.hasLooseBVar i = true → ρ i = ρ' i) → eval M φ σ ρ e = eval M φ σ ρ' e := by
  intro e
  induction e with
  | bvar j => intro ρ ρ' h; exact h j (by simp [Expr.hasLooseBVar])
  | fvar | sort | const => intro _ _ _; rfl
  | lit l => intro _ _ _; cases l <;> rfl
  | app f a ihf iha =>
    intro ρ ρ' h
    simp only [eval_app]
    rw [ihf fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
      iha fun i hi => h i (by simp [Expr.hasLooseBVar, hi])]
  | lam ty b iht ihb =>
    intro ρ ρ' h
    simp only [eval_lam]
    rw [iht fun i hi => h i (by simp [Expr.hasLooseBVar, hi])]
    congr 1; funext x
    exact ihb (push_congr_loose h (fun i hi => by simp [Expr.hasLooseBVar, hi]) x)
  | forallE ty b iht ihb =>
    intro ρ ρ' h
    simp only [eval_forallE]
    rw [iht fun i hi => h i (by simp [Expr.hasLooseBVar, hi])]
    congr 1; funext x
    exact ihb (push_congr_loose h (fun i hi => by simp [Expr.hasLooseBVar, hi]) x)
  | letE ty v b _ ihv ihb =>
    intro ρ ρ' h
    simp only [eval_letE]
    rw [ihv fun i hi => h i (by simp [Expr.hasLooseBVar, hi])]
    exact ihb (push_congr_loose h (fun i hi => by simp [Expr.hasLooseBVar, hi]) _)
  | proj s i e ih =>
    intro ρ ρ' h
    simp only [eval_proj]
    rw [ih fun i hi => h i (by simp [Expr.hasLooseBVar, hi])]

/-- **The grading reads the bound-variable valuation only where the term has a loose
variable.** -/
theorem WD_congr_loose : ∀ (e : Expr) {ρ ρ' : BVarIdx → V},
    (∀ i, e.hasLooseBVar i = true → ρ i = ρ' i) →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M φ σ ρ' e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _ _; simp
  | lit l => intro _ _ _; cases l <;> simp
  | app f a ihf iha =>
    intro ρ ρ' h
    have hf : ∀ i, f.hasLooseBVar i = true → ρ i = ρ' i :=
      fun i hi => h i (by simp [Expr.hasLooseBVar, hi])
    have ha : ∀ i, a.hasLooseBVar i = true → ρ i = ρ' i :=
      fun i hi => h i (by simp [Expr.hasLooseBVar, hi])
    rw [WD_app, WD_app, ihf hf, iha ha, eval_congr_loose f hf, eval_congr_loose a ha]
  | lam ty b iht ihb =>
    intro ρ ρ' h
    have ht : ∀ i, ty.hasLooseBVar i = true → ρ i = ρ' i :=
      fun i hi => h i (by simp [Expr.hasLooseBVar, hi])
    have hb := push_congr_loose h (b := b) (fun i hi => by simp [Expr.hasLooseBVar, hi])
    rw [WD_lam, WD_lam, iht ht, eval_congr_loose ty ht]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb (hb x))))
  | forallE ty b iht ihb =>
    intro ρ ρ' h
    have ht : ∀ i, ty.hasLooseBVar i = true → ρ i = ρ' i :=
      fun i hi => h i (by simp [Expr.hasLooseBVar, hi])
    have hb := push_congr_loose h (b := b) (fun i hi => by simp [Expr.hasLooseBVar, hi])
    rw [WD_forallE, WD_forallE, iht ht, eval_congr_loose ty ht]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb (hb x))) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_loose b (hb x)]
  | letE ty v b _ ihv ihb =>
    intro ρ ρ' h
    have hv : ∀ i, v.hasLooseBVar i = true → ρ i = ρ' i :=
      fun i hi => h i (by simp [Expr.hasLooseBVar, hi])
    rw [WD_letE, WD_letE, ihv hv, eval_congr_loose v hv,
      ihb (push_congr_loose h (fun i hi => by simp [Expr.hasLooseBVar, hi]) _)]
  | proj s i e ih =>
    intro ρ ρ' h
    have he : ∀ i, e.hasLooseBVar i = true → ρ i = ρ' i :=
      fun i hi => h i (by simp [Expr.hasLooseBVar, hi])
    rw [WD_proj, WD_proj, ih he, eval_congr_loose e he]

end Loose

omit [SetTheory V] in
/-- A telescope's later domain does not read a binder its rest does not. -/
theorem piDom_hasLooseBVar : ∀ (m : Nat) {e : Expr} {k : Nat}, (e.stripPis (m + 1)).isSome = true →
    e.hasLooseBVar k = false → (piDom m e).hasLooseBVar (k + m) = false
  | 0, .forallE A B, k, _, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simpa [piDom, piBody] using h.1
  | m + 1, .forallE A B, k, hs, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.stripPis, Option.isSome_map] at hs
    have := piDom_hasLooseBVar m hs h.2
    rw [show k + (m + 1) = k + 1 + m by omega]
    simpa [piDom, piBody] using this
  | _, .bvar _, _, hs, _ | _, .fvar _ _, _, hs, _ | _, .sort _, _, hs, _
  | _, .const _ _, _, hs, _ | _, .app _ _, _, hs, _ | _, .lam _ _, _, hs, _
  | _, .letE _ _ _, _, hs, _ | _, .lit _, _, hs, _ | _, .proj _ _ _, _, hs, _ => by
    simp [Expr.stripPis] at hs

end ConLeche.Model
