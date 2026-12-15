module

public import ConLeche.Verify.Inductives.NestCallSyn

public section

/-!
# The walked field moved to the rule's frame, syntactically (task NOTERM, L5 Gen bulk, phase 4)

Syntax the generated `ih` pieces' reading needs (`GenWalkDomRun.lean`):

* `substFvars_closeTelescope` — moving every variable below `b` and the levels from `b` on to
  `D` passes a closed telescope whose binders sit at or above `b` (the substituted terms below
  `D`, so no capture);
* `piArity` — the number of leading `∀`s, kept by erasure, abstraction and the towers
  (`piArity_closeTelescope`, `piArity_mkPisOf`);
* `openPis_mkPisOf_swap` — opening a `∀`-tower at variables opens its binders independently of
  its body: the variables are the same for every body, and the opened body is one structural
  instantiation of it.
-/

namespace ConLeche

namespace Expr

/-- Abstracting a level a term does not reach is the identity. -/
theorem abstract1_of_fvarsBelow {d l : Nat} (hl : d ≤ l) :
    ∀ (e : Expr) (k : Nat), e.fvarsBelow d → e.abstract1 l k = e := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro _ _; rfl
  | fvar i ty =>
    intro k h
    simp only [fvarsBelow] at h
    simp only [abstract1, ite_eq_right_iff]
    intro h'; omega
  | app f a ihf iha => intro k h; simp only [abstract1, ihf k h.1, iha k h.2]
  | lam t b iht ihb => intro k h; simp only [abstract1, iht k h.1, ihb (k + 1) h.2]
  | forallE t b iht ihb => intro k h; simp only [abstract1, iht k h.1, ihb (k + 1) h.2]
  | letE t v b iht ihv ihb =>
    intro k h; simp only [abstract1, iht k h.1, ihv k h.2.1, ihb (k + 1) h.2.2]
  | proj s i e ih => intro k h; simp only [abstract1, ih k h]

variable {b D : Nat} {s : Nat → Expr}

/-- **The substitution passes an abstraction at a level it moves.** -/
theorem substFvars_abstract1 (hs : ∀ v, v < b → (s v).fvarsBelow D) {l : Nat} (hl : b ≤ l) :
    ∀ (e : Expr) (k : Nat),
      substFvars b D s (e.abstract1 l k) = (substFvars b D s e).abstract1 (l - b + D) k := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro _; rfl
  | fvar i ty =>
    intro k
    by_cases hil : i = l
    · subst hil
      simp [abstract1, substFvars, show ¬ i < b by omega]
    · by_cases hib : i < b
      · simp only [abstract1, hil, ite_false, substFvars, hib, ite_true]
        exact (abstract1_of_fvarsBelow (by omega) (s i) k (hs i hib)).symm
      · simp only [abstract1, hil, ite_false, substFvars, hib, ite_false]
        rw [ite_eq_right (by omega)]
  | app f a ihf iha => intro k; simp only [abstract1, substFvars, ihf, iha]
  | lam t bd iht ihb => intro k; simp only [abstract1, substFvars, iht, ihb]
  | forallE t bd iht ihb => intro k; simp only [abstract1, substFvars, iht, ihb]
  | letE t v bd iht ihv ihb => intro k; simp only [abstract1, substFvars, iht, ihv, ihb]
  | proj sn i e ih => intro k; simp only [abstract1, substFvars, ih]

/-- **The substitution passes a closed telescope** whose binders sit at or above `b`. -/
theorem substFvars_closeTelescope (hs : ∀ v, v < b → (s v).fvarsBelow D) :
    ∀ (bs : List Expr) (i : Nat) (w : Expr), b ≤ i →
      substFvars b D s (closeTelescope bs i w) =
        closeTelescope (bs.map (substFvars b D s)) (i - b + D) (substFvars b D s w)
  | [], _, _, _ => rfl
  | a :: bs, i, w, hi => by
    simp only [closeTelescope, substFvars, List.map_cons]
    rw [substFvars_abstract1 hs hi, substFvars_closeTelescope hs bs (i + 1) w (by omega),
      show i + 1 - b + D = i - b + D + 1 by omega]

/-- The substitution keeps a bound on the loose bound variables (the substituted terms
closed). -/
theorem looseBVarsBounded_substFvars (hs : ∀ v, v < b → (s v).looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.looseBVarsBounded k = true →
      (substFvars b D s e).looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro _ h; exact h
  | fvar i ty =>
    intro k _
    by_cases hib : i < b
    · simp only [substFvars, hib, ite_true]
      exact looseBVarsBounded_mono (Nat.zero_le k) (hs i hib)
    · simp [substFvars, hib, looseBVarsBounded]
  | app f a ihf iha =>
    intro k h; simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substFvars, looseBVarsBounded, ihf k h.1, iha k h.2, Bool.and_self]
  | lam t bd iht ihb =>
    intro k h; simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substFvars, looseBVarsBounded, iht k h.1, ihb (k + 1) h.2, Bool.and_self]
  | forallE t bd iht ihb =>
    intro k h; simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substFvars, looseBVarsBounded, iht k h.1, ihb (k + 1) h.2, Bool.and_self]
  | letE t v bd iht ihv ihb =>
    intro k h; simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substFvars, looseBVarsBounded, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2,
      Bool.and_self]
  | proj sn i e ih => intro k h; simp only [looseBVarsBounded] at h; exact ih k h

/-! ## The number of leading `∀`s -/

/-- The number of leading `∀` binders. -/
@[expose] def piArity : Expr → Nat
  | .forallE _ b => piArity b + 1
  | _ => 0

theorem piArity_abstract1 {d : Nat} : ∀ (e : Expr) (k : Nat), (e.abstract1 d k).piArity = e.piArity
  | .forallE _ b, k => by simp only [abstract1, piArity, piArity_abstract1 b (k + 1)]
  | .bvar _, _ => rfl
  | .fvar i _, _ => by simp only [abstract1]; split <;> rfl
  | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _ | .letE _ _ _, _ | .lit _, _
  | .proj _ _ _, _ => rfl

theorem piArity_closeTelescope :
    ∀ (bs : List Expr) (i : Nat) (w : Expr), (closeTelescope bs i w).piArity = bs.length + w.piArity
  | [], _, _ => by simp [closeTelescope]
  | a :: bs, i, w => by
    simp only [closeTelescope, piArity, piArity_abstract1, piArity_closeTelescope bs (i + 1) w,
      List.length_cons]
    omega

theorem piArity_mkPisOf : ∀ (tele : List Expr) (X : Expr),
    (mkPisOf tele X).piArity = tele.length + X.piArity
  | [], _ => by simp [mkPisOf]
  | a :: tele, X => by
    simp only [mkPisOf, piArity, piArity_mkPisOf tele X, List.length_cons]; omega

theorem piArity_erasedEq : ∀ {e e' : Expr}, ErasedEq e e' → e.piArity = e'.piArity
  | .forallE _ b, .forallE _ b', h => by
    simp only [ErasedEq] at h
    simp only [piArity, piArity_erasedEq h.2]
  | .forallE _ _, .bvar _, h | .forallE _ _, .fvar _ _, h | .forallE _ _, .sort _, h
  | .forallE _ _, .const _ _, h | .forallE _ _, .app _ _, h | .forallE _ _, .lam _ _, h
  | .forallE _ _, .letE _ _ _, h | .forallE _ _, .lit _, h | .forallE _ _, .proj _ _ _, h => by
    simp [ErasedEq] at h
  | .bvar _, e', h | .fvar _ _, e', h | .sort _, e', h | .const _ _, e', h | .app _ _, e', h
  | .lam _ _, e', h | .letE _ _ _, e', h | .lit _, e', h | .proj _ _ _, e', h => by
    cases e' <;> simp_all [ErasedEq, piArity]

/-- A spine headed by a non-`∀` has no leading `∀`. -/
theorem piArity_mkAppN : ∀ (as : List Expr) (f : Expr), f.piArity = 0 →
    (mkAppN f as).piArity = 0
  | [], _, h => h
  | a :: as, f, _ => piArity_mkAppN as (.app f a) rfl

/-! ## Opening a `∀`-tower -/

theorem instantiate1_mkPisOf (v : Expr) : ∀ (tele : List Expr) (k : Nat),
    ∃ tele' : List Expr, tele'.length = tele.length ∧
      ∀ X, (mkPisOf tele X).instantiate1 v k = mkPisOf tele' (X.instantiate1 v (k + tele.length))
  | [], k => ⟨[], rfl, fun X => by simp [mkPisOf]⟩
  | a :: tele, k => by
    obtain ⟨tl, hl, h⟩ := instantiate1_mkPisOf v tele (k + 1)
    refine ⟨a.instantiate1 v k :: tl, by simp [hl], fun X => ?_⟩
    simp only [mkPisOf, instantiate1, h X, List.length_cons,
      show k + 1 + tele.length = k + (tele.length + 1) by omega]

/-- **Opening a `∀`-tower opens its binders independently of its body** (see the module
docstring): the opened variables are the same for every body, and the opened body is one
structural instantiation `G` of it (`G` commutes with applications and fixes constants). -/
theorem openPis_mkPisOf_swap :
    ∀ (n : Nat) (tele : List Expr), tele.length = n →
      ∀ (d : Nat) (X X' : Expr) (xs : List Expr) (r : Expr),
      openPisAtFvars n (mkPisOf tele X) d = some (xs, r) →
      ∃ G : Expr → Expr, (∀ f a, G (.app f a) = .app (G f) (G a)) ∧
        (∀ n us, G (.const n us) = .const n us) ∧
        (∀ x, x.looseBVarsBounded 0 = true → G x = x) ∧ r = G X ∧
        openPisAtFvars n (mkPisOf tele X') d = some (xs, G X')
  | 0, [], _, d, X, X', xs, r, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      by simp [mkPisOf, openPisAtFvars]⟩
  | n + 1, a :: tele, hl, d, X, X', xs, r, h => by
    have hl' : tele.length = n := by simpa using hl
    obtain ⟨tl, htl, hinst⟩ := instantiate1_mkPisOf (.fvar d a) tele 0
    simp only [mkPisOf, openPisAtFvars, hinst, Nat.zero_add] at h ⊢
    cases hrec : openPisAtFvars n (mkPisOf tl (X.instantiate1 (.fvar d a) tele.length)) (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some q =>
      obtain ⟨fvs, e⟩ := q
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ⟨G, hGa, hGc, closed, hr, h'⟩ := openPis_mkPisOf_swap n tl (by omega) (d + 1) _
        (X'.instantiate1 (.fvar d a) tele.length) fvs e hrec
      refine ⟨fun e => G (e.instantiate1 (.fvar d a) tele.length), fun f a' => ?_,
        fun n us => ?_, fun x hx => ?_, hr, by rw [h']⟩
      · show G (.app _ _) = _; rw [hGa]
      · show G (.const n us) = _; rw [hGc]
      · dsimp only
        rw [instantiate1_eq_self (looseBVarsBounded_mono (Nat.zero_le _) hx), closed x hx]

end Expr

end ConLeche
