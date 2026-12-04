module

public import ConLeche.Model.Rules.Inputs
import ConLeche.Model.Rules.Sound

public section

/-!
# An inferred application spine's arguments fit its head's telescope (task #646)

The typing lemma's inversion: where an application spine `h a₁ … aₙ` infers at the full grade
and its head's type is determined (a variable's annotation, a constant's stored type) with at
least `n` leading `∀`s, the arguments' values fit the head type's telescope
(`Infer.spine_fits`).  Syntactically, no reduction fires on a `∀` (`Red.forallE_eq`), so each
application step's domain is the head type's own; semantically, each argument's inferred type is
definitionally equal to that domain, and both are types, hence not the point (`DefEqSem`).
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ρ₀)
open ConLeche.Rules
open ConLeche.SetTheory.Tower (FitsS)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {φ : Name → Nat}

/-- A `∀` or a sort. -/
private def IsFS : Expr → Prop
  | .forallE .. => True
  | .sort _ => True
  | _ => False

/-- A `∀` or a sort infers to a sort only. -/
private theorem infer_isFS {g : Grade} {d : Nat} {e t : Expr} (h : Infer env g d e t)
    (he : IsFS e) : ∃ u, t = .sort u := by
  cases e <;> simp only [IsFS] at he <;> cases h <;> exact ⟨_, rfl⟩

/-- No reduction fires on a `∀` or a sort (the recursion's statement). -/
private theorem red_eq_of_isFS : ∀ {d : Nat} {e X : Expr}, Red env d e X → IsFS e → X = e
  | _, _, _, .refl, _ => rfl
  | _, _, _, .trans h₁ h₂, hf => by
    have e1 := red_eq_of_isFS h₁ hf
    subst e1
    exact red_eq_of_isFS h₂ hf
  | _, e, _, .delta hu, hf => by
    cases e <;> simp_all [IsFS, unfoldDefinition, Expr.getAppFn]
  | _, _, _, .appFn _, hf => nomatch hf
  | _, _, _, .projArg _, hf => nomatch hf
  | _, _, _, .beta, hf => nomatch hf
  | _, _, _, .zeta, hf => nomatch hf
  | _, _, _, .natLit _, hf => nomatch hf
  | _, _, _, .strLit _, hf => nomatch hf
  | _, _, _, .natSucc .., hf => nomatch hf
  | _, _, _, .natOp .., hf => nomatch hf
  | _, _, _, .proj .., hf => nomatch hf
  | _, e, _, .iota hhead .., hf => by
    cases e <;> simp_all [IsFS, Expr.getAppFn]
  | _, _, _, .rescueK _ _ _ _ htm hred hhead .., hf => by
    have htmS := infer_isFS htm hf
    have := red_eq_of_isFS hred (by obtain ⟨u, hu⟩ := htmS; rw [hu]; trivial)
    obtain ⟨u, hu⟩ := htmS
    rw [this, hu] at hhead; simp [Expr.getAppFn] at hhead
  | _, _, _, .rescueEta _ _ _ _ htm hred hhead .., hf => by
    have htmS := infer_isFS htm hf
    have := red_eq_of_isFS hred (by obtain ⟨u, hu⟩ := htmS; rw [hu]; trivial)
    obtain ⟨u, hu⟩ := htmS
    rw [this, hu] at hhead; simp [Expr.getAppFn] at hhead
  | _, _, _, .rescueAnd _ _ _ htm hred hhead .., hf => by
    have htmS := infer_isFS htm hf
    have := red_eq_of_isFS hred (by obtain ⟨u, hu⟩ := htmS; rw [hu]; trivial)
    obtain ⟨u, hu⟩ := htmS
    rw [this, hu] at hhead; simp [Expr.getAppFn] at hhead

/-- **No reduction fires on a `∀`.** -/
theorem Red.forallE_eq {d : Nat} {A B X : Expr} (h : Red env d (.forallE A B) X) :
    X = .forallE A B :=
  red_eq_of_isFS h trivial

/-- **No reduction fires on a sort.** -/
theorem Red.sort_eq {d : Nat} {u : Level} {X : Expr} (h : Red env d (.sort u) X) :
    X = .sort u :=
  red_eq_of_isFS h trivial

/-- **One application's type**: where the head's type is determined, a `∀`, the application's
type is its body at the argument. -/
theorem Infer.app_type {g : Grade} {d : Nat} {f a R A B : Expr} (h : Infer env g d (.app f a) R)
    (hf : ∀ tf, Infer env g d f tf → tf = .forallE A B) : R = B.instantiate1 a := by
  cases h with
  | app htf hw _ _ =>
    obtain rfl := hf _ htf
    have hw' := Red.forallE_eq hw
    simp only [Expr.forallE.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    rfl

/-- **A sort applies to nothing**: an application whose head's type is determined, a sort, does
not infer. -/
theorem Infer.app_sort {g : Grade} {d : Nat} {f a R : Expr} {u : Level}
    (h : Infer env g d (.app f a) R) (hf : ∀ tf, Infer env g d f tf → tf = .sort u) : False := by
  cases h with
  | app htf hw _ _ =>
    obtain rfl := hf _ htf
    exact nomatch Red.sort_eq hw

/-- A variable infers to its annotation only. -/
theorem Infer.fvar_eq {g : Grade} {d i : Nat} {ty t : Expr} (h : Infer env g d (.fvar i ty) t) :
    t = ty := by
  cases h; rfl

/-- A constant infers to its stored type at its levels only. -/
theorem Infer.const_eq {g : Grade} {d : Nat} {n : Name} {us : List Level} {ci : ConstantInfo}
    {t : Expr} (h : Infer env g d (.const n us) t) (hn : env.find? n = some ci) :
    t = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us := by
  cases h with
  | const hn' _ => rw [hn] at hn'; cases hn'; rfl

/-- An application's head infers wherever the application does. -/
theorem Infer.app_fn {g : Grade} {d : Nat} {f a R : Expr} (h : Infer env g d (.app f a) R) :
    ∃ tf, Infer env g d f tf := by
  cases h with
  | app htf _ _ _ => exact ⟨_, htf⟩

/-- A spine's head infers wherever the spine does. -/
theorem Infer.mkAppN_fn {g : Grade} {d : Nat} : ∀ (as : List Expr) {f R : Expr},
    Infer env g d (Expr.mkAppN f as) R → ∃ tf, Infer env g d f tf
  | [], _, _, h => ⟨_, h⟩
  | _ :: as, _, _, h => by
    obtain ⟨_, h'⟩ := Infer.mkAppN_fn as h
    exact Infer.app_fn h'

/-- A spine's head has its frame and no leaf the spine lacks. -/
theorem Frame.mkAppN_fn {d : Nat} : ∀ (as : List Expr) {f : Expr},
    Frame d (Expr.mkAppN f as) → Frame d f ∧ LeavesSub f (Expr.mkAppN f as)
  | [], _, h => ⟨h, fun _ hl => hl⟩
  | _ :: as, _, h => by
    obtain ⟨h', hs⟩ := Frame.mkAppN_fn as h
    exact ⟨(Frame.app h').1, LeavesSub.trans LeavesSub.app_fn hs⟩

/-- **One application, inverted**: where the head's type is determined, a `∀`, the
application's type is its body at the argument, and the argument's value lies in its
domain (at every valuation placing the application's leaves). -/
theorem Infer.app_arg_mem (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {f a R A B : Expr} (h : Infer env .full d (.app f a) R) (hfr : Frame d (.app f a))
    (hf : ∀ tf, Infer env .full d f tf → tf = .forallE A B) :
    R = B.instantiate1 a ∧ ∀ σ : Nat → V, FvarsOk m.M φ σ (.app f a) →
      eval m.M φ σ ρ₀ a ∈ˢ eval m.M φ σ ρ₀ A := by
  cases h with
  | app htf hw hta hd =>
    obtain rfl := hf _ htf
    have hw' := Red.forallE_eq hw
    simp only [Expr.forallE.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    refine ⟨rfl, fun σ hσ => ?_⟩
    obtain ⟨hff, hfa⟩ := Frame.app hfr
    obtain ⟨htff, htfsub, hrowF⟩ := (infer_sound m hin htf : InferSemFull m.M φ d f _) hff
    obtain ⟨hfty, -, -, -, hsty, -⟩ := Frame.binder (Or.inr rfl) htff
    have hta' := hta rfl
    obtain ⟨htaf, htasub, hrowA⟩ := (infer_sound m hin hta' : InferSemFull m.M φ d a _) hfa
    obtain ⟨-, hgtf, -⟩ := hrowF σ (hσ.of_subset LeavesSub.app_fn)
    obtain ⟨hgty, hTty, -, -⟩ := (WD_forallE m.M φ σ ρ₀ _ _) ▸ hgtf.1
    obtain ⟨-, hgta, hma⟩ := hrowA σ (hσ.of_subset LeavesSub.app_arg)
    have hdom := (defeq_sound m hin (hd rfl)) htaf hfty σ
      (hσ.of_subset (LeavesSub.trans htasub LeavesSub.app_arg))
      (hσ.of_subset (LeavesSub.trans hsty (LeavesSub.trans htfsub LeavesSub.app_fn)))
      hgta.1 hgty hgta.2.ne_pt hTty.ne_pt
    rw [← hdom]; exact hma

/-- **An inferred spine's arguments fit its head's telescope**: where the head's type `T` is
determined and has a `∀` per argument, at every valuation placing the spine's leaves. -/
theorem Infer.spine_fits (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat} :
    ∀ (as : List Expr) {h T R : Expr}, Infer env .full d (Expr.mkAppN h as) R →
      Frame d (Expr.mkAppN h as) → (∀ tf, Infer env .full d h tf → tf = T) →
      (T.stripPis as.length).isSome = true →
      ∀ σ : Nat → V, FvarsOk m.M φ σ (Expr.mkAppN h as) →
        FitsS (evalTele m.M φ σ as.length ρ₀ T) (as.map (eval m.M φ σ ρ₀))
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | a :: as, h, T, R, hI, hfr, hT, hst, σ, hσ => by
    obtain ⟨A, B, rfl⟩ : ∃ A B, T = .forallE A B := by
      cases T <;> simp [Expr.stripPis] at hst; exact ⟨_, _, rfl⟩
    have hst' : (B.stripPis as.length).isSome = true := by
      simpa [Expr.stripPis] using hst
    obtain ⟨tf, hIa⟩ := Infer.mkAppN_fn as hI
    obtain ⟨hfa, hsa⟩ := Frame.mkAppN_fn as hfr
    have ha := Infer.app_arg_mem m hin hIa hfa hT
    have hac : a.looseBVarsBounded 0 = true := (Frame.app hfa).2.2.1
    have hT' : ∀ tf, Infer env .full d (.app h a) tf → tf = B.instantiate1 a :=
      fun tf h' => (Infer.app_arg_mem m hin h' hfa hT).1
    obtain ⟨hst'', htele, -⟩ := evalTele_instantiate1 (M := m.M) (φ := φ) (σ := σ) hac
      as.length B 0 ρ₀ hst'
    have ih := Infer.spine_fits m hin as hI hfr hT' hst'' σ hσ
    rw [htele, instE_zero] at ih
    simp only [List.length_cons, List.map_cons, evalTele, FitsS_cons]
    exact ⟨ha.2 σ (hσ.of_subset hsa), ih⟩

/-- **A type's opened `∀`-body is a type**: where a `∀`-telescope infers to a type reducing to
a sort, its body opened at fresh variables does too, at the deeper depth. -/
theorem Infer.openPis : ∀ (n : Nat) {e body S : Expr} {i : Nat} {fvs : List Expr} {u : Level},
    Infer env .full i e S → Red env i S (.sort u) →
    ConLeche.openPisAtFvars n e i = some (fvs, body) →
    ∃ S' v, Infer env .full (i + n) body S' ∧ Red env (i + n) S' (.sort v)
  | 0, _, _, _, _, _, _, hI, hR, ho => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨-, rfl⟩ := ho
    exact ⟨_, _, hI, hR⟩
  | n + 1, e, _, _, i, _, _, hI, _, ho => by
    cases e with
    | forallE dom b =>
      simp only [ConLeche.openPisAtFvars] at ho
      split at ho
      · rename_i fvs' e' hrec
        simp only [Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨-, rfl⟩ := ho
        cases hI with
        | forallE _ _ hbs hv =>
          obtain ⟨S', v, h1, h2⟩ := Infer.openPis n hbs hv hrec
          rw [show i + 1 + n = i + (n + 1) by omega] at h1 h2
          exact ⟨S', v, h1, h2⟩
      · exact nomatch ho
    | _ => simp [ConLeche.openPisAtFvars] at ho

end ConLeche.Model.Rules
