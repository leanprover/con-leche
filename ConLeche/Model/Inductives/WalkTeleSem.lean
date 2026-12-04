module

import ConLeche.Model.Inductives.PosDerivAcc
public import ConLeche.Model.Inductives.BlockCtors
public import ConLeche.Verify.Inductives.WalkTele
import ConLeche.Verify.Abstract

public section

/-!
# A walked telescope, in a model (task #646)

`WalkDom`/`WalkTele` (`Verify/Inductives/WalkTele.lean`) read at frames where the input is a
placed, graded type (`FrameDom`): every walked domain is framed and reads as its input
(`WalkDom.out`: a reduct by the reduction soundness, a Π's walked body under the domain's
frames), so the `i`-th output reads as the `i`-th opened domain at the frames under the first
`i` fields (`WalkTele.out`, the form `outTele_flat` gives of the positivity derivation).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name WalkDom WalkTele)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {env : Env}

/-- **A walked domain reads as its input** at frames where the input is a placed, graded type. -/
theorem WalkDom.out (hred : RedSound M φ env) :
    ∀ {d : Nat} {e nf : Expr}, WalkDom env d e nf → Frame d e →
      ∀ {P : (Nat → V) → Prop}, FrameDom M φ P e →
        Frame d nf ∧ ∀ σ, P σ → evalF M φ nf σ = evalF M φ e σ := by
  intro d e nf h
  induction h with
  | red hr =>
    intro hfr P hP
    obtain ⟨hfw, -, -, heq⟩ := red_stepS hred hr hfr hP
    exact ⟨hfw, fun σ hσ => (heq σ hσ).symm⟩
  | @pi d e a b nb hr hb ihb =>
    intro hfr P hP
    obtain ⟨hfw, -, hPw, heq⟩ := red_stepS hred hr hfr hP
    obtain ⟨hPb, -⟩ := FrameDom.open hfw hPw
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := Rules.Frame.binder (Or.inr rfl) hfw
    obtain ⟨⟨hnbW, hnbB, hnbL⟩, hnbr⟩ := ihb (Rules.Frame.open hfa hwb hbb hLb) hPb
    have hpi : evalF M φ (.forallE a b) =
        piF d (evalF M φ a) (evalF M φ (b.instantiate1 (.fvar d a))) :=
      evalF_forallE hwb.fvarsBelow
    refine ⟨⟨?_, ?_, ?_⟩, fun σ hσ => ?_⟩
    · simp only [Expr.WScoped]
      exact ⟨hfa.1, ConLeche.WScoped.abstract1 0 hnbW⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hfa.2.1, ConLeche.looseBVarsBounded_abstract1 nb 0 hnbB⟩
    · intro l hl
      simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hfa.2.2 l hl
      · exact hnbL l (Expr.fvarLeaves_abstract1_lt nb 0 hnbW l hl).1
    · rw [heq σ hσ, hpi]
      simp only [evalF, piF, eval_forallE]
      refine piV_congr fun x hx => ?_
      rw [eval_abstract1' hnbB hnbW]
      exact hnbr _ ⟨σ, x, rfl, hσ, hx⟩

/-- **A walked telescope, field by field**: its rest is framed past the fields, and the `i`-th
output is framed at its level and reads as the `i`-th opened domain at the frames under the
first `i` fields. -/
theorem WalkTele.out (hred : RedSound M φ env) :
    ∀ {d n : Nat} {e : Expr} {nds : List Expr} {res : Expr}, WalkTele env d n e nds res →
      Frame d e → ∀ {P : (Nat → V) → Prop}, FrameDom M φ P e →
        Frame (d + n) res ∧ ∀ i nd, nds[i]? = some nd → Frame (d + i) nd ∧
          ∀ σ, chainS M φ e d P i σ → evalF M φ nd σ = evalF M φ (openDomE e d i) σ := by
  intro d n e nds res h
  induction h with
  | nil => intro hfr P _; exact ⟨hfr, fun i nd h => nomatch h⟩
  | @cons d n a b nd res nds ha hb ihb =>
    intro hfr P hP
    obtain ⟨hPb, hPa⟩ := FrameDom.open hfr hP
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := Rules.Frame.binder (Or.inr rfl) hfr
    obtain ⟨hfres, hall⟩ := ihb (Rules.Frame.open hfa hwb hbb hLb) hPb
    obtain ⟨hfnd, heq⟩ := WalkDom.out hred ha hfa hPa
    refine ⟨by rw [show d + (n + 1) = d + 1 + n by omega]; exact hfres, fun i nd' hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      exact ⟨hfnd, fun σ hσ => heq σ hσ⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := hall i nd' (by simpa using hi)
      exact ⟨by rw [show d + (i + 1) = d + 1 + i by omega]; exact h1, fun σ hσ => h2 σ hσ⟩

end ConLeche.Model
