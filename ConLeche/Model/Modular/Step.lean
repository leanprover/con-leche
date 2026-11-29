module

import ConLeche.Model.DeclsRun
public import ConLeche.Model.Modular.Proofs
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.PinRen

public section

/-!
# A module's own records, installed on its context's model

The step of the modular theorem (`ConLeche/Modular.lean`): a module's own records, accepted from
its context one after another by the pure fold's step (`PureRun`), carry a covered model of the
context to one of the module's own environment that keeps every context value and every proof the
point (`ProofLeavesS`, `pureRun_proofs`; along the cached fold's run, `declsRun_proofs`, which is
a pure one by `DeclsRun.pureRun`).  Each record is the fold's step (`declStepS`): it keeps the
prefix's values, and every new proof is the point.

**Task NOTERM (temporary)**: the step of an inductive block is the inductive tier's contract
(`hind : IndTierS V`, `Model/Fold.lean`), a hypothesis here until it is discharged.
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Cached ConLeche.Semantics ConLeche.Modular ConLeche.Model ConLeche.Sem

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet} {maxNatSize : Nat}

/-- A name stored, or pushed, is stored after a push. -/
theorem find?_pushDelta_isSome {E : Env} {L : List ConstantInfo} {Q : List ProjTable} {n : Name}
    (h : (E.find? n).isSome = true ∨ n ∈ L.map (·.name)) :
    ((E.pushDelta L Q).find? n).isSome = true := by
  unfold Env.find? Env.pushDelta at *
  simp only [List.find?_isSome, List.mem_append, List.mem_reverse, beq_iff_eq] at h ⊢
  rcases h with ⟨c, hc, he⟩ | h
  · exact ⟨c, .inr hc, he⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨c, .inl hc, rfl⟩

/-- **A module's own records, installed on its context's model** (see the module docstring): a
covered model of the context, with the `Nat` facts and every proof the point, carries along a run
of the pure fold to one at its end that keeps every context value. -/
theorem pureRun_proofs (hind : IndTierS V) :
    ∀ {ds : List Declaration} {E E' : Env}, PureRun pins ds E E' →
    ∀ m : EnvModelS V E, LfpCover m [] → NatFacts E → ProofLeavesS E m.M →
    ∃ m' : EnvModelS V E', AgreeOn E m.M m'.M ∧ LfpCover m' [] ∧ NatFacts E' ∧
      ProofLeavesS E' m'.M := by
  intro ds E E' hrun
  induction hrun with
  | nil E =>
    intro m hcov hN hPL
    exact ⟨m, fun _ _ => rfl, hcov, hN, hPL⟩
  | @cons pd ds E E₁ E' hstep rest ih =>
    intro m hcov hN hPL
    obtain ⟨⟨m₁, hag₁, hcov₁, hnew₁⟩, hN₁⟩ := declStepS hind m hcov hN
      (checkDeclRun_ofEnvFactsK hstep) (checkDecl_fresh hstep).2 (checkDecl_new hstep)
    have he₁ := checkDecl_pushes hstep
    obtain ⟨hnd, hfr⟩ := checkDecl_fresh hstep
    have hch : PushChain E (mkFEnv E₁) := by
      rw [he₁]; exact pushChain_step (PushChain.refl E) hnd hfr
    have hext : ∀ n ci, E.find? n = some ci → E₁.find? n = some ci := fun n ci hf => by
      have h := pushChain_find_old hch (show (E.find? n).isSome = true by rw [hf]; rfl)
      rw [hf] at h; exact h
    have hPL₁ := hPL.step m.wf hext hag₁ hnew₁
    obtain ⟨m', hag', hcov', hN', hPL'⟩ := ih m₁ hcov₁ hN₁ hPL₁
    refine ⟨m', fun n hn => (hag₁ n hn).trans (hag' n ?_), hcov', hN', hPL'⟩
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hext n ci hci]; rfl

/-- **The same, along an accepting run of the cached fold** from a canonical index: the run is a
run of the pure fold (`DeclsRun.pureRun`). -/
theorem declsRun_proofs (hind : IndTierS V) {ds : List Declaration} {p q : Nat × FEnv}
    (hrun : DeclsRun .verified pins maxNatSize none ds p q) {E : Env} (hp : p.2 = mkFEnv E)
    (m : EnvModelS V E) (hcov : LfpCover m []) (hN : NatFacts E) (hPL : ProofLeavesS E m.M) :
    ∃ m' : EnvModelS V q.2.env, AgreeOn E m.M m'.M ∧ LfpCover m' [] ∧ NatFacts q.2.env ∧
      ProofLeavesS q.2.env m'.M := by
  have hE : p.2.env = E := by rw [hp]; rfl
  obtain ⟨hpure, -⟩ := DeclsRun.pureRun hrun (by rw [hE]; exact hp) (by rw [hE]; exact m.wf)
  rw [hE] at hpure
  exact pureRun_proofs hind hpure m hcov hN hPL

end ConLeche.Model.Modular
