module

public import ConLeche.IsModelWithAxioms
public import ConLeche.Kernel.AxiomRule
public import ConLeche.Verify.Closure
import ConLeche.Verify.Driver.RouteWorker

public section

/-!
# What the axioms' check shows

`axiomBehind_sound`: where the axioms' check passes (`axiomBehind`), no declaration of a name a
certified constant's check reads (`certNames`) depends on a non-standard axiom, as `AxiomOf` says it.
-/

namespace ConLeche.Verify

open ConLeche

/-- What a declaration mentions is as the notion of dependence reads it. -/
theorem reads_eq_mentions (d : Declaration) : d.reads = d.mentions := by
  have h : Expr.needs = Expr.readNames := funext Driver.needs_eq_readNames
  have hc : ConstantInfo.reads = ConstantInfo.mentions := by
    funext c
    unfold ConstantInfo.reads ConstantInfo.mentions
    cases c <;> simp only [h, ConstantInfo.type]
  cases d <;> simp only [Declaration.reads, Declaration.mentions, h, hc]

/-- **The axioms' check of the specification, as reachability**: no name reachable from those the
checker reads for itself, through what the declarations mention, is declared by a non-standard
axiom. -/
theorem axiomBehind_eq_none {pins : List NatOpPinSet} {ds : List Declaration} :
    axiomBehind pins ds = none ↔ ∀ n, Reachable (declReadsOf ds) (certNames pins) n →
      ∀ d, declOf ds n = some d → nonStdAxiom d = false := by
  have hK : ∀ n, declReadsOf ds n ≠ [] → n ∈ ds.flatMap Declaration.names := by
    intro n h
    unfold declReadsOf declOf at h
    split at h
    · next d hd =>
      exact List.mem_flatMap.mpr ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩
    · exact absurd rfl h
  unfold axiomBehind dependsOn
  rw [List.find?_eq_none]
  constructor
  · intro h n hn d hd
    have := h n ((mem_closeNames hK (Nat.le_refl _)).mpr hn)
    rw [hd] at this
    simpa using this
  · intro h n hn
    have hn := (mem_closeNames hK (Nat.le_refl _)).mp hn
    cases hd : declOf ds n with
    | none => simp
    | some d => simpa using h n hn d hd

/-! ## The theorem -/

theorem nonStdAxiom_iff {d : Declaration} : nonStdAxiom d = false → nonStdAxioms [d] = [] := by
  intro h
  cases d with
  | axiomDecl cv =>
    simp only [nonStdAxiom, nonStdAxiomName, builtinAxiomName, Bool.or_eq_false_iff,
      Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true, beq_iff_eq] at h
    have hc : standardAxioms.contains cv.name = true := by
      simp only [standardAxioms, List.contains_cons, List.contains_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq]
      obtain ⟨h, h'⟩ := h
      rcases h with (((((h | h) | h) | h) | h) | h) | h <;> simp_all
    simp only [nonStdAxioms, List.filterMap_cons, hc, ↓reduceIte, List.filterMap_nil]
  | _ => rfl

/-- **From a set of names closed under what their records mention, none a non-standard axiom's, no
axiom is reached.** -/
theorem not_axiomOf_of_closed {D : Declaration → Prop} {S : Name → Prop}
    (closed : ∀ e m, D e → m ∈ e.names → S m → nonStdAxiom e = false ∧
      ∀ k ∈ e.mentions, (∃ e', D e' ∧ k ∈ e'.names) → S k)
    {d : Declaration} (hd : D d) {n : Name} (hn : n ∈ d.names) (hS : S n) :
    ∀ a, ¬ AxiomOf D d a := by
  have main : ∀ e a, AxiomOf D e a → D e → ¬ ∃ m ∈ e.names, S m := by
    intro e a hax
    induction hax with
    | self hs =>
      rintro he ⟨m, hme, hm⟩
      rw [nonStdAxiom_iff (closed _ m he hme hm).1] at hs
      exact nomatch hs
    | @mention e e' a he' hm' _ ih =>
      rintro he ⟨m, hme, hm⟩
      obtain ⟨k, hk, hk'⟩ := hm'
      exact ih he' ⟨k, hk', (closed _ m he hme hm).2 k hk ⟨e', he', hk'⟩⟩
  exact fun a hax => main d a hax hd ⟨n, hn, hS⟩

/-- **Where the axioms' check passes, nothing a certified constant's check reads depends on a
non-standard axiom**, among declarations `D` of the input whose names the input declares once, but for
non-standard axioms. -/
theorem axiomBehind_sound {pins : List NatOpPinSet} {ds : List Declaration}
    (h : axiomBehind pins ds = none) {D : Declaration → Prop} (hD : ∀ d, D d → d ∈ ds)
    (once : ∀ d, D d → ∀ d' ∈ ds, ∀ n, n ∈ d.names → n ∈ d'.names → nonStdAxiom d' = true ∨ d = d')
    {n : Name} (hn : n ∈ certNames pins)
    {d : Declaration} (hd : D d) (hnd : n ∈ d.names) : ∀ a, ¬ AxiomOf D d a := by
  rw [axiomBehind_eq_none] at h
  refine not_axiomOf_of_closed (S := Reachable (declReadsOf ds) (certNames pins))
    (fun e m he hme hm => ?_) hd hnd (.start hn)
  -- the first declaration of `m` is `e`
  cases hf : declOf ds m with
  | none => exact absurd (by simpa using hme) (List.find?_eq_none.mp hf e (hD e he))
  | some e' =>
    have hs := h m hm e' hf
    rcases once e he e' (List.mem_of_find?_eq_some hf) m hme (by simpa using List.find?_some hf) with
      h' | rfl
    · rw [hs] at h'; exact nomatch h'
    · refine ⟨hs, fun k hk _ => .step hm ?_⟩
      simp only [declReadsOf, hf, reads_eq_mentions]; exact hk

end ConLeche.Verify
