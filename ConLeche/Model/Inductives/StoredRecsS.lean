module

public import ConLeche.Model.Inductives.GenRecS
public import ConLeche.Model.Install
import ConLeche.Model.BasisConsS
import ConLeche.Model.NatEqsS
import ConLeche.Model.DivModS
import ConLeche.Model.RecRulesConsS
import ConLeche.Model.Cover
import ConLeche.Verify.Extend.Sibs
import ConLeche.Verify.Denote.Install

public section

/-!
# The stored recursors on values (task NOTERM, L5 Block install, sub-lane S)

A block generates its recursors and installs the stream's (the records' types and right-hand
sides) once they agree with the generated ones (`streamRecsCheck`).  The old
`Model/Inductives/StreamRecs{Sem,Swap}.lean` on values:

* **the laws across fresh recursors** (`envLawsS_recsCons`): every law but the fired ι contract
  crosses a list of fresh, unreserved recursors whose rules' constructors are stored — the
  single-cons transports iterated, the table laws along the extension (`EnvExtS`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The laws across fresh recursors -/

section Laws

variable {envC : Env} {M : Name → List Nat → V}

/-- The new constants a recursors' extension may cons: fresh distinct recursors, unreserved,
their rules' constructors stored below. -/
@[expose] def FreshRecs (envC : Env) (new : List ConstantInfo) : Prop :=
  (∀ c ∈ new, envC.find? c.name = none) ∧ (new.map (·.name)).Nodup ∧
  (∀ c ∈ new, ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules ∧
    ∀ r ∈ rules, ∃ cvj cnP cnF T, envC.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T)) ∧
  (∀ c ∈ new, ConLeche.reservedRecName c.name = false ∧
    ConLeche.reservedBasisNames.contains c.name = false)

omit [SetTheory V] in
theorem find?_append_of_fresh' {new : List ConstantInfo} {n : Name} {ci : ConstantInfo}
    (hf : envC.find? n = some ci) (hfr : ∀ c ∈ new, envC.find? c.name = none) :
    (⟨new ++ envC.consts, envC.tables⟩ : Env).find? n = some ci := by
  show List.find? _ (_ ++ _) = _
  rw [List.find?_append]
  rw [List.find?_eq_none.mpr fun c hc he => by
    have : c.name = n := by simpa using he
    have h0 := hfr c hc
    rw [this, hf] at h0
    exact nomatch h0]
  exact hf

omit [SetTheory V] in
/-- **A recursors' extension is an extension** (lookups kept, no table added). -/
theorem envExtS_recsCons (hwfC : ConLeche.EnvWF envC) {new : List ConstantInfo}
    (hfr : ∀ c ∈ new, envC.find? c.name = none) :
    EnvExtS envC ⟨new ++ envC.consts, envC.tables⟩ where
  find _ _ hf := find?_append_of_fresh' hf hfr
  table T := by
    unfold Env.findTable?
    cases hT : envC.find? T with
    | some ci => rw [find?_append_of_fresh' hT hfr]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split
      · refine List.find?_eq_none.mpr fun t ht he => ?_
        have hs := (hwfC.tables t ht).1
        rw [show t.structName = T from by simpa using he, hT] at hs
        exact nomatch hs
      · rfl

/-- The laws but the table laws and the fired ι contract, iterated along the conses. -/
theorem lawsS_consList (h : EnvLawsS V envC M) :
    ∀ (new : List ConstantInfo), FreshRecs envC new →
      let E : Env := ⟨new ++ envC.consts, envC.tables⟩
      NatHeadsS E M ∧ NatOpsS E M ∧ DivModS E M ∧ EqLawS E M ∧ ReduceOpsS E M ∧
        BasisPinnedS E M ∧ ConLeche.RecCtorsStored E
  | [], _ => ⟨h.nat_heads, h.nat_ops, h.div_mod, h.eq_law, h.reduce_ops, h.basis_pinned,
      h.rec_ctors⟩
  | c :: rest, ⟨hfr, hnd, hrec, hres⟩ => by
    have hfr' : ∀ c' ∈ rest, envC.find? c'.name = none := fun c' h' => hfr c' (List.mem_cons_of_mem _ h')
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lawsS_consList h rest
      ⟨hfr', (List.nodup_cons.mp hnd).2, fun c' h' => hrec c' (List.mem_cons_of_mem _ h'),
        fun c' h' => hres c' (List.mem_cons_of_mem _ h')⟩
    -- the head is fresh above the rest
    have hfresh : (⟨rest ++ envC.consts, envC.tables⟩ : Env).find? c.name = none := by
      show List.find? _ (_ ++ _) = none
      rw [List.find?_append, List.find?_eq_none.mpr fun c' hc' he => by
        have : c'.name = c.name := by simpa using he
        exact (List.nodup_cons.mp hnd).1 (by show c.name ∈ _; rw [← this]; exact List.mem_map_of_mem hc')]
      exact hfr c List.mem_cons_self
    have hag : AgreeOn (⟨rest ++ envC.consts, envC.tables⟩ : Env) M M := fun _ _ => rfl
    obtain ⟨hrr, hrb⟩ := hres c List.mem_cons_self
    obtain ⟨cv, mI, rP, isK, rules, hc, hctors⟩ := hrec c List.mem_cons_self
    have hnN := nat_names_of_unreserved hrb
    have hop : c.name ∉ ConLeche.natOpNames ∧ c.name ∉ ConLeche.natDivModNames := by
      simp only [ConLeche.reservedRecName, Bool.or_eq_false_iff] at hrr
      exact ⟨fun h => by simp [h] at hrr, fun h => by simp [h] at hrr⟩
    have hctors' : ∀ cvR mI rP isK rules', c = .recInfo cvR mI rP isK rules' →
        ∀ r ∈ rules', ∃ cvj cnP cnF T, (⟨rest ++ envC.consts, envC.tables⟩ : Env).find?
          (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T) := by
      intro cvR mI' rP' isK' rules' hc' r hr
      rw [hc] at hc'
      cases hc'
      obtain ⟨cvj, cnP, cnF, T, hf⟩ := hctors r hr
      exact ⟨cvj, cnP, cnF, T, find?_append_of_fresh' hf hfr'⟩
    exact ⟨natHeadsS_cons_offNat h1 hag hnN.1 hnN.2.1 hnN.2.2,
      natOpsS_cons_fresh h2 hfresh hag hop.1, divModS_cons_fresh h3 hfresh hag hop.2,
      eqLawS_cons_fresh h4 hag (fun he => by rw [he] at hrb; revert hrb; decide),
      reduceOpsS_cons_fresh h5 hfresh hag (Or.inl fun cv' he => by rw [hc] at he; cases he),
      basisPinnedS_cons_fresh h6 h7 hfresh hag (fun hr => by rw [hrb] at hr; exact nomatch hr),
      ConLeche.RecCtorsStored.cons h7 hfresh hctors'⟩

/-- **The laws across fresh recursors** (see the module docstring), given the fired ι contract. -/
theorem envLawsS_recsCons (hwfC : ConLeche.EnvWF envC) (h : EnvLawsS V envC M)
    {new : List ConstantInfo} (hnew : FreshRecs envC new)
    (hrec : RecRulesS ⟨new ++ envC.consts, envC.tables⟩ M) :
    EnvLawsS V ⟨new ++ envC.consts, envC.tables⟩ M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lawsS_consList h new hnew
  have hx := envExtS_recsCons hwfC hnew.1
  exact { proj_ok := fun T tbl hf => ConLeche.TableHead.mono
            (fun _ _ _ hf' => hx.find _ _ hf') (h.proj_ok T tbl (by rw [← hx.table]; exact hf))
          rec_ctors := h7
          nat_heads := h1
          nat_ops := h2
          div_mod := h3
          eq_law := h4
          rec_rules := hrec
          reduce_ops := h5
          tower_ok := fun φ => towerOkS_ext hx hwfC h.proj_ok (fun _ _ => rfl) (h.tower_ok φ)
          basis_pinned := h6 }

end Laws

end ConLeche.Model
