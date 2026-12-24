module

public import ConLeche.SetModel.Ops

@[expose] public section


namespace ConLeche.SetModel

open SetTheory

universe u

variable {V : Type u} [SetTheory V]


/-- The point is a member of a truth value exactly when it holds. -/
theorem pt_mem_truthVal_iff {p : Prop} : (pt : V) ∈ˢ truthVal p ↔ p :=
  ⟨of_mem_truthVal, pt_mem_truthVal⟩
/-- **`pt` inhabits a function space whose fibres are inhabited truth values** (the
canonical proof of a ∀ over propositions). -/
theorem pt_mem_piV_truth {A : V} {B : V → V}
    (h : ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V) ∧ (pt : V) ∈ˢ B x) :
    (pt : V) ∈ˢ piV A B := by
  rw [piV_eq_zero fun x hx => (h x hx).1]
  exact pt_mem_piR_zero_of fun x hx => (h x hx).2

/-- **Two mutually inverse implications identify their propositions** (`propext` on sets). -/
theorem prop_eq_of_impls {A B f g : V} (hA : A ∈ˢ (univ 0 : V)) (hB : B ∈ˢ (univ 0 : V))
    (hf : f ∈ˢ piV A fun _ => B) (hg : g ∈ˢ piV B fun _ => A) : A = B := by
  refine prop_ext hA hB (fun hptA => ?_) (fun hptB => ?_)
  · have h1 := app_mem_piV hf hptA
    rwa [mem_univ_zero hB h1] at h1
  · have h1 := app_mem_piV hg hptB
    rwa [mem_univ_zero hA h1] at h1

end ConLeche.SetModel
