module

public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Verify.OfReducePin
public import ConLeche.SetModel.Truth

public section

/-!
# `ofReduceNat`/`ofReduceBool` on values (task NOTERM, L4; port of `Model/AxiomReduce.lean`)

* **The membership is three `pt_mem_piV_truth`s.**  The pin's innermost codomain is an
  `Eq` spine over the nose-pinned `Eq`, whose value at two elements is a truth value
  (`eq_law`); so every function space of the telescope is a truth value, and the canonical
  proof `pt` inhabits it.
* **The innermost fibre needs `reduce_ops`.**  The hypothesis spine's value is
  `eqv (op x) y`, the conclusion's `eqv x y`; `eq_law` gives both values and `reduce_ops`
  collapses `op x` to `x`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀ eqName reduceElemName
  ofReduceOp)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-- **The `ofReduce*` pinned telescope**, read off the pin. -/
theorem ofReduce_type_eq {n : Name} {type' : Expr}
    (hn : n = ConLeche.ofReduceNatName ∨ n = ConLeche.ofReduceBoolName)
    (h : type' = (ConLeche.ofReducePinA n).type) :
    type' = .forallE (.const (reduceElemName (ofReduceOp n)) [])
        (.forallE (.const (reduceElemName (ofReduceOp n)) [])
          (.forallE
            (.app (.app (.app (.const eqName [.succ .zero])
                (.const (reduceElemName (ofReduceOp n)) []))
              (.app (.const (ofReduceOp n) []) (.bvar 1)))
              (.bvar 0))
            (.app (.app (.app (.const eqName [.succ .zero])
                (.const (reduceElemName (ofReduceOp n)) []))
              (.bvar 2)) (.bvar 1)))) := by
  rw [ConLeche.Verify.ofReducePin_type hn] at h
  simp only [Expr.mkAppN] at h
  subst h
  rfl

/-- `ofReduceAxOk`'s four conjuncts. -/
theorem ofReduce_gatesV {cv : ConstantVal} (hok : ConLeche.ofReduceAxOk env cv = true) :
    (env.find? eqName).isSome = true ∧
    ConLeche.reduceElemOk env (ofReduceOp cv.name) = true ∧
    (∃ cvR, env.find? (ofReduceOp cv.name) = some (.axiomInfo cvR) ∧
      ConstantVal.matchesPin cvR (ConLeche.reduceOpCvA (ofReduceOp cv.name)) = true) ∧
    cv.type = (ConLeche.ofReducePinA cv.name).type := by
  simp only [ConLeche.ofReduceAxOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hEq, helem⟩, hstored⟩, hpin⟩ := hok
  refine ⟨hEq, helem, ?_, ?_⟩
  · rw [ConLeche.reduceStoredOk] at hstored
    cases hf : env.find? (ofReduceOp cv.name) with
    | none => rw [hf] at hstored; exact nomatch hstored
    | some ci =>
      rw [hf] at hstored
      cases ci with
      | axiomInfo cvR => exact ⟨cvR, rfl, hstored⟩
      | _ => exact nomatch hstored
  · simp only [ConstantVal.matchesPin, Bool.and_eq_true, beq_iff_eq] at hpin
    exact hpin.2

/-- **`ofReduce*`'s canonical proof inhabits its stored type's value**, at every level
assignment. -/
theorem ofReduce_memV (m : EnvModelS V env) {cv : ConstantVal}
    (hok : ConLeche.ofReduceAxOk env cv = true)
    (hor : cv.name = ConLeche.ofReduceNatName ∨ cv.name = ConLeche.ofReduceBoolName)
    (φ : Name → Nat) : (pt : V) ∈ˢ eval m.M φ σ₀ ρ₀ cv.type := by
  obtain ⟨hEq, helem, ⟨cvR, hfR, hmpR⟩, hApinT⟩ := ofReduce_gatesV hok
  obtain ⟨ciE, hfE, hlpE, htyE⟩ := ConLeche.Verify.reduceElem_sort helem
  have hmemOp : ofReduceOp cv.name ∈ ConLeche.reduceOpNames := by
    unfold ofReduceOp; split <;> decide
  rw [ofReduce_type_eq hor hApinT]
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, push, List.map, Level.eval]
  -- the element type, in `Sort 1`
  let E := m.M (reduceElemName (ofReduceOp cv.name)) []
  have hEmem : E ∈ˢ (univ 1 : V) := by
    have h := (m.const_ty _ _ hfE [] (by rw [hlpE]; rfl)).2
    rw [htyE] at h
    simpa [Level.eval] using h
  -- the `Eq` spine at two elements is their equality's truth value
  obtain ⟨ciQ, hfQ, hlQ⟩ := m.laws.basis_pinned.eqStored hEq
  have hQ : ∀ x y, x ∈ˢ E → y ∈ˢ E → app (app (app (m.M eqName [1]) E) x) y = eqv x y :=
    fun x y hx hy => (m.laws.eq_law ciQ _ hfQ hlQ 1 E x y hEmem hx hy).1
  -- the trusted operation is the identity
  have hopx : ∀ x, x ∈ˢ E → app (m.M (ofReduceOp cv.name) []) x = x :=
    fun x hx => (m.laws.reduce_ops _ hmemOp cvR hfR hmpR).2 [] x hx
  have htv : ∀ x y, x ∈ˢ E → y ∈ˢ E →
      app (app (app (m.M eqName [1]) E) x) y ∈ˢ (univZero : V) :=
    fun x y hx hy => by rw [hQ x y hx hy]; exact eqv_mem_univZero x y
  refine pt_mem_piV_truth fun x hx =>
    ⟨piV_mem_univZero_of fun y hy => piV_mem_univZero_of fun _ _ => htv x y hx hy,
      pt_mem_piV_truth fun y hy =>
        ⟨piV_mem_univZero_of fun _ _ => htv x y hx hy,
          pt_mem_piV_truth fun h hh => ⟨htv x y hx hy, ?_⟩⟩⟩
  rw [hopx x hx, hQ x y hx hy] at hh
  rw [hQ x y hx hy, eq_of_mem_eqv hh]
  exact pt_mem_eqv_self y

end ConLeche.Model
