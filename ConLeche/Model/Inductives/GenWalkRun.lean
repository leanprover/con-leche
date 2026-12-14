module

public import ConLeche.Model.Inductives.BlockAcc

public section

/-!
# The walk's field reading on values, the value half (task NOTERM, wave B, L5 Gen bulk, phase 4)

Pieces of the class induction's walk premise `GenWalkDom` (`GenCallCrestRun.lean`) at a plain
block, on values:

* `walkRecShape_close` (syntax) — a recursive field's walked normal form (`WalkRecShape`) is a
  closed `∀`-telescope over its hole-free domains ending in the member hole applied to its
  hole-free indices;
* `eval_walkRec` — its value: `piTele` of the opened domains, the hole's value applied to the
  indices' values (`eval_closeTelescope`; the hole lies below the telescope's levels);
* `teleNth_teleEq`, `teleNth_teleOfDom` — a telescope's `i`-th field set along a fit, across a
  `TeleEq`, and of a flat telescope;
* `rootReads_teleNth` — the block datum's `i`-th field set at a hole tuple and a prefix of
  fitting fields is the opened root crest's `i`-th domain at the constructor's frame
  (`RootReads.fields`).

What `GenWalkDom` still needs on top (the chain of the phase-4 plan, steps 1(b) and 3): the
walked output of field `i` reading as the crest's domain (`OutTele` at field `i`), and the
generator's `ih` pieces (`genIhd`: `ihParts` of the datum entry's walked field at the declared
fields) reading as this telescope and these indices (node agreement at the root entry, the
read-back, a relocation of the field levels).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq TeleEq_cons teleNth)
open ConLeche (Env Expr Name NestCtx BlockShape ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The walked normal form, closed -/

/-! ## 2. Its value -/

/-! ## 3. Field sets along a fit -/

/-- **A telescope's `i`-th field set at a fitting prefix crosses a `TeleEq`.** -/
theorem teleNth_teleEq : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' →
    ∀ {as : List V} (i : Nat), FitsS T as →
      teleNth T i (as.take i) = teleNth T' i (as.take i)
  | _, .nil, .nil, _, _, _, _ => rfl
  | _, .cons _ _, .cons _ _, h, _, 0, _ => (TeleEq_cons.mp h).1
  | _, .cons _ B, .cons A' B', h, a :: as, i + 1, hf => by
    obtain ⟨hA, hT⟩ := TeleEq_cons.mp h
    subst hA
    simp only [List.take_succ_cons, teleNth]
    exact teleNth_teleEq (hT a hf.1) i hf.2
  | _, .cons _ _, .cons _ _, _, [], _ + 1, hf => hf.elim

/-- **The `i`-th field set of a flat telescope** is its `l + i`-th domain at the earlier
values. -/
theorem teleNth_teleOfDom (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ (l n : Nat) (pre as : List V) (i : Nat), i < n → as.length = i →
      teleNth (teleOfDom Dom hs l n pre) i as = Dom (l + i) (pre ++ as) hs
  | _, 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | l, n + 1, pre, [], 0, _, _ => by simp [teleOfDom, teleNth]
  | l, n + 1, pre, a :: as, i + 1, h, hl => by
    simp only [teleOfDom, teleNth]
    rw [teleNth_teleOfDom Dom hs (l + 1) n (pre ++ [a]) as i (by omega) (by simpa using hl)]
    simp [show l + 1 + i = l + (i + 1) by omega]
  | _, _ + 1, _, [], _ + 1, _, hl => absurd hl (by simp)
  | _, _ + 1, _, _ :: _, 0, _, hl => absurd hl (by simp)

/-! ## 4. The datum's field sets are the root crest's domains -/

/-- **The block datum's `i`-th field set** at a hole tuple and a prefix of fitting fields is the
opened root crest's `i`-th domain at the constructor's frame (`RootReads.fields`). -/
theorem rootReads_teleNth {M₁ : Name → List Nat → V} {p : BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) {X : Nat → V}
    (hX : InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X) {fs : List V}
    (hfs : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs) {i : Nat} (hi : i < d.nF c j) :
    teleNth (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) i (fs.take i) =
      evalF M₁ ψ (openDomE (rootCrest p env₁ c j) (d.nP + d.k) i)
        (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)) := by
  have hl : fs.length = d.nF c j := hfs.length_eq
  rw [teleNth_teleEq (h.fields X hX) i hfs,
    teleNth_teleOfDom _ _ 0 (d.nF c j) [] (fs.take i) i hi (by simp; omega)]
  simp

/-! ## 5. A walked output at a field, read at a fit of the earlier domains -/

/-- **The datum's fields at a hole tuple open the root crest** (`RootReads.fields` +
`chainS_blockFrame`), given the crest's `nF` binders. -/
theorem rootReads_openFits {M₁ : Name → List Nat → V} {p : BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) {X : Nat → V}
    (hX : InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X)
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true) {fs : List V}
    (hfs : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs) {i : Nat} (hi : i < d.nF c j) :
    chainS M₁ ψ (rootCrest p env₁ c j) (d.nP + d.k) (holeFrames d ψ ps) i
      (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)) := by
  have hl : (fs.take i).length = i := by rw [List.length_take, hfs.length_eq]; omega
  have hσ : holeFrames d ψ ps (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) []) := ⟨X, hX, rfl⟩
  have hchain := chainS_blockFrame (M := M₁) (φ := ψ) (fs.take i) (d.nF c j)
    (rootCrest p env₁ c j) [] _ hσ (by omega) hst fun j' hj => by
      have hj' : j' < i := by omega
      have hm := hfs.getD_mem (Nat.lt_trans hj' hi) empty
      rw [rootReads_teleNth h hX hfs (Nat.lt_trans hj' hi)] at hm
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj', List.take_take,
        Nat.min_eq_left (Nat.le_of_lt hj'), List.nil_append, List.length_nil, Nat.add_zero] at hm ⊢
      exact hm
  simpa [hl] using hchain

end ConLeche.Model
