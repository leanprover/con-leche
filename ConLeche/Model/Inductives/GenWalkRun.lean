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

/-- **Values fitting a telescope's opened domains** one after the other (`openDomE`'s
levels): each value lies in its domain at the frame holding the earlier ones. -/
@[expose] def OpenFits (M : Name → List Nat → V) (φ : Name → Nat) :
    Expr → Nat → (Nat → V) → List V → Prop
  | _, _, _, [] => True
  | .forallE A B, d, σ, a :: pre =>
    a ∈ˢ evalF M φ A σ ∧ OpenFits M φ (B.instantiate1 (.fvar d A)) (d + 1) (setF σ d a) pre
  | _, _, _, _ :: _ => False

/-! ## 6. A fit of the flat telescope opens the telescope -/

/-- **A fit of the flat telescope of opened domains fits the opened telescope** (`OpenFits`),
domain by domain, at the frame holding the earlier values (`blockFrame_snoc`). -/
theorem openFits_of_fitsS_teleOfDom {M : Name → List Nat → V} {φ : Name → Nat}
    (nP k : Nat) (ps hs : List V) (e₀ : Expr) :
    ∀ (n : Nat) (e : Expr) (pre as : List V),
      (∀ m, openDomE e (nP + k + pre.length) m = openDomE e₀ (nP + k) (pre.length + m)) →
      (e.stripPis n).isSome = true →
      FitsS (teleOfDom (fun l pre hs => evalF M φ (openDomE e₀ (nP + k) l)
        (blockFrame nP k ps hs pre)) hs pre.length n pre) as →
      OpenFits M φ e (nP + k + pre.length) (blockFrame nP k ps hs pre) as
  | 0, _, _, [], _, _, _ => by cases ‹Expr› <;> trivial
  | 0, _, _, _ :: _, _, _, hf => hf.elim
  | n + 1, .forallE A B, pre, [], _, _, _ => trivial
  | n + 1, .forallE A B, pre, a :: as, he, hst, hf => by
    have hst' : ((B.instantiate1 (.fvar (nP + k + pre.length) A)).stripPis n).isSome = true :=
      (evalTele_instantiate1 (M := M) (φ := φ) (σ := blockFrame nP k ps hs pre)
        (a := .fvar (nP + k + pre.length) A) rfl n B 0 ρ₀
        (by simpa [Expr.stripPis] using hst)).1
    have hA : openDomE e₀ (nP + k) pre.length = A := by
      have := he 0; simp only [openDomE, Nat.add_zero] at this; exact this.symm
    obtain ⟨ha, hrest⟩ := hf
    refine ⟨by rw [← hA]; exact ha, ?_⟩
    rw [blockFrame_snoc]
    have := openFits_of_fitsS_teleOfDom nP k ps hs e₀ n
      (B.instantiate1 (.fvar (nP + k + pre.length) A)) (pre ++ [a]) as (fun m => by
        have := he (m + 1)
        simp only [openDomE] at this
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc, this,
          show pre.length + (m + 1) = pre.length + 1 + m by omega]) hst'
      (by simpa using hrest)
    simpa [Nat.add_assoc] using this
  | n + 1, .bvar _, _, _, _, hst, _ | n + 1, .fvar _ _, _, _, _, hst, _
  | n + 1, .sort _, _, _, _, hst, _ | n + 1, .const _ _, _, _, _, hst, _
  | n + 1, .app _ _, _, _, _, hst, _ | n + 1, .lam _ _, _, _, _, hst, _
  | n + 1, .letE _ _ _, _, _, _, hst, _ | n + 1, .lit _, _, _, _, hst, _
  | n + 1, .proj _ _ _, _, _, _, hst, _ => by simp [Expr.stripPis] at hst

/-- **The datum's fields at a hole tuple open the root crest** (`RootReads.fields` +
`openFits_of_fitsS_teleOfDom`), given the crest's `nF` binders. -/
theorem rootReads_openFits {M₁ : Name → List Nat → V} {p : BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) {X : Nat → V}
    (hX : InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X)
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true) {fs : List V}
    (hfs : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs) :
    OpenFits M₁ ψ (rootCrest p env₁ c j) (d.nP + d.k)
      (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) []) fs := by
  have hT := (TeleEq.fitsS_iff (h.fields X hX)).mp hfs
  simpa using openFits_of_fitsS_teleOfDom (M := M₁) (φ := ψ) d.nP d.k ps
    (d.toLfp.holes ψ ps X) (rootCrest p env₁ c j) (d.nF c j) (rootCrest p env₁ c j) []
    fs (fun m => by simp) hst hT

/-- `OpenFits` of a list gives it of every prefix. -/
theorem OpenFits.take {M : Name → List Nat → V} {φ : Name → Nat} :
    ∀ (i : Nat) {e : Expr} {d : Nat} {σ : Nat → V} {as : List V},
      OpenFits M φ e d σ as → OpenFits M φ e d σ (as.take i)
  | 0, _, _, _, _, _ => by cases ‹Expr› <;> simp [OpenFits]
  | _ + 1, _, _, _, [], h => h
  | i + 1, .forallE _ _, _, _, _ :: _, h => ⟨h.1, OpenFits.take i h.2⟩
  | _ + 1, .bvar _, _, _, _ :: _, h | _ + 1, .fvar _ _, _, _, _ :: _, h
  | _ + 1, .sort _, _, _, _ :: _, h | _ + 1, .const _ _, _, _, _ :: _, h
  | _ + 1, .app _ _, _, _, _ :: _, h | _ + 1, .lam _ _, _, _, _ :: _, h
  | _ + 1, .letE _ _ _, _, _, _ :: _, h | _ + 1, .lit _, _, _, _ :: _, h
  | _ + 1, .proj _ _ _, _, _, _ :: _, h => h.elim

end ConLeche.Model
