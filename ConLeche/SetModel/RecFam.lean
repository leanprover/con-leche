module

public import ConLeche.SetModel.PiTele
public import ConLeche.SetModel.GraphRec
public import ConLeche.SetModel.UnionRec

@[expose] public section

/-!
# A recursor family over the graph kit, on values (task NOTERM, wave B, L5 Gen)

A block's recursors `rec_0 … rec_{K-1}` are ONE recursion: per prefix spine `xs` (parameters,
motives, minors) a `GraphRecKit` over the tagged union of the classes' carriers
(`SetModel/GraphRec.lean`, `SetModel/UnionRec.lean`).  Recursor `c`'s value is that kit's
recursor abstracted over `rec_c`'s value telescope `T c`:
at a fitting spine `xs ++ is ++ [x]` it is `(kit xs).recAt (tagged c (tupOf c is) x)`.

This is the set-level home of `Semantics/Tower/BlockRecTower.lean`'s graph family
(`GraphFamData`, `famCandG`, `famCandG_mem`, `famCandG_fold`, `famCandG_hCand`) and of the
leaf it fed (`blockRecAV`, the Σ'-chain choice of a tuple satisfying the spelled ι equations,
with `blockRecAV_facts`, `blockRecAV_iota`, `iotaEqsAV`, `chainFrame`): with set-valued leaves
the candidate IS the leaf, so there is no equation list to spell and no choice to make.

* `RecFam`: the family's data (the old `GraphFamData`, over value telescopes);
* `RecFam.leaf`: recursor `c`'s value;
* `leaf_mem` (typing), `leaf_fold` (β along a fit), `leaf_iota` (the ι law at a decoding);
* `famDec`, `famPred`, `famMot`, `famKit`: the kit at a family of classes (the old
  `graphDecG`, `graphPredG`, `blockRecMot`, `graphKitR` of `Model/Inductives/BlockRecGraph`,
  `BlockRecPreRun`, `ClassRecKit`), with the step and the motive as values.

Everything here is over the bare `SetTheory` interface; no syntax.
-/

namespace ConLeche.SetModel

open SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet
  tagged_inj IsTy_of_mem_univ)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-! ## 1. The family and its leaves -/

/-- **A recursor family over the graph kit**: `K` recursors, recursor `c` over the value
telescope `T c` (its `nT c` binders — a parameter, so that a family per level assignment
has one telescope shape before the major, then the major) with body `B c`, its
first `rP c` binders the prefix; per prefix spine a kit over the tagged union of the classes'
index sets `Is` and carriers `Cr`; the two facts the recursor types fix: a fitting spine is a
prefix, an index spine whose tuple is an index of the class, and a major of the class
(`hsplit`); the kit's bound at that major is the type's body (`hconcl`). -/
structure RecFam (V : Type u) [SetTheory V] (ℓ K : Nat) (R : Type u) (nT : Nat → Nat) where
  /-- recursor `c`'s prefix length -/
  rP : Nat → Nat
  /-- recursor `c`'s value telescope (prefix, indices, major) -/
  T : (c : Nat) → TeleS V (nT c + 1)
  /-- recursor `c`'s body at a spine (the motive at the indices and the major) -/
  B : Nat → List V → V
  /-- the classes' index sets, at a prefix spine -/
  Is : List V → Nat → V
  /-- the classes' carriers, at a prefix spine -/
  Cr : List V → Nat → V
  /-- a class's index tuple of an index spine -/
  tupOf : Nat → List V → V
  /-- the kit, one per prefix spine -/
  kit : ∀ xs : List V, GraphRecKit ℓ (unionSet K (Is xs) (Cr xs)) R
  sound : ∀ c, c < K → ∀ ps x, FitsS (T c) (ps ++ [x]) → (kit (ps.take (rP c))).Sound
  /-- the prefix lies before the major -/
  hrP : ∀ c, c < K → rP c ≤ nT c
  /-- a fitting spine is a prefix, an index of the class and a major of the class -/
  hsplit : ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (T c) (ps ++ [x]) →
    tupOf c (ps.drop (rP c)) ∈ˢ Is (ps.take (rP c)) c ∧
    x ∈ˢ app (Cr (ps.take (rP c)) c) (tupOf c (ps.drop (rP c)))
  /-- the kit's bound at the tagged major is the body -/
  hconcl : ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (T c) (ps ++ [x]) →
    (kit (ps.take (rP c))).B (tagged c (tupOf c (ps.drop (rP c))) x) = B c (ps ++ [x])

namespace RecFam

variable {ℓ K : Nat} {R : Type u} {nT : Nat → Nat} (D : RecFam V ℓ K R nT)

/-- Recursor `c`'s code of the major `x` after the spine `ps`. -/
noncomputable def codeAt (c : Nat) (ps : List V) (x : V) : V :=
  tagged c (D.tupOf c (ps.drop (D.rP c))) x

/-- **Recursor `c`'s value**: the kit's recursor over its telescope. -/
noncomputable def leaf (c : Nat) : V :=
  lamTele (D.T c) fun as =>
    (D.kit (as.dropLast.take (D.rP c))).recAt (D.codeAt c as.dropLast (as.getLastD pt))

variable {D}

/-- A fitting spine's tagged major is a major of its kit. -/
theorem mem_union {c : Nat} (hc : c < K) {ps : List V} {x : V}
    (hfit : FitsS (D.T c) (ps ++ [x])) :
    D.codeAt c ps x ∈ˢ unionSet K (D.Is (ps.take (D.rP c))) (D.Cr (ps.take (D.rP c))) := by
  obtain ⟨hi, hx⟩ := D.hsplit c hc ps x hfit
  exact tagged_mem_unionSet hc hi hx

/-- **Typing**: recursor `c` lies in its telescope's function space into its body. -/
theorem leaf_mem {c : Nat} (hc : c < K) : D.leaf c ∈ˢ piTele (D.T c) (D.B c) := by
  refine lamTele_mem (D.T c) ?_ ?_ <;> intro as has
  · have heq := has.eq_dropLast
    rw [heq] at has
    have h := (D.kit _).rec_mem_B (D.sound c hc _ _ has) (D.mem_union hc has)
    rw [codeAt, D.hconcl c hc _ _ has, ← heq] at h
    exact h
  · have heq := has.eq_dropLast
    rw [heq] at has ⊢
    have hB := (D.sound c hc _ _ has).hB _ (D.mem_union hc has)
    rw [codeAt, D.hconcl c hc _ _ has] at hB
    exact IsTy_of_mem_univ hB

/-- The split spine `xs ++ is` cut at the prefix. -/
theorem take_drop_split {c : Nat} {xs is : List V} (hx : xs.length = D.rP c) :
    (xs ++ is).take (D.rP c) = xs ∧ (xs ++ is).drop (D.rP c) = is := by
  rw [← hx]; simp

/-- **β along a fit**: at a fitting spine `xs ++ is ++ [x]` (prefix `xs`) recursor `c` is the
kit's recursor at the tagged major. -/
theorem leaf_fold {c : Nat} {xs is : List V} {x : V} (hx : xs.length = D.rP c)
    (hfit : FitsS (D.T c) (xs ++ is ++ [x])) :
    appList (D.leaf c) (xs ++ is ++ [x]) = (D.kit xs).recAt (tagged c (D.tupOf c is) x) := by
  rw [leaf, appList_lamTele _ hfit, List.dropLast_concat]
  simp [codeAt, ← hx]
  exact congrArg (fun ps => (D.kit ps).recAt (tagged c (D.tupOf c is) x))
    (List.take_left' hx)

/-- **The ι law**: at a fitting spine whose tagged major decodes as `d`, recursor `c` is the
kit's step at `d`, every recursive value the recursor at a predecessor. -/
theorem leaf_iota {c : Nat} (hc : c < K) {xs is : List V} {x : V} {d : R}
    (hx : xs.length = D.rP c) (hfit : FitsS (D.T c) (xs ++ is ++ [x]))
    (hd : (D.kit xs).Dec (tagged c (D.tupOf c is) x) d) :
    appList (D.leaf c) (xs ++ is ++ [x]) =
      (D.kit xs).st d (graph (fun j => (D.kit xs).recAt j) ((D.kit xs).pred d)) := by
  rw [leaf_fold hx hfit]
  have hu := D.mem_union hc hfit
  obtain ⟨h1, h2⟩ := take_drop_split (D := D) (is := is) hx
  have s := D.sound c hc _ _ hfit
  rw [h1] at s
  rw [codeAt, h1, h2] at hu
  exact (D.kit xs).rec_eq s hu hd

end RecFam

/-! ## 2. The kit at a family of classes -/

section Kit

variable (K : Nat)

/-- The class, index tuple and value of a tagged major (junk off the union). -/
noncomputable def famTagDec (u : V) : Nat × V × V :=
  open Classical in
  if h : ∃ p : Nat × V × V, p.1 < K ∧ u = tagged p.1 p.2.1 p.2.2 then h.choose else (0, pt, pt)

theorem famTagDec_tagged {K c : Nat} (hc : c < K) (i x : V) :
    famTagDec K (tagged c i x) = (c, i, x) := by
  have hex : ∃ p : Nat × V × V, p.1 < K ∧ (tagged c i x : V) = tagged p.1 p.2.1 p.2.2 :=
    ⟨(c, i, x), hc, rfl⟩
  rw [famTagDec, dite_eq_left hex]
  obtain ⟨-, heq⟩ := hex.choose_spec
  obtain ⟨h1, h2, h3⟩ := tagged_inj heq
  exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)

/-- **The kit's motive** at a family of class motives `F c i x`: read at the major's
decoding (`blockRecMot`). -/
noncomputable def famMot (F : Nat → V → V → V) (u : V) : V :=
  F (famTagDec K u).1 (famTagDec K u).2.1 (famTagDec K u).2.2

theorem famMot_tagged {K c : Nat} (hc : c < K) (F : Nat → V → V → V) (i x : V) :
    famMot K F (tagged c i x) = F c i x := by
  rw [famMot, famTagDec_tagged hc]

variable {K}

/-- **A decoding** (`graphDecG`): `u` is class `e.1`'s tagged element built by constructor
`e.2.1` from the fields `e.2.2`, which `fit` that constructor at some index tuple of the
class. -/
def famDec (Is : Nat → V) (injX : Nat → Nat → List V → V) (nCt : Nat → Nat)
    (fit : Nat → V → Nat → List V → Prop) (u : V) (e : Nat × Nat × List V) : Prop :=
  e.1 < K ∧ e.2.1 < nCt e.1 ∧ ∃ i, i ∈ˢ Is e.1 ∧ fit e.1 i e.2.1 e.2.2 ∧
    u = tagged e.1 i (injX e.1 e.2.1 e.2.2)

/-- **A decoding's predecessors** (`graphPredG`): the majors the rule's calls name. -/
noncomputable def famPred (Is Cr : Nat → V) (call : Nat → Nat → List V → V → Prop)
    (e : Nat × Nat × List V) : V :=
  sep (unionSet K Is Cr) (call e.1 e.2.1 e.2.2)

theorem mem_famPred {Is Cr : Nat → V} {call : Nat → Nat → List V → V → Prop}
    {e : Nat × Nat × List V} {v : V} :
    v ∈ˢ famPred (K := K) Is Cr call e ↔ v ∈ˢ unionSet K Is Cr ∧ call e.1 e.2.1 e.2.2 v :=
  mem_sep

end Kit

end ConLeche.SetModel
