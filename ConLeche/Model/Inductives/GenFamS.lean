module

public import ConLeche.Model.Inductives.ClassGenS
public import ConLeche.Model.Inductives.GenRecS

public section

/-!
# The generated recursor family from the class data, on values (task NOTERM, wave B, L5 Gen)

The assembly of a block's generated recursors as ONE `RecFamS` (`SetModel/RecFam.lean`) from
the class data (`TgtClsS`, `TargetClassesS.lean`; member and outside classes, `memberCls` /
`tgtClsOf`) and the generated rule's shape on values (`GenIhS`, `genCallS`, `genStepS`,
`ClassGenS.lean`).  It replaces the old route `GenRecAssembly.genIhdAV`/`genCallT` →
`ClassRecKit.graphKitR` → `BlockRecTower.famCandG` → `blockRecAV`:

* `GenFamS` — the data: classes `C` (class `c` is recursor `c`'s), the motive universe `ℓ`, the
  common prefix length `rP`, recursor `c`'s value telescope `T c`, and at a prefix spine `xs`
  the motives' values `mot xs c is x`, the minors' values `mn xs c j` and the `ih` data
  `ihd xs c j fs`;
* `GenFamS.F`, `call`, `st` — famKit's motive (at an index TUPLE, read back by `projList`),
  calls and step at a prefix spine;
* `GenFamS.Good xs` — famKit's premises at `xs` (motive typing, step typing, the large
  elimination criterion, the class induction);
* `GenFamS.kit` — the kit at EVERY prefix spine, total: the classes' guard strengthened by
  `Good` (`GenFamS.C'`), so that off `Good` the classes are empty and the premises vacuous
  (no choice of a junk kit);
* `GenFamS.Split` — the recursor side's reading, the one row the family asks of the run: at a
  fitting recursor spine the prefix is `Good`, the class live, the index spine fits the class's
  index telescope and the major lies in the class's former at its parameters and the indices
  (the major domain's value, the old `GenClsSplit`/`hsplit` reading);
* `GenFamS.fam` — the `RecFamS` (`hsplit` from `Split` through the clause's `leaf`,
  `hconcl` by `projList` of the index tuple);
* `fam_leaf_mem_type` — a recursor's type law from the reading of its stored type.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projList projList_mkTower projList_pt ptAt
  ptAt_pos ptAt_zero)
open ConLeche (Name Expr ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The index tuple read back -/

/-- **A fitting index spine is its tuple's `projList`** (at a live class: at index sort `0`
every index is the point). -/
theorem TgtClsS.projList_tupOf {C : TgtClsS V} {M : Name → List Nat → V} {K : Nat}
    (h : C.Ok M K) {c : Nat} (hc : c < K) {xs is : List V} (hl : C.Live xs c)
    (his : FitsS (C.ids xs c) is) : projList (C.nIdx c) (C.tupOf c is) = is := by
  have hlen : is.length = C.nIdx c := his.length_eq
  by_cases hu : C.u c = 0
  · have h0 : TeleIn 0 (C.ids xs c) := by
      have := (h.cl c hc).idxOk _ _ hl.2 _ (h.lt_N hc); rw [← hu]; exact this
    rw [TgtClsS.tupOf, hu, ptAt_zero, projList_pt, ← hlen]
    exact (List.eq_replicate_iff.mpr ⟨rfl, TgtClsS.eq_pt_of_fitsS_teleIn_zero h0 his⟩).symm
  · rw [TgtClsS.tupOf, ptAt_pos hu, projList_mkTower _ _ hlen]

/-! ## 2. The data -/

/-- **The generated family's data on values** (see the module docstring). -/
structure GenFamS (V : Type w) [SetTheory V] (M : Name → List Nat → V) (K : Nat)
    (nT : Nat → Nat) where
  /-- the classes, one per recursor -/
  C : TgtClsS V
  /-- the classes are clauses -/
  ok : C.Ok M K
  /-- the motive universe -/
  ℓ : Nat
  /-- the common prefix length (parameters, motives, minors) -/
  rP : Nat
  /-- the prefix lies before the major -/
  hrP : ∀ c, c < K → rP ≤ nT c
  /-- recursor `c`'s value telescope (prefix, indices, major) -/
  T : (c : Nat) → TeleS V (nT c + 1)
  /-- the motive's value at a prefix spine, a class, an index spine and a major -/
  mot : List V → Nat → List V → V → V
  /-- the minor's value at a prefix spine, a class and a constructor -/
  mn : List V → Nat → Nat → V
  /-- the `ih` data at a prefix spine, a decoding -/
  ihd : List V → Nat → Nat → List V → List (GenIhS V)

namespace GenFamS

variable {M : Name → List Nat → V} {K : Nat} {nT : Nat → Nat} (G : GenFamS V M K nT)

/-- famKit's motive at the prefix spine `xs` (at an index tuple, read back). -/
@[expose] noncomputable def F (xs : List V) (c : Nat) (i x : V) : V :=
  G.mot xs c (projList (G.C.nIdx c) i) x

/-- famKit's calls at the prefix spine `xs`: the generated calls. -/
@[expose] def call (xs : List V) : Nat → Nat → List V → V → Prop :=
  genCallS (G.ihd xs) G.C.tupOf

/-- famKit's step at the prefix spine `xs`: the generated step. -/
@[expose] noncomputable def st (xs : List V) : Nat × Nat × List V → V → V :=
  genStepS (G.mn xs) (G.ihd xs) G.C.tupOf

/-- **famKit's premises at the classes `C`** at the prefix spine `xs`. -/
@[expose] def GoodAt (C : TgtClsS V) (xs : List V) : Prop :=
  (∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ x, x ∈ˢ app (C.Cr xs c) i →
    G.F xs c i x ∈ˢ (univ G.ℓ : V)) ∧
  (∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
    i ∈ˢ C.Is xs c → C.fit xs c i j fs → ∀ g : V,
    (∀ v, v ∈ˢ famPred (K := K) (C.Is xs) (C.Cr xs) (G.call xs) (c, j, fs) →
      app g v ∈ˢ famMot K (G.F xs) v) →
    G.st xs (c, j, fs) g ∈ˢ G.F xs c i (C.injX c j fs)) ∧
  (G.ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
    ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs') ∧
  C.ClassInd K (G.call xs) xs

/-- famKit's premises at the family's classes. -/
@[expose] def Good (xs : List V) : Prop := G.GoodAt G.C xs

/-- **The classes guarded by `Good`**: the family's classes where famKit's premises hold, empty
elsewhere. -/
@[expose] def C' : TgtClsS V := { G.C with G := fun c xs => G.C.G c xs ∧ G.Good xs }

theorem ok' : G.C'.Ok M K := ⟨G.ok.cl, G.ok.mem⟩

theorem live'_iff {xs : List V} {c : Nat} : G.C'.Live xs c ↔ G.C.Live xs c ∧ G.Good xs := by
  simp only [TgtClsS.Live, C']
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem Is'_of {xs : List V} (h : G.Good xs) : G.C'.Is xs = G.C.Is xs := by
  funext c
  by_cases hl : G.C.Live xs c
  · rw [TgtClsS.Is_of ((G.live'_iff).mpr ⟨hl, h⟩), TgtClsS.Is_of hl]; rfl
  · rw [TgtClsS.Is_of_not (fun h' => hl ((G.live'_iff).mp h').1), TgtClsS.Is_of_not hl]

theorem Is'_of_not {xs : List V} (h : ¬ G.Good xs) (c : Nat) : G.C'.Is xs c = empty :=
  TgtClsS.Is_of_not fun h' => h ((G.live'_iff).mp h').2

/-- **famKit's premises at the guarded classes, everywhere**: from `Good` where it holds,
vacuously elsewhere. -/
theorem goodAt' (xs : List V) : G.GoodAt G.C' xs := by
  by_cases h : G.Good xs
  · have hIs := G.Is'_of h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hIs]; exact h1
    · rw [hIs]; exact h2
    · rw [hIs]; exact h3
    · simp only [TgtClsS.ClassInd] at h4 ⊢
      rw [hIs]; exact h4
  · have he : ∀ c i, ¬ i ∈ˢ G.C'.Is xs c := fun c i hi => by
      rw [G.Is'_of_not h c] at hi; exact not_mem_empty i hi
    refine ⟨fun c _ i hi => absurd hi (he c i), fun c _ j _ i _ hi => absurd hi (he c i),
      fun _ c _ _ i hi => absurd hi (he c i), fun P _ v hv => ?_⟩
    obtain ⟨c, -, i, hi, -⟩ := mem_unionSet.mp hv
    exact absurd hi (he c i)

/-- **The kit at a prefix spine**, total. -/
@[expose] noncomputable def kit (xs : List V) :
    GraphRecKit G.ℓ (unionSet K (G.C'.Is xs) (G.C'.Cr xs)) (Nat × Nat × List V) :=
  G.C'.kitAt G.ok' G.ℓ xs (G.call xs) (G.F xs) (G.st xs) (G.goodAt' xs).1 (G.goodAt' xs).2.1
    (G.goodAt' xs).2.2.1 (G.goodAt' xs).2.2.2

theorem kit_B (xs : List V) : (G.kit xs).B = famMot K (G.F xs) := rfl
theorem kit_st (xs : List V) : (G.kit xs).st = G.st xs := rfl
theorem kit_pred (xs : List V) :
    (G.kit xs).pred = famPred (K := K) (G.C'.Is xs) (G.C'.Cr xs) (G.call xs) := rfl
theorem kit_Dec (xs : List V) :
    (G.kit xs).Dec = famDec (K := K) (G.C'.Is xs) G.C'.injX G.C'.nCt (G.C'.fit xs) := rfl

/-- Recursor `c`'s body at a spine: the motive at the prefix, the indices and the major. -/
@[expose] noncomputable def B (c : Nat) (as : List V) : V :=
  G.mot (as.dropLast.take G.rP) c (as.dropLast.drop G.rP) (as.getLastD pt)

/-! ## 3. The recursor side's reading and the family -/

/-- **The recursor side's reading** (the one row the family asks of the run): at a fitting
recursor spine the prefix is `Good`, the class live, the index spine fits the class's index
telescope and the major lies in the class's former at its parameters and the indices. -/
@[expose] def Split : Prop :=
  ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (G.T c) (ps ++ [x]) →
    G.Good (ps.take G.rP) ∧ G.C.Live (ps.take G.rP) c ∧
    FitsS (G.C.ids (ps.take G.rP) c) (ps.drop G.rP) ∧
    x ∈ˢ appList (M ((G.C.D c).member (G.C.m c)) ((G.C.D c).lps.map (G.C.ψ c)))
      (G.C.ps c (ps.take G.rP) ++ ps.drop G.rP)

variable {G}

theorem split_mem (hS : G.Split) {c : Nat} (hc : c < K) {ps : List V} {x : V}
    (hfit : FitsS (G.T c) (ps ++ [x])) :
    G.C.tupOf c (ps.drop G.rP) ∈ˢ G.C'.Is (ps.take G.rP) c ∧
      x ∈ˢ app (G.C'.Cr (ps.take G.rP) c) (G.C.tupOf c (ps.drop G.rP)) := by
  obtain ⟨hg, hl, his, hx⟩ := hS c hc ps x hfit
  exact TgtClsS.split_of_former G.ok' hc ((G.live'_iff).mpr ⟨hl, hg⟩) his hx

variable (G) in
/-- **The generated family** (`RecFamS`), at the recursor side's reading. -/
@[expose] noncomputable def fam (hS : G.Split) : RecFamS V G.ℓ K (Nat × Nat × List V) nT where
  rP := fun _ => G.rP
  T := G.T
  B := G.B
  Is := G.C'.Is
  Cr := G.C'.Cr
  tupOf := G.C.tupOf
  kit := G.kit
  hrP := G.hrP
  hsplit := fun c hc ps x hfit => split_mem hS hc hfit
  hconcl := fun c hc ps x hfit => by
    obtain ⟨-, hl, his, -⟩ := hS c hc ps x hfit
    show famMot K (G.F _) _ = _
    rw [famMot_tagged hc, F, TgtClsS.projList_tupOf G.ok hc hl his, B]
    simp

/-! ## 4. famKit's premises from the generated rule's rows -/

/-- **`Good` from the generated rows** at a prefix spine: the motive is a family in `univ ℓ`
over the classes' fitting index spines and majors (`hmot`), every `ih` of a decoding calls a
major of the classes (`hcall`), the minor applied to the fields and values of the `ih` binders'
types lands in the motive at the constructed element (`hminor`: the minor premise's type), the
large elimination criterion (`hlic`) and the class induction (`hind`). -/
theorem good_of {xs : List V}
    (hmot : ∀ c, c < K → G.C.Live xs c → ∀ is, FitsS (G.C.ids xs c) is →
      ∀ x, x ∈ˢ app (G.C.Cr xs c) (G.C.tupOf c is) → G.mot xs c is x ∈ˢ (univ G.ℓ : V))
    (hcall : ∀ c, c < K → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is xs c → G.C.fit xs c i j fs → ∀ q ∈ G.ihd xs c j fs, q.t < K ∧
        ∀ bs, FitsS q.tele bs →
          tagged q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet K (G.C.Is xs) (G.C.Cr xs))
    (hminor : ∀ c, c < K → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is xs c → G.C.fit xs c i j fs →
      ∀ hs : List V, hs.length = (G.ihd xs c j fs).length →
      (∀ (l : Nat) (q : GenIhS V) (h : V), (G.ihd xs c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele fun bs => G.F xs q.t (G.C.tupOf q.t (q.is bs)) (q.x bs)) →
      appList (G.mn xs c j) (fs ++ hs) ∈ˢ G.F xs c i (G.C.injX c j fs))
    (hlic : G.ℓ ≠ 0 → ∀ c, c < K → (G.C.D c).w (G.C.ψ c) = 0 → ∀ i, i ∈ˢ G.C.Is xs c →
      ∀ j fs j' fs', G.C.fit xs c i j fs → G.C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : G.C.ClassInd K (G.call xs) xs) : G.Good xs := by
  refine ⟨fun c hc i hi x hx => ?_, fun c hc j hj i fs hi hf g hg => ?_, hlic, hind⟩
  · obtain ⟨hl, is, his, rfl⟩ := TgtClsS.Is_cases hi
    rw [F, TgtClsS.projList_tupOf G.ok hc hl his]
    exact hmot c hc hl is his x hx
  · have hF : ∀ c, c < K → ∀ i, i ∈ˢ G.C.Is xs c → ∀ x, x ∈ˢ app (G.C.Cr xs c) i →
        G.F xs c i x ∈ˢ (univ G.ℓ : V) := fun c hc i hi x hx => by
      obtain ⟨hl, is, his, rfl⟩ := TgtClsS.Is_cases hi
      rw [F, TgtClsS.projList_tupOf G.ok hc hl his]
      exact hmot c hc hl is his x hx
    exact genStepS_mem hF (hcall c hc j hj i fs hi hf) (hminor c hc j hj i fs hi hf) hg

end GenFamS

end ConLeche.Model
