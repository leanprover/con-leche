module

public import ConLeche.Model.Inductives.ClassGen
public import ConLeche.Model.Inductives.GenRec
public import ConLeche.Model.Inductives.TargetClasses

public section

/-!
# The generated recursor family from the class data, on values (task NOTERM, wave B, L5 Gen)

The assembly of a block's generated recursors as ONE `RecFam` (`SetModel/RecFam.lean`) from
the class data (`TgtCls`, `TargetClasses.lean`; member and outside classes, `memberCls` /
`tgtClsOf`) and the generated rule's shape on values (`GenIh`, `genCall`, `genStep`,
`ClassGen.lean`).  It replaces the old route `GenRecAssembly.genIhdAV`/`genCallT` →
`ClassRecKit.graphKitR` → `BlockRecTower.famCandG` → `blockRecAV`:

* `GenFam` — the data: classes `C` (class `c` is recursor `c`'s), the motive universe `ℓ`, the
  common prefix length `rP`, recursor `c`'s value telescope `T c`, and at a prefix spine `xs`
  the motives' values `mot xs c is x`, the minors' values `mn xs c j` and the `ih` data
  `ihd xs c j fs`;
* `GenFam.F`, `call`, `st` — famKit's motive (at an index TUPLE, read back by `projList`),
  calls and step at a prefix spine;
* `GenFam.Good xs` — famKit's premises at `xs` (motive typing, step typing, the large
  elimination criterion, the class induction);
* `GenFam.Split` — the recursor side's reading, the one row the family asks of the run: at a
  fitting recursor spine the prefix is `Good`, the class live, the index spine fits the class's
  index telescope and the major lies in the class's former at its parameters and the indices
  (the major domain's value, the old `GenClsSplit`/`hsplit` reading);
* `GenFam.fam` — the `RecFam` (`hsplit` from `Split` through the clause's `leaf`,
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
theorem TgtCls.projList_tupOf {C : TgtCls V} {M : Name → List Nat → V} {K : Nat}
    (h : C.Ok M K) {c : Nat} (hc : c < K) {xs is : List V} (hl : C.Live xs c)
    (his : FitsS (C.ids xs c) is) : projList (C.nIdx c) (C.tupOf c is) = is := by
  have hlen : is.length = C.nIdx c := his.length_eq
  by_cases hu : C.u c = 0
  · have h0 : TeleIn 0 (C.ids xs c) := by
      have := (h.cl c hc).idxOk _ _ hl.2 _ (h.lt_N hc); rw [← hu]; exact this
    rw [TgtCls.tupOf, hu, ptAt_zero, projList_pt, ← hlen]
    exact (List.eq_replicate_iff.mpr ⟨rfl, TgtCls.eq_pt_of_fitsS_teleIn_zero h0 his⟩).symm
  · rw [TgtCls.tupOf, ptAt_pos hu, projList_mkTower _ _ hlen]

/-! ## 2. The data -/

/-- **The generated family's data on values** (see the module docstring). -/
structure GenFam (V : Type w) [SetTheory V] (M : Name → List Nat → V) (K : Nat)
    (nT : Nat → Nat) where
  /-- the classes, one per recursor -/
  C : TgtCls V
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
  ihd : List V → Nat → Nat → List V → List (GenIh V)

namespace GenFam

variable {M : Name → List Nat → V} {K : Nat} {nT : Nat → Nat} (G : GenFam V M K nT)

/-- famKit's motive at the prefix spine `xs` (at an index tuple, read back). -/
@[expose] noncomputable def F (xs : List V) (c : Nat) (i x : V) : V :=
  G.mot xs c (projList (G.C.nIdx c) i) x

/-- famKit's calls at the prefix spine `xs`: the generated calls. -/
@[expose] def call (xs : List V) : Nat → Nat → List V → V → Prop :=
  genCall (G.ihd xs) G.C.tupOf

/-- famKit's step at the prefix spine `xs`: the generated step. -/
@[expose] noncomputable def st (xs : List V) : Nat × Nat × List V → V → V :=
  genStep (G.mn xs) (G.ihd xs) G.C.tupOf

@[expose] noncomputable def kit (xs : List V) :
    GraphRecKit G.ℓ (unionSet K (G.C.Is xs) (G.C.Cr xs)) (Nat × Nat × List V) where
  Dec := famDec (K := K) (G.C.Is xs) G.C.injX G.C.nCt (G.C.fit xs)
  pred := famPred (K := K) (G.C.Is xs) (G.C.Cr xs) (G.call xs)
  B := famMot K (G.F xs)
  st := G.st xs

/-- Recursor `c`'s body at a spine: the motive at the prefix, the indices and the major. -/
@[expose] noncomputable def B (c : Nat) (as : List V) : V :=
  G.mot (as.dropLast.take G.rP) c (as.dropLast.drop G.rP) (as.getLastD pt)

/-! ## 3. The recursor side's reading and the family -/

/-- **The recursor side's reading** (the one row the family asks of the run): at a fitting
recursor spine the prefix is `Good`, the class live, the index spine fits the class's index
telescope and the major lies in the class's former at its parameters and the indices. -/
@[expose] def Split : Prop :=
  ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (G.T c) (ps ++ [x]) →
    (G.kit (ps.take G.rP)).Sound ∧ G.C.Live (ps.take G.rP) c ∧
    FitsS (G.C.ids (ps.take G.rP) c) (ps.drop G.rP) ∧
    x ∈ˢ appList (M ((G.C.D c).member (G.C.m c)) ((G.C.D c).lps.map (G.C.ψ c)))
      (G.C.ps c (ps.take G.rP) ++ ps.drop G.rP)

variable {G}

theorem split_mem (hS : G.Split) {c : Nat} (hc : c < K) {ps : List V} {x : V}
    (hfit : FitsS (G.T c) (ps ++ [x])) :
    G.C.tupOf c (ps.drop G.rP) ∈ˢ G.C.Is (ps.take G.rP) c ∧
      x ∈ˢ app (G.C.Cr (ps.take G.rP) c) (G.C.tupOf c (ps.drop G.rP)) := by
  have ⟨_, hl, his, hx⟩ := hS c hc ps x hfit
  exact TgtCls.split_of_former G.ok hc hl his hx

variable (G) in
/-- **The generated family** (`RecFam`), at the recursor side's reading. -/
@[expose] noncomputable def fam (hS : G.Split) : RecFam V G.ℓ K (Nat × Nat × List V) nT where
  rP := fun _ => G.rP
  T := G.T
  B := G.B
  Is := G.C.Is
  Cr := G.C.Cr
  tupOf := G.C.tupOf
  kit := G.kit
  sound := fun c hc ps x hfit => (hS c hc ps x hfit).1
  hrP := G.hrP
  hsplit := fun c hc ps x hfit => split_mem hS hc hfit
  hconcl := fun c hc ps x hfit => by
    obtain ⟨-, hl, his, -⟩ := hS c hc ps x hfit
    show famMot K (G.F _) _ = _
    rw [famMot_tagged hc, F, TgtCls.projList_tupOf G.ok hc hl his, B]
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
      (∀ (l : Nat) (q : GenIh V) (h : V), (G.ihd xs c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele fun bs => G.F xs q.t (G.C.tupOf q.t (q.is bs)) (q.x bs)) →
      appList (G.mn xs c j) (fs ++ hs) ∈ˢ G.F xs c i (G.C.injX c j fs))
    (hlic : G.ℓ ≠ 0 → ∀ c, c < K → (G.C.D c).w (G.C.ψ c) = 0 → ∀ i, i ∈ˢ G.C.Is xs c →
      ∀ j fs j' fs', G.C.fit xs c i j fs → G.C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : G.C.ClassInd K (G.call xs) xs) : (G.kit xs).Sound := by
  have hF : ∀ c, c < K → ∀ i, i ∈ˢ G.C.Is xs c → ∀ x, x ∈ˢ app (G.C.Cr xs c) i →
      G.F xs c i x ∈ˢ (univ G.ℓ : V) := fun c hc i hi x hx => by
    obtain ⟨hl, is, his, rfl⟩ := TgtCls.Is_cases hi
    rw [F, TgtCls.projList_tupOf G.ok hc hl his]
    exact hmot c hc hl is his x hx
  refine ⟨fun _ _ _ _ => sep_subset, ?_, ?_, TgtCls.huniq G.ok hF hlic, hind⟩
  · intro u hu
    obtain ⟨c, hc, i, hi, x, hx, rfl⟩ := mem_unionSet.mp hu
    change famMot K (G.F xs) (tagged c i x) ∈ˢ (univ G.ℓ : V)
    rw [famMot_tagged hc]
    exact hF c hc i hi x hx
  · intro u _ e he g hg
    have ⟨c, j, fs⟩ := e
    obtain ⟨hc, hj, i, hi, hfit, rfl⟩ := he
    change G.st xs (c, j, fs) g ∈ˢ famMot K (G.F xs) (tagged c i (G.C.injX c j fs))
    rw [famMot_tagged hc]
    exact genStepS_mem hF (hcall c hc j hj i fs hi hfit) (hminor c hc j hj i fs hi hfit) hg

end GenFam

end ConLeche.Model
