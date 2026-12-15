module

public import ConLeche.Model.Inductives.GenRec
public import ConLeche.Model.Inductives.TargetClasses

public section

/-!
# The generated recursor family from the class data, on values (task NOTERM, wave B, L5 Gen)

* `GenFam` — the data: classes `C` (class `c` is recursor `c`'s), the motive universe `ℓ`, the
  common prefix length `rP`, recursor `c`'s value telescope `T c`, and at a prefix spine `xs`
  the motives' values `mot xs c is x`, the minors' values `mn xs c j` and the `ih` data
  `ihd xs c j fs`;
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (InTup IsTy_of_mem_univ univ_zero eq_pt_of_mem_univZero)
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

inductive Eval (xs : List V) : Nat → V → V → V → Prop
  | ctor {c j : Nat} {i x : V} {fs : List V} {f : GenIh V → List V → V} :
    c < K → i ∈ˢ G.C.Is xs c → G.C.fit xs c i j fs → x = G.C.injX c j fs →
    (∀ q ∈ G.ihd xs c j fs, ∀ bs, FitsS q.tele bs →
      Eval xs q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) (f q bs)) →
    Eval xs c i x (appList (G.mn xs c j) (fs ++ (G.ihd xs c j fs).map fun q =>
      lamTele q.tele (f q)))

structure Result (xs : List V) (c : Nat) (i x : V) : Prop where
  ex : ∃ v, G.Eval xs c i x v
  unique : ∀ {v w}, G.Eval xs c i x v → G.Eval xs c i x w → v = w
  mem : ∀ {v}, G.Eval xs c i x v → v ∈ˢ G.F xs c i x
  ty : G.F xs c i x ∈ˢ (univ G.ℓ : V)

/-- Recursor `c`'s body at a spine: the motive at the prefix, the indices and the major. -/
@[expose] noncomputable def B (c : Nat) (as : List V) : V :=
  G.mot (as.dropLast.take G.rP) c (as.dropLast.drop G.rP) (as.getLastD pt)

/-! ## 3. The recursor side's reading and the family -/

/-- **The recursor side's reading** (the one row the family asks of the run): at a fitting
recursor spine the prefix is `Good`, the class live, the index spine fits the class's index
telescope and the major lies in the class's former at its parameters and the indices. -/
@[expose] def Split : Prop :=
  ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (G.T c) (ps ++ [x]) →
    G.Result (ps.take G.rP) c (G.C.tupOf c (ps.drop G.rP)) x ∧ G.C.Live (ps.take G.rP) c ∧
    FitsS (G.C.ids (ps.take G.rP) c) (ps.drop G.rP) ∧
    x ∈ˢ appList (M ((G.C.D c).member (G.C.m c)) ((G.C.D c).lps.map (G.C.ψ c)))
      (G.C.ps c (ps.take G.rP) ++ ps.drop G.rP)

variable {G}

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
          InTup K (G.C.Is xs) (G.C.Cr xs) (q.t, G.C.tupOf q.t (q.is bs), q.x bs))
    (hminor : ∀ c, c < K → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is xs c → G.C.fit xs c i j fs →
      ∀ hs : List V, hs.length = (G.ihd xs c j fs).length →
      (∀ (l : Nat) (q : GenIh V) (h : V), (G.ihd xs c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele fun bs => G.F xs q.t (G.C.tupOf q.t (q.is bs)) (q.x bs)) →
      appList (G.mn xs c j) (fs ++ hs) ∈ˢ G.F xs c i (G.C.injX c j fs))
    (hlic : G.ℓ ≠ 0 → ∀ c, c < K → (G.C.D c).w (G.C.ψ c) = 0 → ∀ i, i ∈ˢ G.C.Is xs c →
      ∀ j fs j' fs', G.C.fit xs c i j fs → G.C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : G.C.ClassInd K (G.ihd xs) xs) :
    ∀ c, c < K → ∀ i, i ∈ˢ G.C.Is xs c → ∀ x, x ∈ˢ app (G.C.Cr xs c) i →
      G.Result xs c i x := by
  have hF : ∀ c, c < K → ∀ i, i ∈ˢ G.C.Is xs c → ∀ x, x ∈ˢ app (G.C.Cr xs c) i →
      G.F xs c i x ∈ˢ (univ G.ℓ : V) := fun c hc i hi x hx => by
    obtain ⟨hl, is, his, rfl⟩ := TgtCls.Is_cases hi
    rw [F, TgtCls.projList_tupOf G.ok hc hl his]
    exact hmot c hc hl is his x hx
  have mem : ∀ {c i x v}, G.Eval xs c i x v → v ∈ˢ G.F xs c i x := by
    intro c i x v h
    induction h with
    | @ctor c j i x fs f hc hi hf he _ ih =>
      subst x
      refine hminor c hc j hf.1 i fs hi hf _ (List.length_map _) fun l q h hq hh => ?_
      rw [List.getElem?_map, hq, Option.map_some, Option.some.injEq] at hh
      subst h
      have hq' := List.mem_of_getElem? hq
      refine lamTele_mem _ (ih q hq') fun bs hbs => ?_
      have ⟨ht, hi', hx⟩ := (hcall c hc j hf.1 i fs hi hf q hq').2 bs hbs
      exact IsTy_of_mem_univ (hF _ ht _ hi' _ hx)
  refine hind (G.Result xs) ?_
  intro c hc i hi j fs hf ih
  have hty := hF c hc i hi _ (TgtCls.inj_mem G.ok hc hi hf)
  refine ⟨?_, ?_, mem, hty⟩
  · classical
    let f := fun (q : GenIh V) (bs : List V) =>
      if h : q ∈ G.ihd xs c j fs ∧ FitsS q.tele bs then
        (ih q h.1 bs h.2 ((hcall c hc j hf.1 i fs hi hf q h.1).2 bs h.2)).ex.choose
      else pt
    refine ⟨_, .ctor (f := f) hc hi hf rfl fun q hq bs hbs => ?_⟩
    dsimp only [f]
    rw [dite_eq_left (And.intro hq hbs)]
    exact Exists.choose_spec _
  intro v w hv hw
  by_cases hℓ : G.ℓ = 0
  · rw [hℓ, univ_zero] at hty
    exact (eq_pt_of_mem_univZero hty (mem hv)).trans (eq_pt_of_mem_univZero hty (mem hw)).symm
  have inj : ∀ j' fs', G.C.fit xs c i j' fs' → G.C.injX c j fs = G.C.injX c j' fs' →
      j = j' ∧ fs = fs' := by
    intro j' fs' hf' he
    by_cases h : (G.C.D c).w (G.C.ψ c) = 0
    · exact hlic hℓ c hc h i hi j fs j' fs' hf hf'
    exact (G.ok.cl c hc).mkInj _ h _ (G.ok.lt_N hc) j fs j' fs' hf.1 hf'.1
      hf.2.1.length_eq hf'.2.1.length_eq he
  cases hv with
  | ctor _ _ hf₁ e₁ h₁ =>
    cases hw with
    | ctor _ _ hf₂ e₂ h₂ =>
      obtain ⟨rfl, rfl⟩ := inj _ _ hf₁ e₁
      obtain ⟨rfl, rfl⟩ := inj _ _ hf₂ e₂
      congr 2
      refine List.map_congr_left fun q hq => lamTele_congr _ fun bs hbs => ?_
      exact (ih q hq bs hbs ((hcall c hc _ hf.1 i fs hi hf q hq).2 bs hbs)).unique
        (h₁ q hq bs hbs) (h₂ q hq bs hbs)

@[expose] noncomputable def leaf (G : GenFam V M K nT) (s : G.Split) (c : Nat) : V :=
  open Classical in
  lamTele (G.T c) fun as =>
    if h : c < K ∧ FitsS (G.T c) (as.dropLast ++ [as.getLastD pt]) then
      (s c h.1 _ _ h.2).1.ex.choose
    else pt

theorem leaf_mem (s : G.Split) {c : Nat} (hc : c < K) :
    G.leaf s c ∈ˢ piTele (G.T c) (G.B c) := by
  have body : ∀ as, FitsS (G.T c) as →
      appList (G.leaf s c) as ∈ˢ G.B c as ∧ IsTy (G.B c as) := by
    intro as hf
    have h := hf.eq_dropLast
    rw [leaf, appList_lamTele _ hf]
    have hf' := h ▸ hf
    rw [dite_eq_left (And.intro hc hf')]
    have ⟨r, hl, his, _⟩ := s c hc _ _ hf'
    have hm := r.mem r.ex.choose_spec
    have ht := r.ty
    rw [F, TgtCls.projList_tupOf G.ok hc hl his] at hm ht
    exact ⟨hm, IsTy_of_mem_univ ht⟩
  refine lamTele_mem _ (fun as hf => ?_) fun as hf => (body as hf).2
  have hm := (body as hf).1
  rw [leaf, appList_lamTele _ hf] at hm
  exact hm

theorem leaf_eval (s : G.Split) {c : Nat} (hc : c < K) {xs is : List V} {x : V}
    (hl : xs.length = G.rP) (hf : FitsS (G.T c) (xs ++ is ++ [x])) :
    G.Eval xs c (G.C.tupOf c is) x (appList (G.leaf s c) (xs ++ is ++ [x])) := by
  rw [leaf, appList_lamTele _ hf]
  split
  · rename_i hp
    have he := (s c hc _ _ hp.2).1.ex.choose_spec
    generalize (s c hc _ _ hp.2).1.ex.choose = v at he ⊢
    rw [List.dropLast_concat, List.getLastD_concat, List.take_left' hl, List.drop_left' hl] at he
    exact he
  · rename_i hp
    exact absurd ⟨hc, by rw [List.dropLast_concat, List.getLastD_concat]; exact hf⟩ hp

theorem leaf_iota (s : G.Split) {c j : Nat} (hc : c < K) {xs is fs : List V} {x : V}
    (hl : xs.length = G.rP) (hf : FitsS (G.T c) (xs ++ is ++ [x]))
    (hi : G.C.tupOf c is ∈ˢ G.C.Is xs c) (hd : G.C.fit xs c (G.C.tupOf c is) j fs)
    (he : x = G.C.injX c j fs)
    (calls : ∀ q ∈ G.ihd xs c j fs, q.t < K ∧
      ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (xs ++ q.is bs ++ [q.x bs])) :
    appList (G.leaf s c) (xs ++ is ++ [x]) =
      appList (G.mn xs c j) (fs ++ (G.ihd xs c j fs).map fun q =>
        lamTele q.tele fun bs => appList (G.leaf s q.t) (xs ++ q.is bs ++ [q.x bs])) := by
  have r := (s c hc _ _ hf).1
  rw [List.take_left' hl, List.drop_left' hl] at r
  exact r.unique (leaf_eval s hc hl hf) (.ctor (f := fun q bs =>
    appList (G.leaf s q.t) (xs ++ q.is bs ++ [q.x bs])) hc hi hd he
      fun q hq bs hbs => leaf_eval s (calls q hq).1 hl ((calls q hq).2 bs hbs))

end GenFam

end ConLeche.Model
