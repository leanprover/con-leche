module

public import ConLeche.Unique.Read
import ConLeche.Verify.Inductives.ClassGenReadFacts

public section

/-!
# The generated recursors as a presented eliminator (task #643)

At a parameter tuple `ps`, the shared prefix of the generated recursors presents the algebra of
carriers `rX` (each class's former applied to its parameters and indices) as a `Pres`
(`readPres`): index telescopes, declared field telescopes, constructor values, result indices
and `genIhd`'s `ih` data, all read at the prefix spine `xs0` whose slots are filler — the
slots are not read (`Read.lean`).  Classes are numbered as the generator numbers them; the
`ClassRead` that gives every class its own recursor (`idRd`) is the one the reading uses.

`readElim`: given recursor values `Rv t` in the generated types, the generated rules'
equations (`hι`, on values) and the run's layout facts, `readPres` is a presented eliminator at
the elimination level.  The prefix spine for a motive family `Fv` and minors `mv` is
`prefixOf` (the parameters, then each slot's value); it fits the prefix slot by slot
(`prefixOf_fits`).
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor ClassSlot
  classGenRule closeTelescope ScB ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The layout -/

/-- Every class its own recursor. -/
@[expose] def idRd (g : ClassGen) : ClassRead := ⟨g.slots, List.range g.slots.length⟩

theorem genClsOf_idRd {g : ClassGen} {t : Nat} (h : t < g.slots.length) :
    genClsOf (idRd g) t = t := by
  simp [genClsOf, idRd, h]

theorem genRecIdx_idRd {g : ClassGen} {t : Nat} (h : t < g.slots.length) :
    genRecIdx (idRd g) t = t := by
  unfold genRecIdx idRd
  simp only [List.length_range]
  have : (List.range g.slots.length).find? (fun r => (List.range g.slots.length).getD r 0 == t)
      = some t := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [h], t, by simp [h], by simp, fun i hi => ?_⟩
    simp [List.getD_eq_getElem?_getD, show i < g.slots.length by omega]
    omega
  rw [this]; rfl

/-- Class `t`'s `j`-th constructor. -/
@[expose] def ctorAt (g : ClassGen) (t j : Nat) : ClassCtor := genCtorAt g (idRd g) t j

/-- A constructor's declared result, opened at the rule prefix. -/
@[expose] def ctorRes (g : ClassGen) (x : ClassCtor) : Expr :=
  ((ConLeche.openPisAtFvars x.nF x.tyD g.pre.length).map (·.2)).getD default

/-- Class `t`'s index telescope, as a term over the parameters. -/
@[expose] def clsTy (g : ClassGen) (t : Nat) : Expr :=
  (ConLeche.instPisWith (g.cls.getD t default).ds (g.formerTys.getD t default)).getD default

/-- The filler prefix spine: the parameters, then `empty` at every slot. -/
@[expose] noncomputable def xs0 (g : ClassGen) (ps : List V) : List V := ps ++ List.replicate g.slots.length empty

/-- Class `t`'s carrier at the indices `is`: its former at its parameters and `is`. -/
@[expose] noncomputable def rX (M : Name → List Nat → V) (φ : Name → Nat) (g : ClassGen)
    (ps : List V) (t : Nat) (is : List V) : V :=
  appList (M (g.cls.getD t default).ind ((g.cls.getD t default).lvls.map (Level.eval φ)))
    ((g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 ps) ρ₀) ++ is)

/-- **The presentation read off the generated prefix** at the parameters `ps`. -/
@[expose] noncomputable def readPres (M : Name → List Nat → V) (φ : Name → Nat) (g : ClassGen)
    (ps : List V) (G : Sig V) (A : Alg G) : Pres G A where
  nI t := (g.cls.getD t default).nIdx
  IT t := evalTele M φ (setFs σ₀ 0 ps) _ ρ₀ (clsTy g t)
  nF t j := (ctorAt g t j).nF
  FT t j := evalTele M φ (setFs σ₀ 0 ps) _ ρ₀ (ctorAt g t j).tyD
  cv t j := appList (M (ctorAt g t j).cv.name ((g.cls.getD t default).lvls.map (Level.eval φ)))
    ((g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 ps) ρ₀))
  resv t j fs := ((ctorRes g (ctorAt g t j)).getAppArgs.drop (g.cls.getD t default).nPc).map
    (eval M φ (setFs σ₀ 0 (xs0 g ps ++ fs)) ρ₀)
  ihd t j fs := genIhd M φ g (idRd g) (xs0 g ps) t j fs


/-! ## The run's layout facts -/

/-- **The generator's layout, as the reading needs it** (discharged from the run): `G`'s
classes are the generator's, each with a motive slot; every slot belongs to a class of `G`;
constructors are found by their names; every constructor has a minor slot and a generated
rule. -/
structure Layout (g : ClassGen) (G : Sig V) (recOf : Nat → Option Name) (rlvls : List Level) :
    Prop where
  hg : ClassGenScoped g
  hK : G.K = g.cls.length
  mot : ∀ t, t < G.K → ∃ s, ClassRead.motiveSlot ⟨g.slots, []⟩ t = some s
  slotM : ∀ (s : Nat) (key : ConLeche.ClassKey), g.slots[s]? = some (ClassSlot.motive key) → ClassGen.motiveCount g.slots s < G.K
  slotm : ∀ (s cls : Nat) (C : Name) (ihs : List (Nat × Nat)), g.slots[s]? = some (ClassSlot.minor cls C ihs) →
    cls < G.K ∧ ∃ j, j < G.nC cls ∧ (ctorAt g cls j).cv.name = C
  nC : ∀ t, t < G.K → G.nC t = (g.ctors.getD t []).length
  idx : ∀ t, t < G.K → ∀ j, j < G.nC t →
    (g.ctors.getD t []).findIdx (·.cv.name == (ctorAt g t j).cv.name) = j
  find : ∀ t, t < G.K → ∀ j, j < G.nC t →
    (g.ctors.getD t []).find? (·.cv.name == (ctorAt g t j).cv.name) = some (ctorAt g t j)
  minS : ∀ t, t < G.K → ∀ j, j < G.nC t →
    ∃ (s : Nat) (ihs : List (Nat × Nat)), g.slots[s]? = some (ClassSlot.minor t (ctorAt g t j).cv.name ihs)
  rule : ∀ t, t < G.K → ∀ j, j < G.nC t →
    ∃ rhs, classGenRule g recOf rlvls t (ctorAt g t j) = some rhs

theorem motiveCount_le (slots : List ClassSlot) (s : Nat) : ClassGen.motiveCount slots s ≤ s := by
  unfold ClassGen.motiveCount
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

namespace Layout

variable {g : ClassGen} {G : Sig V} {recOf : Nat → Option Name} {rlvls : List Level}
  (L : Layout g G recOf rlvls)
include L

omit [SetTheory V] in
theorem lt_slots {t : Nat} (ht : t < G.K) : t < g.slots.length := by
  obtain ⟨s, hs⟩ := L.mot t ht
  have h1 := (ConLeche.motiveSlot_count hs).1
  have h2 : s < g.slots.length := ClassRead.motiveSlot_lt hs
  have := motiveCount_le g.slots s
  omega

omit [SetTheory V] in
theorem ctorAt_mem {t j : Nat} (ht : t < G.K) (hj : j < G.nC t) :
    ctorAt g t j ∈ g.ctors.getD t [] := by
  have hl := L.nC t ht
  unfold ctorAt genCtorAt
  rw [genClsOf_idRd (L.lt_slots ht)]
  generalize g.ctors.getD t [] = l at hl ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

omit [SetTheory V] in
/-- A recursive field's class has a motive slot, hence is a class of `G`. -/
theorem rec_lt {t j : Nat} (ht : t < G.K) (hj : j < G.nC t) {q : Nat × Nat × Nat}
    (hq : q ∈ (ctorAt g t j).recs) : q.2.1 < G.K := by
  obtain ⟨s, ihs, hs⟩ := L.minS t ht j hj
  obtain ⟨-, hord⟩ := L.hg.order s t _ ihs hs
  unfold ClassCtor.recs at hq
  obtain ⟨hlt, hk⟩ := ConLeche.ClassGen.recs_mem hq
  have hmem : ClassField.recursive q.2.1 q.2.2 ∈ (ctorAt g t j).kinds := by
    rw [List.getD_eq_getElem?_getD] at hk
    cases hx : (ctorAt g t j).kinds[q.1]? with
    | none => rw [hx] at hk; exact nomatch hk
    | some k => rw [hx] at hk; simp only [Option.getD_some] at hk; subst hk
                exact List.mem_of_getElem? hx
  obtain ⟨s', -, hs'⟩ := hord _ (L.ctorAt_mem ht hj) rfl _ _ hmem
  obtain ⟨hc, key, hkey⟩ := ConLeche.motiveSlot_count hs'
  rw [← hc]
  exact L.slotM s' key hkey

/-- `genIhd`'s callee classes are classes of `G`, numbered as themselves. -/
theorem ihd_t {M : Name → List Nat → V} {φ : Name → Nat} {xs fs : List V} {t j : Nat}
    (ht : t < G.K) (hj : j < G.nC t) {q : GenIh V}
    (hq : q ∈ genIhd M φ g (idRd g) xs t j fs) :
    q.t < G.K ∧ genClsOf (idRd g) q.t = q.t := by
  unfold genIhd at hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  have h := L.rec_lt ht hj hq'
  have hs := L.lt_slots h
  dsimp only
  rw [genRecIdx_idRd hs, genClsOf_idRd hs]
  exact ⟨h, rfl⟩

end Layout

/-! ## Prefix spines -/

/-- A slot's value for the motives `Fv` and minors `mv`. -/
@[expose] noncomputable def slotVal (g : ClassGen) (Fv : Nat → V) (mv : Nat → Nat → V)
    (s : Nat) : V :=
  match g.slots.getD s default with
  | .motive _ => Fv (ClassGen.motiveCount g.slots s)
  | .minor cls C _ => mv cls ((g.ctors.getD cls []).findIdx (·.cv.name == C))

/-- The prefix spine: the parameters, then the slots' values. -/
@[expose] noncomputable def prefixOf (g : ClassGen) (ps : List V) (Fv : Nat → V)
    (mv : Nat → Nat → V) : List V :=
  ps ++ (List.range g.slots.length).map (slotVal g Fv mv)

/-- Two spines with the same first `n₁` entries and the same length `n₂`, extended by the same
fields, agree off `[n₁, n₂)`. -/
theorem agreeOff_spine {σ : Nat → V} {n₁ n₂ : Nat} {xs xs' : List V} (fs : List V) (h12 : n₁ ≤ n₂)
    (hl : xs.length = n₂) (hl' : xs'.length = n₂) (h : xs.take n₁ = xs'.take n₁) :
    AgreeOff n₁ n₂ (setFs σ 0 (xs ++ fs)) (setFs σ 0 (xs' ++ fs)) := by
  intro l hlr
  rw [setFs_append, setFs_append, Nat.zero_add, Nat.zero_add, hl, hl']
  rcases hlr with hlr | hlr
  · rcases Nat.lt_or_ge l n₂ with h2 | h2
    · rw [setFs_lt fs h2, setFs_lt fs h2]
      have e1 := congrArg (·[l]?) h
      simp only [List.getElem?_take, show l < n₁ from hlr, ite_true] at e1
      have a1 := setFs_at xs (σ := σ) (i := 0) (k := l) (by omega)
      have a2 := setFs_at xs' (σ := σ) (i := 0) (k := l) (by omega)
      rw [Nat.zero_add] at a1 a2
      rw [a1, a2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e1]
    · omega
  · rcases Nat.lt_or_ge (l - n₂) fs.length with h2 | h2
    · have a1 := setFs_at fs (σ := setFs σ 0 xs) (i := n₂) (k := l - n₂) h2
      have a2 := setFs_at fs (σ := setFs σ 0 xs') (i := n₂) (k := l - n₂) h2
      rw [show n₂ + (l - n₂) = l by omega] at a1 a2
      rw [a1, a2]
    · rw [setFs_ge fs (by omega), setFs_ge fs (by omega), setFs_ge xs (by omega),
        setFs_ge xs' (by omega)]

end ConLeche.Unique

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor ClassSlot
  classGenRule closeTelescope ScB ρ₀ σ₀)

variable {V : Type u} [SetTheory V]

/-! ## The prefix spine's entries -/

section Prefix

variable {g : ClassGen} {ps : List V} {Fv : Nat → V} {mv : Nat → Nat → V}

omit [SetTheory V] in
theorem setFs_take_agree {σ : Nat → V} {n : Nat} {xs : List V} (h : (xs.take n).length = n) :
    ∀ l, l < n → setFs σ 0 xs l = setFs σ 0 (xs.take n) l := by
  intro l hl
  have e : setFs σ 0 xs = setFs σ 0 (xs.take n ++ xs.drop n) := by rw [List.take_append_drop]
  rw [e, setFs_append, Nat.zero_add, h, setFs_lt _ hl]

omit [SetTheory V] in
theorem prefixOf_length (hps : ps.length = g.nP)
    (hpl : g.pre.length = g.nP + g.slots.length) :
    (prefixOf g ps Fv mv).length = g.pre.length := by
  simp [prefixOf, hps, hpl]

theorem xs0_length (hps : ps.length = g.nP) (hpl : g.pre.length = g.nP + g.slots.length) :
    (xs0 g ps).length = g.pre.length := by
  simp [xs0, hps, hpl]

omit [SetTheory V] in
theorem prefixOf_take (hps : ps.length = g.nP) : (prefixOf g ps Fv mv).take g.nP = ps := by
  rw [prefixOf, List.take_left' hps]

theorem xs0_take (hps : ps.length = g.nP) : (xs0 g ps).take g.nP = ps := by
  rw [xs0, List.take_left' hps]

theorem prefixOf_slot (hps : ps.length = g.nP) {s : Nat} (hs : s < g.slots.length) :
    (prefixOf g ps Fv mv).getD (g.nP + s) empty = slotVal g Fv mv s := by
  rw [prefixOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hps, hs]

variable {G : Sig V} {recOf : Nat → Option Name} {rlvls : List Level}

omit [SetTheory V] in
theorem getD_find_range {p : Nat → Bool} {n : Nat} {P : Nat → Prop}
    (h : ∃ s, s < n ∧ p s = true) (hP : ∀ s, s < n → p s = true → P s) :
    P (((List.range n).find? p).getD 0) := by
  obtain ⟨s0, hs0, hp0⟩ := h
  obtain ⟨s, hfs⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨s0, List.mem_range.mpr hs0, hp0⟩)
  rw [hfs, Option.getD_some]
  exact hP s (List.mem_range.mp (List.mem_of_find?_eq_some hfs)) (List.find?_some hfs)

theorem prefixOf_mot (L : Layout g G recOf rlvls) (hps : ps.length = g.nP) {t : Nat}
    (ht : t < G.K) : (prefixOf g ps Fv mv).getD (genMotPos g t) empty = Fv t := by
  obtain ⟨s, hs⟩ := L.mot t ht
  obtain ⟨hc, key, hkey⟩ := ConLeche.motiveSlot_count hs
  have hsl : s < g.slots.length := ClassRead.motiveSlot_lt hs
  rw [genMotPos, hs, Option.getD_some, prefixOf_slot hps hsl, slotVal,
    List.getD_eq_getElem?_getD, hkey, Option.getD_some]
  simp only [hc]

theorem prefixOf_minor (L : Layout g G recOf rlvls) (hps : ps.length = g.nP) {t j : Nat}
    (ht : t < G.K) (hj : j < G.nC t) :
    (prefixOf g ps Fv mv).getD (g.nP + genMinorSlot g (idRd g) t j) empty = mv t j := by
  obtain ⟨s0, ihs0, hs0⟩ := L.minS t ht j hj
  have hts := L.lt_slots ht
  have hs0l : s0 < g.slots.length := (List.getElem?_eq_some_iff.mp hs0).1
  unfold genMinorSlot
  refine getD_find_range (P := fun s => (prefixOf g ps Fv mv).getD (g.nP + s) empty = mv t j)
    ⟨s0, hs0l, ?_⟩ fun s hsl hp => ?_
  · simp [List.getD_eq_getElem?_getD, hs0, genClsOf_idRd hts, ctorAt]
  · rw [prefixOf_slot hps hsl, slotVal]
    revert hp
    cases hk : g.slots.getD s default with
    | motive _ => simp
    | minor c' C _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, genClsOf_idRd hts]
      rintro ⟨rfl, rfl⟩
      rw [← ctorAt, L.idx c' ht j hj]

end Prefix

end ConLeche.Unique
