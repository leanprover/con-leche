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

/-- Constructor `j` of class `t` is the class's list entry. -/
theorem ctorAt_getElem? {g : ClassGen} {t j : Nat} (hts : t < g.slots.length)
    (hj : j < (g.ctors.getD t []).length) :
    (g.ctors.getD t [])[j]? = some (ctorAt g t j) := by
  unfold ctorAt genCtorAt
  rw [genClsOf_idRd hts, List.getD_eq_getElem?_getD (l := g.ctors.getD t []) (i := j),
    List.getElem?_eq_getElem hj]
  rfl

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


/-! ## The slots' domains are the presentation's motive and minor types -/

section Slots

variable {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen} {ps : List V}
  {G : Sig V} {A : Alg G} {recOf : Nat → Option Name} {rlvls : List Level}

/-- A class's index-domain term reads only the parameters. -/
theorem clsTy_scoped (hg : ClassGenScoped g) {t : Nat} (ht : t < g.cls.length) {ty : Expr}
    (hty : ConLeche.instPisWith (g.cls.getD t default).ds (g.formerTys.getD t default) = some ty) :
    clsTy g t = ty ∧ Expr.fvarsBelow g.nP ty := by
  refine ⟨by unfold clsTy; rw [hty]; rfl, ?_⟩
  exact (ScB.of_instPisWith hty ((hg.former t ht).mono (Nat.zero_le _)) (hg.ds t)).1.fvarsBelow

/-- **A motive slot's domain is the presentation's motive type.** -/
theorem eval_motSlot (L : Layout g G recOf rlvls)
    (hX : ∀ t is, A.X t is = rX M φ g ps t is) {xs : List V}
    (hσ : ∀ l, l < g.nP → setFs σ₀ 0 xs l = setFs σ₀ 0 ps l)
    {s : Nat} {key : ConLeche.ClassKey} (hs : g.slots[s]? = some (.motive key)) :
    eval M φ (setFs σ₀ 0 xs) ρ₀ (g.pre.getD (g.nP + s) default) =
      (readPres M φ g ps G A).motTy (Level.eval φ g.elim) (ClassGen.motiveCount g.slots s) := by
  obtain ⟨T, hT, hpre⟩ := ConLeche.ClassGen.prefixBinders_motive L.hg hs
  have hc : ClassGen.motiveCount g.slots s < g.cls.length := L.hK ▸ L.slotM s key hs
  obtain ⟨ty, hty, he⟩ := eval_motiveTy (M := M) (φ := φ) L.hg hc (Nat.le_add_right _ _) hT
    (setFs σ₀ 0 xs) ρ₀
  obtain ⟨hcl, hb⟩ := clsTy_scoped L.hg hc hty
  rw [List.getD_eq_getElem?_getD, hpre, Option.getD_some, he]
  unfold Pres.motTy Pres.motTele
  rw [piTele_append]
  simp only [readPres, hcl, evalTele_congr_σ hσ _ ρ₀ hb]
  refine piTele_congr _ fun is _ => ?_
  rw [piTele_cons, hX]
  unfold rX
  rw [List.map_congr_left fun a ha => eval_congr_σ hσ ρ₀
    ((L.hg.ds _ a ha).1.fvarsBelow)]
  rfl


/-- **A minor slot's domain is the presentation's minor type**, at a prefix spine whose motive
slots hold `Fv`. -/
theorem eval_minSlot (L : Layout g G recOf rlvls) (hps : ps.length = g.nP) {xs : List V}
    (hxl : xs.length = g.pre.length) (htake : xs.take g.nP = ps) {Fv : Nat → V}
    (hFv : ∀ t, t < G.K → xs.getD (genMotPos g t) empty = Fv t)
    {s cls : Nat} {C : Name} {ihs : List (Nat × Nat)}
    (hs : g.slots[s]? = some (.minor cls C ihs)) {j : Nat} (hj : j < G.nC cls)
    (hC : (ctorAt g cls j).cv.name = C) :
    eval M φ (setFs σ₀ 0 xs) ρ₀ (g.pre.getD (g.nP + s) default) =
      (readPres M φ g ps G A).minTy Fv cls j := by
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped L.hg L.hg.pre).1
  have hcls := (L.slotm s cls C ihs hs).1
  have hcs := L.lt_slots hcls
  have hfind := L.find cls hcls j hj
  rw [hC] at hfind
  obtain ⟨rhs, hrule⟩ := L.rule cls hcls j hj
  obtain ⟨-, fvs, res, -, -, -, -, hop, -⟩ := classGenRule_spec hrule
  have hx := L.ctorAt_mem hcls hj
  have hrt : ∀ q ∈ (ctorAt g cls j).recs, genClsOf (idRd g) (genRecIdx (idRd g) q.2.1) = q.2.1 :=
    fun q hq => by
      have := L.lt_slots (L.rec_lt hcls hj hq)
      rw [genRecIdx_idRd this, genClsOf_idRd this]
  have hxe : genCtorAt g (idRd g) cls j = ctorAt g cls j := rfl
  rw [eval_minorSlot L.hg hs hxe hx hC hfind hrule hrt hop hxl]
  have hσ : ∀ l, l < g.nP → setFs σ₀ 0 xs l = setFs σ₀ 0 ps l := by
    rw [← htake]; exact setFs_take_agree (by simp [hxl]; omega)
  have hag : ∀ fs : List V, AgreeOff g.nP g.pre.length (setFs σ₀ 0 (xs ++ fs))
      (setFs σ₀ 0 (xs0 g ps ++ fs)) := fun fs =>
    agreeOff_spine fs (by omega) hxl (xs0_length hps hpl) (htake.trans (xs0_take hps).symm)
  unfold Pres.minTy Pres.ihTys
  simp only [readPres]
  rw [evalTele_congr_σ hσ _ ρ₀ (L.hg.tyD cls _ hx).1.fvarsBelow]
  refine piTele_congr _ fun fs _ => ?_
  have hx' : genCtorAt g (idRd g) cls j ∈ g.ctors.getD (genClsOf (idRd g) cls) [] := by
    rw [genClsOf_idRd hcs]; exact hx
  rw [genIhd_congr_xs L.hg hx' (hag fs)]
  have hmap : (genIhd M φ g (idRd g) (xs0 g ps) cls j fs).map (fun q => piTele q.tele fun bs =>
        appList (xs.getD (genMotPos g (genClsOf (idRd g) q.t)) empty) (q.is bs ++ [q.x bs])) =
      (genIhd M φ g (idRd g) (xs0 g ps) cls j fs).map (fun q => piTele q.tele fun bs =>
        appList (Fv q.t) (q.is bs ++ [q.x bs])) := by
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨h1, h2⟩ := L.ihd_t hcls hj hq
    rw [h2, hFv _ h1]
  rw [hmap]
  refine piTele_congr _ fun hv _ => ?_
  have hres : ctorRes g (ctorAt g cls j) = res := by unfold ctorRes; rw [hop]; rfl
  have hresA : Avoid g.nP g.pre.length res :=
    (Avoid.openPisAtFvars _ hop (Nat.le_refl _)
      (Avoid.of_fvarsBelow (L.hg.tyD cls _ hx).1.fvarsBelow)).2
  rw [hFv cls hcls, hres, List.map_congr_left fun a ha => eval_congr_avoid (M := M) (φ := φ)
    (hag fs) ρ₀ (Avoid.getAppArgs res hresA a (List.mem_of_mem_drop ha))]
  rw [appList_append (M _ _), List.map_congr_left fun a ha => eval_congr_σ (M := M) (φ := φ) hσ ρ₀
    ((L.hg.ds _ a ha).1.fvarsBelow)]


/-- **The prefix spine fits the generated prefix**: the parameters fit theirs, each motive
value lies in its motive type, each minor value in its minor type. -/
theorem prefixOf_fits (L : Layout g G recOf rlvls) (hps : ps.length = g.nP)
    (hpar : ∀ k, k < g.nP → ps.getD k empty ∈ˢ eval M φ (setFs σ₀ 0 ps) ρ₀ (g.pre.getD k default))
    (hX : ∀ t is, A.X t is = rX M φ g ps t is) {Fv : Nat → V} {mv : Nat → Nat → V}
    (hFv : ∀ t, t < G.K → Fv t ∈ˢ (readPres M φ g ps G A).motTy (Level.eval φ g.elim) t)
    (hmv : ∀ t j, t < G.K → j < G.nC t → mv t j ∈ˢ (readPres M φ g ps G A).minTy Fv t j) :
    FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) (prefixOf g ps Fv mv) := by
  obtain ⟨hpl, hpre⟩ := ConLeche.ClassGen.prefixBinders_scoped L.hg L.hg.pre
  have hxl := prefixOf_length (Fv := Fv) (mv := mv) hps hpl
  have htake := prefixOf_take (g := g) (Fv := Fv) (mv := mv) hps
  have hσ : ∀ l, l < g.nP → setFs σ₀ 0 (prefixOf g ps Fv mv) l = setFs σ₀ 0 ps l := by
    have := setFs_take_agree (σ := σ₀) (xs := prefixOf g ps Fv mv) (n := g.nP)
      (by rw [htake, hps])
    exact fun l hl => (this l hl).trans (by rw [htake])
  refine fitsS_openTele_of_mem ρ₀ g.pre (fun k b hb => by
      rw [Nat.zero_add]; exact (hpre k b hb).1.fvarsBelow) hxl fun k a b ha hb => ?_
  have hae : a = (prefixOf g ps Fv mv).getD k empty := by
    simp [List.getD_eq_getElem?_getD, ha]
  have hbe : b = g.pre.getD k default := by simp [List.getD_eq_getElem?_getD, hb]
  have hkl : k < g.pre.length := (List.getElem?_eq_some_iff.mp hb).1
  subst hae hbe
  rcases Nat.lt_or_ge k g.nP with hk | hk
  · rw [eval_congr_σ hσ ρ₀ (Expr.fvarsBelow_mono (by omega) (hpre k _ hb).1.fvarsBelow)]
    have : (prefixOf g ps Fv mv).getD k empty = ps.getD k empty := by
      rw [prefixOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    rw [this]; exact hpar k hk
  · obtain ⟨s, rfl⟩ : ∃ s, k = g.nP + s := ⟨k - g.nP, by omega⟩
    have hsl : s < g.slots.length := by omega
    have hFv' : ∀ t, t < G.K → (prefixOf g ps Fv mv).getD (genMotPos g t) empty = Fv t :=
      fun t ht => prefixOf_mot L hps ht
    rw [prefixOf_slot hps hsl, slotVal]
    cases hk : g.slots[s]? with
    | none => exact absurd hk (by simp [hsl])
    | some sl =>
      have hsd : g.slots.getD s default = sl := by simp [List.getD_eq_getElem?_getD, hk]
      rw [hsd]
      cases sl with
      | motive key =>
        rw [eval_motSlot L hX hσ hk]
        exact hFv _ (L.slotM s key hk)
      | minor cls C ihs =>
        obtain ⟨hcls, j, hj, hC⟩ := L.slotm s cls C ihs hk
        rw [eval_minSlot L hps hxl htake hFv' hk hj hC, ← hC]
        dsimp only
        rw [L.idx cls hcls j hj]
        exact hmv cls j hcls hj


/-- **The generated recursor's typing, on values**: a member of the generated type at class
`t`, applied to a fitting prefix spine, indices fitting the class's index telescope and a
member of the carrier there, lies in the prefix's motive at them. -/
theorem rec_typing (L : Layout g G recOf rlvls)
    (hX : ∀ t is, A.X t is = rX M φ g ps t is) {t : Nat} (ht : t < G.K) {T : Expr}
    (hT : ConLeche.classGenRecTy g t = some T) {Rv : V} (hR : Rv ∈ˢ eval M φ σ₀ ρ₀ T)
    {xs : List V} (hxs : FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs) (htake : xs.take g.nP = ps)
    {is : List V} {x : V} (his : FitsS ((readPres M φ g ps G A).IT t) is) (hx : x ∈ˢ A.X t is) :
    appList Rv (xs ++ is ++ [x]) ∈ˢ appList (xs.getD (genMotPos g t) empty) (is ++ [x]) := by
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped L.hg L.hg.pre).1
  have hxl : xs.length = g.pre.length := by simpa using hxs.length_eq
  have hσ : ∀ l, l < g.nP → setFs σ₀ 0 xs l = setFs σ₀ 0 ps l := by
    rw [← htake]; exact setFs_take_agree (by simp [hxl]; omega)
  have htc : t < g.cls.length := L.hK ▸ ht
  obtain ⟨s, hs⟩ := L.mot t ht
  have hsl : s < g.slots.length := ClassRead.motiveSlot_lt hs
  have hmot : g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0 < g.pre.length := by
    rw [hs, Option.getD_some]; omega
  obtain ⟨ifs, maj, hmaj, hlen, hsome, hheq, hbody⟩ :=
    evalTele_classGenRecTy (M := M) (φ := φ) L.hg hT hmot σ₀ ρ₀
  rw [eval_piTele _ ρ₀ hsome] at hR
  obtain ⟨ty, hty, -, hl, hheqI, hmajv⟩ := eval_classMajor (M := M) (φ := φ) L.hg htc
    (by omega) hmaj (setFs σ₀ 0 xs) ρ₀
  obtain ⟨hcl, hb⟩ := clsTy_scoped L.hg htc hty
  have hisl : is.length = ifs.length := by
    have := his.length_eq; simp only [readPres] at this; omega
  have hfit : FitsS (openTele M φ ρ₀ σ₀ 0 (g.pre ++ ifs.map g.binder ++ [maj]))
      (xs ++ is ++ [x]) := by
    rw [FitsS_openTele_append ρ₀ _ _ σ₀ 0 (by simp [hxl, hisl]),
      FitsS_openTele_append ρ₀ _ _ σ₀ 0 hxl]
    refine ⟨⟨hxs, ?_⟩, ?_⟩
    · rw [Nat.zero_add, FitsS_of_heq (by simp [hl]) hheqI]
      simp only [readPres, hcl] at his
      rwa [evalTele_congr_σ hσ _ ρ₀ hb]
    · simp only [openTele, FitsS_cons, FitsS_nil_nil, and_true]
      rw [setFs_append, Nat.zero_add, hxl, hmajv is (by omega),
        List.map_congr_left fun a ha => eval_congr_σ (M := M) (φ := φ) hσ ρ₀
          ((L.hg.ds _ a ha).1.fvarsBelow)]
      rw [hX] at hx; exact hx
  rw [piTele_of_heq (by simp [hlen]; omega) hheq] at hR
  have hm := appList_mem _ hR hfit
  rw [hbody _ (by simp [hxl, hisl, hlen]; omega)] at hm
  have h1 : (xs ++ is ++ [x]).getD (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0) empty
      = xs.getD (genMotPos g t) empty := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left (by omega)]; rfl
  have h2 : (xs ++ is ++ [x]).drop g.pre.length = is ++ [x] := by
    rw [List.append_assoc, List.drop_left' hxl]
  rwa [h1, h2] at hm


/-- **The generated recursors present an eliminator** (`Pres.Elim` at the elimination level):
from recursor values `Rv t` in the generated types, whose rule calls (`recOf`) are those values,
and the generated rules' equations on values (`hι`: the recursor at a constructor application
is the generated rule's value), at parameters `ps` fitting theirs. -/
theorem readElim (L : Layout g G recOf rlvls) (hps : ps.length = g.nP)
    (hpar : ∀ k, k < g.nP → ps.getD k empty ∈ˢ eval M φ (setFs σ₀ 0 ps) ρ₀ (g.pre.getD k default))
    (hX : ∀ t is, A.X t is = rX M φ g ps t is) (Rv : Nat → V)
    (hR : ∀ t, t < G.K → ∃ T, ConLeche.classGenRecTy g t = some T ∧ Rv t ∈ˢ eval M φ σ₀ ρ₀ T)
    (hN : ∀ t r, recOf t = some r → M r (rlvls.map (Level.eval φ)) = Rv (genRecIdx (idRd g) t))
    (hι : ∀ t j, t < G.K → j < G.nC t → ∀ rhs,
      classGenRule g recOf rlvls t (ctorAt g t j) = some rhs → ∀ xs fs,
      FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs → xs.take g.nP = ps →
      FitsS (evalTele M φ (setFs σ₀ 0 xs) (ctorAt g t j).nF ρ₀ (ctorAt g t j).tyD) fs →
      appList (Rv t) (xs ++ (((ctorRes g (ctorAt g t j)).getAppArgs.drop
            (g.cls.getD t default).nPc).map (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) ++
          [appList (M (ctorAt g t j).cv.name ((g.cls.getD t default).lvls.map (Level.eval φ)))
            ((g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ fs)])) =
        appList (eval M φ σ₀ ρ₀ rhs) (xs ++ fs)) :
    (readPres M φ g ps G A).Elim (Level.eval φ g.elim) := by
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped L.hg L.hg.pre).1
  intro Fv mv hFv hmv
  have hxs := prefixOf_fits L hps hpar hX hFv hmv
  have hxl := prefixOf_length (Fv := Fv) (mv := mv) hps hpl
  have htake := prefixOf_take (g := g) (Fv := Fv) (mv := mv) hps
  have hmotv : ∀ t, t < G.K → (prefixOf g ps Fv mv).getD (genMotPos g t) empty = Fv t :=
    fun t ht => prefixOf_mot L hps ht
  have hminv : ∀ t j, t < G.K → j < G.nC t →
      (prefixOf g ps Fv mv).getD (g.nP + genMinorSlot g (idRd g) t j) empty = mv t j :=
    fun t j ht hj => prefixOf_minor L hps ht hj
  generalize prefixOf g ps Fv mv = xs at hxs hxl htake hmotv hminv
  have hσ : ∀ l, l < g.nP → setFs σ₀ 0 xs l = setFs σ₀ 0 ps l := by
    rw [← htake]; exact setFs_take_agree (by simp [hxl]; omega)
  have hag : ∀ fs : List V, AgreeOff g.nP g.pre.length (setFs σ₀ 0 (xs ++ fs))
      (setFs σ₀ 0 (xs0 g ps ++ fs)) := fun fs =>
    agreeOff_spine fs (by omega) hxl (xs0_length hps hpl) (htake.trans (xs0_take hps).symm)
  refine ⟨fun t => appList (Rv t) xs, fun c hc is x his hx => ?_, fun c j fs hc hj hfs => ?_⟩
  · obtain ⟨T, hT, hRT⟩ := hR c hc
    have := rec_typing L hX hc hT hRT hxs htake his hx
    rwa [hmotv c hc, List.append_assoc, appList_append] at this
  · obtain ⟨rhs, hrule⟩ := L.rule c hc j hj
    have hcs := L.lt_slots hc
    have hx := L.ctorAt_mem hc hj
    simp only [readPres] at hfs
    have hfs' : FitsS (evalTele M φ (setFs σ₀ 0 xs) (ctorAt g c j).nF ρ₀ (ctorAt g c j).tyD) fs := by
      rwa [evalTele_congr_σ hσ _ ρ₀ (L.hg.tyD c _ hx).1.fvarsBelow]
    have hresA : Avoid g.nP g.pre.length (ctorRes g (ctorAt g c j)) := by
      obtain ⟨-, fvs, res, -, -, -, -, hop, -⟩ := classGenRule_spec hrule
      have : ctorRes g (ctorAt g c j) = res := by unfold ctorRes; rw [hop]; rfl
      rw [this]
      exact (Avoid.openPisAtFvars _ hop (Nat.le_refl _)
        (Avoid.of_fvarsBelow (L.hg.tyD c _ hx).1.fvarsBelow)).2
    unfold Pres.ihLams
    simp only [readPres]
    rw [← appList_append, List.map_congr_left fun a ha => eval_congr_avoid (M := M) (φ := φ)
      (fun l hl => (hag fs l hl).symm) ρ₀ (Avoid.getAppArgs _ hresA a (List.mem_of_mem_drop ha)),
      ← appList_append (M _ _), ← List.map_congr_left fun a ha => eval_congr_σ (M := M) (φ := φ)
        hσ ρ₀ ((L.hg.ds _ a ha).1.fvarsBelow),
      hι c j hc hj rhs hrule xs fs hxs htake hfs']
    have hx' : genCtorAt g (idRd g) c j ∈ g.ctors.getD (genClsOf (idRd g) c) [] := by
      rw [genClsOf_idRd hcs]; exact hx
    have hrule' : classGenRule g recOf rlvls (genClsOf (idRd g) c) (genCtorAt g (idRd g) c j) =
        some rhs := by rw [genClsOf_idRd hcs]; exact hrule
    rw [appList_classGenRule L.hg hx' hrule' Rv hN hxs hfs', hminv c j hc hj,
      genIhd_congr_xs L.hg hx' (hag fs)]
    congr 2
    refine List.map_congr_left fun q _ => ?_
    congr 1; funext bs
    rw [← appList_append, List.append_assoc]

end Slots

end ConLeche.Unique
