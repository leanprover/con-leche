module

public import ConLeche.Unique.ElimRun
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.ExceptBind
import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.GenNodeList

public section

/-!
# The generator's layout from the run (task #643)

`readElim` reads the generated prefix through `Layout`: every class has a motive slot, every
slot belongs to a class or a constructor, constructors are found by their names and each has a
minor slot and a generated rule.  `RunView.layout` discharges it for a plain block from the run
(`GenStageRun`), the block's facts (`BlockSide`) and the signature's class and constructor
counts.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche (Env Expr Name Level ClassGen ClassCtor ClassRead ClassSlot ConstantInfo BlockShape
  TargetMajor mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

/-- **A class's generator constructors are its table's**, position by position: the same
constant and field count, with the class's one minor slot. -/
theorem _root_.ConLeche.RunView.classCtors {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    {t : Nat} {M : TargetMajor} (hM : R.Ms[t]? = some M) :
    (R.g.ctors.getD t []).length = M.ctors.length ∧
      ∀ (j : Nat) (ctor : ConLeche.ConstantVal × Nat), M.ctors[j]? = some ctor →
        ∃ x : ClassCtor, (R.g.ctors.getD t [])[j]? = some x ∧
        x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
        ∃ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) v.rd t ctor.1.name = .ok (s, ihs) := by
  obtain ⟨-, hallx⟩ := ConLeche.classesCtors_run R.hctors
  obtain ⟨xs, hxs, hcs⟩ := hallx t M hM
  obtain ⟨hl, hallc⟩ := ConLeche.classCtorsOf_run hcs
  have hxs' : R.g.ctors.getD t [] = xs := by
    show R.ctors.getD t [] = xs; rw [List.getD_eq_getElem?_getD, hxs]; rfl
  rw [hxs']
  refine ⟨hl, fun j ctor hj => ?_⟩
  obtain ⟨x, hx, ⟨CR⟩⟩ := hallc j ctor hj
  have hxe := CR.hx
  have hslot := CR.hslot
  generalize CR.s = s₁ at hslot
  generalize CR.ihs = ihs₁ at hslot
  rw [Nat.zero_add] at hslot
  exact ⟨x, hx, by rw [hxe], by rw [hxe], _, _, hslot⟩

/-- **The minor slot `classMinorSlot` finds** is that constructor's. -/
theorem classMinorSlot_at {rd : ClassRead} {c : Nat} {C : Name} {s : Nat}
    {ihs : List (Nat × Nat)} (h : ConLeche.classMinorSlot (m := ConLeche.CheckM) rd c C = .ok (s, ihs)) :
    rd.slots[s]? = some (.minor c C ihs) := by
  simp only [ConLeche.classMinorSlot] at h
  split at h
  · rename_i x hx
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hm : (s, ihs) ∈ [(s, ihs)] := List.mem_singleton_self _
    rw [← hx] at hm
    obtain ⟨s', -, hs'⟩ := List.mem_filterMap.mp hm
    split at hs'
    · rename_i c' C' ihs' hsl
      by_cases hb : (c' == c && C' == C) = true
      · rw [ite_eq_left hb] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hsl
      · rw [ite_eq_right (by simpa using hb)] at hs'; exact nomatch hs'
    · exact nomatch hs'
  · exact nomatch h

/-- **A motive slot's ordinal is a class**: below the number of motive slots. -/
theorem motiveCount_lt_classes {slots : List ClassSlot} {s : Nat} {key : ConLeche.ClassKey}
    (h : slots[s]? = some (.motive key)) :
    ClassGen.motiveCount slots s < (ClassRead.classes ⟨slots, []⟩).length := by
  have hs : s < slots.length := (List.getElem?_eq_some_iff.mp h).1
  have hmc : ClassGen.motiveCount slots s = (ClassRead.motPosOf (slots.take s)).length := by
    unfold ClassGen.motiveCount ClassRead.motPosOf
    rw [List.length_take, Nat.min_eq_left (by omega)]
    congr 1
    refine List.filter_congr fun x hx => ?_
    rw [List.mem_range] at hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hx,
      List.getElem?_eq_getElem (show x < slots.length by omega), Option.getD_some]
    cases slots[x] <;> rfl
  have htake : slots.take (s + 1) = slots.take s ++ [.motive key] := by
    rw [List.take_add_one, h]; rfl
  have hlen : (ClassRead.motPosOf (slots.take (s + 1))).length =
      (ClassRead.motPosOf (slots.take s)).length + 1 := by
    rw [htake, ClassRead.motPosOf_append]
    simp [ClassRead.motPosOf]
  obtain ⟨s', -, hs'⟩ := ClassRead.motiveSlot_of_lt (slots := slots) (s := s + 1)
    (c := ClassGen.motiveCount slots s) (by omega)
  exact motiveSlot_lt_classes hs'

/-- Counting a list's entries by index. -/
theorem length_filter_range_getElem? {α : Type} (q : Option α → Bool) :
    ∀ l : List α, ((List.range l.length).filter fun i => q l[i]?).length =
      (l.filter fun a => q (some a)).length
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons,
      List.filter_map]
    have ih := length_filter_range_getElem? q l
    have hc : ((List.range l.length).filter ((fun i => q (a :: l)[i]?) ∘ Nat.succ)) =
        (List.range l.length).filter fun i => q l[i]? := by
      apply List.filter_congr; intro i _; rfl
    rw [hc]
    by_cases hq : q (some a) = true
    · simp [hq, ih]
    · simp [hq, ih]

/-- **Pigeonhole on slots**: an injective assignment of slots satisfying `P` to the pairs
`(t, j)`, `j < nc t`, with no more such slots than pairs, reaches every such slot. -/
theorem slots_covered {n K : Nat} {nc : Nat → Nat} {f : Nat → Nat → Nat} {P : Nat → Bool}
    (hf : ∀ t j, t < K → j < nc t → f t j < n ∧ P (f t j) = true)
    (hinj : ∀ t j t' j', t < K → j < nc t → t' < K → j' < nc t' → f t j = f t' j' →
      t = t' ∧ j = j')
    (hcnt : ((List.range n).filter P).length ≤ ((List.range K).map nc).sum) :
    ∀ s, s < n → P s = true → ∃ t j, t < K ∧ j < nc t ∧ f t j = s := by
  intro s hs hP
  let L := (List.range K).flatMap fun t => (List.range (nc t)).map (f t)
  have hL : L.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i k hi hk hik he
      simp only [List.length_range] at hi hk
      simp only [List.getElem_range] at he
      have ht' := List.mem_range.mp ht
      exact absurd (hinj t i t k ht' hi ht' hk he).2 (by omega)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab x hx y hy hxy
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range, List.mem_map, List.mem_range] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := hy
      exact absurd (hinj a i b k ha hi hb hk hxy).1 (by omega)
  have hLlen : L.length = ((List.range K).map nc).sum := by
    simp only [L, List.length_flatMap, List.length_map, List.length_range]
  have hmemL : ∀ x ∈ L, ∃ t j, t < K ∧ j < nc t ∧ f t j = x := by
    intro x hx
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, j, hj, rfl⟩ := hx
    exact ⟨t, j, ht, hj, rfl⟩
  by_cases hsL : s ∈ L
  · exact hmemL s hsL
  · exfalso
    have hsub : L ⊆ ((List.range n).filter P).erase s := by
      intro x hx
      obtain ⟨t, j, ht, hj, rfl⟩ := hmemL x hx
      have hne : f t j ≠ s := fun h => hsL (h ▸ hx)
      refine (List.mem_erase_of_ne hne).2 (List.mem_filter.mpr ⟨List.mem_range.mpr (hf t j ht hj).1,
        (hf t j ht hj).2⟩)
    have hle := hL.length_le_of_subset hsub
    have hsM : s ∈ (List.range n).filter P := List.mem_filter.mpr ⟨List.mem_range.mpr hs, hP⟩
    rw [List.length_erase_of_mem hsM] at hle
    have := List.length_pos_of_mem hsM
    omega

/-- **A class of the stage's generator, as the stage holds it.** -/
theorem _root_.ConLeche.RunView.stageCls {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) {t : Nat} (ht : t < R.g.cls.length) :
    R.Ms[t]? = some (R.g.cls.getD t default) := by
  have h1 : R.g.cls = R.Ms := rfl
  rw [h1] at ht ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl

/-- **A plain block's class has its constructors at distinct names.** -/
theorem _root_.ConLeche.RunView.ctorNames_nodup {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) {t : Nat}
    (ht : t < R.g.cls.length) : ((R.g.ctors.getD t []).map (·.cv.name)).Nodup := by
  have hMt := v.stageCls R ht
  have hmem : (R.g.cls.getD t default).member.isSome = true := by
    obtain ⟨-, hallN⟩ := ConLeche.classesNfs_run R.hMs
    have htl : t < v.Ms.length := by
      have := (List.getElem?_eq_some_iff.mp hMt).1
      have := (ConLeche.classesNfs_run R.hMs).1; omega
    obtain ⟨nfs, hMt', -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
    rw [Option.some.inj (hMt.symm.trans hMt')]
    exact hplainB v.Ms[t] (List.getElem_mem htl)
  obtain ⟨ms, hms, -, -, -, hcctors, -⟩ := v.memberCls R hMt hmem
  obtain ⟨hl, hall⟩ := v.classCtors R hMt
  have hnames : (R.g.ctors.getD t []).map (·.cv.name) = ms.ctors.map (·.1.name) := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, hl, hcctors]) fun j h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    obtain ⟨x, hx, hxc, -⟩ := hall j _ (by rw [hcctors]; exact List.getElem?_eq_getElem h2)
    simp only [List.getElem_map]
    rw [Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hx), hxc]
  rw [hnames]
  have hnd := v.hndC
  obtain ⟨hkm, -⟩ := blockInds_keeps v.hInd
  have hsub : List.Sublist (ms.ctors.map (·.1.name)) (v.p.allCtors.map (·.1.name)) := by
    refine List.Sublist.map _ ?_
    unfold BlockShape.allCtors
    rw [← hkm]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem hms)
  exact hnd.sublist hsub

/-- Constructor `j` of class `t` is the class's list entry. -/
theorem ctorAt_getElem? {g : ClassGen} {t j : Nat} (hts : t < g.slots.length)
    (hj : j < (g.ctors.getD t []).length) :
    (g.ctors.getD t [])[j]? = some (ctorAt g t j) := by
  unfold ctorAt genCtorAt
  rw [genClsOf_idRd hts, List.getD_eq_getElem?_getD (l := g.ctors.getD t []) (i := j),
    List.getElem?_eq_getElem hj]
  rfl

/-- **The generator's layout, from the run** (plain block): `readElim`'s `Layout` at a
signature with the generator's class and constructor counts. -/
theorem _root_.ConLeche.RunView.layout {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    {G : Sig V} {lpsR : List Name} (hGK : G.K = R.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (R.g.ctors.getD t []).length)
    (M' : Name → List Nat → V)
    (hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        g.1.name = rc.cvR.name ∧ g.1.levelParams = rc.cvR.levelParams ∧
        (∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
        ∃ c, v.rd.recCls[j]? = some c ∧
          Nonempty (ConLeche.ClassRecTyRun .verified
            (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) R.g v.p₁.k rc c
            g.1))
    (hlpsR : ∀ rc ∈ v.p₁.recs, rc.cvR.levelParams = lpsR) :
    Layout R.g G (ConLeche.classRecOf v.rd.recCls R.cvGs) (lpsR.map Level.param) := by
  obtain ⟨C⟩ := ConLeche.checkBlockClasses_run v.hcls
  -- every class has a motive slot (coverage)
  have hmot : ∀ t, t < G.K → ∃ s, ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some s := by
    intro t ht
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (S.cov t (hGK ▸ ht))
    obtain ⟨r, -, hrc, -⟩ := v.recCall R M' hty t n hn
    exact ConLeche.classRead_recCls_motive C.hrd t (List.mem_of_getElem? hrc)
  have hts : ∀ t, t < G.K → t < R.g.slots.length := by
    intro t ht
    obtain ⟨s, hs⟩ := hmot t ht
    have h1 := (ConLeche.motiveSlot_count hs).1
    have h2 : s < R.g.slots.length := ClassRead.motiveSlot_lt hs
    have := motiveCount_le R.g.slots s
    omega
  -- constructor `j` of class `t`, its table entry and its minor slot
  have hctor : ∀ t, t < G.K → ∀ j, j < G.nC t →
      (R.g.ctors.getD t [])[j]? = some (ctorAt R.g t j) ∧
      ∃ (s : Nat) (ihs : List (Nat × Nat)),
        R.g.slots[s]? = some (ClassSlot.minor t (ctorAt R.g t j).cv.name ihs) := by
    intro t ht j hj
    have hjl : j < (R.g.ctors.getD t []).length := hGnC t ht ▸ hj
    have hx := ctorAt_getElem? (hts t ht) hjl
    refine ⟨hx, ?_⟩
    have hMt := v.stageCls R (hGK ▸ ht)
    obtain ⟨hl, hall⟩ := v.classCtors R hMt
    obtain ⟨x, hx', hxc, -, s, ihs, hsl⟩ := hall j _ (List.getElem?_eq_getElem (hl ▸ hjl))
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    exact ⟨s, ihs, by rw [hxc]; exact classMinorSlot_at hsl⟩
  -- names
  have hfind : ∀ t, t < G.K → ∀ j, j < G.nC t →
      (R.g.ctors.getD t []).findIdx (·.cv.name == (ctorAt R.g t j).cv.name) = j ∧
      (R.g.ctors.getD t []).find? (·.cv.name == (ctorAt R.g t j).cv.name) =
        some (ctorAt R.g t j) := by
    intro t ht j hj
    have hjl : j < (R.g.ctors.getD t []).length := hGnC t ht ▸ hj
    have hx := (hctor t ht j hj).1
    have hnd := v.ctorNames_nodup R hplainB (hGK ▸ ht)
    have hne : ∀ i (hi : i < (R.g.ctors.getD t []).length), i ≠ j →
        ((R.g.ctors.getD t [])[i].cv.name == (ctorAt R.g t j).cv.name) = false := by
      intro i hi hij
      rw [beq_eq_false_iff_ne]
      intro he
      have := (List.Nodup.getElem_inj hnd (i := i) (j := j) (hi := by simpa using hi)
        (hj := by simpa using hjl)).mp (by
          simp only [List.getElem_map]
          rw [he, Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hx)])
      exact hij this
    have hxe : (R.g.ctors.getD t [])[j] = ctorAt R.g t j :=
      Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hx)
    refine ⟨?_, ?_⟩
    · rw [List.findIdx_eq hjl]
      refine ⟨by rw [hxe]; exact beq_self_eq_true _, fun i hi => ?_⟩
      rw [hne i (by omega) (by omega)]
    · rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp, j, hjl, hxe, fun i hi => ?_⟩
      rw [hne i (by omega) (by omega)]; simp
  refine ⟨S.genScoped, hGK, hmot, ?slotM, ?slotm, hGnC, fun t ht j hj => (hfind t ht j hj).1,
    fun t ht j hj => (hfind t ht j hj).2, fun t ht j hj => (hctor t ht j hj).2, ?rule⟩
  case rule =>
    intro t ht j hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (S.cov t (hGK ▸ ht))
    obtain ⟨r, rc, hrc, hr, -, o, ho, -⟩ := v.recCall R M' hty t n hn
    obtain ⟨-, hlo, -⟩ := hty r rc o hr ho
    obtain ⟨-, gen, -, -, -, -, -, hcg, -⟩ := v.ruleAt R hr ho hrc (hctor t ht j hj).1
    rw [hlo, hlpsR rc (List.mem_of_getElem? hr)] at hcg
    exact ⟨gen, hcg⟩
  case slotM =>
    intro s key hs
    have h := motiveCount_lt_classes hs
    have h1 : (ClassRead.classes ⟨R.g.slots, []⟩).length = C.keys.length :=
      (ConLeche.mapM_ok_length C.hkeys).symm
    have h2 := (ConLeche.classMajors_run C.hMs).1
    have h3 := (ConLeche.classesNfs_run R.hMs).1
    have h4 : R.g.cls.length = R.Ms.length := rfl
    omega
  case slotm =>
    classical
    intro s cls C ihs hs
    let q : Option ClassSlot → Bool := fun o => match o with
      | some (.minor _ _ _) => true
      | _ => false
    let f : Nat → Nat → Nat := fun t j =>
      if h : ∃ (s : Nat) (ihs : List (Nat × Nat)),
          R.g.slots[s]? = some (ClassSlot.minor t (ctorAt R.g t j).cv.name ihs) then h.choose
      else 0
    have hfs : ∀ t j, t < G.K → j < G.nC t → ∃ ihs,
        R.g.slots[f t j]? = some (ClassSlot.minor t (ctorAt R.g t j).cv.name ihs) := by
      intro t j ht hj
      have h := (hctor t ht j hj).2
      simp only [f, dite_eq_left h]
      exact h.choose_spec
    have hcov := slots_covered (n := R.g.slots.length) (K := G.K) (nc := G.nC) (f := f)
      (P := fun s => q R.g.slots[s]?)
      (fun t j ht hj => by
        obtain ⟨ihs', h⟩ := hfs t j ht hj
        exact ⟨(List.getElem?_eq_some_iff.mp h).1, by simp only [h, q]⟩)
      (fun t j t' j' ht hj ht' hj' he => by
        obtain ⟨_, h1⟩ := hfs t j ht hj
        obtain ⟨_, h2⟩ := hfs t' j' ht' hj'
        rw [he, h2] at h1
        simp only [Option.some.injEq, ClassSlot.minor.injEq] at h1
        obtain ⟨htt, hn, -⟩ := h1
        subst htt
        refine ⟨rfl, ?_⟩
        rw [← (hfind _ ht j hj).1, ← (hfind _ ht j' hj').1]
        first | rw [hn] | rw [← hn])
      (by
        rw [length_filter_range_getElem? q R.g.slots]
        have hm := R.hminors
        have h1 : (R.g.slots.filter fun a => q (some a)) = v.rd.slots.filter ClassSlot.isMinor := by
          apply List.filter_congr; intro a _; cases a <;> rfl
        have hl := (ConLeche.classesCtors_run R.hctors).1
        have h2 : (List.range G.K).map G.nC = R.ctors.map List.length := by
          have hK : G.K = R.ctors.length := by rw [hGK, hl]; rfl
          refine List.ext_getElem (by simp [hK]) fun t h1 h2 => ?_
          simp only [List.length_map, List.length_range] at h1
          rw [List.getElem_map, List.getElem_map, List.getElem_range, hGnC t h1]
          show (R.ctors.getD t []).length = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [h1, hm, h2]; exact Nat.le_refl _)
    have hP : q R.g.slots[s]? = true := by rw [hs]
    obtain ⟨t, j, ht, hj, rfl⟩ := hcov s (List.getElem?_eq_some_iff.mp hs).1 hP
    obtain ⟨_, h⟩ := hfs t j ht hj
    rw [hs] at h
    simp only [Option.some.injEq, ClassSlot.minor.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨ht, j, hj, rfl⟩

end ConLeche.Unique
