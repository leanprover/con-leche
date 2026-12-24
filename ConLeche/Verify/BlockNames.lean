module

public import ConLeche.Kernel.CheckDecl
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Semantics.Bridge.Sound

public section

/-!
# The constants of an accepted block name each other

`BlockNames`: each type of a block lists the block's types and its constructors; each constructor names
its type; each recursor is named for a type of the block, and each type has its `rec`.
-/

namespace ConLeche.Verify

open ConLeche ConLeche.Cached ConLeche.Semantics

/-- The constants `L` of a block name each other. -/
structure BlockNames (L : List ConstantInfo) : Prop where
  type : ∀ cv caps, .indInfo cv caps ∈ L → cv.name ∈ caps.all ∧ ∀ t ∈ caps.all,
    (∃ cv' caps', .indInfo cv' caps' ∈ L ∧ cv'.name = t) ∧ ∃ c ∈ L, c.name = t.str "rec"
  types : ∀ cv caps cv' caps', .indInfo cv caps ∈ L → .indInfo cv' caps' ∈ L → cv'.name ∈ caps.all
  ctors : ∀ cv caps, .indInfo cv caps ∈ L → ∀ n ∈ caps.ctors, ∃ c ∈ L, c.name = n
  ctor : ∀ cv nP nF T, .ctorInfo cv nP nF T ∈ L →
    ∃ cv' caps, .indInfo cv' caps ∈ L ∧ cv'.name = T ∧ cv.name ∈ caps.ctors
  recur : ∀ cv mI rP isK rules, .recInfo cv mI rP isK rules ∈ L →
    ∃ cv' caps s, .indInfo cv' caps ∈ L ∧ cv.name = cv'.name.str s
  kinds : ∀ c ∈ L, (∃ cv caps, c = .indInfo cv caps) ∨ (∃ cv nP nF T, c = .ctorInfo cv nP nF T) ∨
    ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules

theorem targetRecPins_names {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) :
    (∀ t ∈ q.memberNames, ∃ rc ∈ q.recs, rc.cvR.name = t.str "rec") ∧
    ∀ rc ∈ q.recs, (∃ t ∈ q.memberNames, rc.cvR.name = t.str "rec") ∨
      ∃ s, rc.cvR.name = ((q.memberNames.head?).getD .anonymous).str s := by
  have h1 : blockRecNameSetOk { q with recs := q.recs.filter fun rc => rc.tgt < q.k } = true := by
    apply Classical.byContradiction; intro hne
    unfold targetRecPins at h
    simp only [hne, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all
  have h2 : (((q.recs.filter fun rc => !(rc.tgt < q.k)).map (·.cvR.name)).all
      ((List.range (q.recs.filter fun rc => !(rc.tgt < q.k)).length).map fun i =>
        ((q.memberNames.head?).getD .anonymous).str s!"rec_{i + 1}").contains) = true := by
    unfold targetRecPins at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, h1, ↓reduceIte] at h
    split at h
    · split at h
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact hc.2
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  unfold blockRecNameSetOk at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨-, h1a⟩, h1b⟩ := h1
  constructor
  · intro t ht
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp ht
    have := List.contains_iff_mem.mp
      (List.all_eq_true.mp h1a _ (List.mem_map_of_mem (f := fun ms => ms.cvT.name.str "rec") hms))
    obtain ⟨rc, hrc, hn⟩ := List.mem_map.mp this
    exact ⟨rc, (List.mem_filter.mp hrc).1, hn⟩
  · intro rc hrc
    by_cases ht : rc.tgt < q.k
    · have := List.contains_iff_mem.mp (List.all_eq_true.mp h1b _
        (List.mem_map_of_mem (f := fun rc : RecShape => rc.cvR.name)
          (List.mem_filter.mpr ⟨hrc, by simpa using ht⟩)))
      obtain ⟨ms, hms, hn⟩ := List.mem_map.mp this
      exact .inl ⟨_, List.mem_map_of_mem hms, hn.symm⟩
    · have := List.contains_iff_mem.mp (List.all_eq_true.mp h2 _
        (List.mem_map_of_mem (f := fun rc : RecShape => rc.cvR.name)
          (List.mem_filter.mpr ⟨hrc, by simpa using ht⟩)))
      obtain ⟨i, -, hn⟩ := List.mem_map.mp this
      exact .inr ⟨_, hn.symm⟩

variable {allow : Bool} {pins : List NatOpPinSet} {env env' : Env}

/-- **An accepted block's constants name each other.** -/
theorem checkDecl_blockNames {block : List ConstantInfo} {nP : Nat}
    (h : checkDecl .verified (pureOps .verified) allow pins env (.indDecl block nP) = .ok env') :
    BlockNames (declConstants (.indDecl block nP) allow) := by
  obtain ⟨-, hrun, -⟩ := Semantics.checkDeclRun_ofEnvFactsK h
  simp only [Semantics.DeclKindRun, Semantics.DeclIndRunDispatchK] at hrun
  cases hbp : readBlock nP block with
  | error e => rw [hbp] at hrun; exact hrun.elim
  | ok p₀ =>
  rw [hbp] at hrun
  have hd := readBlock_declared hbp
  simp only [declConstants, hbp]
  -- the recursors' names, at the shape the installer read
  have hrec : (∀ t ∈ p₀.memberNames, ∃ rc ∈ p₀.recs, rc.cvR.name = t.str "rec") ∧
      ∀ rc ∈ p₀.recs, ∃ t ∈ p₀.memberNames, ∃ s, rc.cvR.name = t.str s := by
    obtain ⟨ms, hms, -, -, hndC, -, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms,
      kinds, nfs, pos, st, isorts, out, -, hInd, -, -, -, -, -, -, -, hRec, -, -, -, -, -⟩ := hrun
    obtain ⟨-, -, hnames, -, -⟩ := reduceMembers_inv hd hms
    obtain ⟨ms0, rest, -, s0, -, hm, hp1, -⟩ := checkBlockInds_shape hInd
    subst hp1
    unfold checkBlockRec at hRec
    obtain ⟨R⟩ := genRecCheck_run hRec
    obtain ⟨h1, h2⟩ := targetRecPins_names R.pins
    have hN : (({ p₀ with members := ms } : BlockShape).withSort s0).memberNames =
        p₀.memberNames := hnames
    rw [hN] at h1 h2
    refine ⟨h1, fun rc hrc => ?_⟩
    rcases h2 rc hrc with ⟨t, ht, hn⟩ | ⟨s, hn⟩
    · exact ⟨t, ht, _, hn⟩
    · refine ⟨_, ?_, s, hn⟩
      cases hc : p₀.memberNames with
      | nil =>
        change ms = ms0 :: rest at hm
        rw [← hN] at hc
        simp [BlockShape.memberNames, BlockShape.withSort, hm] at hc
      | cons a l => simp
  -- the constants, by kind
  have hcaps : ∀ i, (blockCapsAt p₀ i (blockIsRec p₀)).all = p₀.memberNames ∧
      (blockCapsAt p₀ i (blockIsRec p₀)).ctors =
        (p₀.members.getD i default).ctors.map (·.1.name) := by
    intro i
    unfold blockCapsAt
    split
    · next he => rw [he]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hformers : ∀ c, c ∈ blockFormers p₀ (blockIsRec p₀) ↔ ∃ i ms, p₀.members[i]? = some ms ∧
      c = .indInfo ms.declared (blockCapsAt p₀ i (blockIsRec p₀)) := by
    intro c
    unfold blockFormers
    simp only [List.mem_map, List.mem_zipIdx_iff_getElem?, List.getElem?_map, Prod.exists,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨cv, i, ⟨ms, hi, rfl⟩, rfl⟩; exact ⟨i, ms, hi, rfl⟩
    · rintro ⟨i, ms, hi, rfl⟩; exact ⟨_, i, ⟨ms, hi, rfl⟩, rfl⟩
  have hctors : ∀ c, c ∈ blockCtors p₀ ↔ ∃ ms ∈ p₀.members, ∃ k ∈ ms.ctors,
      c = .ctorInfo k.1 p₀.nP k.2 ms.cvT.name := by
    intro c
    unfold blockCtors BlockShape.ctorGroups
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨g, ⟨ms, hms, rfl⟩, k, hk, rfl⟩; exact ⟨ms, hms, k, hk, rfl⟩
    · rintro ⟨ms, hms, k, hk, rfl⟩; exact ⟨_, ⟨ms, hms, rfl⟩, k, hk, rfl⟩
  have hrecs : ∀ c, c ∈ blockRecs p₀ p₀.recs ↔ ∃ rc ∈ p₀.recs, c = .recInfo rc.cvR rc.mI rc.rP
      rc.isK (rc.rules.map ({ · with fire := recFire p₀ rc })) := by
    intro c
    generalize p₀.recs = rs
    induction rs with
    | nil => simp [blockRecs]
    | cons r rs ih => simp [blockRecs, ih]
  have hmem : ∀ c, c ∈ blockConstants p₀ ↔ c ∈ blockFormers p₀ (blockIsRec p₀) ∨
      c ∈ blockCtors p₀ ∨ c ∈ blockRecs p₀ p₀.recs := by
    intro c; unfold blockConstants; simp only [List.mem_append, or_assoc]
  have former : ∀ ms ∈ p₀.members, ∃ caps, .indInfo ms.declared caps ∈ blockConstants p₀ ∧
      ms.declared.name = ms.cvT.name ∧ caps.all = p₀.memberNames ∧
      caps.ctors = ms.ctors.map (·.1.name) := by
    intro ms hms
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hms
    refine ⟨_, (hmem _).mpr (.inl ((hformers _).mpr ⟨i, ms, hi, rfl⟩)), by rw [hd ms hms],
      (hcaps i).1, ?_⟩
    rw [(hcaps i).2, List.getD_eq_getElem?_getD, hi]; rfl
  have inv : ∀ cv caps, .indInfo cv caps ∈ blockConstants p₀ → ∃ ms ∈ p₀.members,
      cv.name = ms.cvT.name ∧ caps.all = p₀.memberNames ∧ caps.ctors = ms.ctors.map (·.1.name) := by
    intro cv caps h
    rcases (hmem _).mp h with h | h | h
    · obtain ⟨i, ms, hi, he⟩ := (hformers _).mp h
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj he
      have hms := List.mem_of_getElem? hi
      refine ⟨ms, hms, by rw [hd ms hms], (hcaps i).1, ?_⟩
      rw [(hcaps i).2, List.getD_eq_getElem?_getD, hi]; rfl
    · obtain ⟨_, _, _, _, he⟩ := (hctors _).mp h; exact nomatch he
    · obtain ⟨_, _, he⟩ := (hrecs _).mp h; exact nomatch he
  refine ⟨fun cv caps h => ?_, fun cv caps cv' caps' h h' => ?_, fun cv caps h n hn => ?_,
    fun cv nP' nF T h => ?_, fun cv mI rP isK rules h => ?_, fun c h => ?_⟩
  · obtain ⟨ms, hms, hn, ha, -⟩ := inv cv caps h
    refine ⟨by rw [ha, hn]; exact List.mem_map_of_mem hms, fun t ht => ?_⟩
    rw [ha] at ht
    obtain ⟨rc, hrc, hr⟩ := hrec.1 t ht
    obtain ⟨ms', hms', rfl⟩ := List.mem_map.mp ht
    obtain ⟨caps', h1, h2, -⟩ := former ms' hms'
    exact ⟨⟨_, _, h1, h2⟩, _, (hmem _).mpr (.inr (.inr ((hrecs _).mpr ⟨rc, hrc, rfl⟩))), hr⟩
  · obtain ⟨-, -, -, ha, -⟩ := inv cv caps h
    obtain ⟨ms, hms, hn, -⟩ := inv cv' caps' h'
    rw [ha, hn]; exact List.mem_map_of_mem hms
  · obtain ⟨ms, hms, -, -, hc⟩ := inv cv caps h
    rw [hc] at hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    exact ⟨_, (hmem _).mpr (.inr (.inl ((hctors _).mpr ⟨ms, hms, k, hk, rfl⟩))), rfl⟩
  · rcases (hmem _).mp h with h | h | h
    · obtain ⟨_, _, _, he⟩ := (hformers _).mp h; exact nomatch he
    · obtain ⟨ms, hms, k, hk, he⟩ := (hctors _).mp h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj he
      obtain ⟨caps, h1, h2, -, h3⟩ := former ms hms
      exact ⟨_, caps, h1, h2, by rw [h3]; exact List.mem_map_of_mem hk⟩
    · obtain ⟨_, _, he⟩ := (hrecs _).mp h; exact nomatch he
  · rcases (hmem _).mp h with h | h | h
    · obtain ⟨_, _, _, he⟩ := (hformers _).mp h; exact nomatch he
    · obtain ⟨_, _, _, _, he⟩ := (hctors _).mp h; exact nomatch he
    · obtain ⟨rc, hrc, he⟩ := (hrecs _).mp h
      obtain ⟨rfl, -⟩ := ConstantInfo.recInfo.inj he
      obtain ⟨t, ht, s, hn⟩ := hrec.2 rc hrc
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp ht
      obtain ⟨caps, h1, h2, -⟩ := former ms hms
      exact ⟨_, caps, s, h1, by rw [h2]; exact hn⟩
  · rcases (hmem _).mp h with h | h | h
    · obtain ⟨_, _, _, rfl⟩ := (hformers _).mp h; exact .inl ⟨_, _, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ := (hctors _).mp h; exact .inr (.inl ⟨_, _, _, _, rfl⟩)
    · obtain ⟨_, _, rfl⟩ := (hrecs _).mp h; exact .inr (.inr ⟨_, _, _, _, _, rfl⟩)

end ConLeche.Verify
