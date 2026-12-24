module

public import ConLeche.Kernel.CheckDecl
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Verify.Driver.RouteCtx
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.CheckDeclInv
import ConLeche.Verify.IsModelRecords

public section

/-!
# The constants of an accepted block name each other

`BlockNames`: each type of a block lists the block's types and its constructors; each constructor names
its type; each recursor is named for a type of the block, and each type has its `rec`.
-/

namespace ConLeche.Verify

variable {lim : Nat}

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
      ∃ i : Nat, rc.cvR.name =
        ((q.memberNames.head?).getD .anonymous).str s!"rec_{i + 1}" := by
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
    (h : checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env (.indDecl block nP) = .ok env') :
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
    rcases h2 rc hrc with ⟨t, ht, hn⟩ | ⟨i, hn⟩
    · exact ⟨t, ht, _, hn⟩
    · refine ⟨_, ?_, _, hn⟩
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

/-! ## The tolerated axiom's name -/

theorem checkBlockTeles_sorry {nP : Nat} :
    ∀ {mss : List MemberShape} {cvs : List (ConstantVal × Level)},
      checkBlockTeles (pureOps (.verified lim)) env nP mss = .ok cvs →
      ∀ ms ∈ mss, ms.cvT.name ≠ sorryAxName
  | [], _, _ => fun _ h => nomatch h
  | ms :: rest, cvs, h => by
    unfold checkBlockTeles at h
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    obtain ⟨qs, hqs, -⟩ := exceptBind_ok h
    obtain ⟨cvT, hn, -, -, hccv, -⟩ := checkBlockTele_shape hq
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [← hn]; exact Driver.Compose.checkConstantVal_sorry hccv
    · exact checkBlockTeles_sorry hqs m hm

private theorem rec_ne_sorry (i : Nat) : s!"rec_{i + 1}" ≠ "sorryAx" := by
  intro h
  have h := congrArg (fun s : String => s.toList.head?) h
  have e : (s!"rec_{i + 1}").toList = 'r' :: ("ec_".toList ++ (toString (i + 1)).toList) := by
    simp [toString, String.toList_append]
  simp only [e, List.head?_cons] at h
  exact absurd h (by decide)

/-- **An accepted record that declares `sorryAx` is an axiom.** -/
theorem checkDecl_sorry_axiom {d : Declaration}
    (h : checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env d = .ok env')
    (hn : sorryAxName ∈ d.names) : ∃ cv, d = .axiomDecl cv := by
  have hrun := (Semantics.checkDeclRun_ofEnvFactsK h).2.1
  have hK := (checkDecl_inv h).1
  cases d with
  | axiomDecl cv => exact ⟨cv, rfl⟩
  | defnDecl cv v hint | thmDecl cv v | opaqueDecl cv v =>
    simp only [checkDeclKind] at hK
    obtain ⟨u, hc, -⟩ := exceptBind_ok hK
    cases u
    exact absurd (List.mem_singleton.mp hn).symm (Driver.Compose.checkConstantVal_sorry hc)
  | quotDecl k cv =>
    have := Driver.Compose.quotAt_name_of_hit hrun.1
    rw [quotAt_name] at this
    rw [show cv.name = sorryAxName from (List.mem_singleton.mp hn).symm] at this
    exact absurd this (by cases k <;> decide)
  | indDecl block nP =>
    exfalso
    simp only [Semantics.DeclKindRun, Semantics.DeclIndRunDispatchK] at hrun
    obtain ⟨p, hp, -⟩ := checkDecl_blockRead h
    rw [hp] at hrun
    have hd := readBlock_declared hp
    -- the block's record names are its constants'
    have hn' : sorryAxName ∈ (blockConstants p).map (·.name) := by
      obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hn
      obtain ⟨ci, hci, hst⟩ := blockRecords_stored (checkDecl_blockRead h) c hc
      simp only [declConstants, hp] at hci
      exact List.mem_map.mpr ⟨ci, hci, (congrArg ConstantVal.name hst.1).trans hcn⟩
    rw [blockConstants_names] at hn'
    obtain ⟨ms, hms, -, -, hndC, -, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms,
      kinds, nfs, pos, st, isorts, out, -, hInd, hCtors, -, -, -, -, -, -, hRec, -, -, -, -, -⟩ := hrun
    obtain ⟨-, -, hnames, -, hctors⟩ := reduceMembers_inv hd hms
    obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, hp1, -, htele0, hteles, -⟩ := checkBlockInds_shape hInd
    subst hp1
    have hM : ∀ m ∈ ms, m.cvT.name ≠ sorryAxName := by
      intro m hm'
      change ms = ms0 :: rest at hm
      rw [hm] at hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · obtain ⟨cvT, hn, -, -, hccv, -⟩ := checkBlockTele_shape htele0
        rw [← hn]; exact Driver.Compose.checkConstantVal_sorry hccv
      · exact checkBlockTeles_sorry hteles m hm'
    rcases List.mem_append.mp hn' with hn' | hn'
    · rcases List.mem_append.mp hn' with hn' | hn'
      · obtain ⟨m, hm', he⟩ := List.mem_map.mp hn'
        rw [hd m hm'] at he
        have : sorryAxName ∈ ms.map (·.cvT.name) := by
          rw [hnames]; exact he ▸ List.mem_map_of_mem hm'
        obtain ⟨m', hm'', he'⟩ := List.mem_map.mp this
        exact hM m' hm'' he'
      · obtain ⟨c, hc, he⟩ := List.mem_map.mp hn'
        have hc' : c ∈ (ms.map (·.ctors)).flatten := by rw [hctors]; exact hc
        obtain ⟨_, hl, hc'⟩ := List.mem_flatten.mp hc'
        obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hl
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hm'
        obtain ⟨sortss, -, -, -, hall⟩ := hCtors.2 i m hi
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hc'
        obtain ⟨-, -, -, ⟨-, hccv⟩, -⟩ := hall j c c hj hj
        exact Driver.Compose.checkConstantVal_sorry hccv he
    · obtain ⟨rc, hrc, he⟩ := List.mem_map.mp hn'
      unfold checkBlockRec at hRec
      obtain ⟨R⟩ := genRecCheck_run hRec
      rcases (targetRecPins_names R.pins).2 rc hrc with ⟨t, -, hn⟩ | ⟨i, hn⟩
      · rw [he] at hn
        injection hn with _ h2
        exact absurd h2 (by decide)
      · rw [he] at hn
        injection hn with _ h2
        exact rec_ne_sorry i h2.symm

end ConLeche.Verify
