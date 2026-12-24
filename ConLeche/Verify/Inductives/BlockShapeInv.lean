module

public import ConLeche.Kernel.Inductives.BlockShape

public section

/-!
# The k-ary block recogniser, inverted

`readBlock` reads a block into a `BlockShape` at ANY number of
members and adds the recursor records' structural pin
(`ConLeche/Kernel/Inductives/BlockShape.lean`).  The inversions here
read back: the `isProp` pin, the block's level parameters carried by
every member and every constructor, the reserved-name exclusions, the
parameter count, and the MEMBERS themselves: the type formers zipped with their index counts, their
GROUP of constructors and their recursor record, in block order.

What the recogniser does NOT pin (#220) is
everything the recursor RECORDS claim: their names, their level
parameters, their argument sums and their rules.  The recursor stage throws on them
(`targetRecPins`, `blockRecLpsOk`, `targetRulePins`), so a block
whose recursor record is a stub is REJECTED by its own type and
constructors rather than declined.
-/

namespace ConLeche

/-! ## The members' counts -/

/-- The member-counts loop yields one count per member. -/
theorem blockMemberCounts_length {nPd k nC : Nat} {names : List Name}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)} :
    ∀ {cvTs : List ConstantVal} {m : Nat} {nIdxs : List Nat},
      blockMemberCounts nPd k nC names rs m cvTs = .ok nIdxs →
      nIdxs.length = cvTs.length := by
  intro cvTs
  induction cvTs with
  | nil =>
    intro m nIdxs h
    exact congrArg List.length (Except.ok.inj h).symm
  | cons cvT ts ih =>
    intro m nIdxs h
    rw [blockMemberCounts] at h
    dsimp only at h
    split at h
    · cases hm : blockMemberCounts nPd k nC names rs (m + 1) ts with
      | error e => rw [hm] at h; exact nomatch h
      | ok ns =>
        rw [hm] at h
        obtain rfl := Except.ok.inj h
        exact congrArg Nat.succ (ih hm)
    · exact nomatch h

/-! ## The grouping -/

/-- Every group is a sublist of the block's constructors: at ONE
member the group IS the list, at two or more it is the filter by
result head. -/
theorem mem_blockGroups {names lps : List Name} {nP k : Nat}
    {cs : List (ConstantVal × Nat)} {g : List (ConstantVal × Nat)}
    (hg : g ∈ blockGroups names lps nP k cs) {c : ConstantVal × Nat} (hc : c ∈ g) :
    c ∈ cs := by
  unfold blockGroups at hg
  split at hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact hc
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact (List.mem_filter.mp hc).1

/-- There is one group per member. -/
theorem blockGroups_length {names lps : List Name} {nP k : Nat}
    {cs : List (ConstantVal × Nat)} : (blockGroups names lps nP k cs).length = k := by
  unfold blockGroups
  split
  · next hk => rw [beq_iff_eq.mp hk]; rfl
  · simp

/-! ## The members list, as the recogniser builds it -/

/-- A member of the zipped members list carries one of the type
formers and one of the groups. -/
theorem blockMembers_mem {cvTs : List ConstantVal} {nIdxs : List Nat}
    {groups : List (List (ConstantVal × Nat))} {ms : MemberShape}
    (h : ms ∈ ((cvTs.zip nIdxs).zip groups).map
      (fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape))) :
    ms.cvT ∈ cvTs ∧ ms.ctors ∈ groups := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨cvT, nIdx⟩, g⟩ := a
  obtain ⟨h1, h2⟩ := List.of_mem_zip ha
  obtain ⟨h3, -⟩ := List.of_mem_zip h1
  exact ⟨h3, h2⟩

/-- The zipped members list reads back its three ingredients when they
are as long as the member list. -/
theorem blockMembers_proj {cvTs : List ConstantVal} :
    ∀ {nIdxs : List Nat} {groups : List (List (ConstantVal × Nat))},
      nIdxs.length = cvTs.length → groups.length = cvTs.length →
      (((cvTs.zip nIdxs).zip groups).map
          (fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape))).map (·.cvT) = cvTs ∧
      (((cvTs.zip nIdxs).zip groups).map
          (fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape))).map (·.nIdx) = nIdxs ∧
      (((cvTs.zip nIdxs).zip groups).map
          (fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape))).map (·.ctors) = groups := by
  intro nIdxs groups h1 h2
  have len : (cvTs.zip nIdxs).length = groups.length := by
    rw [List.length_zip, h1, h2, Nat.min_self]
  have eq := List.map_fst_zip (Nat.le_of_eq len)
  simp only [List.map_map]
  refine ⟨?_, ?_, List.map_snd_zip (Nat.le_of_eq len.symm)⟩
  · have fst := congrArg (List.map Prod.fst) eq
    rw [List.map_map] at fst
    exact fst.trans (List.map_fst_zip (Nat.le_of_eq h1.symm))
  · have snd := congrArg (List.map Prod.snd) eq
    rw [List.map_map] at snd
    exact snd.trans (List.map_snd_zip (Nat.le_of_eq h1))

/-! ## The recogniser -/

/-- **What `readBlock` pins of the block's data** (`readBlockShape_inv`, `readBlock_inv`).
The existential is the recogniser's
reading, verbatim: the split into type formers, constructors and recursor records, the
members' index counts, the members as the formers zipped with their
counts and their GROUP of constructors, and the RECURSORS as the
stream exports them, each with the member its MAJOR names
(`recTargetOf`).  The conjuncts before it are the consequences every
consumer reads: the parameter count, the `isProp` pin, the block's
level parameters on every member and every constructor, and the
elimination level parameter, which is
fresh at the large eliminator and `.anonymous` at the small one. -/
abbrev BlockShapeOk (nPd : Nat) (block : List ConstantInfo) (p : BlockShape) : Prop :=
  p.nP = nPd ∧
  p.isProp = (Level.isEquiv p.resSort .zero) ∧
  p.members ≠ [] ∧
  (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) ∧
  (∀ c ∈ p.allCtors, c.1.levelParams = p.lps) ∧
  (p.large = true → p.lps.contains p.elim = false) ∧
  (p.large = false → p.elim = Name.anonymous) ∧
  ∃ (cvTs : List ConstantVal) (cs : List (ConstantVal × Nat × Nat))
    (rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)) (nIdxs : List Nat),
    blockSplit block = some (cvTs, cs, rs) ∧
    cvTs.length = p.k ∧ rs.length = p.recs.length ∧ nIdxs.length = p.k ∧
    blockMemberCounts nPd p.k cs.length p.memberNames rs 0 cvTs = .ok nIdxs ∧
    (∀ c ∈ cs, c.2.1 = p.nP) ∧
    p.members = ((cvTs.zip nIdxs).zip
        (blockGroups p.memberNames p.lps p.nP p.k
            (cs.map fun c => (c.1, c.2.2)))).map
      (fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩) ∧
    p.recs = rs.map (fun r =>
      ⟨r.1, r.2.2.1, r.2.1, recTargetOf p.memberNames r.2.1 r.1.type,
        r.2.2.2.2, r.2.2.2.1⟩)

/-- The shared tail of `readBlock_inv`: everything below the
eliminator reading, which the two branches differ in only by `elim`
and `large`. -/
private theorem readBlock_inv_aux {nPd : Nat} {block : List ConstantInfo}
    {p : BlockShape} {cvT0 : ConstantVal} {cvTs' : List ConstantVal}
    {cs : List (ConstantVal × Nat × Nat)}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)} {nIdxs : List Nat}
    (hsp : blockSplit block = some (cvT0 :: cvTs', cs, rs))
    (hmc : blockMemberCounts nPd (cvT0 :: cvTs').length cs.length
      ((cvT0 :: cvTs').map (·.name)) rs 0 (cvT0 :: cvTs') = .ok nIdxs)
    (hlpsAll : ∀ c ∈ cvT0 :: cvTs', c.levelParams = cvT0.levelParams)
    (hcs : ∀ c ∈ cs, c.2.1 = nPd ∧ c.1.levelParams = cvT0.levelParams)
    (hnP : p.nP = nPd)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero))
    (hlargeT : p.large = true → cvT0.levelParams.contains p.elim = false)
    (hlargeF : p.large = false → p.elim = Name.anonymous)
    (hmembers : p.members = (((cvT0 :: cvTs').zip nIdxs).zip
        (blockGroups ((cvT0 :: cvTs').map (·.name)) cvT0.levelParams nPd
            (cvT0 :: cvTs').length (cs.map fun c => (c.1, c.2.2)))).map
      (fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩))
    (hrecs : p.recs = rs.map fun r =>
      ⟨r.1, r.2.2.1, r.2.1, recTargetOf ((cvT0 :: cvTs').map (·.name)) r.2.1 r.1.type,
        r.2.2.2.2, r.2.2.2.1⟩) :
    BlockShapeOk nPd block p := by
  have hlenN := blockMemberCounts_length hmc
  obtain ⟨e1, e2, e3⟩ := blockMembers_proj (cvTs := cvT0 :: cvTs') (nIdxs := nIdxs)
    (groups := blockGroups ((cvT0 :: cvTs').map (·.name)) cvT0.levelParams nPd
      (cvT0 :: cvTs').length (cs.map fun c => (c.1, c.2.2)))
    hlenN blockGroups_length
  rw [← hmembers] at e1 e2 e3
  -- the block's data, read back off the members list
  have hk : p.k = (cvT0 :: cvTs').length := by
    have hl := congrArg List.length e1
    simp only [List.length_map] at hl
    rw [BlockShape.k]; exact hl
  have hhd : p.members.head?.map (fun ms => ms.cvT) = some cvT0 := by
    rw [← List.head?_map, e1]; rfl
  have hne : p.members ≠ [] := by
    intro hnil
    rw [hnil] at hhd
    exact nomatch hhd
  have hlpsP : p.lps = cvT0.levelParams := by
    unfold BlockShape.lps
    cases hm : p.members with
    | nil => rw [hm] at hhd; exact nomatch hhd
    | cons ms rest =>
      rw [hm] at hhd
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhd
      simp [hhd]
  have hnames : p.memberNames = (cvT0 :: cvTs').map (·.name) := by
    rw [BlockShape.memberNames, ← e1, List.map_map]
    rfl
  have hlenR : rs.length = p.recs.length := by rw [hrecs, List.length_map]
  refine ⟨hnP, hisProp, hne, ?_, ?_, ?_, hlargeF, cvT0 :: cvTs', cs, rs, nIdxs, hsp,
    hk.symm, hlenR, hlenN.trans hk.symm, ?_, ?_, ?_, ?_⟩
  · -- every member carries the block's level parameters
    intro ms hms
    obtain ⟨hT, -⟩ := blockMembers_mem (hmembers ▸ hms)
    exact (hlpsAll _ hT).trans hlpsP.symm
  · -- every constructor carries them too
    intro c hc
    obtain ⟨g, hg, hcg⟩ := List.mem_flatten.mp hc
    rw [e3] at hg
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (mem_blockGroups hg hcg)
    exact ((hcs c' hc').2).trans hlpsP.symm
  · intro hl; rw [hlpsP]; exact hlargeT hl
  · rw [hk, hnames]; exact hmc
  · intro c hc; rw [hnP]; exact (hcs c hc).1
  · rw [hnames, hlpsP, hnP, hk]; exact hmembers
  · rw [hnames]; exact hrecs

/-- **`readBlockShape` pins the block's data** (`BlockShapeOk`). -/
theorem readBlockShape_inv {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlockShape nPd block = .ok p) :
    BlockShapeOk nPd block p := by
  unfold readBlockShape at h
  split at h
  · rename_i cvTs cs rs splitOk
    cases cvTs with
    | nil => exact nomatch h
    | cons cv rest =>
      cases rs with
      | nil => exact nomatch h
      | cons r rs =>
        have ⟨cvR, mI, rP, k, rules⟩ := r
        dsimp only at h
        split at h
        · exact nomatch h
        rename_i nIdxs count
        split at h
        · exact nomatch h
        rename_i levels
        split at h
        · exact nomatch h
        rename_i params
        split at h
        · exact nomatch h
        rename_i ctorLevels
        have members : ∀ c ∈ cv :: rest, c.levelParams = cv.levelParams := fun c hc => by
          simpa using List.find?_eq_none.mp levels c hc
        have ctors : ∀ c ∈ cs, c.2.1 = nPd ∧ c.1.levelParams = cv.levelParams := fun c hc => by
          have hp := List.find?_eq_none.mp params c hc
          have hl := List.find?_eq_none.mp ctorLevels c hc
          exact ⟨by simpa using hp, by simpa using hl⟩
        split at h
        · rename_i u hu
          obtain rfl := Except.ok.inj h
          refine readBlock_inv_aux splitOk count members ctors rfl rfl (fun _ => ?_) (fun h => nomatch h) rfl rfl
          generalize cvR.levelParams = lps at hu
          cases lps with
          | nil => exact nomatch hu
          | cons l ls =>
            dsimp only at hu
            split at hu
            · rename_i yes
              obtain rfl := Option.some.inj hu
              simpa using (Bool.and_eq_true_iff.mp yes).2
            · exact nomatch hu
        · obtain rfl := Except.ok.inj h
          exact readBlock_inv_aux splitOk count members ctors rfl rfl (fun h => nomatch h) (fun _ => rfl) rfl rfl
  · exact nomatch h

/-- **`readBlock` is the shape with the declared flags.** -/
theorem readBlock_shape {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nPd block = .ok p) :
    ∃ p₀, readBlockShape nPd block = .ok p₀ ∧ p = { p₀ with flags := blockFlagsOf block } := by
  unfold readBlock at h
  cases h₀ : readBlockShape nPd block with
  | error e => rw [h₀] at h; exact nomatch h
  | ok p₀ =>
    rw [h₀] at h
    exact ⟨p₀, rfl, (Except.ok.inj h).symm⟩

/-- **`readBlock` pins the block's data** (`BlockShapeOk`). -/
theorem readBlock_inv {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nPd block = .ok p) :
    BlockShapeOk nPd block p := by
  obtain ⟨p₀, h₀, rfl⟩ := readBlock_shape h
  exact readBlockShape_inv (p := p₀) h₀

/-- The recogniser's members stand at their declared formers. -/
theorem readBlock_declared {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nPd block = .ok p) : ∀ ms ∈ p.members, ms.declared = ms.cvT := by
  obtain ⟨-, -, -, -, -, -, -, _, _, _, _, -, -, -, -, -, -, hmem, -⟩ :=
    readBlock_inv h
  intro ms hms
  rw [show p.members = _ from hmem] at hms
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hms
  rfl

/-! ## The recogniser's constants are the block's -/

theorem blockSplitRecs_mem :
    ∀ {block : List ConstantInfo} {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
      blockSplitRecs block = some rs →
      ∀ r ∈ rs, .recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ block
  | [], rs, h, r, hr => by
    simp only [blockSplitRecs, Option.some.injEq] at h
    subst h; exact nomatch hr
  | .recInfo cvR mI rP isK rules :: rest, rs, h, r, hr => by
    simp only [blockSplitRecs, Option.map_eq_some_iff] at h
    obtain ⟨rs', h', rfl⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (blockSplitRecs_mem h' r hr)
  | .axiomInfo .. :: _, _, h, _, _ | .defnInfo .. :: _, _, h, _, _ | .thmInfo .. :: _, _, h, _, _
  | .indInfo .. :: _, _, h, _, _ | .ctorInfo .. :: _, _, h, _, _ => nomatch h

theorem blockSplitCtors_mem :
    ∀ {block : List ConstantInfo} {cs : List (ConstantVal × Nat × Nat)}
      {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
      blockSplitCtors block = some (cs, rs) →
      (∀ c ∈ cs, ∃ T, .ctorInfo c.1 c.2.1 c.2.2 T ∈ block) ∧
        ∀ r ∈ rs, .recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ block
  | .ctorInfo cvC nP nF T :: rest, cs, rs, h => by
    simp only [blockSplitCtors, Option.map_eq_some_iff] at h
    obtain ⟨⟨cs', rs'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hc, hr⟩ := blockSplitCtors_mem h'
    refine ⟨fun c hc' => ?_, fun r hr' => List.mem_cons_of_mem _ (hr r hr')⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨T, List.mem_cons_self⟩
    · obtain ⟨T, hT⟩ := hc c hc'
      exact ⟨T, List.mem_cons_of_mem _ hT⟩
  | [], cs, rs, h | .recInfo .. :: _, cs, rs, h | .axiomInfo .. :: _, cs, rs, h
  | .defnInfo .. :: _, cs, rs, h | .thmInfo .. :: _, cs, rs, h | .indInfo .. :: _, cs, rs, h => by
    simp only [blockSplitCtors] at h
    obtain ⟨rs', h', he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨fun c hc => (nomatch hc), blockSplitRecs_mem h'⟩

theorem blockSplit_mem :
    ∀ {block : List ConstantInfo} {cvTs : List ConstantVal} {cs : List (ConstantVal × Nat × Nat)}
      {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
      blockSplit block = some (cvTs, cs, rs) →
      (∀ cv ∈ cvTs, ∃ caps, .indInfo cv caps ∈ block) ∧
      (∀ c ∈ cs, ∃ T, .ctorInfo c.1 c.2.1 c.2.2 T ∈ block) ∧
        ∀ r ∈ rs, .recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ block
  | .indInfo cvT caps :: rest, cvTs, cs, rs, h => by
    simp only [blockSplit, Option.map_eq_some_iff] at h
    obtain ⟨⟨cvTs', cs', rs'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hT, hc, hr⟩ := blockSplit_mem h'
    refine ⟨fun cv hcv => ?_, fun c hc' => ?_, fun r hr' => List.mem_cons_of_mem _ (hr r hr')⟩
    · rcases List.mem_cons.mp hcv with rfl | hcv
      · exact ⟨caps, List.mem_cons_self⟩
      · obtain ⟨c, h⟩ := hT cv hcv
        exact ⟨c, List.mem_cons_of_mem _ h⟩
    · obtain ⟨T, hT⟩ := hc c hc'
      exact ⟨T, List.mem_cons_of_mem _ hT⟩
  | [], cvTs, cs, rs, h | .recInfo .. :: _, cvTs, cs, rs, h | .axiomInfo .. :: _, cvTs, cs, rs, h
  | .defnInfo .. :: _, cvTs, cs, rs, h | .thmInfo .. :: _, cvTs, cs, rs, h
  | .ctorInfo .. :: _, cvTs, cs, rs, h => by
    simp only [blockSplit] at h
    obtain ⟨⟨cs', rs'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨fun cv hcv => (nomatch hcv), blockSplitCtors_mem h'⟩

/-- **The recogniser's members, constructors and recursors are the block's records.** -/
theorem readBlock_mem {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nPd block = .ok p) :
    (∀ ms ∈ p.members, ∃ caps, .indInfo ms.declared caps ∈ block) ∧
    (∀ c ∈ p.allCtors, ∃ nP T, .ctorInfo c.1 nP c.2 T ∈ block) ∧
    ∀ rc ∈ p.recs, .recInfo rc.cvR rc.mI rc.rP rc.isK rc.rules ∈ block := by
  have hd := readBlock_declared h
  obtain ⟨-, -, -, -, -, -, -, cvTs, cs, rs, nIdxs, hsp, -, -, -, -, -, hmem, hrecs⟩ :=
    readBlock_inv h
  obtain ⟨hT, hc, hr⟩ := blockSplit_mem hsp
  refine ⟨fun ms hms => ?_, fun c hc' => ?_, fun rc hrc => ?_⟩
  · rw [hd ms hms]
    rw [hmem] at hms
    exact hT _ (blockMembers_mem hms).1
  · obtain ⟨g, hg, hcg⟩ := List.mem_flatten.mp hc'
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
    rw [hmem] at hms
    obtain ⟨c', hc'', rfl⟩ := List.mem_map.mp (mem_blockGroups (blockMembers_mem hms).2 hcg)
    exact ⟨_, hc c' hc''⟩
  · rw [hrecs] at hrc
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hrc
    exact hr r hr'

/-- The same by name. -/
theorem readBlock_names {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nPd block = .ok p) :
    (∀ ms ∈ p.members, ∃ b ∈ block, b.name = ms.declared.name) ∧
    (∀ c ∈ p.allCtors, ∃ b ∈ block, b.name = c.1.name) ∧
    (∀ rc ∈ p.recs, ∃ b ∈ block, b.name = rc.cvR.name) := by
  have ⟨hm, hc, hr⟩ := readBlock_mem h
  exact ⟨fun ms h => have ⟨_, h⟩ := hm ms h; ⟨_, h, rfl⟩,
    fun c h => have ⟨_, _, h⟩ := hc c h; ⟨_, h, rfl⟩, fun rc h => ⟨_, hr rc h, rfl⟩⟩

/-- The members that may have projections, from position `i` on, are a sublist. -/
theorem projMembersFrom_sublist (p : BlockShape) :
    ∀ (i : Nat) (l : List MemberShape), (projMembersFrom p i l).Sublist l
  | _, [] => .slnil
  | i, a :: l => by
    unfold projMembersFrom
    split
    · exact (projMembersFrom_sublist p (i + 1) l).cons_cons a
    · exact (projMembersFrom_sublist p (i + 1) l).cons a

/-- The members that may have projections are members. -/
theorem mem_projMembersFrom {p : BlockShape} {m : MemberShape} :
    ∀ {i : Nat} {l : List MemberShape}, m ∈ projMembersFrom p i l → m ∈ l :=
  fun {i l} h => (projMembersFrom_sublist p i l).subset h

theorem mem_projMembers {p : BlockShape} {m : MemberShape} (h : m ∈ p.projMembers) :
    m ∈ p.members :=
  mem_projMembersFrom h

end ConLeche
