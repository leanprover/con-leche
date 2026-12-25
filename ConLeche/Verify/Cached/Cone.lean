module

public import ConLeche.Cached.Justify
public import ConLeche.Verify.Justify
import ConLeche.Verify.Closure
import ConLeche.Verify.InstLevels
import ConLeche.Verify.EnvBound
import ConLeche.Verify.Cached.DeclNames
import ConLeche.Verify.Cached.IndWalksC
import ConLeche.Verify.Cached.Mates
import ConLeche.Verify.Cached.NeedsC

/-!
# The cached justification is the specification's

`justifyWhy_iff`: over the indices of the two environments, `justifyWhy` finds no objection exactly
where the solution justifies the statement (`Solution.justifies`).  Its comparisons are the
specification's (`refinesC_eq`, `sameStatementC_eq`), what it follows from a constant has the same
members (`mem_entryNeedsC`), and its walk compares each name once: an accepted walk leaves a shared
cone, and over a shared cone it accepts, within the number of the solution's names.
-/

public section

namespace ConLeche.Cached

open ConLeche

/-! ## The comparisons -/

theorem ConstantVal.beqP_eq (a b : ConstantVal) : a.beqP b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [ConstantVal.beqP]
  · rw [decide_eq_false h, Bool.eq_false_iff]; exact fun h' => h (ConstantVal.eq_of_beqP h')

private theorem listBeqBy_self {α : Type} {f : α → α → Bool} (hf : ∀ a, f a a = true) :
    ∀ l : List α, listBeqBy f l l = true
  | [] => rfl
  | a :: l => by simp [listBeqBy, hf a, listBeqBy_self hf l]

private theorem recRule_beqP_self (r : RecRule) : r.beqP r = true := by
  have : r.fire.beqP r.fire = true := by cases r.fire <;> simp [RecRuleFire.beqP]
  simp [RecRule.beqP, this]

theorem ConstantInfo.beqP_eq (a b : ConstantInfo) : a.beqP b = decide (a = b) := by
  by_cases h : a = b
  · subst h
    have hv : ∀ v : ConstantVal, v.beqP v = true := fun v => by rw [ConstantVal.beqP_eq]; simp
    cases a <;> simp [ConstantInfo.beqP, hv, listBeqBy_self recRule_beqP_self]
  · rw [decide_eq_false h, Bool.eq_false_iff]; exact fun h' => h (ConstantInfo.eq_of_beqP h')

theorem tableBeqP_eq (a b : Option ProjTable) : tableBeqP a b = decide (a = b) := by
  cases a with
  | none => cases b <;> simp [tableBeqP]
  | some a =>
    cases b with
    | none => simp [tableBeqP]
    | some b =>
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
      rw [Bool.eq_iff_iff]
      simp [tableBeqP, ProjTable.beqP, and_assoc]

private theorem atLps_self (cv : ConstantVal) : cv.atLps cv.levelParams = cv := by
  unfold ConstantVal.atLps; rw [Expr.instantiateLevelParams_self]

/-- The cached comparison of two statements is the specification's. -/
theorem sameStatementC_eq (cv cv' : ConstantVal) : sameStatementC cv cv' = sameStatement cv cv' := by
  unfold sameStatementC sameStatement
  rw [ConstantVal.beqP_eq, ← ConstantVal.atLps_eq_atLpsC, ConstantVal.beqP_eq]
  by_cases h : cv.levelParams = cv'.levelParams
  · rw [ite_eq_left (by simpa using h)]
    by_cases he : cv' = cv
    · simp [he]
    · have : ¬ cv'.atLps cv.levelParams = cv := by rw [h, atLps_self]; exact he
      simp [he, this, Ne.symm he]
  · rw [ite_eq_right (by simpa using h)]
    have he : ¬ cv' = cv := fun he => h (by rw [he])
    simp [he]

private theorem info_atLps_self {ci : ConstantInfo} (hk : ci.isStmtKind = true) :
    ci.atLps ci.toConstantVal.levelParams = ci := by
  cases ci with
  | axiomInfo cv | thmInfo cv => exact congrArg _ (atLps_self cv)
  | defnInfo cv v h =>
    simp only [ConstantInfo.atLps, ConstantInfo.toConstantVal, atLps_self,
      Expr.instantiateLevelParams_self]
  | _ => exact nomatch hk

theorem copyOfC_eq (ci' ci : ConstantInfo) : copyOfC ci' ci = copyOf ci' ci := by
  unfold copyOfC copyOf
  dsimp only
  rw [ConstantInfo.beqP_eq, ← ConstantInfo.atLps_eq_atLpsC, ConstantInfo.beqP_eq]
  by_cases h : ci.toConstantVal.levelParams = ci'.toConstantVal.levelParams
  · rw [ite_eq_left (by simpa using h)]
    by_cases he : ci' = ci
    · simp [he]
    · by_cases hk : ci'.isStmtKind = true
      · have : ¬ ci'.atLps ci.toConstantVal.levelParams = ci := by rw [h, info_atLps_self hk]; exact he
        simp [he, this, Ne.symm he]
      · simp [he, Ne.symm he, hk]
  · rw [ite_eq_right (by simpa using h)]
    have he : ¬ ci' = ci := fun he => h (by rw [he])
    simp [he]

/-- The cached comparison of two constants is the specification's. -/
theorem refinesC_eq (ci ci' : ConstantInfo) : refinesC ci ci' = refines ci ci' := by
  unfold refinesC refines
  cases ci <;> simp only [copyOfC_eq]

/-! ## What the justification follows -/

/-- **The index of a solution**: its environment's, and the mates of the input's blocks. -/
structure SolutionC.Of (J : SolutionC) (S : Solution) : Prop where
  idx : J.idx = mkFEnv S.env
  mates : ∀ n m, m ∈ J.mates.getD n #[] ↔ m ∈ S.mates n

theorem solutionOfC_of (e : Env) (ds : Array Declaration) :
    SolutionC.Of ⟨mkFEnv e, recordMates ds⟩ ⟨e, ds.toList⟩ where
  idx := rfl
  mates n m := by
    rw [mem_recordMates]
    simp only [Solution.mates, List.mem_flatMap]
    constructor
    · rintro ⟨block, nP, h1, h2, h3⟩
      exact ⟨_, h1, by simpa [List.contains_eq_mem, h2] using h3⟩
    · rintro ⟨d, h1, h2⟩
      cases d with
      | indDecl block nP =>
        simp only at h2
        split at h2
        · next hc => exact ⟨block, nP, h1, by simpa using hc, h2⟩
        · exact nomatch h2
      | _ => exact nomatch h2

variable {J : SolutionC} {S : Solution}

private theorem lists_former {x : NeedsSt} {L : List Name} (h : Lists x L) (ci : ConstantInfo) :
    Lists (match ci with
      | .indInfo _ caps => x.names (caps.ctors ++ caps.all.map (fun m : Name => m.str "rec"))
      | _ => x) (L ++ match ci with
      | .indInfo _ caps => caps.ctors ++ caps.all.map (·.str "rec")
      | _ => []) := by
  cases ci with
  | indInfo cv caps => exact h.names _
  | _ => simpa using h

/-- What the cached justification follows from a constant has the specification's members. -/
theorem mem_entryNeedsC (hJ : J.Of S) {findT : Name → Option ProjTable} {ci : ConstantInfo}
    {n : Name} : n ∈ entryNeedsC J.mates findT ci ↔ n ∈ S.entryNeeds findT ci := by
  have h := ((lists_former (Lists.const ci Lists.empty) ci).names
    (J.mates.getD ci.toConstantVal.name #[]).toList).congr (L' := ci.needs ++ (match ci with
      | .indInfo _ caps => caps.ctors ++ caps.all.map (·.str "rec")
      | _ => []) ++ S.mates ci.toConstantVal.name) fun m => by
    simp only [List.nil_append, List.mem_append, Array.mem_toList_iff, hJ.mates]
  unfold entryNeedsC Solution.entryNeeds
  cases ht : findT ci.toConstantVal.name with
  | none => dsimp only; rw [List.append_nil]; exact h.mem n
  | some t => exact (Lists.table t h).mem n

variable {E : Env}

/-- One comparison of the walk. -/
private theorem shares_eq (hJ : J.Of S) {n : Name} {ci ci' : ConstantInfo}
    (h1 : E.find? n = some ci) (h2 : J.idx.find? n = some ci') :
    (refinesC ci ci' && tableBeqP (E.findTable? n) (J.idx.findTable? n)) = S.shares E n := by
  rw [hJ.idx, mkFEnv_find?] at h2
  rw [refinesC_eq, tableBeqP_eq, hJ.idx, mkFEnv_findTable?]
  unfold Solution.shares
  simp only [h1, h2]

private theorem not_shares (hJ : J.Of S) {n : Name}
    (h : ∀ ci ci', E.find? n = some ci → J.idx.find? n = some ci' → False) :
    S.shares E n = false := by
  rw [Bool.eq_false_iff]
  intro hs
  obtain ⟨ci, ci', h1, h2, -⟩ := Solution.shares_iff.mp hs
  exact h ci ci' h1 (by rw [hJ.idx, mkFEnv_find?]; exact h2)

private theorem follows_eq {n : Name} {ci : ConstantInfo} (h : E.find? n = some ci) :
    S.follows E n = S.entryNeeds E.findTable? ci := by
  unfold Solution.follows; rw [h]

/-! ## The walk -/

/-- **The walk's accept leaves a cone**, but for the names already compared. -/
private theorem coneGo_sound (hJ : J.Of S) (fuel : Nat) (seen : Std.HashSet Name) (work : List Name) :
    coneGo J E.find? E.findTable? fuel seen work = none →
      ∃ T : Name → Prop, (∀ n ∈ work, seen.contains n = true ∨ T n) ∧
        ∀ n, T n → S.shares E n = true ∧ ∀ m ∈ S.follows E n, seen.contains m = true ∨ T m := by
  induction fuel, seen, work using coneGo.induct (J := J) (find := E.find?) (findT := E.findTable?) with
  | case1 fuel seen =>
    intro _
    exact ⟨fun _ => False, ⟨fun _ h => absurd h List.not_mem_nil, fun _ (h : False) => h.elim⟩⟩
  | case2 fuel seen n work hs ih =>
    intro h
    rw [coneGo.eq_def] at h
    simp only [hs, ↓reduceIte] at h
    obtain ⟨T, hw, hT⟩ := ih h
    refine ⟨T, fun x hx => ?_, hT⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl hs
    · exact hw x hx
  | case3 seen n work hs =>
    intro h
    rw [coneGo.eq_def] at h
    simp only [hs] at h
    exact nomatch h
  | case4 seen n work hs fuel ci ci' hf' hf hok ih =>
    intro h
    rw [coneGo.eq_def] at h
    simp only [hs, hf, hf', hok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨T, hw, hT⟩ := ih h
    have hins : ∀ x, (seen.insert n).contains x = true → seen.contains x = true ∨ x = n := by
      intro x hx
      rw [Std.HashSet.contains_insert] at hx
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · exact .inr (eq_of_beq hx).symm
      · exact .inl hx
    have lift : ∀ {x}, (seen.insert n).contains x = true ∨ T x →
        seen.contains x = true ∨ T x ∨ x = n := fun h => by
      rcases h with h | h
      · exact (hins _ h).imp_right .inr
      · exact .inr (.inl h)
    refine ⟨fun x => T x ∨ x = n, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inr rfl)
      · exact lift (hw x (List.mem_append_right _ hx))
    · rcases hx with hx | rfl
      · exact ⟨(hT x hx).1, fun m hm => lift ((hT x hx).2 m hm)⟩
      · refine ⟨(shares_eq hJ hf hf').symm.trans hok, fun m hm => ?_⟩
        rw [follows_eq hf, ← mem_entryNeedsC hJ, ← Array.mem_toList_iff] at hm
        exact lift (hw m (List.mem_append_left _ hm))
  | case5 seen n work hs fuel ci ci' hf' hf hok =>
    intro h
    rw [coneGo.eq_def] at h
    simp only [hs, hf, hf', Bool.false_eq_true, ↓reduceIte] at h
    simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  | case6 seen n work hs fuel hne =>
    intro h
    rw [coneGo.eq_def] at h
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h

/-- **Over a shared cone the walk accepts**, with fuel for the solution's names not yet compared. -/
private theorem coneGo_complete (hJ : J.Of S) {T : Name → Prop} (hT : S.Cone E T) {K : List Name}
    (hK : ∀ n ci, J.idx.find? n = some ci → n ∈ K) (fuel : Nat) (seen : Std.HashSet Name)
    (work : List Name) : (∀ n ∈ work, seen.contains n = true ∨ T n) →
      K.countP (fun k => !seen.contains k) ≤ fuel →
      coneGo J E.find? E.findTable? fuel seen work = none := by
  have two : ∀ {n}, T n → ∃ ci ci', E.find? n = some ci ∧ J.idx.find? n = some ci' := fun h => by
    obtain ⟨ci, ci', h1, h2, -⟩ := Solution.shares_iff.mp (hT _ h).1
    exact ⟨ci, ci', h1, by rw [hJ.idx, mkFEnv_find?]; exact h2⟩
  induction fuel, seen, work using coneGo.induct (J := J) (find := E.find?) (findT := E.findTable?) with
  | case1 fuel seen => intro _ _; rw [coneGo.eq_def]
  | case2 fuel seen n work hs ih =>
    intro hw hc
    rw [coneGo.eq_def]
    simp only [hs, ↓reduceIte]
    exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hc
  | case3 seen n work hs =>
    intro hw hc
    obtain ⟨_, ci', -, h2⟩ := two ((hw n List.mem_cons_self).resolve_left hs)
    have := List.countP_eq_zero.mp (Nat.le_zero.mp hc) n (hK n ci' h2)
    simp [hs] at this
  | case4 seen n work hs fuel ci ci' hf' hf hok ih =>
    intro hw hc
    rw [coneGo.eq_def]
    simp only [hs, hf, hf', hok, Bool.false_eq_true, ↓reduceIte]
    have hTn : T n := (hw n List.mem_cons_self).resolve_left hs
    refine ih (fun x hx => ?_) ?_
    · rcases List.mem_append.mp hx with hx | hx
      · refine .inr ((hT n hTn).2 x ?_)
        rw [follows_eq hf, ← mem_entryNeedsC hJ, ← Array.mem_toList_iff]; exact hx
      · refine (hw x (List.mem_cons_of_mem _ hx)).imp_left fun h => ?_
        rw [Std.HashSet.contains_insert]; simp [h]
    · have := countP_lt (p := fun k => !seen.contains k) (q := fun k => !(seen.insert n).contains k)
        (x := n) (fun a ha => by
          simp only [Bool.not_eq_true', Std.HashSet.contains_insert, Bool.or_eq_false_iff] at ha ⊢
          exact ha.2) (by simpa using hs) (by simp) (hK n ci' hf')
      omega
  | case5 seen n work hs fuel ci ci' hf' hf hok =>
    intro hw _
    have := (hT n ((hw n List.mem_cons_self).resolve_left hs)).1
    exact absurd ((shares_eq hJ hf hf').trans this) hok
  | case6 seen n work hs fuel hne =>
    intro hw _
    obtain ⟨ci, ci', h1, h2⟩ := two ((hw n List.mem_cons_self).resolve_left hs)
    exact (hne ci ci' h1 h2).elim

/-- **The cached justification finds no objection exactly where the specification's accepts**, at an
index of the input that answers as its environment. -/
theorem justifyWhy_iff (hJ : J.Of S) {fe : FEnv} (hf : fe.find? = E.find?)
    (ht : fe.findTable? = E.findTable?) {cv : ConstantVal} :
    justifyWhy J fe cv = none ↔ S.justifies E cv = true := by
  rw [Solution.justifies_iff]
  unfold justifyWhy Solution.Justified
  have hS : J.idx.find? cv.name = S.env.find? cv.name := by rw [hJ.idx, mkFEnv_find?]
  rw [hS, hf, ht]
  have he : ∀ x, ({} : Std.HashSet Name).contains x = false := fun x => by simp
  cases S.env.find? cv.name with
  | none => simp
  | some c =>
    simp only [sameStatementC_eq, Option.some.injEq, exists_eq_left']
    cases hs : sameStatement cv c.toConstantVal with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      constructor
      · intro h
        split at h
        · next hc =>
          obtain ⟨T, hw, hT⟩ := coneGo_sound hJ _ _ _ hc
          refine ⟨T, fun n hn => ⟨(hT n hn).1, fun m hm => ?_⟩, fun n hn => ?_⟩
          · exact ((hT n hn).2 m hm).resolve_left (by rw [he]; exact Bool.false_ne_true)
          · exact (hw n (Array.mem_toList_iff.mpr (mem_needsGo.mpr hn))).resolve_left
              (by rw [he]; exact Bool.false_ne_true)
        · exact nomatch h
      · rintro ⟨T, hT, hn⟩
        have hK : ∀ n ci, J.idx.find? n = some ci → n ∈ J.idx.idx.keys := fun n ci h => by
          rw [hJ.idx, mkFEnv_find?] at h
          rw [Std.HashMap.mem_keys, hJ.idx]
          refine Std.HashMap.mem_iff_isSome_getElem?.mpr ?_
          have : (mkFEnv S.env).idx[n]? = some ci := by
            show (mkIdxGo S.env.consts)[n]? = _
            rw [mkIdxGo_getElem?]; exact h
          rw [this]; rfl
        rw [coneGo_complete hJ hT hK _ _ _
          (fun n h => .inr (hn n (mem_needsGo.mp (Array.mem_toList_iff.mp h))))
          (Nat.le_succ_of_le (Nat.le_trans List.countP_le_length (Nat.le_of_eq Std.HashMap.length_keys)))]

/-! ## The records -/

theorem sideRecordC_eq (d : Declaration) : sideRecordC d = sideRecord d := by
  cases d <;> simp only [sideRecordC, sideRecord, Expr.mentionsAnyConstC_spec]

/-- **The records a run checks are the specification's.** -/
theorem sideRecordsC_toList (justify : Option Env) (ds : Array Declaration) :
    (sideRecordsC justify ds).toList = sideRecords justify ds.toList := by
  cases justify with
  | none => rfl
  | some e => simp [sideRecordsC, sideRecords, sideRecordC_eq]

end ConLeche.Cached
