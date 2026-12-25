module

public import ConLeche.Driver.CheckMain
public import ConLeche.Verify.Frontend.Olean.Files
public import ConLeche.Verify.Cached.Fill

/-!
# An `--olean` run, in the model (task #481)

An `--olean` run reads a theorem's value in its check, through the class.  On a snapshot,
every reference therefore stands for one value, the specification's (`ValueAt`, `fillOf`),
and what an exit 0 means is about the records with those values in place:

* `readValue_spec`: a value read is `ValueAt` of its reference, from any state a worker can
  reach (`CacheOK`), over any frontier that holds only the specification's values;
* `oleanStep_spec`: a job that passes has passed on the record holding the value
  (`JobFact`), which is the check phase's whole contribution;
* `checkOleansG_accept`: all the jobs passing is an accept of `checkDecls` over the records
  with their values in place, since the index does not read a theorem's value
  (`buildIndex_fill`);
* `checkMainG_oleans_accept`: the same from the driver's run.

That those records are the specification's own is `readOleansAt_filled`
(`ConLeche/Verify/Frontend/Olean/Files.lean`): a theorem's record, with its value in place, is
the constant the specification reads off that module's files (`constSpec`), its statement and
its proof.
-/

public section

namespace ConLeche.Driver

open ConLeche Frontend.Olean Cached

/-- **A reference, with what it stands for on a snapshot put in its place.** -/
noncomputable def fillOf (sp : Roots) (fs : FS) (values : Array ModRef) : Expr → Expr
  | .bvar code =>
    open Classical in
    if h : ∃ e, ValueAt sp fs values code e then h.choose else .bvar code
  | e => e

theorem fillOf_other {sp : Roots} {fs : FS} {values : Array ModRef} {e : Expr}
    (h : ∀ code, e ≠ .bvar code) : fillOf sp fs values e = e := by
  cases e with
  | bvar code => exact absurd rfl (h code)
  | _ => rfl

theorem fillOf_value {sp : Roots} {fs : FS} {values : Array ModRef} {code : Nat} {e : Expr}
    (h : ValueAt sp fs values code e) : fillOf sp fs values (.bvar code) = e := by
  have hex : ∃ e, ValueAt sp fs values code e := ⟨e, h⟩
  simp only [fillOf, hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

/-! ## A worker's state -/

/-- **What a worker's kept region is**: its module's, on the snapshot. -/
def CacheOK (sp : Roots) (fs : FS) (values : Array ModRef) (c : ValueCache) : Prop :=
  ∀ r, c.region = some r → ∃ md f a, values[c.idx]? = some md ∧
    ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
    f.viewRegion .private = some (r, a)

theorem cacheOK_empty {sp : Roots} {fs : FS} {values : Array ModRef} :
    CacheOK sp fs values {} := fun r h => by simp at h

/-- **The values through roots read off the snapshot are the search path's.** -/
theorem fillOf_roots {fs : FS} {R : Roots} (hR : R.Ok fs) (values : Array ModRef) :
    fillOf R fs values = fillOf R.bare fs values := by
  funext x
  cases x <;> simp only [fillOf]
  rw [ValueAt.roots hR]

/-- A region kept off the search path is one kept through roots read off the snapshot. -/
theorem CacheOK.roots {fs : FS} {R : Roots} (hR : R.Ok fs) {values : Array ModRef}
    {c : ValueCache} (h : CacheOK R.bare fs values c) : CacheOK R fs values c := by
  intro r hr
  obtain ⟨md, f, a, h1, h2, h3⟩ := h r hr
  exact ⟨md, f, a, h1, readFiles_rev hR h2, h3⟩

/-- **A module's files' region kept** (a worker's home read): the snapshot's. -/
theorem cacheOK_files {sp : Roots} {fs : FS} {values : Array ModRef} {i : Nat}
    {md : ModRef} {f : ModFiles} (hmd : values[i]? = some md)
    (hf : ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f)) :
    CacheOK sp fs values (match f.viewRegion .private with
      | some (r, _) => { idx := i, region := some r }
      | none => {}) := by
  split
  · rename_i r a hra
    intro r' hr'
    simp only [Option.some.injEq] at hr'
    subst hr'
    exact ⟨md, f, a, hmd, hf, hra⟩
  · exact cacheOK_empty

variable {sp : Roots} {fs : FS} {values : Array ModRef}

/-- The region of a module, from a kept one or the files. -/
theorem regionFor_spec {md : ModRef} {idx : Nat} {c : ValueCache}
    {o : ValueCache × Except CheckError Region} (hmd : values[idx]? = some md)
    (hc : CacheOK sp fs values c)
    {hs hs' : HS} (h : (regionFor sp md.name idx c : ModelIO _) fs hs (.ok o) hs') :
    CacheOK sp fs values o.1 ∧ ∀ r, o.2 = .ok r → ∃ f a,
      ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) := by
  have hread : (regionFor.readRegion sp md.name idx : ModelIO _) fs hs (.ok o) hs' →
      CacheOK sp fs values o.1 ∧ ∀ r, o.2 = .ok r → ∃ f a,
        ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
        f.viewRegion .private = some (r, a) := by
    intro h
    simp only [regionFor.readRegion, ModelIO.bind_ok] at h
    obtain ⟨x, _, hx, h⟩ := h
    rcases x with e | f
    · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
      obtain ⟨h, -⟩ := h
      subst h
      exact ⟨cacheOK_empty, fun r hr => by simp at hr⟩
    · cases hv : f.viewRegion .private with
      | none =>
        simp only [hv, ModelIO.pure_iff, Except.ok.injEq] at h
        obtain ⟨h, -⟩ := h
        subst h
        exact ⟨cacheOK_empty, fun r hr => by simp at hr⟩
      | some x =>
        obtain ⟨r, a⟩ := x
        simp only [hv, ModelIO.pure_iff, Except.ok.injEq] at h
        obtain ⟨h, -⟩ := h
        subst h
        refine ⟨fun r' hr' => ?_, fun r' hr' => ?_⟩
        · simp only [Option.some.injEq] at hr'
          subst hr'
          exact ⟨md, f, a, hmd, ⟨_, _, hx⟩, hv⟩
        · simp only [Except.ok.injEq] at hr'
          subst hr'
          exact ⟨f, a, ⟨_, _, hx⟩, hv⟩
  simp only [regionFor] at h
  cases hr : c.region with
  | none =>
    simp only [hr] at h
    exact hread h
  | some r =>
    simp only [hr] at h
    by_cases hidx : (c.idx == idx) = true
    · simp only [hidx, ↓reduceIte, ModelIO.pure_iff, Except.ok.injEq] at h
      obtain ⟨h, -⟩ := h
      subst h
      refine ⟨hc, fun r' hr' => ?_⟩
      simp only [Except.ok.injEq] at hr'
      subst hr'
      obtain ⟨md', f, a, h1, h2, h3⟩ := hc r hr
      simp only [beq_iff_eq] at hidx
      rw [hidx, hmd] at h1
      cases h1
      exact ⟨f, a, h2, h3⟩
    · simp only [hidx] at h
      exact hread h

/-- **A value read is what its reference stands for.** -/
theorem readValue_spec {c : ValueCache} {code : Nat} {o : ValueCache × Except CheckError Expr}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hc : CacheOK sp fs values c)
    {hs hs' : HS} (h : (readValue sp values c code : ModelIO _) fs hs (.ok o) hs') :
    CacheOK sp fs values o.1 ∧ ∀ e, o.2 = .ok e → ValueAt sp fs values code e := by
  simp only [readValue] at h
  cases hmd : values[refModule code]? with
  | none =>
    simp only [hmd, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨h, -⟩ := h
    subst h
    exact ⟨hc, fun e he => by simp at he⟩
  | some md =>
    simp only [hmd, ModelIO.bind_ok] at h
    obtain ⟨x, _, hx, h⟩ := h
    obtain ⟨hc', hr⟩ := regionFor_spec hmd hc hx
    obtain ⟨c', y⟩ := x
    simp only at hc' hr
    rcases y with e | r
    · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
      obtain ⟨h, -⟩ := h
      subst h
      exact ⟨hc', fun e he => by simp at he⟩
    · simp only at h
      obtain ⟨f, a, hf, hreg⟩ := hr r rfl
      cases hv : frontierExpr r md.frontier (refLoc code) with
      | some v =>
        simp only [hv, ModelIO.pure_iff, Except.ok.injEq] at h
        obtain ⟨h, -⟩ := h
        subst h
        refine ⟨hc', fun e he => ?_⟩
        simp only [Except.ok.injEq] at he
        subst he
        obtain ⟨f', r', a', hf', hreg', hB⟩ := hgood md (Array.mem_of_getElem? hmd)
        obtain rfl := readFiles_unique hf hf'
        rw [hreg] at hreg'
        cases hreg'
        rw [frontierExpr_eq hB] at hv
        exact ⟨md, f, r, a, hmd, hf, hreg, hv⟩
      | none =>
        simp only [hv, ModelIO.pure_iff, Except.ok.injEq] at h
        obtain ⟨h, -⟩ := h
        subst h
        exact ⟨hc', fun e he => by simp at he⟩

/-! ## The values no check reads -/

theorem checkedCodes_go : ∀ (ds : List Declaration) (s : Std.HashSet Nat) (code : Nat),
    (ds.foldl (fun s d => match d with
      | .thmDecl _ (.bvar code) => s.insert code
      | _ => s) s).contains code = true →
    s.contains code = true ∨ ∃ cv, Declaration.thmDecl cv (.bvar code) ∈ ds
  | [], s, code, h => .inl h
  | d :: ds, s, code, h => by
    simp only [List.foldl_cons] at h
    rcases checkedCodes_go ds _ code h with h | ⟨cv, hm⟩
    · have hd : ∀ cv k, d = .thmDecl cv (.bvar k) → (s.insert k).contains code = true →
          s.contains code = true ∨ ∃ cv, Declaration.thmDecl cv (.bvar code) ∈ d :: ds := by
        intro cv k hd h
        rw [Std.HashSet.contains_insert] at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · obtain rfl : k = code := by simpa using h
          exact .inr ⟨cv, hd ▸ List.mem_cons_self⟩
        · exact .inl h
      cases d with
      | thmDecl cv v =>
        cases v with
        | bvar k => exact hd cv k rfl h
        | _ => exact .inl h
      | _ => exact .inl h
    · exact .inr ⟨cv, List.mem_cons_of_mem _ hm⟩

/-- **A reference `checkedCodes` holds is a theorem record's.** -/
theorem checkedCodes_mem {ds : List Declaration} {code : Nat}
    (h : (checkedCodes ds).contains code = true) :
    ∃ cv, Declaration.thmDecl cv (.bvar code) ∈ ds := by
  rcases checkedCodes_go ds {} code h with h | h
  · simp at h
  · exact h

theorem readOtherValuesGo_spec {seen : Std.HashSet Nat}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r) :
    ∀ {codes : List Nat} {c : ValueCache} {hs hs' : HS}, CacheOK sp fs values c →
      (readOtherValuesGo sp values seen c codes : ModelIO _) fs hs (.ok (.ok ())) hs' →
      ∀ code ∈ codes, seen.contains code = true ∨ ∃ e, ValueAt sp fs values code e
  | [], _, _, _, _, _, code, hm => by simp at hm
  | k :: ks, c, _, _, hc, h, code, hm => by
    simp only [readOtherValuesGo] at h
    by_cases hk : seen.contains k = true
    · simp only [hk, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl hk
      · exact readOtherValuesGo_spec hgood hc h code hm
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, ModelIO.bind_ok] at h
      obtain ⟨⟨c', y⟩, _, hy, h⟩ := h
      obtain ⟨hc', hv⟩ := readValue_spec hgood hc hy
      rcases y with e | v
      · simp at h
      simp only at h hc' hv
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inr ⟨v, hv v rfl⟩
      · exact readOtherValuesGo_spec hgood hc' h code hm

/-- **The pass over the values no check reads**: every reference of `codes` is a theorem
record's of `checked`, or stands for a value on the snapshot. -/
theorem readOtherValues_spec {c : ValueCache} {checked : List Declaration} {codes : List Nat}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hc : CacheOK sp fs values c) {hs hs' : HS}
    (h : (readOtherValues sp values c checked codes : ModelIO _) fs hs (.ok (.ok ())) hs') :
    ∀ code ∈ codes, (∃ cv, Declaration.thmDecl cv (.bvar code) ∈ checked) ∨
      ∃ e, ValueAt sp fs values code e := by
  intro code hm
  rcases readOtherValuesGo_spec hgood hc h code hm with h | h
  · exact .inl (checkedCodes_mem h)
  · exact .inr h

/-! ## The axioms' check -/

theorem names_fillDecl (F : Expr → Expr) (d : Declaration) : (fillDecl F d).names = d.names := by
  cases d <;> rfl

theorem declIndex_fill (F : Expr → Expr) (ds : Array Declaration) :
    declIndex (ds.map (fillDecl F)) = declIndex ds := by
  unfold declIndex
  rw [Array.size_map]
  congr 1
  funext idx i
  rw [Array.getElem?_map]
  cases ds[i]? with
  | none => rfl
  | some d => simp only [Option.map_some, names_fillDecl]

/-- The records in memory, by position. -/
@[expose] def recordAt (ds : Array Declaration) (u : Unit) (i : Nat) :
    Id (Unit × Except (CheckError × Nat) Declaration) :=
  (u, match ds[i]? with
    | some d => .ok d
    | none => .error (.internal "the axioms' check: no such record", i))

theorem recordRead_spec {ds : Array Declaration} {c : ValueCache} {i : Nat}
    {o : ValueCache × Except (CheckError × Nat) Declaration}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hc : CacheOK sp fs values c)
    {hs hs' : HS} (h : (recordRead ds sp values c i : ModelIO _) fs hs (.ok o) hs') :
    CacheOK sp fs values o.1 ∧ ∀ d, o.2 = .ok d →
      (ds.map (fillDecl (fillOf sp fs values)))[i]? = some d := by
  unfold recordRead at h
  rw [Array.getElem?_map]
  have hplain : ∀ d, fillDecl (fillOf sp fs values) d = d →
      (pure (c, .ok d) : ModelIO _) fs hs (.ok o) hs' →
      CacheOK sp fs values o.1 ∧ ∀ d', o.2 = .ok d' →
        (some d).map (fillDecl (fillOf sp fs values)) = some d' := by
    intro d hF h
    simp only [ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hc, fun d' h => by cases h; exact congrArg some hF⟩
  cases hd : ds[i]? with
  | none =>
    simp only [hd, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hc, fun d hd => nomatch hd⟩
  | some d =>
    simp only [hd] at h
    cases d with
    | thmDecl cv v =>
      cases v with
      | bvar code =>
        simp only [ModelIO.bind_ok] at h
        obtain ⟨⟨c', y⟩, _, hx, h⟩ := h
        obtain ⟨hc', hv⟩ := readValue_spec hgood hc hx
        rcases y with e | v
        · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨hc', fun d hd => nomatch hd⟩
        · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
          obtain ⟨rfl, -⟩ := h
          refine ⟨hc', fun d h => ?_⟩
          cases h
          simp only [Option.map_some, fillDecl, fillOf_value (hv v rfl)]
      | _ => exact hplain _ rfl h
    | _ => exact hplain _ rfl h

theorem axiomWalk_spec {ds : Array Declaration} {idx : Std.HashMap Name Nat} {op : Name}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r) (fuel : Nat) :
    ∀ (ns : List Name) {c : ValueCache} {S : Std.HashSet Name}
      {o : ValueCache × Except (CheckError × Nat) (Std.HashSet Name)} {hs hs' : HS},
      CacheOK sp fs values c →
      (axiomWalk idx (recordRead ds sp values) op fuel ns c S : ModelIO _) fs hs (.ok o) hs' →
      CacheOK sp fs values o.1 ∧ ∀ S', o.2 = .ok S' →
        axiomWalk (μ := Id) idx (recordAt (ds.map (fillDecl (fillOf sp fs values)))) op fuel ns () S =
          pure ((), .ok S') := by
  induction fuel with
  | zero =>
    intro ns
    induction ns with
    | nil =>
      intro c S o hs hs' hc h
      simp only [axiomWalk, ModelIO.pure_iff, Except.ok.injEq] at h ⊢
      obtain ⟨rfl, -⟩ := h
      exact ⟨hc, fun S' h => by cases h; rfl⟩
    | cons n ns ih =>
      intro c S o hs hs' hc h
      rw [axiomWalk] at h ⊢
      cases hS : S.contains n with
      | true => simp only [hS, ↓reduceIte] at h ⊢; exact ih hc h
      | false =>
        cases hi : idx[n]? with
        | none => simp only [hS, hi, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih hc h
        | some i =>
          simp only [hS, hi, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [ModelIO.pure_iff, Except.ok.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨hc, fun _ h => nomatch h⟩
  | succ fuel ihf =>
    intro ns
    induction ns with
    | nil =>
      intro c S o hs hs' hc h
      simp only [axiomWalk, ModelIO.pure_iff, Except.ok.injEq] at h ⊢
      obtain ⟨rfl, -⟩ := h
      exact ⟨hc, fun S' h => by cases h; rfl⟩
    | cons n ns ih =>
      intro c S o hs hs' hc h
      rw [axiomWalk] at h ⊢
      cases hS : S.contains n with
      | true => simp only [hS, ↓reduceIte] at h ⊢; exact ih hc h
      | false =>
        cases hi : idx[n]? with
        | none => simp only [hS, hi, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih hc h
        | some i =>
          simp only [hS, hi, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [ModelIO.bind_ok] at h
          obtain ⟨⟨c', y⟩, _, hx, h⟩ := h
          obtain ⟨hc', hd⟩ := recordRead_spec hgood hc hx
          rcases y with e | d
          · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨hc', fun _ h => nomatch h⟩
          · have hd := hd d rfl
            dsimp only at h
            cases ha : nonStdAxiom d with
            | true =>
              simp only [ha, ↓reduceIte, ModelIO.pure_iff, Except.ok.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact ⟨hc', fun _ h => nomatch h⟩
            | false =>
              simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨h1, h2⟩ := ihf _ hc' h
              refine ⟨h1, fun S' hS' => ?_⟩
              have := h2 S' hS'
              simp only [recordAt, hd]
              show (if nonStdAxiom d = true then _ else _) = _
              rw [ha]
              exact this

theorem axiomRuleGo_spec {ds : Array Declaration} {idx : Std.HashMap Name Nat}
    {pins : List NatOpPinSet}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r) :
    ∀ (ops : List Name) {c : ValueCache} {S : Std.HashSet Name}
      {o : ValueCache × Except (CheckError × Nat) Unit} {hs hs' : HS},
      CacheOK sp fs values c →
      (axiomRuleGo idx pins (recordRead ds sp values) ops c S : ModelIO _) fs hs (.ok o) hs' →
      o.2 = .ok () →
        axiomRuleGo (μ := Id) idx pins (recordAt (ds.map (fillDecl (fillOf sp fs values)))) ops () S =
          pure ((), .ok ())
  | [], _, _, _, _, _, _, _, _ => rfl
  | op :: ops, c, S, o, _, _, hc, h, ho => by
    simp only [axiomRuleGo, ModelIO.bind_ok] at h
    obtain ⟨⟨c', y⟩, _, hx, h⟩ := h
    obtain ⟨hc', hw⟩ := axiomWalk_spec hgood _ _ hc hx
    rcases y with e | S'
    · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact nomatch ho
    · simp only [axiomRuleGo, hw S' rfl]
      exact axiomRuleGo_spec hgood ops hc' h ho

/-- **The axioms' check of an `--olean` run is the fold's** (`Cached.axiomRule`), on the records with
the theorems' values in place. -/
theorem axiomRuleG_spec {cfg : Cached.Config} {ds : Array Declaration}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r) {hs hs' : HS}
    (h : (axiomRuleG cfg ds sp values : ModelIO _) fs hs (.ok (.ok ())) hs') :
    axiomRule cfg natOpPinSets (ds.map (fillDecl (fillOf sp fs values))) = .ok () := by
  unfold axiomRuleG at h
  unfold axiomRule
  split at h
  · rename_i ha
    simp only [ModelIO.bind_ok, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨⟨c, r⟩, _, hx, rfl, -⟩ := h
    have := axiomRuleGo_spec hgood _ cacheOK_empty hx rfl
    simp only [ha, ↓reduceIte, declIndex_fill]
    exact congrArg (fun x : Id (Unit × Except (CheckError × Nat) Unit) => x.run.2) this
  · rename_i ha; simp only [ha]; rfl

/-! ## A job -/

/-- **What a job that passed establishes**, at the record holding its value. -/
def JobFact (cfg : Cached.Config) {ds : Array Declaration} {justify : Option Env}
    (J : Jobs cfg ds justify) (F : Expr → Expr) (t : Nat) :
    Prop :=
  ∀ ht : t < ds.size, recordJob cfg natOpPinSets J.side J.I t (fillDecl F ds[t]) = .ok ()

/-- **What a job that passed read**: at a theorem's record holding a reference, the value it
stands for. -/
@[expose] def ValueFact (sp : Roots) (fs : FS) (values : Array ModRef) (ds : Array Declaration) (t : Nat) :
    Prop :=
  ∀ cv code, ds[t]? = some (.thmDecl cv (.bvar code)) → ∃ e, ValueAt sp fs values code e

theorem JobFact.run {cfg : Cached.Config} {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify}
    {F : Expr → Expr} {t : Nat} (h : JobFact cfg J F t) (ht : t < ds.size) :
    recordJob cfg natOpPinSets J.side J.I t (fillDecl F ds[t]) = .ok () := h ht

theorem jobRun_ok {cfg : Cached.Config} {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify}
    {t : Nat} {d : Declaration} (h : jobRun cfg J t d = .ok ()) :
    recordJob cfg natOpPinSets J.side J.I t d = .ok () := by
  unfold jobRun at h
  split at h
  · assumption
  · cases h

/-- **One job's run.** -/
theorem oleanJobRun_spec {cfg : Cached.Config} {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify}
    {c : ValueCache} {t : Nat} {o : ValueCache × Except (CheckError × Nat) Unit}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hc : CacheOK sp fs values c)
    {hs hs' : HS} (h : (oleanJobRun cfg J sp values c t : ModelIO _) fs hs (.ok o) hs') :
    CacheOK sp fs values o.1 ∧ (o.2 = .ok () → JobFact cfg J (fillOf sp fs values) t ∧
      ValueFact sp fs values ds t) := by
  -- a record whose value, if any, is in place already
  have hplain : ∀ d, ds[t]? = some d → fillDecl (fillOf sp fs values) d = d →
      (∀ cv code, d ≠ .thmDecl cv (.bvar code)) → ∀ {hs hs' : HS},
      (pure (c, jobRun cfg J t d) : ModelIO _) fs hs (.ok o) hs' →
      CacheOK sp fs values o.1 ∧ (o.2 = .ok () → JobFact cfg J (fillOf sp fs values) t ∧
        ValueFact sp fs values ds t) := by
    intro d hd hF hne hs hs' h
    simp only [ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨h, -⟩ := h
    subst h
    refine ⟨hc, fun hok => ⟨fun ht => ?_, fun cv code hd' => ?_⟩⟩
    · obtain ⟨_, hdt⟩ := Array.getElem?_eq_some_iff.mp hd
      rw [hdt, hF]
      exact jobRun_ok hok
    · rw [hd] at hd'
      exact (hne cv code (Option.some.inj hd')).elim
  unfold oleanJobRun at h
  cases hd : ds[t]? with
  | none =>
    simp only [hd, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨h, -⟩ := h
    subst h
    exact ⟨hc, fun he => by simp at he⟩
  | some d =>
    simp only [hd] at h
    cases d with
    | thmDecl cv v =>
      cases v with
      | bvar code =>
        -- a theorem whose value is still in its file: the value read is the reference's
        simp only [ModelIO.bind_ok] at h
        obtain ⟨x, _, hx, h⟩ := h
        obtain ⟨hc', hv⟩ := readValue_spec hgood hc hx
        obtain ⟨c', y⟩ := x
        simp only at hc' hv
        rcases y with e | v
        · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
          obtain ⟨h, -⟩ := h
          subst h
          exact ⟨hc', fun he => by simp at he⟩
        · simp only [ModelIO.pure_iff, Except.ok.injEq] at h
          obtain ⟨h, -⟩ := h
          subst h
          refine ⟨hc', fun hok => ⟨fun ht => ?_, fun cv' code' hd' => ?_⟩⟩
          · obtain ⟨_, hdt⟩ := Array.getElem?_eq_some_iff.mp hd
            rw [hdt]
            simp only [fillDecl, fillOf_value (hv v rfl)]
            exact jobRun_ok hok
          · rw [hd] at hd'
            cases hd'
            exact ⟨v, hv v rfl⟩
      | _ => exact hplain _ hd rfl (fun _ _ h => by cases h) h
    | _ => exact hplain _ hd rfl (fun _ _ h => by cases h) h

/-- **One job of the pool.** -/
theorem oleanStep_spec {cfg : Cached.Config} {run : OleanRun} {pl : PoolLive} {ds : Array Declaration}
    {justify : Option Env}
    {J : Jobs cfg ds justify} {s : OleanWorker} {t : Nat} {o : OleanWorker × Except (CheckError × Nat) Unit}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hc : CacheOK sp fs values s.cache)
    {hs hs' : HS} (h : (oleanStep cfg run pl J sp values s t : ModelIO _) fs hs (.ok o) hs') :
    CacheOK sp fs values o.1.cache ∧ (o.2 = .ok () → JobFact cfg J (fillOf sp fs values) t ∧
      ValueFact sp fs values ds t) := by
  simp only [oleanStep, ModelIO.bind_ok] at h
  obtain ⟨_, _, -, x, _, hx, _, _, -, h⟩ := h
  simp only [ModelIO.pure_iff, Except.ok.injEq] at h
  obtain ⟨h, -⟩ := h
  subst h
  exact oleanJobRun_spec hgood hc hx

/-- **Every state a worker can reach keeps its module's region**, from a kept region the
snapshot's (`seed`). -/
theorem oleanWorker_reach {cfg : Cached.Config} {run : OleanRun} {pl : PoolLive}
    {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify} {seed : ValueCache}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hseed : CacheOK sp fs values seed) {s : OleanWorker}
    (h : WorkerReach (fun w => ({ w, cache := seed } : OleanWorker))
      (oleanStep cfg run pl J sp values) fs s) :
    CacheOK sp fs values s.cache := by
  induction h with
  | init w => exact hseed
  | step _ hs ih => exact (oleanStep_spec hgood ih hs).1

/-! ## The check phase -/

/-- Each element of a successful sequential map succeeded. -/
theorem mapExcept_each {α β ε : Type} {f : α → ModelIO (Except ε β)} {fs : FS} :
    ∀ {xs : List α} {ys : List β} {hs hs' : HS}, (mapExcept f xs : ModelIO _) fs hs (.ok (.ok ys)) hs' →
      ∀ x ∈ xs, ∃ y hs hs', f x fs hs (.ok (.ok y)) hs'
  | [], _, _, _, _, x, hx => by simp at hx
  | a :: xs, ys, _, _, h, x, hx => by
    simp only [mapExcept, ModelIO.bind_ok] at h
    obtain ⟨u, _, hu, h⟩ := h
    rcases u with e | b
    · simp at h
    · simp only [ModelIO.bind_ok] at h
      obtain ⟨c, _, hc, h⟩ := h
      rcases c with e | bs
      · simp at h
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, _, _, hu⟩
        · exact mapExcept_each hc x hx

/-- **The check phase from position `start` passes every job from there on**, at the records
with their values in place. -/
theorem checkOleansG_jobs {cfg : Cached.Config} {pace : Pace}
    {t0 tIndex tParse jobs : Nat} {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify} {start : Nat}
    {alone : Bool} {seed : ValueCache}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    (hseed : CacheOK sp fs values seed) {hs hs' : HS}
    (h : (checkOleansG cfg pace t0 tIndex tParse jobs sp values J start alone seed :
      ModelIO _) fs hs (.ok (.ok ())) hs') :
    ∀ t, start ≤ t → t < ds.size → JobFact cfg J (fillOf sp fs values) t ∧
      ValueFact sp fs values ds t := by
  simp only [checkOleansG, ModelIO.bind_ok, ModelIO.liftIO_iff, exists_eq_left] at h
  obtain ⟨run, ⟨pl, tStart⟩, ⟨ss, res⟩, _, hmap, _, h⟩ := h
  simp only [ModelIO.pure_iff, Except.ok.injEq] at h
  rcases res with e | us
  · simp at h
  -- the worker map's elements
  obtain ⟨-, hm⟩ := (hmap : workerMap _ _ _ fs _ (.ok (ss, .ok us)) _)
  intro t hst ht
  obtain ⟨u, _, _, s, hreach, s', hs⟩ := mapExcept_each hm t (List.mem_range'_1.mpr ⟨hst, by omega⟩)
  exact (oleanStep_spec hgood (oleanWorker_reach hgood hseed hreach) hs).2 rfl

/-- **The check phase, with a solution or none, is an accepting run of the fold over the records
with their values in place**, read with the solution the jobs read (`solutionOfC`): the index and
the solution do not look at a theorem's value (`buildIndex_fill`, `solutionOf_fill`). -/
theorem checkOleansG_run {cfg : Cached.Config} {pace : Pace}
    {t0 tIndex tParse jobs : Nat} {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    {hs hs' : HS}
    (h : (checkOleansG cfg pace t0 tIndex tParse jobs sp values J : ModelIO _) fs hs
      (.ok (.ok ())) hs') :
    ∃ n fe, DeclsRun cfg natOpPinSets
      (solutionOfC justify (ds.map (fillDecl (fillOf sp fs values))))
      (ds.map (fillDecl (fillOf sp fs values))).toList (0, mkFEnv Env.empty) (n, fe) := by
  have hfacts := checkOleansG_jobs hgood cacheOK_empty h
  obtain ⟨fe, hrun, -, -⟩ := jobs_run_from (cfg := cfg) (pins := natOpPinSets) (J := solutionOfC justify (ds.map (fillDecl (fillOf sp fs values))))
    (ds := ds.map (fillDecl (fillOf sp fs values))) (s := 0)
    (by simp [NodupNames, streamEnv, Env.empty]) (fun k hk _ => by
      have hk' : k < ds.size := by simpa using hk
      rw [installs_solutionOf, buildIndex_fill, solutionOf_fill, Array.getElem_map, ← J.hI, ← J.hside]
      exact (hfacts k (Nat.zero_le _) hk').1 hk')
    (ds.map (fillDecl (fillOf sp fs values))).size (Nat.zero_le _) (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hrun
  simp only [List.take_zero, List.drop_zero] at hrun
  exact ⟨_, fe, by simpa [streamEnv, Env.empty] using hrun⟩

/-- **A closure's check passes only if the check phase and the axioms' check do.** -/
theorem checkClosureG_ok {cfg : Cached.Config} {pace : Pace}
    {t0 tIndex tParse jobs : Nat} {ds : Array Declaration} {justify : Option Env}
    {J : Jobs cfg ds justify}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    {hs hs' : HS}
    (h : (checkClosureG cfg pace t0 tIndex tParse jobs sp values J : ModelIO _) fs hs
      (.ok (.ok ())) hs') :
    (∃ hs₁, (checkOleansG cfg pace t0 tIndex tParse jobs sp values J : ModelIO _) fs hs
      (.ok (.ok ())) hs₁) ∧
    axiomRule cfg natOpPinSets (ds.map (fillDecl (fillOf sp fs values))) = .ok () := by
  simp only [checkClosureG, ModelIO.bind_ok] at h
  obtain ⟨x, _, hx, h⟩ := h
  rcases x with e | ⟨⟩
  · simp at h
  · exact ⟨⟨_, hx⟩, axiomRuleG_spec hgood h⟩

/-- **A closure's check accepts the records with their values in place.** -/
theorem checkClosureG_accept {cfg : Cached.Config} {pace : Pace}
    {t0 tIndex tParse jobs : Nat} {ds : Array Declaration} {J : Jobs cfg ds}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r)
    {hs hs' : HS}
    (h : (checkClosureG cfg pace t0 tIndex tParse jobs sp values J : ModelIO _) fs hs
      (.ok (.ok ())) hs') :
    ∃ env, checkDecls cfg natOpPinSets (ds.map (fillDecl (fillOf sp fs values))) = .ok env := by
  obtain ⟨⟨_, h⟩, hr⟩ := checkClosureG_ok hgood h
  have hfacts := checkOleansG_jobs hgood cacheOK_empty h
  -- every record's job passed, at the records with their values in place
  refine ⟨_, checkDecls_of_jobs (cfg := cfg) (pins := natOpPinSets) (justify := none) rfl
    (fun k hk => ?_) hr⟩
  have hk' : k < ds.size := by simpa using hk
  rw [buildIndex_fill, Array.getElem_map, ← J.hI, show solutionOfC none _ = none from rfl,
    show (none : Option SolutionC) = solutionOfC none ds from rfl, ← J.hside]
  exact (hfacts k (Nat.zero_le _) hk').1 hk'

/-- **An accepted `--olean` run, in the model**: every outcome of the driver's run on the import
closure of `roots` over a snapshot `fs` that is an exit 0 means the built-in prelude parses, the
reader has an outcome on that snapshot (at one job: the parallel map's model is the sequential
map), and `checkDecls` accepts its records prepared with the prelude, with the theorems' values
in place (`fillOf`), whatever the `liftIO` actions answered; and every theorem's value of the
closure the read lists (`OleanRead.valueCodes`) stands for a value on the snapshot: the checks
read the ones they check, the run the others (task #651). -/
theorem checkMainG_oleans_accept {sp : Roots} (hsp : sp.bare = sp) {roots : Array Name}
    {cs : Option (Array Name)} {cfg : Cached.Config} {pace : Pace} {jobs : Nat}
    {hs hs' : HS}
    (h : (checkMainG (.oleans sp roots cs) cfg pace jobs : ModelIO _) fs hs (.ok 0) hs') :
    ∃ pre rd env, Frontend.builtinPreludeE = .ok pre ∧
      ModelIO.CanGive (readOleansAt sp roots cs) fs (.ok rd) ∧
      checkDecls cfg natOpPinSets
        ((Frontend.prepareD pre rd.decls (usedOf (some (sp, rd)))).decls.map
          (fillDecl (fillOf sp fs rd.values))) = .ok env ∧
      ∀ code ∈ rd.valueCodes, ∃ e, ValueAt sp fs rd.values code e := by
  suffices H : ModelIO.AllOk (checkMainG (.oleans sp roots cs) cfg pace jobs) fs hs
      (fun c => c = 0 → ∃ pre rd env, Frontend.builtinPreludeE = .ok pre ∧
        ModelIO.CanGive (readOleansAt sp roots cs) fs (.ok rd) ∧
        checkDecls cfg natOpPinSets
          ((Frontend.prepareD pre rd.decls (usedOf (some (sp, rd)))).decls.map
            (fillDecl (fillOf sp fs rd.values))) = .ok env ∧
        ∀ code ∈ rd.valueCodes, ∃ e, ValueAt sp fs rd.values code e) from
    H 0 hs' h rfl
  cases hp : Frontend.builtinPreludeE with
  | error x =>
    rcases x with ⟨_ | _ | _, _⟩ <;>
      simp [checkMainG, hp, clockMs, diagLine]
  | ok pre =>
    simp only [checkMainG, hp, readInputG, clockMs, diagLine, ModelIO.allOk_bind,
      ModelIO.liftIO_iff, forall_eq]
    intro _ pre' _ hpre _ x _ hx
    simp only [ModelIO.pure_iff, Except.ok.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    simp only [ModelIO.bind_ok, ModelIO.pure_iff, Except.ok.injEq] at hx
    obtain ⟨x, _, hx, rfl, rfl⟩ := hx
    rcases x with ⟨_ | _ | _, _⟩ | rd
    rotate_right
    · have hx' : (readOleansAt sp roots cs : ModelIO _) fs _ (.ok (.ok rd)) _ := hx
      obtain ⟨-, -, -, -, ⟨T, -, hrT, hT, hTp⟩, -⟩ := readOleansAt_ok hsp hx'
      subst hrT
      have hgood : ∀ md ∈ rd.values, ∃ f r a,
          ModelIO.CanGive (readFiles rd.roots md.name .private) fs (.ok f) ∧
          f.viewRegion .private = some (r, a) ∧ md.frontier.Good r := fun md hmd => by
        obtain ⟨f, r, a, h1, h2, h3⟩ := readOleansAt_good hsp hx' md hmd
        exact ⟨f, r, a, readFiles_rev hT (hTp ▸ h1), h2, h3⟩
      have hva : ∀ {code e}, ValueAt rd.roots fs rd.values code e → ValueAt sp fs rd.values code e :=
        fun he => by rw [ValueAt.roots hT, hTp] at he; exact he
      simp only [Except.map]
      refine ModelIO.allOk_ite (fun _ => ?_) (fun _ => ?_) <;>
        simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq, forall_const] <;>
        intros <;>
        refine ModelIO.allOk_ite (fun _ => ?_) (fun _ => ?_) <;>
        simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq, forall_const] <;>
        intro u _ hu <;>
        rcases u with e | ⟨⟩ <;>
        simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, ModelIO.allOk_pure, forall_eq,
          forall_const]
      all_goals first
        | exact fun h0 => absurd h0 (CheckError.exitCode_ne_zero _)
        | intro v _ hv c _ hc h0
          obtain rfl := verdictG_ok hc h0
          obtain ⟨env, henv⟩ := checkClosureG_accept hgood hv
          rw [fillOf_roots hT, hTp] at henv
          refine ⟨_, rd, env, rfl, ⟨_, _, hx'⟩, henv, fun code hcode => ?_⟩
          rcases readOtherValues_spec hgood cacheOK_empty hu code (by simpa using hcode) with
            ⟨cv, hm⟩ | ⟨e, he⟩
          · obtain ⟨t, ht, hdt⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hm)
            obtain ⟨e, he⟩ := (checkOleansG_jobs hgood cacheOK_empty (checkClosureG_ok hgood hv).1.choose_spec t (Nat.zero_le _) ht).2
              cv code (by rw [Array.getElem?_eq_getElem ht, hdt])
            exact ⟨e, hva he⟩
          · exact ⟨e, hva he⟩
    all_goals simp [Except.map]

end ConLeche.Driver
