module

public import ConLeche.Model.Env.EnvModel
public import ConLeche.Verify.PinRen

public section

/-!
# A model across copies of constants (task #607)

`CopiesEnv env env'` says `env'` holds `env`'s constants, position by position, each the same or
`env`'s at other level-parameter names (`ConstantInfo.atLps`, as many names, distinct), with the
same tables (the renamed solution of a JSON or merged comparison, `Model/CopyStmt.lean`).  The
model is positional (`M : Name → List Nat → V`), so a copy reads its level values at the same
positions as its original: a copied type or value at the copy's assignment is the original's at
the original's assignment of the same values (`ConstCopy.eval_type`, `ConstCopy.eval_value`,
through `eval_instLevels_assign` at the renaming, `assign_rename`).  The task-NOTERM port drops
the renamed leaf valuation (`renAcval`, `denote_copy`).
-/

namespace ConLeche.Model

open ConLeche.Sem ConLeche.Verify SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal)

universe w

variable {V : Type w} [SetTheory V]

/-- **A constant no recursor rule's equation reads**: neither a recursor nor a constructor.
`iotaEq` reads a recursor's rules and its constructors' records; a copy at other level names of
one of those would not carry its equations along (a `.plain` rule is at its constructor's own
level names), so only the other kinds are copied renamed. -/
@[expose] def RuleFree : ConstantInfo → Prop
  | .recInfo .. => False
  | .ctorInfo .. => False
  | _ => True

/-- **One constant, copied**: the same, or the first at other level-parameter names, as many
as its own, distinct, where it is neither a recursor nor a constructor. -/
@[expose] def ConstCopy (c c' : ConstantInfo) : Prop :=
  c' = c ∨ ∃ ps, c' = c.atLps ps ∧ ps.Nodup ∧ c.toConstantVal.levelParams.length = ps.length ∧
    RuleFree c

/-- `ConstCopy`, position by position. -/
inductive ConstsCopy : List ConstantInfo → List ConstantInfo → Prop where
  | nil : ConstsCopy [] []
  | cons {c c' : ConstantInfo} {cs cs' : List ConstantInfo} :
      ConstCopy c c' → ConstsCopy cs cs' → ConstsCopy (c :: cs) (c' :: cs')

/-- **An environment copied** (see the module docstring); `env`'s names are distinct. -/
structure CopiesEnv (env env' : Env) : Prop where
  consts : ConstsCopy env.consts env'.consts
  tables : env'.tables = env.tables
  nodup : (env.consts.map (·.toConstantVal.name)).Nodup

theorem ConstCopy.name {c c' : ConstantInfo} (h : ConstCopy c c') : c'.name = c.name := by
  rcases h with rfl | ⟨ps, rfl, -⟩
  · rfl
  · exact atLps_name c ps

theorem ConstCopy.lpsCopy {c c' : ConstantInfo} (h : ConstCopy c c') : LpsCopy c c' := by
  rcases h with rfl | ⟨ps, rfl, hnd, hl, -⟩
  · exact .inl rfl
  · right
    rw [atLps_cv]
    exact ⟨hnd, hl⟩

theorem Level.subst_nil (l : Level) : Level.subst [] [] l = l := by
  induction l <;> simp_all [Level.subst, Level.subst.go]

theorem Level.subst_nil_fun : Level.subst [] [] = id := funext Level.subst_nil

theorem Expr.instantiateLevelParams_nil (e : Expr) : e.instantiateLevelParams [] [] = e := by
  induction e <;> simp_all [Expr.instantiateLevelParams, Level.subst_nil, Level.subst_nil_fun]

/-- A copy with no level parameters is the constant. -/
theorem ConstCopy.eq_of_nil {c c' : ConstantInfo} (h : ConstCopy c c')
    (h0 : c.toConstantVal.levelParams = []) : c' = c := by
  rcases h with rfl | ⟨ps, rfl, -, hl, -⟩
  · rfl
  · rw [h0] at hl
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hl.symm
    cases c with
    | recInfo cv mI rP isK rules =>
      simp only [ConstantInfo.toConstantVal] at h0
      simp only [ConstantInfo.atLps, ConstantVal.atLps, ConstantInfo.toConstantVal, h0,
        List.map_nil, Expr.instantiateLevelParams_nil]
      congr 1
      · cases cv; simp_all
      · conv => rhs; rw [← List.map_id rules]
        refine List.map_congr_left fun rl _ => ?_
        cases rl with
        | mk ctor nf fire rhs =>
          cases fire <;> simp [RecRuleFire.atLps, Level.subst_nil_fun]
    | _ =>
      simp only [ConstantInfo.toConstantVal] at h0
      simp only [ConstantInfo.atLps, ConstantVal.atLps, ConstantInfo.toConstantVal, h0,
        List.map_nil, Expr.instantiateLevelParams_nil]
      all_goals (cases ‹ConstantVal›; simp_all)

/-! ## The lookups -/

theorem find_copies : ∀ {cs cs' : List ConstantInfo}, ConstsCopy cs cs' → ∀ n,
    (cs.find? (·.name == n) = none ∧ cs'.find? (·.name == n) = none) ∨
    ∃ c c', cs.find? (·.name == n) = some c ∧ cs'.find? (·.name == n) = some c' ∧ ConstCopy c c'
  | [], [], .nil, _ => .inl ⟨rfl, rfl⟩
  | c :: cs, c' :: cs', .cons hc ht, n => by
    simp only [List.find?_cons, hc.name]
    cases hb : (c.name == n) with
    | true => exact .inr ⟨c, c', rfl, rfl, hc⟩
    | false => exact find_copies ht n

theorem mem_copies : ∀ {cs cs' : List ConstantInfo}, ConstsCopy cs cs' →
    (cs.map (·.toConstantVal.name)).Nodup → ∀ c' ∈ cs', ∃ c ∈ cs,
      cs.find? (·.name == c'.name) = some c ∧ cs'.find? (·.name == c'.name) = some c' ∧
      ConstCopy c c'
  | [], [], .nil, _, _, h => absurd h List.not_mem_nil
  | c :: cs, c₁ :: cs', .cons hc ht, hnd, c', h => by
    have hn : c₁.name = c.name := hc.name
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨c, List.mem_cons_self, ?_, ?_, hc⟩ <;> simp [hn]
    · obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨d, hd, h1, h2, hr⟩ := mem_copies ht hnd' c' h
      have hdn : d.name = c'.name := by simpa using List.find?_some h1
      have hne : c.name ≠ c'.name := fun e => hnot (List.mem_map.mpr ⟨d, hd, by
        rw [← e] at hdn; exact hdn⟩)
      refine ⟨d, List.mem_cons_of_mem _ hd, ?_, ?_, hr⟩
      · simp [hne, h1]
      · simp [hn, hne, h2]

theorem CopiesEnv.find {env env' : Env} (h : CopiesEnv env env') (n : Name) :
    (env.find? n = none ∧ env'.find? n = none) ∨
    ∃ c c', env.find? n = some c ∧ env'.find? n = some c' ∧ ConstCopy c c' :=
  find_copies h.consts n

/-! ## The literals -/

theorem natIndOk_len {o : Option ConstantInfo} (h : natIndOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some (.indInfo cv _), h =>
    simp only [natIndOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [ConstantInfo.toConstantVal, h.1]⟩

theorem stringTyOk_len {o : Option ConstantInfo} (h : stringTyOk o = true) :
    ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0 := by
  match o, h with
  | some c, h =>
    simp only [stringTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, by simp [h.1]⟩

/-- **A level-free shape reads the same of a copy.** -/
theorem pred_copy0 {P : Option ConstantInfo → Bool}
    (hP : ∀ {o}, P o = true → ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0)
    {c c' : ConstantInfo} (hc : ConstCopy c c') : P (some c') = P (some c) := by
  have hl : c.toConstantVal.levelParams.length = c'.toConstantVal.levelParams.length := by
    rcases hc.lpsCopy with rfl | ⟨-, hl⟩
    · rfl
    · exact hl
  cases h1 : P (some c) with
  | true =>
    obtain ⟨_, he, h0⟩ := hP h1
    obtain rfl := Option.some.inj he
    rw [hc.eq_of_nil (List.eq_nil_of_length_eq_zero h0), h1]
  | false =>
    cases h2 : P (some c') with
    | false => rfl
    | true =>
      obtain ⟨_, he, h0⟩ := hP h2
      obtain rfl := Option.some.inj he
      rw [hc.eq_of_nil (List.eq_nil_of_length_eq_zero (hl.trans h0)), h1] at h2
      exact nomatch h2

/-- A shape that reads only the common data. -/
theorem shape_cv {P : Option ConstantInfo → Bool} (hP : ∀ x y : ConstantInfo,
    x.toConstantVal = y.toConstantVal → P (some x) = P (some y)) {c : ConstantInfo}
    {ps : List Name} : P (some (c.atLps ps)) = P (some (.axiomInfo (c.toConstantVal.atLps ps))) :=
  hP _ _ (by rw [atLps_cv]; rfl)

theorem listTyOk_copy {c c' : ConstantInfo} (hc : ConstCopy c c')
    (h : listTyOk (some c) = true) : listTyOk (some c') = true := by
  rcases hc with rfl | ⟨ps, rfl, -, hl, -⟩
  · exact h
  have hP : ∀ x y : ConstantInfo, x.toConstantVal = y.toConstantVal →
      listTyOk (some x) = listTyOk (some y) := fun x y e => by simp only [listTyOk, e]
  rw [shape_cv hP]
  rw [hP c (.axiomInfo c.toConstantVal) rfl] at h
  generalize c.toConstantVal = cv at h hl
  obtain ⟨nm, lps, ty⟩ := cv
  simp only [listTyOk, ConstantInfo.toConstantVal] at h hl ⊢
  match lps, ty, ps, hl, h with
  | [p], .forallE (.sort u1) (.sort u2), [p'], _, h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ConstantVal.atLps, Expr.instantiateLevelParams, Level.subst, Level.subst.go]

theorem listNilTyOk_copy {c c' : ConstantInfo} (hc : ConstCopy c c')
    (h : listNilTyOk (some c) = true) : listNilTyOk (some c') = true := by
  rcases hc with rfl | ⟨ps, rfl, -, hl, -⟩
  · exact h
  have hP : ∀ x y : ConstantInfo, x.toConstantVal = y.toConstantVal →
      listNilTyOk (some x) = listNilTyOk (some y) := fun x y e => by simp only [listNilTyOk, e]
  rw [shape_cv hP]
  rw [hP c (.axiomInfo c.toConstantVal) rfl] at h
  generalize c.toConstantVal = cv at h hl
  obtain ⟨nm, lps, ty⟩ := cv
  simp only [listNilTyOk, ConstantInfo.toConstantVal] at h hl ⊢
  match lps, ty, ps, hl, h with
  | [p], .forallE (.sort u1) (.app (.const l1 us1) (.bvar 0)), [p'], _, h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [ConstantVal.atLps, Expr.instantiateLevelParams, Level.subst, Level.subst.go]

theorem listConsTyOk_copy {c c' : ConstantInfo} (hc : ConstCopy c c')
    (h : listConsTyOk (some c) = true) : listConsTyOk (some c') = true := by
  rcases hc with rfl | ⟨ps, rfl, -, hl, -⟩
  · exact h
  have hP : ∀ x y : ConstantInfo, x.toConstantVal = y.toConstantVal →
      listConsTyOk (some x) = listConsTyOk (some y) := fun x y e => by
    simp only [listConsTyOk, e]
  rw [shape_cv hP]
  rw [hP c (.axiomInfo c.toConstantVal) rfl] at h
  generalize c.toConstantVal = cv at h hl
  obtain ⟨nm, lps, ty⟩ := cv
  simp only [listConsTyOk, ConstantInfo.toConstantVal] at h hl ⊢
  match lps, ty, ps, hl, h with
  | [p], .forallE (.sort u1) (.forallE (.bvar 0) (.forallE (.app (.const l1 us1) (.bvar 1))
      (.app (.const l2 us2) (.bvar 2)))), [p'], _, h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    simp [ConstantVal.atLps, Expr.instantiateLevelParams, Level.subst, Level.subst.go]

theorem arrayTyOk_copy {c c' : ConstantInfo} (hc : ConstCopy c c')
    (h : arrayTyOk (some c) = true) : arrayTyOk (some c') = true := by
  rcases hc with rfl | ⟨ps, rfl, -, hl, -⟩
  · exact h
  have hP : ∀ x y : ConstantInfo, x.toConstantVal = y.toConstantVal →
      arrayTyOk (some x) = arrayTyOk (some y) := fun x y e => by simp only [arrayTyOk, e]
  rw [shape_cv hP]
  rw [hP c (.axiomInfo c.toConstantVal) rfl] at h
  generalize c.toConstantVal = cv at h hl
  obtain ⟨nm, lps, ty⟩ := cv
  simp only [arrayTyOk, ConstantInfo.toConstantVal] at h hl ⊢
  match lps, ty, ps, hl, h with
  | [p], .forallE (.sort u1) (.sort u2), [p'], _, h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ConstantVal.atLps, Expr.instantiateLevelParams, Level.subst, Level.subst.go]

theorem arrayMkTyOk_copy {c c' : ConstantInfo} (hc : ConstCopy c c')
    (h : arrayMkTyOk (some c) = true) : arrayMkTyOk (some c') = true := by
  rcases hc with rfl | ⟨ps, rfl, -, hl, -⟩
  · exact h
  have hP : ∀ x y : ConstantInfo, x.toConstantVal = y.toConstantVal →
      arrayMkTyOk (some x) = arrayMkTyOk (some y) := fun x y e => by
    simp only [arrayMkTyOk, e]
  rw [shape_cv hP]
  rw [hP c (.axiomInfo c.toConstantVal) rfl] at h
  generalize c.toConstantVal = cv at h hl
  obtain ⟨nm, lps, ty⟩ := cv
  simp only [arrayMkTyOk, ConstantInfo.toConstantVal] at h hl ⊢
  match lps, ty, ps, hl, h with
  | [p], .forallE (.sort u1) (.forallE (.app (.const l1 us1) (.bvar 0))
      (.app (.const a1 us2) (.bvar 1))), [p'], _, h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    simp [ConstantVal.atLps, Expr.instantiateLevelParams, Level.subst, Level.subst.go]

/-- **A literal name's stored constant has its shape**, off `EnvWF`. -/
theorem shape_of_wf {env : Env} (hwf : EnvWF env) {n : Name} {c : ConstantInfo}
    (hf : env.find? n = some c) :
    (n = listName → listTyOk (some c) = true) ∧ (n = listNilName → listNilTyOk (some c) = true) ∧
    (n = listConsName → listConsTyOk (some c) = true) ∧ (n = arrayName → arrayTyOk (some c) = true) ∧
    (n = arrayMkName → arrayMkTyOk (some c) = true) := by
  have hs := hwf.shapes c (Env.find?_mem hf)
  have hn : c.name = n := Env.find?_name hf
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
    simpa (config := { decide := true }) [litShapeOk, hn] using hs

theorem list_copy {env env' : Env} (h : CopiesEnv env env') {n : Name}
    {P : Option ConstantInfo → Bool}
    (hsh : ∀ c, env.find? n = some c → P (some c) = true)
    (hcp : ∀ {c c'}, ConstCopy c c' → P (some c) = true → P (some c') = true) :
    P (env'.find? n) = P (env.find? n) := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2, hcp hr (hsh c h1), hsh c h1]

theorem copy0 {env env' : Env} (h : CopiesEnv env env') {n : Name}
    {P : Option ConstantInfo → Bool}
    (hP : ∀ {o}, P o = true → ∃ c, o = some c ∧ c.toConstantVal.levelParams.length = 0) :
    P (env'.find? n) = P (env.find? n) := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact pred_copy0 hP hr

/-- **A copied environment is a copy in the reading's sense.** -/
theorem CopiesEnv.copy {env env' : Env} (hwf : EnvWF env) (h : CopiesEnv env env') :
    CopyEnv env env' := by
  have hnat : ConLeche.natLitSupported env' = ConLeche.natLitSupported env := by
    simp only [ConLeche.natLitSupported, copy0 h natIndOk_len, copy0 h natZeroOk_len,
      copy0 h natSuccOk_len]
  refine ⟨fun n => ?_, hnat, ?_, fun T i => ?_⟩
  · rcases h.find n with h1 | ⟨c, c', h1, h2, hr⟩
    · exact .inl h1
    · exact .inr ⟨c, c', h1, h2, hr.lpsCopy⟩
  · simp only [ConLeche.strLitSupported, ConLeche.byteLitSupported, hnat, copy0 h stringTyOk_len,
      copy0 h stringOfByteArrayTyOk_len, copy0 h byteArrayTyOk_len, copy0 h byteArrayMkTyOk_len,
      copy0 h uint8TyOk_len, copy0 h uint8OfNatTyOk_len,
      list_copy h (fun c hc => (shape_of_wf hwf hc).2.2.2.1 rfl) arrayTyOk_copy,
      list_copy h (fun c hc => (shape_of_wf hwf hc).2.2.2.2 rfl) arrayMkTyOk_copy,
      list_copy h (fun c hc => (shape_of_wf hwf hc).1 rfl) listTyOk_copy,
      list_copy h (fun c hc => (shape_of_wf hwf hc).2.1 rfl) listNilTyOk_copy,
      list_copy h (fun c hc => (shape_of_wf hwf hc).2.2.1 rfl) listConsTyOk_copy]
  · have hs : ∀ n, (env'.find? n).isSome = (env.find? n).isSome := fun n => by
      rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, -⟩
      · rw [h1, h2]
      · rw [h1, h2]; rfl
    simp only [Env.findProj?, Env.findTable?, hs, h.tables]

/-! ## A copy reads as its original, positionally -/

theorem assign_zeros : ∀ (qs : List Name) (l : List Nat), (∀ x ∈ l, x = 0) → ∀ q : Name,
    Level.assign qs l q = 0
  | q₀ :: qs, x :: l, h, q => by
    simp only [Level.assign]
    split
    · exact h x List.mem_cons_self
    · exact assign_zeros qs l (fun y hy => h y (List.mem_cons_of_mem _ hy)) q
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

/-- **The positional assignment across a renaming**: at the names `ps` (distinct), the renaming of
`qs` (as many) by `ps`'s parameters reads `qs` as `qs`'s own assignment of the same values — at
every name and for value lists of every length (`Level.assign` reads a missing value as `0`). -/
theorem assign_rename : ∀ {ps qs : List Name} {vals : List Nat}, ps.Nodup →
    qs.length = ps.length → ∀ q : Name,
      Level.assign qs ((ps.map Level.param).map (Level.eval (Level.assign ps vals))) q
        = Level.assign qs vals q
  | [], [], _, _, _, q => by simp [Level.assign]
  | _ :: _, [], _, _, hl, _ => nomatch hl
  | [], _ :: _, _, _, hl, _ => nomatch hl
  | p :: ps, q₀ :: qs, [], _, _, q => by
    refine (assign_zeros _ _ (fun x hx => ?_) q).trans (assign_zeros _ [] (by simp) q).symm
    rw [List.map_map] at hx
    obtain ⟨p', -, rfl⟩ := List.mem_map.mp hx
    show Level.assign (p :: ps) [] p' = 0
    rfl
  | p :: ps, q₀ :: qs, v :: vs, hnd, hl, q => by
    obtain ⟨hp, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := assign_rename (vals := vs) hnd' (Nat.succ.inj hl) q
    have htail : (ps.map Level.param).map (Level.eval (Level.assign (p :: ps) (v :: vs)))
        = (ps.map Level.param).map (Level.eval (Level.assign ps vs)) := by
      simp only [List.map_map]
      refine List.map_congr_left fun p' hp' => ?_
      show Level.assign (p :: ps) (v :: vs) p' = Level.assign ps vs p'
      simp only [Level.assign]
      split
      · next he => subst he; exact absurd hp' hp
      · rfl
    simp only [List.map_cons, htail]
    show (if q₀ = q then Level.assign (p :: ps) (v :: vs) p else _) = _
    simp only [Level.assign, ite_true, ih]

/-- **A term renamed, at the new names' assignment**, reads as the term at the old names'
assignment of the same values. -/
theorem eval_instLevels_rename {M : Name → List Nat → V} {σ : Nat → V} {ps qs : List Name}
    (hnd : ps.Nodup) (hl : qs.length = ps.length) {e : Expr}
    (hdef : e.allLevelParamsDefined qs = true) (vals : List Nat) (ρ : Nat → V) :
    eval M (Level.assign ps vals) σ ρ (e.instantiateLevelParams qs (ps.map Level.param))
      = eval M (Level.assign qs vals) σ ρ e := by
  rw [eval_instLevels_assign (by rw [List.length_map]; exact hl.symm) hdef,
    funext (assign_rename hnd hl)]

theorem WD_instLevels_rename {M : Name → List Nat → V} {σ : Nat → V} {ps qs : List Name}
    (hnd : ps.Nodup) (hl : qs.length = ps.length) {e : Expr}
    (hdef : e.allLevelParamsDefined qs = true) (vals : List Nat) (ρ : Nat → V) :
    WellDenoted M (Level.assign ps vals) σ ρ (e.instantiateLevelParams qs (ps.map Level.param))
      ↔ WellDenoted M (Level.assign qs vals) σ ρ e := by
  rw [WD_instLevels_assign (by rw [List.length_map]; exact hl.symm) hdef,
    funext (assign_rename hnd hl)]

/-- **A copied constant's type reads as its original's** at the same level values (of any
length), with its grading. -/
theorem ConstCopy.eval_type {env : Env} (hwf : EnvWF env) {n : Name} {c c' : ConstantInfo}
    (hf : env.find? n = some c) (hr : ConstCopy c c') (M : Name → List Nat → V)
    (vals : List Nat) (σ : Nat → V) (ρ : Nat → V) :
    eval M (Level.assign c'.toConstantVal.levelParams vals) σ ρ c'.toConstantVal.type
        = eval M (Level.assign c.toConstantVal.levelParams vals) σ ρ c.toConstantVal.type ∧
      (WellDenoted M (Level.assign c'.toConstantVal.levelParams vals) σ ρ c'.toConstantVal.type
        ↔ WellDenoted M (Level.assign c.toConstantVal.levelParams vals) σ ρ
            c.toConstantVal.type) := by
  rcases hr with rfl | ⟨ps, rfl, hnd, hl, -⟩
  · exact ⟨rfl, Iff.rfl⟩
  · have hdef := (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    rw [atLps_cv]
    exact ⟨eval_instLevels_rename hnd hl hdef vals ρ, WD_instLevels_rename hnd hl hdef vals ρ⟩

/-- **A copied definition's value reads as its original's** at the same level values. -/
theorem ConstCopy.eval_value {env : Env} (hwf : EnvWF env) {n : Name} {c : ConstantInfo}
    {cv' : ConstantVal} {v' : Expr} {hint : ConLeche.ReducibilityHint}
    (hf : env.find? n = some c) (hr : ConstCopy c (.defnInfo cv' v' hint))
    (M : Name → List Nat → V) (vals : List Nat) (σ : Nat → V) (ρ : Nat → V) :
    ∃ cv v, c = .defnInfo cv v hint ∧
      eval M (Level.assign cv'.levelParams vals) σ ρ v'
        = eval M (Level.assign cv.levelParams vals) σ ρ v ∧
      (WellDenoted M (Level.assign cv'.levelParams vals) σ ρ v'
        ↔ WellDenoted M (Level.assign cv.levelParams vals) σ ρ v) := by
  rcases hr with he | ⟨ps, he, hnd, hl, -⟩
  · exact ⟨cv', v', he.symm, rfl, Iff.rfl⟩
  · cases c with
    | defnInfo cv v hint₀ =>
      simp only [ConstantInfo.atLps, ConstantInfo.defnInfo.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨-, -, -, -, hd, -⟩ := hwf.consts _ (ConLeche.Env.find?_mem hf)
      obtain ⟨-, hdef, -, -⟩ := hd cv v _ rfl
      refine ⟨cv, v, rfl, ?_, ?_⟩
      · exact eval_instLevels_rename hnd hl hdef vals ρ
      · exact WD_instLevels_rename hnd hl hdef vals ρ
    | _ => simp [ConstantInfo.atLps] at he

end ConLeche.Model
