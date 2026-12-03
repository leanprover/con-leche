module

public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Kernel.Inductives.BlockTail
import ConLeche.Verify.Inductives.NestScope

public section

/-!
# The generated recursors' cons, model-free (task NOTERM, wave B, L5 Gen bulk)

The facts of the generated stage's cons (`consBlockRecsT pp 0 out envC`) that the stage's rows
(`GenRows`, `Model/Inductives/GenRecFinal.lean`) read off the run alone:

* `GenCons.tables_consBlockRecsT`, `GenCons.find?_consBlockRecsT_keep`,
  `GenCons.find?_consBlockRecsT_new` — the cons keeps the tables, keeps every lookup at a name
  no recursor carries, and finds a recursor's record at its name (the names distinct);
* `GenCons.find?_consBlockRecsT_of_fresh`, `GenCons.findTable?_consBlockRecsT_of_fresh` — the
  two halves of `EnvExtS` at fresh recursor names;
* `GenRecRun.out_length`, `GenRecRun.out_at` — a stored recursor is its record over the
  generated type, checked as a constant (`classConstOk`), its rules the class's generated ones;
* `GenRecRun.names_fresh`, `GenRecRun.names_eq`, `GenRecRun.names_nodup`, `GenRecRun.lps_eq`
  (the recursors share the level parameters `recLps pp`, the records' pin `blockRecLpsOk`),
  `GenRecRun.prefix_eq` (rule prefix and major index are the generator's);
* `GenRecRun.new_find` — a constant of the cons not stored before is recursor `c := idxOf`,
  its record the generated one; `GenRecRun.rule_at` — each of its rules is the generated rule
  of its class's constructor.
-/

namespace ConLeche

/-! ## 1. The cons -/

namespace GenCons

theorem tables_consBlockRecsT (p : BlockShape) :
    ∀ (m : Nat) (out : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      (consBlockRecsT p m out env).tables = env.tables
  | _, [], _ => rfl
  | m, _ :: rest, _ => tables_consBlockRecsT p (m + 1) rest _

/-- **The cons keeps a lookup at a name no recursor carries.** -/
theorem find?_consBlockRecsT_keep (p : BlockShape) {n : Name} :
    ∀ (m : Nat) (out : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      (∀ t ∈ out, t.1.name ≠ n) → (consBlockRecsT p m out env).find? n = env.find? n
  | _, [], _, _ => rfl
  | m, t :: rest, env, h => by
    simp only [consBlockRecsT]
    rw [find?_consBlockRecsT_keep p (m + 1) rest _ fun t' ht' => h t' (List.mem_cons_of_mem _ ht'),
      Env.find?_cons]
    exact ite_eq_right (h t List.mem_cons_self)

/-- **A lookup in the cons**: stored before, or (the recursors' names distinct) the record of
the recursor carrying the name. -/
theorem find?_consBlockRecsT_new (p : BlockShape) {n : Name} {ci : ConstantInfo} :
    ∀ (m : Nat) (out : List (ConstantVal × TargetMajor × List Expr)) (env : Env),
      (out.map (·.1.name)).Nodup →
      (consBlockRecsT p m out env).find? n = some ci →
      env.find? n = some ci ∨ ∃ i t, out[i]? = some t ∧ t.1.name = n ∧
        ci = .recInfo t.1 (p.majorIdxAt (m + i)) (p.rulePrefixAt (m + i))
          (recKExpected p t.2.1) (generatedRules (p.rulePrefixAt (m + i)) t.2.1 t.2.2)
  | _, [], _, _, h => Or.inl h
  | m, t :: rest, env, hnd, h => by
    simp only [consBlockRecsT] at h
    have hnd' : (rest.map (·.1.name)).Nodup := by
      simp only [List.map_cons, List.nodup_cons] at hnd; exact hnd.2
    rcases find?_consBlockRecsT_new p (m + 1) rest _ hnd' h with h' | ⟨i, t', ht', hn, rfl⟩
    · rw [Env.find?_cons] at h'
      split at h'
      · next hn =>
        refine Or.inr ⟨0, t, rfl, hn, ?_⟩
        exact (Option.some.inj h').symm
      · exact Or.inl h'
    · refine Or.inr ⟨i + 1, t', by simpa using ht', hn, ?_⟩
      rw [show m + (i + 1) = m + 1 + i by omega]

/-- `EnvExtS.find` at fresh recursor names. -/
theorem find?_consBlockRecsT_of_fresh (p : BlockShape)
    {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env}
    (hfresh : ∀ t ∈ out, env.find? t.1.name = none) {n : Name} {ci : ConstantInfo}
    (h : env.find? n = some ci) : (consBlockRecsT p 0 out env).find? n = some ci := by
  rw [find?_consBlockRecsT_keep p 0 out env fun t ht hn => by
    rw [← hn, hfresh t ht] at h; exact nomatch h]
  exact h

/-- `EnvExtS.table` at fresh recursor names: the tables are the old ones, and a stored table's
structure is stored, so none waits for a recursor's name. -/
theorem findTable?_consBlockRecsT_of_fresh (p : BlockShape)
    {out : List (ConstantVal × TargetMajor × List Expr)} {env : Env} (henv : EnvWF env)
    (hfresh : ∀ t ∈ out, env.find? t.1.name = none) (T : Name) :
    (consBlockRecsT p 0 out env).findTable? T = env.findTable? T := by
  unfold Env.findTable?
  rw [tables_consBlockRecsT]
  cases hT : env.find? T with
  | some ci =>
    rw [find?_consBlockRecsT_of_fresh p hfresh hT]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split
    · rw [List.find?_eq_none]
      intro tb htb hq
      have hn : tb.structName = T := by simpa using hq
      have := (henv.tables tb htb).1
      rw [hn, hT] at this
      exact absurd this (by simp)
    · rfl

end GenCons

/-! ## 2. The run's recursors -/

/-- The recursors' shared level parameters (the records' pin `blockRecLpsOk`): the block's,
with the elimination parameter in front at a large eliminator. -/
@[expose] def recLps (p : BlockShape) : List Name :=
  if p.large then p.elim :: p.lps else p.lps

/-- The records' pin checks the level parameters. -/
theorem targetRecPins_lpsOk {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) : blockRecLpsOk q = true := by
  by_cases hn : blockRecLpsOk q = true
  · exact hn
  exfalso
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  simp only [hn, ↓reduceIte, Bool.false_eq_true] at h
  exact nomatch h

/-- The records' pin checks the family's names pairwise distinct. -/
theorem targetRecPins_nodupR {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) : (q.recs.map (·.cvR.name)).Nodup := by
  by_cases hn : (q.recs.map (·.cvR.name)).Nodup
  · exact hn
  exfalso
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  simp only [hn, ↓reduceIte] at h
  repeat' split at h
  all_goals exact nomatch h

/-- The records' pin checks one recursor per member: the recursors whose major is a member
are `k` (the name set) and eliminate distinct members. -/
theorem targetRecPins_own {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) :
    (q.recs.filter (·.tgt < q.k)).length = q.k ∧
      ((q.recs.filter (·.tgt < q.k)).map (·.tgt)).Nodup := by
  have hnd : ((q.recs.filter (·.tgt < q.k)).map (·.tgt)).Nodup := by
    by_cases hn : ((q.recs.filter (·.tgt < q.k)).map (·.tgt)).Nodup
    · exact hn
    exfalso
    unfold targetRecPins at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    simp only [hn, ↓reduceIte] at h
    repeat' split at h
    all_goals exact nomatch h
  refine ⟨?_, hnd⟩
  by_cases hn : blockRecNameSetOk { q with recs := q.recs.filter (·.tgt < q.k) } = true
  · unfold blockRecNameSetOk at hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    simpa [BlockShape.k] using hn.1.1
  exfalso
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  simp only [hn, ↓reduceIte, Bool.false_eq_true] at h
  repeat' split at h
  all_goals exact nomatch h

/-- **Every member has a recursor** (`targetRecPins_own`, by counting). -/
theorem targetRecPins_cover {q : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) q block = .ok ()) :
    ∀ t, t < q.k → ∃ rc ∈ q.recs, rc.tgt = t := by
  obtain ⟨hlen, hnd⟩ := targetRecPins_own h
  intro t ht
  apply Classical.byContradiction
  intro hno
  have hsub : (q.recs.filter (·.tgt < q.k)).map (·.tgt) ⊆ (List.range q.k).erase t := by
    intro x hx
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hm, hlt⟩ := List.mem_filter.mp hrc
    rw [List.nodup_range.mem_erase_iff]
    exact ⟨fun he => hno ⟨rc, hm, he⟩, List.mem_range.mpr (by simpa using hlt)⟩
  have := hnd.length_le_of_subset hsub
  rw [List.length_map, hlen, List.length_erase_of_mem (List.mem_range.mpr ht),
    List.length_range] at this
  omega

section Run

variable {fe₁ : FEnv} {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The stored family has one entry per record. -/
theorem GenRecRun.out_length (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    out.length = p.recs.length := by
  obtain ⟨hlenG, -⟩ := classRecTysOk_run R.stage.hcvGs
  obtain ⟨hlenO, -⟩ := classRecsRulesOk_run R.stage.hrules
  have hrc : R.rd.recCls.length = p.recs.length := by
    have hrd := R.hrd
    unfold ConLeche.classRead at hrd
    obtain ⟨rc0, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    obtain ⟨⟨_, body⟩, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    obtain ⟨slots, -, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    obtain ⟨recCls, hrc, hrd⟩ := Option.bind_eq_some_iff.mp hrd
    simp only [Option.pure_def, Option.some.injEq] at hrd
    rw [← hrd]
    exact option_mapM_length hrc
  rw [hlenO, hlenG, hrc, Nat.min_self]

/-- **A stored recursor**: its record `rc`, its class `cls`; the stored constant is the record's
name and level parameters over the generated type `gty`, checked as a constant at the
constructors' environment; its rules the class's generated ones. -/
theorem GenRecRun.out_at (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {c : Nat} (hc : c < out.length) :
    ∃ (rc : RecShape) (cls : Nat) (gty : Expr) (rhss : List Expr),
      p.recs[c]? = some rc ∧ R.rd.recCls[c]? = some cls ∧
      R.stage.cvGs[c]? = some { rc.cvR with type := gty } ∧
      out[c]? = some ({ rc.cvR with type := gty }, R.g.cls.getD cls default, rhss) ∧
      classGenRecTy R.g cls = some gty ∧
      rc.rP = R.g.nP + R.g.slots.length ∧ rc.mI = rc.rP + (R.g.cls.getD cls default).nIdx ∧
      classConstOk (pureOps .verified) (mkFEnv envC) { rc.cvR with type := gty } = .ok () ∧
      classRulesOk (pureOps .verified) (mkFEnv envC) (classFeR p R.stage.Ms R.stage.cvGs R.rd.recCls
        (mkFEnv envC)) R.g (classRecOf R.rd.recCls R.stage.cvGs) { rc.cvR with type := gty } cls
        (R.g.ctors.getD cls []) = .ok rhss := by
  have hco : c < p.recs.length := by rw [← R.out_length]; exact hc
  obtain ⟨-, hallG⟩ := classRecTysOk_run R.stage.hcvGs
  obtain ⟨-, hallO⟩ := classRecsRulesOk_run R.stage.hrules
  obtain ⟨cls, cvG, hcls, hG, ⟨T⟩⟩ := hallG c p.recs[c] (List.getElem?_eq_getElem hco)
  obtain ⟨rhss, ho, hrules⟩ := hallO c cvG cls hG hcls
  have hok := T.hcv
  rw [T.hcvG] at hG ho hok hrules
  exact ⟨p.recs[c], cls, T.gty, rhss, List.getElem?_eq_getElem hco, hcls, hG, ho, T.hgty,
    T.hrP, T.hmI, hok, hrules⟩

/-- The stored names are the records'. -/
theorem GenRecRun.names_eq (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    out.map (·.1.name) = p.recs.map (·.cvR.name) := by
  refine List.ext_getElem? fun c => ?_
  by_cases hc : c < out.length
  · obtain ⟨rc, _, gty, rhss, hrc, -, -, ho, -⟩ := R.out_at hc
    simp [List.getElem?_map, ho, hrc]
  · have hc' : ¬ c < p.recs.length := by rw [← R.out_length]; exact hc
    rw [List.getElem?_eq_none (by simpa using hc), List.getElem?_eq_none (by simpa using hc')]

theorem GenRecRun.names_nodup (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    (out.map (·.1.name)).Nodup := by
  rw [R.names_eq]; exact targetRecPins_nodupR R.stage.pins

/-- **The recursors' names are fresh** at the constructors' environment (`classConstOk`). -/
theorem GenRecRun.names_fresh (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    ∀ t ∈ out, envC.find? t.1.name = none := by
  intro t ht
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ht
  obtain ⟨rc, _, gty, rhss, -, -, -, ho, -, -, -, hok, -⟩ :=
    R.out_at (List.getElem?_eq_some_iff.mp hc).1
  rw [hc] at ho
  obtain rfl := Option.some.inj ho
  exact (classConstOk_inv hok).1

/-- **The recursors share the level parameters** `recLps p` (the records' pin). -/
theorem GenRecRun.lps_eq (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    ∀ t ∈ out, t.1.levelParams = recLps p := by
  intro t ht
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ht
  obtain ⟨rc, _, gty, rhss, hrc, -, -, ho, -⟩ := R.out_at (List.getElem?_eq_some_iff.mp hc).1
  rw [hc] at ho
  obtain rfl := Option.some.inj ho
  have hpin := targetRecPins_lpsOk R.stage.pins
  unfold blockRecLpsOk at hpin
  have hall := List.all_eq_true.mp hpin rc (List.mem_of_getElem? hrc)
  show rc.cvR.levelParams = recLps p
  unfold recLps
  split <;> simp_all

/-- **The rule prefix and the major index are the generator's.** -/
theorem GenRecRun.prefix_eq (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out)
    (hg : ClassGenScoped R.g) {c : Nat} (hc : c < out.length) :
    p.rulePrefixAt c = R.g.pre.length ∧
      p.majorIdxAt c = R.g.pre.length + (R.g.cls.getD (R.rd.recCls.getD c 0) default).nIdx := by
  obtain ⟨rc, cls, _, _, hrc, hcls, _, _, _, hrP, hmI, _⟩ := R.out_at hc
  have hpl := (ClassGen.prefixBinders_scoped hg hg.pre).1
  have hcl : R.rd.recCls.getD c 0 = cls := by rw [List.getD_eq_getElem?_getD, hcls]; rfl
  have hr : p.recs.getD c default = rc := by rw [List.getD_eq_getElem?_getD, hrc]; rfl
  rw [hcl]
  simp only [BlockShape.rulePrefixAt, BlockShape.majorIdxAt, hr]
  exact ⟨by rw [hrP, hpl], by rw [hmI, hrP, hpl]⟩

/-- **A constant of the cons not stored before is a stored recursor**: recursor
`c = (out.map (·.1.name)).idxOf n`, its record the generated one at its class's major, its
level parameters `recLps p`, its type the generated type of its class. -/
theorem GenRecRun.new_find (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {n : Name} {ci : ConstantInfo} (h : (consBlockRecsT p 0 out envC).find? n = some ci)
    (hn : envC.find? n = none) :
    ∃ (c : Nat) (t : ConstantVal × TargetMajor × List Expr) (gty : Expr),
      c < out.length ∧ out[c]? = some t ∧ (out.map (·.1.name)).idxOf n = c ∧ t.1.name = n ∧
      ci = .recInfo t.1 (p.majorIdxAt c) (p.rulePrefixAt c) (recKExpected p t.2.1)
        (generatedRules (p.rulePrefixAt c) t.2.1 t.2.2) ∧
      t.1.levelParams = recLps p ∧
      t.2.1 = R.g.cls.getD (R.rd.recCls.getD c 0) default ∧
      classGenRecTy R.g (R.rd.recCls.getD c 0) = some gty ∧ t.1.type = gty ∧
      classConstOk (pureOps .verified) (mkFEnv envC) t.1 = .ok () := by
  rcases GenCons.find?_consBlockRecsT_new p 0 out envC R.names_nodup h with h' | ⟨c, t, ht, htn, hci⟩
  · rw [hn] at h'; exact nomatch h'
  have hc : c < out.length := (List.getElem?_eq_some_iff.mp ht).1
  rw [Nat.zero_add] at hci
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, ho, hgty, -, -, hok, -⟩ := R.out_at hc
  rw [ht] at ho
  obtain rfl := Option.some.inj ho
  have hcl : R.rd.recCls.getD c 0 = cls := by rw [List.getD_eq_getElem?_getD, hcls]; rfl
  have hidx : (out.map (·.1.name)).idxOf n = c := by
    have hnd := R.names_nodup
    have hget : (out.map (·.1.name))[c]? = some n := by rw [List.getElem?_map, ht]; exact congrArg some htn
    obtain ⟨hcl', hgc⟩ := List.getElem?_eq_some_iff.mp hget
    rw [← hgc]
    exact List.Nodup.idxOf_getElem hnd c hcl'
  refine ⟨c, _, gty, hc, ht, hidx, htn, hci, R.lps_eq _ (List.mem_of_getElem? ht), by rw [hcl],
    by rw [hcl]; exact hgty, rfl, hok⟩

/-- **A stored rule is the generated rule of its class's constructor**: rule `rl` of recursor
`c` (class `cls`) is constructor `i` of the major, the generator's `x`, its right-hand side the
generated rule (`classGenRule` at the recursor's own level parameters), checked at the rule-less
recursors' environment; it fires `.nested` at an outside major, `.plain` at a member. -/
theorem GenRecRun.rule_at (R : GenRecRun .verified fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {c : Nat} {t : ConstantVal × TargetMajor × List Expr} (ht : out[c]? = some t)
    {rl : RecRule} (hrl : rl ∈ generatedRules (p.rulePrefixAt c) t.2.1 t.2.2) :
    ∃ (i : Nat) (ctor : ConstantVal × Nat) (x : ClassCtor) (gen : Expr),
      t.2.1.ctors[i]? = some ctor ∧ t.2.2[i]? = some gen ∧
      (R.g.ctors.getD (R.rd.recCls.getD c 0) [])[i]? = some x ∧
      x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
      rl.ctor = ctor.1.name ∧ rl.nfields = ctor.2 ∧ rl.rhs = gen ∧
      rl.fire = (match t.2.1.member with
        | none => auxRuleFire t.2.1 (p.rulePrefixAt c)
        | some _ => .plain) ∧
      classGenRule R.g (classRecOf R.rd.recCls R.stage.cvGs) (t.1.levelParams.map .param)
        (R.rd.recCls.getD c 0) x = some gen ∧
      Nonempty (ClassCtorRun .verified envC p (p.formers.map (·.type)) R.rd R.stage.Ms
        (R.rd.recCls.getD c 0) ctor x) ∧
      Nonempty (ClassRuleRun .verified (mkFEnv envC) (classFeR p R.stage.Ms R.stage.cvGs R.rd.recCls
        (mkFEnv envC)) t.1 (R.g.nP + R.g.slots.length + x.nF) gen gen) := by
  -- the rule's constructor and right-hand side
  obtain ⟨i, ctor, rhs, hctor, hrhs, hrc, hrn, hrr, hrf⟩ : ∃ (i : Nat) (ctor : ConstantVal × Nat) (rhs : Expr),
      t.2.1.ctors[i]? = some ctor ∧ t.2.2[i]? = some rhs ∧
      rl.ctor = ctor.1.name ∧ rl.nfields = ctor.2 ∧ rl.rhs = rhs ∧
      rl.fire = (match t.2.1.member with
          | none => auxRuleFire t.2.1 (p.rulePrefixAt c)
          | some _ => .plain) := by
    have hsum : ∀ {cs : List (ConstantVal × Nat)} {rs : List Expr} {r : RecRule},
        r ∈ sumRules cs rs → ∃ (i : Nat) (ctor : ConstantVal × Nat) (rhs : Expr),
          cs[i]? = some ctor ∧ rs[i]? = some rhs ∧
          r = ⟨ctor.1.name, ctor.2, .plain, rhs⟩ := by
      intro cs
      induction cs with
      | nil => intro rs r h; simp [sumRules] at h
      | cons c0 cs ih =>
        intro rs r h
        cases rs with
        | nil => simp [sumRules] at h
        | cons r0 rs =>
          simp only [sumRules, List.mem_cons] at h
          rcases h with rfl | h
          · exact ⟨0, c0, r0, rfl, rfl, rfl⟩
          · obtain ⟨i, ctor, rhs, h1, h2, h3⟩ := ih h
            exact ⟨i + 1, ctor, rhs, by simpa using h1, by simpa using h2, h3⟩
    unfold generatedRules at hrl
    dsimp only at hrl
    cases hM : t.2.1.member with
    | some _ =>
      rw [hM] at hrl
      obtain ⟨i, ctor, rhs, h1, h2, rfl⟩ := hsum hrl
      exact ⟨i, ctor, rhs, h1, h2, rfl, rfl, rfl, by simp⟩
    | none =>
      rw [hM] at hrl
      obtain ⟨rl₀, hrl₀, rfl⟩ := List.mem_map.mp hrl
      obtain ⟨i, ctor, rhs, h1, h2, rfl⟩ := hsum hrl₀
      exact ⟨i, ctor, rhs, h1, h2, rfl, rfl, rfl, by simp⟩
  have hr : (tgtRs out)[c]? = some (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    simp [tgtRs, List.getElem?_map, ht]
  obtain ⟨rc, cls, x, gen, -, hcls, -, ho, -, -, hx, ⟨CR⟩, -, hxn, hxc, hgen, ⟨RR⟩⟩ :=
    genRuleAt R hr hctor hrhs
  rw [ht] at ho
  have hcl : R.rd.recCls.getD c 0 = cls := by rw [List.getD_eq_getElem?_getD, hcls]; rfl
  have hout := RR.hout
  subst hout
  refine ⟨i, ctor, x, rhs, hctor, hrhs, by rw [hcl]; exact hx, hxc, hxn, hrc, hrn, hrr, hrf,
    by rw [hcl]; exact hgen, by rw [hcl]; exact ⟨CR⟩, ⟨RR⟩⟩

end Run

end ConLeche
