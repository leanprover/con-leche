module

public import ConLeche.Verify.Locality.GenRec
public import ConLeche.Kernel.Inductives.BlockTail
public import ConLeche.Kernel.Inductives.IotaRead
import ConLeche.Verify.CheckerF

public section

/-!
# An inductive block's check, at two environments

`checkBlock_sim`: at two environments that agree on `N`, a block whose records mention names of `N`
only is accepted at both or at neither, and adds the same constants and projection tables.
-/

namespace ConLeche.Verify

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env}

/-- **Two environments that a check extended alike**: the same constants and tables pushed on both,
which mention names of `N` only. -/
@[expose] def SamePush (N : Name → Prop) (env₂ env₁ : Env) (c d : Env) : Prop :=
  ∃ L Q, c = env₂.pushDelta L Q ∧ d = env₁.pushDelta L Q ∧ (∀ c ∈ L, ScEntry N c) ∧
    ∀ t ∈ Q, ScTable N t

theorem SamePush.agree (hx : Agree N env₁ env₂) {c d : Env} (h : SamePush N env₂ env₁ c d) :
    Agree N d c := by
  obtain ⟨L, Q, rfl, rfl, hL, hQ⟩ := h
  exact hx.push hL hQ

/-! ## What a block installs -/

/-- The block's records mention names of `N` only. -/
structure ScBlock (N : Name → Prop) (p : BlockShape) : Prop where
  members : ∀ ms ∈ p.members, ScMember N ms
  recs : ∀ rc ∈ p.recs, ScRec N rc

theorem ScBlock.memberNames {p : BlockShape} (h : ScBlock N p) : ∀ n ∈ p.memberNames, N n := by
  intro n hn
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hn
  exact (h.members ms hms).1.1

theorem sc_blockCapsAt {p : BlockShape} (h : ScBlock N p) (i : Nat) (r : Bool) :
    (∀ c ∈ (blockCapsAt p i r).ctors, N c) ∧ ∀ m ∈ (blockCapsAt p i r).all, N m := by
  have hc : ∀ c ∈ (p.members.getD i default).ctors, N c.1.name := by
    rw [List.getD_eq_getElem?_getD]
    cases hm : p.members[i]? with
    | none => exact fun _ h => nomatch h
    | some ms => exact fun c hc => ((h.members ms (List.mem_of_getElem? hm)).2.2 c hc).1
  unfold blockCapsAt
  revert hc
  generalize (p.members.getD i default).ctors = cs
  intro hc
  cases cs with
  | nil => exact ⟨(fun _ h => nomatch h), h.memberNames⟩
  | cons c cs =>
    cases cs with
    | nil =>
      refine ⟨fun n hn => ?_, h.memberNames⟩
      rw [List.mem_singleton.mp hn]
      exact hc c List.mem_cons_self
    | cons c' cs =>
      refine ⟨fun n hn => ?_, h.memberNames⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      exact hc a ha

theorem sc_dropVars (k : Nat) : ∀ {e : Expr}, Sc N e → Sc N (e.dropVars k) := by
  induction k with
  | zero => exact fun h => h
  | succ k ih => exact fun h => ih (res_instantiate1 (v := .sort .zero) trivial _ 0 h)

theorem sc_recFire {p : BlockShape} {rc : RecShape} (h : ScRec N rc) :
    ∀ ls pins, recFire p rc = .nested ls pins → ∀ x ∈ pins, Sc N x := by
  intro ls pins hf
  unfold recFire at hf
  split at hf
  · exact nomatch hf
  · split at hf
    · rename_i hs
      split at hf
      · cases hf
        exact scAll_map.mpr fun a ha =>
          sc_dropVars _ (ScAll.take (res_getAppArgs (sc_stripPis h.1.2 hs).2.1) _ a ha)
      · exact nomatch hf
    · exact nomatch hf

theorem sc_blockRecs (p : BlockShape) : ∀ {rcs : List RecShape}, (∀ rc ∈ rcs, ScRec N rc) →
    ∀ c ∈ blockRecs p rcs, ScEntry N c
  | [], _, _, h => nomatch h
  | rc :: rcs, h, c, hc => by
    have h1 := h rc List.mem_cons_self
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨h1.1.2, fun r hr => ?_⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact ⟨(h1.2 r' hr').1, (h1.2 r' hr').2, sc_recFire h1⟩
    · exact sc_blockRecs p (fun a ha => h a (List.mem_cons_of_mem _ ha)) c hc

theorem sc_blockConstants {p : BlockShape} (h : ScBlock N p) :
    ∀ c ∈ blockConstants p, ScEntry N c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨⟨cv, i⟩, hm, rfl⟩ := List.mem_map.mp hc
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hm)
      exact ⟨(h.members ms hms).2.1.2, sc_blockCapsAt h _ _⟩
    · obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact ⟨((h.members ms hms).2.2 a ha).2, (h.members ms hms).1.1⟩
  · exact sc_blockRecs p h.recs c hc

theorem mem_projMembersFrom {p : BlockShape} : ∀ {l : List MemberShape} {i : Nat} {ms : MemberShape},
    ms ∈ projMembersFrom p i l → ms ∈ l
  | [], _, _, h => nomatch h
  | a :: l, i, ms, h => by
    unfold projMembersFrom at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_projMembersFrom h)
    · exact List.mem_cons_of_mem _ (mem_projMembersFrom h)

/-- The tables, each with its structure's name. -/
theorem sc_blockTables (p : BlockShape) : ∀ {mss : List MemberShape} {Q : List ProjTable},
    (∀ ms ∈ mss, ScMember N ms) → blockTables p mss = some Q →
    ∀ t ∈ Q, N t.structName ∧ ScTable N t
  | [], Q, _, h, t, ht => by cases h; exact nomatch ht
  | ms :: mss, Q, hm, h, t, ht => by
    have ih := fun Q' => sc_blockTables p (mss := mss) (Q := Q')
      fun a ha => hm a (List.mem_cons_of_mem _ ha)
    have h1 := hm ms List.mem_cons_self
    simp only [blockTables] at h
    split at h
    · rename_i c hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨bodies, hb, Q', hQ', rfl⟩ := h
      have hcm : ScCV N c.1 := by
        unfold MemberShape.structCtor? at hc
        split at hc
        · rename_i c' hcs
          split at hc
          · cases hc
            exact h1.2.2 c (by rw [hcs]; exact List.mem_cons_self)
          · exact nomatch hc
        · exact nomatch hc
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨h1.2.1.1, hcm.1, sc_structProjBodies h1.2.1.1 hcm.2 hb⟩
      · exact ih Q' hQ' t ht
    · exact ih Q h t ht

/-! ## The stages -/

theorem Agree.consBlockInds {p : BlockShape} (hp : ScBlock N p) (r : Bool) :
    ∀ {cvs : List ConstantVal} (i : Nat) {env₁ env₂ : Env}, Agree N env₁ env₂ →
    (∀ cv ∈ cvs, Sc N cv.type) →
    Agree N (consBlockInds p r cvs i env₁) (consBlockInds p r cvs i env₂)
  | [], _, _, _, h, _ => h
  | cv :: _, i, _, _, h, hc =>
    Agree.consBlockInds hp r (i + 1)
      (h.cons ⟨hc cv List.mem_cons_self, sc_blockCapsAt hp _ _⟩)
      fun a ha => hc a (List.mem_cons_of_mem _ ha)

theorem Agree.consSumCtors (nP : Nat) {T : Name} (hT : N T) : ∀ {cs : List (ConstantVal × Nat)}
    {env₁ env₂ : Env}, Agree N env₁ env₂ → ScCtors N cs →
    Agree N (consSumCtors nP T cs env₁) (consSumCtors nP T cs env₂)
  | [], _, _, h, _ => h
  | c :: cs, _, _, h, hc =>
    Agree.consSumCtors nP hT (cs := cs)
      (Agree.cons h (c := .ctorInfo c.1 nP c.2 T) ⟨(scCtors_cons.mp hc).1.2, hT⟩)
      (scCtors_cons.mp hc).2

theorem Agree.consBlockCtors (nP : Nat) : ∀ {gs : List (Name × List (ConstantVal × Nat))}
    {env₁ env₂ : Env}, Agree N env₁ env₂ → (∀ g ∈ gs, N g.1 ∧ ScCtors N g.2) →
    Agree N (consBlockCtors nP gs env₁) (consBlockCtors nP gs env₂)
  | [], _, _, h, _ => h
  | (_, _) :: gs, _, _, h, hc =>
    have h1 := hc _ List.mem_cons_self
    Agree.consBlockCtors nP (gs := gs) (Agree.consSumCtors nP h1.1 h h1.2)
      fun a ha => hc a (List.mem_cons_of_mem _ ha)

/-- A pass's outcome: the environment with the formers, and what the walks found. -/
structure ScPass (N : Name → Prop) (E : Env) (q : BlockPass Env) : Prop where
  block : ScBlock N q.p
  params : ScAll N q.params
  tbl : ∀ e ∈ q.tbl.toList, ScNf N e
  read : ∃ f, classRead q.p.nP f q.p.recs = some q.rd
  len : q.cls.length = q.rd.classes.length
  cls : ∀ M ∈ q.cls, ScMajor N M
  env : q.env₁ = E

section
variable (hx : Agree N env₁ env₂)
include hx

theorem checkBlockInds_sim {p : BlockShape} (hp : ScBlock N p) (r : Bool) :
    SimR (fun c d => c.2 = d.2 ∧ ScBlock N d.2 ∧ Agree N d.1 c.1)
      (checkBlockInds (pureOps .verified) env₂ p r) (checkBlockInds (pureOps .verified) env₁ p r) := by
  unfold checkBlockInds
  have hm := hp.members
  split
  · exact SimR.err
  · rename_i ms0 rest hms
    rw [hms] at hm
    refine SimR.bind (checkBlockTele_sim hx p.nP (hm ms0 List.mem_cons_self).1) fun q hq => ?_
    refine SimR.bind (checkBlockTeles_sim hx p.nP fun a ha => (hm a (List.mem_cons_of_mem _ ha)).1)
      fun cvs hcvs => ?_
    refine SimR.bind (checkBlockAgree_sim hx p.nP hq q.2 hcvs) fun _ _ => ?_
    have hp' : ScBlock N (p.withSort q.2) := ⟨hp.members, hp.recs⟩
    refine SimR.pure ⟨rfl, hp', Agree.consBlockInds hp' r 0 hx fun cv hcv => ?_⟩
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    exact (hp.members ms hms).2.1.2

omit hx in
/-- The walk's context at a block. -/
theorem blockNestCtx_sim {p : BlockShape} (hp : ScBlock N p) :
    SimR (fun c d => ∃ ctx, c = (ctxAt ctx env₂, c.2) ∧ d = (ctxAt ctx env₁, c.2) ∧ ScCtx N ctx ∧
        ScAll N c.2)
      (blockNestCtx (m := CheckM) p env₂.find?) (blockNestCtx (m := CheckM) p env₁.find?) := by
  have hfs : ∀ cv ∈ p.formers, Sc N cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    exact (hp.members ms hms).1.2
  unfold blockNestCtx
  refine SimR.bind Sim.unwrap fun cv0 h0 => ?_
  refine SimR.bind Sim.unwrap fun pq hpq => ?_
  have hc : ScCtx N (p.nestCtx pq.1 env₁.find?) :=
    ⟨hp.memberNames, (sc_openPis (hfs cv0 (List.mem_of_mem_head? h0)) hpq).1, hfs⟩
  dsimp only
  refine SimR.bind (P := fun h => nestHoles (p.nestCtx pq.1 env₁.find?) = some h) Sim.unwrap
    fun holes hh => ?_
  exact SimR.pure ⟨p.nestCtx pq.1 env₁.find?, rfl, rfl, hc, sc_nestHoles hc hh⟩

omit hx in
theorem nestUniform_at (ctx : NestCtx) (css : List (List (ConstantVal × Nat))) :
    nestUniform (m := CheckM) (ctxAt ctx env₂) css = nestUniform (ctxAt ctx env₁) css := rfl

theorem checkBlockPositivity_sim {p : BlockShape} (hp : ScBlock N p) :
    Sim (fun r => ScState N r.2) (checkBlockPositivity (pureOps .verified) env₂ env₂.find? p)
      (checkBlockPositivity (pureOps .verified) env₁ env₁.find? p) := by
  unfold checkBlockPositivity
  refine SimR.bindR (blockNestCtx_sim hp) fun c d hcd => ?_
  obtain ⟨c1, holes⟩ := c
  obtain ⟨ctx, hc, rfl, hctx, hh⟩ := hcd
  cases hc
  dsimp only
  rw [nestUniform_at (env₂ := env₂) (env₁ := env₁)]
  refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun _ _ => ?_
  refine SimR.bind (nestRoot_sim hx hctx hh (fun cs hcs => ?_) ScState.empty) fun r hr => ?_
  · obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcs
    exact (hp.members ms hms).2.2
  · exact SimR.bind (checkAbsCtorSortsAll_sim hx ctx hr.1) fun _ _ => Sim.pure hr.2

theorem checkBlockPass_sim {p : BlockShape} (hp : ScBlock N p) (r : Bool) :
    SimR (fun c d => c = { d with env₁ := c.env₁ } ∧ Agree N d.env₁ c.env₁ ∧ ScPass N d.env₁ d)
      (checkBlockPass (pureOps .verified) env₂ p r) (checkBlockPass (pureOps .verified) env₁ p r) := by
  unfold checkBlockPass
  refine SimR.bindR (checkBlockInds_sim hx hp r) fun c d hcd => ?_
  obtain ⟨E₂, p₁⟩ := c
  obtain ⟨E₁, p₁'⟩ := d
  obtain ⟨h, hp₁, hE⟩ := hcd
  cases h
  dsimp only at hp₁ hE ⊢
  refine SimR.bind (checkBlockCtors_sim hE hE p₁ hp₁.members) fun _ _ => ?_
  refine SimR.bindR (blockNestCtx_sim hp₁) fun c d hcd => ?_
  obtain ⟨c1, holes⟩ := c
  obtain ⟨ctx, hc, rfl, hctx, hh⟩ := hcd
  cases hc
  dsimp only
  refine SimR.bind (checkBlockClasses_sim hE hp₁.members hp₁.recs hctx.params) fun q hq => ?_
  refine SimR.bind (checkBlockPositivity_sim hE hp₁) fun r hr => ?_
  refine SimR.bind (nestSeeds_sim hE hctx (fun k hk => ?_) hr) fun st hst => ?_
  · obtain ⟨M, hM, hk⟩ := List.mem_filterMap.mp hk
    split at hk
    · cases hk
      have hM := hq.2.2 M hM
      exact ⟨hM.ind, scAll_map.mpr fun x hx => sc_replaceFVars (sc_nestKeyMap hctx.params hh)
        (sc_replaceApps (sc_nestCanonSub _ _ _) _ _ (hM.ds x hx))⟩
    · exact nomatch hk
  · exact SimR.pure ⟨rfl, hE, hp₁, hctx.params, fun e he => hst e (Array.mem_toList_iff.mp he),
      ⟨_, hq.1⟩, hq.2.1, hq.2.2, rfl⟩

/-! ## The stream's recursors against the generated ones -/

theorem recDomsAt_sim (rec : Name) {ss gs : List Expr} (hs : ScAll N ss) (hg : ScAll N gs) :
    ∀ (j k : Nat), Sim TT (recDomsAt (pureOps .verified) env₂ rec ss gs j k)
      (recDomsAt (pureOps .verified) env₁ rec ss gs j k)
  | _, 0 => Sim.unit
  | j, k + 1 => by
    simp only [recDomsAt]
    refine SimR.bind Sim.unwrap fun a ha => SimR.bind Sim.unwrap fun b hb => ?_
    refine SimR.bind (isDefEq_sim hx _ (sc_fvarTypeD (hs.get? ha)) (sc_fvarTypeD (hg.get? hb)))
      fun v _ => ?_
    sim
    exact recDomsAt_sim rec hs hg (j + 1) k

theorem recTyCheck_sim (rec : Name) (lps : List Name) (n : Nat) {s g : Expr} (hs : Sc N s)
    (hg : Sc N g) :
    Sim TT (recTyCheck (pureOps .verified) (mkFEnv env₂) rec lps n s g)
      (recTyCheck (pureOps .verified) (mkFEnv env₁) rec lps n s g) := by
  unfold recTyCheck
  simp only [constsResolveF_eq, constsResolve_ext hx hs, mkFEnv_env]
  sim
  refine SimR.bind (inferType_sim hx 0 hs) fun st hst => ?_
  refine SimR.bind (ensureSort_sim hx 0 hst) fun _ _ => ?_
  unfold recTyOpened
  split
  · rename_i h1 h2
    have a := sc_openPis hs h1
    have b := sc_openPis hg h2
    refine SimR.bind (recDomsAt_sim hx rec a.1 b.1 0 n) fun _ _ => ?_
    refine SimR.bind (isDefEq_sim hx n a.2 b.2) fun v _ => ?_
    sim
  · exact SimR.err
  · exact SimR.err

theorem ruleAgree_sim (rec ctor : Name) (lps : List Name) {s g : Expr} (hs : Sc N s) (hg : Sc N g) :
    Sim TT (ruleAgree (pureOps .verified) (mkFEnv env₂) rec ctor lps s g)
      (ruleAgree (pureOps .verified) (mkFEnv env₁) rec ctor lps s g) := by
  unfold ruleAgree
  simp only [constsResolveF_eq, constsResolve_ext hx hs, mkFEnv_env]
  sim
  refine SimR.bind (inferType_sim hx 0 hs) fun ts hts => ?_
  refine SimR.bind (inferType_sim hx 0 hg) fun tg htg => ?_
  refine SimR.bind (isDefEq_sim hx 0 hts htg) fun v _ => ?_
  sim
  refine SimR.bind (isDefEq_sim hx 0 hs hg) fun v _ => ?_
  sim

theorem streamRulesCheck_sim (rec : Name) (lps : List Name) (rP : Nat) : ∀ {rs : List RecRule}
    {gs : List Expr}, (∀ r ∈ rs, N r.ctor ∧ Sc N r.rhs) → ScAll N gs →
    Sim TT (streamRulesCheck (pureOps .verified) (mkFEnv env₂) rec lps rP rs gs)
      (streamRulesCheck (pureOps .verified) (mkFEnv env₁) rec lps rP rs gs)
  | [], [], _, _ => by simp only [streamRulesCheck]; exact Sim.unit
  | [], _ :: _, _, _ => by simp only [streamRulesCheck]; exact SimR.err
  | _ :: _, [], _, _ => by simp only [streamRulesCheck]; exact SimR.err
  | r :: rs, g :: gs, h, hg => by
    have ⟨hg1, hg2⟩ := scAll_cons.mp hg
    simp only [streamRulesCheck]
    refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun _ _ => ?_
    have rest := streamRulesCheck_sim rec lps rP (fun a ha => h a (List.mem_cons_of_mem _ ha)) hg2
    refine SimR.ite (fun _ => rest) fun _ => ?_
    exact SimR.bind (ruleAgree_sim hx _ _ _ (h r List.mem_cons_self).2 hg1) fun _ _ => rest

theorem streamRecsCheck_sim : ∀ {rcs : List RecShape} {gs : List (ConstantVal × TargetMajor × List Expr)},
    (∀ rc ∈ rcs, ScRec N rc) → (∀ t ∈ gs, ScOut N t) →
    Sim TT (streamRecsCheck (pureOps .verified) (mkFEnv env₂) rcs gs)
      (streamRecsCheck (pureOps .verified) (mkFEnv env₁) rcs gs)
  | [], [], _, _ => by simp only [streamRecsCheck]; exact Sim.unit
  | [], _ :: _, _, _ => by simp only [streamRecsCheck]; exact SimR.err
  | _ :: _, [], _, _ => by simp only [streamRecsCheck]; exact SimR.err
  | rc :: rcs, g :: gs, h, hg => by
    have h1 := h rc List.mem_cons_self
    have g1 := hg g List.mem_cons_self
    simp only [streamRecsCheck]
    refine SimR.bind (P := TT) ?_ fun _ _ => streamRecsCheck_sim
      (fun a ha => h a (List.mem_cons_of_mem _ ha)) fun a ha => hg a (List.mem_cons_of_mem _ ha)
    unfold streamRecCheck streamRecCompare
    refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun _ _ => ?_
    have rest := streamRulesCheck_sim hx g.1.name g.1.levelParams rc.rP h1.2 g1.2
    sim
    · exact rest
    exact SimR.bind (recTyCheck_sim hx _ _ _ h1.1.2 g1.1.2) fun _ _ => rest

theorem checkBlockTables_sim : ∀ {Q : List ProjTable},
    (∀ t ∈ Q, N t.structName ∧ ScTable N t) →
    Sim TT (checkBlockTables (m := CheckM) env₂ Q) (checkBlockTables env₁ Q)
  | [], _ => Sim.unit
  | t :: _, h => SimR.bind
      (checkStructProjTable_sim hx (h t List.mem_cons_self).1 (h t List.mem_cons_self).2.2)
      fun _ _ => checkBlockTables_sim fun a ha => h a (List.mem_cons_of_mem _ ha)

omit hx in
theorem forIn_congr' {α β : Type} {f g : α → β → Except CheckError (ForInStep β)} :
    ∀ {l : List α} {b : β}, (∀ a ∈ l, ∀ b, f a b = g a b) → forIn l b f = forIn l b g
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.forIn_cons, List.forIn_cons, h a List.mem_cons_self]
    refine congrArg _ (funext fun s => ?_)
    cases s with
    | done => rfl
    | yield b => exact forIn_congr' fun a ha => h a (List.mem_cons_of_mem _ ha)

omit hx in
theorem blockFlagsCheck_congr (p : BlockShape) (r : Bool) {Ms : List TargetMajor} {f g : Name → Bool}
    (h : ∀ M ∈ Ms, f M.ind = g M.ind) : blockFlagsCheck p r Ms f = blockFlagsCheck p r Ms g := by
  unfold blockFlagsCheck
  split
  · rfl
  · repeat' first
      | rfl
      | refine ite_congr rfl (fun _ => ?_) fun _ => ?_
      | refine congrArg (_ >>= ·) (funext fun _ => ?_)
    all_goals
      refine congrArg (· >>= _) (forIn_congr' fun M hM b => ?_)
      rw [h M hM]

omit hx in
theorem checkBlockTail_sim {q : BlockPass Env} {E : Env} (hq : ScPass N E q)
    {E₂ : Env} (hE : Agree N E E₂) (block : List ConstantInfo) {Q : List ProjTable}
    (hQ : ∀ t ∈ Q, N t.structName ∧ ScTable N t) :
    Sim TT (checkBlockTail (pureOps .verified) block { q with env₁ := E₂ } Q)
      (checkBlockTail (pureOps .verified) block q Q) := by
  obtain rfl := hq.env
  have hp := hq.block
  have hE' : Agree N (consBlockCtors q.p.nP q.p.ctorGroups q.env₁)
      (consBlockCtors q.p.nP q.p.ctorGroups E₂) := Agree.consBlockCtors _ hE fun g hg => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hp.members ms hms).1.1, (hp.members ms hms).2.2⟩
  obtain ⟨f, hrd⟩ := hq.read
  unfold checkBlockTail
  dsimp only
  rw [blockFlagsCheck_congr q.p (blockIsRec q.p) (g := fun n => (q.env₁.findTable? n).isSome)
    fun M hM => by rw [hE.table (hq.cls M hM).ind]]
  refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun _ _ => ?_
  refine SimR.bind (checkBlockBound_sim hE hp.members) fun _ _ => ?_
  refine SimR.bind (checkBlockIdxSorts_sim hE q.p hp.members) fun _ _ => ?_
  refine SimR.bind (genRecCheck_sim hE' hp.members hp.recs _ hq.params hq.tbl hrd hq.len hq.cls
    block) fun out hout => ?_
  refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun _ _ => ?_
  refine SimR.bind (streamRecsCheck_sim (Agree.consBlockRecsBare q.p 0 hE' fun a ha => ?_) hp.recs
    fun t ht => ?_) fun _ _ => checkBlockTables_sim hE' hQ
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact (hout t ht).1.2
  · unfold BlockShape.ruleOut at ht
    split at ht
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact ⟨(hout t' ht').1, scAll_nil⟩
    · exact hout t ht

theorem checkBlock_sim (block : List ConstantInfo) {p : BlockShape} (hp : ScBlock N p) :
    SimR (SamePush N env₂ env₁) (checkBlock (pureOps .verified) env₂ block p)
      (checkBlock (pureOps .verified) env₁ block p) := by
  unfold checkBlock
  sim
  refine SimR.bind (reduceMembers_sim hx p.nP hp.members) fun ms hms => ?_
  refine SimR.bindR (checkBlockPass_sim hx (p := { p with members := ms }) ⟨hms, hp.recs⟩ _)
    fun c d hcd => ?_
  obtain ⟨hc, hE, hq⟩ := hcd
  refine SimR.bind Sim.unwrap fun Q hQ => ?_
  have hQ := sc_blockTables p (fun ms h => hp.members ms (mem_projMembersFrom h)) hQ
  rw [hc]
  refine SimR.bind (checkBlockTail_sim hq hE block hQ) fun _ _ => ?_
  exact SimR.pure ⟨_, Q, rfl, rfl, sc_blockConstants hp, fun t ht => (hQ t ht).2⟩

/-! ## The recursors' equations, read off their types -/

theorem annWitness_ext {D : Expr} (hD : Sc N D) :
    annWitness env₂.find? D = annWitness env₁.find? D := by
  unfold annWitness
  split
  · rename_i n
    rw [hx.find (res_const.mp hD)]
    cases hf : env₁.find? n with
    | none => rfl
    | some ci =>
      cases ci with
      | indInfo cv caps =>
        cases hc : caps.ctors.contains (n.str "missing") with
        | false =>
          cases env₂.find? (n.str "missing") <;> cases env₁.find? (n.str "missing") <;>
            simp only [hc, Bool.false_and]
        | true =>
          rw [hx.find ((hx.group (res_const.mp hD) hf).1 _ (List.contains_iff_mem.mp hc))]
      | _ => rfl
  · rfl

theorem annIdent_ext {n : Name} (hn : N n) (k : Nat) :
    annIdent env₂.find? n k = annIdent env₁.find? n k := by
  unfold annIdent
  rw [hx.find hn]
  split
  · rename_i cv v hint hf
    have hv := hx.value hn hf
    unfold annIdentVal
    split
    · rfl
    · rw [annWitness_ext hx hv.2.1]
    · rfl
  · rfl

theorem annEq_ext (s c : Expr) (h : Sc N c) : annEq env₂.find? s c = annEq env₁.find? s c := by
  fun_induction annEq env₁.find? s c with
  | case1 n u a b ih => simp only [annEq, ih h.1.2, annIdent_ext hx (res_const.mp h.1.1)]
  | case2 n u a ih => simp only [annEq, ih h.2, annIdent_ext hx (res_const.mp h.1)]
  | case3 c h1 h2 => rw [annEq] <;> assumption

omit hx in
theorem listRel_congr {α β : Type} {r r' : α → β → Bool} : ∀ {as : List α} {bs : List β},
    (∀ b ∈ bs, ∀ a, r a b = r' a b) → listRel r as bs = listRel r' as bs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: _, b :: _, h => by
    simp only [listRel, h b List.mem_cons_self,
      listRel_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem ruleReadsB_ext (cv : ConstantVal) (mI rP i : Nat) {rl : RecRule} (hc : N rl.ctor)
    (hp : ∀ ls pins, rl.fire = .nested ls pins → ScAll N pins) :
    ruleReadsB env₂.find? cv mI rP i rl = ruleReadsB env₁.find? cv mI rP i rl := by
  unfold ruleReadsB
  rw [hx.find hc]
  split
  · rename_i p' cvj cnP _ _ _ hf
    have hty := hx.type hc hf
    split
    · rename_i p hpt
      have hfd : ScAll N p.fieldDoms := by
        simp only [iotaPartsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hpt
        obtain ⟨⟨_, body⟩, h1, ⟨fd, concl⟩, h2, _, -, rfl⟩ := hpt
        refine (sc_stripPis (sc_instantiateLift (fun e he => ?_) 0
          (sc_stripPis (res_inst _ _ hty) h1).2) h2).1
        have he := List.mem_reverse.mp he
        unfold RecRule.iotaParams at he
        split at he
        · exact hp _ _ (by assumption) e he
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp he
          trivial
      have hpa : paramsAnnEq env₂.find? cvj cnP cv rl = paramsAnnEq env₁.find? cvj cnP cv rl := by
        unfold paramsAnnEq
        split
        · rename_i h2
          exact listRel_congr fun b hb a => annEq_ext hx a b ((sc_stripPis (res_inst _ _ hty) h2).1 b hb)
        · rfl
      unfold iotaPartsRel
      rw [hpa, listRel_congr fun b hb a => annEq_ext hx a b (hfd b hb)]
    · rfl
  · rfl

omit hx in
theorem forM_congr' {α : Type} {f g : α → Except CheckError PUnit} : ∀ {l : List α},
    (∀ a ∈ l, f a = g a) → l.forM f = l.forM g
  | [], _ => rfl
  | a :: l, h => by
    show (f a >>= fun _ => l.forM f) = (g a >>= fun _ => l.forM g)
    rw [h a List.mem_cons_self, forM_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem blockReadsOk_ext {p : BlockShape} (hp : ScBlock N p) :
    blockReadsOk env₂.find? p = blockReadsOk env₁.find? p := by
  refine forM_congr' fun c hc => ?_
  have h := sc_blockRecs p hp.recs c hc
  cases c with
  | recInfo cv mI rP isK rules =>
    refine forM_congr' fun q hq => ?_
    have hr := h.2 q.1 (List.fst_mem_of_mem_zipIdx hq)
    dsimp only
    rw [ruleReadsB_ext hx cv mI rP q.2 hr.1 hr.2.2]
  | _ => rfl

end

end ConLeche.Verify
