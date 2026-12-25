module

import ConLeche.Verify.Driver.Reach
public import ConLeche.Model.Solution.Run
public import ConLeche.Verify.Locality.Selection
public import ConLeche.Verify.Driver.Copies
import ConLeche.Model.Solution.Rename
import ConLeche.Model.Solution.Shared
import ConLeche.Verify.Driver.RouteWorker
import ConLeche.Verify.Cached.DeclNames

public section

/-!
# A justified statement, read at the good records only

A run of all records and the run of its good ones agree on what the good ones' checks read (`Side`).
Where both the challenge and the solution are split so, a statement the solution justifies is justified
by the solution's good records at the challenge's good records (`restrict_justified`), if what its type
mentions is good in the challenge and the solution's constant of its name is good.  The shared cone is
cut down to the names that are good on both sides, and that set is closed: what a constant reads is
good with it, and a block of the challenge is good in the solution as a whole, since its constants are
stored alike there and name each other (`BlockNames`).
-/

namespace ConLeche.Model.Solution

open ConLeche ConLeche.Cached ConLeche.Verify

/-- **A run of the records `ds`, and its good ones `G`**, which hold every record of a name the checker
reads for its own constants. -/
structure Side (pins : List NatOpPinSet) (ds G : List Declaration) (E EG : Env) : Prop where
  steps : Steps ds Env.empty E
  agree : Agree (GoodName pins G) EG E
  sub : ∀ d ∈ G, d ∈ ds
  cert : ∀ d ∈ ds, ∀ n ∈ d.names, n ∈ certNames pins → d ∈ G

variable {pins : List NatOpPinSet} {ds G : List Declaration} {E EG : Env}

/-- A record is good as a whole. -/
theorem Side.closed (h : Side pins ds G E EG) {d : Declaration} (hd : d ∈ ds) {n m : Name}
    (hn : n ∈ d.names) (hm : m ∈ d.names) (hg : GoodName pins G n) : GoodName pins G m := by
  rcases hg with ⟨d', hd', hn'⟩ | hc
  · obtain rfl := h.steps.declared_once d hd d' (h.sub d' hd') n hn hn'
    exact .inl ⟨d, hd', hm⟩
  · exact .inl ⟨d, h.cert d hd n hn hc, hm⟩

theorem sc_needs {N : Name → Prop} : ∀ {e : Expr}, Sc N e → ∀ n ∈ e.needs, N n := by
  intro e
  induction e with
  | bvar | sort => exact fun _ _ h => nomatch h
  | lit l => cases l <;> (intro h n hn; simp only [Sc, Expr.constsAll] at h
                          simp only [Expr.needs, litNeeds, List.mem_cons, List.not_mem_nil,
                            or_false] at hn; grind)
  | const => exact fun h n hn => List.mem_singleton.mp hn ▸ h
  | fvar _ _ ih => exact fun h => ih h
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    exact fun h n hn => (List.mem_append.mp hn).elim (i1 h.1 n) (i2 h.2 n)
  | letE _ _ _ i1 i2 i3 =>
    exact fun h n hn => (List.mem_append.mp hn).elim
      (fun hn => (List.mem_append.mp hn).elim (i1 h.1 n) (i2 h.2.1 n)) (i3 h.2.2 n)
  | proj _ _ _ ih => exact fun h n hn => (List.mem_cons.mp hn).elim (· ▸ h.1) (ih h.2 n)

/-- The names a constant's fast path reads are among those the checker reads for its own. -/
theorem footprint_cert {n m : Name} (h : m ∈ pinFootprint n) : m ∈ certNames pins := by
  have hop : n ∈ certifiedNames := by
    apply Classical.byContradiction
    intro hc
    simp only [certifiedNames, List.mem_append, not_or] at hc
    simp only [List.mem_cons, not_or] at hc
    simp [pinFootprint, hc] at h
  have hne : ∀ k ∈ [propextName, choiceName, quotSoundName, trustCompilerName],
      pinFootprint k = [] := by decide +kernel
  refine List.mem_flatMap.mpr ⟨n, certified_builtin hop,
    List.mem_append_left _ (List.mem_cons_of_mem _ ?_)⟩
  unfold certFootprint
  repeat' split
  all_goals first
    | exact h
    | (rename_i hk; subst hk; rw [hne _ (by simp)] at h; exact nomatch h)

/-- **What a good constant's laws read is good.** -/
theorem needs_good {ci : ConstantInfo} (h : ScEntry (GoodName pins G) ci) {m : Name}
    (hm : m ∈ ci.needs) : GoodName pins G m := by
  unfold ConstantInfo.needs at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact sc_needs h.1 m hm
    · cases ci with
      | defnInfo cv v hh => exact sc_needs h.2 m hm
      | indInfo cv caps => exact h.2.2 m hm
      | recInfo cv mI rP isK rules =>
        obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨h1, h2, h3⟩ := h.2 r hr
        unfold RecRule.needs at hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact h1
          · exact sc_needs h2 m hm
        · split at hm
          · next lvls ps hf =>
            obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
            exact sc_needs (h3 lvls ps hf p hp) m hm
          · exact nomatch hm
      | _ => exact nomatch hm
  · exact .inr (footprint_cert hm)

/-- **What the justification follows from a constant**, by its reasons. -/
theorem entryNeeds_cases {J : Solution} {findT : Name → Option ProjTable}
    {ci : ConstantInfo} {m : Name} (h : m ∈ J.entryNeeds findT ci) :
    m ∈ ci.needs ∨
    (∃ cv caps, ci = .indInfo cv caps ∧ (m ∈ caps.ctors ∨ ∃ t ∈ caps.all, m = t.str "rec")) ∨
    m ∈ J.mates ci.toConstantVal.name ∨
    ∃ t, findT ci.toConstantVal.name = some t ∧ m ∈ t.needs := by
  unfold Solution.entryNeeds at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl h
      · cases ci with
        | indInfo cv caps =>
          refine .inr (.inl ⟨cv, caps, rfl, (List.mem_append.mp h).imp_right fun h => ?_⟩)
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
          exact ⟨t, ht, rfl⟩
        | _ => exact nomatch h
    · exact .inr (.inr (.inl h))
  · split at h
    · next t ht => exact .inr (.inr (.inr ⟨t, ht, h⟩))
    · exact nomatch h

theorem scEntry_atLps {N : Name → Prop} {ci : ConstantInfo} (hk : ci.isStmtKind = true)
    (h : ScEntry N ci) (ps : List Name) : ScEntry N (ci.atLps ps) := by
  cases ci with
  | defnInfo cv v hh =>
    exact ⟨res_inst _ _ h.1,
      res_inst _ _ h.2⟩
  | thmInfo cv | axiomInfo cv =>
    exact ⟨res_inst _ _ h.1, trivial⟩
  | _ => exact nomatch hk

/-- **What the solution's constant mentions, the input's copy does.** -/
theorem scEntry_refines {N : Name → Prop} {ci ci' : ConstantInfo} (h : refines ci ci' = true)
    (hs : ScEntry N ci') : ScEntry N ci := by
  have copy : ∀ {c : ConstantInfo}, copyOf c ci = true → ScEntry N c → ScEntry N ci := by
    intro c hc hs
    rcases copyOf_spec hc with rfl | ⟨-, hk, -, -, he⟩
    · exact hs
    · rw [← he]; exact scEntry_atLps hk hs _
  unfold refines at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact copy h hs
  · cases ci with
    | axiomInfo cv =>
      simp only [Bool.and_eq_true] at h
      exact copy h.2 ⟨hs.1, trivial⟩
    | _ => exact nomatch h

/-- A constant of a block is copied as it is. -/
theorem refines_block {ci ci' : ConstantInfo} (h : refines ci ci' = true)
    (hk : ci.isStmtKind = false) : ci' = ci := by
  unfold refines at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases copyOf_spec h with rfl | ⟨-, hk', -, -, he⟩
    · rfl
    · rw [← he, atLps_isStmtKind, hk'] at hk; exact nomatch hk
  · cases ci with
    | axiomInfo cv => exact nomatch hk
    | _ => exact nomatch h

/-- What the statements agree on up to level names, they mention alike. -/
theorem sc_sameStatement {N : Name → Prop} {cv cv' : ConstantVal} (h : sameStatement cv cv' = true)
    (hs : Sc N cv'.type) : Sc N cv.type := by
  rcases sameStatement_spec h with rfl | ⟨-, -, he⟩
  · exact hs
  · rw [← he]; exact res_inst _ _ hs

/-- **A recursor is good with its type**, whatever the record. -/
theorem Side.recursor (h : Side pins ds G E EG) {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} {t : Name} {s : String}
    (hf : E.find? cv.name = some (.recInfo cv mI rP isK rules)) (hn : cv.name = t.str s) :
    GoodName pins G cv.name ↔ GoodName pins G t := by
  rcases h.steps.entry hf with ⟨d, hd, hc, hnd⟩ | h0
  · obtain ⟨E₁, E₂, hs⟩ := h.steps.step_of d hd
    cases d with
    | indDecl block nP =>
      obtain ⟨cv', caps, s', hi, hn'⟩ := (hs.block block nP rfl).recur _ _ _ _ _ hc
      have ht : cv'.name = t := by
        rw [hn] at hn'; injection hn' with h1 _; exact h1.symm
      have htd : t ∈ (Declaration.indDecl block nP).names :=
        (hs.names t).mp (List.mem_map.mpr ⟨_, hi, ht⟩)
      exact ⟨h.closed hd hnd htd, h.closed hd htd hnd⟩
    | quotDecl k cvq =>
      have he : ConstantInfo.recInfo cv mI rP isK rules = quotAt k cvq := List.mem_singleton.mp hc
      have hnm : cv.name = (quotPin k).name := by
        rw [← quotAt_name k cvq, ← he]; rfl
      have hq : quotName ∈ certNames pins ∧ cv.name ∈ certNames pins := by
        have hF := CertIn.fixed (N := (· ∈ certNames pins)) (pins := pins) fun _ h => h
        refine ⟨hF _ (by decide +kernel), hF _ ?_⟩
        rw [hnm]; cases k <;> decide +kernel
      have ht : t = quotName := by
        rw [hn] at hnm
        cases k with
        | type =>
          exact absurd (congrArg (fun c : ConstantInfo => match c with
            | .recInfo .. => true | _ => false) he) (by
              unfold quotAt; cases quotLifted .type cvq <;> simp [quotPinOf, quotPin, quotAOf, ConstantInfo.atLps, BasisKind.decls, quotBasis, QuotKind.slot, quotA])
        | _ => injection hnm
      exact ⟨fun _ => .inr (ht ▸ hq.1), fun _ => .inr hq.2⟩
    | axiomDecl c =>
      exfalso
      simp only [declConstants, ↓reduceIte, ite_self] at hc
      split at hc
      · have he := List.mem_singleton.mp hc
        unfold quotAt at he
        revert he
        cases quotLifted .sound c <;> exact fun he => nomatch he
      · exact nomatch List.mem_singleton.mp hc
    | _ => exact nomatch List.mem_singleton.mp hc
  · exact nomatch h0

/-- **A block the solution stores alike is good in it as a whole.** -/
theorem Side.block (h : Side pins ds G E EG) {L : List ConstantInfo} (hL : BlockNames L)
    (hst : ∀ c ∈ L, E.find? c.name = some c) {c₀ : ConstantInfo} (h₀ : c₀ ∈ L)
    (hg : GoodName pins G c₀.name) : ∀ c ∈ L, GoodName pins G c.name := by
  have hsc : ∀ c ∈ L, GoodName pins G c.name → ScEntry (GoodName pins G) c := fun c hc hg =>
    h.agree.stored hg ((h.agree.find hg).symm.trans (hst c hc))
  -- one type of the block is good
  obtain ⟨cvT, caps, hT, hTg⟩ : ∃ cv caps, .indInfo cv caps ∈ L ∧ GoodName pins G cv.name := by
    rcases hL.kinds c₀ h₀ with ⟨cv, caps, rfl⟩ | ⟨cv, nP, nF, T, rfl⟩ | ⟨cv, mI, rP, isK, rules, rfl⟩
    · exact ⟨cv, caps, h₀, hg⟩
    · obtain ⟨cv', caps, hi, hn, -⟩ := hL.ctor _ _ _ _ h₀
      exact ⟨cv', caps, hi, hn ▸ (hsc _ h₀ hg).2⟩
    · obtain ⟨cv', caps, s, hi, hn⟩ := hL.recur _ _ _ _ _ h₀
      exact ⟨cv', caps, hi, (h.recursor (hst _ h₀) hn).mp hg⟩
  -- so all are
  have hty : ∀ cv caps, .indInfo cv caps ∈ L → GoodName pins G cv.name := fun cv caps' hi =>
    (hsc _ hT hTg).2.2 _ (hL.types _ _ _ _ hT hi)
  intro c hc
  rcases hL.kinds c hc with ⟨cv, caps, rfl⟩ | ⟨cv, nP, nF, T, rfl⟩ | ⟨cv, mI, rP, isK, rules, rfl⟩
  · exact hty cv caps hc
  · obtain ⟨cv', caps, hi, -, hm⟩ := hL.ctor _ _ _ _ hc
    exact (hsc _ hi (hty _ _ hi)).2.1 _ hm
  · obtain ⟨cv', caps, s, hi, hn⟩ := hL.recur _ _ _ _ _ hc
    exact (h.recursor (hst _ hc) hn).mpr (hty _ _ hi)

/-- **A justified statement, at the good records of both sides** (see the module docstring).  `rs` are
all records of the challenge, `ds` those before the statement. -/
theorem restrict_justified {J : Solution} {dsS GS rs : List Declaration} {ES ESG : Env}
    (hS : Side pins dsS GS ES ESG) (hC : Side pins ds G E EG) (hJ : J.env = ES)
    (once : ∀ d ∈ rs, ∀ d' ∈ rs, ∀ n, n ∈ d.names → n ∈ d'.names → d = d')
    (hsub : ∀ d ∈ ds, d ∈ rs)
    (hmat : ∀ n m, m ∈ J.mates n ↔
      ∃ block nP, Declaration.indDecl block nP ∈ rs ∧ n ∈ block.map (·.name) ∧
        m ∈ block.map (·.name))
    {cv : ConstantVal} (h : J.Justified E cv) (hcv : GoodName pins GS cv.name)
    (hty : ∀ n ∈ cv.type.readNames, GoodName pins G n) :
    (⟨ESG, J.input⟩ : Solution).Justified EG cv := by
  obtain ⟨cS, hcS, hsame, T, hT, hTty⟩ := h
  rw [hJ] at hcS
  have hcS' : ESG.find? cv.name = some cS := (hS.agree.find hcv).symm.trans hcS
  refine ⟨cS, hcS', hsame,
    fun n => T n ∧ GoodName pins G n ∧ GoodName pins GS n, fun n ⟨hTn, hCn, hSn⟩ => ?_,
    fun n hn => ?_⟩
  · -- the entries
    obtain ⟨ci, ci', h1, h2, h3, h4⟩ := Solution.shares_iff.mp (hT n hTn).1
    have hcl := hT.follow hTn h1
    rw [hJ] at h2 h4
    have hnm : ci.toConstantVal.name = n := Env.find?_name h1
    have h1' : EG.find? n = some ci := (hC.agree.find hCn).symm.trans h1
    have h2' : ESG.find? n = some ci' := (hS.agree.find hSn).symm.trans h2
    refine ⟨Solution.shares_iff.mpr ⟨ci, ci', h1', h2', h3, ?_⟩, fun m hm => ?_⟩
    · rw [← hC.agree.table hCn, ← hS.agree.table hSn]; exact h4
    unfold Solution.follows at hm
    rw [h1'] at hm
    change m ∈ J.entryNeeds EG.findTable? ci at hm
    rw [entryNeeds_congr (g := E.findTable?) (by rw [hnm]; exact (hC.agree.table hCn).symm)] at hm
    have hscC := hC.agree.stored hCn h1'
    have hscS := scEntry_refines h3 (hS.agree.stored hSn h2')
    refine ⟨hcl m hm, ?_⟩
    -- a block of the challenge that declares `n`
    have mate : ∀ block nP, Declaration.indDecl block nP ∈ ds → n ∈ block.map (·.name) →
        m ∈ block.map (·.name) → GoodName pins G m ∧ GoodName pins GS m := by
      intro block nP hd hnb hmb
      obtain ⟨E₁, E₂, hs⟩ := hC.steps.step_of _ hd
      refine ⟨hC.closed hd hnb hmb hCn, ?_⟩
      have hL := hs.block block nP rfl
      have hstS : ∀ c ∈ declConstants (.indDecl block nP) true, ES.find? c.name = some c := by
        intro c hc
        have hTc : T c.name := hcl _ (entryNeeds_mates _ _ (by
          rw [hnm]
          exact (hmat _ _).mpr ⟨block, nP, hsub _ hd, hnb,
            (hs.names _).mp (List.mem_map_of_mem hc)⟩))
        obtain ⟨k, k', g1, g2, g3, -⟩ := Solution.shares_iff.mp (hT _ hTc).1
        rw [hC.steps.stored hd hc] at g1
        obtain rfl := Option.some.inj g1
        rw [hJ] at g2
        rw [g2, refines_block g3 (by
          rcases hL.kinds c hc with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl)]
      obtain ⟨c₀, hc₀, hn₀⟩ := List.mem_map.mp ((hs.names n).mpr hnb)
      obtain ⟨c, hc, hn⟩ := List.mem_map.mp ((hs.names m).mpr hmb)
      exact hn ▸ hS.block hL hstS hc₀ (hn₀ ▸ hSn) c hc
    rcases entryNeeds_cases hm with hm | ⟨cvI, caps, rfl, hi⟩ | hm | ⟨t, ht, hm⟩
    · exact ⟨needs_good hscC hm, needs_good hscS hm⟩
    · rcases hi with hi | ⟨t, ht, rfl⟩
      · exact ⟨hscC.2.1 m hi, hscS.2.1 m hi⟩
      · rcases hC.steps.entry h1 with ⟨d, hd, hc, hnd⟩ | h0
        · obtain ⟨E₁, E₂, hs⟩ := hC.steps.step_of d hd
          have hq : ∀ k cvq, ConstantInfo.indInfo cvI caps = quotAt k cvq → False := by
            intro k cvq he
            unfold quotAt at he
            revert he
            cases k <;> cases quotLifted _ cvq <;> intro he <;> first
              | (cases he; done)
              | (have := (ConstantInfo.indInfo.inj he).2; subst this; exact nomatch ht)
          cases d with
          | indDecl block nP =>
            obtain ⟨-, c, hc', hn⟩ := ((hs.block block nP rfl).type _ _ hc).2 t ht
            exact mate block nP hd hnd ((hs.names _).mp (List.mem_map.mpr ⟨c, hc', hn⟩))
          | quotDecl k cvq => exact (hq k cvq (List.mem_singleton.mp hc)).elim
          | axiomDecl c =>
            exfalso
            simp only [declConstants, ↓reduceIte, ite_self] at hc
            split at hc
            · exact hq _ _ (List.mem_singleton.mp hc)
            · exact nomatch List.mem_singleton.mp hc
          | _ => exact nomatch List.mem_singleton.mp hc
        · exact nomatch h0
    · rw [hnm] at hm
      obtain ⟨block, nP, hd, hnb, hmb⟩ := (hmat _ _).mp hm
      rcases hC.steps.entry h1 with ⟨d, hd', -, hnd⟩ | h0
      · obtain rfl := once _ (hsub d hd') _ hd n hnd hnb
        exact mate block nP hd' hnb hmb
      · exact nomatch h0
    · rw [hnm] at ht
      have htS : ES.findTable? n = some t := by rw [← h4]; exact ht
      have eC := hC.agree.entry hCn ((hC.agree.table hCn).symm.trans ht)
      have eS := hS.agree.entry hSn ((hS.agree.table hSn).symm.trans htS)
      simp only [ProjTable.needs, List.mem_cons, List.mem_flatMap] at hm
      rcases hm with rfl | rfl | ⟨b, hb, hm⟩
      · rw [(Env.findTable?_mem ht).2.1]; exact ⟨hCn, hSn⟩
      · exact ⟨eC.1, eS.1⟩
      · exact ⟨sc_needs (eC.2 b hb) m hm, sc_needs (eS.2 b hb) m hm⟩
  · exact ⟨hTty n hn, hty n (Driver.needs_eq_readNames cv.type ▸ hn),
      sc_needs (sc_sameStatement hsame (hS.agree.stored hcv hcS').1) n hn⟩

end ConLeche.Model.Solution
