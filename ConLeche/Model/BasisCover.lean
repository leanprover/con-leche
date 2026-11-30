module

public import ConLeche.Model.Fold
import ConLeche.Model.BasisQuotRows
import ConLeche.Verify.InstLevels

public section

/-!
# Coverage across the pinned blocks and the quotient records (task NOTERM, L6 assembly)

The inductive tier's contract (`IndTier`, `Model/Fold.lean`) asks for coverage (`LfpCover`)
across the two steps that store an inductive but are not the uniform install: a pinned block
(`basisCover`, at the datum `BasisDatum` L4's `basisS_at_*K` record) and a quotient record
(`quotCover`).  Both read only the environment and the recorded list: the old `CoverTo` chains
of `Model/Basis{Blocks,Empty,False,Eq,Quot}.lean` and `Model/BasisAtBlock.lean` went through
the renaming from the pins' names to the record's; on values coverage is model-free, so it is
read at the record's names directly.

* A pinned block's install conses its constants one by one under fresh names
  (`BasisInstallRun`, `runFind`); the prefix's recorded blocks keep their members and
  constructor lists (no new constructor concludes in a prefix name), and the new block's one
  member is its former (`LfpCover.basisRun`).  What remains per kind is computing the pins:
  their formers' `all` and constructor lists, and their constructors' conclusions
  (`ctorEntry_atLps`, `stripPis_atLps`).
* A quotient record is a fresh cons: `Quot` is exempt from coverage, `Quot.mk` concludes in
  the stored `Quot` (whose `all` is empty), the rest store no inductive and no constructor
  (`LfpCover.cons`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.Verify
open ConLeche.Semantics (BasisInstallRun DeclQuotRun)
open ConLeche (Env Name Level ConstantInfo ConstantVal Expr)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A pinned block's install: the lookups -/

/-- **What a pinned block's install does to the lookups**: the prefix's are kept, a new hit is
one of the block's constants, each of which is found under its name and was fresh. -/
structure RunFind (E env₂ : Env) (L : List ConstantInfo) : Prop where
  fwd : ∀ n ci, E.find? n = some ci → env₂.find? n = some ci
  back : ∀ n ci, env₂.find? n = some ci → ci ∈ L ∨ E.find? n = some ci
  self : ∀ c ∈ L, env₂.find? c.name = some c
  fresh : ∀ c ∈ L, E.find? c.name = none

theorem runFind : ∀ {E : Env} {L : List ConstantInfo} {env₂ : Env},
    BasisInstallRun E L env₂ → RunFind E env₂ L
  | E, [], env₂, h => by
    obtain rfl : env₂ = E := h
    exact ⟨fun _ _ h => h, fun _ _ h => .inr h, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | E, ci :: rest, env₂, ⟨hf, h⟩ => by
    have hf' : E.find? ci.name = none := Option.isNone_iff_eq_none.mp hf
    have ih := runFind h
    refine ⟨fun n x hx => ih.fwd n x (ConLeche.Env.find?_cons_of_fresh hf' hx),
      fun n x hx => ?_, fun c hc => ?_, fun c hc => ?_⟩
    · rcases ih.back n x hx with h1 | h1
      · exact .inl (List.mem_cons_of_mem _ h1)
      · rw [ConLeche.Env.find?_cons] at h1
        split at h1
        · rw [← Option.some.inj h1]; exact .inl List.mem_cons_self
        · exact .inr h1
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ih.fwd _ _ (ConLeche.Env.find?_cons_self _ _)
      · exact ih.self c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hf'
      · have := ih.fresh c hc
        rw [ConLeche.Env.find?_cons] at this
        split at this
        · exact nomatch this
        · exact this

/-! ## Coverage across a pinned block's install -/

/-- **Coverage across a pinned block's install**, given the new block's own record: the new
inductives are its members, the new constructors conclude in new names, and its names, `all`
lists, ownership and width are as `LfpCover` asks. -/
theorem LfpCover.basisRun {E env₂ : Env} {L : List ConstantInfo} {m : EnvModel V E}
    {m' : EnvModel V env₂} {D : LfpDatum V} (h : LfpCover m []) (hrun : BasisInstallRun E L env₂)
    (hL : m'.lfpBlocks = D :: m.lfpBlocks)
    (hind : ∀ c ∈ L, ∀ cv caps, c = .indInfo cv caps → ∃ mm, mm < D.k ∧ D.member mm = c.name)
    (hhead : ∀ c ∈ L, ∀ C, (ctorEntry C c).isSome = true → ∃ c' ∈ L, c'.name = C)
    (hnd : D.names.Nodup) (hlen : D.names.length = D.k)
    (hall : ∀ mm, mm < D.k → ∀ cv caps,
      env₂.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names)
    (hown : LfpOwn env₂ D) (hwid : D.N = D.k) : LfpCover m' [] := by
  have R := runFind hrun
  -- a prefix name keeps its constructor list: no new constructor concludes in it
  have hnc : ∀ C, (E.find? C).isSome = true →
      ConLeche.nestContainer (envCtx env₂) C = ConLeche.nestContainer (envCtx E) C := by
    intro C hC
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hC
    refine nestContainer_congr (by rw [R.fwd _ _ hci, hci]) fun n => ?_
    simp only [ctorLook]
    cases h2 : env₂.find? n with
    | none =>
      cases h1 : E.find? n with
      | none => rfl
      | some y => rw [R.fwd _ _ h1] at h2; exact nomatch h2
    | some x =>
      rcases R.back n x h2 with hx | hx
      · have hE : E.find? n = none := by
          have := R.fresh x hx; rwa [ConLeche.Env.find?_name h2] at this
        rw [hE]
        cases he : ctorEntry C x with
        | none => show ctorEntry C x = none; exact he
        | some _ =>
          obtain ⟨c', hc', rfl⟩ := hhead x hx C (by rw [he]; rfl)
          rw [R.fresh c' hc'] at hC; exact nomatch hC
      · rw [hx]
  refine ⟨fun n cv caps hf _ hq => ?_, fun D' hD' => ?_, fun D' hD' => ?_,
    fun D' hD' => ?_, fun _ _ _ _ hin => (nomatch hin), fun D' hD' => ?_, fun D' hD' => ?_⟩
  · rw [hL]
    rcases R.back n _ hf with hx | hx
    · obtain ⟨mm, hmm, hmn⟩ := hind _ hx cv caps rfl
      exact ⟨D, List.mem_cons_self, mm, hmm, by rw [hmn]; exact ConLeche.Env.find?_name hf⟩
    · obtain ⟨D', hD', rest⟩ := h.cover n cv caps hx (by simp) hq
      exact ⟨D', List.mem_cons_of_mem _ hD', rest⟩
  · rw [hL] at hD'
    rcases List.mem_cons.mp hD' with rfl | hD'
    · exact hnd
    · exact h.nodup D' hD'
  · rw [hL] at hD'
    rcases List.mem_cons.mp hD' with rfl | hD'
    · exact hlen
    · exact h.len D' hD'
  · rw [hL] at hD'
    rcases List.mem_cons.mp hD' with rfl | hD'
    · exact hall
    · intro mm hmm cv caps hf
      obtain ⟨cv0, caps0, hf0⟩ := LfpCover.member_find hD' hmm
      rw [R.fwd _ _ hf0] at hf
      injection hf with hf
      injection hf with _ hcaps
      subst hcaps
      exact h.all D' hD' mm hmm _ _ hf0
  · rw [hL] at hD'
    rcases List.mem_cons.mp hD' with rfl | hD'
    · exact hown
    · refine (h.own D' hD').mono R.fwd fun c hc => hnc _ ?_
      obtain ⟨cv0, caps0, hf0⟩ := LfpCover.member_find hD' hc
      rw [hf0]; rfl
  · rw [hL] at hD'
    rcases List.mem_cons.mp hD' with rfl | hD'
    · exact hwid
    · exact h.wid D' hD'

/-! ## Constructor entries at other level-parameter names -/

/-- **A constructor's entry at other level-parameter names** is its pin's, renamed. -/
theorem ctorEntry_atLps (C : Name) (ci : ConstantInfo) (ps : List Name) :
    ctorEntry C (ci.atLps ps) = (ctorEntry C ci).map fun (x : ConstantVal × Nat × Nat) =>
      (x.1.atLps ps, x.2) := by
  cases ci with
  | ctorInfo cv nP nF T =>
    show (match (cv.type.instantiateLevelParams cv.levelParams (ps.map .param)).stripPis
        (nP + nF) with
      | some (_, body) =>
        match body.getAppFn with
        | .const n _ => if n == C then some (cv.atLps ps, nP, nF) else none
        | _ => none
      | none => none) = (match cv.type.stripPis (nP + nF) with
      | some (_, body) =>
        match body.getAppFn with
        | .const n _ => if n == C then some (cv, nP, nF) else none
        | _ => none
      | none => none).map fun (x : ConstantVal × Nat × Nat) => (x.1.atLps ps, x.2)
    rw [Expr.stripPis_instantiateLevelParams]
    cases cv.type.stripPis (nP + nF) with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      rw [Expr.getAppFn_instantiateLevelParams]
      cases p.2.getAppFn <;> simp [Expr.instantiateLevelParams] <;> split <;> rfl
  | _ => rfl

/-- A constructor with an entry at `C` concludes in `C`'s head. -/
theorem ctorEntry_isSome_atLps {C T : Name} {ci : ConstantInfo} {ps : List Name}
    (hpin : ∀ C, (ctorEntry C ci).isSome = true → C = T)
    (h : (ctorEntry C (ci.atLps ps)).isSome = true) : C = T := by
  rw [ctorEntry_atLps, Option.isSome_map] at h
  exact hpin C h

/-! ## A quotient record -/

/-- **Coverage across a quotient record** (`IndTier.quot_cover`): a fresh cons; `Quot` is
exempt, `Quot.mk` concludes in the stored `Quot`, whose `all` is empty. -/
theorem quotCover {E env₂ : Env} {k : ConLeche.QuotKind} {cv : ConstantVal}
    (m : EnvModel V E) (m' : EnvModel V env₂) (h : LfpCover m []) (hq : DeclQuotRun E k cv env₂)
    (hL : m'.lfpBlocks = m.lfpBlocks) : LfpCover m' [] := by
  obtain ⟨-, hp, -, hfr, rfl⟩ := hq
  refine h.cons (Option.isNone_iff_eq_none.mp hfr) hL (fun _ h => h) ?_ (fun _ h => .inl h) ?_
  · intro cv' caps he
    left
    cases k
    · exact ConLeche.quotAt_name _ _
    all_goals
      unfold ConLeche.quotAt at he
      generalize ConLeche.quotLifted _ cv = b at he
      cases b <;> exact nomatch he
  · intro cv' nPc nF iT he C hC
    right
    cases k
    case ctor =>
      have hCq : C = ConLeche.quotName :=
        ctorEntry_isSome_atLps (ci := ConLeche.quotMkA) (fun C h => by
          revert h
          show (if ConLeche.quotName == C then _ else none).isSome = true → _
          intro h
          split at h
          · next he => exact (beq_iff_eq.mp he).symm
          · exact nomatch h) hC
      subst hCq
      obtain ⟨lf, q, hfq⟩ := quotStored m.laws.basis_pinned (by simpa [ConLeche.quotPredsOk] using hp)
      exact ⟨_, _, hfq, by cases lf <;> rfl⟩
    all_goals
      unfold ConLeche.quotAt at he
      generalize ConLeche.quotLifted _ cv = b at he
      cases b <;> exact nomatch he

/-! ## A pinned block -/

/-- `LfpCover.basisRun` at a one-member block: its former `F` is its one member. -/
theorem LfpCover.basisOne {E env₂ : Env} {L : List ConstantInfo} {m : EnvModel V E}
    {m' : EnvModel V env₂} {D : LfpDatum V} {F : ConstantInfo} {cvF : ConstantVal}
    {capsF : ConLeche.IndCaps}
    (h : LfpCover m []) (hrun : BasisInstallRun E L env₂) (hL : m'.lfpBlocks = D :: m.lfpBlocks)
    (hk : D.k = 1) (hN : D.N = 1) (hnames : D.names = [F.name])
    (hFL : F ∈ L) (hF : F = .indInfo cvF capsF) (hall : capsF.all = [F.name])
    (hind : ∀ c ∈ L, ∀ cv caps, c = .indInfo cv caps → c.name = F.name)
    (hhead : ∀ c ∈ L, ∀ C, (ctorEntry C c).isSome = true → C = F.name)
    (hown : env₂.find? F.name = some F → LfpOwn env₂ D) : LfpCover m' [] := by
  have R := runFind hrun
  have hfF := R.self F hFL
  have hmem : D.member 0 = F.name := by simp [LfpDatum.member, hnames]
  refine h.basisRun hrun hL (fun c hc cv caps he => ⟨0, by omega, hmem.trans
      (hind c hc cv caps he).symm⟩)
    (fun c hc C hC => ⟨F, hFL, (hhead c hc C hC).symm⟩) (by rw [hnames]; simp)
    (by rw [hnames, hk]; rfl) (fun mm hmm cv caps hf => ?_) (hown hfF) (by omega)
  obtain rfl : mm = 0 := by omega
  rw [hmem, hfF, hF] at hf
  injection hf with hf
  injection hf with _ hcaps
  rw [← hcaps, hall, hnames]

/-- A record's level parameters are as many as its pin's. -/
theorem pinCopyOk_len {c pin : ConstantInfo} (h : ConLeche.pinCopyOk c pin = true) :
    c.toConstantVal.levelParams.length = pin.toConstantVal.levelParams.length := by
  simp only [ConLeche.pinCopyOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- `Nat`'s block at the record's names: its former and constructors at no level parameter. -/
theorem storedAt_natK {block : List ConstantInfo}
    (h : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.natK.decls = true) :
    ∃ p, ConLeche.BasisKind.natK.storedAt block = [ConLeche.natI.atLps [],
      ConLeche.natZeroA.atLps [], ConLeche.natSuccA.atLps [], ConLeche.natRecA.atLps p] := by
  rcases block with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp only [ConLeche.BasisKind.decls, ConLeche.natBasis, ConLeche.listBeqBy,
      Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  obtain ⟨h0, h1, h2, -, -⟩ := h
  have l0 := List.eq_nil_of_length_eq_zero (pinCopyOk_len h0)
  have l1 := List.eq_nil_of_length_eq_zero (pinCopyOk_len h1)
  have l2 := List.eq_nil_of_length_eq_zero (pinCopyOk_len h2)
  refine ⟨b3.toConstantVal.levelParams, ?_⟩
  show [ConLeche.natI.atLps b0.toConstantVal.levelParams,
    ConLeche.natZeroA.atLps b1.toConstantVal.levelParams,
    ConLeche.natSuccA.atLps b2.toConstantVal.levelParams, _] = _
  rw [l0, l1, l2]

/-- **Coverage across `Nat`'s block.** -/
theorem basisCover_natK {E env₂ : Env} {block : List ConstantInfo} {m : EnvModel V E}
    {m' : EnvModel V env₂} (h : LfpCover m [])
    (hok : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.natK.decls = true)
    (hrun : BasisInstallRun E (ConLeche.BasisKind.natK.storedAt block) env₂)
    (hL : m'.lfpBlocks = natLfp (V := V) ConLeche.natName ConLeche.natZeroName
      ConLeche.natSuccName :: m.lfpBlocks) : LfpCover m' [] := by
  obtain ⟨p, hst⟩ := storedAt_natK hok
  rw [hst] at hrun
  have R := runFind hrun
  refine h.basisOne hrun hL rfl rfl rfl List.mem_cons_self rfl rfl ?_ ?_ fun hfF => ?_
  · intro c hc cv caps he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rfl
    all_goals exact nomatch he
  · intro c hc C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact nomatch hC
    · exact ctorEntry_isSome_atLps (ci := ConLeche.natZeroA) (fun C h => by
        revert h
        show (if ConLeche.natName == C then _ else none).isSome = true → _
        intro h
        split at h
        · next he => exact (beq_iff_eq.mp he).symm
        · exact nomatch h) hC
    · exact ctorEntry_isSome_atLps (ci := ConLeche.natSuccA) (fun C h => by
        revert h
        show (if ConLeche.natName == C then _ else none).isSome = true → _
        intro h
        split at h
        · next he => exact (beq_iff_eq.mp he).symm
        · exact nomatch h) hC
    · exact nomatch hC
  · have hZ := R.self _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hS := R.self _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [atLps_name] at hZ hS
    refine lfpOwn_one (cs := [((ConLeche.natZeroA.atLps []).toConstantVal, 0, 0),
        ((ConLeche.natSuccA.atLps []).toConstantVal, 0, 1)]) rfl rfl hfF ?_
      ⟨0, _, rfl, rfl, fun j hj => ?_⟩ (fun _ h => nomatch h) List.nodup_nil ?_ ?_
    · show [ConLeche.natZeroName, ConLeche.natSuccName].filterMap _ = _
      have hZ' : env₂.find? ConLeche.natZeroName = some (ConLeche.natZeroA.atLps []) := hZ
      have hS' : env₂.find? ConLeche.natSuccName = some (ConLeche.natSuccA.atLps []) := hS
      simp only [List.filterMap, ctorLook]
      rw [show (natLfp (V := V) ConLeche.natName ConLeche.natZeroName ConLeche.natSuccName).member 0
        = ConLeche.natName from rfl, hZ', hS']
      rfl
    · match j, hj with
      | 0, _ => exact ⟨_, hZ⟩
      | 1, _ => exact ⟨_, hS⟩
    · intro nP' L hp j hj
      simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      match j, hj with
      | 0, _ => exact ⟨_, [], rfl, rfl⟩
      | 1, _ => exact ⟨_, [], rfl, rfl⟩
    · intro j j' hj hj' he
      match j, j', hj, hj', he with
      | 0, 0, _, _, _ => rfl
      | 1, 1, _, _, _ => rfl
      | 0, 1, _, _, he =>
        exact absurd he (show ConLeche.natZeroName ≠ ConLeche.natSuccName by decide)
      | 1, 0, _, _, he =>
        exact absurd he (show ConLeche.natSuccName ≠ ConLeche.natZeroName by decide)

/-- **Coverage across a block without constructors** (`Empty`, `False`): the former at no
level parameter, then its recursor. -/
theorem basisCover_noCtor {E env₂ : Env} {m : EnvModel V E} {m' : EnvModel V env₂}
    {F Rc : ConstantInfo} {cvF : ConstantVal} {capsF : ConLeche.IndCaps} {w : Nat}
    (h : LfpCover m []) (hrun : BasisInstallRun E [F, Rc] env₂)
    (hL : m'.lfpBlocks = emptyLfp (V := V) F.name w :: m.lfpBlocks)
    (hF : F = .indInfo cvF capsF) (hall : capsF.all = [F.name]) (hctors : capsF.ctors = [])
    (hnP : capsF.nparams = 0) (hlps : cvF.levelParams = [])
    (hR : ∃ cv mI rP isK rules, Rc = .recInfo cv mI rP isK rules) : LfpCover m' [] := by
  obtain ⟨cvR, mI, rP, isK, rules, rfl⟩ := hR
  refine h.basisOne hrun hL rfl rfl rfl List.mem_cons_self hF hall ?_ ?_ fun hfF => ?_
  · intro c hc cv caps he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rfl
    · exact nomatch he
  · intro c hc C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · subst hF; exact nomatch hC
    · exact nomatch hC
  · subst hF
    refine lfpOwn_one (cs := []) rfl rfl hfF (by rw [hctors]; rfl)
      ⟨capsF.nparams, [], rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      (fun nP' hp => ?_) (by rw [hlps]; exact List.nodup_nil) ?_
      (fun j _ hj _ _ => absurd hj (Nat.not_lt_zero j))
    · simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at hp
      refine ⟨by rw [hlps]; exact List.nodup_nil, ?_⟩
      rw [← hp.1, hnP]; rfl
    · intro nP' L hp j hj
      simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at hp
      rw [← hp.2] at hj
      exact absurd hj (Nat.not_lt_zero j)

/-- A two-member pin list's record. -/
theorem storedAt_two {kind : ConLeche.BasisKind} {I Rc : ConstantInfo} {block : List ConstantInfo}
    (hd : kind.decls.map (·.toConstantVal.levelParams.length) = [0, 1])
    (hi : kind.installed = [I, Rc])
    (h : ConLeche.listBeqBy ConLeche.pinCopyOk block kind.decls = true) :
    ∃ p, kind.storedAt block = [I.atLps [], Rc.atLps p] := by
  rw [ConLeche.BasisKind.storedAt, hi]
  generalize kind.decls = ds at hd h
  rcases ds with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, ds⟩⟩⟩ <;> simp at hd
  rcases block with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;>
    simp only [ConLeche.listBeqBy, Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  have l0 := List.eq_nil_of_length_eq_zero ((pinCopyOk_len h.1).trans (by rw [hd.1]; rfl))
  refine ⟨b1.toConstantVal.levelParams, ?_⟩
  show [I.atLps b0.toConstantVal.levelParams, _] = _
  rw [l0]

/-- `Eq`'s block at the record's names: its former and constructor at one level parameter each. -/
theorem storedAt_eqK {block : List ConstantInfo}
    (h : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.eqK.decls = true) :
    ∃ p0 p1 q, ConLeche.BasisKind.eqK.storedAt block = [ConLeche.eqI.atLps [p0],
      ConLeche.eqReflA.atLps [p1], ConLeche.eqRecA.atLps q] := by
  rcases block with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;>
    simp only [ConLeche.BasisKind.decls, ConLeche.eqBasis, ConLeche.listBeqBy,
      Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  obtain ⟨h0, h1, -, -⟩ := h
  have l0 : b0.toConstantVal.levelParams.length = 1 := pinCopyOk_len h0
  have l1 : b1.toConstantVal.levelParams.length = 1 := pinCopyOk_len h1
  show ∃ p0 p1 q, [ConLeche.eqI.atLps b0.toConstantVal.levelParams,
    ConLeche.eqReflA.atLps b1.toConstantVal.levelParams, _] = _
  match b0.toConstantVal.levelParams, b1.toConstantVal.levelParams, l0, l1 with
  | [p0], [p1], _, _ => exact ⟨p0, p1, _, rfl⟩

/-- **Coverage across `Eq`'s block**, at any record of its datum. -/
theorem basisCover_eqK {E env₂ : Env} {block : List ConstantInfo} {m : EnvModel V E}
    {m' : EnvModel V env₂} {p : Name} (h : LfpCover m [])
    (hok : ConLeche.listBeqBy ConLeche.pinCopyOk block ConLeche.BasisKind.eqK.decls = true)
    (hrun : BasisInstallRun E (ConLeche.BasisKind.eqK.storedAt block) env₂)
    (hL : m'.lfpBlocks = eqDatumAt V p :: m.lfpBlocks) : LfpCover m' [] := by
  obtain ⟨p0, p1, q, hst⟩ := storedAt_eqK hok
  rw [hst] at hrun
  have R := runFind hrun
  refine h.basisOne hrun hL rfl rfl rfl List.mem_cons_self rfl rfl ?_ ?_ fun hfF => ?_
  · intro c hc cv caps he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rfl
    all_goals exact nomatch he
  · intro c hc C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact nomatch hC
    · exact ctorEntry_isSome_atLps (ci := ConLeche.eqReflA) (fun C h => by
        revert h
        show (if ConLeche.eqName == C then _ else none).isSome = true → _
        intro h
        split at h
        · next he => exact (beq_iff_eq.mp he).symm
        · exact nomatch h) hC
    · exact nomatch hC
  · have hR := R.self _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [atLps_name] at hR
    have hR' : env₂.find? ConLeche.eqReflName = some (ConLeche.eqReflA.atLps [p1]) := hR
    refine lfpOwn_one (cs := [((ConLeche.eqReflA.atLps [p1]).toConstantVal, 2, 0)]) rfl rfl
      hfF ?_ ⟨2, _, rfl, rfl, fun j hj => ?_⟩ (fun _ h => nomatch h) ?_ ?_ ?_
    · show [ConLeche.eqReflName].filterMap _ = _
      simp only [List.filterMap, ctorLook]
      rw [show (eqDatumAt V p).member 0 = ConLeche.eqName from rfl, hR']
      rfl
    · match j, hj with
      | 0, _ => exact ⟨_, hR'⟩
    · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · intro nP' L hp j hj
      simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      match j, hj with
      | 0, _ => exact ⟨_, [.bvar 1, .bvar 0, .bvar 0], rfl, rfl⟩
    · intro j j' hj hj' _
      have : j = 0 := by simp [eqDatumAt, eqLfp] at hj; omega
      have : j' = 0 := by simp [eqDatumAt, eqLfp] at hj'; omega
      omega

/-- **Coverage across a pinned block** (`IndTier.basis_cover`). -/
theorem basisCover {E env₂ : Env} {kind : ConLeche.BasisKind} {block : List ConstantInfo}
    (m : EnvModel V E) (m' : EnvModel V env₂) (D : LfpDatum V)
    (h : LfpCover m []) (hq : kind ≠ .quotK) (hok : ConLeche.pinListOk block kind.decls = true)
    (hrun : BasisInstallRun E (kind.storedAt block) env₂)
    (hL : m'.lfpBlocks = D :: m.lfpBlocks) (hD : BasisDatum V kind D) : LfpCover m' [] := by
  simp only [ConLeche.pinListOk, Bool.and_eq_true] at hok
  have hlist := hok.1
  cases kind with
  | quotK => exact absurd rfl hq
  | natK => subst hD; exact basisCover_natK h hlist hrun hL
  | eqK => obtain ⟨p, rfl⟩ := hD; exact basisCover_eqK h hlist hrun hL
  | emptyK =>
    subst hD
    obtain ⟨p, hst⟩ := storedAt_two (I := ConLeche.emptyI) (Rc := ConLeche.emptyRecA) rfl rfl hlist
    rw [hst] at hrun
    exact basisCover_noCtor h hrun hL rfl rfl rfl rfl rfl ⟨_, _, _, _, _, rfl⟩
  | falseK =>
    subst hD
    obtain ⟨p, hst⟩ := storedAt_two (I := ConLeche.falseI) (Rc := ConLeche.falseRecA) rfl rfl hlist
    rw [hst] at hrun
    exact basisCover_noCtor h hrun hL rfl rfl rfl rfl rfl ⟨_, _, _, _, _, rfl⟩

end ConLeche.Model
