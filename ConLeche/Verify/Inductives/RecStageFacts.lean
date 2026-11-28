module

public import ConLeche.Verify.Inductives.RecStage
public import ConLeche.Verify.Inductives.BlockWF
public import ConLeche.Verify.Extend.Recs
public import ConLeche.Verify.Denote.IndFrame
public import ConLeche.Verify.Shift
public import ConLeche.Verify.Level
public import ConLeche.Verify.Leaves
public import ConLeche.Verify.Inductives.DirectGen
public import ConLeche.Rules.Rel
public import ConLeche.Verify.Denote.ConstsBound
public import ConLeche.Verify.InferLeaves

public section

/-!
# The recursor stage's model-free facts (task NOTERM, wave B, L5 Gen bulk)

The facts about the recursor stage's run (`RecStageG`), the recursors' cons
(`consBlockRecsR`, `consBlockRecsBare`), rule-prefix and major-index arithmetic, the opener
syntax (`FvarList`, `openPisAtFvars` splits) and the elimination level, moved out of the
superseded generic recursor stage (`Model/Inductives/BlockRec*`, `BlockRule*`,
`BlockDeclRun`, `BlockStageRec`; deleted with the Term semantics).  Statements and proofs are
the old ones, model-free.
-/

namespace ConLeche
open ConLeche.Verify

/-! ## From `BlockStageRec` -/

/-- The recursor stage's stored tuple: the checked constant, its
rules' right-hand sides, its target member's index count and that
member's constructors. -/
abbrev RecDatum := ConstantVal × List Expr × Nat × List (ConstantVal × Nat)

/-- `consBlockRecsBare`'s argument list, off the stage's own. -/
@[expose] def bareOf (rs : List RecDatum) : List (ConstantVal × Nat) :=
  rs.map fun r => (r.1, r.2.2.1)

theorem bareOf_map_name (rs : List RecDatum) :
    (bareOf rs).map (·.1.name) = rs.map (·.1.name) := by
  simp [bareOf]

theorem mem_bareOf {rs : List RecDatum} {x : ConstantVal × Nat} (h : x ∈ bareOf rs) :
    ∃ r ∈ rs, x.1 = r.1 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  exact ⟨r, hr, rfl⟩

/-- The two recursor conses are a shape-level rule-list swap. -/
theorem swapShList_consBlockRecsR {R : Nat → RecDatum → Bool × List RecRule}
    {q : BlockShape} :
    ∀ {m : Nat} {rs : List RecDatum} {envA envB : Env},
      ConLeche.SwapShList envA.consts envB.consts →
      ConLeche.SwapShList (consBlockRecsBare q m (bareOf rs) envA).consts
        (consBlockRecsR R q m rs envB).consts
  | _, [], _, _, h => h
  | m, (cvRa, rhss, nIdx, ctorList) :: rest, envA, envB, h => by
    simp only [bareOf, List.map_cons, consBlockRecsBare, consBlockRecsR]
    exact swapShList_consBlockRecsR (R := R) (q := q)
      (rs := rest) (envA := ⟨_ :: envA.consts, envA.tables⟩) (envB := ⟨_ :: envB.consts, envB.tables⟩)
      (ConLeche.SwapShList.cons
        (Or.inr ⟨cvRa, q.majorIdxAt m, q.rulePrefixAt m, _, _, rfl, rfl⟩) h)

/-- A name that is none of the `k` recursors' is found as it was. -/
theorem find?_consBlockRecsBare_of_ne {q : BlockShape} {n : Name} :
    ∀ {m : Nat} {ls : List (ConstantVal × Nat)} {env : Env},
      (∀ r ∈ ls, n ≠ r.1.name) →
      (consBlockRecsBare q m ls env).find? n = env.find? n
  | _, [], _, _ => rfl
  | m, r0 :: rest, env, hne => by
    rw [consBlockRecsBare,
      find?_consBlockRecsBare_of_ne (fun r hr => hne r (List.mem_cons_of_mem _ hr)),
      ConLeche.Env.find?_cons,
      ite_eq_right (fun h => hne r0 List.mem_cons_self h.symm)]

/-- A name found in the constructors' environment is found unchanged
after the recursors. -/
theorem find?_consBlockRecsR_keep {R : Nat → RecDatum → Bool × List RecRule} {q : BlockShape} {rs : List RecDatum}
    {envC : Env} (hfr : ∀ r ∈ rs, envC.find? r.1.name = none) :
    ∀ (n : Name) (c : ConstantInfo), envC.find? n = some c →
      (consBlockRecsR R q 0 rs envC).find? n = some c := by
  intro n c hf
  rw [find?_consBlockRecsR_of_ne (fun r hr hh => by rw [hh, hfr r hr] at hf; exact nomatch hf)]
  exact hf

/-- The recursors' cons stores no projection table. -/
theorem findProj?_consBlockRecsR {R : Nat → RecDatum → Bool × List RecRule} {q : BlockShape} {rs : List RecDatum}
    {envC : Env} (hwf : ConLeche.EnvWF envC) (hfr : ∀ r ∈ rs, envC.find? r.1.name = none)
    (sn : Name) (i : Nat) :
    (consBlockRecsR R q 0 rs envC).findProj? sn i = envC.findProj? sn i :=
  hwf.findProj?_extend (fun n hn => by
      cases h : envC.find? n with
      | none => rw [h] at hn; exact nomatch hn
      | some c => rw [find?_consBlockRecsR_keep (R := R) (q := q) hfr n c h]; rfl)
    (ConLeche.consBlockRecsR_tables R q 0 rs envC) sn i

/-- **The recursors' cons, inverted**: a constant found above the `k`
recursors is one of them, with its rules `sumRules`', or was stored
below. -/
theorem find?_consBlockRecsR_inv {R : Nat → RecDatum → Bool × List RecRule}
    {q : BlockShape} :
    ∀ {m : Nat} {rs : List RecDatum} {env : Env} {n : Name} {ci : ConstantInfo},
      (consBlockRecsR R q m rs env).find? n = some ci →
      env.find? n = some ci ∨
      ∃ (j : Nat) (r : RecDatum), rs[j]? = some r ∧ n = r.1.name ∧
        ci = .recInfo r.1 (q.majorIdxAt (m + j)) (q.rulePrefixAt (m + j)) (R (m + j) r).1 (R (m + j) r).2
  | _, [], _, _, _, h => Or.inl h
  | m, r0 :: rest, env, n, ci, h => by
    rw [consBlockRecsR] at h
    rcases find?_consBlockRecsR_inv h with h' | ⟨j, r, hr, hn, hci⟩
    · rw [ConLeche.Env.find?_cons] at h'
      split at h'
      next heq =>
        refine Or.inr ⟨0, r0, rfl, heq.symm, ?_⟩
        rw [Nat.add_zero]
        exact (Option.some.inj h').symm
      next => exact Or.inl h'
    · refine Or.inr ⟨j + 1, r, hr, hn, ?_⟩
      rw [show m + (j + 1) = m + 1 + j from by omega]
      exact hci

/-- A name found in the constructors' environment is found unchanged
after the RULE-LESS recursors. -/
theorem find?_consBlockRecsBare_keep {q : BlockShape} {rs : List RecDatum} {envC : Env}
    (hfr : ∀ r ∈ rs, envC.find? r.1.name = none) :
    ∀ (n : Name) (c : ConstantInfo), envC.find? n = some c →
      (consBlockRecsBare q 0 (bareOf rs) envC).find? n = some c := by
  intro n c hf
  rw [find?_consBlockRecsBare_of_ne (fun x hx hh => by
    obtain ⟨r, hr, he⟩ := mem_bareOf hx
    rw [hh, he, hfr r hr] at hf
    exact nomatch hf)]
  exact hf

/-- **`hnew`, discharged.**  The stored rules' constructors are the
block's own — stored in the constructors' environment, hence in the bare one. -/
theorem recCtorsHead_consBlockRecsR {R : Nat → RecDatum → Bool × List RecRule} {q : BlockShape} {rs : List RecDatum}
    {envC : Env} {fireOf : Nat → RecDatum → ConLeche.RecRuleFire}
    (hshape : ConLeche.RecRulesShape R rs fireOf)
    (hfr : ∀ r ∈ rs, envC.find? r.1.name = none)
    (hctorsIn : ∀ r ∈ rs, ∀ ctor ∈ r.2.2.2,
      ∃ cvj cnP cnF iT, envC.find? ctor.1.name = some (.ctorInfo cvj cnP cnF iT)) :
    ∀ (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule),
      (consBlockRecsR R q 0 rs envC).find? n
        = some (.recInfo cv mI rP isK rules) →
      (consBlockRecsBare q 0 (bareOf rs) envC).find? n = some (.recInfo cv mI rP false []) →
      cv.name = n →
      ∀ r ∈ rules,
        (∃ cvj cnP cnF iT, (consBlockRecsBare q 0 (bareOf rs) envC).find? (RecRule.ctor r)
          = some (.ctorInfo cvj cnP cnF iT)) := by
  have hkeepB := find?_consBlockRecsBare_keep (q := q) hfr
  intro n cv mI rP isK rules hf hfB hname rl hrl
  rcases find?_consBlockRecsR_inv hf with hbelow | ⟨j, r0, hr0, rfl, hci⟩
  · -- stored below the recursors: the bare environment finds the same
    -- record, so the rule list is empty and there is nothing to prove
    exfalso
    rw [hkeepB n _ hbelow] at hfB
    obtain ⟨-, -, -, -, e4⟩ := ConstantInfo.recInfo.inj (Option.some.inj hfB)
    rw [e4] at hrl
    exact nomatch hrl
  · obtain ⟨-, -, -, -, rfl⟩ := ConstantInfo.recInfo.inj hci
    rw [Nat.zero_add] at hrl
    obtain ⟨i, ctor, rhs, hi, -, rfl⟩ := hshape j r0 hr0 rl hrl
    obtain ⟨cvj, cnP, cnF, iT, hfc⟩ := hctorsIn r0 (List.mem_of_getElem? hr0) ctor (List.mem_of_getElem? hi)
    exact ⟨cvj, cnP, cnF, iT, hkeepB _ _ hfc⟩

/-- A slot guard that fails at an absent name survives a lookup-preserving
extension. -/
theorem guardOk_mono {envA envB : Env} {n : Name} {f : Option ConstantInfo → Bool}
    (hnone : f none = false)
    (hkeep : ∀ (n : Name) (c : ConstantInfo), envA.find? n = some c → envB.find? n = some c)
    (h : f (envA.find? n) = true) : f (envB.find? n) = true := by
  cases hf : envA.find? n with
  | none => rw [hf, hnone] at h; exact nomatch h
  | some ci => rw [hkeep n ci hf]; rw [hf] at h; exact h

/-- The `Nat`-literal guard is monotone. -/
theorem natLitSupported_mono_of_keep {envA envB : Env}
    (hkeep : ∀ (n : Name) (c : ConstantInfo), envA.find? n = some c → envB.find? n = some c)
    (h : ConLeche.natLitSupported envA = true) : ConLeche.natLitSupported envB = true := by
  unfold ConLeche.natLitSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨guardOk_mono rfl hkeep h.1.1, guardOk_mono rfl hkeep h.1.2⟩,
    guardOk_mono rfl hkeep h.2⟩

/-- The `String`-literal guard is monotone. -/
theorem strLitSupported_mono_of_keep {envA envB : Env}
    (hkeep : ∀ (n : Name) (c : ConstantInfo), envA.find? n = some c → envB.find? n = some c)
    (h : ConLeche.strLitSupported envA = true) : ConLeche.strLitSupported envB = true := by
  unfold ConLeche.strLitSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨natLitSupported_mono_of_keep hkeep h.1.1.1.1.1.1.1,
    guardOk_mono rfl hkeep h.1.1.1.1.1.1.2⟩,
    guardOk_mono rfl hkeep h.1.1.1.1.1.2⟩,
    guardOk_mono rfl hkeep h.1.1.1.1.2⟩,
    guardOk_mono rfl hkeep h.1.1.1.2⟩,
    guardOk_mono rfl hkeep h.1.1.2⟩,
    guardOk_mono rfl hkeep h.1.2⟩,
    guardOk_mono rfl hkeep h.2⟩

/-! ## From `BlockRecPreRun` -/

/-- **The `c`-th recursor's RULE COUNT** — the `nCt` every regime is
stated at: what `sumRules` enumerates. -/
@[expose] def blockRecNCt
    (rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))) (c : Nat) : Nat :=
  (rs.getD c default).2.2.2.length

/-- **The family's level, as a FUNCTION of the level assignment**: the
max of the `Level`s the check inferred for the `K` recursor types.
Each `u` is a level EXPRESSION the run fixed once (ψ-independent), so
this is a function of `ψ` only through `Level.eval` — which is what
makes a consumer's `s ψ₁ = s ψ₂` (at assignments agreeing on the
block's level parameters) provable. -/
@[expose] def maxLevelEval (us : List Level) (ψ : Name → Nat) : Nat :=
  (us.map fun u => u.eval ψ).foldr Nat.max 0

theorem maxLevelEval_cons (u : Level) (us : List Level) (ψ : Name → Nat) :
    maxLevelEval (u :: us) ψ = Nat.max (u.eval ψ) (maxLevelEval us ψ) := rfl

/-- **An opening splits**: `openPisAtFvars_add`'s converse. -/
theorem openPisAtFvars_split :
    ∀ (n : Nat) {m : Nat} {e : Expr} {d : Nat} {F : List Expr} {o' : Expr},
      openPisAtFvars (n + m) e d = some (F, o') →
      ∃ (fvs fvs' : List Expr) (o : Expr),
        openPisAtFvars n e d = some (fvs, o) ∧
        openPisAtFvars m o (d + n) = some (fvs', o') ∧ F = fvs ++ fvs'
  | 0, _, e, d, F, o', h => ⟨[], F, e, rfl, by simpa using h, rfl⟩
  | n + 1, m, e, d, F, o', h => by
    rw [show n + 1 + m = n + m + 1 from by omega] at h
    match e, h with
    | .forallE dom body, h =>
      simp only [openPisAtFvars] at h
      split at h
      · next fvs₁ e₁ h₁ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨fvs, fvs', o, hA, hB, hF⟩ := openPisAtFvars_split n h₁
        refine ⟨Expr.fvar d dom :: fvs, fvs', o, ?_, ?_, by rw [hF]; rfl⟩
        · simp only [openPisAtFvars, hA]
        · rw [show d + (n + 1) = d + 1 + n from by omega]; exact hB
      · exact nomatch h
    | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
    | .lam _ _, h | .letE _ _ _, h | .lit _, h | .proj _ _ _, h =>
      simp [openPisAtFvars] at h

/-- **The shorter opening's openers are the longer one's prefix.** -/
theorem openPisAtFvars_prefix_getElem {n N : Nat} {e : Expr} {d : Nat}
    {F fvs : List Expr} {o o' : Expr} (hle : n ≤ N)
    (hlong : openPisAtFvars N e d = some (F, o'))
    (hshort : openPisAtFvars n e d = some (fvs, o)) :
    ∀ l, l < n → F[l]? = fvs[l]? := by
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := ⟨N - n, by omega⟩
  obtain ⟨fvs₀, fvs', o₀, hA, -, rfl⟩ := openPisAtFvars_split n hlong
  obtain ⟨rfl, -⟩ : fvs₀ = fvs ∧ o₀ = o := by
    have := Option.some.inj (hA.symm.trans hshort)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  intro l hl
  exact List.getElem?_append_left (by rw [ConLeche.Verify.openPisAtFvars_length _ hshort]; exact hl)

/-- **A stored recursor type is CLOSED** — the two scoping facts
`prefixDoms_spineFit` asks of an opening's subject, at the run.
`recStage_tyBounds` derives them inline; they are named here
because the hop needs them on their own. -/
theorem recStage_tyClosed
    (h : ConLeche.RecStageG .verified envC p rs)
    {i : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : rs[i]? = some r) :
    Expr.WScoped 0 r.1.type ∧ r.1.type.looseBVarsBounded 0 = true := by
  obtain ⟨_, _, -, ⟨TE⟩⟩ := ConLeche.recStageG_tyGen h hr
  exact ⟨Expr.WScoped.of_not_hasFvar TE.hcv.noFvar, TE.hcv.bounded⟩

/-- **The counting guard's four facts, from the verdict at a `Prop`
result.** -/
theorem blockLargeElim_counting {q : ConLeche.BlockShape} {nested : Bool}
    (hallow : ConLeche.blockLargeElimAllowed q nested = true)
    {ψ : Name → Nat} (hz : q.resSort.eval ψ = 0) :
    q.large = true ∧ q.k = 1 ∧ nested = false ∧ q.numCtors ≤ 1 := by
  rw [ConLeche.blockLargeElimAllowed, Bool.or_eq_true] at hallow
  rcases hallow with hnz | hrest
  · exact absurd hz (ConLeche.Level.isNeverZero_sound ψ _ hnz)
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨hl, hk⟩, hn⟩, hc⟩ := hrest
    refine ⟨hl, by simpa using hk, by simpa using hn, ?_⟩
    rcases (Bool.or_eq_true _ _).mp hc with hc' | hc' <;>
      · rw [beq_iff_eq] at hc'; omega

/-- **The elimination level, FROM THE RUN** — the level stage (b)
reads off recursor `c`'s CONCLUSION, with its two runs. -/
theorem blockRecElimLevel_run {envC : Env} {p : ConLeche.BlockShape}
    {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    (h : ConLeche.RecStageG .verified envC p rs) :
    ∃ uOf : Nat → Level,
      ∀ c, c < rs.length → ∃ (fvs : List Expr) (conclE sty : Expr),
        ConLeche.openPisAtFvars (p.majorIdxAt c + 1)
            (rs.getD c default).1.type 0 = some (fvs, conclE) ∧
        ConLeche.inferTypeCore .verified false envC (p.majorIdxAt c + 1) conclE = .ok sty ∧
        ConLeche.ensureSortCore .verified false envC (p.majorIdxAt c + 1) sty
          = .ok (uOf c) := by
  obtain ⟨R⟩ := id h
  have huOf : ∀ {c : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
      {u : Level}, R.cvRus[c]? = some (r.1, r.2.2.1, u) →
      ((R.cvRus.map (·.2.2)).getD c .zero) = u := by
    intro c r u hcu
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hcu]; rfl
  refine ⟨fun c => ((R.cvRus.map (·.2.2)).getD c .zero), ?_⟩
  · -- **the conclusion's two runs**
    intro c hc
    obtain ⟨r, hr⟩ : ∃ r, rs[c]? = some r := ⟨rs[c]'hc, List.getElem?_eq_getElem hc⟩
    obtain ⟨rc, u, -, hcu, ⟨E⟩⟩ := R.tyGenAt hr
    have hrd : rs.getD c default = r := by rw [List.getD_eq_getElem?_getD, hr]; rfl
    refine ⟨E.fvs, E.concl, E.sty, by rw [hrd]; exact E.hopen, E.hsty, ?_⟩
    show ConLeche.ensureSortCore .verified false envC (p.majorIdxAt c + 1) E.sty
      = .ok ((R.cvRus.map (·.2.2)).getD c .zero)
    rw [huOf hcu]
    exact E.hu

/-- **The package's `uOf c` IS stage (b)'s own level**, for every
recursor of the list: `blockRecElimLevel_run` hands the level back
existentially, but its runs pin it — `inferTypeCore`/`ensureSortCore`
are functions — so a fact about the KERNEL's level list is read at
`uOf`. -/
theorem blockRecUOf_run {envC : Env} {p : ConLeche.BlockShape}
    {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    {uOf : Nat → Level} (R : ConLeche.RecStage .verified envC p rs)
    (hruns : ∀ c, c < rs.length → ∃ (fvs : List Expr) (conclE sty : Expr),
      ConLeche.openPisAtFvars (p.majorIdxAt c + 1)
          (rs.getD c default).1.type 0 = some (fvs, conclE) ∧
        ConLeche.inferTypeCore .verified false envC (p.majorIdxAt c + 1) conclE = .ok sty ∧
        ConLeche.ensureSortCore .verified false envC (p.majorIdxAt c + 1) sty = .ok (uOf c))
    {c : Nat} (hc : c < rs.length) : uOf c ∈ R.cvRus.map (·.2.2) := by
  obtain ⟨r0, hr0⟩ : ∃ r, rs[c]? = some r := ⟨rs[c]'hc, List.getElem?_eq_getElem hc⟩
  obtain ⟨rc, u, -, hcu, ⟨E⟩⟩ := R.tyGenAt hr0
  obtain ⟨fvs', conclE', sty', hop', hsty', hu'⟩ := hruns c hc
  have hrd : rs.getD c default = r0 := by rw [List.getD_eq_getElem?_getD, hr0]; rfl
  rw [hrd] at hop'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hop'.symm.trans E.hopen))
  obtain rfl : sty' = E.sty := Except.ok.inj (hsty'.symm.trans E.hsty)
  have huu : uOf c = u := Except.ok.inj (hu'.symm.trans E.hu)
  have hg : (R.cvRus.map (·.2.2))[c]? = some u := by rw [List.getElem?_map, hcu]; rfl
  obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp hg
  rw [huu]
  exact hEq ▸ List.getElem_mem hlt

/-- **THE LEVEL CURRENCY**: every recursor of the family eliminates at
the CHECKED elimination level `structElimLevel p.elim p.large`, at
every `ψ` — the elimination-level pin (`RecFamFacts.pin`) read at the
package's `uOf`. -/
theorem blockRecElimPin_run {envC : Env} {p : ConLeche.BlockShape}
    {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    {uOf : Nat → Level}
    (h : ConLeche.RecStageG .verified envC p rs)
    (hruns : ∀ c, c < rs.length → ∃ (fvs : List Expr) (conclE sty : Expr),
      ConLeche.openPisAtFvars (p.majorIdxAt c + 1)
          (rs.getD c default).1.type 0 = some (fvs, conclE) ∧
        ConLeche.inferTypeCore .verified false envC (p.majorIdxAt c + 1) conclE = .ok sty ∧
        ConLeche.ensureSortCore .verified false envC (p.majorIdxAt c + 1) sty = .ok (uOf c))
    (ψ : Name → Nat) {c : Nat} (hc : c < rs.length) :
    Level.eval ψ (uOf c)
      = Level.eval ψ (ConLeche.structElimLevel p.elim p.large) := by
  obtain ⟨R⟩ := id h
  exact ConLeche.Level.isEquiv_sound (R.fam.pin _ (blockRecUOf_run R hruns hc)) ψ

/-- **`hlbF`, `hbR` and `hbC`** — the frame's openers carry bvar-closed
annotations, and the opened residue is bvar-closed, as soon as the
three SUBJECTS are (`openPisAtFvars_bounded`, three times). -/
theorem blockRuleHlbF_of {rP nF nR : Nat} {recTy crest ihTele' o₁ o₂ o₃ : Expr}
    {fvsPref fvsF fvsIh : List Expr}
    (h₁ : openPisAtFvars rP recTy 0 = some (fvsPref, o₁))
    (h₂ : openPisAtFvars nF crest rP = some (fvsF, o₂))
    (h₃ : openPisAtFvars nR ihTele' (rP + nF) = some (fvsIh, o₃))
    (hb₁ : recTy.looseBVarsBounded 0 = true) (hb₂ : crest.looseBVarsBounded 0 = true)
    (hb₃ : ihTele'.looseBVarsBounded 0 = true) :
    (∀ x ∈ fvsPref ++ fvsF ++ fvsIh, (Expr.fvarTypeD x).looseBVarsBounded 0 = true) ∧
      o₃.looseBVarsBounded 0 = true := by
  obtain ⟨-, hl₁⟩ := openPisAtFvars_bounded rP h₁ hb₁
  obtain ⟨-, hl₂⟩ := openPisAtFvars_bounded nF h₂ hb₂
  obtain ⟨hbo, hl₃⟩ := openPisAtFvars_bounded nR h₃ hb₃
  refine ⟨fun x hx => ?_, hbo⟩
  rcases List.mem_append.mp hx with hx' | hx'
  · rcases List.mem_append.mp hx' with hx'' | hx''
    · exact hl₁ x hx''
    · exact hl₂ x hx''
  · exact hl₃ x hx'

/-- An opener's own leaf set contains its stored type's — an opener
IS a free variable, so its leaves are itself and its type's. -/
theorem openPisAtFvars_typeLeaves {k : Nat} {e : Expr} {d : Nat} {fvs : List Expr}
    {body : Expr} (hop : openPisAtFvars k e d = some (fvs, body)) :
    ∀ x ∈ fvs, ∀ l ∈ (Expr.fvarTypeD x).fvarLeaves, l ∈ x.fvarLeaves := by
  intro x hx l hl
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hx
  obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q x hq
  simp only [Expr.fvarTypeD] at hl
  simp only [Expr.fvarLeaves, List.mem_cons]
  exact Or.inr hl

/-- **`hclF`** — the frame is LEAF-CLOSED: every leaf of an opener's
stored type is itself an opener.  Each of the three openings is
`openPisAtFvars_leaves` at its own subject, and the three subjects'
leaves are openers of the openings before it: the recursor type is
fvar-free, the constructor's telescope was instantiated at the prefix
openers (`instPisAt_fvarLeaves` at an fvar-free stored type), and the
generated tower's leaves are `hfv₃`'s. -/
theorem blockRuleHclF_of {rP nF nR : Nat}
    {recTy crest ihTele' o₁ o₂ o₃ : Expr} {fvsPref fvsF fvsIh : List Expr}
    (h₁ : openPisAtFvars rP recTy 0 = some (fvsPref, o₁))
    (h₂ : openPisAtFvars nF crest rP = some (fvsF, o₂))
    (h₃ : openPisAtFvars nR ihTele' (rP + nF) = some (fvsIh, o₃))
    (hf₁ : recTy.hasFvar = false)
    -- the constructor's telescope draws its leaves from the prefix (at an outside
    -- major it is instantiated at the major's parameters, not the prefix openers)
    (hcrestLeaf : ∀ l ∈ crest.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvsPref)
    (hfv₃ : ∀ l ∈ ihTele'.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvsPref ++ fvsF) :
    ∀ x ∈ fvsPref ++ fvsF ++ fvsIh, ∀ l ∈ (Expr.fvarTypeD x).fvarLeaves,
      Expr.fvar l.1 l.2 ∈ fvsPref ++ fvsF ++ fvsIh := by
  have hrecNil : recTy.fvarLeaves = [] := ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hf₁
  have hlP : ∀ a ∈ fvsPref, ∀ l ∈ a.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvsPref := by
    intro a ha l hl
    rcases openPisAtFvars_leaves rP h₁ l (Or.inr ⟨a, ha, hl⟩) with h' | h'
    · rw [hrecNil] at h'; exact nomatch h'
    · exact h'
  intro x hx l hl
  rcases List.mem_append.mp hx with hx' | hx'
  · rcases List.mem_append.mp hx' with hx'' | hx''
    · exact List.mem_append_left _ (List.mem_append_left _
        (hlP x hx'' l (openPisAtFvars_typeLeaves h₁ x hx'' l hl)))
    · rcases openPisAtFvars_leaves nF h₂ l
        (Or.inr ⟨x, hx'', openPisAtFvars_typeLeaves h₂ x hx'' l hl⟩) with h' | h'
      · exact List.mem_append_left _ (List.mem_append_left _ (hcrestLeaf l h'))
      · exact List.mem_append_left _ (List.mem_append_right _ h')
  · rcases openPisAtFvars_leaves nR h₃ l
      (Or.inr ⟨x, hx', openPisAtFvars_typeLeaves h₃ x hx' l hl⟩) with h' | h'
    · exact List.mem_append_left _ (hfv₃ l h')
    · exact List.mem_append_right _ h'

/-- A term scoped at depth `0` has no free-variable leaf. -/
theorem fvarLeaves_nil_of_wscoped_zero {e : Expr} (hw : Expr.WScoped 0 e) :
    e.fvarLeaves = [] := by
  rcases he : e.fvarLeaves with _ | ⟨l, ls⟩
  · rfl
  · exact absurd (Expr.fvarLeaves_lt_of_wscoped hw l (by rw [he]; exact List.mem_cons_self))
      (Nat.not_lt_zero _)

/-! ## From `BlockRecRule` -/

/-- **A frame opening**: `xs` replaces the `E` loose bound variables of
a term by free variables, `bvar j ↦ fvar (E - 1 - j)`, which is what
`openPisAtFvars`' fvars do when `instantiateList`d in reverse
(the rule check's `(fvsPref ++ fvsF).reverse`).  The fvars' stored
TYPES are free: `denote` does not read them. -/
@[expose] def FvarList (E : Nat) (xs : List Expr) : Prop :=
  xs.length = E ∧ (∀ j, j < E → ∃ ty : Expr, xs[j]? = some (.fvar (E - 1 - j) ty)) ∧
    ∀ x ∈ xs, Expr.WScoped E x

theorem FvarList.cons {E : Nat} {xs : List Expr} (h : FvarList E xs) (ty : Expr)
    (hty : Expr.WScoped E ty) :
    FvarList (E + 1) (Expr.fvar E ty :: xs) := by
  refine ⟨by simp [h.1], fun j hj => ?_, fun x hx => ?_⟩
  · cases j with
    | zero => exact ⟨ty, by simp⟩
    | succ j =>
      obtain ⟨ty', hty'⟩ := h.2.1 j (by omega)
      refine ⟨ty', ?_⟩
      rw [show E + 1 - 1 - (j + 1) = E - 1 - j from by omega]
      simpa using hty'
  · rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [Expr.WScoped]
      exact ⟨by omega, hty⟩
    · exact Expr.WScoped.mono (Nat.le_succ E) (h.2.2 x hx')

/-- **The node's own typing**: the residue sub-term the walk has
reached was inferred by the rule stage's own run, at the checker's
CERTIFIED grade (`inferTypeCore .verified false` is
`Infer … .full`, `Rules.inferTypeCore_bridge`).

The fit of a guarded call's arguments is
a fact about an OCCURRENCE — the run certified THAT node's arguments
— and a premise quantified over every expression of the call's shape
says nothing about it.  The walk that visits the occurrence carries
this hypothesis exactly as it carries `hasFvar` and `looseBVarsBounded`. -/
@[expose] def IhTyped (envT : Env) (D : Nat) (e : Expr) : Prop :=
  ∃ t : Expr, ConLeche.Rules.Infer envT .full D e t

/-- The opening list, reversed, is the ascending frame. -/
theorem FvarList.reverse_length {E : Nat} {as1 : List Expr} (h : FvarList E as1) :
    as1.reverse.length = E := by rw [List.length_reverse, h.1]

theorem FvarList.reverse_idx {E : Nat} {as1 : List Expr} (h : FvarList E as1) :
    ∀ (k : Nat) (x : Expr), as1.reverse[k]? = some x → ∃ ty, x = Expr.fvar k ty := by
  intro k x hx
  have hk : k < E := by
    rcases Nat.lt_or_ge k E with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none (by rw [h.reverse_length]; omega)] at hx
      exact nomatch hx
  rw [List.getElem?_reverse (by rw [h.1]; omega), h.1] at hx
  obtain ⟨ty, hty⟩ := h.2.1 (E - 1 - k) (by omega)
  rw [hty] at hx
  exact ⟨ty, by rw [← Option.some.inj hx, show E - 1 - (E - 1 - k) = k from by omega]⟩

/-- Bulk instantiation distributes over an application spine. -/
theorem instantiateList_mkAppN :
    ∀ (as : List Expr) (f : Expr) (xs : List Expr) (k : Nat),
      (Expr.mkAppN f as).instantiateList xs k
        = Expr.mkAppN (f.instantiateList xs k) (as.map (·.instantiateList xs k))
  | [], _, _, _ => rfl
  | a :: as, f, xs, k => by
    show (Expr.mkAppN (.app f a) as).instantiateList xs k = _
    rw [instantiateList_mkAppN as (.app f a) xs k, Expr.instantiateList]
    rfl

/-! ## From `BlockRecOpenerRead` -/

/-- **The opener list, extended by the openers standing before it**,
is a frame opening: `openPisAtFvars` puts opener `k` at index
`rP + nF + k`, so the first `r` of them REVERSED head the opening
list, exactly as `FvarList`'s descending index wants. -/
theorem FvarList.openerExtend {E r : Nat} {L fvs : List Expr} (hL : FvarList E L)
    (hidx : ∀ (j : Nat) (x : Expr), fvs[j]? = some x → ∃ ty, x = Expr.fvar (E + j) ty)
    (hwsty : ∀ (j : Nat) (x : Expr), fvs[j]? = some x →
      Expr.WScoped (E + j) (Expr.fvarTypeD x))
    (hlen : r ≤ fvs.length) :
    FvarList (E + r) ((fvs.take r).reverse ++ L) := by
  have htl : (fvs.take r).length = r := by rw [List.length_take]; omega
  refine ⟨by rw [List.length_append, List.length_reverse, htl, hL.1]; omega,
    fun j hj => ?_, fun x hx => ?_⟩
  · by_cases hjr : j < r
    · have hlt : r - 1 - j < (fvs.take r).length := by rw [htl]; omega
      obtain ⟨y, hy⟩ : ∃ y, (fvs.take r)[r - 1 - j]? = some y :=
        ⟨(fvs.take r)[r - 1 - j], List.getElem?_eq_getElem hlt⟩
      obtain ⟨ty, hty⟩ := hidx (r - 1 - j) y (by
        rw [← hy, List.getElem?_take_of_lt (show r - 1 - j < r from by omega)])
      refine ⟨ty, ?_⟩
      rw [List.getElem?_append_left (by rw [List.length_reverse, htl]; omega),
        List.getElem?_reverse (by rw [htl]; omega), htl, hy, hty]
      congr 2
      omega
    · obtain ⟨ty, hty⟩ := hL.2.1 (j - r) (by omega)
      refine ⟨ty, ?_⟩
      rw [List.getElem?_append_right (by rw [List.length_reverse, htl]; omega),
        List.length_reverse, htl, hty]
      congr 2
      omega
  · rcases List.mem_append.mp hx with hx' | hx'
    · rw [List.mem_reverse] at hx'
      obtain ⟨q, hq⟩ := List.getElem?_of_mem hx'
      have hqr : q < r := by
        have := (List.getElem?_eq_some_iff.mp hq).1
        rw [htl] at this; exact this
      have hq' : fvs[q]? = some x := by
        rw [← hq, List.getElem?_take_of_lt hqr]
      obtain ⟨ty, rfl⟩ := hidx q x hq'
      have := hwsty q _ hq'
      simp only [Expr.WScoped]
      exact ⟨by omega, this⟩
    · exact Expr.WScoped.mono (by omega) (hL.2.2 x hx')

/-! ## From `BlockRuleRun` -/

/-- The empty opening list. -/
theorem fvarList_nil : FvarList 0 [] :=
  ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hx => nomatch hx⟩

/-- **An opening EXTENDS an opener list**: opening `n` binders of a
subject scoped at `E`, at depth `E`, prepends the new openers (reversed)
to an `E`-long list. -/
theorem fvarList_of_open {E n : Nat} {L : List Expr} {e : Expr} {fvs : List Expr} {o : Expr}
    (hL : FvarList E L) (hop : ConLeche.openPisAtFvars n e E = some (fvs, o))
    (hw : Expr.WScoped E e) :
    FvarList (E + n) (fvs.reverse ++ L) := by
  have hlen : fvs.length = n := openPisAtFvars_length n hop
  have h := FvarList.openerExtend (r := n) hL
    (fun j x hx => ConLeche.openPisAtFvars_index n e E hop j x hx)
    (fun j x hx => openPisAtFvars_typeWScoped n hop hw j x hx) (by omega)
  rwa [List.take_of_length_le (by omega)] at h

theorem constsBound_instPisAt :
    ∀ (sp : List Expr) {e : Expr} {ds : List Expr} {r : Expr},
      Expr.instPisAt sp e = some (ds, r) →
      ConstsBound env e → (∀ a ∈ sp, ConstsBound env a) → ConstsBound env r
  | [], e, ds, r, h, he, _ => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ he
  | a :: sp, e, ds, r, h, he, hsp => by
    match e, h with
    | .forallE _ body, h =>
      simp only [Expr.instPisAt, Option.map_eq_some_iff] at h
      obtain ⟨⟨ds', r'⟩, h', heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      rw [constsBound_forallE] at he
      exact constsBound_instPisAt sp h'
        (ConstsBound.instantiate1 (hsp a List.mem_cons_self) body 0 he.2)
        (fun x hx => hsp x (List.mem_cons_of_mem _ hx))

/-! ## From `BlockRecData` -/

/-- **A block's recursors share their level parameters.** -/
theorem recStage_lps {envC : Env} {p : ConLeche.BlockShape}
    {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    (h : ConLeche.RecStageG .verified envC p rs)
    {i j : Nat} {r r' : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : rs[i]? = some r) (hr' : rs[j]? = some r') :
    r.1.levelParams = r'.1.levelParams := by
  obtain ⟨hpins, hlenR, hall⟩ := recStageG_recNames h
  have hone : ∀ (n : Nat) (q : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)),
      rs[n]? = some q → ∃ rc ∈ p.recs, q.1.levelParams = rc.cvR.levelParams := by
    intro n q hq
    have hnl : n < p.recs.length := by
      have hql := (List.getElem?_eq_some_iff.mp hq).1
      omega
    obtain ⟨rc, q', hrc, hq', -, ⟨cv0, -, hl0, hcv⟩, -, -⟩ := hall n hnl
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    exact ⟨rc, List.mem_of_getElem? hrc, hcv.lps.trans hl0⟩
  obtain ⟨rc, hrcm, hlv⟩ := hone i r hr
  obtain ⟨rc', hrcm', hlv'⟩ := hone j r' hr'
  have hlps := List.all_eq_true.mp hpins.1 rc hrcm
  have hlps' := List.all_eq_true.mp hpins.1 rc' hrcm'
  rw [hlv, hlv']
  by_cases hb : p.large = true
  · rw [ite_eq_left hb] at hlps hlps'
    rw [eq_of_beq hlps, eq_of_beq hlps']
  · rw [ite_eq_right hb] at hlps hlps'
    rw [eq_of_beq hlps, eq_of_beq hlps']

/-- **`hrPle`**: the recursor's rule prefix does not reach past its
major premise — the stage's own equation `mI = rP + nIdx`. -/
theorem blockRecHrPle
    (h : ConLeche.RecStageG .verified envC p rs)
    {j : Nat} (hj : j < rs.length) :
    p.rulePrefixAt j ≤ p.majorIdxAt j := by
  obtain ⟨-, hlenR, hall⟩ := recStageG_recNames h
  obtain ⟨-, -, -, -, -, -, -, nIdx, hsum⟩ := hall j (by omega)
  omega

/-- **Every constructor has its rule**: the check stores one rule per
constructor of the recursor's major. -/
theorem recStage_rulesLen {envC : Env} {p : BlockShape}
    {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    (h : ConLeche.RecStageG .verified envC p rs)
    {c : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : rs[c]? = some r) : r.2.1.length = r.2.2.2.length := by
  obtain ⟨R⟩ := id h
  exact R.rulesLen hr

/-- **The recursors' cons FINDS its own members.**  The inversion
(`find?_consBlockRecsR_inv`) says a name found above the `k` records is
one of them; this is the converse, and it is what `hcallee`'s first
conjunct is.  `Nodup` is what makes the position `j` the one the
lookup reaches, and `hfr` is what keeps a member from being shadowed
by the environment below. -/
theorem find?_consBlockRecsR_at {R : Nat → RecDatum → Bool × List RecRule} {q : BlockShape} :
    ∀ {m : Nat} {rs : List RecDatum} {env : Env},
      (rs.map (·.1.name)).Nodup →
      (∀ r ∈ rs, env.find? r.1.name = none) →
      ∀ {j : Nat} {r : RecDatum}, rs[j]? = some r →
        (ConLeche.consBlockRecsR R q m rs env).find? r.1.name
          = some (.recInfo r.1 (q.majorIdxAt (m + j)) (q.rulePrefixAt (m + j)) (R (m + j) r).1 (R (m + j) r).2)
  | _, [], _, _, _, j, r, hj => nomatch hj
  | m, r0 :: rest, env, hnd, hfr, j, r, hj => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hj
      rw [ConLeche.consBlockRecsR,
        ConLeche.find?_consBlockRecsR_of_ne (fun x hx hh => hnd.1 (by
          rw [hh]; exact List.mem_map_of_mem hx)),
        ConLeche.Env.find?_cons]
      split
      · rw [Nat.add_zero]
      · next hh => exact absurd rfl hh
    | succ j =>
      have hrest : ∀ x ∈ rest, (Env.mk (ConstantInfo.recInfo r0.1 (q.majorIdxAt m)
          (q.rulePrefixAt m) (R (m) r0).1 (R (m) r0).2 :: env.consts) env.tables).find? x.1.name = none := by
        intro x hx
        rw [ConLeche.Env.find?_cons]
        split
        · next hh =>
          exact absurd (show r0.1.name ∈ rest.map (·.1.name) from by
            rw [show r0.1.name = x.1.name from hh]; exact List.mem_map_of_mem hx) hnd.1
        · exact hfr x (List.mem_cons_of_mem _ hx)
      rw [ConLeche.consBlockRecsR]
      have hq := find?_consBlockRecsR_at (R := R) (q := q)
        (m := m + 1) hnd.2 hrest (j := j) (r := r) (by simpa using hj)
      rw [show m + 1 + j = m + (j + 1) from by omega] at hq
      exact hq

/-! ## From `BlockRecLaw` -/

/-! ## From `BlockRecAssembly` -/

/-- **The rule's own typing run, at the stage's own bare-`k`
environment**, stated at the list the model's bare cons is built over
(`bareOf rs`, spelled out — `BlockStageRec`'s abbreviation is not in
this file's public view): the rule record's `htyR`. -/
theorem recStage_rhsInfer {envC : Env} {p : BlockShape}
    {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    (h : ConLeche.RecStageG .verified envC p rs) :
    ∀ r ∈ rs, ∀ rhsA ∈ r.2.1, ∃ tyR : Expr,
      ConLeche.inferTypeCore .verified false
          (consBlockRecsBare p 0 (rs.map fun r => (r.1, r.2.2.1)) envC) 0 rhsA
        = .ok tyR := by
  obtain ⟨R⟩ := id h
  intro r hr rhsA hrhsA
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hr
  obtain ⟨i, rc, -, -, Q⟩ := R.ruleOutOf hc hrhsA
  exact Q.htyR

/-- The `.nested` firings' pins facts: at every stored recursor `j`
whose rules fire `.nested lvls pins`, the rule prefix sits below the
major, the levels and pins are well scoped at the recursor, and the
major's domain is the pinned container applied to the pins and the
index variables. -/
abbrev NestedFiresOk (envC : Env) (p : BlockShape)
    (rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat)))
    (fireOf : Nat → ConstantVal × List Expr × Nat × List (ConstantVal × Nat) →
      ConLeche.RecRuleFire) : Prop :=
  ∀ (j : Nat) (r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)),
    rs[j]? = some r → ∀ lvls pins, fireOf j r = .nested lvls pins →
      p.rulePrefixAt j ≤ p.majorIdxAt j ∧
      (∀ l ∈ lvls, l.allParamsDefined r.1.levelParams = true) ∧
      (∀ pin ∈ pins, pin.hasFvar = false ∧
        pin.allLevelParamsDefined r.1.levelParams = true ∧
        pin.constsResolve envC = true ∧
        pin.looseBVarsBounded (p.rulePrefixAt j) = true) ∧
      ∃ pre dom body D,
        r.1.type.stripPis (p.majorIdxAt j) = some (pre, .forallE dom body) ∧
        dom.getAppFn = .const D lvls ∧
        dom.getAppArgs =
          pins.map (Expr.liftLooseBVars
            (p.majorIdxAt j - p.rulePrefixAt j) 0) ++
            (List.range (p.majorIdxAt j - p.rulePrefixAt j)).map
              (fun i => Expr.bvar
                (p.majorIdxAt j - p.rulePrefixAt j - 1 - i))

/-! ## From `BlockDeclRun` -/

/-- The seam's `nCt` bound: a recursor carries `blockRecNCt` rules. -/
theorem blockRecNCt_ge {rs : List (ConstantVal × List Expr × Nat × List (ConstantVal × Nat))}
    {j : Nat} {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : rs[j]? = some r) : r.2.2.2.length ≤ blockRecNCt rs j := by
  rw [blockRecNCt, List.getD_eq_getElem?_getD, hr]
  exact Nat.le_refl _

/-! ## From `BlockRecPreHpre` -/

/-- A `flatMap` congruence at the members — core has none. -/
theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (.head _),
      ih fun b hb => h b (.tail _ hb)]

/-- A member's constructors are among the block's. -/
theorem numCtorsOf_ge_of_mem {ms : ConLeche.MemberShape} :
    ∀ {l : List ConLeche.MemberShape}, ms ∈ l → ms.ctors.length ≤ ConLeche.numCtorsOf l
  | _ :: _, .head _ => by simp only [ConLeche.numCtorsOf]; omega
  | _ :: _, .tail _ h => by
    simp only [ConLeche.numCtorsOf]; have := numCtorsOf_ge_of_mem h; omega

/-! ## From `BlockRecTyping` -/

/-- A term whose free variables are among the openers has bounded leaf
types as soon as the OPENERS do — `Expr.LeavesBounded`, which
`InferClaim` asks of every subject, read off the frame once. -/
theorem leavesBounded_of_openers {fvs : List Expr} {e : Expr}
    (hlbF : ∀ x ∈ fvs, (Expr.fvarTypeD x).looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvs) :
    Expr.LeavesBounded e := fun l hl => hlbF _ (hleaf l hl)

universe u in
theorem list_eq_singleton {α : Type u} {l : List α} (h : l.length = 1) : ∃ z, l = [z] := by
  match l with
  | [] => exact absurd h (by simp)
  | [z] => exact ⟨z, rfl⟩
  | _ :: _ :: _ => exact absurd h (by simp)

universe u in
theorem list_drop_last {α : Type u} [Inhabited α] {l : List α} {n : Nat}
    (h : l.length = n + 1) : l = l.take n ++ [l.getD n default] := by
  obtain ⟨z, hz⟩ := list_eq_singleton (l := l.drop n) (by rw [List.length_drop, h]; omega)
  have hgz : l.getD n default = z := by
    rw [List.getD_eq_getElem?_getD,
      show l[n]? = (l.drop n)[0]? from by simp [List.getElem?_drop], hz]
    rfl
  rw [hgz, ← hz, List.take_append_drop]

/-! ## From `BlockRuleFit` -/

end ConLeche
