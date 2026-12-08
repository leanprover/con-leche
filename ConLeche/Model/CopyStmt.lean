module

public import ConLeche.Model.Copies
public import ConLeche.Model.Cover
import ConLeche.Model.BasisRename
import ConLeche.Model.RecRulesCons
import ConLeche.Verify.InstLevels
import ConLeche.Verify.ByteOpFrag

public section

/-!
# The invariant across copies of statements (task #619)

`EnvModel.copyStmt` carries the model invariant from `env` to a copy `env'` (`CopiesEnv`) in
which only definitions, theorems and axioms at unreserved names differ (`StmtCopies`), each at
other level-parameter names.  The model is positional (`M : Name → List Nat → V`), so it is **the
same model** (task NOTERM; the old renamed leaf valuation `renAcval` goes): a renamed statement's
type and value at the copy's assignment are the original's at the original's assignment of the
same values (`ConstCopy.eval_type`, `ConstCopy.eval_value`).  Every inductive former,
constructor, recursor, quotient constant and reserved name keeps its entry, so every law keyed
on one of those reads alike (`CopiesEnv.keep`); the `Nat` operations and the compiler-trust
opaques are pinned at no level parameter, so they are kept too (`ConstCopy.eq_of_nil`).
-/

namespace ConLeche.Model

open ConLeche.Sem ConLeche.SetModel ConLeche.Verify SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule IndCaps reservedBasisNames)

universe w

variable {V : Type w} [SetTheory V]

/-- **Only statements differ**: where a copy's constant is not the original's, the original is
a definition, a theorem or an axiom, at an unreserved name. -/
@[expose] def StmtCopies (env env' : Env) : Prop :=
  ∀ n c c', env.find? n = some c → env'.find? n = some c' → c' ≠ c →
    c.isStmtKind = true ∧ reservedBasisNames.contains n = false

theorem atLps_isStmtKind (c : ConstantInfo) (ps : List Name) :
    (c.atLps ps).isStmtKind = c.isStmtKind := by
  cases c <;> rfl

theorem ConstCopy.isStmtKind {c c' : ConstantInfo} (h : ConstCopy c c') :
    c'.isStmtKind = c.isStmtKind := by
  rcases h with rfl | ⟨ps, rfl, -⟩
  · rfl
  · exact atLps_isStmtKind c ps

theorem ConstCopy.len {c c' : ConstantInfo} (h : ConstCopy c c') :
    c'.toConstantVal.levelParams.length = c.toConstantVal.levelParams.length := by
  rcases h.lpsCopy with rfl | ⟨-, hl⟩
  · rfl
  · exact hl.symm

/-- A copy is the constant, or both are at some level parameter. -/
theorem ConstCopy.nil_cases {c c' : ConstantInfo} (h : ConstCopy c c') :
    c' = c ∨ (c.toConstantVal.levelParams.isEmpty = false ∧
      c'.toConstantVal.levelParams.isEmpty = false) := by
  cases h0 : c.toConstantVal.levelParams with
  | nil => exact .inl (h.eq_of_nil h0)
  | cons p ps =>
    right
    refine ⟨rfl, ?_⟩
    have hl := h.len
    rw [h0] at hl
    cases h1 : c'.toConstantVal.levelParams with
    | nil => rw [h1] at hl; exact nomatch hl
    | cons => rfl

section Find

variable {env env' : Env} (h : CopiesEnv env env')

include h

theorem CopiesEnv.isSome_eq (n : Name) : (env'.find? n).isSome = (env.find? n).isSome := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl

theorem CopiesEnv.findTable_eq (T : Name) : env'.findTable? T = env.findTable? T := by
  simp only [Env.findTable?, h.isSome_eq, h.tables]

/-- **A lookup is kept, or both sides hold a constant at some level parameter.** -/
theorem CopiesEnv.find_cases (n : Name) :
    env'.find? n = env.find? n ∨ ∃ c c', env.find? n = some c ∧ env'.find? n = some c' ∧
      c.toConstantVal.levelParams.isEmpty = false ∧
      c'.toConstantVal.levelParams.isEmpty = false := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · exact .inl (h2.trans h1.symm)
  · rcases hr.nil_cases with rfl | hl
    · exact .inl (h2.trans h1.symm)
    · exact .inr ⟨c, c', h1, h2, hl⟩

/-- A constant at no level parameter is kept. -/
theorem CopiesEnv.keep_nil {n : Name} {c : ConstantInfo} (hf : env.find? n = some c)
    (h0 : c.toConstantVal.levelParams = []) : env'.find? n = env.find? n := by
  rcases h.find n with ⟨h1, -⟩ | ⟨c₁, c', h1, h2, hr⟩
  · rw [h1] at hf; exact nomatch hf
  · rw [h1] at hf
    obtain rfl := Option.some.inj hf
    rw [h2, h1, hr.eq_of_nil h0]

theorem CopiesEnv.keep_nil' {n : Name} {c' : ConstantInfo} (hf : env'.find? n = some c')
    (h0 : c'.toConstantVal.levelParams = []) : env'.find? n = env.find? n := by
  rcases h.find n with ⟨-, h2⟩ | ⟨c, c₁, h1, h2, hr⟩
  · rw [h2] at hf; exact nomatch hf
  · rw [h2] at hf
    obtain rfl := Option.some.inj hf
    have hl := hr.len
    rw [h0] at hl
    rw [h2, h1, hr.eq_of_nil (List.eq_nil_of_length_eq_zero hl.symm)]

/-- `natOpCod` reads `Bool` only at no level parameter. -/
theorem CopiesEnv.natOpCod_eq (c : Name) (e : Expr) :
    ConLeche.natOpCod env' c e = ConLeche.natOpCod env c e := by
  unfold ConLeche.natOpCod
  rcases h.find_cases ConLeche.boolName with he | ⟨b, b', h1, h2, l1, l2⟩
  · rw [he]
  · rw [h1, h2]; simp [l1, l2]

theorem CopiesEnv.natOpTyPinned_eq (c : Name) (e : Expr) :
    ConLeche.natOpTyPinned env' c e = ConLeche.natOpTyPinned env c e := by
  unfold ConLeche.natOpTyPinned
  simp only [h.natOpCod_eq]

theorem CopiesEnv.natOpPinnedOk_eq (n : Name) :
    ConLeche.natOpPinnedOk env' n = ConLeche.natOpPinnedOk env n := by
  unfold ConLeche.natOpPinnedOk
  rcases h.find_cases n with he | ⟨b, b', h1, h2, l1, l2⟩
  · rw [he]; simp only [h.natOpTyPinned_eq]
  · rw [h1, h2]; simp [l1, l2]

theorem CopiesEnv.natOpGuard_eq (hwf : EnvWF env) (c : Name) :
    ConLeche.natOpGuard env' c = ConLeche.natOpGuard env c := by
  unfold ConLeche.natOpGuard
  simp only [(h.copy hwf).natLit, h.isSome_eq]
  rcases h.find_cases ConLeche.boolTrueName with e1 | ⟨b, b', h1, h2, l1, l2⟩ <;>
  rcases h.find_cases ConLeche.boolFalseName with e2 | ⟨d, d', g1, g2, k1, k2⟩ <;>
  (try rw [e1]) <;> (try rw [e2]) <;> (try rw [h1, h2]) <;> (try rw [g1, g2]) <;>
  first | rfl | simp [l1, l2, k1, k2] | simp [l1, l2] | simp [k1, k2]

end Find

section Stmt

variable {env env' : Env} (h : CopiesEnv env env') (hk : StmtCopies env env')

include h hk

/-- **A constant that is no statement, or at a reserved name, is kept.** -/
theorem CopiesEnv.keep {n : Name} {c : ConstantInfo} (hf : env.find? n = some c)
    (hc : c.isStmtKind = false ∨ reservedBasisNames.contains n = true) :
    env'.find? n = env.find? n := by
  rcases h.find n with ⟨h1, -⟩ | ⟨c₁, c', h1, h2, hr⟩
  · rw [h1] at hf; exact nomatch hf
  · rw [h1] at hf
    obtain rfl := Option.some.inj hf
    by_cases he : c' = c₁
    · rw [h2, h1, he]
    · obtain ⟨hs, hres⟩ := hk n c₁ c' h1 h2 he
      rcases hc with hc | hc
      · rw [hs] at hc; exact nomatch hc
      · rw [hres] at hc; exact nomatch hc

theorem CopiesEnv.keep' {n : Name} {c' : ConstantInfo} (hf : env'.find? n = some c')
    (hc : c'.isStmtKind = false ∨ reservedBasisNames.contains n = true) :
    env'.find? n = env.find? n := by
  rcases h.find n with ⟨-, h2⟩ | ⟨c, c₁, h1, h2, hr⟩
  · rw [h2] at hf; exact nomatch hf
  · rw [h2] at hf
    obtain rfl := Option.some.inj hf
    by_cases he : c₁ = c
    · rw [h2, h1, he]
    · obtain ⟨hs, hres⟩ := hk n c c₁ h1 h2 he
      rcases hc with hc | hc
      · rw [hr.isStmtKind, hs] at hc; exact nomatch hc
      · rw [hres] at hc; exact nomatch hc

/-- **A stored constant of the copy, against the original's.** -/
theorem CopiesEnv.mem_stmt {c' : ConstantInfo} (hc' : c' ∈ env'.consts) :
    ∃ c ∈ env.consts, env.find? c'.name = some c ∧ env'.find? c'.name = some c' ∧
      ConstCopy c c' ∧ (c' = c ∨ ∃ ps, c' = c.atLps ps ∧ ps.Nodup ∧
        c.toConstantVal.levelParams.length = ps.length ∧ c.isStmtKind = true ∧
        reservedBasisNames.contains c'.name = false) := by
  obtain ⟨c, hc, h1, h2, hr⟩ := mem_copies h.consts h.nodup c' hc'
  refine ⟨c, hc, h1, h2, hr, ?_⟩
  by_cases he : c' = c
  · exact .inl he
  · obtain ⟨hs, hres⟩ := hk c'.name c c' h1 h2 he
    rcases hr with he' | ⟨ps, rfl, hnd, hl, -⟩
    · exact absurd he' he
    · exact .inr ⟨ps, rfl, hnd, hl, hs, hres⟩

/-- A reserved name's lookup is kept. -/
theorem CopiesEnv.keep_res {n : Name} (hres : reservedBasisNames.contains n = true) :
    env'.find? n = env.find? n := by
  rcases h.find n with ⟨h1, h2⟩ | ⟨c, -, h1, -, -⟩
  · rw [h1, h2]
  · exact h.keep hk h1 (.inr hres)

end Stmt

/-! ## Well-formedness -/

section WF

variable {env env' : Env}

theorem litShapeOk_copy {c c' : ConstantInfo} (hr : ConstCopy c c')
    (hres : reservedBasisNames.contains c.name = false) (hs : ConLeche.litShapeOk c = true) :
    ConLeche.litShapeOk c' = true := by
  unfold ConLeche.litShapeOk at hs ⊢
  rw [hr.name]
  by_cases h1 : c.name = ConLeche.natName
  · rw [h1] at hres; exact absurd hres (by decide)
  by_cases h2 : c.name = ConLeche.natZeroName
  · rw [h2] at hres; exact absurd hres (by decide)
  by_cases h3 : c.name = ConLeche.natSuccName
  · rw [h3] at hres; exact absurd hres (by decide)
  simp only [h1, h2, h3, ↓reduceIte] at hs ⊢
  by_cases h4 : c.name = ConLeche.stringName
  · simp only [h4, ↓reduceIte] at hs ⊢; rw [pred_copy0 stringTyOk_len hr]; exact hs
  simp only [h4, ↓reduceIte] at hs ⊢
  by_cases h5 : c.name = ConLeche.stringOfByteArrayName
  · simp only [h5, ↓reduceIte] at hs ⊢; rw [pred_copy0 stringOfByteArrayTyOk_len hr]; exact hs
  simp only [h5, ↓reduceIte] at hs ⊢
  by_cases h6 : c.name = ConLeche.listName
  · simp only [h6, ↓reduceIte] at hs ⊢; exact listTyOk_copy hr hs
  simp only [h6, ↓reduceIte] at hs ⊢
  by_cases h7 : c.name = ConLeche.listNilName
  · simp only [h7, ↓reduceIte] at hs ⊢; exact listNilTyOk_copy hr hs
  simp only [h7, ↓reduceIte] at hs ⊢
  by_cases h8 : c.name = ConLeche.listConsName
  · simp only [h8, ↓reduceIte] at hs ⊢; exact listConsTyOk_copy hr hs
  simp only [h8, ↓reduceIte] at hs ⊢
  by_cases h11 : c.name = ConLeche.byteArrayName
  · simp only [h11, ↓reduceIte] at hs ⊢; rw [pred_copy0 byteArrayTyOk_len hr]; exact hs
  simp only [h11, ↓reduceIte] at hs ⊢
  by_cases h12 : c.name = ConLeche.byteArrayMkName
  · simp only [h12, ↓reduceIte] at hs ⊢; rw [pred_copy0 byteArrayMkTyOk_len hr]; exact hs
  simp only [h12, ↓reduceIte] at hs ⊢
  by_cases h13 : c.name = ConLeche.arrayName
  · simp only [h13, ↓reduceIte] at hs ⊢; exact arrayTyOk_copy hr hs
  simp only [h13, ↓reduceIte] at hs ⊢
  by_cases h14 : c.name = ConLeche.arrayMkName
  · simp only [h14, ↓reduceIte] at hs ⊢; exact arrayMkTyOk_copy hr hs
  simp only [h14, ↓reduceIte] at hs ⊢
  by_cases h15 : c.name = ConLeche.uint8Name
  · simp only [h15, ↓reduceIte] at hs ⊢; rw [pred_copy0 uint8TyOk_len hr]; exact hs
  simp only [h15, ↓reduceIte] at hs ⊢
  by_cases h16 : c.name = ConLeche.uint8OfNatName
  · simp only [h16, ↓reduceIte] at hs ⊢; rw [pred_copy0 uint8OfNatTyOk_len hr]; exact hs
  simp only [h16, ↓reduceIte] at hs ⊢

/-- **A statement at other level-parameter names keeps its well-formedness.** -/
theorem constWF_stmt_atLps
    (hs : ∀ n, (env'.find? n).isSome = (env.find? n).isSome)
    {c : ConstantInfo} {ps : List Name} (hl : c.toConstantVal.levelParams.length = ps.length)
    (hk : c.isStmtKind = true) (hwf : ConstWF env c) : ConstWF env' (c.atLps ps) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hwf
  have htype : (c.atLps ps).toConstantVal.type = c.toConstantVal.type.instantiateLevelParams
      c.toConstantVal.levelParams (ps.map Level.param) := by rw [atLps_cv]; rfl
  have hlps : (c.atLps ps).toConstantVal.levelParams = ps := by rw [atLps_cv]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htype, Expr.hasFvar_instantiateLevelParams]; exact h1
  · rw [htype, hlps]; exact expr_defined_ren hl _ h2
  · rw [htype, Expr.constsResolve_instantiateLevelParams, Expr.constsResolve_eq_of_isSome hs]
    exact h3
  · rw [htype, Expr.looseBVarsBounded_instantiateLevelParams]; exact h4
  · intro cv v hint heq
    cases c with
    | defnInfo cv₀ v₀ hint₀ =>
      simp only [ConstantInfo.atLps, ConstantInfo.defnInfo.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨g1, g2, g3, g4⟩ := h5 cv₀ v₀ hint₀ rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Expr.hasFvar_instantiateLevelParams]; exact g1
      · exact expr_defined_ren hl _ g2
      · rw [Expr.constsResolve_instantiateLevelParams, Expr.constsResolve_eq_of_isSome hs]
        exact g3
      · rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact g4
    | _ => simp [ConstantInfo.atLps] at heq
  · intro cv mI rP isK rules heq
    cases c with
    | recInfo => exact nomatch hk
    | _ => simp [ConstantInfo.atLps] at heq

/-- **The copy is well formed.** -/
theorem CopiesEnv.envWF (h : CopiesEnv env env') (hk : StmtCopies env env') (hwf : EnvWF env) :
    EnvWF env' := by
  have hs := h.isSome_eq
  refine ⟨fun c' hc' => ?_, fun c' hc' => ?_, fun t ht => ?_, fun c' hc' => ?_, fun c' hc' => ?_,
    fun c' hc' => ?_⟩
  · obtain ⟨c, hc, -, -, -, hor⟩ := h.mem_stmt hk hc'
    rcases hor with rfl | ⟨ps, rfl, -, hl, hst, -⟩
    · exact (hwf.consts _ hc).of_isSome hs
    · exact constWF_stmt_atLps hs hl hst (hwf.consts _ hc)
  · obtain ⟨c, hc, -, -, hr, hor⟩ := h.mem_stmt hk hc'
    rcases hor with rfl | ⟨ps, rfl, -, -, -, hres⟩
    · exact hwf.shapes _ hc
    · exact litShapeOk_copy hr (by rw [← atLps_name c ps]; exact hres) (hwf.shapes _ hc)
  · rw [h.tables] at ht
    exact (hwf.tables t ht).of_isSome hs
  · obtain ⟨c, hc, -, -, -, hor⟩ := h.mem_stmt hk hc'
    rcases hor with rfl | ⟨ps, rfl, -, -, hst, -⟩
    · exact hwf.inds _ hc
    · refine IndWF.of_not_ind fun cv caps he => ?_
      have := atLps_isStmtKind c ps
      rw [he, hst] at this
      exact nomatch this
  · obtain ⟨c, hc, -, -, -, hor⟩ := h.mem_stmt hk hc'
    rcases hor with rfl | ⟨ps, rfl, -, -, hst, -⟩
    · exact hwf.ctors _ hc
    · refine CtorWF.of_not_ctor fun cv nP nF T he => ?_
      have := atLps_isStmtKind c ps
      rw [he, hst] at this
      exact nomatch this
  · obtain ⟨c, hc, -, -, -, hor⟩ := h.mem_stmt hk hc'
    rcases hor with rfl | ⟨ps, rfl, -, -, hst, -⟩
    · exact hwf.rules _ hc
    · refine RuleWF.of_not_rec fun cv mI rP isK rules he => ?_
      have := atLps_isStmtKind c ps
      rw [he, hst] at this
      exact nomatch this

end WF

/-! ## The model -/

section Core

variable {env env' : Env}

/-- A statement is no constructor. -/
theorem ctorEntry_stmt {C : Name} {c : ConstantInfo} (hs : c.isStmtKind = true) :
    ctorEntry C c = none := by
  cases c <;> first | rfl | exact nomatch hs

/-- A stored constant that is no statement is kept. -/
theorem CopiesEnv.keepK (h : CopiesEnv env env') (hk : StmtCopies env env') {n : Name}
    {ci : ConstantInfo} (hf : env.find? n = some ci) (hs : ci.isStmtKind = false) :
    env'.find? n = some ci :=
  (h.keep hk hf (.inl hs)).trans hf

/-- **A recorded block's records across the copy**: they read the environment only at the
block's formers and constructors, which are kept. -/
theorem LfpOk.copies (h : CopiesEnv env env') (hk : StmtCopies env env')
    {M : Name → List Nat → V} {D : LfpDatum V} (hD : LfpOk env M D) : LfpOk env' M D := by
  obtain ⟨hL, ⟨hst, hstC⟩, hrd, ⟨hnk, hrdC⟩, ⟨hcK, hcC⟩, ⟨hbk, hri⟩⟩ := hD
  -- a constructor stored in `env'` at a recorded name is the one stored in `env`
  have hback : ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ cv iT,
      env'.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
      env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) := by
    intro c hc j hj cv iT hf'
    obtain ⟨cv₀, a, b, iT₀, hf⟩ := hstC c (Nat.lt_of_lt_of_le hc hL.kN) j hj
    rw [h.keepK hk hf rfl] at hf'
    rw [hf, hf']
  refine ⟨hL, ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_, ⟨hnk, fun c hc j hj => ?_⟩,
    ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩,
    ⟨fun c hc j hj cv iT hf' => hbk c hc j hj cv iT (hback c hc j hj cv iT hf'),
      fun c hc j hj cv iT hf' => hri c hc j hj cv iT (hback c hc j hj cv iT hf')⟩⟩
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact ⟨cv, caps, h.keepK hk hf rfl⟩
  · obtain ⟨cv, a, b, iT, hf⟩ := hstC c hc j hj
    exact ⟨cv, a, b, iT, h.keepK hk hf rfl⟩
  · obtain ⟨cv, caps, hf, hrest⟩ := hrd mm hmm
    exact ⟨cv, caps, h.keepK hk hf rfl, hrest⟩
  · obtain ⟨cv, iT, hf, hrest⟩ := hrdC c hc j hj
    exact ⟨cv, iT, h.keepK hk hf rfl, hrest⟩
  · obtain ⟨cv, caps, hf, hz⟩ := hcK mm hmm
    exact ⟨cv, caps, h.keepK hk hf rfl, hz⟩
  · obtain ⟨cv, nPc, nF, iT, hf, hsh⟩ := hcC c hc j hj
    exact ⟨cv, nPc, nF, iT, h.keepK hk hf rfl, hsh⟩

/-- **A recorded block's names are kept**: formers and constructors. -/
theorem CopiesEnv.lfp_names (h : CopiesEnv env env') (hk : StmtCopies env env')
    (m : EnvModel V env) {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) :
    (∀ mm, mm < D.k → env'.find? (D.member mm) = env.find? (D.member mm)) ∧
    (∀ c, c < D.N → ∀ j, j < D.nctors c →
      env'.find? (D.ctorName c j) = env.find? (D.ctorName c j)) := by
  obtain ⟨-, ⟨hst, hstC⟩, -⟩ := m.lfp_ok D hD
  refine ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact h.keep hk hf (.inl rfl)
  · obtain ⟨cv, a, b, iT, hf⟩ := hstC c hc j hj
    exact h.keep hk hf (.inl rfl)

/-- A former's lookup across the copy: a renamed statement is no inductive. -/
theorem CopiesEnv.ctorFamily_eq (h : CopiesEnv env env') (hk : StmtCopies env env') (T : Name) :
    ConLeche.ctorFamily env'.find? T = ConLeche.ctorFamily env.find? T := by
  unfold ConLeche.ctorFamily
  rcases h.find T with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases he : c' = c
    · rw [he]
    · obtain ⟨hs, -⟩ := hk T c c' h1 h2 he
      have hs' := hr.isStmtKind.trans hs
      cases c <;> simp [ConstantInfo.isStmtKind] at hs <;> cases c' <;>
        simp [ConstantInfo.isStmtKind] at hs' <;> rfl

theorem CopiesEnv.ctorTypeFamilyS_eq (h : CopiesEnv env env') (hk : StmtCopies env env')
    (cvj : ConstantVal) : ctorTypeFamily env'.find? cvj = ctorTypeFamily env.find? cvj := by
  unfold ctorTypeFamily
  split
  · exact h.ctorFamily_eq hk _
  · rfl

/-- **The transport**, the same model, keeping the recorded blocks. -/
theorem EnvModel.copyStmtCore (m : EnvModel V env) (h : CopiesEnv env env')
    (hk : StmtCopies env env') :
    ∃ m' : EnvModel V env', m'.M = m.M ∧ m'.lfpBlocks = m.lfpBlocks := by
  have hcopy := h.copy m.wf
  have hpk : ConLeche.natOpPinnedOk env' = ConLeche.natOpPinnedOk env := funext h.natOpPinnedOk_eq
  have hfind0 : ∀ {c : Name} {ci : ConstantInfo}, env'.find? c = some ci →
      ∃ ci0, env.find? c = some ci0 := fun {c} _ hf => by
    rcases h.find c with ⟨-, h2⟩ | ⟨c0, -, h1, -, -⟩
    · rw [h2] at hf; exact nomatch hf
    · exact ⟨c0, h1⟩
  -- a stored recursor's rules: the recursor, its constructors and their families are kept
  have hrec : RecRules env' m.M := by
    intro φ n cv mI rP isK rules hf' rl hrl
    have h1 := (h.keep' hk hf' (.inl rfl)).symm.trans hf'
    refine recRuleLawS_ren ?_ (m.laws.rec_rules φ n cv mI rP isK rules h1 rl hrl)
    obtain ⟨cvj0, a0, b0, iT0, hc0⟩ := m.laws.rec_ctors n cv mI rP isK rules h1 rl hrl
    have hct : env'.find? (RecRule.ctor rl) = env.find? (RecRule.ctor rl) :=
      h.keep hk hc0 (.inl rfl)
    refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => Iff.rfl, Iff.rfl,
      fun _ _ _ => rfl, fun cvj' cnP cnF iT hfc => ?_⟩
    have hfc0 := hct ▸ hfc
    exact ⟨cvj', hfc0, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl,
      fun _ _ => famNZS_congr (h.ctorTypeFamilyS_eq hk cvj')⟩
  refine ⟨{ wf := h.envWF hk m.wf, M := m.M, lfpBlocks := m.lfpBlocks,
            lfp_ok := fun D hD => LfpOk.copies h hk (m.lfp_ok D hD),
            const_ty := ?_, defn := ?_, ctor_arity := ?_, laws := ?_ }, rfl, rfl⟩
  · -- the types: a copy's type reads as its original's
    intro n ci' hf' vals hl
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf'; exact nomatch hf'
    · rw [h2] at hf'
      obtain rfl := Option.some.inj hf'
      obtain ⟨he, hw⟩ := hr.eval_type m.wf h1 m.M vals σ₀ ρ₀
      obtain ⟨⟨hwd, hty⟩, hmem⟩ := m.const_ty n c h1 vals (hl.trans hr.len)
      exact ⟨⟨hw.mpr hwd, by rw [he]; exact hty⟩, by rw [he]; exact hmem⟩
  · -- the definitions: a copy's value reads as its original's
    intro n cv' v' hint hf' vals
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf'; exact nomatch hf'
    · rw [h2] at hf'
      obtain rfl := Option.some.inj hf'
      obtain ⟨cv, v, rfl, he, hw⟩ := hr.eval_value m.wf h1 m.M vals σ₀ ρ₀
      obtain ⟨heq, hwd⟩ := m.defn n cv v hint h1 vals
      exact ⟨heq.trans he.symm, hw.mpr hwd⟩
  · -- the constructors are kept
    intro n cv nP nF T hf' vals hl
    exact m.ctor_arity n cv nP nF T ((h.keep' hk hf' (.inl rfl)).symm.trans hf') vals hl
  · exact
    { proj_ok := by
        intro T tbl hf
        rw [h.findTable_eq] at hf
        obtain ⟨h2, h3, h4, ⟨cvT, caps, hT, hlT⟩, ⟨cvC, iT, hC, hlC, hs⟩⟩ :=
          m.laws.proj_ok T tbl hf
        exact ⟨h2, h3, h4, ⟨cvT, caps, h.keepK hk hT rfl, hlT⟩,
          ⟨cvC, iT, h.keepK hk hC rfl, hlC, hs⟩⟩
      rec_ctors := by
        intro n cv mI rP isK rules hf' r hr
        obtain ⟨cvj, a, b, iT, hj⟩ :=
          m.laws.rec_ctors n cv mI rP isK rules ((h.keep' hk hf' (.inl rfl)).symm.trans hf') r hr
        exact ⟨cvj, a, b, iT, h.keepK hk hj rfl⟩
      nat_heads := fun hg => m.laws.nat_heads (hcopy.natLit ▸ hg)
      nat_ops := by
        intro c hc ci hf
        obtain ⟨ci0, hf0⟩ := hfind0 hf
        obtain ⟨hgu, hpin, hlaw⟩ := m.laws.nat_ops c hc ci0 hf0
        exact ⟨by rw [h.natOpGuard_eq m.wf]; exact hgu, by rw [hpk]; exact hpin, hlaw⟩
      div_mod := by
        intro c hc ci hf
        obtain ⟨ci0, hf0⟩ := hfind0 hf
        obtain ⟨hgu, hpin, hlaw⟩ := m.laws.div_mod c hc ci0 hf0
        exact ⟨by rw [h.natOpGuard_eq m.wf]; exact hgu, by rw [hpk]; exact hpin, hlaw⟩
      byte_ops := by
        intro c hc ci hf
        obtain ⟨ci0, hf0⟩ := hfind0 hf
        obtain ⟨hr, hst, hlaw⟩ := m.laws.byte_ops c hc ci0 hf0
        refine ⟨fun n hn => by rw [h.isSome_eq]; exact hr n hn, ?_, hlaw⟩
        -- the operation's record is level-free: kept
        obtain ⟨ci1, hfd, hl0, -⟩ := ConLeche.Verify.byteOpPinnedOk_inv hst
        rw [ConLeche.Verify.byteOpPinnedOk_congr (E := env) (E' := env') (by rw [h.keep_nil hfd hl0])]
        exact hst
      str_law := strLawS_of_lookups h.isSome_eq (hcopy.findProj _ _)
        (fun ci hf hl => (h.keep_nil hf hl).trans hf) m.laws.str_law
      str_of_list := strOfListLawS_move (fun h' => by
          cases hf : env'.find? ConLeche.stringOfListName with
          | none => rw [hf] at h'; exact nomatch h'
          | some c =>
            rw [hf] at h'
            have hl : c.toConstantVal.levelParams = [] := by
              cases c <;> simp_all [ConLeche.stringOfListOk, ConstantInfo.toConstantVal]
            rw [← h.keep_nil' hf hl, hf]; exact h')
        (fun n hn => by rw [h.isSome_eq]; exact hn) (fun _ _ => rfl) m.laws.str_of_list
      char_of_nat := charOfNatLawS_move (fun h' => by
          cases hf : env'.find? ConLeche.charOfNatName with
          | none => rw [hf] at h'; exact nomatch h'
          | some c =>
            rw [hf] at h'
            have hl : c.toConstantVal.levelParams = [] := by
              cases c <;> simp_all [ConLeche.charOfNatOk, ConstantInfo.toConstantVal]
            rw [← h.keep_nil' hf hl, hf]; exact h')
        (fun n hn => by rw [h.isSome_eq]; exact hn) (fun _ _ => rfl) m.laws.char_of_nat
      eq_law := by
        intro ci p hf' hp
        have he := h.keep_res hk (n := ConLeche.eqName) (by decide)
        exact m.laws.eq_law ci p (he.symm.trans hf') hp
      rec_rules := hrec
      reduce_ops := by
        -- the opaques are at no level parameter
        intro c hc cv' hf' hpin
        have hl : cv'.levelParams = [] := by
          simp only [ConstantVal.matchesPin, Bool.and_eq_true, decide_eq_true_eq] at hpin
          rw [hpin.1.2]
          exact (by decide : ∀ c ∈ ConLeche.reduceOpNames,
            (ConLeche.reduceOpCvA c).levelParams = []) c hc
        have he := h.keep_nil' (c' := .axiomInfo cv') hf' hl
        obtain ⟨hs, hlaw⟩ := m.laws.reduce_ops c hc cv' (he.symm.trans hf') hpin
        exact ⟨by rw [h.isSome_eq]; exact hs, hlaw⟩
      tower_ok := by
        -- a table's former and constructor are kept
        intro φ
        refine ⟨fun T tbl hf => ?_, fun T i entry hf => ?_⟩
        · rw [h.findTable_eq] at hf
          obtain ⟨-, -, -, ⟨cvT, capsT, hT, -⟩, ⟨cvC, iTC, hC, -⟩⟩ := m.laws.proj_ok T tbl hf
          have hsn : tbl.structName = T := (ConLeche.Env.findTable?_mem hf).2.1
          rw [hsn] at hT
          have heT := h.keep hk hT (.inl rfl)
          have heC := h.keep hk hC (.inl rfl)
          have hlaw := (m.laws.tower_ok φ).table T tbl hf
          unfold TowerTableLaw TowerEtaLaw EtaCoherent at hlaw ⊢
          rw [heT, heC]
          exact hlaw
        · rw [hcopy.findProj] at hf
          have hlaw := (m.laws.tower_ok φ).entry T i entry hf
          obtain ⟨hsn, -, -, ⟨cvT, capsT, hfT, -⟩, cvC, iT, hfC, -⟩ := id hlaw
          have heT := h.keep hk hfT (.inl rfl)
          have heC := h.keep hk hfC (.inl rfl)
          have heS : env'.find? entry.structName = env.find? entry.structName := by
            rw [hsn]; exact heT
          unfold TowerEntryLaw TowerGuardAt at hlaw ⊢
          rw [heT, heC, heS]
          exact hlaw
      basis_pinned := by
        intro n ci' hf' hres
        obtain ⟨b, hcp, hqf, hlk, hval⟩ :=
          m.laws.basis_pinned n ci' ((h.keep' hk hf' (.inr hres)).symm.trans hf') hres
        refine ⟨b, hcp, fun hm => ?_,
          hlk.mono fun x cvj cnP cnF T hx => (h.keep' hk hx (.inl rfl)).symm.trans hx, hval⟩
        -- a reserved name keeps its constant
        obtain ⟨ciQ, hQ, hcQ⟩ := hqf hm
        refine ⟨ciQ, ?_, hcQ⟩
        rcases h.find quotName with ⟨h1, -⟩ | ⟨c, c₁, -, h2, -⟩
        · rw [h1] at hQ; exact nomatch hQ
        · exact (h.keep' hk h2 (.inr (by decide))).trans hQ }

/-- **The invariant across copies of statements**: a model of `env` is one of `env'`, the same
positional model, and its coverage carries over. -/
theorem EnvModel.copyStmt (m : EnvModel V env) (hcov : LfpCover m []) (h : CopiesEnv env env')
    (hk : StmtCopies env env') : ∃ m' : EnvModel V env', m'.M = m.M ∧ LfpCover m' [] := by
  obtain ⟨m', hM, hbl⟩ := m.copyStmtCore h hk
  refine ⟨m', hM, ?_⟩
  have hind : ∀ T cv caps, env'.find? T = some (.indInfo cv caps) →
      env.find? T = some (.indInfo cv caps) :=
    fun _ _ _ hf => (h.keep' hk hf (.inl rfl)).symm.trans hf
  have hlook : ∀ C n, ctorLook env'.find? C n = ctorLook env.find? C n := by
    intro C x
    simp only [ctorLook]
    rcases h.find x with ⟨g1, g2⟩ | ⟨d, d', g1, g2, hrd⟩
    · rw [g1, g2]
    · rw [g1, g2]
      show ctorEntry C d' = ctorEntry C d
      by_cases he : d' = d
      · rw [he]
      · obtain ⟨hs, -⟩ := hk x d d' g1 g2 he
        rw [ctorEntry_stmt hs, ctorEntry_stmt (hrd.isStmtKind.trans hs)]
  have hkeepD := fun {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) => h.lfp_names hk m hD
  exact {
    cover := fun n cv caps hf hn hq => by
      rw [hbl]
      exact hcov.cover n cv caps (hind _ _ _ hf) hn hq
    nodup := fun D hD => hcov.nodup D (hbl ▸ hD)
    len := fun D hD => hcov.len D (hbl ▸ hD)
    all := fun D hD mm hmm cv caps hf => by
      rw [hbl] at hD
      rw [(hkeepD hD).1 mm hmm] at hf
      exact hcov.all D hD mm hmm cv caps hf
    fresh := fun _ _ _ _ hin => absurd hin List.not_mem_nil
    own := fun D hD => by
      rw [hbl] at hD
      have hkk := hcov.wid D hD
      exact (hcov.own D hD).monoOn (hkeepD hD).1
        (fun c hc' j hj => (hkeepD hD).2 c (hkk ▸ hc') j hj)
        fun c hc' => nestContainer_congr ((hkeepD hD).1 c hc') (hlook _)
    wid := fun D hD => hcov.wid D (hbl ▸ hD) }

/-- **`NatFacts` across a copy**: the same names are stored. -/
theorem NatFacts.copies (h : CopiesEnv env env') (hN : NatFacts env) : NatFacts env' := by
  refine ⟨?_⟩
  simp only [h.isSome_eq]
  exact hN.trio

end Core

end ConLeche.Model
