module

public import ConLeche.Verify.NatOpFrag
public import ConLeche.Verify.InferLeaves
import ConLeche.Verify.EnvGuards

public section

/-!
# The certified byte array operations' recurrence fragment (task #656, V-free)

`byteOpEquations`' sides (lean4#16917's `ByteArray.size` and `ByteArray.getAsNat!`) live in a
grammar of stored constants, the operation itself, `Nat` literals, applications and the three
frame variables `x : UInt8`, `l : List UInt8`, `i : Nat`.  The install guard (`byteOpGuard`)
stores exactly the constants the grammar admits.  Every statement here mentions only `Env`,
`Expr` and the kernel's own data; the model side is `Model/ByteEqs.lean`.
-/

namespace ConLeche.Verify

variable {env : Env}

/-- The annotation of the byte recurrences' frame variable `i`: `UInt8`, `List.{0} UInt8`,
`Nat`. -/
@[expose] def byteVarTy : Nat → Expr
  | 0 => .const uint8Name []
  | 1 => .app (.const listName [.zero]) (.const uint8Name [])
  | _ => .const natName []

/-- **The byte recurrences' syntactic fragment**: spines over the operation `c` (level-free),
stored constants, `Nat` literals (their constants stored) and the three frame variables. -/
@[expose] def byteFragOk (env : Env) (c : Name) : Expr → Bool
  | .fvar i ty => decide (i < 3) && ty == byteVarTy i
  | .const n us => (decide (n = c) && us.isEmpty) || (env.find? n).isSome
  | .app f a => byteFragOk env c f && byteFragOk env c a
  | .lit (.natVal _) => natLitStored env
  | _ => false

theorem byteVarTy_closed (i : Nat) :
    (byteVarTy i).hasFvar = false ∧ (byteVarTy i).looseBVarsBounded 0 = true := by
  match i with
  | 0 | 1 | _ + 2 => exact ⟨rfl, rfl⟩

/-! ## The computation, on the literal's byte list -/

/-- A byte array literal's size is its byte list's length. -/
theorem byteArray_size_eq (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]; rfl

/-- `ByteArray.getAsNat!` on a literal reads its byte list (`0` past its end). -/
theorem byteGetAsNat_eq (b : ByteArray) (n : Nat) :
    byteGetAsNat b n = (b.data.toList.getD n 0).toNat := by
  unfold byteGetAsNat
  rw [List.getD_eq_getElem?_getD]
  split
  · next h =>
    have h' : n < b.data.toList.length := by rw [Array.length_toList]; exact h
    rw [List.getElem?_eq_getElem h', Option.getD_some]
    rfl
  · next h =>
    have h' : b.data.toList.length ≤ n := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.getElem?_eq_none h']
    rfl

/-! ## The guard grows with the environment -/

/-- The names the install guard reads: the `Nat` trio and the byte array literal's support. -/
@[expose] def byteGuardNames : List Name :=
  [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
   uint8Name, uint8OfNatName, listName, listNilName, listConsName]

/-- No byte array operation is a name the guard reads. -/
theorem not_mem_byteGuardNames {c : Name} (hc : c ∈ byteOpNames) : c ∉ byteGuardNames := by
  simp only [byteOpNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

/-- **The install guard survives every growth of the environment that keeps the stored
constants it reads.** -/
theorem byteOpGuard_mono {E E' : Env}
    (hsub : ∀ n ∈ byteGuardNames, ∀ ci, E.find? n = some ci → E'.find? n = some ci) {c : Name}
    (hg : byteOpGuard E c = true) : byteOpGuard E' c = true := by
  have key : ∀ {n : Name} {ci : ConstantInfo}, n ∈ byteGuardNames → E.find? n = some ci →
      E'.find? n = E.find? n :=
    fun {n ci} hn h => by rw [h, hsub n hn ci h]
  obtain ⟨ha, hl⟩ := byteOpGuard_inv hg
  obtain ⟨hnat, ciB, ciBM, ciA, ciAM, ciU, ciL, ciN, ciC, f1, -, f2, -, f3, -, f4, -, f5, -,
    f7, -, f8, -, f9, -⟩ := byteArraySupported_inv ha
  obtain ⟨cvN, caps, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN, hfZ, hfS, -⟩ :=
    natLitSupported_inv hnat
  unfold byteOpGuard at hg ⊢
  by_cases hc : c = byteArraySizeName
  · rw [ite_eq_left hc] at hg ⊢
    unfold byteArraySupported natLitSupported at hg ⊢
    rw [key (by simp [byteGuardNames]) hfN, key (by simp [byteGuardNames]) hfZ, key (by simp [byteGuardNames]) hfS, key (by simp [byteGuardNames]) f1, key (by simp [byteGuardNames]) f2, key (by simp [byteGuardNames]) f3, key (by simp [byteGuardNames]) f4, key (by simp [byteGuardNames]) f5, key (by simp [byteGuardNames]) f7, key (by simp [byteGuardNames]) f8,
      key (by simp [byteGuardNames]) f9]
    exact hg
  · rw [ite_eq_right hc] at hg ⊢
    obtain ⟨-, -, -, -, -, -, ciUO, -, -, -, -, -, -, -, -, -, -, -, -, -, f6, -⟩ :=
      byteLitSupported_inv (hl hc)
    unfold byteLitSupported natLitSupported at hg ⊢
    rw [key (by simp [byteGuardNames]) hfN, key (by simp [byteGuardNames]) hfZ, key (by simp [byteGuardNames]) hfS, key (by simp [byteGuardNames]) f1, key (by simp [byteGuardNames]) f2, key (by simp [byteGuardNames]) f3, key (by simp [byteGuardNames]) f4, key (by simp [byteGuardNames]) f5, key (by simp [byteGuardNames]) f6, key (by simp [byteGuardNames]) f7,
      key (by simp [byteGuardNames]) f8, key (by simp [byteGuardNames]) f9]
    exact hg

/-- `byteOpStoredOk` reads the one lookup. -/
theorem byteOpStoredOk_congr {E E' : Env} {c : Name} (h : E'.find? c = E.find? c) :
    byteOpStoredOk E' c = byteOpStoredOk E c := by
  unfold byteOpStoredOk; rw [h]

/-- The stored record behind `byteOpStoredOk`. -/
theorem byteOpStoredOk_inv {E : Env} {c : Name} (h : byteOpStoredOk E c = true) :
    ∃ cv v hint, E.find? c = some (.defnInfo cv v hint) ∧ cv.levelParams = [] ∧
      (c = byteArraySizeName →
        cv.type = .forallE (.const byteArrayName []) (.const natName [])) ∧
      (c ≠ byteArraySizeName →
        cv.type = .forallE (.const byteArrayName [])
          (.forallE (.const natName []) (.const natName []))) := by
  unfold byteOpStoredOk at h
  split at h
  · next cv v hint hf =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hl, hp⟩ := h
    unfold byteOpTyPinned at hp
    refine ⟨cv, v, hint, hf, hl, fun hc => ?_, fun hc => ?_⟩
    · rw [ite_eq_left hc] at hp; exact beq_iff_eq.mp hp
    · rw [ite_eq_right hc] at hp; exact beq_iff_eq.mp hp
  · exact nomatch h

/-- **A byte array operation's pinned type**, at whatever record holds the name (a context may
hold the operation as its statement): level-free, of the type `byteOpTyPinned` fixes. -/
@[expose] def byteOpPinnedOk (E : Env) (c : Name) : Bool :=
  match E.find? c with
  | some ci => ci.toConstantVal.levelParams.isEmpty && byteOpTyPinned c ci.toConstantVal.type
  | none => false

theorem byteOpPinnedOk_of_storedOk {E : Env} {c : Name} (h : byteOpStoredOk E c = true) :
    byteOpPinnedOk E c = true := by
  unfold byteOpStoredOk at h
  unfold byteOpPinnedOk
  split at h
  · next cv v hint hf => rw [hf]; exact h
  · exact nomatch h

/-- `byteOpPinnedOk` reads the one constant value. -/
theorem byteOpPinnedOk_congr {E E' : Env} {c : Name}
    (h : (E'.find? c).map (·.toConstantVal) = (E.find? c).map (·.toConstantVal)) :
    byteOpPinnedOk E' c = byteOpPinnedOk E c := by
  unfold byteOpPinnedOk
  cases h1 : E'.find? c <;> cases h2 : E.find? c <;> rw [h1, h2] at h <;> simp at h
  all_goals first | rfl | (dsimp only; rw [h])

/-- The stored constant behind `byteOpPinnedOk`. -/
theorem byteOpPinnedOk_inv {E : Env} {c : Name} (h : byteOpPinnedOk E c = true) :
    ∃ ci, E.find? c = some ci ∧ ci.toConstantVal.levelParams = [] ∧
      (c = byteArraySizeName →
        ci.toConstantVal.type = .forallE (.const byteArrayName []) (.const natName [])) ∧
      (c ≠ byteArraySizeName →
        ci.toConstantVal.type = .forallE (.const byteArrayName [])
          (.forallE (.const natName []) (.const natName []))) := by
  unfold byteOpPinnedOk at h
  split at h
  · next ci hf =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hl, hp⟩ := h
    unfold byteOpTyPinned at hp
    refine ⟨ci, hf, hl, fun hc => ?_, fun hc => ?_⟩
    · rw [ite_eq_left hc] at hp; exact beq_iff_eq.mp hp
    · rw [ite_eq_right hc] at hp; exact beq_iff_eq.mp hp
  · exact nomatch h

/-! ## The equations are in the fragment -/

/-- **The install guard stores what it reads.** -/
theorem byteOpReads_of_guard {c : Name} (hg : byteOpGuard env c = true) :
    ∀ n ∈ byteOpReads c, (env.find? n).isSome = true := by
  obtain ⟨ha, hl⟩ := byteOpGuard_inv hg
  obtain ⟨hnat, ciB, ciBM, ciA, ciAM, ciU, ciL, ciN, ciC, f1, -, f2, -, f3, -, f4, -, f5, -,
    f7, -, f8, -, f9, -⟩ := byteArraySupported_inv ha
  obtain ⟨cvN, caps, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN, hfZ, hfS, -⟩ :=
    natLitSupported_inv hnat
  intro n hn
  simp only [byteOpReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hn
  all_goals first
    | (simp only [hfN, hfZ, hfS, f1, f2, f3, f4, f5, f7, f8, f9, Option.isSome_some])
    | skip
  split at hn
  · exact nomatch hn
  · next hcs =>
    simp only [List.mem_singleton] at hn
    subst hn
    obtain ⟨-, -, -, -, -, -, ciUO, -, -, -, -, -, -, -, -, -, -, -, -, -, f6, -⟩ :=
      byteLitSupported_inv (hl hcs)
    simp only [f6, Option.isSome_some]

/-- The constants the byte recurrences read, stored. -/
theorem byteOpReads_stored {c : Name} (hr : ∀ n ∈ byteOpReads c, (env.find? n).isSome = true) :
    natLitStored env = true ∧ (env.find? byteArrayMkName).isSome = true ∧
    (env.find? arrayMkName).isSome = true ∧ (env.find? uint8Name).isSome = true ∧
    (env.find? listName).isSome = true ∧ (env.find? listNilName).isSome = true ∧
    (env.find? listConsName).isSome = true ∧
    (c ≠ byteArraySizeName → (env.find? uint8OfNatName).isSome = true) := by
  have g : ∀ n ∈ [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName,
      arrayMkName, uint8Name, listName, listNilName, listConsName],
      (env.find? n).isSome = true :=
    fun n hn => hr n (List.mem_append_left _ hn)
  refine ⟨by simp [natLitStored, g natName (by simp), g natZeroName (by simp),
      g natSuccName (by simp)], g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp),
    g _ (by simp), g _ (by simp), fun hc => hr _ ?_⟩
  simp [byteOpReads, hc]

/-- Both sides of every recurrence lie in the fragment. -/
theorem byteOpEquations_frag {c : Name} (hc : c ∈ byteOpNames)
    (hr : ∀ n ∈ byteOpReads c, (env.find? n).isSome = true) :
    ∀ eq ∈ byteOpEquations 0 c,
      byteFragOk env c eq.1 = true ∧ byteFragOk env c eq.2 = true := by
  obtain ⟨hnat, hBM, hAM, hU, -, hN, hC, hUO⟩ := byteOpReads_stored hr
  have hz : (env.find? natZeroName).isSome = true := by
    simp only [natLitStored, Bool.and_eq_true] at hnat; exact hnat.1.2
  have hs : (env.find? natSuccName).isSome = true := by
    simp only [natLitStored, Bool.and_eq_true] at hnat; exact hnat.2
  simp only [byteOpNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · intro eq heq
    simp +decide only [byteOpEquations, ite_true, List.mem_cons, List.not_mem_nil,
      or_false] at heq
    rcases heq with rfl | rfl <;>
      simp [byteFragOk, byteArrayOfList, byteListCons, byteListNil, byteVarTy, hBM, hAM, hU,
        hN, hC, hz, hs]
  · have hUO' := hUO (by decide)
    intro eq heq
    simp +decide only [byteOpEquations, ite_true, ite_false, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at heq
    rcases heq with (rfl | rfl) | ⟨k, -, rfl⟩ <;>
      simp [byteFragOk, byteArrayOfList, byteListCons, byteListNil, byteVarTy, hBM, hAM, hU,
        hN, hC, hz, hs, hUO', hnat]

/-- Fragment terms resolve in the environment (the head `c` must itself be stored, and the
frame variables' annotations' constants). -/
theorem constsResolve_of_byteFragOk {c : Name} (hc : (env.find? c).isSome = true)
    (hU : (env.find? uint8Name).isSome = true) (hL : (env.find? listName).isSome = true)
    (hN : (env.find? natName).isSome = true) :
    ∀ {e : Expr}, byteFragOk env c e = true → e.constsResolve env = true
  | .fvar i ty, h => by
    simp only [byteFragOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [Expr.constsResolve]
    match i with
    | 0 => simpa [byteVarTy, Expr.constsResolve] using hU
    | 1 => simp [byteVarTy, Expr.constsResolve, hU, hL]
    | _ + 2 => simpa [byteVarTy, Expr.constsResolve] using hN
  | .const n us, h => by
    simp only [byteFragOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Expr.constsResolve]
    rcases h with ⟨rfl, -⟩ | h
    · exact hc
    · exact h
  | .app f a, h => by
    simp only [byteFragOk, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_of_byteFragOk hc hU hL hN h.1,
      constsResolve_of_byteFragOk hc hU hL hN h.2⟩
  | .lit (.natVal _), h => by
    simpa [byteFragOk, natLitStored, Expr.constsResolve] using h
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .proj _ _ _, h
  | .lit (.strVal _), h | .lit (.byteArrayVal _), h => by simp [byteFragOk] at h

/-! ## The fragment's syntactic package -/

/-- **The fragment's syntactic package**: substituting the operation's own closed value into a
fragment expression leaves it inside the three-variable frame — scoped at depth `3`,
`bvar`-closed, every `fvar` leaf below `3` and annotated by `byteVarTy`. -/
theorem byteFrag_subst_syntax {c : Name} {v : Expr}
    (hvf : v.hasFvar = false) (hvb : v.looseBVarsBounded 0 = true) :
    ∀ {e : Expr}, byteFragOk env c e = true →
      Expr.WScoped 3 (Expr.substConst0 c v e) ∧
      (Expr.substConst0 c v e).looseBVarsBounded 0 = true ∧
      Expr.LeavesBounded (Expr.substConst0 c v e) ∧
      (∀ l ∈ (Expr.substConst0 c v e).fvarLeaves, l.1 < 3 ∧ l.2 = byteVarTy l.1)
  | .fvar i ty, h => by
    simp only [byteFragOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hi, rfl⟩ := h
    rw [show Expr.substConst0 c v (Expr.fvar i (byteVarTy i)) = Expr.fvar i (byteVarTy i)
      from rfl]
    have hty := byteVarTy_closed i
    refine ⟨?_, rfl, ?_, ?_⟩
    · rw [Expr.WScoped]
      exact ⟨hi, Expr.WScoped.of_not_hasFvar hty.1⟩
    · intro l hl
      rw [Expr.fvarLeaves] at hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hty.2
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hty.1] at hl'; exact nomatch hl'
    · intro l hl
      rw [Expr.fvarLeaves] at hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact ⟨hi, rfl⟩
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hty.1] at hl'; exact nomatch hl'
  | .const n us, _ => by
    rw [show Expr.substConst0 c v (Expr.const n us)
      = (if n = c ∧ us = [] then v else Expr.const n us) from rfl]
    by_cases hn : n = c ∧ us = []
    · rw [ite_eq_left hn]
      refine ⟨Expr.WScoped.mono (Nat.zero_le 3) (Expr.WScoped.of_not_hasFvar hvf), hvb,
        Expr.LeavesBounded.of_not_hasFvar hvf, ?_⟩
      intro l hl
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf] at hl
      exact nomatch hl
    · rw [ite_eq_right hn]
      refine ⟨by rw [Expr.WScoped]; trivial, rfl, ?_, ?_⟩
      · intro l hl; simp [Expr.fvarLeaves] at hl
      · intro l hl; simp [Expr.fvarLeaves] at hl
  | .app f a, h => by
    simp only [byteFragOk, Bool.and_eq_true] at h
    obtain ⟨hwf, hbf, hLf, hlf⟩ := byteFrag_subst_syntax hvf hvb h.1
    obtain ⟨hwa, hba, hLa, hla⟩ := byteFrag_subst_syntax hvf hvb h.2
    rw [show Expr.substConst0 c v (Expr.app f a)
      = Expr.app (Expr.substConst0 c v f) (Expr.substConst0 c v a) from rfl]
    refine ⟨by rw [Expr.WScoped]; exact ⟨hwf, hwa⟩, ?_, ?_, ?_⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hbf, hba⟩
    · intro l hl
      rw [Expr.fvarLeaves] at hl
      rcases List.mem_append.mp hl with h' | h'
      · exact hLf l h'
      · exact hLa l h'
    · intro l hl
      rw [Expr.fvarLeaves] at hl
      rcases List.mem_append.mp hl with h' | h'
      · exact hlf l h'
      · exact hla l h'
  | .lit (.natVal n), _ => by
    rw [show Expr.substConst0 c v (Expr.lit (.natVal n)) = Expr.lit (.natVal n) from rfl]
    refine ⟨by rw [Expr.WScoped]; trivial, rfl, ?_, ?_⟩
    · intro l hl; simp [Expr.fvarLeaves] at hl
    · intro l hl; simp [Expr.fvarLeaves] at hl
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .proj _ _ _, h
  | .lit (.strVal _), h | .lit (.byteArrayVal _), h => by simp [byteFragOk] at h

end ConLeche.Verify
