module

public import ConLeche.Verify.EnvWF
import ConLeche.Kernel.Checker

public section

/-!
# `V`-free readings of the environment's guards

The literal-support guards `natLitSupported` / `strLitSupported` are
`Bool`s the kernel computes from the environment; their inversion
(`_inv`) and their read-set (`_congr`) are facts about `Env.find?`
alone.

None of them mentions a valuation, so every consumer takes them from
here: this module and `ConLeche/Verify/EnvPreds.lean` are the single
home of the environment's `V`-free readings.
-/

set_option linter.unusedVariables false
set_option linter.defProp false

namespace ConLeche

/-- **A literal's constants stored are at their shapes**: what the declarations' own check says,
at the kinds the `Nat` names hold. -/
theorem natLitSupported_of_shapes {env : Env}
    (hsh : ∀ n c, env.find? n = some c → litShapeOk c = true) (hk : NatKinds env)
    (h : natLitStored env = true) :
    natLitSupported env = true := by
  simp only [natLitStored, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨c, hc⟩⟩ := h
  have sa := hsh _ _ ha
  have sb := hsh _ _ hb
  have sc := hsh _ _ hc
  simp (decide := true) only [litShapeOk, Env.find?_name ha, ↓reduceIte] at sa
  simp (decide := true) only [litShapeOk, Env.find?_name hb, ↓reduceIte] at sb
  simp (decide := true) only [litShapeOk, Env.find?_name hc, ↓reduceIte] at sc
  obtain ⟨cva, capsa, rfl⟩ := hk.1 _ ha
  obtain ⟨cvb, nPb, nFb, Tb, rfl⟩ := hk.2.1 _ hb
  obtain ⟨cvc, nPc, nFc, Tc, rfl⟩ := hk.2.2 _ hc
  simp only [natLitSupported, ha, hb, hc]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sa, sb⟩, sc⟩

theorem natLitSupported_of_stored {env : Env} (henv : EnvWF env) (hk : NatKinds env)
    (h : natLitStored env = true) : natLitSupported env = true :=
  natLitSupported_of_shapes (fun _ _ hc => henv.shapes _ (Env.find?_mem hc)) hk h

/-- Everything `natLitSupported` checked, as separate facts. -/
theorem natLitSupported_inv {env : Env} (hs : natLitSupported env = true) :
    ∃ cv caps cv0 i0 j0 T0 cv1 i1 j1 T1,
      env.find? natName = some (.indInfo cv caps) ∧
      env.find? natZeroName = some (.ctorInfo cv0 i0 j0 T0) ∧
      env.find? natSuccName = some (.ctorInfo cv1 i1 j1 T1) ∧
      cv.levelParams = [] ∧ cv0.levelParams = [] ∧ cv1.levelParams = [] ∧
      cv.type = .sort (.succ .zero) ∧ cv0.type = .const natName [] ∧
      cv1.type = .forallE (.const natName []) (.const natName []) := by
  unfold natLitSupported at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨hi, hz⟩, hsc⟩ := hs
  unfold natIndOk at hi
  split at hi
  case h_2 => simp at hi
  next cv caps heqN =>
    unfold natZeroOk at hz
    split at hz
    case h_2 => simp at hz
    next cv0 i0 j0 T0 heqZ =>
      unfold natSuccOk at hsc
      split at hsc
      case h_2 => simp at hsc
      next cv1 i1 j1 T1 heqS =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hi hz hsc
        refine ⟨cv, caps, cv0, i0, j0, T0, cv1, i1, j1, T1, heqN, heqZ, heqS,
          hi.1, hz.1, hsc.1, hi.2, hz.2, ?_⟩
        obtain ⟨-, h6⟩ := hsc
        revert h6
        split
        case h_2 => intro h; simp at h
        next c1 c2 heq =>
          intro h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [heq, h.1, h.2]

/-! ## The byte-array-literal guard (lean4#16917) -/

theorem byteLitSupported_of_shapes {env : Env}
    (hsh : ∀ n c, env.find? n = some c → litShapeOk c = true) (hk : NatKinds env)
    (h : byteLitStored env = true) :
    byteLitSupported env = true := by
  have hn : natLitStored env = true := by
    simp only [byteLitStored, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1
  have hnat := natLitSupported_of_shapes hsh hk hn
  obtain ⟨-, -, -, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := byteLitStored_iff.mp h
  have hs : ∀ {n : Name}, (env.find? n).isSome = true →
      ∃ c, env.find? n = some c ∧ litShapeOk c = true ∧ c.name = n := fun hsome => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨c, hc, hsh _ _ hc, Env.find?_name hc⟩
  obtain ⟨c₁, f₁, s₁, n₁⟩ := hs h₁
  obtain ⟨c₂, f₂, s₂, n₂⟩ := hs h₂
  obtain ⟨c₃, f₃, s₃, n₃⟩ := hs h₃
  obtain ⟨c₄, f₄, s₄, n₄⟩ := hs h₄
  obtain ⟨c₅, f₅, s₅, n₅⟩ := hs h₅
  obtain ⟨c₆, f₆, s₆, n₆⟩ := hs h₆
  obtain ⟨c₇, f₇, s₇, n₇⟩ := hs h₇
  obtain ⟨c₈, f₈, s₈, n₈⟩ := hs h₈
  obtain ⟨c₉, f₉, s₉, n₉⟩ := hs h₉
  simp (decide := true) only [litShapeOk, n₁, ↓reduceIte] at s₁
  simp (decide := true) only [litShapeOk, n₂, ↓reduceIte] at s₂
  simp (decide := true) only [litShapeOk, n₃, ↓reduceIte] at s₃
  simp (decide := true) only [litShapeOk, n₄, ↓reduceIte] at s₄
  simp (decide := true) only [litShapeOk, n₅, ↓reduceIte] at s₅
  simp (decide := true) only [litShapeOk, n₆, ↓reduceIte] at s₆
  simp (decide := true) only [litShapeOk, n₇, ↓reduceIte] at s₇
  simp (decide := true) only [litShapeOk, n₈, ↓reduceIte] at s₈
  simp (decide := true) only [litShapeOk, n₉, ↓reduceIte] at s₉
  simp only [byteLitSupported, hnat, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, s₁, s₂, s₃, s₄, s₅, s₆,
    s₇, s₈, s₉, Bool.and_self]

theorem byteLitSupported_of_stored {env : Env} (henv : EnvWF env) (hk : NatKinds env)
    (h : byteLitStored env = true) : byteLitSupported env = true :=
  byteLitSupported_of_shapes (fun _ _ hc => henv.shapes _ (Env.find?_mem hc)) hk h

theorem byteArrayTyOk_inv {ci : ConstantInfo} (h : byteArrayTyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero) := by
  simpa [byteArrayTyOk] using h

theorem uint8TyOk_inv {ci : ConstantInfo} (h : uint8TyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero) := by
  simpa [uint8TyOk] using h

theorem byteArrayMkTyOk_inv {ci : ConstantInfo} (h : byteArrayMkTyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type =
      .forallE (.app (.const arrayName [.zero]) (.const uint8Name [])) (.const byteArrayName []) := by
  simp only [byteArrayMkTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h⟩ := h
  refine ⟨h1, ?_⟩
  split at h
  · rename_i a1 us1 u1 b1 heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact heq
  · exact nomatch h

theorem uint8OfNatTyOk_inv {ci : ConstantInfo} (h : uint8OfNatTyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧
      ci.toConstantVal.type = .forallE (.const natName []) (.const uint8Name []) := by
  simp only [uint8OfNatTyOk, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h⟩ := h
  refine ⟨h1, ?_⟩
  split at h
  · rename_i c1 c2 heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact heq
  · exact nomatch h

theorem arrayTyOk_inv {ci : ConstantInfo} (h : arrayTyOk (some ci) = true) :
    ∃ p, ci.toConstantVal.levelParams = [p] ∧
      ci.toConstantVal.type = .forallE (.sort (.succ (.param p))) (.sort (.succ (.param p))) := by
  simp only [arrayTyOk] at h
  split at h
  · rename_i p heqP
    split at h
    · rename_i u1 u2 heqT
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p, heqP, heqT⟩
    · exact nomatch h
  · exact nomatch h

theorem arrayMkTyOk_inv {ci : ConstantInfo} (h : arrayMkTyOk (some ci) = true) :
    ∃ p, ci.toConstantVal.levelParams = [p] ∧
      ci.toConstantVal.type = .forallE (.sort (.succ (.param p)))
        (.forallE (.app (.const listName [.param p]) (.bvar 0))
          (.app (.const arrayName [.param p]) (.bvar 1))) := by
  simp only [arrayMkTyOk] at h
  split at h
  · rename_i p heqP
    split at h
    · rename_i u1 l1 us1 a1 us2 heqT
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      exact ⟨p, heqP, heqT⟩
    · exact nomatch h
  · exact nomatch h

theorem listTyOk_inv {ci : ConstantInfo} (h : listTyOk (some ci) = true) :
    ∃ p, ci.toConstantVal.levelParams = [p] ∧
      ci.toConstantVal.type = .forallE (.sort (.succ (.param p))) (.sort (.succ (.param p))) := by
  simp only [listTyOk] at h
  split at h
  · rename_i p heqP
    split at h
    · rename_i u1 u2 heqT
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p, heqP, heqT⟩
    · exact nomatch h
  · exact nomatch h

theorem listNilTyOk_inv {ci : ConstantInfo} (h : listNilTyOk (some ci) = true) :
    ∃ p, ci.toConstantVal.levelParams = [p] ∧
      ci.toConstantVal.type = .forallE (.sort (.succ (.param p)))
        (.app (.const listName [.param p]) (.bvar 0)) := by
  simp only [listNilTyOk] at h
  split at h
  · rename_i p heqP
    split at h
    · rename_i u1 l1 us1 heqT
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨p, heqP, heqT⟩
    · exact nomatch h
  · exact nomatch h

theorem listConsTyOk_inv {ci : ConstantInfo} (h : listConsTyOk (some ci) = true) :
    ∃ p, ci.toConstantVal.levelParams = [p] ∧
      ci.toConstantVal.type = .forallE (.sort (.succ (.param p)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const listName [.param p]) (.bvar 1))
            (.app (.const listName [.param p]) (.bvar 2)))) := by
  simp only [listConsTyOk] at h
  split at h
  · rename_i p heqP
    split at h
    · rename_i u1 l1 us1 l2 us2 heqT
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      exact ⟨p, heqP, heqT⟩
    · exact nomatch h
  · exact nomatch h

/-- Everything `byteLitSupported` checked beyond `natLitSupported`, as separate facts. -/
theorem byteLitSupported_inv {env : Env} (hs : byteLitSupported env = true) :
    natLitSupported env = true ∧
    ∃ ciB ciBM ciA ciAM ciU ciUO ciL ciN ciC,
      env.find? byteArrayName = some ciB ∧ byteArrayTyOk (some ciB) = true ∧
      env.find? byteArrayMkName = some ciBM ∧ byteArrayMkTyOk (some ciBM) = true ∧
      env.find? arrayName = some ciA ∧ arrayTyOk (some ciA) = true ∧
      env.find? arrayMkName = some ciAM ∧ arrayMkTyOk (some ciAM) = true ∧
      env.find? uint8Name = some ciU ∧ uint8TyOk (some ciU) = true ∧
      env.find? uint8OfNatName = some ciUO ∧ uint8OfNatTyOk (some ciUO) = true ∧
      env.find? listName = some ciL ∧ listTyOk (some ciL) = true ∧
      env.find? listNilName = some ciN ∧ listNilTyOk (some ciN) = true ∧
      env.find? listConsName = some ciC ∧ listConsTyOk (some ciC) = true := by
  unfold byteLitSupported at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnat, hB⟩, hBM⟩, hA⟩, hAM⟩, hU⟩, hUO⟩, hL⟩, hN⟩, hC⟩ := hs
  have get : ∀ {n : Name} {P : Option ConstantInfo → Bool}, P (env.find? n) = true →
      (∀ h : P none = true, False) → ∃ ci, env.find? n = some ci ∧ P (some ci) = true := by
    intro n P h hnone
    cases hf : env.find? n with
    | none => rw [hf] at h; exact (hnone h).elim
    | some ci => rw [hf] at h; exact ⟨ci, rfl, h⟩
  obtain ⟨ciB, f1, g1⟩ := get hB (by simp [byteArrayTyOk])
  obtain ⟨ciBM, f2, g2⟩ := get hBM (by simp [byteArrayMkTyOk])
  obtain ⟨ciA, f3, g3⟩ := get hA (by simp [arrayTyOk])
  obtain ⟨ciAM, f4, g4⟩ := get hAM (by simp [arrayMkTyOk])
  obtain ⟨ciU, f5, g5⟩ := get hU (by simp [uint8TyOk])
  obtain ⟨ciUO, f6, g6⟩ := get hUO (by simp [uint8OfNatTyOk])
  obtain ⟨ciL, f7, g7⟩ := get hL (by simp [listTyOk])
  obtain ⟨ciN, f8, g8⟩ := get hN (by simp [listNilTyOk])
  obtain ⟨ciC, f9, g9⟩ := get hC (by simp [listConsTyOk])
  exact ⟨hnat, ciB, ciBM, ciA, ciAM, ciU, ciUO, ciL, ciN, ciC, f1, g1, f2, g2, f3, g3, f4, g4,
    f5, g5, f6, g6, f7, g7, f8, g8, f9, g9⟩

/-! ## The string-literal guard (lean4#16917) -/

theorem strLitSupported_of_shapes {env : Env}
    (hsh : ∀ n c, env.find? n = some c → litShapeOk c = true) (hk : NatKinds env)
    (h : strLitStored env = true) :
    strLitSupported env = true := by
  obtain ⟨hb, hS, hO⟩ := strLitStored_iff.mp h
  have hbyte := byteLitSupported_of_shapes hsh hk hb
  obtain ⟨c₁, f₁⟩ := Option.isSome_iff_exists.mp hS
  obtain ⟨c₂, f₂⟩ := Option.isSome_iff_exists.mp hO
  have s₁ := hsh _ _ f₁
  have s₂ := hsh _ _ f₂
  simp (decide := true) only [litShapeOk, Env.find?_name f₁, ↓reduceIte] at s₁
  simp (decide := true) only [litShapeOk, Env.find?_name f₂, ↓reduceIte] at s₂
  simp only [strLitSupported, hbyte, f₁, f₂, s₁, s₂, Bool.and_self]

theorem strLitSupported_of_stored {env : Env} (henv : EnvWF env) (hk : NatKinds env)
    (h : strLitStored env = true) : strLitSupported env = true :=
  strLitSupported_of_shapes (fun _ _ hc => henv.shapes _ (Env.find?_mem hc)) hk h

theorem stringTyOk_inv {ci : ConstantInfo} (h : stringTyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero) := by
  simpa [stringTyOk] using h

theorem stringOfByteArrayTyOk_inv {ci : ConstantInfo}
    (h : stringOfByteArrayTyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type =
      .forallE (.const byteArrayName [])
        (.forallE (.app (.const byteArrayIsValidUTF8Name []) (.bvar 0)) (.const stringName [])) := by
  simpa [stringOfByteArrayTyOk] using h

theorem isValidUTF8TyOk_inv {ci : ConstantInfo} (h : isValidUTF8TyOk (some ci) = true) :
    ci.toConstantVal.levelParams = [] ∧
      ci.toConstantVal.type = .forallE (.const byteArrayName []) (.sort .zero) := by
  simpa [isValidUTF8TyOk] using h

/-- Everything `strLitSupported` checked beyond `byteLitSupported`, as separate facts. -/
theorem strLitSupported_inv {env : Env} (hs : strLitSupported env = true) :
    byteLitSupported env = true ∧
    ∃ ciS ciO, env.find? stringName = some ciS ∧ stringTyOk (some ciS) = true ∧
      env.find? stringOfByteArrayName = some ciO ∧ stringOfByteArrayTyOk (some ciO) = true := by
  unfold strLitSupported at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨hb, hS⟩, hO⟩ := hs
  cases f₁ : env.find? stringName with
  | none => rw [f₁] at hS; exact nomatch hS
  | some ciS =>
    cases f₂ : env.find? stringOfByteArrayName with
    | none => rw [f₂] at hO; exact nomatch hO
    | some ciO =>
      rw [f₁] at hS; rw [f₂] at hO
      exact ⟨hb, ciS, ciO, rfl, hS, rfl, hO⟩

/-- A stored constant's shape test reads a stored constant. -/
theorem isSome_of_tyOk {env : Env} {n : Name} {P : Option ConstantInfo → Bool}
    (hP : P none = false) (h : P (env.find? n) = true) : (env.find? n).isSome = true := by
  revert h; cases env.find? n <;> simp [hP]

/-- The byte array literal's shapes stored are its constants stored. -/
theorem byteLitStored_of_supported {env : Env} (h : byteLitSupported env = true) :
    byteLitStored env = true := by
  simp only [byteLitSupported, natLitSupported, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact byteLitStored_iff.mpr ⟨isSome_of_tyOk rfl h0, isSome_of_tyOk rfl h1,
    isSome_of_tyOk rfl h2, isSome_of_tyOk rfl h3, isSome_of_tyOk rfl h4, isSome_of_tyOk rfl h5,
    isSome_of_tyOk rfl h6, isSome_of_tyOk rfl h7, isSome_of_tyOk rfl h8, isSome_of_tyOk rfl h9,
    isSome_of_tyOk rfl h10, isSome_of_tyOk rfl h11⟩

/-- `String`'s table is a stored structure's. -/
theorem strTableOk_stored {env : Env} (h : strTableOk env = true) :
    (env.find? stringName).isSome = true := by
  cases hS : (env.find? stringName).isSome with
  | true => rfl
  | false => simp [strTableOk, Env.findProj?, Env.findTable?, hS] at h

/-- `strTableOk`, as separate facts. -/
theorem strTableOk_inv {env : Env} (h : strTableOk env = true) :
    ∃ e, env.findProj? stringName 1 = some e ∧ e.ctor = stringOfByteArrayName ∧
      e.numParams = 0 ∧ e.numFields = 2 ∧ e.levelParams = [] := by
  unfold strTableOk at h
  split at h
  · next e he =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨e, he, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact nomatch h

/-- `strTableOk`, at field 0: the same table's view. -/
theorem strTableOk_inv0 {env : Env} (h : strTableOk env = true) :
    ∃ e, env.findProj? stringName 0 = some e ∧ e.ctor = stringOfByteArrayName ∧
      e.numParams = 0 ∧ e.numFields = 2 ∧ e.levelParams = [] := by
  obtain ⟨e, he, hc, hP, hF, hl⟩ := strTableOk_inv h
  unfold Env.findProj? at he ⊢
  split at he
  · next tbl htb =>
    split at he
    · cases he
      refine ⟨tbl.entry 0, ?_, hc, hP, hF, hl⟩
      simp only [ProjTable.entry] at hF
      simp [hF]
    · exact nomatch he
  · exact nomatch he

theorem byteTableOk_inv {env : Env} (h : byteTableOk env = true) :
    ∃ e, env.findProj? byteArrayName 0 = some e ∧ e.ctor = byteArrayMkName ∧
      e.numParams = 0 ∧ e.numFields = 1 ∧ e.levelParams = [] := by
  unfold byteTableOk at h
  split at h
  · next e he =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨e, he, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact nomatch h

/-- Everything `byteArraySupported` checked beyond `natLitSupported`, as separate facts. -/
theorem byteArraySupported_inv {env : Env} (hs : byteArraySupported env = true) :
    natLitSupported env = true ∧
    ∃ ciB ciBM ciA ciAM ciU ciL ciN ciC,
      env.find? byteArrayName = some ciB ∧ byteArrayTyOk (some ciB) = true ∧
      env.find? byteArrayMkName = some ciBM ∧ byteArrayMkTyOk (some ciBM) = true ∧
      env.find? arrayName = some ciA ∧ arrayTyOk (some ciA) = true ∧
      env.find? arrayMkName = some ciAM ∧ arrayMkTyOk (some ciAM) = true ∧
      env.find? uint8Name = some ciU ∧ uint8TyOk (some ciU) = true ∧
      env.find? listName = some ciL ∧ listTyOk (some ciL) = true ∧
      env.find? listNilName = some ciN ∧ listNilTyOk (some ciN) = true ∧
      env.find? listConsName = some ciC ∧ listConsTyOk (some ciC) = true := by
  unfold byteArraySupported at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnat, hB⟩, hBM⟩, hA⟩, hAM⟩, hU⟩, hL⟩, hN⟩, hC⟩ := hs
  have get : ∀ {n : Name} {P : Option ConstantInfo → Bool}, P (env.find? n) = true →
      (∀ h : P none = true, False) → ∃ ci, env.find? n = some ci ∧ P (some ci) = true := by
    intro n P h hnone
    cases hf : env.find? n with
    | none => rw [hf] at h; exact (hnone h).elim
    | some ci => rw [hf] at h; exact ⟨ci, rfl, h⟩
  obtain ⟨ciB, f1, g1⟩ := get hB (by simp [byteArrayTyOk])
  obtain ⟨ciBM, f2, g2⟩ := get hBM (by simp [byteArrayMkTyOk])
  obtain ⟨ciA, f3, g3⟩ := get hA (by simp [arrayTyOk])
  obtain ⟨ciAM, f4, g4⟩ := get hAM (by simp [arrayMkTyOk])
  obtain ⟨ciU, f5, g5⟩ := get hU (by simp [uint8TyOk])
  obtain ⟨ciL, f7, g7⟩ := get hL (by simp [listTyOk])
  obtain ⟨ciN, f8, g8⟩ := get hN (by simp [listNilTyOk])
  obtain ⟨ciC, f9, g9⟩ := get hC (by simp [listConsTyOk])
  exact ⟨hnat, ciB, ciBM, ciA, ciAM, ciU, ciL, ciN, ciC, f1, g1, f2, g2, f3, g3, f4, g4,
    f5, g5, f7, g7, f8, g8, f9, g9⟩

/-- The byte array literal's support holds the support `ByteArray.size` reads. -/
theorem byteArraySupported_of_lit {env : Env} (hs : byteLitSupported env = true) :
    byteArraySupported env = true := by
  unfold byteLitSupported at hs
  unfold byteArraySupported
  simp only [Bool.and_eq_true] at hs ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnat, hB⟩, hBM⟩, hA⟩, hAM⟩, hU⟩, -⟩, hL⟩, hN⟩, hC⟩ := hs
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hnat, hB⟩, hBM⟩, hA⟩, hAM⟩, hU⟩, hL⟩, hN⟩, hC⟩

/-- A byte array operation's install guard, inverted. -/
theorem byteOpGuard_inv {env : Env} {c : Name} (hc : c ∈ byteOpNames)
    (h : byteOpGuard env c = true) :
    (c ≠ uint8OfNatName → byteArraySupported env = true) ∧
    (c ≠ byteArraySizeName →
      (env.find? bitVecName).isSome = true ∧ (env.find? finName).isSome = true) ∧
    (c = uint8OfNatName → natLitSupported env = true ∧ uint8TyOk (env.find? uint8Name) = true ∧
      (env.find? natModName).isSome = true) := by
  simp only [byteOpNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  unfold byteOpGuard at h
  rcases hc with rfl | rfl | rfl
  · simp +decide only [↓reduceIte] at h
    exact ⟨fun _ => h, fun h' => absurd rfl h', fun h' => absurd h' (by decide)⟩
  · simp +decide only [↓reduceIte] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨fun _ => h.1.1, fun _ => ⟨h.1.2, h.2⟩, fun h' => absurd h' (by decide)⟩
  · simp +decide only [↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hn, hu⟩, hb⟩, hf⟩, hm⟩ := h
    exact ⟨fun h' => absurd rfl h', fun _ => ⟨hb, hf⟩, fun _ => ⟨hn, hu, hm⟩⟩

/-- The table entry behind `byteFieldOk`. -/
theorem byteFieldOk_inv {env : Env} {T : Name} {nP : Nat} {body : Expr → Bool}
    (h : byteFieldOk env T nP body = true) :
    (∃ e, env.findProj? T 0 = some e ∧ e.numParams = nP ∧ e.levelParams = [] ∧
      body e.body = true) ∧
    ∃ cvT caps s, env.find? T = some (.indInfo cvT caps) ∧ formerResSort cvT.type = some s ∧
      s.isAlwaysZero = false := by
  unfold byteFieldOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · split at h1
    · next e he =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
      exact ⟨e, he, h1.1.1, h1.1.2, h1.2⟩
    · exact nomatch h1
  · unfold structTypeValued at h2
    split at h2
    · next cvT caps hf =>
      split at h2
      · next s hs => exact ⟨cvT, caps, s, hf, hs, by simpa using h2⟩
      · exact nomatch h2
    · exact nomatch h2

/-- `appOfConst`, inverted. -/
theorem appOfConst_inv {n : Name} {e : Expr} (h : appOfConst n e = true) :
    ∃ a, e = .app (.const n []) a := by
  unfold appOfConst at h
  split at h
  · next h' a => exact ⟨a, by rw [beq_iff_eq.mp h]⟩
  · exact nomatch h

/-! ## The guard, inverted -/

/-- Everything `natOpGuard` checked, as separate facts. -/
theorem natOpGuard_inv {c : Name} (h : natOpGuard env c = true) :
    natLitSupported env = true ∧
    (∀ n ∈ natOpDeps c, (env.find? n).isSome = true) ∧
    ((c = natBeqName ∨ c = natBleName ∨ c ∈ natDivModNames) →
      (∃ ciT, env.find? boolTrueName = some ciT ∧
        ciT.toConstantVal.levelParams = []) ∧
      (∃ ciF, env.find? boolFalseName = some ciF ∧
        ciF.toConstantVal.levelParams = [])) := by
  unfold natOpGuard at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hs, hdeps⟩, hbool⟩ := h
  refine ⟨hs, fun n hn => List.all_eq_true.mp hdeps n hn, ?_⟩
  · intro hc
    have hcb : (c = natBeqName || c = natBleName ||
        natDivModNames.contains c) = true := by
      rcases hc with rfl | rfl | hm
      · simp
      · simp
      · rw [List.contains_iff_mem.mpr hm, Bool.or_true]
    rw [ite_eq_left hcb] at hbool
    simp only [Bool.and_eq_true] at hbool
    obtain ⟨hT, hF⟩ := hbool
    constructor
    · revert hT
      split
      · next ciT heq =>
        intro hlp
        simp only [Bool.and_eq_true] at hlp
        exact ⟨ciT, heq, List.isEmpty_iff.mp (by simpa using hlp.1)⟩
      · intro hh; exact nomatch hh
    · revert hF
      split
      · next ciF heq =>
        intro hlp
        simp only [Bool.and_eq_true] at hlp
        exact ⟨ciF, heq, List.isEmpty_iff.mp (by simpa using hlp.1)⟩
      · intro hh; exact nomatch hh


/-- The guard's `Bool` constructors sit at the type `Bool` itself
(task #342 L8: the comparison recurrences relate two members of one
type). -/
theorem natOpGuard_boolTy {c : Name} (h : natOpGuard env c = true)
    (hc : c = natBeqName ∨ c = natBleName ∨ c ∈ natDivModNames) :
    (∃ ciT, env.find? boolTrueName = some ciT ∧
      ciT.toConstantVal.type = .const boolName []) ∧
    (∃ ciF, env.find? boolFalseName = some ciF ∧
      ciF.toConstantVal.type = .const boolName []) := by
  unfold natOpGuard at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hbool⟩ := h
  have hcb : (c = natBeqName || c = natBleName ||
      natDivModNames.contains c) = true := by
    rcases hc with rfl | rfl | hm
    · simp
    · simp
    · rw [List.contains_iff_mem.mpr hm, Bool.or_true]
  rw [ite_eq_left hcb] at hbool
  simp only [Bool.and_eq_true] at hbool
  obtain ⟨hT, hF⟩ := hbool
  constructor
  · revert hT
    split
    · next ciT heq =>
      intro hlp
      simp only [Bool.and_eq_true, beq_iff_eq] at hlp
      exact ⟨ciT, heq, hlp.2⟩
    · intro hh; exact nomatch hh
  · revert hF
    split
    · next ciF heq =>
      intro hlp
      simp only [Bool.and_eq_true, beq_iff_eq] at hlp
      exact ⟨ciF, heq, hlp.2⟩
    · intro hh; exact nomatch hh

/-! ## A stored operation's pin, unpacked

The install checks of a certified operation pin its own stored type
(`natOpStoredOk`, a definition's); its dependencies are only required
stored (`natOpGuard`).  The model's laws carry the pin for every
dependency, of whatever kind the dependency is stored as
(`natOpPinnedOk`), in the form `(natOpDeps c).all (natOpPinnedOk env)`,
and every clause of the literal bridges reads it through the inversions
below. -/

/-- Op `n` is stored, of any kind, level-monomorphically at its pinned
type: what the literal fast path needs of a name it fires on.  The fast
path fires by name, so the model reads the pin off the stored name and
not off its kind (a context may present an operation as an axiom). -/
@[expose] def natOpPinnedOk (env : Env) (n : Name) : Bool :=
  match env.find? n with
  | some ci => ci.toConstantVal.levelParams.isEmpty &&
      natOpTyPinned env n ci.toConstantVal.type
  | none => false

/-- `natOpStoredOk`, inverted. -/
theorem natOpStoredOk_inv {env : Env} {n : Name}
    (h : natOpStoredOk env n = true) :
    ∃ cv v hh, env.find? n = some (.defnInfo cv v hh) ∧
      cv.levelParams = [] ∧ natOpTyPinned env n cv.type = true := by
  unfold natOpStoredOk at h
  revert h
  split
  · next cv v hh heq =>
    intro h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨cv, v, hh, heq, h.1, h.2⟩
  · intro h; exact nomatch h

/-- `natOpPinnedOk`, inverted. -/
theorem natOpPinnedOk_inv {env : Env} {n : Name}
    (h : natOpPinnedOk env n = true) :
    ∃ ci, env.find? n = some ci ∧ ci.toConstantVal.levelParams = [] ∧
      natOpTyPinned env n ci.toConstantVal.type = true := by
  unfold natOpPinnedOk at h
  revert h
  split
  · next ci heq =>
    intro h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨ci, heq, h.1, h.2⟩
  · intro h; exact nomatch h

/-- `natOpPinnedOk` from its parts. -/
theorem natOpPinnedOk_of {env : Env} {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [])
    (hp : natOpTyPinned env n ci.toConstantVal.type = true) :
    natOpPinnedOk env n = true := by
  unfold natOpPinnedOk
  rw [hf]
  simp only [hl, List.isEmpty_nil, Bool.true_and]
  exact hp

/-- A definition's pin is a pin. -/
theorem natOpPinnedOk_of_storedOk {env : Env} {n : Name}
    (h : natOpStoredOk env n = true) : natOpPinnedOk env n = true :=
  let ⟨_, _, _, hf, hl, hp⟩ := natOpStoredOk_inv h
  natOpPinnedOk_of hf hl hp

/-- Every dependency pinned: each is stored with no level
parameters. -/
theorem natOpDepsOk_inv {env : Env} {c : Name}
    (h : (natOpDeps c).all (natOpPinnedOk env) = true) :
    ∀ n ∈ natOpDeps c, ∃ ci, env.find? n = some ci ∧
      ci.toConstantVal.levelParams = [] := fun n hn =>
  let ⟨ci, hf, hl, _⟩ := natOpPinnedOk_inv (List.all_eq_true.mp h n hn)
  ⟨ci, hf, hl⟩

/-- A name the install refuses as a certified operation's is none of
them: how the laws hold vacuously at a fresh cons that is not the
operation's own install. -/
theorem not_mem_natOpNames_of {n : Name} (h : natOpName n = false) :
    n ∉ natOpNames ∧ n ∉ natDivModNames ∧ n ∉ byteOpNames := by
  simp only [natOpName, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  exact ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at h1; exact Bool.noConfusion h1,
    fun hm => by rw [List.contains_iff_mem.mpr hm] at h2; exact Bool.noConfusion h2,
    fun hm => by rw [List.contains_iff_mem.mpr hm] at h3; exact Bool.noConfusion h3⟩

/-- A name off `natOpName` is neither of the two names certified for the old string-literal rule
(task #662). -/
theorem not_ofListGate_of {n : Name} (h : natOpName n = false) :
    n ≠ stringOfListName ∧ n ≠ charOfNatName := by
  simp only [natOpName, Bool.or_eq_false_iff] at h
  refine ⟨fun he => ?_, fun he => ?_⟩ <;> subst he <;> exact Bool.noConfusion h.2

/-- A certified operation's dependencies are certified operations. -/
theorem natOpDeps_mem {c n : Name} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames)
    (hn : n ∈ natOpDeps c) : n ∈ natOpNames ∨ n ∈ natDivModNames := by
  have h1 : ∀ c ∈ natOpNames, ∀ n ∈ natOpDeps c,
      n ∈ natOpNames ∨ n ∈ natDivModNames := by decide
  have h2 : ∀ c ∈ natDivModNames, ∀ n ∈ natOpDeps c,
      n ∈ natOpNames ∨ n ∈ natDivModNames := by decide
  rcases hc with hc | hc
  · exact h1 c hc n hn
  · exact h2 c hc n hn

/-- Every guarded operation is among its own dependencies. -/
theorem mem_natOpDeps_self {c : Name} (h : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    c ∈ natOpDeps c := by
  have h1 : ∀ c ∈ natOpNames, c ∈ natOpDeps c := by decide
  have h2 : ∀ c ∈ natDivModNames, c ∈ natOpDeps c := by decide
  rcases h with h | h
  · exact h1 c h
  · exact h2 c h

/-- A stored operation whose dependencies are pinned has its pinned
type. -/
theorem natOpTyPinned_of_deps {env : Env} {c : Name} {ci : ConstantInfo}
    (hc : c ∈ natOpNames ∨ c ∈ natDivModNames)
    (hdeps : (natOpDeps c).all (natOpPinnedOk env) = true)
    (hf : env.find? c = some ci) :
    natOpTyPinned env c ci.toConstantVal.type = true := by
  obtain ⟨ci', hf', -, hpin⟩ :=
    natOpPinnedOk_inv (List.all_eq_true.mp hdeps c (mem_natOpDeps_self hc))
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  exact hpin

end ConLeche
