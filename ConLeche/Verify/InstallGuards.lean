module

public import ConLeche.Verify.EnvPreds
public import ConLeche.Verify.EnvGuards
import ConLeche.Verify.EnvPreds

public section

/-!
# The install transport core: guards and tables across an extension

The environment-extension transports that are `V`-free (task #148).

Contents: the literal-guard monotonicity family
(`natLitSupported_cons`, `strLitSupported_cons`, `natOpGuard_cons`) and
the projection-table transport (`findProj?_cons_of_base_none`,
`ProjOkT.cons`, `ProjOkT.pushTable`).
-/

set_option linter.unusedVariables false

namespace ConLeche.Verify

/-! ## The guards are monotone, not merely congruent

A guard's transport across a cons needs the new constant's name to
differ from each slot's.  At an install those distinctness facts have
to come from somewhere, and there is a cheaper source than freshness
plus a case analysis: **the guard itself**.  A
guard that holds has already found every slot it reads, so each slot is
`isSome` in the *small* environment, and freshness then supplies the
distinctness for free.

The resulting monotonicity lemmas take a single hypothesis
(`litGuardsMono_cons` packs them for the fold's harvests). -/

/-- The `Nat`-literal guard is monotone under a fresh install. -/
theorem natLitSupported_cons {env : Env} {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none) (h : natLitSupported env = true) :
    natLitSupported ⟨c₀ :: env.consts, env.tables⟩ = true := by
  simp only [natLitSupported, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have i1 : (env.find? natName).isSome = true := by
    revert h1; cases env.find? natName <;> simp [natIndOk]
  have i2 : (env.find? natZeroName).isSome = true := by
    revert h2; cases env.find? natZeroName <;> simp [natZeroOk]
  have i3 : (env.find? natSuccName).isSome = true := by
    revert h3; cases env.find? natSuccName <;> simp [natSuccOk]
  rw [Env.find?_cons_of_isSome hfresh i1, Env.find?_cons_of_isSome hfresh i2,
    Env.find?_cons_of_isSome hfresh i3]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- A stored constant's shape test is kept by a fresh install. -/
theorem tyOk_cons {env : Env} {c₀ : ConstantInfo} {n : Name} {P : Option ConstantInfo → Bool}
    (hfresh : env.find? c₀.name = none) (hnone : P none = false) (h : P (env.find? n) = true) :
    P (Env.find? ⟨c₀ :: env.consts, env.tables⟩ n) = true := by
  have i : (env.find? n).isSome = true := by
    revert h; cases env.find? n <;> simp [hnone]
  rw [Env.find?_cons_of_isSome hfresh i]; exact h

/-- The byte-array-literal guard is monotone under a fresh install. -/
theorem byteLitSupported_cons {env : Env} {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none) (h : byteLitSupported env = true) :
    byteLitSupported ⟨c₀ :: env.consts, env.tables⟩ = true := by
  simp only [byteLitSupported, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨natLitSupported_cons hfresh h0, tyOk_cons hfresh rfl h1⟩,
    tyOk_cons hfresh rfl h2⟩, tyOk_cons hfresh rfl h3⟩, tyOk_cons hfresh rfl h4⟩,
    tyOk_cons hfresh rfl h5⟩, tyOk_cons hfresh rfl h6⟩, tyOk_cons hfresh rfl h7⟩,
    tyOk_cons hfresh rfl h8⟩, tyOk_cons hfresh rfl h9⟩

/-- The `String`-literal guard is monotone under a fresh install. -/
theorem strLitSupported_cons {env : Env} {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none) (h : strLitSupported env = true) :
    strLitSupported ⟨c₀ :: env.consts, env.tables⟩ = true := by
  simp only [strLitSupported, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  exact ⟨⟨byteLitSupported_cons hfresh h0, tyOk_cons hfresh rfl h1⟩, tyOk_cons hfresh rfl h2⟩

/-- The `Nat`-operation guard is monotone under a fresh install. -/
theorem natOpGuard_cons {env : Env} {c₀ : ConstantInfo} {c : Name}
    (hfresh : env.find? c₀.name = none) (h : natOpGuard env c = true) :
    natOpGuard ⟨c₀ :: env.consts, env.tables⟩ c = true := by
  simp only [natOpGuard, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h0, hdeps⟩, hbool⟩ := h
  refine ⟨⟨natLitSupported_cons hfresh h0, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hdeps ⊢
    intro n hn
    have hn' := hdeps n hn
    have i : (env.find? n).isSome = true := by
      revert hn'; cases env.find? n <;> simp
    rw [Env.find?_cons_of_isSome hfresh i]
    exact hn'
  · split at hbool
    · next hc =>
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true] at hbool ⊢
      obtain ⟨hT, hF⟩ := hbool
      have iT : (env.find? boolTrueName).isSome = true := by
        revert hT; cases env.find? boolTrueName <;> simp
      have iF : (env.find? boolFalseName).isSome = true := by
        revert hF; cases env.find? boolFalseName <;> simp
      rw [Env.find?_cons_of_isSome hfresh iT,
        Env.find?_cons_of_isSome hfresh iF]
      exact ⟨hT, hF⟩
    · next hc => rw [ite_eq_right hc]


/-- A pinned operation codomain survives any environment change that keeps
the stored `Bool` entry's constant value. -/
theorem natOpCod_of_find {env env' : Env} {c : Name} {e : Expr}
    (hb : ∀ ci, env.find? boolName = some ci →
      ∃ ci', env'.find? boolName = some ci' ∧ ci'.toConstantVal = ci.toConstantVal)
    (h : natOpCod env c e = true) : natOpCod env' c e = true := by
  unfold natOpCod at h ⊢
  split at h
  · next hc =>
    rw [ite_eq_left hc]
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    revert h2
    cases hf : env.find? boolName with
    | none => intro h2; exact absurd h2 (by simp)
    | some ci =>
      intro h2
      obtain ⟨ci', hf', hcv⟩ := hb ci hf
      rw [hf']; dsimp only; rw [hcv]; exact h2
  · next hc => rw [ite_eq_right hc]; exact h

/-- A pinned operation type survives any environment change that keeps
the stored `Bool` entry's constant value. -/
theorem natOpTyPinned_of_find {env env' : Env} {c : Name} {ty : Expr}
    (hb : ∀ ci, env.find? boolName = some ci →
      ∃ ci', env'.find? boolName = some ci' ∧ ci'.toConstantVal = ci.toConstantVal)
    (h : natOpTyPinned env c ty = true) : natOpTyPinned env' c ty = true := by
  unfold natOpTyPinned at h ⊢
  split at h
  · next hc =>
    rw [ite_eq_left hc]
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, natOpCod_of_find hb h.2⟩
    · exact nomatch h
  · next hc =>
    rw [ite_eq_right hc]
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, natOpCod_of_find hb h.2⟩
    · exact nomatch h

/-- A stored operation's pin survives any environment change that keeps
its stored constant value and the stored `Bool` entry's. -/
theorem natOpPinnedOk_of_find {env env' : Env} {n : Name}
    (hb : ∀ ci, env.find? boolName = some ci →
      ∃ ci', env'.find? boolName = some ci' ∧ ci'.toConstantVal = ci.toConstantVal)
    (hn : ∀ ci, env.find? n = some ci →
      ∃ ci', env'.find? n = some ci' ∧ ci'.toConstantVal = ci.toConstantVal)
    (h : natOpPinnedOk env n = true) : natOpPinnedOk env' n = true := by
  obtain ⟨ci, hf, hl, hp⟩ := natOpPinnedOk_inv h
  obtain ⟨ci', hf', hcv⟩ := hn ci hf
  exact natOpPinnedOk_of hf' (by rw [hcv]; exact hl)
    (by rw [hcv]; exact natOpTyPinned_of_find hb hp)

/-- Every dependency's pin, across any environment change that keeps
the dependencies' and the `Bool` entry's stored constant values. -/
theorem natOpDepsOk_of_find {env env' : Env} {c : Name}
    (hb : ∀ ci, env.find? boolName = some ci →
      ∃ ci', env'.find? boolName = some ci' ∧ ci'.toConstantVal = ci.toConstantVal)
    (hn : ∀ n ∈ natOpDeps c, ∀ ci, env.find? n = some ci →
      ∃ ci', env'.find? n = some ci' ∧ ci'.toConstantVal = ci.toConstantVal)
    (h : (natOpDeps c).all (natOpPinnedOk env) = true) :
    (natOpDeps c).all (natOpPinnedOk env') = true :=
  List.all_eq_true.mpr fun n hm =>
    natOpPinnedOk_of_find hb (hn n hm) (List.all_eq_true.mp h n hm)

/-- A stored constant survives a fresh install, unchanged. -/
theorem find?_cons_keep {env : Env} {c₀ : ConstantInfo} {n : Name}
    (hfresh : env.find? c₀.name = none) :
    ∀ ci, env.find? n = some ci →
      ∃ ci', Env.find? ⟨c₀ :: env.consts, env.tables⟩ n = some ci' ∧
        ci'.toConstantVal = ci.toConstantVal := fun ci hf =>
  ⟨ci, by rw [Env.find?_cons_of_isSome hfresh (by rw [hf]; rfl)]; exact hf, rfl⟩

/-- A stored operation's pin is monotone under a fresh install. -/
theorem natOpPinnedOk_cons {env : Env} {c₀ : ConstantInfo} {n : Name}
    (hfresh : env.find? c₀.name = none) (h : natOpPinnedOk env n = true) :
    natOpPinnedOk ⟨c₀ :: env.consts, env.tables⟩ n = true :=
  natOpPinnedOk_of_find (find?_cons_keep hfresh) (find?_cons_keep hfresh) h

/-- Every dependency's pin, monotone under a fresh install. -/
theorem natOpDepsOk_cons {env : Env} {c₀ : ConstantInfo} {c : Name}
    (hfresh : env.find? c₀.name = none)
    (h : (natOpDeps c).all (natOpPinnedOk env) = true) :
    (natOpDeps c).all (natOpPinnedOk ⟨c₀ :: env.consts, env.tables⟩) = true :=
  List.all_eq_true.mpr fun n hn => natOpPinnedOk_cons hfresh (List.all_eq_true.mp h n hn)

/-! ## The projection-table transport

The head case is a hypothesis (the install must establish its own
constant's law), and everything else transports. -/

/-- The projection-table discipline survives a fresh constant's
install: the stored tables stay (`EnvWF.findTable?_cons`) and so does
their head data. -/
theorem ProjOkT.cons {env : Env} {c₀ : ConstantInfo} (h : ProjOkT env) (hwf : EnvWF env)
    (hfresh : env.find? c₀.name = none) :
    ProjOkT ⟨c₀ :: env.consts, env.tables⟩ := by
  have hkeep : ∀ (n : Name) (ci : ConstantInfo),
      (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) →
      env.find? n = some ci → (⟨c₀ :: env.consts, env.tables⟩ : Env).find? n = some ci := by
    intro n ci _ hf
    rw [Env.find?_cons_of_isSome hfresh (by rw [hf]; rfl)]; exact hf
  intro T tbl hf
  rw [hwf.findTable?_cons hfresh] at hf
  exact TableHead.mono hkeep (h T tbl hf)

/-- **The projection-table discipline survives a table's install**
(task #362): the new table supplies its own head data, the others keep
theirs (a table install leaves the constants alone). -/
theorem ProjOkT.pushTable {env : Env} {t : ProjTable} (h : ProjOkT env)
    (hhead : TableHead env t) :
    ProjOkT ⟨env.consts, t :: env.tables⟩ := by
  intro T tbl hf
  rw [Env.findTable?_pushTable] at hf
  split at hf
  · cases hf
    exact hhead
  · exact h T tbl hf

end ConLeche.Verify
