module

public import ConLeche.Model.Modular.Read
import ConLeche.Model.ProofLeaves
public import ConLeche.Verify.Cached.PushChain

public section

/-!
# Model-free facts behind agreement by proof

The invariant behind agreement by proof irrelevance is `Model.ProofLeaves`
(`Model/ProofLeaves.lean`): every model stores a theorem's type as a truth value and every proof
as the point.  This file holds what the modular tier reads of the records and the lookups around
it: which records install a definition, theorem or axiom (`stmt_of_record`, `thm_of_record`), a
step's lookups of the earlier names (`pushChain_find_old`), and names read by a term
(`Expr.constsResolve_of_readNames`).
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Cached

/-! ## Lookups in a filtered environment, resolution by names -/

theorem find?_filter_name {l : List ConstantInfo} {t : List ProjTable} {q : Name → Bool}
    {n : Name} :
    (⟨l.filter fun c => q c.toConstantVal.name, []⟩ : Env).find? n =
      if q n = true then (⟨l, t⟩ : Env).find? n else none := by
  induction l with
  | nil => split <;> rfl
  | cons c l ih =>
    have e1 : ∀ (cs : List ConstantInfo) (ts : List ProjTable),
        (⟨cs, ts⟩ : Env).find? n = cs.find? (·.name == n) := fun _ _ => rfl
    rw [e1] at ih ⊢
    rw [e1, List.filter_cons]
    by_cases hc : c.name = n
    · have hc' : c.toConstantVal.name = n := hc
      by_cases hq : q n = true
      · simp [hc', hq, hc]
      · have hqf : q c.toConstantVal.name = false := by rw [hc']; simpa using hq
        rw [ite_eq_right hq] at ih ⊢
        simpa [hqf] using ih
    · have hc' : (c.name == n) = false := by simpa using hc
      split <;> simp only [List.find?_cons, hc'] <;> exact ih

theorem find?_isSome_of_mem' {E : Env} {ci : ConstantInfo} (h : ci ∈ E.consts) :
    (E.find? ci.name).isSome = true := by
  unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, h, by simp⟩

/-- **A term resolves where its names are stored.** -/
theorem Expr.constsResolve_of_readNames {R : Env} :
    ∀ {e : Expr}, (∀ c ∈ e.readNames, (R.find? c).isSome = true) → e.constsResolve R = true := by
  intro e
  induction e with
  | lit l => cases l <;> intro h <;> simp_all [Expr.readNames, ConLeche.Expr.constsResolve,
    ConLeche.strLitStored, ConLeche.byteLitStored, ConLeche.natLitStored]
  | _ => intro h; simp_all [Expr.readNames, ConLeche.Expr.constsResolve]

/-- **A term's names are stored where it resolves.** -/
theorem Expr.readNames_of_constsResolve {R : Env} :
    ∀ {e : Expr}, e.constsResolve R = true → ∀ c ∈ e.readNames, (R.find? c).isSome = true := by
  intro e
  induction e with
  | lit l => cases l <;> intro h c hc <;>
      simp_all [Expr.readNames, ConLeche.Expr.constsResolve, ConLeche.strLitStored,
        ConLeche.byteLitStored, ConLeche.natLitStored] <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;>
      simp_all
  | _ => intro h c hc; simp_all [Expr.readNames, ConLeche.Expr.constsResolve] <;> grind

/-! ## A step from an environment -/

theorem pushChain_find_old {env : Env} {fe : FEnv} (h : PushChain env fe) {x : Name}
    (hx : (env.find? x).isSome = true) : fe.env.find? x = env.find? x := by
  obtain ⟨-, ⟨new, hc, -, hfr⟩, -, -⟩ := h
  unfold Env.find? at *
  rw [hc, List.find?_append]
  have : new.find? (·.name == x) = none := by
    rw [List.find?_eq_none]
    intro c hcm he
    have hcx : c.name = x := by simpa using he
    have := hfr c hcm
    rw [hcx] at this
    rw [this] at hx
    exact nomatch hx
  rw [this]; rfl

theorem pushChain_table_old {env : Env} {fe : FEnv} (h : PushChain env fe) {x : Name}
    (hx : (env.find? x).isSome = true) : fe.env.findTable? x = env.findTable? x := by
  have hf := pushChain_find_old h hx
  obtain ⟨-, -, -, ⟨newQ, hq, hfr⟩⟩ := h
  unfold Env.findTable?
  rw [hf]
  simp only [hx, ↓reduceIte]
  rw [hq, List.find?_append]
  have : newQ.find? (·.structName == x) = none := by
    rw [List.find?_eq_none]
    intro t ht he
    have htx : t.structName = x := by simpa using he
    have := hfr t ht
    rw [htx] at this
    rw [this] at hx
    exact nomatch hx
  rw [this]; rfl

theorem atLps_stmtKind (ci : ConstantInfo) (ps : List Name) :
    (ci.atLps ps).isStmtKind = ci.isStmtKind := by
  cases ci <;> rfl

/-- An inductive or quotient record installs no definition, theorem or axiom off the quotient's
`Quot.sound`. -/
theorem stmt_of_record {d : Declaration} {ci : ConstantInfo} (hci : ci ∈ declConstants d)
    (hk : ci.isStmtKind = true) (hq : ci.name ≠ quotSoundName) :
    (∃ cv v h, d = .defnDecl cv v h ∧ ci = .defnInfo cv v h) ∨
      (∃ cv v, d = .thmDecl cv v ∧ ci = .thmInfo cv) ∨
      (∃ cv v, d = .opaqueDecl cv v ∧ ci = .axiomInfo cv) ∨
      (∃ cv, d = .axiomDecl cv ∧ cv.name ≠ sorryAxName ∧ ci = .axiomInfo cv) := by
  cases d with
  | defnDecl cv v h => exact .inl ⟨cv, v, h, rfl, List.mem_singleton.mp hci⟩
  | thmDecl cv v => exact .inr (.inl ⟨cv, v, rfl, List.mem_singleton.mp hci⟩)
  | opaqueDecl cv v => exact .inr (.inr (.inl ⟨cv, v, rfl, List.mem_singleton.mp hci⟩))
  | axiomDecl cv =>
    simp only [declConstants] at hci
    by_cases hs : cv.name = quotSoundName
    · simp only [hs, ↓reduceIte, List.mem_singleton] at hci
      subst hci
      exact absurd (by rw [quotAt_name]; rfl) hq
    · simp only [hs, ↓reduceIte] at hci
      by_cases hy : cv.name = sorryAxName
      · simp only [hy, ↓reduceIte] at hci; exact absurd hci List.not_mem_nil
      · simp only [hy, ↓reduceIte, List.mem_singleton] at hci
        exact .inr (.inr (.inr ⟨cv, rfl, hy, hci⟩))
  | quotDecl k cv =>
    simp only [declConstants, List.mem_singleton] at hci
    subst hci
    exfalso
    cases k <;> first
      | exact absurd (by rw [quotAt_name]; rfl) hq
      | (unfold quotAt at hk; rw [atLps_stmtKind] at hk; revert hk
         generalize quotLifted _ cv = b; cases b <;> decide)
  | indDecl block nP =>
    exfalso
    simp only [declConstants] at hci
    split at hci
    · next p _ =>
      unfold blockConstants blockFormers blockCtors at hci
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hci
      rcases hci with (⟨_, -, rfl⟩ | ⟨_, -, _, -, rfl⟩) | hr
      · exact nomatch hk
      · exact nomatch hk
      · have : ∀ rs, ∀ c ∈ blockRecs p rs, c.isStmtKind = false := by
          intro rs
          induction rs with
          | nil => exact fun _ h => nomatch h
          | cons r rs ih =>
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · rfl
            · exact ih c hc
        rw [this _ _ hr] at hk; exact nomatch hk
    · exact absurd hci List.not_mem_nil

/-- **A theorem a record installs is the theorem record's.** -/
theorem thm_of_record {d : Declaration} {cv : ConstantVal}
    (hci : ConstantInfo.thmInfo cv ∈ declConstants d) : ∃ v, d = .thmDecl cv v := by
  have hq : ∀ k cv', quotAt k cv' ≠ .thmInfo cv := fun k cv' h => by
    unfold quotAt at h
    generalize quotLifted k cv' = b at h
    cases b <;> cases k <;> cases h
  cases d with
  | defnDecl _ _ _ => cases List.mem_singleton.mp hci
  | thmDecl cv' v => cases List.mem_singleton.mp hci; exact ⟨v, rfl⟩
  | opaqueDecl _ _ => cases List.mem_singleton.mp hci
  | axiomDecl cv' =>
    simp only [declConstants] at hci
    split at hci
    · exact absurd (List.mem_singleton.mp hci).symm (hq _ _)
    · split at hci
      · exact absurd hci List.not_mem_nil
      · cases List.mem_singleton.mp hci
  | quotDecl k cv' =>
    simp only [declConstants, List.mem_singleton] at hci
    exact absurd hci.symm (hq _ _)
  | indDecl block nP => exact nomatch stmtKind_of_ind hci

end ConLeche.Model.Modular
