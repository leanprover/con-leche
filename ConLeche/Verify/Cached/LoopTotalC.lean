module

public import ConLeche.Verify.Cached.Grind
public import ConLeche.Verify.Cached.LoopOutC
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Cached.LoopMakeC
import Std.Data.HashMap.Lemmas

public section

/-!
# The loops' state functions answer

What the loops of `whnf` do besides evaluating: their memos, the way in and out, and the making of
specialised recursors.  None of it fails (`Ans`).  The one failure written there, a number that is no
specialised recursor's, needs the two indices to be right (`IxOK`).
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

/-- The computation answers from `s`. -/
@[expose] def Ans {α : Type} (x : CheckCM α) (s : CState) : Prop := ∃ a s', x s = .ok (a, s')

theorem Ans.pure {α : Type} (a : α) (s : CState) : Ans (Pure.pure a : CheckCM α) s := ⟨a, s, rfl⟩

theorem Ans.bind {α β : Type} {x : CheckCM α} {f : α → CheckCM β} {s : CState} (h : Ans x s)
    (hf : ∀ a s₁, x s = .ok (a, s₁) → Ans (f a) s₁) : Ans (x >>= f) s := by
  obtain ⟨a, s₁, h⟩ := h
  obtain ⟨b, s₂, h'⟩ := hf a s₁ h
  exact ⟨b, s₂, run_bind.mpr ⟨a, s₁, h, h'⟩⟩

/-- A part whose answer is known. -/
theorem Ans.step {α β : Type} {x : CheckCM α} {f : α → CheckCM β} {s s₁ : CState} {a : α}
    (h : x s = .ok (a, s₁)) (hf : Ans (f a) s₁) : Ans (x >>= f) s := by
  obtain ⟨b, s₂, h'⟩ := hf
  exact ⟨b, s₂, run_bind.mpr ⟨a, s₁, h, h'⟩⟩

theorem Ans.of_total {α : Type} {s₀ : CState} {c : CheckCM α} {Q : α → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly True⦄) : Ans c s₀ := by
  obtain ⟨a, s', h, -⟩ := triple_total_iff_run.mp h; exact ⟨a, s', h⟩

theorem Ans.of_triple {α : Type} {s₀ : CState} {c : CheckCM α} {Q : α → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊥⦄) : Ans c s₀ := by
  obtain ⟨a, s', h, -⟩ := triple_bot_iff_run.mp h; exact ⟨a, s', h⟩

/-! ## The memos, and the way in and out -/

theorem modifyLoops_ans (f : LoopState → LoopState) (s : CState) : Ans (modifyLoops f) s := ⟨_, _, rfl⟩

theorem hasSpecsAtM_ans (at' : CoreAt) (s : CState) : Ans (hasSpecsAtM at') s := by
  cases at' <;> exact ⟨_, _, rfl⟩

theorem hasSpecsAtM_loops_eq (s : CState) : hasSpecsAtM .loops s = .ok (!s.loops.specs.isEmpty, s) := rfl

theorem storeChainI_ans (at' : CoreAt) (pend pendC : List Expr) (v : Expr) (s : CState) :
    Ans (storeChainI at' pend pendC v) s := by
  unfold storeChainI
  split
  · exact .pure _ _
  · exact (hasSpecsAtM_ans at' s).bind fun b s₁ _ => by
      cases b
      · exact ⟨_, _, rfl⟩
      · rw [ite_eq_left rfl]; exact modifyLoops_ans _ _

theorem whnfCoreLookupI_eq (at' : CoreAt) (e : Expr) (s : CState) :
    ∃ o, whnfCoreLookupI at' e s = .ok (o, s) := by
  unfold whnfCoreLookupI
  simp only [run_get_bind]
  split
  · exact ⟨_, rfl⟩
  · split
    · split
      · exact ⟨_, rfl⟩
      · cases s.loops.coreC[e]? <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem lookupInM_eq (e : Expr) (s : CState) : ∃ o, lookupInM e s = .ok (o, s) := by
  unfold lookupInM
  simp only [run_get_bind]
  split
  · exact ⟨_, rfl⟩
  · cases s.loops.whnfC[e]? <;> exact ⟨_, rfl⟩

theorem storeInM_ans (e r : Expr) (s : CState) : Ans (storeInM e r) s := ⟨_, _, rfl⟩

theorem specHeadM_ans (e : Expr) (s : CState) : Ans (specHeadM e) s := by
  unfold specHeadM
  split
  · refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
    split <;> exact .pure _ _
  · exact .pure _ _

theorem knownAsM_eq (e : Expr) (s : CState) : ∃ o, knownAsM e s = .ok (o, s) := by
  unfold knownAsM
  split <;> exact ⟨_, rfl⟩

theorem markHypsM_ans (c cj : Name) (e : Expr) (s : CState) : Ans (markHypsM c cj e) s := by
  unfold markHypsM
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  rotate_left
  · exact .pure _ _
  have key : ∀ (e : Expr) (s : CState), Ans (markHypsGo c cj e) s := by
    intro e
    induction e with
    | app f a ihf _ =>
      intro s
      refine Ans.bind ?_ fun _ s₁ _ => ihf s₁
      unfold markHypM
      split
      · split
        · exact modifyLoops_ans _ _
        · exact .pure _ _
      · exact .pure _ _
    | _ => intro s; exact .pure _ _
  exact key e s

/-- Unfolding changes the two memos of it alone. -/
theorem unspecM_only (e : Expr) (s : CState) : ∃ r s', unspecM e s = .ok (r, s') ∧ OutOnly s s' := by
  unfold unspecM
  by_cases h : s.loops.specs.isEmpty = true
  · refine ⟨e, s, ?_, _, _, rfl⟩
    refine run_get_bind.mpr ?_
    simp only [h, ↓reduceIte]; rfl
  · have hm : ∀ p : Option Expr × Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr,
        p = (unspecGo s.loops.specs e []).run (s.loops.outC, s.loops.inC) →
        unspecM e s = .ok (p.1.getD e, { s with loops := { s.loops with outC := p.2.1, inC := p.2.2 } }) := by
      rintro _ rfl
      unfold unspecM
      refine run_get_bind.mpr ?_
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rfl
    unfold unspecM at hm
    exact ⟨_, _, hm _ rfl, _, _, rfl⟩

theorem unspecM_ans (e : Expr) (s : CState) : Ans (unspecM e) s := by
  obtain ⟨r, s', h, -⟩ := unspecM_only e s; exact ⟨r, s', h⟩

theorem enterLoopM_ans (e : Expr) (s : CState) : Ans (enterLoopM e) s := ⟨_, _, rfl⟩

variable {cfg : CoreConfig} {lim : Nat} {eager : Bool} {env : Env}

/-- **In a body.** -/
theorem inBodyM_ans {α : Type} {v : Option Nat} {x : CheckCM α} {s : CState}
    (hs : CSOK cfg eager env s)
    (h : ∀ s₁, CSOK cfg eager env s₁ → s₁.loops.specs = s.loops.specs → s₁.loops.natVar = v →
      Ans x s₁) : Ans (inBodyM v x) s := by
  unfold inBodyM
  refine Ans.step (s₁ := { s with loops := { s.loops with openCoreC := {}, openWhnfC := {}, natVar := v } })
    (a := (s.loops.openCoreC, s.loops.openWhnfC, s.loops.natVar)) rfl ?_
  refine (h { s with loops := { s.loops with openCoreC := {}, openWhnfC := {}, natVar := v } } ?_ rfl
    rfl).bind fun r s₁ _ => ⟨_, _, rfl⟩
  have hl := hs.loops
  exact hs.setLoops { hl with openCoreC := by simp, openWhnfC := by simp }

/-- **Outside the loop**, from every state that is right. -/
theorem outsideM_ans {α : Type} {x : CheckCM α} {s : CState} (hs : CSOK cfg eager env s)
    (h : ∀ s₁, CSOK cfg eager env s₁ → Ans x s₁) : Ans (outsideM x) s :=
  inBodyM_ans hs fun s₁ hs₁ _ _ => h s₁ hs₁

/-! ## Making a specialised recursor -/

/-- The two indices name specialised recursors. -/
structure IxOK (l : LoopState) : Prop where
  spec : ∀ (e : Expr) (k i : Nat), l.specIx[(e, k)]? = some i → i < l.specs.size
  proj : ∀ (i : Nat) (sn : Name) (j i' : Nat), l.projIx[(i, sn, j)]? = some i' → i' < l.specs.size

theorem LoopOK.ix {l : LoopState} (h : LoopOK cfg eager env l) : IxOK l where
  spec e k i hi := by
    obtain ⟨sr, h, -⟩ := h.specIx e k i hi
    exact (Array.getElem?_eq_some_iff.mp h).1
  proj i sn j i' hi := by
    obtain ⟨sr, -, -, h⟩ := h.projIx i sn j i' hi
    exact (Array.getElem?_eq_some_iff.mp h).1

/-- The computation answers, with right indices and no fewer recursors. -/
@[expose] def AnsIx {α : Type} (x : CheckCM α) (s : CState) (P : α → CState → Prop) : Prop :=
  ∃ a s', x s = .ok (a, s') ∧ IxOK s'.loops ∧ s.loops.specs.size ≤ s'.loops.specs.size ∧ P a s'

theorem AnsIx.ans {α : Type} {x : CheckCM α} {s : CState} {P : α → CState → Prop} (h : AnsIx x s P) :
    Ans x s := by obtain ⟨a, s', h, -⟩ := h; exact ⟨a, s', h⟩

theorem AnsIx.pure {α : Type} {a : α} {s : CState} {P : α → CState → Prop} (hs : IxOK s.loops) (h : P a s) :
    AnsIx (Pure.pure a : CheckCM α) s P := ⟨a, s, rfl, hs, Nat.le_refl _, h⟩

theorem AnsIx.bind {α β : Type} {x : CheckCM α} {f : α → CheckCM β} {s : CState} {P : α → CState → Prop}
    {Q : β → CState → Prop} (h : AnsIx x s P)
    (hf : ∀ a s₁, IxOK s₁.loops → s.loops.specs.size ≤ s₁.loops.specs.size → P a s₁ → AnsIx (f a) s₁ Q) :
    AnsIx (x >>= f) s Q := by
  obtain ⟨a, s₁, h, h₁, h₂, h₃⟩ := h
  obtain ⟨b, s₂, h', h₄, h₅, h₆⟩ := hf a s₁ h₁ h₂ h₃
  exact ⟨b, s₂, run_bind.mpr ⟨a, s₁, h, h'⟩, h₄, Nat.le_trans h₂ h₅, h₆⟩

theorem getSpecM_ansIx {c : Name} {us : List Level} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {nP : Nat} {pre : Array Expr} {s : CState} (hs : IxOK s.loops) :
    AnsIx (getSpecM c us mI rP isK rules nP pre) s fun p s' => p.1 < s'.loops.specs.size := by
  unfold getSpecM
  generalize abstractVars pre = q
  obtain ⟨ps, pre'⟩ := q
  dsimp only
  generalize hkey : mkAppRange (.const c us) pre' 0 pre'.size = key
  refine AnsIx.bind (P := fun t s' => t = s ∧ s' = s) ⟨s, s, rfl, hs, Nat.le_refl _, rfl, rfl⟩ ?_
  rintro _ s - - ⟨rfl, rfl⟩
  cases hi : s.loops.specIx[(key, ps.length)]? with
  | some i => exact .pure hs (hs.spec _ _ _ hi)
  | none =>
    dsimp only
    obtain ⟨out, s₁, h₁, o, i, rfl⟩ := unspecM_only key s
    refine AnsIx.bind (P := fun _ s' => _ = s') ⟨out, _, h₁, ⟨hs.spec, hs.proj⟩, Nat.le_refl _, rfl⟩ ?_
    rintro out _ hs - rfl
    refine AnsIx.bind (P := fun t s' => t = _ ∧ s' = _) ⟨_, _, rfl, hs, Nat.le_refl _, rfl, rfl⟩ ?_
    rintro _ s - - ⟨rfl, rfl⟩
    split
    · rename_i i hi
      refine ⟨_, _, rfl, ⟨fun e k j hj => ?_, hs.proj⟩, Nat.le_refl _, hs.spec _ _ _ hi⟩
      simp only [Std.HashMap.getElem?_insert] at hj
      split at hj
      · obtain rfl := Option.some.inj hj; exact hs.spec _ _ _ hi
      · exact hs.spec _ _ _ hj
    · refine AnsIx.bind (P := fun i s' => i < s'.loops.specs.size) ?_ fun i s' h₁ _ h => .pure h₁ h
      refine ⟨_, _, rfl, ⟨?_, ?_⟩, by simp, by simp⟩
      · intro e k j hj
        simp only [Std.HashMap.getElem?_insertIfNew, Std.HashMap.getElem?_insert] at hj
        simp only [Array.size_push]
        split at hj
        · obtain rfl := Option.some.inj hj; exact Nat.lt_succ_self _
        · split at hj
          · obtain rfl := Option.some.inj hj; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hs.spec _ _ _ hj)
      · intro j sn q j' hj
        simp only [Array.size_push]
        exact Nat.lt_succ_of_lt (hs.proj _ _ _ _ hj)

theorem getProjSpecM_ansIx {i : Nat} {sr : SpecRec} {sn : Name} {j : Nat} {s : CState} (hs : IxOK s.loops) :
    AnsIx (getProjSpecM i sr sn j) s fun i' s' => i' < s'.loops.specs.size := by
  unfold getProjSpecM
  refine AnsIx.bind (P := fun t s' => t = s ∧ s' = s) ⟨s, s, rfl, hs, Nat.le_refl _, rfl, rfl⟩ ?_
  rintro _ _ - - ⟨rfl, rfl⟩
  rename_i s
  cases hi : s.loops.projIx[(i, sn, j)]? with
  | some i' => exact .pure hs (hs.proj _ _ _ _ hi)
  | none =>
    refine ⟨s.loops.specs.size, _, rfl, ⟨?_, ?_⟩, by simp, by simp⟩
    · intro e k j hj
      simp only [Array.size_push]
      exact Nat.lt_succ_of_lt (hs.spec _ _ _ hj)
    · intro i₁ sn₁ q j' hj
      simp only [Std.HashMap.getElem?_insert] at hj
      simp only [Array.size_push]
      split at hj
      · obtain rfl := Option.some.inj hj; omega
      · exact Nat.lt_succ_of_lt (hs.proj _ _ _ _ hj)

theorem getProjSpecsM_ansIx : ∀ (projs : List (Name × Nat)) {i : Nat} {s : CState}, IxOK s.loops →
    i < s.loops.specs.size → AnsIx (getProjSpecsM i projs) s fun _ _ => True
  | [], _, _, hs, _ => .pure hs trivial
  | (sn, j) :: projs, i, s, hs, hi => by
    rw [getProjSpecsM]
    refine AnsIx.bind (P := fun t s' => t = s ∧ s' = s) ⟨s, s, rfl, hs, Nat.le_refl _, rfl, rfl⟩ ?_
    rintro _ _ - - ⟨rfl, rfl⟩
    rw [Array.getElem?_eq_getElem hi]
    exact (getProjSpecM_ansIx hs).bind fun i' s₁ h₁ _ h => getProjSpecsM_ansIx projs h₁ h

theorem specAppM_ansIx {c : Name} {us : List Level} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {nP : Nat} {pre : Array Expr} {projs : List (Name × Nat)} {args : Array Expr} {k : Nat} {s : CState}
    (hs : IxOK s.loops) : AnsIx (specAppM c us mI rP isK rules nP pre projs args k) s fun _ _ => True := by
  unfold specAppM
  refine (getSpecM_ansIx hs).bind fun p s₁ h₁ _ hp => ?_
  exact (getProjSpecsM_ansIx projs h₁ hp).bind fun i s₂ h₂ _ _ => .pure h₂ trivial

theorem foldProjsM_ansIx {sn : Name} {j : Nat} {ps : List (Name × Nat)} {b : Expr} {s : CState}
    (hs : IxOK s.loops) : AnsIx (foldProjsM b sn j ps) s fun _ _ => True := by
  unfold foldProjsM
  obtain ⟨o, s₁, h₁⟩ := specHeadM_ans b s
  obtain ⟨rfl, -⟩ := specHeadM_run h₁
  refine AnsIx.bind (P := fun _ _ => True) ⟨o, _, h₁, hs, Nat.le_refl _, trivial⟩ fun o s₁ h₁ _ _ => ?_
  split
  · dsimp only
    split
    · refine (getProjSpecM_ansIx h₁).bind fun i s₂ h₂ _ hi => ?_
      exact (getProjSpecsM_ansIx ps h₂ hi).bind fun i s₃ h₃ _ _ => .pure h₃ trivial
    · exact .pure h₁ trivial
  · exact .pure h₁ trivial

theorem resolveProjsM_ansIx {fe : FEnv} {verified : Bool} (e : Expr) (ps : List (Name × Nat)) :
    ∀ {s : CState}, IxOK s.loops → AnsIx (resolveProjsM fe verified e ps) s fun _ _ => True := by
  induction e, ps using resolveProjsM.induct fe verified with
  | case1 sn j b ps ih => intro s hs; rw [resolveProjsM.eq_1]; exact ih hs
  | case2 e he => intro s hs; rw [resolveProjsM.eq_2 _ _ _ he]; exact .pure hs trivial
  | case3 e sn j ps he ih =>
    intro s hs
    rw [resolveProjsM.eq_3 _ _ _ _ _ _ he]
    refine (foldProjsM_ansIx hs).bind fun o s₁ h₁ _ _ => ?_
    split
    · exact .pure h₁ trivial
    split
    · exact ih _ ‹_› h₁
    · exact .pure h₁ trivial

theorem resolveProjM_ansIx {fe : FEnv} {verified : Bool} {sn : Name} {j : Nat} {b : Expr} {s : CState}
    (hs : IxOK s.loops) : AnsIx (resolveProjM fe verified sn j b) s fun _ _ => True := by
  unfold resolveProjM
  split
  · exact resolveProjsM_ansIx _ _ hs
  · exact foldProjsM_ansIx hs

theorem resolveHeadM_ansIx {fe : FEnv} {verified : Bool} {h : Expr} {s : CState} (hs : IxOK s.loops) :
    AnsIx (resolveHeadM fe verified h) s fun _ _ => True := by
  unfold resolveHeadM
  split
  · exact resolveProjM_ansIx hs
  · exact .pure hs trivial

theorem specialise_ansIx (find? : Name → Option ConstantInfo) : ∀ n : Nat,
    (∀ (e : Expr) (s : CState), sizeOf e ≤ n → IxOK s.loops → AnsIx (specialiseM find? e) s fun _ _ => True) ∧
    (∀ (e : Expr) (k : Nat) (s : CState), sizeOf e ≤ n → IxOK s.loops →
      AnsIx (specialiseArgM find? e k) s fun _ _ => True) ∧
    (∀ (e : Expr) (s : CState), sizeOf e ≤ n → IxOK s.loops →
      AnsIx (specialiseHeadM find? e) s fun _ _ => True) := by
  intro n
  induction n with
  | zero =>
    have : ∀ e : Expr, ¬ sizeOf e ≤ 0 := fun e => by cases e <;> simp
    exact ⟨fun e _ h => absurd h (this e), fun e _ _ h => absurd h (this e), fun e _ h => absurd h (this e)⟩
  | succ n ih =>
    have hA : ∀ (e : Expr) (k : Nat) (s : CState), sizeOf e ≤ n + 1 → IxOK s.loops →
        AnsIx (specialiseArgM find? e k) s fun _ _ => True := by
      intro e k s he hs
      rw [specialiseArgM.eq_def]
      split
      · exact ih.1 _ _ (by simp at he; omega) hs
      · exact ih.2.1 _ _ _ (by simp at he; omega) hs
      · exact .pure hs trivial
    have hH : ∀ (e : Expr) (s : CState), sizeOf e ≤ n + 1 → IxOK s.loops →
        AnsIx (specialiseHeadM find? e) s fun _ _ => True := by
      intro e s he hs
      rw [specialiseHeadM.eq_def]
      split
      · exact (ih.2.2 _ _ (by simp at he; omega) hs).bind fun _ _ h _ _ => .pure h trivial
      · refine (ih.1 _ _ (by simp at he; omega) hs).bind fun b s₁ h₁ _ _ => ?_
        exact (foldProjsM_ansIx h₁).bind fun _ _ h _ _ => .pure h trivial
      · exact .pure hs trivial
    refine ⟨fun e s he hs => ?_, hA, hH⟩
    rw [specialiseM.eq_def]
    split
    · exact hH e s he hs
    · dsimp only
      split
      · split
        · exact (hA e _ s he hs).bind fun _ _ h _ _ => specAppM_ansIx h
        · exact .pure hs trivial
      · exact .pure hs trivial
    · obtain ⟨o, s₁, h₁⟩ := specHeadM_ans e s
      obtain ⟨rfl, -⟩ := specHeadM_run h₁
      refine AnsIx.bind (P := fun _ _ => True) ⟨o, _, h₁, hs, Nat.le_refl _, trivial⟩ fun o s₁ h₁ _ _ => ?_
      split
      · dsimp only
        split
        · exact (hA e _ _ he h₁).bind fun _ _ h _ _ => specAppM_ansIx h
        · exact .pure h₁ trivial
      · exact .pure h₁ trivial
    · exact .pure hs trivial

theorem specialiseM_ans {find? : Name → Option ConstantInfo} {e : Expr} {s : CState} (hs : IxOK s.loops) :
    Ans (specialiseM find? e) s := ((specialise_ansIx find? _).1 e s (Nat.le_refl _) hs).ans

/-! ## Marking -/

theorem markM_ans (e : Expr) (s : CState) : Ans (markM e) s := by
  unfold markM
  refine Ans.bind ?_ fun _ _ _ => .pure _ _
  unfold getMarkM
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact .pure _ _
  · exact (unspecM_ans _ _).bind fun _ _ _ => ⟨_, _, rfl⟩

theorem memoMark_ans {e : Expr} {x : CheckCM Expr} {s : CState} (h : Ans x s) : Ans (memoMark e x) s := by
  unfold memoMark
  refine Ans.step (x := get) (s₁ := s) (a := s) rfl ?_
  split
  · exact .pure _ _
  · exact h.bind fun _ _ _ => ⟨_, _, rfl⟩

theorem markArg_ans (find? : Name → Option ConstantInfo) : ∀ n : Nat,
    (∀ (e : Expr) (s : CState), sizeOf e ≤ n → Ans (markArgM find? e) s) ∧
    ∀ (e : Expr) (s : CState), sizeOf e ≤ n → Ans (markArgsM find? e) s := by
  intro n
  induction n with
  | zero =>
    have : ∀ e : Expr, ¬ sizeOf e ≤ 0 := fun e => by cases e <;> simp
    exact ⟨fun e _ h => absurd h (this e), fun e _ h => absurd h (this e)⟩
  | succ n ih =>
    constructor <;> intro e s he
    · rw [markArgM.eq_def]
      split
      · exact .pure _ _
      split
      · split
        · exact markM_ans _ _
        · exact .pure _ _
      · refine memoMark_ans ?_
        split
        · refine (ih.2 _ _ (by simp at he; omega)).bind fun _ _ _ => ?_
          exact (ih.1 _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
        · exact markM_ans _ _
      · split
        · exact (ih.1 _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
        · exact markM_ans _ _
      · exact markM_ans _ _
      · exact .pure _ _
    · rw [markArgsM.eq_def]
      split
      · refine (ih.2 _ _ (by simp at he; omega)).bind fun _ _ _ => ?_
        exact (ih.1 _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
      · exact (ih.1 _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
      · exact .pure _ _

theorem markArgM_ans (find? : Name → Option ConstantInfo) (e : Expr) (s : CState) : Ans (markArgM find? e) s :=
  (markArg_ans find? _).1 e s (Nat.le_refl _)

theorem markBody_ans (find? : Name → Option ConstantInfo) : ∀ n : Nat,
    (∀ (e : Expr) (s : CState), sizeOf e ≤ n → Ans (markBodyM find? e) s) ∧
    (∀ (e : Expr) (s : CState), sizeOf e ≤ n → Ans (markForcedM find? e) s) ∧
    ∀ (e : Expr) (m : Option Nat) (s : CState), sizeOf e ≤ n → Ans (markSpineM find? e m) s := by
  intro n
  induction n with
  | zero =>
    have : ∀ e : Expr, ¬ sizeOf e ≤ 0 := fun e => by cases e <;> simp
    exact ⟨fun e _ h => absurd h (this e), fun e _ h => absurd h (this e), fun e _ _ h => absurd h (this e)⟩
  | succ n ih =>
    have hS : ∀ (e : Expr) (m : Option Nat) (s : CState), sizeOf e ≤ n + 1 → Ans (markSpineM find? e m) s := by
      intro e m s he
      rw [markSpineM.eq_def]
      split
      · dsimp only
        split
        · refine (ih.2.1 _ _ (by simp at he; omega)).bind fun _ _ _ => ?_
          exact (ih.2.2 _ _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
        · refine (markArgM_ans _ _ _).bind fun _ _ _ => ?_
          exact (ih.2.2 _ _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
      · exact (ih.2.1 _ _ (by simp at he; omega)).bind fun _ _ _ => .pure _ _
      · exact .pure _ _
    have hB : ∀ (e : Expr) (s : CState), sizeOf e ≤ n + 1 → Ans (markBodyM find? e) s := by
      intro e s he
      rw [markBodyM.eq_def]
      split
      · exact hS _ _ _ he
      · split <;> exact hS _ _ _ he
      · refine (specHeadM_ans _ _).bind fun _ _ _ => ?_
        split <;> exact hS _ _ _ he
      · exact hS _ _ _ he
    refine ⟨hB, fun e s he => ?_, hS⟩
    rw [markForcedM.eq_def]
    split
    · split
      · split
        · exact hB _ _ he
        · exact markArgM_ans _ _ _
      · exact hB _ _ he
    · exact markArgM_ans _ _ _
    · exact markArgM_ans _ _ _
    · exact hB _ _ he

theorem markStoredM_ans (find? : Name → Option ConstantInfo) (e : Expr) (s : CState) :
    Ans (markStoredM find? e) s := by
  unfold markStoredM
  refine ((markBody_ans find? _).1 e s (Nat.le_refl _)).bind fun r s₁ _ => ?_
  refine Ans.step (x := get) (s₁ := s₁) (a := s₁) rfl ?_
  split <;> exact ⟨_, _, rfl⟩

theorem markEntryM_ans (find? : Name → Option ConstantInfo) (args : Array Expr) (n : Nat) (s : CState) :
    Ans (markEntryM find? args n) s := by
  unfold markEntryM
  refine Ans.step (s₁ := s) (a := args.extract n args.size) rfl ?_
  split
  rotate_left
  · exact .pure _ _
  refine Ans.bind ?_ fun _ _ _ => .pure _ _
  generalize (args.extract n args.size).toList = as
  induction as generalizing s with
  | nil => exact .pure _ _
  | cons a as ih =>
    rw [markCodeM]
    dsimp only
    split
    · exact (markM_ans _ _).bind fun _ s₁ _ => (ih s₁).bind fun _ _ _ => .pure _ _
    · exact Ans.step (s₁ := s) rfl ((ih s).bind fun _ _ _ => .pure _ _)

end ConLeche.Cached
