module

public import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.DirectInv

public section

/-!
# The table's entries of the block's constructors are the root frame's (task #643)

The generated recursor reads a constructor's walked telescope off the FIRST entry of the
positivity table under its name that its class matches (`classCtorOf`'s `e0`).  Every entry a
CONTAINER frame records is under a stored constructor's name (`nestGroupCtors`, looked up in the
walk's context), and the root frame records each member constructor once, at its walked normal
form.  So at names no stored constructor carries — the block's constructors, which are fresh — every
entry of the walk's final table is a root entry: its type is the root walk's output, read back.
-/

namespace ConLeche.Unique
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestCtx NestState NestCtorNf NestHole
  NestFieldKind CheckM CheckError CheckerOps)

variable {ctx : NestCtx} {ops : CheckerOps CheckM} {env : Env} {A : Name → Prop}

/-- No constructor stored in the walk's context carries a name of `A`. -/
@[expose] def NoStoredCtor (ctx : NestCtx) (A : Name → Prop) : Prop :=
  ∀ n cv nPc nF T, ctx.find? n = some (.ctorInfo cv nPc nF T) → ¬ A cv.name

/-- The run from `st` to `st'` recorded no entry under a name of `A`. -/
@[expose] def Grow (A : Name → Prop) (st st' : NestState) : Prop :=
  ∀ e ∈ st'.ctorNfs.toList, e ∈ st.ctorNfs.toList ∨ ¬ A e.ctor

theorem Grow.refl (st : NestState) : Grow A st st := fun _ h => .inl h

theorem Grow.trans {st₁ st₂ st₃ : NestState} (h₁ : Grow A st₁ st₂) (h₂ : Grow A st₂ st₃) :
    Grow A st₁ st₃ := fun e he => (h₂ e he).elim (h₁ e) .inr

theorem Grow.of_eq {st st' : NestState} (h : st'.ctorNfs = st.ctorNfs) : Grow A st st' :=
  fun _ he => .inl (h ▸ he)

/-- A walk step records no entry under a name of `A`. -/
@[expose] def RecGrow (A : Name → Prop)
    (rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)) :
    Prop :=
  ∀ prog dep kb e st r, rec prog dep kb e st = .ok r → Grow A st r.2.2

theorem nestFields_grow
    {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)}
    (hrec : RecGrow A rec) (prog : List NestHole) (base : Nat) (err : CheckError) :
    ∀ (nF j : Nat) (cur : Expr) (st : NestState) (r : List NestFieldKind × List Expr × Expr × NestState),
      ConLeche.nestFields rec prog base err nF j cur st = .ok r → Grow A st r.2.2.2 := by
  intro nF
  induction nF with
  | zero =>
    intro j cur st r h
    simp only [ConLeche.nestFields, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact Grow.refl _
  | succ nF ih =>
    intro j cur st r h
    unfold ConLeche.nestFields at h
    split at h
    · simp only [bind, Except.bind] at h
      split at h
      · simp at h
      rename_i r₁ hr₁
      split at h
      · simp at h
      rename_i r₂ hr₂
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact (hrec _ _ _ _ _ _ hr₁).trans (ih _ _ _ r₂ hr₂)
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A frame's constructors, recorded**: every new entry is under one of the frame's
constructors' names, at its output, read back. -/
theorem nestCtors_new
    {recC : Expr → List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)}
    (hrec : ∀ x, RecGrow A (recC x)) {prog : List NestHole} {hi : Nat} {us : List Level}
    {ds : List Expr} {names : List Name} {holes : List Expr} :
    ∀ (cs : List (ConstantVal × Nat)) (st : NestState) (os : List (List NestFieldKind × Expr))
      (st' : NestState),
      ConLeche.nestCtors ctx ops env recC prog hi us ds names holes cs st = .ok (os, st') →
      ∀ e ∈ st'.ctorNfs.toList, e ∈ st.ctorNfs.toList ∨ ¬ A e.ctor ∨
        ∃ j x, cs[j]? = some x ∧ e.ctor = x.1.name ∧
          e.ty = ((os.getD j default).2).replaceFVars (ConLeche.nestHoleImg ctx prog)
  | [], st, os, st', h => by
    simp only [ConLeche.nestCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact fun _ he => .inl he
  | (cv, nF) :: cs, st, os, st', h => by
    simp only [ConLeche.nestCtors, bind, Except.bind] at h
    have hnd : ConLeche.Name.nodup cv.levelParams = true := by
      rcases hb : ConLeche.Name.nodup cv.levelParams
      · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    rw [ite_eq_left hnd] at h
    split at h
    · simp at h
    rename_i crest _
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i r₁ hr₁
    obtain ⟨ks, nds, cur, st₁⟩ := r₁
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    rotate_left
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · simp at h
    rename_i r₂ hr₂
    obtain ⟨os₂, st₂⟩ := r₂
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hg₁ := nestFields_grow (hrec crest) prog hi _ nF 0 _ st _ hr₁
    have ih := nestCtors_new hrec cs _ os₂ st₂ hr₂
    intro e he
    rcases ih e he with he | he | ⟨j, x, hj, hn, ht⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact (hg₁ e he).elim .inl (fun h => .inr (.inl h))
      · exact .inr (.inr ⟨0, (cv, nF), rfl, rfl, rfl⟩)
    · exact .inr (.inl he)
    · exact .inr (.inr ⟨j + 1, x, hj, hn, ht⟩)

/-- A container's constructors carry stored names. -/
theorem nestGroupCtors_names (hS : NoStoredCtor ctx A) {nPc : Nat} :
    ∀ (cs : List Name) (ctors : List (ConstantVal × Nat)),
      ConLeche.nestGroupCtors (m := CheckM) ctx nPc cs = .ok ctors → ∀ x ∈ ctors, ¬ A x.1.name
  | [], ctors, h => by
    simp only [ConLeche.nestGroupCtors, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact fun _ h => nomatch h
  | c :: cs, ctors, h => by
    simp only [ConLeche.nestGroupCtors, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    have hq' := ConLeche.unwrapOr_ok hq
    obtain ⟨nP', L⟩ := q
    dsimp only at h
    split at h
    · split at h
      · simp at h
      rename_i rest hr
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, nPc, T, hf⟩ := ConLeche.nestContainer_mem hq' x hx
        exact hS _ _ _ _ _ hf
      · exact nestGroupCtors_names hS cs rest hr x hx
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem nestFrame_grow (hS : NoStoredCtor ctx A)
    {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)}
    (hrec : RecGrow A rec) {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr}
    {nPc : Nat} {grp : List (Name × Expr)} {st st' : NestState}
    (h : ConLeche.nestFrame ctx ops env rec prog hi us ds nPc grp st = .ok st') : Grow A st st' := by
  simp only [ConLeche.nestFrame, bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i ctors hgc
  have hcl := nestGroupCtors_names hS _ ctors hgc
  split at h
  · simp at h
  rename_i v' hv'
  obtain ⟨os, st₂⟩ := v'
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro e he
  rcases nestCtors_new (fun _ => hrec) ctors st os _ hv' e he with he | he | ⟨j, x, hj, hn, -⟩
  · exact .inl he
  · exact .inr he
  · exact .inr (hn ▸ hcl x (List.mem_of_getElem? hj))

theorem nestContKey_grow (hS : NoStoredCtor ctx A)
    {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)}
    (hrec : RecGrow A rec) {prog : List NestHole} {kb : Nat} {n : Name} {us : List Level}
    {ds : List Expr} {nPc : Nat} {cty : Expr} {st : NestState} {k : NestFieldKind}
    {st' : NestState}
    (h : ConLeche.nestContKey ctx ops env rec prog kb n us ds nPc cty st = .ok (k, st')) :
    Grow A st st' := by
  unfold ConLeche.nestContKey at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Grow.refl _
  simp only [ConLeche.nestContNew, bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i st₁ hfr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact (nestFrame_grow hS hrec hfr : Grow A _ st₁)

/-- **The walk records no entry under a name no stored constructor carries.** -/
theorem nestPos_grow (hS : NoStoredCtor ctx A) :
    ∀ fuel, RecGrow A (ConLeche.nestPos ops env ctx fuel)
  | 0 => by
    intro prog dep kb e st r hrun
    simp [ConLeche.nestPos, throw, throwThe, MonadExceptOf.throw] at hrun
  | fuel + 1 => by
    have ih := nestPos_grow hS fuel
    intro prog dep kb e st r hrun
    rw [ConLeche.nestPos] at hrun
    cases hw : ops.whnf env dep e with
    | error err => simp [hw, bind, Except.bind] at hrun
    | ok w =>
      simp only [hw, bind, Except.bind] at hrun
      split at hrun
      · simp only [pure, Except.pure, Except.ok.injEq] at hrun
        subst hrun; exact Grow.refl _
      split at hrun
      · split at hrun
        · simp [throw, throwThe, MonadExceptOf.throw] at hrun
        split at hrun
        · simp at hrun
        rename_i v hv
        simp only [pure, Except.pure, Except.ok.injEq] at hrun
        subst hrun
        exact ih _ _ _ _ _ v hv
      · split at hrun
        · split at hrun
          · split at hrun
            · simp only [pure, Except.pure, Except.ok.injEq] at hrun
              subst hrun; exact Grow.refl _
            · simp [throw, throwThe, MonadExceptOf.throw] at hrun
          · simp [throw, throwThe, MonadExceptOf.throw] at hrun
        · split at hrun
          · simp [throw, throwThe, MonadExceptOf.throw] at hrun
          split at hrun
          · simp at hrun
          rename_i v hv
          obtain ⟨k₁, st₁⟩ := v
          simp only [pure, Except.pure, Except.ok.injEq] at hrun
          subst hrun
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hkey⟩ := ConLeche.nestCont_inv hv
          exact nestContKey_grow hS ih hkey
        · simp [throw, throwThe, MonadExceptOf.throw] at hrun

theorem nestSeeds_grow (hS : NoStoredCtor ctx A) :
    ∀ (ks : List (ConLeche.NestKey × Nat)) (st st' : NestState),
      ConLeche.nestSeeds ops env ctx ks st = .ok st' → Grow A st st'
  | [], st, st', h => by
    simp only [ConLeche.nestSeeds, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact Grow.refl _
  | (key, nPc) :: ks, st, st', h => by
    simp only [ConLeche.nestSeeds, bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i r hr
    exact (nestContKey_grow hS (nestPos_grow hS _) hr).trans (nestSeeds_grow hS ks _ st' h)

/-- **The root frame's entries**: every new entry under a name of `A` is member `i`'s
constructor `j`, at its walked normal form, read back. -/
theorem nestRoot_new (hS : NoStoredCtor ctx A) {holes : List Expr} :
    ∀ (css : List (List (ConstantVal × Nat))) (st : NestState)
      (outs : List (List (List NestFieldKind × Expr))) (st' : NestState),
      ConLeche.nestRoot ops env ctx holes css st = .ok (outs, st') →
      ∀ e ∈ st'.ctorNfs.toList, A e.ctor → e ∈ st.ctorNfs.toList ∨
        ∃ i j x, (css.getD i [])[j]? = some x ∧ e.ctor = x.1.name ∧
          e.ty = (((outs.getD i []).getD j default).2).replaceFVars (ConLeche.nestHoleImg ctx [])
  | [], st, outs, st', h => by
    simp only [ConLeche.nestRoot, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact fun _ he _ => .inl he
  | cs₀ :: css, st, outs, st', h => by
    simp only [ConLeche.nestRoot, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i r₁ hr₁
    obtain ⟨o, st₁⟩ := r₁
    simp only at h
    split at h
    · simp at h
    rename_i r₂ hr₂
    obtain ⟨os₂, st₂⟩ := r₂
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro e he hA
    rcases nestRoot_new hS css st₁ os₂ st₂ hr₂ e he hA with he | ⟨i, j, x, hx, hn, ht⟩
    · rcases nestCtors_new (fun _ => nestPos_grow hS _) cs₀ st o st₁ hr₁ e he with
        he | hn | ⟨j, x, hj, hn, ht⟩
      · exact .inl he
      · exact absurd hA hn
      · exact .inr ⟨0, j, x, hj, hn, ht⟩
    · exact .inr ⟨i + 1, j, x, hx, hn, ht⟩

end ConLeche.Unique
