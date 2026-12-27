module

public import ConLeche.Verify.Cached.LoopSpecialiseC
import ConLeche.Verify.Cached.LoopVarsC
import ConLeche.Verify.InferLemmas
import Std.Data.HashMap.Lemmas

public section

/-!
# Marking what is not evaluated changes nothing of what a term stands for

`markStoredM` replaces the unevaluated arguments of a normalised body by markers, `markEntryM` the
λ-expressions with which a loop is entered: a different term for the loop, the same unfolded.
-/

namespace ConLeche.Cached

open ConLeche Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat}

/-! ## Making a marker -/

/-- The terms that get a marker: headed by no variable, no specialised constant and no constructor. -/
structure Markable (env : Env) (e : Expr) : Prop where
  noVar : ∀ j, e.getAppFn ≠ .bvar j
  noFVar : ∀ i t, e.getAppFn ≠ .fvar i t
  noCtor : isCtorApp env e = false

theorem Markable.noSpec {e : Expr} (h : Markable env e) : specNum? e.getAppFn = none := by
  cases hf : e.getAppFn with
  | fvar i t => exact absurd hf (h.noFVar i t)
  | _ => rfl

/-- The head of a spine is what a substitution makes of the head, where that is no variable. -/
theorem getAppFn_instantiateLift' {vs : List Expr} {c : Nat} : ∀ {e : Expr}, (∀ j, e.getAppFn ≠ .bvar j) →
    (e.instantiateLift vs c).getAppFn = e.getAppFn.instantiateLift vs c := by
  intro e
  induction e with
  | app f a ih _ => intro h; exact ih h
  | bvar j => intro h; exact absurd rfl (h j)
  | _ => intro _; rfl

theorem Markable.instantiateLift {e : Expr} (h : Markable env e) (vs : List Expr) (c : Nat) :
    Markable env (e.instantiateLift vs c) := by
  have hf := getAppFn_instantiateLift' (vs := vs) (c := c) h.noVar
  have hc := h.noCtor
  cases hg : e.getAppFn with
  | app f a => exact absurd hg (getAppFn_ne_app e f a)
  | bvar j => exact absurd hg (h.noVar j)
  | fvar i t => exact absurd hg (h.noFVar i t)
  | const k us =>
    rw [hg] at hf
    refine ⟨fun j => (by rw [hf]; simp [Expr.instantiateLift]), fun i t => (by rw [hf]; simp [Expr.instantiateLift]), ?_⟩
    unfold isCtorApp at hc ⊢
    rw [hf]; rwa [hg] at hc
  | _ =>
    rw [hg] at hf
    refine ⟨fun j => (by rw [hf]; simp [Expr.instantiateLift]), fun i t => (by rw [hf]; simp [Expr.instantiateLift]), ?_⟩
    unfold isCtorApp
    rw [hf]; rfl

theorem getMarkM_run {body : Expr} {k i : Nat} {s s' : CState} (hs : CSOK cfg eager env s) (hE : LoopEnv env)
    (hb : Markable env body) (hok : SpecOK s.loops.specs body 0)
    (hbd : (unspec s.loops.specs body).looseBVarsBounded k = true)
    (hfull : ∀ j < k, (unspec s.loops.specs body).hasLooseBVar j = true)
    (h0 : k = 0 → ∃ ty b, body = .lam ty b)
    (h : getMarkM body k s = .ok (i, s')) :
    LStep cfg eager env s s' ∧ ∃ sr, s'.loops.specs[i]? = some sr ∧ sr.mark = some body ∧ sr.k = k := by
  unfold getMarkM at h
  rw [run_get_bind] at h
  cases hix : s.loops.markIx[(body, k)]? with
  | some i' =>
    simp only [hix] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨.refl hs, hs.loops.markIx _ _ _ hix⟩
  | none =>
    simp only [hix] at h
    obtain ⟨out, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, hs₁, o₁, b₁, rfl⟩ := unspecM_run hs hok h₁
    obtain ⟨rfl, rfl⟩ := newSpecM_run h
    let S := s.loops.specs
    let sr : SpecRec :=
      { recN := .anonymous, us := [], k, pre := #[], out := unspec S body, mI := 0, rP := 0, isK := false,
        rules := [], nP := 0, isNat := false, root := S.size, mark := some body }
    have hSle : SpecsLe S (S.push sr) := .push S sr
    have hget : (S.push sr)[S.size]? = some sr := by simp
    have hL := hs₁.loops.push hE (sr := sr) (fun h => nomatch h) fun b h => by
      obtain rfl := Option.some.inj h
      exact ⟨rfl, hok.grow hSle, (unspec_grow hSle hok).symm, by rw [unspec_grow hSle hok]; exact hbd,
        by rw [unspec_grow hSle hok]; exact hfull, hb.noSpec, hb.noVar, hb.noCtor, h0⟩
    refine ⟨⟨hs₁.setLoops { hL with markIx := fun b k' i hi => ?_ }, hSle, fun _ => rfl⟩, sr, hget, rfl, rfl⟩
    have hi' : (s.loops.markIx.insert (body, k) S.size)[(b, k')]? = some i := hi
    rw [Std.HashMap.getElem?_insert] at hi'
    split at hi'
    · rename_i hc
      simp only [beq_iff_eq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl := Option.some.inj hi'
      exact ⟨sr, hget, rfl, rfl⟩
    · exact hL.markIx b k' i hi'

/-- What a marker's constant at arguments stands for: its term at the first of them, applied to the rest. -/
theorem MarkWF.term {sr : SpecRec} {body : Expr} (h : MarkWF env S sr body) (as : List Expr) :
    sr.term as = mkAppN ((unspec S body).instantiateLift (as.take sr.k).reverse) (as.drop sr.k) := by
  unfold SpecRec.term
  simp only [h.projs, List.isEmpty_nil, ↓reduceIte, h.out]

theorem MarkWF.need {sr : SpecRec} {body : Expr} (h : MarkWF env S sr body) : sr.need = sr.k := by
  simp [SpecRec.need, h.projs]

/-- **The marker of `e` stands for `e`.** -/
theorem markM_run {e r : Expr} {s s' : CState} (hs : CSOK cfg eager env s) (hE : LoopEnv env)
    (hm : Markable env e) (he : SpecOK s.loops.specs e 0)
    (hc : isOpen e = false → ∃ ty b, e = .lam ty b) (h : markM e s = .ok (r, s')) :
    LStep cfg eager env s s' ∧ SameAs s s' e r := by
  obtain ⟨hps, hpre'⟩ := abstractVars_spec #[e]
  obtain ⟨hok, hbd, hback, hfull⟩ := abstract_facts hs.loops (pre := [e]) (by simpa using he)
  unfold markM at h
  have hb : spineArg (abstractVars #[e]).2 0 = e.instantiateLift (renumber (prefixBVars [e])) := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hpre']; rfl
  rw [hps, hb] at h
  simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq] at hok hbd hback hfull
  obtain ⟨i, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  have h0 : (prefixBVars [e]).length = 0 → ∃ ty b, e.instantiateLift (renumber (prefixBVars [e])) = .lam ty b := by
    intro h0
    have hcl : isOpen e = false := isOpen_false.mpr (bounded_of_loose fun j hj => by
      have := (prefixBVars_spec [e]).2.1 e (by simp) j hj
      rw [List.eq_nil_of_length_eq_zero h0] at this
      exact absurd this List.not_mem_nil)
    obtain ⟨ty, b, rfl⟩ := hc hcl
    exact ⟨_, _, rfl⟩
  obtain ⟨hst, sr, hi, hmk, hk⟩ := getMarkM_run hs hE (hm.instantiateLift _ 0) hok hbd
    (fun j hj => by simpa using hfull j hj) h0 h₁
  have hw := hst.ok.loops.marks i sr _ hi hmk
  rw [foldl_app_bvars]
  have hl : (List.map Expr.bvar (prefixBVars [e])).length = sr.k := by rw [List.length_map]; exact hk.symm
  have hsp := specConst_spine hi (as := (prefixBVars [e]).map Expr.bvar) (by rw [hw.need, hl]; exact Nat.le_refl _)
    (fun a ha => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha; trivial)
  refine ⟨hst, hsp.1, ?_⟩
  have hb : ((prefixBVars [e]).map Expr.bvar).map (unspec s₁.loops.specs) = (prefixBVars [e]).map Expr.bvar := by
    rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
  rw [hsp.2, hb, hw.term, List.take_of_length_le (Nat.le_of_eq hl), List.drop_of_length_le (Nat.le_of_eq hl),
    unspec_grow hst.le hok]
  simpa [mkAppN] using hback

/-! ## Marking arguments -/

theorem isDirect_head : ∀ e : Expr, isDirect e = isDirect e.getAppFn
  | .app f _ => isDirect_head f
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => rfl

theorem keepsHead_head {find? : Name → Option ConstantInfo} (f a : Expr) :
    keepsHead find? (.app f a) = keepsHead find? f := rfl

/-- What does not keep its head gets a marker. -/
theorem markable_of_not_keeps {e : Expr} (h : keepsHead env.find? e = false) : Markable env e := by
  unfold keepsHead at h
  refine ⟨fun j hf => ?_, fun i t hf => ?_, ?_⟩
  · rw [hf] at h; exact nomatch h
  · rw [hf] at h; exact nomatch h
  · unfold isCtorApp
    split
    · rename_i c us hf
      rw [hf] at h
      simp only at h
      split
      · rename_i hc; rw [hc] at h; exact nomatch h
      · rfl
    · rfl

theorem markable_head {e : Expr} (h : isDirect e = false) (hc : ∀ c us, e.getAppFn ≠ .const c us) :
    Markable env e := by
  rw [isDirect_head] at h
  refine ⟨fun j hf => ?_, fun i t hf => ?_, ?_⟩
  · rw [hf] at h; exact nomatch h
  · rw [hf] at h; exact nomatch h
  · unfold isCtorApp
    split
    · rename_i c us hf; exact absurd hf (hc c us)
    · rfl

theorem updApp_eq (f a f' a' : Expr) : updApp (.app f a) f a f' a' = .app f' a' := by
  unfold updApp
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  · rfl

theorem updProj_eq (sn : Name) (j : Nat) (b b' : Expr) : updProj (.proj sn j b) sn j b b' = .proj sn j b' := by
  unfold updProj
  split
  · rename_i h; rw [eq_of_beq h]
  · rfl

/-- `r`, after a step, is a spine that stands for what `e` stood for, whatever its arguments. -/
structure SameSpine (s s' : CState) (n : Nat) (e r : Expr) : Prop where
  ok : SpecOK s'.loops.specs r n
  eq : ∀ as : List Expr, unspecL s'.loops.specs r as = unspecL s.loops.specs e as

theorem SameSpine.same {s s' : CState} {e r : Expr} (h : SameSpine s s' 0 e r) : SameAs s s' e r := ⟨h.ok, h.eq []⟩

theorem SameAs.spine {s s' : CState} {e r : Expr} (h : SameAs s s' e r) (he : SpecOK s.loops.specs e 0) (n : Nat) :
    SameSpine s s' n e r :=
  ⟨h.ok.mono (Nat.zero_le _), fun as => by rw [unspecL_eq h.ok, unspecL_eq he, h.eq]⟩

theorem SameSpine.refl {s s' : CState} {n : Nat} {e : Expr} (hst : LStep cfg eager env s s')
    (he : SpecOK s.loops.specs e n) : SameSpine s s' n e e :=
  ⟨he.grow hst.le, fun as => unspecL_grow hst.le he as⟩

theorem SameSpine.app {s s₁ s₂ : CState} {n : Nat} {f a f' a' : Expr} (hst : LStep cfg eager env s₁ s₂)
    (hst₀ : LStep cfg eager env s s₁) (ha₀ : SpecOK s.loops.specs a 0)
    (hf : SameSpine s s₁ (n + 1) f f') (ha : SameAs s₁ s₂ a a') : SameSpine s s₂ n (.app f a) (.app f' a') :=
  ⟨⟨hf.ok.grow hst.le, ha.ok⟩, fun as => by
    simp only [unspecL]
    rw [show unspecL s₂.loops.specs a' [] = unspecL s.loops.specs a [] from
      ha.eq.trans (unspec_grow hst₀.le ha₀), unspecL_grow hst.le hf.ok, hf.eq]⟩

theorem SameAs.proj {s s' : CState} {b b' : Expr} (h : SameAs s s' b b') (sn : Name) (j n : Nat) :
    SameSpine s s' n (.proj sn j b) (.proj sn j b') :=
  ⟨h.ok, fun as => by
    simp only [unspecL]
    rw [show unspecL s'.loops.specs b' [] = unspecL s.loops.specs b [] from h.eq]⟩

/-- The memo of the walk. -/
theorem memoMark_run {e r : Expr} {x : CheckCM Expr} {s s' : CState} (hs : CSOK cfg eager env s)
    (he : SpecOK s.loops.specs e 0)
    (hx : ∀ {r s'}, x s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r)
    (h : memoMark e x s = .ok (r, s')) : LStep cfg eager env s s' ∧ SameAs s s' e r := by
  unfold memoMark at h
  rw [run_get_bind] at h
  cases hm : s.loops.markC[e]? with
  | some r' =>
    simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨-, h₂, h₃⟩ := hs.loops.markC _ _ hm
    exact ⟨.refl hs, h₂, h₃⟩
  | none =>
    simp only [hm] at h
    obtain ⟨r', s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨_, s₂, h₂, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain rfl := run_modifyLoops.mp h₂
    obtain ⟨hst, hsame⟩ := hx h₁
    have hl := hst.ok.loops
    refine ⟨⟨hst.ok.setLoops { hl with markC := fun k v hk => ?_ }, hst.le, hst.nv⟩, hsame.ok, hsame.eq⟩
    have hk' : (s₁.loops.markC.insert e r')[k]? = some v := hk
    rw [Std.HashMap.getElem?_insert] at hk'
    split at hk'
    · rename_i hc
      obtain rfl := eq_of_beq hc
      obtain rfl := Option.some.inj hk'
      exact ⟨he.grow hst.le, hsame.ok, by rw [unspec_grow hst.le he]; exact hsame.eq⟩
    · exact hl.markC k v hk'

theorem markArg_run (hE : LoopEnv env) : ∀ n : Nat,
    (∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s → SpecOK s.loops.specs e 0 →
      markArgM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r) ∧
    ∀ (e r : Expr) (m : Nat) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s → SpecOK s.loops.specs e m →
      markArgsM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameSpine s s' m e r := by
  intro n
  induction n with
  | zero => constructor <;> intro e <;> intros <;> exfalso <;> cases e <;> simp at *
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    -- a spine: the front, then the last argument
    have app : ∀ {f a r : Expr} {m : Nat} {s s' : CState}, sizeOf f + sizeOf a ≤ n → CSOK cfg eager env s →
        SpecOK s.loops.specs (.app f a) m →
        (do pure (updApp (.app f a) f a (← markArgsM env.find? f) (← markArgM env.find? a)) : CheckCM Expr) s =
          .ok (r, s') → LStep cfg eager env s s' ∧ SameSpine s s' m (.app f a) r := by
      intro f a r m s s' hsz hs he h
      obtain ⟨f', s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨a', s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨hst₁, hf⟩ := ih₂ f f' (m + 1) s s₁ (by omega) hs he.1 h₁
      obtain ⟨hst₂, ha⟩ := ih₁ a a' s₁ s₂ (by omega) hst₁.ok (he.2.grow hst₁.le) h₂
      rw [updApp_eq]
      exact ⟨hst₁.trans hst₂, .app hst₂ hst₁ he.2 hf ha⟩
    have proj : ∀ {sn : Name} {j : Nat} {b r : Expr} {m : Nat} {s s' : CState}, sizeOf b ≤ n →
        CSOK cfg eager env s → SpecOK s.loops.specs (.proj sn j b) m →
        (do pure (updProj (.proj sn j b) sn j b (← markArgM env.find? b)) : CheckCM Expr) s = .ok (r, s') →
        LStep cfg eager env s s' ∧ SameSpine s s' m (.proj sn j b) r := by
      intro sn j b r m s s' hsz hs he h
      obtain ⟨b', s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨hst, hb⟩ := ih₁ b b' s s₁ hsz hs he h₁
      rw [updProj_eq]
      exact ⟨hst, hb.proj sn j m⟩
    constructor
    · intro e r s s' hsz hs he h
      have same : ∀ {r : Expr} {s' : CState}, (pure e : CheckCM Expr) s = .ok (r, s') →
          LStep cfg eager env s s' ∧ SameAs s s' e r := fun h => by
        obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, .refl he⟩
      rw [markArgM.eq_def] at h
      split at h
      · exact same h
      rename_i hop
      have hop : isOpen e = false → ∃ ty b, e = .lam ty b := fun h => by rw [h] at hop; exact absurd rfl hop
      cases e with
      | lam t b =>
        dsimp only at h
        split at h
        · exact markM_run hs hE (markable_head rfl fun _ _ h => nomatch h) he hop h
        · exact same h
      | app f a =>
        simp only [Expr.app.sizeOf_spec] at hsz
        dsimp only at h
        refine memoMark_run hs he (fun {r s'} h => ?_) h
        split at h
        · obtain ⟨h₁, h₂⟩ := app (by omega) hs he h; exact ⟨h₁, h₂.same⟩
        · rename_i hk
          exact markM_run hs hE (markable_of_not_keeps (by rw [keepsHead_head]; simpa using hk)) he hop h
      | proj sn j b =>
        simp only [Expr.proj.sizeOf_spec] at hsz
        dsimp only at h
        split at h
        · obtain ⟨h₁, h₂⟩ := proj (by omega) hs he h; exact ⟨h₁, h₂.same⟩
        · rename_i hk
          exact markM_run hs hE (markable_head (by simpa [isDirect] using hk) fun _ _ h => nomatch h) he hop h
      | letE t v b => exact markM_run hs hE (markable_head rfl fun _ _ h => nomatch h) he hop h
      | _ => exact same h
    · intro e r m s s' hsz hs he h
      rw [markArgsM.eq_def] at h
      cases e with
      | app f a => simp only [Expr.app.sizeOf_spec] at hsz; exact app (by omega) hs he h
      | proj sn j b => simp only [Expr.proj.sizeOf_spec] at hsz; exact proj (by omega) hs he h
      | _ => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, .refl (.refl hs) he⟩

theorem markArgM_run (hE : LoopEnv env) {e r : Expr} {s s' : CState} (hs : CSOK cfg eager env s)
    (he : SpecOK s.loops.specs e 0) (h : markArgM env.find? e s = .ok (r, s')) :
    LStep cfg eager env s s' ∧ SameAs s s' e r :=
  (markArg_run hE _).1 e r s s' (Nat.le_refl _) hs he h

/-! ## Marking a body -/

/-- The head of `r` is `e`'s, but for what is under a projection. -/
@[expose] def SameHead (e r : Expr) : Prop :=
  r.getAppFn = e.getAppFn ∨ ∃ sn j b, r.getAppFn = .proj sn j b

theorem markBody_run (hE : LoopEnv env) : ∀ n : Nat,
    (∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s → SpecOK s.loops.specs e 0 →
      markBodyM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r ∧ SameHead e r) ∧
    (∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s → SpecOK s.loops.specs e 0 →
      markForcedM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r) ∧
    ∀ (e r : Expr) (k : Option Nat) (m : Nat) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s →
      SpecOK s.loops.specs e m → markSpineM env.find? e k s = .ok (r, s') →
      LStep cfg eager env s s' ∧ SameSpine s s' m e r ∧ SameHead e r := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro e <;> intros <;> exfalso <;> cases e <;> simp at *
  | succ n ih =>
    obtain ⟨-, ih₂, ih₃⟩ := ih
    have hS : ∀ (e r : Expr) (k : Option Nat) (m : Nat) (s s' : CState), sizeOf e ≤ n + 1 →
        CSOK cfg eager env s → SpecOK s.loops.specs e m → markSpineM env.find? e k s = .ok (r, s') →
        LStep cfg eager env s s' ∧ SameSpine s s' m e r ∧ SameHead e r := by
      intro e r k m s s' hsz hs he h
      rw [markSpineM.eq_def] at h
      cases e with
      | app f a =>
        simp only [Expr.app.sizeOf_spec] at hsz
        dsimp only at h
        obtain ⟨a', s₁, k', ⟨hst₁, ha⟩, h⟩ : ∃ a' s₁ k', (LStep cfg eager env s s₁ ∧ SameAs s s₁ a a') ∧
            (do let f' ← markSpineM env.find? f k'
                pure (updApp (.app f a) f a f' a') : CheckCM Expr) s₁ = .ok (r, s') := by
          split at h
          · obtain ⟨a', s₁, h₁, h⟩ := run_bind.mp h
            exact ⟨a', s₁, _, ih₂ a a' s s₁ (by omega) hs he.2 h₁, h⟩
          · obtain ⟨a', s₁, h₁, h⟩ := run_bind.mp h
            exact ⟨a', s₁, _, markArgM_run hE hs he.2 h₁, h⟩
        obtain ⟨f', s₂, h₂, h⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        obtain ⟨hst₂, hf, hh⟩ := ih₃ f f' _ (m + 1) s₁ s₂ (by omega) hst₁.ok (he.1.grow hst₁.le) h₂
        rw [updApp_eq]
        refine ⟨hst₁.trans hst₂, ⟨⟨hf.ok, ha.ok.grow hst₂.le⟩, fun as => ?_⟩, hh⟩
        simp only [unspecL]
        rw [unspecL_grow hst₂.le ha.ok, show unspecL s₁.loops.specs a' [] = unspecL s.loops.specs a [] from ha.eq,
          hf.eq, unspecL_grow hst₁.le he.1]
      | proj sn j b =>
        simp only [Expr.proj.sizeOf_spec] at hsz
        dsimp only at h
        obtain ⟨b', s₁, h₁, h⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        obtain ⟨hst, hb⟩ := ih₂ b b' s s₁ (by omega) hs he h₁
        rw [updProj_eq]
        exact ⟨hst, hb.proj sn j m, .inr ⟨sn, j, b', rfl⟩⟩
      | _ => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, .refl (.refl hs) he, .inl rfl⟩
    have hB : ∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n + 1 → CSOK cfg eager env s →
        SpecOK s.loops.specs e 0 → markBodyM env.find? e s = .ok (r, s') →
        LStep cfg eager env s s' ∧ SameAs s s' e r ∧ SameHead e r := by
      intro e r s s' hsz hs he h
      have spine : ∀ {k : Option Nat}, markSpineM env.find? e k s = .ok (r, s') →
          LStep cfg eager env s s' ∧ SameAs s s' e r ∧ SameHead e r := fun h => by
        obtain ⟨h₁, h₂, h₃⟩ := hS e r _ 0 s s' hsz hs he h; exact ⟨h₁, h₂.same, h₃⟩
      rw [markBodyM] at h
      cases hf : e.getAppFn with
      | const c us =>
        simp only [hf] at h
        cases hc : env.find? c with
        | none => simp only [hc] at h; exact spine h
        | some ci => cases ci <;> simp only [hc] at h <;> exact spine h
      | fvar i t =>
        simp only [hf] at h
        obtain ⟨o, s₁, h₁, h⟩ := run_bind.mp h
        obtain ⟨rfl, -⟩ := specHeadM_run h₁
        cases o <;> exact spine h
      | _ => simp only [hf] at h; exact spine h
    refine ⟨hB, fun e r s s' hsz hs he h => ?_, hS⟩
    have body : markBodyM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r := fun h => by
      obtain ⟨h₁, h₂, -⟩ := hB e r s s' hsz hs he h; exact ⟨h₁, h₂⟩
    rw [markForcedM] at h
    cases hf : e.getAppFn with
    | const c us =>
      simp only [hf] at h
      cases hc : env.find? c with
      | none => simp only [hc] at h; exact body h
      | some ci =>
        cases ci with
        | defnInfo =>
          simp only [hc] at h
          split at h
          · exact body h
          · exact markArgM_run hE hs he h
        | _ => simp only [hc] at h; exact body h
    | lam | letE => simp only [hf] at h; exact markArgM_run hE hs he h
    | _ => simp only [hf] at h; exact body h

/-- **Marking a body that is stored** answers a term that stands for the same, and puts no marker at its head. -/
theorem markStored_run (hE : LoopEnv env) {e r : Expr} {s s' : CState} (hs : CSOK cfg eager env s)
    (he : SpecOK s.loops.specs e 0) (h : markStoredM env.find? e s = .ok (r, s')) :
    LStep cfg eager env s s' ∧ SameAs s s' e r ∧ (MarkHead s'.loops.specs r → MarkHead s.loops.specs e) := by
  unfold markStoredM at h
  obtain ⟨r', s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨hst, hsame, hh⟩ := (markBody_run hE _).1 e r' s s₁ (Nat.le_refl _) hs he h₁
  have key : ∀ {s₂ : CState}, LStep cfg eager env s₁ s₂ → s₂.loops.specs = s₁.loops.specs →
      LStep cfg eager env s s₂ ∧ SameAs s s₂ e r' ∧ (MarkHead s₂.loops.specs r' → MarkHead s.loops.specs e) :=
    fun hst₂ heq => ⟨hst.trans hst₂, ⟨by rw [heq]; exact hsame.ok, by rw [heq]; exact hsame.eq⟩, fun hm => by
      rcases hh with hf | ⟨sn, j, b, hf⟩
      · rw [heq] at hm
        obtain ⟨i, sr, hn, hi, hm⟩ := hm
        exact MarkHead.of_grow hst.le he ⟨i, sr, by rw [← hf]; exact hn, hi, hm⟩
      · exact absurd hm (not_markHead (by rw [hf]; rfl))⟩
  rw [run_get_bind] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact key (.refl hst.ok) rfl
  · obtain ⟨_, s₂, h₂, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain rfl := run_modifyLoops.mp h₂
    exact key ⟨hst.ok.setLoops { hst.ok.loops with markC := by intros; simp_all }, .refl _, fun _ => rfl⟩ rfl

/-! ## The arguments that enter a loop -/

theorem isCode_lam {find? : Name → Option ConstantInfo} {e : Expr} (h : isCode find? e = true) :
    ∃ t b, e = .lam t b := by
  cases e with
  | lam t b => exact ⟨t, b, rfl⟩
  | _ => exact nomatch h

theorem markCode_run (hE : LoopEnv env) : ∀ {as rs : List Expr} {s s' : CState}, CSOK cfg eager env s →
    (∀ a ∈ as, SpecOK s.loops.specs a 0) → markCodeM env.find? as s = .ok (rs, s') →
    LStep cfg eager env s s' ∧ (∀ r ∈ rs, SpecOK s'.loops.specs r 0) ∧
      rs.map (unspec s'.loops.specs) = as.map (unspec s.loops.specs)
  | [], rs, s, s', hs, _, h => by
    obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, by simp, rfl⟩
  | a :: as, rs, s, s', hs, ha, h => by
    rw [markCodeM] at h
    have hok := ha a (.head _)
    obtain ⟨r, s₁, ⟨hst₁, hr⟩, h⟩ : ∃ r s₁, (LStep cfg eager env s s₁ ∧ SameAs s s₁ a r) ∧
        (do pure (r :: (← markCodeM env.find? as)) : CheckCM (List Expr)) s₁ = .ok (rs, s') := by
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨t, b, rfl⟩ := isCode_lam ((Bool.and_eq_true _ _).mp hc).1
        obtain ⟨r, s₁, h₁, h⟩ := run_bind.mp h
        exact ⟨r, s₁, markM_run hs hE (markable_head rfl fun _ _ h => nomatch h) hok (fun _ => ⟨_, _, rfl⟩) h₁, h⟩
      · obtain ⟨r, s₁, h₁, h⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
        exact ⟨_, _, ⟨.refl hs, .refl hok⟩, h⟩
    obtain ⟨rs', s₂, h₂, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨hst₂, hoks, heqs⟩ := markCode_run hE hst₁.ok (fun x hx => (ha x (.tail _ hx)).grow hst₁.le) h₂
    refine ⟨hst₁.trans hst₂, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hr.ok.grow hst₂.le
      · exact hoks x hx
    · rw [List.map_cons, List.map_cons, heqs, unspec_grow hst₂.le hr.ok, hr.eq,
        unspec_map_grow hst₁.le fun x hx => ha x (.tail _ hx)]

/-- **The arguments with which a loop is entered** stand for what they stood for. -/
theorem markEntry_run (hE : LoopEnv env) {args rs : Array Expr} {k : Nat} {s s' : CState} (hs : CSOK cfg eager env s)
    (ha : ∀ a ∈ args.toList, SpecOK s.loops.specs a 0) (h : markEntryM env.find? args k s = .ok (rs, s')) :
    LStep cfg eager env s s' ∧ (∀ r ∈ rs.toList, SpecOK s'.loops.specs r 0) ∧
      rs.toList.map (unspec s'.loops.specs) = (args.toList.map (unspec s.loops.specs)).drop k := by
  have hel : (args.extract k args.size).toList = args.toList.drop k := by
    rw [Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by simp)]
  have hok : ∀ a ∈ args.toList.drop k, SpecOK s.loops.specs a 0 := fun a h => ha a (List.mem_of_mem_drop h)
  unfold markEntryM at h
  rw [run_pure_bind] at h
  split at h
  · rw [hel] at h
    obtain ⟨as, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨hst, h₂, h₃⟩ := markCode_run hE hs hok h₁
    exact ⟨hst, h₂, by rw [← List.map_drop]; exact h₃⟩
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨.refl hs, by rw [hel]; exact hok, by rw [hel, List.map_drop]⟩

/-! ## How deep markers nest at the head

A marker that fires may leave what it stands for as it is.  Its term, normalised, has no marker at the head, but
its head can be a variable, and the marker's argument for that has one.  So the nesting gets smaller. -/

/-- The nesting of markers at the head of the spine `e`, `ds` being the nestings of further arguments. -/
@[expose] def markDepthL (S : Array SpecRec) : Expr → List Nat → Nat
  | .app f a, ds => markDepthL S f (markDepthL S a [] :: ds)
  | .fvar i ty, ds =>
    match (specNum? (.fvar i ty)).bind (S[·]?) with
    | some sr => if sr.mark.isSome then (ds.take sr.k).foldl max 0 + 1 else 0
    | none => 0
  | _, _ => 0

/-- The nesting of markers at the head of `e`: `0` without one, else one more than the deepest of its arguments. -/
abbrev markDepth (S : Array SpecRec) (e : Expr) : Nat := markDepthL S e []

theorem markDepthL_mkAppN : ∀ (as : List Expr) (e : Expr) (ds : List Nat),
    markDepthL S (mkAppN e as) ds = markDepthL S e (as.map (markDepth S) ++ ds)
  | [], _, _ => rfl
  | a :: as, e, ds => by rw [mkAppN, markDepthL_mkAppN as]; rfl

/-- Further arguments do not count. -/
theorem markDepthL_append : ∀ {e : Expr} {ds : List Nat}, SpecOK S e ds.length → ∀ es : List Nat,
    markDepthL S e (ds ++ es) = markDepthL S e ds := by
  intro e
  induction e with
  | app f a ihf _ => intro ds h es; exact ihf (ds := markDepthL S a [] :: ds) h.1 es
  | fvar i ty =>
    intro ds h es
    simp only [markDepthL]
    cases hj : specNum? (.fvar i ty) with
    | none => rfl
    | some j =>
      obtain ⟨sr, hs, hn⟩ := h j hj
      simp only [Option.bind_some, hs]
      rw [List.take_append_of_le_length (Nat.le_trans sr.k_le_need hn)]
  | _ => intro ds _ es; rfl

theorem markDepth_mkAppN {e : Expr} (h : SpecOK S e 0) (as : List Expr) :
    markDepth S (mkAppN e as) = markDepth S e := by
  rw [markDepth, markDepthL_mkAppN, List.append_nil]
  exact markDepthL_append (ds := []) h _

theorem markDepthL_grow {S' : Array SpecRec} (hS : SpecsLe S S') : ∀ {e : Expr} {n : Nat}, SpecOK S e n →
    ∀ ds : List Nat, markDepthL S' e ds = markDepthL S e ds := by
  intro e
  induction e with
  | app f a ihf iha => intro n h ds; simp only [markDepthL, ihf h.1, iha h.2]
  | fvar i ty =>
    intro n h ds
    simp only [markDepthL]
    cases hj : specNum? (.fvar i ty) with
    | none => rfl
    | some j =>
      obtain ⟨sr, hs, _⟩ := h j hj
      simp only [Option.bind_some, hs, hS j sr hs]
  | _ => intro n _ ds; rfl

/-- Without a marker at the head it is zero. -/
theorem markDepthL_zero : ∀ {e : Expr}, ¬ MarkHead S e → ∀ ds : List Nat, markDepthL S e ds = 0 := by
  intro e
  induction e with
  | app f a ihf _ => intro h ds; exact ihf h _
  | fvar i ty =>
    intro h ds
    simp only [markDepthL]
    cases hj : specNum? (.fvar i ty) with
    | none => rfl
    | some j =>
      cases hs : S[j]? with
      | none => simp [hs]
      | some sr =>
        simp only [Option.bind_some, hs]
        refine ite_eq_right fun hm => h ⟨j, sr, hj, hs, fun h => ?_⟩
        rw [h] at hm; exact nomatch hm
  | _ => intro _ ds; rfl

theorem le_foldl_max_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldl max 0 :=
  (le_foldl_max id l 0).2 x h

/-- With one it is not. -/
theorem MarkHead.depth_pos {e : Expr} (h : MarkHead S e) : 0 < markDepth S e := by
  obtain ⟨i, sr, hn, hi, hm⟩ := h
  rw [← mkAppN_getApp e, markDepth, markDepthL_mkAppN, List.append_nil]
  cases hf : e.getAppFn with
  | fvar k ty =>
    rw [hf] at hn
    simp only [markDepthL, hn, Option.bind_some, hi]
    rw [ite_eq_left (Option.isSome_iff_ne_none.mpr hm)]
    exact Nat.succ_pos _
  | _ => rw [hf] at hn; simp [specNum?] at hn

/-- At a marker, that of its parameters' values is smaller. -/
theorem markDepth_param {i : Nat} {sr : SpecRec} {e : Expr} (hn : specNum? e.getAppFn = some i) (hi : S[i]? = some sr)
    (hm : sr.mark ≠ none) : ∀ a ∈ e.getAppArgs.take sr.k, markDepth S a < markDepth S e := by
  intro a ha
  have he : markDepth S e = ((e.getAppArgs.map (markDepth S)).take sr.k).foldl max 0 + 1 := by
    conv => lhs; rw [← mkAppN_getApp e]
    rw [markDepth, markDepthL_mkAppN, List.append_nil]
    cases hf : e.getAppFn with
    | fvar k ty =>
      rw [hf] at hn
      simp only [markDepthL, hn, Option.bind_some, hi]
      exact ite_eq_left (Option.isSome_iff_ne_none.mpr hm)
    | _ => rw [hf] at hn; simp [specNum?] at hn
  rw [he, ← List.map_take]
  exact Nat.lt_succ_of_le (le_foldl_max_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- A body without a marker at its head, at values: as deep as the value at its head, if that is a variable. -/
theorem markDepth_instantiateLift {vs : List Expr} {n : Nat} (hv : ∀ v ∈ vs, SpecOK S v 0)
    (hd : ∀ v ∈ vs, markDepth S v < n) (h0 : 0 < n) {w : Expr} (hm : ¬ MarkHead S w) :
    markDepth S (w.instantiateLift vs) < n := by
  by_cases hb : ∃ j, w.getAppFn = .bvar j
  · obtain ⟨j, hj⟩ := hb
    have hwe : w = mkAppN (.bvar j) w.getAppArgs := by rw [← hj, mkAppN_getApp]
    rw [hwe, instantiateLift_mkAppN]
    have hok : SpecOK S ((Expr.bvar j).instantiateLift vs) 0 := SpecOK.instantiateLift hv 0 (by trivial)
    rw [markDepth_mkAppN hok]
    simp only [Expr.instantiateLift, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    split
    · rename_i hl
      rw [liftLooseBVars_amount_zero]
      exact hd _ (List.getElem_mem hl)
    · exact h0
  · have hf := getAppFn_instantiateLift' (vs := vs) (c := 0) fun j hj => hb ⟨j, hj⟩
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (markDepthL_zero (fun h => hm ?_) [])) h0
    obtain ⟨i, sr, hn, hi, hmk⟩ := h
    rw [hf] at hn
    refine ⟨i, sr, ?_, hi, hmk⟩
    cases hg : w.getAppFn with
    | fvar k ty => rw [hg] at hn; exact hn
    | bvar j => exact absurd ⟨j, hg⟩ hb
    | _ => rw [hg] at hn; simp [Expr.instantiateLift, specNum?] at hn

end ConLeche.Cached
