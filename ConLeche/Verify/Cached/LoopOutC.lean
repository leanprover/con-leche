module

public import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Cached.LoopStateC
import Std.Data.HashMap.Lemmas

public section

/-!
# Leaving `whnf`'s loop: `unspecM` computes `unspec`

The memoized walk `unspecGo` answers the unfolded spine (`unspecL`), or `none` where nothing
changed, and keeps its two memos right (`OutOK`).
-/

namespace ConLeche.Cached

open ConLeche Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {S : Array SpecRec}

/-! ## Terms that mention none -/

/-- The cached word knows the terms that mention no specialised recursor. -/
theorem unspecL_of_not_mentions : ∀ {e : Expr}, mentionsSpec e = false → ∀ as : List Expr,
    unspecL S e as = mkAppN e as := by
  have key : ∀ {e : Expr}, e.fvarBRaw < satRange → ∀ as : List Expr,
      unspecL S e as = mkAppN e as := by
    intro e
    induction e with
    | app f a ihf iha =>
      intro h as
      rw [fvarBRaw_app] at h
      simp only [unspecL, ihf (by omega), iha (by omega), mkAppN]
    | fvar i ty =>
      intro h as
      rw [fvarBRaw_fvar] at h
      have hn : specNum? (.fvar i ty) = none := by
        unfold specNum?
        split
        · rename_i i' j t he
          obtain ⟨rfl, -⟩ := Expr.fvar.inj he
          rw [ite_eq_right]
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro _
          simp only [specBase, satRange] at *
          omega
        · rfl
      simp only [unspecL, hn, Option.bind_none]
    | lam t b ih₁ ih₂ =>
      intro h as; rw [fvarBRaw_lam] at h
      simp only [unspecL, ih₁ (by omega), ih₂ (by omega)]; rfl
    | forallE t b ih₁ ih₂ =>
      intro h as; rw [fvarBRaw_forallE] at h
      simp only [unspecL, ih₁ (by omega), ih₂ (by omega)]; rfl
    | letE t v b ih₁ ih₂ ih₃ =>
      intro h as; rw [fvarBRaw_letE] at h
      simp only [unspecL, ih₁ (by omega), ih₂ (by omega), ih₃ (by omega)]; rfl
    | proj sn i b ih =>
      intro h as; rw [fvarBRaw_proj] at h
      simp only [unspecL, ih h]; rfl
    | _ => intro _ as; rfl
  intro e h as
  refine key ?_ as
  have hlt := fvarBRaw_lt e
  simp only [mentionsSpec, beq_eq_false_iff_ne, ne_eq] at h
  simp only [satRange] at *
  omega

/-! ## The walk -/

/-- The walk's memos are right. -/
structure OutOK (S : Array SpecRec)
    (m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr) : Prop where
  out : ∀ (e : Expr) (r : Option Expr), m.1[e]? = some r → SpecOK S e 0 ∧ r.getD e = unspec S e
  back : ∀ (e e' : Expr), m.2[e]? = some e' → SpecOK S e' 0 ∧ unspec S e' = e ∧ mentionsSpec e' = true

/-- What the walk answers at the spine `e as`: the unfolded spine, or `none` where it is the spine
itself and no argument has changed. -/
@[expose] def OutAns (S : Array SpecRec) (e : Expr) (args : List (Expr × Bool)) :
    Option Expr → Prop
  | some t => t = unspecL S e (args.map (·.1))
  | none => unspecL S e (args.map (·.1)) = mkAppN e (args.map (·.1)) ∧ args.all (!·.2) = true

theorem OutAns.getD {e : Expr} {r : Option Expr} (h : OutAns S e [] r) : r.getD e = unspec S e := by
  cases r with
  | some t => exact h
  | none => exact h.1.symm

theorem OutOK.record {m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr} (hm : OutOK S m)
    {e : Expr} {r : Option Expr} (he : SpecOK S e 0) (hms : mentionsSpec e = true)
    (hr : r.getD e = unspec S e) : OutOK S (recordOut e r m) := by
  obtain ⟨o, i⟩ := m
  refine ⟨fun e' r' h => ?_, fun e' e'' h => ?_⟩
  · simp only [recordOut, Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i hb
      obtain rfl := eq_of_beq hb
      obtain rfl := Option.some.inj h
      exact ⟨he, hr⟩
    · exact hm.out e' r' h
  · cases r with
    | none => exact hm.back e' e'' h
    | some t =>
      simp only [recordOut, Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i hb
        obtain rfl := eq_of_beq hb
        obtain rfl := Option.some.inj h
        exact ⟨he, hr.symm, hms⟩
      · exact hm.back e' e'' h

/-- The head's answer applied to the arguments (`unspecGo.spine`), at a head that is no
application. -/
theorem outAns_spine {e : Expr} {args : List (Expr × Bool)} {r : Option Expr}
    (h : ∀ as, unspecL S e as = mkAppN (r.getD e) as) :
    OutAns S e args (unspecGo.spine e args r) := by
  unfold unspecGo.spine
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact ⟨h _, hc⟩
  · exact (h _).symm

/-- Values read off an array, closed ones by the plain walk: one substitution. -/
theorem instRevRangeAt_eq {opn : Bool} {t : Expr} {args : Array Expr} {k : Nat}
    (h : opn = false → ∀ a ∈ args.toList.take k, a.looseBVarsBounded 0 = true) :
    instRevRangeAt opn t args 0 k = t.instantiateLift (args.toList.take k).reverse := by
  unfold instRevRangeAt
  have hx : (args.extract 0 k).toList = args.toList.take k := by simp
  split
  · rw [instantiateLiftC_spec, hx]
  · rename_i ho
    rw [instantiateRevRange_spec, hx, instantiateLift_eq_instantiateList]
    exact fun v hv => h (by simpa using ho) v (List.mem_reverse.mp hv)

theorem any_isOpen_false {args : Array Expr} (h : args.any isOpen = false) :
    ∀ a ∈ args.toList, a.looseBVarsBounded 0 = true := by
  intro a ha
  rw [Array.any_eq_false'] at h
  exact isOpen_false.mp (by simpa using h a (Array.mem_toList_iff.mp ha))

/-- `SpecRec.unfold` is `SpecRec.term`. -/
theorem SpecRec.unfold_eq {sr : SpecRec} (ho : sr.out.looseBVarsBounded sr.k = true)
    {args : Array Expr} : sr.unfold args = sr.term args.toList := by
  have hf : (if sr.k = 0 then sr.out else instRevRangeAt (args.any isOpen) sr.out args 0 sr.k) =
      sr.out.instantiateLift (args.toList.take sr.k).reverse := by
    split
    · rename_i hk
      rw [instantiateLift_eq_self (by rwa [hk] at ho)]
    · exact instRevRangeAt_eq fun hx a ha => any_isOpen_false hx a (List.mem_of_mem_take ha)
  have hkm : sr.k ≤ sr.majorPos + 1 := by unfold SpecRec.majorPos; omega
  have hall : args.toList.take args.size = args.toList := List.take_of_length_le (by simp)
  unfold SpecRec.unfold
  simp only [hf, mkAppRange_eq, hall]
  unfold SpecRec.term
  simp only
  split
  · rename_i hp
    rw [List.isEmpty_iff.mp hp, projChain, List.foldl_nil, ← mkAppN_append]
    congr 1
    rw [List.drop_take]
    conv => rhs; rw [← List.take_append_drop (sr.majorPos + 1 - sr.k) (args.toList.drop sr.k)]
    rw [List.drop_drop, show sr.k + (sr.majorPos + 1 - sr.k) = sr.majorPos + 1 by omega]
  · rw [List.drop_take]

abbrev OutM := StateM (Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr)

theorem outM_bind {α β : Type} (x : OutM α) (f : α → OutM β)
    (m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr) :
    (x >>= f) m = f (x m).1 (x m).2 := rfl

theorem memoOut_ok {e : Expr} {x : OutM (Option Expr)}
    {m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr} (he : SpecOK S e 0)
    (hms : mentionsSpec e = true) (hm : OutOK S m)
    (hx : (x m).1.getD e = unspec S e ∧ OutOK S (x m).2) :
    (memoOut e x m).1.getD e = unspec S e ∧ OutOK S (memoOut e x m).2 := by
  unfold memoOut
  rw [outM_bind]
  show (_ : Option Expr × _).1.getD e = _ ∧ _
  have hget : (get : OutM _) m = (m, m) := rfl
  rw [hget]
  cases h : m.1[e]? with
  | some r =>
    exact ⟨(hm.out e r h).2, hm⟩
  | none =>
    exact ⟨hx.1, hx.2.record he hms hx.1⟩

/-- An application's answer, from its parts'. -/
theorem outAns_app {f a : Expr} {args : List (Expr × Bool)} {a' r : Option Expr}
    (ha : OutAns S a [] a') (hr : OutAns S f ((a'.getD a, a'.isSome) :: args) r) :
    OutAns S (.app f a) args r := by
  have h1 := ha.getD
  cases r with
  | some t => simpa [OutAns, unspecL, h1] using hr
  | none =>
    simp only [OutAns, List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true',
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hr
    obtain ⟨h₂, rfl, h₃⟩ := hr
    refine ⟨?_, h₃⟩
    simp only [Option.getD_none] at h₂ h1
    simp only [unspecL, ← h1, h₂, mkAppN]

theorem outAns_nil {e : Expr} {r : Option Expr} (h : r.getD e = unspec S e) : OutAns S e [] r := by
  cases r with
  | some t => exact h
  | none => exact ⟨h.symm, rfl⟩

theorem unspecGo_ans (hS : OutsOK S) : ∀ (e : Expr) (args : List (Expr × Bool))
    (m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr), SpecOK S e args.length →
    OutOK S m → OutAns S e args (unspecGo S e args m).1 ∧ OutOK S (unspecGo S e args m).2 := by
  -- a node that is no application, from its own answer
  have node : ∀ {e : Expr} {args : List (Expr × Bool)} {x : OutM (Option Expr)}
      {m : Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr}, SpecOK S e 0 →
      mentionsSpec e = true → OutOK S m → (∀ as, unspecL S e as = mkAppN (unspec S e) as) →
      (x m).1.getD e = unspec S e ∧ OutOK S (x m).2 →
      OutAns S e args ((memoOut e x >>= fun r => pure (unspecGo.spine e args r) : OutM _) m).1 ∧
        OutOK S ((memoOut e x >>= fun r => pure (unspecGo.spine e args r) : OutM _) m).2 := by
    intro e args x m he hms hm hsp hx
    have := memoOut_ok he hms hm hx
    exact ⟨outAns_spine (r := (memoOut e x m).1) fun as => by rw [this.1]; exact hsp as, this.2⟩
  intro e
  induction e with
  | app f a ihf iha =>
    intro args m he hm
    rw [unspecGo]
    split
    · rename_i hms
      exact ⟨outAns_spine (r := none) (unspecL_of_not_mentions (by simpa using hms)), hm⟩
    · rename_i hms
      have ha := iha [] m he.2 hm
      have step : ∀ args : List (Expr × Bool), SpecOK S f (args.length + 1) →
          OutAns S (.app f a) args ((do
            let a' ← unspecGo S a []
            unspecGo S f ((a'.getD a, a'.isSome) :: args) : OutM _) m).1 ∧
          OutOK S ((do
            let a' ← unspecGo S a []
            unspecGo S f ((a'.getD a, a'.isSome) :: args) : OutM _) m).2 := fun args hf => by
        have := ihf ((((unspecGo S a []) m).1.getD a, ((unspecGo S a []) m).1.isSome) :: args) _ hf ha.2
        exact ⟨outAns_app ha.1 this.1, this.2⟩
      split
      · rename_i hemp
        obtain rfl := List.isEmpty_iff.mp hemp
        have h1 := step [] he.1
        have h2 := memoOut_ok (e := .app f a) he (by simpa using hms) hm ⟨h1.1.getD, h1.2⟩
        exact ⟨outAns_nil h2.1, h2.2⟩
      · exact step args he.1
  | fvar i ty =>
    intro args m he hm
    rw [unspecGo]
    split
    · rename_i hms
      exact ⟨outAns_spine (r := none) (unspecL_of_not_mentions (by simpa using hms)), hm⟩
    · cases hj : specNum? (.fvar i ty) with
      | none =>
        exact ⟨outAns_spine (r := none) fun as => by simp only [unspecL, hj, Option.bind_none]; rfl, hm⟩
      | some j =>
        obtain ⟨sr, hs, hn⟩ := he j hj
        simp only [Option.bind_some, hs]
        refine ⟨?_, hm⟩
        show sr.unfold _ = unspecL S _ _
        simp only [unspecL, hj, Option.bind_some, hs]
        exact sr.unfold_eq (hS j sr hs)
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro args m he hm
    rw [unspecGo]
    split
    · rename_i hms
      exact ⟨outAns_spine (r := none) (unspecL_of_not_mentions (by simpa using hms)), hm⟩
    · rename_i hms
      refine node he (by simpa using hms) hm (fun as => by simp only [unspecL]; rfl) ?_
      have h₁ := ih₁ [] m he.1 hm
      have h₂ := ih₂ [] _ he.2 h₁.2
      refine ⟨?_, h₂.2⟩
      have g₁ := h₁.1.getD
      have g₂ := h₂.1.getD
      show (if _ then _ else _ : Option Expr).getD _ = _
      split
      · rename_i hn
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
        rw [hn.1] at g₁; rw [hn.2] at g₂
        simp only [Option.getD_none] at g₁ g₂ ⊢
        simp only [unspec, unspecL, mkAppN, ← g₁, ← g₂]
      · simp only [Option.getD_some, unspec, unspecL, mkAppN, g₁, g₂]
  | letE t v b ih₁ ih₂ ih₃ =>
    intro args m he hm
    rw [unspecGo]
    split
    · rename_i hms
      exact ⟨outAns_spine (r := none) (unspecL_of_not_mentions (by simpa using hms)), hm⟩
    · rename_i hms
      refine node he (by simpa using hms) hm (fun as => by simp only [unspecL]; rfl) ?_
      have h₁ := ih₁ [] m he.1 hm
      have h₂ := ih₂ [] _ he.2.1 h₁.2
      have h₃ := ih₃ [] _ he.2.2 h₂.2
      refine ⟨?_, h₃.2⟩
      have g₁ := h₁.1.getD
      have g₂ := h₂.1.getD
      have g₃ := h₃.1.getD
      show (if _ then _ else _ : Option Expr).getD _ = _
      split
      · rename_i hn
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
        rw [hn.1.1] at g₁; rw [hn.1.2] at g₂; rw [hn.2] at g₃
        simp only [Option.getD_none] at g₁ g₂ g₃ ⊢
        simp only [unspec, unspecL, mkAppN, ← g₁, ← g₂, ← g₃]
      · simp only [Option.getD_some, unspec, unspecL, mkAppN, g₁, g₂, g₃]
  | proj sn i b ih =>
    intro args m he hm
    rw [unspecGo]
    split
    · rename_i hms
      exact ⟨outAns_spine (r := none) (unspecL_of_not_mentions (by simpa using hms)), hm⟩
    · rename_i hms
      refine node he (by simpa using hms) hm (fun as => by simp only [unspecL]; rfl) ?_
      have h₁ := ih [] m he hm
      refine ⟨?_, h₁.2⟩
      have g₁ := h₁.1.getD
      show (Option.map _ _ : Option Expr).getD _ = _
      cases hr : ((unspecGo S b []) m).1 with
      | none => rw [hr] at g₁; simp only [Option.getD_none] at g₁; simp [unspec, unspecL, mkAppN, ← g₁]
      | some t => rw [hr] at g₁; simp only [Option.getD_some] at g₁; simp [unspec, unspecL, mkAppN, g₁]
  | _ =>
    intro args m he hm
    rw [unspecGo]
    split
    · rename_i hms
      exact ⟨outAns_spine (r := none) (unspecL_of_not_mentions (by simpa using hms)), hm⟩
    · exact ⟨outAns_spine (r := none) fun as => rfl, hm⟩

/-! ## `unspecM` -/

/-- The state differs in the two memos of `unspecM` alone. -/
@[expose] def OutOnly (s s' : CState) : Prop :=
  ∃ o i, s' = { s with loops := { s.loops with outC := o, inC := i } }

/-- **`unspecM` answers the unfolded term.** -/
theorem unspecM_run {e r : Expr} {s s' : CState} (hs : CSOK cfg eager env s)
    (he : SpecOK s.loops.specs e 0) (h : unspecM e s = .ok (r, s')) :
    r = unspec s.loops.specs e ∧ CSOK cfg eager env s' ∧ OutOnly s s' := by
  unfold unspecM at h
  obtain ⟨t, s₁, h₁, h₂⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_get.mp h₁
  split at h₂
  · rename_i hemp
    obtain ⟨rfl, rfl⟩ := run_pure.mp h₂
    have hS : s.loops.specs = #[] := by simpa using hemp
    refine ⟨?_, hs, _, _, rfl⟩
    -- with no recursor, a well-formed term mentions none
    have key : ∀ {e : Expr} {n : Nat}, SpecOK #[] e n → ∀ as, unspecL #[] e as = mkAppN e as := by
      intro e
      induction e with
      | app f a ihf iha => intro n h as; simp only [unspecL, ihf h.1, iha h.2, mkAppN]
      | fvar i ty =>
        intro n h as
        cases hj : specNum? (.fvar i ty) with
        | none => simp only [unspecL, hj, Option.bind_none]
        | some j => obtain ⟨sr, hs, -⟩ := h j hj; simp at hs
      | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
        intro n h as; simp only [unspecL, ih₁ h.1, ih₂ h.2]; rfl
      | letE t v b ih₁ ih₂ ih₃ =>
        intro n h as; simp only [unspecL, ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2]; rfl
      | proj sn i b ih => intro n h as; simp only [unspecL, ih h]; rfl
      | _ => intro n _ as; rfl
    rw [hS] at he ⊢
    exact (key he []).symm
  · have hm : OutOK s.loops.specs (s.loops.outC, s.loops.inC) :=
      ⟨hs.loops.outC, hs.loops.inC⟩
    have := unspecGo_ans hs.loops.outs e [] _ he hm
    cases h₂
    exact ⟨this.1.getD, hs.setLoops { hs.loops with outC := this.2.out, inC := this.2.back }, _, _, rfl⟩

end ConLeche.Cached
