module

public import ConLeche.Cached.LoopSpec
public import ConLeche.Verify.OpenLe
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.OpsC

public section

/-!
# What a term of `whnf`'s loop stands for

Inside its loop, `whnf` works on terms that mention specialised recursors
(`ConLeche/Cached/LoopSpec.lean`).  `unspec S e` is the term with each of them unfolded, the
recursors being `S`: the term the pure core sees.  It is a function on terms that are well formed
(`SpecOK`: each specialised recursor exists and has the arguments its constant always has), and
commutes there with application, substitution and more recursors.
-/

namespace ConLeche.Cached

open ConLeche Expr

/-- `R as`, for `R` the constant of `sr`, as the recursor's application (`SpecRec.unfold`). -/
@[expose] def SpecRec.term (sr : SpecRec) (as : List Expr) : Expr :=
  let f := sr.out.instantiateLift (as.take sr.k).reverse
  if sr.projs.isEmpty then mkAppN f (as.drop sr.k)
  else
    mkAppN (sr.projs.foldl (fun e (p : Name × Nat) => .proj p.1 p.2 e)
        (mkAppN f ((as.drop sr.k).take (sr.majorPos + 1 - sr.k))))
      (as.drop (sr.majorPos + 1))

/-- The spine `e as` with the specialised recursors `S` in `e` unfolded (`as` are unfolded). -/
@[expose] def unspecL (S : Array SpecRec) : Expr → List Expr → Expr
  | .app f a, as => unspecL S f (unspecL S a [] :: as)
  | .fvar i ty, as =>
    match (specNum? (.fvar i ty)).bind (S[·]?) with
    | some sr => sr.term as
    | none => mkAppN (.fvar i ty) as
  | .lam t b, as => mkAppN (.lam (unspecL S t []) (unspecL S b [])) as
  | .forallE t b, as => mkAppN (.forallE (unspecL S t []) (unspecL S b [])) as
  | .letE t v b, as => mkAppN (.letE (unspecL S t []) (unspecL S v []) (unspecL S b [])) as
  | .proj sn i b, as => mkAppN (.proj sn i (unspecL S b [])) as
  | .bvar i, as => mkAppN (.bvar i) as
  | .sort u, as => mkAppN (.sort u) as
  | .const c us, as => mkAppN (.const c us) as
  | .lit l, as => mkAppN (.lit l) as

/-- **The term with its specialised recursors unfolded.** -/
abbrev unspec (S : Array SpecRec) (e : Expr) : Expr := unspecL S e []

/-- Every specialised recursor in the spine `e`, applied to `n` more arguments, is one of `S` and has
the arguments it needs. -/
@[expose] def SpecOK (S : Array SpecRec) : Expr → Nat → Prop
  | .app f a, n => SpecOK S f (n + 1) ∧ SpecOK S a 0
  | .fvar i ty, n => ∀ j, specNum? (.fvar i ty) = some j → ∃ sr, S[j]? = some sr ∧ sr.need ≤ n
  | .lam t b, _ | .forallE t b, _ => SpecOK S t 0 ∧ SpecOK S b 0
  | .letE t v b, _ => SpecOK S t 0 ∧ SpecOK S v 0 ∧ SpecOK S b 0
  | .proj _ _ b, _ => SpecOK S b 0
  | _, _ => True

/-- What the unfolding needs of the recursors: the recursor at its prefix has the parameters as its
only loose variables. -/
@[expose] def OutsOK (S : Array SpecRec) : Prop :=
  ∀ (j : Nat) (sr : SpecRec), S[j]? = some sr → sr.out.looseBVarsBounded sr.k = true

variable {S S' : Array SpecRec}

theorem SpecRec.k_le_need (sr : SpecRec) : sr.k ≤ sr.need := by
  unfold SpecRec.need SpecRec.majorPos; split <;> omega

theorem SpecRec.term_append (sr : SpecRec) {as : List Expr} (h : sr.need ≤ as.length)
    (bs : List Expr) : sr.term (as ++ bs) = mkAppN (sr.term as) bs := by
  have hk := Nat.le_trans sr.k_le_need h
  unfold SpecRec.term SpecRec.need at *
  simp only [List.take_append_of_le_length hk, List.drop_append_of_le_length hk]
  split
  · rw [mkAppN_append]
  · rename_i hp
    rw [ite_eq_right hp] at h
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega),
      List.drop_append_of_le_length h, mkAppN_append]

theorem unspecL_append : ∀ {e : Expr} {as : List Expr}, SpecOK S e as.length → ∀ (bs : List Expr),
    unspecL S e (as ++ bs) = mkAppN (unspecL S e as) bs := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro as h bs
    simp only [unspecL]
    exact ihf (as := unspecL S a [] :: as) (by simpa using h.1) bs
  | fvar i ty =>
    intro as h bs
    simp only [unspecL]
    cases hj : specNum? (.fvar i ty) with
    | none => simp [mkAppN_append]
    | some j =>
      obtain ⟨sr, hs, hn⟩ := h j hj
      simp only [Option.bind_some, hs]
      exact sr.term_append hn bs
  | _ => intro as _ bs; simp only [unspecL, mkAppN_append]

theorem SpecOK.mono : ∀ {e : Expr} {n m : Nat}, SpecOK S e n → n ≤ m → SpecOK S e m := by
  intro e
  induction e with
  | app f a ihf _ => intro n m h hle; exact ⟨ihf h.1 (by omega), h.2⟩
  | fvar i ty =>
    intro n m h hle j hj
    obtain ⟨sr, hs, hn⟩ := h j hj
    exact ⟨sr, hs, by omega⟩
  | _ => intro n m h _; exact h

theorem unspecL_eq {e : Expr} (h : SpecOK S e 0) (as : List Expr) :
    unspecL S e as = mkAppN (unspec S e) as := by
  have := unspecL_append (S := S) (e := e) (as := []) h as
  simpa using this

theorem unspec_app {f a : Expr} (h : SpecOK S f 0) :
    unspec S (.app f a) = .app (unspec S f) (unspec S a) := by
  show unspecL S f [unspecL S a []] = _
  rw [unspecL_eq h]; rfl

theorem unspecL_map (e : Expr) : ∀ (as : List Expr) (bs : List Expr),
    unspecL S (mkAppN e as) bs = unspecL S e (as.map (unspec S) ++ bs) := by
  intro as
  induction as generalizing e with
  | nil => intro bs; rfl
  | cons a as ih => intro bs; rw [mkAppN, ih]; simp only [unspecL, List.map_cons, List.cons_append]

theorem unspec_mkAppN {e : Expr} (h : SpecOK S e 0) (as : List Expr) :
    unspec S (mkAppN e as) = mkAppN (unspec S e) (as.map (unspec S)) := by
  rw [unspec, unspecL_map, List.append_nil, unspecL_eq h]

theorem SpecOK_mkAppN : ∀ {as : List Expr} {e : Expr} {n : Nat},
    SpecOK S (mkAppN e as) n ↔ SpecOK S e (as.length + n) ∧ ∀ a ∈ as, SpecOK S a 0
  | [], e, n => by simp [mkAppN]
  | a :: as, e, n => by
    rw [mkAppN, SpecOK_mkAppN]
    simp only [SpecOK, List.length_cons, List.forall_mem_cons,
      show as.length + n + 1 = as.length + 1 + n by omega, and_assoc]

/-! ## Terms from outside -/

theorem specNum?_WScoped {d : Nat} {e : Expr} (h : WScoped d e) : specNum? e = none := by
  unfold specNum?
  split
  · simp only [WScoped] at h
    rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)]
  · rfl

/-- **A well-scoped term mentions no specialised recursor.** -/
theorem unspecL_WScoped : ∀ {e : Expr} {d : Nat}, WScoped d e → ∀ (as : List Expr),
    unspecL S e as = mkAppN e as := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d h as
    simp only [WScoped] at h
    simp only [unspecL, ihf h.1, iha h.2, mkAppN]
  | fvar i ty => intro d h as; simp only [unspecL, specNum?_WScoped h, Option.bind_none]
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro d h as; simp only [WScoped] at h; simp only [unspecL, ih₁ h.1, ih₂ h.2]; rfl
  | letE t v b ih₁ ih₂ ih₃ =>
    intro d h as; simp only [WScoped] at h; simp only [unspecL, ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2]; rfl
  | proj sn i b ih => intro d h as; simp only [WScoped] at h; simp only [unspecL, ih h]; rfl
  | _ => intro d h as; rfl

theorem unspec_WScoped {e : Expr} {d : Nat} (h : WScoped d e) : unspec S e = e :=
  unspecL_WScoped h []

theorem SpecOK_WScoped : ∀ {e : Expr} {d : Nat}, WScoped d e → ∀ n, SpecOK S e n := by
  intro e
  induction e with
  | app f a ihf iha => intro d h n; simp only [WScoped] at h; exact ⟨ihf h.1 _, iha h.2 _⟩
  | fvar i ty => intro d h n j hj; rw [specNum?_WScoped h] at hj; exact nomatch hj
  | _ => intro d h n; simp_all [SpecOK, WScoped]; try grind

/-! ## More recursors -/

/-- `S'` has the recursors of `S`, at their numbers. -/
@[expose] def SpecsLe (S S' : Array SpecRec) : Prop :=
  ∀ (j : Nat) (sr : SpecRec), S[j]? = some sr → S'[j]? = some sr

theorem SpecsLe.refl (S : Array SpecRec) : SpecsLe S S := fun _ _ h => h

theorem SpecsLe.trans {S'' : Array SpecRec} (h₁ : SpecsLe S S') (h₂ : SpecsLe S' S'') :
    SpecsLe S S'' := fun j sr h => h₂ j sr (h₁ j sr h)

theorem SpecsLe.push (S : Array SpecRec) (sr : SpecRec) : SpecsLe S (S.push sr) := by
  intro j sr' h
  rw [Array.getElem?_push]
  split
  · rename_i hj; subst hj; simp at h
  · exact h

theorem SpecOK.grow (hS : SpecsLe S S') : ∀ {e : Expr} {n : Nat}, SpecOK S e n → SpecOK S' e n := by
  intro e
  induction e with
  | fvar i ty =>
    intro n h j hj
    obtain ⟨sr, hs, hn⟩ := h j hj
    exact ⟨sr, hS j sr hs, hn⟩
  | _ => intro n h; simp_all [SpecOK]

theorem unspecL_grow (hS : SpecsLe S S') : ∀ {e : Expr} {n : Nat}, SpecOK S e n → ∀ (as : List Expr),
    unspecL S' e as = unspecL S e as := by
  intro e
  induction e with
  | app f a ihf iha => intro n h as; simp only [unspecL, ihf h.1, iha h.2]
  | fvar i ty =>
    intro n h as
    simp only [unspecL]
    cases hj : specNum? (.fvar i ty) with
    | none => rfl
    | some j =>
      obtain ⟨sr, hs, _⟩ := h j hj
      simp only [Option.bind_some, hs, hS j sr hs]
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ => intro n h as; simp only [unspecL, ih₁ h.1, ih₂ h.2]
  | letE t v b ih₁ ih₂ ih₃ =>
    intro n h as; simp only [unspecL, ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2]
  | proj sn i b ih => intro n h as; simp only [unspecL, ih h]
  | _ => intro n _ as; rfl

theorem unspec_grow (hS : SpecsLe S S') {e : Expr} {n : Nat} (h : SpecOK S e n) :
    unspec S' e = unspec S e := unspecL_grow hS h []

/-! ## Substitution -/

theorem foldl_proj_instantiateLift (us : List Expr) (c : Nat) : ∀ (ps : List (Name × Nat)) (e : Expr),
    (ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) e).instantiateLift us c =
      ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) (e.instantiateLift us c)
  | [], _ => rfl
  | p :: ps, e => foldl_proj_instantiateLift us c ps (.proj p.1 p.2 e)

theorem SpecRec.term_instantiateLift {sr : SpecRec} (ho : sr.out.looseBVarsBounded sr.k = true)
    {as : List Expr} (h : sr.k ≤ as.length) (us : List Expr) (c : Nat) :
    (sr.term as).instantiateLift us c = sr.term (as.map (instantiateLift · us c)) := by
  have hin := instantiateLift_inner us (as.take sr.k).reverse c sr.out 0
    (looseBVarsBounded_le ho (by simp; omega))
  rw [Nat.add_zero] at hin
  unfold SpecRec.term
  simp only
  split
  · rw [instantiateLift_mkAppN, hin, List.map_reverse, List.map_take, List.map_drop]
  · rw [instantiateLift_mkAppN, foldl_proj_instantiateLift, instantiateLift_mkAppN, hin,
      List.map_reverse, List.map_take, List.map_take, List.map_drop, List.map_drop]

theorem SpecOK.lift : ∀ {e : Expr} {n : Nat} (k c : Nat), SpecOK S e n →
    SpecOK S (liftLooseBVars k c e) n := by
  intro e
  induction e with
  | bvar j => intro n k c _; simp only [liftLooseBVars]; split <;> trivial
  | _ => intro n k c h; simp_all [SpecOK, liftLooseBVars]

theorem foldl_proj_lift (k c : Nat) : ∀ (ps : List (Name × Nat)) (e : Expr),
    liftLooseBVars k c (ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) e) =
      ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) (liftLooseBVars k c e)
  | [], _ => rfl
  | p :: ps, e => foldl_proj_lift k c ps (.proj p.1 p.2 e)

theorem liftLooseBVars_mkAppN (k c : Nat) : ∀ (args : List Expr) (f : Expr),
    liftLooseBVars k c (mkAppN f args) = mkAppN (liftLooseBVars k c f) (args.map (liftLooseBVars k c))
  | [], _ => rfl
  | a :: args, f => by simp only [mkAppN, List.map_cons, liftLooseBVars_mkAppN k c args, liftLooseBVars]

theorem SpecRec.term_lift {sr : SpecRec} (ho : sr.out.looseBVarsBounded sr.k = true)
    {as : List Expr} (h : sr.k ≤ as.length) (k c : Nat) :
    liftLooseBVars k c (sr.term as) = sr.term (as.map (liftLooseBVars k c)) := by
  have hin := liftLooseBVars_inner (as.take sr.k).reverse k c sr.out 0
    (looseBVarsBounded_le ho (by simp; omega))
  rw [Nat.add_zero] at hin
  unfold SpecRec.term
  simp only
  split
  · rw [liftLooseBVars_mkAppN, hin, List.map_reverse, List.map_take, List.map_drop]
  · rw [liftLooseBVars_mkAppN, foldl_proj_lift, liftLooseBVars_mkAppN, hin,
      List.map_reverse, List.map_take, List.map_take, List.map_drop, List.map_drop]

/-- The unfolding commutes with a lift. -/
theorem unspecL_lift (hO : OutsOK S) (k : Nat) : ∀ {e : Expr} {as : List Expr} (c : Nat),
    SpecOK S e as.length → unspecL S (liftLooseBVars k c e) (as.map (liftLooseBVars k c)) =
      liftLooseBVars k c (unspecL S e as) := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro as c h
    have ha := iha (as := []) c h.2
    rw [List.map_nil] at ha
    simp only [liftLooseBVars, unspecL, ha]
    exact ihf (as := unspecL S a [] :: as) c h.1
  | fvar i ty =>
    intro as c h
    simp only [liftLooseBVars, unspecL]
    cases hj : specNum? (.fvar i ty) with
    | none => simp [liftLooseBVars_mkAppN, liftLooseBVars]
    | some j =>
      obtain ⟨sr, hs, hn⟩ := h j hj
      simp only [Option.bind_some, hs]
      exact (sr.term_lift (hO j sr hs) (Nat.le_trans sr.k_le_need hn) k c).symm
  | bvar j =>
    intro as c _
    simp only [liftLooseBVars, unspecL, liftLooseBVars_mkAppN]
    split <;> simp only [unspecL]
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro as c h
    have h₁ := ih₁ (as := []) c h.1
    have h₂ := ih₂ (as := []) (c + 1) h.2
    rw [List.map_nil] at h₁ h₂
    simp only [liftLooseBVars, unspecL, liftLooseBVars_mkAppN, h₁, h₂]
  | letE t v b ih₁ ih₂ ih₃ =>
    intro as c h
    have h₁ := ih₁ (as := []) c h.1
    have h₂ := ih₂ (as := []) c h.2.1
    have h₃ := ih₃ (as := []) (c + 1) h.2.2
    rw [List.map_nil] at h₁ h₂ h₃
    simp only [liftLooseBVars, unspecL, liftLooseBVars_mkAppN, h₁, h₂, h₃]
  | proj sn i b ih =>
    intro as c h
    have h₁ := ih (as := []) c h
    rw [List.map_nil] at h₁
    simp only [liftLooseBVars, unspecL, liftLooseBVars_mkAppN, h₁]
  | _ => intro as c _; simp only [liftLooseBVars, unspecL, liftLooseBVars_mkAppN]

theorem SpecOK.instantiateLift {vs : List Expr} (hv : ∀ v ∈ vs, SpecOK S v 0) :
    ∀ {e : Expr} {n : Nat} (c : Nat), SpecOK S e n → SpecOK S (e.instantiateLift vs c) n := by
  intro e
  induction e with
  | bvar j =>
    intro n c _
    simp only [Expr.instantiateLift]
    split
    · trivial
    · split
      · rename_i h
        exact ((hv _ (List.getElem_mem h)).lift _ _).mono (Nat.zero_le _)
      · trivial
  | _ => intro n c h; simp_all [SpecOK, Expr.instantiateLift]

/-- **The unfolding commutes with a substitution.** -/
theorem unspecL_instantiateLift (hO : OutsOK S) {vs : List Expr} (hv : ∀ v ∈ vs, SpecOK S v 0) :
    ∀ {e : Expr} {as : List Expr} (c : Nat), SpecOK S e as.length →
      unspecL S (e.instantiateLift vs c) (as.map (Expr.instantiateLift · (vs.map (unspec S)) c)) =
        (unspecL S e as).instantiateLift (vs.map (unspec S)) c := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro as c h
    have ha := iha (as := []) c h.2
    rw [List.map_nil] at ha
    simp only [Expr.instantiateLift, unspecL, ha]
    exact ihf (as := unspecL S a [] :: as) c h.1
  | fvar i ty =>
    intro as c h
    simp only [Expr.instantiateLift, unspecL]
    cases hj : specNum? (.fvar i ty) with
    | none => simp [instantiateLift_mkAppN, Expr.instantiateLift]
    | some j =>
      obtain ⟨sr, hs, hn⟩ := h j hj
      simp only [Option.bind_some, hs]
      exact (sr.term_instantiateLift (hO j sr hs) (Nat.le_trans sr.k_le_need hn) _ c).symm
  | bvar j =>
    intro as c _
    simp only [Expr.instantiateLift, unspecL, instantiateLift_mkAppN]
    by_cases h₁ : j < c
    · simp only [h₁, ↓reduceIte, unspecL]
    · simp only [h₁, ↓reduceIte]
      by_cases h₂ : j - c < vs.length
      · have hvj := hv _ (List.getElem_mem h₂)
        have := unspecL_lift hO c (as := []) 0 hvj
        rw [List.map_nil] at this
        simp only [h₂, ↓reduceDIte, List.length_map, List.getElem_map]
        rw [unspecL_eq (hvj.lift _ _), unspec, this]
      · simp only [h₂, ↓reduceDIte, List.length_map, unspecL]
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro as c h
    have h₁ := ih₁ (as := []) c h.1
    have h₂ := ih₂ (as := []) (c + 1) h.2
    rw [List.map_nil] at h₁ h₂
    simp only [Expr.instantiateLift, unspecL, instantiateLift_mkAppN, h₁, h₂]
  | letE t v b ih₁ ih₂ ih₃ =>
    intro as c h
    have h₁ := ih₁ (as := []) c h.1
    have h₂ := ih₂ (as := []) c h.2.1
    have h₃ := ih₃ (as := []) (c + 1) h.2.2
    rw [List.map_nil] at h₁ h₂ h₃
    simp only [Expr.instantiateLift, unspecL, instantiateLift_mkAppN, h₁, h₂, h₃]
  | proj sn i b ih =>
    intro as c h
    have h₁ := ih (as := []) c h
    rw [List.map_nil] at h₁
    simp only [Expr.instantiateLift, unspecL, instantiateLift_mkAppN, h₁]
  | _ => intro as c _; simp only [Expr.instantiateLift, unspecL, instantiateLift_mkAppN]

theorem unspec_instantiateLift (hO : OutsOK S) {vs : List Expr} (hv : ∀ v ∈ vs, SpecOK S v 0)
    {e : Expr} (c : Nat) (h : SpecOK S e 0) :
    unspec S (e.instantiateLift vs c) = (unspec S e).instantiateLift (vs.map (unspec S)) c := by
  simpa using unspecL_instantiateLift hO hv (as := []) c h

/-! ## Bounds -/

theorem foldl_proj_bounded {k : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    (ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) e).looseBVarsBounded k =
      e.looseBVarsBounded k
  | [], _ => rfl
  | p :: ps, e => (foldl_proj_bounded ps (.proj p.1 p.2 e)).trans (by simp [looseBVarsBounded])

theorem SpecRec.term_bounded {sr : SpecRec} (ho : sr.out.looseBVarsBounded sr.k = true)
    {as : List Expr} (h : sr.k ≤ as.length) {k : Nat} (ha : ∀ a ∈ as, a.looseBVarsBounded k = true) :
    (sr.term as).looseBVarsBounded k = true := by
  have hf := looseBVarsBounded_instantiateLift_open (vs := (as.take sr.k).reverse) (k := k)
    (fun v hv => ha v (List.mem_of_mem_take (List.mem_reverse.mp hv))) sr.out 0
    (looseBVarsBounded_le ho (by simp; omega))
  rw [Nat.zero_add] at hf
  unfold SpecRec.term
  simp only
  split
  · exact bounded_mkAppN_iff.mpr ⟨hf, fun a h => ha a (List.mem_of_mem_drop h)⟩
  · refine bounded_mkAppN_iff.mpr ⟨?_, fun a h => ha a (List.mem_of_mem_drop h)⟩
    rw [foldl_proj_bounded]
    exact bounded_mkAppN_iff.mpr ⟨hf, fun a h => ha a (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩

theorem unspecL_bounded (hO : OutsOK S) : ∀ {e : Expr} {as : List Expr} {k : Nat},
    SpecOK S e as.length → e.looseBVarsBounded k = true → (∀ a ∈ as, a.looseBVarsBounded k = true) →
      (unspecL S e as).looseBVarsBounded k = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro as k h hb ha
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    refine ihf (as := unspecL S a [] :: as) h.1 hb.1 fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iha (as := []) h.2 hb.2 (by simp)
    · exact ha x hx
  | fvar i ty =>
    intro as k h hb ha
    simp only [unspecL]
    cases hj : specNum? (.fvar i ty) with
    | none => exact bounded_mkAppN_iff.mpr ⟨rfl, ha⟩
    | some j =>
      obtain ⟨sr, hs, hn⟩ := h j hj
      simp only [Option.bind_some, hs]
      exact sr.term_bounded (hO j sr hs) (Nat.le_trans sr.k_le_need hn) ha
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro as k h hb ha
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [unspecL]
    refine bounded_mkAppN_iff.mpr ⟨?_, ha⟩
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ih₁ (as := []) h.1 hb.1 (by simp), ih₂ (as := []) h.2 hb.2 (by simp)⟩
  | letE t v b ih₁ ih₂ ih₃ =>
    intro as k h hb ha
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [unspecL]
    refine bounded_mkAppN_iff.mpr ⟨?_, ha⟩
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨ih₁ (as := []) h.1 hb.1.1 (by simp), ih₂ (as := []) h.2.1 hb.1.2 (by simp)⟩,
      ih₃ (as := []) h.2.2 hb.2 (by simp)⟩
  | proj sn i b ih =>
    intro as k h hb ha
    simp only [looseBVarsBounded] at hb
    simp only [unspecL]
    exact bounded_mkAppN_iff.mpr ⟨by simpa [looseBVarsBounded] using ih (as := []) h hb (by simp), ha⟩
  | _ => intro as k h hb ha; exact bounded_mkAppN_iff.mpr ⟨hb, ha⟩

theorem unspec_bounded (hO : OutsOK S) {e : Expr} {k : Nat} (h : SpecOK S e 0)
    (hb : e.looseBVarsBounded k = true) : (unspec S e).looseBVarsBounded k = true :=
  unspecL_bounded hO (as := []) h hb (by simp)

/-! ## Every parameter is used -/

/-- Every parameter of a specialised recursor occurs in what it stands for. -/
@[expose] def OutsFull (S : Array SpecRec) : Prop :=
  ∀ (j : Nat) (sr : SpecRec), S[j]? = some sr → ∀ i < sr.k, sr.out.hasLooseBVar i = true

theorem foldl_proj_hasLooseBVar {j : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    (ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) e).hasLooseBVar j = e.hasLooseBVar j
  | [], _ => rfl
  | p :: ps, e => (foldl_proj_hasLooseBVar ps (.proj p.1 p.2 e)).trans (by simp [hasLooseBVar])

theorem foldl_proj_WScoped {d : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    WScoped d (ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) e) ↔ WScoped d e
  | [], _ => Iff.rfl
  | p :: ps, e => (foldl_proj_WScoped ps (.proj p.1 p.2 e)).trans (by simp [WScoped])

/-- An argument of `sr.term as`: a parameter, one up to the major premise, or a further one. -/
theorem SpecRec.arg_cases {sr : SpecRec} {as : List Expr} {a : Expr} (ha : a ∈ as) :
    (∃ i, i < sr.k ∧ (as.take sr.k).reverse[i]? = some a) ∨ a ∈ as.drop sr.k := by
  rw [← List.take_append_drop sr.k as] at ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_reverse.mpr ha)
    refine .inl ⟨i, ?_, hi⟩
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp at this; omega
  · exact .inr ha

/-- The arguments of `sr.term as` past the parameters occur as they are. -/
theorem SpecRec.term_rest {P : Expr → Prop} {sr : SpecRec} {as : List Expr}
    (happ : ∀ f args, P (mkAppN f args) → P f ∧ ∀ a ∈ args, P a)
    (hproj : ∀ (ps : List (Name × Nat)) (e : Expr), P (ps.foldl (fun e (p : Name × Nat) => Expr.proj p.1 p.2 e) e) → P e)
    (h : P (sr.term as)) : P (sr.out.instantiateLift (as.take sr.k).reverse) ∧
      ∀ a ∈ as.drop sr.k, P a := by
  unfold SpecRec.term at h
  simp only at h
  split at h
  · exact happ _ _ h
  · have h₁ := happ _ _ h
    have h₂ := happ _ _ (hproj _ _ h₁.1)
    refine ⟨h₂.1, fun a ha => ?_⟩
    rw [← List.take_append_drop (sr.majorPos + 1 - sr.k) (as.drop sr.k)] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h₂.2 a ha
    · rw [List.drop_drop] at ha
      refine h₁.2 a ?_
      rwa [show sr.k + (sr.majorPos + 1 - sr.k) = sr.majorPos + 1 by unfold SpecRec.majorPos; omega] at ha

theorem SpecRec.term_WScoped {sr : SpecRec} (hf : ∀ i < sr.k, sr.out.hasLooseBVar i = true)
    {as : List Expr} {d : Nat} (h : WScoped d (sr.term as)) : ∀ a ∈ as, WScoped d a := by
  have hr := SpecRec.term_rest (P := WScoped d) (fun f args h => WScoped_mkAppN_iff.mp h)
    (fun ps e h => (foldl_proj_WScoped ps e).mp h) h
  intro a ha
  rcases SpecRec.arg_cases (sr := sr) ha with ⟨i, hi, hv⟩ | ha
  · exact WScoped_value hv sr.out 0 (by rw [Nat.zero_add]; exact hf i hi) hr.1
  · exact hr.2 a ha

theorem SpecRec.term_args_bounded {sr : SpecRec} (hf : ∀ i < sr.k, sr.out.hasLooseBVar i = true)
    {as : List Expr} {k : Nat} (h : (sr.term as).looseBVarsBounded k = true) :
    ∀ a ∈ as, a.looseBVarsBounded k = true := by
  have hr := SpecRec.term_rest (P := (·.looseBVarsBounded k = true))
    (fun f args h => bounded_mkAppN_iff.mp h) (fun ps e h => by rwa [foldl_proj_bounded] at h) h
  intro a ha
  rcases SpecRec.arg_cases (sr := sr) ha with ⟨i, hi, hv⟩ | ha
  · exact bounded_value hv sr.out 0 k (by rw [Nat.zero_add]; exact hf i hi) (by rw [Nat.zero_add]; exact hr.1)
  · exact hr.2 a ha

theorem SpecRec.term_hasLooseBVar {sr : SpecRec} (hf : ∀ i < sr.k, sr.out.hasLooseBVar i = true)
    {as : List Expr} {j : Nat} {a : Expr} (ha : a ∈ as) (hj : a.hasLooseBVar j = true) :
    (sr.term as).hasLooseBVar j = true := by
  have key : (sr.out.instantiateLift (as.take sr.k).reverse).hasLooseBVar j = true ∨ a ∈ as.drop sr.k := by
    rcases SpecRec.arg_cases (sr := sr) ha with ⟨i, hi, hv⟩ | ha
    · left
      have := hasLooseBVar_instantiateLift hv hj sr.out 0 (by rw [Nat.zero_add]; exact hf i hi)
      rwa [Nat.zero_add] at this
    · exact .inr ha
  unfold SpecRec.term
  simp only
  split
  · exact hasLooseBVar_mkAppN.mpr (key.imp id fun h => ⟨a, h, hj⟩)
  · rw [hasLooseBVar_mkAppN, foldl_proj_hasLooseBVar, hasLooseBVar_mkAppN]
    rcases key with h | h
    · exact .inl (.inl h)
    · rw [← List.take_append_drop (sr.majorPos + 1 - sr.k) (as.drop sr.k)] at h
      rcases List.mem_append.mp h with h | h
      · exact .inl (.inr ⟨a, h, hj⟩)
      · rw [List.drop_drop, show sr.k + (sr.majorPos + 1 - sr.k) = sr.majorPos + 1 by
          unfold SpecRec.majorPos; omega] at h
        exact .inr ⟨a, h, hj⟩

/-- **Unfolding keeps the variables.** -/
theorem unspecL_hasLooseBVar (hF : OutsFull S) : ∀ {e : Expr} {as : List Expr} {j : Nat},
    SpecOK S e as.length → (e.hasLooseBVar j = true ∨ ∃ a ∈ as, a.hasLooseBVar j = true) →
      (unspecL S e as).hasLooseBVar j = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro as j h hj
    refine ihf (as := unspecL S a [] :: as) h.1 ?_
    rcases hj with hj | ⟨b, hb, hj⟩
    · simp only [hasLooseBVar, Bool.or_eq_true] at hj
      exact hj.imp id fun hj => ⟨_, .head _, iha (as := []) h.2 (.inl hj)⟩
    · exact .inr ⟨b, .tail _ hb, hj⟩
  | fvar i ty =>
    intro as j h hj
    simp only [unspecL]
    cases hn : specNum? (.fvar i ty) with
    | none => exact hasLooseBVar_mkAppN.mpr hj
    | some k =>
      obtain ⟨sr, hs, -⟩ := h k hn
      simp only [Option.bind_some, hs]
      rcases hj with hj | ⟨a, ha, hj⟩
      · simp [hasLooseBVar] at hj
      · exact SpecRec.term_hasLooseBVar (hF k sr hs) ha hj
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro as j h hj
    simp only [unspecL]
    refine hasLooseBVar_mkAppN.mpr (hj.imp (fun hj => ?_) id)
    simp only [hasLooseBVar, Bool.or_eq_true] at hj ⊢
    exact hj.imp (fun hj => ih₁ (as := []) h.1 (.inl hj)) fun hj => ih₂ (as := []) h.2 (.inl hj)
  | letE t v b ih₁ ih₂ ih₃ =>
    intro as j h hj
    simp only [unspecL]
    refine hasLooseBVar_mkAppN.mpr (hj.imp (fun hj => ?_) id)
    simp only [hasLooseBVar, Bool.or_eq_true] at hj ⊢
    exact hj.imp (Or.imp (fun hj => ih₁ (as := []) h.1 (.inl hj))
      fun hj => ih₂ (as := []) h.2.1 (.inl hj)) fun hj => ih₃ (as := []) h.2.2 (.inl hj)
  | proj sn i b ih =>
    intro as j h hj
    simp only [unspecL]
    refine hasLooseBVar_mkAppN.mpr (hj.imp (fun hj => ?_) id)
    simp only [hasLooseBVar] at hj ⊢
    exact ih (as := []) h (.inl hj)
  | _ => intro as j _ hj; exact hasLooseBVar_mkAppN.mpr hj

end ConLeche.Cached
