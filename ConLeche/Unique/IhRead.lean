module

public import ConLeche.Unique.OrdDom
import ConLeche.Unique.Res
import ConLeche.Unique.Ctor
import ConLeche.Unique.Extend
import ConLeche.Unique.RunSide
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.PosOcc
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Model.Inductives.GenRuleFree
import ConLeche.Model.Inductives.GenWalkDerRes
import ConLeche.Model.Inductives.GenWalkRun
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Inductives.GenWalkVal
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.NestPosOut
import ConLeche.Verify.Inductives.PosDerivShape
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.WalkKinds
import ConLeche.Verify.Inductives.WalkRecTie

public section

/-!
# The typing lemma's recursive fields (task #646)

`TypingSide.ihTele`, `TypingSide.ihIs` and `TypingSide.recDom`: a plain class's recursive field's
`ih` telescope and indices read in a model `M'` of the block are the signature's (`runTSig`, read
in the pre-block model at the block's level values `φ₀`), and the field's domain is the
signature's recursive domain at `M'`'s carriers.  Both sides read the same syntax: the field's
walked output `nd` has the recursive shape (`SpecWF.walked`): a closed telescope of domains
`bs` over the member hole applied to its indices (`walkRecShape_close`), every domain and index
naming no hole and no member.  The generator's `ih` binders and indices are those, read back
(`open_closeTelescope_replaceFVars`); so each is read in two models, at two level valuations and
at two frames, and reads alike (`eval_shape_congr`):

* models: no member is named, the pieces resolve (`walkedPieces_rnf`), and the two models agree
  off the members (`SpecWF.agreeOff`);
* levels: the walked telescope names only the block's level parameters (`CtorWalk.lps`);
* frames: a piece reads the parameters, the earlier ordinary fields (equal on both sides: the
  fill holds them), its own telescope's earlier binders (shared), no hole, no recursive earlier
  field (U4, `SpecWF.u4_ment`) and nothing later (scope).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor σ₀ ρ₀ BVarIdx
  extendF closeTelescope)

universe u

variable {V : Type u} [SetTheory V]

/-! ## Opening a read-back closed telescope -/

omit [SetTheory V] in
theorem extendF_nil (f : Nat → Option Expr) (d : Nat) : extendF f d [] = f := by
  funext i; simp only [extendF, List.length_nil]; rw [ite_eq_right (by omega)]

omit [SetTheory V] in
theorem extendF_cons (f : Nat → Option Expr) (d : Nat) (y : Expr) (ys : List Expr) :
    extendF (fun i => if i = d then some y else f i) (d + 1) ys = extendF f d (y :: ys) := by
  funext i
  simp only [extendF, List.length_cons]
  by_cases h1 : i = d
  · subst h1; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
  · by_cases h2 : d + 1 ≤ i ∧ i < d + 1 + ys.length
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - (d + 1), by omega⟩
      rw [show d + 1 + k - (d + 1) = k by omega, show d + 1 + k - d = k + 1 by omega]
      rfl
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]

omit [SetTheory V] in
/-- **A closed telescope, read back, opened at fresh variables**: the opened domains and the
body are the telescope's, read back with the telescope's own variables moved to the opened
ones. -/
theorem open_closeTelescope_replaceFVars :
    ∀ (bs : List Expr) (d : Nat) (w : Expr) (f : Nat → Option Expr) (D : Nat),
      (∀ i, d ≤ i → f i = none) → (∀ i y, f i = some y → y.looseBVarsBounded 0 = true) →
      (∀ b ∈ bs, b.looseBVarsBounded 0 = true) → w.looseBVarsBounded 0 = true →
      ∃ xs : List Expr, ConLeche.openPisAtFvars bs.length ((closeTelescope bs d w).replaceFVars f) D =
          some (xs, w.replaceFVars (extendF f d xs)) ∧ xs.length = bs.length ∧
        ∀ m x, xs[m]? = some x → ∃ b, bs[m]? = some b ∧
          x = Expr.fvar (D + m) (b.replaceFVars (extendF f d (xs.take m)))
  | [], d, w, f, D, _, _, _, _ =>
    ⟨[], by simp [ConLeche.openPisAtFvars, extendF_nil, closeTelescope], rfl, fun _ _ h => nomatch h⟩
  | b :: bs, d, w, f, D, hf, hfc, hbs, hw => by
    have hT : (closeTelescope bs (d + 1) w).looseBVarsBounded 0 = true :=
      ConLeche.closeTelescope_bounded bs (d + 1) w (fun y hy => hbs y (List.mem_cons_of_mem _ hy)) hw
    obtain ⟨xs, hop, hxl, hxs⟩ := open_closeTelescope_replaceFVars bs (d + 1) w
      (fun i => if i = d then some (Expr.fvar D (b.replaceFVars f)) else f i) (D + 1)
      (fun i hi => by rw [ite_eq_right (by omega)]; exact hf i (by omega))
      (fun i y hy => by
        split at hy
        · cases hy; rfl
        · exact hfc i y hy)
      (fun y hy => hbs y (List.mem_cons_of_mem _ hy)) hw
    refine ⟨Expr.fvar D (b.replaceFVars f) :: xs, ?_, by simp [hxl], fun m x hx => ?_⟩
    · simp only [closeTelescope, Expr.replaceFVars, List.length_cons, ConLeche.openPisAtFvars]
      rw [ConLeche.Expr.replaceFVars_abstract1_instantiate1 (hf d (Nat.le_refl _)) hfc _ _ 0 hT,
        hop, extendF_cons]
    · cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact ⟨b, rfl, by simp [extendF_nil]⟩
      | succ m =>
        simp only [List.getElem?_cons_succ] at hx
        obtain ⟨b', hb', rfl⟩ := hxs m x hx
        refine ⟨b', by simpa using hb', ?_⟩
        rw [List.take_succ_cons, ← extendF_cons, show D + (m + 1) = D + 1 + m by omega]

omit [SetTheory V] in
/-- **A mention survives closing**: a domain's mention of a level other than the telescope's own
earlier variables, and the body's of a level other than the telescope's variables, are the
closed telescope's. -/
theorem closeTelescope_ment {l : Nat} :
    ∀ (bs : List Expr) (d : Nat) (w : Expr),
      (∀ m b, bs[m]? = some b → b.nestOcc [] l (l + 1) = true → ¬ (d ≤ l ∧ l < d + m) →
        (closeTelescope bs d w).nestOcc [] l (l + 1) = true) ∧
      (w.nestOcc [] l (l + 1) = true → ¬ (d ≤ l ∧ l < d + bs.length) →
        (closeTelescope bs d w).nestOcc [] l (l + 1) = true)
  | [], _, _ => ⟨fun _ _ h => (nomatch h), fun h _ => h⟩
  | b :: bs, d, w => by
    obtain ⟨ih1, ih2⟩ := closeTelescope_ment bs (d + 1) w
    have hab : ∀ e : Expr, e.nestOcc [] l (l + 1) = true → l ≠ d →
        (e.abstract1 d 0).nestOcc [] l (l + 1) = true := fun e h hne => by
      rw [nestOcc_abstract1 (by omega)]; exact h
    refine ⟨fun m b' hb' ho hn => ?_, fun ho hn => ?_⟩
    · simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_true]
      cases m with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'; subst hb'; exact .inl ho
      | succ m =>
        simp only [List.getElem?_cons_succ] at hb'
        exact .inr (hab _ (ih1 m b' hb' ho (by omega)) (by omega))
    · simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_true]
      exact .inr (hab _ (ih2 ho (by simp at hn ⊢; omega)) (by simp at hn; omega))

/-! ## Reading alike off the members, annotations aside -/

omit [SetTheory V] in
theorem rnf_eraseFVarTys {env : Env} : ∀ {e : Expr}, RNF env e →
    e.eraseFVarTys.constsResolve env = true := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro h; exact h
  | fvar => intro _; rfl
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha =>
    intro h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.eraseFVarTys, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ihf iha ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | letE t v b iht ihv ihb =>
    intro h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.eraseFVarTys, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihv ihb ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    intro h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.eraseFVarTys, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ih ⊢
    exact ⟨h.1, ih h.2⟩

/-- **A piece of a recursive shape reads alike** in two models agreeing off the members, at two
level valuations agreeing on its level parameters and two frames agreeing where it reads. -/
theorem eval_shape_congr {env : Env} {names lps : List Name} {lo hi : Nat} {e : Expr}
    (hR : RNF env e) (hN : e.nestOcc names lo hi = false) (hL : lvlOkE lps e = true)
    {M₁ M₂ : Name → List Nat → V} (hM : ConLeche.Model.AgreeOff env names M₁ M₂) {φ₁ φ₂ : Name → Nat}
    (hφ : ∀ p ∈ lps, φ₁ p = φ₂ p) {τ₁ τ₂ : Nat → V}
    (hτ : ∀ l, e.nestOcc [] l (l + 1) = true → τ₁ l = τ₂ l) (ρ : BVarIdx → V) :
    eval M₁ φ₁ τ₁ ρ e = eval M₂ φ₂ τ₂ ρ e := by
  have hE := erasedEq_eraseFVarTys e
  rw [eval_congr_ment e ρ hτ, eval_congr_φE hφ ρ hL, eval_erasedEqP _ _ ρ hE,
    eval_erasedEqP (M := M₂) _ _ ρ hE,
    eval_congr_off hM ρ (rnf_eraseFVarTys hR) (by rw [← erasedEq_nestOcc _ _ hE]; exact hN)]

/-! ## The generator's frame, read back -/

theorem setFs_zero_getD {σ : Nat → V} {L : List V} {l : Nat} (h : l < L.length) :
    setFs σ 0 L l = L.getD l empty := by
  have := setFs_at L (σ := σ) (i := 0) (k := l) h
  rwa [Nat.zero_add] at this

/-- **The generator's frame read back at a recursive field's pieces is the walk's**: at the
parameters, the earlier fields and the field's own `ih` binders, the read-back valuation of the
generator's frame (prefix `xs0`, fields `vals`, `ih` binders `as` at `P + nF`) is the block frame
of the fields with the binders at `nP + k + fi`. -/
theorem replVal_ihFrame {M : Name → List Nat → V} {φ : Name → Nat} {nP k fi P nF m : Nat}
    {img : Nat → Option Expr} {fvs xs : List Expr}
    (himg : ∀ l, l < nP → img l = none)
    (hfvs : ∀ i, i < fi → ∃ ty, fvs[i]? = some (Expr.fvar (P + i) ty))
    (hxs : ∀ i, i < m → ∃ ty, xs[i]? = some (Expr.fvar (P + nF + i) ty))
    (hfl : fi ≤ fvs.length) (hxl' : m ≤ xs.length) (hnP : nP ≤ P)
    {xs0 ps vals hs as : List V} (hxl : xs0.length = P)
    (hps : ∀ l, l < nP → xs0.getD l empty = ps.getD l empty)
    (hfi : fi ≤ nF) (hvl : vals.length = nF) (hal : as.length = m)
    {l : Nat} (hl : l < nP ∨ (nP + k ≤ l ∧ l < nP + k + fi) ∨
      (nP + k + fi ≤ l ∧ l < nP + k + fi + m)) :
    replVal M φ (extendF (extendF img (nP + k) (fvs.take fi)) (nP + k + fi) (xs.take m))
        (setFs (setFs σ₀ 0 (xs0 ++ vals)) (P + nF) as) l =
      setFs (blockFrame nP k ps hs vals) (nP + k + fi) as l := by
  unfold replVal extendF
  rcases hl with hl | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), himg l hl]
    dsimp only
    rw [setFs_lt as (by omega), setFs_lt as (by omega), setFs_zero_getD (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
      hps l hl]
    simp [blockFrame, hl]
  · rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
    obtain ⟨ty, hty⟩ := hfvs (l - (nP + k)) (by omega)
    rw [List.getElem?_take, ite_eq_left (by omega), hty]
    dsimp only
    rw [eval_fvar, setFs_lt as (by omega), setFs_lt as (by omega), setFs_zero_getD (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show P + (l - (nP + k)) - xs0.length = l - (nP + k) by omega, ← List.getD_eq_getElem?_getD]
    simp [blockFrame, show ¬ l < nP by omega, show ¬ l < nP + k by omega]
  · rw [ite_eq_left (by simp; omega)]
    obtain ⟨ty, hty⟩ := hxs (l - (nP + k + fi)) (by omega)
    rw [List.getElem?_take, ite_eq_left (by omega), hty]
    dsimp only
    rw [eval_fvar]
    have h1 := setFs_at as (σ := setFs σ₀ 0 (xs0 ++ vals)) (i := P + nF) (k := l - (nP + k + fi))
      (by omega)
    have h2 := setFs_at as (σ := blockFrame nP k ps hs vals) (i := nP + k + fi)
      (k := l - (nP + k + fi)) (by omega)
    rw [show nP + k + fi + (l - (nP + k + fi)) = l by omega] at h2
    rw [h1, h2]

/-- **The generator's `ih` pieces read as the walk's**: a recursive field's shape `bs`, `w`
(at depth `nP + k + fi`, reading only the parameters, the earlier fields and its own earlier
binders), read back and opened at the generator's `ih` frame `P + nF` (`xs`), reads at the
generator's frame of the fields `vals` as the shape itself at the block frame of `vals`: its
binders' telescope and its indices. -/
theorem ih_frame_read {M : Name → List Nat → V} {φ : Name → Nat} {nP k fi P nF : Nat}
    {img : Nat → Option Expr} {fvs xs bs : List Expr} {w : Expr}
    (himg : ∀ l, l < nP → img l = none) (himgc : ∀ i y, img i = some y → y.looseBVarsBounded 0 = true)
    (hfvs : ∀ i, i < fi → ∃ ty, fvs[i]? = some (Expr.fvar (P + i) ty)) (hfl : fi ≤ fvs.length)
    (hfvc : ∀ y ∈ fvs, y.looseBVarsBounded 0 = true)
    (hxl : xs.length = bs.length)
    (hxs : ∀ m x, xs[m]? = some x → ∃ b, bs[m]? = some b ∧ x = Expr.fvar (P + nF + m)
      (b.replaceFVars (extendF (extendF img (nP + k) (fvs.take fi)) (nP + k + fi) (xs.take m))))
    (hment : ∀ m b, bs[m]? = some b → ∀ l, b.nestOcc [] l (l + 1) = true → l < nP ∨
      (nP + k ≤ l ∧ l < nP + k + fi) ∨ (nP + k + fi ≤ l ∧ l < nP + k + fi + m))
    (hwment : ∀ a ∈ w.getAppArgs, ∀ l, a.nestOcc [] l (l + 1) = true → l < nP ∨
      (nP + k ≤ l ∧ l < nP + k + fi) ∨ (nP + k + fi ≤ l ∧ l < nP + k + fi + bs.length))
    (hnP : nP ≤ P) {xs0 ps vals hs : List V} (hxl0 : xs0.length = P)
    (hps : ∀ l, l < nP → xs0.getD l empty = ps.getD l empty) (hfi : fi ≤ nF)
    (hvl : vals.length = nF) :
    HEq (openTele M φ ρ₀ (setFs σ₀ 0 (xs0 ++ vals)) (P + nF) (xs.map Expr.fvarTypeD))
        (openTele M φ ρ₀ (blockFrame nP k ps hs vals) (nP + k + fi) bs) ∧
      ∀ as : List V, as.length = bs.length →
        (w.getAppArgs.map (·.replaceFVars (extendF (extendF img (nP + k) (fvs.take fi))
            (nP + k + fi) xs))).map (eval M φ (setFs (setFs σ₀ 0 (xs0 ++ vals)) (P + nF) as) ρ₀) =
          w.getAppArgs.map (eval M φ (setFs (blockFrame nP k ps hs vals) (nP + k + fi) as) ρ₀) := by
  have hxv : ∀ i, i < xs.length → ∃ ty, xs[i]? = some (Expr.fvar (P + nF + i) ty) := by
    intro i hi
    obtain ⟨b, -, hx⟩ := hxs i _ (List.getElem?_eq_getElem hi)
    exact ⟨_, by rw [List.getElem?_eq_getElem hi, hx]⟩
  have hGc : ∀ m, ∀ i y, extendF (extendF img (nP + k) (fvs.take fi)) (nP + k + fi) (xs.take m) i =
      some y → y.looseBVarsBounded 0 = true := by
    intro m i y hy
    unfold extendF at hy
    split at hy
    · rw [List.getElem?_take] at hy
      split at hy
      · obtain ⟨ty, hty⟩ := hxv _ (List.getElem?_eq_some_iff.mp hy).1
        rw [hty] at hy; cases hy; rfl
      · cases hy
    · split at hy
      · exact hfvc y (List.mem_of_mem_take (List.mem_of_getElem? hy))
      · exact himgc i y hy
  refine ⟨openTele_heq_of _ _ _ _ _ _ (by simp [hxl]) fun m h h' pre hpre => ?_, fun as has => ?_⟩
  · obtain ⟨b, hb, hx⟩ := hxs m _ (List.getElem?_eq_getElem (by simpa using h))
    rw [List.getElem_map, hx, List.getElem?_eq_getElem h', Option.some.injEq] at *
    rw [← hb]
    simp only [Expr.fvarTypeD]
    rw [eval_replaceFVars (hGc m)]
    exact eval_congr_ment _ ρ₀ fun l hl => replVal_ihFrame himg hfvs
      (fun i hi => hxv i (by omega)) hfl (by omega) hnP hxl0 hps hfi hvl hpre
      (hment m _ (by rw [List.getElem?_eq_getElem h', hb]) l hl)
  · rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp]
    rw [eval_replaceFVars (by simpa [List.take_of_length_le (Nat.le_refl _)] using hGc xs.length)]
    exact eval_congr_ment _ ρ₀ fun l hl => by
      have := replVal_ihFrame (M := M) (φ := φ) (m := xs.length) himg hfvs
        (fun i hi => hxv i hi) hfl (Nat.le_refl _) hnP hxl0 hps hfi hvl (hs := hs) (as := as)
        (by omega) (l := l) (by rw [hxl]; exact hwment a ha l hl)
      rwa [List.take_of_length_le (Nat.le_refl _)] at this

/-- A recursive field's shape piece: resolving, naming no hole and no member, at the block's level
parameters, reading the parameters, the earlier ordinary fields and its own `m` earlier
binders. -/
@[expose] def ShapePiece (env : Env) (names lps : List Name) (nP k fi : Nat) (ord : Nat → Prop)
    (m : Nat) (e : Expr) : Prop :=
  RNF env e ∧ e.nestOcc names nP (nP + k) = false ∧ lvlOkE lps e = true ∧
    ∀ l, e.nestOcc [] l (l + 1) = true → l < nP ∨
      (nP + k ≤ l ∧ l < nP + k + fi ∧ ord (l - (nP + k))) ∨ (nP + k + fi ≤ l ∧ l < nP + k + fi + m)

/-- **A shape piece reads alike** at two models agreeing off the members, two level valuations
agreeing on the level parameters, and block frames agreeing on the parameters and the earlier
ordinary fields, its own binders shared. -/
theorem ShapePiece.eval_eq {env : Env} {names lps : List Name} {nP k fi m : Nat}
    {ord : Nat → Prop} {e : Expr} (h : ShapePiece env names lps nP k fi ord m e)
    {M₁ M₂ : Name → List Nat → V} (hM : ConLeche.Model.AgreeOff env names M₁ M₂)
    {φ₁ φ₂ : Name → Nat} (hφ : ∀ p ∈ lps, φ₁ p = φ₂ p) {ps hs₁ hs₂ v₁ v₂ pre : List V}
    (hv : ∀ i, i < fi → ord i → v₁.getD i empty = v₂.getD i empty) (hpre : pre.length = m)
    (ρ : BVarIdx → V) :
    eval M₁ φ₁ (setFs (blockFrame nP k ps hs₁ v₁) (nP + k + fi) pre) ρ e =
      eval M₂ φ₂ (setFs (blockFrame nP k ps hs₂ v₂) (nP + k + fi) pre) ρ e := by
  obtain ⟨hR, hN, hL, hO⟩ := h
  refine eval_shape_congr hR hN hL hM hφ (fun l hl => ?_) ρ
  rcases hO l hl with hl' | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [setFs_lt pre (by omega), setFs_lt pre (by omega)]
    simp [blockFrame, hl']
  · rw [setFs_lt pre (by omega), setFs_lt pre (by omega)]
    simp only [blockFrame, show ¬ l < nP by omega, show ¬ l < nP + k by omega, ↓reduceIte]
    exact hv _ (by omega) h3
  · have e1 := setFs_at pre (σ := blockFrame nP k ps hs₁ v₁) (i := nP + k + fi)
      (k := l - (nP + k + fi)) (by omega)
    have e2 := setFs_at pre (σ := blockFrame nP k ps hs₂ v₂) (i := nP + k + fi)
      (k := l - (nP + k + fi)) (by omega)
    rw [show nP + k + fi + (l - (nP + k + fi)) = l by omega] at e1 e2
    rw [e1, e2]

/-- **A shape reads alike** (`ShapePiece.eval_eq` on its domains and indices). -/
theorem shape_switch {env : Env} {names lps : List Name} {nP k fi : Nat} {ord : Nat → Prop}
    {bs : List Expr} {w : Expr}
    (hbs : ∀ m b, bs[m]? = some b → ShapePiece env names lps nP k fi ord m b)
    (hw : ∀ a ∈ w.getAppArgs, ShapePiece env names lps nP k fi ord bs.length a)
    {M₁ M₂ : Name → List Nat → V} (hM : ConLeche.Model.AgreeOff env names M₁ M₂)
    {φ₁ φ₂ : Name → Nat} (hφ : ∀ p ∈ lps, φ₁ p = φ₂ p) {ps hs₁ hs₂ v₁ v₂ : List V}
    (hv : ∀ i, i < fi → ord i → v₁.getD i empty = v₂.getD i empty) :
    openTele M₁ φ₁ ρ₀ (blockFrame nP k ps hs₁ v₁) (nP + k + fi) bs =
        openTele M₂ φ₂ ρ₀ (blockFrame nP k ps hs₂ v₂) (nP + k + fi) bs ∧
      ∀ as : List V, as.length = bs.length →
        w.getAppArgs.map (eval M₁ φ₁ (setFs (blockFrame nP k ps hs₁ v₁) (nP + k + fi) as) ρ₀) =
          w.getAppArgs.map (eval M₂ φ₂ (setFs (blockFrame nP k ps hs₂ v₂) (nP + k + fi) as) ρ₀) :=
  ⟨eq_of_heq (openTele_heq_of _ _ _ _ _ _ rfl fun m h _ _ hpre =>
      (hbs m _ (List.getElem?_eq_getElem h)).eval_eq hM hφ hv hpre ρ₀),
    fun _ has => List.map_congr_left fun a ha => (hw a ha).eval_eq hM hφ hv has ρ₀⟩

omit [SetTheory V] in
theorem replaceFVars_mkAppN (g : Nat → Option Expr) :
    ∀ (args : List Expr) (f : Expr), (Expr.mkAppN f args).replaceFVars g =
      Expr.mkAppN (f.replaceFVars g) (args.map (·.replaceFVars g))
  | [], _ => rfl
  | a :: as, f => replaceFVars_mkAppN g as (.app f a)

omit [SetTheory V] in
/-- **A recursive field's kind** from its `recs` entry. -/
theorem ClassCtor.recs_kind {x : ClassCtor} {r fi t' tele : Nat}
    (hq : x.recs[r]? = some (fi, t', tele)) :
    fi < x.nF ∧ x.kinds.getD fi .ordinary = .recursive t' tele := by
  have hmem := List.mem_of_getElem? hq
  refine ⟨ClassCtor.recs_lt hmem, ?_⟩
  unfold ClassCtor.recs at hmem
  obtain ⟨i, -, he⟩ := List.mem_filterMap.mp hmem
  revert he
  split
  · rename_i t₁ tele₁ hk; intro he; cases he; exact hk
  · intro he; exact nomatch he

/-! ## The `r`-th recursive field's position -/

theorem filter_range_succ (p : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).filter p =
      (if p 0 then [0] else []) ++ ((List.range n).filter (p ∘ Nat.succ)).map Nat.succ := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  split <;> simp

/-- The `r`-th recursive position `n` has `r` recursive fields before it. -/
theorem recPos_of_filter : ∀ (ks : List Bool) (r n : Nat),
    ((List.range ks.length).filter (ks.getD · false))[r]? = some n →
      ks[n]? = some true ∧ (ks.take n).count true = r
  | [], _, _, h => by simp at h
  | b :: ks, r, n, h => by
    rw [List.length_cons, filter_range_succ] at h
    have hc : ((fun i => (b :: ks).getD i false) ∘ Nat.succ) = fun i => ks.getD i false := rfl
    rw [hc] at h
    cases b with
    | true =>
      cases r with
      | zero => simp at h; subst h; simp
      | succ r =>
        simp only [List.getD_cons_zero, ↓reduceIte, List.singleton_append,
          List.getElem?_cons_succ, List.getElem?_map] at h
        obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := recPos_of_filter ks r n' hn'
        simp [h1, List.take_succ_cons, h2]
    | false =>
      simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.getElem?_map] at h
      obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := recPos_of_filter ks r n' hn'
      simp [h1, List.take_succ_cons, h2]

/-- A recursive position is the `r`-th, `r` the recursive fields before it. -/
theorem filter_of_recPos : ∀ (ks : List Bool) (n : Nat), ks[n]? = some true →
    ((List.range ks.length).filter (ks.getD · false))[(ks.take n).count true]? = some n
  | [], _, h => by simp at h
  | b :: ks, n, h => by
    rw [List.length_cons, filter_range_succ]
    have hc : ((fun i => (b :: ks).getD i false) ∘ Nat.succ) = fun i => ks.getD i false := rfl
    rw [hc]
    cases n with
    | zero => simp at h; subst h; simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      have ih := filter_of_recPos ks n h
      simp only [List.getD_eq_getElem?_getD] at ih
      cases b <;> simp [List.take_succ_cons, List.getElem?_map, ih]

/-- **The ordinary fields before the `r`-th recursive one**, `n` its position. -/
theorem ordBefore_of_recPos : ∀ (ks : List Bool) (n r : Nat), ks[n]? = some true →
    (ks.take n).count true = r → ordBefore ks r = (ks.take n).count false
  | [], _, _, h, _ => by simp at h
  | b :: ks, 0, r, h, hr => by
    simp at h; subst h; simp at hr; subst hr; rfl
  | false :: ks, n + 1, r, h, hr => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.count_cons_self, List.count_cons] at hr ⊢
    simp only [ordBefore, ordBefore_of_recPos ks n r h (by simpa using hr)]
  | true :: ks, n + 1, r, h, hr => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.count_cons] at hr ⊢
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    simp only [ordBefore, ordBefore_of_recPos ks n r' h (by simp at hr; omega)]
    simp

/-- The ordinary prefix's ordinary fields. -/
theorem ordOf_take : ∀ (ks : List Bool) (fs : List V) (n : Nat),
    (ordOf ks fs).take ((ks.take n).count false) = ordOf (ks.take n) (fs.take n)
  | [], _, _ => by simp [ordOf]
  | _ :: _, _, 0 => by simp [ordOf]
  | false :: ks, fs, n + 1 => by
    have ih := ordOf_take ks fs.tail n
    cases fs <;> simp_all [ordOf, List.take_succ_cons]
  | true :: ks, fs, n + 1 => by
    have ih := ordOf_take ks fs.tail n
    cases fs <;> simp_all [ordOf, List.take_succ_cons]

/-- **The fill of the ordinary fields before a position** holds the fields' ordinary ones
there. -/
theorem fillW_ordOf_take {ks : List Bool} {fs : List V} (hfl : fs.length = ks.length) {n i : Nat}
    (hn : n ≤ ks.length) (hi : i < n) (hk : ks[i]? = some false) :
    (fillW ks ((ordOf ks fs).take ((ks.take n).count false))).getD i empty = fs.getD i empty := by
  rw [ordOf_take, fillW, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h := wenc_ordOf_take ks (fs.take n) (List.replicate ks.length pt) i
    (by simp; omega) (by simp; omega) hk
  rw [List.length_take, Nat.min_eq_left (by omega)] at h
  rw [h, List.getElem?_take, ite_eq_left (by omega)]

/-- **`genIhd`'s `r`-th record is `ihB`'s pieces**, read at the frame. -/
theorem genIhd_getElem_ihB {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    {xs : List V} {t j : Nat} {fs : List V} {r : Nat} {q : GenIh V}
    (h : (genIhd M φ g (idRd g) xs t j fs)[r]? = some q) :
    q.n = ((ihB g t j r).1.map g.binder).length ∧
      HEq q.tele (openTele M φ ρ₀ (setFs σ₀ 0 (xs ++ fs))
        (g.pre.length + (ctorAt g t j).nF) ((ihB g t j r).1.map g.binder)) ∧
      ∀ a, q.is a = (ihB g t j r).2.map
        (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + (ctorAt g t j).nF) a) ρ₀) := by
  unfold genIhd at h
  rw [List.getElem?_map] at h
  obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
  have e : (ctorAt g t j).recs.getD r default = q' := by
    rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD default) hq'
  unfold ihB
  dsimp only
  rw [e]
  exact ⟨rfl, HEq.rfl, fun _ => rfl⟩

theorem piTele_heq {n n' : Nat} {T : TeleS V n} {T' : TeleS V n'} (hn : n = n') (h : HEq T T')
    {B B' : List V → V} (hB : ∀ as, FitsS T as → B as = B' as) : piTele T B = piTele T' B' := by
  subst hn; cases h; exact piTele_congr T hB

section Spec

variable {env : Env} {s : ConLeche.BlockSpec}

/-- **A recursive field of a plain class, read**: its walked output `nd` (field `fi`) is a closed
telescope `bs` over the member `t₀`'s hole applied to the indices `w.getAppArgs`, every piece a
`ShapePiece`; and the generator's `ih` binders and indices (`ihB`) read at the generator's frame
as the shape at the block frame (`ih_frame_read`).  The walk's data are `SpecWF.ftOf_walked`'s;
`hop`, `hws` the generator's opening of the constructor (`classGenRule_spec`). -/
theorem _root_.ConLeche.SpecWF.recField (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) {t j : Nat}
    {i₀ : Nat} {nds : List Expr} {cur : Expr}
    (CW : ConLeche.CtorWalk (s.env₁ env) s.p i₀ j (blkCtor s.p i₀ j) nds cur)
    (htyN : (ctorAt s.g t j).tyN = (closeTelescope nds (s.p.nP + s.p.k) cur).replaceFVars
      (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []))
    (hlen : nds.length = (ctorAt s.g t j).nF) (hcur : Frame (s.p.nP + s.p.k + nds.length) cur)
    (hnds : ∀ l nd, nds[l]? = some nd → Frame (s.p.nP + s.p.k + l) nd ∧
      nd.constsResolve (s.env₁ env) = true)
    (hkind : ∀ l nd, nds[l]? = some nd → ((ctorAt s.g t j).kinds.getD l .ordinary = .ordinary ↔
      nd.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false))
    (htie : ∀ l nd t' tele, nds[l]? = some nd →
      (ctorAt s.g t j).kinds.getD l .ordinary = .recursive t' tele →
      (s.g.cls.getD t' default).member.isSome = true →
      ∃ t₀, (s.g.cls.getD t' default).member = some t₀ ∧
        ConLeche.WalkRecShape (rootCtx s.p (s.env₁ env)) (s.p.nP + s.p.k)
          (s.p.nP + s.p.k + l) t₀ nd ∧ nd.piArity = tele)
    {fvs ws : List Expr} {res : Expr}
    (hop : ConLeche.openPisAtFvars (ctorAt s.g t j).nF (ctorAt s.g t j).tyD s.g.pre.length =
      some (fvs, res))
    (hws : ConLeche.targetPiDomsWith fvs (ctorAt s.g t j).tyN = some ws)
    {r fi t' tele : Nat} (hq : (ctorAt s.g t j).recs[r]? = some (fi, t', tele))
    (ht' : t' < s.g.cls.length) {ps : List V} (hps : ps.length = s.g.nP) :
    ∃ (bs : List Expr) (w ty : Expr) (t₀ : Nat) (nd : Expr),
      nds[fi]? = some nd ∧ nd = closeTelescope bs (s.p.nP + s.p.k + fi) w ∧
      (s.g.cls.getD t' default).member = some t₀ ∧ w.getAppFn = .fvar (s.p.nP + t₀) ty ∧
      t₀ < s.p.k ∧ w.getAppArgs.length = s.p.nIdxs.getD t₀ 0 ∧
      (∀ b ∈ bs, b.looseBVarsBounded 0 = true) ∧ w.looseBVarsBounded 0 = true ∧
      (∀ m b, bs[m]? = some b → ShapePiece (s.env₁ env) s.p.memberNames s.p.lps s.p.nP s.p.k fi
        (fun i => (ctorAt s.g t j).kinds.getD i .ordinary = .ordinary) m b) ∧
      (∀ a ∈ w.getAppArgs, ShapePiece (s.env₁ env) s.p.memberNames s.p.lps s.p.nP s.p.k fi
        (fun i => (ctorAt s.g t j).kinds.getD i .ordinary = .ordinary) bs.length a) ∧
      (ihB s.g t j r).1.length = bs.length ∧
      ∀ (M : Name → List Nat → V) (φ : Name → Nat) (vals hs : List V),
        vals.length = (ctorAt s.g t j).nF →
        HEq (openTele M φ ρ₀ (setFs σ₀ 0 (xs0 s.g ps ++ vals))
            (s.g.pre.length + (ctorAt s.g t j).nF) ((ihB s.g t j r).1.map s.g.binder))
          (openTele M φ ρ₀ (blockFrame s.p.nP s.p.k ps hs vals) (s.p.nP + s.p.k + fi) bs) ∧
        ∀ as : List V, as.length = bs.length →
          (ihB s.g t j r).2.map (eval M φ (setFs (setFs σ₀ 0 (xs0 s.g ps ++ vals))
              (s.g.pre.length + (ctorAt s.g t j).nF) as) ρ₀) =
            w.getAppArgs.map (eval M φ (setFs (blockFrame s.p.nP s.p.k ps hs vals)
              (s.p.nP + s.p.k + fi) as) ρ₀) := by
  obtain ⟨hfi, hkfi⟩ := ClassCtor.recs_kind hq
  obtain ⟨nd, hnd⟩ : ∃ nd, nds[fi]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hmem' : (s.g.cls.getD t' default).member.isSome = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
    exact hplainB _ (List.getElem_mem ht')
  obtain ⟨t₀, hmt₀, hsh, hpa⟩ := htie fi nd t' tele hnd hkfi hmem'
  obtain ⟨bs, w, ty, rfl, hfn, hhi, hwlen, hfree, hbsf, hbsc, hwc⟩ := walkRecShape_close hsh
  rw [Model.rootCtx_hiAt, Model.rootCtx_nP] at hhi
  rw [Model.rootCtx_nP] at hfn
  have htele : tele = bs.length := by
    rw [← hpa, Expr.piArity_closeTelescope, Expr.piArity_of_getAppFn_ne fun _ _ h => by
      rw [hfn] at h; exact nomatch h]
    rfl
  subst htele
  -- the frame's pieces
  obtain ⟨-, -, hrf⟩ := W.canonParams
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hpar : ∀ y ∈ (rootCtx s.p (s.env₁ env)).params, y.looseBVarsBounded 0 = true := by
    intro y hy
    have hy' : y ∈ s.g.params := by rw [← hrf]; exact hy
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy'
    obtain ⟨ty, hx⟩ := hpv q _ (List.getElem?_eq_getElem hq)
    rw [hx]; rfl
  obtain ⟨hif, -, hic⟩ := ConLeche.nestHoleImg_nil_facts (rootCtx s.p (s.env₁ env)) hpar
  rw [Model.rootCtx_hiAt, Model.rootCtx_nP] at hif
  have himgN : ∀ l, (l < s.p.nP ∨ s.p.nP + s.p.k ≤ l) →
      ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) [] l = none := by
    intro l hl
    cases h : ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) [] l with
    | none => rfl
    | some y => exact absurd ((hif l).mp (by simp [h])) (by omega)
  have hfvl : fvs.length = (ctorAt s.g t j).nF := ConLeche.Verify.openPisAtFvars_length _ hop
  have hfvx : ∀ i x, fvs[i]? = some x → ∃ ty, x = Expr.fvar (s.g.pre.length + i) ty :=
    fun i x hx => ConLeche.openPisAtFvars_index _ _ _ hop i x hx
  have hfvc : ∀ y ∈ fvs, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    obtain ⟨ty, rfl⟩ := hfvx q y hq
    rfl
  have hndc : ∀ y ∈ nds, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    exact (hnds q y hq).1.2.1
  -- the generator's walked domain at the field
  have hwsl : ws.length = fvs.length := ConLeche.targetPiDomsWith_length _ _ _ hws
  rw [htyN] at hws
  obtain ⟨nd', hnd', hwsfi⟩ := ConLeche.targetPiDomsWith_close nds _ cur _ fvs ws
    (fun i hi => himgN i (.inr hi)) hic hfvc hndc hcur.2.1 (by omega) hws fi _
    (List.getElem?_eq_getElem (by omega))
  rw [hnd] at hnd'; cases hnd'
  -- opened at the `ih` frame
  obtain ⟨xs, hop2, hxl, hxs⟩ := open_closeTelescope_replaceFVars bs (s.p.nP + s.p.k + fi) w
    (extendF (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (s.p.nP + s.p.k) (fvs.take fi))
    (s.g.pre.length + (ctorAt s.g t j).nF)
    (fun i hi => by
      unfold extendF
      rw [ite_eq_right (by simp; omega)]
      exact himgN i (.inr (by omega)))
    (fun i y hy => by
      unfold extendF at hy
      split at hy
      · exact hfvc y (List.mem_of_mem_take (List.mem_of_getElem? hy))
      · exact hic i y hy)
    hbsc hwc
  have hwsfi' : ws[fi]? = some ((closeTelescope bs (s.p.nP + s.p.k + fi) w).replaceFVars
      (extendF (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (s.p.nP + s.p.k)
        (fvs.take fi))) := by
    rw [List.getElem?_eq_getElem (by omega), hwsfi]
  have hB : ihB s.g t j r = (xs, (w.replaceFVars (extendF (extendF
      (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (s.p.nP + s.p.k) (fvs.take fi))
      (s.p.nP + s.p.k + fi) xs)).getAppArgs.drop (s.g.cls.getD t' default).nPc) := by
    unfold ihB
    rw [← htyN] at hws
    simp only [hop, hws, Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, hq,
      hwsfi', ConLeche.ClassGen.ihParts, hop2]
    rfl
  obtain ⟨-, -, -, -, hnPc, -⟩ := W.memberAt hplainB ht'
  have hG : ∃ y, extendF (extendF (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) [])
      (s.p.nP + s.p.k) (fvs.take fi)) (s.p.nP + s.p.k + fi) xs (s.p.nP + t₀) = some y ∧
      y.getAppArgs = s.g.params := by
    unfold extendF
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    simp only [ConLeche.nestHoleImg]
    rw [ite_eq_left (by rw [Model.rootCtx_hiAt]; simp only [Model.rootCtx_nP]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [Expr.getAppArgs_mkAppN]
    simp only [rootCtx, BlockShape.nestCtx, hrf]
    rfl
  obtain ⟨y, hy, hya⟩ := hG
  have hargs : (w.replaceFVars (extendF (extendF
      (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (s.p.nP + s.p.k) (fvs.take fi))
      (s.p.nP + s.p.k + fi) xs)).getAppArgs.drop (s.g.cls.getD t' default).nPc =
      w.getAppArgs.map (·.replaceFVars (extendF (extendF
      (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (s.p.nP + s.p.k) (fvs.take fi))
      (s.p.nP + s.p.k + fi) xs)) := by
    have hw' : w = Expr.mkAppN (.fvar (s.p.nP + t₀) ty) w.getAppArgs := by
      rw [← hfn]; exact (Expr.mkAppN_getApp w).symm
    conv => lhs; rw [hw']
    rw [replaceFVars_mkAppN]
    simp only [Expr.replaceFVars, hy]
    rw [Expr.getAppArgs_mkAppN, Option.getD_some, hya, hnPc, List.drop_left' (by rw [hpl])]
  rw [hargs] at hB
  -- the shape's pieces
  have hlvnd : lvlOkE s.p.lps (closeTelescope bs (s.p.nP + s.p.k + fi) w) = true :=
    lvlOkE_closeTelescope (lvlOkE_of_defined CW.lps) hnd
  have hrnf := walkedPieces_rnf (RNF.of_constsResolve (hnds fi _ hnd).2)
  have hscope : ∀ l, (closeTelescope bs (s.p.nP + s.p.k + fi) w).nestOcc [] l (l + 1) = true →
      l < s.p.nP + s.p.k + fi := by
    intro l hl
    obtain ⟨z, hz, hzl⟩ := leaf_of_nestOcc' hl
    exact hzl ▸ Expr.fvarLeaves_lt_of_wscoped (hnds fi _ hnd).1.1 z hz
  have hOk : ∀ (e : Expr) (m : Nat), e.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false →
      (∀ l, e.nestOcc [] l (l + 1) = true → ¬ (s.p.nP + s.p.k + fi ≤ l ∧
        l < s.p.nP + s.p.k + fi + m) →
        (closeTelescope bs (s.p.nP + s.p.k + fi) w).nestOcc [] l (l + 1) = true) →
      ∀ l, e.nestOcc [] l (l + 1) = true → l < s.p.nP ∨
        (s.p.nP + s.p.k ≤ l ∧ l < s.p.nP + s.p.k + fi ∧
          (ctorAt s.g t j).kinds.getD (l - (s.p.nP + s.p.k)) .ordinary = .ordinary) ∨
        (s.p.nP + s.p.k + fi ≤ l ∧ l < s.p.nP + s.p.k + fi + m) := by
    intro e m hfree hlift l hl
    by_cases hd : s.p.nP + s.p.k + fi ≤ l ∧ l < s.p.nP + s.p.k + fi + m
    · exact .inr (.inr hd)
    have hnl := hlift l hl hd
    have hlt := hscope l hnl
    by_cases h1 : l < s.p.nP
    · exact .inl h1
    by_cases h2 : l < s.p.nP + s.p.k
    · have := nestOcc_of_ment (names := s.p.memberNames) (Nat.le_of_not_lt h1) h2 e hl
      rw [hfree] at this; exact absurd this (by simp)
    refine .inr (.inl ⟨by omega, by omega, ?_⟩)
    by_cases hk : (ctorAt s.g t j).kinds.getD (l - (s.p.nP + s.p.k)) .ordinary = .ordinary
    · exact hk
    exfalso
    obtain ⟨ndi, hndi⟩ : ∃ ndi, nds[l - (s.p.nP + s.p.k)]? = some ndi :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hoc : ndi.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = true := by
      cases h : ndi.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) with
      | true => rfl
      | false => exact absurd ((hkind _ ndi hndi).mpr h) hk
    have hno := CW.u4_ment hcur (fun l nd h => (hnds l nd h).1) hnd hndi (by omega) hoc
    rw [show s.p.nP + s.p.k + (l - (s.p.nP + s.p.k)) = l by omega] at hno
    rw [hno] at hnl; exact absurd hnl (by simp)
  have hPb : ∀ m b, bs[m]? = some b → ShapePiece (s.env₁ env) s.p.memberNames s.p.lps s.p.nP
      s.p.k fi (fun i => (ctorAt s.g t j).kinds.getD i .ordinary = .ordinary) m b :=
    fun m b hb => ⟨hrnf.1 b (List.mem_of_getElem? hb), hbsf b (List.mem_of_getElem? hb),
      lvlOkE_closeTelescope hlvnd hb,
      hOk b m (hbsf b (List.mem_of_getElem? hb))
        fun l hl hd => (closeTelescope_ment bs _ w).1 m b hb hl hd⟩
  have hPw : ∀ a ∈ w.getAppArgs, ShapePiece (s.env₁ env) s.p.memberNames s.p.lps s.p.nP
      s.p.k fi (fun i => (ctorAt s.g t j).kinds.getD i .ordinary = .ordinary) bs.length a :=
    fun a ha => ⟨hrnf.2 a ha, hfree a ha,
      lvlOkE_getAppArgs w (lvlOkE_closeTelescope_body hlvnd) a ha,
      hOk a bs.length (hfree a ha)
        fun l hl hd => (closeTelescope_ment bs _ w).2 (nestOcc_of_mem_getAppArgs ha hl) hd⟩
  refine ⟨bs, w, ty, t₀, _, hnd, rfl, hmt₀, hfn, by omega, by rw [hwlen]; rfl, hbsc, hwc, hPb, hPw,
    by rw [hB]; exact hxl, fun M φ vals hs hvl => ?_⟩
  -- the generator's prefix spine
  have hpsl : ps.length = s.p.nP := hps.trans W.gnP
  have hxl0 : (xs0 s.g ps).length = s.g.pre.length := by
    unfold xs0
    rw [ConLeche.ClassGen.prefixBinders_length W.genScoped.pre, W.genScoped.params_len]
    simp [hps]
  have hnP : s.p.nP ≤ s.g.pre.length := by rw [← hxl0]; unfold xs0; simp; omega
  have hps0 : ∀ l, l < s.p.nP → (xs0 s.g ps).getD l empty = ps.getD l empty := by
    intro l hl
    unfold xs0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  have R := ih_frame_read (M := M) (φ := φ) (hs := hs) (ps := ps)
    (img := ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) [])
    (fun l hl => himgN l (.inl hl)) hic
    (fun i hi => hfvx i _ (List.getElem?_eq_getElem (by omega)) |>.imp fun ty h => by
      rw [List.getElem?_eq_getElem (by omega), h])
    (by omega) hfvc hxl hxs
    (fun m b hb l hl => (hPb m b hb).2.2.2 l hl |>.imp_right (Or.imp_left fun h => ⟨h.1, h.2.1⟩))
    (fun a ha l hl => (hPw a ha).2.2.2 l hl |>.imp_right (Or.imp_left fun h => ⟨h.1, h.2.1⟩))
    hnP hxl0 hps0 (by omega) hvl
  rw [hB]
  exact R

/-- **A recursive field's `ih` data in a model of the block is the signature's**
(`TypingSide.ihTele`, `TypingSide.ihIs` at `M'`, the signature read in the pre-block model `m.M`
at `φ₀`): the `ih` telescope and indices of `genIhd`'s `r`-th record are `runTSig`'s at the
ordinary fields before the field (`SpecWF.recField` at both readings, `shape_switch` between
them). -/
theorem _root_.ConLeche.SpecWF.ihRead (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ φ₀ : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ₀ n) {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout s.g (runTSig m.M φ₀ s.g ps).sig rof rlvls)
    {t j : Nat} (ht : t < s.g.cls.length) (hj : j < (s.g.ctors.getD t []).length) {fs : List V}
    (hfs : FitsS (ftOf M' φ s.g ps t j) fs) {r : Nat} {q : GenIh V}
    (hq : (genIhd M' φ s.g (idRd s.g) (xs0 s.g ps) t j fs)[r]? = some q) :
    HEq q.tele ((runTSig m.M φ₀ s.g ps).pt t j r ((ordOf (kindsB (ctorAt s.g t j)) fs).take
        (ordBefore (kindsB (ctorAt s.g t j)) r))) ∧
      q.n = (runTSig m.M φ₀ s.g ps).pn t j r ∧
      ∀ a, a.length = q.n → q.is a = (runTSig m.M φ₀ s.g ps).ix t j r
        ((ordOf (kindsB (ctorAt s.g t j)) fs).take (ordBefore (kindsB (ctorAt s.g t j)) r)) a := by
  have hts : t < s.g.slots.length := L.lt_slots ht
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov M' hag hF
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps := hpf
  obtain ⟨i₀, nds, cur, -, CW, htyN, hlen, hcur, hnds, hkind, htie, -⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf' (W.hsOf_mem m hoff hag hF hpf')
      ht hts hj
  have hrl : r < (ctorAt s.g t j).recs.length := by
    have := (List.getElem?_eq_some_iff.mp hq).1
    simpa [genIhd, ctorAt] using this
  obtain ⟨⟨fi, t', tele⟩, hqr⟩ : ∃ e, (ctorAt s.g t j).recs[r]? = some e :=
    ⟨_, List.getElem?_eq_getElem hrl⟩
  have ht' : t' < s.g.cls.length := L.rec_lt ht hj (List.mem_of_getElem? hqr)
  obtain ⟨rhs, hrule⟩ := L.rule t ht j hj
  obtain ⟨-, fvs, res, ws, -, -, -, hop, hws, -⟩ := classGenRule_spec hrule
  obtain ⟨bs, w, ty, t₀, nd, -, -, -, -, -, -, -, -, hPb, hPw, hBl, HR⟩ :=
    W.recField hplainB CW htyN hlen hcur hnds hkind htie hop hws hqr ht' hps
  obtain ⟨hn, hT, his⟩ := genIhd_getElem_ihB hq
  -- the ordinary fields before the field
  have hfl : fs.length = (kindsB (ctorAt s.g t j)).length := by
    rw [kindsB_length]; exact hfs.length_eq
  have hpos := congrArg (·[r]?) (recs_fst (ctorAt s.g t j))
  simp only [List.getElem?_map, hqr, Option.map_some] at hpos
  obtain ⟨hkt, hcnt⟩ := recPos_of_filter _ r fi hpos.symm
  have hfiK : fi < (kindsB (ctorAt s.g t j)).length := (List.getElem?_eq_some_iff.mp hkt).1
  rw [ordBefore_of_recPos _ fi r hkt hcnt]
  have hv : ∀ i, i < fi → (ctorAt s.g t j).kinds.getD i .ordinary = .ordinary →
      fs.getD i empty = (fillW (kindsB (ctorAt s.g t j)) ((ordOf (kindsB (ctorAt s.g t j)) fs).take
        (((kindsB (ctorAt s.g t j)).take fi).count false))).getD i empty := by
    intro i hi hk
    have hiK : i < (kindsB (ctorAt s.g t j)).length := by omega
    rw [fillW_ordOf_take hfl (by omega) hi (by
      rw [List.getElem?_eq_getElem hiK, (kindsB_getElem_false hiK).mpr hk])]
  have hfill : (fillW (kindsB (ctorAt s.g t j)) ((ordOf (kindsB (ctorAt s.g t j)) fs).take
      (((kindsB (ctorAt s.g t j)).take fi).count false))).length = (ctorAt s.g t j).nF := by
    simp [fillW, wenc_length, kindsB_length]
  have SW := shape_switch hPb hPw (W.agreeOff hag).symm hφ (ps := ps) (hs₁ := []) (hs₂ := []) hv
  have R₁ := HR M' φ fs [] (by rw [hfl, kindsB_length])
  have R₂ := HR m.M φ₀ _ [] hfill
  refine ⟨hT.trans (R₁.1.trans ((heq_of_eq SW.1).trans R₂.1.symm)), hn, fun a ha => ?_⟩
  have hal : a.length = bs.length := by rw [ha, hn, List.length_map, hBl]
  rw [his a, R₁.2 a hal, SW.2 a hal, ← R₂.2 a hal]
  rfl

/-- **A recursive field's domain in a model of the block is the signature's recursive domain at
the model's carriers** (`TypingSide.recDom` at `M'`, carriers `rX M' φX`): the field's walked
output, a closed telescope over the member's hole (`eval_walkRec`), read at `M'`'s holes, is the
signature's `ih` telescope over the carrier of the field's class at the `ih` indices
(`SpecWF.recField`, `shape_switch`). -/
theorem _root_.ConLeche.SpecWF.recDom (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ φ₀ φX : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ₀ n) (hφX : ∀ n ∈ s.p.lps, φ n = φX n)
    {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout s.g (runTSig m.M φ₀ s.g ps).sig rof rlvls)
    {t j : Nat} (ht : t < s.g.cls.length) (hj : j < (s.g.ctors.getD t []).length) (as : List V)
    (hfa : FitsP (ftOf M' φ s.g ps t j) as) (hl : as.length < (kindsB (ctorAt s.g t j)).length)
    (hk : (kindsB (ctorAt s.g t j))[as.length] = true) :
    teleNth (ftOf M' φ s.g ps t j) as.length as =
      (runTSig m.M φ₀ s.g ps).rdX (rX M' φX s.g ps) t j
        (((kindsB (ctorAt s.g t j)).take as.length).count true)
        (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as) := by
  have hts : t < s.g.slots.length := L.lt_slots ht
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov M' hag hF
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps := hpf
  obtain ⟨i₀, nds, cur, -, CW, htyN, hlen, hcur, hnds, hkind, htie, -⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf' (W.hsOf_mem m hoff hag hF hpf')
      ht hts hj
  -- the field is the `r`-th recursive one
  have hkt : (kindsB (ctorAt s.g t j))[as.length]? = some true := by
    rw [List.getElem?_eq_getElem hl, hk]
  have hpos := filter_of_recPos _ _ hkt
  rw [← recs_fst, List.getElem?_map] at hpos
  obtain ⟨⟨fi, t', tele⟩, hqr, hfi⟩ := Option.map_eq_some_iff.mp hpos
  simp only at hfi
  subst hfi
  have ht' : t' < s.g.cls.length := L.rec_lt ht hj (List.mem_of_getElem? hqr)
  obtain ⟨rhs, hrule⟩ := L.rule t ht j hj
  obtain ⟨-, fvs, res, ws, -, -, -, hop, hws, -⟩ := classGenRule_spec hrule
  obtain ⟨bs, w, ty, t₀, nd, hnd, rfl, hmt₀, hfn, ht₀, -, hbsc, hwc, hPb, hPw, hBl, HR⟩ :=
    W.recField hplainB CW htyN hlen hcur hnds hkind htie hop hws hqr ht' hps
  have hps₁ : ps.length = s.p.nP := by rw [hps, W.gnP]
  have hlt : as.length < (ctorAt s.g t j).nF := by rwa [kindsB_length] at hl
  -- the declared domain is the walked output's value, at `M'`'s holes
  rw [W.ftOf_fnOf_run hplainB m hoff hcov hag hF hps hpf ht hts hj as hfa hlt,
    W.fnOf_read htyN hlen hcur (fun l nd h => (hnds l nd h).1) M' φ hps₁ as _ hnd,
    eval_walkRec _ (closeOk_of_fvarsBelow hbsc hwc (hnds _ _ hnd).1.1.fvarsBelow) hfn (by omega)]
  -- the signature's side, at the fill
  have hfill : (fillW (kindsB (ctorAt s.g t j))
      (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as)).length = (ctorAt s.g t j).nF := by
    simp [fillW, wenc_length, kindsB_length]
  have hv : ∀ i, i < as.length → (ctorAt s.g t j).kinds.getD i .ordinary = .ordinary →
      as.getD i empty = (fillW (kindsB (ctorAt s.g t j))
        (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as)).getD i empty := by
    intro i hi hki
    have hiK : i < (kindsB (ctorAt s.g t j)).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, fillW,
      wenc_ordOf_take _ as _ i (by omega) hi
        (by rw [List.getElem?_eq_getElem hiK, (kindsB_getElem_false hiK).mpr hki])]
  have SW := shape_switch hPb hPw (W.agreeOff hag).symm hφ (ps := ps)
    (hs₁ := hsOf M' φ s.p ps) (hs₂ := []) hv
  have R₂ := HR m.M φ₀ _ [] hfill
  have hord : ordBefore (kindsB (ctorAt s.g t j))
      (((kindsB (ctorAt s.g t j)).take as.length).count true) =
      ((kindsB (ctorAt s.g t j)).take as.length).count false :=
    ordBefore_of_recPos _ _ _ hkt rfl
  -- the carrier of the field's class at the indices
  obtain ⟨-, -, hclv, hcds, -, -, i', hmi', -, -, hind⟩ := W.memberAt hplainB ht'
  obtain rfl : t₀ = i' := Option.some.inj (hmt₀.symm.trans hmi')
  have htg : (runTSig m.M φ₀ s.g ps).tg t j (((kindsB (ctorAt s.g t j)).take as.length).count
      true) = t' := by
    show genRecIdx (idRd s.g) (((ctorAt s.g t j).recs.getD _ default).2.1) = t'
    rw [List.getD_eq_getElem?_getD, hqr, Option.getD_some]
    exact genRecIdx_idRd (L.lt_slots ht')
  unfold TSig.rdX
  rw [htg]
  refine piTele_heq (by simp [hBl]) ((heq_of_eq SW.1).trans R₂.1.symm) fun a ha => ?_
  have hal : a.length = bs.length := by simpa using ha.length_eq
  show _ = rX M' φX s.g ps t' ((ihB s.g t j _).2.map (eval m.M φ₀ (setFs (setFs σ₀ 0
    (xs0 s.g ps ++ fillW (kindsB (ctorAt s.g t j))
      (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as))) _ a) ρ₀))
  rw [R₂.2 a hal, ← SW.2 a hal]
  unfold rX
  rw [hclv, hcds, W.params_eval (Nat.le_of_eq hps₁.symm), List.take_of_length_le (Nat.le_of_eq hps₁),
    hind, memberNames_getD ht₀, appList_append]
  have hsh : blockFrame s.p.nP s.p.k ps (hsOf M' φ s.p ps) as (s.p.nP + t₀) =
      appList (M' (blkMem s.p t₀).cvT.name ((s.p.lps.map Level.param).map (Level.eval φ))) ps := by
    simp only [blockFrame, show ¬ s.p.nP + t₀ < s.p.nP by omega,
      show s.p.nP + t₀ < s.p.nP + s.p.k by omega, ↓reduceIte, Nat.add_sub_cancel_left, hsOf,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht₀, Option.map_some,
      Option.getD_some]
  rw [hsh]
  congr 3
  refine List.map_congr_left fun u hu => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hu
  exact hφX n hn

/-- **The typing lemma's piece from the spec** (`TypingSide`): a model `M'` of the block, read at
`φ`, against the signature read in the pre-block model at `φ₀`, carriers `M'`'s at `φX`, the three
valuations agreeing on the block's level parameters (`SpecWF.ordDom`, `SpecWF.recDom`,
`SpecWF.ihRead`, `SpecWF.res`). -/
theorem _root_.ConLeche.SpecWF.typingSide (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ φ₀ φX : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ₀ n) (hφX : ∀ n ∈ s.p.lps, φ n = φX n)
    {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout s.g (runTSig m.M φ₀ s.g ps).sig rof rlvls) :
    TypingSide s.g ps (runTSig m.M φ₀ s.g ps) M' φ (rX M' φX s.g ps) where
  ordDom t j as ht hj hfa h hk :=
    W.ordDom hplainB m hoff hcov hag hF hφ hps hpf ht (L.lt_slots ht) hj as hfa h hk
  recDom t j as ht hj hfa h hk :=
    W.recDom hplainB m hoff hcov hag hF hφ hφX hps hpf L ht hj as hfa h hk
  ihTele t j fs ht hj hfs r h a := by
    obtain ⟨hT, hn, -⟩ := W.ihRead hplainB m hoff hcov hag hF hφ hps hpf L ht hj hfs
      (List.getElem?_eq_getElem h)
    exact FitsS_of_heq hn hT a
  ihIs t j fs ht hj hfs r h a ha := by
    obtain ⟨-, hn, his⟩ := W.ihRead hplainB m hoff hcov hag hF hφ hps hpf L ht hj hfs
      (List.getElem?_eq_getElem h)
    exact his a (ha.length_eq.trans hn.symm)
  res t j fs ht hj hfs :=
    W.res hplainB m hoff hcov hag hF hφ hps hpf ht (L.lt_slots ht) hj fs hfs

end Spec

end ConLeche.Unique
