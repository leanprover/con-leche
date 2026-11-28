module

public import ConLeche.Model.RulesS.Kit

public section

/-!
# Opening a ∀-telescope at free variables, on values (task NOTERM, wave B)

The `eval` law of `openPisAtFvars` (RECIPE deviation 5's assignment to L3): opening the first
`n` binders of a framed, graded telescope `C` at the free variables `i, i+1, …` and placing the
values `zs` (a fit of the telescope) at those levels reads the residual as the telescope's body
under `zs` pushed, the residual's domain as the next binder's domain, and places every opener
(`openPisAtFvars_sem`).  It replaces `denote_openPis`, `ctxOk_opened` and the opened context
`Δa` of `Model/OpenedCtx.lean`.
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level BVarIdx push ρ₀ openPisAtFvars)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## Model-free telescope facts -/

theorem stripPis_mono : ∀ {n k : Nat} {e : Expr}, (e.stripPis n).isSome = true → k ≤ n →
    (e.stripPis k).isSome = true
  | _, 0, _, _, _ => by simp [Expr.stripPis]
  | 0, _ + 1, _, _, hk => absurd hk (by omega)
  | n + 1, k + 1, .forallE _ b, h, hk => by
    simp only [Expr.stripPis, Option.isSome_map] at h ⊢
    exact stripPis_mono h (by omega)
  | _ + 1, _ + 1, .bvar _, h, _ | _ + 1, _ + 1, .fvar _ _, h, _ | _ + 1, _ + 1, .sort _, h, _
  | _ + 1, _ + 1, .const _ _, h, _ | _ + 1, _ + 1, .app _ _, h, _
  | _ + 1, _ + 1, .lam _ _, h, _ | _ + 1, _ + 1, .letE _ _ _, h, _
  | _ + 1, _ + 1, .lit _, h, _ | _ + 1, _ + 1, .proj _ _ _, h, _ => by simp [Expr.stripPis] at h

theorem piBody_instantiate1 (a : Expr) : ∀ (n : Nat) {B : Expr} (k : Nat),
    (B.stripPis n).isSome = true →
    piBody n (B.instantiate1 a k) = (piBody n B).instantiate1 a (k + n)
  | 0, _, _, _ => rfl
  | n + 1, .forallE A C, k, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    show piBody n (C.instantiate1 a (k + 1)) = (piBody n C).instantiate1 a (k + (n + 1))
    rw [piBody_instantiate1 a n (k + 1) h, Nat.add_assoc, Nat.add_comm 1 n]
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

theorem piBody_forallE : ∀ (n : Nat) {B : Expr}, (B.stripPis (n + 1)).isSome = true →
    ∃ C, piBody n B = .forallE (piDom n B) C
  | 0, .forallE A C, _ => ⟨C, rfl⟩
  | n + 1, .forallE _ C, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    exact piBody_forallE n h
  | _, .bvar _, h | _, .fvar _ _, h | _, .sort _, h | _, .const _ _, h | _, .app _ _, h
  | _, .lam _ _, h | _, .letE _ _ _, h | _, .lit _, h | _, .proj _ _ _, h => by
    simp [Expr.stripPis] at h

theorem piDom_instantiate1 (a : Expr) (n : Nat) {B : Expr} (k : Nat)
    (h : (B.stripPis (n + 1)).isSome = true) :
    piDom n (B.instantiate1 a k) = (piDom n B).instantiate1 a (k + n) := by
  obtain ⟨C, hC⟩ := piBody_forallE n h
  have h' := piBody_instantiate1 a n k (stripPis_mono h (by omega))
  rw [hC] at h'
  unfold piDom
  rw [h']
  rfl

theorem fvarsBelow_piBody {d : Nat} : ∀ (n : Nat) {e : Expr}, Expr.fvarsBelow d e →
    Expr.fvarsBelow d (piBody n e)
  | 0, _, h => h
  | n + 1, .forallE _ _, h => fvarsBelow_piBody n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

theorem fvarsBelow_piDom {d : Nat} (n : Nat) {e : Expr} (h : Expr.fvarsBelow d e) :
    Expr.fvarsBelow d (piDom n e) := by
  have hb := fvarsBelow_piBody n h
  unfold piDom
  split
  · next A _ heq => rw [heq] at hb; exact hb.1
  · exact hb

/-- **The `k`-th opener is a free variable at the `k`-th binder's domain**, as the opening of
the first `k` binders leaves it. -/
theorem openPisAtFvars_dom : ∀ (n : Nat) {C : Expr} {i : Nat} {fvs : List Expr} {r : Expr},
    openPisAtFvars n C i = some (fvs, r) → ∀ k, k < n →
      ∃ fvsk D B, openPisAtFvars k C i = some (fvsk, .forallE D B) ∧
        fvs[k]? = some (.fvar (i + k) D)
  | 0, _, _, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, .forallE dom body, i, fvs, r, h, k, hk => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' e' h' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases k with
      | zero => exact ⟨[], dom, body, rfl, by simp⟩
      | succ k =>
        obtain ⟨fvsk, D, B, hk', hx⟩ := openPisAtFvars_dom n h' k (by omega)
        refine ⟨.fvar i dom :: fvsk, D, B, ?_, ?_⟩
        · simp only [openPisAtFvars, hk']
        · simp only [List.getElem?_cons_succ, hx]
          congr 2; omega
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by simp [openPisAtFvars] at h

/-! ## Valuations -/

/-- Levels `i, i+1, …` set to the values, in order. -/
def setFList (σ : Nat → V) : Nat → List V → Nat → V
  | _, [] => σ
  | i, z :: zs => setFList (setF σ i z) (i + 1) zs

omit [SetTheory V] in
theorem setFList_nil (σ : Nat → V) (i : Nat) : setFList σ i [] = σ := by rfl

omit [SetTheory V] in
theorem setFList_cons (σ : Nat → V) (i : Nat) (z : V) (zs : List V) :
    setFList σ i (z :: zs) = setFList (setF σ i z) (i + 1) zs := by rfl

omit [SetTheory V] in
theorem setFList_lt : ∀ (zs : List V) {i l : Nat} (σ : Nat → V), l < i → setFList σ i zs l = σ l
  | [], _, _, _, _ => rfl
  | z :: zs, i, l, σ, h => by
    rw [setFList, setFList_lt zs _ (by omega), setF_lt z h]

/-- **Placement transported along a valuation agreeing below the scope.** -/
theorem FvarsOk.congr_below {σ σ' : Nat → V} {d : Nat} {e : Expr}
    (hag : ∀ k, k < d → σ' k = σ k) (hw : Expr.WScoped d e) (h : FvarsOk M φ σ e) :
    FvarsOk M φ σ' e := by
  intro l hl
  obtain ⟨hlt, hwl⟩ := Expr.WScoped_leaves e hw l hl
  have hfb : Expr.fvarsBelow d l.2 := (hwl.mono (Nat.le_of_lt hlt)).fvarsBelow
  obtain ⟨hm, hwd, hty'⟩ := h l hl
  refine ⟨?_, ?_, ?_⟩
  · rw [hag _ hlt, eval_congr_σ hag _ hfb]; exact hm
  · exact (WD_congr_σ hag _ hfb).mpr hwd
  · rw [eval_congr_σ hag _ hfb]; exact hty'

/-! ## The law -/

/-- **Opening a telescope at free variables, on values** (see the module docstring). -/
theorem openPisAtFvars_sem : ∀ (n : Nat) {C : Expr} {i : Nat} {fvs : List Expr} {r : Expr}
    (zs : List V) (σ : Nat → V),
    openPisAtFvars n C i = some (fvs, r) → Frame i C → (C.stripPis n).isSome = true →
    zs.length = n → FvarsOk M φ σ C → WellDenoted M φ σ ρ₀ C →
    FitsS (evalTele M φ σ n ρ₀ C) zs →
    Frame (i + n) r ∧ FvarsOk M φ (setFList σ i zs) r ∧
      (∀ x ∈ fvs, FvarsOk M φ (setFList σ i zs) x) ∧
      (∀ ρ, eval M φ (setFList σ i zs) ρ r = eval M φ σ (pushList zs ρ) (piBody n C)) ∧
      (∀ ρ, WellDenoted M φ (setFList σ i zs) ρ r ↔
        WellDenoted M φ σ (pushList zs ρ) (piBody n C)) ∧
      ((C.stripPis (n + 1)).isSome = true → ∀ D B, r = .forallE D B →
        (∀ ρ, eval M φ (setFList σ i zs) ρ D = eval M φ σ (pushList zs ρ) (piDom n C)) ∧
        (∀ ρ, WellDenoted M φ (setFList σ i zs) ρ D ↔
          WellDenoted M φ σ (pushList zs ρ) (piDom n C)))
  | 0, C, i, fvs, r, zs, σ, h, hf, _, hz, hσ, _, _ => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl := List.length_eq_zero_iff.mp hz
    refine ⟨hf, hσ, fun _ hx => by simp at hx, fun _ => rfl, fun _ => Iff.rfl,
      fun _ D B hr => ?_⟩
    subst hr
    exact ⟨fun _ => rfl, fun _ => Iff.rfl⟩
  | n + 1, .forallE dom body, i, fvs, r, zs, σ, h, hf, hs, hz, hσ, hwd, hfit => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' e' h' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨z, zs', rfl⟩ : ∃ z zs', zs = z :: zs' := by
        cases zs with
        | nil => exact absurd hz (by simp)
        | cons z zs' => exact ⟨z, zs', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hz
      simp only [Expr.stripPis, Option.isSome_map] at hs
      obtain ⟨hfdom, hwb, hbb, hLb, hsdom, hsb⟩ := Frame.binder (Or.inr rfl) hf
      simp only [evalTele, FitsS_cons] at hfit
      obtain ⟨hzd, hfit'⟩ := hfit
      rw [WD_forallE] at hwd
      obtain ⟨hwdom, hIdom, hwbody, -⟩ := hwd
      have hfvb : (Expr.fvar i dom).looseBVarsBounded 0 = true := by
        simp [Expr.looseBVarsBounded]
      have hag : ∀ l, l < i → setF σ i z l = σ l := fun l hl => setF_lt z hl
      have hbB := hwb.fvarsBelow
      -- the opened body: placed, graded, its telescope the body's under `z`
      have hσ1 : FvarsOk M φ (setF σ i z) (body.instantiate1 (.fvar i dom)) :=
        FvarsOk.open (hσ.of_subset hsdom) (hσ.of_subset hsb) hfdom.1 hwb hzd ⟨hwdom, hIdom⟩
      have hwd1 : WellDenoted M φ (setF σ i z) ρ₀ (body.instantiate1 (.fvar i dom)) :=
        (WD_open hbB z ρ₀).mpr (hwbody z hzd)
      obtain ⟨hs1, htele, -⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := setF σ i z) hfvb
        n body 0 ρ₀ hs
      rw [eval_fvar, setF_same, instE_zero] at htele
      have htele' : evalTele M φ (setF σ i z) n (push z ρ₀) body =
          evalTele M φ σ n (push z ρ₀) body :=
        evalTele_congr_σ hag n (push z ρ₀) hbB
      have hfit1 :
          FitsS (evalTele M φ (setF σ i z) n ρ₀ (body.instantiate1 (.fvar i dom))) zs' := by
        rw [htele, htele']; exact hfit'
      obtain ⟨hfr, hσr, hσx, hev, hwdr, hdom⟩ := openPisAtFvars_sem n zs' (setF σ i z) h'
        (Frame.open hfdom hwb hbb hLb) hs1 hz hσ1 hwd1 hfit1
      -- the reading back along the pushed value
      have hback : ∀ (X : Expr) (ρ : BVarIdx → V), Expr.fvarsBelow i X →
          eval M φ (setF σ i z) (pushList zs' ρ) (X.instantiate1 (.fvar i dom) (0 + n)) =
            eval M φ σ (pushList (z :: zs') ρ) X := by
        intro X ρ hX
        rw [eval_instantiate1 hfvb, eval_fvar, setF_same, ← hz, ← pushList_instE, instE_zero,
          eval_congr_σ hag _ hX]
        rfl
      have hbackW : ∀ (X : Expr) (ρ : BVarIdx → V), Expr.fvarsBelow i X →
          (WellDenoted M φ (setF σ i z) (pushList zs' ρ) (X.instantiate1 (.fvar i dom) (0 + n)) ↔
            WellDenoted M φ σ (pushList (z :: zs') ρ) X) := by
        intro X ρ hX
        rw [WD_instantiate1 hfvb _ _ _ (by simp), eval_fvar, setF_same, ← hz, ← pushList_instE,
          instE_zero, WD_congr_σ hag _ hX]
        rfl
      have hsl : setFList σ i (z :: zs') = setFList (setF σ i z) (i + 1) zs' := rfl
      rw [hsl]
      refine ⟨by rw [Nat.add_assoc, Nat.add_comm 1 n] at hfr; exact hfr, hσr, fun x hx => ?_,
        fun ρ => ?_, fun ρ => ?_, fun hs2 D B hr => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · -- the new opener: at level `i`, placed in its domain
          have hag' : ∀ l, l < i + 1 → setFList (setF σ i z) (i + 1) zs' l = setF σ i z l :=
            fun l hl => setFList_lt zs' _ hl
          intro l hl
          rw [Expr.fvarLeaves] at hl
          rcases List.mem_cons.mp hl with rfl | hl
          · have hag2 : ∀ k, k < i → setFList (setF σ i z) (i + 1) zs' k = σ k :=
              fun k hk => (hag' k (by omega)).trans (hag k hk)
            refine ⟨?_, ?_, ?_⟩
            · show setFList (setF σ i z) (i + 1) zs' i ∈ˢ _
              rw [hag' i (by omega), setF_same, eval_congr_σ hag2 _ hfdom.1.fvarsBelow]
              exact hzd
            · exact (WD_congr_σ hag2 _ hfdom.1.fvarsBelow).mpr hwdom
            · rw [eval_congr_σ hag2 _ hfdom.1.fvarsBelow]; exact hIdom
          · exact FvarsOk.congr_below (fun k hk => (hag' k (by omega)).trans (hag k hk))
              hfdom.1 (hσ.of_subset hsdom) l hl
        · exact hσx x hx
      · rw [hev, piBody_instantiate1 _ n 0 hs]
        exact hback _ ρ (fvarsBelow_piBody n hbB)
      · rw [hwdr, piBody_instantiate1 _ n 0 hs]
        exact hbackW _ ρ (fvarsBelow_piBody n hbB)
      · simp only [Expr.stripPis, Option.isSome_map] at hs2
        obtain ⟨h1, h2⟩ := hdom (by
          exact (evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) hfvb (n + 1) body 0 ρ₀
            hs2).1) D B hr
        refine ⟨fun ρ => ?_, fun ρ => ?_⟩
        · rw [h1, piDom_instantiate1 _ n 0 hs2]
          exact hback _ ρ (fvarsBelow_piDom n hbB)
        · rw [h2, piDom_instantiate1 _ n 0 hs2]
          exact hbackW _ ρ (fvarsBelow_piDom n hbB)
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .fvar _ _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .sort _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .const _ _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .app _ _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .lam _ _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .lit _, _, _, _, _, _, h, _, _, _, _, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [openPisAtFvars] at h

end ConLeche.Model.RulesS

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Expr Name BVarIdx push)
open ConLeche.SetTheory.Tower (TeleS FitsS)

variable {V : Type _} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **A graded telescope's next domain is a graded type along every fit.** -/
theorem WD_piDom_of_fit {σ : Nat → V} : ∀ (k : Nat) {C : Expr} {ρ : BVarIdx → V} {zs : List V},
    (C.stripPis (k + 1)).isSome = true → WellDenoted M φ σ ρ C →
    FitsS (evalTele M φ σ k ρ C) zs →
    WellDenotedTy M φ σ (pushList zs ρ) (piDom k C)
  | 0, .forallE A B, ρ, zs, _, hw, hfit => by
    cases zs with
    | nil =>
      rw [WD_forallE] at hw
      exact ⟨hw.1, hw.2.1⟩
    | cons _ _ => exact absurd hfit (by simp [evalTele, FitsS])
  | k + 1, .forallE A B, ρ, zs, hs, hw, hfit => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    cases zs with
    | nil => exact absurd hfit (by simp [evalTele, FitsS])
    | cons z zs' =>
      simp only [evalTele, FitsS_cons] at hfit
      rw [WD_forallE] at hw
      exact WD_piDom_of_fit k (ρ := push z ρ) hs (hw.2.2.1 z hfit.1) hfit.2
  | _, .bvar _, _, _, hs, _, _ | _, .fvar _ _, _, _, hs, _, _ | _, .sort _, _, _, hs, _, _
  | _, .const _ _, _, _, hs, _, _ | _, .app _ _, _, _, hs, _, _ | _, .lam _ _, _, _, hs, _, _
  | _, .letE _ _ _, _, _, hs, _, _ | _, .lit _, _, _, hs, _, _
  | _, .proj _ _ _, _, _, hs, _, _ => by simp [Expr.stripPis] at hs

end ConLeche.Model.RulesS
