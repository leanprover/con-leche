module

public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Model.Inductives.GenFrameS
public import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Inductives.RecCheckScope
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Shift
import ConLeche.Verify.Leaves

public section

/-!
# The defeq tie on values: a class match reads alike (task NOTERM, Gen bulk phase 2)

The recursor check matches a recursor class against an instantiation the positivity check
recorded PER COMPONENT (`targetClassMatch`, ruling 2026-09-27): levels by `Level.isEquivList`,
every parameter by the kernel's defeq — over the class's prefix openers `pfvs`, with the block's
members abstracted to holes on top (`targetAbs … (targetHoles formerTys |pfvs|)`).  What the
model needs is that the FRAMES agree: every parameter pair has one value at the prefix.

* `eval_canon` — moving to the openers at their own indices changes no value (`eval` reads no
  annotation);
* `eval_targetAbs` — the member abstraction read with the holes at the members' values is the
  term itself;
* `param_eval_eq` — one matched pair (`ParamMatch`) has one value at the prefix where neither
  value is the point: a syntactically equal pair directly, a defeq pair by the conditional
  `DefEqClaim` at the prefix extended by the holes (the old `param_read_eq`);
* `params_eval_eq` — the pairwise conditional equations along the class match, upgraded to an
  equation of the two parameter spines where both fit one telescope of types
  (`FitsS.eq_of_cond_getD`);
* `nodeFrameTieS_of` — `NodeFrameTieS` (TargetNodeList) from the claims at the constructors'
  environment and the frames' premises (the old `genNodeFrameTie`).

The old Term half (`walkCtx_holes`, `readAgree_lift`, `keyFrame_eq_of_params`, the chain
readings) is gone: there is no reading to lift.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx PosTree TargetMajor BlockShape ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The canonical move, syntactically -/

/-- Moving to openers at their own indices is invisible to erasure. -/
theorem canon_erasedEq {pfvs : List Expr}
    (hp : ∀ (i : Nat) (x : Expr), pfvs[i]? = some x → ∃ ty, x = .fvar i ty) :
    ∀ (a : Expr), a.fvarsBelow pfvs.length →
      Expr.ErasedEq (ConLeche.targetCanonParams pfvs a) a := by
  intro a
  induction a with
  | bvar i => intro _; exact Expr.ErasedEq.rfl _
  | fvar i ty =>
    intro h
    simp only [Expr.fvarsBelow] at h
    obtain ⟨ty', hty'⟩ := hp i _ (List.getElem?_eq_getElem h)
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars, List.getElem?_eq_getElem h,
      Option.getD_some]
    rw [hty']
    simp [Expr.ErasedEq]
  | sort u => intro _; exact Expr.ErasedEq.rfl _
  | const n us => intro _; exact Expr.ErasedEq.rfl _
  | lit l => intro _; exact Expr.ErasedEq.rfl _
  | app f a ihf iha =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := ihf h.1
    have h2 := iha h.2
    simp only [ConLeche.targetCanonParams] at h1 h2 ⊢
    simp only [ConLeche.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨h1, h2⟩
  | lam t b iht ihb =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := iht h.1
    have h2 := ihb h.2
    simp only [ConLeche.targetCanonParams] at h1 h2 ⊢
    simp only [ConLeche.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨h1, h2⟩
  | forallE t b iht ihb =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := iht h.1
    have h2 := ihb h.2
    simp only [ConLeche.targetCanonParams] at h1 h2 ⊢
    simp only [ConLeche.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨h1, h2⟩
  | letE t v b iht ihv ihb =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := iht h.1
    have h2 := ihv h.2.1
    have h3 := ihb h.2.2
    simp only [ConLeche.targetCanonParams] at h1 h2 h3 ⊢
    simp only [ConLeche.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨h1, h2, h3⟩
  | proj s i e ih =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := ih h
    simp only [ConLeche.targetCanonParams] at h1 ⊢
    simp only [ConLeche.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨trivial, trivial, h1⟩

/-- The canonical move's leaves are the openers'. -/
theorem canon_leaves {pfvs : List Expr} :
    ∀ (a : Expr), a.fvarsBelow pfvs.length →
      ∀ l ∈ (ConLeche.targetCanonParams pfvs a).fvarLeaves, ∃ x ∈ pfvs, l ∈ x.fvarLeaves := by
  intro a
  induction a with
  | bvar i => intro _ l hl; simp [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.fvarLeaves] at hl
  | fvar i ty =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars, List.getElem?_eq_getElem h,
      Option.getD_some] at hl
    exact ⟨_, List.getElem_mem h, hl⟩
  | sort u => intro _ l hl; simp [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.fvarLeaves] at hl
  | const n us => intro _ l hl; simp [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.fvarLeaves] at hl
  | lit v => intro _ l hl; simp [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.fvarLeaves] at hl
  | app f a ihf iha =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars, ConLeche.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf h.1 l hl
    · exact iha h.2 l hl
  | lam t b iht ihb =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars, ConLeche.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | forallE t b iht ihb =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars, ConLeche.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | letE t v b iht ihv ihb =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars, ConLeche.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht h.1 l hl
    · exact ihv h.2.1 l hl
    · exact ihb h.2.2 l hl
  | proj s i e ih =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [ConLeche.targetCanonParams, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.fvarLeaves] at hl
    exact ih h l hl

/-! ## The two moves, on values -/

section Moves

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **Moving to the openers at their own indices changes no value.** -/
theorem eval_canon {pfvs : List Expr}
    (hp : ∀ (i : Nat) (x : Expr), pfvs[i]? = some x → ∃ ty, x = .fvar i ty)
    {a : Expr} (ha : a.fvarsBelow pfvs.length) (σ : Nat → V) (ρ : BVarIdx → V) :
    eval M φ σ ρ (ConLeche.targetCanonParams pfvs a) = eval M φ σ ρ a :=
  eval_erasedEq σ (canon_erasedEq hp a ha) ρ

/-- **The member abstraction, read with every hole at its member's value, is the term.** -/
theorem eval_targetAbs {names : List Name} {lvls : List Level} {formerTys : List Expr}
    {D : Nat} {σ : Nat → V}
    (hH : ∀ (n : Name) (t : Nat), names.findIdx? (· == n) = some t →
      t < formerTys.length → σ (D + t) = M n (lvls.map (Level.eval φ))) :
    ∀ (e : Expr) (ρ : BVarIdx → V),
      eval M φ σ ρ (ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys D) e) =
        eval M φ σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort | lit => intro ρ; rfl
  | const n us =>
    intro ρ
    simp only [ConLeche.targetAbs]
    split
    · rename_i hus
      have hus' : us = lvls := by simpa using hus
      split
      · rename_i t ht
        rcases Nat.lt_or_ge t formerTys.length with hlt | hge
        · rw [List.getD_eq_getElem?_getD, ConLeche.targetHoles, List.getElem?_map,
            List.getElem?_range hlt, Option.map_some, Option.getD_some, eval_fvar, eval_const,
            hH n t ht hlt, hus']
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [ConLeche.targetHoles]; omega),
            Option.getD_none]
      · rfl
    · rfl
  | app f a ihf iha => intro ρ; simp only [ConLeche.targetAbs, eval_app, ihf, iha]
  | lam t b iht ihb =>
    intro ρ; simp only [ConLeche.targetAbs, eval_lam, iht]; congr 1; funext x; exact ihb _
  | forallE t b iht ihb =>
    intro ρ; simp only [ConLeche.targetAbs, eval_forallE, iht]; congr 1; funext x; exact ihb _
  | letE t v b iht ihv ihb => intro ρ; simp only [ConLeche.targetAbs, eval_letE, ihv, ihb]
  | proj s i e ih => intro ρ; simp only [ConLeche.targetAbs, eval_proj, ih]

end Moves

/-! ## One matched pair -/

section Pair

variable {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}

/-- The holes' leaves, at closed former types. -/
theorem targetHoles_leaves {formerTys : List Expr} {D : Nat}
    (hcl : ∀ t, t < formerTys.length → (formerTys.getD t default).hasFvar = false)
    {h : Expr} (hh : h ∈ ConLeche.targetHoles formerTys D) {l : Nat × Expr}
    (hl : l ∈ h.fvarLeaves) :
    ∃ t, t < formerTys.length ∧ l = (D + t, formerTys.getD t default) := by
  simp only [ConLeche.targetHoles, List.mem_map, List.mem_range] at hh
  obtain ⟨t, ht, rfl⟩ := hh
  simp only [ConLeche.Expr.fvarLeaves, List.mem_cons,
    ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar (hcl t ht), List.not_mem_nil, or_false] at hl
  exact ⟨t, ht, hl⟩

/-- **One matched parameter pair has one value at the prefix, off the point** (the old
`param_read_eq`): at a valuation `σ` placing the openers' leaves (`hσp`) and holding, at every
hole, its member's value, a value of the (closed, graded) former type (`hfT`, `hH`), a pair the
class match passed (`ParamMatch`) has one value where neither value is the point (the
conditional `DefEqClaim`; a syntactically equal pair, everywhere). -/
theorem param_eval_eq (hI : InferClaim env M φ) (hD : DefEqClaim env M φ)
    {pfvs : List Expr}
    (hp : ∀ (i : Nat) (x : Expr), pfvs[i]? = some x → ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty)
    (hpL : ∀ x ∈ pfvs, Expr.LeavesBounded x)
    {names : List Name} {lvls : List Level} {formerTys : List Expr} {σ : Nat → V}
    (hσp : ∀ x ∈ pfvs, FvarsOk M φ σ x)
    (hfT : ∀ t, t < formerTys.length →
      (formerTys.getD t default).hasFvar = false ∧
      (formerTys.getD t default).looseBVarsBounded 0 = true ∧
      σ (pfvs.length + t) ∈ˢ eval M φ σ ρ₀ (formerTys.getD t default) ∧
      WellDenotedTy M φ σ ρ₀ (formerTys.getD t default))
    (hH : ∀ (n : Name) (t : Nat), names.findIdx? (· == n) = some t →
      t < formerTys.length → σ (pfvs.length + t) = M n (lvls.map (Level.eval φ)))
    {a b : Expr}
    (hm : ConLeche.ParamMatch (ConLeche.pureOps .verified) env (pfvs.length + formerTys.length)
      (ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)) pfvs a b) :
    eval M φ σ ρ₀ a ≠ pt → eval M φ σ ρ₀ b ≠ pt → eval M φ σ ρ₀ a = eval M φ σ ρ₀ b := by
  intro hna hnb
  obtain ⟨-, -, haf, hbf, hcase⟩ := hm
  have hp' : ∀ i x, pfvs[i]? = some x → ∃ ty, x = Expr.fvar i ty := fun i x h =>
    let ⟨ty, h1, _⟩ := hp i x h; ⟨ty, h1⟩
  have haB : a.fvarsBelow pfvs.length :=
    ConLeche.Expr.fvarsBelow_iff.mpr (ConLeche.Expr.fvarB_eq a ▸ haf)
  have hbB : b.fvarsBelow pfvs.length :=
    ConLeche.Expr.fvarsBelow_iff.mpr (ConLeche.Expr.fvarB_eq b ▸ hbf)
  -- the values of the two moves
  have hval : ∀ e, e.fvarsBelow pfvs.length →
      eval M φ σ ρ₀ (ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)
        (ConLeche.targetCanonParams pfvs e)) = eval M φ σ ρ₀ e := fun e he => by
    rw [eval_targetAbs hH, eval_canon hp' he]
  rw [← hval a haB] at hna
  rw [← hval b hbB] at hnb
  rw [← hval a haB, ← hval b hbB]
  generalize hA : ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)
    (ConLeche.targetCanonParams pfvs a) = A at *
  generalize hB : ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)
    (ConLeche.targetCanonParams pfvs b) = B at *
  rcases hcase with heq | ⟨⟨ta, hta⟩, ⟨tb, htb⟩, hd⟩
  · rw [heq]
  -- the frames and the placement of the two abstracted sides
  have hpW : ∀ x ∈ pfvs, Expr.WScoped pfvs.length x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨ty, rfl, hty⟩ := hp i x hi
    have hil : i < pfvs.length := (List.getElem?_eq_some_iff.mp hi).1
    unfold Expr.WScoped; exact ⟨hil, hty.1⟩
  have hhW : ∀ h ∈ ConLeche.targetHoles formerTys pfvs.length,
      Expr.WScoped (pfvs.length + formerTys.length) h := by
    intro h hh
    simp only [ConLeche.targetHoles, List.mem_map, List.mem_range] at hh
    obtain ⟨t, ht, rfl⟩ := hh
    unfold Expr.WScoped; exact ⟨by omega, Expr.WScoped.of_not_hasFvar (hfT t ht).1⟩
  have hleaf : ∀ e, e.fvarsBelow pfvs.length → ∀ l ∈ (ConLeche.targetAbs names lvls
      (ConLeche.targetHoles formerTys pfvs.length) (ConLeche.targetCanonParams pfvs e)).fvarLeaves,
      (∃ x ∈ pfvs, l ∈ x.fvarLeaves) ∨
        ∃ t, t < formerTys.length ∧ l = (pfvs.length + t, formerTys.getD t default) := by
    intro e he l hl
    rcases ConLeche.targetAbs_fvarLeaves _ l hl with h1 | ⟨h, hh, h1⟩
    · exact Or.inl (canon_leaves e he l h1)
    · exact Or.inr (targetHoles_leaves (fun t ht => (hfT t ht).1) hh h1)
  have hframe : ∀ e, e.fvarsBelow pfvs.length → ∀ te,
      ConLeche.inferTypeCore .verified false env (pfvs.length + formerTys.length)
        (ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)
          (ConLeche.targetCanonParams pfvs e)) = .ok te →
      Frame (pfvs.length + formerTys.length) (ConLeche.targetAbs names lvls
          (ConLeche.targetHoles formerTys pfvs.length) (ConLeche.targetCanonParams pfvs e)) ∧
        FvarsOk M φ σ (ConLeche.targetAbs names lvls
          (ConLeche.targetHoles formerTys pfvs.length) (ConLeche.targetCanonParams pfvs e)) := by
    intro e he te hte
    refine ⟨⟨ConLeche.targetAbs_WScoped hhW _
        ((ConLeche.targetCanonParams_WScoped hpW e he).mono (Nat.le_add_right _ _)),
      ConLeche.infer_full_bvarClosed (ConLeche.Rules.inferTypeCore_bridge hte),
      fun l hl => ?_⟩, fun l hl => ?_⟩
    · rcases hleaf e he l hl with ⟨x, hx, hlx⟩ | ⟨t, ht, rfl⟩
      · exact hpL x hx l hlx
      · exact (hfT t ht).2.1
    · rcases hleaf e he l hl with ⟨x, hx, hlx⟩ | ⟨t, ht, rfl⟩
      · exact hσp x hx l hlx
      · exact ⟨(hfT t ht).2.2.1, (hfT t ht).2.2.2⟩
  have hta' : ConLeche.inferTypeCore .verified false env (pfvs.length + formerTys.length) A
      = .ok ta := hta
  have htb' : ConLeche.inferTypeCore .verified false env (pfvs.length + formerTys.length) B
      = .ok tb := htb
  rw [← hA] at hta'
  rw [← hB] at htb'
  obtain ⟨hFA, hσA⟩ := hframe a haB ta hta'
  obtain ⟨hFB, hσB⟩ := hframe b hbB tb htb'
  rw [hA] at hFA hσA hta'
  rw [hB] at hFB hσB htb'
  have hgA := (hI hta' hFA σ hσA).1
  have hgB := (hI htb' hFB σ hσB).1
  exact hD hd hFA hFB σ hσA hσB hgA hgB hna hnb

/-- **The class match's parameters have one value, positionwise, off the point.** -/
theorem params_eval_cond (hI : InferClaim env M φ) (hD : DefEqClaim env M φ)
    {pfvs : List Expr}
    (hp : ∀ (i : Nat) (x : Expr), pfvs[i]? = some x → ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty)
    (hpL : ∀ x ∈ pfvs, Expr.LeavesBounded x)
    {names : List Name} {lvls : List Level} {formerTys : List Expr} {σ : Nat → V}
    (hσp : ∀ x ∈ pfvs, FvarsOk M φ σ x)
    (hfT : ∀ t, t < formerTys.length →
      (formerTys.getD t default).hasFvar = false ∧
      (formerTys.getD t default).looseBVarsBounded 0 = true ∧
      σ (pfvs.length + t) ∈ˢ eval M φ σ ρ₀ (formerTys.getD t default) ∧
      WellDenotedTy M φ σ ρ₀ (formerTys.getD t default))
    (hH : ∀ (n : Name) (t : Nat), names.findIdx? (· == n) = some t →
      t < formerTys.length → σ (pfvs.length + t) = M n (lvls.map (Level.eval φ)))
    {as bs : List Expr}
    (hm : ConLeche.targetParamsDefEq (ConLeche.pureOps .verified) env
      (pfvs.length + formerTys.length)
      (ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)) pfvs as bs
        = .ok true) :
    as.length = bs.length ∧ ∀ i, i < as.length →
      (as.map (eval M φ σ ρ₀)).getD i pt ≠ pt → (bs.map (eval M φ σ ρ₀)).getD i pt ≠ pt →
      (as.map (eval M φ σ ρ₀)).getD i pt = (bs.map (eval M φ σ ρ₀)).getD i pt := by
  obtain ⟨hl, hall⟩ := ConLeche.targetParamsDefEq_true hm
  refine ⟨hl, fun i hi ha hb => ?_⟩
  have hib : i < bs.length := hl ▸ hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hib, Option.map_some, Option.getD_some] at ha hb ⊢
  exact param_eval_eq hI hD hp hpL hσp hfT hH
    (hall i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hib)) ha hb

end Pair

/-! ## At the prefix: the holes added on top -/

section Prefix

variable {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}

/-- The prefix valuation `σ` below `D`, the hole values `hv` from `D` on. -/
@[expose] noncomputable def holeVal (σ : Nat → V) (D : Nat) (hv : List V) : Nat → V :=
  fun l => if l < D then σ l else hv.getD (l - D) empty

theorem holeVal_lt {σ : Nat → V} {D : Nat} {hv : List V} {l : Nat} (h : l < D) :
    holeVal σ D hv l = σ l := by simp [holeVal, h]

theorem holeVal_hole {σ : Nat → V} {D : Nat} {hv : List V} (t : Nat) :
    holeVal σ D hv (D + t) = hv.getD t empty := by
  simp [holeVal, show ¬ D + t < D by omega]

/-- A leaf-placement below `D` moves to `holeVal`. -/
theorem fvarsOk_holeVal {σ : Nat → V} {D : Nat} {hv : List V} {x : Expr}
    (hw : Expr.WScoped D x) (h : FvarsOk M φ σ x) : FvarsOk M φ (holeVal σ D hv) x := by
  intro l hl
  have hlt := fvarLeaves_lt_of_fvarsBelow hw.fvarsBelow hw l hl
  obtain ⟨h1, h2, h3⟩ := h l hl
  have hlw : Expr.WScoped l.1 l.2 := (ConLeche.Expr.WScoped_leaves x hw l hl).2
  have hag : ∀ l', l' < l.1 → σ l' = holeVal σ D hv l' := fun l' hl' =>
    (holeVal_lt (by omega)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [holeVal_lt hlt, ← eval_congr_σ hag ρ₀ hlw.fvarsBelow]; exact h1
  · exact (WD_congr_σ hag ρ₀ hlw.fvarsBelow).mp h2
  · rw [← eval_congr_σ hag ρ₀ hlw.fvarsBelow]; exact h3

/-- **The class match's parameters at the prefix** (`params_eval_cond` at the prefix valuation
`σ` extended by the holes' values `hv`): positionwise one value off the point. -/
theorem params_eval_cond_prefix (hI : InferClaim env M φ) (hD : DefEqClaim env M φ)
    {pfvs : List Expr}
    (hp : ∀ (i : Nat) (x : Expr), pfvs[i]? = some x → ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty)
    (hpL : ∀ x ∈ pfvs, Expr.LeavesBounded x)
    {names : List Name} {lvls : List Level} {formerTys : List Expr} {σ : Nat → V}
    (hσp : ∀ x ∈ pfvs, FvarsOk M φ σ x) {hv : List V}
    (hfT : ∀ t, t < formerTys.length →
      (formerTys.getD t default).hasFvar = false ∧
      (formerTys.getD t default).looseBVarsBounded 0 = true ∧
      hv.getD t empty ∈ˢ eval M φ σ ρ₀ (formerTys.getD t default) ∧
      WellDenotedTy M φ σ ρ₀ (formerTys.getD t default))
    (hH : ∀ (n : Name) (t : Nat), names.findIdx? (· == n) = some t →
      t < formerTys.length → hv.getD t empty = M n (lvls.map (Level.eval φ)))
    {as bs : List Expr}
    (hm : ConLeche.targetParamsDefEq (ConLeche.pureOps .verified) env
      (pfvs.length + formerTys.length)
      (ConLeche.targetAbs names lvls (ConLeche.targetHoles formerTys pfvs.length)) pfvs as bs
        = .ok true) :
    as.length = bs.length ∧ ∀ i, i < as.length →
      (as.map (eval M φ σ ρ₀)).getD i pt ≠ pt → (bs.map (eval M φ σ ρ₀)).getD i pt ≠ pt →
      (as.map (eval M φ σ ρ₀)).getD i pt = (bs.map (eval M φ σ ρ₀)).getD i pt := by
  have hpW : ∀ x ∈ pfvs, Expr.WScoped pfvs.length x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨ty, rfl, hty⟩ := hp i x hi
    have hil : i < pfvs.length := (List.getElem?_eq_some_iff.mp hi).1
    unfold Expr.WScoped; exact ⟨hil, hty.1⟩
  obtain ⟨hl, hall⟩ := params_eval_cond (σ := holeVal σ pfvs.length hv) hI hD hp hpL
    (fun x hx => fvarsOk_holeVal (hpW x hx) (hσp x hx))
    (fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hfT t ht
      refine ⟨h1, h2, ?_, (WD_fvar_irrel h1 _ _ ρ₀).mp h4.1, ?_⟩
      · rw [holeVal_hole, eval_fvar_irrel h1 _ σ]; exact h3
      · rw [eval_fvar_irrel h1 _ σ]; exact h4.2)
    (fun n t hn ht => by rw [holeVal_hole]; exact hH n t hn ht) hm
  obtain ⟨-, hpairs⟩ := ConLeche.targetParamsDefEq_true hm
  -- every parameter lies below the openers, so it reads alike at `σ`
  have hbelow : ∀ (cs : List Expr), (∀ (i : Nat) (e : Expr), cs[i]? = some e → ConLeche.Expr.fvarB e ≤ pfvs.length) →
      cs.map (eval M φ (holeVal σ pfvs.length hv) ρ₀) = cs.map (eval M φ σ ρ₀) := by
    intro cs hcs
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.getElem_map]
    have hcl : i < cs.length := by simpa using h1
    have hf := hcs i _ (List.getElem?_eq_getElem hcl)
    exact eval_congr_σ (fun l hl => holeVal_lt hl) ρ₀
      (ConLeche.Expr.fvarsBelow_iff.mpr (ConLeche.Expr.fvarB_eq _ ▸ hf))
  have hA := hbelow as fun i e h => by
    have hib : i < bs.length := hl ▸ (List.getElem?_eq_some_iff.mp h).1
    exact (hpairs i e _ h (List.getElem?_eq_getElem hib)).2.2.1
  have hB := hbelow bs fun i e h => by
    have hia : i < as.length := hl.symm ▸ (List.getElem?_eq_some_iff.mp h).1
    exact (hpairs i _ e (List.getElem?_eq_getElem hia) h).2.2.2.1
  rw [hA, hB] at hall
  exact ⟨hl, hall⟩

end Prefix

/-! ## The frame tie at a node list -/

section Tie

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {p : BlockShape}
  {formerTys : List Expr} {C : TgtClsS V} {Mj : Nat → TargetMajor} {ns : List PosTree}
  {ψ : Name → Nat} {xs : List V} {K : Nat}

/-- **`NodeFrameTieS` from the claims and the frames' premises** (the old `genNodeFrameTie`):
at a live class matching a listed node, the class match's parameter pairs have one value at the
prefix off the point (`params_eval_cond_prefix`, the holes at the members' values), and both
parameter spines fit one telescope of types, so they are equal (`FitsS.eq_of_cond_getD`).
Premises, per live related pair: the class's openers canonical and placed at the prefix
(`hpre`), the holes' values (`hholes`: the members' values, in the closed graded former types),
and the shared telescope (`hfit`: the class's parameters fit it at a live class, the node's true
frame — the read-back key — at a live node). -/
theorem nodeFrameTieS_of (hI : InferClaim envC mC.M ψ) (hD : DefEqClaim envC mC.M ψ)
    (hpre : ∀ c, c < K → C.Live xs c →
      (∀ (i : Nat) (x : Expr), (Mj c).pfvs[i]? = some x →
        ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty) ∧
      (∀ x ∈ (Mj c).pfvs, Expr.LeavesBounded x) ∧
      ∀ x ∈ (Mj c).pfvs, FvarsOk mC.M ψ (prefixVal xs) x)
    (hholes : ∃ hv : List V,
      (∀ t, t < formerTys.length →
        (formerTys.getD t default).hasFvar = false ∧
        (formerTys.getD t default).looseBVarsBounded 0 = true ∧
        hv.getD t empty ∈ˢ eval mC.M ψ σ₀ ρ₀ (formerTys.getD t default) ∧
        WellDenotedTy mC.M ψ σ₀ ρ₀ (formerTys.getD t default)) ∧
      ∀ (n : Name) (t : Nat), p.memberNames.findIdx? (· == n) = some t →
        t < formerTys.length → hv.getD t empty = mC.M n ((p.lps.map Level.param).map (Level.eval ψ)))
    (hfit : ∀ c, c < K → ∀ t ∈ ns, NodeMajor envC p formerTys ctx (Mj c) t → C.Live xs c →
      ∃ (n : Nat) (T : ConLeche.SetTheory.Tower.TeleS V n), TeleTy T ∧
        FitsS T ((Mj c).ds.map (eval mC.M ψ (prefixVal xs) ρ₀)) ∧
        FitsS T ((t.key.ds.map (nodeRb ctx t.occ)).map (eval mC.M ψ (prefixVal xs) ρ₀))) :
    NodeFrameTieS envC mC ctx p formerTys C Mj ns ψ xs K := by
  intro c hc t ht hNM hl
  obtain ⟨n, T, hT, hfa, hfb⟩ := hfit c hc t ht hNM hl
  obtain ⟨-, -, hmatch⟩ := hNM
  obtain ⟨-, hdefeq⟩ := ConLeche.targetClassMatch_true hmatch
  obtain ⟨hp, hpL, hσp⟩ := hpre c hc hl
  obtain ⟨hv, hfT, hH⟩ := hholes
  obtain ⟨-, hcond⟩ := params_eval_cond_prefix (σ := prefixVal xs) hI hD hp hpL hσp
    (fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hfT t ht
      refine ⟨h1, h2, ?_, (WD_fvar_irrel h1 _ _ ρ₀).mp h4.1, ?_⟩
      · rw [eval_fvar_irrel h1 _ σ₀]; exact h3
      · rw [eval_fvar_irrel h1 _ σ₀]; exact h4.2)
    hH hdefeq
  refine FitsS.eq_of_cond_getD hT hfa hfb fun i hi ha hb => ?_
  have hla := hfa.length_eq
  simp only [List.length_map] at hla
  exact hcond i (by omega) ha hb

end Tie

end ConLeche.Model
