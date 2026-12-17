module

public import ConLeche.Kernel.Inductives.RecCheck
public import ConLeche.Verify.Shift
public import ConLeche.Rules.Rel

public section

/-!
# The target check's terms are scoped by the rule's frame

The residue's context (`walkCtx_targetEntry`) takes, at every `ih`
variable, the SCOPING of its type `∀ a⃗ : A⃗, c x⃗ e⃗ (f a⃗)` and of the
call's λ: every free-variable leaf is an entry of the rule's frame (the
prefix and the fields), and neither has a loose bound variable.  The
parts are the frame's own variables, the call's index arguments (sub-
terms of the opened rule body, `targetAbstract`), the recursor's closed
stored type, and the field's telescope — the member-abstracted field
type read through whnf (`targetWhnfPis`), whose holes the check excluded
(`targetHoleFree`).  This file proves the leaf and bound facts of each
part; `targetIh_scope` assembles them.
-/

namespace ConLeche

open Expr

variable {mode : CheckMode}

/-! ## A recorded instantiation moved to a class's openers -/

/-- **Moving the parameters to scoped openers scopes the term**: every
free variable of `e` lies below `|pfvs|` and is replaced by its opener. -/
theorem targetCanonParams_WScoped {pfvs : List Expr} {D : Nat} (hp : ∀ x ∈ pfvs, WScoped D x) :
    ∀ (e : Expr), e.fvarsBelow pfvs.length → WScoped D (targetCanonParams pfvs e) := by
  intro e
  induction e with
  | fvar i ty _ =>
    intro h
    simp only [Expr.fvarsBelow] at h
    simp only [targetCanonParams, Expr.replaceFVars, List.getElem?_eq_getElem h, Option.getD_some]
    exact hp _ (List.getElem_mem h)
  | _ => simp only [targetCanonParams, Expr.replaceFVars, WScoped, Expr.fvarsBelow] at * <;> grind

/-- **Moving the parameters to their openers keeps the leaves inside the openers**: every
free-variable leaf of the result is a leaf of one of `pfvs`. -/
theorem targetCanonParams_fvarLeaves {pfvs : List Expr} {e : Expr} (ws : e.fvarsBelow pfvs.length) :
    ∀ l ∈ (targetCanonParams pfvs e).fvarLeaves, ∃ x ∈ pfvs, l ∈ x.fvarLeaves := by
  unfold targetCanonParams
  induction e with
  | fvar i ty =>
    have hi : i < pfvs.length := ws
    rw [Expr.replaceFVars, List.getElem?_eq_getElem hi, Option.getD_some]
    exact fun _ h => ⟨_, List.getElem_mem hi, h⟩
  | _ =>
    simp only [Expr.replaceFVars, Expr.fvarLeaves, List.mem_append, Expr.fvarsBelow] at *
    grind

/-! ## The parts, one by one -/

/-- The member abstraction adds only the holes' leaves. -/
theorem targetAbs_fvarLeaves {names : List Name} {lvls : List Level} {holes : List Expr} :
    ∀ (e : Expr) (l : Nat × Expr), l ∈ (targetAbs names lvls holes e).fvarLeaves →
      l ∈ e.fvarLeaves ∨ ∃ h ∈ holes, l ∈ h.fvarLeaves := by
  intro e
  induction e with
  | const n us =>
    intro l hl
    simp only [targetAbs] at hl
    split at hl
    · split at hl
      · rename_i t _
        rcases Nat.lt_or_ge t holes.length with ht | ht
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at hl
          exact Or.inr ⟨_, List.getElem_mem ht, hl⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht, Option.getD_none] at hl
          simp [fvarLeaves] at hl
      · simp [fvarLeaves] at hl
    · simp [fvarLeaves] at hl
  | _ =>
    intro l hl
    simp only [targetAbs, fvarLeaves, List.mem_append, List.not_mem_nil] at hl ⊢ <;> grind

/-- The member abstraction keeps the scope, holes included. -/
theorem targetAbs_WScoped {names : List Name} {lvls : List Level} {holes : List Expr} {D : Nat}
    (hh : ∀ h ∈ holes, WScoped D h) :
    ∀ (e : Expr), WScoped D e → WScoped D (targetAbs names lvls holes e) := by
  intro e hw
  refine WScoped_of_leaves _ fun l hl => ?_
  rcases targetAbs_fvarLeaves e l hl with he | ⟨h, hm, hh'⟩
  · exact WScoped_leaves e hw l he
  · exact WScoped_leaves h (hh h hm) l hh'

/-! ## The abstract frame (`targetMoveF`, `targetAbsFields`) -/

/-- **Replacing every free variable below `d` by a term scoped at `d`**
scopes the result at `d` whenever its free variables are below `d`
(no well-scopedness of the input is needed: every free variable the
result keeps is below `d`, hence replaced). -/
theorem replaceFVars_WScoped_of_below {g : Nat → Option Expr} {d : Nat}
    (hg : ∀ i r, g i = some r → WScoped d r) (hall : ∀ i, i < d → (g i).isSome = true) :
    ∀ (e : Expr), Expr.fvarsBelow d (e.replaceFVars g) → WScoped d (e.replaceFVars g) := by
  intro e
  induction e with
  | fvar i ty _ =>
    intro hb
    simp only [Expr.replaceFVars] at hb ⊢
    cases hgi : g i with
    | none =>
      rw [hgi] at hb
      simp only [Option.getD_none, Expr.fvarsBelow] at hb
      have := hall i hb
      rw [hgi] at this
      exact nomatch this
    | some r => exact hg i r hgi
  | _ => simp only [Expr.replaceFVars, Expr.fvarsBelow, WScoped] at * <;> grind

/-- Closing a binder body back: an opened body without loose bound
variables past `k` had none past `k + 1`. -/
theorem looseBVarsBounded_of_instantiate1_fvar {d : Nat} {ty : Expr} :
    ∀ (e : Expr) (k : Nat), (e.instantiate1 (.fvar d ty) k).looseBVarsBounded k = true →
      e.looseBVarsBounded (k + 1) = true := by
  intro e
  induction e <;> intro k hb <;>
    simp_all [Expr.instantiate1, Expr.looseBVarsBounded]
  case bvar i =>
    by_cases h1 : i = k
    · omega
    · by_cases h2 : i > k
      · simp [h1, h2, Expr.looseBVarsBounded] at hb; omega
      · omega

/-- Closing back a body instantiated at any value (a `let`'s, typed at
its value): no loose bound variable past `k` after it, none past
`k + 1` before. -/
theorem looseBVarsBounded_of_instantiate1 {v : Expr} :
    ∀ (e : Expr) (k : Nat), (e.instantiate1 v k).looseBVarsBounded k = true →
      e.looseBVarsBounded (k + 1) = true := by
  intro e
  induction e <;> intro k hb <;>
    simp_all [Expr.instantiate1, Expr.looseBVarsBounded]
  case bvar i =>
    by_cases h1 : i = k
    · omega
    · by_cases h2 : i > k
      · simp [h1, h2, Expr.looseBVarsBounded] at hb; omega
      · omega

/-- `infer_full_bvarClosed` at any grade that is the certified one. -/
theorem infer_bvarClosed_of_full {env : Env} :
    ∀ {g : Rules.Grade} {d : Nat} {e t : Expr}, Rules.Infer env g d e t → g = .full →
      e.looseBVarsBounded 0 = true
  | _, _, _, _, .sort, _ => rfl
  | _, _, _, _, .fvar _, _ => rfl
  | _, _, _, _, .const .., _ => rfl
  | _, _, _, _, .natLit _, _ => rfl
  | _, _, _, _, .strLit _ _, _ => rfl
  | _, _, _, _, .byteLit _ _, _ => rfl
  | _, _, _, _, .forallE hs _ hbs _, hg => by
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨infer_bvarClosed_of_full hs hg,
      looseBVarsBounded_of_instantiate1_fvar _ 0 (infer_bvarClosed_of_full hbs hg)⟩
  | _, _, _, _, .lam hs _ hbt, hg => by
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨infer_bvarClosed_of_full (hs hg) rfl,
      looseBVarsBounded_of_instantiate1_fvar _ 0 (infer_bvarClosed_of_full hbt hg)⟩
  | _, _, _, _, .letE hs _ hv _ hb, hg => by
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨infer_bvarClosed_of_full (hs hg) rfl, infer_bvarClosed_of_full (hv hg) rfl⟩,
      looseBVarsBounded_of_instantiate1 _ 0 (infer_bvarClosed_of_full hb hg)⟩
  | _, _, _, _, .app hf _ ha _, hg => by
    simp only [looseBVarsBounded, Bool.and_eq_true]
    exact ⟨infer_bvarClosed_of_full hf hg, infer_bvarClosed_of_full (ha hg) rfl⟩
  | _, _, _, _, .proj hp .., hg => by
    simp only [looseBVarsBounded]
    exact infer_bvarClosed_of_full hp hg

/-- **A term the checker infers at the certified grade has no loose
bound variable**: inference opens every binder it passes and throws at a
loose one (`Infer`'s `.full` rules visit every sub-term). -/
theorem infer_full_bvarClosed {env : Env} {d : Nat} {e t : Expr}
    (h : Rules.Infer env .full d e t) : e.looseBVarsBounded 0 = true :=
  infer_bvarClosed_of_full h rfl

end ConLeche
