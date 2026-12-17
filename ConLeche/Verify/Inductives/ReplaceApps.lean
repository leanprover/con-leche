module

public import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Verify.Shift
public import ConLeche.Verify.Subst
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLemmas

public section

/-!
# The whole-application replacement, syntactically

`Expr.replaceApps f b n` (`Kernel/Inductives/Positivity.lean`) replaces
every subterm that is a constant applied to exactly the placeholder
variables `fvar b, …, fvar (b + n - 1)` — a WHOLE application `c.{us} q⃗`
that `f` maps — by its image, pre-order.  Everything it leaves is the
input's structure, so every structural fact about the input and the
images is a fact about the result: scoping (`WScoped.replaceApps`,
`looseBVarsBounded_replaceApps`), leaves (`fvarLeaves_replaceApps`),
closedness (`hasFvar_replaceApps`).
-/

namespace ConLeche.Expr

/-! ## The hits -/

theorem appHole?_some {f : Name → List Level → Option Expr} {b n : Nat} {e h : Expr}
    (hh : e.appHole? f b n = some h) : ∃ c us, f c us = some h := by
  unfold appHole? at hh
  cases hp : e.phApp? b n with
  | none => rw [hp] at hh; exact nomatch hh
  | some p => rw [hp] at hh; exact ⟨p.1, p.2, hh⟩

/-- The one-node unfolding at an application. -/
theorem replaceApps_app (f : Name → List Level → Option Expr) (b n : Nat) (a x : Expr) :
    (Expr.app a x).replaceApps f b n =
      match (Expr.app a x).appHole? f b n with
      | some h => h
      | none => .app (a.replaceApps f b n) (x.replaceApps f b n) := by
  rw [replaceApps]
  cases (Expr.app a x).appHole? f b n <;> rfl

theorem replaceApps_const (f : Name → List Level → Option Expr) (b n : Nat) (c : Name)
    (us : List Level) :
    (Expr.const c us).replaceApps f b n =
      match (Expr.const c us).appHole? f b n with
      | some h => h
      | none => .const c us := by
  rw [replaceApps]
  cases (Expr.const c us).appHole? f b n <;> rfl

/-! ## Structural facts -/

/-- The loose-bvar bound survives when the images are closed. -/
theorem looseBVarsBounded_replaceApps {f : Name → List Level → Option Expr} {b n : Nat}
    (hf : ∀ c us h, f c us = some h → h.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.looseBVarsBounded k = true →
      (e.replaceApps f b n).looseBVarsBounded k = true := by
  intro e
  induction e with
  | const c us =>
    intro k _
    rw [replaceApps_const]
    split
    · rename_i h hh
      obtain ⟨c', us', hc⟩ := appHole?_some hh
      exact looseBVarsBounded_mono (Nat.zero_le k) (hf _ _ _ hc)
    · rfl
  | app a x iha ihx =>
    intro k h
    rw [replaceApps_app]
    split
    · rename_i h' hh
      obtain ⟨c', us', hc⟩ := appHole?_some hh
      exact looseBVarsBounded_mono (Nat.zero_le k) (hf _ _ _ hc)
    · simp only [looseBVarsBounded, Bool.and_eq_true] at h ⊢
      exact ⟨iha k h.1, ihx k h.2⟩
  | _ =>
    intro k h
    simp only [replaceApps, looseBVarsBounded, Bool.and_eq_true] at h ⊢ <;> grind

/-- The leaves of the result are the input's or an image's. -/
theorem fvarLeaves_replaceApps {f : Name → List Level → Option Expr} {b n : Nat} :
    ∀ (e : Expr), ∀ l ∈ (e.replaceApps f b n).fvarLeaves,
      l ∈ e.fvarLeaves ∨ ∃ c us h, f c us = some h ∧ l ∈ h.fvarLeaves := by
  intro e
  induction e with
  | const c us =>
    intro l hl
    rw [replaceApps_const] at hl
    split at hl
    · rename_i h hh
      obtain ⟨c', us', hc⟩ := appHole?_some hh
      exact .inr ⟨_, _, _, hc, hl⟩
    · exact .inl hl
  | app a x iha ihx =>
    intro l hl
    rw [replaceApps_app] at hl
    split at hl
    · rename_i h hh
      obtain ⟨c', us', hc⟩ := appHole?_some hh
      exact .inr ⟨_, _, _, hc, hl⟩
    · simp only [fvarLeaves, List.mem_append] at hl ⊢
      rcases hl with hl | hl
      · exact (iha l hl).imp_left .inl
      · exact (ihx l hl).imp_left .inr
  | _ =>
    intro l hl
    simp only [replaceApps, fvarLeaves, List.mem_append] at hl ⊢ <;> grind

/-! ## Spines -/

/-- A placeholder spine has exactly its placeholders as arguments. -/
theorem phApp?_argsLen {b : Nat} :
    ∀ (n : Nat) {e : Expr} {p : Name × List Level}, e.phApp? b n = some p →
      e.getAppArgs.length = n
  | 0, e, p, h => by
    obtain ⟨c, v⟩ := p
    cases e <;> simp_all [phApp?, getAppArgs]
  | n + 1, e, p, h => by
    match e, h with
    | .app f (.fvar j ty), h =>
      simp only [phApp?] at h
      split at h
      · simp only [getAppArgs, List.length_append, List.length_singleton]
        rw [phApp?_argsLen n h]
      · exact nomatch h

/-- **A whole application, over-applied, is replaced at its head**: the
member applied to exactly the placeholders and then to `rest` becomes
its hole applied to `rest` replaced. -/
theorem replaceApps_mkAppN_hit {f : Name → List Level → Option Expr} {b n : Nat} {c : Name}
    {v : List Level} {h : Expr} {phs : List Expr} (hf : f c v = some h)
    (hph : (Expr.mkAppN (.const c v) phs).phApp? b n = some (c, v)) :
    ∀ rest : List Expr, (Expr.mkAppN (.const c v) (phs ++ rest)).replaceApps f b n
      = Expr.mkAppN h (rest.map (·.replaceApps f b n)) := by
  have hlen := phApp?_argsLen n hph
  rw [getAppArgs_mkAppN] at hlen
  simp only [getAppArgs, List.nil_append] at hlen
  intro rest
  induction hk : rest.length generalizing rest with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hk
    rw [List.append_nil, List.map_nil]
    show _ = h
    rcases List.eq_nil_or_concat phs with rfl | ⟨xs, y, rfl⟩
    · rw [show Expr.mkAppN (.const c v) [] = .const c v from rfl, replaceApps_const]
      simp only [show Expr.mkAppN (.const c v) [] = .const c v from rfl] at hph
      simp [appHole?, hph, hf]
    · rw [List.concat_eq_append] at hph ⊢
      rw [mkAppN_append_one] at hph ⊢
      rw [replaceApps_app]
      simp [appHole?, hph, hf]
  | succ m ih =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨pre, x, rfl⟩
    · simp at hk
    · rw [List.concat_eq_append] at hk ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hk
      rw [← List.append_assoc, mkAppN_append_one, replaceApps_app, List.map_append,
        List.map_singleton, mkAppN_append_one, ← ih pre hk]
      have hnone : (Expr.app (Expr.mkAppN (.const c v) (phs ++ pre)) x).appHole? f b n = none := by
        unfold appHole?
        cases hp : (Expr.app (Expr.mkAppN (.const c v) (phs ++ pre)) x).phApp? b n with
        | none => rfl
        | some q =>
          have := phApp?_argsLen n hp
          rw [← mkAppN_append_one, getAppArgs_mkAppN] at this
          simp [getAppArgs] at this
          omega
      rw [hnone]

/-! ## Leaves and scoping -/

/-- The leaves of a variable replacement: a kept variable's (it and its
annotation's), or a replacement's. -/
theorem fvarLeaves_replaceFVars {g : Nat → Option Expr} :
    ∀ (e : Expr), ∀ l ∈ (e.replaceFVars g).fvarLeaves,
      (∃ i ty, (i, ty) ∈ e.fvarLeaves ∧ g i = none ∧ l ∈ (Expr.fvar i ty).fvarLeaves ∧
        (i, ty) ∈ (e.replaceFVars g).fvarLeaves) ∨
        ∃ i a, g i = some a ∧ l ∈ a.fvarLeaves := by
  intro e
  induction e with
  | fvar i ty _ =>
    intro l hl
    simp only [replaceFVars] at hl
    cases hg : g i with
    | none =>
      rw [hg, Option.getD_none] at hl
      exact .inl ⟨i, ty, by simp [fvarLeaves], hg, hl, by
        simp only [replaceFVars]; rw [hg, Option.getD_none]; simp [fvarLeaves]⟩
    | some a =>
      rw [hg, Option.getD_some] at hl
      exact .inr ⟨i, a, hg, hl⟩
  | _ =>
    intro l hl
    simp only [replaceFVars, fvarLeaves, List.mem_append, List.not_mem_nil] at * <;> grind

/-- A constant applied to the parameter placeholders is a placeholder application
(`phApp?`). -/
theorem phApp?_nestPhs (c : Name) (us : List Level) (n : Nat) :
    (mkAppN (.const c us) (nestPhs n)).phApp? 0 n = some (c, us) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nestPhs, List.range_succ, List.map_append, List.map_singleton, mkAppN_append_one]
    change (Expr.app (mkAppN (.const c us) (nestPhs n)) (.fvar n (.sort .zero))).phApp? _ _ = _
    rw [phApp?, ite_eq_left (Nat.zero_add _).symm]
    exact ih

end ConLeche.Expr

namespace ConLeche

open Expr

/-- The leaves of a Π-telescope instantiated at arguments come from the
telescope or the arguments. -/
theorem fvarLeaves_instPisWith :
    ∀ {as : List Expr} {e r : Expr}, instPisWith as e = some r →
      ∀ l ∈ r.fvarLeaves, l ∈ e.fvarLeaves ∨ ∃ a ∈ as, l ∈ a.fvarLeaves
  | [], e, r, h, l, hl => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h; exact Or.inl hl
  | a :: as, e, r, h, l, hl => by
    match e, h with
    | .forallE t b, h =>
      have h' : instPisWith as (b.instantiate1 a) = some r := h
      rcases fvarLeaves_instPisWith h' l hl with hl' | ⟨x, hx, hl'⟩
      · rcases fvarLeaves_instantiate1 b 0 hl' with hb | ha
        · left; simp only [fvarLeaves, List.mem_append]; exact Or.inr hb
        · exact Or.inr ⟨a, List.mem_cons_self, ha⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hl'⟩

/-- Instantiating a telescope at well-scoped arguments keeps a term well
scoped. -/
theorem wscoped_instPisWith {d : Nat} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, WScoped d a) → WScoped d e →
      ConLeche.instPisWith as e = some r → WScoped d r
  | [], e, r, _, he, h => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h; exact he
  | a :: as, e, r, ha, he, h => by
    match e, he, h with
    | .forallE t b, he, h =>
      have h' : ConLeche.instPisWith as (b.instantiate1 a) = some r := h
      simp only [WScoped] at he
      exact wscoped_instPisWith (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (WScoped.instantiate1_gen (ha a List.mem_cons_self) 0 he.2) h'

/-- The canonical parameter variables' leaves: themselves, annotated `Sort 0`. -/
theorem fvarLeaves_nestPhs {n : Nat} :
    ∀ x ∈ nestPhs n, ∀ l ∈ x.fvarLeaves, ∃ i, i < n ∧ l = (i, .sort .zero) := by
  intro x hx l hl
  simp only [nestPhs, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  exact ⟨i, hi, hl⟩

/-- The canonical substitution's images are the canonical holes. -/
theorem nestCanonSub_some {names : List Name} {us : List Level} {n : Nat} {c : Name}
    {v : List Level} {h : Expr} (hs : nestCanonSub names us n c v = some h) :
    ∃ m, m < names.length ∧ names[m]? = some c ∧ v = us ∧ h = .fvar (n + m) (.sort .zero) := by
  unfold nestCanonSub at hs
  split at hs
  · rename_i hv
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hm
    exact ⟨m, hlt, by simpa [List.getElem?_eq_getElem hlt] using hget, by simpa using hv, rfl⟩
  · exact nomatch hs

/-- **The leaves of a canonical crest** of a closed constructor type: the
canonical parameter variables and holes, annotated `Sort 0`. -/
theorem fvarLeaves_nestCanonCrest {names : List Name} {us : List Level} {n : Nat}
    {cty A : Expr} (hcl : cty.hasFvar = false) (h : nestCanonCrest names us n cty = some A) :
    ∀ l ∈ A.fvarLeaves, ∃ i, i < n + names.length ∧ l = (i, .sort .zero) := by
  unfold nestCanonCrest at h
  obtain ⟨e0, he, rfl⟩ := Option.map_eq_some_iff.mp h
  intro l hl
  rcases fvarLeaves_replaceApps e0 l hl with h1 | ⟨c, us', h', hc, h2⟩
  · rcases fvarLeaves_instPisWith he l h1 with hl | ⟨x, hx, hl⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar hcl] at hl; exact nomatch hl
    · obtain ⟨i, hi, rfl⟩ := fvarLeaves_nestPhs x hx l hl
      exact ⟨i, by omega, rfl⟩
  · obtain ⟨m, hm, -, -, rfl⟩ := nestCanonSub_some hc
    simp only [fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at h2
    exact ⟨n + m, by omega, h2⟩

/-- **The leaves of a crest at a key** (`nestCrest`) of a closed
constructor type: a parameter's or a hole's (every canonical variable is
replaced, at one hole per member). -/
theorem fvarLeaves_nestCrest {names : List Name} {us : List Level} {ds holes : List Expr}
    {cty crest : Expr} (hcl : cty.hasFvar = false) (hlen : names.length ≤ holes.length)
    (h : nestCrest names us ds holes cty = some crest) :
    ∀ l ∈ crest.fvarLeaves, ∃ a ∈ ds ++ holes, l ∈ a.fvarLeaves := by
  unfold nestCrest at h
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  intro l hl
  rcases fvarLeaves_replaceFVars _ l hl with ⟨i, ty, hi, hg, -, -⟩ | ⟨i, a, hg, hl'⟩
  · obtain ⟨j, hj, hij⟩ := fvarLeaves_nestCanonCrest hcl hA _ hi
    simp only [Prod.mk.injEq] at hij
    obtain ⟨rfl, rfl⟩ := hij
    unfold nestKeyMap at hg
    split at hg
    · rename_i hlt; simp [List.getElem?_eq_getElem hlt] at hg
    · simp at hg; omega
  · unfold nestKeyMap at hg
    split at hg
    · exact ⟨a, List.mem_append_left _ (List.mem_of_getElem? hg), hl'⟩
    · exact ⟨a, List.mem_append_right _ (List.mem_of_getElem? hg), hl'⟩

/-- **A crest is scoped** where the parameters and the holes are. -/
theorem WScoped_nestCrest {names : List Name} {us : List Level} {ds holes : List Expr} {d : Nat}
    {cty crest : Expr} (hcl : cty.hasFvar = false) (hlen : names.length ≤ holes.length)
    (hds : ∀ x ∈ ds ++ holes, WScoped d x)
    (h : nestCrest names us ds holes cty = some crest) : WScoped d crest := by
  refine WScoped_of_leaves _ fun l hl => ?_
  obtain ⟨a, ha, hl'⟩ := fvarLeaves_nestCrest hcl hlen h l hl
  exact WScoped_leaves a (hds a ha) l hl'

end ConLeche
