module

public import ConLeche.Kernel.Inductives.Positivity
public import ConLeche.Verify.Shift
import ConLeche.Verify.Leaves
public import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.InstLevels

public section

/-!
# The positivity walk's scoping

What both the cached simulation (`Verify/Cached/NestPosC.lean`) and the
model's consumer (`Model/Inductives/BlockPosRun.lean`) need of the terms
the walk reads: the member holes are variables above the parameters,
and a member constructor's abstracted type, instantiated at the
canonical parameters, is well scoped at the walk's depth.
-/

namespace ConLeche

open Expr

/-! ## Scoping -/

/-- A well-scoped term whose variables lie below `d'` is well scoped
there. -/
theorem WScoped.of_fvarsBelow : ∀ {e : Expr} {d d' : Nat}, WScoped d e →
    Expr.fvarsBelow d' e → WScoped d' e := by
  intro e
  induction e with
  | fvar idx ty _ =>
    intro d d' hw hb
    simp only [WScoped] at hw ⊢
    exact ⟨hb, hw.2⟩
  | _ => simp only [WScoped, Expr.fvarsBelow] at * <;> grind

/-- A context whose stored constants are closed. -/
@[expose] def NestCtxOk (ctx : NestCtx) : Prop :=
  (∀ n ci, ctx.find? n = some ci → ci.toConstantVal.type.hasFvar = false) ∧
    ∀ cv ∈ ctx.formers, cv.type.hasFvar = false

/-- A constructor entry is its constructor record. -/
theorem nestCtorEntry_some {C : Name} {ci : ConstantInfo} {y : ConstantVal × Nat × Nat}
    (h : nestCtorEntry C ci = some y) : ∃ T, ci = .ctorInfo y.1 y.2.1 y.2.2 T := by
  unfold nestCtorEntry at h
  repeat' split at h <;> try contradiction
  cases h
  exact ⟨_, rfl⟩

/-- **A container's constructors are stored constructors** (looked up by
the recorded names). -/
theorem nestContainer_mem {ctx : NestCtx} {C : Name} {nP : Nat} {L : List (ConstantVal × Nat)}
    (h : nestContainer ctx C = some (nP, L)) :
    ∀ x ∈ L, ∃ n nPc T, ctx.find? n = some (.ctorInfo x.1 nPc x.2 T) := by
  unfold nestContainer at h
  split at h <;> try contradiction
  rename_i caps _
  dsimp only at h
  generalize hcs : List.filterMap _ caps.ctors = cs at h
  cases cs with
  | nil =>
    cases h
    exact fun _ hx => nomatch hx
  | cons y₀ rest =>
    cases h
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [← hcs] at hy
    have ⟨n, _, hn⟩ := List.mem_filterMap.mp hy
    have ⟨ci, hf, he⟩ := Option.bind_eq_some_iff.mp hn
    have ⟨T, hT⟩ := nestCtorEntry_some he
    exact ⟨n, y.2.1, T, hT ▸ hf⟩

private theorem option_mapM_aligned {α β : Type} {f : α → Option β} {l : List α} {l' : List β}
    (h : l.mapM f = some l') : l'.length = l.length ∧
      ∀ (i : Nat) (x : α), l[i]? = some x → ∃ y, f x = some y ∧ l'[i]? = some y := by
  induction l generalizing l' with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ hx => nomatch hx⟩
  | cons a l ih =>
    rw [List.mapM_cons] at h
    have ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ⟨len, atI⟩ := ih hbs
    refine ⟨congrArg Nat.succ len, fun i x hx => ?_⟩
    cases i with
    | zero => cases hx; exact ⟨b, hb, rfl⟩
    | succ i => exact atI i x hx

/-- An `Option` `mapM`'s outputs come from its inputs. -/
theorem option_mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y := by
  intro l l' h y hy
  have ⟨len, atI⟩ := option_mapM_aligned h
  have ⟨i, hi, eq⟩ := List.getElem_of_mem hy
  have hi' : i < l.length := len ▸ hi
  have ⟨b, hb, eb⟩ := atI i l[i] (List.getElem?_eq_getElem hi')
  rw [List.getElem?_eq_getElem hi, eq] at eb
  exact ⟨l[i], List.getElem_mem hi', (Option.some.inj eb).symm ▸ hb⟩

/-! ## The abstracted, instantiated constructor type: leaves and bounds -/

/-- A Π-telescope instantiated at bvar-closed arguments stays bvar-closed. -/
theorem looseBVarsBounded_instPisWith :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, a.looseBVarsBounded 0 = true) →
      e.looseBVarsBounded 0 = true → instPisWith as e = some r →
      r.looseBVarsBounded 0 = true
  | [], e, r, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h; exact he
  | a :: as, e, r, ha, he, h => by
    match e, he, h with
    | .forallE t b, he, h =>
      have h' : instPisWith as (b.instantiate1 a) = some r := h
      simp only [looseBVarsBounded, Bool.and_eq_true] at he
      exact looseBVarsBounded_instPisWith (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (looseBVarsBounded_instantiate1_gen (ha a List.mem_cons_self) he.2) h'

/-- An `Option` `mapM`'s output, positionally. -/
theorem option_mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
      ∀ (i : Nat) (x : α), l[i]? = some x → ∃ y, f x = some y ∧ l'[i]? = some y :=
  fun h => (option_mapM_aligned h).2

/-- **Member `t`'s hole** is the variable `nP + t` carrying the member's
stored type at the canonical parameters. -/
theorem nestHoles_getElem? {ctx : NestCtx} {holes : List Expr} (h : nestHoles ctx = some holes)
    {t : Nat} (ht : t < ctx.names.length) :
    ∃ cv ty, ctx.formers[t]? = some cv ∧
      instPisWith ctx.params cv.type = some ty ∧ holes[t]? = some (.fvar (ctx.nP + t) ty) := by
  obtain ⟨y, hy, hget⟩ := option_mapM_getElem? h t t (List.getElem?_range ht)
  split at hy
  · next cv hfind =>
    obtain ⟨ty, hty, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨cv, ty, hfind, hty, hget⟩
  · exact nomatch hy

/-- An `Option` `mapM` keeps the length. -/
theorem option_mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length :=
  fun h => (option_mapM_aligned h).1

/-- One hole per member. -/
theorem nestHoles_length {ctx : NestCtx} {holes : List Expr} (h : nestHoles ctx = some holes) :
    holes.length = ctx.names.length := by
  rw [option_mapM_length h, List.length_range]

/-- Every hole is a member's variable, carrying the member's stored type
at the canonical parameters. -/
theorem nestHoles_mem {ctx : NestCtx} {holes : List Expr} (h : nestHoles ctx = some holes) :
    ∀ x ∈ holes, ∃ i cv ty, ctx.formers[i]? = some cv ∧
      instPisWith ctx.params cv.type = some ty ∧ x = .fvar (ctx.nP + i) ty := by
  intro x hx
  have ⟨i, hi, eq⟩ := List.getElem_of_mem hx
  have ⟨cv, ty, hf, ht, he⟩ := nestHoles_getElem? h (nestHoles_length h ▸ hi)
  rw [List.getElem?_eq_getElem hi, eq] at he
  exact ⟨i, cv, ty, hf, ht, Option.some.inj he⟩

/-- The member holes are variables, well scoped above them (their types
are the formers at the canonical parameters). -/
theorem nestHoles_ok {ctx : NestCtx} (hc : NestCtxOk ctx)
    (hpar : ∀ x ∈ ctx.params, WScoped ctx.nP x) {holes : List Expr}
    (h : nestHoles ctx = some holes) :
    ∀ x ∈ holes, WScoped (ctx.hiAt 0) x ∧ ∃ i ty, x = .fvar i ty := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < ctx.names.length := nestHoles_length h ▸ hi
  have ⟨cv, ty, hf, inst, get⟩ := nestHoles_getElem? h hi'
  rw [List.getElem?_eq_getElem hi] at get
  rw [Option.some.inj get]
  simp only [WScoped]
  exact ⟨⟨by simp [NestCtx.hiAt]; omega, WScoped.mono (by omega)
    (wscoped_instPisWith hpar (WScoped.of_not_hasFvar (hc.2 _ (List.mem_of_getElem? hf))) inst)⟩,
    _, _, rfl⟩

/-! ## The seeds: their keys

A seed (`nestSeedOf`) is a class the recursor check resolved, moved to
the walk's representation: its parameters' members abstracted to their
holes and every free variable — below the parameter count — replaced
WHOLE by the canonical parameter variable of its index.  So the only
free variables of a seed's parameter are canonical variables and holes,
each whole: its leaves are theirs, and it is well scoped wherever they
are. -/

/-- **Whole applications to whole variables, then variables to whole
terms**: when every image is a variable `g` replaces, and every variable
of `x` (below `n`) is replaced, every leaf of the result is a
replacement's. -/
theorem fvarLeaves_replaceApps_replaceFVars_whole {f : Name → List Level → Option Expr}
    {g : Nat → Option Expr} {b k n : Nat}
    (hf : ∀ c us h, f c us = some h → ∃ i ty, h = .fvar i ty ∧ (g i).isSome = true)
    (hgn : ∀ i, i < n → (g i).isSome = true) :
    ∀ (x : Expr), x.fvarsBelow n → ∀ l ∈ ((x.replaceApps f b k).replaceFVars g).fvarLeaves,
      ∃ i a, g i = some a ∧ l ∈ a.fvarLeaves := by
  have himg : ∀ (e h : Expr), e.appHole? f b k = some h → ∀ l ∈ (h.replaceFVars g).fvarLeaves,
      ∃ i a, g i = some a ∧ l ∈ a.fvarLeaves := by
    intro e h hh l hl
    obtain ⟨c, us, hc⟩ := Expr.appHole?_some hh
    obtain ⟨i, ty, rfl, hgi⟩ := hf c us _ hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hgi
    simp only [Expr.replaceFVars, ha, Option.getD_some] at hl
    exact ⟨i, a, ha, hl⟩
  intro x
  induction x with
  | fvar idx ty _ =>
    intro hb l hl
    simp only [Expr.fvarsBelow] at hb
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hgn idx hb)
    simp only [Expr.replaceApps, Expr.replaceFVars, ha, Option.getD_some] at hl
    exact ⟨idx, a, ha, hl⟩
  | const c us =>
    intro _ l hl
    rw [Expr.replaceApps_const] at hl
    split at hl
    · rename_i h hh; exact himg _ _ hh l hl
    · simp [Expr.replaceFVars, fvarLeaves] at hl
  | app a x iha ihx =>
    intro hb l hl
    rw [Expr.replaceApps_app] at hl
    split at hl
    · rename_i h hh; exact himg _ _ hh l hl
    · simp only [Expr.fvarsBelow] at hb
      simp only [Expr.replaceFVars, fvarLeaves, List.mem_append] at hl
      exact hl.elim (iha hb.1 l) (ihx hb.2 l)
  | _ =>
    intro hb l hl
    simp only [Expr.fvarsBelow] at hb
    simp only [Expr.replaceApps, Expr.replaceFVars, fvarLeaves, List.mem_append,
      List.not_mem_nil] at hl <;> grind

/-- **A seed's parameters** (`nestSeedOf`): at a walk context whose
canonical variables are `nP` in number, every parameter of a class whose
free variables lie below `nP` has its leaves among the canonical
variables' and the holes', and is well scoped at the walk's depth where
the canonical variables and the holes are. -/
theorem nestSeedOf_ds {ctx : NestCtx} {holes : List Expr} (hh : nestHoles ctx = some holes)
    (hlen : ctx.params.length = ctx.nP) {I : Name} {us : List Level} {ds : List Expr}
    {nPc : Nat} (hds : ∀ x ∈ ds, x.fvarsBelow ctx.nP) :
    ∀ y ∈ (nestSeedOf ctx holes I us ds nPc).1.ds,
      (∀ l ∈ y.fvarLeaves, ∃ a ∈ ctx.params ++ holes, l ∈ a.fvarLeaves) ∧
      ((∀ x ∈ holes, WScoped (ctx.hiAt 0) x) → (∀ x ∈ ctx.params, WScoped (ctx.hiAt 0) x) →
        WScoped (ctx.hiAt 0) y) := by
  intro y hy
  simp only [nestSeedOf, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hL : ∀ l ∈ ((x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0
      ctx.nP).replaceFVars (nestKeyMap ctx.params holes)).fvarLeaves,
      ∃ a ∈ ctx.params ++ holes, l ∈ a.fvarLeaves := by
    intro l hl
    obtain ⟨i, a, hg, hl'⟩ := fvarLeaves_replaceApps_replaceFVars_whole (n := ctx.nP)
      (fun c us' h hc => by
        obtain ⟨m, hm, -, -, rfl⟩ := nestCanonSub_some hc
        refine ⟨_, _, rfl, ?_⟩
        simp [nestKeyMap, hlen, List.getElem?_eq_getElem
          (show m < holes.length by rw [nestHoles_length hh]; exact hm)])
      (fun i hi => by
        simp [nestKeyMap, hlen, hi])
      x (hds x hx) l hl
    unfold nestKeyMap at hg
    split at hg
    · exact ⟨a, List.mem_append_left _ (List.mem_of_getElem? hg), hl'⟩
    · exact ⟨a, List.mem_append_right _ (List.mem_of_getElem? hg), hl'⟩
  refine ⟨hL, fun hH hP => Expr.WScoped_of_leaves _ fun l hl => ?_⟩
  obtain ⟨a, ha, hla⟩ := hL l hl
  rcases List.mem_append.mp ha with ha | ha
  · exact WScoped_leaves a (hP a ha) l hla
  · exact WScoped_leaves a (hH a ha) l hla

/-- Replacing variables by closed terms keeps the loose-bvar bound. -/
theorem looseBVarsBounded_replaceFVars {g : Nat → Option Expr}
    (hg : ∀ i r, g i = some r → r.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.looseBVarsBounded k = true →
      (e.replaceFVars g).looseBVarsBounded k = true := by
  intro e
  induction e with
  | fvar idx ty _ =>
    intro k _
    simp only [Expr.replaceFVars]
    cases hc : g idx with
    | none => simp [looseBVarsBounded]
    | some r => exact looseBVarsBounded_mono (Nat.zero_le k) (hg idx r hc)
  | _ =>
    intro k h
    simp only [Expr.replaceFVars, looseBVarsBounded, Bool.and_eq_true] at h ⊢ <;> grind

/-- **A seed's parameters are closed** under binders: the class's are,
and the holes and the canonical variables they are replaced by are
variables. -/
theorem nestSeedOf_closed {ctx : NestCtx} {holes : List Expr} (hh : nestHoles ctx = some holes)
    (hparF : ∀ a ∈ ctx.params, ∃ i ty, a = .fvar i ty) {I : Name} {us : List Level}
    {ds : List Expr} {nPc : Nat} (hds : ∀ x ∈ ds, x.looseBVarsBounded 0 = true) :
    ∀ y ∈ (nestSeedOf ctx holes I us ds nPc).1.ds, y.looseBVarsBounded 0 = true := by
  intro y hy
  simp only [nestSeedOf, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine looseBVarsBounded_replaceFVars (fun i r hr => ?_) _ 0
    (Expr.looseBVarsBounded_replaceApps (fun c us' r hr => ?_) x 0 (hds x hx))
  · unfold nestKeyMap at hr
    split at hr
    · obtain ⟨j, ty, rfl⟩ := hparF r (List.mem_of_getElem? hr)
      simp [looseBVarsBounded]
    · obtain ⟨j, cv, caps, ty, -, -, rfl⟩ := nestHoles_mem hh r (List.mem_of_getElem? hr)
      simp [looseBVarsBounded]
  · obtain ⟨m, -, -, -, rfl⟩ := nestCanonSub_some hr
    simp [looseBVarsBounded]

end ConLeche
