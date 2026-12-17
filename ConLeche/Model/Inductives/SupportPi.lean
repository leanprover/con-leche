module

public import ConLeche.Model.Inductives.WalkTele
public import ConLeche.SetModel.TeleAcc
import ConLeche.SetModel.Access
import ConLeche.Verify.Inductives.PosDeriv

public section

/-!
# Supports along a relation of valuations

The vocabulary of the support proof, and its Π-type rule.  The positivity walk reads a
constructor's field types at valuations `σ : Nat → V` of the free-variable levels: the
parameters below `ctx.nP`, the member holes and the container frames' holes up to
`ctx.hiAt prog.length`, the opened binders above.  A support relation (`SupportRel`) relates
valuations that differ at most in the holes.  A reading `f` is accessible along it with the
bound `A` (`SupportOn`) when every small element of `f σ` has a support: a set of admissible
hole items (`SupportAdm`), indexed by a subset of `A σ`, that `σ` holds and that keeps the
element in `f τ` at every related `τ` holding the same items.  This is the closure witness of
`SetModel/Access.lean` (`AccRead`), stated over the walk's valuations.  `SupportOn.pi`
handles a function space; `supportReading` (SupportField.lean) and `walkLift` (WalkLift.lean)
build on it.
-/

namespace ConLeche.Model
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {u d : Nat} {ctx : NestCtx} {prog : List NestHole}
/-- A relation of valuations; the support relations have this shape. -/
abbrev SupportFrames (V : Type w) := (Nat → V) → (Nat → V) → Prop
variable {R : SupportFrames V} {A D B f : (Nat → V) → V}

/-- **An admissible item**: its level is a hole of the walk under the frames `prog`
(`nestHoleAt`), and its index list has that hole's arity. -/
inductive SupportAdm (ctx : NestCtx) (prog : List NestHole) (o : Occ V) : Prop where
  | intro {h : NestHole} : nestHoleAt ctx prog o.1 = some h → o.2.1.length = h.nIdx →
    SupportAdm ctx prog o

/-- **The valuation holds the item**: the item's value lies in the valuation's entry at the
item's level, applied to the item's indices. -/
@[expose] def supportHolds (σ : Nat → V) (o : Occ V) : Prop := o.2.2 ∈ˢ appList (σ o.1) o.2.1

/-- `f` reads only the positions `P`: valuations that agree at `P` give the same value. -/
@[expose] def InvOnF (P : Nat → Prop) (f : (Nat → V) → V) : Prop :=
  ∀ σ τ, (∀ i, P i → σ i = τ i) → f σ = f τ

/-- The positions a bound may read for the normal form `e`: a parameter, or a level at or
above the holes that `e` mentions.  A hole is never one. -/
@[expose] def SupportDepends (ctx : NestCtx) (prog : List NestHole) (e : Expr) (i : Nat) : Prop :=
  i < ctx.nP ∨ ctx.hiAt prog.length ≤ i ∧ e.nestOcc [] i (i + 1) = true

/-- **A support relation** at the level `u`: a relation of valuations of the walk under the
frames `prog` that differ at most in the holes. -/
structure SupportRel (u : Nat) (ctx : NestCtx) (prog : List NestHole) (R : SupportFrames V) : Prop where
  /-- Related valuations agree off the holes `nP ..< ctx.hiAt prog.length`. -/
  agree : ∀ σ τ, R σ τ → ∀ i, ¬ (ctx.nP ≤ i ∧ i < ctx.hiAt prog.length) → σ i = τ i
  /-- The relation is symmetric. -/
  symm : ∀ σ τ, R σ τ → R τ σ
  /-- The relation is left-reflexive. -/
  refl : ∀ σ τ, R σ τ → R σ σ
  /-- At a `Type`-valued level, no hole holds the point at an admissible index list. -/
  free : u ≠ 0 → ∀ σ τ, R σ τ → ∀ o, SupportAdm ctx prog o →
    ¬ supportHolds σ (o.1, o.2.1, pt)

/-- **The reading `f` is accessible along `R` with the bound `A`.** -/
structure SupportOn (u : Nat) (ctx : NestCtx) (prog : List NestHole) (R : SupportFrames V)
    (A f : (Nat → V) → V) : Prop where
  /-- At a `Type`-valued level, related valuations agree on whether the point is an
  element. -/
  point : u ≠ 0 → ∀ σ τ, R σ τ → (pt ∈ˢ f σ ↔ pt ∈ˢ f τ)
  /-- The bound is small at every valuation of the relation. -/
  small : ∀ σ, R σ σ → SmallAt u (A σ)
  /-- Every small element of `f σ` has a support: a set `B ⊆ A σ` of admissible items held at
  `σ`, such that the element lies in `f τ` at every related `τ` holding them. -/
  transfer : ∀ σ, R σ σ → ∀ x, x ∈ˢ f σ → SmallAt u x →
    ∃ (B : V) (g : V → Occ V), B ⊆ˢ A σ ∧ (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
      ∀ τ, R σ τ → (∀ b, b ∈ˢ B → supportHolds τ (g b)) → x ∈ˢ f τ

omit [SetTheory V] in
theorem SupportAdm.bounds {o : Occ V} (h : SupportAdm ctx prog o) :
    ctx.nP ≤ o.1 ∧ o.1 < ctx.hiAt prog.length := by
  cases h with | intro atH _ => exact nestHoleAt_some atH

theorem supportHolds_setF {x : V} {o : Occ V} {σ : Nat → V} (h : o.1 ≠ d) :
    supportHolds (setF σ d x) o ↔ supportHolds σ o := by
  simp [supportHolds, setF, h]

/-- `R` one binder down: both valuations extended at the level `d` by one value, an element of
the domain `D` on both sides. -/
inductive SupportUnder (R : SupportFrames V) (d : Nat) (D : (Nat → V) → V) : SupportFrames V where
  | intro {σ τ x} : R σ τ → x ∈ˢ D σ → x ∈ˢ D τ →
    SupportUnder R d D (setF σ d x) (setF τ d x)

/-- A support relation stays one under a binder opened at or above the holes. -/
theorem SupportRel.under (rel : SupportRel u ctx prog R) (hd : ctx.hiAt prog.length ≤ d) :
    SupportRel u ctx prog (SupportUnder R d D) where
  agree := by
    intro σ τ h i hi
    cases h with
    | intro hr _ _ =>
      simp only [setF]
      split
      · rfl
      exact rel.agree _ _ hr i hi
  symm := by
    intro σ τ h
    cases h with
    | intro hr x y => exact .intro (rel.symm _ _ hr) y x
  refl := by
    intro σ τ h
    cases h with
    | intro hr x _ => exact .intro (rel.refl _ _ hr) x x
  free := by
    intro hu σ τ h o ho
    cases h with
    | intro hr x y =>
      exact fun h => rel.free hu _ _ hr o ho ((supportHolds_setF (by have := ho.bounds; omega)).mp h)

/-- A reading equal at related valuations is accessible with the empty bound. -/
theorem SupportOn.constant (eq : ∀ σ τ, R σ τ → f σ = f τ) :
    SupportOn u ctx prog R (fun _ => empty) f where
  point := fun _ σ τ h => by rw [eq σ τ h]
  small := fun _ _ _ => empty_mem_tg _
  transfer := fun σ _ x hx _ =>
    ⟨empty, fun _ => (0, [], empty), fun b h => absurd h (not_mem_empty b),
      fun b h => absurd h (not_mem_empty b), fun τ h _ => eq σ τ h ▸ hx⟩

/-- The bound of a function space: the Σ over the domain of the body's bounds when the domain
is small, `∅` otherwise. -/
noncomputable def supportPiBound (u d : Nat) (D A : (Nat → V) → V) (σ : Nat → V) : V := by
  classical
  exact if SmallAt u (D σ) then sigmaPairs (D σ) (fun x => A (setF σ d x)) else empty

theorem supportPiBound_dep {P : Nat → Prop} (dom : InvOnF P D)
    (arg : InvOnF (fun i => i = d ∨ P i) A) : InvOnF P (supportPiBound u d D A) := by
  intro σ τ eq
  unfold supportPiBound
  rw [dom _ _ eq]
  split
  · refine congrArg (sigmaPairs (D τ)) (funext fun x => arg _ _ ?_)
    rintro i (rfl | h)
    · simp [setF_same]
    unfold setF
    split <;> simp [eq i h]
  · rfl

/-- A small element of a function space other than the point has a small domain and small
values. -/
theorem piSmall {X f : V} {Y : V → V} (u : Nat) (hx : f ∈ˢ piV X Y)
    (hs : SmallAt u f) (hn : f ≠ pt) (hu : u ≠ 0) :
    X ∈ˢ (tg u : V) ∧ ∀ x, x ∈ˢ X → SetTheory.app f x ∈ˢ (tg u : V) := by
  have hf := mem_piSet_of_mem_piV hx hn
  have tg := tg_isTGUniverse (V := V) hu
  have pair : ∀ x, x ∈ˢ X → kpair x (SetTheory.app f x) ∈ˢ f := by
    intro x hx
    rw [← eq_graph_app_of_mem_piSet hf]
    exact mem_graph.mpr ⟨x, hx, by rw [eq_graph_app_of_mem_piSet hf]⟩
  refine ⟨tg.mem_of_subset_mem (tg.sUnion_mem (tg.sUnion_mem (hs hu))) fun x hx => ?_, fun x hx => ?_⟩
  · exact mem_sUnion.mpr ⟨sing x, mem_sUnion.mpr ⟨_, pair x hx, mem_upair_left _ _⟩, mem_sing.mpr rfl⟩
  · exact tg.transitive (tg.transitive (tg.transitive (hs hu) (pair x hx))
      (mem_upair_right _ _)) (mem_upair_right _ _)

/-- **The Π-type rule**: a function space whose domain is equal at related valuations, and whose
body is accessible one binder down (`SupportUnder`), is accessible with `supportPiBound`.  A
function's support collects its values' supports over the domain. -/
theorem SupportOn.pi (rel : SupportRel u ctx prog R) (hd : ctx.hiAt prog.length ≤ d)
    (eq : ∀ σ τ, R σ τ → D σ = D τ)
    (body : SupportOn u ctx prog (SupportUnder R d D) A B)
    (ty : ∀ σ, R σ σ → ∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x))) :
    SupportOn u ctx prog R (supportPiBound u d D A)
      (fun σ => piV (D σ) (fun x => B (setF σ d x))) := by
  have refl' := fun σ τ h => rel.refl τ σ (rel.symm σ τ h)
  have point : u ≠ 0 → ∀ σ τ, R σ τ →
      (pt ∈ˢ piV (D σ) (fun x => B (setF σ d x)) ↔ pt ∈ˢ piV (D τ) (fun x => B (setF τ d x))) := by
    intro hu σ τ h
    rw [pt_mem_piV_iff (ty σ (rel.refl _ _ h)), pt_mem_piV_iff (ty τ (refl' _ _ h))]
    constructor
    · intro mem y hy
      have hx := (eq σ τ h).symm ▸ hy
      exact (body.point hu _ _ (.intro h hx hy)).mp (mem _ hx)
    · intro mem y hy
      have hx := (eq σ τ h) ▸ hy
      exact (body.point hu _ _ (.intro h hy hx)).mpr (mem _ hx)
  refine ⟨point, ?_, ?_⟩
  · intro σ h hu
    unfold supportPiBound
    split
    · rename_i small
      exact (tg_isTGUniverse hu).sigmaPairs_mem (small hu) fun x hx =>
        body.small _ (.intro h hx hx) hu
    exact empty_mem_tg u
  intro σ self f mem sm
  classical
  by_cases small : SmallAt u (D σ)
  · have sm' : ∀ x, x ∈ˢ D σ → SmallAt u (SetTheory.app f x) := by
      intro x hx hu
      by_cases p : f = pt
      · rw [p, app_pt]
        exact (tg_isTGUniverse hu).transitive (unitSet_mem_tg u) pt_mem_unitSet
      exact (piSmall u mem sm p hu).2 x hx
    haveI : Nonempty V := ⟨empty⟩
    have ⟨Bs, gs, get⟩ := skolem_supp (β := Occ V) (S := D σ)
      (Q := fun x B' g => B' ⊆ˢ A (setF σ d x) ∧
        (∀ b, b ∈ˢ B' → SupportAdm ctx prog (g b) ∧ supportHolds (setF σ d x) (g b)) ∧
        ∀ τ, SupportUnder R d D (setF σ d x) τ → (∀ b, b ∈ˢ B' → supportHolds τ (g b)) →
          SetTheory.app f x ∈ˢ B τ)
      (fun x hx => body.transfer _ (.intro self hx hx) _ (app_mem_piV mem hx) (sm' x hx))
    have ne : ∀ x, x ∈ˢ D σ → ∀ b, b ∈ˢ Bs x → (gs x b).1 ≠ d := by
      intro x hx b hb
      have := ((get x hx).2.1 b hb).1.bounds
      omega
    refine ⟨sigmaPairs (D σ) Bs, fun v => gs (sfst v) (ssnd v), ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hv
      rw [supportPiBound, ite_eq_left small]
      exact mem_sigmaPairs.mpr ⟨x, hx, b, (get x hx).1 b hb, rfl⟩
    · intro v hv
      obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hv
      simp only [sfst_kpair, ssnd_kpair]
      have ⟨ad, hd⟩ := (get x hx).2.1 b hb
      exact ⟨ad, (supportHolds_setF (ne x hx b hb)).mp hd⟩
    · intro τ h held
      rw [← eq σ τ h]
      refine mem_piV_of_app mem (ty σ self) (fun x hx => ty τ (refl' _ _ h) x (eq σ τ h ▸ hx))
        fun x hx => ?_
      refine (get x hx).2.2 _ (.intro h hx (eq σ τ h ▸ hx)) fun b hb => ?_
      have hb' := held (kpair x b) (mem_sigmaPairs.mpr ⟨x, hx, b, hb, rfl⟩)
      simp only [sfst_kpair, ssnd_kpair] at hb'
      exact (supportHolds_setF (ne x hx b hb)).mpr hb'
  have hu : u ≠ 0 := fun e => small (fun h => absurd e h)
  have fp : f = pt := Classical.byContradiction fun h => small (fun u => (piSmall _ mem sm h u).1)
  subst f
  exact ⟨empty, fun _ => (0, [], empty), fun b h => absurd h (not_mem_empty b),
    fun b h => absurd h (not_mem_empty b), fun τ h _ => (point hu σ τ h).mp mem⟩

end ConLeche.Model
